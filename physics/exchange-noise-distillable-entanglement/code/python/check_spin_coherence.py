"""Compare the pinching response to direct physical qubit matrices for the open chain."""
from math import comb, erfc, exp, pi, sqrt
from pathlib import Path
import json

from check_cut_information import entropy, physical_chain
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import expm_multiply

from check_window import matchings


def kappa(k):
    if k < 2:
        return 0.0
    rest = k-1
    inverse_square = sum((comb(rest,h) - (comb(rest,h-1) if h else 0))/(rest-2*h+1)
                         for h in range(rest//2+1))/2**rest
    return k/(k-1)*(1-inverse_square)/6


def direct_charge_sectors(n, cut):
    # Construct total right J^2 from Pauli matrices in the physical tensor product.
    pauli = [np.array([[0,1],[1,0]])/2, np.array([[0,-1j],[1j,0]])/2, np.diag([1,-1])/2]
    b = n-cut
    casimir = np.zeros((2**b, 2**b), dtype=complex)
    for spin in pauli:
        charge = sum(np.kron(np.eye(2**i), np.kron(spin, np.eye(2**(b-1-i)))) for i in range(b))
        casimir += charge @ charge
    values, vectors = np.linalg.eigh(casimir.real)
    projectors = []
    for two_j in range(b % 2, b+1, 2):
        basis = vectors[:, np.isclose(values, two_j*(two_j+2)/4)]
        projectors.append(np.kron(np.eye(2**cut), basis @ basis.T))
    return projectors


def main():
    rows = []
    all_errors = []
    for n in (4, 6, 8):
        covers = list(matchings(tuple(range(n))))
        lookup = {c:i for i,c in enumerate(covers)}
        gen = np.zeros((len(covers), len(covers)))
        for col,c in enumerate(covers):
            for e in range(n-1):
                move = {e:e+1,e+1:e}
                dest = tuple(sorted(tuple(sorted((move.get(x,x),move.get(y,y)))) for x,y in c))
                gen[lookup[dest],col] += 1
                gen[col,col] -= 1
        start = np.zeros(len(covers))
        start[lookup[tuple((i,i+1) for i in range(0,n,2))]] = 1
        times = (.25,1.,3.)
        for s, rho in zip(times, physical_chain(n, times)):
            prob = expm_multiply(s*sparse.csr_matrix(gen), start)
            for cut in range(1,n):
                projectors = direct_charge_sectors(n,cut)
                pinched = sum(p @ rho @ p for p in projectors)
                distance = entropy(pinched)-entropy(rho)
                for offset in (1,2):
                    xset = set(range(max(0,cut-offset)))
                    yset = set(range(min(n,cut+offset),n))
                    bits = np.indices((2,)*n).reshape(n,-1)
                    xmag = sum((.5-bits[i] for i in xset), np.zeros(2**n))
                    ymag = sum((.5-bits[i] for i in yset), np.zeros(2**n))
                    diag = xmag*ymag
                    direct = float(diag @ (rho-pinched).diagonal())
                    prediction = 0.0
                    for w, c in zip(prob,covers):
                        crossing = [(x,y) for x,y in c if x<cut<=y]
                        k = len(crossing)
                        if k < 2:
                            continue
                        left = sum(x in xset for x,y in crossing)
                        right = sum(y in yset for x,y in crossing)
                        joint = sum(x in xset and y in yset for x,y in crossing)
                        prediction -= w*kappa(k)*(joint-left*right/k)
                    second = float(diag**2 @ (rho+pinched).diagonal())
                    lower = direct**2 / (2*second) if second>1e-14 else 0
                    assert lower <= distance + 1e-10
                    all_errors.append(abs(direct-prediction))
                    rows.append(dict(N=n, cut=cut, s=s, offset=offset, observed=direct, formula=prediction,
                                     spin_coherence=distance, measurement_lower=lower))
    assert max(all_errors)<1e-12
    def heat(h):
        return sqrt(2/pi)*exp(-h*h/8) - h*erfc(h/sqrt(8))/2
    delta = heat(1)**2/heat(0)-heat(2)
    result = dict(cases=len(rows), max_error=max(all_errors), covariance_difference_limit=delta/6,
                  asymptotic_coherence_lower=delta**2/(27*heat(0)**2), rows=rows)
    (Path(__file__).resolve().parents[1] / "results" / 'spin_coherence_checks.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print({k:v for k,v in result.items() if k!='rows'})


if __name__ == '__main__':
    main()
