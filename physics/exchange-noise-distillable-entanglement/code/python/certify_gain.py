"""Rational enclosure at the single prescribed offset h=6/5. Standard library."""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import json


def bracketing_sum(term):
    low = sum(term(k) for k in range(22))
    high = low + term(22)
    assert low <= high
    return low,high


def arctan(x):
    return bracketing_sum(lambda k: (-1)**k*x**(2*k+1)/(2*k+1))


def root_floor(q, scale):
    return Q(isqrt(q.numerator*scale**2//q.denominator),scale)


def normalized_heat(h, root):
    x = h*h/8
    assert 0<=x<=1
    elo,ehi = bracketing_sum(lambda k:(-x)**k/factorial(k))
    slo,shi = bracketing_sum(lambda k:(-x)**k/(factorial(k)*(2*k+1)))
    return elo-h*root[1]/4+h*h*slo/4, ehi-h*root[0]/4+h*h*shi/4


def main():
    a,b = arctan(Q(1,5)), arctan(Q(1,239))
    # Machin's identity pi = 16 arctan(1/5) - 4 arctan(1/239).
    pi_lo,pi_hi = 16*a[0]-4*b[1],16*a[1]-4*b[0]
    scale = 10**30
    root = root_floor(2*pi_lo,scale),root_floor(2*pi_hi,scale)+Q(1,scale)
    h=Q(6,5)
    r1,r2 = normalized_heat(h,root),normalized_heat(2*h,root)
    dl,du = r1[0]**2-r2[1],r1[1]**2-r2[0]
    assert r2[0]>0 and r1[0]>0 and dl>0
    lo,hi = 2*dl**2/(9+6*r2[1]**2),2*du**2/(9+6*r2[0]**2)
    places=15
    den=10**places
    outlo=lo.numerator*den//lo.denominator
    outhi=-(-hi.numerator*den//hi.denominator)
    assert outlo>318*10**9 and outhi-outlo==1
    record=dict(h=str(h),decimal_places=places,lower_numerator=outlo,upper_numerator=outhi,
                denominator=den,alternating_last_index=22)
    (Path(__file__).resolve().parents[1] / "results" / "gain_certificate.json").write_text(
        json.dumps(record,indent=2)+"\n",encoding="utf-8")
    print(record)


if __name__=="__main__":
    main()
