# Irrational limits in the modular distinct subset sums problem

This is the intermediate argument before the individual geometric multipliers were introduced. The complete proof of the fixed-\(t\) conjecture appears in [the manuscript](../modular-third.pdf), sections 3–5.

Let \(t\ge1\) be fixed. Suppose there is a sequence \(n\to\infty\), \(N=2^n+t\), of sets of \(n\) positive integers with distinct subset sums modulo \(N\), all of whose elements are at most \(N/3\). This includes any sequence of counterexamples to Conjecture 1.1 of Cambie, Gao, Kim and Liu. Write \(e(s)=\exp(2\pi i s)\). [Original problem, p. 1](https://arxiv.org/pdf/2308.03748v1)

Sort \(d_{n,i}=1/3-a_i/N\) in decreasing order, padding this list by zeros after its \(n\)-th entry. On any subsequence on which each coordinate converges write \(d_i=\lim_n d_{n,i}\). For each \(d_i>0\) set \(r_i=1/3-d_i\), \(w_i=3d_i\). Values and denominators in products below are counted with multiplicity. Write \(\|x\|=\min_{j\in\mathbb Z}|x-j|\).

**Theorem.** For each rational \(r_i\) whose reduced denominator is \(2b_i\) with \(b_i\) odd and \(3\nmid b_i\), include the factor \(1-1/b_i\) in a product \(\delta\). The empty product is one. Then \(\delta>0\), the padded lists converge in \(\ell^1\) on the given subsequence, and
\[
  \sum_{i:\,r_i\notin\mathbb Q}\|Qw_i\|\ \ge\ \delta
  \qquad\hbox{for every positive even integer }Q.                     \tag{A}
\]
In particular there are infinitely many distinct irrational \(r_i\). These numbers accumulate at \(1/3\).

### 1. Passing the entire Fourier identity to a limit

Let \(H_n\) be the \(t\) omitted residues and \(F_k(x)=2|\cos(\pi kx)|\). Expansion of the subset sum product gives, for \(N\nmid k\),
\[
 \sum_{h\in H_n}e(kh/N)=-\prod_{i=1}^n(1+e(ka_i/N)).
\]
At \(k=1\), the chord bound \(\log(2\cos\pi x)\ge(1-3x)\log2\) for \(0\le x\le1/3\) yields \(\sum_i d_{n,i}\le C=(\log_2t)/3\). Consequently \(d_{n,i}\le C/i\) and \(\sum_i d_i\le C\). Refine the subsequence so that the \(t\) normalized omitted residues, in increasing order, tend to \(y_1,\ldots,y_t\), that \(n\) is constant modulo six, and that \(\sum_i d_{n,i}\to S\). Set \(\widehat\mu(k)=\sum_he(ky_h)\) and \(\Delta=S-\sum_i d_i\ge0\).

There are infinitely many \(d_i>0\). For each fixed \(k=3\cdot2^{j-1}\), \(j\ge1\), we have \(F_k(1/3)=2\). Choose a finite \(J\) so that \(F_k(1/3-d_{n,i})\ge3/2\) for all \(i>J\), using \(d_{n,i}\le C/i\). The product over \(i\le n\) is bounded by \(t\), so some one of the first \(J\) limiting factors is zero. Its \(r_i\) is an odd integer divided by \(3\cdot2^j\). The power of two in its reduced denominator is exactly \(2^j\); different \(j\) require different coordinates. Each positive \(d_i\) has finite multiplicity by summability.

For each integer \(k\equiv1\pmod3\), including negative integers, \(F_k(1/3)=1\), and near zero
\[
 \log F_k(1/3-d)=\pi\sqrt3\, k d+O_k(d^2).
\]
The sum of squared tail deviations beyond \(J\) is at most \(C^2/(J+1)\), uniformly in \(n\). Taking a finite prefix and then sending \(J\to\infty\) gives
\[
 |\widehat\mu(k)|=\exp(\pi\sqrt3\, k\Delta)\prod_i F_k(1/3-d_i).       \tag{B}
\]
If a limiting factor is zero the same formula follows directly, since the product of the other factors is at most \(\exp(2\pi |k|C)\) by the Lipschitz bound \(F_k(1/3-d)\le1+2\pi|k|d\). The infinite product in (B) is bounded by \(2^J\exp(2\pi|k|\sum_{i>J}d_i)\). If \(\Delta>0\), first choose \(J\) with \(2\sum_{i>J}d_i<\sqrt3\,\Delta\). Then \(\widehat\mu(1+3m)\to0\) as \(m\to-\infty\). But this sequence is the finite sum \(\sum_h e(y_h)e(3y_h)^m\), nonzero at \(m=0\) since every original \(F_1(a_i/N)\ge1\). After grouping equal bases, the one-sided Cesàro mean of its squared modulus is the sum of squared moduli of its grouped coefficients, by the geometric sum formula. This contradicts decay. Thus \(\Delta=0\). The argument applies to every convergent sublimit of the total masses, so the original coordinatewise convergent subsequence has totals converging to \(\sum_i d_i\). Convergence on finite prefixes and this equality imply convergence in \(\ell^1\).

Let \(\omega=e(1/3)\), \(A_0=1+\omega=e(1/6)\), and \(\lambda_i=e(r_i)\). For \(k=1+3Qm\) the normalized factors \((1+e(k(1/3-d)))/A_0\) differ from one by at most \(2\pi|k|d\). Thus convergence in \(\ell^1\) preserves the complex products, including when a factor vanishes. With \(c\) the fixed residue of \(n\) modulo six, we obtain on the refined subsequence
\[
 \widehat\mu(1+3Qm)=-A_0^c\prod_{i:\,d_i>0}
          \frac{1+\lambda_i e(-Qm w_i)}{A_0}\qquad(m\in\mathbb Z).    \tag{C}
\]
The left side is a finite exponential sum in \(m\), nonzero at zero.

### 2. Rational factors that may vanish

For odd \(k\equiv1\pmod3\), a rational \(r=p/s\) in lowest terms can satisfy \(1+e(kr)=0\) precisely when \(s=2b\) with \(b\) odd, \(3\nmid b\), and \(b\mid k\). Indeed \(2kp/s\) must be an odd integer. The possibility \(b=1\) is excluded by \(0\le r<1/3\). For the indicated denominators, \(w=1-3r=(2b-3p)/(2b)\ge1/(2b)\). Since \(\sum_i w_i<\infty\), the sum of \(1/b_i\) is finite and the product defining \(\delta\) is positive.

Fix a positive even \(Q\). For any finite collection of rational coordinates, the set of integers \(m\) at which all of their factors in (C) are nonzero is periodic and has density at least \(\delta\). To see this, put \(k=1+3Qm\). A denominator parameter \(b\) sharing a prime factor with \(3Q\) can never divide \(k\). For the remaining parameters, \(k\) is uniform modulo their least common multiple over a period of \(m\). By the Chinese remainder theorem the prime valuations, truncated at the powers appearing in the period, are independent. The events \(b\nmid k\) are decreasing in these valuations. Their joint probability is at least the product of their individual probabilities. Indeed two decreasing functions of one random ordered coordinate have nonnegative covariance by taking half the expectation of \((f(X)-f(X'))(g(X)-g(X'))\) with \(X'\) an independent copy. Conditioning on one coordinate and inducting gives the same inequality for independent ordered coordinates. Iterate with event indicators; intersections are also decreasing. The resulting lower bound \(\prod_b(1-1/b)\) over the selected parameters is at least \(\delta\).

### 3. Sampling on the nonvanishing residue classes

Suppose (A) fails for this \(Q\). Put a finite selection of rational coordinates into a set \(J\) so large that
\[
 B=\sum_{r_i\notin\mathbb Q}\|Qw_i\|
       +Q\sum_{r_i\in\mathbb Q,\,i\notin J}w_i <\delta ,
\]
where all remaining sums and products refer to \(d_i>0\). For each irrational coordinate take \(v_i\in[-1/2,1/2]\) congruent to \(Qw_i\) modulo one. For the remaining rational coordinates put \(v_i=Qw_i\). We have \(\sum_{i\notin J}|v_i|=B\). All but finitely many of these \(v_i\) equal the positive \(Qw_i\), because \(w_i\to0\). Let \(U(m)\) be the product of the factors in (C) indexed by \(J\) and let \(M\ge1\) be a common integer period of these factors in \(m\) (take \(M=1\) if \(J\) is empty). Define
\[
 G(z)=\prod_{i\notin J}\frac{1+\lambda_i e(-v_i z)}{A_0}.
\]
This product converges uniformly on compact sets to an entire function: on each compact set the sufficiently late factors differ from one by \(O(d_i+|v_i|)\). It is nonzero at zero by (C).

Set \(b=\sum_i\max(v_i,0)\), \(a=\sum_i\min(v_i,0)\), here summing over \(i\notin J\). Then \(b-a=B\). For every \(\epsilon>0\) and \(z=x+iy\),
\[
 \log |G(z)|\le C_\epsilon+2\pi\{b\max(y,0)-a\max(-y,0)\}
                      +\epsilon |z|.                                \tag{D}
\]
For each numerator remove the real exponential \(\exp(2\pi\max(v_i y,0))\). The resulting modulus is at most two. It is also at most \(1+2\pi(d_i+|v_i|(|x|+|y|))\) by comparison with \(1+\omega\). For \(v_i y\ge0\) compare \(e^{-2\pi v_i y}+\lambda_i e(-v_i x)\) with \(1+\omega\); for \(v_i y<0\) compare \(1+e^{-2\pi|v_i y|}\lambda_i e(-v_i x)\) with the same number. Bound a finite prefix by powers of two and take the sum of \(|v_i|\) on its complement arbitrarily small. This gives (D). Any fixed finite linear combination of real translates of \(G\) satisfies (D) with a changed constant.

By (C), \(U(m)G(m)=H(m)\) on the integers for some finite sum \(H(m)=\sum_j c_j z_j^m\), \(|z_j|=1\). Let \(E_M f(z)=f(z+M)\), and let \(R(X)\) be the monic polynomial whose roots are the distinct \(z_j^M\) after grouping the terms of \(H\). Then \(R(E_M)H(m)=0\) on the integers. At every \(m\) with \(U(m)\ne0\), periodicity gives \(D(m)=0\) for \(D=R(E_M)G\). By section 2 these integers form a periodic set of density \(\rho\ge\delta>B\).

If \(D\) were nonzero, its zeros in \(|z|\le s\) from this periodic set alone would number at least \(2\rho s-O(1)\). Divide out a possible zero at the origin. Jensen's formula, on disks of radius \(L\to\infty\) with zero-free boundary, gives a lower bound \(2\rho L-O(\log L)\) for the mean boundary value of the resulting log modulus. Indeed each nonzero zero \(\zeta\) contributes \(\log(L/|\zeta|)\), equivalently the integral of the counting function against \(ds/s\). Formula (D) gives an upper bound \(2(b-a)L+\epsilon L+O_\epsilon(1)\) because the circular means of \(\max(\pm\sin\theta,0)\) are \(1/\pi\). Taking \(\epsilon<2(\rho-B)\) is a contradiction. Thus \(R(E_M)G=0\) on the whole plane.

The distinct roots of \(R\) imply \(G\) is a finite sum of entire functions \(G_\xi\) satisfying \(G_\xi(z+M)=\xi G_\xi(z)\). Explicitly apply the polynomial projectors \(\prod_{\eta\ne\xi}(E_M-\eta)/(\xi-\eta)\) to \(G\). Each such function has finite exponential type by (D). For \(\xi=e(\theta)\), division by \(e(\theta z/M)\) gives an entire \(M\)-periodic function of finite exponential type. Via \(u=e(z/M)\) it descends to a holomorphic function on \(\mathbb C^\times\). In a fundamental strip its growth as \(\operatorname{Im} z\to\pm\infty\) is at most exponential, so at both zero and infinity the descended function grows at most as a fixed power. Its Laurent expansion is therefore finite. We have proved that \(G(z)=\sum_j B_j e(-c_j z)\) with finitely many distinct real \(c_j\) and nonzero coefficients \(B_j\).

### 4. Behavior on the imaginary axis

Remove from \(G\) a finite product \(I\) containing all indices with \(v_i\ne Qw_i\), and write \(T=G/I\) for the product of the remaining factors. Every index in \(T\) has \(v_i>0\), and infinitely many remain by section 1. For \(y\ge0\), each numerator in \(T(-iy)\) is \(1+\lambda_i s_i\), \(s_i=\exp(-2\pi v_i y)\). Its real part is at least \(1/2\) because \(0\le r_i\le1/3\). The complex logarithmic derivative of its numerator has magnitude at most \(4\pi v_i\) and tends to zero as \(y\to\infty\). By summability one can differentiate the summed logarithms on compact intervals, and by dominated convergence their summed derivative tends to zero. Hence
\[
 \lim_{y\to\infty} y^{-1}\log|T(-iy)|=0 .
\]
The continuous change of argument of an individual factor, measured from \(y=0\), decreases from zero to \(-\pi r_i\). Indeed \(\arg(1+s e(r_i))\) is nondecreasing in \(s\in[0,1]\), and its endpoint at \(s=1\) is \(\pi r_i\). The same derivative bound gives local uniform convergence of the changes of argument. Since \(r_i\to1/3\) along the infinite product, \(\sum_{i\in T}r_i=\infty\). Monotone convergence therefore makes the continuous change in argument of \(T(-iy)\) tend to minus infinity. In particular \(T(-iy)\) cannot tend to a nonzero complex number, since such a limit would give a bounded continuous determination of its argument for all sufficiently large \(y\).

Every negative \(v_i\) belongs to \(I\), and no \(v_i\) is zero: wrapped coordinates are irrational and all other weights are positive. Factoring the leading exponential out of each finite factor gives \(I(-iy)\exp(2\pi a y)\to C_1\ne0\). Thus the exponential growth rate of \(|G(-iy)|\) is \(-2\pi a\). In a finite exponential sum \(\sum B_j\exp(-2\pi c_j y)\), the least real frequency determines this rate, so \(\min_j c_j=a\) and \(G(-iy)\exp(2\pi a y)\to C_2\ne0\). Division forces \(T(-iy)\to C_2/C_1\ne0\), a contradiction. This proves (A).

If the irrational coordinates were finite in number, simultaneous approximation by even \(Q\) would make the left side of (A) arbitrarily small: apply the pigeonhole principle to multiples of the finite vector \((2w_i)_{r_i\notin\mathbb Q}\) modulo one. The same conclusion holds trivially for the empty vector. Each positive \(d_i\) has finite multiplicity, and all but finitely many are arbitrarily small, proving the last assertion.

The argument is conditional on the existence of a sequence of sets with \(\max A\le N/3\). It rules out every limiting profile supported on rational points and finitely many irrational points. Whether any profile with infinitely many irrational points can arise from such sets is unresolved. This note is a hand proof.
