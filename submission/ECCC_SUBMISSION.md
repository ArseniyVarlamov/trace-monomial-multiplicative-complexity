# ECCC Submission Kit

Portal: https://eccc.weizmann.ac.il/
File to upload: `paper/main.pdf`

## Title

Multiplicative Complexity Lower Bounds for Single Trace Monomials via Right-Ideal Ore Iteration

## Author

Arseniy Varlamov (Central University)
Email: arceniyvarlamov@gmail.com

## Keywords

multiplicative complexity, Boolean circuits, directional affine dispersers, skew polynomials, finite fields, formal verification

## Abstract (ECCC LaTeX-compatible text)

The multiplicative complexity $C_\wedge(f)$ of a Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ is the minimum number of binary AND gates in a circuit over the basis $\{\wedge, \oplus, 1\}$ computing $f$. Following the December 2026 preprint of Braulov, Chukhin, Kulikov, Levitskii, Levtsov, Mihajlin, and Smal (arXiv:2612.22834), which proved $C_\wedge(f_n) \ge \frac{3}{2}n - O(\log n)$ via external directional affine dispersers of algebraic degree $\Omega(n / \log n)$ without formal verification, we give the first completely self-contained, zero-black-box, and machine-checked (Lean 4) proof of explicit single-output multiplicative complexity lower bounds surpassing $n - 1$, using single trace monomials $\operatorname{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(x^{2^d - 1})$.

We prove four main results, all formally verified in Lean 4 with zero axioms beyond the standard foundations:

1. Degree-3 sharpness and minimal constant degree 4: No Boolean function of algebraic degree at most 3 is a $k$-directional affine disperser for any $k \le \lfloor (n+1)/2 \rfloor$, which caps the directional-disperser lower bound at $n - 1$ for all cubics. Matching this barrier, the single degree-4 trace monomial $\operatorname{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(x^{15})$ is $(\lfloor(2n+18)/5\rfloor + 1)$-directional affine-resistant for every odd $n \ge 33$, yielding $C_\wedge(\operatorname{Tr}(x^{15})) \ge \frac{11}{10}n - 4.6$ (and $C_\wedge \ge n$ for all odd $n \ge 33$, extended by one-bit padding to all integers $n \ge 33$).

2. Right-ideal Ore iteration and an $O(n^{3/4})$ single-monomial disperser: Using skew polynomial arithmetic in the Frobenius ring $\mathbb{F}_{2^n}[\tau]$, Dirichlet pigeonhole on $\mathbb{Z}/n\mathbb{Z}$, greedy sliding-window basis selection, and the characteristic-2 identity $\operatorname{perm} = \det$, we prove a general directional degree-resistance theorem for $\operatorname{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(x^{2^{r+1}-1})$. For every prime $n \ge 1024$ and $r = \lfloor \sqrt{n} \rfloor$, this yields a single trace monomial with disperser dimension $k_n \le 2\sqrt{2}\,n^{3/4} + O(\sqrt{n})$ (improving on Ben-Sasson and Kopparty's $O(n^{4/5})$ subspace-polynomial bound without external extractors) and arbitrary-depth lower bound $C_\wedge(f_n) \ge \frac{3}{2}n - 2\sqrt{2}\,n^{3/4} - O(\sqrt{n})$.

3. Constant-degree single monomials approaching $\frac{3}{2}n$ for all integers $n$: For every integer $M \ge 1$ and explicit constant algebraic degree $d(M) = 4M^2 + 10M + 11$, padding from $n' \equiv 1 \pmod{(2M+2)!}$ yields a single trace monomial family for every integer $n \ge C_0(M)$ satisfying $C_\wedge(f_{n,M}) \ge (\frac{3}{2} - \frac{1}{M})n - C_0(M)$.

4. Sink-gate lower bounds surpassing $\frac{3}{2}n$: For circuits whose top $q$ AND gates do not feed into other AND gates, directional affine resistance gives $C_\wedge \ge \frac{4}{3}n + q - k$ at arbitrary depth, while $(k, 2^{D-1})$-directional degree resistance gives the zero-penalty bound $C_\wedge \ge \frac{3}{2}n + q - k$ at multiplicative depth at most $D$. On prime $n \ge 1024$, our single monomial strictly surpasses $\frac{3}{2}n$ whenever $q > k_n$ up to depth $D \approx \frac{1}{2}\log_2 n$.

## Notes for ECCC form

- Repository: https://github.com/ArseniyVarlamov/trace-monomial-multiplicative-complexity
- Zenodo DOI: https://doi.org/10.5281/zenodo.25254660
- No endorsement is required on ECCC.
