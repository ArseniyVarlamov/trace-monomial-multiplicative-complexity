# ECCC Submission Metadata (https://eccc.weizmann.ac.il/)

Title:
Multiplicative Complexity Lower Bounds for Single Trace Monomials via Right-Ideal Ore Iteration

Authors:
Arseniy Varlamov (Central University)
Email: arceniyvarlamov@gmail.com

Primary Topic:
Circuit complexity

Secondary Topics:
Algebraic and arithmetic complexity, Pseudorandomness and derandomization

Keywords:
multiplicative complexity, Boolean circuits, directional affine dispersers, skew polynomials, finite fields, Lean 4

Comments:
17 pages. All 19 main theorems are formally machine-checked in Lean 4 (v4.33.1 + Mathlib, zero sorry, standard axioms only). Code and Lean 4 proofs: https://github.com/ArseniyVarlamov/trace-monomial-multiplicative-complexity (Zenodo DOI: https://doi.org/10.5281/zenodo.25254659)

Abstract (plain LaTeX):
The multiplicative complexity $C_\wedge(f)$ of a Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ is the minimum number of binary AND gates in an $\{\wedge, \oplus, 1\}$-circuit computing $f$. Recently, Braulov, Chukhin, Kulikov, Levitskii, Levtsov, Mihajlin, and Smal (2026) broke the long-standing $n - 1$ lower bound by showing that every $k$-directional affine disperser satisfies $C_\wedge(f) \ge \frac{3}{2}n - k$, obtaining $C_\wedge(f_n) \ge \frac{3}{2}n - O(\log n)$ via the polynomial-time dispersers of Li and Zhong (CCC 2024), which have algebraic degree $\Omega(n / \log n)$.

We study explicit single trace monomials $\mathrm{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(x^{2^d - 1})$ in this framework and prove five results. First, we establish a degree-3 sharpness barrier: no Boolean function of algebraic degree at most $3$ is a $k$-directional affine disperser for any $k \le \lfloor (n+1)/2 \rfloor$, capping the directional-disperser lower bound at $n - 1$ on all cubic functions. Second, matching this minimum degree, we prove that the single degree-4 monomial $\mathrm{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(x^{15})$ is $(\lfloor (2n+18)/5 \rfloor + 1)$-directional affine-resistant for every odd $n \ge 33$, yielding $C_\wedge(\mathrm{Tr}(x^{15})) \ge \frac{11}{10}n - 4.6$ (and $C_\wedge \ge n$ for all odd $n \ge 33$, extended by one-bit padding to all integers $n \ge 33$). Third, introducing right-ideal Ore iteration in the Frobenius skew polynomial ring $\mathbb{F}_{2^n}[\tau]$ together with Dirichlet pigeonhole, greedy sliding-window basis selection, and the characteristic-2 identity $\mathrm{perm} = \det$, we prove directional degree resistance for $\mathrm{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(x^{2^{r+1}-1})$. For every prime $n \ge 1024$ and $r = \lfloor \sqrt{n} \rfloor$, this yields a single trace monomial with disperser dimension $k_n \le 2\sqrt{2}\,n^{3/4} + O(\sqrt{n})$ (improving on Ben-Sasson and Kopparty's $O(n^{4/5})$ subspace-polynomial bound) and arbitrary-depth lower bound $C_\wedge(f_n) \ge \frac{3}{2}n - 2\sqrt{2}\,n^{3/4} - O(\sqrt{n})$. Fourth, for every integer $M \ge 1$ and constant algebraic degree $d(M) = 4M^2 + 10M + 11$, padding from $n' \equiv 1 \pmod{(2M+2)!}$ yields a single trace monomial family for every integer $n \ge C_0(M)$ satisfying $C_\wedge(f_{n,M}) \ge (\frac{3}{2} - \frac{1}{M})n - C_0(M)$. Finally, for circuits whose top $q$ AND gates are sink gates, directional affine resistance gives $C_\wedge \ge \frac{4}{3}n + q - k$ at arbitrary depth, while $(k, 2^{D-1})$-directional degree resistance gives the zero-penalty bound $C_\wedge \ge \frac{3}{2}n + q - k$ at multiplicative depth at most $D$, strictly surpassing $\frac{3}{2}n$ whenever $q > k$ (up to depth $D \approx \frac{1}{2}\log_2 n$ on prime $n$). All theorems in this paper are formally machine-checked in Lean 4 using only the standard axioms [propext, Classical.choice, Quot.sound].
