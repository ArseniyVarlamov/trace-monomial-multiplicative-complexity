# IACR Cryptology ePrint Archive Submission Kit

Portal: https://eprint.iacr.org/submit
Category: Foundations (or Symmetric-key cryptography / Circuit complexity)
File to upload: `paper/main.pdf`

## Title

Multiplicative Complexity Lower Bounds for Single Trace Monomials via Right-Ideal Ore Iteration

## Author

Arseniy Varlamov (Central University)
Email: arceniyvarlamov@gmail.com

## Keywords

multiplicative complexity, Boolean functions, trace monomials, directional affine dispersers, skew polynomials, formal verification, Lean 4

## Abstract (plain text with standard LaTeX math)

The multiplicative complexity C_AND(f) of a Boolean function f : F_2^n -> F_2 is the minimum number of binary AND gates in a circuit over the basis {AND, XOR, 1} computing f, a central efficiency metric in multi-party computation, homomorphic encryption, and zero-knowledge protocols. Following the recent preprint of Braulov et al. (arXiv:2612.22834, December 2026) proving C_AND(f_n) >= (3/2)n - O(log n) via external directional affine dispersers of algebraic degree Omega(n / log n) without formal verification, we give the first completely self-contained, zero-black-box, and machine-checked (Lean 4) proof of explicit single-output multiplicative complexity lower bounds surpassing n - 1, using single trace monomials Tr_{F_{2^n}/F_2}(x^{2^d - 1}).

All results are accompanied by complete proofs and a machine-checked Lean 4 formalization using only Lean's standard axioms. First, we prove a degree-3 sharpness barrier showing that no Boolean function of algebraic degree at most 3 can be a k-directional affine disperser for k <= floor((n+1)/2), capping the directional-disperser method at n - 1 on all cubics. Matching this minimum, we prove that the single degree-4 trace monomial Tr(x^{15}) satisfies C_AND(Tr(x^{15})) >= (11/10)n - 4.6 for every odd n >= 33 (and extends by one-bit padding to all integers n >= 33). Second, using right-ideal Ore iteration in the Frobenius skew polynomial ring F_{2^n}[tau], Dirichlet pigeonhole, greedy sliding-window basis selection, and the characteristic-2 identity perm = det, we prove directional degree resistance for general trace monomials Tr(x^{2^{r+1} - 1}). For every prime n >= 1024 and r = floor(sqrt(n)), this yields a single trace monomial with disperser dimension k_n <= 2*sqrt(2)*n^{3/4} + O(sqrt(n)) and arbitrary-depth bound C_AND(f_n) >= (3/2)n - 2*sqrt(2)*n^{3/4} - O(sqrt(n)). Third, for every M >= 1 and constant algebraic degree d = 4M^2 + 10M + 11, padding from n' = 1 mod (2M+2)! yields a single trace monomial family for every integer n >= C_0(M) requiring C_AND(f_{n,M}) >= (3/2 - 1/M)n - C_0(M). Finally, for circuits whose top q AND gates are sink gates, we prove C_AND >= (4/3)n + q - k at arbitrary depth for directional affine-resistant functions and the zero-penalty bound C_AND >= (3/2)n + q - k at multiplicative depth D for (k, 2^{D-1})-directional degree-resistant functions, strictly surpassing (3/2)n whenever q > k.

## Notes

- IACR ePrint does not require endorsement and typically posts vetted preprints within 1 to 2 business days.
- Include the GitHub repository URL and Zenodo DOI in the paper or submission comment once published.
