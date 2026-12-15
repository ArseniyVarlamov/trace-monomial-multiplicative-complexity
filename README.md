# Multiplicative Complexity Lower Bounds for Single Trace Monomials via Right-Ideal Ore Iteration

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25254659.svg)](https://doi.org/10.5281/zenodo.25254659)

This repository contains the full preprint (`paper/main.pdf`, source in `paper/main.tex`) and the first completely self-contained, zero-black-box, machine-checked Lean 4 formalization (`lean/TraceMonomialMC/`) proving unconditional single-output multiplicative complexity lower bounds surpassing $n - 1$ via explicit single trace monomials $\operatorname{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(x^{2^d - 1})$.

Author: Arseniy Varlamov (Central University, `arceniyvarlamov@gmail.com`)
Zenodo DOI (latest version): https://doi.org/10.5281/zenodo.25254659 (v1.0.1: https://doi.org/10.5281/zenodo.25255527)

## Summary of Verified Results

Building on the directional affine disperser framework introduced for multiplicative complexity by Braulov, Chukhin, Kulikov, Levitskii, Levtsov, Mihajlin, and Smal (arXiv:2612.22834, December 2026), we prove and formally verify five main results:

1. **Degree-3 sharpness barrier** (`QuarticTraceMC.cubic_not_directionalDisperser`, `cubic_directional_disperser_capped_at_n_sub_one`). No Boolean function of algebraic degree at most 3 on $\mathbb{F}_2^n$ is a $k$-directional affine disperser for any $k \le \lfloor (n+1)/2 \rfloor$. Consequently, the directional affine disperser bound $3n \le 2(s + k)$ cannot exceed $n - 1$ for any cubic function, so algebraic degree 4 is minimal.
2. **Minimal constant degree 4** (`QuarticTraceMC.tr15_multiplicative_complexity_ge_eleven_tenths`, `tr15_sink_gate_lower_bound`, `tr15_all_n_ge_33_lower_bound`, `friendly_thug_52_bound`). For every odd $n \ge 33$, the single degree-4 trace monomial $\operatorname{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(x^{15})$ is $(\lfloor(2n+18)/5\rfloor + 1)$-directional affine-resistant, yielding $11n \le 10s + 46$ and $s \ge n$ for arbitrary-depth circuits, and $14n + 15q \le 15s + 69$ for circuits with $q$ top sink gates. Padding one coordinate extends the degree-4 family to every integer $n \ge 33$ with $11n \le 10s + 57$ (and $s \ge n$ for all odd $n \ge 33$ and all even $n \ge 48$, including the explicit $n = 52$ instantiation $C_\wedge(f_{52}) \ge 52$ in Corollary 4.5, dedicated to FRIENDLY THUG 52 NGG).
3. **Right-ideal Ore iteration and an $O(n^{3/4})$ single-monomial disperser** (`GeneralDegreeTraceOre.short_window_full_rank`, `tr_mersenne_isDirectionalDegResistant`, `prime_n_single_monomial_three_halves_minus_n_three_fourths`). Using skew polynomial arithmetic in $\mathbb{F}_{2^n}[\tau]$, Dirichlet pigeonhole on $\mathbb{Z}/n\mathbb{Z}$, greedy sliding-window basis selection, and the characteristic-2 identity $\operatorname{perm} = \det$, we prove that for every prime $n \ge 1024$ and $r = \lfloor\sqrt{n}\rfloor$, the single monomial $\operatorname{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(x^{2^{r+1}-1})$ is $(k_n, r - 1)$-directional degree-resistant with $k_n \le 2\lfloor\sqrt{n(2\lfloor\sqrt{n}\rfloor + 4)}\rfloor + \lfloor\sqrt{n}\rfloor = 2\sqrt{2}\,n^{3/4} + O(\sqrt{n})$. This yields $C_\wedge(f_n) \ge \frac{3}{2}n - 2\sqrt{2}\,n^{3/4} - O(\sqrt{n})$ at arbitrary depth without external extractor constructions.
4. **Constant-degree single monomials approaching $\frac{3}{2}n$ for all integers $n$** (`GeneralDegreeTraceOre.const_degree_single_monomial_approaches_three_halves`). For every integer $M \ge 1$ and constant algebraic degree $d = 4M^2 + 10M + 11$, padding from $n' \equiv 1 \pmod{(2M+2)!}$ produces a single trace monomial family for every integer $n \ge C_0(M)$ satisfying $(3M - 2)n \le 2Ms + 2MC_0(M)$, i.e., $C_\wedge(f_{n,M}) \ge (\frac{3}{2} - \frac{1}{M})n - C_0(M)$.
5. **Zero-penalty depth-$D$ sink-gate lower bound surpassing $\frac{3}{2}n$** (`GeneralDegreeTraceOre.depth_D_sink_gate_mc_lower_bound`). For any $(k, 2^{D-1})$-directional degree-resistant function and any circuit of multiplicative depth at most $D \ge 1$ with $q$ top sink gates, $3n + 2q \le 2(s + k)$, strictly exceeding $\frac{3}{2}n$ whenever $q > k$. On prime $n \ge 1024$, this applies to $\operatorname{Tr}(x^{2^{\lfloor\sqrt{n}\rfloor+1}-1})$ up to depth $D \approx \frac{1}{2}\log_2 n$.

## Repository Layout

- `paper/main.pdf`: Compiled 26-page preprint containing complete human-readable proofs and a theorem-to-Lean cross-reference table.
- `paper/main.tex`, `paper/references.bib`: LaTeX source and BibTeX bibliography.
- `lean/TraceMonomialMC/QuarticTraceLowerBound.lean` (3,390 lines): Circuits, 2-point affine restriction, directional disperser and sink-gate lower bounds, cyclic-gap uniqueness, Gap Lemma, $\operatorname{Tr}(x^{15})$ lower bounds, the explicit $n = 52$ bound (`friendly_thug_52_bound`), and the degree-3 sharpness wall.
- `lean/TraceMonomialMC/GeneralDegreeOreLowerBound.lean` (4,554 lines): Skew polynomial ring $K[\tau]$, right-ideal Ore iteration, Short-Window Full-Rank Theorem, greedy sliding-window bridge, general Lucas telescoping, master directional degree-resistance theorem, depth-$D$ sink-gate bound, and the prime-$n$ and constant-degree main theorems.
- `lean/VerifyAxioms.lean`: Prints the exact Lean axiom dependencies of all 20 main theorems.
- `scripts/verify.sh`: End-to-end verification script (zero-`sorry` check, `lake build`, and automated axiom audit).

## Reproducing Verification

Requires Lean 4.33.1 via `elan` (configured automatically by `lean/lean-toolchain`).

```bash
cd lean
lake exe cache get
cd ..
bash scripts/verify.sh
```

To rebuild the PDF from LaTeX source:

```bash
cd paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

All 20 main theorems compile with zero `sorry` and zero warnings, and depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

## Citation

See `CITATION.cff`, or cite the preprint directly:

```bibtex
@misc{Varlamov26TraceMC,
  author = {Arseniy Varlamov},
  title  = {Multiplicative Complexity Lower Bounds for Single Trace Monomials via Right-Ideal Ore Iteration},
  year   = {2026},
  month  = dec,
  doi    = {10.5281/zenodo.25254659},
  url    = {https://doi.org/10.5281/zenodo.25254659},
  note   = {Preprint and Lean 4 formalization}
}
```
