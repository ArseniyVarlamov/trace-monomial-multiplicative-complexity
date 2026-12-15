import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import TraceMonomialMC.QuarticTraceLowerBound

/-!
# General-Degree Trace Monomial Lower Bounds via Right-Ideal Ore Iteration

This module formalizes directional degree resistance and multiplicative complexity
lower bounds for single trace monomials `Tr_{𝔽_{2^n}/𝔽_2}(x^{2^d - 1})`:

1. Skew polynomial ring `K[τ]` and right-ideal Ore iteration (`rightIdeal_ore_iteration`,
   `short_window_full_rank`).
2. General Lucas telescoping (`lucas_mersenne_deriv`), characteristic-2 permanent = determinant,
   greedy sliding-window basis selection (`greedy_sliding_window_basis`), and the master
   directional degree-resistance theorem (`tr_mersenne_isDirectionalDegResistant`).
3. Zero-penalty depth-`D` sink-gate lower bound (`depth_D_sink_gate_mc_lower_bound`):
   `3 * n + 2 * q ≤ 2 * (s + k)` whenever `f` is `(k, 2^(D-1))`-directional degree-resistant.
4. Prime-`n` single monomial (`prime_n_single_monomial_three_halves_minus_n_three_fourths`):
   for every prime `n ≥ 1024`, `k_n ≤ 2 * √(n * (2 * √n + 4)) + √n = O(n^{3/4})`,
   giving `3 * n ≤ 2 * (s + k_n)` at arbitrary depth and `3 * n + 2 * q ≤ 2 * (s + k_n)`
   for depth `D` with `2^(D - 1) ≤ √n - 1`.
5. Constant-degree single monomial for all integers `n`
   (`const_degree_single_monomial_approaches_three_halves`):
   for every `M ≥ 1`, explicit constant degree `d = 4 * M^2 + 10 * M + 11`, and every
   integer `n ≥ C₀(M)`, `(3 * M - 2) * n ≤ 2 * M * s + 2 * M * C₀(M)`.
-/

namespace GeneralDegreeTraceOre

open scoped BigOperators Polynomial
open Polynomial Finset QuarticTraceMC

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Skew Polynomial Ring `K[τ]` (Frobenius Twisted Multiplication on `K[X]`) -/

section SkewPoly

variable {K : Type*} [Field K] [CharP K 2]

/-- Skew multiplication `(∑ a_i τ^i) * (∑ b_j τ^j) = ∑ a_i b_j^{2^i} τ^{i+j}` on `K[X]`. -/
noncomputable def skewMul (f g : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    ∑ j ∈ Finset.range (g.natDegree + 1),
      C (f.coeff i * (g.coeff j) ^ (2 ^ i)) * X ^ (i + j)

/-- Evaluation of a skew polynomial `f = ∑ a_i τ^i` as the linearized map `x ↦ ∑ a_i x^{2^i}`. -/
noncomputable def skewEval (f : K[X]) (x : K) : K :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ (2 ^ i)

omit [CharP K 2] in
lemma skewMul_coeff (f g : K[X]) (k : ℕ) :
    (skewMul f g).coeff k =
      ∑ p ∈ Finset.antidiagonal k, f.coeff p.1 * (g.coeff p.2) ^ (2 ^ p.1) := by
  unfold skewMul
  simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  -- Reindex `∑ i < df+1, ∑ j < dg+1, if k = i + j then ... else 0` to `antidiagonal k`
  have h1 :
      (∑ i ∈ Finset.range (f.natDegree + 1),
        ∑ j ∈ Finset.range (g.natDegree + 1),
          f.coeff i * (g.coeff j) ^ (2 ^ i) * (if k = i + j then (1 : K) else 0)) =
      ∑ p ∈ (Finset.range (f.natDegree + 1) ×ˢ Finset.range (g.natDegree + 1)),
        if p.1 + p.2 = k then f.coeff p.1 * (g.coeff p.2) ^ (2 ^ p.1) else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i + j = k
    · rw [if_pos h.symm, if_pos h, mul_one]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  rw [h1, ← Finset.sum_filter]
  -- Compare filtered rectangle with `antidiagonal k` via `sum_subset_zero_on_sdiff` or `sum_bij`
  have hsub :
      ((Finset.range (f.natDegree + 1) ×ˢ Finset.range (g.natDegree + 1)).filter
        (fun p => p.1 + p.2 = k)) ⊆ Finset.antidiagonal k := by
    intro p hp
    rw [Finset.mem_antidiagonal]
    exact (Finset.mem_filter.mp hp).2
  refine Finset.sum_subset hsub fun p hp hnot => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnot
  have hor : f.natDegree < p.1 ∨ g.natDegree < p.2 := by
    by_contra h
    push Not at h
    exact hnot ⟨⟨by omega, by omega⟩, hp⟩
  rcases hor with h1 | h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]

omit [CharP K 2] in
lemma skewMul_coeff_range (f g : K[X]) (k : ℕ) :
    (skewMul f g).coeff k =
      ∑ i ∈ Finset.range (k + 1), f.coeff i * (g.coeff (k - i)) ^ (2 ^ i) := by
  rw [skewMul_coeff]
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [Finset.mem_range]; omega
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_antidiagonal] at hp₁ hp₂
    ext
    · exact h
    · omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨(i, k - i), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have : p.2 = k - p.1 := by omega
    rw [this]

omit [CharP K 2] in
lemma skewMul_zero (f : K[X]) : skewMul f 0 = 0 := by
  ext k; rw [skewMul_coeff, coeff_zero]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [coeff_zero, zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]

omit [CharP K 2] in
lemma zero_skewMul (g : K[X]) : skewMul 0 g = 0 := by
  ext k; rw [skewMul_coeff, coeff_zero]
  refine Finset.sum_eq_zero fun p _ => by rw [coeff_zero, zero_mul]

omit [CharP K 2] in
lemma skewMul_one (f : K[X]) : skewMul f 1 = f := by
  ext k; rw [skewMul_coeff_range]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i hi hik
    have hlt : i < k := by have := Finset.mem_range.mp hi; omega
    have hne : k - i ≠ 0 := by omega
    rw [coeff_one, if_neg hne, zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot

omit [CharP K 2] in
lemma one_skewMul (g : K[X]) : skewMul 1 g = g := by
  ext k; rw [skewMul_coeff_range]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    rw [coeff_one, if_neg hi0, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot

omit [CharP K 2] in
lemma skewMul_add_left (f₁ f₂ g : K[X]) :
    skewMul (f₁ + f₂) g = skewMul f₁ g + skewMul f₂ g := by
  ext k
  rw [coeff_add, skewMul_coeff, skewMul_coeff, skewMul_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by rw [coeff_add, add_mul]

lemma skewMul_add_right (f g₁ g₂ : K[X]) :
    skewMul f (g₁ + g₂) = skewMul f g₁ + skewMul f g₂ := by
  ext k
  rw [coeff_add, skewMul_coeff, skewMul_coeff, skewMul_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by
    rw [coeff_add, charTwo_add_pow_two_pow, mul_add]

omit [CharP K 2] in
lemma skewMul_C_left (c : K) (g : K[X]) : skewMul (C c) g = C c * g := by
  ext k; rw [skewMul_coeff_range, coeff_C_mul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0; rw [coeff_C, if_neg hi0, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot

omit [CharP K 2] in
lemma skewMul_X_pow_left (s : ℕ) (g : K[X]) :
    (skewMul (X ^ s) g).coeff k = if s ≤ k then (g.coeff (k - s)) ^ (2 ^ s) else 0 := by
  rw [skewMul_coeff_range]
  split_ifs with hs
  · rw [Finset.sum_eq_single s]
    · rw [coeff_X_pow_self, one_mul]
    · intro i _ his; rw [coeff_X_pow, if_neg his, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_X_pow, if_neg (by omega), zero_mul]

omit [CharP K 2] in
lemma skewMul_X_pow_right (f : K[X]) (s : ℕ) :
    skewMul f (X ^ s) = f * X ^ s := by
  ext k
  rw [skewMul_coeff_range, coeff_mul_X_pow']
  split_ifs with hs
  · rw [Finset.sum_eq_single (k - s)]
    · have : k - (k - s) = s := by omega
      rw [this, coeff_X_pow_self, one_pow, mul_one]
    · intro i hi hne
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne' : k - i ≠ s := by omega
      rw [coeff_X_pow, if_neg hne', zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne' : k - i ≠ s := by omega
    rw [coeff_X_pow, if_neg hne', zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]

lemma skewMul_assoc (f g h : K[X]) :
    skewMul (skewMul f g) h = skewMul f (skewMul g h) := by
  ext k
  rw [skewMul_coeff_range, skewMul_coeff_range]
  simp_rw [skewMul_coeff_range, charTwo_sum_pow_two_pow, Finset.sum_mul, Finset.mul_sum]
  -- LHS: `∑ r ≤ k, ∑ i ≤ r, f_i * g_{r-i}^{2^i} * h_{k-r}^{2^r}`
  -- RHS: `∑ i ≤ k, ∑ j ≤ k - i, f_i * (g_j * h_{k-i-j}^{2^j})^{2^i}`
  have hlhs :
      (∑ r ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (r + 1),
        f.coeff i * (g.coeff (r - i)) ^ (2 ^ i) * (h.coeff (k - r)) ^ (2 ^ r)) =
      ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k),
        f.coeff p.1 * (g.coeff p.2) ^ (2 ^ p.1) * (h.coeff (k - p.1 - p.2)) ^ (2 ^ (p.1 + p.2)) := by
    trans ∑ x ∈ (Finset.range (k + 1)).sigma (fun r => Finset.range (r + 1)),
        f.coeff x.2 * (g.coeff (x.1 - x.2)) ^ (2 ^ x.2) * (h.coeff (k - x.1)) ^ (2 ^ x.1)
    · exact (Finset.sum_sigma (Finset.range (k + 1)) (fun r => Finset.range (r + 1))
        (fun x => f.coeff x.2 * (g.coeff (x.1 - x.2)) ^ (2 ^ x.2) * (h.coeff (k - x.1)) ^ (2 ^ x.1))).symm
    refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
      have h1 : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have h2 : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd heq
      have h3 : x₁.1 = x₂.1 := by omega
      exact Sigma.ext h3 (heq_of_eq h1)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
      · exact Prod.ext rfl (by dsimp only; omega)
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
      dsimp only
      have h1 : x.2 + (x.1 - x.2) = x.1 := by omega
      have h2 : k - x.2 - (x.1 - x.2) = k - x.1 := by omega
      rw [h1, h2]
  have hrhs :
      (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
        f.coeff i * (g.coeff j * (h.coeff (k - i - j)) ^ (2 ^ j)) ^ (2 ^ i)) =
      ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k),
        f.coeff p.1 * (g.coeff p.2) ^ (2 ^ p.1) * (h.coeff (k - p.1 - p.2)) ^ (2 ^ (p.1 + p.2)) := by
    trans ∑ x ∈ (Finset.range (k + 1)).sigma (fun i => Finset.range (k - i + 1)),
        f.coeff x.1 * (g.coeff x.2 * (h.coeff (k - x.1 - x.2)) ^ (2 ^ x.2)) ^ (2 ^ x.1)
    · exact (Finset.sum_sigma (Finset.range (k + 1)) (fun i => Finset.range (k - i + 1))
        (fun x => f.coeff x.1 * (g.coeff x.2 * (h.coeff (k - x.1 - x.2)) ^ (2 ^ x.2)) ^ (2 ^ x.1))).symm
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro x₁ _ x₂ _ heq
      exact Sigma.ext (congrArg Prod.fst heq) (heq_of_eq (congrArg Prod.snd heq))
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
    · intro x _
      dsimp only
      rw [mul_pow, ← pow_mul, ← pow_add, add_comm x.2 x.1, mul_assoc]
  rw [hlhs, hrhs]

omit [CharP K 2] in
lemma skewMul_natDegree_and_ne_zero {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    skewMul f g ≠ 0 ∧ (skewMul f g).natDegree = f.natDegree + g.natDegree := by
  have htop : (skewMul f g).coeff (f.natDegree + g.natDegree) =
      f.leadingCoeff * g.leadingCoeff ^ (2 ^ f.natDegree) := by
    rw [skewMul_coeff_range]
    rw [Finset.sum_eq_single f.natDegree]
    · have hsub : f.natDegree + g.natDegree - f.natDegree = g.natDegree := by omega
      rw [hsub]; rfl
    · intro i hi hne
      have hi_le : i ≤ f.natDegree + g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hgt : f.natDegree < i
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      · have hgt2 : g.natDegree < f.natDegree + g.natDegree - i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt2,
            zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have htop_ne : (skewMul f g).coeff (f.natDegree + g.natDegree) ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)
      (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hg))
  have hne : skewMul f g ≠ 0 := fun h0 => htop_ne (by rw [h0, coeff_zero])
  have hle : (skewMul f g).natDegree ≤ f.natDegree + g.natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [skewMul_coeff_range]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hgt : f.natDegree < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    · have hgt2 : g.natDegree < k - i := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt2,
          zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]
  have hge : f.natDegree + g.natDegree ≤ (skewMul f g).natDegree :=
    Polynomial.le_natDegree_of_ne_zero htop_ne
  exact ⟨hne, le_antisymm hle hge⟩

omit [CharP K 2] in
lemma skewMul_ne_zero {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) : skewMul f g ≠ 0 :=
  (skewMul_natDegree_and_ne_zero hf hg).1

omit [CharP K 2] in
lemma natDegree_skewMul {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (skewMul f g).natDegree = f.natDegree + g.natDegree :=
  (skewMul_natDegree_and_ne_zero hf hg).2

omit [CharP K 2] in
lemma natDegree_skewMul_le (f g : K[X]) :
    (skewMul f g).natDegree ≤ f.natDegree + g.natDegree := by
  by_cases hf : f = 0
  · subst hf; rw [zero_skewMul, natDegree_zero]; omega
  · by_cases hg : g = 0
    · subst hg; rw [skewMul_zero, natDegree_zero]; omega
    · rw [natDegree_skewMul hf hg]

omit [CharP K 2] in
lemma skewEval_eq_sum_of_natDegree_le (f : K[X]) {d : ℕ} (hd : f.natDegree ≤ d) (x : K) :
    skewEval f x = ∑ i ∈ Finset.range (d + 1), f.coeff i * x ^ (2 ^ i) := by
  unfold skewEval
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
  rw [Finset.mem_range] at hnot
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

omit [CharP K 2] in
lemma skewEval_add (f g : K[X]) (x : K) :
    skewEval (f + g) x = skewEval f x + skewEval g x := by
  set d := max f.natDegree g.natDegree
  have h1 : (f + g).natDegree ≤ d := Polynomial.natDegree_add_le f g
  rw [skewEval_eq_sum_of_natDegree_le (f + g) h1,
      skewEval_eq_sum_of_natDegree_le f (le_max_left _ _),
      skewEval_eq_sum_of_natDegree_le g (le_max_right _ _),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by rw [coeff_add, add_mul]

omit [CharP K 2] in
lemma skewEval_zero (x : K) : skewEval (0 : K[X]) x = 0 := by
  unfold skewEval; simp

omit [CharP K 2] in
lemma skewEval_at_zero (f : K[X]) : skewEval f 0 = 0 := by
  unfold skewEval
  refine Finset.sum_eq_zero fun i _ => by rw [zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]

omit [CharP K 2] in
lemma linPoly_natDegree_le (α : ℕ → K) (d : ℕ) : (linPoly α d).natDegree ≤ 2 ^ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  unfold linPoly; rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : 2 ^ j ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hj_le
  rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

omit [CharP K 2] in
lemma skewEval_linPoly (α : ℕ → K) (d : ℕ) (x : K) :
    (linPoly α d).eval x = skewEval (∑ j ∈ Finset.range (d + 1), C (α j) * X ^ j) x := by
  let f : K[X] := ∑ j ∈ Finset.range (d + 1), C (α j) * X ^ j
  have hdeg : f.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    dsimp only [f]
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have hcoeff : ∀ j ≤ d, f.coeff j = α j := fun j hj => by
    dsimp only [f]
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro i _ hij; rw [coeff_C_mul, coeff_X_pow, if_neg hij.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [skewEval_eq_sum_of_natDegree_le f hdeg]
  unfold linPoly
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hcoeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

lemma skewEval_skewMul (f g : K[X]) (x : K) :
    skewEval (skewMul f g) x = skewEval f (skewEval g x) := by
  rw [skewEval_eq_sum_of_natDegree_le (skewMul f g) (natDegree_skewMul_le f g)]
  unfold skewEval
  have hpow : ∀ i : ℕ, (∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * x ^ (2 ^ j)) ^ (2 ^ i) =
      ∑ j ∈ Finset.range (g.natDegree + 1), (g.coeff j) ^ (2 ^ i) * x ^ (2 ^ (i + j)) := fun i => by
    rw [charTwo_sum_pow_two_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_add, add_comm j i]
  simp_rw [hpow, Finset.mul_sum]
  -- Expand LHS using `skewMul_coeff_range`
  trans ∑ i ∈ Finset.range (f.natDegree + 1), ∑ j ∈ Finset.range (g.natDegree + 1),
      f.coeff i * ((g.coeff j) ^ (2 ^ i) * x ^ (2 ^ (i + j)))
  · simp_rw [skewMul_coeff_range, Finset.sum_mul]
    trans ∑ s ∈ (Finset.range (f.natDegree + g.natDegree + 1)).sigma (fun r => Finset.range (r + 1)),
        f.coeff s.2 * (g.coeff (s.1 - s.2)) ^ (2 ^ s.2) * x ^ (2 ^ s.1)
    · exact (Finset.sum_sigma (Finset.range (f.natDegree + g.natDegree + 1)) (fun r => Finset.range (r + 1))
        (fun s => f.coeff s.2 * (g.coeff (s.1 - s.2)) ^ (2 ^ s.2) * x ^ (2 ^ s.1))).symm
    trans ∑ p ∈ (Finset.range (f.natDegree + 1) ×ˢ Finset.range (g.natDegree + 1)),
        f.coeff p.1 * (g.coeff p.2) ^ (2 ^ p.1) * x ^ (2 ^ (p.1 + p.2))
    · refine Finset.sum_bij_ne_zero (fun s _ _ => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
      · intro s hs hnz
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs
        have hfi : f.coeff s.2 ≠ 0 := fun h => hnz (by rw [h, zero_mul, zero_mul])
        have hgj : g.coeff (s.1 - s.2) ≠ 0 := fun h => hnz (by
          rw [h, zero_pow (pow_ne_zero _ (by norm_num)), mul_zero, zero_mul])
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hfi),
               Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hgj)⟩
      · intro s₁ hs₁ _ s₂ hs₂ _ heq
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs₁ hs₂
        have h1 : s₁.2 = s₂.2 := congrArg Prod.fst heq
        have h2 : s₁.1 - s₁.2 = s₂.1 - s₂.2 := congrArg Prod.snd heq
        exact Sigma.ext (by omega) (heq_of_eq h1)
      · intro p hp hnz
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
        · intro h0; apply hnz
          have h1 : p.1 + p.2 - p.1 = p.2 := by omega
          simpa [h1] using h0
        · exact Prod.ext rfl (by dsimp only; omega)
      · intro s hs _
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs
        have hadd : s.2 + (s.1 - s.2) = s.1 := by omega
        simp [hadd]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rfl

lemma skewEval_X_pow_sub_one [Fintype K] {n : ℕ} (hcard : Fintype.card K = 2 ^ n) (x : K) :
    skewEval (X ^ n - 1 : K[X]) x = 0 := by
  have hsub : (X ^ n - 1 : K[X]) = X ^ n + 1 := charTwo_sub_eq_add _ _
  rw [hsub, skewEval_add]
  have h1 : skewEval (X ^ n : K[X]) x = x ^ (2 ^ n) := by
    rw [skewEval_eq_sum_of_natDegree_le (X ^ n) (natDegree_X_pow_le n)]
    rw [Finset.sum_eq_single n]
    · rw [coeff_X_pow_self, one_mul]
    · intro i _ hin; rw [coeff_X_pow, if_neg hin, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have h2 : skewEval (1 : K[X]) x = x := by
    rw [skewEval_eq_sum_of_natDegree_le (1 : K[X]) (by simp)]
    rw [Nat.zero_add, Finset.sum_range_one]
    simp
  have hfix : x ^ (2 ^ n) = x := by rw [← hcard]; exact FiniteField.pow_card x
  rw [h1, h2, hfix]
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc x + x = 2 * x := by ring
    _ = 0 := by rw [h2K, zero_mul]

/-- Centrality of `X ^ n - 1` in `K[τ]` when `Fintype.card K = 2 ^ n`. -/
lemma skewMul_X_pow_sub_one_comm [Fintype K] {n : ℕ} (hcard : Fintype.card K = 2 ^ n) (g : K[X]) :
    skewMul (X ^ n - 1) g = skewMul g (X ^ n - 1) := by
  have hsub : (X ^ n - 1 : K[X]) = X ^ n + 1 := charTwo_sub_eq_add _ _
  rw [hsub, skewMul_add_left, skewMul_add_right, one_skewMul, skewMul_one]
  congr 1
  ext k
  rw [skewMul_X_pow_left, skewMul_X_pow_right, coeff_mul_X_pow']
  split_ifs with h
  · rw [← hcard]; exact FiniteField.pow_card _
  · rfl

/-- Exact Frobenius inverse twist `frobInvShift n s f`: satisfies `skewMul (X ^ s) (frobInvShift n s f) = skewMul f (X ^ s)`. -/
noncomputable def frobInvShift (n s : ℕ) (f : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C ((f.coeff i) ^ (2 ^ ((n - s % n) % n))) * X ^ i

omit [CharP K 2] in
lemma frobInvShift_coeff [Fintype K] {n : ℕ} (s : ℕ) (f : K[X]) (i : ℕ) :
    (frobInvShift n s f).coeff i = (f.coeff i) ^ (2 ^ ((n - s % n) % n)) := by
  unfold frobInvShift
  rw [finsetSum_coeff]
  by_cases hi : i ≤ f.natDegree
  · rw [Finset.sum_eq_single i]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro j _ hji; rw [coeff_C_mul, coeff_X_pow, if_neg hji.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_pow (pow_ne_zero _ (by norm_num))]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

omit [CharP K 2] in
lemma pow_two_pow_mul_eq_self [Fintype K] {n : ℕ} (hcard : Fintype.card K = 2 ^ n)
    (c : K) (q : ℕ) : c ^ (2 ^ (n * q)) = c := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show n * (q + 1) = n * q + n by ring, pow_add, pow_mul, ih]
    rw [← hcard]; exact FiniteField.pow_card c

omit [CharP K 2] in
lemma skewMul_X_pow_frobInvShift [Fintype K] {n : ℕ} (hn : 0 < n)
    (hcard : Fintype.card K = 2 ^ n) (s : ℕ) (f : K[X]) :
    skewMul (X ^ s) (frobInvShift n s f) = skewMul f (X ^ s) := by
  ext k
  rw [skewMul_X_pow_left, skewMul_X_pow_right, coeff_mul_X_pow']
  split_ifs with h
  · rw [frobInvShift_coeff, ← pow_mul, ← pow_add]
    have hdiv : n ∣ ((n - s % n) % n + s) := by
      have hmod := Nat.div_add_mod s n
      have hlt : s % n < n := Nat.mod_lt s hn
      by_cases hs0 : s % n = 0
      · rw [hs0, Nat.sub_zero, Nat.mod_self, zero_add]
        exact ⟨s / n, by omega⟩
      · rw [Nat.mod_eq_of_lt (by omega)]
        refine ⟨s / n + 1, ?_⟩
        calc (n - s % n) + s = n * (s / n) + n := by omega
          _ = n * (s / n + 1) := by ring
    rcases hdiv with ⟨q, hq⟩
    rw [hq]
    exact pow_two_pow_mul_eq_self hcard _ q
  · rfl

omit [CharP K 2] in
lemma frobInvShift_ne_zero [Fintype K] {n : ℕ} (s : ℕ) {f : K[X]} (hf : f ≠ 0) :
    frobInvShift n s f ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : K[X] => p.coeff f.natDegree) h0
  rw [coeff_zero, frobInvShift_coeff] at h1
  exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf) h1

omit [CharP K 2] in
lemma frobInvShift_natDegree [Fintype K] {n : ℕ} (s : ℕ) (f : K[X]) :
    (frobInvShift n s f).natDegree = f.natDegree := by
  by_cases hf : f = 0
  · subst hf
    have h0 : frobInvShift n s (0 : K[X]) = 0 := by
      ext i; rw [frobInvShift_coeff, coeff_zero, zero_pow (pow_ne_zero _ (by norm_num))]
    rw [h0]
  · apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [frobInvShift_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk,
          zero_pow (pow_ne_zero _ (by norm_num))]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [frobInvShift_coeff]
      exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf)

/-- Right Euclidean division by the monic central skew polynomial `X ^ n - 1`:
if `skewEval h x = 0` for ALL `x : K` (`card K = 2 ^ n`), then `h = skewMul A (X ^ n - 1)`. -/
lemma exists_skewMul_X_pow_sub_one_of_skewEval_zero [Fintype K] {n : ℕ} (hn : 0 < n)
    (hcard : Fintype.card K = 2 ^ n) (h : K[X]) (hzero : ∀ x : K, skewEval h x = 0) :
    ∃ A : K[X], h = skewMul A (X ^ n - 1) := by
  -- First prove Euclidean division `h = skewMul A (X ^ n - 1) + R` with `R = 0 ∨ R.natDegree < n`
  have hdiv : ∀ d : ℕ, ∀ p : K[X], p.natDegree ≤ d →
      ∃ A R : K[X], p = skewMul A (X ^ n - 1) + R ∧ (R = 0 ∨ R.natDegree < n) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p hp
      by_cases hlt : p.natDegree < n
      · exact ⟨0, p, by rw [zero_skewMul, zero_add], Or.inr hlt⟩
      · have hp_ne : p ≠ 0 := fun h0 => hlt (by rw [h0, natDegree_zero]; exact hn)
        let k := p.natDegree - n
        let c := p.leadingCoeff
        let q0 : K[X] := C c * X ^ k
        let p' : K[X] := p + skewMul q0 (X ^ n - 1)
        have hp'_deg : p'.natDegree < p.natDegree := by
          have hq0_skew : skewMul q0 (X ^ n - 1) = C c * X ^ (k + n) + C c * X ^ k := by
            have hsub : (X ^ n - 1 : K[X]) = X ^ n + 1 := charTwo_sub_eq_add _ _
            rw [hsub, skewMul_add_right, skewMul_X_pow_right, skewMul_one]
            dsimp only [q0]
            rw [mul_assoc, ← pow_add]
          have hkn : k + n = p.natDegree := by omega
          have hp'_le : p'.natDegree ≤ p.natDegree - 1 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro m hm
            dsimp only [p']
            rw [coeff_add, hq0_skew, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
            by_cases hmeq : m = p.natDegree
            · subst hmeq
              have hne : k ≠ p.natDegree := by omega
              rw [if_pos hkn.symm, if_neg hne.symm, mul_one, mul_zero, add_zero]
              change p.leadingCoeff + p.leadingCoeff = 0
              have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
              calc p.leadingCoeff + p.leadingCoeff = 2 * p.leadingCoeff := by ring
                _ = 0 := by rw [h2K, zero_mul]
            · have hgt : p.natDegree < m := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
                  if_neg (by omega), if_neg (by omega)]
              ring
          omega
        obtain ⟨A', R, hdecomp, hR⟩ := ih (p.natDegree - 1) (by omega) p' (by omega)
        refine ⟨q0 + A', R, ?_, hR⟩
        rw [skewMul_add_left]
        have hchar2 : ∀ a b : K[X], a + b + b = a := fun a b => by
          ext i; rw [coeff_add, coeff_add]
          have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
          calc a.coeff i + b.coeff i + b.coeff i = a.coeff i + 2 * b.coeff i := by ring
            _ = a.coeff i := by rw [h2K, zero_mul, add_zero]
        calc p = p + skewMul q0 (X ^ n - 1) + skewMul q0 (X ^ n - 1) := (hchar2 p _).symm
          _ = p' + skewMul q0 (X ^ n - 1) := rfl
          _ = (skewMul A' (X ^ n - 1) + R) + skewMul q0 (X ^ n - 1) := by rw [hdecomp]
          _ = skewMul q0 (X ^ n - 1) + skewMul A' (X ^ n - 1) + R := by ring
  obtain ⟨A, R, hdecomp, hR⟩ := hdiv h.natDegree h le_rfl
  have hR_eval : ∀ x : K, skewEval R x = 0 := fun x => by
    have h1 := hzero x
    rw [hdecomp, skewEval_add, skewEval_skewMul, skewEval_X_pow_sub_one hcard,
        skewEval_at_zero, zero_add] at h1
    exact h1
  have hR_zero : R = 0 := by
    rcases hR with rfl | hR_lt
    · rfl
    · by_contra hRne
      let P_lin : K[X] := linPoly (fun i => R.coeff i) R.natDegree
      have hP_deg : P_lin.natDegree < Fintype.card K := by
        have h1 : P_lin.natDegree ≤ 2 ^ R.natDegree := linPoly_natDegree_le _ _
        have h2 : 2 ^ R.natDegree < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hR_lt
        rw [hcard]; omega
      have hP_eval : ∀ x : K, P_lin.eval x = 0 := fun x => by
        dsimp only [P_lin]
        rw [skewEval_linPoly]
        have hsum_eq : (∑ j ∈ Finset.range (R.natDegree + 1), C (R.coeff j) * X ^ j) = R :=
          (Polynomial.as_sum_range_C_mul_X_pow R).symm
        rw [hsum_eq]
        exact hR_eval x
      have hP0 : P_lin = 0 :=
        poly_eq_of_eval_eq_of_natDegree_lt hP_deg (by rw [natDegree_zero, hcard]; positivity)
          (fun x => by rw [hP_eval x, eval_zero])
      have hlead := congrArg (fun p : K[X] => p.coeff (2 ^ R.natDegree)) hP0
      rw [coeff_zero] at hlead
      have hcoeff_P : P_lin.coeff (2 ^ R.natDegree) = R.leadingCoeff := by
        dsimp only [P_lin, linPoly]
        rw [finsetSum_coeff, Finset.sum_eq_single R.natDegree]
        · rw [coeff_C_mul, coeff_X_pow_self, mul_one]; rfl
        · intro j hj hne
          have hpow_ne : 2 ^ R.natDegree ≠ 2 ^ j := fun h =>
            hne (Nat.pow_right_injective (by norm_num) h).symm
          rw [coeff_C_mul, coeff_X_pow, if_neg hpow_ne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      rw [hcoeff_P] at hlead
      exact Polynomial.leadingCoeff_ne_zero.mpr hRne hlead
  exact ⟨A, by rw [hdecomp, hR_zero, add_zero]⟩

end SkewPoly

/-! ## Section 2: Right-Ideal Ore Iteration & Short-Window Full-Rank Theorem (`Lemma R3.3`) -/

section RightIdealOre

/-- Membership in the right ideal `P · K[τ]` of `K[τ]`. -/
def InRightIdeal {K : Type*} [Field K] [CharP K 2] (P F : K[X]) : Prop :=
  ∃ H : K[X], F = skewMul P H

lemma InRightIdeal.add {K : Type*} [Field K] [CharP K 2] {P F₁ F₂ : K[X]}
    (h1 : InRightIdeal P F₁) (h2 : InRightIdeal P F₂) : InRightIdeal P (F₁ + F₂) := by
  rcases h1 with ⟨H₁, rfl⟩; rcases h2 with ⟨H₂, rfl⟩
  exact ⟨H₁ + H₂, (skewMul_add_right P H₁ H₂).symm⟩

lemma InRightIdeal.mul_right {K : Type*} [Field K] [CharP K 2] {P F : K[X]}
    (h : InRightIdeal P F) (G : K[X]) : InRightIdeal P (skewMul F G) := by
  rcases h with ⟨H, rfl⟩
  exact ⟨skewMul H G, skewMul_assoc P H G⟩

lemma InRightIdeal.natDegree_ge {K : Type*} [Field K] [CharP K 2] {P F : K[X]}
    (hP : P ≠ 0) (hF : F ≠ 0) (h : InRightIdeal P F) : P.natDegree ≤ F.natDegree := by
  rcases h with ⟨H, rfl⟩
  have hH : H ≠ 0 := fun h0 => hF (by rw [h0, skewMul_zero])
  rw [natDegree_skewMul hP hH]; omega

/-- **Right-Ore Common Multiple Lemma (`exists_right_ore_pair`):**
For ANY nonzero `B, A : K[X]` over `K = GaloisField 2 n`, there exist nonzero `C, D : K[X]`
with `C.natDegree ≤ A.natDegree`, `D.natDegree ≤ B.natDegree`, and `skewMul B C = skewMul A D`. -/
lemma exists_right_ore_pair {n : ℕ} (hn : n ≠ 0)
    {B A : (GaloisField 2 n)[X]} (hB : B ≠ 0) (hA : A ≠ 0) :
    ∃ C D : (GaloisField 2 n)[X],
      C ≠ 0 ∧ D ≠ 0 ∧
      C.natDegree ≤ A.natDegree ∧ D.natDegree ≤ B.natDegree ∧
      skewMul B C = skewMul A D := by
  let K := GaloisField 2 n
  let dA := A.natDegree
  let dB := B.natDegree
  let ofVec : ∀ m : ℕ, (Fin (m + 1) → K) → K[X] := fun m v =>
    ∑ i : Fin (m + 1), C (v i) * X ^ i.val
  have hofVec_coeff : ∀ (m : ℕ) (v : Fin (m + 1) → K) (k : ℕ),
      (ofVec m v).coeff k = if hk : k < m + 1 then v ⟨k, hk⟩ else 0 := fun m v k => by
    dsimp only [ofVec]
    rw [finsetSum_coeff]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro i _ hne
        have hne' : i.val ≠ k := fun h => hne (Fin.ext h)
        rw [coeff_C_mul, coeff_X_pow, if_neg hne'.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have hofVec_deg : ∀ (m : ℕ) (v : Fin (m + 1) → K), (ofVec m v).natDegree ≤ m := fun m v => by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; rw [hofVec_coeff, dif_neg (by omega)]
  have hofVec_add : ∀ (m : ℕ) (u v : Fin (m + 1) → K),
      ofVec m (u + v) = ofVec m u + ofVec m v := fun m u v => by
    ext k; rw [coeff_add, hofVec_coeff, hofVec_coeff, hofVec_coeff]
    split_ifs <;> simp
  -- Define `F2`-linear map `(Fin (dA + 1) → K) × (Fin (dB + 1) → K) → (Fin (dA + dB + 1) → K)`
  let Φ : ((Fin (dA + 1) → K) × (Fin (dB + 1) → K)) →ₗ[F2] (Fin (dA + dB + 1) → K) :=
    { toFun := fun p k =>
        (skewMul B (ofVec dA p.1) + skewMul A (ofVec dB p.2)).coeff k.val
      map_add' := fun p q => by
        ext k
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hofVec_add,
          skewMul_add_right, coeff_add]
        ring
      map_smul' := fun s p => by
        ext k
        rcases f2_eq_zero_or_one s with rfl | rfl
        · have h0 : ∀ m, ofVec m (0 : Fin (m + 1) → K) = 0 := fun m => by
            ext i; rw [hofVec_coeff, coeff_zero]; split_ifs <;> rfl
          change (skewMul B (ofVec dA ((0 : F2) • p.1)) + skewMul A (ofVec dB ((0 : F2) • p.2))).coeff k.val =
            (0 : F2) • _
          rw [zero_smul, zero_smul, zero_smul, h0 dA, h0 dB, skewMul_zero, skewMul_zero, add_zero, coeff_zero]
        · simp }
  have hfinK : Module.finrank F2 K = n := GaloisField.finrank 2 hn
  have hfin_dom : Module.finrank F2 ((Fin (dA + 1) → K) × (Fin (dB + 1) → K)) =
      (dA + dB + 2) * n := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hfinK]
    ring
  have hfin_cod : Module.finrank F2 (Fin (dA + dB + 1) → K) = (dA + dB + 1) * n := by
    rw [Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hfinK]
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hbot, finrank_bot, add_zero, hfin_dom] at h1
    have h2 : Module.finrank F2 (LinearMap.range Φ) ≤ Module.finrank F2 (Fin (dA + dB + 1) → K) :=
      Submodule.finrank_le _
    rw [hfin_cod] at h2
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    nlinarith
  obtain ⟨⟨c, d⟩, hker, hne_cd⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let C := ofVec dA c
  let D := ofVec dB d
  have hsum0 : skewMul B C + skewMul A D = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k < dA + dB + 1
    · exact congrFun hker ⟨k, hk⟩
    · have hdeg1 : (skewMul B C).natDegree ≤ dA + dB := by
        have h1 := natDegree_skewMul_le B C
        have h2 := hofVec_deg dA c
        change C.natDegree ≤ dA at h2
        dsimp only [dA, dB] at h1 h2 ⊢; omega
      have hdeg2 : (skewMul A D).natDegree ≤ dA + dB := by
        have h1 := natDegree_skewMul_le A D
        have h2 := hofVec_deg dB d
        change D.natDegree ≤ dB at h2
        dsimp only [dA, dB] at h1 h2 ⊢; omega
      rw [coeff_add,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
  have heq : skewMul B C = skewMul A D := by
    have hsub : skewMul B C - skewMul A D = 0 := by
      rw [charTwo_sub_eq_add]; exact hsum0
    exact sub_eq_zero.mp hsub
  have hCD_ne : C ≠ 0 ∨ D ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hne_cd
    ext i
    · have := congrArg (fun p : K[X] => p.coeff i.val) hboth.1
      rw [hofVec_coeff, dif_pos i.isLt, coeff_zero] at this; exact this
    · have := congrArg (fun p : K[X] => p.coeff i.val) hboth.2
      rw [hofVec_coeff, dif_pos i.isLt, coeff_zero] at this; exact this
  have hC_ne : C ≠ 0 := by
    rcases hCD_ne with hC | hD
    · exact hC
    · intro hC0; rw [hC0, skewMul_zero] at heq
      exact skewMul_ne_zero hA hD heq.symm
  have hD_ne : D ≠ 0 := by
    intro hD0; rw [hD0, skewMul_zero] at heq
    exact skewMul_ne_zero hB hC_ne heq
  exact ⟨C, D, hC_ne, hD_ne, hofVec_deg dA c, hofVec_deg dB d, heq⟩

/-- **Right-Ideal Ore Iteration (`rightIdeal_ore_iteration`):**
Given `skewMul (X ^ s) A₁ + B₁ ∈ P · K[τ]` (`A₁, B₁ ≠ 0`, `deg A₁ = t₀`, `deg B₁ = w₀`),
for EVERY `m ≥ 1` there exist nonzero `A_m, B_m : K[X]` such that:
1. `skewMul (X ^ (m * s)) A_m + B_m ∈ P · K[τ]`,
2. `A_m.natDegree ≤ m * t₀`, `B_m.natDegree ≤ m * w₀`,
3. `(B_m.natDegree : ℤ) - (A_m.natDegree : ℤ) = (m : ℤ) * ((w₀ : ℤ) - (t₀ : ℤ))`. -/
lemma rightIdeal_ore_iteration {n s : ℕ} (hn : n ≠ 0)
    (P A₁ B₁ : (GaloisField 2 n)[X]) (hA₁ : A₁ ≠ 0) (hB₁ : B₁ ≠ 0)
    (h1 : InRightIdeal P (skewMul (X ^ s) A₁ + B₁)) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ Am Bm : (GaloisField 2 n)[X],
        Am ≠ 0 ∧ Bm ≠ 0 ∧
        InRightIdeal P (skewMul (X ^ (m * s)) Am + Bm) ∧
        Am.natDegree ≤ m * A₁.natDegree ∧
        Bm.natDegree ≤ m * B₁.natDegree ∧
        (Bm.natDegree : ℤ) - (Am.natDegree : ℤ) =
          (m : ℤ) * ((B₁.natDegree : ℤ) - (A₁.natDegree : ℤ)) := by
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hcard : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn]
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨A₁, B₁, hA₁, hB₁, by simpa using h1, by simp, by simp, by simp⟩
    · obtain ⟨Am, Bm, hAm, hBm, hm_mem, hAm_d, hBm_d, hdiff⟩ := ih (by omega)
      let Bm_sh := frobInvShift n s Bm
      have hBm_sh_ne : Bm_sh ≠ 0 := frobInvShift_ne_zero s hBm
      have hBm_sh_deg : Bm_sh.natDegree = Bm.natDegree := frobInvShift_natDegree s Bm
      obtain ⟨C, D, hC, hD, hCd, hDd, hOre⟩ := exists_right_ore_pair hn hBm_sh_ne hA₁
      -- Degree relation from `skewMul Bm_sh C = skewMul A₁ D`
      have hOre_deg : Bm.natDegree + C.natDegree = A₁.natDegree + D.natDegree := by
        have h1 := natDegree_skewMul hBm_sh_ne hC
        have h2 := natDegree_skewMul hA₁ hD
        rw [hOre] at h1
        rw [hBm_sh_deg] at h1
        omega
      let Am' := skewMul (frobInvShift n s Am) C
      let Bm' := skewMul B₁ D
      have hAm'_ne : Am' ≠ 0 := skewMul_ne_zero (frobInvShift_ne_zero s hAm) hC
      have hBm'_ne : Bm' ≠ 0 := skewMul_ne_zero hB₁ hD
      have hAm'_d : Am'.natDegree = Am.natDegree + C.natDegree := by
        rw [natDegree_skewMul (frobInvShift_ne_zero s hAm) hC, frobInvShift_natDegree]
      have hBm'_d : Bm'.natDegree = B₁.natDegree + D.natDegree :=
        natDegree_skewMul hB₁ hD
      -- Combine `(X^(ms) Am + Bm) * (X^s C) + (X^s A₁ + B₁) * D` in `P · K[τ]`!
      have hmem' : InRightIdeal P (skewMul (X ^ ((m + 1) * s)) Am' + Bm') := by
        have hterm1 := hm_mem.mul_right (skewMul (X ^ s) C)
        have hterm2 := h1.mul_right D
        have hsum := hterm1.add hterm2
        suffices heq :
            skewMul (skewMul (X ^ (m * s)) Am + Bm) (skewMul (X ^ s) C) +
            skewMul (skewMul (X ^ s) A₁ + B₁) D =
            skewMul (X ^ ((m + 1) * s)) Am' + Bm' by
          rwa [heq] at hsum
        rw [skewMul_add_left, skewMul_add_left]
        -- Simplify `skewMul (skewMul (X ^ (m*s)) Am) (skewMul (X ^ s) C)`
        have hp1 : skewMul (skewMul (X ^ (m * s)) Am) (skewMul (X ^ s) C) =
            skewMul (X ^ ((m + 1) * s)) Am' := by
          dsimp only [Am']
          calc skewMul (skewMul (X ^ (m * s)) Am) (skewMul (X ^ s) C)
              = skewMul (X ^ (m * s)) (skewMul (skewMul Am (X ^ s)) C) := by
                rw [skewMul_assoc, ← skewMul_assoc Am]
            _ = skewMul (X ^ (m * s)) (skewMul (skewMul (X ^ s) (frobInvShift n s Am)) C) := by
                rw [skewMul_X_pow_frobInvShift hn_pos hcard s Am]
            _ = skewMul (skewMul (X ^ (m * s)) (X ^ s)) (skewMul (frobInvShift n s Am) C) := by
                rw [skewMul_assoc (X ^ s), ← skewMul_assoc (X ^ (m * s))]
            _ = skewMul (X ^ ((m + 1) * s)) (skewMul (frobInvShift n s Am) C) := by
                rw [skewMul_X_pow_right, ← pow_add, show m * s + s = (m + 1) * s by ring]
        -- Simplify `skewMul Bm (skewMul (X ^ s) C)` and `skewMul (skewMul (X ^ s) A₁) D`
        have hp2 : skewMul Bm (skewMul (X ^ s) C) = skewMul (skewMul (X ^ s) A₁) D := by
          calc skewMul Bm (skewMul (X ^ s) C)
              = skewMul (skewMul Bm (X ^ s)) C := (skewMul_assoc Bm (X ^ s) C).symm
            _ = skewMul (skewMul (X ^ s) Bm_sh) C := by
                rw [skewMul_X_pow_frobInvShift hn_pos hcard s Bm]
            _ = skewMul (X ^ s) (skewMul Bm_sh C) := skewMul_assoc _ _ _
            _ = skewMul (X ^ s) (skewMul A₁ D) := by rw [hOre]
            _ = skewMul (skewMul (X ^ s) A₁) D := (skewMul_assoc _ _ _).symm
        rw [hp1, hp2]
        -- Cancel the duplicate `skewMul (skewMul (X ^ s) A₁) D` in char 2!
        ext k
        simp only [coeff_add]
        have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
        set Z := (skewMul (skewMul (X ^ s) A₁) D).coeff k
        calc (skewMul (X ^ ((m + 1) * s)) Am').coeff k + Z + (Z + Bm'.coeff k)
            = (skewMul (X ^ ((m + 1) * s)) Am').coeff k + Bm'.coeff k + 2 * Z := by ring
          _ = (skewMul (X ^ ((m + 1) * s)) Am').coeff k + Bm'.coeff k := by
              rw [h2K, zero_mul, add_zero]
      refine ⟨Am', Bm', hAm'_ne, hBm'_ne, hmem', ?_, ?_, ?_⟩
      · rw [hAm'_d]; nlinarith
      · rw [hBm'_d]; rw [hBm_sh_deg] at hDd; nlinarith
      · push_cast [hAm'_d, hBm'_d]
        have hOre_z : (Bm.natDegree : ℤ) + (C.natDegree : ℤ) =
            (A₁.natDegree : ℤ) + (D.natDegree : ℤ) := by exact_mod_cast hOre_deg
        linarith

/-- **Dirichlet Pigeonhole on `ℤ / nℤ` (`dirichlet_pigeonhole_circle`):**
For any `n ≥ 1`, `T ≥ 1`, and `s : ℕ`, there exists `m ∈ [1, T]` such that
`min ((m * s) % n) (n - (m * s) % n) ≤ n / (T + 1)`. -/
lemma dirichlet_pigeonhole_circle {n T : ℕ} (hn : 0 < n) (hT : 1 ≤ T) (s : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ T ∧ min ((m * s) % n) (n - (m * s) % n) ≤ n / (T + 1) := by
  let q := n / (T + 1) + 1
  -- Case 1: two distinct `i < j ≤ T` share the same residue mod `n`
  by_cases hcoll : ∃ i j : Fin (T + 1), i < j ∧ (i.val * s) % n = (j.val * s) % n
  · rcases hcoll with ⟨i, j, hij, heq⟩
    refine ⟨j.val - i.val, by omega, by omega, ?_⟩
    have hmod0 : ((j.val - i.val) * s) % n = 0 := by
      have h1 : j.val * s = (j.val - i.val) * s + i.val * s := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hij)]
      have h2 := congrArg (· % n) h1
      rw [Nat.add_mod, ← heq] at h2
      have hlt : (i.val * s) % n < n := Nat.mod_lt _ hn
      have hlt2 : ((j.val - i.val) * s) % n < n := Nat.mod_lt _ hn
      by_cases hsum : ((j.val - i.val) * s) % n + (i.val * s) % n < n
      · rw [Nat.mod_eq_of_lt hsum] at h2; omega
      · have hsub : (((j.val - i.val) * s) % n + (i.val * s) % n) % n =
            ((j.val - i.val) * s) % n + (i.val * s) % n - n := by
          have : ((j.val - i.val) * s) % n + (i.val * s) % n - n < n := by omega
          conv_lhs => rw [show ((j.val - i.val) * s) % n + (i.val * s) % n =
            (((j.val - i.val) * s) % n + (i.val * s) % n - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt this]
        rw [hsub] at h2; omega
    rw [hmod0]; simp
  · -- All `T + 1` points `r_i := (i * s) % n` are pairwise distinct in `[0, n - 1]`
    push Not at hcoll
    let f : Fin (T + 1) → ℕ := fun i => (i.val * s) % n
    have hfinj : Function.Injective f := fun i j heq => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcoll i j hlt heq
      · exact hcoll j i hgt heq.symm
    let S : Finset ℕ := Finset.univ.image f
    have hScard : S.card = T + 1 := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    have hSlt : ∀ x ∈ S, x < n := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Nat.mod_lt _ hn
    -- Sort `S` into an increasing list `L` of length `T + 1`
    let L : List ℕ := S.sort (· ≤ ·)
    have hL_len : L.length = T + 1 := by rw [Finset.length_sort, hScard]
    have hL_sorted : L.Pairwise (· < ·) := by
      have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
      have hnd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
      exact (List.Pairwise.and hle hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
    have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
    -- Helper: if `x, y ∈ S` (`x < y`), either `y - x` or `n - (y - x)` realizes `(m * s) % n`
    have hpair_gap : ∀ x ∈ S, ∀ y ∈ S, x < y →
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ T ∧
          (min ((m * s) % n) (n - (m * s) % n) ≤ y - x ∧
           min ((m * s) % n) (n - (m * s) % n) ≤ n - (y - x)) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      dsimp only [f] at hxy
      have hne : i ≠ j := fun h => by subst h; omega
      have hlt_x : (i.val * s) % n < n := Nat.mod_lt _ hn
      have hlt_y : (j.val * s) % n < n := Nat.mod_lt _ hn
      -- Express difference `(j - i) * s` or `(i - j) * s` mod `n`
      rcases lt_or_gt_of_ne hne with hij | hji
      · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
        have hmod : ((j.val - i.val) * s) % n = (j.val * s) % n - (i.val * s) % n := by
          have h1 : j.val * s = (j.val - i.val) * s + i.val * s := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hij)]
          have h2 := congrArg (· % n) h1
          rw [Nat.add_mod] at h2
          have hlt2 : ((j.val - i.val) * s) % n < n := Nat.mod_lt _ hn
          by_cases hsum : ((j.val - i.val) * s) % n + (i.val * s) % n < n
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · have hsub : (((j.val - i.val) * s) % n + (i.val * s) % n) % n =
                ((j.val - i.val) * s) % n + (i.val * s) % n - n := by
              have : ((j.val - i.val) * s) % n + (i.val * s) % n - n < n := by omega
              conv_lhs => rw [show ((j.val - i.val) * s) % n + (i.val * s) % n =
                (((j.val - i.val) * s) % n + (i.val * s) % n - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt this]
            rw [hsub] at h2; omega
        rw [hmod]
        exact ⟨min_le_left _ _, min_le_right _ _⟩
      · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
        have hmod : ((i.val - j.val) * s) % n = n - ((j.val * s) % n - (i.val * s) % n) := by
          have h1 : i.val * s = (i.val - j.val) * s + j.val * s := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hji)]
          have h2 := congrArg (· % n) h1
          rw [Nat.add_mod] at h2
          have hlt2 : ((i.val - j.val) * s) % n < n := Nat.mod_lt _ hn
          by_cases hsum : ((i.val - j.val) * s) % n + (j.val * s) % n < n
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · have hsub : (((i.val - j.val) * s) % n + (j.val * s) % n) % n =
                ((i.val - j.val) * s) % n + (j.val * s) % n - n := by
              have : ((i.val - j.val) * s) % n + (j.val * s) % n - n < n := by omega
              conv_lhs => rw [show ((i.val - j.val) * s) % n + (j.val * s) % n =
                (((i.val - j.val) * s) % n + (j.val * s) % n - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt this]
            rw [hsub] at h2; omega
        rw [hmod]
        have hsub2 : n - (n - ((j.val * s) % n - (i.val * s) % n)) =
            (j.val * s) % n - (i.val * s) % n := by omega
        rw [hsub2]
        exact ⟨min_le_right _ _, min_le_left _ _⟩
    -- Check if any adjacent gap `L[k+1] - L[k]` or wraparound `n - (L[T] - L[0])` is `≤ n / (T + 1)`
    by_cases hadj : ∃ k : Fin T, L[k.val + 1]'(by omega) - L[k.val]'(by omega) ≤ n / (T + 1)
    · rcases hadj with ⟨k, hk⟩
      have hx : L[k.val]'(by omega) ∈ S := (hL_mem _).mp (List.getElem_mem _)
      have hy : L[k.val + 1]'(by omega) ∈ S := (hL_mem _).mp (List.getElem_mem _)
      have hlt : L[k.val]'(by omega) < L[k.val + 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hL_sorted k.val (k.val + 1) (by omega) (by omega) (by omega)
      obtain ⟨m, hm1, hmT, hgap1, _⟩ := hpair_gap _ hx _ hy hlt
      exact ⟨m, hm1, hmT, le_trans hgap1 hk⟩
    · -- All `T` adjacent gaps are `≥ q = n / (T + 1) + 1`, so `L[T] - L[0] ≥ T * q`!
      push Not at hadj
      have hstep : ∀ (k : ℕ) (hk : k ≤ T), L[0]'(by omega) + k * q ≤ L[k]'(by omega) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 := ih (by omega)
          have h2 := hadj ⟨k, by omega⟩
          dsimp only at h2
          have hlt := List.pairwise_iff_getElem.mp hL_sorted k (k + 1) (by omega) (by omega) (by omega)
          have hinc : L[k]'(by omega) + q ≤ L[k + 1]'(by omega) := by dsimp only [q]; omega
          calc L[0]'(by omega) + (k + 1) * q
              = (L[0]'(by omega) + k * q) + q := by ring
            _ ≤ L[k]'(by omega) + q := by omega
            _ ≤ L[k + 1]'(by omega) := hinc
      have hT_bound := hstep T le_rfl
      have h0_mem : L[0]'(by omega) ∈ S := (hL_mem _).mp (List.getElem_mem _)
      have hT_mem : L[T]'(by omega) ∈ S := (hL_mem _).mp (List.getElem_mem _)
      have h0T_lt : L[0]'(by omega) < L[T]'(by omega) :=
        List.pairwise_iff_getElem.mp hL_sorted 0 T (by omega) (by omega) (by omega)
      have hwrap : n - (L[T]'(by omega) - L[0]'(by omega)) ≤ n / (T + 1) := by
        have hT_lt_n : L[T]'(by omega) < n := hSlt _ hT_mem
        have hdiv : (T + 1) * (n / (T + 1)) + n % (T + 1) = n := Nat.div_add_mod n (T + 1)
        have hmod_lt : n % (T + 1) < T + 1 := Nat.mod_lt n (by omega)
        have hTq : T * q = T * (n / (T + 1)) + T := by dsimp only [q]; ring
        have hexp : (T + 1) * (n / (T + 1)) = T * (n / (T + 1)) + n / (T + 1) := by ring
        omega
      obtain ⟨m, hm1, hmT, _, hgap2⟩ := hpair_gap _ h0_mem _ hT_mem h0T_lt
      exact ⟨m, hm1, hmT, le_trans hgap2 hwrap⟩

private lemma ore_div_contradiction {n m s t₀ w₀ r_m q_m : ℕ}
    (hms : m * s = n * q_m + r_m)
    (hΔ_lo : 2 ≤ s + t₀ - w₀) (hΔ_hi : s + t₀ - w₀ ≤ n - 2)
    (hcop : Nat.Coprime m n)
    (hcase : (r_m : ℤ) = (m : ℤ) * ((w₀ : ℤ) - (t₀ : ℤ)) ∨
             (n : ℤ) - (r_m : ℤ) = - ((m : ℤ) * ((w₀ : ℤ) - (t₀ : ℤ)))) : False := by
  have hnot_dvd : ¬ (n ∣ m * (s + t₀ - w₀)) := fun hdvd => by
    have hdiv := hcop.symm.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (by omega) hdiv
    omega
  have hdiv_z : (n : ℤ) ∣ (m : ℤ) * ((s + t₀ - w₀ : ℕ) : ℤ) := by
    have hms_z : (m : ℤ) * (s : ℤ) = (n : ℤ) * (q_m : ℤ) + (r_m : ℤ) := by exact_mod_cast hms
    have hΔ_z : ((s + t₀ - w₀ : ℕ) : ℤ) = (s : ℤ) + (t₀ : ℤ) - (w₀ : ℤ) := by omega
    rw [hΔ_z]
    rcases hcase with h1 | h2
    · exact ⟨(q_m : ℤ), by linarith⟩
    · exact ⟨(q_m : ℤ) + 1, by linarith⟩
  exact hnot_dvd (Int.ofNat_dvd.mp (by simpa [Nat.cast_mul] using hdiv_z))

private lemma ore_pigeonhole_contradiction {n d' r w T s t₀ w₀ : ℕ}
    (hn : 0 < n) (hT1 : 1 ≤ T) (hcop : ∀ m : ℕ, 1 ≤ m → m ≤ T → Nat.Coprime m n)
    (ht₀_le : t₀ ≤ r - 3) (hw₀_le : w₀ ≤ w)
    (hΔ_lo : 2 ≤ s + t₀ - w₀) (hΔ_hi : s + t₀ - w₀ ≤ n - 2)
    (hOre_d' : n / (T + 1) + T * max (r - 3) w < d')
    (P_U' A₁ B₁ : (GaloisField 2 n)[X])
    (hPU'_ne : P_U' ≠ 0) (hPU'_deg : P_U'.natDegree = d')
    (hA₁_ne : A₁ ≠ 0) (hA₁_deg : A₁.natDegree = t₀)
    (hB₁_ne : B₁ ≠ 0) (hB₁_deg : B₁.natDegree = w₀)
    (hXn_ideal : InRightIdeal P_U' (X ^ n - 1))
    (hXnq_ideal : ∀ q : ℕ, InRightIdeal P_U' (X ^ (n * q) + 1))
    (hE1_ideal : InRightIdeal P_U' (skewMul (X ^ s) A₁ + B₁)) : False := by
  let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  obtain ⟨m, hm1, hmT, hmin_le⟩ := dirichlet_pigeonhole_circle hn hT1 s
  obtain ⟨Am, Bm, hAm_ne, hBm_ne, hEm_ideal, hAm_d, hBm_d, hdiff_z⟩ :=
    rightIdeal_ore_iteration hn0 P_U' A₁ B₁ hA₁_ne hB₁_ne hE1_ideal m hm1
  rw [hA₁_deg] at hAm_d hdiff_z
  rw [hB₁_deg] at hBm_d hdiff_z
  obtain ⟨r_m, hr_m_def⟩ : ∃ x, x = (m * s) % n := ⟨_, rfl⟩
  obtain ⟨q_m, hq_m_def⟩ : ∃ x, x = (m * s) / n := ⟨_, rfl⟩
  have hms_eq : m * s = n * q_m + r_m := by
    rw [hq_m_def, hr_m_def]; exact (Nat.div_add_mod (m * s) n).symm
  have hrm_lt : r_m < n := by rw [hr_m_def]; exact Nat.mod_lt _ hn
  rw [← hr_m_def] at hmin_le
  have hFm_ideal : InRightIdeal P_U' (skewMul (X ^ r_m) Am + Bm) := by
    have h1 := hEm_ideal
    have h2 := (hXnq_ideal q_m).mul_right (skewMul (X ^ r_m) Am)
    have hsum := h1.add h2
    have heq : (skewMul (X ^ (m * s)) Am + Bm) +
        skewMul (X ^ (n * q_m) + 1) (skewMul (X ^ r_m) Am) =
        skewMul (X ^ r_m) Am + Bm := by
      rw [skewMul_add_left, one_skewMul, ← skewMul_assoc,
          skewMul_X_pow_right (X ^ (n * q_m)) r_m, ← pow_add, ← hms_eq]
      ext k; simp only [coeff_add]
      have h2K : (2 : GaloisField 2 n) = 0 := CharP.cast_eq_zero (GaloisField 2 n) 2
      set Z := (skewMul (X ^ (m * s)) Am).coeff k
      calc Z + Bm.coeff k + (Z + (skewMul (X ^ r_m) Am).coeff k)
          = (skewMul (X ^ r_m) Am).coeff k + Bm.coeff k + 2 * Z := by ring
        _ = (skewMul (X ^ r_m) Am).coeff k + Bm.coeff k := by rw [h2K, zero_mul, add_zero]
    rwa [heq] at hsum
  have hFm_ne : skewMul (X ^ r_m) Am + Bm ≠ 0 := by
    intro h0
    have heq : skewMul (X ^ r_m) Am = Bm := by
      have hsub : skewMul (X ^ r_m) Am - Bm = 0 := by rw [charTwo_sub_eq_add]; exact h0
      exact sub_eq_zero.mp hsub
    have hdeg := natDegree_skewMul (pow_ne_zero r_m (X_ne_zero (R := GaloisField 2 n))) hAm_ne
    rw [heq, natDegree_X_pow] at hdeg
    have hrm_z : (r_m : ℤ) = (m : ℤ) * ((w₀ : ℤ) - (t₀ : ℤ)) := by
      have : (Bm.natDegree : ℤ) = (r_m : ℤ) + (Am.natDegree : ℤ) := by exact_mod_cast hdeg
      linarith
    exact ore_div_contradiction hms_eq hΔ_lo hΔ_hi (hcop m hm1 hmT) (Or.inl hrm_z)
  have hbound1 : m * t₀ ≤ T * max (r - 3) w :=
    Nat.mul_le_mul hmT (le_trans ht₀_le (le_max_left _ _))
  have hbound2 : m * w₀ ≤ T * max (r - 3) w :=
    Nat.mul_le_mul hmT (le_trans hw₀_le (le_max_right _ _))
  by_cases hcase : r_m ≤ n / (T + 1)
  · have hdeg_ge : d' ≤ (skewMul (X ^ r_m) Am + Bm).natDegree := by
      rw [← hPU'_deg]; exact hFm_ideal.natDegree_ge hPU'_ne hFm_ne
    have hdeg_le : (skewMul (X ^ r_m) Am + Bm).natDegree ≤ max (r_m + m * t₀) (m * w₀) := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (le_trans hBm_d (le_max_right _ _)))
      refine le_trans (natDegree_skewMul_le _ _) ?_
      rw [natDegree_X_pow]; exact le_trans (by omega) (le_max_left _ _)
    omega
  · have hnr_le : n - r_m ≤ n / (T + 1) := by omega
    let Gm : (GaloisField 2 n)[X] := frobInvShift n (n - r_m) Am + skewMul Bm (X ^ (n - r_m))
    have hGm_ideal : InRightIdeal P_U' Gm := by
      have h1 := hFm_ideal.mul_right (X ^ (n - r_m))
      have h2 := hXn_ideal.mul_right (frobInvShift n (n - r_m) Am)
      have hsum := h1.add h2
      have heq : skewMul (skewMul (X ^ r_m) Am + Bm) (X ^ (n - r_m)) +
          skewMul (X ^ n - 1) (frobInvShift n (n - r_m) Am) = Gm := by
        rw [skewMul_add_left, skewMul_assoc (X ^ r_m),
            ← skewMul_X_pow_frobInvShift hn hcard (n - r_m) Am,
            ← skewMul_assoc (X ^ r_m), skewMul_X_pow_right (X ^ r_m) (n - r_m), ← pow_add,
            show r_m + (n - r_m) = n by omega]
        have hsub : (X ^ n - 1 : (GaloisField 2 n)[X]) = X ^ n + 1 := charTwo_sub_eq_add _ _
        rw [hsub, skewMul_add_left, one_skewMul]
        dsimp only [Gm]
        ext k; simp only [coeff_add]
        have h2K : (2 : GaloisField 2 n) = 0 := CharP.cast_eq_zero (GaloisField 2 n) 2
        set Z := (skewMul (X ^ n) (frobInvShift n (n - r_m) Am)).coeff k
        calc Z + (skewMul Bm (X ^ (n - r_m))).coeff k + (Z + (frobInvShift n (n - r_m) Am).coeff k)
            = (frobInvShift n (n - r_m) Am).coeff k + (skewMul Bm (X ^ (n - r_m))).coeff k + 2 * Z := by ring
          _ = (frobInvShift n (n - r_m) Am).coeff k + (skewMul Bm (X ^ (n - r_m))).coeff k := by
              rw [h2K, zero_mul, add_zero]
      rwa [heq] at hsum
    have hGm_ne : Gm ≠ 0 := by
      intro h0
      have heq : frobInvShift n (n - r_m) Am = skewMul Bm (X ^ (n - r_m)) := by
        have hsub : frobInvShift n (n - r_m) Am - skewMul Bm (X ^ (n - r_m)) = 0 := by
          rw [charTwo_sub_eq_add]; exact h0
        exact sub_eq_zero.mp hsub
      have hdeg := natDegree_skewMul hBm_ne (pow_ne_zero (n - r_m) (X_ne_zero (R := GaloisField 2 n)))
      rw [← heq, frobInvShift_natDegree, natDegree_X_pow] at hdeg
      have hnr_z : (n : ℤ) - (r_m : ℤ) = - ((m : ℤ) * ((w₀ : ℤ) - (t₀ : ℤ))) := by
        have h1 : (Am.natDegree : ℤ) = (Bm.natDegree : ℤ) + ((n - r_m : ℕ) : ℤ) := by exact_mod_cast hdeg
        have h2 : ((n - r_m : ℕ) : ℤ) = (n : ℤ) - (r_m : ℤ) := by omega
        linarith
      exact ore_div_contradiction hms_eq hΔ_lo hΔ_hi (hcop m hm1 hmT) (Or.inr hnr_z)
    have hdeg_ge : d' ≤ Gm.natDegree := by
      rw [← hPU'_deg]; exact hGm_ideal.natDegree_ge hPU'_ne hGm_ne
    have hdeg_le : Gm.natDegree ≤ max (m * t₀) (m * w₀ + (n - r_m)) := by
      dsimp only [Gm]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [frobInvShift_natDegree]; exact le_trans hAm_d (le_max_left _ _)
      · refine le_trans (natDegree_skewMul_le _ _) ?_
        rw [natDegree_X_pow]; exact le_trans (by omega) (le_max_right _ _)
    omega

set_option maxHeartbeats 600000 in
/-- **Short-Window Full-Rank Theorem (`short_window_full_rank` — Lemma R3.3):**
Let `K = GaloisField 2 n`, `0 < k' < n`, `m₀ := n - k'`, `4 ≤ r`, `d₀ := r - 2`,
`r - 2 ≤ ℓ`, `ℓ + w + 1 = k'`, `2 * r - 5 ≤ k'`, `ℓ ≤ m₀ + r - 2`, `1 ≤ T`,
and assume every `1 ≤ m ≤ T` is coprime to `n` (`T < spf(n)`).
Suppose `Q_U = linPoly β m₀` maps `K` onto a `k'`-dimensional subspace `U ≤ K` (`β m₀ = 1, β 0 ≠ 0`).
If
  `n / (T + 1) + T * max (r - 3) w + (r - 3) < k'`,
then for **EVERY** contiguous window `[a₀, a₀ + ℓ - 1] ⊆ [1, m₀ + r - 2]` of length `ℓ`,
the column vectors `v(e) := (β_{e-1}^{2^1}, ..., β_{e-d₀}^{2^{d₀}}) ∈ K^{d₀}` (`e ∈ W`)
have **full rank `d₀ = r - 2`** (i.e., no nonzero `λ : Fin d₀ → K` is orthogonal to all `v(e)` for `e ∈ W`)! -/
theorem short_window_full_rank {n k' r ℓ w T : ℕ}
    (hn : 0 < n) (_hk0 : 0 < k') (hkn : k' < n)
    (hr : 4 ≤ r) (hℓ_lo : r - 2 ≤ ℓ) (hℓw : ℓ + w + 1 = k')
    (_hk_ge : 2 * r - 5 ≤ k') (_hℓ_hi : ℓ ≤ (n - k') + r - 2)
    (hT1 : 1 ≤ T) (hcop : ∀ m : ℕ, 1 ≤ m → m ≤ T → Nat.Coprime m n)
    (hOre_ineq : n / (T + 1) + T * max (r - 3) w + (r - 3) < k')
    (U : Submodule F2 (GaloisField 2 n)) (hU : Module.finrank F2 U = k')
    (β : ℕ → GaloisField 2 n) (hβ_m : β (n - k') = 1) (hβ_0 : β 0 ≠ 0)
    (hQ_mem : ∀ x : GaloisField 2 n, (linPoly β (n - k')).eval x ∈ U)
    (a₀ : ℕ) (ha₀_lo : 1 ≤ a₀) (ha₀_hi : a₀ + ℓ - 1 ≤ (n - k') + r - 2) :
    let βpad : ℕ → GaloisField 2 n := fun j => if j ≤ n - k' then β j else 0
    ∀ lam : Fin (r - 2) → GaloisField 2 n,
      (∀ e : ℕ, a₀ ≤ e → e ≤ a₀ + ℓ - 1 →
        (∑ u : Fin (r - 2),
          lam u * (if u.val + 1 ≤ e then βpad (e - (u.val + 1)) else 0) ^ (2 ^ (u.val + 1))) = 0) →
      lam = 0 := by
  classical
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  have hfinK : Module.finrank F2 K = n := GaloisField.finrank 2 hn0
  let m₀ := n - k'
  let d₀ := r - 2
  intro βpad lam horth
  by_contra hlam_ne
  -- Find min and max `u ∈ Fin d₀` with `lam u ≠ 0`
  let supp : Finset ℕ := (Finset.range d₀).filter (fun u => ∃ hu : u < d₀, lam ⟨u, hu⟩ ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    have hex : ∃ u : Fin d₀, lam u ≠ 0 := by
      by_contra h; push Not at h; exact hlam_ne (funext h)
    rcases hex with ⟨u, hu⟩
    exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, ⟨u.isLt, hu⟩⟩⟩
  let u₀ := supp.min' hsupp_ne
  let u₁ := supp.max' hsupp_ne
  have hu₀_mem : u₀ ∈ supp := Finset.min'_mem supp hsupp_ne
  have hu₁_mem : u₁ ∈ supp := Finset.max'_mem supp hsupp_ne
  have hu₀_le_u₁ : u₀ ≤ u₁ := Finset.min'_le supp u₁ hu₁_mem
  have hu₀_lt : u₀ < d₀ := Finset.mem_range.mp (Finset.mem_filter.mp hu₀_mem).1
  have hu₁_lt : u₁ < d₀ := Finset.mem_range.mp (Finset.mem_filter.mp hu₁_mem).1
  have hlam_u₀ : lam ⟨u₀, hu₀_lt⟩ ≠ 0 := (Finset.mem_filter.mp hu₀_mem).2.2
  have hlam_u₁ : lam ⟨u₁, hu₁_lt⟩ ≠ 0 := (Finset.mem_filter.mp hu₁_mem).2.2
  have hlam_zero_of_lt : ∀ u : Fin d₀, u.val < u₀ → lam u = 0 := fun u hlt => by
    by_contra hne
    have hmem : u.val ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, ⟨u.isLt, hne⟩⟩
    have := Finset.min'_le supp u.val hmem; omega
  have hlam_zero_of_gt : ∀ u : Fin d₀, u₁ < u.val → lam u = 0 := fun u hgt => by
    by_contra hne
    have hmem : u.val ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, ⟨u.isLt, hne⟩⟩
    have := Finset.le_max' supp u.val hmem; omega
  -- `u₀ + 1 ∉ W` (else `e = u₀ + 1` gives `lam u₀ * β₀^{2^(u₀+1)} ≠ 0`) and `m₀ + u₁ + 1 ∉ W`!
  have hu₀_notW : ¬ (a₀ ≤ u₀ + 1 ∧ u₀ + 1 ≤ a₀ + ℓ - 1) := by
    rintro ⟨h1, h2⟩
    have hz := horth (u₀ + 1) h1 h2
    rw [Finset.sum_eq_single ⟨u₀, hu₀_lt⟩] at hz
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, βpad, Nat.zero_le] at hz
      exact mul_ne_zero hlam_u₀ (pow_ne_zero _ hβ_0) hz
    · intro u _ hne
      by_cases hlt : u.val < u₀
      · rw [hlam_zero_of_lt u hlt, zero_mul]
      · have hgt : u₀ < u.val := by
          have : u.val ≠ u₀ := fun h => hne (Fin.ext h); omega
        rw [if_neg (by omega), zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hu₁_notW : ¬ (a₀ ≤ m₀ + u₁ + 1 ∧ m₀ + u₁ + 1 ≤ a₀ + ℓ - 1) := by
    rintro ⟨h1, h2⟩
    have hz := horth (m₀ + u₁ + 1) h1 h2
    rw [Finset.sum_eq_single ⟨u₁, hu₁_lt⟩] at hz
    · have hsub : m₀ + u₁ + 1 - (u₁ + 1) = m₀ := by omega
      dsimp only at hz
      rw [if_pos (by omega), hsub] at hz
      dsimp only [βpad] at hz
      rw [if_pos (le_refl (n - k')), hβ_m, one_pow, mul_one] at hz
      exact hlam_u₁ hz
    · intro u _ hne
      by_cases hgt : u₁ < u.val
      · rw [hlam_zero_of_gt u hgt, zero_mul]
      · have hlt : u.val < u₁ := by
          have : u.val ≠ u₁ := fun h => hne (Fin.ext h); omega
        have hgt_m : ¬ (m₀ + u₁ + 1 - (u.val + 1) ≤ n - k') := by dsimp only [m₀]; omega
        rw [if_pos (by omega)]
        dsimp only [βpad]
        rw [if_neg hgt_m, zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Since `ℓ ≥ d₀`, `u₀ + 1 < a₀` AND `a₀ + ℓ - 1 < m₀ + u₁ + 1`!
  have ha₀_gt : u₀ + 1 < a₀ := by omega
  have ha₁_lt : a₀ + ℓ - 1 < m₀ + u₁ + 1 := by omega
  -- Construct `L₀(τ) = ∑_{s=0}^t μ_s τ^s` (`t := u₁ - u₀ ≤ r - 3`) and `Q_sk(τ) = ∑_{j=0}^{m₀} β_j τ^j`
  let t := u₁ - u₀
  have ht_le : t ≤ r - 3 := by omega
  let shift_exp := (n - (u₀ + 1) % n) % n
  let μ : ℕ → K := fun s =>
    if hs : s ≤ t then (lam ⟨u₀ + s, by omega⟩) ^ (2 ^ shift_exp) else 0
  let L₀ : K[X] := ∑ s ∈ Finset.range (t + 1), C (μ s) * X ^ s
  let Qsk : K[X] := ∑ j ∈ Finset.range (m₀ + 1), C (β j) * X ^ j
  have hL₀_coeff : ∀ s, L₀.coeff s = μ s := fun s => by
    dsimp only [L₀]
    rw [finsetSum_coeff]
    by_cases hs : s ≤ t
    · rw [Finset.sum_eq_single s]
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro i _ his; rw [coeff_C_mul, coeff_X_pow, if_neg his.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · dsimp only [μ]; rw [dif_neg hs]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have hQsk_coeff : ∀ j, Qsk.coeff j = βpad j := fun j => by
    dsimp only [Qsk, βpad]
    rw [finsetSum_coeff]
    by_cases hj : j ≤ m₀
    · rw [if_pos hj, Finset.sum_eq_single j]
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro i _ hij; rw [coeff_C_mul, coeff_X_pow, if_neg hij.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have hμ0_ne : μ 0 ≠ 0 := by
    dsimp only [μ]; rw [dif_pos (Nat.zero_le t)]
    have hidx : (⟨u₀ + 0, by omega⟩ : Fin d₀) = ⟨u₀, hu₀_lt⟩ := Fin.ext (by simp)
    rw [hidx]; exact pow_ne_zero _ hlam_u₀
  have hμt_ne : μ t ≠ 0 := by
    dsimp only [μ]; rw [dif_pos le_rfl]
    have hidx : (⟨u₀ + t, by dsimp only [t]; omega⟩ : Fin d₀) = ⟨u₁, hu₁_lt⟩ := Fin.ext (by dsimp only [t]; omega)
    rw [hidx]; exact pow_ne_zero _ hlam_u₁
  have hL₀_deg : L₀.natDegree = t := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; rw [hL₀_coeff]; dsimp only [μ]; rw [dif_neg (by omega)]
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hL₀_coeff]; exact hμt_ne)
  have hL₀_ne : L₀ ≠ 0 := fun h0 => hμt_ne (by rw [← hL₀_coeff, h0, coeff_zero])
  have hQsk_deg : Qsk.natDegree = m₀ := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; rw [hQsk_coeff]; dsimp only [βpad]; rw [if_neg (by omega)]
    · exact Polynomial.le_natDegree_of_ne_zero (by
        rw [hQsk_coeff]; dsimp only [βpad]; rw [if_pos le_rfl, hβ_m]; exact one_ne_zero)
  have hQsk_ne : Qsk ≠ 0 := fun h0 => by
    have := congrArg (fun p : K[X] => p.coeff m₀) h0
    rw [hQsk_coeff, coeff_zero] at this
    dsimp only [βpad] at this; rw [if_pos le_rfl, hβ_m] at this
    exact one_ne_zero this
  -- Form `R := skewMul L₀ Qsk`: `deg R = m₀ + t`, `R.coeff 0 ≠ 0`, `R.coeff (m₀ + t) ≠ 0`, and `R.coeff d = 0` on `[a₀ - (u₀+1), a₀ + ℓ - 1 - (u₀+1)]`!
  let R : K[X] := skewMul L₀ Qsk
  have hR_ne : R ≠ 0 := skewMul_ne_zero hL₀_ne hQsk_ne
  have hR_deg : R.natDegree = m₀ + t := by
    rw [natDegree_skewMul hL₀_ne hQsk_ne, hL₀_deg, hQsk_deg, add_comm]
  have hR_coeff0 : R.coeff 0 ≠ 0 := by
    dsimp only [R]; rw [skewMul_coeff_range]; simp only [Nat.zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, pow_zero, pow_one, hL₀_coeff, hQsk_coeff]
    dsimp only [βpad]; rw [if_pos (Nat.zero_le _)]
    exact mul_ne_zero hμ0_ne hβ_0
  have hR_zero_window : ∀ d : ℕ, a₀ - (u₀ + 1) ≤ d → d ≤ a₀ + ℓ - 1 - (u₀ + 1) → R.coeff d = 0 := by
    intro d hd1 hd2
    -- Show `(R.coeff d) ^ (2 ^ (u₀ + 1)) = 0` via `horth (d + (u₀ + 1))`!
    have hpow0 : (R.coeff d) ^ (2 ^ (u₀ + 1)) = 0 := by
      dsimp only [R]
      rw [skewMul_coeff_range, charTwo_sum_pow_two_pow]
      have hz := horth (d + (u₀ + 1)) (by omega) (by omega)
      rw [← hz]
      -- Match each nonzero term `s ∈ [0, t]` with `u = u₀ + s`!
      have hsub_sum :
          (∑ s ∈ Finset.range (d + 1),
            (L₀.coeff s * (Qsk.coeff (d - s)) ^ (2 ^ s)) ^ (2 ^ (u₀ + 1))) =
          ∑ s ∈ Finset.range (t + 1),
            if s ≤ d then (L₀.coeff s * (Qsk.coeff (d - s)) ^ (2 ^ s)) ^ (2 ^ (u₀ + 1)) else 0 := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (t + 1)).filter (fun s => s ≤ d) ⊆ Finset.range (d + 1) := by
          intro s hs; rw [Finset.mem_filter] at hs; rw [Finset.mem_range]; omega
        refine (Finset.sum_subset hfilt fun s hs hnot => ?_).symm
        rw [Finset.mem_range] at hs
        rw [Finset.mem_filter, Finset.mem_range] at hnot
        have hgt : t < s := by omega
        rw [hL₀_coeff]; dsimp only [μ]; rw [dif_neg (by omega), zero_mul, zero_pow (pow_ne_zero _ (by norm_num))]
      rw [hsub_sum]
      symm
      trans ∑ u ∈ (Finset.univ : Finset (Fin d₀)).filter (fun u => u₀ ≤ u.val ∧ u.val ≤ u₁),
          lam u * (if u.val + 1 ≤ d + (u₀ + 1) then βpad (d + (u₀ + 1) - (u.val + 1)) else 0) ^ (2 ^ (u.val + 1))
      · refine (Finset.sum_subset (Finset.filter_subset _ _) fun u _ hnot => ?_).symm
        rw [Finset.mem_filter] at hnot
        have hor : u.val < u₀ ∨ u₁ < u.val := by
          by_contra h; push Not at h; exact hnot ⟨Finset.mem_univ _, h⟩
        rcases hor with h1 | h2
        · rw [hlam_zero_of_lt u h1, zero_mul]
        · rw [hlam_zero_of_gt u h2, zero_mul]
      · refine Finset.sum_bij (fun u _ => u.val - u₀) ?_ ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu; rw [Finset.mem_range]; omega
        · intro u₁' hu₁' u₂' hu₂' heq
          rw [Finset.mem_filter] at hu₁' hu₂'
          exact Fin.ext (by omega)
        · intro s hs
          rw [Finset.mem_range] at hs
          refine ⟨⟨u₀ + s, by dsimp only [t, d₀] at hs ⊢; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only [t] at hs ⊢; omega⟩,
            by dsimp only; omega⟩
        · intro u hu
          rw [Finset.mem_filter] at hu
          set s := u.val - u₀
          have hs_le : s ≤ t := by dsimp only [t]; omega
          have hu_eq : (⟨u₀ + s, by dsimp only [d₀] at u ⊢; omega⟩ : Fin d₀) = u :=
            Fin.ext (by dsimp only; omega)
          by_cases hsd : s ≤ d
          · rw [if_pos (by omega), if_pos hsd, hL₀_coeff, hQsk_coeff]
            dsimp only [μ]; rw [dif_pos hs_le, hu_eq, mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            have hdiv : n ∣ (shift_exp + (u₀ + 1)) := by
              dsimp only [shift_exp]
              have hmod := Nat.div_add_mod (u₀ + 1) n
              have hlt : (u₀ + 1) % n < n := Nat.mod_lt _ hn
              by_cases h0 : (u₀ + 1) % n = 0
              · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add]
                exact ⟨(u₀ + 1) / n, by omega⟩
              · rw [Nat.mod_eq_of_lt (by omega)]
                refine ⟨(u₀ + 1) / n + 1, ?_⟩
                calc (n - (u₀ + 1) % n) + (u₀ + 1) = n * ((u₀ + 1) / n) + n := by omega
                  _ = n * ((u₀ + 1) / n + 1) := by ring
            rcases hdiv with ⟨q, hq⟩
            rw [hq, pow_two_pow_mul_eq_self hcard _ q]
            have h1 : d + (u₀ + 1) - (u.val + 1) = d - s := by omega
            have h2 : s + (u₀ + 1) = u.val + 1 := by omega
            rw [h1, h2]
          · rw [if_neg (by omega), if_neg hsd, zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]
    exact eq_zero_of_pow_eq_zero hpow0
  -- Find the maximal zero gap `(a, b)` of `R` containing `[a₀ - (u₀ + 1), a₀ + ℓ - 1 - (u₀ + 1)]`
  let wL := a₀ - (u₀ + 1)
  let wR := a₀ + ℓ - 1 - (u₀ + 1)
  have hwL_ge1 : 1 ≤ wL := by omega
  have hwR_lt : wR < m₀ + t := by omega
  have hwLR_len : wR - wL + 1 = ℓ := by omega
  let loSet : Finset ℕ := (Finset.range wL).filter (fun i => R.coeff i ≠ 0)
  have hlo_ne : loSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hR_coeff0⟩⟩
  let a := loSet.max' hlo_ne
  have ha_mem : a ∈ loSet := Finset.max'_mem loSet hlo_ne
  have ha_lt : a < wL := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
  have hRa_ne : R.coeff a ≠ 0 := (Finset.mem_filter.mp ha_mem).2
  let hiSet : Finset ℕ := (Finset.range (m₀ + t + 1)).filter (fun i => wR < i ∧ R.coeff i ≠ 0)
  have hhi_ne : hiSet.Nonempty := ⟨m₀ + t, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by omega, by rw [← hR_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hR_ne⟩⟩
  let b := hiSet.min' hhi_ne
  have hb_mem : b ∈ hiSet := Finset.min'_mem hiSet hhi_ne
  have hb_le : b ≤ m₀ + t := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1)
  have hb_gt : wR < b := (Finset.mem_filter.mp hb_mem).2.1
  have hR_gap : ∀ i : ℕ, a < i → i < b → R.coeff i = 0 := by
    intro i hai hib
    by_cases h1 : i < wL
    · by_contra hne
      have := Finset.le_max' loSet i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hne⟩); omega
    · by_cases h2 : i ≤ wR
      · exact hR_zero_window i (by omega) h2
      · by_contra hne
        have := Finset.min'_le hiSet i (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, hne⟩); omega
  -- Define `U' := L₀(U)` (`d' := finrank F2 U' ≥ k' - t`)
  let fL₀ : K →ₗ[F2] K :=
    { toFun := fun x => skewEval L₀ x
      map_add' := fun x y => by
        unfold skewEval
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [charTwo_add_pow_two_pow, mul_add]
      map_smul' := fun c x => by
        rcases f2_eq_zero_or_one c with rfl | rfl
        · change skewEval L₀ ((0 : F2) • x) = (0 : F2) • skewEval L₀ x
          rw [zero_smul, zero_smul, skewEval_at_zero]
        · simp }
  let U' : Submodule F2 K := U.map fL₀
  let d' := Module.finrank F2 U'
  have hd'_ge : k' - t ≤ d' := by
    have hker_card : Fintype.card (LinearMap.ker fL₀) ≤ 2 ^ t := by
      let P_L₀ : K[X] := linPoly (fun i => L₀.coeff i) t
      have hP_deg : P_L₀.natDegree ≤ 2 ^ t := linPoly_natDegree_le _ _
      have hP_ne : P_L₀ ≠ 0 := fun h0 => by
        have := congrArg (fun p : K[X] => p.coeff (2 ^ t)) h0
        rw [coeff_zero] at this
        have hc : P_L₀.coeff (2 ^ t) = μ t := by
          dsimp only [P_L₀, linPoly]
          rw [finsetSum_coeff, Finset.sum_eq_single t]
          · rw [coeff_C_mul, coeff_X_pow_self, mul_one, hL₀_coeff]
          · intro j _ hne
            have hpne : 2 ^ t ≠ 2 ^ j := fun h => hne (Nat.pow_right_injective (by norm_num) h).symm
            rw [coeff_C_mul, coeff_X_pow, if_neg hpne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) hnot
        rw [hc] at this; exact hμt_ne this
      have hsub : (Finset.univ : Finset (LinearMap.ker fL₀)).image (fun x => x.val) ⊆ P_L₀.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        dsimp only [P_L₀]
        rw [skewEval_linPoly]
        have hsum_eq : (∑ j ∈ Finset.range (t + 1), C (L₀.coeff j) * X ^ j) = L₀ := by
          rw [← hL₀_deg]; exact (Polynomial.as_sum_range_C_mul_X_pow L₀).symm
        rw [hsum_eq]; exact y.2
      calc Fintype.card (LinearMap.ker fL₀)
          = ((Finset.univ : Finset (LinearMap.ker fL₀)).image (fun x => x.val)).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ P_L₀.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P_L₀.roots.card := Multiset.toFinset_card_le _
        _ ≤ P_L₀.natDegree := Polynomial.card_roots' P_L₀
        _ ≤ 2 ^ t := hP_deg
    have hker_dim : Module.finrank F2 (LinearMap.ker fL₀) ≤ t := by
      have hcard_ker : Fintype.card (LinearMap.ker fL₀) = 2 ^ Module.finrank F2 (LinearMap.ker fL₀) := by
        rw [Module.card_eq_pow_finrank (K := F2), ZMod.card]
      rw [hcard_ker] at hker_card
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hker_card
    have hrn := LinearMap.finrank_range_add_finrank_ker (fL₀.comp U.subtype)
    have hrange : LinearMap.range (fL₀.comp U.subtype) = U' := by
      ext y; simp only [U', LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists, exists_prop]; exact Iff.rfl
    have hker_le : Module.finrank F2 (LinearMap.ker (fL₀.comp U.subtype)) ≤
        Module.finrank F2 (LinearMap.ker fL₀) := by
      calc Module.finrank F2 (LinearMap.ker (fL₀.comp U.subtype))
          = Module.finrank F2 ((LinearMap.ker (fL₀.comp U.subtype)).map U.subtype) :=
            (Submodule.finrank_map_subtype_eq U _).symm
        _ ≤ Module.finrank F2 (LinearMap.ker fL₀) := Submodule.finrank_mono (by
            rintro _ ⟨w, hw, rfl⟩; exact hw)
    rw [hrange, hU] at hrn
    dsimp only [d']; omega
  have hd'_le : d' ≤ k' := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (fL₀.comp U.subtype)
    have hrange : LinearMap.range (fL₀.comp U.subtype) = U' := by
      ext y; simp only [U', LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists, exists_prop]; exact Iff.rfl
    rw [hrange, hU] at hrn; dsimp only [d']; omega
  have hd'_pos : 0 < d' := by omega
  have hd'_lt : d' < n := by omega
  -- Construct `P_{U'}` (monic skew poly of degree `d'`) and `Q_{U'}` with `skewMul P_{U'} Q_{U'} = X^n - 1`
  obtain ⟨α', hα'_d, _, hP'_root⟩ := exists_linPoly_of_submodule U'
  let P_U' : K[X] := ∑ j ∈ Finset.range (d' + 1), C (α' j) * X ^ j
  have hPU'_coeff : ∀ j, P_U'.coeff j = if j ≤ d' then α' j else 0 := fun j => by
    dsimp only [P_U']; rw [finsetSum_coeff]
    split_ifs with hj
    · rw [Finset.sum_eq_single j]
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro i _ hij; rw [coeff_C_mul, coeff_X_pow, if_neg hij.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have hPU'_deg : P_U'.natDegree = d' := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; rw [hPU'_coeff, if_neg (by omega)]
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hPU'_coeff, if_pos le_rfl, hα'_d]; exact one_ne_zero)
  have hPU'_ne : P_U' ≠ 0 := fun h0 => by
    have := congrArg (fun p : K[X] => p.coeff d') h0
    rw [hPU'_coeff, if_pos le_rfl, hα'_d, coeff_zero] at this; exact one_ne_zero this
  have hPU'_eval : ∀ x : K, skewEval P_U' x = 0 ↔ x ∈ U' := fun x => by
    rw [← hP'_root x, skewEval_linPoly]
  -- Also `X^n - 1 ∈ P_U' · K[τ]` via `exists_surjective_linPoly_with_gap` on `U'`!
  obtain ⟨β', hβ'_m, _, hQ'_mem, _, _⟩ := exists_surjective_linPoly_with_gap hn0 hd'_pos hd'_lt U' rfl
  let Q_U' : K[X] := ∑ j ∈ Finset.range (n - d' + 1), C (β' j) * X ^ j
  have hXn_ideal : InRightIdeal P_U' (X ^ n - 1) := by
    have hzero : ∀ x : K, skewEval (skewMul P_U' Q_U') x = 0 := fun x => by
      rw [skewEval_skewMul, hPU'_eval]
      have h1 : skewEval Q_U' x = (linPoly β' (n - d')).eval x := (skewEval_linPoly β' (n - d') x).symm
      rw [h1]; exact hQ'_mem x
    obtain ⟨A0, hA0⟩ := exists_skewMul_X_pow_sub_one_of_skewEval_zero hn hcard (skewMul P_U' Q_U') hzero
    have hQU'_coeff : ∀ j, Q_U'.coeff j = if j ≤ n - d' then β' j else 0 := fun j => by
      dsimp only [Q_U']; rw [finsetSum_coeff]
      split_ifs with hj
      · rw [Finset.sum_eq_single j]
        · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
        · intro i _ hij; rw [coeff_C_mul, coeff_X_pow, if_neg hij.symm, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · refine Finset.sum_eq_zero fun i hi => ?_
        have hi_le : i ≤ n - d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    have hQU'_deg : Q_U'.natDegree = n - d' := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk; rw [hQU'_coeff, if_neg (by omega)]
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hQU'_coeff, if_pos le_rfl, hβ'_m]; exact one_ne_zero)
    have hQU'_ne : Q_U' ≠ 0 := fun h0 => by
      have := congrArg (fun p : K[X] => p.coeff (n - d')) h0
      rw [hQU'_coeff, if_pos le_rfl, hβ'_m, coeff_zero] at this; exact one_ne_zero this
    have hXn_deg : (X ^ n - 1 : K[X]).natDegree = n := by
      have hsub : (X ^ n - 1 : K[X]) = X ^ n + 1 := charTwo_sub_eq_add _ _
      rw [hsub]
      apply le_antisymm
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (natDegree_X_pow_le n) ?_)
        rw [natDegree_one]; omega
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [coeff_add, coeff_X_pow_self, coeff_one, if_neg hn0, add_zero]; exact one_ne_zero
    have hXn_ne : (X ^ n - 1 : K[X]) ≠ 0 := fun h0 => by
      rw [h0, natDegree_zero] at hXn_deg; omega
    have hA0_ne : A0 ≠ 0 := fun h0 => by
      rw [h0, zero_skewMul] at hA0; exact skewMul_ne_zero hPU'_ne hQU'_ne hA0
    have hA0_deg : A0.natDegree = 0 := by
      have h1 := natDegree_skewMul hPU'_ne hQU'_ne
      have h2 := natDegree_skewMul hA0_ne hXn_ne
      rw [hA0] at h1; rw [hPU'_deg, hQU'_deg] at h1; rw [hXn_deg] at h2; omega
    have hA0_eq_C : A0 = C (A0.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hA0_deg
    have hc0_ne : A0.coeff 0 ≠ 0 := fun h0 => hA0_ne (by rw [hA0_eq_C, h0, map_zero])
    rw [hA0_eq_C, skewMul_C_left] at hA0
    refine ⟨C (A0.coeff 0)⁻¹ * Q_U', ?_⟩
    -- Note `skewMul P_U' (C c * Q_U')`: wait, `skewMul` is NOT `K`-linear on the right!
    -- Instead check `A0.coeff 0 = 1` directly from the `n`-th coefficient of `hA0`!
    have hcoeff_n := congrArg (fun p : K[X] => p.coeff n) hA0
    have hlhs_n : (skewMul P_U' Q_U').coeff n = 1 := by
      have hlead := skewMul_coeff_range P_U' Q_U' n
      rw [hlead, Finset.sum_eq_single d']
      · rw [hPU'_coeff, hQU'_coeff, if_pos le_rfl, if_pos le_rfl, hα'_d, hβ'_m, one_pow, mul_one]
      · intro i hi hne
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hgt : d' < i
        · rw [hPU'_coeff, if_neg (by omega), zero_mul]
        · rw [hQU'_coeff, if_neg (by omega), zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hrhs_n : (C (A0.coeff 0) * (X ^ n - 1 : K[X])).coeff n = A0.coeff 0 := by
      rw [coeff_C_mul, coeff_sub, coeff_X_pow_self, coeff_one, if_neg hn0, sub_zero, mul_one]
    rw [hlhs_n, hrhs_n] at hcoeff_n
    rw [← hcoeff_n, map_one, one_mul] at hA0
    rw [← hcoeff_n, inv_one, map_one, one_mul]
    exact hA0.symm
  -- Helper: `X ^ (n * q) + 1 ∈ P_U' · K[τ]` for all `q : ℕ`
  have hXnq_ideal : ∀ q : ℕ, InRightIdeal P_U' (X ^ (n * q) + 1) := by
    intro q
    induction q with
    | zero =>
      have h0 : (X ^ (n * 0) + 1 : K[X]) = 0 := by
        simp only [Nat.mul_zero, pow_zero]
        ext i; rw [coeff_add, coeff_one, coeff_zero]
        split_ifs
        · have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
          calc (1 : K) + 1 = 2 * 1 := by ring
            _ = 0 := by rw [h2K, zero_mul]
        · simp
      rw [h0]; exact ⟨0, (skewMul_zero P_U').symm⟩
    | succ q ih =>
      have h1 : InRightIdeal P_U' (skewMul (X ^ n - 1) (X ^ (n * q))) := hXn_ideal.mul_right _
      have hsum := h1.add ih
      suffices heq : skewMul (X ^ n - 1) (X ^ (n * q)) + (X ^ (n * q) + 1) = X ^ (n * (q + 1)) + 1 by
        rwa [heq] at hsum
      have hsub : (X ^ n - 1 : K[X]) = X ^ n + 1 := charTwo_sub_eq_add _ _
      rw [hsub, skewMul_X_pow_right, add_mul, one_mul, ← pow_add, show n + n * q = n * (q + 1) by ring]
      ext i; simp only [coeff_add]
      have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
      set Z := (X ^ (n * q) : K[X]).coeff i
      calc (X ^ (n * (q + 1)) : K[X]).coeff i + Z + (Z + (1 : K[X]).coeff i)
          = (X ^ (n * (q + 1)) : K[X]).coeff i + (1 : K[X]).coeff i + 2 * Z := by ring
        _ = (X ^ (n * (q + 1)) : K[X]).coeff i + (1 : K[X]).coeff i := by rw [h2K, zero_mul, add_zero]
  -- `skewMul P_U' R = skewMul A (X^n - 1)` for some nonzero `A` of degree `t₀ ≤ t ≤ r - 3`
  have hPU'R_zero : ∀ x : K, skewEval (skewMul P_U' R) x = 0 := fun x => by
    rw [skewEval_skewMul, hPU'_eval]
    dsimp only [R]; rw [skewEval_skewMul]
    have hxU : skewEval Qsk x ∈ U := by
      have : skewEval Qsk x = (linPoly β m₀).eval x := (skewEval_linPoly β m₀ x).symm
      rw [this]; exact hQ_mem x
    exact ⟨skewEval Qsk x, hxU, rfl⟩
  obtain ⟨A, hA_eq⟩ := exists_skewMul_X_pow_sub_one_of_skewEval_zero hn hcard (skewMul P_U' R) hPU'R_zero
  have hXn_deg : (X ^ n - 1 : K[X]).natDegree = n := by
    have hsub : (X ^ n - 1 : K[X]) = X ^ n + 1 := charTwo_sub_eq_add _ _
    rw [hsub]
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (natDegree_X_pow_le n) ?_)
      rw [natDegree_one]; omega
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [coeff_add, coeff_X_pow_self, coeff_one, if_neg hn0, add_zero]; exact one_ne_zero
  have hXn_ne : (X ^ n - 1 : K[X]) ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at hXn_deg; omega
  have hA_ne : A ≠ 0 := fun h0 => by
    rw [h0, zero_skewMul] at hA_eq; exact skewMul_ne_zero hPU'_ne hR_ne hA_eq
  let t₀ := A.natDegree
  have ht₀_eq : t₀ + n = d' + (m₀ + t) := by
    have h1 := natDegree_skewMul hPU'_ne hR_ne
    have h2 := natDegree_skewMul hA_ne hXn_ne
    rw [hA_eq] at h1; rw [hPU'_deg, hR_deg] at h1; rw [hXn_deg] at h2; dsimp only [t₀]; omega
  have ht₀_le : t₀ ≤ t := by omega
  -- Split `R = R_lo + skewMul R_hi (X ^ b)` across gap `(a, b)`
  let R_lo : K[X] := ∑ i ∈ Finset.range (a + 1), C (R.coeff i) * X ^ i
  let R_hi : K[X] := ∑ j ∈ Finset.range (m₀ + t - b + 1), C (R.coeff (b + j)) * X ^ j
  have hRlo_coeff : ∀ k, R_lo.coeff k = if k ≤ a then R.coeff k else 0 := fun k => by
    dsimp only [R_lo]; rw [finsetSum_coeff]
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro i _ hik; rw [coeff_C_mul, coeff_X_pow, if_neg hik.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have hRhi_coeff : ∀ k, R_hi.coeff k = if k ≤ m₀ + t - b then R.coeff (b + k) else 0 := fun k => by
    dsimp only [R_hi]; rw [finsetSum_coeff]
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro i _ hik; rw [coeff_C_mul, coeff_X_pow, if_neg hik.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ m₀ + t - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have hR_split : R = R_lo + skewMul R_hi (X ^ b) := by
    ext k
    rw [coeff_add, hRlo_coeff, skewMul_X_pow_right, coeff_mul_X_pow']
    by_cases h1 : k ≤ a
    · rw [if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : k < b
      · rw [if_neg h1, if_neg (by omega), add_zero]
        exact hR_gap k (by omega) h2
      · rw [if_neg h1, zero_add, if_pos (by omega), hRhi_coeff]
        by_cases h3 : k - b ≤ m₀ + t - b
        · rw [if_pos h3, show b + (k - b) = k by omega]
        · rw [if_neg h3, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hRlo_ne : R_lo ≠ 0 := fun h0 => by
    have := congrArg (fun p : K[X] => p.coeff a) h0
    rw [hRlo_coeff, if_pos le_rfl, coeff_zero] at this; exact hRa_ne this
  have hRlo_deg : R_lo.natDegree = a := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; rw [hRlo_coeff, if_neg (by omega)]
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hRlo_coeff, if_pos le_rfl]; exact hRa_ne)
  -- `skewMul P_U' R_lo + A = skewMul B₁ (X ^ b)` with `s := n - b`
  have hb_lt_n : b < n := by omega
  let s := n - b
  have hs_pos : 1 ≤ s := by omega
  let B₁ : K[X] := skewMul A (X ^ s) + skewMul P_U' R_hi
  have hPlo_eq : skewMul P_U' R_lo + A = skewMul B₁ (X ^ b) := by
    have h1 := hA_eq
    rw [hR_split, skewMul_add_right] at h1
    have hsub : (X ^ n - 1 : K[X]) = X ^ n + 1 := charTwo_sub_eq_add _ _
    rw [hsub, skewMul_add_right, skewMul_one] at h1
    have hB1 : skewMul B₁ (X ^ b) = skewMul A (X ^ n) + skewMul P_U' (skewMul R_hi (X ^ b)) := by
      dsimp only [B₁]
      rw [skewMul_add_left, skewMul_assoc, skewMul_assoc, skewMul_X_pow_right, ← pow_add,
          show s + b = n by omega]
    rw [hB1]
    -- From `h1 : X + Y = Z + A`, deduce `X + A = Z + Y` in char 2!
    ext k
    have hk := congrArg (fun p : K[X] => p.coeff k) h1
    simp only [coeff_add] at hk ⊢
    have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
    set p1 := (skewMul P_U' R_lo).coeff k
    set p2 := (skewMul P_U' (skewMul R_hi (X ^ b))).coeff k
    set p3 := (skewMul A (X ^ n)).coeff k
    set p4 := A.coeff k
    calc p1 + p4 = (p1 + p2) + (p4 + p2) - 2 * p2 := by ring
      _ = (p3 + p4) + (p4 + p2) - 2 * p2 := by rw [hk]
      _ = p3 + p2 + 2 * p4 - 2 * p2 := by ring
      _ = p3 + p2 := by rw [h2K, zero_mul, zero_mul, add_zero, sub_zero]
  -- Compare `natDegree (skewMul P_U' R_lo) = d' + a` with `b`: must have `b ≤ d' + a` and `B₁.natDegree = d' + a - b`!
  have hPlo_ne : skewMul P_U' R_lo ≠ 0 := skewMul_ne_zero hPU'_ne hRlo_ne
  have hPlo_deg : (skewMul P_U' R_lo).natDegree = d' + a := by
    rw [natDegree_skewMul hPU'_ne hRlo_ne, hPU'_deg, hRlo_deg]
  have hPlo_add_A_top : (skewMul P_U' R_lo + A).coeff (d' + a) ≠ 0 := by
    rw [coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt (show t₀ < d' + a by omega), add_zero]
    rw [← hPlo_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hPlo_ne
  have hb_le_da : b ≤ d' + a := by
    by_contra hlt
    have h0 := congrArg (fun p : K[X] => p.coeff (d' + a)) hPlo_eq
    rw [skewMul_X_pow_right, coeff_mul_X_pow', if_neg hlt] at h0
    exact hPlo_add_A_top h0
  let w₀ := d' + a - b
  have hw₀_le : w₀ ≤ w := by omega
  have hB₁_ne : B₁ ≠ 0 := fun h0 => by
    rw [h0, zero_skewMul] at hPlo_eq
    exact hPlo_add_A_top (by rw [hPlo_eq, coeff_zero])
  have hB₁_deg : B₁.natDegree = w₀ := by
    have hsum_deg : (skewMul P_U' R_lo + A).natDegree = d' + a := by
      apply le_antisymm
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by rw [hPlo_deg]) (by omega))
      · exact Polynomial.le_natDegree_of_ne_zero hPlo_add_A_top
    have hXb_ne : (X ^ b : K[X]) ≠ 0 := pow_ne_zero b X_ne_zero
    have h1 := natDegree_skewMul hB₁_ne hXb_ne
    rw [← hPlo_eq, hsum_deg, natDegree_X_pow] at h1
    dsimp only [w₀]; omega
  -- Construct `A₁ := frobInvShift n s A` and prove `skewMul (X ^ s) A₁ + B₁ ∈ P_U' · K[τ]`!
  let A₁ := frobInvShift n s A
  have hA₁_ne : A₁ ≠ 0 := frobInvShift_ne_zero s hA_ne
  have hA₁_deg : A₁.natDegree = t₀ := frobInvShift_natDegree s A
  have hE1_ideal : InRightIdeal P_U' (skewMul (X ^ s) A₁ + B₁) := by
    have h1 : InRightIdeal P_U' (skewMul (skewMul P_U' R_lo) (X ^ s)) :=
      ⟨skewMul R_lo (X ^ s), skewMul_assoc _ _ _⟩
    have h2 : InRightIdeal P_U' (skewMul (X ^ n - 1) B₁) := hXn_ideal.mul_right B₁
    have hsum := h1.add h2
    suffices heq : skewMul (skewMul P_U' R_lo) (X ^ s) + skewMul (X ^ n - 1) B₁ =
        skewMul (X ^ s) A₁ + B₁ by
      rwa [heq] at hsum
    have hPlo_only : skewMul P_U' R_lo = A + skewMul B₁ (X ^ b) := by
      ext k
      have hk := congrArg (fun p : K[X] => p.coeff k) hPlo_eq
      simp only [coeff_add] at hk ⊢
      have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
      calc (skewMul P_U' R_lo).coeff k
          = (skewMul P_U' R_lo).coeff k + A.coeff k + A.coeff k - 2 * A.coeff k := by ring
        _ = (skewMul B₁ (X ^ b)).coeff k + A.coeff k - 2 * A.coeff k := by rw [hk]
        _ = A.coeff k + (skewMul B₁ (X ^ b)).coeff k := by rw [h2K, zero_mul, sub_zero]; ring
    rw [hPlo_only, skewMul_add_left, skewMul_assoc, skewMul_X_pow_right (X ^ b) s, ← pow_add,
        show b + s = n by omega, skewMul_X_pow_sub_one_comm hcard B₁]
    have hsub : (X ^ n - 1 : K[X]) = X ^ n + 1 := charTwo_sub_eq_add _ _
    rw [hsub, skewMul_add_right, skewMul_one, skewMul_X_pow_frobInvShift hn hcard s A]
    ext k; simp only [coeff_add]
    have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
    set Z := (skewMul B₁ (X ^ n)).coeff k
    calc (skewMul A (X ^ s)).coeff k + Z + (Z + B₁.coeff k)
        = (skewMul A (X ^ s)).coeff k + B₁.coeff k + 2 * Z := by ring
      _ = (skewMul A (X ^ s)).coeff k + B₁.coeff k := by rw [h2K, zero_mul, add_zero]
  -- Apply `ore_pigeonhole_contradiction`!
  exact ore_pigeonhole_contradiction (r := r) hn hT1 hcop (by omega) hw₀_le (by omega) (by omega)
    (by omega) P_U' A₁ B₁ hPU'_ne hPU'_deg hA₁_ne hA₁_deg hB₁_ne hB₁_deg
    hXn_ideal hXnq_ideal hE1_ideal

end RightIdealOre

/-! ## Section 3: General Lucas Telescoping, Char-2 `perm = det`, & Greedy Sliding-Window Bridge -/

section GeneralDegreeResistance

open AndXorCircuit

/-- **General Lucas Telescoping Identity (`lucas_mersenne_deriv`):**
In any field `K` of characteristic `2`, for EVERY `d ≥ 1` and every `z : K`:
  `(z + 1) ^ (2 ^ d - 1) + z ^ (2 ^ d - 1) = ∑ u ∈ Finset.range d, (z ^ 2 + z) ^ (2 ^ u - 1)`. -/
lemma lucas_mersenne_deriv {K : Type*} [Field K] [CharP K 2] (d : ℕ) (hd : 1 ≤ d) (z : K) :
    (z + 1) ^ (2 ^ d - 1) + z ^ (2 ^ d - 1) =
      ∑ u ∈ Finset.range d, (z ^ 2 + z) ^ (2 ^ u - 1) := by
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h11 : (1 : K) + 1 = 0 := by calc (1 : K) + 1 = 2 * 1 := by ring
    _ = 0 := by rw [h2K, zero_mul]
  have hpow_pos : ∀ u : ℕ, 1 ≤ 2 ^ u := fun u => Nat.one_le_pow u 2 (by norm_num)
  by_cases hz0 : z = 0
  · subst hz0
    rw [zero_add, one_pow, zero_pow (by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd; omega), add_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro u _ hu0
      have hge1 : 1 ≤ 2 ^ u - 1 := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ u by omega); omega
      simp [zero_pow (by omega : 2 ^ u - 1 ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · by_cases hz1 : z = 1
    · subst hz1
      rw [h11, one_pow, zero_pow (by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd; omega), zero_add]
      rw [Finset.sum_eq_single 0]
      · simp [h11]
      · intro u _ hu0
        have hge1 : 1 ≤ 2 ^ u - 1 := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ u by omega); omega
        simp [h11, zero_pow (by omega : 2 ^ u - 1 ≠ 0)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · let y : K := z ^ 2 + z
      have hy_eq : y = z * (z + 1) := by dsimp only [y]; ring
      have hz1_ne : z + 1 ≠ 0 := by
        intro h
        apply hz1
        calc z = (z + 1) + 1 := by rw [add_assoc, h11, add_zero]
          _ = 0 + 1 := by rw [h]
          _ = 1 := zero_add 1
      have hy_ne : y ≠ 0 := by rw [hy_eq]; exact mul_ne_zero hz0 hz1_ne
      apply mul_left_cancel₀ hy_ne
      have htele : ∑ u ∈ Finset.range d, y ^ (2 ^ u) = z ^ (2 ^ d) + z := by
        induction d with
        | zero => omega
        | succ m ih =>
          rw [Finset.sum_range_succ]
          by_cases hm0 : m = 0
          · subst hm0; simp [y]
          · rw [ih (by omega)]
            have hy_pow : y ^ (2 ^ m) = z ^ (2 ^ (m + 1)) + z ^ (2 ^ m) := by
              dsimp only [y]
              rw [charTwo_add_pow_two_pow, ← pow_mul, show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ]; ring]
            rw [hy_pow]
            calc z ^ 2 ^ m + z + (z ^ 2 ^ (m + 1) + z ^ 2 ^ m)
                = z ^ 2 ^ (m + 1) + z + 2 * z ^ 2 ^ m := by ring
              _ = z ^ 2 ^ (m + 1) + z := by rw [h2K, zero_mul, add_zero]
      have hrhs : y * ∑ u ∈ Finset.range d, y ^ (2 ^ u - 1) = z ^ (2 ^ d) + z := by
        rw [Finset.mul_sum, ← htele]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← pow_succ', show 2 ^ u - 1 + 1 = 2 ^ u by have := hpow_pos u; omega]
      have hlhs : y * ((z + 1) ^ (2 ^ d - 1) + z ^ (2 ^ d - 1)) = z ^ (2 ^ d) + z := by
        rw [hy_eq, mul_add]
        have hd_ge : 1 ≤ 2 ^ d := hpow_pos d
        have h1 : z * (z + 1) * (z + 1) ^ (2 ^ d - 1) = z * (z + 1) ^ (2 ^ d) := by
          rw [mul_assoc, ← pow_succ', show 2 ^ d - 1 + 1 = 2 ^ d by omega]
        have h2 : z * (z + 1) * z ^ (2 ^ d - 1) = (z + 1) * z ^ (2 ^ d) := by
          calc z * (z + 1) * z ^ (2 ^ d - 1) = (z + 1) * (z * z ^ (2 ^ d - 1)) := by ring
            _ = (z + 1) * z ^ (2 ^ d) := by rw [← pow_succ', show 2 ^ d - 1 + 1 = 2 ^ d by omega]
        rw [h1, h2, charTwo_add_pow_two_pow, one_pow]
        calc z * (z ^ 2 ^ d + 1) + (z + 1) * z ^ 2 ^ d
            = z ^ 2 ^ d + z + 2 * (z * z ^ 2 ^ d) := by ring
          _ = z ^ 2 ^ d + z := by rw [h2K, zero_mul, add_zero]
      exact hlhs.trans hrhs.symm

lemma testBit_eq_decide_mod2 (x r : ℕ) :
    x.testBit r = decide ((x / 2 ^ r) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt := Nat.mod_lt (x / 2 ^ r) (by norm_num : 0 < 2)
  interval_cases ((x / 2 ^ r) % 2) <;> rfl

/-- Binary-weight subadditivity under adding a single power of `2` (proved cleanly by induction on `n - p`). -/
lemma binWeight_add_pow_two_le' (n : ℕ) : ∀ (d p a : ℕ), n - p = d →
    binWeight n (a + 2 ^ p) ≤ binWeight n a + 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p a hd
    by_cases hpn : n ≤ p
    · have hmod : ∀ r < n, (a + 2 ^ p).testBit r = a.testBit r := fun r hr => by
        have hdvd : 2 ^ (r + 1) ∣ 2 ^ p := Nat.pow_dvd_pow 2 (by omega)
        have h1 : (a + 2 ^ p) % 2 ^ (r + 1) = a % 2 ^ (r + 1) := by
          rcases hdvd with ⟨q, hq⟩; rw [hq, Nat.add_mul_mod_self_left]
        have hdiv_mod : ∀ x : ℕ, x.testBit r = decide ((x % 2 ^ (r + 1)) / 2 ^ r = 1) := fun x => by
          rw [testBit_eq_decide_mod2]
          have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
          rw [hpow, Nat.mod_mul_right_div_self]
        rw [hdiv_mod, hdiv_mod, h1]
      unfold binWeight
      have hfilt : (Finset.range n).filter (fun r => (a + 2 ^ p).testBit r) =
          (Finset.range n).filter (fun r => a.testBit r) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]
        constructor <;> rintro ⟨hr, hb⟩ <;> exact ⟨hr, by simpa [hmod r hr] using hb⟩
      rw [hfilt]; omega
    · by_cases hbit : a.testBit p = false
      · have hand : a &&& (2 ^ p) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hpi : p = i
          · subst hpi; simp [hbit]
          · simp [hpi]
        have hxor : a + 2 ^ p = a ^^^ 2 ^ p := add_eq_xor_of_and_eq_zero a (2 ^ p) hand
        unfold binWeight
        have hsub : (Finset.range n).filter (fun r => (a + 2 ^ p).testBit r) ⊆
            insert p ((Finset.range n).filter (fun r => a.testBit r)) := by
          intro r hr
          rw [Finset.mem_filter] at hr
          rw [hxor, Nat.testBit_xor, Nat.testBit_two_pow] at hr
          by_cases hpr : p = r
          · subst hpr; exact Finset.mem_insert_self _ _
          · rw [Finset.mem_insert]; right; rw [Finset.mem_filter]
            exact ⟨hr.1, by simpa [hpr] using hr.2⟩
        exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      · have hbit1 : a.testBit p = true := by
          cases h : a.testBit p
          · exact absurd h hbit
          · rfl
        have h1_mod : (a / 2 ^ p) % 2 = 1 := by
          rw [testBit_eq_decide_mod2, decide_eq_true_eq] at hbit1; exact hbit1
        have hge : 2 ^ p ≤ a := by
          have hpos : 1 ≤ a / 2 ^ p :=
            Nat.pos_of_ne_zero (fun h0 => by rw [h0] at h1_mod; norm_num at h1_mod)
          calc 2 ^ p = 2 ^ p * 1 := (mul_one _).symm
            _ ≤ 2 ^ p * (a / 2 ^ p) := Nat.mul_le_mul_left _ hpos
            _ ≤ a := Nat.mul_div_le a (2 ^ p)
        let a' := a - 2 ^ p
        have ha_eq : a = a' + 2 ^ p := (Nat.sub_add_cancel hge).symm
        have ha'_bit : a'.testBit p = false := by
          have hdiv : a / 2 ^ p = a' / 2 ^ p + 1 := by
            rw [ha_eq, Nat.add_div_right _ (pow_pos (by norm_num) p)]
          have h2 : (a' / 2 ^ p) % 2 = 0 := by omega
          rw [testBit_eq_decide_mod2, h2]; rfl
        have hhand' : a' &&& (2 ^ p) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hpi : p = i
          · subst hpi; simp [ha'_bit]
          · simp [hpi]
        have hxor' : a = a' ^^^ 2 ^ p := by rw [ha_eq]; exact add_eq_xor_of_and_eq_zero _ _ hhand'
        have hwt_eq : binWeight n a = binWeight n a' + 1 := by
          unfold binWeight
          have hfilt : (Finset.range n).filter (fun r => a.testBit r) =
              insert p ((Finset.range n).filter (fun r => a'.testBit r)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
            rw [hxor', Nat.testBit_xor, Nat.testBit_two_pow]
            by_cases hpr : p = r
            · subst hpr; simp [ha'_bit, show p < n by omega]
            · simp [hpr, Ne.symm hpr]
          have hp_not : p ∉ (Finset.range n).filter (fun r => a'.testBit r) := by simp [ha'_bit]
          rw [hfilt, Finset.card_insert_of_notMem hp_not]
        have hsum_eq : a + 2 ^ p = a' + 2 ^ (p + 1) := by rw [ha_eq, pow_succ]; ring
        rw [hsum_eq]
        have hrec := ih (n - (p + 1)) (by omega) (p + 1) a' rfl
        omega

/-- Binary weight of `redExp n (∑ t ∈ S, 2 ^ (f t))` is at most `S.card`! -/
lemma binWeight_redExp_sum_pow_two_le {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (S : Finset α) (f : α → ℕ) (hf : ∀ x ∈ S, f x < n) :
    binWeight n (redExp n (∑ x ∈ S, 2 ^ (f x))) ≤ S.card := by
  classical
  -- Helper: `binWeight n (redExp n (a + 2 ^ p)) ≤ binWeight n a + 1` for `a < 2 ^ n`, `p < n`
  have hstep : ∀ a p : ℕ, a < 2 ^ n → p < n →
      binWeight n (redExp n (a + 2 ^ p)) ≤ binWeight n a + 1 := by
    intro a p ha hp
    have hpow_pos : 0 < 2 ^ n := pow_pos (by norm_num) n
    have hpow_ge2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hp_lt : 2 ^ p < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hp
    have hpos : 0 < a + 2 ^ p := by positivity
    by_cases hlt : a + 2 ^ p < 2 ^ n
    · have hred : redExp n (a + 2 ^ p) = a + 2 ^ p := by
        unfold redExp; rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hred]
      exact binWeight_add_pow_two_le' n (n - p) p a rfl
    · -- Wraparound: `2 ^ n ≤ a + 2 ^ p < 2 ^ (n + 1) - 1`, so `redExp n (a + 2 ^ p) = (a + 2 ^ p - 2 ^ n) + 1`!
      have hred : redExp n (a + 2 ^ p) = (a + 2 ^ p - 2 ^ n) + 1 := by
        unfold redExp; rw [if_neg (by omega)]
        have hsub : a + 2 ^ p - 1 = (a + 2 ^ p - 2 ^ n) + (2 ^ n - 1) := by omega
        have hsmall : a + 2 ^ p - 2 ^ n < 2 ^ n - 1 := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hsmall]
      rw [hred]
      -- Note `binWeight n (a + 2 ^ p - 2 ^ n) = binWeight n (a + 2 ^ p)` since bit `n` is outside `range n`!
      -- Even better: `binWeight n (a + 2 ^ p) ≤ binWeight n a` because carry reached bit `n`!
      have hbit_n : ∀ x : ℕ, 2 ^ n ≤ x → x < 2 ^ (n + 1) → binWeight n (x - 2 ^ n) = binWeight n x := by
        intro x hx1 hx2
        have hmod : ∀ r < n, (x - 2 ^ n).testBit r = x.testBit r := fun r hr => by
          have hdvd : 2 ^ (r + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
          have h1 : x % 2 ^ (r + 1) = (x - 2 ^ n) % 2 ^ (r + 1) := by
            rcases hdvd with ⟨q, hq⟩
            calc x % 2 ^ (r + 1) = ((x - 2 ^ n) + 2 ^ n) % 2 ^ (r + 1) := by rw [Nat.sub_add_cancel hx1]
              _ = ((x - 2 ^ n) + 2 ^ (r + 1) * q) % 2 ^ (r + 1) := by rw [hq]
              _ = (x - 2 ^ n) % 2 ^ (r + 1) := Nat.add_mul_mod_self_left _ _ _
          have hdiv_mod : ∀ y : ℕ, y.testBit r = decide ((y % 2 ^ (r + 1)) / 2 ^ r = 1) := fun y => by
            rw [testBit_eq_decide_mod2]
            have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
            rw [hpow, Nat.mod_mul_right_div_self]
          rw [hdiv_mod, hdiv_mod, h1]
        unfold binWeight
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range]
        constructor <;> rintro ⟨hr, hb⟩ <;> exact ⟨hr, by simpa [hmod r hr] using hb⟩
      -- Prove directly `binWeight n (a + 2 ^ p) ≤ binWeight n a` whenever `2 ^ n ≤ a + 2 ^ p` (`a < 2 ^ n`, `p < n`)!
      have hcarry : ∀ (d : ℕ) (q b : ℕ), n - q = d → b < 2 ^ n → q < n → 2 ^ n ≤ b + 2 ^ q →
          binWeight n (b + 2 ^ q) ≤ binWeight n b := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          intro q b hd hb hq hge_n
          -- Bit `q` of `b` MUST be `1` (if `0`, then `b + 2^q = b ^^^ 2^q < 2^n`, impossible!)
          have hbit1 : b.testBit q = true := by
            by_contra h0
            have hf0 : b.testBit q = false := by cases h : b.testBit q <;> simp_all
            have hand : b &&& (2 ^ q) = 0 := by
              apply Nat.eq_of_testBit_eq; intro i
              rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
              by_cases hqi : q = i
              · subst hqi; simp [hf0]
              · simp [hqi]
            have hxor : b + 2 ^ q = b ^^^ 2 ^ q := add_eq_xor_of_and_eq_zero b (2 ^ q) hand
            have hlt_n : (b ^^^ 2 ^ q) < 2 ^ n :=
              Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by norm_num) hq)
            omega
          have h1_mod : (b / 2 ^ q) % 2 = 1 := by
            rw [testBit_eq_decide_mod2, decide_eq_true_eq] at hbit1; exact hbit1
          have hge_q : 2 ^ q ≤ b := by
            have hpos : 1 ≤ b / 2 ^ q :=
              Nat.pos_of_ne_zero (fun h0 => by rw [h0] at h1_mod; norm_num at h1_mod)
            calc 2 ^ q = 2 ^ q * 1 := (mul_one _).symm
              _ ≤ 2 ^ q * (b / 2 ^ q) := Nat.mul_le_mul_left _ hpos
              _ ≤ b := Nat.mul_div_le b (2 ^ q)
          let b' := b - 2 ^ q
          have hb_eq : b = b' + 2 ^ q := (Nat.sub_add_cancel hge_q).symm
          have hb'_bit : b'.testBit q = false := by
            have hdiv : b / 2 ^ q = b' / 2 ^ q + 1 := by
              rw [hb_eq, Nat.add_div_right _ (pow_pos (by norm_num) q)]
            rw [testBit_eq_decide_mod2, show (b' / 2 ^ q) % 2 = 0 by omega]; rfl
          have hhand' : b' &&& (2 ^ q) = 0 := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hqi : q = i
            · subst hqi; simp [hb'_bit]
            · simp [hqi]
          have hxor' : b = b' ^^^ 2 ^ q := by rw [hb_eq]; exact add_eq_xor_of_and_eq_zero _ _ hhand'
          have hwt_eq : binWeight n b = binWeight n b' + 1 := by
            unfold binWeight
            have hfilt : (Finset.range n).filter (fun r => b.testBit r) =
                insert q ((Finset.range n).filter (fun r => b'.testBit r)) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
              rw [hxor', Nat.testBit_xor, Nat.testBit_two_pow]
              by_cases hqr : q = r
              · subst hqr; simp [hb'_bit, hq]
              · simp [hqr, Ne.symm hqr]
            have hq_not : q ∉ (Finset.range n).filter (fun r => b'.testBit r) := by simp [hb'_bit]
            rw [hfilt, Finset.card_insert_of_notMem hq_not]
          have hsum_eq : b + 2 ^ q = b' + 2 ^ (q + 1) := by rw [hb_eq, pow_succ]; ring
          rw [hsum_eq]
          by_cases hq1 : q + 1 < n
          · have hrec := ih (n - (q + 1)) (by omega) (q + 1) b' rfl (by omega) hq1 (by omega)
            omega
          · have hqn : q + 1 = n := by omega
            rw [hqn]
            have hmod : binWeight n (b' + 2 ^ n) = binWeight n b' := by
              have h1 := hbit_n (b' + 2 ^ n) (by omega) (by rw [pow_succ]; omega)
              rw [Nat.add_sub_cancel] at h1; exact h1.symm
            omega
      have h1 := binWeight_add_pow_two_le' n (n - 0) 0 (a + 2 ^ p - 2 ^ n) rfl
      rw [pow_zero] at h1
      have h2 := hbit_n (a + 2 ^ p) (by omega) (by rw [pow_succ]; omega)
      have h3 := hcarry (n - p) p a rfl ha hp (by omega)
      omega
  -- Induct on `S` using `hstep` and `redExp n (redExp n x + y) = redExp n (x + y)`!
  have hred_add : ∀ x y : ℕ, redExp n (redExp n x + y) = redExp n (x + y) := by
    intro x y
    have hpow_ge2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    by_cases hx : x = 0
    · subst hx; simp [redExp]
    · by_cases hy : y = 0
      · subst hy; simp [redExp]
        rw [if_neg hx, if_neg (by omega), Nat.add_sub_cancel, Nat.mod_mod]
      · unfold redExp
        rw [if_neg hx, if_neg (by omega), if_neg (by omega)]
        congr 1
        have h1 : (x - 1) % (2 ^ n - 1) + 1 + y - 1 = (x - 1) % (2 ^ n - 1) + y := by omega
        have h2 : x + y - 1 = (x - 1) + y := by omega
        rw [h1, h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  induction S using Finset.induction_on with
  | empty => simp [redExp, binWeight_zero]
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, add_comm (2 ^ f x), ← hred_add]
    have hlt := redExp_lt hn (∑ y ∈ S, 2 ^ f y)
    have hfx : f x < n := hf x (Finset.mem_insert_self x S)
    have h1 := hstep (redExp n (∑ y ∈ S, 2 ^ f y)) (f x) hlt hfx
    have h2 := ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))
    omega

/-- **General Weight-`r` Reduced-Exponent Uniqueness (`redExp_sum_fin_pow_two_eq_iff`):**
For `r < n`, pairwise-distinct `e : Fin r → ℕ` (`e t < n`), and any `f : Fin r → ℕ` (`f t < n`),
  `redExp n (∑ t : Fin r, 2 ^ (f t)) = ∑ t : Fin r, 2 ^ (e t) ↔ Finset.univ.image f = Finset.univ.image e`. -/
lemma redExp_sum_fin_pow_two_eq_iff {n r : ℕ} (hrn : r < n)
    (e : Fin r → ℕ) (he_lt : ∀ t, e t < n) (he_inj : Function.Injective e)
    (f : Fin r → ℕ) (hf_lt : ∀ t, f t < n) :
    redExp n (∑ t : Fin r, 2 ^ (f t)) = ∑ t : Fin r, 2 ^ (e t) ↔
      Finset.univ.image f = Finset.univ.image e := by
  classical
  have hn1 : 1 ≤ n := by omega
  -- Helper: `testBit` of a sum of distinct powers of `2`
  have htb_finset : ∀ (T : Finset ℕ) (x : ℕ), (∑ a ∈ T, 2 ^ a).testBit x = decide (x ∈ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro x; simp
    | insert a T ha ih =>
      intro x
      rw [Finset.sum_insert ha]
      have hand : (2 ^ a) &&& (∑ b ∈ T, 2 ^ b) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, ih i, Nat.zero_testBit]
        by_cases hia : a = i
        · subst hia; simp [ha]
        · simp [hia]
      rw [add_eq_xor_of_and_eq_zero _ _ hand, Nat.testBit_xor, Nat.testBit_two_pow, ih x]
      by_cases hax : a = x
      · subst hax; simp [ha]
      · simp [hax, Ne.symm hax]
  have hsum_lt : ∀ (T : Finset ℕ), (∀ a ∈ T, a < n) → T.card < n → ∑ a ∈ T, 2 ^ a < 2 ^ n - 1 := by
    intro T hT hcard
    have hsub : T ⊂ Finset.range n := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha => Finset.mem_range.mpr (hT a ha), ?_⟩
      intro heq; rw [heq, Finset.card_range] at hcard; omega
    obtain ⟨m, hm_range, hm_not⟩ := Finset.exists_of_ssubset hsub
    have hle : ∑ a ∈ insert m T, 2 ^ a ≤ ∑ a ∈ Finset.range n, 2 ^ a :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset hm_range (fun a ha => Finset.mem_range.mpr (hT a ha)))
    rw [Finset.sum_insert hm_not] at hle
    have hgeom : ∀ k : ℕ, ∑ a ∈ Finset.range k, 2 ^ a = 2 ^ k - 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk]
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        rw [pow_succ]; omega
    have hgeom_n := hgeom n
    have hm_pos : 0 < 2 ^ m := pow_pos (by norm_num) m
    omega
  have he_sum : ∑ t : Fin r, 2 ^ (e t) = ∑ a ∈ Finset.univ.image e, 2 ^ a := by
    rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
  have he_wt : binWeight n (∑ t : Fin r, 2 ^ (e t)) = r := by
    rw [he_sum]; unfold binWeight
    have hfilt : (Finset.range n).filter (fun x => (∑ a ∈ Finset.univ.image e, 2 ^ a).testBit x) =
        Finset.univ.image e := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, htb_finset, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact ⟨he_lt t, hx⟩
    rw [hfilt, Finset.card_image_of_injective _ he_inj, Finset.card_fin]
  constructor
  · intro heq
    -- First show `f` MUST be injective (else merging two equal powers gives `binWeight ≤ r - 1 < r`!)
    have hf_inj : Function.Injective f := by
      by_contra hninj
      unfold Function.Injective at hninj
      push Not at hninj
      rcases hninj with ⟨t₁, t₂, hft, hne⟩
      -- Remove `t₁, t₂` and replace with a single power `2 ^ ((f t₁ + 1) % n)`!
      let S' : Finset (Fin r) := (Finset.univ.erase t₁).erase t₂
      have ht2_mem : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have hsum_f : ∑ t : Fin r, 2 ^ (f t) = (∑ t ∈ S', 2 ^ (f t)) + 2 ^ (f t₁ + 1) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun t => 2 ^ (f t)) (Finset.mem_univ t₁)
        have h2 := Finset.add_sum_erase (Finset.univ.erase t₁) (fun t => 2 ^ (f t)) ht2_mem
        rw [← h1, ← h2, ← hft, pow_succ]; ring
      have hcard_S' : S'.card = r - 2 := by
        dsimp only [S']
        rw [Finset.card_erase_of_mem ht2_mem, Finset.card_erase_of_mem (Finset.mem_univ t₁),
            Finset.card_fin]
        omega
      -- `redExp n (A + 2^(p+1)) = redExp n (A + 2^((p+1) % n))` since `2^n ≡ 1 (mod 2^n - 1)`!
      have hred_wrap : redExp n ((∑ t ∈ S', 2 ^ (f t)) + 2 ^ (f t₁ + 1)) =
          redExp n ((∑ t ∈ S', 2 ^ (f t)) + 2 ^ ((f t₁ + 1) % n)) := by
        by_cases hlt : f t₁ + 1 < n
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq_n : f t₁ + 1 = n := by have := hf_lt t₁; omega
          rw [heq_n, Nat.mod_self, pow_zero]
          have hpow_ge2 : 2 ≤ 2 ^ n := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
          unfold redExp
          rw [if_neg (by positivity), if_neg (by positivity)]
          congr 1
          have h1 : (∑ t ∈ S', 2 ^ f t) + 2 ^ n - 1 = (∑ t ∈ S', 2 ^ f t) + (2 ^ n - 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.add_sub_cancel]
      -- Sum over `Option (Fin r)` of size `S'.card + 1 = r - 1`!
      let T_opt : Finset (Option (Fin r)) := insert none (S'.image some)
      let g_opt : Option (Fin r) → ℕ := fun o => match o with
        | none => (f t₁ + 1) % n
        | some t => f t
      have hsum_opt : ∑ o ∈ T_opt, 2 ^ (g_opt o) = (∑ t ∈ S', 2 ^ (f t)) + 2 ^ ((f t₁ + 1) % n) := by
        dsimp only [T_opt]
        rw [Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
        dsimp only [g_opt]; ring
      have hwt_le := binWeight_redExp_sum_pow_two_le hn1 T_opt g_opt (by
        intro o ho
        rcases Finset.mem_insert.mp ho with rfl | hmem
        · exact Nat.mod_lt _ (by omega)
        · rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩; exact hf_lt t)
      rw [hsum_opt, ← hred_wrap, ← hsum_f, heq, he_wt] at hwt_le
      have hcard_opt : T_opt.card = r - 1 := by
        dsimp only [T_opt]
        rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h), hcard_S']
        have : 2 ≤ r := by
          by_contra hlt2
          have hle1 : r ≤ 1 := by omega
          exact hne (Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega))
        omega
      omega
    -- Now `f` is injective, so `∑ t, 2 ^ (f t) < 2 ^ n - 1` and `redExp` is identity!
    have hf_sum : ∑ t : Fin r, 2 ^ (f t) = ∑ a ∈ Finset.univ.image f, 2 ^ a := by
      rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have hf_card : (Finset.univ.image f).card = r := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hf_lt_pow : ∑ t : Fin r, 2 ^ (f t) < 2 ^ n - 1 := by
      rw [hf_sum]
      exact hsum_lt _ (fun a ha => by rcases Finset.mem_image.mp ha with ⟨t, _, rfl⟩; exact hf_lt t) (by omega)
    have hraw : ∑ a ∈ Finset.univ.image f, 2 ^ a = ∑ a ∈ Finset.univ.image e, 2 ^ a := by
      rw [← hf_sum, ← he_sum, ← heq]
      by_cases hr0 : r = 0
      · subst hr0; simp [redExp]
      · have hpos : 0 < ∑ t : Fin r, 2 ^ (f t) := by
          have : 0 < 2 ^ f ⟨0, by omega⟩ := pow_pos (by norm_num) _
          have hle := Finset.single_le_sum (f := fun t : Fin r => 2 ^ (f t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
          omega
        unfold redExp
        rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    ext x
    have htb := congrArg (fun m => m.testBit x) hraw
    rw [htb_finset, htb_finset] at htb
    simpa using htb
  · intro himg
    have hf_inj : Function.Injective f := by
      have hcard_f : (Finset.univ.image f).card = (Finset.univ : Finset (Fin r)).card := by
        rw [himg, Finset.card_image_of_injective _ he_inj]
      intro a b hab
      exact Finset.injOn_of_card_image_eq hcard_f (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hsum_eq : ∑ t : Fin r, 2 ^ (f t) = ∑ t : Fin r, 2 ^ (e t) := by
      rw [Finset.sum_image (fun a _ b _ h => hf_inj h) |>.symm, himg,
          Finset.sum_image (fun a _ b _ h => he_inj h)]
    rw [hsum_eq]
    by_cases hr0 : r = 0
    · subst hr0; simp [redExp]
    · have hpos : 0 < ∑ t : Fin r, 2 ^ (e t) := by
        have : 0 < 2 ^ e ⟨0, by omega⟩ := pow_pos (by norm_num) _
        have hle := Finset.single_le_sum (f := fun t : Fin r => 2 ^ (e t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
        omega
      have he_lt_pow : ∑ t : Fin r, 2 ^ (e t) < 2 ^ n - 1 := by
        rw [he_sum]
        refine hsum_lt _ (fun a ha => by rcases Finset.mem_image.mp ha with ⟨t, _, rfl⟩; exact he_lt t) ?_
        rw [Finset.card_image_of_injective _ he_inj, Finset.card_fin]; exact hrn
      unfold redExp
      rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **Characteristic-2 Permanent = Determinant (`det_eq_sum_perm_charTwo`):**
Over any field `K` of characteristic `2`, `Matrix.det M = ∑ σ : Equiv.Perm (Fin d), ∏ i, M (σ i) i`. -/
lemma det_eq_sum_perm_charTwo {K : Type*} [Field K] [CharP K 2] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) K) :
    M.det = ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, M (σ i) i := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hneg1 : (-1 : K) = 1 := by
    have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have h11 : (1 : K) + 1 = 0 := by calc (1 : K) + 1 = 2 * 1 := by ring
      _ = 0 := by rw [h2K, zero_mul]
    exact neg_eq_iff_add_eq_zero.mpr h11
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
  · rw [h1, one_smul]
  · rw [hneg, Units.neg_smul, one_smul]
    calc -(∏ i : Fin d, M (σ i) i) = (-1 : K) * ∏ i : Fin d, M (σ i) i := by ring
      _ = 1 * ∏ i : Fin d, M (σ i) i := by rw [hneg1]
      _ = ∏ i : Fin d, M (σ i) i := one_mul _

/-- **Greedy Sliding-Window Basis Bridge (`greedy_sliding_window_basis`):**
Suppose `d₀ := r - 2`, `4 ≤ r`, `w ≥ r - 1`, `ℓ + w + 1 = k'`, `n + 2 * r - 1 ≤ 2 * k' + d₀ * (w - r + 2)`,
and EVERY contiguous window `[a₀, a₀ + ℓ - 1] ⊆ [1, m₀ + r - 2]` (`m₀ := n - k'`) has full rank `d₀`
for column vectors `v : ℕ → (Fin d₀ → K)`.
Then there exists a strictly increasing chain `e : Fin d₀ → ℕ` inside `[1, m₀ + r - 2]` such that:
1. All consecutive steps (including `0 → e 0` and `e (d₀ - 1) → m₀ + r - 1`) are `≤ k' - r`, AND
2. The matrix `M u t := v (e t) u` is nonsingular (`M.det ≠ 0`)! -/
theorem greedy_sliding_window_basis {K : Type*} [Field K] {n k' r ℓ w : ℕ}
    (hkn : k' < n) (hr : 4 ≤ r) (hw_ge : r - 1 ≤ w)
    (hℓ_lo : r - 2 ≤ ℓ) (hℓw : ℓ + w + 1 = k') (hℓ_hi : ℓ ≤ (n - k') + r - 2)
    (hbridge : n + 2 * r - 1 ≤ 2 * k' + (r - 2) * (w + 2 - r))
    (v : ℕ → (Fin (r - 2) → K))
    (hfull : ∀ a₀ : ℕ, 1 ≤ a₀ → a₀ + ℓ - 1 ≤ (n - k') + r - 2 →
      ∀ lam : Fin (r - 2) → K, (∀ e, a₀ ≤ e → e ≤ a₀ + ℓ - 1 → (∑ u, lam u * v e u) = 0) → lam = 0) :
    ∃ e : Fin (r - 2) → ℕ,
      (∀ t : Fin (r - 2), 1 ≤ e t ∧ e t ≤ (n - k') + r - 2) ∧
      (∀ t₁ t₂ : Fin (r - 2), t₁ < t₂ → e t₁ < e t₂) ∧
      e ⟨0, by omega⟩ ≤ k' - r ∧
      (∀ t : Fin (r - 2), (ht : t.val + 1 < r - 2) →
        e ⟨t.val + 1, ht⟩ - e t ≤ k' - r) ∧
      ((n - k') + r - 1) - e ⟨r - 3, by omega⟩ ≤ k' - r ∧
      Matrix.det (fun u t : Fin (r - 2) => v (e t) u) ≠ 0 := by
  classical
  let d₀ := r - 2
  let m₀ := n - k'
  let s_step := k' - r
  let δ := w + 2 - r
  have hδ_pos : 1 ≤ δ := by dsimp only [δ]; omega
  have hstep_eq : δ + ℓ - 1 = s_step := by dsimp only [δ, s_step]; omega
  -- Helper: any proper subspace `S < ⊤` of `Fin d₀ → K` cannot contain `v(W)` for a full-rank window `W`!
  have hex_not_mem : ∀ (a₀ : ℕ), 1 ≤ a₀ → a₀ + ℓ - 1 ≤ m₀ + r - 2 →
      ∀ (S : Submodule K (Fin d₀ → K)), Module.finrank K S < d₀ →
      ∃ e : ℕ, a₀ ≤ e ∧ e ≤ a₀ + ℓ - 1 ∧ v e ∉ S := by
    intro a₀ ha1 ha2 S hSdim
    by_contra hall
    push Not at hall
    -- Use `Φ : (Fin d₀ → K) →ₗ[K] (S →ₗ[K] K)` sending `lam ↦ (x ↦ ∑ u, lam u * x.val u)`:
    -- `finrank domain = d₀ > finrank codomain = finrank S`, so `ker Φ ≠ ⊥`!
    let Φ : (Fin d₀ → K) →ₗ[K] (S →ₗ[K] K) :=
      { toFun := fun lam =>
          { toFun := fun x => ∑ u : Fin d₀, lam u * x.val u
            map_add' := fun x y => by rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => by simp [mul_add]
            map_smul' := fun c x => by
              simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by simp; ring }
        map_add' := fun l₁ l₂ => by ext x; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c l => by ext x; simp [Finset.mul_sum, mul_assoc] }
    have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
      intro hbot
      have h1 := LinearMap.finrank_range_add_finrank_ker Φ
      rw [hbot, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at h1
      have h2 : Module.finrank K (LinearMap.range Φ) ≤ Module.finrank K (S →ₗ[K] K) :=
        Submodule.finrank_le _
      have h3 : Module.finrank K (S →ₗ[K] K) = Module.finrank K S := Subspace.dual_finrank_eq
      omega
    obtain ⟨lam, hlam_ker, hlam_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have horth : ∀ e, a₀ ≤ e → e ≤ a₀ + ℓ - 1 → (∑ u : Fin d₀, lam u * v e u) = 0 := by
      intro e he1 he2
      have hve : v e ∈ S := hall e he1 he2
      have h0 : Φ lam ⟨v e, hve⟩ = 0 := by rw [hlam_ker]; rfl
      exact h0
    exact hlam_ne (hfull a₀ ha1 ha2 lam horth)
  -- Greedy induction building a `Finset ℕ` `E` of size `k ≤ d₀` in `[1, m₀ + r - 2]`!
  -- Invariant:
  -- 1. `E.card = k`, `∀ x ∈ E, 1 ≤ x ∧ x ≤ m₀ + r - 2`,
  -- 2. `LinearIndependent K (fun x : E => v x.val)`,
  -- 3. Every `y ∈ insert (m₀ + r - 1) E` with `y ≤ maxE` (Wait: even cleaner, EVERY element `y ∈ E` has
  --    an element `x ∈ insert 0 E` strictly below `y` within `s_step`: `x < y ∧ y - x ≤ s_step`!),
  -- 4. Either `m₀ + r - 1 - maxE ≤ s_step` OR `k * δ ≤ maxE` (where `maxE = E.sup id`)!
  have hfinset : ∀ k : ℕ, k ≤ d₀ →
      ∃ E : Finset ℕ,
        E.card = k ∧
        (∀ x ∈ E, 1 ≤ x ∧ x ≤ m₀ + r - 2) ∧
        LinearIndependent K (fun x : E => v x.val) ∧
        (∀ y ∈ E, ∃ x ∈ insert 0 E, x < y ∧ y - x ≤ s_step) ∧
        (m₀ + r - 1 - E.sup id ≤ s_step ∨ k * δ ≤ E.sup id) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _),
              linearIndependent_empty_type, fun _ h => absurd h (Finset.notMem_empty _), Or.inr (by simp)⟩
    | succ k ih =>
      intro hk
      obtain ⟨E, hcardE, hboundsE, hliE, hstepE, hprogE⟩ := ih (by omega)
      let maxE := E.sup id
      have hmaxE_mem : maxE ∈ insert 0 E := by
        by_cases hE0 : E = ∅
        · subst hE0; simp [maxE]
        · have hne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE0
          have h1 : E.sup id = E.max' hne := by
            apply le_antisymm
            · exact Finset.sup_le fun x hx => Finset.le_max' E x hx
            · exact Finset.le_sup (f := id) (Finset.max'_mem E hne)
          rw [show maxE = E.max' hne from h1]
          exact Finset.mem_insert_of_mem (Finset.max'_mem E hne)
      have hmaxE_le : maxE ≤ m₀ + r - 2 := by
        dsimp only [maxE]
        exact Finset.sup_le fun x hx => (hboundsE x hx).2
      let S : Submodule K (Fin d₀ → K) := Submodule.span K (Set.range (fun x : E => v x.val))
      have hSdim : Module.finrank K S < d₀ := by
        rw [finrank_span_eq_card hliE, Fintype.card_coe, hcardE]; omega
      -- Helper: inserting `e_new` with `v e_new ∉ S` preserves `LinearIndependent`!
      have hli_insert : ∀ (e_new : ℕ), e_new ∉ E → v e_new ∉ S →
          LinearIndependent K (fun x : ↥(insert e_new E) => v x.val) := by
        intro e_new he_notE he_notS
        rw [linearIndependent_iff']
        intro s g hsum i hi
        let i0 : ↥(insert e_new E) := ⟨e_new, Finset.mem_insert_self _ _⟩
        have hg0 : (if i0 ∈ s then g i0 else 0) = 0 := by
          by_contra hnz
          have hi0s : i0 ∈ s := by by_contra h; rw [if_neg h] at hnz; exact hnz rfl
          rw [if_pos hi0s] at hnz
          have h1 := Finset.add_sum_erase s (fun j => g j • v j.val) hi0s
          rw [hsum] at h1
          have hv_eq : v e_new = ∑ j ∈ s.erase i0, (-(g i0)⁻¹ * g j) • v j.val := by
            have h2 : g i0 • v e_new = - ∑ j ∈ s.erase i0, g j • v j.val :=
              eq_neg_of_add_eq_zero_left h1
            calc v e_new = (g i0)⁻¹ • (g i0 • v e_new) := by rw [inv_smul_smul₀ hnz]
              _ = (g i0)⁻¹ • (- ∑ j ∈ s.erase i0, g j • v j.val) := by rw [h2]
              _ = ∑ j ∈ s.erase i0, (-(g i0)⁻¹ * g j) • v j.val := by
                  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]; ring_nf; simp [neg_smul]
          have hmemS : v e_new ∈ S := by
            rw [hv_eq]
            refine S.sum_mem fun j hj => S.smul_mem _ ?_
            have hj_ne : j ≠ i0 := (Finset.mem_erase.mp hj).1
            have hjE : j.val ∈ E := by
              rcases Finset.mem_insert.mp j.2 with h | h
              · exact absurd (Subtype.ext h) hj_ne
              · exact h
            exact Submodule.subset_span ⟨⟨j.val, hjE⟩, rfl⟩
          exact he_notS hmemS
        by_cases hii0 : i = i0
        · subst hii0; simpa [hi] using hg0
        · let sE : Finset E := (s.erase i0).attach.image fun j =>
            ⟨j.val.val, by
              rcases Finset.mem_insert.mp j.val.2 with h | h
              · exact absurd (Subtype.ext h) (Finset.mem_erase.mp j.2).1
              · exact h⟩
          let gE : E → K := fun x => g ⟨x.val, Finset.mem_insert_of_mem x.2⟩
          have hsumE : ∑ x ∈ sE, gE x • v x.val = 0 := by
            have h1 : ∑ j ∈ s.erase i0, g j • v j.val = 0 := by
              by_cases hi0s : i0 ∈ s
              · have := Finset.add_sum_erase s (fun j => g j • v j.val) hi0s
                rw [if_pos hi0s] at hg0
                rw [hg0, zero_smul, zero_add] at this
                exact this.trans hsum
              · rw [Finset.erase_eq_of_notMem hi0s]; exact hsum
            rw [← h1]
            dsimp only [sE, gE]
            refine Finset.sum_bij (fun x _ => (⟨x.val, Finset.mem_insert_of_mem x.2⟩ : ↥(insert e_new E))) ?_ ?_ ?_ ?_
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨j, _, hj_eq⟩
              have hj_er : j.val ∈ s.erase i0 := j.2
              have hval : (⟨x.val, Finset.mem_insert_of_mem x.2⟩ : ↥(insert e_new E)) = j.val :=
                Subtype.ext (congrArg (fun z : ↥E => z.val) hj_eq.symm)
              rwa [hval]
            · intro x₁ _ x₂ _ h
              exact Subtype.ext (congrArg (fun z : ↥(insert e_new E) => z.val) h)
            · intro j hj
              have hj_ne : j ≠ i0 := (Finset.mem_erase.mp hj).1
              have hjE : j.val ∈ E := by
                rcases Finset.mem_insert.mp j.2 with h | h
                · exact absurd (Subtype.ext h) hj_ne
                · exact h
              refine ⟨⟨j.val, hjE⟩, ?_, Subtype.ext rfl⟩
              exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
            · intro x _; rfl
          have hiE : i.val ∈ E := by
            rcases Finset.mem_insert.mp i.2 with h | h
            · exact absurd (Subtype.ext h) hii0
            · exact h
          have hi_sE : (⟨i.val, hiE⟩ : E) ∈ sE := by
            dsimp only [sE]
            refine Finset.mem_image.mpr ⟨⟨i, Finset.mem_erase.mpr ⟨hii0, hi⟩⟩, Finset.mem_attach _ _, rfl⟩
          exact (linearIndependent_iff'.mp hliE) sE gE hsumE ⟨i.val, hiE⟩ hi_sE
      -- Choose window `a₀`: if already bridged (`m₀ + r - 1 - maxE ≤ s_step`), pick `a₀ := 1`; else `a₀ := maxE + δ`!
      by_cases hbr : m₀ + r - 1 - maxE ≤ s_step
      · obtain ⟨e_new, he1, he2, he_notS⟩ := hex_not_mem 1 le_rfl (by dsimp only [m₀]; omega) S hSdim
        have he_notE : e_new ∉ E := fun hmem =>
          he_notS (Submodule.subset_span ⟨⟨e_new, hmem⟩, rfl⟩)
        refine ⟨insert e_new E, Finset.card_insert_of_notMem he_notE |>.trans (by omega), ?_,
          hli_insert e_new he_notE he_notS, ?_, Or.inl ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxE
          · exact ⟨by omega, by dsimp only [m₀]; omega⟩
          · exact hboundsE x hxE
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyE
          · refine ⟨0, Finset.mem_insert_self _ _, by omega, ?_⟩
            rw [Nat.sub_zero]
            have hy_le : y ≤ ℓ := Nat.le_trans he2 (by simp)
            have hℓ_le : ℓ ≤ k' - r := Nat.le_sub_of_add_le (by
              calc ℓ + r ≤ ℓ + (w + 1) := Nat.add_le_add_left (Nat.sub_le_iff_le_add.mp hw_ge) ℓ
                _ = k' := by rw [← add_assoc]; exact hℓw)
            exact le_trans hy_le hℓ_le
          · obtain ⟨x, hx, hxy, hgap⟩ := hstepE y hyE
            refine ⟨x, ?_, hxy, hgap⟩
            rcases Finset.mem_insert.mp hx with rfl | hxE
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxE)
        · have hsup_ge : maxE ≤ (insert e_new E).sup id :=
            Finset.sup_mono (Finset.subset_insert e_new E)
          omega
      · -- Not yet bridged: `maxE + δ ≤ m₀ + r - 1 - ℓ`!
        have ha₀_hi : (maxE + δ) + ℓ - 1 ≤ m₀ + r - 2 := by omega
        obtain ⟨e_new, he1, he2, he_notS⟩ := hex_not_mem (maxE + δ) (by omega) ha₀_hi S hSdim
        have he_gt : maxE < e_new := by omega
        have he_notE : e_new ∉ E := fun hmem => by
          have : e_new ≤ maxE := Finset.le_sup (f := id) hmem; omega
        refine ⟨insert e_new E, Finset.card_insert_of_notMem he_notE |>.trans (by omega), ?_,
          hli_insert e_new he_notE he_notS, ?_, Or.inr ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxE
          · exact ⟨by omega, by omega⟩
          · exact hboundsE x hxE
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyE
          · refine ⟨maxE, ?_, he_gt, by omega⟩
            rcases Finset.mem_insert.mp hmaxE_mem with h0 | hmem
            · rw [h0]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)
          · obtain ⟨x, hx, hxy, hgap⟩ := hstepE y hyE
            refine ⟨x, ?_, hxy, hgap⟩
            rcases Finset.mem_insert.mp hx with rfl | hxE
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxE)
        · have hkδ : k * δ ≤ maxE := hprogE.resolve_left hbr
          have hsup_ge : e_new ≤ (insert e_new E).sup id :=
            Finset.le_sup (f := id) (Finset.mem_insert_self e_new E)
          calc (k + 1) * δ = k * δ + δ := by ring
            _ ≤ maxE + δ := by omega
            _ ≤ e_new := he1
            _ ≤ (insert e_new E).sup id := hsup_ge
  -- Extract `E` of size `d₀`, sort via `orderEmbOfFin`, and conclude all step bounds + `det ≠ 0`!
  obtain ⟨E, hcardE, hboundsE, hliE, hstepE, hprogE⟩ := hfinset d₀ le_rfl
  let emb : Fin d₀ ↪o ℕ := E.orderEmbOfFin hcardE
  let e : Fin d₀ → ℕ := fun t => emb t
  have he_mem : ∀ t : Fin d₀, e t ∈ E := fun t => E.orderEmbOfFin_mem hcardE t
  have he_inc : ∀ t₁ t₂ : Fin d₀, t₁ < t₂ → e t₁ < e t₂ := fun t₁ t₂ h => emb.strictMono h
  have hmaxE_eq : E.sup id = e ⟨r - 3, by omega⟩ := by
    apply le_antisymm
    · refine Finset.sup_le fun x hx => ?_
      have hx_range : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hx_range with ⟨t, rfl⟩
      by_cases ht : t = ⟨r - 3, by omega⟩
      · subst ht; rfl
      · exact le_of_lt (he_inc t ⟨r - 3, by omega⟩ (Fin.lt_def.mpr (by have := t.isLt; have : t.val ≠ r - 3 := fun h => ht (Fin.ext h); dsimp only [d₀] at *; omega)))
    · exact Finset.le_sup (f := id) (he_mem ⟨r - 3, by omega⟩)
  have hlast_step : (m₀ + r - 1) - e ⟨r - 3, by omega⟩ ≤ s_step := by
    rw [← hmaxE_eq]
    rcases hprogE with h1 | h2
    · exact h1
    · dsimp only [m₀, s_step, d₀, δ] at h2 ⊢; omega
  have hfirst_step : e ⟨0, by omega⟩ ≤ s_step := by
    obtain ⟨x, hx, hlt, hgap⟩ := hstepE (e ⟨0, by omega⟩) (he_mem ⟨0, by omega⟩)
    rcases Finset.mem_insert.mp hx with rfl | hxE
    · omega
    · have hx_range : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxE
      rcases hx_range with ⟨t, rfl⟩
      have hle : e ⟨0, by omega⟩ ≤ e t := emb.monotone (Fin.le_def.mpr (Nat.zero_le _))
      dsimp only [e] at hle hlt
      omega
  have hmid_step : ∀ t : Fin d₀, (ht : t.val + 1 < d₀) → e ⟨t.val + 1, ht⟩ - e t ≤ s_step := by
    intro t ht
    obtain ⟨x, hx, hlt, hgap⟩ := hstepE (e ⟨t.val + 1, ht⟩) (he_mem ⟨t.val + 1, ht⟩)
    rcases Finset.mem_insert.mp hx with rfl | hxE
    · have := (hboundsE (e t) (he_mem t)).1; omega
    · have hx_range : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxE
      rcases hx_range with ⟨t', rfl⟩
      have ht'_lt : t' < ⟨t.val + 1, ht⟩ := emb.lt_iff_lt.mp hlt
      have ht'_le : t' ≤ t := Fin.le_def.mpr (by have := Fin.lt_def.mp ht'_lt; dsimp only at this; omega)
      have hx_le : e t' ≤ e t := emb.monotone ht'_le
      dsimp only [e] at hx_le hgap ⊢
      omega
  have hli_e : LinearIndependent K (fun t : Fin d₀ => v (e t)) :=
    hliE.comp (fun t : Fin d₀ => (⟨e t, he_mem t⟩ : ↥E))
      (fun _ _ h => emb.injective (congrArg (fun z : ↥E => z.val) h))
  have hdet_ne : Matrix.det (fun u t : Fin d₀ => v (e t) u) ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    apply hc_ne
    have hlin : ∑ t : Fin d₀, c t • v (e t) = 0 := by
      ext u
      have hu := congrFun hc_mul u
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hu ⊢
      simpa [mul_comm] using hu
    exact funext (Fintype.linearIndependent_iff.mp hli_e c hlin)
  exact ⟨e, fun t => hboundsE (e t) (he_mem t), he_inc, hfirst_step, hmid_step, hlast_step, hdet_ne⟩

/-! ### `HasMaxBinWeight`, `polyRedMul`, `IsSumOfAffineProducts`, & Master Theorem `tr_mersenne_isDirectionalDegResistant` -/

/-- A polynomial `p : (GaloisField 2 n)[X]` has degree `< 2 ^ n` and zero coefficients at every
exponent `d` of binary weight `> d_max`. -/
def HasMaxBinWeight (n d_max : ℕ) (p : (GaloisField 2 n)[X]) : Prop :=
  p.natDegree < 2 ^ n ∧ ∀ d : ℕ, d_max < binWeight n d → p.coeff d = 0

lemma hasMaxBinWeight_mono {n d₁ d₂ : ℕ} {p : (GaloisField 2 n)[X]}
    (h : HasMaxBinWeight n d₁ p) (hle : d₁ ≤ d₂) : HasMaxBinWeight n d₂ p :=
  ⟨h.1, fun d hd => h.2 d (by omega)⟩

lemma hasMaxBinWeight_zero {n d_max : ℕ} : HasMaxBinWeight n d_max (0 : (GaloisField 2 n)[X]) :=
  ⟨by rw [natDegree_zero]; exact pow_pos (by norm_num) n, fun _ _ => coeff_zero _⟩

lemma hasMaxBinWeight_C {n : ℕ} (a : GaloisField 2 n) :
    HasMaxBinWeight n 0 (C a) := by
  refine ⟨by rw [natDegree_C]; exact pow_pos (by norm_num) n, fun d hd => ?_⟩
  have hd0 : d ≠ 0 := by intro h; subst h; rw [binWeight_zero] at hd; omega
  rw [coeff_C, if_neg hd0]

lemma hasMaxBinWeight_add {n d₁ d₂ : ℕ} {p₁ p₂ : (GaloisField 2 n)[X]}
    (h1 : HasMaxBinWeight n d₁ p₁) (h2 : HasMaxBinWeight n d₂ p₂) :
    HasMaxBinWeight n (max d₁ d₂) (p₁ + p₂) :=
  ⟨lt_of_le_of_lt (Polynomial.natDegree_add_le p₁ p₂) (max_lt h1.1 h2.1),
   fun d hd => by
     rw [coeff_add, h1.2 d (lt_of_le_of_lt (le_max_left _ _) hd),
         h2.2 d (lt_of_le_of_lt (le_max_right _ _) hd), add_zero]⟩

lemma hasMaxBinWeight_sum {α : Type*} {n d_max : ℕ} (S : Finset α)
    (f : α → (GaloisField 2 n)[X]) (hf : ∀ a ∈ S, HasMaxBinWeight n d_max (f a)) :
    HasMaxBinWeight n d_max (∑ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hasMaxBinWeight_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hasMaxBinWeight_add (hf a (Finset.mem_insert_self _ _))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [max_self] using h1

/-- Reduced product `polyRedMul n p q` preserving evaluation on `GaloisField 2 n`, keeping
`natDegree < 2 ^ n`, and adding `binWeight` caps! -/
noncomputable def polyRedMul (n : ℕ) (p q : (GaloisField 2 n)[X]) : (GaloisField 2 n)[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    ∑ j ∈ Finset.range (q.natDegree + 1),
      C (p.coeff i * q.coeff j) * X ^ (redExp n (i + j))

lemma binWeight_redExp_add_le {n : ℕ} (hn : 1 ≤ n) {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    binWeight n (redExp n (i + j)) ≤ binWeight n i + binWeight n j := by
  classical
  -- Express `i = ∑ b ∈ Si, 2 ^ b` and `j = ∑ b ∈ Sj, 2 ^ b`
  have hbin_repr : ∀ x : ℕ, x < 2 ^ n →
      x = ∑ b ∈ (Finset.range n).filter (fun r => x.testBit r), 2 ^ b := by
    intro x hx
    have htb : ∀ (T : Finset ℕ) (r : ℕ), (∑ a ∈ T, 2 ^ a).testBit r = decide (r ∈ T) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro r; simp
      | insert a T ha ih =>
        intro r
        rw [Finset.sum_insert ha]
        have hand : (2 ^ a) &&& (∑ b ∈ T, 2 ^ b) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.testBit_two_pow, ih k, Nat.zero_testBit]
          by_cases hka : a = k
          · subst hka; simp [ha]
          · simp [hka]
        rw [add_eq_xor_of_and_eq_zero _ _ hand, Nat.testBit_xor, Nat.testBit_two_pow, ih r]
        by_cases har : a = r
        · subst har; simp [ha]
        · simp [har, Ne.symm har]
    apply Nat.eq_of_testBit_eq; intro r
    rw [htb]
    by_cases hr : r < n
    · simp [Finset.mem_filter, Finset.mem_range, hr]
    · have hxr : x.testBit r = false := by
        rw [testBit_eq_decide_mod2]
        have hlt_pow : x < 2 ^ r := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.div_eq_of_lt hlt_pow]; simp
      simp [hxr, Finset.mem_filter, Finset.mem_range, show ¬ r < n by omega]
  let Si : Finset ℕ := (Finset.range n).filter (fun r => i.testBit r)
  let Sj : Finset ℕ := (Finset.range n).filter (fun r => j.testBit r)
  let Ssum : Finset (ℕ ⊕ ℕ) := Si.image Sum.inl ∪ Sj.image Sum.inr
  let fsum : ℕ ⊕ ℕ → ℕ := Sum.elim id id
  have hdisj : Disjoint (Si.image Sum.inl) (Sj.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
    cases h
  have hsum_eq : i + j = ∑ x ∈ Ssum, 2 ^ (fsum x) := by
    dsimp only [Ssum]
    rw [Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    simp only [fsum, Sum.elim_inl, Sum.elim_inr, id_eq, Si, Sj]
    rw [← hbin_repr i hi, ← hbin_repr j hj]
  have hcard_eq : Ssum.card = binWeight n i + binWeight n j := by
    dsimp only [Ssum]
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    rfl
  rw [hsum_eq, ← hcard_eq]
  refine binWeight_redExp_sum_pow_two_le hn Ssum fsum ?_
  intro x hx
  rcases Finset.mem_union.mp hx with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
    exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩
    exact Finset.mem_range.mp (Finset.mem_filter.mp hb).1

lemma polyRedMul_hasMaxBinWeight {n d₁ d₂ : ℕ} (hn : 1 ≤ n)
    {p q : (GaloisField 2 n)[X]}
    (hp : HasMaxBinWeight n d₁ p) (hq : HasMaxBinWeight n d₂ q) :
    HasMaxBinWeight n (d₁ + d₂) (polyRedMul n p q) := by
  refine ⟨?_, ?_⟩
  · have hle : (polyRedMul n p q).natDegree ≤ 2 ^ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      unfold polyRedMul
      simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hlt := redExp_lt hn (i + j)
      rw [if_neg (by omega), mul_zero]
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega
  · intro d hd
    unfold polyRedMul
    simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    by_cases hpi : p.coeff i = 0
    · rw [hpi, zero_mul, zero_mul]
    · by_cases hqj : q.coeff j = 0
      · rw [hqj, mul_zero, zero_mul]
      · have hwi : binWeight n i ≤ d₁ := by
          by_contra hgt; exact hpi (hp.2 i (by omega))
        have hwj : binWeight n j ≤ d₂ := by
          by_contra hgt; exact hqj (hq.2 j (by omega))
        have hi_lt : i < 2 ^ n := by
          have := Finset.mem_range.mp hi; have := hp.1; omega
        have hj_lt : j < 2 ^ n := by
          have := Finset.mem_range.mp hj; have := hq.1; omega
        have hwt := binWeight_redExp_add_le hn hi_lt hj_lt
        have hne : d ≠ redExp n (i + j) := by intro heq; rw [heq] at hd; omega
        rw [if_neg hne, mul_zero]

lemma polyRedMul_eval {n : ℕ} (hn : 1 ≤ n) (p q : (GaloisField 2 n)[X]) (x : GaloisField 2 n) :
    (polyRedMul n p q).eval x = p.eval x * q.eval x := by
  let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  unfold polyRedMul
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have hp_eq : p.eval x = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have hq_eq : q.eval x = ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * x ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [hp_eq, hq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_redExp hn hcard, pow_add]
  ring

lemma hasMaxBinWeight_one_pow_two {n : ℕ} (_hn : 1 ≤ n) (a : GaloisField 2 n) (e : ℕ) (he : e < n) :
    HasMaxBinWeight n 1 (C a * X ^ (2 ^ e)) := by
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
    exact Nat.pow_lt_pow_right (by norm_num) he
  · intro d hd
    rw [coeff_C_mul, coeff_X_pow]
    have hwt : binWeight n (2 ^ e) = 1 := by
      unfold binWeight
      have hfilt : (Finset.range n).filter (fun r => (2 ^ e).testBit r) = {e} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
          Nat.testBit_two_pow, decide_eq_true_eq]
        constructor
        · exact fun h => h.2.symm
        · rintro rfl; exact ⟨he, rfl⟩
      rw [hfilt, Finset.card_singleton]
    have hne : d ≠ 2 ^ e := by intro h; rw [h, hwt] at hd; omega
    rw [if_neg hne, mul_zero]

lemma traceLinPoly_hasMaxBinWeight {n : ℕ} (hn : 1 ≤ n) (a : GaloisField 2 n) :
    HasMaxBinWeight n 1 (traceLinPoly n a) := by
  unfold traceLinPoly
  refine hasMaxBinWeight_sum _ _ fun i hi =>
    hasMaxBinWeight_one_pow_two hn _ i (Finset.mem_range.mp hi)

lemma linPoly_frob_hasMaxBinWeight {n : ℕ} (hn : 1 ≤ n) (β : ℕ → GaloisField 2 n) (m e : ℕ) :
    ∃ G : (GaloisField 2 n)[X],
      HasMaxBinWeight n 1 G ∧
      ∀ x : GaloisField 2 n, G.eval x = ((linPoly β m).eval x) ^ (2 ^ e) := by
  let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  let G : (GaloisField 2 n)[X] :=
    ∑ j ∈ Finset.range (m + 1), C ((β j) ^ (2 ^ e)) * X ^ (2 ^ ((j + e) % n))
  refine ⟨G, hasMaxBinWeight_sum _ _ fun j _ =>
    hasMaxBinWeight_one_pow_two hn _ ((j + e) % n) (Nat.mod_lt _ (by omega)), fun x => ?_⟩
  dsimp only [G, linPoly]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [charTwo_sum_pow_two_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_add]
  congr 1
  have hdiv : (j + e) % n + n * ((j + e) / n) = j + e := by
    have := Nat.div_add_mod (j + e) n; omega
  conv_rhs => rw [← hdiv, pow_add, pow_mul]
  exact (pow_two_pow_mul_eq_self hcard _ _).symm

/-- A Boolean function `g : W → F2` is a `D_deg`-degree sum of affine products if it equals
a finite sum of terms, each a product of at most `D_deg` affine functionals `L w + c` on `W`. -/
def IsSumOfAffineProducts {W : Type*} [AddCommGroup W] [Module F2 W]
    (D_deg : ℕ) (g : W → F2) : Prop :=
  ∃ (N : ℕ) (k : Fin N → ℕ) (L : ∀ i : Fin N, Fin (k i) → (W →ₗ[F2] F2))
    (c : ∀ i : Fin N, Fin (k i) → F2),
    (∀ i : Fin N, k i ≤ D_deg) ∧
    ∀ w : W, g w = ∑ i : Fin N, ∏ j : Fin (k i), (L i j w + c i j)

/-- A Boolean function `f : K → F2` is `(k, D_deg)`-directional degree-resistant if for every
affine subspace `a + W` of dimension `≥ k` and every nonzero `h ∈ W`, the directional derivative
`D_h f|_{a + W}` is NOT a sum of products of `≤ D_deg` affine functionals on `W`. -/
def IsDirectionalDegResistant {K : Type*} [AddCommGroup K] [Module F2 K]
    (f : K → F2) (k D_deg : ℕ) : Prop :=
  ∀ (a : K) (W : Submodule F2 K) (h : K),
    k ≤ Module.finrank F2 W → h ∈ W → h ≠ 0 →
    ¬ IsSumOfAffineProducts D_deg (fun w : W => f (a + w.val + h) + f (a + w.val))

lemma IsSumOfAffineProducts.of_const {W : Type*} [AddCommGroup W] [Module F2 W]
    (D_deg : ℕ) (c : F2) : IsSumOfAffineProducts D_deg (fun _ : W => c) := by
  rcases f2_eq_zero_or_one c with rfl | rfl
  · exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ => by simp⟩
  · exact ⟨1, fun _ => 0, fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun _ => Nat.zero_le _, fun _ => by simp⟩

lemma IsDirectionalDegResistant.to_disperser {K : Type*} [AddCommGroup K] [Module F2 K]
    {f : K → F2} {k D_deg : ℕ} (hf : IsDirectionalDegResistant f k D_deg) :
    IsDirectionalDisperser f k := by
  intro a W h hdim hh hne ⟨c, hc⟩
  apply hf a W h hdim hh hne
  have hfn : (fun w : W => f (a + w.val + h) + f (a + w.val)) = (fun _ : W => c) := funext hc
  rw [hfn]
  exact IsSumOfAffineProducts.of_const D_deg c

lemma exists_poly_of_prod_trace_aff {n s : ℕ} (hn : 1 ≤ n)
    (a : Fin s → GaloisField 2 n) (c : Fin s → F2) :
    ∃ G : (GaloisField 2 n)[X],
      HasMaxBinWeight n s G ∧
      ∀ x : GaloisField 2 n,
        G.eval x = algebraMap F2 (GaloisField 2 n)
          (∏ j : Fin s, (Algebra.trace F2 (GaloisField 2 n) (a j * x) + c j)) := by
  induction s with
  | zero =>
    refine ⟨C 1, hasMaxBinWeight_C 1, fun x => by simp⟩
  | succ s ih =>
    obtain ⟨Gprev, hGprev_w, hGprev_e⟩ := ih (fun j => a j.castSucc) (fun j => c j.castSucc)
    let Glast : (GaloisField 2 n)[X] := traceLinPoly n (a (Fin.last s)) + C (algebraMap F2 (GaloisField 2 n) (c (Fin.last s)))
    have hGlast_w : HasMaxBinWeight n 1 Glast := by
      have h1 := hasMaxBinWeight_add (traceLinPoly_hasMaxBinWeight hn (a (Fin.last s)))
        (hasMaxBinWeight_C (algebraMap F2 (GaloisField 2 n) (c (Fin.last s))))
      simpa using h1
    refine ⟨polyRedMul n Gprev Glast, polyRedMul_hasMaxBinWeight hn hGprev_w hGlast_w, fun x => ?_⟩
    rw [polyRedMul_eval hn, hGprev_e x]
    dsimp only [Glast]
    rw [eval_add, eval_C, traceLinPoly_eval (by omega) (a (Fin.last s)) x, Fin.prod_univ_castSucc,
        map_mul (algebraMap F2 (GaloisField 2 n)), map_add (algebraMap F2 (GaloisField 2 n))]

lemma exists_poly_of_trace_subprod_Q {n : ℕ} (hn : 1 ≤ n)
    (β : ℕ → GaloisField 2 n) (m : ℕ) (c₀ : GaloisField 2 n) (S : Finset ℕ) :
    ∃ G : (GaloisField 2 n)[X],
      HasMaxBinWeight n S.card G ∧
      ∀ x : GaloisField 2 n,
        G.eval x = algebraMap F2 (GaloisField 2 n)
          (Algebra.trace F2 (GaloisField 2 n)
            (c₀ * ∏ b ∈ S, ((linPoly β m).eval x) ^ (2 ^ b))) := by
  classical
  let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hn0 : n ≠ 0 := by omega
  -- For each `i < n`, build `G_i` with `HasMaxBinWeight n S.card G_i` evaluating to `(c₀ * ∏_{b ∈ S} Q^{2^b})^{2^i}`!
  have hterm : ∀ i : ℕ, ∃ Gi : (GaloisField 2 n)[X],
      HasMaxBinWeight n S.card Gi ∧
      ∀ x : GaloisField 2 n,
        Gi.eval x = (c₀ * ∏ b ∈ S, ((linPoly β m).eval x) ^ (2 ^ b)) ^ (2 ^ i) := by
    intro i
    -- Induct on `S`!
    have hind : ∀ T : Finset ℕ, ∃ GT : (GaloisField 2 n)[X],
        HasMaxBinWeight n T.card GT ∧
        ∀ x : GaloisField 2 n,
          GT.eval x = (c₀ ^ (2 ^ i)) * ∏ b ∈ T, ((linPoly β m).eval x) ^ (2 ^ (b + i)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        refine ⟨C (c₀ ^ (2 ^ i)), hasMaxBinWeight_C _, fun x => by simp⟩
      | insert b T hb ihT =>
        obtain ⟨GT, hGT_w, hGT_e⟩ := ihT
        obtain ⟨Gb, hGb_w, hGb_e⟩ := linPoly_frob_hasMaxBinWeight hn β m (b + i)
        refine ⟨polyRedMul n GT Gb, ?_, fun x => ?_⟩
        · rw [Finset.card_insert_of_notMem hb]
          exact polyRedMul_hasMaxBinWeight hn hGT_w hGb_w
        · rw [polyRedMul_eval hn, hGT_e x, hGb_e x, Finset.prod_insert hb]; ring
    obtain ⟨GS, hGS_w, hGS_e⟩ := hind S
    refine ⟨GS, hGS_w, fun x => ?_⟩
    rw [hGS_e x, mul_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← pow_mul, ← pow_add]
  choose Gf hGf_w hGf_e using hterm
  refine ⟨∑ i ∈ Finset.range n, Gf i, hasMaxBinWeight_sum _ _ fun i _ => hGf_w i, fun x => ?_⟩
  have htr := FiniteField.algebraMap_trace_eq_sum_pow F2 (GaloisField 2 n)
    (c₀ * ∏ b ∈ S, ((linPoly β m).eval x) ^ (2 ^ b))
  rw [GaloisField.finrank 2 hn0, Nat.card_eq_fintype_card, ZMod.card] at htr
  rw [htr, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => hGf_e i x

set_option maxHeartbeats 800000 in
/-- **MASTER GENERAL-DEGREE ORE RESISTANCE THEOREM (`tr_mersenne_isDirectionalDegResistant`):**
Let `n, k', r, ℓ, w, T` satisfy:
- `4 ≤ r`, `r - 1 ≤ w`, `r - 2 ≤ ℓ`, `ℓ + w + 1 = k'`, `2 * r - 5 ≤ k'`, `k' < n`, `ℓ ≤ (n - k') + r - 2`,
- `1 ≤ T` and `∀ 1 ≤ m ≤ T, Nat.Coprime m n` (`T < spf(n)`),
- **Ore inequality:** `n / (T + 1) + T * max (r - 3) w + (r - 3) < k'`,
- **Sliding-window bridge:** `n + 2 * r - 1 ≤ 2 * k' + (r - 2) * (w + 2 - r)`.

Then the single degree-`(r + 1)` trace monomial
  `f(x) := Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))`
is **`(k' + 1, r - 1)`-directional degree-resistant** (for EVERY affine subspace `a + W` of
dimension `≥ k' + 1` and every `0 ≠ h ∈ W`, `D_h f|_{a + W}` cannot be represented as any
sum of products of `≤ r - 1` affine functionals on `W`)! -/
theorem tr_mersenne_isDirectionalDegResistant {n k' r ℓ w T : ℕ}
    (hr : 4 ≤ r) (hw_ge : r - 1 ≤ w) (hℓ_lo : r - 2 ≤ ℓ) (hℓw : ℓ + w + 1 = k')
    (hk_ge : 2 * r - 5 ≤ k') (hkn : k' < n) (hℓ_hi : ℓ ≤ (n - k') + r - 2)
    (hT1 : 1 ≤ T) (hcop : ∀ m : ℕ, 1 ≤ m → m ≤ T → Nat.Coprime m n)
    (hOre_ineq : n / (T + 1) + T * max (r - 3) w + (r - 3) < k')
    (hbridge : n + 2 * r - 1 ≤ 2 * k' + (r - 2) * (w + 2 - r)) :
    IsDirectionalDegResistant
      (fun x : GaloisField 2 n => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1)))
      (k' + 1) (r - 1) := by
  classical
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn1 : 1 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hk0 : 0 < k' := by omega
  have hrn : r < n := by omega
  have hcard : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  intro a W h hdimW hhW hh_ne ⟨N, deg_t, L_t, c_t, hdeg_t, hrepr⟩
  -- Step 1: Rescale `W' := h⁻¹ • W`, map via `L₁(z) = z^2 + z` to `Ufull` (`dim ≥ k'`), pass to `k'`-dim `U ≤ Ufull`!
  let invH : K →ₗ[F2] K := LinearMap.mulLeft F2 h⁻¹
  let W' : Submodule F2 K := W.map invH
  have hinvH_inj : Function.Injective invH := fun x y hxy =>
    mul_left_cancel₀ (inv_ne_zero hh_ne) hxy
  have hdimW' : Module.finrank F2 W' = Module.finrank F2 W := by
    have hker : LinearMap.ker (invH.comp W.subtype) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (hinvH_inj.comp W.injective_subtype)
    have hrange : LinearMap.range (invH.comp W.subtype) = W' := by
      ext y; simp only [W', LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists, exists_prop]; exact Iff.rfl
    have h1 := LinearMap.finrank_range_add_finrank_ker (invH.comp W.subtype)
    rw [hrange, hker, finrank_bot, add_zero] at h1; exact h1
  let L1 : K →ₗ[F2] K :=
    { toFun := fun z => z ^ 2 + z
      map_add' := fun x y => by
        have hsq := charTwo_add_pow_two_pow x y 1
        simp only [pow_one] at hsq; rw [hsq]; ring
      map_smul' := fun s x => by rcases f2_eq_zero_or_one s with rfl | rfl <;> simp }
  have hkerL1 : LinearMap.ker L1 = Submodule.span F2 ({(1 : K)} : Set K) := by
    ext z; simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change z ^ 2 + z = 0 ↔ ∃ s : F2, s • (1 : K) = z
    have hfac : z ^ 2 + z = z * (z + 1) := by ring
    rw [hfac, mul_eq_zero]
    have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
    constructor
    · rintro (rfl | hz1)
      · exact ⟨0, by simp⟩
      · refine ⟨1, ?_⟩
        simp only [one_smul]
        calc (1 : K) = (z + 1) + z - 2 * z := by ring
          _ = 0 + z - 0 := by rw [hz1, h2K, zero_mul]
          _ = z := by ring
    · rintro ⟨s, rfl⟩
      rcases f2_eq_zero_or_one s with rfl | rfl
      · left; simp
      · right; simp only [one_smul]
        calc (1 : K) + 1 = 2 * 1 := by ring
          _ = 0 := by rw [h2K, zero_mul]
  let Ufull : Submodule F2 K := W'.map L1
  have hdimUfull : k' ≤ Module.finrank F2 Ufull := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (L1.comp W'.subtype)
    have hrange : LinearMap.range (L1.comp W'.subtype) = Ufull := by
      ext y; simp only [Ufull, LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists, exists_prop]
    have hker_le : Module.finrank F2 (LinearMap.ker (L1.comp W'.subtype)) ≤ 1 := by
      have hmap_le : (LinearMap.ker (L1.comp W'.subtype)).map W'.subtype ≤ LinearMap.ker L1 := by
        rintro _ ⟨w, hw, rfl⟩; exact hw
      calc Module.finrank F2 (LinearMap.ker (L1.comp W'.subtype))
          = Module.finrank F2 ((LinearMap.ker (L1.comp W'.subtype)).map W'.subtype) :=
            (Submodule.finrank_map_subtype_eq W' _).symm
        _ ≤ Module.finrank F2 (LinearMap.ker L1) := Submodule.finrank_mono hmap_le
        _ = 1 := by rw [hkerL1]; exact finrank_span_singleton one_ne_zero
    rw [hrange, hdimW'] at h1; omega
  have hexU : ∃ U : Submodule F2 K, U ≤ Ufull ∧ Module.finrank F2 U = k' := by
    let b := Module.finBasis F2 Ufull
    let f : Fin k' → K := fun i => (b ⟨i.val, by omega⟩).val
    refine ⟨Submodule.span F2 (Set.range f), ?_, ?_⟩
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (b ⟨i.val, by omega⟩).2
    · have hli : LinearIndependent F2 f := by
        have hsub : LinearIndependent F2 (fun i : Fin k' => b ⟨i.val, by omega⟩) :=
          b.linearIndependent.comp
            (fun i : Fin k' => (⟨i.val, by omega⟩ : Fin (Module.finrank F2 Ufull)))
            (fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij))
        exact hsub.map' Ufull.subtype (LinearMap.ker_eq_bot.mpr Ufull.injective_subtype)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨U, hU_le, hU_dim⟩ := hexU
  -- Step 2: Surjective `Q = linPoly β m₀` onto `U` and linear section `σ : U →ₗ[F2] W`!
  let m₀ := n - k'
  obtain ⟨β, hβ_m, hβ_0, hQ_mem, _, _⟩ :=
    exists_surjective_linPoly_with_gap hn0 hk0 hkn U hU_dim
  let Q : K[X] := linPoly β m₀
  let Φmap : W →ₗ[F2] K := L1.comp (invH.comp W.subtype)
  have hU_le_range : U ≤ LinearMap.range Φmap := by
    intro u hu
    rcases hU_le hu with ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  have hsec : ∃ σ : U →ₗ[F2] W, ∀ u : U, Φmap (σ u) = u.val := by
    let Φ_res : (Submodule.comap Φmap U) →ₗ[F2] U :=
      { toFun := fun w => ⟨Φmap w.val, w.2⟩
        map_add' := fun x y => by ext; simp
        map_smul' := fun c x => by ext; simp }
    have hsurj_res : Function.Surjective Φ_res := by
      intro u
      obtain ⟨w, hw⟩ := hU_le_range u.2
      exact ⟨⟨w, by show Φmap w ∈ U; rw [hw]; exact u.2⟩, by ext; exact hw⟩
    obtain ⟨σ₀, hσ₀⟩ := LinearMap.exists_rightInverse_of_surjective Φ_res
      (LinearMap.range_eq_top.mpr hsurj_res)
    refine ⟨(Submodule.comap Φmap U).subtype.comp σ₀, fun u => congrArg Subtype.val (LinearMap.congr_fun hσ₀ u)⟩
  obtain ⟨σ, hσ⟩ := hsec
  let fQ_U : K →ₗ[F2] U :=
    { toFun := fun x => ⟨Q.eval x, hQ_mem x⟩
      map_add' := fun x y => by ext; exact linPoly_eval_add β m₀ x y
      map_smul' := fun s x => by ext; exact linPoly_eval_smul β m₀ s x }
  -- Represent each linear functional `L_t i j ∘ σ ∘ fQ_U` as `x ↦ Tr(a_{i,j} * x)`!
  have ha_ex : ∀ (i : Fin N) (j : Fin (deg_t i)),
      ∃ a_ij : K, ∀ x : K, (L_t i j) (σ (fQ_U x)) = Algebra.trace F2 K (a_ij * x) :=
    fun i j => exists_trace_repr_linear hn0 ((L_t i j).comp (σ.comp fQ_U))
  choose a_t ha_t using ha_ex
  -- Step 3: Pointwise identity via `lucas_mersenne_deriv (r + 1)`!
  let z₀ : K := h⁻¹ * a
  let u₀ : K := L1 z₀
  let c : K := h ^ (2 ^ (r + 1) - 1)
  have hc_ne : c ≠ 0 := pow_ne_zero _ hh_ne
  have hpointwise : ∀ x : K,
      Algebra.trace F2 K (c * ∑ u ∈ Finset.range (r + 1), (u₀ + Q.eval x) ^ (2 ^ u - 1)) =
      ∑ i : Fin N, ∏ j : Fin (deg_t i), (Algebra.trace F2 K (a_t i j * x) + c_t i j) := by
    intro x
    let w : W := σ (fQ_U x)
    have hw_eq : L1 (h⁻¹ * w.val) = Q.eval x := hσ (fQ_U x)
    have h1 := hrepr w
    have hRHS_eq :
        (∑ i : Fin N, ∏ j : Fin (deg_t i), (L_t i j w + c_t i j)) =
        ∑ i : Fin N, ∏ j : Fin (deg_t i), (Algebra.trace F2 K (a_t i j * x) + c_t i j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      rw [ha_t i j x]
    rw [← hRHS_eq, ← h1]
    let z : K := z₀ + h⁻¹ * w.val
    have haw : a + w.val = h * z := by
      dsimp only [z, z₀]; rw [mul_add, mul_inv_cancel_left₀ hh_ne, mul_inv_cancel_left₀ hh_ne]
    have hawh : a + w.val + h = h * (z + 1) := by rw [haw]; ring
    have hL1z : z ^ 2 + z = u₀ + Q.eval x := by
      change L1 z = u₀ + Q.eval x
      dsimp only [z]; rw [map_add, hw_eq]
    dsimp only
    rw [hawh, haw, mul_pow, mul_pow, ← map_add, ← mul_add, lucas_mersenne_deriv (r + 1) (by omega) z, hL1z]
  -- Step 4: Represent EVERY term except `Tr(c * Q^{2^r - 1})` as `Gtot` with `HasMaxBinWeight n (r - 1) Gtot`!
  -- First, RHS polynomial `G_rhs`:
  have hGrhs_ex : ∃ G_rhs : K[X], HasMaxBinWeight n (r - 1) G_rhs ∧
      ∀ x : K, G_rhs.eval x = algebraMap F2 K
        (∑ i : Fin N, ∏ j : Fin (deg_t i), (Algebra.trace F2 K (a_t i j * x) + c_t i j)) := by
    have hterm : ∀ i : Fin N, ∃ Gi : K[X], HasMaxBinWeight n (r - 1) Gi ∧
        ∀ x : K, Gi.eval x = algebraMap F2 K
          (∏ j : Fin (deg_t i), (Algebra.trace F2 K (a_t i j * x) + c_t i j)) := by
      intro i
      obtain ⟨Gi, hGi_w, hGi_e⟩ := exists_poly_of_prod_trace_aff hn1 (a_t i) (c_t i)
      exact ⟨Gi, hasMaxBinWeight_mono hGi_w (hdeg_t i), hGi_e⟩
    choose Gf hGf_w hGf_e using hterm
    refine ⟨∑ i : Fin N, Gf i, hasMaxBinWeight_sum _ _ fun i _ => hGf_w i, fun x => ?_⟩
    rw [eval_finsetSum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hGf_e i x
  obtain ⟨G_rhs, hGrhs_w, hGrhs_e⟩ := hGrhs_ex
  -- Next, expand `(u₀ + y) ^ (2 ^ u - 1) = ∑ S ∈ (Finset.range u).powerset, (∏ b ∈ range u \ S, u₀^{2^b}) * (∏ b ∈ S, y^{2^b})`!
  have hgeom_nat : ∀ m : ℕ, ∑ b ∈ Finset.range m, 2 ^ b = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, ihk, pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
  have hpow_expand : ∀ (u : ℕ) (y : K),
      (u₀ + y) ^ (2 ^ u - 1) =
        ∑ S ∈ (Finset.range u).powerset,
          (∏ b ∈ (Finset.range u) \ S, u₀ ^ (2 ^ b)) * (∏ b ∈ S, y ^ (2 ^ b)) := by
    intro u y
    have hprod_eq : (u₀ + y) ^ (2 ^ u - 1) = ∏ b ∈ Finset.range u, (y ^ (2 ^ b) + u₀ ^ (2 ^ b)) := by
      rw [← hgeom_nat u, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [charTwo_add_pow_two_pow, add_comm]
    rw [hprod_eq, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => by ring
  -- Build polynomial `G_low` for all `u < r` AND all `S ⊂ range r` (`S ≠ range r`)!
  have hGlow_u : ∀ u : ℕ, u < r →
      ∃ Gu : K[X], HasMaxBinWeight n (r - 1) Gu ∧
        ∀ x : K, Gu.eval x = algebraMap F2 K (Algebra.trace F2 K (c * (u₀ + Q.eval x) ^ (2 ^ u - 1))) := by
    intro u hu
    have hS_ex : ∀ S ∈ (Finset.range u).powerset,
        ∃ GS : K[X], HasMaxBinWeight n (r - 1) GS ∧
          ∀ x : K, GS.eval x = algebraMap F2 K (Algebra.trace F2 K
            ((c * ∏ b ∈ Finset.range u \ S, u₀ ^ (2 ^ b)) * ∏ b ∈ S, (Q.eval x) ^ (2 ^ b))) := by
      intro S hS
      have hScard : S.card ≤ r - 1 := by
        have hsub : S ⊆ Finset.range u := Finset.mem_powerset.mp hS
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hle; omega
      obtain ⟨GS, hGS_w, hGS_e⟩ := exists_poly_of_trace_subprod_Q hn1 β m₀
        (c * ∏ b ∈ Finset.range u \ S, u₀ ^ (2 ^ b)) S
      exact ⟨GS, hasMaxBinWeight_mono hGS_w hScard, hGS_e⟩
    have hS_all : ∀ S : Finset ℕ,
        ∃ GS : K[X], (S ∈ (Finset.range u).powerset →
          HasMaxBinWeight n (r - 1) GS ∧
          ∀ x : K, GS.eval x = algebraMap F2 K (Algebra.trace F2 K
            ((c * ∏ b ∈ Finset.range u \ S, u₀ ^ (2 ^ b)) * ∏ b ∈ S, (Q.eval x) ^ (2 ^ b)))) := fun S => by
      by_cases hS : S ∈ (Finset.range u).powerset
      · obtain ⟨GS, h1, h2⟩ := hS_ex S hS; exact ⟨GS, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hS⟩
    choose GS hGS using hS_all
    refine ⟨∑ S ∈ (Finset.range u).powerset, GS S,
      hasMaxBinWeight_sum _ _ fun S hS => (hGS S hS).1, fun x => ?_⟩
    rw [eval_finsetSum, hpow_expand u (Q.eval x), Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(hGS S hS).2 x, mul_assoc]
  have hGlow_r :
      ∃ Gr_low : K[X], HasMaxBinWeight n (r - 1) Gr_low ∧
        ∀ x : K, Gr_low.eval x = algebraMap F2 K (Algebra.trace F2 K
          (c * ∑ S ∈ (Finset.range r).powerset.erase (Finset.range r),
            (∏ b ∈ Finset.range r \ S, u₀ ^ (2 ^ b)) * (∏ b ∈ S, (Q.eval x) ^ (2 ^ b)))) := by
    have hS_all : ∀ S : Finset ℕ,
        ∃ GS : K[X], (S ∈ (Finset.range r).powerset.erase (Finset.range r) →
          HasMaxBinWeight n (r - 1) GS ∧
          ∀ x : K, GS.eval x = algebraMap F2 K (Algebra.trace F2 K
            ((c * ∏ b ∈ Finset.range r \ S, u₀ ^ (2 ^ b)) * ∏ b ∈ S, (Q.eval x) ^ (2 ^ b)))) := fun S => by
      by_cases hS : S ∈ (Finset.range r).powerset.erase (Finset.range r)
      · have hne : S ≠ Finset.range r := (Finset.mem_erase.mp hS).1
        have hsub : S ⊆ Finset.range r := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
        have hssub : S ⊂ Finset.range r := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have hlt : S.card < r := by
          have := Finset.card_lt_card hssub; rwa [Finset.card_range] at this
        obtain ⟨GS, hGS_w, hGS_e⟩ := exists_poly_of_trace_subprod_Q hn1 β m₀
          (c * ∏ b ∈ Finset.range r \ S, u₀ ^ (2 ^ b)) S
        exact ⟨GS, fun _ => ⟨hasMaxBinWeight_mono hGS_w (by omega), hGS_e⟩⟩
      · exact ⟨0, fun h => absurd h hS⟩
    choose GS hGS using hS_all
    refine ⟨∑ S ∈ (Finset.range r).powerset.erase (Finset.range r), GS S,
      hasMaxBinWeight_sum _ _ fun S hS => (hGS S hS).1, fun x => ?_⟩
    rw [eval_finsetSum, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(hGS S hS).2 x, mul_assoc]
  have hGlow_u_all : ∀ u : ℕ, ∃ Gu : K[X], (u < r → HasMaxBinWeight n (r - 1) Gu ∧
      ∀ x : K, Gu.eval x = algebraMap F2 K (Algebra.trace F2 K (c * (u₀ + Q.eval x) ^ (2 ^ u - 1)))) := fun u => by
    by_cases hu : u < r
    · obtain ⟨Gu, h1, h2⟩ := hGlow_u u hu; exact ⟨Gu, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose Gu_f hGu_f using hGlow_u_all
  obtain ⟨Gr_low, hGr_low_w, hGr_low_e⟩ := hGlow_r
  let Gtot : K[X] := (∑ u ∈ Finset.range r, Gu_f u) + Gr_low + G_rhs
  have hGtot_w : HasMaxBinWeight n (r - 1) Gtot := by
    have h1 := hasMaxBinWeight_sum (Finset.range r) Gu_f fun u hu => (hGu_f u (Finset.mem_range.mp hu)).1
    have h2 := hasMaxBinWeight_add h1 hGr_low_w
    have h3 := hasMaxBinWeight_add h2 hGrhs_w
    simpa [max_self] using h3
  -- Step 5: Build explicit `F_red` for `algebraMap (Tr(c * Q^{2^r - 1}))`!
  let F_red : K[X] :=
    ∑ i ∈ Finset.range n,
      ∑ j : Fin r → Fin (m₀ + 1),
        C (c ^ (2 ^ i) * ∏ u : Fin r, (β (j u).val) ^ (2 ^ (u.val + i))) *
          X ^ (redExp n (∑ u : Fin r, 2 ^ (((j u).val + u.val + i) % n)))
  have hFred_deg : F_red.natDegree < 2 ^ n := by
    have hle : F_red.natDegree ≤ 2 ^ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      dsimp only [F_red]
      simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hlt := redExp_lt hn1 (∑ u : Fin r, 2 ^ (((j u).val + u.val + i) % n))
      rw [if_neg (by omega), mul_zero]
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega
  have hFred_eval : ∀ x : K,
      F_red.eval x = algebraMap F2 K (Algebra.trace F2 K (c * (Q.eval x) ^ (2 ^ r - 1))) := by
    intro x
    have htr := FiniteField.algebraMap_trace_eq_sum_pow F2 K (c * (Q.eval x) ^ (2 ^ r - 1))
    rw [GaloisField.finrank 2 hn0, Nat.card_eq_fintype_card, ZMod.card] at htr
    rw [htr]
    dsimp only [F_red]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgeom : ∑ u : Fin r, 2 ^ u.val = 2 ^ r - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun u => 2 ^ u) r]
      exact hgeom_nat r
    have hprod_Q : (c * (Q.eval x) ^ (2 ^ r - 1)) ^ (2 ^ i) =
        c ^ (2 ^ i) * ∏ u : Fin r, ((Q.eval x) ^ (2 ^ (u.val + i))) := by
      rw [mul_pow, ← hgeom, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
      congr 1; refine Finset.prod_congr rfl fun u _ => by rw [← pow_mul, ← pow_add]
    have hQ_frob : ∀ u : Fin r, (Q.eval x) ^ (2 ^ (u.val + i)) =
        ∑ j : Fin (m₀ + 1), (β j.val) ^ (2 ^ (u.val + i)) * x ^ (2 ^ (j.val + u.val + i)) := fun u => by
      dsimp only [Q, linPoly]
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [charTwo_sum_pow_two_pow, ← Fin.sum_univ_eq_sum_range _ (m₀ + 1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_add, add_assoc]
    have hxmod : ∀ t : ℕ, x ^ (2 ^ (t % n)) = x ^ (2 ^ t) := fun t => by
      have hdiv : t % n + n * (t / n) = t := by have := Nat.div_add_mod t n; omega
      conv_rhs => rw [← hdiv, pow_add, pow_mul]
      exact (pow_two_pow_mul_eq_self hcard _ _).symm
    rw [hprod_Q]
    simp_rw [hQ_frob]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_redExp hn1 hcard, ← Finset.prod_pow_eq_pow_sum, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun u _ => by rw [hxmod]
  -- Show `F_red.eval x = Gtot.eval x` for all `x : K`, hence `F_red = Gtot`!
  have heval_eq : ∀ x : K, F_red.eval x = Gtot.eval x := by
    intro x
    rw [hFred_eval x]
    dsimp only [Gtot]
    rw [eval_add, eval_add, eval_finsetSum, hGr_low_e x, hGrhs_e x]
    have hsum_u : (∑ u ∈ Finset.range r, (Gu_f u).eval x) =
        algebraMap F2 K (Algebra.trace F2 K (c * ∑ u ∈ Finset.range r, (u₀ + Q.eval x) ^ (2 ^ u - 1))) := by
      rw [Finset.mul_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun u hu => (hGu_f u (Finset.mem_range.mp hu)).2 x
    rw [hsum_u]
    have hptK := congrArg (algebraMap F2 K) (hpointwise x)
    rw [Finset.sum_range_succ, mul_add, map_add, map_add] at hptK
    have hr_split : (u₀ + Q.eval x) ^ (2 ^ r - 1) =
        (Q.eval x) ^ (2 ^ r - 1) +
        ∑ S ∈ (Finset.range r).powerset.erase (Finset.range r),
          (∏ b ∈ Finset.range r \ S, u₀ ^ (2 ^ b)) * (∏ b ∈ S, (Q.eval x) ^ (2 ^ b)) := by
      rw [hpow_expand r (Q.eval x),
          ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Subset.rfl)]
      congr 1
      rw [Finset.sdiff_self, Finset.prod_empty, one_mul, Finset.prod_pow_eq_pow_sum, hgeom_nat r]
    rw [hr_split, mul_add, map_add, map_add] at hptK
    have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
    set T1 := algebraMap F2 K (Algebra.trace F2 K (c * ∑ u ∈ Finset.range r, (u₀ + Q.eval x) ^ (2 ^ u - 1)))
    set T2 := algebraMap F2 K (Algebra.trace F2 K (c * (Q.eval x) ^ (2 ^ r - 1)))
    set T3 := algebraMap F2 K (Algebra.trace F2 K (c * ∑ S ∈ (Finset.range r).powerset.erase (Finset.range r),
      (∏ b ∈ Finset.range r \ S, u₀ ^ (2 ^ b)) * (∏ b ∈ S, (Q.eval x) ^ (2 ^ b))))
    set T4 := algebraMap F2 K (∑ i : Fin N, ∏ j : Fin (deg_t i), (Algebra.trace F2 K (a_t i j * x) + c_t i j))
    calc T2 = T2 + 2 * (T1 + T3) := by rw [h2K, zero_mul, add_zero]
      _ = (T1 + (T2 + T3)) + (T1 + T3) := by ring
      _ = T4 + (T1 + T3) := by rw [hptK]
      _ = T1 + T3 + T4 := by ring
  have hpoly_eq : F_red = Gtot :=
    poly_eq_of_eval_eq_of_natDegree_lt (hcard ▸ hFred_deg) (hcard ▸ hGtot_w.1) heval_eq
  -- Step 6: Apply `short_window_full_rank` + `greedy_sliding_window_basis`!
  let βpad : ℕ → K := fun j => if j ≤ m₀ then β j else 0
  let d₀ := r - 2
  let v : ℕ → (Fin d₀ → K) := fun e u =>
    (if u.val + 1 ≤ e then βpad (e - (u.val + 1)) else 0) ^ (2 ^ (u.val + 1))
  have hfull : ∀ a₀ : ℕ, 1 ≤ a₀ → a₀ + ℓ - 1 ≤ m₀ + r - 2 →
      ∀ lam : Fin d₀ → K, (∀ e, a₀ ≤ e → e ≤ a₀ + ℓ - 1 → (∑ u, lam u * v e u) = 0) → lam = 0 :=
    fun a₀ ha1 ha2 => short_window_full_rank (by omega) hk0 hkn hr hℓ_lo hℓw hk_ge hℓ_hi hT1 hcop
      hOre_ineq U hU_dim β hβ_m hβ_0 hQ_mem a₀ ha1 ha2
  obtain ⟨e_mid, he_bounds, he_inc, he_first, he_steps, he_last, hdet_ne⟩ :=
    greedy_sliding_window_basis hkn hr hw_ge hℓ_lo hℓw hℓ_hi hbridge v hfull
  -- Build full `r`-tuple `E : Fin r → ℕ`: `0 < e_mid 0 < ... < e_mid (d₀ - 1) < m₀ + r - 1`!
  let E : Fin r → ℕ := fun t =>
    if h0 : t.val = 0 then 0
    else if hlast : t.val = r - 1 then m₀ + r - 1
    else e_mid ⟨t.val - 1, by omega⟩
  have hE_inc : ∀ t₁ t₂ : Fin r, t₁ < t₂ → E t₁ < E t₂ := by
    intro t₁ t₂ hlt
    have hlt_v : t₁.val < t₂.val := hlt
    dsimp only [E]
    split_ifs with h10 h1l h20 h2l h20' h2l' h20'' h2l''
    · omega
    · omega
    · have := (he_bounds ⟨t₂.val - 1, by omega⟩).1; omega
    · omega
    · omega
    · omega
    · omega
    · have := (he_bounds ⟨t₁.val - 1, by omega⟩).2; omega
    · exact he_inc ⟨t₁.val - 1, by omega⟩ ⟨t₂.val - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
  have hE_inj : Function.Injective E := fun t₁ t₂ heq => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd heq (ne_of_lt (hE_inc t₁ t₂ hlt))
    · exact absurd heq.symm (ne_of_lt (hE_inc t₂ t₁ hgt))
  have hE_lt : ∀ t : Fin r, E t < n := fun t => by
    dsimp only [E]; split_ifs
    · omega
    · dsimp only [m₀]; omega
    · have := (he_bounds ⟨t.val - 1, by omega⟩).2; omega
  have hE_step : ∀ t : Fin r, (ht : t.val + 1 < r) → E ⟨t.val + 1, ht⟩ - E t ≤ k' - r := by
    intro t ht
    have ht_lt : t.val < r := t.isLt
    by_cases ht0 : t.val = 0
    · have h1 : E t = 0 := by dsimp only [E]; rw [dif_pos ht0]
      have h2 : E ⟨t.val + 1, ht⟩ = e_mid ⟨0, by omega⟩ := by
        dsimp only [E]; rw [dif_neg (by omega), dif_neg (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [h1, h2]; simpa using he_first
    · by_cases htl : t.val + 1 = r - 1
      · have h1 : E t = e_mid ⟨r - 3, by omega⟩ := by
          dsimp only [E]; rw [dif_neg ht0, dif_neg (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
        have h2 : E ⟨t.val + 1, ht⟩ = m₀ + r - 1 := by
          dsimp only [E]; rw [dif_neg (by omega), dif_pos htl]
        rw [h1, h2]; exact he_last
      · have h1 : E t = e_mid ⟨t.val - 1, by omega⟩ := by
          dsimp only [E]; rw [dif_neg ht0, dif_neg (by omega)]
        have h2 : E ⟨t.val + 1, ht⟩ = e_mid ⟨(t.val - 1) + 1, by omega⟩ := by
          dsimp only [E]; rw [dif_neg (by omega), dif_neg htl]
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [h1, h2]; exact he_steps ⟨t.val - 1, by omega⟩ (by dsimp only; omega)
  let target : ℕ := ∑ t : Fin r, 2 ^ (E t)
  have htarget_wt : binWeight n target = r := by
    have h1 := redExp_sum_fin_pow_two_eq_iff hrn E hE_lt hE_inj E hE_lt
    -- Compute directly via `htb` or `hE_inj`!
    have htb : ∀ (T : Finset ℕ) (x : ℕ), (∑ a ∈ T, 2 ^ a).testBit x = decide (x ∈ T) := by
      intro T; induction T using Finset.induction_on with
      | empty => intro x; simp
      | insert a T ha ih =>
        intro x; rw [Finset.sum_insert ha]
        have hand : (2 ^ a) &&& (∑ b ∈ T, 2 ^ b) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.testBit_two_pow, ih k, Nat.zero_testBit]
          by_cases hka : a = k
          · subst hka; simp [ha]
          · simp [hka]
        rw [add_eq_xor_of_and_eq_zero _ _ hand, Nat.testBit_xor, Nat.testBit_two_pow, ih x]
        by_cases hax : a = x
        · subst hax; simp [ha]
        · simp [hax, Ne.symm hax]
    have hsum_img : target = ∑ a ∈ Finset.univ.image E, 2 ^ a := by
      dsimp only [target]; rw [Finset.sum_image (fun a _ b _ h => hE_inj h)]
    rw [hsum_img]; unfold binWeight
    have hfilt : (Finset.range n).filter (fun x => (∑ a ∈ Finset.univ.image E, 2 ^ a).testBit x) =
        Finset.univ.image E := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, htb, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact ⟨hE_lt t, hx⟩
    rw [hfilt, Finset.card_image_of_injective _ hE_inj, Finset.card_fin]
  -- Step 7: On one hand `F_red.coeff target = Gtot.coeff target = 0`!
  have hzero : F_red.coeff target = 0 := by
    rw [hpoly_eq]; exact hGtot_w.2 target (by omega)
  -- Step 8: On the other hand `F_red.coeff target = c * β 0 * (Matrix.det M) ≠ 0`!
  have hcoeff_eq : F_red.coeff target =
      c * β 0 * Matrix.det (fun u t : Fin d₀ => v (e_mid t) u) := by
    dsimp only [F_red]
    simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    -- Kill all `i ≠ 0`!
    rw [Finset.sum_eq_single 0]
    · -- At `i = 0`: only tuples `j` with `j 0 = 0`, `j (r - 1) = m₀`, and matching permutation `σ` survive!
      rw [show Matrix.det (fun u t : Fin d₀ => v (e_mid t) u) =
            ∑ σ : Equiv.Perm (Fin d₀), ∏ t : Fin d₀, v (e_mid t) (σ t) from
          det_eq_sum_perm_charTwo (Matrix.of fun u t : Fin d₀ => v (e_mid t) u), Finset.mul_sum]
      symm
      -- Map `σ : Equiv.Perm (Fin d₀)` to the corresponding tuple `jOf σ : Fin r → Fin (m₀ + 1)`
      let jOf : Equiv.Perm (Fin d₀) → (Fin r → Fin (m₀ + 1)) := fun σ u =>
        if h0 : u.val = 0 then ⟨0, by omega⟩
        else if hl : u.val = r - 1 then ⟨m₀, by omega⟩
        else
          let idx : ℕ := e_mid (σ.symm ⟨u.val - 1, by dsimp only [d₀]; omega⟩) - u.val
          if hle : idx ≤ m₀ then ⟨idx, by omega⟩ else ⟨0, by omega⟩
      -- Helper: nonzero RHS term forces `σ t + 1 ≤ e_mid t`, `e_mid t - (σ t + 1) ≤ m₀`, and exact `v` formula
      have hv_nz : ∀ (σ : Equiv.Perm (Fin d₀)),
          c * β 0 * (∏ t : Fin d₀, v (e_mid t) (σ t)) ≠ 0 →
          ∀ t : Fin d₀, (σ t).val + 1 ≤ e_mid t ∧ e_mid t - ((σ t).val + 1) ≤ m₀ ∧
            v (e_mid t) (σ t) = (β (e_mid t - ((σ t).val + 1))) ^ (2 ^ ((σ t).val + 1)) := by
        intro σ hnz t
        have hprod_nz : (∏ s : Fin d₀, v (e_mid s) (σ s)) ≠ 0 := fun h0 => hnz (by rw [h0, mul_zero])
        have hvt_nz : v (e_mid t) (σ t) ≠ 0 := by
          intro h0
          exact hprod_nz (Finset.prod_eq_zero (Finset.mem_univ t) h0)
        have h1 : (σ t).val + 1 ≤ e_mid t := by
          by_contra hlt
          have h0 : v (e_mid t) (σ t) = 0 := by
            dsimp only [v]; rw [if_neg hlt]; exact zero_pow (by positivity)
          exact hvt_nz h0
        have h2 : e_mid t - ((σ t).val + 1) ≤ m₀ := by
          by_contra hgt
          have h0 : v (e_mid t) (σ t) = 0 := by
            dsimp only [v, βpad]; rw [if_pos h1, if_neg hgt]; exact zero_pow (by positivity)
          exact hvt_nz h0
        refine ⟨h1, h2, ?_⟩
        dsimp only [v, βpad]; rw [if_pos h1, if_pos h2]
      -- Helper: for nonzero `σ`, `(jOf σ u).val + u.val` evaluates cleanly at every `u : Fin r`
      have hjOf_sum : ∀ (σ : Equiv.Perm (Fin d₀)),
          c * β 0 * (∏ t : Fin d₀, v (e_mid t) (σ t)) ≠ 0 →
          ∀ u : Fin r,
            (jOf σ u).val + u.val =
              if h0 : u.val = 0 then 0
              else if hl : u.val = r - 1 then m₀ + r - 1
              else e_mid (σ.symm ⟨u.val - 1, by dsimp only [d₀]; omega⟩) := by
        intro σ hnz u
        dsimp only [jOf]
        by_cases h0 : u.val = 0
        · rw [dif_pos h0, dif_pos h0]; dsimp only; omega
        · by_cases hl : u.val = r - 1
          · rw [dif_neg h0, dif_pos hl, dif_neg h0, dif_pos hl]; dsimp only; omega
          · rw [dif_neg h0, dif_neg hl, dif_neg h0, dif_neg hl]
            let u' : Fin d₀ := ⟨u.val - 1, by dsimp only [d₀]; omega⟩
            have hvt := hv_nz σ hnz (σ.symm u')
            have hsu : (σ (σ.symm u')).val + 1 = u.val := by simp [u']; omega
            rw [hsu] at hvt
            have hge : u.val ≤ e_mid (σ.symm u') := hvt.1
            have hle : e_mid (σ.symm u') - u.val ≤ m₀ := hvt.2.1
            rw [dif_pos hle]
            dsimp only [u'] at hge ⊢
            omega
      refine Finset.sum_bij_ne_zero
        (fun σ _ _ => jOf σ)
        (fun _ _ _ => Finset.mem_univ _)
        (fun σ₁ _ hnz₁ σ₂ _ hnz₂ heq => ?_)
        (fun j _ hnz_j => ?_)
        (fun σ _ hnz => ?_)
      · -- Injectivity of `jOf` on nonzero `σ`
        have hsymm_eq : ∀ u' : Fin d₀, σ₁.symm u' = σ₂.symm u' := by
          intro u'
          let u : Fin r := ⟨u'.val + 1, by dsimp only [d₀] at u'; omega⟩
          have hu_eq : (jOf σ₁ u).val + u.val = (jOf σ₂ u).val + u.val := by rw [heq]
          rw [hjOf_sum σ₁ hnz₁ u, hjOf_sum σ₂ hnz₂ u,
              dif_neg (by dsimp only [u]; omega), dif_neg (by dsimp only [u, d₀] at u' ⊢; omega),
              dif_neg (by dsimp only [u]; omega), dif_neg (by dsimp only [u, d₀] at u' ⊢; omega)] at hu_eq
          have he_inj : Function.Injective e_mid := fun t₁ t₂ h => by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd h (ne_of_lt (he_inc t₁ t₂ hlt))
            · exact absurd h.symm (ne_of_lt (he_inc t₂ t₁ hgt))
          have hu'_eq : (⟨u.val - 1, by dsimp only [u, d₀] at u' ⊢; have := u'.isLt; omega⟩ : Fin d₀) = u' :=
            Fin.ext (by dsimp only [u]; omega)
          rw [hu'_eq] at hu_eq
          exact he_inj hu_eq
        exact Equiv.symm_bijective.injective (Equiv.ext hsymm_eq)
      · -- Surjectivity onto nonzero `j`
        have htarget_eq : target = redExp n (∑ u : Fin r, 2 ^ (((j u).val + u.val + 0) % n)) := by
          by_contra hne
          rw [if_neg hne, mul_zero] at hnz_j
          exact hnz_j rfl
        have hprod_nz : (∏ u : Fin r, (β (j u).val) ^ (2 ^ (u.val + 0))) ≠ 0 := by
          intro h0
          rw [h0, mul_zero, zero_mul] at hnz_j
          exact hnz_j rfl
        have hβ_nz : ∀ u : Fin r, β (j u).val ≠ 0 := by
          intro u h0
          apply hprod_nz
          refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
          rw [h0]; exact zero_pow (by positivity)
        have hsum_lt_n : ∀ u : Fin r, (j u).val + u.val < n := fun u => by
          have := (j u).isLt; have := u.isLt; dsimp only [m₀]; omega
        have hmod_eq : ∀ u : Fin r, ((j u).val + u.val + 0) % n = (j u).val + u.val := fun u => by
          rw [add_zero, Nat.mod_eq_of_lt (hsum_lt_n u)]
        have himg : Finset.univ.image (fun u : Fin r => (j u).val + u.val) = Finset.univ.image E := by
          have h1 := (redExp_sum_fin_pow_two_eq_iff hrn E hE_lt hE_inj
            (fun u : Fin r => ((j u).val + u.val + 0) % n) (fun u => Nat.mod_lt _ (by omega))).mp htarget_eq.symm
          simpa only [hmod_eq] using h1
        have hφ_inj : Function.Injective (fun u : Fin r => (j u).val + u.val) := by
          have hcard_img : (Finset.univ.image (fun u : Fin r => (j u).val + u.val)).card = (Finset.univ : Finset (Fin r)).card := by
            rw [himg, Finset.card_image_of_injective _ hE_inj]
          have hinjOn := Finset.injOn_of_card_image_eq hcard_img
          exact fun u₁ u₂ h => hinjOn (Finset.mem_univ u₁) (Finset.mem_univ u₂) h
        have hj0 : (j ⟨0, by omega⟩).val = 0 := by
          have h0_mem : 0 ∈ Finset.univ.image (fun u : Fin r => (j u).val + u.val) := by
            rw [himg]
            have hE0 : E ⟨0, by omega⟩ = 0 := by dsimp only [E]; rw [dif_pos rfl]
            rw [← hE0]; exact Finset.mem_image_of_mem E (Finset.mem_univ _)
          rcases Finset.mem_image.mp h0_mem with ⟨u, _, hu⟩
          have hu0 : u = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hu0] at hu; dsimp only at hu; omega
        have hjlast : (j ⟨r - 1, by omega⟩).val = m₀ := by
          have hl_mem : m₀ + r - 1 ∈ Finset.univ.image (fun u : Fin r => (j u).val + u.val) := by
            rw [himg]
            have hEl : E ⟨r - 1, by omega⟩ = m₀ + r - 1 := by dsimp only [E]; rw [dif_neg (by omega), dif_pos rfl]
            rw [← hEl]; exact Finset.mem_image_of_mem E (Finset.mem_univ _)
          rcases Finset.mem_image.mp hl_mem with ⟨u, _, hu⟩
          have hju := (j u).isLt; have hu_lt := u.isLt
          have hul : u = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hul] at hu; dsimp only at hu; omega
        have hmid_ex : ∀ u' : Fin d₀, ∃ t : Fin d₀, e_mid t = (j ⟨u'.val + 1, by dsimp only [d₀] at u'; omega⟩).val + (u'.val + 1) := by
          intro u'
          let u : Fin r := ⟨u'.val + 1, by dsimp only [d₀] at u'; omega⟩
          have hmem : (j u).val + u.val ∈ Finset.univ.image E := by
            rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
          rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
          have ht0 : t.val ≠ 0 := by
            intro h0
            have hEt : E t = 0 := by dsimp only [E]; rw [dif_pos h0]
            have hE0 : (j ⟨0, by omega⟩).val + (⟨0, by omega⟩ : Fin r).val = 0 := by dsimp only; omega
            have hu_eq := hφ_inj (show (j u).val + u.val = (j ⟨0, by omega⟩).val + (⟨0, by omega⟩ : Fin r).val by omega)
            have : u.val = 0 := congrArg Fin.val hu_eq
            dsimp only [u] at this; omega
          have htl : t.val ≠ r - 1 := by
            intro hl
            have hEt : E t = m₀ + r - 1 := by dsimp only [E]; rw [dif_neg ht0, dif_pos hl]
            have hEl : (j ⟨r - 1, by omega⟩).val + (⟨r - 1, by omega⟩ : Fin r).val = m₀ + r - 1 := by dsimp only; omega
            have hu_eq := hφ_inj (show (j u).val + u.val = (j ⟨r - 1, by omega⟩).val + (⟨r - 1, by omega⟩ : Fin r).val by omega)
            have : u.val = r - 1 := congrArg Fin.val hu_eq
            dsimp only [u, d₀] at this u'; omega
          refine ⟨⟨t.val - 1, by dsimp only [d₀]; omega⟩, ?_⟩
          have hEt : E t = e_mid ⟨t.val - 1, by omega⟩ := by
            dsimp only [E]; rw [dif_neg ht0, dif_neg htl]
          rw [← hEt]; exact ht
        choose g hg using hmid_ex
        have hg_inj : Function.Injective g := by
          intro u₁' u₂' h
          have heq_val : (j ⟨u₁'.val + 1, by dsimp only [d₀] at u₁'; omega⟩).val + (u₁'.val + 1) =
              (j ⟨u₂'.val + 1, by dsimp only [d₀] at u₂'; omega⟩).val + (u₂'.val + 1) := by
            rw [← hg u₁', ← hg u₂', h]
          have hu_eq := hφ_inj heq_val
          exact Fin.ext (by have := congrArg Fin.val hu_eq; dsimp only at this; omega)
        let σ_inv : Equiv.Perm (Fin d₀) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        let σ : Equiv.Perm (Fin d₀) := σ_inv.symm
        have hσ_symm : ∀ u' : Fin d₀, σ.symm u' = g u' := fun u' => rfl
        have hσ_val : ∀ t : Fin d₀, e_mid t = (j ⟨(σ t).val + 1, by dsimp only [d₀]; omega⟩).val + ((σ t).val + 1) := by
          intro t
          have h1 := hg (σ t)
          have hgs : g (σ t) = t := σ_inv.apply_symm_apply t
          rwa [hgs] at h1
        have hσ_nz : c * β 0 * (∏ t : Fin d₀, v (e_mid t) (σ t)) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero hc_ne hβ_0) ?_
          rw [Finset.prod_ne_zero_iff]
          intro t _
          have ht := hσ_val t
          let u : Fin r := ⟨(σ t).val + 1, by dsimp only [d₀]; omega⟩
          have h1 : (σ t).val + 1 ≤ e_mid t := by omega
          have hsub : e_mid t - ((σ t).val + 1) = (j u).val := by dsimp only [u]; omega
          have h2 : e_mid t - ((σ t).val + 1) ≤ m₀ := by rw [hsub]; have := (j u).isLt; omega
          dsimp only [v, βpad]
          rw [if_pos h1, if_pos h2, hsub]
          exact pow_ne_zero _ (hβ_nz u)
        refine ⟨σ, Finset.mem_univ σ, hσ_nz, ?_⟩
        funext u
        dsimp only [jOf]
        by_cases h0 : u.val = 0
        · rw [dif_pos h0]
          have hu0 : u = ⟨0, by omega⟩ := Fin.ext h0
          rw [hu0]; exact Fin.ext hj0.symm
        · by_cases hl : u.val = r - 1
          · rw [dif_neg h0, dif_pos hl]
            have hul : u = ⟨r - 1, by omega⟩ := Fin.ext hl
            rw [hul]; exact Fin.ext hjlast.symm
          · rw [dif_neg h0, dif_neg hl]
            let u' : Fin d₀ := ⟨u.val - 1, by dsimp only [d₀]; omega⟩
            have hgu : e_mid (σ.symm u') = (j ⟨u'.val + 1, by dsimp only [d₀] at u'; omega⟩).val + (u'.val + 1) := by
              rw [hσ_symm]; exact hg u'
            have hu_eq : (⟨u'.val + 1, by dsimp only [d₀] at u'; omega⟩ : Fin r) = u := Fin.ext (by dsimp only [u']; omega)
            rw [hu_eq] at hgu
            have hu'_val : u'.val + 1 = u.val := by dsimp only [u']; omega
            have hsub : e_mid (σ.symm u') - u.val = (j u).val := by omega
            have hle : e_mid (σ.symm u') - u.val ≤ m₀ := by rw [hsub]; have := (j u).isLt; omega
            rw [dif_pos hle]
            exact Fin.ext hsub
      · -- Value equality for nonzero `σ`: LHS(jOf σ) = RHS(σ)!
        have hsum_lt_n : ∀ u : Fin r, (jOf σ u).val + u.val < n := fun u => by
          have := (jOf σ u).isLt; have := u.isLt; dsimp only [m₀]; omega
        have hmod_eq : ∀ u : Fin r, ((jOf σ u).val + u.val + 0) % n = (jOf σ u).val + u.val := fun u => by
          rw [add_zero, Nat.mod_eq_of_lt (hsum_lt_n u)]
        have himg_eq : Finset.univ.image (fun u : Fin r => ((jOf σ u).val + u.val + 0) % n) = Finset.univ.image E := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, hmod_eq]
          constructor
          · rintro ⟨u, rfl⟩
            rw [hjOf_sum σ hnz u]
            split_ifs with h0 hl
            · exact ⟨⟨0, by omega⟩, by dsimp only [E]; rw [dif_pos rfl]⟩
            · exact ⟨⟨r - 1, by omega⟩, by dsimp only [E]; rw [dif_neg (by omega), dif_pos rfl]⟩
            · let t := σ.symm ⟨u.val - 1, by dsimp only [d₀]; omega⟩
              have ht_lt : t.val < d₀ := t.isLt
              refine ⟨⟨t.val + 1, by dsimp only [d₀] at ht_lt; omega⟩, ?_⟩
              dsimp only [E]
              rw [dif_neg (by omega), dif_neg (by dsimp only [d₀] at ht_lt; omega)]
              exact congrArg e_mid (Fin.ext (by simp [t]))
          · rintro ⟨t, rfl⟩
            dsimp only [E]
            split_ifs with h0 hl
            · refine ⟨⟨0, by omega⟩, ?_⟩; rw [hjOf_sum σ hnz, dif_pos rfl]
            · refine ⟨⟨r - 1, by omega⟩, ?_⟩; rw [hjOf_sum σ hnz, dif_neg (by dsimp only; omega), dif_pos rfl]
            · let u' := σ ⟨t.val - 1, by dsimp only [d₀]; omega⟩
              have hu'_lt : u'.val < d₀ := u'.isLt
              refine ⟨⟨u'.val + 1, by dsimp only [d₀] at hu'_lt; omega⟩, ?_⟩
              rw [hjOf_sum σ hnz, dif_neg (by dsimp only; omega), dif_neg (by dsimp only [d₀] at hu'_lt ⊢; omega)]
              have h1 : (⟨u'.val + 1 - 1, by dsimp only [d₀] at hu'_lt ⊢; omega⟩ : Fin d₀) = u' := Fin.ext (by dsimp only; omega)
              rw [h1]
              dsimp only [u']
              rw [Equiv.symm_apply_apply]
        have htarget_hit : target = redExp n (∑ u : Fin r, 2 ^ (((jOf σ u).val + u.val + 0) % n)) :=
          ((redExp_sum_fin_pow_two_eq_iff hrn E hE_lt hE_inj
            (fun u : Fin r => ((jOf σ u).val + u.val + 0) % n) (fun u => Nat.mod_lt _ (by omega))).mpr himg_eq).symm
        rw [if_pos htarget_hit, mul_one, pow_zero, pow_one]
        simp_rw [add_zero]
        -- Peel off `u = 0` (`β 0`) and `u = r - 1` (`β m₀ ^ _ = 1`), then reindex middle `Fin d₀` via `σ`!
        have hprod_split : (∏ u : Fin r, (β (jOf σ u).val) ^ (2 ^ u.val)) =
            β 0 * (∏ t : Fin d₀, v (e_mid t) (σ t)) := by
          have h0_mem : (⟨0, by omega⟩ : Fin r) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.mul_prod_erase _ _ h0_mem]
          have hlast_mem : (⟨r - 1, by omega⟩ : Fin r) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
            Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ hlast_mem]
          have hf0 : (β (jOf σ ⟨0, by omega⟩).val) ^ (2 ^ (⟨0, by omega⟩ : Fin r).val) = β 0 := by
            dsimp only [jOf]; rw [dif_pos rfl]; simp
          have hflast : (β (jOf σ ⟨r - 1, by omega⟩).val) ^ (2 ^ (⟨r - 1, by omega⟩ : Fin r).val) = 1 := by
            dsimp only [jOf]; rw [dif_neg (by omega), dif_pos rfl]; dsimp only; rw [hβ_m, one_pow]
          rw [hf0, hflast, one_mul]
          congr 1
          -- Biject `Finset.univ.erase 0 |>.erase (r - 1)` with `Fin d₀` via `t ↦ ⟨(σ t).val + 1, _⟩`!
          symm
          refine Finset.prod_bij (fun (t : Fin d₀) _ => (⟨(σ t).val + 1, by dsimp only [d₀]; omega⟩ : Fin r))
            (fun t _ => Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only [d₀]; omega),
              Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩⟩)
            (fun t₁ _ t₂ _ h => σ.injective (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
            (fun u hu => ?_)
            (fun t _ => ?_)
          · have hu_ne_last : u.val ≠ r - 1 := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
            have hu_ne_zero : u.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Fin.ext h)
            let u' : Fin d₀ := ⟨u.val - 1, by dsimp only [d₀]; omega⟩
            refine ⟨σ.symm u', Finset.mem_univ _, Fin.ext ?_⟩
            simp [u']; omega
          · have hvt := hv_nz σ hnz t
            have hst_lt : (σ t).val < d₀ := (σ t).isLt
            rw [hvt.2.2]
            dsimp only [jOf]
            rw [dif_neg (by omega), dif_neg (by dsimp only [d₀] at hst_lt ⊢; omega)]
            have h1 : (⟨(σ t).val + 1 - 1, by dsimp only [d₀] at hst_lt ⊢; omega⟩ : Fin d₀) = σ t :=
              Fin.ext (by dsimp only; omega)
            have hidx_eq : e_mid (σ.symm ⟨(σ t).val + 1 - 1, by dsimp only [d₀] at hst_lt ⊢; omega⟩) - ((σ t).val + 1) =
                e_mid t - ((σ t).val + 1) := by
              rw [h1, Equiv.symm_apply_apply]
            split_ifs with hle
            · dsimp only; rw [hidx_eq]
            · exact absurd (hidx_eq ▸ hvt.2.1) hle
        rw [hprod_split]; ring
    · -- `i ≠ 0`: no `j` can match `Finset.univ.image E`!
      intro i hi hi0
      have hi_lt : i < n := Finset.mem_range.mp hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : target ≠ redExp n (∑ u : Fin r, 2 ^ (((j u).val + u.val + i) % n)) := by
        intro heq
        have himg := (redExp_sum_fin_pow_two_eq_iff hrn E hE_lt hE_inj
          (fun u => ((j u).val + u.val + i) % n) (fun u => Nat.mod_lt _ (by omega))).mp heq.symm
        -- For every `t : Fin r`, `E t ∈ image`, so `∃ u, ((j u).val + u.val + i) % n = E t`,
        -- hence `((E t + n - i) % n) = (j u).val + u.val ≤ m₀ + r - 1`!
        have hcyc_le : ∀ t : Fin r, (E t + n - i) % n ≤ m₀ + r - 1 := by
          intro t
          have hmem : E t ∈ Finset.univ.image (fun u : Fin r => ((j u).val + u.val + i) % n) := by
            rw [himg]; exact Finset.mem_image_of_mem E (Finset.mem_univ t)
          rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
          have hsum_lt : (j u).val + u.val < n := by
            have := (j u).isLt; have := u.isLt; dsimp only [m₀]; omega
          have hcyc : (E t + n - i) % n = (j u).val + u.val := by
            by_cases h1 : (j u).val + u.val + i < n
            · rw [Nat.mod_eq_of_lt h1] at hu
              rw [← hu, show (j u).val + u.val + i + n - i = ((j u).val + u.val) + n by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hsum_lt]
            · have hmod : ((j u).val + u.val + i) % n = (j u).val + u.val + i - n := by
                conv_lhs => rw [show (j u).val + u.val + i = ((j u).val + u.val + i - n) + n by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at hu
              rw [← hu, show (j u).val + u.val + i - n + n - i = (j u).val + u.val by omega,
                  Nat.mod_eq_of_lt hsum_lt]
          rw [hcyc]
          have := (j u).isLt; have := u.isLt; omega
        by_cases hi_big : m₀ + r ≤ i
        · have hlast := hcyc_le ⟨r - 1, by omega⟩
          have hElast : E ⟨r - 1, by omega⟩ = m₀ + r - 1 := by
            dsimp only [E]; rw [dif_neg (by omega), dif_pos rfl]
          rw [hElast] at hlast
          have hlt_n : m₀ + r - 1 + n - i < n := by omega
          rw [Nat.mod_eq_of_lt hlt_n] at hlast
          omega
        · -- `1 ≤ i ≤ m₀ + r - 1`: take max `t` with `E t < i`!
          let T_lt : Finset ℕ := (Finset.range r).filter (fun k => ∃ hk : k < r, E ⟨k, hk⟩ < i)
          have hT_ne : T_lt.Nonempty := ⟨0, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by dsimp only [E]; rw [dif_pos rfl]; omega⟩⟩⟩
          let t₀ := T_lt.max' hT_ne
          have ht₀_mem : t₀ ∈ T_lt := Finset.max'_mem T_lt hT_ne
          have ht₀_lt : t₀ < r := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1
          have hEt₀_lt : E ⟨t₀, ht₀_lt⟩ < i := (Finset.mem_filter.mp ht₀_mem).2.2
          have ht₀_ne_last : t₀ ≠ r - 1 := by
            intro heq_last
            have hElast : E ⟨t₀, ht₀_lt⟩ = m₀ + r - 1 := by
              dsimp only [E]; rw [dif_neg (by omega), dif_pos heq_last]
            omega
          have ht₁_lt : t₀ + 1 < r := by omega
          have hEt₁_ge : i ≤ E ⟨t₀ + 1, ht₁_lt⟩ := by
            by_contra hlt_i
            have hmem : t₀ + 1 ∈ T_lt := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr ht₁_lt, ⟨ht₁_lt, by omega⟩⟩
            have := Finset.le_max' T_lt (t₀ + 1) hmem; omega
          have hstep := hE_step ⟨t₀, ht₀_lt⟩ ht₁_lt
          dsimp only at hstep
          have hcyc := hcyc_le ⟨t₀, ht₀_lt⟩
          have hlt_n : E ⟨t₀, ht₀_lt⟩ + n - i < n := by omega
          rw [Nat.mod_eq_of_lt hlt_n] at hcyc
          dsimp only [m₀] at hcyc; omega
      rw [if_neg hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hprod_ne : c * β 0 * Matrix.det (fun u t : Fin d₀ => v (e_mid t) u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc_ne hβ_0) hdet_ne
  exact hprod_ne (hcoeff_eq.symm.trans hzero)

end GeneralDegreeResistance

/-! ## Section 4: Depth-`D` Sink-Gate Bound (Theorem R3.6) & Main Theorems (`prime_n_single_monomial_three_halves_minus_n_three_fourths`, `const_degree_single_monomial_approaches_three_halves`) -/

section MainOreLowerBounds

open QuarticTraceMC

/-! ### 4.1: `AndXorCircuit` Pullback (`comap`), Multiplicative Depth, & `IsSumOfAffineProducts` Algebra -/

/-- Pull back an `AndXorCircuit K₂ s` along an `F2`-linear map `ι : K₁ →ₗ[F2] K₂`
without changing gate count `s`, wiring, or depth. -/
def comapCircuit {K₁ K₂ : Type*} [AddCommGroup K₁] [Module F2 K₁]
    [AddCommGroup K₂] [Module F2 K₂] {s : ℕ}
    (C : AndXorCircuit K₂ s) (ι : K₁ →ₗ[F2] K₂) : AndXorCircuit K₁ s where
  Lx i := (C.Lx i).comp ι
  Lp := C.Lp
  Lc := C.Lc
  Rx i := (C.Rx i).comp ι
  Rp := C.Rp
  Rc := C.Rc
  Ox := C.Ox.comp ι
  Op := C.Op
  Oc := C.Oc
  hLp := C.hLp
  hRp := C.hRp

lemma comapCircuit_evalGate {K₁ K₂ : Type*} [AddCommGroup K₁] [Module F2 K₁]
    [AddCommGroup K₂] [Module F2 K₂] {s : ℕ}
    (C : AndXorCircuit K₂ s) (ι : K₁ →ₗ[F2] K₂) (x : K₁) (i : Fin s) :
    (comapCircuit C ι).evalGate x i = C.evalGate (ι x) i := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    rw [(comapCircuit C ι).evalGate_eq, C.evalGate_eq]
    unfold AndXorCircuit.evalL AndXorCircuit.evalR
    have hL : (∑ j : Fin s, (comapCircuit C ι).Lp i j * (comapCircuit C ι).evalGate x j) =
        ∑ j : Fin s, C.Lp i j * C.evalGate (ι x) j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change C.Lp i j * (comapCircuit C ι).evalGate x j = C.Lp i j * C.evalGate (ι x) j
      by_cases hji : j.val < i.val
      · rw [ih j.val (hi ▸ hji) j rfl]
      · rw [C.hLp i j (Nat.le_of_not_lt hji), zero_mul, zero_mul]
    have hR : (∑ j : Fin s, (comapCircuit C ι).Rp i j * (comapCircuit C ι).evalGate x j) =
        ∑ j : Fin s, C.Rp i j * C.evalGate (ι x) j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change C.Rp i j * (comapCircuit C ι).evalGate x j = C.Rp i j * C.evalGate (ι x) j
      by_cases hji : j.val < i.val
      · rw [ih j.val (hi ▸ hji) j rfl]
      · rw [C.hRp i j (Nat.le_of_not_lt hji), zero_mul, zero_mul]
    rw [hL, hR]; rfl

lemma comapCircuit_eval {K₁ K₂ : Type*} [AddCommGroup K₁] [Module F2 K₁]
    [AddCommGroup K₂] [Module F2 K₂] {s : ℕ}
    (C : AndXorCircuit K₂ s) (ι : K₁ →ₗ[F2] K₂) (x : K₁) :
    (comapCircuit C ι).eval x = C.eval (ι x) := by
  unfold AndXorCircuit.eval
  have hsum : (∑ i : Fin s, (comapCircuit C ι).Op i * (comapCircuit C ι).evalGate x i) =
      ∑ i : Fin s, C.Op i * C.evalGate (ι x) i :=
    Finset.sum_congr rfl fun i _ => by change C.Op i * (comapCircuit C ι).evalGate x i = _; rw [comapCircuit_evalGate]
  rw [hsum]; rfl

/-- Multiplicative depth bound `HasDepthAtMost C D`: there exists a valid depth labeling
`depth : Fin s → ℕ` with `1 ≤ depth i ≤ D` such that every AND-gate dependency `j → i`
strictly increases depth (`depth j + 1 ≤ depth i`). -/
def HasDepthAtMost {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (D : ℕ) : Prop :=
  ∃ depth : Fin s → ℕ,
    (∀ i : Fin s, 1 ≤ depth i ∧ depth i ≤ D) ∧
    (∀ i j : Fin s, (C.Lp i j ≠ 0 ∨ C.Rp i j ≠ 0) → depth j + 1 ≤ depth i)

lemma IsSumOfAffineProducts.mono {W : Type*} [AddCommGroup W] [Module F2 W]
    {d₁ d₂ : ℕ} {g : W → F2} (hg : IsSumOfAffineProducts d₁ g) (hle : d₁ ≤ d₂) :
    IsSumOfAffineProducts d₂ g := by
  rcases hg with ⟨N, k, L, c, hk, hrepr⟩
  exact ⟨N, k, L, c, fun i => le_trans (hk i) hle, hrepr⟩

lemma IsSumOfAffineProducts.of_affine {W : Type*} [AddCommGroup W] [Module F2 W]
    {d : ℕ} (hd : 1 ≤ d) (L : W →ₗ[F2] F2) (c : F2) :
    IsSumOfAffineProducts d (fun w : W => L w + c) :=
  ⟨1, fun _ => 1, fun _ _ => L, fun _ _ => c, fun _ => hd, fun w => by simp⟩

lemma IsSumOfAffineProducts.smul_const {W : Type*} [AddCommGroup W] [Module F2 W]
    {d : ℕ} {g : W → F2} (a : F2) (hg : IsSumOfAffineProducts d g) :
    IsSumOfAffineProducts d (fun w => a * g w) := by
  rcases f2_eq_zero_or_one a with rfl | rfl
  · simpa using IsSumOfAffineProducts.of_const (W := W) d 0
  · simpa using hg

lemma IsSumOfAffineProducts.add {W : Type*} [AddCommGroup W] [Module F2 W]
    {d : ℕ} {g₁ g₂ : W → F2}
    (h1 : IsSumOfAffineProducts d g₁) (h2 : IsSumOfAffineProducts d g₂) :
    IsSumOfAffineProducts d (fun w => g₁ w + g₂ w) := by
  rcases h1 with ⟨N₁, k₁, L₁, c₁, hk₁, hr₁⟩
  rcases h2 with ⟨N₂, k₂, L₂, c₂, hk₂, hr₂⟩
  let k : Fin (N₁ + N₂) → ℕ := fun i =>
    if h : i.val < N₁ then k₁ ⟨i.val, h⟩ else k₂ ⟨i.val - N₁, by omega⟩
  let L : ∀ i : Fin (N₁ + N₂), Fin (k i) → (W →ₗ[F2] F2) := fun i =>
    if h : i.val < N₁ then
      fun j => L₁ ⟨i.val, h⟩ ⟨j.val, by simpa [k, dif_pos h] using j.isLt⟩
    else
      fun j => L₂ ⟨i.val - N₁, by omega⟩ ⟨j.val, by simpa [k, dif_neg h] using j.isLt⟩
  let c : ∀ i : Fin (N₁ + N₂), Fin (k i) → F2 := fun i =>
    if h : i.val < N₁ then
      fun j => c₁ ⟨i.val, h⟩ ⟨j.val, by simpa [k, dif_pos h] using j.isLt⟩
    else
      fun j => c₂ ⟨i.val - N₁, by omega⟩ ⟨j.val, by simpa [k, dif_neg h] using j.isLt⟩
  have hcast_prod : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (f₁ : Fin m₁ → F2) (f₂ : Fin m₂ → F2),
      (∀ j : Fin m₁, f₁ j = f₂ ⟨j.val, h ▸ j.isLt⟩) →
      (∏ j : Fin m₁, f₁ j) = ∏ j : Fin m₂, f₂ j := by
    intro m₁ m₂ h; subst h; intro f₁ f₂ hf; exact Finset.prod_congr rfl fun j _ => hf j
  refine ⟨N₁ + N₂, k, L, c, ?_, fun w => ?_⟩
  · intro i
    dsimp only [k]; split_ifs with h
    · exact hk₁ ⟨i.val, h⟩
    · exact hk₂ ⟨i.val - N₁, by omega⟩
  · dsimp only
    rw [Fin.sum_univ_add, hr₁ w, hr₂ w]
    congr 1
    · refine Finset.sum_congr rfl fun i₁ _ => ?_
      have hlt : (Fin.castAdd N₂ i₁).val < N₁ := i₁.isLt
      have hk_eq : k₁ i₁ = k (Fin.castAdd N₂ i₁) := by dsimp only [k]; rw [dif_pos hlt]; rfl
      refine hcast_prod hk_eq _ _ fun j => ?_
      simp only [L, c, hlt, ↓reduceDIte, Fin.eta]; rfl
    · refine Finset.sum_congr rfl fun i₂ _ => ?_
      have hnot : ¬ (Fin.natAdd N₁ i₂).val < N₁ := by simp
      have hnot' : ¬ N₁ + i₂.val < N₁ := by omega
      have hsub : (⟨(Fin.natAdd N₁ i₂).val - N₁, by omega⟩ : Fin N₂) = i₂ := Fin.ext (by simp)
      have hk_eq : k₂ i₂ = k (Fin.natAdd N₁ i₂) := by dsimp only [k]; rw [dif_neg hnot, hsub]
      refine hcast_prod hk_eq _ _ fun j => ?_
      simp only [L, c, Fin.val_natAdd, hnot', ↓reduceDIte]
      have hdep : ∀ (i₂' : Fin N₂) (hi : i₂' = i₂) (j' : Fin (k₂ i₂')) (hj : j'.val = j.val),
          (L₂ i₂ j) w + c₂ i₂ j = (L₂ i₂' j') w + c₂ i₂' j' := by
        rintro _ rfl j' hj; have : j' = j := Fin.ext hj; subst this; rfl
      exact hdep ⟨N₁ + i₂.val - N₁, by omega⟩ (Fin.ext (Nat.add_sub_cancel_left N₁ i₂.val)) _ rfl

lemma IsSumOfAffineProducts.finset_sum {α W : Type*} [AddCommGroup W] [Module F2 W]
    {d : ℕ} (S : Finset α) (f : α → W → F2)
    (hf : ∀ a ∈ S, IsSumOfAffineProducts d (f a)) :
    IsSumOfAffineProducts d (fun w => ∑ a ∈ S, f a w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsSumOfAffineProducts.of_const (W := W) d 0
  | insert a S ha ih =>
    have hfun : (fun w => ∑ b ∈ insert a S, f b w) =
        fun w => f a w + ∑ b ∈ S, f b w := funext fun w => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma IsSumOfAffineProducts.mul {W : Type*} [AddCommGroup W] [Module F2 W]
    {d₁ d₂ : ℕ} {g₁ g₂ : W → F2}
    (h1 : IsSumOfAffineProducts d₁ g₁) (h2 : IsSumOfAffineProducts d₂ g₂) :
    IsSumOfAffineProducts (d₁ + d₂) (fun w => g₁ w * g₂ w) := by
  rcases h1 with ⟨N₁, k₁, L₁, c₁, hk₁, hr₁⟩
  rcases h2 with ⟨N₂, k₂, L₂, c₂, hk₂, hr₂⟩
  let e := finProdFinEquiv (m := N₁) (n := N₂)
  let k : Fin (N₁ * N₂) → ℕ := fun idx => k₁ (e.symm idx).1 + k₂ (e.symm idx).2
  let L : ∀ idx : Fin (N₁ * N₂), Fin (k idx) → (W →ₗ[F2] F2) := fun idx =>
    Fin.addCases (L₁ (e.symm idx).1) (L₂ (e.symm idx).2)
  let c : ∀ idx : Fin (N₁ * N₂), Fin (k idx) → F2 := fun idx =>
    Fin.addCases (c₁ (e.symm idx).1) (c₂ (e.symm idx).2)
  refine ⟨N₁ * N₂, k, L, c, fun idx => Nat.add_le_add (hk₁ _) (hk₂ _), fun w => ?_⟩
  dsimp only
  rw [hr₁ w, hr₂ w, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  dsimp only [k, L, c]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => by simp
  · refine Finset.prod_congr rfl fun j _ => by simp

/-! ### 4.2: Theorem R3.6 — Zero-Penalty Depth-`D` Sink-Gate Lower Bound (`3*n + 2*q ≤ 2*(s + k)`) -/

/-- **Theorem R3.6 (Zero-Penalty Depth-`D` Sink-Gate Multiplicative Complexity Lower Bound):**
Let `f : K → F2` be `(k, 2 ^ (D - 1))`-directional degree-resistant (`D ≥ 1`, `k ≤ dim K`).
Let `C : AndXorCircuit K s` compute `f`, have multiplicative depth `≤ D`, and let the top `q`
gates `s - q, ..., s - 1` be sink gates (`C.IsSink`). Then:

  `3 * Module.finrank F2 K + 2 * q ≤ 2 * (s + k)`

i.e., `s ≥ (3 / 2) * n + q - k`, **strictly surpassing `(3 / 2) * n` with ZERO penalty**
whenever `q > k`! -/
theorem depth_D_sink_gate_mc_lower_bound {K : Type*} [AddCommGroup K] [Module F2 K]
    [Fintype K] [FiniteDimensional F2 K] {s : ℕ} (C : AndXorCircuit K s)
    {f : K → F2} {k D q : ℕ} (hD : 1 ≤ D) (hk : k ≤ Module.finrank F2 K)
    (hf : IsDirectionalDegResistant f k (2 ^ (D - 1)))
    (hdepth : HasDepthAtMost C D)
    (hq : q ≤ s) (hsink : ∀ i : Fin s, s - q ≤ i.val → C.IsSink i)
    (hcomp : ∀ x : K, C.eval x = f x) :
    3 * Module.finrank F2 K + 2 * q ≤ 2 * (s + k) := by
  let n := Module.finrank F2 K
  change 3 * n + 2 * q ≤ 2 * (s + k)
  by_contra hlt
  push Not at hlt
  let s0 := s - q
  let t := min s0 (n - k)
  let r := s0 - t
  have ht_le_s0 : t ≤ s0 := min_le_left _ _
  have ht_le_nk : t ≤ n - k := min_le_right _ _
  have ht_le_s : t ≤ s := le_trans ht_le_s0 (Nat.sub_le s q)
  have htr : t + r = s0 := Nat.add_sub_of_le ht_le_s0
  have h2r : 2 * r < n := by dsimp only [s0, t, r] at *; omega
  have hnt : k ≤ n - t := by omega
  -- Only 2 bits per middle gate `t + b` (NO sink-coupling bit `Lam` needed!)
  let Uall : Fin s → K → F2 := fun g x =>
    C.Lx g x + (∑ i : Fin s, if i.val < t then C.Lp g i * C.evalGate x i else 0) + C.Lc g
  let Wall : Fin s → K → F2 := fun g x =>
    C.Rx g x + (∑ i : Fin s, if i.val < t then C.Rp g i * C.evalGate x i else 0) + C.Rc g
  let T : K → (Fin r → F2 × F2) := fun x b =>
    (Uall ⟨t + b.val, by omega⟩ x, Wall ⟨t + b.val, by omega⟩ x)
  have hcard_lt : Fintype.card (Fin r → F2 × F2) < Fintype.card K := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card,
        Module.card_eq_pow_finrank (K := F2), ZMod.card]
    have hpow : (2 * 2) ^ r = 2 ^ (2 * r) := by
      have : 2 * 2 = 2 ^ 2 := by norm_num
      rw [this, ← pow_mul]
    rw [hpow]
    exact Nat.pow_lt_pow_right (by omega) h2r
  obtain ⟨a, b_pt, hab, hTab⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard_lt
  obtain ⟨W, hba, hdimW, haff⟩ := C.two_point_affine_restriction t ht_le_s a b_pt
  have hex : ∀ i : Fin s, ∃ (L : W →ₗ[F2] F2) (c : F2),
      i.val < t → ∀ w : W, C.evalGate (a + w.val) i = L w + c := fun i => by
    by_cases hi : i.val < t
    · obtain ⟨L, c, h⟩ := haff i hi; exact ⟨L, c, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose Li ci hLi using hex
  let h : K := b_pt - a
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab_eq : a + h = b_pt := add_sub_cancel a b_pt
  -- `Uall g` and `Wall g` are affine on `a + W` for every gate `g : Fin s`
  let φU : Fin s → (W →ₗ[F2] F2) := fun g =>
    C.Lx g ∘ₗ W.subtype + ∑ i : Fin s, (if i.val < t then C.Lp g i else 0) • Li i
  let cU : Fin s → F2 := fun g =>
    C.Lx g a + (∑ i : Fin s, if i.val < t then C.Lp g i * ci i else 0) + C.Lc g
  let φW : Fin s → (W →ₗ[F2] F2) := fun g =>
    C.Rx g ∘ₗ W.subtype + ∑ i : Fin s, (if i.val < t then C.Rp g i else 0) • Li i
  let cW : Fin s → F2 := fun g =>
    C.Rx g a + (∑ i : Fin s, if i.val < t then C.Rp g i * ci i else 0) + C.Rc g
  have hUall_aff : ∀ (g : Fin s) (u : W), Uall g (a + u.val) = φU g u + cU g := fun g u => by
    dsimp only [Uall, φU, cU]
    rw [map_add]
    have hsum :
        (∑ i : Fin s, if i.val < t then C.Lp g i * C.evalGate (a + u.val) i else 0) =
        (∑ i : Fin s, (if i.val < t then C.Lp g i else 0) * Li i u) +
        (∑ i : Fin s, if i.val < t then C.Lp g i * ci i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [hLi i hi u]; ring
      · simp
    rw [hsum]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hWall_aff : ∀ (g : Fin s) (u : W), Wall g (a + u.val) = φW g u + cW g := fun g u => by
    dsimp only [Wall, φW, cW]
    rw [map_add]
    have hsum :
        (∑ i : Fin s, if i.val < t then C.Rp g i * C.evalGate (a + u.val) i else 0) =
        (∑ i : Fin s, (if i.val < t then C.Rp g i else 0) * Li i u) +
        (∑ i : Fin s, if i.val < t then C.Rp g i * ci i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [hLi i hi u]; ring
      · simp
    rw [hsum]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  -- `Uall (t+b)` and `Wall (t+b)` are `+h`-invariant on `a + W`
  have hU_inv : ∀ (b : Fin r) (w : W),
      Uall ⟨t + b.val, by omega⟩ (a + w.val + h) = Uall ⟨t + b.val, by omega⟩ (a + w.val) := by
    intro b w
    let bg : Fin s := ⟨t + b.val, by omega⟩
    have h0 : Uall bg a = cU bg := by simpa using hUall_aff bg 0
    have hb : Uall bg b_pt = φU bg ⟨h, hba⟩ + cU bg := by
      have := hUall_aff bg ⟨h, hba⟩; rwa [hab_eq] at this
    have hTab_U : Uall bg a = Uall bg b_pt := congrArg (fun p => (p b).1) hTab
    have hφh : φU bg ⟨h, hba⟩ = 0 := by
      have hEq : φU bg ⟨h, hba⟩ + cU bg = cU bg := by rw [← hb, ← hTab_U, h0]
      calc φU bg ⟨h, hba⟩ = (φU bg ⟨h, hba⟩ + cU bg) + cU bg := by rw [add_assoc, f2_add_self, add_zero]
        _ = cU bg + cU bg := by rw [hEq]
        _ = 0 := f2_add_self _
    have hwh : a + w.val + h = a + (w + ⟨h, hba⟩).val := by simp [add_assoc]
    rw [hwh, hUall_aff bg (w + ⟨h, hba⟩), hUall_aff bg w, map_add, hφh, add_zero]
  have hW_inv : ∀ (b : Fin r) (w : W),
      Wall ⟨t + b.val, by omega⟩ (a + w.val + h) = Wall ⟨t + b.val, by omega⟩ (a + w.val) := by
    intro b w
    let bg : Fin s := ⟨t + b.val, by omega⟩
    have h0 : Wall bg a = cW bg := by simpa using hWall_aff bg 0
    have hb : Wall bg b_pt = φW bg ⟨h, hba⟩ + cW bg := by
      have := hWall_aff bg ⟨h, hba⟩; rwa [hab_eq] at this
    have hTab_W : Wall bg a = Wall bg b_pt := congrArg (fun p => (p b).2) hTab
    have hφh : φW bg ⟨h, hba⟩ = 0 := by
      have hEq : φW bg ⟨h, hba⟩ + cW bg = cW bg := by rw [← hb, ← hTab_W, h0]
      calc φW bg ⟨h, hba⟩ = (φW bg ⟨h, hba⟩ + cW bg) + cW bg := by rw [add_assoc, f2_add_self, add_zero]
        _ = cW bg + cW bg := by rw [hEq]
        _ = 0 := f2_add_self _
    have hwh : a + w.val + h = a + (w + ⟨h, hba⟩).val := by simp [add_assoc]
    rw [hwh, hWall_aff bg (w + ⟨h, hba⟩), hWall_aff bg w, map_add, hφh, add_zero]
  -- Every middle gate `t + b` (`t ≤ i < s0`) is `+h`-invariant on `a + W`
  have hB_inv_aux : ∀ (k' : ℕ) (hk' : k' < r) (w : W),
      C.evalGate (a + w.val + h) ⟨t + k', by omega⟩ =
      C.evalGate (a + w.val) ⟨t + k', by omega⟩ := by
    intro k'
    induction k' using Nat.strong_induction_on with
    | h k' ih =>
      intro hk' w
      let b : Fin r := ⟨k', hk'⟩
      let bg : Fin s := ⟨t + k', by omega⟩
      rw [C.evalGate_eq, C.evalGate_eq]
      have hL_split : ∀ x : K, C.evalL x bg =
          Uall bg x + ∑ i : Fin s, if t ≤ i.val then C.Lp bg i * C.evalGate x i else 0 := by
        intro x; unfold AndXorCircuit.evalL; dsimp only [Uall, bg]
        have hpart : (∑ i : Fin s, C.Lp bg i * C.evalGate x i) =
            (∑ i : Fin s, if i.val < t then C.Lp bg i * C.evalGate x i else 0) +
            (∑ i : Fin s, if t ≤ i.val then C.Lp bg i * C.evalGate x i else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hit : i.val < t
          · simp [hit, Nat.not_le_of_lt hit]
          · simp [hit, Nat.le_of_not_lt hit]
        rw [hpart]; ring
      have hR_split : ∀ x : K, C.evalR x bg =
          Wall bg x + ∑ i : Fin s, if t ≤ i.val then C.Rp bg i * C.evalGate x i else 0 := by
        intro x; unfold AndXorCircuit.evalR; dsimp only [Wall, bg]
        have hpart : (∑ i : Fin s, C.Rp bg i * C.evalGate x i) =
            (∑ i : Fin s, if i.val < t then C.Rp bg i * C.evalGate x i else 0) +
            (∑ i : Fin s, if t ≤ i.val then C.Rp bg i * C.evalGate x i else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hit : i.val < t
          · simp [hit, Nat.not_le_of_lt hit]
          · simp [hit, Nat.le_of_not_lt hit]
        rw [hpart]; ring
      rw [hL_split, hL_split, hR_split, hR_split, hU_inv b w, hW_inv b w]
      have hsumL :
          (∑ i : Fin s, if t ≤ i.val then C.Lp bg i * C.evalGate (a + w.val + h) i else 0) =
          (∑ i : Fin s, if t ≤ i.val then C.Lp bg i * C.evalGate (a + w.val) i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hti
        · by_cases hij : i.val < t + k'
          · have hi_eq : i = ⟨t + (i.val - t), by omega⟩ := by ext; simp; omega
            rw [hi_eq, ih (i.val - t) (by omega) (by omega) w]
          · rw [C.hLp bg i (by simp [bg]; omega), zero_mul, zero_mul]
        · rfl
      have hsumR :
          (∑ i : Fin s, if t ≤ i.val then C.Rp bg i * C.evalGate (a + w.val + h) i else 0) =
          (∑ i : Fin s, if t ≤ i.val then C.Rp bg i * C.evalGate (a + w.val) i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hti
        · by_cases hij : i.val < t + k'
          · have hi_eq : i = ⟨t + (i.val - t), by omega⟩ := by ext; simp; omega
            rw [hi_eq, ih (i.val - t) (by omega) (by omega) w]
          · rw [C.hRp bg i (by simp [bg]; omega), zero_mul, zero_mul]
        · rfl
      rw [hsumL, hsumR]
  have hB_inv : ∀ (i : Fin s) (hti : t ≤ i.val) (his0 : i.val < s0) (w : W),
      C.evalGate (a + w.val + h) i = C.evalGate (a + w.val) i := by
    intro i hti his0 w
    have hi_eq : i = ⟨t + (i.val - t), by omega⟩ := by ext; simp; omega
    rw [hi_eq]
    exact hB_inv_aux (i.val - t) (by omega) w
  -- Depth-degree induction: every gate `i` of depth `≤ d` (`d ≥ 1`) is `IsSumOfAffineProducts (2^d)` on `W`!
  rcases hdepth with ⟨depth, hdepth_bounds, hdepth_edge⟩
  have hgate_deg : ∀ d : ℕ, 1 ≤ d → ∀ i : Fin s, depth i ≤ d →
      IsSumOfAffineProducts (2 ^ d) (fun w : W => C.evalGate (a + w.val) i) := by
    intro d
    induction d with
    | zero => intro hd0; omega
    | succ d' ih =>
      intro _ i hdi
      have heval_eq : (fun w : W => C.evalGate (a + w.val) i) =
          fun w : W => C.evalL (a + w.val) i * C.evalR (a + w.val) i :=
        funext fun w => C.evalGate_eq (a + w.val) i
      rw [heval_eq]
      have hpow_add : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [pow_succ]; omega
      rw [hpow_add]
      have h1_le : 1 ≤ 2 ^ d' := Nat.one_le_pow d' 2 (by norm_num)
      have hL_deg : IsSumOfAffineProducts (2 ^ d') (fun w : W => C.evalL (a + w.val) i) := by
        have hfn : (fun w : W => C.evalL (a + w.val) i) =
            fun w : W => ((C.Lx i ∘ₗ W.subtype) w + (C.Lx i a + C.Lc i)) +
              ∑ j : Fin s, C.Lp i j * C.evalGate (a + w.val) j := funext fun w => by
          unfold AndXorCircuit.evalL
          rw [map_add]; simp only [LinearMap.comp_apply, Submodule.coe_subtype]; ring
        rw [hfn]
        refine (IsSumOfAffineProducts.of_affine h1_le _ _).add
          (IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_)
        by_cases hlp : C.Lp i j = 0
        · simpa [hlp] using IsSumOfAffineProducts.of_const (W := W) (2 ^ d') 0
        · have hdj : depth j + 1 ≤ depth i := hdepth_edge i j (Or.inl hlp)
          have hdj_pos : 1 ≤ depth j := (hdepth_bounds j).1
          exact (ih (by omega) j (by omega)).smul_const (C.Lp i j)
      have hR_deg : IsSumOfAffineProducts (2 ^ d') (fun w : W => C.evalR (a + w.val) i) := by
        have hfn : (fun w : W => C.evalR (a + w.val) i) =
            fun w : W => ((C.Rx i ∘ₗ W.subtype) w + (C.Rx i a + C.Rc i)) +
              ∑ j : Fin s, C.Rp i j * C.evalGate (a + w.val) j := funext fun w => by
          unfold AndXorCircuit.evalR
          rw [map_add]; simp only [LinearMap.comp_apply, Submodule.coe_subtype]; ring
        rw [hfn]
        refine (IsSumOfAffineProducts.of_affine h1_le _ _).add
          (IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_)
        by_cases hrp : C.Rp i j = 0
        · simpa [hrp] using IsSumOfAffineProducts.of_const (W := W) (2 ^ d') 0
        · have hdj : depth j + 1 ≤ depth i := hdepth_edge i j (Or.inr hrp)
          have hdj_pos : 1 ≤ depth j := (hdepth_bounds j).1
          exact (ih (by omega) j (by omega)).smul_const (C.Rp i j)
      exact hL_deg.mul hR_deg
  -- Now show `D_h (evalGate _ g)` is `IsSumOfAffineProducts (2 ^ (D - 1))` for EVERY gate `g : Fin s`!
  have h1_le_D : 1 ≤ 2 ^ (D - 1) := Nat.one_le_pow (D - 1) 2 (by norm_num)
  have hgate_diff_deg : ∀ g : Fin s,
      IsSumOfAffineProducts (2 ^ (D - 1)) (fun w : W => C.evalGate (a + w.val + h) g + C.evalGate (a + w.val) g) := by
    intro g
    by_cases hgt : g.val < t
    · -- Bottom gate: affine, so directional derivative is constant!
      have hfn : (fun w : W => C.evalGate (a + w.val + h) g + C.evalGate (a + w.val) g) =
          fun _ : W => Li g ⟨h, hba⟩ := funext fun w => by
        have hwh : a + w.val + h = a + (w + ⟨h, hba⟩).val := by simp [add_assoc]
        rw [hwh, hLi g hgt (w + ⟨h, hba⟩), hLi g hgt w, map_add]
        have h2 : (2 : F2) = 0 := rfl
        ring_nf; simp [h2]
      rw [hfn]; exact IsSumOfAffineProducts.of_const _ _
    · by_cases hgs0 : g.val < s0
      · -- Middle gate: `+h`-invariant, so directional derivative is `0`!
        have hfn : (fun w : W => C.evalGate (a + w.val + h) g + C.evalGate (a + w.val) g) =
            fun _ : W => 0 := funext fun w => by
          rw [hB_inv g (by omega) hgs0 w, f2_add_self]
        rw [hfn]; exact IsSumOfAffineProducts.of_const _ _
      · -- Sink gate `g ≥ s0`: `B_L, B_R` are `+h`-invariant so `B_L * B_R` CANCELS completely!
        let BL : W → F2 := fun w => ∑ i : Fin s, if t ≤ i.val ∧ i.val < s0 then C.Lp g i * C.evalGate (a + w.val) i else 0
        let BR : W → F2 := fun w => ∑ i : Fin s, if t ≤ i.val ∧ i.val < s0 then C.Rp g i * C.evalGate (a + w.val) i else 0
        let dL : F2 := φU g ⟨h, hba⟩
        let dR : F2 := φW g ⟨h, hba⟩
        have hL_eq : ∀ w : W, C.evalL (a + w.val) g = Uall g (a + w.val) + BL w := fun w => by
          unfold AndXorCircuit.evalL; dsimp only [Uall, BL]
          have hpart : (∑ i : Fin s, C.Lp g i * C.evalGate (a + w.val) i) =
              (∑ i : Fin s, if i.val < t then C.Lp g i * C.evalGate (a + w.val) i else 0) +
              (∑ i : Fin s, if t ≤ i.val ∧ i.val < s0 then C.Lp g i * C.evalGate (a + w.val) i else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hit : i.val < t
            · have hnot : ¬(t ≤ i.val ∧ i.val < s0) := by omega
              simp [hit, hnot]
            · by_cases his0 : i.val < s0
              · have hboth : t ≤ i.val ∧ i.val < s0 := ⟨by omega, his0⟩
                simp [hit, hboth]
              · have hnot : ¬(t ≤ i.val ∧ i.val < s0) := by omega
                have h0 : C.Lp g i = 0 := (hsink i (by omega) g).1
                simp [hit, hnot, h0]
          rw [hpart]; ring
        have hR_eq : ∀ w : W, C.evalR (a + w.val) g = Wall g (a + w.val) + BR w := fun w => by
          unfold AndXorCircuit.evalR; dsimp only [Wall, BR]
          have hpart : (∑ i : Fin s, C.Rp g i * C.evalGate (a + w.val) i) =
              (∑ i : Fin s, if i.val < t then C.Rp g i * C.evalGate (a + w.val) i else 0) +
              (∑ i : Fin s, if t ≤ i.val ∧ i.val < s0 then C.Rp g i * C.evalGate (a + w.val) i else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hit : i.val < t
            · have hnot : ¬(t ≤ i.val ∧ i.val < s0) := by omega
              simp [hit, hnot]
            · by_cases his0 : i.val < s0
              · have hboth : t ≤ i.val ∧ i.val < s0 := ⟨by omega, his0⟩
                simp [hit, hboth]
              · have hnot : ¬(t ≤ i.val ∧ i.val < s0) := by omega
                have h0 : C.Rp g i = 0 := (hsink i (by omega) g).2
                simp [hit, hnot, h0]
          rw [hpart]; ring
        have hBL_inv : ∀ w : W, BL (w + ⟨h, hba⟩) = BL w := fun w => by
          dsimp only [BL]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hi
          · have hwh : a + (w + ⟨h, hba⟩).val = a + w.val + h := by simp [add_assoc]
            rw [hwh, hB_inv i hi.1 hi.2 w]
          · rfl
        have hBR_inv : ∀ w : W, BR (w + ⟨h, hba⟩) = BR w := fun w => by
          dsimp only [BR]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hi
          · have hwh : a + (w + ⟨h, hba⟩).val = a + w.val + h := by simp [add_assoc]
            rw [hwh, hB_inv i hi.1 hi.2 w]
          · rfl
        have hdiff_eq : (fun w : W => C.evalGate (a + w.val + h) g + C.evalGate (a + w.val) g) =
            fun w : W => (dL * (φW g w + cW g) + dR * (φU g w + cU g)) +
              (dL * dR + (dL * BR w + dR * BL w)) := funext fun w => by
          have hwh : a + w.val + h = a + (w + ⟨h, hba⟩).val := by simp [add_assoc]
          rw [hwh, C.evalGate_eq, C.evalGate_eq, hL_eq (w + ⟨h, hba⟩), hR_eq (w + ⟨h, hba⟩),
              hL_eq w, hR_eq w, hBL_inv w, hBR_inv w,
              hUall_aff g (w + ⟨h, hba⟩), hWall_aff g (w + ⟨h, hba⟩),
              hUall_aff g w, hWall_aff g w, map_add, map_add]
          dsimp only [dL, dR]
          have h2 : (2 : F2) = 0 := rfl
          ring_nf; simp [h2]
        rw [hdiff_eq]
        have hBL_deg : IsSumOfAffineProducts (2 ^ (D - 1)) BL := by
          refine IsSumOfAffineProducts.finset_sum Finset.univ _ fun i _ => ?_
          by_cases hi : t ≤ i.val ∧ i.val < s0
          · simp only [hi]
            by_cases hlp : C.Lp g i = 0
            · simpa [hlp] using IsSumOfAffineProducts.of_const (W := W) (2 ^ (D - 1)) 0
            · have hdi : depth i + 1 ≤ depth g := hdepth_edge g i (Or.inl hlp)
              have hdg : depth g ≤ D := (hdepth_bounds g).2
              have hdi_pos : 1 ≤ depth i := (hdepth_bounds i).1
              exact (hgate_deg (D - 1) (by omega) i (by omega)).smul_const (C.Lp g i)
          · simp only [hi, ↓reduceIte]; exact IsSumOfAffineProducts.of_const _ 0
        have hBR_deg : IsSumOfAffineProducts (2 ^ (D - 1)) BR := by
          refine IsSumOfAffineProducts.finset_sum Finset.univ _ fun i _ => ?_
          by_cases hi : t ≤ i.val ∧ i.val < s0
          · simp only [hi]
            by_cases hrp : C.Rp g i = 0
            · simpa [hrp] using IsSumOfAffineProducts.of_const (W := W) (2 ^ (D - 1)) 0
            · have hdi : depth i + 1 ≤ depth g := hdepth_edge g i (Or.inr hrp)
              have hdg : depth g ≤ D := (hdepth_bounds g).2
              have hdi_pos : 1 ≤ depth i := (hdepth_bounds i).1
              exact (hgate_deg (D - 1) (by omega) i (by omega)).smul_const (C.Rp g i)
          · simp only [hi, ↓reduceIte]; exact IsSumOfAffineProducts.of_const _ 0
        exact (((IsSumOfAffineProducts.of_affine h1_le_D (φW g) (cW g)).smul_const dL).add
          ((IsSumOfAffineProducts.of_affine h1_le_D (φU g) (cU g)).smul_const dR)).add
          ((IsSumOfAffineProducts.of_const _ (dL * dR)).add
            ((hBR_deg.smul_const dL).add (hBL_deg.smul_const dR)))
  -- Combine into `D_h f|_{a + W}` and contradict `IsDirectionalDegResistant f k (2 ^ (D - 1))`!
  apply hf a W h (by omega) hba hh_ne
  have hrepr : (fun w : W => f (a + w.val + h) + f (a + w.val)) =
      fun w : W => C.Ox h + ∑ i : Fin s, C.Op i * (C.evalGate (a + w.val + h) i + C.evalGate (a + w.val) i) := by
    funext w
    rw [← hcomp, ← hcomp]
    unfold AndXorCircuit.eval
    have hOx : C.Ox (a + w.val + h) + C.Ox (a + w.val) = C.Ox h := by
      rw [map_add, add_comm (C.Ox (a + w.val)) (C.Ox h), add_assoc, f2_add_self, add_zero]
    have hsum : (∑ i : Fin s, C.Op i * C.evalGate (a + w.val + h) i) +
        (∑ i : Fin s, C.Op i * C.evalGate (a + w.val) i) =
        ∑ i : Fin s, C.Op i * (C.evalGate (a + w.val + h) i + C.evalGate (a + w.val) i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    calc (C.Ox (a + w.val + h) + ∑ i, C.Op i * C.evalGate (a + w.val + h) i + C.Oc) +
         (C.Ox (a + w.val) + ∑ i, C.Op i * C.evalGate (a + w.val) i + C.Oc)
        = (C.Ox (a + w.val + h) + C.Ox (a + w.val)) +
          ((∑ i, C.Op i * C.evalGate (a + w.val + h) i) +
           (∑ i, C.Op i * C.evalGate (a + w.val) i)) + (C.Oc + C.Oc) := by ring
      _ = C.Ox h + ∑ i, C.Op i * (C.evalGate (a + w.val + h) i + C.evalGate (a + w.val) i) := by
          rw [hOx, hsum, f2_add_self, add_zero]
  rw [hrepr]
  exact (IsSumOfAffineProducts.of_const _ (C.Ox h)).add
    (IsSumOfAffineProducts.finset_sum Finset.univ _ fun i _ => (hgate_diff_deg i).smul_const (C.Op i))

/-! ### 4.3: Theorem R3.4 — Single Trace Monomial Reaching `3/2 * n - 2*√2 * n^{3/4} - O(√n)` on All Primes `n ≥ 1024` -/

/-- **Theorem R3.4 (Prime-`n` Single-Monomial `3/2 * n - O(n^{3/4})` + Depth-`D` Sink-Gate Bound):**
For **EVERY prime `n ≥ 1024`**, let `r := Nat.sqrt n`, `w := 2 * r + 4`, `T := Nat.sqrt (n / w)`,
and `k_n := n / (T + 1) + T * w + r - 1`. Then for the **SINGLE explicit trace monomial**

  `f_n(x) := Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))`

we have:
1. **Explicit `O(n^{3/4})` Disperser Dimension:** `k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n`,
2. **Directional Degree Resistance:** `IsDirectionalDegResistant f_n k_n (Nat.sqrt n - 1)`,
3. **Arbitrary-Depth Multiplicative Complexity:** for EVERY `{∧, ⊕, 1}`-circuit `C` of size `s`
   computing `f_n`,
     `3 * n ≤ 2 * (s + k_n)`
   (in particular `3 * n ≤ 2 * s + 4 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + 2 * Nat.sqrt n`),
4. **Zero-Penalty Depth-`D` Sink-Gate Bound (Up to Depth `≈ (1/2) log₂ n`):** for EVERY `D ≥ 1`
   with `2 ^ (D - 1) ≤ Nat.sqrt n - 1` and EVERY depth-`≤ D` circuit `C` of size `s` with `q`
   top sink gates computing `f_n`,
     `3 * n + 2 * q ≤ 2 * (s + k_n)`
   — **strictly surpassing `(3 / 2) * n`** whenever `q > k_n`! -/
theorem prime_n_single_monomial_three_halves_minus_n_three_fourths
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : 1024 ≤ n) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    IsDirectionalDegResistant f_n k_n (r - 1) ∧
    (∀ {s : ℕ} (C : AndXorCircuit (GaloisField 2 n) s),
      (∀ x, C.eval x = f_n x) →
      3 * n ≤ 2 * (s + k_n)) ∧
    (∀ {s D q : ℕ} (C : AndXorCircuit (GaloisField 2 n) s),
      1 ≤ D → 2 ^ (D - 1) ≤ r - 1 →
      HasDepthAtMost C D →
      q ≤ s → (∀ i : Fin s, s - q ≤ i.val → C.IsSink i) →
      (∀ x, C.eval x = f_n x) →
      3 * n + 2 * q ≤ 2 * (s + k_n)) := by
  intro r w T k_n f_n
  have hr_ge : 32 ≤ r := by
    have : 32 * 32 ≤ n := by omega
    exact Nat.le_sqrt.mpr this
  have hr_sq_le : r * r ≤ n := Nat.sqrt_le n
  have hn_lt_succ : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
  have hw_pos : 0 < w := by dsimp only [w]; omega
  have hnw_ge9 : 9 ≤ n / w := by
    have h9w : 9 * w ≤ n := by dsimp only [w]; nlinarith
    exact (Nat.le_div_iff_mul_le hw_pos).mpr h9w
  have hT_ge3 : 3 ≤ T := Nat.le_sqrt.mpr (by omega : 3 * 3 ≤ n / w)
  have hT_sq_le : T * T ≤ n / w := Nat.sqrt_le (n / w)
  have hnw_lt_T1 : n / w < (T + 1) * (T + 1) := Nat.lt_succ_sqrt (n / w)
  -- Bound both terms `T * w` and `n / (T + 1)` by `S := Nat.sqrt (n * w)`!
  let S := Nat.sqrt (n * w)
  have hTw_le_S : T * w ≤ S := by
    apply Nat.le_sqrt.mpr
    have h1 : T * T * w ≤ (n / w) * w := Nat.mul_le_mul_right w hT_sq_le
    have h2 : (n / w) * w ≤ n := Nat.div_mul_le_self n w
    nlinarith
  have hnT_le_S : n / (T + 1) ≤ S := by
    apply Nat.le_sqrt.mpr
    have hn_lt_T1w : n < (T + 1) * (T + 1) * w := by
      have hdiv := Nat.div_add_mod n w
      have hmod := Nat.mod_lt n hw_pos
      have hle : n / w + 1 ≤ (T + 1) * (T + 1) := hnw_lt_T1
      nlinarith
    have hmul : (n / (T + 1)) * (T + 1) ≤ n := Nat.div_mul_le_self n (T + 1)
    have hsq : ((n / (T + 1)) * (n / (T + 1))) * ((T + 1) * (T + 1)) ≤ (n * w) * ((T + 1) * (T + 1)) := by
      calc ((n / (T + 1)) * (n / (T + 1))) * ((T + 1) * (T + 1))
          = ((n / (T + 1)) * (T + 1)) * ((n / (T + 1)) * (T + 1)) := by ring
        _ ≤ n * n := Nat.mul_le_mul hmul hmul
        _ ≤ n * ((T + 1) * (T + 1) * w) := Nat.mul_le_mul_left n (le_of_lt hn_lt_T1w)
        _ = (n * w) * ((T + 1) * (T + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hsq (by positivity)
  have hS_sq : S * S ≤ n * w := Nat.sqrt_le (n * w)
  have h4S_le : 4 * S ≤ n + r + 7 := by
    have h16 : (4 * S) * (4 * S) ≤ (n + r + 7) * (n + r + 7) := by
      calc (4 * S) * (4 * S) = 16 * (S * S) := by ring
        _ ≤ 16 * (n * w) := Nat.mul_le_mul_left 16 hS_sq
        _ = n * (32 * r + 64) := by dsimp only [w]; ring
        _ ≤ n * (n + 2 * r + 14) := Nat.mul_le_mul_left n (by nlinarith)
        _ ≤ (n + r + 7) * (n + r + 7) := by nlinarith
    nlinarith
  -- Parameters for `tr_mersenne_isDirectionalDegResistant`
  let k' := n / (T + 1) + T * w + r - 2
  let ℓ := k' - w - 1
  have hk_n_eq : k_n = k' + 1 := by
    have hsub12 : ∀ a : ℕ, 2 ≤ a → a - 1 = (a - 2) + 1 := fun a ha => by omega
    exact hsub12 (n / (T + 1) + T * w + r) (le_trans (by omega : 2 ≤ r) (Nat.le_add_left r _))
  have hTw_ge3w : 3 * w ≤ T * w := Nat.mul_le_mul_right w hT_ge3
  have hk'_ge : 3 * w + r - 2 ≤ k' :=
    Nat.sub_le_sub_right (Nat.add_le_add_right (le_trans hTw_ge3w (Nat.le_add_left _ _)) r) 2
  have hk'_le : k' ≤ 2 * S + r - 2 := by
    change n / (T + 1) + T * w + r - 2 ≤ 2 * S + r - 2
    omega
  have hk_n_bound : k_n ≤ 2 * S + r := by omega
  have hkn : k' < n := by
    have h2k : 2 * k' ≤ n + 3 * r + 3 := by omega
    have h3r : 3 * r + 3 < n := by nlinarith
    omega
  have hℓw : ℓ + w + 1 = k' := by dsimp only [ℓ, w] at *; omega
  have hℓ_lo : r - 2 ≤ ℓ := by dsimp only [ℓ, w] at *; omega
  have hk_ge : 2 * r - 5 ≤ k' := by dsimp only [w] at *; omega
  have hℓ_hi : ℓ ≤ (n - k') + r - 2 := by dsimp only [ℓ, w] at *; omega
  have hT_lt_n : T < n := by
    have h1 : T ≤ n / w := Nat.sqrt_le_self (n / w)
    have h2 : n / w < n := Nat.div_lt_self (by omega) (by dsimp only [w]; omega)
    omega
  have hcop : ∀ m : ℕ, 1 ≤ m → m ≤ T → Nat.Coprime m n := fun m hm1 hmT =>
    (hn_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hOre_ineq : n / (T + 1) + T * max (r - 3) w + (r - 3) < k' := by
    have hmax : max (r - 3) w = w := max_eq_right (by dsimp only [w]; omega)
    rw [hmax]; dsimp only [k']; omega
  have hbridge : n + 2 * r - 1 ≤ 2 * k' + (r - 2) * (w + 2 - r) := by
    have hw_sub : w + 2 - r = r + 6 := by dsimp only [w]; omega
    rw [hw_sub]
    have hr_mul : (r - 2) * (r + 6) + 12 = r * r + 4 * r := by
      zify [show 2 ≤ r by omega]; ring
    have hn_le_sq : n ≤ r * r + 2 * r := by
      have : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
      omega
    have hk'_big : 12 ≤ 2 * k' := by dsimp only [w] at hk'_ge; omega
    omega
  have hres : IsDirectionalDegResistant f_n k_n (r - 1) := by
    rw [hk_n_eq]
    exact tr_mersenne_isDirectionalDegResistant (by omega) (by dsimp only [w]; omega)
      hℓ_lo hℓw hk_ge hkn hℓ_hi (by omega) hcop hOre_ineq hbridge
  have hn0 : n ≠ 0 := by omega
  have hfinrank : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 hn0
  refine ⟨hk_n_bound, hres, ?_, ?_⟩
  · intro s C hcomp
    let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
    have hdisp := hres.to_disperser
    have hlb := C.directional_disperser_mc_lower_bound (by rw [hfinrank]; omega) hdisp hcomp
    rw [hfinrank] at hlb; omega
  · intro s D q C hD h2D hdepth hq hsink hcomp
    let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
    have hres_D : IsDirectionalDegResistant f_n k_n (2 ^ (D - 1)) :=
      fun a W h hdim hh hne hsum => hres a W h hdim hh hne (hsum.mono h2D)
    have hlb := depth_D_sink_gate_mc_lower_bound C hD (by rw [hfinrank]; omega) hres_D hdepth hq hsink hcomp
    rwa [hfinrank] at hlb

/-! ### 4.4: Theorem R3.5 — Constant-Degree Single Monomial Approaching `3/2 * n` for EVERY Integer `n` -/

lemma padIdx_of_le {B P n : ℕ} (hP : 1 ≤ P) (hn : 10 * B + 2 * P ≤ n)
    (i : Fin (((n - 1) / P) * P + 1)) :
    i.val < n := by
  have h1 : ((n - 1) / P) * P ≤ n - 1 := Nat.div_mul_le_self (n - 1) P
  have := i.isLt
  omega

/-- Coprimality window `T := 2 * M + 2` for Theorem R3.5 at margin `1 / M`. -/
def constDegT (M : ℕ) : ℕ := 2 * M + 2
/-- Degree parameter `r := T * (T + 1) + 4 = 4 * M^2 + 10 * M + 10` for Theorem R3.5. -/
def constDegR (M : ℕ) : ℕ := constDegT M * (constDegT M + 1) + 4
/-- Constant algebraic degree `d := r + 1 = 4 * M^2 + 10 * M + 11` for Theorem R3.5. -/
def constDegD (M : ℕ) : ℕ := constDegR M + 1
/-- Additive Ore-margin constant `B := T * (r + 3) + r` for Theorem R3.5. -/
def constDegB (M : ℕ) : ℕ := constDegT M * (constDegR M + 3) + constDegR M
/-- Factorial modulus `P := (2 * M + 2)!` for Theorem R3.5. -/
def constDegP (M : ℕ) : ℕ := Nat.factorial (constDegT M)
/-- Threshold / additive constant `C₀ := 10 * B + 2 * P` for Theorem R3.5. -/
def constDegC0 (M : ℕ) : ℕ := 10 * constDegB M + 2 * constDegP M
/-- Active field degree `n' := ((n - 1) / P) * P + 1 ≤ n` (`n' ≡ 1 (mod P)`) for Theorem R3.5. -/
def constDegN' (M n : ℕ) : ℕ := ((n - 1) / constDegP M) * constDegP M + 1

/-- **Theorem R3.5 (Constant-Degree Single-Monomial Family Approaching `(3/2 - 1/M) * n` for ALL Integers `n`):**
For **EVERY `M ≥ 1`** (so `ε = 1 / M > 0`), set the explicit **constant degree**
`d := constDegD M = 4 * M^2 + 10 * M + 11` and explicit constant `C₀ := constDegC0 M`.
Then for **EVERY integer `n ≥ C₀`** (odd, even, composite, or prime!), there exists an explicit
`n`-variable Boolean function `f_n : (Fin n → F2) → F2` — namely the single constant-degree-`d`
trace monomial `x ↦ Algebra.trace F2 (GaloisField 2 n') (x ^ (2 ^ d - 1))` on the first
`n' := constDegN' M n ≤ n` variables (padded with `< (2*M + 2)!` dummy bits) — such that EVERY
arbitrary-depth `{∧, ⊕, 1}`-circuit `C` of size `s` computing `f_n` satisfies:

  `(3 * M - 2) * n ≤ 2 * M * s + 2 * M * constDegC0 M`

i.e. `s ≥ (3 / 2 - 1 / M) * n - constDegC0 M`!
Moreover, every `f_n` is literally a degree-`d` trace monomial on `n'` coordinates (zero black boxes). -/
theorem const_degree_single_monomial_approaches_three_halves
    {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (hnC₀ : constDegC0 M ≤ n) :
    ∃ (e : GaloisField 2 (constDegN' M n) ≃ₗ[F2] (Fin (constDegN' M n) → F2)),
      ∀ {s : ℕ} (C : AndXorCircuit (Fin n → F2) s),
        (∀ x : Fin n → F2, C.eval x =
          Algebra.trace F2 (GaloisField 2 (constDegN' M n))
            ((e.symm (fun i : Fin (constDegN' M n) =>
              x ⟨i.val, padIdx_of_le (Nat.factorial_pos (constDegT M)) hnC₀ i⟩)) ^
              (2 ^ constDegD M - 1))) →
        (3 * M - 2) * n ≤ 2 * M * s + 2 * M * constDegC0 M := by
  let T := constDegT M
  let r := constDegR M
  let d := constDegD M
  let B := constDegB M
  let P := constDegP M
  let C₀ := constDegC0 M
  let n' := constDegN' M n
  have hT_def : T = 2 * M + 2 := rfl
  have hr_def : r = T * (T + 1) + 4 := rfl
  have hd_def : d = r + 1 := rfl
  have hB_def : B = T * (r + 3) + r := rfl
  have hP_def : P = Nat.factorial T := rfl
  have hC₀_def : C₀ = 10 * B + 2 * P := rfl
  have hn'_def : n' = ((n - 1) / P) * P + 1 := rfl
  have hn_ge : 10 * B + 2 * P ≤ n := hnC₀
  have hT_ge4 : 4 ≤ T := by omega
  have hP_pos : 1 ≤ P := Nat.factorial_pos T
  have hr_ge24 : 24 ≤ r := by
    have : 4 * 5 ≤ T * (T + 1) := Nat.mul_le_mul hT_ge4 (by omega)
    omega
  have hn'_le_n : n' ≤ n := by
    have h1 : ((n - 1) / P) * P ≤ n - 1 := Nat.div_mul_le_self (n - 1) P
    omega
  have hn_lt_n'P : n < n' + P := by
    have hdiv := Nat.div_add_mod (n - 1) P
    rw [mul_comm] at hdiv
    have hmod := Nat.mod_lt (n - 1) hP_pos
    omega
  have hn'_ge_10B : 10 * B ≤ n' := by omega
  have hn'_pos : 1 ≤ n' := by omega
  have hn'0 : n' ≠ 0 := by omega
  -- Coprimality: `n' ≡ 1 (mod T!)` implies `Nat.Coprime m n'` for ALL `1 ≤ m ≤ T`!
  have hcop : ∀ m : ℕ, 1 ≤ m → m ≤ T → Nat.Coprime m n' := by
    intro m hm1 hmT
    have hmP : m ∣ P := Nat.dvd_factorial hm1 hmT
    have hm_mul : m ∣ ((n - 1) / P) * P := dvd_mul_of_dvd_right hmP _
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd1 : Nat.gcd m n' ∣ ((n - 1) / P) * P := dvd_trans (Nat.gcd_dvd_left m n') hm_mul
    have hdvd2 : Nat.gcd m n' ∣ ((n - 1) / P) * P + 1 := hn'_def ▸ Nat.gcd_dvd_right m n'
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hdvd1).mp hdvd2)
  -- Ore + Sliding-Window parameters on `n'`
  let w := n' / (r - 2) + r + 3
  let k' := n' / (T + 1) + T * w + r - 2
  let ℓ := k' - w - 1
  -- Key bound `T * (n' / (r - 2)) ≤ n' / (T + 1)` since `T * (T + 1) ≤ r - 2`!
  have hTw_div : T * (n' / (r - 2)) ≤ n' / (T + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < T + 1)]
    have h1 : (n' / (r - 2)) * (r - 2) ≤ n' := Nat.div_mul_le_self n' (r - 2)
    have h2 : T * (T + 1) ≤ r - 2 := by omega
    calc T * (n' / (r - 2)) * (T + 1) = (n' / (r - 2)) * (T * (T + 1)) := by ring
      _ ≤ (n' / (r - 2)) * (r - 2) := Nat.mul_le_mul_left _ h2
      _ ≤ n' := h1
  have hk'_ub : k' + 1 ≤ 2 * (n' / (T + 1)) + B := by
    have h1 : T * w = T * (n' / (r - 2)) + T * (r + 3) := by dsimp only [w]; ring
    dsimp only [k']; omega
  -- `2 * k' ≤ n'` since `T + 1 ≥ 5` and `10 * B ≤ n'`!
  have h2k'_le_n' : 2 * k' ≤ n' := by
    have h5 : 5 * (n' / (T + 1)) ≤ n' :=
      calc 5 * (n' / (T + 1))
          = (n' / (T + 1)) * 5 := by ring
        _ ≤ (n' / (T + 1)) * (T + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n' := Nat.div_mul_le_self n' (T + 1)
    omega
  have hB_pos : 1 ≤ B := by omega
  have hkn : k' < n' := by omega
  have hw_ge : r - 1 ≤ w := by
    change r - 1 ≤ n' / (r - 2) + r + 3
    exact le_trans (Nat.sub_le r 1) (le_trans (Nat.le_add_left r _) (Nat.le_add_right _ 3))
  have hTw_ge : 4 * w ≤ T * w := Nat.mul_le_mul_right w hT_ge4
  have hk'_ge_4w : 4 * w + r - 2 ≤ k' := by dsimp only [k']; omega
  have hℓw : ℓ + w + 1 = k' := by dsimp only [ℓ]; omega
  have hℓ_lo : r - 2 ≤ ℓ := by dsimp only [ℓ]; omega
  have hk_ge : 2 * r - 5 ≤ k' := by omega
  have hℓ_hi : ℓ ≤ (n' - k') + r - 2 := by dsimp only [ℓ]; omega
  have hOre_ineq : n' / (T + 1) + T * max (r - 3) w + (r - 3) < k' := by
    have hmax : max (r - 3) w = w := max_eq_right (by dsimp only [w]; omega)
    rw [hmax]; dsimp only [k']; omega
  have hbridge : n' + 2 * r - 1 ≤ 2 * k' + (r - 2) * (w + 2 - r) := by
    have hw_sub : w + 2 - r = n' / (r - 2) + 5 := by
      have hq : ∀ a : ℕ, a + r + 3 + 2 - r = a + 5 := fun a => by omega
      exact hq (n' / (r - 2))
    rw [hw_sub]
    have hmul : (r - 2) * (n' / (r - 2) + 5) = (r - 2) * (n' / (r - 2)) + 5 * (r - 2) := by ring
    rw [hmul]
    have hdiv := Nat.div_add_mod n' (r - 2)
    have hmod := Nat.mod_lt n' (by omega : 0 < r - 2)
    have h5r : 5 * (r - 2) = 5 * r - 10 := by omega
    have hr_add : n' + 2 * r - 1 ≤ (r - 2) * (n' / (r - 2)) + 5 * (r - 2) := by omega
    exact le_trans hr_add (Nat.le_add_left _ _)
  have hres : IsDirectionalDegResistant
      (fun x : GaloisField 2 n' => Algebra.trace F2 (GaloisField 2 n') (x ^ (2 ^ d - 1)))
      (k' + 1) (r - 1) :=
    tr_mersenne_isDirectionalDegResistant (by omega) hw_ge hℓ_lo hℓw hk_ge hkn hℓ_hi
      (by omega) hcop hOre_ineq hbridge
  -- Fix `F2`-linear equivalence `e : GaloisField 2 n' ≃ₗ[F2] (Fin n' → F2)`!
  have hfinrank_eq : Module.finrank F2 (GaloisField 2 n') = Module.finrank F2 (Fin n' → F2) := by
    rw [GaloisField.finrank 2 hn'0, Module.finrank_fin_fun]
  let e : GaloisField 2 n' ≃ₗ[F2] (Fin n' → F2) := LinearEquiv.ofFinrankEq _ _ hfinrank_eq
  refine ⟨e, fun {s} C hcomp => ?_⟩
  -- Pull back `C` along zero-padding embedding `ι : GaloisField 2 n' →ₗ[F2] (Fin n → F2)`!
  let pad : (Fin n' → F2) →ₗ[F2] (Fin n → F2) :=
    { toFun := fun v i => if hi : i.val < n' then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v => by funext i; by_cases hi : i.val < n' <;> simp [hi]
      map_smul' := fun c v => by funext i; by_cases hi : i.val < n' <;> simp [hi] }
  let ι : GaloisField 2 n' →ₗ[F2] (Fin n → F2) := pad.comp e.toLinearMap
  let C' : AndXorCircuit (GaloisField 2 n') s := comapCircuit C ι
  have hcomp' : ∀ x : GaloisField 2 n',
      C'.eval x = Algebra.trace F2 (GaloisField 2 n') (x ^ (2 ^ d - 1)) := by
    intro x
    rw [comapCircuit_eval, hcomp (ι x)]
    have hproj : (fun i : Fin n' => ι x ⟨i.val, padIdx_of_le (Nat.factorial_pos (constDegT M)) hnC₀ i⟩) = e x := by
      funext i
      change (if hi : i.val < n' then e x ⟨i.val, hi⟩ else 0) = e x i
      rw [dif_pos i.isLt]
    rw [hproj, e.symm_apply_apply]
  let _instF : Fintype (GaloisField 2 n') := Fintype.ofFinite (GaloisField 2 n')
  have hfinrank : Module.finrank F2 (GaloisField 2 n') = n' := GaloisField.finrank 2 hn'0
  have hlb := C'.directional_disperser_mc_lower_bound (by rw [hfinrank]; omega) hres.to_disperser hcomp'
  rw [hfinrank] at hlb
  -- `hlb : 3 * n' ≤ 2 * (s + (k' + 1))`!
  -- Multiply by `M` and eliminate `k' + 1` via `2 * M * (n' / (2 * M + 3)) ≤ n'`!
  have hMk_ub : M * (k' + 1) ≤ n' + M * B := by
    have h2M_div : 2 * M * (n' / (T + 1)) ≤ n' :=
      calc 2 * M * (n' / (T + 1))
          = (n' / (T + 1)) * (2 * M) := by ring
        _ ≤ (n' / (T + 1)) * (T + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n' := Nat.div_mul_le_self n' (T + 1)
    calc M * (k' + 1)
        ≤ M * (2 * (n' / (T + 1)) + B) := Nat.mul_le_mul_left M hk'_ub
      _ = 2 * M * (n' / (T + 1)) + M * B := by ring
      _ ≤ n' + M * B := Nat.add_le_add_right h2M_div _
  have hmain_n' : (3 * M - 2) * n' ≤ 2 * M * s + 2 * M * B := by
    have hM3 : 3 * M * n' ≤ 2 * M * s + 2 * (M * (k' + 1)) :=
      calc 3 * M * n' = M * (3 * n') := by ring
        _ ≤ M * (2 * (s + (k' + 1))) := Nat.mul_le_mul_left M hlb
        _ = 2 * M * s + 2 * (M * (k' + 1)) := by ring
    have hsub : (3 * M - 2) * n' + 2 * n' = 3 * M * n' := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ 3 * M)]
    linarith
  -- Transfer from `n'` to `n` using `n < n' + P` and `C₀ = 10 * B + 2 * P`!
  have htransfer : (3 * M - 2) * n ≤ (3 * M - 2) * n' + 3 * M * P := by
    have h1 : (3 * M - 2) * n ≤ (3 * M - 2) * (n' + P) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (3 * M - 2) * P ≤ 3 * M * P := Nat.mul_le_mul_right P (Nat.sub_le _ _)
    rw [Nat.mul_add] at h1
    exact le_trans h1 (Nat.add_le_add_left h2 _)
  have hconst : 2 * M * B + 3 * M * P ≤ 2 * M * C₀ := by
    have hMB : 2 * (M * B) ≤ 20 * (M * B) := Nat.mul_le_mul_right _ (by norm_num)
    have hMP : 3 * (M * P) ≤ 4 * (M * P) := Nat.mul_le_mul_right _ (by norm_num)
    have h1 : 2 * M * C₀ = 20 * (M * B) + 4 * (M * P) := by rw [hC₀_def]; ring
    have h2 : 2 * M * B + 3 * M * P = 2 * (M * B) + 3 * (M * P) := by ring
    omega
  change (3 * M - 2) * n ≤ 2 * M * s + 2 * M * C₀
  linarith

end MainOreLowerBounds

end GeneralDegreeTraceOre
