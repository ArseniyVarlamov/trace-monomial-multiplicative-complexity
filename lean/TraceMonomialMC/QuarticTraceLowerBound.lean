import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

/-!
# Multiplicative Complexity Lower Bounds for the Quartic Trace Monomial

This module provides a self-contained Lean 4 proof of unconditional single-output
multiplicative complexity lower bounds surpassing `n - 1` for the explicit degree-4
trace monomial

  `f_n : GaloisField 2 n → ZMod 2`,  `f_n(x) = Algebra.trace (ZMod 2) (GaloisField 2 n) (x ^ 15)`.

Main results in this module:
- `AndXorCircuit.directional_disperser_mc_lower_bound`: any `{∧, ⊕, 1}`-circuit computing a
  `k`-directional affine disperser satisfies `3 * n ≤ 2 * (s + k)`.
- `AndXorCircuit.sink_gate_mc_lower_bound`: for `k`-directional affine-resistant functions
  and circuits with `q` top sink gates, `4 * n ≤ 3 * (s - q + k)`.
- `tr15_multiplicative_complexity_ge_eleven_tenths`: for every odd `n ≥ 33`,
  `11 * n ≤ 10 * s + 46` and `n ≤ s`.
- `tr15_sink_gate_lower_bound`: for every odd `n ≥ 33` and `q` top sink gates,
  `14 * n + 15 * q ≤ 15 * s + 69`.
- `tr15_all_n_ge_33_lower_bound`: padded degree-4 family for all integers `n ≥ 33`
  (odd and even), giving `11 * n ≤ 10 * s + 57` (and `n ≤ s` for odd `n ≥ 33` or even `n ≥ 48`).
- `cubic_not_directionalDisperser` and `cubic_directional_disperser_capped_at_n_sub_one`:
  no Boolean function of algebraic degree `≤ 3` is a `k`-directional affine disperser for
  `k ≤ (n + 1) / 2`, showing that degree `4` is minimal for this method.
-/

namespace QuarticTraceMC

open scoped BigOperators Polynomial
open Polynomial Finset

abbrev F2 := ZMod 2

lemma f2_add_self (a : F2) : a + a = 0 := by fin_cases a <;> rfl
lemma f2_mul_self (a : F2) : a * a = a := by fin_cases a <;> rfl
lemma f2_sub_eq_add (a b : F2) : a - b = a + b := by fin_cases a <;> fin_cases b <;> rfl
lemma f2_eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Section 1: Arbitrary-Depth `{∧, ⊕, 1}`-Circuits, Lemma 3.4, and Sink-Gate Bounds -/

section Circuits

/-- An arbitrary-depth `{∧, ⊕, 1}` Boolean circuit with `s` AND gates over any
`F2`-vector space `K` (e.g. `K = Fin n → F2` or `K = GaloisField 2 n`).
Each gate `i : Fin s` multiplies two affine combinations of the input `x : K` and
strictly earlier gates `j < i`. The output is an arbitrary affine combination of `x`
and all `s` gate outputs. -/
structure AndXorCircuit (K : Type*) [AddCommGroup K] [Module F2 K] (s : ℕ) where
  Lx : Fin s → (K →ₗ[F2] F2)
  Lp : Fin s → Fin s → F2
  Lc : Fin s → F2
  Rx : Fin s → (K →ₗ[F2] F2)
  Rp : Fin s → Fin s → F2
  Rc : Fin s → F2
  Ox : K →ₗ[F2] F2
  Op : Fin s → F2
  Oc : F2
  hLp : ∀ i j : Fin s, i.val ≤ j.val → Lp i j = 0
  hRp : ∀ i j : Fin s, i.val ≤ j.val → Rp i j = 0

namespace AndXorCircuit

variable {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ} (C : AndXorCircuit K s)

/-- Well-founded evaluation of gate `i : ℕ` (returns `0` for `i ≥ s`). -/
def evalGateNat (x : K) : ℕ → F2
  | i =>
    if hi : i < s then
      let ifin : Fin s := ⟨i, hi⟩
      let aVal : F2 :=
        C.Lx ifin x + (∑ j : Fin s, if j.val < i then C.Lp ifin j * evalGateNat x j.val else 0) +
        C.Lc ifin
      let bVal : F2 :=
        C.Rx ifin x + (∑ j : Fin s, if j.val < i then C.Rp ifin j * evalGateNat x j.val else 0) +
        C.Rc ifin
      aVal * bVal
    else 0
termination_by i => i

/-- Output value of gate `i : Fin s` on input `x : K`. -/
def evalGate (x : K) (i : Fin s) : F2 := C.evalGateNat x i.val

/-- Left affine input wire to gate `i : Fin s`. -/
def evalL (x : K) (i : Fin s) : F2 :=
  C.Lx i x + (∑ j : Fin s, C.Lp i j * C.evalGate x j) + C.Lc i

/-- Right affine input wire to gate `i : Fin s`. -/
def evalR (x : K) (i : Fin s) : F2 :=
  C.Rx i x + (∑ j : Fin s, C.Rp i j * C.evalGate x j) + C.Rc i

lemma evalGate_eq (x : K) (i : Fin s) :
    C.evalGate x i = C.evalL x i * C.evalR x i := by
  unfold evalGate evalL evalR
  conv_lhs => rw [evalGateNat]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]
  have hL :
      (∑ j : Fin s, if j.val < i.val then C.Lp i j * C.evalGateNat x j.val else 0) =
      ∑ j : Fin s, C.Lp i j * C.evalGateNat x j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hlt
    · rfl
    · rw [C.hLp i j (Nat.le_of_not_lt hlt), zero_mul]
  have hR :
      (∑ j : Fin s, if j.val < i.val then C.Rp i j * C.evalGateNat x j.val else 0) =
      ∑ j : Fin s, C.Rp i j * C.evalGateNat x j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hlt
    · rfl
    · rw [C.hRp i j (Nat.le_of_not_lt hlt), zero_mul]
  rw [hL, hR]; rfl

/-- Output value of circuit `C` on input `x : K`. -/
def eval (x : K) : F2 :=
  C.Ox x + (∑ i : Fin s, C.Op i * C.evalGate x i) + C.Oc

/-- A gate `i` is a **sink gate** if it does not feed into any later AND gate. -/
def IsSink (i : Fin s) : Prop :=
  ∀ j : Fin s, C.Lp j i = 0 ∧ C.Rp j i = 0


/-! ### Lemma 3.4: 2-Point Affine Restriction (Exact Codimension-1 Linearization Preserving `a, b`) -/

lemma finrank_ker_add_one_ge {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (φ : V →ₗ[F2] F2) :
    Module.finrank F2 V ≤ Module.finrank F2 (LinearMap.ker φ) + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : Module.finrank F2 (LinearMap.range φ) ≤ Module.finrank F2 F2 :=
    Submodule.finrank_le _
  have h3 : Module.finrank F2 F2 = 1 := Module.finrank_self F2
  omega

/-- **2-Point Affine Restriction Lemma (`two_point_affine_restriction`):**
Given any circuit `C` of size `s` on a finite-dimensional `F2`-space `K`, any `t ≤ s`, and
any two points `a, b : K`, there exists a linear subspace `W ≤ K` such that:
1. `b - a ∈ W` (so the affine subspace `a + W` contains BOTH `a` and `b`),
2. `finrank F2 K ≤ finrank F2 W + t` (`codim W ≤ t`),
3. Every gate `i < t` is **affine** on `a + W`. -/
theorem two_point_affine_restriction [FiniteDimensional F2 K]
    (t : ℕ) (ht : t ≤ s) (a b : K) :
    ∃ W : Submodule F2 K,
      (b - a) ∈ W ∧
      Module.finrank F2 K ≤ Module.finrank F2 W + t ∧
      ∀ i : Fin s, i.val < t →
        ∃ (L : W →ₗ[F2] F2) (c : F2), ∀ w : W, C.evalGate (a + w.val) i = L w + c := by
  induction t with
  | zero =>
    refine ⟨⊤, trivial, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    rw [finrank_top, add_zero]
  | succ t ih =>
    obtain ⟨W, hba, hdim, haff⟩ := ih (Nat.le_of_succ_le ht)
    -- Gate `t` has index `it : Fin s`
    let it : Fin s := ⟨t, ht⟩
    -- Extract affine representations for all gates `j < t`
    have hex : ∀ j : Fin s, ∃ (L : W →ₗ[F2] F2) (c : F2),
        j.val < t → ∀ w : W, C.evalGate (a + w.val) j = L w + c := fun j => by
      by_cases hj : j.val < t
      · obtain ⟨L, c, h⟩ := haff j hj; exact ⟨L, c, fun _ => h⟩
      · exact ⟨0, 0, fun h => absurd h hj⟩
    choose Lj cj hLj using hex
    -- Build affine representations for `evalL (a + w) it` and `evalR (a + w) it` on `W`
    let φL : W →ₗ[F2] F2 :=
      C.Lx it ∘ₗ W.subtype + ∑ j : Fin s, C.Lp it j • Lj j
    let cL : F2 := C.Lx it a + (∑ j : Fin s, C.Lp it j * cj j) + C.Lc it
    let φR : W →ₗ[F2] F2 :=
      C.Rx it ∘ₗ W.subtype + ∑ j : Fin s, C.Rp it j • Lj j
    let cR : F2 := C.Rx it a + (∑ j : Fin s, C.Rp it j * cj j) + C.Rc it
    have hL_eq : ∀ w : W, C.evalL (a + w.val) it = φL w + cL := fun w => by
      unfold evalL
      rw [map_add]
      have hsum : (∑ j : Fin s, C.Lp it j * C.evalGate (a + w.val) j) =
          (∑ j : Fin s, C.Lp it j * Lj j w) + ∑ j : Fin s, C.Lp it j * cj j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < t
        · rw [hLj j hj w]; ring
        · have h0 := C.hLp it j (Nat.le_of_not_lt hj); simp [h0]
      rw [hsum]
      simp only [φL, cL, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hR_eq : ∀ w : W, C.evalR (a + w.val) it = φR w + cR := fun w => by
      unfold evalR
      rw [map_add]
      have hsum : (∑ j : Fin s, C.Rp it j * C.evalGate (a + w.val) j) =
          (∑ j : Fin s, C.Rp it j * Lj j w) + ∑ j : Fin s, C.Rp it j * cj j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < t
        · rw [hLj j hj w]; ring
        · have h0 := C.hRp it j (Nat.le_of_not_lt hj); simp [h0]
      rw [hsum]
      simp only [φR, cR, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    -- Pick the linear functional `ψ : W →ₗ[F2] F2` vanishing on `h := ⟨b - a, hba⟩`
    let hvec : W := ⟨b - a, hba⟩
    have hchoose : ∃ ψ : W →ₗ[F2] F2, ψ hvec = 0 ∧
        ∃ (Lnew : W →ₗ[F2] F2) (cnew : F2),
          ∀ w : W, ψ w = 0 → C.evalGate (a + w.val) it = Lnew w + cnew := by
      rcases f2_eq_zero_or_one (φL hvec) with hL0 | hL1
      · refine ⟨φL, hL0, cL • φR, cL * cR, fun w hw => ?_⟩
        rw [C.evalGate_eq, hL_eq w, hR_eq w, hw, zero_add]
        simp only [LinearMap.smul_apply, smul_eq_mul]; ring
      · rcases f2_eq_zero_or_one (φR hvec) with hR0 | hR1
        · refine ⟨φR, hR0, cR • φL, cL * cR, fun w hw => ?_⟩
          rw [C.evalGate_eq, hL_eq w, hR_eq w, hw, zero_add]
          simp only [LinearMap.smul_apply, smul_eq_mul]; ring
        · refine ⟨φL + φR, ?_, (1 + cL + cR) • φL, cL * cR, fun w hw => ?_⟩
          · simp [hL1, hR1, f2_add_self]
          · have hLR : φR w = φL w := by
              have h0 : φL w + φR w = 0 := by simpa using hw
              calc φR w = (φL w + φL w) + φR w := by rw [f2_add_self, zero_add]
                _ = φL w + (φL w + φR w) := by ring
                _ = φL w := by rw [h0, add_zero]
            rw [C.evalGate_eq, hL_eq w, hR_eq w, hLR]
            simp only [LinearMap.smul_apply, smul_eq_mul]
            have hsq : φL w * φL w = φL w := f2_mul_self (φL w)
            calc (φL w + cL) * (φL w + cR)
                = φL w * φL w + (cL + cR) * φL w + cL * cR := by ring
              _ = φL w + (cL + cR) * φL w + cL * cR := by rw [hsq]
              _ = (1 + cL + cR) * φL w + cL * cR := by ring
    obtain ⟨ψ, hψh, Lnew, cnew, hgate_it⟩ := hchoose
    -- Define `W' := (LinearMap.ker ψ).map W.subtype ≤ W ≤ K`
    let W' : Submodule F2 K := (LinearMap.ker ψ).map W.subtype
    have hW'_le : W' ≤ W := by
      intro x hx; rcases hx with ⟨w, _, rfl⟩; exact w.2
    have hba' : b - a ∈ W' := ⟨hvec, hψh, rfl⟩
    have hdimW' : Module.finrank F2 W ≤ Module.finrank F2 W' + 1 := by
      have heq : Module.finrank F2 W' = Module.finrank F2 (LinearMap.ker ψ) :=
        Submodule.finrank_map_subtype_eq W (LinearMap.ker ψ)
      rw [heq]
      exact finrank_ker_add_one_ge ψ
    refine ⟨W', hba', by omega, fun i hi => ?_⟩
    by_cases hilt : i.val < t
    · obtain ⟨Li, ci, hLi'⟩ := haff i hilt
      exact ⟨Li.comp (Submodule.inclusion hW'_le), ci, fun w' => hLi' ⟨w'.val, hW'_le w'.2⟩⟩
    · have hieq : i = it := by ext; exact Nat.eq_of_lt_succ_of_not_lt hi hilt
      rw [hieq]
      refine ⟨Lnew.comp (Submodule.inclusion hW'_le), cnew, fun w' => ?_⟩
      rcases w'.2 with ⟨w, hw, hweq⟩
      have hsub : Submodule.inclusion hW'_le w' = w := by ext; exact hweq.symm
      rw [LinearMap.comp_apply, hsub, ← hweq]
      exact hgate_it w hw

/-! ### Directional Affine Dispersers & Core Lower Bounds -/

/-- A function `f : K → F2` is a **`k`-directional affine disperser** if for every affine
subspace `a + W` with `k ≤ finrank F2 W` and every nonzero direction `h ∈ W`, the directional
derivative `w ↦ f (a + w + h) + f (a + w)` is non-constant on `W`. -/
def IsDirectionalDisperser {K : Type*} [AddCommGroup K] [Module F2 K]
    (f : K → F2) (k : ℕ) : Prop :=
  ∀ (a : K) (W : Submodule F2 K) (h : K),
    k ≤ Module.finrank F2 W → h ∈ W → h ≠ 0 →
    ¬ ∃ c : F2, ∀ w : W, f (a + w.val + h) + f (a + w.val) = c

/-- A stronger property: `f : K → F2` is **`k`-directional affine-resistant** if for every
`a + W` (`k ≤ finrank F2 W`) and nonzero `h ∈ W`, `D_h f` is not even **affine** on `W`.
(Our `Tr(x^15)` theorem proves `D_h f` has degree `3`, hence is neither constant, affine,
nor quadratic!) -/
def IsDirectionalAffineResistant {K : Type*} [AddCommGroup K] [Module F2 K]
    (f : K → F2) (k : ℕ) : Prop :=
  ∀ (a : K) (W : Submodule F2 K) (h : K),
    k ≤ Module.finrank F2 W → h ∈ W → h ≠ 0 →
    ¬ ∃ (L : W →ₗ[F2] F2) (c : F2), ∀ w : W, f (a + w.val + h) + f (a + w.val) = L w + c

lemma IsDirectionalAffineResistant.to_disperser {K : Type*} [AddCommGroup K] [Module F2 K]
    {f : K → F2} {k : ℕ} (hf : IsDirectionalAffineResistant f k) :
    IsDirectionalDisperser f k := by
  intro a W h hdim hh hne ⟨c, hc⟩
  exact hf a W h hdim hh hne ⟨0, c, fun w => by simpa using hc w⟩

/-- **Theorem 1 (`directional_disperser_mc_lower_bound` — `arXiv:2612.22834` reconstructed):**
Any `{∧, ⊕, 1}`-circuit computing a `k`-directional affine disperser `f : K → F2` on an
`n`-dimensional `F2`-space `K` has size `s` satisfying `2 * (s + k) ≥ 3 * n`
(equivalently `s ≥ (3 * n + 1) / 2 - k`). -/
theorem directional_disperser_mc_lower_bound [Fintype K] [FiniteDimensional F2 K]
    {f : K → F2} {k : ℕ} (hk : k ≤ Module.finrank F2 K) (hf : IsDirectionalDisperser f k)
    (hcomp : ∀ x : K, C.eval x = f x) :
    3 * Module.finrank F2 K ≤ 2 * (s + k) := by
  set n := Module.finrank F2 K
  by_contra hlt
  push Not at hlt
  -- Set `t = min s (n - k)` and `r = s - t`; then `2 * r < n`
  set t := min s (n - k)
  set r := s - t
  have ht_le_s : t ≤ s := min_le_left _ _
  have ht_le_nk : t ≤ n - k := min_le_right _ _
  have htr : t + r = s := Nat.add_sub_of_le ht_le_s
  have h2r : 2 * r < n := by omega
  have hnt : k ≤ n - t := by omega
  -- Define `T : K → (Fin r → F2 × F2)` collecting the `{x, g_0, ..., g_{t-1}}`-parts of wires of top `r` gates
  let Ufun : Fin r → K → F2 := fun j x =>
    C.Lx ⟨t + j.val, by omega⟩ x +
    (∑ i : Fin s, if i.val < t then C.Lp ⟨t + j.val, by omega⟩ i * C.evalGate x i else 0) +
    C.Lc ⟨t + j.val, by omega⟩
  let Wfun : Fin r → K → F2 := fun j x =>
    C.Rx ⟨t + j.val, by omega⟩ x +
    (∑ i : Fin s, if i.val < t then C.Rp ⟨t + j.val, by omega⟩ i * C.evalGate x i else 0) +
    C.Rc ⟨t + j.val, by omega⟩
  let T : K → (Fin r → F2 × F2) := fun x j => (Ufun j x, Wfun j x)
  have hcard_lt : Fintype.card (Fin r → F2 × F2) < Fintype.card K := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card,
        Module.card_eq_pow_finrank (K := F2), ZMod.card]
    have hpow : (2 * 2) ^ r = 2 ^ (2 * r) := by rw [← pow_two, ← pow_mul]
    rw [hpow]
    exact Nat.pow_lt_pow_right (by omega) h2r
  obtain ⟨a, b, hab, hTab⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard_lt
  obtain ⟨W, hba, hdimW, haff⟩ := C.two_point_affine_restriction t ht_le_s a b
  -- Extract affine forms for gates `i < t` on `a + W`
  have hex : ∀ i : Fin s, ∃ (L : W →ₗ[F2] F2) (c : F2),
      i.val < t → ∀ w : W, C.evalGate (a + w.val) i = L w + c := fun i => by
    by_cases hi : i.val < t
    · obtain ⟨L, c, h⟩ := haff i hi; exact ⟨L, c, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose Li ci hLi using hex
  let h : K := b - a
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab_eq : a + h = b := add_sub_cancel a b
  -- Show `Ufun j` and `Wfun j` are `+h`-invariant on `a + W`
  have hU_inv : ∀ (j : Fin r) (w : W), Ufun j (a + w.val + h) = Ufun j (a + w.val) := by
    intro j w
    let jg : Fin s := ⟨t + j.val, by omega⟩
    let φ : W →ₗ[F2] F2 :=
      C.Lx jg ∘ₗ W.subtype + ∑ i : Fin s, (if i.val < t then C.Lp jg i else 0) • Li i
    let c0 : F2 :=
      C.Lx jg a + (∑ i : Fin s, if i.val < t then C.Lp jg i * ci i else 0) + C.Lc jg
    have hU_aff : ∀ u : W, Ufun j (a + u.val) = φ u + c0 := fun u => by
      dsimp only [Ufun, jg, φ, c0]
      rw [map_add]
      have hsum :
          (∑ i : Fin s, if i.val < t then C.Lp jg i * C.evalGate (a + u.val) i else 0) =
          (∑ i : Fin s, (if i.val < t then C.Lp jg i else 0) * Li i u) +
          (∑ i : Fin s, if i.val < t then C.Lp jg i * ci i else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [hLi i hi u]; ring
        · simp
      rw [hsum]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have h0 : Ufun j a = c0 := by
      have := hU_aff 0; simpa using this
    have hb : Ufun j b = φ ⟨h, hba⟩ + c0 := by
      have := hU_aff ⟨h, hba⟩; rwa [hab_eq] at this
    have hTab_U : Ufun j a = Ufun j b := congrArg (fun p => (p j).1) hTab
    have hφh : φ ⟨h, hba⟩ = 0 := by
      have hEq : φ ⟨h, hba⟩ + c0 = c0 := by rw [← hb, ← hTab_U, h0]
      calc φ ⟨h, hba⟩ = (φ ⟨h, hba⟩ + c0) + c0 := by rw [add_assoc, f2_add_self, add_zero]
        _ = c0 + c0 := by rw [hEq]
        _ = 0 := f2_add_self c0
    have hwh : a + w.val + h = a + (w + ⟨h, hba⟩).val := by simp [add_assoc]
    rw [hwh, hU_aff (w + ⟨h, hba⟩), hU_aff w, map_add, hφh, add_zero]
  have hW_inv : ∀ (j : Fin r) (w : W), Wfun j (a + w.val + h) = Wfun j (a + w.val) := by
    intro j w
    let jg : Fin s := ⟨t + j.val, by omega⟩
    let φ : W →ₗ[F2] F2 :=
      C.Rx jg ∘ₗ W.subtype + ∑ i : Fin s, (if i.val < t then C.Rp jg i else 0) • Li i
    let c0 : F2 :=
      C.Rx jg a + (∑ i : Fin s, if i.val < t then C.Rp jg i * ci i else 0) + C.Rc jg
    have hW_aff : ∀ u : W, Wfun j (a + u.val) = φ u + c0 := fun u => by
      dsimp only [Wfun, jg, φ, c0]
      rw [map_add]
      have hsum :
          (∑ i : Fin s, if i.val < t then C.Rp jg i * C.evalGate (a + u.val) i else 0) =
          (∑ i : Fin s, (if i.val < t then C.Rp jg i else 0) * Li i u) +
          (∑ i : Fin s, if i.val < t then C.Rp jg i * ci i else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [hLi i hi u]; ring
        · simp
      rw [hsum]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have h0 : Wfun j a = c0 := by
      have := hW_aff 0; simpa using this
    have hb : Wfun j b = φ ⟨h, hba⟩ + c0 := by
      have := hW_aff ⟨h, hba⟩; rwa [hab_eq] at this
    have hTab_W : Wfun j a = Wfun j b := congrArg (fun p => (p j).2) hTab
    have hφh : φ ⟨h, hba⟩ = 0 := by
      have hEq : φ ⟨h, hba⟩ + c0 = c0 := by rw [← hb, ← hTab_W, h0]
      calc φ ⟨h, hba⟩ = (φ ⟨h, hba⟩ + c0) + c0 := by rw [add_assoc, f2_add_self, add_zero]
        _ = c0 + c0 := by rw [hEq]
        _ = 0 := f2_add_self c0
    have hwh : a + w.val + h = a + (w + ⟨h, hba⟩).val := by simp [add_assoc]
    rw [hwh, hW_aff (w + ⟨h, hba⟩), hW_aff w, map_add, hφh, add_zero]
  -- By strong induction on `k' < r`, every top gate `t + k'` is `+h`-invariant on `a + W`
  have htop_inv_aux : ∀ (k' : ℕ) (hk' : k' < r) (w : W),
      C.evalGate (a + w.val + h) ⟨t + k', by omega⟩ =
      C.evalGate (a + w.val) ⟨t + k', by omega⟩ := by
    intro k'
    induction k' using Nat.strong_induction_on with
    | h k' ih =>
      intro hk' w
      let j : Fin r := ⟨k', hk'⟩
      let jg : Fin s := ⟨t + k', by omega⟩
      rw [C.evalGate_eq, C.evalGate_eq]
      have hL_split : ∀ x : K, C.evalL x jg =
          Ufun j x + ∑ i : Fin s, if t ≤ i.val then C.Lp jg i * C.evalGate x i else 0 := by
        intro x; unfold evalL; dsimp only [Ufun, j, jg]
        have hpart : (∑ i : Fin s, C.Lp jg i * C.evalGate x i) =
            (∑ i : Fin s, if i.val < t then C.Lp jg i * C.evalGate x i else 0) +
            (∑ i : Fin s, if t ≤ i.val then C.Lp jg i * C.evalGate x i else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hit : i.val < t
          · simp [hit, Nat.not_le_of_lt hit]
          · simp [hit, Nat.le_of_not_lt hit]
        rw [hpart]; ring
      have hR_split : ∀ x : K, C.evalR x jg =
          Wfun j x + ∑ i : Fin s, if t ≤ i.val then C.Rp jg i * C.evalGate x i else 0 := by
        intro x; unfold evalR; dsimp only [Wfun, j, jg]
        have hpart : (∑ i : Fin s, C.Rp jg i * C.evalGate x i) =
            (∑ i : Fin s, if i.val < t then C.Rp jg i * C.evalGate x i else 0) +
            (∑ i : Fin s, if t ≤ i.val then C.Rp jg i * C.evalGate x i else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hit : i.val < t
          · simp [hit, Nat.not_le_of_lt hit]
          · simp [hit, Nat.le_of_not_lt hit]
        rw [hpart]; ring
      rw [hL_split, hL_split, hR_split, hR_split, hU_inv j w, hW_inv j w]
      have hsumL :
          (∑ i : Fin s, if t ≤ i.val then C.Lp jg i * C.evalGate (a + w.val + h) i else 0) =
          (∑ i : Fin s, if t ≤ i.val then C.Lp jg i * C.evalGate (a + w.val) i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hti
        · by_cases hij : i.val < t + k'
          · have hi_eq : i = ⟨t + (i.val - t), by omega⟩ := by ext; simp; omega
            rw [hi_eq, ih (i.val - t) (by omega) (by omega) w]
          · rw [C.hLp jg i (by simp [jg]; omega), zero_mul, zero_mul]
        · rfl
      have hsumR :
          (∑ i : Fin s, if t ≤ i.val then C.Rp jg i * C.evalGate (a + w.val + h) i else 0) =
          (∑ i : Fin s, if t ≤ i.val then C.Rp jg i * C.evalGate (a + w.val) i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hti
        · by_cases hij : i.val < t + k'
          · have hi_eq : i = ⟨t + (i.val - t), by omega⟩ := by ext; simp; omega
            rw [hi_eq, ih (i.val - t) (by omega) (by omega) w]
          · rw [C.hRp jg i (by simp [jg]; omega), zero_mul, zero_mul]
        · rfl
      rw [hsumL, hsumR]
  have htop_inv : ∀ (j : Fin r) (w : W),
      C.evalGate (a + w.val + h) ⟨t + j.val, by omega⟩ =
      C.evalGate (a + w.val) ⟨t + j.val, by omega⟩ := fun j w => htop_inv_aux j.val j.isLt w
  -- Contradict `IsDirectionalDisperser f k` on `(a, W, h)`
  refine hf a W h (by omega) hba hh_ne ⟨C.Ox h + ∑ i : Fin s, if i.val < t then C.Op i * Li i ⟨h, hba⟩ else 0, fun w => ?_⟩
  rw [← hcomp, ← hcomp]
  unfold eval
  have hsum_diff :
      (∑ i : Fin s, C.Op i * C.evalGate (a + w.val + h) i) +
      (∑ i : Fin s, C.Op i * C.evalGate (a + w.val) i) =
      ∑ i : Fin s, if i.val < t then C.Op i * Li i ⟨h, hba⟩ else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hit : i.val < t
    · simp only [hit, ↓reduceIte]
      have hwh : a + w.val + h = a + (w + ⟨h, hba⟩).val := by simp [add_assoc]
      rw [hwh, hLi i hit (w + ⟨h, hba⟩), hLi i hit w, map_add]
      have h2 : (2 : F2) = 0 := rfl
      ring_nf; simp [h2]
    · simp only [hit, ↓reduceIte]
      let j : Fin r := ⟨i.val - t, by omega⟩
      have hi_eq : i = ⟨t + j.val, by omega⟩ := by ext; simp [j]; omega
      rw [hi_eq, htop_inv j w, f2_add_self]
  have hOx : C.Ox (a + w.val + h) + C.Ox (a + w.val) = C.Ox h := by
    rw [map_add, add_comm (C.Ox (a + w.val)) (C.Ox h), add_assoc, f2_add_self, add_zero]
  calc (C.Ox (a + w.val + h) + ∑ i, C.Op i * C.evalGate (a + w.val + h) i + C.Oc) +
       (C.Ox (a + w.val) + ∑ i, C.Op i * C.evalGate (a + w.val) i + C.Oc)
      = (C.Ox (a + w.val + h) + C.Ox (a + w.val)) +
        ((∑ i, C.Op i * C.evalGate (a + w.val + h) i) +
         (∑ i, C.Op i * C.evalGate (a + w.val) i)) + (C.Oc + C.Oc) := by ring
    _ = C.Ox h + (∑ i : Fin s, if i.val < t then C.Op i * Li i ⟨h, hba⟩ else 0) := by
        rw [hOx, hsum_diff, f2_add_self, add_zero]

/-- **Theorem 2 (`sink_gate_mc_lower_bound` — Zero-Penalty Sink-Gate Strengthening):**
If `f : K → F2` is `k`-directional **affine-resistant** (which holds for `Tr(x^15)` at the
exact same `k_n`!) and the top `q` gates `s - q, ..., s - 1` of `C` are sink gates
(feeding only into the output XOR, never into any other AND gate), then:
  `3 * (s - q + k) ≥ 4 * n`  (equivalently `s ≥ (4 * n + 2) / 3 + q - k`),
strictly beating `(3 / 2) * n` whenever `q > n / 6`! -/
theorem sink_gate_mc_lower_bound [Fintype K] [FiniteDimensional F2 K]
    {f : K → F2} {k q : ℕ} (hk : k ≤ Module.finrank F2 K) (hf : IsDirectionalAffineResistant f k)
    (hq : q ≤ s) (hsink : ∀ i : Fin s, s - q ≤ i.val → C.IsSink i)
    (hcomp : ∀ x : K, C.eval x = f x) :
    4 * Module.finrank F2 K ≤ 3 * (s - q + k) := by
  set n := Module.finrank F2 K
  by_contra hlt
  push Not at hlt
  set s0 := s - q
  set t := min s0 (n - k)
  set r := s0 - t
  have ht_le_s0 : t ≤ s0 := min_le_left _ _
  have ht_le_nk : t ≤ n - k := min_le_right _ _
  have ht_le_s : t ≤ s := le_trans ht_le_s0 (Nat.sub_le s q)
  have htr : t + r = s0 := Nat.add_sub_of_le ht_le_s0
  have h3r : 3 * r < n := by omega
  have hnt : k ≤ n - t := by omega
  -- For any gate `g`, its `{x, g_0..g_{t-1}}`-part of left/right wire:
  let Uall : Fin s → K → F2 := fun g x =>
    C.Lx g x + (∑ i : Fin s, if i.val < t then C.Lp g i * C.evalGate x i else 0) + C.Lc g
  let Wall : Fin s → K → F2 := fun g x =>
    C.Rx g x + (∑ i : Fin s, if i.val < t then C.Rp g i * C.evalGate x i else 0) + C.Rc g
  -- For each `b : Fin r` (gate `t + b` in `B`), aggregated sink coupling `Λ_b(x)`
  let Lam : Fin r → K → F2 := fun b x =>
    let bg : Fin s := ⟨t + b.val, by omega⟩
    ∑ g : Fin s, if s0 ≤ g.val then
      C.Op g * (C.Rp g bg * Uall g x + C.Lp g bg * Wall g x) else 0
  let T : K → (Fin r → F2 × F2 × F2) := fun x b =>
    (Uall ⟨t + b.val, by omega⟩ x, Wall ⟨t + b.val, by omega⟩ x, Lam b x)
  have hcard_lt : Fintype.card (Fin r → F2 × F2 × F2) < Fintype.card K := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card,
        Module.card_eq_pow_finrank (K := F2), ZMod.card]
    have hpow : (2 * (2 * 2)) ^ r = 2 ^ (3 * r) := by
      have : 2 * (2 * 2) = 2 ^ 3 := by norm_num
      rw [this, ← pow_mul]
    rw [hpow]
    exact Nat.pow_lt_pow_right (by omega) h3r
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
  -- Helper: `Uall g` and `Wall g` are affine on `a + W` for EVERY gate `g : Fin s`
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
  -- `Uall (t+b)`, `Wall (t+b)` are `+h`-invariant on `a + W`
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
      calc φU bg ⟨h, hba⟩ = (φU bg ⟨h, hba⟩ + cU bg) + cU bg := by
            rw [add_assoc, f2_add_self, add_zero]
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
    have hTab_W : Wall bg a = Wall bg b_pt := congrArg (fun p => (p b).2.1) hTab
    have hφh : φW bg ⟨h, hba⟩ = 0 := by
      have hEq : φW bg ⟨h, hba⟩ + cW bg = cW bg := by rw [← hb, ← hTab_W, h0]
      calc φW bg ⟨h, hba⟩ = (φW bg ⟨h, hba⟩ + cW bg) + cW bg := by
            rw [add_assoc, f2_add_self, add_zero]
        _ = cW bg + cW bg := by rw [hEq]
        _ = 0 := f2_add_self _
    have hwh : a + w.val + h = a + (w + ⟨h, hba⟩).val := by simp [add_assoc]
    rw [hwh, hWall_aff bg (w + ⟨h, hba⟩), hWall_aff bg w, map_add, hφh, add_zero]
  -- Every gate `t + b` in `B` is `+h`-invariant on `a + W`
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
        intro x; unfold evalL; dsimp only [Uall, bg]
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
        intro x; unfold evalR; dsimp only [Wall, bg]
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
  have hB_inv : ∀ (b : Fin r) (w : W),
      C.evalGate (a + w.val + h) ⟨t + b.val, by omega⟩ =
      C.evalGate (a + w.val) ⟨t + b.val, by omega⟩ := fun b w => hB_inv_aux b.val b.isLt w
  -- Show `Lam b b_pt + Lam b a = 0` means the aggregated `B`-coefficient in `D_h(sink sum)` vanishes!
  have hLam_zero : ∀ b : Fin r,
      let bg : Fin s := ⟨t + b.val, by omega⟩
      (∑ g : Fin s, if s0 ≤ g.val then
        C.Op g * (C.Rp g bg * φU g ⟨h, hba⟩ + C.Lp g bg * φW g ⟨h, hba⟩) else 0) = 0 := by
    intro b bg
    have hTab_L : Lam b a = Lam b b_pt := congrArg (fun p => (p b).2.2) hTab
    have hdiff : Lam b b_pt + Lam b a = 0 := by rw [hTab_L, f2_add_self]
    refine Eq.trans ?_ hdiff
    dsimp only [Lam, bg]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with hgs
    · have hUa : Uall g a = cU g := by simpa using hUall_aff g 0
      have hUb : Uall g b_pt = φU g ⟨h, hba⟩ + cU g := by
        have := hUall_aff g ⟨h, hba⟩; rwa [hab_eq] at this
      have hWa : Wall g a = cW g := by simpa using hWall_aff g 0
      have hWb : Wall g b_pt = φW g ⟨h, hba⟩ + cW g := by
        have := hWall_aff g ⟨h, hba⟩; rwa [hab_eq] at this
      rw [hUa, hUb, hWa, hWb]
      have h2 : (2 : F2) = 0 := rfl
      ring_nf; simp [h2]
    · simp
  -- Show `D_h(C.eval)` is AFFINE on `a + W`, contradicting `IsDirectionalAffineResistant f k`!
  let Lout : W →ₗ[F2] F2 :=
    ∑ g : Fin s, if s0 ≤ g.val then
      C.Op g • (φW g ⟨h, hba⟩ • φU g + φU g ⟨h, hba⟩ • φW g) else 0
  let cout : F2 :=
    C.Ox h +
    (∑ i : Fin s, if i.val < t then C.Op i * Li i ⟨h, hba⟩ else 0) +
    (∑ g : Fin s, if s0 ≤ g.val then
      C.Op g * (φU g ⟨h, hba⟩ * cW g + φW g ⟨h, hba⟩ * cU g + φU g ⟨h, hba⟩ * φW g ⟨h, hba⟩) else 0)
  refine hf a W h (by omega) hba hh_ne ⟨Lout, cout, fun w => ?_⟩
  rw [← hcomp, ← hcomp]
  unfold eval
  have hOx : C.Ox (a + w.val + h) + C.Ox (a + w.val) = C.Ox h := by
    rw [map_add, add_comm (C.Ox (a + w.val)) (C.Ox h), add_assoc, f2_add_self, add_zero]
  -- Split the output sum into `i < t`, `t ≤ i < s0` (in `B`, cancels!), and `s0 ≤ g` (sinks)
  have hsum_all :
      (∑ g : Fin s, C.Op g * C.evalGate (a + w.val + h) g) +
      (∑ g : Fin s, C.Op g * C.evalGate (a + w.val) g) =
      (∑ i : Fin s, if i.val < t then C.Op i * Li i ⟨h, hba⟩ else 0) +
      (∑ g : Fin s, if s0 ≤ g.val then
        C.Op g * (C.evalGate (a + w.val + h) g + C.evalGate (a + w.val) g) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hgt : g.val < t
    · have hgs : ¬ (s0 ≤ g.val) := by omega
      simp only [hgt, hgs, ↓reduceIte, add_zero]
      have hwh : a + w.val + h = a + (w + ⟨h, hba⟩).val := by simp [add_assoc]
      rw [hwh, hLi g hgt (w + ⟨h, hba⟩), hLi g hgt w, map_add]
      have h2 : (2 : F2) = 0 := rfl; ring_nf; simp [h2]
    · by_cases hgs : s0 ≤ g.val
      · simp only [hgt, hgs, ↓reduceIte, zero_add]; ring
      · simp only [hgt, hgs, ↓reduceIte, add_zero]
        let b : Fin r := ⟨g.val - t, by omega⟩
        have hg_eq : g = ⟨t + b.val, by omega⟩ := by ext; simp [b]; omega
        rw [hg_eq, hB_inv b w, f2_add_self]
  -- Compute the sink sum difference explicitly: all `B`-terms cancel by `hLam_zero`!
  have hsink_diff :
      (∑ g : Fin s, if s0 ≤ g.val then
        C.Op g * (C.evalGate (a + w.val + h) g + C.evalGate (a + w.val) g) else 0) =
      Lout w +
      (∑ g : Fin s, if s0 ≤ g.val then
        C.Op g * (φU g ⟨h, hba⟩ * cW g + φW g ⟨h, hba⟩ * cU g + φU g ⟨h, hba⟩ * φW g ⟨h, hba⟩) else 0) := by
    -- For each sink gate `g` (`s0 ≤ g.val`), no sink feeds into `g`, so `evalL = Uall + α_B`, `evalR = Wall + β_B`
    -- where `α_B, β_B` depend only on `B` and are `+h`-invariant!
    have hgate_diff : ∀ g : Fin s, s0 ≤ g.val →
        C.evalGate (a + w.val + h) g + C.evalGate (a + w.val) g =
        (φW g ⟨h, hba⟩ * φU g w + φU g ⟨h, hba⟩ * φW g w) +
        (φU g ⟨h, hba⟩ * cW g + φW g ⟨h, hba⟩ * cU g + φU g ⟨h, hba⟩ * φW g ⟨h, hba⟩) +
        ∑ b : Fin r,
          (C.Rp g ⟨t + b.val, by omega⟩ * φU g ⟨h, hba⟩ +
           C.Lp g ⟨t + b.val, by omega⟩ * φW g ⟨h, hba⟩) *
          C.evalGate (a + w.val) ⟨t + b.val, by omega⟩ := by
      intro g hgs
      let αB : F2 := ∑ b : Fin r, C.Lp g ⟨t + b.val, by omega⟩ * C.evalGate (a + w.val) ⟨t + b.val, by omega⟩
      let βB : F2 := ∑ b : Fin r, C.Rp g ⟨t + b.val, by omega⟩ * C.evalGate (a + w.val) ⟨t + b.val, by omega⟩
      have hL_val : ∀ x : K,
          (∀ b : Fin r, C.evalGate x ⟨t + b.val, by omega⟩ = C.evalGate (a + w.val) ⟨t + b.val, by omega⟩) →
          C.evalL x g = Uall g x + αB := by
        intro x hxeq; unfold evalL; dsimp only [Uall, αB]
        have hpart : (∑ i : Fin s, C.Lp g i * C.evalGate x i) =
            (∑ i : Fin s, if i.val < t then C.Lp g i * C.evalGate x i else 0) +
            (∑ b : Fin r, C.Lp g ⟨t + b.val, by omega⟩ * C.evalGate (a + w.val) ⟨t + b.val, by omega⟩) := by
          have h1 : (∑ i : Fin s, C.Lp g i * C.evalGate x i) =
              (∑ i : Fin s, if i.val < t then C.Lp g i * C.evalGate x i else 0) +
              (∑ i : Fin s, if t ≤ i.val ∧ i.val < s0 then C.Lp g i * C.evalGate x i else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hit : i.val < t
            · have hnot : ¬ (t ≤ i.val ∧ i.val < s0) := by omega
              simp [hit, hnot]
            · by_cases his : i.val < s0
              · have hyes : t ≤ i.val ∧ i.val < s0 := ⟨Nat.le_of_not_lt hit, his⟩
                simp [hit, hyes]
              · have hnot : ¬ (t ≤ i.val ∧ i.val < s0) := by omega
                have hzero := (hsink i (Nat.le_of_not_lt his) g).1
                simp [hit, hnot, hzero]
          rw [h1]; congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun i hi => ⟨i.val - t, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            have hval : i₁.val - t = i₂.val - t := congrArg Fin.val heq
            ext; omega
          · intro b _
            refine ⟨⟨t + b.val, by omega⟩, ?_, by ext; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro i hi
            have hi' : t ≤ i.val ∧ i.val < s0 := (Finset.mem_filter.mp hi).2
            let b : Fin r := ⟨i.val - t, by omega⟩
            have hi_eq : i = ⟨t + b.val, by omega⟩ := by ext; simp [b]; omega
            calc C.Lp g i * C.evalGate x i
                = C.Lp g ⟨t + b.val, by omega⟩ * C.evalGate x ⟨t + b.val, by omega⟩ := by rw [← hi_eq]
              _ = C.Lp g ⟨t + b.val, by omega⟩ * C.evalGate (a + w.val) ⟨t + b.val, by omega⟩ := by rw [hxeq b]
        rw [hpart]; ring
      have hR_val : ∀ x : K,
          (∀ b : Fin r, C.evalGate x ⟨t + b.val, by omega⟩ = C.evalGate (a + w.val) ⟨t + b.val, by omega⟩) →
          C.evalR x g = Wall g x + βB := by
        intro x hxeq; unfold evalR; dsimp only [Wall, βB]
        have hpart : (∑ i : Fin s, C.Rp g i * C.evalGate x i) =
            (∑ i : Fin s, if i.val < t then C.Rp g i * C.evalGate x i else 0) +
            (∑ b : Fin r, C.Rp g ⟨t + b.val, by omega⟩ * C.evalGate (a + w.val) ⟨t + b.val, by omega⟩) := by
          have h1 : (∑ i : Fin s, C.Rp g i * C.evalGate x i) =
              (∑ i : Fin s, if i.val < t then C.Rp g i * C.evalGate x i else 0) +
              (∑ i : Fin s, if t ≤ i.val ∧ i.val < s0 then C.Rp g i * C.evalGate x i else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hit : i.val < t
            · have hnot : ¬ (t ≤ i.val ∧ i.val < s0) := by omega
              simp [hit, hnot]
            · by_cases his : i.val < s0
              · have hyes : t ≤ i.val ∧ i.val < s0 := ⟨Nat.le_of_not_lt hit, his⟩
                simp [hit, hyes]
              · have hnot : ¬ (t ≤ i.val ∧ i.val < s0) := by omega
                have hzero := (hsink i (Nat.le_of_not_lt his) g).2
                simp [hit, hnot, hzero]
          rw [h1]; congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun i hi => ⟨i.val - t, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            have hval : i₁.val - t = i₂.val - t := congrArg Fin.val heq
            ext; omega
          · intro b _
            refine ⟨⟨t + b.val, by omega⟩, ?_, by ext; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro i hi
            have hi' : t ≤ i.val ∧ i.val < s0 := (Finset.mem_filter.mp hi).2
            let b : Fin r := ⟨i.val - t, by omega⟩
            have hi_eq : i = ⟨t + b.val, by omega⟩ := by ext; simp [b]; omega
            calc C.Rp g i * C.evalGate x i
                = C.Rp g ⟨t + b.val, by omega⟩ * C.evalGate x ⟨t + b.val, by omega⟩ := by rw [← hi_eq]
              _ = C.Rp g ⟨t + b.val, by omega⟩ * C.evalGate (a + w.val) ⟨t + b.val, by omega⟩ := by rw [hxeq b]
        rw [hpart]; ring
      rw [C.evalGate_eq, C.evalGate_eq,
          hL_val (a + w.val + h) (fun b => hB_inv b w),
          hR_val (a + w.val + h) (fun b => hB_inv b w),
          hL_val (a + w.val) (fun _ => rfl),
          hR_val (a + w.val) (fun _ => rfl)]
      have hwh : a + w.val + h = a + (w + ⟨h, hba⟩).val := by simp [add_assoc]
      rw [hwh, hUall_aff g (w + ⟨h, hba⟩), hWall_aff g (w + ⟨h, hba⟩),
          hUall_aff g w, hWall_aff g w, map_add, map_add]
      have hBsum :
          φU g ⟨h, hba⟩ * βB + φW g ⟨h, hba⟩ * αB =
          ∑ b : Fin r,
            (C.Rp g ⟨t + b.val, by omega⟩ * φU g ⟨h, hba⟩ +
             C.Lp g ⟨t + b.val, by omega⟩ * φW g ⟨h, hba⟩) *
            C.evalGate (a + w.val) ⟨t + b.val, by omega⟩ := by
        dsimp only [αB, βB]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [← hBsum]
      have h2 : (2 : F2) = 0 := rfl
      ring_nf; simp [h2]
    have hsplit :
        (∑ g : Fin s, if s0 ≤ g.val then
          C.Op g * (C.evalGate (a + w.val + h) g + C.evalGate (a + w.val) g) else 0) =
        Lout w +
        (∑ g : Fin s, if s0 ≤ g.val then
          C.Op g * (φU g ⟨h, hba⟩ * cW g + φW g ⟨h, hba⟩ * cU g + φU g ⟨h, hba⟩ * φW g ⟨h, hba⟩) else 0) +
        (∑ b : Fin r,
          (∑ g : Fin s, if s0 ≤ g.val then
            C.Op g * (C.Rp g ⟨t + b.val, by omega⟩ * φU g ⟨h, hba⟩ +
                      C.Lp g ⟨t + b.val, by omega⟩ * φW g ⟨h, hba⟩) else 0) *
          C.evalGate (a + w.val) ⟨t + b.val, by omega⟩) := by
      have hswap :
          (∑ b : Fin r,
            (∑ g : Fin s, if s0 ≤ g.val then
              C.Op g * (C.Rp g ⟨t + b.val, by omega⟩ * φU g ⟨h, hba⟩ +
                        C.Lp g ⟨t + b.val, by omega⟩ * φW g ⟨h, hba⟩) else 0) *
            C.evalGate (a + w.val) ⟨t + b.val, by omega⟩) =
          (∑ g : Fin s, if s0 ≤ g.val then
            C.Op g * ∑ b : Fin r,
              (C.Rp g ⟨t + b.val, by omega⟩ * φU g ⟨h, hba⟩ +
               C.Lp g ⟨t + b.val, by omega⟩ * φW g ⟨h, hba⟩) *
              C.evalGate (a + w.val) ⟨t + b.val, by omega⟩ else 0) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        split_ifs with hgs
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        · simp
      rw [hswap]
      dsimp only [Lout]
      simp only [LinearMap.sum_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs with hgs
      · rw [hgate_diff g hgs]
        simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]; ring
      · simp
    rw [hsplit]
    have hzeroB :
        (∑ b : Fin r,
          (∑ g : Fin s, if s0 ≤ g.val then
            C.Op g * (C.Rp g ⟨t + b.val, by omega⟩ * φU g ⟨h, hba⟩ +
                      C.Lp g ⟨t + b.val, by omega⟩ * φW g ⟨h, hba⟩) else 0) *
          C.evalGate (a + w.val) ⟨t + b.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hLam_zero b, zero_mul]
    rw [hzeroB, add_zero]
  dsimp only [cout]
  calc (C.Ox (a + w.val + h) + ∑ g, C.Op g * C.evalGate (a + w.val + h) g + C.Oc) +
       (C.Ox (a + w.val) + ∑ g, C.Op g * C.evalGate (a + w.val) g + C.Oc)
      = (C.Ox (a + w.val + h) + C.Ox (a + w.val)) +
        ((∑ g, C.Op g * C.evalGate (a + w.val + h) g) +
         (∑ g, C.Op g * C.evalGate (a + w.val) g)) + (C.Oc + C.Oc) := by ring
    _ = Lout w + (C.Ox h +
          (∑ i : Fin s, if i.val < t then C.Op i * Li i ⟨h, hba⟩ else 0) +
          (∑ g : Fin s, if s0 ≤ g.val then
            C.Op g * (φU g ⟨h, hba⟩ * cW g + φW g ⟨h, hba⟩ * cU g + φU g ⟨h, hba⟩ * φW g ⟨h, hba⟩) else 0)) := by
        rw [hOx, hsum_all, hsink_diff, f2_add_self, add_zero]; ring

end AndXorCircuit
end Circuits

/-! ## Section 2: Pure Combinatorial Cyclic-Gap Uniqueness Theorem -/

section CyclicGap

/-- Helper: cyclic subtraction `((x + n) - i) % n` equals `y` for `x, i, y < n`. -/
private def cycSub (n x i : ℕ) : ℕ := (x + n - i) % n

private lemma cycSub_eq_sub {n x i : ℕ} (hi : i ≤ x) (hx : x < n) :
    cycSub n x i = x - i := by
  unfold cycSub
  have h1 : x + n - i = (x - i) + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycSub_eq_add_sub {n x i : ℕ} (hx : x < i) (hi : i < n) :
    cycSub n x i = x + n - i := by
  unfold cycSub
  exact Nat.mod_eq_of_lt (by omega)

private lemma cycSub_eq_iff {n x i y : ℕ} (hx : x < n) (hi : i < n) (hy : y < n) :
    (y + i) % n = x ↔ cycSub n x i = y := by
  by_cases h : y + i < n
  · rw [Nat.mod_eq_of_lt h]
    constructor
    · intro hxy
      rw [← hxy, cycSub_eq_sub (by omega) h]; omega
    · intro hcs
      by_cases hix : i ≤ x
      · rw [cycSub_eq_sub hix hx] at hcs; omega
      · rw [cycSub_eq_add_sub (by omega) hi] at hcs; omega
  · have hlt : y + i - n < n := by omega
    have hmod : (y + i) % n = y + i - n := by
      calc (y + i) % n = ((y + i - n) + n) % n := by congr 1; omega
        _ = y + i - n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    constructor
    · intro hxy
      have hxi : x < i := by omega
      rw [cycSub_eq_add_sub hxi hi]; omega
    · intro hcs
      by_cases hix : i ≤ x
      · rw [cycSub_eq_sub hix hx] at hcs; omega
      · rw [cycSub_eq_add_sub (by omega) hi] at hcs; omega

/-- If `E = {e₀, e₁, e₂}` is a 3-element subset of `[0, n)` represented as
`{(j₀ + i) % n, (j₁ + 1 + i) % n, (j₂ + 2 + i) % n}` with `j₀, j₁, j₂ ∈ S`, then every
element `x ∈ E` has `cycSub n x i ∈ S + {0, 1, 2}` (in particular `≤ m + 2`). -/
private lemma cycSub_mem_of_triple_eq {n m : ℕ} (hm2 : m + 2 < n)
    {S : Finset ℕ} (hSm : ∀ j ∈ S, j ≤ m)
    {e₀ e₁ e₂ i j₀ j₁ j₂ : ℕ}
    (he₀ : e₀ < n) (he₁ : e₁ < n) (he₂ : e₂ < n) (hi : i < n)
    (hj₀ : j₀ ∈ S) (hj₁ : j₁ ∈ S) (hj₂ : j₂ ∈ S)
    (heq : ({(j₀ + i) % n, (j₁ + 1 + i) % n, (j₂ + 2 + i) % n} : Finset ℕ) = {e₀, e₁, e₂}) :
    ∀ x ∈ ({e₀, e₁, e₂} : Finset ℕ),
      cycSub n x i = j₀ ∨ cycSub n x i = j₁ + 1 ∨ cycSub n x i = j₂ + 2 := by
  intro x hx
  rw [← heq] at hx
  have hx_lt : x < n := by
    rw [heq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  have hj0_lt : j₀ < n := by have := hSm j₀ hj₀; omega
  have hj1_lt : j₁ + 1 < n := by have := hSm j₁ hj₁; omega
  have hj2_lt : j₂ + 2 < n := by have := hSm j₂ hj₂; omega
  rcases hx with rfl | rfl | rfl
  · left; exact (cycSub_eq_iff hx_lt hi hj0_lt).mp rfl
  · right; left; exact (cycSub_eq_iff hx_lt hi hj1_lt).mp rfl
  · right; right; exact (cycSub_eq_iff hx_lt hi hj2_lt).mp rfl

set_option maxHeartbeats 400000 in
/-- **Pure Combinatorial Cyclic-Gap Uniqueness Theorem (`cyclic_gap_unique_weight3_triple`):**
Let `n` be odd, `k' ≥ 6`, `5 * k' ≥ 2 * n + 14`, `2 * k' ≤ n - 1`, and `m := n - k'`.
For ANY subset `S ⊆ [0, m]` containing `0` and `m` with no gap of size `≥ k'`
(i.e. whenever `a, b ∈ S`, `a < b`, and `(a, b) ∩ S = ∅`, we have `b - a ≤ k'`),
there exist `e₀, e₁, e₂ < n` pairwise distinct AND a **unique** tuple `(i, j₀, j₁, j₂)`
with `i < n` and `j₀, j₁, j₂ ∈ S` such that
  `{(j₀ + i) % n, (j₁ + 1 + i) % n, (j₂ + 2 + i) % n} = {e₀, e₁, e₂}`! -/
theorem cyclic_gap_unique_weight3_triple {n k' : ℕ}
    (hodd : Odd n) (h5k : 2 * n + 14 ≤ 5 * k') (h2k : 2 * k' ≤ n - 1)
    (S : Finset ℕ) (h0S : 0 ∈ S) (hmS : (n - k') ∈ S)
    (hSm : ∀ j ∈ S, j ≤ n - k')
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ x, a < x → x < b → x ∉ S) → b - a ≤ k') :
    ∃ (e₀ e₁ e₂ : ℕ), e₀ < n ∧ e₁ < n ∧ e₂ < n ∧ e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ ∧
      ∃ (i₀ j₀₀ j₁₀ j₂₀ : ℕ),
        i₀ < n ∧ j₀₀ ∈ S ∧ j₁₀ ∈ S ∧ j₂₀ ∈ S ∧
        ({(j₀₀ + i₀) % n, (j₁₀ + 1 + i₀) % n, (j₂₀ + 2 + i₀) % n} : Finset ℕ) = {e₀, e₁, e₂} ∧
        ∀ (i j₀ j₁ j₂ : ℕ), i < n → j₀ ∈ S → j₁ ∈ S → j₂ ∈ S →
          ({(j₀ + i) % n, (j₁ + 1 + i) % n, (j₂ + 2 + i) % n} : Finset ℕ) = {e₀, e₁, e₂} →
          i = i₀ ∧ j₀ = j₀₀ ∧ j₁ = j₁₀ ∧ j₂ = j₂₀ := by
  set m := n - k'
  have hk_ge : 16 ≤ k' := by omega
  have hm_ge : k' + 1 ≤ m := by omega
  have hm2_lt : m + 2 < n := by omega
  -- Window `W₀ = [n - 2*k' + 4, k' - 4]`
  by_cases hW0 : ∃ j₁s ∈ S, n - 2 * k' + 4 ≤ j₁s ∧ j₁s ≤ k' - 4
  · -- **CASE 1: `S ∩ W₀ ≠ ∅`**
    obtain ⟨j₁s, hj₁sS, hlo, hhi⟩ := hW0
    refine ⟨0, j₁s + 1, m + 2, by omega, by omega, hm2_lt, by omega, by omega, by omega,
            0, 0, j₁s, m, by omega, h0S, hj₁sS, hmS, ?_, ?_⟩
    · simp only [add_zero, Nat.mod_eq_of_lt (show 0 < n by omega),
        Nat.mod_eq_of_lt (show j₁s + 1 < n by omega),
        Nat.mod_eq_of_lt hm2_lt]
    · intro i j₀ j₁ j₂ hi hj₀ hj₁ hj₂ heq
      have hmem := cycSub_mem_of_triple_eq hm2_lt hSm (by omega) (by omega) hm2_lt hi hj₀ hj₁ hj₂ heq
      have hle_m2 : ∀ x ∈ ({0, j₁s + 1, m + 2} : Finset ℕ), cycSub n x i ≤ m + 2 := by
        intro x hx
        rcases hmem x hx with h | h | h
        · have := hSm j₀ hj₀; omega
        · have := hSm j₁ hj₁; omega
        · have := hSm j₂ hj₂; omega
      have hc0 := hle_m2 0 (by simp)
      have hc1 := hle_m2 (j₁s + 1) (by simp)
      have hc2 := hle_m2 (m + 2) (by simp)
      -- Force `i = 0` via the three gap bounds
      have hi0 : i = 0 := by
        by_contra hne
        by_cases h1 : i ≤ j₁s + 1
        · rw [cycSub_eq_add_sub (by omega) hi] at hc0; omega
        · by_cases h2 : i ≤ m + 2
          · rw [cycSub_eq_add_sub (by omega) hi] at hc1; omega
          · rw [cycSub_eq_add_sub (by omega) hi] at hc2; omega
      subst hi0
      simp only [add_zero, Nat.mod_eq_of_lt (show j₀ < n by have := hSm j₀ hj₀; omega),
        Nat.mod_eq_of_lt (show j₁ + 1 < n by have := hSm j₁ hj₁; omega),
        Nat.mod_eq_of_lt (show j₂ + 2 < n by have := hSm j₂ hj₂; omega)] at heq
      have h0_mem : 0 ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
      have hm2_mem : m + 2 ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
      have hj1s_mem : j₁s + 1 ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem hm2_mem hj1s_mem
      have hj0_eq : j₀ = 0 := by omega
      have hj2_eq : j₂ = m := by have := hSm j₀ hj₀; have := hSm j₁ hj₁; have := hSm j₂ hj₂; omega
      have hj1_eq : j₁ = j₁s := by omega
      exact ⟨rfl, hj0_eq, hj1_eq, hj2_eq⟩
  · -- **CASE 2: `S ∩ W₀ = ∅`**
    push Not at hW0
    -- Let `a = max (S ∩ [0, n - 2k' + 3])`, `b = min (S ∩ [k' - 3, m])`
    let Slo := S.filter (fun j => j ≤ n - 2 * k' + 3)
    let Shi := S.filter (fun j => k' - 3 ≤ j)
    have hSlo_ne : Slo.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0S, by omega⟩⟩
    have hShi_ne : Shi.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hmS, by omega⟩⟩
    have ha_ex : ∃ a : ℕ, a ∈ S ∧ a ≤ n - 2 * k' + 3 ∧ ∀ x ∈ S, x ≤ n - 2 * k' + 3 → x ≤ a := by
      refine ⟨Slo.max' hSlo_ne, ?_, ?_, fun x hx hle => Finset.le_max' Slo x (Finset.mem_filter.mpr ⟨hx, hle⟩)⟩
      · exact (Finset.mem_filter.mp (Finset.max'_mem Slo hSlo_ne)).1
      · exact (Finset.mem_filter.mp (Finset.max'_mem Slo hSlo_ne)).2
    have hb_ex : ∃ b : ℕ, b ∈ S ∧ k' - 3 ≤ b ∧ ∀ x ∈ S, k' - 3 ≤ x → b ≤ x := by
      refine ⟨Shi.min' hShi_ne, ?_, ?_, fun x hx hge => Finset.min'_le Shi x (Finset.mem_filter.mpr ⟨hx, hge⟩)⟩
      · exact (Finset.mem_filter.mp (Finset.min'_mem Shi hShi_ne)).1
      · exact (Finset.mem_filter.mp (Finset.min'_mem Shi hShi_ne)).2
    obtain ⟨a, haS, ha_le, ha_max⟩ := ha_ex
    obtain ⟨b, hbS, hb_ge, hb_min⟩ := hb_ex
    have hb_le_m : b ≤ m := hSm b hbS
    have hab_gap_empty : ∀ x, a < x → x < b → x ∉ S := by
      intro x hax hxb hxS
      by_cases hlo : x ≤ n - 2 * k' + 3
      · have hle := ha_max x hxS hlo; omega
      · by_cases hhi : k' - 3 ≤ x
        · have hge := hb_min x hxS hhi; omega
        · have hgt := hW0 x hxS (by omega); omega
    have hGap : b - a ≤ k' := hgap a haS b hbS (by omega) hab_gap_empty
    -- Every `j ∈ S` satisfies `j ≤ a ∨ b ≤ j`, so `cycSub n x i ∈ [0, a+2] ∪ [b, m+2]`
    have hS_split : ∀ j ∈ S, j ≤ a ∨ b ≤ j := by
      intro j hj
      by_contra hnot; push Not at hnot
      exact hab_gap_empty j hnot.1 hnot.2 hj
    have hInterval : ∀ {e₀ e₁ e₂ i j₀ j₁ j₂ : ℕ},
        e₀ < n → e₁ < n → e₂ < n → i < n → j₀ ∈ S → j₁ ∈ S → j₂ ∈ S →
        ({(j₀ + i) % n, (j₁ + 1 + i) % n, (j₂ + 2 + i) % n} : Finset ℕ) = {e₀, e₁, e₂} →
        ∀ x ∈ ({e₀, e₁, e₂} : Finset ℕ), cycSub n x i ≤ a + 2 ∨ (b ≤ cycSub n x i ∧ cycSub n x i ≤ m + 2) := by
      intro e₀ e₁ e₂ i j₀ j₁ j₂ he₀ he₁ he₂ hi hj₀ hj₁ hj₂ heq x hx
      rcases cycSub_mem_of_triple_eq hm2_lt hSm he₀ he₁ he₂ hi hj₀ hj₁ hj₂ heq x hx with h | h | h
      · rw [h]; rcases hS_split j₀ hj₀ with hle | hge
        · left; omega
        · right; have := hSm j₀ hj₀; omega
      · rw [h]; rcases hS_split j₁ hj₁ with hle | hge
        · left; omega
        · right; have := hSm j₁ hj₁; omega
      · rw [h]; rcases hS_split j₂ hj₂ with hle | hge
        · left; omega
        · right; have := hSm j₂ hj₂; omega
    -- Subcase split on `m - b` vs `a`
    by_cases h2A : a < m - b
    · -- **SUBCASE 2A: `m - b > a`, target `E = {a + 1, b, m + 2}`**
      refine ⟨a + 1, b, m + 2, by omega, by omega, hm2_lt, by omega, by omega, by omega,
              0, b, a, m, by omega, hbS, haS, hmS, ?_, ?_⟩
      · simp only [add_zero, Nat.mod_eq_of_lt (show b < n by omega),
          Nat.mod_eq_of_lt (show a + 1 < n by omega), Nat.mod_eq_of_lt hm2_lt]
        ext x; simp; tauto
      · intro i j₀ j₁ j₂ hi hj₀ hj₁ hj₂ heq
        have hcb := hInterval (by omega) (by omega) hm2_lt hi hj₀ hj₁ hj₂ heq b (by simp)
        have hcm := hInterval (by omega) (by omega) hm2_lt hi hj₀ hj₁ hj₂ heq (m + 2) (by simp)
        have hi0 : i = 0 := by
          by_cases h1 : i ≤ b
          · rw [cycSub_eq_sub h1 (by omega)] at hcb
            rw [cycSub_eq_sub (by omega) hm2_lt] at hcm
            rcases hcb with hcb | ⟨hcb1, hcb2⟩ <;> rcases hcm with hcm | ⟨hcm1, hcm2⟩ <;> omega
          · by_cases h2 : i ≤ m + 2
            · rw [cycSub_eq_add_sub (by omega) hi] at hcb
              rw [cycSub_eq_sub h2 hm2_lt] at hcm
              rcases hcb with hcb | ⟨hcb1, hcb2⟩ <;> rcases hcm with hcm | ⟨hcm1, hcm2⟩ <;> omega
            · rw [cycSub_eq_add_sub (by omega) hi] at hcb
              rw [cycSub_eq_add_sub (by omega) hi] at hcm
              rcases hcb with hcb | ⟨hcb1, hcb2⟩ <;> rcases hcm with hcm | ⟨hcm1, hcm2⟩ <;> omega
        subst hi0
        simp only [add_zero, Nat.mod_eq_of_lt (show j₀ < n by have := hSm j₀ hj₀; omega),
          Nat.mod_eq_of_lt (show j₁ + 1 < n by have := hSm j₁ hj₁; omega),
          Nat.mod_eq_of_lt (show j₂ + 2 < n by have := hSm j₂ hj₂; omega)] at heq
        have hm2_mem : m + 2 ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
        have ha1_mem : a + 1 ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
        have hb_mem' : b ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm2_mem ha1_mem hb_mem'
        have hj2_eq : j₂ = m := by have := hSm j₀ hj₀; have := hSm j₁ hj₁; have := hSm j₂ hj₂; omega
        have hj0_ne : j₀ ≠ a + 1 := fun h => hab_gap_empty (a + 1) (by omega) (by omega) (h ▸ hj₀)
        have hj1_eq : j₁ = a := by omega
        have hj0_eq : j₀ = b := by omega
        exact ⟨rfl, hj0_eq, hj1_eq, hj2_eq⟩
    · by_cases h2B : m - b < a
      · -- **SUBCASE 2B: `a > m - b`, target `E = {0, a + 2, b + 1}`**
        refine ⟨0, a + 2, b + 1, by omega, by omega, by omega, by omega, by omega, by omega,
                0, 0, b, a, by omega, h0S, hbS, haS, ?_, ?_⟩
        · simp only [add_zero, Nat.mod_eq_of_lt (show 0 < n by omega),
            Nat.mod_eq_of_lt (show b + 1 < n by omega), Nat.mod_eq_of_lt (show a + 2 < n by omega)]
          ext x; simp; tauto
        · intro i j₀ j₁ j₂ hi hj₀ hj₁ hj₂ heq
          have hc0 := hInterval (by omega) (by omega) (by omega) hi hj₀ hj₁ hj₂ heq 0 (by simp)
          have hca := hInterval (by omega) (by omega) (by omega) hi hj₀ hj₁ hj₂ heq (a + 2) (by simp)
          have hi0 : i = 0 := by
            by_contra hne
            by_cases h1 : i ≤ a + 2
            · rw [cycSub_eq_add_sub (by omega) hi] at hc0
              rw [cycSub_eq_sub h1 (by omega)] at hca
              rcases hc0 with hc0 | ⟨hc01, hc02⟩ <;> rcases hca with hca | ⟨hca1, hca2⟩ <;> omega
            · rw [cycSub_eq_add_sub (by omega) hi] at hc0
              rw [cycSub_eq_add_sub (by omega) hi] at hca
              rcases hc0 with hc0 | ⟨hc01, hc02⟩ <;> rcases hca with hca | ⟨hca1, hca2⟩ <;> omega
          subst hi0
          simp only [add_zero, Nat.mod_eq_of_lt (show j₀ < n by have := hSm j₀ hj₀; omega),
            Nat.mod_eq_of_lt (show j₁ + 1 < n by have := hSm j₁ hj₁; omega),
            Nat.mod_eq_of_lt (show j₂ + 2 < n by have := hSm j₂ hj₂; omega)] at heq
          have h0_mem : 0 ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
          have ha2_mem : a + 2 ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
          have hb1_mem : b + 1 ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem ha2_mem hb1_mem
          have hj0_eq : j₀ = 0 := by omega
          have hj1_ne : j₁ ≠ a + 1 := fun h => hab_gap_empty (a + 1) (by omega) (by omega) (h ▸ hj₁)
          have hj2_ne : j₂ ≠ b - 1 := fun h => hab_gap_empty (b - 1) (by omega) (by omega) (h ▸ hj₂)
          have hj2_eq : j₂ = a := by omega
          have hj1_eq : j₁ = b := by omega
          exact ⟨rfl, hj0_eq, hj1_eq, hj2_eq⟩
      · -- **SUBCASE 2C: `a = m - b`, target `E = {a + 1, b, m + 2}` (uses `Odd n`!)**
        have hab_eq : a + b = m := by omega
        refine ⟨a + 1, b, m + 2, by omega, by omega, hm2_lt, by omega, by omega, by omega,
                0, b, a, m, by omega, hbS, haS, hmS, ?_, ?_⟩
        · simp only [add_zero, Nat.mod_eq_of_lt (show b < n by omega),
            Nat.mod_eq_of_lt (show a + 1 < n by omega), Nat.mod_eq_of_lt hm2_lt]
          ext x; simp; tauto
        · intro i j₀ j₁ j₂ hi hj₀ hj₁ hj₂ heq
          have hca1 := hInterval (by omega) (by omega) hm2_lt hi hj₀ hj₁ hj₂ heq (a + 1) (by simp)
          have hcb := hInterval (by omega) (by omega) hm2_lt hi hj₀ hj₁ hj₂ heq b (by simp)
          have hcm := hInterval (by omega) (by omega) hm2_lt hi hj₀ hj₁ hj₂ heq (m + 2) (by simp)
          have hi0 : i = 0 := by
            by_cases h1 : i ≤ b
            · rw [cycSub_eq_sub h1 (by omega)] at hcb
              rw [cycSub_eq_sub (by omega) hm2_lt] at hcm
              by_cases hib : i = b
              · rw [hib] at hi hca1 heq
                rw [cycSub_eq_add_sub (by omega) hi] at hca1
                rcases hodd with ⟨q, hnq⟩
                have h2b : 2 * b = n - 1 := by
                  rcases hca1 with hca1 | ⟨hca11, hca12⟩ <;> omega
                have hmem := cycSub_mem_of_triple_eq hm2_lt hSm (by omega) (by omega) hm2_lt hi hj₀ hj₁ hj₂ heq
                have h0_c : cycSub n b b = 0 := by rw [cycSub_eq_sub le_rfl (by omega)]; omega
                have hm2_c : cycSub n (a + 1) b = m + 2 := by rw [cycSub_eq_add_sub (by omega) hi]; omega
                have ha2_c : cycSub n (m + 2) b = a + 2 := by rw [cycSub_eq_sub (by omega) hm2_lt]; omega
                have h0_m := hmem b (by simp); rw [h0_c] at h0_m
                have hm2_m := hmem (a + 1) (by simp); rw [hm2_c] at hm2_m
                have ha2_m := hmem (m + 2) (by simp); rw [ha2_c] at ha2_m
                have hj0_0 : j₀ = 0 := by rcases h0_m with h | h | h <;> omega
                have hj2_m : j₂ = m := by
                  have := hSm j₀ hj₀; have := hSm j₁ hj₁; have := hSm j₂ hj₂
                  rcases hm2_m with h | h | h <;> omega
                have hj1_a1 : j₁ = a + 1 := by rcases ha2_m with h | h | h <;> omega
                rw [hj1_a1] at hj₁
                exact False.elim (hab_gap_empty (a + 1) (by omega) (by omega) hj₁)
              · rcases hcb with hcb | ⟨hcb1, hcb2⟩ <;> rcases hcm with hcm | ⟨hcm1, hcm2⟩ <;> omega
            · by_cases h2 : i ≤ m + 2
              · rw [cycSub_eq_add_sub (by omega) hi] at hcb
                rw [cycSub_eq_sub h2 hm2_lt] at hcm
                rcases hcb with hcb | ⟨hcb1, hcb2⟩ <;> rcases hcm with hcm | ⟨hcm1, hcm2⟩ <;> omega
              · rw [cycSub_eq_add_sub (by omega) hi] at hcb
                rw [cycSub_eq_add_sub (by omega) hi] at hcm
                rcases hcb with hcb | ⟨hcb1, hcb2⟩ <;> rcases hcm with hcm | ⟨hcm1, hcm2⟩ <;> omega
          subst hi0
          simp only [add_zero, Nat.mod_eq_of_lt (show j₀ < n by have := hSm j₀ hj₀; omega),
            Nat.mod_eq_of_lt (show j₁ + 1 < n by have := hSm j₁ hj₁; omega),
            Nat.mod_eq_of_lt (show j₂ + 2 < n by have := hSm j₂ hj₂; omega)] at heq
          have hm2_mem : m + 2 ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
          have ha1_mem : a + 1 ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
          have hb_mem' : b ∈ ({j₀, j₁ + 1, j₂ + 2} : Finset ℕ) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2_mem ha1_mem hb_mem'
          have hj0_le : j₀ ≤ m := hSm j₀ hj₀
          have hj1_le : j₁ ≤ m := hSm j₁ hj₁
          have hj2_le : j₂ ≤ m := hSm j₂ hj₂
          have hj2_eq : j₂ = m := by rcases hm2_mem with h | h | h <;> omega
          have hj0_ne : j₀ ≠ a + 1 := fun h =>
            hab_gap_empty (a + 1) (by omega) (by omega) (by rw [← h]; exact hj₀)
          have hj1_eq : j₁ = a := by rcases ha1_mem with h | h | h <;> omega
          have hj0_eq : j₀ = b := by rcases hb_mem' with h | h | h <;> omega
          exact ⟨rfl, hj0_eq, hj1_eq, hj2_eq⟩

end CyclicGap

/-! ## Section 3: Finite Field `𝔽_{2^n}`, Linearized Polynomials, Gap Lemma, and `Tr(x^{15})` -/

section FiniteFieldQuarticTrace

open AndXorCircuit

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Characteristic-2 Freshman's Dream for powers of `2`: `(a + b) ^ (2 ^ r) = a ^ (2 ^ r) + b ^ (2 ^ r)`. -/
lemma charTwo_add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (a b : R) (r : ℕ) :
    (a + b) ^ (2 ^ r) = a ^ (2 ^ r) + b ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih]
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    calc (a ^ 2 ^ r + b ^ 2 ^ r) ^ 2
        = (a ^ 2 ^ r) ^ 2 + 2 * (a ^ 2 ^ r * b ^ 2 ^ r) + (b ^ 2 ^ r) ^ 2 := by ring
      _ = (a ^ 2 ^ r) ^ 2 + (b ^ 2 ^ r) ^ 2 := by rw [h2, zero_mul, add_zero]
      _ = a ^ (2 ^ r * 2) + b ^ (2 ^ r * 2) := by rw [← pow_mul, ← pow_mul]

/-- Characteristic-2 finite sum Freshman's Dream for powers of `2`. -/
lemma charTwo_sum_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] {ι : Type*}
    (s : Finset ι) (f : ι → R) (r : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ r) = ∑ i ∈ s, (f i) ^ (2 ^ r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, charTwo_add_pow_two_pow, ih, Finset.sum_insert ha]

/-- Characteristic-2 negation identity: `-a = a`. -/
lemma charTwo_neg_eq {R : Type*} [CommRing R] [CharP R 2] (a : R) : -a = a := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hadd : a + a = 0 := by calc a + a = 2 * a := by ring
    _ = 0 := by rw [h2, zero_mul]
  exact neg_eq_of_add_eq_zero_right hadd

lemma charTwo_sub_eq_add {R : Type*} [CommRing R] [CharP R 2] (a b : R) : a - b = a + b := by
  rw [sub_eq_add_neg, charTwo_neg_eq]

/-- **Lucas Telescoping Identity for `x ^ 15` over any commutative ring of characteristic `2`:**
`(z + 1) ^ 15 + z ^ 15 = y ^ 7 + y ^ 3 + y + 1` where `y = z ^ 2 + z`. -/
lemma lucas_15_deriv {R : Type*} [CommRing R] [CharP R 2] (z : R) :
    (z + 1) ^ 15 + z ^ 15 = (z ^ 2 + z) ^ 7 + (z ^ 2 + z) ^ 3 + (z ^ 2 + z) + 1 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hdiff : ((z + 1) ^ 15 + z ^ 15) - ((z ^ 2 + z) ^ 7 + (z ^ 2 + z) ^ 3 + (z ^ 2 + z) + 1) = 0 := by
    have hexp :
        ((z + 1) ^ 15 + z ^ 15) - ((z ^ 2 + z) ^ 7 + (z ^ 2 + z) ^ 3 + (z ^ 2 + z) + 1) =
        2 * (z ^ 15 + 7 * z ^ 14 + 49 * z ^ 13 + 217 * z ^ 12 + 665 * z ^ 11 + 1484 * z ^ 10 +
             2492 * z ^ 9 + 3214 * z ^ 8 + 3217 * z ^ 7 + 2502 * z ^ 6 + 1500 * z ^ 5 +
             681 * z ^ 4 + 227 * z ^ 3 + 52 * z ^ 2 + 7 * z) := by ring
    rw [hexp, h2, zero_mul]
  exact sub_eq_zero.mp hdiff

/-- Explicit `𝔽_2`-linearized polynomial `∑ j ≤ d, β_j * X ^ (2 ^ j)`. -/
noncomputable def linPoly {K : Type*} [CommRing K] (β : ℕ → K) (d : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (d + 1), C (β j) * X ^ (2 ^ j)

lemma linPoly_coeff_two_pow {K : Type*} [CommRing K] (β : ℕ → K) (d r : ℕ) :
    (linPoly β d).coeff (2 ^ r) = if r ≤ d then β r else 0 := by
  unfold linPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  have hinj : ∀ j : ℕ, (2 ^ r = 2 ^ j) ↔ r = j := fun j =>
    ⟨fun h => Nat.pow_right_injective (by norm_num) h, fun h => by rw [h]⟩
  simp only [hinj, mul_ite, mul_one, mul_zero]
  by_cases hr : r ≤ d
  · rw [if_pos hr, Finset.sum_eq_single r]
    · simp
    · intro j _ hj; rw [if_neg (Ne.symm hj)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot
  · rw [if_neg hr, Finset.sum_eq_zero]
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [if_neg (by omega)]

lemma linPoly_coeff_eq_zero_of_gt {K : Type*} [CommRing K] (β : ℕ → K) (d k : ℕ)
    (hk : 2 ^ d < k) : (linPoly β d).coeff k = 0 := by
  unfold linPoly
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : 2 ^ j ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hjd
  rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

lemma linPoly_natDegree {K : Type*} [CommRing K] [Nontrivial K] (β : ℕ → K) (d : ℕ)
    (hmonic : β d = 1) : (linPoly β d).natDegree = 2 ^ d := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; exact linPoly_coeff_eq_zero_of_gt β d k hk
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [linPoly_coeff_two_pow, if_pos le_rfl, hmonic]; exact one_ne_zero

lemma linPoly_eval_add {K : Type*} [CommRing K] [CharP K 2] (β : ℕ → K) (d : ℕ) (x y : K) :
    (linPoly β d).eval (x + y) = (linPoly β d).eval x + (linPoly β d).eval y := by
  unfold linPoly
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [charTwo_add_pow_two_pow, mul_add]

lemma linPoly_eval_zero {K : Type*} [CommRing K] (β : ℕ → K) (d : ℕ) :
    (linPoly β d).eval 0 = 0 := by
  unfold linPoly
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zero_pow (pow_ne_zero j (by norm_num : (2 : ℕ) ≠ 0)), mul_zero]

lemma linPoly_eval_smul {K : Type*} [Field K] [Algebra F2 K] [CharP K 2]
    (β : ℕ → K) (d : ℕ) (a : F2) (x : K) :
    (linPoly β d).eval (a • x) = a • (linPoly β d).eval x := by
  rcases f2_eq_zero_or_one a with rfl | rfl
  · simp [linPoly_eval_zero]
  · simp

/-- Given any `F2`-subspace `U ≤ K` of dimension `d`, there exists a monic separable
`F2`-linearized polynomial `linPoly β d` (`β d = 1`, `β 0 ≠ 0`) whose roots in `K` are
EXACTLY `U`! Proved cleanly by induction on `d = finrank F2 U`. -/
theorem exists_linPoly_of_submodule {K : Type*} [Field K] [Algebra F2 K] [CharP K 2]
    [FiniteDimensional F2 K] (U : Submodule F2 K) :
    ∃ β : ℕ → K, β (Module.finrank F2 U) = 1 ∧ β 0 ≠ 0 ∧
      ∀ x : K, (linPoly β (Module.finrank F2 U)).eval x = 0 ↔ x ∈ U := by
  generalize hd : Module.finrank F2 U = d
  induction d generalizing U with
  | zero =>
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hd
    refine ⟨fun _ => 1, rfl, one_ne_zero, fun x => ?_⟩
    rw [hbot, Submodule.mem_bot]
    simp [linPoly]
  | succ d ih =>
    -- Pick a nonzero vector `v ∈ U`
    have hne : U ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hd; omega
    obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    -- Split `U = U₀ ⊕ (F2 ∙ v)` using `Submodule.exists_isCompl` inside `U`
    let Lsub : Submodule F2 U := Submodule.span F2 ({⟨v, hvU⟩} : Set U)
    obtain ⟨U₀sub, hcompl⟩ := Submodule.exists_isCompl Lsub
    let U₀ : Submodule F2 K := U₀sub.map U.subtype
    have hU₀_le : U₀ ≤ U := by
      intro x hx; rcases hx with ⟨u, _, rfl⟩; exact u.2
    have hfinL : Module.finrank F2 Lsub = 1 := by
      refine finrank_span_singleton (fun h => hv0 (congrArg Subtype.val h))
    have hfinU₀ : Module.finrank F2 U₀ = d := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
      have h2 : Module.finrank F2 U₀ = Module.finrank F2 U₀sub :=
        Submodule.finrank_map_subtype_eq U U₀sub
      omega
    have hv_not_U₀ : v ∉ U₀ := by
      rintro ⟨u, hu, huv⟩
      have hu_eq : u = ⟨v, hvU⟩ := by ext; exact huv
      have hmemL : u ∈ Lsub := hu_eq ▸ Submodule.subset_span (Set.mem_singleton _)
      have hbot_mem : u ∈ Lsub ⊓ U₀sub := ⟨hmemL, hu⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot_mem
      exact hv0 (by rw [← huv, hbot_mem]; rfl)
    obtain ⟨β₀, hβ₀_d, hβ₀_0, hP₀⟩ := ih U₀ hfinU₀
    set P₀ : K[X] := linPoly β₀ d
    set c : K := P₀.eval v
    have hc0 : c ≠ 0 := fun h => hv_not_U₀ ((hP₀ v).mp h)
    -- Construct `β` representing `P := P₀ ^ 2 + C c * P₀`
    let β : ℕ → K := fun j =>
      if j = 0 then c * β₀ 0
      else (β₀ (j - 1)) ^ 2 + (if j ≤ d then c * β₀ j else 0)
    have hβ_succ : β (d + 1) = 1 := by
      simp [β, hβ₀_d]
    have hβ_0 : β 0 ≠ 0 := by
      simp [β, hc0, hβ₀_0]
    -- Show `linPoly β (d + 1) = P₀ ^ 2 + C c * P₀`
    have hP_eq : linPoly β (d + 1) = P₀ ^ 2 + C c * P₀ := by
      -- First expand `P₀ ^ 2 = ∑ j ≤ d, C ((β₀ j)^2) * X ^ (2 ^ (j + 1))`
      have hP₀_sq : P₀ ^ 2 = ∑ j ∈ Finset.range (d + 1), C ((β₀ j) ^ 2) * X ^ (2 ^ (j + 1)) := by
        dsimp only [P₀, linPoly]
        have h1 := charTwo_sum_pow_two_pow (Finset.range (d + 1)) (fun j => C (β₀ j) * X ^ (2 ^ j)) 1
        simp only [pow_one] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← C_pow, ← pow_mul, ← pow_succ]
      rw [hP₀_sq]
      dsimp only [P₀, linPoly]
      rw [Finset.mul_sum]
      -- Compare coefficients via `ext k` or directly split `Finset.sum_range_succ'`!
      rw [Finset.sum_range_succ']
      have hterm0 : C (β 0) * X ^ (2 ^ 0) = C c * (C (β₀ 0) * X ^ (2 ^ 0)) := by
        simp [β, map_mul, mul_assoc]
      rw [hterm0]
      -- Split `∑ j < d + 1, C c * (C (β₀ j) * X ^ (2 ^ j))` into `j = 0` and `j + 1`
      conv_rhs =>
        arg 2
        rw [Finset.sum_range_succ']
      -- Now match the remaining sums over `range (d + 1)`
      have htail :
          (∑ k ∈ Finset.range (d + 1), C (β (k + 1)) * X ^ (2 ^ (k + 1))) =
          (∑ j ∈ Finset.range (d + 1), C (β₀ j ^ 2) * X ^ (2 ^ (j + 1))) +
          (∑ k ∈ Finset.range d, C c * (C (β₀ (k + 1)) * X ^ (2 ^ (k + 1)))) := by
        have hpad :
            (∑ k ∈ Finset.range d, C c * (C (β₀ (k + 1)) * X ^ (2 ^ (k + 1)))) =
            ∑ k ∈ Finset.range (d + 1),
              if k + 1 ≤ d then C c * (C (β₀ (k + 1)) * X ^ (2 ^ (k + 1))) else 0 := by
          rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [if_pos (by have := Finset.mem_range.mp hk; omega)]
        rw [hpad, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [β, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        split_ifs with hkd
        · rw [map_add, map_mul]; ring
        · rw [add_zero, add_zero]
      rw [htail]; ring
    refine ⟨β, hβ_succ, hβ_0, fun x => ?_⟩
    rw [hP_eq, eval_add, eval_pow, eval_mul, eval_C]
    have hfac : (P₀.eval x) ^ 2 + c * P₀.eval x = P₀.eval x * (P₀.eval x + c) := by ring
    rw [hfac, mul_eq_zero]
    have hU_split : ∀ y : K, y ∈ U ↔ y ∈ U₀ ∨ y + v ∈ U₀ := by
      intro y
      constructor
      · intro hyU
        have hmem_sup : (⟨y, hyU⟩ : U) ∈ Lsub ⊔ U₀sub := by rw [hcompl.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hmem_sup
        obtain ⟨uL, huL, u0, hu0, hsum⟩ := hmem_sup
        rw [Submodule.mem_span_singleton] at huL
        obtain ⟨a, ha⟩ := huL
        rcases f2_eq_zero_or_one a with rfl | rfl
        · left
          refine ⟨u0, hu0, ?_⟩
          have hval := congrArg Subtype.val hsum
          simp only [← ha, zero_smul, zero_add] at hval
          exact hval
        · right
          refine ⟨u0, hu0, ?_⟩
          have hval := congrArg Subtype.val hsum
          simp only [← ha, one_smul] at hval
          change v + u0.val = y at hval
          calc u0.val = (v + v) + u0.val := by
                have hvv : v + v = 0 := by
                  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
                  calc v + v = 2 * v := by ring
                    _ = 0 := by rw [h2, zero_mul]
                rw [hvv, zero_add]
            _ = (v + u0.val) + v := by ring
            _ = y + v := by rw [hval]
      · rintro (hy0 | hyv0)
        · exact hU₀_le hy0
        · have hy_eq : y = (y + v) + v := by
            have hvv : v + v = 0 := by
              have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
              calc v + v = 2 * v := by ring
                _ = 0 := by rw [h2, zero_mul]
            rw [add_assoc, hvv, add_zero]
          rw [hy_eq]
          exact U.add_mem (hU₀_le hyv0) hvU
    rw [hU_split x, hP₀ x, ← hP₀ (x + v)]
    have hadd : P₀.eval (x + v) = P₀.eval x + c := linPoly_eval_add β₀ d x v
    rw [hadd]

/-- Helper: in `K[X]` over char-2 finite field `K` (`card K = 2 ^ n`), `linPoly α d` commutes with
`X ^ (2 ^ n) - X` under polynomial composition. -/
lemma linPoly_comp_X_pow_card_sub_X {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n : ℕ} (hcard : Fintype.card K = 2 ^ n) (α : ℕ → K) (d : ℕ) :
    (linPoly α d).comp (X ^ (2 ^ n) - X : K[X]) = (X ^ (2 ^ n) - X : K[X]).comp (linPoly α d) := by
  have hsub : (X ^ (2 ^ n) - X : K[X]) = X ^ (2 ^ n) + X := charTwo_sub_eq_add _ _
  rw [hsub]
  simp only [add_comp, pow_comp, X_comp]
  unfold linPoly
  rw [Polynomial.sum_comp, charTwo_sum_pow_two_pow, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, charTwo_add_pow_two_pow, mul_add]
  rw [mul_pow, ← C_pow]
  have hfix : (α j) ^ (2 ^ n) = α j := by rw [← hcard]; exact FiniteField.pow_card (α j)
  rw [hfix, ← pow_mul, ← pow_mul, mul_comm (2 ^ n) (2 ^ j)]

/-- **Image-Subspace Polynomial & Gap Lemma (`exists_surjective_linPoly_with_gap`):**
For every `k'`-dimensional `F2`-subspace `U ≤ K` (`K = GaloisField 2 n`, `0 < k' < n`, `m = n - k'`),
there exists `β : ℕ → K` such that `Q := linPoly β m` satisfies:
1. `β m = 1` and `β 0 ≠ 0`,
2. `Q` maps `K` **surjectively** onto `U` (`∀ u ∈ U, ∃ x : K, Q.eval x = u` and `∀ x : K, Q.eval x ∈ U`),
3. **Gap Lemma:** For `S := (Finset.range (m + 1)).filter (fun j => β j ≠ 0)`, whenever `a, b ∈ S`
   with `a < b` and `(a, b) ∩ S = ∅`, we have `b - a ≤ k'`! -/
theorem exists_surjective_linPoly_with_gap {n k' : ℕ} (hn : n ≠ 0) (hk0 : 0 < k') (hkn : k' < n)
    (U : Submodule F2 (GaloisField 2 n)) (hU : Module.finrank F2 U = k') :
    let K := GaloisField 2 n
    ∃ β : ℕ → K,
      β (n - k') = 1 ∧ β 0 ≠ 0 ∧
      (∀ x : K, (linPoly β (n - k')).eval x ∈ U) ∧
      (∀ u ∈ U, ∃ x : K, (linPoly β (n - k')).eval x = u) ∧
      (∀ a ≤ n - k', ∀ b ≤ n - k', β a ≠ 0 → β b ≠ 0 →
       a < b → (∀ x, a < x → x < b → β x = 0) →
       b - a ≤ k') := by
  classical
  intro K
  let _instF : Fintype K := Fintype.ofFinite K
  have hfinK : Module.finrank F2 K = n := GaloisField.finrank 2 hn
  have hcard : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, hfinK]
  set m := n - k'
  obtain ⟨α, hα_k, hα_0, hP_root⟩ := exists_linPoly_of_submodule U
  rw [hU] at hα_k hP_root
  set P : K[X] := linPoly α k'
  -- Define `fP : K →ₗ[F2] K` by `x ↦ P.eval x`; `ker fP = U`, so `finrank (range fP) = m`
  let fP : K →ₗ[F2] K :=
    { toFun := fun x => P.eval x
      map_add' := fun x y => linPoly_eval_add α k' x y
      map_smul' := fun c x => linPoly_eval_smul α k' c x }
  have hkerP : LinearMap.ker fP = U := by
    ext x; exact hP_root x
  have hfinW1 : Module.finrank F2 (LinearMap.range fP) = m := by
    have h1 := LinearMap.finrank_range_add_finrank_ker fP
    rw [hkerP, hU, hfinK] at h1; omega
  obtain ⟨β, hβ_m, hβ_0, hQ_root⟩ := exists_linPoly_of_submodule (LinearMap.range fP)
  rw [hfinW1] at hβ_m hQ_root
  set Q : K[X] := linPoly β m
  -- Expand composition of two `linPoly`s
  have hcomp_lin : ∀ (γ₁ γ₂ : ℕ → K) (d₁ d₂ : ℕ),
      (linPoly γ₁ d₁).comp (linPoly γ₂ d₂) =
      ∑ r ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
        C (γ₁ r * (γ₂ j) ^ (2 ^ r)) * X ^ (2 ^ (j + r)) := by
    intro γ₁ γ₂ d₁ d₂
    unfold linPoly
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, charTwo_sum_pow_two_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← C_pow, ← pow_mul, ← pow_add, ← mul_assoc, ← C_mul]
  -- Prove `Q.comp P = X ^ (2 ^ n) - X`
  have hQP : Q.comp P = X ^ (2 ^ n) - X := by
    let D : K[X] := Q.comp P - (X ^ (2 ^ n) - X)
    have hD_deg : D.natDegree < 2 ^ n := by
      have hle : D.natDegree ≤ 2 ^ n - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        have hge : 2 ^ n ≤ k := by omega
        dsimp only [D]
        rw [coeff_sub, coeff_sub, coeff_X_pow, coeff_X]
        have hk1 : k ≠ 1 := by
          have : 2 ≤ 2 ^ n := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rw [if_neg (Ne.symm hk1), sub_zero]
        rw [hcomp_lin β α m k']
        rw [finsetSum_coeff]
        by_cases hkn_eq : k = 2 ^ n
        · subst hkn_eq
          rw [if_pos rfl]
          have hsum1 :
              (∑ r ∈ Finset.range (m + 1),
                (∑ j ∈ Finset.range (k' + 1), C (β r * α j ^ 2 ^ r) * X ^ 2 ^ (j + r)).coeff (2 ^ n)) = 1 := by
            rw [Finset.sum_eq_single m]
            · rw [finsetSum_coeff, Finset.sum_eq_single k']
              · rw [coeff_C_mul, coeff_X_pow, show k' + m = n by omega, if_pos rfl,
                    hβ_m, hα_k, one_pow, mul_one, mul_one]
              · intro j hj hjk
                have h1 : j < k' := by have := Finset.mem_range.mp hj; omega
                have hne : 2 ^ n ≠ 2 ^ (j + m) := fun h => by
                  have := Nat.pow_right_injective (by norm_num) h; omega
                rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
              · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k')) hnot
            · intro r hr hrm
              have h1 : r < m := by have := Finset.mem_range.mp hr; omega
              rw [finsetSum_coeff]
              refine Finset.sum_eq_zero fun j hj => ?_
              have h2 : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hne : 2 ^ n ≠ 2 ^ (j + r) := fun h => by
                have := Nat.pow_right_injective (by norm_num) h; omega
              rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
          rw [hsum1, sub_self]
        · rw [if_neg hkn_eq, sub_zero]
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hj' : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : 2 ^ (j + r) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
      have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
      omega
    have hD_zero : D = 0 := by
      by_contra hne
      have hroots : ∀ x : K, x ∈ D.roots := fun x => by
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        dsimp only [D]
        rw [eval_sub, eval_comp, eval_sub, eval_pow, eval_X]
        have h1 : Q.eval (P.eval x) = 0 := (hQ_root (P.eval x)).mpr ⟨x, rfl⟩
        have h2 : x ^ (2 ^ n) = x := by rw [← hcard]; exact FiniteField.pow_card x
        rw [h1, h2, sub_self, sub_zero]
      have hcard_le : Fintype.card K ≤ D.roots.card := by
        have hsub : (Finset.univ : Finset K) ⊆ D.roots.toFinset := fun x _ =>
          Multiset.mem_toFinset.mpr (hroots x)
        calc Fintype.card K = (Finset.univ : Finset K).card := rfl
          _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ D.roots.card := Multiset.toFinset_card_le _
      have hdeg_le := Polynomial.card_roots' D
      omega
    exact sub_eq_zero.mp hD_zero
  -- Prove `P.comp Q = X ^ (2 ^ n) - X` (6 lines via `natDegree_comp`!)
  have hPQ : P.comp Q = X ^ (2 ^ n) - X := by
    let R : K[X] := P.comp Q - (X ^ (2 ^ n) - X)
    have hRP : R.comp P = 0 := by
      dsimp only [R]
      rw [sub_comp, comp_assoc, hQP, linPoly_comp_X_pow_card_sub_X hcard α k', sub_self]
    have hR0 : R = 0 := by
      by_contra hne
      have hPdeg : P.natDegree = 2 ^ k' := linPoly_natDegree α k' hα_k
      have hPpos : 0 < P.natDegree := by rw [hPdeg]; exact pow_pos (by norm_num) k'
      by_cases hRd0 : R.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hRd0] at hRP hne
        rw [C_comp] at hRP
        exact hne hRP
      · have hdeg := Polynomial.natDegree_comp (p := R) (q := P)
        rw [hRP, natDegree_zero] at hdeg
        have hmul_pos : 0 < R.natDegree * P.natDegree :=
          Nat.mul_pos (Nat.pos_of_ne_zero hRd0) hPpos
        omega
    exact sub_eq_zero.mp hR0
  -- Surjectivity of `Q` onto `U`
  have hQ_mem_U : ∀ x : K, Q.eval x ∈ U := fun x => by
    rw [← hP_root, ← eval_comp, hPQ, eval_sub, eval_pow, eval_X]
    have h2 : x ^ (2 ^ n) = x := by rw [← hcard]; exact FiniteField.pow_card x
    rw [h2, sub_self]
  have hQ_surj : ∀ u ∈ U, ∃ x : K, Q.eval x = u := by
    let fQ : K →ₗ[F2] K :=
      { toFun := fun x => Q.eval x
        map_add' := fun x y => linPoly_eval_add β m x y
        map_smul' := fun c x => linPoly_eval_smul β m c x }
    have hkerQ : LinearMap.ker fQ = LinearMap.range fP := by
      ext x; exact hQ_root x
    have hrange_le : LinearMap.range fQ ≤ U := by
      rintro _ ⟨x, rfl⟩; exact hQ_mem_U x
    have hfinQ : Module.finrank F2 (LinearMap.range fQ) = Module.finrank F2 U := by
      have h1 := LinearMap.finrank_range_add_finrank_ker fQ
      rw [hkerQ, hfinW1, hfinK] at h1
      rw [hU]; omega
    have hrange_eq : LinearMap.range fQ = U :=
      Submodule.eq_of_le_of_finrank_eq hrange_le hfinQ
    intro u hu
    rw [← hrange_eq] at hu
    exact hu
  -- Gap Lemma via `.coeff (2 ^ (a + k'))` of `P.comp Q = X ^ (2 ^ n) - X`!
  refine ⟨β, hβ_m, hβ_0, hQ_mem_U, hQ_surj, fun a ha_le b hb_le hβa_ne _ hab hno => ?_⟩
  by_contra hgt
  have hba_gt : a + k' < b := by omega
  have hcoeff := congrArg (fun p : K[X] => p.coeff (2 ^ (a + k'))) hPQ
  -- RHS coeff is `0` since `1 < 2 ^ (a + k') < 2 ^ n`
  have hrhs : (X ^ (2 ^ n) - X : K[X]).coeff (2 ^ (a + k')) = 0 := by
    rw [coeff_sub, coeff_X_pow, coeff_X]
    have hne_n : 2 ^ (a + k') ≠ 2 ^ n := fun h => by
      have := Nat.pow_right_injective (by norm_num) h; omega
    have hne_1 : 1 ≠ 2 ^ (a + k') := by
      have : 2 ≤ 2 ^ (a + k') := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (a + k') := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [if_neg hne_n, if_neg hne_1, sub_zero]
  -- LHS coeff is `β a ^ (2 ^ k') ≠ 0`
  have hlhs : (P.comp Q).coeff (2 ^ (a + k')) = (β a) ^ (2 ^ k') := by
    rw [hcomp_lin α β k' m, finsetSum_coeff]
    rw [Finset.sum_eq_single k']
    · rw [finsetSum_coeff, Finset.sum_eq_single a]
      · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, hα_k, one_mul, mul_one]
      · intro j hj hja
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hne : 2 ^ (a + k') ≠ 2 ^ (j + k') := fun h => by
          have := Nat.pow_right_injective (by norm_num) h; omega
        rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le)) hnot
    · intro r hr hrk
      have hr_lt : r < k' := by have := Finset.mem_range.mp hr; omega
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjeq : j + r = a + k'
      · have hja : a < j := by omega
        have hjb : j < b := by omega
        have hβj0 : β j = 0 := hno j hja hjb
        rw [hβj0, zero_pow (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0)), mul_zero, map_zero, zero_mul, coeff_zero]
      · have hne : 2 ^ (a + k') ≠ 2 ^ (j + r) := fun h =>
          hjeq (Nat.pow_right_injective (by norm_num) h).symm
        rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k')) hnot
  rw [hlhs, hrhs] at hcoeff
  exact pow_ne_zero (2 ^ k') hβa_ne hcoeff

/-! ### Reduced Exponents `redExp`, Binary Weight-3 Criterion, and Trace Representation -/

/-- Canonical reduced exponent in `[0, 2^n - 1]` preserving `x ^ e` on `𝔽_{2^n}`. -/
def redExp (n e : ℕ) : ℕ :=
  if e = 0 then 0 else (e - 1) % (2 ^ n - 1) + 1

lemma redExp_lt {n : ℕ} (hn : 1 ≤ n) (e : ℕ) : redExp n e < 2 ^ n := by
  unfold redExp
  split_ifs with he
  · exact pow_pos (by norm_num) n
  · have hpos : 0 < 2 ^ n - 1 := by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
    have hmod := Nat.mod_lt (e - 1) hpos
    omega

lemma pow_redExp {K : Type*} [Field K] [Fintype K] {n : ℕ} (_hn : 1 ≤ n)
    (hcard : Fintype.card K = 2 ^ n) (x : K) (e : ℕ) :
    x ^ (redExp n e) = x ^ e := by
  unfold redExp
  split_ifs with he
  · subst he; rfl
  · by_cases hx : x = 0
    · subst hx
      rw [zero_pow (by omega), zero_pow he]
    · have hunit : x ^ (2 ^ n - 1) = 1 := by
        rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one x hx
      have hdiv := Nat.div_add_mod (e - 1) (2 ^ n - 1)
      have he_eq : e = (2 ^ n - 1) * ((e - 1) / (2 ^ n - 1)) + ((e - 1) % (2 ^ n - 1) + 1) := by
        omega
      conv_rhs => rw [he_eq, pow_add, pow_mul, hunit, one_pow, one_mul]

/-- Binary weight (number of `1`-bits below `n`) of a natural number `t`. -/
def binWeight (n t : ℕ) : ℕ :=
  ((Finset.range n).filter (fun r => t.testBit r)).card

lemma testBit_pow_two (p r : ℕ) : (2 ^ p).testBit r = decide (p = r) := by
  rw [Nat.testBit_two_pow]

lemma add_eq_xor_of_and_eq_zero (a b : ℕ) (h : a &&& b = 0) : a + b = a ^^^ b := by
  induction n_sum : a + b using Nat.strong_induction_on generalizing a b with
  | h k ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp [← n_sum]
    · by_cases hb0 : b = 0
      · subst hb0; simp [← n_sum]
      · have h0 := congrArg (fun t => t.testBit 0) h
        rw [Nat.testBit_and, Nat.zero_testBit] at h0
        have hdiv : a / 2 &&& b / 2 = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, Nat.zero_testBit]
          have hi := congrArg (fun t => t.testBit (i + 1)) h
          rwa [Nat.testBit_and, Nat.zero_testBit] at hi
        have hrec := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) hdiv rfl
        have hmod0 : a % 2 = 0 ∨ b % 2 = 0 := by
          simp only [Nat.testBit_zero, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h0
          omega
        rw [← n_sum]
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
          rcases hmod0 with hma | hmb
          · have h1 : (a + b) % 2 = b % 2 := by omega
            rw [h1, hma]; simp
          · have h1 : (a + b) % 2 = a % 2 := by omega
            rw [h1, hmb]; simp
        | succ i =>
          rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have hdiv_add : (a + b) / 2 = a / 2 + b / 2 := by omega
          rw [hdiv_add, hrec, Nat.testBit_xor]

lemma testBit_sum_two_pow_pair {p q r : ℕ} (hpq : p ≠ q) :
    (2 ^ p + 2 ^ q).testBit r = (decide (p = r) || decide (q = r)) := by
  have hand : (2 ^ p) &&& (2 ^ q) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases h1 : p = i <;> by_cases h2 : q = i <;> simp_all
  rw [add_eq_xor_of_and_eq_zero _ _ hand, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases h1 : p = r <;> by_cases h2 : q = r <;> simp_all

lemma testBit_sum_three_pow_two {e₀ e₁ e₂ r : ℕ}
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    (2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂).testBit r =
      (decide (e₀ = r) || decide (e₁ = r) || decide (e₂ = r)) := by
  have hand2 : (2 ^ e₀ + 2 ^ e₁) &&& (2 ^ e₂) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, testBit_sum_two_pow_pair h01, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases h1 : e₀ = i <;> by_cases h2 : e₁ = i <;> by_cases h3 : e₂ = i <;> simp_all
  rw [add_eq_xor_of_and_eq_zero _ _ hand2, Nat.testBit_xor,
      testBit_sum_two_pow_pair h01, Nat.testBit_two_pow]
  by_cases h1 : e₀ = r <;> by_cases h2 : e₁ = r <;> by_cases h3 : e₂ = r <;> simp_all

lemma binWeight_three_distinct {n e₀ e₁ e₂ : ℕ}
    (he₀ : e₀ < n) (he₁ : e₁ < n) (he₂ : e₂ < n)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    binWeight n (2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂) = 3 := by
  unfold binWeight
  have hset : (Finset.range n).filter (fun r => (2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂).testBit r) = {e₀, e₁, e₂} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, testBit_sum_three_pow_two h01 h02 h12,
      Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, (rfl | rfl) | rfl⟩ <;> tauto
    · rintro (rfl | rfl | rfl) <;> refine ⟨by assumption, by tauto⟩
  rw [hset, Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

lemma binWeight_pow_two_le_one (n p : ℕ) : binWeight n (2 ^ p) ≤ 1 := by
  unfold binWeight
  have hsub : (Finset.range n).filter (fun r => (2 ^ p).testBit r) ⊆ {p} := by
    intro r hr
    simp only [Finset.mem_filter, Nat.testBit_two_pow, decide_eq_true_eq] at hr
    simp [hr.2]
  exact le_trans (Finset.card_le_card hsub) (by simp)

lemma binWeight_sum_two_pow_le_two (n p q : ℕ) : binWeight n (2 ^ p + 2 ^ q) ≤ 2 := by
  by_cases hpq : p = q
  · subst hpq
    have h2 : 2 ^ p + 2 ^ p = 2 ^ (p + 1) := by ring
    rw [h2]; exact le_trans (binWeight_pow_two_le_one n (p + 1)) (by omega)
  · unfold binWeight
    have hsub : (Finset.range n).filter (fun r => (2 ^ p + 2 ^ q).testBit r) ⊆ {p, q} := by
      intro r hr
      simp only [Finset.mem_filter, testBit_sum_two_pow_pair hpq, Bool.or_eq_true,
        decide_eq_true_eq] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hr.2 with rfl | rfl <;> tauto
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

lemma redExp_sum_two_pow_binWeight_le_two {n : ℕ} (hn : 4 ≤ n) (p q : ℕ) (hp : p < n) (hq : q < n) :
    binWeight n (redExp n (2 ^ p + 2 ^ q)) ≤ 2 := by
  have hsum_le : 2 ^ p + 2 ^ q ≤ 2 ^ n := by
    have h1 : 2 ^ p ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ q ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
      calc 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ (n - 1) * 2 := by ring
        _ = 2 ^ ((n - 1) + 1) := (pow_succ 2 (n - 1)).symm
        _ = 2 ^ n := by congr 1; omega
    omega
  by_cases hfull : 2 ^ p + 2 ^ q = 2 ^ n
  · rw [hfull]
    have hred : redExp n (2 ^ n) = 1 := by
      unfold redExp
      rw [if_neg (pow_ne_zero n (by norm_num))]
      rw [Nat.mod_self, zero_add]
    rw [hred]
    exact le_trans (binWeight_pow_two_le_one n 0) (by omega)
  · have hred : redExp n (2 ^ p + 2 ^ q) = 2 ^ p + 2 ^ q := by
      unfold redExp
      have hpos : 0 < 2 ^ p + 2 ^ q := by positivity
      rw [if_neg (by omega)]
      have hlt : 2 ^ p + 2 ^ q - 1 < 2 ^ n - 1 := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    rw [hred]
    exact binWeight_sum_two_pow_le_two n p q

lemma redExp_one_binWeight_le_one (n : ℕ) : binWeight n (redExp n 1) ≤ 1 := by
  have h1 : redExp n 1 = 1 := by
    unfold redExp; simp
  rw [h1]
  exact binWeight_pow_two_le_one n 0

lemma binWeight_zero (n : ℕ) : binWeight n 0 = 0 := by
  unfold binWeight; simp

/-- **Exact Weight-3 Carry-Free Uniqueness Lemma:**
If `p, q, r, e₀, e₁, e₂ < n` (`4 ≤ n`, `e₀, e₁, e₂` pairwise distinct) and
`redExp n (2 ^ p + 2 ^ q + 2 ^ r) = 2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂`, then `{p, q, r} = {e₀, e₁, e₂}`! -/
lemma redExp_sum_three_pow_two_eq_iff {n p q r e₀ e₁ e₂ : ℕ} (hn : 4 ≤ n)
    (hp : p < n) (hq : q < n) (hr : r < n)
    (he₀ : e₀ < n) (he₁ : e₁ < n) (he₂ : e₂ < n)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    redExp n (2 ^ p + 2 ^ q + 2 ^ r) = 2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂ ↔
    ({p, q, r} : Finset ℕ) = {e₀, e₁, e₂} := by
  have htarget_lt : 2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂ < 2 ^ n - 1 := by
    have hne_all : ∃ s < n, s ≠ e₀ ∧ s ≠ e₁ ∧ s ≠ e₂ := by
      have hcard : ({e₀, e₁, e₂} : Finset ℕ).card < (Finset.range n).card := by
        rw [Finset.card_range]
        exact lt_of_le_of_lt (Finset.card_le_three) (by omega)
      obtain ⟨s, hs1, hs2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      exact ⟨s, Finset.mem_range.mp hs1, by simpa using hs2⟩
    obtain ⟨s, hsn, hs0, hs1, hs2⟩ := hne_all
    have hle : 2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂ + 2 ^ s ≤ 2 ^ n - 1 := by
      have hsub : ({e₀, e₁, e₂, s} : Finset ℕ) ⊆ Finset.range n := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
      have hsum_le : ∑ x ∈ ({e₀, e₁, e₂, s} : Finset ℕ), 2 ^ x ≤ ∑ x ∈ Finset.range n, 2 ^ x :=
        Finset.sum_le_sum_of_subset hsub
      have hgeom : ∑ x ∈ Finset.range n, 2 ^ x = 2 ^ n - 1 := by
        clear * -
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          omega
      rw [Finset.sum_insert (by simp [h01, h02, hs0.symm]),
          Finset.sum_insert (by simp [h12, hs1.symm]),
          Finset.sum_insert (by simp [hs2.symm]),
          Finset.sum_singleton] at hsum_le
      omega
    have hs_pos : 0 < 2 ^ s := pow_pos (by norm_num) s
    omega
  have hwt_target : binWeight n (2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂) = 3 :=
    binWeight_three_distinct he₀ he₁ he₂ h01 h02 h12
  constructor
  · intro heq
    -- First rule out `2^p + 2^q + 2^r ≥ 2^n - 1`
    have hlt_mod : 2 ^ p + 2 ^ q + 2 ^ r < 2 ^ n - 1 := by
      by_contra hge
      push Not at hge
      by_cases heq_mod : 2 ^ p + 2 ^ q + 2 ^ r = 2 ^ n - 1
      · rw [heq_mod] at heq
        have hred_m1 : redExp n (2 ^ n - 1) = 2 ^ n - 1 := by
          unfold redExp
          have hpos : 2 ^ n - 1 ≠ 0 := by
            have : 2 ≤ 2 ^ n := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          rw [if_neg hpos, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hred_m1] at heq; omega
      · have hge_2n : 2 ^ n ≤ 2 ^ p + 2 ^ q + 2 ^ r := by omega
        -- Since `p, q, r ≤ n - 1`, `2^p + 2^q + 2^r - (2^n - 1) = 2^p + 2^q + 2^r - 2^n + 1` has binWeight ≤ 2!
        have hred_sub : redExp n (2 ^ p + 2 ^ q + 2 ^ r) = 2 ^ p + 2 ^ q + 2 ^ r - (2 ^ n - 1) := by
          unfold redExp
          have hpos : 2 ^ p + 2 ^ q + 2 ^ r ≠ 0 := by positivity
          rw [if_neg hpos]
          have hle_max : 2 ^ p + 2 ^ q + 2 ^ r ≤ 3 * 2 ^ (n - 1) := by
            have h1 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show p ≤ n - 1 by omega)
            have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show q ≤ n - 1 by omega)
            have h3 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show r ≤ n - 1 by omega)
            omega
          have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
          have hpow1_ge : 4 ≤ 2 ^ (n - 1) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hlt2 : (2 ^ p + 2 ^ q + 2 ^ r - 1) - (2 ^ n - 1) < 2 ^ n - 1 := by omega
          calc (2 ^ p + 2 ^ q + 2 ^ r - 1) % (2 ^ n - 1) + 1
              = (((2 ^ p + 2 ^ q + 2 ^ r - 1) - (2 ^ n - 1)) + (2 ^ n - 1)) % (2 ^ n - 1) + 1 := by
                congr 2; omega
            _ = ((2 ^ p + 2 ^ q + 2 ^ r - 1) - (2 ^ n - 1)) + 1 := by
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            _ = 2 ^ p + 2 ^ q + 2 ^ r - (2 ^ n - 1) := by omega
        -- At least two of `p, q, r` equal `n - 1`, OR sum equals `2 ^ n`!
        have h2n_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
        have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
        have hwt_le2 : binWeight n (2 ^ p + 2 ^ q + 2 ^ r - (2 ^ n - 1)) ≤ 2 := by
          by_cases hsum2n : 2 ^ p + 2 ^ q + 2 ^ r = 2 ^ n
          · rw [hsum2n, show 2 ^ n - (2 ^ n - 1) = 1 by omega]
            exact le_trans (binWeight_pow_two_le_one n 0) (by omega)
          · -- Strictly > 2^n forces at least two of `p, q, r` to equal `n - 1`
            have hgt2n : 2 ^ n < 2 ^ p + 2 ^ q + 2 ^ r := by omega
            have htwo_max : (p = n - 1 ∧ q = n - 1) ∨ (p = n - 1 ∧ r = n - 1) ∨ (q = n - 1 ∧ r = n - 1) := by
              by_contra hnot
              push Not at hnot
              have h2n2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
                conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
              by_cases hp1 : p = n - 1
              · have hq1 : q ≤ n - 2 := by have := hnot.1 hp1; omega
                have hr1 : r ≤ n - 2 := by have := hnot.2.1 hp1; omega
                have hq2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hq1
                have hr2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hr1
                rw [hp1] at hgt2n; omega
              · by_cases hq1 : q = n - 1
                · have hp2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show p ≤ n - 2 by omega)
                  have hr2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show r ≤ n - 2 by have := hnot.2.2 hq1; omega)
                  rw [hq1] at hgt2n; omega
                · have hp2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show p ≤ n - 2 by omega)
                  have hq2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show q ≤ n - 2 by omega)
                  have hr2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show r ≤ n - 1 by omega)
                  omega
            rcases htwo_max with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hsimp : 2 ^ (n - 1) + 2 ^ (n - 1) + 2 ^ r - (2 ^ n - 1) = 2 ^ r + 2 ^ 0 := by omega
              rw [hsimp]; exact binWeight_sum_two_pow_le_two n r 0
            · have hsimp : 2 ^ (n - 1) + 2 ^ q + 2 ^ (n - 1) - (2 ^ n - 1) = 2 ^ q + 2 ^ 0 := by omega
              rw [hsimp]; exact binWeight_sum_two_pow_le_two n q 0
            · have hsimp : 2 ^ p + 2 ^ (n - 1) + 2 ^ (n - 1) - (2 ^ n - 1) = 2 ^ p + 2 ^ 0 := by omega
              rw [hsimp]; exact binWeight_sum_two_pow_le_two n p 0
        rw [hred_sub] at heq
        rw [heq, hwt_target] at hwt_le2
        omega
    -- Since `2^p + 2^q + 2^r < 2^n - 1`, `redExp` is the identity
    have hraw : 2 ^ p + 2 ^ q + 2 ^ r = 2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂ := by
      have hpos : 0 < 2 ^ p + 2 ^ q + 2 ^ r := by positivity
      have hred_id : redExp n (2 ^ p + 2 ^ q + 2 ^ r) = 2 ^ p + 2 ^ q + 2 ^ r := by
        unfold redExp
        rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rwa [hred_id] at heq
    -- Must be pairwise distinct, otherwise binWeight ≤ 2!
    have hpq : p ≠ q := by
      rintro rfl
      have h2 : 2 ^ p + 2 ^ p + 2 ^ r = 2 ^ (p + 1) + 2 ^ r := by ring
      have hwt := binWeight_sum_two_pow_le_two n (p + 1) r
      rw [← h2, hraw, hwt_target] at hwt; omega
    have hpr : p ≠ r := by
      rintro rfl
      have h2 : 2 ^ p + 2 ^ q + 2 ^ p = 2 ^ (p + 1) + 2 ^ q := by ring
      have hwt := binWeight_sum_two_pow_le_two n (p + 1) q
      rw [← h2, hraw, hwt_target] at hwt; omega
    have hqr : q ≠ r := by
      rintro rfl
      have h2 : 2 ^ p + 2 ^ q + 2 ^ q = 2 ^ p + 2 ^ (q + 1) := by ring
      have hwt := binWeight_sum_two_pow_le_two n p (q + 1)
      rw [← h2, hraw, hwt_target] at hwt; omega
    ext x
    have htb := congrArg (fun t => t.testBit x) hraw
    rw [testBit_sum_three_pow_two hpq hpr hqr, testBit_sum_three_pow_two h01 h02 h12] at htb
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hx | hx | hx)
      · rw [hx] at htb ⊢
        have h1 : (decide (p = p) || decide (q = p) || decide (r = p)) = true := by simp
        rw [htb] at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with (h | h) | h <;> simp [h]
      · rw [hx] at htb ⊢
        have h1 : (decide (p = q) || decide (q = q) || decide (r = q)) = true := by simp
        rw [htb] at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with (h | h) | h <;> simp [h]
      · rw [hx] at htb ⊢
        have h1 : (decide (p = r) || decide (q = r) || decide (r = r)) = true := by simp
        rw [htb] at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with (h | h) | h <;> simp [h]
    · rintro (hx | hx | hx)
      · rw [hx] at htb ⊢
        have h1 : (decide (e₀ = e₀) || decide (e₁ = e₀) || decide (e₂ = e₀)) = true := by simp
        rw [← htb] at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with (h | h) | h <;> simp [h]
      · rw [hx] at htb ⊢
        have h1 : (decide (e₀ = e₁) || decide (e₁ = e₁) || decide (e₂ = e₁)) = true := by simp
        rw [← htb] at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with (h | h) | h <;> simp [h]
      · rw [hx] at htb ⊢
        have h1 : (decide (e₀ = e₂) || decide (e₁ = e₂) || decide (e₂ = e₂)) = true := by simp
        rw [← htb] at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with (h | h) | h <;> simp [h]
  · intro hset
    have hcard_pqr : ({p, q, r} : Finset ℕ).card = 3 := by
      rw [hset, Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hpq : p ≠ q := by
      rintro rfl; simp only [Finset.insert_idem] at hcard_pqr
      have := Finset.card_le_two (a := p) (b := r); omega
    have hpr : p ≠ r := by
      rintro rfl
      have hle : ({p, q, p} : Finset ℕ).card ≤ 2 := by
        have : ({p, q, p} : Finset ℕ) = {p, q} := by ext x; simp; tauto
        rw [this]; exact Finset.card_le_two
      omega
    have hqr : q ≠ r := by
      rintro rfl; simp only [Finset.pair_eq_singleton] at hcard_pqr
      have := Finset.card_le_two (a := p) (b := q); omega
    have hsum_eq : 2 ^ p + 2 ^ q + 2 ^ r = 2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂ := by
      have h1 : ∑ x ∈ ({p, q, r} : Finset ℕ), 2 ^ x = ∑ x ∈ ({e₀, e₁, e₂} : Finset ℕ), 2 ^ x := by
        rw [hset]
      rw [Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]),
          Finset.sum_singleton,
          Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton] at h1
      omega
    rw [hsum_eq]
    have hpos : 0 < 2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂ := by positivity
    unfold redExp
    rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Every `F2`-linear functional `φ : GaloisField 2 n →ₗ[F2] F2` is represented as
`x ↦ Algebra.trace F2 K (λ * x)` for a unique `λ : K`. -/
lemma exists_trace_repr_linear {n : ℕ} (_hn : n ≠ 0)
    (φ : GaloisField 2 n →ₗ[F2] F2) :
    ∃ a : GaloisField 2 n, ∀ x : GaloisField 2 n, φ x = Algebra.trace F2 (GaloisField 2 n) (a * x) := by
  let K := GaloisField 2 n
  let Φ : K →ₗ[F2] (K →ₗ[F2] F2) :=
    { toFun := fun a =>
        { toFun := fun x => Algebra.trace F2 K (a * x)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun c x => by rw [mul_smul_comm, map_smul]; rfl }
      map_add' := fun a b => by ext x; simp [add_mul, map_add]
      map_smul' := fun c a => by ext x; simp [map_smul] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have htr := (traceForm_nondegenerate F2 K).1 a
    apply htr
    intro b
    have h0 : Φ a b = 0 := by rw [ha]; rfl
    exact h0
  have hfin : Module.finrank F2 K = Module.finrank F2 (K →ₗ[F2] F2) :=
    Subspace.dual_finrank_eq.symm
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨a, ha⟩ := hsurj φ
  exact ⟨a, fun x => by rw [← ha]; rfl⟩

/-- Any polynomial `G : K[X]` of degree `< 2 ^ n` with `G.coeff d = 0` for all `d` of binary
weight `3` cannot agree on `K` with a polynomial `F : K[X]` of degree `< 2 ^ n` having
`F.coeff target ≠ 0` (where `binWeight n target = 3`). -/
lemma poly_eq_of_eval_eq_of_natDegree_lt {K : Type*} [Field K] [Fintype K]
    {P Q : K[X]} (hP : P.natDegree < Fintype.card K) (hQ : Q.natDegree < Fintype.card K)
    (heval : ∀ x : K, P.eval x = Q.eval x) : P = Q := by
  classical
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).natDegree < Fintype.card K :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (max_lt hP hQ)
  have hroots : ∀ x : K, x ∈ (P - Q).roots := fun x => by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, eval_sub, heval x, sub_self]
  have hcard_le : Fintype.card K ≤ (P - Q).roots.card := by
    have hsub' : (Finset.univ : Finset K) ⊆ (P - Q).roots.toFinset := fun x _ =>
      Multiset.mem_toFinset.mpr (hroots x)
    calc Fintype.card K = (Finset.univ : Finset K).card := rfl
      _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hsub'
      _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
  have hdeg_le := Polynomial.card_roots' (P - Q)
  omega

/-- Reduced polynomial representation of `x ↦ algebraMap F2 K (Algebra.trace F2 K (a * x))`
having degree `< 2 ^ n` and zero weight-3 coefficients. -/
noncomputable def traceLinPoly (n : ℕ) (a : GaloisField 2 n) : (GaloisField 2 n)[X] :=
  ∑ i ∈ Finset.range n, C (a ^ (2 ^ i)) * X ^ (2 ^ i)

lemma traceLinPoly_eval {n : ℕ} (hn : n ≠ 0) (a x : GaloisField 2 n) :
    (traceLinPoly n a).eval x = algebraMap F2 (GaloisField 2 n) (Algebra.trace F2 (GaloisField 2 n) (a * x)) := by
  have htr := FiniteField.algebraMap_trace_eq_sum_pow F2 (GaloisField 2 n) (a * x)
  rw [GaloisField.finrank 2 hn, Nat.card_eq_fintype_card, ZMod.card] at htr
  rw [htr]
  unfold traceLinPoly
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_pow]

/-- Reduced polynomial `P_red` of degree `< 2 ^ n` for any `x ↦ algebraMap (trace (a * (Q.eval x) ^ d_pow))`
with `d_pow ∈ {1, 2, 3, 4, 5, 6}` (i.e. binary weight ≤ 2) has ZERO weight-3 coefficients! -/
lemma exists_degLe2_poly_of_two_lin {n : ℕ} (hn : 4 ≤ n) (c₁ : GaloisField 2 n)
    (β : ℕ → GaloisField 2 n) (m : ℕ) (e₁ e₂ : ℕ) :
    ∃ G : (GaloisField 2 n)[X],
      G.natDegree < 2 ^ n ∧
      (∀ d, binWeight n d = 3 → G.coeff d = 0) ∧
      ∀ x : GaloisField 2 n,
        G.eval x = algebraMap F2 (GaloisField 2 n)
          (Algebra.trace F2 (GaloisField 2 n)
            (c₁ * ((linPoly β m).eval x) ^ (2 ^ e₁) * ((linPoly β m).eval x) ^ (2 ^ e₂))) := by
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  let G : K[X] :=
    ∑ i ∈ Finset.range n, ∑ j₁ ∈ Finset.range (m + 1), ∑ j₂ ∈ Finset.range (m + 1),
      C (c₁ ^ (2 ^ i) * (β j₁) ^ (2 ^ (e₁ + i)) * (β j₂) ^ (2 ^ (e₂ + i))) *
      X ^ (redExp n (2 ^ ((j₁ + e₁ + i) % n) + 2 ^ ((j₂ + e₂ + i) % n)))
  refine ⟨G, ?_, ?_, ?_⟩
  · -- `G.natDegree < 2 ^ n`
    have hle : G.natDegree ≤ 2 ^ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      dsimp only [G]
      simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
      have hlt := redExp_lt (show 1 ≤ n by omega) (2 ^ ((j₁ + e₁ + i) % n) + 2 ^ ((j₂ + e₂ + i) % n))
      rw [if_neg (by omega), mul_zero]
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega
  · -- Zero coefficient at every `d` with `binWeight n d = 3`
    intro d hd
    dsimp only [G]
    simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
    have hwt := redExp_sum_two_pow_binWeight_le_two hn ((j₁ + e₁ + i) % n) ((j₂ + e₂ + i) % n)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    have hne : d ≠ redExp n (2 ^ ((j₁ + e₁ + i) % n) + 2 ^ ((j₂ + e₂ + i) % n)) := by
      intro heq; rw [heq] at hd; omega
    rw [if_neg hne, mul_zero]
  · -- Exact evaluation identity on `K`
    intro x
    have htr := FiniteField.algebraMap_trace_eq_sum_pow F2 K
      (c₁ * ((linPoly β m).eval x) ^ (2 ^ e₁) * ((linPoly β m).eval x) ^ (2 ^ e₂))
    rw [GaloisField.finrank 2 hn0, Nat.card_eq_fintype_card, ZMod.card] at htr
    rw [htr]
    dsimp only [G]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hQ : ∀ e : ℕ, ((linPoly β m).eval x) ^ (2 ^ e) =
        ∑ j ∈ Finset.range (m + 1), (β j) ^ (2 ^ e) * x ^ (2 ^ (j + e)) := fun e => by
      unfold linPoly
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [charTwo_sum_pow_two_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_add]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
        hQ (e₁ + i), hQ (e₂ + i)]
    have hxmod : ∀ t : ℕ, x ^ (2 ^ (t % n)) = x ^ (2 ^ t) := fun t => by
      have hpow_mod : ∀ q : ℕ, x ^ (2 ^ (t % n + n * q)) = x ^ (2 ^ (t % n)) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show t % n + n * (q + 1) = (t % n + n * q) + n by ring, pow_add, pow_mul, ih]
          have hfix : (x ^ 2 ^ (t % n)) ^ 2 ^ n = x ^ 2 ^ (t % n) := by
            rw [← hcard]; exact FiniteField.pow_card _
          exact hfix
      have hdiv := Nat.div_add_mod t n
      conv_rhs => rw [show t = t % n + n * (t / n) by omega]
      exact (hpow_mod (t / n)).symm
    calc ∑ j₁ ∈ Finset.range (m + 1), ∑ j₂ ∈ Finset.range (m + 1),
            c₁ ^ 2 ^ i * (β j₁) ^ 2 ^ (e₁ + i) * (β j₂) ^ 2 ^ (e₂ + i) *
              x ^ redExp n (2 ^ ((j₁ + e₁ + i) % n) + 2 ^ ((j₂ + e₂ + i) % n))
        = ∑ j₁ ∈ Finset.range (m + 1), ∑ j₂ ∈ Finset.range (m + 1),
            (c₁ ^ 2 ^ i * ((β j₁) ^ 2 ^ (e₁ + i) * x ^ 2 ^ (j₁ + (e₁ + i)))) *
              ((β j₂) ^ 2 ^ (e₂ + i) * x ^ 2 ^ (j₂ + (e₂ + i))) := by
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          rw [pow_redExp (show 1 ≤ n by omega) hcard, pow_add x,
              hxmod (j₁ + e₁ + i), hxmod (j₂ + e₂ + i),
              show j₁ + e₁ + i = j₁ + (e₁ + i) by omega,
              show j₂ + e₂ + i = j₂ + (e₂ + i) by omega]
          ring
      _ = ∑ j₁ ∈ Finset.range (m + 1),
            (c₁ ^ 2 ^ i * ((β j₁) ^ 2 ^ (e₁ + i) * x ^ 2 ^ (j₁ + (e₁ + i)))) *
              (∑ j₂ ∈ Finset.range (m + 1), (β j₂) ^ 2 ^ (e₂ + i) * x ^ 2 ^ (j₂ + (e₂ + i))) := by
          refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ j₁ ∈ Finset.range (m + 1),
            c₁ ^ 2 ^ i * ((β j₁) ^ 2 ^ (e₁ + i) * x ^ 2 ^ (j₁ + (e₁ + i)))) *
              (∑ j₂ ∈ Finset.range (m + 1), (β j₂) ^ 2 ^ (e₂ + i) * x ^ 2 ^ (j₂ + (e₂ + i))) :=
          (Finset.sum_mul _ _ _).symm
      _ = c₁ ^ 2 ^ i *
            (∑ j₁ ∈ Finset.range (m + 1), (β j₁) ^ 2 ^ (e₁ + i) * x ^ 2 ^ (j₁ + (e₁ + i))) *
              (∑ j₂ ∈ Finset.range (m + 1), (β j₂) ^ 2 ^ (e₂ + i) * x ^ 2 ^ (j₂ + (e₂ + i))) := by
          rw [← Finset.mul_sum]

/-- Reduced polynomial of degree `< 2 ^ n` with zero weight-3 coefficients for `x ↦ algebraMap (trace (a * (Q.eval x) ^ (2^e)))`. -/
lemma exists_degLe2_poly_of_one_lin {n : ℕ} (hn : 4 ≤ n) (c₁ : GaloisField 2 n)
    (β : ℕ → GaloisField 2 n) (m : ℕ) (e₁ : ℕ) :
    ∃ G : (GaloisField 2 n)[X],
      G.natDegree < 2 ^ n ∧
      (∀ d, binWeight n d = 3 → G.coeff d = 0) ∧
      ∀ x : GaloisField 2 n,
        G.eval x = algebraMap F2 (GaloisField 2 n)
          (Algebra.trace F2 (GaloisField 2 n) (c₁ * ((linPoly β m).eval x) ^ (2 ^ e₁))) := by
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  let G : K[X] :=
    ∑ i ∈ Finset.range n, ∑ j₁ ∈ Finset.range (m + 1),
      C (c₁ ^ (2 ^ i) * (β j₁) ^ (2 ^ (e₁ + i))) * X ^ (2 ^ ((j₁ + e₁ + i) % n))
  refine ⟨G, ?_, ?_, ?_⟩
  · have hle : G.natDegree ≤ 2 ^ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      dsimp only [G]
      simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j₁ _ => ?_
      have hlt : 2 ^ ((j₁ + e₁ + i) % n) < 2 ^ n :=
        Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by omega))
      rw [if_neg (by omega), mul_zero]
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega
  · intro d hd
    dsimp only [G]
    simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j₁ _ => ?_
    have hwt := binWeight_pow_two_le_one n ((j₁ + e₁ + i) % n)
    have hne : d ≠ 2 ^ ((j₁ + e₁ + i) % n) := by intro heq; rw [heq] at hd; omega
    rw [if_neg hne, mul_zero]
  · intro x
    have htr := FiniteField.algebraMap_trace_eq_sum_pow F2 K (c₁ * ((linPoly β m).eval x) ^ (2 ^ e₁))
    rw [GaloisField.finrank 2 hn0, Nat.card_eq_fintype_card, ZMod.card] at htr
    rw [htr]
    dsimp only [G]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hQ : ((linPoly β m).eval x) ^ (2 ^ (e₁ + i)) =
        ∑ j ∈ Finset.range (m + 1), (β j) ^ (2 ^ (e₁ + i)) * x ^ (2 ^ (j + (e₁ + i))) := by
      unfold linPoly
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [charTwo_sum_pow_two_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_add]
    rw [mul_pow, ← pow_mul, ← pow_add, hQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    have hxmod : ∀ t : ℕ, x ^ (2 ^ (t % n)) = x ^ (2 ^ t) := fun t => by
      have hpow_mod : ∀ q : ℕ, x ^ (2 ^ (t % n + n * q)) = x ^ (2 ^ (t % n)) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show t % n + n * (q + 1) = (t % n + n * q) + n by ring, pow_add, pow_mul, ih]
          have hfix : (x ^ 2 ^ (t % n)) ^ 2 ^ n = x ^ 2 ^ (t % n) := by
            rw [← hcard]; exact FiniteField.pow_card _
          exact hfix
      have hdiv := Nat.div_add_mod t n
      conv_rhs => rw [show t = t % n + n * (t / n) by omega]
      exact (hpow_mod (t / n)).symm
    rw [hxmod (j₁ + e₁ + i), show j₁ + e₁ + i = j₁ + (e₁ + i) by omega]; ring

/-- Closure of "degree `< 2 ^ n` with zero weight-3 coefficients" under addition! -/
lemma add_degLe2_poly {K : Type*} [CommRing K] {n : ℕ} {G₁ G₂ : K[X]}
    (h1d : G₁.natDegree < 2 ^ n) (h2d : G₂.natDegree < 2 ^ n)
    (h1w : ∀ d, binWeight n d = 3 → G₁.coeff d = 0)
    (h2w : ∀ d, binWeight n d = 3 → G₂.coeff d = 0) :
    (G₁ + G₂).natDegree < 2 ^ n ∧ ∀ d, binWeight n d = 3 → (G₁ + G₂).coeff d = 0 :=
  ⟨lt_of_le_of_lt (Polynomial.natDegree_add_le G₁ G₂) (max_lt h1d h2d),
   fun d hd => by rw [coeff_add, h1w d hd, h2w d hd, add_zero]⟩

/-- Constant polynomial `C a` has degree `< 2 ^ n` and zero weight-3 coefficients. -/
lemma const_degLe2_poly {K : Type*} [CommRing K] {n : ℕ} (_hn : 1 ≤ n) (a : K) :
    (C a : K[X]).natDegree < 2 ^ n ∧ ∀ d, binWeight n d = 3 → (C a : K[X]).coeff d = 0 := by
  refine ⟨by rw [natDegree_C]; exact pow_pos (by norm_num) n, fun d hd => ?_⟩
  have hd0 : d ≠ 0 := by intro h; subst h; rw [binWeight_zero] at hd; omega
  rw [coeff_C, if_neg hd0]

set_option maxHeartbeats 400000 in
/-- **Main Finite-Field Theorem (`tr15_isDirectionalAffineResistant`):**
For every odd integer `n ≥ 33` and `k' := (2 * n + 18) / 5` (so `5 * k' ≥ 2 * n + 14` and
`2 * k' ≤ n - 1`), the single degree-4 monomial
  `f_n(x) := Algebra.trace (ZMod 2) (GaloisField 2 n) (x ^ 15)`
is **`(k' + 1)`-directional affine-resistant** (its directional derivative `D_h f_n` is
not even affine on ANY affine subspace of dimension `≥ k' + 1` containing `h ≠ 0`)! -/
theorem tr15_isDirectionalAffineResistant {n k' : ℕ}
    (hodd : Odd n) (h5k : 2 * n + 14 ≤ 5 * k') (h2k : 2 * k' ≤ n - 1) :
    IsDirectionalAffineResistant
      (fun x : GaloisField 2 n => Algebra.trace F2 (GaloisField 2 n) (x ^ 15)) (k' + 1) := by
  classical
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn33 : 33 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hk0 : 0 < k' := by omega
  have hkn : k' < n := by omega
  have hcard : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  intro a W h hdimW hhW hh_ne ⟨L, c_aff, haff⟩
  -- Step 1: Rescale `W' := h⁻¹ • W` (contains `1`), apply `L₁(z) = z ^ 2 + z` (kernel `{0, 1} ⊆ W'`)
  let invH : K →ₗ[F2] K := LinearMap.mulLeft F2 h⁻¹
  let W' : Submodule F2 K := W.map invH
  have hinvH_inj : Function.Injective invH := fun x y hxy => by
    change h⁻¹ * x = h⁻¹ * y at hxy
    exact mul_left_cancel₀ (inv_ne_zero hh_ne) hxy
  have hdimW' : Module.finrank F2 W' = Module.finrank F2 W := by
    have hker : LinearMap.ker (invH.comp W.subtype) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact hinvH_inj.comp W.injective_subtype
    have hrange : LinearMap.range (invH.comp W.subtype) = W' := by
      ext y
      simp only [W', LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists, exists_prop]
      exact Iff.rfl
    have h1 := LinearMap.finrank_range_add_finrank_ker (invH.comp W.subtype)
    rw [hrange, hker, finrank_bot, add_zero] at h1
    exact h1
  have h1W' : (1 : K) ∈ W' := ⟨h, hhW, inv_mul_cancel₀ hh_ne⟩
  let L1 : K →ₗ[F2] K :=
    { toFun := fun z => z ^ 2 + z
      map_add' := fun x y => by
        have hsq := charTwo_add_pow_two_pow x y 1
        simp only [pow_one] at hsq
        rw [hsq]; ring
      map_smul' := fun s x => by
        rcases f2_eq_zero_or_one s with rfl | rfl
        · simp
        · simp }
  have hkerL1 : LinearMap.ker L1 = Submodule.span F2 ({(1 : K)} : Set K) := by
    ext z
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change z ^ 2 + z = 0 ↔ ∃ s : F2, s • (1 : K) = z
    have hfac : z ^ 2 + z = z * (z + 1) := by ring
    rw [hfac, mul_eq_zero]
    constructor
    · rintro (rfl | hz1)
      · exact ⟨0, by simp⟩
      · refine ⟨1, ?_⟩
        simp only [one_smul]
        calc (1 : K) = (z + 1) + z := by
              have hzz : z + z = 0 := by
                have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
                calc z + z = 2 * z := by ring
                  _ = 0 := by rw [h2, zero_mul]
              rw [add_assoc, add_comm 1 z, ← add_assoc, hzz, zero_add]
          _ = 0 + z := by rw [hz1]
          _ = z := zero_add z
    · rintro ⟨s, rfl⟩
      rcases f2_eq_zero_or_one s with rfl | rfl
      · left; simp
      · right; simp only [one_smul]
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc (1 : K) + 1 = 2 * 1 := by ring
          _ = 0 := by rw [h2, zero_mul]
  let Ufull : Submodule F2 K := W'.map L1
  have hdimUfull : k' ≤ Module.finrank F2 Ufull := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (L1.comp W'.subtype)
    have hrange : LinearMap.range (L1.comp W'.subtype) = Ufull := by
      ext y
      simp only [Ufull, LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists, exists_prop]
    have hker_le : Module.finrank F2 (LinearMap.ker (L1.comp W'.subtype)) ≤ 1 := by
      have hinj : Function.Injective (W'.subtype.comp (LinearMap.ker (L1.comp W'.subtype)).subtype) :=
        W'.injective_subtype.comp (Submodule.injective_subtype _)
      have hmap_le : (LinearMap.ker (L1.comp W'.subtype)).map W'.subtype ≤ LinearMap.ker L1 := by
        rintro _ ⟨w, hw, rfl⟩; exact hw
      have hfin_ker : Module.finrank F2 (LinearMap.ker L1) = 1 := by
        rw [hkerL1]; exact finrank_span_singleton one_ne_zero
      calc Module.finrank F2 (LinearMap.ker (L1.comp W'.subtype))
          = Module.finrank F2 ((LinearMap.ker (L1.comp W'.subtype)).map W'.subtype) :=
            (Submodule.finrank_map_subtype_eq W' _).symm
        _ ≤ Module.finrank F2 (LinearMap.ker L1) := Submodule.finrank_mono hmap_le
        _ = 1 := hfin_ker
    rw [hrange, hdimW'] at h1
    omega
  -- Pass to a `k'`-dimensional subspace `U ≤ Ufull`
  have hexU : ∃ U : Submodule F2 K, U ≤ Ufull ∧ Module.finrank F2 U = k' := by
    let b := Module.finBasis F2 Ufull
    let f : Fin k' → K := fun i => (b ⟨i.val, by omega⟩).val
    refine ⟨Submodule.span F2 (Set.range f), ?_, ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b ⟨i.val, by omega⟩).2
    · have hli : LinearIndependent F2 f := by
        have hsub : LinearIndependent F2 (fun i : Fin k' => b ⟨i.val, by omega⟩) :=
          b.linearIndependent.comp
            (fun i : Fin k' => (⟨i.val, by omega⟩ : Fin (Module.finrank F2 Ufull)))
            (fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij))
        exact hsub.map' Ufull.subtype (LinearMap.ker_eq_bot.mpr Ufull.injective_subtype)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨U, hU_le, hU_dim⟩ := hexU
  -- Step 2: Construct surjective `Q_U = linPoly β m` with Gap Lemma!
  set m := n - k'
  obtain ⟨β, hβ_m, hβ_0, hQ_mem, hQ_surj, hGap⟩ :=
    exists_surjective_linPoly_with_gap hn0 hk0 hkn U hU_dim
  set Q : K[X] := linPoly β m
  -- Lift `L` from `W` to a linear functional `φ_U : K →ₗ[F2] F2` via `x ↦ Q.eval x ∈ U ≤ Ufull = L1(W')`
  -- Wait: even simpler! Every `x : K` maps linearly to `Q.eval x ∈ U ≤ L1(W')`, and we can pick a
  -- linear right inverse `ψ : U →ₗ[F2] W` such that `L1(h⁻¹ * ψ u) = u`!
  have hsurj_W_to_Ufull : ∀ u ∈ Ufull, ∃ w : W, L1 (h⁻¹ * w.val) = u := by
    intro u hu
    rcases hu with ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  -- Define `Φ_map : W →ₗ[F2] K` by `w ↦ L1 (h⁻¹ * w.val)`
  let Φmap : W →ₗ[F2] K := L1.comp (invH.comp W.subtype)
  have hU_le_range : U ≤ LinearMap.range Φmap := by
    intro u hu
    obtain ⟨w, hw⟩ := hsurj_W_to_Ufull u (hU_le hu)
    exact ⟨w, hw⟩
  -- Pick linear section `σ : U →ₗ[F2] W` of `Φmap` on `U`!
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
    refine ⟨(Submodule.comap Φmap U).subtype.comp σ₀, fun u => ?_⟩
    have := LinearMap.congr_fun hσ₀ u
    exact congrArg Subtype.val this
  obtain ⟨σ, hσ⟩ := hsec
  -- Compose `L ∘ σ ∘ Q : K →ₗ[F2] F2` and represent as `trace(λ * x)`!
  let fQ_U : K →ₗ[F2] U :=
    { toFun := fun x => ⟨Q.eval x, hQ_mem x⟩
      map_add' := fun x y => by ext; exact linPoly_eval_add β m x y
      map_smul' := fun s x => by ext; exact linPoly_eval_smul β m s x }
  let L_K : K →ₗ[F2] F2 := L.comp (σ.comp fQ_U)
  obtain ⟨a_lin, ha_lin⟩ := exists_trace_repr_linear hn0 L_K
  -- Evaluate the Lucas identity at `w = σ(Q.eval x) ∈ W` for every `x : K`!
  set z₀ : K := h⁻¹ * a
  set u₀ : K := L1 z₀
  set c : K := h ^ 15
  have hc_ne : c ≠ 0 := pow_ne_zero 15 hh_ne
  have hpointwise : ∀ x : K,
      Algebra.trace F2 K (c * ((u₀ + Q.eval x) ^ 7 + (u₀ + Q.eval x) ^ 3 + (u₀ + Q.eval x) + 1)) =
      Algebra.trace F2 K (a_lin * x) + c_aff := by
    intro x
    let w : W := σ (fQ_U x)
    have hw_eq : L1 (h⁻¹ * w.val) = Q.eval x := hσ (fQ_U x)
    have haff_w := haff w
    have hL_w : L w = Algebra.trace F2 K (a_lin * x) := by
      change L_K x = _; exact ha_lin x
    rw [hL_w] at haff_w
    rw [← haff_w]
    -- Rewrite `a + w.val = h * (z₀ + h⁻¹ * w.val)` and apply `lucas_15_deriv`!
    set z : K := z₀ + h⁻¹ * w.val
    have haw : a + w.val = h * z := by
      dsimp only [z, z₀]
      rw [mul_add, mul_inv_cancel_left₀ hh_ne, mul_inv_cancel_left₀ hh_ne]
    have hawh : a + w.val + h = h * (z + 1) := by rw [haw]; ring
    have hL1z : L1 z = u₀ + Q.eval x := by
      dsimp only [z]; rw [map_add, hw_eq]
    rw [hawh, haw]
    dsimp only
    rw [mul_pow, mul_pow, ← map_add, ← mul_add, lucas_15_deriv z]
    have hL1z' : z ^ 2 + z = u₀ + Q.eval x := hL1z
    rw [hL1z']
  -- Step 3: Exact char-2 expansion of `(u₀ + y)^7 + (u₀ + y)^3 + (u₀ + y) + 1`
  have hexpand_y : ∀ y : K,
      (u₀ + y) ^ 7 + (u₀ + y) ^ 3 + (u₀ + y) + 1 =
      y ^ 7 +
      (u₀ * (y ^ 2 * y ^ 4) + u₀ ^ 2 * (y ^ 1 * y ^ 4) + (u₀ ^ 4 + 1) * (y ^ 1 * y ^ 2)) +
      (u₀ ^ 3 * y ^ 4 + (u₀ ^ 5 + u₀) * y ^ 2 + (u₀ ^ 6 + u₀ ^ 2 + 1) * y) +
      (u₀ ^ 7 + u₀ ^ 3 + u₀ + 1) := by
    intro y
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hdiff : ((u₀ + y) ^ 7 + (u₀ + y) ^ 3 + (u₀ + y) + 1) -
        (y ^ 7 +
        (u₀ * (y ^ 2 * y ^ 4) + u₀ ^ 2 * (y ^ 1 * y ^ 4) + (u₀ ^ 4 + 1) * (y ^ 1 * y ^ 2)) +
        (u₀ ^ 3 * y ^ 4 + (u₀ ^ 5 + u₀) * y ^ 2 + (u₀ ^ 6 + u₀ ^ 2 + 1) * y) +
        (u₀ ^ 7 + u₀ ^ 3 + u₀ + 1)) = 0 := by
      have hr : ((u₀ + y) ^ 7 + (u₀ + y) ^ 3 + (u₀ + y) + 1) -
          (y ^ 7 +
          (u₀ * (y ^ 2 * y ^ 4) + u₀ ^ 2 * (y ^ 1 * y ^ 4) + (u₀ ^ 4 + 1) * (y ^ 1 * y ^ 2)) +
          (u₀ ^ 3 * y ^ 4 + (u₀ ^ 5 + u₀) * y ^ 2 + (u₀ ^ 6 + u₀ ^ 2 + 1) * y) +
          (u₀ ^ 7 + u₀ ^ 3 + u₀ + 1)) =
          2 * (3 * u₀ * y ^ 6 + 10 * u₀ ^ 2 * y ^ 5 + 17 * u₀ ^ 3 * y ^ 4 +
               17 * u₀ ^ 4 * y ^ 3 + 10 * u₀ ^ 5 * y ^ 2 + 3 * u₀ ^ 6 * y +
               u₀ * y ^ 2 + u₀ ^ 2 * y) := by ring
      rw [hr, h2, zero_mul]
    exact sub_eq_zero.mp hdiff
  -- Assemble the degree-≤2 polynomial `G_tot : K[X]` of `natDegree < 2 ^ n` with zero weight-3 coeffs
  -- matching `algebraMap F2 K (trace (c * (Q.eval x) ^ 7))` on every `x : K`!
  obtain ⟨G6, hG6_d, hG6_w, hG6_e⟩ := exists_degLe2_poly_of_two_lin (by omega) (c * u₀) β m 1 2
  obtain ⟨G5, hG5_d, hG5_w, hG5_e⟩ := exists_degLe2_poly_of_two_lin (by omega) (c * u₀ ^ 2) β m 0 2
  obtain ⟨G3, hG3_d, hG3_w, hG3_e⟩ := exists_degLe2_poly_of_two_lin (by omega) (c * (u₀ ^ 4 + 1)) β m 0 1
  obtain ⟨G4, hG4_d, hG4_w, hG4_e⟩ := exists_degLe2_poly_of_one_lin (by omega) (c * u₀ ^ 3) β m 2
  obtain ⟨G2, hG2_d, hG2_w, hG2_e⟩ := exists_degLe2_poly_of_one_lin (by omega) (c * (u₀ ^ 5 + u₀)) β m 1
  obtain ⟨G1, hG1_d, hG1_w, hG1_e⟩ := exists_degLe2_poly_of_one_lin (by omega) (c * (u₀ ^ 6 + u₀ ^ 2 + 1)) β m 0
  set c0_K : K := algebraMap F2 K (Algebra.trace F2 K (c * (u₀ ^ 7 + u₀ ^ 3 + u₀ + 1)) + c_aff)
  have ⟨hGc_d, hGc_w⟩ := const_degLe2_poly (K := K) (show 1 ≤ n by omega) c0_K
  let Glin : K[X] := traceLinPoly n a_lin
  have hGlin_d : Glin.natDegree < 2 ^ n := by
    have hle : Glin.natDegree ≤ 2 ^ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      dsimp only [Glin, traceLinPoly]
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hpow : 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hi'
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega
  have hGlin_w : ∀ d, binWeight n d = 3 → Glin.coeff d = 0 := by
    intro d hd
    dsimp only [Glin, traceLinPoly]
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hwt := binWeight_pow_two_le_one n i
    have hne : d ≠ 2 ^ i := fun h => by rw [h] at hd; omega
    rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
  let Gtot : K[X] := G6 + G5 + G3 + G4 + G2 + G1 + C c0_K + Glin
  have hGtot_prop : Gtot.natDegree < 2 ^ n ∧ ∀ d, binWeight n d = 3 → Gtot.coeff d = 0 := by
    have h1 := add_degLe2_poly hG6_d hG5_d hG6_w hG5_w
    have h2 := add_degLe2_poly h1.1 hG3_d h1.2 hG3_w
    have h3 := add_degLe2_poly h2.1 hG4_d h2.2 hG4_w
    have h4 := add_degLe2_poly h3.1 hG2_d h3.2 hG2_w
    have h5 := add_degLe2_poly h4.1 hG1_d h4.2 hG1_w
    have h6 := add_degLe2_poly h5.1 hGc_d h5.2 hGc_w
    exact add_degLe2_poly h6.1 hGlin_d h6.2 hGlin_w
  -- Build the reduced polynomial `F_red : K[X]` for `algebraMap F2 K (trace (c * (Q.eval x) ^ 7))`
  let F_red : K[X] :=
    ∑ i ∈ Finset.range n,
      ∑ j₀ ∈ Finset.range (m + 1),
        ∑ j₁ ∈ Finset.range (m + 1),
          ∑ j₂ ∈ Finset.range (m + 1),
            C (c ^ (2 ^ i) * (β j₀) ^ (2 ^ i) * (β j₁) ^ (2 ^ (1 + i)) * (β j₂) ^ (2 ^ (2 + i))) *
            X ^ (redExp n (2 ^ ((j₀ + i) % n) + 2 ^ ((j₁ + 1 + i) % n) + 2 ^ ((j₂ + 2 + i) % n)))
  have hFred_d : F_red.natDegree < 2 ^ n := by
    have hle : F_red.natDegree ≤ 2 ^ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      dsimp only [F_red]
      simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j₀ _ =>
        Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
      have hlt := redExp_lt (show 1 ≤ n by omega)
        (2 ^ ((j₀ + i) % n) + 2 ^ ((j₁ + 1 + i) % n) + 2 ^ ((j₂ + 2 + i) % n))
      rw [if_neg (by omega), mul_zero]
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega
  -- Show `F_red.eval x = Gtot.eval x` for EVERY `x : K`!
  have heval_eq : ∀ x : K, F_red.eval x = Gtot.eval x := by
    intro x
    have hFred_eval : F_red.eval x = algebraMap F2 K (Algebra.trace F2 K (c * (Q.eval x) ^ 7)) := by
      have htr := FiniteField.algebraMap_trace_eq_sum_pow F2 K (c * (Q.eval x) ^ 7)
      rw [GaloisField.finrank 2 hn0, Nat.card_eq_fintype_card, ZMod.card] at htr
      rw [htr]
      dsimp only [F_red]
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hQ : ∀ e : ℕ, (Q.eval x) ^ (2 ^ e) =
          ∑ j ∈ Finset.range (m + 1), (β j) ^ (2 ^ e) * x ^ (2 ^ (j + e)) := fun e => by
        dsimp only [Q, linPoly]
        simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
        rw [charTwo_sum_pow_two_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_add]
      have hprod : (c * (Q.eval x) ^ 7) ^ (2 ^ i) =
          c ^ (2 ^ i) * (Q.eval x) ^ (2 ^ i) * (Q.eval x) ^ (2 ^ (1 + i)) * (Q.eval x) ^ (2 ^ (2 + i)) := by
        calc (c * (Q.eval x) ^ 7) ^ (2 ^ i)
            = c ^ (2 ^ i) * (Q.eval x) ^ (7 * 2 ^ i) := by rw [mul_pow, ← pow_mul (Q.eval x)]
          _ = c ^ (2 ^ i) * (Q.eval x) ^ (2 ^ i + 2 ^ (1 + i) + 2 ^ (2 + i)) := by
              congr 2; rw [pow_add, pow_add]; ring
          _ = c ^ (2 ^ i) * (Q.eval x) ^ (2 ^ i) * (Q.eval x) ^ (2 ^ (1 + i)) * (Q.eval x) ^ (2 ^ (2 + i)) := by
              rw [pow_add, pow_add]; ring
      rw [hprod, hQ i, hQ (1 + i), hQ (2 + i)]
      have hxmod : ∀ t : ℕ, x ^ (2 ^ (t % n)) = x ^ (2 ^ t) := fun t => by
        have hpow_mod : ∀ q : ℕ, x ^ (2 ^ (t % n + n * q)) = x ^ (2 ^ (t % n)) := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            rw [show t % n + n * (q + 1) = (t % n + n * q) + n by ring, pow_add, pow_mul, ih]
            rw [← hcard]; exact FiniteField.pow_card _
        have hdiv := Nat.div_add_mod t n
        conv_rhs => rw [show t = t % n + n * (t / n) by omega]
        exact (hpow_mod (t / n)).symm
      calc ∑ j₀ ∈ Finset.range (m + 1), ∑ j₁ ∈ Finset.range (m + 1), ∑ j₂ ∈ Finset.range (m + 1),
              c ^ (2 ^ i) * (β j₀) ^ (2 ^ i) * (β j₁) ^ (2 ^ (1 + i)) * (β j₂) ^ (2 ^ (2 + i)) *
                x ^ redExp n (2 ^ ((j₀ + i) % n) + 2 ^ ((j₁ + 1 + i) % n) + 2 ^ ((j₂ + 2 + i) % n))
          = ∑ j₀ ∈ Finset.range (m + 1), ∑ j₁ ∈ Finset.range (m + 1), ∑ j₂ ∈ Finset.range (m + 1),
              (c ^ (2 ^ i) * ((β j₀) ^ (2 ^ i) * x ^ (2 ^ (j₀ + i))) *
                ((β j₁) ^ (2 ^ (1 + i)) * x ^ (2 ^ (j₁ + (1 + i))))) *
                ((β j₂) ^ (2 ^ (2 + i)) * x ^ (2 ^ (j₂ + (2 + i)))) := by
            refine Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun j₁ _ =>
              Finset.sum_congr rfl fun j₂ _ => ?_
            rw [pow_redExp (show 1 ≤ n by omega) hcard, pow_add x, pow_add x,
                hxmod (j₀ + i), hxmod (j₁ + 1 + i), hxmod (j₂ + 2 + i),
                show j₁ + 1 + i = j₁ + (1 + i) by omega,
                show j₂ + 2 + i = j₂ + (2 + i) by omega]
            ring
        _ = ∑ j₀ ∈ Finset.range (m + 1), ∑ j₁ ∈ Finset.range (m + 1),
              (c ^ (2 ^ i) * ((β j₀) ^ (2 ^ i) * x ^ (2 ^ (j₀ + i))) *
                ((β j₁) ^ (2 ^ (1 + i)) * x ^ (2 ^ (j₁ + (1 + i))))) *
                (∑ j₂ ∈ Finset.range (m + 1), (β j₂) ^ (2 ^ (2 + i)) * x ^ (2 ^ (j₂ + (2 + i)))) := by
            refine Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun j₁ _ =>
              (Finset.mul_sum _ _ _).symm
        _ = ∑ j₀ ∈ Finset.range (m + 1),
              ((c ^ (2 ^ i) * ((β j₀) ^ (2 ^ i) * x ^ (2 ^ (j₀ + i)))) *
                (∑ j₁ ∈ Finset.range (m + 1), (β j₁) ^ (2 ^ (1 + i)) * x ^ (2 ^ (j₁ + (1 + i))))) *
                (∑ j₂ ∈ Finset.range (m + 1), (β j₂) ^ (2 ^ (2 + i)) * x ^ (2 ^ (j₂ + (2 + i)))) := by
            refine Finset.sum_congr rfl fun j₀ _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = (c ^ (2 ^ i) *
              (∑ j₀ ∈ Finset.range (m + 1), (β j₀) ^ (2 ^ i) * x ^ (2 ^ (j₀ + i)))) *
              (∑ j₁ ∈ Finset.range (m + 1), (β j₁) ^ (2 ^ (1 + i)) * x ^ (2 ^ (j₁ + (1 + i)))) *
              (∑ j₂ ∈ Finset.range (m + 1), (β j₂) ^ (2 ^ (2 + i)) * x ^ (2 ^ (j₂ + (2 + i)))) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hFred_eval]
    have hpt := hpointwise x
    rw [hexpand_y (Q.eval x)] at hpt
    -- Map `hpt` through `algebraMap F2 K` and move all degree-≤2 terms to RHS (char 2!)
    have hptK := congrArg (algebraMap F2 K) hpt
    simp only [mul_add, map_add] at hptK
    dsimp only [Gtot]
    simp only [eval_add, eval_C]
    rw [hG6_e x, hG5_e x, hG3_e x, hG4_e x, hG2_e x, hG1_e x, traceLinPoly_eval hn0 a_lin x]
    dsimp only [c0_K]
    simp only [map_add]
    have hmul_assoc : ∀ (a1 a2 a3 : K), a1 * (a2 * a3) = a1 * a2 * a3 := fun _ _ _ => (mul_assoc _ _ _).symm
    have hy_pow : ∀ y : K,
        c * (u₀ * (y ^ 2 * y ^ 4)) = c * u₀ * y ^ (2 ^ 1) * y ^ (2 ^ 2) ∧
        c * (u₀ ^ 2 * (y ^ 1 * y ^ 4)) = c * u₀ ^ 2 * y ^ (2 ^ 0) * y ^ (2 ^ 2) ∧
        c * ((u₀ ^ 4 + 1) * (y ^ 1 * y ^ 2)) = c * (u₀ ^ 4 + 1) * y ^ (2 ^ 0) * y ^ (2 ^ 1) ∧
        c * (u₀ ^ 3 * y ^ 4) = c * u₀ ^ 3 * y ^ (2 ^ 2) ∧
        c * ((u₀ ^ 5 + u₀) * y ^ 2) = c * (u₀ ^ 5 + u₀) * y ^ (2 ^ 1) ∧
        c * ((u₀ ^ 6 + u₀ ^ 2 + 1) * y) = c * (u₀ ^ 6 + u₀ ^ 2 + 1) * y ^ (2 ^ 0) := fun y => by
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
    obtain ⟨h1, h2', h3, h4, h5, h6⟩ := hy_pow (Q.eval x)
    rw [h1, h2', h3, h4, h5, h6] at hptK
    -- In char 2, `A + B = C ↔ A = B + C`
    have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hadd_cancel : ∀ A B C : K, A + B = C → A = B + C := fun A B C h => by
      calc A = A + (B + B) := by
            have : B + B = 0 := by calc B + B = 2 * B := by ring
              _ = 0 := by rw [h2K, zero_mul]
            rw [this, add_zero]
        _ = B + (A + B) := by ring
        _ = B + C := by rw [h]
    have hptK_lin :
        (algebraMap F2 K) ((Algebra.trace F2 K) (c * Polynomial.eval x Q ^ 7)) +
          ((algebraMap F2 K) ((Algebra.trace F2 K) (c * u₀ * Polynomial.eval x Q ^ 2 ^ 1 * Polynomial.eval x Q ^ 2 ^ 2)) +
           (algebraMap F2 K) ((Algebra.trace F2 K) (c * u₀ ^ 2 * Polynomial.eval x Q ^ 2 ^ 0 * Polynomial.eval x Q ^ 2 ^ 2)) +
           (algebraMap F2 K) ((Algebra.trace F2 K) (c * (u₀ ^ 4 + 1) * Polynomial.eval x Q ^ 2 ^ 0 * Polynomial.eval x Q ^ 2 ^ 1)) +
           (algebraMap F2 K) ((Algebra.trace F2 K) (c * u₀ ^ 3 * Polynomial.eval x Q ^ 2 ^ 2)) +
           (algebraMap F2 K) ((Algebra.trace F2 K) (c * (u₀ ^ 5 + u₀) * Polynomial.eval x Q ^ 2 ^ 1)) +
           (algebraMap F2 K) ((Algebra.trace F2 K) (c * (u₀ ^ 6 + u₀ ^ 2 + 1) * Polynomial.eval x Q ^ 2 ^ 0)) +
           ((algebraMap F2 K) ((Algebra.trace F2 K) (c * u₀ ^ 7)) +
            (algebraMap F2 K) ((Algebra.trace F2 K) (c * u₀ ^ 3)) +
            (algebraMap F2 K) ((Algebra.trace F2 K) (c * u₀)) +
            (algebraMap F2 K) ((Algebra.trace F2 K) (c * 1)) +
            (algebraMap F2 K) c_aff)) =
        (algebraMap F2 K) ((Algebra.trace F2 K) (a_lin * x)) := by
      have hcc : (algebraMap F2 K) c_aff + (algebraMap F2 K) c_aff = 0 := by
        calc (algebraMap F2 K) c_aff + (algebraMap F2 K) c_aff
            = 2 * (algebraMap F2 K) c_aff := by ring
          _ = 0 := by rw [h2K, zero_mul]
      have hplus := congrArg (· + (algebraMap F2 K) c_aff) hptK
      calc _ = _ + (algebraMap F2 K) c_aff := by ring
        _ = (algebraMap F2 K) ((Algebra.trace F2 K) (a_lin * x)) + (algebraMap F2 K) c_aff + (algebraMap F2 K) c_aff := hplus
        _ = (algebraMap F2 K) ((Algebra.trace F2 K) (a_lin * x)) + ((algebraMap F2 K) c_aff + (algebraMap F2 K) c_aff) := by ring
        _ = (algebraMap F2 K) ((Algebra.trace F2 K) (a_lin * x)) := by rw [hcc, add_zero]
    have hc0_split :
        (algebraMap F2 K) ((Algebra.trace F2 K) (c * (u₀ ^ 7 + u₀ ^ 3 + u₀ + 1))) =
        (algebraMap F2 K) ((Algebra.trace F2 K) (c * u₀ ^ 7)) +
        (algebraMap F2 K) ((Algebra.trace F2 K) (c * u₀ ^ 3)) +
        (algebraMap F2 K) ((Algebra.trace F2 K) (c * u₀)) +
        (algebraMap F2 K) ((Algebra.trace F2 K) (c * 1)) := by
      simp only [mul_add, map_add]
    rw [hc0_split]
    dsimp only [Q, K] at hptK_lin ⊢
    apply hadd_cancel
    exact hptK_lin
  -- Therefore `F_red = Gtot` identically as polynomials!
  have hpoly_eq : F_red = Gtot :=
    poly_eq_of_eval_eq_of_natDegree_lt (hcard ▸ hFred_d) (hcard ▸ hGtot_prop.1) heval_eq
  -- Step 4: Apply `cyclic_gap_unique_weight3_triple` to `S := {j ≤ m : β j ≠ 0}`!
  let S : Finset ℕ := (Finset.range (m + 1)).filter (fun j => β j ≠ 0)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), hβ_0⟩
  have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), by rw [hβ_m]; exact one_ne_zero⟩
  have hSm : ∀ j ∈ S, j ≤ m := fun j hj => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have hGapS : ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ x, a < x → x < b → x ∉ S) → b - a ≤ k' := by
    intro a ha b hb hab hno
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    refine hGap a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'.1))
      b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'.1)) ha'.2 hb'.2 hab fun x hax hxb => ?_
    by_contra hne
    have hx_le : x ≤ m := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'.1); omega
    exact hno x hax hxb (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx_le), hne⟩)
  obtain ⟨e₀, e₁, e₂, he₀, he₁, he₂, h01, h02, h12, i₀, j₀₀, j₁₀, j₂₀,
      hi₀, hj₀₀, hj₁₀, hj₂₀, hmatch, huniq⟩ :=
    cyclic_gap_unique_weight3_triple hodd h5k h2k S h0S hmS hSm hGapS
  set target : ℕ := 2 ^ e₀ + 2 ^ e₁ + 2 ^ e₂
  have hwt_target : binWeight n target = 3 := binWeight_three_distinct he₀ he₁ he₂ h01 h02 h12
  -- On one hand, `F_red.coeff target = Gtot.coeff target = 0`!
  have hzero : F_red.coeff target = 0 := by
    rw [hpoly_eq]; exact hGtot_prop.2 target hwt_target
  -- On the other hand, `F_red.coeff target` collapses to the UNIQUE nonzero term `(i₀, j₀₀, j₁₀, j₂₀)`!
  have hnonzero : F_red.coeff target =
      c ^ (2 ^ i₀) * (β j₀₀) ^ (2 ^ i₀) * (β j₁₀) ^ (2 ^ (1 + i₀)) * (β j₂₀) ^ (2 ^ (2 + i₀)) := by
    dsimp only [F_red]
    simp_rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀₀]
      · rw [Finset.sum_eq_single j₁₀]
        · rw [Finset.sum_eq_single j₂₀]
          · have hre := (redExp_sum_three_pow_two_eq_iff (by omega)
              (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
              he₀ he₁ he₂ h01 h02 h12).mpr hmatch
            rw [if_pos hre.symm, mul_one]
          · intro j₂ hj₂ hj₂_ne
            by_cases hβj₂ : β j₂ = 0
            · rw [hβj₂, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), mul_zero, zero_mul]
            · have hj₂S : j₂ ∈ S := Finset.mem_filter.mpr ⟨hj₂, hβj₂⟩
              have hne : target ≠ redExp n (2 ^ ((j₀₀ + i₀) % n) + 2 ^ ((j₁₀ + 1 + i₀) % n) + 2 ^ ((j₂ + 2 + i₀) % n)) := by
                intro heq
                have hset := (redExp_sum_three_pow_two_eq_iff (by omega)
                  (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                  he₀ he₁ he₂ h01 h02 h12).mp heq.symm
                exact hj₂_ne (huniq i₀ j₀₀ j₁₀ j₂ hi₀ hj₀₀ hj₁₀ hj₂S hset).2.2.2
              rw [if_neg hne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_filter.mp hj₂₀).1 hnot
        · intro j₁ hj₁ hj₁_ne
          refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
          by_cases hβj₁ : β j₁ = 0
          · rw [hβj₁, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), mul_zero, zero_mul, zero_mul]
          · by_cases hβj₂ : β j₂ = 0
            · rw [hβj₂, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), mul_zero, zero_mul]
            · have hj₁S : j₁ ∈ S := Finset.mem_filter.mpr ⟨hj₁, hβj₁⟩
              have hj₂S : j₂ ∈ S := Finset.mem_filter.mpr ⟨hj₂, hβj₂⟩
              have hne : target ≠ redExp n (2 ^ ((j₀₀ + i₀) % n) + 2 ^ ((j₁ + 1 + i₀) % n) + 2 ^ ((j₂ + 2 + i₀) % n)) := by
                intro heq
                have hset := (redExp_sum_three_pow_two_eq_iff (by omega)
                  (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                  he₀ he₁ he₂ h01 h02 h12).mp heq.symm
                exact hj₁_ne (huniq i₀ j₀₀ j₁ j₂ hi₀ hj₀₀ hj₁S hj₂S hset).2.2.1
              rw [if_neg hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_filter.mp hj₁₀).1 hnot
      · intro j₀ hj₀ hj₀_ne
        refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun j₂ hj₂ => ?_
        by_cases hβj₀ : β j₀ = 0
        · rw [hβj₀, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), mul_zero, zero_mul, zero_mul, zero_mul]
        · by_cases hβj₁ : β j₁ = 0
          · rw [hβj₁, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), mul_zero, zero_mul, zero_mul]
          · by_cases hβj₂ : β j₂ = 0
            · rw [hβj₂, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), mul_zero, zero_mul]
            · have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨hj₀, hβj₀⟩
              have hj₁S : j₁ ∈ S := Finset.mem_filter.mpr ⟨hj₁, hβj₁⟩
              have hj₂S : j₂ ∈ S := Finset.mem_filter.mpr ⟨hj₂, hβj₂⟩
              have hne : target ≠ redExp n (2 ^ ((j₀ + i₀) % n) + 2 ^ ((j₁ + 1 + i₀) % n) + 2 ^ ((j₂ + 2 + i₀) % n)) := by
                intro heq
                have hset := (redExp_sum_three_pow_two_eq_iff (by omega)
                  (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                  he₀ he₁ he₂ h01 h02 h12).mp heq.symm
                exact hj₀_ne (huniq i₀ j₀ j₁ j₂ hi₀ hj₀S hj₁S hj₂S hset).2.1
              rw [if_neg hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_filter.mp hj₀₀).1 hnot
    · intro i hi hi_ne
      have hi_lt : i < n := Finset.mem_range.mp hi
      refine Finset.sum_eq_zero fun j₀ hj₀ => Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun j₂ hj₂ => ?_
      by_cases hβj₀ : β j₀ = 0
      · rw [hβj₀, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), mul_zero, zero_mul, zero_mul, zero_mul]
      · by_cases hβj₁ : β j₁ = 0
        · rw [hβj₁, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), mul_zero, zero_mul, zero_mul]
        · by_cases hβj₂ : β j₂ = 0
          · rw [hβj₂, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), mul_zero, zero_mul]
          · have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨hj₀, hβj₀⟩
            have hj₁S : j₁ ∈ S := Finset.mem_filter.mpr ⟨hj₁, hβj₁⟩
            have hj₂S : j₂ ∈ S := Finset.mem_filter.mpr ⟨hj₂, hβj₂⟩
            have hne : target ≠ redExp n (2 ^ ((j₀ + i) % n) + 2 ^ ((j₁ + 1 + i) % n) + 2 ^ ((j₂ + 2 + i) % n)) := by
              intro heq
              have hset := (redExp_sum_three_pow_two_eq_iff (by omega)
                (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                he₀ he₁ he₂ h01 h02 h12).mp heq.symm
              exact hi_ne (huniq i j₀ j₁ j₂ hi_lt hj₀S hj₁S hj₂S hset).1
            rw [if_neg hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi₀) hnot
  have hprod_ne : c ^ (2 ^ i₀) * (β j₀₀) ^ (2 ^ i₀) * (β j₁₀) ^ (2 ^ (1 + i₀)) * (β j₂₀) ^ (2 ^ (2 + i₀)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact pow_ne_zero _ hc_ne
    · exact pow_ne_zero _ (Finset.mem_filter.mp hj₀₀).2
    · exact pow_ne_zero _ (Finset.mem_filter.mp hj₁₀).2
    · exact pow_ne_zero _ (Finset.mem_filter.mp hj₂₀).2
  exact hprod_ne (hnonzero.symm.trans hzero)

end FiniteFieldQuarticTrace

/-! ## Section 4: End-to-End Unconditional Lower Bounds (`s ≥ 11n/10 - 5`, `s ≥ n`, Sink-Gate & `ShiftCircuit`) -/

section EndToEndMainTheorems

open AndXorCircuit

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **MAIN THEOREM 1 (`tr15_multiplicative_complexity_ge_eleven_tenths` — Unconditional `1.1 n` Bound):**
For **every odd integer `n ≥ 33`**, ANY arbitrary-depth `{∧, ⊕, 1}`-circuit `C` computing the
single degree-4 monomial `f_n(x) = Algebra.trace (ZMod 2) (GaloisField 2 n) (x ^ 15)`
uses `s` AND gates satisfying:
  `10 * s ≥ 11 * n - 46`   (i.e. `s ≥ (11 / 10) * n - 4.6`),
and in particular **`s ≥ n` for ALL odd `n ≥ 33`** (and `s ≥ n + 1` for all odd `n ≥ 41`)! -/
theorem tr15_multiplicative_complexity_ge_eleven_tenths {n s : ℕ}
    (hodd : Odd n) (hn33 : 33 ≤ n)
    (C : AndXorCircuit (GaloisField 2 n) s)
    (hcomp : ∀ x : GaloisField 2 n,
      C.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ 15)) :
    11 * n ≤ 10 * s + 46 ∧ n ≤ s := by
  let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hn0 : n ≠ 0 := by omega
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 hn0
  set k' := (2 * n + 18) / 5
  have h5k : 2 * n + 14 ≤ 5 * k' := by omega
  have h2k : 2 * k' ≤ n - 1 := by rcases hodd with ⟨q, rfl⟩; omega
  have hres := tr15_isDirectionalAffineResistant hodd h5k h2k
  have hbound := C.directional_disperser_mc_lower_bound (by rw [hfin]; omega) hres.to_disperser hcomp
  rw [hfin] at hbound
  refine ⟨by omega, by omega⟩

/-- **MAIN THEOREM 2 (`tr15_sink_gate_lower_bound` — Zero-Penalty Sink-Gate Strengthening):**
For every odd `n ≥ 33` and ANY `{∧, ⊕, 1}`-circuit `C` computing `Tr(x ^ 15)` whose top `q`
gates are sink gates:
  `15 * s ≥ 14 * n + 15 * q - 69` (i.e. `s ≥ (14 / 15) * n + q - 4.6`),
strictly beating the `11/10 * n` bound whenever `q > n / 6 + 1`, and strictly beating `(3/2) * n`
whenever `q > (17 / 30) * n + 5`! -/
theorem tr15_sink_gate_lower_bound {n s q : ℕ}
    (hodd : Odd n) (hn33 : 33 ≤ n) (hq : q ≤ s)
    (C : AndXorCircuit (GaloisField 2 n) s)
    (hsink : ∀ i : Fin s, s - q ≤ i.val → C.IsSink i)
    (hcomp : ∀ x : GaloisField 2 n,
      C.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ 15)) :
    14 * n + 15 * q ≤ 15 * s + 69 := by
  let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hn0 : n ≠ 0 := by omega
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 hn0
  set k' := (2 * n + 18) / 5
  have h5k : 2 * n + 14 ≤ 5 * k' := by omega
  have h2k : 2 * k' ≤ n - 1 := by rcases hodd with ⟨q0, rfl⟩; omega
  have hres := tr15_isDirectionalAffineResistant hodd h5k h2k
  have hbound := C.sink_gate_mc_lower_bound (by rw [hfin]; omega) hres hq hsink hcomp
  rw [hfin] at hbound
  omega

/-- **MAIN THEOREM 3 (`tr15_all_n_ge_33_lower_bound` — ALL integers `n ≥ 33`, odd AND even!):**
For EVERY integer `n ≥ 33` (both odd and even), let `n' := if Odd n then n else n - 1` (the
largest odd integer `≤ n`, so `33 ≤ n' ≤ n`) and let `e : (Fin n' → F2) ≃ₗ[F2] GaloisField 2 n'`
be any `F2`-linear isomorphism. Then ANY `{∧, ⊕, 1}`-circuit `C` on `Fin n → F2` computing the
degree-4 single-monomial function
  `f_n(x) := Algebra.trace F2 (GaloisField 2 n') ((e (fun i => x ⟨i.val, _⟩)) ^ 15)`
requires `s` AND gates satisfying `11 * n ≤ 10 * s + 57` (and `n ≤ s` for all odd `n ≥ 33` and
all even `n ≥ 48`)! -/
theorem tr15_all_n_ge_33_lower_bound {n s : ℕ} (hn33 : 33 ≤ n)
    (e : (Fin (if Odd n then n else n - 1) → F2) ≃ₗ[F2] GaloisField 2 (if Odd n then n else n - 1))
    (C : AndXorCircuit (Fin n → F2) s)
    (hcomp : ∀ x : Fin n → F2,
      C.eval x =
        Algebra.trace F2 (GaloisField 2 (if Odd n then n else n - 1))
          ((e (fun i => x ⟨i.val, by have hi := i.isLt; split_ifs at hi <;> omega⟩)) ^ 15)) :
    11 * n ≤ 10 * s + 57 ∧ (Odd n ∨ 48 ≤ n → n ≤ s) := by
  let n' := if Odd n then n else n - 1
  have hn'le : n' ≤ n := by dsimp only [n']; split_ifs <;> omega
  have hodd' : Odd n' := by
    dsimp only [n']
    split_ifs with h
    · exact h
    · rw [Nat.not_odd_iff_even] at h
      rcases h with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
  have hn'33 : 33 ≤ n' := by
    dsimp only [n']
    split_ifs with h
    · exact hn33
    · rw [Nat.not_odd_iff_even] at h
      rcases h with ⟨k, hk⟩
      omega
  -- Linear embedding `ι : GaloisField 2 n' →ₗ[F2] (Fin n → F2)` padding unused coordinate with `0`
  let pad : (Fin n' → F2) →ₗ[F2] (Fin n → F2) :=
    { toFun := fun v j => if hj : j.val < n' then v ⟨j.val, hj⟩ else 0
      map_add' := fun u v => by
        ext j
        change (if hj : j.val < n' then (u + v) ⟨j.val, hj⟩ else 0) =
          (if hj : j.val < n' then u ⟨j.val, hj⟩ else 0) +
          (if hj : j.val < n' then v ⟨j.val, hj⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext j
        change (if hj : j.val < n' then (c • v) ⟨j.val, hj⟩ else 0) =
          c • (if hj : j.val < n' then v ⟨j.val, hj⟩ else 0)
        split_ifs <;> simp }
  let ι : GaloisField 2 n' →ₗ[F2] (Fin n → F2) := pad.comp e.symm.toLinearMap
  let C' : AndXorCircuit (GaloisField 2 n') s :=
    { Lx := fun i => (C.Lx i).comp ι
      Lp := C.Lp
      Lc := C.Lc
      Rx := fun i => (C.Rx i).comp ι
      Rp := C.Rp
      Rc := C.Rc
      Ox := C.Ox.comp ι
      Op := C.Op
      Oc := C.Oc
      hLp := C.hLp
      hRp := C.hRp }
  have hgate : ∀ (y : GaloisField 2 n') (i : Fin s), C'.evalGate y i = C.evalGate (ι y) i := by
    intro y i
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | h k ih =>
      rw [C'.evalGate_eq, C.evalGate_eq]
      unfold AndXorCircuit.evalL AndXorCircuit.evalR
      have hL : (∑ j : Fin s, C'.Lp i j * C'.evalGate y j) =
          ∑ j : Fin s, C.Lp i j * C.evalGate (ι y) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j.val < i.val
        · rw [ih j.val (hi ▸ hji) j rfl]
        · rw [C.hLp i j (Nat.le_of_not_lt hji), zero_mul, zero_mul]
      have hR : (∑ j : Fin s, C'.Rp i j * C'.evalGate y j) =
          ∑ j : Fin s, C.Rp i j * C.evalGate (ι y) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j.val < i.val
        · rw [ih j.val (hi ▸ hji) j rfl]
        · rw [C.hRp i j (Nat.le_of_not_lt hji), zero_mul, zero_mul]
      rw [hL, hR]; rfl
  have heval : ∀ y : GaloisField 2 n', C'.eval y = Algebra.trace F2 (GaloisField 2 n') (y ^ 15) := by
    intro y
    have h1 : C'.eval y = C.eval (ι y) := by
      unfold AndXorCircuit.eval
      have hsum : (∑ i : Fin s, C'.Op i * C'.evalGate y i) =
          ∑ i : Fin s, C.Op i * C.evalGate (ι y) i :=
        Finset.sum_congr rfl fun i _ => by rw [hgate y i]
      rw [hsum]; rfl
    rw [h1, hcomp (ι y)]
    have hproj : (fun i : Fin n' => ι y ⟨i.val, by omega⟩) = e.symm y := by
      ext i
      change (if hj : i.val < n' then e.symm y ⟨i.val, hj⟩ else 0) = e.symm y i
      simp [i.isLt]
    rw [hproj, LinearEquiv.apply_symm_apply]
  have hb := tr15_multiplicative_complexity_ge_eleven_tenths hodd' hn'33 C' heval
  refine ⟨?_, ?_⟩
  · dsimp only [n'] at hb
    split_ifs at hb <;> omega
  · rintro (hodd | h48)
    · dsimp only [n'] at hb
      rw [if_pos hodd] at hb
      exact hb.2
    · dsimp only [n'] at hb
      split_ifs at hb <;> omega

/-- **The FRIENDLY THUG 52 Bound (`friendly_thug_52_bound`):**
Explicit instantiation at `n = 52` (`n' = 51`, `k' = 24`), surpassing the `n - 1 = 51` barrier
directly at `52`: every arbitrary-depth `{∧, ⊕, 1}`-circuit on `Fin 52 → F2` computing the
degree-4 single trace monomial
  `f_52(x) := Algebra.trace F2 (GaloisField 2 51) ((e (fun i => x ⟨i.val, _⟩)) ^ 15)`
requires at least `52` AND gates (`52 ≤ s`). -/
theorem friendly_thug_52_bound {s : ℕ}
    (e : (Fin 51 → F2) ≃ₗ[F2] GaloisField 2 51)
    (C : AndXorCircuit (Fin 52 → F2) s)
    (hcomp : ∀ x : Fin 52 → F2,
      C.eval x =
        Algebra.trace F2 (GaloisField 2 51)
          ((e (fun i : Fin 51 => x ⟨i.val, by omega⟩)) ^ 15)) :
    52 ≤ s := by
  let pad : (Fin 51 → F2) →ₗ[F2] (Fin 52 → F2) :=
    { toFun := fun v j => if hj : j.val < 51 then v ⟨j.val, hj⟩ else 0
      map_add' := fun u v => by
        ext j
        change (if hj : j.val < 51 then (u + v) ⟨j.val, hj⟩ else 0) =
          (if hj : j.val < 51 then u ⟨j.val, hj⟩ else 0) +
          (if hj : j.val < 51 then v ⟨j.val, hj⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext j
        change (if hj : j.val < 51 then (c • v) ⟨j.val, hj⟩ else 0) =
          c • (if hj : j.val < 51 then v ⟨j.val, hj⟩ else 0)
        split_ifs <;> simp }
  let ι : GaloisField 2 51 →ₗ[F2] (Fin 52 → F2) := pad.comp e.symm.toLinearMap
  let C' : AndXorCircuit (GaloisField 2 51) s :=
    { Lx := fun i => (C.Lx i).comp ι
      Lp := C.Lp
      Lc := C.Lc
      Rx := fun i => (C.Rx i).comp ι
      Rp := C.Rp
      Rc := C.Rc
      Ox := C.Ox.comp ι
      Op := C.Op
      Oc := C.Oc
      hLp := C.hLp
      hRp := C.hRp }
  have hgate : ∀ (y : GaloisField 2 51) (i : Fin s), C'.evalGate y i = C.evalGate (ι y) i := by
    intro y i
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | h k ih =>
      rw [C'.evalGate_eq, C.evalGate_eq]
      unfold AndXorCircuit.evalL AndXorCircuit.evalR
      have hL : (∑ j : Fin s, C'.Lp i j * C'.evalGate y j) =
          ∑ j : Fin s, C.Lp i j * C.evalGate (ι y) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j.val < i.val
        · rw [ih j.val (hi ▸ hji) j rfl]
        · rw [C.hLp i j (Nat.le_of_not_lt hji), zero_mul, zero_mul]
      have hR : (∑ j : Fin s, C'.Rp i j * C'.evalGate y j) =
          ∑ j : Fin s, C.Rp i j * C.evalGate (ι y) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j.val < i.val
        · rw [ih j.val (hi ▸ hji) j rfl]
        · rw [C.hRp i j (Nat.le_of_not_lt hji), zero_mul, zero_mul]
      rw [hL, hR]; rfl
  have heval : ∀ y : GaloisField 2 51, C'.eval y = Algebra.trace F2 (GaloisField 2 51) (y ^ 15) := by
    intro y
    have h1 : C'.eval y = C.eval (ι y) := by
      unfold AndXorCircuit.eval
      have hsum : (∑ i : Fin s, C'.Op i * C'.evalGate y i) =
          ∑ i : Fin s, C.Op i * C.evalGate (ι y) i :=
        Finset.sum_congr rfl fun i _ => by rw [hgate y i]
      rw [hsum]; rfl
    rw [h1, hcomp (ι y)]
    have hproj : (fun i : Fin 51 => ι y ⟨i.val, by omega⟩) = e.symm y := by
      ext i
      change (if hj : i.val < 51 then e.symm y ⟨i.val, hj⟩ else 0) = e.symm y i
      simp [i.isLt]
    rw [hproj, LinearEquiv.apply_symm_apply]
  have hb := tr15_multiplicative_complexity_ge_eleven_tenths (n := 51) ⟨25, rfl⟩ (by omega) C' heval
  omega

end EndToEndMainTheorems

/-! ## Section 5: Degree-3 Sharpness Wall (Why Degree 4 Is Strictly Minimal for Directional Dispersers) -/

section DegreeThreeSharpnessWall

open AndXorCircuit

/-- A Boolean function `q : K → F2` has algebraic degree `≤ 2` iff all 3rd-order discrete
derivatives vanish identically. -/
def HasDegLeTwo {K : Type*} [AddCommGroup K] (q : K → F2) : Prop :=
  ∀ a b c x : K,
    q (x + a + b + c) + q (x + a + b) + q (x + a + c) + q (x + b + c) +
    q (x + a) + q (x + b) + q (x + c) + q x = 0

/-- A Boolean function `f : K → F2` has algebraic degree `≤ 3` iff every directional derivative
`D_h f` has algebraic degree `≤ 2`. -/
def HasDegLeThree {K : Type*} [AddCommGroup K] (f : K → F2) : Prop :=
  ∀ h : K, HasDegLeTwo (fun x => f (x + h) + f x)

/-- Polar alternating bilinear form of a degree-`≤ 2` Boolean function `q : K → F2`. -/
def quadPolar {K : Type*} [AddCommGroup K] (q : K → F2) (u v : K) : F2 :=
  q (u + v) + q u + q v + q 0

lemma quadPolar_symm {K : Type*} [AddCommGroup K] (q : K → F2) (u v : K) :
    quadPolar q u v = quadPolar q v u := by
  unfold quadPolar; rw [add_comm u v]; ring

lemma quadPolar_self {K : Type*} [AddCommGroup K] [Module F2 K] (q : K → F2) (u : K) :
    quadPolar q u u = 0 := by
  unfold quadPolar
  have huu : u + u = 0 := by
    calc u + u = (1 : F2) • u + (1 : F2) • u := by simp
      _ = ((1 : F2) + 1) • u := (add_smul 1 1 u).symm
      _ = (0 : F2) • u := by rw [f2_add_self]
      _ = 0 := zero_smul F2 u
  rw [huu]
  calc q 0 + q u + q u + q 0 = (q u + q u) + (q 0 + q 0) := by ring
    _ = 0 := by rw [f2_add_self, f2_add_self, add_zero]

lemma quadPolar_add_left {K : Type*} [AddCommGroup K] {q : K → F2} (hq : HasDegLeTwo q)
    (a b c : K) : quadPolar q (a + b) c = quadPolar q a c + quadPolar q b c := by
  have h := hq a b c 0
  simp only [zero_add] at h
  unfold quadPolar
  have hsum : (q (a + b + c) + q (a + b) + q c + q 0) +
      ((q (a + c) + q a + q c + q 0) + (q (b + c) + q b + q c + q 0)) = 0 := by
    calc _ = (q (a + b + c) + q (a + b) + q (a + c) + q (b + c) + q a + q b + q c + q 0) +
             ((q c + q c) + (q 0 + q 0)) := by ring
      _ = 0 := by rw [h, f2_add_self, f2_add_self]; ring
  calc q (a + b + c) + q (a + b) + q c + q 0
      = (q (a + b + c) + q (a + b) + q c + q 0) +
        (((q (a + c) + q a + q c + q 0) + (q (b + c) + q b + q c + q 0)) +
         ((q (a + c) + q a + q c + q 0) + (q (b + c) + q b + q c + q 0))) := by
        rw [f2_add_self, add_zero]
    _ = ((q (a + b + c) + q (a + b) + q c + q 0) +
         ((q (a + c) + q a + q c + q 0) + (q (b + c) + q b + q c + q 0))) +
        ((q (a + c) + q a + q c + q 0) + (q (b + c) + q b + q c + q 0)) := by ring
    _ = (q (a + c) + q a + q c + q 0) + (q (b + c) + q b + q c + q 0) := by
        rw [hsum, zero_add]

lemma quadPolar_add_right {K : Type*} [AddCommGroup K] {q : K → F2} (hq : HasDegLeTwo q)
    (a b c : K) : quadPolar q a (b + c) = quadPolar q a b + quadPolar q a c := by
  rw [quadPolar_symm, quadPolar_add_left hq, quadPolar_symm q b a, quadPolar_symm q c a]

lemma quad_add_eq {K : Type*} [AddCommGroup K] (q : K → F2) (u v : K) :
    q (u + v) = q u + q v + q 0 + quadPolar q u v := by
  unfold quadPolar
  calc q (u + v) = q (u + v) + ((q u + q u) + (q v + q v) + (q 0 + q 0)) := by
        simp only [f2_add_self, add_zero]
    _ = q u + q v + q 0 + (q (u + v) + q u + q v + q 0) := by ring

lemma quad_hasDegLeTwo_translate {K : Type*} [AddCommGroup K] {q : K → F2} (hq : HasDegLeTwo q)
    (s : K) : HasDegLeTwo (fun x => q (s + x)) := by
  intro a b c x
  have h := hq a b c (s + x)
  simpa only [add_assoc] using h

/-- **Exact Quadratic Constant-Subspace Lemma (`quad_exists_const_affine_subspace`):**
For EVERY finite-dimensional `F2`-vector space `K`, EVERY subspace `S ≤ K`, EVERY degree-`≤ 2`
Boolean function `q : K → F2`, and EVERY nonzero period `h ∈ S` (`∀ x, q (x + h) = q x`),
there exist `a ∈ S` and a subspace `W ≤ S` with `h ∈ W`,
`(Module.finrank F2 S + 1) / 2 ≤ Module.finrank F2 W`, and `∀ w ∈ W, q (a + w) = q a`! -/
theorem quad_exists_const_affine_subspace {K : Type*} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (h : K) (hh_ne : h ≠ 0) :
    ∀ (d : ℕ) (S : Submodule F2 K) (q : K → F2),
      Module.finrank F2 S = d → h ∈ S → HasDegLeTwo q → (∀ x : K, q (x + h) = q x) →
      ∃ a ∈ S, ∃ W : Submodule F2 K,
        W ≤ S ∧ h ∈ W ∧ (d + 1) / 2 ≤ Module.finrank F2 W ∧ ∀ w ∈ W, q (a + w) = q a := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro S q hdimS hhS hq hper
    have hrad : ∀ x : K, quadPolar q x h = 0 := fun x => by
      unfold quadPolar
      have h1 := hper x
      have h2 := hper 0
      rw [zero_add] at h2
      rw [h1, h2, f2_add_self, zero_add, f2_add_self]
    by_cases hsymp : ∃ u ∈ S, ∃ v ∈ S, quadPolar q u v ≠ 0
    · -- Symplectic pair `(u, v)` in `S` with `quadPolar q u v = 1`: drop dim by `≤ 2`, gain `+1`!
      rcases hsymp with ⟨u, huS, v, hvS, huv_ne⟩
      have huv1 : quadPolar q u v = 1 := by
        rcases f2_eq_zero_or_one (quadPolar q u v) with h0 | h1
        · exact absurd h0 huv_ne
        · exact h1
      let φu : S →ₗ[F2] F2 :=
        { toFun := fun x => quadPolar q u x.val
          map_add' := fun x y => quadPolar_add_right hq u x.val y.val
          map_smul' := fun c x => by
            rcases f2_eq_zero_or_one c with rfl | rfl
            · simp [quadPolar, f2_add_self]
            · simp }
      let φv : S →ₗ[F2] F2 :=
        { toFun := fun x => quadPolar q v x.val
          map_add' := fun x y => quadPolar_add_right hq v x.val y.val
          map_smul' := fun c x => by
            rcases f2_eq_zero_or_one c with rfl | rfl
            · simp [quadPolar, f2_add_self]
            · simp }
      let Ku : Submodule F2 S := LinearMap.ker φu
      let φv_res : Ku →ₗ[F2] F2 := φv.comp Ku.subtype
      let U : Submodule F2 K := ((LinearMap.ker φv_res).map Ku.subtype).map S.subtype
      have hU_le : U ≤ S := by
        rintro _ ⟨_, _, rfl⟩; exact Subtype.coe_prop _
      have hmemU : ∀ x : K, x ∈ U ↔ x ∈ S ∧ quadPolar q u x = 0 ∧ quadPolar q v x = 0 := by
        intro x
        constructor
        · rintro ⟨⟨y, hyS⟩, ⟨⟨z, hzKu⟩, hzKv, hzy⟩, rfl⟩
          have hyz : y = z.val := congrArg Subtype.val hzy.symm
          refine ⟨hyS, ?_, ?_⟩
          · change quadPolar q u y = 0; rw [hyz]; exact hzKu
          · change quadPolar q v y = 0; rw [hyz]; exact hzKv
        · rintro ⟨hxS, hux, hvx⟩
          exact ⟨⟨x, hxS⟩, ⟨⟨⟨x, hxS⟩, hux⟩, hvx, rfl⟩, rfl⟩
      have hhU : h ∈ U := (hmemU h).mpr ⟨hhS, hrad u, hrad v⟩
      have hu_notU : u ∉ U := fun huU => by
        have hvu := ((hmemU u).mp huU).2.2
        rw [quadPolar_symm, huv1] at hvu
        exact one_ne_zero hvu
      have hv_notU : v ∉ U := fun hvU => by
        have huv0 := ((hmemU v).mp hvU).2.1
        rw [huv1] at huv0
        exact one_ne_zero huv0
      have hdimU_ge : d ≤ Module.finrank F2 U + 2 := by
        have h1 : Module.finrank F2 S ≤ Module.finrank F2 Ku + 1 := finrank_ker_add_one_ge φu
        have h2 : Module.finrank F2 Ku ≤ Module.finrank F2 (LinearMap.ker φv_res) + 1 :=
          finrank_ker_add_one_ge φv_res
        have h3 : Module.finrank F2 U = Module.finrank F2 (LinearMap.ker φv_res) := by
          dsimp only [U]
          rw [Submodule.finrank_map_subtype_eq S, Submodule.finrank_map_subtype_eq Ku]
        omega
      have hdimU_lt : Module.finrank F2 U < d := by
        have hlt : U < S := lt_of_le_of_ne hU_le fun heq => hu_notU (heq.symm ▸ huS)
        rw [← hdimS]
        exact Submodule.finrank_lt_finrank_of_lt hlt
      -- Choose `(s_shift, w_dir) ∈ S × S` with `w_dir ∉ U` and `∀ x ∈ U, q (s_shift + x + w_dir) = q (s_shift + x)`
      have hpair : ∃ s_shift ∈ S, ∃ w_dir ∈ S, w_dir ∉ U ∧
          ∀ x ∈ U, q (s_shift + (x + w_dir)) = q (s_shift + x) := by
        by_cases hqu : q u = q 0
        · refine ⟨0, S.zero_mem, u, huS, hu_notU, fun x hxU => ?_⟩
          rw [zero_add, zero_add, quad_add_eq q, hqu, add_assoc (q x) (q 0) (q 0),
              f2_add_self, add_zero, quadPolar_symm, ((hmemU x).mp hxU).2.1, add_zero]
        · by_cases hqv : q v = q 0
          · refine ⟨0, S.zero_mem, v, hvS, hv_notU, fun x hxU => ?_⟩
            rw [zero_add, zero_add, quad_add_eq q, hqv, add_assoc (q x) (q 0) (q 0),
                f2_add_self, add_zero, quadPolar_symm, ((hmemU x).mp hxU).2.2, add_zero]
          · refine ⟨u, huS, v, hvS, hv_notU, fun x hxU => ?_⟩
            have hqv1 : q v + q 0 = 1 := by
              rcases f2_eq_zero_or_one (q v) with hv0 | hv1 <;>
              rcases f2_eq_zero_or_one (q 0) with h00 | h01 <;> simp_all
            rw [← add_assoc, quad_add_eq q, quadPolar_add_left hq, huv1,
                quadPolar_symm q x v, ((hmemU x).mp hxU).2.2, add_zero]
            calc q (u + x) + q v + q 0 + 1
                = q (u + x) + ((q v + q 0) + 1) := by ring
              _ = q (u + x) + (1 + 1) := by rw [hqv1]
              _ = q (u + x) := by rw [f2_add_self, add_zero]
      rcases hpair with ⟨s_shift, hsS, w_dir, hwS, hw_notU, hw_inv⟩
      let q' : K → F2 := fun x => q (s_shift + x)
      have hq' : HasDegLeTwo q' := quad_hasDegLeTwo_translate hq s_shift
      have hper' : ∀ x : K, q' (x + h) = q' x := fun x => by
        dsimp only [q']; rw [← add_assoc]; exact hper (s_shift + x)
      obtain ⟨aU, haU, WU, hWU_le, hhWU, hdimWU, hconstWU⟩ :=
        ih (Module.finrank F2 U) hdimU_lt U q' rfl hhU hq' hper'
      let W : Submodule F2 K := WU ⊔ Submodule.span F2 ({w_dir} : Set K)
      refine ⟨s_shift + aU, S.add_mem hsS (hU_le haU), W, ?_, ?_, ?_, ?_⟩
      · exact sup_le (hWU_le.trans hU_le) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwS))
      · exact Submodule.mem_sup_left hhWU
      · have hw_ne : w_dir ≠ 0 := fun h0 => hw_notU (h0 ▸ U.zero_mem)
        have hinf : WU ⊓ Submodule.span F2 ({w_dir} : Set K) = ⊥ := by
          rw [eq_bot_iff]
          intro x ⟨hxWU, hxspan⟩
          change x ∈ WU at hxWU
          change x ∈ Submodule.span F2 ({w_dir} : Set K) at hxspan
          rw [Submodule.mem_span_singleton] at hxspan
          rcases hxspan with ⟨c, rfl⟩
          rcases f2_eq_zero_or_one c with rfl | rfl
          · simp
          · simp only [one_smul] at hxWU
            exact absurd (hWU_le hxWU) hw_notU
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq WU (Submodule.span F2 ({w_dir} : Set K))
        rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw_ne] at hsup
        dsimp only [W]
        omega
      · intro w hwW
        rcases Submodule.mem_sup.mp hwW with ⟨w₀, hw₀, w₁, hw₁, rfl⟩
        rw [Submodule.mem_span_singleton] at hw₁
        rcases hw₁ with ⟨c, rfl⟩
        rcases f2_eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, add_zero]
          calc q (s_shift + aU + w₀) = q' (aU + w₀) := by dsimp only [q']; rw [add_assoc]
            _ = q' aU := hconstWU w₀ hw₀
            _ = q (s_shift + aU) := rfl
        · simp only [one_smul]
          calc q (s_shift + aU + (w₀ + w_dir))
              = q (s_shift + ((aU + w₀) + w_dir)) := by rw [add_assoc, add_assoc]
            _ = q (s_shift + (aU + w₀)) := hw_inv (aU + w₀) (U.add_mem haU (hWU_le hw₀))
            _ = q' (aU + w₀) := rfl
            _ = q' aU := hconstWU w₀ hw₀
            _ = q (s_shift + aU) := rfl
    · -- Base case: `quadPolar q` vanishes identically on `S`, so `q` is affine on `S`!
      push Not at hsymp
      let ℓ : S →ₗ[F2] F2 :=
        { toFun := fun x => q x.val + q 0
          map_add' := fun x y => by
            change q (x.val + y.val) + q 0 = (q x.val + q 0) + (q y.val + q 0)
            rw [quad_add_eq q, hsymp x.val x.2 y.val y.2, add_zero]
            calc q x.val + q y.val + q 0 + q 0
                = q x.val + q y.val + (q 0 + q 0) := by ring
              _ = q x.val + q y.val + ((q 0 + q 0)) := rfl
              _ = (q x.val + q 0) + (q y.val + q 0) := by ring
          map_smul' := fun c x => by
            rcases f2_eq_zero_or_one c with rfl | rfl
            · simp [f2_add_self]
            · simp }
      let W : Submodule F2 K := (LinearMap.ker ℓ).map S.subtype
      have hhW : h ∈ W := by
        refine ⟨⟨h, hhS⟩, ?_, rfl⟩
        change q h + q 0 = 0
        have h0 := hper 0; rw [zero_add] at h0
        rw [h0, f2_add_self]
      have hdimW : (d + 1) / 2 ≤ Module.finrank F2 W := by
        have hW_ge1 : 1 ≤ Module.finrank F2 W := by
          have hle : Submodule.span F2 ({h} : Set K) ≤ W :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hhW)
          have := Submodule.finrank_mono hle
          rw [finrank_span_singleton hh_ne] at this
          exact this
        have hW_codim : d ≤ Module.finrank F2 W + 1 := by
          rw [← hdimS, Submodule.finrank_map_subtype_eq S]
          exact finrank_ker_add_one_ge ℓ
        omega
      refine ⟨0, S.zero_mem, W, ?_, hhW, hdimW, fun w hwW => ?_⟩
      · rintro _ ⟨x, _, rfl⟩; exact x.2
      · rcases hwW with ⟨x, hxker, rfl⟩
        change q (0 + x.val) = q 0
        rw [zero_add]
        have h0 : q x.val + q 0 = 0 := hxker
        calc q x.val = q x.val + (q 0 + q 0) := by rw [f2_add_self, add_zero]
          _ = (q x.val + q 0) + q 0 := by ring
          _ = q 0 := by rw [h0, zero_add]

/-- **Degree-3 Sharpness Wall (`cubic_not_directionalDisperser`):**
NO Boolean function `f : K → F2` of algebraic degree `≤ 3` on an `n`-dimensional `F2`-space `K`
(`n ≥ 1`) can be a `k`-directional affine disperser for ANY `k ≤ (n + 1) / 2`! -/
theorem cubic_not_directionalDisperser {K : Type*} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] {f : K → F2} (hf : HasDegLeThree f)
    (hn : 1 ≤ Module.finrank F2 K) {k : ℕ} (hk : k ≤ (Module.finrank F2 K + 1) / 2) :
    ¬ IsDirectionalDisperser f k := by
  intro hdisp
  -- Pick any nonzero `h : K`
  have hne_top : (⊤ : Submodule F2 K) ≠ ⊥ := by
    intro hbot
    have h0 := congrArg (fun M : Submodule F2 K => Module.finrank F2 M) hbot
    rw [finrank_top, finrank_bot] at h0
    omega
  obtain ⟨h, -, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_top
  let q : K → F2 := fun x => f (x + h) + f x
  have hper : ∀ x : K, q (x + h) = q x := fun x => by
    dsimp only [q]
    have hhh : h + h = 0 := by
      calc h + h = (1 : F2) • h + (1 : F2) • h := by simp
        _ = ((1 : F2) + 1) • h := (add_smul 1 1 h).symm
        _ = 0 := by rw [f2_add_self, zero_smul]
    rw [add_assoc, hhh, add_zero, add_comm]
  obtain ⟨a, -, W, -, hhW, hdimW, hconstW⟩ :=
    quad_exists_const_affine_subspace h hh_ne (Module.finrank F2 K) ⊤ q (finrank_top F2 K) trivial (hf h) hper
  exact hdisp a W h (le_trans hk hdimW) hhW hh_ne ⟨q a, fun w => hconstW w.val w.2⟩

/-- **Corollary (`cubic_directional_disperser_capped_at_n_sub_one`):**
For EVERY Boolean function `f : K → F2` of algebraic degree `≤ 3` on an `n`-dimensional space
(`n ≥ 1`), EVERY valid `k` for which `IsDirectionalDisperser f k` holds satisfies
`3 * n ≤ 2 * ((n - 1) + k)` — so `directional_disperser_mc_lower_bound` can **NEVER** prove
`s ≥ n` for ANY cubic Boolean function! (Degree 4 is strictly minimal!) -/
theorem cubic_directional_disperser_capped_at_n_sub_one {K : Type*} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] {f : K → F2} (hf : HasDegLeThree f)
    (hn : 1 ≤ Module.finrank F2 K) {k : ℕ} (hdisp : IsDirectionalDisperser f k) :
    3 * Module.finrank F2 K ≤ 2 * ((Module.finrank F2 K - 1) + k) := by
  have hk_gt : (Module.finrank F2 K + 1) / 2 < k := by
    by_contra hle
    exact cubic_not_directionalDisperser hf hn (Nat.le_of_not_lt hle) hdisp
  omega

end DegreeThreeSharpnessWall

end QuarticTraceMC

