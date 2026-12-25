import RqcLean.Entropy.JensenShannon.Corner
import RqcLean.Entropy.Weighted.Klein
import Misc.Designs.StrongKDesign.Graph.Cells.Transport
import Misc.Designs.StrongKDesign.Graph.Cells.LeafCE
import Misc.Designs.StrongKDesign.Graph.Cells.Defs
import Misc.Designs.StrongKDesign.Witness.Commutant
import Misc.Designs.StrongKDesign.Witness.K1

/-!
# Witness bounds for the cells and the leaves

For the single-log strong `k`-design theorem on bounded-degree expanders. Fix an order `v`, a cell size `m ≥ 2`
with `n % m ≤ n / m`, a sector `(r + 1, r' + 1)` with `2(r + r' + 2) ≤ q^m`, and a state `ρ ≻ 0`. Write
`ρ̃ = famPinch cellQ ρ` (the pinching by all cell projectors), `P_s = patProj cellQ s` for a cell pattern `s`
(`s i = true` iff the cell `i` is pair-free), `ρ^s = P_s ρ̃ P_s` (`cellBlk`), `F^pat_L = leafPatCE v m j` the
pattern conditional expectation of the leaf `j`, `Φ_i = cellTransport v m i` the transport of the cell `i`,
`x = 2 P_r / q^{2m}` and `κ = x / (1 − x)`. The routed quantity of a pattern `s` and a cell `i` with `s i = false`
is `j(s, i) = qjs(ρ^s, Φ_i ρ^{s[i ↦ true]})` (`jq`), and the witness quantity of a cell `u` is
`Y(s, u) = D(σ ‖ F_u σ)`, `σ = ρ^s + ρ^{s[u ↦ true]}` (`Yq`).

## Main definitions

* `cellBlk v m s X = P_s X P_s`, `jq v m ρ s i`, `Yq v m ρ s u`.

## Main results

* **`sum_free_Drel_leafPatCE_le`** (N0, M7): the blocks with a pair-free cell of the leaf cost at most the
  mixed-twirl defect of the leaf, `Σ_{s : some leaf cell free} D(ρ^s ‖ F^pat ρ^s) ≤ D(ρ ‖ E_L ρ)` (the compression
  lemma `Drel_compress_le` with `Q = 1 − Z_L`, `Z_L` the projector onto "every leaf cell paired").
* **`qjs_tau_le`** (N1): `qjs(τ^s, Φ_i τ^{s[i ↦ true]}) ≤ 2 j(s, i) + κ D(ρ^{s[i↦true]} ‖ F^pat ρ^{s[i↦true]})`,
  `τ = F^pat ρ̃`.
* **`Drel_fullyPaired_le`** (N2): `D(ρ^s ‖ F^pat ρ^s) ≤ K₃ (8 j(s, i₀) + 4 κ D(ρ^{s[i₀↦true]} ‖ F^pat ·))` with
  `K₃ = 10 + (52/5) log q^{4k(m+1)}`, and **`Drel_fullyPaired_le_log`**: `D(ρ^s ‖ F^pat ρ^s) ≤ log q^{4k(m+1)} tr ρ^s`.
* **`jq_le_half_Yq`** (S1): `j(s, u) ≤ Y(s, u) / 2`.
* **`sum_Yq_le`** (S2): `Σ_{s : s w, ¬ s u} Y(s, u) ≤ D(ρ ‖ E_{u ∪ w} ρ)` for distinct cells `u`, `w` (the witness
  lemma `Drel_witness_le` with `L = cell u`, `J = cell w`).

The estimates are first proved for abstract data (`qjs_patCE_transport_le`, `Drel_patCE_transport_le`,
`two_mul_qjs_transport_le_Drel`: a conditional expectation `F`, a transport `Φ = pairTransport E Q_i` and blocks
`A` on `P`, `B` on `P'`); auxiliary: `famPinch_regionCE_comm`, `Drel_famPinch_regionCE_le` (the pinching by the
cells commutes with the mixed twirl of a union of cells, and does not increase its defect), `leafPatCE_cellQ`,
`leafPatCE_patProj`, `exists_leafPatCE_cellBlk`, `leafPatCE_cellTransport_fixed`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Generic tools -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `c ≤ 2a + 2b` from `√c ≤ √a + √b`. -/
theorem le_two_mul_add_of_sqrt_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : √c ≤ √a + √b) :
    c ≤ 2 * a + 2 * b := by
  rcases le_or_gt c 0 with hc | hc
  · linarith
  · have e1 : √c * √c ≤ (√a + √b) * (√a + √b) := mul_self_le_mul_self (Real.sqrt_nonneg _) h
    rw [Real.mul_self_sqrt hc.le] at e1
    nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, sq_nonneg (√a - √b)]

/-- `2 qjs(A, B) ≤ D(A ‖ B)` for blocks positive definite on `P` with equal traces. -/
theorem two_mul_qjs_le_Drel_on {P A B : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPP : P * P = P) (hA : PosDefOn P A)
    (hB : PosDefOn P B) (htr : A.trace.re = B.trace.re) : 2 * qjs A B ≤ Drel A B := by
  rw [← qjs_pad hPh hPP hA hB, ← Drel_pad hPh hPP hA hB]
  refine two_mul_qjs_le_Drel hA.posDef_pad hB.posDef_pad ?_
  rw [Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, htr]

/-- Block additivity of `D̃`: `D̃(A + B ‖ C + D) = D̃(A ‖ C) + D̃(B ‖ D)` for `A`, `C` supported on `P` and `B`, `D`
orthogonal to `P`. -/
theorem drelU_add_of_proj {P A B C D : Matrix ι ι ℂ} (hPP : P * P = P) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hPA : P * A = A) (hAP : A * P = A)
    (hPC : P * C = C) (hCP : C * P = C) (hPB : P * B = 0) (hBP : B * P = 0) (hPD : P * D = 0)
    (hDP : D * P = 0) : drelU (A + B) (C + D) = drelU A C + drelU B D := by
  simp only [drelU]
  rw [Drel_add_of_proj hPP hA hB hC hD hPA hAP hPC hCP hPB hBP hPD hDP, Matrix.trace_add, Matrix.trace_add,
    Complex.add_re, Complex.add_re]
  ring

omit [DecidableEq ι] in
/-- `P B = 0` for `B` supported on `P'` and `P P' = 0`. -/
theorem mul_eq_zero_of_supp {P P' B : Matrix ι ι ℂ} (hPP' : P * P' = 0) (hB : P' * B = B) : P * B = 0 := by
  rw [← hB, ← Matrix.mul_assoc, hPP', Matrix.zero_mul]

omit [DecidableEq ι] in
/-- `B P = 0` for `B` supported on `P'` and `P' P = 0`. -/
theorem supp_mul_eq_zero {P P' B : Matrix ι ι ℂ} (hP'P : P' * P = 0) (hB : B * P' = B) : B * P = 0 := by
  rw [← hB, Matrix.mul_assoc, hP'P, Matrix.mul_zero]

omit [DecidableEq ι] in
theorem commute_of_mul_eq {a b : Matrix ι ι ℂ} (h : a * b = b * a) : Commute a b := h

omit [DecidableEq ι] in
/-- Two orthogonal projections `P`, `P'`: `P + P'` is a projection and fixes `P X P + P' X P'` on both sides. -/
theorem pair_proj_facts {P P' : Matrix ι ι ℂ} (hPP : P * P = P) (hP'P' : P' * P' = P') (h1 : P * P' = 0)
    (h2 : P' * P = 0) (X : Matrix ι ι ℂ) :
    (P + P') * (P + P') = P + P' ∧
      (P + P') * (P * X * P + P' * X * P') = P * X * P + P' * X * P' ∧
      (P * X * P + P' * X * P') * (P + P') = P * X * P + P' * X * P' := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.add_mul, Matrix.mul_add, hPP, hP'P', h1, h2, add_zero, zero_add]
  · simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, hPP, hP'P', h1, h2, add_zero,
      zero_add]
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hPP, hP'P', h1, h2, Matrix.mul_zero, add_zero,
      zero_add]

/-- The pinching by a family fixes the pattern blocks. -/
theorem famPinch_patProj_block {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) (s : Fin M → Bool)
    (X : Matrix ι ι ℂ) : famPinch Q (patProj Q s * X * patProj Q s) = patProj Q s * X * patProj Q s := by
  rw [famPinch_apply, Finset.sum_eq_single s]
  · rw [proj_mul_block (hQ.patProj_mul_self s), block_mul_proj (hQ.patProj_mul_self s)]
  · intro t _ hts
    rw [show patProj Q t * (patProj Q s * X * patProj Q s) * patProj Q t =
        patProj Q t * patProj Q s * X * patProj Q s * patProj Q t by simp only [Matrix.mul_assoc],
      hQ.patProj_mul_of_ne hts, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ s) hn

/-- The off-diagonal pattern blocks of a pinched matrix vanish. -/
theorem patProj_mul_famPinch_mul_of_ne {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q)
    {s t : Fin M → Bool} (h : s ≠ t) (X : Matrix ι ι ℂ) : patProj Q s * famPinch Q X * patProj Q t = 0 := by
  rw [famPinch_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = s
  · rw [hu, show patProj Q s * (patProj Q s * X * patProj Q s) * patProj Q t =
        patProj Q s * patProj Q s * X * (patProj Q s * patProj Q t) by simp only [Matrix.mul_assoc],
      hQ.patProj_mul_of_ne h, Matrix.mul_zero]
  · rw [show patProj Q s * (patProj Q u * X * patProj Q u) * patProj Q t =
        patProj Q s * patProj Q u * X * patProj Q u * patProj Q t by simp only [Matrix.mul_assoc],
      hQ.patProj_mul_of_ne (Ne.symm hu), Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]

/-- The pattern conditional expectation fixes every member of the family. -/
theorem patCE_member {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {M : ℕ} {Q : Fin M → Matrix ι ι ℂ}
    (h : PatData E Q) (b : Fin M) : patCE E Q (Q b) = Q b := by
  calc patCE E Q (Q b) = patCE E Q (∑ t, Q b * patProj Q t) := by
        rw [← Matrix.mul_sum, sum_patProj, Matrix.mul_one]
    _ = ∑ t, Q b * patProj Q t := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [h.fam.mul_patProj b t]
        by_cases ht : t b = true
        · rw [ite_eq_left ht]
          exact h.patCE_patProj t
        · rw [ite_eq_right ht, map_zero]
    _ = Q b := by rw [← Matrix.mul_sum, sum_patProj, Matrix.mul_one]

/-- `patCE ((1 − P_t) a) = (1 − P_t) a` for a fixed point `a` of `E`. -/
theorem patCE_one_sub_mul_fixed {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {M : ℕ} {Q : Fin M → Matrix ι ι ℂ}
    (h : PatData E Q) {a : Matrix ι ι ℂ} (ha : E a = a) (t : Fin M → Bool) :
    patCE E Q ((1 - patProj Q t) * a) = (1 - patProj Q t) * a := by
  rw [Matrix.sub_mul, Matrix.one_mul, map_sub, h.patCE_patProj_mul t ha]
  congr 1
  rw [← ha]
  exact h.patCE_E a

/-- **Pairing a pattern with its released partner.** For `u ≠ w`, the sum over the patterns with `s w = true` is
the sum over the patterns with `s w = true`, `s u = false` of the pairs `s`, `s[u ↦ true]`. -/
theorem sum_filter_update_pair {M : ℕ} {β : Type*} [AddCommMonoid β] (f : (Fin M → Bool) → β) {u w : Fin M}
    (huw : u ≠ w) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => s w = true), f s =
      ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => s w = true ∧ s u = false),
        (f s + f (Function.update s u true)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun s : Fin M → Bool => s w = true)) (fun s => s u = false),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  refine Finset.sum_nbij' (fun s => Function.update s u false) (fun s => Function.update s u true) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨?_, by rw [Function.update_self]⟩
    rw [Function.update_of_ne huw.symm]
    exact hs.1
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨?_, by rw [Function.update_self]; simp⟩
    rw [Function.update_of_ne huw.symm]
    exact hs.1
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hsu : s u = true := by simpa using hs.2
    show Function.update (Function.update s u false) u true = s
    rw [Function.update_idem, ← hsu, Function.update_eq_self]
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hsu : s u = false := hs.2
    show Function.update (Function.update s u true) u false = s
    rw [Function.update_idem, ← hsu, Function.update_eq_self]
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hsu : s u = true := by simpa using hs.2
    show f s = f (Function.update (Function.update s u false) u true)
    rw [Function.update_idem, ← hsu, Function.update_eq_self]

end Generic

/-! ## The abstract estimates -/

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **N1, abstract form.** `F` a conditional expectation fixing the projections `P`, `P'`; `Φ = pairTransport E Q_i`
with transport data `(E, Q_i, x, t)`; `R` a projection fixed by `E`, commuting with `Q_i`, with `R Q_i = P'` and
`R (1 − Q_i) = P`; `A` on `P`, `B` on `P'`; `Φ(F B)` fixed by `F`. Then
`qjs(F A, Φ(F B)) ≤ 2 qjs(A, Φ B) + κ D(B ‖ F B)`, `κ = x / (1 − x)`. -/
theorem qjs_patCE_transport_le {E F Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {Qi R P P' A B : Matrix ι ι ℂ}
    {x t : ℝ} (hF : IsCondExp F) (TD : TransportData E Qi x t) (hΦ : ∀ Y, Φ Y = pairTransport E Qi Y)
    (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R) (hRQ : Commute R Qi) (hRQi : R * Qi = P')
    (hRzi : R * (1 - Qi) = P) (hPh : Pᴴ = P) (hPP : P * P = P) (hP'h : P'ᴴ = P') (hP'P' : P' * P' = P')
    (hFP : F P = P) (hFP' : F P' = P') (hA : PosDefOn P A) (hB : PosDefOn P' B)
    (hfix : F (Φ (F B)) = Φ (F B)) (hκ : 0 ≤ x / (1 - x)) :
    qjs (F A) (Φ (F B)) ≤ 2 * qjs A (Φ B) + x / (1 - x) * Drel B (F B) := by
  have hFB : PosDefOn P' (F B) := hF.posDefOn hFP' hB
  have hBR : PosDefOn (R * Qi) B := by rw [hRQi]; exact hB
  have hFBR : PosDefOn (R * Qi) (F B) := by rw [hRQi]; exact hFB
  have hΦB : PosDefOn P (Φ B) := by
    have h1 := TD.posDefOn_transport hRh hRR hER hRQ hBR
    rw [hRzi, ← hΦ] at h1
    exact h1
  have hΦFB : PosDefOn P (Φ (F B)) := by
    have h1 := TD.posDefOn_transport hRh hRR hER hRQ hFBR
    rw [hRzi, ← hΦ] at h1
    exact h1
  have hFA : PosDefOn P (F A) := hF.posDefOn hFP hA
  have hFΦB : PosDefOn P (F (Φ B)) := hF.posDefOn hFP hΦB
  have k1 : qjs (F A) (F (Φ B)) ≤ qjs A (Φ B) := hF.qjs_le_on hPh hPP hFP hA hΦB
  have k2 : qjs (F (Φ B)) (Φ (F B)) ≤ x / (1 - x) * qjs B (F B) := by
    have h1 := hF.qjs_le_on hPh hPP hFP hΦB hΦFB
    rw [hfix] at h1
    have h2 := TD.qjs_transport_le hRh hRR hER hRQ hBR hFBR
    rw [← hΦ, ← hΦ] at h2
    exact h1.trans h2
  have k3 : 2 * qjs B (F B) ≤ Drel B (F B) :=
    two_mul_qjs_le_Drel_on hP'h hP'P' hB hFB (by rw [hF.trace])
  have k4 := le_two_mul_add_of_sqrt_le (qjs_nonneg_of_posDefOn hPh hPP hFA hFΦB)
    (qjs_nonneg_of_posDefOn hPh hPP hFΦB hΦFB) (sqrt_qjs_triangle_on hPh hPP hFA hFΦB hΦFB)
  have k5 : 2 * (x / (1 - x) * qjs B (F B)) ≤ x / (1 - x) * Drel B (F B) := by
    calc 2 * (x / (1 - x) * qjs B (F B)) = x / (1 - x) * (2 * qjs B (F B)) := by ring
      _ ≤ x / (1 - x) * Drel B (F B) := mul_le_mul_of_nonneg_left k3 hκ
  linarith

/-- **N2, abstract form.** In the setting of `qjs_patCE_transport_le`, with the index bound `A ≤ c F A`:
`D(A ‖ F A) ≤ (10 + (52/5) log c) (8 qjs(A, Φ B) + 4 κ D(B ‖ F B))`. -/
theorem Drel_patCE_transport_le {E F Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {Qi R P P' A B : Matrix ι ι ℂ}
    {x t : ℝ} (hF : IsCondExp F) (TD : TransportData E Qi x t) (hΦ : ∀ Y, Φ Y = pairTransport E Qi Y)
    (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R) (hRQ : Commute R Qi) (hRQi : R * Qi = P')
    (hRzi : R * (1 - Qi) = P) (hPh : Pᴴ = P) (hPP : P * P = P) (hP'h : P'ᴴ = P') (hP'P' : P' * P' = P')
    (hFP : F P = P) (hFP' : F P' = P') (hA : PosDefOn P A) (hB : PosDefOn P' B)
    (hfix : F (Φ (F B)) = Φ (F B)) (hκ : 0 ≤ x / (1 - x)) {c : ℝ} (hc : 1 ≤ c)
    (hle : ((c : ℂ) • F A - A).PosSemidef) :
    Drel A (F A) ≤ (10 + 52 / 5 * Real.log c) * (8 * qjs A (Φ B) + 4 * (x / (1 - x)) * Drel B (F B)) := by
  have hFB : PosDefOn P' (F B) := hF.posDefOn hFP' hB
  have hBR : PosDefOn (R * Qi) B := by rw [hRQi]; exact hB
  have hFBR : PosDefOn (R * Qi) (F B) := by rw [hRQi]; exact hFB
  have hΦB : PosDefOn P (Φ B) := by
    have h1 := TD.posDefOn_transport hRh hRR hER hRQ hBR
    rw [hRzi, ← hΦ] at h1
    exact h1
  have hΦFB : PosDefOn P (Φ (F B)) := by
    have h1 := TD.posDefOn_transport hRh hRR hER hRQ hFBR
    rw [hRzi, ← hΦ] at h1
    exact h1
  have hFA : PosDefOn P (F A) := hF.posDefOn hFP hA
  have k2 : qjs (Φ B) (Φ (F B)) ≤ x / (1 - x) * qjs B (F B) := by
    have h2 := TD.qjs_transport_le hRh hRR hER hRQ hBR hFBR
    rw [← hΦ, ← hΦ] at h2
    exact h2
  have k3 : 2 * qjs B (F B) ≤ Drel B (F B) :=
    two_mul_qjs_le_Drel_on hP'h hP'P' hB hFB (by rw [hF.trace])
  have k5 : 2 * (x / (1 - x) * qjs B (F B)) ≤ x / (1 - x) * Drel B (F B) := by
    calc 2 * (x / (1 - x) * qjs B (F B)) = x / (1 - x) * (2 * qjs B (F B)) := by ring
      _ ≤ x / (1 - x) * Drel B (F B) := mul_le_mul_of_nonneg_left k3 hκ
  -- `qjs(A, Φ F B) ≤ 2 qjs(A, Φ B) + 2 qjs(Φ B, Φ F B)`
  have t2 := le_two_mul_add_of_sqrt_le (qjs_nonneg_of_posDefOn hPh hPP hA hΦB)
    (qjs_nonneg_of_posDefOn hPh hPP hΦB hΦFB) (sqrt_qjs_triangle_on hPh hPP hA hΦB hΦFB)
  -- `qjs(A, F A) ≤ 2 qjs(A, Φ F B) + 2 qjs(Φ F B, F A)`
  have t1 := le_two_mul_add_of_sqrt_le (qjs_nonneg_of_posDefOn hPh hPP hA hΦFB)
    (qjs_nonneg_of_posDefOn hPh hPP hΦFB hFA) (sqrt_qjs_triangle_on hPh hPP hA hΦFB hFA)
  have e1 : qjs (Φ (F B)) (F A) ≤ qjs A (Φ (F B)) := by
    have h1 := hF.qjs_le_on hPh hPP hFP hΦFB hA
    rw [hfix] at h1
    rw [qjs_comm A]
    exact h1
  have hq : qjs A (F A) ≤ 8 * qjs A (Φ B) + 4 * (x / (1 - x)) * Drel B (F B) := by
    rw [mul_assoc (4 : ℝ)]
    linarith
  have hK : 0 ≤ 10 + 52 / 5 * Real.log c := by
    have := Real.log_nonneg hc
    linarith
  have d1 := Drel_le_log_mul_qjs_on hPh hPP hA hFA (by rw [hF.trace]) hc hle
  exact d1.trans (mul_le_mul_of_nonneg_left hq hK)

/-- **S1, abstract form.** With transport data `(E, Q_i, x, t)`, `κ = x / (1 − x) ≤ 1`, `R` as in
`qjs_patCE_transport_le`, `A` on `P`, `B` on `P'` (orthogonal) and `A + B` positive definite on `R`:
`2 qjs(A, Φ B) ≤ D(A + B ‖ E(A + B))`. -/
theorem two_mul_qjs_transport_le_Drel {E Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {Qi R P P' A B : Matrix ι ι ℂ}
    {x t : ℝ} (TD : TransportData E Qi x t) (hΦ : ∀ Y, Φ Y = pairTransport E Qi Y)
    (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R) (hRQ : Commute R Qi) (hRQi : R * Qi = P')
    (hRzi : R * (1 - Qi) = P) (hPh : Pᴴ = P) (hPP : P * P = P) (hP'h : P'ᴴ = P') (hP'P' : P' * P' = P')
    (hPP' : P * P' = 0) (hP'P : P' * P = 0) (hA : PosDefOn P A) (hB : PosDefOn P' B)
    (hσ : PosDefOn R (A + B)) (hκ1 : x / (1 - x) ≤ 1) :
    2 * qjs A (Φ B) ≤ Drel (A + B) (E (A + B)) := by
  have hE := TD.ce
  have hEσ : PosDefOn R (E (A + B)) := hE.posDefOn hER hσ
  have hQσ : PosDefOn (R * Qi) (Qi * E (A + B)) :=
    PosDefOn.proj_mul_of_commute hRh hRR TD.herm TD.idem hEσ hRQ.symm (TD.commute_map _)
  have hQσ' : PosDefOn P' (Qi * E (A + B)) := by rw [← hRQi]; exact hQσ
  have hW : Φ (Qi * E (A + B)) = (1 - Qi) * E (A + B) := by
    rw [hΦ]
    exact TD.transport_mul_fixed (hE.idem _)
  have hWon : PosDefOn P ((1 - Qi) * E (A + B)) := by
    have h1 := TD.posDefOn_transport hRh hRR hER hRQ hQσ
    rw [hRzi, ← hΦ, hW] at h1
    exact h1
  have hBR : PosDefOn (R * Qi) B := by rw [hRQi]; exact hB
  have hΦB : PosDefOn P (Φ B) := by
    have h1 := TD.posDefOn_transport hRh hRR hER hRQ hBR
    rw [hRzi, ← hΦ] at h1
    exact h1
  have k1 := two_mul_qjs_le_drelU_add hPh hPP hA hΦB hWon
  have k2 : drelU (Φ B) ((1 - Qi) * E (A + B)) ≤ x / (1 - x) * drelU B (Qi * E (A + B)) := by
    have h1 := TD.drelU_transport_le hRh hRR hER hRQ hBR hQσ
    rw [← hΦ, ← hΦ, hW] at h1
    exact h1
  have k3 : 0 ≤ drelU B (Qi * E (A + B)) := drelU_nonneg_of_posDefOn hP'h hP'P' hB hQσ'
  have k4 : x / (1 - x) * drelU B (Qi * E (A + B)) ≤ drelU B (Qi * E (A + B)) :=
    mul_le_of_le_one_left k3 hκ1
  have hsplit : (1 - Qi) * E (A + B) + Qi * E (A + B) = E (A + B) := by
    rw [← Matrix.add_mul, sub_add_cancel, Matrix.one_mul]
  have k5 : drelU (A + B) ((1 - Qi) * E (A + B) + Qi * E (A + B)) =
      drelU A ((1 - Qi) * E (A + B)) + drelU B (Qi * E (A + B)) :=
    drelU_add_of_proj hPP (hA.isSelfAdjoint hPh hPP) (hB.isSelfAdjoint hP'h hP'P')
      (hWon.isSelfAdjoint hPh hPP) (hQσ'.isSelfAdjoint hP'h hP'P') hA.proj_mul hA.mul_proj hWon.proj_mul
      hWon.mul_proj (mul_eq_zero_of_supp hPP' hB.proj_mul) (supp_mul_eq_zero hP'P hB.mul_proj)
      (mul_eq_zero_of_supp hPP' hQσ'.proj_mul) (supp_mul_eq_zero hP'P hQσ'.mul_proj)
  rw [hsplit] at k5
  have k6 : drelU (A + B) (E (A + B)) = Drel (A + B) (E (A + B)) := by
    simp only [drelU]
    rw [hE.trace]
    ring
  linarith

end Abstract

/-! ## The twirl of a region fixes its wall-preserving diagrams -/

section Diagram

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The independent twirl of `S` fixes `W_σ · Z` for a wall-preserving diagram `σ` of `S` and an operator `Z` on
the spectator of `S`. -/
theorem latIndepCE_locOp_sumCongr_mul_specOp (S : Finset (Fin n)) (σ₁ : Equiv.Perm (Fin p))
    (σ₂ : Equiv.Perm (Fin p')) (Z : Matrix (RegionSpec q S p p' α) (RegionSpec q S p p' α) ℂ) :
    latIndepCE p p' α S (locOp p p' α S (mixedPermOp (q ^ S.card) (Equiv.sumCongr σ₁ σ₂)) *
        specOp p p' α S Z) =
      locOp p p' α S (mixedPermOp (q ^ S.card) (Equiv.sumCongr σ₁ σ₂)) * specOp p p' α S Z := by
  have hf : latFwdCE p p' α S (locOp p p' α S (mixedPermOp (q ^ S.card) (Equiv.sumCongr σ₁ σ₂)) *
      specOp p p' α S Z) =
      locOp p p' α S (mixedPermOp (q ^ S.card) (Equiv.sumCongr σ₁ σ₂)) * specOp p p' α S Z := by
    rw [latFwdCE_eq_groupTwirl]
    refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
    exact ((commute_latFwdRep_locOp_sumCongr p p' α (Finset.Subset.refl S) u σ₁ σ₂).mul_right
      ((actsOn_latFwdRep p p' α S u).commute (fixesOn_specOp p p' α S Z))).eq
  have hc : latConjCE p p' α S (locOp p p' α S (mixedPermOp (q ^ S.card) (Equiv.sumCongr σ₁ σ₂)) *
      specOp p p' α S Z) =
      locOp p p' α S (mixedPermOp (q ^ S.card) (Equiv.sumCongr σ₁ σ₂)) * specOp p p' α S Z := by
    rw [latConjCE_eq_groupTwirl]
    refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
    exact ((commute_latConjRep_locOp_sumCongr p p' α (Finset.Subset.refl S) u σ₁ σ₂).mul_right
      ((actsOn_latConjRep p p' α S u).commute (fixesOn_specOp p p' α S Z))).eq
  show latConjCE p p' α S (latFwdCE p p' α S _) = _
  rw [hf, hc]

end Diagram

/-! ## Cells -/

section Cell

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The block `P_s X P_s` of the cell pattern `s`. -/
def cellBlk (v : Fin n ≃ Fin n) (m : ℕ) (s : Fin (n / m) → Bool) (X : LatW) : LatW :=
  patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s * X * patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s

/-- **The routed quantity** `j(s, i) = qjs(ρ̃^s, Φ_i ρ̃^{s[i ↦ true]})`, `ρ̃ = famPinch cellQ ρ`. -/
def jq (v : Fin n ≃ Fin n) (m : ℕ) (ρ : LatW) (s : Fin (n / m) → Bool) (i : Fin (n / m)) : ℝ :=
  qjs (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
    (cellTransport v m i (cellBlk v m (Function.update s i true)
      (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))

/-- **The witness quantity** `Y(s, u) = D(σ ‖ F_u σ)`, `σ = ρ̃^s + ρ̃^{s[u ↦ true]}`. -/
def Yq (v : Fin n ≃ Fin n) (m : ℕ) (ρ : LatW) (s : Fin (n / m) → Bool) (u : Fin (n / m)) : ℝ :=
  Drel (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) +
      cellBlk v m (Function.update s u true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
    (latIndepCE (r + 1) (r' + 1) α (cellSites v m u)
      (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) +
        cellBlk v m (Function.update s u true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))

/-- The blocks of `ρ̃` are those of `ρ`. -/
theorem cellBlk_famPinch (v : Fin n ≃ Fin n) (m : ℕ) (s : Fin (n / m) → Bool) (X : LatW) :
    cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) X) = cellBlk v m s X :=
  (isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m).patProj_mul_famPinch_mul s X

/-- **The other factors of a pattern, as a projection.** For `s i = false` there is an orthogonal projection `R`
fixed by `F_i`, commuting with `Q_i`, with `R Q_i = P_{s[i ↦ true]}` and `R (1 − Q_i) = P_s`. -/
theorem exists_cellRest_proj (v : Fin n ≃ Fin n) (m : ℕ) {s : Fin (n / m) → Bool} {i : Fin (n / m)}
    (hs : s i = false) :
    ∃ R : LatW, Rᴴ = R ∧ R * R = R ∧ latIndepCE (r + 1) (r' + 1) α (cellSites v m i) R = R ∧
      Commute R (latQ (r + 1) (r' + 1) α (cellSites v m i)) ∧
      R * latQ (r + 1) (r' + 1) α (cellSites v m i) =
        patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) ∧
      R * (1 - latQ (r + 1) (r' + 1) α (cellSites v m i)) =
        patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hQ0 := isProjFamily_update_zero hQ i
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (cellSites v m i)
  have hRQ : Commute (patProj (Function.update (cellQ (q := q) (r + 1) (r' + 1) α v m) i 0) s)
      (latQ (r + 1) (r' + 1) α (cellSites v m i)) := by
    refine Commute.symm (commute_patProj (fun b => ?_) s)
    by_cases hb : b = i
    · rw [hb, Function.update_self]
      exact Commute.zero_right _
    · rw [Function.update_of_ne hb]
      exact hQ.comm i b
  refine ⟨patProj (Function.update (cellQ (q := q) (r + 1) (r' + 1) α v m) i 0) s,
    hQ0.conjTranspose_patProj s, hQ0.patProj_mul_self s, ?_, hRQ, ?_, ?_⟩
  · refine hF.map_patProj (fun b => ?_) s
    by_cases hb : b = i
    · rw [hb, Function.update_self, map_zero]
    · rw [Function.update_of_ne hb, cellQ_apply]
      exact latIndepCE_latQ_of_disjoint (r + 1) (r' + 1) α
        (disjoint_cellSites v fun h => hb (Fin.ext h).symm)
  · rw [hRQ.eq]
    exact projSel_mul_patProj_update hQ hs true
  · have hc : Commute (patProj (Function.update (cellQ (q := q) (r + 1) (r' + 1) α v m) i 0) s)
        (1 - latQ (r + 1) (r' + 1) α (cellSites v m i)) := (Commute.one_right _).sub_right hRQ
    rw [hc.eq]
    have h1 := projSel_mul_patProj_update hQ hs false
    have e : Function.update s i false = s := by
      funext b
      by_cases hb : b = i
      · rw [hb, Function.update_self, hs]
      · rw [Function.update_of_ne hb]
    rw [e] at h1
    exact h1

/-- `κ = x / (1 − x)` lies in `[0, 1]` for `x = 2 P_r / q^{2m}`. -/
theorem kappa_mem (hq : 2 ≤ q) {m : ℕ} (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) :
    0 ≤ 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
        (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) ∧
      2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
        (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := leafConst_bounds (r := r) (r' := r') hq hα
  refine ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-! ### The pinching by the cells and the mixed twirl of a union of cells -/

/-- The pinching by all cells commutes with the mixed twirl of a region `S` that contains or avoids each cell. -/
theorem famPinch_regionCE_comm (hq : 1 ≤ q) (v : Fin n ≃ Fin n) (m : ℕ) {S : Finset (Fin n)}
    (hS : ∀ c : Fin (n / m), cellSites v m c ⊆ S ∨ Disjoint S (cellSites v m c)) (X : LatW) :
    famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) (regionCE (r + 1) (r' + 1) α S X) =
      regionCE (r + 1) (r' + 1) α S (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) X) := by
  refine (isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m).famPinch_comm (fun c Y => ?_) X
  rw [cellQ_apply]
  rcases hS c with h | h
  · rw [pinch_latQ_regionCE (r + 1) (r' + 1) α hq h Y, regionCE_pinch_latQ (r + 1) (r' + 1) α hq h Y]
  · have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α S
    have h1 : regionCE (r + 1) (r' + 1) α S (latQ (q := q) (r + 1) (r' + 1) α (cellSites v m c)) =
        latQ (r + 1) (r' + 1) α (cellSites v m c) := regionCE_latQ_of_disjoint (r + 1) (r' + 1) α h
    have h2 : regionCE (r + 1) (r' + 1) α S (1 - latQ (q := q) (r + 1) (r' + 1) α (cellSites v m c)) =
        1 - latQ (r + 1) (r' + 1) α (cellSites v m c) := by rw [map_sub, hE.map_one, h1]
    rw [pinch_apply, pinch_apply, map_add, hE.map_mul_mul_of_fixed h1 h1, hE.map_mul_mul_of_fixed h2 h2]

/-- The pinching by all cells does not increase the defect of the mixed twirl of a region that contains or avoids
each cell: `D(ρ̃ ‖ E_S ρ̃) ≤ D(ρ ‖ E_S ρ)`. -/
theorem Drel_famPinch_regionCE_le (hq : 1 ≤ q) (v : Fin n ≃ Fin n) (m : ℕ) {S : Finset (Fin n)}
    (hS : ∀ c : Fin (n / m), cellSites v m c ⊆ S ∨ Disjoint S (cellSites v m c)) {ρ : LatW} (hρ : ρ.PosDef) :
    Drel (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)
        (regionCE (r + 1) (r' + 1) α S (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) ≤
      Drel ρ (regionCE (r + 1) (r' + 1) α S ρ) := by
  rw [← famPinch_regionCE_comm hq v m hS ρ]
  exact (isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m).isCondExp_famPinch.Drel_le hρ
    ((isCondExp_regionCE (q := q) (r + 1) (r' + 1) α S).posDef hρ)

/-! ### The pattern conditional expectation of a leaf and the cell patterns -/

/-- The pattern conditional expectation of a leaf fixes every cell projector. -/
theorem leafPatCE_cellQ (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) (c : Fin (n / m)) :
    leafPatCE v m j (cellQ (q := q) (r + 1) (r' + 1) α v m c) = cellQ (q := q) (r + 1) (r' + 1) α v m c := by
  have h := patData_leaf (α := α) hq v hm hr hα j
  rw [leafPatCE_def]
  by_cases hc : c ∈ leafCells n m j
  · have hcQ : cellQ (q := q) (r + 1) (r' + 1) α v m c =
        leafQ v m j ((leafCells n m j).equivFin ⟨c, hc⟩) := by
      simp only [leafQ, Equiv.symm_apply_apply]
    rw [hcQ]
    exact patCE_member h _
  · have e : latIndepCE (r + 1) (r' + 1) α (leafSites v m j) (cellQ (q := q) (r + 1) (r' + 1) α v m c) =
        cellQ (q := q) (r + 1) (r' + 1) α v m c :=
      latIndepCE_latQ_of_disjoint (r + 1) (r' + 1) α (disjoint_leafSites_cellSites v m j hc)
    calc patCE (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)) (leafQ v m j)
          (cellQ (q := q) (r + 1) (r' + 1) α v m c)
        = patCE (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)) (leafQ v m j)
          (latIndepCE (r + 1) (r' + 1) α (leafSites v m j) (cellQ (q := q) (r + 1) (r' + 1) α v m c)) := by
          rw [e]
      _ = latIndepCE (r + 1) (r' + 1) α (leafSites v m j) (cellQ (q := q) (r + 1) (r' + 1) α v m c) :=
          h.patCE_E _
      _ = cellQ (q := q) (r + 1) (r' + 1) α v m c := e

/-- The pattern conditional expectation of a leaf fixes every cell pattern projector. -/
theorem leafPatCE_patProj (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) (s : Fin (n / m) → Bool) :
    leafPatCE v m j (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s) =
      patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s :=
  (isCondExp_leafPatCE hq v hm hr hα j).map_patProj (fun c => leafPatCE_cellQ hq v hm hr hα j c) s

/-- The pattern conditional expectation of a leaf maps each cell block into itself:
`F^pat(P_s X P_s) = P_s F^pat(X) P_s`. -/
theorem leafPatCE_cellBlk (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) (s : Fin (n / m) → Bool) (X : LatW) :
    leafPatCE v m j (cellBlk v m s X) = cellBlk v m s (leafPatCE v m j X) :=
  (isCondExp_leafPatCE hq v hm hr hα j).map_mul_mul_of_fixed (leafPatCE_patProj hq v hm hr hα j s)
    (leafPatCE_patProj hq v hm hr hα j s) X

/-- **The pattern conditional expectation of a cell block** is `P_s a` for a fixed point `a` of `F_L`. -/
theorem exists_leafPatCE_cellBlk (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) (s : Fin (n / m) → Bool) (X : LatW) :
    ∃ a : LatW, latIndepCE (r + 1) (r' + 1) α (leafSites v m j) a = a ∧
      leafPatCE v m j (cellBlk v m s X) = patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s * a := by
  have h := patData_leaf (α := α) hq v hm hr hα j
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hF := isCondExp_leafPatCE (α := α) hq v hm hr hα j
  have hFP := leafPatCE_patProj (α := α) hq v hm hr hα j s
  have hPl : patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
      patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j)
        (fun b => s ((leafCells n m j).equivFin.symm b).1) =
      patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s := by
    have h1 := hQ.patProj_mul_patProj_comp s (fun b => ((leafCells n m j).equivFin.symm b).1)
      (fun b => s ((leafCells n m j).equivFin.symm b).1)
    have hcond : ∀ b, s ((leafCells n m j).equivFin.symm b).1 =
        (fun b => s ((leafCells n m j).equivFin.symm b).1) b := fun _ => rfl
    rw [ite_eq_left hcond] at h1
    exact h1
  refine ⟨patCoeff (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)) (leafQ v m j)
    (fun b => s ((leafCells n m j).equivFin.symm b).1) (cellBlk v m s X), h.E_patCoeff _ _, ?_⟩
  have hY : leafPatCE v m j (cellBlk v m s X) =
      patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s * leafPatCE v m j (cellBlk v m s X) := by
    have h2 := hF.mul_left (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)
      (X * patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)
    rw [hFP] at h2
    have e : cellBlk v m s X = patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
        (X * patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s) := Matrix.mul_assoc _ _ _
    rw [e, h2, ← Matrix.mul_assoc, hQ.patProj_mul_self s]
  rw [hY]
  calc patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s * leafPatCE v m j (cellBlk v m s X)
      = patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
          (patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j)
            (fun b => s ((leafCells n m j).equivFin.symm b).1) *
          patCE (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)) (leafQ v m j)
            (cellBlk v m s X)) := by
        rw [← Matrix.mul_assoc, hPl, leafPatCE_def]
    _ = patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
          (patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j)
            (fun b => s ((leafCells n m j).equivFin.symm b).1) *
          patCoeff (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)) (leafQ v m j)
            (fun b => s ((leafCells n m j).equivFin.symm b).1) (cellBlk v m s X)) := by
        rw [h.patProj_mul_patCE]
    _ = patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
          patCoeff (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)) (leafQ v m j)
            (fun b => s ((leafCells n m j).equivFin.symm b).1) (cellBlk v m s X) := by
        rw [← Matrix.mul_assoc, hPl]

/-- **`Φ_i(F^pat ρ^{s[i ↦ true]})` is fixed by `F^pat`** (`i` a cell of the leaf, `s i = false`). -/
theorem leafPatCE_cellTransport_fixed (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m)
    (hr : n % m ≤ n / m) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) {i : Fin (n / m)}
    (hi : i ∈ leafCells n m j) {s : Fin (n / m) → Bool} (hs : s i = false) (X : LatW) :
    leafPatCE v m j (cellTransport v m i (leafPatCE v m j (cellBlk v m (Function.update s i true) X))) =
      cellTransport v m i (leafPatCE v m j (cellBlk v m (Function.update s i true) X)) := by
  obtain ⟨a, ha, he⟩ := exists_leafPatCE_cellBlk hq v hm hr hα j (Function.update s i true) X
  rw [he, cellTransport_mul_fixed_leaf hq v hm hr hα (cellSites_subset_leafSites v m j hi) s hs ha]
  have hF := isCondExp_leafPatCE (α := α) hq v hm hr hα j
  have hFa : leafPatCE v m j a = a := by
    rw [← ha]
    exact leafPatCE_latIndepCE hq v hm hr hα j a
  have h1 := hF.mul_left (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s) a
  rw [leafPatCE_patProj hq v hm hr hα j s, hFa] at h1
  exact h1

/-! ### The free patterns of a leaf -/

/-- `P_s (1 − Z_L) = P_s` if a cell of the leaf is pair-free in `s`, and `0` otherwise
(`Z_L = patProj (leafQ …) (fun _ => false)`). -/
theorem patProj_mul_one_sub_leafZ (v : Fin n ≃ Fin n) (m j : ℕ) (s : Fin (n / m) → Bool) :
    patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
        (1 - patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (fun _ => false)) =
      if ∃ i ∈ leafCells n m j, s i = true then patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s else 0 := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have h1 := hQ.patProj_mul_patProj_comp s (fun b => ((leafCells n m j).equivFin.symm b).1) (fun _ => false)
  have hiff : (∀ b, s ((leafCells n m j).equivFin.symm b).1 = false) ↔ ¬∃ i ∈ leafCells n m j, s i = true := by
    constructor
    · rintro hall ⟨i, hi, hsi⟩
      have h2 := hall ((leafCells n m j).equivFin ⟨i, hi⟩)
      simp [hsi] at h2
    · intro hn b
      cases hb : s ((leafCells n m j).equivFin.symm b).1
      · rfl
      · exact absurd ⟨_, ((leafCells n m j).equivFin.symm b).2, hb⟩ hn
  rw [Matrix.mul_sub, Matrix.mul_one]
  by_cases hex : ∃ i ∈ leafCells n m j, s i = true
  · rw [ite_eq_right (fun h => (hiff.1 h) hex)] at h1
    rw [ite_eq_left hex]
    have h1' : patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
        patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (fun _ => false) = 0 := h1
    rw [h1', sub_zero]
  · rw [ite_eq_left (hiff.2 hex)] at h1
    rw [ite_eq_right hex]
    have h1' : patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
        patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (fun _ => false) =
        patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s := h1
    rw [h1', sub_self]

/-- `(1 − Z_L) P_s = P_s` if a cell of the leaf is pair-free in `s`, and `0` otherwise. -/
theorem one_sub_leafZ_mul_patProj (v : Fin n ≃ Fin n) (m j : ℕ) (s : Fin (n / m) → Bool) :
    (1 - patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (fun _ => false)) *
        patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s =
      if ∃ i ∈ leafCells n m j, s i = true then patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s else 0 := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hZc : ∀ c, Commute (patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (fun _ => false))
      (cellQ (q := q) (r + 1) (r' + 1) α v m c) := fun c =>
    (commute_patProj (fun b => hQ.comm c _) _).symm
  have hZP : Commute (patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (fun _ => false))
      (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s) := commute_patProj hZc s
  rw [((Commute.one_left _).sub_left hZP).eq, patProj_mul_one_sub_leafZ]

/-- `Q_B Ω^{ij}_L = 0` for `B ⊆ L`. -/
theorem latQ_mul_latPair_of_subset (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : latQ (q := q) (r + 1) (r' + 1) α B * latPair α L i j = 0 := by
  rw [← Finset.union_sdiff_of_subset h, ← latPair_mul_of_disjoint hq Finset.disjoint_sdiff i j,
    ← Matrix.mul_assoc, latQ_mul_latPair hq B i j, Matrix.zero_mul]

/-- **N0 (M7): the free patterns of a leaf.** The blocks of `ρ̃` in which some cell of the leaf is pair-free cost
at most the mixed-twirl defect of the leaf:
`Σ_{s : some leaf cell free} D(ρ̃^s ‖ F^pat ρ̃^s) ≤ D(ρ ‖ E_L ρ)`. -/
theorem sum_free_Drel_leafPatCE_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m)
    (hr : n % m ≤ n / m) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) {ρ : LatW} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => ∃ i ∈ leafCells n m j, s i = true),
        Drel (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
          (leafPatCE v m j (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))) ≤
      Drel ρ (regionCE (r + 1) (r' + 1) α (leafSites v m j) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hP := hQ.isCondExp_famPinch
  have h := patData_leaf (α := α) hq v hm hr hα j
  have hF := isCondExp_leafPatCE (α := α) hq v hm hr hα j
  have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hP.posDef hρ
  have htrt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).trace.re = 1 := by
    rw [hP.trace]
    exact htr
  obtain ⟨Z, hZ⟩ : ∃ Z : LatW, Z = patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (fun _ => false) :=
    ⟨_, rfl⟩
  have hZh : Zᴴ = Z := by rw [hZ]; exact h.fam.conjTranspose_patProj _
  have hZZ : Z * Z = Z := by rw [hZ]; exact h.fam.patProj_mul_self _
  have hQh : (1 - Z)ᴴ = 1 - Z := by rw [conjTranspose_sub, conjTranspose_one, hZh]
  have hQQ : (1 - Z) * (1 - Z) = 1 - Z := compl_mul_compl hZZ
  have hFQ : leafPatCE v m j (1 - Z) = 1 - Z := by
    rw [map_sub, hF.map_one, hZ, leafPatCE_def, h.patCE_patProj]
  have hcomm : ∀ X, (1 - Z) * regionCE (r + 1) (r' + 1) α (leafSites v m j) X =
      regionCE (r + 1) (r' + 1) α (leafSites v m j) X * (1 - Z) := by
    intro X
    have hc : Commute (regionCE (r + 1) (r' + 1) α (leafSites v m j) X) Z := by
      rw [hZ]
      exact commute_patProj (fun b => (commute_of_mul_eq (latQ_mul_regionCE_of_subset (r + 1) (r' + 1) α hq1
        (cellSites_subset_leafSites v m j ((leafCells n m j).equivFin.symm b).2) X)).symm) _
    exact ((Commute.one_left _).sub_left hc.symm).eq
  have hZΩ : ∀ (i' : Fin (r + 1)) (j' : Fin (r' + 1)),
      (1 - Z) * latPair (q := q) α (leafSites v m j) i' j' = 0 := by
    intro i' j'
    have h1 : Z * latPair (q := q) α (leafSites v m j) i' j' = latPair α (leafSites v m j) i' j' := by
      rw [hZ]
      refine patProj_mul_of_forall _ _ fun b => ?_
      show (1 - latQ (r + 1) (r' + 1) α (cellSites v m ((leafCells n m j).equivFin.symm b).1)) *
        latPair α (leafSites v m j) i' j' = latPair α (leafSites v m j) i' j'
      rw [Matrix.sub_mul, Matrix.one_mul, latQ_mul_latPair_of_subset hq1
        (cellSites_subset_leafSites v m j ((leafCells n m j).equivFin.symm b).2), sub_zero]
    rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_self]
  have hfix : ∀ X, leafPatCE v m j ((1 - Z) * regionCE (r + 1) (r' + 1) α (leafSites v m j) X) =
      (1 - Z) * regionCE (r + 1) (r' + 1) α (leafSites v m j) X := by
    intro X
    obtain ⟨C, hC⟩ := regionCE_eq_sum_locOp_mul_specOp (r + 1) (r' + 1) α (leafSites v m j) X
    rw [hC, Matrix.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases eq_sumCongr_or_crosses σ with ⟨σ₁, σ₂, rfl⟩ | ⟨⟨i', j', hij⟩, -⟩
    · rw [hZ, leafPatCE_def]
      exact patCE_one_sub_mul_fixed h
        (latIndepCE_locOp_sumCongr_mul_specOp (r + 1) (r' + 1) α (leafSites v m j) σ₁ σ₂ _) _
    · have h0 : (1 - Z) * locOp (r + 1) (r' + 1) α (leafSites v m j)
          (mixedPermOp (q ^ (leafSites v m j).card) σ) = 0 := by
        rw [← latPair_mul_locOp_mixedPermOp_of_cross hq1 (leafSites v m j) hij, ← Matrix.mul_assoc, hZΩ,
          Matrix.zero_mul]
      rw [← Matrix.mul_assoc, h0, Matrix.zero_mul, map_zero]
  have hc := Drel_compress_le hE hF hQh hQQ hFQ hcomm hfix hρt htrt
  have hsum : (1 - Z) * famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ * (1 - Z) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => ∃ i ∈ leafCells n m j, s i = true),
        patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s * famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ *
          patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s := by
    have hid := hP.idem ρ
    calc (1 - Z) * famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ * (1 - Z)
        = (1 - Z) * famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m)
            (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) * (1 - Z) := by rw [hid]
      _ = ∑ s, (1 - Z) * patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
            famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ *
            (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s * (1 - Z)) := by
          rw [famPinch_apply (cellQ (q := q) (r + 1) (r' + 1) α v m)
            (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ), Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Matrix.mul_assoc]
      _ = ∑ s, if ∃ i ∈ leafCells n m j, s i = true then
            patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s * famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ *
              patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hZ, one_sub_leafZ_mul_patProj, patProj_mul_one_sub_leafZ]
          by_cases hs : ∃ i ∈ leafCells n m j, s i = true
          · rw [ite_eq_left hs, ite_eq_left hs]
          · rw [ite_eq_right hs, ite_eq_right hs]
            simp
      _ = _ := (Finset.sum_filter _ _).symm
  have hS : ∀ c : Fin (n / m), cellSites v m c ⊆ leafSites v m j ∨ Disjoint (leafSites v m j) (cellSites v m c) :=
    fun c => if hc : c ∈ leafCells n m j then Or.inl (cellSites_subset_leafSites v m j hc)
      else Or.inr (disjoint_leafSites_cellSites v m j hc)
  calc ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => ∃ i ∈ leafCells n m j, s i = true),
        Drel (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
          (leafPatCE v m j (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))
      = Drel ((1 - Z) * famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ * (1 - Z))
          (leafPatCE v m j ((1 - Z) * famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ * (1 - Z))) := by
        rw [hsum]
        exact (hQ.Drel_sum_patProj hF (fun c => leafPatCE_cellQ hq v hm hr hα j c) hρt.isHermitian _).symm
    _ ≤ Drel (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)
          (regionCE (r + 1) (r' + 1) α (leafSites v m j) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
        hc
    _ ≤ Drel ρ (regionCE (r + 1) (r' + 1) α (leafSites v m j) ρ) := Drel_famPinch_regionCE_le hq1 v m hS hρ

/-! ### The routed quantities -/

/-- **N1.** For a cell `i` of the leaf with `s i = false`, `τ = F^pat ρ̃`:
`qjs(τ^s, Φ_i τ^{s[i ↦ true]}) ≤ 2 j(s, i) + κ D(ρ̃^{s[i ↦ true]} ‖ F^pat ρ̃^{s[i ↦ true]})`. -/
theorem qjs_tau_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) {ρ : LatW} (hρ : ρ.PosDef) (s : Fin (n / m) → Bool)
    {i : Fin (n / m)} (hi : i ∈ leafCells n m j) (hs : s i = false) :
    qjs (cellBlk v m s (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))
        (cellTransport v m i (cellBlk v m (Function.update s i true)
          (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))) ≤
      2 * jq v m ρ s i +
        2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
            (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) *
          Drel (cellBlk v m (Function.update s i true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
            (leafPatCE v m j
              (cellBlk v m (Function.update s i true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))) := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hQ.isCondExp_famPinch.posDef hρ
  have hF := isCondExp_leafPatCE (α := α) hq v hm hr hα j
  have TD := transportData_cell (α := α) hq v hm hr i hα
  obtain ⟨R, hRh, hRR, hER, hRQ, hRQi, hRzi⟩ :=
    exists_cellRest_proj (q := q) (r := r) (r' := r') (α := α) v m hs
  have hA : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)
      (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj s) (hQ.patProj_mul_self s) hρt
  have hB : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true))
      (cellBlk v m (Function.update s i true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _) hρt
  rw [← leafPatCE_cellBlk hq v hm hr hα j s, ← leafPatCE_cellBlk hq v hm hr hα j (Function.update s i true)]
  exact qjs_patCE_transport_le hF TD (fun Y => cellTransport_apply v m i Y) hRh hRR hER hRQ hRQi hRzi
    (hQ.conjTranspose_patProj s) (hQ.patProj_mul_self s) (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _)
    (leafPatCE_patProj hq v hm hr hα j s) (leafPatCE_patProj hq v hm hr hα j _) hA hB
    (leafPatCE_cellTransport_fixed hq v hm hr hα j hi hs _) (kappa_mem (r := r) (r' := r') hq hα).1

/-- **N2.** For a cell `i₀` of the leaf with `s i₀ = false` and `(r + 1) + (r' + 1) ≤ k`:
`D(ρ̃^s ‖ F^pat ρ̃^s) ≤ K₃ (8 j(s, i₀) + 4 κ D(ρ̃^{s[i₀ ↦ true]} ‖ F^pat ρ̃^{s[i₀ ↦ true]}))`,
`K₃ = 10 + (52/5) log q^{4k(m+1)}`. -/
theorem Drel_fullyPaired_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {k : ℕ} (hpk : (r + 1) + (r' + 1) ≤ k) (j : ℕ) {ρ : LatW}
    (hρ : ρ.PosDef) (s : Fin (n / m) → Bool) {i₀ : Fin (n / m)} (hi₀ : i₀ ∈ leafCells n m j)
    (hs : s i₀ = false) :
    Drel (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
        (leafPatCE v m j (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))) ≤
      (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1)))) *
        (8 * jq v m ρ s i₀ +
          4 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
            (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) *
          Drel (cellBlk v m (Function.update s i₀ true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
            (leafPatCE v m j
              (cellBlk v m (Function.update s i₀ true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))) := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hQ.isCondExp_famPinch.posDef hρ
  have hF := isCondExp_leafPatCE (α := α) hq v hm hr hα j
  have TD := transportData_cell (α := α) hq v hm hr i₀ hα
  obtain ⟨R, hRh, hRR, hER, hRQ, hRQi, hRzi⟩ :=
    exists_cellRest_proj (q := q) (r := r) (r' := r') (α := α) v m hs
  have hA : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)
      (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj s) (hQ.patProj_mul_self s) hρt
  have hB : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i₀ true))
      (cellBlk v m (Function.update s i₀ true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _) hρt
  have hc : (1 : ℝ) ≤ (q : ℝ) ^ (4 * k * (m + 1)) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  have hle : ((((q : ℝ) ^ (4 * k * (m + 1)) : ℝ) : ℂ) •
      leafPatCE v m j (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) -
      cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)).PosSemidef := by
    have e : (((q : ℝ) ^ (4 * k * (m + 1)) : ℝ) : ℂ) = (q : ℂ) ^ (4 * k * (m + 1)) := by
      rw [Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [e]
    exact posSemidef_smul_leafPatCE_sub hq v hm hr hα hpk j
      (hA.posSemidef (hQ.conjTranspose_patProj s) (hQ.patProj_mul_self s))
      (famPinch_patProj_block hQ s _)
  exact Drel_patCE_transport_le hF TD (fun Y => cellTransport_apply v m i₀ Y) hRh hRR hER hRQ hRQi hRzi
    (hQ.conjTranspose_patProj s) (hQ.patProj_mul_self s) (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _)
    (leafPatCE_patProj hq v hm hr hα j s) (leafPatCE_patProj hq v hm hr hα j _) hA hB
    (leafPatCE_cellTransport_fixed hq v hm hr hα j hi₀ hs _) (kappa_mem (r := r) (r' := r') hq hα).1 hc hle

/-- **The index bound of a block** (any pattern `s`): `D(ρ̃^s ‖ F^pat ρ̃^s) ≤ log q^{4k(m+1)} · tr ρ^s`. -/
theorem Drel_fullyPaired_le_log (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {k : ℕ} (hpk : (r + 1) + (r' + 1) ≤ k) (j : ℕ) {ρ : LatW}
    (hρ : ρ.PosDef) (s : Fin (n / m) → Bool) :
    Drel (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
        (leafPatCE v m j (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))) ≤
      Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * (cellBlk v m s ρ).trace.re := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hQ.isCondExp_famPinch.posDef hρ
  have hF := isCondExp_leafPatCE (α := α) hq v hm hr hα j
  have hPh := hQ.conjTranspose_patProj s
  have hPP := hQ.patProj_mul_self s
  have hA : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)
      (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef hPh hPP hρt
  have hFA := hF.posDefOn (leafPatCE_patProj hq v hm hr hα j s) hA
  have hc : (1 : ℝ) ≤ (q : ℝ) ^ (4 * k * (m + 1)) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  have hle : ((((q : ℝ) ^ (4 * k * (m + 1)) : ℝ) : ℂ) •
      leafPatCE v m j (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) -
      cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)).PosSemidef := by
    have e : (((q : ℝ) ^ (4 * k * (m + 1)) : ℝ) : ℂ) = (q : ℂ) ^ (4 * k * (m + 1)) := by
      rw [Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [e]
    exact posSemidef_smul_leafPatCE_sub hq v hm hr hα hpk j (hA.posSemidef hPh hPP)
      (famPinch_patProj_block hQ s _)
  calc Drel (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
        (leafPatCE v m j (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))
      ≤ Real.log ((q : ℝ) ^ (4 * k * (m + 1))) *
          (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)).trace.re :=
        Drel_le_log_mul_trace_on hPh hPP hA hFA hc hle
    _ = Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * (cellBlk v m s ρ).trace.re := by
        rw [cellBlk_famPinch]

/-- **S1.** `j(s, u) ≤ Y(s, u) / 2` for `s u = false`. -/
theorem jq_le_half_Yq (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {ρ : LatW} (hρ : ρ.PosDef) (s : Fin (n / m) → Bool)
    {u : Fin (n / m)} (hs : s u = false) : jq v m ρ s u ≤ Yq v m ρ s u / 2 := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hQ.isCondExp_famPinch.posDef hρ
  have TD := transportData_cell (α := α) hq v hm hr u hα
  obtain ⟨R, hRh, hRR, hER, hRQ, hRQi, hRzi⟩ :=
    exists_cellRest_proj (q := q) (r := r) (r' := r') (α := α) v m hs
  have hne : s ≠ Function.update s u true := by
    intro h
    have h1 := congrFun h u
    rw [Function.update_self, hs] at h1
    exact Bool.false_ne_true h1
  have hA : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)
      (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj s) (hQ.patProj_mul_self s) hρt
  have hB : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s u true))
      (cellBlk v m (Function.update s u true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _) hρt
  have hRsum : R = patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s +
      patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s u true) := by
    calc R = R * (1 - latQ (r + 1) (r' + 1) α (cellSites v m u)) +
          R * latQ (r + 1) (r' + 1) α (cellSites v m u) := by
          rw [← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
      _ = _ := by rw [hRzi, hRQi]
  have hσ : PosDefOn R (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) +
      cellBlk v m (Function.update s u true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) := by
    have e : cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) +
        cellBlk v m (Function.update s u true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) =
        R * famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ * R := by
      rw [hRsum]
      simp only [cellBlk, Matrix.add_mul, Matrix.mul_add, patProj_mul_famPinch_mul_of_ne hQ hne,
        patProj_mul_famPinch_mul_of_ne hQ (Ne.symm hne), add_zero, zero_add]
    rw [e]
    exact posDefOn_one_sub_of_posDef hRh hRR hρt
  have key : 2 * jq v m ρ s u ≤ Yq v m ρ s u :=
    two_mul_qjs_transport_le_Drel TD (fun Y => cellTransport_apply v m u Y) hRh hRR hER hRQ hRQi hRzi
      (hQ.conjTranspose_patProj s) (hQ.patProj_mul_self s) (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _)
      (hQ.patProj_mul_of_ne hne) (hQ.patProj_mul_of_ne (Ne.symm hne)) hA hB hσ
      (kappa_mem (r := r) (r' := r') hq hα).2
  linarith

/-- **S2.** For distinct cells `u`, `w`: `Σ_{s : s w, ¬ s u} Y(s, u) ≤ D(ρ ‖ E_{u ∪ w} ρ)`. -/
theorem sum_Yq_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} {ρ : LatW} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) {u w : Fin (n / m)} (huw : u ≠ w) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => s w = true ∧ s u = false), Yq v m ρ s u ≤
      Drel ρ (regionCE (r + 1) (r' + 1) α (cellSites v m u ∪ cellSites v m w) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hP := hQ.isCondExp_famPinch
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hP.posDef hρ
  have htrt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).trace.re = 1 := by
    rw [hP.trace]
    exact htr
  have hdis : Disjoint (cellSites v m u) (cellSites v m w) := disjoint_cellSites v fun h => huw (Fin.ext h)
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (cellSites v m u)
  have hW := Drel_witness_le (α := α) hq1 hdis hρt htrt
  have hS : ∀ c : Fin (n / m), cellSites v m c ⊆ cellSites v m u ∪ cellSites v m w ∨
      Disjoint (cellSites v m u ∪ cellSites v m w) (cellSites v m c) := by
    intro c
    by_cases hcu : c = u
    · rw [hcu]
      exact Or.inl Finset.subset_union_left
    · by_cases hcw : c = w
      · rw [hcw]
        exact Or.inl Finset.subset_union_right
      · exact Or.inr (Finset.disjoint_union_left.2 ⟨disjoint_cellSites v fun h => hcu (Fin.ext h).symm,
          disjoint_cellSites v fun h => hcw (Fin.ext h).symm⟩)
  have hd : ∀ b c : Fin (n / m), b ≠ c → Disjoint ((fun c : Fin (n / m) => cellSites v m c) b)
      ((fun c : Fin (n / m) => cellSites v m c) c) := fun b c h => disjoint_cellSites v fun h' => h (Fin.ext h')
  have hid : latQ (q := q) (r + 1) (r' + 1) α (cellSites v m w) * famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ *
      latQ (q := q) (r + 1) (r' + 1) α (cellSites v m w) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => s w = true ∧ s u = false),
        (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) +
          cellBlk v m (Function.update s u true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) := by
    have h1 := hQ.mul_famPinch_mul w (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)
    rw [hP.idem ρ] at h1
    exact h1.trans (sum_filter_update_pair _ huw)
  have hmem : ∀ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => s w = true ∧ s u = false),
      s u = false := fun s hs => (Finset.mem_filter.1 hs).2.2
  have hneu : ∀ {s : Fin (n / m) → Bool}, s u = false → s ≠ Function.update s u true := fun {s} hs h => by
    have h1 := congrFun h u
    rw [Function.update_self, hs] at h1
    exact Bool.false_ne_true h1
  have hsum := hF.Drel_sum_of_orthogonal
    (Finset.univ.filter (fun s : Fin (n / m) → Bool => s w = true ∧ s u = false))
    (fun s => patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s +
      patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s u true))
    (fun s => cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) +
      cellBlk v m (Function.update s u true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
    (fun s hs => (pair_proj_facts (hQ.patProj_mul_self s) (hQ.patProj_mul_self _)
      (hQ.patProj_mul_of_ne (hneu (hmem s hs))) (hQ.patProj_mul_of_ne (hneu (hmem s hs)).symm)
      (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)).1)
    (fun s₁ h₁ s₂ h₂ h12 => by
      have hu₁ := hmem s₁ h₁
      have hu₂ := hmem s₂ h₂
      have n1 : s₁ ≠ Function.update s₂ u true := fun h => by
        have h3 := congrFun h u
        rw [Function.update_self, hu₁] at h3
        exact Bool.false_ne_true h3
      have n2 : Function.update s₁ u true ≠ s₂ := fun h => by
        have h3 := congrFun h u
        rw [Function.update_self, hu₂] at h3
        exact Bool.false_ne_true h3.symm
      have n3 : Function.update s₁ u true ≠ Function.update s₂ u true := fun h => h12 (by
        funext b
        by_cases hb : b = u
        · rw [hb, hu₁, hu₂]
        · have h3 := congrFun h b
          rwa [Function.update_of_ne hb, Function.update_of_ne hb] at h3)
      show (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s₁ +
          patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s₁ u true)) *
        (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s₂ +
          patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s₂ u true)) = 0
      simp only [Matrix.add_mul, Matrix.mul_add, hQ.patProj_mul_of_ne h12, hQ.patProj_mul_of_ne n1,
        hQ.patProj_mul_of_ne n2, hQ.patProj_mul_of_ne n3, add_zero])
    (fun s hs => (cellFam_release (q := q) (r + 1) (r' + 1) α (fun c : Fin (n / m) => cellSites v m c) hd u
      (hmem s hs)).1)
    (fun s _ => (hQ.isHermitian_block s hρt.isHermitian).add
      (hQ.isHermitian_block (Function.update s u true) hρt.isHermitian))
    (fun s hs => (pair_proj_facts (hQ.patProj_mul_self s) (hQ.patProj_mul_self _)
      (hQ.patProj_mul_of_ne (hneu (hmem s hs))) (hQ.patProj_mul_of_ne (hneu (hmem s hs)).symm)
      (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)).2.1)
    (fun s hs => (pair_proj_facts (hQ.patProj_mul_self s) (hQ.patProj_mul_self _)
      (hQ.patProj_mul_of_ne (hneu (hmem s hs))) (hQ.patProj_mul_of_ne (hneu (hmem s hs)).symm)
      (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)).2.2)
  calc ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => s w = true ∧ s u = false), Yq v m ρ s u
      = Drel (∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => s w = true ∧ s u = false),
            (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) +
              cellBlk v m (Function.update s u true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))
          (latIndepCE (r + 1) (r' + 1) α (cellSites v m u)
            (∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => s w = true ∧ s u = false),
              (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) +
                cellBlk v m (Function.update s u true)
                  (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))) := hsum.symm
    _ = Drel (latQ (q := q) (r + 1) (r' + 1) α (cellSites v m w) *
            famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ * latQ (q := q) (r + 1) (r' + 1) α (cellSites v m w))
          (latIndepCE (r + 1) (r' + 1) α (cellSites v m u)
            (latQ (q := q) (r + 1) (r' + 1) α (cellSites v m w) *
              famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ *
                latQ (q := q) (r + 1) (r' + 1) α (cellSites v m w))) := by rw [hid]
    _ ≤ Drel (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)
          (regionCE (r + 1) (r' + 1) α (cellSites v m u ∪ cellSites v m w)
            (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) := hW
    _ ≤ Drel ρ (regionCE (r + 1) (r' + 1) α (cellSites v m u ∪ cellSites v m w) ρ) :=
        Drel_famPinch_regionCE_le hq1 v m hS hρ

end Cell

end StrongKDesign

end
