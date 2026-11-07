import Mathlib
import BrauerLevels.Generic.Statement
import BrauerLevels.Config.Split
import BrauerLevels.Config.Jcomb
import BrickworkGap.Coderanged.LinIndep
import BrickworkGap.Coderanged.Abstract

/-!
# Dual vectors and Theorem 4.1 (a), (b) (note §4, L231–262)

Proofs for `BrauerLevels/Generic/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.
Throughout `t ≤ qₓ` for every site, so the states `[c]` are linearly independent ((F2)) and the Gram
matrix `G_t` is invertible.

Main results:

* `genericF2 : GenericF2` ((F2), L399; it is `BrickworkGap.permStateN_linearIndependent`).
* `genericDual : GenericDual` (L234): `⟨[c'], c*⟩ = δ_{cc'}`, from `G G⁻¹ = 1`.
* `eq_sum_inner_smul_cstar`: every `v ∈ permSpan` is `∑_c ⟨[c], v⟩ c*` (proof of (a), L254);
  `eq_sum_inner_smul_configP_cstar`: every `v ∈ 𝒮_π` is `∑_c ⟨[c], v⟩ P_π c*`.
* `genericBasisA : GenericBasisA` (Theorem 4.1 (a), L239, L254).
* `genericProjDual : GenericProjDual` (Theorem 4.1 (b), L240, L256); the uniqueness part is
  `eq_P_cstar_of_inner`.
* `linearIndependent_of_dual`: a family with a dual family of states is linearly independent.
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ} {q : Fin N → ℕ} {t : ℕ}

/-! ### (F2) and duality -/

theorem genericF2 : GenericF2 (N := N) := fun q t ht => permStateN_linearIndependent q t ht

theorem isUnit_det_genGram (ht : ∀ x, t ≤ q x) : IsUnit (genGram q t).det :=
  isUnit_iff_ne_zero.2
    (Matrix.det_gram_ne_zero_iff_linearIndependent.2 (permStateN_linearIndependent q t ht))

theorem coe_cstar (c : Fin N → Perm (Fin t)) :
    (cstar q t c : Hilb q t) = ∑ c', (genGram q t)⁻¹ c' c • permStateN q t c' := rfl

theorem inner_permStateN_cstar (ht : ∀ x, t ≤ q x) (c c' : Fin N → Perm (Fin t)) :
    inner ℂ (permStateN q t c') (cstar q t c : Hilb q t) = if c' = c then 1 else 0 := by
  have h1 : genGram q t * (genGram q t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_genGram ht)
  have h2 := congrFun (congrFun h1 c') c
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  rw [← h2, coe_cstar, inner_sum]
  refine Finset.sum_congr rfl fun c'' _ => ?_
  rw [inner_smul_right, genGram, Matrix.gram_apply, mul_comm]

theorem genericDual : GenericDual (N := N) := fun _ _ ht c c' => inner_permStateN_cstar ht c c'

/-! ### Linear independence from a dual family -/

/-- A family `f` in `permSpan` with states `e` such that `⟨e i, f j⟩ = δ_{ij}` is linearly
independent. -/
theorem linearIndependent_of_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → permSpan q t)
    (e : ι → Hilb q t) (h : ∀ i j, inner ℂ (e i) (f j : Hilb q t) = if i = j then 1 else 0) :
    LinearIndependent ℂ f := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have h1 := congrArg (fun v : permSpan q t => inner ℂ (e i) (v : Hilb q t)) hg
  simpa [Submodule.coe_sum, inner_sum, inner_smul_right, h] using h1

/-! ### Expansions -/

/-- Every `v ∈ permSpan` is `∑_c ⟨[c], v⟩ c*` (L254). -/
theorem eq_sum_inner_smul_cstar (ht : ∀ x, t ≤ q x) (v : permSpan q t) :
    v = ∑ c, inner ℂ (permStateN q t c) (v : Hilb q t) • cstar q t c := by
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]
  refine Abstract.eq_of_mem_span_of_inner_eq (b := permStateN q t) v.2
    (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (cstar q t c).2) fun c' => ?_
  simp only [Submodule.coe_smul, inner_sum, inner_smul_right, inner_permStateN_cstar ht]
  simp

theorem coe_configP_apply (π : Setoid (Fin N)) (v : permSpan q t) :
    (configP q t π v : Hilb q t) = P q t π (v : Hilb q t) := rfl

theorem mem_configS_iff_coe (π : Setoid (Fin N)) (v : permSpan q t) :
    v ∈ configS q t π ↔ (v : Hilb q t) ∈ S q t π := Iff.rfl

/-- Every `v ∈ 𝒮_π` is `∑_c ⟨[c], v⟩ P_π c*`. -/
theorem eq_sum_inner_smul_configP_cstar (ht : ∀ x, t ≤ q x) (π : Setoid (Fin N)) {v : permSpan q t}
    (hv : v ∈ configS q t π) :
    v = ∑ c, inner ℂ (permStateN q t c) (v : Hilb q t) • configP q t π (cstar q t c) := by
  have h1 := congrArg (configP q t π) (eq_sum_inner_smul_cstar ht v)
  rw [(mem_configS_iff π v).1 hv, map_sum] at h1
  simpa only [map_smul] using h1

/-! ### Theorem 4.1 (a) -/

theorem cstar_mem_top (hq : ConfigObligations q) (ht : ∀ x, t ≤ q x) {c : Fin N → Perm (Fin t)}
    (hc : c ∈ coderanged N t) : cstar q t c ∈ (configTower q hq).top t := by
  refine (configTop q hq t _).2 fun c' hc' => ?_
  rw [inner_permStateN_cstar ht, ite_eq_right_iff]
  rintro rfl
  exact absurd hc hc'

theorem span_cstar_eq_top (hq : ConfigObligations q) (ht : ∀ x, t ≤ q x) :
    Submodule.span ℂ (cstar q t '' coderanged N t) = (configTower q hq).top t := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact cstar_mem_top hq ht hc
  · rw [eq_sum_inner_smul_cstar ht v]
    refine Submodule.sum_mem _ fun c _ => ?_
    by_cases hc : c ∈ coderanged N t
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
    · rw [(configTop q hq t v).1 hv c hc, zero_smul]
      exact zero_mem _

theorem linearIndependent_cstar (ht : ∀ x, t ≤ q x) :
    LinearIndependent ℂ (fun c : coderanged N t => cstar q t c) := by
  classical
  exact linearIndependent_of_dual _ (fun c => permStateN q t c) fun i j => by
    rw [inner_permStateN_cstar ht]
    exact if_congr Subtype.ext_iff.symm rfl rfl

/-- **Theorem 4.1 (a)** (L239). -/
theorem genericBasisA : GenericBasisA (N := N) := by
  intro q hq t ht
  classical
  have hli := linearIndependent_cstar ht
  have hspan := span_cstar_eq_top hq ht
  refine ⟨hli, hspan, ?_⟩
  have hfr := finrank_span_eq_card hli
  rw [← Set.image_eq_range, hspan] at hfr
  exact hfr.trans Nat.card_eq_fintype_card.symm

/-! ### Theorem 4.1 (b) -/

theorem inner_permStateN_P_cstar (ht : ∀ x, t ≤ q x) {π : Setoid (Fin N)}
    {c' : Fin N → Perm (Fin t)} (hc' : c' ∈ cfgOf t π) (c : Fin N → Perm (Fin t)) :
    inner ℂ (permStateN q t c') (P q t π (cstar q t c : Hilb q t)) = if c' = c then 1 else 0 := by
  have hmem : permStateN q t c' ∈ S q t π := Submodule.subset_span ⟨c', hc', rfl⟩
  rw [P, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 hmem, inner_permStateN_cstar ht]

/-- Uniqueness in (b): a vector of `𝒮_π` dual to `[c]` on `𝒞(π)` is `P_π c*`. -/
theorem eq_P_cstar_of_inner (ht : ∀ x, t ≤ q x) {π : Setoid (Fin N)} {c : Fin N → Perm (Fin t)}
    {w : Hilb q t} (hw : w ∈ S q t π)
    (h : ∀ c' ∈ cfgOf t π, inner ℂ (permStateN q t c') w = if c' = c then 1 else 0) :
    w = P q t π (cstar q t c : Hilb q t) := by
  have hspan : S q t π = Submodule.span ℂ
      (Set.range fun c' : cfgOf t π => permStateN q t c') := by
    rw [S, Set.image_eq_range]
  rw [hspan] at hw
  have hP := P_mem_S (π := π) (cstar q t c : Hilb q t)
  rw [hspan] at hP
  refine Abstract.eq_of_mem_span_of_inner_eq hw hP fun c' => ?_
  rw [h c'.1 c'.2, inner_permStateN_P_cstar ht c'.2]

theorem P_cstar_eq_zero (ht : ∀ x, t ≤ q x) {π : Setoid (Fin N)} {c : Fin N → Perm (Fin t)}
    (hc : c ∉ cfgOf t π) : P q t π (cstar q t c : Hilb q t) = 0 := by
  rw [P, Submodule.starProjection_apply_eq_zero_iff]
  refine (Abstract.mem_orthogonal_span_image_iff _ _).2 fun c' hc' => ?_
  rw [inner_permStateN_cstar ht, ite_eq_right_iff]
  rintro rfl
  exact absurd hc' hc

theorem configP_cstar_eq_zero (ht : ∀ x, t ≤ q x) {π : Setoid (Fin N)} {c : Fin N → Perm (Fin t)}
    (hc : c ∉ cfgOf t π) : configP q t π (cstar q t c) = 0 :=
  Subtype.ext (P_cstar_eq_zero ht hc)

/-- **Theorem 4.1 (b)** (L240). -/
theorem genericProjDual : GenericProjDual (N := N) := by
  intro q t ht π c
  refine ⟨fun hc => ⟨configP_mem_configS π _, fun c' hc' => inner_permStateN_P_cstar ht hc' c,
    fun v hv hv' => Subtype.ext (eq_P_cstar_of_inner ht hv hv')⟩, fun hc => configP_cstar_eq_zero ht hc⟩

end BrauerLevels
