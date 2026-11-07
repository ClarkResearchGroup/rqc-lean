import Mathlib
import BrauerLevels.Config.Tower

/-!
# Lemma Jcomb: the levels of the configuration tower (note §2, L193–207)

Proofs for `BrauerLevels/Config/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.

Main results:

* `configJcomb : ConfigJcomb` (Lemma Jcomb, L193–201): `J^{(k)}_t = span{|c⟩ : HasMatching c k}`
  inside `Hilb q t`, for every `k`. For `t = s + k` it is `jEqSpan` plus `L_R_iotaPow_permStateN`
  and `hasMatching_iff` (the factor `(∏ₓ √qₓ)^k` is nonzero unless some `qₓ = 0` and `k ≥ 1`, and
  then `Hilb q t = 0`); for `k > t` both sides are `0`.
* `configJOne : ConfigJOne` (L197) and `configTop : ConfigTop` (Remark, first equality, L204).
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ} {q : Fin N → ℕ}

/-- If some `qₓ = 0` and `t ≥ 1`, every vector of `Hilb q t` is `0`. -/
theorem hilb_eq_zero_of_q_eq_zero {t : ℕ} (ht : 0 < t) {x : Fin N} (hx : q x = 0) (v : Hilb q t) :
    v = 0 := by
  ext y
  have := ((y x).1 ⟨0, ht⟩).isLt
  omega

/-- The generators `L g R h ι^{(k)} w` of `jEqSpan`, read in `Hilb`. -/
theorem coe_configTower_gen (hq : ConfigObligations q) (s k : ℕ) (g h : Perm (Fin (s + k)))
    (w : (configTower q hq).H s) :
    (permSpan q (s + k)).subtype ((configTower q hq).L (s + k) g ((configTower q hq).R (s + k) h
      ((configTower q hq).iotaPow s k w))) = L g (R h (iotaPow k ((permSpan q s).subtype w))) :=
  congrArg (fun z => L g (R h z)) (coe_configTower_iotaPow hq s k w)

/-- Lemma Jcomb for `t = s + k`. -/
theorem configJcomb_add (hq : ConfigObligations q) (s k : ℕ) :
    ((configTower q hq).J (s + k) k).map (permSpan q (s + k)).subtype =
      Submodule.span ℂ (permStateN q (s + k) '' {c | HasMatching c k}) := by
  rw [jEqSpan (configTower q hq) s k]
  refine (Submodule.map_span _ _).trans (le_antisymm ?_ ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨g, h, w, rfl⟩, rfl⟩
    rw [coe_configTower_gen hq s k g h w]
    exact mem_span_of_permStateN (L g ∘ₗ R h ∘ₗ iotaPow k) Set.univ {c | HasMatching c k}
      (fun c x => g * inclPow k (c x) * h⁻¹) (fun _ => (∏ s, ((Real.sqrt (q s) : ℝ) : ℂ)) ^ k)
      (fun c => L_R_iotaPow_permStateN g h c) (fun c _ => hasMatching_inclPow g h c)
      (by rw [← permSpan_eq_span_image]; exact (show permSpan q s from w).2)
  · rw [Submodule.span_le]
    rintro _ ⟨c', hc', rfl⟩
    obtain ⟨g, h, c, rfl⟩ := (hasMatching_iff c').1 hc'
    by_cases h0 : (∏ s, ((Real.sqrt (q s) : ℝ) : ℂ)) ^ k = 0
    · have hk : k ≠ 0 := by rintro rfl; simp at h0
      obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 (pow_eq_zero_iff hk |>.1 h0)
      have hqx : q x = 0 := by
        have : Real.sqrt (q x) = 0 := by exact_mod_cast hx
        exact_mod_cast (Real.sqrt_eq_zero (Nat.cast_nonneg _)).1 this
      rw [SetLike.mem_coe, hilb_eq_zero_of_q_eq_zero (by omega) hqx (permStateN q (s + k) _)]
      exact Submodule.zero_mem _
    · let w : permSpan q s := ⟨permStateN q s c, Submodule.subset_span ⟨c, rfl⟩⟩
      have hmem : L g (R h (iotaPow k (permStateN q s c))) ∈ Submodule.span ℂ
          ((permSpan q (s + k)).subtype '' {v | ∃ (g h : Perm (Fin (s + k))) (w : permSpan q s),
            v = (configTower q hq).L (s + k) g ((configTower q hq).R (s + k) h
              ((configTower q hq).iotaPow s k w))}) := by
        exact Submodule.subset_span ⟨_, ⟨g, h, w, rfl⟩, coe_configTower_gen hq s k g h w⟩
      rw [L_R_iotaPow_permStateN] at hmem
      have := Submodule.smul_mem _ ((∏ s, ((Real.sqrt (q s) : ℝ) : ℂ)) ^ k)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this

/-- **Lemma Jcomb** (L193–201). -/
theorem configJcomb : ConfigJcomb (N := N) := by
  intro q hq t k
  by_cases hk : k ≤ t
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact configJcomb_add hq s k
  · have hJ : (configTower q hq).J t k = ⊥ :=
      eq_bot_iff.2 (((configTower q hq).J_antitone' t (by omega : t + 1 ≤ k)).trans
        ((configTower q hq).J_bot t).le)
    have hE : {c : Fin N → Perm (Fin t) | HasMatching c k} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨a, -, -⟩
      have := Fintype.card_le_of_embedding a
      simp at this
      omega
    rw [hE, Set.image_empty, Submodule.span_empty, hJ]
    exact Submodule.map_bot _

/-- **Lemma Jcomb**, `k = 1` (L197): `J^{(1)}_t = span{|c⟩ : c ∉ R_t}`. -/
theorem configJOne : ConfigJOne (N := N) := by
  intro q hq t
  rw [configJcomb q hq t 1]
  congr 2
  ext c
  exact (not_mem_coderanged_iff c).symm

/-- **Remark** after Lemma Jcomb (L204): `T_t = {v : ⟨|c⟩, v⟩ = 0 for all c ∉ R_t}`. -/
theorem configTop : ConfigTop (N := N) := by
  intro q hq t v
  have hJ := configJOne q hq t
  change v ∈ Submodule.orthogonal (𝕜 := ℂ) (E := permSpan q t) ((configTower q hq).J t 1) ↔ _
  constructor
  · intro hv c hc
    have hmem : permStateN q t c ∈ ((configTower q hq).J t 1).map (permSpan q t).subtype := by
      rw [hJ]; exact Submodule.subset_span ⟨c, hc, rfl⟩
    obtain ⟨u, hu, hue⟩ := hmem
    rw [← hue]
    have := (Submodule.mem_orthogonal _ _).1 hv u hu
    rwa [Submodule.coe_inner] at this
  · intro hv
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    rw [Submodule.coe_inner]
    have hmem : (u : Hilb q t) ∈ Submodule.span ℂ (permStateN q t '' (coderanged N t)ᶜ) := by
      rw [← hJ]; exact Submodule.mem_map_of_mem hu
    suffices H : ∀ z ∈ Submodule.span ℂ (permStateN q t '' (coderanged N t)ᶜ),
        inner ℂ z (v : Hilb q t) = 0 from H _ hmem
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨c, hc, rfl⟩ := hz
      exact hv c hc
    | zero => exact inner_zero_left _
    | add z z' _ _ hz hz' => rw [inner_add_left, hz, hz', add_zero]
    | smul a z _ hz => rw [inner_smul_left, hz, mul_zero]

end BrauerLevels
