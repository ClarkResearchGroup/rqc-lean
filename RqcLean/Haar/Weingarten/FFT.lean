import RqcLean.Haar.Weingarten.Gram
import RqcLean.Haar.Weingarten.Lie

/-!
# Weingarten calculus: the first fundamental theorem in the stable range

For `k ≤ d` the commutant of `{U^{⊗k} : U ∈ U(d)}` is spanned by the permutation operators
`permOp d π`, `π ∈ S_k` (Schur–Weyl duality, first fundamental theorem of invariant theory for `U(d)`).

Proof (step I).  Put `c π := Z i₀ (i₀ ∘ π)` for the canonical injection `i₀ = canonIdx h`; then
`Y := Z - Σ_π c π • permOp d π` is in the commutant and vanishes on every row `i` that is injective
(steps T and S, multiple transitivity).  By strong induction on the number of repeated values of `i`,
`Y i j = 0` for every row: if a value `a` repeats in `i`, pick `b ∉ range i` (possible since
`#range i < k ≤ d`); the row formula for `lieAct (E_ab) * Y` and the induction hypothesis kill row `i` of
`Y * lieAct (E_ab)` (step L), and the column formula, applied at `l = j[m₀ ↦ b]` for a slot with
`j m₀ = a`, gives `Y i j = 0` (step T forces `j` to have the same counts as `i`).

## Main results

* `inCommutant_apply_eq_zero_of_injective`: the auxiliary vanishing on injective rows;
* `image_update_eq_insert`, `inCommutant_apply_eq_zero_aux`: the range of `i[m ↦ b]` and the induction
  on the number of repeated values (all rows from the injective ones);
* `exists_eq_sum_permOp` (**first fundamental theorem**): for `k ≤ d` and `Z` in the commutant,
  `∃ c, Z = Σ_π c π • permOp d π`;
* `mem_span_permOp`, `inCommutant_iff_mem_span`: the same as membership in
  `Submodule.span ℂ (Set.range (permOp d))`.
-/

open Matrix

noncomputable section

namespace Rqc.Weingarten

variable {d k : ℕ}

/-- **Vanishing on injective rows.**  If `Y` is in the commutant and its canonical row
`Y (canonIdx h) ·` vanishes, then `Y i ·` vanishes for every injective `i` (multiple transitivity, step S). -/
theorem inCommutant_apply_eq_zero_of_injective (h : k ≤ d) {Y : Matrix (Idx d k) (Idx d k) ℂ}
    (hY : InCommutant d k Y) (h0 : ∀ j, Y (canonIdx h) j = 0) {i : Idx d k}
    (hi : Function.Injective i) (j : Idx d k) : Y i j = 0 := by
  obtain ⟨ρ, rfl⟩ := exists_perm_comp_canonIdx h hi
  have hj : j = ⇑ρ ∘ (⇑ρ.symm ∘ j) := by
    funext m
    simp
  rw [hj, inCommutant_apply_perm_comp hY]
  exact h0 _

/-- replacing a repeated value of `i` at slot `m` by a value `b` missing from `i` adds `b` to the
range of `i` -/
theorem image_update_eq_insert {i : Idx d k} {m m' : Fin k} (hmm : m ≠ m') (him : i m = i m')
    {b : Fin d} :
    Finset.univ.image (Function.update i m b) = insert b (Finset.univ.image i) := by
  classical
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨p, rfl⟩
    by_cases hp : p = m
    · subst hp
      left
      simp
    · right
      exact ⟨p, by simp [Function.update_of_ne hp]⟩
  · rintro (rfl | ⟨p, rfl⟩)
    · exact ⟨m, by simp⟩
    · by_cases hp : p = m
      · subst hp
        exact ⟨m', by simp [Function.update_of_ne hmm.symm, him]⟩
      · exact ⟨p, by simp [Function.update_of_ne hp]⟩

/-- if `Y` is in the commutant and vanishes on injective rows, it vanishes on every row: induction on
the number `k - #range i` of values missing from `i`, using step L at a matrix unit `E_ab` with `a`
repeated in `i` and `b` missing from `i`, and step T on the columns -/
theorem inCommutant_apply_eq_zero_aux (h : k ≤ d) {Y : Matrix (Idx d k) (Idx d k) ℂ}
    (hY : InCommutant d k Y) (hinj : ∀ i : Idx d k, Function.Injective i → ∀ j, Y i j = 0) :
    ∀ n : ℕ, ∀ i : Idx d k, k - (Finset.univ.image i).card = n → ∀ j, Y i j = 0 := by
  classical
  have hle : ∀ i : Idx d k, (Finset.univ.image i).card ≤ k := fun i => by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := i)
  intro n
  induction n with
  | zero =>
    intro i hi j
    refine hinj i ?_ j
    have hc : (Finset.univ.image i).card = (Finset.univ : Finset (Fin k)).card := by
      have := hle i
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    have := Finset.card_image_iff.mp hc
    exact fun a b hab => this (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  | succ n ih =>
    intro i hi j
    have hc : (Finset.univ.image i).card < k := by omega
    have hni : ¬ Function.Injective i := fun hinj' => by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin k)) hinj'
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨m₁, m₂, hm12, hne⟩ := Function.not_injective_iff.mp hni
    obtain ⟨b, -, hb⟩ : ∃ b, b ∈ (Finset.univ : Finset (Fin d)) ∧ b ∉ Finset.univ.image i := by
      apply Finset.exists_mem_notMem_of_card_lt_card
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    set a := i m₁ with ha
    -- row `i` of `Y * lieAct (E_ab)` vanishes
    have hrow : ∀ l, (Y * lieAct k (Matrix.single a b (1 : ℂ))) i l = 0 := by
      intro l
      have hL : (lieAct k (Matrix.single a b (1 : ℂ)) * Y) i l = 0 := by
        rw [lieAct_single_mul_apply]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hma : i m = a := (Finset.mem_filter.mp hm).2
        refine ih _ ?_ l
        have himg : Finset.univ.image (Function.update i m b)
            = insert b (Finset.univ.image i) := by
          by_cases hm1 : m = m₁
          · exact image_update_eq_insert (hm1 ▸ hne) (by rw [hm1]; exact hm12)
          · exact image_update_eq_insert hm1 (hma.trans ha)
        rw [himg, Finset.card_insert_of_notMem hb]
        omega
      have := congrFun (congrFun (hY.lieAct_comm (Matrix.single a b (1 : ℂ))) i) l
      rw [← this]
      exact hL
    by_cases hcnt : ∀ c : Fin d,
        (Finset.univ.filter fun m => i m = c).card = (Finset.univ.filter fun m => j m = c).card
    · -- a occurs in `j`, `b` does not
      have hai : 0 < (Finset.univ.filter fun m => i m = a).card :=
        Finset.card_pos.mpr ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      obtain ⟨m₀, hm₀⟩ : ∃ m₀, j m₀ = a := by
        have := hcnt a
        rw [this] at hai
        obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp hai
        exact ⟨m₀, (Finset.mem_filter.mp hm₀).2⟩
      have hbj : ∀ m, j m ≠ b := by
        intro m hm
        have h0 : (Finset.univ.filter fun m => i m = b) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun m _ hmb => hb ?_
          exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hmb⟩
        have h1 := hcnt b
        rw [h0, Finset.card_empty] at h1
        have : m ∈ Finset.univ.filter fun m => j m = b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        have h2 := Finset.card_pos.mpr ⟨m, this⟩
        omega
      have key := hrow (Function.update j m₀ b)
      rw [mul_lieAct_single_apply, Finset.sum_eq_single m₀] at key
      · rw [Function.update_idem] at key
        have hjj : Function.update j m₀ a = j := by
          funext x
          by_cases hx : x = m₀
          · subst hx
            simp [hm₀]
          · simp [Function.update_of_ne hx]
        rwa [hjj] at key
      · intro m hm hmne
        exfalso
        have := (Finset.mem_filter.mp hm).2
        rw [Function.update_of_ne hmne] at this
        exact hbj m this
      · intro hm0
        exfalso
        exact hm0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    · obtain ⟨c, hc'⟩ := not_forall.mp hcnt
      exact inCommutant_apply_eq_zero_of_counts_ne hY hc'

/-- **First fundamental theorem (stable range).**  For `k ≤ d`, every matrix commuting with all
`U^{⊗k}` is a linear combination of the permutation operators. -/
theorem exists_eq_sum_permOp (h : k ≤ d) {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z) :
    ∃ c : Equiv.Perm (Fin k) → ℂ, Z = ∑ π, c π • permOp d π := by
  classical
  have hi₀ := canonIdx_injective h
  refine ⟨fun π => Z (canonIdx h) (canonIdx h ∘ π), ?_⟩
  set Y : Matrix (Idx d k) (Idx d k) ℂ :=
    Z - ∑ π : Equiv.Perm (Fin k), Z (canonIdx h) (canonIdx h ∘ π) • permOp d π with hYdef
  have hY : InCommutant d k Y :=
    hZ.sub (inCommutant_sum _ _ fun π _ => (permOp_inCommutant π).smul _)
  have hrow : ∀ j, Y (canonIdx h) j = 0 := by
    intro j
    by_cases hj : ∃ π₀ : Equiv.Perm (Fin k), j = canonIdx h ∘ π₀
    · obtain ⟨π₀, rfl⟩ := hj
      simp [hYdef, Matrix.sub_apply, Matrix.sum_apply, permOp_apply_comp_of_injective hi₀]
    · have hZ0 : Z (canonIdx h) j = 0 := by
        by_contra hne
        exact hj (exists_perm_of_inCommutant_apply_ne_zero hZ hne)
      have hsum : (∑ π : Equiv.Perm (Fin k), Z (canonIdx h) (canonIdx h ∘ π) • permOp d π) (canonIdx h) j = 0 := by
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun π _ => ?_
        have : j ≠ canonIdx h ∘ π := fun hjπ => hj ⟨π, hjπ⟩
        simp [permOp_apply, this]
      rw [hYdef, Matrix.sub_apply, hsum, hZ0, sub_zero]
  have hY0 : Y = 0 := by
    ext i j
    exact inCommutant_apply_eq_zero_aux h hY
      (fun i hi j => inCommutant_apply_eq_zero_of_injective h hY hrow hi j) _ i rfl j
  exact sub_eq_zero.mp hY0

/-- for `k ≤ d` every matrix in the commutant lies in the span of the permutation operators -/
theorem mem_span_permOp (h : k ≤ d) {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z) :
    Z ∈ Submodule.span ℂ (Set.range (permOp d (k := k))) := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_permOp h hZ
  exact Submodule.sum_mem _ fun π _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨π, rfl⟩)

/-- for `k ≤ d` the commutant of `U^{⊗k}` is exactly the span of the permutation operators -/
theorem inCommutant_iff_mem_span (h : k ≤ d) {Z : Matrix (Idx d k) (Idx d k) ℂ} :
    InCommutant d k Z ↔ Z ∈ Submodule.span ℂ (Set.range (permOp d (k := k))) := by
  refine ⟨mem_span_permOp h, fun hZ => ?_⟩
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    exact permOp_inCommutant π
  | zero => exact fun U => by rw [Matrix.mul_zero, Matrix.zero_mul]
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

end Rqc.Weingarten
