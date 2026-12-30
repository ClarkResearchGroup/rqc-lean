import Misc.Designs.Sharpenings.GridWeakAdditive.HalfPlane

/-!
# The set process on a half line, the two layers across the side

`c` is the factor of a gate, `0 ≤ c ≤ 2/5`. All sets lie in `x ≥ 0`.

* `tot_cut_le`: the total weight of a nonempty set is at most `2 c`.
* `cut_zero_conflict`, `cut_zero_free`: the layer of parity `0` first. If it has a conflict, the total weight is at most
  `c + 2 c²`. If not, the weight of the outcomes inside `{0}` is at most `c`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run cf step_eq step_one mem_cf)
open StrongKDesign (layerStep)

/-! ## One layer and then another -/

private theorem run_two (c : ℝ) (p p' : ℤ → ℤ) (f : Finset ℤ → ℝ) (s : Finset ℤ) :
    run c [p, p'] f s = layerStep c p (layerStep c p' f) s := rfl

/-- A layer without a conflict does nothing. -/
private theorem step_free (c : ℝ) (p : ℤ → ℤ) (f : Finset ℤ → ℝ) {s : Finset ℤ} (h : cf p s = ∅) :
    layerStep c p f s = f s := by
  rw [step_eq, h]
  simp

/-- A set of conflicts costs at most one factor `2 c`. -/
private theorem pow_cf_le {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) {p : ℤ → ℤ} {s : Finset ℤ} (h : (cf p s).Nonempty) :
    (2 * c) ^ (cf p s).card ≤ 2 * c :=
  pow_le_of_le_one (mul_nonneg zero_le_two hc) (by linarith only [h2]) (card_pos.2 h).ne'

/-- One of the two layers pairs `x ≥ 0` with `x + 1`. -/
private theorem halfStep_up (p : Fin 2) {x : ℤ} (hx : 0 ≤ x) : halfStep p x = x + 1 ∨ halfStep (p + 1) x = x + 1 := by
  have h0 : halfStep 0 x = x + 1 ∨ halfStep 1 x = x + 1 := by
    rcases Int.emod_two_eq_zero_or_one x with h | h
    · left
      simp [halfStep, lineStep, h]
    · right
      have h1 : ¬(x = 0 ∨ x = -1) := by omega
      simp [halfStep, lineStep, h, h1]
  fin_cases p
  · exact h0
  · exact h0.symm

private theorem cf_of_max {p : ℤ → ℤ} {s : Finset ℤ} (hs : s.Nonempty) (h : p (s.max' hs) = s.max' hs + 1) :
    (cf p s).Nonempty := by
  refine ⟨s.max' hs, mem_cf.2 ⟨s.max'_mem hs, fun h1 => ?_⟩⟩
  have h2 := s.le_max' _ h1
  omega

/-- A set closed under the layer of parity `0` has a conflict in the layer of parity `1`. -/
private theorem cf_one_of_closed {s : Finset ℤ} (hs : s.Nonempty) (h0 : ∀ x ∈ s, 0 ≤ x)
    (h : ∀ x ∈ s, halfStep 0 x ∈ s) : (cf (halfStep 1) s).Nonempty := by
  have hm := s.max'_mem hs
  have hx := h0 _ hm
  refine cf_of_max hs ?_
  rcases halfStep_up 0 hx with h1 | h1
  · have h2 := s.le_max' _ (h _ hm)
    omega
  · simpa using h1

/-- The set after a layer is closed under it. -/
private theorem upd_closed {p : ℤ → ℤ} (hp : ∀ x, p (p x) = x) {s S : Finset ℤ} :
    ∀ x ∈ (s \ cf p s) ∪ S ∪ S.image p, p x ∈ (s \ cf p s) ∪ S ∪ S.image p := by
  intro x hx
  simp only [mem_union, mem_sdiff, mem_cf, mem_image] at hx ⊢
  rcases hx with (⟨h1, h2⟩ | h1) | ⟨y, hy, rfl⟩
  · have h3 : p x ∈ s := by
      by_contra h
      exact h2 ⟨h1, h⟩
    refine Or.inl (Or.inl ⟨h3, fun h => h.2 ?_⟩)
    rw [hp]
    exact h1
  · exact Or.inr ⟨x, h1, rfl⟩
  · rw [hp]
    exact Or.inl (Or.inr hy)

private theorem upd_nonneg {p : Fin 2} {s S : Finset ℤ} (h0 : ∀ x ∈ s, 0 ≤ x) (hS : S ⊆ cf (halfStep p) s) :
    ∀ x ∈ (s \ cf (halfStep p) s) ∪ S ∪ S.image (halfStep p), 0 ≤ x := by
  intro x hx
  simp only [mem_union, mem_sdiff, mem_image] at hx
  rcases hx with (⟨h1, _⟩ | h1) | ⟨y, hy, rfl⟩
  · exact h0 x h1
  · exact h0 x (mem_cf.1 (hS h1)).1
  · exact halfStep_nonneg p (h0 y (mem_cf.1 (hS hy)).1)

private theorem arith_conflict {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) {j : ℕ} (hj : 1 ≤ j) :
    c ^ j * (1 + (2 ^ j - 1) * (2 * c)) ≤ c + 2 * c ^ 2 := by
  have e : c ^ j * (1 + (2 ^ j - 1) * (2 * c)) = c ^ j * (1 - 2 * c) + (2 * c) ^ j * (2 * c) := by
    rw [mul_pow]
    ring
  rw [e]
  rcases hj.eq_or_lt with rfl | hj
  · exact le_of_eq (by ring)
  have h3 : c ^ j ≤ c ^ 2 := pow_le_pow_of_le_one hc (by linarith only [h2]) hj
  have h4 : (2 * c) ^ j ≤ (2 * c) ^ 2 :=
    pow_le_pow_of_le_one (mul_nonneg zero_le_two hc) (by linarith only [h2]) hj
  have h5 : c ^ j * (1 - 2 * c) ≤ c ^ 2 * (1 - 2 * c) :=
    mul_le_mul_of_nonneg_right h3 (by linarith only [h2])
  have h6 : (2 * c) ^ j * (2 * c) ≤ (2 * c) ^ 2 * (2 * c) :=
    mul_le_mul_of_nonneg_right h4 (mul_nonneg zero_le_two hc)
  have h7 : 0 ≤ c * ((3 * c + 1) * (1 - 2 * c)) :=
    mul_nonneg hc (mul_nonneg (by linarith only [hc]) (by linarith only [h2]))
  nlinarith only [h5, h6, h7]

/-! ## Across the side -/

theorem tot_cut_le {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p : Fin 2) {s : Finset ℤ} (hs : s.Nonempty)
    (h0 : ∀ x ∈ s, 0 ≤ x) : tot c (cutL p) s ≤ 2 * c := by
  have hx := h0 _ (s.max'_mem hs)
  unfold tot cutL
  rw [run_two]
  by_cases hC : cf (halfStep p) s = ∅
  · rw [step_free c _ _ hC, step_one]
    refine pow_cf_le hc h2 (cf_of_max hs ?_)
    refine (halfStep_up p hx).resolve_left fun h1 => ?_
    have h3 : s.max' hs ∉ cf (halfStep p) s := by
      rw [hC]
      exact notMem_empty _
    have h4 : halfStep p (s.max' hs) ∈ s := by
      by_contra h
      exact h3 (mem_cf.2 ⟨s.max'_mem hs, h⟩)
    have h5 := s.le_max' _ h4
    omega
  · have h1 : layerStep c (halfStep p) (layerStep c (halfStep (p + 1)) fun _ => 1) s ≤
        layerStep c (halfStep p) (fun _ => 1) s :=
      TorusWeak.run_mono hc [halfStep p] (g := fun _ => 1)
        (fun B => TorusWeak.run_one_le hc (by linarith only [h2]) [halfStep (p + 1)] B) s
    rw [step_one] at h1
    exact h1.trans (pow_cf_le hc h2 (nonempty_iff_ne_empty.2 hC))


/-- The layer of parity `0` comes first and has a conflict. -/
theorem cut_zero_conflict {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) {s : Finset ℤ} (h0 : ∀ x ∈ s, 0 ≤ x)
    (h : (cf (halfStep 0) s).Nonempty) : tot c (cutL 0) s ≤ c + 2 * c ^ 2 := by
  unfold tot cutL
  rw [run_two, zero_add, step_eq]
  set C := cf (halfStep 0) s with hCdef
  have hj : 1 ≤ C.card := card_pos.2 h
  have hterm : ∀ S ∈ C.powerset,
      layerStep c (halfStep 1) (fun _ => 1) ((s \ C) ∪ S ∪ S.image (halfStep 0)) ≤
        2 * c + if S = ∅ then 1 - 2 * c else 0 := by
    intro S hS
    rw [step_one]
    split_ifs with hS0
    · have h1 : (2 * c) ^ (cf (halfStep 1) ((s \ C) ∪ S ∪ S.image (halfStep 0))).card ≤ 1 :=
        pow_le_one₀ (mul_nonneg zero_le_two hc) (by linarith only [h2])
      linarith only [h1]
    · rw [add_zero]
      have hne : ((s \ C) ∪ S ∪ S.image (halfStep 0)).Nonempty := by
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hS0
        exact ⟨x, mem_union_left _ (mem_union_right _ hx)⟩
      refine pow_cf_le hc h2 (cf_one_of_closed hne ?_ ?_)
      · exact upd_nonneg h0 (mem_powerset.1 hS)
      · exact upd_closed (halfStep_halfStep 0)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (pow_nonneg hc _)).trans ?_
  rw [sum_add_distrib, sum_const, sum_ite_eq' C.powerset ∅, ite_eq_left (empty_mem_powerset C), card_powerset,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine le_of_eq_of_le ?_ (arith_conflict hc h2 hj)
  ring


/-- The layer of parity `0` comes first and has no conflict. -/
theorem cut_zero_free {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) {s : Finset ℤ} (hs : s.Nonempty) (h0 : ∀ x ∈ s, 0 ≤ x)
    (h : cf (halfStep 0) s = ∅) : edg c (cutL 0) s ≤ c := by
  have hcl : ∀ x ∈ s, halfStep 0 x ∈ s := fun x hx => by
    by_contra h1
    have h3 : x ∈ cf (halfStep 0) s := mem_cf.2 ⟨hx, h1⟩
    rw [h] at h3
    exact notMem_empty _ h3
  have hk := cf_one_of_closed hs h0 hcl
  unfold edg cutL
  rw [run_two, zero_add, step_free c _ _ h, step_eq]
  set C := cf (halfStep 1) s with hCdef
  have h00 : (0 : ℤ) ∉ C := fun h1 => by
    obtain ⟨h3, h4⟩ := mem_cf.1 h1
    have e : halfStep 1 0 = 0 := by simp [halfStep]
    rw [e] at h4
    exact h4 h3
  have hsum : ∑ S ∈ C.powerset,
      (if (s \ C) ∪ S ∪ S.image (halfStep 1) ⊆ {0} then (1 : ℝ) else 0) ≤ 1 := by
    refine (sum_le_sum (g := fun S => if S = ∅ then (1 : ℝ) else 0) fun S hS => ?_).trans_eq ?_
    · by_cases hS0 : S = ∅
      · rw [ite_eq_left hS0]
        split_ifs <;> norm_num
      · rw [ite_eq_right hS0, ite_eq_right]
        intro h1
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hS0
        have h3 : x = 0 := mem_singleton.1 (h1 (mem_union_left _ (mem_union_right _ hx)))
        exact h00 (h3 ▸ mem_powerset.1 hS hx)
    · rw [sum_ite_eq' C.powerset ∅, ite_eq_left (empty_mem_powerset C)]
  have h5 : c ^ C.card ≤ c := pow_le_of_le_one hc (by linarith only [h2]) (card_pos.2 hk).ne'
  exact (mul_le_mul_of_nonneg_left hsum (pow_nonneg hc _)).trans (by rw [mul_one]; exact h5)


end StrongDesign.GridAdditive.Side

end
