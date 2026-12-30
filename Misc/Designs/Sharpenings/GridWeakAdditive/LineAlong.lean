import Misc.Designs.Sharpenings.GridWeakAdditive.HalfPlane

/-!
# The set process on a line, the two layers along the side

`c` is the factor of a gate, `0 ≤ c ≤ 2/5`.

* `tot_free_le`: the total weight of a nonempty set is at most `c + 4 c³`.
* `free_single`, `free_double`: the values for one site and for a pair of the second layer.
* `free_two_pairs`: the bounds for a set inside two pairs of the second layer.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run cf)
open StrongKDesign (layerStep)

/-! ## The two layers along the side -/

/-- The neighbours of `x` in the two layers, on both sides of `x`. -/
private theorem step_facts (p : Fin 2) (x : ℤ) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ lineStep p x = x + e ∧
    lineStep (p + 1) x = x - e ∧ lineStep p (x + e) = x ∧ lineStep (p + 1) (x - e) = x ∧
    lineStep (p + 1) (x + e) = x + 2 * e ∧ lineStep p (x - e) = x - 2 * e := by
  have hp := p.2
  have hq : (((p + 1 : Fin 2).1 : ℕ) : ℤ) = 1 - (p.1 : ℤ) := by fin_cases p <;> rfl
  by_cases h : x % 2 = (p.1 : ℤ)
  · refine ⟨1, Or.inl rfl, ?_⟩
    unfold lineStep
    rw [hq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
  · refine ⟨-1, Or.inr rfl, ?_⟩
    unfold lineStep
    rw [hq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- The second layer alone: the total weight. -/
private theorem one_eq (c : ℝ) (p : ℤ → ℤ) (B : Finset ℤ) :
    layerStep c p (fun _ => 1) B = (2 * c) ^ (cf p B).card :=
  TorusWeak.step_one c p B

/-- The second layer alone: the weight of the empty set. -/
private theorem none_eq (c : ℝ) (p : ℤ → ℤ) (B : Finset ℤ) :
    layerStep c p (fun C => if C = ∅ then (1 : ℝ) else 0) B = if cf p B = B then c ^ B.card else 0 := by
  rw [TorusWeak.step_eq]
  by_cases h : cf p B = B
  · rw [ite_eq_left h, h, sdiff_self]
    have e : ∀ S ∈ B.powerset, (if ∅ ∪ S ∪ S.image p = ∅ then (1 : ℝ) else 0) = if S = ∅ then 1 else 0 := by
      intro S _
      refine if_congr ?_ rfl rfl
      simp [union_eq_empty]
    rw [show (⊥ : Finset ℤ) = ∅ from rfl, sum_congr rfl e, sum_ite_eq']
    simp
  · rw [ite_eq_right h]
    have h1 : B \ cf p B ≠ ∅ := fun h' =>
      h (Subset.antisymm (filter_subset _ _) (sdiff_eq_empty_iff_subset.1 h'))
    rw [sum_eq_zero, mul_zero]
    intro S _
    exact ite_eq_right fun h' => h1 (union_eq_empty.1 (union_eq_empty.1 h').1).1

/-- The outcomes of a layer are unions of its gates. -/
private theorem closed_outcome {p : ℤ → ℤ} (hp : ∀ x, p (p x) = x) (A S : Finset ℤ) :
    ∀ x ∈ (A \ cf p A) ∪ S ∪ S.image p, p x ∈ (A \ cf p A) ∪ S ∪ S.image p := by
  intro x hx
  simp only [mem_union, mem_image] at hx ⊢
  rcases hx with (h | h) | ⟨w, hw, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 h
    have h3 : p x ∈ A := by
      by_contra h3
      exact h2 (mem_filter.2 ⟨h1, h3⟩)
    refine Or.inl (Or.inl (mem_sdiff.2 ⟨h3, fun h4 => ?_⟩))
    have h5 := (mem_filter.1 h4).2
    rw [hp] at h5
    exact h5 h1
  · exact Or.inr ⟨x, h, rfl⟩
  · rw [hp]
    exact Or.inl (Or.inr hw)

/-- A nonempty union of gates of the first layer has two conflicts in the second one, at its two ends. -/
private theorem ends (p : Fin 2) {s : Finset ℤ} (hs : s.Nonempty) (h : ∀ x ∈ s, lineStep p x ∈ s) :
    ∃ M ∈ s, ∃ m ∈ s, m < M ∧ lineStep (p + 1) M = M + 1 ∧ lineStep (p + 1) m = m - 1 ∧ M + 1 ∉ s ∧ m - 1 ∉ s := by
  have hM := s.max'_mem hs
  have hm := s.min'_mem hs
  obtain ⟨e, he, h1, h2, -⟩ := step_facts p (s.max' hs)
  obtain ⟨d, hd, k1, k2, -⟩ := step_facts p (s.min' hs)
  have a1 := s.le_max' _ (h _ hM)
  have a2 := s.min'_le _ (h _ hm)
  have a3 := s.min'_le _ (h _ hM)
  refine ⟨_, hM, _, hm, by omega, by omega, by omega, fun h' => ?_, fun h' => ?_⟩
  · have := s.le_max' _ h'
    omega
  · have := s.min'_le _ h'
    omega

private theorem closed_le {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p : Fin 2) {s : Finset ℤ} (hs : s.Nonempty)
    (h : ∀ x ∈ s, lineStep p x ∈ s) : layerStep c (lineStep (p + 1)) (fun _ => 1) s ≤ 4 * c ^ 2 := by
  obtain ⟨M, hM, m, hm, hlt, eM, em, nM, nm⟩ := ends p hs h
  have hsub : {M, m} ⊆ cf (lineStep (p + 1)) s := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨hM, by rw [eM]; exact nM⟩
    · rw [mem_singleton.1 hx]
      exact mem_filter.2 ⟨hm, by rw [em]; exact nm⟩
  have hcard := card_le_card hsub
  rw [card_pair (by omega : M ≠ m)] at hcard
  rw [one_eq]
  refine (pow_le_pow_of_le_one (by linarith only [hc]) (by linarith only [h2]) hcard).trans_eq ?_
  ring

/-- The first layer, expanded. -/
private theorem run_free (c : ℝ) (p : Fin 2) (f : Finset ℤ → ℝ) (s : Finset ℤ) :
    run c (freeL p) f s = c ^ (cf (lineStep p) s).card * ∑ S ∈ (cf (lineStep p) s).powerset,
      layerStep c (lineStep (p + 1)) f ((s \ cf (lineStep p) s) ∪ S ∪ S.image (lineStep p)) := rfl

/-- All outcomes nonempty. -/
private theorem tot_le_nonempty {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p : Fin 2) {s : Finset ℤ}
    (h0 : (s \ cf (lineStep p) s).Nonempty) :
    tot c (freeL p) s ≤ c ^ (cf (lineStep p) s).card * (2 ^ (cf (lineStep p) s).card * (4 * c ^ 2)) := by
  unfold tot
  rw [run_free]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
  refine (sum_le_card_nsmul _ _ (4 * c ^ 2) fun S _ => ?_).trans_eq ?_
  · refine closed_le hc h2 p (h0.mono (subset_union_left.trans subset_union_left)) ?_
    exact closed_outcome (lineStep_lineStep p) _ _
  · rw [card_powerset, nsmul_eq_mul]
    norm_num

/-- The bound with one empty outcome. -/
private theorem tot_le_general {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p : Fin 2) (s : Finset ℤ) :
    tot c (freeL p) s ≤
      c ^ (cf (lineStep p) s).card * (1 + (2 ^ (cf (lineStep p) s).card - 1) * (4 * c ^ 2)) := by
  have h4 : 4 * c ^ 2 ≤ 1 := by nlinarith only [hc, h2]
  by_cases h0 : (s \ cf (lineStep p) s).Nonempty
  · refine (tot_le_nonempty hc h2 p h0).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _))
    linarith only [h4]
  unfold tot
  rw [run_free]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
  have hmem : ∅ ∈ (cf (lineStep p) s).powerset := empty_mem_powerset _
  rw [← add_sum_erase _ _ hmem]
  refine add_le_add ?_ ?_
  · rw [one_eq]
    exact pow_le_one₀ (by linarith only [hc]) (by linarith only [h2])
  · refine (sum_le_card_nsmul _ _ (4 * c ^ 2) fun S hS => ?_).trans_eq ?_
    · obtain ⟨hne, -⟩ := mem_erase.1 hS
      refine closed_le hc h2 p ?_ (closed_outcome (lineStep_lineStep p) _ _)
      exact (nonempty_iff_ne_empty.2 hne).mono (subset_union_right.trans subset_union_left)
    · rw [card_erase_of_mem hmem, card_powerset, nsmul_eq_mul, Nat.cast_sub Nat.one_le_two_pow]
      norm_num

/-- The weight of the empty set is at least the part that comes from removing both ends of every conflict of the first
layer. -/
private theorem le_emp {c : ℝ} (hc : 0 ≤ c) (p : Fin 2) (s : Finset ℤ) :
    c ^ (cf (lineStep p) s).card *
        layerStep c (lineStep (p + 1)) (fun C => if C = ∅ then (1 : ℝ) else 0) (s \ cf (lineStep p) s) ≤
      emp c (freeL p) s := by
  unfold emp
  rw [run_free]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
  refine le_trans (le_of_eq ?_) (single_le_sum (fun S _ => ?_) (empty_mem_powerset _))
  · rw [image_empty, union_empty, union_empty]
  · rw [none_eq]
    split_ifs
    · exact pow_nonneg hc _
    · exact le_rfl

/-- The bound `c^j (1 + (2^j - 1) 4 c²)` is largest at `j = 1`. -/
private theorem g_le {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) :
    ∀ j : ℕ, 1 ≤ j → c ^ j * (1 + (2 ^ j - 1) * (4 * c ^ 2)) ≤ c + 4 * c ^ 3 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_of_eq (by ring)
  | succ j _ ih =>
    refine le_trans ?_ ih
    rw [pow_succ c, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
    have hx : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h4 : 0 ≤ 1 - 4 * c ^ 2 := by nlinarith only [hc, h2]
    have a : 0 ≤ (1 - c) * (1 - 4 * c ^ 2) := mul_nonneg (by linarith only [h2]) h4
    have b : 0 ≤ 4 * c ^ 2 * 2 ^ j * (1 - 2 * c) :=
      mul_nonneg (by positivity) (by linarith only [h2])
    rw [pow_succ (2 : ℝ)]
    nlinarith only [a, b]

/-! ## Along the side -/

/-- **The total weight of a nonempty set on the line is at most `c + 4 c³`.** The first layer has at least one conflict,
or it has none and the second one has at least two. -/
theorem tot_free_le {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p : Fin 2) {s : Finset ℤ} (hs : s.Nonempty) :
    tot c (freeL p) s ≤ c + 4 * c ^ 3 := by
  by_cases hj : (cf (lineStep p) s).Nonempty
  · exact (tot_le_general hc h2 p s).trans (g_le hc h2 _ hj.card_pos)
  have h0 : cf (lineStep p) s = ∅ := not_nonempty_iff_eq_empty.1 hj
  have hcl : ∀ x ∈ s, lineStep p x ∈ s := fun x hx => by
    by_contra h
    exact hj ⟨x, mem_filter.2 ⟨hx, h⟩⟩
  unfold tot
  rw [run_free, h0, card_empty, pow_zero, one_mul, powerset_empty, sum_singleton, sdiff_empty, image_empty, union_empty,
    union_empty]
  refine (closed_le hc h2 p hs hcl).trans ?_
  nlinarith only [mul_nonneg hc (sq_nonneg (1 - 2 * c))]

theorem free_single (c : ℝ) (p : Fin 2) (y : ℤ) :
    tot c (freeL p) {y} = c + 4 * c ^ 3 ∧ emp c (freeL p) {y} = c + c ^ 3 := by
  obtain ⟨e, he, h1, h2, h3, h4, h5, h6⟩ := step_facts p y
  have c1 : cf (lineStep p) {y} = {y} := by
    refine filter_true_of_mem fun x hx => ?_
    rw [mem_singleton.1 hx, mem_singleton]
    exact lineStep_ne p y
  have c2 : cf (lineStep (p + 1)) {y + e, y} = {y + e, y} := by
    refine filter_true_of_mem fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> omega
  have hk : ({y + e, y} : Finset ℤ).card = 2 := card_pair (by omega)
  have o : ({y} : Finset ℤ) ∪ {y + e} = {y + e, y} := by
    rw [union_comm, ← insert_eq]
  have key : ∀ f : Finset ℤ → ℝ, run c (freeL p) f {y} =
      c * (layerStep c (lineStep (p + 1)) f ∅ + layerStep c (lineStep (p + 1)) f {y + e, y}) := by
    intro f
    rw [run_free, c1, card_singleton, pow_one, sdiff_self, show (⊥ : Finset ℤ) = ∅ from rfl]
    rw [show ({y} : Finset ℤ).powerset = {∅, {y}} from rfl, Finset.sum_pair (singleton_ne_empty y).symm]
    simp only [image_empty, union_empty, empty_union, image_singleton, h1, o]
  constructor
  · unfold tot
    rw [key, one_eq, one_eq, c2, hk, show cf (lineStep (p + 1)) ∅ = ∅ from rfl, card_empty]
    ring
  · unfold emp
    rw [key, none_eq, none_eq, c2, ite_eq_left rfl, hk,
      ite_eq_left (show cf (lineStep (p + 1)) ∅ = ∅ from rfl), card_empty]
    ring

theorem free_double (c : ℝ) (p : Fin 2) (y : ℤ) :
    tot c (freeL p) {y, lineStep (p + 1) y} = c ^ 2 + 12 * c ^ 4 ∧
      emp c (freeL p) {y, lineStep (p + 1) y} = c ^ 2 + 2 * c ^ 4 := by
  obtain ⟨e, he, h1, h2, h3, h4, h5, h6⟩ := step_facts p y
  rw [h2]
  have k3 : lineStep p (y + e) = y := h3
  have k4 : lineStep (p + 1) y = y - e := h2
  have c1 : cf (lineStep p) {y, y - e} = {y, y - e} := by
    refine filter_true_of_mem fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> omega
  have hk : ({y, y - e} : Finset ℤ).card = 2 := card_pair (by omega)
  have a2 : cf (lineStep (p + 1)) {y, y + e} = {y, y + e} := by
    refine filter_true_of_mem fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> omega
  have b2 : cf (lineStep (p + 1)) {y - e, y - 2 * e} = {y - e, y - 2 * e} := by
    refine filter_true_of_mem fun x hx => ?_
    have k7 : lineStep (p + 1) (y - 2 * e) ≠ y - e := fun h => by
      have := congrArg (lineStep (p + 1)) h
      rw [lineStep_lineStep, h4] at this
      omega
    have k8 := lineStep_ne (p + 1) (y - 2 * e)
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> omega
  have d2 : cf (lineStep (p + 1)) {y, y + e, y - e, y - 2 * e} = {y + e, y - 2 * e} := by
    have k7 : lineStep (p + 1) (y - 2 * e) ≠ y - e := fun h => by
      have := congrArg (lineStep (p + 1)) h
      rw [lineStep_lineStep, h4] at this
      omega
    have k9 : lineStep (p + 1) (y - 2 * e) ≠ y := fun h => by
      have := congrArg (lineStep (p + 1)) h
      rw [lineStep_lineStep, k4] at this
      omega
    have k10 : lineStep (p + 1) (y - 2 * e) ≠ y + e := fun h => by
      have := congrArg (lineStep (p + 1)) h
      rw [lineStep_lineStep, h5] at this
      omega
    have k8 := lineStep_ne (p + 1) (y - 2 * e)
    unfold cf
    rw [filter_insert, filter_insert, filter_insert, filter_singleton]
    simp only [mem_insert, mem_singleton]
    rw [ite_eq_right, ite_eq_left, ite_eq_right, ite_eq_left]
    · omega
    · omega
    · omega
    · omega
  have ka : ({y, y + e} : Finset ℤ).card = 2 := card_pair (by omega)
  have kb : ({y - e, y - 2 * e} : Finset ℤ).card = 2 := card_pair (by omega)
  have kd : ({y + e, y - 2 * e} : Finset ℤ).card = 2 := card_pair (by omega)
  have kq : ({y, y + e, y - e, y - 2 * e} : Finset ℤ).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] <;>
      (try simp only [mem_insert, mem_singleton]) <;> omega
  have o1 : ({y} : Finset ℤ) ∪ {y + e} = {y, y + e} := (insert_eq _ _).symm
  have o2 : ({y - e} : Finset ℤ) ∪ {y - 2 * e} = {y - e, y - 2 * e} := (insert_eq _ _).symm
  have o3 : ({y, y - e} : Finset ℤ) ∪ {y + e, y - 2 * e} = {y, y + e, y - e, y - 2 * e} := by
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have hpow : ({y, y - e} : Finset ℤ).powerset = {∅, {y}, {y - e}, {y, y - e}} := by
    rw [powerset_insert, show ({y - e} : Finset ℤ).powerset = {∅, {y - e}} from rfl]
    ext S
    simp only [image_insert, image_singleton, mem_union, mem_insert, mem_singleton, insert_empty_eq]
    tauto
  have key : ∀ f : Finset ℤ → ℝ, run c (freeL p) f {y, y - e} =
      c ^ 2 * (layerStep c (lineStep (p + 1)) f ∅ + (layerStep c (lineStep (p + 1)) f {y, y + e} +
        (layerStep c (lineStep (p + 1)) f {y - e, y - 2 * e} +
          layerStep c (lineStep (p + 1)) f {y, y + e, y - e, y - 2 * e}))) := by
    intro f
    rw [run_free, c1, hk, sdiff_self, show (⊥ : Finset ℤ) = ∅ from rfl, hpow]
    rw [sum_insert, sum_insert, Finset.sum_pair]
    · simp only [image_empty, union_empty, empty_union, image_insert, image_singleton, h1, h6, o1, o2, o3]
    · intro h
      have := congrArg card h
      rw [hk, card_singleton] at this
      omega
    · rw [mem_insert, mem_singleton, not_or, singleton_inj]
      refine ⟨by omega, fun h => ?_⟩
      have := congrArg card h
      rw [hk, card_singleton] at this
      omega
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨(singleton_ne_empty _).symm, (singleton_ne_empty _).symm, fun h => ?_⟩
      exact (insert_nonempty _ _).ne_empty h.symm
  have z : cf (lineStep (p + 1)) ∅ = ∅ := rfl
  constructor
  · unfold tot
    rw [key, one_eq, one_eq, one_eq, one_eq, z, a2, b2, d2, card_empty, ka, kb, kd]
    ring
  · unfold emp
    have hne : ({y + e, y - 2 * e} : Finset ℤ) ≠ {y, y + e, y - e, y - 2 * e} := fun h => by
      have := congrArg card h
      rw [kd, kq] at this
      omega
    rw [key, none_eq, none_eq, none_eq, none_eq, z, a2, b2, d2, ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_left rfl, ite_eq_right hne, card_empty, ka, kb]
    ring

/-- Inside two pairs of the second layer, the sites without conflict in the first layer are at most one gate. -/
private theorem rest_pair (p : Fin 2) (y z : ℤ) {s : Finset ℤ}
    (h : s ⊆ {y, lineStep (p + 1) y, z, lineStep (p + 1) z}) (h0 : (s \ cf (lineStep p) s).Nonempty) :
    ∃ a, s \ cf (lineStep p) s = {a, lineStep p a} := by
  set T : Finset ℤ := {y, lineStep (p + 1) y, z, lineStep (p + 1) z} with hT
  set r : Finset ℤ := s \ cf (lineStep p) s with hr
  have hrs : r ⊆ s := sdiff_subset
  have hcl : ∀ x ∈ r, lineStep p x ∈ r := by
    have := closed_outcome (lineStep_lineStep p) s ∅
    simpa only [image_empty, union_empty, ← hr] using this
  have hTcl : ∀ x ∈ T, lineStep (p + 1) x ∈ T := by
    intro x hx
    simp only [hT, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [lineStep_lineStep]
  have hTc : T.card ≤ 4 := card_le_four
  obtain ⟨M, hM, m, hm, hlt, eM, em, nM, nm⟩ := ends p h0 hcl
  have hsub : insert (M + 1) (insert (m - 1) r) ⊆ T := by
    refine insert_subset ?_ (insert_subset ?_ (hrs.trans h))
    · rw [← eM]
      exact hTcl M (h (hrs hM))
    · rw [← em]
      exact hTcl m (h (hrs hm))
  have hc := card_le_card hsub
  rw [card_insert_of_notMem, card_insert_of_notMem nm] at hc
  swap
  · rw [mem_insert, not_or]
    exact ⟨by omega, nM⟩
  refine ⟨M, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact insert_subset hM (singleton_subset_iff.2 (hcl M hM))
  · rw [card_pair (lineStep_ne p M).symm]
    omega

/-- The two bounds when no gate of the first layer stays. -/
private theorem pairs_empty {c t z : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) {j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (ht : t ≤ c ^ j * (1 + (2 ^ j - 1) * (4 * c ^ 2))) (hz : c ^ j ≤ z) (hzt : z ≤ t) :
    t - z ≤ 3 * c ^ 2 ∧ t ^ 2 - z ^ 2 ≤ 15 * c ^ 4 := by
  have hz0 : 0 ≤ z := (pow_nonneg hc j).trans hz
  have hd : t - z ≤ c ^ j * ((2 ^ j - 1) * (4 * c ^ 2)) := by linarith only [ht, hz]
  have hs : t + z ≤ 2 * (c ^ j * (1 + (2 ^ j - 1) * (4 * c ^ 2))) := by linarith only [ht, hzt]
  have key : c ^ j * ((2 ^ j - 1) * (4 * c ^ 2)) ≤ 3 * c ^ 2 ∧
      (c ^ j * ((2 ^ j - 1) * (4 * c ^ 2))) * (2 * (c ^ j * (1 + (2 ^ j - 1) * (4 * c ^ 2)))) ≤ 15 * c ^ 4 := by
    have a2 : c ^ 2 ≤ 4 / 25 := by nlinarith only [hc, h2]
    have p2 : 0 ≤ c ^ 2 := sq_nonneg c
    have p4 : 0 ≤ c ^ 4 := by positivity
    interval_cases j
    · have e : c ^ 1 * ((2 ^ 1 - 1) * (4 * c ^ 2)) = 4 * c ^ 3 := by ring
      have e' : 2 * (c ^ 1 * (1 + (2 ^ 1 - 1) * (4 * c ^ 2))) = 2 * c * (1 + 4 * c ^ 2) := by ring
      rw [e, e']
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left h2 p2, p2]
      · have : 8 * (1 + 4 * c ^ 2) ≤ 15 := by linarith only [a2]
        nlinarith only [mul_le_mul_of_nonneg_left this p4]
    · have e : c ^ 2 * ((2 ^ 2 - 1) * (4 * c ^ 2)) = 12 * c ^ 4 := by ring
      have e' : 2 * (c ^ 2 * (1 + (2 ^ 2 - 1) * (4 * c ^ 2))) = 2 * c ^ 2 * (1 + 12 * c ^ 2) := by ring
      rw [e, e']
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left a2 p2, p2]
      · have : c ^ 2 * (24 * (1 + 12 * c ^ 2)) ≤ 15 := by
          have : 24 * (1 + 12 * c ^ 2) ≤ 71 := by linarith only [a2]
          nlinarith only [mul_le_mul a2 this (by linarith only [p2]) (by norm_num : (0 : ℝ) ≤ 4 / 25)]
        nlinarith only [mul_le_mul_of_nonneg_left this p4]
    · have e : c ^ 3 * ((2 ^ 3 - 1) * (4 * c ^ 2)) = c ^ 2 * (28 * c ^ 3) := by ring
      have e' : c ^ 2 * (28 * c ^ 3) * (2 * (c ^ 3 * (1 + (2 ^ 3 - 1) * (4 * c ^ 2)))) =
          c ^ 4 * (c ^ 4 * (56 * (1 + 28 * c ^ 2))) := by ring
      rw [e, e']
      have a3 : c ^ 3 ≤ 8 / 125 := (pow_le_pow_left₀ hc h2 3).trans_eq (by norm_num)
      have a4 : c ^ 4 ≤ 16 / 625 := (pow_le_pow_left₀ hc h2 4).trans_eq (by norm_num)
      constructor
      · have : 28 * c ^ 3 ≤ 3 := by linarith only [a3]
        nlinarith only [mul_le_mul_of_nonneg_left this p2]
      · have : c ^ 4 * (56 * (1 + 28 * c ^ 2)) ≤ 15 := by
          have : 56 * (1 + 28 * c ^ 2) ≤ 310 := by linarith only [a2]
          nlinarith only [mul_le_mul a4 this (by linarith only [p2]) (by norm_num : (0 : ℝ) ≤ 16 / 625)]
        nlinarith only [mul_le_mul_of_nonneg_left this p4]
    · have e : c ^ 4 * ((2 ^ 4 - 1) * (4 * c ^ 2)) = c ^ 2 * (60 * c ^ 4) := by ring
      have e' : c ^ 2 * (60 * c ^ 4) * (2 * (c ^ 4 * (1 + (2 ^ 4 - 1) * (4 * c ^ 2)))) =
          c ^ 4 * (c ^ 6 * (120 * (1 + 60 * c ^ 2))) := by ring
      rw [e, e']
      have a4 : c ^ 4 ≤ 16 / 625 := (pow_le_pow_left₀ hc h2 4).trans_eq (by norm_num)
      have a6 : c ^ 6 ≤ 64 / 15625 := (pow_le_pow_left₀ hc h2 6).trans_eq (by norm_num)
      constructor
      · have : 60 * c ^ 4 ≤ 3 := by linarith only [a4]
        nlinarith only [mul_le_mul_of_nonneg_left this p2]
      · have : c ^ 6 * (120 * (1 + 60 * c ^ 2)) ≤ 15 := by
          have : 120 * (1 + 60 * c ^ 2) ≤ 1272 := by linarith only [a2]
          nlinarith only [mul_le_mul a6 this (by linarith only [p2]) (by norm_num : (0 : ℝ) ≤ 64 / 15625)]
        nlinarith only [mul_le_mul_of_nonneg_left this p4]
  refine ⟨hd.trans key.1, ?_⟩
  have e : t ^ 2 - z ^ 2 = (t - z) * (t + z) := by ring
  rw [e]
  refine le_trans (mul_le_mul hd hs (by linarith only [hz0, hzt]) ?_) key.2
  exact le_trans (by linarith only [hzt]) hd

/-- A set inside the two pairs `{y, y'}`, `{z, z'}` of the second layer. -/
theorem free_two_pairs {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p : Fin 2) (y z : ℤ) {s : Finset ℤ} (hs : s.Nonempty)
    (h : s ⊆ {y, lineStep (p + 1) y, z, lineStep (p + 1) z}) :
    tot c (freeL p) s - emp c (freeL p) s ≤ 3 * c ^ 2 ∧
      tot c (freeL p) s ^ 2 - emp c (freeL p) s ^ 2 ≤ 15 * c ^ 4 := by
  set j := (cf (lineStep p) s).card with hj
  set r := s \ cf (lineStep p) s with hr
  have hsum : r.card + j = s.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hs4 : s.card ≤ 4 := (card_le_card h).trans card_le_four
  have hzt : emp c (freeL p) s ≤ tot c (freeL p) s := emp_le_tot hc _ _
  have hz0 : 0 ≤ emp c (freeL p) s := emp_nonneg hc _ _
  have hle := le_emp hc p s
  rw [← hj, ← hr] at hle
  have p2 : 0 ≤ c ^ 2 := sq_nonneg c
  have p4 : 0 ≤ c ^ 4 := by positivity
  have a2 : c ^ 2 ≤ 4 / 25 := by nlinarith only [hc, h2]
  rcases r.eq_empty_or_nonempty with h0 | h0
  · rw [h0, none_eq, ite_eq_left (show cf (lineStep (p + 1)) ∅ = ∅ from rfl), card_empty, pow_zero,
      mul_one] at hle
    rw [h0, card_empty, zero_add] at hsum
    have hj1 : 1 ≤ j := hsum ▸ hs.card_pos
    have ht := tot_le_general hc h2 p s
    rw [← hj] at ht
    exact pairs_empty hc h2 hj1 (hsum ▸ hs4) ht hle hzt
  obtain ⟨a, ha⟩ := rest_pair p y z h h0
  rw [← hr] at ha
  have hr2 : r.card = 2 := by rw [ha, card_pair (lineStep_ne p a).symm]
  have cfr : cf (lineStep (p + 1)) r = r := by
    obtain ⟨e, he, h1, k2, h3, k4, h5, h6⟩ := step_facts p a
    refine filter_true_of_mem fun x hx => ?_
    rw [ha, h1] at hx ⊢
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> omega
  rw [none_eq, ite_eq_left cfr, hr2] at hle
  have hj2 : j ≤ 2 := by omega
  have ht := tot_le_nonempty hc h2 p (s := s) (hr ▸ h0)
  rw [← hj] at ht
  have ht0 : 0 ≤ tot c (freeL p) s := hz0.trans hzt
  interval_cases hcase : j
  · have hrs : r = s := eq_of_subset_of_card_le sdiff_subset (by omega)
    have hcf : cf (lineStep p) s = ∅ := card_eq_zero.1 hj.symm
    have e : ∀ f : Finset ℤ → ℝ, run c (freeL p) f s = layerStep c (lineStep (p + 1)) f r := fun f => by
      rw [run_free, hcf, card_empty, pow_zero, one_mul, powerset_empty, sum_singleton, sdiff_empty, image_empty,
        union_empty, union_empty, hrs]
    have et : tot c (freeL p) s = 4 * c ^ 2 := by
      unfold tot
      rw [e, one_eq, cfr, hr2]
      ring
    have ez : emp c (freeL p) s = c ^ 2 := by
      unfold emp
      rw [e, none_eq, ite_eq_left cfr, hr2]
    rw [et, ez]
    exact ⟨le_of_eq (by ring), le_of_eq (by ring)⟩
  · have ht' : tot c (freeL p) s ≤ 8 * c ^ 3 := ht.trans_eq (by ring)
    have hz' : c ^ 3 ≤ emp c (freeL p) s := le_trans (le_of_eq (by ring)) hle
    constructor
    · nlinarith only [ht', hz', mul_le_mul_of_nonneg_left h2 p2, p2]
    · have h3 : tot c (freeL p) s ^ 2 ≤ (8 * c ^ 3) ^ 2 := pow_le_pow_left₀ ht0 ht' 2
      have h4 : 64 * c ^ 2 ≤ 15 := by linarith only [a2]
      have e : (8 * c ^ 3) ^ 2 = c ^ 4 * (64 * c ^ 2) := by ring
      nlinarith only [h3, e, mul_le_mul_of_nonneg_left h4 p4, sq_nonneg (emp c (freeL p) s)]
  · have ht' : tot c (freeL p) s ≤ 16 * c ^ 4 := ht.trans_eq (by ring)
    constructor
    · have h4 : 16 * c ^ 2 ≤ 3 := by linarith only [a2]
      nlinarith only [ht', hz0, mul_le_mul_of_nonneg_left h4 p2]
    · have h3 : tot c (freeL p) s ^ 2 ≤ (16 * c ^ 4) ^ 2 := pow_le_pow_left₀ ht0 ht' 2
      have a4 : c ^ 4 ≤ 16 / 625 := (pow_le_pow_left₀ hc h2 4).trans_eq (by norm_num)
      have h4 : 256 * c ^ 4 ≤ 15 := by linarith only [a4]
      have e : (16 * c ^ 4) ^ 2 = c ^ 4 * (256 * c ^ 4) := by ring
      nlinarith only [h3, e, mul_le_mul_of_nonneg_left h4 p4, sq_nonneg (emp c (freeL p) s)]

end StrongDesign.GridAdditive.Side

end
