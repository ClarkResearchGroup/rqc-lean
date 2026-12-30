import Designs.Weak.Relative.HigherMoments.EveryCircuit.ReadingForms
import Designs.Weak.Relative.HigherMoments.Merging.Potential

/-!
# The steps of a reading

Each instruction of a reading (`Instructions.lean`) changes the bound for the mean values `form P l v` in a controlled
way. The bound has the form `exp (u + potPhi P)` for all partitions `P` that fit to the factors `l`.

## Main definitions and results

* `Holds w u m f l`: the bound `form P l w ≤ exp (u + potPhi P)` for every partition `P` that fits to the factors `l`
  and the moving site `m`, and has the two sites of the last gate `f` in one block.
* **`Holds.pass`**: a gate that touches no site at rest costs nothing.
* `Holds.slide`, `Holds.mono`: the moving site moves along the last gate, and the exponents may be increased, for free.
* **`Holds.rest`**, **`Holds.meet_last`**, **`Holds.meet`**, **`Holds.turn`**: the events. Each of them costs at most
  `1 + log L + log C`.

**Proof of `Holds.pass`.** A gate that joins two blocks of `P` gives a sum over two partitions, with weights `p + δ`
and `1 - p + δ`, `p = mergeP`. Without `δ` the average of `exp (potPhi)` decreases by the factor `1 - 1 / 29`
(`exp_potPhi_merge_le_add`), and this pays for `δ ≤ 1 / 5000`.
-/

open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (shiftRpow)

variable {n : ℕ}

/-! ## The potential -/

theorem log_potZ_le_one (m : ℕ) : Real.log (potZ m) ≤ 1 := by
  have h := Real.log_le_log (potZ_pos m) ((potZ_le m).trans (by linarith only [Real.exp_one_gt_d9] : _ ≤ Real.exp 1))
  rwa [Real.log_exp] at h

theorem log_potZ_nonneg (m : ℕ) : 0 ≤ Real.log (potZ m) := Real.log_nonneg (one_le_potZ m)

theorem log_potZ_one_le : Real.log (potZ 1) ≤ 1 / 2 := by
  have h := Real.log_le_sub_one_of_pos (potZ_pos 1)
  have h1 : potZ 1 = 133 / 100 := rfl
  rw [h1] at h ⊢
  linarith only [h]

theorem potZ_le_succ (m : ℕ) : potZ m ≤ potZ (m + 1) := by
  rcases Nat.lt_or_ge m 5 with h | h
  · interval_cases m <;> norm_num [potZ]
  · rw [potZ_eq h, potZ_eq (by omega)]

theorem log_potZ_erase_le {A : Finset (Fin n)} {x : Fin n} (hx : x ∈ A) :
    Real.log (potZ (A.erase x).card) ≤ Real.log (potZ A.card) := by
  have h := Finset.card_erase_add_one hx
  exact Real.log_le_log (potZ_pos _) (h ▸ potZ_le_succ _)

/-- A site that is split off costs at most `1/2`. -/
theorem potPhi_erase_le {A : Finset (Fin n)} {x : Fin n} (hx : x ∈ A) (R : List (Finset (Fin n))) :
    potPhi (A.erase x :: {x} :: R) ≤ potPhi (A :: R) + 1 / 2 := by
  rw [potPhi_cons, potPhi_cons, potPhi_cons, Finset.card_singleton]
  linarith only [log_potZ_erase_le hx, log_potZ_one_le]

/-- The cost of one event. -/
theorem mul_exp_le {L C k u φ φ' : ℝ} (hL : 1 ≤ L) (hC : 1 ≤ C) (hk : k ≤ L * C) (hφ : φ' ≤ φ + 1) :
    k * Real.exp (u + φ') ≤ Real.exp (u + φ + (1 + Real.log L + Real.log C)) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hC0 : 0 < C := one_pos.trans_le hC
  have h1 : L * C * Real.exp (u + (φ + 1)) = Real.exp (u + φ + (1 + Real.log L + Real.log C)) := by
    have e : u + φ + (1 + Real.log L + Real.log C) = Real.log L + Real.log C + (u + (φ + 1)) := by ring
    rw [e, Real.exp_add (Real.log L + Real.log C), Real.exp_add (Real.log L), Real.exp_log hL0, Real.exp_log hC0]
  rw [← h1]
  exact mul_le_mul hk (Real.exp_le_exp.2 (add_le_add le_rfl hφ)) (Real.exp_pos _).le (mul_pos hL0 hC0).le

/-! ## The bound -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {av V : Finset (Fin n) → H →L[ℂ] H} {L C c b s₀ : ℝ}

variable (av V L) in
/-- The mean value in the state `w` is at most `exp (u + potPhi P)` for all partitions `P` that fit to the factors `l`
and the moving site `m`, and have the sites of the last gate `f` in one block. -/
def Holds (w : H) (u : ℝ) (m : Option (Fin n)) (f : Option (Edge n)) (l : List (Factor n)) : Prop :=
  ∀ P, Fits P m l → (∀ e, f = some e → SameBlock P e.1.1 e.1.2) → form av V L P l w ≤ Real.exp (u + potPhi P)

/-! ## A gate that touches no site at rest -/

section Pass

variable {x y : Fin n} {M D : Finset (Fin n)} {R₀ : List (Finset (Fin n))} {m : Option (Fin n)}
  {l : List (Factor n)} {δ u : ℝ}

/-- The partition after a merge fits. -/
theorem Fits.merge_fits (h : Fits (M :: D :: R₀) m l) (hM : ∀ z ∈ factorSites l, z ∈ M → m = some z)
    (hD : ∀ z ∈ factorSites l, z ∈ D → m = some z) : Fits ((M ∪ D) :: R₀) m l := by
  refine ⟨h.valid.merge, h.nodup, fun z hz hm => ?_⟩
  have h1 := h.rest z hz hm
  simp only [List.mem_cons] at h1 ⊢
  rcases h1 with h1 | h1 | h1
  · exact (hm (hM z hz (h1 ▸ Finset.mem_singleton_self z))).elim
  · exact (hm (hD z hz (h1 ▸ Finset.mem_singleton_self z))).elim
  · exact Or.inr h1

/-- The partition after a gate that did not merge the blocks fits. -/
theorem Fits.keep_fits (h : Fits (M :: D :: R₀) m l) (hxy : x ≠ y) (hx : x ∈ M) (hy : y ∈ D)
    (hM : ∀ z ∈ factorSites l, z ∈ M → m = some z) (hD : ∀ z ∈ factorSites l, z ∈ D → m = some z) :
    Fits (M.erase x :: {x, y} :: D.erase y :: R₀) m l := by
  refine ⟨ValidP.keepGate (e := ⟨(x, y), hxy⟩) h.valid hx hy, h.nodup, fun z hz hm => ?_⟩
  have h1 := h.rest z hz hm
  simp only [List.mem_cons] at h1 ⊢
  rcases h1 with h1 | h1 | h1
  · exact (hm (hM z hz (h1 ▸ Finset.mem_singleton_self z))).elim
  · exact (hm (hD z hz (h1 ▸ Finset.mem_singleton_self z))).elim
  · exact Or.inr (Or.inr (Or.inr h1))

variable (hO : ReadBounds av V L C c b s₀)
include hO

theorem pow_exp_zero (S : Finset (Fin n)) : shiftRpow L (V S) 0 = 1 := Rqc.shiftRpow_zero (hO.sys.nonneg S)

/-- **A gate that joins two blocks**, none of which contains a site of the factors. -/
theorem form_gate_free_le (h : Fits (M :: D :: R₀) m l) (hxy : x ≠ y) (hx : x ∈ M) (hy : y ∈ D)
    (hM : ∀ z ∈ factorSites l, z ∉ M) (hD : ∀ z ∈ factorSites l, z ∉ D) (w : H) :
    form av V L (M :: D :: R₀) l (av {x, y} w) ≤ mergeP M.card D.card * form av V L ((M ∪ D) :: R₀) l w +
      (1 - mergeP M.card D.card) * form av V L (M.erase x :: {x, y} :: D.erase y :: R₀) l w := by
  have hM' : ∀ z ∈ factorSites l, z ∈ M → m = some z := fun z hz h' => (hM z hz h').elim
  have hD' : ∀ z ∈ factorSites l, z ∈ D → m = some z := fun z hz h' => (hD z hz h').elim
  have hMD : Disjoint M D := (List.pairwise_cons.1 h.valid.1).1 D (by simp)
  have hgate : ({x, y} : Finset (Fin n)) ⊆ M ∪ D := Finset.insert_subset (Finset.mem_union_left _ hx)
    (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hy))
  have h1 := hO.transport hMD (Finset.disjoint_empty_right M) (Finset.disjoint_empty_right D) hx hy (Or.inr rfl) 0
    (by rw [abs_zero]; exact hO.s₀_pos.le)
  simp only [pow_exp_zero hO, hO.av_empty, abs_zero, mul_zero, add_zero, mul_one, one_mul] at h1
  refine form_step_le (P₀ := [M, D]) (P₁ := [M ∪ D]) (P₂ := [M.erase x, {x, y}, D.erase y]) (l₀ := []) (l₁ := [])
    (l₂ := []) (R₀ := R₀) (R := l) (S := M ∪ D) hO h (h.merge_fits hM' hD') (h.keep_fits hxy hx hy hM' hD') ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ (hO.sys.proj _).isSelfAdjoint (ActsOn.of_av hO hgate) ?_ w
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact Finset.Subset.refl _
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(Finset.erase_subset _ _).trans Finset.subset_union_left, hgate,
      (Finset.erase_subset _ _).trans Finset.subset_union_right⟩
  · intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    exacts [⟨M, by simp, hz⟩, ⟨D, by simp, hz⟩]
  · exact fun z hz => absurd hz List.not_mem_nil
  · exact fun z hz => absurd hz List.not_mem_nil
  · exact fun z hz => absurd hz List.not_mem_nil
  · exact fun z hz h' => (Finset.mem_union.1 h').elim (hM z hz) (hD z hz)
  · simp only [factorsOp_nil, avgs_cons, avgs_nil, mul_one, one_mul]
    simpa only [mul_assoc] using h1

variable [FiniteDimensional ℂ H]

/-- **A gate at the block of the moving site.** -/
theorem form_gate_moving_le (h : Fits (M :: D :: R₀) m l) (hxy : x ≠ y) (hx : x ∈ M) (hy : y ∈ D)
    (hM : ∀ z ∈ factorSites l, z ∈ M → m = some z) (hD : ∀ z ∈ factorSites l, z ∉ D)
    (hs : ∀ f ∈ l, |f.2.2| ≤ s₀ ∧ C * |f.2.2| ≤ δ) {z : Fin n} (hz : z ∈ factorSites l) (hzM : z ∈ M) (w : H) :
    form av V L (M :: D :: R₀) l (av {x, y} w) ≤ (mergeP M.card D.card + δ) * form av V L ((M ∪ D) :: R₀) l w +
      (1 - mergeP M.card D.card + δ) * form av V L (M.erase x :: {x, y} :: D.erase y :: R₀) l w := by
  have hD' : ∀ z ∈ factorSites l, z ∈ D → m = some z := fun z hz h' => (hD z hz h').elim
  have hmz : m = some z := hM z hz hzM
  have hF1 := h.merge_fits hM hD'
  have hF2 := h.keep_fits hxy hx hy hM hD'
  obtain ⟨r, s, R, hl, hl', f, hf, rfl⟩ := exists_factor_front hz
  obtain ⟨hs1, hs2⟩ := hs f hf
  generalize f.2.2 = s at hl hl' hs1 hs2
  have hF := h.of_le hl
  have hnd := hF.nodup
  simp only [factorSites_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hzr, hzR⟩, hrR, -⟩ := hnd
  have hr : r ∈ factorSites l := hl.sites_perm.mem_iff.2 (by simp [factorSites_cons])
  have hrm : m ≠ some r := fun h' => hzr (Option.some.inj (hmz.symm.trans h'))
  have hrM : r ∉ M := fun h' => hrm (hM r hr h')
  have hrR₀ : {r} ∈ R₀ := by
    have h1 := h.rest r hr hrm
    simp only [List.mem_cons] at h1
    rcases h1 with h1 | h1 | h1
    · exact (hrM (h1 ▸ Finset.mem_singleton_self r)).elim
    · exact (hD r hr (h1 ▸ Finset.mem_singleton_self r)).elim
    · exact h1
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₀.Perm ({r} :: R₁) := ⟨_, List.perm_cons_erase hrR₀⟩
  have hMD : Disjoint M D := (List.pairwise_cons.1 h.valid.1).1 D (by simp)
  have hMr : Disjoint M {r} := Finset.disjoint_singleton_right.2 hrM
  have hDr : Disjoint D {r} := Finset.disjoint_singleton_right.2 (hD r hr)
  have hgate : ({x, y} : Finset (Fin n)) ⊆ M ∪ D := Finset.insert_subset (Finset.mem_union_left _ hx)
    (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hy))
  -- the partitions with the block of `r` in front
  have p0 : (M :: D :: R₀).Perm ([M, D, {r}] ++ R₁) := (hR₁.cons _).cons _
  have p1 : ((M ∪ D) :: R₀).Perm ([M ∪ D, {r}] ++ R₁) := hR₁.cons _
  have p2 : (M.erase x :: {x, y} :: D.erase y :: R₀).Perm ([M.erase x, {x, y}, D.erase y, {r}] ++ R₁) :=
    ((hR₁.cons _).cons _).cons _
  have F0 : Fits ([M, D, {r}] ++ R₁) m ([(z, r, s)] ++ R) := hF.perm p0
  have F1 : Fits ([M ∪ D, {r}] ++ R₁) m ([(z, r, s)] ++ R) := (hF1.of_le hl).perm p1
  have F2 : Fits ([M.erase x, {x, y}, D.erase y, {r}] ++ R₁) m ([(z, r, s)] ++ R) := (hF2.of_le hl).perm p2
  -- the part of the two blocks that stays in the pair
  obtain ⟨T, hT, hzT, hTm⟩ : ∃ T : Finset (Fin n), (T = M.erase x ∧ T.Nonempty ∨ T = {x, y}) ∧ z ∈ T ∧
      T ∈ [M.erase x, {x, y}, D.erase y, {r}] ++ R₁ := by
    by_cases hzx : z = x
    · exact ⟨{x, y}, Or.inr rfl, by simp [hzx], by simp⟩
    · have h1 := Finset.mem_erase.2 ⟨hzx, hzM⟩
      exact ⟨M.erase x, Or.inl ⟨rfl, ⟨z, h1⟩⟩, h1, by simp⟩
  have b0 : pairSet ([M, D, {r}] ++ R₁) (z, r, s) = M ∪ {r} := by
    rw [pairSet, blockAt_eq F0.valid (A := M) (by simp) hzM, blockAt_eq F0.valid (A := {r}) (by simp) (by simp)]
  have b1 : pairSet ([M ∪ D, {r}] ++ R₁) (z, r, s) = M ∪ D ∪ {r} := by
    rw [pairSet, blockAt_eq F1.valid (A := M ∪ D) (by simp) (Finset.mem_union_left _ hzM),
      blockAt_eq F1.valid (A := {r}) (by simp) (by simp)]
  have b2 : pairSet ([M.erase x, {x, y}, D.erase y, {r}] ++ R₁) (z, r, s) = T ∪ {r} := by
    rw [pairSet, blockAt_eq F2.valid hTm hzT, blockAt_eq F2.valid (A := {r}) (by simp) (by simp)]
  have h1 := hO.transport hMD hMr hDr hx hy hT s hs1
  have c1 : Commute (av M * av D * av {r}) (shiftRpow L (V (M ∪ {r})) s) :=
    (((hO.comm_pow_av (Or.inl Finset.subset_union_left) s).mul_right
      (hO.comm_pow_av (Or.inr (Finset.disjoint_union_right.2 ⟨hMD.symm, hDr⟩)) s)).mul_right
      (hO.comm_pow_av (Or.inl Finset.subset_union_right) s)).symm
  rw [c1.eq] at h1
  have key := form_step_le (S := M ∪ D ∪ {r}) (G := av {x, y}) hO F0 F1 F2 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨Finset.subset_union_left.trans Finset.subset_union_left,
        Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right⟩) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨((Finset.erase_subset _ _).trans Finset.subset_union_left).trans Finset.subset_union_left,
        hgate.trans Finset.subset_union_left,
        ((Finset.erase_subset _ _).trans Finset.subset_union_right).trans Finset.subset_union_left,
        Finset.subset_union_right⟩) (fun t ht => by
      simp only [Finset.mem_union, Finset.mem_singleton] at ht
      rcases ht with (ht | ht) | ht
      exacts [⟨M, by simp, ht⟩, ⟨D, by simp, ht⟩, ⟨{r}, by simp, by simp [ht]⟩]) (fun t ht => by
      simp only [factorSites_cons, List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · simp [hzM]
      · simp
      · exact absurd ht List.not_mem_nil) (fun t ht => by
      simp only [factorSites_cons, List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · simp [hzM]
      · simp
      · exact absurd ht List.not_mem_nil) (fun t ht => by
      simp only [factorSites_cons, List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · simp [hzM]
      · simp
      · exact absurd ht List.not_mem_nil) (fun t ht h' => by
      have ht' : t ∈ factorSites l := hl.sites_perm.mem_iff.2 (by simp [factorSites_cons, ht])
      simp only [Finset.mem_union, Finset.mem_singleton] at h'
      rcases h' with (h' | h') | h'
      · exact hzR (Option.some.inj (hmz.symm.trans (hM t ht' h')) ▸ ht)
      · exact hD t ht' h'
      · exact hrR (h' ▸ ht)) (hO.sys.proj _).isSelfAdjoint
      (ActsOn.of_av hO (hgate.trans Finset.subset_union_left)) (by
      simp only [factorsOp_cons, factorsOp_nil, avgs_cons, avgs_nil, mul_one, factorOp, b0, b1, b2]
      simpa only [mul_assoc] using h1) w
  -- back to the original order
  have e0 := (hO.form_le_of_factorsLe h hl (av {x, y} w)).trans_eq (hO.form_perm hF p0 _)
  have e1 := (hO.form_perm (hF1.of_le hl) p1 w).symm.le.trans (hO.form_le_of_factorsLe (hF1.of_le hl) hl' w)
  have e2 := (hO.form_perm (hF2.of_le hl) p2 w).symm.le.trans (hO.form_le_of_factorsLe (hF2.of_le hl) hl' w)
  have n1 := hO.form_nonneg hF1 w
  have n2 := hO.form_nonneg hF2 w
  obtain ⟨hp, hp'⟩ := mergeP_mem M.card D.card
  have hd : 0 ≤ C * |s| := mul_nonneg (zero_le_one.trans hO.one_le_C) (abs_nonneg s)
  refine e0.trans (key.trans (add_le_add ?_ ?_))
  · exact (mul_le_mul_of_nonneg_left e1 (add_nonneg hp hd)).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hs2) n1)
  · exact (mul_le_mul_of_nonneg_left e2 (add_nonneg (sub_nonneg.2 hp') hd)).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hs2) n2)

/-- The bound after a gate that joins two blocks, if only the first of them can contain a site of the factors. -/
theorem gate_side_le (h : Fits (M :: D :: R₀) m l) (hxy : x ≠ y) (hx : x ∈ M) (hy : y ∈ D)
    (hM : ∀ z ∈ factorSites l, z ∈ M → m = some z) (hD : ∀ z ∈ factorSites l, z ∉ D)
    (hs : ∀ f ∈ l, |f.2.2| ≤ s₀ ∧ C * |f.2.2| ≤ 1 / 5000) {w : H}
    (hw : ∀ P, Fits P m l → SameBlock P x y → form av V L P l w ≤ Real.exp (u + potPhi P)) :
    form av V L (M :: D :: R₀) l (av {x, y} w) ≤ Real.exp (u + potPhi (M :: D :: R₀)) := by
  have hD' : ∀ z ∈ factorSites l, z ∈ D → m = some z := fun z hz h' => (hD z hz h').elim
  have hF1 := h.merge_fits hM hD'
  have hF2 := h.keep_fits hxy hx hy hM hD'
  have n1 := hO.form_nonneg hF1 w
  have n2 := hO.form_nonneg hF2 w
  obtain ⟨hp, hp'⟩ := mergeP_mem M.card D.card
  have h1 : form av V L (M :: D :: R₀) l (av {x, y} w) ≤
      (mergeP M.card D.card + 1 / 5000) * form av V L ((M ∪ D) :: R₀) l w +
      (1 - mergeP M.card D.card + 1 / 5000) * form av V L (M.erase x :: {x, y} :: D.erase y :: R₀) l w := by
    by_cases hz : ∃ z ∈ factorSites l, z ∈ M
    · obtain ⟨z, hz, hzM⟩ := hz
      exact form_gate_moving_le hO h hxy hx hy hM hD hs hz hzM w
    · have hz' : ∀ z ∈ factorSites l, z ∉ M := fun z hz1 hz2 => hz ⟨z, hz1, hz2⟩
      refine (form_gate_free_le hO h hxy hx hy hz' hD w).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) n1
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) n2
  have g1 := hw _ hF1 ⟨M ∪ D, by simp, Finset.mem_union_left _ hx, Finset.mem_union_right _ hy⟩
  have g2 := hw _ hF2 ⟨{x, y}, by simp, by simp, by simp⟩
  have key := exp_potPhi_merge_le_add (e := ⟨(x, y), hxy⟩) h.valid hx hy zero_le_one le_rfl
  have hφ1 : potPhi ((M ∪ D) :: R₀) ≤ potPhi (M :: D :: R₀) + 1 := by
    rw [potPhi_cons, potPhi_cons, potPhi_cons]
    linarith only [log_potZ_le_one (M ∪ D).card, log_potZ_nonneg M.card, log_potZ_nonneg D.card]
  have hφ2 : potPhi (M.erase x :: {x, y} :: D.erase y :: R₀) ≤ potPhi (M :: D :: R₀) + 1 := by
    rw [potPhi_cons, potPhi_cons, potPhi_cons, potPhi_cons, potPhi_cons]
    linarith only [log_potZ_le_one ({x, y} : Finset (Fin n)).card, log_potZ_erase_le hx, log_potZ_erase_le hy]
  have hkeep : potPhi (M.erase x :: {x, y} :: D.erase y :: R₀) ≤
      potPhi (keepGateP ⟨(x, y), hxy⟩ M D R₀) + splitCost M.card D.card / 58 :=
    le_add_of_nonneg_right (div_nonneg (splitCost_nonneg _ _) (by norm_num))
  rw [Real.exp_add] at g1 g2 ⊢
  have a1 := Real.exp_le_exp.2 hφ1
  have a2 := Real.exp_le_exp.2 hφ2
  have a3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hkeep) (sub_nonneg.2 hp')
  rw [Real.exp_add] at a1 a2
  simp only [one_mul] at key
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp u := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (potPhi (M :: D :: R₀)) := ⟨_, rfl⟩
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = Real.exp (potPhi ((M ∪ D) :: R₀)) := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂, X₂ = Real.exp (potPhi (M.erase x :: {x, y} :: D.erase y :: R₀)) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hX0 : 0 < X := hX ▸ Real.exp_pos _
  rw [← hE, ← hX₁] at g1
  rw [← hE, ← hX₂] at g2
  rw [← hX₁, ← hX] at a1
  rw [← hX₂, ← hX] at a2
  rw [← hX₂] at a3
  rw [← hX₁, ← hX] at key
  rw [← hE, ← hX]
  have e3 : X * Real.exp 1 ≤ X * 3 :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.exp_one_lt_d9]) hX0.le
  have h2 : (mergeP M.card D.card + 1 / 5000) * X₁ + (1 - mergeP M.card D.card + 1 / 5000) * X₂ ≤ X := by
    linarith only [key, a1, a2, a3, e3, hX0]
  have h3 := mul_le_mul_of_nonneg_left g1 (add_nonneg hp (by norm_num : (0 : ℝ) ≤ 1 / 5000))
  have h4 := mul_le_mul_of_nonneg_left g2 (add_nonneg (sub_nonneg.2 hp') (by norm_num : (0 : ℝ) ≤ 1 / 5000))
  have h5 := mul_le_mul_of_nonneg_left h2 hE0.le
  linarith only [h1, h3, h4, h5]

/-- **A gate that touches no site at rest costs nothing.** -/
theorem Holds.pass {e : Edge n} {f : Option (Edge n)} {w : H} (hw : Holds av V L w u m (some e) l)
    (he : ∀ z, OnGate e z → z ∈ factorSites l → m = some z)
    (hs : ∀ f ∈ l, |f.2.2| ≤ s₀ ∧ C * |f.2.2| ≤ 1 / 5000) :
    Holds av V L (av {e.1.1, e.1.2} w) u m f l := by
  intro P hP _
  have hw' : ∀ P, Fits P m l → SameBlock P e.1.1 e.1.2 → form av V L P l w ≤ Real.exp (u + potPhi P) :=
    fun P hP h => hw P hP fun e' he' => Option.some.inj he' ▸ h
  by_cases hsame : SameBlock P e.1.1 e.1.2
  · obtain ⟨A, hA, h1, h2⟩ := id hsame
    rw [hO.form_gate_inside hP hA (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2))]
    exact hw' P hP hsame
  · have hA := blockAt_mem hP.valid e.1.1
    have hB := blockAt_mem hP.valid e.1.2
    have h1 := mem_blockAt_self hP.valid e.1.1
    have h2 := mem_blockAt_self hP.valid e.1.2
    have hAB : blockAt P e.1.1 ≠ blockAt P e.1.2 := fun h => hsame (mem_blockAt.1 (h ▸ h2))
    obtain ⟨R, hR⟩ := exists_perm_append_of_subset (P := P) (Q := [blockAt P e.1.1, blockAt P e.1.2]) (by simp [hAB])
      (by simp [hA, hB])
    generalize blockAt P e.1.1 = A at *
    generalize blockAt P e.1.2 = B at *
    -- a site at rest in one of the two blocks would be on the gate
    have hside : ∀ z ∈ factorSites l, (z ∈ A ∨ z ∈ B) → m = some z := fun z hz hzAB => by
      by_contra hm
      have h3 := hP.rest z hz hm
      have h4 := Finset.mem_singleton_self z
      rcases hzAB with hz' | hz'
      · have h5 : ({z} : Finset (Fin n)) = A := by
          rw [← blockAt_eq hP.valid h3 h4, blockAt_eq hP.valid hA hz']
        rw [← h5, Finset.mem_singleton] at h1
        exact hm (he z (Or.inl h1.symm) hz)
      · have h5 : ({z} : Finset (Fin n)) = B := by
          rw [← blockAt_eq hP.valid h3 h4, blockAt_eq hP.valid hB hz']
        rw [← h5, Finset.mem_singleton] at h2
        exact hm (he z (Or.inr h2.symm) hz)
    have hdAB : Disjoint A B := hP.valid.disjoint_of_ne hA hB hAB
    have hF : Fits (A :: B :: R) m l := hP.perm hR
    rw [hO.form_perm hP hR, iter_potPhi_perm hR]
    by_cases hz : ∃ z ∈ factorSites l, z ∈ B
    · -- the moving site is in the second block
      obtain ⟨z, hz, hzB⟩ := hz
      have hA' : ∀ t ∈ factorSites l, t ∉ A := fun t ht htA => by
        have h3 : z = t := Option.some.inj ((hside z hz (Or.inr hzB)).symm.trans (hside t ht (Or.inl htA)))
        exact Finset.disjoint_left.1 hdAB htA (h3 ▸ hzB)
      have hswap : (A :: B :: R).Perm (B :: A :: R) := List.Perm.swap _ _ _
      have h3 := gate_side_le hO (hF.perm hswap) e.2.symm h2 h1 (fun t ht h' => hside t ht (Or.inr h')) hA' hs
        fun P hP h => hw' P hP h.symm
      rw [Finset.pair_comm] at h3
      change form av V L (A :: B :: R) l _ ≤ Real.exp (u + potPhi (A :: B :: R))
      rwa [hO.form_perm hF hswap, iter_potPhi_perm hswap]
    · exact gate_side_le hO hF e.2 h1 h2 (fun t ht h' => hside t ht (Or.inl h')) (fun t ht h' => hz ⟨t, ht, h'⟩) hs hw'

end Pass

/-! ## Steps without a gate that cost nothing -/

section Free

variable {m : Option (Fin n)} {f : Option (Edge n)} {l l' : List (Factor n)} {w : H} {u u' : ℝ} {x y : Fin n}

/-- The exponents may be increased. -/
theorem Holds.mono [FiniteDimensional ℂ H] (hO : ReadBounds av V L C c b s₀) (hw : Holds av V L w u m f l')
    (hl : FactorsLe l l') : Holds av V L w u m f l := fun P hP hf =>
  (hO.form_le_of_factorsLe hP hl w).trans (hw P (hP.of_le hl) hf)

theorem Holds.weaken (hw : Holds av V L w u m f l) (h : u ≤ u') : Holds av V L w u' m f l := fun P hP hf =>
  (hw P hP hf).trans (Real.exp_le_exp.2 (add_le_add h le_rfl))

/-- A site starts to move. -/
theorem Holds.pick (hw : Holds av V L w u (some x) f l) : Holds av V L w u none f l := fun P hP hf =>
  hw P ⟨hP.valid, hP.nodup, fun z hz _ => hP.rest z hz (Option.some_ne_none z).symm⟩ hf

/-- **The moving site changes to the other site of the last gate.** -/
theorem Holds.slide {e : Edge n} (hw : Holds av V L w u (some y) (some e) (l.map (mapFactor (moveSite x y))))
    (he : IsGate e x y) (hy : y ∉ factorSites l) : Holds av V L w u (some x) (some e) l := by
  intro P hP hf
  have hxy : SameBlock P x y := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hf e rfl, (hf e rfl).symm]
  have hb : ∀ z, blockAt P (moveSite x y z) = blockAt P z := fun z => by
    unfold moveSite
    split_ifs with h
    · rw [h, hxy.blockAt_eq hP.valid]
    · rfl
  have h1 : factorsOp V L P (l.map (mapFactor (moveSite x y))) = factorsOp V L P l := by
    unfold factorsOp
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun g _ => ?_
    change shiftRpow L (V (blockAt P (moveSite x y g.1) ∪ blockAt P (moveSite x y g.2.1))) g.2.2 = _
    rw [hb, hb]
    rfl
  have h2 : Fits P (some y) (l.map (mapFactor (moveSite x y))) := by
    refine ⟨hP.valid, ?_, fun z hz hm => ?_⟩
    · rw [factorSites_map]
      refine hP.nodup.map_on fun s hs t ht hst => ?_
      unfold moveSite at hst
      split_ifs at hst with h3 h4 h4
      · rw [h3, h4]
      · exact (hy (hst ▸ ht)).elim
      · exact (hy (hst ▸ hs)).elim
      · exact hst
    · rw [factorSites_map] at hz
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
      unfold moveSite at hm ⊢
      split_ifs at hm ⊢ with h3
      · exact (hm rfl).elim
      · exact hP.rest t ht fun h' => h3 (Option.some.inj h').symm
  have h3 := hw P h2 hf
  unfold form at h3 ⊢
  rwa [h1] at h3

end Free

/-! ## Events -/

/-- The potential when two single sites are joined. -/
theorem potPhi_pair_le (x y : Fin n) (R₀ : List (Finset (Fin n))) :
    potPhi ({x, y} :: R₀) ≤ potPhi ({x} :: {y} :: R₀) + 1 := by
  rw [potPhi_cons, potPhi_cons, potPhi_cons]
  linarith only [log_potZ_le_one ({x, y} : Finset (Fin n)).card, log_potZ_nonneg ({x} : Finset (Fin n)).card,
    log_potZ_nonneg ({y} : Finset (Fin n)).card]

/-- The partition after two sites at rest are joined, for new factors `l'` with sites from the old ones. -/
theorem Fits.pair_fits {x y : Fin n} {R₀ : List (Finset (Fin n))} {l l' : List (Factor n)}
    (h : Fits ({x} :: {y} :: R₀) none l) (hnd : (factorSites l').Nodup)
    (hl : ∀ t ∈ factorSites l', t ∈ factorSites l ∧ t ≠ x ∧ t ≠ y) : Fits ({x, y} :: R₀) none l' := by
  refine ⟨?_, hnd, fun t ht _ => ?_⟩
  · have h1 := h.valid.merge
    rwa [← Finset.insert_eq] at h1
  · obtain ⟨h1, h2, h3⟩ := hl t ht
    have h4 := h.rest t h1 (Option.some_ne_none t).symm
    simp only [List.mem_cons, Finset.singleton_inj] at h4
    rcases h4 with h4 | h4 | h4
    exacts [(h2 h4).elim, (h3 h4).elim, List.mem_cons_of_mem _ h4]

section Events

variable (hO : ReadBounds av V L C c b s₀) {R₀ : List (Finset (Fin n))} {l R : List (Factor n)} {w : H} {u : ℝ}
  {x y r r' : Fin n} {f : Option (Edge n)}
include hO

theorem C_le_mul : C ≤ L * C := le_mul_of_one_le_left (zero_le_one.trans hO.one_le_C) hO.one_le_L

theorem L_le_mul : L ≤ L * C := le_mul_of_one_le_right (zero_le_one.trans hO.one_le_L) hO.one_le_C

/-- **The moving site comes to rest.** -/
theorem Holds.rest [FiniteDimensional ℂ H] (hw : Holds av V L w u none none l) (hs : ∀ f ∈ l, |f.2.2| ≤ s₀) :
    Holds av V L w (u + (1 + Real.log L + Real.log C)) (some x) f l := by
  intro P hP _
  have hκ : 0 ≤ 1 + Real.log L + Real.log C := by
    linarith only [Real.log_nonneg hO.one_le_L, Real.log_nonneg hO.one_le_C]
  by_cases hx : x ∈ factorSites l
  · obtain ⟨r, s, R, hl, hl', g, hg, rfl⟩ := exists_factor_front hx
    have hs1 := hs g hg
    generalize g.2.2 = s at hl hl' hs1
    have hF := hP.of_le hl
    have hnd := hF.nodup
    simp only [factorSites_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hxr, hxR⟩, hrR, -⟩ := hnd
    have hne : ∀ {t}, x ≠ t → (some x : Option (Fin n)) ≠ some t := fun h h' => h (Option.some.inj h')
    have hrP : {r} ∈ P := hF.rest r (by simp [factorSites_cons]) (hne hxr)
    have hO1 := blockAt_mem hP.valid x
    have hx1 := mem_blockAt_self hP.valid x
    generalize blockAt P x = O at *
    -- the block of `x` contains no other site
    have hOr : ∀ t ∈ factorSites ((x, r, s) :: R), x ≠ t → t ∉ O := fun t ht hxt h' => by
      have h1 : ({t} : Finset (Fin n)) = O := by
        rw [← blockAt_eq hP.valid (hF.rest t ht (hne hxt)) (Finset.mem_singleton_self t), blockAt_eq hP.valid hO1 h']
      rw [← h1, Finset.mem_singleton] at hx1
      exact hxt hx1
    have hrO : r ∉ O := hOr r (by simp [factorSites_cons]) hxr
    have hneO : O ≠ {r} := fun h => hrO (h ▸ Finset.mem_singleton_self r)
    obtain ⟨R₀, hR₀⟩ := exists_perm_append_of_subset (P := P) (Q := [O, {r}]) (by simp [hneO]) (by simp [hO1, hrP])
    have F0 : Fits ([O, {r}] ++ R₀) (some x) ([(x, r, s)] ++ R) := hF.perm hR₀
    have F1 : Fits ([O.erase x, {x}, {r}] ++ R₀) none ([(x, r, s)] ++ R) := by
      refine ⟨F0.valid.erase_site hx1, F0.nodup, fun t ht _ => ?_⟩
      by_cases hxt : x = t
      · simp [hxt]
      · have h1 := F0.rest t ht (hne hxt)
        simp only [List.cons_append, List.nil_append, List.mem_cons] at h1 ⊢
        rcases h1 with h1 | h1
        · exact (hOr t ht hxt (h1 ▸ Finset.mem_singleton_self t)).elim
        · exact Or.inr (Or.inr h1)
    have b0 : pairSet ([O, {r}] ++ R₀) (x, r, s) = O ∪ {r} := by
      rw [pairSet, blockAt_eq F0.valid (A := O) (by simp) hx1, blockAt_eq F0.valid (A := {r}) (by simp) (by simp)]
    have b1 : pairSet ([O.erase x, {x}, {r}] ++ R₀) (x, r, s) = {x} ∪ {r} := by
      rw [pairSet, blockAt_eq F1.valid (A := {x}) (by simp) (by simp),
        blockAt_eq F1.valid (A := {r}) (by simp) (by simp)]
    have h1 := hO.forget (O := O) (S := {x}) (R := {r}) (Finset.singleton_subset_iff.2 hx1)
      (Finset.singleton_nonempty x) (Finset.disjoint_singleton_right.2 hrO) s hs1
    rw [Finset.sdiff_singleton_eq_erase] at h1
    have key := form_step_le_one (S := O ∪ {r}) (G := 1) hO F0 F1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(Finset.erase_subset _ _).trans Finset.subset_union_left,
          (Finset.singleton_subset_iff.2 hx1).trans Finset.subset_union_left, Finset.subset_union_right⟩)
        (fun t ht => by
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with ht | ht
        exacts [⟨O, by simp, ht⟩, ⟨{r}, by simp, by simp [ht]⟩]) (fun t ht => by
        simp only [factorSites_cons, List.mem_cons] at ht
        rcases ht with rfl | rfl | ht
        · simp [hx1]
        · simp
        · exact absurd ht List.not_mem_nil) (fun t ht => by
        simp only [factorSites_cons, List.mem_cons] at ht
        rcases ht with rfl | rfl | ht
        · simp [hx1]
        · simp
        · exact absurd ht List.not_mem_nil) (fun t ht h' => by
        simp only [Finset.mem_union, Finset.mem_singleton] at h'
        rcases h' with h' | h'
        · exact hOr t (by simp [factorSites_cons, ht]) (fun h2 => hxR (h2 ▸ ht)) h'
        · exact hrR (h' ▸ ht)) (.one _) .one (k₁ := C) (by
        simp only [factorsOp_cons, factorsOp_nil, avgs_cons, avgs_nil, mul_one, one_mul, factorOp, b0, b1]
        simpa only [mul_assoc] using h1) w
    have hφ : potPhi ([O.erase x, {x}, {r}] ++ R₀) ≤ potPhi P + 1 := by
      rw [iter_potPhi_perm hR₀]
      exact (potPhi_erase_le hx1 _).trans (by simp; linarith only)
    have h2 := hw _ (F1.of_le hl') fun e he => absurd he.symm (Option.some_ne_none e)
    have h3 := (hO.form_le_of_factorsLe F1 hl' w).trans h2
    rw [one_apply_eq_self] at key
    calc form av V L P l w ≤ form av V L P ((x, r, s) :: R) w := hO.form_le_of_factorsLe hP hl w
      _ = form av V L ([O, {r}] ++ R₀) ([(x, r, s)] ++ R) w := hO.form_perm hF hR₀ w
      _ ≤ C * Real.exp (u + potPhi ([O.erase x, {x}, {r}] ++ R₀)) :=
        key.trans (mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hO.one_le_C))
      _ ≤ Real.exp (u + potPhi P + (1 + Real.log L + Real.log C)) :=
        mul_exp_le hO.one_le_L hO.one_le_C (C_le_mul hO) hφ
      _ = _ := by congr 1; ring
  · have h1 : Fits P none l := ⟨hP.valid, hP.nodup, fun t ht _ => hP.rest t ht fun h' =>
      hx (Option.some.inj h' ▸ ht)⟩
    exact (hw P h1 fun e he => absurd he.symm (Option.some_ne_none e)).trans
      (Real.exp_le_exp.2 (by linarith only [hκ]))

/-- The average over a set absorbs the average over a part of it. -/
theorem av_mul_of_subset {S T : Finset (Fin n)} (h : S ⊆ T) : av S * av T = av T :=
  Rqc.Transport.mul_eq_of_mul_eq (hO.sys.proj _) (hO.sys.proj _) (hO.sys.absorb h)

/-- Two ends of one pair meet: the inequality for the mean values. -/
theorem meet_last_step {τ : ℝ} (F0 : Fits ([{x}, {y}] ++ R₀) none ([(x, y, τ)] ++ R))
    (F1 : Fits ([{x, y}] ++ R₀) none ([] ++ R)) (hR : ∀ t ∈ factorSites R, t ≠ x ∧ t ≠ y) (w : H) :
    form av V L ([{x}, {y}] ++ R₀) ([(x, y, τ)] ++ R) (av {x, y} w) ≤
      L ^ τ * form av V L ([{x, y}] ++ R₀) ([] ++ R) w := by
  have b0 : pairSet ([{x}, {y}] ++ R₀) (x, y, τ) = {x, y} := by
    rw [pairSet, blockAt_eq F0.valid (A := {x}) (by simp) (by simp), blockAt_eq F0.valid (A := {y}) (by simp) (by simp)]
    rfl
  have h1 := Rqc.conj_shiftRpow_of_mul_eq_zero hO.L_pos (hO.sys.proj {x, y}) (hO.sys.nonneg _) (hO.mul_zero _) τ
  have a1 : av {x} * av {x, y} = av {x, y} := av_mul_of_subset hO (by simp)
  have a2 : av {y} * av {x, y} = av {x, y} := av_mul_of_subset hO (by simp)
  have hle : av {x, y} * (factorsOp V L ([{x}, {y}] ++ R₀) [(x, y, τ)] * avgs av [{x}, {y}]) * av {x, y} ≤
      L ^ τ • (factorsOp V L ([{x, y}] ++ R₀) [] * avgs av [{x, y}]) := by
    rw [factorsOp_cons, factorsOp_nil, factorsOp_nil, avgs_cons, avgs_cons, avgs_cons, avgs_nil, mul_one, mul_one,
      mul_one, one_mul, factorOp, b0, mul_assoc, mul_assoc, mul_assoc, a2, a1, ← mul_assoc]
    exact h1.le
  refine form_step_le_one (S := {x, y}) hO F0 F1 (by simp) (by simp) ?_ ?_
    (fun t ht => absurd ht List.not_mem_nil) ?_ (hO.sys.proj _).isSelfAdjoint
    (ActsOn.of_av hO (Finset.Subset.refl _)) hle w
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [⟨{t}, by simp, by simp⟩, ⟨{t}, by simp, by simp⟩]
  · intro t ht
    have ht' : t = x ∨ t = y := by simpa [factorSites] using ht
    simpa using ht'
  · intro t ht h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h'
    exact h'.elim (hR t ht).1 (hR t ht).2

/-- **Two ends of one pair meet.** -/
theorem Holds.meet_last {τ : ℝ} (hτ : τ ≤ 1) (hw : Holds av V L w u none f R)
    (hf : ∀ P, SameBlock P x y → ∀ e, f = some e → SameBlock P e.1.1 e.1.2) (f' : Option (Edge n)) :
    Holds av V L (av {x, y} w) (u + (1 + Real.log L + Real.log C)) none f' ((x, y, τ) :: R) := by
  intro P hP _
  have hnd := hP.nodup
  simp only [factorSites_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hxy, hxR⟩, hyR, hnR⟩ := hnd
  have hm : ∀ t : Fin n, none ≠ some t := fun t => (Option.some_ne_none t).symm
  have hxP := hP.rest x (by simp [factorSites_cons]) (hm x)
  have hyP := hP.rest y (by simp [factorSites_cons]) (hm y)
  obtain ⟨R₀, hR₀⟩ := exists_perm_append_of_subset (P := P) (Q := [{x}, {y}]) (by simp [hxy]) (by simp [hxP, hyP])
  have F0 : Fits ([{x}, {y}] ++ R₀) none ([(x, y, τ)] ++ R) := hP.perm hR₀
  have hR : ∀ t ∈ factorSites R, t ≠ x ∧ t ≠ y := fun t ht => ⟨fun h => hxR (h ▸ ht), fun h => hyR (h ▸ ht)⟩
  have F1 : Fits ([{x, y}] ++ R₀) none ([] ++ R) :=
    Fits.pair_fits F0 hnR fun t ht => ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht), hR t ht⟩
  have h2 := hw _ F1 (hf _ ⟨{x, y}, by simp, by simp, by simp⟩)
  have hk : L ^ τ ≤ L * C := by
    have h3 := Real.rpow_le_rpow_of_exponent_le hO.one_le_L hτ
    rw [Real.rpow_one] at h3
    exact h3.trans (L_le_mul hO)
  have hφ : potPhi ([{x, y}] ++ R₀) ≤ potPhi P + 1 := by
    rw [iter_potPhi_perm hR₀]
    exact potPhi_pair_le x y R₀
  have h4 := (meet_last_step hO F0 F1 hR w).trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hO.L_pos.le τ))
  rw [hO.form_perm hP hR₀, add_right_comm]
  exact h4.trans (mul_exp_le hO.one_le_L hO.one_le_C hk hφ)

/-- The operator inequality for a meeting, multiplied by the averages over the partners. -/
theorem meet_operator_le {s s' s'' : ℝ} (hxr : x ≠ r) (hxr' : x ≠ r') (hyr : y ≠ r) (hyr' : y ≠ r') (hrr' : r ≠ r')
    (h1 : av {x, y} * (shiftRpow L (V {x, r}) s * shiftRpow L (V {y, r'}) s') * av {x, y} ≤
      C • (shiftRpow L (V {r, r'}) s'' * av {x, y})) :
    av {x, y} * (shiftRpow L (V {x, r}) s * shiftRpow L (V {y, r'}) s' *
        (av {x} * (av {y} * (av {r} * av {r'})))) * av {x, y} ≤
      C • (shiftRpow L (V {r, r'}) s'' * (av {x, y} * (av {r} * av {r'}))) := by
  have d1 : Disjoint ({r} : Finset (Fin n)) {r'} := Finset.disjoint_singleton.2 hrr'
  have dg : Disjoint ({x, y} : Finset (Fin n)) {r} := by simp [Ne.symm hxr, Ne.symm hyr]
  have dg' : Disjoint ({x, y} : Finset (Fin n)) {r'} := by simp [Ne.symm hxr', Ne.symm hyr']
  have hq := (hO.sys.proj {r}).mul (hO.sys.proj {r'}) (hO.sys.comm d1)
  have cG : Commute (av {x, y}) (av {r} * av {r'}) := (hO.sys.comm dg).mul_right (hO.sys.comm dg')
  have pos : ∀ a b t : Fin n, ({t} : Finset (Fin n)) ⊆ {a, b} ∨ Disjoint ({t} : Finset (Fin n)) {a, b} :=
    fun a b t => by
      by_cases h : t = a ∨ t = b
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
  have cW : ∀ (a b : Fin n) (z : ℝ), Commute (shiftRpow L (V {a, b}) z) (av {r} * av {r'}) := fun a b z =>
    (hO.comm_pow_av (pos a b r) z).mul_right (hO.comm_pow_av (pos a b r') z)
  have h2 := Rqc.mul_le_mul_right_of_commute h1 hq.nonneg ((cG.mul_left ((cW x r s).mul_left (cW y r' s'))).mul_left cG)
    (Rqc.commute_real_smul ((cW r r' s'').mul_left cG) C)
  have a1 : av {x} * av {x, y} = av {x, y} := av_mul_of_subset hO (by simp)
  have a2 : av {y} * av {x, y} = av {x, y} := av_mul_of_subset hO (by simp)
  have e1 : av {x} * (av {y} * (av {r} * av {r'})) * av {x, y} = av {x, y} * (av {r} * av {r'}) := by
    rw [mul_assoc, mul_assoc, ← cG.eq, ← mul_assoc (av {y}), a2, ← mul_assoc, a1]
  rw [mul_assoc, mul_assoc _ _ (av {x, y}), e1, ← mul_assoc _ (av {x, y}),
    ← mul_assoc (av {x, y}), ← mul_assoc _ (av {x, y})]
  rwa [smul_mul_assoc] at h2

/-- Ends of two pairs meet: the inequality for the mean values. -/
theorem meet_step {s s' s'' : ℝ} (hxr : x ≠ r) (hxr' : x ≠ r') (hyr : y ≠ r) (hyr' : y ≠ r') (hrr' : r ≠ r')
    (h1 : av {x, y} * (shiftRpow L (V {x, r}) s * shiftRpow L (V {y, r'}) s') * av {x, y} ≤
      C • (shiftRpow L (V {r, r'}) s'' * av {x, y}))
    (F0 : Fits ([{x}, {y}, {r}, {r'}] ++ R₀) none ([(x, r, s), (y, r', s')] ++ R))
    (F1 : Fits ([{x, y}, {r}, {r'}] ++ R₀) none ([(r, r', s'')] ++ R))
    (hR : ∀ t ∈ factorSites R, t ∉ ({x, y, r, r'} : Finset (Fin n))) (w : H) :
    form av V L ([{x}, {y}, {r}, {r'}] ++ R₀) ([(x, r, s), (y, r', s')] ++ R) (av {x, y} w) ≤
      C * form av V L ([{x, y}, {r}, {r'}] ++ R₀) ([(r, r', s'')] ++ R) w := by
  have b1 : pairSet ([{x}, {y}, {r}, {r'}] ++ R₀) (x, r, s) = {x, r} := by
    rw [pairSet, blockAt_eq F0.valid (A := {x}) (by simp) (by simp), blockAt_eq F0.valid (A := {r}) (by simp) (by simp)]
    rfl
  have b2 : pairSet ([{x}, {y}, {r}, {r'}] ++ R₀) (y, r', s') = {y, r'} := by
    rw [pairSet, blockAt_eq F0.valid (A := {y}) (by simp) (by simp),
      blockAt_eq F0.valid (A := {r'}) (by simp) (by simp)]
    rfl
  have b3 : pairSet ([{x, y}, {r}, {r'}] ++ R₀) (r, r', s'') = {r, r'} := by
    rw [pairSet, blockAt_eq F1.valid (A := {r}) (by simp) (by simp),
      blockAt_eq F1.valid (A := {r'}) (by simp) (by simp)]
    rfl
  have hle : av {x, y} * (factorsOp V L ([{x}, {y}, {r}, {r'}] ++ R₀) [(x, r, s), (y, r', s')] *
      avgs av [{x}, {y}, {r}, {r'}]) * av {x, y} ≤
      C • (factorsOp V L ([{x, y}, {r}, {r'}] ++ R₀) [(r, r', s'')] * avgs av [{x, y}, {r}, {r'}]) := by
    have h2 := meet_operator_le hO hxr hxr' hyr hyr' hrr' h1
    simp only [factorsOp_cons, factorsOp_nil, avgs_cons, avgs_nil, mul_one, factorOp, b1, b2, b3]
    exact h2
  refine form_step_le_one (S := {x, y, r, r'}) hO F0 F1 (by simp) ?_ ?_ ?_ ?_ hR (hO.sys.proj _).isSelfAdjoint
    (ActsOn.of_av hO fun t ht => ?_) hle w
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨fun t ht => ?_, by simp, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    exact ht.elim Or.inl fun h => Or.inr (Or.inl h)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [⟨{t}, by simp, by simp⟩, ⟨{t}, by simp, by simp⟩, ⟨{t}, by simp, by simp⟩, ⟨{t}, by simp, by simp⟩]
  · intro t ht
    have ht' : t = x ∨ t = r ∨ t = y ∨ t = r' := by simpa [factorSites] using ht
    rcases ht' with rfl | rfl | rfl | rfl <;> simp
  · intro t ht
    have ht' : t = r ∨ t = r' := by simpa [factorSites] using ht
    rcases ht' with rfl | rfl <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    exact ht.elim Or.inl fun h => Or.inr (Or.inl h)

/-- **Ends of two pairs meet.** Their partners form a new pair. The hypothesis `hle` is one of the two operator
inequalities for meetings. -/
theorem Holds.meet {s s' s'' : ℝ}
    (hle : [x, y, r, r'].Nodup → av {x, y} * (shiftRpow L (V {x, r}) s * shiftRpow L (V {y, r'}) s') * av {x, y} ≤
      C • (shiftRpow L (V {r, r'}) s'' * av {x, y}))
    (hw : Holds av V L w u none f ((r, r', s'') :: R))
    (hf : ∀ P, SameBlock P x y → ∀ e, f = some e → SameBlock P e.1.1 e.1.2) (f' : Option (Edge n)) :
    Holds av V L (av {x, y} w) (u + (1 + Real.log L + Real.log C)) none f' ((x, r, s) :: (y, r', s') :: R) := by
  intro P hP _
  have hnd := hP.nodup
  simp only [factorSites_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hxr, hxy, hxr', hxR⟩, ⟨hry, hrr', hrR⟩, ⟨hyr', hyR⟩, hr'R, hnR⟩ := hnd
  have hm : ∀ t : Fin n, none ≠ some t := fun t => (Option.some_ne_none t).symm
  have hxP := hP.rest x (by simp [factorSites_cons]) (hm x)
  have hyP := hP.rest y (by simp [factorSites_cons]) (hm y)
  have hrP := hP.rest r (by simp [factorSites_cons]) (hm r)
  have hrP' := hP.rest r' (by simp [factorSites_cons]) (hm r')
  obtain ⟨R₀, hR₀⟩ := exists_perm_append_of_subset (P := P) (Q := [{x}, {y}, {r}, {r'}])
    (by simp [hxy, hxr, hxr', hyr', hrr', Ne.symm hry]) (by simp [hxP, hyP, hrP, hrP'])
  have F0 : Fits ([{x}, {y}, {r}, {r'}] ++ R₀) none ([(x, r, s), (y, r', s')] ++ R) := hP.perm hR₀
  have hnew : (factorSites ((r, r', s'') :: R)).Nodup := by
    simp only [factorSites_cons, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hrr', hrR⟩, hr'R, hnR⟩
  have F1 : Fits ([{x, y}, {r}, {r'}] ++ R₀) none ([(r, r', s'')] ++ R) := by
    refine Fits.pair_fits F0 hnew fun t ht => ?_
    have ht' : t = r ∨ t = r' ∨ t ∈ factorSites R := by simpa [factorSites_cons] using ht
    rcases ht' with rfl | rfl | h2
    · exact ⟨by simp [factorSites_cons], Ne.symm hxr, hry⟩
    · exact ⟨by simp [factorSites_cons], Ne.symm hxr', Ne.symm hyr'⟩
    · exact ⟨by simp [factorSites_cons, h2], fun h => hxR (h ▸ h2), fun h => hyR (h ▸ h2)⟩
  have h1 := hle (by simp [hxy, hxr, hxr', hyr', hrr', Ne.symm hry])
  have h3 := hw _ F1 (hf _ ⟨{x, y}, by simp, by simp, by simp⟩)
  have hφ : potPhi ([{x, y}, {r}, {r'}] ++ R₀) ≤ potPhi P + 1 := by
    rw [iter_potPhi_perm hR₀]
    exact potPhi_pair_le x y _
  have h4 := (meet_step hO hxr hxr' (Ne.symm hry) hyr' hrr' h1 F0 F1 (fun t ht h' => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with rfl | rfl | rfl | rfl
    exacts [hxR ht, hyR ht, hrR ht, hr'R ht]) w).trans
      (mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hO.one_le_C))
  rw [hO.form_perm hP hR₀, add_right_comm]
  exact h4.trans (mul_exp_le hO.one_le_L hO.one_le_C (C_le_mul hO) hφ)

/-- **Two sites of one block become a new pair.** The partition with both sites split off, and the mean value for it. -/
theorem exists_turn {P : List (Finset (Fin n))} (hP : Fits P none l) (hxy : x ≠ y) (h : SameBlock P x y)
    (hx : x ∉ factorSites l) (hy : y ∉ factorSites l) {σ : ℝ} (hσ : σ ≤ 1) (w : H) :
    ∃ P', Fits P' none ((x, y, -σ) :: l) ∧ potPhi P' ≤ potPhi P + 1 ∧
      (∀ a b, SameBlock P a b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → SameBlock P' a b) ∧
      form av V L P l w ≤ L * form av V L P' ((x, y, -σ) :: l) w := by
  obtain ⟨B, hB, hxB, hyB⟩ := h
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, P.Perm (B :: R₀) := ⟨_, List.perm_cons_erase hB⟩
  have F0 : Fits ([B] ++ R₀) none ([] ++ l) := hP.perm hR₀
  have hyB' : y ∈ B.erase x := Finset.mem_erase.2 ⟨hxy.symm, hyB⟩
  have hm : ∀ t : Fin n, none ≠ some t := fun t => (Option.some_ne_none t).symm
  have hlB : ∀ t ∈ factorSites l, t ∉ B := fun t ht h' => by
    have h1 := blockAt_eq F0.valid (F0.rest t ht (hm t)) (Finset.mem_singleton_self t)
    rw [blockAt_eq F0.valid (A := B) (by simp) h'] at h1
    rw [h1, Finset.mem_singleton] at hxB
    exact hx (hxB ▸ ht)
  have F1 : Fits ([(B.erase x).erase y, {y}, {x}] ++ R₀) none ([(x, y, -σ)] ++ l) := by
    refine ⟨(F0.valid.erase_site hxB).erase_site hyB', ?_, fun t ht _ => ?_⟩
    · simp only [List.cons_append, List.nil_append, factorSites_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hxy, hx⟩, hy, hP.nodup⟩
    · have ht' : t = x ∨ t = y ∨ t ∈ factorSites l := by simpa [factorSites_cons] using ht
      rcases ht' with rfl | rfl | ht'
      · simp
      · simp
      · have h1 := F0.rest t ht' (hm t)
        simp only [List.cons_append, List.nil_append, List.mem_cons] at h1 ⊢
        rcases h1 with h1 | h1
        · exact (hlB t ht' (h1 ▸ Finset.mem_singleton_self t)).elim
        · exact Or.inr (Or.inr (Or.inr h1))
  have b1 : pairSet ([(B.erase x).erase y, {y}, {x}] ++ R₀) (x, y, -σ) = {x, y} := by
    rw [pairSet, blockAt_eq F1.valid (A := {x}) (by simp) (by simp), blockAt_eq F1.valid (A := {y}) (by simp) (by simp)]
    rfl
  have hsub : ({x, y} : Finset (Fin n)) ⊆ B := Finset.insert_subset hxB (Finset.singleton_subset_iff.2 hyB)
  have hBP := hO.sys.proj B
  -- the new factor is the number `L ^ (-σ)` on the range of the average over `B`
  have h0 : V {x, y} * av B = 0 := by
    have h1 : av {x, y} * av B = av B := Rqc.Transport.mul_eq_of_mul_eq hBP (hO.sys.proj _) (hO.sys.absorb hsub)
    rw [← h1, ← mul_assoc, hO.mul_zero, zero_mul]
  have c0 : Commute (V {x, y}) (av B) := by
    have h1 := congrArg star h0
    rw [star_mul, hBP.isSelfAdjoint.star_eq, (IsSelfAdjoint.of_nonneg (hO.sys.nonneg _)).star_eq, star_zero] at h1
    exact h0.trans h1.symm
  have c1 : Commute (shiftRpow L (V {x, y}) (-σ)) (av B) := (Rqc.commute_shiftRpow c0.symm (-σ)).symm
  have h1 := Rqc.conj_shiftRpow_of_mul_eq_zero hO.L_pos hBP (hO.sys.nonneg _) h0 (-σ)
  rw [← c1.eq, mul_assoc, hBP.isIdempotentElem.eq] at h1
  have hpw : ([(B.erase x).erase y, {y}, {x}] : List (Finset (Fin n))).Pairwise Disjoint :=
    (List.pairwise_append.1 F1.valid.1).1
  have hQ := hO.isStarProjection_avgs hpw
  have h2 : av B ≤ avgs av [(B.erase x).erase y, {y}, {x}] := by
    refine Rqc.Transport.le_of_mul_eq hBP hQ ?_
    rw [avgs_cons, avgs_cons, avgs_cons, avgs_nil, mul_one, ← mul_assoc, hO.sys.absorb
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)), ← mul_assoc,
      hO.sys.absorb (Finset.singleton_subset_iff.2 hyB), hO.sys.absorb (Finset.singleton_subset_iff.2 hxB)]
  have c2 : Commute (shiftRpow L (V {x, y}) (-σ)) (avgs av [(B.erase x).erase y, {y}, {x}]) :=
    Commute.list_prod_right _ _ fun Y hY => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hY
      refine hO.comm_pow_av ?_ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl
      · refine Or.inr (Finset.disjoint_right.2 fun t ht h' => ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [Finset.mem_erase] at h'
        rcases ht with rfl | rfl
        exacts [h'.2.1 rfl, h'.1 rfl]
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
  have h3 := Rqc.mul_le_mul_left_of_commute h2 (hO.pow_nonneg {x, y} (-σ)) c1 c2
  rw [h1] at h3
  have hLσ : 0 < L ^ σ := Real.rpow_pos_of_pos hO.L_pos σ
  have h4 := smul_le_smul_of_nonneg_left h3 hLσ.le
  rw [smul_smul, ← Real.rpow_add hO.L_pos, add_neg_cancel, Real.rpow_zero, one_smul] at h4
  have key := form_step_le_one (S := B) (G := 1) (k₁ := L ^ σ) hO F0 F1 (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), Finset.singleton_subset_iff.2 hyB,
        Finset.singleton_subset_iff.2 hxB⟩) (fun t ht => ⟨B, by simp, ht⟩) (fun t ht => absurd ht List.not_mem_nil)
      (fun t ht => by
      have ht' : t = x ∨ t = y := by simpa [factorSites] using ht
      rcases ht' with rfl | rfl
      exacts [hxB, hyB]) hlB (.one _) .one (by
      simp only [factorsOp_cons, factorsOp_nil, mul_one, one_mul, factorOp, b1]
      rwa [avgs_cons, avgs_nil, mul_one]) w
  rw [one_apply_eq_self] at key
  refine ⟨_, F1, ?_, ?_, ?_⟩
  · rw [iter_potPhi_perm hR₀]
    have e1 := potPhi_erase_le hyB' ({x} :: R₀)
    have e2 := potPhi_erase_le hxB R₀
    change potPhi ((B.erase x).erase y :: {y} :: {x} :: R₀) ≤ _
    linarith only [e1, e2]
  · intro a b hab hax hay hbx hby
    exact ((hab.perm hR₀).erase_site hax hbx).erase_site hay hby
  · rw [hO.form_perm hP hR₀]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (hO.form_nonneg F1 w))
    have h5 := Real.rpow_le_rpow_of_exponent_le hO.one_le_L hσ
    rwa [Real.rpow_one] at h5

/-- **The two sites of the last gate are inserted.** -/
theorem Holds.turn {e : Edge n} {σ : ℝ} (hσ : σ ≤ 1) (hw : Holds av V L w u none none ((x, y, -σ) :: l))
    (he : IsGate e x y) (hx : x ∉ factorSites l) (hy : y ∉ factorSites l) :
    Holds av V L w (u + (1 + Real.log L + Real.log C)) none (some e) l := by
  intro P hP hf
  have h1 : SameBlock P x y ∧ x ≠ y := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hf e rfl, e.2⟩, ⟨(hf e rfl).symm, e.2.symm⟩]
  obtain ⟨P', hP', hφ, -, hform⟩ := exists_turn hO hP h1.2 h1.1 hx hy hσ w
  have h2 := hw P' hP' fun e he => absurd he.symm (Option.some_ne_none e)
  calc form av V L P l w ≤ L * Real.exp (u + potPhi P') := hform.trans (mul_le_mul_of_nonneg_left h2 hO.L_pos.le)
    _ ≤ Real.exp (u + potPhi P + (1 + Real.log L + Real.log C)) :=
      mul_exp_le hO.one_le_L hO.one_le_C (L_le_mul hO) hφ
    _ = _ := by congr 1; ring

end Events

end StrongKDesign

end
