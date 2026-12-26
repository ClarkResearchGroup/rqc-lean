import Misc.Designs.Sharpenings.GridWeak.Defs

/-!
# Labels on one shell: the number of labels decreases

The process on signed partitions (`tilt`), weighted by the value `val q σ R` that the later gates `R` give at one fixed
`σ`. Nothing is averaged over `σ`.

* `val_append`: the value of a circuit as an average over the process run through its first gates.
* `tilt_mono_inv`: the average is monotone under an invariant of the process.
* `tilt_numLabels_le`: a block that can merge `d` parts lowers the mean number of parts by at least `γ d`.
* `period_le`, `periods_le`: gates inside `Q` that connect `Q'` lower the number of labels minus one by the factor
  `1 - γ`, `γ = pPrime q`.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private Coarser coarser_step move_cases tilt tilt_append tilt_mono tilt_const_mul tilt_add schedKernel_mulVec
  pPrime_nonneg from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
open private mergeList_eq_comp from Designs.Weak.Relative.SecondMoments.CrossingRate

variable {n L D : ℕ}

/-! ## The value as an average -/

theorem val_append {q : ℝ} (hq : 1 < q) (σ : Config n) (W R : List (Edge n)) (X : SLab n) :
    val q σ (W ++ R) X = tilt q (val q σ R) W X := by
  have h : val q σ R = tilt q (fun Y => Y.g σ) R := funext fun Y => schedKernel_mulVec hq σ R Y
  rw [h, ← tilt_append]
  exact schedKernel_mulVec hq σ (W ++ R) X

private theorem val_nonneg {q : ℝ} (hq : 1 < q) (σ : Config n) (R : List (Edge n)) (X : SLab n) : 0 ≤ val q σ R X :=
  Finset.sum_nonneg fun y _ => mul_nonneg (schedKernel_nonneg hq _ σ y) (X.g_nonneg y)

theorem merge_g_comm (X : SLab n) {a b : Fin n} (h : a ≠ b) : (X.merge a b).g = (X.merge b a).g := by
  funext x
  refine (SLab.P_merge (fun F => charF F x) X h).trans (Eq.trans ?_ (SLab.P_merge (fun F => charF F x) X h.symm).symm)
  rw [SLab.Pr_comm _ X b a, Finset.union_comm (X.fib b), SLab.spin_beq, SLab.spin_beq, mul_comm (spin (X.t b))]

theorem val_move_le_merge {q : ℝ} (hq : 1 < q) (σ : Config n) (R : List (Edge n)) (X : SLab n) {i j : Fin n}
    (h : X.l i ≠ X.l j) :
    val q σ R (X.move i (X.l j)) ≤ val q σ R (X.merge (X.l i) (X.l j)) := by
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (schedKernel_nonneg hq _ σ y)
  have hi : i ∈ X.fib (X.l i) := SLab.mem_fib.2 rfl
  have hib : i ∉ X.fib (X.l j) := fun h' => h (SLab.mem_fib.1 h')
  have hd : Disjoint (X.fib (X.l i)) (X.fib (X.l j)) :=
    Finset.disjoint_left.2 fun s h1 h2 => h ((SLab.mem_fib.1 h1).symm.trans (SLab.mem_fib.1 h2))
  have hR : 0 ≤ SLab.Pr (fun F => charF F y) X (X.l i) (X.l j) := by
    refine Finset.prod_nonneg fun k _ => ?_
    rcases spin_cases (X.t k) with h | h <;> rcases charF_cases (X.fib k) y with h' | h' <;>
      simp only [h, h'] <;> norm_num
  refine (SLab.P_move (fun F => charF F y) X h.symm).trans_le
    (le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ hR) (SLab.P_merge (fun F => charF F y) X h).symm)
  have hU : charF (X.fib (X.l i) ∪ X.fib (X.l j)) y =
      charF ((X.fib (X.l i)).erase i) y * charF (insert i (X.fib (X.l j))) y := by
    have h1 : charF (X.fib (X.l i)) y = spin (y i) * charF ((X.fib (X.l i)).erase i) y :=
      (Finset.mul_prod_erase _ _ hi).symm
    have h2 : charF (insert i (X.fib (X.l j))) y = spin (y i) * charF (X.fib (X.l j)) y := Finset.prod_insert hib
    have h3 : charF (X.fib (X.l i) ∪ X.fib (X.l j)) y = charF (X.fib (X.l i)) y * charF (X.fib (X.l j)) y :=
      Finset.prod_union hd
    rw [h3, h1, h2]
    ring
  have hE : charF (∅ : Finset (Fin n)) y = 1 := Finset.prod_empty
  have hs : spin true = 1 := by simp [spin]
  rw [hU, hE, hs, SLab.spin_beq]
  rcases spin_cases (X.t (X.l i)) with h1 | h1 <;> rcases spin_cases (X.t (X.l j)) with h2 | h2 <;>
    rcases charF_cases ((X.fib (X.l i)).erase i) y with h3 | h3 <;>
    rcases charF_cases (insert i (X.fib (X.l j))) y with h4 | h4 <;> rw [h1, h2, h3, h4] <;> norm_num

theorem tilt_mono_inv {q : ℝ} (hq : 1 < q) {G G' : SLab n → ℝ} (J : List (Edge n) → SLab n → Prop)
    (hsame : ∀ e S X, J (e :: S) X → X.l e.1.1 = X.l e.1.2 → J S X)
    (hstep : ∀ e S X, J (e :: S) X → X.l e.1.1 ≠ X.l e.1.2 →
      J S (X.merge (X.l e.1.1) (X.l e.1.2)) ∧ J S (X.move e.1.1 (X.l e.1.2)) ∧ J S (X.move e.1.2 (X.l e.1.1)))
    (hG : ∀ Y, J [] Y → G Y ≤ G' Y) (S : List (Edge n)) (X : SLab n) (hX : J S X) :
    tilt q G S X ≤ tilt q G' S X := by
  have hη0 := (zero_lt_eta hq).le
  have hη1 := (eta_lt_one' hq).le
  induction S generalizing X with
  | nil => exact hG X hX
  | cons e S ih =>
    simp only [tilt]
    split_ifs with hab
    · exact ih X (hsame e S X hX hab)
    · obtain ⟨h1, h2, h3⟩ := hstep e S X hX hab
      have h1 := ih _ h1
      have h2 := ih _ h2
      have h3 := ih _ h3
      gcongr

/-! ## The number of parts -/

private theorem mergeList_cons_same {e : Edge n} {l : Fin n → Fin n} (h : l e.1.1 = l e.1.2) (S : List (Edge n)) :
    mergeList (e :: S) l = mergeList S l := by
  refine congrArg (mergeList S) (funext fun i => ?_)
  split_ifs with h'
  · rw [h', h]
  · rfl

theorem tilt_numLabels_le {q : ℝ} (hq : 1 < q) (σ : Config n) (W R : List (Edge n)) (X : SLab n) :
    tilt q (fun Y => (numLabels Y.l : ℝ) * val q σ R Y) W X ≤
      ((numLabels X.l : ℝ) - pPrime q * merges X.l W) * val q σ (W ++ R) X := by
  have hγ0 := pPrime_nonneg q
  have hη0 := (zero_lt_eta hq).le
  have hη1 := (eta_lt_one' hq).le
  have hγη : pPrime q * (1 + eta q) = 1 - eta q := by
    have h1 : q + 1 ≠ 0 := by linarith
    have h2 : q ^ 2 + 1 ≠ 0 := by positivity
    unfold pPrime eta
    field_simp
    ring
  induction W generalizing X with
  | nil => simp [tilt, merges, mergeList]
  | cons e S ih =>
    have hv := val_append hq σ [e] (S ++ R) X
    simp only [tilt, List.singleton_append] at hv
    rw [List.cons_append, hv]
    simp only [tilt]
    split_ifs with hab
    · rw [merges, mergeList_cons_same hab]
      exact ih X
    have hM := ih (X.merge (X.l e.1.1) (X.l e.1.2))
    have hI := ih (X.move e.1.1 (X.l e.1.2))
    have hJ := ih (X.move e.1.2 (X.l e.1.1))
    have hIM := val_move_le_merge hq σ (S ++ R) X hab
    have hJM := val_move_le_merge hq σ (S ++ R) X (Ne.symm hab)
    have hcomm : val q σ (S ++ R) (X.merge (X.l e.1.2) (X.l e.1.1)) =
        val q σ (S ++ R) (X.merge (X.l e.1.1) (X.l e.1.2)) := by
      unfold val
      rw [merge_g_comm X hab]
    rw [hcomm] at hJM
    have hhI := val_nonneg hq σ (S ++ R) (X.move e.1.1 (X.l e.1.2))
    have hhJ := val_nonneg hq σ (S ++ R) (X.move e.1.2 (X.l e.1.1))
    have hpm : numLabels (X.merge (X.l e.1.1) (X.l e.1.2)).l + 1 = numLabels X.l :=
      SLab.parts_merge X (toGate e) hab
    have hMd := numLabels_mergeList_add_merges (X.merge (X.l e.1.1) (X.l e.1.2)).l S
    have hXd : numLabels (mergeList S (X.merge (X.l e.1.1) (X.l e.1.2)).l) + merges X.l (e :: S) = numLabels X.l :=
      numLabels_mergeList_add_merges X.l (e :: S)
    have key : ∀ i j : Fin n, X.l i ≠ X.l j →
        (∀ s t, (X.merge (X.l e.1.1) (X.l e.1.2)).l s = (X.merge (X.l e.1.1) (X.l e.1.2)).l t ↔
          X.l s = X.l t ∨ (X.l s = X.l i ∧ X.l t = X.l j) ∨ (X.l s = X.l j ∧ X.l t = X.l i)) →
        (numLabels (X.move i (X.l j)).l : ℝ) - pPrime q * merges (X.move i (X.l j)).l S ≤
          numLabels X.l - pPrime q * merges (X.merge (X.l e.1.1) (X.l e.1.2)).l S := by
      intro i j hij hs
      have h0 := numLabels_mergeList_add_merges (X.move i (X.l j)).l S
      have h : numLabels (X.move i (X.l j)).l ≤ numLabels X.l ∧
          merges (X.merge (X.l e.1.1) (X.l e.1.2)).l S ≤ merges (X.move i (X.l j)).l S := by
        simp only [SLab.move] at h0 ⊢
        rcases move_cases S hij hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have h1 : (numLabels (X.move i (X.l j)).l : ℝ) ≤ numLabels X.l := by exact_mod_cast h.1
      have h2 : (merges (X.merge (X.l e.1.1) (X.l e.1.2)).l S : ℝ) ≤ merges (X.move i (X.l j)).l S := by
        exact_mod_cast h.2
      linarith [mul_le_mul_of_nonneg_left h2 hγ0]
    have hkI := key e.1.1 e.1.2 hab (by intro s t; simp only [SLab.merge]; grind)
    have hkJ := key e.1.2 e.1.1 (Ne.symm hab) (by intro s t; simp only [SLab.merge]; grind)
    have hd : (merges X.l (e :: S) : ℝ) = merges (X.merge (X.l e.1.1) (X.l e.1.2)).l S + 1 := by
      exact_mod_cast (by omega : merges X.l (e :: S) = merges (X.merge (X.l e.1.1) (X.l e.1.2)).l S + 1)
    have hm : (numLabels (X.merge (X.l e.1.1) (X.l e.1.2)).l : ℝ) = numLabels X.l - 1 := by
      rw [← hpm]
      push_cast
      ring
    replace hI := hI.trans (mul_le_mul_of_nonneg_right hkI hhI)
    replace hJ := hJ.trans (mul_le_mul_of_nonneg_right hkJ hhJ)
    rw [hm] at hM
    rw [hd]
    generalize val q σ (S ++ R) (X.merge (X.l e.1.1) (X.l e.1.2)) = A at *
    generalize val q σ (S ++ R) (X.move e.1.1 (X.l e.1.2)) = b₁ at *
    generalize val q σ (S ++ R) (X.move e.1.2 (X.l e.1.1)) = b₂ at *
    generalize (merges (X.merge (X.l e.1.1) (X.l e.1.2)).l S : ℝ) = d at *
    have e1 := mul_le_mul_of_nonneg_left hM (show 0 ≤ (1 - eta q) / 2 by linarith)
    have e2 := mul_le_mul_of_nonneg_left hI (show 0 ≤ eta q / 2 by linarith)
    have e3 := mul_le_mul_of_nonneg_left hJ (show 0 ≤ eta q / 2 by linarith)
    have e4 := mul_le_mul_of_nonneg_left (add_le_add hIM hJM) (mul_nonneg hγ0 (show 0 ≤ eta q / 2 by linarith))
    have e5 := congrArg (fun z => z * A / 2) hγη
    beta_reduce at e5
    linarith

/-! ## One period -/

private theorem mergeList_coarser {l l' : Fin n → Fin n} (h : Coarser l l') (S : List (Edge n)) :
    Coarser (mergeList S l) (mergeList S l') := by
  induction S generalizing l l' with
  | nil => exact h
  | cons e S ih => exact ih (coarser_step h e.1.1 e.1.2)

/-- Gates whose ends have labels in `A` change no label outside `A`, and none in `A` to one outside `A`. -/
private theorem mergeList_off (A : Finset (Fin n)) (W : List (Edge n)) (l : Fin n → Fin n)
    (h : ∀ e ∈ W, l e.1.1 ∈ A ∧ l e.1.2 ∈ A) (x : Fin n) :
    (l x ∉ A → mergeList W l x = l x) ∧ (l x ∈ A → mergeList W l x ∈ A) := by
  induction W generalizing l with
  | nil => exact ⟨fun _ => rfl, id⟩
  | cons e W ih =>
    have he := h e List.mem_cons_self
    have hstep : ∀ y, l y ∈ A → (if l y = l e.1.1 then l e.1.2 else l y) ∈ A := fun y hy => by
      split_ifs
      exacts [he.2, hy]
    have := ih (fun i => if l i = l e.1.1 then l e.1.2 else l i) fun e' he' =>
      ⟨hstep _ (h e' (List.mem_cons_of_mem _ he')).1, hstep _ (h e' (List.mem_cons_of_mem _ he')).2⟩
    refine ⟨fun hx => ?_, fun hx => this.2 (hstep x hx)⟩
    have hne : l x ≠ l e.1.1 := fun h' => hx (h' ▸ he.1)
    simp only [hne, ite_false] at this
    exact this.1 hx

/-- Gates inside `Q` do not merge the labels that do not occur on `Q`. -/
private theorem numLabels_mergeList_ge {Q : Finset (Fin n)} (hQ : Q.Nonempty) {W : List (Edge n)}
    (hW : ∀ e ∈ W, e.1.1 ∈ Q ∧ e.1.2 ∈ Q) (l : Fin n → Fin n) :
    numLabels l + 1 ≤ numLabels (mergeList W l) + (Q.image l).card := by
  obtain ⟨z, hz⟩ := hQ
  have h := mergeList_off (Q.image l) W l fun e he =>
    ⟨mem_image_of_mem l (hW e he).1, mem_image_of_mem l (hW e he).2⟩
  have h1 : insert (mergeList W l z) (univ.image l \ Q.image l) ⊆ univ.image (mergeList W l) := by
    refine insert_subset (mem_image_of_mem _ (mem_univ z)) fun c hc => ?_
    obtain ⟨hc, hcQ⟩ := mem_sdiff.1 hc
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    exact mem_image.2 ⟨x, mem_univ x, (h x).1 hcQ⟩
  have h2 := card_le_card h1
  rw [card_insert_of_notMem fun hc => (mem_sdiff.1 hc).2 ((h z).2 (mem_image_of_mem l hz)),
    card_sdiff_of_subset (image_subset_image (subset_univ Q))] at h2
  unfold numLabels
  omega

/-- If `l` refines `M` and `M` is constant on `Q'`, then `l` has a label off `Q'` for every other part of `M`. -/
private theorem card_image_add_le {Q' : Finset (Fin n)} (hne : Q'.Nonempty) {l M : Fin n → Fin n} (h : Coarser l M)
    (hM : ∀ x ∈ Q', ∀ y ∈ Q', M x = M y) : (Q'.image l).card + numLabels M ≤ numLabels l + 1 := by
  obtain ⟨z, hz⟩ := hne
  have : Nonempty (Fin n) := ⟨z⟩
  obtain ⟨φ, hφ⟩ := (Function.factorsThrough_iff (f := l) M).1 h
  have h1 : (univ.image M).erase (M z) ⊆ (univ.image l \ Q'.image l).image φ := by
    intro c hc
    obtain ⟨hcz, hc⟩ := mem_erase.1 hc
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    refine mem_image.2 ⟨l x, mem_sdiff.2 ⟨mem_image_of_mem l (mem_univ x), fun hx => hcz ?_⟩, (congrFun hφ x).symm⟩
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    exact (h x y hyx.symm).trans (hM y hy z hz)
  have h2 := (card_le_card h1).trans card_image_le
  rw [card_erase_of_mem (mem_image_of_mem M (mem_univ z)),
    card_sdiff_of_subset (image_subset_image (subset_univ Q'))] at h2
  have h3 := card_le_card (image_subset_image (f := l) (subset_univ Q'))
  unfold numLabels
  omega

theorem period_le {q : ℝ} (hq : 1 < q) {Q Q' : Finset (Fin n)} (hne : Q'.Nonempty) (hsub : Q' ⊆ Q)
    {W : List (Edge n)} (hW : ∀ e ∈ W, e.1.1 ∈ Q ∧ e.1.2 ∈ Q)
    (hconn : ∀ f : Fin n → Fin n, (∀ e ∈ W, f e.1.1 = f e.1.2) → ∀ x ∈ Q', ∀ y ∈ Q', f x = f y)
    (σ : Config n) (R : List (Edge n)) (X : SLab n) :
    tilt q (fun Y => ((cnt Q' Y : ℝ) - 1) * val q σ R Y) W X ≤
      (1 - pPrime q) * ((cnt Q X : ℝ) - 1) * val q σ (W ++ R) X := by
  set M := mergeList W X.l with hMdef
  have hM : ∀ x ∈ Q', ∀ y ∈ Q', M x = M y := by
    obtain ⟨φ, h1, h2⟩ := mergeList_eq_comp W X.l
    refine hconn M fun e he => ?_
    rw [hMdef, h1, h1, h2 e he]
  have hmono : tilt q (fun Y => ((cnt Q' Y : ℝ) - 1) * val q σ R Y) W X ≤
      tilt q (fun Y => (numLabels Y.l : ℝ) * val q σ R Y + -(numLabels M : ℝ) * val q σ R Y) W X := by
    refine tilt_mono_inv hq (fun S Y => Coarser (mergeList S Y.l) M) ?_ ?_ ?_ W X fun _ _ => id
    · intro e S Y hY hab
      rwa [mergeList_cons_same hab] at hY
    · intro e S Y hY hab
      have htrans : ∀ l : Fin n → Fin n, Coarser l (Y.merge (Y.l e.1.1) (Y.l e.1.2)).l →
          Coarser (mergeList S l) M := fun l hl x y hxy => hY x y (mergeList_coarser hl S x y hxy)
      refine ⟨hY, htrans _ fun s t hst => ?_, htrans _ fun s t hst => ?_⟩ <;>
        simp only [SLab.move, SLab.merge, Function.update_apply] at hst ⊢ <;> grind
    · intro Y hY
      have h1 : ((cnt Q' Y : ℝ)) + numLabels M ≤ numLabels Y.l + 1 := by
        exact_mod_cast card_image_add_le hne hY hM
      linarith [mul_le_mul_of_nonneg_right (show (cnt Q' Y : ℝ) - 1 ≤ numLabels Y.l + -(numLabels M : ℝ) by linarith)
        (val_nonneg hq σ R Y)]
  rw [tilt_add, tilt_const_mul] at hmono
  have hval : tilt q (fun Y => val q σ R Y) W X = val q σ (W ++ R) X := (val_append hq σ W R X).symm
  rw [hval] at hmono
  have h1 := tilt_numLabels_le hq σ W R X
  have h2 : (numLabels M : ℝ) + merges X.l W = numLabels X.l := by
    exact_mod_cast numLabels_mergeList_add_merges X.l W
  have h3 : (numLabels X.l : ℝ) + 1 ≤ numLabels M + cnt Q X := by
    exact_mod_cast numLabels_mergeList_ge (hne.mono hsub) hW X.l
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show (merges X.l W : ℝ) ≤ cnt Q X - 1 by linarith) (sub_nonneg.2 (pPrime_le_one hq)))
    (val_nonneg hq σ (W ++ R) X)
  rw [← h2] at h1
  linarith

theorem periods_le {q : ℝ} (hq : 1 < q) (Q : ℕ → Finset (Fin n)) (W : ℕ → List (Edge n)) (w : ℕ)
    (hne : (Q w).Nonempty) (hsub : ∀ j < w, Q (j + 1) ⊆ Q j) (hW : ∀ j < w, ∀ e ∈ W j, e.1.1 ∈ Q j ∧ e.1.2 ∈ Q j)
    (hconn : ∀ j < w, ∀ f : Fin n → Fin n, (∀ e ∈ W j, f e.1.1 = f e.1.2) →
      ∀ x ∈ Q (j + 1), ∀ y ∈ Q (j + 1), f x = f y)
    (σ : Config n) (R : List (Edge n)) (X : SLab n) :
    tilt q (fun Y => ((cnt (Q w) Y : ℝ) - 1) * val q σ R Y) ((List.range w).flatMap W) X ≤
      (1 - pPrime q) ^ w * (Q 0).card * val q σ ((List.range w).flatMap W ++ R) X := by
  induction w generalizing R with
  | zero =>
    have h : (cnt (Q 0) X : ℝ) ≤ (Q 0).card := by exact_mod_cast card_image_le
    simp only [List.range_zero, List.flatMap_nil, tilt, List.nil_append, pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (val_nonneg hq σ R X)
  | succ w ih =>
    have ih := ih (hne.mono (hsub w w.lt_succ_self)) (fun j hj => hsub j (hj.trans w.lt_succ_self))
      (fun j hj => hW j (hj.trans w.lt_succ_self)) (fun j hj => hconn j (hj.trans w.lt_succ_self)) (W w ++ R)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, tilt_append, List.append_assoc]
    refine (tilt_mono hq _ X fun Y _ => (period_le hq hne (hsub w w.lt_succ_self) (hW w w.lt_succ_self)
      (hconn w w.lt_succ_self) σ R Y).trans_eq (mul_assoc _ _ _)).trans ?_
    rw [tilt_const_mul]
    refine (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (pPrime_le_one hq))).trans_eq ?_
    ring

end StrongDesign.GridWeak

end
