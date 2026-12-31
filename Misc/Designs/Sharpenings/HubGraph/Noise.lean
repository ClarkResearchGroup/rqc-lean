import Misc.Designs.Sharpenings.HubGraph.PolicyTools

/-!
# Opposite directions: isolated gates at the end of the list

**`noiseEnough : NoiseEnough`** and **`untouchedDecay : UntouchedDecay`**.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

/-! ## Sums over the edges -/

private theorem polMean_step (v : Policy N) (s k : ℕ) (U : Finset (Fin N)) (f : List (Edge N) → ℝ) :
    polMean v s (k + 1) U f = ∑ e, v (s + k) U e * polMean v s k (del U e) fun S => f (e :: S) := rfl

private theorem sum_edge_eq (f : Fin N → Fin N → ℝ) (h : ∀ i, f i i = 0) :
    ∑ e : Edge N, f e.1.1 e.1.2 = ∑ i, ∑ j, f i j := by
  rw [← Fintype.sum_prod_type', ← sum_subtype (univ.filter fun e : Fin N × Fin N => e.1 ≠ e.2) (by simp)
    (fun e : Fin N × Fin N => f e.1 e.2), sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e.1 = e.2
  · simp [he, h]
  · simp [he]

private theorem sum_edge_le (f : Fin N → Fin N → ℝ) (h : ∀ i j, 0 ≤ f i j) :
    ∑ e : Edge N, f e.1.1 e.1.2 ≤ ∑ i, ∑ j, f i j := by
  have h2 : (∑ e : Edge N, if e.1.1 = e.1.2 then (0 : ℝ) else f e.1.1 e.1.2) =
      ∑ i, ∑ j, if i = j then (0 : ℝ) else f i j :=
    sum_edge_eq (fun i j => if i = j then (0 : ℝ) else f i j) fun i => ite_eq_left rfl
  have h3 : ∑ e : Edge N, f e.1.1 e.1.2 = ∑ e : Edge N, if e.1.1 = e.1.2 then (0 : ℝ) else f e.1.1 e.1.2 :=
    sum_congr rfl fun e _ => (ite_eq_right e.2).symm
  refine (h3.trans h2).trans_le (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    exact h i j
  · rw [ite_eq_right hij]

private theorem sum_left (x : Fin N) (g : Fin N → ℝ) : (∑ i : Fin N, ∑ j : Fin N, if i = x then g j else 0) = ∑ j, g j := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [sum_ite_eq' univ x, ite_eq_left (mem_univ x)]

private theorem sum_right (x : Fin N) (g : Fin N → ℝ) : (∑ i : Fin N, ∑ j : Fin N, if j = x then g i else 0) = ∑ i, g i :=
  sum_congr rfl fun i _ => by rw [sum_ite_eq' univ x, ite_eq_left (mem_univ x)]

private theorem card_eq_sum {ι : Type*} [Fintype ι] (F : Finset ι) (f : ι → ℝ) (h1 : ∀ i ∈ F, f i = 1)
    (h0 : ∀ i, i ∉ F → f i = 0) : (F.card : ℝ) = ∑ i, f i := by
  have h2 : ∑ i ∈ F, f i = ∑ i, f i := sum_subset (subset_univ F) fun i _ hi => h0 i hi
  have h3 : ∑ i ∈ F, f i = (F.card : ℝ) := by
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  exact h3.symm.trans h2

/-- The indicator of a set of sites. -/
private def ind (X : Finset (Fin N)) (x : Fin N) : ℝ := if x ∈ X then 1 else 0

private theorem ind_of_mem {X : Finset (Fin N)} {x : Fin N} (h : x ∈ X) : ind X x = 1 := ite_eq_left h

private theorem ind_of_notMem {X : Finset (Fin N)} {x : Fin N} (h : x ∉ X) : ind X x = 0 := ite_eq_right h

private theorem ind_nonneg (X : Finset (Fin N)) (x : Fin N) : 0 ≤ ind X x := by
  by_cases h : x ∈ X
  · rw [ind_of_mem h]
    exact zero_le_one
  · rw [ind_of_notMem h]

private theorem sum_ind (X : Finset (Fin N)) : ∑ x, ind X x = X.card :=
  (card_eq_sum X (ind X) (fun _ h => ind_of_mem h) fun _ h => ind_of_notMem h).symm

/-! ## The number of untouched sites -/

/-- A policy that is not stopped hits every site with probability at least `1/N`. -/
private theorem le_siteRate {c C ε : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} {v : Policy N} (hε1 : ε ≤ 1 / 4)
    (hN : 1 ≤ N) (hw : GoodWeight c C (1 / 4) 0 blk w) (h : IsPolicy ε w v) {t : ℕ} {U : Finset (Fin N)}
    (hc : (U.card : ℝ) ≤ ε * (t + 1)) (x : Fin N) : 1 / (N : ℝ) ≤ siteRate (v t U) x := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (1 - ε) * siteRate w x ≤ siteRate (v t U) x := by
    unfold siteRate
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    by_cases he : Ends x e
    · rw [ite_eq_left he, ite_eq_left he]
      exact h.lower t U e hc
    · rw [ite_eq_right he, ite_eq_right he, mul_zero]
  have h3 := hw.rate_ge x
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / N := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    positivity
  have h4 : (2 : ℝ) / N = 2 * y := by
    rw [hy]
    ring
  rw [h4] at h3
  rw [← hy]
  have h5 : 0 ≤ siteRate w x := by linarith only [h3, hy0]
  have h6 := mul_le_mul_of_nonneg_right hε1 h5
  linarith only [h2, h3, h6, hy0]

/-- **The number of untouched sites decays.** -/
theorem untouchedDecay : UntouchedDecay := by
  intro N m c C ε blk w v hε hε1 hN hw h s k U β
  have _ := hε
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- one site
  have hsite : ∀ (k : ℕ) (U : Finset (Fin N)) (x : Fin N),
      polMean v s k U (fun S => ind (Cover.rest U S) x) ≤ ind U x * Real.exp (-(k / N)) := by
    intro k
    induction k with
    | zero =>
      intro U x
      have h2 : polMean v s 0 U (fun S => ind (Cover.rest U S) x) = ind U x := rfl
      rw [h2, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    | succ k ih =>
      intro U x
      obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-((k : ℝ) / N)) := ⟨_, rfl⟩
      have hE0 : 0 ≤ E := by
        rw [hE]
        exact (Real.exp_pos _).le
      have hv := h.nonneg (s + k) U
      have hstep : ∀ e, polMean v s k (del U e) (fun S => ind (Cover.rest U (e :: S)) x) ≤ ind (del U e) x * E := by
        intro e
        rw [hE]
        exact ih (del U e) x
      have h2 : polMean v s (k + 1) U (fun S => ind (Cover.rest U S) x) ≤
          ∑ e, v (s + k) U e * (ind (del U e) x * E) := by
        rw [polMean_step]
        exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hstep e) (hv e)
      refine h2.trans ?_
      by_cases hx : x ∈ U
      · rw [ind_of_mem hx, one_mul]
        by_cases hc : (U.card : ℝ) ≤ ε * (((s + k : ℕ) : ℝ) + 1)
        · have h3 : ∑ e, v (s + k) U e * (ind (del U e) x * E) =
              (∑ e, v (s + k) U e - siteRate (v (s + k) U) x) * E := by
            unfold siteRate
            rw [← sum_sub_distrib, sum_mul]
            refine sum_congr rfl fun e _ => ?_
            by_cases he : Ends x e
            · rw [ite_eq_left he, ind_of_notMem fun h4 => (mem_del.1 h4).2 he]
              ring
            · rw [ite_eq_right he, ind_of_mem (mem_del.2 ⟨hx, he⟩)]
              ring
          have h4 := le_siteRate hε1 hN hw h hc x
          have h5 := h.sum_le (s + k) U
          have h6 : 1 - 1 / (N : ℝ) ≤ Real.exp (-(1 / N)) := Real.one_sub_le_exp_neg _
          have h7 : Real.exp (-(((k + 1 : ℕ) : ℝ) / N)) = Real.exp (-(1 / N)) * E := by
            rw [hE, ← Real.exp_add]
            congr 1
            rw [Nat.cast_add, Nat.cast_one]
            ring
          rw [h3, h7]
          exact mul_le_mul_of_nonneg_right (by linarith only [h4, h5, h6]) hE0
        · rw [sum_eq_zero fun e _ => by rw [h.stop (s + k) U e (not_le.1 hc), zero_mul]]
          exact (Real.exp_pos _).le
      · rw [ind_of_notMem hx, zero_mul]
        refine le_of_eq (sum_eq_zero fun e _ => ?_)
        rw [ind_of_notMem fun h4 => hx (mem_del.1 h4).1, zero_mul, mul_zero]
  have h2 : (fun S : List (Edge N) => ((Cover.rest U S ∩ β).card : ℝ)) = fun S => ∑ x ∈ β, ind (Cover.rest U S) x := by
    funext S
    unfold ind
    rw [sum_boole, filter_mem_eq_inter, inter_comm]
  rw [h2, polMean_sum]
  calc ∑ x ∈ β, polMean v s k U (fun S => ind (Cover.rest U S) x)
      ≤ ∑ _x ∈ β, Real.exp (-(k / N)) := by
        refine sum_le_sum fun x _ => (hsite k U x).trans ?_
        refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
        by_cases hx : x ∈ U
        · rw [ind_of_mem hx]
        · rw [ind_of_notMem hx]
          exact zero_le_one
    _ = β.card * Real.exp (-(k / N)) := by
        rw [sum_const, nsmul_eq_mul]

open Classical in
/-- The number of the gates of the list with first end in `β`, second end in `A`, and no end in `U`. -/
def countHits (A β U : Finset (Fin N)) (S : List (Edge N)) : ℕ :=
  (S.filter fun e => e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U ∧ e.1.2 ∉ U).length

open Classical in
/-- The number of the pairs of positions `i ≠ j` where the gate `i` is counted in `countHits` and the gate `j` shares a site
with it. -/
def countClashes (A β U : Finset (Fin N)) (S : List (Edge N)) : ℕ :=
  (univ.filter fun p : Fin S.length × Fin S.length => p.1 ≠ p.2 ∧
    ((S.get p.1).1.1 ∈ β ∧ (S.get p.1).1.2 ∈ A ∧ (S.get p.1).1.1 ∉ U ∧ (S.get p.1).1.2 ∉ U) ∧
    (Ends (S.get p.1).1.1 (S.get p.2) ∨ Ends (S.get p.1).1.2 (S.get p.2))).card

/-! ## Hits and clashes as sums over the positions -/

/-- The indicator of the edges that are counted in `countHits`. -/
private def hitInd (A β U : Finset (Fin N)) (e : Edge N) : ℝ :=
  if e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U ∧ e.1.2 ∉ U then 1 else 0

private theorem hitInd_nonneg (A β U : Finset (Fin N)) (e : Edge N) : 0 ≤ hitInd A β U e := by
  unfold hitInd
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- The indicator of the edges `f` that share a site with `e`. -/
private def shareInd (e f : Edge N) : ℝ := if Ends e.1.1 f ∨ Ends e.1.2 f then 1 else 0

private theorem shareInd_nonneg (e f : Edge N) : 0 ≤ shareInd e f := by
  unfold shareInd
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem countHits_cons (A β U : Finset (Fin N)) (e : Edge N) (S : List (Edge N)) :
    (countHits A β U (e :: S) : ℝ) = hitInd A β U e + countHits A β U S := by
  by_cases h : e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U ∧ e.1.2 ∉ U
  · have h2 : countHits A β U (e :: S) = countHits A β U S + 1 := by
      unfold countHits
      rw [List.filter_cons_of_pos (by simpa using h), List.length_cons]
    have h3 : hitInd A β U e = 1 := ite_eq_left h
    rw [h2, h3, Nat.cast_add, Nat.cast_one, add_comm]
  · have h2 : countHits A β U (e :: S) = countHits A β U S := by
      unfold countHits
      rw [List.filter_cons_of_neg (by simpa using h)]
    have h3 : hitInd A β U e = 0 := ite_eq_right h
    rw [h2, h3, zero_add]

private theorem sum_get_cons (F : Edge N → ℝ) (e : Edge N) (S : List (Edge N)) :
    ∑ i : Fin (e :: S).length, F ((e :: S).get i) = F e + ∑ i : Fin S.length, F (S.get i) :=
  Fin.sum_univ_succ fun i : Fin (S.length + 1) => F ((e :: S).get i)

private theorem countHits_eq_sum (A β U : Finset (Fin N)) (S : List (Edge N)) :
    (countHits A β U S : ℝ) = ∑ i : Fin S.length, hitInd A β U (S.get i) := by
  induction S with
  | nil =>
    have h2 : countHits A β U ([] : List (Edge N)) = 0 := rfl
    have h3 : ∑ i : Fin ([] : List (Edge N)).length, hitInd A β U (([] : List (Edge N)).get i) = 0 :=
      Fin.sum_univ_zero fun i : Fin 0 => hitInd A β U (([] : List (Edge N)).get i)
    rw [h2, h3, Nat.cast_zero]
  | cons e S ih => rw [countHits_cons, ih, sum_get_cons]

/-- The sum over the pairs of different positions. -/
private def offSum (H : Edge N → Edge N → ℝ) (S : List (Edge N)) : ℝ :=
  ∑ i : Fin S.length, ∑ j : Fin S.length, if i = j then 0 else H (S.get i) (S.get j)

private theorem offSum_cons (H : Edge N → Edge N → ℝ) (e : Edge N) (S : List (Edge N)) :
    offSum H (e :: S) = ∑ j : Fin S.length, H e (S.get j) + ∑ i : Fin S.length, H (S.get i) e + offSum H S := by
  have h1 : ∀ i : Fin (S.length + 1),
      (∑ j : Fin (S.length + 1), if i = j then (0 : ℝ) else H ((e :: S).get i) ((e :: S).get j)) =
        (if i = 0 then (0 : ℝ) else H ((e :: S).get i) e) +
          ∑ j : Fin S.length, if i = j.succ then (0 : ℝ) else H ((e :: S).get i) (S.get j) := fun i =>
    Fin.sum_univ_succ fun j : Fin (S.length + 1) => if i = j then (0 : ℝ) else H ((e :: S).get i) ((e :: S).get j)
  have h2 : offSum H (e :: S) = ∑ i : Fin (S.length + 1), ((if i = 0 then (0 : ℝ) else H ((e :: S).get i) e) +
      ∑ j : Fin S.length, if i = j.succ then (0 : ℝ) else H ((e :: S).get i) (S.get j)) :=
    sum_congr rfl fun i _ => h1 i
  have h3 : (∑ i : Fin (S.length + 1), ((if i = 0 then (0 : ℝ) else H ((e :: S).get i) e) +
      ∑ j : Fin S.length, if i = j.succ then (0 : ℝ) else H ((e :: S).get i) (S.get j))) =
        ((if (0 : Fin (S.length + 1)) = 0 then (0 : ℝ) else H e e) +
          ∑ j : Fin S.length, if (0 : Fin (S.length + 1)) = j.succ then (0 : ℝ) else H e (S.get j)) +
        ∑ i : Fin S.length, ((if i.succ = 0 then (0 : ℝ) else H (S.get i) e) +
          ∑ j : Fin S.length, if i.succ = j.succ then (0 : ℝ) else H (S.get i) (S.get j)) :=
    Fin.sum_univ_succ fun i : Fin (S.length + 1) => (if i = 0 then (0 : ℝ) else H ((e :: S).get i) e) +
      ∑ j : Fin S.length, if i = j.succ then (0 : ℝ) else H ((e :: S).get i) (S.get j)
  have h4 : ((if (0 : Fin (S.length + 1)) = 0 then (0 : ℝ) else H e e) +
      ∑ j : Fin S.length, if (0 : Fin (S.length + 1)) = j.succ then (0 : ℝ) else H e (S.get j)) =
        ∑ j : Fin S.length, H e (S.get j) := by
    have h5 : (if (0 : Fin (S.length + 1)) = 0 then (0 : ℝ) else H e e) = 0 := ite_eq_left rfl
    rw [h5, zero_add]
    exact sum_congr rfl fun j _ => ite_eq_right (Fin.succ_ne_zero j).symm
  have h6 : ∀ i j : Fin S.length, (if i.succ = j.succ then (0 : ℝ) else H (S.get i) (S.get j)) =
      if i = j then (0 : ℝ) else H (S.get i) (S.get j) := by
    intro i j
    by_cases h : i = j
    · have h7 : i.succ = j.succ := congrArg Fin.succ h
      rw [ite_eq_left h, ite_eq_left h7]
    · have h7 : ¬ i.succ = j.succ := fun h8 => h (Fin.succ_injective _ h8)
      rw [ite_eq_right h, ite_eq_right h7]
  have h7 : (∑ i : Fin S.length, ((if i.succ = 0 then (0 : ℝ) else H (S.get i) e) +
      ∑ j : Fin S.length, if i.succ = j.succ then (0 : ℝ) else H (S.get i) (S.get j))) =
        ∑ i : Fin S.length, H (S.get i) e + offSum H S := by
    unfold offSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h8 : (if i.succ = 0 then (0 : ℝ) else H (S.get i) e) = H (S.get i) e := ite_eq_right (Fin.succ_ne_zero i)
    rw [h8]
    exact congrArg (fun x => H (S.get i) e + x) (sum_congr rfl fun j _ => h6 i j)
  rw [h2, h3, h4, h7, add_assoc]

private theorem countClashes_eq_sum (A β U : Finset (Fin N)) (S : List (Edge N)) :
    (countClashes A β U S : ℝ) = offSum (fun e f => hitInd A β U e * shareInd e f) S := by
  have h1 : offSum (fun e f => hitInd A β U e * shareInd e f) S =
      ∑ p : Fin S.length × Fin S.length,
        if p.1 = p.2 then (0 : ℝ) else hitInd A β U (S.get p.1) * shareInd (S.get p.1) (S.get p.2) :=
    (Fintype.sum_prod_type fun p : Fin S.length × Fin S.length =>
      if p.1 = p.2 then (0 : ℝ) else hitInd A β U (S.get p.1) * shareInd (S.get p.1) (S.get p.2)).symm
  rw [h1]
  unfold countClashes
  refine card_eq_sum _ _ (fun p hp => ?_) fun p hp => ?_
  · obtain ⟨h2, h3, h4⟩ := (mem_filter.1 hp).2
    have h5 : hitInd A β U (S.get p.1) = 1 := ite_eq_left h3
    have h6 : shareInd (S.get p.1) (S.get p.2) = 1 := ite_eq_left h4
    rw [ite_eq_right h2, h5, h6, mul_one]
  · by_cases h2 : p.1 = p.2
    · exact ite_eq_left h2
    · rw [ite_eq_right h2]
      by_cases h3 : (S.get p.1).1.1 ∈ β ∧ (S.get p.1).1.2 ∈ A ∧ (S.get p.1).1.1 ∉ U ∧ (S.get p.1).1.2 ∉ U
      · have h4 : ¬ (Ends (S.get p.1).1.1 (S.get p.2) ∨ Ends (S.get p.1).1.2 (S.get p.2)) := fun h4 =>
          hp (mem_filter.2 ⟨mem_univ p, h2, h3, h4⟩)
        have h5 : shareInd (S.get p.1) (S.get p.2) = 0 := ite_eq_right h4
        rw [h5, mul_zero]
      · have h5 : hitInd A β U (S.get p.1) = 0 := ite_eq_right h3
        rw [h5, zero_mul]

/-- A counted gate without a clash is in `noiseSet`. -/
theorem countHits_le (A β U : Finset (Fin N)) (S : List (Edge N)) :
    countHits A β U S ≤ (noiseSet S A β).card + countClashes A β U S := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : Finset (Fin S.length), ∀ i, i ∈ X ↔
      ((S.get i).1.1 ∈ β ∧ (S.get i).1.2 ∈ A ∧ (S.get i).1.1 ∉ U ∧ (S.get i).1.2 ∉ U) :=
    ⟨univ.filter fun i => (S.get i).1.1 ∈ β ∧ (S.get i).1.2 ∈ A ∧ (S.get i).1.1 ∉ U ∧ (S.get i).1.2 ∉ U,
      fun i => ⟨fun hi => (mem_filter.1 hi).2, fun hi => mem_filter.2 ⟨mem_univ i, hi⟩⟩⟩
  have h1 : (X.card : ℝ) = countHits A β U S := by
    rw [countHits_eq_sum]
    exact card_eq_sum X _ (fun i hi => ite_eq_left ((hX i).1 hi)) fun i hi => ite_eq_right fun h => hi ((hX i).2 h)
  have h2 : X.card = countHits A β U S := by exact_mod_cast h1
  obtain ⟨Y, hY1, hY2⟩ : ∃ Y : Finset (Fin S.length × Fin S.length), Y.card = countClashes A β U S ∧
      ∀ i j, i ≠ j → ((S.get i).1.1 ∈ β ∧ (S.get i).1.2 ∈ A ∧ (S.get i).1.1 ∉ U ∧ (S.get i).1.2 ∉ U) →
        (Ends (S.get i).1.1 (S.get j) ∨ Ends (S.get i).1.2 (S.get j)) → (i, j) ∈ Y :=
    ⟨_, rfl, fun i j h3 h4 h5 => mem_filter.2 ⟨mem_univ _, h3, h4, h5⟩⟩
  rw [← h2, ← hY1]
  have h3 : X ⊆ noiseSet S A β ∪ Y.image Prod.fst := by
    intro i hi
    have hh := (hX i).1 hi
    by_cases hc : ∀ j, j ≠ i → ¬ Ends (S.get i).1.1 (S.get j) ∧ ¬ Ends (S.get i).1.2 (S.get j)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ i, hc, hh.1, Or.inr hh.2.1⟩)
    · obtain ⟨j, hj⟩ := not_forall.1 hc
      have hj1 : j ≠ i := fun h => hj fun h4 => absurd h h4
      have hj2 : Ends (S.get i).1.1 (S.get j) ∨ Ends (S.get i).1.2 (S.get j) := by
        by_contra h4
        exact hj fun _ => ⟨fun h5 => h4 (Or.inl h5), fun h5 => h4 (Or.inr h5)⟩
      exact mem_union_right _ (mem_image.2 ⟨(i, j), hY2 i j (Ne.symm hj1) hh hj2, rfl⟩)
  exact (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-! ## The number of hits -/

/-- The mean of `exp (- number of hits)`, when every gate is a hit with probability at least `κ`. -/
theorem polMean_exp_hits_le {ε κ : ℝ} {w : Edge N → ℝ} {v : Policy N} (h : IsPolicy ε w v) (A β U₀ : Finset (Fin N))
    (hκ0 : 0 ≤ κ) (hκ : ∀ (t : ℕ) U, U ⊆ U₀ → (U.card : ℝ) ≤ ε * (t + 1) →
      κ ≤ ∑ e : Edge N, if e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U₀ ∧ e.1.2 ∉ U₀ then v t U e else 0)
    (s k : ℕ) (U : Finset (Fin N)) (hU : U ⊆ U₀) :
    polMean v s k U (fun S => Real.exp (-(countHits A β U₀ S : ℝ))) ≤ Real.exp (-(κ / 2 * k)) := by
  have _ := hκ0
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h2 := Real.add_one_le_exp (1 : ℝ)
    have h3 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [h3]
    linarith only [h2]
  have key : ∀ (k : ℕ) (U : Finset (Fin N)), U ⊆ U₀ →
      polMean v s k U (fun S => Real.exp (-(countHits A β U₀ S : ℝ))) ≤ Real.exp (-(κ / 2 * k)) := by
    intro k
    induction k with
    | zero =>
      intro U _
      have h2 : polMean v s 0 U (fun S => Real.exp (-(countHits A β U₀ S : ℝ))) =
          Real.exp (-((0 : ℕ) : ℝ)) := rfl
      rw [h2, Nat.cast_zero, mul_zero]
    | succ k ih =>
      intro U hU
      obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(κ / 2 * k)) := ⟨_, rfl⟩
      have hE0 : 0 ≤ E := by
        rw [hE]
        exact (Real.exp_pos _).le
      have hv := h.nonneg (s + k) U
      have hstep : ∀ e, polMean v s k (del U e) (fun S => Real.exp (-(countHits A β U₀ (e :: S) : ℝ))) ≤
          (1 - hitInd A β U₀ e / 2) * E := by
        intro e
        have h2 : (fun S : List (Edge N) => Real.exp (-(countHits A β U₀ (e :: S) : ℝ))) =
            fun S => Real.exp (-hitInd A β U₀ e) * Real.exp (-(countHits A β U₀ S : ℝ)) := by
          funext S
          rw [countHits_cons, neg_add, Real.exp_add]
        have h3 : Real.exp (-hitInd A β U₀ e) ≤ 1 - hitInd A β U₀ e / 2 := by
          by_cases he : e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U₀ ∧ e.1.2 ∉ U₀
          · have h4 : hitInd A β U₀ e = 1 := ite_eq_left he
            rw [h4]
            linarith only [hhalf]
          · have h4 : hitInd A β U₀ e = 0 := ite_eq_right he
            rw [h4, neg_zero, Real.exp_zero]
            norm_num
        have h4 := ih (del U e) ((del_subset U e).trans hU)
        rw [← hE] at h4
        rw [h2, polMean_const_mul]
        exact (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right h3 hE0)
      have h2 : polMean v s (k + 1) U (fun S => Real.exp (-(countHits A β U₀ S : ℝ))) ≤
          ∑ e, v (s + k) U e * ((1 - hitInd A β U₀ e / 2) * E) := by
        rw [polMean_step]
        exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hstep e) (hv e)
      refine h2.trans ?_
      by_cases hc : (U.card : ℝ) ≤ ε * (((s + k : ℕ) : ℝ) + 1)
      · have h3 := hκ (s + k) U hU hc
        have h4 : ∑ e, v (s + k) U e * ((1 - hitInd A β U₀ e / 2) * E) =
            (∑ e, v (s + k) U e - (∑ e : Edge N,
              if e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U₀ ∧ e.1.2 ∉ U₀ then v (s + k) U e else 0) / 2) * E := by
          rw [sum_div, ← sum_sub_distrib, sum_mul]
          refine sum_congr rfl fun e _ => ?_
          by_cases he : e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U₀ ∧ e.1.2 ∉ U₀
          · have h5 : hitInd A β U₀ e = 1 := ite_eq_left he
            rw [h5, ite_eq_left he]
            ring
          · have h5 : hitInd A β U₀ e = 0 := ite_eq_right he
            rw [h5, ite_eq_right he]
            ring
        have h5 := h.sum_le (s + k) U
        have h6 : 1 - κ / 2 ≤ Real.exp (-(κ / 2)) := Real.one_sub_le_exp_neg _
        have h7 : Real.exp (-(κ / 2 * ((k + 1 : ℕ) : ℝ))) = Real.exp (-(κ / 2)) * E := by
          rw [hE, ← Real.exp_add]
          congr 1
          rw [Nat.cast_add, Nat.cast_one]
          ring
        rw [h4, h7]
        exact mul_le_mul_of_nonneg_right (by linarith only [h3, h5, h6]) hE0
      · rw [sum_eq_zero fun e _ => by rw [h.stop (s + k) U e (not_le.1 hc), zero_mul]]
        exact (Real.exp_pos _).le
  exact key k U hU

/-! ## The number of clashes -/

/-- The mean number of the gates with a given property. -/
private theorem polMean_count_le {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e) (h1 : ∀ t U, ∑ e, v t U e ≤ 1)
    {F : Edge N → ℝ} (hF0 : ∀ e, 0 ≤ F e) {U₀ : Finset (Fin N)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ∀ t U, U ⊆ U₀ → ∑ e, v t U e * F e ≤ ρ) (s k : ℕ) :
    ∀ U, U ⊆ U₀ → polMean v s k U (fun S => ∑ i : Fin S.length, F (S.get i)) ≤ k * ρ := by
  induction k with
  | zero =>
    intro U _
    have h2 : polMean v s 0 U (fun S => ∑ i : Fin S.length, F (S.get i)) = 0 :=
      Fin.sum_univ_zero fun i : Fin 0 => F (([] : List (Edge N)).get i)
    rw [h2, Nat.cast_zero, zero_mul]
  | succ k ih =>
    intro U hU
    have hstep : ∀ e, polMean v s k (del U e) (fun S => ∑ i : Fin (e :: S).length, F ((e :: S).get i)) ≤
        F e + k * ρ := by
      intro e
      have h2 : (fun S : List (Edge N) => ∑ i : Fin (e :: S).length, F ((e :: S).get i)) =
          fun S => F e + ∑ i : Fin S.length, F (S.get i) := funext fun S => sum_get_cons F e S
      rw [h2, polMean_add v s k (del U e) (fun _ => F e)]
      exact add_le_add (polMean_le_const hv h1 s k _ (hF0 e) fun _ _ => le_rfl)
        (ih (del U e) ((del_subset U e).trans hU))
    have h2 : polMean v s (k + 1) U (fun S => ∑ i : Fin S.length, F (S.get i)) ≤
        ∑ e, v (s + k) U e * (F e + k * ρ) := by
      rw [polMean_step]
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hstep e) (hv _ _ e)
    have h3 : ∑ e, v (s + k) U e * (F e + k * ρ) = ∑ e, v (s + k) U e * F e + (∑ e, v (s + k) U e) * (k * ρ) := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => mul_add _ _ _
    have h4 := hF (s + k) U hU
    have h5 := mul_le_mul_of_nonneg_right (h1 (s + k) U) (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hρ)
    rw [h3] at h2
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h2, h4, h5]

/-- A site that is touched already is hit with probability `O(1/N)`, although its partner may be untouched. -/
private theorem siteRate_policy_le {ε W : ℝ} (hε1 : ε ≤ 1 / 4) {w : Edge N → ℝ} {v : Policy N}
    (hW : ∀ e, w e ≤ W) (hW0 : 0 ≤ W) (h : IsPolicy ε w v) (t : ℕ) (U : Finset (Fin N)) {x : Fin N} (hx : x ∉ U) :
    siteRate (v t U) x ≤ 4 * W * N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  by_cases hc : (U.card : ℝ) ≤ ε * (t + 1)
  · obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 2 * N / t := ⟨_, rfl⟩
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hz0 : 0 ≤ z := by
      rw [hz]
      positivity
    have hU4 : 4 * (U.card : ℝ) ≤ t + 1 := by
      have h2 : ε * ((t : ℝ) + 1) ≤ 1 / 4 * ((t : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hε1 (by linarith only [ht0])
      linarith only [hc, h2]
    have hUz : z * U.card ≤ N := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · rw [hz, ht, Nat.cast_zero, div_zero, zero_mul]
        exact hN0
      · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
        have h2 : (U.card : ℝ) ≤ t / 2 := by linarith only [hU4, ht1]
        have h3 := mul_le_mul_of_nonneg_left h2 hz0
        have h4 : z * ((t : ℝ) / 2) = N := by
          have h5 : z * t = 2 * N := by
            rw [hz]
            exact div_mul_cancel₀ _ (by linarith only [ht1] : (0 : ℝ) < t).ne'
          linarith only [h5]
        linarith only [h3, h4]
    -- one edge
    have hedge : ∀ e : Edge N, e.1.1 ∉ U ∨ e.1.2 ∉ U → v t U e ≤ W * (1 + z * (ind U e.1.1 + ind U e.1.2)) := by
      intro e he
      have i1 := ind_nonneg U e.1.1
      have i2 := ind_nonneg U e.1.2
      by_cases h2 : e.1.1 ∉ U ∧ e.1.2 ∉ U
      · have h3 := (h.upper_zero t U e h2.1 h2.2).trans (hW e)
        have h4 := mul_nonneg hW0 (mul_nonneg hz0 (add_nonneg i1 i2))
        linarith only [h3, h4]
      · have hmem : e.1.1 ∈ U ∨ e.1.2 ∈ U := by
          by_contra h3
          exact h2 ⟨fun h4 => h3 (Or.inl h4), fun h4 => h3 (Or.inr h4)⟩
        have h3 : 1 ≤ ind U e.1.1 + ind U e.1.2 := by
          rcases hmem with h4 | h4
          · rw [ind_of_mem h4]
            linarith only [i2]
          · rw [ind_of_mem h4]
            linarith only [i1]
        have ht : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with ht | ht
          · exfalso
            have h4 : 1 ≤ U.card := card_pos.2 (hmem.elim (fun h5 => ⟨_, h5⟩) fun h5 => ⟨_, h5⟩)
            have h5 : (1 : ℝ) ≤ U.card := by exact_mod_cast h4
            rw [ht, Nat.cast_zero] at hU4
            linarith only [hU4, h5]
          · exact ht
        have h4 := h.upper_one t U e ht he
        rw [← hz] at h4
        have h5 : w e * (1 + z) ≤ W * (1 + z) := mul_le_mul_of_nonneg_right (hW e) (by linarith only [hz0])
        have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hW0 hz0)
        linarith only [h4, h5, h6]
    obtain ⟨g, hg⟩ : ∃ g : Fin N → ℝ, g = fun y => W * (1 + z * ind U y) := ⟨_, rfl⟩
    have hg0 : ∀ y, 0 ≤ g y := by
      intro y
      rw [hg]
      exact mul_nonneg hW0 (add_nonneg zero_le_one (mul_nonneg hz0 (ind_nonneg U y)))
    have hsum : ∑ y, g y ≤ 2 * W * N := by
      have h2 : ∑ y, g y = W * (N + z * U.card) := by
        rw [hg, ← mul_sum, sum_add_distrib, ← mul_sum, sum_ind, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      have h3 := mul_le_mul_of_nonneg_left hUz hW0
      rw [h2]
      linarith only [h3]
    have h2 : siteRate (v t U) x ≤ ∑ e : Edge N, ((if e.1.1 = x then g e.1.2 else 0) + if e.1.2 = x then g e.1.1 else 0) := by
      unfold siteRate
      refine sum_le_sum fun e _ => ?_
      by_cases h3 : e.1.1 = x
      · have h4 : ¬ e.1.2 = x := fun h4 => e.2 (h3.trans h4.symm)
        have h5 : e.1.1 ∉ U := by
          rw [h3]
          exact hx
        have h6 := hedge e (Or.inl h5)
        rw [ind_of_notMem h5, zero_add] at h6
        have h7 : (if Ends x e then v t U e else 0) = v t U e := ite_eq_left (Or.inl h3)
        rw [h7, ite_eq_left h3, ite_eq_right h4, add_zero, hg]
        exact h6
      · by_cases h4 : e.1.2 = x
        · have h5 : e.1.2 ∉ U := by
            rw [h4]
            exact hx
          have h6 := hedge e (Or.inr h5)
          rw [ind_of_notMem h5, add_zero] at h6
          have h7 : (if Ends x e then v t U e else 0) = v t U e := ite_eq_left (Or.inr h4)
          rw [h7, ite_eq_right h3, ite_eq_left h4, zero_add, hg]
          exact h6
        · have h7 : (if Ends x e then v t U e else 0) = 0 := ite_eq_right fun h8 => h8.elim h3 h4
          rw [h7, ite_eq_right h3, ite_eq_right h4, add_zero]
    have h3 := sum_edge_le (fun a b : Fin N => (if a = x then g b else 0) + if b = x then g a else 0) (by
      intro a b
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact hg0 b
        · exact le_rfl
      · split_ifs
        · exact hg0 a
        · exact le_rfl)
    have h4 : (∑ a : Fin N, ∑ b : Fin N, ((if a = x then g b else 0) + if b = x then g a else 0)) =
        ∑ y, g y + ∑ y, g y := by
      simp only [sum_add_distrib]
      rw [sum_left, sum_right]
    have h5 := h2.trans (h3.trans_eq h4)
    linarith only [h5, hsum]
  · have h2 : siteRate (v t U) x = 0 := by
      unfold siteRate
      refine sum_eq_zero fun e _ => ?_
      split_ifs
      · exact h.stop t U e (not_le.1 hc)
      · rfl
    rw [h2]
    positivity

/-- The mean number of clashes among the last `J` gates. -/
theorem polMean_clashes_le {c C ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hc : 0 < c) {blk : Fin N → Fin m} {w : Edge N → ℝ}
    {v : Policy N} (hw : GoodWeight c C (1 / 4) 0 blk w) (h : IsPolicy ε w v) (hN : 1 ≤ N) (A β U : Finset (Fin N))
    {J : ℕ} (hJ : J ≤ 2 * N) :
    polMean v 0 J U (fun S => (countClashes A β U S : ℝ)) ≤ 200 * (1 + C) ^ 2 * ((J : ℝ) / N) ^ 2 * β.card := by
  have _ := hε
  have _ := hc
  have _ := hJ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hN0 2
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = C / (N : ℝ) ^ 2 := ⟨_, rfl⟩
  have hWN : W * (N : ℝ) ^ 2 = C := by
    rw [hW]
    exact div_mul_cancel₀ _ hN2.ne'
  have hwW : ∀ e, w e ≤ W := by
    intro e
    rw [hW]
    exact hw.le e
  have hW0 : 0 ≤ W := by
    obtain ⟨e, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w)
      (by rw [hw.sum_one]; exact one_ne_zero)
    exact (hw.nonneg e).trans (hwW e)
  have hC0 : 0 ≤ C := by
    rw [← hWN]
    exact mul_nonneg hW0 hN2.le
  have hβ0 : (0 : ℝ) ≤ β.card := Nat.cast_nonneg _
  have hv := h.nonneg
  have hv1 := h.sum_le
  -- a hit has no end in `U`, so its probability is at most `W`
  have hhitle : ∀ (t : ℕ) (U' : Finset (Fin N)), U' ⊆ U → ∀ e, v t U' e * hitInd A β U e ≤ W * hitInd A β U e := by
    intro t U' hU' e
    by_cases he : e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U ∧ e.1.2 ∉ U
    · have h2 := (h.upper_zero t U' e (fun h3 => he.2.2.1 (hU' h3)) fun h3 => he.2.2.2 (hU' h3)).trans (hwW e)
      exact mul_le_mul_of_nonneg_right h2 (hitInd_nonneg A β U e)
    · have h2 : hitInd A β U e = 0 := ite_eq_right he
      rw [h2, mul_zero, mul_zero]
  have hhitβ : ∀ e, hitInd A β U e ≤ ind (β \ U) e.1.1 := by
    intro e
    by_cases he : e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U ∧ e.1.2 ∉ U
    · have h2 : hitInd A β U e = 1 := ite_eq_left he
      rw [h2, ind_of_mem (mem_sdiff.2 ⟨he.1, he.2.2.1⟩)]
    · have h2 : hitInd A β U e = 0 := ite_eq_right he
      rw [h2]
      exact ind_nonneg _ _
  have hcard : ((β \ U).card : ℝ) ≤ β.card := by exact_mod_cast card_le_card sdiff_subset
  have hrate : ∀ (t : ℕ) (U' : Finset (Fin N)), U' ⊆ U → ∀ x, x ∉ U → siteRate (v t U') x ≤ 4 * W * N :=
    fun t U' hU' x hx => siteRate_policy_le hε1 hwW hW0 h t U' fun h2 => hx (hU' h2)
  -- the probability of a hit
  have hhit : ∀ (t : ℕ) (U' : Finset (Fin N)), U' ⊆ U → ∑ e, v t U' e * hitInd A β U e ≤ W * N * β.card := by
    intro t U' hU'
    have h2 : ∑ e, v t U' e * hitInd A β U e ≤ ∑ e : Edge N, W * ind (β \ U) e.1.1 :=
      sum_le_sum fun e _ => (hhitle t U' hU' e).trans (mul_le_mul_of_nonneg_left (hhitβ e) hW0)
    have h3 := sum_edge_le (fun a _ : Fin N => W * ind (β \ U) a) fun a _ => mul_nonneg hW0 (ind_nonneg _ a)
    have h4 : (∑ a : Fin N, ∑ _b : Fin N, W * ind (β \ U) a) = N * (W * (β \ U).card) := by
      have h5 : ∀ a : Fin N, (∑ _b : Fin N, W * ind (β \ U) a) = N * (W * ind (β \ U) a) := fun a => by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [sum_congr rfl fun a _ => h5 a, ← mul_sum, ← mul_sum, sum_ind]
    have h5 := h2.trans (h3.trans_eq h4)
    have h6 := mul_le_mul_of_nonneg_left hcard (mul_nonneg hN0.le hW0)
    linarith only [h5, h6]
  -- the probability that a gate shares a site with the hit `e`
  have hshare : ∀ e, hitInd A β U e ≠ 0 → ∀ (t : ℕ) (U' : Finset (Fin N)), U' ⊆ U →
      ∑ f, v t U' f * shareInd e f ≤ 8 * W * N := by
    intro e he t U' hU'
    have he' : e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U ∧ e.1.2 ∉ U := by
      by_contra h2
      exact he (ite_eq_right h2)
    have h2 : ∑ f, v t U' f * shareInd e f ≤ siteRate (v t U') e.1.1 + siteRate (v t U') e.1.2 := by
      unfold siteRate
      rw [← sum_add_distrib]
      refine sum_le_sum fun f _ => ?_
      have hf := hv t U' f
      by_cases h3 : Ends e.1.1 f
      · have h4 : shareInd e f = 1 := ite_eq_left (Or.inl h3)
        have h5 : (0 : ℝ) ≤ if Ends e.1.2 f then v t U' f else 0 := by
          split_ifs
          · exact hf
          · exact le_rfl
        rw [h4, mul_one, ite_eq_left h3]
        linarith only [h5]
      · by_cases h4 : Ends e.1.2 f
        · have h5 : shareInd e f = 1 := ite_eq_left (Or.inr h4)
          rw [h5, mul_one, ite_eq_right h3, ite_eq_left h4, zero_add]
        · have h5 : shareInd e f = 0 := ite_eq_right fun h6 => h6.elim h3 h4
          rw [h5, mul_zero, ite_eq_right h3, ite_eq_right h4, add_zero]
    have h3 := hrate t U' hU' e.1.1 he'.2.2.1
    have h4 := hrate t U' hU' e.1.2 he'.2.2.2
    linarith only [h2, h3, h4]
  -- the probability of a hit that shares a site with the edge `f`
  obtain ⟨r, hr⟩ : ∃ r : Edge N → ℝ, r = fun f =>
    W * N * (ind (β \ U) f.1.1 + ind (β \ U) f.1.2) + 2 * W * β.card := ⟨_, rfl⟩
  have hr0 : ∀ f, 0 ≤ r f := by
    intro f
    rw [hr]
    exact add_nonneg (mul_nonneg (mul_nonneg hW0 hN0.le) (add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)))
      (mul_nonneg (mul_nonneg zero_le_two hW0) hβ0)
  have hback : ∀ (f : Edge N) (t : ℕ) (U' : Finset (Fin N)), U' ⊆ U →
      ∑ e, v t U' e * (hitInd A β U e * shareInd e f) ≤ r f := by
    intro f t U' hU'
    obtain ⟨b, hb⟩ : ∃ b : Fin N → ℝ, b = ind (β \ U) := ⟨_, rfl⟩
    have hb0 : ∀ x, 0 ≤ b x := by
      intro x
      rw [hb]
      exact ind_nonneg _ x
    obtain ⟨F, hF⟩ : ∃ F : Fin N → Fin N → ℝ, F = fun x y =>
        ((if x = f.1.1 then W * b f.1.1 else 0) + if x = f.1.2 then W * b f.1.2 else 0) +
          ((if y = f.1.1 then W * b x else 0) + if y = f.1.2 then W * b x else 0) := ⟨_, rfl⟩
    have hite : ∀ (p : Prop) [Decidable p] (a : ℝ), 0 ≤ a → 0 ≤ if p then a else 0 := by
      intro p _ a ha
      split_ifs
      · exact ha
      · exact le_rfl
    have hF0 : ∀ x y, 0 ≤ F x y := by
      intro x y
      rw [hF]
      exact add_nonneg (add_nonneg (hite _ _ (mul_nonneg hW0 (hb0 _))) (hite _ _ (mul_nonneg hW0 (hb0 _))))
        (add_nonneg (hite _ _ (mul_nonneg hW0 (hb0 _))) (hite _ _ (mul_nonneg hW0 (hb0 _))))
    have h2 : ∀ e : Edge N, v t U' e * (hitInd A β U e * shareInd e f) ≤ F e.1.1 e.1.2 := by
      intro e
      by_cases hs : Ends e.1.1 f ∨ Ends e.1.2 f
      · have h3 : shareInd e f = 1 := ite_eq_left hs
        rw [h3, mul_one]
        refine (hhitle t U' hU' e).trans ((mul_le_mul_of_nonneg_left (hhitβ e) hW0).trans ?_)
        rw [← hb, hF]
        have n1 := hite (e.1.1 = f.1.1) _ (mul_nonneg hW0 (hb0 f.1.1))
        have n2 := hite (e.1.1 = f.1.2) _ (mul_nonneg hW0 (hb0 f.1.2))
        have n3 := hite (e.1.2 = f.1.1) _ (mul_nonneg hW0 (hb0 e.1.1))
        have n4 := hite (e.1.2 = f.1.2) _ (mul_nonneg hW0 (hb0 e.1.1))
        change W * b e.1.1 ≤ ((if e.1.1 = f.1.1 then W * b f.1.1 else 0) + if e.1.1 = f.1.2 then W * b f.1.2 else 0) +
          ((if e.1.2 = f.1.1 then W * b e.1.1 else 0) + if e.1.2 = f.1.2 then W * b e.1.1 else 0)
        rcases hs with (h4 | h4) | (h4 | h4)
        · have h5 : (if e.1.1 = f.1.1 then W * b f.1.1 else 0) = W * b e.1.1 := by
            rw [ite_eq_left h4.symm, h4]
          linarith only [h5, n2, n3, n4]
        · have h5 : (if e.1.1 = f.1.2 then W * b f.1.2 else 0) = W * b e.1.1 := by
            rw [ite_eq_left h4.symm, h4]
          linarith only [h5, n1, n3, n4]
        · have h5 : (if e.1.2 = f.1.1 then W * b e.1.1 else 0) = W * b e.1.1 := ite_eq_left h4.symm
          linarith only [h5, n1, n2, n4]
        · have h5 : (if e.1.2 = f.1.2 then W * b e.1.1 else 0) = W * b e.1.1 := ite_eq_left h4.symm
          linarith only [h5, n1, n2, n3]
      · have h3 : shareInd e f = 0 := ite_eq_right hs
        rw [h3, mul_zero, mul_zero]
        exact hF0 _ _
    have h3 : (∑ x : Fin N, ∑ y : Fin N, F x y) =
        (N * (W * b f.1.1) + N * (W * b f.1.2)) + (W * (β \ U).card + W * (β \ U).card) := by
      have hconst : ∀ a : ℝ, (∑ _y : Fin N, a) = N * a := fun a => by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hbsum : ∑ x, W * b x = W * (β \ U).card := by
        rw [← mul_sum, hb, sum_ind]
      have e1 := sum_left f.1.1 fun _ => W * b f.1.1
      have e2 := sum_left f.1.2 fun _ => W * b f.1.2
      have e3 := sum_right f.1.1 fun x => W * b x
      have e4 := sum_right f.1.2 fun x => W * b x
      rw [hconst] at e1 e2
      rw [hbsum] at e3 e4
      rw [hF]
      simp only [sum_add_distrib]
      rw [e1, e2, e3, e4]
    have h4 := (sum_le_sum fun e _ => h2 e).trans ((sum_edge_le F hF0).trans_eq h3)
    have h5 := mul_le_mul_of_nonneg_left hcard hW0
    have h6 : r f = W * N * (b f.1.1 + b f.1.2) + 2 * W * β.card := by rw [hr, hb]
    rw [h6]
    linarith only [h4, h5]
  -- the mean of `r`
  have hrmean : ∀ (t : ℕ) (U' : Finset (Fin N)), U' ⊆ U →
      ∑ f, v t U' f * r f ≤ (4 * (W * N) ^ 2 + 2 * W) * β.card := by
    intro t U' hU'
    have h2 : ∑ f, v t U' f * (ind (β \ U) f.1.1 + ind (β \ U) f.1.2) = ∑ x ∈ β \ U, siteRate (v t U') x := by
      unfold siteRate
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      have h3 : ∀ x : Fin N, (if Ends x f then v t U' f else 0) =
          (if f.1.1 = x then v t U' f else 0) + if f.1.2 = x then v t U' f else 0 := by
        intro x
        by_cases h4 : f.1.1 = x
        · have h5 : ¬ f.1.2 = x := fun h5 => f.2 (h4.trans h5.symm)
          have h6 : (if Ends x f then v t U' f else 0) = v t U' f := ite_eq_left (Or.inl h4)
          rw [h6, ite_eq_left h4, ite_eq_right h5, add_zero]
        · by_cases h5 : f.1.2 = x
          · have h6 : (if Ends x f then v t U' f else 0) = v t U' f := ite_eq_left (Or.inr h5)
            rw [h6, ite_eq_right h4, ite_eq_left h5, zero_add]
          · have h6 : (if Ends x f then v t U' f else 0) = 0 := ite_eq_right fun h7 => h7.elim h4 h5
            rw [h6, ite_eq_right h4, ite_eq_right h5, add_zero]
      have h4 : ∀ y : Fin N, (∑ x ∈ β \ U, if y = x then v t U' f else 0) = v t U' f * ind (β \ U) y := by
        intro y
        rw [sum_ite_eq (β \ U) y]
        by_cases h5 : y ∈ β \ U
        · rw [ite_eq_left h5, ind_of_mem h5, mul_one]
        · rw [ite_eq_right h5, ind_of_notMem h5, mul_zero]
      rw [sum_congr rfl fun x _ => h3 x, sum_add_distrib, h4, h4, mul_add]
    have h3 : ∑ x ∈ β \ U, siteRate (v t U') x ≤ (β \ U).card * (4 * W * N) := by
      refine (sum_le_sum fun x hx => hrate t U' hU' x (mem_sdiff.1 hx).2).trans_eq ?_
      rw [sum_const, nsmul_eq_mul]
    have h4 : ∑ f, v t U' f * r f = W * N * (∑ f, v t U' f * (ind (β \ U) f.1.1 + ind (β \ U) f.1.2)) +
        2 * W * β.card * ∑ f, v t U' f := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun f _ => ?_
      rw [hr]
      ring
    have hWN0 : 0 ≤ W * N := mul_nonneg hW0 hN0.le
    have h5 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hW0) hN0.le))) hWN0
    have h6 := mul_le_mul_of_nonneg_left (hv1 t U') (mul_nonneg (mul_nonneg zero_le_two hW0) hβ0)
    rw [h4, h2]
    have h7 : W * N * (β.card * (4 * W * N)) = 4 * (W * N) ^ 2 * β.card := by ring
    rw [h7] at h5
    linarith only [h5, h6]
  -- the recursion in the number of gates
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (12 * (W * N) ^ 2 + 2 * W) * β.card := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg zero_le_two hW0)) hβ0
  obtain ⟨H, hH⟩ : ∃ H : Edge N → Edge N → ℝ, H = fun e f => hitInd A β U e * shareInd e f := ⟨_, rfl⟩
  have key : ∀ (k : ℕ) (U' : Finset (Fin N)), U' ⊆ U → polMean v 0 k U' (offSum H) ≤ (k : ℝ) ^ 2 * Y := by
    intro k
    induction k with
    | zero =>
      intro U' _
      have h2 : polMean v 0 0 U' (offSum H) = 0 :=
        Fin.sum_univ_zero fun i : Fin 0 => ∑ j : Fin 0,
          if i = j then (0 : ℝ) else H (([] : List (Edge N)).get i) (([] : List (Edge N)).get j)
      rw [h2, Nat.cast_zero]
      exact mul_nonneg (sq_nonneg _) hY0
    | succ k ih =>
      intro U' hU'
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hstep : ∀ e, polMean v 0 k (del U' e) (fun S => offSum H (e :: S)) ≤
          k * (8 * W * N) * hitInd A β U e + k * r e + (k : ℝ) ^ 2 * Y := by
        intro e
        have hdel : del U' e ⊆ U := (del_subset U' e).trans hU'
        have h2 : (fun S : List (Edge N) => offSum H (e :: S)) = fun S =>
            (hitInd A β U e * ∑ j : Fin S.length, shareInd e (S.get j)) +
              ∑ i : Fin S.length, hitInd A β U (S.get i) * shareInd (S.get i) e + offSum H S := by
          funext S
          rw [offSum_cons, mul_sum]
          rw [hH]
        have h3 : hitInd A β U e * polMean v 0 k (del U' e) (fun S => ∑ j : Fin S.length, shareInd e (S.get j)) ≤
            k * (8 * W * N) * hitInd A β U e := by
          by_cases he : hitInd A β U e = 0
          · rw [he, zero_mul, mul_zero]
          · have h4 := polMean_count_le hv hv1 (shareInd_nonneg e)
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hW0) hN0.le) (hshare e he) 0 k (del U' e) hdel
            have h5 := mul_le_mul_of_nonneg_left h4 (hitInd_nonneg A β U e)
            linarith only [h5]
        have h4 := polMean_count_le hv hv1 (F := fun f => hitInd A β U f * shareInd f e)
          (fun f => mul_nonneg (hitInd_nonneg A β U f) (shareInd_nonneg f e)) (hr0 e) (hback e) 0 k (del U' e) hdel
        rw [h2, polMean_add v 0 k (del U' e) (fun S =>
            (hitInd A β U e * ∑ j : Fin S.length, shareInd e (S.get j)) +
              ∑ i : Fin S.length, hitInd A β U (S.get i) * shareInd (S.get i) e) (offSum H),
          polMean_add v 0 k (del U' e) (fun S => hitInd A β U e * ∑ j : Fin S.length, shareInd e (S.get j)),
          polMean_const_mul]
        exact add_le_add (add_le_add h3 h4) (ih (del U' e) hdel)
      have h2 : polMean v 0 (k + 1) U' (offSum H) ≤
          ∑ e, v (0 + k) U' e * (k * (8 * W * N) * hitInd A β U e + k * r e + (k : ℝ) ^ 2 * Y) := by
        rw [polMean_step]
        exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hstep e) (hv _ _ e)
      have h3 : ∑ e, v (0 + k) U' e * (k * (8 * W * N) * hitInd A β U e + k * r e + (k : ℝ) ^ 2 * Y) =
          k * (8 * W * N) * (∑ e, v (0 + k) U' e * hitInd A β U e) + k * (∑ e, v (0 + k) U' e * r e) +
            (k : ℝ) ^ 2 * Y * ∑ e, v (0 + k) U' e := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by ring
      have h4 := mul_le_mul_of_nonneg_left (hhit (0 + k) U' hU')
        (mul_nonneg hk0 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hW0) hN0.le))
      have h5 := mul_le_mul_of_nonneg_left (hrmean (0 + k) U' hU') hk0
      have h6 := mul_le_mul_of_nonneg_left (hv1 (0 + k) U') (mul_nonneg (sq_nonneg (k : ℝ)) hY0)
      have h7 : (k : ℝ) * (8 * W * N) * (W * N * β.card) + k * ((4 * (W * N) ^ 2 + 2 * W) * β.card) = k * Y := by
        rw [hY]
        ring
      have h8 : ((k + 1 : ℕ) : ℝ) ^ 2 * Y = (k : ℝ) ^ 2 * Y + k * Y + (k * Y + Y) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have h9 := mul_nonneg hk0 hY0
      rw [h3] at h2
      rw [h8]
      linarith only [h2, h4, h5, h6, h7, h9, hY0]
  have hfun : (fun S : List (Edge N) => (countClashes A β U S : ℝ)) = offSum H := by
    funext S
    rw [hH]
    exact countClashes_eq_sum A β U S
  rw [hfun]
  refine (key J U Subset.rfl).trans ?_
  -- the constant
  have hYN : Y * (N : ℝ) ^ 2 = (12 * C ^ 2 + 2 * C) * β.card := by
    have h2 : Y * (N : ℝ) ^ 2 = (12 * (W * (N : ℝ) ^ 2) ^ 2 + 2 * (W * (N : ℝ) ^ 2)) * β.card := by
      rw [hY]
      ring
    rw [h2, hWN]
  have h2 : (J : ℝ) ^ 2 * Y = ((J : ℝ) / N) ^ 2 * (Y * (N : ℝ) ^ 2) := by
    have h3 : (J : ℝ) = J / N * N := (div_mul_cancel₀ _ hN0.ne').symm
    have h4 : ((J : ℝ) / N) ^ 2 * (Y * (N : ℝ) ^ 2) = (J / N * N) ^ 2 * Y := by ring
    rw [h4, ← h3]
  have h3 : 12 * C ^ 2 + 2 * C ≤ 200 * (1 + C) ^ 2 := by
    have h4 : 200 * (1 + C) ^ 2 = 200 + 400 * C + 200 * C ^ 2 := by ring
    have h5 := sq_nonneg C
    rw [h4]
    linarith only [h5, hC0]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg ((J : ℝ) / N)) hβ0)
  rw [h2, hYN]
  linarith only [h4]

/-! ## Enough isolated gates -/

/-- The number of the edges with first end in `X` and second end in `Y`. -/
private theorem card_mul_le (X Y : Finset (Fin N)) :
    (X.card : ℝ) * (Y.card - 1) ≤ ∑ e : Edge N, ind X e.1.1 * ind Y e.1.2 := by
  have h2 : (∑ e : Edge N, if e.1.1 = e.1.2 then (0 : ℝ) else ind X e.1.1 * ind Y e.1.2) =
      ∑ i, ∑ j, if i = j then (0 : ℝ) else ind X i * ind Y j :=
    sum_edge_eq (fun i j => if i = j then (0 : ℝ) else ind X i * ind Y j) fun i => ite_eq_left rfl
  have h3 : ∑ e : Edge N, ind X e.1.1 * ind Y e.1.2 =
      ∑ e : Edge N, if e.1.1 = e.1.2 then (0 : ℝ) else ind X e.1.1 * ind Y e.1.2 :=
    sum_congr rfl fun e _ => (ite_eq_right e.2).symm
  have hY1 : ∀ j, ind Y j ≤ 1 := by
    intro j
    by_cases h : j ∈ Y
    · rw [ind_of_mem h]
    · rw [ind_of_notMem h]
      exact zero_le_one
  have h4 : ∀ i : Fin N, ind X i * (Y.card - 1) ≤ ∑ j : Fin N, if i = j then (0 : ℝ) else ind X i * ind Y j := by
    intro i
    have h5 : ∀ j : Fin N, ind X i * ind Y j - (if i = j then ind X i else 0) ≤
        if i = j then (0 : ℝ) else ind X i * ind Y j := by
      intro j
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left h]
        have h6 := mul_le_mul_of_nonneg_left (hY1 j) (ind_nonneg X i)
        linarith only [h6]
      · rw [ite_eq_right h, ite_eq_right h, sub_zero]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => h5 j)
    rw [sum_sub_distrib, ← mul_sum, sum_ind, sum_ite_eq univ i, ite_eq_left (mem_univ i)]
    ring
  rw [h3, h2]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h4 i)
  rw [← sum_mul, sum_ind]

/-- Every block `b` has a block `b'` such that the edges between them have probability at least `c/N²`. -/
private theorem exists_partner {c C ε₀ L : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} (hw : GoodWeight c C ε₀ L blk w)
    (b : Fin m) : ∃ b', ∀ e : Edge N, blk e.1.1 = b → blk e.1.2 = b' → c / (N : ℝ) ^ 2 ≤ w e := by
  by_cases h : ({b} : Finset (Fin m)) = univ
  · refine ⟨b, fun e _ _ => ?_⟩
    have hall : ∀ a : Fin m, a = b := fun a => mem_singleton.1 (by rw [h]; exact mem_univ a)
    obtain ⟨e₀, -, he₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w)
      (by rw [hw.sum_one]; exact one_ne_zero)
    have h2 : w e = w e₀ :=
      hw.blocks e e₀ ((hall _).trans (hall _).symm) ((hall _).trans (hall _).symm)
    rw [h2]
    exact (hw.ge e₀).resolve_left he₀
  · obtain ⟨e₀, h2, -, he₀⟩ := hw.conn {b} (singleton_nonempty b) h
    refine ⟨blk e₀.1.2, fun e h3 h4 => ?_⟩
    have h5 : w e = w e₀ := hw.blocks e e₀ (h3.trans (mem_singleton.1 h2).symm) h4
    rw [h5]
    exact (hw.ge e₀).resolve_left he₀

/-- The probability of a hit. -/
private theorem le_hit_rate {c C ε : ℝ} (hc : 0 < c) (hε1 : ε ≤ 1 / 4) {blk : Fin N → Fin m} {w : Edge N → ℝ}
    {v : Policy N} (hN : 1 ≤ N) (hcN : 8 ≤ c * N) (hw : GoodWeight c C (1 / 4) 0 blk w) (h : IsPolicy ε w v)
    {U A β : Finset (Fin N)} {b : Fin m} (hβ : β ⊆ cell blk b) (hβU : 2 * (β ∩ U).card ≤ β.card)
    (hA : ∀ b', (cell blk b').card ≤ 2 * (A ∩ cell blk b').card) (hU : (U.card : ℝ) ≤ c * N / 8)
    (t : ℕ) (U' : Finset (Fin N)) (hc' : (U'.card : ℝ) ≤ ε * (t + 1)) :
    c ^ 2 / 16 * β.card / N ≤
      ∑ e : Edge N, if e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U ∧ e.1.2 ∉ U then v t U' e else 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨b', hb'⟩ := exists_partner hw b
  obtain ⟨X, hX⟩ : ∃ X, X = β \ U := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (A ∩ cell blk b') \ U := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = c / (N : ℝ) ^ 2 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    positivity
  have hXc : (β.card : ℝ) / 2 ≤ X.card := by
    have h2 : (β \ U).card + (β ∩ U).card = β.card := card_sdiff_add_card_inter β U
    have h3 : β.card ≤ 2 * X.card := by
      rw [hX]
      omega
    have h4 : (β.card : ℝ) ≤ 2 * X.card := by exact_mod_cast h3
    linarith only [h4]
  have hYc : c * N / 4 ≤ (Y.card : ℝ) - 1 := by
    have h2 : ((A ∩ cell blk b') \ U).card + ((A ∩ cell blk b') ∩ U).card = (A ∩ cell blk b').card :=
      card_sdiff_add_card_inter _ U
    have h3 : ((A ∩ cell blk b') ∩ U).card ≤ U.card := card_le_card inter_subset_right
    have h4 : (cell blk b').card ≤ 2 * (Y.card + U.card) := by
      have h5 := hA b'
      rw [hY]
      omega
    have h5 : ((cell blk b').card : ℝ) ≤ 2 * (Y.card + U.card) := by exact_mod_cast h4
    have h6 := hw.card_ge b'
    linarith only [h5, h6, hU, hcN]
  have hcN0 : 0 ≤ c * N / 4 := by positivity
  -- each of these edges
  have h2 : ∀ e : Edge N, 3 / 4 * p * (ind X e.1.1 * ind Y e.1.2) ≤
      if e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U ∧ e.1.2 ∉ U then v t U' e else 0 := by
    intro e
    have hv := h.nonneg t U' e
    have hR : (0 : ℝ) ≤ if e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U ∧ e.1.2 ∉ U then v t U' e else 0 := by
      split_ifs
      · exact hv
      · exact le_rfl
    by_cases h3 : e.1.1 ∈ X
    · by_cases h4 : e.1.2 ∈ Y
      · rw [ind_of_mem h3, ind_of_mem h4, mul_one, mul_one]
        rw [hX] at h3
        rw [hY] at h4
        obtain ⟨h5, h6⟩ := mem_sdiff.1 h3
        obtain ⟨h7, h8⟩ := mem_sdiff.1 h4
        obtain ⟨h9, h10⟩ := mem_inter.1 h7
        have h11 : p ≤ w e := by
          rw [hp]
          exact hb' e (mem_filter.1 (hβ h5)).2 (mem_filter.1 h10).2
        have h12 := h.lower t U' e hc'
        have h13 : 3 / 4 * w e ≤ (1 - ε) * w e :=
          mul_le_mul_of_nonneg_right (by linarith only [hε1]) (hw.nonneg e)
        rw [ite_eq_left (⟨h5, h9, h6, h8⟩ : e.1.1 ∈ β ∧ e.1.2 ∈ A ∧ e.1.1 ∉ U ∧ e.1.2 ∉ U)]
        linarith only [h11, h12, h13]
      · rw [ind_of_notMem h4, mul_zero, mul_zero]
        exact hR
    · rw [ind_of_notMem h3, zero_mul, mul_zero]
      exact hR
  refine le_trans ?_ (sum_le_sum fun e _ => h2 e)
  rw [← mul_sum]
  have h3 : (β.card : ℝ) / 2 * (c * N / 4) ≤ X.card * (Y.card - 1) :=
    mul_le_mul hXc hYc hcN0 (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left (h3.trans (card_mul_le X Y))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) hp0)
  refine le_trans ?_ h4
  have h5 : p * N = c / N := by
    rw [hp, pow_two, ← div_div]
    exact div_mul_cancel₀ _ hN0.ne'
  have h6 : 3 / 4 * p * ((β.card : ℝ) / 2 * (c * N / 4)) = 3 / 32 * (c * β.card) * (p * N) := by ring
  have h7 : c ^ 2 / 16 * β.card / N = 1 / 16 * (c * β.card) * (c / N) := by ring
  rw [h6, h7, h5]
  have h8 : 0 ≤ c * (β.card : ℝ) * (c / N) := by positivity
  linarith only [h8]

/-- **Enough isolated gates at the end.** -/
theorem noiseEnough : NoiseEnough := by
  intro m c C δ hc hδ
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = c ^ 2 / 16 := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by
    rw [hc₂]
    positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (1 + |C|) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min 1 (δ * c₂ / (12800 * D)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact min_le_left _ _
  have hθ2 : 12800 * D * θ ≤ δ * c₂ := by
    have h2 : θ ≤ δ * c₂ / (12800 * D) := by
      rw [hθ]
      exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    linarith only [h2]
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = c₂ * θ / 8 := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by
    rw [hc']
    positivity
  refine ⟨θ, c', min (1 / 4) (c / 16), hθ0, hθ1, hc'0, lt_min (by norm_num) (by positivity), fun ε hε hε' =>
    ⟨max 1 (max ⌈1 / θ⌉₊ (max ⌈8 / c⌉₊ ⌈1 / (c' * δ)⌉₊)), fun N blk w v hN hw h U A β b hβ hβN hβU hA => ?_⟩⟩
  have hε1 : ε ≤ 1 / 4 := hε'.trans (min_le_left _ _)
  have hε2 : ε ≤ c / 16 := hε'.trans (min_le_right _ _)
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβ1 : 1 ≤ β.card := (le_max_left _ _).trans hβN
  have hN2 : 1 / θ ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hN3 : 8 / c ≤ N := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN)
  have hβ2 : 1 / (c' * δ) ≤ β.card := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hβ0 : (0 : ℝ) < β.card := by exact_mod_cast hβ1
  have hθN : 1 ≤ θ * N := by
    rw [div_le_iff₀ hθ0] at hN2
    linarith only [hN2]
  have hcN : 8 ≤ c * N := by
    rw [div_le_iff₀ hc] at hN3
    linarith only [hN3]
  have hβδ : 1 ≤ c' * β.card * δ := by
    rw [div_le_iff₀ (mul_pos hc'0 hδ)] at hβ2
    linarith only [hβ2]
  -- the number of gates
  obtain ⟨J, hJ⟩ : ∃ J, J = ⌈θ * N⌉₊ := ⟨_, rfl⟩
  have hJ1 : θ * N ≤ J := by
    rw [hJ]
    exact Nat.le_ceil _
  have hJ2 : (J : ℝ) ≤ 2 * (θ * N) := by
    have h2 : (J : ℝ) < θ * N + 1 := by
      rw [hJ]
      exact Nat.ceil_lt_add_one (by linarith only [hθN])
    linarith only [h2, hθN]
  have hθN2 : θ * N ≤ N := mul_le_of_le_one_left hN0.le hθ1
  have hJ3 : J ≤ 2 * N := by
    have h2 : (J : ℝ) ≤ 2 * N := by linarith only [hJ2, hθN2]
    exact_mod_cast h2
  have hJ4 : 1 ≤ J := by
    have h2 : (1 : ℝ) ≤ J := hθN.trans hJ1
    exact_mod_cast h2
  rw [← hJ]
  by_cases hU : (U.card : ℝ) ≤ c * N / 8
  · -- the event
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = c' * β.card := ⟨_, rfl⟩
    have hM0 : 0 < M := by
      rw [hM]
      exact mul_pos hc'0 hβ0
    have hpoint : ∀ S : List (Edge N), (if ((noiseSet S A β).card : ℝ) < c' * β.card then (1 : ℝ) else 0) ≤
        Real.exp (2 * M) * Real.exp (-(countHits A β U S : ℝ)) + 1 / M * countClashes A β U S := by
      intro S
      have h2 : (countHits A β U S : ℝ) ≤ (noiseSet S A β).card + countClashes A β U S := by
        exact_mod_cast countHits_le A β U S
      have h3 : (0 : ℝ) ≤ countClashes A β U S := Nat.cast_nonneg _
      have h4 : 0 ≤ 1 / M * (countClashes A β U S : ℝ) := mul_nonneg (one_div_pos.2 hM0).le h3
      have h5 : 0 ≤ Real.exp (2 * M) * Real.exp (-(countHits A β U S : ℝ)) :=
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      split_ifs with h6
      · rw [← hM] at h6
        rcases le_total M (countClashes A β U S : ℝ) with h7 | h7
        · have h8 := mul_le_mul_of_nonneg_left h7 (one_div_pos.2 hM0).le
          rw [one_div_mul_cancel hM0.ne'] at h8
          linarith only [h5, h8]
        · have h8 : 1 ≤ Real.exp (2 * M) * Real.exp (-(countHits A β U S : ℝ)) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by linarith only [h2, h6, h7])
          linarith only [h4, h8]
      · exact add_nonneg h5 h4
    refine (polMean_mono h.nonneg 0 J U fun S _ => hpoint S).trans ?_
    rw [polMean_add v 0 J U (fun S => Real.exp (2 * M) * Real.exp (-(countHits A β U S : ℝ)))
      fun S => 1 / M * (countClashes A β U S : ℝ), polMean_const_mul, polMean_const_mul]
    -- few hits
    have hκ0 : 0 ≤ c₂ * β.card / N := by positivity
    have h2 := polMean_exp_hits_le h A β U hκ0 (fun t U' _ hc3 => by
      rw [hc₂]
      exact le_hit_rate hc hε1 hN1 hcN hw h hβ hβU hA hU t U' hc3) 0 J U Subset.rfl
    have h3 : 4 * M ≤ c₂ * β.card / N / 2 * J := by
      have h4 := mul_le_mul_of_nonneg_left hJ1 (div_nonneg hκ0 zero_le_two)
      have h5 : c₂ * β.card / N / 2 * (θ * N) = 4 * M := by
        have h6 : c₂ * β.card / N / 2 * (θ * N) = c₂ * β.card * θ / 2 * (N * (1 / N)) := by ring
        rw [h6, mul_one_div_cancel hN0.ne', hM, hc']
        ring
      linarith only [h4, h5]
    have h4 : Real.exp (2 * M) * polMean v 0 J U (fun S => Real.exp (-(countHits A β U S : ℝ))) ≤ δ / 2 := by
      have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * M)).le
      have h6 : Real.exp (2 * M) * Real.exp (-(c₂ * β.card / N / 2 * J)) ≤ Real.exp (-(2 * M)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith only [h3])
      have h7 : Real.exp (-(2 * M)) ≤ δ / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (half_pos hδ)]
        have h8 := Real.add_one_le_exp (2 * M)
        have h9 : (δ / 2)⁻¹ ≤ 2 * M := by
          rw [inv_le_iff_one_le_mul₀ (half_pos hδ), hM]
          linarith only [hβδ]
        linarith only [h8, h9]
      exact h5.trans (h6.trans h7)
    -- many clashes
    have h5 := polMean_clashes_le hε hε1 hc hw h hN1 A β U hJ3
    have h6 : 1 / M * polMean v 0 J U (fun S => (countClashes A β U S : ℝ)) ≤ δ / 2 := by
      have h7 : (1 + C) ^ 2 ≤ D := by
        rw [hD]
        have h8 := neg_abs_le C
        have h9 := le_abs_self C
        exact sq_le_sq' (by linarith only [h8]) (by linarith only [h9])
      have h8 : ((J : ℝ) / N) ^ 2 ≤ (2 * θ) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [div_le_iff₀ hN0]
        linarith only [hJ2]
      have h9 : (1 + C) ^ 2 * ((J : ℝ) / N) ^ 2 ≤ D * (2 * θ) ^ 2 :=
        mul_le_mul h7 h8 (sq_nonneg _) hD0.le
      have h10 := mul_le_mul_of_nonneg_right h9 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) hβ0.le)
      have h11 : polMean v 0 J U (fun S => (countClashes A β U S : ℝ)) ≤ δ / 2 * M := by
        have h12 := mul_le_mul_of_nonneg_right hθ2 (mul_nonneg hθ0.le hβ0.le)
        rw [hM, hc']
        linarith only [h5, h10, h12]
      have h12 := mul_le_mul_of_nonneg_left h11 (one_div_pos.2 hM0).le
      refine h12.trans (le_of_eq ?_)
      have h13 : 1 / M * (δ / 2 * M) = δ / 2 * (1 / M * M) := by ring
      rw [h13, one_div_mul_cancel hM0.ne', mul_one]
    linarith only [h4, h6]
  · -- the policy is stopped at once
    obtain ⟨j, hj⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
    have h2 : ε * (((0 + j : ℕ) : ℝ) + 1) < U.card := by
      have h3 : ((0 + j : ℕ) : ℝ) + 1 = J := by
        rw [hj, Nat.zero_add, Nat.cast_add, Nat.cast_one]
      have h4 : (J : ℝ) ≤ 2 * N := by exact_mod_cast hJ3
      have h5 := mul_le_mul hε2 h4 (Nat.cast_nonneg J) (by positivity : (0 : ℝ) ≤ c / 16)
      rw [h3]
      linarith only [h5, not_le.1 hU]
    rw [hj, polMean_step]
    rw [sum_eq_zero fun e _ => by rw [h.stop (0 + j) U e h2, zero_mul]]
    exact hδ.le

end StrongDesign.HubGraph

end
