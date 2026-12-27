import Designs.Graphs.EdgeWeight
import Designs.TwoCopies.VoterReduction.ConnectedBlocksWindows
import Designs.Weak.Relative.SecondMoments.Collision.Defs
import RqcLean.Graph.TreeListing

/-!
# One random edge acting on coefficients

* `exists_order_graph`: the sites of a connected graph `G` have an order `F` such that every set `A` satisfies
  `cuts F A ≤ 2 |∂A|`, with `∂A` the edges of `G` that leave `A`. It is the listing of `exists_listing_cube`:
  consecutive sites are joined by a path of `G`, and every edge is used by at most two of these paths.
* `edgeStep q w`: the action of one random edge of law `w` on coefficients in `setBasis`.
* `stepBound_edgeStep`: for a uniformly random edge of a graph with `E` edges, `StepBound` holds with the factor
  `exp (-(1 - 2 u y) m/(2E))`.
-/

open Finset StrongDesign StrongKDesign

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

/-! ## The order -/

/-- `1` if exactly one of the two sites is in `A`. -/
def sep (A : Finset (Fin n)) (a b : Fin n) : ℕ := if a ∈ A ↔ b ∈ A then 0 else 1

theorem sep_triangle (A : Finset (Fin n)) (a b c : Fin n) : sep A a c ≤ sep A a b + sep A b c := by
  unfold sep
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;> simp [ha, hb, hc]

theorem sep_comm (A : Finset (Fin n)) (a b : Fin n) : sep A a b = sep A b a := by
  unfold sep
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]

/-- `sep` as a function of the unordered pair. -/
def sepPair (A : Finset (Fin n)) : Sym2 (Fin n) → ℕ := Sym2.lift ⟨sep A, sep_comm A⟩

theorem sepPair_mk (A : Finset (Fin n)) (a b : Fin n) : sepPair A s(a, b) = sep A a b := rfl

/-- `cuts` as a sum over the positions of the list. -/
theorem cuts_eq_sum (A : Finset (Fin n)) : ∀ F : List (Fin n),
    cuts F A = ∑ j ∈ range (F.length - 1), if h : j + 1 < F.length then sep A (F[j]'(by omega)) F[j + 1] else 0
  | [] => by
    show 0 = _
    simp
  | [_] => by
    show 0 = _
    simp
  | a :: b :: F => by
    have ih := cuts_eq_sum A (b :: F)
    have hlen : (a :: b :: F).length - 1 = ((b :: F).length - 1) + 1 := by
      show F.length + 1 + 1 - 1 = F.length + 1 - 1 + 1
      omega
    have hc : cuts (a :: b :: F) A = sep A a b + cuts (b :: F) A := rfl
    rw [hc, ih, hlen, sum_range_succ' _ ((b :: F).length - 1), add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) ?_
    · by_cases h : j + 1 < (b :: F).length
      · have h' : j + 1 + 1 < (a :: b :: F).length := by
          simp only [List.length_cons] at h ⊢
          omega
        rw [dite_eq_left h, dite_eq_left h']
        rfl
      · have h' : ¬ j + 1 + 1 < (a :: b :: F).length := by
          simp only [List.length_cons] at h ⊢
          omega
        rw [dite_eq_right h, dite_eq_right h']
    · have h' : 0 + 1 < (a :: b :: F).length := by
        simp only [List.length_cons]
        omega
      rw [dite_eq_left h']
      rfl

/-- Along a path the separations of the steps add up to at least the separation of the ends. -/
theorem sep_le_sum_listEdges (A : Finset (Fin n)) : ∀ (l : List (Fin n)) (a b : Fin n), l.head? = some a →
    l.getLast? = some b → sep A a b ≤ ((Rqc.listEdges l).map (sepPair A)).sum
  | [], _, _, ha, _ => by simp at ha
  | [c], a, b, ha, hb => by
    have h1 : c = a := by simpa using ha
    have h2 : c = b := by simpa using hb
    subst h1
    subst h2
    simp [sep]
  | c :: d :: l, a, b, ha, hb => by
    have h1 : c = a := by simpa using ha
    subst h1
    have hb' : (d :: l).getLast? = some b := by
      rw [List.getLast?_cons_cons] at hb
      exact hb
    have ih := sep_le_sum_listEdges A (d :: l) d b rfl hb'
    rw [Rqc.listEdges_cons_cons, List.map_cons, List.sum_cons, sepPair_mk]
    exact (sep_triangle A c d b).trans (Nat.add_le_add_left ih _)

/-- A sum over a list as a sum over all values with multiplicity. -/
theorem sum_map_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) (l : List α) :
    (l.map f).sum = ∑ z, l.count z * f z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : ∀ z, (a :: l).count z * f z = l.count z * f z + if a = z then f z else 0 := by
      intro z
      rw [List.count_cons]
      by_cases hz : a = z
      · subst hz
        simp [add_mul]
      · have hz' : (a == z) = false := by simpa using hz
        simp [hz, hz']
    rw [List.map_cons, List.sum_cons, ih]
    simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    exact add_comm _ _

/-- **The order of the sites of a connected graph.** -/
theorem exists_order_graph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ F : List (Fin n), IsOrder F ∧ ∀ A : Finset (Fin n), cuts F A ≤ 2 * (SetChain.bd G A).card := by
  classical
  obtain ⟨F, π, hnd, hmem, hπ, hcount⟩ := Rqc.exists_listing_cube hG
  refine ⟨F, ⟨hnd, hmem⟩, fun A => ?_⟩
  set P : Finset (Sym2 (Fin n)) := (SetChain.bd G A).image fun p => s(p.1, p.2) with hP
  -- an edge of a path that is separated by `A` is a boundary edge
  have hedge : ∀ j ∈ range (F.length - 1), ∀ z : Sym2 (Fin n),
      (Rqc.listEdges (π j)).count z * sepPair A z ≤ if z ∈ P then (Rqc.listEdges (π j)).count z else 0 := by
    intro j hj z
    have hj' : j + 1 < F.length := by
      have := mem_range.1 hj
      omega
    obtain ⟨-, -, -, -, -, hchain⟩ := hπ j hj'
    by_cases hz : z ∈ Rqc.listEdges (π j)
    · obtain ⟨a, b, hab, rfl⟩ := Rqc.exists_rel_of_mem_listEdges hchain hz
      rw [sepPair_mk]
      by_cases hs : a ∈ A ↔ b ∈ A
      · have h0 : sep A a b = 0 := ite_eq_left hs
        rw [h0, mul_zero]
        exact Nat.zero_le _
      · have h1 : sep A a b = 1 := ite_eq_right hs
        have hmemP : s(a, b) ∈ P := by
          rw [hP, mem_image]
          by_cases ha : a ∈ A
          · have hb : b ∉ A := fun hb => hs (iff_of_true ha hb)
            exact ⟨(a, b), SetChain.mem_bd.2 ⟨ha, hb, hab⟩, rfl⟩
          · have hb : b ∈ A := by
              by_contra hb
              exact hs (iff_of_false ha hb)
            exact ⟨(b, a), SetChain.mem_bd.2 ⟨hb, ha, hab.symm⟩, Sym2.eq_swap⟩
        rw [h1, mul_one, ite_eq_left hmemP]
    · rw [List.count_eq_zero_of_not_mem hz, zero_mul]
      exact Nat.zero_le _
  have hstep : ∀ j ∈ range (F.length - 1),
      (if h : j + 1 < F.length then sep A (F[j]'(by omega)) F[j + 1] else 0) ≤
        ∑ z ∈ P, (Rqc.listEdges (π j)).count z := by
    intro j hj
    have hj' : j + 1 < F.length := by
      have := mem_range.1 hj
      omega
    obtain ⟨hh, hl, -⟩ := hπ j hj'
    rw [dite_eq_left hj']
    calc sep A (F[j]'(by omega)) F[j + 1]
        ≤ ((Rqc.listEdges (π j)).map (sepPair A)).sum := sep_le_sum_listEdges A (π j) _ _ hh hl
      _ = ∑ z, (Rqc.listEdges (π j)).count z * sepPair A z := sum_map_eq_sum_count _ _
      _ ≤ ∑ z, if z ∈ P then (Rqc.listEdges (π j)).count z else 0 := sum_le_sum fun z _ => hedge j hj z
      _ = ∑ z ∈ P, (Rqc.listEdges (π j)).count z := by rw [sum_ite_mem, univ_inter]
  calc cuts F A
      = ∑ j ∈ range (F.length - 1), if h : j + 1 < F.length then sep A (F[j]'(by omega)) F[j + 1] else 0 :=
        cuts_eq_sum A F
    _ ≤ ∑ j ∈ range (F.length - 1), ∑ z ∈ P, (Rqc.listEdges (π j)).count z := sum_le_sum hstep
    _ = ∑ z ∈ P, ∑ j ∈ range (F.length - 1), (Rqc.listEdges (π j)).count z := sum_comm
    _ ≤ ∑ _z ∈ P, 2 := sum_le_sum fun z _ => hcount z
    _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * (SetChain.bd G A).card := Nat.mul_le_mul_left _ card_image_le

/-! ## One random edge -/

/-- One random edge of law `w` on coefficients in `setBasis`. -/
def edgeStep (q : ℝ) (w : Edge n → ℝ) (c : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ e, w e * setStep q (toGate e) c A

private theorem moveRate_pos {q : ℝ} (hq : 1 < q) : 0 < moveRate q :=
  div_pos (zero_lt_one.trans hq) (add_pos_of_nonneg_of_pos (sq_nonneg q) one_pos)

theorem setStep_mono {q : ℝ} (hq : 1 < q) (e : Gate n) : Monotone (setStep q e) := by
  intro c d h A
  unfold setStep
  split_ifs
  · exact h A
  · exact mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (moveRate_pos hq).le

theorem edgeStep_mono {q : ℝ} (hq : 1 < q) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) : Monotone (edgeStep q w) :=
  fun _ _ h A => sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (setStep_mono hq (toGate e) h A) (hw e)

/-- A set that agrees with `A` away from one site differs from `E` in at most one site more than `A`. -/
theorem card_symmDiff_le_succ (E A B : Finset (Fin n)) (i : Fin n) (h : ∀ j, j ≠ i → (j ∈ B ↔ j ∈ A)) :
    (symmDiff E B).card ≤ (symmDiff E A).card + 1 := by
  have hsub : symmDiff E B ⊆ insert i (symmDiff E A) := by
    intro j hj
    by_cases hji : j = i
    · exact mem_insert.2 (Or.inl hji)
    · refine mem_insert.2 (Or.inr ?_)
      rw [mem_symmDiff] at hj ⊢
      rw [h j hji] at hj
      exact hj
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- A gate that separates `A` gives the weighted distance to `E` at most the factor `2 u y`. -/
theorem setStep_pow_le {q y : ℝ} (hq : 1 < q) (hy : 1 ≤ y) (E A : Finset (Fin n)) (e : Gate n)
    (he : ¬(e.fst ∈ A ↔ e.snd ∈ A)) :
    setStep q e (fun B => if Transient B then y ^ (symmDiff E B).card else 0) A ≤
      2 * moveRate q * y * y ^ (symmDiff E A).card := by
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hval : ∀ (B : Finset (Fin n)) (i : Fin n), (∀ j, j ≠ i → (j ∈ B ↔ j ∈ A)) →
      (if Transient B then y ^ (symmDiff E B).card else 0) ≤ y * y ^ (symmDiff E A).card := by
    intro B i hB
    have h1 : y ^ (symmDiff E B).card ≤ y * y ^ (symmDiff E A).card := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hy (card_symmDiff_le_succ E A B i hB)
    split_ifs
    · exact h1
    · exact mul_nonneg hy0 (pow_nonneg hy0 _)
  have key : ∃ i i', (∀ j, j ≠ i → (j ∈ insert e.fst (insert e.snd A) ↔ j ∈ A)) ∧
      ∀ j, j ≠ i' → (j ∈ (A.erase e.fst).erase e.snd ↔ j ∈ A) := by
    by_cases h1 : e.fst ∈ A
    · have h2 : e.snd ∉ A := fun h2 => he (iff_of_true h1 h2)
      refine ⟨e.snd, e.fst, fun j hj => ?_, fun j hj => ?_⟩
      · simp only [mem_insert]
        constructor
        · rintro (h | h | h)
          · rw [h]
            exact h1
          · exact absurd h hj
          · exact h
        · exact fun h => Or.inr (Or.inr h)
      · simp only [mem_erase]
        constructor
        · exact fun h => h.2.2
        · exact fun h => ⟨fun h' => h2 (h' ▸ h), hj, h⟩
    · have h2 : e.snd ∈ A := by
        by_contra h2
        exact he (iff_of_false h1 h2)
      refine ⟨e.fst, e.snd, fun j hj => ?_, fun j hj => ?_⟩
      · simp only [mem_insert]
        constructor
        · rintro (h | h | h)
          · exact absurd h hj
          · rw [h]
            exact h2
          · exact h
        · exact fun h => Or.inr (Or.inr h)
      · simp only [mem_erase]
        constructor
        · exact fun h => h.2.2
        · exact fun h => ⟨hj, fun h' => h1 (h' ▸ h), h⟩
  obtain ⟨i, i', hi, hi'⟩ := key
  have h := mul_le_mul_of_nonneg_left (add_le_add (hval _ i hi) (hval _ i' hi')) (moveRate_pos hq).le
  unfold setStep
  rw [ite_eq_right he]
  refine h.trans (le_of_eq ?_)
  ring

/-- **One uniformly random edge of a connected graph.** -/
theorem stepBound_edgeStep {q y : ℝ} (hq : 1 < q) (hy : 1 ≤ y) (hϖ : 2 * moveRate q * y ≤ 1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G) {F : List (Fin n)}
    (hF : ∀ A : Finset (Fin n), cuts F A ≤ 2 * (SetChain.bd G A).card) :
    StepBound F y (fun m => Real.exp (-((1 - 2 * moveRate q * y) * m / (2 * reE G)))) (edgeStep q (reW G)) := by
  refine ⟨edgeStep_mono hq (reW_nonneg G), fun E A m _ hA hm => ?_⟩
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hEpos : (0 : ℝ) < reE G := by exact_mod_cast hE
  set Y : ℝ := y ^ (symmDiff E A).card
  set ϖ : ℝ := 2 * moveRate q * y
  have hY0 : 0 ≤ Y := pow_nonneg hy0 _
  have hterm : ∀ e : Edge n,
      reW G e * setStep q (toGate e) (fun B => if Transient B then y ^ (symmDiff E B).card else 0) A ≤
        reW G e * Y - (if IsConflict A e then reW G e else 0) * ((1 - ϖ) * Y) := by
    intro e
    have hw := reW_nonneg G e
    by_cases hc : IsConflict A e
    · have hs : ¬((toGate e).fst ∈ A ↔ (toGate e).snd ∈ A) := by
        show ¬(e.1.1 ∈ A ↔ e.1.2 ∈ A)
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun h => h2 (h.1 h1)
        · exact fun h => h1 (h.2 h2)
      rw [ite_eq_left hc]
      calc _ ≤ reW G e * (ϖ * Y) := mul_le_mul_of_nonneg_left (setStep_pow_le hq hy E A (toGate e) hs) hw
        _ = reW G e * Y - reW G e * ((1 - ϖ) * Y) := by ring
    · have hs : (toGate e).fst ∈ A ↔ (toGate e).snd ∈ A := by
        show e.1.1 ∈ A ↔ e.1.2 ∈ A
        constructor
        · intro h1
          by_contra h2
          exact hc (Or.inl ⟨h1, h2⟩)
        · intro h2
          by_contra h1
          exact hc (Or.inr ⟨h1, h2⟩)
      have hval : setStep q (toGate e) (fun B => if Transient B then y ^ (symmDiff E B).card else 0) A = Y := by
        unfold setStep
        rw [ite_eq_left hs]
        exact ite_eq_left hA
      rw [ite_eq_right hc, hval, zero_mul, sub_zero]
  have hsum : edgeStep q (reW G) (fun B => if Transient B then y ^ (symmDiff E B).card else 0) A ≤
      Y - cutW (reW G) A * ((1 - ϖ) * Y) := by
    have h1 : edgeStep q (reW G) (fun B => if Transient B then y ^ (symmDiff E B).card else 0) A ≤
        ∑ e, (reW G e * Y - (if IsConflict A e then reW G e else 0) * ((1 - ϖ) * Y)) :=
      sum_le_sum fun e _ => hterm e
    refine h1.trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, sum_reW hE, one_mul, cutW, sum_filter]
  have hcut : (m : ℝ) / (2 * reE G) ≤ cutW (reW G) A := by
    rw [cutW_reW G A, div_le_div_iff₀ (mul_pos two_pos hEpos) hEpos]
    have h1 : (m : ℝ) ≤ 2 * ((SetChain.bd G A).card : ℝ) := by exact_mod_cast hm.trans (hF A)
    calc (m : ℝ) * reE G ≤ 2 * ((SetChain.bd G A).card : ℝ) * reE G := mul_le_mul_of_nonneg_right h1 hEpos.le
      _ = ((SetChain.bd G A).card : ℝ) * (2 * reE G) := by ring
  have hϖ0 : 0 ≤ 1 - ϖ := sub_nonneg.2 hϖ
  calc edgeStep q (reW G) (fun B => if Transient B then y ^ (symmDiff E B).card else 0) A
      ≤ Y - cutW (reW G) A * ((1 - ϖ) * Y) := hsum
    _ ≤ Y - (m : ℝ) / (2 * reE G) * ((1 - ϖ) * Y) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right hcut (mul_nonneg hϖ0 hY0)) _
    _ = (-((1 - ϖ) * m / (2 * reE G)) + 1) * Y := by ring
    _ ≤ Real.exp (-((1 - ϖ) * m / (2 * reE G))) * Y :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hY0

end BlockEquilibration.Collision

end
