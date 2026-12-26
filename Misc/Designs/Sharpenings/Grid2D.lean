import Misc.Designs.Sharpenings.Grid2DStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.Isoperimetry
import Designs.Graphs.GridDBrick
import Designs.TwoCopies.ConflictCounts.FixedSchedule
import Designs.TwoCopies.ConflictCounts.WindowTools

/-!
# Strong 2-designs on the two-dimensional grid: `9 L + 9 log (L²/ε)` windows

Proofs of the propositions of `Misc/Designs/Sharpenings/Grid2DStatement.lean`. The same-direction queries are handled by the
connectivity criterion. For the mixed queries the voter model is bounded by a supermartingale for fixed windows.

## Main results

* `StrongDesign.Grid2D.matching_sqrt`: on the `L × L` grid every set `A` with `0 < |A| < L²` has a boundary matching
  `M` with `min (|A|, L² − |A|) ≤ |M|²` (rows and columns that meet both `A` and its complement).
* `StrongDesign.Grid2D.sum_le_minCharge`: a matching `M` of conflicts gives charge `≥ ∑_{i<|M|} 1/(8 √(j+i))`.
* `StrongDesign.Grid2D.ex_le_exp_minCharge`: the supermartingale.
* `twoDesignGrid2Windows`, `twoDesignGrid2Brickwork`.
-/

open Finset Real

noncomputable section

namespace StrongDesign.Grid2D

open Coins GridD RandomSchedule

variable {n q L : ℕ}

/-! ## The isoperimetric bound: lines that meet `A` and its complement -/

/-- Some direction has at least `√(min (|A|, L² − |A|))` mixed lines. -/
theorem exists_mixed_lines (A : Finset (Fin L × Fin L)) :
    ∃ i : Bool, min A.card (L * L - A.card) ≤
      (univ.filter fun j : Fin L =>
        (∃ k, (if i then (j, k) else (k, j)) ∈ A) ∧ (∃ k, (if i then (j, k) else (k, j)) ∉ A)).card ^ 2 := by
  classical
  set C : Bool → Finset (Fin L) := fun i => univ.filter fun j : Fin L =>
    (∃ k, (if i then (j, k) else (k, j)) ∈ A) ∧ (∃ k, (if i then (j, k) else (k, j)) ∉ A) with hC
  have memr : ∀ y, y ∈ C false ↔ (∃ x, (x, y) ∈ A) ∧ (∃ x, (x, y) ∉ A) := by intro y; simp [hC]
  have memc : ∀ x, x ∈ C true ↔ (∃ y, (x, y) ∈ A) ∧ (∃ y, (x, y) ∉ A) := by intro x; simp [hC]
  suffices h : min A.card (L * L - A.card) ≤ (C true).card * (C false).card ∨
      (C true).card = L ∨ (C false).card = L by
    have hcard : A.card ≤ L * L := by simpa using card_le_univ A
    rcases h with h | h | h
    · rcases le_total (C true).card (C false).card with hle | hle
      · exact ⟨false, h.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hle)⟩
      · exact ⟨true, h.trans (by rw [sq]; exact Nat.mul_le_mul_left _ hle)⟩
    · refine ⟨true, (min_le_left _ _).trans ?_⟩
      change A.card ≤ (C true).card ^ 2
      rw [h, sq]; exact hcard
    · refine ⟨false, (min_le_left _ _).trans ?_⟩
      change A.card ≤ (C false).card ^ 2
      rw [h, sq]; exact hcard
  by_cases hr : ∃ y, ∀ x, (x, y) ∈ A <;> by_cases hc : ∃ x, ∀ y, (x, y) ∈ A
  · obtain ⟨y0, hy0⟩ := hr
    obtain ⟨x0, hx0⟩ := hc
    refine Or.inl ((min_le_right _ _).trans ?_)
    have hsub : Aᶜ ⊆ C true ×ˢ C false := by
      rintro ⟨x, y⟩ h
      rw [mem_compl] at h
      exact mem_product.2 ⟨(memc x).2 ⟨⟨y0, hy0 x⟩, y, h⟩, (memr y).2 ⟨⟨x0, hx0 y⟩, x, h⟩⟩
    have := card_le_card hsub
    rwa [card_compl, card_product, Fintype.card_prod, Fintype.card_fin] at this
  · obtain ⟨y0, hy0⟩ := hr
    refine Or.inr (Or.inl ?_)
    have : C true = univ := eq_univ_of_forall fun x => (memc x).2 ⟨⟨y0, hy0 x⟩, not_forall.1 fun h => hc ⟨x, h⟩⟩
    rw [this, card_univ, Fintype.card_fin]
  · obtain ⟨x0, hx0⟩ := hc
    refine Or.inr (Or.inr ?_)
    have : C false = univ := eq_univ_of_forall fun y => (memr y).2 ⟨⟨x0, hx0 y⟩, not_forall.1 fun h => hr ⟨y, h⟩⟩
    rw [this, card_univ, Fintype.card_fin]
  · refine Or.inl ((min_le_left _ _).trans ?_)
    have hsub : A ⊆ C true ×ˢ C false := by
      rintro ⟨x, y⟩ h
      exact mem_product.2 ⟨(memc x).2 ⟨⟨y, h⟩, not_forall.1 fun h' => hc ⟨x, h'⟩⟩,
        (memr y).2 ⟨⟨x, h⟩, not_forall.1 fun h' => hr ⟨y, h'⟩⟩⟩
    have := card_le_card hsub
    rwa [card_product] at this

/-- The boundary matching on digit vectors. -/
theorem matching_sqrt_F (A : Finset (Fin 2 → Fin L)) :
    ∃ M ⊆ bdF A, PairDisj M ∧ min A.card (L * L - A.card) ≤ M.card ^ 2 := by
  classical
  set e : (Fin 2 → Fin L) ≃ Fin L × Fin L := finTwoArrowEquiv (Fin L) with he
  obtain ⟨i, hi⟩ := exists_mixed_lines (A.map e.toEmbedding)
  rw [card_map] at hi
  set C := univ.filter fun j : Fin L => (∃ k, (if i then (j, k) else (k, j)) ∈ A.map e.toEmbedding) ∧
    (∃ k, (if i then (j, k) else (k, j)) ∉ A.map e.toEmbedding) with hC
  set d : Fin 2 := if i then 1 else 0 with hd
  set o : Fin 2 := if i then 0 else 1 with ho
  have hod : o ≠ d := by rw [ho, hd]; cases i <;> decide
  have hline : ∀ j k : Fin L, Function.update (fun _ : Fin 2 => j) d k =
      e.symm (if i then (j, k) else (k, j)) := by
    intro j k
    rw [Equiv.eq_symm_apply, he, finTwoArrowEquiv_apply, hd]
    cases i <;> simp [Function.update]
  have hmem : ∀ j k : Fin L, Function.update (fun _ : Fin 2 => j) d k ∈ A ↔
      (if i then (j, k) else (k, j)) ∈ A.map e.toEmbedding := by
    intro j k
    rw [hline, mem_map_equiv]
  have hex : ∀ j : C, ∃ p ∈ bdF A, p.1 o = j.1 ∧ p.2 o = j.1 := by
    intro j
    obtain ⟨⟨k1, h1⟩, k2, h2⟩ := (mem_filter.1 j.2).2
    obtain ⟨p, hp, k, k', hk, hk'⟩ := line_edge A (fun _ => j.1) d ⟨k1, (hmem _ _).2 h1⟩
      ⟨k2, fun h => h2 ((hmem _ _).1 h)⟩
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hk, Function.update_of_ne hod]
    · rw [hk', Function.update_of_ne hod]
  choose p hp h1 h2 using hex
  have hdisj : ∀ j j' : C, j ≠ j' → Disjoint ({(p j).1, (p j).2} : Finset (Fin 2 → Fin L))
      {(p j').1, (p j').2} := by
    intro j j' hne
    rw [disjoint_left]
    intro z hz hz'
    have a : z o = j.1 := by
      rcases mem_insert.1 hz with h | h
      · rw [h]; exact h1 j
      · rw [mem_singleton.1 h]; exact h2 j
    have b : z o = j'.1 := by
      rcases mem_insert.1 hz' with h | h
      · rw [h]; exact h1 j'
      · rw [mem_singleton.1 h]; exact h2 j'
    exact hne (Subtype.ext (a.symm.trans b))
  have hinj : Function.Injective p := by
    intro j j' h
    have a := h1 j
    rw [h, h1 j'] at a
    exact Subtype.ext a.symm
  refine ⟨C.attach.image p, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    exact hp j
  · intro x hx y hy hne
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j', -, rfl⟩ := mem_image.1 hy
    exact hdisj j j' fun h => hne (by rw [h])
  · rw [card_image_of_injective _ hinj, card_attach]
    exact hi

/-- Every grid window has, from every non-absorbed `A`, a matching `M` of conflicts with
`min (|A|, n − |A|) ≤ |M|²`. -/
theorem matching_sqrt (hL : 2 ≤ L) (B : List (Edge (L ^ 2))) (hB : IsGridDWindow L 2 B) :
    MatchingBound (L ^ 2) (fun s => Real.sqrt s) B := by
  classical
  intro A hA
  have hn : 2 ≤ L ^ 2 := hL.trans (le_self_pow (by omega) (by omega))
  have : Nonempty (Edge (L ^ 2)) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  choose! g hgB hgS using hB.2
  obtain ⟨M, hMs, hMd, hMc⟩ := matching_sqrt_F
    (A.map (finFunctionFinEquiv (m := L) (n := 2)).symm.toEmbedding)
  rw [card_map, ← sq] at hMc
  set E := finFunctionFinEquiv (m := L) (n := 2) with hE
  have hpair : ∀ p ∈ M, ({(g (E p.1) (E p.2)).1.1, (g (E p.1) (E p.2)).1.2} : Finset (Fin (L ^ 2))) =
        {E p.1, E p.2} ∧ g (E p.1) (E p.2) ∈ B ∧ IsConflict A (g (E p.1) (E p.2)) := by
    intro p hp
    have h := (mem_filter.1 (hMs hp)).2
    rw [mem_map_equiv, mem_map_equiv, Equiv.symm_symm] at h
    have hadj : gridDAdj L 2 (E p.1) (E p.2) := by
      rw [gridDAdj_iff]
      simpa [hE] using h.2.2
    have hs := hgS _ _ hadj
    unfold edgeSym at hs
    refine ⟨?_, hgB _ _ hadj, ?_⟩
    · rcases Sym2.eq_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b]
      · rw [a, b, pair_comm]
    · unfold IsConflict
      rcases Sym2.eq_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
      · left; rw [a, b]; exact ⟨h.1, h.2.1⟩
      · right; rw [a, b]; exact ⟨h.2.1, h.1⟩
  have hdisj : ∀ p ∈ M, ∀ p' ∈ M, p ≠ p' →
      Disjoint ({E p.1, E p.2} : Finset (Fin (L ^ 2))) {E p'.1, E p'.2} := by
    intro p hp p' hp' hne
    have hi : ∀ a b : Fin 2 → Fin L, ({E a, E b} : Finset (Fin (L ^ 2))) =
        ({a, b} : Finset (Fin 2 → Fin L)).image E := by
      intro a b; rw [image_insert, image_singleton]
    rw [hi, hi, disjoint_image E.injective]
    exact hMd p hp p' hp' hne
  have hinj : Set.InjOn (fun p : (Fin 2 → Fin L) × (Fin 2 → Fin L) => g (E p.1) (E p.2)) M := by
    intro p hp p' hp' h
    by_contra hne
    have hd := hdisj p hp p' hp' hne
    simp only at h
    rw [← (hpair p hp).1, ← (hpair p' hp').1, h] at hd
    simp at hd
  refine ⟨M.image fun p => g (E p.1) (E p.2), ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact (hpair p hp).2.1
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact (hpair p hp).2.2
  · intro e he e' he' hee'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    obtain ⟨p', hp', rfl⟩ := mem_image.1 he'
    rw [(hpair p hp).1, (hpair p' hp').1]
    exact hdisj p hp p' hp' fun h => hee' (by rw [h])
  · rw [card_image_of_injOn hinj, Real.sqrt_le_left (Nat.cast_nonneg _)]
    exact_mod_cast hMc

/-! ## The charge of a matching -/

/-- The smaller side of a set of `k` sites. -/
def side (n k : ℕ) : ℕ := min k (n - k)

/-- The charge profile `g k = 8 √(min (k, n − k))`. -/
def gprof (n k : ℕ) : ℝ := 8 * Real.sqrt (side n k)

theorem minCharge_nonneg {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (S : List (Edge n)) (D : Finset (Fin n)) :
    0 ≤ minCharge g S D := by
  induction S generalizing D with
  | nil => exact le_rfl
  | cons e S ih =>
    simp only [minCharge]
    split_ifs
    · exact add_nonneg (div_nonneg zero_le_one (hg _)) (le_min (ih _) (ih _))
    · exact ih _

theorem gprof_nonneg (k : ℕ) : 0 ≤ gprof n k := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- A conflict has two distinct endpoints, one in `D` and one outside; the two outcomes have `|D| ± 1` sites. -/
theorem conflict_cards {D : Finset (Fin n)} {e : Edge n} (h : IsConflict D e) :
    (step D e true).card = D.card + 1 ∧ (step D e false).card + 1 = D.card ∧ 1 ≤ D.card ∧ D.card + 1 ≤ n := by
  have main : ∀ a b : Fin n, a ∈ D → b ∉ D → (insert a (insert b D)).card = D.card + 1 ∧
      ((D.erase a).erase b).card + 1 = D.card ∧ 1 ≤ D.card ∧ D.card + 1 ≤ n := by
    intro a b ha hb
    have h1 : 0 < D.card := card_pos.2 ⟨a, ha⟩
    have h2 : (insert b D).card = D.card + 1 := card_insert_of_notMem hb
    have h3 : (insert b D).card ≤ n := by simpa using card_le_univ (insert b D)
    refine ⟨by rw [insert_eq_of_mem (mem_insert_of_mem ha), h2], ?_, h1, by omega⟩
    rw [erase_eq_of_notMem (fun h => hb (mem_of_mem_erase h)), card_erase_of_mem ha]
    omega
  rw [step_true h, step_false h]
  have h' : (e.1.1 ∈ D ∧ e.1.2 ∉ D) ∨ (e.1.1 ∉ D ∧ e.1.2 ∈ D) := h
  rcases h' with ⟨a, b⟩ | ⟨a, b⟩
  · exact main _ _ a b
  · rw [insert_comm, erase_right_comm]
    exact main _ _ b a

/-- Each outcome of a conflict changes exactly one site of the gate. -/
theorem exists_changed {D : Finset (Fin n)} {e : Edge n} (h : IsConflict D e) (β : Bool) :
    ∃ z, (z = e.1.1 ∨ z = e.1.2) ∧ ∀ x, x ≠ z → (x ∈ step D e β ↔ x ∈ D) := by
  have h' : (e.1.1 ∈ D ∧ e.1.2 ∉ D) ∨ (e.1.1 ∉ D ∧ e.1.2 ∈ D) := h
  cases β
  · rw [step_false h]
    rcases h' with ⟨a, b⟩ | ⟨a, b⟩
    · refine ⟨e.1.1, Or.inl rfl, fun x hx => ?_⟩
      rw [mem_erase, mem_erase]
      exact ⟨fun m => m.2.2, fun m => ⟨fun c => b (c ▸ m), hx, m⟩⟩
    · refine ⟨e.1.2, Or.inr rfl, fun x hx => ?_⟩
      rw [mem_erase, mem_erase]
      exact ⟨fun m => m.2.2, fun m => ⟨hx, fun c => a (c ▸ m), m⟩⟩
  · rw [step_true h]
    rcases h' with ⟨a, b⟩ | ⟨a, b⟩
    · refine ⟨e.1.2, Or.inr rfl, fun x hx => ?_⟩
      rw [mem_insert, mem_insert]
      refine ⟨?_, fun m => Or.inr (Or.inr m)⟩
      rintro (c | c | m)
      exacts [c ▸ a, absurd c hx, m]
    · refine ⟨e.1.1, Or.inl rfl, fun x hx => ?_⟩
      rw [mem_insert, mem_insert]
      refine ⟨?_, fun m => Or.inr (Or.inr m)⟩
      rintro (c | c | m)
      exacts [absurd c hx, c ▸ b, m]

/-- A matching `M` of conflicts gives charge at least `∑_{i < |M|} 1/(8 √(j + i))`: each outcome of a conflict changes
one site, so it spoils at most one edge of `M`. -/
theorem sum_le_minCharge (S : List (Edge n)) (D : Finset (Fin n)) (M : Finset (Edge n)) (j : ℕ)
    (hS : ∀ e ∈ M, e ∈ S) (hc : ∀ e ∈ M, IsConflict D e)
    (hd : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
      Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n)))
    (hj : side n D.card ≤ j) :
    ∑ i ∈ range M.card, 1 / (8 * Real.sqrt ((j + i : ℕ) : ℝ)) ≤ minCharge (gprof n) S D := by
  induction S generalizing D M j with
  | nil =>
    have : M = ∅ := eq_empty_of_forall_notMem fun e he => List.not_mem_nil (hS e he)
    simp [this, minCharge]
  | cons e S ih =>
    by_cases he : IsConflict D e
    swap
    · rw [minCharge, ite_eq_right he]
      refine ih D M j (fun f hf => ?_) hc hd hj
      rcases List.mem_cons.1 (hS f hf) with h | h
      · exact absurd (h ▸ hc f hf) he
      · exact h
    rcases Nat.eq_zero_or_pos M.card with h0 | h0
    · rw [h0, sum_range_zero]
      exact minCharge_nonneg gprof_nonneg _ _
    obtain ⟨N, hN⟩ : ∃ N, M.card = N + 1 := ⟨M.card - 1, by omega⟩
    obtain ⟨c1, c2, c3, c4⟩ := conflict_cards he
    have key : ∀ β : Bool, ∑ i ∈ range N, 1 / (8 * Real.sqrt ((j + 1 + i : ℕ) : ℝ)) ≤
        minCharge (gprof n) S (step D e β) := by
      intro β
      obtain ⟨z, hz, hmem⟩ := exists_changed he β
      set M' := M.filter fun f => z ≠ f.1.1 ∧ z ≠ f.1.2 with hM'
      have hcard : N ≤ M'.card := by
        have hbad : (M.filter fun f => ¬ (z ≠ f.1.1 ∧ z ≠ f.1.2)).card ≤ 1 := by
          refine card_le_one.2 fun a ha b hb => ?_
          by_contra hab
          have hza : ∀ f ∈ M.filter (fun f => ¬ (z ≠ f.1.1 ∧ z ≠ f.1.2)), z ∈ ({f.1.1, f.1.2} : Finset (Fin n)) := by
            intro f hf
            have := (mem_filter.1 hf).2
            rw [mem_insert, mem_singleton]
            tauto
          exact disjoint_left.1 (hd a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 hab) (hza a ha) (hza b hb)
        have := card_filter_add_card_filter_not (s := M) fun f => z ≠ f.1.1 ∧ z ≠ f.1.2
        rw [← hM'] at this
        omega
      have hsub : ∀ f ∈ M', f ∈ M := fun f hf => (mem_filter.1 hf).1
      have h := ih (step D e β) M' (j + 1) (fun f hf => ?_) (fun f hf => ?_)
        (fun a ha b hb => hd a (hsub a ha) b (hsub b hb)) (by
          unfold side at hj ⊢
          cases β <;> omega)
      · refine le_trans ?_ h
        exact sum_le_sum_of_subset_of_nonneg (range_mono hcard) fun i _ _ =>
          div_nonneg zero_le_one (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      · rcases List.mem_cons.1 (hS f (hsub f hf)) with h | h
        · have := (mem_filter.1 hf).2
          rcases hz with rfl | rfl
          · exact absurd (by rw [h]) this.1
          · exact absurd (by rw [h]) this.2
        · exact h
      · have hz' := (mem_filter.1 hf).2
        have h1 := hmem f.1.1 (Ne.symm hz'.1)
        have h2 := hmem f.1.2 (Ne.symm hz'.2)
        unfold IsConflict
        rw [h1, h2]
        exact hc f (hsub f hf)
    rw [minCharge, ite_eq_left he, ← step_true he, ← step_false he, hN, sum_range_succ', add_comm]
    refine add_le_add ?_ (le_min ?_ ?_)
    · have h1 : 1 ≤ side n D.card := by unfold side; omega
      have h2 : (0 : ℝ) < Real.sqrt (side n D.card) := Real.sqrt_pos.2 (by exact_mod_cast h1)
      unfold gprof
      rw [add_zero]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hj)) (by norm_num))
    · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (key true)
      rw [show j + (i + 1) = j + 1 + i by omega]
    · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (key false)
      rw [show j + (i + 1) = j + 1 + i by omega]

/-- Every grid window has guaranteed charge at least `1/9`. -/
theorem ninth_le_minCharge (hL : 2 ≤ L) (B : List (Edge (L ^ 2))) (hB : IsGridDWindow L 2 B)
    (D : Finset (Fin (L ^ 2))) (hD : ¬ Absorbed D) : 1 / 9 ≤ minCharge (gprof (L ^ 2)) B D := by
  obtain ⟨M, m1, m2, m3, m4⟩ := matching_sqrt hL B hB D hD
  have hm : 1 ≤ side (L ^ 2) D.card := by
    have h0 : D.card ≠ 0 := fun h => hD (Or.inl (card_eq_zero.1 h))
    have h1 : D.card ≠ L ^ 2 := fun h => hD (Or.inr (card_eq_iff_eq_univ D |>.1 (by simpa using h)))
    have h2 : D.card ≤ L ^ 2 := by simpa using card_le_univ D
    unfold side; omega
  set m := side (L ^ 2) D.card with hmdef
  set N := M.card with hNdef
  have hmN : m ≤ N ^ 2 := by
    have : Real.sqrt (m : ℝ) ≤ N := m4
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)] at this
    exact_mod_cast this
  have hN : 1 ≤ N := by
    by_contra h
    have : N = 0 := by omega
    rw [this] at hmN
    simp at hmN
    omega
  refine le_trans ?_ (sum_le_minCharge B D M m m1 m2 m3 le_rfl)
  rw [← hNdef]
  have hs : (0 : ℝ) < Real.sqrt ((m + N - 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m + N - 1))
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h9 : 8 * Real.sqrt ((m + N - 1 : ℕ) : ℝ) ≤ 9 * N := by
    have hle : ((m + N - 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 + N - 1 := by
      have : ((m + N - 1 : ℕ) : ℝ) = (m : ℝ) + N - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have h' : (m : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hmN
      linarith only [this, h']
    have : Real.sqrt ((m + N - 1 : ℕ) : ℝ) ≤ 9 * N / 8 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith only [hle, sq_nonneg (17 * (N : ℝ) - 32)]
    linarith only [this]
  calc (1 : ℝ) / 9 ≤ (N : ℝ) * (1 / (8 * Real.sqrt ((m + N - 1 : ℕ) : ℝ))) := by
        rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith only [h9]
    _ = ∑ _i ∈ range N, 1 / (8 * Real.sqrt ((m + N - 1 : ℕ) : ℝ)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range N, 1 / (8 * Real.sqrt ((m + i : ℕ) : ℝ)) := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_range.1 hi
        have h0 : (0 : ℝ) < Real.sqrt ((m + i : ℕ) : ℝ) :=
          Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m + i))
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m + i ≤ m + N - 1)))
            (by norm_num))

/-! ## The weights -/

/-- The scalar inequality behind the supermartingale, for `p = 4/5`, from bounds on the three exponentials. -/
private theorem combine {p x y c U V W : ℝ} (hp : 4 / 5 ≤ p) (hxy : -x ≤ y) (hU : Real.exp (-x) ≤ U)
    (hV : Real.exp y ≤ V) (hW : W ≤ Real.exp (-c)) (h : 4 / 5 * U + 1 / 5 * V ≤ W) :
    p * Real.exp (-x) + (1 - p) * Real.exp y ≤ Real.exp (-c) := by
  have hle : Real.exp (-x) ≤ Real.exp y := Real.exp_le_exp.2 hxy
  have h45 : p * Real.exp (-x) + (1 - p) * Real.exp y ≤ 4 / 5 * Real.exp (-x) + 1 / 5 * Real.exp y := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hle)]
  linarith only [h45, hU, hV, hW, h]

private theorem exp_neg_le_quad {x z : ℝ} (hz : 0 ≤ z) (hzx : z ≤ x) : Real.exp (-x) ≤ 1 - z + z ^ 2 / 2 := by
  refine (Real.exp_le_exp.2 (neg_le_neg hzx)).trans ?_
  have h := Real.quadratic_le_exp_of_nonneg hz
  have h0 : 0 ≤ 1 - z + z ^ 2 / 2 := by nlinarith only [sq_nonneg (z - 1)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos z)]
  nlinarith only [mul_le_mul_of_nonneg_left h h0, pow_nonneg hz 4]

private theorem exp_le_cubic {y w : ℝ} (hy : 0 ≤ y) (hyw : y ≤ w) (hw : w ≤ 1 / 4) :
    Real.exp y ≤ 1 + w + w ^ 2 / 2 + w ^ 3 / 4 := by
  refine (Real.exp_le_exp.2 hyw).trans ?_
  have hw0 : 0 ≤ w := hy.trans hyw
  have := Real.exp_bound' hw0 (by linarith only [hw]) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith only [this, pow_nonneg hw0 3]

private theorem cubic_le_exp_neg {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    1 - c + c ^ 2 / 2 - c ^ 3 / 6 - c ^ 4 * (5 / 96) ≤ Real.exp (-c) := by
  have := Real.exp_bound (x := -c) (by rwa [abs_neg, abs_of_nonneg h0]) (n := 4) (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at this
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  have := (abs_le.1 this).1
  nlinarith only [this]

/-- The exponent `a(m) = 1/(3 √(m + 1))` at a set with smaller side `m ≥ 1`. -/
def av (m : ℕ) : ℝ := 1 / (3 * Real.sqrt (m + 1))

theorem av_nonneg (m : ℕ) : 0 ≤ av m := by unfold av; positivity

theorem av_anti {m m' : ℕ} (h : m ≤ m') : av m' ≤ av m := by
  unfold av
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ h)

private theorem sqrt2_bounds : 1.41421 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.41422 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), by rw [Real.sqrt_le_left (by norm_num)]; norm_num⟩

private theorem sqrt3_bounds : 1.732 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.7321 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), by rw [Real.sqrt_le_left (by norm_num)]; norm_num⟩

private theorem av_one : 0.2357 ≤ av 1 ∧ av 1 ≤ 0.23571 := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  have e : av 1 = 1 / (3 * Real.sqrt 2) := by unfold av; norm_num
  rw [e]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith only [b]
  · rw [div_le_iff₀ (by positivity)]; linarith only [a]

private theorem av_two : 0.19244 ≤ av 2 ∧ av 2 ≤ 0.1925 := by
  obtain ⟨a, b⟩ := sqrt3_bounds
  have e : av 2 = 1 / (3 * Real.sqrt 3) := by unfold av; norm_num
  rw [e]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith only [b]
  · rw [div_le_iff₀ (by positivity)]; linarith only [a]

/-- Smaller side `1`, from a set of one site: the step down leads to the empty set. -/
private theorem step_one {p : ℝ} (hp : 4 / 5 ≤ p) :
    p * Real.exp (-av 1) + (1 - p) * Real.exp 0 ≤ Real.exp (-(1 / 8)) := by
  obtain ⟨a, b⟩ := av_one
  refine combine hp (by linarith only [a]) (exp_neg_le_quad (z := 0.2357) (by norm_num) a)
    Real.exp_zero.le (W := 1 - 1 / 8) (by linarith only [Real.add_one_le_exp (-(1 / 8) : ℝ)]) (by norm_num)

/-- Smaller side `1`, from all sites but one. -/
private theorem step_top {p : ℝ} (hp : 4 / 5 ≤ p) :
    p * Real.exp (-av 1) + (1 - p) * Real.exp (av 2) ≤ Real.exp (-(1 / 8)) := by
  obtain ⟨a, b⟩ := av_one
  obtain ⟨c, d⟩ := av_two
  refine combine hp (by linarith only [a, c]) (exp_neg_le_quad (z := 0.2357) (by norm_num) a)
    (exp_le_cubic (w := 0.1925) (av_nonneg _) d (by norm_num))
    (cubic_le_exp_neg (by norm_num) (by norm_num)) (by norm_num)

/-- Smaller side `2`. -/
private theorem step_two {p y : ℝ} (hp : 4 / 5 ≤ p) (hy0 : 0 ≤ y) (hy : y ≤ av 1) :
    p * Real.exp (-av 2) + (1 - p) * Real.exp y ≤ Real.exp (-(1 / (8 * Real.sqrt 2))) := by
  obtain ⟨a, b⟩ := av_one
  obtain ⟨c, d⟩ := av_two
  obtain ⟨s, t⟩ := sqrt2_bounds
  have c0 : (0.08838 : ℝ) ≤ 1 / (8 * Real.sqrt 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [t]
  have c1 : 1 / (8 * Real.sqrt 2) ≤ (0.08839 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith only [s]
  set k := 1 / (8 * Real.sqrt 2)
  have hk0 : 0 ≤ k := by linarith only [c0]
  refine combine hp (by linarith only [c, hy0]) (exp_neg_le_quad (z := 0.19244) (by norm_num) c)
    (exp_le_cubic (w := 0.23571) hy0 (hy.trans b) (by norm_num))
    (cubic_le_exp_neg hk0 (by linarith only [c1])) ?_
  have h2 : (0.08838 : ℝ) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by norm_num) c0 2
  have h3 : k ^ 3 ≤ 0.08839 ^ 3 := pow_le_pow_left₀ hk0 c1 3
  have h4 : k ^ 4 ≤ 0.08839 ^ 4 := pow_le_pow_left₀ hk0 c1 4
  norm_num at h2 h3 h4 ⊢
  linarith only [h2, h3, h4, c1]

/-- Smaller side `m ≥ 3`. -/
private theorem step_big {p y : ℝ} (hp : 4 / 5 ≤ p) {m : ℕ} (hm : 3 ≤ m) (hy0 : 0 ≤ y) (hy : y ≤ av (m - 1)) :
    p * Real.exp (-av m) + (1 - p) * Real.exp y ≤ Real.exp (-(1 / (8 * Real.sqrt m))) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set s := Real.sqrt m with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith only [hm'])
  have hs2 : s ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs17 : 1.732 ≤ s := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hm'])
  set t := 1 / s with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 0.578 := by
    rw [ht, div_le_iff₀ hs0]; linarith only [hs17]
  have hx : 0.866 * t / 3 ≤ av m := by
    have h1 : Real.sqrt (m + 1) ≤ s / 0.866 := by
      rw [Real.sqrt_le_left (by positivity), div_pow, hs2]
      rw [le_div_iff₀ (by norm_num)]
      nlinarith only [hm']
    have h2 : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.2 (by positivity)
    unfold av
    have e : 0.866 * t / 3 = 1 / (3 * (s / 0.866)) := by rw [ht]; field_simp
    rw [e]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [h1])
  have hyt : y ≤ t / 3 := by
    refine hy.trans ?_
    have e : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    unfold av
    rw [e, ← hs, ht, div_div, mul_comm]
  have hc : 1 / (8 * s) = t / 8 := by rw [ht, div_div, mul_comm]
  rw [hc]
  refine combine hp (by linarith only [av_nonneg m, hy0]) (exp_neg_le_quad (by positivity) hx)
    (exp_le_cubic hy0 hyt (by linarith only [ht1])) (W := 1 - t / 8)
    (by linarith only [Real.add_one_le_exp (-(t / 8))]) ?_
  have h2 : t ^ 2 ≤ 0.578 * t := by nlinarith only [ht0, ht1]
  have h3 : t ^ 3 ≤ 0.578 * t ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)]
  nlinarith only [h2, h3, ht0]

/-- The exponents `a_k`, with `a_0 = 0`. -/
def slope (n k : ℕ) : ℝ := if k = 0 then 0 else av (side n k)

/-- The weight `F k = exp (∑_{k ≤ j < n} a_j)`. -/
def weight (n k : ℕ) : ℝ := Real.exp (∑ j ∈ Ico k n, slope n j)

theorem slope_nonneg (k : ℕ) : 0 ≤ slope n k := by
  unfold slope; split_ifs
  exacts [le_rfl, av_nonneg _]

theorem one_le_weight (k : ℕ) : 1 ≤ weight n k := Real.one_le_exp (sum_nonneg fun _ _ => slope_nonneg _)

theorem weight_step {p : ℝ} (hp : 4 / 5 ≤ p) (hn : 4 ≤ n) {k : ℕ} (h1 : 1 ≤ k) (hk : k < n) :
    p * weight n (k + 1) + (1 - p) * weight n (k - 1) ≤ Real.exp (-(1 / gprof n k)) * weight n k := by
  have e1 : weight n (k - 1) = Real.exp (slope n (k - 1)) * weight n k := by
    unfold weight
    rw [sum_eq_sum_Ico_succ_bot (by omega : k - 1 < n), Real.exp_add, show k - 1 + 1 = k by omega]
  have e2 : weight n (k + 1) = Real.exp (-slope n k) * weight n k := by
    unfold weight
    rw [sum_eq_sum_Ico_succ_bot hk, ← Real.exp_add, neg_add_cancel_left]
  have key : p * Real.exp (-slope n k) + (1 - p) * Real.exp (slope n (k - 1)) ≤ Real.exp (-(1 / gprof n k)) := by
    have hk0 : slope n k = av (side n k) := by unfold slope; rw [ite_eq_right (by omega)]
    have hm : 1 ≤ side n k := by unfold side; omega
    have hy : 2 ≤ k → slope n (k - 1) = av (side n (k - 1)) := by
      intro h; unfold slope; rw [ite_eq_right (by omega)]
    have hprev : side n k - 1 ≤ side n (k - 1) := by unfold side; omega
    unfold gprof
    rw [hk0]
    rcases (by omega : side n k = 1 ∨ side n k = 2 ∨ 3 ≤ side n k) with h | h | h
    · rw [h, Nat.cast_one, Real.sqrt_one, mul_one]
      rcases (by omega : k = 1 ∨ 2 ≤ k) with h' | h'
      · have : slope n (k - 1) = 0 := by unfold slope; rw [ite_eq_left (by omega)]
        rw [this]
        exact step_one hp
      · have : side n (k - 1) = 2 := by unfold side at h ⊢; omega
        rw [hy h', this]
        exact step_top hp
    · have h' : 2 ≤ k := by unfold side at h; omega
      rw [h, Nat.cast_ofNat, hy h']
      exact step_two hp (av_nonneg _) (av_anti (by omega))
    · have h' : 2 ≤ k := by unfold side at h; omega
      rw [hy h']
      exact step_big hp h (av_nonneg _) (av_anti hprev)
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_right key (show 0 ≤ weight n k from (Real.exp_pos _).le)
  refine le_trans (le_of_eq ?_) this
  ring

/-! ## The supermartingale -/

/-- `Phi V = F |V|`, and `0` once `V` is absorbed. -/
def pot (V : Finset (Fin n)) : ℝ := if Absorbed V then 0 else weight n V.card

theorem pot_nonneg (V : Finset (Fin n)) : 0 ≤ pot V := by
  unfold pot weight; split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem pot_le_weight (V : Finset (Fin n)) : pot V ≤ weight n V.card := by
  unfold pot; split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem notAbs_le_pot (V : Finset (Fin n)) : notAbs V ≤ pot V := by
  unfold notAbs pot; split_ifs
  exacts [le_rfl, one_le_weight _]

theorem ex_le_exp_minCharge (hq : 2 ≤ q) (hn : 4 ≤ n) (S : List (Edge n)) (D : Finset (Fin n)) :
    ex q S D pot ≤ Real.exp (-minCharge (gprof n) S D) * pot D := by
  induction S generalizing D with
  | nil => simp [minCharge]
  | cons e S ih =>
    by_cases hD : Absorbed D
    · rw [ex_of_absorbed q _ hD]
      have : pot D = 0 := by unfold pot; rw [ite_eq_left hD]
      rw [this, mul_zero]
    by_cases hc : IsConflict D e
    swap
    · rw [ex_cons, step_of_not_conflict hc, step_of_not_conflict hc, minCharge, ite_eq_right hc]
      exact le_of_eq_of_le (by ring) (ih D)
    obtain ⟨c1, c2, c3, c4⟩ := conflict_cards hc
    have hp : 4 / 5 ≤ coefP q := by
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      unfold coefP
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [h2]
    have hDw : pot D = weight n D.card := by unfold pot; rw [ite_eq_right hD]
    set m0 := minCharge (gprof n) S (step D e true) with hm0
    set m1 := minCharge (gprof n) S (step D e false) with hm1
    have hb : ∀ β, min m0 m1 ≤ minCharge (gprof n) S (step D e β) →
        ex q S (step D e β) pot ≤ Real.exp (-min m0 m1) * weight n (step D e β).card := by
      intro β h
      exact (ih _).trans (mul_le_mul (Real.exp_le_exp.2 (neg_le_neg h)) (pot_le_weight _) (pot_nonneg _)
        (Real.exp_pos _).le)
    have hw := weight_step hp hn c3 (by omega : D.card < n)
    rw [← c1, show D.card - 1 = (step D e false).card by omega] at hw
    rw [ex_cons, minCharge, ite_eq_left hc, ← step_true hc, ← step_false hc, ← hm0, ← hm1, hDw, neg_add,
      Real.exp_add]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hb true (min_le_left _ _)) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (hb false (min_le_right _ _)) (one_sub_coefP_nonneg q))).trans ?_
    have := mul_le_mul_of_nonneg_left hw (Real.exp_pos (-min m0 m1)).le
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))

/-! ## Windows -/

theorem ex_pot_le (hq : 2 ≤ q) (hn : 4 ≤ n) (S : List (Edge n)) (D : Finset (Fin n)) :
    ex q S D pot ≤ pot D := by
  refine (ex_le_exp_minCharge hq hn S D).trans (mul_le_of_le_one_left (pot_nonneg _) ?_)
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (minCharge_nonneg gprof_nonneg _ _))

theorem ex_pot_window_le (hq : 2 ≤ q) (hL : 2 ≤ L) (B : List (Edge (L ^ 2))) (hB : IsGridDWindow L 2 B)
    (D : Finset (Fin (L ^ 2))) : ex q B D pot ≤ Real.exp (-(1 / 9)) * pot D := by
  have hn : 4 ≤ L ^ 2 := by nlinarith only [hL]
  by_cases hD : Absorbed D
  · rw [ex_of_absorbed q _ hD]
    have : pot D = 0 := by unfold pot; rw [ite_eq_left hD]
    rw [this, mul_zero]
  refine (ex_le_exp_minCharge hq hn B D).trans (mul_le_mul_of_nonneg_right ?_ (pot_nonneg _))
  exact Real.exp_le_exp.2 (neg_le_neg (ninth_le_minCharge hL B hB D hD))

theorem ex_pot_windows_le (hq : 2 ≤ q) (hL : 2 ≤ L) : ∀ (R : ℕ) (Bw G : Fin R → List (Edge (L ^ 2))),
    (∀ k, IsGridDWindow L 2 (Bw k)) → ∀ D : Finset (Fin (L ^ 2)),
      ex q (List.ofFn fun k => Bw k ++ G k).flatten D pot ≤ Real.exp (-(R / 9)) * pot D
  | 0, _, _, _, D => by simp
  | R + 1, Bw, G, h, D => by
    have hn : 4 ≤ L ^ 2 := by nlinarith only [hL]
    have ih := ex_pot_windows_le hq hL R (fun k => Bw k.succ) (fun k => G k.succ) fun k => h k.succ
    rw [List.ofFn_succ, List.flatten_cons, List.append_assoc, ex_append]
    set T := (List.ofFn fun k : Fin R => Bw k.succ ++ G k.succ).flatten
    have h1 : ∀ V, ex q (G 0 ++ T) V pot ≤ Real.exp (-(R / 9)) * pot V := by
      intro V
      rw [ex_append]
      refine (ex_mono q _ _ ih).trans ?_
      rw [ex_smul]
      exact mul_le_mul_of_nonneg_left (ex_pot_le hq hn _ _) (Real.exp_pos _).le
    refine (ex_mono q _ _ h1).trans ?_
    rw [ex_smul]
    refine (mul_le_mul_of_nonneg_left (ex_pot_window_le hq hL _ (h 0) D) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-! ## The starting weight -/

private theorem sum_inv_sqrt_le (h : ℕ) :
    ∑ s ∈ Ico 1 (h + 1), 1 / Real.sqrt (s + 1) ≤ 2 * (Real.sqrt (h + 1) - 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_Ico_succ_top (by omega)]
    have ha : 0 ≤ Real.sqrt ((h : ℝ) + 1) := Real.sqrt_nonneg _
    have hb : 0 < Real.sqrt ((h : ℝ) + 1 + 1) := Real.sqrt_pos.2 (by positivity)
    have a2 : Real.sqrt ((h : ℝ) + 1) ^ 2 = h + 1 := Real.sq_sqrt (by positivity)
    have b2 : Real.sqrt ((h : ℝ) + 1 + 1) ^ 2 = h + 1 + 1 := Real.sq_sqrt (by positivity)
    have key : 1 / Real.sqrt ((h : ℝ) + 1 + 1) ≤
        2 * (Real.sqrt ((h : ℝ) + 1 + 1) - Real.sqrt ((h : ℝ) + 1)) := by
      rw [div_le_iff₀ hb]
      nlinarith only [sq_nonneg (Real.sqrt ((h : ℝ) + 1 + 1) - Real.sqrt ((h : ℝ) + 1)), a2, b2]
    push_cast
    linarith only [ih, key]

theorem weight_one_le (hL : 2 ≤ L) : weight (L ^ 2) 1 ≤ Real.exp L := by
  refine Real.exp_le_exp.2 ?_
  set n := L ^ 2 with hn
  set h := n / 2 with hh
  set f : ℕ → ℝ := fun s => 1 / Real.sqrt (s + 1) with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have h1 : ∑ j ∈ Ico 1 n, slope n j = (∑ j ∈ Ico 1 n, f (side n j)) / 3 := by
    rw [sum_div]
    refine sum_congr rfl fun j hj => ?_
    have := (mem_Ico.1 hj).1
    unfold slope av
    rw [ite_eq_right (by omega), hf, div_div, mul_comm]
  have h2 : ∑ j ∈ Ico 1 n, f (side n j) ≤ ∑ s ∈ Ico 1 (h + 1), f s + ∑ s ∈ Ico 1 (h + 1), f s := by
    have hsub : Ico 1 n ⊆ Ico 1 (h + 1) ∪ (Ico 1 (h + 1)).image fun s => n - s := by
      intro j hj
      rw [mem_Ico] at hj
      rw [mem_union, mem_image]
      by_cases hjh : j < h + 1
      · exact Or.inl (mem_Ico.2 ⟨hj.1, hjh⟩)
      · exact Or.inr ⟨n - j, mem_Ico.2 (by omega), by omega⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf0 _).trans ?_
    have hun := sum_union_inter (s₁ := Ico 1 (h + 1)) (s₂ := (Ico 1 (h + 1)).image fun s => n - s)
      (f := fun j => f (side n j))
    have hin : 0 ≤ ∑ j ∈ Ico 1 (h + 1) ∩ (Ico 1 (h + 1)).image (fun s => n - s), f (side n j) :=
      sum_nonneg fun _ _ => hf0 _
    have a : ∑ j ∈ Ico 1 (h + 1), f (side n j) = ∑ s ∈ Ico 1 (h + 1), f s := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_Ico] at hj
      rw [show side n j = j by unfold side; omega]
    have b : ∑ j ∈ (Ico 1 (h + 1)).image (fun s => n - s), f (side n j) ≤ ∑ s ∈ Ico 1 (h + 1), f s := by
      refine (sum_image_le_of_nonneg fun _ _ => hf0 _).trans_eq (sum_congr rfl fun s hs => ?_)
      rw [mem_Ico] at hs
      rw [show side n (n - s) = s by unfold side; omega]
    linarith only [hun, hin, a, b]
  have h3 := sum_inv_sqrt_le h
  have h4 : Real.sqrt (h + 1) ≤ 3 * L / 4 + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h5 : (h : ℝ) ≤ (n : ℝ) / 2 := by rw [hh]; exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n) (n := 2)
    have h6 : (n : ℝ) = (L : ℝ) ^ 2 := by rw [hn]; push_cast; ring
    have h7 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith only [h5, h6, h7]
  rw [h1]
  simp only [hf] at h2 h3 ⊢
  linarith only [h2, h3, h4]

/-! ## Assembly -/

theorem voterPart_le (hq : 2 ≤ q) (hL : 2 ≤ L) {M R : ℕ} (S : Fin M → Edge (L ^ 2))
    (hW : HasWindows S R (IsGridDWindow L 2)) :
    voterPart q (List.ofFn S) ≤ ((L ^ 2 : ℕ) : ℝ) * (Real.exp (-(R / 9)) * Real.exp L) := by
  obtain ⟨W, Bw, hP, hS⟩ := hW
  have hn : 4 ≤ L ^ 2 := by nlinarith only [hL]
  have key : ∀ y : Fin (L ^ 2), ex q (List.ofFn S) {y} notAbs ≤ Real.exp (-(R / 9)) * Real.exp L := by
    intro y
    refine (ex_mono q _ _ notAbs_le_pot).trans ?_
    rw [hS, ex_append]
    have h1 := ex_pot_windows_le hq hL R Bw (fun k => W k.succ) hP
    refine (ex_mono q _ _ h1).trans ?_
    rw [ex_smul]
    refine mul_le_mul_of_nonneg_left ((ex_pot_le hq hn _ _).trans ?_) (Real.exp_pos _).le
    refine (pot_le_weight _).trans ?_
    rw [card_singleton]
    exact weight_one_le hL
  unfold voterPart
  refine (sum_le_sum fun y _ => key y).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end StrongDesign.Grid2D

namespace StrongDesign

open RandomSchedule FixedSchedule Grid2D

/-- **The `L × L` grid with windows.** -/
theorem twoDesignGrid2Windows : TwoDesignGrid2Windows := by
  intro L q M R _ S ε hL hq hε hε1 hW hR Q₁ Q₂ α _ _ x
  have hn : 4 ≤ L ^ 2 := by nlinarith only [hL]
  have hn2 : 2 ≤ L ^ 2 := by omega
  have hncast : ((L ^ 2 : ℕ) : ℝ) = (L : ℝ) ^ 2 := by push_cast; ring
  have hn0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  set Λ := log ((L : ℝ) ^ 2 / ε) with hΛ
  have hΛ0 : 0 ≤ Λ := by
    refine log_nonneg ?_
    rw [le_div_iff₀ hε]
    have : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by rw [← hncast]; exact_mod_cast hn
    linarith only [this, hε1]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hexpΛ : (L : ℝ) ^ 2 * Real.exp (-Λ) = ε := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos hn0 hε), inv_div, mul_div_cancel₀ _ hn0.ne']
  by_cases hQ : Q₁.forward = Q₂.forward
  · obtain ⟨W, Bw, hP, hS⟩ := hW
    have hflat : List.ofFn S = (W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).flatten := by
      rw [hS, List.flatten_cons, List.flatten_flatten, List.map_ofFn]
      congr 2
      exact congrArg List.ofFn (funext fun k => by simp)
    rw [← advantage_concat_fixed S _ hflat]
    refine (connectivityWindows (L ^ 2) q hq hn2 _ R ?_ Q₁ Q₂ hQ α x).trans ?_
    · have hc := le_countBlocks_windows (P := RandomSchedule.AlwaysConnected) R Bw (fun k => W k.succ)
        fun k _ _ => GridD.isWindow_of_gridD (by omega) (hP k)
      refine hc.trans ?_
      classical
      unfold countBlocks
      rw [List.map_cons, List.countP_cons]
      exact Nat.le_add_right _ _
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hθ : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ Real.exp (-(1 / 9)) := by
      have h1 : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 8 / 9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hq', mul_nonneg (sub_nonneg.2 hq') (sub_nonneg.2 hq')]
      linarith only [h1, Real.add_one_le_exp (-(1 / 9) : ℝ)]
    have hpow : (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ R ≤ Real.exp (-Λ) := by
      refine (pow_le_pow_left₀ (by positivity) hθ R).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith only [hR, hL0])
    rw [← hexpΛ, hncast]
    exact mul_le_mul (by linarith only) hpow (by positivity) hn0.le
  · have hrev : ∀ B, IsGridDWindow L 2 B → IsGridDWindow L 2 B.reverse := fun B hB =>
      ⟨fun e he => hB.1 e (List.mem_reverse.1 he), fun a b hab => by
        obtain ⟨e, he, h⟩ := hB.2 a b hab
        exact ⟨e, List.mem_reverse.2 he, h⟩⟩
    have hb : ∀ T : List (Edge (L ^ 2)), T = List.ofFn S ∨ T = (List.ofFn S).reverse → voterPart q T ≤ ε := by
      have main : ∀ S' : Fin M → Edge (L ^ 2), HasWindows S' R (IsGridDWindow L 2) →
          voterPart q (List.ofFn S') ≤ ε := by
        intro S' h
        refine (voterPart_le hq hL S' h).trans ?_
        rw [← hexpΛ, hncast, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hR, hL0])) hn0.le
      rintro T (rfl | rfl)
      · exact main S hW
      · rw [← Grid.ofFn_rev S]
        exact main _ (hasWindows_rev_of hrev hW)
    have key : ∀ F : (M : ℕ) → (Fin M → Edge (L ^ 2)) → ℝ,
        F (List.ofFn S).length (List.ofFn S).get = F M S := fun F =>
      congrArg (fun p : Σ M, Fin M → Edge (L ^ 2) => F p.1 p.2) (List.equivSigmaTuple.right_inv ⟨M, S⟩)
    have h := advantage_mixed_le hq hn2 (List.ofFn S) Q₁ Q₂ hQ x
    rw [key fun M R => advantage R Q₁ Q₂ x] at h
    refine h.trans (hb _ ?_)
    cases Q₂
      <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- **`L × L` brickwork, in depth.** -/
theorem twoDesignGrid2Brickwork : TwoDesignGrid2Brickwork := by
  intro L q T M _ σ S ε hL hq hε hε1 hσ hS hT Q₁ Q₂ α _ _ x
  refine twoDesignGrid2Windows L q M (T / (2 * 2)) S ε hL hq hε hε1
    (GridDBrick.hasWindows_brickwork hσ hS) ?_ Q₁ Q₂ α x
  have h1 : T < 4 * (T / (2 * 2) + 1) := by omega
  have h2 : (T : ℝ) < 4 * (((T / (2 * 2) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  linarith only [h2, hT]

end StrongDesign
