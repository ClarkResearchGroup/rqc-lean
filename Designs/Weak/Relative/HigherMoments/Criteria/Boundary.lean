import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Weak.Relative.HigherMoments.Matchings.CopyRecursion
import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Merging.CappedRecursion
import Results.Weak.Relative.HigherMomentsBoundary

/-!
# Fixed circuits that contain every edge of a graph: `C (Δ (k + log n) / h + log (1/ε))` windows

The proof of `RelWindowsBoundary` (`Results/Weak/Relative/HigherMomentsBoundary.lean`).

## Main results

* `crossE G P`: the number of edges of `G` between different blocks of the partition `P`.
* `leftE G W P`: the set of those of these edges that do not occur in the gate list `W`.
* `edgePot Δ G P = Φ(P) + δ crossE G P`, `δ = 1 / (1500 Δ)`: the potential of the proof, with `Φ = potPhi`.
* `window_claim_edges`: after a further gate list `W` an exponential bound in this potential holds with the number of
  edges in `leftE G W P` in place of `crossE G P`. So every edge between different blocks that occurs in `W` lowers the
  bound by the factor `exp (-a δ)`.
* `mul_restCap_le_crossE`: `crossE G P` is at least `h / 10` times the sum of `min(|A|, m)` over the blocks other than a
  largest one.
* `capGain_window`: so a window that contains every edge of `G` has the gain `h / (3 · 10⁹ Δ)`.
* `exists_hsN_chanList_le`: the norm bound with the factor `1 + ε` for a circuit with enough windows.
* **`relWindowsBoundary`**.

**Proof idea.** Read the gates of the window from the one that is nearest to the twirls of the blocks. If a gate joins
two blocks of `P` and they merge, then no edge is added to those that are left. If they split, then at most `2 Δ` edges
are added, because each of them has an end in common with the gate, and the decrease of `Φ` pays for them. After a
window that contains every edge no edge is left, and `crossE G P` is half of the sum of the boundaries of the blocks. So
the recursion in the number of copies (`exists_start_of_gain`) applies. One more window removes the term `δ crossE G P`
from the exponent, and `hsN_partCE_singlesP_le_of_start` gives the partition into single sites.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

variable {n q : ℕ}

/-! ## Edges between different blocks -/

/-- The edges of `G` that join different blocks of `P` and do not occur in the gate list `W`. -/
def leftE (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (W : List (Edge n)) (P : List (Finset (Fin n))) :
    Finset (Edge n) :=
  (reEdges G).filter fun e => (¬ ∃ A ∈ P, e.1.1 ∈ A ∧ e.1.2 ∈ A) ∧ ¬ ∃ f ∈ W, edgeSym f = edgeSym e

/-- The number of edges of `G` between different blocks of `P`. -/
def crossE (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : List (Finset (Fin n))) : ℕ :=
  ((reEdges G).filter fun e => ¬ ∃ A ∈ P, e.1.1 ∈ A ∧ e.1.2 ∈ A).card

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem mem_leftE {W : List (Edge n)} {P : List (Finset (Fin n))} {e : Edge n} :
    e ∈ leftE G W P ↔ e ∈ reEdges G ∧ (¬ ∃ A ∈ P, e.1.1 ∈ A ∧ e.1.2 ∈ A) ∧ ¬ ∃ f ∈ W, edgeSym f = edgeSym e :=
  Finset.mem_filter

theorem card_leftE_nil (P : List (Finset (Fin n))) : (leftE G [] P).card = crossE G P := by
  simp [leftE, crossE]

theorem leftE_perm {P P' : List (Finset (Fin n))} (h : P.Perm P') (W : List (Edge n)) :
    leftE G W P = leftE G W P' := by
  ext e
  simp only [mem_leftE, h.mem_iff]

/-- No edge is left after a gate list that contains every edge of `G`. -/
theorem leftE_eq_empty {B W : List (Edge n)} (hB : CoversG G B) (hBW : ∀ e ∈ B, e ∈ W) (P : List (Finset (Fin n))) :
    leftE G W P = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨h1, -, h3⟩ := mem_leftE.1 he
  obtain ⟨f, hf, hfe⟩ := hB _ _ (Finset.mem_filter.1 h1).2.2
  exact h3 ⟨f, hBW f hf, hfe⟩

theorem ends_of_edgeSym_eq {e f : Edge n} (h : edgeSym f = edgeSym e) :
    (f.1.1 = e.1.1 ∧ f.1.2 = e.1.2) ∨ (f.1.1 = e.1.2 ∧ f.1.2 = e.1.1) := by
  simpa only [edgeSym, Sym2.eq_iff] using h

/-- A gate inside a block is not an edge between different blocks. -/
theorem leftE_inside {W : List (Edge n)} {P : List (Finset (Fin n))} {f : Edge n} {A : Finset (Fin n)} (hA : A ∈ P)
    (h₁ : f.1.1 ∈ A) (h₂ : f.1.2 ∈ A) : leftE G W P ⊆ leftE G (W ++ [f]) P := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := mem_leftE.1 he
  refine mem_leftE.2 ⟨h1, h2, ?_⟩
  rintro ⟨g, hg, hge⟩
  rcases List.mem_append.1 hg with hg | hg
  · exact h3 ⟨g, hg, hge⟩
  · rw [List.mem_singleton.1 hg] at hge
    rcases ends_of_edgeSym_eq hge with ⟨a, b⟩ | ⟨a, b⟩
    · exact h2 ⟨A, hA, a ▸ h₁, b ▸ h₂⟩
    · exact h2 ⟨A, hA, b ▸ h₂, a ▸ h₁⟩

/-- After a merge no edge is added to those that are left. -/
theorem leftE_merge {W : List (Edge n)} {A B : Finset (Fin n)} {R : List (Finset (Fin n))} {f : Edge n}
    (h₁ : f.1.1 ∈ A) (h₂ : f.1.2 ∈ B) : leftE G W ((A ∪ B) :: R) ⊆ leftE G (W ++ [f]) (A :: B :: R) := by
  refine (leftE_inside (f := f) List.mem_cons_self (Finset.mem_union_left _ h₁) (Finset.mem_union_right _ h₂)).trans ?_
  intro e he
  obtain ⟨h1, h2, h3⟩ := mem_leftE.1 he
  refine mem_leftE.2 ⟨h1, ?_, h3⟩
  rintro ⟨S, hS, hx, hy⟩
  simp only [List.mem_cons] at hS
  rcases hS with rfl | rfl | hS
  · exact h2 ⟨_, List.mem_cons_self, Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
  · exact h2 ⟨_, List.mem_cons_self, Finset.mem_union_right _ hx, Finset.mem_union_right _ hy⟩
  · exact h2 ⟨S, List.mem_cons_of_mem _ hS, hx, hy⟩

/-- At most `G.degree v` edges of `G` have an end at `v`. -/
theorem card_incident_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    ((reEdges G).filter fun e => e.1.1 = v ∨ e.1.2 = v).card ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun e => if e.1.1 = v then e.1.2 else e.1.1) ?_ ?_
  · intro e he
    obtain ⟨he, hv⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
    have hadj := (Finset.mem_filter.1 he).2.2
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    dsimp only
    split_ifs with h
    · exact h ▸ hadj
    · exact (hv.resolve_left h) ▸ hadj.symm
  · intro e he e' he' hee
    obtain ⟨he, hv⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
    obtain ⟨he', hv'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he')
    have hlt := (Finset.mem_filter.1 he).2.1
    have hlt' := (Finset.mem_filter.1 he').2.1
    dsimp only at hee
    refine Subtype.ext (Prod.ext ?_ ?_)
    all_goals
      split_ifs at hee with h h'
      all_goals omega

/-- After a split at most `2 Δ` edges are added to those that are left. -/
theorem card_leftE_split {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) {W : List (Edge n)} {A B : Finset (Fin n)}
    {R : List (Finset (Fin n))} {f : Edge n} :
    (leftE G W (splitP f A B R)).card ≤ (leftE G (W ++ [f]) (A :: B :: R)).card + 2 * Δ := by
  have hsub : leftE G W (splitP f A B R) ⊆ leftE G (W ++ [f]) (A :: B :: R) ∪
      (((reEdges G).filter fun e => e.1.1 = f.1.1 ∨ e.1.2 = f.1.1) ∪
        ((reEdges G).filter fun e => e.1.1 = f.1.2 ∨ e.1.2 = f.1.2)) := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := mem_leftE.1 he
    by_cases ha : e.1.1 = f.1.1 ∨ e.1.2 = f.1.1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, ha⟩))
    by_cases hb : e.1.1 = f.1.2 ∨ e.1.2 = f.1.2
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, hb⟩))
    rw [not_or] at ha hb
    refine Finset.mem_union_left _ (mem_leftE.2 ⟨h1, ?_, ?_⟩)
    · rintro ⟨S, hS, hx, hy⟩
      simp only [List.mem_cons] at hS
      rcases hS with rfl | rfl | hS
      · exact h2 ⟨S.erase f.1.1, by simp [splitP], Finset.mem_erase.2 ⟨ha.1, hx⟩, Finset.mem_erase.2 ⟨ha.2, hy⟩⟩
      · exact h2 ⟨S.erase f.1.2, by simp [splitP], Finset.mem_erase.2 ⟨hb.1, hx⟩, Finset.mem_erase.2 ⟨hb.2, hy⟩⟩
      · exact h2 ⟨S, by simp [splitP, hS], hx, hy⟩
    · rintro ⟨g, hg, hge⟩
      rcases List.mem_append.1 hg with hg | hg
      · exact h3 ⟨g, hg, hge⟩
      · rw [List.mem_singleton.1 hg] at hge
        rcases ends_of_edgeSym_eq hge with ⟨a, -⟩ | ⟨a, -⟩
        · exact ha.1 a.symm
        · exact ha.2 a.symm
  have h1 := (card_incident_le G f.1.1).trans (hdeg _)
  have h2 := (card_incident_le G f.1.2).trans (hdeg _)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (Finset.card_union_le _ _).trans ?_
  omega

/-! ## The claim for one window -/

/-- The potential `Φ(P) + crossE G P / (1500 Δ)`. -/
def edgePot (Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : List (Finset (Fin n))) : ℝ :=
  potPhi P + 1 / (1500 * Δ) * crossE G P

theorem edgePot_nonneg (Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : List (Finset (Fin n))) :
    0 ≤ edgePot Δ G P :=
  add_nonneg (iter_potPhi_nonneg P) (by positivity)

/-- One gate that joins the blocks `A` and `B`: if at most `s` is added to the exponent for the merged and for the split
partition, with `s ≤ a / 500`, then the bound for the old partition holds without `s`. -/
theorem merge_step_add {a b s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 200000) (hs : s ≤ a / 500) {e : Edge n}
    {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B)
    {x y z : ℝ} (hz : z ≤ mergeP A.card B.card * x + (1 - mergeP A.card B.card) * y)
    (hx : x ≤ Real.exp (b + s + a * potPhi ((A ∪ B) :: R))) (hy : y ≤ Real.exp (b + s + a * potPhi (splitP e A B R))) :
    z ≤ Real.exp (b + a * potPhi (A :: B :: R)) := by
  have hm := exp_potPhi_merge_le hP h₁ h₂ ha ha'
  obtain ⟨hc, hc'⟩ := mergeP_mem A.card B.card
  rw [← sub_nonneg] at hc'
  generalize mergeP A.card B.card = c at *
  rw [Real.exp_add] at hx hy
  have hE := Real.exp_pos (b + s)
  calc z ≤ c * x + (1 - c) * y := hz
    _ ≤ c * (Real.exp (b + s) * Real.exp (a * potPhi ((A ∪ B) :: R))) +
        (1 - c) * (Real.exp (b + s) * Real.exp (a * potPhi (splitP e A B R))) :=
      add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hc')
    _ = Real.exp (b + s) * (c * Real.exp (a * potPhi ((A ∪ B) :: R)) +
        (1 - c) * Real.exp (a * potPhi (splitP e A B R))) := by ring
    _ ≤ Real.exp (b + s) * Real.exp (a * potPhi (A :: B :: R) - a / 500) := mul_le_mul_of_nonneg_left hm hE.le
    _ = Real.exp (b + s + (a * potPhi (A :: B :: R) - a / 500)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith only [hs])

/-- **The claim for one window.** If `K l P ≤ exp (b + a edgePot Δ G P)` for all partitions, then after further gates
`W` the same bound holds with the number of edges that are left, `leftE G W P`, in place of the number of all edges
between different blocks. -/
theorem window_claim_edges {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K) {a b : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1 / 200000) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (l : List (Edge n))
    (hl : ∀ P, ValidP P → K l P ≤ Real.exp (b + a * edgePot Δ G P)) (W : List (Edge n)) :
    ∀ P, ValidP P → K (l ++ W) P ≤ Real.exp (b + a * (1 / (1500 * Δ)) * (leftE G W P).card + a * potPhi P) := by
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hc0 : 0 ≤ a * (1 / (1500 * Δ)) := by positivity
  have hcΔ : a * (1 / (1500 * Δ)) * (2 * Δ) ≤ a / 500 := by
    have h1 : a * (1 / (1500 * Δ)) * (2 * Δ) = a / 750 := by field_simp; ring
    rw [h1]
    linarith only [ha]
  induction W using List.reverseRecOn with
  | nil =>
    intro P hP
    rw [List.append_nil, card_leftE_nil]
    refine (hl P hP).trans_eq ?_
    unfold edgePot
    congr 1
    ring
  | append_singleton W e ih =>
    intro P hP
    rw [← List.append_assoc]
    obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
    obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
    by_cases hAB : A = B
    · subst hAB
      refine (hK.inside _ P e A hP hA h₁ h₂).trans ((ih P hP).trans (Real.exp_le_exp.2 ?_))
      have h3 : ((leftE G W P).card : ℝ) ≤ (leftE G (W ++ [e]) P).card :=
        Nat.cast_le.2 (Finset.card_le_card (leftE_inside hA h₁ h₂))
      linarith only [mul_le_mul_of_nonneg_left h3 hc0]
    · have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
        (List.perm_cons_erase hA).trans
          ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
      generalize (P.erase A).erase B = R at hperm
      have hP' := hP.perm hperm
      rw [hK.perm _ _ _ hP hperm, iter_potPhi_perm hperm, leftE_perm hperm]
      refine merge_step_add ha ha' hcΔ hP' h₁ h₂ (hK.merge _ e A B R hP' h₁ h₂)
        ((ih _ hP'.merge).trans (Real.exp_le_exp.2 ?_)) ((ih _ (hP'.split h₁ h₂)).trans (Real.exp_le_exp.2 ?_))
      · have h3 : ((leftE G W ((A ∪ B) :: R)).card : ℝ) ≤ (leftE G (W ++ [e]) (A :: B :: R)).card :=
          Nat.cast_le.2 (Finset.card_le_card (leftE_merge h₁ h₂))
        have h4 : 0 ≤ a * (1 / (1500 * Δ)) * (2 * Δ) := by positivity
        linarith only [mul_le_mul_of_nonneg_left h3 hc0, h4]
      · have h3 : ((leftE G W (splitP e A B R)).card : ℝ) ≤ (leftE G (W ++ [e]) (A :: B :: R)).card + 2 * Δ := by
          exact_mod_cast card_leftE_split (W := W) (A := A) (B := B) (R := R) (f := e) hdeg
        linarith only [mul_le_mul_of_nonneg_left h3 hc0]

/-- After a gate list that contains every edge of `G`, the bound holds without the term `crossE`. -/
theorem window_claim_covers {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K) {a b : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1 / 200000) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (l : List (Edge n))
    (hl : ∀ P, ValidP P → K l P ≤ Real.exp (b + a * edgePot Δ G P)) {B W : List (Edge n)} (hB : CoversG G B)
    (hBW : ∀ e ∈ B, e ∈ W) {P : List (Finset (Fin n))} (hP : ValidP P) :
    K (l ++ W) P ≤ Real.exp (b + a * potPhi P) := by
  have h := window_claim_edges hK ha ha' hΔ hdeg l hl W P hP
  rwa [leftE_eq_empty hB hBW P, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at h

/-! ## The boundaries of the blocks -/

/-- The sum of the boundaries of the blocks counts every edge between different blocks at most twice. -/
theorem sum_cutEdges_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {P : List (Finset (Fin n))} (hP : ValidP P) :
    ∑ A ∈ P.toFinset.filter (fun A => A ≠ ∅), cutEdges G A ≤ 2 * crossE G P := by
  unfold cutEdges
  rw [← Finset.card_biUnion]
  · obtain ⟨X, hX⟩ : ∃ X, X = (reEdges G).filter fun e => ¬ ∃ A ∈ P, e.1.1 ∈ A ∧ e.1.2 ∈ A := ⟨_, rfl⟩
    have hsub : ((P.toFinset.filter fun A => A ≠ ∅).biUnion fun A => (A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2) ⊆
        X.image (fun e => (e.1.1, e.1.2)) ∪ X.image (fun e => (e.1.2, e.1.1)) := by
      intro x hx
      obtain ⟨A, hA, hx⟩ := Finset.mem_biUnion.1 hx
      have hA := List.mem_toFinset.1 (Finset.mem_filter.1 hA).1
      obtain ⟨hx, hadj⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
      rw [Finset.mem_compl] at h2
      rcases lt_or_gt_of_ne hadj.ne with h | h
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨(x.1, x.2), hadj.ne⟩, ?_, rfl⟩)
        rw [hX]
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hadj⟩, ?_⟩
        rintro ⟨S, hS, a, b⟩
        exact h2 (iter_eq_of_mem hP hS hA a h1 ▸ b)
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨(x.2, x.1), hadj.ne'⟩, ?_, rfl⟩)
        rw [hX]
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hadj.symm⟩, ?_⟩
        rintro ⟨S, hS, a, b⟩
        exact h2 (iter_eq_of_mem hP hS hA b h1 ▸ a)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have h1 := Finset.card_image_le (s := X) (f := fun e : Edge n => (e.1.1, e.1.2))
    have h2 := Finset.card_image_le (s := X) (f := fun e : Edge n => (e.1.2, e.1.1))
    have h3 : X.card = crossE G P := by rw [hX, crossE]
    omega
  · intro A hA B hB hne
    have hA := List.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).1
    have hB := List.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hB)).1
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    exact Finset.disjoint_left.1 (hP.disjoint_of_ne hA hB hne)
      (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1 (Finset.mem_product.1 (Finset.mem_filter.1 hx').1).1

/-- If the boundaries of the sets are at least `h cutCap`, then `crossE G P` is at least `h / 10` times the sum of
`min(|A|, m)` over the blocks other than a largest one. -/
theorem mul_restCap_le_crossE (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 ≤ h)
    (hG : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutEdges G A)
    {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)} (hB : B ∈ P) (hmax : ∀ A ∈ P, A.card ≤ B.card) :
    h / 10 * restCap (capLen q k) B P ≤ crossE G P := by
  have h1 := mul_restCap_le_sum hq hk hh (f := fun A => (cutEdges G A : ℝ)) (fun A => Nat.cast_nonneg _) hG hP hB hmax
  have h2 : ∑ A ∈ P.toFinset.filter (fun A => A ≠ ∅), (cutEdges G A : ℝ) ≤ 2 * crossE G P := by
    exact_mod_cast sum_cutEdges_le G hP
  linarith only [h1, h2]

/-- `h ≤ 2 Δ`, from the boundary of a single site. -/
theorem le_two_mul_degree {k Δ : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hdeg : ∀ v, G.degree v ≤ Δ) {h : ℝ} (hh : 0 ≤ h)
    (hG : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutEdges G A) : h ≤ 2 * Δ := by
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v = ⟨0, by omega⟩ := ⟨_, rfl⟩
  have hne : ({v} : Finset (Fin n)) ≠ Finset.univ := by
    intro hu
    have := congrArg Finset.card hu
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
    omega
  have h1 := hG {v} (Finset.singleton_nonempty v) hne
  have h2 := mul_le_mul_of_nonneg_left (half_le_cutCap hk (Finset.singleton_nonempty v) hne) hh
  have h3 : cutEdges G {v} ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, cutEdges]
    refine Finset.card_le_card_of_injOn (fun x => x.2) ?_ ?_
    · intro x hx
      obtain ⟨hx, hadj⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      exact Finset.mem_singleton.1 (Finset.mem_product.1 hx).1 ▸ hadj
    · intro x hx y hy hxy
      have hx := Finset.mem_singleton.1 (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1).1
      have hy := Finset.mem_singleton.1 (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1).1
      exact Prod.ext (hx.trans hy.symm) hxy
  have h4 : (cutEdges G {v} : ℝ) ≤ Δ := by exact_mod_cast h3.trans (hdeg v)
  linarith only [h1, h2, h4]

/-! ## The channels of a circuit -/

theorem dropChan_chanList (l : List (Edge n)) : DropChan (n := n) (q := q) fun t α _ _ => chanList t 0 α l where
  pos := fun t α _ _ _ hY => posSemidef_chanList t 0 α l hY
  haar := fun t α _ _ Y => haarCE_chanList t 0 α l Y
  drop := fun h t α _ _ Y => dropCopies_chanList h t α l Y

omit [DecidableRel G.Adj] in
theorem exists_covers_of_window {W : List (Edge n)} (hW : HasWindowsL W 1 (CoversG G)) :
    ∃ B, CoversG G B ∧ ∀ e ∈ B, e ∈ W := by
  obtain ⟨x, B, y, hB, -, rfl⟩ := hasWindowsL_succ.1 hW
  exact ⟨B, hB, fun e he => by simp [he]⟩

/-- After a gate list that contains every edge of `G`, the squared norms have a bound without the term `crossE`. -/
theorem hsN_covers_le (hq : 2 ≤ q) {t : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (l : List (Edge n)) {b N : ℝ} (hN : 0 < N)
    (hl : ∀ P, ValidP P → hsN (partCE t α P (chanList t 0 α l Y)) ≤ Real.exp (b + 1 / 200000 * edgePot Δ G P) * N)
    {B W : List (Edge n)} (hB : CoversG G B) (hBW : ∀ e ∈ B, e ∈ W) {P : List (Finset (Fin n))} (hP : ValidP P) :
    hsN (partCE t α P (chanList t 0 α (l ++ W) Y)) ≤ Real.exp (b + 1 / 200000 * potPhi P) * N := by
  have h := window_claim_covers ((mergeRec_procK t α hq Y).affine (inv_nonneg.2 hN.le) 0) (a := 1 / 200000) (b := b)
    (by norm_num) le_rfl hΔ hdeg l (fun P hP => by
      rw [add_zero, inv_mul_le_iff₀ hN, mul_comm N]
      exact hl P hP) hB hBW hP
  rw [add_zero, inv_mul_le_iff₀ hN, mul_comm N] at h
  exact h

/-- **The gain of one window** that contains every edge of `G`. -/
theorem capGain_window (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) {h : ℝ}
    (hh : 0 ≤ h) (hG : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutEdges G A)
    (l : List (Edge n)) {W : List (Edge n)} (hW : HasWindowsL W 1 (CoversG G)) :
    CapGain (n := n) (q := q) (capLen q k) (h / (3 * 10 ^ 9 * Δ)) (fun P => 1 / 200000 * edgePot Δ G P)
      (fun t α _ _ => chanList t 0 α l) fun t α _ _ => chanList t 0 α (l ++ W) := by
  intro t α _ _ Y _ b N hN hl P hP B hB hmax
  obtain ⟨B', hB', hBW⟩ := exists_covers_of_window hW
  refine (hsN_covers_le hq Y hΔ hdeg l hN hl hB' hBW hP).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1 := mul_le_mul_of_nonneg_left (mul_restCap_le_crossE hq hk hh hG hP hB hmax)
    (by positivity : (0 : ℝ) ≤ 1 / 200000 * (1 / (1500 * Δ)))
  have h2 : 1 / 200000 * (1 / (1500 * (Δ : ℝ))) * (h / 10 * restCap (capLen q k) B P) =
      h / (3 * 10 ^ 9 * Δ) * restCap (capLen q k) B P := by
    field_simp
    norm_num
    ring
  rw [h2] at h1
  unfold edgePot
  linarith only [h1]

/-! ## The norm bound and the design -/

/-- **The norm bound.** `C (Δ (k + log n) / h + log (1/ε))` windows that contain every edge of `G` bring the squared
norm of every positive semidefinite matrix on `t ≤ k` copies within the factor `1 + ε` of its value after the global
twirl. -/
theorem exists_hsN_chanList_le (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ (n k Δ N : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : List (Edge n)) (h ε : ℝ), 4 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 →
    G.Connected → 1 ≤ Δ → (∀ v, G.degree v ≤ Δ) → 0 < h → h ≤ 2 * Δ →
    (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutEdges G A) →
    HasWindowsL l N (CoversG G) → C * (Δ * (k + Real.log n) / h + Real.log (1 / ε)) ≤ N →
    ∀ t ≤ k, ∀ Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ, Y.PosSemidef →
      hsN (chanList t 0 _ l Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
  obtain ⟨C₁, hC₁, hstart⟩ := exists_start_of_gain hq
  refine ⟨4 * 10 ^ 9 * C₁ + 10 ^ 7, by positivity,
    fun n k Δ N G _ l h ε hn hk hkq hε hε1 hconn hΔ hdeg hh hhΔ hG hl hN t ht Y hY => ?_⟩
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Δ * (k + Real.log n) / h := ⟨_, rfl⟩
  have hT2 : k + Real.log n ≤ 2 * T := by
    rw [hT, ← mul_div_assoc, le_div_iff₀ hh]
    have := mul_le_mul_of_nonneg_left hhΔ (by linarith only [hk1, hlogn] : 0 ≤ k + Real.log n)
    linarith only [this]
  have hCT : 0 ≤ C₁ * T := mul_nonneg hC₁.le (by linarith only [hT2, hk1, hlogn])
  -- the division of the windows
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = ⌈C₁ * ((k + Real.log n) / (h / (3 * 10 ^ 9 * Δ)))⌉₊ := ⟨_, rfl⟩
  have e1 : C₁ * ((k + Real.log n) / (h / (3 * 10 ^ 9 * Δ))) = 3 * 10 ^ 9 * (C₁ * T) := by
    rw [hT]; field_simp
  have hN₁l : C₁ * ((k + Real.log n) / (h / (3 * 10 ^ 9 * Δ))) ≤ N₁ := by rw [hN₁]; exact Nat.le_ceil _
  have hN₁u : (N₁ : ℝ) ≤ 3 * 10 ^ 9 * (C₁ * T) + 1 := by
    rw [hN₁, e1]; exact (Nat.ceil_lt_add_one (by linarith only [hCT])).le
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ,
    N₂ = ⌈1100000 * ((C₁ * k + 1 + Real.log n + Real.log (1 / ε)) / 1)⌉₊ := ⟨_, rfl⟩
  have hC₁k : 0 ≤ C₁ * k := mul_nonneg hC₁.le (Nat.cast_nonneg k)
  have hN₂l : 1100000 * ((C₁ * k + 1 + Real.log n + Real.log (1 / ε)) / 1) ≤ N₂ := by
    rw [hN₂]; exact Nat.le_ceil _
  have hN₂u : (N₂ : ℝ) ≤ 1100000 * (C₁ * k + 1 + Real.log n + Real.log (1 / ε)) + 1 := by
    rw [hN₂, div_one]
    exact (Nat.ceil_lt_add_one (by linarith only [hC₁k, hlogn, hlε])).le
  have hNN : N₁ + (1 + N₂) ≤ N := by
    have h1 : ((N₁ + (1 + N₂) : ℕ) : ℝ) ≤ N := by
      refine le_trans ?_ hN
      rw [← hT]
      have h2 : C₁ * k ≤ 2 * (C₁ * T) := by
        have := mul_le_mul_of_nonneg_left (by linarith only [hT2, hlogn] : (k : ℝ) ≤ 2 * T) hC₁.le
        linarith only [this]
      have h3 : 0 ≤ C₁ * Real.log (1 / ε) := mul_nonneg hC₁.le hlε
      push_cast
      linarith only [hN₁u, hN₂u, h2, h3, hT2, hk1, hlogn, hlε, hCT]
    exact_mod_cast h1
  obtain ⟨l₁, l₂₃, rfl, hl₁, hl₂₃⟩ := hasWindowsL_split N₁ (1 + N₂) l (hasWindowsL_le hl hNN)
  obtain ⟨l₂, l₃, rfl, hl₂, hl₃⟩ := hasWindowsL_split 1 N₂ l₂₃ hl₂₃
  have hwin : ∀ B, CoversG G B → IsWindow B := fun B => isWindow_of_coversG hconn
  have htouch : ∀ x : Fin n, ∃ e ∈ l₁ ++ (l₂ ++ l₃), e.1.1 = x ∨ e.1.2 = x := by
    intro x
    have hw : HasWindowsL (l₁ ++ (l₂ ++ l₃)) N IsWindow := hasWindowsL_mono hl hwin
    obtain ⟨i, hi⟩ := StrongDesign.Grid.everyTouched_of (by omega : 2 ≤ n) (l₁ ++ (l₂ ++ l₃)).get
      (by omega : 1 ≤ N) ((hasWindows_get_iff _ N _).2 hw) x
    exact ⟨_, List.get_mem _ _, hi⟩
  rw [← partCE_chanList_singlesP t _ htouch]
  rcases (hsN_nonneg (haarCE t 0 (Fin t → Reg n q) Y)).eq_or_lt with h0 | h0
  · have h1 := hsN_partCE_le_pow (Fin t → Reg n q) (by omega : 1 ≤ q) ht (validP_singlesP n)
      (posSemidef_chanList t 0 _ (l₁ ++ (l₂ ++ l₃)) hY)
    rw [haarCE_chanList, ← h0, mul_zero] at h1
    rw [← h0, mul_zero]
    exact h1
  -- the recursion in the number of copies
  obtain ⟨u, rfl, hu⟩ := exists_window_prefixes N₁ l₁ hl₁
  have hs1 := hstart n k (capLen q k) N₁ (h / (3 * 10 ^ 9 * Δ)) (fun P => 1 / 200000 * edgePot Δ G P)
    (fun j t α _ _ => chanList t 0 α (u j)) hn hk hkq (le_pow_capLen hq k) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith only [hhΔ, hΔ0])
    (fun P _ => mul_nonneg (by norm_num) (edgePot_nonneg Δ G P)) (fun j => dropChan_chanList (u j))
    (fun j hj => by
      obtain ⟨W, hW, hWj⟩ := hu j hj
      have h1 := capGain_window (q := q) hq hk hΔ hdeg hh.le hG (u j) hW
      rw [← hWj] at h1
      exact h1) hN₁l t ht (Fin t → Reg n q) Y hY
  -- one more window, and the last phase
  obtain ⟨v, rfl, hv⟩ := exists_window_prefixes N₂ l₃ hl₃
  obtain ⟨B, hB, hBl⟩ := exists_covers_of_window hl₂
  refine hsN_partCE_singlesP_le_of_start (N := N₂) hq (by omega) (Y := Y)
    (X := fun j => chanList t 0 (Fin t → Reg n q) (u N₁ ++ (l₂ ++ v j)) Y)
    (fun j => posSemidef_chanList t 0 _ _ hY) (fun j => haarCE_chanList t 0 _ _ Y) hC₁k one_pos le_rfl hε hε1
    (fun P hP => hsN_covers_le hq Y hΔ hdeg (u N₁) h0 hs1 hB
      (fun e he => List.mem_append_left _ (hBl e he)) hP) (fun j hj => ?_) hN₂l
  obtain ⟨W, hW, hWj⟩ := hv j hj
  have h1 := (mergeRec_procK t (Fin t → Reg n q) hq Y).stepGain (u N₁ ++ (l₂ ++ v j)) (hasWindowsL_mono hW hwin)
  rw [List.append_assoc, List.append_assoc, ← hWj] at h1
  exact h1

/-- For at most three sites `relCount` is at most `14 T + log (1/ε)`, if `k + log n ≤ 2 T`. -/
theorem relCount_le_of_lt_four {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hn4 : n < 4) {T ε : ℝ}
    (hT : k + Real.log n ≤ 2 * T) : relCount k n ε ≤ 14 * T + Real.log (1 / ε) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hln : Real.log n ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hn1] : (0 : ℝ) < n), hn3]
  have hL : Real.log (2 * k) ≤ 2 * k := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hk1] : (0 : ℝ) < 2 * k)]
  have h1 : k * min (Real.log (2 * k)) n ≤ k * 3 :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hn3) (Nat.cast_nonneg k)
  have h2 : Real.log (2 * k) * Real.log n ≤ 2 * k * 2 := mul_le_mul hL hln hlogn (by positivity)
  unfold relCount
  linarith only [h1, h2, hT, hlogn]

/-- **Fixed circuits that contain every edge of a graph**: the proof of `RelWindowsBoundary`. -/
theorem relWindowsBoundary : RelWindowsBoundary := by
  intro q hq
  obtain ⟨C, hC, hmain⟩ := exists_hsN_chanList_le hq
  have hlq := log_q_pos hq
  refine ⟨2 * C + 4 + 56 * 10 ^ 11 * Real.log q, by positivity,
    fun n k Δ L K G _ S h ε hn hk hkq hε hε1 hconn hdeg hh hG hS hK => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hhΔ := le_two_mul_degree hk hn hdeg hh.le hG
  have hΔ : 1 ≤ Δ := by
    have : (0 : ℝ) < Δ := by linarith only [hh, hhΔ]
    exact_mod_cast this
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Δ * (k + Real.log n) / h := ⟨_, rfl⟩
  have hT2 : k + Real.log n ≤ 2 * T := by
    rw [hT, ← mul_div_assoc, le_div_iff₀ hh]
    have := mul_le_mul_of_nonneg_left hhΔ (by linarith only [hk1, hlogn] : 0 ≤ k + Real.log n)
    linarith only [this]
  have hT1 : 1 / 2 ≤ T := by linarith only [hT2, hk1, hlogn]
  have hCTL : 0 ≤ C * (T + Real.log (1 / ε)) := mul_nonneg hC.le (by linarith only [hT1, hlε])
  have hqT : 0 ≤ Real.log q * T := mul_nonneg hlq.le (by linarith only [hT1])
  have hqL : 0 ≤ Real.log q * Real.log (1 / ε) := mul_nonneg hlq.le hlε
  rw [← hT] at hK
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · refine relKDesign q k n L K S ε hq hk hn hε hε1 (hasWindows_mono hS fun B => isWindow_of_coversG hconn)
      (le_trans ?_ hK)
    have h1 := mul_le_mul_of_nonneg_left (relCount_le_of_lt_four (ε := ε) hk (by omega) hn4 hT2) hlq.le
    linarith only [h1, hCTL, hqT, hqL, hT1, hlε]
  refine (isRelativeDesign_circuitLaw_iff (by omega) S k ε).2
    ((forall_relDesignLe_iff_weakRelLe (q := q) S k ε).1 fun t ht => ?_)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈C * (T + Real.log (1 / ε))⌉₊ := ⟨_, rfl⟩
  have ha1 : C * (Δ * (k + Real.log n) / h + Real.log (1 / ε)) ≤ a := by rw [ha, ← hT]; exact Nat.le_ceil _
  have ha2 : (a : ℝ) ≤ C * (T + Real.log (1 / ε)) + 1 := by rw [ha]; exact (Nat.ceil_lt_add_one hCTL).le
  have haK : a + a ≤ K := by
    have : ((a + a : ℕ) : ℝ) ≤ K := by
      push_cast
      linarith only [ha2, hK, hT1, hlε, hqT, hqL]
    exact_mod_cast this
  obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := hasWindowsL_split a a _ (hasWindowsL_le ((hasWindows_iff S K _).1 hS) haK)
  refine relDesignLe_of_hsN hl hε.le fun l hmem Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact hmain n k Δ a G _ h ε hn4 hk hkq hε hε1 hconn hΔ hdeg hh hhΔ hG h₁ ha1 t ht Y hY
  · exact hmain n k Δ a G _ h ε hn4 hk hkq hε hε1 hconn hΔ hdeg hh hhΔ hG
      (hasWindowsL_reverse (fun _ => WProof.coversG_reverse) h₂) ha1 t ht Y hY

end StrongKDesign

end
