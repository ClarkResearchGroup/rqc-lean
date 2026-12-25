import Misc.Designs.StrongDesign.Theorem4Acct

/-!
# Theorem 4: ignition (Lemma 5.6)

Lemma 5.6 of `Designs/TwoCopies/note/depth_proofs.md`, Section 5: if the ball `B(o, r)` is inside `V` and `B` is a
`G`-window, then with probability `≥ p^{N₁}` the ball `B(o, r + 1)` is inside the final set, where `N₁` bounds the
number of gates touching `B(o, r + 1)`; `N₁` depends only on `(Δ, mult, r)`.

The coin positions of the note are replaced by a recursion on the gate list (`ex_ign_rec`): the invariant
`Inv U V B` says that every site of `U = B(o, r + 1)` is in `V` or has a neighbour in `U ∩ V` joined to it by a gate
still to come.

## Main results (namespace `StrongDesign.Thm4`)

* `card_ballF_le`: `|B(o, m)| ≤ (Δ + 1)^m`.
* `card_touch_le`: a `G`-window has at most `mult Δ |U|` gates touching `U`.
* `ex_ign_rec`: the recursion; `ignition`: Lemma 5.6.
-/

open Finset

noncomputable section

namespace StrongDesign.Thm4

open StrongDesign.Coins

variable {n : ℕ}

/-! ## Balls -/

/-- The ball of radius `m` around `o`. -/
def ballF (G : SimpleGraph (Fin n)) (o : Fin n) (m : ℕ) : Finset (Fin n) :=
  univ.filter fun z => G.dist o z ≤ m

theorem mem_ballF {G : SimpleGraph (Fin n)} {o z : Fin n} {m : ℕ} :
    z ∈ ballF G o m ↔ G.dist o z ≤ m := by simp [ballF]

theorem card_ballF_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) (o : Fin n) : ∀ m : ℕ, (ballF G o m).card ≤ (Δ + 1) ^ m := by
  intro m
  induction m with
  | zero =>
    have : ballF G o 0 ⊆ {o} := by
      intro z hz
      rw [mem_ballF] at hz
      have : G.dist o z = 0 := by omega
      rw [hG.dist_eq_zero_iff] at this
      simp [this]
    simpa using card_le_card this
  | succ m ih =>
    have hsub : ballF G o (m + 1) ⊆ ballF G o m ∪ (ballF G o m).biUnion fun y => G.neighborFinset y := by
      intro z hz
      rw [mem_ballF] at hz
      rw [mem_union, mem_ballF, mem_biUnion]
      by_cases h : G.dist o z ≤ m
      · exact Or.inl h
      · right
        have hzo : z ≠ o := by
          intro h0; subst h0; simp at h
        obtain ⟨hadj, hd⟩ := par_spec hG hzo
        exact ⟨par G o z, mem_ballF.2 (by omega), by rw [SimpleGraph.mem_neighborFinset]; exact hadj⟩
    calc (ballF G o (m + 1)).card ≤ (ballF G o m ∪ (ballF G o m).biUnion fun y => G.neighborFinset y).card :=
          card_le_card hsub
      _ ≤ (ballF G o m).card + ((ballF G o m).biUnion fun y => G.neighborFinset y).card :=
          card_union_le _ _
      _ ≤ (ballF G o m).card + (ballF G o m).card * Δ := by
          refine Nat.add_le_add_left ?_ _
          refine card_biUnion_le_card_mul _ _ _ fun y _ => ?_
          rw [G.card_neighborFinset_eq_degree]; exact hdeg y
      _ ≤ (Δ + 1) ^ m * (Δ + 1) := by
          calc _ = (ballF G o m).card * (Δ + 1) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ ih
      _ = (Δ + 1) ^ (m + 1) := by ring

/-! ## Counting the gates that touch a set -/

theorem length_eq_sum_fiber {α β : Type*} [DecidableEq β] (f : α → β) (E : Finset β) :
    ∀ L : List α, (∀ a ∈ L, f a ∈ E) →
      L.length = ∑ s ∈ E, (L.filter fun a => f a = s).length := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    intro h
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hs : ∀ s, ((a :: L).filter fun b => f b = s).length =
        (L.filter fun b => f b = s).length + if f a = s then 1 else 0 := by
      intro s
      by_cases hs : f a = s <;> simp [hs]
    simp_rw [hs, sum_add_distrib]
    rw [sum_ite_eq]
    simp only [h a List.mem_cons_self, ↓reduceIte]
    simp only [List.length_cons]
    omega

theorem card_touch_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ mult : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) {B : List (Edge n)} (hB : IsGWindow G mult B) (U : Finset (Fin n)) :
    (B.filter fun e => e.1.1 ∈ U ∨ e.1.2 ∈ U).length ≤ mult * (Δ * U.card) := by
  classical
  set E : Finset (Sym2 (Fin n)) := U.biUnion fun x => (G.neighborFinset x).image fun y => s(x, y) with hE
  have hEcard : E.card ≤ Δ * U.card := by
    calc E.card ≤ ∑ x ∈ U, ((G.neighborFinset x).image fun y => s(x, y)).card := card_biUnion_le
      _ ≤ ∑ _x ∈ U, Δ := by
          refine sum_le_sum fun x _ => ?_
          refine card_image_le.trans ?_
          rw [G.card_neighborFinset_eq_degree]; exact hdeg x
      _ = Δ * U.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hmem : ∀ a ∈ B.filter (fun e => e.1.1 ∈ U ∨ e.1.2 ∈ U), edgeSym a ∈ E := by
    intro a ha
    rw [List.mem_filter] at ha
    have hadj := hB.1 a ha.1
    have h2 : a.1.1 ∈ U ∨ a.1.2 ∈ U := by simpa using ha.2
    unfold edgeSym
    rw [hE, mem_biUnion]
    rcases h2 with h | h
    · exact ⟨a.1.1, h, mem_image.2 ⟨a.1.2, by rw [SimpleGraph.mem_neighborFinset]; exact hadj, rfl⟩⟩
    · exact ⟨a.1.2, h, mem_image.2 ⟨a.1.1, by rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm,
        Sym2.eq_swap⟩⟩
  rw [length_eq_sum_fiber edgeSym E _ hmem]
  calc _ ≤ ∑ _s ∈ E, mult := by
        refine sum_le_sum fun s hs => ?_
        rw [hE, mem_biUnion] at hs
        obtain ⟨x, _, hs⟩ := hs
        rw [mem_image] at hs
        obtain ⟨y, hy, rfl⟩ := hs
        rw [SimpleGraph.mem_neighborFinset] at hy
        refine le_trans ?_ (hB.2 x y hy).2
        exact (List.filter_sublist.filter _).length_le
    _ = E.card * mult := by rw [sum_const, smul_eq_mul]
    _ ≤ mult * (Δ * U.card) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hEcard

/-! ## The recursion -/

/-- Every site of `U` is in `V`, or has a neighbour in `U ∩ V` joined to it by a gate of `B`. -/
def IgnInv (U V : Finset (Fin n)) (B : List (Edge n)) : Prop :=
  ∀ z ∈ U, z ∈ V ∨ ∃ y ∈ U, y ∈ V ∧ ∃ g ∈ B, edgeSym g = s(y, z)

theorem subset_step_true (V : Finset (Fin n)) (e : Edge n) : V ⊆ step V e true := by
  by_cases h : IsConflict V e
  · rw [step_true h]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  · rw [step_of_not_conflict h]

theorem ends_mem_step_true {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) {z : Fin n}
    (hz : z ∈ ends e) : z ∈ step V e true := by
  rw [step_true h]
  rcases mem_ends.1 hz with rfl | rfl <;> simp

theorem ex_ign_rec {q : ℕ} (U : Finset (Fin n)) {F : Finset (Fin n) → ℝ} (hF : ∀ D, 0 ≤ F D) {c : ℝ}
    (hc : ∀ D, U ⊆ D → c ≤ F D) :
    ∀ (B : List (Edge n)) (V : Finset (Fin n)), IgnInv U V B →
      coefP q ^ (B.filter fun e => e.1.1 ∈ U ∨ e.1.2 ∈ U).length * c ≤ ex q B V F := by
  intro B
  induction B with
  | nil =>
    intro V hV
    simp only [List.filter_nil, List.length_nil, pow_zero, one_mul, ex_nil]
    refine hc V fun z hz => ?_
    rcases hV z hz with h | ⟨y, _, _, g, hg, _⟩
    · exact h
    · simp at hg
  | cons e B ih =>
    intro V hV
    have hp0 := coefP_nonneg q
    have hp1 := one_sub_coefP_nonneg q
    rw [ex_cons]
    by_cases ht : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · have hlen : ((e :: B).filter fun e => e.1.1 ∈ U ∨ e.1.2 ∈ U).length =
          (B.filter fun e => e.1.1 ∈ U ∨ e.1.2 ∈ U).length + 1 := by
        simp [ht]
      rw [hlen, pow_succ]
      have hinv : IgnInv U (step V e true) B := by
        intro z hz
        rcases hV z hz with h | ⟨y, hyU, hyV, g, hg, hgs⟩
        · exact Or.inl (subset_step_true V e h)
        · rcases List.mem_cons.1 hg with rfl | hgB
          · by_cases hzV : z ∈ V
            · exact Or.inl (subset_step_true V _ hzV)
            · left
              have hends := ends_eq_of_edgeSym hgs
              have hconf : IsConflict V g := by
                unfold edgeSym at hgs
                rcases Sym2.eq_iff.1 hgs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; rw [h1, h2]; exact ⟨hyV, hzV⟩
                · right; rw [h1, h2]; exact ⟨hzV, hyV⟩
              exact ends_mem_step_true hconf (by rw [hends]; simp)
          · exact Or.inr ⟨y, hyU, subset_step_true V e hyV, g, hgB, hgs⟩
      have h1 := ih (step V e true) hinv
      have h2 : 0 ≤ ex q B (step V e false) F := ex_nonneg q B _ hF
      nlinarith [mul_le_mul_of_nonneg_left h1 hp0, mul_nonneg hp1 h2]
    · have hlen : ((e :: B).filter fun e => e.1.1 ∈ U ∨ e.1.2 ∈ U).length =
          (B.filter fun e => e.1.1 ∈ U ∨ e.1.2 ∈ U).length := by
        simp [ht]
      rw [hlen]
      have hnU : e.1.1 ∉ U ∧ e.1.2 ∉ U := by tauto
      have hinv : ∀ β : Bool, IgnInv U (step V e β) B := by
        intro β z hz
        have hzne : z ≠ e.1.1 ∧ z ≠ e.1.2 := ⟨fun h => hnU.1 (h ▸ hz), fun h => hnU.2 (h ▸ hz)⟩
        rcases hV z hz with h | ⟨y, hyU, hyV, g, hg, hgs⟩
        · exact Or.inl ((mem_step_iff β (Or.inr hzne)).2 h)
        · have hyne : y ≠ e.1.1 ∧ y ≠ e.1.2 := ⟨fun h => hnU.1 (h ▸ hyU), fun h => hnU.2 (h ▸ hyU)⟩
          refine Or.inr ⟨y, hyU, (mem_step_iff β (Or.inr hyne)).2 hyV, g, ?_, hgs⟩
          rcases List.mem_cons.1 hg with rfl | hgB
          · exfalso
            have hends := ends_eq_of_edgeSym hgs
            have : z ∈ ends g := by rw [hends]; simp
            rcases mem_ends.1 this with h | h
            · exact hzne.1 h
            · exact hzne.2 h
          · exact hgB
      have h1 := mul_le_mul_of_nonneg_left (ih _ (hinv true)) hp0
      have h2 := mul_le_mul_of_nonneg_left (ih _ (hinv false)) hp1
      nlinarith [h1, h2]

/-- Lemma 5.6 (ignition). If `B(o, r) ⊆ V` and `B` is a `G`-window, the probability that `B(o, r + 1)` is inside the
final set is at least `p^N` for any `N ≥ mult Δ |B(o, r + 1)|`; in the form: `F ≥ c ≥ 0` on such sets. -/
theorem ignition {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) {Δ mult q : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) {B : List (Edge n)} (hB : IsGWindow G mult B) {o : Fin n}
    {V : Finset (Fin n)} {r : ℕ} (hV : ∀ z, G.dist o z ≤ r → z ∈ V)
    {F : Finset (Fin n) → ℝ} (hF : ∀ D, 0 ≤ F D) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ D : Finset (Fin n), (∀ z, G.dist o z ≤ r + 1 → z ∈ D) → c ≤ F D) :
    coefP q ^ (mult * (Δ * (Δ + 1) ^ (r + 1))) * c ≤ ex q B V F := by
  classical
  set U := ballF G o (r + 1) with hU
  have hinv : IgnInv U V B := by
    intro z hz
    rw [hU, mem_ballF] at hz
    by_cases hr : G.dist o z ≤ r
    · exact Or.inl (hV z hr)
    · right
      have hzo : z ≠ o := by
        intro h; subst h; simp at hr
      obtain ⟨hadj, hd⟩ := par_spec hG hzo
      obtain ⟨g, hgB, hgs⟩ := exists_gate hB hadj
      exact ⟨par G o z, mem_ballF.2 (by omega), hV _ (by omega), g, hgB, hgs⟩
  have h1 := ex_ign_rec (q := q) U hF (c := c) (fun D hD => hc D fun z hz => hD (by rw [hU, mem_ballF]; exact hz))
    B V hinv
  refine le_trans ?_ h1
  have hlen : (B.filter fun e => e.1.1 ∈ U ∨ e.1.2 ∈ U).length ≤ mult * (Δ * (Δ + 1) ^ (r + 1)) := by
    refine (card_touch_le hdeg hB U).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_ballF_le hG hdeg o (r + 1)))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (coefP_nonneg q) (coefP_le_one q) hlen) hc0

end StrongDesign.Thm4
