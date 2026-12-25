import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.WeightedCount

/-!
# The weighted count on any connected graph, with the number of edges as time scale

The case `Es = E` of `weighted_count_cut`
(`Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/WeightedCount.lean`), which is Theorem 3 of
`Notes/13_12_single_log_middle_any_graph.tex`, Section 5.

## Main results

* `edge_cut_self`: in a connected graph, `1 ≤ E` and `E ≤ E |∂A|` for `1 ≤ |A| < L ≤ n`;
* `weighted_count`: Theorem 3.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- With `Es = E` the cut hypothesis holds on a connected graph with at least two vertices: also `1 ≤ E`. -/
theorem edge_cut_self (hconn : G.Connected) (E : ℝ) (hE : E = G.edgeFinset.card) {L : ℕ}
    (h2 : 2 ≤ Fintype.card V) (hLn : L ≤ Fintype.card V) (hL1 : 2 ≤ L) :
    1 ≤ E ∧ ∀ A : Finset V, 1 ≤ A.card → A.card < L → E ≤ E * (bd G A).card := by
  have hBpos : ∀ A : Finset V, 1 ≤ A.card → A.card < L → 1 ≤ (bd G A).card := by
    intro A h1 h2'
    obtain ⟨x, hx⟩ := card_pos.mp h1
    have : ∃ y, y ∉ A := by
      by_contra hcon
      push Not at hcon
      have : A = univ := eq_univ_iff_forall.mpr hcon
      rw [this, card_univ] at h2'
      omega
    obtain ⟨y, hy⟩ := this
    exact one_le_card_bd G hconn hx hy
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x0⟩ := hne
  have hE1 : 1 ≤ E := by
    have := hBpos {x0} (by simp) (by simp; omega)
    have h' : ((bd G {x0}).card : ℝ) ≤ E := by rw [hE]; exact_mod_cast card_bd_le G {x0}
    have : (1 : ℝ) ≤ (bd G {x0}).card := by exact_mod_cast this
    linarith
  refine ⟨hE1, fun A h1 h2' => ?_⟩
  have : (1 : ℝ) ≤ (bd G A).card := by exact_mod_cast hBpos A h1 h2'
  nlinarith

/-- **Theorem 3 (weighted count)** of `Notes/13_12_single_log_middle_any_graph.tex`. -/
theorem weighted_count (hconn : G.Connected) (E : ℝ) (hE : E = G.edgeFinset.card)
    {lam mu : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - Real.sqrt lam) / 2)
    {L amax : ℕ} (hamax : 1 ≤ amax) (haL : amax < L) (hLn : L ≤ Fintype.card V)
    (H D : ℕ → Finset V → ℝ) (j : ℕ → Sym2 V → ℝ) {b0 bL cS cD : ℝ}
    (hb0 : 0 ≤ b0) (hbL : 0 ≤ bL) (hcS : 0 ≤ cS) (hcD : 0 ≤ cD)
    (hHempty : ∀ t, H t ∅ = 0)
    (hHinit : ∀ A, A.card < L → H 0 A ≤ b0) (hHL : ∀ t A, A.card = L → H t A ≤ bL)
    (hstep : ∀ t A, 1 ≤ A.card → A.card < L →
      H (t + 1) A ≤ (1 - (bd G A).card / E) * H t A
        + lam / (2 * E) * ∑ p ∈ bd G A, (H t (A.erase p.1) + H t (insert p.2 A))
        + cS / E * ∑ p ∈ bd G A, D t (insert p.2 A))
    (Good : Finset (Sym2 V) → Finset V → Prop)
    (hGoodD : ∀ t Γ S, Good Γ S → D t S ≤ cD * ∑ f ∈ Γ, j t f)
    (hGoodStep : ∀ Γ A p, Good Γ A → p ∈ bd G A →
      Good (insert s(p.1, p.2) Γ) (insert p.2 A) ∧ Good (insert s(p.1, p.2) Γ) (A.erase p.1))
    (hj : ∀ t f, 0 ≤ j t f)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (A₀ : ι → Finset V) (Γ₀ : ι → Finset (Sym2 V)) {ell0 : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hA1 : ∀ i, 1 ≤ (A₀ i).card) (hAmax : ∀ i, (A₀ i).card ≤ amax)
    (hGood0 : ∀ i, Good (Γ₀ i) (A₀ i))
    (hinc : ∀ i, ∀ x ∈ A₀ i, ∃ y, G.Adj x y ∧ s(x, y) ∈ Γ₀ i)
    (hmult : ∀ g : Sym2 V, ∑ i, (if g ∈ Γ₀ i then w i else 0) ≤ ell0)
    (T : ℕ) :
    let om := 1 + mu / E
    ∑ t ∈ range (T + 1), om ^ t * ∑ i, w i * H t (A₀ i)
      ≤ (∑ i, w i) * (b0 * E / (1 - lam - mu) + lam * bL / (2 * (1 - lam)) * ∑ t ∈ range (T + 1), om ^ t)
        + cS * cD * (countConst lam * ell0 * amax) * ∑ t ∈ range T, om ^ t * ∑ f : Sym2 V, j t f := by
  intro om
  obtain ⟨hE1, hcut⟩ := edge_cut_self G hconn E hE (by omega) hLn (by omega)
  exact weighted_count_cut G hconn E hE hlam0 hlam1 hmu0 hmu hamax haL hLn E hE1 hcut H D j hb0 hbL hcS hcD
    hHempty hHinit hHL hstep Good hGoodD hGoodStep hj w A₀ Γ₀ hw hA1 hAmax hGood0 hinc hmult T

end StrongKDesign.SetChain
