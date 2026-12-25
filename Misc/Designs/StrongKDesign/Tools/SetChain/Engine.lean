import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Decay
import Misc.Designs.StrongKDesign.Tools.SetChain.WeightedCount

/-!
# Decay of the potential, with the number of edges as time scale

## Main results

* `setChain_decay`: the case `Es = E` of `setChain_decay_cut`
  (`Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/Decay.lean`):
  `x T ≤ 2 C0 (a E x 0 + β F0) / (1 + μ/E)^T + 2 C0 β F1 (1 + μ/E) E / μ` with `F0 = qf (∑ w) (b0 E/(1 − λ − μ))`,
  `F1 = qf (∑ w) (λ bL/(2(1 − λ)))`.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem setChain_decay (hconn : G.Connected) (E : ℝ) (hE : E = G.edgeFinset.card)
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
    (hmupos : 0 < mu)
    {x y P Z : ℕ → ℝ} {a β C0 cJ qf : ℝ}
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hC0 : 0 ≤ C0) (hcJ : 0 ≤ cJ) (hqf : 0 ≤ qf)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t)
    (hP : ∀ t, P t = x t - x (t + 1))
    (hxy : ∀ t, x t ≤ C0 * y t)
    (hstatic : ∀ t, y t ≤ a * E * P t + β * Z t)
    (hZ : ∀ t, Z t ≤ qf * ∑ i, w i * H t (A₀ i))
    (hjy : ∀ t, ∑ f : Sym2 V, j t f ≤ cJ * y t)
    (hsmall1 : β * (qf * (cS * cD * (countConst lam * ell0 * amax)) * cJ) ≤ 1 / 4)
    (hsmall2 : a * C0 * mu ≤ 1 / 4) (T : ℕ) :
    x T ≤ 2 * C0 * (a * E * x 0 + β * (qf * ((∑ i, w i) * (b0 * E / (1 - lam - mu))))) / (1 + mu / E) ^ T
      + 2 * C0 * β * (qf * ((∑ i, w i) * (lam * bL / (2 * (1 - lam))))) * (1 + mu / E) * E / mu := by
  have h2 : 2 ≤ Fintype.card V := by omega
  obtain ⟨hE1, hcut⟩ := edge_cut_self G hconn E hE h2 hLn (by omega)
  exact setChain_decay_cut G hconn E hE hlam0 hlam1 hmu0 hmu hamax haL hLn E hE1 hcut H D j hb0 hbL hcS hcD
    hHempty hHinit hHL hstep Good hGoodD hGoodStep hj w A₀ Γ₀ hw hA1 hAmax hGood0 hinc hmult hmupos ha hβ hC0 hcJ
    hqf hx hy hP hxy hstatic hZ hjy hsmall1 hsmall2 T

end StrongKDesign.SetChain
