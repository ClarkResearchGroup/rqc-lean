import StrongKDesign.Tools.SetChain.WeightedCount
import StrongKDesign.Tools.SetChain.CloseRec

/-!
# Decay of the potential from the weighted count and the closing recursion

Combines `StrongKDesign.SetChain.weighted_count` (Theorem 3) with `StrongKDesign.close_rec`. If a nonnegative
sequence `x` with production `P t = x t - x (t+1)` satisfies the static bound `y t ≤ a E P t + β Z t`, the
domination `x t ≤ C0 y t`, the bound `Z t ≤ qf ∑ᵢ wᵢ H(t, Aᵢ)` and `∑_f j t f ≤ cJ y t`, then the hypotheses of
`close_rec` hold with `F0, F1, K` read off from `weighted_count`.

## Main results

* `setChain_decay_cut`: the same with a time scale `Es ≥ 1` such that `E ≤ Es |∂A|` at active sets, static
  bound `y t ≤ a Es P t + β Z t`: `x T ≤ 2 C0 (a Es x 0 + β F0) / (1 + μ/Es)^T + 2 C0 β F1 (1 + μ/Es) Es / μ` with
  `F0 = qf (∑ w) (b0 Es/(1 − λ − μ))`.
* `setChain_decay`: `x T ≤ 2 C0 (a E x 0 + β F0) / (1 + μ/E)^T + 2 C0 β F1 (1 + μ/E) E / μ` with
  `F0 = qf (∑ w) (b0 E/(1 − λ − μ))`, `F1 = qf (∑ w) (λ bL/(2(1 − λ)))`.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Decay with a separate time scale `Es`**: `ω = 1 + μ/Es` where `E ≤ Es |∂A|` at active sets. -/
theorem setChain_decay_cut (hconn : G.Connected) (E : ℝ) (hE : E = G.edgeFinset.card)
    {lam mu : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - Real.sqrt lam) / 2)
    {L amax : ℕ} (hamax : 1 ≤ amax) (haL : amax < L) (hLn : L ≤ Fintype.card V)
    (Es : ℝ) (hEs : 1 ≤ Es)
    (hcut : ∀ A : Finset V, 1 ≤ A.card → A.card < L → E ≤ Es * (bd G A).card)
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
    (hstatic : ∀ t, y t ≤ a * Es * P t + β * Z t)
    (hZ : ∀ t, Z t ≤ qf * ∑ i, w i * H t (A₀ i))
    (hjy : ∀ t, ∑ f : Sym2 V, j t f ≤ cJ * y t)
    (hsmall1 : β * (qf * (cS * cD * (countConst lam * ell0 * amax)) * cJ) ≤ 1 / 4)
    (hsmall2 : a * C0 * mu ≤ 1 / 4) (T : ℕ) :
    x T ≤ 2 * C0 * (a * Es * x 0 + β * (qf * ((∑ i, w i) * (b0 * Es / (1 - lam - mu))))) / (1 + mu / Es) ^ T
      + 2 * C0 * β * (qf * ((∑ i, w i) * (lam * bL / (2 * (1 - lam))))) * (1 + mu / Es) * Es / mu := by
  -- basic facts
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x0⟩ := hne
  have hE0 : 0 < Es := by linarith
  have hell0 : 0 ≤ ell0 :=
    (sum_nonneg fun i _ => by split_ifs <;> simp [hw i]).trans (hmult s(x0, x0))
  have hs1 : Real.sqrt lam < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hlam0.le hlam1
  have hd1 : 0 < 1 - lam := by linarith
  have hd2 : 0 < 1 - Real.sqrt lam := by linarith
  have hcc : 0 ≤ countConst lam := by
    unfold countConst
    have h3 : 0 < (1 - Real.sqrt lam) ^ 3 := pow_pos hd2 3
    have e1 : 0 ≤ 2 / (1 - lam) := by positivity
    have e2 : 0 ≤ 4 / (1 - lam) + 4 / (1 - Real.sqrt lam) ^ 3 := by positivity
    have e3 : 0 ≤ 2 / (1 - lam) + 1 := by linarith
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) e3) e2
    linarith
  have hc : 0 ≤ cS * cD * (countConst lam * ell0 * amax) :=
    mul_nonneg (mul_nonneg hcS hcD) (mul_nonneg (mul_nonneg hcc hell0) (Nat.cast_nonneg _))
  have hWs : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have hom0 : 0 ≤ 1 + mu / Es := by have := div_nonneg hmu0 hE0.le; linarith
  have hlb : 0 ≤ lam * bL / (2 * (1 - lam)) := by positivity
  refine close_rec (E := Es) (F0 := qf * ((∑ i, w i) * (b0 * Es / (1 - lam - mu))))
    (F1 := qf * ((∑ i, w i) * (lam * bL / (2 * (1 - lam)))))
    (K := qf * (cS * cD * (countConst lam * ell0 * amax)) * cJ)
    hE0 ha hβ hC0 (mul_nonneg (mul_nonneg hqf hc) hcJ) (mul_nonneg hqf (mul_nonneg hWs hlb)) hmupos
    hx hy hP hxy hstatic ?_ hsmall1 hsmall2 T
  intro T'
  have wc := weighted_count_cut G hconn E hE hlam0 hlam1 hmu0 hmu hamax haL hLn Es hEs hcut H D j hb0 hbL hcS hcD hHempty
    hHinit hHL hstep Good hGoodD hGoodStep hj w A₀ Γ₀ hw hA1 hAmax hGood0 hinc hmult T'
  dsimp only at wc
  set S := ∑ t ∈ range (T' + 1), (1 + mu / Es) ^ t with hS
  have h1 : ∑ t ∈ range (T' + 1), (1 + mu / Es) ^ t * Z t
      ≤ qf * ∑ t ∈ range (T' + 1), (1 + mu / Es) ^ t * ∑ i, w i * H t (A₀ i) := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    have := mul_le_mul_of_nonneg_left (hZ t) (pow_nonneg hom0 t)
    linarith
  have h2' : ∑ t ∈ range T', (1 + mu / Es) ^ t * ∑ f : Sym2 V, j t f
      ≤ cJ * ∑ t ∈ range T', (1 + mu / Es) ^ t * y t := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    have := mul_le_mul_of_nonneg_left (hjy t) (pow_nonneg hom0 t)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2'
    (mul_nonneg hqf hc)
  have h4 := mul_le_mul_of_nonneg_left wc hqf
  have e : qf * ((∑ i, w i) * (b0 * Es / (1 - lam - mu) + lam * bL / (2 * (1 - lam)) * S)
        + cS * cD * (countConst lam * ell0 * amax) * ∑ t ∈ range T', (1 + mu / Es) ^ t * ∑ f : Sym2 V, j t f)
      = qf * ((∑ i, w i) * (b0 * Es / (1 - lam - mu))) + qf * ((∑ i, w i) * (lam * bL / (2 * (1 - lam)))) * S
        + qf * (cS * cD * (countConst lam * ell0 * amax)) *
          ∑ t ∈ range T', (1 + mu / Es) ^ t * ∑ f : Sym2 V, j t f := by ring
  have e' : qf * (cS * cD * (countConst lam * ell0 * amax)) * cJ * ∑ t ∈ range T', (1 + mu / Es) ^ t * y t
      = qf * (cS * cD * (countConst lam * ell0 * amax)) * (cJ * ∑ t ∈ range T', (1 + mu / Es) ^ t * y t) := by
    ring
  rw [e] at h4
  rw [e']
  linarith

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
