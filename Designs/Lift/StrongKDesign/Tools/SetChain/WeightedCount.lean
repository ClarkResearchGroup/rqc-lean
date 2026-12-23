import StrongKDesign.Tools.SetChain.Count

/-!
# Theorem 3: the weighted count on any connected graph

Theorem 3 of `Notes/13_12_single_log_middle_any_graph.tex`, Section 5. For a connected graph `G` with `E` edges,
`0 < λ < 1`, `0 ≤ μ ≤ (1 − √λ)/2`, `ω = 1 + μ/E` (more generally `1 + μ/Es`, see `weighted_count_cut`) and `1 ≤ a_max < L ≤ n`: if `H`, `D`, `j` satisfy the hypotheses
(a)–(c) of the note (with "`Γ` connected and covering `S`" replaced by an abstract predicate `Good Γ S` closed
under the steps of the process), then for weighted starts `(Aᵢ, Γᵢ, wᵢ)`

  `∑_{t ≤ T} ω^t ∑ᵢ wᵢ H(t, Aᵢ) ≤ (∑ᵢ wᵢ) (b₀ E/(1 − λ − μ) + λ b_L/(2(1 − λ)) ∑_{t ≤ T} ω^t)
      + c_S c_D (countConst λ · ℓ₀ a_max) ∑_{t < T} ω^t ∑_f j(t, f)`,

with `countConst λ = 2/(1 − λ) + 4 (2/(1 − λ) + 1) (4/(1 − λ) + 4/(1 − √λ)^3)` (`StartBound.lean`). The constant
does not depend on the degrees, on `n`, `L`, `T` or `E`.

## Main results

* `weighted_count_cut`: Theorem 3 with a time scale `Es ≥ 1` and `E ≤ Es |∂A|` at active sets.
* `weighted_count`: Theorem 3 (the case `Es = E`).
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

/-- **Theorem 3 (weighted count), cut version**: the time scale `Es ≥ 1` with `E ≤ Es |∂A|` at every
active set replaces `E` in `ω`, in the first-term potential. -/
theorem weighted_count_cut (hconn : G.Connected) (E : ℝ) (hE : E = G.edgeFinset.card)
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
    (T : ℕ) :
    let om := 1 + mu / Es
    ∑ t ∈ range (T + 1), om ^ t * ∑ i, w i * H t (A₀ i)
      ≤ (∑ i, w i) * (b0 * Es / (1 - lam - mu) + lam * bL / (2 * (1 - lam)) * ∑ t ∈ range (T + 1), om ^ t)
        + cS * cD * (countConst lam * ell0 * amax) * ∑ t ∈ range T, om ^ t * ∑ f : Sym2 V, j t f := by
  intro om
  have h2 : 2 ≤ Fintype.card V := by omega
  have hdeg := one_le_deg G hconn h2
  -- active sets have a crossing edge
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
  have hBE : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E := fun A => by
    rw [hE]; exact_mod_cast card_bd_le G A
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x0⟩ := hne
  have hE1 : 1 ≤ E := by
    have := hBpos {x0} (by simp) (by simp; omega)
    have h' := hBE {x0}
    have : (1 : ℝ) ≤ (bd G {x0}).card := by exact_mod_cast this
    linarith
  have hell0 : 0 ≤ ell0 :=
    (sum_nonneg fun i _ => by split_ifs <;> simp [hw i]).trans (hmult s(x0, x0))
  -- the claim at every start
  have hom : omC mu Es = om := rfl
  have hclaim : ∀ i, ∑ t ∈ range (T + 1), om ^ t * H t (A₀ i)
      ≤ (b0 * (Es / (1 - lam - mu)) + bL * (lam / (2 * (1 - lam))) * ∑ t ∈ range (T + 1), om ^ t)
        + cS * cD * ∑ t ∈ range T, om ^ t * ∑ f, j t f * Psi G lam mu Es L amax f (A₀ i, Γ₀ i, (A₀ i).card) := by
    intro i
    have := count_claim (G := G) (amax := amax) hdeg hlam0 hlam1 hmu0 hmu hE1 hEs hamax hBpos hcut hBE hb0 hbL hcS hcD
      hHempty hHinit hHL hstep hGoodD hGoodStep hj T (A₀ i, Γ₀ i, (A₀ i).card)
      ⟨hGood0 i, le_rfl, show (A₀ i).card < L by have := hAmax i; omega⟩ (hA1 i)
      (show (A₀ i).card < L by have := hAmax i; omega)
    rw [hom] at this
    exact this
  set K := ∑ t ∈ range (T + 1), om ^ t with hK
  set C := b0 * (Es / (1 - lam - mu)) + bL * (lam / (2 * (1 - lam))) * K with hC
  set cc := countConst lam * ell0 * amax with hcc
  have hom0 : 0 ≤ om := by
    have := div_nonneg hmu0 (by linarith : (0 : ℝ) ≤ Es); show 0 ≤ 1 + mu / Es; linarith
  -- multiply by the weights and sum
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hclaim i) (hw i)
  have eL : ∑ i, w i * ∑ t ∈ range (T + 1), om ^ t * H t (A₀ i)
      = ∑ t ∈ range (T + 1), om ^ t * ∑ i, w i * H t (A₀ i) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring
  have eR : ∑ i, w i * (C + cS * cD * ∑ t ∈ range T, om ^ t * ∑ f, j t f * Psi G lam mu Es L amax f
        (A₀ i, Γ₀ i, (A₀ i).card))
      = (∑ i, w i) * C + cS * cD * ∑ t ∈ range T, om ^ t * ∑ f, j t f *
        ∑ i, w i * Psi G lam mu Es L amax f (A₀ i, Γ₀ i, (A₀ i).card) := by
    have eb : ∀ i, w i * (C + cS * cD * ∑ t ∈ range T, om ^ t * ∑ f, j t f * Psi G lam mu Es L amax f
        (A₀ i, Γ₀ i, (A₀ i).card)) = w i * C + ∑ t ∈ range T, ∑ f,
          cS * cD * (om ^ t * (j t f * (w i * Psi G lam mu Es L amax f (A₀ i, Γ₀ i, (A₀ i).card)))) := by
      intro i
      rw [mul_add]
      congr 1
      simp only [mul_sum]
      exact sum_congr rfl fun t _ => sum_congr rfl fun f _ => by ring
    rw [sum_congr rfl fun i _ => eb i, sum_add_distrib, ← sum_mul, add_right_inj]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
  rw [eL, eR] at hsum
  have hsrc : cS * cD * ∑ t ∈ range T, om ^ t * ∑ f, j t f *
        ∑ i, w i * Psi G lam mu Es L amax f (A₀ i, Γ₀ i, (A₀ i).card)
      ≤ cS * cD * ∑ t ∈ range T, om ^ t * ∑ f, j t f * cc := by
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (hj t f)) (pow_nonneg hom0 t))
      (mul_nonneg hcS hcD)
    exact start_Psi_le hdeg hlam0 hlam1 hmu0 hmu hEs hamax f hell0 hw hA1 hAmax hinc hmult
  have e3 : cS * cD * ∑ t ∈ range T, om ^ t * ∑ f, j t f * cc
      = cS * cD * cc * ∑ t ∈ range T, om ^ t * ∑ f : Sym2 V, j t f := by
    simp only [mul_sum]
    exact sum_congr rfl fun t _ => sum_congr rfl fun f _ => by ring
  have e4 : (∑ i, w i) * C = (∑ i, w i) * (b0 * Es / (1 - lam - mu) + lam * bL / (2 * (1 - lam)) * K) := by
    rw [hC]; ring
  linarith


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
