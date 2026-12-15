import StrongKDesign.Tools.SetChain.OneStep

/-!
# The set process and its one-step operator

Section 5.1 of `Notes/13_12_single_log_middle_any_graph.tex`. A state is a triple `(A, Γ, m)`: a set of sites, the
set of edges kept so far and the largest size the set has had. It is active if `1 ≤ |A| < L`. One step at an
active state picks a crossing edge `p = (x, y) ∈ ∂A`, keeps the edge `xy`, and moves to `minus s p = (A − x, Γ', m)`
or `plus s p = (A + y, Γ', max m (|A| + 1))`; terms at inactive states count as `0`. The operator is

  `Q φ s = (1 − |∂A|/E) φ s + λ/(2E) ∑_{p ∈ ∂A} (𝟙[act] φ (minus s p) + 𝟙[act] φ (plus s p))`.

## Main results

* `State`, `ind`, `minus`, `plus`, `Q` (a linear map), `Inv` (the invariant: `Good Γ A`, `|A| ≤ m < L`).
* `Q_le_Qe`: comparison of `Q φ` with `Qe g` of `Notes` Lemma 5 when `φ ≤ c · g` at the state and its successors.
* `Q_mono`, `Q_nonneg`: monotonicity at a state, using only the active successors.
* `Q_one_le`: `Q 1 ≤ 1 − (1 − λ)|∂A|/E`.
* `inv_minus`, `inv_plus`: the invariant passes to active successors.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A state `(A, Γ, m)`. -/
abbrev State (V : Type*) := Finset V × Finset (Sym2 V) × ℕ

omit [Fintype V] [DecidableEq V] in
/-- `𝟙[1 ≤ |A| < L]`. -/
def ind (L : ℕ) (A : Finset V) : ℝ := if 1 ≤ A.card ∧ A.card < L then 1 else 0

/-- Remove the inside endpoint and keep the edge. -/
def minus (s : State V) (p : V × V) : State V := (s.1.erase p.1, insert s(p.1, p.2) s.2.1, s.2.2)

/-- Add the outside endpoint and keep the edge. -/
def plus (s : State V) (p : V × V) : State V :=
  (insert p.2 s.1, insert s(p.1, p.2) s.2.1, max s.2.2 (s.1.card + 1))

/-- The one-step operator, as a function. -/
def Qf (lam E : ℝ) (L : ℕ) (φ : State V → ℝ) (s : State V) : ℝ :=
  (1 - (bd G s.1).card / E) * φ s + lam / (2 * E) * ∑ p ∈ bd G s.1,
    (ind L (minus s p).1 * φ (minus s p) + ind L (plus s p).1 * φ (plus s p))

/-- The one-step operator `Q`. -/
def Q (lam E : ℝ) (L : ℕ) : (State V → ℝ) →ₗ[ℝ] (State V → ℝ) where
  toFun := Qf G lam E L
  map_add' φ ψ := by
    funext s
    simp only [Qf, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c φ := by
    funext s
    simp only [Qf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, sum_add_distrib]
    simp only [mul_sum]
    have h1 : ∀ p ∈ bd G s.1, lam / (2 * E) * (ind L (minus s p).1 * (c * φ (minus s p))) =
        c * (lam / (2 * E) * (ind L (minus s p).1 * φ (minus s p))) := fun _ _ => by ring
    have h2 : ∀ p ∈ bd G s.1, lam / (2 * E) * (ind L (plus s p).1 * (c * φ (plus s p))) =
        c * (lam / (2 * E) * (ind L (plus s p).1 * φ (plus s p))) := fun _ _ => by ring
    rw [sum_congr rfl h1, sum_congr rfl h2]
    ring

theorem Q_apply (lam E : ℝ) (L : ℕ) (φ : State V → ℝ) (s : State V) :
    Q G lam E L φ s = (1 - (bd G s.1).card / E) * φ s + lam / (2 * E) * ∑ p ∈ bd G s.1,
      (ind L (minus s p).1 * φ (minus s p) + ind L (plus s p).1 * φ (plus s p)) := rfl

/-- The invariant of the process: `Good Γ A` and `|A| ≤ m < L`. -/
def Inv (Good : Finset (Sym2 V) → Finset V → Prop) (L : ℕ) (s : State V) : Prop :=
  Good s.2.1 s.1 ∧ s.1.card ≤ s.2.2 ∧ s.2.2 < L

omit [Fintype V] [DecidableEq V] in
theorem ind_nonneg (L : ℕ) (A : Finset V) : 0 ≤ ind L A := by
  unfold ind; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem ind_le_one (L : ℕ) (A : Finset V) : ind L A ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem ind_mul_le {L : ℕ} {A : Finset V} {a b : ℝ} (hb : 0 ≤ b)
    (h : 1 ≤ A.card → A.card < L → a ≤ b) : ind L A * a ≤ b := by
  unfold ind
  split_ifs with hA
  · rw [one_mul]; exact h hA.1 hA.2
  · rw [zero_mul]; exact hb

variable {G}

/-- Comparison with the operator `Qe` on functions of sets. -/
theorem Q_le_Qe {lam E : ℝ} {L : ℕ} (hlam : 0 ≤ lam) (hE : 0 < E) {s : State V} {φ : State V → ℝ} {g : Finset V → ℝ} {c : ℝ}
    (h0 : φ s = c * g s.1)
    (hm : ∀ p ∈ bd G s.1, ind L (minus s p).1 * φ (minus s p) ≤ c * g (s.1.erase p.1))
    (hp : ∀ p ∈ bd G s.1, ind L (plus s p).1 * φ (plus s p) ≤ c * g (insert p.2 s.1)) :
    Q G lam E L φ s ≤ c * Qe G lam E g s.1 := by
  rw [Q_apply, Qe, h0]
  have hc : 0 ≤ lam / (2 * E) := div_nonneg hlam (by linarith)
  have hsum : ∑ p ∈ bd G s.1, (ind L (minus s p).1 * φ (minus s p) + ind L (plus s p).1 * φ (plus s p))
      ≤ c * ∑ p ∈ bd G s.1, (g (s.1.erase p.1) + g (insert p.2 s.1)) := by
    rw [mul_sum]
    exact sum_le_sum fun p hp' => by rw [mul_add]; exact add_le_add (hm p hp') (hp p hp')
  have := mul_le_mul_of_nonneg_left hsum hc
  nlinarith

/-- Monotonicity of `Q` at a state, using only the active successors. -/
theorem Q_mono {lam E : ℝ} {L : ℕ} (hlam : 0 ≤ lam) (hE : 0 < E) {s : State V}
    (hBE : ((bd G s.1).card : ℝ) ≤ E) {φ ψ : State V → ℝ} (h0 : φ s ≤ ψ s)
    (hm : ∀ p ∈ bd G s.1, 1 ≤ (minus s p).1.card → (minus s p).1.card < L →
      φ (minus s p) ≤ ψ (minus s p))
    (hp : ∀ p ∈ bd G s.1, 1 ≤ (plus s p).1.card → (plus s p).1.card < L →
      φ (plus s p) ≤ ψ (plus s p)) :
    Q G lam E L φ s ≤ Q G lam E L ψ s := by
  rw [Q_apply, Q_apply]
  have hc : 0 ≤ lam / (2 * E) := div_nonneg hlam (by linarith)
  have hcoef : 0 ≤ 1 - ((bd G s.1).card : ℝ) / E := by
    rw [sub_nonneg, div_le_one hE]; exact hBE
  have hind : ∀ (A : Finset V) (a b : ℝ), (1 ≤ A.card → A.card < L → a ≤ b) → ind L A * a ≤ ind L A * b := by
    intro A a b h
    unfold ind
    split_ifs with hA
    · rw [one_mul, one_mul]; exact h hA.1 hA.2
    · rw [zero_mul, zero_mul]
  have hsum : ∑ p ∈ bd G s.1, (ind L (minus s p).1 * φ (minus s p) + ind L (plus s p).1 * φ (plus s p))
      ≤ ∑ p ∈ bd G s.1, (ind L (minus s p).1 * ψ (minus s p) + ind L (plus s p).1 * ψ (plus s p)) :=
    sum_le_sum fun p hp' => add_le_add (hind _ _ _ (hm p hp')) (hind _ _ _ (hp p hp'))
  have := mul_le_mul_of_nonneg_left hsum hc
  have := mul_le_mul_of_nonneg_left h0 hcoef
  linarith

theorem Q_nonneg {lam E : ℝ} {L : ℕ} (hlam : 0 ≤ lam) (hE : 0 < E) {s : State V}
    (hBE : ((bd G s.1).card : ℝ) ≤ E) {φ : State V → ℝ} (hφ : ∀ s, 0 ≤ φ s) :
    0 ≤ Q G lam E L φ s := by
  have := Q_mono (G := G) (L := L) hlam hE hBE (φ := 0) (ψ := φ) (hφ s) (fun p _ _ _ => hφ _)
    (fun p _ _ _ => hφ _)
  rwa [map_zero] at this

/-- `Q 1 ≤ 1 − (1 − λ)|∂A|/E`. -/
theorem Q_one_le {lam E : ℝ} {L : ℕ} (hlam : 0 ≤ lam) (hE : 0 < E) (s : State V) :
    Q G lam E L (fun _ => 1) s ≤ 1 - (1 - lam) * (bd G s.1).card / E := by
  rw [Q_apply]
  have hc : 0 ≤ lam / (2 * E) := div_nonneg hlam (by linarith)
  have hsum : ∑ p ∈ bd G s.1, (ind L (minus s p).1 * 1 + ind L (plus s p).1 * 1)
      ≤ ∑ _p ∈ bd G s.1, (2 : ℝ) :=
    sum_le_sum fun p _ => by
      have := ind_le_one L (minus s p).1
      have := ind_le_one L (plus s p).1
      linarith
  rw [sum_const, nsmul_eq_mul] at hsum
  have := mul_le_mul_of_nonneg_left hsum hc
  have e : lam / (2 * E) * ((bd G s.1).card * 2) = lam * (bd G s.1).card / E := by
    field_simp
  have e2 : (1 - lam) * ((bd G s.1).card : ℝ) / E = (bd G s.1).card / E - lam * (bd G s.1).card / E := by
    ring
  rw [e2]
  linarith

theorem inv_minus {Good : Finset (Sym2 V) → Finset V → Prop} {L : ℕ}
    (hGoodStep : ∀ Γ A p, Good Γ A → p ∈ bd G A →
      Good (insert s(p.1, p.2) Γ) (insert p.2 A) ∧ Good (insert s(p.1, p.2) Γ) (A.erase p.1))
    {s : State V} (hs : Inv Good L s) {p : V × V} (hp : p ∈ bd G s.1) : Inv Good L (minus s p) := by
  refine ⟨(hGoodStep _ _ _ hs.1 hp).2, ?_, hs.2.2⟩
  exact (card_erase_le).trans hs.2.1

theorem inv_plus {Good : Finset (Sym2 V) → Finset V → Prop} {L : ℕ}
    (hGoodStep : ∀ Γ A p, Good Γ A → p ∈ bd G A →
      Good (insert s(p.1, p.2) Γ) (insert p.2 A) ∧ Good (insert s(p.1, p.2) Γ) (A.erase p.1))
    {s : State V} (hs : Inv Good L s) {p : V × V} (hp : p ∈ bd G s.1)
    (hL : (plus s p).1.card < L) : Inv Good L (plus s p) := by
  have hy := (mem_bd.mp hp).2.1
  have hc : (plus s p).1.card = s.1.card + 1 := card_insert_of_notMem hy
  refine ⟨(hGoodStep _ _ _ hs.1 hp).1, ?_, ?_⟩
  · rw [hc]; exact le_max_right _ _
  · show max s.2.2 (s.1.card + 1) < L
    rw [hc] at hL
    exact max_lt hs.2.2 hL

end StrongKDesign.SetChain
