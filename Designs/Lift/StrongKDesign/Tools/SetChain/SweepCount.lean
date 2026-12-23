import Mathlib

/-!
# The weighted count for a fixed gate list

Lemma 8 of `Notes/strong_designs_unified.pdf` (Section 2.9) for windows of gates in a fixed order. A gate on the pair
`(x, y)` satisfies the one-step inequality `GateStep`: `H₁ A ≤ H₀ A` if the pair does not cross `A`, and
`H₁ A ≤ λ/2 (H₀ (A ∖ x) + H₀ (A ∪ y)) + κ D(A ∪ y)` if it does. The two sets on the right are the preimages of `A`
under the two maps that send `x` and `y` to one of them (`pull`).

The count is a statement about a weighted family of sets `A k` with discounts `u k` and retained edge sets `Γ k`. For
one gate, the weighted sum over the family is at most the mean over the two choices of the endpoint, and both choices
preserve the invariants `FamInv`: the load of a site does not grow, since the new sets are preimages under one map. An
edge enters a retained set only at a gate on that edge, so its load grows by at most twice the site load per gate.

## Main results

* `pull_of_not_cross`, `pull_fst`, `pull_snd`: the preimages;
* `gate_term`: one gate, one set;
* `window_count`: one window of gates;
* `sweep_count`: `s` windows.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Preimages under the endpoint maps -/

/-- The preimage of `A` under the map that sends `x` and `y` to `c` and fixes the other sites. -/
def pull (x y c : V) (A : Finset V) : Finset V := univ.filter fun v => (if v = x ∨ v = y then c else v) ∈ A

/-- The pair `(x, y)` crosses `A`. -/
def Cross (x y : V) (A : Finset V) : Prop := ¬(x ∈ A ↔ y ∈ A)

instance (x y : V) (A : Finset V) : Decidable (Cross x y A) := by unfold Cross; infer_instance

theorem mem_pull {x y c v : V} {A : Finset V} : v ∈ pull x y c A ↔ (if v = x ∨ v = y then c else v) ∈ A := by
  simp [pull]

theorem pull_of_not_cross {x y c : V} {A : Finset V} (h : ¬Cross x y A) (hc : c = x ∨ c = y) :
    pull x y c A = A := by
  have h' : x ∈ A ↔ y ∈ A := not_not.1 h
  ext v
  rw [mem_pull]
  split_ifs with hv
  · rcases hc with rfl | rfl <;> rcases hv with rfl | rfl <;> tauto
  · rfl

/-- `x ∈ A`, `y ∉ A`, choice `x`: the site `y` is added. -/
theorem pull_fst {x y : V} {A : Finset V} (hx : x ∈ A) : pull x y x A = insert y A := by
  ext v
  rw [mem_pull, mem_insert]
  split_ifs with hv
  · rcases hv with rfl | rfl <;> simp [hx]
  · push Not at hv
    simp [hv.2]

/-- `x ∈ A`, `y ∉ A`, choice `y`: the site `x` is removed. -/
theorem pull_snd {x y : V} {A : Finset V} (hy : y ∉ A) : pull x y y A = A.erase x := by
  ext v
  rw [mem_pull, mem_erase]
  split_ifs with hv
  · rcases hv with rfl | rfl <;> simp [hy]
  · push Not at hv
    simp [hv.1]

theorem pull_comm (x y c : V) (A : Finset V) : pull x y c A = pull y x c A := by
  ext v
  rw [mem_pull, mem_pull]
  simp only [or_comm]

theorem pull_subset {x y c : V} {A : Finset V} : pull x y c A ⊆ insert x (insert y A) := by
  intro v hv
  rw [mem_pull] at hv
  rw [mem_insert, mem_insert]
  split_ifs at hv with h
  · tauto
  · exact Or.inr (Or.inr hv)

theorem card_pull_le {x y c : V} {A : Finset V} (h : Cross x y A) : (pull x y c A).card ≤ A.card + 1 := by
  refine (card_le_card pull_subset).trans ?_
  unfold Cross at h
  by_cases hx : x ∈ A
  · rw [insert_eq_of_mem (mem_insert_of_mem hx)]
    exact card_insert_le _ _
  · have hy : y ∈ A := by tauto
    rw [insert_eq_of_mem hy]
    exact card_insert_le _ _

/-! ## One gate -/

/-- The one-step inequality of a gate on `(x, y)`, for sets of size between `1` and `L − 1`. -/
def GateStep (x y : V) (lam κ : ℝ) (L : ℕ) (H₁ H₀ D : Finset V → ℝ) : Prop :=
  ∀ A : Finset V, 1 ≤ A.card → A.card < L →
    (¬Cross x y A → H₁ A ≤ H₀ A) ∧
    (Cross x y A → H₁ A ≤ lam / 2 * (H₀ (pull x y x A) + H₀ (pull x y y A)) + κ * D (insert x (insert y A)))

/-- The retained edge set after a gate on `(x, y)`. -/
def nextE (x y : V) (A : Finset V) (Γ : Finset (Sym2 V)) : Finset (Sym2 V) :=
  if Cross x y A then insert s(x, y) Γ else Γ

/-- The discount after a gate on `(x, y)`: `0` after a stop, a factor `λ` for a crossing. -/
def nextU (x y : V) (lam : ℝ) (L : ℕ) (A : Finset V) (u : ℝ) : ℝ :=
  if A.card = 0 ∨ L ≤ A.card then 0 else if Cross x y A then lam * u else u

omit [Fintype V] in
theorem nextU_nonneg {x y : V} {lam : ℝ} {L : ℕ} {A : Finset V} {u : ℝ} (hlam : 0 ≤ lam) (hu : 0 ≤ u) :
    0 ≤ nextU x y lam L A u := by
  unfold nextU
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hlam hu
  · exact hu

omit [Fintype V] in
theorem nextU_le {x y : V} {lam : ℝ} {L : ℕ} {A : Finset V} {u : ℝ} (hlam1 : lam ≤ 1) (hu : 0 ≤ u) :
    nextU x y lam L A u ≤ u := by
  unfold nextU
  split_ifs
  · exact hu
  · exact mul_le_of_le_one_left hu hlam1
  · exact le_rfl

/-- **One gate, one set.** -/
theorem gate_term {x y : V} {lam κ bL cD : ℝ} {L : ℕ} {H₁ H₀ D : Finset V → ℝ} {J : Sym2 V → ℝ}
    (hlam1 : lam < 1) (hκ : 0 ≤ κ) (hbL : 0 ≤ bL) (hcD : 0 ≤ cD) (hJ : ∀ f, 0 ≤ J f)
    (hstep : GateStep x y lam κ L H₁ H₀ D) (hempty : H₁ ∅ = 0) (htop : ∀ A, A.card = L → H₁ A ≤ bL)
    {A : Finset V} {Γ : Finset (Sym2 V)} {u : ℝ} (hu : 0 ≤ u) (hsize : u = 0 ∨ A.card ≤ L)
    (hD : Cross x y A → D (insert x (insert y A)) ≤ cD * ∑ f ∈ insert s(x, y) Γ, J f) :
    u * H₁ A ≤ 1 / 2 * (nextU x y lam L A u * H₀ (pull x y x A) + nextU x y lam L A u * H₀ (pull x y y A)) +
      bL * (u - nextU x y lam L A u) +
      κ * cD / (1 - lam) * ((u - nextU x y lam L A u) * ∑ f ∈ nextE x y A Γ, J f) := by
  have h1 : 0 < 1 - lam := by linarith
  have hK : 0 ≤ κ * cD / (1 - lam) := div_nonneg (mul_nonneg hκ hcD) h1.le
  by_cases hstop : A.card = 0 ∨ L ≤ A.card
  · have e : nextU x y lam L A u = 0 := by simp only [nextU, hstop, ↓reduceIte]
    rw [e]
    have hS : 0 ≤ ∑ f ∈ nextE x y A Γ, J f := sum_nonneg fun f _ => hJ f
    have h2 : 0 ≤ κ * cD / (1 - lam) * ((u - 0) * ∑ f ∈ nextE x y A Γ, J f) :=
      mul_nonneg hK (mul_nonneg (by linarith) hS)
    have h3 : u * H₁ A ≤ bL * u := by
      rcases hstop with h0 | hL
      · rw [card_eq_zero.1 h0, hempty, mul_zero]
        exact mul_nonneg hbL hu
      · rcases hsize with h0 | hs
        · rw [h0]; simp
        · rw [mul_comm bL]
          exact mul_le_mul_of_nonneg_left (htop A (le_antisymm hs hL)) hu
    linarith
  · push Not at hstop
    obtain ⟨hnc, hc⟩ := hstep A (by omega) hstop.2
    have hs' : ¬(A.card = 0 ∨ L ≤ A.card) := by push Not; exact hstop
    by_cases hx : Cross x y A
    · have e : nextU x y lam L A u = lam * u := by simp only [nextU, hs', hx, ↓reduceIte]
      have eE : nextE x y A Γ = insert s(x, y) Γ := by simp only [nextE, hx, ↓reduceIte]
      rw [e, eE]
      have h2 := mul_le_mul_of_nonneg_left (hc hx) hu
      have h3 := mul_le_mul_of_nonneg_left (hD hx) (mul_nonneg hu hκ)
      have h4 : 0 ≤ bL * (u - lam * u) := mul_nonneg hbL (by nlinarith)
      have h5 : κ * cD / (1 - lam) * ((u - lam * u) * ∑ f ∈ insert s(x, y) Γ, J f) =
          u * κ * (cD * ∑ f ∈ insert s(x, y) Γ, J f) := by
        field_simp
      rw [h5]
      nlinarith only [h2, h3, h4]
    · have e : nextU x y lam L A u = u := by simp only [nextU, hs', hx, ↓reduceIte]
      rw [e, pull_of_not_cross hx (Or.inl rfl), pull_of_not_cross hx (Or.inr rfl)]
      have h2 := mul_le_mul_of_nonneg_left (hnc hx) hu
      simp only [sub_self, zero_mul, mul_zero, add_zero]
      linarith

/-! ## The invariants of a family -/

variable {ι : Type*} [Fintype ι]

/-- The invariants of a weighted family of sets: discounts between `0` and `ρ w`, sizes at most `L` where the discount
is not zero, retained edge sets that are good for the current sets, and site load at most `ℓ`. -/
structure FamInv (w : ι → ℝ) (Good : Finset (Sym2 V) → Finset V → Prop) (L : ℕ) (ρ ℓ : ℝ)
    (u : ι → ℝ) (A : ι → Finset V) (Γ : ι → Finset (Sym2 V)) : Prop where
  nonneg : ∀ k, 0 ≤ u k
  le : ∀ k, u k ≤ ρ * w k
  size : ∀ k, u k = 0 ∨ (A k).card ≤ L
  good : ∀ k, Good (Γ k) (A k)
  site : ∀ v, ∑ k, (if v ∈ A k then w k else 0) ≤ ℓ

section Family

variable {w : ι → ℝ} {Good : Finset (Sym2 V) → Finset V → Prop} {L : ℕ} {ρ ℓ : ℝ}
  {u : ι → ℝ} {A : ι → Finset V} {Γ : ι → Finset (Sym2 V)}

/-- The invariants are preserved by a gate, for both endpoint choices. -/
theorem FamInv.step (h : FamInv w Good L ρ ℓ u A Γ) {x y c : V} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hc : c = x ∨ c = y)
    (hmono : ∀ Γ S S', S' ⊆ S → Good Γ S → Good Γ S')
    (hstep : ∀ Γ S, Good Γ S → Cross x y S → Good (insert s(x, y) Γ) (insert x (insert y S))) :
    FamInv w Good L ρ ℓ (fun k => nextU x y lam L (A k) (u k)) (fun k => pull x y c (A k))
      (fun k => nextE x y (A k) (Γ k)) where
  nonneg k := nextU_nonneg hlam0 (h.nonneg k)
  le k := (nextU_le hlam1 (h.nonneg k)).trans (h.le k)
  size k := by
    by_cases hs : (A k).card = 0 ∨ L ≤ (A k).card
    · left; simp only [nextU, hs, ↓reduceIte]
    · right
      push Not at hs
      by_cases hx : Cross x y (A k)
      · have := card_pull_le (c := c) hx
        omega
      · show (pull x y c (A k)).card ≤ L
        rw [pull_of_not_cross hx hc]
        omega
  good k := by
    show Good (nextE x y (A k) (Γ k)) (pull x y c (A k))
    by_cases hx : Cross x y (A k)
    · simp only [nextE, hx, ↓reduceIte]
      exact hmono _ _ _ pull_subset (hstep _ _ (h.good k) hx)
    · simp only [nextE, hx, ↓reduceIte]
      rw [pull_of_not_cross hx hc]
      exact h.good k
  site v := by
    have := h.site (if v = x ∨ v = y then c else v)
    simpa only [mem_pull] using this

omit [Fintype V] in
/-- The weight of the sets crossed by a gate is at most twice the site load. -/
theorem FamInv.cross_load (h : FamInv w Good L ρ ℓ u A Γ) (hw : ∀ k, 0 ≤ w k) (x y : V) :
    ∑ k, (if Cross x y (A k) then w k else 0) ≤ 2 * ℓ := by
  have h1 : ∀ k, (if Cross x y (A k) then w k else 0) ≤
      (if x ∈ A k then w k else 0) + (if y ∈ A k then w k else 0) := by
    intro k
    have := hw k
    unfold Cross
    by_cases hx : x ∈ A k <;> by_cases hy : y ∈ A k <;> simp [hx, hy, this]
  calc _ ≤ ∑ k, ((if x ∈ A k then w k else 0) + (if y ∈ A k then w k else 0)) := sum_le_sum fun k _ => h1 k
    _ ≤ 2 * ℓ := by rw [sum_add_distrib]; linarith [h.site x, h.site y]

omit [Fintype V] in
/-- The edge load after a gate. -/
theorem edge_load_step (h : FamInv w Good L ρ ℓ u A Γ) (hw : ∀ k, 0 ≤ w k) (x y : V) (f : Sym2 V) :
    ∑ k, (if f ∈ nextE x y (A k) (Γ k) then w k else 0) ≤
      ∑ k, (if f ∈ Γ k then w k else 0) + (if s(x, y) = f then 2 * ℓ else 0) := by
  by_cases hf : s(x, y) = f
  · simp only [hf, ↓reduceIte]
    refine le_trans ?_ (add_le_add_right (h.cross_load hw x y) _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have := hw k
    unfold nextE
    by_cases hx : Cross x y (A k) <;> by_cases hΓ : f ∈ Γ k <;> simp [hx, hΓ, hf, this]
  · simp only [hf, ↓reduceIte, add_zero]
    refine sum_le_sum fun k _ => ?_
    have hf' : f ≠ s(x, y) := fun h => hf h.symm
    have := hw k
    unfold nextE
    by_cases hx : Cross x y (A k) <;> simp [hx, hf']

omit [Fintype V] in
/-- The source potential after a gate. -/
theorem source_step (h : FamInv w Good L ρ ℓ u A Γ) (hw : ∀ k, 0 ≤ w k) (hρ : 0 ≤ ρ) {J : Sym2 V → ℝ}
    (hJ : ∀ f, 0 ≤ J f) (x y : V) :
    ∑ k, u k * ∑ f ∈ nextE x y (A k) (Γ k), J f ≤
      ∑ k, u k * ∑ f ∈ Γ k, J f + 2 * ℓ * ρ * J s(x, y) := by
  have h1 : ∀ k, u k * ∑ f ∈ nextE x y (A k) (Γ k), J f ≤
      u k * ∑ f ∈ Γ k, J f + (if Cross x y (A k) then w k else 0) * (ρ * J s(x, y)) := by
    intro k
    unfold nextE
    by_cases hx : Cross x y (A k)
    · simp only [hx, ↓reduceIte]
      have h2 : ∑ f ∈ insert s(x, y) (Γ k), J f ≤ J s(x, y) + ∑ f ∈ Γ k, J f := by
        by_cases hm : s(x, y) ∈ Γ k
        · rw [insert_eq_of_mem hm]; linarith [hJ s(x, y)]
        · rw [sum_insert hm]
      have h3 := mul_le_mul_of_nonneg_left h2 (h.nonneg k)
      have h4 := mul_le_mul_of_nonneg_right (h.le k) (hJ s(x, y))
      linarith
    · simp only [hx, ↓reduceIte, zero_mul, add_zero]
      exact le_rfl
  calc _ ≤ ∑ k, (u k * ∑ f ∈ Γ k, J f + (if Cross x y (A k) then w k else 0) * (ρ * J s(x, y))) :=
        sum_le_sum fun k _ => h1 k
    _ = ∑ k, u k * ∑ f ∈ Γ k, J f + (∑ k, (if Cross x y (A k) then w k else 0)) * (ρ * J s(x, y)) := by
        rw [sum_add_distrib, sum_mul]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (h.cross_load hw x y) (mul_nonneg hρ (hJ s(x, y)))
        linarith

end Family

/-! ## One window -/

/-- The number of gates `i ∈ [a, m)` on the edge `f`. -/
def cntE (e : ℕ → V × V) (a m : ℕ) (f : Sym2 V) : ℕ := ((Ico a m).filter fun i => s((e i).1, (e i).2) = f).card

omit [Fintype V] in
theorem cntE_succ (e : ℕ → V × V) {a m : ℕ} (h : a < m) (f : Sym2 V) :
    (cntE e a m f : ℝ) = cntE e (a + 1) m f + (if s((e a).1, (e a).2) = f then 1 else 0) := by
  unfold cntE
  rw [← insert_Ico_add_one_left_eq_Ico h, filter_insert]
  split_ifs with hf
  · rw [card_insert_of_notMem (by simp)]; push_cast; ring
  · simp

/-- **One window.** The gates `e 0, …, e (m − 1)` act in this order; `H i` is the function before gate `i`. If every
family with discounts `λ ρ w` and the enlarged edge load satisfies the bound `C + b_L ∑ u` at the start of the window,
then every family with discounts `ρ w` satisfies it at the end of the window up to the sources of the window. -/
theorem window_count {m : ℕ} (hm : 1 ≤ m) (e : ℕ → V × V) (H D : ℕ → Finset V → ℝ) (J : Sym2 V → ℝ)
    {lam κ bL cD ρ ℓ ℓE C : ℝ} {L : ℕ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hκ : 0 ≤ κ) (hbL : 0 ≤ bL) (hcD : 0 ≤ cD) (hJ : ∀ f, 0 ≤ J f)
    (hρ : 0 ≤ ρ)
    (hstep : ∀ i < m, GateStep (e i).1 (e i).2 lam κ L (H (i + 1)) (H i) (D i))
    (hempty : ∀ i ≤ m, H i ∅ = 0) (htop : ∀ i ≤ m, ∀ A, A.card = L → H i A ≤ bL)
    (hcross : ∀ A : Finset V, 1 ≤ A.card → A.card < L → ∃ i < m, Cross (e i).1 (e i).2 A)
    (Good : Finset (Sym2 V) → Finset V → Prop)
    (hmono : ∀ Γ S S', S' ⊆ S → Good Γ S → Good Γ S')
    (hgstep : ∀ i < m, ∀ Γ S, Good Γ S → Cross (e i).1 (e i).2 S →
      Good (insert s((e i).1, (e i).2) Γ) (insert (e i).1 (insert (e i).2 S)))
    (hD : ∀ i < m, ∀ Γ S, Good Γ S → D i S ≤ cD * ∑ f ∈ Γ, J f)
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hbase : ∀ u A Γ, FamInv w Good L (lam * ρ) ℓ u A Γ →
      (∀ f, ∑ k, (if f ∈ Γ k then w k else 0) ≤ ℓE + 2 * ℓ * cntE e 0 m f) →
      ∑ k, u k * H 0 (A k) ≤ C + bL * ∑ k, u k)
    {u : ι → ℝ} {A : ι → Finset V} {Γ : ι → Finset (Sym2 V)} (hinv : FamInv w Good L ρ ℓ u A Γ)
    (hload : ∀ f, ∑ k, (if f ∈ Γ k then w k else 0) ≤ ℓE) :
    ∑ k, u k * H m (A k) ≤ C + bL * ∑ k, u k +
      κ * cD / (1 - lam) * (∑ k, u k * ∑ f ∈ Γ k, J f +
        2 * ℓ * ρ * ∑ i ∈ range m, J s((e i).1, (e i).2)) := by
  have hK : 0 ≤ κ * cD / (1 - lam) := div_nonneg (mul_nonneg hκ hcD) (by linarith)
  suffices key : ∀ i ≤ m, ∀ u A Γ, FamInv w Good L ρ ℓ u A Γ →
      (∀ k, u k ≤ lam * ρ * w k ∨ ((i < m → 1 ≤ (A k).card ∧ (A k).card < L) ∧
        ∀ i', i ≤ i' → i' < m → ¬Cross (e i').1 (e i').2 (A k))) →
      (∀ f, ∑ k, (if f ∈ Γ k then w k else 0) ≤ ℓE + 2 * ℓ * cntE e i m f) →
      ∑ k, u k * H i (A k) ≤ C + bL * ∑ k, u k +
        κ * cD / (1 - lam) * (∑ k, u k * ∑ f ∈ Γ k, J f +
          2 * ℓ * ρ * ∑ i' ∈ range i, J s((e i').1, (e i').2)) by
    refine key m le_rfl u A Γ hinv (fun k => Or.inr ⟨fun h => absurd h (lt_irrefl _), fun i' h1 h2 => by omega⟩)
      (fun f => ?_)
    have : cntE e m m f = 0 := by simp [cntE]
    rw [this]
    simpa using hload f
  intro i
  induction i with
  | zero =>
    intro _ u A Γ hinv htr hl
    have hinv' : FamInv w Good L (lam * ρ) ℓ u A Γ :=
      { nonneg := hinv.nonneg
        le := fun k => by
          rcases htr k with h | ⟨h1, h2⟩
          · exact h
          · obtain ⟨h3, h4⟩ := h1 (by omega)
            obtain ⟨i', hi', hx⟩ := hcross (A k) h3 h4
            exact absurd hx (h2 i' (Nat.zero_le _) hi')
        size := hinv.size
        good := hinv.good
        site := hinv.site }
    have h1 := hbase u A Γ hinv' hl
    have h2 : 0 ≤ κ * cD / (1 - lam) * (∑ k, u k * ∑ f ∈ Γ k, J f +
        2 * ℓ * ρ * ∑ i' ∈ range 0, J s((e i').1, (e i').2)) := by
      rw [range_zero, sum_empty, mul_zero, add_zero]
      exact mul_nonneg hK (sum_nonneg fun k _ => mul_nonneg (hinv.nonneg k) (sum_nonneg fun f _ => hJ f))
    linarith
  | succ i ih =>
    intro him u A Γ hinv htr hl
    have hi : i < m := him
    set x := (e i).1 with hx
    set y := (e i).2 with hy
    set u' : ι → ℝ := fun k => nextU x y lam L (A k) (u k) with hu'
    set Γ' : ι → Finset (Sym2 V) := fun k => nextE x y (A k) (Γ k) with hΓ'
    -- the bound for one endpoint choice
    have hone : ∀ c, (c = x ∨ c = y) → ∑ k, u' k * H i (pull x y c (A k)) ≤ C + bL * ∑ k, u' k +
        κ * cD / (1 - lam) * (∑ k, u' k * ∑ f ∈ Γ' k, J f +
          2 * ℓ * ρ * ∑ i' ∈ range i, J s((e i').1, (e i').2)) := by
      intro c hc
      refine ih hi.le u' (fun k => pull x y c (A k)) Γ' (hinv.step hlam0 hlam1.le hc hmono (hgstep i hi))
        (fun k => ?_) (fun f => ?_)
      · by_cases hs : (A k).card = 0 ∨ L ≤ (A k).card
        · left
          have : u' k = 0 := by simp only [hu', nextU, hs, ↓reduceIte]
          rw [this]
          exact mul_nonneg (mul_nonneg hlam0 hρ) (hw k)
        · by_cases hxA : Cross x y (A k)
          · left
            have : u' k = lam * u k := by simp only [hu', nextU, hs, hxA, ↓reduceIte]
            rw [this, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hinv.le k) hlam0
          · rcases htr k with h | ⟨-, h2⟩
            · exact Or.inl ((nextU_le hlam1.le (hinv.nonneg k)).trans h)
            · right
              simp only [pull_of_not_cross hxA hc]
              refine ⟨fun _ => by push Not at hs; omega, fun i' h3 h4 => ?_⟩
              rcases h3.eq_or_lt with rfl | h5
              · exact hxA
              · exact h2 i' h5 h4
      · have h1 := edge_load_step hinv hw x y f
        have h2 := hl f
        have h3 := cntE_succ e hi f
        rw [h3, mul_add]
        have h4 : (2 * ℓ * if s((e i).1, (e i).2) = f then (1 : ℝ) else 0) = if s(x, y) = f then 2 * ℓ else 0 := by
          rw [mul_ite, mul_one, mul_zero]
        rw [h4]
        linarith
    have h1 := hone x (Or.inl rfl)
    have h2 := hone y (Or.inr rfl)
    -- the gate, summed over the family
    have hterm : ∀ k, u k * H (i + 1) (A k) ≤
        1 / 2 * (u' k * H i (pull x y x (A k)) + u' k * H i (pull x y y (A k))) + bL * (u k - u' k) +
        κ * cD / (1 - lam) * ((u k - u' k) * ∑ f ∈ Γ' k, J f) := fun k =>
      gate_term hlam1 hκ hbL hcD hJ (hstep i hi) (hempty (i + 1) him) (htop (i + 1) him) (hinv.nonneg k)
        (hinv.size k) (fun hc => hD i hi _ _ (hgstep i hi _ _ (hinv.good k) hc))
    have hsum := sum_le_sum fun k (_ : k ∈ (univ : Finset ι)) => hterm k
    simp only [sum_add_distrib, ← mul_sum, sub_mul, sum_sub_distrib] at hsum
    have h3 := source_step hinv hw hρ hJ x y
    have h4 := mul_le_mul_of_nonneg_left h3 hK
    rw [sum_range_succ]
    simp only [mul_add, mul_sub] at h1 h2 h4 hsum ⊢
    linarith

/-! ## Several windows -/

/-- **The weighted count for `s` windows.** Window `t` has the gates `e t 0, …, e t (m t − 1)`, `H t i` is the function
before gate `i` of window `t`, and `H t (m t) = H (t + 1) 0`. Every edge has at most `c` gates per window. -/
theorem sweep_count (m : ℕ → ℕ) (hm : ∀ t, 1 ≤ m t) (e : ℕ → ℕ → V × V) (H D : ℕ → ℕ → Finset V → ℝ)
    (J : ℕ → Sym2 V → ℝ) {lam κ b0 bL cD ℓ ℓE c : ℝ} {L : ℕ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hκ : 0 ≤ κ) (hb0 : 0 ≤ b0) (hbL : 0 ≤ bL) (hcD : 0 ≤ cD)
    (hJ : ∀ t f, 0 ≤ J t f) (hℓ : 0 ≤ ℓ)
    (hglue : ∀ t, H t (m t) = H (t + 1) 0)
    (hstep : ∀ t, ∀ i < m t, GateStep (e t i).1 (e t i).2 lam κ L (H t (i + 1)) (H t i) (D t i))
    (hempty : ∀ t, ∀ i ≤ m t, H t i ∅ = 0) (htop : ∀ t, ∀ i ≤ m t, ∀ A, A.card = L → H t i A ≤ bL)
    (hinit : ∀ A, A.card ≤ L → H 0 0 A ≤ b0)
    (hcross : ∀ t, ∀ A : Finset V, 1 ≤ A.card → A.card < L → ∃ i < m t, Cross (e t i).1 (e t i).2 A)
    (hcnt : ∀ t f, (cntE (e t) 0 (m t) f : ℝ) ≤ c)
    (Good : Finset (Sym2 V) → Finset V → Prop)
    (hmono : ∀ Γ S S', S' ⊆ S → Good Γ S → Good Γ S')
    (hgstep : ∀ t, ∀ i < m t, ∀ Γ S, Good Γ S → Cross (e t i).1 (e t i).2 S →
      Good (insert s((e t i).1, (e t i).2) Γ) (insert (e t i).1 (insert (e t i).2 S)))
    (hD : ∀ t, ∀ i < m t, ∀ Γ S, Good Γ S → D t i S ≤ cD * ∑ f ∈ Γ, J t f)
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (s : ℕ) :
    ∀ (j : ℕ) (u : ι → ℝ) (A : ι → Finset V) (Γ : ι → Finset (Sym2 V)), FamInv w Good L (lam ^ j) ℓ u A Γ →
      (∀ f, ∑ k, (if f ∈ Γ k then w k else 0) ≤ ℓE + 2 * ℓ * c * j) →
      ∑ k, u k * H s 0 (A k) ≤ lam ^ (j + s) * ((∑ k, w k) * b0) + bL * ∑ k, u k +
        κ * cD / (1 - lam) * ∑ t ∈ range s, lam ^ (j + t) * (ℓE + 2 * ℓ * c * (j + t + 1)) *
          ∑ f, J (s - 1 - t) f := by
  have hK : 0 ≤ κ * cD / (1 - lam) := div_nonneg (mul_nonneg hκ hcD) (by linarith)
  induction s with
  | zero =>
    intro j u A Γ hinv _
    have h1 : ∀ k, u k * H 0 0 (A k) ≤ lam ^ j * (w k * b0) := by
      intro k
      have hle : u k * H 0 0 (A k) ≤ u k * b0 := by
        rcases hinv.size k with h | h
        · rw [h]; simp
        · exact mul_le_mul_of_nonneg_left (hinit _ h) (hinv.nonneg k)
      refine hle.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hinv.le k) hb0
    have h2 := sum_le_sum fun k (_ : k ∈ (univ : Finset ι)) => h1 k
    rw [← mul_sum, ← sum_mul] at h2
    have h3 : 0 ≤ bL * ∑ k, u k := mul_nonneg hbL (sum_nonneg fun k _ => hinv.nonneg k)
    rw [range_zero, sum_empty, mul_zero, add_zero, Nat.add_zero]
    linarith
  | succ s ih =>
    intro j u A Γ hinv hl
    have hρ : 0 ≤ lam ^ j := pow_nonneg hlam0 j
    rw [← hglue s]
    set SJ := ∑ f, J s f with hSJ
    have hSJ0 : 0 ≤ SJ := sum_nonneg fun f _ => hJ s f
    have hwin := window_count (hm s) (e s) (H s) (D s) (J s) (C := lam ^ (j + 1 + s) * ((∑ k, w k) * b0) +
        κ * cD / (1 - lam) * ∑ t ∈ range s, lam ^ (j + 1 + t) * (ℓE + 2 * ℓ * c * (j + 1 + t + 1)) *
          ∑ f, J (s - 1 - t) f) (ℓE := ℓE + 2 * ℓ * c * j)
      hlam0 hlam1 hκ hbL hcD (hJ s) hρ (hstep s) (hempty s) (htop s) (hcross s) Good hmono (hgstep s) (hD s) w hw
      (fun u' A' Γ' hinv' hl' => by
        have h := ih (j + 1) u' A' Γ' (by rw [pow_succ, mul_comm]; exact hinv') (fun f => by
          have h1 := hl' f
          have h2 := mul_le_mul_of_nonneg_left (hcnt s f) (by linarith : 0 ≤ 2 * ℓ)
          push_cast
          linarith)
        push_cast at h
        linarith) hinv hl
    -- the sources of the window
    have hs1 : ∑ k, u k * ∑ f ∈ Γ k, J s f ≤ lam ^ j * ((ℓE + 2 * ℓ * c * j) * SJ) := by
      have h1 : ∀ k, u k * ∑ f ∈ Γ k, J s f ≤ lam ^ j * ∑ f, (if f ∈ Γ k then w k else 0) * J s f := by
        intro k
        have e1 : ∑ f, (if f ∈ Γ k then w k else 0) * J s f = w k * ∑ f ∈ Γ k, J s f := by
          simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, mul_sum]
        rw [e1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hinv.le k) (sum_nonneg fun f _ => hJ s f)
      refine (sum_le_sum fun k _ => h1 k).trans ?_
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ hρ
      rw [hSJ, mul_sum]
      refine sum_le_sum fun f _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hl f) (hJ s f)
    have hs2 : ∑ i ∈ range (m s), J s s((e s i).1, (e s i).2) ≤ c * SJ := by
      have e1 : ∑ i ∈ range (m s), J s s((e s i).1, (e s i).2) = ∑ f, (cntE (e s) 0 (m s) f : ℝ) * J s f := by
        rw [← sum_fiberwise_of_maps_to (g := fun i => s((e s i).1, (e s i).2)) (t := univ)
          (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun f _ => ?_
        rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
        simp [cntE]
      rw [e1, hSJ, mul_sum]
      exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_right (hcnt s f) (hJ s f)
    have hs3 : ∑ k, u k * ∑ f ∈ Γ k, J s f + 2 * ℓ * lam ^ j * ∑ i ∈ range (m s), J s s((e s i).1, (e s i).2) ≤
        lam ^ j * (ℓE + 2 * ℓ * c * (j + 1)) * SJ := by
      have h1 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg (by linarith : 0 ≤ 2 * ℓ) hρ)
      nlinarith only [hs1, h1]
    have hs4 := mul_le_mul_of_nonneg_left hs3 hK
    rw [sum_range_succ']
    have e2 : ∀ t, lam ^ (j + (t + 1)) * (ℓE + 2 * ℓ * c * (j + ((t + 1 : ℕ) : ℝ) + 1)) *
        ∑ f, J (s + 1 - 1 - (t + 1)) f =
        lam ^ (j + 1 + t) * (ℓE + 2 * ℓ * c * (j + 1 + t + 1)) * ∑ f, J (s - 1 - t) f := by
      intro t
      have h1 : j + (t + 1) = j + 1 + t := by ring
      have h2 : s + 1 - 1 - (t + 1) = s - 1 - t := by omega
      rw [h1, h2]
      push_cast
      ring
    simp only [e2]
    have h5 : j + (s + 1) = j + 1 + s := by ring
    rw [h5]
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero, Nat.add_sub_cancel]
    rw [mul_add (κ * cD / (1 - lam))]
    linarith

end StrongKDesign.SetChain
