import Designs.Weak.Relative.SecondMoments.Collision.Defs
import RqcLean.Graph.TreeListing

/-!
# Random orders and slices of the added gates: definitions

* `ListLaw α`: a finite probability distribution on lists; `mean` is its expectation and `ListLaw.point` the
  distribution at one list.
* `colourChanges L col`: the number of neighbouring entries of `L` with different colours. For lists of sites and the
  colouring by membership in `A` this is `cuts L A` (`cuts_eq_colourChanges`).
* `crosses col e`: the two ends of the pair `e` have different colours.
* `SliceBound ζ δ ℒ T`: the step `T` on coefficients, started from any transient set `A`, has total weight at most `1`,
  even if every site at which the final set `B` differs from `A` is charged a factor `ζ` and `B` is charged the mean of
  `exp (δ cuts F B)` over the random order `F` with law `ℒ`.
* `applySlices Ts f`: the steps of the list `Ts` applied to `f`, the head of the list first.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

/-! ## Laws of lists -/

/-- A finite probability distribution on lists. -/
structure ListLaw (α : Type) where
  /-- The index set. -/
  Λ : Type
  /-- The index set is finite. -/
  [fin : Fintype Λ]
  /-- The probabilities. -/
  p : Λ → ℝ
  /-- The lists. -/
  list : Λ → List α
  nonneg : ∀ l, 0 ≤ p l
  sum_eq_one : ∑ l, p l = 1

attribute [instance] ListLaw.fin

namespace ListLaw

variable {α : Type}

/-- The expectation. -/
def mean (ℒ : ListLaw α) (f : List α → ℝ) : ℝ := ∑ l, ℒ.p l * f (ℒ.list l)

/-- The distribution at one list. -/
def point (L : List α) : ListLaw α where
  Λ := Unit
  fin := inferInstance
  p := fun _ => 1
  list := fun _ => L
  nonneg := fun _ => zero_le_one
  sum_eq_one := by simp

theorem mean_point (L : List α) (f : List α → ℝ) : (point L).mean f = f L := by
  show ∑ _l : Unit, (1 : ℝ) * f L = f L
  simp

theorem mean_nonneg (ℒ : ListLaw α) {f : List α → ℝ} (h : ∀ l, 0 ≤ f (ℒ.list l)) : 0 ≤ ℒ.mean f :=
  sum_nonneg fun l _ => mul_nonneg (ℒ.nonneg l) (h l)

theorem mean_mono (ℒ : ListLaw α) {f g : List α → ℝ} (h : ∀ l, f (ℒ.list l) ≤ g (ℒ.list l)) :
    ℒ.mean f ≤ ℒ.mean g :=
  sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h l) (ℒ.nonneg l)

theorem mean_const (ℒ : ListLaw α) (c : ℝ) : ℒ.mean (fun _ => c) = c := by
  show ∑ l, ℒ.p l * c = c
  rw [← sum_mul, ℒ.sum_eq_one, one_mul]

end ListLaw

/-! ## Colour changes -/

/-- The number of neighbouring entries with different colours. -/
def colourChanges {α : Type} : List α → (α → Bool) → ℕ
  | a :: b :: L, col => (if col a = col b then 0 else 1) + colourChanges (b :: L) col
  | _, _ => 0

/-- The two ends of the pair have different colours. -/
def crosses {α : Type} (col : α → Bool) : Sym2 α → Bool :=
  Sym2.lift ⟨fun a b => col a != col b, fun a b => by
    change (col a != col b) = (col b != col a)
    generalize col a = x
    generalize col b = y
    revert x y
    decide⟩

theorem crosses_mk {α : Type} (col : α → Bool) (a b : α) : crosses col s(a, b) = (col a != col b) := rfl

variable {n : ℕ}

theorem cuts_eq_colourChanges (A : Finset (Fin n)) :
    ∀ F : List (Fin n), cuts F A = colourChanges F fun i => decide (i ∈ A)
  | [] => rfl
  | [_] => rfl
  | a :: b :: F => by
    have ih := cuts_eq_colourChanges A (b :: F)
    show (if a ∈ A ↔ b ∈ A then 0 else 1) + cuts (b :: F) A =
      (if decide (a ∈ A) = decide (b ∈ A) then 0 else 1) + colourChanges (b :: F) fun i => decide (i ∈ A)
    rw [ih]
    simp only [decide_eq_decide]

/-! ## Slices -/

/-- Functions of a set of sites, and maps between them. -/
abbrev CoeffMap (n : ℕ) : Type := (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ

/-- The bound for one slice of the added gates. -/
structure SliceBound (ζ δ : ℝ) (ℒ : ListLaw (Fin n)) (T : CoeffMap n) : Prop where
  isOrder : ∀ l, IsOrder (ℒ.list l)
  mono : Monotone T
  smul : ∀ (c : ℝ) f, T (c • f) = c • T f
  fixed : ∀ (f : Finset (Fin n) → ℝ) (A : Finset (Fin n)), ¬Transient A → T f A = f A
  le_one : ∀ A : Finset (Fin n), Transient A →
    T (fun B => if Transient B then
      ζ ^ (symmDiff A B).card * ℒ.mean (fun F => Real.exp (δ * (cuts F B : ℝ))) else 0) A ≤ 1

/-- The steps of the list applied to `f`, the head of the list first. -/
def applySlices (Ts : List (CoeffMap n)) (f : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ :=
  Ts.foldl (fun g T => T g) f

/-- `cuts_le_add_symmDiff` for a list with first entry `a`, which has only one neighbour. `d` charges the sites whose
membership changes. -/
private theorem cuts_cons_le_add {A B : Finset (Fin n)} {d : Fin n → ℕ}
    (hd : ∀ a b : Fin n, (if a ∈ B ↔ b ∈ B then (0 : ℕ) else 1) ≤ (if a ∈ A ↔ b ∈ A then (0 : ℕ) else 1) + (d a + d b)) :
    ∀ (F : List (Fin n)) (a : Fin n), cuts (a :: F) B ≤ cuts (a :: F) A + (d a + 2 * (F.map d).sum)
  | [], a => by
    have h : cuts [a] B = 0 := rfl
    rw [h]
    exact Nat.zero_le _
  | b :: F, a => by
    have ih := cuts_cons_le_add hd F b
    have h1 : cuts (a :: b :: F) B = (if a ∈ B ↔ b ∈ B then 0 else 1) + cuts (b :: F) B := rfl
    have h2 : cuts (a :: b :: F) A = (if a ∈ A ↔ b ∈ A then 0 else 1) + cuts (b :: F) A := rfl
    rw [h1, h2, List.map_cons, List.sum_cons]
    refine (Nat.add_le_add (hd a b) ih).trans (le_of_eq ?_)
    ring

/-- Changing the membership of the sites of `A Δ B` changes the number of cuts by at most two per site. -/
theorem cuts_le_add_symmDiff {F : List (Fin n)} (hF : F.Nodup) (A B : Finset (Fin n)) :
    cuts F B ≤ cuts F A + 2 * (symmDiff A B).card := by
  obtain ⟨d, hdef⟩ : ∃ d : Fin n → ℕ, ∀ x, d x = if x ∈ symmDiff A B then 1 else 0 :=
    ⟨fun x => if x ∈ symmDiff A B then 1 else 0, fun _ => rfl⟩
  have hd : ∀ a b : Fin n,
      (if a ∈ B ↔ b ∈ B then (0 : ℕ) else 1) ≤ (if a ∈ A ↔ b ∈ A then (0 : ℕ) else 1) + (d a + d b) := by
    intro a b
    rw [hdef a, hdef b]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases ha' : a ∈ B <;> by_cases hb' : b ∈ B <;>
      simp [mem_symmDiff, ha, hb, ha', hb']
  have hsum : (F.map d).sum ≤ (symmDiff A B).card := by
    have h1 : F.toFinset.sum d = (F.map d).sum := List.sum_toFinset d hF
    have h2 : F.toFinset.sum d = (F.toFinset.filter fun x => x ∈ symmDiff A B).card := by
      rw [card_filter]
      exact sum_congr rfl fun x _ => hdef x
    rw [← h1, h2]
    exact card_le_card fun x hx => (mem_filter.1 hx).2
  cases F with
  | nil =>
    have h : cuts ([] : List (Fin n)) B = 0 := rfl
    rw [h]
    exact Nat.zero_le _
  | cons a F =>
    rw [List.map_cons, List.sum_cons] at hsum
    have h1 : d a + 2 * (F.map d).sum ≤ 2 * (symmDiff A B).card := by omega
    exact (cuts_cons_le_add hd F a).trans (Nat.add_le_add_left h1 _)

/-- Charges `ζ > 1` and `δ > 0` so small that a conflict still gives a factor below `1`. -/
theorem exists_charges {q : ℝ} (hq : 1 < q) :
    ∃ ζ δ : ℝ, 1 < ζ ∧ 0 < δ ∧ δ ≤ 1 ∧ 2 * moveRate q * ζ * Real.exp (4 * δ) < 1 := by
  obtain ⟨L, hL, hrate⟩ : ∃ L : ℝ, 0 < L ∧ 2 * moveRate q = Real.exp (-L) := by
    have h0 : 0 < 2 * moveRate q := mul_pos two_pos (moveRate_pos hq)
    refine ⟨-Real.log (2 * moveRate q), neg_pos.2 (Real.log_neg h0 (two_mul_moveRate_lt hq)), ?_⟩
    rw [neg_neg, Real.exp_log h0]
  have h1 : 1 < Real.exp (L / 4) := Real.one_lt_exp_iff.2 (by linarith only [hL])
  have h2 : (0 : ℝ) < min 1 (L / 8) := lt_min one_pos (by linarith only [hL])
  refine ⟨Real.exp (L / 4), min 1 (L / 8), h1, h2, min_le_left _ _, ?_⟩
  have h3 : min 1 (L / 8) ≤ L / 8 := min_le_right _ _
  rw [hrate, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_lt_one_iff.2 (by linarith only [hL, h3])

end BlockEquilibration.Collision

end
