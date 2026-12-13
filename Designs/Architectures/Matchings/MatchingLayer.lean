import StrongDesign.TheoremVStatement

/-!
# Theorem V, Lemma C(c): the mean wall cost of a random perfect-matching layer

A layer of pairwise disjoint gates has `minConf = ` the number of gates that straddle `A` (exactly one endpoint in
`A`), in either orientation. Averaging the number of straddling gates of `matchLayer perm` over all permutations
gives exactly `|A|(n − |A|)/(n − 1)`.

## Main results

* `minConf_eq_cnt`: for pairwise disjoint gates, `minConf B V` is the number of gates straddling `V`.
* `wallCost_matchLayer_le_card`: `wallCost (matchLayer perm) A ≤ A.card`.
* `matchingLayerMean`: `MatchingLayerMean`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- The number of gates of `B` with exactly one endpoint in `V`. -/
def cnt (V : Finset (Fin n)) (B : List (Edge n)) : ℕ :=
  B.countP fun e => decide (e.1.1 ∈ V) != decide (e.1.2 ∈ V)

/-- Two gates have no common endpoint. -/
def GDisj (e g : Edge n) : Prop := e.1.1 ≠ g.1.1 ∧ e.1.1 ≠ g.1.2 ∧ e.1.2 ≠ g.1.1 ∧ e.1.2 ≠ g.1.2

theorem cnt_step {e : Edge n} {B : List (Edge n)} (h : ∀ g ∈ B, GDisj e g) (V : Finset (Fin n)) :
    cnt (insert e.1.1 (insert e.1.2 V)) B = cnt V B ∧ cnt ((V.erase e.1.1).erase e.1.2) B = cnt V B := by
  constructor <;>
  · unfold cnt
    apply List.countP_congr
    intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := h g hg
    simp [Finset.mem_insert, Finset.mem_erase, h1.symm, h2.symm, h3.symm, h4.symm]

theorem isConflict_iff (V : Finset (Fin n)) (e : Edge n) :
    IsConflict V e ↔ (decide (e.1.1 ∈ V) != decide (e.1.2 ∈ V)) = true := by
  unfold IsConflict
  by_cases h1 : e.1.1 ∈ V <;> by_cases h2 : e.1.2 ∈ V <;> simp [h1, h2]

theorem cnt_cons_pos {V : Finset (Fin n)} {e : Edge n} (B : List (Edge n)) (h : IsConflict V e) :
    cnt V (e :: B) = cnt V B + 1 := by
  unfold cnt
  exact List.countP_cons_of_pos ((isConflict_iff V e).1 h)

theorem cnt_cons_neg {V : Finset (Fin n)} {e : Edge n} (B : List (Edge n)) (h : ¬ IsConflict V e) :
    cnt V (e :: B) = cnt V B := by
  unfold cnt
  exact List.countP_cons_of_neg (fun h' => h ((isConflict_iff V e).2 h'))

theorem minConf_eq_cnt (B : List (Edge n)) (hB : B.Pairwise GDisj) (V : Finset (Fin n)) :
    minConf B V = cnt V B := by
  induction B generalizing V with
  | nil => simp [minConf, cnt]
  | cons e B ih =>
    rw [List.pairwise_cons] at hB
    obtain ⟨h1, h2⟩ := hB
    obtain ⟨s1, s2⟩ := cnt_step h1 V
    by_cases hc : IsConflict V e
    · simp only [minConf, hc, ↓reduceIte]
      rw [ih h2, ih h2, s1, s2, min_self, cnt_cons_pos _ hc]
      omega
    · simp only [minConf, hc, ↓reduceIte]
      rw [ih h2, cnt_cons_neg _ hc]

theorem gdisj_symm {e g : Edge n} (h : GDisj e g) : GDisj g e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩

/-- Endpoints of the `i`-th gate of a matching layer. -/
def ptA (perm : Equiv.Perm (Fin n)) (i : Fin (n / 2)) : Fin n := perm ⟨2 * i.val, by omega⟩
def ptB (perm : Equiv.Perm (Fin n)) (i : Fin (n / 2)) : Fin n := perm ⟨2 * i.val + 1, by omega⟩

theorem matchLayer_pairwise (perm : Equiv.Perm (Fin n)) : (matchLayer perm).Pairwise GDisj := by
  unfold matchLayer
  rw [List.pairwise_map]
  refine (List.pairwise_lt_finRange (n / 2)).imp ?_
  intro i j hij
  have hij' : i.val < j.val := hij
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · intro h
    have := congrArg Fin.val (perm.injective h)
    simp at this
    omega

theorem matchLayer_reverse_pairwise (perm : Equiv.Perm (Fin n)) : (matchLayer perm).reverse.Pairwise GDisj := by
  rw [List.pairwise_reverse]
  exact (matchLayer_pairwise perm).imp gdisj_symm

theorem cnt_reverse (V : Finset (Fin n)) (B : List (Edge n)) : cnt V B.reverse = cnt V B := by
  unfold cnt
  exact List.countP_reverse

theorem wallCost_matchLayer (perm : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    wallCost (matchLayer perm) A = cnt A (matchLayer perm) := by
  unfold wallCost
  rw [minConf_eq_cnt _ (matchLayer_pairwise perm), minConf_eq_cnt _ (matchLayer_reverse_pairwise perm),
    cnt_reverse, min_self]

theorem countP_eq_sum_ite {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (l.map fun x => if p x = true then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.countP_cons, ih, List.map_cons, List.sum_cons]
    split_ifs <;> omega

theorem cnt_matchLayer (perm : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    cnt A (matchLayer perm) =
      ∑ i : Fin (n / 2), if (decide (ptA perm i ∈ A) != decide (ptB perm i ∈ A)) = true then 1 else 0 := by
  unfold cnt matchLayer
  rw [countP_eq_sum_ite, Fin.sum_univ_def, List.map_map]
  rfl

theorem cnt_matchLayer_le (perm : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : cnt A (matchLayer perm) ≤ A.card := by
  classical
  rw [cnt_matchLayer, ← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (fun i => if ptA perm i ∈ A then ptA perm i else ptB perm i)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases h1 : ptA perm i ∈ A
    · simp [h1]
    · have h2 : ptB perm i ∈ A := by
        by_contra h2; simp [h1, h2] at hi
      simp [h1, h2]
  · intro i _ j _ h
    simp only at h
    unfold ptA ptB at h
    split_ifs at h <;>
    · have := congrArg Fin.val (perm.injective h)
      simp at this
      apply Fin.ext; omega

theorem wallCost_matchLayer_le_card (perm : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    wallCost (matchLayer perm) A ≤ A.card := by
  rw [wallCost_matchLayer]; exact cnt_matchLayer_le perm A

/-- Number of permutations sending `a` to `x` and `b` to `y`. -/
def fib (a b x y : Fin n) : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = x ∧ σ b = y).card

theorem fib_const {a b x y x' y' : Fin n} (hxy : x ≠ y) (hxy' : x' ≠ y') : fib a b x y = fib a b x' y' := by
  classical
  set τ1 : Equiv.Perm (Fin n) := Equiv.swap x x' with hτ1
  have hy1 : τ1 y ≠ x' := by
    intro h
    have : τ1 y = τ1 x := by simp [τ1]; exact h
    exact hxy (τ1.injective this).symm
  set τ2 : Equiv.Perm (Fin n) := Equiv.swap (τ1 y) y' with hτ2
  have hx : (τ2 * τ1) x = x' := by
    simp only [Equiv.Perm.mul_apply, τ1, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hy1) hxy'
  have hy : (τ2 * τ1) y = y' := by
    simp only [Equiv.Perm.mul_apply, τ2, Equiv.swap_apply_left]
  unfold fib
  apply Finset.card_bij (fun σ _ => (τ2 * τ1) * σ)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hσ ⊢
    rw [hσ.1, hσ.2]; exact ⟨hx, hy⟩
  · intro σ _ σ' _ h
    exact mul_left_cancel h
  · intro σ hσ
    refine ⟨(τ2 * τ1)⁻¹ * σ, ?_, mul_inv_cancel_left _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hσ ⊢
    rw [Equiv.Perm.inv_def]
    constructor
    · rw [Equiv.symm_apply_eq]; simpa [Equiv.Perm.mul_apply, hx] using hσ.1
    · rw [Equiv.symm_apply_eq]; simpa [Equiv.Perm.mul_apply, hy] using hσ.2

theorem fib_total {a b : Fin n} (hab : a ≠ b) : (n * (n - 1)) * fib a b a b = n.factorial := by
  classical
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (σ a, σ b) = p).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro σ _
    simp [σ.injective.ne hab]
  have h2 : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (σ a, σ b) = p).card = fib a b a b := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [fib_const (a := a) (b := b) hab hp.2.2]
    unfold fib
    congr 1
    ext σ
    simp [Prod.ext_iff]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.offDiag_card] at h1
  simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at h1
  rw [h1, Nat.mul_sub_one]

theorem card_pair {a b : Fin n} (hab : a ≠ b) (X Y : Finset (Fin n)) (hXY : Disjoint X Y) :
    (n * (n - 1)) * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a ∈ X ∧ σ b ∈ Y).card =
      X.card * Y.card * n.factorial := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => (σ a, σ b))
    (s := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a ∈ X ∧ σ b ∈ Y) (t := X ×ˢ Y)
    (by intro σ hσ; simpa using hσ)
  have h2 : ∀ p ∈ X ×ˢ Y,
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a ∈ X ∧ σ b ∈ Y).filter
        fun σ => (σ a, σ b) = p).card = fib a b a b := by
    intro p hp
    rw [Finset.mem_product] at hp
    have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.1 hXY hp.1 (h ▸ hp.2)
    rw [fib_const (a := a) (b := b) hab hne]
    unfold fib
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hp.1, h2 ▸ hp.2⟩, h1, h2⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_product] at h1
  rw [h1, smul_eq_mul]
  calc n * (n - 1) * (X.card * Y.card * fib a b a b)
      = X.card * Y.card * (n * (n - 1) * fib a b a b) := by ring
    _ = _ := by rw [fib_total hab]

theorem straddle_card {a b : Fin n} (hab : a ≠ b) (A : Finset (Fin n)) :
    (n * (n - 1)) *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (decide (σ a ∈ A) != decide (σ b ∈ A)) = true).card =
      2 * (A.card * (n - A.card)) * n.factorial := by
  classical
  have hs : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (decide (σ a ∈ A) != decide (σ b ∈ A)) = true) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a ∈ A ∧ σ b ∈ Aᶜ) ∪
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a ∈ Aᶜ ∧ σ b ∈ A) := by
    ext σ
    by_cases h1 : σ a ∈ A <;> by_cases h2 : σ b ∈ A <;> simp [h1, h2]
  rw [hs, Finset.card_union_of_disjoint, mul_add, card_pair hab A Aᶜ disjoint_compl_right,
    card_pair hab Aᶜ A disjoint_compl_left, Finset.card_compl, Fintype.card_fin]
  · ring
  · rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    exact (Finset.mem_compl.1 h2.1) h1.1

theorem sum_wallCost_matchLayer (A : Finset (Fin n)) (hn : Even n) (h2 : 2 ≤ n) :
    (n - 1) * ∑ perm : Equiv.Perm (Fin n), wallCost (matchLayer perm) A =
      A.card * (n - A.card) * n.factorial := by
  classical
  simp only [wallCost_matchLayer, cnt_matchLayer]
  rw [Finset.sum_comm]
  have hi : ∀ i : Fin (n / 2), n * (n - 1) *
      ∑ perm : Equiv.Perm (Fin n), (if (decide (ptA perm i ∈ A) != decide (ptB perm i ∈ A)) = true then 1 else 0) =
      2 * (A.card * (n - A.card)) * n.factorial := by
    intro i
    rw [← Finset.card_filter]
    exact straddle_card (a := ⟨2 * i.val, by omega⟩) (b := ⟨2 * i.val + 1, by omega⟩)
      (fun h => by have := congrArg Fin.val h; simp at this) A
  have h3 : n * (n - 1) * ∑ i : Fin (n / 2), ∑ perm : Equiv.Perm (Fin n),
      (if (decide (ptA perm i ∈ A) != decide (ptB perm i ∈ A)) = true then 1 else 0) =
      (n / 2) * (2 * (A.card * (n - A.card)) * n.factorial) := by
    rw [Finset.mul_sum]
    simp_rw [hi]
    simp
  obtain ⟨m, hm⟩ := hn
  have hn0 : 0 < n := by omega
  have h4 : n * ((n - 1) * ∑ i : Fin (n / 2), ∑ perm : Equiv.Perm (Fin n),
      (if (decide (ptA perm i ∈ A) != decide (ptB perm i ∈ A)) = true then 1 else 0)) =
      n * (A.card * (n - A.card) * n.factorial) := by
    rw [← mul_assoc, h3]
    have : n / 2 = m := by omega
    rw [this, show m * (2 * (A.card * (n - A.card)) * n.factorial) =
      (m * 2) * (A.card * (n - A.card) * n.factorial) by ring, show m * 2 = n by omega]
  exact Nat.eq_of_mul_eq_mul_left hn0 h4

/-- Lemma C(c): the mean wall cost of a random perfect-matching layer is `≥ |A|(n − |A|)/(n − 1)`. -/
theorem matchingLayerMean : MatchingLayerMean := by
  intro n A h2 hn
  have h := sum_wallCost_matchLayer A hn h2
  have hs : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_div_iff₀ hpos hf]
  have h' : (((n - 1 : ℕ) : ℝ)) * (∑ perm : Equiv.Perm (Fin n), (wallCost (matchLayer perm) A : ℝ)) =
      (A.card : ℝ) * ((n : ℝ) - A.card) * n.factorial := by
    have := congrArg (fun k : ℕ => (k : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_sum] at this
    rw [Nat.cast_sub hs] at this
    exact this
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
  rw [Nat.cast_mul, Nat.cast_sub hs]
  linarith

end StrongDesign
