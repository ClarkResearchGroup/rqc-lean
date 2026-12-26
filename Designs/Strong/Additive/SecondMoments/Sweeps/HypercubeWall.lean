import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeStatement
import Designs.TwoCopies.ConflictCounts.PairAveraging

/-!
# Hypercube blocks have wall cost `≥ min(|A|, 2^d − |A|)`

Lemma C(d) of `Designs/TwoCopies/note/theorem_v.md`: a block of one layer per dimension of the cube `{0,1}^d`, in any
order of the dimensions, has `wallCost ≥ min(|A|, 2^d − |A|)` at every set `A` (statement `HypercubeWall` of
`HypercubeStatement.lean`).

Proof. Pairwise averaging along the layer of dimension `i` replaces a function `g` on the sites by
`(g(x) + g(x ⊕ 2^i)) / 2` (`layer_listAvg`), which does not depend on bit `i`; a function that does not depend on bit
`j` keeps this property. After one layer per dimension the function is constant (`averagesWithin_layers`), in every
order and also for the reversed block. The bound for blocks that average exactly is `mul_min_card_le_wallCost`
(`Designs/TwoCopies/ConflictCounts/PairAveraging.lean`) with `θ = 0`.

## Main results

* `hypercubeWall : HypercubeWall`.
-/

noncomputable section

namespace StrongDesign

namespace Hypercube

/-! ### Bits -/

section Bits

variable {d : ℕ}

theorem add_pow_eq_or (x i : ℕ) (h : x.testBit i = false) : x + 2 ^ i = x ||| 2 ^ i := by
  have hr : x % 2 ^ (i + 1) < 2 ^ i := by
    rw [Nat.mod_pow_succ]
    have h0 : x / 2 ^ i % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at h
      have := Nat.mod_two_eq_zero_or_one (x / 2 ^ i)
      rcases this with h1 | h1
      · exact h1
      · simp [h1] at h
    rw [h0]; simpa using Nat.mod_lt x (Nat.two_pow_pos i)
  have hr' : x % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hx : x = 2 ^ (i + 1) * (x / 2 ^ (i + 1)) ||| x % 2 ^ (i + 1) := by
    rw [← Nat.two_pow_add_eq_or_of_lt hr']
    exact (Nat.div_add_mod x (2 ^ (i + 1))).symm
  have hlt : x % 2 ^ (i + 1) + 2 ^ i < 2 ^ (i + 1) := by
    have e2 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    generalize x % 2 ^ (i + 1) = r at hr ⊢
    omega
  have hsum : x + 2 ^ i = 2 ^ (i + 1) * (x / 2 ^ (i + 1)) ||| (x % 2 ^ (i + 1) ||| 2 ^ i) := by
    rw [Nat.or_two_pow_eq_add_of_lt hr, ← Nat.two_pow_add_eq_or_of_lt hlt]
    have := Nat.div_add_mod x (2 ^ (i + 1))
    omega
  rw [hsum]
  conv_rhs => rw [hx]
  rw [Nat.or_assoc]

theorem add_pow_eq_xor (x i : ℕ) (h : x.testBit i = false) : x + 2 ^ i = x ^^^ 2 ^ i := by
  rw [add_pow_eq_or x i h]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor]
  by_cases hj : i = j
  · subst hj; simp [h]
  · simp [hj]

/-- Flip bit `i`. -/
def flp (d i : ℕ) (x : Fin (2 ^ d)) : Fin (2 ^ d) :=
  if h : x.val ^^^ 2 ^ i < 2 ^ d then ⟨x.val ^^^ 2 ^ i, h⟩ else x

theorem flp_val {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) : (flp d i x).val = x.val ^^^ 2 ^ i := by
  have : x.val ^^^ 2 ^ i < 2 ^ d := Nat.xor_lt_two_pow x.2 (Nat.pow_lt_pow_right (by norm_num) hi)
  simp [flp, this]

theorem testBit_flp {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) (j : ℕ) :
    (flp d i x).val.testBit j = if j = i then !x.val.testBit i else x.val.testBit j := by
  rw [flp_val hi, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : j = i
  · subst hj; simp
  · have : ¬ (i = j) := fun h => hj h.symm
    simp [hj, this]

theorem fin_ext_bits {x y : Fin (2 ^ d)} (h : ∀ j, x.val.testBit j = y.val.testBit j) : x = y :=
  Fin.ext (Nat.eq_of_testBit_eq h)

theorem flp_flp {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) : flp d i (flp d i x) = x :=
  fin_ext_bits fun j => by
    simp only [testBit_flp hi]
    by_cases hj : j = i <;> simp [hj]

theorem flp_bit_self {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) :
    (flp d i x).val.testBit i = !x.val.testBit i := by
  simp [testBit_flp hi]

theorem flp_ne {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) : x ≠ flp d i x := by
  intro h
  have := flp_bit_self hi x
  rw [← h] at this
  cases hb : x.val.testBit i <;> simp [hb] at this

theorem flp_comm {i j : ℕ} (hi : i < d) (hj : j < d) (x : Fin (2 ^ d)) :
    flp d i (flp d j x) = flp d j (flp d i x) :=
  fin_ext_bits fun b => by
    simp only [testBit_flp hi, testBit_flp hj]
    by_cases hij : i = j
    · subst hij; rfl
    have hji : j ≠ i := Ne.symm hij
    by_cases h1 : b = i
    · subst h1; simp [hij]
    · by_cases h2 : b = j <;> simp [h1, h2, hji]

/-- A function that is invariant under every flip is constant. -/
theorem eq_of_flp {f : Fin (2 ^ d) → ℝ} (hf : ∀ j < d, ∀ x, f (flp d j x) = f x) (x y : Fin (2 ^ d)) : f x = f y := by
  have key : ∀ k, k ≤ d → ∀ x y : Fin (2 ^ d), (∀ j, k ≤ j → x.val.testBit j = y.val.testBit j) → f x = f y := by
    intro k
    induction k with
    | zero => exact fun _ x y h => congrArg f (fin_ext_bits fun j => h j (Nat.zero_le j))
    | succ k ih =>
      intro hk x y h
      by_cases hb : x.val.testBit k = y.val.testBit k
      · refine ih (by omega) x y fun j hj => ?_
        rcases Nat.eq_or_lt_of_le hj with hj | hj
        · rw [← hj]; exact hb
        · exact h j hj
      · rw [← hf k (by omega) x]
        refine ih (by omega) (flp d k x) y fun j hj => ?_
        rcases Nat.eq_or_lt_of_le hj with hj | hj
        · rw [← hj, flp_bit_self (by omega)]
          cases h1 : x.val.testBit k <;> cases h2 : y.val.testBit k <;> simp [h1, h2] at hb ⊢
        · rw [testBit_flp (by omega), ite_eq_right (by omega)]
          exact h j hj
  have hbit : ∀ z : Fin (2 ^ d), ∀ j, d ≤ j → z.val.testBit j = false := fun z j hj =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le z.2 (Nat.pow_le_pow_right (by norm_num) hj))
  exact key d le_rfl x y fun j hj => by rw [hbit x j hj, hbit y j hj]

end Bits

/-! ### Layers of the hypercube -/

section Cube

variable {d : ℕ}

theorem hcLayer_mem {i : ℕ} (hi : i < d) (e : Edge (2 ^ d)) :
    e ∈ hcLayer d i ↔ e.1.1.val.testBit i = false ∧ e.1.2 = flp d i e.1.1 := by
  unfold hcLayer
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, -, hx⟩
    split at hx
    · rename_i h
      have hx' := Option.some.inj hx
      subst hx'
      refine ⟨by simpa using h.1, ?_⟩
      apply Fin.ext
      rw [flp_val hi]
      exact add_pow_eq_xor _ _ (by simpa using h.1)
    · exact absurd hx (by simp)
  · rintro ⟨h1, h2⟩
    have hv : e.1.2.val = e.1.1.val + 2 ^ i := by
      rw [h2, flp_val hi, ← add_pow_eq_xor _ _ h1]
    have hlt : e.1.1.val + 2 ^ i < 2 ^ d := by rw [← hv]; exact e.1.2.2
    refine ⟨e.1.1, List.mem_finRange _, ?_⟩
    split
    · congr 1
      apply Subtype.ext
      exact Prod.ext rfl (Fin.ext hv.symm)
    · rename_i hc
      exact absurd ⟨by simpa using h1, hlt⟩ hc

/-- Averaging along the layer of dimension `i`, with its gates in any order. -/
theorem layer_listAvg {i : ℕ} (hi : i < d) {L : List (Edge (2 ^ d))} (hL : ∀ e, e ∈ L ↔ e ∈ hcLayer d i)
    (g : Fin (2 ^ d) → ℝ) (x : Fin (2 ^ d)) : listAvg L g x = (g x + g (flp d i x)) / 2 := by
  have hm : ∀ e, e ∈ L ↔ e.1.1.val.testBit i = false ∧ e.1.2 = flp d i e.1.1 := fun e =>
    (hL e).trans (hcLayer_mem hi e)
  refine listAvg_of_involution (τ := flp d i) (flp_flp hi) (fun e he => ((hm e).1 he).2) (fun x => ?_) g x
  cases hx : x.val.testBit i
  · exact ⟨⟨(x, flp d i x), flp_ne hi x⟩, (hm _).2 ⟨hx, rfl⟩, Or.inl rfl⟩
  · have hb : (flp d i x).val.testBit i = false := by rw [flp_bit_self hi, hx]; rfl
    exact ⟨⟨(flp d i x, x), (flp_ne hi x).symm⟩, (hm _).2 ⟨hb, (flp_flp hi x).symm⟩, Or.inr rfl⟩

/-- After one layer for each dimension in `l`, the average is invariant under flipping these bits. -/
theorem listAvg_layers_flp (g : ℕ → List (Edge (2 ^ d))) (h : Fin (2 ^ d) → ℝ) (l : List ℕ)
    (hl : ∀ i ∈ l, i < d ∧ ∀ e, e ∈ g i ↔ e ∈ hcLayer d i) :
    ∀ j ∈ l, ∀ x, listAvg (l.map g).flatten h (flp d j x) = listAvg (l.map g).flatten h x := by
  induction l with
  | nil => exact fun j hj => absurd hj List.not_mem_nil
  | cons i l ih =>
    obtain ⟨hi, hs⟩ := hl i List.mem_cons_self
    have ih := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    intro j hj x
    rw [List.map_cons, List.flatten_cons, listAvg_append, layer_listAvg hi hs _ (flp d j x), layer_listAvg hi hs _ x]
    rcases List.mem_cons.1 hj with hji | hj
    · rw [hji, flp_flp hi, add_comm]
    · rw [flp_comm hi (hl j (List.mem_cons_of_mem _ hj)).1 x, ih j hj x, ih j hj (flp d i x)]

/-- One layer for each dimension, in any order, makes every function constant. -/
theorem averagesWithin_layers (g : ℕ → List (Edge (2 ^ d))) (l : List ℕ)
    (hl : ∀ i ∈ l, i < d ∧ ∀ e, e ∈ g i ↔ e ∈ hcLayer d i) (hc : ∀ j < d, j ∈ l) :
    AveragesWithin 0 (l.map g).flatten := fun h _ x y =>
  (sub_eq_zero.2 (eq_of_flp (f := listAvg (l.map g).flatten h)
    (fun j hj => listAvg_layers_flp g h l hl j (hc j hj)) x y)).le

end Cube

/-! ### The theorem -/

theorem hcBlock_eq (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    hcBlock d σ = ((List.ofFn fun j : Fin d => (σ j).val).map (hcLayer d)).flatten := by
  unfold hcBlock
  rw [List.map_ofFn]; rfl

/-- Lemma C(d): a hypercube block has wall cost `≥ min(|A|, 2^d − |A|)`. -/
theorem hypercubeWall : HypercubeWall := by
  intro d σ A
  set l : List ℕ := List.ofFn fun j : Fin d => (σ j).val with hl
  have hmem : ∀ i, i ∈ l ↔ i < d := by
    intro i
    rw [hl, List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩; exact (σ j).2
    · intro hi
      exact ⟨σ.symm ⟨i, hi⟩, by simp⟩
  have h1 : AveragesWithin 0 (hcBlock d σ) := by
    rw [hcBlock_eq]
    exact averagesWithin_layers (hcLayer d) l (fun i hi => ⟨(hmem i).1 hi, fun _ => Iff.rfl⟩) fun j hj => (hmem j).2 hj
  have h2 : AveragesWithin 0 (hcBlock d σ).reverse := by
    have e : (hcBlock d σ).reverse =
        (l.reverse.map (fun i => (hcLayer d i).reverse)).flatten := by
      rw [hcBlock_eq, List.reverse_flatten, List.map_map, List.map_reverse]; rfl
    rw [e]
    exact averagesWithin_layers (fun i => (hcLayer d i).reverse) l.reverse
      (fun i hi => ⟨(hmem i).1 (List.mem_reverse.1 hi), fun _ => List.mem_reverse⟩)
      fun j hj => List.mem_reverse.2 ((hmem j).2 hj)
  have h := mul_min_card_le_wallCost h1 h2 A
  rw [sub_zero (1 : ℝ), one_mul] at h
  exact Nat.cast_le.1 h

end Hypercube

/-- Lemma C(d): a hypercube block has wall cost `≥ min(|A|, 2^d − |A|)`. -/
theorem hypercubeWall : HypercubeWall := Hypercube.hypercubeWall

end StrongDesign
