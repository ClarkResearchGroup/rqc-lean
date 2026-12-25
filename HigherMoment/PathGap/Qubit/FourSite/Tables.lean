import PathGap.Qubit.PairDataFour
import PathGap.Qubit.FourSite.Counts

/-!
# The data of the comparison from tables of integers

`CutTables` contains the integers of a `CutData` for the cuts at `2` and at `1` of four sites. The functions `z₀`, `x₀`,
`z₁`, `x₁` are stored as lists of `36` integers, which are `210` times the values. This file states the tests as functions
to `Bool`, which the kernel evaluates in `PathGap/Qubit/FourSite/Data.lean`, and proves that they are sufficient.

## Main definitions

* `CutRaw`, `CutTables`: the tables for one cut and for the comparison;
* **`CutTables.toCutData`**: the `CutData` with the constants `2 / 5`, `10 / 21` and `234`.

The table of the relations is that of `pairCertificate_four_234` (`PairDataFour.lean`). Used from `PairCounts.lean`:
`lsum`, `sum_fin_eq`, `quad_nonneg`, `Raw.sOk_spec`.
-/

open Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit.FourSite

open PairCount hiding res

/-! ## The tables for one cut -/

/-- The integers for one cut. The entry `a` of a list of length `36` belongs to the digits `a`. -/
structure CutRaw where
  /-- `210` times the values of `z` -/
  Z : List ℤ
  /-- `210` times the values of `x` -/
  X : List ℤ
  /-- the numbers of pairs -/
  sz : List ℕ
  /-- pairs and the sums of `Z` over the pairs in the 17 relations to them -/
  reps : List ((ℕ × ℕ) × List ℤ)
  /-- the position in `reps` of a pair with given digits, up to the order of the two labels -/
  ix : List ℕ

namespace CutRaw

variable (L : CutRaw)

/-- The entry `a` of `Z`. -/
def Zf (a : ℕ) : ℤ := L.Z.getD a 0

/-- The entry `a` of `X`. -/
def Xf (a : ℕ) : ℤ := L.X.getD a 0

/-- The entry `a` of `sz`. -/
def szf (a : ℕ) : ℕ := L.sz.getD a 0

/-- The entry `j` of `reps`. -/
def rf (j : ℕ) : (ℕ × ℕ) × List ℤ := L.reps.getD j ((0, 0), [])

/-- The position of the pair for the digits `a`. -/
def ixf (a : ℕ) : ℕ := L.ix.getD a 0

/-- The sum of `Z` over the pairs in the relation `i` to the pair for the digits `a`. -/
def Wf (a i : ℕ) : ℤ := (L.rf (L.ixf a)).2.getD i 0

/-- `x` lives on the digits of pairs with a label on one block, `z` on the digits of pairs, and the chosen pairs have the
right digits for the cut at `c`. -/
def wordsOk (c : ℕ) : Prop := ∀ a < 36, (L.Zf a = 0 ∨ validW a = true) ∧ (L.Xf a = 0 ∨
  ((a / 6 ≤ 2 ∨ a % 6 ≤ 2) ∧ L.ixf a < L.reps.length ∧ IsPair (lab (n := 4) (L.rf (L.ixf a)).1) ∧
    (word c (lab (n := 4) (L.rf (L.ixf a)).1) = a ∨ word c (lab (n := 4) (L.rf (L.ixf a)).1).swap = a)))

instance (c : ℕ) : Decidable (L.wordsOk c) := by unfold wordsOk; infer_instance

/-- The sums in the entry `j` of `reps` agree with the counts `T`. -/
def repChk (j T : ℕ) : Bool := (List.range 17).all fun i =>
  decide (lsum 36 (fun b => (digitAt T (17 * b + i) : ℤ) * L.Zf b) = (L.rf j).2.getD i 0)

/-- The numbers of pairs, and the averages of the function `Z'` of the other cut, agree with the counts `K`. The constant
is `p / q`. -/
def avgChk (L' : CutRaw) (p q : ℤ) (K : ℕ → ℕ → ℕ) : Bool := (List.range 36).all fun a =>
  bif validW a then decide (L.szf a = lsum 36 (K a)) &&
    decide ((p * L.Zf a - q * L.Xf a) * L.szf a = q * lsum 36 fun b => (K a b : ℤ) * L'.Zf b)
  else decide (L.szf a = 0)

variable {L} {L' : CutRaw} {p q : ℤ} {K : ℕ → ℕ → ℕ} {c c' : ℕ}

lemma szf_eq (h : L.avgChk L' p q K = true) (a : ℕ) (ha : a < 36) :
    L.szf a = if validW a = true then ∑ b : Fin 36, K a b else 0 := by
  have h1 := List.all_eq_true.1 h a (List.mem_range.2 ha)
  cases hv : validW a with
  | true =>
    simp only [hv, cond_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [ite_eq_left rfl, sum_fin_eq]
    exact h1.1
  | false =>
    simp only [hv, cond_false, decide_eq_true_eq] at h1
    rw [h1]
    simp

lemma avg_eq (h : L.avgChk L' p q K = true) (hq : (q : ℝ) ≠ 0) (a : ℕ) (ha : a < 36) (hv : validW a = true) :
    ((p / q : ℝ) * (L.Zf a / 210) - L.Xf a / 210) * ∑ b : Fin 36, (K a b : ℝ) =
      ∑ b : Fin 36, (K a b : ℝ) * (L'.Zf b / 210 : ℝ) := by
  have h1 := List.all_eq_true.1 h a (List.mem_range.2 ha)
  simp only [hv, cond_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨h2, h3⟩ := h1
  have e1 : ∑ b : Fin 36, (K a b : ℝ) = L.szf a := by
    rw [h2, ← sum_fin_eq, Nat.cast_sum]
  have e2 : ∑ b : Fin 36, (K a b : ℝ) * (L'.Zf b / 210 : ℝ) = (∑ b : Fin 36, (K a b : ℝ) * L'.Zf b) / 210 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [← sum_fin_eq] at h3
  have h4 := congrArg (Int.cast : ℤ → ℝ) h3
  push_cast at h4
  have h5 : (q : ℝ) * (p / q) = p := mul_div_cancel₀ _ hq
  rw [e1, e2]
  refine mul_left_cancel₀ hq ?_
  linear_combination (1 / 210 : ℝ) * h4 + (L.Zf a / 210 * L.szf a : ℝ) * h5

lemma value_eq (hK : IsCount 4 c c' K) (h : L.avgChk L' p q K = true) (hw : L.wordsOk c)
    (hr : ∀ j < L.reps.length, L.repChk j (cntN c 3 (L.rf j).1) = true) (μ : Fin 17 → ℝ) :
    ∑ ω ∈ pairs 4, ∑ η ∈ pairs 4, (L.Xf (word c ω) / 210 : ℝ) * (L.Zf (word c η) / 210) * μ (rel ω η) =
      ∑ i : Fin 17, (∑ a : Fin 36, (L.szf a : ℝ) * (L.Xf a / 210) * (L.Wf a i / 210)) * μ i := by
  have hX : ∀ a, (L.Xf a / 210 : ℝ) ≠ 0 → L.Xf a ≠ 0 := fun a h h0 => h (by rw [h0]; simp)
  refine value_of_counts (by norm_num) hK (szf_eq h) (x := fun a => (L.Xf a / 210 : ℝ))
    (z := fun a => (L.Zf a / 210 : ℝ)) (o := fun a => lab (L.rf (L.ixf a)).1) (W := fun a i => (L.Wf a i / 210 : ℝ))
    (fun a ha hx => ?_) (fun a ha hx i => ?_) μ
  · exact (((hw a ha).2).resolve_left (hX a hx)).2.2
  · have h1 := List.all_eq_true.1 (hr _ (((hw a ha).2).resolve_left (hX a hx)).2.1) i (List.mem_range.2 i.isLt)
    rw [decide_eq_true_eq, ← sum_fin_eq] at h1
    have h2 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h2
    rw [Wf, ← h2, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases (hw b b.isLt).1 with hb | hb
    · rw [hb]; simp
    · rw [card_rel_word (m := 3) (by norm_num) c _ i hb]
      ring

end CutRaw

/-! ## The tables for the comparison -/

/-- The integers for the comparison. -/
structure CutTables where
  L₀ : CutRaw
  L₁ : CutRaw
  /-- `44100` times the coefficients of the quadratic form -/
  Y : List ℤ
  /-- the numbers `s i * b i` -/
  B : List ℤ
  /-- the rows of a matrix `C` such that `C Cᵀ` is close to the symmetrised matrix -/
  C : List (ℕ × List ℤ)

namespace CutTables

variable (D : CutTables)

/-- The entry `i` of `Y`. -/
def Yf (i : ℕ) : ℤ := D.Y.getD i 0

/-- The entry `i` of `B`. -/
def Bf (i : ℕ) : ℤ := D.B.getD i 0

/-- The averages and the numbers of pairs for both cuts agree with the counts `T`. -/
def countChk (T : ℕ) : Bool := D.L₀.avgChk D.L₁ 2 5 (fun a b => digitAt T (36 * a + b)) &&
  D.L₁.avgChk D.L₀ 10 21 (fun a b => digitAt T (36 * b + a))

/-- The tables `Y` and `B` agree with the other tables, the number of pairs is `32130`, and the sum of the values of `z`
is not zero. The equations for `B` are multiplied by `8 * 18`. -/
def coefChk : Bool := ((List.range 17).all fun i =>
    decide (D.Yf i = lsum 36 (fun a => (D.L₀.szf a : ℤ) * D.L₀.Xf a * D.L₀.Wf a i) +
      lsum 36 (fun a => (D.L₁.szf a : ℤ) * D.L₁.Xf a * D.L₁.Wf a i)) &&
    decide (8 * 18 * D.Bf i = 8 * 234 * 44100 * (if i = 16 then 30630 * 32130 else 0) +
      234 * 44100 * (if i = 16 then 1624371470 else 0) - 8 * 44100 * 30630 * 32130 * fourB.sf i -
      8 * 234 * (D.Yf i + 44100 * ((if i = 8 then 1624371470 else 0) + (if i = 9 then 662590410 else 0) +
        (if i = 11 then 348125068 else 0))))) &&
  decide (lsum 17 fourB.sf = 32130) &&
  decide (lsum 36 (fun a => (D.L₀.szf a : ℤ) * D.L₀.Zf a) + lsum 36 (fun a => (D.L₁.szf a : ℤ) * D.L₁.Zf a) ≠ 0)

/-- The entries of the matrix whose positivity is needed. -/
def GG (i k : ℕ) : ℤ := lsum 17 fun l => ((fourB.sf k * fourB.pf i k l * (fourB.den / fourB.sf l) : ℕ) : ℤ) * D.Bf l

/-- The symmetrised matrix. -/
def MM (i k : ℕ) : ℤ := D.GG i k + D.GG k i

/-- The certificate for the symmetrised matrix. -/
def quadChk : Bool := QuadCert.check D.MM 1 1 D.C && decide (D.C.map Prod.fst = List.range 17)

variable {D}

lemma isCount₀ : IsCount 4 2 1 fun a b => digitAt (cntC 2 1 3) (36 * a + b) := fun _ _ _ hb hv =>
  card_word_word (m := 3) (by norm_num) 2 1 hb (Or.inl hv)

lemma isCount₁ : IsCount 4 1 2 fun a b => digitAt (cntC 2 1 3) (36 * b + a) := fun a ha b _ hv => by
  refine Eq.trans ?_ (card_word_word (m := 3) (by norm_num) 2 1 ha (Or.inr hv))
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => and_comm)

/-- The coefficients define a nonnegative form. -/
lemma pos_of_quadChk (h : D.quadChk = true) (ν : Fin 17 → ℝ) : 0 ≤ ∑ i : Fin 17, ∑ k : Fin 17,
    ν i * ν k * ((fourB.sf k : ℝ) * ∑ l : Fin 17, (D.Bf l : ℝ) / fourB.sf l * (fourB.pf i k l : ℝ)) := by
  simp only [quadChk, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := quad_nonneg (M := D.MM) (fun i k => add_comm _ _) h.1 h.2 ν
  have hden : (0 : ℝ) < fourB.den := by exact_mod_cast (Raw.posOk_spec fourB_small.2.2.1).1
  have e : ∀ i k : Fin 17, ν i * ν k * ((fourB.sf k : ℝ) * ∑ l : Fin 17, (D.Bf l : ℝ) / fourB.sf l *
      (fourB.pf i k l : ℝ)) = ν i * ν k * (D.GG i k : ℝ) / fourB.den := by
    intro i k
    rw [GG, ← sum_fin_eq, Int.cast_sum, mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨-, hsl, hdl⟩ := Raw.sOk_spec fourB_small.2.1 l.isLt
    have hsl' : (fourB.sf l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hsl.ne'
    have hden' := hden.ne'
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_div (Nat.dvd_of_mod_eq_zero hdl) hsl']
    field_simp
  simp only [e, ← Finset.sum_div]
  refine div_nonneg ?_ hden.le
  have e2 : ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * (D.MM i k : ℝ) =
      2 * ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * (D.GG i k : ℝ) := by
    have e3 : ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * (D.GG k i : ℝ) =
        ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * (D.GG i k : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    simp only [MM, Int.cast_add, mul_add, Finset.sum_add_distrib]
    rw [e3]
    ring
  rw [e2] at h1
  linarith only [h1]

/-- **The data of the comparison from tables that pass all tests.** -/
def toCutData (D : CutTables) (hw₀ : D.L₀.wordsOk 2) (hw₁ : D.L₁.wordsOk 1) (hC : D.countChk (cntC 2 1 3) = true)
    (hr₀ : ∀ j < D.L₀.reps.length, D.L₀.repChk j (cntN 2 3 (D.L₀.rf j).1) = true)
    (hr₁ : ∀ j < D.L₁.reps.length, D.L₁.repChk j (cntN 1 3 (D.L₁.rf j).1) = true)
    (hy : D.coefChk = true) (hquad : D.quadChk = true) :
    CutData 4 2 1 (2 / 5) (10 / 21) 234 pairCertificate_four_234 :=
  have hC₀ := (Bool.and_eq_true_iff.1 hC).1
  have hC₁ := (Bool.and_eq_true_iff.1 hC).2
  have hd : ∀ (c : ℕ) (ω : LabelPair 4), (word c ω / 6 ≤ 2 ∨ word c ω % 6 ≤ 2) → dig c true ω ≤ 2 ∨ dig c false ω ≤ 2 := by
    intro c ω h
    have := dig_lt c false ω
    unfold word at h
    omega
  have hX : ∀ (L : CutRaw) (a : ℕ), (L.Xf a / 210 : ℝ) ≠ 0 → L.Xf a ≠ 0 := fun L a h h0 => h (by rw [h0]; simp)
  have hy' := by
    simpa only [coefChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] using hy
  have hcard : ((pairs 4).card : ℝ) = 32130 := by
    rw [← pairCertificate_four_234.sum_s, ← Nat.cast_sum]
    change ((∑ i : Fin 17, fourB.sf i : ℕ) : ℝ) = 32130
    rw [sum_fin_eq, hy'.1.2]
    norm_num
  { z₀ := fun a => D.L₀.Zf a / 210
    x₀ := fun a => D.L₀.Xf a / 210
    z₁ := fun a => D.L₁.Zf a / 210
    x₁ := fun a => D.L₁.Xf a / 210
    forb₀ := fun ω _ h => hd 2 ω (((hw₀ _ (word_lt 2 ω)).2).resolve_left (hX _ _ h)).1
    forb₁ := fun ω _ h => hd 1 ω (((hw₁ _ (word_lt 1 ω)).2).resolve_left (hX _ _ h)).1
    avg₀ := fun ψ hψ => avg_of_counts (by norm_num) isCount₀
      (g := fun a => 2 / 5 * (D.L₀.Zf a / 210 : ℝ) - D.L₀.Xf a / 210) (z' := fun a => (D.L₁.Zf a / 210 : ℝ))
      (fun a ha hv => by
        have h := CutRaw.avg_eq hC₀ (by norm_num) a ha hv
        simpa only [Int.cast_ofNat] using h) hψ
    avg₁ := fun ψ hψ => avg_of_counts (by norm_num) isCount₁
      (g := fun a => 10 / 21 * (D.L₁.Zf a / 210 : ℝ) - D.L₁.Xf a / 210) (z' := fun a => (D.L₀.Zf a / 210 : ℝ))
      (fun a ha hv => by
        have h := CutRaw.avg_eq hC₁ (by norm_num) a ha hv
        simpa only [Int.cast_ofNat] using h) hψ
    sum_z := by
      rw [sum_word_eq isCount₀ (CutRaw.szf_eq hC₀) fun a => (D.L₀.Zf a / 210 : ℝ),
        sum_word_eq isCount₁ (CutRaw.szf_eq hC₁) fun a => (D.L₁.Zf a / 210 : ℝ)]
      have h := hy'.2
      rw [← sum_fin_eq, ← sum_fin_eq] at h
      have h1 : ((∑ a : Fin 36, (D.L₀.szf a : ℤ) * D.L₀.Zf a + ∑ a : Fin 36, (D.L₁.szf a : ℤ) * D.L₁.Zf a : ℤ) : ℝ)
          ≠ 0 := by exact_mod_cast h
      push_cast at h1
      intro h2
      refine h1 ?_
      simp only [← mul_div_assoc, ← Finset.sum_div, ← add_div] at h2
      simpa using h2
    y := fun i => D.Yf i / 44100
    value := fun μ => by
      rw [CutRaw.value_eq isCount₀ hC₀ hw₀ hr₀, CutRaw.value_eq isCount₁ hC₁ hw₁ hr₁, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_mul]
      congr 1
      have h := (hy'.1.1 i i.isLt).1
      rw [← sum_fin_eq, ← sum_fin_eq] at h
      rw [h]
      push_cast
      rw [add_div, Finset.sum_div, Finset.sum_div]
      congr 1 <;> exact Finset.sum_congr rfl fun a _ => by ring
    κ := 30630
    c₈ := 1624371470
    c₉ := 662590410
    c₁₁ := 348125068
    κ_nonneg := by norm_num
    c₈_nonneg := by norm_num
    c₉_nonneg := by norm_num
    c₁₁_nonneg := by norm_num
    r_pos := by norm_num
    b := fun i => (D.Bf i : ℝ) / fourB.sf i
    τ := 13 * 44100
    τ_pos := by norm_num
    b_eq := fun i => by
      have hs : (fourB.sf i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Raw.sOk_spec fourB_small.2.1 i.isLt).2.1.ne'
      have h := congrArg (Int.cast : ℤ → ℝ) (hy'.1.1 i i.isLt).2
      have e16 : i = 16 ↔ (i : ℕ) = 16 := Fin.ext_iff
      have e8 : i = 8 ↔ (i : ℕ) = 8 := Fin.ext_iff
      have e9 : i = 9 ↔ (i : ℕ) = 9 := Fin.ext_iff
      have e11 : i = 11 ↔ (i : ℕ) = 11 := Fin.ext_iff
      change (fourB.sf i : ℝ) * ((D.Bf i : ℝ) / fourB.sf i) = _
      rw [mul_div_cancel₀ _ hs, hcard, show (pairCertificate_four_234.s i : ℝ) = fourB.sf i from rfl]
      simp only [e16, e8, e9, e11]
      push_cast at h
      split_ifs at h ⊢ <;> linear_combination (1 / 144 : ℝ) * h
    pos := pos_of_quadChk hquad }

end CutTables

end PathGap.Qubit.FourSite

end
