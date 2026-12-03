import StrongKDesign.Bridge2
import StrongKDesign.Hyp

/-!
# Strong `k`-designs: one level of the recursion

TEX (`Notes/02_12_strong_designs_brickwork_arbitrary.tex`) Theorem 8 and plan `Notes/plans/ANALYSIS.md` §2.1 (E1):
one level of the recursion that raises the number of queries by one. A schedule `S` that splits as
`V₁` followed by `A` (first-firing part `V₁`) and as `Bs` followed by `V₂` (last-firing part `V₂`) has
`s_k(ν_S) ≤ η + 2δ + 4√(2δ)` when `s_{k−1}(ν_A), s_{k−1}(ν_{Bs}) ≤ δ`, `a→_k(ν_{V₁}) ≤ η` and `a→_k(ν_{V₂}†) ≤ η`
(`sErrLe_level`): words whose last letter is `U` or `Ū` use TEX Proposition 6(i) with `V = V₁`, the others
Proposition 6(ii) with `V = V₂`. This uses `OneSidedSandwich` as a hypothesis.

The accuracies follow the ladder `δ = ε²/κ` (`ladder`); for `κ ≥ 136` and `0 ≤ ε ≤ 1`, the step error
`ε/2 + 2δ + 4√(2δ)` is at most `ε` (`ladder_step_le`). The default of the notes is `κ = 512`.

## Main definitions

* `Seg n`: a schedule with its length; `Seg.nil`, `Seg.cat` (`s` fires first). `Seg.nil_cat`, `Seg.cat_nil`,
  `Seg.cat_assoc` are equalities of segments.
* `ladder κ ε j`: `ε` after `j` steps `x ↦ x²/κ`.

## Main results

* `sErrLe_level`: one level of the recursion.
* `ladder_step_le`, `ladder_step_le_of_le`: the arithmetic of one step; `ladder_nonneg`, `ladder_pos`,
  `ladder_le_one`, `ladder_antitone`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Segments with their lengths -/

/-- A schedule together with its length. -/
abbrev Seg (n : ℕ) := Σ a : ℕ, Fin a → Edge n

namespace Seg

/-- The empty segment. -/
def nil : Seg n := ⟨0, Fin.elim0⟩

/-- Concatenation: `s` fires first, then `t`; the unitary is `circuit t.2 * circuit s.2`. -/
def cat (s t : Seg n) : Seg n := ⟨s.1 + t.1, StrongKDesign.cat s.2 t.2⟩

theorem mk_comp_cast {a b : ℕ} (S : Fin a → Edge n) (h : b = a) :
    (⟨b, S ∘ Fin.cast h⟩ : Seg n) = ⟨a, S⟩ := by
  subst h; rfl

theorem nil_cat (s : Seg n) : nil.cat s = s := by
  obtain ⟨a, S⟩ := s
  simp only [cat, nil, StrongKDesign.cat, Fin.elim0_append]
  exact mk_comp_cast S (Nat.zero_add a)

theorem cat_nil (s : Seg n) : s.cat nil = s := by
  obtain ⟨a, S⟩ := s
  simp only [cat, nil, StrongKDesign.cat, Fin.append_elim0]
  exact mk_comp_cast S (Nat.add_zero a)

theorem cat_assoc (s t u : Seg n) : (s.cat t).cat u = s.cat (t.cat u) := by
  simp only [cat, StrongKDesign.cat, Fin.append_assoc]
  exact mk_comp_cast _ (Nat.add_assoc ..)

end Seg

/-! ## Elementary monotonicity of the error predicates -/

theorem sErrLe_mono {μ : Avg n q} {k : ℕ} {ε ε' : ℝ} (h : SErrLe μ k ε) (hε : ε ≤ ε') : SErrLe μ k ε' :=
  fun r hr w α κ Ω _ _ _ _ _ c => (h r hr w α κ Ω c).trans hε

theorem aFwdLe_mono_k {μ : Avg n q} {k j : ℕ} {ε : ℝ} (h : AFwdLe μ k ε) (hj : j ≤ k) : AFwdLe μ j ε :=
  fun p p' hp => h p p' (hp.trans hj)

/-! ## One level -/

/-- One level of the recursion (TEX Theorem 8, one step). If `S` is `V₁` followed by `A` and also `Bs` followed by
`V₂`, then `s_k(ν_S) ≤ η + 2δ + 4√(2δ)` given `s_{k−1}(ν_A) ≤ δ`, `s_{k−1}(ν_{Bs}) ≤ δ`, `a→_k(ν_{V₁}) ≤ η` and
`a→_k(ν_{V₂}†) ≤ η`, assuming TEX Proposition 6 (`OneSidedSandwich n q k`). -/
theorem sErrLe_level {k : ℕ} (hk : 1 ≤ k) (hOS : OneSidedSandwich n q k) {δ η : ℝ}
    (S A V₁ Bs V₂ : Seg n) (h₁ : S = (Seg.nil.cat V₁).cat A) (h₂ : S = (Bs.cat V₂).cat Seg.nil)
    (hA : SErrLe (lawAvg (q := q) A.2) (k - 1) δ) (hV₁ : AFwdLe (lawAvg (q := q) V₁.2) k η)
    (hB : SErrLe (lawAvg (q := q) Bs.2) (k - 1) δ) (hV₂ : AFwdLe (lawInvAvg (q := q) V₂.2) k η) :
    SErrLe (lawAvg (q := q) S.2) k (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
  have hlen : ∀ (r : ℕ) (w : Word (r + 1)), r + 1 ≤ k →
      WordErrLe (lawAvg (q := q) S.2) w (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
    intro r w hr
    have hi := (hOS A.1 V₁.1 0 A.2 V₁.2 Fin.elim0 δ η r w hr).1
    have hii := (hOS 0 V₂.1 Bs.1 Fin.elim0 V₂.2 Bs.2 δ η r w hr).2
    cases hw : w (Fin.last r)
    · rw [h₁]; exact hi (Or.inl hw) hA hV₁
    · rw [h₂]; exact hii (Or.inr hw) hB hV₂
    · rw [h₂]; exact hii (Or.inl hw) hB hV₂
    · rw [h₁]; exact hi (Or.inr hw) hA hV₁
  intro r hr w
  cases r with
  | zero => exact wordErrLe_of_snoc (unitarySupp_lawAvg _) .fwd (hlen 0 _ hk)
  | succ r => exact hlen r w hr

/-! ## The accuracy ladder -/

/-- The ladder of accuracies, going down from `ε`: `ladder κ ε 0 = ε`, `ladder κ ε (j+1) = (ladder κ ε j)²/κ`. -/
def ladder (κ ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | j + 1 => ladder κ ε j ^ 2 / κ

@[simp] theorem ladder_zero (κ ε : ℝ) : ladder κ ε 0 = ε := rfl

theorem ladder_succ (κ ε : ℝ) (j : ℕ) : ladder κ ε (j + 1) = ladder κ ε j ^ 2 / κ := rfl

theorem ladder_nonneg {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (j : ℕ) : 0 ≤ ladder κ ε j := by
  induction j with
  | zero => exact hε
  | succ j _ => rw [ladder_succ]; positivity

theorem ladder_pos {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (j : ℕ) : 0 < ladder κ ε j := by
  induction j with
  | zero => exact hε
  | succ j ih => rw [ladder_succ]; positivity

/-- One step down the ladder does not increase the accuracy, for `0 ≤ x ≤ 1 ≤ κ`. -/
theorem sq_div_le_self {κ x : ℝ} (hκ : 1 ≤ κ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ^ 2 / κ ≤ x := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem ladder_le_one {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (j : ℕ) : ladder κ ε j ≤ 1 := by
  induction j with
  | zero => exact hε1
  | succ j ih =>
    rw [ladder_succ]
    exact (sq_div_le_self hκ (ladder_nonneg (by linarith) hε0 j) ih).trans ih

theorem ladder_antitone {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Antitone (ladder κ ε) :=
  antitone_nat_of_succ_le fun j => by
    rw [ladder_succ]
    exact sq_div_le_self hκ (ladder_nonneg (by linarith) hε0 j) (ladder_le_one hκ hε0 hε1 j)

/-- The arithmetic of one level: for `κ ≥ 136`, `0 ≤ x ≤ 1` and `δ = x²/κ`, `x/2 + 2δ + 4√(2δ) ≤ x`. -/
theorem ladder_step_le {κ x : ℝ} (hκ : 136 ≤ κ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 + 2 * (x ^ 2 / κ) + 4 * Real.sqrt (2 * (x ^ 2 / κ)) ≤ x := by
  have h136 : x ^ 2 / κ ≤ x ^ 2 / 136 := div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) hκ
  have hs : Real.sqrt (2 * (x ^ 2 / κ)) ≤ 33 * x / 272 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg x]
  have hx2 : x ^ 2 / 136 ≤ x / 136 := by
    have : x ^ 2 ≤ x := by nlinarith
    linarith
  linarith

/-- The step with a middle error `η ≤ x/2`. -/
theorem ladder_step_le_of_le {κ x η : ℝ} (hκ : 136 ≤ κ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : η ≤ x / 2) :
    η + 2 * (x ^ 2 / κ) + 4 * Real.sqrt (2 * (x ^ 2 / κ)) ≤ x := by
  linarith [ladder_step_le hκ hx0 hx1]

end StrongKDesign
