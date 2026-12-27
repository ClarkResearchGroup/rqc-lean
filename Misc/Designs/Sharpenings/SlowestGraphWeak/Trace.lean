import Designs.ApproxDesign.StrongMono
import Misc.Designs.Sharpenings.GridSpeed.RelativeLower
import Misc.Designs.StrongDesign.RandomEdge.Same

/-!
# The trace of the averaged gate on sets of sites

`avgCharMat r w` is the matrix of one gate on a random edge with law `w`, acting on the characters of sets of sites. Its
entries are nonnegative. If `T` random gates give a weak 2-design with relative error `ε`, then the trace of the `T`-th
power is at most `2 (1 + ε)`. The empty set and the set of all sites already contribute `2`, so the diagonal entries at
all other sets have a sum of at most `2 ε`. The same bound for a fixed circuit is in
`Misc/Designs/Sharpenings/GridSpeed/RelativeLower.lean`.

The diagonal entries are bounded below by comparison with a tridiagonal matrix `pathMat`, for a set that moves along a
path. The "lower note" is `Notes/wip/lollipop/weak_lean_lower.md` (not in git); the Lean text of the proofs in its
Sections 1 and 2 is written out there (not compiled).

## Main results

* `trace_pow_le_of_isRelativeDesign`: the trace bound.
* `pow_entry_le`: a smaller matrix on a subset of the indices has smaller powers.
* `pow_le_pathMat_diag`: the diagonal entries of the powers of `pathMat`.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration

/-! ## Powers of nonnegative matrices -/

section Pow

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Induction on `t`. Lower note, Section 1. -/
theorem pow_entry_nonneg {K : Matrix κ κ ℝ} (hK : ∀ a b, 0 ≤ K a b) (t : ℕ) (a b : κ) : 0 ≤ (K ^ t) a b := by
  sorry

/-- A smaller matrix on a subset of the indices has smaller powers. Induction on `t`; lower note, Section 1. -/
theorem pow_entry_le {M : Matrix ι ι ℝ} {K : Matrix κ κ ℝ} {f : ι → κ} (hf : Function.Injective f)
    (hM : ∀ i j, 0 ≤ M i j) (hK : ∀ a b, 0 ≤ K a b) (h : ∀ i j, M i j ≤ K (f i) (f j)) (t : ℕ) (i j : ι) :
    (M ^ t) i j ≤ (K ^ t) (f i) (f j) := by
  sorry

/-- `M c ≥ l c` gives `M ^ t c ≥ l ^ t c`. Induction on `t`; lower note, Section 1. -/
theorem pow_mul_le_sum {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {c : ι → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ i, l * c i ≤ ∑ k, M i k * c k) (t : ℕ) (i : ι) : l ^ t * c i ≤ ∑ k, (M ^ t) i k * c k := by
  sorry

/-- **Diagonal entries of the powers of a symmetric nonnegative matrix** from one vector `c` with `M c ≥ l c`, supported
in `s`. For even powers by Cauchy-Schwarz (`sq_sum_le_card_mul_sum_sq`), and one more factor `M i i ≥ 1/2` for odd
powers. Lower note, Section 1, `pow_even_le` and `pow_le_diag`. -/
theorem pow_le_diag {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (hs : M.transpose = M) {c : ι → ℝ} {l : ℝ}
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (h : ∀ i, l * c i ≤ ∑ k, M i k * c k) (hc1 : ∀ k, c k ≤ 1) {s : Finset ι}
    (hcs : ∀ k, k ∉ s → c k = 0) {i : ι} (hi : c i = 1) (hd : 1 / 2 ≤ M i i) (T : ℕ) :
    l ^ T ≤ 2 * s.card * (M ^ T) i i := by
  sorry

/-- An index that is fixed with weight `1`. Induction on `t` with `Finset.single_le_sum`. -/
theorem one_le_pow_diag {K : Matrix κ κ ℝ} (hK : ∀ a b, 0 ≤ K a b) {a : κ} (h : K a a = 1) (t : ℕ) :
    1 ≤ (K ^ t) a a := by
  sorry

end Pow

/-! ## The averaged gate on sets of sites -/

variable {n : ℕ}

/-- One gate on a random edge with law `w`, acting on the characters of sets of sites. -/
def avgCharMat (r : ℝ) (w : Edge n → ℝ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  ∑ e, w e • charMat r (toGate e)

/-- `Matrix.sum_apply`, `Matrix.smul_apply`, `smul_eq_mul`. -/
theorem avgCharMat_apply (r : ℝ) (w : Edge n → ℝ) (U A : Finset (Fin n)) :
    avgCharMat r w U A = ∑ e, w e * charMat r (toGate e) U A := by
  sorry

/-- `charMat_nonneg`. -/
theorem avgCharMat_nonneg {r : ℝ} (hr : 1 < r) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (U A : Finset (Fin n)) :
    0 ≤ avgCharMat r w U A := by
  sorry

/-- The empty set and the set of all sites are fixed: `charMat_of_not_live`. -/
theorem avgCharMat_of_not_live (r : ℝ) {w : Edge n → ℝ} (h1 : ∑ e, w e = 1) {A : Finset (Fin n)} (hA : ¬ IsLive A) :
    avgCharMat r w A A = 1 := by
  sorry

/-- The trace in the basis of characters. Lower note, Section 2: `P C = C K` for one gate by `avgKernel_gateW` and
`gate_mul_charBasis`, then for powers by induction, then as in the last lines of the proof of
`trace_sched_eq_trace_schedCharMat` (`WallCost/Chars.lean`). -/
theorem trace_avgKernel_pow {r : ℝ} (hr : 1 < r) (w : Edge n → ℝ) (T : ℕ) :
    (avgKernel r (gateW w) ^ T).trace = (avgCharMat r w ^ T).trace := by
  sorry

/-- **The trace of a weak 2-design with relative error `ε`** is at most `2 (1 + ε)`. The circuit has no one-site gates.
Lower note, Section 2: `ApproxDesign.scheduleLaw_iidSchedule`, `StrongKDesign.isRelativeDesign_scheduleLaw_iff`,
`StrongKDesign.moment_iff_weakRelLe`, `mean_schedKernel_le_of_momentLe`, `sum_schedWeight_schedKernel`,
`RelativeLower.sum_sectorKernel_diag`. -/
theorem trace_pow_le_of_isRelativeDesign {q T : ℕ} {w : Edge n → ℝ} {ε : ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (hn : 1 ≤ n) (hq : 2 ≤ q) (hε : 0 ≤ ε)
    (h : ApproxDesign.IsRelativeDesign (ApproxDesign.randomEdgeLaw q w T) 2 ε) :
    (avgCharMat (q : ℝ) w ^ T).trace ≤ 2 * (1 + ε) := by
  sorry

/-! ## A tridiagonal matrix -/

/-- Stay with weight `x`, move to a neighbour on the path `0, …, L - 1` with weight `y`. -/
def pathMat (L : ℕ) (x y : ℝ) : Matrix (Fin L) (Fin L) ℝ := fun i j =>
  if i = j then x else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then y else 0

/-- The test vector: a cosine around the index `j`, zero at distance `m` or more. -/
def bump {L : ℕ} (m j : ℕ) (k : Fin L) : ℝ :=
  if j < k.1 + m ∧ k.1 < j + m then Real.cos (Real.pi / ((2 * m : ℕ) : ℝ) * ((k.1 : ℝ) - j)) else 0

theorem bump_self {L : ℕ} {m : ℕ} (hm : 1 ≤ m) (j : Fin L) : bump m j.1 j = 1 := by
  sorry

/-- The argument of the cosine lies in `[-π/2, π/2]` (`Real.cos_nonneg_of_mem_Icc`), and `Real.cos_le_one`. -/
theorem bump_nonneg_le_one {L : ℕ} (m j : ℕ) (k : Fin L) : 0 ≤ bump m j k ∧ bump m j k ≤ 1 := by
  sorry

/-- Map the support into `Finset.Ico (j + 1 - m) (j + m)` by `Fin.val`. -/
theorem card_bump_support_le {L : ℕ} (m j : ℕ) :
    (univ.filter fun k : Fin L => j < k.1 + m ∧ k.1 < j + m).card ≤ 2 * m := by
  sorry

/-- `pathMat (bump) ≥ l bump` with `l = x + 2 y cos (π / (2 m))`. Lower note, Section 4(iv): the addition theorem
for the cosine, which vanishes at distance `m`. -/
theorem mul_bump_le {L m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {j : ℕ} (h1 : m ≤ j) (h2 : j + m < L)
    (i : Fin L) : (x + 2 * y * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ))) * bump m j i ≤
      ∑ k, pathMat L x y i k * bump m j k := by
  sorry

/-- **Diagonal entries of the powers of `pathMat`** away from the ends. `pow_le_diag` with the vector `bump m j` and a
support of at most `2 m` indices; `pathMat` is symmetric and nonnegative, and `0 ≤ cos (π / (2 m))`. Lower note,
Section 4. -/
theorem pow_le_pathMat_diag {L m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 0 ≤ y)
    (hl : x + 2 * y * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)) ≤ 1) (T : ℕ) {j : Fin L} (h1 : m ≤ j.1)
    (h2 : j.1 + m < L) :
    (x + 2 * y * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ))) ^ T ≤ 4 * m * (pathMat L x y ^ T) j j := by
  sorry

end StrongDesign.SlowestGraphWeak

end
