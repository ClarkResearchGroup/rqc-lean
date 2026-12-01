import StrongDesign.MeasurableStatement
import StrongDesign.LightconeStatement

/-!
# Explicit depth bound for brickwork on a `D`-dimensional grid: statements

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface; the
proofs are in `StrongDesign/GridDProof.lean`.

The sites `Fin (L ^ D)` are the `L × ⋯ × L` grid in `D` dimensions (open boundary): site `x` has coordinates
`x / L ^ i % L` for `i < D` (base-`L` digits). Two sites are grid-adjacent if their coordinates agree except one,
which differs by `1`. A `D`-grid window is a gate list of grid edges that fires every grid edge at least once (in any
order, with repetitions); one period of the standard brickwork (two layers per axis) is a `D`-grid window. For
`D = 2` the encoding differs from `GridStatement.lean` only by the order of the two coordinates.

## Main statements

* `GridDBrickwork`: if the schedule contains `R` `D`-grid windows (with arbitrary gates of any kind between them) and
  `R ≥ 78 D² L + 97 log(L^(2D)/ε) + 510`, then `τ(S) ≤ ε` and `τ(S^rev) ≤ ε`. The depth is linear in
  `L = n^(1/D)`.
* `GridDBrickworkMeas`: the same hypotheses give measurable error `≤ ε` (`MeasErrLe`, `MeasurableStatement.lean`)
  for every two-query experiment, of any query types.
* `GridDLightcone`: gates on grid edges in depth `R < D (L − 1)` give `τ(S), τ(S^rev) ≥ 1 − q^{−2}`, so the linear
  dependence on `L` is necessary.

The same results in brickwork depth. `brickLayer L D i p` is the layer of gates `(x, x + L^i)` on all sites `x` whose
`i`-th digit `d` has `d ≡ p (mod 2)` and `d + 1 < L`; `brickwork L D T σ` fires the layers `σ 0, …, σ (T−1)`, and
`IsBrickOrder D σ` says that `σ` cycles through all `2D` layer types with period `2D`.

* `GridDBrickworkDepth`, `GridDBrickworkDepthMeas`: brickwork of depth
  `T ≥ 156 D³ L + 194 D log(L^(2D)/ε) + 1022 D` (that is, `2D` times the window bound plus one) gives
  `τ(S), τ(S^rev) ≤ ε`, and measurable error `≤ ε`.
* `GridDBrickworkDepthLower`: brickwork of depth `T < D (L − 1)`, in any order of layers, gives
  `τ(S), τ(S^rev) ≥ 1 − q^{−2}`.

Route (`GridDProof.lean`): for `m = min(|A|, n − |A|)`, a matching of `≥ (1 − 2^(−1/D)) m^((D−1)/D)` boundary
edges, one on each line of a single direction that meets both `A` and its complement (`GridDIso.lean`, from the
discrete Loomis–Whitney inequality, `GridDLW.lean`); so `f(s) = max(1, (1 − 2^(−1/D)) s^((D−1)/D))` and
`Σ_f ≤ D L / (2^(1/D) − 1) ≤ D² L / log 2`, and `54 / log 2 ≤ 78`; then `StrongDesignTheorem` route (Corollary 3b
with `tol = ε/n` and Theorem 2).
-/

noncomputable section

namespace StrongDesign

/-- Adjacency on the `D`-dimensional grid `Fin (L ^ D)`: the base-`L` digits `x / L ^ i % L` (`i < D`) agree except
one, which differs by `1`. -/
def gridDAdj (L D : ℕ) (x y : Fin (L ^ D)) : Prop :=
  ∃ i : Fin D, (∀ j : Fin D, j ≠ i → x.1 / L ^ j.1 % L = y.1 / L ^ j.1 % L) ∧
    (x.1 / L ^ i.1 % L + 1 = y.1 / L ^ i.1 % L ∨ y.1 / L ^ i.1 % L + 1 = x.1 / L ^ i.1 % L)

/-- A `D`-grid window: only grid edges, and every grid edge occurs. -/
def IsGridDWindow (L D : ℕ) (B : List (Edge (L ^ D))) : Prop :=
  (∀ e ∈ B, gridDAdj L D e.1.1 e.1.2) ∧ ∀ x y, gridDAdj L D x y → ∃ e ∈ B, edgeSym e = s(x, y)

/-- `D`-dimensional brickwork: `R ≥ 78 D² L + 97 log(L^(2D)/ε) + 510` grid windows give `τ(S) ≤ ε` and
`τ(S^rev) ≤ ε`. -/
def GridDBrickwork : Prop :=
  ∀ (L D q M R : ℕ) [NeZero q] (S : Fin M → Edge (L ^ D)) (ε : ℝ), 1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridDWindow L D) →
    78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510 ≤ R →
    tau (q := q) S ≤ ε ∧ tau (q := q) (rev S) ≤ ε

/-- `GridDBrickwork` in measurable error: the same hypotheses give measurable error `≤ ε` for every two-query
experiment. -/
def GridDBrickworkMeas : Prop :=
  ∀ (L D q M R : ℕ) [NeZero q] (S : Fin M → Edge (L ^ D)) (ε : ℝ), 1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridDWindow L D) →
    78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510 ≤ R →
    MeasErrLe (q := q) S ε

/-- The `D`-dimensional grid: depth `R < D (L − 1)` is too shallow. -/
def GridDLightcone : Prop :=
  ∀ (L D q M R : ℕ) [NeZero q] (S : Fin M → Edge (L ^ D)), 2 ≤ q →
    (∀ k, gridDAdj L D (S k).1.1 (S k).1.2) → IsLayered S R → R < D * (L - 1) →
      1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) (rev S)

/-! ## Brickwork in depth -/

/-- The site with `i`-th digit increased by one: if the digits of `x` are `f` and `f i + 1 < L`, then the site with
digits `Function.update f i (f i + 1)` is `x + L ^ i`. -/
theorem finFunctionFinEquiv_update_succ {L D : ℕ} (i : Fin D) (x : Fin (L ^ D))
    (h : x.1 / L ^ i.1 % L + 1 < L) :
    ((finFunctionFinEquiv (Function.update (finFunctionFinEquiv.symm x) i ⟨x.1 / L ^ i.1 % L + 1, h⟩) : Fin _) :
      ℕ) = x.1 + L ^ i.1 := by
  have hx : x.1 = ∑ j, ((finFunctionFinEquiv.symm x j : Fin L) : ℕ) * L ^ j.1 := by
    conv_lhs => rw [← finFunctionFinEquiv.apply_symm_apply x]
    rw [finFunctionFinEquiv_apply]
  rw [finFunctionFinEquiv_apply]
  have hterm : ∀ j : Fin D,
      ((Function.update (finFunctionFinEquiv.symm x) i ⟨x.1 / L ^ i.1 % L + 1, h⟩ j : Fin L) : ℕ) * L ^ j.1 =
        ((finFunctionFinEquiv.symm x j : Fin L) : ℕ) * L ^ j.1 + if j = i then L ^ i.1 else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, finFunctionFinEquiv_symm_apply_val, ite_true]
      ring
    · simp [hj]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rw [← hx]

/-- The gate `(x, x + L ^ i)` along axis `i`, for a site `x` whose `i`-th digit is at most `L − 2`. -/
def brickGate (L D : ℕ) (i : Fin D) (x : Fin (L ^ D)) (h : x.1 / L ^ i.1 % L + 1 < L) : Edge (L ^ D) :=
  ⟨(x, ⟨x.1 + L ^ i.1, finFunctionFinEquiv_update_succ i x h ▸ Fin.isLt _⟩), fun he => by
    have := congrArg Fin.val he
    have : 0 < L ^ i.1 := pow_pos (by omega) _
    simp only at *
    omega⟩

/-- The brickwork layer of type `(i, p)`: the gates `(x, x + L ^ i)` for all sites `x` (in increasing order) whose
`i`-th digit `d` satisfies `d % 2 = p` and `d + 1 < L`. -/
def brickLayer (L D : ℕ) (i : Fin D) (p : Fin 2) : List (Edge (L ^ D)) :=
  (List.finRange (L ^ D)).filterMap fun x =>
    if h : x.1 / L ^ i.1 % L % 2 = p.1 ∧ x.1 / L ^ i.1 % L + 1 < L then some (brickGate L D i x h.2) else none

/-- Brickwork of depth `T`: the layers `σ 0, σ 1, …, σ (T − 1)`, in this order. -/
def brickwork (L D T : ℕ) (σ : ℕ → Fin D × Fin 2) : List (Edge (L ^ D)) :=
  (List.range T).flatMap fun t => brickLayer L D (σ t).1 (σ t).2

/-- The layer order cycles through all `2D` layer types with period `2D`. -/
def IsBrickOrder (D : ℕ) (σ : ℕ → Fin D × Fin 2) : Prop :=
  (∀ t, σ (t + 2 * D) = σ t) ∧ ∀ a, ∃ t < 2 * D, σ t = a

/-- `D`-dimensional brickwork in depth: `T ≥ 156 D³ L + 194 D log(L^(2D)/ε) + 1022 D` layers in a periodic order give
`τ(S) ≤ ε` and `τ(S^rev) ≤ ε`. -/
def GridDBrickworkDepth : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / ε) + 1022 * D ≤ T →
    tau (q := q) S ≤ ε ∧ tau (q := q) (rev S) ≤ ε

/-- `GridDBrickworkDepth` in measurable error. -/
def GridDBrickworkDepthMeas : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / ε) + 1022 * D ≤ T →
    MeasErrLe (q := q) S ε

/-- Brickwork of depth `T < D (L − 1)`, in any order of layers, is too shallow. -/
def GridDBrickworkDepthLower : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)), 2 ≤ q →
    List.ofFn S = brickwork L D T σ → T < D * (L - 1) →
      1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) (rev S)

end StrongDesign
