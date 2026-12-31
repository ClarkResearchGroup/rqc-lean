import Designs.KCopies.Averages.RandomEdge
import Designs.Model.AllToAllStatement
import Designs.Model.RandomEdgeUniform
import Designs.Operational.Graph
import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Rounds

/-!
# Random circuits whose law does not change when the sites are relabelled

The strong `k`-designs from random perfect matchings and from random pairs have one proof. This file fixes what the common part
knows about the circuit: a finite probability space, a list of gates for every outcome, and the invariance of the law under
relabellings of the sites. The time step may be a layer, a gate, or any number of them.

## Main definitions

* `SiteLaw n`: such a random list of gates, and `SiteLaw.ch`: its averaged channel in the sector `(p, p')` with a reference;
* `matchSL n T`: `T` random perfect matchings, with the channel `matchOut` (`ch_matchSL`);
* `pairSL hn T`: `T` gates on uniformly random pairs, with the channel `annChanW` (`ch_pairSL`).
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux

/-- **A random list of gates** whose law is invariant under relabellings of the sites. -/
structure SiteLaw (n : ℕ) where
  /-- The outcomes. -/
  Idx : Type
  [fin : Fintype Idx]
  /-- The probability of an outcome. -/
  wt : Idx → ℝ
  wt_nonneg : ∀ ω, 0 ≤ wt ω
  wt_sum : ∑ ω, wt ω = 1
  /-- The gates, in the order in which they are applied. -/
  gates : Idx → List (Edge n)
  /-- The outcome after a relabelling of the sites. -/
  shift : Equiv.Perm (Fin n) → Idx ≃ Idx
  wt_shift : ∀ ν ω, wt (shift ν ω) = wt ω
  gates_shift : ∀ ν ω, gates (shift ν ω) = (gates ω).map (posEdge ν)

attribute [instance] SiteLaw.fin

namespace SiteLaw

variable {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The averaged channel in the sector `(p, p')` with the reference `α`. -/
def ch (L : SiteLaw n) (q p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] : SecOp n q p p' α →ₗ[ℂ] SecOp n q p p' α :=
  ∑ ω, L.wt ω • chanList p p' α (L.gates ω)

theorem ch_apply (L : SiteLaw n) (X : SecOp n q p p' α) :
    L.ch q p p' α X = ∑ ω, L.wt ω • chanList p p' α (L.gates ω) X := by
  simp only [ch, LinearMap.sum_apply, LinearMap.smul_apply]

theorem re_trace_mul_ch (L : SiteLaw n) (M X : SecOp n q p p' α) :
    (M * L.ch q p p' α X).trace.re = ∑ ω, L.wt ω * (M * chanList p p' α (L.gates ω) X).trace.re := by
  rw [ch_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem posSemidef_ch (L : SiteLaw n) {X : SecOp n q p p' α} (hX : X.PosSemidef) : (L.ch q p p' α X).PosSemidef := by
  rw [ch_apply]
  exact Matrix.posSemidef_sum _ fun ω _ => (posSemidef_chanList p p' α _ hX).smul (L.wt_nonneg ω)

/-- A linear functional that every list of gates preserves is preserved by the average. -/
theorem map_ch_of_forall (L : SiteLaw n) {V : Type*} [AddCommGroup V] [Module ℂ V] (F : SecOp n q p p' α →ₗ[ℂ] V)
    {X : SecOp n q p p' α} {v : V} (h : ∀ l : List (Edge n), F (chanList p p' α l X) = v) : F (L.ch q p p' α X) = v := by
  have h1 : ∀ ω, F (L.wt ω • chanList p p' α (L.gates ω) X) = ((L.wt ω : ℝ) : ℂ) • v := fun ω => by
    rw [← h (L.gates ω), ← F.map_smul, ofReal_smul_matrix]
  rw [ch_apply, map_sum, Finset.sum_congr rfl fun ω _ => h1 ω, ← Finset.sum_smul, ← Complex.ofReal_sum, L.wt_sum,
    Complex.ofReal_one, one_smul]

theorem ch_of_fixed (L : SiteLaw n) {X : SecOp n q p p' α} (h : ∀ e, gateCE p p' α e X = X) : L.ch q p p' α X = X := by
  refine L.map_ch_of_forall LinearMap.id fun l => ?_
  show chanList p p' α l X = X
  induction l with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, h, ih]

theorem trace_ch (L : SiteLaw n) (X : SecOp n q p p' α) : (L.ch q p p' α X).trace = X.trace :=
  L.map_ch_of_forall (Matrix.traceLinearMap _ ℂ ℂ) fun l => trace_chanList p p' α l X

theorem haarCE_ch (L : SiteLaw n) (X : SecOp n q p p' α) : haarCE p p' α (L.ch q p p' α X) = haarCE p p' α X :=
  L.map_ch_of_forall (haarCE p p' α) fun l => haarCE_chanList p p' α l X

theorem ch_haarCE (L : SiteLaw n) (X : SecOp n q p p' α) : L.ch q p p' α (haarCE p p' α X) = haarCE p p' α X :=
  L.ch_of_fixed fun e => gateCE_haarCE p p' α e X

theorem conjTranspose_ch (L : SiteLaw n) (X : SecOp n q p p' α) : (L.ch q p p' α X)ᴴ = L.ch q p p' α Xᴴ := by
  have h : ∀ l : List (Edge n), (chanList p p' α l X)ᴴ = chanList p p' α l Xᴴ := fun l =>
    (TestersAux.chanList_conjTranspose l X).symm
  rw [ch_apply, ch_apply, conjTranspose_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [conjTranspose_smul, h, star_trivial]

theorem isHermitian_ch (L : SiteLaw n) {X : SecOp n q p p' α} (hX : X.IsHermitian) : (L.ch q p p' α X).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_ch, hX.eq]

/-- The averaged channel does not increase the trace norm. -/
theorem traceNorm_ch_le (L : SiteLaw n) {X : SecOp n q p p' α} (hX : X.IsHermitian) :
    ApproxDesign.traceNorm (L.ch q p p' α X) ≤ ApproxDesign.traceNorm X :=
  traceNorm_map_le (L.ch q p p' α) (fun _ hY => L.posSemidef_ch hY) (fun Y => congrArg Complex.re (L.trace_ch Y)) hX

theorem pT_ch (L : SiteLaw n) (X : SecOp n q p p' α) : pT (L.ch q p p' α X) = L.ch q (p + p') 0 α (pT X) := by
  rw [ch_apply, ch_apply, map_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← ofReal_smul_matrix, map_smul, pT_chanList, ofReal_smul_matrix]

end SiteLaw

/-! ## The two circuits -/

/-- `T` independent uniformly random perfect matchings. -/
def matchSL (n T : ℕ) : SiteLaw n where
  Idx := Fin T → Equiv.Perm (Fin n)
  wt _ := (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹
  wt_nonneg _ := inv_nonneg.2 (Nat.cast_nonneg _)
  wt_sum := sum_matchWeight T
  gates σ := matchSched σ
  shift ν := Equiv.piCongrRight fun _ => Equiv.mulLeft ν
  wt_shift _ _ := rfl
  gates_shift ν σ := by
    show (List.ofFn fun i => matchLayer (ν * σ i)).flatten = ((List.ofFn fun i => matchLayer (σ i)).flatten).map (posEdge ν)
    rw [List.map_flatten, List.map_ofFn]
    exact congrArg List.flatten (congrArg List.ofFn (funext fun i => matchLayer_mul ν (σ i)))

theorem ch_matchSL {n q p p' T : ℕ} {α : Type} [Fintype α] [DecidableEq α] :
    (matchSL n T).ch q p p' α = matchOut p p' α n T := rfl

/-- `T` gates on independent uniformly random ordered pairs of sites. -/
def pairSL {n : ℕ} (hn : 2 ≤ n) (T : ℕ) : SiteLaw n where
  Idx := Fin T → Edge n
  wt S := schedWeight (unifW n) S
  wt_nonneg S := schedWeight_nonneg _ (ApproxDesign.unifW_nonneg hn) S
  wt_sum := sum_schedWeight _ T (sum_unifW hn)
  gates S := List.ofFn S
  shift ν := Equiv.piCongrRight fun _ => posEdgeEquiv ν
  wt_shift _ _ := rfl
  gates_shift ν S := by
    rw [List.map_ofFn]
    rfl

theorem ch_pairSL {n q p p' T : ℕ} (hn : 2 ≤ n) {α : Type} [Fintype α] [DecidableEq α] :
    (pairSL hn T).ch q p p' α = annChanW p p' α (unifW n) T := by
  refine LinearMap.ext fun X => ?_
  rw [SiteLaw.ch_apply, annChanW_eq_sum]
  exact Finset.sum_congr rfl fun S _ => (ofReal_smul_matrix _ _).symm

end StrongKDesign.UnifAdd

end
