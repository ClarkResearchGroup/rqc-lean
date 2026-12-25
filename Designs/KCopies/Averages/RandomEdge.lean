import Designs.Graphs.VirtualPath
import Designs.Model.RandomEdgeStatement
import RqcLean.Entropy.Factorization.BlockFactor
import Designs.KCopies.Averages.GateRules
import Designs.Graphs.EdgeWeight

/-!
# The averaged channel of i.i.d. gates on edges drawn from an arbitrary distribution

Generalization of the files `Chan.lean`, `Base.lean` (`gAvg`), `Engine.lean` (per-gate entropy production) and
`Weight.lean` (Pinsker step) in `Misc/Designs/StrongKDesign/RandomEdge/Annealed/` from the uniform weight `unifW n` to a probability vector
`w : Edge n → ℝ` (`0 ≤ w`, `∑ w = 1`, hypotheses `hw0`, `hw1`). Notation: `E = haarCE`, `E_e = gateCE e`,
`Φ = Σ_e w_e E_e` (`avgGateCEw`), `x(ρ) = D(ρ‖Eρ)`, `g_w(ρ) = Σ_e w_e D(ρ‖E_e ρ)` (`gAvgW`).

## Main definitions

* `avgGateCEw p p' α w`: `Φ = Σ_e w_e E_e`; `annChanW p p' α w T`: `Φ^T`;
* `gAvgW p p' α w ρ`: `g_w(ρ)`.

## Main results

* `haarCE_annChanW`, `annChanW_haarCE`, `trace_annChanW`, `posDef_annChanW`, `mem_stateSet_annChanW`;
* `annChanW_one` (`Φ^T` is unital), `trace_annChanW_mul` (`Φ^T` is self-adjoint in the trace pairing),
  `annChanW_mul_mul_of_fixed`; `gateCE_edgeSwap`: `E_{swap e} = E_e`;
* `sum_gEdges_Drel_eq`: `Σ_{e ∈ gEdges G} D(ρ‖E_e ρ) = E · g_{reW G}(ρ)`;
* `annChanW_eq_sum`: `Φ^T = Σ_S w(S) chanList S`; `iidLawW_parProb`: outcome probabilities under `iidLawW`;
  `unitarySupp_iidLawW`;
* `Drel_haarCE_avgGateCEw_le` (step lemma): `x(Φρ) ≤ x(ρ) − g_w(ρ)`;
* `parErrLe_iidLawW_of_Drel`: a bound `x(Φ^T ρ) ≤ 2 θ²` on all states gives `ParErrLe (iidLawW n q w T) p p' θ`.

The consequences of a static inequality `x ≤ A g_w` are in `Misc/Designs/StrongKDesign/RandomEdge/Chan.lean`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

section Chan

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ)

/-- The averaged one-gate channel `Φ = Σ_e w_e E_e` of an edge drawn from `w`. -/
def avgGateCEw : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  ∑ e : Edge n, ((w e : ℝ) : ℂ) • gateCE p p' α e

/-- The averaged channel of `T` i.i.d. gates on edges drawn from `w`: `Φ^T`. -/
def annChanW (T : ℕ) : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  avgGateCEw p p' α w ^ T

/-- Entropy produced by one gate on an edge drawn from `w`: `g_w(ρ) = Σ_e w_e D(ρ‖E_e ρ)`. -/
def gAvgW (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : ℝ :=
  ∑ e : Edge n, w e * Rqc.Drel ρ (gateCE p p' α e ρ)

theorem avgGateCEw_apply (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    avgGateCEw p p' α w X = ∑ e : Edge n, ((w e : ℝ) : ℂ) • gateCE p p' α e X := by
  simp [avgGateCEw, LinearMap.sum_apply]

theorem annChanW_zero (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : annChanW p p' α w 0 X = X := by
  simp [annChanW]

theorem annChanW_succ (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChanW p p' α w (T + 1) X = avgGateCEw p p' α w (annChanW p p' α w T X) := by
  rw [annChanW, pow_succ', Module.End.mul_apply, annChanW]

theorem annChanW_succ' (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChanW p p' α w (T + 1) X = annChanW p p' α w T (avgGateCEw p p' α w X) := by
  rw [annChanW, pow_succ, Module.End.mul_apply, annChanW]

theorem annChanW_add (a b : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChanW p p' α w (a + b) X = annChanW p p' α w b (annChanW p p' α w a X) := by
  rw [annChanW, add_comm, pow_add, Module.End.mul_apply, annChanW, annChanW]

variable (hw1 : ∑ e, w e = 1)
include hw1

theorem haarCE_avgGateCEw (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (avgGateCEw p p' α w X) = haarCE p p' α X := by
  rw [avgGateCEw_apply, map_sum]
  simp only [LinearMap.map_smul, haarCE_gateCE]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]

theorem haarCE_annChanW (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (annChanW p p' α w T X) = haarCE p p' α X := by
  induction T with
  | zero => rw [annChanW_zero]
  | succ T ih => rw [annChanW_succ, haarCE_avgGateCEw p p' α w hw1, ih]

private theorem rec_avgGateCEw_haarCE (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    avgGateCEw p p' α w (haarCE p p' α X) = haarCE p p' α X := by
  rw [avgGateCEw_apply]
  simp only [gateCE_haarCE]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]

theorem annChanW_haarCE (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChanW p p' α w T (haarCE p p' α X) = haarCE p p' α X := by
  induction T with
  | zero => rw [annChanW_zero]
  | succ T ih => rw [annChanW_succ, ih, rec_avgGateCEw_haarCE p p' α w hw1]

theorem avgGateCEw_one : avgGateCEw (n := n) (q := q) p p' α w 1 = 1 := by
  rw [avgGateCEw_apply]
  simp only [(isCondExp_gateCE _ _ _ _).map_one]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]

private theorem rec_annChanW_one (T : ℕ) : annChanW (n := n) (q := q) p p' α w T 1 = 1 := by
  induction T with
  | zero => rw [annChanW_zero]
  | succ T ih => rw [annChanW_succ, ih, avgGateCEw_one p p' α w hw1]

private theorem rec_trace_avgGateCEw (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (avgGateCEw p p' α w X).trace = X.trace := by
  rw [avgGateCEw_apply, Matrix.trace_sum]
  simp only [Matrix.trace_smul, (isCondExp_gateCE _ _ _ _).trace]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]

theorem trace_annChanW (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (annChanW p p' α w T X).trace = X.trace := by
  induction T with
  | zero => rw [annChanW_zero]
  | succ T ih => rw [annChanW_succ, rec_trace_avgGateCEw p p' α w hw1, ih]

omit hw1

private theorem rec_posSemidef_avgGateCEw (hw0 : ∀ e, 0 ≤ w e)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosSemidef) :
    (avgGateCEw p p' α w X).PosSemidef := by
  rw [avgGateCEw_apply]
  refine Finset.sum_induction _ (fun M : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) PosSemidef.zero ?_
  intro e _
  exact ((isCondExp_gateCE p p' α e).posSemidef _ hX).smul (Complex.zero_le_real.mpr (hw0 e))

theorem posSemidef_annChanW (hw0 : ∀ e, 0 ≤ w e) (T : ℕ)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosSemidef) :
    (annChanW p p' α w T X).PosSemidef := by
  induction T with
  | zero => rw [annChanW_zero]; exact hX
  | succ T ih => rw [annChanW_succ]; exact rec_posSemidef_avgGateCEw p p' α w hw0 ih

theorem posDef_annChanW (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosDef) :
    (annChanW p p' α w T X).PosDef :=
  Rqc.posDef_map_of_unital (annChanW p p' α w T) (fun _ hY => posSemidef_annChanW p p' α w hw0 T hY)
    (rec_annChanW_one p p' α w hw1 T) hX

theorem mem_stateSet_annChanW (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X ∈ Rqc.stateSet (PReg n q p p' × α)) :
    annChanW p p' α w T X ∈ Rqc.stateSet (PReg n q p p' × α) :=
  ⟨posSemidef_annChanW p p' α w hw0 T hX.1, by rw [trace_annChanW p p' α w hw1]; exact hX.2⟩

end Chan

private theorem rec_schedWeight_cons (w : Edge n → ℝ) {T : ℕ} (e : Edge n) (S : Fin T → Edge n) :
    schedWeight w (Fin.cons e S : Fin (T + 1) → Edge n) = w e * schedWeight w S := by
  unfold schedWeight
  rw [Fin.prod_univ_succ]
  simp

section Sum

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ)

/-- `Φ^T` is the average of the schedule channels over the i.i.d. law. -/
theorem annChanW_eq_sum (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChanW p p' α w T X =
      ∑ S : Fin T → Edge n, ((schedWeight w S : ℝ) : ℂ) • chanList p p' α (List.ofFn S) X := by
  induction T generalizing X with
  | zero => simp [annChanW_zero, schedWeight]
  | succ T ih =>
    rw [annChanW_succ', ih, ← (Fin.consEquiv fun _ : Fin (T + 1) => Edge n).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, rec_schedWeight_cons, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ, chanList_cons, avgGateCEw_apply, map_sum, LinearMap.map_smul, Finset.smul_sum,
      smul_smul, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ => ?_
    rw [mul_comm]

variable {α} {Ω : Type*} [Fintype Ω]

/-- The outcome probabilities of a parallel test under the i.i.d. law: `re tr(M_o · Φ^T ρ)`. -/
theorem iidLawW_parProb (T : ℕ) (t : ParTest n q p p' α Ω) (o : Ω) :
    iidLawW n q w T (fun U => parProb t U o) = (t.M o * annChanW p p' α w T t.ρ).trace.re := by
  unfold iidLawW
  rw [annChanW_eq_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [lawAvg_parProb, circChan_eq_chanList, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

end Sum

/-! ## One averaged gate: the step lemma -/

section Step

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ)

theorem gAvgW_nonneg (hw0 : ∀ e, 0 ≤ w e)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    0 ≤ gAvgW p p' α w ρ := by
  refine Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) ?_
  have hE := isCondExp_gateCE (q := q) p p' α e
  exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)

/-- **Step lemma**: `D(Φρ‖E Φρ) ≤ D(ρ‖Eρ) − g_w(ρ)` for `Φ = Σ_e w_e E_e`. -/
theorem Drel_haarCE_avgGateCEw_le (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (avgGateCEw p p' α w ρ) (haarCE p p' α (avgGateCEw p p' α w ρ)) ≤
      Rqc.Drel ρ (haarCE p p' α ρ) - gAvgW p p' α w ρ := by
  have _ := htr
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  rw [haarCE_avgGateCEw p p' α w hw1]
  set σ := haarCE p p' α ρ with hσ
  have hΦ : avgGateCEw p p' α w ρ = ∑ e : Edge n, w e • gateCE p p' α e ρ := by
    simp only [avgGateCEw, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (w e) _).symm
  have hσsum : σ = ∑ e : Edge n, w e • σ := by
    rw [← Finset.sum_smul, hw1, one_smul]
  have hconv := Rqc.Drel_sum_smul_le Finset.univ w (fun e => gateCE p p' α e ρ) (fun _ => σ)
    (fun e _ => hw0 e) hw1 (fun e _ => (isCondExp_gateCE p p' α e).posDef hρ)
    (fun _ _ => hE.posDef hρ)
  have hchain : ∀ e : Edge n,
      Rqc.Drel (gateCE p p' α e ρ) σ = Rqc.Drel ρ σ - Rqc.Drel ρ (gateCE p p' α e ρ) := by
    intro e
    have h := (isCondExp_gateCE p p' α e).Drel_chain' ρ σ
    rw [hσ, gateCE_haarCE] at h
    rw [hσ]
    linarith
  have hlhs : Rqc.Drel (avgGateCEw p p' α w ρ) σ =
      Rqc.Drel (∑ e : Edge n, w e • gateCE p p' α e ρ) (∑ e : Edge n, w e • σ) := by
    rw [← hσsum, hΦ]
  rw [hlhs]
  refine hconv.trans (le_of_eq ?_)
  simp only [hchain, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, gAvgW]

end Step

/-! ## Pinsker plus density -/

section Reduction

/-- Pinsker plus density for `Φ^T` (generalization of `w_tv_annChan_le`). -/
private theorem rec_tv_annChanW_le (w : Edge n → ℝ) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ)
    {p p' : ℕ} {α Ω : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ω] (M : Ω → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ σ ∈ Rqc.stateSet (PReg n q p p' × α), σ.PosDef →
      Rqc.Drel (annChanW p p' α w T σ) (haarCE p p' α (annChanW p p' α w T σ)) ≤ 2 * θ ^ 2)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    (1 / 2 : ℝ) * ∑ o, |(M o * annChanW p p' α w T ρ).trace.re - (M o * haarCE p p' α ρ).trace.re| ≤ θ := by
  have hΦc := (annChanW (n := n) (q := q) p p' α w T).continuous_of_finiteDimensional
  have hEc := (haarCE (n := n) (q := q) p p' α).continuous_of_finiteDimensional
  have hc : Continuous fun σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ =>
      (1 / 2 : ℝ) * ∑ o, |(M o * annChanW p p' α w T σ).trace.re - (M o * haarCE p p' α σ).trace.re| :=
    continuous_const.mul (continuous_finsetSum _ fun o _ =>
      ((Complex.continuous_re.comp (continuous_const.matrix_mul hΦc).matrix_trace).sub
        (Complex.continuous_re.comp (continuous_const.matrix_mul hEc).matrix_trace)).abs)
  refine Rqc.le_of_le_on_posDef (g := fun _ => θ) hρ hc.continuousWithinAt continuousWithinAt_const ?_
  intro σ hσ hσpd
  have hΦ := mem_stateSet_annChanW p p' α w hw0 hw1 T hσ
  have hE : (haarCE p p' α (annChanW p p' α w T σ)).PosDef :=
    (isCondExp_haarCE p p' α).posDef (posDef_annChanW p p' α w hw0 hw1 T hσpd)
  have hE1 : (haarCE p p' α (annChanW p p' α w T σ)).trace.re = 1 := by
    rw [(isCondExp_haarCE p p' α).trace]; exact hΦ.2
  have key := Rqc.tv_povm_le_of_Drel_le M hM hsum hΦ hE hE1 hθ (h σ hσ hσpd)
  rw [haarCE_annChanW p p' α w hw1] at key
  exact key

/-- **Reduction of the parallel error to an entropy bound** for the i.i.d. law `iidLawW`. -/
theorem parErrLe_iidLawW_of_Drel (w : Edge n → ℝ) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T p p' : ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      σ ∈ Rqc.stateSet (PReg n q p p' × α) → σ.PosDef →
        Rqc.Drel (annChanW p p' α w T σ) (haarCE p p' α (annChanW p p' α w T σ)) ≤ 2 * θ ^ 2) :
    ParErrLe (iidLawW n q w T) p p' θ := by
  intro α Ω _ _ _ t
  have hρ : t.ρ ∈ Rqc.stateSet (PReg n q p p' × α) := ⟨t.ρ_psd, by rw [t.ρ_trace, Complex.one_re]⟩
  have hmain := rec_tv_annChanW_le w hw0 hw1 T t.M t.M_psd t.M_sum hθ (fun σ hσ hσpd => h α σ hσ hσpd) hρ
  show (1 / 2 : ℝ) * ∑ o, |iidLawW n q w T (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| ≤ θ
  simp only [iidLawW_parProb, haarLaw_parProb]
  exact hmain

end Reduction

/-! ## The channel on the identity and in the trace pairing -/

section Trace

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ)

/-- `Φ^T` is unital. -/
theorem annChanW_one (hw1 : ∑ e, w e = 1) (T : ℕ) : annChanW (n := n) (q := q) p p' α w T 1 = 1 := by
  induction T with
  | zero => rw [annChanW_zero]
  | succ T ih => rw [annChanW_succ, ih, avgGateCEw_one p p' α w hw1]

/-- `Φ` is self-adjoint in the trace pairing. -/
theorem trace_avgGateCEw_mul (X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (avgGateCEw p p' α w X * Y).trace = (X * avgGateCEw p p' α w Y).trace := by
  rw [avgGateCEw_apply, avgGateCEw_apply, Matrix.sum_mul, Matrix.mul_sum, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, (isCondExp_gateCE p p' α e).trace_mul]

/-- `Φ^T` is self-adjoint in the trace pairing. -/
theorem trace_annChanW_mul (T : ℕ) (X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (annChanW p p' α w T X * Y).trace = (X * annChanW p p' α w T Y).trace := by
  induction T generalizing X Y with
  | zero => rw [annChanW_zero, annChanW_zero]
  | succ T ih => rw [annChanW_succ, trace_avgGateCEw_mul, ih, annChanW_succ']

/-- The law `iidLawW` only sees the values of test functions on unitaries. -/
theorem unitarySupp_iidLawW (w : Edge n → ℝ) (T : ℕ) : UnitarySupp (iidLawW n q w T) := by
  intro f g h
  unfold iidLawW
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [unitarySupp_lawAvg S f g h]

end Trace

section Fixed

variable {p p' : ℕ}

/-- `Φ^s` is a bimodule map over the fixed points of the global twirl. -/
theorem annChanW_mul_mul_of_fixed (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ) (s : ℕ)
    {a b : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (ha : haarCE p p' α a = a) (hb : haarCE p p' α b = b)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChanW p p' α w s (a * X * b) = a * annChanW p p' α w s X * b := by
  induction s with
  | zero => simp only [annChanW_zero]
  | succ s ih =>
    rw [annChanW_succ, annChanW_succ, ih, avgGateCEw_apply, avgGateCEw_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [((isCondExp_gateCE (q := q) p p' α e).isBimodSA (gateCE_haarCE p p' α e)).bimod a b _ ha hb,
      Matrix.mul_smul, Matrix.smul_mul]

end Fixed

/-! ## Reversed edges, and sums over the edges of a graph -/

section Swap

theorem edgeSwap_edgeSwap (e : Edge n) : edgeSwap (edgeSwap e) = e := rfl

/-- The gate twirl does not depend on the orientation of the edge. -/
theorem gateCE_edgeSwap (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (e : Edge n) :
    gateCE (q := q) p p' α (edgeSwap e) = gateCE p p' α e :=
  gateCE_eq_of_edgeSym_eq p p' α (by simp [edgeSym, edgeSwap, Sym2.eq_swap])

end Swap

section GraphSum

/-- `Σ_{e ∈ gEdges G} D(ρ‖E_e ρ) = E · g_{reW G}(ρ)`. -/
theorem sum_gEdges_Drel_eq {q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p p' : ℕ) (α : Type*)
    [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ∑ e ∈ gEdges G, Rqc.Drel ρ (gateCE p p' α e ρ) = (reE G : ℝ) * gAvgW p p' α (reW G) ρ := by
  unfold gAvgW
  exact (sum_reW_mul G (fun e => Rqc.Drel ρ (gateCE p p' α e ρ)) fun e => by
    simp only [gateCE_edgeSwap]).symm

end GraphSum

end StrongKDesign
