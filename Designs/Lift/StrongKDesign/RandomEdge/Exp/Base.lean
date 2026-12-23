import StrongKDesign.RandomEdge.Chan

/-!
# Random gates drawn from a weight `w`: sector bounds, engine, transport

Notation of `StrongKDesign/RandomEdge/Chan.lean`: `w : Edge n → ℝ` a probability vector (`hw0 : ∀ e, 0 ≤ w e`,
`hw1 : ∑ e, w e = 1`), `Φ = Σ_e w_e E_e` (`avgGateCEw`), `Φ^T = annChanW p p' α w T`, `E = haarCE`,
`x(ρ) = D(ρ‖Eρ)`, `g_w(ρ) = Σ_e w_e D(ρ‖E_e ρ)` (`gAvgW`). This file holds the sector bounds and
the relaxation engine for these channels.

## Main definitions

* `SecLeW n q w p p' T t`: `x(Φ^T ρ) ≤ t` for every positive definite state of the sector `(p, p')`;

## Main results

* `SecLeW.mono`;
* `annChanW_one` (`Φ^T` is unital), `trace_annChanW_mul` (`Φ^T` is self-adjoint in the trace pairing);
* `annEngineW` (the relaxation engine): a static bound `x ≤ c g_w + β` along the trajectory for `s < N`,
  `0 ≤ c ≤ A`, `N ≥ (1 + A) Λ` gives `x_N ≤ tmin/2 + β`;
* `aFwdLe_iidLawW_of_secLeW`: `SecLeW` at `2 θ²` in every sector with `p + p' ≤ k` gives
  `AFwdLe (iidLawW n q w T) k θ`; `unitarySupp_iidLawW`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {θ : ℝ}

/-! ## Sector bounds for gates drawn from `w` -/

/-- `SecLeI` for `T` i.i.d. gates on edges drawn from `w`. -/
def SecLeW (n q : ℕ) (w : Edge n → ℝ) (p p' T : ℕ) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q p p' × α) → ρ.PosDef →
      Rqc.Drel (annChanW p p' α w T ρ) (haarCE p p' α (annChanW p p' α w T ρ)) ≤ t

theorem SecLeW.mono {w : Edge n → ℝ} {p p' T : ℕ} {t t' : ℝ} (h : SecLeW n q w p p' T t) (ht : t ≤ t') :
    SecLeW n q w p p' T t' :=
  fun α _ _ ρ hρ hpd => (h α ρ hρ hpd).trans ht

/-! ## Unitality and the trace pairing -/

section Chan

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

end Chan

/-! ## The relaxation engine -/

/-- **Engine** (`w`-copy of `annEngine`): a static bound `x ≤ c g_w + β` along the trajectory `Φ^s ρ` for `s < N`
with `0 ≤ c ≤ A` and `N ≥ (1 + A) Λ` gives `x_N ≤ tmin/2 + β`. -/
theorem annEngineW (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {p p' : ℕ} (hpk : p + p' ≤ k)
    {c A β : ℝ} (hc : 0 ≤ c) (hcA : c ≤ A) (hβ : 0 ≤ β)
    {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) {N : ℕ} (hN : (1 + A) * arbLam n q k θ ≤ N)
    (hstat : ∀ s < N, Rqc.Drel (annChanW p p' α w s ρ) (haarCE p p' α (annChanW p p' α w s ρ)) ≤
      c * gAvgW p p' α w (annChanW p p' α w s ρ) + β) :
    Rqc.Drel (annChanW p p' α w N ρ) (haarCE p p' α (annChanW p p' α w N ρ)) ≤ midTmin k θ / 2 + β := by
  set x : ℕ → ℝ := fun s => Rqc.Drel (annChanW p p' α w s ρ) (haarCE p p' α (annChanW p p' α w s ρ))
    with hxdef
  have hpd : ∀ s, (annChanW p p' α w s ρ).PosDef := fun s => posDef_annChanW p p' α w hw0 hw1 s hρ
  have htrs : ∀ s, (annChanW p p' α w s ρ).trace.re = 1 := fun s => by
    rw [trace_annChanW p p' α w hw1]; exact htr
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hx0 : 0 ≤ x 0 :=
    Rqc.Drel_nonneg (hpd 0).posSemidef (hE.posDef (hpd 0)) (htrs 0) (by rw [hE.trace]; exact htrs 0)
  have hlog := log_q_pos hq
  have hxI : x 0 ≤ 2 * (k : ℝ) * (n : ℝ) ^ 1 * Real.log q := by
    refine (Drel_haarCE_le_index_n p p' α (by omega) (hpd 0) (htrs 0)).trans ?_
    have hpk' : ((n * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      rw [mul_comm (k : ℝ)]
      exact_mod_cast Nat.mul_le_mul_left n hpk
    rw [pow_one]
    nlinarith
  have hN' : (1 + A) * midLam n 1 q k θ ≤ N := by rw [← arbLam_eq]; exact hN
  have hstep : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + β := by
    intro s hs
    have hdrop : x (s + 1) ≤ x s - gAvgW p p' α w (annChanW p p' α w s ρ) := by
      show Rqc.Drel (annChanW p p' α w (s + 1) ρ) (haarCE p p' α (annChanW p p' α w (s + 1) ρ)) ≤ _
      rw [annChanW_succ]
      exact Drel_haarCE_avgGateCEw_le p p' α w hw0 hw1 (hpd s) (htrs s)
    have hst : x s ≤ c * gAvgW p p' α w (annChanW p p' α w s ρ) + β := hstat s hs
    have hg := gAvgW_nonneg p p' α w hw0 (hpd s) (htrs s)
    have hcm : c * gAvgW p p' α w (annChanW p p' α w s ρ) ≤ c * (x s - x (s + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    linarith
  exact midRec_le_half (L := n) (D := 1) hq hk hn2 le_rfl hθ hθ2 hc hcA hβ hx0 hxI hN' hstep

/-! ## Continuity and the reduction to `AFwdLe` -/

/-- `SecLeW` at `2 θ²` in every sector with `p + p' ≤ k` gives the parallel forward-moment bound. -/
theorem aFwdLe_iidLawW_of_secLeW {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ}
    (hθ : 0 ≤ θ) (h : ∀ p p', p + p' ≤ k → SecLeW n q w p p' T (2 * θ ^ 2)) :
    AFwdLe (iidLawW n q w T) k θ :=
  fun p p' hpk => parErrLe_iidLawW_of_Drel w hw0 hw1 T p p' hθ fun α _ _ σ hσ hpd => h p p' hpk α σ hσ hpd

/-- The law `iidLawW` only sees the values of test functions on unitaries. -/
theorem unitarySupp_iidLawW (w : Edge n → ℝ) (T : ℕ) : UnitarySupp (iidLawW n q w T) := by
  intro f g h
  unfold iidLawW
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [unitarySupp_lawAvg S f g h]

end StrongKDesign
