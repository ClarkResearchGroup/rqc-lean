import StrongKDesign.RandomEdge.AllToAllAnnealedStatement
import StrongKDesign.Middle.Iso
import StrongKDesign.Middle.Pinch

/-!
# The averaged channel of i.i.d. uniformly random gates

Notation of `StrongKDesign/Middle/LawCE.lean`. One gate on a uniformly random ordered pair of distinct sites acts on
the parallel register as the average `Φ = Σ_e w_e E_e` of the gate twirls (`w_e = unifW n e = 1/(n(n − 1))`), and
`T` i.i.d. gates as `Φ^T` (`annChan`). All per-gate and per-list facts of `LawCE.lean`, `Iso.lean` and `Pinch.lean`
pass to `Φ^T` by linearity.

## Main definitions

* `avgGateCE p p' α`: `Φ = Σ_e w_e E_e`;
* `annChan p p' α T`: `Φ^T`;
* `IidLevel n q`: the one-step recursion of the i.i.d. framework (a proposition, proved in a track).

## Main results

* `sum_unifW`, `unifW_nonneg`; `annChan_zero`, `annChan_succ`, `annChan_succ'`, `annChan_add`;
* `haarCE_avgGateCE`, `haarCE_annChan`, `annChan_haarCE`, `avgGateCE_one`, `trace_annChan`, `posSemidef_annChan`,
  `posDef_annChan`, `mem_stateSet_annChan`;
* `annChan_eq_sum`: `Φ^T = Σ_S w(S) chanList S`; `iidLaw_parProb`: the outcome probabilities under `iidLaw`;
* `Drel_haarCE_annChan_le`: `D(Φ^T ρ‖E Φ^T ρ) ≤ D(ρ‖E ρ)`;
* `polarIso_annChan`, `rangeProj_mul_annChan`, `annChan_mul_rangeProj`, `pinch_annChan`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

private theorem chan_card_edge (n : ℕ) : Fintype.card (Edge n) = n * (n - 1) := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2)) = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag]
  rw [this, Finset.offDiag_card]
  simp [Nat.mul_sub]

theorem sum_unifW (hn : 2 ≤ n) : ∑ e : Edge n, unifW n e = 1 := by
  unfold unifW
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [Finset.sum_const, Finset.card_univ, chan_card_edge, nsmul_eq_mul]
  have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * (n - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  rw [this]
  field_simp

theorem unifW_nonneg (e : Edge n) : 0 ≤ unifW n e := by
  unfold unifW
  rcases Nat.lt_or_ge n 1 with h | h
  · have : (n : ℝ) = 0 := by exact_mod_cast (by omega : n = 0)
    simp [this]
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    have : 0 ≤ (n : ℝ) * (n - 1) := mul_nonneg (by linarith) (by linarith)
    positivity

section Chan

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The averaged one-gate channel `Φ = Σ_e w_e E_e` of a uniformly random ordered pair. -/
def avgGateCE : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  ∑ e : Edge n, ((unifW n e : ℝ) : ℂ) • gateCE p p' α e

/-- The averaged channel of `T` i.i.d. uniformly random gates: `Φ^T`. -/
def annChan (T : ℕ) : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  avgGateCE p p' α ^ T

private theorem chan_avgGateCE_apply (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    avgGateCE p p' α X = ∑ e : Edge n, ((unifW n e : ℝ) : ℂ) • gateCE p p' α e X := by
  simp [avgGateCE, LinearMap.sum_apply]

theorem annChan_zero (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : annChan p p' α 0 X = X := by
  simp [annChan]

theorem annChan_succ (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChan p p' α (T + 1) X = avgGateCE p p' α (annChan p p' α T X) := by
  rw [annChan, pow_succ', Module.End.mul_apply, annChan]

theorem annChan_succ' (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChan p p' α (T + 1) X = annChan p p' α T (avgGateCE p p' α X) := by
  rw [annChan, pow_succ, Module.End.mul_apply, annChan]

theorem annChan_add (a b : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChan p p' α (a + b) X = annChan p p' α b (annChan p p' α a X) := by
  rw [annChan, add_comm, pow_add, Module.End.mul_apply, annChan, annChan]

theorem haarCE_avgGateCE (hn : 2 ≤ n) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (avgGateCE p p' α X) = haarCE p p' α X := by
  rw [chan_avgGateCE_apply, map_sum]
  simp only [LinearMap.map_smul, haarCE_gateCE]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_unifW hn, Complex.ofReal_one, one_smul]

theorem haarCE_annChan (hn : 2 ≤ n) (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (annChan p p' α T X) = haarCE p p' α X := by
  induction T with
  | zero => rw [annChan_zero]
  | succ T ih => rw [annChan_succ, haarCE_avgGateCE p p' α hn, ih]

private theorem chan_avgGateCE_haarCE (hn : 2 ≤ n) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    avgGateCE p p' α (haarCE p p' α X) = haarCE p p' α X := by
  rw [chan_avgGateCE_apply]
  simp only [gateCE_haarCE]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_unifW hn, Complex.ofReal_one, one_smul]

theorem annChan_haarCE (hn : 2 ≤ n) (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChan p p' α T (haarCE p p' α X) = haarCE p p' α X := by
  induction T with
  | zero => rw [annChan_zero]
  | succ T ih => rw [annChan_succ, ih, chan_avgGateCE_haarCE p p' α hn]

theorem avgGateCE_one (hn : 2 ≤ n) : avgGateCE (n := n) (q := q) p p' α 1 = 1 := by
  rw [chan_avgGateCE_apply]
  simp only [(isCondExp_gateCE _ _ _ _).map_one]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_unifW hn, Complex.ofReal_one, one_smul]

private theorem chan_annChan_one (hn : 2 ≤ n) (T : ℕ) : annChan (n := n) (q := q) p p' α T 1 = 1 := by
  induction T with
  | zero => rw [annChan_zero]
  | succ T ih => rw [annChan_succ, ih, avgGateCE_one p p' α hn]

private theorem chan_trace_avgGateCE (hn : 2 ≤ n) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (avgGateCE p p' α X).trace = X.trace := by
  rw [chan_avgGateCE_apply, Matrix.trace_sum]
  simp only [Matrix.trace_smul, (isCondExp_gateCE _ _ _ _).trace]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_unifW hn, Complex.ofReal_one, one_smul]

theorem trace_annChan (hn : 2 ≤ n) (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (annChan p p' α T X).trace = X.trace := by
  induction T with
  | zero => rw [annChan_zero]
  | succ T ih => rw [annChan_succ, chan_trace_avgGateCE p p' α hn, ih]

private theorem chan_posSemidef_avgGateCE {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : X.PosSemidef) : (avgGateCE p p' α X).PosSemidef := by
  rw [chan_avgGateCE_apply]
  refine Finset.sum_induction _ (fun M : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) PosSemidef.zero ?_
  intro e _
  exact ((isCondExp_gateCE p p' α e).posSemidef _ hX).smul (Complex.zero_le_real.mpr (unifW_nonneg e))

theorem posSemidef_annChan (T : ℕ) {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : X.PosSemidef) : (annChan p p' α T X).PosSemidef := by
  induction T with
  | zero => rw [annChan_zero]; exact hX
  | succ T ih => rw [annChan_succ]; exact chan_posSemidef_avgGateCE p p' α ih

theorem posDef_annChan (hn : 2 ≤ n) (T : ℕ) {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : X.PosDef) : (annChan p p' α T X).PosDef :=
  Rqc.posDef_map_of_unital (annChan p p' α T) (fun _ hY => posSemidef_annChan p p' α T hY)
    (chan_annChan_one p p' α hn T) hX

theorem mem_stateSet_annChan (hn : 2 ≤ n) (T : ℕ) {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : X ∈ Rqc.stateSet (PReg n q p p' × α)) :
    annChan p p' α T X ∈ Rqc.stateSet (PReg n q p p' × α) :=
  ⟨posSemidef_annChan p p' α T hX.1, by rw [trace_annChan p p' α hn]; exact hX.2⟩

private theorem chan_schedWeight_cons {T : ℕ} (e : Edge n) (S : Fin T → Edge n) :
    schedWeight (unifW n) (Fin.cons e S : Fin (T + 1) → Edge n) = unifW n e * schedWeight (unifW n) S := by
  unfold schedWeight
  rw [Fin.prod_univ_succ]
  simp

/-- `Φ^T` is the average of the schedule channels over the i.i.d. law. -/
theorem annChan_eq_sum (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChan p p' α T X =
      ∑ S : Fin T → Edge n, ((schedWeight (unifW n) S : ℝ) : ℂ) • chanList p p' α (List.ofFn S) X := by
  induction T generalizing X with
  | zero => simp [annChan_zero, schedWeight]
  | succ T ih =>
    rw [annChan_succ', ih, ← (Fin.consEquiv fun _ : Fin (T + 1) => Edge n).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, chan_schedWeight_cons, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ, chanList_cons, chan_avgGateCE_apply, map_sum, LinearMap.map_smul, Finset.smul_sum,
      smul_smul, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ => ?_
    rw [mul_comm]

variable {α} {Ω : Type*} [Fintype Ω]

/-- The outcome probabilities of a parallel test under the i.i.d. law: `re tr(M_o · Φ^T ρ)`. -/
theorem iidLaw_parProb (T : ℕ) (t : ParTest n q p p' α Ω) (o : Ω) :
    iidLaw n q T (fun U => parProb t U o) = (t.M o * annChan p p' α T t.ρ).trace.re := by
  unfold iidLaw
  rw [annChan_eq_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [lawAvg_parProb, circChan_eq_chanList, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

variable (α)

/-- Data processing along the averaged channel: `D(Φ^T ρ‖E Φ^T ρ) ≤ D(ρ‖E ρ)`. -/
theorem Drel_haarCE_annChan_le (hn : 2 ≤ n) (T : ℕ) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (annChan p p' α T ρ) (haarCE p p' α (annChan p p' α T ρ)) ≤ Rqc.Drel ρ (haarCE p p' α ρ) := by
  have h : haarCE p p' α (annChan p p' α T ρ) = annChan p p' α T (haarCE p p' α ρ) := by
    rw [haarCE_annChan p p' α hn, annChan_haarCE p p' α hn]
  have _ := htr
  rw [h]
  exact Rqc.Drel_map_le_of_unital (annChan p p' α T) (fun _ hY => posSemidef_annChan p p' α T hY)
    (trace_annChan p p' α hn T) (chan_annChan_one p p' α hn T) hρ ((isCondExp_haarCE p p' α).posDef hρ)

end Chan

/-- The one-step recursion of the i.i.d. framework (`ANNEALED_CHECK` routeB, `sErrLe_level_iid`): the forward
case uses `V = v₁` gates then `A = a` gates, the adjoint case `B = b` gates then `V = v₂` gates. -/
def IidLevel (n q : ℕ) : Prop :=
  2 ≤ n → ∀ (k : ℕ), 1 ≤ k → ∀ (δ η : ℝ) (a v₁ b v₂ : ℕ), v₁ + a = b + v₂ →
    SErrLe (iidLaw n q a) (k - 1) δ → AFwdLe (iidLaw n q v₁) k η →
    SErrLe (iidLaw n q b) (k - 1) δ → AFwdLe (iidLaw n q v₂) k η →
    SErrLe (iidLaw n q (v₁ + a)) k (η + 2 * δ + 4 * Real.sqrt (2 * δ))

/-! ## Transport along intertwiners and pinchings -/

section Transport

variable {p p' r r' : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {A : Matrix (PReg n q p p' × α) (PReg n q r r' × β) ℂ}

private theorem chan_polarIso_avgGateCE (hA : IsSectorIntertwiner p p' r r' α β A)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.polarIso A * avgGateCE p p' α X * (Rqc.polarIso A)ᴴ =
      avgGateCE r r' β (Rqc.polarIso A * X * (Rqc.polarIso A)ᴴ) := by
  rw [chan_avgGateCE_apply, chan_avgGateCE_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, polarIso_gateCE hA]

theorem polarIso_annChan (hA : IsSectorIntertwiner p p' r r' α β A) (T : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.polarIso A * annChan p p' α T X * (Rqc.polarIso A)ᴴ =
      annChan r r' β T (Rqc.polarIso A * X * (Rqc.polarIso A)ᴴ) := by
  induction T generalizing X with
  | zero => rw [annChan_zero, annChan_zero]
  | succ T ih => rw [annChan_succ', annChan_succ', ih, chan_polarIso_avgGateCE hA]

theorem rangeProj_mul_annChan (hA : IsSectorIntertwiner p p' r r' α β A) (T : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.rangeProj A * annChan p p' α T X = annChan p p' α T (Rqc.rangeProj A * X) := by
  induction T generalizing X with
  | zero => rw [annChan_zero, annChan_zero]
  | succ T ih =>
    rw [annChan_succ', annChan_succ', ih, chan_avgGateCE_apply, chan_avgGateCE_apply, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_smul, rangeProj_mul_gateCE hA]

theorem annChan_mul_rangeProj (hA : IsSectorIntertwiner p p' r r' α β A) (T : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChan p p' α T X * Rqc.rangeProj A = annChan p p' α T (X * Rqc.rangeProj A) := by
  induction T generalizing X with
  | zero => rw [annChan_zero, annChan_zero]
  | succ T ih =>
    rw [annChan_succ', annChan_succ', ih, chan_avgGateCE_apply, chan_avgGateCE_apply, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.smul_mul, gateCE_mul_rangeProj hA]

end Transport

section Pinch

variable {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

theorem pinch_annChan {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hP : Rqc.InRepCommutant (parRepA p p' α) P) (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.pinch P (annChan p p' α T X) = annChan p p' α T (Rqc.pinch P X) := by
  induction T generalizing X with
  | zero => rw [annChan_zero, annChan_zero]
  | succ T ih =>
    rw [annChan_succ', annChan_succ', ih, chan_avgGateCE_apply, chan_avgGateCE_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [LinearMap.map_smul, pinch_gateCE hP]

end Pinch

end StrongKDesign
