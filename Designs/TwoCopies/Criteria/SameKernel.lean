import Designs.TwoCopies.ConnectedBlocks.Equilibration
import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.TwoCopies.Criteria.RandomEdgeSameTypes

/-!
# Same-direction experiments on a given schedule: the bound by the expected number of classes

For two forward or two backward queries, the advantage of an experiment against the circuit of a schedule `S` is at
most `sameVal θ T ⊥` with `θ = 4q/(q + 1)²`, where `T` is `S` if the last query is `U†` or `Uᵀ` and the reversal
of `S` if it is `U` or `Ū` (`lastSched`). The order of the gates is the same as in the bound for mixed queries.

Both cases are the same statement about the sign chain. The second moment of the circuit is the measure-and-prepare
map of the kernel `P` of the schedule and that of Haar is the one of the sector kernel `Π`. The rows of `P` over one
sector overlap in total weight at least `1 - F`, where `F` is the average over the voter genealogies of the number
of classes minus one, so every row of `(Π - P)₊` sums to at most `F`. The acceptance functional of the
measure-and-prepare map of a nonnegative kernel is positive, and its value at the effect `1` is linear in one marginal
of the kernel: the row sums if the last query reads the transpose of `U`, and the `π`-weighted column sums if it
reads `U` itself. In the second case reversibility of the chain turns the column sums into row sums of the reversed
schedule. A schedule leaving a site untouched has `sameVal ≥ 1`.

## Main results

* `sum_pos_sector_sub_le`: the row sums of `(Π - P)₊` are at most `avgDir R.reverse (Fval θ · ⊥)`;
* `avgDir_Fval_eq_sameVal`: that average is `sameVal` of the gates in firing order;
* `advantage_same_le_sameVal`: the bound for a fixed schedule;
* `RandomSchedule.advantage_same_le`, `advantage_bwd_le`, `advantage_fwd_le`: the bounds for random schedules.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

open BlockEquilibration

variable {n q : ℕ}

/-- The schedule whose class process bounds a same-direction experiment with last query `Q`. -/
def lastSched (Q : Query) (S : List (Edge n)) : List (Edge n) :=
  match Q with
  | .fwd => S.reverse
  | .conj => S.reverse
  | .trans => S
  | .adj => S

/-! ## The averaged percolation value is `sameVal` -/

private theorem avgDir_linear (R : List (Gate n)) (a b : ℝ) (Φ Ψ : List (Fin n × Fin n) → ℝ) :
    avgDir R (fun D => a * Φ D + b * Ψ D) = a * avgDir R Φ + b * avgDir R Ψ := by
  induction R generalizing Φ Ψ with
  | nil => rfl
  | cons e R ih =>
    simp only [avgDir]
    rw [ih, ih]
    ring

private theorem pairS_symm (u v : Fin n) : pairS u v = pairS v u := by
  refine le_antisymm (pairS_le.2 ?_) (pairS_le.2 ?_)
  · exact Setoid.symm' _ (pairS_le.1 le_rfl)
  · exact Setoid.symm' _ (pairS_le.1 le_rfl)

/-- Averaging `Fval` over the directions of the gates gives `sameVal`. -/
theorem avgDir_Fval_eq_sameVal (th : ℝ) (S : List (Edge n)) (t : Setoid (Fin n)) :
    avgDir (S.map toGate) (fun D => Fval th D t) = sameVal th S t := by
  induction S generalizing t with
  | nil => rfl
  | cons e S ih =>
    simp only [List.map_cons, avgDir, sameVal, Fval, toGate]
    rw [avgDir_linear, avgDir_linear, ih, ih, ih, pairS_symm e.1.2 e.1.1, ih]
    ring

/-! ## The rows of the schedule kernel overlap -/

private theorem eta_bounds {r : ℝ} (hr : 1 < r) : 0 < eta r ∧ eta r < 1 := by
  refine ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).2 ?_⟩
  nlinarith [sq_pos_of_pos (sub_pos.2 hr)]

private theorem sum_ZFun (η : ℝ) (D : List (Fin n × Fin n)) (σ : Config n) :
    ∑ τ, ZFun η D σ τ = (2 : ℝ) ^ n := by
  have hchar : ∀ T : Finset (Fin n), ∑ τ : Config n, charF T τ = if T = ∅ then (2 : ℝ) ^ n else 0 := by
    intro T
    have h := fun y : Config n => indicator_expansion (fun _ => true) y
    have h1 : ∀ y : Config n, charF T (fun _ : Fin n => true) = 1 := fun _ => by simp [charF, spin]
    split_ifs with hT
    · subst hT; simp [charF]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hT
      have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
        (fun i b => if i ∈ T then spin b else 1)
      rw [Fintype.piFinset_univ] at h2
      have h3 : ∀ τ : Config n, charF T τ = ∏ i, if i ∈ T then spin (τ i) else 1 := fun τ => by
        unfold charF
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      simp_rw [h3]
      rw [← h2]
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      simp [ha, spin]
  have hz : ∀ (T : Finset (Fin n)) (τ : Config n), ∏ a ∈ T, zeta (labels D id) σ τ a =
      charF T τ * ∏ a ∈ T, ∏ x with labels D id x = a, spin (σ x) := by
    intro T τ
    unfold zeta charF
    rw [Finset.prod_mul_distrib]
  unfold ZFun
  rw [Finset.sum_comm]
  simp_rw [hz, ← Finset.mul_sum, ← Finset.sum_mul, hchar, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ ∅, ite_eq_left (Finset.mem_univ _)]
  simp [Crosses]

/-- The row sums of `(Π - P)₊`, `P` the kernel of the gate list `R`. -/
theorem sum_pos_sector_sub_le {r : ℝ} (hr : 1 < r) (hn : 2 ≤ n) (R : List (Gate n)) (σ : Config n) :
    ∑ τ, max (sectorKernel r σ τ - schedKernel r R σ τ) 0 ≤
      avgDir R.reverse (fun D => Fval (theta r) D (⊥ : Setoid (Fin n))) := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hr
  set C : Config n → ℝ := fun τ => avgDir R.reverse (fun D => Zeq (eta r) D σ τ) / (2 : ℝ) ^ n with hC
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hP : ∀ σ' τ, schedKernel r R σ' τ = avgDir R.reverse (fun D => ZFun (eta r) D σ' τ) / (2 : ℝ) ^ n := by
    intro σ' τ
    rw [← voter_identity hr, mul_div_cancel_left₀ _ h2.ne']
  have hCP : ∀ σ' τ, parity σ' = parity σ → C τ ≤ schedKernel r R σ' τ := by
    intro σ' τ h
    rw [hP]
    refine div_le_div_of_nonneg_right (avgDir_mono fun D _ => ?_) h2.le
    rw [Zeq_parity _ D h.symm]
    exact Zeq_le hη0 hη1 D σ' τ
  have hCsum : 1 - avgDir R.reverse (fun D => Fval (theta r) D (⊥ : Setoid (Fin n))) ≤ ∑ τ, C τ := by
    have hsum : ∀ (A : List (Gate n)) (Φ : Config n → List (Fin n × Fin n) → ℝ),
        ∑ τ, avgDir A (Φ τ) = avgDir A (fun D => ∑ τ, Φ τ D) := by
      intro A
      induction A with
      | nil => intro Φ; rfl
      | cons e A ih =>
        intro Φ
        simp only [avgDir]
        rw [← Finset.sum_div, Finset.sum_add_distrib, ih, ih]
    have hconst : ∀ A : List (Gate n), avgDir A (fun _ => (1 : ℝ)) = 1 := by
      intro A
      induction A with
      | nil => rfl
      | cons e A ih => simp only [avgDir, ih]; norm_num
    have h1 : 1 - avgDir R.reverse (fun D => Fval (theta r) D (⊥ : Setoid (Fin n))) =
        avgDir R.reverse (fun D => 1 - Fval (theta r) D (⊥ : Setoid (Fin n))) := by
      have := avgDir_linear R.reverse 1 (-1) (fun _ => 1) (fun D => Fval (theta r) D (⊥ : Setoid (Fin n)))
      simp only [one_mul, neg_mul, ← sub_eq_add_neg, hconst] at this
      exact this.symm
    simp only [hC]
    rw [← Finset.sum_div, hsum, le_div_iff₀ h2, h1, mul_comm,
      show ∀ c : ℝ, c * avgDir R.reverse (fun D => 1 - Fval (theta r) D (⊥ : Setoid (Fin n))) =
          avgDir R.reverse (fun D => c * (1 - Fval (theta r) D (⊥ : Setoid (Fin n)))) from fun c => by
        have := avgDir_linear R.reverse c 0 (fun D => 1 - Fval (theta r) D (⊥ : Setoid (Fin n))) (fun _ => 0)
        simpa using this.symm]
    refine avgDir_mono fun D _ => ?_
    have := Finset.sum_le_sum (s := Finset.univ) fun τ (_ : τ ∈ Finset.univ) =>
      le_Zeq hn hr (δ := Fval (theta r) D (⊥ : Setoid (Fin n))) le_rfl σ τ
    rw [← Finset.mul_sum, sum_ZFun, mul_comm] at this
    exact this
  set F := univ.filter fun y : Config n => parity y = parity σ with hF
  have hFm : ∀ y ∈ F, parity y = parity σ := fun y hy => (Finset.mem_filter.mp hy).2
  set Z := ∑ y ∈ F, piWeight r y with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun y _ => piWeight_pos hr y) ⟨σ, by simp [hF]⟩
  set lam : Config n → ℝ := fun y => piWeight r y / Z with hlam
  have hlam0 : ∀ y, 0 ≤ lam y := fun y => div_nonneg (piWeight_pos hr y).le hZpos.le
  have hlam1 : ∑ y ∈ F, lam y = 1 := by
    simp only [hlam]
    rw [← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have hmix : ∀ τ, parity σ = parity τ →
      sectorKernel r σ τ = ∑ y ∈ F, lam y * schedKernel r R y τ := by
    intro τ h
    have hst : ∑ y ∈ F, piWeight r y * schedKernel r R y τ = piWeight r τ := by
      rw [← sched_stationary hr R τ, hF, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hy
      · rfl
      · rw [sched_parity hr R (fun e => hy (e.trans h.symm)), mul_zero]
    have hs : sectorWeight r τ = piWeight r τ / Z := by
      rw [hZ, hF, h]
      rfl
    rw [sectorKernel, ite_eq_left h, hs, ← hst, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by simp only [hlam]; ring
  have hrow : ∀ y ∈ F, ∑ τ, (if parity σ = parity τ then schedKernel r R y τ - C τ else 0) ≤
      avgDir R.reverse (fun D => Fval (theta r) D (⊥ : Setoid (Fin n))) := by
    intro y hy
    have h1 : ∑ τ, schedKernel r R y τ = 1 := by
      simp_rw [hP]
      have hs : ∀ (A : List (Gate n)) (Φ : Config n → List (Fin n × Fin n) → ℝ),
          ∑ τ, avgDir A (Φ τ) = avgDir A (fun D => ∑ τ, Φ τ D) := by
        intro A
        induction A with
        | nil => intro Φ; rfl
        | cons e A ih =>
          intro Φ
          simp only [avgDir]
          rw [← Finset.sum_div, Finset.sum_add_distrib, ih, ih]
      have hc : ∀ (A : List (Gate n)) (c : ℝ), avgDir A (fun _ => c) = c := by
        intro A c
        induction A with
        | nil => rfl
        | cons e A ih => simp only [avgDir, ih]; ring
      rw [← Finset.sum_div, hs]
      simp_rw [sum_ZFun]
      rw [hc, div_self h2.ne']
    have h3 : ∑ τ, (if parity σ = parity τ then schedKernel r R y τ - C τ else 0) ≤
        ∑ τ, (schedKernel r R y τ - C τ) := by
      refine Finset.sum_le_sum fun τ _ => ?_
      split_ifs with h
      · exact le_rfl
      · have h0 : schedKernel r R y τ = 0 := sched_parity hr R (fun e => h ((hFm y hy).symm.trans e))
        have := hCP y τ (hFm y hy)
        linarith
    rw [Finset.sum_sub_distrib, h1] at h3
    linarith
  have hpt : ∀ τ, max (sectorKernel r σ τ - schedKernel r R σ τ) 0 ≤
      ∑ y ∈ F, lam y * (if parity σ = parity τ then schedKernel r R y τ - C τ else 0) := by
    intro τ
    by_cases h : parity σ = parity τ
    · simp only [ite_eq_left h]
      have e : ∑ y ∈ F, lam y * (schedKernel r R y τ - C τ) = sectorKernel r σ τ - C τ := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hlam1, one_mul, hmix τ h]
      rw [e]
      refine max_le (by linarith [hCP σ τ rfl]) ?_
      rw [← e]
      exact Finset.sum_nonneg fun y hy => mul_nonneg (hlam0 y) (sub_nonneg.2 (hCP y τ (hFm y hy)))
    · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero, sectorKernel, sched_parity hr R h, sub_zero,
        max_self, le_refl]
  refine (Finset.sum_le_sum fun τ _ => hpt τ).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun y hy => ?_).trans_eq (by rw [← Finset.sum_mul, hlam1, one_mul])
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hrow y hy) (hlam0 y)

/-! ## Reversibility -/

private theorem gate_balance {r : ℝ} (e : Gate n) (x y : Config n) :
    piWeight r x * BlockEquilibration.gateKernel r e x y = piWeight r y * BlockEquilibration.gateKernel r e y x := by
  have hne : e.flip x ≠ x := fun h => by
    have := congrFun h e.fst
    rw [flip_fst] at this
    simp at this
  by_cases h1 : y = x
  · rw [h1]
  by_cases h2 : y = e.flip x
  · have h3 : x = e.flip y := by rw [h2, BlockEquilibration.flip_flip]
    have h4 : x ≠ y := fun h => h1 h.symm
    unfold BlockEquilibration.gateKernel
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h4, ite_eq_left h3, ← h2, ← h3]
    ring
  · have h3 : x ≠ e.flip y := fun h => h2 (by rw [h, BlockEquilibration.flip_flip])
    have h4 : x ≠ y := fun h => h1 h.symm
    simp [BlockEquilibration.gateKernel, h1, h2, h3, h4]

theorem sched_balance {r : ℝ} (R : List (Gate n)) (x y : Config n) :
    piWeight r x * schedKernel r R x y = piWeight r y * schedKernel r R.reverse y x := by
  induction R generalizing x y with
  | nil =>
    by_cases h : x = y
    · rw [h]; rfl
    · simp [schedKernel, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  | cons e R ih =>
    have h1 : schedKernel r (e :: R) = BlockEquilibration.gateKernel r e * schedKernel r R := by simp [schedKernel]
    have h2 : schedKernel r (e :: R).reverse = schedKernel r R.reverse * BlockEquilibration.gateKernel r e := by
      simp [schedKernel, List.prod_append]
    rw [h1, h2, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, gate_balance]
    linear_combination BlockEquilibration.gateKernel r e z x * ih z y

theorem sector_balance {r : ℝ} (x y : Config n) :
    piWeight r x * sectorKernel r x y = piWeight r y * sectorKernel r y x := by
  unfold sectorKernel sectorWeight
  by_cases h : parity x = parity y
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
    ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

theorem sum_sectorKernel {r : ℝ} (hr : 1 < r) (σ : Config n) : ∑ τ, sectorKernel r σ τ = 1 := by
  have hpos : 0 < ∑ y : Config n with parity y = parity σ, piWeight r y :=
    Finset.sum_pos (fun y _ => piWeight_pos hr y) ⟨σ, by simp⟩
  have h : ∀ τ, sectorKernel r σ τ = if parity τ = parity σ then
      piWeight r τ / ∑ y : Config n with parity y = parity σ, piWeight r y else 0 := by
    intro τ
    unfold sectorKernel sectorWeight
    by_cases h : parity σ = parity τ
    · rw [ite_eq_left h, ite_eq_left h.symm, h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  simp_rw [h]
  rw [← Finset.sum_filter, ← Finset.sum_div, div_self hpos.ne']

private theorem sum_pi_sectorKernel {r : ℝ} (hr : 1 < r) (τ : Config n) :
    ∑ σ, piWeight r σ * sectorKernel r σ τ = piWeight r τ := by
  simp_rw [sector_balance _ τ]
  rw [← Finset.mul_sum, sum_sectorKernel hr, mul_one]

private theorem sectorKernel_nonneg {r : ℝ} (hr : 1 < r) (σ τ : Config n) : 0 ≤ sectorKernel r σ τ := by
  unfold sectorKernel sectorWeight
  split_ifs
  · exact div_nonneg (piWeight_pos hr _).le (Finset.sum_nonneg fun y _ => (piWeight_pos hr y).le)
  · exact le_rfl

/-! ## The acceptance functional of a kernel -/

/-- `mp` as a linear map in the kernel. -/
private def mpL {R : Type}
    (X : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ) :
    (Config n → Config n → ℝ) →ₗ[ℝ] Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ where
  toFun w := mp X w
  map_add' u v := by
    ext a b
    simp only [mp, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, Complex.ofReal_add, add_mul, add_smul,
      Finset.sum_add_distrib]
  map_smul' c u := by
    ext a b
    simp only [mp, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      RingHom.id_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]

section Value

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The acceptance probability of the measure-and-prepare map with kernel `w`. -/
def kernelVal (Q₁ Q₂ : Query) (x : Experiment n q α) (E : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    (Config n → Config n → ℝ) →ₗ[ℝ] ℝ where
  toFun w := (E * outMap (Nfam x.V) x.ρ Q₁.forward (kap (n := n) (q := q) Q₁ Q₂) (mpL Xchoi w)).trace.re
  map_add' u v := by simp only [map_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' c u := by
    simp only [map_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, RingHom.id_apply]

theorem kernelVal_nonneg (hq : 2 ≤ q) (Q₁ Q₂ : Query) (x : Experiment n q α)
    {E : Matrix (Reg n q × α) (Reg n q × α) ℂ} (hE : E.PosSemidef) {w : Config n → Config n → ℝ}
    (hw : ∀ σ τ, 0 ≤ w σ τ) : 0 ≤ kernelVal Q₁ Q₂ x E w :=
  re_trace_mul_nonneg hE (outMap_posSemidef (Nfam x.V) x.ρ_psd Q₁.forward (kap (n := n) (q := q) Q₁ Q₂)
    (J := mp Xchoi w) (posSemidef_measurePrepare hq w hw Xchoi_posSemidef))

theorem kernelVal_le_one (hq : 2 ≤ q) (Q₁ Q₂ : Query) (x : Experiment n q α)
    {w : Config n → Config n → ℝ} (hw : ∀ σ τ, 0 ≤ w σ τ) :
    kernelVal Q₁ Q₂ x x.E w ≤ kernelVal Q₁ Q₂ x 1 w := by
  have h := kernelVal_nonneg hq Q₁ Q₂ x x.E_le_one hw
  have e : kernelVal Q₁ Q₂ x (1 - x.E) w = kernelVal Q₁ Q₂ x 1 w - kernelVal Q₁ Q₂ x x.E w := by
    change (_ : Matrix (Reg n q × α) (Reg n q × α) ℂ).trace.re = _ - _
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    rfl
  linarith

theorem kernelVal_haar (hn : 2 ≤ n) (hq : 2 ≤ q) (Q₁ Q₂ : Query) (hQ : Q₂.forward = Q₁.forward)
    (x : Experiment n q α) :
    kernelVal Q₁ Q₂ x x.E (sectorKernel (q : ℝ)) =
      ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  have e1 : choiH (n := n) (q := q) = mpL Xchoi (sectorKernel (n := n) (q : ℝ)) := by
    unfold choiH
    rw [← haarMoment_Xchoi, haarMoment_eq (by omega) hq]
    rfl
  have eH := avg_output (haar (Reg n q)) Q₁ Q₂ hQ x
    (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val
  have := integral_re_trace_mul (haar (Reg n q)) x.E _ fun i j =>
    integrable_haar_of_continuous (continuous_output_entry Q₁ Q₂ x
      (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val i j)
  rw [eH] at this
  change _ = ∫ U : UG (Reg n q), (x.E * output Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ)).trace.re
    ∂haar (Reg n q)
  rw [this]
  change (x.E * outMap (Nfam x.V) x.ρ Q₁.forward (kap Q₁ Q₂) (mpL Xchoi (sectorKernel (q : ℝ)))).trace.re = _
  rw [← e1]
  rfl

theorem kernelVal_sched (hq : 2 ≤ q) (Q₁ Q₂ : Query) (hQ : Q₂.forward = Q₁.forward)
    (x : Experiment n q α) {L : ℕ} (S : Fin L → Edge n) (h : EveryTouched S) :
    kernelVal Q₁ Q₂ x x.E (schedKernel (q : ℝ) (toGateList S)) =
      ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L := by
  have e2 : choiS (q := q) S = mpL Xchoi (schedKernel (q : ℝ) (toGateList S)) := by
    unfold choiS
    rw [← circuitMoment_Xchoi, circuitMoment_eq hq (cover_toGateList h)]
    rfl
  have eS := avg_output (gateMeasure q L) Q₁ Q₂ hQ x (continuous_circuit (q := q) S)
  have := integral_re_trace_mul (gateMeasure q L) x.E _ fun i j =>
    integrable_gate_of_continuous (continuous_output_entry Q₁ Q₂ x (continuous_circuit S) i j)
  rw [eS] at this
  change _ = ∫ g, (x.E * output Q₁ Q₂ x (circuit S g)).trace.re ∂gateMeasure q L
  rw [this]
  change (x.E * outMap (Nfam x.V) x.ρ Q₁.forward (kap Q₁ Q₂)
    (mpL Xchoi (schedKernel (q : ℝ) (toGateList S)))).trace.re = _
  rw [← e2]
  rfl

/-- With the effect `1`, Haar is accepted with probability one. -/
private theorem kernelVal_one_sector (hn : 2 ≤ n) (hq : 2 ≤ q) (Q₁ Q₂ : Query) (hQ : Q₂.forward = Q₁.forward)
    (x : Experiment n q α) : kernelVal Q₁ Q₂ x 1 (sectorKernel (q : ℝ)) = 1 := by
  let y : Experiment n q α :=
    { x with E := 1, E_psd := Matrix.PosSemidef.one, E_le_one := by simpa using Matrix.PosSemidef.zero }
  have h : kernelVal Q₁ Q₂ x 1 (sectorKernel (q : ℝ)) =
      ∫ U, accept Q₁ Q₂ y (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) :=
    kernelVal_haar hn hq Q₁ Q₂ hQ y
  have h1 : ∀ U : UG (Reg n q), accept Q₁ Q₂ y (U : Matrix (Reg n q) (Reg n q) ℂ) = 1 := by
    intro U
    change ((1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) * output Q₁ Q₂ y _).trace.re = 1
    rw [Matrix.one_mul, output_trace Q₁ Q₂ y U.2, Complex.one_re]
  rw [h]
  simp_rw [h1]
  simp

/-! ### The value at the effect `1` depends on one marginal of the Choi matrix -/

private theorem trace_Nfam (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (c d a b c' d' a' b' : Reg n q) :
    (Nfam V ((c, d), (a, b)) * ρ * (Nfam V ((c', d'), (a', b')))ᴴ).trace =
      if a = a' then (Dm α b' b * V * Dm α c d * ρ * Dm α d' c' * Vᴴ).trace else 0 := by
  have hstar : ∀ i j : Reg n q, (Dm α i j)ᴴ = Dm α j i := by
    intro i j
    unfold Dm
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_single, star_one]
  have hmul : Dm α b' a' * Dm α a b = if a = a' then Dm α b' b else 0 := by
    unfold Dm
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    split_ifs with h
    · subst h
      rw [Matrix.single_mul_single_same, one_mul]
    · rw [Matrix.single_mul_single_of_ne (h := Ne.symm h), Matrix.zero_kronecker]
  have e : (Nfam V ((c, d), (a, b)) * ρ * (Nfam V ((c', d'), (a', b')))ᴴ).trace =
      (Dm α b' a' * Dm α a b * (V * Dm α c d * ρ * Dm α d' c' * Vᴴ)).trace := by
    simp only [Nfam, Matrix.conjTranspose_mul, hstar]
    rw [show Dm α a b * V * Dm α c d * ρ * (Dm α d' c' * (Vᴴ * Dm α b' a')) =
        (Dm α a b * (V * Dm α c d * ρ * Dm α d' c' * Vᴴ)) * Dm α b' a' by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc (Dm α b' a')]
  rw [e, hmul]
  split_ifs
  · simp only [Matrix.mul_assoc]
  · rw [Matrix.zero_mul, Matrix.trace_zero]

private theorem trace_Phi_eq_zero (V : Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (P : Matrix ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ℂ)
    (hP : ∀ c d b c' d' b', ∑ a, P ((c, d), (a, b)) ((c', d'), (a, b')) = 0) :
    (Phi (Nfam V) ρ P).trace = 0 := by
  unfold Phi
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Fintype.sum_prod_type, trace_Nfam, mul_ite,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b' _ => ?_
  rw [← Finset.sum_mul, hP, zero_mul]

private theorem block_Xchoi (r r' : Reg n q × Reg n q) :
    block (Xchoi (n := n) (q := q)) r r' = Matrix.single (dblEquiv r) (dblEquiv r') 1 := by
  ext f g
  have h : ∀ (f : W n q) (r : Reg n q × Reg n q), dblEquiv.symm f = r ↔ dblEquiv r = f := by
    intro f r
    rw [Equiv.symm_apply_eq, eq_comm]
  simp only [block, Xchoi, vecMulVec_apply, omegaVec, Pi.star_apply, Matrix.single_apply, h]
  by_cases h1 : dblEquiv r = f <;> by_cases h2 : dblEquiv r' = g <;> simp [h1, h2]

private theorem qCoeff_Xchoi (τ : Config n) (r r' : Reg n q × Reg n q) :
    qCoeff τ (block (Xchoi (n := n) (q := q)) r r') =
      Qop τ (dblEquiv r') (dblEquiv r) / (Qop (q := q) τ).trace := by
  unfold qCoeff
  rw [block_Xchoi, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]

/-- The partial trace of `Q_x` over the second copy. -/
private theorem sum_Qop_snd (x : Config n) (i i' : Reg n q) :
    ∑ y : Reg n q, Qop (q := q) x (dblEquiv (i, y)) (dblEquiv (i', y)) =
      if i = i' then (q : ℂ) ^ n * piWeight (q : ℝ) x else 0 := by
  have hsite : ∀ (b : Bool) (s s' : Fin q), ∑ c : Fin q, siteProj q b (s, c) (s', c) =
      if s = s' then ((q : ℂ) + (spin b : ℂ)) / 2 else 0 := by
    intro b s s'
    have hsw : ∀ c : Fin q, siteSwap q (s, c) (s', c) = if c = s' then (if s = s' then 1 else 0) else 0 := by
      intro c
      simp only [siteSwap, swapIdx, Matrix.of_apply]
      by_cases h1 : c = s' <;> by_cases h2 : s = s' <;> simp [h1, h2]
    simp only [siteProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
      smul_eq_mul, hsw]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mem_univ,
      ite_true]
    split_ifs <;> ring
  have h1 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin q)))
    (fun k c => siteProj q (x k) (i k, c) (i' k, c))
  rw [Fintype.piFinset_univ] at h1
  change ∑ y : Fin n → Fin q, ∏ k, siteProj q (x k) (i k, y k) (i' k, y k) = _
  rw [← h1]
  simp_rw [hsite]
  split_ifs with h
  · subst h
    simp only [ite_true]
    have e : ∀ k, ((q : ℂ) + (spin (x k) : ℂ)) / 2 =
        (q : ℂ) * (((1 + spin (x k) / (q : ℝ)) / 2 : ℝ) : ℂ) := by
      intro k
      rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hq
        exact (i k).elim0
      · have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        push_cast
        field_simp
    simp_rw [e]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, piWeight,
      Complex.ofReal_prod]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

/-- Partial trace of the Choi matrix over an output wire: it depends on the `π`-weighted column sums. -/
private theorem sum_mp_out (hq : 2 ≤ q) (w : Config n → Config n → ℝ)
    (hw : ∀ τ, ∑ σ, piWeight (q : ℝ) σ * w σ τ = 0) (o o' b i b' i' : Reg n q) :
    ∑ a, mp (Xchoi (n := n) (q := q)) w ((a, o), (b, i)) ((a, o'), (b', i')) = 0 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hsum : ∀ σ : Config n, ∑ a : Reg n q, Qop (q := q) σ (dblEquiv (a, o)) (dblEquiv (a, o')) =
      ∑ y : Reg n q, Qop (q := q) σ (dblEquiv (o, y)) (dblEquiv (o', y)) := by
    intro σ
    refine Finset.sum_congr rfl fun a _ => ?_
    change ∏ k, siteProj q (σ k) (a k, o k) (a k, o' k) = ∏ k, siteProj q (σ k) (o k, a k) (o' k, a k)
    refine Finset.prod_congr rfl fun k _ => ?_
    have hsw : siteSwap q (a k, o k) (a k, o' k) = siteSwap q (o k, a k) (o' k, a k) := by
      simp only [siteSwap, swapIdx, Matrix.of_apply]
      exact if_congr and_comm rfl rfl
    simp only [siteProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Prod.mk.injEq, hsw, and_comm]
  simp only [mp, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hsum, sum_Qop_snd]
  set c : ℂ := qCoeff τ (block (Xchoi (n := n) (q := q)) (b, i) (b', i'))
  have h0 : ∑ σ, (w σ τ : ℂ) * (piWeight (q : ℝ) σ : ℂ) = 0 := by
    have h := congrArg (fun t : ℝ => (t : ℂ)) (hw τ)
    push_cast at h
    rw [← h]
    exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
  split_ifs with ho
  · have : ∀ σ, (w σ τ : ℂ) * c * ((q : ℂ) ^ n * (piWeight (q : ℝ) σ : ℂ)) =
        (w σ τ : ℂ) * (piWeight (q : ℝ) σ : ℂ) * (c * (q : ℂ) ^ n) := fun σ => by ring
    simp_rw [this]
    rw [← Finset.sum_mul, h0, zero_mul]
  · simp

/-- Partial trace of the Choi matrix over an input wire: it depends on the row sums. -/
private theorem sum_mp_in (hq : 2 ≤ q) (w : Config n → Config n → ℝ) (hw : ∀ σ, ∑ τ, w σ τ = 0)
    (o₁ o₂ o₁' o₂' i i' : Reg n q) :
    ∑ a, mp (Xchoi (n := n) (q := q)) w ((o₁, o₂), (a, i)) ((o₁', o₂'), (a, i')) = 0 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hsum : ∀ τ : Config n, ∑ a : Reg n q,
      qCoeff τ (block (Xchoi (n := n) (q := q)) (a, i) (a, i')) =
      if i' = i then (q : ℂ) ^ n * piWeight (q : ℝ) τ / ((q : ℂ) ^ (2 * n) * piWeight (q : ℝ) τ) else 0 := by
    intro τ
    have h : ∑ a : Reg n q, Qop (q := q) τ (dblEquiv (a, i')) (dblEquiv (a, i)) =
        ∑ y : Reg n q, Qop (q := q) τ (dblEquiv (i', y)) (dblEquiv (i, y)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      change ∏ k, siteProj q (τ k) (a k, i' k) (a k, i k) = ∏ k, siteProj q (τ k) (i' k, a k) (i k, a k)
      refine Finset.prod_congr rfl fun k _ => ?_
      have hsw : siteSwap q (a k, i' k) (a k, i k) = siteSwap q (i' k, a k) (i k, a k) := by
        simp only [siteSwap, swapIdx, Matrix.of_apply]
        exact if_congr and_comm rfl rfl
      simp only [siteProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Prod.mk.injEq, hsw, and_comm]
    simp_rw [qCoeff_Xchoi]
    rw [← Finset.sum_div, h, sum_Qop_snd, Qop_trace]
    split_ifs
    · rfl
    · rw [zero_div]
  have hτ : ∀ τ : Config n, (q : ℂ) ^ n * piWeight (q : ℝ) τ / ((q : ℂ) ^ (2 * n) * piWeight (q : ℝ) τ) =
      (q : ℂ) ^ n / (q : ℂ) ^ (2 * n) := by
    intro τ
    have : (piWeight (q : ℝ) τ : ℂ) ≠ 0 := by exact_mod_cast (piWeight_pos hq' τ).ne'
    rw [mul_div_mul_right _ _ this]
  simp only [mp, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have hstep : ∀ τ : Config n, ∑ a : Reg n q, ∑ σ, (w σ τ : ℂ) *
        qCoeff τ (block (Xchoi (n := n) (q := q)) (a, i) (a, i')) *
        Qop (q := q) σ (dblEquiv (o₁, o₂)) (dblEquiv (o₁', o₂')) =
      ∑ σ, (w σ τ : ℂ) * (if i' = i then (q : ℂ) ^ n / (q : ℂ) ^ (2 * n) else 0) *
        Qop (q := q) σ (dblEquiv (o₁, o₂)) (dblEquiv (o₁', o₂')) := by
    intro τ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, hτ]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have h0 : ∑ τ, (w σ τ : ℂ) = 0 := by exact_mod_cast hw σ
  rw [← Finset.sum_mul, ← Finset.sum_mul, h0, zero_mul, zero_mul]

private theorem kernelVal_one_eq_zero (Q₁ Q₂ : Query) (x : Experiment n q α) (w : Config n → Config n → ℝ)
    (h : ∀ c d b c' d' b', ∑ a, mp (Xchoi (n := n) (q := q)) w
      (kap (n := n) (q := q) Q₁ Q₂ ((c, d), (a, b))) (kap (n := n) (q := q) Q₁ Q₂ ((c', d'), (a, b'))) = 0) :
    kernelVal Q₁ Q₂ x 1 w = 0 := by
  change ((1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) *
    Phi (Nfam x.V) x.ρ (Pm Q₁.forward (kap Q₁ Q₂) (mp Xchoi w))).trace.re = 0
  rw [Matrix.one_mul, trace_Phi_eq_zero, Complex.zero_re]
  intro c d b c' d' b'
  unfold Pm
  cases Q₁.forward
  · simp only [Bool.false_eq_true, ite_false, Matrix.map_apply, Matrix.submatrix_apply]
    rw [← star_sum, h, star_zero]
  · simp only [ite_true, Matrix.submatrix_apply]
    exact h c d b c' d' b'

/-- If the value at the effect `1` depends on a kernel only through a marginal `m` for which `Π` splits into the
pieces `Eₖ` with marginals `δₖ`, then a nonnegative kernel with marginal at most `F` has value at most `F`. -/
private theorem kernelVal_one_le_of_marginal (hn : 2 ≤ n) (hq : 2 ≤ q) (Q₁ Q₂ : Query) (hQ : Q₂.forward = Q₁.forward)
    (x : Experiment n q α) (K : Config n → Config n → ℝ) (E : Config n → Config n → Config n → ℝ)
    (hE0 : ∀ k σ τ, 0 ≤ E k σ τ) (hE : ∑ k, E k = sectorKernel (q : ℝ)) (m : Config n → ℝ) {F : ℝ}
    (hm : ∀ k, m k ≤ F) (hzero : kernelVal Q₁ Q₂ x 1 (K - ∑ k, m k • E k) = 0) :
    kernelVal Q₁ Q₂ x 1 K ≤ F := by
  have h1 : ∑ k, kernelVal Q₁ Q₂ x 1 (E k) = 1 := by
    rw [← map_sum, hE, kernelVal_one_sector hn hq Q₁ Q₂ hQ]
  rw [map_sub, sub_eq_zero, map_sum] at hzero
  rw [hzero]
  calc ∑ k, kernelVal Q₁ Q₂ x 1 (m k • E k) = ∑ k, m k * kernelVal Q₁ Q₂ x 1 (E k) :=
        Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    _ ≤ ∑ k, F * kernelVal Q₁ Q₂ x 1 (E k) := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hm k) (kernelVal_nonneg hq Q₁ Q₂ x Matrix.PosSemidef.one (hE0 k))
    _ = F := by rw [← Finset.mul_sum, h1, mul_one]

/-- A nonnegative kernel with row sums at most `F` has value at most `F` if the last query reads `Uᵀ` or `U†`. -/
theorem kernelVal_one_le_rows (hn : 2 ≤ n) (hq : 2 ≤ q) (Q₁ Q₂ : Query) (hQ : Q₂.forward = Q₁.forward)
    (hQ₂ : ∀ p : Reg n q × Reg n q, Q₂.idx p = p.swap) (x : Experiment n q α)
    (K : Config n → Config n → ℝ) {F : ℝ} (hK : ∀ σ, ∑ τ, K σ τ ≤ F) : kernelVal Q₁ Q₂ x 1 K ≤ F := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  set E : Config n → Config n → Config n → ℝ := fun k σ τ => if σ = k then sectorKernel (q : ℝ) σ τ else 0
    with hE
  set m : Config n → ℝ := fun k => ∑ τ, K k τ with hm
  have happ : ∀ σ τ, (∑ k, m k • E k) σ τ = m σ * sectorKernel (q : ℝ) σ τ := by
    intro σ τ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hE, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine kernelVal_one_le_of_marginal hn hq Q₁ Q₂ hQ x K E (fun k σ τ => ?_) ?_ m hK ?_
  · simp only [hE]
    split_ifs
    · exact sectorKernel_nonneg hq' _ _
    · exact le_rfl
  · funext σ τ
    simp only [Finset.sum_apply, hE, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · refine kernelVal_one_eq_zero Q₁ Q₂ x _ fun c d b c' d' b' => ?_
    simp only [kap, hQ₂, Prod.swap_prod_mk]
    refine sum_mp_in hq _ (fun σ => ?_) _ _ _ _ _ _
    simp only [Pi.sub_apply, happ, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sectorKernel hq', mul_one]
    exact sub_self _

/-- A nonnegative kernel with `π`-weighted column sums at most `F π` has value at most `F` if the last query reads
`U` or `Ū`. -/
theorem kernelVal_one_le_cols (hn : 2 ≤ n) (hq : 2 ≤ q) (Q₁ Q₂ : Query) (hQ : Q₂.forward = Q₁.forward)
    (hQ₂ : ∀ p : Reg n q × Reg n q, Q₂.idx p = p) (x : Experiment n q α)
    (K : Config n → Config n → ℝ) {F : ℝ}
    (hK : ∀ τ, ∑ σ, piWeight (q : ℝ) σ * K σ τ ≤ F * piWeight (q : ℝ) τ) : kernelVal Q₁ Q₂ x 1 K ≤ F := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  set E : Config n → Config n → Config n → ℝ := fun k σ τ => if τ = k then sectorKernel (q : ℝ) σ τ else 0
    with hE
  set m : Config n → ℝ := fun k => (∑ σ, piWeight (q : ℝ) σ * K σ k) / piWeight (q : ℝ) k with hm
  have happ : ∀ σ τ, (∑ k, m k • E k) σ τ = m τ * sectorKernel (q : ℝ) σ τ := by
    intro σ τ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hE, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine kernelVal_one_le_of_marginal hn hq Q₁ Q₂ hQ x K E (fun k σ τ => ?_) ?_ m
    (fun k => (div_le_iff₀ (piWeight_pos hq' k)).2 (hK k)) ?_
  · simp only [hE]
    split_ifs
    · exact sectorKernel_nonneg hq' _ _
    · exact le_rfl
  · funext σ τ
    simp only [Finset.sum_apply, hE, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · refine kernelVal_one_eq_zero Q₁ Q₂ x _ fun c d b c' d' b' => ?_
    simp only [kap, hQ₂]
    refine sum_mp_out hq _ (fun τ => ?_) _ _ _ _ _ _
    have h1 : ∀ σ, piWeight (q : ℝ) σ * (m τ * sectorKernel (q : ℝ) σ τ) =
        m τ * (piWeight (q : ℝ) σ * sectorKernel (q : ℝ) σ τ) := fun σ => by ring
    simp only [Pi.sub_apply, happ, mul_sub, Finset.sum_sub_distrib, h1]
    rw [← Finset.mul_sum, sum_pi_sectorKernel hq', hm,
      div_mul_cancel₀ _ (piWeight_pos hq' τ).ne', sub_self]

end Value

/-! ## A site that no gate touches -/

private theorem one_le_sameVal_of_untouched (hn : 2 ≤ n) {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (y : Fin n)
    (S : List (Edge n)) (hS : ∀ e ∈ S, e.1.1 ≠ y ∧ e.1.2 ≠ y) (t : Setoid (Fin n))
    (ht : ∀ z, t y z → z = y) : 1 ≤ sameVal th S t := by
  induction S generalizing t with
  | nil =>
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨z, hz⟩ := exists_ne y
    have : Nontrivial (Quotient t) :=
      ⟨⟨Quotient.mk t y, Quotient.mk t z, fun h => hz (ht z (Quotient.exact h))⟩⟩
    have h2 : 1 < numClasses t := Finite.one_lt_card
    have h3 : (2 : ℝ) ≤ numClasses t := by exact_mod_cast h2
    simp only [sameVal]
    linarith
  | cons e S ih =>
    obtain ⟨hu, hv⟩ := hS e (by simp)
    have hS' : ∀ e ∈ S, e.1.1 ≠ y ∧ e.1.2 ≠ y := fun f hf => hS f (by simp [hf])
    have hmove : ∀ u v : Fin n, u ≠ y → v ≠ y → ∀ z, moveS t u v y z → z = y := by
      intro u v hu hv z hz
      have hz' : t (relabel u v y) (relabel u v z) := hz
      rw [show relabel u v y = y from Function.update_of_ne hu.symm _ _] at hz'
      have h := ht _ hz'
      by_cases hzu : z = u
      · rw [hzu, show relabel u v u = v from Function.update_self _ _ _] at h
        exact absurd h hv
      · rwa [show relabel u v z = z from Function.update_of_ne hzu _ _] at h
    have hjoin : ∀ z, (t ⊔ pairS e.1.1 e.1.2) y z → z = y := by
      let s : Setoid (Fin n) := Setoid.ker fun z => decide (z = y)
      have hle : t ⊔ pairS e.1.1 e.1.2 ≤ s := by
        refine sup_le (fun a b hab => ?_) (pairS_le.2 ?_)
        · change decide (a = y) = decide (b = y)
          refine decide_eq_decide.2 ⟨fun h => ht b (h ▸ hab), fun h => ht a (h ▸ Setoid.symm' _ hab)⟩
        · change decide (e.1.1 = y) = decide (e.1.2 = y)
          simp [hu, hv]
      intro z hz
      have h : decide (y = y) = decide (z = y) := hle hz
      simpa using h
    have a := ih hS' _ hjoin
    have b := ih hS' _ (hmove _ _ hu hv)
    have c := ih hS' _ (hmove _ _ hv hu)
    simp only [sameVal]
    nlinarith

/-! ## The bound for a schedule -/

/-- The gate list of the circuit `S` in the order of `BlockEquilibration`. -/
theorem toGateList_get (S : List (Edge n)) : toGateList S.get = (S.map toGate).reverse := by
  unfold toGateList
  congr 1
  exact List.ext_getElem (by simp) (by simp)

/-- **Same directions, fixed schedule.** The advantage is at most the expected number of classes minus one, the
gates taken in the order of `lastSched Q₂ S`. -/
theorem advantage_same_le_sameVal [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Edge n)) (Q₁ Q₂ : Query)
    (hQ : Q₁.forward = Q₂.forward) {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    advantage S.get Q₁ Q₂ x ≤ sameVal (4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2) (lastSched Q₂ S) ⊥ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  set th : ℝ := 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 with hth
  have hth0 : 0 ≤ th := by positivity
  have hth1 : th ≤ 1 := by
    rw [hth, div_le_one (by positivity)]
    nlinarith [sq_nonneg ((q : ℝ) - 1)]
  have htheta : theta (q : ℝ) = th := rfl
  by_cases hS : EveryTouched S.get
  swap
  · have hy : ∃ y : Fin n, ∀ e ∈ S, e.1.1 ≠ y ∧ e.1.2 ≠ y := by
      unfold EveryTouched at hS
      push Not at hS
      obtain ⟨y, hy⟩ := hS
      refine ⟨y, fun e he => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
      exact hy i
    obtain ⟨y, hy⟩ := hy
    have hy' : ∀ e ∈ lastSched Q₂ S, e.1.1 ≠ y ∧ e.1.2 ≠ y := by
      intro e he
      refine hy e ?_
      cases Q₂ <;> simpa [lastSched] using he
    refine le_trans ?_ (one_le_sameVal_of_untouched hn hth0 hth1 y _ hy' ⊥ fun z h => Eq.symm h)
    obtain ⟨a0, a1⟩ := integral_accept_circuit_mem (q := q) Q₁ Q₂ x S.get
    obtain ⟨b0, b1⟩ := integral_accept_haar_mem (n := n) (q := q) Q₁ Q₂ x
    unfold advantage
    rw [abs_le]
    constructor <;> linarith
  set P : Config n → Config n → ℝ := schedKernel (q : ℝ) (toGateList S.get) with hP
  set Qk : Config n → Config n → ℝ := sectorKernel (n := n) (q : ℝ) with hQk
  set K : Config n → Config n → ℝ := fun σ τ => max (Qk σ τ - P σ τ) 0 with hK
  have hK0 : ∀ σ τ, 0 ≤ K σ τ := fun σ τ => le_max_right _ _
  have hF : ∀ T : List (Edge n),
      avgDir ((T.map toGate).reverse).reverse (fun D => Fval (theta (q : ℝ)) D (⊥ : Setoid (Fin n))) =
        sameVal th T ⊥ := by
    intro T
    rw [List.reverse_reverse, htheta, avgDir_Fval_eq_sameVal]
  have hbound : ∀ y : Experiment n q α, kernelVal Q₁ Q₂ y 1 K ≤ sameVal th (lastSched Q₂ S) ⊥ := by
    intro y
    have rows : (∀ p : Reg n q × Reg n q, Q₂.idx p = p.swap) → lastSched Q₂ S = S →
        kernelVal Q₁ Q₂ y 1 K ≤ sameVal th (lastSched Q₂ S) ⊥ := by
      intro h1 h2
      rw [h2]
      refine kernelVal_one_le_rows hn hq Q₁ Q₂ hQ.symm h1 y K fun σ => ?_
      rw [← hF]
      have := sum_pos_sector_sub_le hq' hn ((S.map toGate).reverse) σ
      rw [← toGateList_get] at this ⊢
      exact this
    have cols : (∀ p : Reg n q × Reg n q, Q₂.idx p = p) → lastSched Q₂ S = S.reverse →
        kernelVal Q₁ Q₂ y 1 K ≤ sameVal th (lastSched Q₂ S) ⊥ := by
      intro h1 h2
      rw [h2]
      refine kernelVal_one_le_cols hn hq Q₁ Q₂ hQ.symm h1 y K fun τ => ?_
      have hR : toGateList S.get = ((S.reverse.map toGate).reverse).reverse := by
        rw [toGateList_get, List.reverse_reverse, List.map_reverse]
      have hbal : ∀ σ, piWeight (q : ℝ) σ * K σ τ =
          piWeight (q : ℝ) τ * max (Qk τ σ - schedKernel (q : ℝ) ((S.reverse.map toGate).reverse) τ σ) 0 := by
        intro σ
        simp only [hK]
        rw [mul_max_of_nonneg _ _ (piWeight_pos hq' σ).le, mul_max_of_nonneg _ _ (piWeight_pos hq' τ).le,
          mul_zero, mul_zero, mul_sub, mul_sub, hP, hR, hQk, sector_balance σ τ,
          sched_balance ((S.reverse.map toGate).reverse).reverse σ τ, List.reverse_reverse]
      simp_rw [hbal]
      rw [← Finset.mul_sum, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (piWeight_pos hq' τ).le
      rw [← hF]
      exact sum_pos_sector_sub_le hq' hn _ τ
    cases Q₂
    · exact cols (fun _ => rfl) rfl
    · exact rows (fun _ => rfl) rfl
    · exact rows (fun _ => rfl) rfl
    · exact cols (fun _ => rfl) rfl
  have hupper : ∀ y : Experiment n q α, kernelVal Q₁ Q₂ y y.E Qk - kernelVal Q₁ Q₂ y y.E P ≤
      sameVal th (lastSched Q₂ S) ⊥ := by
    intro y
    have h1 := kernelVal_nonneg hq Q₁ Q₂ y y.E_psd (w := P + K - Qk) fun σ τ => by
      have := le_max_left (Qk σ τ - P σ τ) 0
      simp only [Pi.sub_apply, Pi.add_apply, hK]
      linarith
    rw [map_sub, map_add] at h1
    have h2 := (kernelVal_le_one hq Q₁ Q₂ y hK0).trans (hbound y)
    linarith
  have h1 := hupper x
  have h2 := hupper x.compl
  rw [kernelVal_haar hn hq Q₁ Q₂ hQ.symm, kernelVal_sched hq Q₁ Q₂ hQ.symm _ _ hS] at h1 h2
  rw [integral_accept_compl_haar, integral_accept_compl_circuit] at h2
  unfold advantage
  rw [abs_le]
  constructor <;> linarith

/-! ## Random schedules -/

namespace RandomSchedule

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Same directions, random schedule.** -/
theorem advantage_same_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n) (Q₁ Q₂ : Query)
    (hQ : Q₁.forward = Q₂.forward) (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x ≤
      X.mean fun S => sameVal (4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2) (lastSched Q₂ S) ⊥ := by
  have hH : ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) =
      X.mean fun _ => ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) :=
    (X.mean_const _).symm
  unfold RandomSchedule.advantage
  rw [hH, ← mean_sub]
  unfold mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (X.prob_nonneg ω)]
  exact mul_le_mul_of_nonneg_left (advantage_same_le_sameVal hq hn (X.sched ω) Q₁ Q₂ hQ x) (X.prob_nonneg ω)

/-- Two backward queries, the last one `U†`, or two forward queries, the last one `Uᵀ`. -/
theorem advantage_bwd_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n) (Q₁ Q₂ : Query)
    (hQ : Q₁.forward = Q₂.forward) (h : Q₂ = .adj ∨ Q₂ = .trans) (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x ≤ X.mean fun S => sameVal (4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2) S ⊥ := by
  refine (X.advantage_same_le hq hn Q₁ Q₂ hQ x).trans_eq ?_
  rcases h with rfl | rfl <;> rfl

/-- The last query is `U` or `Ū`: the bound holds for the reversed schedule. -/
theorem advantage_fwd_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n) (Q₁ Q₂ : Query)
    (hQ : Q₁.forward = Q₂.forward) (h : Q₂ = .fwd ∨ Q₂ = .conj) (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x ≤ X.rev.mean fun S => sameVal (4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2) S ⊥ := by
  refine (X.advantage_same_le hq hn Q₁ Q₂ hQ x).trans_eq ?_
  rw [mean_rev]
  rcases h with rfl | rfl <;> rfl

end RandomSchedule

end StrongDesign
