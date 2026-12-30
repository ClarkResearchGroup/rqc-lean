import Designs.LowerBounds.StrongRelativeOrder.Proof
import Misc.Designs.Sharpenings.SlowestGraphConstants.PairsGate

/-!
# The test for random pairs of qubits

The test is the sum over the sites `y` of the `K`-th power of the weight of `U† P U` at `y`, where `P` is a Pauli operator
at one site. It is a sum of squared linear forms in `U^{⊗K} ⊗ Ū^{⊗K}`, so strong relative error for `2 K` queries controls
its mean.

## Main results

* `pow_le_integral_blochSum`: after `T` gates on random pairs the mean is at least `(1 - (2/n)(1 - 2 gateFloor K))^T`.
* `integral_haar_blochSum_le`: under Haar the mean is at most `C n / 4^(n K)`.
* `integral_blochSum_le_of_design`: strong relative error compares the two.

## Proof

* **Random pairs.** In `U† P U` the first gate is the outermost one. For fixed later gates a gate on the sites `y`, `z`
  replaces `s_y + s_z`, where `s_y` is the `K`-th power of the weight at `y`, by at least `2 gateFloor K (s_y + s_z)` in the
  mean, and it does not change the other terms. A site is touched with probability `2/n`.
* **Haar.** A Pauli operator at one site has the form `c J₁ J₀† + c' J₀ J₁†` for two isometries with orthogonal ranges
  (`siteOp_weyl_form`). A unitary `W` on the range of `J₁` turns `tr (A† U† P U)` into a sum of two terms of the form
  `tr (W M)`, up to complex conjugation, where `M` is a contraction that does not depend on `W`. The moments over `W` are
  bounded by `StrongRelativeOrder.integral_norm_trace_mul_pow_le`.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign StrongDesign.MixedLower RelativeMixed
open ApproxDesign (IsStrongRelativeDesign randomEdgeLaw)

variable {n : ℕ}

/-- The sum over the sites of the `K`-th power of the weight of `U† P_s U` at the site. -/
def blochSum (K : ℕ) (s : PString n 2) (U : Matrix (Reg n 2) (Reg n 2) ℂ) : ℝ :=
  ∑ y, blochSq y (Uᴴ * pauli s * U) ^ K

namespace PairsTest

open StrongRelativeOrder

/-! ## The weight at a site -/

theorem blochSq_nonneg (y : Fin n) (O : Matrix (Reg n 2) (Reg n 2) ℂ) : 0 ≤ blochSq y O :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pc_smul (ζ : ℂ) (O : Matrix (Reg n 2) (Reg n 2) ℂ) (a : PString n 2) : pc (ζ • O) a = ζ * pc O a := by
  unfold pc
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  exact mul_left_comm _ _ _

theorem blochSq_smul {ζ : ℂ} (hζ : ‖ζ‖ = 1) (y : Fin n) (O : Matrix (Reg n 2) (Reg n 2) ℂ) :
    blochSq y (ζ • O) = blochSq y O := by
  unfold blochSq
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pc_smul, norm_mul, hζ, one_mul]

theorem continuous_pc (a : PString n 2) : Continuous fun O : Matrix (Reg n 2) (Reg n 2) ℂ => pc O a := by
  have h : Continuous fun O : Matrix (Reg n 2) (Reg n 2) ℂ => O := continuous_id
  unfold pc
  exact continuous_const.mul (continuous_const.matrix_mul h).matrix_trace

theorem continuous_blochSq (y : Fin n) : Continuous fun O : Matrix (Reg n 2) (Reg n 2) ℂ => blochSq y O := by
  unfold blochSq
  exact continuous_finsetSum _ fun a _ => (continuous_pc a).norm.pow 2

theorem continuous_conj {G : Type*} [TopologicalSpace G] {f : G → Matrix (Reg n 2) (Reg n 2) ℂ} (hf : Continuous f)
    (P : Matrix (Reg n 2) (Reg n 2) ℂ) : Continuous fun g => (f g)ᴴ * P * f g :=
  (hf.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hf

/-- The sum over the sites of the `K`-th power of the weight at the site. -/
def siteSum (K : ℕ) (O : Matrix (Reg n 2) (Reg n 2) ℂ) : ℝ := ∑ y, blochSq y O ^ K

theorem continuous_siteSum (K : ℕ) : Continuous fun O : Matrix (Reg n 2) (Reg n 2) ℂ => siteSum K O := by
  unfold siteSum
  exact continuous_finsetSum _ fun y _ => (continuous_blochSq y).pow K

theorem blochSum_eq_siteSum {ζ : ℂ} (hζ : ‖ζ‖ = 1) (K : ℕ) (s : PString n 2) (U : Matrix (Reg n 2) (Reg n 2) ℂ) :
    blochSum K s U = siteSum K (Uᴴ * (ζ • pauli s) * U) := by
  unfold blochSum siteSum
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, blochSq_smul hζ]

theorem continuous_blochSum (K : ℕ) (s : PString n 2) :
    Continuous fun U : Matrix (Reg n 2) (Reg n 2) ℂ => blochSum K s U := by
  have h : Continuous fun U : Matrix (Reg n 2) (Reg n 2) ℂ => U := continuous_id
  unfold blochSum
  exact continuous_finsetSum _ fun y _ => ((continuous_blochSq y).comp (continuous_conj h (pauli s))).pow K

/-! ## One gate -/

/-- The lower bound for the mean after a gate on the edge `e`. -/
def afterGate (K : ℕ) (e : Edge n) (O : Matrix (Reg n 2) (Reg n 2) ℂ) : ℝ :=
  siteSum K O - (1 - 2 * gateFloor K) * (blochSq e.1.1 O ^ K + blochSq e.1.2 O ^ K)

theorem continuous_afterGate (K : ℕ) (e : Edge n) :
    Continuous fun O : Matrix (Reg n 2) (Reg n 2) ℂ => afterGate K e O := by
  unfold afterGate
  exact (continuous_siteSum K).sub
    (continuous_const.mul (((continuous_blochSq e.1.1).pow K).add ((continuous_blochSq e.1.2).pow K)))

theorem afterGate_le {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) (e : Edge n) {O : Matrix (Reg n 2) (Reg n 2) ℂ}
    (hO : O.IsHermitian) :
    afterGate K e O ≤ ∫ u : UG (Fin 2 × Fin 2),
      siteSum K ((embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ * O *
        embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ∂haar (Fin 2 × Fin 2) := by
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℝ, F = fun y => ∫ u : UG (Fin 2 × Fin 2),
      blochSq y ((embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ * O *
        embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ^ K ∂haar (Fin 2 × Fin 2) := ⟨_, rfl⟩
  have hc : ∀ y : Fin n, Continuous fun u : UG (Fin 2 × Fin 2) =>
      blochSq y ((embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ * O *
        embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ^ K := fun y =>
    ((continuous_blochSq y).comp (continuous_conj (continuous_embedGate_ug e) O)).pow K
  have hsum : ∫ u : UG (Fin 2 × Fin 2),
      siteSum K ((embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ * O *
        embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ∂haar (Fin 2 × Fin 2) = ∑ y, F y := by
    rw [hF]
    unfold siteSum
    exact integral_finsetSum _ fun y _ => integrable_haar_of_continuous (hc y)
  obtain ⟨h1, h2⟩ := blochSq_gate_le hK hK' e hO
  have h1' : gateFloor K * (blochSq e.1.1 O ^ K + blochSq e.1.2 O ^ K) ≤ F e.1.1 := by
    rw [hF]
    exact h1
  have h2' : gateFloor K * (blochSq e.1.1 O ^ K + blochSq e.1.2 O ^ K) ≤ F e.1.2 := by
    rw [hF]
    exact h2
  have h3' : ∀ y, y ≠ e.1.1 → y ≠ e.1.2 → F y = blochSq y O ^ K := by
    intro y ha hb
    rw [hF]
    simp only [blochSq_gate_of_ne e ha hb O, integral_const, probReal_univ, one_smul]
  obtain ⟨A, hA⟩ : ∃ A, A = gateFloor K * (blochSq e.1.1 O ^ K + blochSq e.1.2 O ^ K) := ⟨_, rfl⟩
  rw [← hA] at h1' h2'
  have key : ∀ y, blochSq y O ^ K + ((if y = e.1.1 then A - blochSq e.1.1 O ^ K else 0) +
      (if y = e.1.2 then A - blochSq e.1.2 O ^ K else 0)) ≤ F y := by
    intro y
    by_cases ha : y = e.1.1
    · have hb : ¬ y = e.1.2 := fun hb => e.2 (ha.symm.trans hb)
      have i1 : (if y = e.1.1 then A - blochSq e.1.1 O ^ K else 0) = A - blochSq e.1.1 O ^ K := ite_eq_left ha
      have i2 : (if y = e.1.2 then A - blochSq e.1.2 O ^ K else 0) = 0 := ite_eq_right hb
      rw [i1, i2, ha]
      linarith only [h1']
    · have i1 : (if y = e.1.1 then A - blochSq e.1.1 O ^ K else 0) = 0 := ite_eq_right ha
      by_cases hb : y = e.1.2
      · have i2 : (if y = e.1.2 then A - blochSq e.1.2 O ^ K else 0) = A - blochSq e.1.2 O ^ K := ite_eq_left hb
        rw [i1, i2, hb]
        linarith only [h2']
      · have i2 : (if y = e.1.2 then A - blochSq e.1.2 O ^ K else 0) = 0 := ite_eq_right hb
        rw [i1, i2, h3' y ha hb]
        linarith only
  rw [hsum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun y _ => key y)
  unfold afterGate siteSum
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hA]
  ring

/-! ## A random pair -/

theorem sum_edges (f : Fin n → ℝ) : ∑ e : Edge n, (f e.1.1 + f e.1.2) = 2 * ((n : ℝ) - 1) * ∑ y, f y := by
  have h1 : ∑ e : Edge n, (f e.1.1 + f e.1.2) =
      ∑ x : Fin n × Fin n, if x.1 ≠ x.2 then f x.1 + f x.2 else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun x : Fin n × Fin n => x.1 ≠ x.2) (by simp)
      (fun x : Fin n × Fin n => f x.1 + f x.2), Finset.sum_filter]
  have h2 : ∀ i j : Fin n, (if i ≠ j then f i + f j else 0) = (f i + f j) - if i = j then f i + f j else 0 := by
    intro i j
    by_cases h : i = j <;> simp [h]
  have h3 : ∀ i : Fin n, ∑ j, (if i ≠ j then f i + f j else 0) = ((n : ℝ) - 2) * f i + ∑ j, f j := by
    intro i
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun i _ => h3 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The mean of the lower bound over the uniformly random pairs. -/
theorem sum_unifW_afterGate (hn : 2 ≤ n) (K : ℕ) (O : Matrix (Reg n 2) (Reg n 2) ℂ) :
    ∑ e : Edge n, unifW n e * afterGate K e O = (1 - 2 / (n : ℝ) * (1 - 2 * gateFloor K)) * siteSum K O := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := (by linarith only [hnR] : (0 : ℝ) < n).ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := (by linarith only [hnR] : (0 : ℝ) < (n : ℝ) - 1).ne'
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - 2 * gateFloor K := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = siteSum K O := ⟨_, rfl⟩
  have h1 : ∀ e : Edge n, unifW n e * afterGate K e O =
      unifW n e * S - 1 / ((n : ℝ) * (n - 1)) * d * (blochSq e.1.1 O ^ K + blochSq e.1.2 O ^ K) := by
    intro e
    have hu : unifW n e = 1 / ((n : ℝ) * (n - 1)) := rfl
    rw [hu, hS, hd]
    unfold afterGate
    ring
  have h2 : ∑ e : Edge n, (blochSq e.1.1 O ^ K + blochSq e.1.2 O ^ K) = 2 * ((n : ℝ) - 1) * S :=
    (sum_edges fun y => blochSq y O ^ K).trans (by rw [hS]; rfl)
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_unifW hn,
    h2, ← hd, ← hS]
  have h3 : 1 / ((n : ℝ) * (n - 1)) * (2 * ((n : ℝ) - 1)) = 2 / n := by
    rw [div_mul_eq_mul_div, one_mul]
    exact mul_div_mul_right 2 (n : ℝ) hn1
  linear_combination (-(d * S)) * h3

/-! ## Induction over the gates -/

/-- The mean after `T` gates on independent uniformly random pairs, for the operator `P`. -/
def meanSum (K : ℕ) (P : Matrix (Reg n 2) (Reg n 2) ℂ) (T : ℕ) : ℝ :=
  ∑ S : Fin T → Edge n, schedWeight (unifW n) S *
    ∫ g, siteSum K ((circuit S g)ᴴ * P * circuit S g) ∂gateMeasure 2 T

theorem meanSum_zero (K : ℕ) (P : Matrix (Reg n 2) (Reg n 2) ℂ) : meanSum K P 0 = siteSum K P := by
  have h : ∀ S : Fin 0 → Edge n, schedWeight (unifW n) S *
      ∫ g, siteSum K ((circuit S g)ᴴ * P * circuit S g) ∂gateMeasure 2 0 = siteSum K P := by
    intro S
    have h1 : schedWeight (unifW n) S = 1 := by simp [schedWeight]
    have h2 : ∀ g : Fin 0 → UG (Fin 2 × Fin 2),
        siteSum K ((circuit S g)ᴴ * P * circuit S g) = siteSum K P := by
      intro g
      rw [circuit_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [h1, one_mul]
    simp only [h2, integral_const, probReal_univ, one_smul]
  unfold meanSum
  exact (Fintype.sum_unique _).trans (h _)

/-- A sum over the schedules of `T + 1` gates, by the first gate and the others. -/
theorem sum_cons {T : ℕ} (G : Edge n → (Fin T → Edge n) → ℝ) :
    ∑ S : Fin (T + 1) → Edge n, G (S 0) (fun k => S k.succ) = ∑ e, ∑ S : Fin T → Edge n, G e S := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (T + 1) => Edge n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ => ?_
  have h : (Fin.consEquiv fun _ : Fin (T + 1) => Edge n) (e, S) = Fin.cons e S := rfl
  rw [h]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- **The first gate**, for a fixed schedule. -/
theorem integral_afterGate_le {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) {P : Matrix (Reg n 2) (Reg n 2) ℂ}
    (hP : P.IsHermitian) {T : ℕ} (S : Fin (T + 1) → Edge n) :
    ∫ V, afterGate K (S 0) ((circuit (fun k => S k.succ) V)ᴴ * P * circuit (fun k => S k.succ) V) ∂gateMeasure 2 T ≤
      ∫ g, siteSum K ((circuit S g)ᴴ * P * circuit S g) ∂gateMeasure 2 (T + 1) := by
  obtain ⟨S', hS'⟩ : ∃ S' : Fin T → Edge n, S' = fun k => S k.succ := ⟨_, rfl⟩
  have hc : Continuous fun g : Fin (T + 1) → UG (Fin 2 × Fin 2) => siteSum K ((circuit S g)ᴴ * P * circuit S g) :=
    (continuous_siteSum K).comp (continuous_conj (continuous_circuit S) P)
  have e1 : ∫ g, siteSum K ((circuit S g)ᴴ * P * circuit S g) ∂gateMeasure 2 (T + 1) =
      ∫ V : Fin T → UG (Fin 2 × Fin 2), ∫ u : UG (Fin 2 × Fin 2),
        siteSum K ((circuit S' V * embedGate (S 0) (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ * P *
          (circuit S' V * embedGate (S 0) (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)))
          ∂haar (Fin 2 × Fin 2) ∂gateMeasure 2 T := by
    refine (Rqc.integral_pi_cons (haar (Fin 2 × Fin 2)) T (integrable_gate_of_continuous hc)).trans ?_
    refine integral_congr_ae (.of_forall fun V => integral_congr_ae (.of_forall fun u => ?_))
    have h := circuit_cons S V u
    rw [← hS'] at h
    exact congrArg (fun C : Matrix (Reg n 2) (Reg n 2) ℂ => siteSum K (Cᴴ * P * C)) h
  have hC : Continuous fun V : Fin T → UG (Fin 2 × Fin 2) => (circuit S' V)ᴴ * P * circuit S' V :=
    continuous_conj (continuous_circuit S') P
  have hc2 : Continuous fun p : UG (Fin 2 × Fin 2) × (Fin T → UG (Fin 2 × Fin 2)) =>
      siteSum K ((circuit S' p.2 * embedGate (S 0) (p.1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ * P *
        (circuit S' p.2 * embedGate (S 0) (p.1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))) :=
    (continuous_siteSum K).comp (continuous_conj
      (((continuous_circuit S').comp continuous_snd).matrix_mul
        ((continuous_embedGate_ug (S 0)).comp continuous_fst)) P)
  rw [e1, ← hS']
  refine integral_mono (integrable_gate_of_continuous ((continuous_afterGate K (S 0)).comp hC))
    (Rqc.integrable_of_continuous ((haar (Fin 2 × Fin 2)).prod (gateMeasure 2 T)) hc2).integral_prod_right
    fun V => ?_
  have hO : ((circuit S' V)ᴴ * P * circuit S' V).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ hP
  refine (afterGate_le hK hK' (S 0) hO).trans (le_of_eq (integral_congr_ae (.of_forall fun u => ?_)))
  have h : ∀ C E : Matrix (Reg n 2) (Reg n 2) ℂ, Eᴴ * (Cᴴ * P * C) * E = (C * E)ᴴ * P * (C * E) := by
    intro C E
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  exact congrArg (siteSum K) (h _ _)

theorem meanSum_succ_ge (hn : 2 ≤ n) {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) {P : Matrix (Reg n 2) (Reg n 2) ℂ}
    (hP : P.IsHermitian) (T : ℕ) :
    (1 - 2 / (n : ℝ) * (1 - 2 * gateFloor K)) * meanSum K P T ≤ meanSum K P (T + 1) := by
  have hw : ∀ e : Edge n, 0 ≤ unifW n e := ApproxDesign.unifW_nonneg hn
  have hC : ∀ S : Fin T → Edge n, Continuous fun V : Fin T → UG (Fin 2 × Fin 2) =>
      (circuit S V)ᴴ * P * circuit S V := fun S => continuous_conj (continuous_circuit S) P
  have h1 : ∀ S : Fin T → Edge n, (1 - 2 / (n : ℝ) * (1 - 2 * gateFloor K)) *
      ∫ V, siteSum K ((circuit S V)ᴴ * P * circuit S V) ∂gateMeasure 2 T =
        ∑ e : Edge n, unifW n e * ∫ V, afterGate K e ((circuit S V)ᴴ * P * circuit S V) ∂gateMeasure 2 T := by
    intro S
    calc (1 - 2 / (n : ℝ) * (1 - 2 * gateFloor K)) * ∫ V, siteSum K ((circuit S V)ᴴ * P * circuit S V) ∂gateMeasure 2 T
        = ∫ V, (1 - 2 / (n : ℝ) * (1 - 2 * gateFloor K)) * siteSum K ((circuit S V)ᴴ * P * circuit S V)
            ∂gateMeasure 2 T := (integral_const_mul _ _).symm
      _ = ∫ V, ∑ e : Edge n, unifW n e * afterGate K e ((circuit S V)ᴴ * P * circuit S V) ∂gateMeasure 2 T :=
          integral_congr_ae (.of_forall fun V =>
            (sum_unifW_afterGate hn K ((circuit S V)ᴴ * P * circuit S V)).symm)
      _ = ∑ e : Edge n, ∫ V, unifW n e * afterGate K e ((circuit S V)ᴴ * P * circuit S V) ∂gateMeasure 2 T :=
          integral_finsetSum _ fun e _ =>
            (integrable_gate_of_continuous ((continuous_afterGate K e).comp (hC S))).const_mul _
      _ = ∑ e : Edge n, unifW n e * ∫ V, afterGate K e ((circuit S V)ᴴ * P * circuit S V) ∂gateMeasure 2 T :=
          Finset.sum_congr rfl fun e _ => integral_const_mul _ _
  calc (1 - 2 / (n : ℝ) * (1 - 2 * gateFloor K)) * meanSum K P T
      = ∑ S : Fin T → Edge n, ∑ e : Edge n, unifW n e * schedWeight (unifW n) S *
          ∫ V, afterGate K e ((circuit S V)ᴴ * P * circuit S V) ∂gateMeasure 2 T := by
        unfold meanSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_left_comm, h1 S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← mul_assoc, mul_comm (schedWeight (unifW n) S)]
    _ = ∑ e : Edge n, ∑ S : Fin T → Edge n, unifW n e * schedWeight (unifW n) S *
          ∫ V, afterGate K e ((circuit S V)ᴴ * P * circuit S V) ∂gateMeasure 2 T := Finset.sum_comm
    _ = ∑ S : Fin (T + 1) → Edge n, unifW n (S 0) * schedWeight (unifW n) (fun k => S k.succ) *
          ∫ V, afterGate K (S 0) ((circuit (fun k => S k.succ) V)ᴴ * P * circuit (fun k => S k.succ) V)
            ∂gateMeasure 2 T :=
        (sum_cons fun (e : Edge n) (S : Fin T → Edge n) => unifW n e * schedWeight (unifW n) S *
          ∫ V, afterGate K e ((circuit S V)ᴴ * P * circuit S V) ∂gateMeasure 2 T).symm
    _ ≤ meanSum K P (T + 1) := by
        unfold meanSum
        refine Finset.sum_le_sum fun S _ => ?_
        rw [schedWeight_succ (unifW n) S]
        exact mul_le_mul_of_nonneg_left (integral_afterGate_le hK hK' hP S)
          (mul_nonneg (hw _) (schedWeight_nonneg _ hw _))

theorem gateFloor_nonneg (K : ℕ) : 0 ≤ gateFloor K := by
  unfold gateFloor
  split_ifs <;> norm_num

theorem rate_nonneg (hn : 2 ≤ n) (K : ℕ) : 0 ≤ 1 - 2 / (n : ℝ) * (1 - 2 * gateFloor K) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have h1 : 2 / (n : ℝ) ≤ 1 := (div_le_one hn0).2 hnR
  have h2 : 0 ≤ 2 / (n : ℝ) := div_nonneg zero_le_two hn0.le
  have h3 := mul_nonneg h2 (gateFloor_nonneg K)
  linarith only [h1, h3]

theorem pow_mul_le_meanSum (hn : 2 ≤ n) {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) {P : Matrix (Reg n 2) (Reg n 2) ℂ}
    (hP : P.IsHermitian) (T : ℕ) :
    (1 - 2 / (n : ℝ) * (1 - 2 * gateFloor K)) ^ T * siteSum K P ≤ meanSum K P T := by
  induction T with
  | zero => rw [pow_zero, one_mul, meanSum_zero]
  | succ T ih =>
    refine le_trans ?_ (meanSum_succ_ge hn hK hK' hP T)
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (rate_nonneg hn K)

/-! ## The Pauli operators at one site -/

theorem omega_two : omega 2 = -1 := by
  rw [omega, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem weyl_two_apply (a b x y : Fin 2) :
    weyl 2 (a, b) x y = if x = y + a then (-1 : ℂ) ^ ((b : ℕ) * (y : ℕ)) else 0 := by
  rw [← omega_two]
  rfl

theorem fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- Every one-site Pauli operator is Hermitian up to a phase. -/
theorem exists_phase (l : Fin 2 × Fin 2) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ i j, star (ζ * weyl 2 l j i) = ζ * weyl 2 l i j := by
  obtain ⟨a, b⟩ := l
  rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl
  · refine ⟨1, norm_one, fun i j => ?_⟩
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;> simp [weyl_two_apply]
  · refine ⟨1, norm_one, fun i j => ?_⟩
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;> simp [weyl_two_apply]
  · refine ⟨1, norm_one, fun i j => ?_⟩
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;> simp [weyl_two_apply]
  · refine ⟨Complex.I, Complex.norm_I, fun i j => ?_⟩
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp [weyl_two_apply, Complex.star_def, Complex.conj_I]

theorem pauli_eq_siteOp {s : PString n 2} {v : Fin n} (hs : supp s = {v}) : pauli s = siteOp v (weyl 2 (s v)) := by
  have h : s = Function.update (0 : PString n 2) v (s v) := by
    funext i
    by_cases hi : i = v
    · rw [hi, Function.update_self]
    · rw [Function.update_of_ne hi]
      by_contra h0
      have h1 : i ∈ supp s := mem_supp.2 h0
      rw [hs, Finset.mem_singleton] at h1
      exact hi h1
  exact (congrArg pauli h).trans (siteOp_weyl v (s v)).symm

theorem exists_phase_pauli {s : PString n 2} {v : Fin n} (hs : supp s = {v}) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (ζ • pauli s).IsHermitian := by
  obtain ⟨ζ, hζ, h⟩ := exists_phase (s v)
  refine ⟨ζ, hζ, ?_⟩
  rw [pauli_eq_siteOp hs]
  refine Matrix.ext fun x y => ?_
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, siteOp_apply,
    siteOp_apply]
  by_cases hxy : ∀ k, k ≠ v → x k = y k
  · have hyx : ∀ k, k ≠ v → y k = x k := fun k hk => (hxy k hk).symm
    rw [ite_eq_left hxy, ite_eq_left hyx]
    exact h (x v) (y v)
  · have hyx : ¬ ∀ k, k ≠ v → y k = x k := fun h' => hxy fun k hk => (h' k hk).symm
    rw [ite_eq_right hxy, ite_eq_right hyx, mul_zero, star_zero]

/-- The value of the test before the first gate. -/
theorem one_le_siteSum (K : ℕ) {s : PString n 2} {v : Fin n} (hs : supp s = {v}) : 1 ≤ siteSum K (pauli s) := by
  have hmem : s ∈ inside 2 {v} := by
    rw [mem_inside_iff_supp, hs]
    exact ⟨Finset.singleton_nonempty v, Finset.disjoint_left.2 fun i hi hic => Finset.mem_compl.1 hic hi⟩
  have h1 : pc (pauli s) s = 1 := by
    have h : ((pauli s)ᴴ * pauli s).trace = ((2 : ℕ) : ℂ) ^ n :=
      (Rqc.trace_conjTranspose_pauliStr_mul s s).trans (ite_eq_left rfl)
    unfold pc
    rw [h]
    exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr two_ne_zero))
  have h2 : 1 ≤ blochSq v (pauli s) := by
    have h := Finset.single_le_sum (f := fun a : PString n 2 => ‖pc (pauli s) a‖ ^ 2) (fun _ _ => sq_nonneg _) hmem
    have e : ‖pc (pauli s) s‖ ^ 2 = 1 := by rw [h1, norm_one, one_pow]
    exact e.symm.le.trans h
  have h3 := Finset.single_le_sum (f := fun y : Fin n => blochSq y (pauli s) ^ K)
    (fun y _ => pow_nonneg (blochSq_nonneg y _) K) (Finset.mem_univ v)
  exact (one_le_pow₀ h2).trans h3

theorem siteSum_smul {ζ : ℂ} (hζ : ‖ζ‖ = 1) (K : ℕ) (O : Matrix (Reg n 2) (Reg n 2) ℂ) :
    siteSum K (ζ • O) = siteSum K O := by
  unfold siteSum
  exact Finset.sum_congr rfl fun y _ => by rw [blochSq_smul hζ]

/-! ## A Haar moment -/

section TraceMoment

open scoped ComplexOrder

open scoped ComplexOrder

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- `J₁† V J₀` is a contraction for isometries `J₀`, `J₁` and a unitary `V`. -/
theorem contraction_mid {J₀ J₁ : Matrix ι β ℂ} (h₀ : J₀ᴴ * J₀ = 1) (h₁ : J₁ᴴ * J₁ = 1) {V : Matrix ι ι ℂ}
    (hV : Vᴴ * V = 1) : (1 - (J₁ᴴ * (V * J₀))ᴴ * (J₁ᴴ * (V * J₀))).PosSemidef := by
  have h2 : (1 - J₁ᴴ * J₁).PosSemidef := by
    rw [h₁, sub_self]
    exact PosSemidef.zero
  have h3 : (V * J₀)ᴴ * (V * J₀) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V J₀, hV, Matrix.one_mul, h₀]
  have h4 : (1 - (V * J₀)ᴴ * (V * J₀)).PosSemidef := by
    rw [h3, sub_self]
    exact PosSemidef.zero
  exact Rqc.Cascade.posSemidef_one_sub_conjTranspose_mul h2 h4

/-- `|tr (W J₁† U A U† J₀)|^(2K)`. -/
def midPow (J₀ J₁ : Matrix ι β ℂ) (A : Matrix ι ι ℂ) (K : ℕ) (W : UG β) (U : UG ι) : ℝ :=
  ‖((W : Matrix β β ℂ) * (J₁ᴴ * (((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) * J₀))).trace‖ ^ (2 * K)

theorem continuous_midPow (J₀ J₁ : Matrix ι β ℂ) (A : Matrix ι ι ℂ) (K : ℕ) :
    Continuous (Function.uncurry (midPow J₀ J₁ A K)) := by
  have hW : Continuous fun p : UG β × UG ι => (p.1 : Matrix β β ℂ) := continuous_subtype_val.comp continuous_fst
  have hU : Continuous fun p : UG β × UG ι => (p.2 : Matrix ι ι ℂ) := continuous_subtype_val.comp continuous_snd
  have h0 : Continuous fun _ : UG β × UG ι => J₀ := continuous_const
  have h1 : Continuous fun _ : UG β × UG ι => J₁ᴴ := continuous_const
  have hA : Continuous fun _ : UG β × UG ι => A := continuous_const
  exact (hW.matrix_mul (h1.matrix_mul
    (((hU.matrix_mul hA).matrix_mul hU.matrix_conjTranspose).matrix_mul h0))).matrix_trace.norm.pow (2 * K)

theorem integral_midPow_le {J₀ J₁ : Matrix ι β ℂ} (h₀ : J₀ᴴ * J₀ = 1) (h₁ : J₁ᴴ * J₁ = 1) {A : Matrix ι ι ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (K : ℕ) (U : UG ι) :
    ∫ W : UG β, midPow J₀ J₁ A K W U ∂haar β ≤ 4 ^ K * (K.factorial : ℝ) := by
  have hV : (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    mul_mem (mul_mem U.2 hA) (Rqc.conjTranspose_mem_unitaryGroup U.2)
  exact integral_norm_trace_mul_pow_le
    (contraction_mid h₀ h₁ (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hV)) K

/-- A unitary `W` on the range of `J₁` turns the trace into two terms of the form `tr (W M)`. -/
theorem norm_trace_ctrl_le {J₀ J₁ : Matrix ι β ℂ} (h₁ : J₁ᴴ * J₁ = 1) (h01 : J₀ᴴ * J₁ = 0) (A : Matrix ι ι ℂ)
    {c c' : ℂ} (hc : ‖c‖ ≤ 1) (hc' : ‖c'‖ ≤ 1) (W : Matrix β β ℂ) (U : Matrix ι ι ℂ) :
    ‖(Aᴴ * ((ctrl J₁ W * U)ᴴ * (c • (J₁ * J₀ᴴ) + c' • (J₀ * J₁ᴴ)) * (ctrl J₁ W * U))).trace‖ ≤
      ‖(W * (J₁ᴴ * ((U * A * Uᴴ) * J₀))).trace‖ + ‖(W * (J₁ᴴ * ((U * Aᴴ * Uᴴ) * J₀))).trace‖ := by
  obtain ⟨C, hC⟩ : ∃ C, C = ctrl J₁ W := ⟨_, rfl⟩
  have g1 : J₁ᴴ * C = W * J₁ᴴ := by rw [hC, conjTranspose_mul_ctrl h₁]
  have g0 : J₀ᴴ * C = J₀ᴴ := by rw [hC, conjTranspose_mul_ctrl_of_eq_zero h01]
  have g1' : Cᴴ * J₁ = J₁ * Wᴴ := by
    have h := congrArg Matrix.conjTranspose g1
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  have g0' : Cᴴ * J₀ = J₀ := by
    have h := congrArg Matrix.conjTranspose g0
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  have e0 : Aᴴ * ((C * U)ᴴ * (c • (J₁ * J₀ᴴ) + c' • (J₀ * J₁ᴴ)) * (C * U)) =
      c • (Aᴴ * (Uᴴ * ((Cᴴ * J₁) * ((J₀ᴴ * C) * U)))) + c' • (Aᴴ * (Uᴴ * ((Cᴴ * J₀) * ((J₁ᴴ * C) * U)))) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  have t1 : (Aᴴ * (Uᴴ * ((J₁ * Wᴴ) * (J₀ᴴ * U)))).trace = star (W * (J₁ᴴ * ((U * A * Uᴴ) * J₀))).trace := by
    have h : (W * (J₁ᴴ * ((U * A * Uᴴ) * J₀)))ᴴ = (J₀ᴴ * U) * (Aᴴ * (Uᴴ * (J₁ * Wᴴ))) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.trace_conjTranspose, h, Matrix.trace_mul_comm (J₀ᴴ * U) (Aᴴ * (Uᴴ * (J₁ * Wᴴ)))]
    simp only [Matrix.mul_assoc]
  have t2 : (Aᴴ * (Uᴴ * (J₀ * ((W * J₁ᴴ) * U)))).trace = (W * (J₁ᴴ * ((U * Aᴴ * Uᴴ) * J₀))).trace := by
    have h : Aᴴ * (Uᴴ * (J₀ * ((W * J₁ᴴ) * U))) = (Aᴴ * (Uᴴ * J₀)) * (W * (J₁ᴴ * U)) := by
      simp only [Matrix.mul_assoc]
    rw [h, Matrix.trace_mul_comm (Aᴴ * (Uᴴ * J₀)) (W * (J₁ᴴ * U))]
    simp only [Matrix.mul_assoc]
  rw [← hC, e0, g1', g0, g0', g1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, t1, t2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc'

theorem add_pow_two_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (K : ℕ) :
    (x + y) ^ (2 * K) ≤ 4 ^ K * (x ^ (2 * K) + y ^ (2 * K)) := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ b → (a + b) ^ (2 * K) ≤ 4 ^ K * (a ^ (2 * K) + b ^ (2 * K)) := by
    intro a b ha hb hab
    have h1 : (a + b) ^ (2 * K) ≤ (2 * b) ^ (2 * K) :=
      pow_le_pow_left₀ (add_nonneg ha hb) (by linarith only [hab]) _
    have h2 : (2 * b) ^ (2 * K) = 4 ^ K * b ^ (2 * K) := by
      rw [mul_pow, pow_mul (2 : ℝ) 2 K, show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha _)) (by positivity))
  rcases le_total x y with h | h
  · exact key x y hx hy h
  · have h1 := key y x hy hx h
    rwa [add_comm y x, add_comm (y ^ (2 * K))] at h1

/-- The bound of `norm_trace_ctrl_le` for the `2K`-th power. -/
def midSum (J₀ J₁ : Matrix ι β ℂ) (A : Matrix ι ι ℂ) (K : ℕ) (W : UG β) (U : UG ι) : ℝ :=
  4 ^ K * (midPow J₀ J₁ A K W U + midPow J₀ J₁ Aᴴ K W U)

theorem continuous_midSum (J₀ J₁ : Matrix ι β ℂ) (A : Matrix ι ι ℂ) (K : ℕ) :
    Continuous (Function.uncurry (midSum J₀ J₁ A K)) :=
  continuous_const.mul ((continuous_midPow J₀ J₁ A K).add (continuous_midPow J₀ J₁ Aᴴ K))

/-- The constant of the Haar moment. -/
def momentConst (K : ℕ) : ℝ := 4 ^ K * (4 ^ K * (K.factorial : ℝ) + 4 ^ K * (K.factorial : ℝ))

theorem momentConst_pos (K : ℕ) : 0 < momentConst K := by
  have hf : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  have h4 : (0 : ℝ) < 4 ^ K := by positivity
  exact mul_pos h4 (add_pos (mul_pos h4 hf) (mul_pos h4 hf))

theorem integral_midSum_le {J₀ J₁ : Matrix ι β ℂ} (h₀ : J₀ᴴ * J₀ = 1) (h₁ : J₁ᴴ * J₁ = 1) {A : Matrix ι ι ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (K : ℕ) (U : UG ι) :
    ∫ W : UG β, midSum J₀ J₁ A K W U ∂haar β ≤ momentConst K := by
  have hi : ∀ B : Matrix ι ι ℂ, Integrable (fun W : UG β => midPow J₀ J₁ B K W U) (haar β) := fun B => by
    have h : Continuous fun W : UG β => Function.uncurry (midPow J₀ J₁ B K) (W, U) :=
      (continuous_midPow J₀ J₁ B K).comp (continuous_id.prodMk continuous_const)
    exact Rqc.integrable_of_continuous _ h
  unfold midSum
  rw [integral_const_mul, integral_add (hi A) (hi Aᴴ)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (integral_midPow_le h₀ h₁ hA K U)
      (integral_midPow_le h₀ h₁ (Rqc.conjTranspose_mem_unitaryGroup hA) K U)) (by positivity)

/-- **The Haar moment** of `tr (A† U† P U)` for a unitary `A` and `P = c J₁ J₀† + c' J₀ J₁†`. -/
theorem integral_trace_pow_le {J₀ J₁ : Matrix ι β ℂ} (h₀ : J₀ᴴ * J₀ = 1) (h₁ : J₁ᴴ * J₁ = 1) (h01 : J₀ᴴ * J₁ = 0)
    {A : Matrix ι ι ℂ} (hA : A ∈ Matrix.unitaryGroup ι ℂ) {c c' : ℂ} (hc : ‖c‖ ≤ 1) (hc' : ‖c'‖ ≤ 1) (K : ℕ) :
    ∫ U : UG ι, ‖(Aᴴ * ((U : Matrix ι ι ℂ)ᴴ * (c • (J₁ * J₀ᴴ) + c' • (J₀ * J₁ᴴ)) *
      (U : Matrix ι ι ℂ))).trace‖ ^ (2 * K) ∂haar ι ≤ momentConst K := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ U : UG ι, ‖(Aᴴ * ((U : Matrix ι ι ℂ)ᴴ * (c • (J₁ * J₀ᴴ) + c' • (J₀ * J₁ᴴ)) *
    (U : Matrix ι ι ℂ))).trace‖ ^ (2 * K) ∂haar ι := ⟨_, rfl⟩
  rw [← hI]
  have hG := continuous_midSum J₀ J₁ A K
  have hinv : ∀ W : UG β, I ≤ ∫ U : UG ι, midSum J₀ J₁ A K W U ∂haar ι := by
    intro W
    have hGW : Continuous fun U : UG ι => midSum J₀ J₁ A K W U := by
      have h : Continuous fun U : UG ι => Function.uncurry (midSum J₀ J₁ A K) (W, U) :=
        hG.comp (continuous_const.prodMk continuous_id)
      exact h
    have h2 := integral_mul_left_eq_self (μ := haar ι)
      (fun U : UG ι => ‖(Aᴴ * ((U : Matrix ι ι ℂ)ᴴ * (c • (J₁ * J₀ᴴ) + c' • (J₀ * J₁ᴴ)) *
        (U : Matrix ι ι ℂ))).trace‖ ^ (2 * K))
      ⟨ctrl J₁ (W : Matrix β β ℂ), ctrl_mem_unitaryGroup h₁ W.2⟩
    refine (hI.trans h2.symm).le.trans ?_
    refine integral_mono_of_nonneg (.of_forall fun U => pow_nonneg (norm_nonneg _) _)
      (Rqc.integrable_of_continuous _ hGW) (.of_forall fun U => ?_)
    change ‖(Aᴴ * ((ctrl J₁ (W : Matrix β β ℂ) * (U : Matrix ι ι ℂ))ᴴ * (c • (J₁ * J₀ᴴ) + c' • (J₀ * J₁ᴴ)) *
        (ctrl J₁ (W : Matrix β β ℂ) * (U : Matrix ι ι ℂ)))).trace‖ ^ (2 * K) ≤ midSum J₀ J₁ A K W U
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_trace_ctrl_le h₁ h01 A hc hc' (W : Matrix β β ℂ) (U : Matrix ι ι ℂ)) _).trans
        (add_pow_two_mul_le (norm_nonneg _) (norm_nonneg _) K)
  have hnn : ∀ (W : UG β) (U : UG ι), 0 ≤ midSum J₀ J₁ A K W U := fun W U =>
    mul_nonneg (by positivity) (add_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
  calc I = ∫ _W : UG β, I ∂haar β := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ W : UG β, ∫ U : UG ι, midSum J₀ J₁ A K W U ∂haar ι ∂haar β :=
        integral_mono (integrable_const _)
          (Rqc.integrable_of_continuous ((haar β).prod (haar ι)) hG).integral_prod_left hinv
    _ = ∫ U : UG ι, ∫ W : UG β, midSum J₀ J₁ A K W U ∂haar β ∂haar ι :=
        integral_integral_swap (Rqc.integrable_of_continuous _ hG)
    _ ≤ ∫ _U : UG ι, momentConst K ∂haar ι :=
        integral_mono_of_nonneg (.of_forall fun U => integral_nonneg fun W => hnn W U) (integrable_const _)
          (.of_forall fun U => integral_midSum_le h₀ h₁ hA K U)
    _ = momentConst K := by rw [integral_const, probReal_univ, one_smul]

end TraceMoment

/-! ## The two isometries of a Pauli operator at one site -/

/-- The isometry onto the configurations with the value `a` at `v`. -/
def valIso (v : Fin n) (a : Fin 2) : Matrix (Reg n 2) (OffReg 2 v) ℂ := inc (siteIns v a)

theorem valIso_self (v : Fin n) (a : Fin 2) : (valIso v a)ᴴ * valIso v a = 1 :=
  inc_conjTranspose_mul_self (siteIns_injective v a)

theorem valIso_of_ne (v : Fin n) {a b : Fin 2} (h : a ≠ b) : (valIso v a)ᴴ * valIso v b = 0 :=
  inc_conjTranspose_mul_of_disjoint (siteIns_ne v h)

theorem valIso_mul (v : Fin n) (a b : Fin 2) : valIso v a * (valIso v b)ᴴ = siteOp v (Matrix.single a b (1 : ℂ)) := by
  ext x y
  rw [siteOp_apply, Matrix.mul_apply]
  have hL : ∀ z : OffReg 2 v, valIso v a x z = if x = siteIns v a z then 1 else 0 := fun _ => rfl
  have hR : ∀ z : OffReg 2 v, (valIso v b)ᴴ z y = star (if y = siteIns v b z then (1 : ℂ) else 0) := fun _ => rfl
  by_cases hx : x v = a
  · obtain ⟨z₀, hz₀⟩ : ∃ z₀ : OffReg 2 v, z₀ = fun j => x j.1 := ⟨_, rfl⟩
    have ex : x = siteIns v a z₀ := by
      funext j
      by_cases hj : j = v
      · rw [hj, siteIns_self, hx]
      · rw [siteIns_of_ne a z₀ hj, hz₀]
    have hsum : ∑ z, valIso v a x z * (valIso v b)ᴴ z y = valIso v a x z₀ * (valIso v b)ᴴ z₀ y := by
      refine Finset.sum_eq_single z₀ (fun z _ hz => ?_) fun h => absurd (Finset.mem_univ _) h
      have hne : ¬ x = siteIns v a z := fun h => hz (siteIns_injective v a (h.symm.trans ex))
      rw [hL z, ite_eq_right hne, zero_mul]
    rw [hsum, hL z₀, hR z₀, ite_eq_left ex, one_mul]
    by_cases hy : y = siteIns v b z₀
    · have hyv : y v = b := by rw [hy, siteIns_self]
      have hag : ∀ k, k ≠ v → x k = y k := by
        intro k hk
        rw [hy, siteIns_of_ne b z₀ hk, hz₀]
      have h1 : Matrix.single a b (1 : ℂ) a b = 1 := by simp [Matrix.single_apply]
      rw [ite_eq_left hy, ite_eq_left hag, hx, hyv, h1, star_one]
    · rw [ite_eq_right hy, star_zero]
      by_cases hag : ∀ k, k ≠ v → x k = y k
      · have hyv : ¬ b = y v := by
          intro h
          refine hy ?_
          funext j
          by_cases hj : j = v
          · rw [hj, siteIns_self, h]
          · rw [siteIns_of_ne b z₀ hj, hz₀]
            exact (hag j hj).symm
        have h1 : Matrix.single a b (1 : ℂ) (x v) (y v) = 0 := by
          rw [Matrix.single_apply]
          exact ite_eq_right fun h => hyv h.2
        rw [ite_eq_left hag, h1]
      · rw [ite_eq_right hag]
  · have hsum : ∑ z, valIso v a x z * (valIso v b)ᴴ z y = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      have hne : ¬ x = siteIns v a z := fun h => hx (by rw [h, siteIns_self])
      rw [hL z, ite_eq_right hne, zero_mul]
    have h0 : Matrix.single a b (1 : ℂ) (x v) (y v) = 0 := by
      rw [Matrix.single_apply]
      exact ite_eq_right fun h => hx h.1.symm
    rw [hsum, h0, ite_self]

theorem half_smul_add_self {κ κ' : Type*} (Q : Matrix κ κ' ℂ) : (1 / 2 : ℂ) • (Q + Q) = Q := by
  rw [← two_smul ℂ Q, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

theorem exists_sqrt_half : ∃ r : ℂ, r * star r = 1 / 2 ∧ star r * r = 1 / 2 := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  have h : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hr]
    norm_num
  exact ⟨(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), h, (mul_comm _ _).trans h⟩

/-- A nontrivial Pauli operator at one site has the form `c J₁ J₀† + c' J₀ J₁†`. -/
theorem siteOp_weyl_form (v : Fin n) {l : Fin 2 × Fin 2} (hl : l ≠ 0) :
    ∃ (J₀ J₁ : Matrix (Reg n 2) (OffReg 2 v) ℂ) (c c' : ℂ), J₀ᴴ * J₀ = 1 ∧ J₁ᴴ * J₁ = 1 ∧ J₀ᴴ * J₁ = 0 ∧
      ‖c‖ ≤ 1 ∧ ‖c'‖ ≤ 1 ∧ siteOp v (weyl 2 l) = c • (J₁ * J₀ᴴ) + c' • (J₀ * J₁ᴴ) := by
  obtain ⟨a, b⟩ := l
  have h00 := valIso_self v 0
  have h11 := valIso_self v 1
  have h01 : (valIso v 0)ᴴ * valIso v 1 = 0 := valIso_of_ne v zero_ne_one
  have h10 : (valIso v 1)ᴴ * valIso v 0 = 0 := valIso_of_ne v one_ne_zero
  rcases fin_two_cases a with rfl | rfl
  · -- the diagonal operator
    have hb : b = 1 := (fin_two_cases b).resolve_left fun h => hl (by subst h; rfl)
    subst hb
    obtain ⟨r, hr, hr'⟩ := exists_sqrt_half
    have hsm : ∀ X Y : Matrix (Reg n 2) (OffReg 2 v) ℂ, (r • X)ᴴ * (r • Y) = (1 / 2 : ℂ) • (Xᴴ * Y) := by
      intro X Y
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr']
    have hsm' : ∀ X Y : Matrix (Reg n 2) (OffReg 2 v) ℂ, (r • X) * (r • Y)ᴴ = (1 / 2 : ℂ) • (X * Yᴴ) := by
      intro X Y
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr]
    have hz : siteOp v (weyl 2 (0, 1)) = valIso v 0 * (valIso v 0)ᴴ - valIso v 1 * (valIso v 1)ᴴ := by
      have hw : ∀ i j : Fin 2, weyl 2 (0, 1) i j =
          Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) i j - Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) i j := by
        intro i j
        rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
          simp [weyl_two_apply, Matrix.single_apply]
      rw [valIso_mul, valIso_mul]
      ext x y
      rw [Matrix.sub_apply, siteOp_apply, siteOp_apply, siteOp_apply]
      by_cases hag : ∀ k, k ≠ v → x k = y k
      · rw [ite_eq_left hag, ite_eq_left hag, ite_eq_left hag, hw]
      · rw [ite_eq_right hag, ite_eq_right hag, ite_eq_right hag, sub_zero]
    refine ⟨r • (valIso v 0 - valIso v 1), r • (valIso v 0 + valIso v 1), 1, 1, ?_, ?_, ?_, norm_one.le, norm_one.le, ?_⟩
    · have e : (valIso v 0 - valIso v 1)ᴴ * (valIso v 0 - valIso v 1) = 1 + 1 := by
        rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h00, h01, h10, h11]
        abel
      rw [hsm, e, half_smul_add_self]
    · have e : (valIso v 0 + valIso v 1)ᴴ * (valIso v 0 + valIso v 1) = 1 + 1 := by
        rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h00, h01, h10, h11]
        abel
      rw [hsm, e, half_smul_add_self]
    · have e : (valIso v 0 - valIso v 1)ᴴ * (valIso v 0 + valIso v 1) = 0 := by
        rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, h00, h01, h10, h11]
        abel
      rw [hsm, e, smul_zero]
    · have e : (valIso v 0 + valIso v 1) * (valIso v 0 - valIso v 1)ᴴ +
          (valIso v 0 - valIso v 1) * (valIso v 0 + valIso v 1)ᴴ =
          (valIso v 0 * (valIso v 0)ᴴ - valIso v 1 * (valIso v 1)ᴴ) +
            (valIso v 0 * (valIso v 0)ᴴ - valIso v 1 * (valIso v 1)ᴴ) := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
          Matrix.mul_sub]
        abel
      rw [one_smul, one_smul, hsm', hsm', ← smul_add, e, half_smul_add_self]
      exact hz
  · -- the two operators that exchange the values
    refine ⟨valIso v 0, valIso v 1, 1, (-1 : ℂ) ^ (b : ℕ), h00, h11, h01, norm_one.le, ?_, ?_⟩
    · rw [norm_pow, norm_neg, norm_one, one_pow]
    · have hw : ∀ i j : Fin 2, weyl 2 (1, b) i j = 1 * Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) i j +
          (-1 : ℂ) ^ (b : ℕ) * Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) i j := by
        intro i j
        rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
          simp [weyl_two_apply, Matrix.single_apply]
      rw [valIso_mul, valIso_mul]
      ext x y
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, siteOp_apply, siteOp_apply,
        siteOp_apply]
      by_cases hag : ∀ k, k ≠ v → x k = y k
      · rw [ite_eq_left hag, ite_eq_left hag, ite_eq_left hag, hw]
      · rw [ite_eq_right hag, ite_eq_right hag, ite_eq_right hag, mul_zero, mul_zero, add_zero]

/-! ## The Haar mean of the test -/

theorem continuous_pcConj (P : Matrix (Reg n 2) (Reg n 2) ℂ) (a : PString n 2) : Continuous fun U : UG (Reg n 2) =>
    pc ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * P * (U : Matrix (Reg n 2) (Reg n 2) ℂ)) a :=
  (continuous_pc a).comp (continuous_conj continuous_subtype_val P)

/-- One Pauli coefficient under Haar. -/
theorem integral_pc_pow_le (K : ℕ) {s : PString n 2} {v : Fin n} (hs : supp s = {v}) (a : PString n 2) :
    ∫ U : UG (Reg n 2), (‖pc ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * pauli s *
      (U : Matrix (Reg n 2) (Reg n 2) ℂ)) a‖ ^ 2) ^ K ∂haar (Reg n 2) ≤ (4 ^ (n * K))⁻¹ * momentConst K := by
  have hl : s v ≠ 0 := mem_supp.1 (by rw [hs]; exact Finset.mem_singleton_self v)
  obtain ⟨J₀, J₁, c, c', h₀, h₁, h01, hc, hc', e⟩ := siteOp_weyl_form v hl
  have hP : pauli s = c • (J₁ * J₀ᴴ) + c' • (J₀ * J₁ᴴ) := (pauli_eq_siteOp hs).trans e
  have h2 : ‖(((2 : ℕ) : ℂ) ^ n)⁻¹‖ ^ (2 * K) = ((4 : ℝ) ^ (n * K))⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast, inv_pow, ← pow_mul, show n * (2 * K) = 2 * (n * K) by ring, pow_mul]
    norm_num
  have h : ∀ U : UG (Reg n 2), (‖pc ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * pauli s *
      (U : Matrix (Reg n 2) (Reg n 2) ℂ)) a‖ ^ 2) ^ K = (4 ^ (n * K))⁻¹ *
        ‖((pauli a)ᴴ * ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * pauli s *
          (U : Matrix (Reg n 2) (Reg n 2) ℂ))).trace‖ ^ (2 * K) := by
    intro U
    unfold pc
    rw [← pow_mul, norm_mul, mul_pow, h2]
  simp only [h]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hP]
  exact integral_trace_pow_le h₀ h₁ h01 (Rqc.pauliStr_mem_unitary a) hc hc' K

theorem pow_sum_le {κ : Type*} {F : Finset κ} (hF : F.Nonempty) {f : κ → ℝ} (hf : ∀ a, 0 ≤ f a) (K : ℕ) :
    (∑ a ∈ F, f a) ^ K ≤ (F.card : ℝ) ^ K * ∑ a ∈ F, f a ^ K := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F f hF
  have h1 := Finset.sum_le_card_nsmul F f (f m) hmax
  rw [nsmul_eq_mul] at h1
  have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => hf a) h1 K
  rw [mul_pow] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) K))
  exact Finset.single_le_sum (f := fun a => f a ^ K) (fun a _ => pow_nonneg (hf a) K) hm

theorem card_inside_singleton (y : Fin n) : (inside 2 {y} : Finset (PString n 2)).card = 3 := by
  have h := RelativeMixed.card_inside (q := 2) ({y} : Finset (Fin n))
  rw [Finset.card_singleton, pow_one] at h
  have h1 : (((inside 2 {y} : Finset (PString n 2)).card : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by
    rw [h]
    norm_num
  exact_mod_cast h1

theorem integral_blochSq_pow_le (K : ℕ) {s : PString n 2} {v : Fin n} (hs : supp s = {v}) (y : Fin n) :
    ∫ U : UG (Reg n 2), blochSq y ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * pauli s *
      (U : Matrix (Reg n 2) (Reg n 2) ℂ)) ^ K ∂haar (Reg n 2) ≤
        3 ^ K * (3 * ((4 ^ (n * K))⁻¹ * momentConst K)) := by
  have hcard := card_inside_singleton y
  have hne : (inside 2 {y} : Finset (PString n 2)).Nonempty := Finset.card_pos.1 (by rw [hcard]; norm_num)
  have hi : ∀ a : PString n 2, Integrable (fun U : UG (Reg n 2) =>
      (‖pc ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * pauli s * (U : Matrix (Reg n 2) (Reg n 2) ℂ)) a‖ ^ 2) ^ K)
        (haar (Reg n 2)) := fun a =>
    integrable_haar_of_continuous (((continuous_pcConj (pauli s) a).norm.pow 2).pow K)
  have hb : Continuous fun U : UG (Reg n 2) => blochSq y ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * pauli s *
      (U : Matrix (Reg n 2) (Reg n 2) ℂ)) ^ K :=
    ((continuous_blochSq y).comp (continuous_conj continuous_subtype_val (pauli s))).pow K
  calc ∫ U : UG (Reg n 2), blochSq y ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * pauli s *
        (U : Matrix (Reg n 2) (Reg n 2) ℂ)) ^ K ∂haar (Reg n 2)
      ≤ ∫ U : UG (Reg n 2), 3 ^ K * ∑ a ∈ inside 2 {y}, (‖pc ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * pauli s *
          (U : Matrix (Reg n 2) (Reg n 2) ℂ)) a‖ ^ 2) ^ K ∂haar (Reg n 2) := by
        refine integral_mono (integrable_haar_of_continuous hb)
          ((integrable_finsetSum _ fun a _ => hi a).const_mul _) fun U => ?_
        have h := pow_sum_le hne (f := fun a => ‖pc ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * pauli s *
          (U : Matrix (Reg n 2) (Reg n 2) ℂ)) a‖ ^ 2) (fun a => sq_nonneg _) K
        rw [hcard, Nat.cast_ofNat] at h
        exact h
    _ = 3 ^ K * ∑ a ∈ inside 2 {y}, ∫ U : UG (Reg n 2), (‖pc ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * pauli s *
          (U : Matrix (Reg n 2) (Reg n 2) ℂ)) a‖ ^ 2) ^ K ∂haar (Reg n 2) := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ => hi a]
    _ ≤ 3 ^ K * ∑ _a ∈ (inside 2 {y} : Finset (PString n 2)), (4 ^ (n * K))⁻¹ * momentConst K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => integral_pc_pow_le K hs a) (by positivity)
    _ = 3 ^ K * (3 * ((4 ^ (n * K))⁻¹ * momentConst K)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]

/-! ## The test as a sum of squared forms -/

/-- The row and column indices of the monomial with the pair `g m` in the `m`-th factor. -/
def prodIdx {K : ℕ} (g : Fin K → MixedIdx n 2) : PReg n 2 K K × PReg n 2 K K :=
  ((fun m => (g m).1.1 0, fun m => (g m).1.2 0), (fun m => (g m).2.1 0, fun m => (g m).2.2 0))

/-- The coefficients of the product of the Pauli coefficients `a 0, …, a (K - 1)` of `U† P U`. -/
def prodVec {K : ℕ} (P : Matrix (Reg n 2) (Reg n 2) ℂ) (a : Fin K → PString n 2)
    (s : PReg n 2 K K × PReg n 2 K K) : ℂ :=
  star (∑ g : Fin K → MixedIdx n 2, if s = prodIdx g then ∏ m, pcCoeff P (a m) (g m) else 0)

/-- A product of `K` Pauli coefficients of `U† P U` is a linear form in `U^{⊗K} ⊗ Ū^{⊗K}`. -/
theorem secForm_prodVec {K : ℕ} (P : Matrix (Reg n 2) (Reg n 2) ℂ) (a : Fin K → PString n 2)
    (U : Matrix (Reg n 2) (Reg n 2) ℂ) : secForm (prodVec P a) U = ∏ m, pc (Uᴴ * P * U) (a m) := by
  have h1 : ∀ x y : PReg n 2 1 1, parRep 1 1 U x y = U (x.1 0) (y.1 0) * star (U (x.2 0) (y.2 0)) := by
    intro x y
    simp [parRep]
  have h2 : ∏ m, pc (Uᴴ * P * U) (a m) =
      ∑ g : Fin K → MixedIdx n 2, ∏ m, pcCoeff P (a m) (g m) * parRep 1 1 U (g m).1 (g m).2 := by
    rw [Finset.prod_congr rfl fun m _ => (sum_pcCoeff P U (a m)).symm]
    exact Fintype.prod_sum fun (m : Fin K) (k : MixedIdx n 2) => pcCoeff P (a m) k * parRep 1 1 U k.1 k.2
  rw [h2]
  unfold secForm prodVec
  simp only [star_star, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.prod_mul_distrib]
  refine congrArg (fun z : ℂ => (∏ m, pcCoeff P (a m) (g m)) * z) ?_
  change (∏ m, U ((g m).1.1 0) ((g m).2.1 0)) * ∏ m, star (U ((g m).1.2 0) ((g m).2.2 0)) = _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ => (h1 (g m).1 (g m).2).symm

theorem blochSq_pow_eq (K : ℕ) (y : Fin n) (P U : Matrix (Reg n 2) (Reg n 2) ℂ) :
    blochSq y (Uᴴ * P * U) ^ K =
      ∑ f : Fin K → ↥(inside 2 {y} : Finset (PString n 2)),
        Complex.normSq (secForm (prodVec P fun m => (f m : PString n 2)) U) := by
  have h : blochSq y (Uᴴ * P * U) =
      ∑ a : ↥(inside 2 {y} : Finset (PString n 2)), ‖pc (Uᴴ * P * U) (a : PString n 2)‖ ^ 2 :=
    (Finset.sum_coe_sort (inside 2 {y} : Finset (PString n 2)) fun a => ‖pc (Uᴴ * P * U) a‖ ^ 2).symm
  rw [h, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [secForm_prodVec, Complex.normSq_eq_norm_sq, norm_prod, Finset.prod_pow]

theorem continuous_normSq_secForm {K : ℕ} (z : PReg n 2 K K × PReg n 2 K K → ℂ) :
    Continuous fun U : UG (Reg n 2) => Complex.normSq (secForm z (U : Matrix (Reg n 2) (Reg n 2) ℂ)) := by
  unfold secForm
  exact Complex.continuous_normSq.comp (continuous_finsetSum _ fun s _ =>
    continuous_const.mul (continuous_parRep_apply K K s.1 s.2 continuous_subtype_val))

theorem integral_blochSum_eq (K : ℕ) (s : PString n 2) (ν : Measure (UG (Reg n 2))) [IsFiniteMeasure ν] :
    ∫ U : UG (Reg n 2), blochSum K s (U : Matrix (Reg n 2) (Reg n 2) ℂ) ∂ν =
      ∑ y : Fin n, ∑ f : Fin K → ↥(inside 2 {y} : Finset (PString n 2)),
        formAvg ν (prodVec (pauli s) fun m => (f m : PString n 2)) := by
  have hi : ∀ (y : Fin n) (f : Fin K → ↥(inside 2 {y} : Finset (PString n 2))), Integrable (fun U : UG (Reg n 2) =>
      Complex.normSq (secForm (prodVec (pauli s) fun m => (f m : PString n 2))
        (U : Matrix (Reg n 2) (Reg n 2) ℂ))) ν := fun y f =>
    Rqc.integrable_of_continuous ν (continuous_normSq_secForm _)
  unfold blochSum
  simp only [blochSq_pow_eq]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun f _ => hi y f]
  exact Finset.sum_congr rfl fun y _ => integral_finsetSum _ fun f _ => hi y f

end PairsTest

/-- **Random pairs.** `s` is a Pauli operator at one site. -/
theorem pow_le_integral_blochSum {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) (hn : 2 ≤ n) {s : PString n 2} {v : Fin n}
    (hs : supp s = {v}) (T : ℕ) :
    (1 - 2 / (n : ℝ) * (1 - 2 * gateFloor K)) ^ T ≤
      ∫ U : UG (Reg n 2), blochSum K s (U : Matrix (Reg n 2) (Reg n 2) ℂ) ∂randomEdgeLaw 2 (unifW n) T := by
  obtain ⟨ζ, hζ, hP⟩ := PairsTest.exists_phase_pauli hs
  have h1 : ∫ U : UG (Reg n 2), blochSum K s (U : Matrix (Reg n 2) (Reg n 2) ℂ) ∂randomEdgeLaw 2 (unifW n) T =
      PairsTest.meanSum K (ζ • pauli s) T := by
    refine (ApproxDesign.integral_randomEdgeLaw (ApproxDesign.unifW_nonneg hn) T
      (PairsTest.continuous_blochSum K s)).trans ?_
    unfold PairsTest.meanSum
    refine Finset.sum_congr rfl fun S _ => ?_
    refine congrArg (fun x : ℝ => schedWeight (unifW n) S * x) (integral_congr_ae (.of_forall fun g => ?_))
    exact PairsTest.blochSum_eq_siteSum hζ K s (circuit S g)
  have h2 : 1 ≤ PairsTest.siteSum K (ζ • pauli s) := by
    rw [PairsTest.siteSum_smul hζ]
    exact PairsTest.one_le_siteSum K hs
  rw [h1]
  refine le_trans ?_ (PairsTest.pow_mul_le_meanSum hn hK hK' hP T)
  exact le_mul_of_one_le_right (pow_nonneg (PairsTest.rate_nonneg hn K) T) h2

/-- **Haar.** The constant depends on `K` only. -/
theorem integral_haar_blochSum_le (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (s : PString n 2) (v : Fin n), supp s = {v} →
    ∫ U : UG (Reg n 2), blochSum K s (U : Matrix (Reg n 2) (Reg n 2) ℂ) ∂haar (Reg n 2) ≤ C * n / 4 ^ (n * K) := by
  refine ⟨3 ^ K * (3 * PairsTest.momentConst K),
    mul_pos (by positivity) (mul_pos (by norm_num) (PairsTest.momentConst_pos K)), fun n s v hs => ?_⟩
  have hi : ∀ y : Fin n, Integrable (fun U : UG (Reg n 2) => blochSq y ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ *
      pauli s * (U : Matrix (Reg n 2) (Reg n 2) ℂ)) ^ K) (haar (Reg n 2)) := fun y =>
    integrable_haar_of_continuous (((PairsTest.continuous_blochSq y).comp
      (PairsTest.continuous_conj continuous_subtype_val (pauli s))).pow K)
  unfold blochSum
  rw [integral_finsetSum _ fun y _ => hi y]
  refine (Finset.sum_le_sum fun y _ => PairsTest.integral_blochSq_pow_le K hs y).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  ring

/-- **Strong relative error** bounds the mean of the test. -/
theorem integral_blochSum_le_of_design {K t : ℕ} (hK : 2 * K ≤ t) {ν : Measure (UG (Reg n 2))} {ε : ℝ}
    (h : IsStrongRelativeDesign ν t ε) (s : PString n 2) :
    ∫ U : UG (Reg n 2), blochSum K s (U : Matrix (Reg n 2) (Reg n 2) ℂ) ∂ν ≤
      (1 + ε) * ∫ U : UG (Reg n 2), blochSum K s (U : Matrix (Reg n 2) (Reg n 2) ℂ) ∂haar (Reg n 2) := by
  have hν : IsProbabilityMeasure ν := h.1
  have hne : Nonempty (Reg n 2) := nonempty_reg (n := n) (q := 2) (by norm_num)
  have hK2 : K + K ≤ t := by omega
  rw [PairsTest.integral_blochSum_eq K s ν, PairsTest.integral_blochSum_eq K s (haar (Reg n 2)), Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun f _ => (formAvg_bounds_of_isStrongRelativeDesign h hK2 _).2

end StrongKDesign.SlowestGraphConstants

end
