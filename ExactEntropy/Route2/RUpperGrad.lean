import ExactEntropy.Route2.Gradient
import ExactEntropy.Variance.UpperGrad
import RqcLean.Matrix.Frobenius
import ExactEntropy.HaarStep
import RqcLean.Matrix.AffSq
import RqcLean.Matrix.EntropyGrad
import RqcLean.Matrix.Frame
import RqcLean.Matrix.Klein
import RqcLean.Matrix.Loewner
import RqcLean.Matrix.Log

/-!
# The upper gradient of the remainder `R = h − h₀ − ℓ` (route2 plan, row `RUpperGrad`, §0.6)

Setting (swap form, `route2_note` §3 with the factor form of plan §0.1): the current state is
`Y = G Gᴴ ≻ 0`, `N₀ = Gᴴ G`, and for `u ∈ U(d)`, `C′ = Cu C u = u C uᴴ`,
`Nst G C u = Gᴴ (u (1+C) uᴴ) G = N₀ + Gᴴ C′ G` (the new state, unitarily similar to `step B u Y`
when `B Bᴴ = 1 + C`, `hR_eq_step`).

* `hR u = P^s S (Nst u)`, `Zbar = G (gradPk B s N₀) Gᴴ` (Gradient.lean), `ellR u = re tr(Z̄ C′)`,
  `RR u = hR u − P^s S (N₀) − ellR u`.
* `DK B G C s V u = gradS(push V (Nst u)) − gradS(push V N₀)`: the increment of the gradient along
  the future path `V` (in the pushed frame). Pulled back to the `C′`-frame it is
  `pb V (DK V u) = G W_V (DK V u) W_Vᴴ Gᴴ` (the note's `D_K(U) = Z_K(C′) − Z_K(0)`), with
  `‖pb V (DK V u)‖₂² = Nw (push V N₀) (DK V u)` (`hs_pb`).
* `GammaR u = 2ε · E_V √(Nw (push V N₀) (DK V u))`.

Main results: `continuous_RR`, `RR_phase`, `continuous_GammaR`, `GammaR_nonneg`, and
`RR_upperGrad`: `∀ u, ∀ δ > 0, ∀ᶠ v in 𝓝 u, |RR v − RR u| ≤ (GammaR u + δ) · hs(v − u)`.

Derivative-free proof: the two-sided Klein inequality in gradient form (`klein_grad`),
`(T′/T)⟨∇S(X′),X′−X⟩ ≤ S(X′) − S(X) ≤ (T/T′)⟨∇S(X),X′−X⟩`, applied along each future path, plus the
exact identity `vCvᴴ − uCuᴴ = u((uᴴv − 1)C − C(uᴴv − 1))vᴴ` and the commutator bound.
-/

open Rqc
open MeasureTheory Matrix Rqc
open scoped ComplexOrder

noncomputable section

namespace Route2

open Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Definitions -/

/-- `C′ = u C uᴴ` -/
def Cu (C : Mat) (u : Rqc.UG d) : Mat := (u : Mat) * C * (u : Mat)ᴴ

/-- the new state in swap form, `Gᴴ u(1+C)uᴴ G` -/
def Nst (G C : Mat) (u : Rqc.UG d) : Mat := Gᴴ * ((u : Mat) * (1 + C) * (u : Mat)ᴴ) * G

/-- the step function `h(u) = P^s S (Nst u)` -/
def hR (B G C : Mat) (s : ℕ) (u : Rqc.UG d) : ℝ := Pk B Rqc.vnEntropy s (Nst G C u)

/-- `Z̄ = G (gradPk B s N₀) Gᴴ` -/
def Zbar (B G : Mat) (s : ℕ) : Mat := G * gradPk B s (Gᴴ * G) * Gᴴ

/-- the linear part `ℓ(u) = re tr(Z̄ C′)` -/
def ellR (B G C : Mat) (s : ℕ) (u : Rqc.UG d) : ℝ := (Zbar B G s * Cu C u).trace.re

/-- the remainder `R = h − h₀ − ℓ`, `h₀ = P^s S (N₀)` -/
def RR (B G C : Mat) (s : ℕ) (u : Rqc.UG d) : ℝ :=
  hR B G C s u - Pk B Rqc.vnEntropy s (Gᴴ * G) - ellR B G C s u

/-- the gradient increment along the future path `V` (pushed frame) -/
def DK (B G C : Mat) (s : ℕ) (V : Fin s → Rqc.UG d) (u : Rqc.UG d) : Mat :=
  gradS (push B s V (Nst G C u)) - gradS (push B s V (Gᴴ * G))

/-- pull-back to the `C′`-frame: `G W_V M W_Vᴴ Gᴴ` -/
def pb (B G : Mat) (s : ℕ) (V : Fin s → Rqc.UG d) (M : Mat) : Mat :=
  G * (Walk.W B s V * M * (Walk.W B s V)ᴴ) * Gᴴ

/-- `Γ_R(u) = 2ε · E_V √N(D_K(u))` -/
def GammaR (B G C : Mat) (ε : ℝ) (s : ℕ) (u : Rqc.UG d) : ℝ :=
  2 * ε * ∫ V, Real.sqrt (Rqc.sandwichNormSq (push B s V (Gᴴ * G)) (DK B G C s V u)) ∂Walk.P s

/-! ## Linear algebra -/

/-- Cauchy–Schwarz in HS: `|re tr(A M)| ≤ hs A · hs M` -/
theorem abs_re_trace_mul_le (A M : Mat) : |(A * M).trace.re| ≤ hs A * hs M := by
  have h1 : |(A * M).trace.re| ≤ ∑ i, ∑ j, ‖A i j‖ * ‖M j i‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [trace, diag, mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => (norm_mul _ _).le))
  have h2 : ∑ i, ∑ j, ‖A i j‖ * ‖M j i‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖M j i‖ ^ 2) := by
    rw [← Fintype.sum_prod_type' (fun i j => ‖A i j‖ * ‖M j i‖),
      ← Fintype.sum_prod_type' (fun i j => ‖A i j‖ ^ 2),
      ← Fintype.sum_prod_type' (fun i j => ‖M j i‖ ^ 2)]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h3 : ∑ i, ∑ j, ‖M j i‖ ^ 2 = Rqc.frobSq M := by
    unfold Rqc.frobSq; exact Finset.sum_comm
  rw [h3] at h2
  exact h1.trans h2

/-- commutator bound `‖P C − C P‖₂² ≤ (2ε)² ‖P‖₂²` for `−ε ⪯ C ⪯ ε` -/
theorem frobSq_comm_C {C : Mat} {ε : ℝ} (hC : Cᴴ = C)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef) (P : Mat) :
    Rqc.frobSq (P * C - C * P) ≤ (2 * ε) ^ 2 * Rqc.frobSq P := by
  have hCe := spec_eq (show C.IsHermitian from hC)
  have hVu := (Matrix.IsHermitian.eigenvectorUnitary (show C.IsHermitian from hC)).2
  have hγ : ∀ i, |Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC) i| ≤ ε := by
    intro i
    have hd := diag_le_of_psd hVu (Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC))
      ε (by rw [← hCe]; exact hup) i
    have hd2 := diag_ge_of_psd hVu (Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC))
      (-ε) (by
        rw [← hCe]
        have : C - (-ε) • (1 : Mat) = ε • (1 : Mat) + C := by rw [neg_smul, sub_neg_eq_add, add_comm]
        rw [this]; exact hlo) i
    exact abs_le.mpr ⟨hd2, hd⟩
  have := frobSq_comm_le hVu hγ P
  rw [← hCe] at this
  exact this

theorem hs_comm_C {C : Mat} {ε : ℝ} (hε0 : 0 ≤ ε) (hC : Cᴴ = C)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef) (P : Mat) :
    hs (P * C - C * P) ≤ 2 * ε * hs P := by
  unfold hs
  calc Real.sqrt (Rqc.frobSq (P * C - C * P)) ≤ Real.sqrt ((2 * ε) ^ 2 * Rqc.frobSq P) :=
        Real.sqrt_le_sqrt (frobSq_comm_C hC hup hlo P)
    _ = 2 * ε * Real.sqrt (Rqc.frobSq P) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- exact identity `vCvᴴ − uCuᴴ = u((uᴴv − 1)C − C(uᴴv − 1))vᴴ` -/
theorem Cu_sub (C : Mat) (u v : Rqc.UG d) :
    Cu C v - Cu C u =
      (u : Mat) * (((u : Mat)ᴴ * v - 1) * C - C * ((u : Mat)ᴴ * v - 1)) * (v : Mat)ᴴ := by
  have hu : (u : Mat) * (u : Mat)ᴴ = 1 := mem_unitaryGroup_iff.mp u.2
  have hv : (v : Mat) * (v : Mat)ᴴ = 1 := mem_unitaryGroup_iff.mp v.2
  unfold Cu
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  have e1 : (u : Mat) * ((u : Mat)ᴴ * (v : Mat) * C) * (v : Mat)ᴴ = (v : Mat) * C * (v : Mat)ᴴ := by
    simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have e2 : (u : Mat) * (C * ((u : Mat)ᴴ * (v : Mat))) * (v : Mat)ᴴ = (u : Mat) * C * (u : Mat)ᴴ := by
    simp only [Matrix.mul_assoc, hv, Matrix.mul_one]
  rw [e1, e2]
  abel

/-- the pairing bound `|re tr(A (vCvᴴ − uCuᴴ))| ≤ 2ε hs A hs(v − u)` -/
theorem abs_pair_le {C : Mat} {ε : ℝ} (hε0 : 0 ≤ ε) (hC : Cᴴ = C)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (A : Mat) (u v : Rqc.UG d) :
    |(A * (Cu C v - Cu C u)).trace.re| ≤ 2 * ε * hs A * hs ((v : Mat) - (u : Mat)) := by
  rw [Cu_sub]
  set P := (u : Mat)ᴴ * v - 1
  refine (abs_re_trace_mul_le _ _).trans ?_
  have hsM : hs ((u : Mat) * (P * C - C * P) * (v : Mat)ᴴ) = hs (P * C - C * P) := by
    unfold hs
    have hvs : (v : Mat)ᴴ = star (v : Mat) := rfl
    rw [hvs, frobSq_mul_right (star_mem v.2), frobSq_mul_left u.2]
  have hP : hs P = hs ((v : Mat) - (u : Mat)) := by
    rw [hs_conj_sub u.2, hs_sub_comm]
  rw [hsM]
  calc hs A * hs (P * C - C * P) ≤ hs A * (2 * ε * hs P) :=
        mul_le_mul_of_nonneg_left (hs_comm_C hε0 hC hup hlo P) (hs_nonneg A)
    _ = 2 * ε * hs A * hs ((v : Mat) - (u : Mat)) := by rw [hP]; ring

/-! ## Positivity, algebra and continuity of the states -/

section states

variable {G C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}

theorem one_add_posDef (hε1 : ε < 1) (hlo : (ε • (1 : Mat) + C).PosSemidef) : (1 + C).PosDef := by
  have e : 1 + C = (1 - ε) • (1 : Mat) + (ε • (1 : Mat) + C) := by
    rw [sub_smul, one_smul]; abel
  rw [e]
  exact (PosDef.one.smul (by linarith)).add_posSemidef hlo

theorem Nst_posDef (hG : IsUnit G.det) (hε1 : ε < 1) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (u : Rqc.UG d) : (Nst G C u).PosDef := by
  have hA := one_add_posDef hε1 hlo
  have hud : IsUnit ((u : Mat)ᴴ).det :=
    isUnit_det_of_right_inverse (mem_unitaryGroup_iff'.mp u.2)
  have h1 := hA.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hud))
  rw [conjTranspose_conjTranspose] at h1
  exact h1.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hG))

theorem N0_posDef (hG : IsUnit G.det) : (Gᴴ * G).PosDef := by
  have h := PosDef.one.conjTranspose_mul_mul_same (n := Fin d) (mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hG))
  rwa [Matrix.mul_one] at h

theorem Nst_sub (u v : Rqc.UG d) :
    Nst G C v - Nst G C u = Gᴴ * (Cu C v - Cu C u) * G := by
  have hu : (u : Mat) * (u : Mat)ᴴ = 1 := mem_unitaryGroup_iff.mp u.2
  have hv : (v : Mat) * (v : Mat)ᴴ = 1 := mem_unitaryGroup_iff.mp v.2
  unfold Nst Cu
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu, hv, Matrix.mul_sub,
    Matrix.sub_mul]
  abel

theorem continuous_Cu (C : Mat) : Continuous fun u : Rqc.UG d => Cu C u := by
  unfold Cu
  exact (Rqc.continuous_coe.matrix_mul continuous_const).matrix_mul
    Rqc.continuous_coe.matrix_conjTranspose

theorem continuous_Nst (G C : Mat) : Continuous fun u : Rqc.UG d => Nst G C u := by
  unfold Nst
  exact (continuous_const.matrix_mul ((Rqc.continuous_coe.matrix_mul continuous_const).matrix_mul
    Rqc.continuous_coe.matrix_conjTranspose)).matrix_mul continuous_const

theorem continuous_push_Nst (B G C : Mat) (s : ℕ) :
    Continuous fun p : Rqc.UG d × (Fin s → Rqc.UG d) => push B s p.2 (Nst G C p.1) := by
  have hW : Continuous fun p : Rqc.UG d × (Fin s → Rqc.UG d) => Walk.W B s p.2 :=
    (Walk.continuous_W B s).comp continuous_snd
  have hN : Continuous fun p : Rqc.UG d × (Fin s → Rqc.UG d) => Nst G C p.1 :=
    (continuous_Nst G C).comp continuous_fst
  unfold push
  exact (hW.matrix_conjTranspose.matrix_mul hN).matrix_mul hW

end states

/-! ## Klein's inequality in gradient form -/

theorem cfc_log_eq_mlog {X : Mat} (hX : X.IsHermitian) : cfc Real.log X = mlog X := by
  rw [hX.cfc_eq, mlog_of_isHermitian hX]

theorem Lm_eq_gradS (hd : 0 < d) {X : Mat} (hX : X.PosDef) :
    Rqc.vnEntropyL X = ((-X.trace.re : ℝ) : ℂ) • gradS X := by
  have hT := Rqc.trace_re_pos hd hX
  unfold Rqc.vnEntropyL gradS
  rw [mlog_smul hX (inv_pos.mpr hT), cfc_log_eq_mlog hX.1, smul_smul, ← Complex.ofReal_mul,
    neg_mul_neg, mul_inv_cancel₀ hT.ne', Complex.ofReal_one, one_smul, Real.log_inv,
    Complex.coe_smul, sub_smul, neg_smul]
  abel

/-- **Klein in gradient form**: `S(X′) − S(X) ≤ (T/T′) re tr(∇S(X)(X′ − X))` -/
theorem klein_grad (hd : 0 < d) {X' X : Mat} (hX' : X'.PosDef) (hX : X.PosDef) :
    Rqc.vnEntropy X' - Rqc.vnEntropy X ≤ X.trace.re / X'.trace.re * (gradS X * (X' - X)).trace.re := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hT := Rqc.trace_re_pos hd hX
  have hT' := Rqc.trace_re_pos hd hX'
  have tr1 : ∀ (Y : Mat), 0 < Y.trace.re → ((Y.trace.re)⁻¹ • Y).trace.re = 1 := fun Y h => by
    rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]; field_simp
  have hD := Drel_nonneg (hX'.smul (inv_pos.mpr hT')).posSemidef (hX.smul (inv_pos.mpr hT))
    (tr1 _ hT') (tr1 _ hT)
  rw [S_diff_eq_unnorm hd hX' hX, Lm_eq_gradS hd hX]
  have h0 := trace_mul_gradS hX
  set g := gradS X
  have e1 : ((X'.trace.re⁻¹ • X' - X.trace.re⁻¹ • X) * (((-X.trace.re : ℝ) : ℂ) • g)).trace.re
      = -(X.trace.re / X'.trace.re) * (X' * g).trace.re + (X * g).trace.re := by
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
      Complex.sub_re, Complex.real_smul, smul_eq_mul, Complex.re_ofReal_mul]
    field_simp
    ring
  have e2 : (g * (X' - X)).trace.re = (X' * g).trace.re - (X * g).trace.re := by
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, trace_mul_comm g X', trace_mul_comm g X]
  rw [e1, e2, h0, Complex.zero_re]
  linarith

/-- two-sided Klein with error terms, around an arbitrary linearisation `g₀` -/
theorem two_sided_err (hd : 0 < d) {X X' : Mat} (hX : X.PosDef) (hX' : X'.PosDef) (g₀ : Mat) :
    |Rqc.vnEntropy X' - Rqc.vnEntropy X - (g₀ * (X' - X)).trace.re| ≤
      |((gradS X - g₀) * (X' - X)).trace.re|
      + |X.trace.re / X'.trace.re - 1| * |(gradS X * (X' - X)).trace.re|
      + |((gradS X' - gradS X) * (X' - X)).trace.re|
      + |X'.trace.re / X.trace.re - 1| * |(gradS X' * (X' - X)).trace.re| := by
  have h1 := klein_grad hd hX' hX
  have h2 := klein_grad hd hX hX'
  have e : ∀ M M' : Mat, ((M - M') * (X' - X)).trace.re
      = (M * (X' - X)).trace.re - (M' * (X' - X)).trace.re := fun M M' => by
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re]
  have e3 : (gradS X' * (X - X')).trace.re = -(gradS X' * (X' - X)).trace.re := by
    rw [← neg_sub X' X, Matrix.mul_neg, trace_neg, Complex.neg_re]
  rw [e3] at h2
  rw [e, e]
  set a₀ := (g₀ * (X' - X)).trace.re
  set a := (gradS X * (X' - X)).trace.re
  set a' := (gradS X' * (X' - X)).trace.re
  set r := X.trace.re / X'.trace.re
  set r' := X'.trace.re / X.trace.re
  have p1 : (r - 1) * a ≤ |r - 1| * |a| := by rw [← abs_mul]; exact le_abs_self _
  have p2 : -((r' - 1) * a') ≤ |r' - 1| * |a'| := by rw [← abs_mul]; exact neg_le_abs _
  have q1 := le_abs_self (a - a₀)
  have q2 := neg_le_abs (a - a₀)
  have q3 := neg_le_abs (a' - a)
  have n1 : 0 ≤ |r - 1| * |a| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have n2 : 0 ≤ |a' - a| := abs_nonneg _
  have n3 : 0 ≤ |r' - 1| * |a'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Pairings, pull-backs and integral representations -/

theorem trace_pair (B G C : Mat) (s : ℕ) (V : Fin s → Rqc.UG d) (u v : Rqc.UG d)
    (M : Mat) :
    (M * (push B s V (Nst G C v) - push B s V (Nst G C u))).trace
      = (pb B G s V M * (Cu C v - Cu C u)).trace := by
  have e : push B s V (Nst G C v) - push B s V (Nst G C u)
      = (Walk.W B s V)ᴴ * (Gᴴ * (Cu C v - Cu C u) * G) * Walk.W B s V := by
    rw [← Nst_sub]; unfold push; simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  unfold pb
  set W := Walk.W B s V
  set E := Cu C v - Cu C u
  rw [show M * (Wᴴ * (Gᴴ * E * G) * W) = (M * Wᴴ * Gᴴ * E) * (G * W) by
    simp only [Matrix.mul_assoc], trace_mul_comm]
  congr 1
  simp only [Matrix.mul_assoc]

/-- `‖pb V M‖₂ = √(Nw (push V N₀) M)` -/
theorem hs_pb (B G : Mat) (s : ℕ) (V : Fin s → Rqc.UG d) (M : Mat) :
    hs (pb B G s V M) = Real.sqrt (Rqc.sandwichNormSq (push B s V (Gᴴ * G)) M) := by
  have key : Rqc.sandwichNormSq (Gᴴ * G) (Walk.W B s V * M * (Walk.W B s V)ᴴ) = Rqc.sandwichNormSq (push B s V (Gᴴ * G)) M := by
    set W := Walk.W B s V
    set X := Gᴴ * G * W * M * Wᴴ * (Gᴴ * G) * W * Mᴴ
    have e1 : Gᴴ * G * (W * M * Wᴴ) * (Gᴴ * G) * (W * M * Wᴴ)ᴴ = X * Wᴴ := by
      simp only [X, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have e2 : Wᴴ * X = push B s V (Gᴴ * G) * M * push B s V (Gᴴ * G) * Mᴴ := by
      simp only [X, push, W, Matrix.mul_assoc]
    unfold Rqc.sandwichNormSq
    rw [e1, trace_mul_comm X Wᴴ, e2]
  rw [hs, pb, frobSq_conj_eq_Nw, key]

theorem continuous_pb (B G : Mat) (s : ℕ) {α : Type*} [TopologicalSpace α]
    {V : α → Fin s → Rqc.UG d} {M : α → Mat} (hV : Continuous V) (hM : Continuous M) :
    Continuous fun a => pb B G s (V a) (M a) := by
  unfold pb
  have hW : Continuous fun a => Walk.W B s (V a) := (Walk.continuous_W B s).comp hV
  exact (continuous_const.matrix_mul ((hW.matrix_mul hM).matrix_mul hW.matrix_conjTranspose)).matrix_mul
    continuous_const

/-! ## The main estimate -/

section main

variable {B G C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}

/-- the error integrand (continuous in `(v, V)`, zero at `v = u`) -/
def errV (B G C : Mat) (s : ℕ) (u v : Rqc.UG d) (V : Fin s → Rqc.UG d) : ℝ :=
  |(push B s V (Nst G C u)).trace.re / (push B s V (Nst G C v)).trace.re - 1|
      * hs (pb B G s V (gradS (push B s V (Nst G C u))))
    + hs (pb B G s V (gradS (push B s V (Nst G C v)) - gradS (push B s V (Nst G C u))))
    + |(push B s V (Nst G C v)).trace.re / (push B s V (Nst G C u)).trace.re - 1|
      * hs (pb B G s V (gradS (push B s V (Nst G C v))))

theorem errV_nonneg (B G C : Mat) (s : ℕ) (u v : Rqc.UG d) (V : Fin s → Rqc.UG d) :
    0 ≤ errV B G C s u v V := by
  unfold errV
  have := hs_nonneg (d := d)
  have h1 := abs_nonneg ((push B s V (Nst G C u)).trace.re / (push B s V (Nst G C v)).trace.re - 1)
  have h2 := abs_nonneg ((push B s V (Nst G C v)).trace.re / (push B s V (Nst G C u)).trace.re - 1)
  have := mul_nonneg h1 (this (pb B G s V (gradS (push B s V (Nst G C u)))))
  have := mul_nonneg h2 (hs_nonneg (pb B G s V (gradS (push B s V (Nst G C v)))))
  have := hs_nonneg (pb B G s V (gradS (push B s V (Nst G C v)) - gradS (push B s V (Nst G C u))))
  linarith

theorem errV_self (hB : IsUnit B.det) (hG : IsUnit G.det) (hε1 : ε < 1)
    (hlo : (ε • (1 : Mat) + C).PosSemidef) (s : ℕ) (u : Rqc.UG d)
    (V : Fin s → Rqc.UG d) : errV B G C s u u V = 0 := by
  unfold errV
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℂ, hs M = 0 := fun M => by simp [hs, Rqc.frobSq]
    simp only [h0, mul_zero, add_zero]
  have hT := Rqc.trace_re_pos hd (push_posDef hB s V (Nst_posDef hG hε1 hlo u))
  rw [div_self hT.ne', sub_self, sub_self, abs_zero, zero_mul]
  simp only [add_zero, zero_add]
  unfold pb
  simp [hs, Rqc.frobSq]

theorem continuous_push_gen (B G C : Mat) (s : ℕ) {α : Type*} [TopologicalSpace α]
    {w : α → Rqc.UG d} {V : α → Fin s → Rqc.UG d} (hw : Continuous w)
    (hV : Continuous V) : Continuous fun a => push B s (V a) (Nst G C (w a)) := by
  have hW : Continuous fun a => Walk.W B s (V a) := (Walk.continuous_W B s).comp hV
  have hN : Continuous fun a => Nst G C (w a) := (continuous_Nst G C).comp hw
  unfold push
  exact (hW.matrix_conjTranspose.matrix_mul hN).matrix_mul hW

theorem continuous_errV (hB : IsUnit B.det) (hG : IsUnit G.det) (hε1 : ε < 1)
    (hlo : (ε • (1 : Mat) + C).PosSemidef) (s : ℕ) (u : Rqc.UG d) {α : Type*}
    [TopologicalSpace α] {w : α → Rqc.UG d} {V : α → Fin s → Rqc.UG d}
    (hw : Continuous w) (hV : Continuous V) :
    Continuous fun a => errV B G C s u (w a) (V a) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℂ, hs M = 0 := fun M => by simp [hs, Rqc.frobSq]
    simp only [errV, h0, mul_zero, add_zero]
    exact continuous_const
  have hX' := continuous_push_gen B G C s hw hV
  have hX := continuous_push_gen B G C s (continuous_const (y := u)) hV
  have hpd' : ∀ a, (push B s (V a) (Nst G C (w a))).PosDef :=
    fun a => push_posDef hB s (V a) (Nst_posDef hG hε1 hlo (w a))
  have hpd : ∀ a, (push B s (V a) (Nst G C u)).PosDef :=
    fun a => push_posDef hB s (V a) (Nst_posDef hG hε1 hlo u)
  have hg' := continuousOn_gradS.comp_continuous hX' hpd'
  have hg := continuousOn_gradS.comp_continuous hX hpd
  have hT' := continuous_trace_re.comp hX'
  have hT := continuous_trace_re.comp hX
  have hT'0 : ∀ a, (push B s (V a) (Nst G C (w a))).trace.re ≠ 0 :=
    fun a => (Rqc.trace_re_pos hd (hpd' a)).ne'
  have hT0 : ∀ a, (push B s (V a) (Nst G C u)).trace.re ≠ 0 :=
    fun a => (Rqc.trace_re_pos hd (hpd a)).ne'
  unfold errV
  exact ((((hT.div hT' hT'0).sub continuous_const).abs.mul
    (continuous_hs.comp (continuous_pb B G s hV hg))).add
    (continuous_hs.comp (continuous_pb B G s hV (hg'.sub hg)))).add
    ((((hT'.div hT hT0).sub continuous_const).abs.mul
    (continuous_hs.comp (continuous_pb B G s hV hg'))))

/-- continuity of a parameter integral over the path measure -/
theorem continuous_pint {s : ℕ} {f : Rqc.UG d → (Fin s → Rqc.UG d) → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous fun u => ∫ V, f u V ∂Walk.P s := by
  have h := continuous_parametric_integral_of_continuous (μ := Walk.P (d := d) s) hf isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- **Pointwise bound** along a future path `V` -/
theorem pointwise_le (hB : IsUnit B.det) (hG : IsUnit G.det) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hC : Cᴴ = C) (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (s : ℕ) (u v : Rqc.UG d) (V : Fin s → Rqc.UG d) :
    |Rqc.vnEntropy (push B s V (Nst G C v)) - Rqc.vnEntropy (push B s V (Nst G C u))
        - (pb B G s V (gradS (push B s V (Gᴴ * G))) * (Cu C v - Cu C u)).trace.re|
      ≤ 2 * ε * hs ((v : Mat) - (u : Mat)) * (hs (pb B G s V (DK B G C s V u)) + errV B G C s u v V) := by
  have hR0 : 0 ≤ 2 * ε * hs ((v : Mat) - (u : Mat)) * (hs (pb B G s V (DK B G C s V u)) + errV B G C s u v V) :=
    mul_nonneg (mul_nonneg (by linarith) (hs_nonneg _))
      (add_nonneg (hs_nonneg _) (errV_nonneg B G C s u v V))
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp only [Sm_dim_zero rfl, sub_self, Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty,
      Complex.zero_re, abs_zero]
    exact hR0
  set X := push B s V (Nst G C u)
  set X' := push B s V (Nst G C v)
  have hX : X.PosDef := push_posDef hB s V (Nst_posDef hG hε1 hlo u)
  have hX' : X'.PosDef := push_posDef hB s V (Nst_posDef hG hε1 hlo v)
  have h := two_sided_err hd hX hX' (gradS (push B s V (Gᴴ * G)))
  have tp : ∀ M : Mat, (M * (X' - X)).trace.re = (pb B G s V M * (Cu C v - Cu C u)).trace.re :=
    fun M => congrArg Complex.re (trace_pair B G C s V u v M)
  simp only [tp] at h
  have ap : ∀ M : Mat, |(pb B G s V M * (Cu C v - Cu C u)).trace.re|
      ≤ 2 * ε * hs (pb B G s V M) * hs ((v : Mat) - (u : Mat)) :=
    fun M => abs_pair_le hε0 hC hup hlo _ u v
  refine h.trans ?_
  have a1 := ap (gradS X - gradS (push B s V (Gᴴ * G)))
  have a2 := ap (gradS X)
  have a3 := ap (gradS X' - gradS X)
  have a4 := ap (gradS X')
  have m2 := mul_le_mul_of_nonneg_left a2 (abs_nonneg (X.trace.re / X'.trace.re - 1))
  have m4 := mul_le_mul_of_nonneg_left a4 (abs_nonneg (X'.trace.re / X.trace.re - 1))
  have e : 2 * ε * hs ((v : Mat) - (u : Mat)) * (hs (pb B G s V (DK B G C s V u)) + errV B G C s u v V)
      = 2 * ε * hs (pb B G s V (gradS X - gradS (push B s V (Gᴴ * G)))) * hs ((v : Mat) - (u : Mat))
        + |X.trace.re / X'.trace.re - 1| * (2 * ε * hs (pb B G s V (gradS X)) * hs ((v : Mat) - (u : Mat)))
        + 2 * ε * hs (pb B G s V (gradS X' - gradS X)) * hs ((v : Mat) - (u : Mat))
        + |X'.trace.re / X.trace.re - 1| * (2 * ε * hs (pb B G s V (gradS X')) * hs ((v : Mat) - (u : Mat))) := by
    simp only [errV, DK, X, X']; ring
  rw [e]
  linarith

theorem hR_eq_int (hB : IsUnit B.det) (hG : IsUnit G.det) (hε1 : ε < 1)
    (hlo : (ε • (1 : Mat) + C).PosSemidef) (s : ℕ) (u : Rqc.UG d) :
    hR B G C s u = ∫ V, Rqc.vnEntropy (push B s V (Nst G C u)) ∂Walk.P s :=
  Pk_eq_integral WinReg_Sm hB s (Nst_posDef hG hε1 hlo u)

theorem continuous_Sm_push (hB : IsUnit B.det) (hG : IsUnit G.det) (hε1 : ε < 1)
    (hlo : (ε • (1 : Mat) + C).PosSemidef) (s : ℕ) :
    Continuous fun p : Rqc.UG d × (Fin s → Rqc.UG d) => Rqc.vnEntropy (push B s p.2 (Nst G C p.1)) :=
  continuousOn_Sm_posDef.comp_continuous (continuous_push_Nst B G C s)
    fun p => push_posDef hB s p.2 (Nst_posDef hG hε1 hlo p.1)

theorem continuous_pb_grad0 (hB : IsUnit B.det) (hG : IsUnit G.det) (s : ℕ) :
    Continuous fun V : Fin s → Rqc.UG d => pb B G s V (gradS (push B s V (Gᴴ * G))) :=
  continuous_pb B G s continuous_id
    (continuousOn_gradS.comp_continuous (continuous_push_left B s _)
      fun V => push_posDef hB s V (N0_posDef hG))

/-- the linear part as a path average -/
theorem ellR_sub (hB : IsUnit B.det) (hG : IsUnit G.det) (s : ℕ) (u v : Rqc.UG d) :
    ellR B G C s v - ellR B G C s u
      = ∫ V, (pb B G s V (gradS (push B s V (Gᴴ * G))) * (Cu C v - Cu C u)).trace.re ∂Walk.P s := by
  have hF := continuous_gradPk_integrand hB s (N0_posDef hG)
  have e0 : ellR B G C s v - ellR B G C s u = (Zbar B G s * (Cu C v - Cu C u)).trace.re := by
    unfold ellR; rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  rw [e0]
  unfold Zbar gradPk
  rw [mint_mul_left G hF, mint_mul_right _ (continuous_const.matrix_mul hF),
    mint_mul_right _ ((continuous_const.matrix_mul hF).matrix_mul continuous_const),
    trace_mint (((continuous_const.matrix_mul hF).matrix_mul continuous_const).matrix_mul
      continuous_const)]
  have hi : Integrable (fun V : Fin s → Rqc.UG d =>
      (G * (Walk.W B s V * gradS (push B s V (Gᴴ * G)) * (Walk.W B s V)ᴴ) * Gᴴ
        * (Cu C v - Cu C u)).trace) (Walk.P s) :=
    integrable_of_cont ((((continuous_const.matrix_mul hF).matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_trace)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
  rfl

/-- **Upper gradient** of `R` (the `∀ᶠ` clause of `PoincareU`) with `Γ_R = GammaR`. -/
theorem RR_upperGrad (hB : IsUnit B.det) (hG : IsUnit G.det) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hC : Cᴴ = C) (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (s : ℕ) :
    ∀ u : Rqc.UG d, ∀ δ > 0, ∀ᶠ v in nhds u,
      |RR B G C s v - RR B G C s u| ≤ (GammaR B G C ε s u + δ) * hs ((v : Mat) - (u : Mat)) := by
  intro u δ hδ
  set c : Rqc.UG d → ℝ := fun v => ∫ V, errV B G C s u v V ∂Walk.P s with hc
  have hcc : Continuous c := continuous_pint (continuous_errV hB hG hε1 hlo s u
    (w := fun p : Rqc.UG d × (Fin s → Rqc.UG d) => p.1) (V := fun p => p.2)
    continuous_fst continuous_snd)
  have hc0 : c u = 0 := by
    simp only [hc, errV_self hB hG hε1 hlo s u, integral_zero]
  have hcm : Continuous fun v => 2 * ε * c v := continuous_const.mul hcc
  have hev : ∀ᶠ v in nhds u, 2 * ε * c v < δ :=
    hcm.continuousAt.eventually (Iio_mem_nhds (by simp only [hc0, mul_zero]; exact hδ))
  filter_upwards [hev] with v hv
  -- integrands
  have iS : ∀ w : Rqc.UG d, Integrable (fun V => Rqc.vnEntropy (push B s V (Nst G C w))) (Walk.P s) :=
    fun w => integrable_of_cont_re (continuousOn_Sm_posDef.comp_continuous
      (continuous_push_left B s _) fun V => push_posDef hB s V (Nst_posDef hG hε1 hlo w))
  have iL : Integrable (fun V : Fin s → Rqc.UG d =>
      (pb B G s V (gradS (push B s V (Gᴴ * G))) * (Cu C v - Cu C u)).trace.re) (Walk.P s) :=
    integrable_of_cont_re (Complex.continuous_re.comp
      (((continuous_pb_grad0 hB hG s).matrix_mul continuous_const).matrix_trace))
  have eR : RR B G C s v - RR B G C s u = ∫ V, (Rqc.vnEntropy (push B s V (Nst G C v)) - Rqc.vnEntropy (push B s V (Nst G C u))
      - (pb B G s V (gradS (push B s V (Gᴴ * G))) * (Cu C v - Cu C u)).trace.re) ∂Walk.P s := by
    have := ellR_sub hB hG (C := C) s u v
    rw [integral_sub (by exact (iS v).sub (iS u)) iL, integral_sub (iS v) (iS u), ← this,
      ← hR_eq_int hB hG hε1 hlo, ← hR_eq_int hB hG hε1 hlo]
    unfold RR; ring
  -- the bound integrand
  have hDc : Continuous fun V : Fin s → Rqc.UG d => hs (pb B G s V (DK B G C s V u)) := by
    refine continuous_hs.comp (continuous_pb B G s continuous_id ?_)
    unfold DK
    exact (continuousOn_gradS.comp_continuous (continuous_push_left B s _)
        fun V => push_posDef hB s V (Nst_posDef hG hε1 hlo u)).sub
      (continuousOn_gradS.comp_continuous (continuous_push_left B s _)
        fun V => push_posDef hB s V (N0_posDef hG))
  have hEc : Continuous fun V : Fin s → Rqc.UG d => errV B G C s u v V :=
    continuous_errV hB hG hε1 hlo s u (w := fun _ : Fin s → Rqc.UG d => v) (V := id)
      continuous_const continuous_id
  have iD := integrable_of_cont_re (μ := Walk.P (d := d) s) hDc
  have iE := integrable_of_cont_re (μ := Walk.P (d := d) s) hEc
  rw [eR]
  set K := 2 * ε * hs ((v : Mat) - (u : Mat))
  have iA : Integrable (fun V : Fin s → Rqc.UG d => |Rqc.vnEntropy (push B s V (Nst G C v))
      - Rqc.vnEntropy (push B s V (Nst G C u))
      - (pb B G s V (gradS (push B s V (Gᴴ * G))) * (Cu C v - Cu C u)).trace.re|) (Walk.P s) := by
    exact (((iS v).sub (iS u)).sub iL).abs
  have iB : Integrable (fun V : Fin s → Rqc.UG d =>
      K * (hs (pb B G s V (DK B G C s V u)) + errV B G C s u v V)) (Walk.P s) := by
    exact (iD.add iE).const_mul K
  have hpt : ∀ V : Fin s → Rqc.UG d, |Rqc.vnEntropy (push B s V (Nst G C v))
      - Rqc.vnEntropy (push B s V (Nst G C u))
      - (pb B G s V (gradS (push B s V (Gᴴ * G))) * (Cu C v - Cu C u)).trace.re|
      ≤ K * (hs (pb B G s V (DK B G C s V u)) + errV B G C s u v V) :=
    fun V => pointwise_le hB hG hε0 hε1 hC hup hlo s u v V
  refine (abs_integral_le_integral_abs).trans ((integral_mono iA iB hpt).trans ?_)
  rw [integral_const_mul, integral_add iD iE]
  have eG : GammaR B G C ε s u = 2 * ε * ∫ V, hs (pb B G s V (DK B G C s V u)) ∂Walk.P s := by
    unfold GammaR; simp only [hs_pb]
  rw [eG]
  have hh := hs_nonneg ((v : Mat) - (u : Mat))
  have : K *
      ((∫ V, hs (pb B G s V (DK B G C s V u)) ∂Walk.P s) + c v)
      = (2 * ε * ∫ V, hs (pb B G s V (DK B G C s V u)) ∂Walk.P s + 2 * ε * c v)
        * hs ((v : Mat) - (u : Mat)) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (by linarith) hh

/-! ## Continuity, phase invariance, and the bridge to `step` -/

theorem continuous_RR (hB : IsUnit B.det) (hG : IsUnit G.det) (hε1 : ε < 1)
    (hlo : (ε • (1 : Mat) + C).PosSemidef) (s : ℕ) :
    Continuous fun u : Rqc.UG d => RR B G C s u := by
  have h1 : Continuous fun u : Rqc.UG d => hR B G C s u := by
    have e : (fun u : Rqc.UG d => hR B G C s u)
        = fun u => ∫ V, Rqc.vnEntropy (push B s V (Nst G C u)) ∂Walk.P s :=
      funext fun u => hR_eq_int hB hG hε1 hlo s u
    rw [e]
    exact continuous_pint (continuous_Sm_push hB hG hε1 hlo s)
  have h2 : Continuous fun u : Rqc.UG d => ellR B G C s u := by
    unfold ellR
    exact Complex.continuous_re.comp ((continuous_const.matrix_mul (continuous_Cu C)).matrix_trace)
  unfold RR
  exact (h1.sub continuous_const).sub h2

theorem continuous_GammaR (hB : IsUnit B.det) (hG : IsUnit G.det) (hε1 : ε < 1)
    (hlo : (ε • (1 : Mat) + C).PosSemidef) (s : ℕ) :
    Continuous fun u : Rqc.UG d => GammaR B G C ε s u := by
  have e : (fun u : Rqc.UG d => GammaR B G C ε s u)
      = fun u => 2 * ε * ∫ V, hs (pb B G s V (DK B G C s V u)) ∂Walk.P s := by
    funext u; unfold GammaR; simp only [hs_pb]
  rw [e]
  refine continuous_const.mul (continuous_pint ?_)
  have hX' := continuous_push_gen B G C s
    (w := fun p : Rqc.UG d × (Fin s → Rqc.UG d) => p.1) (V := fun p => p.2)
    continuous_fst continuous_snd
  have hX0 : Continuous fun p : Rqc.UG d × (Fin s → Rqc.UG d) =>
      push B s p.2 (Gᴴ * G) := (continuous_push_left B s _).comp continuous_snd
  have hg' := continuousOn_gradS.comp_continuous hX'
    fun p => push_posDef hB s p.2 (Nst_posDef hG hε1 hlo p.1)
  have hg0 := continuousOn_gradS.comp_continuous hX0 fun p => push_posDef hB s p.2 (N0_posDef hG)
  unfold DK
  exact continuous_hs.comp (continuous_pb B G s continuous_snd (hg'.sub hg0))

theorem GammaR_nonneg (hε0 : 0 ≤ ε) (s : ℕ) (u : Rqc.UG d) : 0 ≤ GammaR B G C ε s u :=
  mul_nonneg (by linarith) (integral_nonneg fun _ => Real.sqrt_nonneg _)

/-- `v = z u` (unitaries) ⇒ `v M vᴴ = u M uᴴ` -/
theorem conj_phase {u v : Rqc.UG d} {z : ℂ} (h : (v : Mat) = z • (u : Mat)) (M : Mat) :
    (v : Mat) * M * (v : Mat)ᴴ = (u : Mat) * M * (u : Mat)ᴴ := by
  have hv : (v : Mat) * (v : Mat)ᴴ = 1 := mem_unitaryGroup_iff.mp v.2
  have hu : (u : Mat) * (u : Mat)ᴴ = 1 := mem_unitaryGroup_iff.mp u.2
  have key : ∀ N : Mat, (v : Mat) * N * (v : Mat)ᴴ = (z * star z) • ((u : Mat) * N * (u : Mat)ᴴ) := by
    intro N
    rw [h, conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star z) z]
  have hz : (z * star z) • (1 : Mat) = 1 := by
    have := key 1
    simp only [Matrix.mul_one] at this
    rw [hu, hv] at this
    exact this.symm
  rw [key M, ← Matrix.mul_one ((u : Mat) * M * (u : Mat)ᴴ), ← Matrix.mul_smul, hz]

/-- **phase invariance** of `R` -/
theorem RR_phase (s : ℕ) (u v : Rqc.UG d) (z : ℂ) (h : (v : Mat) = z • (u : Mat)) :
    RR B G C s v = RR B G C s u := by
  have e1 : Nst G C v = Nst G C u := by unfold Nst; rw [conj_phase h]
  have e2 : Cu C v = Cu C u := by unfold Cu; rw [conj_phase h]
  unfold RR hR ellR
  rw [e1, e2]

/-- bridge: with `Y = G Gᴴ` and `B Bᴴ = 1 + C`, `h(u) = P^s S (step B u Y)` -/
theorem hR_eq_step (hBB : B * Bᴴ = 1 + C) (s : ℕ) (u : Rqc.UG d) :
    hR B G C s u = Pk B Rqc.vnEntropy s (HaarTwirl.step B u (G * Gᴴ)) := by
  rw [step_swap (IsSpectral.Pk Sm_spectral B s), hBB]; rfl

end main

end Route2

#print axioms Route2.RR_upperGrad
#print axioms Route2.continuous_RR
#print axioms Route2.continuous_GammaR
#print axioms Route2.RR_phase
#print axioms Route2.GammaR_nonneg
#print axioms Route2.hR_eq_step
#print axioms Route2.hs_pb
#print axioms Route2.klein_grad
