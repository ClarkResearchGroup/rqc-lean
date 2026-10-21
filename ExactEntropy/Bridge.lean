import ExactEntropy.Statement
import ExactEntropy.VarianceStatement
import ExactEntropy.Analysis.DClosedForm
import ExactEntropy.Fluct.Process
import ExactEntropy.Setting
import ExactEntropy.Walk.Process
import ExactEntropy.Variance.Spectral
import ExactEntropy.Variance.Telescope
import ExactEntropy.Variance.UpperGrad
import RqcLean.Probability.Integrable
import RqcLean.Spectral.PowerSums

/-!
# Bridge: the self-contained statements versus the libraries

Every object of the `*Statement*.lean` files (`ExactEntropy/Statement.lean`, `VarianceStatement.lean`, ...) is a
literal (mostly `rfl`-equal) re-statement of a library object.  This module records the correspondence once, for all
proofs that follow (`Proof`, `ConcProof*`, `VarianceProof`, `VarianceFinal*`, `MeanAllTauProof`, `Theorem1Lim`);
it imports no rate note.

* `U d ↔ Rqc.UG d`, `haar ↔ Rqc.haarU`, `pathMeasure ↔ Walk.P` (`haar_eq`, `pathMeasure_eq`, and the
  `IsProbabilityMeasure (pathMeasure t)` instance);
* `W, X ↔ Walk.W, Walk.X` (`W_eq`, `X_eq`), `S ↔ Fluct.S` via the eigenvalues of `X` (`eigX_eq`, `S_eq`), continuity of
  `S` on the path space (`continuous_S`, `integrable_centred_sq`), and `VarS = Variance.pvar (Sm ∘ X)` (`VarS_eq`);
* `c, p, ε, κ ↔ Setting.stepC, Rqc.PowerSums.p, Rqc.PowerSums.ε, Rqc.PowerSums.κ` (`c_eq`, `p_eq`, `ε_eq`, `κ_eq`);
* `D ↔ EulerMaclaurin.D` via `DClosedForm.D_eq` at `τ > 0` (`D_eq`);
* `isUnit_det_of_ε_lt_one`: `ε B < 1` makes `B` invertible.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

/-! ## The random walk: `U`, `haar`, `pathMeasure`, `W`, `X`, `S` -/

/-- `Statement.haar` and `Rqc.haarU` are both `Measure.haarMeasure ⊤` on the same underlying
type `Matrix.unitaryGroup (Fin d) ℂ`; the `CompactSpace` instances used to build `⊤` differ only by
proof (`CompactSpace` is a `Prop`-class), hence are defeq, and everything else matches on the nose. -/
theorem haar_eq : (haar : Measure (U d)) = Rqc.haarU (d := d) := rfl

theorem pathMeasure_eq (t : ℕ) : pathMeasure (d := d) t = Walk.P (d := d) t := by
  unfold pathMeasure Walk.P
  rw [haar_eq]

theorem W_eq (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (V : Fin t → U d) :
    W B t V = Walk.W B t V := by
  induction t with
  | zero => rfl
  | succ t ih =>
      show W B t (Fin.tail V) * ((V 0 : Matrix (Fin d) (Fin d) ℂ) * B) = _
      rw [ih, Walk.W_succ]

theorem X_eq (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (V : Fin t → U d) :
    X B t V = Walk.X B t V := by
  unfold X Walk.X
  rw [W_eq B t V]

/-- `IsHermitian.eigenvalues` depends only on the matrix, up to proof irrelevance. -/
theorem eigenvalues_congr {M₁ M₂ : Matrix (Fin d) (Fin d) ℂ} (h : M₁ = M₂)
    (h1 : M₁.IsHermitian) (h2 : M₂.IsHermitian) : h1.eigenvalues = h2.eigenvalues := by
  subst h; rfl

/-- the two Hermitian eigenvalue vectors of `X_t` agree: same matrix (`X_eq`), and the `IsHermitian`
proofs are irrelevant (`IsHermitian` is a `Prop`). -/
theorem eigX_eq (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (V : Fin t → U d) :
    eigX B t V = Fluct.eig B t V :=
  eigenvalues_congr (congrArg (fun M => Mᴴ * M) (W_eq B t V))
    (isHermitian_conjTranspose_mul_self (W B t V)) (Fluct.isHermitian_X B t V)

theorem S_eq (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (V : Fin t → U d) :
    S B t V = Fluct.S B t V := by
  unfold S Fluct.S
  rw [eigX_eq B t V]

/-! ## Scalars of the one-step matrix `A = B†B`: `c`, `p`, `ε`, `κ` -/

theorem c_eq (B : Matrix (Fin d) (Fin d) ℂ) : c B = Setting.stepC B := rfl

theorem p_eq (B : Matrix (Fin d) (Fin d) ℂ) (j : ℕ) : p B j = Rqc.PowerSums.p (Setting.stepC B) j := rfl

theorem ε_eq (B : Matrix (Fin d) (Fin d) ℂ) : ε B = Rqc.PowerSums.ε (Setting.stepC B) := rfl

theorem κ_eq (B : Matrix (Fin d) (Fin d) ℂ) : κ B = Rqc.PowerSums.κ d (Setting.stepC B) := rfl

/-! ## The limiting profile: `D ↔ EulerMaclaurin.D` -/

theorem D_eq (τ : ℝ) (hτ : 0 < τ) : D τ = EulerMaclaurin.D τ :=
  (DClosedForm.D_eq τ hτ).symm

/-! ## Invertibility of `B` from `ε B < 1` -/

/-- If `ε B = ‖C‖ < 1` then `B` is invertible: every eigenvalue of `Bᴴ B` equals `c B i + 1` with
`|c B i| ≤ ε B < 1`, hence is positive, so `det (Bᴴ B) = ∏ eigenvalue > 0`; since
`det (Bᴴ B) = star (det B) * det B`, this forces `det B ≠ 0`. -/
theorem isUnit_det_of_ε_lt_one (B : Matrix (Fin d) (Fin d) ℂ) (h : ε B < 1) : IsUnit B.det := by
  have hA := isHermitian_conjTranspose_mul_self B
  have hpos : ∀ i, 0 < hA.eigenvalues i := by
    intro i
    have hc : ‖c B i‖ ≤ ε B := norm_le_pi_norm (c B) i
    have hc' : ‖c B i‖ < 1 := hc.trans_lt h
    rw [Real.norm_eq_abs, abs_lt] at hc'
    have heq : c B i = hA.eigenvalues i - 1 := rfl
    linarith [hc'.1]
  have hprod_pos : 0 < ∏ i, hA.eigenvalues i := Finset.prod_pos fun i _ => hpos i
  have hdetne : (Bᴴ * B).det ≠ 0 := by
    rw [hA.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    exact RCLike.ofReal_ne_zero.mpr hprod_pos.ne'
  rw [Matrix.det_mul, Matrix.det_conjTranspose] at hdetne
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hdetne).2

/-! ## Continuity and integrability of `S`; the variance `VarS` -/

theorem continuous_S (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsUnit B.det) (hd : 0 < d) (t : ℕ) :
    Continuous (S B t) := by
  have h := Variance.WinReg_Sm.continuous_X hB t
  convert h using 1
  funext V
  rw [S_eq, Variance.S_eq_Sm]

instance (t : ℕ) : IsProbabilityMeasure (pathMeasure (d := d) t) := by
  rw [pathMeasure_eq]; infer_instance

/-- `S_t` has an integrable centred square on the path space (`S_t` is continuous on a compact space) -/
theorem integrable_centred_sq (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsUnit B.det) (hd : 0 < d) (t : ℕ) (m : ℝ) :
    Integrable (fun V => (S B t V - m) ^ 2) (pathMeasure t) := by
  rw [pathMeasure_eq]
  exact Rqc.integrable_of_continuous _ (((continuous_S B hB hd t).sub continuous_const).pow 2)

theorem VarS_eq (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsUnit B.det) (hd : 0 < d) (t : ℕ) :
    VarS B t = Variance.pvar t (Rqc.vnEntropy ∘ Walk.X B t) := by
  have hc : Continuous (Rqc.vnEntropy ∘ Walk.X B t) :=
    Variance.WinReg_Sm.continuous_X hB t
  rw [Variance.pvar_eq hc, VarS, pathMeasure_eq]
  have hS : ∀ V, S B t V = (Rqc.vnEntropy ∘ Walk.X B t) V := fun V => by
    rw [S_eq, Variance.S_eq_Sm]; rfl
  simp_rw [hS]

end ExactEntropyStatement
