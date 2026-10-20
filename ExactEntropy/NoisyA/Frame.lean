import ExactEntropy.NoisyA.PeierlsExt

/-!
# NoisyA/Frame: the frame `F = V diag(√λ)` and the monitoring letters in `C_B = B² − 1` form

Plan `thmA_formal_plan.md`, §0 Decision 4 and §4 row `Frame`. For `σ ⪰ 0` with eigen-decomposition
`σ = V diag(λ) V†` the frame is `F = V diag(√λ)` (built by hand, no CFC), so that

* `frame_mul_conjTranspose`: `F F† = σ`; `conjTranspose_frame_mul`: `Γ := F† F = diag λ`;
* for *any* `F` with `F F† = σ`: `frame_pow`: `F Γᵏ F† = σᵏ⁺¹`, `trace_gram_pow`: `tr Γⁿ = tr σⁿ`, and
  `trace_conj_pow_eq_gram`: `tr (BσB)ⁿ = tr (Γ + M)ⁿ` with `M = F† C_B F`, `C_B = B·B − 1` (`B` Hermitian).

Loewner bounds (real scalars, `ε • 1` as in `NF`):
* `herm_sq_bounds`: if `a ⪯ H ⪯ b` (`H` Hermitian) and `lo ≤ x² ≤ hi` on `[a, b]`, then `lo ⪯ H² ⪯ hi`;
* `monC_bounds`: `‖B − 1‖ ≤ ε ≤ 1` (Loewner form) ⇒ `−3ε ⪯ C_B ⪯ 3ε`;
* `sq_le_four`: `−2 ⪯ H ⪯ 2` ⇒ `H² ⪯ 4` (used for `B_s = 1 + s(B − 1)` in `Pathwise`);
* `frame_monitor_bounds`: `−c ⪯ C ⪯ c` ⇒ `−cΓ ⪯ F† C F ⪯ cΓ`.

`trace_pow_mul_comm` (`tr (PQ)ⁿ = tr (QP)ⁿ`) is a local copy of `Od.trace_pow_mul_comm` (avoids importing `Od`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace NoisyA

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Trace algebra -/

theorem mul_pow_succ_eq' (P Q : Mat) (n : ℕ) : (P * Q) ^ (n + 1) = P * (Q * P) ^ n * Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]

/-- `tr (PQ)ⁿ = tr (QP)ⁿ` -/
theorem trace_pow_mul_comm (P Q : Mat) (n : ℕ) : ((P * Q) ^ n).trace = ((Q * P) ^ n).trace := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_pow_succ_eq', Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

/-! ## The frame -/

/-- the frame `F = V diag(√λ)` of a PSD matrix `σ = V diag(λ) V†` -/
def frame {σ : Mat} (hσ : σ.PosSemidef) : Mat :=
  (hσ.1.eigenvectorUnitary : Mat) * diagonal (fun i => ((Real.sqrt (hσ.1.eigenvalues i) : ℝ) : ℂ))

private theorem spec_eq' {X : Mat} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Mat) * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Mat) := by
  conv_lhs => rw [Matrix.IsHermitian.spectral_theorem hX]
  rw [Unitary.conjStarAlgAut_apply]; rfl

private theorem diag_sqrt_sq {σ : Mat} (hσ : σ.PosSemidef) :
    diagonal (fun i => ((Real.sqrt (hσ.1.eigenvalues i) : ℝ) : ℂ)) *
      (diagonal (fun i => ((Real.sqrt (hσ.1.eigenvalues i) : ℝ) : ℂ)))ᴴ =
      diagonal (fun i => ((hσ.1.eigenvalues i : ℝ) : ℂ)) := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1; funext i
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.eigenvalues_nonneg i)]

/-- `F F† = σ` -/
theorem frame_mul_conjTranspose {σ : Mat} (hσ : σ.PosSemidef) : frame hσ * (frame hσ)ᴴ = σ := by
  unfold frame
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diag_sqrt_sq hσ,
    ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose]
  exact (spec_eq' hσ.1).symm

/-- `Γ = F† F = diag λ` -/
theorem conjTranspose_frame_mul {σ : Mat} (hσ : σ.PosSemidef) :
    (frame hσ)ᴴ * frame hσ = diagonal (fun i => ((hσ.1.eigenvalues i : ℝ) : ℂ)) := by
  unfold frame
  have h1 : (hσ.1.eigenvectorUnitary : Mat)ᴴ * (hσ.1.eigenvectorUnitary : Mat) = 1 :=
    mem_unitaryGroup_iff'.mp (hσ.1.eigenvectorUnitary).2
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (hσ.1.eigenvectorUnitary : Mat),
    h1, Matrix.one_mul, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1; funext i
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.eigenvalues_nonneg i)]

/-- `F Γᵏ F† = σᵏ⁺¹` for any `F` with `F F† = σ` (`Γ = F† F`) -/
theorem frame_pow {F σ : Mat} (h : F * Fᴴ = σ) (k : ℕ) : F * (Fᴴ * F) ^ k * Fᴴ = σ ^ (k + 1) := by
  induction k with
  | zero => rw [pow_zero, Matrix.mul_one, zero_add, pow_one, h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc F * ((Fᴴ * F) ^ k * (Fᴴ * F)) * Fᴴ = F * (Fᴴ * F) ^ k * Fᴴ * (F * Fᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]

/-- the basic word identity `tr(Γᵃ (F†PF) Γᵇ (F†QF)) = tr(σᵃ⁺¹ P σᵇ⁺¹ Q)` -/
theorem trace_gram_word {F σ : Mat} (h : F * Fᴴ = σ) (P Q : Mat) (a b : ℕ) :
    ((Fᴴ * F) ^ a * (Fᴴ * P * F) * (Fᴴ * F) ^ b * (Fᴴ * Q * F)).trace =
      (σ ^ (a + 1) * P * σ ^ (b + 1) * Q).trace := by
  rw [← frame_pow h a, ← frame_pow h b]
  have e : (Fᴴ * F) ^ a * (Fᴴ * P * F) * (Fᴴ * F) ^ b * (Fᴴ * Q * F) =
      ((Fᴴ * F) ^ a * Fᴴ * P * F * (Fᴴ * F) ^ b * Fᴴ * Q) * F := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `tr(Γᵃ (F†PF)) = tr(σᵃ⁺¹ P)` -/
theorem trace_gram_mul {F σ : Mat} (h : F * Fᴴ = σ) (P : Mat) (a : ℕ) :
    ((Fᴴ * F) ^ a * (Fᴴ * P * F)).trace = (σ ^ (a + 1) * P).trace := by
  rw [← frame_pow h a]
  have e : (Fᴴ * F) ^ a * (Fᴴ * P * F) = ((Fᴴ * F) ^ a * Fᴴ * P) * F := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `tr Γⁿ = tr σⁿ` -/
theorem trace_gram_pow {F σ : Mat} (h : F * Fᴴ = σ) (n : ℕ) :
    ((Fᴴ * F) ^ n).trace = (σ ^ n).trace := by
  rw [trace_pow_mul_comm, h]

/-- **Monitoring part in frame form**: `tr (BσB)ⁿ = tr (Γ + M)ⁿ`, `Γ = F†F`, `M = F†(B·B − 1)F`. -/
theorem trace_conj_pow_eq_gram {F σ : Mat} (h : F * Fᴴ = σ) {B : Mat} (hB : B.IsHermitian) (n : ℕ) :
    ((B * σ * B) ^ n).trace = ((Fᴴ * F + Fᴴ * (B * B - 1) * F) ^ n).trace := by
  have e1 : B * σ * B = (B * F) * (B * F)ᴴ := by
    rw [conjTranspose_mul, hB.eq, ← h]; simp only [Matrix.mul_assoc]
  have e2 : Fᴴ * F + Fᴴ * (B * B - 1) * F = (B * F)ᴴ * (B * F) := by
    rw [conjTranspose_mul, hB.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]; abel
  rw [e1, e2, trace_pow_mul_comm]

/-! ## Loewner bounds -/

/-- **Squares of Hermitian matrices**: `a ⪯ H ⪯ b` and `lo ≤ x² ≤ hi` on `[a, b]` ⇒ `lo ⪯ H² ⪯ hi`. -/
theorem herm_sq_bounds {H : Mat} (hH : H.IsHermitian) {a b lo hi : ℝ}
    (hlo : (H - a • (1 : Mat)).PosSemidef) (hhi : (b • (1 : Mat) - H).PosSemidef)
    (hp : ∀ x : ℝ, a ≤ x → x ≤ b → lo ≤ x ^ 2 ∧ x ^ 2 ≤ hi) :
    (H * H - lo • (1 : Mat)).PosSemidef ∧ (hi • (1 : Mat) - H * H).PosSemidef := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  set lam := hH.eigenvalues
  have hV1 : star V * V = 1 := mem_unitaryGroup_iff'.mp (hH.eigenvectorUnitary).2
  have hV2 : V * star V = 1 := mem_unitaryGroup_iff.mp (hH.eigenvectorUnitary).2
  have hHeq : H = V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star V := spec_eq' hH
  have hD : star V * H * V = diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
    have := conj_eigen_pow hH 1
    simpa only [pow_one] using this
  -- eigenvalues in `[a, b]`
  have hconj : ∀ c : ℝ, star V * (c • (1 : Mat)) * V = c • (1 : Mat) := by
    intro c; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV1]
  have hab : ∀ i, a ≤ lam i ∧ lam i ≤ b := by
    intro i
    have h1 := diag_conj_re_nonneg hlo V i
    have h2 := diag_conj_re_nonneg hhi V i
    rw [Matrix.mul_sub, Matrix.sub_mul, hD, hconj] at h1
    rw [Matrix.mul_sub, Matrix.sub_mul, hD, hconj] at h2
    simp only [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      Complex.sub_re, Complex.ofReal_re, Complex.real_smul, mul_one] at h1 h2
    constructor <;> linarith
  have hsq : H * H = V * diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * star V := by
    rw [hHeq]
    calc V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star V *
          (V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star V)
        = V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (star V * V) *
          diagonal (fun i => ((lam i : ℝ) : ℂ)) * star V := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hV1, Matrix.mul_one, Matrix.mul_assoc V, diagonal_mul_diagonal]
        congr 3; funext i; push_cast; ring
  have hone : ∀ c : ℝ, c • (1 : Mat) = V * diagonal (fun _ => ((c : ℝ) : ℂ)) * star V := by
    intro c
    have : diagonal (fun _ => ((c : ℝ) : ℂ)) = c • (1 : Mat) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV2]
  have hpsd : ∀ g : Fin d → ℝ, (∀ i, 0 ≤ g i) →
      (V * diagonal (fun i => ((g i : ℝ) : ℂ)) * star V).PosSemidef := by
    intro g hg
    have := (PosSemidef.diagonal (d := fun i => ((g i : ℝ) : ℂ)) (fun i => by
      simp only [Pi.zero_apply]; exact_mod_cast hg i)).mul_mul_conjTranspose_same V
    rwa [← Matrix.star_eq_conjTranspose] at this
  constructor
  · have e : H * H - lo • (1 : Mat) = V * diagonal (fun i => ((lam i ^ 2 - lo : ℝ) : ℂ)) * star V := by
      rw [hsq, hone, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      congr 3; funext i; push_cast; ring
    rw [e]; exact hpsd _ fun i => by linarith [(hp _ (hab i).1 (hab i).2).1]
  · have e : hi • (1 : Mat) - H * H = V * diagonal (fun i => ((hi - lam i ^ 2 : ℝ) : ℂ)) * star V := by
      rw [hsq, hone, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      congr 3; funext i; push_cast; ring
    rw [e]; exact hpsd _ fun i => by linarith [(hp _ (hab i).1 (hab i).2).2]

/-- **Monitoring letter bounds**: `‖B − 1‖ ≤ ε ≤ 1` (Loewner form, `B` Hermitian) ⇒ `−3ε ⪯ B·B − 1 ⪯ 3ε`. -/
theorem monC_bounds {B : Mat} (hB : B.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlo : (B - 1 + ε • (1 : Mat)).PosSemidef) (hhi : (ε • (1 : Mat) - (B - 1)).PosSemidef) :
    ((B * B - 1) + (3 * ε) • (1 : Mat)).PosSemidef ∧ ((3 * ε) • (1 : Mat) - (B * B - 1)).PosSemidef := by
  have hlo' : (B - (1 - ε) • (1 : Mat)).PosSemidef := by
    convert hlo using 1; rw [sub_smul, one_smul]; abel
  have hhi' : ((1 + ε) • (1 : Mat) - B).PosSemidef := by
    convert hhi using 1; rw [add_smul, one_smul]; abel
  obtain ⟨h1, h2⟩ := herm_sq_bounds hB hlo' hhi' (lo := 1 - 3 * ε) (hi := 1 + 3 * ε) (fun x hx1 hx2 => by
    constructor <;> nlinarith)
  constructor
  · convert h1 using 1; rw [sub_smul, one_smul]; abel
  · convert h2 using 1; rw [add_smul, one_smul]; abel

/-- `−2 ⪯ H ⪯ 2` ⇒ `H·H ⪯ 4` -/
theorem sq_le_four {H : Mat} (hH : H.IsHermitian) (hlo : (H - (-2 : ℝ) • (1 : Mat)).PosSemidef)
    (hhi : ((2 : ℝ) • (1 : Mat) - H).PosSemidef) : ((4 : ℝ) • (1 : Mat) - H * H).PosSemidef :=
  (herm_sq_bounds hH hlo hhi (lo := 0) (hi := 4) (fun x hx1 hx2 => by
    constructor <;> nlinarith)).2

/-- **Frame form of the monitoring letter**: `−c ⪯ C ⪯ c` ⇒ `−cΓ ⪯ F† C F ⪯ cΓ` (`Γ = F† F`). -/
theorem frame_monitor_bounds (F : Mat) {C : Mat} {c : ℝ} (hlo : (C + c • (1 : Mat)).PosSemidef)
    (hhi : (c • (1 : Mat) - C).PosSemidef) :
    (Fᴴ * C * F + c • (Fᴴ * F)).PosSemidef ∧ (c • (Fᴴ * F) - Fᴴ * C * F).PosSemidef := by
  have e1 : Fᴴ * C * F + c • (Fᴴ * F) = Fᴴ * (C + c • (1 : Mat)) * F := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have e2 : c • (Fᴴ * F) - Fᴴ * C * F = Fᴴ * (c • (1 : Mat) - C) * F := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [e1, e2]
  exact ⟨hlo.conjTranspose_mul_mul_same F, hhi.conjTranspose_mul_mul_same F⟩

end NoisyA

#print axioms NoisyA.frame_mul_conjTranspose
#print axioms NoisyA.conjTranspose_frame_mul
#print axioms NoisyA.trace_gram_word
#print axioms NoisyA.trace_conj_pow_eq_gram
#print axioms NoisyA.monC_bounds
#print axioms NoisyA.sq_le_four
#print axioms NoisyA.frame_monitor_bounds
