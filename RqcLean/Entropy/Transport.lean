import RqcLean.Entropy.WeightedKlein

/-!
# Transport of a pair-free block to the paired block

Let `E` be a conditional expectation and `Q` an orthogonal projection commuting with the range of `E`, with
`T = E(Q) ⪰ (1 − x)·1` and `E(1 − Q) ⪰ t·1`, `x < 1 < 1 + t` (`TransportData E Q x t`). The transport map
`Φ(Y) = (1 − Q) T⁻¹ E(Y)` (`pairTransport`) moves the block `Q a` of a fixed point `a` to the block `(1 − Q) a`. It
is positive, its trace is `tr Φ(Y) = tr((T⁻¹ − 1) Y) ≤ κ tr Y`, and it contracts the Jensen–Shannon divergence and the
unnormalized relative entropy of blocks by `κ = x / (1 − x)`. No trace-preserving completion of `Φ` is used: the
contraction comes from the weighted Klein identities of `RqcLean.Entropy.WeightedKlein` and from data processing
under `E` for blocks living on a projection `R Q` that `E` does not fix.

## Main results

* `pairTransport`, `pairTransport_apply`: `Φ(Y) = (1 − Q) (E Q)⁻¹ E(Y)`.
* `TransportData` and its lemmas: `posDef_EQ`, `central`, `inv_central`, `E_inv`, `transport_mul_fixed`
  (`Φ(Q a) = (1 − Q) a` for `E a = a`), `posSemidef_transport`, `re_trace_transport_le`, `posDefOn_transport`,
  `qjs_transport_le`, `drelU_transport_le` (`JS(ΦA, ΦB) ≤ κ JS(A, B)` and `D̃(ΦA‖ΦB) ≤ κ D̃(A‖B)` for blocks
  positive definite on `R Q`, `R` a projection fixed by `E` commuting with `Q`), `transport_comm` (transports of
  commuting data commute).
* `IsCondExp.qjs_le_on_of_le`, `IsCondExp.drelU_le_on_of_le`: data processing under `E` for blocks positive definite
  on a projection `P ≤ P'`, `E P' = P'`, with `E P` positive definite on `P'`.
* Helpers on blocks: `posDefOn_of_sub_smul_proj`, `PosDefOn.exists_sub_smul_proj` (`A` is positive definite on `P`
  iff `A ⪰ γ P` for some `γ > 0`), `PosDefOn.posDef_mul`, `PosDefOn.proj_mul_of_commute`, `qjs_real_smul_on`,
  `Drel_add_le_on`, `drelU_add_le_on`, `drelU_real_smul_on`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Preliminaries on inverses and projections -/

/-- The inverse of a positive definite matrix commutes with everything the matrix commutes with. -/
theorem commute_inv_of_commute_posDef {T Y : Mat} (hT : T.PosDef) (h : Commute T Y) : Commute T⁻¹ Y := by
  have hu : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  show T⁻¹ * Y = Y * T⁻¹
  calc T⁻¹ * Y = T⁻¹ * Y * (T * T⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = T⁻¹ * (T * Y) * T⁻¹ := by rw [h.eq]; simp only [Matrix.mul_assoc]
    _ = Y * T⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- A positive definite fixed point of a conditional expectation has a fixed inverse. -/
theorem IsCondExp.inv_fixed {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {T : Mat} (hT : T.PosDef) (hET : E T = T) :
    E T⁻¹ = T⁻¹ := by
  have h1 : T * E T⁻¹ = 1 := by
    have h := hE.mul_left T T⁻¹
    rw [hET, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit), hE.map_one] at h
    exact h.symm
  exact (Matrix.inv_eq_right_inv h1).symm

omit [Fintype ι] in
theorem posDef_of_posSemidef_sub_smul_one {X : Mat} {c : ℝ} (hc : 0 < c)
    (h : (X - (c : ℂ) • (1 : Mat)).PosSemidef) : X.PosDef := by
  rw [Complex.coe_smul] at h
  have e : X = (X - c • (1 : Mat)) + c • (1 : Mat) := (sub_add_cancel _ _).symm
  rw [e]
  exact Matrix.PosDef.posSemidef_add h (Matrix.PosDef.one.smul hc)

omit [DecidableEq ι] in
/-- The product of commuting orthogonal projections is an orthogonal projection. -/
theorem isProj_mul_of_commute {R Q : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hRQ : Commute R Q) : (R * Q)ᴴ = R * Q ∧ (R * Q) * (R * Q) = R * Q := by
  refine ⟨by rw [conjTranspose_mul, hQh, hRh]; exact hRQ.eq.symm, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q R Q, ← hRQ.eq, Matrix.mul_assoc R Q Q, hQQ, ← Matrix.mul_assoc, hRR]

/-! ## Blocks positive definite on a projection -/

/-- A block on `P` bounded below by `γ P`, `γ > 0`, is positive definite on `P`. -/
theorem posDefOn_of_sub_smul_proj {P X : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (hPX : P * X = X)
    (hXP : X * P = X) {γ : ℝ} (hγ : 0 < γ) (h : (X - γ • P).PosSemidef) : PosDefOn P X := by
  refine ⟨hPX, hXP, ?_⟩
  have e : X + (1 - P) = (X - γ • P) + (γ • P + (1 - P)) := by abel
  rw [e]
  exact Matrix.PosDef.posSemidef_add h (posDef_smul_proj_add hPh hPP hγ)

/-- A block positive definite on `P` is bounded below by `γ P` for some `γ > 0`. -/
theorem PosDefOn.exists_sub_smul_proj {P A : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (hA : PosDefOn P A) :
    ∃ γ : ℝ, 0 < γ ∧ (A - γ • P).PosSemidef := by
  obtain ⟨r, hr, h⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hA.posDef_pad
  refine ⟨r, hr, ?_⟩
  have h2 := h.mul_mul_conjTranspose_same P
  rw [hPh, Matrix.mul_sub, Matrix.mul_add, proj_mul_one_sub hPP, add_zero, hA.proj_mul, Matrix.sub_mul,
    hA.mul_proj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPP] at h2
  exact h2

theorem PosDefOn.real_smul {P A : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (hA : PosDefOn P A) {c : ℝ}
    (hc : 0 < c) : PosDefOn P (c • A) := by
  have h := hA.smul hPh hPP hc
  rwa [Complex.coe_smul] at h

omit [Fintype ι] [DecidableEq ι] in
theorem posSemidef_sub_smul_mono {X P : Mat} (hP : P.PosSemidef) {a b : ℝ} (hba : b ≤ a)
    (h : (X - a • P).PosSemidef) : (X - b • P).PosSemidef := by
  have e : X - b • P = (X - a • P) + (a - b) • P := by module
  rw [e]
  exact h.add (posSemidef_real_smul hP (sub_nonneg.2 hba))

theorem posDefOn_self {R : Mat} (hRR : R * R = R) : PosDefOn R R := by
  refine ⟨hRR, hRR, ?_⟩
  have e : R + (1 - R) = 1 := by abel
  rw [e]
  exact PosDef.one

/-- Adding a nonnegative multiple of a positive semidefinite block on `P` keeps positive definiteness on `P`. -/
theorem posDefOn_add_smul {P X C : Mat} (hPC : P * C = C) (hCP : C * P = C) (hC : C.PosSemidef)
    (hX : PosDefOn P X) {η : ℝ} (hη : 0 ≤ η) : PosDefOn P (X + η • C) := by
  refine ⟨by rw [Matrix.mul_add, Matrix.mul_smul, hPC, hX.proj_mul],
    by rw [Matrix.add_mul, Matrix.smul_mul, hCP, hX.mul_proj], ?_⟩
  have e : X + η • C + (1 - P) = (X + (1 - P)) + η • C := by abel
  rw [e]
  exact hX.posDef_pad.add_posSemidef (posSemidef_real_smul hC hη)

/-- A positive definite weight commuting with `y` and `R` keeps `y` positive definite on `R`. -/
theorem PosDefOn.posDef_mul {R y W : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hy : PosDefOn R y) (hW : W.PosDef)
    (hWy : Commute W y) (hWR : Commute W R) : PosDefOn R (W * y) := by
  obtain ⟨γ, hγ, hyγ⟩ := hy.exists_sub_smul_proj hRh hRR
  obtain ⟨δ, hδ, hWδ⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hW
  refine posDefOn_of_sub_smul_proj hRh hRR ?_ ?_ (mul_pos hδ hγ) ?_
  · rw [← Matrix.mul_assoc, ← hWR.eq, Matrix.mul_assoc, hy.proj_mul]
  · rw [Matrix.mul_assoc, hy.mul_proj]
  · have e : W * y - (δ * γ) • R = W * (y - γ • R) + γ • ((W - δ • (1 : Mat)) * R) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
      module
    rw [e]
    exact (posSemidef_mul_of_commute hW.posSemidef hyγ (hWy.sub_right (hWR.smul_right γ))).add
      (posSemidef_real_smul (posSemidef_mul_of_commute hWδ (posSemidef_of_proj hRh hRR)
        (hWR.sub_left ((Commute.one_left R).smul_left δ))) hγ.le)

/-- Cutting a block positive definite on `R` by a commuting projection `Q` gives a block positive definite on
`R Q`. -/
theorem PosDefOn.proj_mul_of_commute {R y Q : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hQh : Qᴴ = Q)
    (hQQ : Q * Q = Q) (hy : PosDefOn R y) (hQR : Commute Q R) (hQy : Commute Q y) : PosDefOn (R * Q) (Q * y) := by
  obtain ⟨hPh, hPP⟩ := isProj_mul_of_commute hRh hRR hQh hQQ hQR.symm
  obtain ⟨γ, hγ, hyγ⟩ := hy.exists_sub_smul_proj hRh hRR
  refine posDefOn_of_sub_smul_proj hPh hPP ?_ ?_ hγ ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q Q y, hQQ, ← Matrix.mul_assoc, ← hQR.eq, Matrix.mul_assoc,
      hy.proj_mul]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc Q y R, hy.mul_proj, hQy.eq, Matrix.mul_assoc, hQQ]
  · have e : Q * y - γ • (R * Q) = Q * (y - γ • R) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, hQR.eq]
    rw [e]
    exact posSemidef_mul_of_commute (posSemidef_of_proj hQh hQQ) hyγ (hQy.sub_right (hQR.smul_right γ))

/-! ## Subadditivity and homogeneity on blocks -/

/-- **Homogeneity of `JS`** for blocks positive definite on `P` (real scalars). -/
theorem qjs_real_smul_on {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {X Y : Mat} {c : ℝ} (hc : 0 < c)
    (hX : PosDefOn P X) (hY : PosDefOn P Y) : qjs (c • X) (c • Y) = c * qjs X Y := by
  rw [← qjs_add_smul_one_sub hPh hPP (hX.real_smul hPh hPP hc) (hY.real_smul hPh hPP hc) c, ← smul_add,
    ← smul_add, ← Complex.coe_smul, ← Complex.coe_smul, qjs_smul_smul hc hX.posDef_pad hY.posDef_pad,
    qjs_pad hPh hPP hX hY]

/-- **Subadditivity of `D`** for blocks positive definite on `P`. -/
theorem Drel_add_le_on {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A₁ A₂ B₁ B₂ : Mat} (hA₁ : PosDefOn P A₁)
    (hA₂ : PosDefOn P A₂) (hB₁ : PosDefOn P B₁) (hB₂ : PosDefOn P B₂) :
    Drel (A₁ + A₂) (B₁ + B₂) ≤ Drel A₁ B₁ + Drel A₂ B₂ := by
  have hpd : ∀ {X : Mat}, PosDefOn P X → (X + (1 / 2 : ℝ) • (1 - P)).PosDef := fun h => by
    simpa only [one_smul] using h.posDef_smul_add_smul hPh hPP one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have e : ∀ X Y : Mat, X + Y + (1 - P) = (X + (1 / 2 : ℝ) • (1 - P)) + (Y + (1 / 2 : ℝ) • (1 - P)) :=
    fun X Y => by module
  rw [← Drel_pad hPh hPP (hA₁.add hPh hPP hA₂) (hB₁.add hPh hPP hB₂), e A₁ A₂, e B₁ B₂,
    ← Drel_add_smul_one_sub hPh hPP hA₁ hB₁ (1 / 2), ← Drel_add_smul_one_sub hPh hPP hA₂ hB₂ (1 / 2)]
  exact Drel_add_le_add (hpd hA₁) (hpd hA₂) (hpd hB₁) (hpd hB₂)

/-- **Subadditivity of `D̃`** for blocks positive definite on `P`. -/
theorem drelU_add_le_on {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {A₁ A₂ B₁ B₂ : Mat} (hA₁ : PosDefOn P A₁)
    (hA₂ : PosDefOn P A₂) (hB₁ : PosDefOn P B₁) (hB₂ : PosDefOn P B₂) :
    drelU (A₁ + A₂) (B₁ + B₂) ≤ drelU A₁ B₁ + drelU A₂ B₂ := by
  have h := Drel_add_le_on hPh hPP hA₁ hA₂ hB₁ hB₂
  unfold drelU
  rw [trace_add, trace_add, Complex.add_re, Complex.add_re]
  linarith

/-- **Homogeneity of `D̃`** for positive definite matrices. -/
theorem drelU_smul_smul {A B : Mat} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) :
    drelU (c • A) (c • B) = c * drelU A B := by
  unfold drelU
  rw [Drel_smul_smul_eq hA hB hc, trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **Homogeneity of `D̃`** for blocks positive definite on `P`. -/
theorem drelU_real_smul_on {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {X Y : Mat} {c : ℝ} (hc : 0 < c)
    (hX : PosDefOn P X) (hY : PosDefOn P Y) : drelU (c • X) (c • Y) = c * drelU X Y := by
  have hD : Drel (c • X) (c • Y) = c * Drel X Y := by
    rw [← Drel_add_smul_one_sub hPh hPP (hX.real_smul hPh hPP hc) (hY.real_smul hPh hPP hc) c, ← smul_add,
      ← smul_add, Drel_smul_smul_eq hX.posDef_pad hY.posDef_pad hc, Drel_pad hPh hPP hX hY]
  unfold drelU
  rw [hD, trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  ring

theorem drelU_add_smul_one_sub {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) {X Y : Mat} (hX : PosDefOn P X)
    (hY : PosDefOn P Y) (c : ℝ) : drelU (X + c • (1 - P)) (Y + c • (1 - P)) = drelU X Y := by
  unfold drelU
  rw [Drel_add_smul_one_sub hPh hPP hX hY c, trace_add, trace_add, Complex.add_re, Complex.add_re]
  ring

/-- Adding a self-adjoint block `D` supported on `1 − P` to both arguments does not change `D̃`. -/
theorem drelU_add_compl {P : Mat} (hPP : P * P = P) {A B D : Mat} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hD : IsSelfAdjoint D) (hPA : P * A = A) (hAP : A * P = A) (hPB : P * B = B) (hBP : B * P = B)
    (hPD : P * D = 0) (hDP : D * P = 0) : drelU (A + D) (B + D) = drelU A B := by
  unfold drelU
  rw [Drel_add_compl hPP hA hB hD hPA hAP hPB hBP hPD hDP, trace_add, trace_add, Complex.add_re, Complex.add_re]
  ring

/-! ## Data processing for blocks on a projection that `E` does not fix -/

/-- The `ε`-argument: if `f` is subadditive and homogeneous on blocks positive definite on `P`, `A, B ⪰ γ P`, and
`f(A + η C, B + η C) ≤ K` for every `η > 0` (`0 ⪯ C ⪯ P` on `P`), then `f(A, B) ≤ K`. -/
theorem le_of_forall_add_smul_le_on {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (f : Mat → Mat → ℝ)
    (hsub : ∀ X₁ X₂ Y₁ Y₂ : Mat, PosDefOn P X₁ → PosDefOn P X₂ → PosDefOn P Y₁ → PosDefOn P Y₂ →
      f (X₁ + X₂) (Y₁ + Y₂) ≤ f X₁ Y₁ + f X₂ Y₂)
    (hsmul : ∀ (c : ℝ) (X Y : Mat), 0 < c → PosDefOn P X → PosDefOn P Y → f (c • X) (c • Y) = c * f X Y)
    {A B C : Mat} (hPA : P * A = A) (hAP : A * P = A) (hPB : P * B = B) (hBP : B * P = B) (hPC : P * C = C)
    (hCP : C * P = C) (hC : C.PosSemidef) (hCle : (P - C).PosSemidef) {γ : ℝ} (hγ : 0 < γ)
    (hA : (A - γ • P).PosSemidef) (hB : (B - γ • P).PosSemidef) {K : ℝ}
    (hK : ∀ η : ℝ, 0 < η → f (A + η • C) (B + η • C) ≤ K) : f A B ≤ K := by
  have hon' : ∀ {X : Mat}, P * X = X → X * P = X → (X - γ • P).PosSemidef →
      PosDefOn P (X - (γ / 2) • C) := by
    intro X hPX hXP hX
    refine posDefOn_of_sub_smul_proj hPh hPP (by rw [Matrix.mul_sub, Matrix.mul_smul, hPC, hPX])
      (by rw [Matrix.sub_mul, Matrix.smul_mul, hCP, hXP]) (half_pos hγ) ?_
    have e : X - (γ / 2) • C - (γ / 2) • P = (X - γ • P) + (γ / 2) • (P - C) := by module
    rw [e]
    exact hX.add (posSemidef_real_smul hCle (half_pos hγ).le)
  have hA0 := posDefOn_of_sub_smul_proj hPh hPP hPA hAP hγ hA
  have hB0 := posDefOn_of_sub_smul_proj hPh hPP hPB hBP hγ hB
  have hA2 := hon' hPA hAP hA
  have hB2 := hon' hPB hBP hB
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      f A B ≤ (1 - ε) * K + ε * f (A - (γ / 2) • C) (B - (γ / 2) • C) := by
    intro ε hε0 hε1
    have h1ε : 0 < 1 - ε := by linarith
    have hne : 1 - ε ≠ 0 := h1ε.ne'
    obtain ⟨η, hη, hηe⟩ : ∃ η : ℝ, 0 < η ∧ (1 - ε) * η = ε * (γ / 2) :=
      ⟨ε * (γ / 2) * (1 - ε)⁻¹, mul_pos (mul_pos hε0 (half_pos hγ)) (inv_pos.mpr h1ε),
        by rw [mul_comm (1 - ε), mul_assoc (ε * (γ / 2)), inv_mul_cancel₀ hne, mul_one]⟩
    have split : ∀ X : Mat, X = (1 - ε) • (X + η • C) + ε • (X - (γ / 2) • C) := fun X => by
      rw [smul_add, smul_sub, smul_smul, smul_smul, hηe]
      module
    have hA1 := posDefOn_add_smul hPC hCP hC hA0 hη.le
    have hB1 := posDefOn_add_smul hPC hCP hC hB0 hη.le
    calc f A B = f ((1 - ε) • (A + η • C) + ε • (A - (γ / 2) • C))
          ((1 - ε) • (B + η • C) + ε • (B - (γ / 2) • C)) := by rw [← split A, ← split B]
      _ ≤ f ((1 - ε) • (A + η • C)) ((1 - ε) • (B + η • C)) +
          f (ε • (A - (γ / 2) • C)) (ε • (B - (γ / 2) • C)) :=
        hsub _ _ _ _ (hA1.real_smul hPh hPP h1ε) (hA2.real_smul hPh hPP hε0) (hB1.real_smul hPh hPP h1ε)
          (hB2.real_smul hPh hPP hε0)
      _ = (1 - ε) * f (A + η • C) (B + η • C) + ε * f (A - (γ / 2) • C) (B - (γ / 2) • C) := by
        rw [hsmul _ _ _ h1ε hA1 hB1, hsmul _ _ _ hε0 hA2 hB2]
      _ ≤ (1 - ε) * K + ε * f (A - (γ / 2) • C) (B - (γ / 2) • C) := by
        have := mul_le_mul_of_nonneg_left (hK η hη) h1ε.le
        linarith
  generalize f (A - (γ / 2) • C) (B - (γ / 2) • C) = M at key
  by_contra hcon
  have hd : 0 < f A B - K := sub_pos.mpr (not_le.mp hcon)
  have hden : 0 < 2 * (|M - K| + 1) := by positivity
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * (2 * (|M - K| + 1)) ≤ f A B - K :=
    ⟨min (1 / 2) ((f A B - K) / (2 * (|M - K| + 1))), lt_min (by norm_num) (div_pos hd hden),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), (le_div_iff₀ hden).mp (min_le_right _ _)⟩
  have habs : ε * (M - K) ≤ ε * |M - K| := mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
  have hk := key ε hε0 hε1
  nlinarith

/-- `E` maps a block positive definite on `P` to a block positive definite on `P' ⪰ P` when `E P' = P'` and `E P`
is positive definite on `P'`. -/
theorem IsCondExp.posDefOn_map_of_le {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P P' : Mat} (hPh : Pᴴ = P)
    (hPP : P * P = P) (hP'h : P'ᴴ = P') (hP'P' : P' * P' = P') (hEP' : E P' = P') (hle : P' * P = P)
    (hEP : PosDefOn P' (E P)) {A : Mat} (hA : PosDefOn P A) : PosDefOn P' (E A) := by
  have hPle : P * P' = P := by
    have := congrArg conjTranspose hle
    rwa [conjTranspose_mul, hPh, hP'h] at this
  obtain ⟨γ, hγ, hAγ⟩ := hA.exists_sub_smul_proj hPh hPP
  obtain ⟨δ, hδ, hPδ⟩ := hEP.exists_sub_smul_proj hP'h hP'P'
  refine posDefOn_of_sub_smul_proj hP'h hP'P' ?_ ?_ (mul_pos hγ hδ) ?_
  · have h1 := hE.mul_left P' A
    rw [hEP'] at h1
    rw [← h1, ← hA.proj_mul, ← Matrix.mul_assoc, hle]
  · have h2 := hE.mul_right A P'
    rw [hEP'] at h2
    rw [← h2, ← hA.mul_proj, Matrix.mul_assoc, hPle]
  · have e : E A - (γ * δ) • P' = E (A - γ • P) + γ • (E P - δ • P') := by
      rw [map_sub, LinearMap.map_smul_of_tower]
      module
    rw [e]
    exact (hE.posSemidef _ hAγ).add (posSemidef_real_smul hPδ hγ.le)

/-- **Data processing under a conditional expectation** for a divergence `f` that is subadditive, homogeneous and
insensitive to padding on blocks, for blocks positive definite on `P ≤ P'` with `E P' = P'` and `E P` positive
definite on `P'`. -/
theorem IsCondExp.le_on_of_le {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (f : Mat → Mat → ℝ) {P P' : Mat}
    (hPh : Pᴴ = P) (hPP : P * P = P) (hP'h : P'ᴴ = P') (hP'P' : P' * P' = P') (hEP' : E P' = P')
    (hle : P' * P = P) (hEP : PosDefOn P' (E P))
    (hsub : ∀ X₁ X₂ Y₁ Y₂ : Mat, PosDefOn P' X₁ → PosDefOn P' X₂ → PosDefOn P' Y₁ → PosDefOn P' Y₂ →
      f (X₁ + X₂) (Y₁ + Y₂) ≤ f X₁ Y₁ + f X₂ Y₂)
    (hsmul : ∀ (c : ℝ) (X Y : Mat), 0 < c → PosDefOn P' X → PosDefOn P' Y → f (c • X) (c • Y) = c * f X Y)
    (hpad : ∀ (S X Y : Mat) (c : ℝ), Sᴴ = S → S * S = S → PosDefOn S X → PosDefOn S Y →
      f (X + c • (1 - S)) (Y + c • (1 - S)) = f X Y)
    (hdpi : ∀ X Y : Mat, X.PosDef → Y.PosDef → f (E X) (E Y) ≤ f X Y)
    {A B : Mat} (hA : PosDefOn P A) (hB : PosDefOn P B) : f (E A) (E B) ≤ f A B := by
  have hEA := hE.posDefOn_map_of_le hPh hPP hP'h hP'P' hEP' hle hEP hA
  have hEB := hE.posDefOn_map_of_le hPh hPP hP'h hP'P' hEP' hle hEP hB
  obtain ⟨γ₁, hγ₁, h₁⟩ := hEA.exists_sub_smul_proj hP'h hP'P'
  obtain ⟨γ₂, hγ₂, h₂⟩ := hEB.exists_sub_smul_proj hP'h hP'P'
  have hP' := posSemidef_of_proj hP'h hP'P'
  have hA' := posSemidef_sub_smul_mono hP' (min_le_left γ₁ γ₂) h₁
  have hB' := posSemidef_sub_smul_mono hP' (min_le_right γ₁ γ₂) h₂
  have hPle : P * P' = P := by
    have := congrArg conjTranspose hle
    rwa [conjTranspose_mul, hPh, hP'h] at this
  have hC : (P' - E P).PosSemidef := by
    have hproj : (P' - P) * (P' - P) = P' - P := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP'P', hle, hPle, hPP]
      abel
    have hherm : (P' - P)ᴴ = P' - P := by rw [conjTranspose_sub, hPh, hP'h]
    have := hE.posSemidef _ (posSemidef_of_proj hherm hproj)
    rwa [map_sub, hEP'] at this
  have hCle : (P' - (P' - E P)).PosSemidef := by
    rw [sub_sub_cancel]
    exact hE.posSemidef _ (posSemidef_of_proj hPh hPP)
  have hPC : P' * (P' - E P) = P' - E P := by rw [Matrix.mul_sub, hP'P', hEP.proj_mul]
  have hCP : (P' - E P) * P' = P' - E P := by rw [Matrix.sub_mul, hP'P', hEP.mul_proj]
  refine le_of_forall_add_smul_le_on hP'h hP'P' f hsub hsmul hEA.proj_mul hEA.mul_proj hEB.proj_mul hEB.mul_proj
    hPC hCP hC hCle (lt_min hγ₁ hγ₂) hA' hB' ?_
  intro η hη
  have hXA := posDefOn_add_smul hPC hCP hC hEA hη.le
  have hXB := posDefOn_add_smul hPC hCP hC hEB hη.le
  have e : ∀ X : Mat, E X + η • (P' - E P) + η • (1 - P') = E (X + η • (1 - P)) := fun X => by
    rw [map_add, LinearMap.map_smul_of_tower, map_sub, hE.map_one]
    module
  have hpdA : (A + η • (1 - P)).PosDef := by
    simpa only [one_smul] using hA.posDef_smul_add_smul hPh hPP one_pos hη
  have hpdB : (B + η • (1 - P)).PosDef := by
    simpa only [one_smul] using hB.posDef_smul_add_smul hPh hPP one_pos hη
  rw [← hpad P' _ _ η hP'h hP'P' hXA hXB, e A, e B, ← hpad P A B η hPh hPP hA hB]
  exact hdpi _ _ hpdA hpdB

/-- **Data processing of `JS`** under `E` for blocks positive definite on `P ≤ P'`, `E P' = P'`, `E P` positive
definite on `P'`. -/
theorem IsCondExp.qjs_le_on_of_le {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P P' : Mat} (hPh : Pᴴ = P)
    (hPP : P * P = P) (hP'h : P'ᴴ = P') (hP'P' : P' * P' = P') (hEP' : E P' = P') (hle : P' * P = P)
    (hEP : PosDefOn P' (E P)) {A B : Mat} (hA : PosDefOn P A) (hB : PosDefOn P B) :
    qjs (E A) (E B) ≤ qjs A B :=
  hE.le_on_of_le qjs hPh hPP hP'h hP'P' hEP' hle hEP
    (fun _ _ _ _ h₁ h₂ h₃ h₄ => qjs_add_le_on hP'h hP'P' h₁ h₂ h₃ h₄)
    (fun _ _ _ hc hX hY => qjs_real_smul_on hP'h hP'P' hc hX hY)
    (fun _ _ _ c hSh hSS hX hY => qjs_add_smul_one_sub hSh hSS hX hY c)
    (fun _ _ hX hY => qjs_map_le_of_unital E hE.posSemidef hE.trace hE.map_one hX hY) hA hB

/-- **Data processing of `D̃`** under `E` for blocks positive definite on `P ≤ P'`, `E P' = P'`, `E P` positive
definite on `P'`. -/
theorem IsCondExp.drelU_le_on_of_le {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P P' : Mat} (hPh : Pᴴ = P)
    (hPP : P * P = P) (hP'h : P'ᴴ = P') (hP'P' : P' * P' = P') (hEP' : E P' = P') (hle : P' * P = P)
    (hEP : PosDefOn P' (E P)) {A B : Mat} (hA : PosDefOn P A) (hB : PosDefOn P B) :
    drelU (E A) (E B) ≤ drelU A B :=
  hE.le_on_of_le drelU hPh hPP hP'h hP'P' hEP' hle hEP
    (fun _ _ _ _ h₁ h₂ h₃ h₄ => drelU_add_le_on hP'h hP'P' h₁ h₂ h₃ h₄)
    (fun _ _ _ hc hX hY => drelU_real_smul_on hP'h hP'P' hc hX hY)
    (fun _ _ _ c hSh hSS hX hY => drelU_add_smul_one_sub hSh hSS hX hY c)
    (fun X Y hX hY => by
      have h := hE.Drel_le hX hY
      unfold drelU
      rw [hE.trace, hE.trace]
      linarith) hA hB

/-! ## The transport map -/

/-- The transport map `Y ↦ (1 − Q) · (E Q)⁻¹ · E Y` (pair-free part of a block moved to the paired part). -/
def pairTransport (E : Mat →ₗ[ℂ] Mat) (Q : Mat) : Mat →ₗ[ℂ] Mat :=
  LinearMap.mulLeft ℂ ((1 - Q) * (E Q)⁻¹) ∘ₗ E

theorem pairTransport_apply (E : Mat →ₗ[ℂ] Mat) (Q Y : Mat) :
    pairTransport E Q Y = (1 - Q) * (E Q)⁻¹ * E Y := rfl

/-- The padded transport: `(1 − Q) T⁻¹ (E A + (1 − R)) = Φ(A) + (1 − Q) T⁻¹ (1 − R)`. -/
theorem pairTransport_pad (E : Mat →ₗ[ℂ] Mat) (Q R A : Mat) :
    (1 - Q) * ((E Q)⁻¹ * (E A + (1 - R))) = pairTransport E Q A + (1 - Q) * ((E Q)⁻¹ * (1 - R)) := by
  rw [pairTransport_apply, Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc]

/-- Data of a transport: `E` a conditional expectation, `Q` a projection commuting with the range of `E`,
`E Q ⪰ (1 − x)·1`, `E(1 − Q) ⪰ t·1`. -/
structure TransportData (E : Mat →ₗ[ℂ] Mat) (Q : Mat) (x t : ℝ) : Prop where
  ce : IsCondExp E
  herm : Qᴴ = Q
  idem : Q * Q = Q
  comm : ∀ X, Q * E X = E X * Q
  lo : (E Q - ((1 - x : ℝ) : ℂ) • (1 : Mat)).PosSemidef
  hi : (E (1 - Q) - (t : ℂ) • (1 : Mat)).PosSemidef
  x_lt : x < 1
  t_pos : 0 < t

namespace TransportData

variable {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {Q : Matrix ι ι ℂ} {x t : ℝ}

theorem posDef_EQ (h : TransportData E Q x t) : (E Q).PosDef :=
  posDef_of_posSemidef_sub_smul_one (by linarith [h.x_lt]) h.lo

theorem posDef_E_one_sub (h : TransportData E Q x t) : (E (1 - Q)).PosDef :=
  posDef_of_posSemidef_sub_smul_one h.t_pos h.hi

theorem E_one_sub (h : TransportData E Q x t) : E (1 - Q) = 1 - E Q := by
  rw [map_sub, h.ce.map_one]

theorem commute_map (h : TransportData E Q x t) (X : Mat) : Commute Q (E X) := h.comm X

theorem commute_fixed (h : TransportData E Q x t) {a : Mat} (ha : E a = a) : Commute Q a := by
  have h1 := h.comm a
  rw [ha] at h1
  exact h1

theorem one_sub_comm (h : TransportData E Q x t) (X : Mat) : (1 - Q) * E X = E X * (1 - Q) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h.comm X]

/-- `E(Q)` is central in the range of `E`. -/
theorem central (h : TransportData E Q x t) (X : Mat) : E Q * E X = E X * E Q := by
  have h1 := h.ce.mul_right Q X
  have h2 := h.ce.mul_left X Q
  rw [← h1, h.comm X, h2]

theorem inv_central (h : TransportData E Q x t) (X : Mat) : (E Q)⁻¹ * E X = E X * (E Q)⁻¹ :=
  (commute_inv_of_commute_posDef h.posDef_EQ (h.central X)).eq

theorem commute_inv (h : TransportData E Q x t) (X : Mat) : Commute (E Q)⁻¹ (E X) := h.inv_central X

theorem commute_inv_fixed (h : TransportData E Q x t) {a : Mat} (ha : E a = a) : Commute (E Q)⁻¹ a := by
  have h1 := h.commute_inv a
  rwa [ha] at h1

theorem E_inv (h : TransportData E Q x t) : E (E Q)⁻¹ = (E Q)⁻¹ :=
  h.ce.inv_fixed h.posDef_EQ (h.ce.idem Q)

theorem comm_inv (h : TransportData E Q x t) : Commute Q (E Q)⁻¹ := h.commute_fixed h.E_inv

theorem mul_inv (h : TransportData E Q x t) : E Q * (E Q)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.posDef_EQ.isUnit)

theorem inv_mul (h : TransportData E Q x t) : (E Q)⁻¹ * E Q = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.posDef_EQ.isUnit)

theorem E_one_sub_mul_inv (h : TransportData E Q x t) : E (1 - Q) * (E Q)⁻¹ = (E Q)⁻¹ - 1 := by
  rw [h.E_one_sub, Matrix.sub_mul, Matrix.one_mul, h.mul_inv]

theorem map_one_sub_mul_inv (h : TransportData E Q x t) : E ((1 - Q) * (E Q)⁻¹) = (E Q)⁻¹ - 1 := by
  have h1 := h.ce.mul_right (1 - Q) (E Q)⁻¹
  rw [h.E_inv] at h1
  rw [h1, h.E_one_sub_mul_inv]

theorem map_one_sub_mul (h : TransportData E Q x t) (a : Mat) :
    E (1 - Q) * ((E Q)⁻¹ * a) = ((E Q)⁻¹ - 1) * a := by
  rw [← Matrix.mul_assoc, h.E_one_sub_mul_inv]

theorem map_inv_mul (h : TransportData E Q x t) {a : Mat} (ha : E a = a) : E ((E Q)⁻¹ * a) = (E Q)⁻¹ * a := by
  have h1 := h.ce.mul_left (E Q)⁻¹ a
  rw [h.E_inv, ha] at h1
  exact h1

theorem inv_mul_posDef (h : TransportData E Q x t) {a : Mat} (ha : a.PosDef) (hEa : E a = a) :
    ((E Q)⁻¹ * a).PosDef :=
  posDef_mul_of_commute h.posDef_EQ.inv ha (h.commute_inv_fixed hEa)

/-- `T⁻¹ − 1 = E(1 − Q) T⁻¹ ≻ 0`. -/
theorem posDef_inv_sub_one (h : TransportData E Q x t) : ((E Q)⁻¹ - 1).PosDef := by
  rw [← h.E_one_sub_mul_inv]
  exact posDef_mul_of_commute h.posDef_E_one_sub h.posDef_EQ.inv (h.commute_inv (1 - Q)).symm

/-- `T⁻¹ − 1 ⪯ κ·1`, `κ = x / (1 − x)`. -/
theorem smul_sub_inv_sub_one (h : TransportData E Q x t) :
    ((x / (1 - x)) • (1 : Mat) - ((E Q)⁻¹ - 1)).PosSemidef := by
  have hpos : 0 < 1 - x := by linarith [h.x_lt]
  have hne : 1 - x ≠ 0 := hpos.ne'
  have hlo : (E Q - (1 - x) • (1 : Mat)).PosSemidef := by
    have h1 := h.lo
    rwa [Complex.coe_smul] at h1
  have hcomm : Commute (E Q)⁻¹ (E Q - (1 - x) • (1 : Mat)) :=
    (commute_inv_of_commute_posDef h.posDef_EQ (Commute.refl (E Q))).sub_right
      ((Commute.one_right _).smul_right (1 - x))
  have h1 : 1 / (1 - x) * (1 - x) = 1 := by field_simp
  have h2 : x / (1 - x) = 1 / (1 - x) - 1 := by
    rw [eq_sub_iff_add_eq, div_add_one hne]
    congr 1
    ring
  have e : (x / (1 - x)) • (1 : Mat) - ((E Q)⁻¹ - 1) =
      (1 / (1 - x)) • ((E Q)⁻¹ * (E Q - (1 - x) • (1 : Mat))) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, h.inv_mul, smul_sub, smul_smul, h1, one_smul, h2,
      sub_smul, one_smul]
    abel
  rw [e]
  exact posSemidef_real_smul (posSemidef_mul_of_commute h.posDef_EQ.inv.posSemidef hlo hcomm)
    (one_div_nonneg.mpr hpos.le)

/-- On a nonempty index type the data force `t ≤ x`. -/
theorem t_le_x [Nonempty ι] (h : TransportData E Q x t) : t ≤ x := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have p1 := (Complex.nonneg_iff.mp h.lo.trace_nonneg).1
  have p2 := (Complex.nonneg_iff.mp h.hi.trace_nonneg).1
  rw [trace_sub, trace_smul, trace_one, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.natCast_re] at p1
  rw [h.E_one_sub, trace_sub, trace_sub, trace_smul, trace_one, Complex.sub_re, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.natCast_re] at p2
  nlinarith

theorem kappa_nonneg [Nonempty ι] (h : TransportData E Q x t) : 0 ≤ x / (1 - x) :=
  div_nonneg (by linarith [h.t_le_x, h.t_pos]) (by linarith [h.x_lt])

theorem kappa_pos [Nonempty ι] (h : TransportData E Q x t) : 0 < x / (1 - x) :=
  div_pos (by linarith [h.t_le_x, h.t_pos]) (by linarith [h.x_lt])

/-- **Transport of a pair-free block**: `Φ(Q a) = (1 − Q) a` for `E a = a`. -/
theorem transport_mul_fixed (h : TransportData E Q x t) {a : Mat} (ha : E a = a) :
    pairTransport E Q (Q * a) = (1 - Q) * a := by
  have h1 : E (Q * a) = E Q * a := by
    have h2 := h.ce.mul_right Q a
    rwa [ha] at h2
  rw [pairTransport_apply, h1, Matrix.mul_assoc, ← Matrix.mul_assoc (E Q)⁻¹, h.inv_mul, Matrix.one_mul]

/-- **Positivity of the transport.** -/
theorem posSemidef_transport (h : TransportData E Q x t) {Y : Mat} (hY : Y.PosSemidef) :
    (pairTransport E Q Y).PosSemidef := by
  rw [pairTransport_apply]
  have hc1 : Commute (1 - Q) (E Q)⁻¹ := (Commute.one_left _).sub_left h.comm_inv
  have hc2 : Commute ((1 - Q) * (E Q)⁻¹) (E Y) :=
    ((Commute.one_left _).sub_left (h.commute_map Y)).mul_left (h.commute_inv Y)
  exact posSemidef_mul_of_commute
    (posSemidef_mul_of_commute (posSemidef_one_sub_proj h.herm h.idem) h.posDef_EQ.inv.posSemidef hc1)
    (h.ce.posSemidef Y hY) hc2

/-- **Trace of the transport**: `tr Φ(Y) = tr((T⁻¹ − 1) Y) ≤ κ tr Y` for `Y ⪰ 0`. -/
theorem re_trace_transport_le (h : TransportData E Q x t) {Y : Mat} (hY : Y.PosSemidef) :
    (pairTransport E Q Y).trace.re ≤ x / (1 - x) * Y.trace.re := by
  have htr : (pairTransport E Q Y).trace = (((E Q)⁻¹ - 1) * Y).trace := by
    rw [pairTransport_apply, ← h.ce.trace_mul, h.map_one_sub_mul_inv]
  have h0 := re_trace_mul_nonneg h.smul_sub_inv_sub_one hY
  rw [Matrix.sub_mul ((x / (1 - x)) • (1 : Mat)), trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, Complex.smul_re, smul_eq_mul] at h0
  rw [htr]
  linarith

/-! ### Blocks on `R Q` -/

/-- `E(R Q) = T R` is positive definite on `R` for a projection `R` fixed by `E`. -/
theorem posDefOn_EQ_mul (h : TransportData E Q x t) {R : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R) :
    PosDefOn R (E (R * Q)) := by
  have h1 : E (R * Q) = R * E Q := by
    have h2 := h.ce.mul_left R Q
    rwa [hER] at h2
  have hc : Commute (E Q) R := by
    have h2 := h.central R
    rw [hER] at h2
    exact h2
  rw [h1, ← hc.eq]
  exact (posDefOn_self hRR).posDef_mul hRh hRR h.posDef_EQ hc hc

/-- `E` maps blocks positive definite on `R Q` to blocks positive definite on `R`. -/
theorem posDefOn_map (h : TransportData E Q x t) {R A : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R)
    (hRQ : Commute R Q) (hA : PosDefOn (R * Q) A) : PosDefOn R (E A) := by
  obtain ⟨hPh, hPP⟩ := isProj_mul_of_commute hRh hRR h.herm h.idem hRQ
  exact h.ce.posDefOn_map_of_le hPh hPP hRh hRR hER (by rw [← Matrix.mul_assoc, hRR])
    (h.posDefOn_EQ_mul hRh hRR hER) hA

theorem map_pad (h : TransportData E Q x t) {R : Mat} (hER : E R = R) (A : Mat) :
    E (E A + (1 - R)) = E A + (1 - R) := by
  rw [map_add, h.ce.idem, map_sub, h.ce.map_one, hER]

/-- The transport maps blocks positive definite on `R Q` to blocks positive definite on `R (1 − Q)`. -/
theorem posDefOn_transport (h : TransportData E Q x t) {R A : Mat} (hRh : Rᴴ = R) (hRR : R * R = R)
    (hER : E R = R) (hRQ : Commute R Q) (hA : PosDefOn (R * Q) A) :
    PosDefOn (R * (1 - Q)) (pairTransport E Q A) := by
  have hEA := h.posDefOn_map hRh hRR hER hRQ hA
  have hy : PosDefOn R ((E Q)⁻¹ * E A) :=
    hEA.posDef_mul hRh hRR h.posDef_EQ.inv (h.commute_inv A) (h.commute_inv_fixed hER)
  have hQR : Commute (1 - Q) R := (Commute.one_left R).sub_left hRQ.symm
  have hQy : Commute (1 - Q) ((E Q)⁻¹ * E A) :=
    (Commute.one_left _).sub_left (h.comm_inv.mul_right (h.commute_map A))
  rw [pairTransport_apply, Matrix.mul_assoc]
  exact hy.proj_mul_of_commute hRh hRR (conjTranspose_one_sub_proj h.herm) (one_sub_proj_mul_self h.idem) hQR hQy

/-- The padding term `D = (1 − Q) T⁻¹ (1 − R)` is self-adjoint and orthogonal to `R (1 − Q)`. -/
theorem padTerm (h : TransportData E Q x t) {R : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R)
    (hRQ : Commute R Q) :
    IsSelfAdjoint ((1 - Q) * ((E Q)⁻¹ * (1 - R))) ∧
      R * (1 - Q) * ((1 - Q) * ((E Q)⁻¹ * (1 - R))) = 0 ∧
      (1 - Q) * ((E Q)⁻¹ * (1 - R)) * (R * (1 - Q)) = 0 := by
  have hRinv : Commute (E Q)⁻¹ R := h.commute_inv_fixed hER
  have hRQ1 : Commute R (1 - Q) := (Commute.one_right R).sub_right hRQ
  have hZ : ((E Q)⁻¹ * (1 - R)).PosSemidef :=
    posSemidef_mul_of_commute h.posDef_EQ.inv.posSemidef (posSemidef_one_sub_proj hRh hRR)
      ((Commute.one_right _).sub_right hRinv)
  have hQZ : Commute (1 - Q) ((E Q)⁻¹ * (1 - R)) :=
    ((Commute.one_left _).sub_left h.comm_inv).mul_right
      ((Commute.one_left _).sub_left ((Commute.one_right Q).sub_right hRQ.symm))
  have hRZ : R * ((E Q)⁻¹ * (1 - R)) = 0 := by
    rw [← Matrix.mul_assoc, ← hRinv.eq, Matrix.mul_assoc, proj_mul_one_sub hRR, Matrix.mul_zero]
  have hZR : (E Q)⁻¹ * (1 - R) * R = 0 := by
    rw [Matrix.mul_assoc, one_sub_mul_proj hRR, Matrix.mul_zero]
  refine ⟨(posSemidef_mul_of_commute (posSemidef_one_sub_proj h.herm h.idem) hZ hQZ).isHermitian.isSelfAdjoint,
    ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q) (1 - Q), one_sub_proj_mul_self h.idem, ← Matrix.mul_assoc,
      hRQ1.eq, Matrix.mul_assoc, hRZ, Matrix.mul_zero]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((E Q)⁻¹ * (1 - R)) R, hZR, Matrix.zero_mul, Matrix.mul_zero]

/-- `JS(ΦA, ΦB) = JS((T⁻¹ − 1)(E A + (1 − R)), (T⁻¹ − 1)(E B + (1 − R)))` for blocks on `R Q`. -/
theorem qjs_transport_eq (h : TransportData E Q x t) {R A B : Mat} (hRh : Rᴴ = R) (hRR : R * R = R)
    (hER : E R = R) (hRQ : Commute R Q) (hA : PosDefOn (R * Q) A) (hB : PosDefOn (R * Q) B) :
    qjs (pairTransport E Q A) (pairTransport E Q B) =
      qjs (((E Q)⁻¹ - 1) * (E A + (1 - R))) (((E Q)⁻¹ - 1) * (E B + (1 - R))) := by
  have hRQ1 : Commute R (1 - Q) := (Commute.one_right R).sub_right hRQ
  obtain ⟨hPh, hPP⟩ := isProj_mul_of_commute hRh hRR (conjTranspose_one_sub_proj h.herm)
    (one_sub_proj_mul_self h.idem) hRQ1
  have hTA := h.posDefOn_transport hRh hRR hER hRQ hA
  have hTB := h.posDefOn_transport hRh hRR hER hRQ hB
  obtain ⟨hD, hPD, hDP⟩ := h.padTerm hRh hRR hER hRQ
  have ha : (E A + (1 - R)).PosDef := (h.posDefOn_map hRh hRR hER hRQ hA).posDef_pad
  have hb : (E B + (1 - R)).PosDef := (h.posDefOn_map hRh hRR hER hRQ hB).posDef_pad
  rw [← qjs_add_compl hPP (hTA.isSelfAdjoint hPh hPP) (hTB.isSelfAdjoint hPh hPP) hD hTA.proj_mul hTA.mul_proj
      hTB.proj_mul hTB.mul_proj hPD hDP, ← pairTransport_pad E Q R A, ← pairTransport_pad E Q R B,
    h.ce.qjs_proj_mul (conjTranspose_one_sub_proj h.herm) (one_sub_proj_mul_self h.idem) h.one_sub_comm
      h.posDef_E_one_sub (h.inv_mul_posDef ha (h.map_pad hER A)) (h.inv_mul_posDef hb (h.map_pad hER B))
      (h.map_inv_mul (h.map_pad hER A)) (h.map_inv_mul (h.map_pad hER B)),
    h.map_one_sub_mul, h.map_one_sub_mul]

/-- `D̃(ΦA‖ΦB) = D̃((T⁻¹ − 1)(E A + (1 − R))‖(T⁻¹ − 1)(E B + (1 − R)))` for blocks on `R Q`. -/
theorem drelU_transport_eq (h : TransportData E Q x t) {R A B : Mat} (hRh : Rᴴ = R) (hRR : R * R = R)
    (hER : E R = R) (hRQ : Commute R Q) (hA : PosDefOn (R * Q) A) (hB : PosDefOn (R * Q) B) :
    drelU (pairTransport E Q A) (pairTransport E Q B) =
      drelU (((E Q)⁻¹ - 1) * (E A + (1 - R))) (((E Q)⁻¹ - 1) * (E B + (1 - R))) := by
  have hRQ1 : Commute R (1 - Q) := (Commute.one_right R).sub_right hRQ
  obtain ⟨hPh, hPP⟩ := isProj_mul_of_commute hRh hRR (conjTranspose_one_sub_proj h.herm)
    (one_sub_proj_mul_self h.idem) hRQ1
  have hTA := h.posDefOn_transport hRh hRR hER hRQ hA
  have hTB := h.posDefOn_transport hRh hRR hER hRQ hB
  obtain ⟨hD, hPD, hDP⟩ := h.padTerm hRh hRR hER hRQ
  have ha : (E A + (1 - R)).PosDef := (h.posDefOn_map hRh hRR hER hRQ hA).posDef_pad
  have hb : (E B + (1 - R)).PosDef := (h.posDefOn_map hRh hRR hER hRQ hB).posDef_pad
  rw [← drelU_add_compl hPP (hTA.isSelfAdjoint hPh hPP) (hTB.isSelfAdjoint hPh hPP) hD hTA.proj_mul
      hTA.mul_proj hTB.proj_mul hTB.mul_proj hPD hDP, ← pairTransport_pad E Q R A, ← pairTransport_pad E Q R B,
    h.ce.drelU_proj_mul (conjTranspose_one_sub_proj h.herm) (one_sub_proj_mul_self h.idem) h.one_sub_comm
      h.posDef_E_one_sub (h.inv_mul_posDef ha (h.map_pad hER A)) (h.inv_mul_posDef hb (h.map_pad hER B))
      (h.map_inv_mul (h.map_pad hER A)) (h.map_inv_mul (h.map_pad hER B)),
    h.map_one_sub_mul, h.map_one_sub_mul]

/-- **Contraction of `JS` by the transport**: `JS(ΦA, ΦB) ≤ κ JS(A, B)`, `κ = x / (1 − x)`, for blocks positive
definite on `R Q`, `R` a projection fixed by `E` and commuting with `Q`. -/
theorem qjs_transport_le (h : TransportData E Q x t) {R A B : Mat} (hRh : Rᴴ = R) (hRR : R * R = R)
    (hER : E R = R) (hRQ : Commute R Q) (hA : PosDefOn (R * Q) A) (hB : PosDefOn (R * Q) B) :
    qjs (pairTransport E Q A) (pairTransport E Q B) ≤ x / (1 - x) * qjs A B := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim (pairTransport E Q B) (pairTransport E Q A), Subsingleton.elim B A]
    simp [qjs_self_eq_zero]
  obtain ⟨hPh, hPP⟩ := isProj_mul_of_commute hRh hRR h.herm h.idem hRQ
  have hEA := h.posDefOn_map hRh hRR hER hRQ hA
  have hEB := h.posDefOn_map hRh hRR hER hRQ hB
  have hWc : (((x / (1 - x) : ℝ) : ℂ) • (1 : Mat) - ((E Q)⁻¹ - 1)).PosSemidef := by
    rw [Complex.coe_smul]
    exact h.smul_sub_inv_sub_one
  rw [h.qjs_transport_eq hRh hRR hER hRQ hA hB]
  calc qjs (((E Q)⁻¹ - 1) * (E A + (1 - R))) (((E Q)⁻¹ - 1) * (E B + (1 - R)))
      ≤ x / (1 - x) * qjs (E A + (1 - R)) (E B + (1 - R)) :=
        qjs_mul_le_smul h.posDef_inv_sub_one hWc hEA.posDef_pad hEB.posDef_pad
          ((h.commute_inv_fixed (h.map_pad hER A)).sub_left (Commute.one_left _))
          ((h.commute_inv_fixed (h.map_pad hER B)).sub_left (Commute.one_left _))
    _ = x / (1 - x) * qjs (E A) (E B) := by rw [qjs_pad hRh hRR hEA hEB]
    _ ≤ x / (1 - x) * qjs A B :=
        mul_le_mul_of_nonneg_left (h.ce.qjs_le_on_of_le hPh hPP hRh hRR hER (by rw [← Matrix.mul_assoc, hRR])
          (h.posDefOn_EQ_mul hRh hRR hER) hA hB) h.kappa_nonneg

/-- **Contraction of `D̃` by the transport**: `D̃(ΦA‖ΦB) ≤ κ D̃(A‖B)`, `κ = x / (1 − x)`, for blocks positive
definite on `R Q`, `R` a projection fixed by `E` and commuting with `Q`. -/
theorem drelU_transport_le (h : TransportData E Q x t) {R A B : Mat} (hRh : Rᴴ = R) (hRR : R * R = R)
    (hER : E R = R) (hRQ : Commute R Q) (hA : PosDefOn (R * Q) A) (hB : PosDefOn (R * Q) B) :
    drelU (pairTransport E Q A) (pairTransport E Q B) ≤ x / (1 - x) * drelU A B := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim (pairTransport E Q B) (pairTransport E Q A), Subsingleton.elim B A]
    unfold drelU
    simp [Drel_self]
  obtain ⟨hPh, hPP⟩ := isProj_mul_of_commute hRh hRR h.herm h.idem hRQ
  have hEA := h.posDefOn_map hRh hRR hER hRQ hA
  have hEB := h.posDefOn_map hRh hRR hER hRQ hB
  have hκ := h.kappa_pos
  have ha := hEA.posDef_pad
  have hb := hEB.posDef_pad
  have hca := h.commute_inv_fixed (h.map_pad hER A)
  have hcb := h.commute_inv_fixed (h.map_pad hER B)
  rw [h.drelU_transport_eq hRh hRR hER hRQ hA hB]
  calc drelU (((E Q)⁻¹ - 1) * (E A + (1 - R))) (((E Q)⁻¹ - 1) * (E B + (1 - R)))
      ≤ drelU ((x / (1 - x)) • (1 : Mat) * (E A + (1 - R))) ((x / (1 - x)) • (1 : Mat) * (E B + (1 - R))) :=
        drelU_mul_mono h.posDef_inv_sub_one (PosDef.one.smul hκ) h.smul_sub_inv_sub_one ha hb
          (hca.sub_left (Commute.one_left _)) (hcb.sub_left (Commute.one_left _))
          ((Commute.one_left _).smul_left _) ((Commute.one_left _).smul_left _)
    _ = x / (1 - x) * drelU (E A + (1 - R)) (E B + (1 - R)) := by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, drelU_smul_smul ha hb hκ]
    _ = x / (1 - x) * drelU (E A) (E B) := by rw [drelU_pad hRh hRR hEA hEB]
    _ ≤ x / (1 - x) * drelU A B :=
        mul_le_mul_of_nonneg_left (h.ce.drelU_le_on_of_le hPh hPP hRh hRR hER (by rw [← Matrix.mul_assoc, hRR])
          (h.posDefOn_EQ_mul hRh hRR hER) hA hB) hκ.le

/-- **Transports of commuting data commute.** -/
theorem transport_comm {E' : Mat →ₗ[ℂ] Mat} {Q' : Mat} {x' t' : ℝ} (h : TransportData E Q x t)
    (h' : TransportData E' Q' x' t') (hEE' : ∀ X, E (E' X) = E' (E X)) (hQ' : E Q' = Q') (hQ : E' Q = Q)
    (hQQ' : Commute Q Q') :
    ∀ Y, pairTransport E Q (pairTransport E' Q' Y) = pairTransport E' Q' (pairTransport E Q Y) := by
  intro Y
  have hT' : E (E' Q') = E' Q' := by rw [hEE', hQ']
  have hT : E' (E Q) = E Q := by rw [← hEE', hQ]
  have hTi' : E (E' Q')⁻¹ = (E' Q')⁻¹ := h.ce.inv_fixed h'.posDef_EQ hT'
  have hTi : E' (E Q)⁻¹ = (E Q)⁻¹ := h'.ce.inv_fixed h.posDef_EQ hT
  have hL : E ((1 - Q') * (E' Q')⁻¹) = (1 - Q') * (E' Q')⁻¹ := by
    have hfix : E (1 - Q') = 1 - Q' := by rw [map_sub, h.ce.map_one, hQ']
    have h1 := h.ce.mul_left (1 - Q') (E' Q')⁻¹
    rwa [hfix, hTi'] at h1
  have hL' : E' ((1 - Q) * (E Q)⁻¹) = (1 - Q) * (E Q)⁻¹ := by
    have hfix : E' (1 - Q) = 1 - Q := by rw [map_sub, h'.ce.map_one, hQ]
    have h1 := h'.ce.mul_left (1 - Q) (E Q)⁻¹
    rwa [hfix, hTi] at h1
  have c1 : Commute (1 - Q) (1 - Q') := (Commute.one_left _).sub_left ((Commute.one_right Q).sub_right hQQ')
  have c2 : Commute (1 - Q) (E' Q')⁻¹ := (Commute.one_left _).sub_left (h.commute_fixed hTi')
  have c3 : Commute (E Q)⁻¹ (1 - Q') := (Commute.one_right _).sub_right (h'.commute_fixed hTi).symm
  have c4 : Commute (E Q)⁻¹ (E' Q')⁻¹ := h.commute_inv_fixed hTi'
  have hc : Commute ((1 - Q) * (E Q)⁻¹) ((1 - Q') * (E' Q')⁻¹) := (c1.mul_right c2).mul_left (c3.mul_right c4)
  have e1 : E ((1 - Q') * (E' Q')⁻¹ * E' Y) = (1 - Q') * (E' Q')⁻¹ * E (E' Y) := by
    have h1 := h.ce.mul_left ((1 - Q') * (E' Q')⁻¹) (E' Y)
    rwa [hL] at h1
  have e2 : E' ((1 - Q) * (E Q)⁻¹ * E Y) = (1 - Q) * (E Q)⁻¹ * E' (E Y) := by
    have h1 := h'.ce.mul_left ((1 - Q) * (E Q)⁻¹) (E Y)
    rwa [hL'] at h1
  rw [pairTransport_apply, pairTransport_apply, pairTransport_apply, pairTransport_apply, e1, e2, hEE' Y,
    ← Matrix.mul_assoc ((1 - Q) * (E Q)⁻¹), ← Matrix.mul_assoc ((1 - Q') * (E' Q')⁻¹), hc.eq]

end TransportData

end Rqc

end
