import StrongKDesign.Tools.BellDefect.Defect
import StrongKDesign.Tools.BellDefect.DetectTools
import StrongKDesign.BlockMiddle.MixedIndep
import StrongKDesign.Graph.Cells.CellTwirl
import StrongKDesign.Middle.Lemma52Bridge
import RqcLean.Entropy.JensenShannon.LogBound

/-!
# Defect detection: the shared twirl against the independent twirl, controlled by `h_A`

Sector `(p, p') = (r + 1, r' + 1)`, region `A`, `d = q^{|A|}`, `u = u_A = d⁻²` (`bellU`), `E = E_A = regionCE A`
(the shared twirl), `F = F_A = latIndepCE A` (the independent twirl), `Q = latQ A` (no pair on `A`),
`P = 1 − Q = localPairProj A`, `W_A = K_A + R u·1` (`bellW`) and `h_A = bellH` (`StrongKDesign/Tools/BellDefect/
Defect.lean`). If `2 (p + p') ≤ d`, `1 ≤ R` and `ρ ≻ 0` is a state, then

  `JS(E ρ, F ρ) ≤ 24 p p' · h_A(ρ)`,
  `D(ρ‖F ρ) ≤ D(ρ‖E ρ) + 24 p p' (10 + (52/5) log c) · h_A(ρ)`,   `c = d^{2(p+p')}`.

Proof (for `σ = E ρ` and every admissible `τ`, i.e. `τ ≻ 0`, `F τ = τ`). By the compression of `Fix E` onto
`Fix F` there is `ξ ≻ 0` with `F ξ = ξ` and `Q ξ = Q σ` (`exists_detect_xi`). Then
`JS(σ, F σ) ≤ 4 JS(σ, ξ)` (triangle inequality of `√JS` and `JS(ξ, F σ) ≤ JS(ξ, σ)`), `JS(σ, ξ) = JS(Pσ, Pξ)`
(common `Q` block), `JS(Pσ, Pξ) ≤ 2 JS(Pσ, Pτ) + 2 JS(Pτ, Pξ)`, `JS(Pσ, Pτ) ≤ p p' V(σ, τ)` (`P ≤ 2 p p' K`),
`JS(Pτ, Pξ) ≤ 4 p p' u JS(Qτ, Qσ)` (`F(P) ≤ 2 p p' u`, `F(Q) ≥ ½`) and `u JS(Qσ, Qτ) ≤ ½ V(σ, τ)` (`u Q ≤ W`).

## Main results

* `exists_detect_xi`: the `F`-fixed `ξ ≻ 0` with `Q ξ = Q σ`;
* `qjs_localPairProj_le`: `JS(Pτ, Pξ) ≤ 4 p p' u · JS(Qτ, Qξ)` for `F`-fixed `τ, ξ ≻ 0`;
* `qjs_latIndepCE_le_bellV`: `JS(σ, F σ) ≤ 24 p p' · V(σ, τ)` for `E`-fixed `σ ≻ 0` and admissible `τ`;
* **`qjs_regionCE_latIndepCE_le`**: `JS(E ρ, F ρ) ≤ 24 p p' · h_A(ρ)`;
* **`Drel_latIndepCE_le_regionCE_add_bellH`**: `D(ρ‖F ρ) ≤ D(ρ‖E ρ) + 24 p p' (10 + (52/5) log c) · h_A(ρ)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-! ## Numerical facts from `2 (p + p') ≤ d` -/

section Numerics

theorem two_mul_sector_le_dim {A : Finset (Fin n)} (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) :
    2 * (((r : ℝ) + 1) + ((r' : ℝ) + 1)) ≤ (q : ℝ) ^ A.card := by
  exact_mod_cast hd

theorem half_le_pairAlpha {A : Finset (Fin n)} (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) :
    1 / 2 ≤ pairAlpha (q ^ A.card) (r + 1) (r' + 1) := by
  have h := two_mul_sector_le_dim hd
  have hD : 0 < (q : ℝ) ^ A.card := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have : (0 : ℝ) ≤ r' := Nat.cast_nonneg r'
    linarith
  unfold pairAlpha
  simp only [Nat.add_sub_cancel]
  push_cast
  have : ((r : ℝ) + r') / (q : ℝ) ^ A.card ≤ 1 / 2 := by
    rw [div_le_iff₀ hD]
    linarith
  linarith

theorem pairZeta_lt_one {A : Finset (Fin n)} (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) :
    pairZeta (q ^ A.card) (r + 1) (r' + 1) < 1 := by
  have h := two_mul_sector_le_dim hd
  have ha := half_le_pairAlpha hd
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h0' : (0 : ℝ) ≤ r' := Nat.cast_nonneg r'
  unfold pairZeta
  push_cast
  set a := pairAlpha (q ^ A.card) (r + 1) (r' + 1)
  set D := (q : ℝ) ^ A.card
  have hD : 4 ≤ D := by linarith
  rw [div_lt_one (mul_pos (by linarith) (pow_pos (by linarith) 2))]
  have hsq := mul_self_le_mul_self (by positivity) h
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg D), sq_nonneg ((r : ℝ) - r')]

theorem pairWeight_le {A : Finset (Fin n)} (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) :
    2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ A.card) ^ 2 ≤ 1 / 8 := by
  have h := two_mul_sector_le_dim hd
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h0' : (0 : ℝ) ≤ r' := Nat.cast_nonneg r'
  set D := (q : ℝ) ^ A.card
  have hD : 4 ≤ D := by linarith
  rw [div_le_iff₀ (pow_pos (by linarith) 2)]
  push_cast
  have hsq := mul_self_le_mul_self (by positivity) h
  nlinarith [sq_nonneg ((r : ℝ) - r')]

end Numerics

/-! ## The projections `P`, `Q` against the twirls -/

section Proj

variable (α) in
theorem localPairProj_eq_one_sub (A : Finset (Fin n)) :
    localPairProj (q := q) A (r + 1) (r' + 1) α = 1 - latQ (r + 1) (r' + 1) α A := rfl

theorem commute_latQ_of_latIndepCE {A : Finset (Fin n)} {X : LatM}
    (hX : latIndepCE (r + 1) (r' + 1) α A X = X) : Commute (latQ (r + 1) (r' + 1) α A) X := by
  have h := latQ_mul_latIndepCE (r + 1) (r' + 1) α A X
  rw [hX] at h
  exact h

theorem commute_one_sub_of_commute {Q X : LatM} (h : Commute Q X) : Commute (1 - Q) X :=
  (Commute.one_left X).sub_left h

theorem commute_localPairProj_of_latIndepCE {A : Finset (Fin n)} {X : LatM}
    (hX : latIndepCE (r + 1) (r' + 1) α A X = X) : Commute (localPairProj A (r + 1) (r' + 1) α) X := by
  rw [localPairProj_eq_one_sub]
  exact commute_one_sub_of_commute (commute_latQ_of_latIndepCE hX)

theorem commute_latQ_of_regionCE (hq : 1 ≤ q) {A : Finset (Fin n)} {X : LatM}
    (hX : regionCE (r + 1) (r' + 1) α A X = X) : Commute (latQ (r + 1) (r' + 1) α A) X := by
  have h := latQ_mul_regionCE_of_subset (r + 1) (r' + 1) α hq (Finset.Subset.refl A) X
  rw [hX] at h
  exact h

theorem commute_localPairProj_of_regionCE (hq : 1 ≤ q) {A : Finset (Fin n)} {X : LatM}
    (hX : regionCE (r + 1) (r' + 1) α A X = X) : Commute (localPairProj A (r + 1) (r' + 1) α) X := by
  rw [localPairProj_eq_one_sub]
  exact commute_one_sub_of_commute (commute_latQ_of_regionCE hq hX)

/-- `F(P) ≻ 0`. -/
theorem posDef_latIndepCE_localPairProj (hq : 1 ≤ q) (A : Finset (Fin n)) :
    (latIndepCE (q := q) (r + 1) (r' + 1) α A (localPairProj A (r + 1) (r' + 1) α)).PosDef := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine posDef_of_posSemidef_sub_smul_one (c := (((q : ℝ) ^ A.card) ^ 2)⁻¹) (by positivity) ?_
  convert latIndepCE_localPairProj_ge (α := α) (r := r) (r' := r') hq A using 3
  push_cast
  ring

/-- `F(P) ≤ c₀ · 1`, `c₀ = 2 p p' / d²`. -/
theorem latIndepCE_localPairProj_le' (hq : 1 ≤ q) {A : Finset (Fin n)}
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) :
    (((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ A.card) ^ 2 : ℝ) : ℂ) • (1 : LatM) -
      latIndepCE (r + 1) (r' + 1) α A (localPairProj A (r + 1) (r' + 1) α)).PosSemidef := by
  convert latIndepCE_localPairProj_le (α := α) hq A hd using 3
  push_cast
  ring

/-- `F(Q) = 1 − F(P)`. -/
theorem latIndepCE_latQ_eq (A : Finset (Fin n)) :
    latIndepCE (q := q) (r + 1) (r' + 1) α A (latQ (r + 1) (r' + 1) α A) =
      1 - latIndepCE (r + 1) (r' + 1) α A (localPairProj A (r + 1) (r' + 1) α) := by
  rw [localPairProj_eq_one_sub, map_sub, (isCondExp_latIndepCE (r + 1) (r' + 1) α A).map_one, sub_sub_cancel]

/-- `F(Q) ⪰ ½ · 1`. -/
theorem latIndepCE_latQ_ge_half (hq : 1 ≤ q) {A : Finset (Fin n)} (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) :
    (latIndepCE (q := q) (r + 1) (r' + 1) α A (latQ (r + 1) (r' + 1) α A) - (1 / 2 : ℝ) • (1 : LatM)).PosSemidef := by
  have hc := pairWeight_le (r := r) (r' := r') hd
  have h1 := latIndepCE_localPairProj_le' (α := α) hq hd
  set c := 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ A.card) ^ 2
  have e : latIndepCE (q := q) (r + 1) (r' + 1) α A (latQ (r + 1) (r' + 1) α A) - (1 / 2 : ℝ) • (1 : LatM) =
      ((c : ℂ) • (1 : LatM) - latIndepCE (r + 1) (r' + 1) α A (localPairProj A (r + 1) (r' + 1) α)) +
        (1 / 2 - c) • (1 : LatM) := by
    rw [latIndepCE_latQ_eq, Complex.coe_smul]
    module
  rw [e]
  exact h1.add (PosSemidef.one.smul (by linarith))

theorem posDef_latIndepCE_latQ (hq : 1 ≤ q) {A : Finset (Fin n)} (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) :
    (latIndepCE (q := q) (r + 1) (r' + 1) α A (latQ (r + 1) (r' + 1) α A)).PosDef := by
  refine posDef_of_posSemidef_sub_smul_one (c := 1 / 2) (by norm_num) ?_
  rw [Complex.coe_smul]
  exact latIndepCE_latQ_ge_half hq hd

end Proj

/-! ## The `F`-fixed partner `ξ` of an `E`-fixed `σ` -/

/-- For `σ ≻ 0` with `E σ = σ` there is `ξ ≻ 0` with `F ξ = ξ` and `Q ξ = Q σ`. -/
theorem exists_detect_xi (hq : 1 ≤ q) {A : Finset (Fin n)} (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card)
    [Nonempty α] {σ : LatM} (hσ : σ.PosDef) (hEσ : regionCE (r + 1) (r' + 1) α A σ = σ) :
    ∃ ξ : LatM, ξ.PosDef ∧ latIndepCE (r + 1) (r' + 1) α A ξ = ξ ∧
      latQ (r + 1) (r' + 1) α A * ξ = latQ (r + 1) (r' + 1) α A * σ := by
  have hα : 0 < pairAlpha (q ^ A.card) (r + 1) (r' + 1) := by
    have := half_le_pairAlpha hd; linarith
  have hD := sectorDefectData_regionCE (α := α) (p := r + 1) (p' := r' + 1) (by omega) (by omega) (by omega) A hα
    (pairZeta_lt_one hd)
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  obtain ⟨Y, hFY, hY⟩ := hD.compress σ hEσ
  have hY' : latQ (r + 1) (r' + 1) α A * σ * latQ (r + 1) (r' + 1) α A =
      latQ (r + 1) (r' + 1) α A * Y * latQ (r + 1) (r' + 1) α A := hY
  have hQh := conjTranspose_latQ (q := q) (r + 1) (r' + 1) α A
  have hQQ := latQ_mul_self (q := q) (r + 1) (r' + 1) α A
  have hQσ := commute_latQ_of_regionCE hq hEσ
  have hQY := commute_latQ_of_latIndepCE hFY
  have hFQ := posDef_latIndepCE_latQ (α := α) hq hd
  have hQc : ∀ Z : LatM, latQ (r + 1) (r' + 1) α A * latIndepCE (r + 1) (r' + 1) α A Z =
      latIndepCE (r + 1) (r' + 1) α A Z * latQ (r + 1) (r' + 1) α A :=
    fun Z => latQ_mul_latIndepCE (r + 1) (r' + 1) α A Z
  set F := latIndepCE (q := q) (r + 1) (r' + 1) α A
  set Q : LatM := latQ (r + 1) (r' + 1) α A with hQdef
  have e1 : ∀ Z, Commute Q Z → Q * Z * Q = Q * Z := fun Z hZ => by
    rw [Matrix.mul_assoc, ← hZ.eq, ← Matrix.mul_assoc, hQQ]
  have hQσY : Q * σ = Q * Y := by rw [← e1 σ hQσ, hY', e1 Y hQY]
  -- `F(Q) Y = F(Q σ Q)`
  have hFQY : F Q * Y = F (Q * σ * Q) := by
    have h := hF.mul_right Q Y
    rw [hFY] at h
    rw [hY', e1 Y hQY, h]
  -- `F(Q σ Q) ≻ 0`
  have hX : (F (Q * σ * Q)).PosDef := by
    obtain ⟨s, hs, hσs⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hσ
    have h1 := hσs.mul_mul_conjTranspose_same Q
    rw [hQh] at h1
    have h2 := hF.posSemidef _ h1
    have e : Q * (σ - s • (1 : LatM)) * Q = Q * σ * Q - s • Q := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQQ]
    rw [e, map_sub, LinearMap.map_smul_of_tower] at h2
    have h3 := Matrix.PosDef.posSemidef_add h2 (hFQ.smul hs)
    rwa [sub_add_cancel] at h3
  have hcomm : Commute (F Q) (F (Q * σ * Q)) := hF.commute_map_of_commute hQc (hF.idem _)
  exact ⟨Y, posDef_of_mul_eq hFQ hX hcomm hFQY, hFY, hQσY.symm⟩

/-! ## The weights `P` and `Q` against `W_A` -/

section Weights

/-- `re tr(P f(σ, τ)) ≤ 2 p p' · V(σ, τ)` (from `P ≤ 2 p p' K_A`). -/
theorem re_trace_localPairProj_mul_drelDens_le (hq : 1 ≤ q) {A : Finset (Fin n)}
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) {R : ℝ} (hR : 0 ≤ R) {σ τ : LatM} (hσ : σ.PosDef)
    (hτ : τ ∈ bellAdm α A) :
    (localPairProj A (r + 1) (r' + 1) α * drelDens σ τ).trace.re ≤
      2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) * bellV α R A σ τ := by
  obtain ⟨hτpd, hFτ⟩ := hτ
  set k : ℝ := (((r + 1) * (r' + 1) : ℕ) : ℝ) with hk
  have hk0 : 0 < k := by rw [hk]; positivity
  set P : LatM := localPairProj A (r + 1) (r' + 1) α
  have hα : 0 < pairAlpha (q ^ A.card) (r + 1) (r' + 1) := by
    have := half_le_pairAlpha hd; linarith
  have hdom : PairDominated α A 2 P := by
    refine (pairDominated_localPairProj (α := α) hq A hα).mono hq ?_
    rw [inv_le_comm₀ hα (by norm_num)]
    have := half_le_pairAlpha hd
    linarith
  unfold PairDominated at hdom
  have hu := bellU_nonneg (q := q) A
  have e : bellW α R A - (2 * k)⁻¹ • P = (2 * k)⁻¹ • (((2 : ℝ) : ℂ) • (∑ i, ∑ j, latPair (q := q) α A i j) - P) + (R * bellU q A) • (1 : LatM) := by
    have hkc : ((((r + 1) * (r' + 1) : ℕ) : ℂ)) = ((k : ℝ) : ℂ) := by rw [hk, Complex.ofReal_natCast]
    simp only [bellW, bellK, ← Complex.coe_smul]
    rw [hkc]
    push_cast
    module
  have hle : (bellW α R A - (2 * k)⁻¹ • P).PosSemidef := by
    rw [e]
    exact (hdom.smul (inv_nonneg.2 (by linarith))).add (PosSemidef.one.smul (mul_nonneg hR hu))
  have h := wdiv_mono hle hσ hτpd ((commute_localPairProj_of_latIndepCE hFτ).smul_left _)
    (commute_bellW_of_mem_bellAdm hq R ⟨hτpd, hFτ⟩)
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h
  unfold bellV
  rw [inv_mul_le_iff₀ (by linarith)] at h
  exact h

/-- `u · re tr(Q f(σ, τ)) ≤ V(σ, τ)` for `R ≥ 1` (from `u Q ≤ R u ≤ W_A`). -/
theorem bellU_mul_re_trace_latQ_mul_drelDens_le (hq : 1 ≤ q) {A : Finset (Fin n)} {R : ℝ} (hR : 1 ≤ R)
    {σ τ : LatM} (hσ : σ.PosDef) (hτ : τ ∈ bellAdm α A) :
    bellU q A * (latQ (r + 1) (r' + 1) α A * drelDens σ τ).trace.re ≤ bellV α R A σ τ := by
  obtain ⟨hτpd, hFτ⟩ := hτ
  set Q : LatM := latQ (r + 1) (r' + 1) α A
  have hQh : Qᴴ = Q := conjTranspose_latQ (r + 1) (r' + 1) α A
  have hQQ : Q * Q = Q := latQ_mul_self (r + 1) (r' + 1) α A
  have hu := bellU_nonneg (q := q) A
  have hK : (bellK (q := q) (r := r) (r' := r') α A).PosSemidef := by
    have h := posSemidef_bellW (q := q) (r := r) (r' := r') (α := α) hq (le_refl (0 : ℝ)) A
    simpa [bellW] using h
  have e : bellW α R A - bellU q A • Q = bellK α A + ((R - 1) * bellU q A) • (1 : LatM) + bellU q A • (1 - Q) := by
    simp only [bellW, ← Complex.coe_smul]
    push_cast
    module
  have hle : (bellW α R A - bellU q A • Q).PosSemidef := by
    rw [e]
    exact (hK.add (PosSemidef.one.smul (mul_nonneg (by linarith) hu))).add
      ((posSemidef_one_sub_proj hQh hQQ).smul hu)
  have h := wdiv_mono hle hσ hτpd ((commute_latQ_of_latIndepCE hFτ).smul_left _)
    (commute_bellW_of_mem_bellAdm hq R ⟨hτpd, hFτ⟩)
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h
  exact h

end Weights

/-! ## The `P` block of two `F`-fixed matrices -/

/-- `JS(Pτ, Pξ) ≤ 4 p p' u · JS(Qτ, Qξ)` for `F`-fixed `τ, ξ ≻ 0`. -/
theorem qjs_localPairProj_le (hq : 1 ≤ q) {A : Finset (Fin n)} (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card)
    {τ ξ : LatM} (hτ : τ.PosDef) (hξ : ξ.PosDef) (hFτ : latIndepCE (r + 1) (r' + 1) α A τ = τ)
    (hFξ : latIndepCE (r + 1) (r' + 1) α A ξ = ξ) :
    qjs (localPairProj A (r + 1) (r' + 1) α * τ) (localPairProj A (r + 1) (r' + 1) α * ξ) ≤
      4 * (((r + 1) * (r' + 1) : ℕ) : ℝ) * bellU q A *
        qjs (latQ (r + 1) (r' + 1) α A * τ) (latQ (r + 1) (r' + 1) α A * ξ) := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hFP := posDef_latIndepCE_localPairProj (α := α) (r := r) (r' := r') hq A
  have hFQ := posDef_latIndepCE_latQ (α := α) hq hd
  have hle0 := latIndepCE_localPairProj_le' (α := α) hq hd
  have hhalf := latIndepCE_latQ_ge_half (α := α) hq hd
  have hcP1 := commute_latIndepCE_localPairProj (r + 1) (r' + 1) α hFτ
  have hcP2 := commute_latIndepCE_localPairProj (r + 1) (r' + 1) α hFξ
  have hc0 : 0 ≤ 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ A.card) ^ 2 := by positivity
  set F := latIndepCE (q := q) (r + 1) (r' + 1) α A
  set Q : LatM := latQ (r + 1) (r' + 1) α A
  set P : LatM := localPairProj A (r + 1) (r' + 1) α
  have hQh : Qᴴ = Q := conjTranspose_latQ (r + 1) (r' + 1) α A
  have hQQ : Q * Q = Q := latQ_mul_self (r + 1) (r' + 1) α A
  have hPh : Pᴴ = P := conjTranspose_localPairProj A (r + 1) (r' + 1) α
  have hPP : P * P = P := localPairProj_mul_self A (r + 1) (r' + 1) α
  have hQc : ∀ Z, Q * F Z = F Z * Q := fun Z => latQ_mul_latIndepCE (r + 1) (r' + 1) α A Z
  have hPc : ∀ Z, P * F Z = F Z * P := fun Z => (commute_localPairProj_of_latIndepCE (hF.idem Z)).eq
  set c := 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ A.card) ^ 2 with hc
  -- the `P` block
  have h1 : qjs (P * τ) (P * ξ) ≤ c * qjs τ ξ := by
    rw [hF.qjs_proj_mul hPh hPP hPc hFP hτ hξ hFτ hFξ]
    exact qjs_mul_le_smul hFP hle0 hτ hξ hcP1 hcP2
  -- the `Q` block
  have h2 : qjs τ ξ ≤ 2 * qjs (Q * τ) (Q * ξ) := by
    rw [hF.qjs_proj_mul hQh hQQ hQc hFQ hτ hξ hFτ hFξ]
    have hm := qjs_mul_mono (W := (1 / 2 : ℝ) • (1 : LatM)) (PosDef.one.smul (by norm_num)) hFQ
      hhalf hτ hξ ((Commute.one_left τ).smul_left _)
      ((Commute.one_left ξ).smul_left _) (hF.commute_map_of_commute hQc hFτ) (hF.commute_map_of_commute hQc hFξ)
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, ← Complex.coe_smul,
      ← Complex.coe_smul, qjs_smul_smul (by norm_num) hτ hξ] at hm
    linarith
  calc qjs (P * τ) (P * ξ) ≤ c * (2 * qjs (Q * τ) (Q * ξ)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hc0)
    _ = _ := by rw [hc]; unfold bellU; ring

/-! ## The core inequality -/

/-- **`JS(σ, F σ) ≤ 24 p p' · V(σ, τ)`** for `E`-fixed `σ ≻ 0` and every admissible `τ`. -/
theorem qjs_latIndepCE_le_bellV (hq : 1 ≤ q) {A : Finset (Fin n)} (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card)
    {R : ℝ} (hR : 1 ≤ R) [Nonempty α] {σ : LatM} (hσ : σ.PosDef) (hEσ : regionCE (r + 1) (r' + 1) α A σ = σ)
    {τ : LatM} (hτ : τ ∈ bellAdm α A) :
    qjs σ (latIndepCE (r + 1) (r' + 1) α A σ) ≤ 24 * (((r + 1) * (r' + 1) : ℕ) : ℝ) * bellV α R A σ τ := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hτ' := hτ
  obtain ⟨hτpd, hFτ⟩ := hτ'
  obtain ⟨ξ, hξ, hFξ, hQξ⟩ := exists_detect_xi hq hd hσ hEσ
  have hPσ := commute_localPairProj_of_regionCE hq hEσ
  have hQσ := commute_latQ_of_regionCE hq hEσ
  have hPτ := commute_localPairProj_of_latIndepCE hFτ
  have hQτ := commute_latQ_of_latIndepCE hFτ
  have hPξ := commute_localPairProj_of_latIndepCE hFξ
  have hb0 := qjs_localPairProj_le hq hd hτpd hξ hFτ hFξ
  have ha0 := re_trace_localPairProj_mul_drelDens_le (R := R) hq hd (by linarith) hσ hτ
  have hT := bellU_mul_re_trace_latQ_mul_drelDens_le (α := α) (r := r) (r' := r') hq hR hσ hτ
  set F := latIndepCE (q := q) (r + 1) (r' + 1) α A
  set Q : LatM := latQ (r + 1) (r' + 1) α A
  set P : LatM := localPairProj A (r + 1) (r' + 1) α
  have hQh : Qᴴ = Q := conjTranspose_latQ (r + 1) (r' + 1) α A
  have hQQ : Q * Q = Q := latQ_mul_self (r + 1) (r' + 1) α A
  have hPh : Pᴴ = P := conjTranspose_localPairProj A (r + 1) (r' + 1) α
  have hPP : P * P = P := localPairProj_mul_self A (r + 1) (r' + 1) α
  have hPdef : P = 1 - Q := rfl
  have hPQ : P * Q = 0 := by rw [hPdef]; exact one_sub_mul_proj hQQ
  have hFσ : (F σ).PosDef := hF.posDef hσ
  set k : ℝ := (((r + 1) * (r' + 1) : ℕ) : ℝ) with hk
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  set V := bellV α R A σ τ
  -- step 4: `JS(σ, F σ) ≤ 4 JS(σ, ξ)`
  have h4 : qjs σ (F σ) ≤ 4 * qjs σ ξ := by
    have tri := sqrt_qjs_triangle hσ hξ hFσ
    have dpi := qjs_map_le_of_unital F hF.posSemidef hF.trace hF.map_one hξ hσ
    rw [hFξ, qjs_comm ξ σ] at dpi
    have hs := Real.sqrt_le_sqrt dpi
    exact le_four_mul_of_sqrt_le (qjs_nonneg_of_posDef hσ hFσ) (qjs_nonneg_of_posDef hσ hξ) (by linarith)
  -- step 5: `JS(σ, ξ) = JS(Pσ, Pξ)`
  have h5 : qjs σ ξ = qjs (P * σ) (P * ξ) := by
    have hσdec : σ = P * σ + Q * σ := by rw [hPdef, Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
    have hξdec : ξ = P * ξ + Q * ξ := by rw [hPdef, Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
    have e : qjs σ ξ = qjs (P * σ + Q * σ) (P * ξ + Q * σ) := by
      rw [← hσdec, ← hQξ, ← hξdec]
    rw [e]
    refine qjs_add_compl hPP (isSelfAdjoint_proj_mul hPh hσ.isHermitian hPσ)
      (isSelfAdjoint_proj_mul hPh hξ.isHermitian hPξ) (isSelfAdjoint_proj_mul hQh hσ.isHermitian hQσ)
      (by rw [← Matrix.mul_assoc, hPP]) ?_ (by rw [← Matrix.mul_assoc, hPP]) ?_
      (by rw [← Matrix.mul_assoc, hPQ, Matrix.zero_mul]) ?_
    · rw [Matrix.mul_assoc, ← hPσ.eq, ← Matrix.mul_assoc, hPP]
    · rw [Matrix.mul_assoc, ← hPξ.eq, ← Matrix.mul_assoc, hPP]
    · rw [Matrix.mul_assoc, ← hPσ.eq, ← Matrix.mul_assoc, hPdef, proj_mul_one_sub hQQ, Matrix.zero_mul]
  -- step 6: corner triangle inequality
  have hoσ := posDefOn_proj_mul hPh hPP hσ hPσ
  have hoτ := posDefOn_proj_mul hPh hPP hτpd hPτ
  have hoξ := posDefOn_proj_mul hPh hPP hξ hPξ
  have h6 : qjs (P * σ) (P * ξ) ≤ 2 * qjs (P * σ) (P * τ) + 2 * qjs (P * τ) (P * ξ) :=
    le_two_mul_add_of_sqrt_le (qjs_nonneg_of_posDefOn hPh hPP hoσ hoξ) (qjs_nonneg_of_posDefOn hPh hPP hoσ hoτ)
      (qjs_nonneg_of_posDefOn hPh hPP hoτ hoξ) (sqrt_qjs_triangle_on hPh hPP hoσ hoτ hoξ)
  -- step 8, `P` part: `JS(Pσ, Pτ) ≤ p p' V`
  have ha : 2 * qjs (P * σ) (P * τ) ≤ 2 * k * V :=
    (two_mul_qjs_proj_mul_le hPh hPP hσ hτpd hPσ hPτ).trans ha0
  -- step 8, `Q` part: `u JS(Qσ, Qτ) ≤ ½ V`
  have hJ := two_mul_qjs_proj_mul_le hQh hQQ hσ hτpd hQσ hQτ
  have hu := bellU_nonneg (q := q) A
  have huJ : bellU q A * qjs (Q * σ) (Q * τ) ≤ V / 2 := by nlinarith
  -- step 7: `JS(Pτ, Pξ) ≤ 2 p p' V`
  have hb : qjs (P * τ) (P * ξ) ≤ 2 * k * V := by
    have h := hb0
    rw [hQξ, qjs_comm (Q * τ)] at h
    calc qjs (P * τ) (P * ξ) ≤ 4 * k * (bellU q A * qjs (Q * σ) (Q * τ)) := by rw [← mul_assoc]; exact h
      _ ≤ 4 * k * (V / 2) := mul_le_mul_of_nonneg_left huJ (by linarith)
      _ = 2 * k * V := by ring
  linarith

/-! ## Main results -/

/-- **Defect detection, `JS` form**: `JS(E ρ, F ρ) ≤ 24 p p' · h_A(ρ)` for a positive definite state `ρ`,
`2 (p + p') ≤ q^{|A|}` and `R ≥ 1` (sector `(p, p') = (r + 1, r' + 1)`). -/
theorem qjs_regionCE_latIndepCE_le (hq : 1 ≤ q) {A : Finset (Fin n)} (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card)
    {R : ℝ} (hR : 1 ≤ R) {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    qjs (regionCE (r + 1) (r' + 1) α A ρ) (latIndepCE (r + 1) (r' + 1) α A ρ) ≤
      24 * (r + 1) * (r' + 1) * bellH α R A ρ := by
  have : Nonempty α := nonempty_of_trace_re_eq_one htr
  have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α A
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  set σ := regionCE (q := q) (r + 1) (r' + 1) α A ρ with hσdef
  have hσ : σ.PosDef := hE.posDef hρ
  have hEσ : regionCE (r + 1) (r' + 1) α A σ = σ := hE.idem ρ
  have hFσ : latIndepCE (r + 1) (r' + 1) α A σ = latIndepCE (r + 1) (r' + 1) α A ρ :=
    hE.comp_eq_of_comp_eq hF (regionCE_latIndepCE (r + 1) (r' + 1) α A) ρ
  set k : ℝ := (((r + 1) * (r' + 1) : ℕ) : ℝ) with hk
  have hk0 : 0 < 24 * k := by rw [hk]; positivity
  have hH : qjs σ (latIndepCE (r + 1) (r' + 1) α A σ) / (24 * k) ≤ bellH α R A σ := by
    unfold bellH
    refine le_csInf (bellV_image_nonempty R A σ) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    rw [div_le_iff₀ hk0]
    have := qjs_latIndepCE_le_bellV hq hd hR hσ hEσ hτ
    linarith
  rw [div_le_iff₀ hk0] at hH
  have hmono := bellH_regionCE_le (α := α) hq (by linarith : (0 : ℝ) ≤ R) A hρ
  rw [hFσ] at hH
  have e : (24 : ℝ) * (r + 1) * (r' + 1) = 24 * k := by rw [hk]; push_cast; ring
  rw [e]
  nlinarith

/-- **Defect detection (Lemma 7)**: for a positive definite state `ρ`, `2 (p + p') ≤ q^{|A|}` and `R ≥ 1`,
`D(ρ‖F_A ρ) ≤ D(ρ‖E_A ρ) + 24 p p' (10 + (52/5) log c) · h_A(ρ)` with `c = (q^{|A|})^{2(p+p')}` the index of
`F_A` (sector `(p, p') = (r + 1, r' + 1)`). -/
theorem Drel_latIndepCE_le_regionCE_add_bellH (hq : 1 ≤ q) {A : Finset (Fin n)}
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) {R : ℝ} (hR : 1 ≤ R) {ρ : LatM} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Drel ρ (latIndepCE (r + 1) (r' + 1) α A ρ) ≤
      Drel ρ (regionCE (r + 1) (r' + 1) α A ρ) +
        24 * (r + 1) * (r' + 1) * (10 + 52 / 5 * Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))))) *
          bellH α R A ρ := by
  have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α A
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hσ := hE.posDef hρ
  have hFσ : latIndepCE (r + 1) (r' + 1) α A (regionCE (r + 1) (r' + 1) α A ρ) =
      latIndepCE (r + 1) (r' + 1) α A ρ :=
    hE.comp_eq_of_comp_eq hF (regionCE_latIndepCE (r + 1) (r' + 1) α A) ρ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc1 : (1 : ℝ) ≤ ((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) := one_le_pow₀ (one_le_pow₀ hq1)
  have hC : 0 ≤ 10 + 52 / 5 * Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) := by
    have := Real.log_nonneg hc1; linarith
  -- chain rule
  have hchain := hE.Drel_chain' ρ (latIndepCE (r + 1) (r' + 1) α A ρ)
  rw [regionCE_latIndepCE] at hchain
  -- `D(σ‖F σ) ≤ (10 + 52/5 log c) JS(σ, F σ)`
  have hle : ((((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) • latIndepCE (r + 1) (r' + 1) α A ρ -
      regionCE (r + 1) (r' + 1) α A ρ).PosSemidef := by
    have h := posSemidef_smul_latIndepCE_sub (q := q) (p := r + 1) (p' := r' + 1) (α := α) A hσ.posSemidef
    rwa [hFσ, Nat.cast_pow] at h
  have htr' : (regionCE (r + 1) (r' + 1) α A ρ).trace.re = (latIndepCE (r + 1) (r' + 1) α A ρ).trace.re := by
    rw [hE.trace, hF.trace]
  have h2 := Drel_le_log_mul_qjs hσ (hF.posDef hρ) htr' hc1 hle
  have hJ := qjs_regionCE_latIndepCE_le (α := α) hq hd hR hρ htr
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hJ hC)
  rw [hchain]
  linarith

end StrongKDesign

end
