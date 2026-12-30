import Designs.Strong.Relative.DegreeDecay.ShortChain
import RqcLean.Haar.Weingarten.SiteMomentBound

/-!
# The constant in the bound for one gate

The bound for the average over one gate, `GateAverageBound q κ L 0 1`, holds for every `q ≥ 2` with the factor
`κ = 1/10` and with an explicit shift `L` of the Casimir operators.

## Main definitions and results

* `gateL q = (q ^ 41) ^ 512`: the shift. It is a generous upper bound for the number that the proof gives
  (`Rqc.gateRootConst`), and depends on the local dimension `q` only.
* `one_le_gateL`; **`gateAverageBound_gateL`**: the bound for one gate with `L = gateL q`.

**Proof idea.** By `LieAction.integral_conj_le_site` the bound holds for all `L ≥ (D / η)^512`, where
`η = (10/9)^(1/512) - 1 ≥ 1/5120` and `D` is a polynomial expression in the dimensions of the gate, at most `361 q^20`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (gateRootConst)

/-- **The shift of the Casimir operators** in the bound for one gate. -/
def gateL (q : ℕ) : ℝ := ((q : ℝ) ^ 41) ^ 512

theorem one_le_gateL {q : ℕ} (hq : 1 ≤ q) : 1 ≤ gateL q :=
  one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hq))

/-- The factor in the bound for one gate: `(1/10)^(-(1/512)) ≤ 10`. -/
theorem tenth_rpow_le : (1 / 10 : ℝ) ^ (-(1 / 512) : ℝ) ≤ 10 := by
  have h : (1 / 10 : ℝ) ^ (-(1 / 512) : ℝ) ≤ (1 / 10 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_neg_one] at h
  linarith only [h]

/-- `(10/9)^(1/512) - 1 ≥ 1/5120`. -/
theorem ten_ninths_rpow_sub_one_ge : 1 / 5120 ≤ (10 / 9 : ℝ) ^ (1 / 512 : ℝ) - 1 := by
  have h1 : Real.exp (1 / 10) ≤ 10 / 9 := by
    have h2 := Real.add_one_le_exp (-(1 / 10) : ℝ)
    have h3 : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith only [h2, h3, Real.exp_pos (1 / 10 : ℝ)]
  have h4 : Real.exp (1 / 5120) ≤ (10 / 9 : ℝ) ^ (1 / 512 : ℝ) := by
    have h5 := Real.rpow_le_rpow (Real.exp_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 512)
    rwa [← Real.exp_mul, show (1 / 10 * (1 / 512) : ℝ) = 1 / 5120 by norm_num] at h5
  have h6 := Real.add_one_le_exp (1 / 5120 : ℝ)
  linarith only [h4, h6]

/-- The error constant of the bound for one gate is at most `180 x^20`, if the dimensions are bounded by powers of
`x ≥ 2`. -/
theorem errConst_le {G : Rqc.GateConst} {x M : ℝ} (hx : 2 ≤ x) (hB : G.B ≤ x ^ 2) (hK : G.lam⁻¹ * G.K ≤ 9 * x ^ 4)
    (hM0 : 0 ≤ M) (hM : M ≤ x ^ 8) : Rqc.GateRoot.errConst G M 8 ≤ 180 * x ^ 20 := by
  have hx0 : 0 < x := by linarith only [hx]
  have hK0 : 0 ≤ G.lam⁻¹ * G.K := mul_nonneg (inv_nonneg.2 G.lam_pos.le) (zero_le_one.trans G.one_le_K)
  have p4 : (16 : ℝ) ≤ x ^ 4 := (by norm_num : (16 : ℝ) = 2 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) hx 4)
  have p2 : (4 : ℝ) ≤ x ^ 2 := (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hx 2)
  have p12 : (16 : ℝ) ≤ x ^ 12 := p4.trans (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num))
  obtain ⟨T, hT⟩ : ∃ T, T = 16 + 2 * (G.lam⁻¹ * G.K + 4) * M * 8 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    positivity
  have hT1 : T ≤ 149 * x ^ 12 := by
    have h1 : (G.lam⁻¹ * G.K + 4) * M ≤ (9 * x ^ 4 + 4) * x ^ 8 :=
      mul_le_mul (by linarith only [hK]) hM hM0 (by positivity)
    have h2 : x ^ 8 * 16 ≤ x ^ 8 * x ^ 4 := mul_le_mul_of_nonneg_left p4 (by positivity)
    have e1 : (9 * x ^ 4 + 4) * x ^ 8 = 9 * x ^ 12 + 4 * x ^ 8 := by ring
    have e2 : x ^ 8 * x ^ 4 = x ^ 12 := by ring
    rw [e1] at h1
    rw [e2] at h2
    rw [hT]
    linarith only [h1, h2, p12]
  have hMT : M * T ≤ 149 * x ^ 20 := by
    refine (mul_le_mul hM hT1 hT0 (by positivity)).trans_eq ?_
    ring
  have hsq : √(M * (M * T)) ≤ 13 * x ^ 14 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (mul_le_mul hM hMT (mul_nonneg hM0 hT0) (by positivity)).trans ?_⟩
    have e1 : x ^ 8 * (149 * x ^ 20) = 149 * x ^ 28 := by ring
    have e2 : (13 * x ^ 14) ^ 2 = 169 * x ^ 28 := by ring
    have h1 : 0 ≤ x ^ 28 := by positivity
    rw [e1, e2]
    linarith only [h1]
  have h3 : G.lam⁻¹ * G.K * √(M * (M * T)) ≤ 30 * x ^ 20 := by
    refine (mul_le_mul hK hsq (Real.sqrt_nonneg _) (by positivity)).trans ?_
    have e1 : 9 * x ^ 4 * (13 * x ^ 14) = 117 * x ^ 18 := by ring
    have h2 : x ^ 18 * 4 ≤ x ^ 18 * x ^ 2 := mul_le_mul_of_nonneg_left p2 (by positivity)
    have e2 : x ^ 18 * x ^ 2 = x ^ 20 := by ring
    rw [e2] at h2
    rw [e1]
    linarith only [h2, pow_nonneg hx0.le 18]
  have h4 : x ^ 2 ≤ x ^ 20 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
  have h5 : Rqc.GateRoot.errConst G M 8 = G.B + M * T + G.lam⁻¹ * G.K * √(M * (M * T)) := by
    rw [hT]
    rfl
  rw [h5]
  linarith only [hB, h4, hMT, h3]

/-- **The bound for the average over one gate** holds for every `q ≥ 2` with exponent `1/512`, factor `10^(1/512)` and
the explicit shift `gateL q`. -/
theorem gateAverageBound_gateL {q : ℕ} (hq : 2 ≤ q) : GateAverageBound q (1 / 10) (gateL q) 0 1 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨T, hT⟩ := exists_isTracelessBasis (Fin q)
  have hcard : 2 ≤ Fintype.card (Fin q) := by rwa [Fintype.card_fin]
  have h3 : (0 : ℝ) < 3 * Fintype.card (Fin q) := by
    rw [Fintype.card_fin]
    positivity
  have hmom := siteMoments_of_quarter (E := fun a => siteEmb (Fin q) (T a)) (Real.sqrt_pos.2 h3)
    fun ω h1 h2 h4 => lintegral_siteXi_rpow_neg_quarter_le hcard hcard hT h1 h2 h4
  have hs4 : √(3 * (Fintype.card (Fin q) : ℝ)) ^ 4 = 9 * (q : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt h3.le, Fintype.card_fin]
    ring
  have hlam : (√(3 * (Fintype.card (Fin q) : ℝ)) ^ 4)⁻¹ * (Fintype.card (Fin q) : ℝ) ^ 2 = 1 / 9 := by
    rw [hs4, Fintype.card_fin]
    field_simp
  have hlam0 : 0 < (√(3 * (Fintype.card (Fin q) : ℝ)) ^ 4)⁻¹ := inv_pos.2 (pow_pos (Real.sqrt_pos.2 h3) 4)
  have hlam1 : (√(3 * (Fintype.card (Fin q) : ℝ)) ^ 4)⁻¹ * (Fintype.card (Fin q) : ℝ) ^ 2 ≤ 1 := by
    rw [hlam]
    norm_num
  -- the threshold for the shift is at most `gateL q`
  have hthr : gateRootConst (siteGateConst (Fin q) (Fin q)
      (Fintype.card (Fin (Fintype.card (Fin q) * Fintype.card (Fin q) - 1))) (√(3 * (Fintype.card (Fin q) : ℝ))) hlam0
        hlam1) (1 / 10) (Fintype.card (Fin q × Fin q) * Fintype.card (Fin q × Fin q) - 1) 8 ≤ gateL q := by
    obtain ⟨G, hG⟩ : ∃ G, G = siteGateConst (Fin q) (Fin q)
      (Fintype.card (Fin (Fintype.card (Fin q) * Fintype.card (Fin q) - 1))) (√(3 * (Fintype.card (Fin q) : ℝ))) hlam0
        hlam1 := ⟨_, rfl⟩
    have g1 : G.B = (q : ℝ) ^ 2 := by
      rw [hG]
      change (Fintype.card (Fin q) : ℝ) ^ 2 = _
      rw [Fintype.card_fin]
    have g2 : G.lam⁻¹ = 9 * (q : ℝ) ^ 2 := by
      rw [hG]
      change ((√(3 * (Fintype.card (Fin q) : ℝ)) ^ 4)⁻¹)⁻¹ = _
      rw [inv_inv, hs4]
    have g3 : G.K = (q : ℝ) ^ 2 := by
      rw [hG]
      change ((Fintype.card (Fin (Fintype.card (Fin q) * Fintype.card (Fin q) - 1)) : ℕ) : ℝ) + 1 = _
      rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_sub (Nat.mul_pos (by omega) (by omega)), Nat.cast_mul]
      push_cast
      ring
    have g4 : G.M₄ ≤ 2 * q := by
      rw [hG]
      change max 1 (√(3 * (Fintype.card (Fin q) : ℝ))) ≤ _
      rw [Fintype.card_fin]
      refine max_le (by linarith only [hq2]) (Real.sqrt_le_iff.2 ⟨by linarith only [hq2], ?_⟩)
      nlinarith only [hq2]
    have g5 : G.lam * G.B / (1 / 10) = 10 / 9 := by
      have h : G.lam * G.B = 1 / 9 := by
        rw [hG]
        exact hlam
      rw [h]
      norm_num
    rw [← hG]
    obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (Fin q × Fin q) * Fintype.card (Fin q × Fin q) - 1 := ⟨_, rfl⟩
    rw [← hN]
    have hN1 : ((N * N : ℕ) : ℝ) ≤ (q : ℝ) ^ 8 := by
      have h1 : N ≤ q ^ 4 := by
        rw [hN, Fintype.card_prod, Fintype.card_fin]
        exact (Nat.sub_le _ _).trans_eq (by ring)
      have h2 : N * N ≤ q ^ 8 := (Nat.mul_le_mul h1 h1).trans_eq (by ring)
      exact_mod_cast h2
    have hD : Rqc.GateRoot.scaleConst G N 8 ≤ 361 * (q : ℝ) ^ 20 := by
      have h1 := errConst_le (G := G) hq2 g1.le (by
        rw [g2, g3]
        exact le_of_eq (by ring)) (Nat.cast_nonneg (N * N)) hN1
      have h2 : (2 : ℝ) * q ≤ (q : ℝ) ^ 20 := by
        have h4 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 20 := pow_le_pow_right₀ (by linarith only [hq2]) (by norm_num)
        nlinarith only [h4, hq2]
      unfold Rqc.GateRoot.scaleConst
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith only [h1, h2, g4]
    have hD0 := Rqc.GateRoot.scaleConst_nonneg G N 8
    have hη := ten_ninths_rpow_sub_one_ge
    unfold Rqc.gateRootConst gateL
    rw [g5]
    refine max_le (one_le_pow₀ (one_le_pow₀ (by linarith only [hq2])))
      (pow_le_pow_left₀ (div_nonneg hD0 (by linarith only [hη])) ?_ 512)
    have p21 : (2097152 : ℝ) ≤ (q : ℝ) ^ 21 :=
      (by norm_num : (2097152 : ℝ) = 2 ^ 21).trans_le (pow_le_pow_left₀ (by norm_num) hq2 21)
    calc _ ≤ 361 * (q : ℝ) ^ 20 / (1 / 5120) := div_le_div₀ (by positivity) hD (by norm_num) hη
      _ = 1848320 * (q : ℝ) ^ 20 := by ring
      _ ≤ (q : ℝ) ^ 21 * (q : ℝ) ^ 20 := mul_le_mul_of_nonneg_right (by linarith only [p21]) (by positivity)
      _ = (q : ℝ) ^ 41 := by ring
  intro α H _ _ _ _ _ _ _ P
  exact P.integral_conj_le_site hT hmom hlam0 hlam1 (by norm_num) (by rw [hlam]; norm_num) hthr

/-- The bound for one gate for some shift; `gateAverageBound_gateL` has the shift. -/
theorem exists_gateAverageBound_tenth {q : ℕ} (hq : 2 ≤ q) : ∃ L : ℝ, 1 ≤ L ∧ GateAverageBound q (1 / 10) L 0 1 :=
  ⟨gateL q, one_le_gateL (by omega), gateAverageBound_gateL hq⟩

end StrongKDesign

end
