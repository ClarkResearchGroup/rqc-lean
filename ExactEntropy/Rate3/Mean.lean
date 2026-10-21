import ExactEntropy.Rate3.Drift
import ExactEntropy.Rate3.Sums
import ExactEntropy.MeanVsD.Process
import RqcLean.Spectral.HarishChandra.Assembly
import RqcLean.Spectral.PowerSums

/-!
# Rate note 3, §4: the mean channel with its exact first-order term (`prop:mean`, l. 178–190)

`E D̂_t − EDEM = q_sΦ(τ,d) + r₀`, `|r₀| ≤ c(ε) + η̄²/(2(1−η̄)²) + ξε²/(12(1−ε)³) ≤ 2.72ε²`.
Proof of `mean3_raw`: `MeanVsD.gap` (`E D̂ − EDhatB = t(g₁ − κ(d−1)/(2d²)) − (1/d)Σ_j ((d−j)/j)(ζ_{j+1}^t − e^{−τj/d})`,
note `(1/d)(d−j)/j = W_{j+1}`), `Brownian.ED_brownian`, `g1_exact` (the `q_s` part is `Φ`'s first term),
`drift` (the `q_s x_mσ_m` part is `Φ`'s bulk term by `Phi_q_identity`), and for the remainders `W_m x_m ≤ ξ`,
`W_m x_m² ≤ ξ²(m−1)`, (S1), (S2) with `λ = 1 − η̄` (helper `mean3_rem_sum`). All proved
(`#print axioms`: standard axioms only).
-/

open MeasureTheory Real

noncomputable section

namespace Rate3

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- reindex `j ↦ j + 1`: `Σ_{j=1}^k f(j+1) = Σ_{m=2}^{k+1} f(m)` -/
private lemma mean3_reidx (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 k, f (j + 1) = ∑ m ∈ Finset.Icc 2 (k + 1), f m := by
  rw [← Finset.map_add_right_Icc 1 k 1, Finset.sum_map]
  rfl

/-- the remainder sum: if `|e_m| ≤ z_m(x_m c + x_m²η̄²e^{x_mη̄}/2)` then
`|Σ_m W_m e_m| ≤ c + η̄²/(2(1−η̄)²)` (`W_m x_m ≤ ξ`, (S1), (S2) with `λ = 1 − η̄`) -/
private lemma mean3_rem_sum (d : ℕ) (hd : 2 ≤ d) (τ cc ηb : ℝ) (hτ : 0 < τ)
    (hξ8 : τ / d ≤ 1 / 8) (hc : 0 ≤ cc) (hη0 : 0 ≤ ηb) (hη1 : ηb < 1) (e : ℕ → ℝ)
    (he : ∀ m ∈ Finset.Icc 2 d, |e m| ≤ Rate.zB d τ m
      * (xm d τ m * cc + xm d τ m ^ 2 * ηb ^ 2 * exp (xm d τ m * ηb) / 2)) :
    |∑ m ∈ Finset.Icc 2 d, Rate.Wm d m * e m| ≤ cc + ηb ^ 2 / (2 * (1 - ηb) ^ 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set ξ := τ / (d : ℝ) with hξ
  have hξ0 : 0 < ξ := div_pos hτ hd0
  have hterm : ∀ m ∈ Finset.Icc 2 d, |Rate.Wm d m * e m|
      ≤ ξ * cc * Rate.zB d τ m
        + ηb ^ 2 / 2 * (ξ * xm d τ m * exp (-((1 - ηb) * xm d τ m))) := by
    intro m hm
    obtain ⟨hm2, hmd⟩ := Finset.mem_Icc.1 hm
    obtain ⟨hW0, -, hWx, -⟩ := Wm_facts d m hm2 hmd τ hτ.le
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hx0 : 0 ≤ xm d τ m := by unfold xm; exact div_nonneg (mul_nonneg hτ.le (by linarith)) hd0.le
    have hz0 : 0 ≤ Rate.zB d τ m := (exp_pos _).le
    have hze : Rate.zB d τ m * exp (xm d τ m * ηb) = exp (-((1 - ηb) * xm d τ m)) := by
      rw [Rate.zB, ← exp_add]; congr 1; unfold xm; ring
    rw [abs_mul, abs_of_nonneg hW0]
    have h1 := mul_le_mul_of_nonneg_left (he m hm) hW0
    have e1 : Rate.Wm d m * (Rate.zB d τ m
        * (xm d τ m * cc + xm d τ m ^ 2 * ηb ^ 2 * exp (xm d τ m * ηb) / 2))
        = (Rate.Wm d m * xm d τ m) * (cc * Rate.zB d τ m)
          + ηb ^ 2 / 2 * ((Rate.Wm d m * xm d τ m) * xm d τ m
            * (Rate.zB d τ m * exp (xm d τ m * ηb))) := by ring
    rw [e1, hze] at h1
    have h2 : (Rate.Wm d m * xm d τ m) * (cc * Rate.zB d τ m) ≤ ξ * (cc * Rate.zB d τ m) :=
      mul_le_mul_of_nonneg_right hWx (mul_nonneg hc hz0)
    have h3 : (Rate.Wm d m * xm d τ m) * xm d τ m * exp (-((1 - ηb) * xm d τ m))
        ≤ ξ * xm d τ m * exp (-((1 - ηb) * xm d τ m)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWx hx0) (exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ηb ^ 2 / 2)
    nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hS : ∑ m ∈ Finset.Icc 2 (k + 1), (ξ * cc * Rate.zB (k + 1) τ m
        + ηb ^ 2 / 2 * (ξ * xm (k + 1) τ m * exp (-((1 - ηb) * xm (k + 1) τ m))))
      = cc * (ξ * ∑ j ∈ Finset.Icc 1 k, exp (-(1 * ξ * j)))
        + ηb ^ 2 / 2 * (ξ ^ 2 * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * exp (-((1 - ηb) * ξ * j))) := by
    rw [← mean3_reidx k, Finset.sum_add_distrib]
    simp only [Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Rate.zB, hξ]; push_cast; ring_nf
    · refine Finset.sum_congr rfl fun j _ => ?_
      unfold xm; rw [hξ]; push_cast; ring_nf
  have hS1 := sum_S1 hξ0 hξ8 one_pos le_rfl k
  have hl : 0 < 1 - ηb := by linarith
  have hS2 := sum_S2 hξ0 hξ8 hl (by linarith) k
  have hS2' := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ ηb ^ 2 / 2)
  have hS1' := mul_le_mul_of_nonneg_left hS1 hc
  calc |∑ m ∈ Finset.Icc 2 (k + 1), Rate.Wm (k + 1) m * e m|
      ≤ ∑ m ∈ Finset.Icc 2 (k + 1), |Rate.Wm (k + 1) m * e m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum hterm
    _ = _ := hS
    _ ≤ cc * (1 / 1) + ηb ^ 2 / 2 * (1 / (1 - ηb) ^ 2) := add_le_add hS1' hS2'
    _ = cc + ηb ^ 2 / (2 * (1 - ηb) ^ 2) := by field_simp

/-- **Proposition 4.1**, unevaluated remainder -/
theorem mean3_raw (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (ht : 1 ≤ t) (hτd : Rqc.PowerSums.κ d (Setting.stepC B) * t ≤ (d : ℝ) / 8) :
    |∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.EDEM (Rqc.PowerSums.κ d (Setting.stepC B) * t) d
        - qs (Setting.stepC B) * Phi (Rqc.PowerSums.κ d (Setting.stepC B) * t) d|
      ≤ cE d (Setting.stepC B)
        + etab d (Setting.stepC B) ^ 2 / (2 * (1 - etab d (Setting.stepC B)) ^ 2)
        + Rqc.PowerSums.κ d (Setting.stepC B) * t / d * Rqc.PowerSums.ε (Setting.stepC B) ^ 2
          / (12 * (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hd3 : 3 ≤ k + 1 := by omega
  -- the gap formula, `E_ν D̂ = EDEM`
  have hg := MeanVsD.gap B (Rqc.HC.harishChandra (k + 1)) hB htr t (OneStep.g1_hasDerivAt B hB)
  rw [Brownian.ED_brownian (by omega)] at hg
  have hg1r : (∫ U, (1 + CChannel.pm1u (Setting.stepC B) U)
      * Real.log (1 + CChannel.pm1u (Setting.stepC B) U) ∂Rqc.haarU) = Rate.g1 B := rfl
  rw [hg1r] at hg
  obtain ⟨ϱ, hϱ0, hϱ1, hg1⟩ := g1_exact B htr hd3 hε hp2
  set c : Fin (k + 1) → ℝ := Setting.stepC B with hc
  set κ0 := Rqc.PowerSums.κ (k + 1) c with hκ0
  set τ := κ0 * t with hτ
  set D : ℝ := ((k + 1 : ℕ) : ℝ) with hD
  have hκpos : 0 < κ0 := Rqc.PowerSums.κ_pos (by omega) c hp2
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hτpos : 0 < τ := by positivity
  have hD16 : (16 : ℝ) ≤ D := by rw [hD]; exact_mod_cast hd
  have hD0 : 0 < D := by linarith
  have hε0 : 0 ≤ Rqc.PowerSums.ε c := Rqc.PowerSums.eps_nonneg c
  -- the sum in `W_m` form
  have hsum : 1 / D * ∑ j ∈ Finset.Icc 1 (k + 1 - 1), (D - j) / j
        * (OneStep.zeta B (j + 1) ^ t - Real.exp (-(κ0 * t * j / D)))
      = ∑ m ∈ Finset.Icc 2 (k + 1), Rate.Wm (k + 1) m * (OneStep.zeta B m ^ t - Rate.zB (k + 1) τ m) := by
    rw [Nat.add_sub_cancel, Finset.mul_sum, ← mean3_reidx k]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
    have ez : Real.exp (-(κ0 * t * j / D)) = Rate.zB (k + 1) τ (j + 1) := by
      rw [Rate.zB, hτ, hD]; congr 1; push_cast; ring
    rw [ez, Rate.Wm, hD]
    have hj0 : (j : ℝ) ≠ 0 := by linarith
    push_cast
    rw [show (j : ℝ) + 1 - 1 = j by ring]
    field_simp
    ring
  -- the drift, termwise
  set e : ℕ → ℝ := fun m => OneStep.zeta B m ^ t
    - Rate.zB (k + 1) τ m * (1 + qs c * xm (k + 1) τ m * sig (k + 1) m) with he
  have hdr : ∀ m ∈ Finset.Icc 2 (k + 1), |e m| ≤ Rate.zB (k + 1) τ m
      * (xm (k + 1) τ m * cE (k + 1) c + xm (k + 1) τ m ^ 2 * etab (k + 1) c ^ 2
        * exp (xm (k + 1) τ m * etab (k + 1) c) / 2) := by
    intro m hm
    obtain ⟨hm2, hmd⟩ := Finset.mem_Icc.1 hm
    exact (drift B htr hd hε hp2 t m hm2 hmd).1
  have hsplit : ∑ m ∈ Finset.Icc 2 (k + 1), Rate.Wm (k + 1) m
        * (OneStep.zeta B m ^ t - Rate.zB (k + 1) τ m)
      = qs c * ∑ m ∈ Finset.Icc 2 (k + 1), Rate.Wm (k + 1) m * Rate.zB (k + 1) τ m
          * xm (k + 1) τ m * sig (k + 1) m
        + ∑ m ∈ Finset.Icc 2 (k + 1), Rate.Wm (k + 1) m * e m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [he]; ring
  rw [hsplit, Phi_q_identity (k + 1) hd3 τ] at hsum
  -- the exact identity for the remainder
  have hid : ∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.EDEM τ (k + 1) - qs c * Phi τ (k + 1)
      = τ * (D - 1) / (2 * D ^ 2) * ϱ - ∑ m ∈ Finset.Icc 2 (k + 1), Rate.Wm (k + 1) m * e m := by
    set S := ∑ j ∈ Finset.Icc 1 (k + 1 - 1), (D - j) * ((D * j - 2) / (D ^ 2 - 4))
      * Real.exp (-τ * j / D) with hS
    rw [hg, hsum, hg1]
    unfold Phi
    rw [← hD, ← hS, hτ]
    have hD2 : D + 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [hid]
  -- the bounds
  obtain ⟨hη0, -, hη⟩ := etab_le hd c hε hp2
  obtain ⟨hc0, -⟩ := cE_le hd c hε
  have hξ8 : τ / ((k + 1 : ℕ) : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hD0]; linarith
  have hR := mean3_rem_sum (k + 1) (by omega) τ (cE (k + 1) c) (etab (k + 1) c) hτpos hξ8 hc0 hη0
    (by linarith) e hdr
  have h1ε : 0 < 1 - Rqc.PowerSums.ε c := by linarith
  have hA : |τ * (D - 1) / (2 * D ^ 2) * ϱ|
      ≤ τ / D * Rqc.PowerSums.ε c ^ 2 / (12 * (1 - Rqc.PowerSums.ε c) ^ 3) := by
    have h0 : 0 ≤ τ * (D - 1) / (2 * D ^ 2) := by
      apply div_nonneg _ (by positivity); nlinarith
    rw [abs_of_nonneg (mul_nonneg h0 hϱ0)]
    have h1 : τ * (D - 1) / (2 * D ^ 2) ≤ τ / (2 * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc τ * (D - 1) / (2 * D ^ 2) * ϱ ≤ τ / (2 * D) * ϱ := mul_le_mul_of_nonneg_right h1 hϱ0
      _ ≤ τ / (2 * D) * (Rqc.PowerSums.ε c ^ 2 / (6 * (1 - Rqc.PowerSums.ε c) ^ 3)) :=
          mul_le_mul_of_nonneg_left hϱ1 (by positivity)
      _ = _ := by field_simp; ring
  calc |τ * (D - 1) / (2 * D ^ 2) * ϱ - ∑ m ∈ Finset.Icc 2 (k + 1), Rate.Wm (k + 1) m * e m|
      ≤ |τ * (D - 1) / (2 * D ^ 2) * ϱ| + |∑ m ∈ Finset.Icc 2 (k + 1), Rate.Wm (k + 1) m * e m| :=
        abs_sub _ _
    _ ≤ _ := by rw [hD] at hA; linarith

/-- `a²/(2(1-a)²) ≤ b²/(2(1-b)²)` for `0 ≤ a ≤ b < 1`: cross-multiplied, the difference factors as
`(b-a)(a+b-2ab)`, both factors nonnegative. -/
private lemma sq_div_one_sub_sq_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    a ^ 2 / (2 * (1 - a) ^ 2) ≤ b ^ 2 / (2 * (1 - b) ^ 2) := by
  have ha1 : a < 1 := lt_of_le_of_lt hab hb1
  have h1a : (0 : ℝ) < 1 - a := by linarith
  have h1b : (0 : ℝ) < 1 - b := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hb0 : 0 ≤ b := le_trans ha0 hab
  have hsum : 0 ≤ a + b - 2 * a * b := by nlinarith [mul_nonneg ha0 h1b.le, mul_nonneg hb0 h1a.le]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) hsum]

/-- the evaluation `c + η̄²/(2(1−η̄)²) + ξε²/(12(1−ε)³) ≤ 2.72ε²` (`2.1 + 0.604 + 0.01143`).
`q + cc ≤ U := ε + 2.1ε²` (`sq_div_one_sub_sq_mono`), then `1 - U ≥ 1 - (117/110)ε` (using
`2.1ε² ≤ 2.1ε/33`, valid since `ε ≤ 1/33`) reduces the middle term to the quadratic
`(1+2.1ε)² ≤ 1.208(1-(117/110)ε)²`, itself easy since both sides are downward-monotone in `ε`. -/
theorem mean3_scalar {ε q cc ξ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hq0 : 0 ≤ q) (hq : q ≤ ε)
    (hc0 : 0 ≤ cc) (hc : cc ≤ 2.1 * ε ^ 2) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 8) :
    cc + (q + cc) ^ 2 / (2 * (1 - (q + cc)) ^ 2) + ξ * ε ^ 2 / (12 * (1 - ε) ^ 3) ≤ 2.72 * ε ^ 2 := by
  set U := ε + 2.1 * ε ^ 2 with hUdef
  have hu0 : 0 ≤ q + cc := by linarith
  have huU : q + cc ≤ U := by rw [hUdef]; linarith
  have hUlt1 : U < 1 := by rw [hUdef]; nlinarith
  have step12 : (q + cc) ^ 2 / (2 * (1 - (q + cc)) ^ 2) ≤ U ^ 2 / (2 * (1 - U) ^ 2) :=
    sq_div_one_sub_sq_mono hu0 huU hUlt1
  -- bound U²/(2(1-U)²) by 0.604 ε²
  have hL : 1 - (117 / 110 : ℝ) * ε ≤ 1 - U := by
    rw [hUdef]; nlinarith [sq_nonneg ε, hε, hε0]
  have hLpos : (0 : ℝ) ≤ 1 - (117 / 110 : ℝ) * ε := by nlinarith
  have hsqle : (1 - (117 / 110 : ℝ) * ε) ^ 2 ≤ (1 - U) ^ 2 := pow_le_pow_left₀ hLpos hL 2
  have hquad : (1 + 2.1 * ε) ^ 2 ≤ 2 * 0.604 * (1 - (117 / 110 : ℝ) * ε) ^ 2 := by
    nlinarith [hε, hε0, sq_nonneg ε]
  have hmul : ε ^ 2 * (1 + 2.1 * ε) ^ 2 ≤ ε ^ 2 * (2 * 0.604 * (1 - (117 / 110 : ℝ) * ε) ^ 2) :=
    mul_le_mul_of_nonneg_left hquad (sq_nonneg ε)
  have hUsq : U ^ 2 = ε ^ 2 * (1 + 2.1 * ε) ^ 2 := by rw [hUdef]; ring
  have hgbound : U ^ 2 / (2 * (1 - U) ^ 2) ≤ 0.604 * ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc U ^ 2 = ε ^ 2 * (1 + 2.1 * ε) ^ 2 := hUsq
      _ ≤ ε ^ 2 * (2 * 0.604 * (1 - (117 / 110 : ℝ) * ε) ^ 2) := hmul
      _ ≤ ε ^ 2 * (2 * 0.604 * (1 - U) ^ 2) := by nlinarith [hsqle, sq_nonneg ε]
      _ = 0.604 * ε ^ 2 * (2 * (1 - U) ^ 2) := by ring
  -- bound the ξ term by 0.01143 ε²
  have h1eps : (32 / 33 : ℝ) ≤ 1 - ε := by linarith
  have h1eps0 : (0 : ℝ) ≤ 32 / 33 := by norm_num
  have hcube : (32 / 33 : ℝ) ^ 3 ≤ (1 - ε) ^ 3 := pow_le_pow_left₀ h1eps0 h1eps 3
  have hterm3 : ξ * ε ^ 2 / (12 * (1 - ε) ^ 3) ≤ 0.01143 * ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ξ * ε ^ 2 ≤ (1 / 8) * ε ^ 2 := by nlinarith [sq_nonneg ε]
    have h2 : (1 / 8 : ℝ) * ε ^ 2 * 1 ≤ 0.01143 * ε ^ 2 * (12 * (1 - ε) ^ 3) := by
      have h3 : (12 : ℝ) * (32 / 33) ^ 3 ≤ 12 * (1 - ε) ^ 3 := by nlinarith [hcube]
      nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr h3)]
    nlinarith [h1, h2]
  linarith [step12, hgbound, hterm3, hc]

/-- **Proposition 4.1**: `|E D̂ − EDEM − q_sΦ| ≤ 2.72ε²` (glue) -/
theorem mean3 (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (ht : 1 ≤ t) (hτd : Rqc.PowerSums.κ d (Setting.stepC B) * t ≤ (d : ℝ) / 8) :
    |∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.EDEM (Rqc.PowerSums.κ d (Setting.stepC B) * t) d
        - qs (Setting.stepC B) * Phi (Rqc.PowerSums.κ d (Setting.stepC B) * t) d|
      ≤ 2.72 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 := by
  have h := mean3_raw B hB htr hd hε hp2 t ht hτd
  obtain ⟨hc0, hc⟩ := cE_le hd (Setting.stepC B) hε
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hκ0 := (Rqc.PowerSums.κ_pos (by omega) _ hp2).le
  have hξ0 : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) * t / d := by positivity
  have hξ : Rqc.PowerSums.κ d (Setting.stepC B) * t / d ≤ 1 / 8 := by
    rw [div_le_iff₀ hd0]; linarith
  have hq0 : 0 ≤ Rate2.qq (Setting.stepC B) := div_nonneg (abs_nonneg _) hp2.le
  have hq : Rate2.qq (Setting.stepC B) ≤ Rqc.PowerSums.ε (Setting.stepC B) :=
    (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le _)
  have hs := mean3_scalar (Rqc.PowerSums.eps_nonneg _) hε hq0 hq hc0 hc hξ0 hξ
  have e : Rqc.PowerSums.κ d (Setting.stepC B) * t / d * Rqc.PowerSums.ε (Setting.stepC B) ^ 2
      / (12 * (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 3)
      = Rqc.PowerSums.κ d (Setting.stepC B) * t / d * Rqc.PowerSums.ε (Setting.stepC B) ^ 2
      / (12 * (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 3) := rfl
  unfold etab at h
  linarith

end Rate3
