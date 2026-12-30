import Misc.Designs.Sharpenings.GridWeakAdditive.GridTranslates
import Misc.Designs.Sharpenings.TorusWeakRel.Localize
import Misc.Designs.Sharpenings.TorusWeakRel.Lower
import Misc.Designs.Sharpenings.TorusWeakRel.Test
import Misc.Designs.Sharpenings.TorusWeakRel.Asymptotics

/-!
# Brickwork on the open grid, two queries, weak relative error: the lower bound

* **`openRelative_lower`**: no depth below `(1 - η) log (n/ε) / log (1/b)` is enough, `b = decayRate q σ`,
  as on the periodic grid (`torus_lower`).
-/

open Finset

open private rest_le mul_le_six size_le card_le_of_dist setWeight_succ_le
  from Misc.Designs.Sharpenings.TorusWeakRel.Lower

noncomputable section

namespace StrongDesign.GridAdditive

open StrongDesign.TorusWeak
open StrongKDesign (setWeight)
open GridWeak (slab)
open ApproxDesign (IsRelativeDesign circuitLaw)

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- **The weight of a set of small diameter is at most of order `ε / n`** in a design. -/
private theorem weight_le_of_translates {L T : ℕ} {l : List (Edge (L ^ D))} (htr : HasTranslates q σ L T l)
    (hL0 : 0 < L) (hq : 2 ≤ q) (hD : 2 ≤ D) {ε β : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hlog : 4 * Real.log (1 / ε) ≤ L) (hdes : IsRelativeDesign (circuitLaw q l.get) 2 ε)
    {A : Finset (Fin D → ℤ)} (hne : A.Nonempty) {R : ℕ} (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ R) (hβ : 0 ≤ β)
    (hw : β ≤ setWeight q σ T A) {d : ℕ} (hd : d = 2 * (2 * R + T + 1)) (hdL : d ≤ L) :
    (L : ℝ) ^ D * β ≤ 12 * (2 * (d : ℝ)) ^ D * ε := by
  have hd0 : 0 < d := by omega
  have hdE : Even d := by
    rw [hd]
    exact even_two_mul _
  obtain ⟨M, hM⟩ : ∃ M, M = L / d := ⟨_, rfl⟩
  have hMd : M * d ≤ L := by
    rw [hM]
    exact Nat.div_mul_le_self L d
  have hLM : L ≤ 2 * d * M := by
    have h1 : L < d * (M + 1) := by
      rw [hM]
      exact Nat.lt_mul_div_succ L hd0
    have h2 : 0 < M := by
      rw [hM]
      exact Nat.div_pos hdL hd0
    have h3 : d * 1 ≤ d * M := Nat.mul_le_mul_left d h2
    linarith only [h1, h3]
  obtain ⟨a, ha⟩ : ∃ a, a = A.card := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = run (hop q) (dirs σ 0 T) (fun _ => 1) A := ⟨_, rfl⟩
  -- the translates and the test
  obtain ⟨B, hB1, hB2, hB3⟩ := htr A R d M hA hne hdE (by omega : 2 * (R + T) + 2 ≤ d) hMd
  rw [← ha] at hB2
  rw [← ht] at hB3
  have h1 := relative_test (n := L ^ D) (Nat.succ_le_of_lt (pow_pos hL0 D)) hq hε.le hdes B hB1 hB2 hB3
  have hcard : Fintype.card (Fin D → Fin M) = M ^ D := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hcard] at h1
  -- the remainder in the value of Haar
  have haR : a ≤ (2 * R + T + 1) ^ D := by
    rw [ha]
    exact (card_le_of_dist hne hA).trans (Nat.pow_le_pow_left (by omega) D)
  have hs : 2 * (M ^ D * (a + 1)) ≤ L ^ D := size_le hD (by omega) haR hd hMd
  have hn : 4 * Real.log (1 / ε) ≤ ((L ^ D : ℕ) : ℝ) :=
    hlog.trans (Nat.cast_le.2 (Nat.le_self_pow (by omega) L))
  have h2 := rest_le hq hε hs hn
  -- the excess of the weight
  have h3 : (q : ℝ)⁻¹ ^ a + 1 / 2 * β ≤ t := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h4 : (q : ℝ)⁻¹ ^ A.card + 1 / 2 * run (hop q) (dirs σ 0 T) ne A ≤
        run (hop q) (dirs σ 0 T) (fun _ => 1) A := weight_le_excess hq2 (dirs σ 0 T) (pairing_dirs σ 0 T) A
    have h5 : setWeight q σ T A = run (hop q) (dirs σ 0 T) ne A := congrFun (setWeight_eq q σ T) A
    rw [← ha, ← ht, ← h5] at h4
    linarith only [h4, hw]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hi0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.2 (zero_le_one.trans hq1)
  have h6 : ((M ^ D : ℕ) : ℝ) * (1 / 2 * β) ≤ 6 * ε :=
    mul_le_six (pow_nonneg hi0 a) (pow_le_one₀ hi0 (inv_le_one_of_one_le₀ hq1)) (by linarith only [hβ]) h3 hε hε1 h2
      h1
  rw [Nat.cast_pow] at h6
  have h7 : (L : ℝ) ≤ 2 * (d : ℝ) * M := by exact_mod_cast hLM
  have h8 : (L : ℝ) ^ D ≤ (2 * (d : ℝ)) ^ D * (M : ℝ) ^ D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg L) h7 D
  calc (L : ℝ) ^ D * β ≤ (2 * (d : ℝ)) ^ D * (M : ℝ) ^ D * β := mul_le_mul_of_nonneg_right h8 hβ
    _ = 2 * (2 * (d : ℝ)) ^ D * ((M : ℝ) ^ D * (1 / 2 * β)) := by ring
    _ ≤ 2 * (2 * (d : ℝ)) ^ D * (6 * ε) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 12 * (2 * (d : ℝ)) ^ D * ε := by ring

/-! ## The lower bound -/

theorem openRelative_lower (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ^ 3 ≤ L →
      IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε →
      (1 - η) * (Real.log ((L : ℝ) ^ D / ε) / Real.log (1 / decayRate q σ)) ≤ T := by
  obtain ⟨κ, K, hκ, hloc⟩ := exists_local_set hq hD hσ
  have hb0 : 0 < decayRate q σ := decayRate_pos hq hD hσ
  have hb1 : decayRate q σ < 1 := decayRate_lt_one hq hD hσ
  obtain ⟨b, hb⟩ : ∃ b, b = decayRate q σ := ⟨_, rfl⟩
  rw [← hb] at hb0 hb1 hloc ⊢
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (1 / b) := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    exact Real.log_pos ((one_lt_div hb0).2 hb1)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ℓ + 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (4 * (K : ℝ) + 2) * c ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    positivity
  have hκb : 0 < κ * b := mul_pos hκ hb0
  obtain ⟨x₀, hx₀⟩ := poly_le_exp hη (24 * (2 * C) ^ D / (κ * b)) (2 * D)
  obtain ⟨L₀, hL₀⟩ := exists_side (by omega : 1 ≤ D) (max C 4) (max x₀ 1)
  refine ⟨L₀, fun L T ε hL hε hε1 hlog hdes => ?_⟩
  obtain ⟨hΛ1, hΛ2⟩ := hL₀ L hL ε hε hε1 hlog
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log ((L : ℝ) ^ D / ε) := ⟨_, rfl⟩
  rw [← hΛ] at hΛ1 hΛ2
  rw [← hΛ, ← hℓ]
  refine not_lt.1 fun hT => ?_
  -- the side is large compared with `Λ²`
  have hxΛ : x₀ ≤ Λ := (le_max_left _ _).trans hΛ1
  have h1Λ : 1 ≤ Λ := (le_max_right _ _).trans hΛ1
  have hΛ0 : 0 < Λ := by linarith only [h1Λ]
  have hΛsq : Λ ≤ Λ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h1Λ hΛ0.le
    linarith only [h1]
  have hCL : C * Λ ^ 2 ≤ L := (mul_le_mul_of_nonneg_right (le_max_left C 4) (sq_nonneg Λ)).trans hΛ2
  have h4L : 4 * Λ ^ 2 ≤ L := (mul_le_mul_of_nonneg_right (le_max_right C 4) (sq_nonneg Λ)).trans hΛ2
  have hL1 : (1 : ℝ) ≤ L := by linarith only [h4L, hΛsq, h1Λ]
  have hLr : (0 : ℝ) < L := by linarith only [hL1]
  have hLn : L ≠ 0 := (Nat.cast_pos.1 hLr).ne'
  have hL0 : 0 < L := Nat.pos_of_ne_zero hLn
  have htr : HasTranslates q σ L T (brickwork L D T σ) := by
    have e : brickwork L D T σ = slab L D σ 0 T := by rw [brickwork, slab, List.range_eq_range']
    rw [e]
    exact hasTranslates_slab hL0 T
  have hlog4 : 4 * Real.log (1 / ε) ≤ L := by
    have h1 : Real.log (1 / ε) ≤ Λ := by
      rw [hΛ]
      exact Real.log_le_log (one_div_pos.2 hε) (div_le_div_of_nonneg_right (one_le_pow₀ hL1) hε.le)
    linarith only [h1, hΛsq, h4L]
  -- the depth is at most of order `Λ`
  have hT1 : (T : ℝ) * ℓ < (1 - η) * Λ := by
    have h1 := mul_lt_mul_of_pos_right hT hℓ0
    rwa [mul_assoc, div_mul_cancel₀ _ hℓ0.ne'] at h1
  have hy2 : (T : ℝ) + 1 ≤ c * Λ := by
    have h1 : (T : ℝ) * ℓ ≤ Λ := by linarith only [hT1, mul_pos hη hΛ0]
    have h2 : (T : ℝ) ≤ Λ / ℓ := (le_div_iff₀ hℓ0).2 h1
    have h3 : c * Λ = Λ / ℓ + Λ := by
      rw [hc]
      ring
    rw [h3]
    linarith only [h2, h1Λ]
  -- the set and the distance of its translates
  obtain ⟨A, hne, hA, hAw⟩ := hloc (T + 1) (Nat.le_add_left 1 T)
  obtain ⟨R, hR⟩ : ∃ R, R = K * (T + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hR] at hA
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * (2 * R + T + 1) := ⟨_, rfl⟩
  have hdC : (d : ℝ) ≤ C * Λ ^ 2 := by
    have e : (d : ℝ) = 4 * (K : ℝ) * ((T : ℝ) + 1) ^ 2 + 2 * ((T : ℝ) + 1) := by
      rw [hd, hR]
      push_cast
      ring
    have hy1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) T]
    rw [e, hC]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (T : ℝ) + 1 := ⟨_, rfl⟩
    rw [← hy] at hy1 hy2 ⊢
    have h1 := mul_le_mul_of_nonneg_right hy1 (zero_le_one.trans hy1)
    have h2 : y ^ 2 ≤ (c * Λ) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hy1) hy2 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (K : ℝ) + 2)
    linarith only [h1, h3]
  have hdL : d ≤ L := by exact_mod_cast hdC.trans hCL
  have hmain := weight_le_of_translates htr hL0 hq hD hε hε1 hlog4 hdes hne hA
    (mul_nonneg hκ.le (pow_nonneg hb0.le (T + 1)))
    (hAw.trans (setWeight_succ_le hq T A)) hd hdL
  -- `exp (η Λ)` is at most a power of `Λ`
  have hbT : b ^ T = Real.exp (-((T : ℝ) * ℓ)) := by
    rw [hℓ, one_div, Real.log_inv, mul_neg, neg_neg, ← Real.log_pow, Real.exp_log (pow_pos hb0 T)]
  have h6 : Real.exp Λ * (κ * b ^ (T + 1)) ≤ 12 * (2 * (d : ℝ)) ^ D := by
    rw [hΛ, Real.exp_log (div_pos (pow_pos hLr D) hε), div_mul_eq_mul_div, div_le_iff₀ hε]
    exact hmain
  have h7 : Real.exp (η * Λ) ≤ Real.exp Λ * b ^ T := by
    rw [hbT, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hT1])
  have h8 : κ * b * Real.exp (η * Λ) ≤ 12 * (2 * (d : ℝ)) ^ D := by
    have h1 := mul_le_mul_of_nonneg_left h7 hκb.le
    have e : κ * b * (Real.exp Λ * b ^ T) = Real.exp Λ * (κ * b ^ (T + 1)) := by
      rw [pow_succ]
      ring
    rw [e] at h1
    exact h1.trans h6
  have h9 : (2 * (d : ℝ)) ^ D ≤ (2 * C) ^ D * Λ ^ (2 * D) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hdC]) D
  have h10 := hx₀ Λ hxΛ
  rw [div_mul_eq_mul_div, div_le_iff₀ hκb] at h10
  have h11 : 0 < (2 * C) ^ D * Λ ^ (2 * D) := by positivity
  linarith only [h8, h9, h10, h11]

end StrongDesign.GridAdditive

end
