import Misc.Designs.Sharpenings.TorusWeakRel.Asymptotics
import Misc.Designs.Sharpenings.TorusWeakRel.Localize
import Misc.Designs.Sharpenings.TorusWeakRel.Test
import Misc.Designs.Sharpenings.TorusWeakRel.Translates

/-!
# The lower bound on the depth of brickwork on the periodic grid

* `torus_lower`: if brickwork of depth `T` on the periodic grid is a weak 2-design with relative error `ε`, then `T` is
  at least `(1 - η) log (n/ε) / log (1/b)`, `b` the decay rate, for every `η > 0` and every large side.

Some set `A` of diameter `R = O(T²)` keeps the weight `κ b ^ (T + 1)`. The grid has room for `M ^ D` translates of `A`
at distance `d = O(T²)`, which behave independently. The test `relative_test` with these sets gives
`M ^ D κ b ^ (T + 1) ≤ 12 ε` (in `weight_le`), so `n b ^ T / ε` is at most a power of `log (n/ε)`.
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open StrongKDesign (setWeight torusBrickwork)

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## Arithmetic -/

/-- The part of the value of Haar that comes from the complements of the sets is small. -/
private theorem rest_le {m a n : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hε : 0 < ε) (h : 2 * (m * (a + 1)) ≤ n)
    (hn : 4 * Real.log (1 / ε) ≤ n) : 2 ^ m * (q : ℝ) ^ (m * a) * (q : ℝ)⁻¹ ^ n ≤ ε := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have hi0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.2 hq0.le
  obtain ⟨s, hs⟩ : ∃ s, s = m + m * a := ⟨_, rfl⟩
  have h1 : 2 * s ≤ n := by
    have e : m * (a + 1) = m + m * a := by ring
    rwa [e, ← hs] at h
  obtain ⟨k, hk⟩ : ∃ k, n = s + k := Nat.exists_eq_add_of_le (by omega)
  have hnk : (n : ℝ) ≤ 2 * k := by
    have h2 : n ≤ 2 * k := by omega
    exact_mod_cast h2
  have e1 : (q : ℝ) ^ s * (q : ℝ)⁻¹ ^ s = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow]
  have e2 : (q : ℝ) ^ m * (q : ℝ) ^ (m * a) = (q : ℝ) ^ s := by rw [hs, pow_add]
  have e3 : (q : ℝ)⁻¹ ^ n = (q : ℝ)⁻¹ ^ s * (q : ℝ)⁻¹ ^ k := by rw [hk, pow_add]
  calc 2 ^ m * (q : ℝ) ^ (m * a) * (q : ℝ)⁻¹ ^ n ≤ (q : ℝ) ^ m * (q : ℝ) ^ (m * a) * (q : ℝ)⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hq2 m) (pow_nonneg hq0.le _)) (pow_nonneg hi0 _)
    _ = (q : ℝ)⁻¹ ^ k := by rw [e2, e3, ← mul_assoc, e1, one_mul]
    _ ≤ (2 : ℝ)⁻¹ ^ k := pow_le_pow_left₀ hi0 (inv_anti₀ two_pos hq2) k
    _ ≤ ε := by
        have h2k : (0 : ℝ) < 2 ^ k := pow_pos two_pos k
        rw [inv_pow, inv_le_comm₀ h2k hε]
        refine (Real.log_le_log_iff (inv_pos.2 hε) h2k).1 ?_
        rw [Real.log_pow]
        rw [one_div] at hn
        have h3 : (k : ℝ) * (1 / 2) ≤ k * Real.log 2 :=
          mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg k)
        linarith only [hn, hnk, h3]

/-- `m δ ≤ 6 ε` if `(1 + h + δ) ^ m ≤ (1 + ε) ((1 + h) ^ m + ε)`. -/
private theorem mul_le_six {t h δ ε X : ℝ} {m : ℕ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hδ : 0 ≤ δ) (ht : h + δ ≤ t)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hX : X ≤ ε) (H : (1 + t) ^ m ≤ (1 + ε) * ((1 + h) ^ m + X)) :
    (m : ℝ) * δ ≤ 6 * ε := by
  have h1 : (1 + h) * (1 + δ / 2) ≤ 1 + t := by
    have h2 := mul_le_mul_of_nonneg_right hh1 hδ
    linarith only [h2, ht]
  have h2 : (1 + h) ^ m * (1 + m * (δ / 2)) ≤ (1 + t) ^ m := by
    calc (1 + h) ^ m * (1 + m * (δ / 2)) ≤ (1 + h) ^ m * (1 + δ / 2) ^ m :=
          mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith only [hδ]) m)
            (pow_nonneg (by linarith only [hh0]) m)
      _ = ((1 + h) * (1 + δ / 2)) ^ m := (mul_pow _ _ _).symm
      _ ≤ (1 + t) ^ m :=
          pow_le_pow_left₀ (mul_nonneg (by linarith only [hh0]) (by linarith only [hδ])) h1 m
  have h3 := h2.trans H
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + h) ^ m := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact one_le_pow₀ (by linarith only [hh0])
  rw [← hP] at h3
  have h4 : P * (1 + m * (δ / 2)) ≤ P * ((1 + ε) * (1 + ε)) := by
    have a1 : X ≤ P * ε := hX.trans (le_mul_of_one_le_left hε.le hP1)
    have a2 := mul_le_mul_of_nonneg_left a1 (by linarith only [hε] : 0 ≤ 1 + ε)
    linarith only [h3, a2]
  have h5 := le_of_mul_le_mul_left h4 (by linarith only [hP1])
  have h6 := mul_le_mul_of_nonneg_left hε1 hε.le
  linarith only [h5, h6]

private theorem size_le {M r d L a : ℕ} (hD : 2 ≤ D) (hr : 0 < r) (ha : a ≤ r ^ D) (hd : d = 2 * r)
    (hMd : M * d ≤ L) : 2 * (M ^ D * (a + 1)) ≤ L ^ D := by
  have h1 : 1 ≤ r ^ D := Nat.succ_le_of_lt (pow_pos hr D)
  have h2 : a + 1 ≤ 2 * r ^ D := by linarith only [h1, ha]
  have e : 2 * (M * r) = M * d := by
    rw [hd]
    ring
  calc 2 * (M ^ D * (a + 1)) ≤ 2 * (M ^ D * (2 * r ^ D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ 2 * (M * r) ^ D := by
        rw [mul_pow M r D]
        ring
    _ ≤ 2 ^ D * (M * r) ^ D := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hD)
    _ = (M * d) ^ D := by rw [← mul_pow, e]
    _ ≤ L ^ D := Nat.pow_le_pow_left hMd D

/-! ## The test on the grid -/

private theorem card_le_of_dist {A : Finset (Fin D → ℤ)} {R : ℕ} (hne : A.Nonempty)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ R) : A.card ≤ (2 * R + 1) ^ D := by
  obtain ⟨x₀, hx₀⟩ := hne
  have h : A ⊆ cube x₀ R := fun x hx => mem_cube.2 fun i => hA x hx x₀ hx₀ i
  refine (card_le_card h).trans ?_
  rw [cube, Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ (2 * R + 1) fun i _ => ?_).trans (by rw [card_univ, Fintype.card_fin])
  change (Icc (x₀ i - (R : ℤ)) (x₀ i + (R : ℤ))).card ≤ 2 * R + 1
  rw [Int.card_Icc]
  omega

private theorem setWeight_succ_le (hq : 2 ≤ q) (T : ℕ) (A : Finset (Fin D → ℤ)) :
    setWeight q σ (T + 1) A ≤ setWeight q σ T A := by
  have h1 : setWeight q σ (T + 1) A = run (hop q) (dirs σ 0 (T + 1)) ne A := congrFun (setWeight_eq q σ (T + 1)) A
  have h2 : setWeight q σ T A = run (hop q) (dirs σ 0 T) ne A := congrFun (setWeight_eq q σ T) A
  rw [h1, h2, dirs_add σ 0 T 1]
  exact run_ne_append_le (hop_pos hq).le (by linarith only [two_hop_le hq]) _ _ A

/-- **The weight of a set of small diameter is at most of order `ε / n`** in a design. -/
private theorem weight_le {L T : ℕ} [NeZero L] (hq : 2 ≤ q) (hD : 2 ≤ D) (hL : Even L) {ε β : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hlog : 4 * Real.log (1 / ε) ≤ L)
    (hdes : ApproxDesign.IsRelativeDesign (ApproxDesign.circuitLaw q (torusBrickwork L D T σ).get) 2 ε)
    {A : Finset (Fin D → ℤ)} (hne : A.Nonempty) {R : ℕ} (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ R) (hβ : 0 ≤ β)
    (hw : β ≤ setWeight q σ T A) {d : ℕ} (hd : d = 2 * (2 * R + T + 1)) (hdL : d ≤ L) :
    (L : ℝ) ^ D * β ≤ 12 * (2 * (d : ℝ)) ^ D * ε := by
  have hL0 : 0 < L := NeZero.pos L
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
  obtain ⟨B, hB1, hB2, hB3⟩ :=
    exists_translates (q := q) (σ := σ) (T := T) hL hA hne hdE (by omega : 2 * (R + T) + 2 ≤ d) hMd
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

/-- **The lower bound**: a weak 2-design with relative error `ε` needs the depth `(1 - η) log (n/ε) / log (1/b)`. -/
theorem torus_lower (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → Even L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ^ 3 ≤ L →
      ApproxDesign.IsRelativeDesign (ApproxDesign.circuitLaw q (torusBrickwork L D T σ).get) 2 ε →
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
  refine ⟨L₀, fun L T ε hL he hε hε1 hlog hdes => ?_⟩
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
  have : NeZero L := ⟨hLn⟩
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
  have hmain := weight_le hq hD he hε hε1 hlog4 hdes hne hA (mul_nonneg hκ.le (pow_nonneg hb0.le (T + 1)))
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

end StrongDesign.TorusWeak

end
