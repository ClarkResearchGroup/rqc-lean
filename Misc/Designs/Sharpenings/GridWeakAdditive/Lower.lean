import Misc.Designs.Sharpenings.GridWeakAdditive.AdditiveTest
import Misc.Designs.Sharpenings.GridWeakAdditive.Reverse
import Misc.Designs.Sharpenings.GridWeakAdditive.RoundTrip
import Misc.Designs.Sharpenings.TorusWeakRel.Lower

/-!
# The lower bound on the depth for weak additive error, for every grid with room for independent translates

* `HasTranslates`: translates of a finite set of the infinite grid behave independently under the gates `l`.
* `additive_lower`: a family of circuits with this property has constant error `ε < 1` against `k ≥ 2` parallel queries
  only at depth `(1 - η) log n / (2 log (1/b))` or more, `b` the decay rate.

Some set of diameter `O(T²)` keeps the weight `κ b ^ T`. There is room for `n / polylog n` translates of it, and
`additive_test` gives `n b ^ (2 T) ≤ polylog n`.
-/

open Finset

open private card_le_of_dist from Misc.Designs.Sharpenings.TorusWeakRel.Lower

noncomputable section

namespace StrongDesign.GridAdditive

open StrongDesign.TorusWeak
open StrongKDesign (WeakErrLe lawAvg setWeight)
open StrongDesign.WeakRelativeLower (schedAct)

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- For every finite set `A` of diameter `R` there are `M ^ D` disjoint sets of the same size on the grid of side `L`
that behave independently under the gates `l`, each like `A` under the layers `σ 0, …, σ (T - 1)` of the infinite grid,
if there is room for cells of side `d ≥ 2 (R + T) + 2`. -/
def HasTranslates (q : ℕ) {D : ℕ} (σ : ℕ → Fin D × Fin 2) (L T : ℕ) (l : List (Edge (L ^ D))) : Prop :=
  ∀ (A : Finset (Fin D → ℤ)) (R d M : ℕ), (∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ R) → A.Nonempty → Even d →
    2 * (R + T) + 2 ≤ d → M * d ≤ L → ∃ B : (Fin D → Fin M) → Finset (Fin (L ^ D)),
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧ (∀ i, (B i).card = A.card) ∧ ∀ I : Finset (Fin D → Fin M),
        schedAct (q : ℝ) l (fun _ => 1) (I.biUnion B) = run (hop q) (dirs σ 0 T) (fun _ => 1) A ^ I.card

/-! ## Arithmetic -/

/-- The part of the mean under Haar that comes from the complement of a set is below the excess of its weight. -/
private theorem haar_rest_le {q a n : ℕ} (hq : 2 ≤ q) (han : 4 * a ≤ n) {κ b ℓ Λ N K₁ L : ℝ} {T D : ℕ}
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (hbl : b = Real.exp (-ℓ)) (hΛ : 1 ≤ Λ)
    (hT : (T : ℝ) * ℓ ≤ Λ / 2 + 2 * D * ℓ) (hK₁ : K₁ = 1 / 2 + 2 * D * ℓ + |Real.log (4 / κ)|)
    (hL : 4 * K₁ * Λ ≤ L) (hLN : L ≤ N) (hN : (n : ℝ) = N) :
    (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n ≤ κ * b ^ T / 4 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have hi0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.2 hq0.le
  obtain ⟨m, hm⟩ : ∃ m, n = a + m := Nat.exists_eq_add_of_le (by omega)
  have e1 : (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n = (q : ℝ)⁻¹ ^ m := by
    rw [hm, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow, one_mul]
  have h1 : (q : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ m := pow_le_pow_left₀ hi0 (inv_anti₀ two_pos hq2) m
  have hNm : N ≤ 2 * m := by
    have h2 : n ≤ 2 * m := by omega
    rw [← hN]
    exact_mod_cast h2
  have h4κ : (0 : ℝ) < 4 / κ := div_pos four_pos hκ
  have h2 : (2 : ℝ)⁻¹ ^ m ≤ Real.exp (-(K₁ * Λ)) := by
    have e : (2 : ℝ)⁻¹ ^ m = Real.exp (-((m : ℝ) * Real.log 2)) := by
      rw [← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos two_pos m), inv_pow]
    rw [e]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h3 : (m : ℝ) * (1 / 2) ≤ m * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg m)
    linarith only [h3, hNm, hL, hLN]
  have h3 : Real.log (4 / κ) + (T : ℝ) * ℓ ≤ K₁ * Λ := by
    have h4 : 0 ≤ 2 * (D : ℝ) * ℓ := by positivity
    have h5 := mul_le_mul_of_nonneg_left hΛ h4
    have h6 := mul_le_mul_of_nonneg_left hΛ (abs_nonneg (Real.log (4 / κ)))
    have h7 := le_abs_self (Real.log (4 / κ))
    have e : K₁ * Λ = Λ / 2 + 2 * D * ℓ * Λ + |Real.log (4 / κ)| * Λ := by
      rw [hK₁]
      ring
    linarith only [e, h5, h6, h7, hT]
  have h8 : Real.exp (-(K₁ * Λ)) ≤ κ * b ^ T / 4 := by
    have e : κ * b ^ T / 4 = Real.exp (-(Real.log (4 / κ) + (T : ℝ) * ℓ)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log h4κ, inv_div, hbl, ← Real.exp_nat_mul, mul_neg]
      ring
    rw [e]
    exact Real.exp_le_exp.2 (neg_le_neg h3)
  rw [e1]
  exact h1.trans (h2.trans h8)

/-- `n b ^ (2 T')` is at most a power of `d`, so `exp (η Λ)` is too. -/
private theorem exp_le_of_test {D M d : ℕ} {T T' : ℕ} {κ b ℓ Λ N ε η C : ℝ}
    (hκ : 0 < κ) (hε : ε < 1) (hbl : b = Real.exp (-ℓ)) (hℓ : 0 < ℓ) (hN : N = Real.exp Λ)
    (hNM : N ≤ (2 * (d : ℝ)) ^ D * (M : ℝ) ^ D) (hd : (d : ℝ) ≤ C * Λ ^ 2) (hT' : T' ≤ T + 2 * D)
    (hT : (T : ℝ) * (2 * ℓ) ≤ (1 - η) * Λ)
    (htest : (1 - ε) * (M : ℝ) ^ D * (κ * b ^ T' / 4) ^ 2 ≤ 32) :
    Real.exp (η * Λ) ≤ 512 * (2 * C) ^ D / (κ ^ 2 * (1 - ε) * b ^ (4 * D)) * Λ ^ (2 * D) := by
  have hb0 : 0 < b := hbl ▸ Real.exp_pos _
  have hb1 : b ≤ 1 := by
    rw [hbl, Real.exp_le_one_iff]
    linarith only [hℓ]
  have h1ε : 0 < 1 - ε := by linarith only [hε]
  have hW : 0 < κ ^ 2 * (1 - ε) * b ^ (4 * D) := mul_pos (mul_pos (pow_pos hκ 2) h1ε) (pow_pos hb0 _)
  have h1 : Real.exp (η * Λ) * b ^ (4 * D) ≤ N * (b ^ T') ^ 2 := by
    have h2 : b ^ (4 * D) * (b ^ T) ^ 2 ≤ (b ^ T') ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one hb0.le hb1 (by omega)
    have h3 : Real.exp (η * Λ) ≤ N * (b ^ T) ^ 2 := by
      rw [hN, hbl, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith only [hT]
    have hN0 : 0 ≤ N := hN ▸ (Real.exp_pos _).le
    calc Real.exp (η * Λ) * b ^ (4 * D) ≤ N * (b ^ T) ^ 2 * b ^ (4 * D) :=
          mul_le_mul_of_nonneg_right h3 (pow_nonneg hb0.le _)
      _ = N * (b ^ (4 * D) * (b ^ T) ^ 2) := by ring
      _ ≤ N * (b ^ T') ^ 2 := mul_le_mul_of_nonneg_left h2 hN0
  have h4 : (2 * (d : ℝ)) ^ D ≤ (2 * C) ^ D * Λ ^ (2 * D) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hd]) D
  have h5 : Real.exp (η * Λ) * (κ ^ 2 * (1 - ε) * b ^ (4 * D)) ≤ 512 * (2 * C) ^ D * Λ ^ (2 * D) := by
    calc Real.exp (η * Λ) * (κ ^ 2 * (1 - ε) * b ^ (4 * D))
        = κ ^ 2 * (1 - ε) * (Real.exp (η * Λ) * b ^ (4 * D)) := by ring
      _ ≤ κ ^ 2 * (1 - ε) * (N * (b ^ T') ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg κ) h1ε.le)
      _ ≤ κ ^ 2 * (1 - ε) * ((2 * (d : ℝ)) ^ D * (M : ℝ) ^ D * (b ^ T') ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNM (sq_nonneg _))
            (mul_nonneg (sq_nonneg κ) h1ε.le)
      _ = 16 * (2 * (d : ℝ)) ^ D * ((1 - ε) * (M : ℝ) ^ D * (κ * b ^ T' / 4) ^ 2) := by ring
      _ ≤ 16 * (2 * (d : ℝ)) ^ D * 32 := mul_le_mul_of_nonneg_left htest (by positivity)
      _ = 512 * (2 * (d : ℝ)) ^ D := by ring
      _ ≤ 512 * ((2 * C) ^ D * Λ ^ (2 * D)) := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ = 512 * (2 * C) ^ D * Λ ^ (2 * D) := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hW]
  exact h5

/-! ## The test on the grid -/

/-- The test of `additive_test` with the translates of a set of small diameter. -/
private theorem test_translates (hq : 2 ≤ q) (hD : 2 ≤ D) {L T k : ℕ} {l : List (Edge (L ^ D))}
    (htr : HasTranslates q σ L T l.reverse) (hk : 2 ≤ k) {ε : ℝ} (hε : ε < 1)
    (herr : WeakErrLe (lawAvg (q := q) l.get) k ε) {A : Finset (Fin D → ℤ)} (hne : A.Nonempty) {R : ℕ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ R) {β : ℝ} (hβ : 0 < β) (hw : β ≤ setWeight q σ T A)
    {d : ℕ} (hd : d = 2 * (2 * R + T + 1)) (hdL : d ≤ L)
    (hrest : ∀ a : ℕ, 4 * a ≤ L ^ D → (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ (L ^ D) ≤ β / 4) :
    ∃ M : ℕ, (L : ℝ) ^ D ≤ (2 * (d : ℝ)) ^ D * (M : ℝ) ^ D ∧ (1 - ε) * (M : ℝ) ^ D * (β / 4) ^ 2 ≤ 32 := by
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
  obtain ⟨B, hB1, hB2, hB3⟩ := htr A R d M hA hne hdE (by omega) hMd
  rw [← ha] at hB2
  rw [← ht] at hB3
  have ha1 : 1 ≤ a := ha ▸ hne.card_pos
  have han : 4 * a ≤ L ^ D := by
    have haR : a ≤ (2 * R + T + 1) ^ D := by
      rw [ha]
      exact (card_le_of_dist hne hA).trans (Nat.pow_le_pow_left (by omega) D)
    have h4 : 4 ≤ 2 ^ D := Nat.pow_le_pow_right two_pos hD
    calc 4 * a ≤ 2 ^ D * (2 * R + T + 1) ^ D := Nat.mul_le_mul h4 haR
      _ = d ^ D := by rw [← mul_pow, hd]
      _ ≤ L ^ D := Nat.pow_le_pow_left hdL D
  have h3 : (q : ℝ)⁻¹ ^ a + β / 2 ≤ t := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h4 : (q : ℝ)⁻¹ ^ A.card + 1 / 2 * run (hop q) (dirs σ 0 T) ne A ≤
        run (hop q) (dirs σ 0 T) (fun _ => 1) A := weight_le_excess hq2 (dirs σ 0 T) (pairing_dirs σ 0 T) A
    have h5 : setWeight q σ T A = run (hop q) (dirs σ 0 T) ne A := congrFun (setWeight_eq q σ T) A
    rw [← ha, ← ht, ← h5] at h4
    linarith only [h4, hw]
  have hx := hrest a han
  have h1 := additive_test (n := L ^ D) (l := l) (δ := β / 2) hq hk herr B hB1 hB2 ha1 han hB3
    (by linarith only [hx, hβ]) h3
  have hcard : Fintype.card (Fin D → Fin M) = M ^ D := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hcard, Nat.cast_pow] at h1
  refine ⟨M, ?_, ?_⟩
  · have h7 : (L : ℝ) ≤ 2 * (d : ℝ) * M := by exact_mod_cast hLM
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg L) h7 D
  · have h8 : (β / 4) ^ 2 ≤ (β / 2 - (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ (L ^ D)) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hβ]) (by linarith only [hx]) 2
    exact (mul_le_mul_of_nonneg_left h8
      (mul_nonneg (by linarith only [hε]) (pow_nonneg (Nat.cast_nonneg M) D))).trans h1

/-! ## The lower bound -/

theorem additive_lower (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) (good : ℕ → Prop)
    (C : ∀ L : ℕ, ℕ → List (Edge (L ^ D))) (hC : ∀ L T T', T ≤ T' → ∃ S, C L T' = C L T ++ S)
    (htr : ∀ L P, 1 ≤ L → good L → HasTranslates q (revOrder σ) L (2 * D * P) (C L (2 * D * P)).reverse)
    {η ε : ℝ} (hη : 0 < η) (hε : ε < 1) :
    ∃ L₀ : ℕ, ∀ L T k : ℕ, L₀ ≤ L → good L → 2 ≤ k → WeakErrLe (lawAvg (q := q) (C L T).get) k ε →
      (1 - η) * (Real.log ((L : ℝ) ^ D) / (2 * Real.log (1 / decayRate q σ))) ≤ T := by
  have hσ' : Paired D (revOrder σ) := paired_revOrder hσ
  obtain ⟨κ, K, hκ, hloc⟩ := exists_local_set hq hD hσ'
  rw [decayRate_eq_of_paired hσ' hσ] at hloc
  have hb0 : 0 < decayRate q σ := decayRate_pos hq hD hσ
  have hb1 : decayRate q σ < 1 := decayRate_lt_one hq hD hσ
  obtain ⟨b, hb⟩ : ∃ b, b = decayRate q σ := ⟨_, rfl⟩
  rw [← hb] at hb0 hb1 hloc ⊢
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (1 / b) := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    exact Real.log_pos ((one_lt_div hb0).2 hb1)
  have hbl : b = Real.exp (-ℓ) := by rw [hℓ, one_div, Real.log_inv, neg_neg, Real.exp_log hb0]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (2 * ℓ) + 2 * D := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    have h1 : (0 : ℝ) < 1 / (2 * ℓ) := one_div_pos.2 (by positivity)
    have h2 : (0 : ℝ) ≤ 2 * D := by positivity
    rw [hc]
    linarith only [h1, h2]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (4 * (K : ℝ) + 4) * c ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 1 / 2 + 2 * D * ℓ + |Real.log (4 / κ)| := ⟨_, rfl⟩
  have hK10 : 0 ≤ K₁ := by
    rw [hK₁]
    positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 512 * (2 * E) ^ D / (κ ^ 2 * (1 - ε) * b ^ (4 * D)) := ⟨_, rfl⟩
  have hW0 : 0 < W := by
    have h1ε : 0 < 1 - ε := by linarith only [hε]
    rw [hW]
    positivity
  obtain ⟨x₀, hx₀⟩ := poly_le_exp hη (2 * W) (2 * D)
  obtain ⟨L₀, hL₀⟩ := exists_side (by omega : 1 ≤ D) (max E (4 * K₁)) (max x₀ 1)
  refine ⟨L₀, fun L T k hL hgood hk herr => ?_⟩
  obtain ⟨hΛ1, hΛ2⟩ := hL₀ L hL 1 one_pos le_rfl (by simp)
  rw [div_one] at hΛ1 hΛ2
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log ((L : ℝ) ^ D) := ⟨_, rfl⟩
  rw [← hΛ] at hΛ1 hΛ2
  rw [← hΛ, ← hℓ]
  refine not_lt.1 fun hT => ?_
  have hxΛ : x₀ ≤ Λ := (le_max_left _ _).trans hΛ1
  have h1Λ : 1 ≤ Λ := (le_max_right _ _).trans hΛ1
  have hΛ0 : 0 < Λ := by linarith only [h1Λ]
  have hΛsq : Λ ≤ Λ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h1Λ hΛ0.le
    linarith only [h1]
  have hEL : E * Λ ^ 2 ≤ L := (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg Λ)).trans hΛ2
  have hKL : 4 * K₁ * Λ ≤ L :=
    (mul_le_mul_of_nonneg_left hΛsq (by linarith only [hK10])).trans
      ((mul_le_mul_of_nonneg_right (le_max_right E _) (sq_nonneg Λ)).trans hΛ2)
  have hLn : L ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_pow (by omega : D ≠ 0), Real.log_zero] at hΛ
    linarith only [hΛ, hΛ0]
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 hLn
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL1
  have hLD : (L : ℝ) ≤ (L : ℝ) ^ D := le_self_pow₀ (by exact_mod_cast hL1) (by omega)
  -- the depth, rounded up to a multiple of `2 D`
  obtain ⟨P, hP⟩ : ∃ P, P = T / (2 * D) + 1 := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = 2 * D * P := ⟨_, rfl⟩
  have hTT' : T < T' := by
    rw [hT', hP]
    exact Nat.lt_mul_div_succ T (by omega)
  have hT'T : T' ≤ T + 2 * D := by
    rw [hT', hP, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le T (2 * D)) _
  have herr' : WeakErrLe (lawAvg (q := q) (C L T').get) k ε := by
    obtain ⟨S, hS⟩ := hC L T T' hTT'.le
    rw [hS]
    exact weakErrLe_append (by omega) (C L T) S herr
  have htr' : HasTranslates q (revOrder σ) L T' (C L T').reverse := by
    rw [hT']
    exact htr L P hL1 hgood
  have hTℓ : (T : ℝ) * (2 * ℓ) < (1 - η) * Λ := by
    have h1 := mul_lt_mul_of_pos_right hT (by positivity : 0 < 2 * ℓ)
    rwa [mul_assoc, div_mul_cancel₀ _ (by positivity : 2 * ℓ ≠ 0)] at h1
  have hTℓ' : (T : ℝ) * (2 * ℓ) ≤ Λ := by linarith only [hTℓ, mul_pos hη hΛ0]
  have hT'r : (T' : ℝ) ≤ T + 2 * D := by exact_mod_cast hT'T
  have hT'c : (T' : ℝ) ≤ c * Λ := by
    have h2 : (T : ℝ) ≤ Λ / (2 * ℓ) := (le_div_iff₀ (by positivity)).2 hTℓ'
    have h3 : c * Λ = Λ / (2 * ℓ) + 2 * D * Λ := by
      rw [hc]
      ring
    have h4 := mul_le_mul_of_nonneg_left h1Λ (by positivity : (0 : ℝ) ≤ 2 * D)
    linarith only [h2, h3, h4, hT'r]
  -- the set and the distance of its translates
  have hT'1 : 1 ≤ T' := by omega
  obtain ⟨A, hne, hA, hAw⟩ := hloc T' hT'1
  obtain ⟨R, hR⟩ : ∃ R, R = K * T' ^ 2 := ⟨_, rfl⟩
  rw [← hR] at hA
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * (2 * R + T' + 1) := ⟨_, rfl⟩
  have hdE : (d : ℝ) ≤ E * Λ ^ 2 := by
    have e : (d : ℝ) = 4 * (K : ℝ) * (T' : ℝ) ^ 2 + 2 * (T' : ℝ) + 2 := by
      rw [hd, hR]
      push_cast
      ring
    have hy1 : (1 : ℝ) ≤ T' := by exact_mod_cast hT'1
    rw [e, hE]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (T' : ℝ) := ⟨_, rfl⟩
    rw [← hy] at hy1 hT'c ⊢
    have h1 := mul_le_mul_of_nonneg_right hy1 (zero_le_one.trans hy1)
    have h2 : y ^ 2 ≤ (c * Λ) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hy1) hT'c 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (K : ℝ) + 4)
    linarith only [h1, h3, hy1]
  have hdL : d ≤ L := by exact_mod_cast hdE.trans hEL
  have hrest : ∀ a : ℕ, 4 * a ≤ L ^ D → (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ (L ^ D) ≤ κ * b ^ T' / 4 := fun a ha => by
    have h1 : (T' : ℝ) * ℓ ≤ Λ / 2 + 2 * D * ℓ := by
      have h2 := mul_le_mul_of_nonneg_right hT'r hℓ0.le
      linarith only [h2, hTℓ']
    exact haar_rest_le hq ha hκ hℓ0 hbl h1Λ h1 hK₁ hKL hLD (Nat.cast_pow L D)
  obtain ⟨M, hNM, htest⟩ := test_translates hq hD htr' hk hε herr' hne hA (mul_pos hκ (pow_pos hb0 T')) hAw
    hd hdL hrest
  have h1 := exp_le_of_test hκ hε hbl hℓ0 (by rw [hΛ, Real.exp_log (pow_pos hLr D)]) hNM hdE hT'T hTℓ.le htest
  rw [← hW] at h1
  have h2 := hx₀ Λ hxΛ
  have h3 : 0 < W * Λ ^ (2 * D) := mul_pos hW0 (pow_pos hΛ0 _)
  linarith only [h1, h2, h3]

end StrongDesign.GridAdditive

end
