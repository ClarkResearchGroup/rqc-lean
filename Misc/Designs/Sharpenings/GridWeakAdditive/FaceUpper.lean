import Misc.Designs.Sharpenings.GridWeakAdditive.FaceBox
import Misc.Designs.Sharpenings.GridWeakAdditive.FaceSum
import Misc.Designs.Sharpenings.GridWeakAdditive.Fold
import Misc.Designs.Sharpenings.GridWeakAdditive.Reverse

/-!
# Brickwork on the open grid in `D ≥ 2` dimensions, two queries: from the weights near sides to the error

* **`openAdditive_upper_of_face`**: additive error at depth `(1 + η) log n / (2 log (1/b))`.
* **`openRelative_upper_of_face`**: relative error at depth `(1 + η) log n / log (1/b)`.

Here `b` is at least the decay rate of the infinite grid, and `FaceBound` holds for every `β > b`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open BlockEquilibration (pPrime pPrime_le_one eta zero_lt_eta eta_lt_one')
open GridWeak (wt box slab cuts rad gridGeom)
open TorusWeak (Paired decayRate)
open ApproxDesign (IsWeakDesign IsRelativeDesign circuitLaw)

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- The sum over the sites. `F z` is a product of `s` weights over at least `P` periods: near `m < D` sides it is at
most `C ^ s (β ^ (2 s P)) ^ (D - m)`, and in a corner at most `ν ^ (D s P)`. -/
private theorem sites_le {s D L P r m : ℕ} {C β ν B X e : ℝ} (hC : 1 ≤ C) (hβ : 0 ≤ β) (hL : 1 ≤ L)
    (hLX : (L : ℝ) = Real.exp X) (hB : 2 * (r : ℝ) + 3 ≤ B) (he0 : 0 ≤ e) (he1 : e ≤ 1) (F : Fin (L ^ D) → ℝ)
    (hF1 : ∀ z, (cuts z r).card < D → F z ≤ C ^ s * (β ^ (2 * s * P)) ^ (D - (cuts z r).card))
    (hF2 : ∀ z, (cuts z r).card = D → F z ≤ ν ^ (D * (s * P)))
    (h0 : C ^ s * (Real.exp X * β ^ (2 * s * P)) * B ^ D ≤ e / 72) (h1 : ν ^ (D * (s * P)) * B ^ D ≤ e / 72)
    (hm : Real.exp (D * X) * (1 / 3) ^ m ≤ e / 8) :
    (∀ z, F z ≤ 1 / 6) ∧ ∑ z, (9 * F z + (1 / 3) ^ m) ≤ e / 4 := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hB1 : 1 ≤ B := by linarith only [hB, hr0]
  have hBD : 1 ≤ B ^ D := one_le_pow₀ hB1
  have hBD0 : 0 < B ^ D := lt_of_lt_of_le one_pos hBD
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← hLX] at h0
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (L : ℝ) * β ^ (2 * s * P) := ⟨_, rfl⟩
  rw [← hu] at h0
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact mul_nonneg hL0.le (pow_nonneg hβ _)
  have hCs : 1 ≤ C ^ s := one_le_pow₀ hC
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = e / 72 / B ^ D := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact div_nonneg (by linarith only [he0]) hBD0.le
  have hYB : Y * B ^ D = e / 72 := by
    rw [hY]
    exact div_mul_cancel₀ _ hBD0.ne'
  have hCu : C ^ s * u ≤ Y := by
    rw [hY, le_div_iff₀ hBD0]
    exact h0
  have hYe : Y ≤ e / 72 := hYB ▸ le_mul_of_one_le_right hY0 hBD
  have hu1 : u ≤ 1 := by
    have h := le_mul_of_one_le_left hu0 hCs
    linarith only [h, hCu, hYe, he1]
  have hF : ∀ z, F z ≤ Y * (1 / (L : ℝ)) ^ (D - (cuts z r).card) := fun z => by
    have hc : (cuts z r).card ≤ D := (card_le_univ _).trans_eq (Fintype.card_fin D)
    rcases hc.lt_or_eq with c | c
    · have e1 : β ^ (2 * s * P) = u * (1 / (L : ℝ)) := by
        rw [hu]
        field_simp
      refine (hF1 z c).trans ?_
      rw [e1, mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hCu) (pow_nonneg (by positivity) _)
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hu0 hu1 (by omega)) (by linarith only [hCs])
    · refine (hF2 z c).trans ?_
      rw [c, Nat.sub_self, pow_zero, mul_one, hY, le_div_iff₀ hBD0]
      exact h1
  refine ⟨fun z => ?_, ?_⟩
  · have h1L : 1 / (L : ℝ) ≤ 1 := by
      rw [div_le_one hL0]
      exact_mod_cast hL
    have h := (hF z).trans (mul_le_of_le_one_right hY0 (pow_le_one₀ (by positivity) h1L))
    linarith only [h, hYe, he1]
  · have hS := sum_le_of_cuts hY0 hL hB F hF
    have hn : Real.exp (D * X) = (L : ℝ) ^ D := by rw [hLX, ← Real.exp_nat_mul]
    rw [hn] at hm
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    linarith only [hS, hYB, hm]

/-- The depths of the phases and the bounds on the weights, for relative error (`s = 1`) and additive error
(`s = 2`). -/
private theorem face_setup {s : ℕ} (hs : s = 1 ∨ s = 2) (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {b : ℝ}
    (hb : decayRate q σ ≤ b) (hb1 : b < 1) (hF : ∀ β, b < β → Side.FaceBound q D β) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) (ε : ℝ), L₀ ≤ L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ≤ δ * Real.log L →
      ∃ (w P m M : ℕ) (B : ℝ) (θ : ℕ → Fin (L ^ D) → ℝ), 2 ≤ L ∧ M = w + w + P ∧ 1 ≤ P ∧
        ((2 * D * M : ℕ) : ℝ) ≤ (1 + η) * (D * Real.log L / (s * Real.log (1 / b))) ∧
        2 * (rad m (s * (2 * D * M)) : ℝ) + 3 ≤ B ∧ B ≤ L ∧
        (1 - pPrime q) ^ w * B ^ D ≤ 1 / 3 ∧ 3 * B ^ D * (1 - pPrime q / 2) ^ w ≤ 1 ∧
        (∀ τ, τ = σ ∨ τ = revOrder σ → ∀ (a n : ℕ), n ≤ M → ∀ (z : Fin (L ^ D)) (A : Finset (Fin (L ^ D))),
          A ⊆ box z (rad m (s * (2 * D * M)) - 2 * D * n) →
            wt q (slab L D τ (2 * D * a) (2 * D * n)) A ≤ θ n z) ∧
        (∀ z, θ P z * (if s = 1 then 1 else θ M z) ≤ 1 / 6) ∧
        ∑ z, (9 * (θ P z * (if s = 1 then 1 else θ M z)) + (1 / 3) ^ m) ≤ ε ^ s / 4 := by
  have hb0 : 0 < b := lt_of_lt_of_le (TorusWeak.decayRate_pos hq hD hσ) hb
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (1 / b) := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    exact Real.log_pos ((one_lt_div hb0).2 hb1)
  have hbℓ : b = Real.exp (-ℓ) := by rw [hℓ, one_div, Real.log_inv, neg_neg, Real.exp_log hb0]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith only [hq2]
  have he0 := zero_lt_eta hq1
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = -Real.log (eta q) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμ, neg_pos]
    exact Real.log_neg he0 (eta_lt_one' hq1)
  have heμ : eta q = Real.exp (-μ) := by rw [hμ, neg_neg, Real.exp_log he0]
  have hη2 : 0 < 1 + η / 2 := by linarith only [hη]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (1 + η / 4) / (1 + η / 2) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    rw [hγ]
    exact div_pos (by linarith only [hη]) hη2
  have hγ1 : γ < 1 := by
    rw [hγ, div_lt_one hη2]
    linarith only [hη]
  have hγη : γ * (1 + η / 2) = 1 + η / 4 := by
    rw [hγ]
    exact div_mul_cancel₀ _ hη2.ne'
  obtain ⟨β, hβe⟩ : ∃ β, β = Real.exp (-(γ * ℓ)) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := hβe ▸ (Real.exp_pos _).le
  have hbβ : b < β := by
    rw [hbℓ, hβe]
    refine Real.exp_lt_exp.2 ?_
    have h := mul_lt_mul_of_pos_right hγ1 hℓ0
    linarith only [h]
  have hrev : decayRate q (revOrder σ) < β := by
    rw [decayRate_eq_of_paired (paired_revOrder hσ) hσ]
    exact hb.trans_lt hbβ
  obtain ⟨C₁, hC₁, h₁⟩ := Side.exists_class_bound hq hD hσ (hb.trans_lt hbβ) (hF β hbβ)
  obtain ⟨C₂, -, h₂⟩ := Side.exists_class_bound hq hD (paired_revOrder hσ) hrev (hF β hbβ)
  obtain ⟨C, hCe⟩ : ∃ C, C = max C₁ C₂ := ⟨_, rfl⟩
  have hC : 1 ≤ C := hCe ▸ hC₁.trans (le_max_left _ _)
  have hC0 : 0 ≤ C := by linarith only [hC]
  obtain ⟨δ, K, x₀, hδ0, hpar⟩ := exists_face_params (C := C) hs hD hℓ0 hμ0 hη hγ0 hγη hC
  refine ⟨δ, hδ0, max ⌈Real.exp x₀⌉₊ 2, fun L ε hL hε hε1 hlog => ?_⟩
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  obtain ⟨X, hXe⟩ : ∃ X, X = Real.log L := ⟨_, rfl⟩
  have hLX : (L : ℝ) = Real.exp X := by rw [hXe, Real.exp_log hL0]
  have hX : x₀ ≤ X := by
    have h : Real.exp x₀ ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hL)
    rwa [hLX, Real.exp_le_exp] at h
  obtain ⟨w, P, m, M, hM, hP, hMT, hB, hBL, hw, hm, h0, h1⟩ := hpar X hX
  obtain ⟨B, hBe⟩ : ∃ B, B = K * X ^ 2 := ⟨_, rfl⟩
  rw [← hBe] at hB hBL hw h0 h1
  rw [← hLX] at hBL
  rw [← hβe] at h0
  rw [← heμ] at h1
  obtain ⟨r, hr⟩ : ∃ r, r = rad m (s * (2 * D * M)) := ⟨_, rfl⟩
  rw [← hr] at hB
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := by linarith only [hB, hr0]
  have hrL : 2 * r + 2 ≤ L := by
    have h : 2 * r + 3 ≤ L := by exact_mod_cast hB.trans hBL
    omega
  have hMr : 2 * D * M ≤ r := by
    have h : 2 * D * M ≤ s * (2 * D * M) := Nat.le_mul_of_pos_left _ (by omega)
    refine h.trans ?_
    rw [hr]
    unfold rad
    omega
  have hPM : P ≤ M := by omega
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → Fin (L ^ D) → ℝ, θ = fun n z =>
      if (cuts z r).card = D then eta q ^ (D * n) else C * β ^ (2 * (D - (cuts z r).card) * n) := ⟨_, rfl⟩
  have hwt : ∀ τ, τ = σ ∨ τ = revOrder σ → ∀ (a n : ℕ), n ≤ M → ∀ (z : Fin (L ^ D)) (A : Finset (Fin (L ^ D))),
      A ⊆ box z (r - 2 * D * n) → wt q (slab L D τ (2 * D * a) (2 * D * n)) A ≤ θ n z := by
    intro τ hτ a n hnM z A hA
    have hnr : 2 * D * n ≤ r := (Nat.mul_le_mul_left _ hnM).trans hMr
    have hsum : r - 2 * D * n + 2 * D * n ≤ r := (Nat.sub_add_cancel hnr).le
    have mono : ∀ C' ≤ C, (if (cuts z r).card = D then eta q ^ (D * n)
        else C' * β ^ (2 * (D - (cuts z r).card) * n)) ≤ θ n z := fun C' hC' => by
      rw [hθ]
      dsimp only
      split_ifs
      exacts [le_rfl, mul_le_mul_of_nonneg_right hC' (pow_nonneg hβ0 _)]
    rcases hτ with rfl | rfl
    · exact (h₁ L a n _ r z A hsum hrL hA).trans (mono C₁ (hCe ▸ le_max_left _ _))
    · exact (h₂ L a n _ r z A hsum hrL hA).trans (mono C₂ (hCe ▸ le_max_right _ _))
  -- the product of the weights that enter the error
  have hF1 : ∀ z : Fin (L ^ D), (cuts z r).card < D →
      θ P z * (if s = 1 then 1 else θ M z) ≤ C ^ s * (β ^ (2 * s * P)) ^ (D - (cuts z r).card) := fun z c => by
    have c' : (cuts z r).card ≠ D := c.ne
    rw [hθ]
    dsimp only
    rw [ite_eq_right c', ite_eq_right c', ← pow_mul]
    obtain ⟨k, hk⟩ : ∃ k, k = D - (cuts z r).card := ⟨_, rfl⟩
    rw [← hk]
    rcases hs with rfl | rfl
    · rw [ite_eq_left rfl, mul_one, pow_one]
      exact le_of_eq (by ring)
    · rw [ite_eq_right (by omega : ¬(2 : ℕ) = 1), mul_mul_mul_comm, ← pow_two, ← pow_add]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ0 ?_ ?_) (sq_nonneg _)
      · rw [hβe]
        exact Real.exp_le_one_iff.2 (by linarith only [mul_pos hγ0 hℓ0])
      · have h := Nat.mul_le_mul_left (2 * k) hPM
        have e : 2 * 2 * P * k = 2 * k * P + 2 * k * P := by ring
        omega
  have hF2 : ∀ z : Fin (L ^ D), (cuts z r).card = D →
      θ P z * (if s = 1 then 1 else θ M z) ≤ eta q ^ (D * (s * P)) := fun z c => by
    rw [hθ]
    dsimp only
    rw [ite_eq_left c, ite_eq_left c]
    rcases hs with rfl | rfl
    · rw [ite_eq_left rfl, mul_one, one_mul]
    · rw [ite_eq_right (by omega : ¬(2 : ℕ) = 1), ← pow_add]
      refine pow_le_pow_of_le_one he0.le (eta_lt_one' hq1).le ?_
      have h := Nat.mul_le_mul_left D hPM
      have e : D * (2 * P) = D * P + D * P := by ring
      omega
  have hexp : Real.exp (-(s * δ * X)) ≤ ε ^ s := by
    have h : Real.exp (-(δ * X)) ≤ ε := by
      rw [← Real.exp_log hε, Real.exp_le_exp]
      rw [one_div, Real.log_inv, ← hXe] at hlog
      linarith only [hlog]
    have e : Real.exp (-(s * δ * X)) = Real.exp (-(δ * X)) ^ s := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h s
  have hsites := sites_le (s := s) (P := P) (r := r) (m := m) (e := Real.exp (-(s * δ * X))) hC hβ0
    (by omega : 1 ≤ L) hLX hB (Real.exp_pos _).le (hexp.trans (pow_le_one₀ hε.le hε1))
    (fun z => θ P z * (if s = 1 then 1 else θ M z)) hF1 hF2 h0 h1 hm
  -- the first two phases
  have hp1 : pPrime q ≤ 1 := pPrime_le_one hq1
  have hp9 : 1 / 9 ≤ pPrime q := by
    have h1 : 1 / 3 ≤ ((q : ℝ) - 1) / (q + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [hq2])]
      linarith only [hq2]
    unfold pPrime
    nlinarith only [h1]
  have hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w ≤ 1 := by
    have h1 : (1 - pPrime q / 2) ^ w ≤ Real.exp (-(1 / 18)) ^ w :=
      pow_le_pow_left₀ (by linarith only [hp1]) (by linarith only [hp9, Real.add_one_le_exp (-(1 / 18) : ℝ)]) w
    exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pow_nonneg hB0 D))).trans hw
  have hw₁ : (1 - pPrime q) ^ w * B ^ D ≤ 1 / 3 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hp1] : 0 ≤ 1 - pPrime q)
      (by linarith only [hp9] : 1 - pPrime q ≤ 1 - pPrime q / 2) w) (pow_nonneg hB0 D)
    linarith only [h, hw₂]
  subst hr
  refine ⟨w, P, m, M, B, θ, hL2, hM, hP, ?_, hB, hBL, hw₁, hw₂, hwt, hsites.1,
    hsites.2.trans (by linarith only [hexp])⟩
  rw [← hXe, ← hℓ]
  exact hMT

theorem openAdditive_upper_of_face (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {b : ℝ} (hb : decayRate q σ ≤ b)
    (hb1 : b < 1) (hF : ∀ β, b < β → Side.FaceBound q D β) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ≤ δ * Real.log L →
      (1 + η) * (Real.log ((L : ℝ) ^ D) / (2 * Real.log (1 / b))) ≤ T →
      IsWeakDesign (circuitLaw q (brickwork L D T σ).get) 2 ε := by
  obtain ⟨δ, hδ0, L₀, h⟩ := face_setup (Or.inr rfl) hq hD hσ hb hb1 hF hη
  refine ⟨δ, hδ0, L₀, fun L T ε hL hε hε1 hlog hT => ?_⟩
  obtain ⟨w, P, m, M, B, θ, hL2, hM, hP, hMT, hB, hBL, hw₁, hw₂, hwt, hθ6, hsum⟩ := h L ε hL hε hε1 hlog
  simp only [OfNat.ofNat_ne_one, ite_false, Nat.cast_ofNat] at hMT hθ6 hsum
  have hMT' : 2 * D * M ≤ T := by
    rw [Real.log_pow] at hT
    exact_mod_cast hMT.trans hT
  have hPM : P ≤ M := by omega
  have hslab : ∀ n, (List.range n).flatMap (gridGeom (L := L) hD hσ.brick).lay = slab L D σ 0 n := fun n => by
    rw [List.range_eq_range']
    rfl
  have hfwd : ∀ (a n : ℕ), n ≤ M → ∀ (z : Fin (L ^ D)) (A : Finset (Fin (L ^ D))),
      A ⊆ box z (rad m (2 * (2 * D * M)) - 2 * D * n) → wt q (slab L D σ (2 * D * a) (2 * D * n)) A ≤ θ n z :=
    hwt σ (Or.inl rfl)
  have h0 : ∀ n, n ≤ M → ∀ (z : Fin (L ^ D)) (A : Finset (Fin (L ^ D))),
      A ⊆ box z (rad m (2 * (2 * D * M)) - 2 * D * n) → wt q (slab L D σ 0 (2 * D * n)) A ≤ θ n z :=
    fun n hn z A hA => hfwd 0 n hn z A hA
  have hback : ∀ n, n ≤ M → ∀ (z : Fin (L ^ D)) (A : Finset (Fin (L ^ D))),
      A ⊆ box z (rad m (2 * (2 * D * M)) - 2 * D * n) → wt q (slab L D σ 0 (2 * D * n)).reverse A ≤ θ n z := by
    intro n hn z A hA
    unfold GridWeak.wt
    rw [schedAct_slab_reverse hσ]
    exact hwt (revOrder σ) (Or.inr rfl) 0 n hn z A hA
  have hmain := isWeakDesign_of_shells (gridGeom (L := L) hD hσ.brick) hq (GridD.two_le_pow (by omega) hL2)
    (by omega) (by omega) (P := P) (M := M) (m := m) (w₁ := w) (w₂ := w) (B := B) (ε := ε) hM hB hBL hw₁ hw₂
    (θ P) (θ M)
    (fun z A _ hA => by
      rw [List.range'_eq_map_range, List.flatMap_map]
      have h := hfwd (w + w) P hPM z A hA
      unfold slab at h
      rw [List.range'_eq_map_range, List.flatMap_map] at h
      exact h)
    (fun z A _ hA => by
      rw [hslab]
      exact hback P hPM z A hA)
    (fun z A _ hA => by
      rw [hslab]
      exact h0 M le_rfl z A hA)
    (fun z A _ hA => by
      rw [hslab]
      exact hback M le_rfl z A hA)
    hθ6 hε hε1 hsum
  -- the remaining layers
  have hsplit : brickwork L D T σ = (List.range (2 * D * M)).flatMap (gridGeom (L := L) hD hσ.brick).lay ++
      slab L D σ (2 * D * M) (T - 2 * D * M) := by
    obtain ⟨n, rfl⟩ : ∃ n, T = 2 * D * M + n := ⟨T - 2 * D * M, by omega⟩
    rw [Nat.add_sub_cancel_left]
    unfold brickwork slab
    rw [List.range_add, List.flatMap_append, List.range'_eq_map_range]
    rfl
  rw [hsplit]
  exact isWeakDesign_append (by omega) _ _ hmain

theorem openRelative_upper_of_face (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {b : ℝ} (hb : decayRate q σ ≤ b)
    (hb1 : b < 1) (hF : ∀ β, b < β → Side.FaceBound q D β) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ≤ δ * Real.log L →
      (1 + η) * (Real.log ((L : ℝ) ^ D) / Real.log (1 / b)) ≤ T →
      IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε := by
  obtain ⟨δ, hδ0, L₀, h⟩ := face_setup (Or.inl rfl) hq hD hσ hb hb1 hF hη
  refine ⟨δ, hδ0, L₀, fun L T ε hL hε hε1 hlog hT => ?_⟩
  obtain ⟨w, P, m, M, B, θ, hL2, hM, hP, hMT, hB, hBL, hw₁, hw₂, hwt, hθ6, hsum⟩ := h L ε hL hε hε1 hlog
  simp only [ite_true, mul_one, one_mul, pow_one, Nat.cast_one] at hMT hB hwt hθ6 hsum
  have hMT' : 2 * D * M ≤ T := by
    rw [Real.log_pow] at hT
    exact_mod_cast hMT.trans hT
  have hT₀ : 2 * D * M = 2 * D * (w + w) + 2 * D * P := by rw [hM, Nat.mul_add]
  exact GridWeak.isRelativeDesign_of_shells (gridGeom (L := L) hD hσ.brick) hq (GridD.two_le_pow (by omega) hL2)
    (by omega) (by omega) (w₁ := w) (w₂ := w) (m := m) (T := T) (B := B) (ε := ε) hT₀ hMT' hB hBL hw₁ hw₂ (θ P)
    (fun z A _ hA => hwt σ (Or.inl rfl) (w + w) P (by omega) z A hA) hθ6 hε hε1 hsum

end StrongDesign.GridAdditive

end
