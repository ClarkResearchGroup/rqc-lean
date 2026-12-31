import Misc.Designs.Sharpenings.MatchingStrongAdditive.Testers
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.BurnIn

/-!
# The through components of a typical operator

## Main results

* **`exists_compNorm_typ_le`**: after a constant number of layers the component on `w ≤ η n` sites is at most `z^w`, for every
  prescribed `z > 0`;
* **`exists_sum_compNorm_le`**: after `log n/(2 log (1/ρ)) + C` layers the squares of all components on the subsets of a set
  of at most `η n` sites have a bounded sum. This is the scalar recursion of the weak designs (`exists_scalar_bound`).
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

/-! ## Auxiliary facts -/

namespace ThroughAux

theorem mul_div_two_mul {Q : ℝ} (hQ : 0 < Q) (z : ℝ) : Q * (z / (2 * Q)) = z / 2 := by
  rw [mul_div_assoc', mul_comm Q z, mul_div_mul_right _ _ hQ.ne']

/-- The main term of the bound on the components. -/
theorem pow_mul_sqrt_le {Q z : ℝ} (hQ : 0 < Q) (hz : 0 < z) {w : ℕ} (hw : 1 ≤ w) :
    Q ^ w * √(((z / (2 * Q)) ^ 2) ^ w) ≤ z ^ w / 2 := by
  have h0 : 0 ≤ z / (2 * Q) := div_nonneg hz.le (mul_nonneg zero_le_two hQ.le)
  have h1 : ((z / (2 * Q)) ^ 2) ^ w = ((z / (2 * Q)) ^ w) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 w]
  have h2 : Q ^ w * (z / (2 * Q)) ^ w = (z / 2) ^ w := by rw [← mul_pow, mul_div_two_mul hQ]
  have h3 : (2 : ℝ) ≤ 2 ^ w := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ w := pow_le_pow_right₀ one_le_two hw
  rw [h1, Real.sqrt_sq (pow_nonneg h0 w), h2, div_pow]
  exact div_le_div_of_nonneg_left (pow_nonneg hz.le w) two_pos h3

/-- The error term of the bound on the components. -/
theorem exists_error_le {Q z c : ℝ} (hQ : 0 < Q) (hz : 0 < z) (hc : 0 < c) : ∃ (η : ℝ) (n₀ : ℕ), 0 < η ∧
    ∀ n w : ℕ, n₀ ≤ n → (w : ℝ) ≤ η * n → 2 * Q ^ w * √(Real.exp (-c * n)) ≤ z ^ w / 2 := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = max (Q / z) 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact le_max_right _ _
  have hLQ : Q / z ≤ L := by
    rw [hL]
    exact le_max_left _ _
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL1
  obtain ⟨l, hld⟩ : ∃ l : ℝ, l = Real.log L + 1 := ⟨_, rfl⟩
  have hl0 : 0 < l := by linarith only [hl, hld]
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (12 / c)
  refine ⟨c / (4 * l), n₀, div_pos hc (mul_pos four_pos hl0), fun n w hn hw => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.exp (c * n / 4) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = √(Real.exp (-c * n)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact Real.exp_pos _
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact Real.sqrt_nonneg _
  have h12 : 12 ≤ (n : ℝ) * c := (div_le_iff₀ hc).1 (hn₀.trans (Nat.cast_le.2 hn))
  have ha4 : 4 ≤ a := by
    rw [ha]
    have h := Real.add_one_le_exp (c * n / 4)
    linarith only [h, h12]
  have haw : L ^ w ≤ a := by
    have e : L ^ w = Real.exp (w * Real.log L) := by rw [Real.exp_nat_mul, Real.exp_log hL0]
    have h1 : (w : ℝ) * Real.log L ≤ w * l :=
      mul_le_mul_of_nonneg_left (by linarith only [hld]) (Nat.cast_nonneg w)
    have h2 : (w : ℝ) * l ≤ c / (4 * l) * n * l := mul_le_mul_of_nonneg_right hw hl0.le
    have h3 : c / (4 * l) * n * l = c * n / 4 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_mul_right _ _ hl0.ne']
    rw [e, ha]
    refine Real.exp_le_exp.2 ?_
    linarith only [h1, h2, h3]
  have hab : a * a * b = 1 := by
    have h1 : b = Real.exp (-(c * n / 2)) := by
      have e : -c * (n : ℝ) = -(c * n / 2) + -(c * n / 2) := by ring
      rw [hb, e, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    have e : c * (n : ℝ) / 4 + c * n / 4 + -(c * n / 2) = 0 := by ring
    rw [h1, ha, ← Real.exp_add, ← Real.exp_add, e, Real.exp_zero]
  have hab4 : a * b ≤ 1 / 4 := by
    have h1 : 4 * (a * b) ≤ a * (a * b) := mul_le_mul_of_nonneg_right ha4 (mul_nonneg ha0.le hb0)
    have h2 : a * (a * b) = a * a * b := by ring
    linarith only [h1, h2, hab]
  have hzw : 0 ≤ z ^ w := pow_nonneg hz.le w
  have hQw : Q ^ w ≤ a * z ^ w := by
    have h1 : Q ≤ L * z := (div_le_iff₀ hz).1 hLQ
    calc Q ^ w ≤ (L * z) ^ w := pow_le_pow_left₀ hQ.le h1 w
      _ = L ^ w * z ^ w := mul_pow _ _ _
      _ ≤ a * z ^ w := mul_le_mul_of_nonneg_right haw hzw
  rw [← hb]
  have h1 : Q ^ w * b ≤ a * z ^ w * b := mul_le_mul_of_nonneg_right hQw hb0
  have h2 : a * b * z ^ w ≤ 1 / 4 * z ^ w := mul_le_mul_of_nonneg_right hab4 hzw
  have h3 : a * z ^ w * b = a * b * z ^ w := by ring
  have h4 : 2 * Q ^ w * b = 2 * (Q ^ w * b) := by ring
  linarith only [h1, h2, h3, h4]

theorem compNorm_pT_add_le {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm (Fin (p + p')))
    (B : Finset (Fin n)) (X Z : SecOp n q p p' α) :
    compNorm π B (pT (X + Z)) ≤ compNorm π B (pT X) + compNorm π B (pT Z) := by
  have e1 : pT (X + Z) = pT X + pT Z := map_add _ _ _
  have e : siteComp B (permR n q α π * pT (X + Z)) =
      siteComp B (permR n q α π * pT X) + siteComp B (permR n q α π * pT Z) := by
    rw [e1, Matrix.mul_add]
    exact map_add _ _ _
  show hsNorm (siteComp B (permR n q α π * pT (X + Z))) ≤ _
  rw [e]
  exact hsNorm_add_le _ _

end ThroughAux

open ThroughAux

/-- **Small components after a constant number of layers.** -/
theorem exists_compNorm_typ_le {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ z : ℝ, 0 < δ → δ ≤ δ₀ → 0 < z →
    ∃ (s n₀ : ℕ) (η c : ℝ), 0 < η ∧ 0 < c ∧ ∀ (n T : ℕ) (α : Type) [Fintype α] [DecidableEq α]
      (Y : SecOp n q (r + 1) (r' + 1) α), n₀ ≤ n → Even n → Y.PosSemidef → Typ (δ * n) Y → s ≤ T →
      (T : ℝ) ≤ Real.exp (c * n) → ∀ π : Equiv.Perm (Fin (r + 1 + (r' + 1))), IsThrough (r + 1) (r' + 1) π →
        ∀ B : Finset (Fin n), (B.card : ℝ) ≤ η * n →
          compNorm π B (pT (matchOut (r + 1) (r' + 1) α n T Y)) ≤ z ^ B.card * refNorm (pT Y) := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_isTrunc hq r r'
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_trunc_small hq r r'
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ z hδ hδ' hz => ?_⟩
  obtain ⟨n₁, hP⟩ := h1 δ hδ (hδ'.trans (min_le_left _ _))
  obtain ⟨c, n₂, hc, hsmall⟩ := h2 δ hδ (hδ'.trans (min_le_right _ _))
  have hq1 : 1 ≤ q := by omega
  obtain ⟨Q, hQd⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (r + 1 + (r' + 1)) := ⟨_, rfl⟩
  have hQ : 0 < Q := by
    rw [hQd]
    exact pow_pos (Nat.cast_pos.2 (by omega)) _
  have hκ : 0 < (z / (2 * Q)) ^ 2 := pow_pos (div_pos hz (mul_pos two_pos hQ)) 2
  obtain ⟨s, n₃, η₁, hη₁, htest⟩ := exists_testerBound hq r r' hδ hκ
  obtain ⟨η₂, n₄, hη₂, herr⟩ := exists_error_le hQ hz hc
  refine ⟨s, max (max n₁ n₂) (max n₃ n₄), min η₁ η₂, c, lt_min hη₁ hη₂, hc, ?_⟩
  intro n T α _ _ Y hn heven hY hT hsT hTexp π hπ B hB
  have hn₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn₃ : n₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₄ : n₄ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB1 : (B.card : ℝ) ≤ η₁ * n := hB.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0)
  have hB2 : (B.card : ℝ) ≤ η₂ * n := hB.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0)
  have hQw : (q : ℝ) ^ ((r + 1 + (r' + 1)) * B.card) = Q ^ B.card := by rw [hQd, pow_mul]
  rcases Nat.eq_zero_or_pos B.card with h0 | hw
  · have hBe : B = ∅ := Finset.card_eq_zero.1 h0
    have h := compNorm_through_empty_le hq1 hπ (posSemidef_matchOut (r + 1) (r' + 1) α T hY)
    rw [refNorm_pT_matchOut hq1] at h
    rw [hBe, Finset.card_empty, pow_zero, one_mul]
    exact h
  obtain ⟨T', hT'⟩ : ∃ T', T = T' + s := ⟨T - s, (Nat.sub_add_cancel hsT).symm⟩
  obtain ⟨W, hWd⟩ : ∃ W : SecOp n q (r + 1) (r' + 1) α, W = matchOut (r + 1) (r' + 1) α n T' Y := ⟨_, rfl⟩
  have hW : W.PosSemidef := by
    rw [hWd]
    exact posSemidef_matchOut (r + 1) (r' + 1) α T' hY
  have href : refNorm (pT W) = refNorm (pT Y) := by rw [hWd, refNorm_pT_matchOut hq1]
  obtain ⟨P, hPt⟩ := hP n hn₁
  have hT'e : (T' : ℝ) ≤ Real.exp (c * n) := by
    refine le_trans (Nat.cast_le.2 ?_) hTexp
    omega
  have hs1 : hsN (traceOut ((P ⊗ₖ (1 : Matrix α α ℂ)) * W)) ≤ Real.exp (-c * n) ^ 2 * hsN (traceOut W) := by
    have h := (hsmall n T' P α Y hn₂ heven hT'e hPt hY hT).2
    have e : hsN (traceOut W) = hsN (traceOut Y) := by
      rw [hsN_traceOut_eq_refNorm hq1, hsN_traceOut_eq_refNorm hq1, href]
    rw [e, hWd]
    exact h
  -- the two parts of the output
  have a1 := compNorm_through_truncErr_le hq1 (Real.exp_pos (-c * n)).le hPt hW hs1 hπ s B
  have a2 := compNorm_through_matchOut_le hq1 (pow_pos hκ B.card).le (htest n hn₃ heven B hB1) hπ
    (posSemidef_truncOut hPt hW) (typ_truncOut hPt W)
  have a3 := refNorm_pT_truncOut_le hq1 hPt hW
  rw [hQw, href] at a1
  rw [hQw] at a2
  rw [href] at a3
  have e0 : matchOut (r + 1) (r' + 1) α n s (W - truncOut P W) + matchOut (r + 1) (r' + 1) α n s (truncOut P W) =
      matchOut (r + 1) (r' + 1) α n s W :=
    (map_add (matchOut (r + 1) (r' + 1) α n s) (W - truncOut P W) (truncOut P W)).symm.trans
      (congrArg _ (sub_add_cancel W (truncOut P W)))
  have e1 : matchOut (r + 1) (r' + 1) α n T Y = matchOut (r + 1) (r' + 1) α n s (W - truncOut P W) +
      matchOut (r + 1) (r' + 1) α n s (truncOut P W) := by
    rw [e0, hWd, hT']
    exact matchOut_add (r + 1) (r' + 1) α T' s Y
  have a4 := compNorm_pT_add_le π B (matchOut (r + 1) (r' + 1) α n s (W - truncOut P W))
    (matchOut (r + 1) (r' + 1) α n s (truncOut P W))
  rw [← e1] at a4
  have hK : 0 ≤ refNorm (pT Y) := hsNorm_nonneg _
  have b1 := mul_le_mul_of_nonneg_right (herr n B.card hn₄ hB2) hK
  have b2 := mul_le_mul_of_nonneg_right (pow_mul_sqrt_le hQ hz hw) hK
  have b3 : Q ^ B.card * √(((z / (2 * Q)) ^ 2) ^ B.card) * refNorm (pT (truncOut P W)) ≤
      Q ^ B.card * √(((z / (2 * Q)) ^ 2) ^ B.card) * refNorm (pT Y) :=
    mul_le_mul_of_nonneg_left a3 (mul_nonneg (pow_nonneg hQ.le _) (Real.sqrt_nonneg _))
  linarith only [a1, a2, a4, b1, b2, b3]

/-- **The sum of the squares is bounded** after the burn-in. -/
theorem exists_sum_compNorm_le {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {ρ : ℝ} (hρ : 2 / ((q : ℝ) ^ 2 + 1) < ρ) (hρ1 : ρ < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ (n₀ : ℕ) (η c C D : ℝ), 0 < η ∧ 0 < c ∧ 0 ≤ D ∧
      ∀ (n a : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : SecOp n q (r + 1) (r' + 1) α), n₀ ≤ n → Even n →
        Y.PosSemidef → Typ (δ * n) Y → Real.log n / (2 * Real.log (1 / ρ)) + C ≤ a → (a : ℝ) ≤ Real.exp (c * n) →
        ∀ π : Equiv.Perm (Fin (r + 1 + (r' + 1))), IsThrough (r + 1) (r' + 1) π →
          ∀ S : Finset (Fin n), (S.card : ℝ) ≤ η * n →
            ∑ B ∈ S.powerset, compNorm π B (pT (matchOut (r + 1) (r' + 1) α n a Y)) ^ 2 ≤ D * refNorm (pT Y) ^ 2 := by
  have hr0 : 0 < ρ := lt_of_le_of_lt (by positivity) hρ
  obtain ⟨z₀, hz₀, hscalar⟩ := exists_scalar_bound hq hρ hρ1
  obtain ⟨δ₀, hδ₀, h1⟩ := exists_compNorm_typ_le hq r r'
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  obtain ⟨s, n₀, η₀, c, hη₀, hc, hsmall⟩ := h1 δ z₀ hδ hδ' hz₀
  obtain ⟨η, C₀, hη, -, hC₀, hsum⟩ := hscalar η₀ hη₀
  refine ⟨max n₀ 2, min η η₀, c, (s : ℝ), C₀, lt_min hη hη₀, hc, hC₀.le, ?_⟩
  intro n a α _ _ Y hn heven hY hT ha hac π hπ S hS
  have hn₀ : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hSη : (S.card : ℝ) ≤ η * n := hS.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0)
  have hSη₀ : (S.card : ℝ) ≤ η₀ * n := hS.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0)
  have hsa : s ≤ a := by
    have h1 := log_div_nonneg hr0 hρ1 n
    have h2 : (s : ℝ) ≤ a := by linarith only [h1, ha]
    exact_mod_cast h2
  obtain ⟨T, rfl⟩ : ∃ T, a = s + T := Nat.exists_eq_add_of_le hsa
  have hT1 : (n : ℝ) * ρ ^ (2 * T) ≤ 1 := by
    refine mul_pow_le_one_of_log_le hr0 hρ1 hn1 ?_
    rw [Nat.cast_add] at ha
    linarith only [ha]
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = refNorm (pT Y) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθd]
    exact hsNorm_nonneg _
  have hbd : ∀ (T' : ℕ) (B : Finset (Fin n)), ((s + T' : ℕ) : ℝ) ≤ Real.exp (c * n) → (B.card : ℝ) ≤ η₀ * n →
      compNorm π B (pT (matchOut (r + 1) (r' + 1) α n (s + T') Y)) ≤ z₀ ^ B.card * θ := by
    intro T' B hT' hB
    rw [hθd]
    exact hsmall n (s + T') α Y hn₀ heven hY hT (Nat.le_add_right s T') hT' π hπ B hB
  rw [← hθd]
  rcases hθ0.eq_or_lt with h0 | hpos
  · have h : ∀ B ∈ S.powerset, compNorm π B (pT (matchOut (r + 1) (r' + 1) α n (s + T) Y)) ^ 2 = 0 := by
      intro B hB
      have hB1 : (B.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.2 (Finset.card_le_card (Finset.mem_powerset.1 hB))
      have h1 := hbd T B hac (hB1.trans hSη₀)
      rw [← h0, mul_zero] at h1
      rw [le_antisymm h1 (burnIn_compNorm_nonneg π B _), zero_pow two_ne_zero]
    rw [Finset.sum_eq_zero h]
    exact mul_nonneg hC₀.le (sq_nonneg θ)
  -- the family of the scalar recursion, continued by `0` after `exp (c n)` layers
  obtain ⟨f, hf1, hf2⟩ : ∃ f : ℕ → Finset (Fin n) → ℝ,
      (∀ T' B, ((s + T' : ℕ) : ℝ) ≤ Real.exp (c * n) →
        f T' B = compNorm π B (pT (matchOut (r + 1) (r' + 1) α n (s + T') Y)) / θ) ∧
      ∀ T' B, ¬ ((s + T' : ℕ) : ℝ) ≤ Real.exp (c * n) → f T' B = 0 := by
    classical
    exact ⟨fun T' B => if ((s + T' : ℕ) : ℝ) ≤ Real.exp (c * n) then
      compNorm π B (pT (matchOut (r + 1) (r' + 1) α n (s + T') Y)) / θ else 0,
      fun T' B h => ite_eq_left h, fun T' B h => ite_eq_right h⟩
  have hf0 : ∀ T' B, 0 ≤ f T' B := by
    intro T' B
    by_cases h : ((s + T' : ℕ) : ℝ) ≤ Real.exp (c * n)
    · rw [hf1 T' B h]
      exact div_nonneg (burnIn_compNorm_nonneg π B _) hpos.le
    · exact (hf2 T' B h).ge
  have hfz : ∀ (T' : ℕ) (B : Finset (Fin n)), (B.card : ℝ) ≤ η₀ * n → f T' B ≤ z₀ ^ B.card := by
    intro T' B hB
    by_cases h : ((s + T' : ℕ) : ℝ) ≤ Real.exp (c * n)
    · rw [hf1 T' B h]
      exact (div_le_iff₀ hpos).2 (hbd T' B h hB)
    · rw [hf2 T' B h]
      exact pow_nonneg hz₀.le _
  have hrec : CompRecursion q n f := by
    intro T' B y ρ' hy hρ' h
    by_cases hcond : ((s + (T' + 1) : ℕ) : ℝ) ≤ Real.exp (c * n)
    · have hcond' : ((s + T' : ℕ) : ℝ) ≤ Real.exp (c * n) := by
        refine le_trans (Nat.cast_le.2 ?_) hcond
        omega
      have h1 : ∀ B' : Finset (Fin n), B'.card ≤ 2 * B.card →
          compNorm π B' (pT (matchOut (r + 1) (r' + 1) α n (s + T') Y)) ≤ (y ^ B'.card + ρ') * θ := by
        intro B' hB'
        have h2 := h B' hB'
        rw [hf1 T' B' hcond'] at h2
        exact (div_le_iff₀ hpos).1 h2
      have h2 := compNorm_layerAvg_le hq heven π B hy hρ' hpos.le h1
      have e : matchOut (r + 1) (r' + 1) α n (s + (T' + 1)) Y =
          layerAvg (r + 1) (r' + 1) α (matchOut (r + 1) (r' + 1) α n (s + T') Y) :=
        matchOut_succ (r + 1) (r' + 1) α (s + T') Y
      rw [hf1 (T' + 1) B hcond, div_le_iff₀ hpos, e, pT_layerAvg]
      exact h2
    · rw [hf2 (T' + 1) B hcond]
      have hu := (rateU_pos q).le
      have hr := (rateA_pos q).le
      have ho : 0 ≤ oneW q y := add_nonneg (mul_nonneg hu hy) (mul_nonneg hr (sq_nonneg y))
      have ht : 0 ≤ twoW q y := add_nonneg (mul_nonneg (mul_nonneg zero_le_two hr) hy) (sq_nonneg y)
      have h3 : 0 ≤ 1 + 2 * rateA q := add_nonneg zero_le_one (mul_nonneg zero_le_two hr)
      unfold StrongKDesign.permAvg
      refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun σ _ => ?_)
      exact add_nonneg (mul_nonneg (pow_nonneg ho _) (pow_nonneg ht _))
        (mul_nonneg hρ' (mul_nonneg (pow_nonneg (add_nonneg hu hr) _) (pow_nonneg h3 _)))
  have h := hsum n f hn2 heven hf0 hrec hfz T S hT1 hSη
  have e : ∑ B ∈ S.powerset, compNorm π B (pT (matchOut (r + 1) (r' + 1) α n (s + T) Y)) ^ 2 =
      (∑ B ∈ S.powerset, f T B ^ 2) * θ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hf1 T B hac, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')]
  rw [e]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg θ)

end StrongKDesign.MatchAdd

end
