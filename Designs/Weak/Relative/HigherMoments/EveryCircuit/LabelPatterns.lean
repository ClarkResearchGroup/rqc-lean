import RqcLean.Matrix.Projections.DeleteGates

/-!
# Patterns of labels for a chain of commuting measurements

Let `E i a ⪰ 0`, `a ∈ Option κ`, be operators with `∑ a, E i a = 1` for every position `i` of a chain, and let operators
at different positions commute. In a vector `x` they give a joint distribution of labels: the pattern `p` has the weight
`⟨x, ∏ i, E i (p i) x⟩`. The value `none` means that there is no label. A position `i` is a *break* if the labels at `i`
and `i + 1` are not the same or if there is no label.

If the mean number of breaks is at most `b`, then `‖x‖²` is bounded by the weights of single patterns. A pattern may
cost a factor `C` for every break, and the number of patterns does not enter, because every break is penalized by the
factor `exp (-lam)` with `exp lam ≥ C (|κ| + 1)`.

## Main definitions and results

* `patProd g E p`: the product `E 0 (p 0) ⋯ E (g - 1) (p (g - 1))`; `labelBreak`, `breaks p`: the number of breaks;
* `sum_patProd`, `sum_breaks_patProd`: the sum over all patterns, without and with the number of breaks;
* `sum_pow_breaks_le`: `∑ p, θ^(breaks p) ≤ M (1 + M θ)^g` with `M = |κ| + 1`;
* `sum_none_le`: the number of positions without a label is at most the number of breaks plus one;
* `patProd_mono`, `isStarProjection_patProd`: products of commuting operators;
* **`norm_sq_le_of_patterns`**: the bound for `‖x‖²`.
-/

open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

/-! ## Sums over patterns -/

section Sums

variable {β A : Type*}

/-- The product of the operators `E i (p i)` over the positions `i < g` of a chain. -/
def patProd [Monoid A] : (g : ℕ) → (ℕ → β → A) → (Fin g → β) → A
  | 0, _, _ => 1
  | g + 1, E, p => E 0 (p 0) * patProd g (fun i => E (i + 1)) fun i => p i.succ

theorem patProd_zero [Monoid A] (E : ℕ → β → A) (p : Fin 0 → β) : patProd 0 E p = 1 := rfl

theorem patProd_succ [Monoid A] (g : ℕ) (E : ℕ → β → A) (p : Fin (g + 1) → β) :
    patProd (g + 1) E p = E 0 (p 0) * patProd g (fun i => E (i + 1)) fun i => p i.succ := rfl

theorem patProd_cons [Monoid A] (g : ℕ) (E : ℕ → β → A) (a : β) (p : Fin g → β) :
    patProd (g + 1) E (Fin.cons a p) = E 0 a * patProd g (fun i => E (i + 1)) p := by
  rw [patProd_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem sum_fin_succ_fun [Fintype β] {M : Type*} [AddCommMonoid M] {g : ℕ} (f : (Fin (g + 1) → β) → M) :
    ∑ p, f p = ∑ a, ∑ p : Fin g → β, f (Fin.cons a p) :=
  ((Fin.consEquiv fun _ : Fin (g + 1) => β).sum_comp f).symm.trans
    (Fintype.sum_prod_type fun y : β × (Fin g → β) => f (Fin.cons y.1 y.2))

/-- The products over all patterns have the sum one. -/
theorem sum_patProd [Fintype β] [Ring A] : ∀ (g : ℕ) (E : ℕ → β → A), (∀ i, ∑ a, E i a = 1) →
    ∑ p : Fin g → β, patProd g E p = 1
  | 0, E, _ => by
    rw [Fintype.sum_unique]
    rfl
  | g + 1, E, h => by
    rw [sum_fin_succ_fun]
    simp only [patProd_cons, ← Finset.mul_sum, sum_patProd g (fun i => E (i + 1)) fun i => h (i + 1), mul_one]
    exact h 0

variable {κ : Type*} [DecidableEq κ]

/-- `0` if the two labels are the same and exist, and `1` otherwise. -/
def labelBreak (a b : Option κ) : ℕ := if a = b ∧ a ≠ none then 0 else 1

theorem labelBreak_none_left (b : Option κ) : labelBreak none b = 1 := by simp [labelBreak]

theorem labelBreak_some (s : κ) (b : Option κ) : labelBreak (some s) b = if some s = b then 0 else 1 := by
  simp [labelBreak]

/-- The number of breaks of a pattern. -/
def breaks {g : ℕ} (p : Fin (g + 1) → Option κ) : ℕ := ∑ i : Fin g, labelBreak (p i.castSucc) (p i.succ)

theorem breaks_one (p : Fin (0 + 1) → Option κ) : breaks p = 0 := rfl

theorem breaks_cons {g : ℕ} (a : Option κ) (p : Fin (g + 1) → Option κ) :
    breaks (Fin.cons a p : Fin (g + 1 + 1) → Option κ) = labelBreak a (p 0) + breaks p := by
  unfold breaks
  rw [Fin.sum_univ_succ]
  congr 1

/-- The number of positions without a label. -/
theorem sum_none_le {g : ℕ} (p : Fin (g + 1) → Option κ) :
    ∑ i, (if p i = none then 1 else 0) ≤ breaks p + 1 := by
  rw [Fin.sum_univ_castSucc]
  refine Nat.add_le_add (Finset.sum_le_sum fun i _ => ?_) (by split_ifs <;> omega)
  split_ifs with h
  · rw [h, labelBreak_none_left]
  · exact Nat.zero_le _

variable [Fintype κ]

/-- The sum over all patterns with the number of breaks. -/
theorem sum_breaks_patProd [Ring A] : ∀ (g : ℕ) (E : ℕ → Option κ → A), (∀ i, ∑ a, E i a = 1) →
    ∑ p : Fin (g + 1) → Option κ, breaks p • patProd (g + 1) E p =
      ∑ i ∈ Finset.range g, ∑ a, ∑ b, labelBreak a b • (E i a * E (i + 1) b)
  | 0, E, _ => by
    rw [Finset.range_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [breaks_one, zero_smul]
  | g + 1, E, h => by
    rw [sum_fin_succ_fun, Finset.sum_range_succ', ← sum_breaks_patProd g (fun i => E (i + 1)) fun i => h (i + 1)]
    have h1 : ∀ (a : Option κ) (p : Fin (g + 1) → Option κ),
        breaks (Fin.cons a p : Fin (g + 1 + 1) → Option κ) • patProd (g + 1 + 1) E (Fin.cons a p) =
          breaks p • (E 0 a * patProd (g + 1) (fun i => E (i + 1)) p) +
            labelBreak a (p 0) • (E 0 a * patProd (g + 1) (fun i => E (i + 1)) p) := fun a p => by
      rw [breaks_cons, patProd_cons, add_smul, add_comm]
    simp only [h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.smul_sum, ← Finset.sum_mul, h 0, one_mul]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_fin_succ_fun]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [patProd_cons, Fin.cons_zero]
      rw [← Finset.smul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_patProd g _ fun i => h (i + 1 + 1), mul_one]

/-- One pair of neighbouring positions: the operator of a break. -/
theorem sum_labelBreak_mul [Ring A] {F G : Option κ → A} (hF : ∑ a, F a = 1) (hG : ∑ a, G a = 1) :
    ∑ a, ∑ b, labelBreak a b • (F a * G b) = 1 - ∑ s : κ, F (some s) * G (some s) := by
  rw [eq_sub_iff_add_eq]
  have h1 : ∑ b, labelBreak none b • (F none * G b) = F none := by
    simp only [labelBreak_none_left, one_smul]
    rw [← Finset.mul_sum, hG, mul_one]
  have h2 : ∀ s : κ, ∑ b, labelBreak (some s) b • (F (some s) * G b) + F (some s) * G (some s) = F (some s) :=
      fun s => by
    have h3 : F (some s) * G (some s) = ∑ b, if some s = b then F (some s) * G b else 0 := by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rw [h3, ← Finset.sum_add_distrib]
    have h4 : ∀ b, (labelBreak (some s) b • (F (some s) * G b) + if some s = b then F (some s) * G b else 0) =
        F (some s) * G b := fun b => by
      rw [labelBreak_some]
      split_ifs
      · rw [zero_smul, zero_add]
      · rw [one_smul, add_zero]
    simp only [h4]
    rw [← Finset.mul_sum, hG, mul_one]
  rw [Fintype.sum_option, h1, add_assoc, ← Finset.sum_add_distrib]
  simp only [h2]
  rw [← hF, Fintype.sum_option]

/-- **The number of patterns**, where every break counts with a factor `θ`. -/
theorem sum_pow_breaks_le {θ M : ℝ} (hθ : 0 ≤ θ) (hM : M = Fintype.card (Option κ)) (g : ℕ) :
    ∑ p : Fin (g + 1) → Option κ, θ ^ breaks p ≤ M * (1 + M * θ) ^ g := by
  have hM0 : 0 ≤ M := by rw [hM]; exact Nat.cast_nonneg _
  induction g with
  | zero =>
    refine le_of_eq ?_
    simp only [breaks_one, pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hM, Fintype.card_fun,
      Fintype.card_fin, zero_add, pow_one]
  | succ g ih =>
    rw [sum_fin_succ_fun, Finset.sum_comm]
    have h1 : ∀ b : Option κ, ∑ a, θ ^ labelBreak a b ≤ 1 + M * θ := fun b => by
      have h2 : ∀ a : Option κ, θ ^ labelBreak a b ≤ (if a = b then 1 else 0) + θ := fun a => by
        unfold labelBreak
        split_ifs with h3 h4 h4
        · rw [pow_zero]
          linarith only [hθ]
        · exact absurd h3.1 h4
        · rw [pow_one]
          linarith only [hθ]
        · rw [pow_one, zero_add]
      refine (Finset.sum_le_sum fun a _ => h2 a).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hM]
    calc ∑ p : Fin (g + 1) → Option κ, ∑ a, θ ^ breaks (Fin.cons a p : Fin (g + 1 + 1) → Option κ) ≤
          ∑ p : Fin (g + 1) → Option κ, (1 + M * θ) * θ ^ breaks p := by
            refine Finset.sum_le_sum fun p _ => ?_
            simp only [breaks_cons, pow_add]
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (h1 _) (pow_nonneg hθ _)
      _ = (1 + M * θ) * ∑ p : Fin (g + 1) → Option κ, θ ^ breaks p := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + M * θ) * (M * (1 + M * θ) ^ g) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = M * (1 + M * θ) ^ (g + 1) := by ring

end Sums

/-! ## Commuting operators -/

section Operators

variable {β H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem commute_patProd {A : Type*} [Monoid A] {T : A} : ∀ (g : ℕ) (E : ℕ → β → A) (p : Fin g → β),
    (∀ i a, Commute T (E i a)) → Commute T (patProd g E p)
  | 0, _, _, _ => Commute.one_right T
  | g + 1, E, _, h => (h 0 _).mul_right (commute_patProd g (fun i => E (i + 1)) _ fun i a => h (i + 1) a)

/-- **Products of commuting operators are monotone.** -/
theorem patProd_mono : ∀ (g : ℕ) (E F : ℕ → β → (H →L[ℂ] H)) (p : Fin g → β), (∀ i a, 0 ≤ E i a) →
    (∀ i a, E i a ≤ F i a) → (∀ i j, i ≠ j → ∀ a b, Commute (E i a) (E j b)) →
    (∀ i j, i ≠ j → ∀ a b, Commute (E i a) (F j b)) → (∀ i j, i ≠ j → ∀ a b, Commute (F i a) (F j b)) →
    0 ≤ patProd g E p ∧ patProd g E p ≤ patProd g F p
  | 0, _, _, _, _, _, _, _, _ => ⟨zero_le_one, le_rfl⟩
  | g + 1, E, F, p, h0, hEF, hE, hM, hF => by
    have hs : ∀ i j : ℕ, i ≠ j → i + 1 ≠ j + 1 := fun i j h h' => h (Nat.succ_injective h')
    have h0' : ∀ i : ℕ, 0 ≠ i + 1 := fun i => (Nat.succ_ne_zero i).symm
    obtain ⟨h1, h2⟩ := patProd_mono g (fun i => E (i + 1)) (fun i => F (i + 1)) (fun i => p i.succ)
      (fun i => h0 (i + 1)) (fun i => hEF (i + 1)) (fun i j h => hE _ _ (hs i j h)) (fun i j h => hM _ _ (hs i j h))
      fun i j h => hF _ _ (hs i j h)
    rw [patProd_succ, patProd_succ]
    obtain ⟨c, hc⟩ : ∃ c, c = patProd g (fun i => E (i + 1)) fun i => p i.succ := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = patProd g (fun i => F (i + 1)) fun i => p i.succ := ⟨_, rfl⟩
    have c1 : Commute (E 0 (p 0)) c := by
      rw [hc]
      exact commute_patProd _ _ _ fun i a => hE _ _ (h0' i) _ _
    have c2 : Commute (E 0 (p 0)) d := by
      rw [hd]
      exact commute_patProd _ _ _ fun i a => hM _ _ (h0' i) _ _
    have c3 : Commute (F 0 (p 0)) d := by
      rw [hd]
      exact commute_patProd _ _ _ fun i a => hF _ _ (h0' i) _ _
    rw [← hc, ← hd] at h2 ⊢
    rw [← hc] at h1
    refine ⟨Commute.mul_nonneg (h0 _ _) h1 c1, sub_nonneg.1 ?_⟩
    have h3 : F 0 (p 0) * d - E 0 (p 0) * c = (F 0 (p 0) - E 0 (p 0)) * d + E 0 (p 0) * (d - c) := by
      rw [sub_mul, mul_sub]
      abel
    rw [h3]
    exact add_nonneg (Commute.mul_nonneg (sub_nonneg.2 (hEF _ _)) (h1.trans h2) (c3.sub_left c2))
      (Commute.mul_nonneg (h0 _ _) (sub_nonneg.2 h2) (c2.sub_right c1))

/-- A product of commuting orthogonal projections is an orthogonal projection. -/
theorem isStarProjection_patProd : ∀ (g : ℕ) (F : ℕ → β → (H →L[ℂ] H)) (p : Fin g → β),
    (∀ i a, IsStarProjection (F i a)) → (∀ i j, i ≠ j → ∀ a b, Commute (F i a) (F j b)) →
    IsStarProjection (patProd g F p)
  | 0, _, _, _, _ => IsStarProjection.one _
  | g + 1, F, _, h, hF => (h 0 _).mul (isStarProjection_patProd g (fun i => F (i + 1)) _ (fun i => h (i + 1))
      fun _ _ hij => hF _ _ fun h' => hij (Nat.succ_injective h'))
      (commute_patProd _ _ _ fun _ _ => hF _ _ (Nat.succ_ne_zero _).symm _ _)

variable {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- The quadratic form of an operator at `x`, as an additive map. -/
def formAt (x : H) : (H →L[ℂ] H) →+ ℝ where
  toFun T := (⟪x, T x⟫_ℂ).re
  map_zero' := by rw [_root_.zero_apply, inner_zero_right, Complex.zero_re]
  map_add' S T := by rw [_root_.add_apply, inner_add_right, Complex.add_re]

omit [CompleteSpace H] in
theorem formAt_apply (x : H) (T : H →L[ℂ] H) : formAt x T = (⟪x, T x⟫_ℂ).re := rfl

omit [CompleteSpace H] in
theorem formAt_one (x : H) : formAt x 1 = ‖x‖ ^ 2 := by
  have h : (1 : H →L[ℂ] H) x = x := rfl
  rw [formAt_apply, h, inner_self_eq_norm_sq_to_K]
  norm_cast

omit [CompleteSpace H] in
theorem formAt_nonneg (x : H) {T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ formAt x T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.1 hT).re_inner_nonneg_right x

/-- **The norm is bounded by the weights of single patterns.** Let the mean number of breaks be at most `b`, and let the
weight of a pattern be at most `S C^(breaks)`. Then `‖x‖² ≤ exp (lam b) S M 2^g` for `exp lam ≥ C M`, where `M` is the
number of values of a label, `none` included. -/
theorem norm_sq_le_of_patterns {E : ℕ → Option κ → (H →L[ℂ] H)} (hpos : ∀ i a, 0 ≤ E i a)
    (hsum : ∀ i, ∑ a, E i a = 1) (hcomm : ∀ i j, i ≠ j → ∀ a b, Commute (E i a) (E j b)) (x : H) {g : ℕ}
    {b lam S C M : ℝ} (hM : M = Fintype.card (Option κ)) (hlam : 0 ≤ lam) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hbreak : ∑ i ∈ Finset.range g, (‖x‖ ^ 2 - ∑ s : κ, formAt x (E i (some s) * E (i + 1) (some s))) ≤ b * ‖x‖ ^ 2)
    (hpat : ∀ p : Fin (g + 1) → Option κ, formAt x (patProd (g + 1) E p) ≤ S * C ^ breaks p)
    (hCM : C * M ≤ Real.exp lam) : ‖x‖ ^ 2 ≤ Real.exp (lam * b) * (S * (M * 2 ^ g)) := by
  have hM0 : 0 ≤ M := by rw [hM]; exact Nat.cast_nonneg _
  obtain ⟨w, hw⟩ : ∃ w : (Fin (g + 1) → Option κ) → ℝ, w = fun p => formAt x (patProd (g + 1) E p) := ⟨_, rfl⟩
  have hw0 : ∀ p, 0 ≤ w p := fun p => by
    rw [hw]
    exact formAt_nonneg x (patProd_mono (g + 1) E E p hpos (fun _ _ => le_rfl) hcomm hcomm hcomm).1
  have hw1 : ∑ p, w p = ‖x‖ ^ 2 := by
    rw [hw, ← map_sum, sum_patProd _ _ hsum, formAt_one]
  have hw2 : ∑ p, (breaks p : ℝ) * w p ≤ b * ‖x‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) hbreak
    have h1 : ∀ p : Fin (g + 1) → Option κ, (breaks p : ℝ) * w p = formAt x (breaks p • patProd (g + 1) E p) :=
      fun p => by rw [map_nsmul, nsmul_eq_mul, hw]
    simp only [h1]
    rw [← map_sum, sum_breaks_patProd g E hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_labelBreak_mul (hsum i) (hsum (i + 1)), map_sub, formAt_one, map_sum]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.exp (-lam) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact Real.exp_pos _
  have hθk : ∀ k : ℕ, θ ^ k = Real.exp (-(lam * k)) := fun k => by
    rw [hθ, ← Real.exp_nat_mul]
    congr 1
    ring
  -- the lower bound, by the tangent of the exponential function
  have hlow : Real.exp (-(lam * b)) * ‖x‖ ^ 2 ≤ ∑ p, θ ^ breaks p * w p := by
    have h1 : ∀ p : Fin (g + 1) → Option κ, Real.exp (-(lam * b)) * ((1 + lam * b) * w p - lam * (breaks p * w p)) ≤
        θ ^ breaks p * w p := fun p => by
      have h2 := Real.add_one_le_exp (lam * b - lam * breaks p)
      have h3 : θ ^ breaks p = Real.exp (-(lam * b)) * Real.exp (lam * b - lam * breaks p) := by
        rw [hθk, ← Real.exp_add]
        congr 1
        ring
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (hw0 p)) (Real.exp_pos (-(lam * b))).le
      rw [h3, mul_assoc]
      refine le_trans (le_of_eq ?_) h4
      ring
    refine le_trans ?_ (Finset.sum_le_sum fun p _ => h1 p)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h5 := mul_le_mul_of_nonneg_left hw2 hlam
    linarith only [h5]
  -- the upper bound, by the weights of the patterns
  have hup : ∑ p, θ ^ breaks p * w p ≤ S * (M * 2 ^ g) := by
    have h1 : ∀ p : Fin (g + 1) → Option κ, θ ^ breaks p * w p ≤ S * (θ * C) ^ breaks p := fun p => by
      have h2 : w p ≤ S * C ^ breaks p := by
        rw [hw]
        exact hpat p
      refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg hθ0.le _)).trans (le_of_eq ?_)
      rw [mul_pow]
      ring
    refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_pow_breaks_le (mul_nonneg hθ0.le hC) hM g).trans ?_) hS
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ g) hM0
    have h3 : θ * Real.exp lam = 1 := by rw [hθ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h4 := mul_le_mul_of_nonneg_left hCM hθ0.le
    rw [h3] at h4
    linarith only [h4]
  have h1 := mul_le_mul_of_nonneg_left (hlow.trans hup) (Real.exp_pos (lam * b)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1

end Operators

end StrongKDesign

end
