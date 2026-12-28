import Mathlib

/-!
# Sums over the colourings of a path

A list of units is coloured with two colours. Each unit `R` has real parameters `t R` and `z R` with square one, and
`Q R`. To a coloured list belong

* `runTerms t Q L`: the two terms of the first run of equal colour, times the values (first term minus second term) of
  all later runs. The first term of a run is `∏ t` for the colour `true` and `1` for `false`; the second one is `∏ Q`
  for `true` and `∏ Q t` for `false`.
* `signTerms Q z L`: two numbers whose sum is the coefficient of the colouring. The units that are joined by colour
  changes form a cluster `C`, and the coefficient is the product of `z R` over the units with colour `true` and of
  `(1 - ∏_{R ∈ C} (-z R Q R)) ∏_{R ∈ C} (1 + z R Q R)⁻¹` over the clusters.
* `numCuts L`: the number of colour changes.

Main results.

* `sum_colourings`: the sum of coefficient times value over all colourings of a nonempty list `U` is
  `(1 - (∏ z Q)²) ∏ (1 + z t)/(1 + z Q)`. The proof is an induction along the list with eight partial sums, which
  satisfy the three linear relations `PathRel`.
* `signTerms_bound`: a coefficient is at most `K ^ numCuts L`.
* `run_const`, `sign_const`: the values at the two constant colourings.
-/

noncomputable section

namespace BlockEquilibration.Collision.PathExp

variable {ι : Type*}

/-! ## Definitions -/

/-- The contribution of a unit to the first term of its run. -/
def mainT (t : ι → ℝ) (c : Bool) (R : ι) : ℝ := if c = true then t R else 1

/-- The contribution of a unit to the second term of its run. -/
def otherT (t Q : ι → ℝ) (c : Bool) (R : ι) : ℝ := if c = true then Q R else Q R * t R

/-- The sign of a unit: `z R` for the colour `true`, `1` for `false`. -/
def colSign (z : ι → ℝ) (c : Bool) (R : ι) : ℝ := if c = true then z R else 1

theorem mainT_true (t : ι → ℝ) (R : ι) : mainT t true R = t R := ite_eq_left rfl

theorem mainT_false (t : ι → ℝ) (R : ι) : mainT t false R = 1 := ite_eq_right Bool.false_ne_true

theorem otherT_true (t Q : ι → ℝ) (R : ι) : otherT t Q true R = Q R := ite_eq_left rfl

theorem otherT_false (t Q : ι → ℝ) (R : ι) : otherT t Q false R = Q R * t R := ite_eq_right Bool.false_ne_true

theorem colSign_true (z : ι → ℝ) (R : ι) : colSign z true R = z R := ite_eq_left rfl

theorem colSign_false (z : ι → ℝ) (R : ι) : colSign z false R = 1 := ite_eq_right Bool.false_ne_true

theorem abs_colSign {z : ι → ℝ} (hz : ∀ R, |z R| = 1) (c : Bool) (R : ι) : |colSign z c R| = 1 := by
  cases c
  · rw [colSign_false, abs_one]
  · rw [colSign_true, hz R]

/-- The two terms of the first run, times the values of the later runs. -/
def runTerms (t Q : ι → ℝ) : List (Bool × ι) → ℝ × ℝ
  | [] => (1, 0)
  | [p] => (mainT t p.1 p.2, otherT t Q p.1 p.2)
  | p :: p' :: L =>
    if p.1 = p'.1 then
      (mainT t p.1 p.2 * (runTerms t Q (p' :: L)).1, otherT t Q p.1 p.2 * (runTerms t Q (p' :: L)).2)
    else
      (mainT t p.1 p.2 * ((runTerms t Q (p' :: L)).1 - (runTerms t Q (p' :: L)).2),
        otherT t Q p.1 p.2 * ((runTerms t Q (p' :: L)).1 - (runTerms t Q (p' :: L)).2))

/-- The two terms of the first cluster, times the signs and the factors of the later clusters. -/
def signTerms (Q z : ι → ℝ) : List (Bool × ι) → ℝ × ℝ
  | [] => (1, 0)
  | [p] => (colSign z p.1 p.2 * (1 + z p.2 * Q p.2)⁻¹,
      colSign z p.1 p.2 * (z p.2 * Q p.2 * (1 + z p.2 * Q p.2)⁻¹))
  | p :: p' :: L =>
    if p.1 = p'.1 then
      (colSign z p.1 p.2 * (1 + z p.2 * Q p.2)⁻¹ *
          ((signTerms Q z (p' :: L)).1 + (signTerms Q z (p' :: L)).2),
        colSign z p.1 p.2 * (z p.2 * Q p.2 * (1 + z p.2 * Q p.2)⁻¹) *
          ((signTerms Q z (p' :: L)).1 + (signTerms Q z (p' :: L)).2))
    else
      (colSign z p.1 p.2 * (1 + z p.2 * Q p.2)⁻¹ * (signTerms Q z (p' :: L)).1,
        -(colSign z p.1 p.2 * (z p.2 * Q p.2 * (1 + z p.2 * Q p.2)⁻¹) * (signTerms Q z (p' :: L)).2))

/-- The number of colour changes. -/
def numCuts : List (Bool × ι) → ℕ
  | [] => 0
  | [_] => 0
  | p :: p' :: L => (if p.1 = p'.1 then 0 else 1) + numCuts (p' :: L)

theorem runTerms_same (t Q : ι → ℝ) (p p' : Bool × ι) (L : List (Bool × ι)) (h : p.1 = p'.1) :
    runTerms t Q (p :: p' :: L) =
      (mainT t p.1 p.2 * (runTerms t Q (p' :: L)).1, otherT t Q p.1 p.2 * (runTerms t Q (p' :: L)).2) := by
  rw [runTerms]
  exact ite_eq_left h

theorem runTerms_ne (t Q : ι → ℝ) (p p' : Bool × ι) (L : List (Bool × ι)) (h : p.1 ≠ p'.1) :
    runTerms t Q (p :: p' :: L) =
      (mainT t p.1 p.2 * ((runTerms t Q (p' :: L)).1 - (runTerms t Q (p' :: L)).2),
        otherT t Q p.1 p.2 * ((runTerms t Q (p' :: L)).1 - (runTerms t Q (p' :: L)).2)) := by
  rw [runTerms]
  exact ite_eq_right h

theorem signTerms_same (Q z : ι → ℝ) (p p' : Bool × ι) (L : List (Bool × ι)) (h : p.1 = p'.1) :
    signTerms Q z (p :: p' :: L) =
      (colSign z p.1 p.2 * (1 + z p.2 * Q p.2)⁻¹ *
          ((signTerms Q z (p' :: L)).1 + (signTerms Q z (p' :: L)).2),
        colSign z p.1 p.2 * (z p.2 * Q p.2 * (1 + z p.2 * Q p.2)⁻¹) *
          ((signTerms Q z (p' :: L)).1 + (signTerms Q z (p' :: L)).2)) := by
  rw [signTerms]
  exact ite_eq_left h

theorem signTerms_ne (Q z : ι → ℝ) (p p' : Bool × ι) (L : List (Bool × ι)) (h : p.1 ≠ p'.1) :
    signTerms Q z (p :: p' :: L) =
      (colSign z p.1 p.2 * (1 + z p.2 * Q p.2)⁻¹ * (signTerms Q z (p' :: L)).1,
        -(colSign z p.1 p.2 * (z p.2 * Q p.2 * (1 + z p.2 * Q p.2)⁻¹) * (signTerms Q z (p' :: L)).2)) := by
  rw [signTerms]
  exact ite_eq_right h

theorem numCuts_same (p p' : Bool × ι) (L : List (Bool × ι)) (h : p.1 = p'.1) :
    numCuts (p :: p' :: L) = numCuts (p' :: L) := by
  have h1 : numCuts (p :: p' :: L) = (if p.1 = p'.1 then 0 else 1) + numCuts (p' :: L) := by rw [numCuts]
  rw [h1, ite_eq_left h, zero_add]

theorem numCuts_ne (p p' : Bool × ι) (L : List (Bool × ι)) (h : p.1 ≠ p'.1) :
    numCuts (p :: p' :: L) = 1 + numCuts (p' :: L) := by
  have h1 : numCuts (p :: p' :: L) = (if p.1 = p'.1 then 0 else 1) + numCuts (p' :: L) := by rw [numCuts]
  rw [h1, ite_eq_right h]

/-! ## The bound on a coefficient -/

theorem abs_three_le {s d W D k : ℝ} (hs : |s| = 1) (hd : |d| ≤ D) (hW : |W| ≤ k) : |s * d * W| ≤ D * k := by
  rw [abs_mul, abs_mul, hs, one_mul]
  exact mul_le_mul hd hW (abs_nonneg _) ((abs_nonneg _).trans hd)

theorem inv_add_mul_inv {a : ℝ} (h : 1 + a ≠ 0) : (1 + a)⁻¹ + a * (1 + a)⁻¹ = 1 := by
  have h1 : (1 + a) * (1 + a)⁻¹ = 1 := mul_inv_cancel₀ h
  linear_combination h1

theorem same_bounds {s d e W D E k : ℝ} (hs : |s| = 1) (hd : |d| ≤ D) (he : |e| ≤ E) (hde : d + e = 1)
    (hW : |W| ≤ k) :
    |s * d * W + s * e * W| ≤ k ∧ |s * d * W| ≤ k * D ∧ |s * e * W| ≤ k * E := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : s * d * W + s * e * W = s * W := by linear_combination (s * W) * hde
    rw [h1, abs_mul, hs, one_mul]
    exact hW
  · rw [mul_comm k D]
    exact abs_three_le hs hd hW
  · rw [mul_comm k E]
    exact abs_three_le hs he hW

theorem ne_bounds {s d e w₁ w₂ D E K k : ℝ} (hs : |s| = 1) (hd : |d| ≤ D) (he : |e| ≤ E) (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hED : E ≤ D) (hK : D ^ 2 + E ^ 2 = K) (hk : 0 ≤ k) (h₁ : |w₁| ≤ k * D) (h₂ : |w₂| ≤ k * E) :
    |s * d * w₁ + -(s * e * w₂)| ≤ K * k ∧ |s * d * w₁| ≤ K * k * D ∧ |-(s * e * w₂)| ≤ K * k * E := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hDK : D ≤ K := by
    have h1 : 0 ≤ D * (D - 1) := mul_nonneg hD0 (sub_nonneg.2 hD)
    have h2 : 0 ≤ E ^ 2 := sq_nonneg E
    rw [← hK]
    linarith only [h1, h2, show D * (D - 1) = D ^ 2 - D by ring]
  have A : |s * d * w₁| ≤ D * (k * D) := abs_three_le hs hd h₁
  have B : |-(s * e * w₂)| ≤ E * (k * E) := by
    rw [abs_neg]
    exact abs_three_le hs he h₂
  refine ⟨?_, ?_, ?_⟩
  · calc |s * d * w₁ + -(s * e * w₂)| ≤ |s * d * w₁| + |-(s * e * w₂)| := abs_add_le _ _
      _ ≤ D * (k * D) + E * (k * E) := add_le_add A B
      _ = K * k := by
        rw [← hK]
        ring
  · calc |s * d * w₁| ≤ D * (k * D) := A
      _ ≤ K * (k * D) := mul_le_mul_of_nonneg_right hDK (mul_nonneg hk hD0)
      _ = K * k * D := by ring
  · calc |-(s * e * w₂)| ≤ E * (k * E) := B
      _ ≤ K * (k * E) := mul_le_mul_of_nonneg_right (hED.trans hDK) (mul_nonneg hk hE)
      _ = K * k * E := by ring

/-- The conditions on a unit in the bound of the coefficients. -/
def UnitOk (Q z : ι → ℝ) (D E : ℝ) (R : ι) : Prop :=
  1 + z R * Q R ≠ 0 ∧ |(1 + z R * Q R)⁻¹| ≤ D ∧ |z R * Q R * (1 + z R * Q R)⁻¹| ≤ E

/-- The coefficient of a colouring is at most `K ^ numCuts`, `K = D² + E²`. -/
theorem signTerms_bound {Q z : ι → ℝ} {D E K : ℝ} (hz : ∀ R, |z R| = 1) (hD : 1 ≤ D) (hE : 0 ≤ E) (hED : E ≤ D)
    (hK : D ^ 2 + E ^ 2 = K) (L : List (Bool × ι)) :
    ∀ p : Bool × ι, (∀ r ∈ p :: L, UnitOk Q z D E r.2) →
      |(signTerms Q z (p :: L)).1 + (signTerms Q z (p :: L)).2| ≤ K ^ numCuts (p :: L) ∧
        |(signTerms Q z (p :: L)).1| ≤ K ^ numCuts (p :: L) * D ∧
        |(signTerms Q z (p :: L)).2| ≤ K ^ numCuts (p :: L) * E := by
  have hK0 : 0 ≤ K := by
    rw [← hK]
    exact add_nonneg (sq_nonneg D) (sq_nonneg E)
  induction L with
  | nil =>
    intro p h
    obtain ⟨h0, hd, he⟩ := h p (List.mem_cons.2 (Or.inl rfl))
    have e1 : (signTerms Q z [p]).1 = colSign z p.1 p.2 * (1 + z p.2 * Q p.2)⁻¹ * 1 := (mul_one _).symm
    have e2 : (signTerms Q z [p]).2 = colSign z p.1 p.2 * (z p.2 * Q p.2 * (1 + z p.2 * Q p.2)⁻¹) * 1 :=
      (mul_one _).symm
    have e3 : K ^ numCuts [p] = 1 := pow_zero K
    rw [e1, e2, e3]
    exact same_bounds (abs_colSign hz p.1 p.2) hd he (inv_add_mul_inv h0) (le_of_eq abs_one)
  | cons p' L ih =>
    intro p h
    obtain ⟨h0, hd, he⟩ := h p (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨i1, i2, i3⟩ := ih p' fun r hr => h r (List.mem_cons.2 (Or.inr hr))
    by_cases hc : p.1 = p'.1
    · rw [signTerms_same Q z p p' L hc, numCuts_same p p' L hc]
      exact same_bounds (abs_colSign hz p.1 p.2) hd he (inv_add_mul_inv h0) i1
    · have e3 : K ^ (1 + numCuts (p' :: L)) = K * K ^ numCuts (p' :: L) := by rw [pow_add, pow_one]
      rw [signTerms_ne Q z p p' L hc, numCuts_ne p p' L hc, e3]
      exact ne_bounds (abs_colSign hz p.1 p.2) hd he hD hE hED hK (pow_nonneg hK0 _) i2 i3

/-! ## Sums over the colourings -/

/-- The sum of `F` over all colourings of the list `U`. -/
def colSum : List ι → (List (Bool × ι) → ℝ) → ℝ
  | [], F => F []
  | R :: U, F => colSum U (fun L => F ((true, R) :: L)) + colSum U (fun L => F ((false, R) :: L))

theorem colSum_nil (F : List (Bool × ι) → ℝ) : colSum [] F = F [] := rfl

theorem colSum_cons (R : ι) (U : List ι) (F : List (Bool × ι) → ℝ) :
    colSum (R :: U) F = colSum U (fun L => F ((true, R) :: L)) + colSum U (fun L => F ((false, R) :: L)) := rfl

theorem colSum_linear (U : List ι) (F G : List (Bool × ι) → ℝ) (k α β : ℝ) :
    colSum U (fun L => k * (α * F L + β * G L)) = k * (α * colSum U F + β * colSum U G) := by
  induction U generalizing F G with
  | nil => rfl
  | cons R U ih =>
    have h1 := ih (fun L => F ((true, R) :: L)) (fun L => G ((true, R) :: L))
    have h2 := ih (fun L => F ((false, R) :: L)) (fun L => G ((false, R) :: L))
    calc colSum (R :: U) (fun L => k * (α * F L + β * G L))
        = colSum U (fun L => k * (α * F ((true, R) :: L) + β * G ((true, R) :: L))) +
            colSum U (fun L => k * (α * F ((false, R) :: L) + β * G ((false, R) :: L))) :=
          colSum_cons R U (fun L => k * (α * F L + β * G L))
      _ = k * (α * colSum U (fun L => F ((true, R) :: L)) + β * colSum U (fun L => G ((true, R) :: L))) +
            k * (α * colSum U (fun L => F ((false, R) :: L)) + β * colSum U (fun L => G ((false, R) :: L))) :=
          congrArg₂ (· + ·) h1 h2
      _ = k * (α * colSum (R :: U) F + β * colSum (R :: U) G) := by
          rw [colSum_cons R U F, colSum_cons R U G]
          ring

theorem colSum_four (U : List ι) (F₁ F₂ F₃ F₄ : List (Bool × ι) → ℝ) :
    colSum U (fun L => F₁ L + F₂ L - F₃ L - F₄ L) = colSum U F₁ + colSum U F₂ - colSum U F₃ - colSum U F₄ := by
  induction U generalizing F₁ F₂ F₃ F₄ with
  | nil => rfl
  | cons R U ih =>
    have h1 := ih (fun L => F₁ ((true, R) :: L)) (fun L => F₂ ((true, R) :: L)) (fun L => F₃ ((true, R) :: L))
      (fun L => F₄ ((true, R) :: L))
    have h2 := ih (fun L => F₁ ((false, R) :: L)) (fun L => F₂ ((false, R) :: L)) (fun L => F₃ ((false, R) :: L))
      (fun L => F₄ ((false, R) :: L))
    have e : colSum (R :: U) (fun L => F₁ L + F₂ L - F₃ L - F₄ L) =
        colSum U (fun L => F₁ ((true, R) :: L) + F₂ ((true, R) :: L) - F₃ ((true, R) :: L) - F₄ ((true, R) :: L)) +
        colSum U (fun L => F₁ ((false, R) :: L) + F₂ ((false, R) :: L) - F₃ ((false, R) :: L) -
          F₄ ((false, R) :: L)) := colSum_cons R U (fun L => F₁ L + F₂ L - F₃ L - F₄ L)
    have e1 := colSum_cons R U F₁
    have e2 := colSum_cons R U F₂
    have e3 := colSum_cons R U F₃
    have e4 := colSum_cons R U F₄
    linear_combination e + h1 + h2 - e1 - e2 + e3 + e4

/-- One step of the sum, with separate formulas for equal and for different colours of the first two units. -/
theorem colSum_step (U : List ι) (R' : ι) (F : List (Bool × ι) → ℝ) (c : Bool) (k α β γ δ : ℝ)
    (G₁ G₂ G₃ G₄ : List (Bool × ι) → ℝ)
    (h1 : ∀ L, F ((c, R') :: L) = k * (α * G₁ ((c, R') :: L) + β * G₂ ((c, R') :: L)))
    (h2 : ∀ L, F ((!c, R') :: L) = k * (γ * G₃ ((!c, R') :: L) + δ * G₄ ((!c, R') :: L))) :
    colSum (R' :: U) F =
      k * (α * colSum U (fun L => G₁ ((c, R') :: L)) + β * colSum U (fun L => G₂ ((c, R') :: L)) +
        (γ * colSum U (fun L => G₃ ((!c, R') :: L)) + δ * colSum U (fun L => G₄ ((!c, R') :: L)))) := by
  have e0 : colSum (R' :: U) F =
      colSum U (fun L => F ((c, R') :: L)) + colSum U (fun L => F ((!c, R') :: L)) := by
    cases c
    · exact (colSum_cons R' U F).trans (add_comm _ _)
    · exact colSum_cons R' U F
  have e1 : colSum U (fun L => F ((c, R') :: L)) =
      k * (α * colSum U (fun L => G₁ ((c, R') :: L)) + β * colSum U (fun L => G₂ ((c, R') :: L))) := by
    calc colSum U (fun L => F ((c, R') :: L))
        = colSum U (fun L => k * (α * G₁ ((c, R') :: L) + β * G₂ ((c, R') :: L))) :=
          congrArg (colSum U) (funext h1)
      _ = _ := colSum_linear U (fun L => G₁ ((c, R') :: L)) (fun L => G₂ ((c, R') :: L)) k α β
  have e2 : colSum U (fun L => F ((!c, R') :: L)) =
      k * (γ * colSum U (fun L => G₃ ((!c, R') :: L)) + δ * colSum U (fun L => G₄ ((!c, R') :: L))) := by
    calc colSum U (fun L => F ((!c, R') :: L))
        = colSum U (fun L => k * (γ * G₃ ((!c, R') :: L) + δ * G₄ ((!c, R') :: L))) :=
          congrArg (colSum U) (funext h2)
      _ = _ := colSum_linear U (fun L => G₃ ((!c, R') :: L)) (fun L => G₄ ((!c, R') :: L)) k γ δ
  rw [e0, e1, e2]
  ring

/-! ## The eight partial sums -/

/-- First run term times first cluster term. -/
def pM0 (t Q z : ι → ℝ) (L : List (Bool × ι)) : ℝ := (runTerms t Q L).1 * (signTerms Q z L).1

/-- First run term times second cluster term. -/
def pM1 (t Q z : ι → ℝ) (L : List (Bool × ι)) : ℝ := (runTerms t Q L).1 * (signTerms Q z L).2

/-- Second run term times first cluster term. -/
def pN0 (t Q z : ι → ℝ) (L : List (Bool × ι)) : ℝ := (runTerms t Q L).2 * (signTerms Q z L).1

/-- Second run term times second cluster term. -/
def pN1 (t Q z : ι → ℝ) (L : List (Bool × ι)) : ℝ := (runTerms t Q L).2 * (signTerms Q z L).2

/-- The sum of `F` over the colourings of `R :: U` that give `R` the colour `c`. -/
def st (F : List (Bool × ι) → ℝ) (c : Bool) (R : ι) (U : List ι) : ℝ := colSum U fun L => F ((c, R) :: L)

theorem ne_not_self (c : Bool) : c ≠ !c := by cases c <;> decide

section Steps

variable (t Q z : ι → ℝ) (c c' : Bool) (R R' : ι) (L : List (Bool × ι))

theorem run1_same : (runTerms t Q ((c, R) :: (c, R') :: L)).1 =
    mainT t c R * (runTerms t Q ((c, R') :: L)).1 :=
  congrArg Prod.fst (runTerms_same t Q (c, R) (c, R') L rfl)

theorem run2_same : (runTerms t Q ((c, R) :: (c, R') :: L)).2 =
    otherT t Q c R * (runTerms t Q ((c, R') :: L)).2 :=
  congrArg Prod.snd (runTerms_same t Q (c, R) (c, R') L rfl)

theorem run1_ne (h : c ≠ c') : (runTerms t Q ((c, R) :: (c', R') :: L)).1 =
    mainT t c R * ((runTerms t Q ((c', R') :: L)).1 - (runTerms t Q ((c', R') :: L)).2) :=
  congrArg Prod.fst (runTerms_ne t Q (c, R) (c', R') L h)

theorem run2_ne (h : c ≠ c') : (runTerms t Q ((c, R) :: (c', R') :: L)).2 =
    otherT t Q c R * ((runTerms t Q ((c', R') :: L)).1 - (runTerms t Q ((c', R') :: L)).2) :=
  congrArg Prod.snd (runTerms_ne t Q (c, R) (c', R') L h)

theorem sg1_same : (signTerms Q z ((c, R) :: (c, R') :: L)).1 =
    colSign z c R * (1 + z R * Q R)⁻¹ *
      ((signTerms Q z ((c, R') :: L)).1 + (signTerms Q z ((c, R') :: L)).2) :=
  congrArg Prod.fst (signTerms_same Q z (c, R) (c, R') L rfl)

theorem sg2_same : (signTerms Q z ((c, R) :: (c, R') :: L)).2 =
    colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹) *
      ((signTerms Q z ((c, R') :: L)).1 + (signTerms Q z ((c, R') :: L)).2) :=
  congrArg Prod.snd (signTerms_same Q z (c, R) (c, R') L rfl)

theorem sg1_ne (h : c ≠ c') : (signTerms Q z ((c, R) :: (c', R') :: L)).1 =
    colSign z c R * (1 + z R * Q R)⁻¹ * (signTerms Q z ((c', R') :: L)).1 :=
  congrArg Prod.fst (signTerms_ne Q z (c, R) (c', R') L h)

theorem sg2_ne (h : c ≠ c') : (signTerms Q z ((c, R) :: (c', R') :: L)).2 =
    -(colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹) * (signTerms Q z ((c', R') :: L)).2) :=
  congrArg Prod.snd (signTerms_ne Q z (c, R) (c', R') L h)

theorem pM0_same : pM0 t Q z ((c, R) :: (c, R') :: L) =
    mainT t c R * colSign z c R * (1 + z R * Q R)⁻¹ *
      (1 * pM0 t Q z ((c, R') :: L) + 1 * pM1 t Q z ((c, R') :: L)) := by
  unfold pM0 pM1
  rw [run1_same, sg1_same]
  ring

theorem pM0_ne (h : c ≠ c') : pM0 t Q z ((c, R) :: (c', R') :: L) =
    mainT t c R * colSign z c R * (1 + z R * Q R)⁻¹ *
      (1 * pM0 t Q z ((c', R') :: L) + (-1) * pN0 t Q z ((c', R') :: L)) := by
  unfold pM0 pN0
  rw [run1_ne t Q c c' R R' L h, sg1_ne Q z c c' R R' L h]
  ring

theorem pM1_same : pM1 t Q z ((c, R) :: (c, R') :: L) =
    mainT t c R * colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹) *
      (1 * pM0 t Q z ((c, R') :: L) + 1 * pM1 t Q z ((c, R') :: L)) := by
  unfold pM0 pM1
  rw [run1_same, sg2_same]
  ring

theorem pM1_ne (h : c ≠ c') : pM1 t Q z ((c, R) :: (c', R') :: L) =
    mainT t c R * colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹) *
      ((-1) * pM1 t Q z ((c', R') :: L) + 1 * pN1 t Q z ((c', R') :: L)) := by
  unfold pM1 pN1
  rw [run1_ne t Q c c' R R' L h, sg2_ne Q z c c' R R' L h]
  ring

theorem pN0_same : pN0 t Q z ((c, R) :: (c, R') :: L) =
    otherT t Q c R * colSign z c R * (1 + z R * Q R)⁻¹ *
      (1 * pN0 t Q z ((c, R') :: L) + 1 * pN1 t Q z ((c, R') :: L)) := by
  unfold pN0 pN1
  rw [run2_same, sg1_same]
  ring

theorem pN0_ne (h : c ≠ c') : pN0 t Q z ((c, R) :: (c', R') :: L) =
    otherT t Q c R * colSign z c R * (1 + z R * Q R)⁻¹ *
      (1 * pM0 t Q z ((c', R') :: L) + (-1) * pN0 t Q z ((c', R') :: L)) := by
  unfold pM0 pN0
  rw [run2_ne t Q c c' R R' L h, sg1_ne Q z c c' R R' L h]
  ring

theorem pN1_same : pN1 t Q z ((c, R) :: (c, R') :: L) =
    otherT t Q c R * colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹) *
      (1 * pN0 t Q z ((c, R') :: L) + 1 * pN1 t Q z ((c, R') :: L)) := by
  unfold pN0 pN1
  rw [run2_same, sg2_same]
  ring

theorem pN1_ne (h : c ≠ c') : pN1 t Q z ((c, R) :: (c', R') :: L) =
    otherT t Q c R * colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹) *
      ((-1) * pM1 t Q z ((c', R') :: L) + 1 * pN1 t Q z ((c', R') :: L)) := by
  unfold pM1 pN1
  rw [run2_ne t Q c c' R R' L h, sg2_ne Q z c c' R R' L h]
  ring

variable (U : List ι)

theorem st_pM0 : st (pM0 t Q z) c R (R' :: U) =
    mainT t c R * colSign z c R * (1 + z R * Q R)⁻¹ *
      (1 * st (pM0 t Q z) c R' U + 1 * st (pM1 t Q z) c R' U +
        (1 * st (pM0 t Q z) (!c) R' U + (-1) * st (pN0 t Q z) (!c) R' U)) :=
  colSum_step U R' (fun L => pM0 t Q z ((c, R) :: L)) c (mainT t c R * colSign z c R * (1 + z R * Q R)⁻¹)
    1 1 1 (-1) (pM0 t Q z) (pM1 t Q z) (pM0 t Q z) (pN0 t Q z)
    (fun L => pM0_same t Q z c R R' L) (fun L => pM0_ne t Q z c (!c) R R' L (ne_not_self c))

theorem st_pM1 : st (pM1 t Q z) c R (R' :: U) =
    mainT t c R * colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹) *
      (1 * st (pM0 t Q z) c R' U + 1 * st (pM1 t Q z) c R' U +
        ((-1) * st (pM1 t Q z) (!c) R' U + 1 * st (pN1 t Q z) (!c) R' U)) :=
  colSum_step U R' (fun L => pM1 t Q z ((c, R) :: L)) c
    (mainT t c R * colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹))
    1 1 (-1) 1 (pM0 t Q z) (pM1 t Q z) (pM1 t Q z) (pN1 t Q z)
    (fun L => pM1_same t Q z c R R' L) (fun L => pM1_ne t Q z c (!c) R R' L (ne_not_self c))

theorem st_pN0 : st (pN0 t Q z) c R (R' :: U) =
    otherT t Q c R * colSign z c R * (1 + z R * Q R)⁻¹ *
      (1 * st (pN0 t Q z) c R' U + 1 * st (pN1 t Q z) c R' U +
        (1 * st (pM0 t Q z) (!c) R' U + (-1) * st (pN0 t Q z) (!c) R' U)) :=
  colSum_step U R' (fun L => pN0 t Q z ((c, R) :: L)) c (otherT t Q c R * colSign z c R * (1 + z R * Q R)⁻¹)
    1 1 1 (-1) (pN0 t Q z) (pN1 t Q z) (pM0 t Q z) (pN0 t Q z)
    (fun L => pN0_same t Q z c R R' L) (fun L => pN0_ne t Q z c (!c) R R' L (ne_not_self c))

theorem st_pN1 : st (pN1 t Q z) c R (R' :: U) =
    otherT t Q c R * colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹) *
      (1 * st (pN0 t Q z) c R' U + 1 * st (pN1 t Q z) c R' U +
        ((-1) * st (pM1 t Q z) (!c) R' U + 1 * st (pN1 t Q z) (!c) R' U)) :=
  colSum_step U R' (fun L => pN1 t Q z ((c, R) :: L)) c
    (otherT t Q c R * colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹))
    1 1 (-1) 1 (pN0 t Q z) (pN1 t Q z) (pM1 t Q z) (pN1 t Q z)
    (fun L => pN1_same t Q z c R R' L) (fun L => pN1_ne t Q z c (!c) R R' L (ne_not_self c))

end Steps

/-! ## The linear relations between the partial sums -/

/-- The three relations. `im0` is the partial sum with first colour `true` (`i`; `false` is `o`), first run term (`m`;
the second one is `n`) and first cluster term (`0`; the second one is `1`). -/
structure PathRel (y P im0 im1 in0 in1 om0 om1 on0 on1 : ℝ) : Prop where
  rel₀ : om1 + on0 - im1 - in0 = 0
  rel₁ : om0 + im0 + in1 + on1 = (1 + y ^ 2) * P
  rel₂ : om1 + im1 - in0 - on0 - 2 * (in1 + on1) = -(2 * y ^ 2 * P)

/-- The relations for a single unit. -/
theorem PathRel.base (x a d : ℝ) :
    PathRel a ((1 + x) * d) (x * d) (x * (a * d)) (a * d) (a * (a * d)) d (a * d) (a * x * d) (a * x * (a * d)) := by
  constructor
  · ring
  · ring
  · ring

/-- The relations are preserved when a unit is added in front. -/
theorem PathRel.step {y P im0 im1 in0 in1 om0 om1 on0 on1 : ℝ} (h : PathRel y P im0 im1 in0 in1 om0 om1 on0 on1)
    (x a d : ℝ) (hx : x = 1 ∨ x = -1) :
    PathRel (a * y) ((1 + x) * d * P)
      (x * d * (im0 + im1 + (om0 - on0))) (x * (a * d) * (im0 + im1 + (on1 - om1)))
      (a * d * (in0 + in1 + (om0 - on0))) (a * (a * d) * (in0 + in1 + (on1 - om1)))
      (d * (om0 + om1 + (im0 - in0))) (a * d * (om0 + om1 + (in1 - im1)))
      (a * x * d * (on0 + on1 + (im0 - in0))) (a * x * (a * d) * (on0 + on1 + (in1 - im1))) := by
  have r0 := h.rel₀
  have r1 := h.rel₁
  have r2 := h.rel₂
  rcases hx with rfl | rfl
  · constructor
    · linear_combination (2 * a * d) * r0
    · linear_combination (2 * d) * r1 + (d * (1 - a ^ 2)) * r2
    · linear_combination (2 * a ^ 2 * d) * r2
  · constructor
    · ring
    · linear_combination (d * (1 - a ^ 2)) * r0
    · linear_combination (d * (2 * a ^ 2 + 2 * a)) * r0

/-- `∏ z Q`. -/
def yProd (Q z : ι → ℝ) (U : List ι) : ℝ := (U.map fun R => z R * Q R).prod

/-- `∏ (1 + z t)/(1 + z Q)`. -/
def pProd (t Q z : ι → ℝ) (U : List ι) : ℝ := (U.map fun R => (1 + z R * t R) * (1 + z R * Q R)⁻¹).prod

theorem yProd_cons (Q z : ι → ℝ) (R : ι) (U : List ι) : yProd Q z (R :: U) = z R * Q R * yProd Q z U := by
  unfold yProd
  rw [List.map_cons, List.prod_cons]

theorem pProd_cons (t Q z : ι → ℝ) (R : ι) (U : List ι) :
    pProd t Q z (R :: U) = (1 + z R * t R) * (1 + z R * Q R)⁻¹ * pProd t Q z U := by
  unfold pProd
  rw [List.map_cons, List.prod_cons]

theorem yProd_nil (Q z : ι → ℝ) : yProd Q z [] = 1 := by
  unfold yProd
  rw [List.map_nil, List.prod_nil]

theorem pProd_nil (t Q z : ι → ℝ) : pProd t Q z [] = 1 := by
  unfold pProd
  rw [List.map_nil, List.prod_nil]

theorem inv_states (t Q z : ι → ℝ) (hz : ∀ R, z R * z R = 1) (hx : ∀ R, z R * t R = 1 ∨ z R * t R = -1)
    (U : List ι) : ∀ R : ι,
      PathRel (yProd Q z (R :: U)) (pProd t Q z (R :: U))
        (st (pM0 t Q z) true R U) (st (pM1 t Q z) true R U) (st (pN0 t Q z) true R U) (st (pN1 t Q z) true R U)
        (st (pM0 t Q z) false R U) (st (pM1 t Q z) false R U) (st (pN0 t Q z) false R U)
        (st (pN1 t Q z) false R U) := by
  induction U with
  | nil =>
    intro R
    have hax : z R * Q R * (z R * t R) = Q R * t R := by linear_combination (Q R * t R) * hz R
    have h := PathRel.base (z R * t R) (z R * Q R) (1 + z R * Q R)⁻¹
    have ey : yProd Q z [R] = z R * Q R := by rw [yProd_cons, yProd_nil, mul_one]
    have ep : pProd t Q z [R] = (1 + z R * t R) * (1 + z R * Q R)⁻¹ := by rw [pProd_cons, pProd_nil, mul_one]
    have f1 : ∀ c, st (pM0 t Q z) c R [] = mainT t c R * (colSign z c R * (1 + z R * Q R)⁻¹) := fun _ => rfl
    have f2 : ∀ c, st (pM1 t Q z) c R [] =
        mainT t c R * (colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹)) := fun _ => rfl
    have f3 : ∀ c, st (pN0 t Q z) c R [] = otherT t Q c R * (colSign z c R * (1 + z R * Q R)⁻¹) := fun _ => rfl
    have f4 : ∀ c, st (pN1 t Q z) c R [] =
        otherT t Q c R * (colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹)) := fun _ => rfl
    have e1 : st (pM0 t Q z) true R [] = z R * t R * (1 + z R * Q R)⁻¹ := by
      rw [f1, mainT_true, colSign_true]
      ring
    have e2 : st (pM1 t Q z) true R [] = z R * t R * (z R * Q R * (1 + z R * Q R)⁻¹) := by
      rw [f2, mainT_true, colSign_true]
      ring
    have e3 : st (pN0 t Q z) true R [] = z R * Q R * (1 + z R * Q R)⁻¹ := by
      rw [f3, otherT_true, colSign_true]
      ring
    have e4 : st (pN1 t Q z) true R [] = z R * Q R * (z R * Q R * (1 + z R * Q R)⁻¹) := by
      rw [f4, otherT_true, colSign_true]
      ring
    have e5 : st (pM0 t Q z) false R [] = (1 + z R * Q R)⁻¹ := by
      rw [f1, mainT_false, colSign_false, one_mul, one_mul]
    have e6 : st (pM1 t Q z) false R [] = z R * Q R * (1 + z R * Q R)⁻¹ := by
      rw [f2, mainT_false, colSign_false, one_mul, one_mul]
    have e7 : st (pN0 t Q z) false R [] = z R * Q R * (z R * t R) * (1 + z R * Q R)⁻¹ := by
      rw [f3, otherT_false, colSign_false, one_mul, hax]
    have e8 : st (pN1 t Q z) false R [] =
        z R * Q R * (z R * t R) * (z R * Q R * (1 + z R * Q R)⁻¹) := by
      rw [f4, otherT_false, colSign_false, one_mul, hax]
    rw [ey, ep, e1, e2, e3, e4, e5, e6, e7, e8]
    exact h
  | cons R' U ih =>
    intro R
    have hax : z R * Q R * (z R * t R) = Q R * t R := by linear_combination (Q R * t R) * hz R
    have h := (ih R').step (z R * t R) (z R * Q R) (1 + z R * Q R)⁻¹ (hx R)
    have ey : yProd Q z (R :: R' :: U) = z R * Q R * yProd Q z (R' :: U) := yProd_cons Q z R (R' :: U)
    have ep : pProd t Q z (R :: R' :: U) = (1 + z R * t R) * (1 + z R * Q R)⁻¹ * pProd t Q z (R' :: U) :=
      pProd_cons t Q z R (R' :: U)
    have e1 : st (pM0 t Q z) true R (R' :: U) = z R * t R * (1 + z R * Q R)⁻¹ *
        (st (pM0 t Q z) true R' U + st (pM1 t Q z) true R' U +
          (st (pM0 t Q z) false R' U - st (pN0 t Q z) false R' U)) := by
      rw [st_pM0, mainT_true, colSign_true, Bool.not_true]
      ring
    have e2 : st (pM1 t Q z) true R (R' :: U) = z R * t R * (z R * Q R * (1 + z R * Q R)⁻¹) *
        (st (pM0 t Q z) true R' U + st (pM1 t Q z) true R' U +
          (st (pN1 t Q z) false R' U - st (pM1 t Q z) false R' U)) := by
      rw [st_pM1, mainT_true, colSign_true, Bool.not_true]
      ring
    have e3 : st (pN0 t Q z) true R (R' :: U) = z R * Q R * (1 + z R * Q R)⁻¹ *
        (st (pN0 t Q z) true R' U + st (pN1 t Q z) true R' U +
          (st (pM0 t Q z) false R' U - st (pN0 t Q z) false R' U)) := by
      rw [st_pN0, otherT_true, colSign_true, Bool.not_true]
      ring
    have e4 : st (pN1 t Q z) true R (R' :: U) = z R * Q R * (z R * Q R * (1 + z R * Q R)⁻¹) *
        (st (pN0 t Q z) true R' U + st (pN1 t Q z) true R' U +
          (st (pN1 t Q z) false R' U - st (pM1 t Q z) false R' U)) := by
      rw [st_pN1, otherT_true, colSign_true, Bool.not_true]
      ring
    have e5 : st (pM0 t Q z) false R (R' :: U) = (1 + z R * Q R)⁻¹ *
        (st (pM0 t Q z) false R' U + st (pM1 t Q z) false R' U +
          (st (pM0 t Q z) true R' U - st (pN0 t Q z) true R' U)) := by
      rw [st_pM0, mainT_false, colSign_false, Bool.not_false]
      ring
    have e6 : st (pM1 t Q z) false R (R' :: U) = z R * Q R * (1 + z R * Q R)⁻¹ *
        (st (pM0 t Q z) false R' U + st (pM1 t Q z) false R' U +
          (st (pN1 t Q z) true R' U - st (pM1 t Q z) true R' U)) := by
      rw [st_pM1, mainT_false, colSign_false, Bool.not_false]
      ring
    have e7 : st (pN0 t Q z) false R (R' :: U) = z R * Q R * (z R * t R) * (1 + z R * Q R)⁻¹ *
        (st (pN0 t Q z) false R' U + st (pN1 t Q z) false R' U +
          (st (pM0 t Q z) true R' U - st (pN0 t Q z) true R' U)) := by
      rw [st_pN0, otherT_false, colSign_false, Bool.not_false, hax]
      ring
    have e8 : st (pN1 t Q z) false R (R' :: U) =
        z R * Q R * (z R * t R) * (z R * Q R * (1 + z R * Q R)⁻¹) *
        (st (pN0 t Q z) false R' U + st (pN1 t Q z) false R' U +
          (st (pN1 t Q z) true R' U - st (pM1 t Q z) true R' U)) := by
      rw [st_pN1, otherT_false, colSign_false, Bool.not_false, hax]
      ring
    rw [ey, ep, e1, e2, e3, e4, e5, e6, e7, e8]
    exact h

/-- Coefficient times value, summed over all colourings. -/
theorem sum_colourings (t Q z : ι → ℝ) (hz : ∀ R, z R * z R = 1) (hx : ∀ R, z R * t R = 1 ∨ z R * t R = -1)
    (R : ι) (U : List ι) :
    colSum (R :: U) (fun L => ((signTerms Q z L).1 + (signTerms Q z L).2) *
        ((runTerms t Q L).1 - (runTerms t Q L).2)) =
      (1 - yProd Q z (R :: U) ^ 2) * pProd t Q z (R :: U) := by
  have h := inv_states t Q z hz hx U R
  have r1 := h.rel₁
  have r2 := h.rel₂
  have hpt : (fun L => ((signTerms Q z L).1 + (signTerms Q z L).2) *
      ((runTerms t Q L).1 - (runTerms t Q L).2)) =
      fun L => pM0 t Q z L + pM1 t Q z L - pN0 t Q z L - pN1 t Q z L := by
    funext L
    unfold pM0 pM1 pN0 pN1
    ring
  have key : ∀ c, colSum U (fun L => pM0 t Q z ((c, R) :: L) + pM1 t Q z ((c, R) :: L) -
      pN0 t Q z ((c, R) :: L) - pN1 t Q z ((c, R) :: L)) =
      st (pM0 t Q z) c R U + st (pM1 t Q z) c R U - st (pN0 t Q z) c R U - st (pN1 t Q z) c R U := fun c =>
    colSum_four U (fun L => pM0 t Q z ((c, R) :: L)) (fun L => pM1 t Q z ((c, R) :: L))
      (fun L => pN0 t Q z ((c, R) :: L)) (fun L => pN1 t Q z ((c, R) :: L))
  rw [hpt]
  refine (colSum_cons R U _).trans ((congrArg₂ (· + ·) (key true) (key false)).trans ?_)
  show st (pM0 t Q z) true R U + st (pM1 t Q z) true R U - st (pN0 t Q z) true R U - st (pN1 t Q z) true R U +
    (st (pM0 t Q z) false R U + st (pM1 t Q z) false R U - st (pN0 t Q z) false R U -
      st (pN1 t Q z) false R U) = _
  linear_combination r1 + r2

/-! ## The constant colourings -/

theorem run_const (t Q : ι → ℝ) (c : Bool) (U : List ι) : ∀ R : ι,
    (runTerms t Q ((c, R) :: U.map fun S => (c, S))).1 = ((R :: U).map (mainT t c)).prod ∧
      (runTerms t Q ((c, R) :: U.map fun S => (c, S))).2 = ((R :: U).map (otherT t Q c)).prod := by
  induction U with
  | nil =>
    intro R
    constructor
    · show mainT t c R = (([R] : List ι).map (mainT t c)).prod
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    · show otherT t Q c R = (([R] : List ι).map (otherT t Q c)).prod
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  | cons R' U ih =>
    intro R
    obtain ⟨h1, h2⟩ := ih R'
    constructor
    · calc (runTerms t Q ((c, R) :: (R' :: U).map fun S => (c, S))).1
          = mainT t c R * (runTerms t Q ((c, R') :: U.map fun S => (c, S))).1 :=
            run1_same t Q c R R' (U.map fun S => (c, S))
        _ = mainT t c R * ((R' :: U).map (mainT t c)).prod := by rw [h1]
        _ = ((R :: R' :: U).map (mainT t c)).prod := by
            rw [List.map_cons (l := R' :: U), List.prod_cons]
    · calc (runTerms t Q ((c, R) :: (R' :: U).map fun S => (c, S))).2
          = otherT t Q c R * (runTerms t Q ((c, R') :: U.map fun S => (c, S))).2 :=
            run2_same t Q c R R' (U.map fun S => (c, S))
        _ = otherT t Q c R * ((R' :: U).map (otherT t Q c)).prod := by rw [h2]
        _ = ((R :: R' :: U).map (otherT t Q c)).prod := by
            rw [List.map_cons (l := R' :: U), List.prod_cons]

theorem sign_const (Q z : ι → ℝ) (c : Bool) (U : List ι) : ∀ R : ι, (∀ S ∈ R :: U, 1 + z S * Q S ≠ 0) →
    (signTerms Q z ((c, R) :: U.map fun S => (c, S))).1 + (signTerms Q z ((c, R) :: U.map fun S => (c, S))).2 =
      ((R :: U).map (colSign z c)).prod := by
  induction U with
  | nil =>
    intro R h
    have h0 := inv_add_mul_inv (h R (List.mem_cons.2 (Or.inl rfl)))
    show colSign z c R * (1 + z R * Q R)⁻¹ + colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹) =
      (([R] : List ι).map (colSign z c)).prod
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    linear_combination (colSign z c R) * h0
  | cons R' U ih =>
    intro R h
    have h0 := inv_add_mul_inv (h R (List.mem_cons.2 (Or.inl rfl)))
    have h1 := ih R' fun S hS => h S (List.mem_cons.2 (Or.inr hS))
    have e1 := sg1_same Q z c R R' (U.map fun S => (c, S))
    have e2 := sg2_same Q z c R R' (U.map fun S => (c, S))
    have e3 : ((R :: R' :: U).map (colSign z c)).prod = colSign z c R * ((R' :: U).map (colSign z c)).prod := by
      rw [List.map_cons (l := R' :: U), List.prod_cons]
    rw [e3, ← h1]
    refine (congrArg₂ (· + ·) e1 e2).trans ?_
    show colSign z c R * (1 + z R * Q R)⁻¹ * ((signTerms Q z ((c, R') :: U.map fun S => (c, S))).1 +
        (signTerms Q z ((c, R') :: U.map fun S => (c, S))).2) +
      colSign z c R * (z R * Q R * (1 + z R * Q R)⁻¹) * ((signTerms Q z ((c, R') :: U.map fun S => (c, S))).1 +
        (signTerms Q z ((c, R') :: U.map fun S => (c, S))).2) = _
    linear_combination (colSign z c R * ((signTerms Q z ((c, R') :: U.map fun S => (c, S))).1 +
      (signTerms Q z ((c, R') :: U.map fun S => (c, S))).2)) * h0

end BlockEquilibration.Collision.PathExp

end
