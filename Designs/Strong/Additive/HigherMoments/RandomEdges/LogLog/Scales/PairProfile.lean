import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.OneStep

/-!
# Bell weights after a wait: iteration of the one-step operator on set functions

`Qe G lam E` is the averaged one-step operator on functions of sets of sites
(`Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/OneStep.lean`). Here `P s` is a sequence of set
functions with `P (s + 1) A ≤ Qe G lam E (P s) A` for nonempty `A`; in the application `P s A` is the Bell weight of `A`
after `s` gates, scaled by `q^|A|`.

## Main results

* `Qe_mono`, `Qe_add`, `Qe_sub`, `Qe_const_mul`, `Qe_sum`: `Qe` is monotone and linear in the function.
* `abel_nonneg`: `0 ≤ a 0 + ∑_{j < J} e j (a (j + 1) − a j)` for `a ≥ 0` and `1 ≥ e 0 ≥ e 1 ≥ … ≥ 0`.
* `geom_bound`: a bound `C₀ b^|A|` at time `0` persists, if `(lam / 2) (b + 1 / b) ≤ 1`.
* `profile_le`: for an increasing family
  `w 0 ≤ … ≤ w J` of supersolutions, the increment `w (j + 1) − w j` decays like `(1 − g κ j / E)^s`, provided that
  `|∂A| ≥ κ j` for every small set `A` on which the increment does not vanish.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### `Qe` is monotone and linear in the function -/

theorem Qe_mono {lam E : ℝ} (hlam : 0 ≤ lam) (hE : 0 < E) {A : Finset V} (hEA : ((bd G A).card : ℝ) ≤ E)
    {f g : Finset V → ℝ} (h : ∀ B, f B ≤ g B) : Qe G lam E f A ≤ Qe G lam E g A := by
  have h1 : 0 ≤ 1 - ((bd G A).card : ℝ) / E := sub_nonneg.mpr ((div_le_one hE).mpr hEA)
  exact add_le_add (mul_le_mul_of_nonneg_left (h A) h1)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => add_le_add (h _) (h _)) (by positivity))

theorem Qe_add (lam E : ℝ) (f g : Finset V → ℝ) (A : Finset V) :
    Qe G lam E (fun B => f B + g B) A = Qe G lam E f A + Qe G lam E g A := by
  simp only [Qe, sum_add_distrib]
  ring

theorem Qe_const_mul (lam E c : ℝ) (f : Finset V → ℝ) (A : Finset V) :
    Qe G lam E (fun B => c * f B) A = c * Qe G lam E f A := by
  simp only [Qe, ← mul_add, ← mul_sum]
  ring

theorem Qe_sub (lam E : ℝ) (f g : Finset V → ℝ) (A : Finset V) :
    Qe G lam E (fun B => f B - g B) A = Qe G lam E f A - Qe G lam E g A := by
  simp only [Qe, sum_add_distrib, sum_sub_distrib]
  ring

theorem Qe_sum {ι : Type*} (s : Finset ι) (lam E : ℝ) (f : ι → Finset V → ℝ) (A : Finset V) :
    Qe G lam E (fun B => ∑ i ∈ s, f i B) A = ∑ i ∈ s, Qe G lam E (f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Qe]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [Qe_add, ih]

/-! ### Geometric bounds -/

/-- `Qe` on the function `b^|A|`. -/
theorem Qe_pow_card (lam E : ℝ) {b : ℝ} (hb : b ≠ 0) (A : Finset V) :
    Qe G lam E (fun B => b ^ B.card) A =
      (1 - (1 - lam / 2 * (b + 1 / b)) * (bd G A).card / E) * b ^ A.card := by
  have h : ∀ p ∈ bd G A, b ^ (A.erase p.1).card + b ^ (insert p.2 A).card = (b + 1 / b) * b ^ A.card := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := mem_bd.mp hp
    rw [card_insert_of_notMem h2, ← card_erase_add_one h1, pow_succ, pow_succ]
    field_simp
    ring
  rw [Qe, sum_congr rfl h, sum_const, nsmul_eq_mul]
  ring

/-- A geometric bound at time `0` persists. -/
theorem geom_bound {lam E b C₀ : ℝ} {P : ℕ → Finset V → ℝ} (hlam : 0 ≤ lam) (hE : 0 < E)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hb : 1 ≤ b) (he : lam / 2 * (b + 1 / b) ≤ 1)
    (h0 : ∀ A, P 0 A ≤ C₀ * b ^ A.card) (hC : 0 ≤ C₀) (hemp : ∀ s, P s ∅ ≤ C₀)
    (hP : ∀ s (A : Finset V), A.Nonempty → P (s + 1) A ≤ Qe G lam E (P s) A) :
    ∀ s A, P s A ≤ C₀ * b ^ A.card := by
  intro s
  induction s with
  | zero => exact h0
  | succ s ih =>
    intro A
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simpa using hemp (s + 1)
    refine ((hP s A hA).trans (Qe_mono G hlam hE (hEb A) ih)).trans ?_
    rw [Qe_const_mul, Qe_pow_card G lam E (by linarith) A]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) ?_) hC
    have : 0 ≤ (1 - lam / 2 * (b + 1 / b)) * (bd G A).card / E :=
      div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hE.le
    linarith

/-! ### The profile -/

/-- Abel summation with nonincreasing coefficients in `[0, 1]`. -/
theorem abel_nonneg {a e : ℕ → ℝ} {J : ℕ} (ha : ∀ j ≤ J, 0 ≤ a j) (he0 : ∀ j, 0 ≤ e j) (he1 : e 0 ≤ 1)
    (he : Antitone e) : 0 ≤ a 0 + ∑ j ∈ range J, e j * (a (j + 1) - a j) := by
  have key : ∀ m ≤ J, e m * a m ≤ a 0 + ∑ j ∈ range m, e j * (a (j + 1) - a j) := by
    intro m
    induction m with
    | zero => intro _; simpa using mul_le_of_le_one_left (ha 0 (Nat.zero_le _)) he1
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      have h1 := ih (by omega)
      have h2 := mul_le_mul_of_nonneg_right (he (Nat.le_succ m)) (ha (m + 1) hm)
      linarith
  exact (mul_nonneg (he0 J) (ha J le_rfl)).trans (key J le_rfl)

/-- A combination of supersolutions `w 0, …, w J` with the coefficients of `abel_nonneg` is a supersolution. -/
theorem Qe_profile_le {J : ℕ} {lam E θ : ℝ} {w : ℕ → Finset V → ℝ} {e : ℕ → ℝ} {epsK : ℝ} {A : Finset V}
    (heps : 0 ≤ epsK) (he0 : ∀ j, 0 ≤ e j) (he1 : e 0 ≤ 1) (he : Antitone e)
    (hsup : ∀ j ≤ J, Qe G lam E (w j) A ≤ θ * w j A) :
    Qe G lam E (fun B => w 0 B + ∑ j ∈ range J, e j * (w (j + 1) B - w j B) + epsK * w J B) A ≤
      θ * (w 0 A + ∑ j ∈ range J, e j * (w (j + 1) A - w j A) + epsK * w J A) := by
  have h1 := abel_nonneg (a := fun j => θ * w j A - Qe G lam E (w j) A) (J := J)
    (fun j hj => sub_nonneg.mpr (hsup j hj)) he0 he1 he
  have h2 := mul_nonneg heps (sub_nonneg.mpr (hsup J le_rfl))
  have h3 : ∑ j ∈ range J, e j * ((θ * w (j + 1) A - Qe G lam E (w (j + 1)) A) -
      (θ * w j A - Qe G lam E (w j) A)) = θ * ∑ j ∈ range J, e j * (w (j + 1) A - w j A) -
      ∑ j ∈ range J, e j * (Qe G lam E (w (j + 1)) A - Qe G lam E (w j) A) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h3] at h1
  rw [Qe_add, Qe_add, Qe_sum, Qe_const_mul]
  simp only [Qe_const_mul, Qe_sub]
  linarith

/-- Decay of the increments of an increasing family `w 0 ≤ … ≤ w J` of set functions. -/
theorem profile_le {J K : ℕ} {lam E g C₀ epsK : ℝ} {κ : ℕ → ℝ} {w : ℕ → Finset V → ℝ} {P : ℕ → Finset V → ℝ}
    (hlam : 0 ≤ lam) (hE : 0 < E) (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hg : 0 ≤ g) (hC : 0 ≤ C₀)
    (heps : 0 ≤ epsK) (hκ0 : ∀ j, 0 ≤ κ j) (hκm : Monotone κ) (hκE : ∀ j < J, g * κ j ≤ E)
    (hw0 : ∀ j A, 0 ≤ w j A) (hwm : ∀ j < J, ∀ A, w j A ≤ w (j + 1) A)
    (hsup : ∀ j ≤ J, ∀ A : Finset V, A.Nonempty → A.card < K →
      Qe G lam E (w j) A ≤ (1 - g * (bd G A).card / E) * w j A)
    (hsep : ∀ j < J, ∀ A : Finset V, A.Nonempty → A.card < K → w j A ≠ w (j + 1) A → κ j ≤ (bd G A).card)
    (h0 : ∀ A, P 0 A ≤ C₀ * w J A) (hbig : ∀ s (A : Finset V), K ≤ A.card → P s A ≤ C₀ * (epsK * w J A))
    (hemp : ∀ s, P s ∅ ≤ C₀ * w 0 ∅)
    (hP : ∀ s (A : Finset V), A.Nonempty → P (s + 1) A ≤ Qe G lam E (P s) A) (s : ℕ) (A : Finset V) :
    P s A ≤ C₀ * (w 0 A + ∑ j ∈ range J, (1 - g * κ j / E) ^ s * (w (j + 1) A - w j A) + epsK * w J A) := by
  have hx0 : ∀ j < J, 0 ≤ 1 - g * κ j / E := fun j hj => sub_nonneg.mpr ((div_le_one hE).mpr (hκE j hj))
  have hsum0 : ∀ s A, 0 ≤ ∑ j ∈ range J, (1 - g * κ j / E) ^ s * (w (j + 1) A - w j A) := fun s A =>
    sum_nonneg fun j hj => mul_nonneg (pow_nonneg (hx0 j (mem_range.mp hj)) s)
      (sub_nonneg.mpr (hwm j (mem_range.mp hj) A))
  have hK0 : ∀ A, 0 ≤ epsK * w J A := fun A => mul_nonneg heps (hw0 J A)
  induction s generalizing A with
  | zero =>
    refine (h0 A).trans (mul_le_mul_of_nonneg_left ?_ hC)
    simp only [pow_zero, one_mul]
    rw [sum_range_sub (fun j => w j A)]
    linarith [hK0 A]
  | succ s ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact (hemp _).trans (mul_le_mul_of_nonneg_left (by linarith [hK0 ∅, hsum0 (s + 1) ∅]) hC)
    rcases le_or_gt K A.card with hAK | hAK
    · exact (hbig _ A hAK).trans
        (mul_le_mul_of_nonneg_left (by linarith [hw0 0 A, hsum0 (s + 1) A]) hC)
    refine ((hP s A hA).trans (Qe_mono G hlam hE (hEb A) ih)).trans ?_
    rw [Qe_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC
    -- coefficients that are nonnegative and nonincreasing for all `j`
    set e : ℕ → ℝ := fun j => (max 0 (1 - g * κ j / E)) ^ s with he
    have hee : ∀ j ∈ range J, (1 - g * κ j / E) ^ s = e j := fun j hj => by
      rw [he]; simp only; rw [max_eq_right (hx0 j (mem_range.mp hj))]
    have hfun : (fun B => w 0 B + ∑ j ∈ range J, (1 - g * κ j / E) ^ s * (w (j + 1) B - w j B)
        + epsK * w J B) = fun B => w 0 B + ∑ j ∈ range J, e j * (w (j + 1) B - w j B) + epsK * w J B := by
      funext B
      rw [sum_congr rfl fun j hj => by rw [hee j hj]]
    have hanti : Antitone e := fun i j hij => by
      refine pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl ?_) s
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hκm hij) hg) hE.le
      linarith
    have hgκ : 0 ≤ g * κ 0 / E := div_nonneg (mul_nonneg hg (hκ0 0)) hE.le
    have he1 : e 0 ≤ 1 := pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (by linarith))
    rw [hfun]
    refine (Qe_profile_le G (e := e) heps (fun j => pow_nonneg (le_max_left _ _) s) he1 hanti
      fun j hj => hsup j hj A hA hAK).trans ?_
    have hθ : 0 ≤ g * (bd G A).card / E := div_nonneg (mul_nonneg hg (Nat.cast_nonneg _)) hE.le
    rw [mul_add, mul_add, mul_sum]
    refine add_le_add (add_le_add ?_ (sum_le_sum fun j hj => ?_)) ?_
    · exact mul_le_of_le_one_left (hw0 0 A) (by linarith)
    · have hjJ := mem_range.mp hj
      rcases eq_or_ne (w j A) (w (j + 1) A) with h | h
      · simp [h]
      have hκ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsep j hjJ A hA hAK h) hg) hE.le
      rw [← hee j hj, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (pow_nonneg (hx0 j hjJ) s) (sub_nonneg.mpr (hwm j hjJ A)))
    · exact mul_le_of_le_one_left (hK0 A) (by linarith)

end StrongKDesign.ScaleChain

end
