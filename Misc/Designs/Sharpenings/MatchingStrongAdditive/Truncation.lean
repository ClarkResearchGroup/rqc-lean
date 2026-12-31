import Designs.Strong.Additive.HigherMoments.Sweeps.ColouringSites
import Designs.Strong.Relative.FromTwoDesigns.TraceBound
import Misc.Designs.Sharpenings.MatchingStrongAdditive.PartialTraces
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Persist

/-!
# The projection onto the operators that are not typical

For small `δ` there is a projection `P` of the copies such that `(1 - P) W (1 - P)` is `δ n`-typical for every `W`, and whose
weight is at most twice the total weight of the small patterns of all pairs. The range of `P` is spanned by the ranges of the
projections onto the small patterns. For pairs without a common copy these commute, and for pairs with a common copy they are
almost orthogonal.

After a circuit that starts from a typical operator the weight of `P` is exponentially small.

## Main results

* `posSemidef_two_smul_sum_sub`: the lemma on projections;
* **`exists_isTrunc`**: existence of `P`;
* `re_trace_trunc_le`, **`exists_trunc_small`**: the weight of `P` after a circuit, also as an operator on the reference;
* `traceNorm_sub_truncOut_le`: the error in trace norm.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

/-! ## Projections that commute or are almost orthogonal -/

section Projections

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem posSemidef_pair_of_comm {A B : Matrix ι ι ℂ} (hA : Aᴴ = A) (hA2 : A * A = A) (hB : Bᴴ = B) (hB2 : B * B = B)
    (h : A * B = B * A) : (A * B + B * A).PosSemidef := by
  have e : (A * B)ᴴ * (A * B) = A * B := by
    calc (A * B)ᴴ * (A * B) = (B * A) * (A * B) := by rw [conjTranspose_mul, hA, hB]
      _ = (A * B) * (A * B) := by rw [← h]
      _ = A * (B * A) * B := by simp only [Matrix.mul_assoc]
      _ = A * (A * B) * B := by rw [← h]
      _ = (A * A) * (B * B) := by simp only [Matrix.mul_assoc]
      _ = A * B := by rw [hA2, hB2]
  have h1 := posSemidef_conjTranspose_mul_self (A * B)
  rw [e] at h1
  rw [← h]
  exact h1.add h1

/-- Two projections with `A B A ≤ x²`. -/
theorem posSemidef_pair_of_le {A B : Matrix ι ι ℂ} (hA : Aᴴ = A) (hA2 : A * A = A) (hB : Bᴴ = B) (hB2 : B * B = B)
    {x : ℝ} (hx : 0 < x) (h : (x ^ 2 • (1 : Matrix ι ι ℂ) - A * B * A).PosSemidef) :
    (A * B + B * A + x • (A + B)).PosSemidef := by
  have h1 := posSemidef_conjTranspose_mul_self (x • B + B * A)
  have h2 := h.conjTranspose_mul_mul_same A
  have e1 : (x • B + B * A)ᴴ * (x • B + B * A) = (x * x) • B + x • (B * A) + (x • (A * B) + A * B * A) := by
    have c1 : (x • B + B * A)ᴴ = x • B + A * B := by
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_mul, star_trivial, hA, hB]
    have c2 : B * (B * A) = B * A := by rw [← Matrix.mul_assoc, hB2]
    have c3 : A * B * B = A * B := by rw [Matrix.mul_assoc, hB2]
    have c4 : A * B * (B * A) = A * B * A := by rw [← Matrix.mul_assoc, c3]
    rw [c1, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, c4]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hB2, c2, c3, smul_smul]
  have e2 : Aᴴ * (x ^ 2 • (1 : Matrix ι ι ℂ) - A * B * A) * A = (x * x) • A - A * B * A := by
    have c5 : A * (A * B * A) * A = A * B * A := by
      calc A * (A * B * A) * A = (A * A) * B * (A * A) := by simp only [Matrix.mul_assoc]
        _ = A * B * A := by rw [hA2]
    rw [hA, Matrix.mul_sub, Matrix.sub_mul, c5, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hA2, sq]
  have e3 : x • (A * B + B * A + x • (A + B)) =
      (x * x) • B + x • (B * A) + (x • (A * B) + A * B * A) + ((x * x) • A - A * B * A) := by
    module
  have h3 := h1.add h2
  rw [e1, e2, ← e3] at h3
  have h4 := h3.smul (inv_nonneg.2 hx.le)
  rwa [inv_smul_smul₀ hx.ne'] at h4

omit [DecidableEq ι] in
theorem eq_zero_of_hsN_eq_zero {X : Matrix ι ι ℂ} (h : hsN X = 0) : X = 0 := by
  rw [hsN_eq_sum] at h
  have hnn : ∀ b a, 0 ≤ ‖X a b‖ ^ 2 := fun _ _ => sq_nonneg _
  ext a b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Finset.sum_nonneg fun a _ => hnn b a).1 h b (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hnn b a).1 h1 a (Finset.mem_univ _)
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- The products of the projections, all pairs. -/
theorem posSemidef_sum_sq_sub {J : Type*} [Fintype J] [DecidableEq J] (R : J → Matrix ι ι ℂ) (hR : ∀ a, (R a)ᴴ = R a)
    (hR2 : ∀ a, R a * R a = R a) {x : ℝ} (hx : 0 < x) (hx1 : x * Fintype.card J ≤ 1 / 2)
    (h : ∀ a b, a ≠ b → R a * R b = R b * R a ∨ (x ^ 2 • (1 : Matrix ι ι ℂ) - R a * R b * R a).PosSemidef)
    {S : Matrix ι ι ℂ} (hS : S = ∑ a, R a) : (S * S - (1 / 2 : ℝ) • S).PosSemidef := by
  have hp : ∀ a, (R a).PosSemidef := fun a => Rqc.posSemidef_of_proj (hR a) (hR2 a)
  have hSp : S.PosSemidef := by
    rw [hS]
    exact Matrix.posSemidef_sum _ fun a _ => hp a
  have hM : ∀ a b, (R a * R b + R b * R a + x • (R a + R b) - (if a = b then (2 : ℝ) • R a else 0)).PosSemidef := by
    intro a b
    by_cases hab : a = b
    · have e : R a * R b + R b * R a + x • (R a + R b) - (if a = b then (2 : ℝ) • R a else 0) = (2 * x) • R a := by
        rw [ite_eq_left hab, ← hab, hR2 a]
        module
      rw [e]
      exact (hp a).smul (show 0 ≤ 2 * x by positivity)
    · rw [ite_eq_right hab, sub_zero]
      rcases h a b hab with h1 | h1
      · exact (posSemidef_pair_of_comm (hR a) (hR2 a) (hR b) (hR2 b) h1).add (((hp a).add (hp b)).smul hx.le)
      · exact posSemidef_pair_of_le (hR a) (hR2 a) (hR b) (hR2 b) hx h1
  have s1 : ∑ a, ∑ b, R a * R b = S * S := by
    rw [hS, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.mul_sum]
  have s2 : ∑ a, ∑ b, R b * R a = S * S := by
    rw [Finset.sum_comm]
    exact s1
  have s3 : ∑ a, ∑ b, x • (R a + R b) = (2 * (x * Fintype.card J)) • S := by
    have h1 : ∀ a ∈ (Finset.univ : Finset J), ∑ b, x • (R a + R b) = (x * Fintype.card J) • R a + x • S := by
      intro a _
      rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hS,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.smul_sum, ← hS, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ]
    module
  have s4 : ∑ a, ∑ b, (if a = b then (2 : ℝ) • R a else 0) = (2 : ℝ) • S := by
    rw [hS, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have s5 : ∑ a, ∑ b, (R a * R b + R b * R a + x • (R a + R b) - (if a = b then (2 : ℝ) • R a else 0)) =
      S * S + S * S + (2 * (x * Fintype.card J)) • S - (2 : ℝ) • S := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [s1, s2, s3, s4]
  have h5 := Matrix.posSemidef_sum Finset.univ fun a _ => Matrix.posSemidef_sum Finset.univ fun b _ => hM a b
  rw [s5] at h5
  have e : S * S - (1 / 2 : ℝ) • S = (1 / 2 : ℝ) • (S * S + S * S + (2 * (x * Fintype.card J)) • S - (2 : ℝ) • S) +
      (1 / 2 - x * Fintype.card J) • S := by
    module
  rw [e]
  exact (h5.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)).add (hSp.smul (sub_nonneg.2 hx1))

/-- The case `x > 0`. -/
theorem exists_range_projection {J : Type*} [Fintype J] [DecidableEq J] (R : J → Matrix ι ι ℂ)
    (hR : ∀ a, (R a)ᴴ = R a) (hR2 : ∀ a, R a * R a = R a) {x : ℝ} (hx : 0 < x) (hx1 : x * Fintype.card J ≤ 1 / 2)
    (h : ∀ a b, a ≠ b → R a * R b = R b * R a ∨ (x ^ 2 • (1 : Matrix ι ι ℂ) - R a * R b * R a).PosSemidef) :
    ∃ P : Matrix ι ι ℂ, Pᴴ = P ∧ P * P = P ∧ (∀ a, P * R a = R a) ∧
      (∀ (κ : Type) [Fintype κ] (Y : Matrix ι κ ℂ), (∀ a, R a * Y = 0) → P * Y = 0) ∧
      ((2 : ℝ) • ∑ a, R a - P).PosSemidef := by
  obtain ⟨S, hS⟩ : ∃ S : Matrix ι ι ℂ, S = ∑ a, R a := ⟨_, rfl⟩
  have hSh : Sᴴ = S := by
    rw [hS, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => hR a
  have hSI : S.IsHermitian := hSh
  obtain ⟨W, hWh, hSWS, hWSW, hcomm⟩ := Rqc.exists_hermitian_penrose_of_isHermitian hSI
  have hPh : (S * W)ᴴ = S * W := by rw [conjTranspose_mul, hWh, hSh, ← hcomm]
  have hPP : S * W * (S * W) = S * W := by rw [← Matrix.mul_assoc, hSWS]
  have hQh : (1 - S * W)ᴴ = 1 - S * W := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQS : (1 - S * W) * S = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hSWS, sub_self]
  -- the ranges of the `R a` lie in the range of `P`
  have hRQ : ∀ a, R a * (1 - S * W) = 0 := by
    have e : ∀ a, hsN (R a * (1 - S * W)) = ((1 - S * W) * R a * (1 - S * W)).trace.re := by
      intro a
      have e1 : (R a * (1 - S * W))ᴴ * (R a * (1 - S * W)) = (1 - S * W) * R a * (1 - S * W) := by
        calc (R a * (1 - S * W))ᴴ * (R a * (1 - S * W)) = ((1 - S * W) * R a) * (R a * (1 - S * W)) := by
              rw [conjTranspose_mul, hR a, hQh]
          _ = (1 - S * W) * (R a * R a) * (1 - S * W) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hR2 a]
      unfold hsN
      rw [e1]
    have h0 : ∑ a, hsN (R a * (1 - S * W)) = 0 := by
      rw [Finset.sum_congr rfl fun a _ => e a, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← hS,
        hQS, Matrix.zero_mul, trace_zero, Complex.zero_re]
    intro a
    exact eq_zero_of_hsN_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => hsN_nonneg _).1 h0 a (Finset.mem_univ a))
  have hPR : ∀ a, S * W * R a = R a := by
    intro a
    have h1 := congrArg conjTranspose (hRQ a)
    rw [conjTranspose_mul, hR a, hQh, conjTranspose_zero, Matrix.sub_mul, Matrix.one_mul] at h1
    exact (sub_eq_zero.1 h1).symm
  refine ⟨S * W, hPh, hPP, hPR, fun κ _ Y hY => ?_, ?_⟩
  · have h1 : S * Y = 0 := by
      rw [hS, Matrix.sum_mul]
      exact Finset.sum_eq_zero fun a _ => hY a
    rw [hcomm, Matrix.mul_assoc, h1, Matrix.mul_zero]
  -- the bound
  have hSp : S.PosSemidef := by
    rw [hS]
    exact Matrix.posSemidef_sum _ fun a _ => Rqc.posSemidef_of_proj (hR a) (hR2 a)
  have hT := posSemidef_sum_sq_sub R hR hR2 hx hx1 h hS
  have hCh : (1 - (1 / 2 : ℝ) • W)ᴴ = 1 - (1 / 2 : ℝ) • W := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial, hWh]
  have h1 := hSp.conjTranspose_mul_mul_same (1 - (1 / 2 : ℝ) • W)
  have h2 := hT.conjTranspose_mul_mul_same W
  have i1 : (1 - (1 / 2 : ℝ) • W)ᴴ * S * (1 - (1 / 2 : ℝ) • W) = S - S * W + (1 / 4 : ℝ) • W := by
    have i2 : (1 - (1 / 2 : ℝ) • W) * S * (1 - (1 / 2 : ℝ) • W) =
        S - (1 / 2 : ℝ) • (W * S) - (1 / 2 : ℝ) • (S * W) + (1 / 4 : ℝ) • (W * S * W) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [hCh, i2, hWSW, ← hcomm]
    module
  have i3 : Wᴴ * (S * S - (1 / 2 : ℝ) • S) * W = S * W - (1 / 2 : ℝ) • W := by
    have w1 : W * (S * S) * W = S * W := by
      calc W * (S * S) * W = (W * S) * (S * W) := by simp only [Matrix.mul_assoc]
        _ = S * W * (S * W) := by rw [← hcomm]
        _ = S * W := hPP
    rw [hWh, Matrix.mul_sub, Matrix.sub_mul, w1, Matrix.mul_smul, Matrix.smul_mul, hWSW]
  have e : (2 : ℝ) • S - S * W = (2 : ℝ) • (S - S * W + (1 / 4 : ℝ) • W) + (S * W - (1 / 2 : ℝ) • W) := by
    module
  rw [← hS, e]
  rw [i1] at h1
  rw [i3] at h2
  exact (h1.smul (show (0 : ℝ) ≤ 2 by norm_num)).add h2

/-- `Xᴴ X ≤ c` gives `X Xᴴ ≤ c`. -/
theorem posSemidef_smul_one_sub_swap {X : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (h : (c • (1 : Matrix ι ι ℂ) - Xᴴ * X).PosSemidef) : (c • (1 : Matrix ι ι ℂ) - X * Xᴴ).PosSemidef := by
  have h1 := h.mul_mul_conjTranspose_same X
  have h2 := posSemidef_conjTranspose_mul_self (c • (1 : Matrix ι ι ℂ) - X * Xᴴ)
  have c1 : (c • (1 : Matrix ι ι ℂ) - X * Xᴴ)ᴴ = c • (1 : Matrix ι ι ℂ) - X * Xᴴ := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, star_trivial, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have e2 : X * (c • (1 : Matrix ι ι ℂ) - Xᴴ * X) * Xᴴ = c • (X * Xᴴ) - X * Xᴴ * (X * Xᴴ) := by
    have c2 : X * (Xᴴ * X) * Xᴴ = X * Xᴴ * (X * Xᴴ) := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, c2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [c1] at h2
  rw [e2] at h1
  obtain ⟨M, hM⟩ : ∃ M : Matrix ι ι ℂ, M = X * Xᴴ := ⟨_, rfl⟩
  rw [← hM] at h1 h2 ⊢
  have e1 : (c • (1 : Matrix ι ι ℂ) - M) * (c • (1 : Matrix ι ι ℂ) - M) =
      (c * c) • (1 : Matrix ι ι ℂ) - (2 * c) • M + M * M := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
    module
  have e3 : c • (c • (1 : Matrix ι ι ℂ) - M) =
      (c * c) • (1 : Matrix ι ι ℂ) - (2 * c) • M + M * M + (c • M - M * M) := by
    module
  have h3 := h2.add h1
  rw [e1, ← e3] at h3
  have h4 := h3.smul (inv_nonneg.2 hc.le)
  rwa [inv_smul_smul₀ hc.ne'] at h4

/-- A bound for the terms of a sum that dominates `G` bounds `X G X`. -/
theorem posSemidef_sandwich {K : Type*} [Fintype K] {X G : Matrix ι ι ℂ} (hX : Xᴴ = X) (L : K → Matrix ι ι ℂ) (s : K → ℝ)
    (hs : ∀ V, 0 ≤ s V) {c : ℝ} (hG : (∑ V, s V • L V - G).PosSemidef)
    (h : ∀ V, s V ≠ 0 → (c • (1 : Matrix ι ι ℂ) - X * L V * X).PosSemidef) :
    (((∑ V, s V) * c) • (1 : Matrix ι ι ℂ) - X * G * X).PosSemidef := by
  have h1 := hG.conjTranspose_mul_mul_same X
  have h2 : (∑ V, s V • (c • (1 : Matrix ι ι ℂ) - X * L V * X)).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun V _ => ?_
    by_cases hV : s V = 0
    · rw [hV, zero_smul]
      exact PosSemidef.zero
    · exact (h V hV).smul (hs V)
  have e1 : ∑ V, s V • (c • (1 : Matrix ι ι ℂ) - X * L V * X) =
      ((∑ V, s V) * c) • (1 : Matrix ι ι ℂ) - X * (∑ V, s V • L V) * X := by
    have e2 : ∀ V ∈ (Finset.univ : Finset K), s V • (c • (1 : Matrix ι ι ℂ) - X * L V * X) =
        (s V * c) • (1 : Matrix ι ι ℂ) - X * (s V • L V) * X := by
      intro V _
      rw [smul_sub, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
    have e3 : ∑ V, s V * c = (∑ V, s V) * c := (Finset.sum_mul _ _ _).symm
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, ← Finset.sum_smul, e3, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have e : ((∑ V, s V) * c) • (1 : Matrix ι ι ℂ) - X * G * X =
      ∑ V, s V • (c • (1 : Matrix ι ι ℂ) - X * L V * X) + Xᴴ * (∑ V, s V • L V - G) * X := by
    rw [e1, hX, Matrix.mul_sub, Matrix.sub_mul]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [e]
  exact h2.add h1

end Projections

/-- **Projections that commute or are almost orthogonal.** The projection `P` onto the sum of the ranges is at most twice the
sum of the projections. -/
theorem posSemidef_two_smul_sum_sub {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (R : J → Matrix ι ι ℂ) (hR : ∀ a, (R a)ᴴ = R a) (hR2 : ∀ a, R a * R a = R a) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x * Fintype.card J ≤ 1 / 2)
    (h : ∀ a b, a ≠ b → R a * R b = R b * R a ∨ (x ^ 2 • (1 : Matrix ι ι ℂ) - R a * R b * R a).PosSemidef) :
    ∃ P : Matrix ι ι ℂ, Pᴴ = P ∧ P * P = P ∧ (∀ a, P * R a = R a) ∧
      (∀ (κ : Type) [Fintype κ] (Y : Matrix ι κ ℂ), (∀ a, R a * Y = 0) → P * Y = 0) ∧
      ((2 : ℝ) • ∑ a, R a - P).PosSemidef := by
  rcases hx.lt_or_eq with h0 | h0
  · exact exists_range_projection R hR hR2 h0 hx1 h
  · subst h0
    have hy : 0 < 1 / (2 * ((Fintype.card J : ℝ) + 1)) := by positivity
    refine exists_range_projection R hR hR2 hy ?_ fun a b hab => (h a b hab).imp_right fun h2 => ?_
    · rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith only
    · have e : (1 / (2 * ((Fintype.card J : ℝ) + 1))) ^ 2 • (1 : Matrix ι ι ℂ) - R a * R b * R a =
          (1 / (2 * ((Fintype.card J : ℝ) + 1))) ^ 2 • (1 : Matrix ι ι ℂ) +
            ((0 : ℝ) ^ 2 • (1 : Matrix ι ι ℂ) - R a * R b * R a) := by
        rw [zero_pow two_ne_zero, zero_smul, zero_sub, sub_eq_add_neg]
      rw [e]
      exact (PosSemidef.one.smul (sq_nonneg _)).add h2

/-! ## Products of the pair projections of two pairs -/

section Pairs

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- A larger region gives a smaller projection. -/
theorem posSemidef_latPair_sub (hq : 1 ≤ q) {C B : Finset (Fin n)} (h : C ⊆ B) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair (q := q) α C i j - latPair α B i j).PosSemidef := by
  have h1 : C ∪ B = B := Finset.union_eq_right.2 h
  have h2 : B ∪ C = B := Finset.union_eq_left.2 h
  refine Rqc.posSemidef_of_proj ?_ ?_
  · rw [conjTranspose_sub, conjTranspose_latPair, conjTranspose_latPair]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, latPair_mul_latPair i j hq, latPair_mul_latPair i j hq,
      latPair_mul_latPair i j hq, latPair_mul_latPair i j hq, h1, h2, Finset.union_self, Finset.union_self, sub_self,
      sub_zero]

/-- For two pairs with one common copy the product of three pair projections on one region is a small multiple. -/
theorem latPair_mul_mul_common (hq : 1 ≤ q) (C : Finset (Fin n)) {i i' : Fin (r + 1)} {j j' : Fin (r' + 1)}
    (h : (i = i' ∧ j ≠ j') ∨ (i ≠ i' ∧ j = j')) :
    latPair (q := q) α C i' j' * latPair α C i j * latPair α C i' j' =
      (((q : ℝ) ^ C.card)⁻¹ ^ 2) • latPair α C i' j' := by
  have hP : Rqc.Weingarten.pairOp (q ^ C.card) i' j' * Rqc.Weingarten.pairOp (q ^ C.card) i j *
      Rqc.Weingarten.pairOp (q ^ C.card) i' j' = Rqc.Weingarten.pairOp (q ^ C.card) i' j' := by
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hi]
      exact pairOp_mul_pairOp_mul_pairOp_of_ne_right i' (Ne.symm hj)
    · rw [hj]
      exact pairOp_mul_pairOp_mul_pairOp_of_ne_left (Ne.symm hi) j'
  have hL : locOp (q := q) (r + 1) (r' + 1) α C (Rqc.Weingarten.pairOp (q ^ C.card) i' j') *
      locOp (r + 1) (r' + 1) α C (Rqc.Weingarten.pairOp (q ^ C.card) i j) *
        locOp (r + 1) (r' + 1) α C (Rqc.Weingarten.pairOp (q ^ C.card) i' j') =
      locOp (r + 1) (r' + 1) α C (Rqc.Weingarten.pairOp (q ^ C.card) i' j') := by
    rw [← locOp_mul, ← locOp_mul, hP]
  rw [latPair_eq_locOp hq C i j, latPair_eq_locOp hq C i' j', ← ofReal_smul_matrix]
  simp only [Matrix.smul_mul, Matrix.mul_smul, hL, smul_smul]
  congr 1
  push_cast
  ring

/-- **Almost orthogonality.** For two pairs with one common copy. -/
theorem posSemidef_latPair_sandwich (hq : 1 ≤ q) (B B' : Finset (Fin n)) {i i' : Fin (r + 1)} {j j' : Fin (r' + 1)}
    (h : (i = i' ∧ j ≠ j') ∨ (i ≠ i' ∧ j = j')) :
    ((((q : ℝ) ^ (B ∩ B').card)⁻¹ ^ 2) • (1 : SecOp n q (r + 1) (r' + 1) α) -
      latPair α B' i' j' * latPair α B i j * latPair α B' i' j').PosSemidef := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((q : ℝ) ^ (B ∩ B').card)⁻¹ ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hu1 : B ∩ B' ∪ B' = B' := Finset.union_eq_right.2 Finset.inter_subset_right
  have hu2 : B' ∪ B ∩ B' = B' := Finset.union_eq_left.2 Finset.inter_subset_right
  have d1 := (posSemidef_latPair_sub (α := α) (q := q) hq (show B ∩ B' ⊆ B from Finset.inter_subset_left) i
    j).conjTranspose_mul_mul_same (latPair α B' i' j')
  have d2 := (posSemidef_one_sub_latPair α (q := q) hq B' i' j').smul hc0
  have e1 : latPair (q := q) α B' i' j' * latPair α (B ∩ B') i j * latPair α B' i' j' = c • latPair α B' i' j' := by
    have a1 : latPair (q := q) α B' i' j' * latPair α (B ∩ B') i' j' = latPair α B' i' j' := by
      rw [latPair_mul_latPair i' j' hq, hu2]
    have a2 : latPair (q := q) α (B ∩ B') i' j' * latPair α B' i' j' = latPair α B' i' j' := by
      rw [latPair_mul_latPair i' j' hq, hu1]
    calc latPair (q := q) α B' i' j' * latPair α (B ∩ B') i j * latPair α B' i' j'
        = (latPair α B' i' j' * latPair α (B ∩ B') i' j') * latPair α (B ∩ B') i j *
            (latPair α (B ∩ B') i' j' * latPair α B' i' j') := by rw [a1, a2]
      _ = latPair α B' i' j' * (latPair α (B ∩ B') i' j' * latPair α (B ∩ B') i j * latPair α (B ∩ B') i' j') *
            latPair α B' i' j' := by simp only [Matrix.mul_assoc]
      _ = c • (latPair α B' i' j' * latPair α (B ∩ B') i' j' * latPair α B' i' j') := by
          rw [latPair_mul_mul_common hq (B ∩ B') h, ← hc, Matrix.mul_smul, Matrix.smul_mul]
      _ = c • latPair α B' i' j' := by rw [a1, latPair_mul_self α hq]
  have e : c • (1 : SecOp n q (r + 1) (r' + 1) α) - latPair α B' i' j' * latPair α B i j * latPair α B' i' j' =
      (latPair α B' i' j')ᴴ * (latPair α (B ∩ B') i j - latPair α B i j) * latPair α B' i' j' +
        c • (1 - latPair α B' i' j') := by
    rw [conjTranspose_latPair, Matrix.mul_sub, Matrix.sub_mul, e1, smul_sub]
    abel
  rw [← hc, e]
  exact d1.add d2

/-- Pair projections of two pairs without a common copy commute. -/
theorem latPair_comm (hq : 1 ≤ q) {i i' : Fin (r + 1)} {j j' : Fin (r' + 1)} (hi : i ≠ i') (hj : j ≠ j')
    (A B : Finset (Fin n)) : Commute (latPair (q := q) α A i j) (latPair α B i' j') := by
  have h1 : ∀ (x : Fin n) (B : Finset (Fin n)), Commute (latPair (q := q) α {x} i j) (latPair α B i' j') := by
    intro x B
    induction B using Finset.induction_on with
    | empty =>
      rw [latPair_empty hq]
      exact Commute.one_right _
    | insert y B _ ih =>
      rw [Finset.insert_eq, ← latPair_mul_latPair i' j' hq]
      exact Commute.mul_right (SweepColour.latPair_single_comm hq (Or.inr ⟨hi, hj⟩)) ih
  induction A using Finset.induction_on with
  | empty =>
    rw [latPair_empty hq]
    exact Commute.one_left _
  | insert y A _ ih =>
    rw [Finset.insert_eq, ← latPair_mul_latPair i j hq]
    exact Commute.mul_left (h1 y B) ih

theorem patOp_comm (hq : 1 ≤ q) {i i' : Fin (r + 1)} {j j' : Fin (r' + 1)} (hi : i ≠ i') (hj : j ≠ j')
    (F G : Finset (Fin n) → ℝ) : Commute (patOp (q := q) α i j F) (patOp α i' j' G) := by
  obtain ⟨c, hc⟩ := exists_disj_coeff F
  obtain ⟨d, hd⟩ := exists_disj_coeff G
  rw [patOp_eq_sum i j hc, patOp_eq_sum i' j' hd]
  exact Commute.sum_left _ _ _ fun S _ => Commute.sum_right _ _ _ fun T _ =>
    ((latPair_comm hq hi hj S T).smul_left (c S)).smul_right (d T)

end Pairs

/-! ## The small patterns -/

section Small

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

theorem smallInd_mul_self (x : ℝ) (V : Finset (Fin n)) : smallInd x V * smallInd x V = smallInd x V := by
  unfold smallInd
  split_ifs <;> norm_num

theorem le_of_smallInd_ne_zero {x : ℝ} {V : Finset (Fin n)} (h : smallInd x V ≠ 0) : (V.card : ℝ) ≤ x := by
  by_contra hV
  exact h (ite_eq_right hV)

/-- The projection onto the small patterns is at most the sum of the pair projections on the large regions. -/
theorem posSemidef_sum_sub_patOp (hq : 1 ≤ q) (x : ℝ) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (∑ V : Finset (Fin n), smallInd x V • latPair (q := q) α Vᶜ i j - patOp α i j (smallInd x)).PosSemidef := by
  have h1 : ∑ V : Finset (Fin n), smallInd x V • latPair (q := q) α Vᶜ i j =
      patOp α i j fun W => ∑ V, smallInd x V * (if Disjoint W Vᶜ then (1 : ℝ) else 0) := by
    rw [patOp_sum_mul i j Finset.univ (smallInd x) fun V W => if Disjoint W Vᶜ then (1 : ℝ) else 0]
    exact Finset.sum_congr rfl fun V _ => by rw [patOp_disjoint]
  have h2 : ∀ W : Finset (Fin n), 0 ≤ (∑ V, smallInd x V * (if Disjoint W Vᶜ then (1 : ℝ) else 0)) +
      -1 * smallInd x W := by
    intro W
    have h3 : smallInd x W * (if Disjoint W Wᶜ then (1 : ℝ) else 0) ≤
        ∑ V, smallInd x V * (if Disjoint W Vᶜ then (1 : ℝ) else 0) := by
      refine Finset.single_le_sum (f := fun V => smallInd x V * (if Disjoint W Vᶜ then (1 : ℝ) else 0))
        (fun V _ => mul_nonneg (smallInd_mem_unit x V).1 ?_) (Finset.mem_univ W)
      split_ifs <;> norm_num
    have h4 : Disjoint W Wᶜ := disjoint_compl_right
    rw [ite_eq_left h4, mul_one] at h3
    linarith only [h3]
  have h5 := posSemidef_patOp (α := α) (q := q) i j hq h2
  rw [patOp_add i j (fun W => ∑ V, smallInd x V * (if Disjoint W Vᶜ then (1 : ℝ) else 0)) fun W => -1 * smallInd x W,
    patOp_smul, ← h1, neg_one_smul, ← sub_eq_add_neg] at h5
  exact h5

/-- The number of small patterns. -/
theorem sum_smallInd_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ n / 64) :
    ∑ V : Finset (Fin n), smallInd x V ≤ Real.exp (n / 8) := by
  have hlog : Real.log (1 + 15) ≤ 3 := by
    have h1 : (1 : ℝ) + 15 = 2 ^ 4 := by norm_num
    have h2 := Real.log_two_lt_d9
    rw [h1, Real.log_pow]
    push_cast
    linarith only [h2]
  have h1 : ∑ V : Finset (Fin n), smallInd x V ≤
      ∑ V : Finset (Fin n), Real.exp (Real.log (1 + 15) * x) * ((1 / (1 + 15)) ^ V.card * 1) :=
    Finset.sum_le_sum fun V _ => smallInd_le_exp (by norm_num) V
  have h3 : ∑ V : Finset (Fin n), ((1 : ℝ) / (1 + 15)) ^ V.card * 1 = (1 / (1 + 15) + 1) ^ n := by
    have h := Finset.sum_pow_mul_eq_add_pow ((1 : ℝ) / (1 + 15)) 1 (Finset.univ : Finset (Fin n))
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
    rw [← h]
    exact Finset.sum_congr rfl fun V _ => by rw [one_pow]
  have h4 : ((1 : ℝ) / (1 + 15) + 1) ^ n ≤ Real.exp (n * (1 / (1 + 15))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) n
  have h5 : Real.exp (Real.log (1 + 15) * x) ≤ Real.exp (3 * (n / 64)) :=
    Real.exp_le_exp.2 (mul_le_mul hlog hx hx0 (by norm_num))
  rw [← Finset.mul_sum, h3] at h1
  refine h1.trans ((mul_le_mul h5 h4 (by positivity) (Real.exp_nonneg _)).trans ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith only [hn]

/-- The number of sites common to two large regions. -/
theorem inv_pow_sq_le (hq : 2 ≤ q) {x : ℝ} (hx : x ≤ n / 64) {V V' : Finset (Fin n)} (hV : (V.card : ℝ) ≤ x)
    (hV' : (V'.card : ℝ) ≤ x) : ((q : ℝ) ^ (Vᶜ ∩ V'ᶜ).card)⁻¹ ^ 2 ≤ Real.exp (-(5 / 4 * n)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (n : ℝ) ≤ (Vᶜ ∩ V'ᶜ).card + 2 * x := by
    have h2 : (V ∪ V')ᶜ = Vᶜ ∩ V'ᶜ := Finset.compl_union V V'
    have h3 := Finset.card_union_le V V'
    have h4 := Finset.card_add_card_compl (V ∪ V')
    rw [h2, Fintype.card_fin] at h4
    have h5 : (n : ℝ) ≤ V.card + V'.card + (Vᶜ ∩ V'ᶜ).card := by
      have h6 : n ≤ V.card + V'.card + (Vᶜ ∩ V'ᶜ).card := by omega
      exact_mod_cast h6
    linarith only [h5, hV, hV']
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (Vᶜ ∩ V'ᶜ).card := ⟨_, rfl⟩
  rw [← hm] at h1 ⊢
  have h7 : ((q : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq' m)
  have h8 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]
  have h9 := Real.log_two_gt_d9
  have h10 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine (pow_le_pow_left₀ (by positivity) h7 2).trans ?_
  rw [h8, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h11 : (m : ℝ) * (69 / 100) ≤ m * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [h9]) h10
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  linarith only [h1, h11, hx, hn]

/-- **Almost orthogonality** of the small patterns of two pairs with one common copy. -/
theorem posSemidef_patOp_sandwich (hq : 2 ≤ q) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ n / 64) {i i' : Fin (r + 1)}
    {j j' : Fin (r' + 1)} (h : (i = i' ∧ j ≠ j') ∨ (i ≠ i' ∧ j = j')) :
    (Real.exp (-(n / 2)) ^ 2 • (1 : SecOp n q (r + 1) (r' + 1) α) -
      patOp α i j (smallInd x) * patOp α i' j' (smallInd x) * patOp α i j (smallInd x)).PosSemidef := by
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ V : Finset (Fin n), smallInd x V := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-(5 / 4 * n)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact Real.exp_pos _
  have hN1 : 1 ≤ N := by
    have h1 := Finset.single_le_sum (f := fun V : Finset (Fin n) => smallInd x V)
      (fun V _ => (smallInd_mem_unit x V).1) (Finset.mem_univ ∅)
    have h2 : smallInd x (∅ : Finset (Fin n)) = 1 := ite_eq_left (by rw [Finset.card_empty, Nat.cast_zero]; exact hx0)
    rw [hN]
    exact h2.symm.le.trans h1
  have hN2 : N ≤ Real.exp (n / 8) := hN.le.trans (sum_smallInd_le hx0 hx)
  have hF : patOp (n := n) (q := q) α i j (smallInd x) * patOp α i j (smallInd x) = patOp α i j (smallInd x) := by
    rw [patOp_mul i j hq1]
    exact congrArg (patOp α i j) (funext fun V => smallInd_mul_self x V)
  -- one pair projection of the second pair against the small patterns of the first pair
  have s1 : ∀ V' : Finset (Fin n), smallInd x V' ≠ 0 → ((N * c) • (1 : SecOp n q (r + 1) (r' + 1) α) -
      patOp α i j (smallInd x) * latPair α V'ᶜ i' j' * patOp α i j (smallInd x)).PosSemidef := by
    intro V' hV'
    have t1 := posSemidef_sandwich (conjTranspose_latPair (q := q) α V'ᶜ i' j')
      (fun V : Finset (Fin n) => latPair α Vᶜ i j) (smallInd x) (fun V => (smallInd_mem_unit x V).1) (c := c)
      (posSemidef_sum_sub_patOp (α := α) (q := q) hq1 x i j) (fun V hV => by
        change (c • (1 : SecOp n q (r + 1) (r' + 1) α) -
          latPair α V'ᶜ i' j' * latPair α Vᶜ i j * latPair α V'ᶜ i' j').PosSemidef
        have u1 := posSemidef_latPair_sandwich (α := α) (q := q) hq1 Vᶜ V'ᶜ h
        have u2 := inv_pow_sq_le hq hx (le_of_smallInd_ne_zero hV) (le_of_smallInd_ne_zero hV')
        rw [← hc] at u2
        have u3 : c • (1 : SecOp n q (r + 1) (r' + 1) α) - latPair α V'ᶜ i' j' * latPair α Vᶜ i j * latPair α V'ᶜ i' j' =
            (c - ((q : ℝ) ^ (Vᶜ ∩ V'ᶜ).card)⁻¹ ^ 2) • (1 : SecOp n q (r + 1) (r' + 1) α) +
              ((((q : ℝ) ^ (Vᶜ ∩ V'ᶜ).card)⁻¹ ^ 2) • (1 : SecOp n q (r + 1) (r' + 1) α) -
                latPair α V'ᶜ i' j' * latPair α Vᶜ i j * latPair α V'ᶜ i' j') := by
          rw [sub_smul]
          abel
        rw [u3]
        exact (PosSemidef.one.smul (sub_nonneg.2 u2)).add u1)
    rw [← hN] at t1
    have t2 : (patOp (q := q) α i j (smallInd x) * latPair α V'ᶜ i' j')ᴴ *
        (patOp α i j (smallInd x) * latPair α V'ᶜ i' j') =
          latPair α V'ᶜ i' j' * patOp α i j (smallInd x) * latPair α V'ᶜ i' j' := by
      rw [conjTranspose_mul, conjTranspose_latPair, conjTranspose_patOp]
      calc latPair α V'ᶜ i' j' * patOp α i j (smallInd x) * (patOp α i j (smallInd x) * latPair α V'ᶜ i' j')
          = latPair α V'ᶜ i' j' * (patOp α i j (smallInd x) * patOp α i j (smallInd x)) * latPair α V'ᶜ i' j' := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hF]
    have t3 : (patOp (q := q) α i j (smallInd x) * latPair α V'ᶜ i' j') *
        (patOp α i j (smallInd x) * latPair α V'ᶜ i' j')ᴴ =
          patOp α i j (smallInd x) * latPair α V'ᶜ i' j' * patOp α i j (smallInd x) := by
      rw [conjTranspose_mul, conjTranspose_latPair, conjTranspose_patOp]
      calc patOp α i j (smallInd x) * latPair α V'ᶜ i' j' * (latPair α V'ᶜ i' j' * patOp α i j (smallInd x))
          = patOp α i j (smallInd x) * (latPair α V'ᶜ i' j' * latPair α V'ᶜ i' j') * patOp α i j (smallInd x) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [latPair_mul_self α hq1]
    rw [← t2] at t1
    have t4 := posSemidef_smul_one_sub_swap (mul_pos (by linarith only [hN1]) hc0) t1
    rwa [t3] at t4
  have s2 := posSemidef_sandwich (conjTranspose_patOp (q := q) (α := α) i j (smallInd x))
    (fun V : Finset (Fin n) => latPair α Vᶜ i' j') (smallInd x) (fun V => (smallInd_mem_unit x V).1) (c := N * c)
    (posSemidef_sum_sub_patOp (α := α) (q := q) hq1 x i' j') s1
  rw [← hN] at s2
  have s3 : N * (N * c) ≤ Real.exp (-(n / 2)) ^ 2 := by
    have h1 : N * N ≤ Real.exp (n / 8) * Real.exp (n / 8) :=
      mul_le_mul hN2 hN2 (by linarith only [hN1]) (Real.exp_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 hc0.le
    have h3 : Real.exp (n / 8) * Real.exp (n / 8) * c = Real.exp (-(n / 2)) ^ 2 := by
      rw [hc, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h3] at h2
    linarith only [h2]
  have s4 : Real.exp (-(n / 2)) ^ 2 • (1 : SecOp n q (r + 1) (r' + 1) α) -
      patOp α i j (smallInd x) * patOp α i' j' (smallInd x) * patOp α i j (smallInd x) =
      (Real.exp (-(n / 2)) ^ 2 - N * (N * c)) • (1 : SecOp n q (r + 1) (r' + 1) α) +
        ((N * (N * c)) • (1 : SecOp n q (r + 1) (r' + 1) α) -
          patOp α i j (smallInd x) * patOp α i' j' (smallInd x) * patOp α i j (smallInd x)) := by
    rw [sub_smul]
    abel
  rw [s4]
  exact (PosSemidef.one.smul (sub_nonneg.2 s3)).add s2

end Small

/-! ## Operators on the copies alone -/

section Copies

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype ι] in
theorem dropU_smul_one_sub (c : ℝ) (M : Matrix (ι × Unit) (ι × Unit) ℂ) :
    Ops.dropU (c • (1 : Matrix (ι × Unit) (ι × Unit) ℂ) - M) = c • (1 : Matrix ι ι ℂ) - Ops.dropU M := by
  ext x y
  simp [Ops.dropU, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
theorem smul_sum_sub_kron_one {J : Type*} [Fintype J] (R : J → Matrix ι ι ℂ) (P : Matrix ι ι ℂ) :
    ((2 : ℝ) • ∑ a, R a - P) ⊗ₖ (1 : Matrix α α ℂ) =
      (2 : ℝ) • (∑ a, (R a ⊗ₖ (1 : Matrix α α ℂ))) - P ⊗ₖ (1 : Matrix α α ℂ) := by
  ext ⟨x, s⟩ ⟨x', s'⟩
  change ((2 : ℝ) • ∑ a, R a - P) x x' * (1 : Matrix α α ℂ) s s' =
    ((2 : ℝ) • (∑ a, (R a ⊗ₖ (1 : Matrix α α ℂ)))) (x, s) (x', s') - P x x' * (1 : Matrix α α ℂ) s s'
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply, sub_mul,
    smul_mul_assoc, Finset.sum_mul]
  rfl

omit [Fintype ι] [Fintype α] in
theorem one_sub_kron_one (P : Matrix ι ι ℂ) :
    (1 - P) ⊗ₖ (1 : Matrix α α ℂ) = 1 - P ⊗ₖ (1 : Matrix α α ℂ) := by
  have h1 : (1 : Matrix (ι × α) (ι × α) ℂ) = (1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix α α ℂ) := one_kronecker_one.symm
  rw [h1]
  ext ⟨x, s⟩ ⟨x', s'⟩
  change (1 - P) x x' * (1 : Matrix α α ℂ) s s' =
    (1 : Matrix ι ι ℂ) x x' * (1 : Matrix α α ℂ) s s' - P x x' * (1 : Matrix α α ℂ) s s'
  rw [Matrix.sub_apply, sub_mul]

end Copies

section SmallProj

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- A pattern operator is the identity on the reference. -/
theorem patOp_eq_kron (i : Fin (r + 1)) (j : Fin (r' + 1)) (F : Finset (Fin n) → ℝ) :
    patOp (q := q) α i j F = Ops.dropU (patOp Unit i j F) ⊗ₖ (1 : Matrix α α ℂ) := by
  obtain ⟨c, hc⟩ := exists_disj_coeff F
  have h1 : patOp (q := q) α i j F = ∑ S, c S • latPair α S i j := patOp_eq_sum i j hc
  have h2 : patOp (q := q) Unit i j F = ∑ S, c S • latPair Unit S i j := patOp_eq_sum i j hc
  rw [h1, h2]
  ext ⟨x, s⟩ ⟨x', s'⟩
  change (∑ S, c S • latPair (q := q) α S i j) (x, s) (x', s') =
    (∑ S, c S • latPair (q := q) Unit S i j) (x, ()) (x', ()) * (1 : Matrix α α ℂ) s s'
  rw [Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h3 := congrFun (congrFun (latPair_eq_kron_unit (α := α) (q := q) S i j) (x, s)) (x', s')
  calc c S • latPair (q := q) α S i j (x, s) (x', s')
      = c S • (latPair (q := q) Unit S i j (x, ()) (x', ()) * (1 : Matrix α α ℂ) s s') := congrArg (fun z => c S • z) h3
    _ = c S • latPair (q := q) Unit S i j (x, ()) (x', ()) * (1 : Matrix α α ℂ) s s' := (smul_mul_assoc _ _ _).symm

/-- The projection onto the small patterns of the pair `a`, on the copies alone. -/
def smallProj (x : ℝ) (a : Fin (r + 1) × Fin (r' + 1)) : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ :=
  Ops.dropU (patOp Unit a.1 a.2 (smallInd x))

omit [Fintype α] in
theorem smallProj_kron (x : ℝ) (a : Fin (r + 1) × Fin (r' + 1)) :
    smallProj (n := n) (q := q) x a ⊗ₖ (1 : Matrix α α ℂ) = patOp α a.1 a.2 (smallInd x) :=
  (patOp_eq_kron a.1 a.2 (smallInd x)).symm

theorem conjTranspose_smallProj (x : ℝ) (a : Fin (r + 1) × Fin (r' + 1)) :
    (smallProj (n := n) (q := q) x a)ᴴ = smallProj x a := by
  unfold smallProj
  rw [Ops.dropU_conjTranspose, conjTranspose_patOp]

theorem smallProj_mul_self (hq : 1 ≤ q) (x : ℝ) (a : Fin (r + 1) × Fin (r' + 1)) :
    smallProj (n := n) (q := q) x a * smallProj x a = smallProj x a := by
  unfold smallProj
  rw [← Ops.dropU_mul, patOp_mul a.1 a.2 hq]
  exact congrArg (fun F => Ops.dropU (patOp Unit a.1 a.2 F)) (funext fun V => smallInd_mul_self x V)

theorem smallProj_pair (hq : 2 ≤ q) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ n / 64) {a b : Fin (r + 1) × Fin (r' + 1)}
    (hab : a ≠ b) : smallProj (n := n) (q := q) x a * smallProj x b = smallProj x b * smallProj x a ∨
      (Real.exp (-(n / 2)) ^ 2 • (1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) -
        smallProj x a * smallProj x b * smallProj x a).PosSemidef := by
  have key : ((a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)) →
      (Real.exp (-(n / 2)) ^ 2 • (1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) -
        smallProj x a * smallProj x b * smallProj x a).PosSemidef := by
    intro h
    have h1 := (posSemidef_patOp_sandwich (α := Unit) (q := q) hq hx0 hx h).submatrix
      fun y : PReg n q (r + 1) (r' + 1) => (y, ())
    have h2 : Ops.dropU (Real.exp (-(n / 2)) ^ 2 • (1 : SecOp n q (r + 1) (r' + 1) Unit) -
        patOp Unit a.1 a.2 (smallInd x) * patOp Unit b.1 b.2 (smallInd x) * patOp Unit a.1 a.2 (smallInd x)) =
        Real.exp (-(n / 2)) ^ 2 • (1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) -
          smallProj x a * smallProj x b * smallProj x a := by
      unfold smallProj
      rw [dropU_smul_one_sub, Ops.dropU_mul, Ops.dropU_mul]
    rw [← h2]
    exact h1
  by_cases hi : a.1 = b.1
  · by_cases hj : a.2 = b.2
    · exact absurd (Prod.ext hi hj) hab
    · exact Or.inr (key (Or.inl ⟨hi, hj⟩))
  · by_cases hj : a.2 = b.2
    · exact Or.inr (key (Or.inr ⟨hi, hj⟩))
    · refine Or.inl ?_
      unfold smallProj
      rw [← Ops.dropU_mul, ← Ops.dropU_mul]
      exact congrArg Ops.dropU (patOp_comm (α := Unit) (le_trans one_le_two hq) hi hj (smallInd x) (smallInd x)).eq

/-- On a large region the pair projection lies below the small patterns. -/
theorem patOp_smallInd_mul_latPair (hq : 1 ≤ q) {x : ℝ} {V : Finset (Fin n)} (hV : ((Vᶜ).card : ℝ) ≤ x) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : patOp (q := q) α i j (smallInd x) * latPair α V i j = latPair α V i j := by
  rw [← patOp_disjoint i j V, patOp_mul i j hq]
  refine congrArg (patOp α i j) (funext fun W => ?_)
  by_cases hW : Disjoint W V
  · have h2 : (W.card : ℝ) ≤ x :=
      le_trans (Nat.cast_le.2 (Finset.card_le_card (Finset.subset_compl_iff_disjoint_right.2 hW))) hV
    have h3 : smallInd x W = 1 := ite_eq_left h2
    rw [h3, one_mul]
  · rw [ite_eq_right hW, mul_zero]

end SmallProj

variable {n q r r' : ℕ}

/-- `P` is a projection onto the operators that are not `x`-typical. -/
structure IsTrunc (x : ℝ) (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) : Prop where
  herm : Pᴴ = P
  idem : P * P = P
  mul_latPair : ∀ (α : Type) [Fintype α] [DecidableEq α] (V : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
    ((Vᶜ).card : ℝ) ≤ x → (P ⊗ₖ (1 : Matrix α α ℂ)) * latPair α V i j = latPair α V i j
  mul_typ : ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : SecOp n q (r + 1) (r' + 1) α), Typ x Y →
    (P ⊗ₖ (1 : Matrix α α ℂ)) * Y = 0
  trace_le : ∀ (α : Type) [Fintype α] [DecidableEq α] (W : SecOp n q (r + 1) (r' + 1) α), W.PosSemidef →
    ((P ⊗ₖ (1 : Matrix α α ℂ)) * W).trace.re ≤ 2 * ∑ i, ∑ j, (patOp α i j (smallInd x) * W).trace.re

/-- The projection from the lemma on projections has the properties of `IsTrunc`. -/
theorem isTrunc_of_projection (hq : 1 ≤ q) {x : ℝ}
    {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ} (hPh : Pᴴ = P) (hPP : P * P = P)
    (hPR : ∀ a, P * smallProj x a = smallProj x a)
    (hP0 : ∀ (κ : Type) [Fintype κ] (Y : Matrix (PReg n q (r + 1) (r' + 1)) κ ℂ),
      (∀ a : Fin (r + 1) × Fin (r' + 1), smallProj (n := n) (q := q) x a * Y = 0) → P * Y = 0)
    (hPle : ((2 : ℝ) • ∑ a : Fin (r + 1) × Fin (r' + 1), smallProj x a - P).PosSemidef) : IsTrunc x P where
  herm := hPh
  idem := hPP
  mul_latPair := by
    intro α _ _ V i j hV
    have h1 := patOp_smallInd_mul_latPair (α := α) (q := q) hq hV i j
    have h2 : (P ⊗ₖ (1 : Matrix α α ℂ)) * patOp α i j (smallInd x) = patOp α i j (smallInd x) := by
      have h3 : smallProj (n := n) (q := q) x (i, j) ⊗ₖ (1 : Matrix α α ℂ) = patOp α i j (smallInd x) :=
        smallProj_kron x (i, j)
      rw [← h3, ← mul_kronecker_mul, hPR, Matrix.one_mul]
    calc (P ⊗ₖ (1 : Matrix α α ℂ)) * latPair α V i j
        = (P ⊗ₖ (1 : Matrix α α ℂ)) * (patOp α i j (smallInd x) * latPair α V i j) := by rw [h1]
      _ = (P ⊗ₖ (1 : Matrix α α ℂ)) * patOp α i j (smallInd x) * latPair α V i j := (Matrix.mul_assoc _ _ _).symm
      _ = latPair α V i j := by rw [h2, h1]
  mul_typ := by
    intro α _ _ Y hY
    obtain ⟨Y', hY'⟩ : ∃ Y' : Matrix (PReg n q (r + 1) (r' + 1)) (α × (PReg n q (r + 1) (r' + 1) × α)) ℂ,
        ∀ x s p, Y' x (s, p) = Y (x, s) p := ⟨Matrix.of fun x p => Y (x, p.1) p.2, fun _ _ _ => rfl⟩
    have h1 : ∀ (A : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) (x : PReg n q (r + 1) (r' + 1))
        (s : α) (p : PReg n q (r + 1) (r' + 1) × α), (A * Y') x (s, p) = ((A ⊗ₖ (1 : Matrix α α ℂ)) * Y) (x, s) p := by
      intro A x s p
      rw [Ops.kronOne_mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x' _ => by rw [hY']
    have h2 : P * Y' = 0 := by
      refine hP0 _ Y' fun a => ?_
      have h3 : (smallProj x a ⊗ₖ (1 : Matrix α α ℂ)) * Y = 0 := by
        rw [smallProj_kron]
        exact (typ_iff_patOp hq).1 hY a.1 a.2
      ext x ⟨s, p⟩
      exact (h1 _ x s p).trans (congrFun (congrFun h3 (x, s)) p)
    ext ⟨x, s⟩ p
    exact (h1 P x s p).symm.trans (congrFun (congrFun h2 x) (s, p))
  trace_le := by
    intro α _ _ W hW
    have h1 := Rqc.re_trace_mul_nonneg (hPle.kronecker (PosSemidef.one (n := α) (R := ℂ))) hW
    rw [smul_sum_sub_kron_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.sum_mul, trace_sub, trace_smul, trace_sum,
      Complex.sub_re, Complex.smul_re, Complex.re_sum, smul_eq_mul] at h1
    have h2 : ∑ a : Fin (r + 1) × Fin (r' + 1), ((smallProj x a ⊗ₖ (1 : Matrix α α ℂ)) * W).trace.re =
        ∑ i, ∑ j, (patOp α i j (smallInd x) * W).trace.re := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [smallProj_kron]
    rw [h2] at h1
    linarith only [h1]

/-- **The projection exists** for `δ ≤ 1/64` and `n ≥ 4 (r + 1) (r' + 1)`. -/
theorem exists_isTrunc_of_le {q : ℕ} (hq : 2 ≤ q) {r r' n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 64)
    (hn : (r + 1) * (r' + 1) * 4 ≤ n) :
    ∃ P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ, IsTrunc (δ * n) P := by
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx0 : 0 ≤ δ * n := mul_nonneg hδ.le hn0
  have hx1 : δ * n ≤ n / 64 := by
    have h := mul_le_mul_of_nonneg_right hδ1 hn0
    linarith only [h]
  have hcard : Real.exp (-((n : ℝ) / 2)) * Fintype.card (Fin (r + 1) × Fin (r' + 1)) ≤ 1 / 2 := by
    have h1 : (Fintype.card (Fin (r + 1) × Fin (r' + 1)) : ℝ) * 4 ≤ n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast hn
    have h3 := Real.add_one_le_exp ((n : ℝ) / 2)
    have h4 : (Fintype.card (Fin (r + 1) × Fin (r' + 1)) : ℝ) * 2 ≤ 1 * Real.exp ((n : ℝ) / 2) := by
      linarith only [h1, h3]
    rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) two_pos]
    exact h4
  obtain ⟨P, hPh, hPP, hPR, hP0, hPle⟩ := posSemidef_two_smul_sum_sub
    (fun a : Fin (r + 1) × Fin (r' + 1) => smallProj (n := n) (q := q) (δ * n) a) (fun a => conjTranspose_smallProj _ a)
    (fun a => smallProj_mul_self hq1 _ a) (Real.exp_nonneg _) hcard (fun a b hab => smallProj_pair hq hx0 hx1 hab)
  exact ⟨P, isTrunc_of_projection hq1 hPh hPP hPR hP0 hPle⟩

/-- The projection exists for small `δ` and large `n`. -/
theorem exists_isTrunc {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ, IsTrunc (δ * n) P :=
  ⟨1 / 64, by norm_num, fun _ hδ hδ1 => ⟨(r + 1) * (r' + 1) * 4, fun _ hn => exists_isTrunc_of_le hq hδ hδ1 hn⟩⟩

/-! ## Compression with a projection -/

section Compress

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_compress {E : Matrix ι ι ℂ} (hE2 : E * E = E) (W : Matrix ι ι ℂ) :
    ((1 - E) * W * (1 - E)).trace = W.trace - (E * W).trace := by
  have h1 : (1 - E) * (1 - E) = 1 - E := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hE2, sub_self, sub_zero]
  calc ((1 - E) * W * (1 - E)).trace = ((1 - E) * ((1 - E) * W)).trace := trace_mul_comm _ _
    _ = ((1 - E) * W).trace := by rw [← Matrix.mul_assoc, h1]
    _ = W.trace - (E * W).trace := by rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]

theorem hsN_one_sub_mul_le {E : Matrix ι ι ℂ} (hE : Eᴴ = E) (hE2 : E * E = E) (X : Matrix ι ι ℂ) :
    hsN ((1 - E) * X) ≤ hsN X := by
  have a1 : (E * X)ᴴ * (E * X) = Xᴴ * (E * X) := by
    rw [conjTranspose_mul, hE, Matrix.mul_assoc, ← Matrix.mul_assoc E E X, hE2]
  have a2 : (1 - E) * X = X - E * X := by rw [Matrix.sub_mul, Matrix.one_mul]
  have a3 : (E * X)ᴴ * X = Xᴴ * (E * X) := by rw [conjTranspose_mul, hE, Matrix.mul_assoc]
  have a4 : ((1 - E) * X)ᴴ * ((1 - E) * X) = Xᴴ * X - (E * X)ᴴ * (E * X) := by
    rw [a2, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, a1, a3, sub_self, sub_zero]
  have h : hsN ((1 - E) * X) = hsN X - hsN (E * X) := by
    unfold hsN
    rw [a4, trace_sub, Complex.sub_re]
  have h0 := hsN_nonneg (E * X)
  linarith only [h, h0]

theorem hsN_mul_one_sub_le {E : Matrix ι ι ℂ} (hE : Eᴴ = E) (hE2 : E * E = E) (X : Matrix ι ι ℂ) :
    hsN (X * (1 - E)) ≤ hsN X := by
  have h1 : (X * (1 - E))ᴴ = (1 - E) * Xᴴ := by rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hE]
  rw [← Ops.hsN_conjTranspose (X * (1 - E)), h1, ← Ops.hsN_conjTranspose X]
  exact hsN_one_sub_mul_le hE hE2 Xᴴ

/-- The norm of `y E S` for a projection `E` and a reflection `S`. -/
theorem hsN_mul_proj_mul {E S : Matrix ι ι ℂ} (hE : Eᴴ = E) (hE2 : E * E = E) (hS : Sᴴ = S) (hSS : S * S = 1)
    (y : Matrix ι ι ℂ) : hsN (y * E * S) = (E * (yᴴ * y)).trace.re := by
  have h : ((y * E * S)ᴴ * (y * E * S)).trace = (E * (yᴴ * y)).trace := by
    calc ((y * E * S)ᴴ * (y * E * S)).trace = (S * (E * (yᴴ * y) * E * S)).trace := by
          rw [conjTranspose_mul, conjTranspose_mul, hS, hE]
          simp only [Matrix.mul_assoc]
      _ = (E * (yᴴ * y) * E * S * S).trace := trace_mul_comm _ _
      _ = (E * (yᴴ * y) * E).trace := by rw [Matrix.mul_assoc _ S S, hSS, Matrix.mul_one]
      _ = (E * (E * (yᴴ * y))).trace := trace_mul_comm _ _
      _ = (E * (yᴴ * y)).trace := by rw [← Matrix.mul_assoc, hE2]
  exact congrArg Complex.re h

/-- Cauchy–Schwarz for the error of a compression, tested with a reflection `S`. -/
theorem re_trace_mul_sub_compress_le {E S W : Matrix ι ι ℂ} (hE : Eᴴ = E) (hE2 : E * E = E) (hS : Sᴴ = S)
    (hSS : S * S = 1) (hW : W.PosSemidef) {ε : ℝ} (h : (E * W).trace.re ≤ ε) :
    (S * (W - (1 - E) * W * (1 - E))).trace.re ≤ 2 * √(ε * W.trace.re) := by
  obtain ⟨y, hy⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hW
  have hE0 : 0 ≤ (E * W).trace.re := Rqc.re_trace_mul_nonneg (Rqc.posSemidef_of_proj hE hE2) hW
  have hε : 0 ≤ ε := hE0.trans h
  have hW0 : 0 ≤ W.trace.re := (Complex.nonneg_iff.1 hW.trace_nonneg).1
  have hF : (1 - E)ᴴ = 1 - E := by rw [conjTranspose_sub, conjTranspose_one, hE]
  have hF2 : (1 - E) * (1 - E) = 1 - E := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hE2, sub_self, sub_zero]
  have hFW : ((1 - E) * W).trace.re ≤ W.trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
    linarith only [hE0]
  have n1 : hsN (y * E * S) ≤ ε := by
    rw [hsN_mul_proj_mul hE hE2 hS hSS, ← hy]
    exact h
  have n2 : hsN y = W.trace.re := by
    unfold hsN
    rw [← hy]
  have n3 : hsN (y * (1 - E) * S) ≤ W.trace.re := by
    rw [hsN_mul_proj_mul hF hF2 hS hSS, ← hy]
    exact hFW
  have n4 : hsN (y * E) ≤ ε := by
    have h1 := hsN_mul_proj_mul (S := 1) hE hE2 conjTranspose_one (Matrix.one_mul 1) y
    rw [Matrix.mul_one, ← hy] at h1
    exact h1.le.trans h
  have hs : ∀ a b : Matrix ι ι ℂ, ∀ s t : ℝ, hsN a ≤ s → hsN b ≤ t → 0 ≤ s → (aᴴ * b).trace.re ≤ √(s * t) := by
    intro a b s t ha hb hs0
    have h1 : hsNorm a * hsNorm b = √(hsN a * hsN b) := (Real.sqrt_mul (hsN_nonneg a) (hsN b)).symm
    calc (aᴴ * b).trace.re ≤ |(aᴴ * b).trace.re| := le_abs_self _
      _ ≤ hsNorm a * hsNorm b := abs_re_trace_le a b
      _ = √(hsN a * hsN b) := h1
      _ ≤ √(s * t) := Real.sqrt_le_sqrt (mul_le_mul ha hb (hsN_nonneg b) hs0)
  have m1 := hs _ _ _ _ n1 n2.le hε
  have m2 := hs _ _ _ _ n3 n4 hW0
  have e1 : (y * E * S)ᴴ * y = S * (E * W) := by
    rw [conjTranspose_mul, conjTranspose_mul, hS, hE, hy]
    simp only [Matrix.mul_assoc]
  have e2 : (y * (1 - E) * S)ᴴ * (y * E) = S * ((1 - E) * W * E) := by
    rw [conjTranspose_mul, conjTranspose_mul, hS, hF, hy]
    simp only [Matrix.mul_assoc]
  have e3 : W - (1 - E) * W * (1 - E) = E * W + (1 - E) * W * E := by
    have k1 : (1 - E) * W * (1 - E) = (1 - E) * W - (1 - E) * W * E := by rw [Matrix.mul_sub, Matrix.mul_one]
    have k2 : (1 - E) * W = W - E * W := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [k1, k2]
    abel
  rw [e1] at m1
  rw [e2, mul_comm (W.trace.re) ε] at m2
  rw [e3, Matrix.mul_add, trace_add, Complex.add_re]
  linarith only [m1, m2]

end Compress

/-! ## Vectors of the reference -/

section Reference

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem traceOut_mul_kron_one (A : Matrix ι ι ℂ) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    traceOut (X * (A ⊗ₖ (1 : Matrix κ κ ℂ))) = traceOut ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * X) := by
  ext a b
  have h1 : traceOut (X * (A ⊗ₖ (1 : Matrix κ κ ℂ))) a b = ∑ x, ∑ y, X (x, a) (y, b) * A y x :=
    Finset.sum_congr rfl fun x _ => Ops.mul_kronOne_apply A X (x, a) x b
  have h2 : traceOut ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * X) a b = ∑ x, ∑ y, A x y * X (y, a) (x, b) :=
    Finset.sum_congr rfl fun x _ => Ops.kronOne_mul_apply A X x a (x, b)
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _

omit [DecidableEq ι] [DecidableEq κ] in
/-- The compression of an operator with a vector of the reference, as a trace. -/
theorem trace_mul_quad_kron (M : Matrix ι ι ℂ) (Y : Matrix (ι × κ) (ι × κ) ℂ) (v : κ → ℂ) :
    (M * Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b).trace =
      ((M ⊗ₖ vecMulVec v (star v)) * Y).trace := by
  have h1 : ∀ x, (M * Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b) x x =
      ∑ x', ∑ a, ∑ b, M x x' * (star (v a) * Y (x', a) (x, b) * v b) := by
    intro x
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x' _ => ?_
    change M x x' * ∑ a, ∑ b, star (v a) * Y (x', a) (x, b) * v b = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  have h2 : ∀ x b, ((M ⊗ₖ vecMulVec v (star v)) * Y) (x, b) (x, b) =
      ∑ x', ∑ a, M x x' * (v b * star (v a)) * Y (x', a) (x, b) := by
    intro x b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  change ∑ x, (M * Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b) x x =
    ∑ p : ι × κ, ((M ⊗ₖ vecMulVec v (star v)) * Y) p p
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h1 x, Finset.sum_congr rfl fun b _ => h2 x b]
  calc ∑ x', ∑ a, ∑ b, M x x' * (star (v a) * Y (x', a) (x, b) * v b)
      = ∑ x', ∑ b, ∑ a, M x x' * (star (v a) * Y (x', a) (x, b) * v b) :=
        Finset.sum_congr rfl fun x' _ => Finset.sum_comm
    _ = ∑ b, ∑ x', ∑ a, M x x' * (star (v a) * Y (x', a) (x, b) * v b) := Finset.sum_comm
    _ = ∑ b, ∑ x', ∑ a, M x x' * (v b * star (v a)) * Y (x', a) (x, b) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq κ] in
theorem trace_quad_kron (Y : Matrix (ι × κ) (ι × κ) ℂ) (v : κ → ℂ) :
    (Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b).trace =
      (((1 : Matrix ι ι ℂ) ⊗ₖ vecMulVec v (star v)) * Y).trace := by
  have h := trace_mul_quad_kron 1 Y v
  rwa [Matrix.one_mul] at h

theorem trace_kron_gram (M : Matrix ι ι ℂ) (g : Matrix κ κ ℂ) (Z : Matrix (ι × κ) (ι × κ) ℂ) :
    ((M ⊗ₖ (gᴴ * g)) * Z).trace = ((M ⊗ₖ (1 : Matrix κ κ ℂ)) *
      (((1 : Matrix ι ι ℂ) ⊗ₖ g) * Z * ((1 : Matrix ι ι ℂ) ⊗ₖ g)ᴴ)).trace := by
  obtain ⟨G, hG⟩ : ∃ G : Matrix (ι × κ) (ι × κ) ℂ, G = (1 : Matrix ι ι ℂ) ⊗ₖ g := ⟨_, rfl⟩
  have h1 : M ⊗ₖ (gᴴ * g) = Gᴴ * (M ⊗ₖ (1 : Matrix κ κ ℂ)) * G := by
    rw [hG, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  rw [← hG, h1]
  calc (Gᴴ * (M ⊗ₖ (1 : Matrix κ κ ℂ)) * G * Z).trace = (Gᴴ * ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * G * Z)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * G * Z * Gᴴ).trace := trace_mul_comm _ _
    _ = ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * (G * Z * Gᴴ)).trace := by simp only [Matrix.mul_assoc]

end Reference

/-! ## The truncation -/

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The part of `W` on the typical space. -/
def truncOut (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) (W : SecOp n q (r + 1) (r' + 1) α) :
    SecOp n q (r + 1) (r' + 1) α :=
  ((1 - P) ⊗ₖ (1 : Matrix α α ℂ)) * W * ((1 - P) ⊗ₖ (1 : Matrix α α ℂ))

variable {x : ℝ} {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ}

theorem truncOut_eq (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ)
    (W : SecOp n q (r + 1) (r' + 1) α) :
    truncOut P W = (1 - P ⊗ₖ (1 : Matrix α α ℂ)) * W * (1 - P ⊗ₖ (1 : Matrix α α ℂ)) := by
  unfold truncOut
  rw [one_sub_kron_one]

omit [Fintype α] in
variable (α) in
theorem IsTrunc.kron_herm (hP : IsTrunc x P) : (P ⊗ₖ (1 : Matrix α α ℂ))ᴴ = P ⊗ₖ (1 : Matrix α α ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, hP.herm]

variable (α) in
theorem IsTrunc.kron_idem (hP : IsTrunc x P) :
    (P ⊗ₖ (1 : Matrix α α ℂ)) * (P ⊗ₖ (1 : Matrix α α ℂ)) = P ⊗ₖ (1 : Matrix α α ℂ) := by
  rw [← mul_kronecker_mul, hP.idem, Matrix.one_mul]

theorem IsTrunc.re_trace_nonneg (hP : IsTrunc x P) {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef) :
    0 ≤ ((P ⊗ₖ (1 : Matrix α α ℂ)) * W).trace.re :=
  Rqc.re_trace_mul_nonneg (Rqc.posSemidef_of_proj (hP.kron_herm α) (hP.kron_idem α)) hW

theorem posSemidef_truncOut (hP : IsTrunc x P) {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef) :
    (truncOut P W).PosSemidef := by
  have h1 := hW.mul_mul_conjTranspose_same (1 - P ⊗ₖ (1 : Matrix α α ℂ))
  rw [conjTranspose_sub, conjTranspose_one, hP.kron_herm α] at h1
  rw [truncOut_eq]
  exact h1

theorem typ_truncOut (hP : IsTrunc x P) (W : SecOp n q (r + 1) (r' + 1) α) : Typ x (truncOut P W) := by
  intro V i j hV
  have h1 := congrArg conjTranspose (hP.mul_latPair α V i j hV)
  rw [conjTranspose_mul, conjTranspose_latPair, hP.kron_herm α] at h1
  have h2 : latPair α V i j * (1 - P ⊗ₖ (1 : Matrix α α ℂ)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_self]
  rw [truncOut_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.zero_mul]

theorem hsN_truncOut_le (hP : IsTrunc x P) (W : SecOp n q (r + 1) (r' + 1) α) : hsN (truncOut P W) ≤ hsN W := by
  rw [truncOut_eq]
  exact (hsN_mul_one_sub_le (hP.kron_herm α) (hP.kron_idem α) _).trans
    (hsN_one_sub_mul_le (hP.kron_herm α) (hP.kron_idem α) W)

theorem re_trace_truncOut_le (hP : IsTrunc x P) {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef) :
    (truncOut P W).trace.re ≤ W.trace.re := by
  have h := hP.re_trace_nonneg hW
  rw [truncOut_eq, trace_compress (hP.kron_idem α), Complex.sub_re]
  linarith only [h]

/-- The truncation does not increase the reduced operator on the reference. -/
theorem hsN_traceOut_truncOut_le (hP : IsTrunc x P) {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef) :
    hsN (traceOut (truncOut P W)) ≤ hsN (traceOut W) := by
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP.idem, sub_self, sub_zero]
  have h1 : traceOut (truncOut P W) = traceOut (((1 - P) ⊗ₖ (1 : Matrix α α ℂ)) * W) := by
    unfold truncOut
    rw [traceOut_mul_kron_one, ← Matrix.mul_assoc, ← kron_one_mul, hQ2]
  have h2 := hsN_traceOut_le_of_forall (posSemidef_one_sub_of_proj hP.herm hP.idem) hW zero_le_one fun v => by
    have h3 := Rqc.re_trace_mul_nonneg
      ((Rqc.posSemidef_of_proj hP.herm hP.idem).kronecker (posSemidef_vecMulVec_self_star v)) hW
    rw [← trace_mul_quad_kron] at h3
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, one_mul]
    linarith only [h3]
  rw [one_pow, one_mul] at h2
  rw [h1]
  exact h2

theorem refNorm_pT_truncOut_le (hq : 1 ≤ q) (hP : IsTrunc x P) {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef) :
    refNorm (pT (truncOut P W)) ≤ refNorm (pT W) := by
  have h1 := hsN_traceOut_truncOut_le hP hW
  rw [hsN_traceOut_eq_refNorm hq, hsN_traceOut_eq_refNorm hq] at h1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 := le_of_mul_le_mul_left h1 (pow_pos hq0 _)
  have h3 : 0 ≤ refNorm (pT W) := hsNorm_nonneg _
  exact (pow_le_pow_iff_left₀ (hsNorm_nonneg _) h3 two_ne_zero).1 h2

/-- **The error of the truncation** in trace norm. -/
theorem traceNorm_sub_truncOut_le (hP : IsTrunc x P) {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef) {ε : ℝ}
    (h : ((P ⊗ₖ (1 : Matrix α α ℂ)) * W).trace.re ≤ ε) :
    ApproxDesign.traceNorm (W - truncOut P W) ≤ 2 * √(ε * W.trace.re) := by
  obtain ⟨S, hS, hSS, htr⟩ := ApproxDesign.exists_sign_eq_traceNorm
    (hW.isHermitian.sub (posSemidef_truncOut hP hW).isHermitian)
  rw [← htr, truncOut_eq]
  exact re_trace_mul_sub_compress_le (hP.kron_herm α) (hP.kron_idem α) hS hSS hW h

/-- **The weight of `P` after a circuit** that starts from an `x'`-typical operator. -/
theorem re_trace_trunc_le (hq : 2 ≤ q) (hP : IsTrunc x P) {x' κ : ℝ} {T : ℕ}
    (hκ : ∀ V : Finset (Fin n), x' < (V.card : ℝ) → (StrongDesign.layerOp q)^[T] (smallInd x) V ≤ κ)
    {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Y.PosSemidef) (hT : Typ x' Y) :
    ((P ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n T Y).trace.re ≤
      2 * ((r + 1) * (r' + 1)) * κ * Y.trace.re := by
  have h1 := hP.trace_le α _ (posSemidef_matchOut (r + 1) (r' + 1) α T hY)
  have h2 : ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1),
      (patOp α i j (smallInd x) * matchOut (r + 1) (r' + 1) α n T Y).trace.re ≤
        ∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), κ * Y.trace.re := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [re_trace_patOp_mul_matchOut i j hq]
    exact re_trace_patOp_mul_le i j (le_trans one_le_two hq) hκ hY hT
  have h3 : ∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), κ * Y.trace.re = ((r + 1) * (r' + 1)) * (κ * Y.trace.re) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h3] at h2
  calc ((P ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n T Y).trace.re
      ≤ 2 * (((r + 1) * (r' + 1)) * (κ * Y.trace.re)) := h1.trans (mul_le_mul_of_nonneg_left h2 two_pos.le)
    _ = 2 * ((r + 1) * (r' + 1)) * κ * Y.trace.re := by ring

section Channel

variable {p p' : ℕ}

theorem haarCE_one_kron (g : Matrix α α ℂ) :
    haarCE p p' α ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) =
      (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  rw [coe_parRepA, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

theorem trace_matchOut_eq (T : ℕ) (X : SecOp n q p p' α) : (matchOut p p' α n T X).trace = X.trace := by
  have h1 := (isCondExp_haarCE p p' α).trace (matchOut p p' α n T X)
  have h2 := (isCondExp_haarCE p p' α).trace X
  rw [haarCE_matchOut, h2] at h1
  exact h1.symm

end Channel

/-- The same for the reduced operator on the reference. -/
theorem hsN_traceOut_trunc_le (hq : 2 ≤ q) (hP : IsTrunc x P) {x' κ : ℝ} (hκ0 : 0 ≤ κ) {T : ℕ}
    (hκ : ∀ V : Finset (Fin n), x' < (V.card : ℝ) → (StrongDesign.layerOp q)^[T] (smallInd x) V ≤ κ)
    {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Y.PosSemidef) (hT : Typ x' Y) :
    hsN (traceOut ((P ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n T Y)) ≤
      (2 * ((r + 1) * (r' + 1)) * κ) ^ 2 * hsN (traceOut Y) := by
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  have hc : (0 : ℝ) ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * κ := by positivity
  have h1 := hsN_traceOut_le_of_forall (Rqc.posSemidef_of_proj hP.herm hP.idem)
    (posSemidef_matchOut (r + 1) (r' + 1) α T hY) hc fun v => by
      obtain ⟨g, hg⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef (posSemidef_vecMulVec_self_star v)
      obtain ⟨G, hG⟩ : ∃ G : SecOp n q (r + 1) (r' + 1) α,
          G = (1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g := ⟨_, rfl⟩
      have hGf : haarCE (r + 1) (r' + 1) α G = G := by
        rw [hG]
        exact haarCE_one_kron g
      have hGf' : haarCE (r + 1) (r' + 1) α Gᴴ = Gᴴ := by
        rw [hG, conjTranspose_kronecker, conjTranspose_one]
        exact haarCE_one_kron gᴴ
      have hout : G * matchOut (r + 1) (r' + 1) α n T Y * Gᴴ = matchOut (r + 1) (r' + 1) α n T (G * Y * Gᴴ) :=
        (matchOut_mul_mul_of_haarCE_fixed (r + 1) (r' + 1) α T hGf hGf' Y).symm
      have hYG : (G * Y * Gᴴ).PosSemidef := hY.mul_mul_conjTranspose_same G
      have hTG : Typ x' (G * Y * Gᴴ) := by
        rw [hG]
        exact Typ.mul_right (Typ.ref_mul hq1 hT g) _
      have h2 := re_trace_trunc_le hq hP hκ hYG hTG
      have e1 : (P * Matrix.of fun x y => ∑ a, ∑ b, star (v a) *
          matchOut (r + 1) (r' + 1) α n T Y (x, a) (y, b) * v b).trace =
          ((P ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n T (G * Y * Gᴴ)).trace := by
        rw [trace_mul_quad_kron, hg, trace_kron_gram, ← hG, hout]
      have e2 : (Matrix.of fun x y => ∑ a, ∑ b, star (v a) *
          matchOut (r + 1) (r' + 1) α n T Y (x, a) (y, b) * v b).trace = (G * Y * Gᴴ).trace := by
        rw [trace_quad_kron, hg, trace_kron_gram, ← hG, hout, one_kronecker_one, Matrix.one_mul, trace_matchOut_eq]
      rw [← e1, ← e2] at h2
      exact h2
  have h3 : hsN (traceOut (matchOut (r + 1) (r' + 1) α n T Y)) = hsN (traceOut Y) := by
    rw [hsN_traceOut_eq_refNorm hq1, refNorm_pT_matchOut hq1, ← hsN_traceOut_eq_refNorm hq1]
  rw [h3] at h1
  exact h1

/-- **A typical operator stays typical**, up to an exponentially small weight. -/
theorem exists_trunc_small {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ (n T : ℕ) (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ)
      (α : Type) [Fintype α] [DecidableEq α] (Y : SecOp n q (r + 1) (r' + 1) α), n₀ ≤ n → Even n →
      (T : ℝ) ≤ Real.exp (c * n) → IsTrunc (δ * n) P → Y.PosSemidef → Typ (δ * n) Y →
        ((P ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n T Y).trace.re ≤ Real.exp (-c * n) * Y.trace.re ∧
          hsN (traceOut ((P ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n T Y)) ≤
            Real.exp (-c * n) ^ 2 * hsN (traceOut Y) := by
  obtain ⟨δ₀, h0, h⟩ := exists_iterate_smallInd_le hq
  refine ⟨δ₀, h0, fun δ hδ hδ1 => ?_⟩
  obtain ⟨c₁, n₁, hc1, h1⟩ := h δ hδ hδ1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  refine ⟨c₁ / 4, max n₁ ⌈2 * K / c₁⌉₊, by positivity, ?_⟩
  intro n T P α _ _ Y hn he hTn hP hY hT
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 * K / c₁ ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right n₁ ⌈2 * K / c₁⌉₊) hn))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = T * Real.exp (-c₁ * n) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    positivity
  have hb : ∀ V : Finset (Fin n), δ * n < (V.card : ℝ) →
      (StrongDesign.layerOp q)^[T] (smallInd (δ * n)) V ≤ κ := by
    intro V hV
    rw [hκ]
    exact h1 n T hn1 he V hV
  have hKκ : 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * κ ≤ Real.exp (-(c₁ / 4) * n) := by
    rw [← hK, hκ]
    have k1 : K ≤ Real.exp (c₁ * n / 2) := by
      have k2 := (div_le_iff₀ hc1).1 hn2
      have k3 := Real.add_one_le_exp (c₁ * n / 2)
      linarith only [k2, k3]
    have k4 : (T : ℝ) * Real.exp (-c₁ * n) ≤ Real.exp (c₁ / 4 * n) * Real.exp (-c₁ * n) :=
      mul_le_mul_of_nonneg_right hTn (Real.exp_nonneg _)
    calc K * (T * Real.exp (-c₁ * n)) ≤ Real.exp (c₁ * n / 2) * (Real.exp (c₁ / 4 * n) * Real.exp (-c₁ * n)) :=
          mul_le_mul k1 k4 (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (-(c₁ / 4) * n) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  have hY0 : 0 ≤ Y.trace.re := (Complex.nonneg_iff.1 hY.trace_nonneg).1
  have hKκ0 : 0 ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * κ := by positivity
  exact ⟨(re_trace_trunc_le hq hP hb hY hT).trans (mul_le_mul_of_nonneg_right hKκ hY0),
    (hsN_traceOut_trunc_le hq hP hκ0 hb hY hT).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hKκ0 hKκ 2) (hsN_nonneg _))⟩

end StrongKDesign.MatchAdd

end
