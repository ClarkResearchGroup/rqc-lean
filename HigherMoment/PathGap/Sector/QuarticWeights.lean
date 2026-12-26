import PathGap.Sector.QuarticSwap
import PathGap.Sector.TracelessProj

/-!
# The weights of the second moments

`tracelessPart ε Z`, for `ε = ± 1`, is the orthogonal projection of a matrix `Z` on `ℂ^β ⊗ ℂ^β` onto the matrices with
`F Z = Z F = ε Z` and vanishing partial trace, `F` the swap. For a representation with an invariant unit eigenvector `v`
the sum `weight ε` of `‖Θ(tracelessPart ε Z)‖²` over the matrix units `Z` is bounded in terms of the second moments
`s j k l m = ∑_{ab} d a b j k (d b a l m v)`.

* `sum_sq_proj_le`: a Hermitian idempotent matrix does not increase the sum of the squared norms of a family of vectors;
* `LieRep.Theta_eq`: `Θ(Z)` in terms of the second moments;
* `LieRep.weight_one`, `LieRep.weight_neg_one`: `weight 1 = weightS` and `weight (-1) = weightA`;
* `LieRep.weight_le`: `weight ε ≤ (∑ ‖s‖² + ε D) / 2`, with `D` the expectation of the swap.
-/

open Matrix Kronecker

noncomputable section

namespace PathGap

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A Hermitian idempotent matrix `π` (`hπ`: `πᴴ π = π`) does not increase the sum of the squared norms of a family of
vectors. -/
theorem sum_sq_proj_le {κ : Type*} [Fintype κ] (π : κ → κ → ℂ) (hπ : ∀ x y, ∑ z, star (π z x) * π z y = π x y)
    (w : κ → W) : ∑ x, ‖∑ z, π z x • w z‖ ^ 2 ≤ ∑ x, ‖w x‖ ^ 2 := by
  have hh : ∀ x y, star (π x y) = π y x := by
    intro x y
    calc star (π x y) = star (∑ z, star (π z x) * π z y) := by rw [hπ x y]
      _ = ∑ z, star (π z y) * π z x := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [star_mul, star_star]
      _ = π y x := hπ y x
  have hh' : ∀ x z, ∑ y, star (π x y) * π z y = π z x := by
    intro x z
    rw [← hπ z x]
    exact Finset.sum_congr rfl fun y _ => by rw [hh x y, hh y z, mul_comm]
  obtain ⟨u, hu⟩ : ∃ u : κ → W, ∀ x, u x = ∑ z, π z x • w z := ⟨_, fun _ => rfl⟩
  have hu' : ∀ x, ∑ y, star (π x y) • u y = u x := by
    intro x
    simp only [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_smul, hh' x z]
  have e1 : ∀ x, ip (w x) (u x) = ∑ y, (star (π x y) * inner ℂ (w x) (u y)).re := by
    intro x
    have h : ip (w x) (u x) = ip (w x) (∑ y, star (π x y) • u y) := by rw [hu' x]
    rw [h, ip_sum_right]
    exact Finset.sum_congr rfl fun y _ => by rw [ip, inner_smul_right]
  have e2 : ∀ y, ip (u y) (u y) = ∑ x, (star (π x y) * inner ℂ (w x) (u y)).re := by
    intro y
    have h : ip (u y) (u y) = ip (∑ z, π z y • w z) (u y) := by rw [← hu y]
    rw [h, ip_sum_left]
    exact Finset.sum_congr rfl fun x _ => by rw [ip, inner_smul_left, starRingEnd_apply]
  have h1 : ∑ x, ip (w x) (u x) = ∑ x, ip (u x) (u x) :=
    calc _ = ∑ x, ∑ y, (star (π x y) * inner ℂ (w x) (u y)).re := Finset.sum_congr rfl fun x _ => e1 x
      _ = ∑ y, ∑ x, (star (π x y) * inner ℂ (w x) (u y)).re := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun y _ => (e2 y).symm
  have h2 : ∀ x, ‖w x - u x‖ ^ 2 = ‖w x‖ ^ 2 - 2 * ip (w x) (u x) + ip (u x) (u x) := by
    intro x
    rw [← ip_self, ← ip_self]
    simp only [ip_sub_left, ip_sub_right]
    rw [ip_comm (u x) (w x)]; ring
  have h3 : 0 ≤ ∑ x, ‖w x - u x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1] at h3
  have h4 : ∑ x, ‖∑ z, π z x • w z‖ ^ 2 = ∑ x, ip (u x) (u x) :=
    Finset.sum_congr rfl fun x _ => by rw [← hu x, ip_self]
  rw [h4]
  linarith

lemma swapM_mul_apply (Z : Matrix (β × β) (β × β) ℂ) (i j k l : β) : (swapM β * Z) (i, j) (k, l) = Z (j, i) (k, l) := by
  simp only [Matrix.mul_apply, swapM, Matrix.of_apply, Fintype.sum_prod_type, ite_and, ite_mul, one_mul, zero_mul]
  simp

lemma mul_swapM_apply (Z : Matrix (β × β) (β × β) ℂ) (i j k l : β) : (Z * swapM β) (i, j) (k, l) = Z (i, j) (l, k) := by
  simp only [Matrix.mul_apply, swapM, Matrix.of_apply, Fintype.sum_prod_type, ite_and, mul_ite, mul_one, mul_zero]
  simp

/-- The entries of `P Z P`. -/
lemma compress_apply {ε : ℝ} (hε : ε ^ 2 = 1) (Z : Matrix (β × β) (β × β) ℂ) (i j k l : β) :
    (((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β)) * Z * ((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β))) (i, j) (k, l) =
      1 / 4 * (Z (i, j) (k, l) + ε * Z (j, i) (k, l) + ε * Z (i, j) (l, k) + Z (j, i) (l, k)) := by
  have h : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_apply, Matrix.add_apply, swapM_mul_apply, mul_swapM_apply, smul_eq_mul]
  linear_combination (1 / 4 * Z (j, i) (l, k)) * h

/-- `Θ(Z)` for an array `s` in place of the second moments. -/
def pair (s : β → β → β → β → W) (Z : Matrix (β × β) (β × β) ℂ) : W :=
  ∑ i, ∑ j, ∑ k, ∑ l, Z (i, j) (k, l) • s i k j l

section Array

variable {s : β → β → β → β → W}

/-- `Θ(P Z P)`. -/
lemma pair_compress (hs : ∀ j k l m, s j k l m = s l m j k) {ε : ℝ} (hε : ε ^ 2 = 1)
    (Z : Matrix (β × β) (β × β) ℂ) :
    pair s (((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β)) * Z * ((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β))) =
      ∑ i, ∑ j, ∑ k, ∑ l, Z (i, j) (k, l) • ((1 / 2 : ℂ) • (s i k j l + (ε : ℂ) • s j k i l)) := by
  have e1 : ∑ i, ∑ j, ∑ k, ∑ l, Z (j, i) (k, l) • s i k j l = ∑ i, ∑ j, ∑ k, ∑ l, Z (i, j) (k, l) • s j k i l :=
    Finset.sum_comm
  have e2 : ∑ i, ∑ j, ∑ k, ∑ l, Z (i, j) (l, k) • s i k j l = ∑ i, ∑ j, ∑ k, ∑ l, Z (i, j) (k, l) • s j k i l := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hs]
  have e3 : ∑ i, ∑ j, ∑ k, ∑ l, Z (j, i) (l, k) • s i k j l = ∑ i, ∑ j, ∑ k, ∑ l, Z (i, j) (k, l) • s i k j l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hs]
  have h1 : ∀ i j k l, (1 / 4 * (Z (i, j) (k, l) + ε * Z (j, i) (k, l) + ε * Z (i, j) (l, k) + Z (j, i) (l, k)) : ℂ)
      • s i k j l = (1 / 4 : ℂ) • (Z (i, j) (k, l) • s i k j l) + (1 / 4 * ε : ℂ) • (Z (j, i) (k, l) • s i k j l)
        + (1 / 4 * ε : ℂ) • (Z (i, j) (l, k) • s i k j l) + (1 / 4 : ℂ) • (Z (j, i) (l, k) • s i k j l) := by
    intro i j k l; module
  have h2 : ∀ i j k l, Z (i, j) (k, l) • ((1 / 2 : ℂ) • (s i k j l + (ε : ℂ) • s j k i l)) =
      (1 / 2 : ℂ) • (Z (i, j) (k, l) • s i k j l) + (1 / 2 * ε : ℂ) • (Z (i, j) (k, l) • s j k i l) := by
    intro i j k l; module
  simp only [pair, compress_apply hε, h1, h2, Finset.sum_add_distrib, ← Finset.smul_sum, e1, e2, e3]
  module

/-- The sum of `‖Θ(tracelessPart ε Z)‖²` over the matrix units is at most the sum of `‖Θ(P Z P)‖²`, `P = (1 + ε F) / 2`,
which is the right-hand side. -/
theorem sum_sq_tracelessPart_le (hs : ∀ j k l m, s j k l m = s l m j k) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hn : 3 ≤ Fintype.card β) :
    ∑ x : β × β, ∑ y : β × β, ‖pair s (tracelessPart (ε : ℂ) (Matrix.single x y 1))‖ ^ 2 ≤
      (∑ j, ∑ k, ∑ l, ∑ m, ‖s j k l m‖ ^ 2 + ε * ∑ j, ∑ k, ∑ l, ∑ m, ip (s j k l m) (s l k j m)) / 2 := by
  have hε' : (ε : ℂ) = 1 ∨ (ε : ℂ) = -1 := by rcases hε with rfl | rfl <;> simp
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  let T : (β × β) × (β × β) → Matrix (β × β) (β × β) ℂ := fun x => tracelessPart (ε : ℂ) (Matrix.single x.1 x.2 1)
  let w : (β × β) × (β × β) → W := fun z =>
    (1 / 2 : ℂ) • (s z.1.1 z.2.1 z.1.2 z.2.2 + (ε : ℂ) • s z.1.2 z.2.1 z.1.1 z.2.2)
  have hT : ∀ x, Rqc.IsTracelessSym (ε : ℂ) (T x) := fun x =>
    isTracelessSym_tracelessPart hε' hn (Matrix.single x.1 x.2 1)
  -- the entries of the projection form a Hermitian idempotent matrix
  have hproj : ∀ x y, ∑ z : (β × β) × (β × β), star (T x z.1 z.2) * T y z.1 z.2 = T y x.1 x.2 := by
    intro x y
    have h := trace_tracelessPart_mul hε' (Matrix.single x.1 x.2 1) (hT y)
    rw [Matrix.conjTranspose_single, star_one, Matrix.trace_single_mul, one_smul] at h
    rw [← h, Fintype.sum_prod_type_right]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, T]
  have hpair : ∀ x, pair s (T x) = ∑ z, T x z.1 z.2 • w z := by
    intro x
    have h1 : signProj β (ε : ℂ) * T x * signProj β (ε : ℂ) = T x := by
      rw [signProj_mul_of_swap hε' (hT x).1, mul_signProj_of_swap hε' (hT x).2.1]
    have h2 := pair_compress hs hε2 (T x)
    change pair s (signProj β (ε : ℂ) * T x * signProj β (ε : ℂ)) = _ at h2
    rw [h1] at h2
    exact h2.trans (by simp only [Fintype.sum_prod_type, w])
  have hw : ∀ p q p' q', ‖w ((p, q), (p', q'))‖ ^ 2 =
      1 / 4 * (‖s p p' q q'‖ ^ 2 + 2 * ε * ip (s p p' q q') (s q p' p q') + ‖s q p' p q'‖ ^ 2) := by
    intro p q p' q'
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    change ‖(1 / 2 : ℂ) • (s p p' q q' + (ε : ℂ) • s q p' p q')‖ ^ 2 = _
    rw [h2, ← ip_self, ← ip_self, ← ip_self]
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right]
    rw [ip_comm (s q p' p q') (s p p' q q')]
    linear_combination (1 / 4 * ip (s q p' p q') (s q p' p q')) * hε2
  have r1 : ∑ p, ∑ q, ∑ p', ∑ q', ‖s p p' q q'‖ ^ 2 = ∑ j, ∑ k, ∑ l, ∑ m, ‖s j k l m‖ ^ 2 :=
    Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have r2 : ∑ p, ∑ q, ∑ p', ∑ q', ‖s q p' p q'‖ ^ 2 = ∑ j, ∑ k, ∑ l, ∑ m, ‖s j k l m‖ ^ 2 := by
    rw [Finset.sum_comm]; exact r1
  have r3 : ∑ p, ∑ q, ∑ p', ∑ q', ip (s p p' q q') (s q p' p q') =
      ∑ j, ∑ k, ∑ l, ∑ m, ip (s j k l m) (s l k j m) := Finset.sum_congr rfl fun p _ => Finset.sum_comm
  calc ∑ x : β × β, ∑ y : β × β, ‖pair s (tracelessPart (ε : ℂ) (Matrix.single x y 1))‖ ^ 2
      = ∑ x, ‖pair s (T x)‖ ^ 2 := (Fintype.sum_prod_type fun x => ‖pair s (T x)‖ ^ 2).symm
    _ = ∑ x, ‖∑ z, T x z.1 z.2 • w z‖ ^ 2 := Finset.sum_congr rfl fun x _ => by rw [hpair x]
    _ ≤ ∑ z, ‖w z‖ ^ 2 := sum_sq_proj_le (fun z x => T x z.1 z.2) hproj w
    _ = _ := by
      simp only [Fintype.sum_prod_type, hw, Finset.sum_add_distrib, ← Finset.mul_sum, r1, r2, r3]
      ring

end Array

omit [Fintype α] [Fintype β] in
lemma kron_single (a b : α) (j k : β) :
    Matrix.single a b (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ) = Matrix.single (a, j) (b, k) 1 := by
  rw [Matrix.single_kronecker_single, one_mul]

omit [Fintype β] [DecidableEq β] in
lemma tl_kronecker (a b : α) (Y : Matrix β β ℂ) : tl a b ⊗ₖ Y =
    Matrix.single a b (1 : ℂ) ⊗ₖ Y - (if a = b then (Fintype.card α : ℂ)⁻¹ else 0) • ((1 : Matrix α α ℂ) ⊗ₖ Y) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [tl, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The second moment `Θ` in terms of the operators of the matrix units. -/
theorem LieRep.Theta_eq (R : LieRep (α × β) W) {v : W} {L : ℝ} (h : UnitFamily R.unit v L)
    (hB : ∀ Y : Matrix β β ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0) (Z : Matrix (β × β) (β × β) ℂ) :
    R.Theta v Z = pair (second R.unit v) Z := by
  have h1 : ∀ (a b : α) (j k : β), R.ρ (tl a b ⊗ₖ Matrix.single j k 1) v = R.unit a b j k v := by
    intro a b j k
    rw [tl_kronecker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hB,
      smul_zero, sub_zero, kron_single, unit]
  have h2 : ∀ j k l m : β, ∑ a, ∑ b, R.ρ (tl a b ⊗ₖ Matrix.single j k 1) (R.ρ (tl b a ⊗ₖ Matrix.single l m 1) v) =
      second R.unit v j k l m := by
    intro j k l m
    have h3 : ∀ a b, R.ρ (tl a b ⊗ₖ Matrix.single j k 1) (R.unit b a l m v) = R.unit a b j k (R.unit b a l m v)
        - if a = b then (Fintype.card α : ℂ)⁻¹ • R.ρ (1 ⊗ₖ Matrix.single j k 1) (R.unit b a l m v) else 0 := by
      intro a b
      rw [tl_kronecker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        kron_single, unit]
      split_ifs <;> simp [unit]
    simp only [h1, h3, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.smul_sum,
      ← map_sum, h.left, map_zero, smul_zero, sub_zero, second]
  simp only [Theta, h2, pair, Fintype.sum_prod_type]

/-- The sum of `‖Θ(tracelessPart (ε : ℂ) Z)‖²` over the matrix units `Z`. -/
def LieRep.weight (R : LieRep (α × β) W) (ε : ℝ) (v : W) : ℝ :=
  ∑ x : β × β, ∑ y : β × β, ‖R.Theta v (tracelessPart (ε : ℂ) (Matrix.single x y 1))‖ ^ 2

theorem LieRep.weight_one (R : LieRep (α × β) W) (v : W) : R.weight 1 v = R.weightS v := by
  simp only [weight, weightS, Complex.ofReal_one]

theorem LieRep.weight_neg_one (R : LieRep (α × β) W) (v : W) : R.weight (-1) v = R.weightA v := by
  simp only [weight, weightA, Complex.ofReal_neg, Complex.ofReal_one]

/-- The weights are bounded by the total of the second moments and the expectation of the swap. -/
theorem LieRep.weight_le (R : LieRep (α × β) W) {v : W} {L : ℝ} (h : UnitFamily R.unit v L)
    (hB : ∀ Y : Matrix β β ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hn : 3 ≤ Fintype.card β) :
    R.weight ε v ≤ (∑ j, ∑ k, ∑ l, ∑ m, ‖second R.unit v j k l m‖ ^ 2
      + ε * ∑ j, ∑ k, ∑ l, ∑ m, ip (second R.unit v j k l m) (second R.unit v l k j m)) / 2 := by
  simp only [weight, R.Theta_eq h hB]
  exact sum_sq_tracelessPart_le h.second_symm hε hn

end PathGap

end
