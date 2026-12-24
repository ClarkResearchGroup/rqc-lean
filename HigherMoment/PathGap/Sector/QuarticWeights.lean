import PathGap.Sector.QuarticSwap

/-!
# The weights of the second moments

`tracelessPart ε Z`, for `ε = ± 1`, is the orthogonal projection of a matrix `Z` on `ℂ^β ⊗ ℂ^β` onto the matrices with
`F Z = Z F = ε Z` and vanishing partial trace, `F` the swap. For a representation with an invariant unit eigenvector `v`
the sum `weight ε` of `‖Θ(tracelessPart ε Z)‖²` over the matrix units `Z` is computed from the second moments
`s j k l m = ∑_{ab} d a b j k (d b a l m v)`.

* `LieRep.Theta_eq`: `Θ(Z)` in terms of the second moments;
* `LieRep.weight_eq`: `weight ε = (∑ ‖s‖² + ε D) / 2 − (∑ ‖r‖² − L² / (2 (n + ε))) / (n + 2 ε)`, with `D` the
  expectation of the swap and `r i k = ∑ⱼ s j k i j`;
* `LieRep.weight_one`, `LieRep.weight_neg_one`: `weight 1 = weightS` and `weight (-1) = weightA`;
* `UnitFamily.sum_partial_ge`: `∑ ‖r‖² ≥ L² / n`.
-/

open Matrix Kronecker

noncomputable section

namespace PathGap

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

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

/-- `Θ(P (X ⊗ 1 + 1 ⊗ X) P)`. -/
lemma pair_compress_leg (hs : ∀ j k l m, s j k l m = s l m j k) (ht : ∀ l m, ∑ j, s j j l m = 0) {ε : ℝ}
    (hε : ε ^ 2 = 1) (X : Matrix β β ℂ) :
    pair s (((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β)) * (X ⊗ₖ 1 + 1 ⊗ₖ X) * ((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β))) =
      (ε : ℂ) • ∑ i, ∑ k, X i k • ∑ j, s j k i j := by
  have ht' : ∀ j k, ∑ l, s j k l l = 0 := fun j k => by simp only [hs j k, ht]
  rw [pair_compress hs hε]
  have h1 : ∀ i j k l, (X ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ X) (i, j) (k, l) •
      ((1 / 2 : ℂ) • (s i k j l + (ε : ℂ) • s j k i l)) =
      (1 / 2 : ℂ) • ((if j = l then X i k • s i k j l else 0) + (ε : ℂ) • (if j = l then X i k • s j k i l else 0))
      + (1 / 2 : ℂ) • ((if i = k then X j l • s i k j l else 0) + (ε : ℂ) • (if i = k then X j l • s j k i l else 0))
          := by
    intro i j k l
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp <;> module
  have a1 : ∑ i, ∑ j, ∑ k, ∑ l, (if j = l then X i k • s i k j l else 0) = 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => by rw [← Finset.smul_sum, ht', smul_zero]
  have a2 : ∑ i, ∑ j, ∑ k, ∑ l, (if j = l then X i k • s j k i l else 0) = ∑ i, ∑ k, X i k • ∑ j, s j k i j := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
  have a3 : ∑ i, ∑ j, ∑ k, ∑ l, (if i = k then X j l • s i k j l else 0) = 0 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => by rw [← Finset.smul_sum, ht, smul_zero]
  have a4 : ∑ i, ∑ j, ∑ k, ∑ l, (if i = k then X j l • s j k i l else 0) = ∑ i, ∑ k, X i k • ∑ j, s j k i j := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hs]
  simp only [h1, Finset.sum_add_distrib, ← Finset.smul_sum, a1, a2, a3, a4]
  module

omit [DecidableEq β] in
lemma pair_sub (s : β → β → β → β → W) (Z Z' : Matrix (β × β) (β × β) ℂ) : pair s (Z - Z') = pair s Z - pair s Z' := by
  simp only [pair, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma sum_one_mul_one (p q : β) (c : ℂ) :
    ∑ j, (1 : Matrix β β ℂ) p j * ((1 : Matrix β β ℂ) q j * c) = (1 : Matrix β β ℂ) p q * c := by
  simp [Matrix.one_apply]

lemma sum_one_smul (p q : β) (r : β → β → W) :
    ∑ i, ∑ k, ((1 : Matrix β β ℂ) p i * (1 : Matrix β β ℂ) q k) • r i k = r p q := by
  simp only [mul_smul, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  simp

/-- The partial trace of `P e P` for a matrix unit `e`. -/
lemma trTwo_compress_single {ε : ℝ} (hε : ε ^ 2 = 1) (p q p' q' i k : β) :
    trTwo (((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β)) * Matrix.single (p, q) (p', q') 1
      * ((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β))) i k = 1 / 4 * (
        (1 : Matrix β β ℂ) q q' * ((1 : Matrix β β ℂ) p i * (1 : Matrix β β ℂ) p' k)
        + ε * ((1 : Matrix β β ℂ) p q' * ((1 : Matrix β β ℂ) q i * (1 : Matrix β β ℂ) p' k))
        + ε * ((1 : Matrix β β ℂ) q p' * ((1 : Matrix β β ℂ) p i * (1 : Matrix β β ℂ) q' k))
        + (1 : Matrix β β ℂ) p p' * ((1 : Matrix β β ℂ) q i * (1 : Matrix β β ℂ) q' k)) := by
  have h1 : ∀ a b c e : β, Matrix.single (p, q) (p', q') (1 : ℂ) (a, b) (c, e) =
      (1 : Matrix β β ℂ) p a * (1 : Matrix β β ℂ) q b * ((1 : Matrix β β ℂ) p' c * (1 : Matrix β β ℂ) q' e) := by
    intro a b c e
    simp only [Matrix.single_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  simp only [trTwo, Matrix.of_apply, compress_apply hε, h1, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [← sum_one_mul_one q q', ← sum_one_mul_one p q', ← sum_one_mul_one q p', ← sum_one_mul_one p p']
  congr 1
  · congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    · congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- `Θ(tracelessPart (ε : ℂ) e)` for a matrix unit `e`. The vector `r p q` is `∑ⱼ s j q p j`, and `g` is `r` with a
multiple of its trace subtracted. -/
lemma pair_tracelessPart_single (hs : ∀ j k l m, s j k l m = s l m j k) (ht : ∀ l m, ∑ j, s j j l m = 0) {ε : ℝ}
    (hε : ε ^ 2 = 1) {g : β → β → W} (hg : ∀ p q, g p q = ∑ j, s j q p j
      - ((1 / 2 * ((Fintype.card β : ℝ) + ε)⁻¹ : ℝ) : ℂ) • if p = q then ∑ i, ∑ j, s j i i j else 0) (p q p' q' : β) :
    pair s (tracelessPart (ε : ℂ) (Matrix.single (p, q) (p', q') 1)) =
      ((1 / 2 : ℝ) : ℂ) • ((s p p' q q' + (ε : ℂ) • s q p' p q')
      - ((ε * ((Fintype.card β : ℝ) + 2 * ε)⁻¹ : ℝ) : ℂ) • ((if q = q' then g p p' else 0)
        + (if p = p' then g q q' else 0) + (ε : ℂ) • (if p = q' then g q p' else 0)
        + (ε : ℂ) • (if q = p' then g p q' else 0))) := by
  have hZ : pair s (((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β)) * Matrix.single (p, q) (p', q') 1
      * ((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β))) = (1 / 2 : ℂ) • (s p p' q q' + (ε : ℂ) • s q p' p q') := by
    rw [pair_compress hs hε]
    simp only [Matrix.single_apply, Prod.mk.injEq, ite_and, ite_smul, one_smul, zero_smul]
    simp
  have htr : (trTwo (((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β)) * Matrix.single (p, q) (p', q') 1
      * ((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β)))).trace = 1 / 2 * ((1 : Matrix β β ℂ) q q' * (1 : Matrix β β ℂ) p p'
        + ε * ((1 : Matrix β β ℂ) p q' * (1 : Matrix β β ℂ) q p')) := by
    have h2 : ∀ a b : β, ∑ i, (1 : Matrix β β ℂ) a i * (1 : Matrix β β ℂ) b i = (1 : Matrix β β ℂ) a b := by
      intro a b
      simpa using sum_one_mul_one a b 1
    simp only [Matrix.trace, Matrix.diag_apply, trTwo_compress_single hε, ← Finset.mul_sum, Finset.sum_add_distrib, h2]
    ring
  simp only [tracelessPart]
  rw [pair_sub, hZ, pair_compress_leg hs ht hε, htr]
  have h3 : ∀ i k, (((Fintype.card β : ℂ) + 2 * ε)⁻¹ • ((2 : ℂ) • trTwo (((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β))
      * Matrix.single (p, q) (p', q') 1 * ((1 / 2 : ℂ) • (1 + (ε : ℂ) • swapM β)))
      - (((Fintype.card β : ℂ) + ε)⁻¹ * (1 / 2 * ((1 : Matrix β β ℂ) q q' * (1 : Matrix β β ℂ) p p'
        + ε * ((1 : Matrix β β ℂ) p q' * (1 : Matrix β β ℂ) q p')))) • (1 : Matrix β β ℂ)) : Matrix β β ℂ) i k • ∑ j,
            s j k i j =
      (((Fintype.card β : ℂ) + 2 * ε)⁻¹ * (1 / 2)) • (
        (1 : Matrix β β ℂ) q q' • (((1 : Matrix β β ℂ) p i * (1 : Matrix β β ℂ) p' k) • ∑ j, s j k i j)
        + ((ε : ℂ) * (1 : Matrix β β ℂ) p q') • (((1 : Matrix β β ℂ) q i * (1 : Matrix β β ℂ) p' k) • ∑ j, s j k i j)
        + ((ε : ℂ) * (1 : Matrix β β ℂ) q p') • (((1 : Matrix β β ℂ) p i * (1 : Matrix β β ℂ) q' k) • ∑ j, s j k i j)
        + (1 : Matrix β β ℂ) p p' • (((1 : Matrix β β ℂ) q i * (1 : Matrix β β ℂ) q' k) • ∑ j, s j k i j)
        - (((Fintype.card β : ℂ) + ε)⁻¹ * ((1 : Matrix β β ℂ) q q' * (1 : Matrix β β ℂ) p p'
        + ε * ((1 : Matrix β β ℂ) p q' * (1 : Matrix β β ℂ) q p'))) • ((1 : Matrix β β ℂ) i k • ∑ j, s j k i j)) := by
    intro i k
    simp only [Matrix.smul_apply, Matrix.sub_apply, trTwo_compress_single hε, smul_eq_mul]
    module
  have h4 : ∑ i, ∑ k, (1 : Matrix β β ℂ) i k • ∑ j, s j k i j = ∑ i, ∑ j, s j i i j := by
    simp [Matrix.one_apply]
  simp only [h3, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_one_smul _ _ (fun i k => ∑ j, s j k i j), h4, hg]
  generalize ∑ i, ∑ j, s j i i j = t
  simp only [Matrix.one_apply]
  push_cast
  split_ifs <;> module

/-- The squared norm of the four contraction terms. -/
lemma sum_sq_four {ε : ℝ} (hε : ε ^ 2 = 1) (g : β → β → W) :
    ∑ p, ∑ q, ∑ p', ∑ q', ‖(if q = q' then g p p' else 0) + (if p = p' then g q q' else 0)
      + (ε : ℂ) • (if p = q' then g q p' else 0) + (ε : ℂ) • (if q = p' then g p q' else 0)‖ ^ 2 =
      4 * ((Fintype.card β + 2 * ε) * ∑ p, ∑ q, ‖g p q‖ ^ 2 + ‖∑ p, g p p‖ ^ 2) := by
  have key : ∀ y1 y2 y3 y4 : W, ‖y1 + y2 + (ε : ℂ) • y3 + (ε : ℂ) • y4‖ ^ 2 = ip y1 y1 + ip y2 y2 + ip y3 y3 + ip y4 y4
      + 2 * ip y1 y2 + 2 * ip y3 y4 + 2 * ε * ip y1 y3 + 2 * ε * ip y1 y4 + 2 * ε * ip y2 y3 + 2 * ε * ip y2 y4 := by
    intro y1 y2 y3 y4
    rw [← ip_self]
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right]
    rw [ip_comm y2 y1, ip_comm y3 y1, ip_comm y4 y1, ip_comm y3 y2, ip_comm y4 y2, ip_comm y4 y3]
    linear_combination (ip y3 y3 + ip y4 y4 + 2 * ip y3 y4) * hε
  set G := ∑ p, ∑ q, ip (g p q) (g p q) with hG
  have hG' : ∑ q, ∑ p, ip (g p q) (g p q) = G := Finset.sum_comm
  set T := ip (∑ p, g p p) (∑ p, g p p) with hT
  have hT' : ∑ p, ∑ q, ip (g p p) (g q q) = T := by simp only [hT, ip_sum_left]; simp only [ip_sum_right]
  have hT'' : ∑ p, ∑ q, ip (g q q) (g p p) = T := by rw [Finset.sum_comm]; exact hT'
  have b11 : ∑ p : β, ∑ q : β, ∑ p' : β, ∑ q' : β,
      ip (if q = q' then g p p' else 0) (if q = q' then g p p' else 0)
      = Fintype.card β * G := by
    simp only [ip_ite_left, ip_ite_right, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← hG]
  have b22 : ∑ p : β, ∑ q : β, ∑ p' : β, ∑ q' : β,
      ip (if p = p' then g q q' else 0) (if p = p' then g q q' else 0)
      = Fintype.card β * G := by
    simp only [ip_ite_left, ip_ite_right, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hG]
  have b33 : ∑ p : β, ∑ q : β, ∑ p' : β, ∑ q' : β,
      ip (if p = q' then g q p' else 0) (if p = q' then g q p' else 0)
      = Fintype.card β * G := by
    simp only [ip_ite_left, ip_ite_right, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← hG]
  have b44 : ∑ p : β, ∑ q : β, ∑ p' : β, ∑ q' : β,
      ip (if q = p' then g p q' else 0) (if q = p' then g p q' else 0)
      = Fintype.card β * G := by
    simp only [ip_ite_left, ip_ite_right, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← hG]
  have b12 : ∑ p : β, ∑ q : β, ∑ p' : β, ∑ q' : β,
      ip (if q = q' then g p p' else 0) (if p = p' then g q q' else 0) = T := by
    simp only [ip_ite_left, ip_ite_right, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hT']
  have b34 : ∑ p : β, ∑ q : β, ∑ p' : β, ∑ q' : β,
      ip (if p = q' then g q p' else 0) (if q = p' then g p q' else 0) = T := by
    simp only [ip_ite_left, ip_ite_right, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hT'']
  have b13 : ∑ p : β, ∑ q : β, ∑ p' : β, ∑ q' : β,
      ip (if q = q' then g p p' else 0) (if p = q' then g q p' else 0) = G := by
    simp only [ip_ite_left, ip_ite_right, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← hG]
  have b14 : ∑ p : β, ∑ q : β, ∑ p' : β, ∑ q' : β,
      ip (if q = q' then g p p' else 0) (if q = p' then g p q' else 0) = G := by
    simp only [ip_ite_left, ip_ite_right, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← hG]
  have b23 : ∑ p : β, ∑ q : β, ∑ p' : β, ∑ q' : β,
      ip (if p = p' then g q q' else 0) (if p = q' then g q p' else 0) = G := by
    simp only [ip_ite_left, ip_ite_right, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hG']
  have b24 : ∑ p : β, ∑ q : β, ∑ p' : β, ∑ q' : β,
      ip (if p = p' then g q q' else 0) (if q = p' then g p q' else 0) = G := by
    simp only [ip_ite_left, ip_ite_right, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← hG]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, b11, b22, b33, b44, b12, b34, b13, b14, b23, b24, ← ip_self]
  ring

/-- The inner product of the array with the four contraction terms. -/
lemma sum_inner_four (hs : ∀ j k l m, s j k l m = s l m j k) (ht : ∀ l m, ∑ j, s j j l m = 0) (ε : ℝ)
    (g : β → β → W) :
    ∑ p, ∑ q, ∑ p', ∑ q', ip (s p p' q q' + (ε : ℂ) • s q p' p q') ((if q = q' then g p p' else 0)
      + (if p = p' then g q q' else 0) + (ε : ℂ) • (if p = q' then g q p' else 0)
      + (ε : ℂ) • (if q = p' then g p q' else 0)) = 4 * ε * ∑ p, ∑ q, ip (∑ j, s j q p j) (g p q) := by
  have ht' : ∀ j k, ∑ l, s j k l l = 0 := fun j k => by simp only [hs j k, ht]
  have hr : ∀ p q, ∑ j, s p j j q = ∑ j, s j q p j := fun p q => Finset.sum_congr rfl fun j _ => hs _ _ _ _
  set R := ∑ p, ∑ q, ip (∑ j, s j q p j) (g p q) with hR
  have b1 : ∑ p, ∑ q, ∑ p', ∑ q', ip (s p p' q q' + (ε : ℂ) • s q p' p q') (if q = q' then g p p' else 0) = ε * R := by
    simp only [ip_ite_right, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [← ip_sum_left, Finset.sum_add_distrib, ht', zero_add, ← Finset.smul_sum, ip_smul_left]
  have b2 : ∑ p, ∑ q, ∑ p', ∑ q', ip (s p p' q q' + (ε : ℂ) • s q p' p q') (if p = p' then g q q' else 0) = ε * R := by
    simp only [ip_ite_right, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hR, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [← ip_sum_left, Finset.sum_add_distrib, ht, zero_add, ← Finset.smul_sum, ip_smul_left, hr]
  have b3 : ∑ p, ∑ q, ∑ p', ∑ q', ip (s p p' q q' + (ε : ℂ) • s q p' p q') (if p = q' then g q p' else 0) = R := by
    simp only [ip_ite_right, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [← ip_sum_left, Finset.sum_add_distrib, ← Finset.smul_sum, ht', smul_zero, add_zero]
  have b4 : ∑ p, ∑ q, ∑ p', ∑ q', ip (s p p' q q' + (ε : ℂ) • s q p' p q') (if q = p' then g p q' else 0) = R := by
    simp only [ip_ite_right, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hR]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [← ip_sum_left, Finset.sum_add_distrib, ← Finset.smul_sum, ht, smul_zero, add_zero, hr]
  simp only [ip_add_right _ _ (_ • _), ip_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum, b3, b4]
  simp only [ip_add_right, Finset.sum_add_distrib, b1, b2]
  ring

/-- The scalar identity behind `sum_sq_tracelessPart`. -/
lemma weight_arith {n ε : ℝ} (hε : ε ^ 2 = 1) (h1 : n + ε ≠ 0) (h2 : n + 2 * ε ≠ 0) (SS DD RR TT : ℝ) :
    1 / 4 * (SS + 2 * ε * DD + SS - 2 * (ε * (n + 2 * ε)⁻¹) * (4 * ε * (RR - 1 / 2 * (n + ε)⁻¹ * TT))
      + (ε * (n + 2 * ε)⁻¹) ^ 2 * (4 * ((n + 2 * ε) * (RR - 2 * (1 / 2 * (n + ε)⁻¹) * TT
        + (1 / 2 * (n + ε)⁻¹) ^ 2 * n * TT) + (1 - 1 / 2 * (n + ε)⁻¹ * n) ^ 2 * TT))) =
      (SS + ε * DD) / 2 - (RR - TT / (2 * (n + ε))) / (n + 2 * ε) := by
  have hcases : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
  rcases mul_eq_zero.1 hcases with h | h
  · obtain rfl : ε = 1 := by linarith
    obtain ⟨m, rfl⟩ : ∃ m, n = m - 2 := ⟨n + 2, by ring⟩
    rw [show m - 2 + 1 = m - 1 by ring] at h1 ⊢
    rw [show m - 2 + 2 * 1 = m by ring] at h2 ⊢
    field_simp
    ring
  · obtain rfl : ε = -1 := by linarith
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by ring⟩
    rw [show m + 2 + -1 = m + 1 by ring] at h1 ⊢
    rw [show m + 2 + 2 * -1 = m by ring] at h2 ⊢
    field_simp
    ring

/-- The sum of `‖Θ(tracelessPart (ε : ℂ) Z)‖²` over the matrix units. -/
theorem sum_sq_tracelessPart (hs : ∀ j k l m, s j k l m = s l m j k) (ht : ∀ l m, ∑ j, s j j l m = 0) {ε : ℝ}
    (hε : ε ^ 2 = 1) (h1 : (Fintype.card β : ℝ) + ε ≠ 0) (h2 : (Fintype.card β : ℝ) + 2 * ε ≠ 0) :
    ∑ x : β × β, ∑ y : β × β, ‖pair s (tracelessPart (ε : ℂ) (Matrix.single x y 1))‖ ^ 2 =
      (∑ j, ∑ k, ∑ l, ∑ m, ‖s j k l m‖ ^ 2 + ε * ∑ j, ∑ k, ∑ l, ∑ m, ip (s j k l m) (s l k j m)) / 2
        - (∑ p, ∑ q, ‖∑ j, s j q p j‖ ^ 2 - ‖∑ i, ∑ j, s j i i j‖ ^ 2 / (2 * (Fintype.card β + ε)))
          / (Fintype.card β + 2 * ε) := by
  set t := ∑ i, ∑ j, s j i i j with ht0
  set c : ℝ := 1 / 2 * ((Fintype.card β : ℝ) + ε)⁻¹ with hc
  set κ : ℝ := ε * ((Fintype.card β : ℝ) + 2 * ε)⁻¹ with hκ
  let r : β → β → W := fun p q => ∑ j, s j q p j
  let g : β → β → W := fun p q => r p q - (c : ℂ) • if p = q then t else 0
  have hrt : ∑ p, r p p = t := rfl
  have key : ∀ p q p' q', ‖pair s (tracelessPart (ε : ℂ) (Matrix.single (p, q) (p', q') 1))‖ ^ 2 =
      1 / 4 * (‖s p p' q q'‖ ^ 2 + 2 * ε * ip (s p p' q q') (s q p' p q') + ‖s q p' p q'‖ ^ 2
        - 2 * κ * ip (s p p' q q' + (ε : ℂ) • s q p' p q') ((if q = q' then g p p' else 0)
          + (if p = p' then g q q' else 0) + (ε : ℂ) • (if p = q' then g q p' else 0)
          + (ε : ℂ) • (if q = p' then g p q' else 0))
        + κ ^ 2 * ‖(if q = q' then g p p' else 0) + (if p = p' then g q q' else 0)
          + (ε : ℂ) • (if p = q' then g q p' else 0) + (ε : ℂ) • (if q = p' then g p q' else 0)‖ ^ 2) := by
    intro p q p' q'
    rw [pair_tracelessPart_single hs ht hε (g := g) fun _ _ => rfl]
    generalize (if q = q' then g p p' else 0) + (if p = p' then g q q' else 0)
          + (ε : ℂ) • (if p = q' then g q p' else 0) + (ε : ℂ) • (if q = p' then g p q' else 0) = Y
    rw [← hκ, ← ip_self, ← ip_self, ← ip_self, ← ip_self, ip_smul_left, ip_smul_right]
    simp only [ip_sub_left, ip_sub_right, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right]
    rw [ip_comm Y (s p p' q q'), ip_comm Y (s q p' p q'), ip_comm (s q p' p q') (s p p' q q')]
    linear_combination (1 / 4 * ip (s q p' p q') (s q p' p q')) * hε
  have r1 : ∑ p, ∑ q, ∑ p', ∑ q', ‖s p p' q q'‖ ^ 2 = ∑ j, ∑ k, ∑ l, ∑ m, ‖s j k l m‖ ^ 2 :=
    Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have r2 : ∑ p, ∑ q, ∑ p', ∑ q', ‖s q p' p q'‖ ^ 2 = ∑ j, ∑ k, ∑ l, ∑ m, ‖s j k l m‖ ^ 2 := by
    rw [Finset.sum_comm]; exact r1
  have r3 : ∑ p, ∑ q, ∑ p', ∑ q', ip (s p p' q q') (s q p' p q') =
      ∑ j, ∑ k, ∑ l, ∑ m, ip (s j k l m) (s l k j m) := Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have g1 : ∑ p, ∑ q, ‖g p q‖ ^ 2 = ∑ p, ∑ q, ‖r p q‖ ^ 2 - 2 * c * ‖t‖ ^ 2 + c ^ 2 * Fintype.card β * ‖t‖ ^ 2 := by
    have e1 : ∀ p q, ‖g p q‖ ^ 2 = ‖r p q‖ ^ 2 - 2 * c * (if p = q then ip (r p q) t else 0)
        + c ^ 2 * (if p = q then ‖t‖ ^ 2 else 0) := by
      intro p q
      simp only [← ip_self, g, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right]
      rw [ip_comm (if p = q then t else 0) (r p q)]
      split_ifs
      · ring
      · simp [ip_zero_right]
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← ip_sum_left, hrt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ip_self]
    ring
  have g2 : ∑ p, ∑ q, ip (r p q) (g p q) = ∑ p, ∑ q, ‖r p q‖ ^ 2 - c * ‖t‖ ^ 2 := by
    have e1 : ∀ p q, ip (r p q) (g p q) = ‖r p q‖ ^ 2 - c * (if p = q then ip (r p q) t else 0) := by
      intro p q
      simp only [← ip_self, g, ip_sub_right, ip_smul_right, ip_ite_right]
    simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← ip_sum_left, hrt, ip_self]
  have g3 : ‖∑ p, g p p‖ ^ 2 = (1 - c * Fintype.card β) ^ 2 * ‖t‖ ^ 2 := by
    have e1 : ∑ p, g p p = ((1 - c * Fintype.card β : ℝ) : ℂ) • t := by
      simp only [g, ite_true, Finset.sum_sub_distrib, hrt, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ]; push_cast; module
    rw [e1, ← ip_self, ip_smul_left, ip_smul_right, ip_self]; ring
  simp only [Fintype.sum_prod_type, key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, r1, r2, r3,
    sum_sq_four hε g, sum_inner_four hs ht ε g]
  change 1 / 4 * (_ + _ + _ - 2 * κ * (4 * ε * ∑ p, ∑ q, ip (r p q) (g p q)) + _) =
    _ - (∑ p, ∑ q, ‖r p q‖ ^ 2 - _) / _
  rw [g1, g2, g3]
  exact weight_arith hε h1 h2 _ _ _ _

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

namespace UnitFamily

variable {d : α → α → β → β → W →ₗ[ℂ] W} {v : W} {L : ℝ}

lemma sum_second_diag (h : UnitFamily d v L) (l m : β) : ∑ j, second d v j j l m = 0 := by
  simp only [second]
  rw [Finset.sum_comm]
  have h1 : ∀ a, ∑ j, ∑ b, d a b j j (d b a l m v) = ∑ b, (d a a l m v - d b b l m v) := by
    intro a
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [h.trace_right]; simp
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.smul_sum, h.left, smul_zero, sub_zero]

lemma sum_second_swap (h : UnitFamily d v L) : ∑ i, ∑ j, second d v j i i j = (L : ℂ) • v := by
  rw [← h.cas]
  simp only [second]
  have e := Fintype.sum_equiv (⟨fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1), fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1),
    fun _ => rfl, fun _ => rfl⟩ : β × β × α × α ≃ α × α × β × β)
    (fun p => d p.2.2.1 p.2.2.2 p.2.1 p.1 (d p.2.2.2 p.2.2.1 p.1 p.2.1 v))
    (fun p => d p.2.1 p.1 p.2.2.2 p.2.2.1 (d p.1 p.2.1 p.2.2.1 p.2.2.2 v)) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using e

/-- The partial trace of the second moments has squared norm at least `L² / n`. -/
theorem sum_partial_ge [Nonempty β] (h : UnitFamily d v L) :
    L ^ 2 / Fintype.card β ≤ ∑ p, ∑ q, ‖∑ j, second d v j q p j‖ ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 Fintype.card_pos
  have h1 : L ^ 2 = ‖∑ i, ∑ j, second d v j i i j‖ ^ 2 := by
    rw [h.sum_second_swap, ← ip_self, ip_smul_left, ip_smul_right, ip_self, h.norm_v]; ring
  have h2 : ‖∑ i, ∑ j, second d v j i i j‖ ^ 2 ≤ Fintype.card β * ∑ i, ‖∑ j, second d v j i i j‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  have h3 : ∑ i, ‖∑ j, second d v j i i j‖ ^ 2 ≤ ∑ p, ∑ q, ‖∑ j, second d v j q p j‖ ^ 2 :=
    Finset.sum_le_sum fun p _ => Finset.single_le_sum (f := fun q => ‖∑ j, second d v j q p j‖ ^ 2)
      (fun q _ => sq_nonneg _) (Finset.mem_univ p)
  rw [div_le_iff₀ hN, h1]
  nlinarith

end UnitFamily

/-- The weights in terms of the second moments. -/
theorem LieRep.weight_eq (R : LieRep (α × β) W) {v : W} {L : ℝ} (h : UnitFamily R.unit v L)
    (hB : ∀ Y : Matrix β β ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0) {ε : ℝ} (hε : ε ^ 2 = 1)
    (h1 : (Fintype.card β : ℝ) + ε ≠ 0) (h2 : (Fintype.card β : ℝ) + 2 * ε ≠ 0) :
    R.weight ε v = (∑ j, ∑ k, ∑ l, ∑ m, ‖second R.unit v j k l m‖ ^ 2
        + ε * ∑ j, ∑ k, ∑ l, ∑ m, ip (second R.unit v j k l m) (second R.unit v l k j m)) / 2
      - (∑ p, ∑ q, ‖∑ j, second R.unit v j q p j‖ ^ 2 - L ^ 2 / (2 * (Fintype.card β + ε)))
        / (Fintype.card β + 2 * ε) := by
  have h3 : ‖∑ i, ∑ j, second R.unit v j i i j‖ ^ 2 = L ^ 2 := by
    rw [h.sum_second_swap, ← ip_self, ip_smul_left, ip_smul_right, ip_self, h.norm_v]; ring
  simp only [weight, R.Theta_eq h hB]
  rw [sum_sq_tracelessPart h.second_symm h.sum_second_diag hε h1 h2, h3]

end PathGap

end
