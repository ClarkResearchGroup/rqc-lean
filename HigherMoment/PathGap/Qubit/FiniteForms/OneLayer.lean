import PathGap.Qubit.Words
import RqcLean.Matrix.Positive.IntegerCertificate

/-!
# Reduction of the form of one layer to a finite matrix

`LayerForm n c` is a statement about all functions `X` of labels that are fixed by the average over the layer `0` and
vanish on the labels of its blocks. By `exists_wordSpan_decomp` such a function is a sum `Y + Z`, where `Y` is a
combination of the words `word a b` whose ends lie between blocks and `Z` is orthogonal to these words. The hypothesis
`LabelGap n c` gives the inequality for `Z`, and the inequality for `Y` is the positivity of a matrix whose size is
the number of the words.

The matrix `oneEnt` contains a multiple of the square of the sum of `Y` over the labels of each block. These sums are
zero, so the additional term does not change the form, but it makes the matrix positive definite.

## Main results

* `blockSum_eq_zero`: a function that vanishes on the labels of the blocks is orthogonal to their indicator functions;
* `oneForm_vec`: the entries of the matrix are the values of the form on the words;
* `layerForm_of_check`: an accepted certificate for the matrix and `LabelGap n c` give `LayerForm n c`.
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

variable {n : ℕ}

/-! ## The integer matrix -/

/-- `4 ^ n` times the inner product of two words. -/
def gramZ (n a b a' b' : ℕ) : ℤ := 2 ^ (n - (b - a)) * 2 ^ (n - (b' - a')) * (4 ^ (min b b' - max a a') - 1)

/-- `2 ^ n` times the sum of the values of `word a b`. -/
def sumZ (n : ℕ) (I : ℕ × ℕ) : ℤ := 2 ^ (n - (I.2 - I.1)) * (4 ^ (I.2 - I.1) - 1)

/-- `2 ^ n` times the sum of the values of `word a b` on the labels supported on the interval `B`. -/
def blockZ (n : ℕ) (I B : ℕ × ℕ) : ℤ := 2 ^ (n - (I.2 - I.1)) * (4 ^ (min B.2 I.2 - max B.1 I.1) - 1)

/-- The number `a` is the middle of an edge of the layer `1`. -/
def isMid (n a : ℕ) : Bool := decide (0 < a) && (decide (a < n) && decide ((a - 1) % 2 = 1))

/-- `25 * 4 ^ n` times the inner product of the average of `word a b` over the layer `1` with `word a' b'`. -/
def avgZ (n a b a' b' : ℕ) : ℤ :=
  bif isMid n a then
    bif isMid n b then
      4 * (gramZ n (a - 1) (b - 1) a' b' + gramZ n (a - 1) (b + 1) a' b' + gramZ n (a + 1) (b - 1) a' b'
        + gramZ n (a + 1) (b + 1) a' b')
    else 10 * (gramZ n (a - 1) b a' b' + gramZ n (a + 1) b a' b')
  else
    bif isMid n b then 10 * (gramZ n a (b - 1) a' b' + gramZ n a (b + 1) a' b') else 25 * gramZ n a b a' b'

/-- The matrix of the form of one layer on the words `word a b`, with integer coefficients `α, β, δ` and the weight
`lam` for the sums over the intervals in the list `bl`. -/
def oneEnt (n : ℕ) (α β δ lam : ℤ) (bl : List (ℕ × ℕ)) (I J : ℕ × ℕ) : ℤ :=
  α * gramZ n I.1 I.2 J.1 J.2 - β * avgZ n I.1 I.2 J.1 J.2 + δ * (sumZ n I * sumZ n J)
    + lam * (bl.map fun B => blockZ n I B * blockZ n J B).sum

/-! ## The bilinear form -/

/-- The sum of the values of a function of labels on the nonzero labels supported on the interval `B`. -/
def blockSum (B : ℕ × ℕ) (f : PauliLabel n → ℝ) : ℝ := (siteInd (ival B.1 B.2) : PauliLabel n → ℝ) ⬝ᵥ f

theorem blockSum_add (B : ℕ × ℕ) (f g : PauliLabel n → ℝ) : blockSum B (f + g) = blockSum B f + blockSum B g :=
  dotProduct_add _ _ _

theorem blockSum_smul (B : ℕ × ℕ) (c : ℝ) (f : PauliLabel n → ℝ) : blockSum B (c • f) = c * blockSum B f := by
  rw [blockSum, dotProduct_smul, smul_eq_mul, blockSum]

/-- The sum of `blockSum B f * blockSum B g` over the intervals `B` in a list, as a bilinear form. -/
def blockForm (n : ℕ) (bl : List (ℕ × ℕ)) : (PauliLabel n → ℝ) →ₗ[ℝ] (PauliLabel n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => (bl.map fun B => blockSum B f * blockSum B g).sum)
    (fun f f' g => by simp only [blockSum_add, add_mul, List.sum_map_add])
    (fun c f g => by simp only [blockSum_smul, mul_assoc, List.sum_map_mul_left, smul_eq_mul])
    (fun f g g' => by simp only [blockSum_add, mul_add, List.sum_map_add])
    (fun c f g => by simp only [blockSum_smul, mul_left_comm _ c, List.sum_map_mul_left, smul_eq_mul])

theorem blockForm_apply (bl : List (ℕ × ℕ)) (f g : PauliLabel n → ℝ) :
    blockForm n bl f g = (bl.map fun B => blockSum B f * blockSum B g).sum := rfl

theorem blockForm_symm (bl : List (ℕ × ℕ)) (f g : PauliLabel n → ℝ) : blockForm n bl f g = blockForm n bl g f := by
  simp only [blockForm_apply, mul_comm]

theorem blockForm_self_eq_zero {bl : List (ℕ × ℕ)} {f : PauliLabel n → ℝ} (h : ∀ B ∈ bl, blockSum B f = 0) :
    blockForm n bl f f = 0 := by
  rw [blockForm_apply]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hx
  rw [h B hB, zero_mul]

theorem sum_add_apply (f g : PauliLabel n → ℝ) : ∑ p, (f + g) p = ∑ p, f p + ∑ p, g p := by
  simp [Finset.sum_add_distrib]

theorem sum_smul_apply (c : ℝ) (f : PauliLabel n → ℝ) : ∑ p, (c • f) p = c * ∑ p, f p := by
  simp [Finset.mul_sum]

/-- The bilinear form of one layer. -/
def oneForm (n : ℕ) (α β δ lam : ℝ) (bl : List (ℕ × ℕ)) :
    (PauliLabel n → ℝ) →ₗ[ℝ] (PauliLabel n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => α * (f ⬝ᵥ g) - 25 * β * (layerAvg 1 f ⬝ᵥ g) + δ * ((∑ p, f p) * ∑ p, g p)
      + lam * blockForm n bl f g)
    (fun f f' g => by simp only [add_dotProduct, layerAvg_add, sum_add_apply, map_add, LinearMap.add_apply]; ring)
    (fun c f g => by
      simp only [smul_dotProduct, layerAvg_smul, sum_smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun f g g' => by simp only [dotProduct_add, sum_add_apply, map_add]; ring)
    (fun c f g => by simp only [dotProduct_smul, sum_smul_apply, map_smul, smul_eq_mul]; ring)

theorem oneForm_apply (α β δ lam : ℝ) (bl : List (ℕ × ℕ)) (f g : PauliLabel n → ℝ) :
    oneForm n α β δ lam bl f g = α * (f ⬝ᵥ g) - 25 * β * (layerAvg 1 f ⬝ᵥ g) + δ * ((∑ p, f p) * ∑ p, g p)
      + lam * blockForm n bl f g := rfl

theorem oneForm_symm (α β δ lam : ℝ) (bl : List (ℕ × ℕ)) (f g : PauliLabel n → ℝ) :
    oneForm n α β δ lam bl f g = oneForm n α β δ lam bl g f := by
  rw [oneForm_apply, oneForm_apply, blockForm_symm, dotProduct_comm f g, layerAvg_dot, dotProduct_comm f,
    mul_comm (∑ p, f p)]

/-! ## The entries -/

/-- The word `word a b`, multiplied by `2 ^ n`. -/
def wordVec (n : ℕ) (I : ℕ × ℕ) : PauliLabel n → ℝ := (2 : ℝ) ^ n • word I.1 I.2

theorem two_pow_mul_inv {k : ℕ} (hk : k ≤ n) : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ k = 2 ^ (n - k) := by
  rw [inv_pow, ← div_eq_mul_inv, pow_sub₀ _ two_ne_zero hk, div_eq_mul_inv]

theorem wordVec_eq {I : ℕ × ℕ} (h : I.2 ≤ n) : wordVec n I = (2 : ℝ) ^ (n - (I.2 - I.1)) • siteInd (ival I.1 I.2) := by
  rw [wordVec, word_eq, smul_smul, two_pow_mul_inv (by omega)]

theorem gramZ_cast {a b a' b' : ℕ} (hb : b ≤ n) (hb' : b' ≤ n) :
    (gramZ n a b a' b' : ℝ) = ((2 : ℝ) ^ n • (word a b : PauliLabel n → ℝ)) ⬝ᵥ ((2 : ℝ) ^ n • word a' b') := by
  have h1 := wordVec_eq (n := n) (I := (a, b)) hb
  have h2 := wordVec_eq (n := n) (I := (a', b')) hb'
  simp only [wordVec] at h1 h2
  rw [h1, h2, smul_dotProduct, dotProduct_smul, siteInd_dot, ival_inter, card_ival (by omega), gramZ, smul_eq_mul,
    smul_eq_mul]
  push_cast
  ring

theorem sumZ_cast {I : ℕ × ℕ} (h : I.2 ≤ n) : (sumZ n I : ℝ) = ∑ p, wordVec n I p := by
  rw [wordVec_eq h, sum_smul_apply, sum_siteInd, card_ival h, sumZ]
  push_cast
  ring

theorem blockZ_cast {I : ℕ × ℕ} (h : I.2 ≤ n) (B : ℕ × ℕ) : (blockZ n I B : ℝ) = blockSum B (wordVec n I) := by
  rw [wordVec_eq h, blockSum_smul, blockSum, siteInd_dot, ival_inter, card_ival (by omega), blockZ]
  push_cast
  ring

theorem isMid_iff {a : ℕ} : isMid n a = true ↔ IsSplit n 1 a := by
  simp [isMid, IsSplit]

theorem avgZ_cast {a b a' b' : ℕ} (hab : a < b) (hb : b ≤ n) (hb' : b' ≤ n) :
    (avgZ n a b a' b' : ℝ) = 25 * (layerAvg 1 ((2 : ℝ) ^ n • (word a b : PauliLabel n → ℝ))
      ⬝ᵥ ((2 : ℝ) ^ n • word a' b')) := by
  have hs : ∀ (x y : PauliLabel n → ℝ), (2 : ℝ) ^ n • (x + y) = (2 : ℝ) ^ n • x + (2 : ℝ) ^ n • y := smul_add _
  rw [layerAvg_smul, avgZ]
  by_cases h1 : IsSplit n 1 a <;> by_cases h2 : IsSplit n 1 b
  · have h2' := h2.2.1
    rw [isMid_iff.2 h1, isMid_iff.2 h2, layerAvg_word_both h1 h2 hab, smul_comm, hs, hs, hs, smul_dotProduct,
      add_dotProduct, add_dotProduct, add_dotProduct, ← gramZ_cast (by omega) hb', ← gramZ_cast (by omega) hb',
      ← gramZ_cast (by omega) hb', ← gramZ_cast (by omega) hb']
    simp only [Bool.cond_true, smul_eq_mul]
    push_cast
    ring
  · rw [isMid_iff.2 h1, Bool.eq_false_iff.2 (isMid_iff.not.2 h2), layerAvg_word_left h1 h2 hab, smul_comm, hs,
      smul_dotProduct, add_dotProduct, ← gramZ_cast hb hb', ← gramZ_cast hb hb']
    simp only [Bool.cond_true, Bool.cond_false, smul_eq_mul]
    push_cast
    ring
  · have h2' := h2.2.1
    rw [Bool.eq_false_iff.2 (isMid_iff.not.2 h1), isMid_iff.2 h2, layerAvg_word_right h1 h2 hab, smul_comm, hs,
      smul_dotProduct, add_dotProduct, ← gramZ_cast (by omega) hb', ← gramZ_cast (by omega) hb']
    simp only [Bool.cond_true, Bool.cond_false, smul_eq_mul]
    push_cast
    ring
  · rw [Bool.eq_false_iff.2 (isMid_iff.not.2 h1), Bool.eq_false_iff.2 (isMid_iff.not.2 h2), layerAvg_word_none h1 h2,
      ← gramZ_cast hb hb']
    simp only [Bool.cond_false]
    push_cast
    ring

/-- The matrix `oneEnt` contains the values of the form on the words. -/
theorem oneForm_vec (α β δ lam : ℤ) (bl : List (ℕ × ℕ)) {I J : ℕ × ℕ} (hI : I.1 < I.2 ∧ I.2 ≤ n) (hJ : J.2 ≤ n) :
    oneForm n α β δ lam bl (wordVec n I) (wordVec n J) = oneEnt n α β δ lam bl I J := by
  rw [oneForm_apply, blockForm_apply, oneEnt, ← sumZ_cast hI.2, ← sumZ_cast hJ]
  simp only [← blockZ_cast hI.2, ← blockZ_cast hJ]
  push_cast
  rw [avgZ_cast hI.1 hI.2 hJ, gramZ_cast hI.2 hJ, List.map_map]
  have e : (Int.cast ∘ fun B => blockZ n I B * blockZ n J B : ℕ × ℕ → ℝ)
      = fun B => (blockZ n I B : ℝ) * (blockZ n J B : ℝ) := by
    funext B
    simp
  rw [e]
  simp only [wordVec]
  ring

/-! ## Blocks -/

/-- The interval `B` is a block of the completed layer `ℓ`: an edge, or a site that lies on no edge. -/
def IsBlockPair (n ℓ : ℕ) (B : ℕ × ℕ) : Prop :=
  B.2 ≤ n ∧ ((B.2 = B.1 + 2 ∧ B.1 % 2 = ℓ) ∨
    (B.2 = B.1 + 1 ∧ ¬ (B.1 % 2 = ℓ ∧ B.1 + 1 < n) ∧ ¬ (0 < B.1 ∧ (B.1 - 1) % 2 = ℓ)))

instance (n ℓ : ℕ) (B : ℕ × ℕ) : Decidable (IsBlockPair n ℓ B) := by unfold IsBlockPair; infer_instance

theorem onBlock_of_isBlockPair {ℓ : ℕ} {B : ℕ × ℕ} (hB : IsBlockPair n ℓ B) {p : PauliLabel n}
    (hp : ∀ k, p k ≠ 0 → k ∈ (ival B.1 B.2 : Finset (Fin n))) : OnBlock ℓ p := by
  obtain ⟨hn, ⟨h2, hl⟩ | ⟨h2, h3, h4⟩⟩ := hB
  · refine Or.inl ⟨⟨B.1, by omega⟩, hl, fun k hL hR => ?_⟩
    by_contra h
    have h1 := mem_ival.1 (hp k h)
    have hL' : k.1 ≠ B.1 := fun e => hL (Fin.ext e)
    have hR' : k.1 ≠ B.1 + 1 := fun e => hR (Fin.ext e)
    omega
  · refine Or.inr ⟨⟨B.1, by omega⟩, fun i hi => ⟨fun e => ?_, fun e => ?_⟩, fun j hj => ?_⟩
    · have e' : B.1 = i.1 := congrArg Fin.val e
      exact h3 ⟨by omega, by omega⟩
    · have e' : B.1 = i.1 + 1 := congrArg Fin.val e
      exact h4 ⟨by omega, by rw [e']; simpa using hi⟩
    · by_contra h
      have h1 := mem_ival.1 (hp j h)
      exact hj (Fin.ext (by simp only; omega))

instance (n ℓ a : ℕ) : Decidable (IsCut n ℓ a) := by unfold IsCut IsSplit; infer_instance

/-- A function that vanishes on the labels of the blocks has sum zero over the labels of a block. -/
theorem blockSum_eq_zero {ℓ : ℕ} {B : ℕ × ℕ} (hB : IsBlockPair n ℓ B) {X : PauliLabel n → ℝ}
    (hX : ∀ p, OnBlock ℓ p → X p = 0) : blockSum B X = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [siteInd]
  split_ifs with h
  · rw [hX p (onBlock_of_isBlockPair hB h.2), mul_zero]
  · rw [zero_mul]

theorem isCut_of_isBlockPair {ℓ : ℕ} {B : ℕ × ℕ} (hB : IsBlockPair n ℓ B) : IsCut n ℓ B.1 ∧ IsCut n ℓ B.2 := by
  obtain ⟨hn, h⟩ := hB
  unfold IsCut IsSplit
  omega

theorem siteInd_ival_mem_wordSpan {ℓ a b : ℕ} (ha : IsCut n ℓ a) (hb : IsCut n ℓ b) :
    (siteInd (ival a b) : PauliLabel n → ℝ) ∈ wordSpan n ℓ := by
  have h := (wordSpan n ℓ).smul_mem ((2 : ℝ) ^ (b - a)) (word_mem_wordSpan ha hb)
  rwa [word_eq, smul_smul, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_smul] at h

theorem siteInd_univ_mem_wordSpan (ℓ : ℕ) : (siteInd Finset.univ : PauliLabel n → ℝ) ∈ wordSpan n ℓ := by
  rw [← ival_zero_self]
  exact siteInd_ival_mem_wordSpan ⟨Nat.zero_le _, fun h => absurd h.1 (lt_irrefl _)⟩
    ⟨le_rfl, fun h => absurd h.2.1 (lt_irrefl _)⟩

/-- The decomposition along the words: `X = Y + Z`, where `Y` lies in the span of the words, has the same sum as `X`
and sum zero over every block, and `Z` is orthogonal to the words. -/
theorem exists_word_decomp (ℓ ℓ' : ℕ) {X : PauliLabel n → ℝ} (h0 : X 0 = 0) (hX : layerAvg ℓ X = X)
    (hb : ∀ p, OnBlock ℓ p → X p = 0) :
    ∃ Y ∈ wordSpan n ℓ, ∃ Z, X = Y + Z ∧ layerAvg ℓ Z = Z ∧ (∀ f ∈ wordSpan n ℓ, Z ⬝ᵥ f = 0) ∧
      layerAvg ℓ' Z ⬝ᵥ layerAvg ℓ' Y = 0 ∧ Z 0 = 0 ∧ ∑ p, Z p = 0 ∧ ∀ B, IsBlockPair n ℓ B → blockSum B Y = 0 := by
  obtain ⟨Y, hY, h1, h2, h3⟩ := exists_wordSpan_decomp (ℓ' := ℓ') hX
  have hY0 := apply_zero_of_mem_wordSpan hY
  have hZ0 : (X - Y) 0 = 0 := by rw [Pi.sub_apply, h0, hY0, sub_zero]
  refine ⟨Y, hY, X - Y, (add_sub_cancel Y X).symm, h1, h2, h3 Y hY, hZ0, ?_, fun B hB => ?_⟩
  · rw [← siteInd_univ_dot hZ0, dotProduct_comm]
    exact h2 _ (siteInd_univ_mem_wordSpan ℓ)
  · obtain ⟨c1, c2⟩ := isCut_of_isBlockPair hB
    have h4 := h2 _ (siteInd_ival_mem_wordSpan c1 c2)
    rw [dotProduct_comm, dotProduct_sub, sub_eq_zero] at h4
    rw [blockSum, ← h4]
    exact blockSum_eq_zero hB hb

theorem sum_sq_eq_dot (f : PauliLabel n → ℝ) : ∑ p, f p ^ 2 = f ⬝ᵥ f := by
  simp only [dotProduct, sq]

theorem dot_self_nonneg (f : PauliLabel n → ℝ) : 0 ≤ f ⬝ᵥ f := by
  rw [← sum_sq_eq_dot]
  exact Finset.sum_nonneg fun p _ => sq_nonneg _

/-- The numbers `a < b` are cuts between the blocks of the completed layer `ℓ`. -/
def IsCutPair (n ℓ a b : ℕ) : Prop := IsCut n ℓ a ∧ IsCut n ℓ b ∧ a < b

instance (n ℓ a b : ℕ) : Decidable (IsCutPair n ℓ a b) := by unfold IsCutPair; infer_instance

/-- The certificate `C` contains a row for the word from `a` to `b`. -/
def HasRow {ι : Type*} (C : List ((ℕ × ℕ) × ι)) (a b : ℕ) : Prop := (a, b) ∈ C.map Prod.fst

instance {ι : Type*} (C : List ((ℕ × ℕ) × ι)) (a b : ℕ) : Decidable (HasRow C a b) := by unfold HasRow; infer_instance

/-- The span of the words is contained in the span of the vectors of the certificate. -/
theorem wordSpan_le_of_cover {ℓ : ℕ} {ι : Type*} {C : List ((ℕ × ℕ) × ι)}
    (h : ∀ a ≤ n, ∀ b ≤ n, IsCutPair n ℓ a b → HasRow C a b) :
    wordSpan n ℓ ≤ Submodule.span ℝ {x | ∃ R ∈ C, x = wordVec n R.1} := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  rcases Nat.lt_or_ge a b with hab | hab
  · obtain ⟨R, hR, hRe⟩ := List.mem_map.1 (h a ha.1 b hb.1 ⟨ha, hb, hab⟩)
    have h1 : wordVec n R.1 ∈ Submodule.span ℝ {x : PauliLabel n → ℝ | ∃ R ∈ C, x = wordVec n R.1} :=
      Submodule.subset_span ⟨R, hR, rfl⟩
    have h2 := Submodule.smul_mem _ ((2 : ℝ) ^ n)⁻¹ h1
    rwa [wordVec, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, hRe] at h2
  · rw [word_of_le hab]
    exact Submodule.zero_mem _

/-- An accepted certificate for the matrix `oneEnt` gives the inequality of `LayerForm n c`, if the bound `c` holds
for functions of labels. The number `γ` is a lower bound for `c ^ 2`. -/
theorem layerForm_of_check {c γ t : ℝ} {α β δ lam S D : ℤ} {bl : List (ℕ × ℕ)} {C : List ((ℕ × ℕ) × List ℤ)}
    (hn : 1 ≤ n) (hgap : LabelGap n c) (hS : 0 < S) (hD : 0 ≤ D)
    (hcheck : QuadCert.check (oneEnt n α β δ lam bl) S D C = true)
    (hrows : ∀ R ∈ C, R.1.1 < R.1.2 ∧ R.1.2 ≤ n)
    (hcover : ∀ a ≤ n, ∀ b ≤ n, IsCutPair n 0 a b → HasRow C a b)
    (hbl : ∀ B ∈ bl, IsBlockPair n 0 B) (ht : 0 < t) (hα : (α : ℝ) = t * (γ * numLabels n ^ 2))
    (hβ : 25 * (β : ℝ) = t * numLabels n ^ 2) (hδ : (δ : ℝ) = t * ((1 - γ) * (numLabels n - certConst n)))
    (hK : 0 ≤ certConst n) (hγ : γ ≤ c ^ 2) : LayerForm n c := by
  intro X h0 hX hb
  obtain ⟨Y, hY, Z, rfl, hZ, hZY, hPZY, hZ0, hZs, hYb⟩ := exists_word_decomp 0 1 h0 hX hb
  have hY0 := apply_zero_of_mem_wordSpan hY
  have hN := numLabels_pos hn
  have hs : ∑ p, (Y + Z) p = ∑ p, Y p := by rw [sum_add_apply, hZs, add_zero]
  have hform := QuadCert.bilin_nonneg_of_check (oneForm n α β δ lam bl) (oneForm_symm _ _ _ _ _) (wordVec n) hS hD
    hcheck (fun R hR T hT => oneForm_vec α β δ lam bl (hrows R hR) (hrows T hT).2) (wordSpan_le_of_cover hcover hY)
  rw [oneForm_apply, blockForm_self_eq_zero fun B hB => hYb B (hbl B hB), hα, hβ, hδ, mul_zero, add_zero] at hform
  have hgZ := hgap Z hZ0 hZs hZ
  rw [sum_sq_eq_dot, sum_sq_eq_dot] at hgZ
  have hPY : layerAvg 1 Y ⬝ᵥ layerAvg 1 Y = layerAvg 1 Y ⬝ᵥ Y := by rw [← layerAvg_dot, layerAvg_idem]
  have e1 : ∑ p, centered (Y + Z) p ^ 2 = Y ⬝ᵥ Y + Z ⬝ᵥ Z - (∑ p, Y p) ^ 2 / numLabels n := by
    rw [sum_sq_eq_dot, centered_dot_centered hn h0 h0, hs, add_dotProduct, dotProduct_add, dotProduct_add, hZY Y hY,
      dotProduct_comm Y Z, hZY Y hY]
    ring
  have hP0 : layerAvg 1 (Y + Z) 0 = 0 := by rw [layerAvg_apply_zero, h0]
  have e2 : ∑ p, layerAvg 1 (centered (Y + Z)) p ^ 2
      = layerAvg 1 Y ⬝ᵥ Y + layerAvg 1 Z ⬝ᵥ layerAvg 1 Z - (∑ p, Y p) ^ 2 / numLabels n := by
    rw [sum_sq_eq_dot, layerAvg_centered 1 h0, centered_dot_centered hn hP0 hP0, sum_layerAvg, hs, layerAvg_add,
      add_dotProduct, dotProduct_add, dotProduct_add, hPZY, dotProduct_comm (layerAvg 1 Y) (layerAvg 1 Z), hPZY, hPY]
    ring
  have hCS := dot_self_nonneg (centered Y)
  rw [centered_dot_centered hn hY0 hY0] at hCS
  rw [e1, e2, hs]
  generalize Y ⬝ᵥ Y = a at *
  generalize Z ⬝ᵥ Z = b at *
  generalize layerAvg 1 Y ⬝ᵥ Y = a' at *
  generalize layerAvg 1 Z ⬝ᵥ layerAvg 1 Z = b' at *
  generalize ∑ p, Y p = s at *
  generalize numLabels n = N at *
  generalize certConst n = K at *
  have k1 : 0 ≤ γ * N ^ 2 * a - N ^ 2 * a' + (1 - γ) * (N - K) * s ^ 2 := by
    refine nonneg_of_mul_nonneg_right (hform.trans_eq ?_) ht
    ring
  have k2 : 0 ≤ N ^ 2 * a - N * s ^ 2 := by
    have h := mul_nonneg (sq_nonneg N) hCS
    have e : N ^ 2 * (a - s * s / N) = N ^ 2 * a - N * s ^ 2 := by field_simp
    rwa [e] at h
  have k3 := mul_nonneg (sub_nonneg.2 hγ) (add_nonneg k2 (mul_nonneg hK (sq_nonneg s)))
  have k4 := mul_nonneg (sq_nonneg N) (sub_nonneg.2 hgZ)
  have e3 : N ^ 2 * (c ^ 2 * (a + b - s ^ 2 / N) - (a' + b' - s ^ 2 / N))
      = N ^ 2 * (c ^ 2 * a - a') + N ^ 2 * (c ^ 2 * b - b') + (1 - c ^ 2) * N * s ^ 2 := by
    field_simp
    ring
  rw [e3]
  linarith only [k1, k3, k4]

end PathGap.Qubit

end
