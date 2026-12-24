import PathGap.Qubit.Criterion
import PathGap.Qubit.FiniteForms.OneLayer
import PathGap.Qubit.PauliOps

/-!
# Reduction of the joint form of two layers to a finite matrix

`JointForm n c R S` is a statement about all pairs of functions `X`, `Y` of labels that are invariant under the two
completed layers and vanish on the labels of the blocks. Such functions are linear combinations of the indicator
functions of the labels supported on unions of blocks, so the statement is the positivity of a matrix with one row for
every union of blocks. For `R = S` the Fourier transform disappears, and the unions can be restricted to the
intervals, because `LabelGap n c` gives the inequality on the orthogonal complement of the words.

A set of sites is given by a number `m`, whose binary digits mark the sites. As in the case of one layer the matrix
`jointEnt` contains a multiple of the squares of the sums over the blocks, which vanish for the functions in
`JointForm`.

## Main results

* `signForm_siteInd`: the inner product of an indicator function with the Fourier transform of another one;
* `abs_dot_fourier_le`: the inner product of a function with its Fourier transform is at most the square of its norm;
* `jointForm_vec`: the entries of the matrix are the values of the bilinear form on the indicator functions;
* `jointForm_of_check`: an accepted certificate for all unions of blocks gives `JointForm n c R S`;
* `jointForm_of_check_intervals`: an accepted certificate for the intervals and `LabelGap n c` give `JointForm n c R R`.
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

variable {n : ℕ}

/-! ## Sets of sites as numbers -/

/-- The number of ones among the first `n` binary digits of `m`. -/
def bitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => m % 2 + bitCount n (m / 2)

/-- The set of the sites `k` for which the binary digit `k` of `m` is one. -/
def maskSet (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun k => m.testBit k.1

theorem mem_maskSet {m : ℕ} {k : Fin n} : k ∈ maskSet n m ↔ m.testBit k.1 = true := by simp [maskSet]

theorem maskSet_inter (m m' : ℕ) : maskSet n m ∩ maskSet n m' = maskSet n (m &&& m') := by
  ext k
  simp [mem_maskSet, Nat.testBit_and]

theorem card_maskSet (n m : ℕ) : (maskSet n m).card = bitCount n m := by
  induction n generalizing m with
  | zero => simp [maskSet, bitCount]
  | succ n ih =>
    rw [maskSet, Fin.card_filter_univ_succ, bitCount, ← ih (m / 2), maskSet]
    simp only [Fin.val_succ, Nat.testBit_succ, Fin.val_zero, Nat.testBit_zero, decide_eq_true_eq]
    split_ifs with h
    · rw [h, add_comm]
    · rw [Nat.mod_two_ne_one.1 h, zero_add]

/-! ## The Fourier transform -/

/-- The sum `∑ p q, (-1) ^ (sympl p q) f p g q`, which is `2 ^ n` times the inner product of `f` and `fourier g`. -/
def signForm (f g : PauliLabel n → ℝ) : ℝ := ∑ p, f p * ∑ q, sgn (sympl p q) * g q

theorem dot_fourier (f g : PauliLabel n → ℝ) : f ⬝ᵥ fourier g = signForm f g / 2 ^ n := by
  simp only [dotProduct, fourier, signForm, Finset.sum_div, mul_div_assoc]

theorem signForm_symm (f g : PauliLabel n → ℝ) : signForm f g = signForm g f := by
  simp only [signForm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [sympl_comm]; ring

theorem signForm_add_left (f f' g : PauliLabel n → ℝ) : signForm (f + f') g = signForm f g + signForm f' g := by
  simp only [signForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem signForm_smul_left (c : ℝ) (f g : PauliLabel n → ℝ) : signForm (c • f) g = c * signForm f g := by
  simp only [signForm, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem signForm_add_right (f g g' : PauliLabel n → ℝ) : signForm f (g + g') = signForm f g + signForm f g' := by
  rw [signForm_symm, signForm_add_left, signForm_symm g, signForm_symm g']

theorem signForm_smul_right (c : ℝ) (f g : PauliLabel n → ℝ) : signForm f (c • g) = c * signForm f g := by
  rw [signForm_symm, signForm_smul_left, signForm_symm]

theorem signForm_sub_left (f f' g : PauliLabel n → ℝ) : signForm (f - f') g = signForm f g - signForm f' g := by
  simp only [signForm, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem signForm_sub_right (f g g' : PauliLabel n → ℝ) : signForm f (g - g') = signForm f g - signForm f g' := by
  rw [signForm_symm, signForm_sub_left, signForm_symm g, signForm_symm g']

/-- The inner product of a function with its Fourier transform is at most the square of its norm. -/
theorem abs_dot_fourier_le (f : PauliLabel n → ℝ) : |f ⬝ᵥ fourier f| ≤ f ⬝ᵥ f := by
  have h0 : fourier f ⬝ᵥ fourier f = f ⬝ᵥ f := by rw [fourier_dot, fourier_fourier]
  have h1 := dot_self_nonneg (f + fourier f)
  have h2 := dot_self_nonneg (f - fourier f)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, h0, fourier_dot] at h1
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h0, fourier_dot] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem sum_site_sgn (v : ZMod 2 × ZMod 2) :
    ∑ a : ZMod 2 × ZMod 2, sgn (v.1 * a.2 + v.2 * a.1) = if v = 0 then 4 else 0 := by
  have h : ∀ v : ZMod 2 × ZMod 2, ∑ a : ZMod 2 × ZMod 2, (if v.1 * a.2 + v.2 * a.1 = 0 then (1 : ℤ) else -1)
      = if v = 0 then 4 else 0 := by decide +kernel
  have h' := congrArg (Int.cast : ℤ → ℝ) (h v)
  push_cast at h'
  exact h'

theorem sum_sgn_mul_labelInd (J : Finset (Fin n)) (p : PauliLabel n) :
    ∑ q, sgn (sympl p q) * labelInd J q = 4 ^ J.card * labelInd Jᶜ p := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (ZMod 2 × ZMod 2)))
    fun k a => sgn ((p k).1 * a.2 + (p k).2 * a.1) * if a = 0 ∨ k ∈ J then (1 : ℝ) else 0
  rw [Fintype.piFinset_univ] at h
  have e : ∀ q : PauliLabel n, sgn (sympl p q) * labelInd J q
      = ∏ k, sgn ((p k).1 * (q k).2 + (p k).2 * (q k).1) * if q k = 0 ∨ k ∈ J then (1 : ℝ) else 0 := by
    intro q
    rw [Finset.prod_mul_distrib, ← labelInd_eq_prod, sympl, sgn_sum]
  rw [Finset.sum_congr rfl fun q _ => e q, ← h, labelInd_eq_prod, ← Finset.prod_const, ← Finset.prod_ite_mem_eq J,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ J
  · simp only [hk, or_true, ite_true, mul_one, sum_site_sgn, Finset.mem_compl, not_true_eq_false, or_false]
    split_ifs <;> norm_num
  · simp [hk]

theorem signForm_labelInd (I J : Finset (Fin n)) : signForm (labelInd I) (labelInd J) = 4 ^ (I ∪ J).card := by
  have h1 : I ∩ Jᶜ = I \ J := by ext k; simp
  simp only [signForm, sum_sgn_mul_labelInd]
  rw [Finset.sum_congr rfl fun p _ => mul_left_comm (labelInd I p) (4 ^ J.card : ℝ) (labelInd Jᶜ p), ← Finset.mul_sum]
  simp only [labelInd_mul, sum_labelInd]
  rw [h1, ← pow_add, Finset.card_union, ← Finset.card_sdiff_add_card_inter I J]
  congr 1
  omega

theorem signForm_siteInd (I J : Finset (Fin n)) :
    signForm (siteInd I) (siteInd J) = 4 ^ (I ∪ J).card - 4 ^ I.card - 4 ^ J.card + 1 := by
  rw [siteInd_eq, siteInd_eq, signForm_sub_left, signForm_sub_right, signForm_sub_right]
  simp only [signForm_labelInd, Finset.union_empty, Finset.empty_union, Finset.card_empty, pow_zero]
  ring

/-! ## The bilinear form of a pair of functions -/

/-- The form `a ⟨X', Y'⟩ + b ⟨X', F Y'⟩ + (∑ X) (∑ Y)`, where `X', Y'` are the centred functions. -/
def qVal (a b : ℝ) (X Y : PauliLabel n → ℝ) : ℝ :=
  a * (centered X ⬝ᵥ centered Y) + b * (centered X ⬝ᵥ fourier (centered Y)) + (∑ p, X p) * ∑ p, Y p

/-- `JointForm` in terms of the form `qVal`. -/
theorem jointForm_of_qVal {c R S : ℝ}
    (h : ∀ X Y : PauliLabel n → ℝ, X 0 = 0 → Y 0 = 0 → BlockInvariant 0 X → BlockInvariant 1 Y →
      (∀ p, OnBlock 0 p → X p = 0) → (∀ p, OnBlock 1 p → Y p = 0) →
      0 ≤ c * qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) X X + c * qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) Y Y
        - 2 * qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) X Y) : JointForm n c R S := by
  intro X Y h1 h2 h3 h4 h5 h6
  refine (h X Y h1 h2 h3 h4 h5 h6).trans_eq ?_
  have e : ∀ f g : PauliLabel n → ℝ, ∑ p, f p * g p = f ⬝ᵥ g := fun _ _ => rfl
  simp only [crossForm, e, qVal]
  rw [dotProduct_comm (centered Y) (centered X), dotProduct_comm (centered Y) (fourier (centered X)),
    fourier_dot]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem qVal_self_nonneg {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (X : PauliLabel n → ℝ) :
    0 ≤ qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) X X := by
  have h := abs_le.1 (abs_dot_fourier_le (centered X))
  have h1 := mul_nonneg (inv_nonneg.2 hR.le) (sub_nonneg.2 h.2)
  have h2 := mul_nonneg (inv_nonneg.2 hS.le) (neg_le_iff_add_nonneg.1 h.1)
  rw [qVal]
  nlinarith only [h1, h2, mul_self_nonneg (∑ p, X p)]

theorem signForm_siteInd_univ {X : PauliLabel n → ℝ} (h0 : X 0 = 0) :
    signForm X (siteInd Finset.univ) = -∑ p, X p := by
  rw [signForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p = 0
  · rw [hp, h0, zero_mul, neg_zero]
  · have h1 : ∀ q : PauliLabel n, sgn (sympl p q) * siteInd Finset.univ q
        = sgn (sympl p q) - if q = 0 then 1 else 0 := by
      intro q
      rw [siteInd_univ_apply]
      split_ifs with h
      · simp [h, sympl_comm p 0]
      · simp
    rw [Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_sub_distrib, sum_sgn_of_ne hp]
    simp

/-- The form `qVal` in terms of the functions before centring. -/
theorem qVal_eq (hn : 1 ≤ n) (a b : ℝ) {X Y : PauliLabel n → ℝ} (hX : X 0 = 0) (hY : Y 0 = 0) :
    qVal a b X Y = a * (X ⬝ᵥ Y) + b / 2 ^ n * signForm X Y
      + (1 - a / numLabels n + b / 2 ^ n / numLabels n) * ((∑ p, X p) * ∑ p, Y p) := by
  have hN := (numLabels_pos hn).ne'
  have hu : signForm (siteInd Finset.univ : PauliLabel n → ℝ) (siteInd Finset.univ) = -numLabels n := by
    rw [signForm_siteInd_univ (siteInd_zero _), sum_siteInd_univ]
  have h : signForm (centered X) (centered Y) = signForm X Y + (∑ p, X p) * (∑ p, Y p) / numLabels n := by
    rw [centered_eq hX, centered_eq hY, signForm_sub_left, signForm_sub_right, signForm_sub_right, signForm_smul_left,
      signForm_smul_left, signForm_smul_right, signForm_smul_right, hu, signForm_siteInd_univ hX,
      signForm_symm (siteInd Finset.univ) Y, signForm_siteInd_univ hY]
    field_simp
    ring
  rw [qVal, centered_dot_centered hn hX hY, dot_fourier, h]
  ring

/-! ## The integer matrix -/

/-- The matrix of the joint form on the indicator functions. The index `(l, m)` stands for the function of the layer `0`
(`l = false`) or `1` (`l = true`) with the set of sites `m`, multiplied by a power of two. The lists `b0`, `b1`
contain the blocks. -/
def jointEnt (n : ℕ) (A B E cn cd lam : ℤ) (b0 b1 : List ℕ) (I J : Bool × ℕ) : ℤ :=
  2 ^ (n - bitCount n I.2) * 2 ^ (n - bitCount n J.2) *
    ((bif I.1 == J.1 then cn else -cd) *
        (A * (4 ^ bitCount n (I.2 &&& J.2) - 1)
          + B * (4 ^ (bitCount n I.2 + bitCount n J.2 - bitCount n (I.2 &&& J.2)) - 4 ^ bitCount n I.2
            - 4 ^ bitCount n J.2 + 1)
          + E * ((4 ^ bitCount n I.2 - 1) * (4 ^ bitCount n J.2 - 1)))
      + bif I.1 == J.1 then
          lam * ((bif I.1 then b1 else b0).map fun b =>
            (4 ^ bitCount n (b &&& I.2) - 1) * (4 ^ bitCount n (b &&& J.2) - 1)).sum
        else 0)

/-- The form `A ⟨f, g⟩ + B signForm f g + E (∑ f) (∑ g)`. -/
def qForm (n : ℕ) (A B E : ℝ) : (PauliLabel n → ℝ) →ₗ[ℝ] (PauliLabel n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => A * (f ⬝ᵥ g) + B * signForm f g + E * ((∑ p, f p) * ∑ p, g p))
    (fun f f' g => by simp only [add_dotProduct, signForm_add_left, sum_add_apply]; ring)
    (fun c f g => by simp only [smul_dotProduct, signForm_smul_left, sum_smul_apply, smul_eq_mul]; ring)
    (fun f g g' => by simp only [dotProduct_add, signForm_add_right, sum_add_apply]; ring)
    (fun c f g => by simp only [dotProduct_smul, signForm_smul_right, sum_smul_apply, smul_eq_mul]; ring)

theorem qForm_apply (A B E : ℝ) (f g : PauliLabel n → ℝ) :
    qForm n A B E f g = A * (f ⬝ᵥ g) + B * signForm f g + E * ((∑ p, f p) * ∑ p, g p) := rfl

theorem qForm_symm (A B E : ℝ) (f g : PauliLabel n → ℝ) : qForm n A B E f g = qForm n A B E g f := by
  rw [qForm_apply, qForm_apply, dotProduct_comm, signForm_symm, mul_comm (∑ p, f p)]

/-- The sum of `⟨1_b, f⟩ ⟨1_b, g⟩` over the sets `b` in a list. -/
def maskForm (n : ℕ) (bl : List ℕ) : (PauliLabel n → ℝ) →ₗ[ℝ] (PauliLabel n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => (bl.map fun b => (siteInd (maskSet n b) ⬝ᵥ f) * (siteInd (maskSet n b) ⬝ᵥ g)).sum)
    (fun f f' g => by simp only [dotProduct_add, add_mul, List.sum_map_add])
    (fun c f g => by simp only [dotProduct_smul, smul_eq_mul, mul_assoc, List.sum_map_mul_left])
    (fun f g g' => by simp only [dotProduct_add, mul_add, List.sum_map_add])
    (fun c f g => by simp only [dotProduct_smul, smul_eq_mul, mul_left_comm _ c, List.sum_map_mul_left])

theorem maskForm_apply (bl : List ℕ) (f g : PauliLabel n → ℝ) :
    maskForm n bl f g = (bl.map fun b => (siteInd (maskSet n b) ⬝ᵥ f) * (siteInd (maskSet n b) ⬝ᵥ g)).sum := rfl

theorem maskForm_symm (bl : List ℕ) (f g : PauliLabel n → ℝ) : maskForm n bl f g = maskForm n bl g f := by
  simp only [maskForm_apply, mul_comm]

theorem maskForm_self_eq_zero {bl : List ℕ} {f : PauliLabel n → ℝ} (h : ∀ b ∈ bl, siteInd (maskSet n b) ⬝ᵥ f = 0) :
    maskForm n bl f f = 0 := by
  rw [maskForm_apply]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  rw [h b hb, zero_mul]

/-- The bilinear form on pairs of functions. -/
def jointBilin (n : ℕ) (A B E cn cd lam : ℝ) (b0 b1 : List ℕ) :
    ((PauliLabel n → ℝ) × (PauliLabel n → ℝ)) →ₗ[ℝ] ((PauliLabel n → ℝ) × (PauliLabel n → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => cn * (qForm n A B E x.1 y.1 + qForm n A B E x.2 y.2)
      - cd * (qForm n A B E x.1 y.2 + qForm n A B E x.2 y.1)
      + lam * (maskForm n b0 x.1 y.1 + maskForm n b1 x.2 y.2))
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

theorem jointBilin_apply (A B E cn cd lam : ℝ) (b0 b1 : List ℕ) (x y : (PauliLabel n → ℝ) × (PauliLabel n → ℝ)) :
    jointBilin n A B E cn cd lam b0 b1 x y = cn * (qForm n A B E x.1 y.1 + qForm n A B E x.2 y.2)
      - cd * (qForm n A B E x.1 y.2 + qForm n A B E x.2 y.1)
      + lam * (maskForm n b0 x.1 y.1 + maskForm n b1 x.2 y.2) := rfl

theorem jointBilin_symm (A B E cn cd lam : ℝ) (b0 b1 : List ℕ) (x y : (PauliLabel n → ℝ) × (PauliLabel n → ℝ)) :
    jointBilin n A B E cn cd lam b0 b1 x y = jointBilin n A B E cn cd lam b0 b1 y x := by
  rw [jointBilin_apply, jointBilin_apply, qForm_symm _ _ _ x.1, qForm_symm _ _ _ x.2, qForm_symm _ _ _ x.1,
    qForm_symm _ _ _ x.2, maskForm_symm b0, maskForm_symm b1]
  ring

/-- The indicator function of the labels supported on the set `m`, multiplied by a power of two. -/
def maskVec (n m : ℕ) : PauliLabel n → ℝ := (2 : ℝ) ^ (n - bitCount n m) • siteInd (maskSet n m)

/-- The pair of functions with the index `(l, m)`. -/
def pairIdx (n : ℕ) (I : Bool × ℕ) : (PauliLabel n → ℝ) × (PauliLabel n → ℝ) :=
  bif I.1 then (0, maskVec n I.2) else (maskVec n I.2, 0)

theorem qForm_maskVec (A B E : ℝ) (m m' : ℕ) : qForm n A B E (maskVec n m) (maskVec n m') =
    2 ^ (n - bitCount n m) * 2 ^ (n - bitCount n m') * (A * (4 ^ bitCount n (m &&& m') - 1)
      + B * (4 ^ (bitCount n m + bitCount n m' - bitCount n (m &&& m')) - 4 ^ bitCount n m - 4 ^ bitCount n m' + 1)
      + E * ((4 ^ bitCount n m - 1) * (4 ^ bitCount n m' - 1))) := by
  rw [maskVec, maskVec, map_smul, map_smul, LinearMap.smul_apply, qForm_apply, siteInd_dot, signForm_siteInd,
    sum_siteInd, sum_siteInd, Finset.card_union, maskSet_inter]
  simp only [card_maskSet, smul_eq_mul]
  ring

theorem maskForm_maskVec (bl : List ℕ) (m m' : ℕ) : maskForm n bl (maskVec n m) (maskVec n m') =
    2 ^ (n - bitCount n m) * 2 ^ (n - bitCount n m') *
      (bl.map fun b => ((4 : ℝ) ^ bitCount n (b &&& m) - 1) * (4 ^ bitCount n (b &&& m') - 1)).sum := by
  rw [maskVec, maskVec, map_smul, map_smul, LinearMap.smul_apply, maskForm_apply]
  simp only [siteInd_dot, maskSet_inter, card_maskSet, smul_eq_mul]
  ring

/-- The matrix `jointEnt` contains the values of the form on the indicator functions. -/
theorem jointForm_vec (A B E cn cd lam : ℤ) (b0 b1 : List ℕ) (I J : Bool × ℕ) :
    jointBilin n A B E cn cd lam b0 b1 (pairIdx n I) (pairIdx n J) = jointEnt n A B E cn cd lam b0 b1 I J := by
  have hs : ∀ (bl : List ℕ) (m m' : ℕ),
      (((bl.map fun b => ((4 : ℤ) ^ bitCount n (b &&& m) - 1) * (4 ^ bitCount n (b &&& m') - 1)).sum : ℤ) : ℝ)
        = (bl.map fun b => ((4 : ℝ) ^ bitCount n (b &&& m) - 1) * (4 ^ bitCount n (b &&& m') - 1)).sum := by
    intro bl m m'
    induction bl with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]; push_cast; ring
  obtain ⟨l, m⟩ := I
  obtain ⟨l', m'⟩ := J
  rw [jointBilin_apply, jointEnt]
  cases l <;> cases l' <;>
    simp only [pairIdx, Bool.cond_true, Bool.cond_false, map_zero, LinearMap.zero_apply, qForm_maskVec,
      maskForm_maskVec, beq_self_eq_true, beq_true, beq_false, Bool.not_true] <;>
    push_cast [hs] <;> ring

/-! ## The criterion -/

/-- The positivity of the form on the functions in the span of the indicator functions of a certificate. The number
`cn / cd` is a lower bound for `c`. -/
theorem qVal_nonneg_of_check {c R S t : ℝ} {A B E cn cd lam D₁ D₂ : ℤ} {b0 b1 : List ℕ}
    {C : List ((Bool × ℕ) × List ℤ)} (hn : 1 ≤ n) (hR : 0 < R) (hS : 0 < S) (h1 : 0 < D₁) (h2 : 0 ≤ D₂)
    (hcheck : QuadCert.check (jointEnt n A B E cn cd lam b0 b1) D₁ D₂ C = true) (ht : 0 < t) (hcd : 0 < cd)
    (hA : (A : ℝ) = t * ((R⁻¹ + S⁻¹) / 2)) (hB : (B : ℝ) = t * ((S⁻¹ - R⁻¹) / 2 / 2 ^ n))
    (hE : (E : ℝ) = t * (1 - (R⁻¹ + S⁻¹) / 2 / numLabels n + (S⁻¹ - R⁻¹) / 2 / 2 ^ n / numLabels n))
    (hc : (cn : ℝ) / cd ≤ c) {X Y : PauliLabel n → ℝ} (hX0 : X 0 = 0) (hY0 : Y 0 = 0)
    (hX : X ∈ Submodule.span ℝ {f | ∃ T ∈ C, T.1.1 = false ∧ f = siteInd (maskSet n T.1.2)})
    (hY : Y ∈ Submodule.span ℝ {f | ∃ T ∈ C, T.1.1 = true ∧ f = siteInd (maskSet n T.1.2)})
    (hXb : ∀ b ∈ b0, siteInd (maskSet n b) ⬝ᵥ X = 0) (hYb : ∀ b ∈ b1, siteInd (maskSet n b) ⬝ᵥ Y = 0) :
    0 ≤ c * qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) X X + c * qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) Y Y
      - 2 * qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) X Y := by
  set U := Submodule.span ℝ {x : (PauliLabel n → ℝ) × (PauliLabel n → ℝ) | ∃ T ∈ C, x = pairIdx n T.1} with hU
  have hsc : ∀ m, siteInd (maskSet n m) = ((2 : ℝ) ^ (n - bitCount n m))⁻¹ • maskVec n m := by
    intro m
    rw [maskVec, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hXU : (X, (0 : PauliLabel n → ℝ)) ∈ U := by
    have h : Submodule.span ℝ {f | ∃ T ∈ C, T.1.1 = false ∧ f = siteInd (maskSet n T.1.2)}
        ≤ U.comap (LinearMap.inl ℝ (PauliLabel n → ℝ) (PauliLabel n → ℝ)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨T, hT, hl, rfl⟩
      have h3 : pairIdx n T.1 ∈ U := Submodule.subset_span ⟨T, hT, rfl⟩
      rw [pairIdx, hl, Bool.cond_false] at h3
      have h4 := U.smul_mem ((2 : ℝ) ^ (n - bitCount n T.1.2))⁻¹ h3
      rwa [Prod.smul_mk, smul_zero, ← hsc] at h4
    exact h hX
  have hYU : ((0 : PauliLabel n → ℝ), Y) ∈ U := by
    have h : Submodule.span ℝ {f | ∃ T ∈ C, T.1.1 = true ∧ f = siteInd (maskSet n T.1.2)}
        ≤ U.comap (LinearMap.inr ℝ (PauliLabel n → ℝ) (PauliLabel n → ℝ)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨T, hT, hl, rfl⟩
      have h3 : pairIdx n T.1 ∈ U := Submodule.subset_span ⟨T, hT, rfl⟩
      rw [pairIdx, hl, Bool.cond_true] at h3
      have h4 := U.smul_mem ((2 : ℝ) ^ (n - bitCount n T.1.2))⁻¹ h3
      rwa [Prod.smul_mk, smul_zero, ← hsc] at h4
    exact h hY
  have hXY : (X, Y) ∈ U := by simpa using U.add_mem hXU hYU
  have hform := QuadCert.bilin_nonneg_of_check (jointBilin n A B E cn cd lam b0 b1) (jointBilin_symm _ _ _ _ _ _ _ _)
    (pairIdx n) h1 h2 hcheck (fun T _ T' _ => jointForm_vec A B E cn cd lam b0 b1 T.1 T'.1) hXY
  have hq : ∀ {f g : PauliLabel n → ℝ}, f 0 = 0 → g 0 = 0 →
      qForm n A B E f g = t * qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) f g := by
    intro f g hf hg
    rw [qForm_apply, qVal_eq hn _ _ hf hg, hA, hB, hE]
    ring
  rw [jointBilin_apply, maskForm_self_eq_zero hXb, maskForm_self_eq_zero hYb, qForm_symm _ _ _ Y X, hq hX0 hX0,
    hq hY0 hY0, hq hX0 hY0] at hform
  have hXX := qVal_self_nonneg hR hS X
  have hYY := qVal_self_nonneg hR hS Y
  generalize qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) X X = x at *
  generalize qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) Y Y = y at *
  generalize qVal ((R⁻¹ + S⁻¹) / 2) ((S⁻¹ - R⁻¹) / 2) X Y = z at *
  have hcd' : (0 : ℝ) < cd := by exact_mod_cast hcd
  have h5 : 0 ≤ (cn : ℝ) / cd * (x + y) - 2 * z := by
    refine nonneg_of_mul_nonneg_right (hform.trans_eq ?_) (mul_pos ht hcd')
    field_simp
    ring
  have h6 := mul_nonneg (sub_nonneg.2 hc) (add_nonneg hXX hYY)
  linarith only [h5, h6]

/-- The number `b` is the set of the sites of a block of the completed layer `ℓ`. -/
def IsBlockMask (n ℓ b : ℕ) : Prop :=
  ∃ i < n + 1, ∃ j < n + 1, IsBlockPair n ℓ (i, j) ∧ maskSet n b = ival i j

instance (n ℓ b : ℕ) : Decidable (IsBlockMask n ℓ b) := by unfold IsBlockMask; infer_instance

theorem blockMask_dot_eq_zero {ℓ b : ℕ} (hb : IsBlockMask n ℓ b) {X : PauliLabel n → ℝ}
    (hX : ∀ p, OnBlock ℓ p → X p = 0) : siteInd (maskSet n b) ⬝ᵥ X = 0 := by
  obtain ⟨i, -, j, -, h1, h2⟩ := hb
  rw [h2]
  exact blockSum_eq_zero (B := (i, j)) h1 hX

instance (ℓ : ℕ) (I : Finset (Fin n)) : Decidable (IsUnion ℓ I) := by unfold IsUnion; infer_instance

/-- The set `I` is empty, or the certificate `C` contains a row for `I` in the layer given by `l`. -/
def HasUnion (l : Bool) (C : List ((Bool × ℕ) × List ℤ)) (I : Finset (Fin n)) : Prop :=
  I = ∅ ∨ ∃ T ∈ C, T.1.1 = l ∧ I = maskSet n T.1.2

instance (l : Bool) (C : List ((Bool × ℕ) × List ℤ)) (I : Finset (Fin n)) : Decidable (HasUnion l C I) := by
  unfold HasUnion; infer_instance

/-- An accepted certificate with a row for every nonempty union of blocks gives the joint form. -/
theorem jointForm_of_check {c R S t : ℝ} {A B E cn cd lam D₁ D₂ : ℤ} {b0 b1 : List ℕ}
    {C : List ((Bool × ℕ) × List ℤ)} (hn : 1 ≤ n) (hR : 0 < R) (hS : 0 < S) (h1 : 0 < D₁) (h2 : 0 ≤ D₂)
    (hcheck : QuadCert.check (jointEnt n A B E cn cd lam b0 b1) D₁ D₂ C = true) (ht : 0 < t) (hcd : 0 < cd)
    (hA : (A : ℝ) = t * ((R⁻¹ + S⁻¹) / 2)) (hB : (B : ℝ) = t * ((S⁻¹ - R⁻¹) / 2 / 2 ^ n))
    (hE : (E : ℝ) = t * (1 - (R⁻¹ + S⁻¹) / 2 / numLabels n + (S⁻¹ - R⁻¹) / 2 / 2 ^ n / numLabels n))
    (hc : (cn : ℝ) / cd ≤ c) (hb0 : ∀ b ∈ b0, IsBlockMask n 0 b) (hb1 : ∀ b ∈ b1, IsBlockMask n 1 b)
    (hU0 : ∀ I : Finset (Fin n), IsUnion 0 I → HasUnion false C I)
    (hU1 : ∀ I : Finset (Fin n), IsUnion 1 I → HasUnion true C I) :
    JointForm n c R S := by
  refine jointForm_of_qVal fun X Y hX0 hY0 hXi hYi hXb hYb => ?_
  have hspan : ∀ (ℓ : ℕ) (l : Bool), (∀ I : Finset (Fin n), IsUnion ℓ I → HasUnion l C I) →
      ∀ {f : PauliLabel n → ℝ}, BlockInvariant ℓ f → f 0 = 0 →
      f ∈ Submodule.span ℝ {f | ∃ T ∈ C, T.1.1 = l ∧ f = siteInd (maskSet n T.1.2)} := by
    intro ℓ l hl f hf hf0
    refine Submodule.span_le.2 ?_ (hf.mem_span_siteInd hf0)
    rintro _ ⟨I, hI, rfl⟩
    rcases hl I hI with rfl | ⟨T, hT, hTl, rfl⟩
    · rw [siteInd_empty]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨T, hT, hTl, rfl⟩
  exact qVal_nonneg_of_check hn hR hS h1 h2 hcheck ht hcd hA hB hE hc hX0 hY0 (hspan 0 false hU0 hXi hX0)
    (hspan 1 true hU1 hYi hY0) (fun b hb => blockMask_dot_eq_zero (hb0 b hb) hXb)
    (fun b hb => blockMask_dot_eq_zero (hb1 b hb) hYb)

/-- The certificate `C` contains a row for the interval from `a` to `b` in the layer given by `l`. -/
def HasMask (n : ℕ) (l : Bool) (C : List ((Bool × ℕ) × List ℤ)) (a b : ℕ) : Prop :=
  ∃ T ∈ C, T.1.1 = l ∧ (ival a b : Finset (Fin n)) = maskSet n T.1.2

instance (l : Bool) (C : List ((Bool × ℕ) × List ℤ)) (a b : ℕ) : Decidable (HasMask n l C a b) := by
  unfold HasMask; infer_instance

theorem blockMask_dot_eq_zero_of_blockSum {ℓ b : ℕ} (hb : IsBlockMask n ℓ b) {X : PauliLabel n → ℝ}
    (hX : ∀ B, IsBlockPair n ℓ B → blockSum B X = 0) : siteInd (maskSet n b) ⬝ᵥ X = 0 := by
  obtain ⟨i, -, j, -, h1, h2⟩ := hb
  rw [h2]
  exact hX (i, j) h1

theorem wordSpan_le_of_mask {ℓ : ℕ} {l : Bool} {C : List ((Bool × ℕ) × List ℤ)}
    (h : ∀ a ≤ n, ∀ b ≤ n, IsCutPair n ℓ a b → HasMask n l C a b) :
    wordSpan n ℓ ≤ Submodule.span ℝ {f | ∃ T ∈ C, T.1.1 = l ∧ f = siteInd (maskSet n T.1.2)} := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  rcases Nat.lt_or_ge a b with hab | hab
  · obtain ⟨T, hT, hl, e⟩ := h a ha.1 b hb.1 ⟨ha, hb, hab⟩
    rw [word_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, hT, hl, by rw [e]⟩)
  · rw [word_of_le hab]
    exact Submodule.zero_mem _

/-- The bound for functions of labels gives the positivity of the form with `±1` between two layers. -/
theorem cross_nonneg_of_labelGap {c : ℝ} (hc : 0 ≤ c) (hgap : LabelGap n c) {X Y : PauliLabel n → ℝ} (h0 : X 0 = 0)
    (hs : ∑ p, X p = 0) (hX : layerAvg 0 X = X) (hY : layerAvg 1 Y = Y) :
    0 ≤ c * (X ⬝ᵥ X) + c * (Y ⬝ᵥ Y) - 2 * (X ⬝ᵥ Y) := by
  have h1 := hgap X h0 hs hX
  rw [sum_sq_eq_dot, sum_sq_eq_dot] at h1
  have h2 : X ⬝ᵥ Y = layerAvg 1 X ⬝ᵥ Y := by rw [layerAvg_dot, hY]
  have h3 := dot_self_nonneg (layerAvg 1 X - c • Y)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, dotProduct_comm Y, ← h2] at h3
  simp only [smul_eq_mul] at h3
  rcases hc.eq_or_lt with hc1 | hc1
  · rw [← hc1] at h1 ⊢
    have h4 : layerAvg 1 X ⬝ᵥ layerAvg 1 X = 0 := le_antisymm (by linarith only [h1]) (dot_self_nonneg _)
    rw [h2, dotProduct_self_eq_zero.1 h4, zero_dotProduct]
    simp
  · refine nonneg_of_mul_nonneg_right (a := c) ?_ hc1
    nlinarith only [h3, h1]

/-- Without the Fourier transform the form `qVal` splits along an orthogonal decomposition whose second parts have sum
zero. -/
theorem qVal_add_of_orthogonal (hn : 1 ≤ n) (a : ℝ) {X₁ X₂ Y₁ Y₂ : PauliLabel n → ℝ} (hX₁ : X₁ 0 = 0) (hX₂ : X₂ 0 = 0)
    (hY₁ : Y₁ 0 = 0) (hY₂ : Y₂ 0 = 0) (hXs : ∑ p, X₂ p = 0) (hYs : ∑ p, Y₂ p = 0) (h1 : X₂ ⬝ᵥ Y₁ = 0)
    (h2 : X₁ ⬝ᵥ Y₂ = 0) : qVal a 0 (X₁ + X₂) (Y₁ + Y₂) = qVal a 0 X₁ Y₁ + a * (X₂ ⬝ᵥ Y₂) := by
  have hX : (X₁ + X₂) 0 = 0 := by rw [Pi.add_apply, hX₁, hX₂, add_zero]
  have hY : (Y₁ + Y₂) 0 = 0 := by rw [Pi.add_apply, hY₁, hY₂, add_zero]
  rw [qVal_eq hn _ _ hX hY, qVal_eq hn _ _ hX₁ hY₁, sum_add_apply, sum_add_apply, hXs, hYs, add_dotProduct,
    dotProduct_add, dotProduct_add, h1, h2]
  ring

/-- For `R = S` the joint form follows from its restriction to the combinations of words with sum zero over the
blocks, if the bound `c` holds for functions of labels. -/
theorem jointForm_of_wordSpan {c R : ℝ} (hn : 1 ≤ n) (hc0 : 0 ≤ c) (hgap : LabelGap n c) (hR : 0 < R)
    (h : ∀ X ∈ wordSpan n 0, ∀ Y ∈ wordSpan n 1, (∀ B, IsBlockPair n 0 B → blockSum B X = 0) →
      (∀ B, IsBlockPair n 1 B → blockSum B Y = 0) →
      0 ≤ c * qVal ((R⁻¹ + R⁻¹) / 2) ((R⁻¹ - R⁻¹) / 2) X X + c * qVal ((R⁻¹ + R⁻¹) / 2) ((R⁻¹ - R⁻¹) / 2) Y Y
        - 2 * qVal ((R⁻¹ + R⁻¹) / 2) ((R⁻¹ - R⁻¹) / 2) X Y) : JointForm n c R R := by
  refine jointForm_of_qVal fun X Y hX0 hY0 hXi hYi hXb hYb => ?_
  obtain ⟨X₁, hX₁, X₂, rfl, hX₂, hX₂o, -, hX₂0, hX₂s, hX₁b⟩ := exists_word_decomp 0 1 hX0 hXi.layerAvg_eq hXb
  obtain ⟨Y₁, hY₁, Y₂, rfl, hY₂, hY₂o, -, hY₂0, hY₂s, hY₁b⟩ := exists_word_decomp 1 0 hY0 hYi.layerAvg_eq hYb
  have hX₁0 := apply_zero_of_mem_wordSpan hX₁
  have hY₁0 := apply_zero_of_mem_wordSpan hY₁
  have hm := h X₁ hX₁ Y₁ hY₁ hX₁b hY₁b
  have hz := cross_nonneg_of_labelGap hc0 hgap hX₂0 hX₂s hX₂ hY₂
  have hXY : X₂ ⬝ᵥ Y₁ = 0 := by
    rw [← hX₂, layerAvg_dot]
    exact hX₂o _ (layerAvg_mem_wordSpan hY₁)
  have hYX : X₁ ⬝ᵥ Y₂ = 0 := by
    rw [dotProduct_comm, ← hY₂, layerAvg_dot]
    exact hY₂o _ (layerAvg_mem_wordSpan hX₁)
  have hb : (R⁻¹ - R⁻¹) / 2 = 0 := by rw [sub_self, zero_div]
  rw [hb] at hm ⊢
  rw [qVal_add_of_orthogonal hn _ hX₁0 hX₂0 hX₁0 hX₂0 hX₂s hX₂s (hX₂o _ hX₁) (by rw [dotProduct_comm, hX₂o _ hX₁]),
    qVal_add_of_orthogonal hn _ hY₁0 hY₂0 hY₁0 hY₂0 hY₂s hY₂s (hY₂o _ hY₁) (by rw [dotProduct_comm, hY₂o _ hY₁]),
    qVal_add_of_orthogonal hn _ hX₁0 hX₂0 hY₁0 hY₂0 hX₂s hY₂s hXY hYX]
  have h7 := mul_nonneg (add_nonneg (inv_nonneg.2 hR.le) (inv_nonneg.2 hR.le)) hz
  linarith only [hm, h7]

/-- For `R = S` an accepted certificate with a row for every interval between two cuts gives the joint form, if the
bound `c` holds for functions of labels. -/
theorem jointForm_of_check_intervals {c R t : ℝ} {A E cn cd lam D₁ D₂ : ℤ} {b0 b1 : List ℕ}
    {C : List ((Bool × ℕ) × List ℤ)} (hn : 1 ≤ n) (hc0 : 0 ≤ c) (hgap : LabelGap n c) (hR : 0 < R) (h1 : 0 < D₁)
    (h2 : 0 ≤ D₂) (hcheck : QuadCert.check (jointEnt n A 0 E cn cd lam b0 b1) D₁ D₂ C = true) (ht : 0 < t)
    (hcd : 0 < cd) (hA : (A : ℝ) = t * R⁻¹) (hE : (E : ℝ) = t * (1 - R⁻¹ / numLabels n))
    (hc : (cn : ℝ) / cd ≤ c) (hb0 : ∀ b ∈ b0, IsBlockMask n 0 b) (hb1 : ∀ b ∈ b1, IsBlockMask n 1 b)
    (hU0 : ∀ a ≤ n, ∀ b ≤ n, IsCutPair n 0 a b → HasMask n false C a b)
    (hU1 : ∀ a ≤ n, ∀ b ≤ n, IsCutPair n 1 a b → HasMask n true C a b) : JointForm n c R R :=
  jointForm_of_wordSpan hn hc0 hgap hR fun _ hX _ hY hXb hYb =>
    qVal_nonneg_of_check hn hR hR h1 h2 hcheck ht hcd (by rw [hA]; ring) (by simp) (by rw [hE]; ring) hc
      (apply_zero_of_mem_wordSpan hX) (apply_zero_of_mem_wordSpan hY) (wordSpan_le_of_mask hU0 hX)
      (wordSpan_le_of_mask hU1 hY) (fun b hb => blockMask_dot_eq_zero_of_blockSum (hb0 b hb) hXb)
      (fun b hb => blockMask_dot_eq_zero_of_blockSum (hb1 b hb) hYb)

end PathGap.Qubit

end
