import Mathlib

/-!
# Smoothed filters on bit patterns

Let `V` be a finite set of sites. A pattern is a function `S : V → Bool`. The reference law `bitProd p` is the
product law with `P(S x = true) = p`. The smoothing `bitSmooth p s` keeps every bit with probability `s` and
otherwise redraws it from the reference law, independently for each site; `bitSmoothLaw p s` is the same operation
on laws. For a law `μ` the filter `bitCut p s μ = min(1, 2 · bitProd p / bitSmoothLaw p s μ)` cuts the smoothed law
down to twice the reference law.

## Main results

* **Differences.** `bitDiff U g` is the iterated difference of `g` over the sites of `U` (`bitDiff_empty`,
  `bitDiff_insert`). **`abs_bitDiff_bitSmooth_le`**: `|bitDiff U (bitSmooth p s g)| ≤ (2 s)^|U|` for `0 ≤ g ≤ 1`.
* **Own label.** With `s' = s + (1 − s) p`, `u = s (1/p − 1)/2` and
  `bitKap p s = √((1 + u p)(1 + u (1 − s'))/(1 + u))`, **`bitKap_lt_one`**: `bitKap p s < 1` for `0 < p < 1`,
  `0 < s`, and **`sum_filter_bitSmooth_le`**: for `μ ≥ 0` of mass at most one the filtered weight of the
  patterns that are `true` on all of `A` is at most `√2 · bitKap p s ^ |A|`. Proof: one Cauchy–Schwarz inequality
  with the weights `z^{∓N/2}`, where `z = 1 + u` and `N` is the number of `true` bits of the smoothed pattern in `A`.
* **Loss.** **`sum_one_sub_filter_le`**: the mass removed by the filter is at most
  `Σ_S (bitSmoothLaw p s μ S − 2 bitProd p S)₊`, and `sum_max_bitSmoothLaw_sub_le`: smoothing does not increase
  `Σ_S (μ S − c · bitProd p S)₊`.
-/

open Finset

noncomputable section

namespace Rqc

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Product kernels on patterns -/

/-- The probability of the bit `b` under the law with `P(true) = p`. -/
def bitPr (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The product law with `P(S x = true) = p` at every site. -/
def bitProd (p : ℝ) (S : V → Bool) : ℝ := ∏ x, bitPr p (S x)

/-- The one-site smoothing kernel: keep the bit with probability `s`, otherwise redraw it. -/
def bitKer (p s : ℝ) (a b : Bool) : ℝ := (if a = b then s else 0) + (1 - s) * bitPr p b

/-- The operator with the product kernel `∏ x, K x (S x) (S' x)` on functions of the pattern. -/
def bitOp (K : V → Bool → Bool → ℝ) (g : (V → Bool) → ℝ) (S : V → Bool) : ℝ :=
  ∑ S', (∏ x, K x (S x) (S' x)) * g S'

/-- The smoothing of a function: the mean of `g` over the smoothed pattern, started at `S`. -/
def bitSmooth (p s : ℝ) (g : (V → Bool) → ℝ) (S : V → Bool) : ℝ := bitOp (fun _ => bitKer p s) g S

/-- The smoothing of a law: the law of the smoothed pattern if the pattern has law `μ`. -/
def bitSmoothLaw (p s : ℝ) (μ : (V → Bool) → ℝ) (S' : V → Bool) : ℝ :=
  ∑ S, μ S * ∏ x, bitKer p s (S x) (S' x)

/-- The filter `min(1, 2 ν₀/μ̃)`, where `ν₀` is the product law and `μ̃` the smoothed law. -/
def bitCut (p s : ℝ) (μ : (V → Bool) → ℝ) (S : V → Bool) : ℝ := min 1 (2 * bitProd p S / bitSmoothLaw p s μ S)

theorem bitPr_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bitPr p b := by
  cases b <;> simp [bitPr, hp, hp1]

theorem bitKer_nonneg {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (a b : Bool) :
    0 ≤ bitKer p s a b :=
  add_nonneg (by split_ifs <;> simp [hs]) (mul_nonneg (sub_nonneg.2 hs1) (bitPr_nonneg hp hp1 b))

theorem sum_bitKer (p s : ℝ) (a : Bool) : ∑ b, bitKer p s a b = 1 := by
  cases a <;> simp [bitKer, bitPr] <;> ring

/-- The reference law is invariant under the one-site kernel. -/
theorem sum_bitPr_mul_bitKer (p s : ℝ) (b : Bool) : ∑ a, bitPr p a * bitKer p s a b = bitPr p b := by
  cases b <;> simp [bitKer, bitPr] <;> ring

omit [DecidableEq V] in
theorem bitProd_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : V → Bool) : 0 ≤ bitProd p S :=
  prod_nonneg fun _ _ => bitPr_nonneg hp hp1 _

omit [DecidableEq V] in
theorem prod_bitKer_nonneg {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (S S' : V → Bool) :
    0 ≤ ∏ x, bitKer p s (S x) (S' x) :=
  prod_nonneg fun _ _ => bitKer_nonneg hp hp1 hs hs1 _ _

/-- A sum over patterns of a product over the sites factorizes. -/
theorem sum_pat_prod (f : V → Bool → ℝ) : ∑ S : V → Bool, ∏ x, f x (S x) = ∏ x, ∑ b, f x b :=
  (Fintype.prod_sum f).symm

theorem sum_prod_bitKer (p s : ℝ) (S : V → Bool) : ∑ S' : V → Bool, ∏ x, bitKer p s (S x) (S' x) = 1 := by
  rw [sum_pat_prod fun x b => bitKer p s (S x) b]
  exact prod_eq_one fun x _ => sum_bitKer p s (S x)

theorem sum_bitProd (p : ℝ) : ∑ S : V → Bool, bitProd p S = 1 := by
  simp only [bitProd]
  rw [sum_pat_prod fun _ b => bitPr p b]
  exact prod_eq_one fun x _ => by simp [bitPr]

/-- The product law is invariant under the smoothing. -/
theorem bitSmoothLaw_bitProd (p s : ℝ) (S' : V → Bool) : bitSmoothLaw p s (bitProd p) S' = bitProd p S' := by
  simp only [bitSmoothLaw, bitProd, ← prod_mul_distrib]
  rw [sum_pat_prod fun x a => bitPr p a * bitKer p s a (S' x)]
  exact prod_congr rfl fun x _ => sum_bitPr_mul_bitKer p s (S' x)

theorem bitSmoothLaw_nonneg {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {μ : (V → Bool) → ℝ} (hμ0 : ∀ S, 0 ≤ μ S) (S : V → Bool) : 0 ≤ bitSmoothLaw p s μ S :=
  sum_nonneg fun T _ => mul_nonneg (hμ0 T) (prod_bitKer_nonneg hp hp1 hs hs1 T S)

/-- The smoothing preserves the mass. -/
theorem sum_bitSmoothLaw (p s : ℝ) (μ : (V → Bool) → ℝ) : ∑ S, bitSmoothLaw p s μ S = ∑ S, μ S := by
  simp only [bitSmoothLaw]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, sum_prod_bitKer, mul_one]

/-- The two smoothings are adjoint. -/
theorem sum_mul_bitSmooth (p s : ℝ) (μ g : (V → Bool) → ℝ) :
    ∑ S, μ S * bitSmooth p s g S = ∑ S, bitSmoothLaw p s μ S * g S := by
  simp only [bitSmooth, bitOp, bitSmoothLaw, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => by ring

theorem bitSmooth_nonneg {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {g : (V → Bool) → ℝ} (hg0 : ∀ S, 0 ≤ g S) (S : V → Bool) : 0 ≤ bitSmooth p s g S :=
  sum_nonneg fun T _ => mul_nonneg (prod_bitKer_nonneg hp hp1 hs hs1 S T) (hg0 T)

theorem bitSmooth_le_one {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {g : (V → Bool) → ℝ} (hg1 : ∀ S, g S ≤ 1) (S : V → Bool) : bitSmooth p s g S ≤ 1 := by
  rw [← sum_prod_bitKer p s S]
  exact sum_le_sum fun T _ => mul_le_of_le_one_right (prod_bitKer_nonneg hp hp1 hs hs1 S T) (hg1 T)

/-! ## Iterated differences -/

/-- The pattern that is `true` on `T`, `false` on `U \ T` and equal to `S` outside `U`. -/
def bitPut (U T : Finset V) (S : V → Bool) (y : V) : Bool := if y ∈ U then decide (y ∈ T) else S y

/-- The iterated difference of `g` over the sites of `U`:
`Σ_{T ⊆ U} (−1)^{|U \ T|} g(true on T, false on U \ T, S elsewhere)`. -/
def bitDiff (U : Finset V) (g : (V → Bool) → ℝ) (S : V → Bool) : ℝ :=
  ∑ T ∈ U.powerset, (-1) ^ (U \ T).card * g (bitPut U T S)

omit [Fintype V] in
theorem bitDiff_empty (g : (V → Bool) → ℝ) (S : V → Bool) : bitDiff ∅ g S = g S := by
  have h : bitPut ∅ ∅ S = S := funext fun y => by simp [bitPut]
  simp [bitDiff, h]

omit [Fintype V] in
/-- The difference over `insert x U` is the difference over `U` of the one-site difference at `x`. -/
theorem bitDiff_insert {x : V} {U : Finset V} (hx : x ∉ U) (g : (V → Bool) → ℝ) (S : V → Bool) :
    bitDiff (insert x U) g S =
      bitDiff U (fun S => g (Function.update S x true) - g (Function.update S x false)) S := by
  have key : ∀ T ∈ U.powerset,
      bitPut (insert x U) T S = Function.update (bitPut U T S) x false ∧
      bitPut (insert x U) (insert x T) S = Function.update (bitPut U T S) x true := by
    intro T hT
    have hxT : x ∉ T := fun h => hx (mem_powerset.1 hT h)
    constructor <;> funext y <;> by_cases hy : y = x
    · subst hy; simp [bitPut, hxT]
    · simp [bitPut, hy]
    · subst hy; simp [bitPut]
    · simp [bitPut, hy]
  rw [bitDiff, sum_powerset_insert hx, bitDiff, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have hxT : x ∉ T := fun h => hx (mem_powerset.1 hT h)
  have h1 : (insert x U \ T).card = (U \ T).card + 1 := by
    rw [insert_sdiff_of_notMem _ hxT, card_insert_of_notMem fun h => hx (mem_sdiff.1 h).1]
  have h2 : insert x U \ insert x T = U \ T := by
    ext y
    simp only [mem_sdiff, mem_insert]
    refine ⟨fun h => ⟨h.1.resolve_left fun e => h.2 (Or.inl e), fun e => h.2 (Or.inr e)⟩,
      fun h => ⟨Or.inr h.1, fun e => e.elim (fun e => hx (e ▸ h.1)) h.2⟩⟩
  rw [(key T hT).1, (key T hT).2, h1, h2, pow_succ]
  ring

omit [Fintype V] in
/-- The difference over `U` of `g` with the bit at `x ∉ U` set to `b`. -/
theorem bitDiff_update {x : V} {U : Finset V} (hx : x ∉ U) (g : (V → Bool) → ℝ) (b : Bool) (S : V → Bool) :
    bitDiff U (fun S => g (Function.update S x b)) S = bitDiff U g (Function.update S x b) := by
  refine sum_congr rfl fun T _ => ?_
  have h : Function.update (bitPut U T S) x b = bitPut U T (Function.update S x b) := by
    funext y
    by_cases hy : y = x
    · subst hy; simp [bitPut, hx]
    · simp [bitPut, hy]
  show _ = _ * g (bitPut U T (Function.update S x b))
  rw [← h]

/-- The one-site difference of a product kernel operator replaces the kernel at that site by its difference. -/
theorem bitOp_update_sub (K : V → Bool → Bool → ℝ) (g : (V → Bool) → ℝ) (x : V) (S : V → Bool) :
    bitOp K g (Function.update S x true) - bitOp K g (Function.update S x false) =
      bitOp (Function.update K x fun _ b => K x true b - K x false b) g S := by
  simp only [bitOp]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun S' _ => ?_
  have hr : ∀ L : V → Bool → Bool → ℝ, ∀ R : V → Bool, (∀ y, y ≠ x → L y (R y) (S' y) = K y (S y) (S' y)) →
      ∏ y, L y (R y) (S' y) = L x (R x) (S' x) * ∏ y ∈ univ.erase x, K y (S y) (S' y) := by
    intro L R h
    rw [← mul_prod_erase univ _ (mem_univ x)]
    exact congrArg _ (prod_congr rfl fun y hy => h y (ne_of_mem_erase hy))
  rw [hr K (Function.update S x true) fun y hy => by simp [hy],
    hr K (Function.update S x false) fun y hy => by simp [hy], hr _ S fun y hy => by simp [hy]]
  simp only [Function.update_self]
  ring

/-- The iterated difference of a product kernel operator. -/
theorem bitDiff_bitOp (U : Finset V) : ∀ (K : V → Bool → Bool → ℝ) (g : (V → Bool) → ℝ) (S : V → Bool),
    bitDiff U (bitOp K g) S =
      bitOp (fun y => if y ∈ U then fun _ b => K y true b - K y false b else K y) g S := by
  induction U using Finset.induction_on with
  | empty =>
    intro K g S
    simp [bitDiff_empty]
  | insert x U hx ih =>
    intro K g S
    rw [bitDiff_insert hx]
    simp only [bitOp_update_sub]
    rw [ih]
    congr 1
    funext y
    by_cases hy : y = x
    · subst hy; simp [hx]
    · simp [hy]

/-- A product kernel operator on a function with values in `[−1, 1]`. -/
theorem abs_bitOp_le (K : V → Bool → Bool → ℝ) {g : (V → Bool) → ℝ} (hg : ∀ S, |g S| ≤ 1) (S : V → Bool) :
    |bitOp K g S| ≤ ∏ x, ∑ b, |K x (S x) b| := by
  rw [← sum_pat_prod fun x b => |K x (S x) b|]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S' _ => ?_)
  rw [abs_mul, abs_prod]
  exact mul_le_of_le_one_right (prod_nonneg fun _ _ => abs_nonneg _) (hg S')

/-- **Differences of a smoothed function**: every site of `U` contributes a factor `2 s`. -/
theorem abs_bitDiff_bitSmooth_le {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {g : (V → Bool) → ℝ} (hg0 : ∀ S, 0 ≤ g S) (hg1 : ∀ S, g S ≤ 1) (U : Finset V) (S : V → Bool) :
    |bitDiff U (bitSmooth p s g) S| ≤ (2 * s) ^ U.card := by
  have h := abs_bitOp_le (fun y => if y ∈ U then fun _ b => bitKer p s true b - bitKer p s false b else bitKer p s)
    (g := g) (fun S => abs_le.2 ⟨by linarith [hg0 S], hg1 S⟩) S
  rw [show bitSmooth p s g = bitOp (fun _ => bitKer p s) g from rfl, bitDiff_bitOp U]
  refine h.trans (le_of_eq ?_)
  have hterm : ∀ x, (∑ b, |(if x ∈ U then fun _ b => bitKer p s true b - bitKer p s false b
      else bitKer p s) (S x) b|) = if x ∈ U then 2 * s else 1 := by
    intro x
    by_cases hx : x ∈ U
    · simp only [hx, ite_true, Fintype.sum_bool, bitKer]
      simp [abs_of_nonneg hs]
      ring
    · simp only [hx, ite_false]
      rw [← sum_bitKer p s (S x)]
      exact sum_congr rfl fun b _ => abs_of_nonneg (bitKer_nonneg hp hp1 hs hs1 _ _)
  rw [prod_congr rfl fun x _ => hterm x, prod_ite_mem, univ_inter, prod_const]

/-! ## The filter -/

theorem bitCut_le_one (p s : ℝ) (μ : (V → Bool) → ℝ) (S : V → Bool) : bitCut p s μ S ≤ 1 := min_le_left _ _

theorem bitCut_nonneg {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {μ : (V → Bool) → ℝ} (hμ0 : ∀ S, 0 ≤ μ S) (S : V → Bool) : 0 ≤ bitCut p s μ S :=
  le_min zero_le_one (div_nonneg (mul_nonneg zero_le_two (bitProd_nonneg hp hp1 S))
    (bitSmoothLaw_nonneg hp hp1 hs hs1 hμ0 S))

/-- The filter cuts the smoothed law down to twice the product law. -/
theorem bitSmoothLaw_mul_bitCut {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {μ : (V → Bool) → ℝ} (hμ0 : ∀ S, 0 ≤ μ S) (S : V → Bool) :
    bitSmoothLaw p s μ S * bitCut p s μ S = min (bitSmoothLaw p s μ S) (2 * bitProd p S) := by
  rcases (bitSmoothLaw_nonneg hp hp1 hs hs1 hμ0 S).eq_or_lt with h | h
  · rw [← h, zero_mul, min_eq_left (mul_nonneg zero_le_two (bitProd_nonneg hp hp1 S))]
  · rw [bitCut, mul_min_of_nonneg _ _ h.le, mul_one, mul_div_cancel₀ _ h.ne']

/-- **Loss**: the mass removed by the smoothed filter. -/
theorem sum_one_sub_filter_le {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {μ : (V → Bool) → ℝ} (hμ0 : ∀ S, 0 ≤ μ S) :
    ∑ S, μ S * (1 - bitSmooth p s (bitCut p s μ) S) ≤ ∑ S, max (bitSmoothLaw p s μ S - 2 * bitProd p S) 0 := by
  simp only [mul_sub, mul_one]
  rw [sum_sub_distrib, sum_mul_bitSmooth, ← sum_bitSmoothLaw p s μ, ← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [bitSmoothLaw_mul_bitCut hp hp1 hs hs1 hμ0]
  rcases min_cases (bitSmoothLaw p s μ S) (2 * bitProd p S) with h | h
  · rw [h.1, sub_self]
    exact le_max_right _ _
  · rw [h.1]
    exact le_max_left _ _

/-- Smoothing does not increase the excess over a multiple of the product law. -/
theorem sum_max_bitSmoothLaw_sub_le {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (μ : (V → Bool) → ℝ) (c : ℝ) :
    ∑ S, max (bitSmoothLaw p s μ S - c * bitProd p S) 0 ≤ ∑ S, max (μ S - c * bitProd p S) 0 := by
  rw [← sum_bitSmoothLaw p s fun S => max (μ S - c * bitProd p S) 0]
  refine sum_le_sum fun S _ => max_le ?_
    (bitSmoothLaw_nonneg hp hp1 hs hs1 (fun _ => le_max_right _ _) S)
  rw [← bitSmoothLaw_bitProd p s S]
  simp only [bitSmoothLaw]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun T _ => ?_
  rw [← mul_assoc, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (prod_bitKer_nonneg hp hp1 hs hs1 T S)

/-! ## The rate of the own label -/

/-- The parameter `u = s (1/p − 1)/2` of the exponential weight `z = 1 + u`. -/
def bitU (p s : ℝ) : ℝ := s * (1 / p - 1) / 2

/-- The square of the rate: `(1 + u p)(1 + u (1 − s'))/(1 + u)` with `s' = s + (1 − s) p`. -/
def bitKapSq (p s : ℝ) : ℝ :=
  (1 + bitU p s * p) * (1 + bitU p s * (1 - (s + (1 - s) * p))) / (1 + bitU p s)

/-- The rate `bitKap p s` at which the filtered weight of the patterns `true` on `A` decays with `|A|`. -/
def bitKap (p s : ℝ) : ℝ := √(bitKapSq p s)

theorem bitU_nonneg {p s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 ≤ s) : 0 ≤ bitU p s :=
  div_nonneg (mul_nonneg hs (sub_nonneg.2 ((one_le_div hp).2 hp1))) zero_le_two

theorem bitU_mul {p : ℝ} (hp : 0 < p) (s : ℝ) : bitU p s * p = s * (1 - p) / 2 := by
  rw [bitU]
  field_simp

theorem one_sub_smooth_nonneg {p s : ℝ} (hp1 : p ≤ 1) (hs1 : s ≤ 1) : 0 ≤ 1 - (s + (1 - s) * p) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hp1)]

theorem le_bitKapSq {p s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) : p ≤ bitKapSq p s := by
  have hu := bitU_nonneg hp hp1 hs
  have h1 := mul_nonneg hu (one_sub_smooth_nonneg (p := p) (s := s) hp1 hs1)
  have h2 : 0 ≤ 1 + bitU p s * p := by positivity
  rw [bitKapSq, le_div_iff₀ (by linarith)]
  calc p * (1 + bitU p s) ≤ (1 + bitU p s * p) * 1 := by nlinarith only [hp1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h2

theorem bitKapSq_lt_one {p s : ℝ} (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) : bitKapSq p s < 1 := by
  have hu : 0 < bitU p s := by
    have : 0 < bitU p s * p := by
      rw [bitU_mul hp]
      exact div_pos (mul_pos hs (sub_pos.2 hp1)) zero_lt_two
    exact pos_of_mul_pos_left this hp.le
  rw [bitKapSq, div_lt_one (by linarith), bitU_mul hp]
  have hkey : s * (1 - p) / 2 * ((1 - s) * (1 - p)) < s * (1 - p) := by
    have h3 : 0 < s * (1 - p) := mul_pos hs (sub_pos.2 hp1)
    have h4 : (1 - s) * (1 - p) ≤ 1 := by nlinarith
    nlinarith only [h3, mul_le_mul_of_nonneg_left h4 h3.le]
  have hm := mul_lt_mul_of_pos_left hkey hu
  have hup := bitU_mul hp s
  nlinarith only [hm, hup]

theorem bitKap_lt_one {p s : ℝ} (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) : bitKap p s < 1 := by
  rw [bitKap, Real.sqrt_lt' one_pos, one_pow]
  exact bitKapSq_lt_one hp hp1 hs

theorem bitKap_sq {p s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    bitKap p s ^ 2 = bitKapSq p s := Real.sq_sqrt (hp.le.trans (le_bitKapSq hp hp1 hs hs1))

theorem bitKap_pos {p s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) : 0 < bitKap p s :=
  Real.sqrt_pos.2 (hp.trans_le (le_bitKapSq hp hp1 hs hs1))

/-- The rate is not smaller than the rate `p` of the product law, even after squaring. -/
theorem le_bitKap_sq {p s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) : p ≤ bitKap p s ^ 2 :=
  (le_bitKapSq hp hp1 hs hs1).trans_eq (bitKap_sq hp hp1 hs hs1).symm

/-- The exponential weight `∏_{x ∈ A, S x} z`. -/
def bitWt (z : ℝ) (A : Finset V) (S : V → Bool) : ℝ := ∏ x, if x ∈ A ∧ S x = true then z else 1

/-- The mean of the exponential weight under the product law. -/
theorem sum_bitProd_mul_bitWt (p z : ℝ) (A : Finset V) :
    ∑ S, bitProd p S * bitWt z A S = (1 + (z - 1) * p) ^ A.card := by
  simp only [bitProd, bitWt, ← prod_mul_distrib]
  rw [sum_pat_prod fun x b => bitPr p b * if x ∈ A ∧ b = true then z else 1]
  have h : ∀ x, (∑ b, bitPr p b * if x ∈ A ∧ b = true then z else 1) = if x ∈ A then 1 + (z - 1) * p else 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx, bitPr]
    ring
  rw [prod_congr rfl fun x _ => h x, prod_ite_mem, univ_inter, prod_const]

/-- The mean of the exponential weight under the smoothing of a pattern that is `true` on `A`. -/
theorem sum_bitKer_mul_bitWt (p s z : ℝ) {A : Finset V} {S : V → Bool} (hS : ∀ x ∈ A, S x = true) :
    ∑ S' : V → Bool, (∏ x, bitKer p s (S x) (S' x)) * bitWt z A S' =
      (1 - (s + (1 - s) * p) + (s + (1 - s) * p) * z) ^ A.card := by
  simp only [bitWt, ← prod_mul_distrib]
  rw [sum_pat_prod fun x b => bitKer p s (S x) b * if x ∈ A ∧ b = true then z else 1]
  have h : ∀ x, (∑ b, bitKer p s (S x) b * if x ∈ A ∧ b = true then z else 1) =
      if x ∈ A then 1 - (s + (1 - s) * p) + (s + (1 - s) * p) * z else 1 := by
    intro x
    by_cases hx : x ∈ A
    · simp [hx, hS x hx, bitKer, bitPr]
      ring
    · simp only [hx, false_and, ite_false, mul_one]
      exact sum_bitKer p s (S x)
  rw [prod_congr rfl fun x _ => h x, prod_ite_mem, univ_inter, prod_const]

theorem bitWt_inv_mul {z : ℝ} (hz : 0 < z) (A : Finset V) (S : V → Bool) :
    bitWt z⁻¹ A S * bitWt z A S = 1 := by
  rw [bitWt, bitWt, ← prod_mul_distrib]
  refine prod_eq_one fun x _ => ?_
  split_ifs
  · exact inv_mul_cancel₀ hz.ne'
  · exact one_mul 1

theorem bitWt_nonneg {z : ℝ} (hz : 0 ≤ z) (A : Finset V) (S : V → Bool) : 0 ≤ bitWt z A S :=
  prod_nonneg fun x _ => by split_ifs <;> simp [hz]

/-- **Own label**: after the smoothed filter the patterns that are `true` on all of `A` have weight at most
`√2 · bitKap p s ^ |A|`. -/
theorem sum_filter_bitSmooth_le {p s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {μ : (V → Bool) → ℝ} (hμ0 : ∀ S, 0 ≤ μ S) (hμ1 : ∑ S, μ S ≤ 1) (A : Finset V) :
    ∑ S, (if ∀ x ∈ A, S x = true then μ S * bitSmooth p s (bitCut p s μ) S else 0) ≤
      √2 * bitKap p s ^ A.card := by
  set u := bitU p s with hu
  have hu0 : 0 ≤ u := bitU_nonneg hp hp1 hs
  have hz : 0 < 1 + u := by linarith
  set g := bitCut p s μ
  have hg0 : ∀ S, 0 ≤ g S := bitCut_nonneg hp.le hp1 hs hs1 hμ0
  have hg1 : ∀ S, g S ≤ 1 := bitCut_le_one p s μ
  -- the joint weight of the pattern and the smoothed pattern
  let m : (V → Bool) → ℝ := fun S => if ∀ x ∈ A, S x = true then μ S else 0
  have hm0 : ∀ S, 0 ≤ m S := fun S => by
    simp only [m]
    split_ifs
    exacts [hμ0 S, le_rfl]
  have hmμ : ∀ S, m S ≤ μ S := fun S => by
    simp only [m]
    split_ifs
    exacts [le_rfl, hμ0 S]
  have hm1 : ∀ S', 0 ≤ bitSmoothLaw p s m S' := bitSmoothLaw_nonneg hp.le hp1 hs hs1 hm0
  have hmono : ∀ S', bitSmoothLaw p s m S' ≤ bitSmoothLaw p s μ S' := fun S' =>
    sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hmμ T) (prod_bitKer_nonneg hp.le hp1 hs hs1 T S')
  have hL : ∑ S, (if ∀ x ∈ A, S x = true then μ S * bitSmooth p s g S else 0) =
      ∑ S', bitSmoothLaw p s m S' * g S' := by
    rw [← sum_mul_bitSmooth]
    refine sum_congr rfl fun S _ => ?_
    simp only [m]
    split_ifs
    · rfl
    · rw [zero_mul]
  -- first factor of Cauchy–Schwarz
  have hF : ∑ S', bitSmoothLaw p s m S' * bitWt (1 + u)⁻¹ A S' ≤
      ((1 + u * (1 - (s + (1 - s) * p))) / (1 + u)) ^ A.card := by
    rw [← sum_mul_bitSmooth]
    have hr : 1 - (s + (1 - s) * p) + (s + (1 - s) * p) * (1 + u)⁻¹ =
        (1 + u * (1 - (s + (1 - s) * p))) / (1 + u) := by
      field_simp
      ring
    have hr0 : 0 ≤ (1 + u * (1 - (s + (1 - s) * p))) / (1 + u) :=
      div_nonneg (add_nonneg zero_le_one (mul_nonneg hu0 (one_sub_smooth_nonneg hp1 hs1))) hz.le
    calc ∑ S, m S * bitSmooth p s (bitWt (1 + u)⁻¹ A) S
        ≤ ∑ S, μ S * ((1 + u * (1 - (s + (1 - s) * p))) / (1 + u)) ^ A.card := by
          refine sum_le_sum fun S _ => ?_
          simp only [m]
          split_ifs with hS
          · rw [bitSmooth, bitOp, sum_bitKer_mul_bitWt p s _ hS, hr]
          · rw [zero_mul]
            exact mul_nonneg (hμ0 S) (pow_nonneg hr0 _)
      _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left (pow_nonneg hr0 _) hμ1
  -- second factor
  have hG : ∑ S', bitSmoothLaw p s m S' * g S' ^ 2 * bitWt (1 + u) A S' ≤ 2 * (1 + u * p) ^ A.card := by
    have h := sum_bitProd_mul_bitWt p (1 + u) A
    rw [add_sub_cancel_left] at h
    rw [← h, mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (bitWt_nonneg hz.le A S)
    calc bitSmoothLaw p s m S * g S ^ 2 ≤ bitSmoothLaw p s μ S * g S :=
          mul_le_mul (hmono S) (by nlinarith only [hg0 S, hg1 S]) (sq_nonneg _) ((hm1 S).trans (hmono S))
      _ = min (bitSmoothLaw p s μ S) (2 * bitProd p S) := bitSmoothLaw_mul_bitCut hp.le hp1 hs hs1 hμ0 S
      _ ≤ 2 * bitProd p S := min_le_right _ _
  -- Cauchy–Schwarz
  have hCS : (∑ S', bitSmoothLaw p s m S' * g S') ^ 2 ≤
      (∑ S', bitSmoothLaw p s m S' * bitWt (1 + u)⁻¹ A S') *
        ∑ S', bitSmoothLaw p s m S' * g S' ^ 2 * bitWt (1 + u) A S' := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun S _ => mul_nonneg (hm1 S) (bitWt_nonneg (inv_pos.2 hz).le A S))
      (fun S _ => mul_nonneg (mul_nonneg (hm1 S) (sq_nonneg _)) (bitWt_nonneg hz.le A S)) fun S _ => ?_
    calc (bitSmoothLaw p s m S * g S) ^ 2
        = (bitSmoothLaw p s m S * g S) ^ 2 * (bitWt (1 + u)⁻¹ A S * bitWt (1 + u) A S) := by
          rw [bitWt_inv_mul hz, mul_one]
      _ ≤ _ := le_of_eq (by ring)
  rw [hL]
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (bitKap_pos hp hp1 hs hs1).le _)) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two, ← pow_mul, mul_comm A.card 2, pow_mul, bitKap_sq hp hp1 hs hs1]
  have hG0 : 0 ≤ ∑ S', bitSmoothLaw p s m S' * g S' ^ 2 * bitWt (1 + u) A S' :=
    sum_nonneg fun S _ => mul_nonneg (mul_nonneg (hm1 S) (sq_nonneg _)) (bitWt_nonneg hz.le A S)
  have hr0 : 0 ≤ (1 + u * (1 - (s + (1 - s) * p))) / (1 + u) :=
    div_nonneg (add_nonneg zero_le_one (mul_nonneg hu0 (one_sub_smooth_nonneg hp1 hs1))) hz.le
  refine hCS.trans ((mul_le_mul hF hG hG0 (pow_nonneg hr0 _)).trans (le_of_eq ?_))
  rw [mul_left_comm, ← mul_pow, bitKapSq, ← hu]
  congr 2
  ring

end Rqc
