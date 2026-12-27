import Designs.Operational.Coherent.LocalInvariance
import RqcLean.Haar.Twirl2Operator

/-!
# The commutant of one-site unitaries on two copies

For two copies of the register, `true` stands for the representation `a ⊗ a` and `false` for `a ⊗ ā`. On one site each of them
has a commutant that is spanned by two orthogonal projections `siteProj q c b`: onto symmetric and antisymmetric vectors for
`a ⊗ a`, onto the maximally entangled state and its complement for `a ⊗ ā`. On `n` sites the commutant of all one-site
unitaries is spanned by their products `pairProj c σ`, `σ : Fin n → Bool`. In particular it is commutative; this is why two
queries are special.

* `pairProj_*`: the `pairProj c σ` are real symmetric orthogonal projections with sum `1`, of trace `pairDim c σ > 0`, and
  their partial traces over one copy are multiples of the identity.
* `eq_sum_pairProj_of_invariant`: a matrix that commutes with all one-site unitaries is a combination of the `pairProj c σ`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {n q : ℕ}

/-- The two projections on `ℂ^q ⊗ ℂ^q`. For `c = true`: `(1 ± swap)/2`, with `+` for `b = true`. For `c = false`: the projection
onto the maximally entangled state for `b = true`, and its complement for `b = false`. -/
def siteProj (q : ℕ) (c b : Bool) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
  Matrix.of fun x y =>
    let s : ℝ := if c then (if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0) else (if x.1 = x.2 ∧ y.1 = y.2 then 1 / q else 0)
    let e : ℝ := if x = y then 1 else 0
    if c then (if b then (e + s) / 2 else (e - s) / 2) else (if b then s else e - s)

/-- Two copies of the register. -/
abbrev RegPair (n q : ℕ) := Reg n q × Reg n q

/-- The product of the one-site projections `siteProj q c (σ i)`. -/
def pairProj (c : Bool) (σ : Fin n → Bool) : Matrix (RegPair n q) (RegPair n q) ℝ :=
  Matrix.of fun X Y => ∏ i, siteProj q c (σ i) (X.1 i, X.2 i) (Y.1 i, Y.2 i)

/-- The rank of `pairProj c σ`. -/
def pairDim (q : ℕ) (c : Bool) (σ : Fin n → Bool) : ℝ := ∏ i, (siteProj q c (σ i)).trace

/-- `U ⊗ U` for `c = true`, `U ⊗ Ū` for `c = false`. -/
def twoCopy {ι : Type} (c : Bool) (U : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun X Y => U X.1 Y.1 * if c then U X.2 Y.2 else star (U X.2 Y.2)

private theorem twoCopy_true_apply {ι : Type} (U : Matrix ι ι ℂ) (X Y : ι × ι) :
    twoCopy true U X Y = U X.1 Y.1 * U X.2 Y.2 := by
  simp only [twoCopy, Matrix.of_apply, ite_true]

private theorem twoCopy_false_apply {ι : Type} (U : Matrix ι ι ℂ) (X Y : ι × ι) :
    twoCopy false U X Y = U X.1 Y.1 * star (U X.2 Y.2) := by
  simp only [twoCopy, Matrix.of_apply, Bool.false_eq_true, ite_false]

private theorem twoCopy_true {ι : Type} (U : Matrix ι ι ℂ) : twoCopy true U = U ⊗ₖ U := by
  ext X Y
  exact twoCopy_true_apply U X Y

theorem twoCopy_mul {ι : Type} [Fintype ι] (c : Bool) (A B : Matrix ι ι ℂ) :
    twoCopy c (A * B) = twoCopy c A * twoCopy c B := by
  ext X Y
  cases c with
  | true =>
    rw [twoCopy_true_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [twoCopy_true_apply, twoCopy_true_apply]
    show A X.1 i * B i Y.1 * (A X.2 j * B j Y.2) = A X.1 i * A X.2 j * (B i Y.1 * B j Y.2)
    ring
  | false =>
    rw [twoCopy_false_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, star_sum, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [twoCopy_false_apply, twoCopy_false_apply, star_mul']
    show A X.1 i * B i Y.1 * (star (A X.2 j) * star (B j Y.2)) =
      A X.1 i * star (A X.2 j) * (B i Y.1 * star (B j Y.2))
    ring

private theorem twoCopy_conjTranspose {ι : Type} (c : Bool) (A : Matrix ι ι ℂ) :
    (twoCopy c A)ᴴ = twoCopy c Aᴴ := by
  ext X Y
  rw [Matrix.conjTranspose_apply]
  cases c with
  | true =>
    rw [twoCopy_true_apply, twoCopy_true_apply, star_mul', Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  | false =>
    rw [twoCopy_false_apply, twoCopy_false_apply, star_mul', Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]

private theorem twoCopy_one {ι : Type} [DecidableEq ι] (c : Bool) : twoCopy c (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨d, e⟩
  by_cases h1 : a = d <;> by_cases h2 : b = e <;> cases c <;> simp [twoCopy, Matrix.one_apply, h1, h2]

theorem twoCopy_isometry {ι : Type} [Fintype ι] [DecidableEq ι] (c : Bool) (U : UG ι) :
    (twoCopy c (U : Matrix ι ι ℂ))ᴴ * twoCopy c (U : Matrix ι ι ℂ) = 1 := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [twoCopy_conjTranspose, ← twoCopy_mul, hU, twoCopy_one]

theorem twoCopy_coisometry {ι : Type} [Fintype ι] [DecidableEq ι] (c : Bool) (U : UG ι) :
    twoCopy c (U : Matrix ι ι ℂ) * (twoCopy c (U : Matrix ι ι ℂ))ᴴ = 1 := by
  have hU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  rw [twoCopy_conjTranspose, ← twoCopy_mul, hU, twoCopy_one]

/-! ## One site -/

/-- Real matrices on `ℂ^q ⊗ ℂ^q`. -/
private abbrev SiteMat (q : ℕ) := Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ

/-- The second generator of the commutant, next to `1`: the swap for `c = true`, the projection onto the maximally entangled
state for `c = false`. -/
private def siteInv (q : ℕ) (c : Bool) : SiteMat q :=
  Matrix.of fun x y =>
    if c then (if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0) else (if x.1 = x.2 ∧ y.1 = y.2 then 1 / q else 0)

private theorem siteInv_true (a a' d d' : Fin q) :
    siteInv q true (a, a') (d, d') = if a = d' ∧ a' = d then 1 else 0 := by
  simp only [siteInv, Matrix.of_apply, ite_true]

private theorem siteInv_false (a a' d d' : Fin q) :
    siteInv q false (a, a') (d, d') = if a = a' ∧ d = d' then 1 / (q : ℝ) else 0 := by
  simp only [siteInv, Matrix.of_apply, Bool.false_eq_true, ite_false]

private theorem siteProj_tt (x y : Fin q × Fin q) :
    siteProj q true true x y = ((1 : SiteMat q) x y + siteInv q true x y) / 2 := by
  simp only [siteProj, siteInv, Matrix.of_apply, Matrix.one_apply, ite_true]

private theorem siteProj_tf (x y : Fin q × Fin q) :
    siteProj q true false x y = ((1 : SiteMat q) x y - siteInv q true x y) / 2 := by
  simp only [siteProj, siteInv, Matrix.of_apply, Matrix.one_apply, ite_true, Bool.false_eq_true, ite_false]

private theorem siteProj_ft (x y : Fin q × Fin q) : siteProj q false true x y = siteInv q false x y := by
  simp only [siteProj, siteInv, Matrix.of_apply, ite_true, Bool.false_eq_true, ite_false]

private theorem siteProj_ff (x y : Fin q × Fin q) :
    siteProj q false false x y = (1 : SiteMat q) x y - siteInv q false x y := by
  simp only [siteProj, siteInv, Matrix.of_apply, Matrix.one_apply, Bool.false_eq_true, ite_false]

/-! ### Symmetry -/

private theorem one_symm (x y : Fin q × Fin q) : (1 : SiteMat q) x y = (1 : SiteMat q) y x := by
  by_cases h : x = y
  · rw [h]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

private theorem siteInv_symm (c : Bool) (x y : Fin q × Fin q) : siteInv q c x y = siteInv q c y x := by
  obtain ⟨a, a'⟩ := x
  obtain ⟨d, d'⟩ := y
  cases c with
  | true =>
    rw [siteInv_true, siteInv_true]
    exact if_congr ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩ rfl rfl
  | false =>
    rw [siteInv_false, siteInv_false]
    exact if_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩ rfl rfl

private theorem siteProj_symm (c b : Bool) (x y : Fin q × Fin q) : siteProj q c b x y = siteProj q c b y x := by
  cases c with
  | true =>
    cases b with
    | true => rw [siteProj_tt x y, siteProj_tt y x, one_symm x y, siteInv_symm true x y]
    | false => rw [siteProj_tf x y, siteProj_tf y x, one_symm x y, siteInv_symm true x y]
  | false =>
    cases b with
    | true => rw [siteProj_ft x y, siteProj_ft y x, siteInv_symm false x y]
    | false => rw [siteProj_ff x y, siteProj_ff y x, one_symm x y, siteInv_symm false x y]

private theorem one_flip (a a' d d' : Fin q) : (1 : SiteMat q) (a, a') (d, d') = (1 : SiteMat q) (a', a) (d', d) := by
  by_cases h : a = d ∧ a' = d'
  · rw [h.1, h.2, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · have h1 : (a, a') ≠ (d, d') := fun h' => h ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    have h2 : (a', a) ≠ (d', d) := fun h' => h ⟨congrArg Prod.snd h', congrArg Prod.fst h'⟩
    rw [Matrix.one_apply_ne h1, Matrix.one_apply_ne h2]

private theorem siteInv_flip (c : Bool) (a a' d d' : Fin q) :
    siteInv q c (a, a') (d, d') = siteInv q c (a', a) (d', d) := by
  cases c with
  | true =>
    rw [siteInv_true, siteInv_true]
    exact if_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩ rfl rfl
  | false =>
    rw [siteInv_false, siteInv_false]
    exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

/-- The projections do not change when the two copies are exchanged. -/
private theorem siteProj_flip (c b : Bool) (a a' d d' : Fin q) :
    siteProj q c b (a, a') (d, d') = siteProj q c b (a', a) (d', d) := by
  cases c with
  | true =>
    cases b with
    | true =>
      rw [siteProj_tt (a, a') (d, d'), siteProj_tt (a', a) (d', d), one_flip a a' d d', siteInv_flip true a a' d d']
    | false =>
      rw [siteProj_tf (a, a') (d, d'), siteProj_tf (a', a) (d', d), one_flip a a' d d', siteInv_flip true a a' d d']
  | false =>
    cases b with
    | true => rw [siteProj_ft (a, a') (d, d'), siteProj_ft (a', a) (d', d), siteInv_flip false a a' d d']
    | false =>
      rw [siteProj_ff (a, a') (d, d'), siteProj_ff (a', a) (d', d), one_flip a a' d d', siteInv_flip false a a' d d']

/-! ### Products -/

private theorem siteInv_true_mul_self : siteInv q true * siteInv q true = 1 := by
  ext ⟨a, a'⟩ ⟨d, d'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((a', a) : Fin q × Fin q)]
  · rw [siteInv_true a a' a' a, siteInv_true a' a d d', ite_eq_left (⟨rfl, rfl⟩ : a = a ∧ a' = a'), one_mul,
      Matrix.one_apply]
    exact if_congr ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩ rfl rfl
  · rintro ⟨s, s'⟩ _ hs
    rw [siteInv_true a a' s s', ite_eq_right (fun h : a = s' ∧ a' = s => hs (Prod.ext h.2.symm h.1.symm)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The indicator function of the diagonal. -/
private def diagInd (x : Fin q × Fin q) : ℝ := if x.1 = x.2 then 1 else 0

private theorem siteInv_false_eq (x y : Fin q × Fin q) :
    siteInv q false x y = 1 / (q : ℝ) * (diagInd x * diagInd y) := by
  obtain ⟨a, a'⟩ := x
  obtain ⟨d, d'⟩ := y
  rw [siteInv_false]
  by_cases h1 : a = a' <;> by_cases h2 : d = d' <;> simp [diagInd, h1, h2]

private theorem sum_diagInd : ∑ z : Fin q × Fin q, diagInd z * diagInd z = (q : ℝ) := by
  have h : ∀ a : Fin q, ∑ b : Fin q, diagInd (a, b) * diagInd (a, b) = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [diagInd]
    · intro b _ hb
      simp [diagInd, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ a) h
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ => h a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private theorem siteInv_false_mul_self (hq0 : (q : ℝ) ≠ 0) : siteInv q false * siteInv q false = siteInv q false := by
  ext x y
  rw [Matrix.mul_apply]
  calc ∑ z, siteInv q false x z * siteInv q false z y
      = ∑ z : Fin q × Fin q, 1 / (q : ℝ) * (1 / (q : ℝ)) * (diagInd x * diagInd y) * (diagInd z * diagInd z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [siteInv_false_eq x z, siteInv_false_eq z y]
        ring
    _ = 1 / (q : ℝ) * (1 / (q : ℝ)) * (diagInd x * diagInd y) * q := by rw [← Finset.mul_sum, sum_diagInd]
    _ = 1 / (q : ℝ) * (diagInd x * diagInd y) * (1 / (q : ℝ) * q) := by ring
    _ = siteInv q false x y := by rw [one_div_mul_cancel hq0, mul_one, siteInv_false_eq x y]

private theorem siteProj_tt_eq : siteProj q true true = (1 / 2 : ℝ) • (1 + siteInv q true) := by
  ext x y
  rw [siteProj_tt, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem siteProj_tf_eq : siteProj q true false = (1 / 2 : ℝ) • (1 - siteInv q true) := by
  ext x y
  rw [siteProj_tf, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private theorem siteProj_ft_eq : siteProj q false true = siteInv q false := by
  ext x y
  exact siteProj_ft x y

private theorem siteProj_ff_eq : siteProj q false false = 1 - siteInv q false := by
  ext x y
  exact siteProj_ff x y

/-- `siteProj q c true` and `siteProj q c false` are idempotent and orthogonal to each other. -/
private theorem siteProj_mul (hq0 : (q : ℝ) ≠ 0) : ∀ c b b' : Bool,
    siteProj q c b * siteProj q c b' = if b = b' then siteProj q c b else 0
  | true, true, true => by
    have h : (1 + siteInv q true) * (1 + siteInv q true) = (2 : ℝ) • (1 + siteInv q true) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, siteInv_true_mul_self, two_smul]
      abel
    rw [ite_eq_left rfl, siteProj_tt_eq, Matrix.smul_mul, Matrix.mul_smul, h]
    module
  | true, true, false => by
    have h : (1 + siteInv q true) * (1 - siteInv q true) = 0 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, siteInv_true_mul_self]
      abel
    rw [ite_eq_right (by decide : ¬ true = false), siteProj_tt_eq, siteProj_tf_eq, Matrix.smul_mul, Matrix.mul_smul, h,
      smul_zero, smul_zero]
  | true, false, true => by
    have h : (1 - siteInv q true) * (1 + siteInv q true) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, siteInv_true_mul_self]
      abel
    rw [ite_eq_right (by decide : ¬ false = true), siteProj_tt_eq, siteProj_tf_eq, Matrix.smul_mul, Matrix.mul_smul, h,
      smul_zero, smul_zero]
  | true, false, false => by
    have h : (1 - siteInv q true) * (1 - siteInv q true) = (2 : ℝ) • (1 - siteInv q true) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, siteInv_true_mul_self, two_smul]
      abel
    rw [ite_eq_left rfl, siteProj_tf_eq, Matrix.smul_mul, Matrix.mul_smul, h]
    module
  | false, true, true => by
    rw [ite_eq_left rfl, siteProj_ft_eq, siteInv_false_mul_self hq0]
  | false, true, false => by
    rw [ite_eq_right (by decide : ¬ true = false), siteProj_ft_eq, siteProj_ff_eq, Matrix.mul_sub, Matrix.mul_one,
      siteInv_false_mul_self hq0, sub_self]
  | false, false, true => by
    rw [ite_eq_right (by decide : ¬ false = true), siteProj_ft_eq, siteProj_ff_eq, Matrix.sub_mul, Matrix.one_mul,
      siteInv_false_mul_self hq0, sub_self]
  | false, false, false => by
    have h : siteInv q false * (1 - siteInv q false) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, siteInv_false_mul_self hq0, sub_self]
    rw [ite_eq_left rfl, siteProj_ff_eq, Matrix.sub_mul, Matrix.one_mul, h, sub_zero]

private theorem sum_siteProj (c : Bool) (x y : Fin q × Fin q) : ∑ b, siteProj q c b x y = (1 : SiteMat q) x y := by
  rw [Fintype.sum_bool]
  cases c with
  | true =>
    rw [siteProj_tt, siteProj_tf]
    ring
  | false =>
    rw [siteProj_ft, siteProj_ff]
    ring

/-! ### Partial traces and the trace -/

/-- The partial trace of `siteProj q c b` over one copy is this number times `1`. -/
private def siteCoef (q : ℕ) : Bool → Bool → ℝ
  | true, true => ((q : ℝ) + 1) / 2
  | true, false => ((q : ℝ) - 1) / 2
  | false, true => 1 / (q : ℝ)
  | false, false => (q : ℝ) - 1 / (q : ℝ)

private theorem sum_one_snd (x x' : Fin q) :
    ∑ s : Fin q, (1 : SiteMat q) (x, s) (x', s) = if x = x' then (q : ℝ) else 0 := by
  by_cases h : x = x'
  · have e : ∀ s : Fin q, (1 : SiteMat q) (x, s) (x', s) = 1 := by
      intro s
      rw [h, Matrix.one_apply_eq]
    rw [ite_eq_left h, Finset.sum_congr rfl fun s _ => e s, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  · have e : ∀ s : Fin q, (1 : SiteMat q) (x, s) (x', s) = 0 := by
      intro s
      have h1 : (x, s) ≠ (x', s) := fun h' => h (congrArg Prod.fst h')
      rw [Matrix.one_apply_ne h1]
    rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun s _ => e s

private theorem sum_siteInv_true_snd (x x' : Fin q) :
    ∑ s : Fin q, siteInv q true (x, s) (x', s) = if x = x' then 1 else 0 := by
  rw [Finset.sum_eq_single x]
  · rw [siteInv_true]
    exact if_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ rfl rfl
  · intro s _ hs
    rw [siteInv_true, ite_eq_right (fun h : x = s ∧ s = x' => hs h.1.symm)]
  · intro h
    exact absurd (Finset.mem_univ x) h

private theorem sum_siteInv_false_snd (x x' : Fin q) :
    ∑ s : Fin q, siteInv q false (x, s) (x', s) = if x = x' then 1 / (q : ℝ) else 0 := by
  rw [Finset.sum_eq_single x]
  · rw [siteInv_false]
    exact if_congr ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩ rfl rfl
  · intro s _ hs
    rw [siteInv_false, ite_eq_right (fun h : x = s ∧ x' = s => hs h.1.symm)]
  · intro h
    exact absurd (Finset.mem_univ x) h

private theorem sum_siteProj_snd (x x' : Fin q) : ∀ c b : Bool,
    ∑ s : Fin q, siteProj q c b (x, s) (x', s) = if x = x' then siteCoef q c b else 0
  | true, true => by
    have hc : siteCoef q true true = ((q : ℝ) + 1) / 2 := rfl
    rw [hc, Finset.sum_congr rfl fun s _ => siteProj_tt (x, s) (x', s), ← Finset.sum_div, Finset.sum_add_distrib,
      sum_one_snd, sum_siteInv_true_snd]
    by_cases h : x = x' <;> simp [h]
  | true, false => by
    have hc : siteCoef q true false = ((q : ℝ) - 1) / 2 := rfl
    rw [hc, Finset.sum_congr rfl fun s _ => siteProj_tf (x, s) (x', s), ← Finset.sum_div, Finset.sum_sub_distrib,
      sum_one_snd, sum_siteInv_true_snd]
    by_cases h : x = x' <;> simp [h]
  | false, true => by
    have hc : siteCoef q false true = 1 / (q : ℝ) := rfl
    rw [hc, Finset.sum_congr rfl fun s _ => siteProj_ft (x, s) (x', s), sum_siteInv_false_snd]
  | false, false => by
    have hc : siteCoef q false false = (q : ℝ) - 1 / (q : ℝ) := rfl
    rw [hc, Finset.sum_congr rfl fun s _ => siteProj_ff (x, s) (x', s), Finset.sum_sub_distrib,
      sum_one_snd, sum_siteInv_false_snd]
    by_cases h : x = x' <;> simp [h]

private theorem siteProj_trace (c b : Bool) : (siteProj q c b).trace = (q : ℝ) * siteCoef q c b := by
  have h : ∀ x : Fin q, ∑ s : Fin q, siteProj q c b (x, s) (x, s) = siteCoef q c b := by
    intro x
    rw [sum_siteProj_snd x x c b, ite_eq_left rfl]
  calc (siteProj q c b).trace = ∑ p : Fin q × Fin q, siteProj q c b p p := by
        simp only [Matrix.trace, Matrix.diag_apply]
    _ = ∑ x : Fin q, ∑ s : Fin q, siteProj q c b (x, s) (x, s) := by rw [Fintype.sum_prod_type]
    _ = (q : ℝ) * siteCoef q c b := by
        rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem siteCoef_pos (hq : (2 : ℝ) ≤ q) : ∀ c b : Bool, 0 < siteCoef q c b
  | true, true => by
    show 0 < ((q : ℝ) + 1) / 2
    linarith
  | true, false => by
    show 0 < ((q : ℝ) - 1) / 2
    linarith
  | false, true => by
    show 0 < 1 / (q : ℝ)
    exact one_div_pos.2 (by linarith)
  | false, false => by
    show 0 < (q : ℝ) - 1 / (q : ℝ)
    have h1 : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith

theorem siteProj_trace_pos (hq : 2 ≤ q) (c b : Bool) : 0 < (siteProj q c b).trace := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [siteProj_trace]
  exact mul_pos (by linarith) (siteCoef_pos hq2 c b)

/-! ## `n` sites -/

private theorem pairProj_apply (c : Bool) (σ : Fin n → Bool) (X Y : RegPair n q) :
    pairProj c σ X Y = ∏ i, siteProj q c (σ i) (X.1 i, X.2 i) (Y.1 i, Y.2 i) := rfl

/-- A pair of strings as a string of pairs. -/
private def pairEquiv (n q : ℕ) : (Fin n → Fin q × Fin q) ≃ RegPair n q where
  toFun w := (fun k => (w k).1, fun k => (w k).2)
  invFun X := fun k => (X.1 k, X.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sum of a product over the sites is the product of the one-site sums. -/
private theorem sum_regPair (g : Fin n → Fin q × Fin q → ℝ) :
    ∑ X : RegPair n q, ∏ k, g k (X.1 k, X.2 k) = ∏ k, ∑ t, g k t := by
  have h : ∑ w : Fin n → Fin q × Fin q, ∏ k, g k (w k) = ∑ X : RegPair n q, ∏ k, g k (X.1 k, X.2 k) :=
    Fintype.sum_equiv (pairEquiv n q) _ _ fun _ => rfl
  rw [← h]
  exact (Fintype.prod_sum fun (k : Fin n) (t : Fin q × Fin q) => g k t).symm

theorem pairDim_pos (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) : 0 < pairDim q c σ := by
  unfold pairDim
  exact Finset.prod_pos fun i _ => siteProj_trace_pos hq c (σ i)

theorem pairProj_symm (c : Bool) (σ : Fin n → Bool) (X Y : RegPair n q) : pairProj c σ X Y = pairProj c σ Y X := by
  rw [pairProj_apply c σ X Y, pairProj_apply c σ Y X]
  exact Finset.prod_congr rfl fun i _ => siteProj_symm c (σ i) _ _

private theorem cast_ne_zero_of_two_le (hq : 2 ≤ q) : (q : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (by omega)

theorem pairProj_mul_self (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) :
    pairProj (q := q) c σ * pairProj c σ = pairProj c σ := by
  have hs : ∀ (b : Bool) (x y : Fin q × Fin q), ∑ t, siteProj q c b x t * siteProj q c b t y = siteProj q c b x y := by
    intro b x y
    have h := siteProj_mul (cast_ne_zero_of_two_le hq) c b b
    rw [ite_eq_left rfl] at h
    have h2 := congrFun (congrFun h x) y
    rw [Matrix.mul_apply] at h2
    exact h2
  ext X Y
  rw [Matrix.mul_apply]
  calc ∑ Z, pairProj c σ X Z * pairProj c σ Z Y
      = ∑ Z : RegPair n q, ∏ k, siteProj q c (σ k) (X.1 k, X.2 k) (Z.1 k, Z.2 k) *
          siteProj q c (σ k) (Z.1 k, Z.2 k) (Y.1 k, Y.2 k) := by
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [pairProj_apply c σ X Z, pairProj_apply c σ Z Y, Finset.prod_mul_distrib]
    _ = ∏ k, ∑ t, siteProj q c (σ k) (X.1 k, X.2 k) t * siteProj q c (σ k) t (Y.1 k, Y.2 k) :=
        sum_regPair fun k t => siteProj q c (σ k) (X.1 k, X.2 k) t * siteProj q c (σ k) t (Y.1 k, Y.2 k)
    _ = ∏ k, siteProj q c (σ k) (X.1 k, X.2 k) (Y.1 k, Y.2 k) := Finset.prod_congr rfl fun k _ => hs (σ k) _ _
    _ = pairProj c σ X Y := (pairProj_apply c σ X Y).symm

theorem sum_pairProj (c : Bool) : ∑ σ : Fin n → Bool, pairProj (q := q) c σ = 1 := by
  ext X Y
  rw [Matrix.sum_apply]
  calc ∑ σ : Fin n → Bool, pairProj c σ X Y
      = ∏ k, ∑ b, siteProj q c b (X.1 k, X.2 k) (Y.1 k, Y.2 k) :=
        (Fintype.prod_sum fun (k : Fin n) (b : Bool) => siteProj q c b (X.1 k, X.2 k) (Y.1 k, Y.2 k)).symm
    _ = ∏ k, (1 : SiteMat q) (X.1 k, X.2 k) (Y.1 k, Y.2 k) := Finset.prod_congr rfl fun k _ => sum_siteProj c _ _
    _ = (1 : Matrix (RegPair n q) (RegPair n q) ℝ) X Y := by
        by_cases h : X = Y
        · rw [h, Matrix.one_apply_eq]
          exact Finset.prod_eq_one fun k _ => Matrix.one_apply_eq _
        · have h1 : ∃ k, (X.1 k, X.2 k) ≠ (Y.1 k, Y.2 k) := by
            by_contra h2
            have h3 : ∀ k, (X.1 k, X.2 k) = (Y.1 k, Y.2 k) := fun k =>
              Classical.byContradiction fun h4 => h2 ⟨k, h4⟩
            exact h (Prod.ext (funext fun k => congrArg Prod.fst (h3 k)) (funext fun k => congrArg Prod.snd (h3 k)))
          obtain ⟨k, hk⟩ := h1
          rw [Matrix.one_apply_ne h]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

theorem trace_pairProj (c : Bool) (σ : Fin n → Bool) : (pairProj (q := q) c σ).trace = pairDim q c σ := by
  calc (pairProj (q := q) c σ).trace
      = ∑ X : RegPair n q, ∏ k, siteProj q c (σ k) (X.1 k, X.2 k) (X.1 k, X.2 k) := by
        simp only [Matrix.trace, Matrix.diag_apply, pairProj_apply]
    _ = ∏ k, ∑ t, siteProj q c (σ k) t t := sum_regPair fun k t => siteProj q c (σ k) t t
    _ = pairDim q c σ := by simp only [pairDim, Matrix.trace, Matrix.diag_apply]

private theorem prod_siteCoef (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) (x x' : Reg n q) :
    ∏ k, (if x k = x' k then siteCoef q c (σ k) else 0) = if x = x' then pairDim q c σ / (q : ℝ) ^ n else 0 := by
  have hq0 := cast_ne_zero_of_two_le hq
  by_cases h : x = x'
  · have e1 : ∏ k, (if x k = x' k then siteCoef q c (σ k) else 0) = ∏ k, siteCoef q c (σ k) :=
      Finset.prod_congr rfl fun k _ => ite_eq_left (congrFun h k)
    have e2 : (q : ℝ) ^ n = ∏ _k : Fin n, (q : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e3 : (∏ k, siteCoef q c (σ k)) * (q : ℝ) ^ n = pairDim q c σ := by
      rw [e2, ← Finset.prod_mul_distrib, pairDim]
      exact Finset.prod_congr rfl fun k _ => by rw [siteProj_trace, mul_comm]
    rw [ite_eq_left h, e1, eq_div_iff (pow_ne_zero n hq0), e3]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

/-- The partial trace over the second copy. -/
theorem sum_pairProj_snd (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) (x x' : Reg n q) :
    ∑ y, pairProj c σ (x, y) (x', y) = if x = x' then pairDim q c σ / (q : ℝ) ^ n else 0 := by
  calc ∑ y, pairProj c σ (x, y) (x', y)
      = ∏ k, ∑ s : Fin q, siteProj q c (σ k) (x k, s) (x' k, s) :=
        (Fintype.prod_sum fun (k : Fin n) (s : Fin q) => siteProj q c (σ k) (x k, s) (x' k, s)).symm
    _ = ∏ k, (if x k = x' k then siteCoef q c (σ k) else 0) :=
        Finset.prod_congr rfl fun k _ => sum_siteProj_snd (x k) (x' k) c (σ k)
    _ = if x = x' then pairDim q c σ / (q : ℝ) ^ n else 0 := prod_siteCoef hq c σ x x'

/-- The partial trace over the first copy. -/
theorem sum_pairProj_fst (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) (x x' : Reg n q) :
    ∑ y, pairProj c σ (y, x) (y, x') = if x = x' then pairDim q c σ / (q : ℝ) ^ n else 0 := by
  rw [← sum_pairProj_snd hq c σ x x']
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pairProj_apply c σ (y, x) (y, x'), pairProj_apply c σ (x, y) (x', y)]
  exact Finset.prod_congr rfl fun k _ => siteProj_flip c (σ k) (y k) (x k) (y k) (x' k)

/-! ## The commutant on one site -/

/-- The entries of `K T Kᴴ`. -/
private theorem conj_entry {ι : Type} [Fintype ι] (K T : Matrix ι ι ℂ) (X Y : ι) :
    (K * T * Kᴴ) X Y = ∑ U, ∑ V, K X U * T U V * star (K Y V) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The partial transpose on the second copy, up to the order of the indices. -/
private def twist (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun p p' => A (p.1, p'.2) (p'.1, p.2)

/-- Exchange the second components of two pairs. -/
private def swapSnd (q : ℕ) : (Fin q × Fin q) × (Fin q × Fin q) ≃ (Fin q × Fin q) × (Fin q × Fin q) where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- If `A` commutes with `a ⊗ ā`, its partial transpose commutes with `a ⊗ a`. -/
private theorem twist_invariant (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (a : Matrix (Fin q) (Fin q) ℂ)
    (h : twoCopy false a * A * (twoCopy false a)ᴴ = A) :
    twoCopy true a * twist A * (twoCopy true a)ᴴ = twist A := by
  ext ⟨r, s'⟩ ⟨r', s⟩
  have h1 := congrFun (congrFun h (r, s)) (r', s')
  rw [conj_entry] at h1
  rw [conj_entry]
  calc ∑ U, ∑ V, twoCopy true a (r, s') U * twist A U V * star (twoCopy true a (r', s) V)
      = ∑ p : (Fin q × Fin q) × (Fin q × Fin q),
          twoCopy true a (r, s') p.1 * twist A p.1 p.2 * star (twoCopy true a (r', s) p.2) :=
        (Fintype.sum_prod_type' fun U V : Fin q × Fin q =>
          twoCopy true a (r, s') U * twist A U V * star (twoCopy true a (r', s) V)).symm
    _ = ∑ p : (Fin q × Fin q) × (Fin q × Fin q),
          twoCopy false a (r, s) p.1 * A p.1 p.2 * star (twoCopy false a (r', s') p.2) := by
        refine Fintype.sum_equiv (swapSnd q) _ _ fun p => ?_
        have e1 : swapSnd q p = ((p.1.1, p.2.2), (p.2.1, p.1.2)) := rfl
        have e2 : twist A p.1 p.2 = A (p.1.1, p.2.2) (p.2.1, p.1.2) := rfl
        rw [e1, e2, twoCopy_true_apply, twoCopy_true_apply, twoCopy_false_apply, twoCopy_false_apply]
        show a r p.1.1 * a s' p.1.2 * A (p.1.1, p.2.2) (p.2.1, p.1.2) * star (a r' p.2.1 * a s p.2.2) =
          a r p.1.1 * star (a s p.2.2) * A (p.1.1, p.2.2) (p.2.1, p.1.2) * star (a r' p.2.1 * star (a s' p.1.2))
        rw [star_mul', star_mul', star_star]
        ring
    _ = ∑ U, ∑ V, twoCopy false a (r, s) U * A U V * star (twoCopy false a (r', s') V) :=
        Fintype.sum_prod_type' fun U V : Fin q × Fin q =>
          twoCopy false a (r, s) U * A U V * star (twoCopy false a (r', s') V)
    _ = twist A (r, s') (r', s) := h1

/-- A matrix that commutes with `a ⊗ a` (or with `a ⊗ ā`) is a combination of `1` and `siteInv q c`. -/
private theorem exists_one_siteInv (hq : 2 ≤ q) (c : Bool) (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (hA : ∀ a : UG (Fin q),
      twoCopy c (a : Matrix (Fin q) (Fin q) ℂ) * A * (twoCopy c (a : Matrix (Fin q) (Fin q) ℂ))ᴴ = A) :
    ∃ x y : ℂ, ∀ u v, A u v = x * (((1 : SiteMat q) u v : ℝ) : ℂ) + y * ((siteInv q c u v : ℝ) : ℂ) := by
  cases c with
  | true =>
    have h' : ∀ V : Rqc.UG q, ((V : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (V : Matrix (Fin q) (Fin q) ℂ)) * A *
        ((V : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (V : Matrix (Fin q) (Fin q) ℂ))ᴴ = A := by
      intro V
      have h1 := hA V
      rw [twoCopy_true] at h1
      exact h1
    obtain ⟨x, y, h⟩ := Rqc.eq_of_invariant A h' hq
    refine ⟨x, y, ?_⟩
    rintro ⟨a, a'⟩ ⟨d, d'⟩
    have h2 := congrFun (congrFun h (a, a')) (d, d')
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at h2
    have e1 : (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (a, a') (d, d') =
        (((1 : SiteMat q) (a, a') (d, d') : ℝ) : ℂ) := by
      by_cases h4 : (a, a') = (d, d')
      · rw [h4, Matrix.one_apply_eq, Matrix.one_apply_eq, Complex.ofReal_one]
      · rw [Matrix.one_apply_ne h4, Matrix.one_apply_ne h4, Complex.ofReal_zero]
    have e2 : Rqc.swapOp (a, a') (d, d') = ((siteInv q true (a, a') (d, d') : ℝ) : ℂ) := by
      have h8 : Rqc.swapOp (a, a') (d, d') = if a = d' ∧ a' = d then (1 : ℂ) else 0 := rfl
      rw [h8, siteInv_true]
      by_cases h4 : a = d' ∧ a' = d
      · rw [ite_eq_left h4, ite_eq_left h4, Complex.ofReal_one]
      · rw [ite_eq_right h4, ite_eq_right h4, Complex.ofReal_zero]
    rw [h2, e1, e2]
  | false =>
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h' : ∀ V : Rqc.UG q, ((V : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (V : Matrix (Fin q) (Fin q) ℂ)) * twist A *
        ((V : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (V : Matrix (Fin q) (Fin q) ℂ))ᴴ = twist A := by
      intro V
      have h1 := twist_invariant A (V : Matrix (Fin q) (Fin q) ℂ) (hA V)
      rw [twoCopy_true] at h1
      exact h1
    obtain ⟨x, y, h⟩ := Rqc.eq_of_invariant (twist A) h' hq
    refine ⟨x, y * (q : ℂ), ?_⟩
    rintro ⟨r, s⟩ ⟨r', s'⟩
    have h2 := congrFun (congrFun h (r, s')) (r', s)
    have h3 : twist A (r, s') (r', s) = A (r, s) (r', s') := rfl
    rw [h3, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at h2
    have e1 : (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (r, s') (r', s) =
        (((1 : SiteMat q) (r, s) (r', s') : ℝ) : ℂ) := by
      by_cases h4 : r = r' ∧ s = s'
      · rw [h4.1, h4.2, Matrix.one_apply_eq, Matrix.one_apply_eq, Complex.ofReal_one]
      · have h5 : (r, s') ≠ (r', s) := fun h6 => h4 ⟨congrArg Prod.fst h6, (congrArg Prod.snd h6).symm⟩
        have h7 : (r, s) ≠ (r', s') := fun h6 => h4 ⟨congrArg Prod.fst h6, congrArg Prod.snd h6⟩
        rw [Matrix.one_apply_ne h5, Matrix.one_apply_ne h7, Complex.ofReal_zero]
    have e2 : Rqc.swapOp (r, s') (r', s) = (q : ℂ) * ((siteInv q false (r, s) (r', s') : ℝ) : ℂ) := by
      have h8 : Rqc.swapOp (r, s') (r', s) = if r = s ∧ s' = r' then (1 : ℂ) else 0 := rfl
      rw [h8, siteInv_false]
      by_cases h4 : r = s ∧ r' = s'
      · rw [ite_eq_left (⟨h4.1, h4.2.symm⟩ : r = s ∧ s' = r'), ite_eq_left h4, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_natCast, mul_one_div_cancel hqC]
      · rw [ite_eq_right (fun h5 : r = s ∧ s' = r' => h4 ⟨h5.1, h5.2.symm⟩), ite_eq_right h4, Complex.ofReal_zero,
          mul_zero]
    rw [h2, e1, e2]
    ring

private theorem exists_siteProj_coeff (hq : 2 ≤ q) (c : Bool) (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (hA : ∀ a : UG (Fin q),
      twoCopy c (a : Matrix (Fin q) (Fin q) ℂ) * A * (twoCopy c (a : Matrix (Fin q) (Fin q) ℂ))ᴴ = A) :
    ∃ α : Bool → ℂ, ∀ u v, A u v = ∑ b, α b * ((siteProj q c b u v : ℝ) : ℂ) := by
  obtain ⟨x, y, h⟩ := exists_one_siteInv hq c A hA
  cases c with
  | true =>
    refine ⟨fun b => cond b (x + y) (x - y), fun u v => ?_⟩
    rw [Fintype.sum_bool]
    show A u v = (x + y) * ((siteProj q true true u v : ℝ) : ℂ) + (x - y) * ((siteProj q true false u v : ℝ) : ℂ)
    rw [h u v, siteProj_tt, siteProj_tf]
    push_cast
    ring
  | false =>
    refine ⟨fun b => cond b (x + y) x, fun u v => ?_⟩
    rw [Fintype.sum_bool]
    show A u v = (x + y) * ((siteProj q false true u v : ℝ) : ℂ) + x * ((siteProj q false false u v : ℝ) : ℂ)
    rw [h u v, siteProj_ft, siteProj_ff, Complex.ofReal_sub]
    ring

/-- The Hilbert-Schmidt products of the one-site projections. -/
private theorem sum_siteProj_mul (hq0 : (q : ℝ) ≠ 0) (c b b' : Bool) :
    ∑ u, ∑ v, siteProj q c b v u * siteProj q c b' u v = if b = b' then (siteProj q c b).trace else 0 := by
  calc ∑ u, ∑ v, siteProj q c b v u * siteProj q c b' u v
      = ∑ v, ∑ u, siteProj q c b v u * siteProj q c b' u v := Finset.sum_comm
    _ = (siteProj q c b * siteProj q c b').trace := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ = if b = b' then (siteProj q c b).trace else 0 := by
        rw [siteProj_mul hq0 c b b']
        by_cases h : b = b'
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, Matrix.trace_zero]

/-- One site: a matrix that commutes with `a ⊗ a` (or with `a ⊗ ā`) is a combination of the two projections. -/
theorem eq_sum_siteProj_of_invariant (hq : 2 ≤ q) (c : Bool) (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (hA : ∀ a : UG (Fin q), twoCopy c (a : Matrix (Fin q) (Fin q) ℂ) * A * (twoCopy c (a : Matrix (Fin q) (Fin q) ℂ))ᴴ = A)
    (x y : Fin q × Fin q) :
    A x y = ∑ b, ((∑ u, ∑ v, (siteProj q c b v u : ℂ) * A u v) / ((siteProj q c b).trace : ℂ)) * siteProj q c b x y := by
  obtain ⟨α, hα⟩ := exists_siteProj_coeff hq c A hA
  have hb : ∀ b, ∑ u, ∑ v, (siteProj q c b v u : ℂ) * A u v = α b * ((siteProj q c b).trace : ℂ) := by
    intro b
    calc ∑ u, ∑ v, (siteProj q c b v u : ℂ) * A u v
        = ∑ u, ∑ v, ∑ b', α b' * ((siteProj q c b v u * siteProj q c b' u v : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [hα u v, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Complex.ofReal_mul]
          ring
      _ = ∑ u, ∑ b', ∑ v, α b' * ((siteProj q c b v u * siteProj q c b' u v : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ b', ∑ u, ∑ v, α b' * ((siteProj q c b v u * siteProj q c b' u v : ℝ) : ℂ) := Finset.sum_comm
      _ = ∑ b', α b' * ((∑ u, ∑ v, siteProj q c b v u * siteProj q c b' u v : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Complex.ofReal_sum, Finset.mul_sum]
      _ = ∑ b', α b' * ((if b = b' then (siteProj q c b).trace else 0 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [sum_siteProj_mul (cast_ne_zero_of_two_le hq) c b b']
      _ = α b * ((siteProj q c b).trace : ℂ) := by
          rw [Finset.sum_eq_single b]
          · rw [ite_eq_left rfl]
          · intro b' _ hb'
            rw [ite_eq_right (fun h : b = b' => hb' h.symm), Complex.ofReal_zero, mul_zero]
          · intro h
            exact absurd (Finset.mem_univ b) h
  rw [hα x y]
  refine Finset.sum_congr rfl fun b _ => ?_
  have ht : ((siteProj q c b).trace : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (siteProj_trace_pos hq c b).ne'
  rw [hb b, mul_div_assoc, div_self ht, mul_one]

/-! ## The commutant on `n` sites

The one-site theorem holds for every site and all fixed values of the other indices. `eq_sum_prod_of_site` puts these `n`
expansions together. -/

private theorem update_cons {T : Type} {m : ℕ} (t : T) (z : Fin m → T) (k : Fin m) (s : T) :
    Function.update (Fin.cons t z : Fin (m + 1) → T) k.succ s = (Fin.cons t (Function.update z k s) : Fin (m + 1) → T) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Function.update_of_ne (Fin.succ_ne_zero k).symm, Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ]
    by_cases hj : j = k
    · rw [hj, Function.update_self, Function.update_self]
    · have hj' : j.succ ≠ k.succ := fun h => hj (Fin.succ_injective _ h)
      rw [Function.update_of_ne hj, Function.update_of_ne hj', Fin.cons_succ]

private theorem update_zero {T : Type} {m : ℕ} (x : Fin (m + 1) → T) (t : T) :
    Function.update x 0 t = (Fin.cons t (fun k : Fin m => x k.succ) : Fin (m + 1) → T) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Function.update_self, Fin.cons_zero]
  · rw [Function.update_of_ne (Fin.succ_ne_zero j), Fin.cons_succ]

private theorem sum_cons {T : Type} [Fintype T] {m : ℕ} (g : (Fin (m + 1) → T) → ℂ) :
    ∑ y, g y = ∑ t : T, ∑ z : Fin m → T, g (Fin.cons t z : Fin (m + 1) → T) := by
  have h : ∑ p : T × (Fin m → T), g (Fin.cons p.1 p.2 : Fin (m + 1) → T) = ∑ y, g y :=
    (Fin.consEquiv fun _ : Fin (m + 1) => T).sum_comp g
  exact h.symm.trans (Fintype.sum_prod_type' fun (t : T) (z : Fin m → T) => g (Fin.cons t z : Fin (m + 1) → T))

/-- If `f` is reproduced by the kernel `e` in each variable, it is reproduced by the product kernel. -/
private theorem eq_sum_prod_of_site {T : Type} [Fintype T] (e : T → T → ℂ) (m : ℕ) : ∀ f : (Fin m → T) → ℂ,
    (∀ (k : Fin m) (x : Fin m → T), f x = ∑ t, e (x k) t * f (Function.update x k t)) →
      ∀ x : Fin m → T, f x = ∑ y : Fin m → T, (∏ k, e (x k) (y k)) * f y := by
  induction m with
  | zero =>
    intro f _ x
    have h : ∀ y : Fin 0 → T, y = x := fun y => funext fun i => i.elim0
    have hp : ∏ k : Fin 0, e (x k) (x k) = 1 := by simp
    rw [Finset.sum_eq_single x (fun y _ hy => absurd (h y) hy) (fun hx => absurd (Finset.mem_univ x) hx), hp, one_mul]
  | succ m ih =>
    intro f h x
    have hg : ∀ (t : T) (z : Fin m → T), f (Fin.cons t z : Fin (m + 1) → T) =
        ∑ w : Fin m → T, (∏ k, e (z k) (w k)) * f (Fin.cons t w : Fin (m + 1) → T) := by
      intro t
      have hs : ∀ (k : Fin m) (z : Fin m → T), f (Fin.cons t z : Fin (m + 1) → T) =
          ∑ s, e (z k) s * f (Fin.cons t (Function.update z k s) : Fin (m + 1) → T) := by
        intro k z
        refine (h k.succ (Fin.cons t z : Fin (m + 1) → T)).trans (Finset.sum_congr rfl fun s _ => ?_)
        rw [update_cons t z k s, Fin.cons_succ]
      exact ih (fun z : Fin m → T => f (Fin.cons t z : Fin (m + 1) → T)) hs
    calc f x = ∑ t, e (x 0) t * f (Function.update x 0 t) := h 0 x
      _ = ∑ t, e (x 0) t * ∑ w : Fin m → T, (∏ k : Fin m, e (x k.succ) (w k)) * f (Fin.cons t w : Fin (m + 1) → T) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [update_zero x t, hg t fun k => x k.succ]
      _ = ∑ t : T, ∑ w : Fin m → T, (∏ k : Fin (m + 1), e (x k) ((Fin.cons t w : Fin (m + 1) → T) k)) *
            f (Fin.cons t w : Fin (m + 1) → T) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
      _ = ∑ y : Fin (m + 1) → T, (∏ k, e (x k) (y k)) * f y :=
          (sum_cons fun y : Fin (m + 1) → T => (∏ k, e (x k) (y k)) * f y).symm

/-- Replace the two indices at the site `k`. -/
private def updPair (k : Fin n) (X : RegPair n q) (u : Fin q × Fin q) : RegPair n q :=
  (Function.update X.1 k u.1, Function.update X.2 k u.2)

private theorem updPair_self (k : Fin n) (X : RegPair n q) : updPair k X (X.1 k, X.2 k) = X :=
  Prod.ext (Function.update_eq_self k X.1) (Function.update_eq_self k X.2)

/-- A sum over the strings that agree with `x` off `k` is a sum over the value at `k`. -/
private theorem sum_agree_off (k : Fin n) (x : Reg n q) (f : Reg n q → ℂ) :
    ∑ w, (if ∀ j, j ≠ k → x j = w j then f w else 0) = ∑ s, f (Function.update x k s) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun s => Function.update x k s) (fun w => w k) ?_ ?_ ?_ ?_ ?_
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    rw [Function.update_of_ne hj]
  · intro w _
    exact Finset.mem_univ _
  · intro s _
    simp
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · rw [Function.update_of_ne hj, hw j hj]
  · intro s _
    rfl

/-- The row `x[k ↦ s]` of a one-site operator. -/
private theorem sum_siteOp (k : Fin n) (a : Matrix (Fin q) (Fin q) ℂ) (x : Reg n q) (s : Fin q) (F : Reg n q → ℂ) :
    ∑ y, siteOp k a (Function.update x k s) y * F y = ∑ t, a s t * F (Function.update x k t) := by
  have h1 : ∀ y : Reg n q, siteOp k a (Function.update x k s) y * F y =
      if ∀ j, j ≠ k → x j = y j then a s (y k) * F y else 0 := by
    intro y
    have hiff : (∀ j, j ≠ k → Function.update x k s j = y j) ↔ ∀ j, j ≠ k → x j = y j := by
      constructor
      · intro h j hj
        have h' := h j hj
        rwa [Function.update_of_ne hj] at h'
      · intro h j hj
        rw [Function.update_of_ne hj]
        exact h j hj
    have h2 : siteOp k a (Function.update x k s) y =
        if ∀ j, j ≠ k → Function.update x k s j = y j then a (Function.update x k s k) (y k) else 0 := rfl
    rw [h2, Function.update_self]
    by_cases h : ∀ j, j ≠ k → x j = y j
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h, zero_mul]
  rw [Finset.sum_congr rfl fun y _ => h1 y, sum_agree_off k x fun y => a s (y k) * F y]
  exact Finset.sum_congr rfl fun t _ => by rw [Function.update_self]

/-- `twoCopy c` of a one-site operator is a product of two one-site operators. -/
private theorem exists_twoCopy_siteOp (c : Bool) (k : Fin n) (a : Matrix (Fin q) (Fin q) ℂ) :
    ∃ a' : Matrix (Fin q) (Fin q) ℂ,
      (∀ X Y : RegPair n q, twoCopy c (siteOp k a) X Y = siteOp k a X.1 Y.1 * siteOp k a' X.2 Y.2) ∧
        ∀ x y : Fin q × Fin q, twoCopy c a x y = a x.1 y.1 * a' x.2 y.2 := by
  cases c with
  | true => exact ⟨a, fun X Y => twoCopy_true_apply _ X Y, fun x y => twoCopy_true_apply a x y⟩
  | false =>
    refine ⟨Matrix.of fun s t => star (a s t), fun X Y => ?_, fun x y => twoCopy_false_apply a x y⟩
    have h : star (siteOp k a X.2 Y.2) = siteOp k (Matrix.of fun s t => star (a s t)) X.2 Y.2 := by
      show star (if ∀ j, j ≠ k → X.2 j = Y.2 j then a (X.2 k) (Y.2 k) else 0) =
        if ∀ j, j ≠ k → X.2 j = Y.2 j then star (a (X.2 k) (Y.2 k)) else 0
      by_cases h1 : ∀ j, j ≠ k → X.2 j = Y.2 j
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, star_zero]
    rw [twoCopy_false_apply, h]

private theorem sum_twoCopy_siteOp (c : Bool) (k : Fin n) (a : Matrix (Fin q) (Fin q) ℂ) (X : RegPair n q)
    (x : Fin q × Fin q) (F : RegPair n q → ℂ) :
    ∑ U, twoCopy c (siteOp k a) (updPair k X x) U * F U = ∑ u, twoCopy c a x u * F (updPair k X u) := by
  obtain ⟨a', h1, h2⟩ := exists_twoCopy_siteOp c k a
  calc ∑ U, twoCopy c (siteOp k a) (updPair k X x) U * F U
      = ∑ y₁ : Reg n q, ∑ y₂ : Reg n q, siteOp k a (Function.update X.1 k x.1) y₁ *
          (siteOp k a' (Function.update X.2 k x.2) y₂ * F (y₁, y₂)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        have h3 : twoCopy c (siteOp k a) (updPair k X x) (y₁, y₂) =
            siteOp k a (Function.update X.1 k x.1) y₁ * siteOp k a' (Function.update X.2 k x.2) y₂ := h1 _ _
        rw [h3, mul_assoc]
    _ = ∑ y₁ : Reg n q, siteOp k a (Function.update X.1 k x.1) y₁ *
          ∑ t₂, a' x.2 t₂ * F (y₁, Function.update X.2 k t₂) := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [← Finset.mul_sum, sum_siteOp k a' X.2 x.2 fun y₂ => F (y₁, y₂)]
    _ = ∑ t₁, a x.1 t₁ * ∑ t₂, a' x.2 t₂ * F (Function.update X.1 k t₁, Function.update X.2 k t₂) :=
        sum_siteOp k a X.1 x.1 fun y₁ => ∑ t₂, a' x.2 t₂ * F (y₁, Function.update X.2 k t₂)
    _ = ∑ u, twoCopy c a x u * F (updPair k X u) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        have h3 : twoCopy c a x (t₁, t₂) = a x.1 t₁ * a' x.2 t₂ := h2 _ _
        have h4 : updPair k X (t₁, t₂) = (Function.update X.1 k t₁, Function.update X.2 k t₂) := rfl
        rw [h3, h4, mul_assoc]

private theorem sum_star_twoCopy_siteOp (c : Bool) (k : Fin n) (a : Matrix (Fin q) (Fin q) ℂ) (Y : RegPair n q)
    (y : Fin q × Fin q) (F : RegPair n q → ℂ) :
    ∑ V, F V * star (twoCopy c (siteOp k a) (updPair k Y y) V) = ∑ v, F (updPair k Y v) * star (twoCopy c a y v) := by
  have h := congrArg star (sum_twoCopy_siteOp c k a Y y fun V => star (F V))
  rw [star_sum, star_sum] at h
  calc ∑ V, F V * star (twoCopy c (siteOp k a) (updPair k Y y) V)
      = ∑ V, star (twoCopy c (siteOp k a) (updPair k Y y) V * star (F V)) := by
        refine Finset.sum_congr rfl fun V _ => ?_
        rw [star_mul', star_star]
        exact mul_comm _ _
    _ = ∑ v, star (twoCopy c a y v * star (F (updPair k Y v))) := h
    _ = ∑ v, F (updPair k Y v) * star (twoCopy c a y v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_mul', star_star]
        exact mul_comm _ _

/-- `A` as a function of the indices at the site `k`; the other indices are those of `X` and `Y`. -/
private def sliceMat (A : Matrix (RegPair n q) (RegPair n q) ℂ) (k : Fin n) (X Y : RegPair n q) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun u v => A (updPair k X u) (updPair k Y v)

private theorem sliceMat_apply (A : Matrix (RegPair n q) (RegPair n q) ℂ) (k : Fin n) (X Y : RegPair n q)
    (u v : Fin q × Fin q) : sliceMat A k X Y u v = A (updPair k X u) (updPair k Y v) := rfl

/-- If `A` commutes with a one-site operator at `k`, so do its slices. -/
private theorem slice_invariant (c : Bool) (k : Fin n) (A : Matrix (RegPair n q) (RegPair n q) ℂ)
    (a : Matrix (Fin q) (Fin q) ℂ) (hA : twoCopy c (siteOp k a) * A * (twoCopy c (siteOp k a))ᴴ = A) (X Y : RegPair n q) :
    twoCopy c a * sliceMat A k X Y * (twoCopy c a)ᴴ = sliceMat A k X Y := by
  ext x y
  have h := congrFun (congrFun hA (updPair k X x)) (updPair k Y y)
  rw [conj_entry] at h
  rw [conj_entry]
  calc ∑ u, ∑ v, twoCopy c a x u * sliceMat A k X Y u v * star (twoCopy c a y v)
      = ∑ u, twoCopy c a x u * ∑ v, A (updPair k X u) (updPair k Y v) * star (twoCopy c a y v) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [sliceMat_apply, mul_assoc]
    _ = ∑ u, twoCopy c a x u *
          ∑ V, A (updPair k X u) V * star (twoCopy c (siteOp k a) (updPair k Y y) V) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sum_star_twoCopy_siteOp c k a Y y fun V => A (updPair k X u) V]
    _ = ∑ U, twoCopy c (siteOp k a) (updPair k X x) U *
          ∑ V, A U V * star (twoCopy c (siteOp k a) (updPair k Y y) V) :=
        (sum_twoCopy_siteOp c k a X x fun U => ∑ V, A U V * star (twoCopy c (siteOp k a) (updPair k Y y) V)).symm
    _ = ∑ U, ∑ V, twoCopy c (siteOp k a) (updPair k X x) U * A U V *
          star (twoCopy c (siteOp k a) (updPair k Y y) V) := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V _ => ?_
        rw [mul_assoc]
    _ = sliceMat A k X Y x y := h

/-- The kernel of the projection onto the commutant on one site. -/
private def siteKer (q : ℕ) (c : Bool) (p t : (Fin q × Fin q) × (Fin q × Fin q)) : ℂ :=
  ∑ b, (siteProj q c b t.2 t.1 : ℂ) / ((siteProj q c b).trace : ℂ) * (siteProj q c b p.1 p.2 : ℂ)

/-- The one-site theorem for the indices at the site `k`. -/
private theorem slice_expand (hq : 2 ≤ q) (c : Bool) (A : Matrix (RegPair n q) (RegPair n q) ℂ) (k : Fin n)
    (hA : ∀ a : UG (Fin q), twoCopy c (siteOp k (a : Matrix (Fin q) (Fin q) ℂ)) * A *
      (twoCopy c (siteOp k (a : Matrix (Fin q) (Fin q) ℂ)))ᴴ = A) (X Y : RegPair n q) :
    A X Y = ∑ t : (Fin q × Fin q) × (Fin q × Fin q),
      siteKer q c ((X.1 k, X.2 k), (Y.1 k, Y.2 k)) t * A (updPair k X t.1) (updPair k Y t.2) := by
  have h := eq_sum_siteProj_of_invariant hq c (sliceMat A k X Y)
    (fun a => slice_invariant c k A (a : Matrix (Fin q) (Fin q) ℂ) (hA a) X Y) (X.1 k, X.2 k) (Y.1 k, Y.2 k)
  calc A X Y = sliceMat A k X Y (X.1 k, X.2 k) (Y.1 k, Y.2 k) := by
        rw [sliceMat_apply, updPair_self, updPair_self]
    _ = ∑ b, ((∑ u, ∑ v, (siteProj q c b v u : ℂ) * sliceMat A k X Y u v) / ((siteProj q c b).trace : ℂ)) *
          siteProj q c b (X.1 k, X.2 k) (Y.1 k, Y.2 k) := h
    _ = ∑ b, ∑ t : (Fin q × Fin q) × (Fin q × Fin q),
          (siteProj q c b t.2 t.1 : ℂ) / ((siteProj q c b).trace : ℂ) *
            (siteProj q c b (X.1 k, X.2 k) (Y.1 k, Y.2 k) : ℂ) * A (updPair k X t.1) (updPair k Y t.2) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have h1 : ∑ t : (Fin q × Fin q) × (Fin q × Fin q), (siteProj q c b t.2 t.1 : ℂ) * sliceMat A k X Y t.1 t.2 =
            ∑ u, ∑ v, (siteProj q c b v u : ℂ) * sliceMat A k X Y u v :=
          Fintype.sum_prod_type' fun u v : Fin q × Fin q => (siteProj q c b v u : ℂ) * sliceMat A k X Y u v
        rw [← h1, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [sliceMat_apply]
        ring
    _ = ∑ t : (Fin q × Fin q) × (Fin q × Fin q), ∑ b,
          (siteProj q c b t.2 t.1 : ℂ) / ((siteProj q c b).trace : ℂ) *
            (siteProj q c b (X.1 k, X.2 k) (Y.1 k, Y.2 k) : ℂ) * A (updPair k X t.1) (updPair k Y t.2) :=
        Finset.sum_comm
    _ = ∑ t : (Fin q × Fin q) × (Fin q × Fin q),
          siteKer q c ((X.1 k, X.2 k), (Y.1 k, Y.2 k)) t * A (updPair k X t.1) (updPair k Y t.2) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold siteKer
        rw [Finset.sum_mul]

/-- The indices of an entry `A X Y`, site by site. -/
private def entryEquiv (n q : ℕ) :
    (Fin n → (Fin q × Fin q) × (Fin q × Fin q)) ≃ RegPair n q × RegPair n q where
  toFun w := ((fun k => (w k).1.1, fun k => (w k).1.2), (fun k => (w k).2.1, fun k => (w k).2.2))
  invFun p := fun k => ((p.1.1 k, p.1.2 k), (p.2.1 k, p.2.2 k))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem update_comp {α β : Type} (g : α → β) (w : Fin n → α) (k : Fin n) (t : α) :
    Function.update (fun j => g (w j)) k (g t) = fun j => g (Function.update w k t j) := by
  funext j
  by_cases hj : j = k
  · rw [hj, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

private theorem updPair_entryEquiv_fst (w : Fin n → (Fin q × Fin q) × (Fin q × Fin q)) (k : Fin n)
    (t : (Fin q × Fin q) × (Fin q × Fin q)) :
    updPair k (entryEquiv n q w).1 t.1 = (entryEquiv n q (Function.update w k t)).1 :=
  Prod.ext (update_comp (fun p : (Fin q × Fin q) × (Fin q × Fin q) => p.1.1) w k t)
    (update_comp (fun p : (Fin q × Fin q) × (Fin q × Fin q) => p.1.2) w k t)

private theorem updPair_entryEquiv_snd (w : Fin n → (Fin q × Fin q) × (Fin q × Fin q)) (k : Fin n)
    (t : (Fin q × Fin q) × (Fin q × Fin q)) :
    updPair k (entryEquiv n q w).2 t.2 = (entryEquiv n q (Function.update w k t)).2 :=
  Prod.ext (update_comp (fun p : (Fin q × Fin q) × (Fin q × Fin q) => p.2.1) w k t)
    (update_comp (fun p : (Fin q × Fin q) × (Fin q × Fin q) => p.2.2) w k t)

private theorem sum_entryEquiv (g : RegPair n q → RegPair n q → ℂ) :
    ∑ y, g (entryEquiv n q y).1 (entryEquiv n q y).2 = ∑ U, ∑ V, g U V := by
  have h : ∑ y, g (entryEquiv n q y).1 (entryEquiv n q y).2 = ∑ p : RegPair n q × RegPair n q, g p.1 p.2 :=
    Fintype.sum_equiv (entryEquiv n q) _ _ fun _ => rfl
  exact h.trans (Fintype.sum_prod_type' g)

/-- The product of the one-site kernels is the kernel of the projection onto the span of the `pairProj c σ`. -/
private theorem prod_siteKer (c : Bool) (X Y : RegPair n q) (y : Fin n → (Fin q × Fin q) × (Fin q × Fin q)) :
    ∏ k, siteKer q c ((X.1 k, X.2 k), (Y.1 k, Y.2 k)) (y k) =
      ∑ σ : Fin n → Bool, (pairProj c σ (entryEquiv n q y).2 (entryEquiv n q y).1 : ℂ) / (pairDim q c σ : ℂ) *
        (pairProj c σ X Y : ℂ) := by
  calc ∏ k, siteKer q c ((X.1 k, X.2 k), (Y.1 k, Y.2 k)) (y k)
      = ∑ σ : Fin n → Bool, ∏ k, (siteProj q c (σ k) (y k).2 (y k).1 : ℂ) / ((siteProj q c (σ k)).trace : ℂ) *
          (siteProj q c (σ k) (X.1 k, X.2 k) (Y.1 k, Y.2 k) : ℂ) :=
        Fintype.prod_sum fun (k : Fin n) (b : Bool) =>
          (siteProj q c b (y k).2 (y k).1 : ℂ) / ((siteProj q c b).trace : ℂ) *
            (siteProj q c b (X.1 k, X.2 k) (Y.1 k, Y.2 k) : ℂ)
    _ = ∑ σ : Fin n → Bool, (pairProj c σ (entryEquiv n q y).2 (entryEquiv n q y).1 : ℂ) / (pairDim q c σ : ℂ) *
          (pairProj c σ X Y : ℂ) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h1 : pairProj c σ (entryEquiv n q y).2 (entryEquiv n q y).1 =
            ∏ k, siteProj q c (σ k) (y k).2 (y k).1 := rfl
        have h2 : pairDim q c σ = ∏ k, (siteProj q c (σ k)).trace := rfl
        rw [h1, h2, pairProj_apply c σ X Y, Complex.ofReal_prod, Complex.ofReal_prod, Complex.ofReal_prod,
          Finset.prod_mul_distrib, Finset.prod_div_distrib]

/-- **The commutant of all one-site unitaries on two copies.** -/
theorem eq_sum_pairProj_of_invariant (hq : 2 ≤ q) (c : Bool) (A : Matrix (RegPair n q) (RegPair n q) ℂ)
    (hA : ∀ (k : Fin n) (a : UG (Fin q)), twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) * A *
      (twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ))ᴴ = A) (X Y : RegPair n q) :
    A X Y = ∑ σ, ((∑ U, ∑ V, (pairProj c σ V U : ℂ) * A U V) / (pairDim q c σ : ℂ)) * pairProj c σ X Y := by
  have hsite : ∀ (k : Fin n) (w : Fin n → (Fin q × Fin q) × (Fin q × Fin q)),
      A (entryEquiv n q w).1 (entryEquiv n q w).2 = ∑ t, siteKer q c (w k) t *
        A (entryEquiv n q (Function.update w k t)).1 (entryEquiv n q (Function.update w k t)).2 := by
    intro k w
    have h1 := slice_expand hq c A k (fun a => hA k a) (entryEquiv n q w).1 (entryEquiv n q w).2
    refine h1.trans (Finset.sum_congr rfl fun t _ => ?_)
    have h2 : ((((entryEquiv n q w).1.1 k, (entryEquiv n q w).1.2 k),
        ((entryEquiv n q w).2.1 k, (entryEquiv n q w).2.2 k)) : (Fin q × Fin q) × (Fin q × Fin q)) = w k := rfl
    rw [updPair_entryEquiv_fst, updPair_entryEquiv_snd, h2]
  have h0 : A X Y = ∑ y : Fin n → (Fin q × Fin q) × (Fin q × Fin q),
      (∏ k, siteKer q c ((X.1 k, X.2 k), (Y.1 k, Y.2 k)) (y k)) * A (entryEquiv n q y).1 (entryEquiv n q y).2 :=
    eq_sum_prod_of_site (siteKer q c) n (fun w => A (entryEquiv n q w).1 (entryEquiv n q w).2) hsite
      (fun k => ((X.1 k, X.2 k), (Y.1 k, Y.2 k)))
  calc A X Y = ∑ y : Fin n → (Fin q × Fin q) × (Fin q × Fin q),
        (∏ k, siteKer q c ((X.1 k, X.2 k), (Y.1 k, Y.2 k)) (y k)) * A (entryEquiv n q y).1 (entryEquiv n q y).2 := h0
    _ = ∑ y : Fin n → (Fin q × Fin q) × (Fin q × Fin q), ∑ σ : Fin n → Bool,
          (pairProj c σ (entryEquiv n q y).2 (entryEquiv n q y).1 : ℂ) / (pairDim q c σ : ℂ) *
            (pairProj c σ X Y : ℂ) * A (entryEquiv n q y).1 (entryEquiv n q y).2 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [prod_siteKer c X Y y, Finset.sum_mul]
    _ = ∑ σ : Fin n → Bool, ∑ y : Fin n → (Fin q × Fin q) × (Fin q × Fin q),
          (pairProj c σ (entryEquiv n q y).2 (entryEquiv n q y).1 : ℂ) / (pairDim q c σ : ℂ) *
            (pairProj c σ X Y : ℂ) * A (entryEquiv n q y).1 (entryEquiv n q y).2 := Finset.sum_comm
    _ = ∑ σ, ((∑ U, ∑ V, (pairProj c σ V U : ℂ) * A U V) / (pairDim q c σ : ℂ)) * pairProj c σ X Y := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← sum_entryEquiv fun U V => (pairProj c σ V U : ℂ) * A U V, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring

end ApproxDesign
