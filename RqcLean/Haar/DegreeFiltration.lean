import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Prod
import RqcLean.Haar.GroupTwirl
import RqcLean.Haar.TensorPower
import RqcLean.Haar.Weingarten.Casimir
import RqcLean.Matrix.HilbertSchmidt.Norm

/-!
# Averages of nonnegative functions of bounded degree on the unitary group

`degreeFun ι k` is the space of functions on `U(ι)` spanned by the products of `k` matrix entries and `k` conjugated
matrix entries. Let `ν` be a probability measure on `U(ι)` such that for every `1 ≤ j ≤ k` the average of
`U^{⊗j} X (U^{⊗j})ᴴ` over `ν` has Hilbert–Schmidt norm at most `c j ‖X‖` for every traceless operator `X` on `j` copies.
Then the `ν`-average of a nonnegative function `F` in `degreeFun ι k` differs from its Haar average by at most
`(∑_{j=1}^k N_j c_j) ∫ F dHaar`, where `N_j` is the dimension of `degreeFun ι j`.

## Main results

* `degreeFun_mono`: `degreeFun ι j ≤ degreeFun ι k` for `j ≤ k`;
* `degreeFun_eq_span_trace`: `degreeFun ι k` is the span of the functions `U ↦ tr(Aᴴ U^{⊗k} X (U^{⊗k})ᴴ)`;
* `prod_mul_prod_star_mem_degreeFun`: products of `k` entries and `k` conjugated entries, over any index types;
* `normSq_sum_mem_degreeFun`: `|ℓ(U)|²` for a linear combination `ℓ` of products of `p` entries and `p'` conjugated
  entries, `p + p' = k`;
* `finrank_degreeFun_le_pow`, `finrank_degreeFun_le_choose`: `N_j ≤ D^(4 j)` and `N_j ≤ (choose (D² + j - 1) j)²` with
  `D = card ι`;
* **`abs_integral_sub_haar_le`**: the bound described above, `abs_integral_sub_haar_le_pow` with `D^(4 j)` in place of
  `N_j`, and `abs_integral_normSq_sub_haar_le` for `F = |ℓ|²`.

## Proof

Continuous functions on `U(ι)` with the inner product of `L²(Haar)` form an inner product space `HaarFun ι`.

* Write `F = ∑_j u_j`, where `u_j` has degree `j` and is orthogonal to all functions of degree `j - 1`.
* If a finite-dimensional space `S` of continuous functions is invariant under left translations, then
  `|u(x)|² ≤ dim S ‖u‖²` for `u ∈ S` (`HaarFun.norm_apply_sq_le`). As `F ≥ 0`, this gives `‖u_j‖ ≤ √N_j ∫ F dHaar`.
* The operator `(R u)(h) = ∫ u(h g) dν(g)` satisfies `‖R u_j‖ ≤ c_j ‖u_j‖` (`norm_avgR_sq_le`): for an eigenvector `u` of
  `R* R` on the functions of degree `j` orthogonal to degree `j - 1`, the operators with entries `⟨entryF p q, u⟩`, for
  fixed `p`, are traceless, and the average over `ν` multiplies their squared norm by the eigenvalue of `u`.
* `∫ u_j dν = (R u_j)(1)`.
-/

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k t : ℕ}

/-! ## Products of matrix entries -/

/-- The product of the `k` entries `U (p.1 m) (q.1 m)` and the `k` conjugated entries `star (U (p.2 m) (q.2 m))`. -/
def entryProd (p q : (Fin k → ι) × (Fin k → ι)) (U : UGι ι) : ℂ :=
  tpowι k (U : Matrix ι ι ℂ) p.1 q.1 * star (tpowι k (U : Matrix ι ι ℂ) p.2 q.2)

variable (ι k) in
/-- The functions on `U(ι)` that are linear combinations of products of `k` matrix entries and `k` conjugated matrix
entries. -/
def degreeFun : Submodule ℂ (UGι ι → ℂ) :=
  Submodule.span ℂ (Set.range fun pq : ((Fin k → ι) × (Fin k → ι)) × ((Fin k → ι) × (Fin k → ι)) =>
    entryProd pq.1 pq.2)

theorem entryProd_mem_degreeFun (p q : (Fin k → ι) × (Fin k → ι)) : entryProd p q ∈ degreeFun ι k :=
  Submodule.subset_span ⟨(p, q), rfl⟩

instance instFiniteDimensionalDegreeFun : FiniteDimensional ℂ (degreeFun ι k) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem continuous_entryProd (p q : (Fin k → ι) × (Fin k → ι)) : Continuous (entryProd p q) :=
  ((continuous_tpowι k).matrix_elem p.1 q.1).mul ((continuous_tpowι k).matrix_elem p.2 q.2).star

/-- The products of entries at a product `U V` of two unitaries. -/
theorem entryProd_mul (p q : (Fin k → ι) × (Fin k → ι)) (U V : UGι ι) :
    entryProd p q (U * V) = ∑ r, entryProd p r U * entryProd r q V := by
  have h : ((U * V : UGι ι) : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ) := rfl
  simp only [entryProd, h, tpowι_mul, Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => by ring

/-- The products of entries at the inverse of a unitary. -/
theorem star_entryProd_inv (r q : (Fin k → ι) × (Fin k → ι)) (V : UGι ι) :
    star (entryProd r q V⁻¹) = entryProd q r V := by
  have h : ((V⁻¹ : UGι ι) : Matrix ι ι ℂ) = (V : Matrix ι ι ℂ)ᴴ := rfl
  simp only [entryProd, h, ← conjTranspose_tpowι, Matrix.conjTranspose_apply, star_mul', star_star]

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of `V^{⊗(t+1)}` after changing the column index of the factor `r`. -/
theorem tpowι_update (V : Matrix ι ι ℂ) (r : Fin (t + 1)) (I K : Fin (t + 1) → ι) (c : ι) :
    tpowι (t + 1) V I (Function.update K r c) = V (I r) c * tpowι t V (r.removeNth I) (r.removeNth K) := by
  rw [tpowι_apply, Fin.prod_univ_succAbove _ r, Function.update_self]
  simp [tpowι_apply, Fin.removeNth]

/-- Contracting one column index of the entries with one column index of the conjugated entries lowers the degree. -/
theorem sum_entryProd_update (p : (Fin (t + 1) → ι) × (Fin (t + 1) → ι)) (r s : Fin (t + 1))
    (K L : Fin (t + 1) → ι) (U : UGι ι) :
    ∑ c, entryProd p (Function.update K r c, Function.update L s c) U =
      (1 : Matrix ι ι ℂ) (p.1 r) (p.2 s) *
        entryProd (r.removeNth p.1, s.removeNth p.2) (r.removeNth K, s.removeNth L) U := by
  have h := congrFun (congrFun (mul_conjTranspose_self_of_mem_unitaryGroup U.2) (p.1 r)) (p.2 s)
  rw [Matrix.mul_apply] at h
  simp only [entryProd, tpowι_update, star_mul']
  rw [← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_apply]
  ring

/-- A product of `t` entries and `t` conjugated entries as a sum of products with one more factor of each kind. -/
theorem entryProd_eq_sum_cons (a : ι) (p q : (Fin t → ι) × (Fin t → ι)) (U : UGι ι) :
    entryProd p q U = ∑ c, entryProd (k := t + 1)
      (Fin.cons (α := fun _ => ι) c p.1, Fin.cons (α := fun _ => ι) c p.2)
      (Fin.cons (α := fun _ => ι) a q.1, Fin.cons (α := fun _ => ι) a q.2) U := by
  have h := congrFun (congrFun (conjTranspose_mul_self_of_mem_unitaryGroup U.2) a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [entryProd, tpowι_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, star_mul']
  rw [← one_mul ((∏ m, (U : Matrix ι ι ℂ) (p.1 m) (q.1 m)) * _), ← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_apply]
  ring

theorem degreeFun_le_succ [Nonempty ι] (t : ℕ) : degreeFun ι t ≤ degreeFun ι (t + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨p, q⟩, rfl⟩
  have h : entryProd p q = ∑ c, entryProd (k := t + 1)
      (Fin.cons (α := fun _ => ι) c p.1, Fin.cons (α := fun _ => ι) c p.2)
      (Fin.cons (α := fun _ => ι) (Classical.arbitrary ι) q.1,
        Fin.cons (α := fun _ => ι) (Classical.arbitrary ι) q.2) := by
    funext U
    rw [Finset.sum_apply]
    exact entryProd_eq_sum_cons _ p q U
  change entryProd p q ∈ degreeFun ι (t + 1)
  rw [h]
  exact Submodule.sum_mem _ fun c _ => entryProd_mem_degreeFun _ _

/-- Functions of degree `j` are functions of degree `k` for every `k ≥ j`. -/
theorem degreeFun_mono [Nonempty ι] : Monotone (degreeFun ι) := monotone_nat_of_le_succ degreeFun_le_succ

/-- A product of `k` entries and `k` conjugated entries, indexed by any two types with `k` elements, is in
`degreeFun ι k`. -/
theorem prod_mul_prod_star_mem_degreeFun {α β : Type*} [Fintype α] [Fintype β] (hα : Fintype.card α = k)
    (hβ : Fintype.card β = k) (i j : α → ι) (i' j' : β → ι) :
    (fun U : UGι ι => (∏ a, (U : Matrix ι ι ℂ) (i a) (j a)) * ∏ b, star ((U : Matrix ι ι ℂ) (i' b) (j' b))) ∈
      degreeFun ι k := by
  let e := Fintype.equivFinOfCardEq hα
  let f := Fintype.equivFinOfCardEq hβ
  have h : (fun U : UGι ι => (∏ a, (U : Matrix ι ι ℂ) (i a) (j a)) *
      ∏ b, star ((U : Matrix ι ι ℂ) (i' b) (j' b))) =
      entryProd (i ∘ e.symm, i' ∘ f.symm) (j ∘ e.symm, j' ∘ f.symm) := by
    funext U
    simp only [entryProd, tpowι_apply, star_prod, Function.comp_apply]
    rw [e.symm.prod_comp fun a => (U : Matrix ι ι ℂ) (i a) (j a),
      f.symm.prod_comp fun b => star ((U : Matrix ι ι ℂ) (i' b) (j' b))]
  rw [h]
  exact entryProd_mem_degreeFun _ _

/-- If `ℓ` is a linear combination of products of `p` entries and `p'` conjugated entries, then `|ℓ|²` is in
`degreeFun ι (p + p')`. -/
theorem normSq_sum_mem_degreeFun {σ : Type*} [Fintype σ] {p p' : ℕ} (hk : p + p' = k) (w : σ → ℂ)
    (x y : σ → Fin p → ι) (x' y' : σ → Fin p' → ι) :
    (fun U : UGι ι => (Complex.normSq (∑ s, w s * ((∏ i, (U : Matrix ι ι ℂ) (x s i) (y s i)) *
      ∏ j, star ((U : Matrix ι ι ℂ) (x' s j) (y' s j)))) : ℂ)) ∈ degreeFun ι k := by
  have hcard : Fintype.card (Fin p ⊕ Fin p') = k := by simp [hk]
  have h : (fun U : UGι ι => (Complex.normSq (∑ s, w s * ((∏ i, (U : Matrix ι ι ℂ) (x s i) (y s i)) *
      ∏ j, star ((U : Matrix ι ι ℂ) (x' s j) (y' s j)))) : ℂ)) =
      ∑ s, ∑ s', (w s * star (w s')) • fun U : UGι ι =>
        (∏ a : Fin p ⊕ Fin p', (U : Matrix ι ι ℂ) (Sum.elim (x s) (x' s') a) (Sum.elim (y s) (y' s') a)) *
        ∏ b : Fin p ⊕ Fin p', star ((U : Matrix ι ι ℂ) (Sum.elim (x s') (x' s) b) (Sum.elim (y s') (y' s) b)) := by
    funext U
    rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      star_mul', star_prod, star_star]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring
  rw [h]
  exact Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun s' _ => Submodule.smul_mem _ _
    (prod_mul_prod_star_mem_degreeFun hcard hcard _ _ _ _)

/-- `degreeFun ι k` is the span of the functions `U ↦ tr(Aᴴ U^{⊗k} X (U^{⊗k})ᴴ)`. -/
theorem degreeFun_eq_span_trace : degreeFun ι k = Submodule.span ℂ (Set.range fun
    AX : Matrix (Fin k → ι) (Fin k → ι) ℂ × Matrix (Fin k → ι) (Fin k → ι) ℂ => fun U : UGι ι =>
      (AX.1ᴴ * (tpowι k (U : Matrix ι ι ℂ) * AX.2 * (tpowι k (U : Matrix ι ι ℂ))ᴴ)).trace) := by
  have key : ∀ A X : Matrix (Fin k → ι) (Fin k → ι) ℂ, (fun U : UGι ι =>
      (Aᴴ * (tpowι k (U : Matrix ι ι ℂ) * X * (tpowι k (U : Matrix ι ι ℂ))ᴴ)).trace) =
      ∑ J, ∑ I, ∑ K, ∑ L, (star (A I J) * X K L) • entryProd (I, J) (K, L) := fun A X => by
    funext U
    simp only [Matrix.trace, Matrix.diag, Finset.sum_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [conj_tpowι_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, entryProd]
    ring
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨⟨I, J⟩, ⟨K, L⟩⟩, rfl⟩
    refine Submodule.subset_span ⟨(Matrix.single I J 1, Matrix.single K L 1), ?_⟩
    refine (key _ _).trans ?_
    rw [Finset.sum_eq_single J, Finset.sum_eq_single I, Finset.sum_eq_single K, Finset.sum_eq_single L]
    all_goals simp +contextual [Matrix.single_apply, eq_comm]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨A, X⟩, rfl⟩
    change (fun U : UGι ι =>
      (Aᴴ * (tpowι k (U : Matrix ι ι ℂ) * X * (tpowι k (U : Matrix ι ι ℂ))ᴴ)).trace) ∈ degreeFun ι k
    rw [key]
    exact Submodule.sum_mem _ fun J _ => Submodule.sum_mem _ fun I _ => Submodule.sum_mem _ fun K _ =>
      Submodule.sum_mem _ fun L _ => Submodule.smul_mem _ _ (entryProd_mem_degreeFun _ _)

/-! ## Dimension -/

/-- `dim (degreeFun ι k) ≤ D^(4 k)` with `D = card ι`. -/
theorem finrank_degreeFun_le_pow : Module.finrank ℂ (degreeFun ι k) ≤ Fintype.card ι ^ (4 * k) := by
  refine (finrank_range_le_card _).trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

/-- `dim (degreeFun ι k) ≤ (choose (D² + k - 1) k)²` with `D = card ι`: a product of entries does not depend on the order
of the factors. -/
theorem finrank_degreeFun_le_choose :
    Module.finrank ℂ (degreeFun ι k) ≤ ((Fintype.card ι ^ 2 + k - 1).choose k) ^ 2 := by
  let f : Sym (ι × ι) k → UGι ι → ℂ := fun s U =>
    ((s : Multiset (ι × ι)).map fun e => (U : Matrix ι ι ℂ) e.1 e.2).prod
  let F : Sym (ι × ι) k × Sym (ι × ι) k → UGι ι → ℂ := fun st U => f st.1 U * star (f st.2 U)
  let sy : (Fin k → ι) → (Fin k → ι) → Sym (ι × ι) k := fun I K =>
    ⟨(Finset.univ : Finset (Fin k)).val.map fun m => (I m, K m), by simp⟩
  have hf : ∀ (I K : Fin k → ι) (U : UGι ι), f (sy I K) U = tpowι k (U : Matrix ι ι ℂ) I K := fun I K U => by
    change (((Finset.univ : Finset (Fin k)).val.map fun m => (I m, K m)).map
      fun e => (U : Matrix ι ι ℂ) e.1 e.2).prod = _
    rw [Multiset.map_map]
    rfl
  have hle : degreeFun ι k ≤ Submodule.span ℂ (Set.range F) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    refine Submodule.subset_span ⟨(sy p.1 q.1, sy p.2 q.2), ?_⟩
    funext U
    change f (sy p.1 q.1) U * star (f (sy p.2 q.2) U) = entryProd p q U
    rw [hf, hf]
    rfl
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range F)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card F).trans (le_of_eq ?_))
  rw [Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_prod, ← sq, ← sq]

/-! ## Continuous functions with the inner product of `L²(Haar)` -/

variable (ι) in
/-- The continuous complex functions on `U(ι)`, with the inner product `⟪u, v⟫ = ∫ conj(u) v dHaar`. -/
def HaarFun : Type _ := C(UGι ι, ℂ)

namespace HaarFun

instance : AddCommGroup (HaarFun ι) := inferInstanceAs (AddCommGroup C(UGι ι, ℂ))

instance : Module ℂ (HaarFun ι) := inferInstanceAs (Module ℂ C(UGι ι, ℂ))

instance : CoeFun (HaarFun ι) fun _ => UGι ι → ℂ := ⟨fun u => ContinuousMap.toFun u⟩

/-- A continuous function as an element of `HaarFun ι`. -/
def mk (f : UGι ι → ℂ) (hf : Continuous f) : HaarFun ι := (⟨f, hf⟩ : C(UGι ι, ℂ))

@[simp] theorem mk_apply (f : UGι ι → ℂ) (hf : Continuous f) (x : UGι ι) : mk f hf x = f x := rfl

theorem continuous (u : HaarFun ι) : Continuous u := ContinuousMap.continuous_toFun u

@[ext] theorem ext {u v : HaarFun ι} (h : ∀ x, u x = v x) : u = v := ContinuousMap.ext h

@[simp] theorem add_apply (u v : HaarFun ι) (x : UGι ι) : (u + v) x = u x + v x := rfl

@[simp] theorem smul_apply (a : ℂ) (u : HaarFun ι) (x : UGι ι) : (a • u) x = a * u x := rfl

@[simp] theorem zero_apply (x : UGι ι) : (0 : HaarFun ι) x = 0 := rfl

/-- The function underlying an element of `HaarFun ι`, as a linear map. -/
def coeL : HaarFun ι →ₗ[ℂ] (UGι ι → ℂ) where
  toFun u := u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coeL_apply (u : HaarFun ι) : coeL u = (u : UGι ι → ℂ) := rfl

theorem coeL_injective : Function.Injective (coeL (ι := ι)) := fun _ _ h => ext fun x => congrFun h x

/-- Evaluation at `x`, as a linear map. -/
def evalL (x : UGι ι) : HaarFun ι →ₗ[ℂ] ℂ := (LinearMap.proj x).comp coeL

@[simp] theorem evalL_apply (x : UGι ι) (u : HaarFun ι) : evalL x u = u x := rfl

theorem sum_apply {σ : Type*} (s : Finset σ) (u : σ → HaarFun ι) (x : UGι ι) :
    (∑ i ∈ s, u i) x = ∑ i ∈ s, u i x := map_sum (evalL x) u s

theorem integrable (u : HaarFun ι) (μ : Measure (UGι ι)) [IsFiniteMeasure μ] : Integrable (fun x => u x) μ :=
  integrable_of_continuous μ u.continuous

theorem integrable_star_mul (u v : HaarFun ι) (μ : Measure (UGι ι)) [IsFiniteMeasure μ] :
    Integrable (fun x => star (u x) * v x) μ :=
  integrable_of_continuous μ (u.continuous.star.mul v.continuous)

/-- The inner product of `L²(Haar)` on continuous functions. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℂ (HaarFun ι) where
  inner u v := ∫ x, star (u x) * v x ∂haarι ι
  conj_inner_symm u v := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [mul_comm]
  re_inner_nonneg u := by
    have h : ∀ x, star (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp only [h]
    rw [integral_complex_ofReal]
    exact integral_nonneg fun x => sq_nonneg _
  add_left u v w := by
    simp only [add_apply, star_add, add_mul]
    exact integral_add (integrable_star_mul u w _) (integrable_star_mul v w _)
  smul_left u v a := by
    simp only [smul_apply, star_mul', mul_assoc]
    exact integral_const_mul _ _
  definite u hu := by
    have h : ∀ x, star (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp only [h] at hu
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hu
    have hc : Continuous fun x => ‖u x‖ ^ 2 := u.continuous.norm.pow 2
    rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (integrable_of_continuous _ hc)] at hu
    have h0 := ((hc.ae_eq_iff_eq (haarι ι) continuous_const).1 hu)
    ext x
    have hx : ‖u x‖ ^ 2 = 0 := congrFun h0 x
    simpa using hx

instance : NormedAddCommGroup (HaarFun ι) := core.toNormedAddCommGroup

instance : InnerProductSpace ℂ (HaarFun ι) := InnerProductSpace.ofCore core.toCore

theorem inner_def (u v : HaarFun ι) : ⟪u, v⟫_ℂ = ∫ x, star (u x) * v x ∂haarι ι := rfl

theorem norm_sq_eq (u : HaarFun ι) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂haarι ι := by
  have h : ∀ x, star (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [inner_def] at h1
  simp only [h] at h1
  rw [integral_complex_ofReal] at h1
  have h2 : ((∫ x, ‖u x‖ ^ 2 ∂haarι ι : ℝ) : ℂ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, Complex.ofReal_pow]
    rfl
  exact (Complex.ofReal_injective h2).symm

/-! ### Left translations and point evaluations -/

/-- The left translation `(L_h u)(x) = u(h x)`. -/
def transL (h : UGι ι) : HaarFun ι →ₗ[ℂ] HaarFun ι where
  toFun u := mk (fun x => u (h * x)) (u.continuous.comp (continuous_const.mul continuous_id))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem transL_apply (h : UGι ι) (u : HaarFun ι) (x : UGι ι) : transL h u x = u (h * x) := rfl

theorem norm_transL (h : UGι ι) (u : HaarFun ι) : ‖transL h u‖ = ‖u‖ := by
  have h1 : ‖transL h u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    exact integral_mul_left_eq_self (fun x => ‖u x‖ ^ 2) h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- **Values against norms.** In a finite-dimensional space `S` of continuous functions that is invariant under left
translations, `|u(x)|² ≤ dim S ‖u‖²`. -/
theorem norm_apply_sq_le (S : Submodule ℂ (HaarFun ι)) [FiniteDimensional ℂ S]
    (hS : ∀ (h : UGι ι) (u : HaarFun ι), u ∈ S → transL h u ∈ S) {u : HaarFun ι} (hu : u ∈ S) (x : UGι ι) :
    ‖u x‖ ^ 2 ≤ Module.finrank ℂ S * ‖u‖ ^ 2 := by
  have : CompleteSpace S := FiniteDimensional.complete ℂ S
  -- `K x` represents the evaluation at `x`
  let K : UGι ι → S := fun x => (InnerProductSpace.toDual ℂ S).symm
    (LinearMap.toContinuousLinearMap ((evalL x).comp S.subtype))
  have hK : ∀ (x : UGι ι) (w : S), ⟪K x, w⟫_ℂ = (w : HaarFun ι) x := fun x w =>
    InnerProductSpace.toDual_symm_apply
  have hle : ∀ x y, ‖K x‖ ≤ ‖K y‖ := fun x y => by
    let w : S := ⟨transL (x * y⁻¹) (K x : HaarFun ι), hS _ _ (K x).2⟩
    have hw : ‖w‖ = ‖K x‖ := norm_transL _ _
    have h1 : ⟪K x, K x⟫_ℂ = ⟪K y, w⟫_ℂ := by
      rw [hK, hK]
      change (K x : HaarFun ι) x = (K x : HaarFun ι) (x * y⁻¹ * y)
      rw [inv_mul_cancel_right]
    have h2 : ‖K x‖ * ‖K x‖ ≤ ‖K y‖ * ‖K x‖ := by
      have h3 : ‖⟪K x, K x⟫_ℂ‖ = ‖K x‖ * ‖K x‖ := by
        rw [inner_self_eq_norm_sq_to_K]
        simp [sq]
      rw [← h3, h1, ← hw]
      exact norm_inner_le_norm _ _
    by_contra hlt
    push Not at hlt
    have h4 : 0 < ‖K x‖ := (norm_nonneg _).trans_lt hlt
    exact absurd (le_of_mul_le_mul_right h2 h4) (not_le.2 hlt)
  let b := stdOrthonormalBasis ℂ S
  have hsum : ∀ y, ‖K y‖ ^ 2 = ∑ i, ‖(b i : HaarFun ι) y‖ ^ 2 := fun y => by
    rw [← b.sum_sq_norm_inner_left (K y)]
    simp only [hK]
  have hc : ∀ i, Continuous fun y => ‖(b i : HaarFun ι) y‖ ^ 2 := fun i => (b i : HaarFun ι).continuous.norm.pow 2
  have hdim : ‖K x‖ ^ 2 ≤ Module.finrank ℂ S :=
    calc ‖K x‖ ^ 2 = ∫ _y, ‖K x‖ ^ 2 ∂haarι ι := by simp
      _ ≤ ∫ y, ∑ i, ‖(b i : HaarFun ι) y‖ ^ 2 ∂haarι ι :=
          integral_mono (integrable_const _)
            (integrable_finsetSum _ fun i _ => integrable_of_continuous _ (hc i))
            fun y => (pow_le_pow_left₀ (norm_nonneg _) (hle x y) 2).trans_eq (hsum y)
      _ = ∑ i, ‖(b i : HaarFun ι)‖ ^ 2 := by
          rw [integral_finsetSum _ fun i _ => integrable_of_continuous _ (hc i)]
          exact Finset.sum_congr rfl fun i _ => (norm_sq_eq _).symm
      _ = Module.finrank ℂ S := by
          have h1 : ∀ i, ‖(b i : HaarFun ι)‖ = 1 := fun i => b.norm_eq_one i
          simp [h1]
  have h5 : ‖u x‖ ≤ ‖K x‖ * ‖u‖ := by
    rw [← hK x ⟨u, hu⟩]
    exact norm_inner_le_norm _ _
  calc ‖u x‖ ^ 2 ≤ (‖K x‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    _ = ‖K x‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hdim (sq_nonneg _)

/-! ### Averages over a second measure -/

/-- The integral over `ν`, as a linear map. -/
def integralL (ν : Measure (UGι ι)) [IsFiniteMeasure ν] : HaarFun ι →ₗ[ℂ] ℂ where
  toFun u := ∫ x, u x ∂ν
  map_add' u v := integral_add (u.integrable ν) (v.integrable ν)
  map_smul' a _ := integral_const_mul a _

theorem integralL_apply (ν : Measure (UGι ι)) [IsFiniteMeasure ν] (u : HaarFun ι) :
    integralL ν u = ∫ x, u x ∂ν := rfl

theorem continuous_integral_mul (ν : Measure (UGι ι)) [IsFiniteMeasure ν] (u : HaarFun ι) :
    Continuous fun h => ∫ g, u (h * g) ∂ν := by
  have h := continuous_parametric_integral_of_continuous (μ := ν) (f := fun h g : UGι ι => u (h * g))
    (u.continuous.comp continuous_mul) isCompact_univ
  simpa only [Measure.restrict_univ] using h

/-- The average of the right translations of `u` over `ν`: `(R u)(h) = ∫ u(h g) dν(g)`. -/
def avgR (ν : Measure (UGι ι)) [IsFiniteMeasure ν] : HaarFun ι →ₗ[ℂ] HaarFun ι where
  toFun u := mk (fun h => ∫ g, u (h * g) ∂ν) (continuous_integral_mul ν u)
  map_add' u v := ext fun _ => integral_add
    (integrable_of_continuous ν (u.continuous.comp (continuous_const.mul continuous_id)))
    (integrable_of_continuous ν (v.continuous.comp (continuous_const.mul continuous_id)))
  map_smul' a _ := ext fun _ => integral_const_mul a _

theorem avgR_apply (ν : Measure (UGι ι)) [IsFiniteMeasure ν] (u : HaarFun ι) (h : UGι ι) :
    avgR ν u h = ∫ g, u (h * g) ∂ν := rfl

/-- The inner product with `R u`, by exchanging the two integrals and translating the Haar integral. -/
theorem inner_avgR (ν : Measure (UGι ι)) [IsFiniteMeasure ν] (v u : HaarFun ι) :
    ⟪v, avgR ν u⟫_ℂ = ∫ g, ∫ h, star (v (h * g⁻¹)) * u h ∂haarι ι ∂ν := by
  have hc : Continuous (Function.uncurry fun h g : UGι ι => star (v h) * u (h * g)) :=
    (v.continuous.comp continuous_fst).star.mul (u.continuous.comp continuous_mul)
  calc ⟪v, avgR ν u⟫_ℂ = ∫ h, ∫ g, star (v h) * u (h * g) ∂ν ∂haarι ι := by
        rw [inner_def]
        refine integral_congr_ae (.of_forall fun h => ?_)
        exact (integral_const_mul _ _).symm
    _ = ∫ g, ∫ h, star (v h) * u (h * g) ∂haarι ι ∂ν :=
        integral_integral_swap (integrable_of_continuous _ hc)
    _ = _ := by
        refine integral_congr_ae (.of_forall fun g => ?_)
        have h := integral_mul_right_eq_self (μ := haarι ι) (fun h => star (v (h * g⁻¹)) * u h) g
        simpa only [mul_inv_cancel_right] using h

end HaarFun

/-! ## The filtration by degree inside `HaarFun ι` -/

open HaarFun

/-- `entryProd p q` as an element of `HaarFun ι`. -/
def entryF (p q : (Fin k → ι) × (Fin k → ι)) : HaarFun ι := HaarFun.mk (entryProd p q) (continuous_entryProd p q)

@[simp] theorem entryF_apply (p q : (Fin k → ι) × (Fin k → ι)) (U : UGι ι) : entryF p q U = entryProd p q U := rfl

variable (ι k) in
/-- `degreeFun ι k` as a subspace of `HaarFun ι`. -/
def degreeHaar : Submodule ℂ (HaarFun ι) :=
  Submodule.span ℂ (Set.range fun pq : ((Fin k → ι) × (Fin k → ι)) × ((Fin k → ι) × (Fin k → ι)) =>
    entryF pq.1 pq.2)

theorem entryF_mem (p q : (Fin k → ι) × (Fin k → ι)) : entryF p q ∈ degreeHaar ι k :=
  Submodule.subset_span ⟨(p, q), rfl⟩

instance instFiniteDimensionalDegreeHaar : FiniteDimensional ℂ (degreeHaar ι k) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

instance instHasOrthogonalProjectionDegreeHaar : (degreeHaar ι k).HasOrthogonalProjection :=
  haveI : CompleteSpace (degreeHaar ι k) := FiniteDimensional.complete ℂ _
  inferInstance

theorem map_degreeHaar : (degreeHaar ι k).map coeL = degreeFun ι k := by
  rw [degreeHaar, Submodule.map_span, ← Set.range_comp]
  rfl

theorem finrank_degreeHaar : Module.finrank ℂ (degreeHaar ι k) = Module.finrank ℂ (degreeFun ι k) := by
  rw [← map_degreeHaar]
  exact (Submodule.equivMapOfInjective coeL coeL_injective _).finrank_eq

theorem degreeHaar_mono [Nonempty ι] : Monotone (degreeHaar ι) := fun j k hjk => by
  have h := degreeFun_mono (ι := ι) hjk
  rw [← map_degreeHaar, ← map_degreeHaar] at h
  exact (Submodule.map_le_map_iff_of_injective coeL_injective _ _).1 h

/-- A linear map sends `degreeHaar ι k` into a subspace if it sends the products of entries there. -/
theorem map_mem_of_entryF {E : Type*} [AddCommGroup E] [Module ℂ E] {S : Submodule ℂ E} (T : HaarFun ι →ₗ[ℂ] E)
    (h : ∀ p q : (Fin k → ι) × (Fin k → ι), T (entryF p q) ∈ S) {u : HaarFun ι} (hu : u ∈ degreeHaar ι k) :
    T u ∈ S := by
  have h1 : degreeHaar ι k ≤ S.comap T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    exact h p q
  exact h1 hu

/-- Orthogonality to `degreeHaar ι k` can be tested on products of entries. -/
theorem mem_orthogonal_degreeHaar {u : HaarFun ι} :
    u ∈ (degreeHaar ι k)ᗮ ↔ ∀ p q : (Fin k → ι) × (Fin k → ι), ⟪entryF p q, u⟫_ℂ = 0 := by
  constructor
  · intro h p q
    exact (Submodule.mem_orthogonal _ _).1 h _ (entryF_mem p q)
  · intro h
    refine (Submodule.mem_orthogonal _ _).2 fun v hv => ?_
    refine Submodule.span_induction (p := fun v _ => ⟪v, u⟫_ℂ = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨p, q⟩, rfl⟩
      exact h p q
    · exact inner_zero_left _
    · intro v w _ _ hv hw
      rw [inner_add_left, hv, hw, add_zero]
    · intro a v _ hv
      rw [inner_smul_left, hv, mul_zero]

theorem transL_mem {u : HaarFun ι} (h : UGι ι) (hu : u ∈ degreeHaar ι k) : transL h u ∈ degreeHaar ι k := by
  refine map_mem_of_entryF (transL h) (fun p q => ?_) hu
  have h1 : transL h (entryF p q) = ∑ r, entryProd p r h • entryF r q := by
    ext x
    rw [HaarFun.sum_apply]
    exact entryProd_mul p q h x
  rw [h1]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (entryF_mem _ _)

section Avg

variable (ν : Measure (UGι ι)) [IsProbabilityMeasure ν]

/-- The matrix of `R` on products of entries. -/
def avgEntry (q r : (Fin k → ι) × (Fin k → ι)) : ℂ := ∫ U, entryProd q r U ∂ν

theorem avgR_entryF (p q : (Fin k → ι) × (Fin k → ι)) :
    avgR ν (entryF p q) = ∑ r, avgEntry ν r q • entryF p r := by
  ext h
  rw [HaarFun.sum_apply, avgR_apply]
  simp only [entryF_apply, entryProd_mul, HaarFun.smul_apply, avgEntry]
  rw [integral_finsetSum _ fun r _ => (integrable_of_continuous ν (continuous_entryProd r q)).const_mul _]
  exact Finset.sum_congr rfl fun r _ => (integral_const_mul _ _).trans (mul_comm _ _)

theorem avgR_mem {u : HaarFun ι} (hu : u ∈ degreeHaar ι k) : avgR ν u ∈ degreeHaar ι k := by
  refine map_mem_of_entryF (avgR ν) (fun p q => ?_) hu
  rw [avgR_entryF]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (entryF_mem _ _)

theorem inner_entryF_avgR (p q : (Fin k → ι) × (Fin k → ι)) (u : HaarFun ι) :
    ⟪entryF p q, avgR ν u⟫_ℂ = ∑ r, avgEntry ν q r * ⟪entryF p r, u⟫_ℂ := by
  have h1 : ∀ g : UGι ι, ∫ h, star (entryF p q (h * g⁻¹)) * u h ∂haarι ι =
      ∑ r, entryProd q r g * ⟪entryF p r, u⟫_ℂ := fun g => by
    have h2 : ∀ h, star (entryF p q (h * g⁻¹)) * u h = ∑ r, entryProd q r g * (star (entryF p r h) * u h) :=
      fun h => by
        rw [entryF_apply, entryProd_mul, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [star_mul', star_entryProd_inv, entryF_apply]
        ring
    simp only [h2]
    rw [integral_finsetSum _ fun r _ => (integrable_star_mul (entryF p r) u _).const_mul _]
    exact Finset.sum_congr rfl fun r _ => integral_const_mul _ _
  rw [inner_avgR]
  simp only [h1]
  rw [integral_finsetSum _ fun r _ => (integrable_of_continuous ν (continuous_entryProd q r)).mul_const _]
  exact Finset.sum_congr rfl fun r _ => integral_mul_const _ _

theorem avgR_mem_orthogonal {u : HaarFun ι} (hu : u ∈ (degreeHaar ι k)ᗮ) : avgR ν u ∈ (degreeHaar ι k)ᗮ := by
  rw [mem_orthogonal_degreeHaar] at hu ⊢
  intro p q
  rw [inner_entryF_avgR]
  exact Finset.sum_eq_zero fun r _ => by rw [hu, mul_zero]

/-- The entries of the average of `U^{⊗k} X (U^{⊗k})ᴴ` over `ν`. -/
theorem groupTwirl_tpowRepι_apply (X : Matrix (Fin k → ι) (Fin k → ι) ℂ) (q : (Fin k → ι) × (Fin k → ι)) :
    groupTwirl ν (tpowRepι k ι) X q.1 q.2 = ∑ r, avgEntry ν q r * X r.1 r.2 := by
  have h : ∀ U : UGι ι, (tpowι k (U : Matrix ι ι ℂ) * X * (tpowι k (U : Matrix ι ι ℂ))ᴴ) q.1 q.2 =
      ∑ r, entryProd q r U * X r.1 r.2 := fun U => by
    rw [conj_tpowι_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => ?_
    simp only [entryProd]
    ring
  change ∫ U : UGι ι, (tpowι k (U : Matrix ι ι ℂ) * X * (tpowι k (U : Matrix ι ι ℂ))ᴴ) q.1 q.2 ∂ν = _
  simp only [h]
  rw [integral_finsetSum _ fun r _ => (integrable_of_continuous ν (continuous_entryProd q r)).mul_const _]
  exact Finset.sum_congr rfl fun r _ => integral_mul_const _ _

end Avg

/-! ## The norm of `R` on functions of exact degree -/

/-- The quadratic form of a symmetric operator is bounded by any upper bound of its eigenvalues. -/
theorem re_inner_le_of_eigenvalue_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {C : ℝ}
    (h : ∀ (lam : ℝ) (u : E), u ≠ 0 → T u = (lam : ℂ) • u → lam ≤ C) (u : E) :
    (⟪u, T u⟫_ℂ).re ≤ C * ‖u‖ ^ 2 := by
  let b := hT.eigenvectorBasis rfl
  have hb : ∀ i, T (b i) = (hT.eigenvalues rfl i : ℂ) • b i := fun i => hT.apply_eigenvectorBasis rfl i
  have h1 : ⟪u, T u⟫_ℂ = ((∑ i, hT.eigenvalues rfl i * ‖⟪b i, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← b.sum_inner_mul_inner u (T u), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hT (b i) u, hb, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm u (b i), Complex.ofReal_mul,
      Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  rw [h1, Complex.ofReal_re, ← b.sum_sq_norm_inner_right u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact h _ (b i) (b.orthonormal.ne_zero i) (hb i)

/-- The operator with entries `⟪entryF p (K, L), u⟫`. -/
def coeffMat (p : (Fin k → ι) × (Fin k → ι)) (u : HaarFun ι) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun K L => ⟪entryF p (K, L), u⟫_ℂ

/-- If `u` is orthogonal to the functions of degree `t`, its coefficient operators on `t + 1` copies are traceless. -/
theorem isTraceless_coeffMat {u : HaarFun ι} (hu : u ∈ (degreeHaar ι t)ᗮ)
    (p : (Fin (t + 1) → ι) × (Fin (t + 1) → ι)) : Weingarten.IsTraceless (coeffMat p u) := by
  intro r s K L
  have h : ∑ c, entryF p (Function.update K r c, Function.update L s c) =
      (1 : Matrix ι ι ℂ) (p.1 r) (p.2 s) •
        entryF (r.removeNth p.1, s.removeNth p.2) (r.removeNth K, s.removeNth L) := by
    ext U
    rw [HaarFun.sum_apply]
    exact sum_entryProd_update p r s K L U
  change ∑ c, ⟪entryF p (Function.update K r c, Function.update L s c), u⟫_ℂ = 0
  rw [← sum_inner, h, inner_smul_left, mem_orthogonal_degreeHaar.1 hu, mul_zero]

theorem hsN_eq_sum_prod {m : Type*} [Fintype m] (X : Matrix m m ℂ) :
    StrongKDesign.hsN X = ∑ q : m × m, ‖X q.1 q.2‖ ^ 2 := by
  rw [StrongKDesign.hsN_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]

/-- **The norm of `R` on functions of exact degree.** If averaging over `ν` multiplies the squared norm of traceless
operators on `t + 1` copies by at most `C`, then `‖R u‖² ≤ C ‖u‖²` for the functions `u` of degree `t + 1` that are
orthogonal to all functions of degree `t`. -/
theorem norm_avgR_sq_le [Nonempty ι] (ν : Measure (UGι ι)) [IsProbabilityMeasure ν] {C : ℝ}
    (hC : ∀ X : Matrix (Fin (t + 1) → ι) (Fin (t + 1) → ι) ℂ, Weingarten.IsTraceless X →
      StrongKDesign.hsN (groupTwirl ν (tpowRepι (t + 1) ι) X) ≤ C * StrongKDesign.hsN X)
    {u : HaarFun ι} (hu : u ∈ degreeHaar ι (t + 1)) (hu' : u ∈ (degreeHaar ι t)ᗮ) :
    ‖avgR ν u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
  let W : Submodule ℂ (HaarFun ι) := degreeHaar ι (t + 1) ⊓ (degreeHaar ι t)ᗮ
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_inf_left _ _
  let A : W →ₗ[ℂ] W := (avgR ν).restrict fun v hv => ⟨avgR_mem ν hv.1, avgR_mem_orthogonal ν hv.2⟩
  have hA : ∀ w : W, ((A w : W) : HaarFun ι) = avgR ν (w : HaarFun ι) := fun w => rfl
  have hsym : (A.adjoint * A).IsSymmetric := A.isSymmetric_adjoint_mul_self
  have hadj : ∀ w v : W, ⟪w, (A.adjoint * A) v⟫_ℂ = ⟪A w, A v⟫_ℂ := fun w v => A.adjoint_inner_right w (A v)
  have key : ∀ (lam : ℝ) (v : W), v ≠ 0 → (A.adjoint * A) v = (lam : ℂ) • v → lam ≤ C := by
    intro lam v hv hlam
    -- some coefficient operator of `v` is nonzero
    obtain ⟨p, q, hpq⟩ : ∃ p q : (Fin (t + 1) → ι) × (Fin (t + 1) → ι), ⟪entryF p q, (v : HaarFun ι)⟫_ℂ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 := (Submodule.mem_orthogonal _ _).1 (mem_orthogonal_degreeHaar.2 hall) _ v.2.1
      exact hv (Subtype.ext (inner_self_eq_zero.1 h1))
    let X := coeffMat p (v : HaarFun ι)
    let Y := groupTwirl ν (tpowRepι (t + 1) ι) X
    have hX : ∀ r, X r.1 r.2 = ⟪entryF p r, (v : HaarFun ι)⟫_ℂ := fun r => rfl
    have hY : ∀ r, Y r.1 r.2 = ⟪entryF p r, avgR ν (v : HaarFun ι)⟫_ℂ := fun r => by
      rw [inner_entryF_avgR]
      exact groupTwirl_tpowRepι_apply ν X r
    have hXpos : 0 < StrongKDesign.hsN X := by
      rw [hsN_eq_sum_prod]
      refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨q, Finset.mem_univ _, ?_⟩
      rw [hX]
      exact pow_pos (norm_pos_iff.2 hpq) 2
    -- the function `z = ∑ X_q entryF p q` represents `X`
    let z : HaarFun ι := ∑ r, X r.1 r.2 • entryF p r
    have hz : z ∈ degreeHaar ι (t + 1) :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (entryF_mem _ _)
    have hsq : ∀ a : ℂ, (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := fun a => by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hzv : ⟪z, (v : HaarFun ι)⟫_ℂ = (StrongKDesign.hsN X : ℂ) := by
      rw [sum_inner, hsN_eq_sum_prod, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_smul_left, ← hX, hsq]
    have hRz : avgR ν z = ∑ r, Y r.1 r.2 • entryF p r := by
      simp only [z, map_sum, map_smul, avgR_entryF, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      refine Eq.trans ?_ (groupTwirl_tpowRepι_apply ν X r).symm
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    have hRzv : ⟪avgR ν z, avgR ν (v : HaarFun ι)⟫_ℂ = (StrongKDesign.hsN Y : ℂ) := by
      rw [hRz, sum_inner, hsN_eq_sum_prod, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_smul_left, ← hY, hsq]
    -- split off the part of `z` of lower degree, which does not contribute
    let z₀ := (degreeHaar ι t).starProjection z
    have hz₀ : z₀ ∈ degreeHaar ι t := Submodule.starProjection_apply_mem _ _
    let w : W := ⟨z - z₀, Submodule.sub_mem _ hz (degreeHaar_mono (Nat.le_succ t) hz₀),
      Submodule.sub_starProjection_mem_orthogonal _⟩
    have hzw : z = (w : HaarFun ι) + z₀ := (sub_add_cancel z z₀).symm
    have h1 : ⟪z, (v : HaarFun ι)⟫_ℂ = ⟪w, v⟫_ℂ := by
      rw [hzw, inner_add_left, (Submodule.mem_orthogonal _ _).1 v.2.2 _ hz₀, add_zero]
      rfl
    have h2 : ⟪avgR ν z, avgR ν (v : HaarFun ι)⟫_ℂ = ⟪A w, A v⟫_ℂ := by
      rw [hzw, map_add, inner_add_left,
        (Submodule.mem_orthogonal _ _).1 (avgR_mem_orthogonal ν v.2.2) _ (avgR_mem ν hz₀), add_zero]
      rfl
    have h3 : (StrongKDesign.hsN Y : ℂ) = ((lam * StrongKDesign.hsN X : ℝ) : ℂ) := by
      have h4 : ⟪w, (lam : ℂ) • v⟫_ℂ = lam * ⟪w, v⟫_ℂ := by
        change ⟪(w : HaarFun ι), (lam : ℂ) • (v : HaarFun ι)⟫_ℂ = lam * ⟪(w : HaarFun ι), (v : HaarFun ι)⟫_ℂ
        exact inner_smul_right _ _ _
      rw [← hRzv, h2, ← hadj, hlam, h4, ← h1, hzv, Complex.ofReal_mul]
    have h4 : StrongKDesign.hsN Y ≤ C * StrongKDesign.hsN X := hC X (isTraceless_coeffMat v.2.2 p)
    rw [Complex.ofReal_injective h3] at h4
    exact le_of_mul_le_mul_right h4 hXpos
  have h := re_inner_le_of_eigenvalue_le hsym key ⟨u, hu, hu'⟩
  rw [hadj] at h
  have h5 : ∀ w : W, (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := fun w => inner_self_eq_norm_sq (𝕜 := ℂ) w
  rw [h5] at h
  exact h

/-! ## Averages of nonnegative functions -/

theorem integral_eq_of_mem_degreeHaar_zero (ν : Measure (UGι ι)) [IsProbabilityMeasure ν] {u : HaarFun ι}
    (hu : u ∈ degreeHaar ι 0) : integralL ν u = integralL (haarι ι) u := by
  have h : (integralL ν - integralL (haarι ι)) u ∈ (⊥ : Submodule ℂ ℂ) := by
    refine map_mem_of_entryF _ (fun p q => ?_) hu
    simp [integralL_apply, entryProd, tpowι_apply]
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h
  exact h

theorem integral_eq_zero_of_mem_orthogonal [Nonempty ι] {u : HaarFun ι} (hu : u ∈ (degreeHaar ι t)ᗮ) :
    integralL (haarι ι) u = 0 := by
  have h1 : entryF (k := 0) (ι := ι) default default ∈ degreeHaar ι t :=
    degreeHaar_mono (Nat.zero_le t) (entryF_mem _ _)
  have h2 := (Submodule.mem_orthogonal _ _).1 hu _ h1
  rw [inner_def] at h2
  rw [integralL_apply]
  simpa [entryProd, tpowι_apply] using h2

/-- The contribution of one degree: if `u` has degree `t + 1`, is orthogonal to the functions of degree `t` and satisfies
`‖u‖² ≤ |∫ conj(u) f dHaar|` for a function `f` with `∫ |f| dHaar ≤ m`, then `|∫ u dν| ≤ N c m`. -/
theorem norm_integral_le_of_degree [Nonempty ι] (ν : Measure (UGι ι)) [IsProbabilityMeasure ν] {c m : ℝ} (hc0 : 0 ≤ c)
    (hC : ∀ X : Matrix (Fin (t + 1) → ι) (Fin (t + 1) → ι) ℂ, Weingarten.IsTraceless X →
      StrongKDesign.hsN (groupTwirl ν (tpowRepι (t + 1) ι) X) ≤ c ^ 2 * StrongKDesign.hsN X)
    {u f : HaarFun ι} (hu : u ∈ degreeHaar ι (t + 1)) (hu' : u ∈ (degreeHaar ι t)ᗮ)
    (huf : ‖u‖ ^ 2 ≤ ‖⟪u, f⟫_ℂ‖) (hf : ∫ x, ‖f x‖ ∂haarι ι ≤ m) :
    ‖integralL ν u‖ ≤ Module.finrank ℂ (degreeFun ι (t + 1)) * c * m := by
  set N : ℝ := (Module.finrank ℂ (degreeFun ι (t + 1)) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := (integral_nonneg fun _ => norm_nonneg _).trans hf
  have hval : ∀ v ∈ degreeHaar ι (t + 1), ∀ x, ‖v x‖ ≤ Real.sqrt N * ‖v‖ := fun v hv x => by
    have h := norm_apply_sq_le (degreeHaar ι (t + 1)) (fun _ _ hw => transL_mem _ hw) hv x
    rw [finrank_degreeHaar] at h
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt hN0]
    exact h
  -- `‖u‖ ≤ √N m`
  have h1 : ‖⟪u, f⟫_ℂ‖ ≤ Real.sqrt N * ‖u‖ * m := by
    rw [inner_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x, ‖star (u x) * f x‖ ∂haarι ι ≤ ∫ x, Real.sqrt N * ‖u‖ * ‖f x‖ ∂haarι ι := by
          refine integral_mono (integrable_star_mul u f _).norm ((f.integrable _).norm.const_mul _) fun x => ?_
          simp only [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_right (hval u hu x) (norm_nonneg _)
      _ = Real.sqrt N * ‖u‖ * ∫ x, ‖f x‖ ∂haarι ι := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have h2 : ‖u‖ ≤ Real.sqrt N * m := by
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg (Real.sqrt_nonneg _) hm0
    · refine le_of_mul_le_mul_right ?_ h0
      calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq _).symm
        _ ≤ Real.sqrt N * ‖u‖ * m := huf.trans h1
        _ = Real.sqrt N * m * ‖u‖ := by ring
  have h3 : ‖avgR ν u‖ ≤ c * ‖u‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hc0 (norm_nonneg _))
    rw [mul_pow]
    exact norm_avgR_sq_le ν hC hu hu'
  have h4 : integralL ν u = avgR ν u 1 := by
    rw [integralL_apply, avgR_apply]
    simp only [one_mul]
  calc ‖integralL ν u‖ = ‖avgR ν u 1‖ := by rw [h4]
    _ ≤ Real.sqrt N * ‖avgR ν u‖ := hval _ (avgR_mem ν hu) 1
    _ ≤ Real.sqrt N * (c * (Real.sqrt N * m)) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h2 hc0)) (Real.sqrt_nonneg _)
    _ = Real.sqrt N ^ 2 * c * m := by ring
    _ = N * c * m := by rw [Real.sq_sqrt hN0]

/-- **Relative error from the norms on traceless operators.** Let `ν` be a probability measure on `U(ι)` such that for
`1 ≤ j ≤ k` the average of `U^{⊗j} X (U^{⊗j})ᴴ` over `ν` has Hilbert–Schmidt norm at most `c j ‖X‖` for every traceless `X`.
Then for every nonnegative linear combination `F` of products of `k` matrix entries and `k` conjugated matrix entries,
`|∫ F dν - ∫ F dHaar| ≤ (∑_{j=1}^k N_j c_j) ∫ F dHaar` with `N_j = dim (degreeFun ι j)`. -/
theorem abs_integral_sub_haar_le [Nonempty ι] (ν : Measure (UGι ι)) [IsProbabilityMeasure ν] (c : ℕ → ℝ)
    (hc0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ c j)
    (hc : ∀ j, 1 ≤ j → j ≤ k → ∀ X : Matrix (Fin j → ι) (Fin j → ι) ℂ, Weingarten.IsTraceless X →
      StrongKDesign.hsN (groupTwirl ν (tpowRepι j ι) X) ≤ c j ^ 2 * StrongKDesign.hsN X)
    (F : UGι ι → ℝ) (hF0 : ∀ U, 0 ≤ F U) (hF : (fun U => (F U : ℂ)) ∈ degreeFun ι k) :
    |∫ U, F U ∂ν - ∫ U, F U ∂haarι ι| ≤
      (∑ j ∈ Finset.Icc 1 k, (Module.finrank ℂ (degreeFun ι j) : ℝ) * c j) * ∫ U, F U ∂haarι ι := by
  rw [← map_degreeHaar] at hF
  obtain ⟨f, hf, hfF⟩ := hF
  have hfF' : ∀ U, f U = (F U : ℂ) := fun U => congrFun hfF U
  have hint : ∀ μ : Measure (UGι ι), [IsProbabilityMeasure μ] → integralL μ f = ((∫ U, F U ∂μ : ℝ) : ℂ) :=
    fun μ _ => by
      rw [integralL_apply]
      simp only [hfF']
      exact integral_complex_ofReal
  have hfm : ∫ x, ‖f x‖ ∂haarι ι ≤ ∫ U, F U ∂haarι ι := by
    simp only [hfF', Complex.norm_real, Real.norm_of_nonneg (hF0 _)]
    exact le_rfl
  -- the component `u j` of degree `j + 1`
  let P : ℕ → HaarFun ι := fun j => (degreeHaar ι j).starProjection f
  let u : ℕ → HaarFun ι := fun j => P (j + 1) - P j
  have hPmem : ∀ j, P j ∈ degreeHaar ι j := fun j => Submodule.starProjection_apply_mem _ _
  have hPorth : ∀ j, f - P j ∈ (degreeHaar ι j)ᗮ := fun j => Submodule.sub_starProjection_mem_orthogonal _
  have hu : ∀ j, u j ∈ degreeHaar ι (j + 1) := fun j =>
    Submodule.sub_mem _ (hPmem _) (degreeHaar_mono (Nat.le_succ j) (hPmem j))
  have hu' : ∀ j, u j ∈ (degreeHaar ι j)ᗮ := fun j => by
    have h : u j = (f - P j) - (f - P (j + 1)) := by
      simp only [u]
      abel
    rw [h]
    exact Submodule.sub_mem _ (hPorth j)
      (Submodule.orthogonal_le (degreeHaar_mono (Nat.le_succ j)) (hPorth (j + 1)))
  have huf : ∀ j, ‖u j‖ ^ 2 ≤ ‖⟪u j, f⟫_ℂ‖ := fun j => by
    have h1 : f = (f - P (j + 1)) + u j + P j := by
      simp only [u]
      abel
    have h2 : ⟪u j, f - P (j + 1)⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 (hPorth (j + 1)) _ (hu j)
    have h3 : ⟪u j, P j⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).1 (hu' j) _ (hPmem j)
    have h4 : ⟪u j, f⟫_ℂ = ⟪u j, u j⟫_ℂ := by
      conv_lhs => rw [h1]
      rw [inner_add_right, inner_add_right, h2, h3, zero_add, add_zero]
    rw [h4, inner_self_eq_norm_sq_to_K]
    simp
  have hsum : f = P 0 + ∑ j ∈ Finset.range k, u j := by
    have h1 : P k = f := Submodule.starProjection_eq_self_iff.2 hf
    rw [Finset.sum_range_sub P k, h1, add_sub_cancel]
  have hdiff : integralL ν f - integralL (haarι ι) f = ∑ j ∈ Finset.range k, integralL ν (u j) := by
    conv_lhs => rw [hsum]
    rw [map_add, map_add, map_sum, map_sum, integral_eq_of_mem_degreeHaar_zero ν (hPmem 0),
      Finset.sum_eq_zero fun j _ => integral_eq_zero_of_mem_orthogonal (hu' j)]
    ring
  have hnorm : |∫ U, F U ∂ν - ∫ U, F U ∂haarι ι| = ‖integralL ν f - integralL (haarι ι) f‖ := by
    rw [hint, hint, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hdiff, Finset.sum_mul]
  have hIcc : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 k, g j = ∑ j ∈ Finset.range k, g (j + 1) := fun g => by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 k 1]
    rfl
  rw [hIcc]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjk : j + 1 ≤ k := Finset.mem_range.1 hj
  exact norm_integral_le_of_degree ν (hc0 _ (Nat.le_add_left 1 j) hjk) (hc _ (Nat.le_add_left 1 j) hjk) (hu j)
    (hu' j) (huf j) hfm

/-- `abs_integral_sub_haar_le` with the bound `N_j ≤ D^(4 j)`, `D = card ι`. -/
theorem abs_integral_sub_haar_le_pow [Nonempty ι] (ν : Measure (UGι ι)) [IsProbabilityMeasure ν] (c : ℕ → ℝ)
    (hc0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ c j)
    (hc : ∀ j, 1 ≤ j → j ≤ k → ∀ X : Matrix (Fin j → ι) (Fin j → ι) ℂ, Weingarten.IsTraceless X →
      StrongKDesign.hsN (groupTwirl ν (tpowRepι j ι) X) ≤ c j ^ 2 * StrongKDesign.hsN X)
    (F : UGι ι → ℝ) (hF0 : ∀ U, 0 ≤ F U) (hF : (fun U => (F U : ℂ)) ∈ degreeFun ι k) :
    |∫ U, F U ∂ν - ∫ U, F U ∂haarι ι| ≤
      (∑ j ∈ Finset.Icc 1 k, (Fintype.card ι : ℝ) ^ (4 * j) * c j) * ∫ U, F U ∂haarι ι := by
  refine (abs_integral_sub_haar_le ν c hc0 hc F hF0 hF).trans
    (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j hj => ?_) (integral_nonneg hF0))
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  refine mul_le_mul_of_nonneg_right ?_ (hc0 j h1 h2)
  exact_mod_cast finrank_degreeFun_le_pow (ι := ι) (k := j)

/-- `abs_integral_sub_haar_le` for `F = |ℓ|²`, where `ℓ` is a linear combination of products of `p` matrix entries and
`p'` conjugated matrix entries with `p + p' = k`. -/
theorem abs_integral_normSq_sub_haar_le [Nonempty ι] (ν : Measure (UGι ι)) [IsProbabilityMeasure ν] (c : ℕ → ℝ)
    (hc0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ c j)
    (hc : ∀ j, 1 ≤ j → j ≤ k → ∀ X : Matrix (Fin j → ι) (Fin j → ι) ℂ, Weingarten.IsTraceless X →
      StrongKDesign.hsN (groupTwirl ν (tpowRepι j ι) X) ≤ c j ^ 2 * StrongKDesign.hsN X)
    {σ : Type*} [Fintype σ] {p p' : ℕ} (hk : p + p' = k) (w : σ → ℂ) (x y : σ → Fin p → ι) (x' y' : σ → Fin p' → ι)
    {ell : UGι ι → ℂ} (hell : ∀ U : UGι ι, ell U = ∑ s, w s * ((∏ i, (U : Matrix ι ι ℂ) (x s i) (y s i)) *
      ∏ j, star ((U : Matrix ι ι ℂ) (x' s j) (y' s j)))) :
    |∫ U, Complex.normSq (ell U) ∂ν - ∫ U, Complex.normSq (ell U) ∂haarι ι| ≤
      (∑ j ∈ Finset.Icc 1 k, (Module.finrank ℂ (degreeFun ι j) : ℝ) * c j) *
        ∫ U, Complex.normSq (ell U) ∂haarι ι := by
  refine abs_integral_sub_haar_le ν c hc0 hc (fun U => Complex.normSq (ell U)) (fun U => Complex.normSq_nonneg _) ?_
  simp only [hell]
  exact normSq_sum_mem_degreeFun hk w x y x' y'

end Rqc

end
