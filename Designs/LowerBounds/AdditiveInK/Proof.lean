import Designs.Graphs.EdgeWeight
import Designs.KCopies.HilbertSchmidt.TraceMoments
import Designs.LowerBounds.AdditiveInK.Statement
import Designs.Model.Compose
import Designs.Model.RandomSchedule
import Designs.Model.Sanity
import Designs.Operational.Graph
import Designs.TwoCopies.VoterReduction.MixedUnitary
import Results.LowerBounds.GateCount

/-!
# Lower bounds in the order `k`, for fixed and random schedules: proofs

Statements in `Statement.lean`.

## Proof

The test is the sector `(k, 0)` with a reference of the size of the register `PReg`: the input is the maximally
entangled state, so the output for the unitary `U` is the pure state of `phi U = vec(U^{⊗k}) / √N`, `N = q^{nk}`.

* `parRep_embedGate`: `(embedGate e u)^{⊗k}` is a combination, with coefficients the degree-`k` monomials in the
  entries of `u`, of `orderRank q k` fixed matrices `gateCoef k e s`. Hence the vectors `phi (circuit S g)` lie in
  `outSpan k S`, the span of the images of the at most `orderRank q k ^ L` products in `words` (`parRep_list_mem`).
* For a random schedule with values in the finite set `𝒮` they lie in `setSpan k 𝒮`, the span over all `S ∈ 𝒮`.
* The test accepts on the projector onto that span. The circuit is accepted with probability `1`; Haar with
  probability at most `√(rank) · √(∫∫ |⟨phi V, phi U⟩|²)`, and `⟨phi V, phi U⟩ = (tr (V† U))^k / N`, so
  `integral_norm_trace_pow_le` bounds the double integral by `k! / N²`.

## Main results

* `rankBound_of_weakErrLe`, `gateLower_of_weakErrLe`: any random schedule, from the error against parallel queries.
* `depthLower_of_weakErrLe`, `iidLower_of_weakErrLe`, `graphLower_of_weakErrLe`, `matchingLower_of_weakErrLe`: the
  same for special schedules.
* `orderRankBound`, `orderGateLower`: any random schedule that is a weak `k`-design.
* `orderDepthLower`, `orderIidLower`, `orderGraphLower`, `orderMatchingLower`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder InnerProductSpace

noncomputable section

namespace StrongKDesign.OrderLower

open StrongDesign

variable {n q k : ℕ}

/-! ## The span of the `k`-th tensor powers of a circuit -/

/-- Indices of one tensor factor of a two-site gate. -/
abbrev GIdx (q : ℕ) := (Fin q × Fin q) × (Fin q × Fin q)

/-- The multiset of values of a function on `Fin k`. -/
def symOf (a : Fin k → GIdx q) : Sym (GIdx q) k := ⟨Finset.univ.val.map a, by simp⟩

/-- The coefficient matrix of the monomial `s` in `(embedGate e u)^{⊗k}`. -/
def gateCoef (k : ℕ) (e : Edge n) (s : Sym (GIdx q) k) : Matrix (PReg n q k 0) (PReg n q k 0) ℂ :=
  Matrix.of fun x y =>
    if (∀ i, ∀ j, j ≠ e.1.1 → j ≠ e.1.2 → x.1 i j = y.1 i j) ∧
        symOf (fun i => ((x.1 i e.1.1, x.1 i e.1.2), (y.1 i e.1.1, y.1 i e.1.2))) = s then 1 else 0

theorem parRep_embedGate (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    parRep k 0 (embedGate e u)
      = ∑ s : Sym (GIdx q) k, ((s : Multiset (GIdx q)).map fun b => u b.1 b.2).prod • gateCoef k e s := by
  ext x y
  set a : Fin k → GIdx q := fun i => ((x.1 i e.1.1, x.1 i e.1.2), (y.1 i e.1.1, y.1 i e.1.2)) with ha
  have hrhs : (∑ s : Sym (GIdx q) k, ((s : Multiset (GIdx q)).map fun b => u b.1 b.2).prod • gateCoef k e s) x y
      = if (∀ i, ∀ j, j ≠ e.1.1 → j ≠ e.1.2 → x.1 i j = y.1 i j)
        then (((symOf a : Sym (GIdx q) k) : Multiset (GIdx q)).map fun b => u b.1 b.2).prod else 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, gateCoef, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_and, ← ha]
    split_ifs with h
    · rw [Finset.sum_ite_eq]
      simp
    · simp
  rw [hrhs]
  simp only [parRep, Matrix.of_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one, embedGate]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun i _ => ite_eq_left (h i)]
    change _ = ((Finset.univ.val.map a).map fun b => u b.1 b.2).prod
    rw [Multiset.map_map]
    rfl
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

open Classical in
/-- All products of coefficient matrices along a list of edges (the list is in firing order). -/
def words (k : ℕ) : List (Edge n) → Finset (Matrix (PReg n q k 0) (PReg n q k 0) ℂ)
  | [] => {1}
  | e :: es => (words k es ×ˢ (Finset.univ : Finset (Sym (GIdx q) k))).image fun p => p.1 * gateCoef k e p.2

theorem card_words (es : List (Edge n)) : (words (q := q) k es).card ≤ orderRank q k ^ es.length := by
  classical
  induction es with
  | nil => simp [words]
  | cons e es ih =>
    have hs : Fintype.card (Sym (GIdx q) k) = orderRank q k := by
      have h4 : q * q * (q * q) = q ^ 4 := by ring
      rw [Sym.card_sym_eq_multichoose, orderRank]
      simp only [Fintype.card_prod, Fintype.card_fin, h4]
    rw [words]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, hs, List.length_cons, pow_succ]
    exact Nat.mul_le_mul_right _ ih

theorem parRep_list_mem (l : List (Edge n × Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) :
    parRep k 0 (l.map fun p => embedGate p.1 p.2).reverse.prod
      ∈ Submodule.span ℂ (words (q := q) k (l.map Prod.fst) : Set (Matrix (PReg n q k 0) (PReg n q k 0) ℂ)) := by
  classical
  induction l with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, parRep_one, words]
    exact Submodule.subset_span (by simp)
  | cons p l ih =>
    have hg : parRep k 0 (embedGate p.1 p.2)
        ∈ Submodule.span ℂ (Set.range (gateCoef (n := n) (q := q) k p.1)) := by
      rw [parRep_embedGate]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    rw [List.map_cons (f := fun p : Edge n × Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ => embedGate p.1 p.2),
      List.reverse_cons, List.prod_append, List.prod_singleton, parRep_mul]
    have h := Submodule.mul_mem_mul ih hg
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨a, ha, _, ⟨s, rfl⟩, rfl⟩
    rw [List.map_cons, words, Finset.coe_image]
    exact ⟨(a, s), Finset.mem_product.mpr ⟨ha, Finset.mem_univ s⟩, rfl⟩

/-! ## The maximally entangled test -/

/-- The amplitude `1/√N` of the maximally entangled state on `PReg × PReg`. -/
def amp (n q k : ℕ) : ℂ := ((√(Fintype.card (PReg n q k 0) : ℝ))⁻¹ : ℝ)

/-- A matrix on `PReg`, read as a vector on `PReg × PReg` and multiplied by `1/√N`. -/
def vecL (n q k : ℕ) : Matrix (PReg n q k 0) (PReg n q k 0) ℂ →ₗ[ℂ]
    EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0) where
  toFun M := WithLp.toLp 2 fun z => amp n q k * M z.1 z.2
  map_add' A B := by
    ext z
    simp [mul_add]
  map_smul' c A := by
    ext z
    simp [mul_left_comm]

/-- The output vector `vec(U^{⊗k}) / √N`. -/
def phi (k : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) : EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0) :=
  vecL n q k (parRep k 0 U)

/-- The maximally entangled state vector. -/
def psi (n q k : ℕ) : PReg n q k 0 × PReg n q k 0 → ℂ := fun z => if z.1 = z.2 then amp n q k else 0

theorem card_PReg : Fintype.card (PReg n q k 0) = (q ^ n) ^ k := by
  simp [PReg]

theorem card_PReg_pos (hq : 1 ≤ q) : 0 < Fintype.card (PReg n q k 0) := by
  rw [card_PReg]
  exact pow_pos (pow_pos hq _) _

theorem star_amp : star (amp n q k) = amp n q k := Complex.conj_ofReal _

theorem card_mul_amp_sq (hq : 1 ≤ q) :
    (Fintype.card (PReg n q k 0) : ℂ) * (amp n q k * amp n q k) = 1 := by
  have h : (0 : ℝ) < (Fintype.card (PReg n q k 0) : ℝ) := by exact_mod_cast card_PReg_pos hq
  rw [amp, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h.le, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact mul_inv_cancel₀ (by exact_mod_cast h.ne')

theorem trace_parRep (U : Matrix (Reg n q) (Reg n q) ℂ) : (parRep k 0 U).trace = U.trace ^ k := by
  simp only [Matrix.trace, Matrix.diag_apply, parRep, Matrix.of_apply, Finset.univ_eq_empty, Finset.prod_empty,
    mul_one]
  rw [Fintype.sum_prod_type, Fintype.sum_pow]
  simp

/-- `⟨phi V, phi U⟩ = (tr (V† U))^k / N`. -/
theorem inner_phi (U V : Matrix (Reg n q) (Reg n q) ℂ) :
    ⟪phi k V, phi k U⟫_ℂ = amp n q k * amp n q k * (Vᴴ * U).trace ^ k := by
  rw [← trace_parRep, parRep_mul, parRep_conjTranspose, PiLp.inner_apply, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [phi, vecL, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, show (starRingEnd ℂ) (amp n q k) = amp n q k from star_amp]
  simp only [starRingEnd_apply]
  ring

theorem norm_phi (hq : 1 ≤ q) {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitaryGroup (Reg n q) ℂ) :
    ‖phi k U‖ ^ 2 = 1 := by
  have h : ⟪phi k U, phi k U⟫_ℂ = 1 := by
    have htr : ((1 : Matrix (Reg n q) (Reg n q) ℂ).trace) ^ k = (Fintype.card (PReg n q k 0) : ℂ) := by
      rw [Matrix.trace_one, card_PReg]
      simp
    rw [inner_phi, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hU, htr, mul_comm]
    exact card_mul_amp_sq hq
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow, Complex.ofReal_one]; exact h)

/-- The output state of the maximally entangled input is the pure state of `phi U`. -/
theorem output_eq (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (parRep k 0 U ⊗ₖ (1 : Matrix (PReg n q k 0) (PReg n q k 0) ℂ)) * vecMulVec (psi n q k) (star (psi n q k))
        * (parRep k 0 U ⊗ₖ (1 : Matrix (PReg n q k 0) (PReg n q k 0) ℂ))ᴴ
      = vecMulVec (phi k U).ofLp (star (phi k U).ofLp) := by
  have h : (parRep k 0 U ⊗ₖ (1 : Matrix (PReg n q k 0) (PReg n q k 0) ℂ)) *ᵥ psi n q k = (phi k U).ofLp := by
    funext z
    change ∑ p, (parRep k 0 U ⊗ₖ (1 : Matrix (PReg n q k 0) (PReg n q k 0) ℂ)) z p * psi n q k p
      = amp n q k * parRep k 0 U z.1 z.2
    rw [Finset.sum_eq_single (z.2, z.2)]
    · simp [psi, mul_comm]
    · rintro ⟨x, y⟩ _ hne
      by_cases hxy : x = y
      · subst hxy
        have : z.2 ≠ x := fun h => hne (by rw [h])
        simp [this]
      · simp [psi, hxy]
    · simp
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, h]

/-! ## The projector onto a subspace -/

section Projector

variable {I : Type*} [Fintype I] [DecidableEq I] (W : Submodule ℂ (EuclideanSpace ℂ I))

/-- The matrix of the orthogonal projector onto `W`. -/
def projM : Matrix I I ℂ :=
  ∑ j, vecMulVec ((stdOrthonormalBasis ℂ W j : EuclideanSpace ℂ I)).ofLp
    (star ((stdOrthonormalBasis ℂ W j : EuclideanSpace ℂ I)).ofLp)

omit [DecidableEq I] in
theorem star_dotProduct_eq_inner (a b : EuclideanSpace ℂ I) : star a.ofLp ⬝ᵥ b.ofLp = ⟪a, b⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

omit [DecidableEq I] in
theorem projM_posSemidef : (projM W).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _

omit [DecidableEq I] in
theorem projM_conjTranspose : (projM W)ᴴ = projM W := (projM_posSemidef W).1

omit [DecidableEq I] in
theorem projM_mul_self : projM W * projM W = projM W := by
  classical
  unfold projM
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  have h : ∀ j, vecMulVec ((stdOrthonormalBasis ℂ W i : EuclideanSpace ℂ I)).ofLp
        (star ((stdOrthonormalBasis ℂ W i : EuclideanSpace ℂ I)).ofLp)
      * vecMulVec ((stdOrthonormalBasis ℂ W j : EuclideanSpace ℂ I)).ofLp
        (star ((stdOrthonormalBasis ℂ W j : EuclideanSpace ℂ I)).ofLp)
      = if i = j then vecMulVec ((stdOrthonormalBasis ℂ W i : EuclideanSpace ℂ I)).ofLp
          (star ((stdOrthonormalBasis ℂ W j : EuclideanSpace ℂ I)).ofLp) else 0 := by
    intro j
    rw [vecMulVec_mul_vecMulVec, star_dotProduct_eq_inner, ← Submodule.coe_inner,
      (stdOrthonormalBasis ℂ W).inner_eq_ite]
    split_ifs <;> simp
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem one_sub_projM_posSemidef : (1 - projM W).PosSemidef := by
  have h : (1 - projM W)ᴴ * (1 - projM W) = 1 - projM W := by
    rw [conjTranspose_sub, conjTranspose_one, projM_conjTranspose, sub_mul, mul_sub, mul_sub, projM_mul_self]
    simp
  rw [← h]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq I] in
theorem trace_projM : (projM W).trace = Module.finrank ℂ W := by
  unfold projM
  rw [trace_sum]
  have h : ∀ j, (vecMulVec ((stdOrthonormalBasis ℂ W j : EuclideanSpace ℂ I)).ofLp
      (star ((stdOrthonormalBasis ℂ W j : EuclideanSpace ℂ I)).ofLp)).trace = 1 := by
    intro j
    rw [trace_vecMulVec, dotProduct_comm, star_dotProduct_eq_inner, ← Submodule.coe_inner,
      (stdOrthonormalBasis ℂ W).inner_eq_one]
  simp [h]

omit [DecidableEq I] in
theorem sum_norm_projM : ∑ z, ∑ w, ‖projM W w z‖ ^ 2 = Module.finrank ℂ W := by
  have h : ((projM W)ᴴ * projM W).trace = ((∑ z, ∑ w, ‖projM W w z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
    push_cast
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => Complex.conj_mul' _
  rw [projM_conjTranspose, projM_mul_self, trace_projM] at h
  exact_mod_cast h.symm

/-- The acceptance probability of the projector on the pure state of `v`. -/
def accept (v : EuclideanSpace ℂ I) : ℝ := (projM W * vecMulVec v.ofLp (star v.ofLp)).trace.re

omit [DecidableEq I] in
theorem accept_of_mem {v : EuclideanSpace ℂ I} (hv : v ∈ W) : accept W v = ‖v‖ ^ 2 := by
  have h : (projM W * vecMulVec v.ofLp (star v.ofLp)).trace
      = ((∑ j, ‖⟪stdOrthonormalBasis ℂ W j, (⟨v, hv⟩ : W)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    unfold projM
    rw [Finset.sum_mul, trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, dotProduct_comm _ (star v.ofLp),
      star_dotProduct_eq_inner, star_dotProduct_eq_inner, smul_eq_mul, Submodule.coe_inner,
      ← inner_conj_symm v, Complex.mul_conj']
  rw [accept, h, Complex.ofReal_re, (stdOrthonormalBasis ℂ W).sum_sq_norm_inner_right]
  rfl

end Projector

/-! ## The Haar acceptance probability -/

theorem continuous_phi : Continuous fun U : UG (Reg n q) => phi k (U : Matrix (Reg n q) (Reg n q) ℂ) := by
  have h : Continuous fun U : UG (Reg n q) => parRep k 0 (U : Matrix (Reg n q) (Reg n q) ℂ) := by
    refine continuous_matrix fun x y => ?_
    have hc : ∀ a b : Reg n q, Continuous fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ) a b :=
      fun a b => continuous_subtype_val.matrix_elem a b
    simp only [parRep, Matrix.of_apply]
    exact (continuous_finsetProd _ fun i _ => hc _ _).mul (continuous_finsetProd _ fun i _ => (hc _ _).star)
  exact (vecL n q k).continuous_of_finiteDimensional.comp h

theorem integrable_UG {E : Type*} [NormedAddCommGroup E] {f : UG (Reg n q) → E} (hf : Continuous f) :
    Integrable f (haar (Reg n q)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The coordinate `z` of the output vector. -/
def coord (k : ℕ) (z : PReg n q k 0 × PReg n q k 0) (U : UG (Reg n q)) : ℂ :=
  (phi k (U : Matrix (Reg n q) (Reg n q) ℂ)).ofLp z

theorem continuous_coord (z : PReg n q k 0 × PReg n q k 0) : Continuous (coord (n := n) (q := q) k z) :=
  (PiLp.continuous_apply 2 _ z).comp continuous_phi

/-- The entries of the averaged output state under Haar. -/
def avgState (n q k : ℕ) (z w : PReg n q k 0 × PReg n q k 0) : ℂ :=
  ∫ U, coord k z U * star (coord k w U) ∂haar (Reg n q)

/-- The squared overlap of two output vectors. -/
def overlap (k : ℕ) (V U : UG (Reg n q)) : ℝ :=
  ‖⟪phi k (V : Matrix (Reg n q) (Reg n q) ℂ), phi k (U : Matrix (Reg n q) (Reg n q) ℂ)⟫_ℂ‖ ^ 2

/-- The integrand of `‖avgState z w‖²`. -/
def pairTerm (k : ℕ) (z w : PReg n q k 0 × PReg n q k 0) (V U : UG (Reg n q)) : ℂ :=
  (coord k z U * star (coord k w U)) * (star (coord k z V) * coord k w V)

theorem continuous_pairTerm (z w : PReg n q k 0 × PReg n q k 0) :
    Continuous fun p : UG (Reg n q) × UG (Reg n q) => pairTerm k z w p.1 p.2 := by
  have h1 : ∀ x : PReg n q k 0 × PReg n q k 0,
      Continuous fun p : UG (Reg n q) × UG (Reg n q) => coord k x p.1 :=
    fun x => (continuous_coord x).comp continuous_fst
  have h2 : ∀ x : PReg n q k 0 × PReg n q k 0,
      Continuous fun p : UG (Reg n q) × UG (Reg n q) => coord k x p.2 :=
    fun x => (continuous_coord x).comp continuous_snd
  unfold pairTerm
  exact ((h2 z).mul (h2 w).star).mul ((h1 z).star.mul (h1 w))

theorem integrable_pairTerm (z w : PReg n q k 0 × PReg n q k 0) (V : UG (Reg n q)) :
    Integrable (fun U => pairTerm k z w V U) (haar (Reg n q)) :=
  integrable_UG (Continuous.uncurry_left (f := pairTerm (n := n) (q := q) k z w) V (continuous_pairTerm z w))

theorem integrable_integral_pairTerm (z w : PReg n q k 0 × PReg n q k 0) :
    Integrable (fun V => ∫ U, pairTerm k z w V U ∂haar (Reg n q)) (haar (Reg n q)) := by
  simp only [pairTerm, integral_mul_const]
  exact integrable_UG (continuous_const.mul ((continuous_coord z).star.mul (continuous_coord w)))

theorem norm_sq_avgState (z w : PReg n q k 0 × PReg n q k 0) :
    ((‖avgState n q k z w‖ ^ 2 : ℝ) : ℂ) = ∫ V, ∫ U, pairTerm k z w V U ∂haar (Reg n q) ∂haar (Reg n q) := by
  have hconj : star (avgState n q k z w) = ∫ V, star (coord k z V) * coord k w V ∂haar (Reg n q) := by
    unfold avgState
    refine (integral_conj (𝕜 := ℂ)).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun V => ?_))
    simp only [starRingEnd_apply, star_mul', star_star]
  rw [Complex.ofReal_pow, ← Complex.mul_conj', starRingEnd_apply, hconj, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [pairTerm, integral_mul_const]
  rfl

theorem sum_pairTerm (V U : UG (Reg n q)) :
    ∑ z, ∑ w, pairTerm k z w V U = ((overlap k V U : ℝ) : ℂ) := by
  rw [overlap, Complex.ofReal_pow, ← Complex.mul_conj', PiLp.inner_apply, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [pairTerm, coord, RCLike.inner_apply, map_mul,
    starRingEnd_apply, star_star]
  ring

theorem sum_integral_pairTerm (V : UG (Reg n q)) :
    ∑ z, ∑ w, ∫ U, pairTerm k z w V U ∂haar (Reg n q)
      = ((∫ U, overlap k V U ∂haar (Reg n q) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  simp only [← sum_pairTerm]
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun w _ => integrable_pairTerm z w V]
  exact Finset.sum_congr rfl fun z _ => (integral_finsetSum _ fun w _ => integrable_pairTerm z w V).symm

theorem sum_norm_avgState_eq :
    ((∑ z, ∑ w, ‖avgState n q k z w‖ ^ 2 : ℝ) : ℂ)
      = ∫ V, ((∫ U, overlap k V U ∂haar (Reg n q) : ℝ) : ℂ) ∂haar (Reg n q) := by
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_sum, norm_sq_avgState, ← sum_integral_pairTerm]
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun w _ => integrable_integral_pairTerm z w]
  exact Finset.sum_congr rfl fun z _ =>
    (integral_finsetSum _ fun w _ => integrable_integral_pairTerm z w).symm

theorem overlap_eq (hq : 1 ≤ q) (V U : UG (Reg n q)) :
    overlap k V U = ((Fintype.card (PReg n q k 0) : ℝ)⁻¹) ^ 2
      * ‖((star V * U : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ).trace‖ ^ (2 * k) := by
  have hNpos : (0 : ℝ) < (Fintype.card (PReg n q k 0) : ℝ) := by exact_mod_cast card_PReg_pos hq
  have hamp : ‖amp n q k * amp n q k‖ = (Fintype.card (PReg n q k 0) : ℝ)⁻¹ := by
    rw [amp, ← Complex.ofReal_mul, Complex.norm_real, ← mul_inv, Real.mul_self_sqrt hNpos.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
  rw [overlap, inner_phi, norm_mul, hamp, norm_pow, mul_pow, ← pow_mul, mul_comm k 2]
  rfl

instance instIsProbabilityHaarReg : IsProbabilityMeasure (haar (Reg n q)) := by
  unfold haar
  exact ⟨Measure.haarMeasure_self⟩

instance instIsMulLeftInvariantHaarReg : (haar (Reg n q)).IsMulLeftInvariant := by
  unfold haar
  infer_instance

theorem integral_overlap (hq : 1 ≤ q) (V : UG (Reg n q)) :
    ∫ U, overlap k V U ∂haar (Reg n q) = ((Fintype.card (PReg n q k 0) : ℝ)⁻¹) ^ 2
      * ∫ W, ‖(W : Matrix (Reg n q) (Reg n q) ℂ).trace‖ ^ (2 * k) ∂haar (Reg n q) := by
  simp only [overlap_eq hq]
  rw [integral_const_mul]
  congr 1
  exact integral_mul_left_eq_self (μ := haar (Reg n q))
    (fun W : UG (Reg n q) => ‖(W : Matrix (Reg n q) (Reg n q) ℂ).trace‖ ^ (2 * k)) (star V)

/-- The purity of the averaged output state. -/
theorem sum_norm_avgState_le (hq : 1 ≤ q) :
    ∑ z, ∑ w, ‖avgState n q k z w‖ ^ 2 ≤ (k.factorial : ℝ) / (Fintype.card (PReg n q k 0) : ℝ) ^ 2 := by
  have heq : ∑ z, ∑ w, ‖avgState n q k z w‖ ^ 2
      = ((Fintype.card (PReg n q k 0) : ℝ)⁻¹) ^ 2
        * ∫ W, ‖(W : Matrix (Reg n q) (Reg n q) ℂ).trace‖ ^ (2 * k) ∂haar (Reg n q) := by
    apply Complex.ofReal_injective
    rw [sum_norm_avgState_eq]
    simp only [integral_overlap hq, integral_const, probReal_univ, one_smul]
  rw [heq, div_eq_inv_mul, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (integral_norm_trace_pow_le _ k) (sq_nonneg _)

theorem integral_accept_le (hq : 1 ≤ q) (W : Submodule ℂ (EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0))) :
    (∫ U, accept W (phi k (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q)) ^ 2
      ≤ Module.finrank ℂ W * ((k.factorial : ℝ) / (Fintype.card (PReg n q k 0) : ℝ) ^ 2) := by
  set I := ∫ U, accept W (phi k (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) with hI
  have hint : ∀ z w : PReg n q k 0 × PReg n q k 0,
      Integrable (fun U => projM W w z * (coord k z U * star (coord k w U))) (haar (Reg n q)) := fun z w =>
    integrable_UG (continuous_const.mul ((continuous_coord z).mul (continuous_coord w).star))
  have htr : ∀ U : UG (Reg n q), (projM W * vecMulVec (phi k (U : Matrix (Reg n q) (Reg n q) ℂ)).ofLp
        (star (phi k (U : Matrix (Reg n q) (Reg n q) ℂ)).ofLp)).trace
      = ∑ w, ∑ z, projM W w z * (coord k z U * star (coord k w U)) := by
    intro U
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, coord]
  have hIc : I = (∑ w, ∑ z, projM W w z * avgState n q k z w).re := by
    have h1 : ∫ U, (∑ w, ∑ z, projM W w z * (coord k z U * star (coord k w U))) ∂haar (Reg n q)
        = ∑ w, ∑ z, projM W w z * avgState n q k z w := by
      rw [integral_finsetSum _ fun w _ => integrable_finsetSum _ fun z _ => hint z w]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_finsetSum _ fun z _ => hint z w]
      exact Finset.sum_congr rfl fun z _ => integral_const_mul _ _
    rw [← h1, hI]
    simp only [accept, htr]
    exact integral_re (integrable_finsetSum _ fun w _ => integrable_finsetSum _ fun z _ => hint z w)
  have hcs : |I| ≤ ∑ p : (PReg n q k 0 × PReg n q k 0) × (PReg n q k 0 × PReg n q k 0),
      ‖projM W p.1 p.2‖ * ‖avgState n q k p.2 p.1‖ := by
    rw [hIc, Fintype.sum_prod_type (f := fun p : (PReg n q k 0 × PReg n q k 0) × (PReg n q k 0 × PReg n q k 0) =>
      ‖projM W p.1 p.2‖ * ‖avgState n q k p.2 p.1‖)]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_))
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_mul _ _).le)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : (PReg n q k 0 × PReg n q k 0) × (PReg n q k 0 × PReg n q k 0) => ‖projM W p.1 p.2‖)
    (fun p => ‖avgState n q k p.2 p.1‖)
  have h3 : ∑ p : (PReg n q k 0 × PReg n q k 0) × (PReg n q k 0 × PReg n q k 0), ‖projM W p.1 p.2‖ ^ 2
      = Module.finrank ℂ W := by
    rw [Fintype.sum_prod_type_right, sum_norm_projM]
  have h4 : ∑ p : (PReg n q k 0 × PReg n q k 0) × (PReg n q k 0 × PReg n q k 0), ‖avgState n q k p.2 p.1‖ ^ 2
      ≤ (k.factorial : ℝ) / (Fintype.card (PReg n q k 0) : ℝ) ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    exact sum_norm_avgState_le hq
  rw [h3] at h2
  calc I ^ 2 = |I| ^ 2 := (sq_abs I).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

/-! ## The span over a set of schedules -/

/-- The span of the output vectors of the products along the schedule `S`. -/
def outSpan (k : ℕ) {L : ℕ} (S : Fin L → Edge n) :
    Submodule ℂ (EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0)) :=
  Submodule.span ℂ (vecL n q k '' (words (q := q) k (List.ofFn S) : Set (Matrix (PReg n q k 0) (PReg n q k 0) ℂ)))

/-- The span of the output vectors of the products along all schedules in `𝒮`. -/
def setSpan (k : ℕ) (𝒮 : Finset (List (Edge n))) :
    Submodule ℂ (EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0)) :=
  Submodule.span ℂ (⋃ S ∈ 𝒮, vecL n q k '' (words (q := q) k S : Set (Matrix (PReg n q k 0) (PReg n q k 0) ℂ)))

theorem orderRank_pos (hq : 1 ≤ q) (k : ℕ) : 0 < orderRank q k := by
  rw [orderRank, show q ^ 4 = q * q * (q * q) by ring,
    show q * q * (q * q) = Fintype.card (GIdx q) by simp, ← Sym.card_sym_eq_multichoose]
  exact Fintype.card_pos_iff.mpr ⟨Sym.replicate k ((⟨0, hq⟩, ⟨0, hq⟩), (⟨0, hq⟩, ⟨0, hq⟩))⟩

theorem finrank_setSpan_le (hq : 1 ≤ q) {L : ℕ} (𝒮 : Finset (List (Edge n))) (hL : ∀ S ∈ 𝒮, S.length ≤ L) :
    Module.finrank ℂ (setSpan (q := q) k 𝒮) ≤ 𝒮.card * orderRank q k ^ L := by
  classical
  have h : (⋃ S ∈ 𝒮, vecL n q k '' (words (q := q) k S : Set (Matrix (PReg n q k 0) (PReg n q k 0) ℂ)))
      = ((𝒮.biUnion fun S => (words (q := q) k S).image (vecL n q k) :
          Finset (EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0))) :
        Set (EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0))) := by
    simp only [Finset.coe_biUnion, Finset.coe_image, Finset.mem_coe]
  rw [setSpan, h]
  refine (finrank_span_finset_le_card _).trans (Finset.card_biUnion_le_card_mul _ _ _ fun S hS => ?_)
  exact Finset.card_image_le.trans ((card_words S).trans (Nat.pow_le_pow_right (orderRank_pos hq k) (hL S hS)))

theorem phi_circuit_mem {L : ℕ} (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q)) :
    phi k (circuit S g) ∈ outSpan (q := q) k S := by
  have h := parRep_list_mem (n := n) (q := q) (k := k)
    (List.ofFn fun i => (S i, (g i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))
  rw [List.map_ofFn, List.map_ofFn] at h
  have h' : parRep k 0 (circuit S g)
      ∈ Submodule.span ℂ (words (q := q) k (List.ofFn S) : Set (Matrix (PReg n q k 0) (PReg n q k 0) ℂ)) := h
  rw [outSpan, Submodule.span_image]
  exact Submodule.mem_map_of_mem h'

theorem phi_circuit_mem_setSpan {𝒮 : Finset (List (Edge n))} {S : List (Edge n)} (hS : S ∈ 𝒮)
    (g : Fin S.length → UG (Fin q × Fin q)) : phi k (circuit S.get g) ∈ setSpan (q := q) k 𝒮 := by
  have h := phi_circuit_mem (k := k) S.get g
  rw [outSpan, List.ofFn_get] at h
  exact Submodule.span_mono (Set.subset_biUnion_of_mem
    (u := fun S : List (Edge n) => vecL n q k '' (words (q := q) k S : Set (Matrix (PReg n q k 0) (PReg n q k 0) ℂ)))
    hS) h

/-- The test: maximally entangled input, projector onto `W`. -/
def rankTest (hq : 1 ≤ q) (W : Submodule ℂ (EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0))) :
    ParTest n q k 0 (PReg n q k 0) Bool where
  ρ := vecMulVec (psi n q k) (star (psi n q k))
  ρ_psd := posSemidef_vecMulVec_self_star _
  ρ_trace := by
    have h : ∀ z : PReg n q k 0 × PReg n q k 0,
        psi n q k z * star (psi n q k) z = if z.1 = z.2 then amp n q k * amp n q k else 0 := by
      intro z
      simp only [psi, Pi.star_apply]
      split_ifs
      · rw [star_amp]
      · rw [zero_mul]
    rw [trace_vecMulVec, dotProduct]
    simp only [h]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact card_mul_amp_sq hq
  M := fun b => if b then projM W else 1 - projM W
  M_psd := fun b => by
    cases b
    · exact one_sub_projM_posSemidef W
    · exact projM_posSemidef W
  M_sum := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    rw [add_sub_cancel]
    congr!

theorem parProb_rankTest_true (hq : 1 ≤ q) (W : Submodule ℂ (EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0)))
    (U : Matrix (Reg n q) (Reg n q) ℂ) : parProb (rankTest hq W) U true = accept W (phi k U) := by
  simp only [parProb, rankTest, ite_true, output_eq, accept]

theorem parProb_rankTest_false (hq : 1 ≤ q) (W : Submodule ℂ (EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0)))
    {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitaryGroup (Reg n q) ℂ) :
    parProb (rankTest hq W) U false = 1 - accept W (phi k U) := by
  have h1 : (vecMulVec (phi k U).ofLp (star (phi k U).ofLp)).trace.re = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, star_dotProduct_eq_inner, ← norm_phi (k := k) hq hU]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [parProb, rankTest, Bool.false_eq_true, ite_false, output_eq, accept]
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, h1]

theorem integrable_accept (W : Submodule ℂ (EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0))) :
    Integrable (fun U : UG (Reg n q) => accept W (phi k (U : Matrix (Reg n q) (Reg n q) ℂ))) (haar (Reg n q)) := by
  refine integrable_UG ?_
  unfold accept
  refine Complex.continuous_re.comp (Continuous.matrix_trace (continuous_const.matrix_mul ?_))
  exact ((PiLp.continuous_ofLp 2 _).comp continuous_phi).matrix_vecMulVec
    (((PiLp.continuous_ofLp 2 _).comp continuous_phi).star)

instance instIsProbabilityHaarGate : IsProbabilityMeasure (haar (Fin q × Fin q)) := by
  unfold haar
  exact ⟨Measure.haarMeasure_self⟩

instance instIsProbabilityGateMeasure (L : ℕ) : IsProbabilityMeasure (gateMeasure q L) := by
  unfold gateMeasure
  infer_instance

/-- If a random circuit is a weak design and its output vectors lie in `W`, then Haar passes the test on `W` with
probability at least `1 − ε`. -/
theorem one_sub_le_integral_accept (hq : 1 ≤ q) (X : RandomSchedule n)
    (W : Submodule ℂ (EuclideanSpace ℂ (PReg n q k 0 × PReg n q k 0)))
    (hW : ∀ ω, X.prob ω ≠ 0 → ∀ g : Fin (X.sched ω).length → UG (Fin q × Fin q),
      phi k (circuit (X.sched ω).get g) ∈ W) (ε : ℝ) (hw : WeakErrLe (randLaw q X) k ε) :
    1 - ε ≤ ∫ U, accept W (phi k (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) := by
  have hc1 : ∀ ω, X.prob ω ≠ 0 → ∀ g : Fin (X.sched ω).length → UG (Fin q × Fin q),
      accept W (phi k (circuit (X.sched ω).get g)) = 1 := fun ω hω g => by
    rw [accept_of_mem W (hW ω hω g), norm_phi hq (circuit_mem_unitary _ g)]
  have herr := hw k le_rfl (PReg n q k 0) Bool (rankTest hq W)
  have hlt : randLaw q X (fun U => parProb (rankTest hq W) U true) = 1 :=
    RandomSchedule.mean_eq_const X fun ω hω => by
      simp only [lawAvg, parProb_rankTest_true, hc1 ω hω, integral_const, probReal_univ, one_smul]
  have hlf : randLaw q X (fun U => parProb (rankTest hq W) U false) = 0 :=
    RandomSchedule.mean_eq_const X fun ω hω => by
      simp only [lawAvg, parProb_rankTest_false hq W (circuit_mem_unitary _ _), hc1 ω hω, sub_self, integral_zero]
  have hht : haarLaw (fun U => parProb (rankTest hq W) U true)
      = ∫ U, accept W (phi k (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) := by
    simp only [haarLaw, parProb_rankTest_true]
  have hhf : haarLaw (fun U => parProb (rankTest hq W) U false)
      = 1 - ∫ U, accept W (phi k (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) := by
    have h : ∀ U : UG (Reg n q), parProb (rankTest hq W) (U : Matrix (Reg n q) (Reg n q) ℂ) false
        = 1 - accept W (phi k (U : Matrix (Reg n q) (Reg n q) ℂ)) := fun U => parProb_rankTest_false hq W U.2
    simp only [haarLaw, h]
    rw [integral_sub (integrable_const _) (integrable_accept W), integral_const, probReal_univ, one_smul]
  rw [parErr, tv, Fintype.sum_bool, hlt, hlf, hht, hhf, zero_sub, abs_neg] at herr
  linarith [le_abs_self (1 - ∫ U, accept W (phi k (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q))]

/-! ## The statements for a general random schedule -/

/-- **Rank bound** from the error against parallel queries. -/
theorem rankBound_of_weakErrLe (n q L k : ℕ) (X : RandomSchedule n) (𝒮 : Finset (List (Edge n))) (ε : ℝ) (hq : 1 ≤ q)
    (hε : ε < 1) (h𝒮 : ∀ ω, X.prob ω ≠ 0 → X.sched ω ∈ 𝒮) (hL : ∀ S ∈ 𝒮, S.length ≤ L)
    (hw : WeakErrLe (randLaw q X) k ε) :
    (1 - ε) ^ 2 * (q : ℝ) ^ (2 * n * k) ≤ 𝒮.card * (orderRank q k : ℝ) ^ L * (k.factorial : ℝ) := by
  have h1 := one_sub_le_integral_accept (k := k) hq X (setSpan (q := q) k 𝒮)
    (fun ω hω g => phi_circuit_mem_setSpan (h𝒮 ω hω) g) ε hw
  have hsq := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - ε) h1 2
  have h5 := hsq.trans (integral_accept_le hq (setSpan (q := q) k 𝒮))
  have hN : (Fintype.card (PReg n q k 0) : ℝ) = (q : ℝ) ^ (n * k) := by
    rw [card_PReg, pow_mul]
    push_cast
    rfl
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpow : (q : ℝ) ^ (2 * n * k) = ((q : ℝ) ^ (n * k)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  rw [hN] at h5
  rw [hpow, ← le_div_iff₀ (by positivity), mul_div_assoc]
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast finrank_setSpan_le (k := k) hq 𝒮 hL

/-- **Rank bound.** -/
theorem orderRankBound : OrderRankBound := fun n q L k X 𝒮 ε hq hε h𝒮 hL hw =>
  rankBound_of_weakErrLe n q L k X 𝒮 ε hq hε h𝒮 hL (ApproxDesign.weakErrLe_randLaw_of_isWeakDesign hq hw)

/-- A multiset of size `k` on `m + 1` letters is given by `m` multiplicities, each at most `k`. -/
theorem multichoose_le_pow (m k : ℕ) : (m + 1).multichoose k ≤ (k + 1) ^ m := by
  have h : Fintype.card (Sym (Fin (m + 1)) k) ≤ Fintype.card (Fin m → Fin (k + 1)) := by
    refine Fintype.card_le_of_injective (fun s i => ⟨(s : Multiset (Fin (m + 1))).count i.castSucc,
      Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans_eq s.2)⟩) fun s t hst => ?_
    have hc : ∀ i : Fin m, (s : Multiset (Fin (m + 1))).count i.castSucc
        = (t : Multiset (Fin (m + 1))).count i.castSucc := fun i => congrArg Fin.val (congrFun hst i)
    have hsum : ∀ u : Sym (Fin (m + 1)) k, ∑ a, (u : Multiset (Fin (m + 1))).count a = k := fun u =>
      (Multiset.sum_count_eq_card fun a _ => Finset.mem_univ a).trans u.2
    have hlast : (s : Multiset (Fin (m + 1))).count (Fin.last m)
        = (t : Multiset (Fin (m + 1))).count (Fin.last m) := by
      have hs := hsum s
      have ht := hsum t
      rw [Fin.sum_univ_castSucc] at hs ht
      simp only [hc] at hs
      omega
    refine Sym.coe_injective (Multiset.ext.mpr fun a => ?_)
    induction a using Fin.lastCases with
    | last => exact hlast
    | cast i => exact hc i
  rw [Sym.card_sym_eq_multichoose] at h
  simpa using h

/-- **Number of gates needed** from the error against parallel queries. -/
theorem gateLower_of_weakErrLe (n q L k : ℕ) (X : RandomSchedule n) (𝒮 : Finset (List (Edge n))) (ε : ℝ) (hq : 1 ≤ q)
    (hk : k ≤ q ^ n) (hε : ε < 1) (h𝒮 : ∀ ω, X.prob ω ≠ 0 → X.sched ω ∈ 𝒮) (hL : ∀ S ∈ 𝒮, S.length ≤ L)
    (hw : WeakErrLe (randLaw q X) k ε) :
    (n : ℝ) * k * Real.log q + 2 * Real.log (1 - ε)
      ≤ L * ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) + Real.log 𝒮.card := by
  have h := rankBound_of_weakErrLe n q L k X 𝒮 ε hq hε h𝒮 hL hw
  have hN : (0 : ℝ) < 𝒮.card := by
    obtain ⟨ω, hω⟩ := RandomSchedule.exists_prob_ne_zero X
    exact_mod_cast Finset.card_pos.mpr ⟨_, h𝒮 ω hω⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ hq
  have hr : orderRank q k ≤ (k + 1) ^ (q ^ 4 - 1) := by
    have := multichoose_le_pow (q ^ 4 - 1) k
    rwa [Nat.sub_add_cancel hq4] at this
  have hfac : (k.factorial : ℝ) ≤ (q : ℝ) ^ (n * k) := by
    have : k.factorial ≤ q ^ (n * k) := by
      rw [pow_mul]
      exact (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk k)
    exact_mod_cast this
  have hR : (orderRank q k : ℝ) ≤ ((k : ℝ) + 1) ^ (q ^ 4 - 1) := by exact_mod_cast hr
  have h2 : (1 - ε) ^ 2 * (q : ℝ) ^ (2 * n * k)
      ≤ 𝒮.card * (((k : ℝ) + 1) ^ (q ^ 4 - 1)) ^ L * (q : ℝ) ^ (n * k) :=
    h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR L) hN.le) hfac
      (Nat.cast_nonneg _) (by positivity))
  have h3 := Real.log_le_log (mul_pos (pow_pos h1ε 2) (pow_pos hq0 _)) h2
  rw [Real.log_mul (pow_ne_zero _ h1ε.ne') (pow_ne_zero _ hq0.ne'),
    Real.log_mul (mul_ne_zero hN.ne' (pow_ne_zero _ (pow_ne_zero _ (by positivity)))) (pow_ne_zero _ hq0.ne'),
    Real.log_mul hN.ne' (pow_ne_zero _ (pow_ne_zero _ (by positivity)))] at h3
  simp only [Real.log_pow] at h3
  rw [Nat.cast_sub hq4] at h3
  push_cast at h3
  linarith

/-- **Number of gates needed.** -/
theorem orderGateLower : OrderGateLower := fun n q L k X 𝒮 ε hq hk hε h𝒮 hL hw =>
  gateLower_of_weakErrLe n q L k X 𝒮 ε hq hk hε h𝒮 hL (ApproxDesign.weakErrLe_randLaw_of_isWeakDesign hq hw)

/-! ## Fixed layered schedules -/

/-- Pairwise disjoint gates are at most `n / 2` in number. -/
theorem two_mul_length_le {M : List (Edge n)} (hM : M.Pairwise GateDisjoint) : 2 * M.length ≤ n := by
  have hnd : (M.flatMap fun e => [e.1.1, e.1.2]).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun e _ => by simpa using e.2, hM.imp fun {e f} h => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Function.onFun, List.disjoint_cons_left, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.disjoint_nil_left, and_true]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  have hlen : (M.flatMap fun e => [e.1.1, e.1.2]).length = 2 * M.length := by
    clear hM hnd
    induction M with
    | nil => rfl
    | cons e M ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  rw [← hlen]
  simpa using hnd.length_le_card

theorem two_mul_card_le_of_isLayered {L t : ℕ} {S : Fin L → Edge n} (hS : IsLayered S t) : 2 * L ≤ t * n := by
  obtain ⟨layers, hlen, hdisj, hflat⟩ := hS
  have h : ∀ l : List (List (Edge n)), (∀ M ∈ l, M.Pairwise GateDisjoint) → 2 * l.flatten.length ≤ l.length * n := by
    intro l
    induction l with
    | nil => simp
    | cons M l ih =>
      intro hl
      have h1 := two_mul_length_le (hl M List.mem_cons_self)
      have h2 := ih fun M' hM' => hl M' (List.mem_cons_of_mem _ hM')
      rw [List.flatten_cons, List.length_append, List.length_cons, add_mul, one_mul]
      omega
  have := h layers hdisj
  rwa [← hflat, List.length_ofFn, hlen] at this

/-- **Depth needed**, `Ω(k / log(2k))`, from the error against parallel queries. -/
theorem depthLower_of_weakErrLe (n q L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ) (hq : 2 ≤ q) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ q ^ n) (hS : IsLayered S t) (hε : ε < 1) (hsmall : 1 ≤ (1 - ε) ^ 4 * (q : ℝ) ^ (n * k))
    (hw : WeakErrLe (lawAvg (q := q) S) k ε) :
    (k : ℝ) * Real.log q / (((q : ℝ) ^ 4 - 1) * Real.log (2 * k)) ≤ t := by
  have h := gateLower_of_weakErrLe n q L k (RandomSchedule.fixed (List.ofFn S)) {List.ofFn S} ε (by omega) hk hε
    (fun _ _ => Finset.mem_singleton_self _) (fun T hT => by rw [Finset.mem_singleton.mp hT, List.length_ofFn])
    (by rw [randLaw_fixed]; exact hw)
  rw [Finset.card_singleton, Nat.cast_one, Real.log_one, add_zero] at h
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hq4 : (0 : ℝ) < (q : ℝ) ^ 4 - 1 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq2 4
    linarith
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog2k : 0 < Real.log (2 * k) := Real.log_pos (by linarith)
  have hmono : Real.log ((k : ℝ) + 1) ≤ Real.log (2 * k) := Real.log_le_log (by positivity) (by linarith)
  have hlogk : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hs : 0 ≤ 4 * Real.log (1 - ε) + (n : ℝ) * k * Real.log q := by
    have := Real.log_nonneg hsmall
    rw [Real.log_mul (pow_ne_zero _ h1ε.ne') (pow_ne_zero _ (by positivity)), Real.log_pow, Real.log_pow] at this
    push_cast at this
    exact this
  have hL : 2 * (L : ℝ) ≤ (t : ℝ) * n := by exact_mod_cast two_mul_card_le_of_isLayered hS
  have h2 : (L : ℝ) * ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1)
      ≤ (t : ℝ) * n / 2 * ((q : ℝ) ^ 4 - 1) * Real.log (2 * k) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hq4.le) hmono hlogk
      (mul_nonneg (by positivity) hq4.le)
  have h3 : (n : ℝ) * ((k : ℝ) * Real.log q) ≤ (n : ℝ) * ((t : ℝ) * (((q : ℝ) ^ 4 - 1) * Real.log (2 * k))) := by
    linear_combination 2 * h + 2 * h2 + hs
  rw [div_le_iff₀ (mul_pos hq4 hlog2k)]
  exact le_of_mul_le_mul_left h3 hn'

/-- **Depth needed**, `Ω(k / log(2k))`. -/
theorem orderDepthLower : OrderDepthLower := fun n q L t k S ε hq hn hk1 hk hS hε hsmall hw =>
  depthLower_of_weakErrLe n q L t k S ε hq hn hk1 hk hS hε hsmall
    (ApproxDesign.weakErrLe_lawAvg_of_isWeakDesign (by omega) hw)

/-! ## I.i.d. edges and random matchings -/

/-- **I.i.d. random gates**, from the error against parallel queries. -/
theorem iidLower_of_weakErrLe (n q T k : ℕ) (w : Edge n → ℝ) (F : Finset (Edge n)) (ε : ℝ) (hq : 1 ≤ q)
    (hk : k ≤ q ^ n) (hε : ε < 1) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hF : ∀ e, w e ≠ 0 → e ∈ F)
    (hw : WeakErrLe (iidLawW n q w T) k ε) :
    (n : ℝ) * k * Real.log q + 2 * Real.log (1 - ε)
      ≤ T * (((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) + Real.log F.card) := by
  classical
  set 𝒮 : Finset (List (Edge n)) := (Fintype.piFinset fun _ : Fin T => F).image List.ofFn with h𝒮
  have hmem : ∀ ω, (iidSchedule w h0 h1 T).prob ω ≠ 0 → (iidSchedule w h0 h1 T).sched ω ∈ 𝒮 := by
    intro (ω : Fin T → Edge n) hω
    have hω' : ∏ t, w (ω t) ≠ 0 := hω
    exact Finset.mem_image_of_mem _
      (Fintype.mem_piFinset.mpr fun t => hF _ (Finset.prod_ne_zero_iff.mp hω' t (Finset.mem_univ t)))
  have hlen : ∀ S ∈ 𝒮, S.length ≤ T := fun S hS => by
    obtain ⟨S', -, rfl⟩ := Finset.mem_image.mp hS
    rw [List.length_ofFn]
  have h := gateLower_of_weakErrLe n q T k (iidSchedule w h0 h1 T) 𝒮 ε hq hk hε hmem hlen
    (by rw [randLaw_iidSchedule]; exact hw)
  have hN : (0 : ℝ) < 𝒮.card := by
    obtain ⟨ω, hω⟩ := RandomSchedule.exists_prob_ne_zero (iidSchedule w h0 h1 T)
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem ω hω⟩
  have hcard : (𝒮.card : ℝ) ≤ (F.card : ℝ) ^ T := by
    have h2 : 𝒮.card ≤ F.card ^ T := Finset.card_image_le.trans (by simp)
    exact_mod_cast h2
  have hlog := Real.log_le_log hN hcard
  rw [Real.log_pow] at hlog
  linarith

/-- **I.i.d. random gates.** -/
theorem orderIidLower : OrderIidLower := fun n q T k w F ε hq hk hε h0 h1 hF hw =>
  iidLower_of_weakErrLe n q T k w F ε hq hk hε h0 h1 hF (ApproxDesign.weakErrLe_iidLawW_of_isWeakDesign hq h0 hw)

/-- **Uniformly random edges of a graph**, from the error against parallel queries. -/
theorem graphLower_of_weakErrLe (n q T k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (hq : 1 ≤ q)
    (hk : k ≤ q ^ n) (hε : ε < 1) (hE : 1 ≤ reE G) (hw : WeakErrLe (iidLawW n q (reW G) T) k ε) :
    (n : ℝ) * k * Real.log q + 2 * Real.log (1 - ε)
      ≤ T * (((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) + Real.log (2 * reE G)) := by
  classical
  have h := iidLower_of_weakErrLe n q T k (reW G) (Finset.univ.filter fun e : Edge n => G.Adj e.1.1 e.1.2) ε hq hk hε
    (reW_nonneg G) (sum_reW hE) (fun e he => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hadj
      exact he (ite_eq_right hadj)) hw
  rw [reCard_filter_adj, Nat.cast_mul, Nat.cast_ofNat] at h
  exact h

/-- **Uniformly random edges of a graph.** -/
theorem orderGraphLower : OrderGraphLower := fun n q T k G _ ε hq hk hε hE hw =>
  graphLower_of_weakErrLe n q T k G ε hq hk hε hE (ApproxDesign.weakErrLe_iidLawW_of_isWeakDesign hq (reW_nonneg G) hw)

theorem length_matchSched {T : ℕ} (σ : Fin T → Equiv.Perm (Fin n)) : (matchSched σ).length = T * (n / 2) := by
  simp [matchSched, matchLayer, List.length_flatten, List.map_ofFn, Function.comp_def]

/-- **Independent random matchings**, from the error against parallel queries. -/
theorem matchingLower_of_weakErrLe (n q T k : ℕ) (ε : ℝ) (hq : 1 ≤ q) (hn : 1 ≤ n) (hk : k ≤ q ^ n) (hε : ε < 1)
    (hw : WeakErrLe (matchLaw n q T) k ε) :
    2 * (k : ℝ) * Real.log q + 4 * Real.log (1 - ε) / n
      ≤ T * (((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) + 2 * Real.log n) := by
  classical
  rw [← randLaw_matchingSchedule] at hw
  set 𝒮 : Finset (List (Edge n)) := Finset.univ.image fun σ : Fin T → Equiv.Perm (Fin n) => matchSched σ with h𝒮
  have hmem : ∀ ω, (matchingSchedule n T).prob ω ≠ 0 → (matchingSchedule n T).sched ω ∈ 𝒮 := fun ω _ =>
    Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  have hlen : ∀ S ∈ 𝒮, S.length ≤ T * (n / 2) := fun S hS => by
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hS
    exact (length_matchSched σ).le
  have h := gateLower_of_weakErrLe n q (T * (n / 2)) k (matchingSchedule n T) 𝒮 ε hq hk hε hmem hlen hw
  have hN : (0 : ℝ) < 𝒮.card := by
    obtain ⟨ω, hω⟩ := RandomSchedule.exists_prob_ne_zero (matchingSchedule n T)
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem ω hω⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (𝒮.card : ℝ) ≤ ((n : ℝ) ^ n) ^ T := by
    have h2 : 𝒮.card ≤ (n ^ n) ^ T := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
      exact Nat.pow_le_pow_left (Nat.factorial_le_pow n) T
    exact_mod_cast h2
  have hlog := Real.log_le_log hN hcard
  rw [Real.log_pow, Real.log_pow] at hlog
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hc : 0 ≤ ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hq1)) (Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
  have hgates : ((T * (n / 2) : ℕ) : ℝ) * (((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1))
      ≤ T * ((n : ℝ) / 2) * (((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1)) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg T)) hc
  have hdiv : 4 * Real.log (1 - ε) / n * n = 4 * Real.log (1 - ε) := div_mul_cancel₀ _ hn0.ne'
  refine le_of_mul_le_mul_right ?_ hn0
  linear_combination 2 * h + 2 * hgates + 2 * hlog + hdiv

/-- **Independent random matchings.** -/
theorem orderMatchingLower : OrderMatchingLower := fun n q T k ε hq hn hk hε hw =>
  matchingLower_of_weakErrLe n q T k ε hq hn hk hε (ApproxDesign.weakErrLe_matchLaw_of_isWeakDesign hq hw)

end StrongKDesign.OrderLower
