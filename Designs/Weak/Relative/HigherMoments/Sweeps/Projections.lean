import RqcLean.Entropy.Factorization.CPContraction
import Designs.KCopies.Step3RegionsToAll.GlueFamilies
import Designs.Weak.Relative.HigherMoments.Sweeps.Weight.LightCone
import Designs.Weak.Relative.HigherMoments.Sweeps.SweepContraction
import Designs.KCopies.Step3RegionsToAll.TwoRegionsLower
import Designs.KCopies.Step3RegionsToAll.Bisection

/-!
# Region twirls as projections in a C*-algebra

`HS ι` is the Hilbert space of the `ι × ι` matrices with `⟨X, Y⟩ = tr (X† Y)`, realised as `EuclideanSpace ℂ (ι × ι)`, and
`ten : Matrix ι ι ℂ ≃ HS ι`. A linear map `F` on matrices becomes the bounded operator `Op F`. A conditional expectation
becomes a projection. This file verifies the hypotheses of
`Designs/Weak/Relative/HigherMoments/Sweeps/Weight/Definition.lean`,
`Designs/Weak/Relative/HigherMoments/Sweeps/Weight/Matchings.lean` and
`Designs/Weak/Relative/HigherMoments/Sweeps/Weight/LightCone.lean` for the region twirls
`twE k α A = Op (regionCE k 0 α A)` on `N` sites.

## Main results

* `Op_mul`, `Op_proj`, `le_iff_fm`: the dictionary; `fm T X = re ⟨X, T X⟩`.
* `twirlFam_twE`: the region twirls are a family in the sense of
  `Designs/Weak/Relative/HigherMoments/Sweeps/Weight/Definition.lean`.
* `glueHyp_twE`: the gluing hypothesis for blocks `A` with `24 k² ≤ q ^ |A|`.
* `gapHyp_twE`: the path gap in operator form.
* `opL_map_es`: a circuit as an operator; `linkLe_twE`: the bound for one link that is joined by a short path of gates.
-/

open Matrix
open scoped Kronecker ComplexOrder InnerProductSpace

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

/-! ## The Hilbert space of matrices -/

section Dictionary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hilbert space of `ι × ι` matrices. -/
abbrev HS (ι : Type*) [Fintype ι] := EuclideanSpace ℂ (ι × ι)

/-- A matrix as a vector. -/
def ten : Matrix ι ι ℂ ≃ₗ[ℂ] HS ι :=
  ((Matrix.ofLinearEquiv ℂ).symm.trans (LinearEquiv.curry ℂ ℂ ι ι).symm).trans
    (WithLp.linearEquiv 2 ℂ (ι × ι → ℂ)).symm

omit [DecidableEq ι] in
theorem ten_apply (X : Matrix ι ι ℂ) (i j : ι) : ten X (i, j) = X i j := rfl

omit [DecidableEq ι] in
theorem inner_ten (X Y : Matrix ι ι ℂ) : ⟪ten X, ten Y⟫_ℂ = (Xᴴ * Y).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, ten_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

omit [DecidableEq ι] in
theorem norm_ten_sq (X : Matrix ι ι ℂ) : ‖ten X‖ ^ 2 = hsN X := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_ten]
  rfl

/-- A linear map on matrices as a bounded operator. -/
def Op (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : HS ι →L[ℂ] HS ι := LinearMap.toContinuousLinearMap (ten.conj F)

omit [DecidableEq ι] in
theorem Op_ten (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : Op F (ten X) = ten (F X) := by
  simp [Op, LinearEquiv.conj_apply]

omit [DecidableEq ι] in
theorem ext_ten {S T : HS ι →L[ℂ] HS ι} (h : ∀ X, S (ten X) = T (ten X)) : S = T :=
  ContinuousLinearMap.ext fun v => by
    have := h (ten.symm v)
    rwa [LinearEquiv.apply_symm_apply] at this

omit [DecidableEq ι] in
theorem Op_mul (F G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Op F * Op G = Op (F ∘ₗ G) :=
  ext_ten fun X => by rw [mul_apply_eq_comp, Op_ten, Op_ten, Op_ten]; rfl

omit [DecidableEq ι] in
theorem Op_id : Op (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 1 :=
  ext_ten fun X => by rw [Op_ten]; rfl

/-- A conditional expectation is a projection. -/
theorem Op_proj {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F) : IsStarProjection (Op F) where
  isIdempotentElem := by
    rw [IsIdempotentElem, Op_mul]
    exact ext_ten fun X => by rw [Op_ten, Op_ten, LinearMap.comp_apply, hF.idem]
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    obtain ⟨X, rfl⟩ := ten.surjective v
    obtain ⟨Y, rfl⟩ := ten.surjective w
    show ⟪Op F (ten X), ten Y⟫_ℂ = ⟪ten X, Op F (ten Y)⟫_ℂ
    rw [Op_ten, Op_ten, inner_ten, inner_ten, ← hF.map_conjTranspose, hF.trace_mul]

/-- The quadratic form of an operator. -/
def fm (T : HS ι →L[ℂ] HS ι) (X : Matrix ι ι ℂ) : ℝ := (⟪ten X, T (ten X)⟫_ℂ).re

omit [DecidableEq ι] in
theorem fm_add (S T : HS ι →L[ℂ] HS ι) (X : Matrix ι ι ℂ) : fm (S + T) X = fm S X + fm T X := by
  simp [fm]

omit [DecidableEq ι] in
theorem fm_sub (S T : HS ι →L[ℂ] HS ι) (X : Matrix ι ι ℂ) : fm (S - T) X = fm S X - fm T X := by
  simp [fm]

omit [DecidableEq ι] in
theorem fm_smul (c : ℝ) (T : HS ι →L[ℂ] HS ι) (X : Matrix ι ι ℂ) : fm (c • T) X = c * fm T X := by
  have : (c • T) (ten X) = (c : ℂ) • T (ten X) := by
    rw [_root_.smul_apply]
    exact (Complex.coe_smul c _).symm
  rw [fm, this, inner_smul_right, Complex.re_ofReal_mul, fm]

omit [DecidableEq ι] in
theorem fm_one (X : Matrix ι ι ℂ) : fm 1 X = hsN X := by
  rw [fm, one_apply_eq_self, inner_ten]
  rfl

omit [DecidableEq ι] in
theorem fm_zero (X : Matrix ι ι ℂ) : fm 0 X = 0 := by simp [fm]

omit [DecidableEq ι] in
theorem fm_conj (S T : HS ι →L[ℂ] HS ι) (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hS : S = Op F) (X : Matrix ι ι ℂ) :
    fm (star S * T * S) X = fm T (F X) := by
  subst hS
  rw [fm, fm, mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, Op_ten]

omit [DecidableEq ι] in
theorem fm_op_one_sub (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : fm (1 - Op F) X = hsF F X := by
  rw [fm, _root_.sub_apply, one_apply_eq_self, Op_ten, ← map_sub, inner_ten]
  rfl

omit [DecidableEq ι] in
theorem fm_mono {S T : HS ι →L[ℂ] HS ι} (h : S ≤ T) (X : Matrix ι ι ℂ) : fm S X ≤ fm T X := by
  rw [ContinuousLinearMap.le_def] at h
  have h1 := h.re_inner_nonneg_right (ten X)
  rw [_root_.sub_apply, inner_sub_right, map_sub] at h1
  exact sub_nonneg.1 h1

omit [DecidableEq ι] in
/-- The order of self-adjoint operators from their quadratic forms. -/
theorem le_of_fm {S T : HS ι →L[ℂ] HS ι} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (h : ∀ X : Matrix ι ι ℂ, fm S X ≤ fm T X) : S ≤ T := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨hT.sub hS, fun v => ?_⟩
  obtain ⟨X, rfl⟩ := ten.surjective v
  have h1 := sub_nonneg.2 (h X)
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, _root_.sub_apply, inner_sub_left, map_sub]
  have e : ∀ U : HS ι →L[ℂ] HS ι, RCLike.re ⟪U (ten X), ten X⟫_ℂ = fm U X := fun U => by
    rw [inner_re_symm]
    rfl
  rw [e, e]
  exact h1

end Dictionary

/-! ## Operator inequalities from inequalities for matrices -/

section Transfer

theorem selfAdjoint_smul {𝒜 : Type*} [CStarAlgebra 𝒜] (c : ℝ) {x : 𝒜} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (c • x) := (IsSelfAdjoint.all c).smul hx

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isSelfAdjoint_lkSum {𝒜 : Type*} [CStarAlgebra 𝒜] {V : Type*} [DecidableEq V] {E : Finset V → 𝒜}
    (hE : TwirlFam E) : ∀ a : List V, IsSelfAdjoint (lkSum E a)
  | [] => IsSelfAdjoint.zero _
  | [_] => IsSelfAdjoint.zero _
  | s :: s' :: l => (hE.proj {s, s'}).one_sub.isSelfAdjoint.add (isSelfAdjoint_lkSum hE (s' :: l))

theorem lkSum_eq_sum {𝒜 : Type*} [CStarAlgebra 𝒜] {V : Type*} [DecidableEq V] (E : Finset V → 𝒜) :
    ∀ a : List V, lkSum E a = ∑ i : Fin (a.length - 1),
      lk E (a.get ⟨i, by omega⟩) (a.get ⟨i + 1, by omega⟩)
  | [] => by simp [lkSum]
  | [_] => by simp [lkSum]
  | s :: s' :: l => by
    have ih := lkSum_eq_sum E (s' :: l)
    have e : ∑ i : Fin ((s :: s' :: l).length - 1),
        lk E ((s :: s' :: l).get ⟨i, by omega⟩) ((s :: s' :: l).get ⟨i + 1, by omega⟩) =
        ∑ i : Fin ((s' :: l).length - 1 + 1),
          lk E ((s :: s' :: l).get ⟨i, by have := i.2; simp only [List.length_cons] at this ⊢; omega⟩) ((s :: s' :: l).get ⟨i + 1, by have := i.2; simp only [List.length_cons] at this ⊢; omega⟩) := rfl
    rw [e, Fin.sum_univ_succ, lkSum, ih]
    rfl

omit [DecidableEq ι] in
theorem fm_sum {β : Type*} (S : Finset β) (f : β → (HS ι →L[ℂ] HS ι)) (X : Matrix ι ι ℂ) :
    fm (∑ i ∈ S, f i) X = ∑ i ∈ S, fm (f i) X := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fm_zero]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fm_add, ih]

omit [DecidableEq ι] in
/-- A gap inequality for matrices as an operator inequality. -/
theorem gap_of_hsF {V : Type*} [DecidableEq V] (F : Finset V → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
    (hF : TwirlFam fun A => Op (F A)) {γ : ℝ} (a : List V)
    (h : ∀ X, γ * hsF (F a.toFinset) X ≤ ∑ i : Fin (a.length - 1),
      hsF (F {a.get ⟨i, by omega⟩, a.get ⟨i + 1, by omega⟩}) X) :
    γ • (1 - Op (F a.toFinset)) ≤ lkSum (fun A => Op (F A)) a := by
  refine le_of_fm (selfAdjoint_smul γ (hF.proj _).one_sub.isSelfAdjoint) (isSelfAdjoint_lkSum hF a)
    fun X => ?_
  rw [fm_smul, lkSum_eq_sum, fm_sum, fm_op_one_sub]
  refine (h X).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  exact (fm_op_one_sub _ X).symm

/-- A bound for the output of `F` as an operator inequality. -/
theorem conj_of_hsF {F G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hG : Rqc.IsCondExp G) {K : ℝ}
    (h : ∀ X, hsF G (F X) ≤ K * (hsN X - hsN (F X))) :
    star (Op F) * (1 - Op G) * Op F ≤ K • (1 - star (Op F) * Op F) := by
  refine le_of_fm ((Op_proj hG).one_sub.isSelfAdjoint.conjugate' (Op F))
    (selfAdjoint_smul K ((IsSelfAdjoint.one _).sub (IsSelfAdjoint.star_mul_self (Op F)))) fun X => ?_
  have e2 := fm_conj (Op F) 1 F rfl X
  rw [mul_one, fm_one] at e2
  rw [fm_conj (Op F) (1 - Op G) F rfl X, fm_op_one_sub, fm_smul, fm_sub, fm_one, e2]
  exact h X

end Transfer

/-! ## Region twirls -/

section Twirls

variable {N q : ℕ} (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The twirl of a region on `k` copies, as an operator. -/
def twE (q : ℕ) (A : Finset (Fin N)) : HS (PReg N q k 0 × α) →L[ℂ] HS (PReg N q k 0 × α) :=
  Op (regionCE (q := q) k 0 α A)

theorem twirlFam_twE (hq : 1 ≤ q) : TwirlFam (twE (N := N) k α q) where
  proj A := Op_proj (isCondExp_regionCE k 0 α A)
  absorb {A B} h := by
    unfold twE
    rw [Op_mul]
    exact congrArg Op (LinearMap.ext fun X => regionCE_regionCE_of_subset k 0 α hq h X)
  comm {A B} h := by
    unfold twE
    rw [Commute, SemiconjBy, Op_mul, Op_mul, regionCE_comm_of_disjoint k 0 α h]

/-- The size condition for a block. -/
def GoodBlk (q k : ℕ) (A : Finset (Fin N)) : Prop := 24 * k ^ 2 ≤ q ^ A.card

theorem glueHyp_twE (hq : 1 ≤ q) : GlueHyp (twE (N := N) k α q) (GoodBlk q k) := by
  intro P A A' hA hPA hA'
  have hAA' : Disjoint A A' := Finset.disjoint_of_subset_left Finset.subset_union_right hA'
  have hPA' : Disjoint P A' := Finset.disjoint_of_subset_left Finset.subset_union_left hA'
  have hA0 : 24 * k ^ 2 ≤ q ^ A.card := hA
  have h := (regionCE_glue_cpLe_two_sided (q := q) (α := α) hq k 0 (Or.inr rfl) A' A P hAA'.symm hPA'.symm hPA.symm
    (by rw [Nat.add_zero]; omega)).1
  set δ : ℝ := Real.exp (4 * ((k + 0 : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ A.card) - 1 with hδ
  have hqpos : (0 : ℝ) < (q : ℝ) ^ A.card := by positivity
  have hle : 4 * ((k + 0 : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ A.card ≤ 1 / 6 := by
    rw [div_le_iff₀ hqpos]
    have : (24 : ℝ) * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ A.card := by exact_mod_cast hA0
    rw [Nat.add_zero]
    linarith
  have hδ0 : 0 ≤ δ := by
    have := Real.one_le_exp (show 0 ≤ 4 * ((k + 0 : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ A.card by positivity)
    linarith
  have hδ1 : δ ≤ 1 / 5 := by
    have h1 := Real.exp_le_exp.2 hle
    have h2 := Real.exp_bound' (x := 1 / 6) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  have e1 : A ∪ P = P ∪ A := Finset.union_comm _ _
  have e2 : A' ∪ A = A ∪ A' := Finset.union_comm _ _
  have e3 : A ∪ A' ∪ P = P ∪ A ∪ A' := by rw [Finset.union_comm, Finset.union_assoc]
  rw [e1, e2, e3] at h
  have hE1 := isCondExp_regionCE (q := q) k 0 α (A ∪ A')
  have hE2 := isCondExp_regionCE (q := q) k 0 α (P ∪ A)
  have hE3 := isCondExp_regionCE (q := q) k 0 α (P ∪ A ∪ A')
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  obtain ⟨X, rfl⟩ := ten.surjective v
  have hb := Rqc.hsRe_comp_sub_le_of_cpLe hE1 hE2 hE3
    (fun Y => regionCE_regionCE_of_subset k 0 α hq
      (Finset.union_subset_union_left Finset.subset_union_right) Y)
    (fun Y => regionCE_regionCE_of_subset k 0 α hq Finset.subset_union_left Y) h X
  have e4 : (twE k α q (P ∪ A) * twE k α q (A ∪ A') - twE k α q (P ∪ A ∪ A')) (ten X) =
      ten (regionCE k 0 α (P ∪ A) (regionCE k 0 α (A ∪ A') X) - regionCE k 0 α (P ∪ A ∪ A') X) := by
    rw [_root_.sub_apply, mul_apply_eq_comp, twE, twE, twE, Op_ten, Op_ten, Op_ten, map_sub]
  rw [e4]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_ten_sq, mul_pow, norm_ten_sq]
  refine hb.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (hsN_nonneg X)
  nlinarith

theorem gateCE_eq_regionCE_pair (p p' : ℕ) (e : Edge N) :
    gateCE (q := q) p p' α e = regionCE p p' α {e.1.1, e.1.2} := by
  have h₁ : e.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin N)) := by simp
  have h₂ : e.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin N)) := by simp
  have key : ∀ u : UG (Fin q × Fin q), (parRepA (n := N) p p' α).comp (gateRep e) u =
      (parRepA p p' α).comp (regionRep {e.1.1, e.1.2}) (gateLocalU e h₁ h₂ u) := fun u =>
    congrArg (parRepA p p' α) (regionRep_gateLocalU e h₁ h₂ u).symm
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range (haar (Fin q × Fin q)) (haar _) (fun u => ?_)
    (fun v => ?_) X
  · exact ⟨gateLocalU e h₁ h₂ u, congrArg Subtype.val (key u)⟩
  · have hw : ∃ w : UG (Fin q × Fin q), gateLocalU e h₁ h₂ w = v := by
      refine ⟨⟨_, Rqc.reindex_mem_unitary (edgeConf q e).symm v.2⟩, Subtype.ext ?_⟩
      exact gateLocal_edgeConf e h₁ h₂ _
    obtain ⟨w, hw⟩ := hw
    exact ⟨w, by rw [key w, hw]⟩

/-- **The path gap in operator form**, for every list of distinct sites. -/
theorem gapHyp_twE (hq : 1 ≤ q) {γ : ℝ} (hgap : PathGapGe q k γ) (hk : 1 ≤ k) :
    GapHyp (twE (N := N) k α q) γ := by
  intro a ha hlen
  refine gap_of_hsF (fun A => regionCE (q := q) k 0 α A) (twirlFam_twE (N := N) (q := q) k α hq) a fun X => ?_
  let s : Fin a.length ↪ Fin N := ⟨a.get, List.nodup_iff_injective_get.1 ha⟩
  have h := hsGap_blockTwirl s k 0 α hgap (by omega) (by omega) hlen
    (fun i => (parRepA k 0 α).comp (gateRep (blockEdge s i))) (fun i u => rfl) X
  rw [← regionCE_eq_blockTwirl (B := a.toFinset) s (fun x => by
    rw [List.mem_toFinset, List.mem_iff_get]
    rfl) k 0 α] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  exact congrArg (fun F => hsF F X) (gateCE_eq_regionCE_pair α k 0 (blockEdge s i))

/-! ## Circuits -/

/-- The two sites of a gate. -/
def es (e : Edge N) : Finset (Fin N) := {e.1.1, e.1.2}

theorem es_eq_of_edgeSym {e f : Edge N} (h : edgeSym e = edgeSym f) : es e = es f := by
  unfold edgeSym at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [es, es, h1, h2]
  · rw [es, es, h1, h2, Finset.pair_comm]

theorem opL_map_es : ∀ l : List (Edge N), opL (twE k α q) (l.map es) = Op (chanList k 0 α l)
  | [] => Op_id.symm
  | e :: l => by
    have : twE k α q (es e) = Op (gateCE k 0 α e) := by rw [gateCE_eq_regionCE_pair]; rfl
    rw [List.map_cons, opL, opL_map_es l, this, Op_mul]
    rfl

/-- **The bound for one link**: the sites `s, s'` lie on a path of at most four sites whose edges are gates of the circuit
`l`, and every site is in at most `D` gates of `l`. -/
theorem linkLe_twE {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hk : 1 ≤ k) {D : ℕ}
    {l : List (Edge N)} (hl : SiteLe D l) {b : ℕ} (σ : Fin b ↪ Fin N) (hb : 2 ≤ b) (hb4 : b ≤ 4)
    (hσ : ∀ i, edgeSym (blockEdge σ i) ∈ l.map edgeSym) {s s' : Fin N} (hss : s ≠ s') (hs : s ∈ Set.range σ)
    (hs' : s' ∈ Set.range σ) :
    LinkLe (twE k α q) (3 * (2 * D : ℕ) ^ 2 / γ) (l.map es) (Finset.univ.map σ) (s, s') := by
  obtain ⟨l', hl', he'⟩ := List.sublist_map_iff.1 (ret_sublist (Finset.univ.map σ) (l.map es))
  have hR : opL (twE k α q) (ret (Finset.univ.map σ) (l.map es)) = Op (chanList k 0 α l') := by
    rw [he', opL_map_es]
  unfold LinkLe
  rw [hR]
  refine conj_of_hsF (isCondExp_regionCE k 0 α _) fun X => ?_
  set y := chanList k 0 α l' X with hy
  have e3 : hsF (regionCE k 0 α {s, s'}) y = hsF (gateCE k 0 α ⟨(s, s'), hss⟩) y := by
    rw [gateCE_eq_regionCE_pair]
  show hsF (regionCE k 0 α {s, s'}) y ≤ _
  rw [e3]
  have h1 := hsF_gateCE_le_seg k 0 α hγ hgap (by omega) (by omega) σ hb ⟨(s, s'), hss⟩ hs hs' y
  have h2 := sum_hsF_chanList_le k 0 α (hl.sublist hl').touch X
  rw [← hy] at h2
  have h3 : ∀ i : Fin (b - 1), hsF (gateCE k 0 α (blockEdge σ i)) y ≤
      ((2 * D : ℕ) : ℝ) ^ 2 * (hsN X - hsN y) := by
    intro i
    obtain ⟨e, he, hee⟩ := List.mem_map.1 (hσ i)
    have hmem : es e ∈ l'.map es := by
      rw [← he']
      refine mem_ret _ _ _ (List.mem_map_of_mem he) ?_
      rw [Finset.not_disjoint_iff]
      refine ⟨(blockEdge σ i).1.1, ?_, Finset.mem_map_of_mem σ (Finset.mem_univ _)⟩
      rw [es_eq_of_edgeSym hee]
      simp [es]
    obtain ⟨e', he1, he2⟩ := List.mem_map.1 hmem
    obtain ⟨m, hm⟩ := List.mem_iff_get.1 he1
    have h4 : gateCE (q := q) k 0 α (blockEdge σ i) = gateCE k 0 α (l'.get m) := by
      rw [hm, gateCE_eq_regionCE_pair, gateCE_eq_regionCE_pair]
      exact congrArg _ ((es_eq_of_edgeSym hee).symm.trans he2.symm)
    rw [h4]
    refine le_trans ?_ h2
    exact Finset.single_le_sum (f := fun m => hsF (gateCE k 0 α (l'.get m)) y)
      (fun m _ => hsF_nonneg (isCondExp_gateCE k 0 α _) y) (Finset.mem_univ m)
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have h6 : 0 ≤ ((2 * D : ℕ) : ℝ) ^ 2 * (hsN X - hsN y) :=
    le_trans (Finset.sum_nonneg fun m _ => hsF_nonneg (isCondExp_gateCE k 0 α _) y) h2
  have h7 : ((b - 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show b - 1 ≤ 3 by omega)
  have h8 := h1.trans (h5.trans (mul_le_mul_of_nonneg_right h7 h6))
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
  linarith

end Twirls

end IntervalProj

end StrongKDesign

end
