import Designs.Weak.Relative.HigherMoments.EveryCircuit.LabelPatterns
import Designs.Weak.Relative.HigherMoments.OneCopy.LogSubadditive
import Designs.Weak.Relative.HigherMoments.OneCopy.RemoveCopy

/-!
# Labels of clusters, and the price of averaging one copy

Fix the row copy `r`. On a region `W` the contraction `colOv t α W r s` of the row copy `r` with the column copy `s` is
a projection, and these projections for different `s` are almost orthogonal if `W` has a large dimension. So they define
a label of `W`: the column copy with which `r` is contracted, or no label. Labels of disjoint regions have a joint
distribution (`LabelPatterns.lean`).

Let the sites be the union of disjoint clusters `W 0, …, W g` and a small set, where a cluster is the union of a small
set and one averaged block. If in the mean only few neighbouring clusters have different labels, then the average of
the copy `r` over all sites costs little: the price is a power of the number of copies for every break, and a constant
for every cluster.

## Main definitions and results

* `colOv t α g r s`: the contraction of row copy `r` with column copy `s` on the region `g`; `colOv_union`,
  `hsRe_colOv_anti`;
* `overlapMax`, `labelMap`, `labelOp`: the operators of the labels, and their properties;
* `le_sum_formAt_labelOp`: two neighbouring clusters have the same label with a probability of at least the overlap
  `rowOv` on any larger region `R`, up to `1 / t`;
* `alignedAvg`, **`sq_formAt_patProd_le`**: the weight of a pattern is at most `‖A X‖ ‖X‖`, where `A` is the
  contraction of the copy `r` with itself on the clusters with a label. This costs nothing, whatever the labels are;
* `posSemidef_alignedAvg_sub`: the clusters without a label cost a power of the number of copies each;
* **`hsN_le_of_labels`**: the price of averaging the first copy.
-/

open Matrix MeasureTheory
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsRe vecE hsCLM)

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

theorem formAt_vecE {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    formAt (vecE X) (hsCLM E) = hsRe X (E X) := by
  rw [formAt_apply, Rqc.hsCLM_vecE, Rqc.re_inner_vecE]

/-! ## The contraction of a row copy with a column copy -/

variable (t α) in
/-- The contraction of the region `g` between row copy `r` and column copy `s`. -/
def colOv (g : Finset (Fin n)) (r s : Fin t) : MatA →ₗ[ℂ] MatA := blockLift α (regionPairProj (regionSplit g) r s)

omit [Fintype α] [DecidableEq α] in
theorem colOv_self (g : Finset (Fin n)) (r : Fin t) : colOv (q := q) t α g r r = pairOv t α g r := rfl

omit [Fintype α] [DecidableEq α] in
theorem rowOv_eq_sum_colOv (g : Finset (Fin n)) (r : Fin t) (X : MatA) :
    rowOv t α g r X = ∑ s, colOv t α g r s X := by
  refine ext_copiesBlock fun a b => ?_
  rw [map_sum]
  exact rowOverlap_apply (regionSplit g) r (copiesBlock t a b X)

omit [DecidableEq α] in
theorem isHSProjection_colOv (g : Finset (Fin n)) (r s : Fin t) : Rqc.IsHSProjection (colOv (q := q) t α g r s) :=
  isHSProjection_blockLift (isHSProjection_regionPairProj _ r s)

omit [Fintype α] [DecidableEq α] in
theorem colOv_comm {A g : Finset (Fin n)} (h : Disjoint A g) (r s r' s' : Fin t) (X : MatA) :
    colOv t α A r s (colOv t α g r' s' X) = colOv t α g r' s' (colOv t α A r s X) :=
  blockLift_comm (regionPairProj_comm_of_commute (commute_embFst_regionSplit h) r s r' s') X

theorem regionPairProj_regionSplit_union {A B : Finset (Fin n)} (h : Disjoint A B) (r s : Fin t)
    (M : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) :
    regionPairProj (regionSplit (A ∪ B)) r s M =
      regionPairProj (regionSplit A) r s (regionPairProj (regionSplit B) r s M) := by
  have h1 : regionPairProj (t := t) (regionSplit (q := q) (A ∪ B)) r s = regionPairProj (unionSplit h q) r s :=
    regionPairProj_congr (e' := unionSplit h q) (unionReg h q) (fun M => by
      rw [embFst_unionSplit, ← embedRegion_eq_embFst, embedRegion_eq_embFst_splitReg]) r s
  rw [h1]
  refine regionPairProj_union (fun M N => ?_) r s M
  rw [embFst_unionSplit_kronecker, ← embedRegion_eq_embFst, ← embedRegion_eq_embFst, embedRegion_eq_embFst_splitReg,
    embedRegion_eq_embFst_splitReg]

omit [Fintype α] [DecidableEq α] in
/-- The contraction of a union of two disjoint regions is the composition. -/
theorem colOv_union {A B : Finset (Fin n)} (h : Disjoint A B) (r s : Fin t) (X : MatA) :
    colOv t α (A ∪ B) r s X = colOv t α A r s (colOv t α B r s X) :=
  ext_copiesBlock fun a b => regionPairProj_regionSplit_union h r s (copiesBlock t a b X)

omit [DecidableEq α] in
/-- The contraction of a larger region is a smaller projection. -/
theorem hsRe_colOv_anti {A R : Finset (Fin n)} (h : A ⊆ R) (r s : Fin t) (X : MatA) :
    hsRe X (colOv t α R r s X) ≤ hsRe X (colOv t α A r s X) := by
  obtain ⟨U, hU, rfl⟩ : ∃ U, Disjoint A U ∧ R = A ∪ U :=
    ⟨R \ A, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset h).symm⟩
  have hE := isHSProjection_colOv (q := q) (α := α) A r s
  have hF := isHSProjection_colOv (q := q) (α := α) U r s
  rw [colOv_union hU, ← hE.idem, ← Rqc.hsRe_hsProjection_symm hE, colOv_comm hU]
  exact (Rqc.hsRe_proj_le hF _).trans_eq (Rqc.hsRe_proj_self hE X)

/-! ## The operators of the labels -/

variable (q t) in
/-- The upper bound for the overlap of a row copy with all column copies. -/
def overlapMax (g : Finset (Fin n)) : ℝ := 1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q)

theorem one_le_overlapMax (ht : 1 ≤ t) (g : Finset (Fin n)) : 1 ≤ overlapMax q t g :=
  le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 ht)) (Nat.cast_nonneg _))

theorem overlapMax_le {g : Finset (Fin n)} (ht : 1 ≤ t) (hg : 4 * t ^ 2 ≤ Fintype.card (↥g → Fin q)) :
    overlapMax q t g ≤ 1 + 1 / (4 * t) := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have h1 : 4 * (t : ℝ) ^ 2 ≤ Fintype.card (↥g → Fin q) := by exact_mod_cast hg
  refine add_le_add le_rfl ?_
  calc ((t : ℝ) - 1) / Fintype.card (↥g → Fin q) ≤ t / (4 * (t : ℝ) ^ 2) :=
        div_le_div₀ ht0.le (by linarith only) (by positivity) h1
    _ = 1 / (4 * t) := by field_simp

variable (t α) in
/-- The map of a label: the contraction with the column copy `s`, normalized, or what is left of the identity. -/
def labelMap (g : Finset (Fin n)) (r : Fin t) : Option (Fin t) → MatA →ₗ[ℂ] MatA
  | some s => (((overlapMax q t g)⁻¹ : ℝ) : ℂ) • colOv t α g r s
  | none => LinearMap.id - (((overlapMax q t g)⁻¹ : ℝ) : ℂ) • rowOv t α g r

variable (t α) in
/-- The contraction with the column copy `s`, or the identity. -/
def alignMap (g : Finset (Fin n)) (r : Fin t) : Option (Fin t) → MatA →ₗ[ℂ] MatA
  | some s => colOv t α g r s
  | none => LinearMap.id

variable (t α) in
/-- The operator of a label. -/
def labelOp (g : Finset (Fin n)) (r : Fin t) (a : Option (Fin t)) : OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  hsCLM (labelMap t α g r a)

variable (t α) in
/-- The projection of a label. -/
def alignOp (g : Finset (Fin n)) (r : Fin t) (a : Option (Fin t)) : OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  hsCLM (alignMap t α g r a)

omit [Fintype α] [DecidableEq α] in
theorem labelMap_some_apply (g : Finset (Fin n)) (r s : Fin t) (X : MatA) :
    labelMap t α g r (some s) X = (((overlapMax q t g)⁻¹ : ℝ) : ℂ) • colOv t α g r s X := rfl

omit [Fintype α] [DecidableEq α] in
theorem labelMap_none_apply (g : Finset (Fin n)) (r : Fin t) (X : MatA) :
    labelMap t α g r none X = X - (((overlapMax q t g)⁻¹ : ℝ) : ℂ) • ∑ s, colOv t α g r s X := by
  rw [← rowOv_eq_sum_colOv]
  rfl

omit [DecidableEq α] in
theorem sum_labelOp (g : Finset (Fin n)) (r : Fin t) : ∑ a, labelOp (q := q) t α g r a = 1 := by
  refine Rqc.clm_ext_vecE fun X => ?_
  have h1 : (1 : OpSpace n q t α →L[ℂ] OpSpace n q t α) (vecE X) = vecE X := rfl
  rw [_root_.sum_apply, h1]
  simp only [labelOp, Rqc.hsCLM_vecE]
  rw [← map_sum, Fintype.sum_option, labelMap_none_apply]
  simp only [labelMap_some_apply]
  rw [← Finset.smul_sum, sub_add_cancel]

omit [DecidableEq α] in
theorem trace_labelMap (g : Finset (Fin n)) (r : Fin t) (a : Option (Fin t)) (X Y : MatA) :
    ((labelMap t α g r a X)ᴴ * Y).trace = (Xᴴ * labelMap t α g r a Y).trace := by
  cases a with
  | some s =>
    simp only [labelMap_some_apply, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, (isHSProjection_colOv g r s).trace_symm]
  | none =>
    have h : ∀ Z : MatA, labelMap t α g r none Z = Z - (((overlapMax q t g)⁻¹ : ℝ) : ℂ) • rowOv t α g r Z :=
      fun _ => rfl
    simp only [h, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      trace_rowOv]

omit [DecidableEq α] in
theorem isHSProjection_alignMap (g : Finset (Fin n)) (r : Fin t) (a : Option (Fin t)) :
    Rqc.IsHSProjection (alignMap (q := q) t α g r a) := by
  cases a with
  | some s => exact isHSProjection_colOv g r s
  | none => exact ⟨fun _ => rfl, fun _ _ => rfl⟩

omit [DecidableEq α] in
/-- `0 ≤ labelOp ≤ alignOp`. -/
theorem labelOp_bounds (hq : 1 ≤ q) (g : Finset (Fin n)) (r : Fin t) (a : Option (Fin t)) :
    0 ≤ labelOp (q := q) t α g r a ∧ labelOp (q := q) t α g r a ≤ alignOp t α g r a := by
  have ht : 1 ≤ t := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) r.2)
  have : Nonempty (↥g → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  have hN : 0 < Fintype.card (↥g → Fin q) := Fintype.card_pos
  have h1 := one_le_overlapMax (q := q) ht g
  have h0 : 0 < overlapMax q t g := lt_of_lt_of_le zero_lt_one h1
  have hi0 : 0 ≤ (overlapMax q t g)⁻¹ := inv_nonneg.2 h0.le
  have hi1 : (overlapMax q t g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have key : ∀ X : MatA, 0 ≤ hsRe X (labelMap t α g r a X) ∧
      hsRe X (labelMap t α g r a X) ≤ hsRe X (alignMap t α g r a X) := by
    intro X
    cases a with
    | some s =>
      have h2 := Rqc.hsRe_proj_nonneg (isHSProjection_colOv (q := q) (α := α) g r s) X
      have h3 : hsRe X (labelMap t α g r (some s) X) = (overlapMax q t g)⁻¹ * hsRe X (colOv t α g r s X) := by
        rw [labelMap_some_apply, Rqc.hsRe_smul_right]
      rw [h3]
      exact ⟨mul_nonneg hi0 h2, mul_le_of_le_one_left h2 hi1⟩
    | none =>
      have h2 := hsRe_rowOv_nonneg g r X
      have h3 := hsRe_rowOv_le hN r X
      have h4 : hsRe X (labelMap t α g r none X) = hsRe X X - (overlapMax q t g)⁻¹ * hsRe X (rowOv t α g r X) := by
        change hsRe X (X - (((overlapMax q t g)⁻¹ : ℝ) : ℂ) • rowOv t α g r X) = _
        rw [Rqc.hsRe_sub_right, Rqc.hsRe_smul_right]
      rw [h4]
      refine ⟨sub_nonneg.2 ?_, sub_le_self _ (mul_nonneg hi0 h2)⟩
      rw [inv_mul_le_iff₀ h0]
      exact h3
  refine ⟨Rqc.hsCLM_nonneg (trace_labelMap g r a) fun X => (key X).1,
    Rqc.clm_le_of_vecE (Rqc.isSelfAdjoint_hsCLM (trace_labelMap g r a))
      (Rqc.isSelfAdjoint_hsCLM (isHSProjection_alignMap g r a).trace_symm) fun X => ?_⟩
  have h2 := (key X).2
  rw [← formAt_vecE, ← formAt_vecE] at h2
  exact h2

/-! ### Labels of disjoint regions commute -/

omit [Fintype α] [DecidableEq α] in
theorem labelMap_comm_of_colOv {g : Finset (Fin n)} {r : Fin t} {T : MatA →ₗ[ℂ] MatA}
    (h : ∀ s X, colOv t α g r s (T X) = T (colOv t α g r s X)) (a : Option (Fin t)) (X : MatA) :
    labelMap t α g r a (T X) = T (labelMap t α g r a X) := by
  cases a with
  | some s => rw [labelMap_some_apply, labelMap_some_apply, h, map_smul]
  | none =>
    rw [labelMap_none_apply, labelMap_none_apply, map_sub, map_smul, map_sum]
    simp only [h]

omit [Fintype α] [DecidableEq α] in
theorem alignMap_comm_of_colOv {g : Finset (Fin n)} {r : Fin t} {T : MatA →ₗ[ℂ] MatA}
    (h : ∀ s X, colOv t α g r s (T X) = T (colOv t α g r s X)) (a : Option (Fin t)) (X : MatA) :
    alignMap t α g r a (T X) = T (alignMap t α g r a X) := by
  cases a with
  | some s => exact h s X
  | none => rfl

omit [DecidableEq α] in
theorem commute_labelOp {A B : Finset (Fin n)} (h : Disjoint A B) (r : Fin t) (a b : Option (Fin t)) :
    Commute (labelOp (q := q) t α A r a) (labelOp t α B r b) :=
  Rqc.commute_hsCLM (labelMap_comm_of_colOv (fun s X =>
    (labelMap_comm_of_colOv (fun s' Y => (colOv_comm h r s r s' Y).symm) b X).symm) a)

omit [DecidableEq α] in
theorem commute_labelOp_alignOp {A B : Finset (Fin n)} (h : Disjoint A B) (r : Fin t) (a b : Option (Fin t)) :
    Commute (labelOp (q := q) t α A r a) (alignOp t α B r b) :=
  Rqc.commute_hsCLM (labelMap_comm_of_colOv (fun s X =>
    (alignMap_comm_of_colOv (fun s' Y => (colOv_comm h r s r s' Y).symm) b X).symm) a)

omit [DecidableEq α] in
theorem commute_alignOp {A B : Finset (Fin n)} (h : Disjoint A B) (r : Fin t) (a b : Option (Fin t)) :
    Commute (alignOp (q := q) t α A r a) (alignOp t α B r b) :=
  Rqc.commute_hsCLM (alignMap_comm_of_colOv (fun s X =>
    (alignMap_comm_of_colOv (fun s' Y => (colOv_comm h r s r s' Y).symm) b X).symm) a)

/-! ### Neighbouring clusters -/

omit [DecidableEq α] in
/-- **Two disjoint regions of large dimension have the same label** with a probability of at least the overlap of the
copy `r` on a region `R` that contains both, up to `1 / t`. -/
theorem le_sum_formAt_labelOp {A B R : Finset (Fin n)} (hAB : Disjoint A B) (hR : A ∪ B ⊆ R)
    (hA : 4 * t ^ 2 ≤ Fintype.card (↥A → Fin q)) (hB : 4 * t ^ 2 ≤ Fintype.card (↥B → Fin q))
    (hRN : 4 * t ^ 2 ≤ Fintype.card (↥R → Fin q)) (r : Fin t) (X : MatA) :
    hsRe X (rowOv t α R r X) - 1 / t * hsRe X X ≤
      ∑ s, formAt (vecE X) (labelOp t α A r (some s) * labelOp t α B r (some s)) := by
  have ht : 1 ≤ t := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) r.2)
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 ht
  have h1 : ∀ s, formAt (vecE X) (labelOp t α A r (some s) * labelOp t α B r (some s)) =
      (overlapMax q t A)⁻¹ * (overlapMax q t B)⁻¹ * hsRe X (colOv t α (A ∪ B) r s X) := fun s => by
    rw [labelOp, labelOp, ← Rqc.hsCLM_comp, formAt_vecE, LinearMap.comp_apply, labelMap_some_apply,
      labelMap_some_apply, map_smul, Rqc.hsRe_smul_right, Rqc.hsRe_smul_right, colOv_union hAB]
    ring
  simp only [h1]
  rw [← Finset.mul_sum]
  obtain ⟨x, hx⟩ : ∃ x, x = hsRe X X := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = hsRe X (rowOv t α R r X) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ s, hsRe X (colOv t α (A ∪ B) r s X) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (4 * t) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]
    linarith only [ht1]
  have hut : 1 / (t : ℝ) = 4 * u := by rw [hu]; field_simp
  have hx0 : 0 ≤ x := by rw [hx]; exact Rqc.hsRe_self_nonneg X
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact hsRe_rowOv_nonneg R r X
  have hρσ : ρ ≤ σ := by
    have h2 : ρ = ∑ s, hsRe X (colOv t α R r s X) := by
      rw [hρ, rowOv_eq_sum_colOv, ← hsReHom_apply, map_sum]
      rfl
    rw [h2, hσ]
    exact Finset.sum_le_sum fun s _ => hsRe_colOv_anti hR r s X
  have hρ2 : ρ ≤ 2 * x := by
    have h2 : ρ ≤ overlapMax q t R * x := by
      rw [hρ, hx]
      exact hsRe_rowOv_le (lt_of_lt_of_le (by positivity) hRN) r X
    have h3 := mul_le_mul_of_nonneg_right (overlapMax_le ht hRN) hx0
    rw [← hu] at h3
    have h4 := mul_le_mul_of_nonneg_right hu1 hx0
    linarith only [h2, h3, h4]
  -- the normalization
  have hc : 1 - 2 * u ≤ (overlapMax q t A)⁻¹ * (overlapMax q t B)⁻¹ := by
    have h2 := overlapMax_le ht hA
    have h3 := overlapMax_le ht hB
    rw [← hu] at h2 h3
    have h4 := lt_of_lt_of_le zero_lt_one (one_le_overlapMax (q := q) ht A)
    have h5 := lt_of_lt_of_le zero_lt_one (one_le_overlapMax (q := q) ht B)
    have h6 : overlapMax q t A * overlapMax q t B ≤ (1 + u) * (1 + u) :=
      mul_le_mul h2 h3 h5.le (by linarith only [hu0])
    rw [← mul_inv, inv_eq_one_div, le_div_iff₀ (mul_pos h4 h5)]
    rcases le_or_gt (1 - 2 * u) 0 with h7 | h7
    · exact (mul_nonpos_of_nonpos_of_nonneg h7 (mul_pos h4 h5).le).trans zero_le_one
    · have h8 := mul_le_mul_of_nonneg_left h6 h7.le
      have h9 : (1 - 2 * u) * ((1 + u) * (1 + u)) = 1 - (3 * u ^ 2 + 2 * u ^ 3) := by ring
      have h10 : 0 ≤ 3 * u ^ 2 + 2 * u ^ 3 := by positivity
      linarith only [h8, h9, h10]
  have hc0 : 0 ≤ (overlapMax q t A)⁻¹ * (overlapMax q t B)⁻¹ :=
    mul_nonneg (inv_nonneg.2 (zero_le_one.trans (one_le_overlapMax ht A)))
      (inv_nonneg.2 (zero_le_one.trans (one_le_overlapMax ht B)))
  rw [← hρ, ← hx, ← hσ, hut]
  have h2 := mul_le_mul_of_nonneg_left hρσ hc0
  have h3 := mul_le_mul_of_nonneg_right hc hρ0
  have h4 := mul_le_mul_of_nonneg_left hρ2 hu0
  linarith only [h2, h3, h4]

/-! ## One pattern -/

variable (t α) in
/-- The contractions of the copy `r` with itself on the regions with a label. -/
def alignedAvg (r : Fin t) : (g : ℕ) → (ℕ → Finset (Fin n)) → (Fin g → Option (Fin t)) → MatA →ₗ[ℂ] MatA
  | 0, _, _ => LinearMap.id
  | g + 1, W, p => (if p 0 = none then LinearMap.id else pairOv t α (W 0) r) ∘ₗ
      alignedAvg r g (fun i => W (i + 1)) fun i => p i.succ

omit [Fintype α] [DecidableEq α] in
theorem alignedAvg_succ_none (r : Fin t) (g : ℕ) (W : ℕ → Finset (Fin n)) (p : Fin (g + 1) → Option (Fin t))
    (h : p 0 = none) (X : MatA) :
    alignedAvg t α r (g + 1) W p X = alignedAvg t α r g (fun i => W (i + 1)) (fun i => p i.succ) X := by
  rw [alignedAvg, ite_eq_left h]
  rfl

omit [Fintype α] [DecidableEq α] in
theorem alignedAvg_succ_some (r : Fin t) (g : ℕ) (W : ℕ → Finset (Fin n)) (p : Fin (g + 1) → Option (Fin t))
    (h : p 0 ≠ none) (X : MatA) :
    alignedAvg t α r (g + 1) W p X =
      pairOv t α (W 0) r (alignedAvg t α r g (fun i => W (i + 1)) (fun i => p i.succ) X) := by
  rw [alignedAvg, ite_eq_right h]
  rfl

/-- One contraction preserves positivity of the block matrix: rows of copy `r`, columns of copy `s`. -/
theorem gramTriple_colOv {A Z B : MatA} (h : Rqc.GramTriple A Z B) (g : Finset (Fin n)) (r s : Fin t) :
    Rqc.GramTriple (pairOv t α g r A) (colOv t α g r s Z) (pairOv t α g s B) := by
  have hc : (Fintype.card (↥g → Fin q) : ℂ)⁻¹ = (((Fintype.card (↥g → Fin q) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  have h1 : ∀ (r : Fin t) (A : MatA), pairOv t α g r A = (((Fintype.card (↥g → Fin q) : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ p : (↥g → Fin q) × (↥g → Fin q), refKron α (regionUnit (regionSplit g) r p.1 p.2) * A *
        (refKron α (regionUnit (regionSplit g) r p.1 p.2))ᴴ := fun r A => by
    rw [← hc]
    exact blockLift_kraus (fun M => regionPairProj_self_eq_sum (regionSplit g) r M) A
  have h2 : colOv t α g r s Z = (((Fintype.card (↥g → Fin q) : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ p : (↥g → Fin q) × (↥g → Fin q), refKron α (regionUnit (regionSplit g) r p.1 p.2) * Z *
        (refKron α (regionUnit (regionSplit g) s p.1 p.2))ᴴ := by
    rw [← hc]
    refine blockLift_kraus (fun M => ?_) Z
    rw [regionPairProj_eq_sum]
    simp only [conjTranspose_regionUnit]
  rw [h1 r A, h1 s B, h2]
  exact (h.kraus Finset.univ (fun p : (↥g → Fin q) × (↥g → Fin q) =>
    refKron α (regionUnit (regionSplit g) r p.1 p.2)) fun p => refKron α (regionUnit (regionSplit g) s p.1 p.2)).smul
      (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (↥g → Fin q))))

/-- The projection of a pattern is the off-diagonal block of a positive block matrix. -/
theorem exists_gramTriple_patProd {X : MatA} (hX : X.PosSemidef) (r : Fin t) : ∀ (g : ℕ) (W : ℕ → Finset (Fin n))
    (p : Fin g → Option (Fin t)), ∃ Z B : MatA, patProd g (fun i => alignOp t α (W i) r) p (vecE X) = vecE Z ∧
      Rqc.GramTriple (alignedAvg t α r g W p X) Z B ∧ hsRe B B ≤ hsRe X X
  | 0, W, p => ⟨X, X, rfl, Rqc.gramTriple_self hX, le_rfl⟩
  | g + 1, W, p => by
    obtain ⟨Z, B, h1, h2, h3⟩ := exists_gramTriple_patProd hX r g (fun i => W (i + 1)) fun i => p i.succ
    have h4 : patProd (g + 1) (fun i => alignOp t α (W i) r) p (vecE X) = vecE (alignMap t α (W 0) r (p 0) Z) := by
      rw [patProd_succ, mul_apply_eq_comp, h1, alignOp, Rqc.hsCLM_vecE]
    rcases hp : p 0 with _ | s
    · refine ⟨Z, B, ?_, ?_, h3⟩
      · rw [h4, hp]
        rfl
      · rw [alignedAvg_succ_none r g W p hp]
        exact h2
    · refine ⟨colOv t α (W 0) r s Z, pairOv t α (W 0) s B, ?_, ?_, ?_⟩
      · rw [h4, hp]
        rfl
      · rw [alignedAvg_succ_some r g W p (by rw [hp]; exact Option.some_ne_none s)]
        exact gramTriple_colOv h2 (W 0) r s
      · have hE : Rqc.IsHSProjection (pairOv (q := q) t α (W 0) s) := isHSProjection_colOv (W 0) s s
        exact ((Rqc.hsRe_proj_self hE B).trans_le (Rqc.hsRe_proj_le hE B)).trans h3

/-- **The weight of a pattern.** Its square is at most the squared norm after the copy `r` is contracted with itself on
the regions with a label, times that of `X`. There is no factor. -/
theorem sq_formAt_patProd_le (hq : 1 ≤ q) {X : MatA} (hX : X.PosSemidef) (r : Fin t) (g : ℕ) {W : ℕ → Finset (Fin n)}
    (hW : ∀ i j, i ≠ j → Disjoint (W i) (W j)) (p : Fin g → Option (Fin t)) :
    formAt (vecE X) (patProd g (fun i => labelOp t α (W i) r) p) ^ 2 ≤
      hsN (alignedAvg t α r g W p X) * hsN X := by
  obtain ⟨h0, h1⟩ := patProd_mono g (fun i => labelOp (q := q) t α (W i) r) (fun i => alignOp t α (W i) r) p
    (fun i a => (labelOp_bounds hq (W i) r a).1) (fun i a => (labelOp_bounds hq (W i) r a).2)
    (fun i j h a b => commute_labelOp (hW i j h) r a b) (fun i j h a b => commute_labelOp_alignOp (hW i j h) r a b)
    (fun i j h a b => commute_alignOp (hW i j h) r a b)
  have h2 := isStarProjection_patProd g (fun i => alignOp (q := q) t α (W i) r) p
    (fun i a => Rqc.IsHSProjection.isStarProjection_hsCLM (isHSProjection_alignMap (W i) r a))
    (fun i j h a b => commute_alignOp (hW i j h) r a b)
  obtain ⟨Z, B, h3, h4, h5⟩ := exists_gramTriple_patProd hX r g W p
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = patProd g (fun i => alignOp (q := q) t α (W i) r) p := ⟨_, rfl⟩
  rw [← hQ] at h1 h2 h3
  have h6 : formAt (vecE X) Q = hsRe Z Z := by
    have h7 : Q (vecE X) = Q (Q (vecE X)) := by
      rw [← mul_apply_eq_comp, h2.isIdempotentElem.eq]
    have h8 : ⟪vecE X, Q (Q (vecE X))⟫_ℂ = ⟪Q (vecE X), Q (vecE X)⟫_ℂ :=
      (h2.isSelfAdjoint.isSymmetric (vecE X) (Q (vecE X))).symm
    rw [formAt_apply, h7, h8, h3, Rqc.re_inner_vecE]
  have h7 : formAt (vecE X) (patProd g (fun i => labelOp t α (W i) r) p) ≤ hsRe Z Z := by
    rw [← h6, ← sub_nonneg, ← map_sub]
    exact formAt_nonneg _ (sub_nonneg.2 h1)
  refine (pow_le_pow_left₀ (formAt_nonneg _ h0) h7 2).trans (h4.sq_hsRe_le.trans ?_)
  exact mul_le_mul_of_nonneg_left h5 (Rqc.hsRe_self_nonneg _)

/-! ## The regions without a label -/

section FirstCopy

local notation "MatI" => Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ

/-- **One cluster**: a small set and one averaged block. -/
theorem posSemidef_cluster_sub (hq : 1 ≤ q) {S B : Finset (Fin n)} (hSB : Disjoint S B) {M : ℝ}
    (hS : (q : ℝ) ^ S.card ≤ M) {V : MatI} (hV : V.PosSemidef) (hfix : regionCE (t + 1) 0 α B V = V) :
    (((M ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) • pairOv (t + 1) α (S ∪ B) 0 V - V).PosSemidef := by
  have h1 := posSemidef_firstCopy_region_sub t α B hV hfix
  rw [pullMap_firstCopy_eq_pairOv, Rqc.real_smul_eq] at h1
  have hV1 := (isCondExp_pairOv_zero (q := q) (t := t) (α := α) B).posSemidef V hV
  have hU : pairOv (t + 1) α (S ∪ B) 0 V = pairOv (t + 1) α S 0 (pairOv (t + 1) α B 0 V) := colOv_union hSB 0 0 V
  rw [hU]
  obtain ⟨V1, hV1'⟩ : ∃ V1 : MatI, V1 = pairOv (t + 1) α B 0 V := ⟨_, rfl⟩
  rw [← hV1'] at h1 hV1 ⊢
  have h2 := posSemidef_smul_pairOv_sub hq S hV1
  have hV2 := (isCondExp_pairOv_zero (q := q) (t := t) (α := α) S).posSemidef V1 hV1
  obtain ⟨V2, hV2'⟩ : ∃ V2 : MatI, V2 = pairOv (t + 1) α S 0 V1 := ⟨_, rfl⟩
  rw [← hV2'] at h2 hV2 ⊢
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (2 * S.card * 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((t + 1 : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hQM : Q ≤ M ^ 2 := by
    have h3 : Q = ((q : ℝ) ^ S.card) ^ 2 := by rw [hQ]; ring
    rw [h3]
    exact pow_le_pow_left₀ (by positivity) hS 2
  rw [← hQ] at h2
  rw [← hD] at h1 ⊢
  have h3 := ((h2.smul (Complex.zero_le_real.2 hD0)).add h1).add
    (hV2.smul (Complex.zero_le_real.2 (mul_nonneg (sub_nonneg.2 hQM) hD0)))
  have h4 : ((M ^ 2 * D : ℝ) : ℂ) • V2 - V = (D : ℂ) • ((Q : ℂ) • V2 - V1) + ((D : ℂ) • V1 - V) +
      (((M ^ 2 - Q) * D : ℝ) : ℂ) • V2 := by
    push_cast
    module
  rw [h4]
  exact h3

/-- `W` is a cluster for `X`: the union of a small set and a block over which `X` is averaged. -/
def IsCluster (M : ℝ) (X : MatI) (W : Finset (Fin n)) : Prop :=
  ∃ S B : Finset (Fin n), W = S ∪ B ∧ Disjoint S B ∧ (q : ℝ) ^ S.card ≤ M ∧ regionCE (t + 1) 0 α B X = X

/-- **The clusters without a label** cost the factor `C = M² (t + 1)²` each. -/
theorem posSemidef_alignedAvg_sub (hq : 1 ≤ q) {X : MatI} (hX : X.PosSemidef) {M C : ℝ}
    (hC : C = M ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2) : ∀ (g : ℕ) (W : ℕ → Finset (Fin n)) (p : Fin g → Option (Fin (t + 1))),
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) → (∀ i < g, IsCluster M X (W i)) →
      (alignedAvg (t + 1) α 0 g W p X).PosSemidef ∧
        (Rqc.listComp (fun g => pairOv (t + 1) α g 0) (List.ofFn fun i : Fin g => W i) X).PosSemidef ∧
        (((C ^ (∑ i, if p i = none then 1 else 0) : ℝ) : ℂ) •
          Rqc.listComp (fun g => pairOv (t + 1) α g 0) (List.ofFn fun i : Fin g => W i) X -
            alignedAvg (t + 1) α 0 g W p X).PosSemidef
  | 0, W, p, _, _ => by
    refine ⟨hX, hX, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, Complex.ofReal_one, one_smul]
    change (X - X).PosSemidef
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  | g + 1, W, p, hW, hcl => by
    obtain ⟨hA, hV, hAV⟩ := posSemidef_alignedAvg_sub hq hX hC g (fun i => W (i + 1)) (fun i => p i.succ)
      (fun i j h => hW _ _ fun h' => h (Nat.succ_injective h')) fun i hi => hcl (i + 1) (Nat.succ_lt_succ hi)
    have hl : (List.ofFn fun i : Fin (g + 1) => W i) = W 0 :: List.ofFn fun i : Fin g => W (i + 1) := by
      rw [List.ofFn_succ]
      rfl
    rw [hl, Rqc.listComp_cons, Fin.sum_univ_succ]
    have hE := isCondExp_pairOv_zero (q := q) (t := t) (α := α) (W 0)
    have hC0 : 0 ≤ C := by rw [hC]; positivity
    obtain ⟨V, hVdef⟩ : ∃ V : MatI, V = Rqc.listComp (fun g => pairOv (t + 1) α g 0)
      (List.ofFn fun i : Fin g => W (i + 1)) X := ⟨_, rfl⟩
    obtain ⟨A, hAdef⟩ : ∃ A : MatI, A = alignedAvg (t + 1) α 0 g (fun i => W (i + 1)) (fun i => p i.succ) X := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ∑ i : Fin g, if p i.succ = none then 1 else 0 := ⟨_, rfl⟩
    have hVfix : ∀ B ⊆ W 0, regionCE (t + 1) 0 α B X = X → regionCE (t + 1) 0 α B V = V := fun B hB hBX => by
      rw [hVdef]
      refine regionCE_listComp_pairOv (fun g' hg' => ?_) hBX
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hg'
      exact (Finset.disjoint_of_subset_left hB (hW 0 (i + 1) (Nat.succ_ne_zero _).symm)).symm
    rw [← hVdef, ← hAdef, ← hk] at hAV
    rw [← hVdef] at hV ⊢
    rw [← hAdef] at hA
    rw [← hk]
    have hEV := hE.posSemidef V hV
    by_cases hp : p 0 = none
    · rw [alignedAvg_succ_none 0 g W p hp, ← hAdef, ite_eq_left hp]
      refine ⟨hA, hEV, ?_⟩
      obtain ⟨S, B, hWS, hSB, hS, hB⟩ := hcl 0 (Nat.succ_pos g)
      have h1 := posSemidef_cluster_sub hq hSB hS hV
        (hVfix B (by rw [hWS]; exact Finset.subset_union_right) hB)
      rw [← hC, ← hWS] at h1
      have h2 := (h1.smul (Complex.zero_le_real.2 (pow_nonneg hC0 k))).add hAV
      obtain ⟨V', hV'⟩ : ∃ V' : MatI, V' = pairOv (t + 1) α (W 0) 0 V := ⟨_, rfl⟩
      rw [← hV'] at h2 ⊢
      have h3 : ((C ^ (1 + k) : ℝ) : ℂ) • V' - A = ((C ^ k : ℝ) : ℂ) • ((C : ℂ) • V' - V) +
          (((C ^ k : ℝ) : ℂ) • V - A) := by
        rw [pow_add, pow_one]
        push_cast
        module
      rw [h3]
      exact h2
    · rw [alignedAvg_succ_some 0 g W p hp, ← hAdef, ite_eq_right hp, zero_add]
      refine ⟨hE.posSemidef A hA, hEV, ?_⟩
      have h1 := hE.posSemidef _ hAV
      rw [map_sub, map_smul] at h1
      exact h1

/-- **The price of averaging the first copy.** Let the sites be the disjoint union of a small set `S₀` and of the
clusters `W 0, …, W g`, and let the overlaps of the first copy on regions `R i ⊇ W i ∪ W (i + 1)` have a mean total
defect of at most `b`. Then the average of the first copy over all sites costs at most
`exp (2 lam (b + g / (t + 1))) (C² (t + 2) 2^g)²`. -/
theorem hsN_le_of_labels (hq : 1 ≤ q) {X : MatI} (hX : X.PosSemidef) {M C lam b : ℝ} {g : ℕ}
    {W R : ℕ → Finset (Fin n)} {S₀ : Finset (Fin n)} (hC : C = M ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2) (hM : 1 ≤ M)
    (hlam : 0 ≤ lam) (hlamC : C * ((t : ℝ) + 2) ≤ Real.exp lam)
    (hW : ∀ i j, i ≠ j → Disjoint (W i) (W j)) (hcl : ∀ i < g + 1, IsCluster M X (W i))
    (hbig : ∀ i < g + 1, 4 * (t + 1) ^ 2 ≤ Fintype.card (↥(W i) → Fin q)) (hS₀ : (q : ℝ) ^ S₀.card ≤ M)
    (hP : ValidP (S₀ :: List.ofFn fun i : Fin (g + 1) => W i)) (hR : ∀ i < g, W i ∪ W (i + 1) ⊆ R i)
    (hRbig : ∀ i < g, 4 * (t + 1) ^ 2 ≤ Fintype.card (↥(R i) → Fin q))
    (hb : ∑ i ∈ Finset.range g, (hsN X - hsRe X (rowOv (t + 1) α (R i) 0 X)) ≤ b * hsN X) :
    hsN X ≤ (Real.exp (lam * (b + g / ((t : ℝ) + 1))) * (C ^ 2 * (((t : ℝ) + 2) * 2 ^ g))) ^ 2 *
      hsN (Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 ((Fin t → Reg n q) × α)) X) := by
  obtain ⟨D, hD⟩ : ∃ D, D = hsN (Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 ((Fin t → Reg n q) × α)) X) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = hsN X := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact hsN_nonneg _
  have hx0 : 0 ≤ x := by rw [hx]; exact hsN_nonneg _
  have hxv : ‖vecE X‖ ^ 2 = x := by rw [norm_vecE_sq, hx]
  have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := Nat.cast_succ t
  have hC1 : 1 ≤ C := by
    rw [hC]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) (one_le_pow₀ ?_)
    exact Nat.one_le_cast.2 (Nat.succ_pos t)
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  -- the weight of one pattern
  have hpat : ∀ p : Fin (g + 1) → Option (Fin (t + 1)),
      formAt (vecE X) (patProd (g + 1) (fun i => labelOp (t + 1) α (W i) 0) p) ≤
        (Real.sqrt (x * D) * C ^ 2) * C ^ breaks p := fun p => by
    obtain ⟨hA, hV, hAV⟩ := posSemidef_alignedAvg_sub hq hX hC (g + 1) W p hW hcl
    have h1 := sq_formAt_patProd_le hq hX 0 (g + 1) hW p
    obtain ⟨V, hVdef⟩ : ∃ V : MatI, V = Rqc.listComp (fun g => pairOv (t + 1) α g 0)
      (List.ofFn fun i : Fin (g + 1) => W i) X := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ∑ i : Fin (g + 1), if p i = none then 1 else 0 := ⟨_, rfl⟩
    rw [← hVdef] at hV
    rw [← hVdef, ← hk] at hAV
    have hDV : hsN (pairOv (t + 1) α S₀ 0 V) = D := by
      rw [hD, pullMap_haarCE_eq_listComp hP, Rqc.listComp_cons, ← hVdef]
    have h2 := posSemidef_smul_pairOv_sub hq S₀ hV
    have hV2 := (isCondExp_pairOv_zero (q := q) (t := t) (α := α) S₀).posSemidef V hV
    obtain ⟨V', hV'⟩ : ∃ V' : MatI, V' = pairOv (t + 1) α S₀ 0 V := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (2 * S₀.card * 1) := ⟨_, rfl⟩
    rw [← hV'] at h2 hV2 hDV
    rw [← hQ] at h2
    have hQC : Q ≤ C := by
      have h3 : Q = ((q : ℝ) ^ S₀.card) ^ 2 := by rw [hQ]; ring
      rw [h3, hC]
      refine (pow_le_pow_left₀ (by positivity) hS₀ 2).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_))
      exact Nat.one_le_cast.2 (Nat.succ_pos t)
    have h3 : hsN (alignedAvg (t + 1) α 0 (g + 1) W p X) ≤ (C ^ (k + 1)) ^ 2 * D := by
      have h4 : ∀ (c : ℝ) (Z : MatI), hsN ((c : ℂ) • Z) = c ^ 2 * hsN Z := fun c Z => by
        change hsRe _ _ = _ * hsRe _ _
        rw [Rqc.hsRe_smul_left, Rqc.hsRe_smul_right]
        ring
      rw [← hDV, ← h4]
      refine hsN_le_of_sub hA (hV2.smul (Complex.zero_le_real.2 (pow_nonneg hC0 _))) ?_
      have h5 := (hAV.add (h2.smul (Complex.zero_le_real.2 (pow_nonneg hC0 k)))).add
        (hV2.smul (Complex.zero_le_real.2 (mul_nonneg (pow_nonneg hC0 k) (sub_nonneg.2 hQC))))
      have h6 : ((C ^ (k + 1) : ℝ) : ℂ) • V' - alignedAvg (t + 1) α 0 (g + 1) W p X =
          (((C ^ k : ℝ) : ℂ) • V - alignedAvg (t + 1) α 0 (g + 1) W p X) +
            ((C ^ k : ℝ) : ℂ) • ((Q : ℂ) • V' - V) + ((C ^ k * (C - Q) : ℝ) : ℂ) • V' := by
        rw [pow_succ]
        push_cast
        module
      rw [h6]
      exact h5
    have h4 : C ^ (k + 1) ≤ C ^ 2 * C ^ breaks p := by
      rw [← pow_add]
      refine pow_le_pow_right₀ hC1 ?_
      have h5 := sum_none_le p
      rw [← hk] at h5
      omega
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    calc formAt (vecE X) (patProd (g + 1) (fun i => labelOp (t + 1) α (W i) 0) p) ^ 2 ≤
          hsN (alignedAvg (t + 1) α 0 (g + 1) W p X) * hsN X := h1
      _ ≤ (C ^ (k + 1)) ^ 2 * D * x := by
          rw [← hx]
          exact mul_le_mul_of_nonneg_right h3 hx0
      _ ≤ (C ^ 2 * C ^ breaks p) ^ 2 * D * x := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hD0) hx0
          exact pow_le_pow_left₀ (by positivity) h4 2
      _ = (Real.sqrt (x * D) * C ^ 2 * C ^ breaks p) ^ 2 := by
          rw [mul_assoc (Real.sqrt _), mul_pow (Real.sqrt _), Real.sq_sqrt (mul_nonneg hx0 hD0)]
          ring
  -- the breaks
  have hbreak : ∑ i ∈ Finset.range g, (‖vecE X‖ ^ 2 - ∑ s : Fin (t + 1), formAt (vecE X)
      (labelOp (t + 1) α (W i) 0 (some s) * labelOp (t + 1) α (W (i + 1)) 0 (some s))) ≤
      (b + g / ((t : ℝ) + 1)) * ‖vecE X‖ ^ 2 := by
    rw [hxv]
    have h1 : ∀ i ∈ Finset.range g, x - ∑ s : Fin (t + 1), formAt (vecE X)
        (labelOp (t + 1) α (W i) 0 (some s) * labelOp (t + 1) α (W (i + 1)) 0 (some s)) ≤
        (x - hsRe X (rowOv (t + 1) α (R i) 0 X)) + 1 / ((t : ℝ) + 1) * x := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have h2 := le_sum_formAt_labelOp (hW i (i + 1) (Nat.succ_ne_self i).symm) (hR i hi')
        (hbig i (Nat.lt_succ_of_lt hi')) (hbig (i + 1) (Nat.succ_lt_succ hi')) (hRbig i hi') 0 X
      have h3 : hsRe X X = x := hx.symm
      rw [h3, hcast] at h2
      linarith only [h2]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hx] at hb
    refine (add_le_add hb le_rfl).trans (le_of_eq ?_)
    ring
  have hcard : (t : ℝ) + 2 = Fintype.card (Option (Fin (t + 1))) := by
    rw [Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  have hmain := norm_sq_le_of_patterns (E := fun i => labelOp (q := q) (t + 1) α (W i) 0)
    (fun i a => (labelOp_bounds hq (W i) 0 a).1) (fun i => sum_labelOp (W i) 0)
    (fun i j h a b => commute_labelOp (hW i j h) 0 a b) (vecE X) hcard hlam (S := Real.sqrt (x * D) * C ^ 2)
    (by positivity) hC0 hbreak hpat hlamC
  rw [hxv] at hmain
  rw [← hD, ← hx]
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (lam * (b + g / ((t : ℝ) + 1))) * (C ^ 2 * (((t : ℝ) + 2) * 2 ^ g)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [← hK]
  have h1 : x ≤ Real.sqrt (x * D) * K := by
    refine hmain.trans (le_of_eq ?_)
    rw [hK]
    ring
  rcases hx0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h2 : x * x ≤ x * (K ^ 2 * D) := by
      calc x * x ≤ (Real.sqrt (x * D) * K) * (Real.sqrt (x * D) * K) := mul_self_le_mul_self hx0 h1
        _ = Real.sqrt (x * D) ^ 2 * K ^ 2 := by ring
        _ = x * (K ^ 2 * D) := by
            rw [Real.sq_sqrt (mul_nonneg hx0 hD0)]
            ring
    exact le_of_mul_le_mul_left h2 h0

end FirstCopy

end StrongKDesign

end
