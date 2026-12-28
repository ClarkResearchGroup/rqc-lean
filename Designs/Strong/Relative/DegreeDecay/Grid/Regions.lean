import Designs.Strong.Relative.DegreeDecay.Grid.Line
import Designs.Strong.Relative.DegreeDecay.Grid.RowsColumns

/-!
# The projections of sets of sites

For a set `B` of sites and a row copy `r`, `rowP q r B` is the projection `rowProj` of `B`, as an operator on the Hilbert
space of operators on `t` copies, and `pairP q r s B` is the contraction `regionPairProj` of `B` between the row copy `r`
and the column copy `s`. The contraction of a disjoint union is the product of the contractions, and `rowP` is close to
the sum of the `pairP` over `s`. So the estimate `norm_rows_mul_columns_sub_le` applies to a rectangle of sites.

## Main results

* `rowProj_edgeT_comm`: `rowProj` of `B` commutes with the average over a gate inside `B` or outside `B`;
* `pairP_biUnion`: the contraction of a disjoint union;
* `norm_sum_pairP_sub_rowP_le`: `‖∑ s, pairP q r s B - rowP q r B‖ ≤ t / q^|B|`;
* **`norm_rowP_rows_columns_le`**: for a rectangle of sites with `ℓ` columns and at least as many rows, the product of the
  projections of the rows and of the columns is within `5 ℓ t² (9/10)^ℓ` of the projection of the rectangle.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign.GridDecay

open StrongDesign hiding Experiment embedGate
open Rqc hiding Reg UG embedGate
open Rqc.Weingarten
open PathGap (Op)

/-! ## Norms of maps on operators -/

section Norms

variable {ι : Type*} [Fintype ι]

/-- The operators on the Hilbert space of matrices indexed by `ι`. -/
abbrev HSOp (ι : Type*) [Fintype ι] := EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι)

theorem norm_one_hsOp_le : ‖(1 : HSOp ι)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

theorem norm_hsCLM_le {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ X, hsRe (E X) (E X) ≤ η ^ 2 * hsRe X X) : ‖hsCLM E‖ ≤ η :=
  ContinuousLinearMap.opNorm_le_bound _ hη fun x => by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    rw [hsCLM_vecE, norm_vecE_le_iff hη]
    exact h X

theorem norm_hsCLM_proj_le {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E) : ‖hsCLM E‖ ≤ 1 :=
  norm_hsCLM_le zero_le_one fun X => by
    rw [one_pow, one_mul, hsRe_proj_self hE]
    exact hsRe_proj_le hE X

end Norms

/-! ## Gates and regions -/

section Gates

variable {n q t : ℕ}

/-- The two sites of an edge, as an embedding of a chain of two sites. -/
def edgeEmb (e : Edge n) : Fin 2 ↪ Fin n where
  toFun := ![e.1.1, e.1.2]
  inj' i i' h := by
    fin_cases i <;> fin_cases i'
    · rfl
    · exact absurd h e.2
    · exact absurd h e.2.symm
    · rfl

theorem mem_map_edgeEmb {e : Edge n} {k : Fin n} (hk : k ∈ Finset.univ.map (edgeEmb e)) : k = e.1.1 ∨ k = e.1.2 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hk
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The contraction of a region commutes with the average over a gate** whose sites are both in the region or both
outside it. -/
theorem regionPairProj_edgeT_comm {B : Finset (Fin n)} {e : Edge n}
    (he : (e.1.1 ∈ B ∧ e.1.2 ∈ B) ∨ (e.1.1 ∉ B ∧ e.1.2 ∉ B)) (r s : Fin t) (X : Op n q t) :
    regionPairProj (splitReg B q) r s (PermSpaces.edgeT q t e X) =
      PermSpaces.edgeT q t e (regionPairProj (splitReg B q) r s X) := by
  have hg : ∀ u : UG (Fin q × Fin q), StrongDesign.embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ∈
      Matrix.unitaryGroup (Reg n q) ℂ := fun u => (gateRep e u).2
  -- a gate on the edge acts on the matrices of the region as conjugation by a unitary of the region
  have key : ∀ u : UG (Fin q × Fin q), ∃ v ∈ Matrix.unitaryGroup (SiteReg B q) ℂ, ∀ M,
      StrongDesign.embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * embFst (splitReg B q) M *
          (StrongDesign.embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))ᴴ =
        embFst (splitReg B q) (v * M * vᴴ) := by
    intro u
    let w : UGι (SiteReg (Finset.univ.map (edgeEmb e)) q) :=
      ⟨_, reindex_mem_unitary (PathGap.blockConfEquiv (edgeEmb e) q) (PathGap.gateAt_mem_unitaryGroup (n := 2) 0 u)⟩
    have hw : embFst (splitReg (Finset.univ.map (edgeEmb e)) q)
        (w : Matrix (SiteReg (Finset.univ.map (edgeEmb e)) q) (SiteReg (Finset.univ.map (edgeEmb e)) q) ℂ) =
        StrongDesign.embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :=
      (embedGate_eq_embedBlock (edgeEmb e) (i := (0 : Fin (2 - 1))) rfl rfl _).symm
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hsub : Finset.univ.map (edgeEmb e) ⊆ B := fun k hk => by
        rcases mem_map_edgeEmb hk with rfl | rfl
        · exact h1
        · exact h2
      obtain ⟨v, hv⟩ := exists_embFst_splitReg_eq_of_subset hsub w
      refine ⟨v, v.2, fun M => ?_⟩
      rw [← hw, ← hv, ← embFst_conjTranspose, ← embFst_mul, ← embFst_mul]
    · have hdisj : Disjoint (Finset.univ.map (edgeEmb e)) B := Finset.disjoint_left.2 fun k hk hk' => by
        rcases mem_map_edgeEmb hk with rfl | rfl
        · exact h1 hk'
        · exact h2 hk'
      refine ⟨1, one_mem _, fun M => ?_⟩
      rw [← hw, (commute_embFst_splitReg hdisj _ M).eq, hw, Matrix.mul_assoc,
        mul_conjTranspose_self_of_mem_unitaryGroup (hg u), Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
  exact map_groupTwirl (haar (Fin q × Fin q)) (π := (rCopyRep t (Reg n q)).comp (gateRep e))
    (σ := (rCopyRep t (Reg n q)).comp (gateRep e)) (regionPairProj (splitReg B q) r s)
    (fun u Y => by
      obtain ⟨v, hv, h⟩ := key u
      exact regionPairProj_conj (hg u) hv h r s Y) X

theorem isHSProjection_edgeT (e : Edge n) : IsHSProjection (PermSpaces.edgeT q t e) := isHSProjection_groupTwirl _ _

/-- **`rowProj` of a region commutes with the average over a gate** whose sites are both in the region or both outside
it. -/
theorem rowProj_edgeT_comm {B : Finset (Fin n)} {e : Edge n}
    (he : (e.1.1 ∈ B ∧ e.1.2 ∈ B) ∨ (e.1.1 ∉ B ∧ e.1.2 ∉ B)) (r : Fin t) (X : Op n q t) :
    rowProj (splitReg B q) r (PermSpaces.edgeT q t e X) = PermSpaces.edgeT q t e (rowProj (splitReg B q) r X) :=
  hsProj_comm_of_ker (Ω' := fun _ : Unit => PermSpaces.edgeT q t e)
    (fun s => isHSProjection_regionPairProj (splitReg B q) r s) (isHSProjection_rowProj (splitReg B q) r)
    (isHSProjection_edgeT e) (rowProj_eq_zero_iff (splitReg B q) r)
    (fun _ => ⟨fun h _ => h, fun h => h ()⟩) (fun s _ X => regionPairProj_edgeT_comm he r s X) X

end Gates

/-! ## The projections as operators -/

section Regions

variable {n t : ℕ} (q : ℕ) (r : Fin t)

/-- The projection `rowProj` of the sites `B`, on the Hilbert space of operators on `t` copies. -/
def rowP (B : Finset (Fin n)) : HSOp (Fin t → Reg n q) := hsCLM (rowProj (splitReg B q) r)

/-- The contraction of the sites `B` between the row copy `r` and the column copy `s`. -/
def pairP (s : Fin t) (B : Finset (Fin n)) : HSOp (Fin t → Reg n q) := hsCLM (regionPairProj (splitReg B q) r s)

theorem rowP_vecE (B : Finset (Fin n)) (X : Op n q t) : rowP q r B (vecE X) = vecE (rowProj (splitReg B q) r X) :=
  hsCLM_vecE _ X

theorem norm_rowP_le (B : Finset (Fin n)) : ‖rowP q r B‖ ≤ 1 := norm_hsCLM_proj_le (isHSProjection_rowProj _ r)

theorem norm_pairP_le (s : Fin t) (B : Finset (Fin n)) : ‖pairP q r s B‖ ≤ 1 :=
  norm_hsCLM_proj_le (isHSProjection_regionPairProj _ r s)

theorem commute_pairP (s s' : Fin t) {B B' : Finset (Fin n)} (h : Disjoint B B') :
    Commute (pairP q r s B) (pairP q r s' B') :=
  commute_hsCLM (regionPairProj_comm_of_commute (commute_embFst_splitReg h) r s r s')

theorem commute_rowP {B B' : Finset (Fin n)} (h : Disjoint B B') : Commute (rowP q r B) (rowP q r B') :=
  commute_hsCLM (rowProj_sites_comm h r)

theorem commute_rowP_pairP (s : Fin t) {B B' : Finset (Fin n)} (h : Disjoint B B') :
    Commute (rowP q r B) (pairP q r s B') :=
  commute_hsCLM fun X => hsProj_comm_of_ker (Ω' := fun _ : Unit => regionPairProj (splitReg B' q) r s)
    (fun s => isHSProjection_regionPairProj (splitReg B q) r s) (isHSProjection_rowProj (splitReg B q) r)
    (isHSProjection_regionPairProj (splitReg B' q) r s) (rowProj_eq_zero_iff (splitReg B q) r)
    (fun _ => ⟨fun h _ => h, fun h => h ()⟩)
    (fun s' _ X => regionPairProj_comm_of_commute (commute_embFst_splitReg h) r s' r s X) X

/-- `rowP` fixes the range of `pairP`. -/
theorem rowP_mul_pairP (s : Fin t) (B : Finset (Fin n)) : rowP q r B * pairP q r s B = pairP q r s B := by
  rw [rowP, pairP, ← hsCLM_comp]
  congr 1
  exact LinearMap.ext fun X => hsProj_comp_eq_of_ker_le (isHSProjection_rowProj (splitReg B q) r)
    (isHSProjection_regionPairProj (splitReg B q) r s) (fun Y hY => (rowProj_eq_zero_iff _ r Y).1 hY s) X

/-- Contractions of the same region with two different column copies. -/
theorem norm_pairP_mul_le {s s' : Fin t} (h : s ≠ s') (B : Finset (Fin n)) :
    ‖pairP q r s B * pairP q r s' B‖ ≤ 1 / (q : ℝ) ^ B.card := by
  rw [pairP, pairP, ← hsCLM_comp]
  refine norm_hsCLM_le (by positivity) fun X => ?_
  have h1 := hsRe_regionPairProj_comp_le (splitReg B q) r h X
  rw [card_SiteReg, Nat.cast_pow] at h1
  exact h1

/-- **`rowP` is close to the sum of the contractions** over the column copies. -/
theorem norm_sum_pairP_sub_rowP_le (B : Finset (Fin n)) :
    ‖∑ s, pairP q r s B - rowP q r B‖ ≤ t * (1 / (q : ℝ) ^ B.card) := by
  have hδ : 0 ≤ 1 / (q : ℝ) ^ B.card := by positivity
  have he0 : 0 ≤ t * (1 / (q : ℝ) ^ B.card) := mul_nonneg (Nat.cast_nonneg t) hδ
  refine ContinuousLinearMap.opNorm_le_bound _ he0 fun x => ?_
  obtain ⟨X, rfl⟩ := vecE.surjective x
  have e1 : (∑ s, pairP q r s B - rowP q r B) (vecE X) =
      vecE (∑ s, regionPairProj (splitReg B q) r s X - rowProj (splitReg B q) r X) := by
    rw [_root_.sub_apply, _root_.sum_apply, map_sub, map_sum, rowP_vecE]
    congr 1
    exact Finset.sum_congr rfl fun s _ => hsCLM_vecE _ X
  rw [e1, norm_vecE_le_iff he0]
  refine hsRe_sum_proj_sub_le (fun s => isHSProjection_regionPairProj (splitReg B q) r s)
    (isHSProjection_rowProj (splitReg B q) r) (rowProj_eq_zero_iff (splitReg B q) r) hδ (fun s s' h Y => ?_) he0 ?_ X
  · have h1 := hsRe_regionPairProj_comp_le (splitReg B q) r h Y
    rw [card_SiteReg, Nat.cast_pow] at h1
    exact h1
  · rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by linarith only) hδ

/-- The contraction of the union of two disjoint sets of sites. -/
theorem pairP_union (s : Fin t) {S T : Finset (Fin n)} (h : Disjoint S T) :
    pairP q r s (S ∪ T) = pairP q r s S * pairP q r s T := by
  rw [pairP, pairP, pairP, ← hsCLM_comp,
    regionPairProj_congr (e' := unionSplit h q) (unionReg h q) (fun M => (embFst_unionSplit h M).symm) r s]
  congr 1
  exact LinearMap.ext fun X => regionPairProj_union (embFst_unionSplit_kronecker h) r s X

/-- **The contraction of a disjoint union** is the product of the contractions. -/
theorem pairP_biUnion (s : Fin t) : ∀ {M : ℕ} (B : Fin (M + 1) → Finset (Fin n)),
    (∀ a a', a ≠ a' → Disjoint (B a) (B a')) → pairP q r s (Finset.univ.biUnion B) = finProd fun a => pairP q r s (B a)
  | 0, B, _ => by
    have h : Finset.univ.biUnion B = B 0 := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => by rwa [Subsingleton.elim i 0] at hi, fun h => ⟨0, h⟩⟩
    rw [h, finProd_succ, finProd_zero, mul_one]
  | M + 1, B, hB => by
    have h : Finset.univ.biUnion B = B 0 ∪ Finset.univ.biUnion fun a : Fin (M + 1) => B a.succ := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Fin.exists_fin_succ]
    have hd : Disjoint (B 0) (Finset.univ.biUnion fun a : Fin (M + 1) => B a.succ) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun a _ => hB 0 a.succ (Fin.succ_ne_zero a).symm
    rw [h, pairP_union q r s hd, finProd_succ, pairP_biUnion s (fun a : Fin (M + 1) => B a.succ)
      fun a a' ha => hB _ _ fun h' => ha (Fin.succ_injective _ h')]

/-- **Rows and columns of a rectangle of sites.** Let `g a b` be different sites for different `(a, b)`, `a < M`, `b < ℓ`,
with `1 ≤ ℓ ≤ M`. If `5 t ≤ (6/5)^ℓ` and `ℓ t (9/10)^ℓ ≤ 1`, then the product of the projections of the rows and of the
columns is within `5 ℓ t² (9/10)^ℓ` of the projection of the rectangle. -/
theorem norm_rowP_rows_columns_le (hq : 2 ≤ q) {M ℓ : ℕ} (g : Fin M → Fin ℓ → Fin n)
    (hg : ∀ a a' b b', g a b = g a' b' → a = a' ∧ b = b') (hℓ : 1 ≤ ℓ) (hℓM : ℓ ≤ M)
    (ht : 5 * (t : ℝ) ≤ (6 / 5) ^ ℓ) (hsmall : (ℓ : ℝ) * (t * (9 / 10) ^ ℓ) ≤ 1) :
    ‖finProd (fun a => rowP q r (Finset.univ.biUnion fun b => {g a b})) *
          finProd (fun b => rowP q r (Finset.univ.biUnion fun a => {g a b})) -
        rowP q r (Finset.univ.biUnion fun a => Finset.univ.biUnion fun b => {g a b})‖ ≤
      5 * (ℓ * t ^ 2 * (9 / 10) ^ ℓ) := by
  have ht1 : 1 ≤ t := r.pos
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  -- the error of `norm_sum_pairP_sub_rowP_le` for a set of at least `ℓ` sites
  have herr : ∀ B : Finset (Fin n), ℓ ≤ B.card → t * (1 / (q : ℝ) ^ B.card) ≤ t * (3 / 4) ^ ℓ := fun B hB => by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t)
    calc 1 / (q : ℝ) ^ B.card = (1 / (q : ℝ)) ^ B.card := by rw [one_div, one_div, inv_pow]
      _ ≤ (3 / 4) ^ B.card := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [div_le_iff₀ (by linarith only [hq'])]
          linarith only [hq']
      _ ≤ (3 / 4) ^ ℓ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hB
  have hrow : ∀ a, ℓ ≤ (Finset.univ.biUnion fun b => {g a b}).card := fun a => by
    rw [Finset.biUnion_singleton, Finset.card_image_of_injective _ fun b b' h => (hg a a b b' h).2, Finset.card_univ,
      Fintype.card_fin]
  have hcol : ∀ b, ℓ ≤ (Finset.univ.biUnion fun a => {g a b}).card := fun b => by
    rw [Finset.biUnion_singleton, Finset.card_image_of_injective _ fun a a' h => (hg a a' b b h).1, Finset.card_univ,
      Fintype.card_fin]
    exact hℓM
  have hall : ℓ ≤ (Finset.univ.biUnion fun a => Finset.univ.biUnion fun b => {g a b}).card :=
    (hrow ⟨0, by omega⟩).trans (Finset.card_le_card
      (Finset.subset_biUnion_of_mem (fun a => Finset.univ.biUnion fun b => {g a b}) (Finset.mem_univ _)))
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  have hd1 : ∀ a a' b b', a ≠ a' ∨ b ≠ b' → Disjoint ({g a b} : Finset (Fin n)) {g a' b'} := fun a a' b b' h =>
    Finset.disjoint_singleton.2 fun h' => h.elim (fun h1 => h1 (hg _ _ _ _ h').1) fun h1 => h1 (hg _ _ _ _ h').2
  have hrowP : ∀ a s, finProd (fun b => pairP q r s {g a b}) = pairP q r s (Finset.univ.biUnion fun b => {g a b}) :=
    fun a s => (pairP_biUnion q r s (fun b => {g a b}) fun b b' h => hd1 a a b b' (Or.inr h)).symm
  have hcolP : ∀ b s, finProd (fun a => pairP q r s {g a b}) = pairP q r s (Finset.univ.biUnion fun a => {g a b}) :=
    fun b s => (pairP_biUnion q r s (fun a => {g a b}) fun a a' h => hd1 a a' b b (Or.inl h)).symm
  have hallP : ∀ s, finProd (fun a => finProd fun b => pairP q r s {g a b}) =
      pairP q r s (Finset.univ.biUnion fun a => Finset.univ.biUnion fun b => {g a b}) := fun s => by
    simp only [hrowP]
    refine (pairP_biUnion q r s (fun a => Finset.univ.biUnion fun b => {g a b}) fun a a' h => ?_).symm
    exact (Finset.disjoint_biUnion_left _ _ _).2 fun b _ => (Finset.disjoint_biUnion_right _ _ _).2 fun b' _ =>
      hd1 a a' b b' (Or.inl h)
  refine norm_rows_mul_columns_sub_le (ω := fun a b s => pairP q r s {g a b}) (e := t * (3 / 4) ^ (ℓ + 1))
    norm_one_hsOp_le (fun a b s => norm_pairP_le q r s _) (fun a a' b b' s s' h => commute_pairP q r s s' (hd1 a a' b b' h))
    (fun a b s s' h => ?_) (fun a => norm_rowP_le q r _) (fun a => ?_) (fun a s => ?_) (fun a a' b s h => ?_)
    (fun b => norm_rowP_le q r _) (fun b => ?_) ?_ le_rfl hℓ hℓM ht1 ht hsmall
  · refine (norm_pairP_mul_le q r h _).trans ?_
    rw [Finset.card_singleton, pow_one]
    exact one_div_le_one_div_of_le two_pos hq'
  · simp only [hrowP]
    exact (norm_sum_pairP_sub_rowP_le q r _).trans (herr _ (hrow a))
  · simp only [hrowP]
    exact rowP_mul_pairP q r s _
  · exact commute_rowP_pairP q r s ((Finset.disjoint_biUnion_left _ _ _).2 fun b' _ => hd1 a a' b' b (Or.inl h))
  · simp only [hcolP]
    exact (norm_sum_pairP_sub_rowP_le q r _).trans (herr _ (hcol b))
  · simp only [hallP]
    exact (norm_sum_pairP_sub_rowP_le q r _).trans (herr _ hall)

end Regions

end StrongKDesign.GridDecay

end
