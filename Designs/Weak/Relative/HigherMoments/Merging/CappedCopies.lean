import Designs.Weak.Relative.HigherMoments.Merging.LowerCopies

/-!
# Removing copies from a partition with several large blocks

`hsN_partCE_add_le` (`Merging/LowerCopies.lean`) removes `h` of `h + t` copies for a partition with one large block `B`,
at the price `q^(2 h |Bᶜ|)`: every site outside of `B` costs a constant factor per copy. Here a block `A ≠ B` costs only
`min(|A|, m)` such factors, where `q^m ≥ 2 k²`.

## Main results

* `restCap m B P`: the sum of `min(|A|, m)` over the blocks `A ≠ B` of `P`.
* `partCE_cpLe_headTail_list`: the twirls of several large blocks in all copies are at most a constant times the product
  of the same twirls of the first `h` copies and of the last `t` copies.
* `partCE_head_cpLe_haar`: in the first `h` copies the twirls of several large blocks are at most a constant times the
  global twirl; every block costs a constant that does not depend on its size, and every site outside of all of them
  costs a constant factor per copy.
* `hsN_partCE_large_le`: the resulting inequality for the squared norms after the twirls of the large blocks.
* **`exists_removal_const`**: `‖E_P Z‖² ≤ exp (C τ h) ‖E_P (dropCopies Z)‖²` for `Z ⪰ 0` on `h + t ≤ k` copies, if
  `h + t ≤ τ h`, `2 k² ≤ q^m`, `2 k² ≤ q^|B|` and `restCap m B P ≤ τ`. `C` depends on `q` only.

**Proof idea.** Call a block large if it has at least `m` sites, or if it is `B`. The twirl of a large block in all
copies is at most `3 (h + t choose h)` times independent twirls of the block in the first `h` and in the last `t` copies
(`Rqc.Weingarten.regionTwirl_cpLe_split`). In the first `h` copies the twirls of the large blocks compose to at most
`κ^(number - 1)` times the twirl of their union (`relIdx_partCE_comp_cpLe`), and this is at most `2 q^(2 h s)` times the
global twirl, where `s` is the number of sites in small blocks (`Rqc.Weingarten.regionTwirl_cpLe_extend`). The
logarithms of the binomial coefficient and of `κ` are at most of order `h log (2k)`, hence of order `h m`. The small
blocks are not changed.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The sum of `min(|A|, m)` over the blocks `A` of `P` other than `B`. -/
def restCap (m : ℕ) (B : Finset (Fin n)) (P : List (Finset (Fin n))) : ℕ := ((P.erase B).map fun A => min A.card m).sum

/-! ## Pull-backs and the completely positive order -/

section Pull

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem headTail_pullMap_eq_comp (e : κ ≃ ι) (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Rqc.pullMap e E = Rqc.reindexL e.symm ∘ₗ E ∘ₗ Rqc.reindexL e := by
  refine LinearMap.ext fun Y => ?_
  rw [Rqc.pullMap_apply, LinearMap.comp_apply, LinearMap.comp_apply, Rqc.reindexL_apply, Rqc.reindexL_apply]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The pull-back of a completely positive map along a relabelling is completely positive. -/
theorem headTail_isCP_pullMap (e : κ ≃ ι) {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : Rqc.IsCP E) :
    Rqc.IsCP (Rqc.pullMap e E) := by
  rw [headTail_pullMap_eq_comp]
  exact (Rqc.isCP_reindexL _).comp (h.comp (Rqc.isCP_reindexL _))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The pull-back along a relabelling preserves an inequality `A ≤ c B` in completely positive order. -/
theorem headTail_cpLe_pullMap (e : κ ≃ ι) {A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {c : ℂ}
    (h : Rqc.CPLe A (c • B)) : Rqc.CPLe (Rqc.pullMap e A) (c • Rqc.pullMap e B) := by
  rw [headTail_pullMap_eq_comp, headTail_pullMap_eq_comp, ← LinearMap.comp_smul, ← LinearMap.smul_comp]
  exact (h.comp_right (Rqc.isCP_reindexL e)).comp_left (Rqc.isCP_reindexL e.symm)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem headTail_pullMap_id (e : κ ≃ ι) :
    Rqc.pullMap e (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.id := by
  refine LinearMap.ext fun Y => Matrix.ext fun i j => ?_
  simp [Rqc.pullMap_apply]

end Pull

/-! ## Several large blocks in the completely positive order -/

section HeadTail

variable (h t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

local notation "MatI" => Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ
local notation "RefT" => ((Fin t → Reg n q) × α)
local notation "RefH" => ((Fin h → Reg n q) × α)
local notation "PH" => Rqc.pullMap (headCopiesEquiv (n := n) (q := q) h t α)
local notation "PT" => Rqc.pullMap (tailCopiesEquiv (n := n) (q := q) h t α)

/-- The products of the block twirls along a concatenation of two lists. -/
theorem partCE_append_apply (r : ℕ) (β : Type*) [Fintype β] [DecidableEq β] (S L : List (Finset (Fin n)))
    (X : Matrix (PReg n q r 0 × β) (PReg n q r 0 × β) ℂ) :
    partCE r β (S ++ L) X = partCE r β L (partCE r β S X) := by
  induction S generalizing X with
  | nil => rfl
  | cons A S ih => rw [List.cons_append, siteTw_partCE_cons, ih, siteTw_partCE_cons]

theorem isCP_partCE (r : ℕ) (β : Type*) [Fintype β] [DecidableEq β] (L : List (Finset (Fin n))) :
    Rqc.IsCP (partCE (q := q) r β L) :=
  isCP_ceComp (fun _ => Rqc.isCP_groupTwirl _ _) L

/-- The twirl of `A` in the first `h` copies commutes with that of `A'` in the last `t` copies. -/
theorem pullMap_head_tail_region_comm (A A' : Finset (Fin n)) (X : MatI) :
    PH (regionCE h 0 RefT A) (PT (regionCE t 0 RefH A') X) =
      PT (regionCE t 0 RefH A') (PH (regionCE h 0 RefT A) X) := by
  have hc : ∀ (U : UG (↥A → Fin q)) (u : UG (↥A' → Fin q)),
      (Rqc.pullRep (headCopiesEquiv h t α) ((parRepA h 0 RefT).comp (regionRep A)) U : MatI) *
        (Rqc.pullRep (tailCopiesEquiv h t α) ((parRepA t 0 RefH).comp (regionRep A')) u : MatI) =
      (Rqc.pullRep (tailCopiesEquiv h t α) ((parRepA t 0 RefH).comp (regionRep A')) u : MatI) *
        (Rqc.pullRep (headCopiesEquiv h t α) ((parRepA h 0 RefT).comp (regionRep A)) U : MatI) :=
    fun U u => headRep_comm_tailRep h t α (regionRep A U) (regionRep A' u)
  have hG := Rqc.groupTwirl_comm_of_commute (haar (↥A → Fin q)) (haar (↥A' → Fin q)) hc X
  have eH : PH (regionCE h 0 RefT A) = Rqc.groupTwirl (haar (↥A → Fin q))
      (Rqc.pullRep (headCopiesEquiv h t α) ((parRepA h 0 RefT).comp (regionRep A))) := Rqc.pullMap_groupTwirl _ _ _
  have eT := pullMap_tail_regionCE_eq_groupTwirl (q := q) h t α A'
  exact (congrArg₂ (fun (E F : MatI →ₗ[ℂ] MatI) => E (F X)) eH eT).trans
    (hG.trans (congrArg₂ (fun (E F : MatI →ₗ[ℂ] MatI) => F (E X)) eH eT).symm)

/-- The twirls of a list of blocks in the last `t` copies commute with every map that commutes with the twirl of every
region in these copies. -/
theorem pullMap_tail_partCE_comm (E : MatI →ₗ[ℂ] MatI)
    (hE : ∀ (A : Finset (Fin n)) (X : MatI), E (PT (regionCE t 0 RefH A) X) = PT (regionCE t 0 RefH A) (E X))
    (L : List (Finset (Fin n))) (X : MatI) : E (PT (partCE t RefH L) X) = PT (partCE t RefH L) (E X) := by
  induction L generalizing X with
  | nil =>
    have e : PT (partCE t RefH ([] : List (Finset (Fin n)))) = LinearMap.id := headTail_pullMap_id _
    rw [e]
    rfl
  | cons A L ih =>
    have e : PT (partCE t RefH (A :: L)) = PT (partCE t RefH L) ∘ₗ PT (regionCE t 0 RefH A) := Rqc.pullMap_comp _ _ _
    rw [e, LinearMap.comp_apply, LinearMap.comp_apply, ih, hE]

/-- One block: the twirl of `A` in all copies is at most `3 (h + t choose h)` times independent twirls of `A` in the
first `h` and in the last `t` copies. -/
theorem regionCE_cpLe_split (hq : 1 ≤ q) (A : Finset (Fin n)) (hA : 2 * (h + t) ^ 2 ≤ q ^ A.card) :
    Rqc.CPLe (regionCE (q := q) (h + t) 0 α A)
      (((3 * ((h + t).choose h : ℝ) : ℝ) : ℂ) • (PH (regionCE h 0 RefT A) ∘ₗ PT (regionCE t 0 RefH A))) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hcard : Fintype.card (↥A → Fin q) = q ^ A.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have h1 := Rqc.Weingarten.regionTwirl_cpLe_split (hA.trans_eq hcard.symm) (regionCopiesEquiv α (h + t) A)
  rwa [← regionCE_eq_regionTwirl, ← pullMap_head_regionCE_eq, ← pullMap_tail_regionCE_eq] at h1

/-- **Several blocks: independent twirls on the first `h` and on the last `t` copies.** If every block `A` of the list
`L` has `2 (h + t)² ≤ q^|A|`, then the product of the twirls of the blocks in all copies is at most
`(3 (h + t choose h))^(length of L)` times the same product in the first `h` copies and the same product in the last `t`
copies. -/
theorem partCE_cpLe_headTail_list (hq : 1 ≤ q) (L : List (Finset (Fin n)))
    (hL : ∀ A ∈ L, 2 * (h + t) ^ 2 ≤ q ^ A.card) :
    Rqc.CPLe (partCE (q := q) (h + t) α L)
      ((((3 * ((h + t).choose h : ℝ)) ^ L.length : ℝ) : ℂ) • (PH (partCE h RefT L) ∘ₗ PT (partCE t RefH L))) := by
  set c : ℝ := 3 * ((h + t).choose h : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  induction L with
  | nil =>
    have e1 : PT (partCE t RefH ([] : List (Finset (Fin n)))) = LinearMap.id := headTail_pullMap_id _
    have e2 : PH (partCE h RefT ([] : List (Finset (Fin n)))) = LinearMap.id := headTail_pullMap_id _
    rw [e1, e2, List.length_nil, pow_zero, Complex.ofReal_one, one_smul]
    exact Rqc.CPLe.refl _
  | cons A L ih =>
    have e1 : PT (partCE t RefH (A :: L)) = PT (partCE t RefH L) ∘ₗ PT (regionCE t 0 RefH A) := Rqc.pullMap_comp _ _ _
    have e2 : PH (partCE h RefT (A :: L)) = PH (partCE h RefT L) ∘ₗ PH (regionCE h 0 RefT A) := Rqc.pullMap_comp _ _ _
    have hcomm : PT (partCE t RefH L) ∘ₗ PH (regionCE h 0 RefT A) = PH (regionCE h 0 RefT A) ∘ₗ PT (partCE t RefH L) :=
      LinearMap.ext fun X =>
        (pullMap_tail_partCE_comm h t α _ (fun A' Y => pullMap_head_tail_region_comm h t α A A' Y) L X).symm
    have hcp : Rqc.IsCP (((c ^ L.length : ℝ) : ℂ) • (PH (partCE h RefT L) ∘ₗ PT (partCE t RefH L))) :=
      ((headTail_isCP_pullMap _ (isCP_partCE h RefT L)).comp (headTail_isCP_pullMap _ (isCP_partCE t RefH L))).smul
        (Rqc.Weingarten.zero_le_ofReal (pow_nonneg hc0 _))
    have h1 := Rqc.CPLe.comp hcp (Rqc.isCP_groupTwirl _ _ : Rqc.IsCP (regionCE (q := q) (h + t) 0 α A))
      (ih fun A' hA' => hL A' (List.mem_cons_of_mem _ hA')) (regionCE_cpLe_split h t α hq A (hL A List.mem_cons_self))
    have e3 : (((c ^ L.length : ℝ) : ℂ) • (PH (partCE h RefT L) ∘ₗ PT (partCE t RefH L))) ∘ₗ
          ((c : ℂ) • (PH (regionCE h 0 RefT A) ∘ₗ PT (regionCE t 0 RefH A))) =
        ((c ^ (A :: L).length : ℝ) : ℂ) • (PH (partCE h RefT (A :: L)) ∘ₗ PT (partCE t RefH (A :: L))) := by
      rw [e1, e2, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← Complex.ofReal_mul, ← pow_succ,
        List.length_cons]
      congr 1
      rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (PT (partCE t RefH L)), hcomm, LinearMap.comp_assoc,
        LinearMap.comp_assoc]
    rw [e3] at h1
    exact h1

/-- **The first `h` copies.** The twirls of a large block `B` and of further blocks `L` in the first `h` copies are at
most `2 κ^(length of L) q^(2 h s)` times the global twirl of these copies, where `s` is the number of sites outside of a
region `U` that contains all the blocks. -/
theorem partCE_head_cpLe_haar (hq : 2 ≤ q) (B : Finset (Fin n)) (L : List (Finset (Fin n)))
    (hB : 2 * h ^ 2 ≤ q ^ B.card) :
    ∃ U : Finset (Fin n), (∀ A ∈ B :: L, A ⊆ U) ∧
      Rqc.CPLe (PH (partCE h RefT (B :: L)))
        (((relKappa q h ^ L.length * (2 * ((q : ℝ) ^ (Uᶜ).card) ^ (2 * h)) : ℝ) : ℂ) • PH (haarCE h 0 RefT)) := by
  obtain ⟨U, ⟨hBU, hLU⟩, h1⟩ := relIdx_partCE_comp_cpLe (q := q) (k := h) (t := h) RefT hq le_rfl L B
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (↥U → Fin q) = q ^ U.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hcard' : (Fintype.card (↥Uᶜ → Fin q) : ℝ) = (q : ℝ) ^ (Uᶜ).card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  have hD : 2 * h ^ 2 ≤ Fintype.card (↥U → Fin q) := by
    rw [hcard]
    exact hB.trans (Nat.pow_le_pow_right (by omega) (Finset.card_le_card hBU))
  have h2 := Rqc.Weingarten.regionTwirl_cpLe_extend hD (headSplitEquiv h t α U)
  rw [← pullMap_head_regionCE_eq', ← pullMap_head_haarCE_eq', hcard'] at h2
  have hκ : 1 ≤ relKappa q h := one_le_relKappa (by omega)
  refine ⟨U, fun A hA => ?_, ?_⟩
  · rcases List.mem_cons.1 hA with rfl | hA
    · exact hBU
    · exact hLU A hA
  · have hκ' : (0 : ℝ) ≤ relKappa q h ^ nBlocks L := pow_nonneg (zero_le_one.trans hκ) _
    have h3 := (headTail_cpLe_pullMap (headCopiesEquiv (n := n) (q := q) h t α) h1).trans
      (h2.smul (Rqc.Weingarten.zero_le_ofReal hκ'))
    rw [smul_smul, ← Complex.ofReal_mul] at h3
    have hcp : Rqc.IsCP (PH (haarCE h 0 RefT)) := headTail_isCP_pullMap _ (Rqc.isCP_groupTwirl _ _)
    refine h3.trans (Rqc.Weingarten.cpLe_real_smul_of_le hcp ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ List.countP_le_length) (by positivity)

/-- **Squared norms, several large blocks.** For disjoint blocks `B` and `L`, all of them with `2 (h + t)² ≤ q^|A|`,
the squared norm after their twirls on `h + t` copies is at most a constant times the same quantity for `dropCopies W`
on `t` copies. -/
theorem hsN_partCE_large_le (hq : 2 ≤ q) (B : Finset (Fin n)) (L : List (Finset (Fin n)))
    (hdis : (B :: L).Pairwise Disjoint) (hL : ∀ A ∈ B :: L, 2 * (h + t) ^ 2 ≤ q ^ A.card) {W : MatI}
    (hW : W.PosSemidef) :
    ∃ U : Finset (Fin n), (∀ A ∈ B :: L, A ⊆ U) ∧
      hsN (partCE (h + t) α (B :: L) W) ≤
        (3 * ((h + t).choose h : ℝ)) ^ (L.length + 1) *
          (relKappa q h ^ L.length * (2 * ((q : ℝ) ^ (Uᶜ).card) ^ (2 * h))) *
          hsN (partCE t RefH (B :: L) (dropCopies h t α W)) := by
  have hB : 2 * h ^ 2 ≤ q ^ B.card :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_add_right h t) 2)).trans (hL B List.mem_cons_self)
  obtain ⟨U, hU, h2⟩ := partCE_head_cpLe_haar h t α hq B L hB
  refine ⟨U, hU, ?_⟩
  have hc0 : (0 : ℝ) ≤ (3 * ((h + t).choose h : ℝ)) ^ (B :: L).length := by positivity
  have h1 := partCE_cpLe_headTail_list h t α (by omega) (B :: L) hL
  have h3 := Rqc.CPLe.comp_right
    (headTail_isCP_pullMap (tailCopiesEquiv (n := n) (q := q) h t α) (isCP_partCE t RefH (B :: L))) h2
  rw [LinearMap.smul_comp] at h3
  have h4 := h1.trans (h3.smul (Rqc.Weingarten.zero_le_ofReal hc0))
  rw [smul_smul, ← Complex.ofReal_mul, List.length_cons] at h4
  have hcomm : ∀ X : MatI, PH (haarCE h 0 RefT) (PT (partCE t RefH (B :: L)) X) =
      PT (partCE t RefH (B :: L)) (PH (haarCE h 0 RefT) X) :=
    pullMap_tail_partCE_comm h t α _ (fun A X => pullMap_head_tail_comm h t α A X) (B :: L)
  have hT : Rqc.IsCondExp (PT (partCE t RefH (B :: L))) := by
    clear h1 h2 h3 h4 hcomm hc0 hU hL hB
    generalize B :: L = L' at hdis
    induction L' with
    | nil =>
      have e : PT (partCE t RefH ([] : List (Finset (Fin n)))) = LinearMap.id := headTail_pullMap_id _
      rw [e]
      exact Rqc.isCondExp_linearMap_id
    | cons A L' ih =>
      obtain ⟨hA, hL'⟩ := List.pairwise_cons.1 hdis
      have e : PT (partCE t RefH (A :: L')) = PT (partCE t RefH L') ∘ₗ PT (regionCE t 0 RefH A) :=
        Rqc.pullMap_comp _ _ _
      rw [e]
      refine (ih hL').comp_of_comm (isCondExp_pullMap_tail h t α A) fun X => ?_
      have hc : partCE (q := q) t RefH L' ∘ₗ regionCE t 0 RefH A = regionCE t 0 RefH A ∘ₗ partCE t RefH L' :=
        LinearMap.ext fun Y => siteTw_regionCE_partCE_comm t RefH hA Y
      have hc' := congrArg PT hc
      rw [Rqc.pullMap_comp, Rqc.pullMap_comp] at hc'
      exact LinearMap.congr_fun hc' X
  have h5 := hsN_le_of_cpLe (isCondExp_partCE (h + t) α hdis) ((isCondExp_pullMap_head h t α).comp_of_comm hT hcomm)
    h4 hW
  have h6 : hsN ((PH (haarCE h 0 RefT) ∘ₗ PT (partCE t RefH (B :: L))) W) =
      hsN (partCE t RefH (B :: L) (dropCopies h t α W)) := by
    rw [LinearMap.comp_apply, hcomm]
    exact hsN_submatrix_relabel (tailCopiesEquiv h t α) (partCE t RefH (B :: L) (dropCopies h t α W))
  rwa [h6] at h5

end HeadTail

/-! ## Counting sites -/

/-- The blocks of size at least `m` contribute `m` each to `restCap`, and the others their size. -/
theorem length_mul_add_sum_card_le (m : ℕ) (Q : List (Finset (Fin n))) :
    (Q.filter fun A => decide (m ≤ A.card)).length * m +
      ((Q.filter fun A => !decide (m ≤ A.card)).map Finset.card).sum ≤ (Q.map fun A => min A.card m).sum := by
  induction Q with
  | nil => simp
  | cons A Q ih =>
    by_cases hA : m ≤ A.card
    · have h0 : min A.card m = m := min_eq_right hA
      simp only [List.filter_cons, hA, decide_true, ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
        List.length_cons, List.map_cons, List.sum_cons, h0]
      linarith only [ih]
    · have h0 : min A.card m = A.card := min_eq_left (by omega)
      simp only [List.filter_cons, hA, decide_false, ite_true, Bool.not_false, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons, h0]
      linarith only [ih]

/-- A set that is covered by the blocks of a list has at most as many sites as these blocks together. -/
theorem card_le_sum_card_of_cover (S : List (Finset (Fin n))) (V : Finset (Fin n)) (hV : ∀ x ∈ V, ∃ A ∈ S, x ∈ A) :
    V.card ≤ (S.map Finset.card).sum := by
  induction S generalizing V with
  | nil =>
    have : V = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using hV x hx
    simp [this]
  | cons A S ih =>
    have h1 := ih (V \ A) fun x hx => by
      obtain ⟨hx, hxA⟩ := Finset.mem_sdiff.1 hx
      obtain ⟨A', hA', hx'⟩ := hV x hx
      rcases List.mem_cons.1 hA' with rfl | hA'
      · exact absurd hx' hxA
      · exact ⟨A', hA', hx'⟩
    have h2 : V.card ≤ (V \ A).card + A.card := Finset.card_le_card_sdiff_add_card
    rw [List.map_cons, List.sum_cons]
    omega

/-! ## The cost -/

/-- The constant of one further large block: `3 (h + t choose h) κ ≤ exp (c h m log q)`. -/
theorem removal_block_cost {k m h t : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h) (hk : h + t ≤ k) (hm : 2 * k ^ 2 ≤ q ^ m) :
    3 * ((h + t).choose h : ℝ) * relKappa q h ≤
      Real.exp ((37 + 4 * (Real.log q / Real.log 2)) * Real.log q * (h * m)) := by
  have hk1 : 1 ≤ k := by omega
  have hh0 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhk : (h : ℝ) ≤ k := by exact_mod_cast (by omega : h ≤ k)
  have hκ : 1 ≤ relKappa q h := one_le_relKappa (by omega)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2 : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log two_pos (by linarith only [hh0, hhk])
  have hLh : Real.log (2 * h) ≤ Real.log (2 * k) := Real.log_le_log (by positivity) (by linarith only [hhk])
  have hLm : Real.log (2 * k) ≤ m * Real.log q := by
    have h1 : (2 * k : ℝ) ≤ (q : ℝ) ^ m := by
      have h2 : 2 * k ≤ q ^ m := le_trans (by nlinarith only [hk1]) hm
      exact_mod_cast h2
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith only [hh0, hhk]) h1
  have hch : ((h + t).choose h : ℝ) ≤ (2 * k : ℝ) ^ h := by
    have h1 : (h + t).choose h ≤ (2 * k) ^ h :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) h)
    exact_mod_cast h1
  have hch0 : (0 : ℝ) < ((h + t).choose h : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right h t)
  have h3 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h1 : Real.log 3 ≤ Real.log (2 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlch : Real.log ((h + t).choose h : ℝ) ≤ h * Real.log (2 * k) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hch0 hch
  have hlκ := relKappa_log_le hq hh
  set D : ℝ := 34 + 4 * (Real.log q / Real.log 2) with hD
  have hD0 : 0 ≤ D := by positivity
  have h4 : D * (h * Real.log (2 * h)) ≤ D * (h * Real.log (2 * k)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLh (by positivity)) hD0
  have h5 : Real.log 2 ≤ h * Real.log (2 * k) :=
    hL2.trans (le_mul_of_one_le_left (hl2.le.trans hL2) hh0)
  have h6 : (3 + D) * (h * Real.log (2 * k)) ≤ (3 + D) * (h * (m * Real.log q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLm (by positivity)) (by linarith only [hD0])
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hch0.ne']
  have e : (37 + 4 * (Real.log q / Real.log 2)) * Real.log q * (h * m) = (3 + D) * (h * (m * Real.log q)) := by
    rw [hD]
    ring
  rw [e]
  linarith only [h3, hlch, hlκ, h4, h5, h6]

/-- The product of all constants is at most `exp (C τ h)`. -/
theorem removal_total_cost {k m h t g s : ℕ} {τ : ℝ} (hq : 2 ≤ q) (hh : 1 ≤ h) (hk : h + t ≤ k)
    (hm : 2 * k ^ 2 ≤ q ^ m) (hτ : 1 ≤ τ) (hhτ : ((h + t : ℕ) : ℝ) ≤ τ * h) (hgs : ((g * m + s : ℕ) : ℝ) ≤ τ) :
    (3 * ((h + t).choose h : ℝ)) ^ (g + 1) * (relKappa q h ^ g * (2 * ((q : ℝ) ^ s) ^ (2 * h))) ≤
      Real.exp ((4 + (39 + 4 * (Real.log q / Real.log 2)) * Real.log q) * τ * h) := by
  have hh0 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hκ : 1 ≤ relKappa q h := one_le_relKappa (by omega)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  push_cast at hgs
  have hm0 : (0 : ℝ) ≤ g * m := by positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  set D : ℝ := 37 + 4 * (Real.log q / Real.log 2) with hD
  have hD0 : 0 ≤ D := by positivity
  -- the further large blocks
  have h1 : (3 * ((h + t).choose h : ℝ) * relKappa q h) ^ g ≤ Real.exp (D * Real.log q * (h * τ)) := by
    refine (pow_le_pow_left₀ (by positivity) (removal_block_cost hq hh hk hm) g).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h2 : D * Real.log q * (h * (g * m)) ≤ D * Real.log q * (h * τ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hgs, hs0]) (by positivity))
        (by positivity)
    calc (g : ℝ) * (D * Real.log q * (h * m)) = D * Real.log q * (h * (g * m)) := by ring
      _ ≤ _ := h2
  -- the block `B`
  have h2 : 3 * ((h + t).choose h : ℝ) ≤ Real.exp (2 + τ * h) := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    have h4 : ((h + t).choose h : ℝ) ≤ Real.exp (τ * h) := by
      have h5 : ((h + t).choose h : ℝ) ≤ 2 ^ (h + t) := by exact_mod_cast Nat.choose_le_two_pow (h + t) h
      have h6 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      refine h5.trans ((pow_le_pow_left₀ zero_le_two h6 _).trans ?_)
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.exp_le_exp.2 hhτ
    rw [Real.exp_add]
    exact mul_le_mul h3 h4 (by positivity) (by positivity)
  -- the small blocks
  have h3 : 2 * ((q : ℝ) ^ s) ^ (2 * h) ≤ Real.exp (1 + 2 * Real.log q * (h * τ)) := by
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h5 : ((q : ℝ) ^ s) ^ (2 * h) ≤ Real.exp (2 * Real.log q * (h * τ)) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      have h6 : 2 * Real.log q * (h * s) ≤ 2 * Real.log q * (h * τ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hgs, hm0]) (by positivity))
          (by positivity)
      linarith only [h6]
    rw [Real.exp_add]
    exact mul_le_mul h4 h5 (by positivity) (by positivity)
  have hτh : 1 ≤ τ * h := one_le_mul_of_one_le_of_one_le hτ hh0
  calc (3 * ((h + t).choose h : ℝ)) ^ (g + 1) * (relKappa q h ^ g * (2 * ((q : ℝ) ^ s) ^ (2 * h)))
      = (3 * ((h + t).choose h : ℝ) * relKappa q h) ^ g *
          ((3 * ((h + t).choose h : ℝ)) * (2 * ((q : ℝ) ^ s) ^ (2 * h))) := by
        rw [mul_pow _ (relKappa q h)]
        ring
    _ ≤ Real.exp (D * Real.log q * (h * τ)) * (Real.exp (2 + τ * h) * Real.exp (1 + 2 * Real.log q * (h * τ))) :=
        mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (D * Real.log q * (h * τ) + (2 + τ * h + (1 + 2 * Real.log q * (h * τ)))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have e : (4 + (39 + 4 * (Real.log q / Real.log 2)) * Real.log q) * τ * h =
            4 * (τ * h) + (D + 2) * Real.log q * (h * τ) := by
          rw [hD]
          ring
        rw [e]
        linarith only [hτh]

/-! ## The theorem -/

/-- **Removing `h` of `h + t ≤ k` copies, several large blocks.** There is a constant `C > 0`, which depends on `q`
only, such that for every partition `P` with a block `B`, `2 k² ≤ q^|B|`, and for every `m` with `2 k² ≤ q^m`, the
squared norm after the twirls of the blocks is at most `exp (C τ h)` times the same quantity for `dropCopies Z` on `t`
copies, if `h + t ≤ τ h` and `restCap m B P ≤ τ`. -/
theorem exists_removal_const (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ (n k m h t : ℕ) (τ : ℝ) (α : Type) [Fintype α]
    [DecidableEq α] (P : List (Finset (Fin n))) (B : Finset (Fin n))
    (Z : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ),
    h + t ≤ k → 1 ≤ h → 2 * k ^ 2 ≤ q ^ m → 1 ≤ τ → ((h + t : ℕ) : ℝ) ≤ τ * h → ValidP P → B ∈ P →
    2 * k ^ 2 ≤ q ^ B.card → (restCap m B P : ℝ) ≤ τ → Z.PosSemidef →
    hsN (partCE (h + t) α P Z) ≤ Real.exp (C * τ * h) *
      hsN (partCE t ((Fin h → Reg n q) × α) P (dropCopies h t α Z)) := by
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨4 + (39 + 4 * (Real.log q / Real.log 2)) * Real.log q, by positivity, ?_⟩
  intro n k m h t τ α _ _ P B Z hk hh hm hτ hhτ hP hB hBq hcap hZ
  set big := (P.erase B).filter fun A => decide (m ≤ A.card) with hbig
  set small := (P.erase B).filter fun A => !decide (m ≤ A.card) with hsmall
  have hperm : P.Perm (small ++ B :: big) := by
    have h1 : (big ++ small).Perm (P.erase B) := List.filter_append_perm _ _
    exact (List.perm_cons_erase hB).trans ((h1.symm.cons B).trans (List.perm_append_comm (l₁ := B :: big)))
  have hP' : ValidP (small ++ B :: big) := hP.perm hperm
  obtain ⟨hds, hdb, -⟩ := List.pairwise_append.1 hP'.1
  have hkq : 2 * (h + t) ^ 2 ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 2)
  have hL : ∀ A ∈ B :: big, 2 * (h + t) ^ 2 ≤ q ^ A.card := by
    intro A hA
    rcases List.mem_cons.1 hA with rfl | hA
    · exact hkq.trans hBq
    · have h1 : m ≤ A.card := by simpa using (List.mem_filter.1 hA).2
      exact hkq.trans (hm.trans (Nat.pow_le_pow_right (by omega) h1))
  have hW : (partCE (h + t) α small Z).PosSemidef := (isCondExp_partCE (h + t) α hds).posSemidef Z hZ
  obtain ⟨U, hU, h1⟩ := hsN_partCE_large_le h t α hq B big hdb hL hW
  have hs : (Uᶜ).card ≤ (small.map Finset.card).sum := by
    refine card_le_sum_card_of_cover small _ fun x hx => ?_
    obtain ⟨A, hA, hxA⟩ := hP'.2 x
    rcases List.mem_append.1 hA with hA | hA
    · exact ⟨A, hA, hxA⟩
    · exact absurd (hU A hA hxA) (Finset.mem_compl.1 hx)
  have hgs : ((big.length * m + (Uᶜ).card : ℕ) : ℝ) ≤ τ := by
    refine le_trans ?_ hcap
    exact_mod_cast (Nat.add_le_add_left hs _).trans (length_mul_add_sum_card_le m (P.erase B))
  rw [partCE_perm (h + t) α hP.1 hperm, partCE_perm t ((Fin h → Reg n q) × α) hP.1 hperm, partCE_append_apply,
    partCE_append_apply, ← dropCopies_partCE]
  exact h1.trans (mul_le_mul_of_nonneg_right (removal_total_cost hq hh hk hm hτ hhτ hgs) (hsN_nonneg _))

end StrongKDesign

end
