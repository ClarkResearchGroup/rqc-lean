import Designs.KCopies.HilbertSchmidt.BlockSweeps
import Designs.KCopies.Step2GatesToRegion.PathBlockRegister
import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls

/-!
# Relative-error `k`-designs: the index bound

The twirls `regionCE S`, `regionCE T` of two arbitrary regions compose to at most a constant times the twirl of
`S ∪ T` in the completely positive order, and the constant `relKappa q k` does not depend on the number of sites. Hence
the product of the twirls of the blocks of a partition `P` is bounded by the global Haar twirl, at the price of one
constant per additional block.

* `one_le_relKappa`: the constant is at least one.
* `relKappa_log_le`: its logarithm is at most a constant times `k log (2 k)`.
* `regionCE_comp_cpLe`: `E_S ∘ E_T ≤_CP κ E_{S ∪ T}` for all regions `S`, `T`, also disjoint ones.
* `hsN_le_of_cpLe`: for conditional expectations, `E ≤_CP C E'` gives `‖E Z‖² ≤ C ‖E' Z‖²` on PSD matrices.
* `hsN_partCE_le`: `‖E_P Z‖² ≤ κ^(blocks − 1) ‖E_haar Z‖²` for every positive semidefinite `Z`.
* `hsN_partCE_le_pow`: `‖E_P Z‖² ≤ q^(2 n k) ‖E_haar Z‖²`, which is better for partitions with many blocks.

**Proof idea.** Choose `S₀ ⊆ S` and `T₀ ⊆ T` with `ℓ = relOverlap q k` sites each (or the whole region if it is
smaller). The identity channel is at most `q^(2 |W| t)` times the twirl of the small region `W = S₀ ∪ T₀`. Insert
this twirl between `E_S` and `E_T`. Now consecutive regions overlap in at least `ℓ` sites, or one contains the other,
so the gluing bound for overlapping regions applies twice. The bound for partitions follows by induction over the
blocks, and the norm bound because `‖E Z‖² = tr (Z · E Z)` for a conditional expectation `E`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The number of common sites that the gluing bound uses: the smallest `ℓ` with `q ^ ℓ ≥ 24 k ^ 2`. -/
def relOverlap (q k : ℕ) : ℕ := Nat.clog q (24 * k ^ 2)

/-- The constant `κ(q, k)` in the comparison of `E_S ∘ E_T` with `E_{S ∪ T}`: the index of the twirl of `2 ℓ` sites
times the square of the gluing constant of an overlap of `ℓ = relOverlap q k` sites. -/
def relKappa (q k : ℕ) : ℝ := (q : ℝ) ^ (4 * relOverlap q k * k) * glueC q k (relOverlap q k) ^ 2

/-- The constant `relKappa q k` is at least one. -/
theorem one_le_relKappa {q k : ℕ} (hq : 1 ≤ q) : 1 ≤ relKappa q k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hq)) (one_le_pow₀ (one_le_glueC q k _))

/-! ## Two regions -/

/-- The overlap `relOverlap q k` satisfies `q ^ ℓ ≥ 24 k ^ 2`. -/
theorem le_pow_relOverlap {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : 24 * k ^ 2 ≤ q ^ relOverlap q k :=
  Nat.le_pow_clog (by omega) _

/-- An overlap of `relOverlap q k` sites is large enough for the gluing bound. -/
theorem relIdx_two_mul_sq_le {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : 2 * k ^ 2 ≤ q ^ relOverlap q k :=
  (Nat.mul_le_mul_right _ (by norm_num)).trans (le_pow_relOverlap hq k)

/-- The overlap `relOverlap q k` has at least one site. -/
theorem one_le_relOverlap {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 1 ≤ relOverlap q k :=
  Nat.clog_pos (by omega) (by nlinarith only [hk])

/-- A region contains a subset that is the whole region or has exactly `ℓ` sites, and at most `ℓ` in both cases. -/
theorem relIdx_exists_core {n : ℕ} (ℓ : ℕ) (S : Finset (Fin n)) :
    ∃ S₀ ⊆ S, S₀.card ≤ ℓ ∧ (S₀ = S ∨ S₀.card = ℓ) := by
  rcases le_total S.card ℓ with h | h
  · exact ⟨S, subset_rfl, h, Or.inl rfl⟩
  · obtain ⟨S₀, h₀, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨S₀, h₀, hc.le, Or.inr hc⟩

section Region

variable {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α]

/-- The identity channel is at most `q^(2 b k)` times the twirl of a region of at most `b` sites. -/
theorem relIdx_id_cpLe (hq : 1 ≤ q) (ht : t ≤ k) {W : Finset (Fin n)} {b : ℕ} (hW : W.card ≤ b) :
    Rqc.CPLe LinearMap.id ((((q : ℝ) ^ (2 * b * k) : ℝ) : ℂ) • regionCE (q := q) t 0 α W) := by
  obtain ⟨σ, hσ⟩ := exists_numbering W
  have hdim : Rqc.twirlDim (blockRep (q := q) σ t 0 α) ≤ q ^ (2 * b * k) := by
    refine (twirlDim_blockRep_le σ t 0 α).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right hq ?_
    calc W.card * (t + 0) * 2 ≤ b * k * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hW ht)
      _ = 2 * b * k := by ring
  have h := Rqc.cpLe_groupTwirl_of_le (haar (Reg W.card q)) (blockRep (q := q) σ t 0 α) hdim
  have hC : (0 : ℝ) < (q : ℝ) ^ (2 * b * k) := pow_pos (by exact_mod_cast hq) _
  have hC' : (((q : ℝ) ^ (2 * b * k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.ne'
  have h' := h.smul (Complex.zero_le_real.2 hC.le)
  have hcast : ((q ^ (2 * b * k) : ℕ) : ℂ) = (((q : ℝ) ^ (2 * b * k) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, smul_smul, mul_inv_cancel₀ hC', one_smul] at h'
  rw [regionCE_eq_blockTwirl σ hσ]
  exact h'

/-- Gluing on the left: `E_S ∘ E_V ≤_CP c E_{S ∪ V}` if `V` contains all of `S` or `relOverlap q k` sites of `S`. -/
theorem relIdx_glue_left (hq : 2 ≤ q) (ht : t ≤ k) {S S₀ V : Finset (Fin n)} (h₀ : S₀ ⊆ S)
    (hc : S₀ = S ∨ S₀.card = relOverlap q k) (hV : S₀ ⊆ V) :
    Rqc.CPLe (regionCE (q := q) t 0 α S ∘ₗ regionCE t 0 α V)
      ((glueC q k (relOverlap q k) : ℂ) • regionCE t 0 α (S ∪ V)) := by
  rcases hc with rfl | hc
  · have h1 : regionCE (q := q) t 0 α S₀ ∘ₗ regionCE t 0 α V = ((1 : ℝ) : ℂ) • regionCE t 0 α V := by
      rw [Complex.ofReal_one, one_smul]
      exact LinearMap.ext fun X => regionCE_regionCE_of_subset t 0 α (by omega) hV X
    rw [h1, Finset.union_eq_right.2 hV]
    exact Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl _ _) (one_le_glueC q k _)
  · refine (glueFamily_regionCE t 0 α (by omega) (Or.inr rfl) (by omega) (relIdx_two_mul_sq_le hq k)).glue S V ?_
    rw [← hc]
    exact Finset.card_le_card (Finset.subset_inter h₀ hV)

/-- Gluing on the right: `E_V ∘ E_T ≤_CP c E_{V ∪ T}` if `V` contains all of `T` or `relOverlap q k` sites of `T`. -/
theorem relIdx_glue_right (hq : 2 ≤ q) (ht : t ≤ k) {T T₀ V : Finset (Fin n)} (h₀ : T₀ ⊆ T)
    (hc : T₀ = T ∨ T₀.card = relOverlap q k) (hV : T₀ ⊆ V) :
    Rqc.CPLe (regionCE (q := q) t 0 α V ∘ₗ regionCE t 0 α T)
      ((glueC q k (relOverlap q k) : ℂ) • regionCE t 0 α (V ∪ T)) := by
  rcases hc with rfl | hc
  · have h1 : regionCE (q := q) t 0 α V ∘ₗ regionCE t 0 α T₀ = ((1 : ℝ) : ℂ) • regionCE t 0 α V := by
      rw [Complex.ofReal_one, one_smul]
      exact LinearMap.ext fun X => regionCE_regionCE_of_subset' α t 0 hV X
    rw [h1, Finset.union_eq_left.2 hV]
    exact Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl _ _) (one_le_glueC q k _)
  · refine (glueFamily_regionCE t 0 α (by omega) (Or.inr rfl) (by omega) (relIdx_two_mul_sq_le hq k)).glue V T ?_
    rw [← hc]
    exact Finset.card_le_card (Finset.subset_inter hV h₀)

end Region

/-- **Two regions.** For all regions `S` and `T`, with or without overlap, `E_S ∘ E_T ≤_CP κ E_{S ∪ T}` with a constant
that does not depend on the regions or on the number of sites. -/
theorem regionCE_comp_cpLe {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (ht : t ≤ k)
    (S T : Finset (Fin n)) :
    Rqc.CPLe (regionCE (q := q) t 0 α S ∘ₗ regionCE t 0 α T)
      ((relKappa q k : ℂ) • regionCE t 0 α (S ∪ T)) := by
  obtain ⟨S₀, hS, hSc, hS'⟩ := relIdx_exists_core (relOverlap q k) S
  obtain ⟨T₀, hT, hTc, hT'⟩ := relIdx_exists_core (relOverlap q k) T
  have hcp : ∀ U : Finset (Fin n), Rqc.IsCP (regionCE (q := q) t 0 α U) := fun U => Rqc.isCP_groupTwirl _ _
  set g : ℝ := glueC q k (relOverlap q k) with hg
  have hg0 : (0 : ℂ) ≤ (g : ℂ) := Complex.zero_le_real.2 (zero_le_one.trans (one_le_glueC q k _))
  set C : ℝ := (q : ℝ) ^ (2 * (2 * relOverlap q k) * k) with hC
  have hC0 : (0 : ℂ) ≤ (C : ℂ) := Complex.zero_le_real.2 (by positivity)
  have hW : (S₀ ∪ T₀).card ≤ 2 * relOverlap q k := (Finset.card_union_le _ _).trans (by omega)
  have h1 := Rqc.CPLe.comp_left (hcp S)
    (Rqc.CPLe.comp_right (hcp T) (relIdx_id_cpLe (q := q) α (by omega) ht hW))
  have h2 := Rqc.CPLe.comp_right (hcp T)
    (relIdx_glue_left (q := q) α hq ht hS hS' (Finset.subset_union_left (s₂ := T₀)))
  have h3 := relIdx_glue_right (q := q) (V := S ∪ (S₀ ∪ T₀)) α hq ht hT hT'
    (Finset.subset_union_right.trans Finset.subset_union_right)
  have hU : S ∪ (S₀ ∪ T₀) ∪ T = S ∪ T := by
    rw [← Finset.union_assoc, Finset.union_eq_left.2 hS, Finset.union_assoc, Finset.union_eq_right.2 hT]
  have hκ : (relKappa q k : ℂ) = (C : ℂ) * ((g : ℂ) * (g : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    refine congrArg _ ?_
    rw [relKappa, hC, ← hg, sq g]
    congr 2
    ring
  rw [hU] at h3
  rw [LinearMap.smul_comp] at h2
  rw [LinearMap.id_comp, LinearMap.smul_comp, LinearMap.comp_smul, ← LinearMap.comp_assoc] at h1
  rw [hκ, ← smul_smul, ← smul_smul]
  exact h1.trans ((h2.trans (h3.smul hg0)).smul hC0)

/-! ## Partitions -/

/-- A nonempty block at the front adds one to the number of blocks, an empty block adds nothing. -/
theorem relIdx_nBlocks_cons {n : ℕ} (S : Finset (Fin n)) (L : List (Finset (Fin n))) :
    nBlocks (S :: L) = nBlocks L + if S = ∅ then 0 else 1 := by
  by_cases h : S = ∅ <;> simp [nBlocks, h]

/-- The twirls of the blocks of a list `L`, applied after the twirl of a region `A`, are at most `κ^(blocks of L)` times
the twirl of the union of `A` and all blocks. -/
theorem relIdx_partCE_comp_cpLe {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (ht : t ≤ k)
    (L : List (Finset (Fin n))) (A : Finset (Fin n)) :
    ∃ U : Finset (Fin n), (A ⊆ U ∧ ∀ S ∈ L, S ⊆ U) ∧ Rqc.CPLe (partCE (q := q) t α L ∘ₗ regionCE t 0 α A)
      (((relKappa q k ^ nBlocks L : ℝ) : ℂ) • regionCE t 0 α U) := by
  induction L generalizing A with
  | nil =>
    refine ⟨A, ⟨subset_rfl, by simp⟩, ?_⟩
    have h : ((relKappa q k ^ nBlocks ([] : List (Finset (Fin n))) : ℝ) : ℂ) = 1 := by simp [nBlocks]
    rw [h, one_smul]
    exact Rqc.CPLe.refl _
  | cons S L ih =>
    have hcons : partCE (q := q) t α (S :: L) ∘ₗ regionCE t 0 α A =
        partCE t α L ∘ₗ (regionCE t 0 α S ∘ₗ regionCE t 0 α A) := rfl
    by_cases hS : S = ∅
    · obtain ⟨U, ⟨hA, hL⟩, h⟩ := ih A
      refine ⟨U, ⟨hA, ?_⟩, ?_⟩
      · intro T hT
        rcases List.mem_cons.1 hT with rfl | hT
        · rw [hS]; exact Finset.empty_subset _
        · exact hL T hT
      · rw [hcons, hS, regionCE_empty, LinearMap.id_comp, relIdx_nBlocks_cons, ite_eq_left rfl, add_zero]
        exact h
    · obtain ⟨U, ⟨hA, hL⟩, h⟩ := ih (S ∪ A)
      refine ⟨U, ⟨Finset.subset_union_right.trans hA, ?_⟩, ?_⟩
      · intro T hT
        rcases List.mem_cons.1 hT with rfl | hT
        · exact Finset.subset_union_left.trans hA
        · exact hL T hT
      · have hκ : (0 : ℂ) ≤ (relKappa q k : ℂ) :=
          Complex.zero_le_real.2 (zero_le_one.trans (one_le_relKappa (by omega)))
        have h1 := Rqc.CPLe.comp_left (isCP_ceComp (fun U => Rqc.isCP_groupTwirl _ _) L :
          Rqc.IsCP (partCE (q := q) t α L)) (regionCE_comp_cpLe (q := q) α hq ht S A)
        rw [LinearMap.comp_smul] at h1
        rw [hcons, relIdx_nBlocks_cons, ite_eq_right hS, pow_succ', Complex.ofReal_mul, ← smul_smul]
        exact h1.trans (h.smul hκ)

/-- The twirls of the blocks of a partition compose to at most `κ^(blocks − 1)` times the global Haar twirl. -/
theorem relIdx_partCE_cpLe {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (ht : t ≤ k)
    {P : List (Finset (Fin n))} (hP : ValidP P) :
    Rqc.CPLe (partCE (q := q) t α P) (((relKappa q k ^ (nBlocks P - 1) : ℝ) : ℂ) • haarCE t 0 α) := by
  rw [haarCE_eq_regionCE_univ]
  have huniv : ∀ {U : Finset (Fin n)}, (∀ S ∈ P, S ⊆ U) → U = Finset.univ := fun h =>
    Finset.eq_univ_iff_forall.2 fun x => by
      obtain ⟨B, hB, hx⟩ := hP.2 x
      exact h B hB hx
  by_cases h0 : ∃ A ∈ P, A ≠ ∅
  · obtain ⟨A, hA, hne⟩ := h0
    have hperm := List.perm_cons_erase hA
    obtain ⟨U, ⟨hAU, hL⟩, h⟩ := relIdx_partCE_comp_cpLe (q := q) α hq ht (P.erase A) A
    have hU : U = Finset.univ := huniv fun S hS => by
      rcases List.mem_cons.1 (hperm.mem_iff.1 hS) with rfl | hS
      · exact hAU
      · exact hL S hS
    have hn : nBlocks P - 1 = nBlocks (P.erase A) := by
      have h1 : nBlocks P = nBlocks (A :: P.erase A) := hperm.countP_eq _
      rw [h1, relIdx_nBlocks_cons, ite_eq_right hne, Nat.add_sub_cancel]
    rw [partCE_perm t α hP.1 hperm, hn, ← hU]
    exact h
  · obtain ⟨U, ⟨-, hL⟩, h⟩ := relIdx_partCE_comp_cpLe (q := q) α hq ht P ∅
    have hn : nBlocks P = 0 := by
      refine List.countP_eq_zero.2 fun A hA => ?_
      simp only [decide_eq_true_eq]
      exact fun hne => h0 ⟨A, hA, hne⟩
    rw [huniv hL, regionCE_empty, LinearMap.comp_id, hn] at h
    rw [hn]
    exact h

/-- For conditional expectations `E`, `E'` with `E ≤ C E'` in completely positive order, the squared norm of `E Z` is at
most `C` times the squared norm of `E' Z` for every PSD matrix `Z`. -/
theorem hsN_le_of_cpLe {ι : Type*} [Fintype ι] [DecidableEq ι] {E E' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : Rqc.IsCondExp E) (hE' : Rqc.IsCondExp E') {C : ℝ} (h : Rqc.CPLe E ((C : ℂ) • E')) {Z : Matrix ι ι ℂ}
    (hZ : Z.PosSemidef) : hsN (E Z) ≤ C * hsN (E' Z) := by
  have hform : ∀ {D : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}, Rqc.IsCondExp D → hsN (D Z) = (Z * D Z).trace.re := by
    intro D hD
    have h : hsN (D Z) = Rqc.hsRe Z (D (D Z)) := Rqc.hsRe_condExp hD Z (D Z)
    rw [h, hD.idem, Rqc.hsRe, hZ.1.eq]
  have h := Rqc.re_trace_mul_nonneg hZ (h.posSemidef_sub_apply hZ)
  rw [LinearMap.smul_apply, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h
  rw [hform hE, hform hE']
  linarith

/-- **The index bound.** For a partition `P` of the sites and a positive semidefinite `Z`, the squared norm of `Z` after
the twirls of the blocks is at most `κ^(blocks − 1)` times the squared norm of the global Haar twirl of `Z`. -/
theorem hsN_partCE_le {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (ht : t ≤ k)
    {P : List (Finset (Fin n))} (hP : ValidP P) {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hZ : Z.PosSemidef) :
    hsN (partCE t α P Z) ≤ relKappa q k ^ (nBlocks P - 1) * hsN (haarCE t 0 α Z) :=
  hsN_le_of_cpLe (isCondExp_partCE t α hP.1) (isCondExp_haarCE t 0 α) (relIdx_partCE_cpLe α hq ht hP) hZ

/-- **The trivial bound.** For every partition `P` of the sites and a positive semidefinite `Z`, the squared norm of `Z`
after the twirls of the blocks is at most `q^(2 n k)` times the squared norm of the global Haar twirl of `Z`. -/
theorem hsN_partCE_le_pow {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 1 ≤ q) (ht : t ≤ k)
    {P : List (Finset (Fin n))} (hP : ValidP P) {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hZ : Z.PosSemidef) :
    hsN (partCE t α P Z) ≤ (q : ℝ) ^ (2 * n * k) * hsN (haarCE t 0 α Z) := by
  have hid : Rqc.IsCondExp (LinearMap.id : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] _) := by
    have h := isCondExp_regionCE (q := q) t 0 α (∅ : Finset (Fin n))
    rwa [regionCE_empty] at h
  have h := relIdx_id_cpLe (q := q) (t := t) α hq ht (W := (Finset.univ : Finset (Fin n))) (b := n) (by simp)
  rw [← haarCE_eq_regionCE_univ] at h
  exact (hsN_map_le (isCondExp_partCE t α hP.1) Z).trans (hsN_le_of_cpLe hid (isCondExp_haarCE t 0 α) h hZ)

/-- The logarithm of `relKappa q k` is at most a constant, which depends only on `q`, times `k log (2 k)`. -/
theorem relKappa_log_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    1 + Real.log (relKappa q k) ≤ (34 + 4 * (Real.log q / Real.log 2)) * (k * Real.log (2 * k)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2 := Real.log_two_gt_d9
  have h2q : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
  have hL : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log two_pos (by linarith only [hk1])
  have hlq : 0 < Real.log q := by linarith only [hlog2, h2q]
  -- the overlap: `q ^ ℓ ≤ 24 q k ^ 2`
  have hℓ : relOverlap q k * Real.log q ≤ Real.log q + 2 * Real.log (2 * k) + 3 * Real.log 2 := by
    have h1 : q ^ (relOverlap q k - 1) < 24 * k ^ 2 :=
      Nat.pow_pred_clog_lt_self (by omega) (by nlinarith only [hk])
    have h2 : ((q : ℝ) ^ (relOverlap q k - 1)) ≤ 2 ^ 3 * (2 * k) ^ 2 := by
      have h3 : ((q : ℝ) ^ (relOverlap q k - 1)) ≤ 24 * k ^ 2 := by exact_mod_cast h1.le
      have h4 : (0 : ℝ) ≤ k ^ 2 := by positivity
      linarith only [h3, h4]
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_sub (one_le_relOverlap hq hk)] at h3
    push_cast at h3
    linarith only [h3]
  -- the gluing constant
  have hglue : Real.log (glueC q k (relOverlap q k)) ≤ 1 / 6 := by
    have h1 : (24 * (k : ℝ) ^ 2) ≤ (q : ℝ) ^ relOverlap q k := by exact_mod_cast le_pow_relOverlap hq k
    rw [glueC, Real.log_exp, div_le_iff₀ (by positivity)]
    linarith only [h1]
  have hg0 : 0 < glueC q k (relOverlap q k) := one_pos.trans_le (one_le_glueC q k _)
  have e : Real.log (relKappa q k) =
      4 * k * (relOverlap q k * Real.log q) + 2 * Real.log (glueC q k (relOverlap q k)) := by
    rw [relKappa, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h1 := mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ 4 * k)
  have h2 : Real.log q ≤ Real.log q / Real.log 2 * Real.log (2 * k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
    exact mul_le_mul_of_nonneg_left hL hlq.le
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * k)
  have h4 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 12 * k)
  have h5 : 4 / 3 ≤ 2 * (k * Real.log (2 * k)) := by
    have := mul_le_mul hk1 hL (Real.log_pos one_lt_two).le (by positivity)
    linarith only [this, hlog2]
  rw [e]
  have h6 : 0 ≤ k * Real.log (2 * k) := by linarith only [h5]
  linarith only [h1, h3, h4, h5, h6, hglue]

end StrongKDesign

end
