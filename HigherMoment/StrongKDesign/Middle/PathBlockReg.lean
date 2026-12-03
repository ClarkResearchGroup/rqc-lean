import StrongKDesign.Middle.Snake
import StrongKDesign.Middle.PathGap
import StrongKDesign.Mono
import RqcLean.Entropy.GapFactor

/-!
# A path block of the `n`-site register as a `b`-site path register

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestones P3/P4 (block identification) and P2 (mixed to ordinary
sectors); Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), proof of Lemma 4.3. A path block is given by an
injective site map `s : Fin b ↪ Fin n` (position `j` along the block ↦ site `s j`), for instance an interval of the
snake path (`StrongKDesign/Middle/PathBlock.lean`). The `(p, p')` register with reference `α` is
`PReg n q p p' × α`, on which a unitary `U` acts by `R(U) ⊗ 1 = U^{⊗p} ⊗ Ū^{⊗p'} ⊗ 1` (`parRep`).

## Identification

* `siteEquiv s : Reg n q ≃ Reg b q × (OutSite s → Fin q)` splits a configuration into the block sites (read along
  the block) and the outside sites; `regEquiv s p p' α` does this in every copy:
  `PReg n q p p' × α ≃ PReg b q p p' × RestReg s q p p' α`.
* `mapEdge s e` (`blockEdge s i = mapEdge s (pathEdge b i)`) is the edge `(s i, s (i + 1))` of the `n`-site register;
  `embedBlock s U` is `U` acting on the block sites. Entrywise (`embedGate_mapEdge_apply`, `embedBlock_apply'`):
  both are the `b`-site operator times `δ(outside sites agree)`, and `embedGate_mapEdge_eq`:
  `embedGate (mapEdge s e) u = embedBlock s (embedGate e u)`.
* `parRep_kron_one_submatrix`: under `regEquiv`, `R(M) ⊗ 1_α` becomes `R_b(N) ⊗ 1_rest` for such operators.
* `blockRep s p p' α : UG (Reg b q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ`, `U ↦ R(embedBlock s U) ⊗ 1`
  (`coe_blockRep`), its twirl `blockTwirl` (the Haar twirl `E_B` of the block), and
  `twirlDim_blockRep_le : twirlDim ≤ (q ^ (b (p + p')))²` (the index constant does not depend on `n`).

## Slices to the ordinary `r`-copy register

* `sliceEquiv s p p' α`: an entry bijection between `(rest × rest) × (r-copy × r-copy)` and the entries of
  `PReg n q p p' × α`, `r = p + p'`. Its slice `sliceMap (sliceEquiv …) w` is: reindex by `regEquiv`, take the block
  `w` of the rest factor (`blk`), partially transpose the `p'` conjugate copies (`ptSwap`) and reorder the copies as
  `Fin (p + p')` (`copySplit`).
* `sliceMap_sliceEquiv_conj`: the slices turn the conjugation by `R(M) ⊗ 1` into the conjugation by `N^{⊗r}`
  (`rCopy`), so (`sliceMap_groupTwirl_edge`, `sliceMap_blockTwirl`) they intertwine the edge and block twirls of
  the `(p, p')` register with the ordinary `r`-copy twirls `edgeTwirlR`, `globalTwirlR` of `PathGapGe`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (sliceMap sum_trace_sliceMap sliceMap_mint ptSwap ptSwap_kron_conj blk blk_kron_one_conj copySplit copySplit_apply submatrix_conj groupTwirl groupTwirl_apply twirlDim IsCondExp isCondExp_groupTwirl hsGap_of_slices groupTwirl_of_inRepCommutant inRepCommutant_groupTwirl Drel Drel_groupTwirl_le_of_gap Drel_nonneg posDef_groupTwirl trace_groupTwirl)

variable {n b q : ℕ}

/-! ## Block sites -/

section Sites

variable (s : Fin b ↪ Fin n)

/-- The sites outside the block. -/
abbrev OutSite := {k : Fin n // ∀ j, s j ≠ k}

/-- A configuration of the `n` sites as (block configuration along `s`, configuration outside the block). -/
def siteEquiv : Reg n q ≃ Reg b q × (OutSite s → Fin q) where
  toFun x := (fun j => x (s j), fun o => x o.1)
  invFun az k := if h : ∃ j, s j = k then az.1 h.choose else az.2 ⟨k, fun j hj => h ⟨j, hj⟩⟩
  left_inv x := by
    funext k
    by_cases h : ∃ j, s j = k
    · simp only [h, ↓reduceDIte, h.choose_spec]
    · simp only [h, ↓reduceDIte]
  right_inv az := by
    obtain ⟨a, z⟩ := az
    refine Prod.ext (funext fun j => ?_) (funext fun o => ?_)
    · have h : ∃ j', s j' = s j := ⟨j, rfl⟩
      simp only [h, ↓reduceDIte]
      exact congrArg a (s.injective h.choose_spec)
    · have h : ¬ ∃ j, s j = o.1 := fun ⟨j, hj⟩ => o.2 j hj
      simp only [h, ↓reduceDIte]

theorem siteEquiv_apply (x : Reg n q) : siteEquiv s x = (fun j => x (s j), fun o => x o.1) := rfl

@[simp] theorem siteEquiv_symm_apply_emb (a : Reg b q) (z : OutSite s → Fin q) (j : Fin b) :
    (siteEquiv s).symm (a, z) (s j) = a j :=
  congrFun (congrArg Prod.fst ((siteEquiv s).apply_symm_apply (a, z))) j

@[simp] theorem siteEquiv_symm_apply_out (a : Reg b q) (z : OutSite s → Fin q) (o : OutSite s) :
    (siteEquiv s).symm (a, z) o.1 = z o :=
  congrFun (congrArg Prod.snd ((siteEquiv s).apply_symm_apply (a, z))) o

/-- The operator `U` on the block sites, the identity outside. -/
def embedBlock (U : Matrix (Reg b q) (Reg b q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y => if ∀ o : OutSite s, x o.1 = y o.1 then U (fun j => x (s j)) (fun j => y (s j)) else 0

theorem embedBlock_apply' (U : Matrix (Reg b q) (Reg b q) ℂ) (x y : Reg n q) :
    embedBlock s U x y =
      U (fun j => x (s j)) (fun j => y (s j)) * (if ∀ o : OutSite s, x o.1 = y o.1 then 1 else 0) := by
  by_cases h : ∀ o : OutSite s, x o.1 = y o.1
  · rw [embedBlock, Matrix.of_apply, ite_eq_left h, ite_eq_left h, mul_one]
  · rw [embedBlock, Matrix.of_apply, ite_eq_right h, ite_eq_right h, mul_zero]

/-- The edge `(s i, s j)` of the `n` sites of the block edge `e = (i, j)`. -/
def mapEdge (e : Edge b) : Edge n := ⟨(s e.1.1, s e.1.2), fun h => e.2 (s.injective h)⟩

/-- The edge `(s i, s (i + 1))` of the block path. -/
abbrev blockEdge (i : Fin (b - 1)) : Edge n := mapEdge s (pathEdge b i)

/-- A gate on a block edge is the `b`-site gate on the block times `δ(outside sites agree)`. -/
theorem embedGate_mapEdge_apply (e : Edge b) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg n q) :
    embedGate (mapEdge s e) u x y =
      embedGate e u (fun j => x (s j)) (fun j => y (s j)) * (if ∀ o : OutSite s, x o.1 = y o.1 then 1 else 0) := by
  have hcond : (∀ k, k ≠ (mapEdge s e).1.1 → k ≠ (mapEdge s e).1.2 → x k = y k) ↔
      (∀ j, j ≠ e.1.1 → j ≠ e.1.2 → x (s j) = y (s j)) ∧ ∀ o : OutSite s, x o.1 = y o.1 := by
    constructor
    · intro h
      exact ⟨fun j h1 h2 => h (s j) (fun h' => h1 (s.injective h')) (fun h' => h2 (s.injective h')),
        fun o => h o.1 (fun h' => o.2 e.1.1 h'.symm) (fun h' => o.2 e.1.2 h'.symm)⟩
    · rintro ⟨h1, h2⟩ k hk1 hk2
      by_cases hk : ∃ j, s j = k
      · obtain ⟨j, rfl⟩ := hk
        exact h1 j (fun h' => hk1 (by rw [h']; rfl)) (fun h' => hk2 (by rw [h']; rfl))
      · exact h2 ⟨k, fun j hj => hk ⟨j, hj⟩⟩
  simp only [embedGate, Matrix.of_apply]
  by_cases h : ∀ k, k ≠ (mapEdge s e).1.1 → k ≠ (mapEdge s e).1.2 → x k = y k
  · obtain ⟨h1, h2⟩ := hcond.1 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, mul_one]
    rfl
  · rw [ite_eq_right h]
    by_cases h1 : ∀ j, j ≠ e.1.1 → j ≠ e.1.2 → x (s j) = y (s j)
    · have h2 : ¬ ∀ o : OutSite s, x o.1 = y o.1 := fun h2 => h (hcond.2 ⟨h1, h2⟩)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- A gate on a block edge is the block embedding of the gate on the path edge. -/
theorem embedGate_mapEdge_eq (e : Edge b) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate (mapEdge s e) u = embedBlock s (embedGate e u) := by
  ext x y
  rw [embedGate_mapEdge_apply, embedBlock_apply']

end Sites

/-! ## The `(p, p')` register -/

section Reg

variable (s : Fin b ↪ Fin n) (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The outside sites of every copy, and the reference. -/
abbrev RestReg (q : ℕ) := ((Fin p → OutSite s → Fin q) × (Fin p' → OutSite s → Fin q)) × α

/-- Instance search does not find this product instance unaided; it is assembled by hand. -/
instance instDecidableEqRestReg (q : ℕ) : DecidableEq (RestReg s p p' α q) :=
  @instDecidableEqProd _ _ (@instDecidableEqProd _ _ inferInstance inferInstance) inferInstance

/-- `PReg n q p p' × α ≃ PReg b q p p' × RestReg`: the block sites of every copy, and the rest. -/
def regEquiv : PReg n q p p' × α ≃ PReg b q p p' × RestReg s p p' α q where
  toFun x := ((fun i => (siteEquiv s (x.1.1 i)).1, fun j => (siteEquiv s (x.1.2 j)).1),
    ((fun i => (siteEquiv s (x.1.1 i)).2, fun j => (siteEquiv s (x.1.2 j)).2), x.2))
  invFun y := ((fun i => (siteEquiv s).symm (y.1.1 i, y.2.1.1 i),
    fun j => (siteEquiv s).symm (y.1.2 j, y.2.1.2 j)), y.2.2)
  left_inv x := by simp
  right_inv y := by simp

omit [Fintype α] in
/-- **Block identification.** If `M x y = N (x ∘ s) (y ∘ s) · δ(x, y agree outside the block)`, then under
`regEquiv` the operator `R(M) ⊗ 1_α` of the `(p, p')` register is `R_b(N) ⊗ 1_rest`. -/
theorem parRep_kron_one_submatrix (M : Matrix (Reg n q) (Reg n q) ℂ) (N : Matrix (Reg b q) (Reg b q) ℂ)
    (h : ∀ x y, M x y =
      N (fun j => x (s j)) (fun j => y (s j)) * (if ∀ o : OutSite s, x o.1 = y o.1 then 1 else 0)) :
    (parRep p p' M ⊗ₖ (1 : Matrix α α ℂ)).submatrix (regEquiv s p p' α).symm (regEquiv s p p' α).symm =
      parRep p p' N ⊗ₖ (1 : Matrix (RestReg s p p' α q) (RestReg s p p' α q) ℂ) := by
  ext ⟨⟨a1, a2⟩, ⟨z1, z2⟩, c⟩ ⟨⟨a1', a2'⟩, ⟨z1', z2'⟩, c'⟩
  simp only [submatrix_apply, kroneckerMap_apply, parRep, of_apply, regEquiv, Equiv.coe_fn_symm_mk, h,
    siteEquiv_symm_apply_emb, siteEquiv_symm_apply_out, one_apply, star_mul', apply_ite star, star_one,
    star_zero, Finset.prod_mul_distrib, Finset.prod_boole, Finset.mem_univ, true_implies]
  have hz1 : (∀ (i : Fin p) (o : OutSite s), z1 i o = z1' i o) ↔ z1 = z1' :=
    ⟨fun h => funext fun i => funext (h i), fun h => by simp [h]⟩
  have hz2 : (∀ (j : Fin p') (o : OutSite s), z2 j o = z2' j o) ↔ z2 = z2' :=
    ⟨fun h => funext fun i => funext (h i), fun h => by simp [h]⟩
  simp only [hz1, hz2, Prod.mk.injEq]
  by_cases h1 : z1 = z1' <;> by_cases h2 : z2 = z2' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]

omit [Fintype α] in
/-- `R(embedBlock s U) ⊗ 1_α` is `R_b(U) ⊗ 1_rest`, reindexed by `regEquiv`. -/
theorem parRep_embedBlock_kron (U : Matrix (Reg b q) (Reg b q) ℂ) :
    parRep p p' (embedBlock s U) ⊗ₖ (1 : Matrix α α ℂ) =
      (parRep p p' U ⊗ₖ (1 : Matrix (RestReg s p p' α q) (RestReg s p p' α q) ℂ)).submatrix
        (regEquiv s p p' α) (regEquiv s p p' α) := by
  rw [← parRep_kron_one_submatrix s p p' α (embedBlock s U) U (embedBlock_apply' s U), submatrix_submatrix,
    Equiv.symm_comp_self, submatrix_id_id]

theorem parRep_kron_submatrix_mem (U : UG (Reg b q)) :
    (parRep p p' (U : Matrix (Reg b q) (Reg b q) ℂ) ⊗ₖ
      (1 : Matrix (RestReg s p p' α q) (RestReg s p p' α q) ℂ)).submatrix (regEquiv s p p' α)
        (regEquiv s p p' α) ∈ unitaryGroup (PReg n q p p' × α) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, conjTranspose_submatrix, submatrix_mul_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, ← parRep_conjTranspose,
    ← parRep_mul, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup U.2, parRep_one, one_kronecker_one,
    submatrix_one_equiv]

/-- `R_b(U) ⊗ 1_rest`, reindexed to the `(p, p')` register by `regEquiv`. -/
def blockMat (U : Matrix (Reg b q) (Reg b q) ℂ) : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  (parRep p p' U ⊗ₖ (1 : Matrix (RestReg s p p' α q) (RestReg s p p' α q) ℂ)).submatrix (regEquiv s p p' α)
    (regEquiv s p p' α)

omit [Fintype α] in
theorem blockMat_one : blockMat (q := q) s p p' α 1 = 1 := by
  rw [blockMat, parRep_one, one_kronecker_one, submatrix_one_equiv]

theorem blockMat_mul (U V : Matrix (Reg b q) (Reg b q) ℂ) :
    blockMat s p p' α (U * V) = blockMat s p p' α U * blockMat s p p' α V := by
  rw [blockMat, blockMat, blockMat, parRep_mul, kron_one_mul]
  exact (submatrix_mul_equiv _ _ _ _ _).symm

/-- The Haar unitary of the block on the `(p, p')` register: `U ↦ R(embedBlock s U) ⊗ 1_α` (`coe_blockRep`). -/
def blockRep : UG (Reg b q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ where
  toFun U := ⟨blockMat s p p' α (U : Matrix (Reg b q) (Reg b q) ℂ), parRep_kron_submatrix_mem s p p' α U⟩
  map_one' := Subtype.ext (blockMat_one s p p' α)
  map_mul' U V := Subtype.ext (blockMat_mul s p p' α (U : Matrix (Reg b q) (Reg b q) ℂ) V)
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun _ _ =>
    (continuous_kron_one (α := RestReg s p p' α q) (continuous_parRep p p' continuous_subtype_val)).matrix_elem _ _)
    _

theorem coe_blockRep (U : UG (Reg b q)) :
    (blockRep s p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (embedBlock s (U : Matrix (Reg b q) (Reg b q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) :=
  (parRep_embedBlock_kron s p p' α _).symm

/-- The Haar twirl `E_B X = ∫ (R(U_B) ⊗ 1) X (R(U_B) ⊗ 1)† dU_B` of the block `B = s(Fin b)`. -/
def blockTwirl : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  groupTwirl (haar (Reg b q)) (blockRep s p p' α)

theorem isCondExp_blockTwirl : IsCondExp (blockTwirl (q := q) s p p' α) := isCondExp_groupTwirl _ _

/-- **The index constant of a block twirl does not depend on `n`:** `twirlDim ≤ (q ^ (b (p + p')))²`. -/
theorem twirlDim_blockRep_le : twirlDim (blockRep (q := q) s p p' α) ≤ (q ^ (b * (p + p'))) ^ 2 := by
  let Lk : Matrix (PReg b q p p') (PReg b q p p') ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
    { toFun := fun Y => (Y ⊗ₖ (1 : Matrix (RestReg s p p' α q) (RestReg s p p' α q) ℂ)).submatrix
        (regEquiv s p p' α) (regEquiv s p p' α)
      map_add' := fun Y Z => by ext; simp [add_mul]
      map_smul' := fun c Y => by ext; simp [mul_assoc] }
  have hsub : Submodule.span ℂ (Set.range fun g => (blockRep (q := q) s p p' α g :
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)) ≤ LinearMap.range Lk := by
    rw [Submodule.span_le]
    rintro _ ⟨U, rfl⟩
    exact ⟨parRep p p' (U : Matrix (Reg b q) (Reg b q) ℂ), rfl⟩
  have hc : Fintype.card (PReg b q p p') = q ^ (b * (p + p')) := by
    simp only [PReg, Reg, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  unfold twirlDim
  calc Module.finrank ℂ (Submodule.span ℂ (Set.range fun g => (blockRep (q := q) s p p' α g :
        Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)))
      ≤ Module.finrank ℂ (LinearMap.range Lk) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℂ (Matrix (PReg b q p p') (PReg b q p p') ℂ) := LinearMap.finrank_range_le Lk
    _ = (q ^ (b * (p + p'))) ^ 2 := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, hc, sq]

end Reg

/-! ## Slices to the ordinary `r`-copy register -/

section Slices

/-- The reordering of `(w, ((x₁, x₂), (y₁, y₂)))` to `(((x₁, y₂), w₁), ((y₁, x₂), w₂))`. -/
def pathShuffle {W₁ W₂ A₁ A₂ : Type*} :
    (W₁ × W₂) × ((A₁ × A₂) × (A₁ × A₂)) ≃ ((A₁ × A₂) × W₁) × ((A₁ × A₂) × W₂) where
  toFun x := (((x.2.1.1, x.2.2.2), x.1.1), ((x.2.2.1, x.2.1.2), x.1.2))
  invFun y := ((y.1.2, y.2.2), ((y.1.1.1, y.2.1.2), (y.2.1.1, y.1.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl

variable (s : Fin b ↪ Fin n) (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The entry bijection behind the slices: `(w, (x, y)) ↦` the entry
`(regEquiv⁻¹((x₁, y₂), w₁), regEquiv⁻¹((y₁, x₂), w₂))`, with `(x₁, x₂) = copySplit x`, `(y₁, y₂) = copySplit y`. -/
def sliceEquiv (q : ℕ) :
    (RestReg s p p' α q × RestReg s p p' α q) × ((Fin (p + p') → Reg b q) × (Fin (p + p') → Reg b q)) ≃
      (PReg n q p p' × α) × (PReg n q p p' × α) :=
  ((Equiv.refl _).prodCongr ((copySplit p p' (Reg b q)).prodCongr (copySplit p p' (Reg b q)))).trans
    (pathShuffle.trans ((regEquiv s p p' α).symm.prodCongr (regEquiv s p p' α).symm))

omit [Fintype α] [DecidableEq α] in
/-- The slice is: reindex by `regEquiv`, take the block `w` of the rest factor, partially transpose the conjugate
copies and reorder the copies. -/
theorem sliceMap_sliceEquiv_eq (w : RestReg s p p' α q × RestReg s p p' α q)
    (Z : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sliceMap (sliceEquiv s p p' α q) w Z =
      (ptSwap (blk (Z.submatrix (regEquiv s p p' α).symm (regEquiv s p p' α).symm) w.1 w.2)).submatrix
        (copySplit p p' (Reg b q)) (copySplit p p' (Reg b q)) := rfl

/-- `R_b(N) = N^{⊗p} ⊗ conj(N)^{⊗p'}` as a Kronecker product. -/
theorem parRep_eq_kron (N : Matrix (Reg b q) (Reg b q) ℂ) :
    parRep p p' N = rCopy p N ⊗ₖ (rCopy p' N).map (starRingEnd ℂ) := by
  ext x y
  simp [parRep, rCopy, kroneckerMap_apply, map_prod]

/-- `N^{⊗p} ⊗ N^{⊗p'}` reordered as `p + p'` copies is `N^{⊗(p + p')}`. -/
theorem rCopy_kron_submatrix (N : Matrix (Reg b q) (Reg b q) ℂ) :
    (rCopy p N ⊗ₖ rCopy p' N).submatrix (copySplit p p' (Reg b q)) (copySplit p p' (Reg b q)) =
      rCopy (p + p') N := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, rCopy, of_apply, copySplit_apply]
  rw [Fin.prod_univ_add]

/-- **Mixed to ordinary sector.** Partial transposition of the `p'` conjugate copies turns the conjugation by
`R_b(N) = N^{⊗p} ⊗ N̄^{⊗p'}` into the conjugation by `N^{⊗(p + p')}`. -/
theorem ptSwap_parRep_conj (N : Matrix (Reg b q) (Reg b q) ℂ) (Y : Matrix (PReg b q p p') (PReg b q p p') ℂ) :
    (ptSwap (parRep p p' N * Y * (parRep p p' N)ᴴ)).submatrix (copySplit p p' (Reg b q))
        (copySplit p p' (Reg b q)) =
      rCopy (p + p') N * (ptSwap Y).submatrix (copySplit p p' (Reg b q)) (copySplit p p' (Reg b q)) *
        (rCopy (p + p') N)ᴴ := by
  rw [parRep_eq_kron, ptSwap_kron_conj, submatrix_conj, rCopy_kron_submatrix]

/-- **The slices intertwine the conjugations**: for `M x y = N (x ∘ s) (y ∘ s) · δ(outside)`, the slice of
`(R(M) ⊗ 1) X (R(M) ⊗ 1)†` is `N^{⊗r} X_w (N^{⊗r})†`, `r = p + p'`. -/
theorem sliceMap_sliceEquiv_conj (w : RestReg s p p' α q × RestReg s p p' α q) (M : Matrix (Reg n q) (Reg n q) ℂ)
    (N : Matrix (Reg b q) (Reg b q) ℂ)
    (h : ∀ x y, M x y =
      N (fun j => x (s j)) (fun j => y (s j)) * (if ∀ o : OutSite s, x o.1 = y o.1 then 1 else 0))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sliceMap (sliceEquiv s p p' α q) w
        ((parRep p p' M ⊗ₖ (1 : Matrix α α ℂ)) * X * (parRep p p' M ⊗ₖ (1 : Matrix α α ℂ))ᴴ) =
      rCopy (p + p') N * sliceMap (sliceEquiv s p p' α q) w X * (rCopy (p + p') N)ᴴ := by
  rw [sliceMap_sliceEquiv_eq, sliceMap_sliceEquiv_eq, submatrix_conj, parRep_kron_one_submatrix s p p' α M N h,
    blk_kron_one_conj, ptSwap_parRep_conj]

/-- The slices turn the twirl over a Haar gate on the block edge `i` into the ordinary `r`-copy edge twirl
`E^{(r)}_{i,i+1}` of `PathGapGe`. Any continuous representation with the values `R(embedGate (blockEdge s i) u) ⊗ 1`
can be used (for instance `parRepA p p' α ∘ gateRep (blockEdge s i)` of `StrongKDesign/Middle/LawCE.lean`). -/
theorem sliceMap_groupTwirl_edge (w : RestReg s p p' α q × RestReg s p p' α q) (i : Fin (b - 1))
    (π : UG (Fin q × Fin q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ)
    (hπ : ∀ u, (π u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (embedGate (blockEdge s i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
        (1 : Matrix α α ℂ))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sliceMap (sliceEquiv s p p' α q) w (groupTwirl (haar (Fin q × Fin q)) π X) =
      edgeTwirlR q (p + p') (pathEdge b i) (sliceMap (sliceEquiv s p p' α q) w X) := by
  rw [groupTwirl_apply, sliceMap_mint]
  have h2 : (fun u : UG (Fin q × Fin q) => sliceMap (sliceEquiv s p p' α q) w
      ((π u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) * X *
        (π u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)ᴴ)) =
      fun u : UG (Fin q × Fin q) =>
        rCopy (p + p') (embedGate (pathEdge b i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
        sliceMap (sliceEquiv s p p' α q) w X *
        (rCopy (p + p') (embedGate (pathEdge b i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))ᴴ := by
    funext u
    rw [hπ u]
    exact sliceMap_sliceEquiv_conj s p p' α w _ _ (embedGate_mapEdge_apply s _ _) X
  rw [h2]
  rfl

/-- The slices turn the block twirl `E_B` into the ordinary `r`-copy global twirl `E^{(r)}_{[b]}` of
`PathGapGe`. -/
theorem sliceMap_blockTwirl (w : RestReg s p p' α q × RestReg s p p' α q)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sliceMap (sliceEquiv s p p' α q) w (blockTwirl s p p' α X) =
      globalTwirlR q (p + p') b (sliceMap (sliceEquiv s p p' α q) w X) := by
  rw [blockTwirl, groupTwirl_apply, sliceMap_mint]
  have h2 : (fun U : UG (Reg b q) => sliceMap (sliceEquiv s p p' α q) w
      ((blockRep s p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) * X *
        (blockRep s p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)ᴴ)) =
      fun U : UG (Reg b q) => rCopy (p + p') (U : Matrix (Reg b q) (Reg b q) ℂ) * sliceMap (sliceEquiv s p p' α q) w X *
        (rCopy (p + p') (U : Matrix (Reg b q) (Reg b q) ℂ))ᴴ := by
    funext U
    rw [coe_blockRep]
    exact sliceMap_sliceEquiv_conj s p p' α w _ _ (embedBlock_apply' s _) X
  rw [h2]
  rfl

end Slices

end StrongKDesign

end
