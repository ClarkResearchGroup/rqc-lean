import Designs.ApproxDesign.TraceNorm
import Designs.Operational.AdditiveFromRelative
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SiteTwirl
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SmoothCaps

/-!
# A register that stores a relabelling of the sites

The start value of the Bell-pair weights needs a state that is invariant under permutations of the sites. Given a state `X`,
the state `symState X` has one more classical register: it holds a uniformly random permutation `ν`, and the system is
`siteShift ν X`.

## Main results

* **`SiteLaw.ch_siteShift`**, `Circuit.shiftInv`: the law of a circuit does not depend on the names of the sites;
* `siteTwAll_siteShift`: the one-site twirls commute with a relabelling of the sites;
* **`Circuit.exists_symmetrized`**: a typical state can be replaced by a typical state whose error after
  the one-site twirls is at least as large, and whose weights of the Bell pairs on at most `ℓ` sites are at most three times
  the uniform ones after `a` steps and any further gates.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

variable {n q p p' r r' : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-! ## Relabelling the sites commutes with the averages -/

theorem SiteLaw.ch_siteShift (L : SiteLaw n) (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) :
    L.ch q p p' α (siteShift ν X) = siteShift ν (L.ch q p p' α X) := by
  have h : siteShift ν (∑ ω, L.wt ω • chanList p p' α (L.gates ω) X) =
      ∑ ω, L.wt ω • siteShift ν (chanList p p' α (L.gates ω) X) := by
    rw [siteShift_sum]
    rfl
  rw [L.ch_apply, L.ch_apply, h, ← Equiv.sum_comp (L.shift ν)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [L.wt_shift, L.gates_shift, siteShift_chanList]

/-- The law of the circuit does not depend on the names of the sites. -/
def Circuit.ShiftInv (𝒞 : Circuit n) : Prop :=
  ∀ (q p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (T : ℕ) (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α),
    𝒞.run q p p' α T (siteShift ν X) = siteShift ν (𝒞.run q p p' α T X)

theorem Circuit.shiftInv (𝒞 : Circuit n) : 𝒞.ShiftInv :=
  fun _ _ _ _ _ _ T ν X => (𝒞.many T).ch_siteShift ν X

theorem shiftInv_matchCircuit : (matchCircuit n).ShiftInv := (matchCircuit n).shiftInv

theorem shiftInv_pairCircuit (hn : 2 ≤ n) : (pairCircuit hn).ShiftInv := (pairCircuit hn).shiftInv

/-- The permutation matrix that relabels the sites of one copy. -/
def permSites (q : ℕ) (ν : Equiv.Perm (Fin n)) : Matrix (Reg n q) (Reg n q) ℂ :=
  (1 : Matrix (Reg n q) (Reg n q) ℂ).submatrix (Equiv.arrowCongr ν.symm (Equiv.refl (Fin q))) id

theorem permSites_mem (ν : Equiv.Perm (Fin n)) : permSites q ν ∈ unitaryGroup (Reg n q) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, permSites, conjTranspose_submatrix, conjTranspose_one,
    submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]

omit [Fintype α] in
theorem parRep_permSites (ν : Equiv.Perm (Fin n)) :
    parRep p p' (permSites q ν) ⊗ₖ (1 : Matrix α α ℂ) =
      (1 : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ).submatrix (MatchAdd.siteEquiv n q p p' α ν) id := by
  ext ⟨x, a⟩ ⟨y, b⟩
  have h : parRep p p' (permSites q ν) x y = parRep p p' (1 : Matrix (Reg n q) (Reg n q) ℂ)
      (MatchAdd.siteEquiv n q p p' α ν (x, a)).1 y := rfl
  rw [kroneckerMap_apply, h, parRep_one, submatrix_apply, id_eq, one_apply, one_apply, one_apply, ite_zero_mul_ite_zero,
    mul_one]
  exact if_congr Prod.mk_inj.symm rfl rfl

theorem parRepA_permSites_conj (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) :
    (parRepA p p' α ⟨permSites q ν, permSites_mem ν⟩ : SecOp n q p p' α) * X *
      (parRepA p p' α ⟨permSites q ν, permSites_mem ν⟩ : SecOp n q p p' α)ᴴ = siteShift ν X := by
  have h : ∀ Y : SecOp n q p p' α,
      (1 : SecOp n q p p' α).submatrix (MatchAdd.siteEquiv n q p p' α ν) id * Y *
        ((1 : SecOp n q p p' α).submatrix (MatchAdd.siteEquiv n q p p' α ν) id)ᴴ = siteShift ν Y := by
    intro Y
    have h1 : (1 : SecOp n q p p' α).submatrix (MatchAdd.siteEquiv n q p p' α ν) id * Y =
        Y.submatrix (MatchAdd.siteEquiv n q p p' α ν) id :=
      one_submatrix_mul (MatchAdd.siteEquiv n q p p' α ν) (Equiv.refl _) Y
    have h2 : Y.submatrix (MatchAdd.siteEquiv n q p p' α ν) id *
        (1 : SecOp n q p p' α).submatrix id (MatchAdd.siteEquiv n q p p' α ν) = siteShift ν Y :=
      mul_submatrix_one (Equiv.refl _) (MatchAdd.siteEquiv n q p p' α ν) (Y.submatrix (MatchAdd.siteEquiv n q p p' α ν) id)
    rw [conjTranspose_submatrix, conjTranspose_one, h1, h2]
  rw [coe_parRepA, parRep_permSites]
  exact h X

theorem haarCE_siteShift (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) :
    haarCE p p' α (siteShift ν X) = siteShift ν (haarCE p p' α X) := by
  have hcomm : ∀ Y : SecOp n q p p' α, siteShift ν (haarCE p p' α Y) = haarCE p p' α Y := fun Y => by
    rw [← parRepA_permSites_conj]
    exact (Rqc.inRepCommutant_groupTwirl (haar (Reg n q)) (parRepA p p' α) Y).conj_eq _
  rw [hcomm, Matrix.ext_iff_trace_mul_right]
  intro Y
  rw [(isCondExp_haarCE p p' α).trace_mul, (isCondExp_haarCE p p' α).trace_mul]
  have h : siteShift ν X * haarCE p p' α Y = siteShift ν (X * haarCE p p' α Y) := by
    rw [siteShift_mul, hcomm]
  rw [h, trace_siteShift]

/-! ## The one-site twirls and relabellings -/

omit [Fintype α] [DecidableEq α] in
theorem siteShift_siteShift_symm (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) :
    siteShift ν (siteShift ν.symm X) = X := by
  ext x y
  exact congrArg₂ X ((MatchAdd.siteEquiv n q p p' α ν).symm_apply_apply x)
    ((MatchAdd.siteEquiv n q p p' α ν).symm_apply_apply y)

/-- Relabelling a unitary of the region `B` gives a unitary of the relabelled region. -/
theorem exists_embedRegion_shift (ν : Equiv.Perm (Fin n)) (B : Finset (Fin n)) (u : UG (↥B → Fin q)) :
    ∃ v : UG (↥(B.map ν.symm.toEmbedding) → Fin q),
      (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)).submatrix (fun a k => a (ν.symm k))
          (fun a k => a (ν.symm k)) =
        embedRegion (B.map ν.symm.toEmbedding) (v : Matrix _ _ ℂ) := by
  obtain ⟨e, he⟩ : ∃ e : ↥B ≃ ↥(B.map ν.symm.toEmbedding), ∀ k, (e k : Fin n) = ν.symm k :=
    ⟨ν.symm.subtypeEquiv fun k => (Finset.mem_map' ν.symm.toEmbedding).symm, fun _ => rfl⟩
  have hu : (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ).submatrix (Equiv.arrowCongr e.symm (Equiv.refl (Fin q)))
      (Equiv.arrowCongr e.symm (Equiv.refl (Fin q))) ∈ unitaryGroup (↥(B.map ν.symm.toEmbedding) → Fin q) ℂ := by
    rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, conjTranspose_submatrix, submatrix_mul_equiv,
      Rqc.mem_unitaryGroup_iff_conjTranspose_mul.1 u.2, submatrix_one_equiv]
  refine ⟨⟨_, hu⟩, ?_⟩
  ext a b
  have hr : ∀ c : Reg n q, restrictB B (fun k => c (ν.symm k)) =
      Equiv.arrowCongr e.symm (Equiv.refl (Fin q)) (restrictB (B.map ν.symm.toEmbedding) c) := by
    intro c
    funext k
    exact congrArg c (he k).symm
  simp only [submatrix_apply, embedRegion, of_apply, hr]
  exact if_congr (forall_not_map_iff ν.symm B fun t => a t = b t) rfl rfl

theorem inRepCommutant_siteShift (ν : Equiv.Perm (Fin n)) (B : Finset (Fin n)) {Y : SecOp n q p p' α}
    (hY : Rqc.InRepCommutant ((parRepA p p' α).comp (regionRep (B.map ν.symm.toEmbedding))) Y) :
    Rqc.InRepCommutant ((parRepA p p' α).comp (regionRep B)) (siteShift ν Y) := by
  intro u
  obtain ⟨v, hv⟩ := exists_embedRegion_shift ν B u
  have hc : ∀ (C : Finset (Fin n)) (w : UG (↥C → Fin q)),
      (((parRepA p p' α).comp (regionRep C)) w : SecOp n q p p' α) =
        parRep p p' (embedRegion C (w : Matrix (↥C → Fin q) (↥C → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) := fun _ _ => rfl
  have hs : ∀ M : Matrix (Reg n q) (Reg n q) ℂ, siteShift ν.symm (parRep p p' M ⊗ₖ (1 : Matrix α α ℂ)) =
      parRep p p' (M.submatrix (fun a k => a (ν.symm k)) (fun a k => a (ν.symm k))) ⊗ₖ (1 : Matrix α α ℂ) := by
    intro M
    ext ⟨x, s⟩ ⟨y, t⟩
    rfl
  have h : (((parRepA p p' α).comp (regionRep B)) u : SecOp n q p p' α) =
      siteShift ν (((parRepA p p' α).comp (regionRep (B.map ν.symm.toEmbedding))) v : SecOp n q p p' α) := by
    rw [hc, hc, ← hv, ← hs, siteShift_siteShift_symm]
  rw [h, ← siteShift_mul, ← siteShift_mul, hY v]

theorem regionCE_siteShift (ν : Equiv.Perm (Fin n)) (B : Finset (Fin n)) (X : SecOp n q p p' α) :
    regionCE p p' α B (siteShift ν X) = siteShift ν (regionCE p p' α (B.map ν.symm.toEmbedding) X) := by
  have hE := isCondExp_regionCE (q := q) p p' α B
  have hF := isCondExp_regionCE (q := q) p p' α (B.map ν.symm.toEmbedding)
  have hW : regionCE p p' α B (siteShift ν (regionCE p p' α (B.map ν.symm.toEmbedding) X)) =
      siteShift ν (regionCE p p' α (B.map ν.symm.toEmbedding) X) :=
    Rqc.groupTwirl_of_inRepCommutant _ (inRepCommutant_siteShift ν B (Rqc.inRepCommutant_groupTwirl _ _ X))
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = siteShift ν.symm (regionCE p p' α B Y) := ⟨_, rfl⟩
  have hsZ : siteShift ν Z = regionCE p p' α B Y := by rw [hZ, siteShift_siteShift_symm]
  have hZfix : regionCE p p' α (B.map ν.symm.toEmbedding) Z = Z := by
    refine Rqc.groupTwirl_of_inRepCommutant _ ?_
    rw [hZ]
    refine inRepCommutant_siteShift ν.symm _ ?_
    rw [Equiv.symm_symm, map_symm_map]
    exact Rqc.inRepCommutant_groupTwirl _ _ Y
  rw [hE.trace_mul, ← hsZ, ← siteShift_mul, trace_siteShift]
  conv_lhs => rw [← hZfix]
  rw [← hF.trace_mul, ← trace_siteShift ν (_ * Z), siteShift_mul, hsZ, ← hE.trace_mul, hW]

theorem siteTwAll_siteShift (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' α) :
    siteTwAll p p' α (siteShift ν X) = siteShift ν (siteTwAll p p' α X) := by
  have h : ∀ (P : List (Finset (Fin n))) (Y : SecOp n q p p' α), ceComp (regionCE p p' α) P (siteShift ν Y) =
      siteShift ν (ceComp (regionCE p p' α) (P.map fun A => A.map ν.symm.toEmbedding) Y) := by
    intro P
    induction P with
    | nil => exact fun _ => rfl
    | cons A P ih =>
      intro Y
      show ceComp (regionCE p p' α) P (regionCE p p' α A (siteShift ν Y)) = _
      rw [regionCE_siteShift, ih]
      rfl
  have hperm : ((singlesP n).map fun A => A.map ν.symm.toEmbedding).Perm (singlesP n) := by
    have e : (singlesP n).map (fun A => A.map ν.symm.toEmbedding) =
        ((List.finRange n).map ν.symm).map fun x => ({x} : Finset (Fin n)) := by
      unfold singlesP
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => Finset.map_singleton _ _
    rw [e]
    exact (Equiv.Perm.map_finRange_perm ν.symm).map _
  have hc : ceComp (regionCE (q := q) p p' α) ((singlesP n).map fun A => A.map ν.symm.toEmbedding) =
      ceComp (regionCE p p' α) (singlesP n) := by
    refine ceComp_perm hperm fun a ha b hb => ?_
    have hs : ∀ c ∈ (singlesP n).map (fun A => A.map ν.symm.toEmbedding), ∃ x : Fin n, c = {x} := by
      intro c hc
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 (hperm.subset hc)
      exact ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := hs a ha
    obtain ⟨y, rfl⟩ := hs b hb
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · exact regionCE_comm_of_disjoint p p' α (Finset.disjoint_singleton.2 hxy)
  unfold siteTwAll
  rw [h, hc]

/-! ## Blocks in the reference -/

/-- The block of `Z` between the values `s` and `t` of the reference. -/
def blk (s t : β) (Z : SecOp n q p p' β) : SecOp n q p p' Unit :=
  Z.submatrix (fun z => (z.1, s)) (fun z => (z.1, t))

theorem blk_gateCE (e : Edge n) (s t : β) (Z : SecOp n q p p' β) :
    blk s t (gateCE p p' β e Z) = gateCE p p' Unit e (blk s t Z) := by
  ext ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
  show gateCE p p' β e Z (x, s) (y, t) = _
  rw [gateCE_entry, gateCE_entry]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [kronOne_conj_apply, kronOne_conj_apply]
  rfl

theorem blk_haarCE (s t : β) (Z : SecOp n q p p' β) : blk s t (haarCE p p' β Z) = haarCE p p' Unit (blk s t Z) := by
  ext ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
  show haarCE p p' β Z (x, s) (y, t) = _
  rw [haarCE_entry, haarCE_entry]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [kronOne_conj_apply, kronOne_conj_apply]
  rfl

theorem blk_regionCE (B : Finset (Fin n)) (s t : β) (Z : SecOp n q p p' β) :
    blk s t (regionCE p p' β B Z) = regionCE p p' Unit B (blk s t Z) := by
  ext ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
  show regionCE p p' β B Z (x, s) (y, t) = _
  rw [regionCE_entry, regionCE_entry]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [kronOne_conj_apply, kronOne_conj_apply]
  rfl

theorem blk_siteTwAll (s t : β) (Z : SecOp n q p p' β) :
    blk s t (siteTwAll p p' β Z) = siteTwAll p p' Unit (blk s t Z) := by
  have h : ∀ (P : List (Finset (Fin n))) (Y : SecOp n q p p' β),
      blk s t (ceComp (regionCE p p' β) P Y) = ceComp (regionCE p p' Unit) P (blk s t Y) := by
    intro P
    induction P with
    | nil => exact fun _ => rfl
    | cons A P ih =>
      intro Y
      show blk s t (ceComp (regionCE p p' β) P (regionCE p p' β A Y)) = _
      rw [ih, blk_regionCE]
      rfl
  exact h _ Z

theorem blk_chanList (l : List (Edge n)) (s t : β) (Z : SecOp n q p p' β) :
    blk s t (chanList p p' β l Z) = chanList p p' Unit l (blk s t Z) := by
  induction l generalizing Z with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, blk_gateCE]

theorem blk_ch (L : SiteLaw n) (s t : β) (Z : SecOp n q p p' β) :
    blk s t (L.ch q p p' β Z) = L.ch q p p' Unit (blk s t Z) := by
  have h : blk s t (∑ ω, L.wt ω • chanList p p' β (L.gates ω) Z) =
      ∑ ω, L.wt ω • blk s t (chanList p p' β (L.gates ω) Z) := by
    ext x y
    simp only [blk, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [L.ch_apply, L.ch_apply, h]
  exact Finset.sum_congr rfl fun ω _ => by rw [blk_chanList]

/-! ## The reduced operator on the system -/

/-- The partial trace over the reference. -/
def refTr (Z : SecOp n q p p' β) : SecOp n q p p' Unit := ∑ b, blk b b Z

omit [DecidableEq β] in
theorem refTr_apply (Z : SecOp n q p p' β) (x y : PReg n q p p') (u v : Unit) :
    refTr Z (x, u) (y, v) = ∑ b, Z (x, b) (y, b) := by
  simp only [refTr, Matrix.sum_apply, blk, submatrix_apply]

omit [DecidableEq β] in
theorem trace_refTr (Z : SecOp n q p p' β) : (refTr Z).trace = Z.trace := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, refTr_apply, Finset.univ_unique, Finset.sum_singleton]

theorem refTr_ch (L : SiteLaw n) (Z : SecOp n q p p' β) : refTr (L.ch q p p' β Z) = L.ch q p p' Unit (refTr Z) := by
  unfold refTr
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ => blk_ch L b b Z

theorem refTr_chanList (l : List (Edge n)) (Z : SecOp n q p p' β) :
    refTr (chanList p p' β l Z) = chanList p p' Unit l (refTr Z) := by
  unfold refTr
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ => blk_chanList l b b Z

omit [DecidableEq β] in
theorem posSemidef_refTr {Z : SecOp n q p p' β} (hZ : Z.PosSemidef) : (refTr Z).PosSemidef :=
  posSemidef_sum _ fun _ _ => hZ.submatrix _

omit [DecidableEq β] in
theorem refTr_mem_stateSet {Z : SecOp n q p p' β} (hZ : Z ∈ Rqc.stateSet (PReg n q p p' × β)) :
    refTr Z ∈ Rqc.stateSet (PReg n q p p' × Unit) :=
  ⟨posSemidef_refTr hZ.1, by rw [trace_refTr]; exact hZ.2⟩

theorem refTr_latPair_mul (V : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) (Z : SecOp n q (r + 1) (r' + 1) β) :
    refTr (latPair β V i j * Z) = latPair Unit V i j * refTr Z := by
  ext ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
  have h1 : ∀ b, (latPair (q := q) β V i j * Z : SecOp n q (r + 1) (r' + 1) β) (x, b) (y, b) =
      ∑ x', latPair (q := q) Unit V i j (x, ()) (x', ()) * Z (x', b) (y, b) := by
    intro b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [latPair_eq_kron_unit (α := β)]
    simp only [kroneckerMap_apply, of_apply, one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [refTr_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [h1, Finset.univ_unique, Finset.sum_singleton, refTr_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem trace_latPair_mul_refTr (V : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (Z : SecOp n q (r + 1) (r' + 1) β) : (latPair β V i j * Z).trace = (latPair Unit V i j * refTr Z).trace := by
  rw [← refTr_latPair_mul, trace_refTr]

theorem typ_refTr {x : ℝ} {Z : SecOp n q (r + 1) (r' + 1) β} (hZ : Typ x Z) : Typ x (refTr Z) := by
  intro V i j hV
  rw [← refTr_latPair_mul, hZ V i j hV]
  unfold refTr
  exact Finset.sum_eq_zero fun _ _ => rfl

omit [DecidableEq β] in
theorem refTr_siteShift (ν : Equiv.Perm (Fin n)) (Z : SecOp n q p p' β) :
    refTr (siteShift ν Z) = siteShift ν (refTr Z) := by
  unfold refTr
  rw [siteShift_sum]
  rfl

/-! ## Block diagonal operators -/

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The operator with the blocks `M ν`, diagonal in the register `R`. -/
def bd (M : R → SecOp n q p p' α) : SecOp n q p p' (α × R) :=
  (blockDiagonal M).submatrix (Equiv.prodAssoc (PReg n q p p') α R).symm (Equiv.prodAssoc (PReg n q p p') α R).symm

omit [Fintype α] [DecidableEq α] [Fintype R] in
theorem bd_apply (M : R → SecOp n q p p' α) (x y : PReg n q p p') (a b : α) (ν μ : R) :
    bd M (x, (a, ν)) (y, (b, μ)) = if ν = μ then M ν (x, a) (y, b) else 0 := rfl

omit [DecidableEq α] in
theorem bd_mul (M N : R → SecOp n q p p' α) : bd M * bd N = bd fun ν => M ν * N ν := by
  unfold bd
  rw [submatrix_mul_equiv, ← blockDiagonal_mul]

omit [Fintype α] [DecidableEq α] [Fintype R] in
theorem bd_conjTranspose (M : R → SecOp n q p p' α) : (bd M)ᴴ = bd fun ν => (M ν)ᴴ := by
  unfold bd
  rw [conjTranspose_submatrix, blockDiagonal_conjTranspose]

omit [Fintype α] [Fintype R] in
theorem bd_one : bd (fun _ : R => (1 : SecOp n q p p' α)) = 1 := by
  ext ⟨x, a, ν⟩ ⟨y, b, μ⟩
  rw [bd_apply]
  simp only [one_apply, Prod.mk.injEq, ite_and]
  by_cases h : ν = μ
  · simp [h]
  · simp [h]

omit [DecidableEq α] in
theorem trace_bd (M : R → SecOp n q p p' α) : (bd M).trace = ∑ ν, (M ν).trace := by
  rw [bd, Rqc.trace_submatrix_equiv, trace_blockDiagonal]

omit [DecidableEq α] in
theorem posSemidef_bd {M : R → SecOp n q p p' α} (hM : ∀ ν, (M ν).PosSemidef) : (bd M).PosSemidef := by
  have h : ∀ ν, ∃ B : SecOp n q p p' α, M ν = Bᴴ * B := fun ν => by
    classical exact Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef (hM ν)
  choose B hB using h
  have e : bd M = (bd B)ᴴ * bd B := by
    rw [bd_conjTranspose, bd_mul]
    exact congrArg bd (funext hB)
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

omit [Fintype α] [DecidableEq α] [Fintype R] in
theorem blk_bd (M : R → SecOp n q p p' α) (a b : α) (ν μ : R) :
    blk (a, ν) (b, μ) (bd M) = if ν = μ then blk a b (M ν) else 0 := by
  by_cases h : ν = μ
  · rw [ite_eq_left h]
    ext x y
    exact (bd_apply M x.1 y.1 a b ν μ).trans (ite_eq_left h)
  · rw [ite_eq_right h]
    ext x y
    exact (bd_apply M x.1 y.1 a b ν μ).trans (ite_eq_right h)

omit [Fintype α] [DecidableEq α] [Fintype R] in
/-- A map that acts on every block by `H` acts on block diagonal operators blockwise. -/
theorem map_bd (F : SecOp n q p p' (α × R) →ₗ[ℂ] SecOp n q p p' (α × R))
    (G : SecOp n q p p' α →ₗ[ℂ] SecOp n q p p' α) (H : SecOp n q p p' Unit →ₗ[ℂ] SecOp n q p p' Unit)
    (hF : ∀ s t Z, blk s t (F Z) = H (blk s t Z)) (hG : ∀ s t W, blk s t (G W) = H (blk s t W))
    (M : R → SecOp n q p p' α) : F (bd M) = bd fun ν => G (M ν) := by
  ext ⟨x, a, ν⟩ ⟨y, b, μ⟩
  have h1 : F (bd M) (x, (a, ν)) (y, (b, μ)) = blk (a, ν) (b, μ) (F (bd M)) (x, ()) (y, ()) := rfl
  rw [h1, hF, blk_bd, bd_apply]
  split_ifs
  · rw [← hG]
    rfl
  · rw [map_zero]
    rfl

theorem chanList_bd (l : List (Edge n)) (M : R → SecOp n q p p' α) :
    chanList p p' (α × R) l (bd M) = bd fun ν => chanList p p' α l (M ν) :=
  map_bd _ _ (chanList p p' Unit l) (blk_chanList l) (blk_chanList l) M

theorem ch_bd (L : SiteLaw n) (M : R → SecOp n q p p' α) :
    L.ch q p p' (α × R) (bd M) = bd fun ν => L.ch q p p' α (M ν) :=
  map_bd _ _ (L.ch q p p' Unit) (blk_ch L) (blk_ch L) M

theorem haarCE_bd (M : R → SecOp n q p p' α) : haarCE p p' (α × R) (bd M) = bd fun ν => haarCE p p' α (M ν) :=
  map_bd _ _ (haarCE p p' Unit) blk_haarCE blk_haarCE M

theorem siteTwAll_bd (M : R → SecOp n q p p' α) :
    siteTwAll p p' (α × R) (bd M) = bd fun ν => siteTwAll p p' α (M ν) :=
  map_bd _ _ (siteTwAll p p' Unit) blk_siteTwAll blk_siteTwAll M

omit [Fintype α] [Fintype R] in
theorem latPair_bd (V : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (q := q) (α × R) V i j = bd fun _ : R => latPair α V i j := by
  ext ⟨x, a, ν⟩ ⟨y, b, μ⟩
  rw [bd_apply, latPair_eq_kron_unit (α := α × R), latPair_eq_kron_unit (α := α)]
  simp only [kroneckerMap_apply, of_apply, one_apply, Prod.mk.injEq, ite_and]
  by_cases h : ν = μ
  · simp [h]
  · simp [h]

/-! ## Signs -/

/-- A Hermitian unitary never exceeds the trace norm. -/
theorem re_trace_sign_mul_le {m : Type} [Fintype m] [DecidableEq m] {S A : Matrix m m ℂ} (hS : Sᴴ = S) (hS2 : S * S = 1)
    (hA : A.IsHermitian) : (S * A).trace.re ≤ ApproxDesign.traceNorm A := by
  have hpos : ∀ T : Matrix m m ℂ, Tᴴ = T → T * T = 1 → ((2 : ℂ)⁻¹ • (1 + T)).PosSemidef := by
    intro T hT hT2
    have e : (2 : ℂ)⁻¹ • (1 + T) = ((2 : ℂ)⁻¹ • (1 + T))ᴴ * ((2 : ℂ)⁻¹ • (1 + T)) := by
      have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [star_inv₀]
        exact congrArg _ (Complex.conj_ofNat 2)
      have h3 : (1 + T) * (1 + T) = (2 : ℂ) • (1 + T) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hT2, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
          two_smul, add_comm T 1]
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, hT, h2, Matrix.smul_mul, Matrix.mul_smul, h3,
        smul_smul, smul_smul]
      norm_num
    rw [e]
    exact posSemidef_conjTranspose_mul_self _
  have h1 := ApproxDesign.sum_abs_trace_le_traceNorm hA (M := fun b : Bool => (2 : ℂ)⁻¹ • (1 + cond b S (-S)))
    (fun b => by
      cases b
      · exact hpos (-S) (by rw [conjTranspose_neg, hS]) (by rw [neg_mul_neg, hS2])
      · exact hpos S hS hS2)
    (by
      rw [Fintype.sum_bool]
      show (2 : ℂ)⁻¹ • (1 + S) + (2 : ℂ)⁻¹ • (1 + -S) = 1
      rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ (1 : Matrix m m ℂ), smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul])
  rw [Fintype.sum_bool] at h1
  have h2 : (S * A).trace.re = (((2 : ℂ)⁻¹ • (1 + S)) * A).trace.re - (((2 : ℂ)⁻¹ • (1 + -S)) * A).trace.re := by
    rw [← Complex.sub_re, ← trace_sub, ← Matrix.sub_mul, ← smul_sub, add_sub_add_left_eq_sub, sub_neg_eq_add,
      ← two_smul ℂ S, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [h2]
  exact (sub_le_sub (le_abs_self _) (neg_abs_le _)).trans ((sub_neg_eq_add _ _).le.trans h1)

/-! ## The state with the register -/

/-- The register holds a uniformly random relabelling `ν`, and the system is `siteShift ν X`. -/
def symState (X : SecOp n q p p' α) : SecOp n q p p' (α × Equiv.Perm (Fin n)) :=
  bd fun ν => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • siteShift ν X

omit [DecidableEq α] in
theorem sum_card_inv_mul (c : ℝ) :
    ∑ _ν : Equiv.Perm (Fin n), (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * c = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

omit [DecidableEq α] in
theorem symState_mem_stateSet {X : SecOp n q p p' α} (hX : X ∈ Rqc.stateSet (PReg n q p p' × α)) :
    symState X ∈ Rqc.stateSet (PReg n q p p' × (α × Equiv.Perm (Fin n))) := by
  refine ⟨posSemidef_bd fun ν => (hX.1.submatrix (MatchAdd.siteEquiv n q p p' α ν)).smul
    (inv_nonneg.2 (Nat.cast_nonneg _)), ?_⟩
  unfold symState
  rw [trace_bd, Complex.re_sum]
  refine (Finset.sum_congr rfl fun ν _ => ?_).trans (sum_card_inv_mul 1)
  rw [trace_smul, Complex.smul_re, smul_eq_mul, trace_siteShift, hX.2]

theorem typ_symState {x : ℝ} {X : SecOp n q (r + 1) (r' + 1) α} (hX : Typ x X) : Typ x (symState X) := by
  intro V i j hV
  unfold symState
  rw [latPair_bd, bd_mul]
  have h : (fun ν : Equiv.Perm (Fin n) => latPair α V i j *
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • siteShift ν X)) = fun _ => 0 := by
    funext ν
    rw [Matrix.mul_smul, typ_siteShift hX ν V i j hV, smul_zero]
  rw [h]
  unfold bd
  have h0 : (fun _ : Equiv.Perm (Fin n) => (0 : SecOp n q (r + 1) (r' + 1) α)) = 0 := rfl
  rw [h0, blockDiagonal_zero, submatrix_zero]
  rfl

omit [DecidableEq α] in
theorem siteInv_refTr_symState (X : SecOp n q p p' α) : SiteInv (refTr (symState X)) := by
  have e : refTr (symState X) = ∑ ν : Equiv.Perm (Fin n),
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • siteShift ν (refTr X) := by
    have h : ∀ (a : α) (ν : Equiv.Perm (Fin n)), blk (a, ν) (a, ν) (symState X) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • blk a a (siteShift ν X) := by
      intro a ν
      unfold symState
      rw [blk_bd, ite_eq_left rfl]
      rfl
    unfold refTr
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [h]
    rw [← Finset.smul_sum]
    exact congrArg (fun w => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • w) (refTr_siteShift ν X)
  intro μ
  have h1 : siteShift μ (refTr (symState X)) = ∑ ν : Equiv.Perm (Fin n),
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • siteShift (μ * ν) (refTr X) := by
    rw [e, siteShift_sum]
    rfl
  rw [h1, e]
  exact Equiv.sum_comp (Equiv.mulLeft μ) fun ν => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • siteShift ν (refTr X)

/-- **The error does not decrease.** -/
theorem traceNorm_le_symState (𝒞 : Circuit n) (hinv : 𝒞.ShiftInv) {X : SecOp n q p p' α} (hX : X.IsHermitian) (T : ℕ) :
    ApproxDesign.traceNorm (siteTwAll p p' α (𝒞.run q p p' α T X) - haarCE p p' α X) ≤
      ApproxDesign.traceNorm
        (siteTwAll p p' (α × Equiv.Perm (Fin n)) (𝒞.run q p p' (α × Equiv.Perm (Fin n)) T (symState X)) -
        haarCE p p' (α × Equiv.Perm (Fin n)) (symState X)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = siteTwAll p p' α (𝒞.run q p p' α T X) - haarCE p p' α X := ⟨_, rfl⟩
  have htw : ∀ (β : Type) [Fintype β] [DecidableEq β] (Y : SecOp n q p p' β), Y.IsHermitian →
      (siteTwAll p p' β Y).IsHermitian := by
    intro β _ _ Y hY
    show (siteTwAll p p' β Y)ᴴ = _
    rw [conjTranspose_siteTwAll, hY.eq]
  have hhaar : ∀ (β : Type) [Fintype β] [DecidableEq β] (Y : SecOp n q p p' β), Y.IsHermitian →
      (haarCE p p' β Y).IsHermitian := by
    intro β _ _ Y hY
    show (haarCE p p' β Y)ᴴ = _
    unfold haarCE
    rw [Rqc.conjTranspose_groupTwirl, hY.eq]
  have hEh : E.IsHermitian := by
    rw [hE]
    exact (htw α _ ((𝒞.many T).isHermitian_ch hX)).sub (hhaar α X hX)
  have hD : siteTwAll p p' (α × Equiv.Perm (Fin n)) (𝒞.run q p p' (α × Equiv.Perm (Fin n)) T (symState X)) -
      haarCE p p' (α × Equiv.Perm (Fin n)) (symState X) =
      bd fun ν => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • siteShift ν E := by
    have h1 : siteTwAll p p' (α × Equiv.Perm (Fin n)) (𝒞.run q p p' (α × Equiv.Perm (Fin n)) T (symState X)) =
        bd fun ν => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
          siteShift ν (siteTwAll p p' α (𝒞.run q p p' α T X)) := by
      have h0 : 𝒞.run q p p' (α × Equiv.Perm (Fin n)) T (symState X) =
          bd fun ν => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • siteShift ν (𝒞.run q p p' α T X) := by
        unfold symState Circuit.run
        rw [ch_bd]
        refine congrArg bd (funext fun ν => ?_)
        rw [LinearMap.map_smul_of_tower]
        exact congrArg _ (hinv q p p' α T ν X)
      rw [h0, siteTwAll_bd]
      refine congrArg bd (funext fun ν => ?_)
      rw [LinearMap.map_smul_of_tower, siteTwAll_siteShift]
    have h2 : haarCE p p' (α × Equiv.Perm (Fin n)) (symState X) =
        bd fun ν => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • siteShift ν (haarCE p p' α X) := by
      unfold symState
      rw [haarCE_bd]
      refine congrArg bd (funext fun ν => ?_)
      rw [LinearMap.map_smul_of_tower, haarCE_siteShift]
    rw [h1, h2, hE]
    ext ⟨x, a, ν⟩ ⟨y, b, μ⟩
    rw [Matrix.sub_apply, bd_apply, bd_apply, bd_apply]
    split_ifs
    · exact (smul_sub ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) (_ : ℂ) (_ : ℂ)).symm
    · exact sub_zero 0
  have hDh : (siteTwAll p p' (α × Equiv.Perm (Fin n)) (𝒞.run q p p' (α × Equiv.Perm (Fin n)) T (symState X)) -
      haarCE p p' (α × Equiv.Perm (Fin n)) (symState X)).IsHermitian := by
    have hs : (symState X).IsHermitian := by
      unfold symState
      show (bd _)ᴴ = _
      rw [bd_conjTranspose]
      refine congrArg bd (funext fun ν => ?_)
      rw [conjTranspose_smul, ← siteShift_conjTranspose, hX.eq, star_trivial]
    exact (htw _ _ ((𝒞.many T).isHermitian_ch hs)).sub (hhaar _ _ hs)
  obtain ⟨S, hS, hS2, hSE⟩ := ApproxDesign.exists_sign_eq_traceNorm hEh
  have hS' : (bd fun ν : Equiv.Perm (Fin n) => siteShift ν S)ᴴ = bd fun ν => siteShift ν S := by
    rw [bd_conjTranspose]
    exact congrArg bd (funext fun ν => by rw [← siteShift_conjTranspose, hS])
  have hS'2 : (bd fun ν : Equiv.Perm (Fin n) => siteShift ν S) * (bd fun ν => siteShift ν S) = 1 := by
    have h1 : ∀ ν : Equiv.Perm (Fin n), siteShift ν S * siteShift ν S = 1 := fun ν => by
      rw [← siteShift_mul, hS2, siteShift_eq, submatrix_one_equiv]
    rw [bd_mul]
    simp only [h1]
    exact bd_one
  refine le_trans (le_of_eq ?_) (re_trace_sign_mul_le hS' hS'2 hDh)
  rw [← hE, ← hSE, hD, bd_mul, trace_bd, Complex.re_sum]
  refine ((Finset.sum_congr rfl fun ν _ => ?_).trans (sum_card_inv_mul _)).symm
  rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, ← siteShift_mul, trace_siteShift]

/-! ## The cap on the Bell weights -/

open Classical in
/-- **A typical state can be taken invariant**, with the weights of small Bell pairs close to the uniform ones. -/
theorem Circuit.exists_symmetrized {𝒞 : Circuit n} (hq : 2 ≤ q) (hinv : 𝒞.ShiftInv) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (hsplit : ∀ S : Finset (Fin n), 1 ≤ S.card → 2 * S.card ≤ n →
      c₀ ≤ ∑ ω, 𝒞.one.wt ω * (if Splits (𝒞.one.gates ω) S then 1 else 0))
    {β : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1) {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {X : SecOp n q (r + 1) (r' + 1) α} (hX : X ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hT : Typ ((1 - β) * n) X) :
    ∃ X' : SecOp n q (r + 1) (r' + 1) (α × Equiv.Perm (Fin n)),
      X' ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × (α × Equiv.Perm (Fin n))) ∧ Typ ((1 - β) * n) X' ∧
      (∀ T : ℕ, ApproxDesign.traceNorm
          (siteTwAll (r + 1) (r' + 1) α (𝒞.run q (r + 1) (r' + 1) α T X) - haarCE (r + 1) (r' + 1) α X) ≤
        ApproxDesign.traceNorm (siteTwAll (r + 1) (r' + 1) _ (𝒞.run q (r + 1) (r' + 1) (α × Equiv.Perm (Fin n)) T X') -
          haarCE (r + 1) (r' + 1) _ X')) ∧
      ∀ (ℓ a : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → (1 - (1 - β) / 5 * c₀) ^ a + β ^ (n / 2) + δ ≤ (1 / (q : ℝ) ^ 2) ^ ℓ →
        ∀ (l : List (Edge n)) (S : Finset (Fin n)), S.card ≤ ℓ → (bellK (α × Equiv.Perm (Fin n)) S *
          chanList (r + 1) (r' + 1) _ l (𝒞.run q (r + 1) (r' + 1) _ a (Rqc.mixId δ X'))).trace.re ≤ 3 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  have hX' := symState_mem_stateSet hX
  have hT' := typ_symState hT
  refine ⟨symState X, hX', hT', traceNorm_le_symState 𝒞 hinv hX.1.1, ?_⟩
  intro ℓ a δ hδ hδ1 hsmall l S hS
  refine re_trace_bellK_le_of_latPair fun i j => ?_
  have hy := refTr_mem_stateSet hX'
  have hτ := refTr_mem_stateSet (Rqc.mixId_mem_stateSet hX' one_pos le_rfl)
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  -- the invariant part
  have hstart : ∀ A : Finset (Fin n), (latPair Unit A i j * refTr (symState X)).trace.re ≤
      β ^ A.card * (refTr (symState X)).trace.re := by
    intro A
    have h := re_trace_latPair_le_pow hq1 (δ := 1 - β) (by linarith only [hβ1]) (by linarith only [hβ]) hy.1
      (siteInv_refTr_symState X) (typ_refTr hT') A i j
    rwa [sub_sub_cancel] at h
  obtain ⟨e, he⟩ : ∃ e, e = (1 - (1 - β) / 5 * c₀) ^ a + β ^ (n / 2) := ⟨_, rfl⟩
  have hrun : ∀ Y : SecOp n q (r + 1) (r' + 1) Unit,
      𝒞.run q (r + 1) (r' + 1) Unit a Y = (𝒞.one.ch q (r + 1) (r' + 1) Unit)^[a] Y := fun Y => run_eq_iterate a Y
  have hmem : ∀ Y ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × Unit),
      𝒞.run q (r + 1) (r' + 1) Unit a Y ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × Unit) := fun Y hY =>
    ⟨(𝒞.many a).posSemidef_ch hY.1, by rw [Circuit.run, (𝒞.many a).trace_ch]; exact hY.2⟩
  have ha : ∀ A : Finset (Fin n), (latPair Unit A i j * 𝒞.run q (r + 1) (r' + 1) Unit a (refTr (symState X))).trace.re ≤
      (bellU q A + e) * (𝒞.run q (r + 1) (r' + 1) Unit a (refTr (symState X))).trace.re := by
    intro A
    have h := bell_iterate_le hq hc₀ hc₁ hsplit hβ hβ1 (y := refTr (symState X)) (by rw [hy.2]; norm_num) i j hstart a A
    rw [← hrun, hy.2, mul_one] at h
    rw [(hmem _ hy).2, mul_one, he, ← add_assoc]
    exact h
  have hA1 := re_trace_latPair_chanList_le hq i j ha l S
  rw [(hmem _ hy).2, mul_one] at hA1
  have hA2 := re_trace_latPair_le_one hq1 (mem_stateSet_chanList (r + 1) (r' + 1) Unit l (hmem _ hτ)) S i j
  -- the mixture
  have hred : refTr (chanList (r + 1) (r' + 1) _ l (𝒞.run q (r + 1) (r' + 1) _ a (Rqc.mixId δ (symState X)))) =
      chanList (r + 1) (r' + 1) Unit l (𝒞.run q (r + 1) (r' + 1) Unit a (refTr (Rqc.mixId δ (symState X)))) := by
    rw [refTr_chanList]
    unfold Circuit.run
    rw [refTr_ch]
  have hmix : refTr (Rqc.mixId δ (symState X)) =
      (1 - δ) • refTr (symState X) + δ • refTr (Rqc.mixId 1 (symState X)) := by
    rw [mixId_eq_mix δ (symState X)]
    ext ⟨x, u⟩ ⟨y, v⟩
    simp only [refTr_apply, Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib, Finset.smul_sum]
  have hlin : (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit l
      (𝒞.run q (r + 1) (r' + 1) Unit a (refTr (Rqc.mixId δ (symState X))))).trace.re =
        (1 - δ) * (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit l
          (𝒞.run q (r + 1) (r' + 1) Unit a (refTr (symState X)))).trace.re +
        δ * (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit l
          (𝒞.run q (r + 1) (r' + 1) Unit a (refTr (Rqc.mixId 1 (symState X))))).trace.re := by
    unfold Circuit.run
    rw [hmix, map_add, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  rw [trace_latPair_mul_refTr, hred, hlin]
  have hu : (1 / (q : ℝ) ^ 2) ^ ℓ ≤ bellU q S := by
    have h2 : bellU q S = (1 / (q : ℝ) ^ 2) ^ S.card := by
      unfold bellU
      rw [one_div, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
    have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq1)
    rw [h2]
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).2 hq2) hS
  have he0 : 0 ≤ e := by
    have h1 : (1 - β) / 5 * c₀ ≤ 1 :=
      (mul_le_mul (by linarith only [hβ] : (1 - β) / 5 ≤ 1) hc₁ hc₀ zero_le_one).trans_eq (one_mul 1)
    rw [he]
    exact add_nonneg (pow_nonneg (sub_nonneg.2 h1) _) (pow_nonneg hβ0 _)
  have h7 := mul_le_mul_of_nonneg_left hA1 (sub_nonneg.2 hδ1)
  have h8 := mul_le_mul_of_nonneg_left hA2 hδ
  have h9 := mul_nonneg hδ (add_nonneg (bellU_nonneg' q S) he0)
  rw [← he] at hsmall
  linarith only [h7, h8, h9, hsmall, hu, bellU_nonneg' q S]

end StrongKDesign.UnifAdd

end
