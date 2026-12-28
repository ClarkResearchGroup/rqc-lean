import Designs.Strong.Additive.HigherMoments.Criteria.SwapRouting
import Designs.Strong.Additive.HigherMoments.Matchings.OneLayer
import Designs.Strong.Relative.DegreeDecay.Matchings.PositionMatching
import Designs.Strong.Relative.DegreeDecay.Proof
import Designs.Strong.Relative.MatchingNorm

/-!
# The average over one matching layer on `j` copies

`layT q j σ` is the average over the gates of the matching `matchLayer σ`, on operators on `j` copies of the register.

* `foldl_matchLayer`: it is the composition of the averages over the gates;
* `layT_mul_of_mem`: it depends only on the matching, `layT (σ h) = layT σ` for `h` in the stabilizer `posStab n`;
* `relab_layT`: a permutation of the sites turns `layT σ` into `layT (τ⁻¹ σ)`;
* **`hsRe_layT_mul_shift_le`**: if `c x = x + 1` for `x + 1 < n`, then
  `re ⟨layT σ X, layT (σ c) X⟩ ≤ b_j ‖X‖²` for traceless `X`, where `b_j = degreeNorm q C c j` bounds the norm of two
  brickwork layers. After a permutation of the sites, `σ = 1`; then `layT 1` is the even brickwork layer, and `layT c` is
  the odd brickwork layer together with, for even `n`, one more gate that closes the chain.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign hiding Experiment
open Rqc (groupTwirl IsHSProjection listComp hsRe tpowι)
open Rqc.Weingarten (IsTraceless)

namespace PermSpaces

variable {n q j : ℕ}

/-! ## The average over one gate -/

/-- The average over a gate on the edge `e`, as a linear map. -/
def edgeT (q j : ℕ) {n : ℕ} (e : Edge n) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ →ₗ[ℂ] Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ :=
  groupTwirl (haar (Fin q × Fin q)) ((rCopyRep j (Reg n q)).comp (gateRep e))

theorem edgeT_apply (e : Edge n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    edgeT q j e X = edgeTwirlR q j e X := rfl

/-- The average over a gate does not depend on the orientation of its edge. -/
theorem edgeT_revEdge (e : Edge n) : edgeT q j (revEdge e) = edgeT q j e := by
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range _ _ (fun u => ?_) (fun u => ?_) X
  · refine ⟨⟨swapGate (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ), swapGate_mem_unitaryGroup u.2⟩, ?_⟩
    show rCopy j (embedGate (revEdge e) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
      rCopy j (embedGate e (swapGate (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))
    rw [embedGate_revEdge]
  · refine ⟨⟨swapGate (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ), swapGate_mem_unitaryGroup u.2⟩, ?_⟩
    show rCopy j (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
      rCopy j (embedGate (revEdge e) (swapGate (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))
    rw [embedGate_revEdge, swapGate_swapGate]

theorem edgeT_eq_of_edgeSym_eq {e f : Edge n} (h : edgeSym e = edgeSym f) : edgeT q j e = edgeT q j f := by
  unfold edgeSym at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show e = f from Subtype.ext (Prod.ext h1 h2)]
  · rw [show e = revEdge f from Subtype.ext (Prod.ext h1 h2), edgeT_revEdge]

theorem edgeT_comm {e f : Edge n} (h : ¬ Touches e f) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    edgeT q j e (edgeT q j f X) = edgeT q j f (edgeT q j e X) := by
  refine Rqc.groupTwirl_comm_of_commute _ _ (fun u v => ?_) X
  show tpowι j (embedGate e _) * tpowι j (embedGate f _) = tpowι j (embedGate f _) * tpowι j (embedGate e _)
  rw [← Rqc.tpowι_mul, ← Rqc.tpowι_mul, embedGate_comm h]

open scoped Classical in
/-- The average over a gate on the pair `z` of sites; the identity if `z` is not a pair of different sites. -/
def symT (q j : ℕ) {n : ℕ} (z : Sym2 (Fin n)) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ →ₗ[ℂ] Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ :=
  if h : ∃ e : Edge n, edgeSym e = z then edgeT q j h.choose else LinearMap.id

theorem symT_edgeSym (e : Edge n) : symT q j (edgeSym e) = edgeT q j e := by
  unfold symT
  split_ifs with h
  · exact edgeT_eq_of_edgeSym_eq h.choose_spec
  · exact absurd ⟨e, rfl⟩ h

theorem isHSProjection_symT (z : Sym2 (Fin n)) : IsHSProjection (symT q j z) := by
  unfold symT
  split_ifs with h
  · exact Rqc.isHSProjection_groupTwirl _ _
  · exact ⟨fun _ => rfl, fun _ _ => rfl⟩

/-! ## Lists of gates -/

theorem comm_of_pairwise {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f) :
    ∀ e ∈ l, ∀ f ∈ l, ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
      edgeT q j e (edgeT q j f X) = edgeT q j f (edgeT q j e X) := by
  induction l with
  | nil => exact fun e he => absurd he List.not_mem_nil
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    intro e he f hf X
    rcases List.mem_cons.1 he with rfl | he' <;> rcases List.mem_cons.1 hf with rfl | hf'
    · rfl
    · exact edgeT_comm (h1 f hf') X
    · exact (edgeT_comm (h1 e he') X).symm
    · exact ih h2 e he' f hf' X

theorem symT_comm_of_comm {l : List (Edge n)}
    (hl : ∀ e ∈ l, ∀ f ∈ l, ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
      edgeT q j e (edgeT q j f X) = edgeT q j f (edgeT q j e X)) :
    ∀ z ∈ l.map edgeSym, ∀ z' ∈ l.map edgeSym, ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
      symT q j z (symT q j z' X) = symT q j z' (symT q j z X) := by
  intro z hz z' hz' X
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hz'
  rw [symT_edgeSym, symT_edgeSym]
  exact hl e he f hf X

/-- For commuting gates the averages can be composed in any order. -/
theorem foldl_edgeTwirlR {l : List (Edge n)}
    (hl : ∀ e ∈ l, ∀ f ∈ l, ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
      edgeT q j e (edgeT q j f X) = edgeT q j f (edgeT q j e X))
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    l.foldl (fun Y e => edgeTwirlR q j e Y) X = listComp (symT q j) (l.map edgeSym) X := by
  rw [← Rqc.foldl_eq_listComp (symT_comm_of_comm hl), List.foldl_map]
  congr 1
  funext Y e
  rw [symT_edgeSym, edgeT_apply]

theorem listComp_append {κ ι : Type*} (E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (l l' : List κ) (X : Matrix ι ι ℂ) :
    listComp E (l ++ l') X = listComp E l (listComp E l' X) := by
  rw [Rqc.listComp_apply, Rqc.listComp_apply, Rqc.listComp_apply, List.foldr_append]

/-! ## One matching layer -/

/-- The average over the gates of the matching of `σ`. -/
def layT (q j : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ →ₗ[ℂ] Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ :=
  listComp (symT q j) ((matchLayer σ).map edgeSym)

theorem foldl_matchLayer (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    (matchLayer σ).foldl (fun Y e => edgeTwirlR q j e Y) X = layT q j σ X :=
  foldl_edgeTwirlR (comm_of_pairwise (pairwise_matchLayer σ)) X

theorem symT_comm_matchLayer (σ : Equiv.Perm (Fin n)) :
    ∀ z ∈ (matchLayer σ).map edgeSym, ∀ z' ∈ (matchLayer σ).map edgeSym,
      ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, symT q j z (symT q j z' X) = symT q j z' (symT q j z X) :=
  symT_comm_of_comm (comm_of_pairwise (pairwise_matchLayer σ))

theorem isHSProjection_layT (σ : Equiv.Perm (Fin n)) : IsHSProjection (layT q j σ) :=
  Rqc.isHSProjection_listComp (fun z _ => isHSProjection_symT z) (symT_comm_matchLayer σ)

theorem isTraceless_layT (σ : Equiv.Perm (Fin n)) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : IsTraceless X) : IsTraceless (layT q j σ X) := by
  rw [← foldl_matchLayer]
  exact isTraceless_foldl _ hX

theorem hsN_layT_le (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsN (layT q j σ X) ≤ hsN X :=
  (Rqc.hsRe_proj_self (isHSProjection_layT σ) X).trans_le (Rqc.hsRe_proj_le (isHSProjection_layT σ) X)

/-- The pairs of the matching of `σ` are `{σ x, σ (x + 1)}` for even `x`. -/
theorem mem_matchLayer_map {σ : Equiv.Perm (Fin n)} {z : Sym2 (Fin n)} :
    z ∈ (matchLayer σ).map edgeSym ↔
      ∃ (x : Fin n) (h : x.1 + 1 < n), x.1 % 2 = 0 ∧ z = s(σ x, σ ⟨x.1 + 1, h⟩) := by
  unfold matchLayer
  rw [List.map_map, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    have hi := i.2
    exact ⟨⟨2 * i.1, by omega⟩, by show 2 * i.1 + 1 < n; omega, by show 2 * i.1 % 2 = 0; omega, rfl⟩
  · rintro ⟨x, h, hx, rfl⟩
    refine ⟨⟨x.1 / 2, by omega⟩, List.mem_finRange _, ?_⟩
    show s(σ ⟨2 * (x.1 / 2), _⟩, σ ⟨2 * (x.1 / 2) + 1, _⟩) = _
    have e1 : (⟨2 * (x.1 / 2), by omega⟩ : Fin n) = x := Fin.ext (by show 2 * (x.1 / 2) = x.1; omega)
    have e2 : (⟨2 * (x.1 / 2) + 1, by omega⟩ : Fin n) = ⟨x.1 + 1, h⟩ :=
      Fin.ext (by show 2 * (x.1 / 2) + 1 = x.1 + 1; omega)
    rw [e1, e2]

/-- The same pairs in terms of the partners. -/
theorem mem_matchLayer_map' {σ : Equiv.Perm (Fin n)} {z : Sym2 (Fin n)} :
    z ∈ (matchLayer σ).map edgeSym ↔ ∃ x : Fin n, posInv n x ≠ x ∧ z = s(σ x, σ (posInv n x)) := by
  rw [mem_matchLayer_map]
  constructor
  · rintro ⟨x, h, hx, rfl⟩
    have e : posInv n x = ⟨x.1 + 1, h⟩ := partner_even hx h
    refine ⟨x, fun h' => ?_, by rw [e]⟩
    have h'' := congrArg Fin.val (e.symm.trans h')
    simp only at h''
    omega
  · rintro ⟨x, hne, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one x.1 with hx | hx
    · by_cases h : x.1 + 1 < n
      · exact ⟨x, h, hx, by rw [posInv_apply, partner_even hx h]⟩
      · exact absurd (partner_last hx h) hne
    · have e : posInv n x = ⟨x.1 - 1, by omega⟩ := partner_odd hx
      refine ⟨⟨x.1 - 1, by omega⟩, by show x.1 - 1 + 1 < n; omega, by show (x.1 - 1) % 2 = 0; omega, ?_⟩
      have e' : (⟨x.1 - 1 + 1, by omega⟩ : Fin n) = x := Fin.ext (by show x.1 - 1 + 1 = x.1; omega)
      rw [e, Sym2.eq_swap]
      exact congrArg (fun y => s(σ ⟨x.1 - 1, by omega⟩, σ y)) e'.symm

/-- **The average depends only on the matching.** -/
theorem layT_mul_of_mem (σ : Equiv.Perm (Fin n)) {h : Equiv.Perm (Fin n)} (hh : h ∈ posStab n) :
    layT q j (σ * h) = layT q j σ := by
  refine Rqc.listComp_eq_of_mem_iff (fun z _ => isHSProjection_symT z) (symT_comm_matchLayer _) fun z => ?_
  rw [mem_matchLayer_map', mem_matchLayer_map']
  have hh' := mem_posStab.1 hh
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨h x, fun h' => hx (h.injective ((hh' x).trans h')), ?_⟩
    rw [← hh', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := h.surjective y
    refine ⟨x, fun h' => hy (by rw [← hh', h']), ?_⟩
    rw [← hh', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]

/-! ## Permutations of the sites -/

/-- The permutation `τ` of the sites, on the indices of `j` copies. -/
def relabE (q j : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n)) : (Fin j → Reg n q) ≃ (Fin j → Reg n q) :=
  (Equiv.refl (Fin j)).arrowCongr (cfgPerm τ)

theorem relabE_apply (τ : Equiv.Perm (Fin n)) (I : Fin j → Reg n q) (r : Fin j) :
    relabE q j τ I r = cfgPerm τ (I r) := rfl

/-- An operator on `j` copies with its sites permuted. -/
def relab (τ : Equiv.Perm (Fin n)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ := X.submatrix (relabE q j τ) (relabE q j τ)

theorem hsRe_relab (τ : Equiv.Perm (Fin n)) (X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsRe (relab τ X) (relab τ Y) = hsRe X Y := by
  unfold hsRe relab
  rw [conjTranspose_submatrix, submatrix_mul_equiv]
  congr 1
  exact Equiv.sum_comp (relabE q j τ) fun I => (Xᴴ * Y) I I

theorem hsN_relab (τ : Equiv.Perm (Fin n)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsN (relab τ X) = hsN X := hsRe_relab τ X X

theorem relabE_update (τ : Equiv.Perm (Fin n)) (I : Fin j → Reg n q) (r : Fin j) (c : Reg n q) :
    relabE q j τ (Function.update I r c) = Function.update (relabE q j τ I) r (cfgPerm τ c) := by
  funext s
  rw [relabE_apply]
  rcases eq_or_ne s r with rfl | h
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h, relabE_apply]

theorem isTraceless_relab (τ : Equiv.Perm (Fin n)) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : IsTraceless X) : IsTraceless (relab τ X) := by
  intro r s I J
  simp only [relab, submatrix_apply, relabE_update]
  rw [Equiv.sum_comp (cfgPerm τ) fun c => X (Function.update (relabE q j τ I) r c) (Function.update (relabE q j τ J) s c)]
  exact hX r s _ _

/-- Permuting the sites turns the average over a gate on `e` into that over a gate on the permuted edge. -/
theorem relab_edgeTwirlR (τ : Equiv.Perm (Fin n)) (e : Edge n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    relab τ (edgeTwirlR q j e X) = edgeTwirlR q j (permEdge τ.symm e) (relab τ X) := by
  ext I J
  show ∫ u : UG (Fin q × Fin q), (rCopy j (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * X *
      (rCopy j (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))ᴴ) (relabE q j τ I) (relabE q j τ J)
        ∂haar (Fin q × Fin q) =
    ∫ u : UG (Fin q × Fin q), (rCopy j (embedGate (permEdge τ.symm e) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
      relab τ X * (rCopy j (embedGate (permEdge τ.symm e) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))ᴴ) I J
        ∂haar (Fin q × Fin q)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  beta_reduce
  have hA : rCopy j (embedGate (permEdge τ.symm e) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
      (rCopy j (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))).submatrix (relabE q j τ)
        (relabE q j τ) := by
    rw [← embedGate_submatrix_cfgPerm]
    rfl
  rw [hA, relab, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_apply]

theorem relab_foldl (τ : Equiv.Perm (Fin n)) (l : List (Edge n)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    relab τ (l.foldl (fun Y e => edgeTwirlR q j e Y) X) =
      (l.map (permEdge τ.symm)).foldl (fun Y e => edgeTwirlR q j e Y) (relab τ X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [List.foldl_cons, ih, relab_edgeTwirlR, List.map_cons, List.foldl_cons]

theorem matchLayer_map_permEdge (τ σ : Equiv.Perm (Fin n)) :
    (matchLayer σ).map (permEdge τ) = matchLayer (τ * σ) := by
  unfold matchLayer
  rw [List.map_map]
  rfl

/-- **Permutation of the sites.** -/
theorem relab_layT (τ σ : Equiv.Perm (Fin n)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    relab τ (layT q j σ X) = layT q j (τ⁻¹ * σ) (relab τ X) := by
  rw [← foldl_matchLayer, ← foldl_matchLayer, relab_foldl, matchLayer_map_permEdge]
  rfl

/-! ## Two matchings that form a chain -/

theorem chainLayer_comm (r : ℕ) : ∀ e ∈ chainLayer n r, ∀ f ∈ chainLayer n r,
    ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
      edgeT q j e (edgeT q j f X) = edgeT q j f (edgeT q j e X) := by
  intro e he f hf X
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
  exact PathGap.edgeTwirlL_comm_of_mem_layer q j r i hi k hk X

/-- The average over a brickwork layer in terms of the pairs of sites. -/
theorem layerTwirlL_eq_listComp (r : ℕ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    PathGap.layerTwirlL q j n r X = listComp (symT q j) ((chainLayer n r).map edgeSym) X := by
  rw [← foldl_chainLayer, foldl_edgeTwirlR (chainLayer_comm r)]

theorem mem_chainLayer_map {r : ℕ} {z : Sym2 (Fin n)} :
    z ∈ (chainLayer n r).map edgeSym ↔ ∃ (x : Fin n) (h : x.1 + 1 < n), x.1 % 2 = r ∧ z = s(x, ⟨x.1 + 1, h⟩) := by
  unfold chainLayer
  rw [List.map_map, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi2 := i.2
    exact ⟨⟨i.1, by omega⟩, by show i.1 + 1 < n; omega, PathGap.mem_layer.1 hi, rfl⟩
  · rintro ⟨x, h, hx, rfl⟩
    exact ⟨⟨x.1, by omega⟩, PathGap.mem_layer.2 hx, rfl⟩

/-- The matching of the identity is the even brickwork layer. -/
theorem layT_one (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    layT q j (1 : Equiv.Perm (Fin n)) X = PathGap.layerTwirlL q j n 0 X := by
  rw [layerTwirlL_eq_listComp, layT]
  refine LinearMap.congr_fun (Rqc.listComp_eq_of_mem_iff (fun z _ => isHSProjection_symT z)
    (symT_comm_matchLayer _) fun z => ?_) X
  rw [mem_matchLayer_map, mem_chainLayer_map]
  rfl

/-- The gate that closes the chain, if the number of sites is even. -/
def wrapPair (n : ℕ) (hn : 2 ≤ n) : List (Sym2 (Fin n)) :=
  if n % 2 = 0 then [s(⟨n - 1, by omega⟩, ⟨0, by omega⟩)] else []

/-- The matching of the shift `c` is the odd brickwork layer together with the closing gate. -/
theorem layT_shift (hn : 2 ≤ n) {c : Equiv.Perm (Fin n)} (hc : ∀ (x : Fin n) (h : x.1 + 1 < n), c x = ⟨x.1 + 1, h⟩)
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    layT q j c X = PathGap.layerTwirlL q j n 1 (listComp (symT q j) (wrapPair n hn) X) := by
  rw [layerTwirlL_eq_listComp, ← listComp_append, layT]
  refine LinearMap.congr_fun (Rqc.listComp_eq_of_mem_iff (fun z _ => isHSProjection_symT z)
    (symT_comm_matchLayer _) fun z => ?_) X
  rw [mem_matchLayer_map, List.mem_append, mem_chainLayer_map]
  constructor
  · rintro ⟨x, h, hx, rfl⟩
    rw [hc x h]
    by_cases h2 : x.1 + 1 + 1 < n
    · rw [hc ⟨x.1 + 1, h⟩ h2]
      exact Or.inl ⟨⟨x.1 + 1, h⟩, h2, by show (x.1 + 1) % 2 = 1; omega, rfl⟩
    · refine Or.inr ?_
      rw [shift_last hc (x := ⟨x.1 + 1, h⟩) (y := ⟨0, by omega⟩) h2 rfl, wrapPair]
      split_ifs with h3
      · rw [List.mem_singleton]
        exact congrArg (fun y => s(y, (⟨0, by omega⟩ : Fin n))) (Fin.ext (by show x.1 + 1 = n - 1; omega))
      · omega
  · rintro (⟨x, h, hx, rfl⟩ | h)
    · refine ⟨⟨x.1 - 1, by omega⟩, by show x.1 - 1 + 1 < n; omega, by show (x.1 - 1) % 2 = 0; omega, ?_⟩
      have e : (⟨x.1 - 1 + 1, by omega⟩ : Fin n) = x := Fin.ext (by show x.1 - 1 + 1 = x.1; omega)
      rw [hc ⟨x.1 - 1, by omega⟩ (by show x.1 - 1 + 1 < n; omega)]
      show s(x, _) = s((⟨x.1 - 1 + 1, _⟩ : Fin n), c ⟨x.1 - 1 + 1, _⟩)
      rw [e, hc x h]
    · unfold wrapPair at h
      split_ifs at h with h3
      · rw [List.mem_singleton] at h
        subst h
        refine ⟨⟨n - 2, by omega⟩, by show n - 2 + 1 < n; omega, by show (n - 2) % 2 = 0; omega, ?_⟩
        rw [hc ⟨n - 2, by omega⟩ (by show n - 2 + 1 < n; omega),
          shift_last hc (x := ⟨n - 2 + 1, by omega⟩) (y := ⟨0, by omega⟩) (by show ¬ n - 2 + 1 + 1 < n; omega) rfl]
        exact congrArg (fun y => s(y, (⟨0, by omega⟩ : Fin n))) (Fin.ext (by show n - 1 = n - 2 + 1; omega))
      · exact absurd h List.not_mem_nil

theorem hsRe_wrapPair_le (hn : 2 ≤ n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsRe (listComp (symT q j) (wrapPair n hn) X) (listComp (symT q j) (wrapPair n hn) X) ≤ hsRe X X := by
  have h : ∀ z ∈ wrapPair n hn, ∀ z' ∈ wrapPair n hn, ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
      symT q j z (symT q j z' X) = symT q j z' (symT q j z X) := by
    intro z hz z' hz' X
    unfold wrapPair at hz hz'
    split_ifs at hz hz' with h3
    · rw [List.mem_singleton.1 hz, List.mem_singleton.1 hz']
    · exact absurd hz List.not_mem_nil
  have hE := Rqc.isHSProjection_listComp (fun z _ => isHSProjection_symT (q := q) (j := j) z) h
  exact (Rqc.hsRe_proj_self hE X).trans_le (Rqc.hsRe_proj_le hE X)

/-- **Two matchings that form a chain or a cycle through all sites**:
`re ⟨layT σ X, layT (σ c) X⟩ ≤ b_j ‖X‖²` for traceless `X`. -/
theorem hsRe_layT_mul_shift_le {C a : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hdec : BrickworkDegreeDecay q C a) (hn : 2 ≤ n)
    (hj : 1 ≤ j) {c : Equiv.Perm (Fin n)} (hc : ∀ (x : Fin n) (h : x.1 + 1 < n), c x = ⟨x.1 + 1, h⟩)
    (σ : Equiv.Perm (Fin n)) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    hsRe (layT q j σ X) (layT q j (σ * c) X) ≤ degreeNorm q C a j * hsN X := by
  rw [← hsRe_relab σ, relab_layT, relab_layT, inv_mul_cancel, inv_mul_cancel_left, ← hsN_relab σ X]
  have hY := isTraceless_relab σ hX
  generalize relab σ X = Y at hY ⊢
  rw [layT_one, layT_shift hn hc, ← Rqc.hsRe_hsProjection_symm (PathGap.isHSProjection_layerTwirlL q j n 1)]
  have h1 : hsRe (PathGap.layerTwirlL q j n 1 (PathGap.layerTwirlL q j n 0 Y))
      (PathGap.layerTwirlL q j n 1 (PathGap.layerTwirlL q j n 0 Y)) ≤ degreeNorm q C a j ^ 2 * hsN Y :=
    hsN_two_layers_le hq hdec hn hj 0 hY
  have h2 : hsRe (listComp (symT q j) (wrapPair n hn) Y) (listComp (symT q j) (wrapPair n hn) Y) ≤ hsN Y :=
    hsRe_wrapPair_le hn Y
  have hb := degreeNorm_nonneg (q := q) (c := a) hC j
  have hN : 0 ≤ hsN Y := Rqc.hsRe_self_nonneg Y
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hb hN)).2
  refine (Rqc.sq_hsRe_le_mul _ _).trans ((mul_le_mul h1 h2 (Rqc.hsRe_self_nonneg _) (by positivity)).trans
    (le_of_eq (by ring)))

end PermSpaces

end StrongKDesign
