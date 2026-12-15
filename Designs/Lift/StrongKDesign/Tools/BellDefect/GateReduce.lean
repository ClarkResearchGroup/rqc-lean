import StrongKDesign.Tools.BellDefect.Mixed11Op
import StrongKDesign.Witness.Support

/-!
# The gate twirl of a pair projector reduces to the `U ⊗ Ū` twirl of two sites

Fix an edge `e = (x, y)`, a forward copy `i` and a conjugate copy `j` of the sector `(r + 1, r' + 1)`. The gate twirl
`E_e = gateCE e` (`StrongKDesign/Middle/LawCE.lean`) acts on the pair projector `Ω_{ij,B} = latPair α B i j`
(`StrongKDesign/Middle/Lemma52.lean`) only through the copies `i`, `j`: under the relabelling `pairSplit` the
representation is `(W ⊗ W̄) ⊗ R_{r,r'}(W) ⊗ 1` with `W = embedGate e u` and `Ω_{ij,B} = Ω_B ⊗ 1`, and the unitary
`R_{r,r'}(W) ⊗ 1` drops out (`gateCE_latPair`). On the two copies, the relabelling `edgePairSplit e` separates the
two sites of the edge from the others; there `W ⊗ W̄ = (u ⊗ ū) ⊗ 1`, `Ω_{{x}} = (Ω_x ⊗ 1_y) ⊗ 1` and
`Ω_{{x,y}} = Ω_{xy} ⊗ 1`, so the twirl is the `U ⊗ Ū` twirl `mixTwirl11` of `ℂ^q ⊗ ℂ^q`
(`StrongKDesign/Tools/BellDefect/Mixed11Op.lean`).

## Main definitions

* `OffEdge e`, `edgeSplit e : Reg n q ≃ (Fin q × Fin q) × (OffEdge e → Fin q)`: the values on the two sites of `e`
  and on the other sites; `edgePairSplit e` the same for two copies.
* `edgeTwirl e M = ∫ (W ⊗ W̄) M (W ⊗ W̄)† du`, `W = embedGate e u`, on two copies of the register.

## Main results

* `embedGate_eq_submatrix`, `kron_conj_embedGate`: `embedGate e u = u ⊗ 1` and `W ⊗ W̄ = (u ⊗ ū) ⊗ 1` after
  relabelling;
* `regionEpr_singleton_eq`, `regionEpr_pair_eq`: `Ω_{{x}}` and `Ω_{{x,y}}` after relabelling;
* **`gateCE_latPair`**: `E_e(Ω_{ij,B}) = (edgeTwirl e Ω_B ⊗ 1)` relabelled by `pairSplit`;
* **`gateCE_latPair_singleton`**: `E_e(Ω_{ij,{x}}) = (q² + 1)⁻¹ · 1 + q²/(q² + 1) · Ω_{ij,{x,y}}` (`2 ≤ q`);
* **`gateCE_latPair_pair`**: `E_e(Ω_{ij,{x,y}}) = Ω_{ij,{x,y}}` (`2 ≤ q`);
* `inRepCommutant_gate_latPair`, `gateCE_latPair_mul`: a pair projector of a region that avoids both sites of `e`
  commutes with the gate, so it passes through `E_e`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q : ℕ}

/-! ## Splitting off the two sites of an edge -/

section EdgeSplit

/-- The sites off the edge `e`. -/
abbrev OffEdge (e : Edge n) := {k : Fin n // k ≠ e.1.1 ∧ k ≠ e.1.2}

/-- A configuration as its values on the two sites of `e` and on the other sites. -/
def edgeSplit (e : Edge n) : Reg n q ≃ (Fin q × Fin q) × (OffEdge e → Fin q) where
  toFun x := ((x e.1.1, x e.1.2), fun k => x k.1)
  invFun w k := if h1 : k = e.1.1 then w.1.1 else if h2 : k = e.1.2 then w.1.2 else w.2 ⟨k, h1, h2⟩
  left_inv x := by
    funext k
    by_cases h1 : k = e.1.1
    · subst h1; simp
    · by_cases h2 : k = e.1.2
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv w := by
    obtain ⟨⟨a, b⟩, z⟩ := w
    have hne : e.1.2 ≠ e.1.1 := e.2.symm
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun k => ?_)
    · simp
    · simp [hne]
    · simp [k.2.1, k.2.2]

/-- The two-copy version: `(x, y) ↦ (((x_e, y_e)), (x_off, y_off))`. -/
def edgePairSplit (e : Edge n) :
    Reg n q × Reg n q ≃ ((Fin q × Fin q) × (Fin q × Fin q)) × ((OffEdge e → Fin q) × (OffEdge e → Fin q)) :=
  ((edgeSplit e).prodCongr (edgeSplit e)).trans (Equiv.prodProdProdComm _ _ _ _)

theorem edgeSplit_fst (e : Edge n) (x : Reg n q) : (edgeSplit (q := q) e x).1 = (x e.1.1, x e.1.2) := rfl

theorem edgeSplit_off_eq_iff (e : Edge n) (x y : Reg n q) :
    ((edgeSplit (q := q) e x).2 = (edgeSplit e y).2) ↔ ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k := by
  simp only [edgeSplit, Equiv.coe_fn_mk, funext_iff, Subtype.forall]
  exact ⟨fun h k h1 h2 => h k ⟨h1, h2⟩, fun h k hk => h k hk.1 hk.2⟩

/-- **The gate is `u ⊗ 1`** after splitting off the sites of the edge. -/
theorem embedGate_eq_submatrix (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate e u = (u ⊗ₖ (1 : Matrix (OffEdge e → Fin q) (OffEdge e → Fin q) ℂ)).submatrix (edgeSplit e)
      (edgeSplit e) := by
  ext x y
  rw [submatrix_apply, kroneckerMap_apply, one_apply]
  simp only [embedGate, Matrix.of_apply]
  by_cases h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · rw [ite_eq_left h, ite_eq_left ((edgeSplit_off_eq_iff e x y).2 h), mul_one]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt (edgeSplit_off_eq_iff e x y).1 h), mul_zero]

/-- **`W ⊗ W̄ = (u ⊗ ū) ⊗ 1`** after splitting off the sites of the edge in both copies. -/
theorem kron_conj_embedGate (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate e u ⊗ₖ (embedGate e u).map star =
      ((u ⊗ₖ u.map star) ⊗ₖ
        (1 : Matrix ((OffEdge e → Fin q) × (OffEdge e → Fin q)) ((OffEdge e → Fin q) × (OffEdge e → Fin q)) ℂ)).submatrix
        (edgePairSplit e) (edgePairSplit e) := by
  rw [embedGate_eq_submatrix]
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [edgePairSplit, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply,
    submatrix_apply, kroneckerMap_apply, map_apply, one_apply, Prod.mk.injEq]
  by_cases h1 : (edgeSplit e x).2 = (edgeSplit e x').2 <;> by_cases h2 : (edgeSplit e y).2 = (edgeSplit e y').2 <;>
    simp [h1, h2]

end EdgeSplit

/-! ## The pair projectors of `{x}` and `{x, y}` after splitting off the edge -/

section Epr

theorem regionEpr_apply (B : Finset (Fin n)) (a b c d : Reg n q) :
    regionEpr (q := q) B (a, b) (c, d) =
      if ((∀ t ∈ B, a t = b t) ∧ (∀ t ∈ B, c t = d t)) ∧ ((∀ t ∉ B, a t = c t) ∧ (∀ t ∉ B, b t = d t))
        then (Fintype.card ({t // t ∈ B} → Fin q) : ℂ)⁻¹ else 0 := by
  have hB : ∀ u v : Reg n q, ((pairRegionSplit (q := q) B u).1 = (pairRegionSplit B v).1) ↔ ∀ t ∈ B, u t = v t :=
    fun u v => by
      simp only [pairRegionSplit, Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall]
  have hC : ∀ u v : Reg n q, ((pairRegionSplit (q := q) B u).2 = (pairRegionSplit B v).2) ↔ ∀ t ∉ B, u t = v t :=
    fun u v => by
      simp only [pairRegionSplit, Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall]
  simp only [regionEpr, Matrix.smul_apply, Rqc.splitEprOp, Rqc.splitPair, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply, submatrix_apply, kroneckerMap_apply,
    Rqc.eprOp_apply, one_apply, Prod.mk.injEq, smul_eq_mul]
  simp only [hB, hC]
  split_ifs <;> simp_all

theorem forall_not_mem_singleton_iff (e : Edge n) (a c : Reg n q) :
    (∀ t ∉ ({e.1.1} : Finset (Fin n)), a t = c t) ↔
      a e.1.2 = c e.1.2 ∧ ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a k = c k := by
  simp only [Finset.mem_singleton]
  refine ⟨fun h => ⟨h _ e.2.symm, fun k hk _ => h k hk⟩, fun h t ht => ?_⟩
  by_cases h2 : t = e.1.2
  · subst h2; exact h.1
  · exact h.2 t ht h2

theorem forall_not_mem_pair_iff (e : Edge n) (a c : Reg n q) :
    (∀ t ∉ ({e.1.1, e.1.2} : Finset (Fin n)), a t = c t) ↔ ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a k = c k := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h k h1 h2 => h k ⟨h1, h2⟩, fun h t ht => h t ht.1 ht.2⟩

theorem card_region_singleton (x : Fin n) : Fintype.card ({t // t ∈ ({x} : Finset (Fin n))} → Fin q) = q := by
  rw [card_region, Finset.card_singleton, pow_one]

theorem card_region_pair (e : Edge n) :
    Fintype.card ({t // t ∈ ({e.1.1, e.1.2} : Finset (Fin n))} → Fin q) = q ^ 2 := by
  rw [card_region, Finset.card_pair e.2]

theorem mul_ite_one_three (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (c : ℂ) :
    c * ((if P then (1 : ℂ) else 0) * (if Q then 1 else 0)) * (if R then 1 else 0) = if P ∧ Q ∧ R then c else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]

/-- `Ω_{{x}} = (Ω_x ⊗ 1_y) ⊗ 1` after splitting off the edge `e = (x, y)`. -/
theorem regionEpr_singleton_eq (e : Edge n) :
    regionEpr (q := q) {e.1.1} =
      (((q : ℂ)⁻¹ • splitEprOp (Equiv.refl (Fin q × Fin q))) ⊗ₖ
        (1 : Matrix ((OffEdge e → Fin q) × (OffEdge e → Fin q)) ((OffEdge e → Fin q) × (OffEdge e → Fin q)) ℂ)).submatrix
        (edgePairSplit e) (edgePairSplit e) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [regionEpr_apply, card_region_singleton]
  simp only [forall_not_mem_singleton_iff e]
  simp only [Finset.mem_singleton, forall_eq]
  simp only [edgePairSplit, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply,
    submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, Rqc.splitEprOp, Rqc.splitPair, Equiv.refl_apply,
    Rqc.eprOp_apply, one_apply, Prod.mk.injEq, smul_eq_mul]
  rw [mul_ite_one_three]
  simp only [edgeSplit_off_eq_iff, edgeSplit_fst, ne_eq]
  exact if_congr (by tauto) rfl rfl

/-- `Ω_{{x,y}} = Ω_{xy} ⊗ 1` after splitting off the edge `e = (x, y)`. -/
theorem regionEpr_pair_eq (e : Edge n) :
    regionEpr (q := q) {e.1.1, e.1.2} =
      ((((q : ℂ) ^ 2)⁻¹ • eprOp (Fin q × Fin q)) ⊗ₖ
        (1 : Matrix ((OffEdge e → Fin q) × (OffEdge e → Fin q)) ((OffEdge e → Fin q) × (OffEdge e → Fin q)) ℂ)).submatrix
        (edgePairSplit e) (edgePairSplit e) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [regionEpr_apply, card_region_pair]
  simp only [forall_not_mem_pair_iff e]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  simp only [edgePairSplit, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply,
    submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, Rqc.eprOp_apply, one_apply, Prod.mk.injEq,
    smul_eq_mul]
  simp only [edgeSplit_off_eq_iff, edgeSplit_fst, Prod.mk.injEq]
  split_ifs <;> first | (exfalso; tauto) | simp

end Epr

/-! ## The edge twirl on two copies -/

theorem submatrix_smul_one_add_smul {ξ κ : Type*} [DecidableEq ξ] {_ : DecidableEq κ} (Ψ : ξ ≃ κ) (a b : ℂ)
    (M : Matrix κ κ ℂ) : (a • (1 : Matrix κ κ ℂ) + b • M).submatrix Ψ Ψ = a • 1 + b • M.submatrix Ψ Ψ := by
  ext x y
  simp [Matrix.one_apply]

section EdgeTwirl

/-- The twirl `∫ (W ⊗ W̄) M (W ⊗ W̄)† du` over a Haar gate `u` on `e`, `W = embedGate e u`, on two copies. -/
def edgeTwirl (e : Edge n) (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ :=
  mint (haar (Fin q × Fin q)) fun u : UG (Fin q × Fin q) =>
    (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ⊗ₖ
      (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)).map star) * M *
    (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ⊗ₖ
      (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)).map star)ᴴ

/-- **The edge twirl is the `U ⊗ Ū` twirl of the two sites**, with the other sites as a spectator. -/
theorem edgeTwirl_submatrix (e : Edge n) (N : Matrix ((Fin q × Fin q) × (Fin q × Fin q))
    ((Fin q × Fin q) × (Fin q × Fin q)) ℂ) :
    edgeTwirl e ((N ⊗ₖ (1 : Matrix ((OffEdge e → Fin q) × (OffEdge e → Fin q))
        ((OffEdge e → Fin q) × (OffEdge e → Fin q)) ℂ)).submatrix (edgePairSplit e) (edgePairSplit e)) =
      (mixTwirl11 N ⊗ₖ (1 : Matrix ((OffEdge e → Fin q) × (OffEdge e → Fin q))
        ((OffEdge e → Fin q) × (OffEdge e → Fin q)) ℂ)).submatrix (edgePairSplit e) (edgePairSplit e) := by
  rw [edgeTwirl]
  simp_rw [kron_conj_embedGate]
  exact mint_conj_submatrix_kron_one _ (edgePairSplit e) _ (fun _ => 1) (fun _ => by simp) N

theorem edgeTwirl_regionEpr_singleton (hq : 2 ≤ q) (e : Edge n) :
    edgeTwirl e (regionEpr (q := q) {e.1.1}) =
      ((q : ℂ) ^ 2 + 1)⁻¹ • 1 + ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • regionEpr {e.1.1, e.1.2} := by
  rw [regionEpr_singleton_eq, edgeTwirl_submatrix, mixTwirl11_splitEprOp hq, regionEpr_pair_eq, add_kronecker,
    smul_kronecker, smul_kronecker, one_kronecker_one, submatrix_smul_one_add_smul]

theorem edgeTwirl_regionEpr_pair (hq : 2 ≤ q) (e : Edge n) :
    edgeTwirl e (regionEpr (q := q) {e.1.1, e.1.2}) = regionEpr {e.1.1, e.1.2} := by
  rw [regionEpr_pair_eq, edgeTwirl_submatrix, mixTwirl11_eprOp hq]

end EdgeTwirl

/-! ## The gate twirl of a pair projector -/

section Gate

variable {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

/-- **The gate twirl acts on a pair projector through the two copies only**:
`E_e(Ω_{ij,B}) = (edgeTwirl e Ω_B ⊗ 1)` relabelled by `pairSplit`. -/
theorem gateCE_latPair (e : Edge n) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    gateCE (q := q) (r + 1) (r' + 1) α e (latPair α B i j) =
      (edgeTwirl e (regionEpr B) ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)).submatrix
        (pairSplit α i j) (pairSplit α i j) := by
  have hR : ∀ U : Matrix (Reg n q) (Reg n q) ℂ, parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ) =
      ((U ⊗ₖ U.map star) ⊗ₖ (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))).submatrix (pairSplit α i j)
        (pairSplit α i j) := fun U => by
    rw [← parRep_kron_one_submatrix_pairSplit, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hb : ∀ u : UG (Fin q × Fin q),
      (parRep r r' (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ)) *
        (parRep r r' (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ))ᴴ = 1 :=
    fun u => Rqc.mul_conjTranspose_self_of_mem_unitaryGroup
      (parRep_kron_one_mem r r' α (Mixed.embedGate_mem_unitary u.2))
  show mint (haar (Fin q × Fin q)) (fun u : UG (Fin q × Fin q) =>
      (parRep (r + 1) (r' + 1) (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
        (1 : Matrix α α ℂ)) * latPair α B i j *
      (parRep (r + 1) (r' + 1) (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
        (1 : Matrix α α ℂ))ᴴ) = _
  simp_rw [hR]
  exact mint_conj_submatrix_kron_one _ (pairSplit α i j) _ _ hb (regionEpr B)

/-- **`E_e(Ω_{ij,{x}}) = (q² + 1)⁻¹ · 1 + q²/(q² + 1) · Ω_{ij,{x,y}}`** for `e = (x, y)`. -/
theorem gateCE_latPair_singleton (hq : 2 ≤ q) (e : Edge n) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    gateCE (q := q) (r + 1) (r' + 1) α e (latPair α {e.1.1} i j) =
      ((q : ℂ) ^ 2 + 1)⁻¹ • 1 + ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • latPair α {e.1.1, e.1.2} i j := by
  rw [gateCE_latPair, edgeTwirl_regionEpr_singleton hq, add_kronecker, smul_kronecker, smul_kronecker,
    one_kronecker_one, submatrix_smul_one_add_smul]
  rfl

/-- **`E_e(Ω_{ij,{x,y}}) = Ω_{ij,{x,y}}`** for `e = (x, y)`. -/
theorem gateCE_latPair_pair (hq : 2 ≤ q) (e : Edge n) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    gateCE (q := q) (r + 1) (r' + 1) α e (latPair α {e.1.1, e.1.2} i j) = latPair α {e.1.1, e.1.2} i j := by
  rw [gateCE_latPair, edgeTwirl_regionEpr_pair hq]
  rfl

/-- A pair projector of a region that avoids both sites of `e` commutes with the gates on `e`. -/
theorem inRepCommutant_gate_latPair (hq : 1 ≤ q) (e : Edge n) {C : Finset (Fin n)} (h₁ : e.1.1 ∉ C)
    (h₂ : e.1.2 ∉ C) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    InRepCommutant ((parRepA (n := n) (q := q) (r + 1) (r' + 1) α).comp (gateRep e)) (latPair α C i j) := by
  intro u
  have hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) C := by
    rw [Finset.disjoint_left]
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact h₁
    · exact h₂
  have hx : e.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := Finset.mem_insert_self _ _
  have hy : e.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := by simp
  have h := (actsOn_parRepA_regionRep (r + 1) (r' + 1) α {e.1.1, e.1.2} (gateLocalU e hx hy u)).commute_of_disjoint
    hd (actsOn_latPair hq C i j)
  have hg : (((parRepA (r + 1) (r' + 1) α).comp (regionRep {e.1.1, e.1.2})) (gateLocalU e hx hy u) :
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) =
      (((parRepA (r + 1) (r' + 1) α).comp (gateRep e)) u :
        Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) := by
    show ((parRepA (r + 1) (r' + 1) α (regionRep {e.1.1, e.1.2} (gateLocalU e hx hy u)) :
        Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)) =
      ((parRepA (r + 1) (r' + 1) α (gateRep e u)) :
        Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)
    rw [regionRep_gateLocalU]
  rw [hg] at h
  exact h.eq

/-- A pair projector of a region that avoids both sites of `e` passes through `E_e`. -/
theorem gateCE_latPair_mul (hq : 1 ≤ q) (e : Edge n) {C : Finset (Fin n)} (h₁ : e.1.1 ∉ C) (h₂ : e.1.2 ∉ C)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) (X : Matrix (PReg n q (r + 1) (r' + 1) × α)
      (PReg n q (r + 1) (r' + 1) × α) ℂ) :
    gateCE (r + 1) (r' + 1) α e (latPair α C i j * X) = latPair α C i j * gateCE (r + 1) (r' + 1) α e X :=
  groupTwirl_mul_left _ (inRepCommutant_gate_latPair α hq e h₁ h₂ i j) X

/-- A pair projector of a region that avoids both sites of `e` is fixed by `E_e`. -/
theorem gateCE_latPair_of_not_mem (hq : 1 ≤ q) (e : Edge n) {C : Finset (Fin n)} (h₁ : e.1.1 ∉ C)
    (h₂ : e.1.2 ∉ C) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    gateCE (q := q) (r + 1) (r' + 1) α e (latPair α C i j) = latPair α C i j :=
  groupTwirl_of_inRepCommutant _ (inRepCommutant_gate_latPair α hq e h₁ h₂ i j)

end Gate

end StrongKDesign

end
