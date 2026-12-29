import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.Strong.Relative.DegreeDecay.Proof
import Designs.Weak.Relative.HigherMoments.Brickwork.LowPart

/-!
# One brickwork layer inside an interval decreases the part of high degree

Let `I` be an interval of the chain that is a union of cells of layer `p`, and let `V` be fixed by the averages over the
gates of layer `p` in `I`. The averages over the gates of the other layer inside `I` (`innerCE`) do not increase the
part of `V` of degree at most `s` in `I`. They multiply the squared norm of the rest by at most `b²`, where `b` bounds
the norm of two brickwork layers on traceless operators on more than `s` copies.

## Main results

* `lowDegree_comp_reindex`: the projection to low degree does not depend on the names of the basis vectors;
* `groupTwirl_block`: the average over a circuit on an interval, acting on `t` copies of the chain, is the composition
  of the averages over its gates;
* **`hsN_innerCE_le`**: `‖innerCE V‖² ≤ (1 - b²) ‖P_{I,s} V‖² + b² ‖V‖²`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

/-! ## Reindexing -/

section Reindex

variable {ι κ n : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]

/-- `reindexUG` as a continuous homomorphism. -/
def reindexHom (e : ι ≃ κ) : UGι ι →ₜ* UGι κ where
  toMonoidHom := (reindexUG e).toMonoidHom
  continuous_toFun := continuous_reindexUG e

theorem coe_reindexHom (e : ι ≃ κ) (U : UGι ι) :
    (reindexHom e U : Matrix κ κ ℂ) = Matrix.reindex e e (U : Matrix ι ι ℂ) := rfl

theorem lowDegree_comp_reindex_lowDegree {s : ℕ} (e : κ ≃ ι) (π : UGι ι →ₜ* Matrix.unitaryGroup n ℂ)
    (X : Matrix n n ℂ) : lowDegree s (π.comp (reindexHom e)) (lowDegree s π X) = lowDegree s π X :=
  lowDegree_comp_lowDegree (π := π) (reindexHom e) e.symm (fun _ _ => 1) (fun V a b => by
    rw [one_mul, coe_reindexHom, Matrix.reindex_apply, Matrix.submatrix_apply]) X

/-- **The projection to low degree does not depend on the names of the basis vectors.** -/
theorem lowDegree_comp_reindex {s : ℕ} (e : κ ≃ ι) (π : UGι ι →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    lowDegree s (π.comp (reindexHom e)) X = lowDegree s π X := by
  have h : (π.comp (reindexHom e)).comp (reindexHom e.symm) = π := by
    refine ContinuousMonoidHom.ext fun U => congrArg π (Subtype.ext ?_)
    change Matrix.reindex e e (Matrix.reindex e.symm e.symm (U : Matrix ι ι ℂ)) = U
    ext a b
    simp [Matrix.reindex_apply]
  refine (isHSProjection_lowDegree (s := s) (π.comp (reindexHom e))).ext_range (isHSProjection_lowDegree π)
    (lowDegree_comp_reindex_lowDegree e π) (fun Y => ?_) X
  have h1 := lowDegree_comp_reindex_lowDegree (s := s) e.symm (π.comp (reindexHom e)) Y
  rwa [h] at h1

theorem repDegreeLE_iff {t : ℕ} {π : UGι ι →ₜ* Matrix.unitaryGroup n ℂ} :
    RepDegreeLE π t ↔ ∀ X, lowDegree t π X = X :=
  ⟨fun h X => (lowDegree_eq_self_iff π).2 fun A => h A X, fun h A X => (lowDegree_eq_self_iff π).1 (h X) A⟩

end Reindex

end Rqc

namespace StrongKDesign

open StrongDesign ChainCuts
open ApproxDesign (circuitLaw)

variable {n q s t m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## Circuits on a block -/

section Block

variable (σ : Fin m ↪ Fin n) {B : Finset (Fin n)} (hB : ∀ k, k ∈ B ↔ ∃ j, σ j = k)

variable (q t α) in
/-- The unitaries on `m` sites acting on `t` copies of the block `B = σ (Fin m)`. -/
def intervalRep : UG (Reg m q) →ₜ* unitaryGroup (PReg n q t 0 × α) ℂ :=
  ((parRepA t 0 α).comp (regionRep B)).comp (Rqc.reindexHom (blockConfEquiv σ hB))

theorem lowDegree_intervalRep (X : MatA) : Rqc.lowDegree s (intervalRep q t α σ hB) X = regionLow s t B α X :=
  Rqc.lowDegree_comp_reindex _ _ X

theorem intervalRep_gateRep (e : Edge m) :
    (intervalRep q t α σ hB).comp (gateRep e) = (parRepA t 0 α).comp (gateRep (mapEdge σ e)) := by
  refine ContinuousMonoidHom.ext fun u => congrArg (parRepA t 0 α) (Subtype.ext ?_)
  change embedRegion B (Matrix.reindex (blockConfEquiv σ hB) (blockConfEquiv σ hB)
    (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))) = embedGate (mapEdge σ e) u
  rw [← embedBlock_eq_embedRegion σ hB, embedGate_mapEdge_eq]

/-- **The average over a circuit on a block** is the composition of the averages over its gates. -/
theorem groupTwirl_block (l : List (Edge m)) (X : MatA) :
    Rqc.groupTwirl (circuitLaw q l.get) (intervalRep q t α σ hB) X = chanList t 0 α (l.map (mapEdge σ)) X := by
  rw [groupTwirl_circuitLaw_rep]
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, ih, List.map_cons, chanList_cons, intervalRep_gateRep]
    rfl

theorem repDegreeLE_intervalRep (hq : 1 ≤ q) : Rqc.RepDegreeLE (intervalRep q t α σ hB) t :=
  Rqc.repDegreeLE_iff.2 fun X => by
    rw [lowDegree_intervalRep]
    exact regionLow_eq_self hq le_rfl X

/-- The gates of a block commute with the projection of the block. -/
theorem regionLow_chanList_comm {l : List (Edge n)} (hl : ∀ e ∈ l, e.1.1 ∈ B ∧ e.1.2 ∈ B) (X : MatA) :
    regionLow s t B α (chanList t 0 α l X) = chanList t 0 α l (regionLow s t B α X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have he := hl e List.mem_cons_self
    have h1 : ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ B := by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact he.1
      · exact (Finset.mem_singleton.1 hk) ▸ he.2
    rw [chanList_cons, ih fun f hf => hl f (List.mem_cons_of_mem _ hf), chanList_cons, gateCE_eq_regionCE_pair,
      regionLow_regionCE_comm h1]

theorem chanList_eq_self {l : List (Edge n)} {X : MatA} (h : ∀ e ∈ l, gateCE t 0 α e X = X) :
    chanList t 0 α l X = X := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [chanList_cons, h e List.mem_cons_self]
    exact ih fun f hf => h f (List.mem_cons_of_mem _ hf)

include hB in
/-- **Two layers on a block.** If `V` is fixed by the gates of the first layer `r`, then the second layer satisfies
`‖· V‖² ≤ (1 - b²) ‖P V‖² + b² ‖V‖²`, where `P` projects to degree at most `s` in the block. -/
theorem hsN_blockLayer_le {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c) (h : BrickworkDegreeDecay q C c)
    (hm : 2 ≤ m) (r : ℕ) {V : MatA} (hV : ∀ e ∈ chainLayer m (r % 2), gateCE t 0 α (mapEdge σ e) V = V) :
    hsN (chanList t 0 α ((chainLayer m ((r + 1) % 2)).map (mapEdge σ)) V) ≤
      (1 - degreeNorm q C c (s + 1) ^ 2) * hsN (regionLow s t B α V) + degreeNorm q C c (s + 1) ^ 2 * hsN V := by
  set b := degreeNorm q C c (s + 1)
  set l := (chainLayer m ((r + 1) % 2)).map (mapEdge σ) with hl
  have hin : ∀ (l' : List (Edge m)), ∀ e ∈ l'.map (mapEdge σ), e.1.1 ∈ B ∧ e.1.2 ∈ B := by
    intro l' e he
    obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
    exact ⟨(hB _).2 ⟨_, rfl⟩, (hB _).2 ⟨_, rfl⟩⟩
  have hP := isHSProjection_regionLow (n := n) (q := q) (s := s) (t := t) (B := B) (α := α)
  set V₁ := regionLow s t B α V
  have h1 := hP.hsN_eq_add V
  have h2 := hP.hsN_eq_add (chanList t 0 α l V)
  rw [regionLow_chanList_comm (hin _), ← map_sub] at h2
  have h3 : hsN (chanList t 0 α l V₁) ≤ hsN V₁ := hsN_chanList_le_hsN α l V₁
  have h4 : hsN (chanList t 0 α l (V - V₁)) ≤ b ^ 2 * hsN (V - V₁) := by
    rcases le_total t s with hts | hst
    · have h5 : V - V₁ = 0 := sub_eq_zero.2 (regionLow_eq_self (by omega) hts V).symm
      rw [h5, map_zero]
      simp [hsN]
    · have h6 : chanList t 0 α l (V - V₁) =
          Rqc.groupTwirl (circuitLaw q (chainBrickwork m r 2).get) (intervalRep q t α σ hB) (V - V₁) := by
        have e1 : chainBrickwork m r 2 = chainLayer m (r % 2) ++ chainLayer m ((r + 1) % 2) := by
          rw [show 2 = 0 + 1 + 1 from rfl, chainBrickwork_succ, chainBrickwork_succ, Nat.zero_add, Nat.add_zero]
          rfl
        have h7 : chanList t 0 α ((chainLayer m (r % 2)).map (mapEdge σ)) V = V :=
          chanList_eq_self fun e he => by
            obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
            exact hV e' he'
        have h8 : chanList t 0 α ((chainLayer m (r % 2)).map (mapEdge σ)) V₁ = V₁ :=
          (regionLow_chanList_comm (hin _) V).symm.trans (congrArg (regionLow s t B α) h7)
        have h9 : chanList t 0 α ((chainLayer m (r % 2)).map (mapEdge σ)) (V - V₁) = V - V₁ := by
          rw [map_sub, h7, h8]
        rw [groupTwirl_block, e1, List.map_append, chanList_append, h9]
      have : Nonempty (Reg m q) := ⟨fun _ => ⟨0, by omega⟩⟩
      rw [h6]
      refine Rqc.hsN_groupTwirl_le_of_lowDegree_eq_zero _ hst (fun j hj _ X hX => ?_)
        (repDegreeLE_intervalRep σ hB (by omega)) ?_
      · refine (hsN_groupTwirl_chainBrickwork_le hq h hm (by omega) r 2 hX).trans
          (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg X))
        rw [show 2 - 1 = 1 from rfl, pow_one]
        refine pow_le_pow_left₀ (degreeNorm_nonneg hC j) (min_le_min_left _ (mul_le_mul_of_nonneg_left ?_
          (zero_le_one.trans hC))) 2
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 hc)
        have : ((s + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith only [this]
      · rw [lowDegree_intervalRep, map_sub, sub_eq_zero]
        exact (hP.idem V).symm
  rw [h2]
  have h8 : (1 - b ^ 2) * hsN V₁ + b ^ 2 * hsN V = hsN V₁ + b ^ 2 * hsN (V - V₁) := by rw [h1]; ring
  rw [h8]
  exact add_le_add h3 h4

end Block

/-! ## The blocks of a chain are intervals -/

/-- Every block of a cut set is the image of an interval `i ↦ a + i`. -/
theorem exists_interval (S : Set ℕ) (x : Fin n) : ∃ (a m : ℕ) (h : a + m ≤ n), 1 ≤ m ∧
    ∀ k, k ∈ blockAt S x ↔ ∃ j : Fin m, (⟨a + j.1, by omega⟩ : Fin n) = k := by
  have hne : (blockAt S x).Nonempty := ⟨x, self_mem_blockAt S x⟩
  set a := (blockAt S x).min' hne
  set b := (blockAt S x).max' hne
  have ha : a ∈ blockAt S x := Finset.min'_mem _ _
  have hb : b ∈ blockAt S x := Finset.max'_mem _ _
  have hab : a.1 ≤ b.1 := Finset.min'_le _ b hb
  have hbn := b.2
  refine ⟨a.1, b.1 + 1 - a.1, by omega, by omega, fun k => ⟨fun hk => ?_, ?_⟩⟩
  · have h1 : a.1 ≤ k.1 := Finset.min'_le _ k hk
    have h2 : k.1 ≤ b.1 := Finset.le_max' _ k hk
    exact ⟨⟨k.1 - a.1, by omega⟩, Fin.ext (by change a.1 + (k.1 - a.1) = k.1; omega)⟩
  · rintro ⟨j, rfl⟩
    have hj := j.2
    rw [mem_blockAt] at ha hb ⊢
    intro c hc
    have h1 := ha c hc
    have h2 := hb c hc
    change x.1 < c ↔ a.1 + j.1 < c
    omega

/-- The interval `i ↦ a + i` in the chain. -/
def shiftEmb {a m n : ℕ} (h : a + m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun j => ⟨a + j.1, by omega⟩, fun i j hij => Fin.ext (by
    have := congrArg Fin.val hij
    change a + i.1 = a + j.1 at this
    omega)⟩

theorem mem_chainLayer {r : ℕ} {e : Edge n} (he : e ∈ chainLayer n r) : e.1.2.1 = e.1.1.1 + 1 ∧ e.1.1.1 % 2 = r := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, PathGap.mem_layer.1 hi⟩

/-! ## The other layer inside an interval -/

open Classical in
variable (q t α) in
/-- The average over the cells of layer `p` that are inside `I`. -/
def innerCE (p : ℕ) (I : Finset (Fin n)) : MatA →ₗ[ℂ] MatA :=
  Rqc.listComp (fun B => regionLow 0 t B α) ((blocksOf n (cellCuts p)).filter fun B => B ⊆ I)

variable {p p' : ℕ} {I J : Finset (Fin n)}

theorem mem_innerBlocks {B : Finset (Fin n)} : (B ∈ (blocksOf n (cellCuts p)).filter (· ⊆ I)) ↔
    (∃ x, blockAt (cellCuts p) x = B) ∧ B ⊆ I := by
  rw [List.mem_filter, mem_blocksOf, decide_eq_true_eq]

theorem innerBlocks_comm (p : ℕ) (I : Finset (Fin n)) :
    ∀ A ∈ (blocksOf n (cellCuts p)).filter fun B => B ⊆ I, ∀ B ∈ (blocksOf n (cellCuts p)).filter fun B => B ⊆ I,
      ∀ X : MatA, regionLow 0 t A α (regionLow 0 t B α X) = regionLow 0 t B α (regionLow 0 t A α X) :=
  fun A hA B hB => regionLow_blocksOf_comm _ A (List.mem_filter.1 hA).1 B (List.mem_filter.1 hB).1

theorem isHSProjection_innerCE (p : ℕ) (I : Finset (Fin n)) : Rqc.IsHSProjection (innerCE q t α p I) :=
  Rqc.isHSProjection_listComp (fun _ _ => isHSProjection_regionLow) (innerBlocks_comm p I)

theorem innerCE_eq_self_iff {X : MatA} : innerCE q t α p I X = X ↔
    ∀ x : Fin n, blockAt (cellCuts p) x ⊆ I → regionLow 0 t (blockAt (cellCuts p) x) α X = X := by
  rw [innerCE, Rqc.listComp_eq_self_iff (fun _ _ => isHSProjection_regionLow) (innerBlocks_comm p I)]
  exact ⟨fun h x hx => h _ (mem_innerBlocks.2 ⟨⟨x, rfl⟩, hx⟩), fun h _ hB => by
    obtain ⟨⟨x, rfl⟩, hx⟩ := mem_innerBlocks.1 hB
    exact h x hx⟩

/-- `innerCE` commutes with the projection of a region that contains `I` or is disjoint from `I`. -/
theorem regionLow_innerCE_comm (h : I ⊆ J ∨ Disjoint I J) (X : MatA) :
    regionLow s t J α (innerCE q t α p I X) = innerCE q t α p I (regionLow s t J α X) :=
  Rqc.comm_listComp (F := regionLow s t J α) (fun B hB Y => by
    have hBI := (mem_innerBlocks.1 hB).2
    exact regionLow_regionLow_comm (h.imp hBI.trans fun hd => Finset.disjoint_of_subset_left hBI hd) Y) X

theorem innerCE_comm (h : Disjoint I J) (X : MatA) :
    innerCE q t α p I (innerCE q t α p' J X) = innerCE q t α p' J (innerCE q t α p I X) :=
  Rqc.comm_listComp (F := innerCE q t α p I) (fun B hB Y =>
    (regionLow_innerCE_comm (Or.inr (Finset.disjoint_of_subset_right (mem_innerBlocks.1 hB).2 h)) Y).symm) X

theorem innerCE_layerCE (X : MatA) : innerCE q t α p I (layerCE n q t α p X) = layerCE n q t α p X :=
  innerCE_eq_self_iff.2 fun x _ => cutProj_eq_self_iff.1 ((isHSProjection_cutProj (cellCuts p)).idem X) x

/-- A gate of layer `p` inside the cell of its left site. -/
theorem gateCE_eq_self {e : Edge n} (he : e.1.2.1 = e.1.1.1 + 1) (hp : e.1.1.1 % 2 = p) (hq : 1 ≤ q) {X : MatA}
    (hX : regionLow 0 t (blockAt (cellCuts p) e.1.1) α X = X) : gateCE t 0 α e X = X := by
  rw [gateCE_eq_regionCE_pair, ← regionLow_zero]
  refine regionLow_eq_self_of_subset hq (fun k hk => ?_) hX
  rcases Finset.mem_insert.1 hk with rfl | hk
  · exact self_mem_blockAt _ _
  · rw [Finset.mem_singleton.1 hk, mem_blockAt]
    intro c hc
    have hc' : c % 2 = p := hc
    omega

/-- **The gap on an interval.** Let `I` be a block for a subset of the cuts of layer `p` and let `V` be fixed by the
averages over the cells of layer `p` inside `I`. Then the averages over the cells of the other layer inside `I` satisfy
`‖innerCE V‖² ≤ (1 - b²) ‖P V‖² + b² ‖V‖²`, where `P` projects to degree at most `s` in `I` and `b` bounds the norm of
two layers on traceless operators on more than `s` copies. -/
theorem hsN_innerCE_le {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c) (h : BrickworkDegreeDecay q C c)
    (hpp : p + p' = 1) {S : Set ℕ} (x : Fin n) {V : MatA}
    (hV : innerCE q t α p (blockAt (S ∩ cellCuts p) x) V = V) :
    hsN (innerCE q t α p' (blockAt (S ∩ cellCuts p) x) V) ≤
      (1 - degreeNorm q C c (s + 1) ^ 2) * hsN (regionLow s t (blockAt (S ∩ cellCuts p) x) α V) +
        degreeNorm q C c (s + 1) ^ 2 * hsN V := by
  have hq1 : 1 ≤ q := by omega
  have hcell : ∀ y ∈ blockAt (S ∩ cellCuts p) x, regionLow 0 t (blockAt (cellCuts p) y) α V = V := fun y hy =>
    innerCE_eq_self_iff.1 hV y (by
      rw [← blockAt_eq_of_mem hy]
      exact blockAt_mono (fun c hc _ => hc.2) y)
  have hF := isHSProjection_innerCE (q := q) (t := t) (α := α) p' (blockAt (S ∩ cellCuts p) x)
  obtain ⟨a, m, ham, hm1, hmem⟩ := exists_interval (S ∩ cellCuts p) x
  rcases Nat.lt_or_ge m 2 with hm | hm
  · -- one site
    have h1 : regionLow s t (blockAt (S ∩ cellCuts p) x) α V = V := by
      refine regionLow_eq_self_of_le hq1 (Nat.zero_le s) (regionLow_eq_self_of_subset hq1 (fun k hk => ?_)
        (hcell x (self_mem_blockAt _ x)))
      obtain ⟨i, hi⟩ := (hmem k).1 hk
      obtain ⟨j, hj⟩ := (hmem x).1 (self_mem_blockAt _ x)
      have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
      have hkx : k = x := by rw [← hi, ← hj, hij]
      rw [hkx]
      exact self_mem_blockAt _ x
    rw [h1]
    refine (hF.hsN_le_self V).trans (le_of_eq ?_)
    ring
  · set σ := shiftEmb ham
    have hσ : ∀ k, k ∈ blockAt (S ∩ cellCuts p) x ↔ ∃ j, σ j = k := hmem
    have hσ1 : ∀ j, (σ j).1 = a + j.1 := fun _ => rfl
    have hr : (a + (a + p) % 2) % 2 = p := by omega
    have hmod : (a + p) % 2 % 2 = (a + p) % 2 := Nat.mod_mod _ _
    have h1 := hsN_blockLayer_le (s := s) (t := t) (α := α) σ hσ hq hC hc h hm ((a + p) % 2) (V := V)
      (fun e he => by
        obtain ⟨he1, he2⟩ := mem_chainLayer he
        refine gateCE_eq_self (p := p) (by rw [mapEdge, hσ1, hσ1, he1]; rfl) ?_ hq1
          (hcell _ ((hσ _).2 ⟨_, rfl⟩))
        change (a + e.1.1.1) % 2 = p
        omega)
    refine le_trans ?_ h1
    -- the average over the cells absorbs the gates
    set l := (chainLayer m (((a + p) % 2 + 1) % 2)).map (mapEdge σ) with hl
    have h2 : ∀ e ∈ l, ∀ Y : MatA, gateCE t 0 α e (innerCE q t α p' (blockAt (S ∩ cellCuts p) x) Y) =
        innerCE q t α p' (blockAt (S ∩ cellCuts p) x) Y := by
      intro e he Y
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      obtain ⟨he1, he2⟩ := mem_chainLayer he'
      have hpar : (mapEdge σ e').1.1.1 % 2 = p' := by
        change (a + e'.1.1.1) % 2 = p'
        omega
      refine gateCE_eq_self (p := p') (by rw [mapEdge, hσ1, hσ1, he1]; rfl) hpar hq1
        (innerCE_eq_self_iff.1 (hF.idem Y) _ fun k hk => ?_)
      rw [mem_blockAt] at hk
      have h3 := hk (a + e'.1.1.1) (show (a + e'.1.1.1) % 2 = p' from hpar)
      have h4 := hk (a + e'.1.1.1 + 2) (show (a + e'.1.1.1 + 2) % 2 = p' by
        have : (a + e'.1.1.1) % 2 = p' := hpar
        omega)
      change (a + e'.1.1.1 < a + e'.1.1.1 ↔ k.1 < a + e'.1.1.1) at h3
      change (a + e'.1.1.1 < a + e'.1.1.1 + 2 ↔ k.1 < a + e'.1.1.1 + 2) at h4
      refine (hσ k).2 ?_
      by_cases hk0 : k.1 = a + e'.1.1.1
      · exact ⟨e'.1.1, Fin.ext hk0.symm⟩
      · exact ⟨e'.1.2, Fin.ext (by rw [hσ1, he1]; omega)⟩
    have h5 : ∀ (l' : List (Edge n)), (∀ e ∈ l', e ∈ l) → ∀ Y : MatA,
        innerCE q t α p' (blockAt (S ∩ cellCuts p) x) (chanList t 0 α l' Y) =
          innerCE q t α p' (blockAt (S ∩ cellCuts p) x) Y := by
      intro l'
      induction l' with
      | nil => exact fun _ _ => rfl
      | cons e l' ih =>
        intro hl' Y
        have hg : Rqc.IsHSProjection (gateCE (q := q) t 0 α e) := Rqc.isHSProjection_groupTwirl _ _
        rw [chanList_cons, ih fun f hf => hl' f (List.mem_cons_of_mem _ hf)]
        exact hg.comp_eq_of_comp_eq hF (h2 e (hl' e List.mem_cons_self)) Y
    rw [← h5 l (fun _ he => he) V]
    exact hF.hsN_le_self _

end StrongKDesign

end
