import Designs.Weak.Relative.HigherMoments.Brickwork.Evolution
import Designs.Strong.Relative.BrickworkNorm

/-!
# Brickwork circuits as periods of cell averages

`layerCE p` averages over the gates of layer `p` and over the single sites that are in no gate of this layer. A single
site is in a gate of the other layer, so after the other layer the averages over single sites do nothing. Therefore
`twoLayers` is two layers of the brickwork circuit, except for the first layer.

## Main results

* `layerCE_chanList`: `layerCE p` after the layer `p'` is the layer `p`;
* `iterate_twoLayers_chanList`: `j` periods after a first layer are `2 j + 1` layers of brickwork;
* **`hsN_chainBrickwork_eq`**: `‖2 j + 2 layers of Y‖ = ‖layerCE (j periods of Y₁)‖`, where `Y₁` is `Y` after one layer;
* `chanList_chainBrickwork_reverse`: the reversed circuit is a brickwork circuit.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign ChainCuts

variable {n q s t : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {p p' : ℕ}

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## The cells of a layer -/

theorem mem_gate_of_val {e : Edge n} {y : Fin n} (h : y.1 = e.1.1.1 ∨ y.1 = e.1.2.1) :
    y ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := by
  rcases h with h | h
  · exact Finset.mem_insert.2 (Or.inl (Fin.ext h))
  · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Fin.ext h)))

theorem exists_gate {x : ℕ} (hx : x + 1 < n) (hp : x % 2 = p) :
    ∃ e ∈ chainLayer n p, e.1.1.1 = x ∧ e.1.2.1 = x + 1 := by
  unfold chainLayer
  exact ⟨_, List.mem_map.2 ⟨⟨x, by omega⟩, PathGap.mem_layer.2 hp, rfl⟩, rfl, rfl⟩

/-- A cell of layer `p` is a gate of layer `p`, or a single site in no gate of layer `p` and in a gate of the other
layer. -/
theorem cell_cases (hpp : p + p' = 1) (hn : 2 ≤ n) (x : Fin n) :
    (∃ e ∈ chainLayer n p, blockAt (cellCuts p) x ⊆ {e.1.1, e.1.2}) ∨
      ((∃ f ∈ chainLayer n p', blockAt (cellCuts p) x ⊆ {f.1.1, f.1.2}) ∧
        ∀ e ∈ chainLayer n p, e.1.1 ∉ blockAt (cellCuts p) x ∧ e.1.2 ∉ blockAt (cellCuts p) x) := by
  have hx := x.2
  have hcut : ∀ {y : Fin n}, y ∈ blockAt (cellCuts p) x → ∀ c, c % 2 = p → (x.1 < c ↔ y.1 < c) := fun hy c hc =>
    mem_blockAt.1 hy c hc
  by_cases h1 : x.1 % 2 = p
  · by_cases h2 : x.1 + 1 < n
    · obtain ⟨e, he, e1, e2⟩ := exists_gate h2 h1
      refine Or.inl ⟨e, he, fun y hy => mem_gate_of_val ?_⟩
      have h3 := hcut hy x.1 h1
      have h4 := hcut hy (x.1 + 2) (by omega)
      omega
    · have hsingle : ∀ {y : Fin n}, y ∈ blockAt (cellCuts p) x → y.1 = x.1 := fun {y} hy => by
        have h3 := hcut hy x.1 h1
        have := y.2
        omega
      obtain ⟨f, hf, e1, e2⟩ := exists_gate (n := n) (x := x.1 - 1) (p := p') (by omega) (by omega)
      refine Or.inr ⟨⟨f, hf, fun y hy => mem_gate_of_val ?_⟩, fun e he => ?_⟩
      · have := hsingle hy
        omega
      · obtain ⟨h3, h4⟩ := mem_chainLayer he
        have h5 := e.1.2.2
        exact ⟨fun h => by have := hsingle h; omega, fun h => by have := hsingle h; omega⟩
  · by_cases h2 : 1 ≤ x.1
    · obtain ⟨e, he, e1, e2⟩ := exists_gate (n := n) (x := x.1 - 1) (p := p) (by omega) (by omega)
      refine Or.inl ⟨e, he, fun y hy => mem_gate_of_val ?_⟩
      have h3 := hcut hy (x.1 - 1) (by omega)
      have h4 := hcut hy (x.1 + 1) (by omega)
      omega
    · have hsingle : ∀ {y : Fin n}, y ∈ blockAt (cellCuts p) x → y.1 = x.1 := fun {y} hy => by
        have h3 := hcut hy (x.1 + 1) (by omega)
        omega
      obtain ⟨f, hf, e1, e2⟩ := exists_gate (n := n) (x := x.1) (p := p') (by omega) (by omega)
      refine Or.inr ⟨⟨f, hf, fun y hy => mem_gate_of_val ?_⟩, fun e he => ?_⟩
      · have := hsingle hy
        omega
      · obtain ⟨h3, h4⟩ := mem_chainLayer he
        exact ⟨fun h => by have := hsingle h; omega, fun h => by have := hsingle h; omega⟩

/-! ## A layer after the other layer -/

theorem gateCE_chanList_of_mem {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f) {e : Edge n} (he : e ∈ l)
    (X : MatA) : gateCE t 0 α e (chanList t 0 α l X) = chanList t 0 α l X := by
  induction l generalizing X with
  | nil => exact absurd he List.not_mem_nil
  | cons f l ih =>
    rw [List.pairwise_cons] at hl
    rw [chanList_cons]
    rcases List.mem_cons.1 he with h | h
    · rw [h, ← gateCE_comm_chanList t 0 α hl.1, (isCondExp_gateCE t 0 α f).idem]
    · exact ih hl.2 h _

theorem regionLow_chanList_comm_of_disjoint {B : Finset (Fin n)} {l : List (Edge n)}
    (hl : ∀ e ∈ l, e.1.1 ∉ B ∧ e.1.2 ∉ B) (X : MatA) :
    regionLow s t B α (chanList t 0 α l X) = chanList t 0 α l (regionLow s t B α X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have he := hl e List.mem_cons_self
    have hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) B := by
      rw [Finset.disjoint_left]
      intro k hk
      rcases Finset.mem_insert.1 hk with h | h
      · rw [h]
        exact he.1
      · rw [Finset.mem_singleton.1 h]
        exact he.2
    have h1 : ∀ Y : MatA, regionLow s t B α (gateCE t 0 α e Y) = gateCE t 0 α e (regionLow s t B α Y) := fun Y => by
      rw [gateCE_eq_regionCE_pair, ← regionLow_zero, ← regionLow_zero]
      exact regionLow_regionLow_comm (Or.inr hd) Y
    rw [chanList_cons, ih fun f hf => hl f (List.mem_cons_of_mem _ hf), chanList_cons, h1]

theorem isHSProjection_gateCE (e : Edge n) : Rqc.IsHSProjection (gateCE (q := q) t 0 α e) := by
  have h0 : regionLow (q := q) 0 t ({e.1.1, e.1.2} : Finset (Fin n)) α = gateCE t 0 α e := by
    rw [gateCE_eq_regionCE_pair]
    exact LinearMap.ext (regionLow_zero _)
  rw [← h0]
  exact isHSProjection_regionLow

/-- The average over the cells absorbs the gates of its layer. -/
theorem layerCE_chanList_self (hq : 1 ≤ q) {l : List (Edge n)} (hl : ∀ e ∈ l, e ∈ chainLayer n p) (X : MatA) :
    layerCE n q t α p (chanList t 0 α l X) = layerCE n q t α p X := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have he := mem_chainLayer (hl e List.mem_cons_self)
    rw [chanList_cons, ih fun f hf => hl f (List.mem_cons_of_mem _ hf)]
    exact (isHSProjection_gateCE e).comp_eq_of_comp_eq (isHSProjection_cutProj (cellCuts p)) (fun Y =>
      gateCE_eq_self he.1 he.2 hq (cutProj_eq_self_iff.1 ((isHSProjection_cutProj (cellCuts p)).idem Y) _)) X

/-- **After the other layer, the average over the cells is the layer of gates.** -/
theorem layerCE_chanList (hq : 1 ≤ q) (hn : 2 ≤ n) (hpp : p + p' = 1) (X : MatA) :
    layerCE n q t α p (chanList t 0 α (chainLayer n p') X) =
      chanList t 0 α (chainLayer n p) (chanList t 0 α (chainLayer n p') X) := by
  rw [← layerCE_chanList_self hq (fun _ he => he) (chanList t 0 α (chainLayer n p') X)]
  refine cutProj_eq_self_iff.2 fun x => ?_
  rcases cell_cases hpp hn x with ⟨e, he, hsub⟩ | ⟨⟨f, hf, hsub⟩, hno⟩
  · refine regionLow_eq_self_of_subset hq hsub ?_
    rw [regionLow_zero, ← gateCE_eq_regionCE_pair]
    exact gateCE_chanList_of_mem (pairwise_chainLayer n p) he _
  · rw [regionLow_chanList_comm_of_disjoint hno]
    refine congrArg (chanList t 0 α (chainLayer n p)) (regionLow_eq_self_of_subset hq hsub ?_)
    rw [regionLow_zero, ← gateCE_eq_regionCE_pair]
    exact gateCE_chanList_of_mem (pairwise_chainLayer n p') hf _

/-! ## Periods -/

/-- `j` periods after a first layer are `2 j + 1` layers of brickwork. -/
theorem iterate_twoLayers_chanList (hq : 1 ≤ q) (hn : 2 ≤ n) (r j : ℕ) (Y : MatA) :
    (twoLayers n q t α ((r + 1) % 2) (r % 2))^[j] (chanList t 0 α (chainLayer n (r % 2)) Y) =
      chanList t 0 α (chainBrickwork n r (2 * j + 1)) Y := by
  induction j with
  | zero =>
    rw [Nat.mul_zero, chainBrickwork_succ]
    rfl
  | succ j ih =>
    have e1 : (r + (2 * j + 1)) % 2 = (r + 1) % 2 := by omega
    have e2 : (r + (2 * j + 1 + 1)) % 2 = r % 2 := by omega
    have e3 : (r + 2 * j) % 2 = r % 2 := by omega
    rw [Function.iterate_succ_apply', ih, show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring,
      chainBrickwork_succ n r (2 * j + 1 + 1), chainBrickwork_succ n r (2 * j + 1), e1, e2, chanList_append,
      chanList_append, twoLayers, chainBrickwork_succ n r (2 * j), e3, chanList_append,
      layerCE_chanList hq hn (by omega), layerCE_chanList hq hn (by omega)]

/-- **`2 j + 2` layers of brickwork** in terms of the averages over the cells. -/
theorem hsN_chainBrickwork_eq (hq : 1 ≤ q) (hn : 2 ≤ n) (r j : ℕ) (Y : MatA) :
    hsN (chanList t 0 α (chainBrickwork n r (2 * j + 2)) Y) =
      hsN (layerCE n q t α ((r + 1) % 2)
        ((twoLayers n q t α ((r + 1) % 2) (r % 2))^[j] (chanList t 0 α (chainLayer n (r % 2)) Y))) := by
  have e1 : (r + (2 * j + 1)) % 2 = (r + 1) % 2 := by omega
  have e3 : (r + 2 * j) % 2 = r % 2 := by omega
  rw [iterate_twoLayers_chanList hq hn, chainBrickwork_succ n r (2 * j + 1), e1, chanList_append,
    chainBrickwork_succ n r (2 * j), e3, chanList_append, layerCE_chanList hq hn (by omega)]

/-- The reversed circuit is a brickwork circuit. -/
theorem chanList_chainBrickwork_reverse (r T : ℕ) (X : MatA) :
    chanList t 0 α (chainBrickwork n r T).reverse X = chanList t 0 α (chainBrickwork n (r + T + 1) T) X := by
  induction T generalizing r X with
  | zero => rfl
  | succ T ih =>
    have e1 : chainBrickwork n r (T + 1) = chainLayer n (r % 2) ++ chainBrickwork n (r + 1) T := by
      rw [Nat.add_comm T 1, chainBrickwork_add, chainBrickwork_succ]
      rfl
    have e2 : (r + (T + 1) + 1 + T) % 2 = r % 2 := by omega
    rw [e1, List.reverse_append, chanList_append, ih, chanList_reverse_apply (pairwise_chainLayer n _),
      chainBrickwork_succ n (r + (T + 1) + 1) T, e2, chanList_append, show r + 1 + T + 1 = r + (T + 1) + 1 by ring]

end StrongKDesign

end
