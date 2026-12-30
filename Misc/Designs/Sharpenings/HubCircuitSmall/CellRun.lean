import Misc.Designs.Sharpenings.HubCircuitSmall.SiteMap

/-!
# The hub circuit: the layers that act inside the cells

Gates on disjoint pairs of sites commute, so the order of the gates in a layer does not matter, and layers of all sites that
act in the same way in every cell can be applied cell by cell.

## Main results

* `run_perm`: gates on disjoint pairs can be applied in any order.
* `run_congr_blocks`: gates that act inside blocks are determined by what they do in each block.
* `run_cellLayers`: `cellLayers D h r` acts as `r` repetitions of the hypercube layers on the `2^(3h)` slots of every cell.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuitSmall

open HubCircuit (PairChain act run Site Slot Cell cellPart pairs cubeSched blockOf)

/-- The two gates have no site in common. -/
def PairDisjoint {V : Type} (e e' : V × V) : Prop := e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2

theorem CellRun.act_act {V : Type} [DecidableEq V] (C : PairChain) {e e' : V × V} (hd : PairDisjoint e e')
    (f : (V → Bool) → ℝ) (x : V → Bool) :
    act C e (act C e' f) x = ∑ a, ∑ b, ∑ c, ∑ d, C.K (x e.1) (x e.2) a b * (C.K (x e'.1) (x e'.2) c d *
      f (Function.update (Function.update (Function.update (Function.update x e.1 a) e.2 b) e'.1 c) e'.2 d)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  change ∑ a, ∑ b, C.K (x e.1) (x e.2) a b * act C e' f (Function.update (Function.update x e.1 a) e.2 b) = _
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e1 : Function.update (Function.update x e.1 a) e.2 b e'.1 = x e'.1 := by
    rw [Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h1)]
  have e2 : Function.update (Function.update x e.1 a) e.2 b e'.2 = x e'.2 := by
    rw [Function.update_of_ne (Ne.symm h4), Function.update_of_ne (Ne.symm h2)]
  have e3 : act C e' f (Function.update (Function.update x e.1 a) e.2 b) = ∑ c, ∑ d, C.K (x e'.1) (x e'.2) c d *
      f (Function.update (Function.update (Function.update (Function.update x e.1 a) e.2 b) e'.1 c) e'.2 d) := by
    unfold HubCircuit.act
    rw [e1, e2]
  rw [e3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.mul_sum _ _ _

/-- Updates at two pairs of sites without a common site can be exchanged. -/
theorem CellRun.update_swap {V : Type} [DecidableEq V] {e e' : V × V} (hd : PairDisjoint e e') (x : V → Bool)
    (a b c d : Bool) :
    Function.update (Function.update (Function.update (Function.update x e'.1 c) e'.2 d) e.1 a) e.2 b =
      Function.update (Function.update (Function.update (Function.update x e.1 a) e.2 b) e'.1 c) e'.2 d := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  funext v
  simp only [Function.update_apply]
  by_cases v1 : v = e.1
  · have n1 : ¬ v = e'.1 := fun h0 => h1 (v1.symm.trans h0)
    have n2 : ¬ v = e'.2 := fun h0 => h2 (v1.symm.trans h0)
    simp [n1, n2]
  · by_cases v2 : v = e.2
    · have n1 : ¬ v = e'.1 := fun h0 => h3 (v2.symm.trans h0)
      have n2 : ¬ v = e'.2 := fun h0 => h4 (v2.symm.trans h0)
      simp [n1, n2]
    · simp [v1, v2]

theorem act_comm {V : Type} [DecidableEq V] (C : PairChain) {e e' : V × V} (h : PairDisjoint e e')
    (f : (V → Bool) → ℝ) : act C e (act C e' f) = act C e' (act C e f) := by
  have h' : PairDisjoint e' e := ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
  funext x
  rw [CellRun.act_act C h f x, CellRun.act_act C h' f x]
  simp only [CellRun.update_swap h x, Fintype.sum_bool]
  ring

theorem CellRun.run_eq_foldr {V : Type} [DecidableEq V] (C : PairChain) (L : List (V × V)) (f : (V → Bool) → ℝ) :
    run C L f = L.foldr (act C) f := by
  induction L with
  | nil => rfl
  | cons e L ih => exact congrArg (act C e) ih

theorem run_perm {V : Type} [DecidableEq V] (C : PairChain) {L L' : List (V × V)} (h : L.Perm L')
    (hd : ∀ e ∈ L, ∀ e' ∈ L, e ≠ e' → PairDisjoint e e') (f : (V → Bool) → ℝ) : run C L f = run C L' f := by
  rw [CellRun.run_eq_foldr C L f, CellRun.run_eq_foldr C L' f]
  refine h.foldr_eq' (fun x hx y hy z => ?_) f
  by_cases hxy : y = x
  · rw [hxy]
  · exact act_comm C (hd y hy x hx hxy) z

theorem CellRun.disjoint_map {V W : Type} {ι : W → V} (hι : Function.Injective ι) {S : List (W × W)}
    (hS : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → PairDisjoint e e') :
    ∀ e ∈ S.map (Prod.map ι ι), ∀ e' ∈ S.map (Prod.map ι ι), e ≠ e' → PairDisjoint e e' := by
  intro e he e' he' hne
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he'
  obtain ⟨h1, h2, h3, h4⟩ := hS g hg g' hg' fun h0 => hne (congrArg (Prod.map ι ι) h0)
  exact ⟨fun h0 => h1 (hι h0), fun h0 => h2 (hι h0), fun h0 => h3 (hι h0), fun h0 => h4 (hι h0)⟩

/-- The gates of a hypercube layer are disjoint. -/
theorem hcLayer_disjoint {d i : ℕ} (hi : i < d) :
    ∀ e ∈ pairs (hcLayer d i), ∀ e' ∈ pairs (hcLayer d i), e ≠ e' → PairDisjoint e e' := by
  intro e he e' he' hne
  have h1 := ((SiteMap.isLayer_pairs hi).2 e).1 he
  have h1' := ((SiteMap.isLayer_pairs hi).2 e').1 he'
  have b : e.1.val.testBit i = false := h1.1
  have b' : e'.1.val.testBit i = false := h1'.1
  have u : e.2 = Hypercube.flp d i e.1 := h1.2
  have u' : e'.2 = Hypercube.flp d i e'.1 := h1'.2
  have t : e.2.val.testBit i = true := by
    rw [u, Hypercube.flp_bit_self hi, b]
    rfl
  have t' : e'.2.val.testBit i = true := by
    rw [u', Hypercube.flp_bit_self hi, b']
    rfl
  refine ⟨fun h0 => hne (Prod.ext h0 ?_), fun h0 => ?_, fun h0 => ?_, fun h0 => hne (Prod.ext ?_ h0)⟩
  · rw [u, u', h0]
  · rw [h0, t'] at b
    exact Bool.false_ne_true b.symm
  · rw [← h0, t] at b'
    exact Bool.false_ne_true b'.symm
  · rw [← Hypercube.flp_flp hi e.1, ← Hypercube.flp_flp hi e'.1, ← u, ← u', h0]

theorem run_congr_blocks {B W : Type} [DecidableEq B] [DecidableEq W] [Fintype B] [Fintype W] (C : PairChain)
    {S S' : List ((B × W) × (B × W))} (hS : ∀ e ∈ S, e.1.1 = e.2.1) (hS' : ∀ e ∈ S', e.1.1 = e.2.1)
    (h : ∀ l, ∀ f : (W → Bool) → ℝ, run C (blockOf l S) f = run C (blockOf l S') f) (f : (B × W → Bool) → ℝ) :
    run C S f = run C S' f := by
  have hk : ∀ l, HubCircuit.ker C (blockOf l S) = HubCircuit.ker C (blockOf l S') := by
    intro l
    funext u v
    unfold HubCircuit.ker
    rw [h l]
  funext x
  rw [HubCircuit.run_blocks C S hS f x, HubCircuit.run_blocks C S' hS' f x]
  refine Finset.sum_congr rfl fun Y _ => ?_
  exact congrArg (fun r : ℝ => r * f fun v => Y v.1 v.2)
    (Finset.prod_congr rfl fun l _ => congrFun (congrFun (hk l) fun v => x (l, v)) (Y l))

variable {T m h D N a : ℕ}

/-! ## All layers -/

theorem CellRun.cubeLayers_append (D : ℕ) (L L' : List ℕ) :
    cubeLayers D (L ++ L') = cubeLayers D L ++ cubeLayers D L' := List.flatMap_append

/-- `r` repetitions of one layer per direction, as layers in a list of directions. -/
theorem CellRun.cubeSched_eq (d r : ℕ) : cubeSched d r = cubeLayers d (List.replicate r (List.range d)).flatten := by
  have h0 : (List.ofFn fun j : Fin d => ((1 : Equiv.Perm (Fin d)) j).val) = List.range d := by
    change (List.ofFn fun j : Fin d => j.val) = List.range d
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp
  have h1 : hcBlock d 1 = cubeLayers d (List.range d) :=
    (Hypercube.hcBlock_eq d 1).trans (congrArg (fun l : List ℕ => (l.map (hcLayer d)).flatten) h0)
  unfold HubCircuit.cubeSched
  rw [h1]
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, ih]
    exact (CellRun.cubeLayers_append d _ _).symm

/-- Layers in the last `3 h` directions act inside the cells. -/
theorem CellRun.block_cubeLayers (e : Fin (2 ^ D) ≃ Site T m N a)
    (hc : ∀ i, i < 3 * h → ∀ g ∈ img e (hcLayer D (D - 3 * h + i)), g.1.1 = g.2.1) (ds : List ℕ)
    (hds : ∀ i ∈ ds, i < 3 * h) :
    ∀ g ∈ img e (cubeLayers D (ds.map fun i => D - 3 * h + i)), g.1.1 = g.2.1 := by
  induction ds with
  | nil =>
    intro g hg
    have hg' : g ∈ ([] : List (Site T m N a × Site T m N a)) := hg
    exact absurd hg' List.not_mem_nil
  | cons i ds ih =>
    intro g hg
    rw [List.map_cons, SiteMap.cubeLayers_cons, img_append] at hg
    rcases List.mem_append.1 hg with h1 | h1
    · exact hc i (hds i List.mem_cons_self) g h1
    · exact ih (fun j hj => hds j (List.mem_cons_of_mem _ hj)) g h1

/-- What layers in the last `3 h` directions do in the cell `c`. -/
theorem CellRun.run_block_cubeLayers (e : Fin (2 ^ D) ≃ Site T m N a) (θ : Fin (2 ^ (3 * h)) ≃ Slot N a)
    (c : Cell T m) (hθ : ∀ i, i < 3 * h → (blockOf c (img e (hcLayer D (D - 3 * h + i)))).Perm
      ((pairs (hcLayer (3 * h) i)).map (Prod.map θ θ)))
    (C : PairChain) (f : (Slot N a → Bool) → ℝ) (ds : List ℕ) (hds : ∀ i ∈ ds, i < 3 * h) :
    run C (blockOf c (img e (cubeLayers D (ds.map fun i => D - 3 * h + i)))) f =
      run C ((pairs (cubeLayers (3 * h) ds)).map (Prod.map θ θ)) f := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    have hi := hds i List.mem_cons_self
    have ih' := ih fun j hj => hds j (List.mem_cons_of_mem _ hj)
    have h1 : img e (cubeLayers D ((i :: ds).map fun i => D - 3 * h + i)) =
        img e (hcLayer D (D - 3 * h + i)) ++ img e (cubeLayers D (ds.map fun i => D - 3 * h + i)) := by
      rw [List.map_cons, SiteMap.cubeLayers_cons, img_append]
    have h2 : (pairs (cubeLayers (3 * h) (i :: ds))).map (Prod.map θ θ) =
        (pairs (hcLayer (3 * h) i)).map (Prod.map θ θ) ++
          (pairs (cubeLayers (3 * h) ds)).map (Prod.map θ θ) := by
      rw [SiteMap.cubeLayers_cons]
      unfold HubCircuit.pairs
      rw [List.map_append, List.map_append]
    rw [h1, h2, HubCircuit.blockOf_append, HubCircuit.run_append, HubCircuit.run_append, ih']
    exact (run_perm C (hθ i hi).symm (CellRun.disjoint_map θ.injective (hcLayer_disjoint hi)) _).symm

/-- **The layers inside the cells.** -/
theorem run_cellLayers (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hD : T + m + 3 * h = D)
    (hN : N + a = 2 ^ (3 * h)) :
    ∃ θ : Fin (2 ^ (3 * h)) ≃ Slot N a, ∀ (C : PairChain) (r : ℕ) (f : (Site T m N a → Bool) → ℝ),
      run C (img e (cellLayers D h r)) f = run C (cellPart ((pairs (cubeSched (3 * h) r)).map (Prod.map θ θ))) f := by
  obtain ⟨θ, hθ⟩ := img_cellLayer e he hD hN
  refine ⟨θ, fun C r f => ?_⟩
  have hds : ∀ i ∈ (List.replicate r (List.range (3 * h))).flatten, i < 3 * h := by
    intro i hi
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.1 hi
    rw [List.eq_of_mem_replicate hl] at hil
    exact List.mem_range.1 hil
  have h1 : cellLayers D h r =
      cubeLayers D ((List.replicate r (List.range (3 * h))).flatten.map fun i => D - 3 * h + i) := by
    unfold cellLayers
    rw [List.map_flatten, List.map_replicate]
  rw [h1, CellRun.cubeSched_eq]
  refine run_congr_blocks C (CellRun.block_cubeLayers e (fun i hi => (hθ i hi).1) _ hds)
    (HubCircuit.cellPart_block _) (fun c f' => ?_) f
  rw [HubCircuit.blockOf_cellPart]
  exact CellRun.run_block_cubeLayers e θ c (fun i hi => (hθ i hi).2 c) C f' _ hds

end HubCircuitSmall

end StrongDesign

end
