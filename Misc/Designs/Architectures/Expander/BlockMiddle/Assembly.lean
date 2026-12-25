import Misc.Designs.StrongKDesign.BlockMiddle.Middle
import Designs.KCopies.HilbertSchmidt.BlockSweeps
import Designs.KCopies.Averages.DisjointGates
import Designs.KCopies.Step3RegionsToAll.GlueFamilies
import Misc.Designs.Architectures.Expander.ExpanderLogStatement
import Misc.Designs.StrongKDesign.NoOS
import Misc.Designs.StrongKDesign.ArbProof
import Misc.Designs.StrongKDesign.BlockMiddle.GlueChain
import Misc.Designs.StrongKDesign.Interval
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.LadderStatement

/-!
# Block middles as matching layers, and the assembly of seeds and middles

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`. The block middle theorem (`blockMiddle_tvLe`) runs the block circuits
of one tile-tree layer one after the other. Physically the blocks of one layer act in parallel: block `i` has round
list `R i` (its colour layers, repeated `s` times), and physical layer `j` runs round `j` of every block
(`physLayers`). Blocks of one layer are disjoint, so a physical layer is a matching layer of `G`, and the physical
schedule has the same channel as the sequential one (`chanList_parallel`); the same holds for the reversed schedule,
which is the physical schedule of the reversed rounds (`physLayers_flatten_reverse`).

If the system is smaller than a tile, the middle is one block, all of `Fin n`, running its sweeps; its circuit is
`δ`-close to the global twirl, and the global twirl absorbs the seed (`singleMiddle`).

Seeds and middles are assembled into the interval layout `S, M, S, M, …, S` (`k − 1` seeds, `k − 2` middles) and
`interval_ladder_noOS` gives the strong `k`-error (`ladder_layers`).

## Main definitions

* `physLayers I R s`: physical layer `j < s` runs round `j` of every block `i ∈ I`.
* `padLayers c lay`: `lay` padded with empty layers to length `c`.

## Main results

* `tileMiddle`: a tile tree with tiles of at least `ℓ` sites and block circuits made of `s` repetitions of `c`
  matching layers gives `2 s c` matching layers that are a `θ`-approximate forward `k`-design after any seed with
  `m ≤ bmV n k θ`, and whose inverse law before such a seed is one too.
* `singleMiddle`: the same with one block of all sites and `s c` layers.
* `ladder_layers`: `k − 1` copies of a seed and `k − 2` copies of a middle give strong `k`-error `≤ ε`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## List lemmas -/

theorem flatten_flatten_replicate {β : Type*} (s : ℕ) (L : List (List β)) :
    (List.replicate s L).flatten.flatten = (List.replicate s L.flatten).flatten := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [List.replicate_succ, List.flatten_cons, List.flatten_append, ih]

theorem reverse_flatten_replicate {β : Type*} (s : ℕ) (T : List β) :
    (List.replicate s T).flatten.reverse = (List.replicate s T.reverse).flatten := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.replicate_succ', List.flatten_append, List.reverse_append, ih, List.replicate_succ]
    simp

theorem length_flatten_replicate {β : Type*} (s : ℕ) (L : List (List β)) :
    (List.replicate s L).flatten.length = s * L.length := by
  induction s with
  | zero => simp
  | succ s ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; ring

theorem getD_mem_or {β : Type*} (l : List (List β)) (j : ℕ) : l.getD j [] ∈ l ∨ l.getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[j]? with
  | none => right; rfl
  | some x => left; exact List.mem_of_getElem? h

/-- `lay` padded with empty layers to length `c`. -/
def padLayers (c : ℕ) (lay : List (List (Edge n))) : List (List (Edge n)) :=
  lay ++ List.replicate (c - lay.length) []

theorem length_padLayers {c : ℕ} {lay : List (List (Edge n))} (h : lay.length ≤ c) :
    (padLayers c lay).length = c := by
  simp [padLayers]; omega

theorem flatten_padLayers (c : ℕ) (lay : List (List (Edge n))) : (padLayers c lay).flatten = lay.flatten := by
  simp [padLayers]

theorem mem_padLayers {c : ℕ} {lay : List (List (Edge n))} {L : List (Edge n)} (h : L ∈ padLayers c lay) :
    L ∈ lay ∨ L = [] := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (List.eq_of_mem_replicate h)

/-! ## Matching layers -/

theorem isMatchingLayer_nil (G : SimpleGraph (Fin n)) : IsMatchingLayer G [] := ⟨by simp, by simp⟩

theorem isMatchingLayer_flatMap {ι : Type*} (G : SimpleGraph (Fin n)) (I : List ι) (B : ι → Finset (Fin n))
    (hB : I.Pairwise fun i i' => Disjoint (B i) (B i')) (f : ι → List (Edge n))
    (hf : ∀ i ∈ I, IsMatchingLayer G (f i)) (hin : ∀ i ∈ I, ∀ e ∈ f i, e.1.1 ∈ B i ∧ e.1.2 ∈ B i) :
    IsMatchingLayer G (I.flatMap f) := by
  refine ⟨fun e he => ?_, List.pairwise_flatMap.2 ⟨fun i hi => (hf i hi).2, ?_⟩⟩
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    exact (hf i hi).1 e he
  · refine List.Pairwise.imp_of_mem (fun {i i'} hi hi' hd e he f' hf' => ?_) hB
    obtain ⟨h1, h2⟩ := hin i hi e he
    obtain ⟨h3, h4⟩ := hin i' hi' f' hf'
    have hd' := Finset.disjoint_left.1 hd
    unfold Touches
    rintro (h | h | h | h)
    · rw [h] at h1; exact hd' h1 h3
    · rw [h] at h1; exact hd' h1 h4
    · rw [h] at h2; exact hd' h2 h3
    · rw [h] at h2; exact hd' h2 h4

/-! ## Physical layers -/

/-- Physical layer `j < s` runs round `j` of every block `i ∈ I`. -/
def physLayers {ι : Type*} (I : List ι) (R : ι → List (List (Edge n))) (s : ℕ) : List (List (Edge n)) :=
  (List.range s).map fun j => I.flatMap fun i => (R i).getD j []

theorem length_physLayers {ι : Type*} (I : List ι) (R : ι → List (List (Edge n))) (s : ℕ) :
    (physLayers I R s).length = s := by
  simp [physLayers]

theorem chanList_physLayers (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {ι : Type*} (I : List ι)
    (hI : I.Nodup) (R : ι → List (List (Edge n))) (s : ℕ) (hlen : ∀ i ∈ I, (R i).length = s)
    (hdisj : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → ∀ e ∈ (R i).flatten, ∀ f ∈ (R i').flatten, ¬ Touches e f) :
    chanList (q := q) p p' α (physLayers I R s).flatten = chanList (q := q) p p' α (I.flatMap fun i => (R i).flatten) :=
  chanList_parallel p p' α I hI R s hlen hdisj

/-- The reversed physical schedule is the physical schedule of the reversed rounds. -/
theorem physLayers_flatten_reverse {ι : Type*} (I : List ι) (R : ι → List (List (Edge n))) (s : ℕ)
    (hlen : ∀ i ∈ I, (R i).length = s) :
    (physLayers I R s).flatten.reverse =
      (physLayers I.reverse (fun i => ((R i).map List.reverse).reverse) s).flatten := by
  rw [List.reverse_flatten]
  congr 1
  apply List.ext_getElem
  · simp [physLayers]
  · intro j h1 h2
    have hj : j < s := by simpa [physLayers] using h2
    simp only [physLayers, List.getElem_reverse, List.getElem_map, List.length_map, List.length_range,
      List.getElem_range, List.reverse_flatMap]
    refine List.flatMap_congr fun i hi => ?_
    have hi' : i ∈ I := List.mem_reverse.1 hi
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
    rw [List.getElem?_reverse (by simpa [hlen i hi'] using hj), List.length_map, List.getElem?_map, hlen i hi']
    cases h : (R i)[s - 1 - j]? <;> simp

/-! ## Total variation of channels gives the forward and inverse laws -/

theorem aFwdLe_of_chanTv {θ : ℝ} {a : ℕ} (W : Fin a → Edge n) (m : List (Edge n))
    (h : ∀ p p', p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet (PReg n q p p' × α) →
      TvLe (chanList p p' α (List.ofFn W ++ m) ρ) (haarCE p p' α ρ) θ) :
    AFwdLe (lawAvg (q := q) (cat W m.get)) k θ := by
  intro p p' hpk
  refine parErrLe_of_tvLe _ p p' fun α _ _ ρ hρ => ?_
  rw [List.ofFn_fin_append, List.ofFn_get]
  exact h p p' hpk α ρ hρ

theorem aFwdLe_inv_of_chanTv {θ : ℝ} {a : ℕ} (m : List (Edge n)) (W : Fin a → Edge n)
    (h : ∀ p p', p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet (PReg n q p p' × α) →
      TvLe (chanList p p' α (List.ofFn (rev W) ++ m.reverse) ρ) (haarCE p p' α ρ) θ) :
    AFwdLe (lawInvAvg (q := q) (cat m.get W)) k θ := by
  intro p p' hpk
  refine parErrLe_inv_of_tvLe _ p p' fun α _ _ ρ hρ => ?_
  rw [List.ofFn_fin_append, List.ofFn_get, List.reverse_append, ← ofFn_comp_rev' W]
  exact h p p' hpk α ρ hρ

theorem chanList_congr3 (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {w a a' b b' : List (Edge n)}
    (ha : chanList (q := q) p p' α a = chanList p p' α a') (hb : chanList (q := q) p p' α b = chanList p p' α b') :
    chanList (q := q) p p' α (w ++ (a ++ b)) = chanList p p' α (w ++ (a' ++ b')) := by
  refine LinearMap.ext fun X => ?_
  rw [chanList_append p p' α w, chanList_append p p' α w, chanList_append p p' α a, chanList_append p p' α a', ha,
    hb]

theorem LocalApprox.mono {B : Finset (Fin n)} {l : List (Edge n)} {δ δ' : ℝ} (h : LocalApprox q k B l δ)
    (hδ : δ ≤ δ') : LocalApprox q k B l δ' :=
  fun p p' hpk α _ _ ρ hρ => (h p p' hpk α ρ hρ).mono hδ

/-! ## The middle of a tile tree -/

/-- **Block middle as matching layers.** -/
theorem tileMiddle (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (G : SimpleGraph (Fin n)) (C : TileTree n) (ℓ : ℕ) (hℓ : ∀ i, ℓ ≤ (C.tile i).card)
    (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ) (c s : ℕ) (lay : Fin C.t → List (List (Edge n)))
    (hlen : ∀ i, (lay i).length = c) (hmatch : ∀ i, ∀ L ∈ lay i, IsMatchingLayer G L)
    (hin : ∀ i, ∀ e ∈ (lay i).flatten, e.1.1 ∈ C.block i ∧ e.1.2 ∈ C.block i)
    (hloc : ∀ i, LocalApprox q k (C.block i) (List.replicate s (lay i).flatten).flatten (θ / (4 * (k + 1) * n)))
    (hloc' : ∀ i, LocalApprox q k (C.block i) (List.replicate s (lay i).flatten.reverse).flatten
      (θ / (4 * (k + 1) * n))) :
    ∃ M : List (List (Edge n)), M.length ≤ 2 * (s * c) ∧ (∀ L ∈ M, IsMatchingLayer G L) ∧
      (∀ {a : ℕ} (W : Fin a → Edge n), MErrLe (q := q) W (bmV n k θ) →
        AFwdLe (lawAvg (q := q) (cat W M.flatten.get)) k θ) ∧
      (∀ {a : ℕ} (W : Fin a → Edge n), MErrLe (q := q) W (bmV n k θ) →
        AFwdLe (lawInvAvg (q := q) (cat M.flatten.get W)) k θ) := by
  set R : Fin C.t → List (List (Edge n)) := fun i => (List.replicate s (lay i)).flatten with hR
  set circ : Fin C.t → List (Edge n) := fun i => (List.replicate s (lay i).flatten).flatten with hcirc
  have hRlen : ∀ i, (R i).length = s * c := fun i => by rw [hR]; simp only [length_flatten_replicate, hlen]
  have hRflat : ∀ i, (R i).flatten = circ i := fun i => flatten_flatten_replicate s (lay i)
  have hRmem : ∀ i, ∀ L ∈ R i, L ∈ lay i := fun i L hL => by
    obtain ⟨L', hL', hL⟩ := List.mem_flatten.1 hL
    rw [List.eq_of_mem_replicate hL'] at hL
    exact hL
  have hcircin : ∀ i, ∀ e ∈ circ i, e.1.1 ∈ C.block i ∧ e.1.2 ∈ C.block i := fun i e he => by
    obtain ⟨L', hL', he⟩ := List.mem_flatten.1 he
    rw [List.eq_of_mem_replicate hL'] at he
    exact hin i e he
  set I : Bool → List (Fin C.t) := fun b => (List.finRange C.t).filter fun i => C.layer i = b with hI
  have hInd : ∀ b, (I b).Nodup := fun b => (List.nodup_finRange _).filter _
  have hIdisj : ∀ b, (I b).Pairwise fun i i' => Disjoint (C.block i) (C.block i') := fun b =>
    (hInd b).imp_of_mem fun {i i'} hi hi' hne => by
      have h1 := (List.mem_filter.1 hi).2
      have h2 := (List.mem_filter.1 hi').2
      simp only [decide_eq_true_eq] at h1 h2
      exact C.disjoint_block_of_layer hne (h1.trans h2.symm)
  have hcross : ∀ b, ∀ i ∈ I b, ∀ i' ∈ I b, i ≠ i' → ∀ e ∈ circ i, ∀ f ∈ circ i', ¬ Touches e f := by
    intro b i hi i' hi' hne e he f hf
    have h1 := (List.mem_filter.1 hi).2
    have h2 := (List.mem_filter.1 hi').2
    simp only [decide_eq_true_eq] at h1 h2
    have hd := Finset.disjoint_left.1 (C.disjoint_block_of_layer hne (h1.trans h2.symm))
    obtain ⟨a1, a2⟩ := hcircin i e he
    obtain ⟨a3, a4⟩ := hcircin i' f hf
    unfold Touches
    rintro (h | h | h | h)
    · rw [h] at a1; exact hd a1 a3
    · rw [h] at a1; exact hd a1 a4
    · rw [h] at a2; exact hd a2 a3
    · rw [h] at a2; exact hd a2 a4
  have hcross' : ∀ b, ∀ i ∈ I b, ∀ i' ∈ I b, i ≠ i' → ∀ e ∈ (R i).flatten, ∀ f ∈ (R i').flatten, ¬ Touches e f := by
    intro b i hi i' hi' hne e he f hf
    rw [hRflat] at he hf
    exact hcross b i hi i' hi' hne e he f hf
  set R' : Fin C.t → List (List (Edge n)) := fun i => ((R i).map List.reverse).reverse with hR'
  have hR'len : ∀ i, (R' i).length = s * c := fun i => by rw [hR']; simp [hRlen i]
  have hR'flat : ∀ i, (R' i).flatten = (List.replicate s (lay i).flatten.reverse).flatten := fun i => by
    show ((R i).map List.reverse).reverse.flatten = _
    rw [← List.reverse_flatten, hRflat, hcirc]
    exact reverse_flatten_replicate s _
  have hcrossR' : ∀ b, ∀ i ∈ (I b).reverse, ∀ i' ∈ (I b).reverse, i ≠ i' →
      ∀ e ∈ (R' i).flatten, ∀ f ∈ (R' i').flatten, ¬ Touches e f := by
    intro b i hi i' hi' hne e he f hf
    rw [hR'flat, ← reverse_flatten_replicate, List.mem_reverse] at he hf
    exact hcross b i (List.mem_reverse.1 hi) i' (List.mem_reverse.1 hi') hne e he f hf
  let b : Bool := false
  refine ⟨physLayers (I b) R (s * c) ++ physLayers (I (!b)) R (s * c), ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, length_physLayers, length_physLayers]; omega
  · intro L hL
    have key : ∀ b', L ∈ physLayers (I b') R (s * c) → IsMatchingLayer G L := by
      intro b' hL'
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hL'
      refine isMatchingLayer_flatMap G (I b') C.block (hIdisj b') _ (fun i _ => ?_) (fun i _ e he => ?_)
      · rcases getD_mem_or (R i) j with h | h
        · exact hmatch i _ (hRmem i _ h)
        · rw [h]; exact isMatchingLayer_nil G
      · rcases getD_mem_or (R i) j with h | h
        · exact hin i e (List.mem_flatten.2 ⟨_, hRmem i _ h, he⟩)
        · rw [h] at he; simp at he
    rcases List.mem_append.1 hL with h | h
    · exact key _ h
    · exact key _ h
  · intro a W hW
    refine aFwdLe_of_chanTv W _ fun p p' hpk α _ _ ρ hρ => ?_
    rw [List.flatten_append, chanList_congr3 p p' α
      (chanList_physLayers p p' α (I b) (hInd b) R _ (fun i _ => hRlen i) (hcross' b))
      (chanList_physLayers p p' α (I (!b)) (hInd (!b)) R _ (fun i _ => hRlen i) (hcross' (!b)))]
    simp only [hRflat]
    rw [← List.flatMap_append]
    exact blockMiddle_tvLe hq hk hn hθ hθ2 C ℓ hℓ hqℓ circ hloc b (I b) (I (!b)) (List.Perm.refl _)
      (List.Perm.refl _) W hW hpk α hρ
  · intro a W hW
    refine aFwdLe_inv_of_chanTv _ W fun p p' hpk α _ _ ρ hρ => ?_
    rw [List.flatten_append, List.reverse_append, physLayers_flatten_reverse _ _ _ (fun i _ => hRlen i),
      physLayers_flatten_reverse _ _ _ (fun i _ => hRlen i), chanList_congr3 p p' α
      (chanList_physLayers p p' α (I (!b)).reverse (List.nodup_reverse.2 (hInd (!b))) R' _ (fun i _ => hR'len i)
        (hcrossR' (!b)))
      (chanList_physLayers p p' α (I b).reverse (List.nodup_reverse.2 (hInd b)) R' _ (fun i _ => hR'len i)
        (hcrossR' b))]
    simp only [hR'flat]
    rw [← List.flatMap_append]
    have h₂ : (I b).reverse.Perm ((List.finRange C.t).filter fun i => C.layer i = !!b) := by
      rw [Bool.not_not]; exact List.reverse_perm _
    exact blockMiddle_tvLe hq hk hn hθ hθ2 C ℓ hℓ hqℓ (fun i => (List.replicate s (lay i).flatten.reverse).flatten)
      hloc' (!b) (I (!b)).reverse (I b).reverse (List.reverse_perm _) h₂ (rev W) (mErrLe_rev hW) hpk α hρ

/-! ## One block of all sites -/

/-- **Middle of one block.** If the system is one block, `s` repetitions of a sweep of all sites are `δ`-close to
the global twirl, and the global twirl absorbs the seed. -/
theorem singleMiddle (G : SimpleGraph (Fin n)) {θ δ : ℝ} (hδ : δ ≤ θ) (c s : ℕ) (lay : List (List (Edge n)))
    (hlen : lay.length = c) (hmatch : ∀ L ∈ lay, IsMatchingLayer G L)
    (hloc : LocalApprox q k Finset.univ (List.replicate s lay.flatten).flatten δ)
    (hloc' : LocalApprox q k Finset.univ (List.replicate s lay.flatten.reverse).flatten δ) :
    ∃ M : List (List (Edge n)), M.length ≤ 2 * (s * c) ∧ (∀ L ∈ M, IsMatchingLayer G L) ∧
      (∀ {a : ℕ} (W : Fin a → Edge n), MErrLe (q := q) W (bmV n k θ) →
        AFwdLe (lawAvg (q := q) (cat W M.flatten.get)) k θ) ∧
      (∀ {a : ℕ} (W : Fin a → Edge n), MErrLe (q := q) W (bmV n k θ) →
        AFwdLe (lawInvAvg (q := q) (cat M.flatten.get W)) k θ) := by
  have key : ∀ (l : List (Edge n)), LocalApprox q k Finset.univ l δ → ∀ (w : List (Edge n)) (p p' : ℕ),
      p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet (PReg n q p p' × α) →
      TvLe (chanList p p' α (w ++ l) ρ) (haarCE p p' α ρ) θ := by
    intro l hl w p p' hpk α _ _ ρ hρ
    have h := hl p p' hpk α (chanList p p' α w ρ) (mem_stateSet_chanList p p' α w hρ)
    rw [← haarCE_eq_regionCE_univ, haarCE_chanList] at h
    rw [chanList_append]
    exact h.mono hδ
  refine ⟨(List.replicate s lay).flatten, ?_, ?_, ?_, ?_⟩
  · rw [length_flatten_replicate, hlen]; omega
  · intro L hL
    obtain ⟨L', hL', hL⟩ := List.mem_flatten.1 hL
    rw [List.eq_of_mem_replicate hL'] at hL
    exact hmatch L hL
  · intro a W _
    refine aFwdLe_of_chanTv W _ fun p p' hpk α _ _ ρ hρ => ?_
    rw [flatten_flatten_replicate]
    exact key _ hloc _ p p' hpk α ρ hρ
  · intro a W _
    refine aFwdLe_inv_of_chanTv _ W fun p p' hpk α _ _ ρ hρ => ?_
    rw [flatten_flatten_replicate, reverse_flatten_replicate]
    exact key _ hloc' _ p p' hpk α ρ hρ

/-! ## Assembly of seeds and middles -/

theorem ofFn_run_alt (a b : List (Edge n)) (m : ℕ) :
    List.ofFn (run (fun i => listSeg (if i % 2 = 0 then a else b)) 0 (2 * m + 1)).2 =
      a ++ (List.replicate m (b ++ a)).flatten := by
  induction m with
  | zero => simp [run, Seg.nil, ofFn_seg_cat, ofFn_listSeg]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by ring, run, run, ofFn_seg_cat, ofFn_seg_cat, ih,
      ofFn_listSeg, ofFn_listSeg]
    have h1 : (0 + (2 * m + 1)) % 2 = 1 := by omega
    have h2 : (0 + (2 * m + 1 + 1)) % 2 = 0 := by omega
    simp only [h1, h2, one_ne_zero, ↓reduceIte, List.replicate_succ', List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]

theorem flatten_replicate_append {β : Type*} (m : ℕ) (A B : List (List β)) :
    (List.replicate m (A ++ B)).flatten.flatten = (List.replicate m (A.flatten ++ B.flatten)).flatten := by
  rw [flatten_flatten_replicate, List.flatten_append]

/-- **Assembly.** `k − 1` copies of a seed `S` and `k − 2` copies of a middle `M`, alternating. -/
theorem ladder_layers (G : SimpleGraph (Fin n)) (hk : 3 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (S M : List (List (Edge n))) (hS : ∀ L ∈ S, IsMatchingLayer G L) (hM : ∀ L ∈ M, IsMatchingLayer G L)
    (hS2 : SErrLe (lawAvg (q := q) S.flatten.get) 2 (kEpsTwo 136 ε k))
    (hfwd : AFwdLe (lawAvg (q := q) (cat S.flatten.get M.flatten.get)) k (kTheta 136 ε k))
    (hinv : AFwdLe (lawInvAvg (q := q) (cat M.flatten.get S.flatten.get)) k (kTheta 136 ε k))
    {sd md : ℕ} (hSd : S.length ≤ sd) (hMd : M.length ≤ md) :
    ∃ layers : List (List (Edge n)), (∀ l ∈ layers, IsMatchingLayer G l) ∧
      layers.length ≤ (k - 1) * sd + (k - 2) * md ∧ SErrLe (lawAvg (q := q) (layers.flatten).get) k ε := by
  have hκ0 : (136 : ℝ) ≠ 0 := by norm_num
  rw [kEpsTwo_eq hκ0] at hS2
  rw [kTheta_eq hκ0] at hfwd hinv
  set B : ℕ → Seg n := fun i => listSeg (if i % 2 = 0 then S.flatten else M.flatten) with hB
  have e0 : ∀ i, B (2 * i) = listSeg S.flatten := fun i => by simp [hB]
  have e1 : ∀ i, B (2 * i + 1) = listSeg M.flatten := fun i => by simp [hB, Nat.add_mod]
  have e2 : ∀ i, B (2 * i + 2) = listSeg S.flatten := fun i => by
    rw [show 2 * i + 2 = 2 * (i + 1) by ring]; exact e0 _
  have h := interval_ladder_noOS (q := q) (by omega : 2 ≤ k) (le_refl (136 : ℝ)) hε0.le hε1 B
    (fun i _ => by rw [e0]; exact hS2) (fun i _ => by rw [e0, e1]; exact hfwd)
    (fun i _ => by rw [e1, e2]; exact hinv)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show 2 * (m + 2) - 3 = 2 * m + 1 by omega] at h
  refine ⟨S ++ (List.replicate m (M ++ S)).flatten, ?_, ?_, ?_⟩
  · intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact hS l hl
    · obtain ⟨L', hL', hl⟩ := List.mem_flatten.1 hl
      rw [List.eq_of_mem_replicate hL'] at hl
      rcases List.mem_append.1 hl with hl | hl
      · exact hM l hl
      · exact hS l hl
  · rw [List.length_append, length_flatten_replicate, List.length_append,
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    nlinarith [Nat.mul_le_mul_left m hSd, Nat.mul_le_mul_left m hMd]
  · have hseg : (⟨_, (S ++ (List.replicate m (M ++ S)).flatten).flatten.get⟩ : Seg n) = run B 0 (2 * m + 1) := by
      rw [seg_eq_iff, List.ofFn_get, hB, ofFn_run_alt, List.flatten_append, flatten_replicate_append]
    show SErrLe (lawAvg (q := q) (⟨_, (S ++ (List.replicate m (M ++ S)).flatten).flatten.get⟩ : Seg n).2) (m + 2) ε
    rw [hseg]
    exact h

end StrongKDesign
