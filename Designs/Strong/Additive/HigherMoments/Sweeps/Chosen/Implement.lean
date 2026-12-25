import RqcLean.Graph.TreeBlockCover
import Designs.Strong.Additive.HigherMoments.Sweeps.Chosen.GlueBlocks
import Designs.KCopies.HilbertSchmidt.BlockSweeps
import Designs.KCopies.Averages.DisjointGates
import Designs.KCopies.Averages.TotalVariation
import Designs.Weak.Relative.HigherMoments.Sweeps.SweepContraction
import Designs.Model.TwoQueries.LightConeStatement

/-!
# The blocks by gates: a schedule of depth `C (k ℓ + log (1/δ))`

For the blocks of `RqcLean/Graph/TreeBlockCover.lean` on a connected graph of bounded degree, one repeats in every block
`s` sweeps of the block's edges; blocks of one colour run in parallel, colours one after another. With
`s ≥ C (k ℓ + log (1/δ))` this schedule is within `(number of blocks) · δ` of the composition of the exact mixed block
twirls `regionCE`, in total variation on states, in every sector `p + p' ≤ k` and for every reference. The schedule has
at most `C (k ℓ + log (1/δ))` layers of disjoint gates on edges of `G`.

## Main results

* `chanTvLe_blocks`: errors of consecutive block approximations add;
* **`exists_blockSchedule`**: the schedule, with the temporal order of the blocks and the `BlockChain` of that order.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign

variable {n q : ℕ}

/-! ## Gates of a set of edges -/

/-- One gate for every non-diagonal pair in `S`. -/
def gatesOf (S : Finset (Sym2 (Fin n))) : List (Edge n) :=
  S.toList.filterMap fun z => if h : z.out.1 ≠ z.out.2 then some ⟨z.out, h⟩ else none

theorem edgeSym_out (z : Sym2 (Fin n)) : s(z.out.1, z.out.2) = z := z.out_eq

theorem mem_of_mem_gatesOf {S : Finset (Sym2 (Fin n))} {e : Edge n} (h : e ∈ gatesOf S) : edgeSym e ∈ S := by
  obtain ⟨z, hz, he⟩ := List.mem_filterMap.1 h
  split_ifs at he with hne
  obtain rfl := Option.some.inj he
  rw [Finset.mem_toList] at hz
  have : edgeSym (⟨z.out, hne⟩ : Edge n) = z := edgeSym_out z
  rwa [this]

theorem exists_mem_gatesOf {S : Finset (Sym2 (Fin n))} {z : Sym2 (Fin n)} (hz : z ∈ S) (hd : ¬ z.IsDiag) :
    ∃ e ∈ gatesOf S, edgeSym e = z := by
  have hne : z.out.1 ≠ z.out.2 := fun h => hd (by rw [← edgeSym_out z]; exact h)
  refine ⟨⟨z.out, hne⟩, List.mem_filterMap.2 ⟨z, Finset.mem_toList.2 hz, ?_⟩, edgeSym_out z⟩
  rw [dite_eq_left hne]

theorem nodup_edgeSym_gatesOf (S : Finset (Sym2 (Fin n))) : ((gatesOf S).map edgeSym).Nodup := by
  refine S.nodup_toList.sublist ?_
  unfold gatesOf
  induction S.toList with
  | nil => simp
  | cons z l ih =>
    by_cases h : z.out.1 ≠ z.out.2
    · rw [List.filterMap_cons_some (b := ⟨z.out, h⟩) (dite_eq_left h), List.map_cons]
      have : edgeSym (⟨z.out, h⟩ : Edge n) = z := edgeSym_out z
      rw [this]
      exact ih.cons_cons z
    · rw [List.filterMap_cons_none (dite_eq_right h)]
      exact ih.cons z

/-- A list of gates on edges of `G` with distinct edges has at most `Δ` gates on every site. -/
theorem siteLe_of_nodup {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    {B : List (Edge n)} (h1 : ∀ e ∈ B, G.Adj e.1.1 e.1.2) (h2 : (B.map edgeSym).Nodup) :
    IntervalProj.SiteLe Δ B := by
  intro y
  refine le_trans ?_ (hΔ y)
  rw [List.countP_eq_length_filter, ← SimpleGraph.card_incidenceFinset_eq_degree,
    ← List.length_map (f := edgeSym)]
  have hnd : ((B.filter (OnSite y)).map edgeSym).Nodup := h2.sublist (List.filter_sublist.map _)
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun z hz => ?_
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, OnSite, decide_eq_true_eq] at hz
  obtain ⟨e, ⟨he, hy⟩, rfl⟩ := hz
  rw [SimpleGraph.mem_incidenceFinset]
  refine ⟨h1 e he, ?_⟩
  unfold edgeSym
  rw [Sym2.mem_iff]
  tauto

/-! ## Errors along consecutive blocks -/

section Compose

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- A conditional expectation does not increase the total variation distance. -/
theorem tvLe_condExp {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : Rqc.IsCondExp E) {X Y : Matrix ι ι ℂ} {δ : ℝ} (h : TvLe X Y δ) : TvLe (E X) (E Y) δ := by
  intro Ω _ M hM hsum
  have h' := h Ω (fun o => E (M o)) (fun o => hE.posSemidef _ (hM o))
    (by rw [← map_sum, hsum, hE.map_one])
  simpa only [hE.trace_mul] using h'

theorem chanList_mem_stateSet (l : List (Edge n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    chanList p p' α l ρ ∈ Rqc.stateSet (PReg n q p p' × α) :=
  ⟨posSemidef_chanList p p' α l hρ.1, by rw [trace_chanList]; exact hρ.2⟩

/-- **Errors of consecutive block approximations add.** -/
theorem chanTvLe_blocks (δ : ℝ) : ∀ {m : ℕ} (T : Fin m → List (Edge n)) (B : Fin m → Finset (Fin n)),
    (∀ j, ChanTvLe (chanList (q := q) p p' α (T j)) (regionCE (q := q) p p' α (B j)) δ) →
    ∀ ρ ∈ Rqc.stateSet (PReg n q p p' × α),
      TvLe (chanList p p' α (List.ofFn T).flatten ρ) (seqComp (fun j => regionCE p p' α (B j)) ρ) (m * δ) ∧
        seqComp (fun j => regionCE p p' α (B j)) ρ ∈ Rqc.stateSet (PReg n q p p' × α) := by
  intro m
  induction m with
  | zero =>
    intro T B _ ρ hρ
    refine ⟨?_, hρ⟩
    simpa using tvLe_self ρ
  | succ m ih =>
    intro T B h ρ hρ
    obtain ⟨h1, h2⟩ := ih (fun j => T j.castSucc) (fun j => B j.castSucc) (fun j => h j.castSucc) ρ hρ
    have hE := isCondExp_regionCE (q := q) p p' α (B (Fin.last m))
    rw [seqComp_succ, List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      chanList_append]
    refine ⟨?_, hE.posSemidef _ h2.1, by rw [LinearMap.comp_apply, hE.trace]; exact h2.2⟩
    have h3 := h (Fin.last m) _ (chanList_mem_stateSet p p' α (List.ofFn fun j => T j.castSucc).flatten hρ)
    refine (h3.trans (tvLe_condExp hE h1)).mono (le_of_eq ?_)
    push_cast
    ring

theorem chanList_flatMap_congr {β : Type*} (f g : β → List (Edge n)) : ∀ l : List β,
    (∀ c ∈ l, chanList (q := q) p p' α (f c) = chanList (q := q) p p' α (g c)) →
    chanList (q := q) p p' α (l.flatMap f) = chanList (q := q) p p' α (l.flatMap g)
  | [], _ => rfl
  | c :: l, h => by
    refine LinearMap.ext fun X => ?_
    rw [List.flatMap_cons, List.flatMap_cons, chanList_append, chanList_append, h c List.mem_cons_self,
      chanList_flatMap_congr f g l fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

end Compose

/-! ## Lists -/

theorem flatMap_flatten_replicate {β γ : Type*} (l : List β) (f : β → List γ) (s : ℕ) :
    (List.replicate s l).flatten.flatMap f = (List.replicate s (l.flatMap f)).flatten := by
  induction s with
  | zero => simp
  | succ s ih => simp [List.replicate_succ, ih]

/-- Running the layers of pairwise non-touching blocks in parallel has the channel of running the blocks one after
another. -/
theorem chanList_layers (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {ι κ : Type*} (I : List ι)
    (hI : I.Nodup) (Rc : List κ) (lay : ι → κ → List (Edge n))
    (hdisj : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → ∀ c c', ∀ e ∈ lay i c, ∀ f ∈ lay i' c', ¬ Touches e f) :
    chanList (q := q) p p' α (Rc.map fun c => I.flatMap fun i => lay i c).flatten =
      chanList (q := q) p p' α (I.flatMap fun i => Rc.flatMap (lay i)) := by
  have h := chanList_parallel (q := q) p p' α I hI (fun i => Rc.map (lay i)) Rc.length
    (fun i _ => List.length_map _) (by
      intro i hi i' hi' hne e he f hf
      rw [← List.flatMap_def, List.mem_flatMap] at he hf
      obtain ⟨c, -, he⟩ := he
      obtain ⟨c', -, hf⟩ := hf
      exact hdisj i hi i' hi' hne c c' e he f hf)
  have e1 : ((List.range Rc.length).flatMap fun j => I.flatMap fun i => (Rc.map (lay i)).getD j []) =
      (Rc.map fun c => I.flatMap fun i => lay i c).flatten := by
    rw [← flatten_eq_flatMap_range, List.length_map]
    congr 1
    funext j
    by_cases hj : j < Rc.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
      congr 1
      funext i
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.flatMap_eq_nil_iff]
      intro i _
      rw [List.getD_eq_default _ _ (by simpa using hj)]
  rw [e1] at h
  simpa only [← List.flatMap_def] using h

/-! ## The schedule -/

/-- **The block schedule.** For `q ≥ 2`, a degree bound `Δ` and a gap `γ > 0` there is `C` such that for every connected
`G` of maximum degree at most `Δ` on `n ≥ 2 ℓ` sites and every `0 < δ ≤ 1` there are blocks (`BlockCover`), a temporal
order `ord` of them (which satisfies `BlockChain`) and a gate list `W` on edges of `G`, of at most `C (k ℓ + log (1/δ))`
layers of disjoint gates, which is within `(M + 1) δ` of the composition of the mixed block twirls in this order. -/
theorem exists_blockSchedule (q Δ : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ k → PathGapGe q k γ →
      G.Connected → (∀ v, G.degree v ≤ Δ) → ∀ (ℓ : ℕ) (δ : ℝ), 1 ≤ ℓ → 2 * ℓ ≤ n → 0 < δ → δ ≤ 1 →
      ∃ (M : ℕ) (cov : BlockCover G ℓ (max Δ 1) M) (ord : Equiv.Perm (Fin (M + 1))) (W : List (Edge n)) (R : ℕ),
        M + 2 = n / ℓ ∧ Nonempty (BlockChain (fun j => cov.A (ord j)) ℓ) ∧ (∀ e ∈ W, G.Adj e.1.1 e.1.2) ∧
          IsLayered W.get R ∧ (R : ℝ) ≤ C * ((k : ℝ) * ℓ + Real.log (1 / δ)) ∧
          ∀ (p p' : ℕ), p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
            ChanTvLe (chanList (q := q) p p' α W) (seqComp fun j => regionCE p p' α (cov.A (ord j)))
              ((M + 1 : ℕ) * δ) := by
  classical
  set D := max Δ 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  set K := 4 * D + 2 with hK
  set χ := 2 * D + 1 with hχ
  set c : ℝ := Real.log (1 + γ ^ 2 / (2 * ((2 * D : ℕ) : ℝ) ^ 2)) with hc
  have hc0 : 0 < c := by
    refine Real.log_pos ?_
    have : (0 : ℝ) < ((2 * D : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * D by omega)
    have : 0 < γ ^ 2 / (2 * ((2 * D : ℕ) : ℝ) ^ 2) := by positivity
    linarith
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  set a : ℝ := (36 * Real.log q + 2) / c + 1 with ha
  have ha0 : 0 < a := by positivity
  refine ⟨K * χ * a, by have : 0 < K * χ := Nat.mul_pos (by omega) (by omega); exact mul_pos (by exact_mod_cast this) ha0,
    ?_⟩
  intro k n G _ hk hgap hG hΔ ℓ δ hℓ hn hδ hδ1
  have hΔD : ∀ v, G.degree v ≤ D := fun v => (hΔ v).trans (le_max_left _ _)
  obtain ⟨M, hM, ⟨cov⟩⟩ := exists_blockCover G hG hΔD hℓ hn
  obtain ⟨ecol, hecol⟩ := exists_edgeColouring G D hΔD
  set L : ℝ := Real.log (1 / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set s : ℕ := ⌈(36 * (k : ℝ) * ℓ * Real.log q + 2 * L) / c⌉₊ with hs
  -- the gates of block `i` of edge colour `b`, and the sweep of block `i`
  set lay : Fin (M + 1) → Fin χ → List (Edge n) := fun i b => gatesOf ((cov.Γ i).filter fun z => ecol z = b)
    with hlay
  set T : Fin (M + 1) → List (Edge n) := fun i => (List.finRange χ).flatMap (lay i) with hT
  have hlaymem : ∀ i b, ∀ e ∈ lay i b, edgeSym e ∈ cov.Γ i ∧ ecol (edgeSym e) = b := by
    intro i b e he
    exact Finset.mem_filter.1 (mem_of_mem_gatesOf he)
  have hlayG : ∀ i b, ∀ e ∈ lay i b, G.Adj e.1.1 e.1.2 ∧ e.1.1 ∈ cov.A i ∧ e.1.2 ∈ cov.A i := by
    intro i b e he
    have h := cov.edge i _ (hlaymem i b e he).1
    exact ⟨h.1, h.2 _ (Sym2.mem_mk_left _ _), h.2 _ (Sym2.mem_mk_right _ _)⟩
  have hTmem : ∀ i, ∀ e ∈ T i, G.Adj e.1.1 e.1.2 ∧ e.1.1 ∈ cov.A i ∧ e.1.2 ∈ cov.A i := by
    intro i e he
    obtain ⟨b, -, he⟩ := List.mem_flatMap.1 he
    exact hlayG i b e he
  have hTnd : ∀ i, ((T i).map edgeSym).Nodup := by
    intro i
    rw [hT]
    dsimp only
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun b _ => nodup_edgeSym_gatesOf _, ?_⟩
    refine (List.nodup_finRange χ).imp fun {b b'} hbb => ?_
    intro z hz hz'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    obtain ⟨f, hf, hfe⟩ := List.mem_map.1 hz'
    have h1 := (hlaymem i b e he).2
    have h2 := (hlaymem i b' f hf).2
    rw [hfe, h1] at h2
    exact hbb h2
  have hsweep : ∀ i, IsBlockSweep (2 * D) (cov.A i) (T i) := by
    intro i
    refine ⟨fun e he => (hTmem i e he).2, fun x hx y hy => ?_,
      (siteLe_of_nodup hΔD (fun e he => (hTmem i e he).1) (hTnd i)).touch⟩
    refine SimpleGraph.Reachable.mono ?_ (cov.conn i x hx y hy)
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at huv
    unfold StrongDesign.gateGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, huv.2⟩
    obtain ⟨e, he, hez⟩ := exists_mem_gatesOf (S := (cov.Γ i).filter fun z => ecol z = ecol s(u, v))
      (Finset.mem_filter.2 ⟨huv.1, rfl⟩) (by simpa using huv.2)
    exact ⟨e, List.mem_flatMap.2 ⟨_, List.mem_finRange _, he⟩, hez.symm⟩
  set B : Fin (M + 1) → List (Edge n) := fun i => (List.replicate s (T i)).flatten with hB
  -- the colour classes and the schedule
  set I : Fin K → List (Fin (M + 1)) := fun c => (List.finRange (M + 1)).filter fun i => cov.col i = c with hI
  set Rc : List (Fin χ) := (List.replicate s (List.finRange χ)).flatten with hRc
  set layers : List (List (Edge n)) := (List.finRange K).flatMap fun c => Rc.map fun b => (I c).flatMap fun i => lay i b
    with hlayers
  set W : List (Edge n) := layers.flatten with hW
  have hImem : ∀ c i, i ∈ I c ↔ cov.col i = c := by
    intro c i
    simp [hI]
  have hInd : ∀ c, (I c).Nodup := fun c => (List.nodup_finRange _).filter _
  have hapart : ∀ c, ∀ i ∈ I c, ∀ i' ∈ I c, i ≠ i' → ∀ b b', ∀ e ∈ lay i b, ∀ f ∈ lay i' b', ¬ Touches e f := by
    intro c i hi i' hi' hne b b' e he f hf ht
    have hd := cov.col_disjoint i i' hne (((hImem c i).1 hi).trans ((hImem c i').1 hi').symm)
    have h1 := (hlayG i b e he).2
    have h2 := (hlayG i' b' f hf).2
    rcases ht with h | h | h | h
    · exact Finset.disjoint_left.1 hd h1.1 (h ▸ h2.1)
    · exact Finset.disjoint_left.1 hd h1.1 (h ▸ h2.2)
    · exact Finset.disjoint_left.1 hd h1.2 (h ▸ h2.1)
    · exact Finset.disjoint_left.1 hd h1.2 (h ▸ h2.2)
  set ol : List (Fin (M + 1)) := (List.finRange K).flatMap I with hol
  have holnd : ol.Nodup := by
    rw [hol, List.nodup_flatMap]
    refine ⟨fun c _ => hInd c, (List.nodup_finRange K).imp fun {c c'} hcc => ?_⟩
    intro i hi hi'
    exact hcc (((hImem c i).1 hi).symm.trans ((hImem c' i).1 hi'))
  have holmem : ∀ i, i ∈ ol := fun i => List.mem_flatMap.2 ⟨cov.col i, List.mem_finRange _, (hImem _ _).2 rfl⟩
  have hollen : ol.length = M + 1 := by
    have h : ol.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i => List.mem_toFinset.2 (holmem i)
    rw [← List.toFinset_card_of_nodup holnd, h, Finset.card_univ, Fintype.card_fin]
  set ord : Equiv.Perm (Fin (M + 1)) :=
    (finCongr hollen.symm).trans (List.Nodup.getEquivOfForallMemList ol holnd holmem) with hord
  have holofn : ol = List.ofFn fun j => ord j := by
    refine List.ext_getElem (by rw [hollen, List.length_ofFn]) fun j h1 h2 => ?_
    rw [List.getElem_ofFn]
    rfl
  have hchan : ∀ (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α],
      chanList (q := q) p p' α W = chanList (q := q) p p' α (List.ofFn fun j => B (ord j)).flatten := by
    intro p p' α _ _
    have e1 : W = (List.finRange K).flatMap fun c => (Rc.map fun b => (I c).flatMap fun i => lay i b).flatten := by
      rw [hW, hlayers]
      simp only [List.flatMap_def, List.flatten_flatten, List.map_map]
      rfl
    have e2 : (List.ofFn fun j => B (ord j)).flatten = (List.finRange K).flatMap fun c => (I c).flatMap B := by
      rw [← List.flatMap_assoc, ← hol, holofn, List.flatMap_def, List.map_ofFn]
      rfl
    rw [e1, e2]
    refine chanList_flatMap_congr p p' α _ _ _ fun c _ => ?_
    have hBi : (I c).flatMap B = (I c).flatMap fun i => Rc.flatMap (lay i) := by
      congr 1
      funext i
      rw [hRc, flatMap_flatten_replicate]
    rw [hBi]
    exact chanList_layers p p' α (I c) (hInd c) Rc lay (hapart c)
  refine ⟨M, cov, ord, W, layers.length, hM, ⟨?_⟩, ?_, ?_, ?_, ?_⟩
  · refine
      { e := ord.symm
        C := cov.C
        cover := fun x => ?_
        card_block := fun j => by have := cov.card_lo (ord j); omega
        sub_left := fun i => by rw [Equiv.apply_symm_apply]; exact cov.sub_left i
        sub_right := fun i => by rw [Equiv.apply_symm_apply]; exact cov.sub_right i
        card_shared := cov.card_shared
        disjoint := cov.disjoint }
    obtain ⟨i, hi⟩ := cov.cover x
    exact ⟨ord.symm i, by rwa [Equiv.apply_symm_apply]⟩
  · intro e he
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
    obtain ⟨c, -, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨i, -, hei⟩ := List.mem_flatMap.1 hel
    exact (hlayG i b e hei).1
  · refine ⟨layers, rfl, fun l hl => ?_, List.ofFn_get W⟩
    obtain ⟨c, -, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hl
    rw [List.pairwise_flatMap]
    constructor
    · intro i _
      have h : (lay i b).Pairwise fun e f => edgeSym e ≠ edgeSym f :=
        List.pairwise_map.1 (nodup_edgeSym_gatesOf _)
      refine h.imp_of_mem fun {e f} he hf hne => ?_
      have hne' : ecol (edgeSym e) = ecol (edgeSym f) := (hlaymem i b e he).2.trans (hlaymem i b f hf).2.symm
      have key : ∀ v, v ∈ edgeSym e → v ∈ edgeSym f → False := fun v hv hv' =>
        hecol _ (hlayG i b e he).1 _ (hlayG i b f hf).1 hne ⟨v, hv, hv'⟩ hne'
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · exact key e.1.1 (Sym2.mem_mk_left _ _) (by rw [h]; exact Sym2.mem_mk_left _ _)
      · exact key e.1.1 (Sym2.mem_mk_left _ _) (by rw [h]; exact Sym2.mem_mk_right _ _)
      · exact key e.1.2 (Sym2.mem_mk_right _ _) (by rw [h]; exact Sym2.mem_mk_left _ _)
      · exact key e.1.2 (Sym2.mem_mk_right _ _) (by rw [h]; exact Sym2.mem_mk_right _ _)
    · refine (hInd c).imp_of_mem fun {i i'} hi hi' hne e he f hf => ?_
      have h := hapart c i hi i' hi' hne b b e he f hf
      unfold Touches at h
      simp only [not_or] at h
      exact h
  · -- depth
    have hlen : layers.length = K * (s * χ) := by
      have hRl : Rc.length = s * χ := by simp [hRc]
      rw [hlayers, List.length_flatMap]
      simp [hRl]
    have hkℓ : (1 : ℝ) ≤ (k : ℝ) * ℓ := by exact_mod_cast Nat.mul_le_mul hk hℓ
    set X : ℝ := (k : ℝ) * ℓ + L with hX
    have hsX : (s : ℝ) ≤ a * X := by
      have h0 : 0 ≤ (36 * (k : ℝ) * ℓ * Real.log q + 2 * L) / c := by positivity
      have h1 := (Nat.ceil_lt_add_one h0).le
      rw [← hs] at h1
      have h2 : (36 * (k : ℝ) * ℓ * Real.log q + 2 * L) / c ≤ (36 * Real.log q + 2) / c * X := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hc0.le
        have : 0 ≤ Real.log q * L := mul_nonneg hlq hL0
        have : (0 : ℝ) ≤ (k : ℝ) * ℓ := by positivity
        rw [hX]
        nlinarith
      rw [ha, add_mul, one_mul]
      have : 1 ≤ X := by linarith
      linarith
    rw [hlen]
    push_cast
    calc (K : ℝ) * ((s : ℝ) * χ) = (K * χ : ℝ) * s := by ring
      _ ≤ (K * χ : ℝ) * (a * X) := mul_le_mul_of_nonneg_left hsX (by positivity)
      _ = (K : ℝ) * χ * a * X := by ring
  · intro p p' hpk α _ _ ρ hρ
    rw [hchan p p' α]
    refine (chanTvLe_blocks p p' α δ (fun j => B (ord j)) (fun j => cov.A (ord j)) (fun j => ?_) ρ hρ).1
    intro σ hσ
    have h2 : 2 ≤ (cov.A (ord j)).card := by
      have := cov.card_lo (ord j)
      omega
    have h := localApprox_sweeps (q := q) (k := k) hq hγ hgap (by omega : 1 ≤ 2 * D) (cov.A (ord j)) h2 (T (ord j))
      (hsweep _) s p p' hpk α σ hσ
    refine h.mono (localErr_le_of_sweeps (by omega) hγ (by omega) hδ ?_)
    rw [← hc, ← hL]
    refine le_trans (div_le_div_of_nonneg_right ?_ hc0.le) (Nat.le_ceil _)
    have h12 : ((cov.A (ord j)).card : ℝ) ≤ 12 * ℓ := by exact_mod_cast cov.card_hi (ord j)
    have : 3 * (k : ℝ) * (cov.A (ord j)).card * Real.log q ≤ 3 * (k : ℝ) * (12 * ℓ) * Real.log q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by positivity)) hlq
    linarith

end Chosen

end StrongKDesign

end
