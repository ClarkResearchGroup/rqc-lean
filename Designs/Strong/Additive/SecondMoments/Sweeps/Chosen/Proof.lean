import Designs.Graphs.BfsTree
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.SecondMoments.Sweeps.Chosen.Families
import Designs.TwoCopies.Criteria.CriteriaProof
import Results.Strong.Additive.SecondMoments.Sweeps.AnyGraph

/-!
# Two-copy mixing with a predetermined schedule, any bounded degree

Proof of `TwoDesignChosen` (`Results/Strong/Additive/SecondMoments/Sweeps/AnyGraph.lean`). The schedule uses a
breadth-first spanning tree of `G`. The block of a site `u` is a fixed number of sweeps of the edges of `G` between the
sites of the family of `u`, that is, `u` and its children in the tree. One round runs the blocks of all sites of even
depth in parallel (their families are disjoint), and then those of all sites of odd depth. The length of a block depends
only on `q` and `Δ`.

The round is repeated `O (diam G + log (n / ε))` times. Two queries in the same direction are covered by
`connectivityWindows` (the gates of each round connect all sites), mixed queries by `influenceUpper` (both from
`Designs/TwoCopies/Criteria/CriteriaProof.lean`) and the bound `families_tail` for the voter model (`Families.lean`).

## Main results

* `exists_round`: a round of at most `H(q, Δ)` layers whose repetitions take the voter model from one site to consensus
  except with probability `3 A^{diam G} ρ^t`, with `A = (2Δ)²` and `ρ = 31/32`.
* `twoDesignChosen : TwoDesignChosen`: the strong 2-design.
-/

open Finset

noncomputable section

namespace StrongKDesign.Chosen

open StrongDesign StrongDesign.Coins StrongKDesign.Families
open Rqc (RootedTree)

variable {n q : ℕ}

/-! ## The gates of one block -/

/-- All edges of `G` inside `B`, each once. -/
def blockEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) : List (Edge n) :=
  (univ.filter fun e : Edge n => e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2 ∧ e.1.1 ∈ B ∧ e.1.2 ∈ B).toList

theorem mem_blockEdges {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : Finset (Fin n)} {e : Edge n} :
    e ∈ blockEdges G B ↔ e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2 ∧ e.1.1 ∈ B ∧ e.1.2 ∈ B := by
  simp [blockEdges]

theorem exists_blockEdge {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : Finset (Fin n)} {x y : Fin n}
    (h : G.Adj x y) (hx : x ∈ B) (hy : y ∈ B) : ∃ e ∈ blockEdges G B, edgeSym e = s(x, y) := by
  rcases lt_or_gt_of_ne h.ne with hlt | hlt
  · exact ⟨⟨(x, y), h.ne⟩, mem_blockEdges.2 ⟨hlt, h, hx, hy⟩, rfl⟩
  · exact ⟨⟨(y, x), h.ne.symm⟩, mem_blockEdges.2 ⟨hlt, h.symm, hy, hx⟩, Sym2.eq_swap⟩

theorem inB_blockEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) : InB B (blockEdges G B) :=
  fun _ he => (mem_blockEdges.1 he).2.2

theorem length_blockEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {B : Finset (Fin n)} {N : ℕ}
    (h : B.card ≤ N) : (blockEdges G B).length ≤ N * N := by
  unfold blockEdges
  rw [length_toList]
  refine le_trans (card_le_card_of_injOn (t := B ×ˢ B) (fun e => e.1) (fun e he => ?_)
    Subtype.val_injective.injOn) ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
    exact mem_product.2 he.2.2
  · rw [card_product]
    exact Nat.mul_le_mul h h

/-- The edges of `G` inside a family connect it, because the top site is adjacent to every other member. -/
theorem spans_fam {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {r : Fin n} {par : Fin n → Fin n}
    (hadj : ∀ x, x ≠ r → G.Adj (par x) x) (u : Fin n) : Spans (blockEdges G (fam r par u)) (fam r par u) := by
  intro D h0 h1
  obtain ⟨x, hxD, hxB⟩ := not_disjoint_iff.1 h0
  obtain ⟨y, hyB, hyD⟩ := not_subset.1 h1
  obtain ⟨z, hzB, hz⟩ : ∃ z ∈ fam r par u, (u ∈ D ∧ z ∉ D) ∨ (u ∉ D ∧ z ∈ D) := by
    by_cases hu : u ∈ D
    · exact ⟨y, hyB, Or.inl ⟨hu, hyD⟩⟩
    · exact ⟨x, hxB, Or.inr ⟨hu, hxD⟩⟩
  have hzu : z ≠ u := fun h => by
    rw [h] at hz
    tauto
  have hc := (mem_fam.1 hzB).resolve_left hzu
  have hG : G.Adj u z := by
    have h2 := hadj z hc.1
    rwa [hc.2] at h2
  obtain ⟨e, he, hs⟩ := exists_blockEdge hG (mem_fam.2 (Or.inl rfl)) hzB
  refine ⟨e, he, ?_⟩
  unfold edgeSym at hs
  unfold IsConflict
  rcases Sym2.eq_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
    exact hz
  · rw [a, b]
    exact hz.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩

/-- `k` copies of `N` sweeps of `T`. -/
def blockGates (N k : ℕ) (T : List (Edge n)) : List (Edge n) := (List.replicate k (sweeps N T)).flatten

theorem mem_blockGates {N k : ℕ} {T : List (Edge n)} (hN : 1 ≤ N) (hk : 1 ≤ k) {e : Edge n} :
    e ∈ blockGates N k T ↔ e ∈ T := by
  have hN' : N ≠ 0 := by omega
  have hk' : k ≠ 0 := by omega
  simp [blockGates, sweeps, List.mem_flatten, List.mem_replicate, hN', hk']

theorem length_sweeps_le {N : ℕ} {T : List (Edge n)} (h : T.length ≤ N * N) : (sweeps N T).length ≤ N * (N * N) := by
  simp only [sweeps, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul_left _ h

theorem length_blockGates_le {N k : ℕ} {T : List (Edge n)} (h : T.length ≤ N * N) :
    (blockGates N k T).length ≤ k * (N * (N * N)) := by
  simp only [blockGates, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul_left _ (length_sweeps_le h)

/-- A number of repetitions that makes the last term of `block_fill` as small as desired. -/
theorem exists_repetitions (hq : 2 ≤ q) (len : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 - coefP q ^ len) ^ k ≤ δ := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < coefP q := by
    unfold coefP
    have : (0 : ℝ) < q := by linarith
    positivity
  have hη : 0 < coefP q ^ len := pow_pos hp _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (show 1 - coefP q ^ len < 1 by linarith)
  have h0 : 0 ≤ 1 - coefP q ^ len := sub_nonneg.2 (pow_le_one₀ (coefP_nonneg q) (coefP_le_one q))
  refine ⟨k + 1, by omega, ?_⟩
  rw [pow_succ]
  exact (mul_le_of_le_one_right (pow_nonneg h0 _) (by linarith)).trans hk.le

/-- A gate list that contains every edge of a rooted tree is a window. -/
theorem isWindow_of_tree {r : Fin n} {par : Fin n → Fin n} {dep : Fin n → ℕ} (ht : RootedTree r par dep)
    {l : List (Edge n)} (hl : ∀ x, x ≠ r → ∃ e ∈ l, edgeSym e = s(par x, x)) : IsWindow l := by
  have key : ∀ (d : ℕ) (x : Fin n), dep x = d → (gateGraph l).Reachable r x := by
    intro d
    induction d with
    | zero =>
      intro x hx
      have h : x = r := by
        by_contra h
        have := ht.dep_par x h
        omega
      exact h.symm ▸ SimpleGraph.Reachable.refl r
    | succ d ih =>
      intro x hx
      by_cases h : x = r
      · exact h.symm ▸ SimpleGraph.Reachable.refl r
      obtain ⟨e, he, hs⟩ := hl x h
      have h1 := ht.dep_par x h
      have h2 : (gateGraph l).Adj (par x) x := (SimpleGraph.fromEdgeSet_adj _).2
        ⟨⟨e, he, hs.symm⟩, fun h3 => by
          rw [h3] at h1
          omega⟩
      exact (ih (par x) (by omega)).trans h2.reachable
  have : Nonempty (Fin n) := ⟨r⟩
  show (gateGraph l).Connected
  exact ⟨fun x y => (key _ x rfl).symm.trans (key _ y rfl)⟩

theorem ex_shuf_replicate {l l' : List (Edge n)} (h : Shuf l l') (t : ℕ) (V : Finset (Fin n)) :
    ex q (List.replicate t l).flatten V notAbs = ex q (List.replicate t l').flatten V notAbs :=
  ex_shuf (h.flatten_replicate t) V _

/-! ## The round -/

/-- What one round has to satisfy. -/
def GoodRound (q H : ℕ) (A ρ : ℝ) (G : SimpleGraph (Fin n)) (Ls : List (List (Edge n))) : Prop :=
  Ls.length ≤ H ∧ (∀ M ∈ Ls, M.Pairwise GateDisjoint) ∧ (∀ e ∈ Ls.flatten, G.Adj e.1.1 e.1.2) ∧
    IsWindow Ls.flatten ∧ ∀ (t : ℕ) (y : Fin n),
      ex q (List.replicate t Ls.flatten).flatten {y} notAbs ≤ 3 * A ^ G.diam * ρ ^ t

/-- **One round**, of a number of layers that depends on `q` and `Δ` only. -/
theorem exists_round (q Δ : ℕ) (hq : 2 ≤ q) (hΔ : 1 ≤ Δ) :
    ∃ (H : ℕ) (A ρ : ℝ), 1 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → (∀ v, G.degree v ≤ Δ) →
        ∃ Ls, GoodRound q H A ρ G Ls := by
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  obtain ⟨k, hk1, hk⟩ := exists_repetitions hq ((Δ + 1) * ((Δ + 1) * (Δ + 1)))
    (show 0 < 1 / (24 * (Δ : ℝ)) by positivity)
  obtain ⟨h, hh⟩ : ∃ h, h = k * ((Δ + 1) * ((Δ + 1) * (Δ + 1))) := ⟨_, rfl⟩
  refine ⟨2 * h, (2 * (Δ : ℝ)) ^ 2, 31 / 32, one_le_pow₀ (by linarith), by norm_num, by norm_num,
    fun n G _ hG hdeg => ?_⟩
  -- the tree
  obtain ⟨r⟩ := hG.nonempty
  have : Nonempty (Fin n) := ⟨r⟩
  have hadj : ∀ x, x ≠ r → G.Adj (bfsPar G r x) x := fun x hx => bfsPar_adj hG hx
  have ht : RootedTree r (bfsPar G r) (G.dist r) := ⟨bfsPar_self, fun x hx => dist_bfsPar hG hx⟩
  have hch : ∀ u, (daryChildren r (bfsPar G r) u).card ≤ Δ := fun u => by
    have hsub : daryChildren r (bfsPar G r) u ⊆ G.neighborFinset u := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_daryChildren.1 hx
      have h3 := hadj x h1
      rw [h2] at h3
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 h3
    exact (card_le_card hsub).trans (hdeg u)
  -- the blocks
  have hcard : ∀ u, (fam r (bfsPar G r) u).card ≤ Δ + 1 := fun u => by
    rw [card_fam ht]
    exact Nat.add_le_add_right (hch u) 1
  let W : Fin n → List (Edge n) := fun u => blockGates (Δ + 1) k (blockEdges G (fam r (bfsPar G r) u))
  have hin : ∀ u, InB (fam r (bfsPar G r) u) (W u) := fun u =>
    inB_flatten_replicate (inB_flatten_replicate (inB_blockEdges _ _) _) _
  have hWmem : ∀ u e, e ∈ W u ↔ e ∈ blockEdges G (fam r (bfsPar G r) u) := fun u e =>
    mem_blockGates (Nat.le_add_left 1 Δ) hk1
  have hfill : ∀ u D, 1 - mg q (fam r (bfsPar G r) u) D - 1 / (24 * (Δ : ℝ)) ≤
      ex q (W u) D (fun D' => if fam r (bfsPar G r) u ⊆ D' then 1 else 0) := fun u D =>
    (sub_le_sub_left hk _).trans (block_fill hq (inB_blockEdges G _) (spans_fam hadj u) (hcard u)
      (length_sweeps_le (length_blockEdges G (hcard u))) k D)
  -- the layers
  have hlen : ∀ b, ∀ w ∈ (ofParity (G.dist r) b).map W, w.length ≤ h := fun b w hw => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hw
    rw [hh]
    exact length_blockGates_le (length_blockEdges G (hcard u))
  have happ : ∀ b, ((ofParity (G.dist r) b).map W).Pairwise Apart := by
    intro b
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {u v} hu hv huv e he f hf => ?_) (nodup_ofParity b)
    have hd := disjoint_ofParity ht b u hu v hv huv
    have h1 := hin u e he
    have h2 := hin v f hf
    have sep : ∀ x ∈ fam r (bfsPar G r) u, ∀ y ∈ fam r (bfsPar G r) v, x ≠ y := fun x hx y hy hxy =>
      disjoint_left.1 hd hx (by rw [hxy]; exact hy)
    exact ⟨sep _ h1.1 _ h2.1, sep _ h1.1 _ h2.2, sep _ h1.2 _ h2.1, sep _ h1.2 _ h2.2⟩
  have hshuf : Shuf (layers h ((ofParity (G.dist r) 0).map W) ++ layers h ((ofParity (G.dist r) 1).map W)).flatten
      ((ofParity (G.dist r) 0).flatMap W ++ (ofParity (G.dist r) 1).flatMap W) := by
    rw [List.flatten_append, List.flatMap_def, List.flatMap_def]
    exact (shuf_layers h _ (happ 0) (hlen 0)).append (shuf_layers h _ (happ 1) (hlen 1))
  have hmem1 : ∀ b e, e ∈ (layers h ((ofParity (G.dist r) b).map W)).flatten ↔
      ∃ u, G.dist r u % 2 = b ∧ e ∈ blockEdges G (fam r (bfsPar G r) u) := fun b e => by
    rw [mem_layers_flatten (hlen b)]
    constructor
    · rintro ⟨w, hw, hew⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
      exact ⟨u, mem_ofParity.1 hu, (hWmem u e).1 hew⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨W u, List.mem_map.2 ⟨u, mem_ofParity.2 hu, rfl⟩, (hWmem u e).2 he⟩
  have hmem : ∀ e, e ∈ (layers h ((ofParity (G.dist r) 0).map W) ++
      layers h ((ofParity (G.dist r) 1).map W)).flatten ↔ ∃ u, e ∈ blockEdges G (fam r (bfsPar G r) u) := fun e => by
    rw [List.flatten_append, List.mem_append, hmem1 0 e, hmem1 1 e]
    constructor
    · rintro (⟨u, -, he⟩ | ⟨u, -, he⟩) <;> exact ⟨u, he⟩
    · rintro ⟨u, he⟩
      rcases Nat.mod_two_eq_zero_or_one (G.dist r u) with hu | hu
      exacts [Or.inl ⟨u, hu, he⟩, Or.inr ⟨u, hu, he⟩]
  have hl : ∀ Ws : List (List (Edge n)), (layers h Ws).length = h := fun Ws => by simp [layers]
  refine ⟨layers h ((ofParity (G.dist r) 0).map W) ++ layers h ((ofParity (G.dist r) 1).map W),
    le_of_eq (by rw [List.length_append, hl, hl, two_mul]), fun M hM => ?_, fun e he => ?_,
    isWindow_of_tree ht fun x hx => ?_, fun t y => ?_⟩
  · exact (List.mem_append.1 hM).elim (pairwise_layer (happ 0) M) (pairwise_layer (happ 1) M)
  · obtain ⟨u, hu⟩ := (hmem e).1 he
    exact (mem_blockEdges.1 hu).2.1
  · obtain ⟨e, he, hs⟩ := exists_blockEdge (B := fam r (bfsPar G r) (bfsPar G r x)) (hadj x hx)
      (mem_fam.2 (Or.inl rfl)) (mem_fam.2 (Or.inr ⟨hx, rfl⟩))
    exact ⟨e, (hmem e).2 ⟨_, he⟩, hs⟩
  · rw [ex_shuf_replicate hshuf]
    exact families_tail ht hq hΔ hch hin hfill
      (fun x => SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hG)) t y

end StrongKDesign.Chosen

namespace StrongKDesign

open StrongDesign StrongDesign.Coins Chosen

/-! ## The two criteria for one fixed schedule -/

/-- A random schedule whose mean is evaluation at `l` has the advantage of the schedule `l`. -/
private theorem advantage_eq_of_mean [NeZero q] (X : RandomSchedule n) (l : List (Edge n))
    (h : ∀ f, X.mean f = f l) (Q₁ Q₂ : Query) {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x = StrongDesign.advantage l.get Q₁ Q₂ x := by
  unfold RandomSchedule.advantage StrongDesign.advantage
  rw [h]

private theorem mean_concat_replicate_fixed (B : List (Edge n)) (t : ℕ) (f : List (Edge n) → ℝ) :
    (RandomSchedule.concat (List.replicate t (RandomSchedule.fixed B))).mean f = f (List.replicate t B).flatten := by
  induction t generalizing f with
  | zero => exact RandomSchedule.mean_concat_nil f
  | succ t ih =>
    rw [List.replicate_succ, RandomSchedule.mean_concat_cons, RandomSchedule.mean_fixed, ih, List.replicate_succ,
      List.flatten_cons]

open StrongDesign.Graphical in
/-- The influence deficit of the pair `(u, v)` is at most the probability that the voter model started at `v` is not
absorbed, divided by `1 - q⁻²ⁿ`. -/
private theorem haarInfluence_sub_le (hq : 2 ≤ q) (hn : 2 ≤ n) (l : List (Edge n)) (u v : Fin n) :
    haarInfluence n q - ex q l {v} (fun D => if u ∈ D then 1 else 0) ≤ 16 / 15 * ex q l {v} notAbs := by
  have hw0 := (wq_pos hq).le
  have hw4 : wq q ≤ 1 / 4 := by
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hq'])
  have hwn : wq q ^ n ≤ 1 / 16 := by
    refine (pow_le_pow_of_le_one hw0 (by linarith) hn).trans ?_
    exact (pow_le_pow_left₀ hw0 hw4 2).trans_eq (by norm_num)
  have hH : haarInfluence n q = (1 - wq q) / (1 - wq q ^ n) := by
    unfold haarInfluence wq
    rw [pow_mul, div_pow, one_pow]
  have hmart : ex q l {v} (fun D => wq q ^ D.card) = wq q := by
    have h := ex_ofFn_eq q l.get {v} (fun D => wq q ^ D.card)
    rw [List.ofFn_get] at h
    rw [h, voterKernel_sum, voter_martingale hq, card_singleton, pow_one]
  have hpt : ∀ D : Finset (Fin n),
      1 ≤ wq q ^ D.card + ((1 - wq q ^ n) * (if u ∈ D then 1 else 0) + notAbs D) := by
    intro D
    have h1 : 0 ≤ wq q ^ D.card := pow_nonneg hw0 _
    have h2 : 0 ≤ (1 - wq q ^ n) * (if u ∈ D then (1 : ℝ) else 0) :=
      mul_nonneg (by linarith) (by split_ifs <;> norm_num)
    by_cases hD : Absorbed D
    · rcases hD with rfl | rfl
      · simp [notAbs, Absorbed]
      · simp [notAbs, Absorbed]
    · rw [notAbs, ite_eq_right hD]
      linarith
  have h := ex_mono q l {v} hpt
  rw [ex_const, ex_add, ex_add, ex_smul, hmart] at h
  have hδ : 0 ≤ ex q l {v} notAbs := ex_nonneg q l {v} fun D => by unfold notAbs; split_ifs <;> norm_num
  have hden : 0 < 1 - wq q ^ n := by linarith
  rw [hH, sub_le_iff_le_add, div_le_iff₀ hden]
  have := mul_le_mul_of_nonneg_right hwn hδ
  linarith

/-- **Strong 2-designs from a predetermined schedule**, at any bounded degree, in depth `O (diam G + log (n / ε))`. -/
theorem twoDesignChosen : TwoDesignChosen := by
  intro q Δ hq
  have : NeZero q := ⟨by omega⟩
  obtain ⟨H, A, ρ, hA, hρ0, hρ1, hround⟩ := exists_round q (Δ + 1) hq (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlρ : 0 < -Real.log ρ := neg_pos.2 (Real.log_neg hρ0 hρ1)
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  set K : ℝ := 18 + (Real.log A + 5) / (-Real.log ρ) with hK
  have hK18 : 18 ≤ K := le_add_of_nonneg_right (div_nonneg (by linarith) hlρ.le)
  refine ⟨(K + 1 / Real.log 2) * (H + 1), mul_pos (add_pos (by linarith) (div_pos one_pos hlog2))
    (by positivity), ?_⟩
  intro n G _ hn hG hdeg ε hε hε1
  obtain ⟨Ls, hlen, hdisj, hadj, hwindow, htail⟩ := hround n G hG fun v => (hdeg v).trans (by omega)
  set L := Real.log ((n : ℝ) / ε) with hL
  set D : ℝ := (G.diam : ℝ) with hD
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : (2 : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hnε
  have hL0 : 0 < L := lt_of_lt_of_le hlog2 hL2
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hDL : 0 < D + L := by linarith
  set t := ⌈K * (D + L)⌉₊ with ht
  have htlow : K * (D + L) ≤ t := Nat.le_ceil _
  set B := Ls.flatten with hB
  set l := (List.replicate t B).flatten with hl
  have hlist : List.ofFn l.get = l := List.ofFn_get l
  have hmeml : ∀ e ∈ l, e ∈ B := by
    intro e he
    obtain ⟨x, hx, hex⟩ := List.mem_flatten.1 he
    rwa [(List.mem_replicate.1 hx).2] at hex
  have hexpL : Real.exp (-L) = ε / n := by
    rw [Real.exp_neg, hL, Real.exp_log (by positivity), inv_div]
  have hεn : ε / n ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  -- consensus
  have hsmall : 3 * A ^ G.diam * ρ ^ t ≤ ε / (2 * (n : ℝ) ^ 2) := by
    have h1 : D * Real.log A + 5 * L ≤ (-Real.log ρ) * t := by
      have h2 : (Real.log A + 5) * (D + L) ≤ (-Real.log ρ) * (K * (D + L)) := by
        have e : (-Real.log ρ) * ((Real.log A + 5) / (-Real.log ρ)) = Real.log A + 5 :=
          mul_div_cancel₀ _ hlρ.ne'
        have h3 : Real.log A + 5 ≤ (-Real.log ρ) * K := by
          rw [hK, mul_add, e]
          exact le_add_of_nonneg_left (by positivity)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 hDL.le
      have h4 := mul_le_mul_of_nonneg_left htlow hlρ.le
      have h5 := mul_nonneg hlA hL0.le
      linarith
    have e1 : 3 * A ^ G.diam * ρ ^ t = Real.exp (Real.log 3 + D * Real.log A + t * Real.log ρ) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log three_pos, hD, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by linarith : 0 < A), Real.exp_log hρ0]
    have e2 : (ε / n) ^ 2 / 2 = Real.exp (-L + -L - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log two_pos, hexpL, sq]
    have h3 : (ε / n) ^ 2 / 2 ≤ ε / (2 * (n : ℝ) ^ 2) := by
      rw [div_pow, div_div, mul_comm ((n : ℝ) ^ 2)]
      exact div_le_div_of_nonneg_right (by nlinarith only [hε, hε1]) (by positivity)
    have h6 : Real.log 3 ≤ 2 * Real.log 2 := by
      have h7 : Real.log 3 ≤ Real.log ((2 : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h7
      push_cast at h7
      exact h7
    refine le_trans ?_ h3
    rw [e1, e2]
    exact Real.exp_le_exp.2 (by linarith)
  refine ⟨l.length, t * Ls.length, l.get, ?_, ?_, fun i => hadj _ (hmeml _ (List.get_mem _ _)), ?_⟩
  · refine ⟨(List.replicate t Ls).flatten, ?_, ?_, ?_⟩
    · simp [List.length_flatten]
    · intro M hM
      obtain ⟨x, hx, hMx⟩ := List.mem_flatten.1 hM
      rw [(List.mem_replicate.1 hx).2] at hMx
      exact hdisj M hMx
    · rw [hlist, hl, hB, List.flatten_flatten, List.map_replicate]
  · have h1 : (t : ℝ) ≤ K * (D + L) + 1 := (Nat.ceil_lt_add_one (mul_nonneg (by linarith) hDL.le)).le
    have h2 : (1 : ℝ) ≤ 1 / Real.log 2 * (D + L) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlog2]; linarith
    have h3 : (t : ℝ) ≤ (K + 1 / Real.log 2) * (D + L) := by
      rw [add_mul]; linarith
    have h4 : (Ls.length : ℝ) ≤ H + 1 := by
      have : (Ls.length : ℝ) ≤ H := by exact_mod_cast hlen
      linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul h3 h4 (Nat.cast_nonneg _) ((Nat.cast_nonneg t).trans h3)).trans_eq ?_
    ring
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe _ 2 ε).2 ?_
  refine sErrLe_lawAvg_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
  by_cases hfw : Q₁.forward = Q₂.forward
  · -- same direction: every repetition of the round is connected
    have hcount : t ≤ countBlocks RandomSchedule.AlwaysConnected (List.replicate t (RandomSchedule.fixed B)) := by
      have hac : RandomSchedule.AlwaysConnected (RandomSchedule.fixed B) := fun _ _ => hwindow
      unfold countBlocks
      rw [List.countP_replicate, ite_eq_left (by simpa using hac)]
    have h := connectivityWindows n q hq hn _ t hcount Q₁ Q₂ hfw α x
    rw [advantage_eq_of_mean _ l (mean_concat_replicate_fixed B t)] at h
    refine h.trans ?_
    have hθ : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ Real.exp (-(1 / 9)) := by
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have h89 : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 8 / 9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [mul_nonneg (sub_nonneg.2 hq') (show (0 : ℝ) ≤ 2 * q - 1 by linarith)]
      linarith [Real.add_one_le_exp (-(1 / 9) : ℝ)]
    have hpow : (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ t ≤ ε / n := by
      refine (pow_le_pow_left₀ (sameVal_rate_bounds hq).1 hθ t).trans ?_
      rw [← Real.exp_nat_mul, ← hexpL]
      refine Real.exp_le_exp.2 ?_
      have h9 : 9 * L ≤ K * (D + L) := mul_le_mul (by linarith) (by linarith) hL0.le (by linarith)
      linarith
    refine (mul_le_mul_of_nonneg_left hpow (by linarith)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hε]
  · -- mixed queries: every pair influence is close to the Haar value
    let a : Matrix (Fin q) (Fin q) ℂ := Matrix.diagonal fun i => if (i : ℕ) = 0 then 1 else 0
    have ha : NotScalar a := by
      intro c hc
      have h0 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
      have h1 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
      simp [a] at h0 h1
      rw [← h0] at h1
      exact one_ne_zero h1.symm
    have h := influenceUpper n q hq hn (RandomSchedule.fixed l) a ha Q₁ Q₂ hfw α x
    rw [advantage_eq_of_mean _ l (RandomSchedule.mean_fixed l)] at h
    refine h.trans ?_
    have hpair : ∀ u v : Fin n, haarInfluence n q - (RandomSchedule.fixed l).influence a u v ≤
        16 / 15 * (ε / (2 * (n : ℝ) ^ 2)) := by
      intro u v
      rw [RandomSchedule.influence_eq_voterInfluence hq _ ha, RandomSchedule.voterInfluence,
        RandomSchedule.mean_fixed]
      exact (haarInfluence_sub_le hq hn l u v).trans
        (mul_le_mul_of_nonneg_left ((htail t v).trans hsmall) (by norm_num))
    have hsum := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => hpair u v
    have e : ∑ _u : Fin n, ∑ _v : Fin n, 16 / 15 * (ε / (2 * (n : ℝ) ^ 2)) = 8 / 15 * ε := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rw [e] at hsum
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith only [hq']
    have hfac : ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) ≤ 5 / 3 := by
      rw [div_le_iff₀ h1]
      nlinarith only [hq']
    refine (mul_le_mul_of_nonneg_left hsum (div_nonneg (by positivity) h1.le)).trans ?_
    refine (mul_le_mul_of_nonneg_right hfac (by positivity)).trans ?_
    linarith

end StrongKDesign

end
