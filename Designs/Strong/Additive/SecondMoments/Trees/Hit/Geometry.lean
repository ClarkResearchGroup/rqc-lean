import Designs.Graphs.CompleteTree
import Designs.Strong.Additive.SecondMoments.Trees.Local.Star

/-!
# Paths, blocks and routes in the complete `d`-ary tree

* `treeGraph root par`: the tree as a graph; `LazyWalk G L p`: `p 0, …, p L` moves along edges or stays.
* `walk_hit`: a walk of length `L` inside `A` is followed in time `L` with probability at least `κ^L`.
* `blk par ht c i`: the `d^i` sites `i` levels below `c`.
* `Link root par c c'`: disjoint branches whose tops are joined by a walk of length `4` that enters the branch
  of `c'` only at `c'`; `block_walk`: then every site of a block below `c` reaches every site of a block below
  `c'` without entering the branches of the other sites of that block.
* `exists_route`: between any two sites at depth at least `2` there is a chain of links of any given length
  `N ≥ 2H` that climbs, waits two levels below the root, and descends.
-/

open Finset

noncomputable section

namespace StrongDesign

open Local

variable {n q d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- The tree as a graph. -/
def treeGraph (root : Fin n) (par : Fin n → Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => x ≠ root ∧ par x = y

/-- `p 0, …, p L` moves along edges or stays. -/
def LazyWalk (G : SimpleGraph (Fin n)) (L : ℕ) (p : ℕ → Fin n) : Prop :=
  ∀ i < L, p i = p (i + 1) ∨ G.Adj (p i) (p (i + 1))

/-- The sites `i` levels below `c`. -/
def blk (par : Fin n → Fin n) (ht : Fin n → ℕ) (c : Fin n) (i : ℕ) : Finset (Fin n) :=
  (darySub par c).filter fun u => ht u + i = ht c

/-- Disjoint branches, joined at the top by a walk of length `4`. -/
def Link (root : Fin n) (par : Fin n → Fin n) (c c' : Fin n) : Prop :=
  c ≠ root ∧ c' ≠ root ∧ Disjoint (darySub par c) (darySub par c') ∧
    ∃ p : ℕ → Fin n, p 0 = c ∧ p 4 = c' ∧ LazyWalk (treeGraph root par) 4 p ∧ ∀ i ≤ 4, p i ∈ darySub par c' → p i = c'

/-- Probability of one step of a walk in unit time. -/
def hopP (q d : ℕ) : ℝ := coefP q / 2 * Real.exp (-(2 * (d + 1)))

theorem hopP_pos (hq : 2 ≤ q) : 0 < hopP q d := by
  have h : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  unfold hopP coefP
  positivity

theorem hopP_le_one : hopP q d ≤ 1 := by
  have h1 : coefP q ≤ 1 := by
    unfold coefP
    rw [div_le_one (by positivity)]
    linarith only
  have h2 : Real.exp (-(2 * (d + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith only [this])
  exact (mul_le_mul (by linarith only [h1] : coefP q / 2 ≤ 1) h2 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)

/-- `hopP` is nonnegative for every `q`. -/
theorem hopP_nonneg : 0 ≤ hopP q d := by
  unfold hopP coefP
  positivity

/-- Lazy walks can be reversed. -/
theorem LazyWalk.reverse {G : SimpleGraph (Fin n)} {L : ℕ} {p : ℕ → Fin n} (h : LazyWalk G L p) :
    LazyWalk G L fun i => p (L - i) := by
  intro i hi
  have h1 : L - i = L - (i + 1) + 1 := by omega
  simp only [h1]
  rcases h (L - (i + 1)) (by omega) with h2 | h2
  · exact Or.inl h2.symm
  · exact Or.inr h2.symm

/-- There is a lazy walk of length `L` from `x` to `y`. -/
def LazyReach (G : SimpleGraph (Fin n)) (L : ℕ) (x y : Fin n) : Prop :=
  ∃ p : ℕ → Fin n, p 0 = x ∧ p L = y ∧ LazyWalk G L p

namespace LazyReach

variable {G : SimpleGraph (Fin n)} {a b L : ℕ} {x y z : Fin n}

/-- Waiting. -/
theorem refl (L : ℕ) (x : Fin n) : LazyReach G L x x :=
  ⟨fun _ => x, rfl, rfl, fun _ _ => Or.inl rfl⟩

/-- Concatenation. -/
theorem trans (h : LazyReach G a x y) (h' : LazyReach G b y z) : LazyReach G (a + b) x z := by
  obtain ⟨p, hp0, hpa, hp⟩ := h
  obtain ⟨p', hp'0, hp'b, hp'⟩ := h'
  refine ⟨fun j => if j ≤ a then p j else p' (j - a), ?_, ?_, ?_⟩
  · simp [hp0]
  · dsimp only
    split_ifs with h
    · have hb : b = 0 := by omega
      subst hb
      rw [Nat.add_zero, hpa, ← hp'0, hp'b]
    · rw [Nat.add_sub_cancel_left, hp'b]
  · intro i hi
    dsimp only
    by_cases h : i + 1 ≤ a
    · rw [ite_eq_left (by omega : i ≤ a), ite_eq_left h]
      exact hp i (by omega)
    · have e1 : (if i ≤ a then p i else p' (i - a)) = p' (i - a) := by
        split_ifs with h2
        · have : i = a := by omega
          rw [this, hpa, Nat.sub_self, hp'0]
        · rfl
      rw [e1, ite_eq_right h, show i + 1 - a = i - a + 1 by omega]
      exact hp' (i - a) (by omega)

/-- A walk may be prolonged by waiting. -/
theorem mono (h : LazyReach G a x y) (hab : a ≤ b) : LazyReach G b x y := by
  have := h.trans (refl (G := G) (b - a) y)
  rwa [Nat.add_sub_cancel' hab] at this

/-- Walks reverse. -/
theorem symm (h : LazyReach G L x y) : LazyReach G L y x := by
  obtain ⟨p, hp0, hpL, hp⟩ := h
  exact ⟨fun i => p (L - i), by simpa using hpL, by simpa using hp0, hp.reverse⟩

end LazyReach

namespace IsDaryTree

theorem treeGraph_adj (T : IsDaryTree d H root par ht) {x y : Fin n} :
    (treeGraph root par).Adj x y ↔ (x ≠ root ∧ par x = y) ∨ (y ≠ root ∧ par y = x) := by
  unfold treeGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h
  · exact T.par_ne_self h.1 h.2
  · exact T.par_ne_self h.1 h.2

theorem graphRate_treeGraph (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (e : Edge n) :
    graphRate (treeGraph root par) e = ((n : ℝ) - 1) * treeW root par e := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by intro h; linarith only [h, h2]
  unfold graphRate treeW
  by_cases h : (treeGraph root par).Adj e.1.1 e.1.2
  · rw [ite_eq_left h, ite_eq_left (T.treeGraph_adj.1 h)]
    field_simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (T.treeGraph_adj.2 h')), mul_zero]

open Classical in
theorem degree_eq (T : IsDaryTree d H root par ht) {v : Fin n} (hv : v ≠ root) (h1 : 1 ≤ ht v) :
    (univ.filter fun y => (treeGraph root par).Adj v y).card = d + 1 := by
  have h : (univ.filter fun y => (treeGraph root par).Adj v y) = insert (par v) (daryChildren root par v) := by
    ext y
    rw [mem_filter, mem_insert, mem_daryChildren, T.treeGraph_adj]
    simp [hv, eq_comm]
  have hnot : par v ∉ daryChildren root par v := by
    intro hm
    have h1 := T.ht_child hm
    have h2 := T.ht_par v hv
    omega
  rw [h, card_insert_of_notMem hnot, T.card_daryChildren h1]

open Classical in
theorem degree_le (T : IsDaryTree d H root par ht) (v : Fin n) :
    (univ.filter fun y => (treeGraph root par).Adj v y).card ≤ d + 1 := by
  have h : (univ.filter fun y => (treeGraph root par).Adj v y) ⊆ insert (par v) (daryChildren root par v) := by
    intro y hy
    rw [mem_filter, T.treeGraph_adj] at hy
    rw [mem_insert, mem_daryChildren]
    rcases hy.2 with h | h
    · exact Or.inl h.2.symm
    · exact Or.inr h
  have hc : (daryChildren root par v).card ≤ d := by
    rcases Nat.eq_zero_or_pos (ht v) with h0 | h0
    · simp [T.daryChildren_eq_empty h0]
    · exact (T.card_daryChildren h0).le
  exact (card_le_card h).trans ((card_insert_le _ _).trans (by omega))

/-- Heights of neighbours differ by one. -/
theorem ht_adj (T : IsDaryTree d H root par ht) {x y : Fin n} (h : (treeGraph root par).Adj x y) :
    ht x + 1 = ht y ∨ ht y + 1 = ht x := by
  rcases T.treeGraph_adj.1 h with h | h
  · left
    rw [← h.2, T.ht_par x h.1]
  · right
    rw [← h.2, T.ht_par y h.1]

theorem triangle_free (T : IsDaryTree d H root par ht) {v y z : Fin n} (h1 : (treeGraph root par).Adj v y)
    (h2 : (treeGraph root par).Adj v z) : ¬ (treeGraph root par).Adj y z := by
  intro h3
  have a := T.ht_adj h1
  have b := T.ht_adj h2
  have c := T.ht_adj h3
  omega

/-- One step of a lazy walk inside `A`, in unit time. -/
theorem one_step (T : IsDaryTree d H root par ht) {A : Finset (Fin n)} {v w : Fin n}
    (hvw : v = w ∨ (treeGraph root par).Adj v w) (hv : v ∈ A) (hw : w ∈ A) :
    hopP q d ≤ semi q (graphRate (treeGraph root par)) A 1 (ind w) {v} := by
  have hr : ∀ e, 0 ≤ graphRate (treeGraph root par) e := graphRate_nonneg _
  have hs : ∀ u, siteRate (graphRate (treeGraph root par)) u ≤ d + 1 := by
    intro u
    classical
    rw [siteRate_graphRate]
    have := T.degree_le u
    exact_mod_cast (by convert this)
  have hc0 : 0 ≤ coefP q := by
    unfold coefP
    positivity
  have hc1 : coefP q ≤ 1 := by
    unfold coefP
    rw [div_le_one (by positivity)]
    linarith only
  unfold hopP
  rcases hvw with rfl | hadj
  · have h := exp_mul_ind_le_semi (q := q) hr zero_le_one hv {v}
    simp only [mul_one, ind, mem_singleton, ite_true] at h
    refine le_trans ?_ h
    have h1 : Real.exp (-(2 * (d + 1))) ≤ Real.exp (-siteRate (graphRate (treeGraph root par)) v) := by
      refine Real.exp_le_exp.2 ?_
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith only [this, hs v]
    exact le_trans (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [hc1])) h1
  · have h := hop_le_semi (q := q) hr zero_le_one hv hw ⟨(v, w), hadj.ne⟩ (Or.inl ⟨rfl, rfl⟩)
    have he : graphRate (treeGraph root par) ⟨(v, w), hadj.ne⟩ = 1 / 2 := by
      unfold graphRate
      exact ite_eq_left hadj
    rw [he, mul_one, mul_one, mul_one_div] at h
    refine le_trans ?_ h
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith only [hc0])
    linarith only [hs v, hs w]

theorem walk_hit (T : IsDaryTree d H root par ht) {A : Finset (Fin n)} {L : ℕ} {p : ℕ → Fin n}
    (hp : LazyWalk (treeGraph root par) L p) (hA : ∀ i ≤ L, p i ∈ A) :
    hopP q d ^ L ≤ semi q (graphRate (treeGraph root par)) A L (ind (p L)) {p 0} := by
  induction L generalizing p with
  | zero => simp [semi_zero, ind]
  | succ L ih =>
    have hr : ∀ e, 0 ≤ graphRate (treeGraph root par) e := graphRate_nonneg _
    have h1 := ih (p := fun i => p (i + 1)) (fun i hi => hp (i + 1) (by omega)) (fun i hi => hA (i + 1) (by omega))
    simp only [zero_add] at h1
    have hstep : hopP q d ≤ semi q (graphRate (treeGraph root par)) A 1 (ind (p 1)) {p 0} :=
      T.one_step (hp 0 (by omega)) (hA 0 (by omega)) (hA 1 (by omega))
    set g := semi q (graphRate (treeGraph root par)) A L (ind (p (L + 1))) with hg
    have hgmono : Monotone g := semi_monotone hr (Nat.cast_nonneg _) (ind_monotone _)
    have hg0 : 0 ≤ g := semi_nonneg hr (Nat.cast_nonneg _) (fun V => by
      simp only [ind, Pi.zero_apply]
      split_ifs <;> norm_num)
    have hle : g {p 1} • ind (p 1) ≤ g := by
      intro V
      simp only [Pi.smul_apply, smul_eq_mul, ind]
      split_ifs with h
      · rw [mul_one]
        exact hgmono (singleton_subset_iff.2 h)
      · rw [mul_zero]
        exact hg0 V
    have h2 := semi_le_semi (q := q) (A := A) hr zero_le_one hle {p 0}
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at h2
    rw [Nat.cast_succ, add_comm (L : ℝ), semi_add_apply, ← hg]
    refine le_trans ?_ h2
    rw [pow_succ]
    exact mul_le_mul h1 hstep hopP_nonneg (hg0 _)

/-- A site `i` levels below `c` reaches `c` after `i` steps up. -/
theorem iterate_of_mem_blk (T : IsDaryTree d H root par ht) {c u : Fin n} {i : ℕ} (hu : u ∈ blk par ht c i) :
    par^[i] u = c := by
  obtain ⟨hu, hh⟩ := mem_filter.1 hu
  have hcH := T.ht_le c
  have h1 : ht (par^[i] u) = ht c := by
    rw [T.ht_iterate]
    omega
  by_cases hc : c = root
  · rw [hc] at h1 ⊢
    rw [T.ht_root] at h1
    exact (T.ht_eq_iff _).1 h1
  · obtain ⟨k, hk⟩ := mem_darySub.1 hu
    exact (T.eq_of_iterate_of_ht_eq hk rfl hc h1.symm).symm

/-- The branch of a descendant lies in the branch. -/
theorem darySub_subset_of_mem {c l : Fin n} (hl : l ∈ darySub par c) : darySub par l ⊆ darySub par c := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_darySub.1 hx
  obtain ⟨m, hm⟩ := mem_darySub.1 hl
  exact mem_darySub.2 ⟨m + k, by rw [Function.iterate_add_apply, hk, hm]⟩

/-- Branches of two different sites of the same height are disjoint. -/
theorem disjoint_of_ht_eq (T : IsDaryTree d H root par ht) {a b : Fin n} (hne : a ≠ b) (har : a ≠ root)
    (h : ht a = ht b) : Disjoint (darySub par a) (darySub par b) := by
  refine disjoint_left.2 fun x hx hx' => hne ?_
  obtain ⟨k, hk⟩ := mem_darySub.1 hx
  obtain ⟨k', hk'⟩ := mem_darySub.1 hx'
  exact T.eq_of_iterate_of_ht_eq hk hk' har h

theorem card_blk (T : IsDaryTree d H root par ht) {c : Fin n} {i : ℕ} (hi : i ≤ ht c) :
    (blk par ht c i).card = d ^ i := by
  induction i with
  | zero =>
    have h : blk par ht c 0 = {c} := by
      ext u
      rw [mem_singleton]
      constructor
      · intro hu
        exact T.iterate_of_mem_blk hu
      · rintro rfl
        exact mem_filter.2 ⟨mem_darySub_self _, rfl⟩
    rw [h, card_singleton, pow_zero]
  | succ i ih =>
    have hcH := T.ht_le c
    have h : blk par ht c (i + 1) = (blk par ht c i).biUnion (daryChildren root par) := by
      ext u
      simp only [mem_biUnion, mem_daryChildren, blk, mem_filter]
      constructor
      · rintro ⟨hu, hh⟩
        have hur : u ≠ root := by
          intro h
          rw [h, T.ht_root] at hh
          omega
        have huc : u ≠ c := by
          intro h
          rw [h] at hh
          omega
        refine ⟨par u, ⟨par_mem_darySub hu huc, ?_⟩, hur, rfl⟩
        rw [T.ht_par u hur]
        omega
      · rintro ⟨w, ⟨hw, hh⟩, hur, rfl⟩
        refine ⟨mem_darySub_of_par_mem hw, ?_⟩
        rw [T.ht_par u hur] at hh
        omega
    have hdisj : ((blk par ht c i : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (daryChildren root par) := by
      intro w _ w' _ hne
      refine disjoint_left.2 fun x hx hx' => hne ?_
      rw [← (mem_daryChildren.1 hx).2, ← (mem_daryChildren.1 hx').2]
    have hch : ∀ w ∈ blk par ht c i, (daryChildren root par w).card = d := by
      intro w hw
      have := (mem_filter.1 hw).2
      exact T.card_daryChildren (by omega)
    rw [h, card_biUnion hdisj, sum_congr rfl hch, sum_const, ih (by omega), smul_eq_mul, pow_succ]

/-- The branches of the sites of two blocks with disjoint tops, or of one block, are disjoint. -/
theorem blk_pairwiseDisjoint (T : IsDaryTree d H root par ht) {c c' : Fin n}
    (hc : Disjoint (darySub par c) (darySub par c')) (hr : c ≠ root) (hr' : c' ≠ root) (i i' : ℕ) :
    ((blk par ht c i ∪ blk par ht c' i' : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (darySub par) := by
  have key : ∀ (b : Fin n) (j : ℕ), b ≠ root → ∀ l ∈ blk par ht b j, ∀ l' ∈ blk par ht b j, l ≠ l' →
      Disjoint (darySub par l) (darySub par l') := by
    intro b j hb l hl l' hl' hne
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    obtain ⟨-, hl'2⟩ := mem_filter.1 hl'
    refine T.disjoint_of_ht_eq hne ?_ (by omega)
    intro h
    have h1 := T.ht_le_of_mem_darySub hl1
    have h2 := T.ht_lt hb
    rw [h, T.ht_root] at h1
    omega
  have cross : ∀ l ∈ blk par ht c i, ∀ l' ∈ blk par ht c' i', Disjoint (darySub par l) (darySub par l') :=
    fun l hl l' hl' => hc.mono (darySub_subset_of_mem (mem_filter.1 hl).1)
      (darySub_subset_of_mem (mem_filter.1 hl').1)
  intro l hl l' hl' hne
  rw [mem_coe, mem_union] at hl hl'
  rcases hl with hl | hl <;> rcases hl' with hl' | hl'
  · exact key c i hr l hl l' hl' hne
  · exact cross l hl l' hl'
  · exact (cross l' hl' l hl).symm
  · exact key c' i' hr' l hl l' hl' hne

/-- A step towards the parent is a lazy step. -/
theorem step_par (T : IsDaryTree d H root par ht) (x : Fin n) :
    x = par x ∨ (treeGraph root par).Adj x (par x) := by
  by_cases h : x = root
  · left
    rw [h, T.par_root]
  · exact Or.inr (T.treeGraph_adj.2 (Or.inl ⟨h, rfl⟩))

/-- Climbing. -/
theorem reach_iterate (T : IsDaryTree d H root par ht) (k : ℕ) (x : Fin n) :
    LazyReach (treeGraph root par) k x (par^[k] x) := by
  refine ⟨fun j => par^[j] x, rfl, rfl, fun i _ => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact T.step_par _

theorem block_walk (T : IsDaryTree d H root par ht) {c c' : Fin n} (h : Link root par c c') {i i' : ℕ} {u v : Fin n}
    (hu : u ∈ blk par ht c i) (hv : v ∈ blk par ht c' i') :
    ∃ p : ℕ → Fin n, p 0 = u ∧ p (i + i' + 4) = v ∧ LazyWalk (treeGraph root par) (i + i' + 4) p ∧
      ∀ j ≤ i + i' + 4, ∀ l ∈ blk par ht c' i', l ≠ v → p j ∉ darySub par l := by
  obtain ⟨hc, hc', hdisj, p, hp0, hp4, hp, hen⟩ := h
  have hcu : par^[i] u = c := T.iterate_of_mem_blk hu
  have hcv : par^[i'] v = c' := T.iterate_of_mem_blk hv
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Fin n, w = fun j =>
      if j ≤ i then par^[j] u else if j ≤ i + 4 then p (j - i) else par^[i + i' + 4 - j] v := ⟨_, rfl⟩
  have w1 : ∀ j ≤ i, w j = par^[j] u := by
    intro j hj
    rw [hw]
    exact ite_eq_left hj
  have w2 : ∀ j, i ≤ j → j ≤ i + 4 → w j = p (j - i) := by
    intro j hj hj'
    by_cases h : j ≤ i
    · have : j = i := by omega
      rw [w1 j h, this, hcu, Nat.sub_self, hp0]
    · rw [hw]
      exact (ite_eq_right h).trans (ite_eq_left hj')
  have w3 : ∀ j, i + 4 ≤ j → w j = par^[i + i' + 4 - j] v := by
    intro j hj
    by_cases h : j ≤ i + 4
    · have : j = i + 4 := by omega
      rw [w2 j (by omega) h, this, show i + 4 - i = 4 by omega, show i + i' + 4 - (i + 4) = i' by omega, hp4, hcv]
    · rw [hw]
      exact (ite_eq_right (show ¬ j ≤ i by omega)).trans (ite_eq_right h)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [w1 0 (Nat.zero_le _)]
    rfl
  · rw [w3 _ (by omega), Nat.sub_self]
    rfl
  · intro t ht'
    by_cases h1 : t < i
    · rw [w1 t h1.le, w1 (t + 1) h1, Function.iterate_succ_apply']
      exact T.step_par _
    by_cases h2 : t < i + 4
    · rw [w2 t (by omega) h2.le, w2 (t + 1) (by omega) h2, show t + 1 - i = t - i + 1 by omega]
      exact hp _ (by omega)
    · rw [w3 t (by omega), w3 (t + 1) (by omega),
        show i + i' + 4 - t = i + i' + 4 - (t + 1) + 1 by omega, Function.iterate_succ_apply']
      rcases T.step_par (par^[i + i' + 4 - (t + 1)] v) with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  · intro j hj l hl hlv hmem
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
    have hmem' : w j ∈ darySub par c' := darySub_subset_of_mem hl1 hmem
    have hlr : l ≠ root := by
      intro h
      have h1 := T.ht_le_of_mem_darySub hl1
      have h2 := T.ht_lt hc'
      rw [h, T.ht_root] at h1
      omega
    by_cases h1 : j ≤ i
    · refine disjoint_left.1 hdisj ?_ hmem'
      rw [w1 j h1]
      exact mem_darySub.2 ⟨i - j, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h1, hcu]⟩
    by_cases h2 : j ≤ i + 4
    · rw [w2 j (by omega) h2] at hmem hmem'
      have h3 := hen (j - i) (by omega) hmem'
      rw [h3] at hmem
      have h4 := T.ht_le_of_mem_darySub hmem
      have hi' : i' = 0 := by omega
      have hl0 : par^[0] l = c' := by
        have := T.iterate_of_mem_blk hl
        rwa [hi'] at this
      rw [hi'] at hcv
      exact hlv (hl0.trans hcv.symm)
    · rw [w3 j (by omega)] at hmem
      obtain ⟨k, hk⟩ := mem_darySub.1 hmem
      rw [← Function.iterate_add_apply] at hk
      exact hlv (T.eq_of_iterate_of_ht_eq (k' := 0) hk rfl hlr (show ht l = ht v by omega))

/-- From every site there is a short walk to a site at depth at least `2` and height at least `h₀`. -/
theorem exists_near (T : IsDaryTree d H root par ht) (hd : 1 ≤ d) {h₀ : ℕ} (hH : h₀ + 2 ≤ H) (y : Fin n) :
    ∃ y', h₀ ≤ ht y' ∧ ht y' + 2 ≤ H ∧ ∃ p : ℕ → Fin n, p 0 = y ∧ p (h₀ + 2) = y' ∧
      LazyWalk (treeGraph root par) (h₀ + 2) p := by
  have hyH := T.ht_le y
  by_cases h1 : ht y < h₀
  · have h2 : ht (par^[h₀ - ht y] y) = h₀ := by
      rw [T.ht_iterate]
      omega
    exact ⟨_, h2.ge, by omega, (T.reach_iterate _ y).mono (by omega)⟩
  by_cases h2 : ht y + 2 ≤ H
  · exact ⟨y, by omega, h2, LazyReach.refl _ y⟩
  obtain ⟨u, hu⟩ : (blk par ht y (ht y + 2 - H)).Nonempty := by
    rw [← card_pos, T.card_blk (by omega)]
    exact Nat.pow_pos hd
  have h3 := (mem_filter.1 hu).2
  have h4 := T.reach_iterate (ht y + 2 - H) u
  rw [T.iterate_of_mem_blk hu] at h4
  exact ⟨u, by omega, by omega, h4.symm.mono (by omega)⟩

/-- A walk `c, m₁, m₂, m₃, c'` which stays above `c'` until it arrives gives a link. -/
theorem link_of_walk (T : IsDaryTree d H root par ht) {c c' m₁ m₂ m₃ : Fin n} (hc : c ≠ root) (hc' : c' ≠ root)
    (hdisj : Disjoint (darySub par c) (darySub par c'))
    (s1 : c = m₁ ∨ (treeGraph root par).Adj c m₁) (s2 : m₁ = m₂ ∨ (treeGraph root par).Adj m₁ m₂)
    (s3 : m₂ = m₃ ∨ (treeGraph root par).Adj m₂ m₃) (s4 : m₃ = c' ∨ (treeGraph root par).Adj m₃ c')
    (h1 : ht c' ≤ ht m₁ ∨ m₁ = c') (h2 : ht c' ≤ ht m₂ ∨ m₂ = c') (h3 : ht c' ≤ ht m₃ ∨ m₃ = c') :
    Link root par c c' := by
  have key : ∀ m, ht c' ≤ ht m ∨ m = c' → m ∈ darySub par c' → m = c' := by
    intro m h hm
    rcases h with h | h
    · obtain ⟨k, hk⟩ := mem_darySub.1 hm
      have h4 := T.ht_iterate m k
      rw [hk] at h4
      have h5 := T.ht_lt hc'
      have hk0 : k = 0 := by omega
      rwa [hk0] at hk
    · exact h
  obtain ⟨p, hp⟩ : ∃ p : ℕ → Fin n, p = fun i =>
      if i = 0 then c else if i = 1 then m₁ else if i = 2 then m₂ else if i = 3 then m₃ else c' := ⟨_, rfl⟩
  have p0 : p 0 = c := by simp [hp]
  have p1 : p 1 = m₁ := by simp [hp]
  have p2 : p 2 = m₂ := by simp [hp]
  have p3 : p 3 = m₃ := by simp [hp]
  have p4 : p 4 = c' := by simp [hp]
  refine ⟨hc, hc', hdisj, p, p0, p4, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · simpa only [zero_add, p0, p1] using s1
    · simpa only [Nat.reduceAdd, p1, p2] using s2
    · simpa only [Nat.reduceAdd, p2, p3] using s3
    · simpa only [Nat.reduceAdd, p3, p4] using s4
  · intro i hi hm
    interval_cases i
    · rw [p0] at hm
      exact absurd hm (disjoint_left.1 hdisj (mem_darySub_self c))
    · rw [p1] at hm ⊢
      exact key _ h1 hm
    · rw [p2] at hm ⊢
      exact key _ h2 hm
    · rw [p3] at hm ⊢
      exact key _ h3 hm
    · exact p4

/-- A site and a sibling of its parent are linked, in both directions. -/
theorem link_uncle (T : IsDaryTree d H root par ht) {c s : Fin n} (hc : c ≠ root) (hpc : par c ≠ root)
    (hs : s ≠ root) (hps : par s = par (par c)) (hne : s ≠ par c) : Link root par c s ∧ Link root par s c := by
  have a1 := T.ht_par c hc
  have a2 := T.ht_par (par c) hpc
  have a3 := T.ht_par s hs
  rw [hps] at a3
  have e1 : (treeGraph root par).Adj c (par c) := T.treeGraph_adj.2 (Or.inl ⟨hc, rfl⟩)
  have e2 : (treeGraph root par).Adj (par c) (par (par c)) := T.treeGraph_adj.2 (Or.inl ⟨hpc, rfl⟩)
  have e3 : (treeGraph root par).Adj s (par (par c)) := T.treeGraph_adj.2 (Or.inl ⟨hs, hps⟩)
  have hd : Disjoint (darySub par c) (darySub par s) :=
    (T.disjoint_of_ht_eq hne.symm hpc (by omega)).mono_left
      (darySub_subset_of_mem (mem_darySub_of_par_mem (mem_darySub_self _)))
  constructor
  · exact T.link_of_walk (m₁ := par c) (m₂ := par (par c)) (m₃ := s) hc hs hd (Or.inr e1) (Or.inr e2)
      (Or.inr e3.symm) (Or.inl rfl) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr rfl)
  · exact T.link_of_walk (m₁ := par (par c)) (m₂ := par c) (m₃ := c) hs hc hd.symm (Or.inr e3) (Or.inr e2.symm)
      (Or.inr e1.symm) (Or.inl rfl) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr rfl)

/-- Two different sites two levels below the root are linked. -/
theorem link_top (T : IsDaryTree d H root par ht) {a b : Fin n} (ha : ht a + 2 = H) (hb : ht b + 2 = H)
    (hne : a ≠ b) : Link root par a b := by
  have har : a ≠ root := by
    intro h
    rw [h, T.ht_root] at ha
    omega
  have hbr : b ≠ root := by
    intro h
    rw [h, T.ht_root] at hb
    omega
  have a1 := T.ht_par a har
  have b1 := T.ht_par b hbr
  have hpa : par a ≠ root := by
    intro h
    rw [h, T.ht_root] at a1
    omega
  have hpb : par b ≠ root := by
    intro h
    rw [h, T.ht_root] at b1
    omega
  have a2 := T.ht_par (par a) hpa
  have b2 := T.ht_par (par b) hpb
  have hg : par (par a) = par (par b) := by
    rw [(T.ht_eq_iff (par (par a))).1 (by omega), (T.ht_eq_iff (par (par b))).1 (by omega)]
  have e1 : (treeGraph root par).Adj a (par a) := T.treeGraph_adj.2 (Or.inl ⟨har, rfl⟩)
  have e2 : (treeGraph root par).Adj (par a) (par (par a)) := T.treeGraph_adj.2 (Or.inl ⟨hpa, rfl⟩)
  have e3 : (treeGraph root par).Adj (par b) (par (par a)) := T.treeGraph_adj.2 (Or.inl ⟨hpb, hg.symm⟩)
  have e4 : (treeGraph root par).Adj b (par b) := T.treeGraph_adj.2 (Or.inl ⟨hbr, rfl⟩)
  exact T.link_of_walk (m₁ := par a) (m₂ := par (par a)) (m₃ := par b) har hbr
    (T.disjoint_of_ht_eq hne har (by omega)) (Or.inr e1) (Or.inr e2) (Or.inr e3.symm) (Or.inr e4.symm)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

/-- A map that climbs one level along a link, as long as this stays two levels below the root. -/
theorem exists_climb (T : IsDaryTree d H root par ht) (hd : 2 ≤ d) :
    ∃ g : Fin n → Fin n, ∀ c, ht c + 3 ≤ H →
      ht (g c) = ht c + 1 ∧ Link root par c (g c) ∧ Link root par (g c) c := by
  have key : ∀ c, ∃ s, ht c + 3 ≤ H → ht s = ht c + 1 ∧ Link root par c s ∧ Link root par s c := by
    intro c
    by_cases h : ht c + 3 ≤ H
    swap
    · exact ⟨c, fun h' => absurd h' h⟩
    have hc : c ≠ root := by
      intro e
      rw [e, T.ht_root] at h
      omega
    have a1 := T.ht_par c hc
    have hpc : par c ≠ root := by
      intro e
      rw [e, T.ht_root] at a1
      omega
    have a2 := T.ht_par (par c) hpc
    obtain ⟨s, hs, hne⟩ : ∃ s ∈ daryChildren root par (par (par c)), s ≠ par c := by
      refine exists_mem_ne ?_ _
      rw [T.card_daryChildren (by omega)]
      omega
    have a3 := T.ht_child hs
    obtain ⟨hsr, hps⟩ := mem_daryChildren.1 hs
    exact ⟨s, fun _ => ⟨by omega, T.link_uncle hc hpc hsr hps hne⟩⟩
  choose g hg using key
  exact ⟨g, hg⟩

/-- Iterating the climbing map from a site at depth at least `2`. -/
theorem climb_iterate {g : Fin n → Fin n}
    (hg : ∀ c, ht c + 3 ≤ H → ht (g c) = ht c + 1 ∧ Link root par c (g c) ∧ Link root par (g c) c)
    (y : Fin n) (k : ℕ) (hk : k ≤ H - 2 - ht y) :
    ht (g^[k] y) = ht y + k ∧
      ∀ j, k = j + 1 → Link root par (g^[j] y) (g^[k] y) ∧ Link root par (g^[k] y) (g^[j] y) := by
  induction k with
  | zero => exact ⟨rfl, fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨h1, -⟩ := ih (by omega)
    obtain ⟨h2, h3⟩ := hg (g^[k] y) (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨by omega, fun j hj => ?_⟩
    obtain rfl : k = j := by omega
    exact h3

/-- Any number `m ≥ 2` of links leads from any site two levels below the root to any other. -/
theorem exists_wait (T : IsDaryTree d H root par ht) (hd : 2 ≤ d) (hH : 2 ≤ H) {m : ℕ} (hm : 2 ≤ m)
    {α β : Fin n} (hα : ht α + 2 = H) (hβ : ht β + 2 = H) :
    ∃ z : ℕ → Fin n, z 0 = α ∧ z m = β ∧ (∀ j ≤ m, ht (z j) + 2 = H) ∧
      ∀ j < m, Link root par (z j) (z (j + 1)) := by
  have hcard : 4 ≤ (blk par ht root 2).card := by
    rw [T.card_blk (by rw [T.ht_root]; exact hH)]
    exact Nat.pow_le_pow_left hd 2
  have h2 : 1 < (blk par ht root 2 \ {α, β}).card := by
    have h3 := le_card_sdiff {α, β} (blk par ht root 2)
    have h4 : ({α, β} : Finset (Fin n)).card ≤ 2 := card_le_two
    omega
  obtain ⟨γ, hγ, δ, hδ, hγδ⟩ := one_lt_card.1 h2
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hγ hδ
  have hht : ∀ u ∈ blk par ht root 2, ht u + 2 = H := by
    intro u hu
    have := (mem_filter.1 hu).2
    rwa [T.ht_root] at this
  obtain ⟨z, hz⟩ : ∃ z : ℕ → Fin n, z = fun j =>
      if j = 0 then α else if j = m then β else if j % 2 = 1 then γ else δ := ⟨_, rfl⟩
  have z0 : z 0 = α := by simp [hz]
  have zm : z m = β := by
    simp [hz, show m ≠ 0 by omega]
  have zmid : ∀ j, j ≠ 0 → j ≠ m → z j = if j % 2 = 1 then γ else δ := by
    intro j h0 h1
    simp [hz, h0, h1]
  have hzht : ∀ j, ht (z j) + 2 = H := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, z0, hα]
    by_cases h1 : j = m
    · rw [h1, zm, hβ]
    rw [zmid j h0 h1]
    split_ifs
    · exact hht γ hγ.1
    · exact hht δ hδ.1
  refine ⟨z, z0, zm, fun j _ => hzht j, fun j hj => T.link_top (hzht j) (hzht (j + 1)) ?_⟩
  by_cases h0 : j = 0
  · rw [h0, z0, zmid (0 + 1) (by omega) (by omega)]
    exact Ne.symm hγ.2.1
  by_cases h1 : j + 1 = m
  · rw [h1, zm, zmid j h0 (by omega)]
    split_ifs
    · exact hγ.2.2
    · exact hδ.2.2
  rw [zmid j h0 (by omega), zmid (j + 1) (by omega) h1]
  split_ifs with a b b
  · omega
  · exact hγδ
  · exact hγδ.symm
  · omega

theorem exists_route (T : IsDaryTree d H root par ht) (hd : 2 ≤ d) {h₀ N : ℕ} (hN : 2 * H ≤ N) {y x : Fin n}
    (hy0 : h₀ ≤ ht y) (hy : ht y + 2 ≤ H) (hx0 : h₀ ≤ ht x) (hx : ht x + 2 ≤ H) :
    ∃ c : ℕ → Fin n, c 0 = y ∧ (∀ j < N, Link root par (c j) (c (j + 1))) ∧ Link root par (c N) x ∧
      ∀ j ≤ N, min (h₀ + min j (N - j)) (H - 2) ≤ ht (c j) := by
  obtain ⟨g, hg⟩ := T.exists_climb hd
  obtain ⟨a, ha⟩ : ∃ a, a = H - 2 - ht y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = H - 2 - ht x := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = N + 1 - a - b := ⟨_, rfl⟩
  have hgy := climb_iterate hg y
  have hgx := climb_iterate hg x
  obtain ⟨z, hz0, hzm, hzht, hzl⟩ := T.exists_wait hd (by omega : 2 ≤ H) (m := m) (by omega)
    (α := g^[a] y) (β := g^[b] x) (by rw [(hgy a (by omega)).1]; omega) (by rw [(hgx b (by omega)).1]; omega)
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → Fin n, c = fun j =>
      if j ≤ a then g^[j] y else if j < a + m then z (j - a) else g^[N + 1 - j] x := ⟨_, rfl⟩
  have c1 : ∀ j ≤ a, c j = g^[j] y := by
    intro j hj
    rw [hcdef]
    exact ite_eq_left hj
  have c2 : ∀ j, a ≤ j → j ≤ a + m → c j = z (j - a) := by
    intro j hj hj'
    by_cases h1 : j ≤ a
    · have : j = a := by omega
      rw [c1 j h1, this, Nat.sub_self, hz0]
    by_cases h2 : j < a + m
    · rw [hcdef]
      exact (ite_eq_right h1).trans (ite_eq_left h2)
    · have e1 : c j = g^[N + 1 - j] x := by
        rw [hcdef]
        exact (ite_eq_right h1).trans (ite_eq_right h2)
      rw [e1, show N + 1 - j = b by omega, show j - a = m by omega, hzm]
  have c3 : ∀ j, a + m ≤ j → c j = g^[N + 1 - j] x := by
    intro j hj
    by_cases h : j ≤ a + m
    · have : j = a + m := by omega
      rw [c2 j (by omega) h, this, Nat.add_sub_cancel_left, hzm, show N + 1 - (a + m) = b by omega]
    · rw [hcdef]
      exact (ite_eq_right (show ¬ j ≤ a by omega)).trans (ite_eq_right (show ¬ j < a + m by omega))
  have link : ∀ j < N + 1, Link root par (c j) (c (j + 1)) := by
    intro j hj
    by_cases h1 : j < a
    · rw [c1 j h1.le, c1 (j + 1) h1]
      exact ((hgy (j + 1) (by omega)).2 j rfl).1
    by_cases h2 : j < a + m
    · rw [c2 j (by omega) h2.le, c2 (j + 1) (by omega) h2, show j + 1 - a = j - a + 1 by omega]
      exact hzl _ (by omega)
    · rw [c3 j (by omega), c3 (j + 1) (by omega), show N + 1 - (j + 1) = N - j by omega,
        show N + 1 - j = N - j + 1 by omega]
      exact ((hgx (N - j + 1) (by omega)).2 (N - j) rfl).2
  refine ⟨c, ?_, fun j hj => link j (by omega), ?_, ?_⟩
  · rw [c1 0 (Nat.zero_le _)]
    rfl
  · have h := link N (by omega)
    rwa [c3 (N + 1) (by omega), Nat.sub_self] at h
  · intro j hj
    by_cases h1 : j ≤ a
    · rw [c1 j h1, (hgy j (by omega)).1]
      omega
    by_cases h2 : j < a + m
    · rw [c2 j (by omega) h2.le]
      have := hzht (j - a) (by omega)
      omega
    · rw [c3 j (by omega), (hgx (N + 1 - j) (by omega)).1]
      omega

/-- Lazy walks reverse. -/
theorem exists_walk (T : IsDaryTree d H root par ht) (x y : Fin n) {L : ℕ} (hL : 2 * H ≤ L) :
    ∃ p : ℕ → Fin n, p 0 = x ∧ p L = y ∧ LazyWalk (treeGraph root par) L p := by
  have key : ∀ z, LazyReach (treeGraph root par) H z root := by
    intro z
    obtain ⟨k, hk, hz⟩ := T.exists_ht_add_eq z
    have h := T.reach_iterate k z
    rw [hz] at h
    exact h.mono (by omega)
  exact ((key x).trans (key y).symm).mono (by omega)

end IsDaryTree

end StrongDesign

end
