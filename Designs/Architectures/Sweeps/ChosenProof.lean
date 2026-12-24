import Architectures.Sweeps.ChosenTiles
import Architectures.Expander.Tiles
import Architectures.Expander.Quotient
import StrongDesign.Core.Proof
import StrongDesign.ProofMeasurable
import StrongKDesign.Bridge2

/-!
# Two-copy mixing with a predetermined schedule, any bounded degree

Proofs of `TwoDesignChosen` and `ChosenSchedule` (`ChosenStatement.lean`). A spanning tree of `G` is cut
into connected tiles of between `r` and `(Δ+1) r` sites, the edges of the tile graph are coloured with `2 d + 1`
colours, `d = Δ (Δ+1) r`, and one round runs, for each colour in turn and in parallel over its tile pairs, a fixed
number of sweeps of all edges of `G` inside the union
of the two tiles. If `n ≤ 2 (Δ+1) r`, one block of all sites is used instead. `r` depends only on `q` and `Δ`.

The round is repeated `O (diam G + log (n / ε))` times. Two queries in the same direction are covered by
`connectivityWindows` (each repetition is connected), mixed queries by `influenceUpper` and the voter estimate of
`exists_round` (both from `StrongDesign/CoreStatement.lean`).

## Main results

* `exists_round`: a round of at most `H(q, Δ)` layers whose repetitions, in either order, take the voter model from one
  site to consensus except with probability `2 a^{diam G} ρ^t`.
* `twoDesignChosen : TwoDesignChosen`: the strong 2-design.
* `chosenSchedule : ChosenSchedule`: the same as bounds on the strong `2`-error and the `(1,1)` error.
-/

open Finset

noncomputable section

namespace StrongKDesign.Chosen

open StrongDesign StrongDesign.Coins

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

theorem spans_blockEdges {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : Finset (Fin n)} (hB : ConnIn G B) :
    Spans (blockEdges G B) B := by
  intro D h0 h1
  obtain ⟨x, hxD, hxB⟩ := not_disjoint_iff.1 h0
  obtain ⟨y, hyB, hyD⟩ := not_subset.1 h1
  obtain ⟨p⟩ := hB x hxB y hyB
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑D : Set (Fin n)) (by simpa using hxD) (by simpa using hyD)
  obtain ⟨hu, hv, hadj⟩ := restrG_adj.1 d.adj
  obtain ⟨e, he, hs⟩ := exists_blockEdge hadj hu hv
  refine ⟨e, he, ?_⟩
  have h1 : d.fst ∈ D := by simpa using hd1
  have h2 : d.snd ∉ D := by simpa using hd2
  unfold edgeSym at hs
  rcases Sym2.eq_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a ▸ h1, b ▸ h2⟩
  · exact Or.inr ⟨a ▸ h2, b ▸ h1⟩

theorem connIn_pair {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)} (hA : ConnIn G A) (hB : ConnIn G B)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∈ B) (h : G.Adj a b) : ConnIn G (A ∪ B) := by
  have mono : ∀ C : Finset (Fin n), C ⊆ A ∪ B → ∀ x y, (restrG G C).Reachable x y → (restrG G (A ∪ B)).Reachable x y :=
    fun C hC x y r => r.mono fun u v huv => by
      rw [restrG_adj] at huv ⊢
      exact ⟨hC huv.1, hC huv.2.1, huv.2.2⟩
  have key : ∀ x ∈ A ∪ B, (restrG G (A ∪ B)).Reachable x a := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact mono A subset_union_left _ _ (hA x hx a ha)
    · have hab : (restrG G (A ∪ B)).Adj b a := ⟨mem_union_right _ hb, mem_union_left _ ha, h.symm⟩
      exact (mono B subset_union_right _ _ (hB x hx b hb)).trans hab.reachable
  intro x hx y hy
  exact (key x hx).trans (key y hy).symm

/-- `k` copies of `N` sweeps of `T`. -/
def blockGates (N k : ℕ) (T : List (Edge n)) : List (Edge n) := (List.replicate k (sweeps N T)).flatten

theorem blockGates_reverse (N k : ℕ) (T : List (Edge n)) : (blockGates N k T).reverse = blockGates N k T.reverse := by
  simp [blockGates, sweeps, List.reverse_flatten]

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

/-- The parameters of the construction, chosen from `q` and `Δ`. -/
structure Params (q Δ : ℕ) where
  r : ℕ
  k : ℕ
  two_le_r : 2 ≤ r
  one_le_k : 1 ≤ k
  small : 4 * (2 * (Δ * (Δ + 1) * r : ℕ) + 1 : ℝ) * (1 / (q : ℝ) ^ 2) ^ r ≤ 1
  iter : (1 - coefP q ^ (2 * (Δ + 1) * r * (2 * (Δ + 1) * r * (2 * (Δ + 1) * r)))) ^ k ≤ (1 / (q : ℝ) ^ 2) ^ r

theorem exists_params (q Δ : ℕ) (hq : 2 ≤ q) : Nonempty (Params q Δ) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set x : ℝ := 1 / (q : ℝ) ^ 2 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    rw [hx, div_lt_one (by positivity)]; nlinarith
  have h1 : Filter.Tendsto (fun r : ℕ => 8 * (Δ * (Δ + 1) : ℕ) * ((r : ℝ) * x ^ r) + 4 * x ^ r) Filter.atTop
      (nhds (8 * (Δ * (Δ + 1) : ℕ) * 0 + 4 * 0)) :=
    ((tendsto_self_mul_const_pow_of_lt_one hx0.le hx1).const_mul _).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hx0.le hx1).const_mul _)
  rw [mul_zero, mul_zero, add_zero] at h1
  obtain ⟨r, hr1, hr2⟩ := ((h1.eventually_le_const one_pos).and (Filter.eventually_ge_atTop 2)).exists
  set len := 2 * (Δ + 1) * r * (2 * (Δ + 1) * r * (2 * (Δ + 1) * r)) with hlen
  have hp : 0 < coefP q := by
    unfold coefP
    have : (0 : ℝ) < q := by linarith
    positivity
  have hη : 0 < coefP q ^ len := pow_pos hp _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos hx0 r) (show 1 - coefP q ^ len < 1 by linarith)
  have h0 : 0 ≤ 1 - coefP q ^ len := sub_nonneg.2 (pow_le_one₀ (coefP_nonneg q) (coefP_le_one q))
  refine ⟨⟨r, k + 1, hr2, by omega, ?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) hr1
    push_cast; ring
  · rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg h0 _) (by linarith)).trans hk.le

namespace Params

variable {q Δ : ℕ} (P : Params q Δ)

def d : ℕ := Δ * (Δ + 1) * P.r

def N : ℕ := 2 * (Δ + 1) * P.r

/-- The number of layers given to one block. -/
def h : ℕ := P.k * (P.N * (P.N * P.N))

def x (_ : Params q Δ) : ℝ := 1 / (q : ℝ) ^ 2

def p : ℝ := 1 - 2 * P.x ^ P.r

theorem one_le_d (hΔ : 1 ≤ Δ) : 1 ≤ P.d := by
  have h1 : 0 < P.r := by have := P.two_le_r; omega
  have h2 : 0 < Δ := hΔ
  unfold d
  exact Nat.mul_pos (Nat.mul_pos h2 (Nat.succ_pos Δ)) h1

theorem one_le_N : 1 ≤ P.N := by
  have h1 : 0 < P.r := by have := P.two_le_r; omega
  unfold N
  exact Nat.mul_pos (Nat.mul_pos two_pos (Nat.succ_pos Δ)) h1

theorem x_nonneg : 0 ≤ P.x := by unfold x; positivity

theorem x_le (hq : 2 ≤ q) : P.x ≤ 1 / 4 := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem pow_r_le (hq : 2 ≤ q) : P.x ^ P.r ≤ 1 / 16 := by
  refine (pow_le_pow_of_le_one P.x_nonneg (by linarith [P.x_le hq]) P.two_le_r).trans ?_
  have := pow_le_pow_left₀ P.x_nonneg (P.x_le hq) 2
  refine this.trans_eq ?_
  norm_num

theorem small' : 4 * (2 * (P.d : ℝ) + 1) * P.x ^ P.r ≤ 1 := P.small

theorem p_le : P.p ≤ 1 := by
  have := pow_nonneg P.x_nonneg P.r
  unfold p; linarith

theorem p_gap : 1 / 2 ≤ P.p - (2 * P.d : ℝ) * (1 - P.p) := by
  have := P.small'
  unfold p; linarith

theorem p_deg : (P.d : ℝ) * (1 - P.p) ≤ 1 / 4 := by
  have h1 := P.small'
  have h2 := pow_nonneg P.x_nonneg P.r
  unfold p; linarith

/-- The two properties of a block that the drift uses. -/
theorem block_props (hq : 2 ≤ q) {B : Finset (Fin n)} {T : List (Edge n)} (hT : InB B T) (hs : Spans T B)
    (hB : B.card ≤ P.N) (hlen : T.length ≤ P.N * P.N) (D : Finset (Fin n)) :
    (P.r ≤ (D ∩ B).card →
      P.p ≤ ex q (blockGates P.N P.k T) D (fun D' => if B ⊆ D' then 1 else 0)) ∧
    (¬ Disjoint D B → 1 / 2 ≤ ex q (blockGates P.N P.k T) D (fun D' => if B ⊆ D' then 1 else 0)) := by
  have h := block_fill hq hT hs hB (length_sweeps_le hlen) P.k D
  have hk : (1 - coefP q ^ (P.N * (P.N * P.N))) ^ P.k ≤ P.x ^ P.r := P.iter
  have hx1 : P.x ≤ 1 := by linarith [P.x_le hq]
  refine ⟨fun hr => ?_, fun hne => ?_⟩
  · have h1 : mg q B D ≤ P.x ^ P.r := pow_le_pow_of_le_one P.x_nonneg hx1 hr
    unfold p blockGates
    linarith
  · have h1 : mg q B D ≤ P.x := by
      have : 1 ≤ (D ∩ B).card := by
        obtain ⟨y, hy, hyB⟩ := not_disjoint_iff.1 hne
        exact card_pos.2 ⟨y, mem_inter.2 ⟨hy, hyB⟩⟩
      exact (pow_le_pow_of_le_one P.x_nonneg hx1 this).trans_eq (pow_one _)
    have := P.x_le hq
    have := P.pow_r_le hq
    unfold blockGates
    linarith

end Params

/-! ## Colouring the tile pairs -/

theorem exists_colouring {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hR : ∀ a b, R a b → R b a) (K : ℕ) (hK : 0 < K) (F : Finset α)
    (hdeg : ∀ f ∈ F, (F.filter fun g => R f g ∧ g ≠ f).card < K) :
    ∃ c : α → Fin K, ∀ f ∈ F, ∀ g ∈ F, f ≠ g → R f g → c f ≠ c g := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hK⟩, by simp⟩
  | insert a F ha ih =>
    obtain ⟨c, hc⟩ := ih fun f hf => lt_of_le_of_lt
      (card_le_card (filter_subset_filter _ (subset_insert _ _))) (hdeg f (mem_insert_of_mem hf))
    have hfree : ∃ col : Fin K, col ∉ (F.filter fun g => R a g).image c := by
      by_contra h
      push Not at h
      have h1 : (univ : Finset (Fin K)) ⊆ (F.filter fun g => R a g).image c := fun x _ => h x
      have h2 := (card_le_card h1).trans card_image_le
      rw [card_univ, Fintype.card_fin] at h2
      have h3 : (F.filter fun g => R a g) ⊆ (insert a F).filter fun g => R a g ∧ g ≠ a := by
        intro g hg
        rw [mem_filter] at hg ⊢
        exact ⟨mem_insert_of_mem hg.1, hg.2, fun e => ha (e ▸ hg.1)⟩
      exact absurd (h2.trans (card_le_card h3)) (not_le.2 (hdeg a (mem_insert_self _ _)))
    obtain ⟨col, hcol⟩ := hfree
    have new : ∀ g ∈ F, R a g → col ≠ c g := fun g hg h e =>
      hcol (mem_image.2 ⟨g, mem_filter.2 ⟨hg, h⟩, e.symm⟩)
    have old : ∀ g ∈ F, g ≠ a := fun g hg e => ha (e ▸ hg)
    refine ⟨Function.update c a col, fun f hf g hg hne h => ?_⟩
    rcases mem_insert.1 hf with rfl | hf' <;> rcases mem_insert.1 hg with rfl | hg'
    · exact absurd rfl hne
    · rw [Function.update_self, Function.update_of_ne (old g hg')]
      exact new g hg' h
    · rw [Function.update_self, Function.update_of_ne (old f hf')]
      exact (new f hf' (hR _ _ h)).symm
    · rw [Function.update_of_ne (old f hf'), Function.update_of_ne (old g hg')]
      exact hc f hf' g hg' hne h

theorem shuf_flatMap {α : Type*} (l : List α) {f g : α → List (Edge n)} (h : ∀ a ∈ l, Shuf (f a) (g a)) :
    Shuf (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a (by simp)).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem ex_shuf_replicate {l l' : List (Edge n)} (h : Shuf l l') (t : ℕ) (V : Finset (Fin n)) :
    ex q (List.replicate t l).flatten V notAbs = ex q (List.replicate t l').flatten V notAbs :=
  ex_shuf (h.flatten_replicate t) V _

/-! ## The round -/

/-- What one round has to satisfy. -/
def GoodRound (q H : ℕ) (A ρ : ℝ) (G : SimpleGraph (Fin n)) (Ls : List (List (Edge n))) : Prop :=
  Ls.length ≤ H ∧ (∀ M ∈ Ls, M.Pairwise GateDisjoint) ∧ (∀ e ∈ Ls.flatten, G.Adj e.1.1 e.1.2) ∧
    CoversG G Ls.flatten ∧ ∀ (t : ℕ) (y : Fin n),
      ex q (List.replicate t Ls.flatten).flatten {y} notAbs ≤ 2 * A ^ G.diam * ρ ^ t ∧
      ex q (List.replicate t Ls.flatten.reverse).flatten {y} notAbs ≤ 2 * A ^ G.diam * ρ ^ t

/-- Small graphs: one block of all sites. -/
theorem round_small {Δ : ℕ} (P : Params q Δ) (hq : 2 ≤ q) (hΔ : 1 ≤ Δ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : n ≤ P.N) :
    ∃ Ls, GoodRound q ((2 * P.d + 1) * P.h) (2 * P.d : ℝ) (tileRho P.d) G Ls := by
  set T := blockEdges G univ with hT
  set W := blockGates P.N P.k T with hW
  have hcard : (univ : Finset (Fin n)).card ≤ P.N := by simpa using hn
  have hTlen : T.length ≤ P.N * P.N := length_blockEdges G hcard
  have hconn : ConnIn G univ := by
    intro x _ y _
    exact (hG.preconnected x y).mono fun u v h => ⟨mem_univ _, mem_univ _, h⟩
  have hspan : Spans T univ := spans_blockEdges hconn
  have hflat : (W.map fun e => [e]).flatten = W := by
    induction W with
    | nil => rfl
    | cons e W ih => simp [ih]
  have hmem : ∀ e, e ∈ W ↔ e ∈ T := fun e => mem_blockGates P.one_le_N P.one_le_k
  have hd := P.one_le_d hΔ
  have hρ := tileRho_bounds hd
  have hρ0 : 0 ≤ tileRho P.d := by linarith [hρ.1]
  have tail : ∀ T' : List (Edge n), InB univ T' → Spans T' univ → T'.length ≤ P.N * P.N → ∀ (t : ℕ) (y : Fin n),
      ex q (List.replicate t (blockGates P.N P.k T')).flatten {y} notAbs ≤
        2 * (2 * P.d : ℝ) ^ G.diam * tileRho P.d ^ t := by
    intro T' hin hsp hlen t y
    have hunf : (notAbs : Finset (Fin n) → ℝ) = unf univ := by
      funext D
      unfold notAbs unf Absorbed
      simp [univ_subset_iff, disjoint_iff_inter_eq_empty]
    have one : ∀ D, ex q (blockGates P.N P.k T') D notAbs ≤ tileRho P.d * notAbs D := by
      intro D
      rw [hunf]
      refine (ex_unf_iter hin hsp hcard (length_sweeps_le hlen) P.k D).trans
        (mul_le_mul_of_nonneg_right ?_ (unf_nonneg _ _))
      have h1 : (1 - coefP q ^ (P.N * (P.N * P.N))) ^ P.k ≤ P.x ^ P.r := P.iter
      linarith [P.pow_r_le hq, hρ.1]
    have it : ∀ t D, ex q (List.replicate t (blockGates P.N P.k T')).flatten D notAbs ≤
        tileRho P.d ^ t * notAbs D := by
      intro t
      induction t with
      | zero => intro D; simp
      | succ t ih =>
        intro D
        rw [List.replicate_succ, List.flatten_cons, ex_append]
        refine (ex_mono _ _ _ ih).trans ?_
        rw [ex_smul, pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (one D) (pow_nonneg hρ0 _)
    refine (it t {y}).trans ?_
    have h1 : notAbs ({y} : Finset (Fin n)) ≤ 1 := by unfold notAbs; split_ifs <;> norm_num
    have h2 : (1 : ℝ) ≤ (2 * P.d : ℝ) ^ G.diam := by
      refine one_le_pow₀ ?_
      have : (1 : ℝ) ≤ P.d := by exact_mod_cast hd
      linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans (by linarith)) (pow_nonneg hρ0 _)
  refine ⟨W.map fun e => [e], ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map]
    refine (length_blockGates_le hTlen).trans ?_
    exact Nat.le_mul_of_pos_left _ (by omega)
  · intro M hM
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hM
    exact List.pairwise_singleton _ _
  · intro e he
    rw [hflat, hmem] at he
    exact (mem_blockEdges.1 he).2.1
  · intro x y hxy
    obtain ⟨e, he, hs⟩ := exists_blockEdge (B := univ) hxy (mem_univ _) (mem_univ _)
    exact ⟨e, by rw [hflat, hmem]; exact he, hs⟩
  · intro t y
    rw [hflat]
    refine ⟨tail T (inB_blockEdges _ _) hspan hTlen t y, ?_⟩
    rw [hW, blockGates_reverse]
    refine tail T.reverse (fun e he => inB_blockEdges _ _ e (List.mem_reverse.1 he)) (fun D h0 h1 => ?_)
      (by simpa using hTlen) t y
    obtain ⟨e, he, hc⟩ := hspan D h0 h1
    exact ⟨e, List.mem_reverse.2 he, hc⟩

/-- Large graphs: tiles. -/
theorem round_large {Δ : ℕ} (P : Params q Δ) (hq : 2 ≤ q) (hΔ : 1 ≤ Δ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) (hn : P.N < n) :
    ∃ Ls, GoodRound q ((2 * P.d + 1) * P.h) (2 * P.d : ℝ) (tileRho P.d) G Ls := by
  classical
  have hr := P.two_le_r
  have hNr : (Δ + 1) * P.r ≤ P.N := by
    unfold Params.N; rw [mul_assoc]; omega
  have hDL : DegLe G Δ := by
    intro v
    rw [← SimpleGraph.neighborFinset_eq_filter]
    exact hdeg v
  have hrn : P.r ≤ n := by
    have : P.r ≤ (Δ + 1) * P.r := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨t, V, hconn, hlow, hhigh, hdisj, hcov⟩ := exists_tiles hG hDL (by omega : 1 ≤ P.r) hrn
  have hne : ∀ i, (V i).Nonempty := fun i => card_pos.1 (by have := hlow i; omega)
  set H := quotGraph G V with hH
  have hHc : H.Connected := quotGraph_connected hG hdisj hne hcov
  choose f hf using hcov
  have hf' : ∀ x i, x ∈ V i → f x = i := fun x i h => quotTile_unique hdisj (hf x) h
  have ht2 : Nontrivial (Fin t) := by
    rw [Fin.nontrivial_iff_two_le]
    by_contra h
    have h0 : 0 < t := Fin.pos (f ⟨0, by omega⟩)
    have h1 : (univ : Finset (Fin n)) ⊆ V ⟨0, h0⟩ := by
      intro x _
      have : f x = ⟨0, h0⟩ := by
        apply Fin.ext
        have := (f x).isLt
        simp only; omega
      exact this ▸ hf x
    have h2 := (card_le_card h1).trans (hhigh _)
    rw [card_univ, Fintype.card_fin] at h2
    omega
  -- tile degree
  have htdeg : ∀ i, (univ.filter fun j => H.Adj i j).card ≤ P.d := by
    intro i
    have hsub : (univ.filter fun j => H.Adj i j) ⊆ (V i).biUnion fun x => (G.neighborFinset x).image f := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      obtain ⟨-, x, hx, y, hy, hxy⟩ := hj
      exact mem_biUnion.2 ⟨x, hx, mem_image.2 ⟨y, by simpa using hxy, hf' y j hy⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ Δ fun x _ => card_image_le.trans (hdeg x)).trans ?_
    rw [smul_eq_mul]
    refine (Nat.mul_le_mul_right Δ (hhigh i)).trans_eq ?_
    unfold Params.d; ring
  -- the tile pairs
  set F : Finset (Fin t × Fin t) := univ.filter fun g => g.1 < g.2 ∧ H.Adj g.1 g.2 with hF
  have hFmem : ∀ g, g ∈ F ↔ g.1 < g.2 ∧ H.Adj g.1 g.2 := fun g => by simp [hF]
  have hFdeg : ∀ i, (F.filter fun g => g.1 = i ∨ g.2 = i).card ≤ P.d := by
    intro i
    refine le_trans (card_le_card_of_injOn (t := univ.filter fun j => H.Adj i j)
      (fun g => if g.1 = i then g.2 else g.1) (fun g hg => ?_) (fun g hg g' hg' e => ?_)) (htdeg i)
    · simp only [coe_filter, Set.mem_ofPred_eq, hFmem] at hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      by_cases h : g.1 = i
      · rw [ite_eq_left h]; exact h ▸ hg.1.2
      · rw [ite_eq_right h]; exact (hg.2.resolve_left h) ▸ hg.1.2.symm
    · simp only [coe_filter, Set.mem_ofPred_eq, hFmem] at hg hg'
      have hlt := hg.1.1
      have hlt' := hg'.1.1
      by_cases h : g.1 = i <;> by_cases h' : g'.1 = i <;> simp only [h, h', ite_true, ite_false] at e
      · exact Prod.ext (h.trans h'.symm) e
      · have h2 := hg'.2.resolve_left h'
        rw [h] at hlt; rw [h2, ← e] at hlt'
        exact absurd hlt (not_lt.2 hlt'.le)
      · have h2 := hg.2.resolve_left h
        rw [h'] at hlt'; rw [h2, e] at hlt
        exact absurd hlt (not_lt.2 hlt'.le)
      · exact Prod.ext e ((hg.2.resolve_left h).trans (hg'.2.resolve_left h').symm)
  -- colours
  have hsymm : ∀ a b : Fin t × Fin t, TileRound.Meet a b → TileRound.Meet b a := by
    rintro a b (h | h | h | h)
    exacts [Or.inl h.symm, Or.inr (Or.inr (Or.inl h.symm)), Or.inr (Or.inl h.symm), Or.inr (Or.inr (Or.inr h.symm))]
  obtain ⟨col, hcol⟩ := exists_colouring (TileRound.Meet (t := t)) hsymm (2 * P.d + 1) (by omega) F (by
    intro g hg
    have hsub : (F.filter fun g' => TileRound.Meet g g' ∧ g' ≠ g) ⊆
        (F.filter fun f => f.1 = g.1 ∨ f.2 = g.1) ∪ (F.filter fun f => f.1 = g.2 ∨ f.2 = g.2) := by
      intro f hfm
      have hfm' := mem_filter.1 hfm
      refine mem_union.2 ?_
      rcases hfm'.2.1 with h | h | h | h
      exacts [Or.inl (mem_filter.2 ⟨hfm'.1, Or.inl h.symm⟩), Or.inl (mem_filter.2 ⟨hfm'.1, Or.inr h.symm⟩),
        Or.inr (mem_filter.2 ⟨hfm'.1, Or.inl h.symm⟩), Or.inr (mem_filter.2 ⟨hfm'.1, Or.inr h.symm⟩)]
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := hFdeg g.1
    have h3 := hFdeg g.2
    omega)
  set Fc : Fin (2 * P.d + 1) → List (Fin t × Fin t) := fun c => (F.filter fun g => col g = c).toList with hFc
  set Pl : List (Fin t × Fin t) := (List.finRange (2 * P.d + 1)).flatMap Fc with hPl
  have hFcmem : ∀ c g, g ∈ Fc c ↔ g ∈ F ∧ col g = c := fun c g => by simp [hFc]
  have hPlmem : ∀ g, g ∈ Pl ↔ g ∈ F := by
    intro g
    simp only [hPl, List.mem_flatMap, List.mem_finRange, true_and, hFcmem]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
  have hPlnd : Pl.Nodup := by
    rw [hPl, List.nodup_flatMap]
    refine ⟨fun c _ => nodup_toList _, (List.nodup_finRange _).imp fun {a b} hab => ?_⟩
    intro g ha hb
    exact hab (((hFcmem _ _).1 ha).2.symm.trans ((hFcmem _ _).1 hb).2)
  have hPlfin : Pl.toFinset = F := by
    ext g; rw [List.mem_toFinset, hPlmem]
  set W : Fin t × Fin t → List (Edge n) := fun g => blockGates P.N P.k (blockEdges G (V g.1 ∪ V g.2)) with hW
  -- facts on one block
  have hBcard : ∀ g : Fin t × Fin t, (V g.1 ∪ V g.2).card ≤ P.N := by
    intro g
    refine (card_union_le _ _).trans ((Nat.add_le_add (hhigh _) (hhigh _)).trans_eq ?_)
    unfold Params.N; ring
  have hBconn : ∀ g ∈ F, ConnIn G (V g.1 ∪ V g.2) := by
    intro g hg
    obtain ⟨-, x, hx, y, hy, hxy⟩ := ((hFmem g).1 hg).2
    exact connIn_pair (hconn _) (hconn _) hx hy hxy
  have hWin : ∀ g, InB (V g.1 ∪ V g.2) (W g) := fun g =>
    inB_flatten_replicate (inB_flatten_replicate (inB_blockEdges _ _) _) _
  have hWmem : ∀ g e, e ∈ W g ↔ e ∈ blockEdges G (V g.1 ∪ V g.2) := fun g e =>
    mem_blockGates P.one_le_N P.one_le_k
  have hWlen : ∀ g, (W g).length ≤ P.h := fun g => length_blockGates_le (length_blockEdges G (hBcard g))
  have hd := P.one_le_d hΔ
  -- a round, for any ordering of the pairs and of the edges inside a block
  have tail : ∀ (Q : List (Fin t × Fin t)) (T : Fin t × Fin t → List (Edge n)), Q.Nodup → (∀ g, g ∈ Q ↔ g ∈ F) →
      (∀ g e, e ∈ T g ↔ e ∈ blockEdges G (V g.1 ∪ V g.2)) → (∀ g, (T g).length ≤ P.N * P.N) →
      ∀ (s : ℕ) (y : Fin n),
      ex q (List.replicate s (Q.flatMap fun g => blockGates P.N P.k (T g))).flatten {y} notAbs ≤
        2 * (2 * P.d : ℝ) ^ G.diam * tileRho P.d ^ s := by
    intro Q T hQnd hQ hTmem hTlen s y
    have hQfin : Q.toFinset = F := by
      ext g; rw [List.mem_toFinset, hQ]
    have hTin : ∀ g, InB (V g.1 ∪ V g.2) (T g) := fun g e he => inB_blockEdges _ _ e ((hTmem g e).1 he)
    have hTsp : ∀ g ∈ F, Spans (T g) (V g.1 ∪ V g.2) := by
      intro g hg D h0 h1
      obtain ⟨e, he, hc⟩ := spans_blockEdges (hBconn g hg) D h0 h1
      exact ⟨e, (hTmem g e).2 he, hc⟩
    have props := fun g (hg : g ∈ Q) D =>
      P.block_props hq (hTin g) (hTsp g ((hQ g).1 hg)) (hBcard g) (hTlen g) D
    let R : TileRound n q t P.d :=
      { V := V
        H := H
        P := Q
        W := fun g => blockGates P.N P.k (T g)
        p := P.p
        hq := hq
        hd := hd
        conn := hHc
        disj := hdisj
        cover := fun x => ⟨f x, hf x⟩
        nonempty := hne
        nodup := hQnd
        adj := fun g hg => ((hFmem g).1 ((hQ g).1 hg)).2
        all := fun i j h => by
          rcases lt_or_gt_of_ne h.ne with hlt | hlt
          · exact Or.inl ((hQ _).2 ((hFmem _).2 ⟨hlt, h⟩))
          · exact Or.inr ((hQ _).2 ((hFmem _).2 ⟨hlt, h.symm⟩))
        meets := fun i => by
          obtain ⟨j, hj⟩ := hHc.preconnected.exists_adj_of_nontrivial i
          rcases lt_or_gt_of_ne hj.ne with hlt | hlt
          · exact ⟨(i, j), (hQ _).2 ((hFmem _).2 ⟨hlt, hj⟩), Or.inl rfl⟩
          · exact ⟨(j, i), (hQ _).2 ((hFmem _).2 ⟨hlt, hj.symm⟩), Or.inr rfl⟩
        deg := fun i => by rw [hQfin]; exact hFdeg i
        inside := fun g _ => inB_flatten_replicate (inB_flatten_replicate (hTin g) _) _
        full := fun g hg D h => by
          refine (props g hg D).1 ?_
          rcases h with h | h
          · exact (hlow g.1).trans (card_le_card (subset_inter h subset_union_left))
          · exact (hlow g.2).trans (card_le_card (subset_inter h subset_union_right))
        seed := fun g hg D h => (props g hg D).2 h
        p_le := P.p_le
        p_gap := P.p_gap
        p_deg := P.p_deg }
    refine R.tile_tail (Dm := G.diam) (fun u v => ?_) s y
    -- distances in the tile graph
    have proj : ∀ {a b : Fin n} (p : G.Walk a b), H.dist (f a) (f b) ≤ p.length := by
      intro a b p
      induction p with
      | nil => simp
      | @cons a c b h p ih =>
        have h1 : H.dist (f a) (f c) ≤ 1 := by
          by_cases e : f a = f c
          · rw [e, SimpleGraph.dist_self]; omega
          · exact (SimpleGraph.dist_eq_one_iff_adj.2 (show H.Adj (f a) (f c) from
              ⟨e, a, hf a, c, hf c, h⟩)).le
        have h2 := hHc.dist_triangle (u := f a) (v := f c) (w := f b)
        rw [SimpleGraph.Walk.length_cons]
        omega
    obtain ⟨x, hx⟩ := hne u
    obtain ⟨z, hz⟩ := hne v
    obtain ⟨p, hp⟩ := (hG.preconnected x z).exists_walk_length_eq_dist
    have h1 := proj p
    rw [hf' x u hx, hf' z v hz, hp] at h1
    have : Nonempty (Fin n) := ⟨x⟩
    exact h1.trans (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hG))
  -- the schedule
  set Ls := (List.finRange (2 * P.d + 1)).flatMap (fun c => layers P.h ((Fc c).map W)) with hLs
  have hlen : ∀ c, ∀ w ∈ (Fc c).map W, w.length ≤ P.h := by
    intro c w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hWlen g
  have happ : ∀ c, ((Fc c).map W).Pairwise Apart := by
    intro c
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {a b} ha hb hab e he e' he' => ?_) (nodup_toList _)
    have hm : ¬ TileRound.Meet a b := fun h =>
      hcol a ((hFcmem _ _).1 ha).1 b ((hFcmem _ _).1 hb).1 hab h
        (((hFcmem _ _).1 ha).2.trans ((hFcmem _ _).1 hb).2.symm)
    simp only [TileRound.Meet, not_or] at hm
    have h1 := hWin a e he
    have h2 := hWin b e' he'
    have sep : ∀ x ∈ V a.1 ∪ V a.2, ∀ y ∈ V b.1 ∪ V b.2, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      exacts [hm.1 (quotTile_unique hdisj hx hy), hm.2.1 (quotTile_unique hdisj hx hy),
        hm.2.2.1 (quotTile_unique hdisj hx hy), hm.2.2.2 (quotTile_unique hdisj hx hy)]
    exact ⟨sep _ h1.1 _ h2.1, sep _ h1.1 _ h2.2, sep _ h1.2 _ h2.1, sep _ h1.2 _ h2.2⟩
  have hshuf : Shuf Ls.flatten (Pl.flatMap W) := by
    rw [hLs, hPl, List.flatten_eq_flatMap, List.flatMap_assoc, List.flatMap_assoc]
    refine shuf_flatMap _ fun c _ => ?_
    rw [← List.flatten_eq_flatMap, List.flatMap_def]
    exact shuf_layers P.h _ (happ c) (hlen c)
  have hmem : ∀ e, e ∈ Ls.flatten ↔ ∃ g ∈ F, e ∈ blockEdges G (V g.1 ∪ V g.2) := by
    intro e
    have e1 : e ∈ Ls.flatten ↔ ∃ c, e ∈ (layers P.h ((Fc c).map W)).flatten := by
      simp only [hLs, List.mem_flatten, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨fun ⟨M, ⟨c, hM⟩, he⟩ => ⟨c, M, hM, he⟩, fun ⟨c, M, hM, he⟩ => ⟨M, ⟨c, hM⟩, he⟩⟩
    rw [e1]
    constructor
    · rintro ⟨c, he⟩
      obtain ⟨w, hw, hew⟩ := (mem_layers_flatten (hlen c)).1 he
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hw
      exact ⟨g, ((hFcmem _ _).1 hg).1, (hWmem _ _).1 hew⟩
    · rintro ⟨g, hg, he⟩
      exact ⟨col g, (mem_layers_flatten (hlen _)).2
        ⟨W g, List.mem_map.2 ⟨g, (hFcmem _ _).2 ⟨hg, rfl⟩, rfl⟩, (hWmem _ _).2 he⟩⟩
  refine ⟨Ls, ?_, ?_, ?_, ?_, fun s y => ⟨?_, ?_⟩⟩
  · rw [hLs, List.length_flatMap]
    simp [layers, List.map_const']
  · intro M hM
    obtain ⟨c, -, hMc⟩ := List.mem_flatMap.1 hM
    exact pairwise_layer (happ c) M hMc
  · intro e he
    obtain ⟨g, -, h⟩ := (hmem e).1 he
    exact (mem_blockEdges.1 h).2.1
  · intro x y hxy
    obtain ⟨g, hg, hx, hy⟩ : ∃ g ∈ F, x ∈ V g.1 ∪ V g.2 ∧ y ∈ V g.1 ∪ V g.2 := by
      by_cases e : f x = f y
      · obtain ⟨j, hj⟩ := hHc.preconnected.exists_adj_of_nontrivial (f x)
        rcases lt_or_gt_of_ne hj.ne with hlt | hlt
        · exact ⟨(f x, j), (hFmem _).2 ⟨hlt, hj⟩, mem_union_left _ (hf x), mem_union_left _ (e ▸ hf y)⟩
        · exact ⟨(j, f x), (hFmem _).2 ⟨hlt, hj.symm⟩, mem_union_right _ (hf x), mem_union_right _ (e ▸ hf y)⟩
      · have h : H.Adj (f x) (f y) := ⟨e, x, hf x, y, hf y, hxy⟩
        rcases lt_or_gt_of_ne e with hlt | hlt
        · exact ⟨(f x, f y), (hFmem _).2 ⟨hlt, h⟩, mem_union_left _ (hf x), mem_union_right _ (hf y)⟩
        · exact ⟨(f y, f x), (hFmem _).2 ⟨hlt, h.symm⟩, mem_union_right _ (hf x), mem_union_left _ (hf y)⟩
    obtain ⟨e, he, hs⟩ := exists_blockEdge hxy hx hy
    exact ⟨e, (hmem e).2 ⟨g, hg, he⟩, hs⟩
  · rw [ex_shuf_replicate hshuf]
    exact tail Pl (fun g => blockEdges G (V g.1 ∪ V g.2)) hPlnd hPlmem (fun _ _ => Iff.rfl)
      (fun g => length_blockEdges G (hBcard g)) s y
  · rw [ex_shuf_replicate hshuf.reverse, List.reverse_flatMap]
    have e : (List.reverse ∘ W) = fun g => blockGates P.N P.k (blockEdges G (V g.1 ∪ V g.2)).reverse := by
      funext g
      exact blockGates_reverse _ _ _
    rw [e]
    exact tail Pl.reverse (fun g => (blockEdges G (V g.1 ∪ V g.2)).reverse) (List.nodup_reverse.2 hPlnd)
      (fun g => List.mem_reverse.trans (hPlmem g)) (fun _ _ => List.mem_reverse)
      (fun g => by simpa using length_blockEdges G (hBcard g)) s y

/-- **One round**, of a number of layers that depends on `q` and `Δ` only. -/
theorem exists_round (q Δ : ℕ) (hq : 2 ≤ q) (hΔ : 1 ≤ Δ) :
    ∃ (H : ℕ) (A ρ : ℝ), 1 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → (∀ v, G.degree v ≤ Δ) →
        ∃ Ls, GoodRound q H A ρ G Ls := by
  obtain ⟨P⟩ := exists_params q Δ hq
  have hd := P.one_le_d hΔ
  have hρ := tileRho_bounds hd
  refine ⟨(2 * P.d + 1) * P.h, 2 * P.d, tileRho P.d, ?_, by linarith [hρ.1], hρ.2, fun n G _ hG hdeg => ?_⟩
  · have : (1 : ℝ) ≤ P.d := by exact_mod_cast hd
    linarith
  by_cases hn : n ≤ P.N
  · exact round_small P hq hΔ G hG hn
  · exact round_large P hq hΔ G hG hdeg (by omega)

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
  intro q Δ _ hq
  obtain ⟨H, A, ρ, hA, hρ0, hρ1, hround⟩ := exists_round q (Δ + 1) hq (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlρ : 0 < -Real.log ρ := neg_pos.2 (Real.log_neg hρ0 hρ1)
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  set K : ℝ := 18 + (Real.log A + 4) / (-Real.log ρ) with hK
  have hK18 : 18 ≤ K := le_add_of_nonneg_right (div_nonneg (by linarith) hlρ.le)
  refine ⟨(K + 1 / Real.log 2) * (H + 1), mul_pos (add_pos (by linarith) (div_pos one_pos hlog2))
    (by positivity), ?_⟩
  intro n G _ hn hG hdeg ε hε hε1
  obtain ⟨Ls, hlen, hdisj, hadj, hcov, htail⟩ := hround n G hG fun v => (hdeg v).trans (by omega)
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
  have hsmall : 2 * A ^ G.diam * ρ ^ t ≤ ε / (2 * (n : ℝ) ^ 2) := by
    have h1 : D * Real.log A + 4 * L ≤ (-Real.log ρ) * t := by
      have h2 : (Real.log A + 4) * (D + L) ≤ (-Real.log ρ) * (K * (D + L)) := by
        have e : (-Real.log ρ) * ((Real.log A + 4) / (-Real.log ρ)) = Real.log A + 4 :=
          mul_div_cancel₀ _ hlρ.ne'
        have h3 : Real.log A + 4 ≤ (-Real.log ρ) * K := by
          rw [hK, mul_add, e]
          exact le_add_of_nonneg_left (by positivity)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 hDL.le
      have h4 := mul_le_mul_of_nonneg_left htlow hlρ.le
      have h5 := mul_nonneg hlA hL0.le
      linarith
    have e1 : 2 * A ^ G.diam * ρ ^ t = Real.exp (Real.log 2 + D * Real.log A + t * Real.log ρ) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos, hD, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by linarith : 0 < A), Real.exp_log hρ0]
    have e2 : (ε / n) ^ 2 / 2 = Real.exp (-L + -L - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log two_pos, hexpL, sq]
    have h3 : (ε / n) ^ 2 / 2 ≤ ε / (2 * (n : ℝ) ^ 2) := by
      rw [div_pow, div_div, mul_comm ((n : ℝ) ^ 2)]
      exact div_le_div_of_nonneg_right (by nlinarith only [hε, hε1]) (by positivity)
    refine le_trans ?_ h3
    rw [e1, e2]
    exact Real.exp_le_exp.2 (by linarith)
  have hwindow : IsWindow B := isWindow_of_coversG hG hcov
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
  intro Q₁ Q₂ α _ _ x
  by_cases hfw : Q₁.forward = Q₂.forward
  · -- same direction: every repetition of the round is connected
    have hcount : t ≤ countBlocks RandomSchedule.AlwaysConnected (List.replicate t (RandomSchedule.fixed B)) := by
      have hac : RandomSchedule.AlwaysConnected (RandomSchedule.fixed B) := fun _ _ => hwindow
      unfold countBlocks
      rw [List.countP_replicate, ite_eq_left (by simpa using hac)]
    have h := connectivityWindows n q hq hn _ t hcount Q₁ Q₂ hfw α x
    rw [advantage_eq_of_mean _ l (mean_concat_replicate_fixed B t)] at h
    refine h.trans ?_
    have hθ : 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 ≤ Real.exp (-(1 / 9)) := by
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have h89 : 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 ≤ 8 / 9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [mul_nonneg (sub_nonneg.2 hq') (show (0 : ℝ) ≤ 2 * q - 1 by linarith)]
      linarith [Real.add_one_le_exp (-(1 / 9) : ℝ)]
    have hpow : (4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2) ^ t ≤ ε / n := by
      refine (pow_le_pow_left₀ (theta_bounds hq).1 hθ t).trans ?_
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
        (mul_le_mul_of_nonneg_left ((htail t v).1.trans hsmall) (by norm_num))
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

/-- **Two-copy mixing with a predetermined schedule**, at any bounded degree, in depth `O (diam G + log (n / z))`. -/
theorem chosenSchedule : ChosenSchedule := by
  intro q Δ hq
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, hC, H⟩ := twoDesignChosen q Δ hq
  refine ⟨C, hC, fun n G _ hn hG hdeg z hz hz1 => ?_⟩
  obtain ⟨L, R, S, hlay, hR, hadj, hadv⟩ := H n G hn hG hdeg z hz hz1
  have hmeas : MeasErrLe (q := q) S z := measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => hadv Q₁ Q₂ α x
  exact ⟨L, R, S, hlay, hR, hadj, sErrLe_two_of_measErrLe hmeas, mErrLe_of_measErrLe hmeas⟩

end StrongKDesign

end
