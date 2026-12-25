import Designs.Strong.Additive.SecondMoments.Sweeps.Chosen.Block

/-!
# Consensus of the biased voter model in rounds of tile-pair updates

The sites are cut into tiles `V i`, which are the vertices of a connected graph `H` of degree at most `d`. A round runs,
for every edge `g` of `H` once, a gate list `W g` inside the union of the two tiles of `g` which fills the union with
probability at least `p` once one of the two tiles is full, and with probability at least `1/2` once the union is not
empty. A tile is full when all of its sites are in the set.

With `a = 2d`, the mass `∑_{v not full} a^{−dist(o,v)}` has a negative drift of order `1/a⁴` per round as long as a full
tile carries at least half of the mass, and one round makes some tile full with probability at least `3/8`.

## Main result

* `tile_tail`: from one site, `k` rounds fail to reach consensus with probability at most `2 a^D ρ^k`, where
  `D` bounds the diameter of `H` and `ρ = 1 − 1/(8 d a⁴)`.
-/

open Finset

noncomputable section

namespace StrongKDesign.Chosen

open StrongDesign StrongDesign.Coins

variable {n q t : ℕ}

/-- The contraction factor of one round. -/
def tileRho (d : ℕ) : ℝ := 1 - 1 / (8 * d * (2 * d : ℝ) ^ 4)

theorem tileRho_bounds {d : ℕ} (hd : 1 ≤ d) : 13 / 16 ≤ tileRho d ∧ tileRho d < 1 := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (16 : ℝ) ≤ (2 * d : ℝ) ^ 4 := by
    have : (2 : ℝ) ≤ 2 * d := by linarith
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 4
  have h3 : (128 : ℝ) ≤ 8 * d * (2 * d : ℝ) ^ 4 := by
    have := mul_le_mul (show (8 : ℝ) ≤ 8 * d by linarith) h2 (by norm_num) (by positivity)
    linarith
  have h4 : 1 / (8 * d * (2 * d : ℝ) ^ 4) ≤ 1 / 128 := one_div_le_one_div_of_le (by norm_num) h3
  have h5 : 0 < 1 / (8 * d * (2 * d : ℝ) ^ 4) := by positivity
  unfold tileRho
  constructor <;> linarith

theorem ex_finsetSum {ι : Type*} (s : Finset ι) (B : List (Edge n)) (V : Finset (Fin n))
    (F : ι → Finset (Fin n) → ℝ) : ex q B V (fun D => ∑ i ∈ s, F i D) = ∑ i ∈ s, ex q B V (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_const]
  | insert a s ha ih => simp only [sum_insert ha]; rw [ex_add, ih]

/-- The data of a tiling together with one update per edge of the tile graph. -/
structure TileRound (n q t d : ℕ) where
  V : Fin t → Finset (Fin n)
  H : SimpleGraph (Fin t)
  P : List (Fin t × Fin t)
  W : Fin t × Fin t → List (Edge n)
  p : ℝ
  hq : 2 ≤ q
  hd : 1 ≤ d
  conn : H.Connected
  disj : ∀ i j, i ≠ j → Disjoint (V i) (V j)
  cover : ∀ x, ∃ i, x ∈ V i
  nonempty : ∀ i, (V i).Nonempty
  nodup : P.Nodup
  adj : ∀ g ∈ P, H.Adj g.1 g.2
  all : ∀ i j, H.Adj i j → (i, j) ∈ P ∨ (j, i) ∈ P
  meets : ∀ i, ∃ g ∈ P, g.1 = i ∨ g.2 = i
  deg : ∀ i, (P.toFinset.filter fun g => g.1 = i ∨ g.2 = i).card ≤ d
  inside : ∀ g ∈ P, InB (V g.1 ∪ V g.2) (W g)
  full : ∀ g ∈ P, ∀ D, V g.1 ⊆ D ∨ V g.2 ⊆ D →
    p ≤ ex q (W g) D (fun D' => if V g.1 ∪ V g.2 ⊆ D' then 1 else 0)
  seed : ∀ g ∈ P, ∀ D, ¬ Disjoint D (V g.1 ∪ V g.2) →
    1 / 2 ≤ ex q (W g) D (fun D' => if V g.1 ∪ V g.2 ⊆ D' then 1 else 0)
  p_le : p ≤ 1
  p_gap : 1 / 2 ≤ p - (2 * d : ℝ) * (1 - p)
  p_deg : (d : ℝ) * (1 - p) ≤ 1 / 4

namespace TileRound

variable {d : ℕ} (R : TileRound n q t d)

/-- `a = 2d`. -/
def a (_ : TileRound n q t d) : ℝ := 2 * d

theorem two_le_a : 2 ≤ R.a := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast R.hd
  unfold a; linarith

theorem a_pos : 0 < R.a := lt_of_lt_of_le two_pos R.two_le_a

theorem p_nonneg : 0 ≤ R.p := by
  have h := R.p_gap
  have h1 : 0 ≤ (2 * d : ℝ) * (1 - R.p) := mul_nonneg (by positivity) (sub_nonneg.2 R.p_le)
  linarith

def w (o v : Fin t) : ℝ := (1 / R.a) ^ R.H.dist o v

theorem w_pos (o v : Fin t) : 0 < R.w o v := pow_pos (div_pos one_pos R.a_pos) _

theorem w_self (o : Fin t) : R.w o o = 1 := by simp [w]

theorem w_le_adj (o : Fin t) {i j : Fin t} (h : R.H.Adj i j) : R.w o i ≤ R.a * R.w o j := by
  have h1 : R.H.dist o j ≤ R.H.dist o i + 1 := by
    have := R.conn.dist_triangle (u := o) (v := i) (w := j)
    rwa [SimpleGraph.dist_eq_one_iff_adj.2 h] at this
  have ha := R.two_le_a
  have h2 : (1 / R.a) ^ (R.H.dist o i + 1) ≤ (1 / R.a) ^ R.H.dist o j :=
    pow_le_pow_of_le_one (div_nonneg one_pos.le R.a_pos.le)
      (by rw [div_le_one R.a_pos]; linarith) h1
  have h3 := mul_le_mul_of_nonneg_left h2 R.a_pos.le
  rw [pow_succ] at h3
  refine le_trans (le_of_eq ?_) h3
  have := R.a_pos.ne'
  unfold w; field_simp

/-- Mass of the tiles that are not full. -/
def Z (o : Fin t) (D : Finset (Fin n)) : ℝ := ∑ v, if R.V v ⊆ D then 0 else R.w o v

def M (o : Fin t) : ℝ := ∑ v, R.w o v

theorem Z_nonneg (o : Fin t) (D : Finset (Fin n)) : 0 ≤ R.Z o D :=
  sum_nonneg fun v _ => by split_ifs <;> [exact le_rfl; exact (R.w_pos o v).le]

theorem one_le_M (o : Fin t) : 1 ≤ R.M o := by
  have := single_le_sum (f := fun v => R.w o v) (fun v _ => (R.w_pos o v).le) (mem_univ o)
  rwa [R.w_self] at this

theorem M_pos (o : Fin t) : 0 < R.M o := lt_of_lt_of_le one_pos (R.one_le_M o)

theorem Z_le_M (o : Fin t) (D : Finset (Fin n)) : R.Z o D ≤ R.M o :=
  sum_le_sum fun v _ => by split_ifs <;> [exact (R.w_pos o v).le; exact le_rfl]

/-! ### Balls -/

theorem card_adj (i : Fin t) [DecidableRel R.H.Adj] : (univ.filter fun j => R.H.Adj i j).card ≤ d := by
  classical
  refine le_trans (card_le_card_of_injOn (t := R.P.toFinset.filter fun g => g.1 = i ∨ g.2 = i)
    (fun j => if (i, j) ∈ R.P then (i, j) else (j, i)) (fun j hj => ?_) (fun j hj k hk h => ?_)) (R.deg i)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
    simp only [coe_filter, List.mem_toFinset, Set.mem_ofPred_eq]
    by_cases h : (i, j) ∈ R.P
    · simp [h]
    · simp [h, (R.all i j hj).resolve_left h]
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj hk
    have hj' := hj.ne
    have hk' := hk.ne
    by_cases h1 : (i, j) ∈ R.P <;> by_cases h2 : (i, k) ∈ R.P <;>
      simp only [h1, h2, ite_true, ite_false, Prod.mk.injEq] at h
    · exact h.2
    · exact absurd h.1 hk'
    · exact absurd h.1.symm hj'
    · exact h.1

theorem exists_pred (o v : Fin t) (i : ℕ) (hv : R.H.dist o v = i + 1) :
    ∃ z, R.H.dist o z = i ∧ R.H.Adj z v := by
  obtain ⟨p, hp⟩ := (R.conn.preconnected v o).exists_walk_length_eq_dist
  rw [SimpleGraph.dist_comm, hv] at hp
  cases p with
  | nil => simp at hp
  | @cons _ z _ h p =>
    rw [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp
    refine ⟨z, le_antisymm ?_ ?_, h.symm⟩
    · have := SimpleGraph.dist_le p.reverse
      rwa [SimpleGraph.Walk.length_reverse, hp] at this
    · have := R.conn.dist_triangle (u := o) (v := z) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h.symm] at this
      omega

theorem card_sphere (o : Fin t) (i : ℕ) : (univ.filter fun v => R.H.dist o v = i).card ≤ d ^ i := by
  classical
  induction i with
  | zero =>
    rw [pow_zero, card_le_one]
    intro x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    rw [(R.conn.preconnected o x).dist_eq_zero_iff] at hx
    rw [(R.conn.preconnected o y).dist_eq_zero_iff] at hy
    rw [← hx, ← hy]
  | succ i ih =>
    have hsub : (univ.filter fun v => R.H.dist o v = i + 1) ⊆
        (univ.filter fun v => R.H.dist o v = i).biUnion fun z => univ.filter fun j => R.H.Adj z j := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      obtain ⟨z, hz, hzv⟩ := R.exists_pred o v i hv
      exact mem_biUnion.2 ⟨z, by simpa using hz, by simpa using hzv⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ d fun z _ => R.card_adj z).trans ?_
    rw [smul_eq_mul, pow_succ]
    exact Nat.mul_le_mul_right d ih
theorem sum_w_filter (o : Fin t) (s : Finset ℕ) :
    ∑ v ∈ univ.filter (fun v => R.H.dist o v ∈ s), R.w o v ≤ ∑ i ∈ s, (1 / 2 : ℝ) ^ i := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun v => R.H.dist o v) (t := s) fun v hv => (mem_filter.1 hv).2]
  refine sum_le_sum fun i _ => ?_
  have h1 : ∀ v ∈ (univ.filter fun v => R.H.dist o v ∈ s).filter (fun v => R.H.dist o v = i),
      R.w o v ≤ (1 / R.a) ^ i := fun v hv => le_of_eq (by rw [w, (mem_filter.1 hv).2])
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  have h2 : ((univ.filter fun v => R.H.dist o v ∈ s).filter fun v => R.H.dist o v = i).card ≤ d ^ i := by
    refine (card_le_card fun v hv => ?_).trans (R.card_sphere o i)
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact hv.2
  have h3 : (0 : ℝ) ≤ (1 / R.a) ^ i := pow_nonneg (div_nonneg one_pos.le R.a_pos.le) _
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h2) h3).trans_eq ?_
  have hd : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast R.hd
    linarith
  rw [Nat.cast_pow, ← mul_pow]
  congr 1
  unfold a; field_simp

theorem M_le_two (o : Fin t) : R.M o ≤ 2 := by
  classical
  have h := R.sum_w_filter o (range (univ.sup (R.H.dist o) + 1))
  rw [filter_true_of_mem fun v _ => mem_range.2 (Nat.lt_succ_of_le (le_sup (mem_univ v)))] at h
  exact h.trans (sum_geometric_two_le _)

theorem sum_far (o : Fin t) : ∑ v ∈ univ.filter (fun v => 2 < R.H.dist o v), R.w o v ≤ 1 / 4 := by
  classical
  set N := univ.sup (R.H.dist o) + 1 with hN
  have e : (univ.filter fun v => 2 < R.H.dist o v) = univ.filter fun v => R.H.dist o v ∈ Ico 3 N := by
    refine filter_congr fun v _ => ?_
    have : R.H.dist o v ≤ univ.sup (R.H.dist o) := le_sup (mem_univ v)
    rw [mem_Ico]; omega
  rw [e]
  refine (R.sum_w_filter o _).trans ?_
  rw [sum_Ico_eq_sum_range]
  simp only [pow_add, ← mul_sum]
  have := sum_geometric_two_le (N - 3)
  norm_num
  linarith

/-! ### One update -/

def mw (o : Fin t) (g : Fin t × Fin t) : ℝ := max (R.w o g.1) (R.w o g.2)

theorem mw_nonneg (o : Fin t) (g : Fin t × Fin t) : 0 ≤ R.mw o g := le_max_of_le_left (R.w_pos o _).le

/-- Exactly one of the two tiles is full. -/
def Dis (D : Finset (Fin n)) (g : Fin t × Fin t) : Prop := ¬ (R.V g.1 ⊆ D ↔ R.V g.2 ⊆ D)

/-- The status of one of the two tiles differs between `D` and `D'`. -/
def Chg (g : Fin t × Fin t) (D D' : Finset (Fin n)) : Prop :=
  ¬ ((R.V g.1 ⊆ D' ↔ R.V g.1 ⊆ D) ∧ (R.V g.2 ⊆ D' ↔ R.V g.2 ⊆ D))

/-- Probability of progress at the update `g`. -/
def pr (g : Fin t × Fin t) (D : Finset (Fin n)) : ℝ :=
  open Classical in
  if R.Dis D g then 1 else ex q (R.W g) D (fun D' => if R.Chg g D D' then 1 else 0)

theorem pr_nonneg (g : Fin t × Fin t) (D : Finset (Fin n)) : 0 ≤ R.pr g D := by
  unfold pr
  split_ifs
  exacts [zero_le_one, ex_nonneg _ _ _ fun D' => by split_ifs <;> norm_num]

theorem status_outside {g : Fin t × Fin t} {D D' : Finset (Fin n)}
    (h : ∀ x ∉ R.V g.1 ∪ R.V g.2, x ∈ D' ↔ x ∈ D) {v : Fin t} (h1 : v ≠ g.1) (h2 : v ≠ g.2) :
    R.V v ⊆ D' ↔ R.V v ⊆ D := by
  have key : ∀ x ∈ R.V v, (x ∈ D' ↔ x ∈ D) := fun x hx => h x fun hm => by
    rcases mem_union.1 hm with hm | hm
    exacts [disjoint_left.1 (R.disj v g.1 h1) hx hm, disjoint_left.1 (R.disj v g.2 h2) hx hm]
  exact ⟨fun hs x hx => (key x hx).1 (hs hx), fun hs x hx => (key x hx).2 (hs hx)⟩

/-- **Drift of one update.** -/
theorem gate_drift (o : Fin t) {g : Fin t × Fin t} (hg : g ∈ R.P) (D : Finset (Fin n)) :
    ex q (R.W g) D (R.Z o) ≤ R.Z o D - R.mw o g * R.pr g D / (2 * R.a) := by
  classical
  set i := g.1 with hi
  set j := g.2 with hj
  have hadj : R.H.Adj i j := R.adj g hg
  have hij : i ≠ j := hadj.ne
  set u : Fin t → Finset (Fin n) → ℝ := fun v E => if R.V v ⊆ E then 0 else 1 with hu
  have hZ : ∀ E, R.Z o E = (∑ v ∈ (univ.erase i).erase j, R.w o v * u v E) + R.w o i * u i E + R.w o j * u j E := by
    intro E
    have e1 : R.Z o E = ∑ v, R.w o v * u v E :=
      sum_congr rfl fun v _ => by simp only [hu]; split_ifs <;> ring
    rw [e1, ← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
    ring
  set c := ∑ v ∈ (univ.erase i).erase j, R.w o v * u v D with hc
  have hex : ex q (R.W g) D (R.Z o) =
      c + R.w o i * ex q (R.W g) D (u i) + R.w o j * ex q (R.W g) D (u j) := by
    have e1 : ex q (R.W g) D (R.Z o) = ex q (R.W g) D (fun E => c + R.w o i * u i E + R.w o j * u j E) := by
      have key : ∀ E, (∀ x ∉ R.V i ∪ R.V j, x ∈ E ↔ x ∈ D) →
          R.Z o E = c + R.w o i * u i E + R.w o j * u j E := by
        intro E hE
        rw [hZ, hc]
        congr 2
        refine sum_congr rfl fun v hv => ?_
        rw [mem_erase, mem_erase] at hv
        simp only [hu, R.status_outside (g := g) hE hv.2.1 hv.1]
      exact le_antisymm (ex_le_of_outside (R.inside g hg) D fun E hE => (key E hE).le)
        (ex_le_of_outside (R.inside g hg) D fun E hE => (key E hE).ge)
    rw [e1, ex_add, ex_add, ex_const, ex_smul, ex_smul]
  rw [hex, hZ D, ← hc]
  have ha := R.a_pos
  have ha2 := R.two_le_a
  have hwi := (R.w_pos o i).le
  have hwj := (R.w_pos o j).le
  have hij' : R.w o i ≤ R.a * R.w o j := R.w_le_adj o hadj
  have hji' : R.w o j ≤ R.a * R.w o i := R.w_le_adj o hadj.symm
  have hmw : R.mw o g = max (R.w o i) (R.w o j) := rfl
  suffices h : R.w o i * (ex q (R.W g) D (u i) - u i D) + R.w o j * (ex q (R.W g) D (u j) - u j D) ≤
      -(R.mw o g * R.pr g D / (2 * R.a)) by linarith
  -- one tile full
  have one : ∀ x y : Fin t, (x = i ∧ y = j) ∨ (x = j ∧ y = i) → R.V x ⊆ D → ¬ R.V y ⊆ D →
      R.w o x * (ex q (R.W g) D (u x) - u x D) + R.w o y * (ex q (R.W g) D (u y) - u y D) ≤
        -(R.mw o g * R.pr g D / (2 * R.a)) := by
    intro x y hxy hx hy
    have hdis : R.Dis D g := by
      unfold Dis
      rw [← hi, ← hj]
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hpr : R.pr g D = 1 := by simp [pr, hdis]
    have hfull := R.full g hg D (by
      rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Or.inl hx, Or.inr hx])
    have hbound : ∀ v, v = i ∨ v = j → ex q (R.W g) D (u v) ≤ 1 - R.p := by
      intro v hv
      have h1 : ∀ E, u v E ≤ 1 - (if R.V i ∪ R.V j ⊆ E then 1 else 0) := by
        intro E
        by_cases h : R.V i ∪ R.V j ⊆ E
        · have : R.V v ⊆ E := by
            rcases hv with rfl | rfl
            exacts [union_subset_left h, union_subset_right h]
          simp [hu, h, this]
        · simp only [hu, ite_eq_right h, sub_zero]
          split_ifs <;> norm_num
      have h2 := ex_mono q (R.W g) D h1
      have h3 := ex_add q (R.W g) D (fun E => 1 - (if R.V i ∪ R.V j ⊆ E then (1 : ℝ) else 0))
        (fun E => if R.V i ∪ R.V j ⊆ E then 1 else 0)
      simp only [sub_add_cancel, ex_const] at h3
      linarith
    have ex' := hbound x (by rcases hxy with ⟨h, -⟩ | ⟨h, -⟩; exacts [Or.inl h, Or.inr h])
    have ey' := hbound y (by rcases hxy with ⟨-, h⟩ | ⟨-, h⟩; exacts [Or.inr h, Or.inl h])
    have hux : u x D = 0 := by simp [hu, hx]
    have huy : u y D = 1 := by simp [hu, hy]
    have hxy' : R.w o x ≤ R.a * R.w o y := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hm : R.mw o g ≤ R.a * R.w o y := by
      have h1 : R.w o y ≤ R.a * R.w o y := le_mul_of_one_le_left (R.w_pos o y).le (by linarith)
      rw [hmw]
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [max_le hxy' h1, max_le h1 hxy']
    have hwx := (R.w_pos o x).le
    have hwy := (R.w_pos o y).le
    have h1 := mul_le_mul_of_nonneg_left ex' hwx
    have h2 := mul_le_mul_of_nonneg_left ey' hwy
    have h3 := mul_le_mul_of_nonneg_right hxy' (sub_nonneg.2 R.p_le)
    have h4 := mul_le_mul_of_nonneg_left R.p_gap hwy
    have h5 : R.mw o g * R.pr g D / (2 * R.a) ≤ R.w o y / 2 := by
      rw [hpr, mul_one, div_le_iff₀ (by positivity)]
      refine hm.trans_eq ?_
      ring
    have e : (2 * d : ℝ) = R.a := rfl
    rw [e] at h4
    rw [hux, huy]
    linarith
  by_cases hfi : R.V i ⊆ D <;> by_cases hfj : R.V j ⊆ D
  · have hB : R.V i ∪ R.V j ⊆ D := union_subset hfi hfj
    have hs : ∀ F, ex q (R.W g) D F = F D := fun F => ex_of_settled (R.inside g hg) (Or.inr hB) F
    have hpr : R.pr g D = 0 := by
      have h1 : ¬ R.Dis D g := by unfold Dis; rw [← hi, ← hj]; tauto
      have h2 : ¬ R.Chg g D D := by unfold Chg; simp
      simp [pr, h1, hs, h2]
    rw [hs, hs, hpr]; simp
  · exact one i j (Or.inl ⟨rfl, rfl⟩) hfi hfj
  · rw [add_comm]; exact one j i (Or.inr ⟨rfl, rfl⟩) hfj hfi
  · have hdis : ¬ R.Dis D g := by unfold Dis; rw [← hi, ← hj]; tauto
    have hui : u i D = 1 := by simp [hu, hfi]
    have huj : u j D = 1 := by simp [hu, hfj]
    have hpr : R.pr g D ≤ (1 - ex q (R.W g) D (u i)) + (1 - ex q (R.W g) D (u j)) := by
      have h1 : ∀ E, (if R.Chg g D E then (1 : ℝ) else 0) + u i E + u j E ≤ 2 := by
        intro E
        unfold Chg
        rw [← hi, ← hj]
        simp only [hu, hfi, hfj, iff_false]
        by_cases h1 : R.V i ⊆ E <;> by_cases h2 : R.V j ⊆ E <;> simp [h1, h2] <;> norm_num
      have h2 := ex_mono q (R.W g) D h1
      rw [ex_add, ex_add, ex_const] at h2
      have e : R.pr g D = ex q (R.W g) D (fun E => if R.Chg g D E then 1 else 0) := by
        unfold pr; rw [ite_eq_right hdis]
      rw [e]
      linarith
    have hle : ∀ v, ex q (R.W g) D (u v) ≤ 1 := fun v =>
      ex_le_of_le _ _ _ fun E => by simp only [hu]; split_ifs <;> norm_num
    have hm1 : R.mw o g ≤ R.a * R.w o i :=
      max_le (le_mul_of_one_le_left hwi (by linarith)) hji'
    have hm2 : R.mw o g ≤ R.a * R.w o j :=
      max_le hij' (le_mul_of_one_le_left hwj (by linarith))
    have h1 := mul_le_mul_of_nonneg_right hm1 (sub_nonneg.2 (hle i))
    have h2 := mul_le_mul_of_nonneg_right hm2 (sub_nonneg.2 (hle j))
    have h3 := mul_le_mul_of_nonneg_left hpr (R.mw_nonneg o g)
    have h4 : R.mw o g * R.pr g D / (2 * R.a) ≤
        R.w o i * (1 - ex q (R.W g) D (u i)) + R.w o j * (1 - ex q (R.W g) D (u j)) := by
      rw [div_le_iff₀ (by positivity)]
      have h5 := mul_nonneg ha.le (add_nonneg (mul_nonneg hwi (sub_nonneg.2 (hle i)))
        (mul_nonneg hwj (sub_nonneg.2 (hle j))))
      linarith
    rw [hui, huj]
    linarith

/-! ### One round -/

/-- Expected weighted progress of a list of updates. -/
def Phi (o : Fin t) : List (Fin t × Fin t) → Finset (Fin n) → ℝ
  | [], _ => 0
  | g :: l, D => R.mw o g * R.pr g D + ex q (R.W g) D (Phi o l)

theorem ex_Z_le (o : Fin t) (l : List (Fin t × Fin t)) (hl : ∀ g ∈ l, g ∈ R.P) (D : Finset (Fin n)) :
    ex q (l.flatMap R.W) D (R.Z o) ≤ R.Z o D - R.Phi o l D / (2 * R.a) := by
  induction l generalizing D with
  | nil => simp [Phi]
  | cons g l ih =>
    rw [List.flatMap_cons, ex_append]
    refine (ex_mono q _ D (G := fun E => R.Z o E + (-(1 / (2 * R.a))) * R.Phi o l E) fun E => ?_).trans ?_
    · refine (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) E).trans_eq ?_
      ring
    rw [ex_add, ex_smul]
    have h := R.gate_drift o (hl g (by simp)) D
    have e : (R.mw o g * R.pr g D + ex q (R.W g) D (R.Phi o l)) / (2 * R.a) =
        R.mw o g * R.pr g D / (2 * R.a) + 1 / (2 * R.a) * ex q (R.W g) D (R.Phi o l) := by ring
    simp only [Phi]
    rw [e]
    linarith

/-- The two edges share a tile. -/
def Meet (g f : Fin t × Fin t) : Prop := g.1 = f.1 ∨ g.1 = f.2 ∨ g.2 = f.1 ∨ g.2 = f.2

instance : DecidableRel (Meet (t := t)) := fun g f => by unfold Meet; infer_instance

/-- Progress counted at the updates meeting `f`, up to and including `f` itself. -/
def hit (f : Fin t × Fin t) : List (Fin t × Fin t) → Finset (Fin n) → ℝ
  | [], _ => 0
  | g :: l, D => if g = f then R.pr g D else (if Meet g f then R.pr g D else 0) + ex q (R.W g) D (hit f l)

theorem hit_nonneg (f : Fin t × Fin t) (l : List (Fin t × Fin t)) (D : Finset (Fin n)) : 0 ≤ R.hit f l D := by
  induction l generalizing D with
  | nil => exact le_rfl
  | cons g l ih =>
    simp only [hit]
    split_ifs
    exacts [R.pr_nonneg _ _, add_nonneg (R.pr_nonneg _ _) (ex_nonneg _ _ _ ih),
      add_nonneg le_rfl (ex_nonneg _ _ _ ih)]

theorem one_le_hit {f : Fin t × Fin t} {l : List (Fin t × Fin t)} (hl : ∀ g ∈ l, g ∈ R.P) (hf : f ∈ l)
    {D : Finset (Fin n)} (hd : R.Dis D f) : 1 ≤ R.hit f l D := by
  classical
  induction l generalizing D with
  | nil => simp at hf
  | cons g l ih =>
    have hg := hl g (by simp)
    have hl' : ∀ x ∈ l, x ∈ R.P := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [hit]
    split_ifs with hgf hm
    · subst hgf; simp [pr, hd]
    · have hfl : f ∈ l := (List.mem_cons.1 hf).resolve_left (Ne.symm hgf)
      have keep : ∀ E, (∀ x ∉ R.V g.1 ∪ R.V g.2, x ∈ E ↔ x ∈ D) → ¬ R.Chg g D E → 1 ≤ R.hit f l E := by
        intro E hE hc
        unfold Chg at hc
        rw [not_not] at hc
        have key : ∀ v, (R.V v ⊆ E ↔ R.V v ⊆ D) := by
          intro v
          by_cases h1 : v = g.1
          · rw [h1]; exact hc.1
          by_cases h2 : v = g.2
          · rw [h2]; exact hc.2
          exact R.status_outside hE h1 h2
        refine ih hl' hfl ?_
        unfold Dis at hd ⊢
        rwa [key, key]
      by_cases hdg : R.Dis D g
      · have : R.pr g D = 1 := by simp [pr, hdg]
        have := ex_nonneg q (R.W g) D (fun E => R.hit_nonneg f l E)
        linarith
      have e : R.pr g D = ex q (R.W g) D (fun E => if R.Chg g D E then 1 else 0) := by
        unfold pr; rw [ite_eq_right hdg]
      rw [e, ← ex_add]
      have h := ex_le_of_outside (q := q) (R.inside g hg) D (F := fun _ => (1 : ℝ))
        (G := fun E => (if R.Chg g D E then (1 : ℝ) else 0) + R.hit f l E) fun E hE => by
          by_cases hc : R.Chg g D E
          · rw [ite_eq_left hc]; linarith [R.hit_nonneg f l E]
          · rw [ite_eq_right hc, zero_add]; exact keep E hE hc
      rwa [ex_const] at h
    · have hfl : f ∈ l := (List.mem_cons.1 hf).resolve_left (Ne.symm hgf)
      rw [zero_add]
      simp only [Meet, not_or] at hm
      have h := ex_le_of_outside (q := q) (R.inside g hg) D (F := fun _ => (1 : ℝ))
        (G := R.hit f l) fun E hE => by
          refine ih hl' hfl ?_
          have h1 := R.status_outside (g := g) hE (v := f.1) (Ne.symm hm.1) (Ne.symm hm.2.2.1)
          have h2 := R.status_outside (g := g) hE (v := f.2) (Ne.symm hm.2.1) (Ne.symm hm.2.2.2)
          unfold Dis at hd ⊢
          rwa [h1, h2]
      rwa [ex_const] at h

theorem sum_hit_le (o : Fin t) (F : Finset (Fin t × Fin t)) (hF : F = R.P.toFinset)
    (l : List (Fin t × Fin t)) (hl : ∀ g ∈ l, g ∈ R.P) (D : Finset (Fin n)) :
    ∑ f ∈ F, R.mw o f * R.hit f l D ≤ 2 * d * R.a * R.Phi o l D := by
  classical
  induction l generalizing D with
  | nil => simp [hit, Phi]
  | cons g l ih =>
    have hg := hl g (by simp)
    have hstep : ∀ f ∈ F, R.mw o f * R.hit f (g :: l) D ≤
        (if Meet g f then R.mw o f * R.pr g D else 0) + ex q (R.W g) D (fun E => R.mw o f * R.hit f l E) := by
      intro f _
      rw [ex_smul]
      simp only [hit]
      by_cases hgf : g = f
      · have hm : Meet g f := Or.inl (by rw [hgf])
        rw [ite_eq_left hgf, ite_eq_left hm]
        exact le_add_of_nonneg_right
          (mul_nonneg (R.mw_nonneg o f) (ex_nonneg _ _ _ fun E => R.hit_nonneg f l E))
      · rw [ite_eq_right hgf, mul_add, mul_ite, mul_zero]
    refine (sum_le_sum hstep).trans ?_
    rw [sum_add_distrib, ← ex_finsetSum, ← sum_filter, ← sum_mul]
    have ha := R.a_pos
    have ha2 := R.two_le_a
    have hadj := R.adj g hg
    -- edges meeting `g`
    have hcard : (F.filter fun f => Meet g f).card ≤ 2 * d := by
      have hsub : (F.filter fun f => Meet g f) ⊆
          (R.P.toFinset.filter fun f => f.1 = g.1 ∨ f.2 = g.1) ∪
            (R.P.toFinset.filter fun f => f.1 = g.2 ∨ f.2 = g.2) := by
        intro f hf
        rw [mem_filter, hF] at hf
        rw [mem_union, mem_filter, mem_filter]
        rcases hf.2 with h | h | h | h
        exacts [Or.inl ⟨hf.1, Or.inl h.symm⟩, Or.inl ⟨hf.1, Or.inr h.symm⟩,
          Or.inr ⟨hf.1, Or.inl h.symm⟩, Or.inr ⟨hf.1, Or.inr h.symm⟩]
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      have h1 := R.deg g.1
      have h2 := R.deg g.2
      omega
    have hw : ∀ f ∈ F.filter fun f => Meet g f, R.mw o f ≤ R.a * R.mw o g := by
      intro f hf
      rw [mem_filter, hF, List.mem_toFinset] at hf
      have hfadj := R.adj f hf.1
      have key : ∀ s, (s = f.1 ∨ s = f.2) → (s = g.1 ∨ s = g.2) → R.mw o f ≤ R.a * R.mw o g := by
        intro s hsf hsg
        have h1 : R.w o s ≤ R.mw o g := by
          rcases hsg with rfl | rfl
          exacts [le_max_left _ _, le_max_right _ _]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 ha.le)
        have h2 : R.w o s ≤ R.a * R.w o s := le_mul_of_one_le_left (R.w_pos o s).le (by linarith)
        rcases hsf with rfl | rfl
        · exact max_le h2 (R.w_le_adj o hfadj.symm)
        · exact max_le (R.w_le_adj o hfadj) h2
      rcases hf.2 with h | h | h | h
      exacts [key g.1 (Or.inl h) (Or.inl rfl), key g.1 (Or.inr h) (Or.inl rfl),
        key g.2 (Or.inl h) (Or.inr rfl), key g.2 (Or.inr h) (Or.inr rfl)]
    have h1 : (∑ f ∈ F.filter (fun f => Meet g f), R.mw o f) ≤ 2 * d * (R.a * R.mw o g) := by
      refine (sum_le_card_nsmul _ _ _ hw).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg ha.le (R.mw_nonneg o g))
      exact_mod_cast hcard
    have h2 := mul_le_mul_of_nonneg_right h1 (R.pr_nonneg g D)
    have h3 := ex_mono q (R.W g) D (G := fun E => 2 * d * R.a * R.Phi o l E)
      fun E => ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) E
    rw [ex_smul] at h3
    simp only [Phi]
    linarith

/-! ### The mass is at most the disagreement -/

/-- On a geodesic from a full tile to a tile that is not full there is an edge with exactly one full end. -/
theorem exists_dis {D : Finset (Fin n)} {u v : Fin t} (hu : R.V u ⊆ D) (hv : ¬ R.V v ⊆ D) :
    ∃ f ∈ R.P, ∃ y, (y = f.1 ∨ y = f.2) ∧ R.Dis D f ∧ ¬ R.V y ⊆ D ∧
      R.H.dist u y + R.H.dist y v = R.H.dist u v := by
  obtain ⟨m, hm⟩ : ∃ m, R.H.dist u v = m := ⟨_, rfl⟩
  induction m generalizing v with
  | zero =>
    rw [(R.conn.preconnected u v).dist_eq_zero_iff] at hm
    exact absurd (hm ▸ hu) hv
  | succ m ih =>
    obtain ⟨z, hz, hzv⟩ := R.exists_pred u v m hm
    by_cases hzD : R.V z ⊆ D
    · rcases R.all z v hzv with h | h
      · exact ⟨_, h, v, Or.inr rfl, fun e => hv (e.1 hzD), hv, by simp⟩
      · exact ⟨_, h, v, Or.inl rfl, fun e => hv (e.2 hzD), hv, by simp⟩
    · obtain ⟨f, hf, y, hy, hd, hyD, he⟩ := ih hzD hz
      refine ⟨f, hf, y, hy, hd, hyD, le_antisymm ?_ (R.conn.dist_triangle)⟩
      have h1 := R.conn.dist_triangle (u := y) (v := z) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hzv] at h1
      omega

theorem Z_le_dis (o : Fin t) {D : Finset (Fin n)}
    (hZ : R.Z o D ≤ R.M o / 2) [DecidablePred (R.Dis D)] :
    R.Z o D ≤ 2 * R.a ^ 2 * ∑ f ∈ R.P.toFinset.filter (R.Dis D), R.mw o f := by
  classical
  set F := R.P.toFinset.filter (R.Dis D) with hF
  have ha := R.a_pos
  have ha2 := R.two_le_a
  have hI : 0 ≤ ∑ f ∈ F, R.mw o f := sum_nonneg fun f _ => R.mw_nonneg o f
  have hmem : ∀ f ∈ R.P, R.Dis D f → f ∈ F := fun f hf hd =>
    mem_filter.2 ⟨List.mem_toFinset.2 hf, hd⟩
  by_cases ho : R.V o ⊆ D
  · set nf : Fin t × Fin t → Fin t := fun f => if R.V f.1 ⊆ D then f.2 else f.1 with hnf
    have h1 : R.Z o D ≤ ∑ f ∈ F, ∑ v,
        (if R.H.dist o (nf f) + R.H.dist (nf f) v = R.H.dist o v then R.w o v else 0) := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      have h0 : ∀ f ∈ F, 0 ≤ (if R.H.dist o (nf f) + R.H.dist (nf f) v = R.H.dist o v then R.w o v else 0) :=
        fun f _ => by split_ifs <;> [exact (R.w_pos o v).le; exact le_rfl]
      by_cases hv : R.V v ⊆ D
      · rw [ite_eq_left hv]; exact sum_nonneg h0
      rw [ite_eq_right hv]
      obtain ⟨f, hf, y, hy, hd, hyD, he⟩ := R.exists_dis ho hv
      have hy' : nf f = y := by
        unfold Dis at hd
        simp only [hnf]
        rcases hy with rfl | rfl
        · rw [ite_eq_right hyD]
        · rw [ite_eq_left (by tauto)]
      refine le_trans (le_of_eq ?_) (single_le_sum h0 (hmem f hf hd))
      rw [hy', ite_eq_left he]
    have h2 : ∀ f ∈ F, (∑ v, if R.H.dist o (nf f) + R.H.dist (nf f) v = R.H.dist o v then R.w o v else 0) ≤
        2 * R.mw o f := by
      intro f _
      have h3 : R.w o (nf f) ≤ R.mw o f := by
        simp only [hnf]
        split_ifs
        exacts [le_max_right _ _, le_max_left _ _]
      have h4 : (∑ v, if R.H.dist o (nf f) + R.H.dist (nf f) v = R.H.dist o v then R.w o v else 0) ≤
          R.w o (nf f) * R.M (nf f) := by
        rw [M, mul_sum]
        refine sum_le_sum fun v _ => ?_
        split_ifs with h
        · refine le_of_eq ?_
          unfold w
          rw [← h, pow_add]
        · exact mul_nonneg (R.w_pos o _).le (R.w_pos _ v).le
      refine h4.trans ?_
      rw [mul_comm 2]
      exact mul_le_mul h3 (R.M_le_two _) (R.M_pos _).le (R.mw_nonneg o f)
    refine h1.trans ((sum_le_sum h2).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hI
  · have hfull : ∃ u, R.V u ⊆ D ∧ R.H.dist o u ≤ 2 := by
      by_contra h
      push Not at h
      have h1 : R.M o - R.Z o D ≤ ∑ v ∈ univ.filter (fun v => 2 < R.H.dist o v), R.w o v := by
        rw [M, Z, ← sum_sub_distrib, sum_filter]
        refine sum_le_sum fun v _ => ?_
        by_cases hv : R.V v ⊆ D
        · rw [ite_eq_left hv, ite_eq_left (h v hv), sub_zero]
        · rw [ite_eq_right hv, sub_self]
          split_ifs <;> [exact (R.w_pos o v).le; exact le_rfl]
      have := R.sum_far o
      have := R.one_le_M o
      linarith
    obtain ⟨u', hu', hdist⟩ := hfull
    obtain ⟨f, hf, y, hy, hd, -, he⟩ := R.exists_dis hu' ho
    have h1 : R.H.dist o y ≤ 2 := by
      rw [SimpleGraph.dist_comm]
      rw [SimpleGraph.dist_comm] at hdist
      omega
    have h2 : (1 / R.a) ^ 2 ≤ R.mw o f := by
      have h3 : (1 / R.a) ^ 2 ≤ R.w o y := pow_le_pow_of_le_one (div_nonneg one_pos.le ha.le)
        (by rw [div_le_one ha]; linarith) h1
      refine h3.trans ?_
      rcases hy with rfl | rfl
      exacts [le_max_left _ _, le_max_right _ _]
    have h4 : (1 / R.a) ^ 2 ≤ ∑ f ∈ F, R.mw o f :=
      h2.trans (single_le_sum (fun f _ => R.mw_nonneg o f) (hmem f hf hd))
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * R.a ^ 2 by positivity)
    have e : 2 * R.a ^ 2 * (1 / R.a) ^ 2 = 2 := by
      have := ha.ne'
      field_simp
    have := R.M_le_two o
    have := R.Z_le_M o D
    linarith

/-- **Drift of one round**, from a set with a full tile carrying at least half of the mass. -/
theorem round_drift (o : Fin t) {D : Finset (Fin n)}
    (hZ : R.Z o D ≤ R.M o / 2) : ex q (R.P.flatMap R.W) D (R.Z o) ≤ tileRho d * R.Z o D := by
  classical
  have ha := R.a_pos
  have hd : (0 : ℝ) < d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast R.hd
    linarith
  set I := ∑ f ∈ R.P.toFinset.filter (R.Dis D), R.mw o f with hI
  have h1 : I ≤ ∑ f ∈ R.P.toFinset, R.mw o f * R.hit f R.P D := by
    rw [hI, sum_filter]
    refine sum_le_sum fun f hf => ?_
    split_ifs with hd'
    · exact le_mul_of_one_le_right (R.mw_nonneg o f)
        (R.one_le_hit (fun _ h => h) (List.mem_toFinset.1 hf) hd')
    · exact mul_nonneg (R.mw_nonneg o f) (R.hit_nonneg _ _ _)
  have h2 := h1.trans (R.sum_hit_le o _ rfl R.P (fun _ h => h) D)
  have h3 := R.Z_le_dis o hZ
  have h4 := R.ex_Z_le o R.P (fun _ h => h) D
  have h5 : R.Z o D ≤ 4 * d * R.a ^ 3 * R.Phi o R.P D := by
    refine h3.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    ring
  have h6 : R.Z o D / (8 * d * (2 * d : ℝ) ^ 4) ≤ R.Phi o R.P D / (2 * R.a) := by
    have e : (2 * d : ℝ) = R.a := rfl
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_
    ring
  refine h4.trans ?_
  unfold tileRho
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  linarith

/-! ### A first full tile -/

def cnt (i : Fin t) (l : List (Fin t × Fin t)) : ℕ := (l.filter fun g => decide (g.1 = i ∨ g.2 = i)).length

theorem cnt_le (i : Fin t) : cnt i R.P ≤ d := by
  classical
  unfold cnt
  rw [← List.toFinset_card_of_nodup (R.nodup.filter _), List.toFinset_filter]
  refine le_trans (card_le_card fun x hx => ?_) (R.deg i)
  simpa only [mem_filter, decide_eq_true_eq] using hx

theorem keeps_full (i : Fin t) (l : List (Fin t × Fin t)) (hl : ∀ g ∈ l, g ∈ R.P) (D : Finset (Fin n))
    (hD : R.V i ⊆ D) : R.p ^ cnt i l ≤ ex q (l.flatMap R.W) D (fun E => if R.V i ⊆ E then 1 else 0) := by
  induction l generalizing D with
  | nil => simp [cnt, hD]
  | cons g l ih =>
    have hg := hl g (by simp)
    have hl' : ∀ x ∈ l, x ∈ R.P := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, ex_append]
    by_cases hm : g.1 = i ∨ g.2 = i
    · have e : cnt i (g :: l) = cnt i l + 1 := by
        unfold cnt; rw [List.filter_cons_of_pos (by simpa using hm), List.length_cons]
      have h1 : ∀ E, R.p ^ cnt i l * (if R.V g.1 ∪ R.V g.2 ⊆ E then 1 else 0) ≤
          ex q (l.flatMap R.W) E (fun E => if R.V i ⊆ E then 1 else 0) := by
        intro E
        split_ifs with h
        · rw [mul_one]
          refine ih hl' E ?_
          rcases hm with rfl | rfl
          exacts [union_subset_left h, union_subset_right h]
        · rw [mul_zero]
          exact ex_nonneg _ _ _ fun _ => by split_ifs <;> norm_num
      refine le_trans ?_ (ex_mono q (R.W g) D h1)
      rw [ex_smul, e, pow_succ]
      refine mul_le_mul_of_nonneg_left (R.full g hg D ?_) (pow_nonneg R.p_nonneg _)
      rcases hm with rfl | rfl
      exacts [Or.inl hD, Or.inr hD]
    · have e : cnt i (g :: l) = cnt i l := by
        unfold cnt; rw [List.filter_cons_of_neg (by simpa using hm)]
      rw [not_or] at hm
      have h := ex_le_of_outside (q := q) (R.inside g hg) D (F := fun _ => R.p ^ cnt i l)
        (G := fun E => ex q (l.flatMap R.W) E (fun E => if R.V i ⊆ E then 1 else 0)) fun E hE =>
          ih hl' E ((R.status_outside (g := g) hE (Ne.symm hm.1) (Ne.symm hm.2)).2 hD)
      rwa [ex_const, ← e] at h

theorem gets_full (i : Fin t) {y : Fin n} (hy : y ∈ R.V i) (l : List (Fin t × Fin t)) (hl : ∀ g ∈ l, g ∈ R.P)
    (hex : ∃ g ∈ l, g.1 = i ∨ g.2 = i) (D : Finset (Fin n)) (hD : y ∈ D) :
    1 / 2 * R.p ^ cnt i l ≤ ex q (l.flatMap R.W) D (fun E => if R.V i ⊆ E then 1 else 0) := by
  induction l generalizing D with
  | nil => simp at hex
  | cons g l ih =>
    have hg := hl g (by simp)
    have hl' : ∀ x ∈ l, x ∈ R.P := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, ex_append]
    by_cases hm : g.1 = i ∨ g.2 = i
    · have e : cnt i (g :: l) = cnt i l + 1 := by
        unfold cnt; rw [List.filter_cons_of_pos (by simpa using hm), List.length_cons]
      have h1 : ∀ E, R.p ^ cnt i l * (if R.V g.1 ∪ R.V g.2 ⊆ E then 1 else 0) ≤
          ex q (l.flatMap R.W) E (fun E => if R.V i ⊆ E then 1 else 0) := by
        intro E
        split_ifs with h
        · rw [mul_one]
          refine R.keeps_full i l hl' E ?_
          rcases hm with rfl | rfl
          exacts [union_subset_left h, union_subset_right h]
        · rw [mul_zero]
          exact ex_nonneg _ _ _ fun _ => by split_ifs <;> norm_num
      refine le_trans ?_ (ex_mono q (R.W g) D h1)
      rw [ex_smul]
      have hne : ¬ Disjoint D (R.V g.1 ∪ R.V g.2) := by
        refine not_disjoint_iff.2 ⟨y, hD, ?_⟩
        rcases hm with rfl | rfl
        exacts [mem_union_left _ hy, mem_union_right _ hy]
      have h2 := mul_le_mul_of_nonneg_left (R.seed g hg D hne) (pow_nonneg R.p_nonneg (cnt i l))
      refine le_trans ?_ h2
      rw [e, pow_succ, mul_comm (R.p ^ cnt i l) (1 / 2)]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg R.p_nonneg _) R.p_le) (by norm_num)
    · have e : cnt i (g :: l) = cnt i l := by
        unfold cnt; rw [List.filter_cons_of_neg (by simpa using hm)]
      have hex' : ∃ g ∈ l, g.1 = i ∨ g.2 = i := by
        obtain ⟨x, hx, hxi⟩ := hex
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [absurd hxi hm, ⟨x, hx, hxi⟩]
      rw [not_or] at hm
      have h := ex_le_of_outside (q := q) (R.inside g hg) D (F := fun _ => 1 / 2 * R.p ^ cnt i l)
        (G := fun E => ex q (l.flatMap R.W) E (fun E => if R.V i ⊆ E then 1 else 0)) fun E hE => by
          refine ih hl' hex' E ((hE y fun hm' => ?_).2 hD)
          rcases mem_union.1 hm' with h | h
          exacts [disjoint_left.1 (R.disj i g.1 (Ne.symm hm.1)) hy h,
            disjoint_left.1 (R.disj i g.2 (Ne.symm hm.2)) hy h]
      rwa [ex_const, ← e] at h

/-! ### Consensus -/

include R in
theorem nonempty_tiles {x : Fin n} : Nonempty (Fin t) := ⟨(R.cover x).choose⟩

/-- The smallest relative mass of the tiles that are not full. -/
def Psi [Nonempty (Fin t)] (D : Finset (Fin n)) : ℝ :=
  if Absorbed D then 0 else univ.inf' univ_nonempty fun o => R.Z o D / R.M o

theorem Psi_nonneg [Nonempty (Fin t)] (D : Finset (Fin n)) : 0 ≤ R.Psi D := by
  unfold Psi
  split_ifs
  exacts [le_rfl, le_inf' _ _ fun o _ => div_nonneg (R.Z_nonneg o D) (R.M_pos o).le]

theorem Psi_le [Nonempty (Fin t)] (o : Fin t) (D : Finset (Fin n)) : R.Psi D ≤ R.Z o D / R.M o := by
  unfold Psi
  split_ifs
  exacts [div_nonneg (R.Z_nonneg o D) (R.M_pos o).le, inf'_le _ (mem_univ o)]

theorem Psi_le_one [Nonempty (Fin t)] (D : Finset (Fin n)) : R.Psi D ≤ 1 := by
  obtain ⟨o⟩ := (inferInstance : Nonempty (Fin t))
  exact (R.Psi_le o D).trans ((div_le_one (R.M_pos o)).2 (R.Z_le_M o D))

theorem rel_le_half {o : Fin t} {D : Finset (Fin n)} (h : R.V o ⊆ D) : R.Z o D / R.M o ≤ 1 / 2 := by
  have h1 : R.Z o D ≤ R.M o - 1 := by
    have e : R.M o - R.Z o D = ∑ v, (R.w o v - if R.V v ⊆ D then 0 else R.w o v) := by
      rw [sum_sub_distrib]; rfl
    have h2 : R.w o o - (if R.V o ⊆ D then 0 else R.w o o) ≤
        ∑ v, (R.w o v - if R.V v ⊆ D then 0 else R.w o v) :=
      single_le_sum (f := fun v => R.w o v - if R.V v ⊆ D then 0 else R.w o v)
        (fun v _ => by split_ifs <;> [simp [(R.w_pos o v).le]; simp]) (mem_univ o)
    rw [ite_eq_left h, sub_zero, R.w_self, ← e] at h2
    linarith
  rw [div_le_iff₀ (R.M_pos o)]
  have := R.M_le_two o
  linarith

theorem round_contract [Nonempty (Fin t)] (D : Finset (Fin n)) :
    ex q (R.P.flatMap R.W) D R.Psi ≤ tileRho d * R.Psi D := by
  have hρ := tileRho_bounds R.hd
  by_cases hD : Absorbed D
  · rw [ex_of_absorbed q _ hD]; simp [Psi, hD]
  obtain ⟨o, -, ho⟩ := exists_mem_eq_inf' univ_nonempty fun o => R.Z o D / R.M o
  have hPsi : R.Psi D = R.Z o D / R.M o := by unfold Psi; rw [ite_eq_right hD]; exact ho
  by_cases hfull : ∃ u, R.V u ⊆ D
  · obtain ⟨u, hu⟩ := hfull
    have hZ : R.Z o D ≤ R.M o / 2 := by
      have h1 : R.Z o D / R.M o ≤ 1 / 2 := by
        rw [← ho]; exact (inf'_le _ (mem_univ u)).trans (R.rel_le_half hu)
      rw [div_le_iff₀ (R.M_pos o)] at h1
      linarith
    refine (ex_mono _ _ _ fun E => R.Psi_le o E).trans ?_
    have e : ∀ E, R.Z o E / R.M o = (R.M o)⁻¹ * R.Z o E := fun E => div_eq_inv_mul _ _
    rw [hPsi]
    simp only [e]
    rw [ex_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (R.round_drift o hZ) (inv_nonneg.2 (R.M_pos o).le)
  · have h1 : R.Psi D = 1 := by
      have e : ∀ i, R.Z i D = R.M i := fun i =>
        sum_congr rfl fun v _ => ite_eq_right fun h => hfull ⟨v, h⟩
      rw [hPsi, e, div_self (R.M_pos o).ne']
    obtain ⟨y, hy⟩ : D.Nonempty := by
      rw [nonempty_iff_ne_empty]; exact fun h => hD (Or.inl h)
    obtain ⟨i, hi⟩ := R.cover y
    have h2 := R.gets_full i hi R.P (fun _ h => h) (R.meets i) D hy
    have h3 : 3 / 4 ≤ R.p ^ cnt i R.P := by
      have h4 := one_add_mul_le_pow (a := R.p - 1) (by linarith [R.p_nonneg]) (cnt i R.P)
      rw [add_sub_cancel] at h4
      refine le_trans ?_ h4
      have h5 : (cnt i R.P : ℝ) * (1 - R.p) ≤ d * (1 - R.p) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast R.cnt_le i) (sub_nonneg.2 R.p_le)
      have := R.p_deg
      linarith
    have h6 : ∀ E, R.Psi E ≤ 1 + (-(1 / 2)) * (if R.V i ⊆ E then 1 else 0) := by
      intro E
      split_ifs with h
      · exact ((R.Psi_le i E).trans (R.rel_le_half h)).trans (by norm_num)
      · simpa using R.Psi_le_one E
    refine (ex_mono _ _ _ h6).trans ?_
    rw [ex_add, ex_const, ex_smul, h1, mul_one]
    linarith [hρ.1]

/-- **Consensus in `k` rounds**, from one site. -/
theorem tile_tail {Dm : ℕ} (hD : ∀ u v, R.H.dist u v ≤ Dm) (k : ℕ) (y : Fin n) :
    ex q (List.replicate k (R.P.flatMap R.W)).flatten {y} notAbs ≤ 2 * (2 * d : ℝ) ^ Dm * tileRho d ^ k := by
  have : Nonempty (Fin t) := R.nonempty_tiles (x := y)
  have hρ := tileRho_bounds R.hd
  have hρ0 : 0 ≤ tileRho d := by linarith [hρ.1]
  have hiter : ∀ k D, ex q (List.replicate k (R.P.flatMap R.W)).flatten D R.Psi ≤ tileRho d ^ k * R.Psi D := by
    intro k
    induction k with
    | zero => intro D; simp
    | succ k ih =>
      intro D
      rw [List.replicate_succ, List.flatten_cons, ex_append]
      refine (ex_mono _ _ _ ih).trans ?_
      rw [ex_smul, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (R.round_contract D) (pow_nonneg hρ0 _)
  have ha := R.a_pos
  have ha2 := R.two_le_a
  have hbad : ∀ D, notAbs D ≤ 2 * R.a ^ Dm * R.Psi D := by
    intro D
    by_cases hA : Absorbed D
    · simp [notAbs, Psi, hA]
    obtain ⟨x, hx⟩ : ∃ x, x ∉ D := by
      by_contra h
      push Not at h
      exact hA (Or.inr (eq_univ_iff_forall.2 h))
    obtain ⟨v, hv⟩ := R.cover x
    have hvD : ¬ R.V v ⊆ D := fun h => hx (h hv)
    have h1 : (2 * R.a ^ Dm)⁻¹ ≤ R.Psi D := by
      unfold Psi
      rw [ite_eq_right hA]
      refine le_inf' _ _ fun o _ => ?_
      have h2 : (1 / R.a) ^ Dm ≤ R.Z o D := by
        refine le_trans (pow_le_pow_of_le_one (div_nonneg one_pos.le ha.le)
          (by rw [div_le_one ha]; linarith) (hD o v)) ?_
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun v => if R.V v ⊆ D then 0 else R.w o v)
          (fun v _ => by split_ifs <;> [exact le_rfl; exact (R.w_pos o v).le]) (mem_univ v))
        rw [ite_eq_right hvD]; rfl
      rw [le_div_iff₀ (R.M_pos o)]
      refine le_trans ?_ h2
      rw [one_div, inv_pow, mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc]
      refine mul_le_of_le_one_right (inv_nonneg.2 (pow_nonneg ha.le _)) ?_
      have := R.M_le_two o
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * R.a ^ Dm by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at h3
    simpa [notAbs, hA] using h3
  have h := ex_mono q (List.replicate k (R.P.flatMap R.W)).flatten {y} hbad
  rw [ex_smul] at h
  have h2 := (hiter k {y}).trans
    (mul_le_of_le_one_right (pow_nonneg hρ0 k) (R.Psi_le_one {y}))
  exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

end TileRound

end StrongKDesign.Chosen

end
