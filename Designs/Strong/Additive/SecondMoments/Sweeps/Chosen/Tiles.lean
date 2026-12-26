import Designs.Strong.Additive.SecondMoments.Sweeps.Chosen.Block
import Designs.TwoCopies.WeightFunction.MovingWeights

/-!
# Consensus of the biased voter model in rounds of tile-pair updates

The sites are cut into tiles `V i`, which are the vertices of a connected graph `H` of degree at most `d`. A round runs,
for every edge `g` of `H` once, a gate list `W g` inside the union of the two tiles of `g` which fills the union with
probability at least `p` once one of the two tiles is full, and with probability at least `1/2` once the union is not
empty. A tile is full when all of its sites are in the set.

A round is a list of updates of the edges of `H` in the sense of `Designs/TwoCopies/WeightFunction/MovingWeights.lean`,
with the full tiles as active vertices. With `λ = 2d` one round multiplies the smallest relative weight of the tiles that
are not full by at most `5/6` in expectation, as soon as some tile is full. If no tile is full, one round makes some tile
full with probability at least `3/8`.

## Main result

* `tile_tail`: from one site, `k` rounds fail to reach consensus with probability at most `2 (2d)^D ρ^k`, where
  `D` bounds the diameter of `H` and `ρ = 5/6`.
-/

open Finset

noncomputable section

namespace StrongKDesign.Chosen

open StrongDesign StrongDesign.Coins StrongDesign.Moving

variable {n q t : ℕ}

/-- The contraction factor of one round. -/
def tileRho : ℝ := 5 / 6

theorem tileRho_bounds : 13 / 16 ≤ tileRho ∧ tileRho < 1 := by unfold tileRho; norm_num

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

include R in
theorem one_le_d : (1 : ℝ) ≤ d := by exact_mod_cast R.hd

theorem p_nonneg : 0 ≤ R.p := by
  have h := R.p_gap
  have h1 : 0 ≤ (2 * d : ℝ) * (1 - R.p) := mul_nonneg (by positivity) (sub_nonneg.2 R.p_le)
  linarith

/-! ### The tile graph -/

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

/-- At `λ = 2d` the weights `λ^{-dist}` have total at most `2`. -/
theorem volW_le_two (o : Fin t) : volW R.H (2 * d) o ≤ 2 := by
  classical
  have hd := R.one_le_d
  have hdeg : ∀ v, R.H.degree v ≤ d := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    exact R.card_adj v
  refine (omegaDegree t R.H d (2 * d) o R.conn hdeg (by linarith only [hd]) (by linarith only [hd])).trans ?_
  unfold omegaDeg
  have h : (d : ℝ) / (2 * d - d + 1) ≤ 1 := by
    rw [div_le_one (by linarith only [hd])]
    linarith only
  linarith only [h]

theorem status_outside {g : Fin t × Fin t} {D D' : Finset (Fin n)}
    (h : ∀ x ∉ R.V g.1 ∪ R.V g.2, x ∈ D' ↔ x ∈ D) {v : Fin t} (h1 : v ≠ g.1) (h2 : v ≠ g.2) :
    R.V v ⊆ D' ↔ R.V v ⊆ D := by
  have key : ∀ x ∈ R.V v, (x ∈ D' ↔ x ∈ D) := fun x hx => h x fun hm => by
    rcases mem_union.1 hm with hm | hm
    exacts [disjoint_left.1 (R.disj v g.1 h1) hx hm, disjoint_left.1 (R.disj v g.2 h2) hx hm]
  exact ⟨fun hs x hx => (key x hx).1 (hs hx), fun hs x hx => (key x hx).2 (hs hx)⟩

/-- The full tiles. -/
def act (D : Finset (Fin n)) : Finset (Fin t) := univ.filter fun v => R.V v ⊆ D

theorem mem_act {D : Finset (Fin n)} {v : Fin t} : v ∈ R.act D ↔ R.V v ⊆ D := by simp [act]

/-- The gate list of a tile pair is an update of its edge. -/
theorem fires {g : Fin t × Fin t} (hg : g ∈ R.P) : Fires q R.act R.p (R.W g) g.1 g.2 where
  ne := (R.adj g hg).ne
  outside D F F' h := ex_le_of_outside (R.inside g hg) D fun D' hD' => h D' fun z h1 h2 => by
    rw [R.mem_act, R.mem_act]
    exact R.status_outside hD' h1 h2
  stay D h1 h2 F := ex_of_settled (R.inside g hg) (Or.inr (union_subset (R.mem_act.1 h1) (R.mem_act.1 h2))) F
  fill D h := by
    refine (R.full g hg D (h.imp R.mem_act.1 R.mem_act.1)).trans_eq (ex_congr _ _ _ fun D' => ?_)
    simp only [R.mem_act, union_subset_iff]

/-- The two edges share a tile. -/
def Meet (g f : Fin t × Fin t) : Prop := g.1 = f.1 ∨ g.1 = f.2 ∨ g.2 = f.1 ∨ g.2 = f.2

instance : DecidableRel (Meet (t := t)) := fun g f => by unfold Meet; infer_instance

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

/-- The smallest relative weight of the tiles that are not full. -/
def Psi : Finset (Fin n) → ℝ := pot R.H (2 * d) R.act

theorem Psi_le (D : Finset (Fin n)) : R.Psi D ≤ 1 := by
  have hl0 : (0 : ℝ) < 2 * d := by linarith only [R.one_le_d]
  unfold Psi
  by_cases hD : D = ∅
  · rw [hD, pot_empty]; exact zero_le_one
  obtain ⟨y, -⟩ := nonempty_iff_ne_empty.2 hD
  obtain ⟨o⟩ := R.nonempty_tiles (x := y)
  rw [pot_of_ne hD]
  refine (relW_le o _).trans ((div_le_one (lt_of_lt_of_le one_pos (one_le_volW _ hl0 o))).2 ?_)
  linarith only [massW_add_defW R.H (2 * d) o (R.act D), massW_nonneg R.H hl0 o (R.act D)]

theorem Psi_le_half {D : Finset (Fin n)} (h : (R.act D).Nonempty) : R.Psi D ≤ 1 / 2 := by
  have hl0 : (0 : ℝ) < 2 * d := by linarith only [R.one_le_d]
  unfold Psi pot
  split_ifs
  · norm_num
  · exact (relW_le_of_nonempty hl0 R.volW_le_two h).trans (by norm_num)

theorem round_contract (D : Finset (Fin n)) : ex q (R.P.flatMap R.W) D R.Psi ≤ tileRho * R.Psi D := by
  by_cases hD : D = ∅
  · rw [ex_of_absorbed q _ (Or.inl hD), hD]; simp [Psi, pot_empty]
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hD
  have := R.nonempty_tiles (x := y)
  have hd := R.one_le_d
  have hl0 : (0 : ℝ) < 2 * d := by linarith only [hd]
  by_cases hfull : (R.act D).Nonempty
  · refine pot_contract hl0 hD fun o ho => ?_
    obtain ⟨h1, h2, h3, h4⟩ := rate_le (Q := 4 * d + 1) (Ω := 2) (by linarith only [hd] : (1 : ℝ) ≤ 2 * d)
      (by linarith only [hd]) R.volW_le_two one_le_two
    refine (window_le (p := R.p) R.conn (by linarith only [hd]) (by linarith only [hd]) h1 h2 h3 h4 R.p_le
      (by linarith only [R.p_gap]) R.P (fun g hg => R.fires hg) (fun g hg => R.adj g hg) (fun i j hij => ?_)
      hfull ho).trans (mul_le_mul_of_nonneg_right ?_ (defW_nonneg _ hl0 o _))
    · rcases R.all i j hij with h | h
      exacts [⟨_, h, rfl⟩, ⟨_, h, Sym2.eq_swap⟩]
    · have h5 : (1 : ℝ) / 6 ≤ (4 * d + 1 - 2 * d) / ((4 * d + 1 + 2 * d) * 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith only [hd])]
        linarith only
      unfold tileRho
      linarith only [h5]
  · have h1 : R.Psi D = 1 := by
      obtain ⟨o, -, he⟩ := exists_isMin R.H (2 * d) (R.act D)
      rw [Psi, pot_of_ne hD, he, not_nonempty_iff_eq_empty.1 hfull]
      have hv := lt_of_lt_of_le one_pos (one_le_volW R.H hl0 o)
      simp only [defW, compl_empty]
      exact div_self hv.ne'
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
      · exact (R.Psi_le_half ⟨i, R.mem_act.2 h⟩).trans (by norm_num)
      · simpa using R.Psi_le E
    refine (ex_mono _ _ _ h6).trans ?_
    rw [ex_add, ex_const, ex_smul, h1, mul_one]
    linarith [tileRho_bounds.1]

/-- **Consensus in `k` rounds**, from one site. -/
theorem tile_tail {Dm : ℕ} (hD : ∀ u v, R.H.dist u v ≤ Dm) (k : ℕ) (y : Fin n) :
    ex q (List.replicate k (R.P.flatMap R.W)).flatten {y} notAbs ≤ 2 * (2 * d : ℝ) ^ Dm * tileRho ^ k := by
  have : Nonempty (Fin t) := R.nonempty_tiles (x := y)
  have hρ0 : 0 ≤ tileRho := by linarith [tileRho_bounds.1]
  have hiter : ∀ k D, ex q (List.replicate k (R.P.flatMap R.W)).flatten D R.Psi ≤ tileRho ^ k * R.Psi D := by
    intro k
    induction k with
    | zero => intro D; simp
    | succ k ih =>
      intro D
      rw [List.replicate_succ, List.flatten_cons, ex_append]
      refine (ex_mono _ _ _ ih).trans ?_
      rw [ex_smul, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (R.round_contract D) (pow_nonneg hρ0 _)
  have hd := R.one_le_d
  have hl1 : (1 : ℝ) ≤ 2 * d := by linarith only [hd]
  have hl0 : (0 : ℝ) < 2 * d := by linarith only [hd]
  have hbad : ∀ D, notAbs D ≤ 2 * (2 * d : ℝ) ^ Dm * R.Psi D := by
    intro D
    by_cases hA : Absorbed D
    · simp only [notAbs, hA, ↓reduceIte]
      exact mul_nonneg (by positivity) (pot_nonneg hl0 D)
    obtain ⟨x, hx⟩ : ∃ x, x ∉ D := by
      by_contra h
      push Not at h
      exact hA (Or.inr (eq_univ_iff_forall.2 h))
    obtain ⟨v, hv⟩ := R.cover x
    have hvD : v ∉ R.act D := fun h => hx (R.mem_act.1 h hv)
    obtain ⟨o, -, he⟩ := exists_isMin R.H (2 * d) (R.act D)
    have h1 : ((2 * d : ℝ) ^ Dm)⁻¹ ≤ defW R.H (2 * d) o (R.act D) := by
      refine le_trans ?_ (single_le_sum (f := fun z => kWt R.H (2 * d) o z) (fun z _ => (kWt_pos R.H hl0 o z).le)
        (mem_compl.2 hvD))
      rw [← inv_pow]
      exact pow_le_pow_of_le_one (inv_nonneg.2 hl0.le) (inv_le_one_of_one_le₀ hl1) (hD o v)
    have hv0 := lt_of_lt_of_le one_pos (one_le_volW R.H hl0 o)
    simp only [notAbs, hA, ↓reduceIte]
    rw [Psi, pot_of_ne fun h => hA (Or.inl h), he, mul_div_assoc', le_div_iff₀ hv0, one_mul, mul_assoc]
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hl0.le Dm)
    rw [mul_inv_cancel₀ (pow_pos hl0 Dm).ne'] at h2
    linarith only [h2, R.volW_le_two o]
  have h := ex_mono q (List.replicate k (R.P.flatMap R.W)).flatten {y} hbad
  rw [ex_smul] at h
  have h2 := (hiter k {y}).trans (mul_le_of_le_one_right (pow_nonneg hρ0 k) (R.Psi_le {y}))
  exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

end TileRound

end StrongKDesign.Chosen

end
