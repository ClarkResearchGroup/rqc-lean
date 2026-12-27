import Misc.Designs.Sharpenings.SlowestGraph.Boundary
import Misc.Designs.Sharpenings.SlowestGraph.Lower
import Misc.Designs.Sharpenings.SlowestGraphWeak.Statement
import Misc.Designs.Sharpenings.SlowestGraphWeak.Trace

/-!
# Walls on the path of a lollipop

On a lollipop with `L` path sites an initial segment of the path is a set of sites with one boundary edge. Under the
chain on sets it becomes a longer or a shorter segment with weight at least `β/E` each, `β = q/(q² + 1)`, and stays with
weight at least `1 - 1/E`. So the segments contribute to the trace of `T` gates at least as much as a tridiagonal
matrix, and a weak 2-design with relative error `ε` needs many gates.

## Main results

* `pathMat_le`: comparison with the tridiagonal matrix.
* `lollipop_trace_lower`: `(L - 2 m) (1 - κ/E)^T ≤ 8 m ε`, `κ = 1 - 2 β cos (π / (2 m))`, for every `m ≥ 1`.
* `one_sub_cWall_le`, `exp_neg_le_pow`, `gates_arith`, `path_length`: the estimates for real numbers that turn this into
  a number of gates. They do not depend on the rest of the file.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration
open StrongKDesign (reE reW)
open ApproxDesign (IsRelativeDesign randomEdgeLaw)

open private lollipop_adj from Misc.Designs.Sharpenings.SlowestGraph.Boundary
open private pair_weight_le from Misc.Designs.Sharpenings.SlowestGraph.Lower

/-! ## Initial segments -/

/-- The first `m` sites. -/
def wall (n m : ℕ) : Finset (Fin n) := univ.filter fun z => z.1 < m

theorem mem_wall {n m : ℕ} {z : Fin n} : z ∈ wall n m ↔ z.1 < m := by
  unfold wall
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ z, h⟩⟩

private theorem wall_ne {n c d : ℕ} (hd : d ≤ n) (hcd : c < d) : wall n c ≠ wall n d := fun e => by
  have h1 : (⟨c, lt_of_lt_of_le hcd hd⟩ : Fin n) ∈ wall n d := mem_wall.2 hcd
  rw [← e] at h1
  exact lt_irrefl c (mem_wall.1 h1)

/-- For `a < b` the site `a` lies in the longer segment only. -/
theorem wall_inj {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (h : wall n a = wall n b) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd h (wall_ne hb h1)
  · exact h1
  · exact absurd h.symm (wall_ne ha h1)

/-- It contains the site `0` and not the site `m`. -/
theorem isLive_wall {n m : ℕ} (h1 : 1 ≤ m) (h2 : m < n) : IsLive (wall n m) := by
  have h0 : 0 < m := h1
  have h3 : (⟨0, h0.trans h2⟩ : Fin n) ∈ wall n m := mem_wall.2 h0
  have h4 : wall n m ≠ (univ : Finset (Fin n)) := fun e => by
    have h5 : (⟨m, h2⟩ : Fin n) ∈ wall n m := by
      rw [e]
      exact Finset.mem_univ _
    exact lt_irrefl m (mem_wall.1 h5)
  have h6 : (wall n m).Nonempty ∧ wall n m ≠ (univ : Finset (Fin n)) := ⟨⟨_, h3⟩, h4⟩
  exact h6

/-! ## One gate on an initial segment -/

variable {n L : ℕ}

/-- **Only one edge crosses.** The edges of the complete graph do not, because `m + 1 ≤ L`. -/
theorem lollipop_cross_wall {m : ℕ} (hm : m + 1 ≤ L) {e : Edge n} (he : (lollipop n L).Adj e.1.1 e.1.2)
    (hc : IsCross (wall n (m + 1)) (toGate e)) :
    (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m) := by
  have h1 := ((lollipop_adj e.1.1 e.1.2).1 he).2
  have h2 : ¬ (e.1.1 ∈ wall n (m + 1) ↔ e.1.2 ∈ wall n (m + 1)) := hc
  have h3 : ¬ (e.1.1.1 < m + 1 ↔ e.1.2.1 < m + 1) := fun h => h2 (mem_wall.trans (h.trans mem_wall.symm))
  omega

/-- The lollipop has an edge. -/
private theorem reE_lollipop_pos (hL : L < n) {m : ℕ} (hm : m + 1 ≤ L) : 0 < reE (lollipop n L) :=
  StrongKDesign.reE_pos (by omega) (SlowestGraph.lollipop_connected (by omega))

private theorem reW_of_adj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {e : Edge n} (he : G.Adj e.1.1 e.1.2) :
    reW G e = 1 / (2 * (reE G : ℝ)) := by
  unfold reW
  exact ite_eq_left he

private theorem reW_of_not_adj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {e : Edge n}
    (he : ¬ G.Adj e.1.1 e.1.2) : reW G e = 0 := by
  unfold reW
  exact ite_eq_right he

/-- A gate that does not cross the set leaves it unchanged. -/
private theorem charMat_of_not_cross (q : ℝ) {e : Gate n} {A : Finset (Fin n)} (h : ¬ IsCross A e) :
    charMat q e A A = 1 := by
  unfold charMat
  rw [ite_eq_right h, ite_eq_left rfl]

/-- A gate that crosses the set removes its ends or adds them, with weight at least `β` each. -/
private theorem beta_le_charMat {q : ℝ} (hq : 1 < q) {e : Gate n} {A U : Finset (Fin n)} (hc : IsCross A e)
    (hU : U = A \ {e.fst, e.snd} ∨ U = A ∪ {e.fst, e.snd}) : beta q ≤ charMat q e U A := by
  unfold charMat
  rw [ite_eq_left hc]
  refine le_mul_of_one_le_right (RelativeLower.beta_pos hq).le ?_
  rcases hU with h | h
  · rw [ite_eq_left h]
    split_ifs <;> norm_num
  · rw [ite_eq_left h]
    split_ifs <;> norm_num

/-- **The segment stays.** Every gate leaves it unchanged, except on the edge between the sites `m` and `m + 1`, which
has weight at most `1/E`. -/
theorem one_sub_le_avgCharMat_wall {q : ℝ} (hq : 1 < q) (hL : L < n) {m : ℕ} (hm : m + 1 ≤ L) :
    1 - 1 / (reE (lollipop n L) : ℝ) ≤
      avgCharMat q (reW (lollipop n L)) (wall n (m + 1)) (wall n (m + 1)) := by
  have hterm : ∀ e : Edge n, reW (lollipop n L) e -
      (if (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m) then reW (lollipop n L) e else 0) ≤
        reW (lollipop n L) e * charMat q (toGate e) (wall n (m + 1)) (wall n (m + 1)) := by
    intro e
    by_cases hp : (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m)
    · rw [ite_eq_left hp, sub_self]
      exact mul_nonneg (StrongKDesign.reW_nonneg (lollipop n L) e) (charMat_nonneg hq (toGate e) _ _)
    · rw [ite_eq_right hp, sub_zero]
      by_cases he : (lollipop n L).Adj e.1.1 e.1.2
      · have hc : ¬ IsCross (wall n (m + 1)) (toGate e) := fun hc => hp (lollipop_cross_wall hm he hc)
        exact le_of_eq (by rw [charMat_of_not_cross q hc, mul_one])
      · exact le_of_eq (by rw [reW_of_not_adj (lollipop n L) (e := e) he, zero_mul])
  have h1 : ∑ e : Edge n, (reW (lollipop n L) e -
      (if (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m) then reW (lollipop n L) e else 0)) =
        1 - ∑ e : Edge n, (if (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m)
          then reW (lollipop n L) e else 0) := by
    rw [Finset.sum_sub_distrib, StrongKDesign.sum_reW (reE_lollipop_pos hL hm)]
  have h2 := pair_weight_le (lollipop n L) m (by omega)
  calc 1 - 1 / (reE (lollipop n L) : ℝ) ≤
        1 - ∑ e : Edge n, (if (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m)
          then reW (lollipop n L) e else 0) := sub_le_sub_left h2 1
    _ = ∑ e : Edge n, (reW (lollipop n L) e -
          (if (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m)
            then reW (lollipop n L) e else 0)) := h1.symm
    _ ≤ ∑ e, reW (lollipop n L) e * charMat q (toGate e) (wall n (m + 1)) (wall n (m + 1)) :=
        Finset.sum_le_sum fun e _ => hterm e
    _ = avgCharMat q (reW (lollipop n L)) (wall n (m + 1)) (wall n (m + 1)) :=
        (avgCharMat_apply q (reW (lollipop n L)) (wall n (m + 1)) (wall n (m + 1))).symm

private theorem isCross_wall {m : ℕ} {e : Gate n}
    (h : (e.fst.1 = m ∧ e.snd.1 = m + 1) ∨ (e.fst.1 = m + 1 ∧ e.snd.1 = m)) : IsCross (wall n (m + 1)) e := by
  have h1 : ¬ (e.fst.1 < m + 1 ↔ e.snd.1 < m + 1) := by omega
  have h2 : ¬ (e.fst ∈ wall n (m + 1) ↔ e.snd ∈ wall n (m + 1)) := fun h3 =>
    h1 (mem_wall.symm.trans (h3.trans mem_wall))
  exact h2

private theorem wall_eq_sdiff {m : ℕ} {e : Gate n}
    (h : (e.fst.1 = m ∧ e.snd.1 = m + 1) ∨ (e.fst.1 = m + 1 ∧ e.snd.1 = m)) :
    wall n m = wall n (m + 1) \ {e.fst, e.snd} := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_wall, Fin.ext_iff]
  omega

private theorem wall_eq_union {m : ℕ} {e : Gate n}
    (h : (e.fst.1 = m ∧ e.snd.1 = m + 1) ∨ (e.fst.1 = m + 1 ∧ e.snd.1 = m)) :
    wall n (m + 2) = wall n (m + 1) ∪ {e.fst, e.snd} := by
  ext z
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_wall, Fin.ext_iff]
  omega

/-- The two directions of the pair `m`, `m + 1`. -/
private theorem exists_two_edges {m : ℕ} (hm : m + 1 < n) : ∃ e₁ e₂ : Edge n,
    (e₁.1.1.1 = m ∧ e₁.1.2.1 = m + 1) ∧ (e₂.1.1.1 = m + 1 ∧ e₂.1.2.1 = m) ∧ e₁ ≠ e₂ := by
  have hab : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) ≠ ⟨m + 1, hm⟩ := fun h => by
    have h1 := congrArg Fin.val h
    have h2 : m = m + 1 := h1
    omega
  refine ⟨⟨(⟨m, Nat.lt_of_succ_lt hm⟩, ⟨m + 1, hm⟩), hab⟩, ⟨(⟨m + 1, hm⟩, ⟨m, Nat.lt_of_succ_lt hm⟩), hab.symm⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun h => ?_⟩
  have h1 := congrArg (fun f : Edge n => f.1.1) h
  exact hab h1

/-- The two directions of the edge between the sites `m` and `m + 1` have weight `1 / (2 E)` each. -/
private theorem beta_div_le_aux {q : ℝ} (hq : 1 < q) (hL : L < n) {m : ℕ} (hm : m + 1 ≤ L) {U : Finset (Fin n)}
    (hU : ∀ e : Edge n, (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m) →
      beta q ≤ charMat q (toGate e) U (wall n (m + 1))) :
    beta q / (reE (lollipop n L) : ℝ) ≤ avgCharMat q (reW (lollipop n L)) U (wall n (m + 1)) := by
  have hterm : ∀ e : Edge n, (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m) →
      1 / (2 * (reE (lollipop n L) : ℝ)) * beta q ≤
        reW (lollipop n L) e * charMat q (toGate e) U (wall n (m + 1)) := by
    intro e he
    have h1 : (e.1.1.1 + 1 = e.1.2.1 ∨ (L ≤ e.1.1.1 ∧ L ≤ e.1.2.1)) ∨
        (e.1.2.1 + 1 = e.1.1.1 ∨ (L ≤ e.1.2.1 ∧ L ≤ e.1.1.1)) := by omega
    have h2 : (lollipop n L).Adj e.1.1 e.1.2 := (lollipop_adj e.1.1 e.1.2).2 ⟨e.2, h1⟩
    have h3 : 0 ≤ 1 / (2 * (reE (lollipop n L) : ℝ)) := by positivity
    rw [reW_of_adj (lollipop n L) (e := e) h2]
    exact mul_le_mul_of_nonneg_left (hU e he) h3
  obtain ⟨e₁, e₂, h₁, h₂, hne⟩ := exists_two_edges (n := n) (m := m) (by omega)
  calc beta q / (reE (lollipop n L) : ℝ) =
        1 / (2 * (reE (lollipop n L) : ℝ)) * beta q + 1 / (2 * (reE (lollipop n L) : ℝ)) * beta q := by ring
    _ ≤ reW (lollipop n L) e₁ * charMat q (toGate e₁) U (wall n (m + 1)) +
          reW (lollipop n L) e₂ * charMat q (toGate e₂) U (wall n (m + 1)) :=
        add_le_add (hterm e₁ (Or.inl h₁)) (hterm e₂ (Or.inr h₂))
    _ = ∑ e ∈ ({e₁, e₂} : Finset (Edge n)), reW (lollipop n L) e * charMat q (toGate e) U (wall n (m + 1)) :=
        (Finset.sum_pair (f := fun e : Edge n => reW (lollipop n L) e * charMat q (toGate e) U (wall n (m + 1)))
          hne).symm
    _ ≤ ∑ e, reW (lollipop n L) e * charMat q (toGate e) U (wall n (m + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ =>
          mul_nonneg (StrongKDesign.reW_nonneg (lollipop n L) e) (charMat_nonneg hq (toGate e) U (wall n (m + 1)))
    _ = avgCharMat q (reW (lollipop n L)) U (wall n (m + 1)) :=
        (avgCharMat_apply q (reW (lollipop n L)) U (wall n (m + 1))).symm

/-- **The segment moves**, to the segment with one site less and to the one with one site more, each with weight at
least `β/E`: a gate on the edge between the sites `m` and `m + 1` removes the site `m` or adds the site `m + 1`. -/
theorem beta_div_le_avgCharMat_wall {q : ℝ} (hq : 1 < q) (hL : L < n) {m : ℕ} (hm : m + 1 ≤ L) :
    beta q / (reE (lollipop n L) : ℝ) ≤ avgCharMat q (reW (lollipop n L)) (wall n m) (wall n (m + 1)) ∧
      beta q / (reE (lollipop n L) : ℝ) ≤
        avgCharMat q (reW (lollipop n L)) (wall n (m + 2)) (wall n (m + 1)) :=
  ⟨beta_div_le_aux hq hL hm fun e he =>
      beta_le_charMat hq (isCross_wall (e := toGate e) he) (Or.inl (wall_eq_sdiff (e := toGate e) he)),
    beta_div_le_aux hq hL hm fun e he =>
      beta_le_charMat hq (isCross_wall (e := toGate e) he) (Or.inr (wall_eq_union (e := toGate e) he))⟩

/-- **Comparison with the tridiagonal matrix.** On the diagonal the segment stays, next to the diagonal it moves by one
site, and the other entries of the tridiagonal matrix are `0`. -/
theorem pathMat_le {q : ℝ} (hq : 1 < q) (hL : L < n) (i j : Fin L) :
    pathMat L (1 - 1 / (reE (lollipop n L) : ℝ)) (beta q / (reE (lollipop n L) : ℝ)) i j ≤
      avgCharMat q (reW (lollipop n L)) (wall n (i.1 + 1)) (wall n (j.1 + 1)) := by
  have hj : j.1 + 1 ≤ L := j.2
  change (if i = j then 1 - 1 / (reE (lollipop n L) : ℝ) else
    if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then beta q / (reE (lollipop n L) : ℝ) else 0) ≤
      avgCharMat q (reW (lollipop n L)) (wall n (i.1 + 1)) (wall n (j.1 + 1))
  by_cases hij : i = j
  · rw [ite_eq_left hij, hij]
    exact one_sub_le_avgCharMat_wall hq hL hj
  · rw [ite_eq_right hij]
    by_cases h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · rw [ite_eq_left h]
      rcases h with h1 | h1
      · rw [h1]
        exact (beta_div_le_avgCharMat_wall hq hL hj).1
      · have h2 : i.1 + 1 = j.1 + 2 := by omega
        rw [h2]
        exact (beta_div_le_avgCharMat_wall hq hL hj).2
    · rw [ite_eq_right h]
      exact avgCharMat_nonneg hq (StrongKDesign.reW_nonneg (lollipop n L)) _ _

/-! ## The trace -/

private theorem pathMat_entry_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (i j : Fin L) : 0 ≤ pathMat L x y i j := by
  change 0 ≤ (if i = j then x else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then y else 0)
  split_ifs
  · exact hx
  · exact hy
  · exact le_refl 0

/-- The diagonal entry of the `T`-th power at one segment, away from the ends of the path. -/
private theorem pow_le_wall_diag {q : ℝ} (hq : 1 < q) {m : ℕ} (hL : L < n) (hm : 1 ≤ m)
    (hE : 2 ≤ reE (lollipop n L)) (T : ℕ) {j : ℕ} (h1 : m ≤ j) (h2 : j + m < L) :
    (1 - (1 - cWall (2 * m) q) / (reE (lollipop n L) : ℝ)) ^ T ≤
      4 * (m : ℝ) * (avgCharMat q (reW (lollipop n L)) ^ T) (wall n (j + 1)) (wall n (j + 1)) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin L, k.1 = j := ⟨⟨j, by omega⟩, rfl⟩
  subst hk
  have hE' : (2 : ℝ) ≤ (reE (lollipop n L) : ℝ) := by exact_mod_cast hE
  have hE0 : (0 : ℝ) ≤ (reE (lollipop n L) : ℝ) := Nat.cast_nonneg _
  have hx : 1 / 2 ≤ 1 - 1 / (reE (lollipop n L) : ℝ) := by
    have h3 : 1 / (reE (lollipop n L) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hE'
    linarith only [h3]
  have hx0 : 0 ≤ 1 - 1 / (reE (lollipop n L) : ℝ) := by linarith only [hx]
  have hy : 0 ≤ beta q / (reE (lollipop n L) : ℝ) := div_nonneg (RelativeLower.beta_pos hq).le hE0
  have hl : 1 - (1 - cWall (2 * m) q) / (reE (lollipop n L) : ℝ) = 1 - 1 / (reE (lollipop n L) : ℝ) +
      2 * (beta q / (reE (lollipop n L) : ℝ)) * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)) := by
    unfold cWall
    ring
  have hl1 : 1 - 1 / (reE (lollipop n L) : ℝ) +
      2 * (beta q / (reE (lollipop n L) : ℝ)) * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)) ≤ 1 := by
    rw [← hl]
    exact sub_le_self _ (div_nonneg (sub_nonneg.2 (cWall_le_one hq (2 * m))) hE0)
  have hinj : Function.Injective fun i : Fin L => wall n (i.1 + 1) := fun a b h => by
    have ha := a.2
    have hb := b.2
    have h' : wall n (a.1 + 1) = wall n (b.1 + 1) := h
    have h3 : a.1 + 1 = b.1 + 1 := wall_inj (by omega) (by omega) h'
    have h4 : a.1 = b.1 := by omega
    exact Fin.ext h4
  have h4 : (pathMat L (1 - 1 / (reE (lollipop n L) : ℝ)) (beta q / (reE (lollipop n L) : ℝ)) ^ T) k k ≤
      (avgCharMat q (reW (lollipop n L)) ^ T) (wall n (k.1 + 1)) (wall n (k.1 + 1)) :=
    pow_entry_le (K := avgCharMat q (reW (lollipop n L))) (f := fun i : Fin L => wall n (i.1 + 1)) hinj
      (pathMat_entry_nonneg hx0 hy) (avgCharMat_nonneg hq (StrongKDesign.reW_nonneg (lollipop n L)))
      (pathMat_le hq hL) T k k
  have h5 := pow_le_pathMat_diag (L := L) hm hx hy hl1 T h1 h2
  have h6 : (0 : ℝ) ≤ 4 * (m : ℝ) := by positivity
  rw [hl]
  exact h5.trans (mul_le_mul_of_nonneg_left h4 h6)

/-- The empty set and the set of all sites contribute at least `2` to the trace, and other sets add their diagonal
entries. -/
private theorem add_sum_le_trace {K : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ} (hK : ∀ U A, 0 ≤ K U A)
    (h0 : K ∅ ∅ = 1) (h1 : K univ univ = 1) {N : ℕ} {D : Fin N → Finset (Fin n)} (hinj : Function.Injective D)
    (hlive : ∀ i, IsLive (D i)) (hn : 1 ≤ n) (T : ℕ) :
    2 + ∑ i, (K ^ T) (D i) (D i) ≤ (K ^ T).trace := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Finset (Fin n)), S = (univ : Finset (Fin N)).image D := ⟨_, rfl⟩
  have hu : (univ : Finset (Fin n)) ∉ S := fun h => by
    rw [hS] at h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact (hlive i).2 hi
  have he : (∅ : Finset (Fin n)) ∉ insert univ S := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · have h2 := congrArg Finset.card h
      rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at h2
      omega
    · rw [hS] at h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      exact (hlive i).1.ne_empty hi
  have h2 : ∑ U ∈ insert ∅ (insert univ S), (K ^ T) U U ≤ (K ^ T).trace :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun U _ _ => pow_entry_nonneg hK T U U
  rw [Finset.sum_insert he, Finset.sum_insert hu] at h2
  have h3 : ∑ U ∈ S, (K ^ T) U U = ∑ i, (K ^ T) (D i) (D i) := by
    rw [hS]
    exact Finset.sum_image (f := fun U => (K ^ T) U U) fun x _ y _ hxy => hinj hxy
  have h4 : 1 ≤ (K ^ T) ∅ ∅ := one_le_pow_diag hK h0 T
  have h5 : 1 ≤ (K ^ T) univ univ := one_le_pow_diag hK h1 T
  linarith only [h2, h3, h4, h5]

/-- **The main inequality.** The trace of the `T`-th power is at least `2` from the empty set and the set of all sites,
plus the diagonal entries at `L - 2 m` segments whose ends are far from the ends of the path. The trace of a weak
2-design is at most `2 (1 + ε)`. -/
theorem lollipop_trace_lower {q m T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hL : L < n) (hm : 1 ≤ m)
    (hE : 2 ≤ reE (lollipop n L)) (hε : 0 ≤ ε)
    (h : IsRelativeDesign (randomEdgeLaw q (reW (lollipop n L)) T) 2 ε) :
    ((L - 2 * m : ℕ) : ℝ) * (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T ≤ 8 * m * ε := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hn : 1 ≤ n := by omega
  have hE0 : 0 < reE (lollipop n L) := by omega
  have hw0 : ∀ e, 0 ≤ reW (lollipop n L) e := StrongKDesign.reW_nonneg (lollipop n L)
  have hw1 : ∑ e, reW (lollipop n L) e = 1 := StrongKDesign.sum_reW hE0
  obtain ⟨D, hD⟩ : ∃ D : Fin (L - 2 * m) → Finset (Fin n), ∀ i, D i = wall n (m + i.1 + 1) :=
    ⟨fun i => wall n (m + i.1 + 1), fun _ => rfl⟩
  have hinj : Function.Injective D := fun a b hab => by
    have ha := a.2
    have hb := b.2
    have h' : wall n (m + a.1 + 1) = wall n (m + b.1 + 1) := (hD a).symm.trans (hab.trans (hD b))
    have h3 : m + a.1 + 1 = m + b.1 + 1 := wall_inj (by omega) (by omega) h'
    have h4 : a.1 = b.1 := by omega
    exact Fin.ext h4
  have hlive : ∀ i, IsLive (D i) := fun i => by
    have hi := i.2
    rw [hD i]
    exact isLive_wall (by omega) (by omega)
  have h2 := trace_pow_le_of_isRelativeDesign hw0 hw1 hn hq hε h
  have h3 := add_sum_le_trace (K := avgCharMat (q : ℝ) (reW (lollipop n L))) (avgCharMat_nonneg hq' hw0)
    (avgCharMat_of_not_live (q : ℝ) hw1 (wc_not_isLive_iff.2 (Or.inl rfl)))
    (avgCharMat_of_not_live (q : ℝ) hw1 (wc_not_isLive_iff.2 (Or.inr rfl))) hinj hlive hn T
  have h4 : ∀ i : Fin (L - 2 * m), (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T ≤
      4 * (m : ℝ) * (avgCharMat (q : ℝ) (reW (lollipop n L)) ^ T) (D i) (D i) := fun i => by
    have hi := i.2
    rw [hD i]
    exact pow_le_wall_diag hq' hL hm hE T (Nat.le_add_right m i.1) (by omega)
  have h5 : ∑ i, (avgCharMat (q : ℝ) (reW (lollipop n L)) ^ T) (D i) (D i) ≤ 2 * ε := by linarith only [h2, h3]
  have h6 : (0 : ℝ) ≤ 4 * (m : ℝ) := by positivity
  calc ((L - 2 * m : ℕ) : ℝ) * (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T =
        ∑ _i : Fin (L - 2 * m), (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i, 4 * (m : ℝ) * (avgCharMat (q : ℝ) (reW (lollipop n L)) ^ T) (D i) (D i) :=
        Finset.sum_le_sum fun i _ => h4 i
    _ = 4 * (m : ℝ) * ∑ i, (avgCharMat (q : ℝ) (reW (lollipop n L)) ^ T) (D i) (D i) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (m : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left h5 h6
    _ = 8 * m * ε := by ring

/-! ## Estimates for real numbers -/

private theorem one_sub_two_mul_beta (q : ℕ) : 1 - 2 * beta (q : ℝ) = weakGap q := by
  have hd : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h1 : (q : ℝ) / ((q : ℝ) ^ 2 + 1) * ((q : ℝ) ^ 2 + 1) = q := div_mul_cancel₀ _ hd
  unfold beta weakGap
  rw [eq_div_iff hd]
  linear_combination (-2) * h1

/-- From `cos y ≥ 1 - y²/2` at `y = π / (2 m)` and `π ≤ 4`. -/
theorem one_sub_cWall_le {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 1 - cWall (2 * m) (q : ℝ) ≤ weakGap q + 2 / m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hm']
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hb2 : 2 * beta (q : ℝ) ≤ 1 := by
    have h1 : (0 : ℝ) < weakGap q := by
      unfold weakGap
      exact div_pos (pow_pos (by linarith only [hq']) 2) (by positivity)
    linarith only [h1, one_sub_two_mul_beta q]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (m : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg zero_le_one hm0.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hm0]
    exact hm'
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.pi / ((2 * m : ℕ) : ℝ) := ⟨_, rfl⟩
  have hy1 : y = Real.pi / 2 * t := by
    rw [hy, ht, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hy0 : 0 ≤ y := by
    rw [hy1]
    exact mul_nonneg (by linarith only [Real.pi_pos]) ht0
  have hy2 : y ≤ 2 * t := by
    rw [hy1]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d2]) ht0
  have hy3 : y ^ 2 ≤ 4 * t := by
    calc y ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ hy0 hy2 2
      _ = 4 * (t * t) := by ring
      _ ≤ 4 * (t * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht1 ht0) (by norm_num)
      _ = 4 * t := by ring
  have h1 : 1 - y ^ 2 / 2 ≤ Real.cos y := Real.one_sub_sq_div_two_le_cos (x := y)
  have h2 : 2 * beta (q : ℝ) * (1 - Real.cos y) ≤ 1 * (1 - Real.cos y) :=
    mul_le_mul_of_nonneg_right hb2 (sub_nonneg.2 (Real.cos_le_one y))
  have h3 : cWall (2 * m) (q : ℝ) = 2 * beta (q : ℝ) * Real.cos y := by
    rw [hy]
    rfl
  have h4 : 2 / (m : ℝ) = 2 * t := by
    rw [ht]
    ring
  rw [h3, h4, ← one_sub_two_mul_beta q]
  linarith only [h1, h2, hy3]

/-- A power is at least an exponential, from `log v ≥ 1 - 1/v` at `v = 1 - κ/E`. -/
theorem exp_neg_le_pow {κ E y : ℝ} {T : ℕ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hE : 2 ≤ E) (h : T * κ ≤ y * (E - 1)) :
    Real.exp (-y) ≤ (1 - κ / E) ^ T := by
  have hE0 : 0 < E := by linarith only [hE]
  have hE1 : 0 < E - 1 := by linarith only [hE]
  have hd : 0 < E - κ := by linarith only [hE, hκ1]
  have hv : 1 - κ / E = (E - κ) / E := by rw [sub_div, div_self hE0.ne']
  have hv0 : 0 < (E - κ) / E := div_pos hd hE0
  have h1 : 1 - ((E - κ) / E)⁻¹ ≤ Real.log ((E - κ) / E) := Real.one_sub_inv_le_log_of_pos hv0
  have h2 : ((E - κ) / E)⁻¹ = 1 + κ / (E - κ) := by
    have h3 : κ / (E - κ) * (E - κ) = κ := div_mul_cancel₀ _ hd.ne'
    rw [inv_div, div_eq_iff hd.ne', add_mul, h3]
    ring
  have h4 : κ / (E - κ) ≤ κ / (E - 1) := div_le_div_of_nonneg_left hκ0 hE1 (by linarith only [hκ1])
  have h5 : -(κ / (E - 1)) ≤ Real.log ((E - κ) / E) := by
    rw [h2] at h1
    linarith only [h1, h4]
  have h6 : (T : ℝ) * -(κ / (E - 1)) ≤ T * Real.log ((E - κ) / E) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg T)
  have h7 : (T : ℝ) * κ / (E - 1) ≤ y := (div_le_iff₀ hE1).2 h
  have h8 : (T : ℝ) * -(κ / (E - 1)) = -((T : ℝ) * κ / (E - 1)) := by ring
  have h9 : -y ≤ T * Real.log ((E - κ) / E) := by
    rw [h8] at h6
    linarith only [h6, h7]
  calc Real.exp (-y) ≤ Real.exp (T * Real.log ((E - κ) / E)) := Real.exp_le_exp.2 h9
    _ = ((E - κ) / E) ^ T := by rw [Real.exp_nat_mul, Real.exp_log hv0]
    _ = (1 - κ / E) ^ T := by rw [hv]

/-- The arithmetic that turns a number of gates into an exponent; `x` stands for `log n` and `N` for `n`. -/
theorem gates_arith {a g κ x N ℓ E T : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 16) (hκ : κ ≤ (1 + a) * g) (hx : 0 ≤ x)
    (hN1 : 1 ≤ N) (hN : 2 ≤ a * N) (hℓ : ℓ ≤ a * N) (hE : (N - ℓ) * (N - ℓ - 1) ≤ 2 * E) (hT0 : 0 ≤ T)
    (hT : T * (2 * g) ≤ (1 - 16 * a) * (N ^ 2 * x)) :
    (1 - 5 * a) * N ^ 2 ≤ 2 * (E - 1) ∧ T * κ ≤ (1 - 8 * a) * x * (E - 1) := by
  have hN0 : 0 ≤ N := by linarith only [hN1]
  have hr0 : 0 ≤ (1 - 2 * a) * N := mul_nonneg (by linarith only [ha1]) hN0
  have hr1 : (1 - 2 * a) * N ≤ N - ℓ - 1 := by linarith only [hℓ, hN]
  have hr2 : (1 - 2 * a) * N ≤ N - ℓ := by linarith only [hr1]
  have hrr : (1 - 2 * a) * N * ((1 - 2 * a) * N) ≤ (N - ℓ) * (N - ℓ - 1) :=
    mul_le_mul hr2 hr1 hr0 (hr0.trans hr2)
  have haN : (2 : ℝ) * 1 ≤ a * N * N := mul_le_mul hN hN1 zero_le_one (by linarith only [hN])
  have hsq : 0 ≤ (a * N) ^ 2 := sq_nonneg _
  have g1 : (1 - 5 * a) * N ^ 2 ≤ 2 * (E - 1) := by
    have e1 : (1 - 2 * a) * N * ((1 - 2 * a) * N) = N ^ 2 - 4 * (a * N * N) + 4 * (a * N) ^ 2 := by ring
    have e2 : (1 - 5 * a) * N ^ 2 = N ^ 2 - 5 * (a * N * N) := by ring
    rw [e1] at hrr
    rw [e2]
    linarith only [hrr, hE, haN, hsq]
  refine ⟨g1, ?_⟩
  have hZ : 0 ≤ N ^ 2 * x := mul_nonneg (sq_nonneg N) hx
  have hc : (1 + a) * (1 - 16 * a) ≤ (1 - 8 * a) * (1 - 5 * a) := by
    have e1 : (1 - 8 * a) * (1 - 5 * a) - (1 + a) * (1 - 16 * a) = 2 * a + 56 * a ^ 2 := by ring
    have e2 : 0 ≤ 2 * a + 56 * a ^ 2 := by positivity
    linarith only [e1, e2]
  have k : 2 * (T * κ) ≤ 2 * ((1 - 8 * a) * x * (E - 1)) := by
    calc 2 * (T * κ) ≤ 2 * (T * ((1 + a) * g)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ hT0) zero_le_two
      _ = (1 + a) * (T * (2 * g)) := by ring
      _ ≤ (1 + a) * ((1 - 16 * a) * (N ^ 2 * x)) := mul_le_mul_of_nonneg_left hT (by linarith only [ha0])
      _ = (1 + a) * (1 - 16 * a) * (N ^ 2 * x) := by ring
      _ ≤ (1 - 8 * a) * (1 - 5 * a) * (N ^ 2 * x) := mul_le_mul_of_nonneg_right hc hZ
      _ = (1 - 8 * a) * x * ((1 - 5 * a) * N ^ 2) := by ring
      _ ≤ (1 - 8 * a) * x * (2 * (E - 1)) :=
          mul_le_mul_of_nonneg_left g1 (mul_nonneg (by linarith only [ha1]) hx)
      _ = 2 * ((1 - 8 * a) * x * (E - 1)) := by ring
  linarith only [k]

/-- The length `n / log₂ n` of the path: less than any fixed fraction of `n`, and at least `n / (4 log n)`. -/
theorem path_length {a : ℝ} (ha : 0 < a) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → n / Nat.log 2 n < n ∧
    ((n / Nat.log 2 n : ℕ) : ℝ) ≤ a * n ∧ (n : ℝ) ≤ 4 * Real.log n * ((n / Nat.log 2 n : ℕ) : ℝ) := by
  obtain ⟨r, hr⟩ := exists_nat_ge (1 / a)
  refine ⟨max 4 (2 ^ r), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hnr : 2 ^ r ≤ n := (le_max_right _ _).trans hn
  have hn0 : n ≠ 0 := by omega
  have hl2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (le_trans (by norm_num : 2 ^ 2 ≤ 4) hn4)
  have hlr : r ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hnr
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = Nat.log 2 n := ⟨_, rfl⟩
  rw [← hl] at hl2 hlr hpow ⊢
  have hl0 : 0 < l := by omega
  have hln : l ≤ n := (Nat.lt_two_pow_self (n := l)).le.trans hpow
  have hL0 : 0 < n / l := Nat.div_pos hln hl0
  have hL1 : n / l < n := Nat.div_lt_self (by omega) (by omega)
  have hL2 : n < l * (n / l + 1) := Nat.lt_mul_div_succ n hl0
  have hL3 : ((n / l : ℕ) : ℝ) ≤ (n : ℝ) / (l : ℝ) := Nat.cast_div_le (α := ℝ) (m := n) (n := l)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = n / l := ⟨_, rfl⟩
  rw [← hL] at hL0 hL1 hL2 hL3 ⊢
  have hl0' : (0 : ℝ) < l := by exact_mod_cast hl0
  have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨hL1, ?_, ?_⟩
  · refine hL3.trans ((div_le_iff₀ hl0').2 ?_)
    have h1 : 1 / a ≤ (l : ℝ) := hr.trans (Nat.cast_le.2 hlr)
    have h2 : 1 ≤ (l : ℝ) * a := (div_le_iff₀ ha).1 h1
    calc (n : ℝ) = n * 1 := (mul_one _).symm
      _ ≤ n * ((l : ℝ) * a) := mul_le_mul_of_nonneg_left h2 hn0'
      _ = a * n * l := by ring
  · have h1 : n ≤ l * (2 * L) := hL2.le.trans (Nat.mul_le_mul_left l (by omega))
    have h2 : (n : ℝ) ≤ l * (2 * (L : ℝ)) := by exact_mod_cast h1
    have h3 : ((2 : ℝ) ^ l) ≤ n := by exact_mod_cast hpow
    have h4 : (l : ℝ) * Real.log 2 ≤ Real.log n := by
      have h5 := Real.log_le_log (by positivity) h3
      rwa [Real.log_pow] at h5
    have h6 : (l : ℝ) * (1 / 2) ≤ l * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) hl0'.le
    have h7 : (l : ℝ) ≤ 2 * Real.log n := by linarith only [h4, h6]
    calc (n : ℝ) ≤ l * (2 * (L : ℝ)) := h2
      _ ≤ 2 * Real.log n * (2 * (L : ℝ)) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = 4 * Real.log n * (L : ℝ) := by ring

end StrongDesign.SlowestGraphWeak

end
