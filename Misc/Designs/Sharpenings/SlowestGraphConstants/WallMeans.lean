import Designs.LowerBounds.WeakAdditiveBrickwork.Cuts
import Misc.Designs.Sharpenings.SlowestGraphConstants.IidMean

/-!
# First and second moments of the walls on the path of a lollipop

`annPull a w T` at the first `k` sites of the path is the mean of a product of signs after `T` random gates. Only one edge
of the lollipop crosses this set, so the means for `k = 1, …, L` satisfy a closed recursion.

## Main results

* `annPull_wall_step`, `annPull_between_step`: the recursions for one and for two walls.
* `pow_le_annPull_wall`: the mean at one wall is at least `(1 - (1 - cWall (2 m) q)/E)^T`, at distance at least `m` from
  both ends of the path.
* `annPull_cov_le`: the covariance of two walls decays with their distance and with the distance from the complete graph.
-/

open Finset

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign
open BlockEquilibration (cWall)
open GateCount ChainWall WeakChainLower
open StrongDesign.SlowestGraphWeak (bump bump_self bump_nonneg_le_one mul_bump_le pathMat)

variable {n L : ℕ}

/-! ## Edges at a wall -/

private theorem lollipop_adj_iff (i j : Fin n) : (lollipop n L).Adj i j ↔
    i ≠ j ∧ ((i.1 + 1 = j.1 ∨ (L ≤ i.1 ∧ L ≤ j.1)) ∨ (j.1 + 1 = i.1 ∨ (L ≤ j.1 ∧ L ≤ i.1))) :=
  SimpleGraph.fromRel_adj (fun i j : Fin n => i.1 + 1 = j.1 ∨ (L ≤ i.1 ∧ L ≤ j.1)) i j

private theorem reE_lollipop_pos (hL : L < n) {m : ℕ} (hm : m + 1 ≤ L) : 0 < reE (lollipop n L) :=
  StrongKDesign.reE_pos (by omega) (StrongDesign.SlowestGraph.lollipop_connected (by omega))

/-- An edge at a wall is an edge of the lollipop. -/
private theorem reW_of_atWall {m : ℕ} {e : Edge n} (h : AtWall (m + 1) e) :
    reW (lollipop n L) e = 1 / (2 * (reE (lollipop n L) : ℝ)) := by
  have h1 : (e.1.1.1 + 1 = e.1.2.1 ∨ (L ≤ e.1.1.1 ∧ L ≤ e.1.2.1)) ∨
      (e.1.2.1 + 1 = e.1.1.1 ∨ (L ≤ e.1.2.1 ∧ L ≤ e.1.1.1)) := by
    unfold AtWall at h
    omega
  have h2 : (lollipop n L).Adj e.1.1 e.1.2 := (lollipop_adj_iff e.1.1 e.1.2).2 ⟨e.2, h1⟩
  unfold reW
  exact ite_eq_left h2

private theorem reW_of_not_adj {e : Edge n} (he : ¬ (lollipop n L).Adj e.1.1 e.1.2) : reW (lollipop n L) e = 0 := by
  unfold reW
  exact ite_eq_right he

/-- The edges at a wall are the two directions of one pair of sites. -/
private theorem exists_edges_atWall {m : ℕ} (hm : m + 1 < n) : ∃ e₁ e₂ : Edge n,
    AtWall (m + 1) e₁ ∧ AtWall (m + 1) e₂ ∧ e₁ ≠ e₂ ∧ ∀ e : Edge n, AtWall (m + 1) e → e = e₁ ∨ e = e₂ := by
  obtain ⟨x, hx⟩ : ∃ x : Fin n, x.1 = m := ⟨⟨m, Nat.lt_of_succ_lt hm⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n, y.1 = m + 1 := ⟨⟨m + 1, hm⟩, rfl⟩
  have hxy : x ≠ y := fun h => by
    rw [h, hy] at hx
    omega
  have hx' : x.1 + 1 = m + 1 := by rw [hx]
  refine ⟨⟨(x, y), hxy⟩, ⟨(y, x), hxy.symm⟩, Or.inl ⟨hx', hy⟩, Or.inr ⟨hx', hy⟩, fun h => ?_, fun e h => ?_⟩
  · have h1 := congrArg (fun f : Edge n => f.1.1) h
    exact hxy h1
  · unfold AtWall at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : e.1.1 = x := Fin.ext (by omega)
      have h4 : e.1.2 = y := Fin.ext (by omega)
      exact Or.inl (Subtype.ext (Prod.ext h3 h4))
    · have h3 : e.1.1 = y := Fin.ext (by omega)
      have h4 : e.1.2 = x := Fin.ext (by omega)
      exact Or.inr (Subtype.ext (Prod.ext h3 h4))

/-- The edges at one wall have total weight `1/E`. -/
private theorem sum_reW_atWall (hL : L < n) {m : ℕ} (hm : m + 1 ≤ L) {g : Edge n → ℝ} {c : ℝ}
    (h1 : ∀ e, AtWall (m + 1) e → g e = c) (h0 : ∀ e, ¬ AtWall (m + 1) e → g e = 0) :
    ∑ e, reW (lollipop n L) e * g e = 1 / (reE (lollipop n L) : ℝ) * c := by
  obtain ⟨e₁, e₂, h₁, h₂, hne, hall⟩ := exists_edges_atWall (n := n) (m := m) (by omega)
  have hs : ∑ e ∈ ({e₁, e₂} : Finset (Edge n)), reW (lollipop n L) e * g e =
      ∑ e, reW (lollipop n L) e * g e := by
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
    have h3 : ¬ AtWall (m + 1) e := fun h => by
      refine he ?_
      rcases hall e h with h4 | h4
      · rw [h4]
        exact Finset.mem_insert_self _ _
      · rw [h4]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [h0 e h3, mul_zero]
  rw [← hs, Finset.sum_pair hne, h1 e₁ h₁, h1 e₂ h₂, reW_of_atWall h₁, reW_of_atWall h₂]
  ring

/-- The mean of a function of the edge that is constant except at one wall. -/
private theorem sum_reW_one_wall (hL : L < n) {i : ℕ} (hi : i + 1 ≤ L) {f : Edge n → ℝ} {X Y : ℝ}
    (hX : ∀ e : Edge n, (lollipop n L).Adj e.1.1 e.1.2 → ¬ AtWall (i + 1) e → f e = X)
    (hY : ∀ e : Edge n, AtWall (i + 1) e → f e = Y) :
    ∑ e, reW (lollipop n L) e * f e =
      (1 - 1 / (reE (lollipop n L) : ℝ)) * X + 1 / (reE (lollipop n L) : ℝ) * Y := by
  classical
  have h1 : ∑ e : Edge n, reW (lollipop n L) e * (if AtWall (i + 1) e then Y - X else 0) =
      1 / (reE (lollipop n L) : ℝ) * (Y - X) :=
    sum_reW_atWall hL hi (g := fun e => if AtWall (i + 1) e then Y - X else 0) (fun e h => ite_eq_left h)
      (fun e h => ite_eq_right h)
  have h3 : ∀ e : Edge n, reW (lollipop n L) e * f e =
      reW (lollipop n L) e * X + reW (lollipop n L) e * (if AtWall (i + 1) e then Y - X else 0) := by
    intro e
    by_cases ha : AtWall (i + 1) e
    · rw [ite_eq_left ha, hY e ha]
      ring
    · rw [ite_eq_right ha]
      by_cases he : (lollipop n L).Adj e.1.1 e.1.2
      · rw [hX e he ha]
        ring
      · rw [reW_of_not_adj he]
        ring
  rw [Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_add_distrib, h1, ← Finset.sum_mul,
    StrongKDesign.sum_reW (reE_lollipop_pos hL hi)]
  ring

/-- The mean of a function of the edge that is constant except at two different walls. -/
private theorem sum_reW_two_walls (hL : L < n) {i j : ℕ} (hi : i + 1 ≤ L) (hj : j + 1 ≤ L) (hij : i ≠ j)
    {f : Edge n → ℝ} {X Y Z : ℝ}
    (hX : ∀ e : Edge n, (lollipop n L).Adj e.1.1 e.1.2 → ¬ AtWall (i + 1) e → ¬ AtWall (j + 1) e → f e = X)
    (hY : ∀ e : Edge n, AtWall (i + 1) e → f e = Y) (hZ : ∀ e : Edge n, AtWall (j + 1) e → f e = Z) :
    ∑ e, reW (lollipop n L) e * f e = (1 - 2 / (reE (lollipop n L) : ℝ)) * X +
      1 / (reE (lollipop n L) : ℝ) * Y + 1 / (reE (lollipop n L) : ℝ) * Z := by
  classical
  have h1 : ∑ e : Edge n, reW (lollipop n L) e * (if AtWall (i + 1) e then Y - X else 0) =
      1 / (reE (lollipop n L) : ℝ) * (Y - X) :=
    sum_reW_atWall hL hi (g := fun e => if AtWall (i + 1) e then Y - X else 0) (fun e h => ite_eq_left h)
      (fun e h => ite_eq_right h)
  have h2 : ∑ e : Edge n, reW (lollipop n L) e * (if AtWall (j + 1) e then Z - X else 0) =
      1 / (reE (lollipop n L) : ℝ) * (Z - X) :=
    sum_reW_atWall hL hj (g := fun e => if AtWall (j + 1) e then Z - X else 0) (fun e h => ite_eq_left h)
      (fun e h => ite_eq_right h)
  have h3 : ∀ e : Edge n, reW (lollipop n L) e * f e =
      reW (lollipop n L) e * X + reW (lollipop n L) e * (if AtWall (i + 1) e then Y - X else 0) +
        reW (lollipop n L) e * (if AtWall (j + 1) e then Z - X else 0) := by
    intro e
    by_cases ha : AtWall (i + 1) e
    · have hb : ¬ AtWall (j + 1) e := by
        unfold AtWall at ha ⊢
        omega
      rw [ite_eq_left ha, ite_eq_right hb, hY e ha]
      ring
    · by_cases hb : AtWall (j + 1) e
      · rw [ite_eq_right ha, ite_eq_left hb, hZ e hb]
        ring
      · rw [ite_eq_right ha, ite_eq_right hb]
        by_cases he : (lollipop n L).Adj e.1.1 e.1.2
        · rw [hX e he ha hb]
          ring
        · rw [reW_of_not_adj he]
          ring
  rw [Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2,
    ← Finset.sum_mul, StrongKDesign.sum_reW (reE_lollipop_pos hL hi)]
  ring

/-! ## The recursions -/

/-- One gate, one wall: `k = j + 1` with `j + 1 ≤ L`. -/
theorem annPull_wall_step (a : ℝ) (hL : L < n) {j : ℕ} (hj : j + 1 ≤ L) (T : ℕ) :
    annPull a (reW (lollipop n L)) (T + 1) (leftSites n (j + 1)) =
      (1 - 1 / (reE (lollipop n L) : ℝ)) * annPull a (reW (lollipop n L)) T (leftSites n (j + 1)) +
        a / (reE (lollipop n L) : ℝ) * (annPull a (reW (lollipop n L)) T (leftSites n j) +
          annPull a (reW (lollipop n L)) T (leftSites n (j + 2))) := by
  rw [annPull_succ]
  generalize annPull a (reW (lollipop n L)) T = G
  have e1 : j + 1 - 1 = j := Nat.add_sub_cancel _ _
  have hX : ∀ e : Edge n, (lollipop n L).Adj e.1.1 e.1.2 → ¬ AtWall (j + 1) e →
      gateOp a e G (leftSites n (j + 1)) = G (leftSites n (j + 1)) := fun e he hc => by
    have h1 := ((lollipop_adj_iff e.1.1 e.1.2).1 he).2
    have h2 : ¬ IsConflict (leftSites n (j + 1)) e := by
      unfold IsConflict
      simp only [mem_leftSites]
      unfold AtWall at hc
      omega
    rw [gateOp, ite_eq_right h2]
  have hY : ∀ e : Edge n, AtWall (j + 1) e →
      gateOp a e G (leftSites n (j + 1)) = a * (G (leftSites n j) + G (leftSites n (j + 2))) := fun e hc => by
    have h := gateOp_between_atWall a G hc (Nat.succ_ne_zero j)
    rw [e1] at h
    simp only [between_zero] at h
    exact h
  refine (sum_reW_one_wall hL hj (f := fun e => gateOp a e G (leftSites n (j + 1))) hX hY).trans ?_
  ring

/-- One gate, two different walls. -/
theorem annPull_between_step (a : ℝ) (hL : L < n) {i j : ℕ} (hi : i + 1 ≤ L) (hj : j + 1 ≤ L) (hij : i ≠ j) (T : ℕ) :
    annPull a (reW (lollipop n L)) (T + 1) (between n (i + 1) (j + 1)) =
      (1 - 2 / (reE (lollipop n L) : ℝ)) * annPull a (reW (lollipop n L)) T (between n (i + 1) (j + 1)) +
        a / (reE (lollipop n L) : ℝ) *
          (annPull a (reW (lollipop n L)) T (between n i (j + 1)) +
            annPull a (reW (lollipop n L)) T (between n (i + 2) (j + 1)) +
            (annPull a (reW (lollipop n L)) T (between n (i + 1) j) +
              annPull a (reW (lollipop n L)) T (between n (i + 1) (j + 2)))) := by
  rw [annPull_succ]
  generalize annPull a (reW (lollipop n L)) T = G
  have ei : i + 1 - 1 = i := Nat.add_sub_cancel _ _
  have ej : j + 1 - 1 = j := Nat.add_sub_cancel _ _
  have hX : ∀ e : Edge n, (lollipop n L).Adj e.1.1 e.1.2 → ¬ AtWall (i + 1) e → ¬ AtWall (j + 1) e →
      gateOp a e G (between n (i + 1) (j + 1)) = G (between n (i + 1) (j + 1)) := fun e he hc hd => by
    have h1 := ((lollipop_adj_iff e.1.1 e.1.2).1 he).2
    have h2 : ¬ IsConflict (between n (i + 1) (j + 1)) e := by
      unfold IsConflict
      simp only [mem_between]
      unfold AtWall at hc hd
      omega
    rw [gateOp, ite_eq_right h2]
  have hY : ∀ e : Edge n, AtWall (i + 1) e → gateOp a e G (between n (i + 1) (j + 1)) =
      a * (G (between n i (j + 1)) + G (between n (i + 2) (j + 1))) := fun e hc => by
    have h := gateOp_between_atWall a G hc (show i + 1 ≠ j + 1 by omega)
    rw [ei] at h
    exact h
  have hZ : ∀ e : Edge n, AtWall (j + 1) e → gateOp a e G (between n (i + 1) (j + 1)) =
      a * (G (between n (i + 1) j) + G (between n (i + 1) (j + 2))) := fun e hc => by
    have h := gateOp_between_atWall a G hc (show j + 1 ≠ i + 1 by omega)
    rw [ej] at h
    rw [between_comm n (i + 1) (j + 1), between_comm n (i + 1) j, between_comm n (i + 1) (j + 2)]
    exact h
  refine (sum_reW_two_walls hL hi hj hij (f := fun e => gateOp a e G (between n (i + 1) (j + 1))) hX hY hZ).trans ?_
  ring

/-! ## The mean at one wall -/

private theorem sum_ite_le_of_unique {p : Fin L → Prop} [DecidablePred p] (hp : ∀ a b, p a → p b → a = b) {c : ℝ}
    (hc : 0 ≤ c) : ∑ k, (if p k then c else 0) ≤ c := by
  by_cases h : ∃ k, p k
  · obtain ⟨k, hk⟩ := h
    have h1 : ∑ k', (if p k' then c else 0) = if p k then c else 0 :=
      Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun h2 => hb (hp b k h2 hk))
        (fun h2 => absurd (Finset.mem_univ k) h2)
    rw [h1]
    exact (ite_eq_left hk).le
  · have h1 : ∑ k', (if p k' then c else 0) = 0 :=
      Finset.sum_eq_zero fun k' _ => ite_eq_right fun h2 => h ⟨k', h2⟩
    rw [h1]
    exact hc

private theorem pathMat_nonneg' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (i j : Fin L) : 0 ≤ pathMat L x y i j := by
  change 0 ≤ (if i = j then x else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then y else 0)
  split_ifs
  · exact hx
  · exact hy
  · exact le_refl 0

/-- One row of the tridiagonal matrix, applied to a nonnegative function. At the ends of the path one term is missing. -/
private theorem sum_pathMat_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (k : Fin L) :
    ∑ k', pathMat L x y k k' * g (k'.1 + 1) ≤ x * g (k.1 + 1) + y * (g k.1 + g (k.1 + 2)) := by
  have hterm : ∀ k' : Fin L, pathMat L x y k k' * g (k'.1 + 1) =
      (if k' = k then x * g (k.1 + 1) else 0) + (if k'.1 + 1 = k.1 then y * g k.1 else 0) +
        (if k.1 + 1 = k'.1 then y * g (k.1 + 2) else 0) := by
    intro k'
    change (if k = k' then x else if k.1 + 1 = k'.1 ∨ k'.1 + 1 = k.1 then y else 0) * g (k'.1 + 1) = _
    by_cases h1 : k' = k
    · have a0 : k'.1 = k.1 := congrArg Fin.val h1
      have a1 : ¬ k'.1 + 1 = k.1 := by omega
      have a2 : ¬ k.1 + 1 = k'.1 := by omega
      rw [ite_eq_left h1.symm, ite_eq_left h1, ite_eq_right a1, ite_eq_right a2, a0]
      ring
    · have h1' : ¬ k = k' := fun h => h1 h.symm
      by_cases h2 : k'.1 + 1 = k.1
      · have a2 : ¬ k.1 + 1 = k'.1 := by omega
        rw [ite_eq_right h1', ite_eq_left (show k.1 + 1 = k'.1 ∨ k'.1 + 1 = k.1 from Or.inr h2), ite_eq_right h1,
          ite_eq_left h2, ite_eq_right a2, h2]
        ring
      · by_cases h3 : k.1 + 1 = k'.1
        · have a3 : k'.1 + 1 = k.1 + 2 := by omega
          rw [ite_eq_right h1', ite_eq_left (show k.1 + 1 = k'.1 ∨ k'.1 + 1 = k.1 from Or.inl h3), ite_eq_right h1,
            ite_eq_right h2, ite_eq_left h3, a3]
          ring
        · rw [ite_eq_right h1', ite_eq_right (show ¬ (k.1 + 1 = k'.1 ∨ k'.1 + 1 = k.1) from fun h => h.elim h3 h2),
            ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          ring
  have s1 : ∑ k' : Fin L, (if k' = k then x * g (k.1 + 1) else 0) ≤ x * g (k.1 + 1) :=
    sum_ite_le_of_unique (p := fun k' : Fin L => k' = k)
      (fun x₁ x₂ (h1 : x₁ = k) (h2 : x₂ = k) => h1.trans h2.symm) (mul_nonneg hx (hg _))
  have s2 : ∑ k' : Fin L, (if k'.1 + 1 = k.1 then y * g k.1 else 0) ≤ y * g k.1 :=
    sum_ite_le_of_unique (p := fun k' : Fin L => k'.1 + 1 = k.1)
      (fun x₁ x₂ (h1 : x₁.1 + 1 = k.1) (h2 : x₂.1 + 1 = k.1) => Fin.ext (by omega))
      (mul_nonneg hy (hg _))
  have s3 : ∑ k' : Fin L, (if k.1 + 1 = k'.1 then y * g (k.1 + 2) else 0) ≤ y * g (k.1 + 2) :=
    sum_ite_le_of_unique (p := fun k' : Fin L => k.1 + 1 = k'.1)
      (fun x₁ x₂ (h1 : k.1 + 1 = x₁.1) (h2 : k.1 + 1 = x₂.1) => Fin.ext (by omega))
      (mul_nonneg hy (hg _))
  rw [Finset.sum_congr rfl fun k' _ => hterm k', Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add]
  linarith only [s1, s2, s3]

/-- The test vector stays below the means at the walls. -/
private theorem pow_mul_bump_le {a : ℝ} (ha : 0 ≤ a) (hL : L < n) {m : ℕ} (hm : 1 ≤ m)
    (hE : 2 ≤ reE (lollipop n L)) {lam : ℝ}
    (hlam : lam = 1 - 1 / (reE (lollipop n L) : ℝ) +
      2 * (a / (reE (lollipop n L) : ℝ)) * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)))
    (hlam0 : 0 ≤ lam) {j : ℕ} (h1 : m ≤ j) (h2 : j + m < L) (T : ℕ) (k : Fin L) :
    lam ^ T * bump m j k ≤ annPull a (reW (lollipop n L)) T (leftSites n (k.1 + 1)) := by
  have hE' : (2 : ℝ) ≤ (reE (lollipop n L) : ℝ) := by exact_mod_cast hE
  have hx : 0 ≤ 1 - 1 / (reE (lollipop n L) : ℝ) := by
    have h3 : 1 / (reE (lollipop n L) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hE'
    linarith only [h3]
  have hy : 0 ≤ a / (reE (lollipop n L) : ℝ) := div_nonneg ha (Nat.cast_nonneg _)
  have hw0 : ∀ e, 0 ≤ reW (lollipop n L) e := StrongKDesign.reW_nonneg (lollipop n L)
  induction T generalizing k with
  | zero =>
    rw [pow_zero, one_mul]
    exact (bump_nonneg_le_one m j k).2
  | succ T ih =>
    have hb : lam * bump m j k ≤ ∑ k', pathMat L (1 - 1 / (reE (lollipop n L) : ℝ))
        (a / (reE (lollipop n L) : ℝ)) k k' * bump m j k' := by
      rw [hlam]
      exact mul_bump_le hm hx hy h1 h2 k
    calc lam ^ (T + 1) * bump m j k = lam ^ T * (lam * bump m j k) := by rw [pow_succ, mul_assoc]
      _ ≤ lam ^ T * ∑ k', pathMat L (1 - 1 / (reE (lollipop n L) : ℝ))
            (a / (reE (lollipop n L) : ℝ)) k k' * bump m j k' :=
          mul_le_mul_of_nonneg_left hb (pow_nonneg hlam0 T)
      _ = ∑ k', pathMat L (1 - 1 / (reE (lollipop n L) : ℝ))
            (a / (reE (lollipop n L) : ℝ)) k k' * (lam ^ T * bump m j k') := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k' _ => by ring
      _ ≤ ∑ k', pathMat L (1 - 1 / (reE (lollipop n L) : ℝ))
            (a / (reE (lollipop n L) : ℝ)) k k' * annPull a (reW (lollipop n L)) T (leftSites n (k'.1 + 1)) :=
          Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left (ih k') (pathMat_nonneg' hx hy k k')
      _ ≤ (1 - 1 / (reE (lollipop n L) : ℝ)) * annPull a (reW (lollipop n L)) T (leftSites n (k.1 + 1)) +
            a / (reE (lollipop n L) : ℝ) * (annPull a (reW (lollipop n L)) T (leftSites n k.1) +
              annPull a (reW (lollipop n L)) T (leftSites n (k.1 + 2))) :=
          sum_pathMat_le (g := fun i => annPull a (reW (lollipop n L)) T (leftSites n i)) hx hy
            (fun i => annPull_nonneg ha hw0 T (leftSites n i)) k
      _ = annPull a (reW (lollipop n L)) (T + 1) (leftSites n (k.1 + 1)) :=
          (annPull_wall_step a hL (j := k.1) k.2 T).symm

private theorem cos_half_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)) := by
  have h2 : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * m by omega)
  have h3 : 0 ≤ Real.pi / ((2 * m : ℕ) : ℝ) := div_nonneg Real.pi_pos.le (Nat.cast_nonneg _)
  have h4 : Real.pi / ((2 * m : ℕ) : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [h3, Real.pi_pos], h4⟩

/-- **The mean at one wall**, away from the ends of the path. -/
theorem pow_le_annPull_wall {q m : ℕ} (hq : 2 ≤ q) (hL : L < n) (hm : 1 ≤ m) (hE : 2 ≤ reE (lollipop n L)) (T : ℕ)
    {j : ℕ} (h1 : m ≤ j) (h2 : j + m < L) :
    (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T ≤
      annPull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) (reW (lollipop n L)) T (leftSites n (j + 1)) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have ha : 0 ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) := div_nonneg hq0 (by positivity)
  have hE' : (2 : ℝ) ≤ (reE (lollipop n L) : ℝ) := by exact_mod_cast hE
  obtain ⟨k, hk⟩ : ∃ k : Fin L, k.1 = j := ⟨⟨j, by omega⟩, rfl⟩
  subst hk
  have hl : 1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ) = 1 - 1 / (reE (lollipop n L) : ℝ) +
      2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1) / (reE (lollipop n L) : ℝ)) * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)) := by
    have h3 : cWall (2 * m) (q : ℝ) =
        2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)) := rfl
    rw [h3]
    ring
  have hl0 : 0 ≤ 1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ) := by
    rw [hl]
    have h3 : 1 / (reE (lollipop n L) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hE'
    have h4 : 0 ≤ 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1) / (reE (lollipop n L) : ℝ)) *
        Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)) :=
      mul_nonneg (mul_nonneg zero_le_two (div_nonneg ha (Nat.cast_nonneg _))) (cos_half_nonneg hm)
    linarith only [h3, h4]
  have h := pow_mul_bump_le ha hL hm hE hl hl0 h1 h2 T k
  rw [bump_self hm k, mul_one] at h
  exact h

/-! ## Two walls -/

/-- The bound `2^(-|k-l|) + 2^(-(L+1-k)) + 2^(-(L+1-l))`. -/
private def covBound (L k l : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ ((k - l) + (l - k)) + (1 / 2) ^ (L + 1 - k) + (1 / 2) ^ (L + 1 - l)

private theorem covBound_nonneg (L k l : ℕ) : 0 ≤ covBound L k l := by
  unfold covBound
  positivity

private theorem one_le_covBound {k l : ℕ} (h : k = L + 1 ∨ l = L + 1 ∨ k = l) : 1 ≤ covBound L k l := by
  have p1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((k - l) + (l - k)) := by positivity
  have p2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L + 1 - k) := by positivity
  have p3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L + 1 - l) := by positivity
  unfold covBound
  rcases h with h | h | h
  · have e : (1 / 2 : ℝ) ^ (L + 1 - k) = 1 := by
      rw [show L + 1 - k = 0 by omega, pow_zero]
    linarith only [p1, p3, e]
  · have e : (1 / 2 : ℝ) ^ (L + 1 - l) = 1 := by
      rw [show L + 1 - l = 0 by omega, pow_zero]
    linarith only [p1, p2, e]
  · have e : (1 / 2 : ℝ) ^ ((k - l) + (l - k)) = 1 := by
      rw [show (k - l) + (l - k) = 0 by omega, pow_zero]
    linarith only [p2, p3, e]

private theorem covBound_arith {a d x₁ x₂ x₃ x₄ p p₁ p₂ r r₁ r₂ : ℝ} (ha : a ≤ 2 / 5) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (s1 : a * (x₁ + x₂) ≤ d) (s2 : a * (x₃ + x₄) ≤ d) (s3 : a * (p₁ + p₂) ≤ p) (s4 : a * (r₁ + r₂) ≤ r) :
    a * ((x₁ + p₁ + r) + (x₂ + p₂ + r) + ((x₃ + p + r₁) + (x₄ + p + r₂))) ≤ 2 * (d + p + r) := by
  have s5 := mul_le_mul_of_nonneg_right ha hp
  have s6 := mul_le_mul_of_nonneg_right ha hr
  linarith only [s1, s2, s3, s4, s5, s6, hp, hr]

/-- One step in either argument decreases the bound. -/
private theorem covBound_step {a : ℝ} (ha : a ≤ 2 / 5) {i j : ℕ} (hi : i + 1 ≤ L) (hj : j + 1 ≤ L) (hij : i ≠ j) :
    a * (covBound L i (j + 1) + covBound L (i + 2) (j + 1) +
      (covBound L (i + 1) j + covBound L (i + 1) (j + 2))) ≤ 2 * covBound L (i + 1) (j + 1) := by
  have s1 := half_step ha (i := (i - (j + 1)) + (j + 1 - i)) (j := (i + 2 - (j + 1)) + (j + 1 - (i + 2)))
    (d := (i + 1 - (j + 1)) + (j + 1 - (i + 1))) (by omega)
  have s2 := half_step ha (i := (i + 1 - j) + (j - (i + 1))) (j := (i + 1 - (j + 2)) + (j + 2 - (i + 1)))
    (d := (i + 1 - (j + 1)) + (j + 1 - (i + 1))) (by omega)
  have s3 := half_step ha (i := L + 1 - i) (j := L + 1 - (i + 2)) (d := L + 1 - (i + 1)) (by omega)
  have s4 := half_step ha (i := L + 1 - j) (j := L + 1 - (j + 2)) (d := L + 1 - (j + 1)) (by omega)
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L + 1 - (i + 1)) := by positivity
  have hr : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L + 1 - (j + 1)) := by positivity
  unfold covBound
  exact covBound_arith ha hp hr s1 s2 s3 s4

/-- The step for the covariance, for real numbers. `A` is the mean at two walls, `u`, `v` are the means at one wall, and
the numbers with an index are the values after a step of one wall. -/
private theorem cov_arith {a e A A₁ A₂ A₃ A₄ u u₁ u₂ v v₁ v₂ H H₁ H₂ H₃ H₄ : ℝ} (ha : 0 ≤ a) (he : 2 ≤ e)
    (h : A - u * v ≤ H) (h1 : A₁ - u₁ * v ≤ H₁) (h2 : A₂ - u₂ * v ≤ H₂) (h3 : A₃ - u * v₁ ≤ H₃)
    (h4 : A₄ - u * v₂ ≤ H₄) (hu : (1 - 1 / e) * u + a / e * (u₁ + u₂) ≤ u)
    (hv : (1 - 1 / e) * v + a / e * (v₁ + v₂) ≤ v) (hH : a * (H₁ + H₂ + (H₃ + H₄)) ≤ 2 * H) :
    (1 - 2 / e) * A + a / e * (A₁ + A₂ + (A₃ + A₄)) -
      ((1 - 1 / e) * u + a / e * (u₁ + u₂)) * ((1 - 1 / e) * v + a / e * (v₁ + v₂)) ≤ H := by
  have he0 : 0 < e := by linarith only [he]
  have hc0 : 0 < 1 / e := one_div_pos.2 he0
  have hc1 : 1 / e ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) he
  have e1 : 2 / e = 2 * (1 / e) := by ring
  have e2 : a / e = a * (1 / e) := by ring
  rw [e2] at hu hv
  rw [e1, e2]
  generalize 1 / e = c at hc0 hc1 hu hv ⊢
  have du : a * (u₁ + u₂) ≤ u := by
    refine le_of_mul_le_mul_left ?_ hc0
    linarith only [hu]
  have dv : a * (v₁ + v₂) ≤ v := by
    refine le_of_mul_le_mul_left ?_ hc0
    linarith only [hv]
  have t1 : (1 - 2 * c) * (A - u * v) ≤ (1 - 2 * c) * H :=
    mul_le_mul_of_nonneg_left h (by linarith only [hc1])
  have t2 : a * c * ((A₁ - u₁ * v) + (A₂ - u₂ * v) + ((A₃ - u * v₁) + (A₄ - u * v₂))) ≤
      a * c * (H₁ + H₂ + (H₃ + H₄)) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)) (mul_nonneg ha hc0.le)
  have t3 : c * (a * (H₁ + H₂ + (H₃ + H₄))) ≤ c * (2 * H) := mul_le_mul_of_nonneg_left hH hc0.le
  have t4 : 0 ≤ c * c * ((u - a * (u₁ + u₂)) * (v - a * (v₁ + v₂))) :=
    mul_nonneg (mul_nonneg hc0.le hc0.le) (mul_nonneg (sub_nonneg.2 du) (sub_nonneg.2 dv))
  linear_combination t1 + t2 + t3 + t4

private theorem leftSites_zero (n : ℕ) : leftSites n 0 = ∅ :=
  (between_zero n 0).symm.trans (between_self n 0)

private theorem annPull_cov_le_aux {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 / 5) (hL : L < n)
    (hE : 2 ≤ reE (lollipop n L)) (T : ℕ) : ∀ k l : ℕ, k ≤ L + 1 → l ≤ L + 1 →
      annPull a (reW (lollipop n L)) T (between n k l) -
        annPull a (reW (lollipop n L)) T (leftSites n k) * annPull a (reW (lollipop n L)) T (leftSites n l) ≤
      covBound L k l := by
  have ha1 : 2 * a ≤ 1 := by linarith only [ha]
  have hw0 : ∀ e, 0 ≤ reW (lollipop n L) e := StrongKDesign.reW_nonneg (lollipop n L)
  have hw1 : ∑ e, reW (lollipop n L) e = 1 := StrongKDesign.sum_reW (by omega)
  have hE' : (2 : ℝ) ≤ (reE (lollipop n L) : ℝ) := by exact_mod_cast hE
  induction T with
  | zero =>
    intro k l _ _
    change (1 : ℝ) - 1 * 1 ≤ covBound L k l
    rw [mul_one, sub_self]
    exact covBound_nonneg L k l
  | succ T ih =>
    intro k l hk hl
    by_cases hk0 : k = 0
    · subst hk0
      rw [between_comm n 0 l, between_zero n l, leftSites_zero n, annPull_empty a hw1 (T + 1), one_mul, sub_self]
      exact covBound_nonneg L 0 l
    by_cases hl0 : l = 0
    · subst hl0
      rw [between_zero n k, leftSites_zero n, annPull_empty a hw1 (T + 1), mul_one, sub_self]
      exact covBound_nonneg L k 0
    by_cases hb : k = L + 1 ∨ l = L + 1 ∨ k = l
    · have h1 := annPull_le_one ha0 ha1 hw0 hw1 (T + 1) (between n k l)
      have h2 := mul_nonneg (annPull_nonneg ha0 hw0 (T + 1) (leftSites n k))
        (annPull_nonneg ha0 hw0 (T + 1) (leftSites n l))
      have h3 := one_le_covBound hb
      linarith only [h1, h2, h3]
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have hi : i + 1 ≤ L := by omega
    have hj : j + 1 ≤ L := by omega
    have hij : i ≠ j := by omega
    have dk := annPull_succ_le ha0 ha1 hw0 hw1 T (leftSites n (i + 1))
    have dl := annPull_succ_le ha0 ha1 hw0 hw1 T (leftSites n (j + 1))
    rw [annPull_wall_step a hL hi T] at dk
    rw [annPull_wall_step a hL hj T] at dl
    rw [annPull_between_step a hL hi hj hij T, annPull_wall_step a hL hi T, annPull_wall_step a hL hj T]
    exact cov_arith ha0 hE' (ih (i + 1) (j + 1) hk hl) (ih i (j + 1) (by omega) hl)
      (ih (i + 2) (j + 1) (by omega) hl) (ih (i + 1) j hk (by omega)) (ih (i + 1) (j + 2) hk (by omega)) dk dl
      (covBound_step ha hi hj hij)

/-- **The covariance of two walls.** -/
theorem annPull_cov_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 / 5) (hL : L < n) (hE : 2 ≤ reE (lollipop n L)) (T : ℕ)
    {k l : ℕ} (hk : k ≤ L + 1) (hl : l ≤ L + 1) :
    annPull a (reW (lollipop n L)) T (between n k l) -
        annPull a (reW (lollipop n L)) T (leftSites n k) * annPull a (reW (lollipop n L)) T (leftSites n l) ≤
      (1 / 2 : ℝ) ^ ((k - l) + (l - k)) + (1 / 2) ^ (L + 1 - k) + (1 / 2) ^ (L + 1 - l) :=
  annPull_cov_le_aux ha0 ha hL hE T k l hk hl

end StrongKDesign.SlowestGraphConstants

end
