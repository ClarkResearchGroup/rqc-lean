import Designs.KCopies.Step2GatesToRegion.ParityLayers
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.OneState
import Misc.Designs.Sharpenings.PairsLargeK.TwoLayers

/-!
# The entropy of a path block, with a constant uniform in the local dimension

The even and the odd edges of a path on `m` sites are two layers of disjoint gates. Their product is within
`2q/(q² + 1)` of the Haar twirl of the path in the Hilbert–Schmidt norm, so the two-layer estimate
(`TwoLayers.lean`) applies with `C = q^{2km}`.

## Main results

* `Drel_chanList_le`: the entropy to the image of a list of gates is at most the sum over the gates;
* **`Drel_pathSitesV_le_layers`**: `D(ρ‖E_A ρ) ≤ ((22/7) k m + 27) Σ_j D(ρ‖E_{j,j+1} ρ)` for a path `A` of `m` sites and
  every `q ≥ 2`;
* **`staticLe_layers`**: `StaticLe n q k B (3 ((22/7) k (3B) + 27))`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n b q k : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-! ## Lists of gates -/

/-- A list of pairwise disjoint gates is a conditional expectation. -/
theorem isCondExp_chanList {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f) :
    Rqc.IsCondExp (chanList (q := q) p p' α l) := by
  induction l with
  | nil => exact ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons e l ih =>
    rw [List.pairwise_cons] at hl
    exact (ih hl.2).comp_of_comm (isCondExp_gateCE p p' α e) (gateCE_comm_chanList p p' α hl.1)

/-- `D(ρ‖P σ) ≤ Σ_e D(ρ‖E_e ρ) + D(ρ‖σ)` for a list `P` of gates. -/
theorem Drel_chanList_le (l : List (Edge n)) {ρ σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (hσ : σ.PosDef) :
    Rqc.Drel ρ (chanList p p' α l σ) ≤ (l.map fun e => Rqc.Drel ρ (gateCE p p' α e ρ)).sum + Rqc.Drel ρ σ := by
  induction l generalizing σ with
  | nil => simp
  | cons e l ih =>
    have hE := isCondExp_gateCE (q := q) p p' α e
    have h1 := ih (hE.posDef hσ)
    have h2 := hE.Drel_map_le_add hρ hσ
    rw [chanList_cons, List.map_cons, List.sum_cons]
    linarith

/-- A sum over the odd and the even positions of a path is the sum over all positions. -/
theorem sum_parityIdx (f : Fin (b - 1) → ℝ) :
    ((parityIdx b 0).reverse.map f).sum + ((parityIdx b 1).reverse.map f).sum = ∑ i, f i := by
  have h : ∀ r, ((parityIdx b r).reverse.map f).sum = ∑ i with i.1 % 2 = r, f i := fun r => by
    rw [List.map_reverse, List.sum_reverse, ← List.sum_toFinset f (nodup_parityIdx b r)]
    refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    rw [List.mem_toFinset, mem_parityIdx, Finset.mem_filter]
    simp
  rw [h, h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (b - 1) => i.1 % 2 = 0) f]
  congr 1
  refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-! ## The number of layers -/

/-- `(2q/(q² + 1))²⁸ ≤ q⁻⁹` for `q ≥ 2`. -/
theorem two_overlap_pow_le (hq : 2 ≤ q) : (2 * PathGap.overlap q) ^ 28 * (q : ℝ) ^ 9 ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have e : (2 * PathGap.overlap q) ^ 28 * (q : ℝ) ^ 9 = 2 ^ 28 * (q : ℝ) ^ 37 / ((q : ℝ) ^ 2 + 1) ^ 28 := by
    unfold PathGap.overlap
    field_simp
  rw [e, div_le_one (by positivity)]
  rcases hq.eq_or_lt with rfl | h3
  · norm_num
  · have h3' : (3 : ℝ) ≤ q := by exact_mod_cast h3
    calc 2 ^ 28 * (q : ℝ) ^ 37 ≤ (q : ℝ) ^ 19 * (q : ℝ) ^ 37 :=
          mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ^ 28 ≤ 3 ^ 19).trans
            (pow_le_pow_left₀ (by norm_num) h3' 19)) (by positivity)
      _ = ((q : ℝ) ^ 2) ^ 28 := by ring
      _ ≤ ((q : ℝ) ^ 2 + 1) ^ 28 := pow_le_pow_left₀ (by positivity) (by linarith) 28

/-- `K = 7 j` rounds with `9 j ≥ 2 N + 8` reduce the index constant `q^{2N}` below `1/200`. -/
theorem index_mul_pow_le (hq : 2 ≤ q) {N j : ℕ} (hj : 2 * N + 8 ≤ 9 * j) :
    2 * ((q : ℝ) ^ N) ^ 2 * ((2 * PathGap.overlap q) ^ 2) ^ (2 * (7 * j)) ≤ 1 / 100 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hy0 : 0 ≤ 2 * PathGap.overlap q := mul_nonneg zero_le_two (PathGap.overlap_nonneg q)
  have hy := two_overlap_pow_le hq
  set y := 2 * PathGap.overlap q
  have h1 : (y ^ 28 * (q : ℝ) ^ 9) ^ j ≤ 1 := pow_le_one₀ (by positivity) hy
  have h2 : (q : ℝ) ^ (2 * N + 8) ≤ (q : ℝ) ^ (9 * j) := pow_le_pow_right₀ (by linarith) hj
  have h3 : (2 : ℝ) ^ 8 ≤ (q : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hq2 8
  set x := y ^ (28 * j) with hx
  have hx0 : 0 ≤ x := by positivity
  have e1 : (y ^ 28 * (q : ℝ) ^ 9) ^ j = x * (q : ℝ) ^ (9 * j) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e2 : 2 * ((q : ℝ) ^ N) ^ 2 * (y ^ 2) ^ (2 * (7 * j)) = 2 * (x * (q : ℝ) ^ (2 * N)) := by
    rw [hx, ← pow_mul, ← pow_mul, show 2 * (2 * (7 * j)) = 28 * j by ring, Nat.mul_comm N 2]
    ring
  rw [e1] at h1
  rw [e2]
  have h4 := mul_le_mul_of_nonneg_left h2 hx0
  have h5 : x * (q : ℝ) ^ (2 * N) * 2 ^ 8 ≤ x * (q : ℝ) ^ (2 * N + 8) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-! ## The path block -/

/-- **The entropy of a path block from the two layers of its edges.** -/
theorem Drel_pathSitesV_le_layers (hq : 2 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {m : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV v 0 m) ρ) ≤
      (22 / 7 * (k * m) + 27) * ∑ j ∈ Finset.Ico 0 (m - 1), vEdgeDrel p p' α v ρ j := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  set s : Fin m ↪ Fin n := vInterval v 0 m (by omega) with hs
  have hreg : regionCE (q := q) p p' α (pathSitesV v 0 m) = blockTwirl s p p' α :=
    regionCE_pathSitesV_eq_blockTwirl p p' α v (Nat.zero_le m) hm
  rw [hreg]
  set d : Fin (m - 1) → ℝ := fun i => Rqc.Drel ρ (gateCE p p' α (blockEdge s i) ρ) with hd
  have hsum : ∑ j ∈ Finset.Ico 0 (m - 1), vEdgeDrel p p' α v ρ j = ∑ i, d i := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vEdgeDrel, dite_eq_left (by have := i.2; omega), hd, hs]
    simp only [blockEdge_vInterval, Nat.zero_add]
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    have hE := isCondExp_gateCE (q := q) p p' α (blockEdge s i)
    exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)
  rw [hsum]
  -- the two layers
  set A := chanList (q := q) p p' α ((parityIdx m 0).reverse.map (blockEdge s)) with hAd
  set B := chanList (q := q) p p' α ((parityIdx m 1).reverse.map (blockEdge s)) with hBd
  have hA : Rqc.IsCondExp A := isCondExp_chanList p p' α (pairwise_parityLayer_reverse s 0)
  have hB : Rqc.IsCondExp B := isCondExp_chanList p p' α (pairwise_parityLayer_reverse s 1)
  have hfix : ∀ (r : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      chanList p p' α ((parityIdx m r).reverse.map (blockEdge s)) (blockTwirl s p p' α X) =
      blockTwirl s p p' α X := fun r X => by
    refine chanList_eq_self_of_fixed fun e he => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact groupTwirl_blockTwirl s p p' α i ((parRepA p p' α).comp (gateRep (blockEdge s i))) (fun _ => rfl) X
  have hletters : Rqc.Drel ρ (A ρ) + Rqc.Drel ρ (B ρ) ≤ ∑ i, d i := by
    have h1 := Drel_chanList_le p p' α ((parityIdx m 0).reverse.map (blockEdge s)) hρ hρ
    have h2 := Drel_chanList_le p p' α ((parityIdx m 1).reverse.map (blockEdge s)) hρ hρ
    rw [Rqc.Drel_self, add_zero, List.map_map] at h1 h2
    rw [← sum_parityIdx d]
    exact add_le_add h1 h2
  -- the constants
  set C : ℝ := ((q : ℝ) ^ (m * k)) ^ 2 with hCd
  have hC : 1 ≤ C := one_le_pow₀ (one_le_pow₀ hq1)
  have hCD : (Rqc.twirlDim (blockRep (q := q) s p p' α) : ℝ) ≤ C := by
    have h : (Rqc.twirlDim (blockRep (q := q) s p p' α) : ℝ) ≤ ((q : ℝ) ^ (m * (p + p'))) ^ 2 := by
      exact_mod_cast twirlDim_blockRep_le (q := q) s p p' α
    exact h.trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hq1 (Nat.mul_le_mul_left m hpk)) 2)
  set j := (2 * (m * k) + 16) / 9 with hj
  have hj1 : 2 * (m * k) + 8 ≤ 9 * j := by omega
  have hj2 : 9 * j ≤ 2 * (m * k) + 16 := by omega
  have hr0 : 0 < (2 * PathGap.overlap q) ^ 2 := by
    unfold PathGap.overlap
    positivity
  have hF := Rqc.isCondExp_groupTwirl (haar (Reg m q)) (blockRep (q := q) s p p' α)
  have h := Drel_condExp_le_two_layers hA hB hF (hfix 0) (hfix 1) hr0
    (hsN_parityLayers_sub_blockTwirl_le s (brickworkBound_two_overlap hq hm2 (p + p'))) hC hρ
    (Rqc.posSemidef_smul_groupTwirl_sub_of_le _ (blockRep (q := q) s p p' α) hCD hρ.posSemidef)
    (Rqc.Drel_nonneg hρ.posSemidef (hB.posDef hρ) htr (by rw [hB.trace]; exact htr)) (K := 7 * j) (by omega)
  change _ * Rqc.Drel ρ (blockTwirl s p p' α ρ) ≤ _ at h
  have hδ := index_mul_pow_le hq hj1
  rw [← hCd] at hδ
  have hbt := isCondExp_blockTwirl (q := q) s p p' α
  have hD0 : 0 ≤ Rqc.Drel ρ (blockTwirl s p p' α ρ) :=
    Rqc.Drel_nonneg hρ.posSemidef (hbt.posDef hρ) htr (by rw [hbt.trace]; exact htr)
  have hS0 : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd0 i
  have h1 := mul_le_mul_of_nonneg_right (show (99 : ℝ) / 100 ≤ 1 - 2 * C * ((2 * PathGap.overlap q) ^ 2) ^ (2 * (7 * j))
    by linarith) hD0
  have h2 := mul_le_mul_of_nonneg_left hletters (show (0 : ℝ) ≤ 2 * (7 * j : ℕ) + 1 by positivity)
  have hj3 : (9 : ℝ) * j ≤ 2 * (m * k) + 16 := by exact_mod_cast hj2
  have h3 : 100 / 99 * (2 * ((7 * j : ℕ) : ℝ) + 1) ≤ 22 / 7 * (k * m) + 27 := by
    push_cast
    linarith [show (0 : ℝ) ≤ m * k by positivity]
  have h4 := mul_le_mul_of_nonneg_right h3 hS0
  linarith

/-- **The Haar twirls of uniform sets against one uniformly random gate**, uniformly in `q`. -/
theorem staticLe_layers {B : ℕ} (hq : 2 ≤ q) (hB : 1 ≤ B) (hn : 3 * B ≤ n) :
    StaticLe n q k B (3 * (22 / 7 * (k * (3 * B)) + 27)) :=
  staticLe_of_path hB hn (by positivity) fun p p' _ hpk α _ _ _ hρ htr v => by
    have h := Drel_pathSitesV_le_layers p p' α hq hpk v (show 2 ≤ 3 * B by omega) hn hρ htr
    push_cast at h
    exact h

end StrongKDesign

end
