import StrongKDesign.Graph.Cells.Defs
import RqcLean.Graph.ClusterWalk
import Misc.StrongKDesign.Graph.Cells.PairWeightGen
import StrongKDesign.Graph.ExpanderSingleLogStatement
import StrongKDesign.Middle.Lemma52
import Misc.StrongKDesign.Graph.Cells.Defs
import Misc.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# The weight of the bad patterns of a leaf

Lemmas 11 and 12 of the single-log expander proof (M17). Cells of `m` or `m + 1` sites of an order `v`, cell graph
`Gc = cellGraph G v m` of maximum degree `d_c = (m + 1) d`, leaf `L = leafCells n m j` (one or two cells). A pattern
`s` of the cells is bad for the leaf when the cluster of paired cells around `L` has at least `S` members
(`leafBadProj`). If `S ≥ 4 d_c s' + 4`, a bad pattern has a neighbour `w ∉ L` of the leaf and a closed walk from `w`
of length `2 (s' - 1)` through exactly `s'` paired cells. Hence `B⁺_j` is dominated by the sum of the cylinder
projectors of the supports of these walks, at most `2 d_c · d_c^{2(s'-1)}` terms, each of weight
`(2/λ)^{s'} + (2P)^{s'} η` (`λ = 8 d_c²`, item PW) after a seed `W` with `m(ν_W) ≤ η`.

## Main definitions

* `closedWalks Gc w ℓ`: the closed walks of length `ℓ` at `w`.

## Main results

* `sum_cylProj_sub_sum_patProj_posSemidef`, `sum_sum_cylProj_sub_posSemidef`: a set of patterns, each of which is
  paired on one of the sets `T i`, has projector at most `Σ_i cylProj Q (T i)`.
* `leafBadProj_le_sum_cylProj_gen`, `leafBadProj_le_sum_cylProj` (Lemma 11): `B⁺ ≤ Σ_{w, ω} cylProj (supp ω)`.
* `bw_arith`: the counting inequality
  `2D · D^{2(s'-1)} ((2/(8D²))^{s'} + (2P_r)^{s'} η) ≤ 4D (4^{-s'} + (2P D²)^{s'} η)`.
* **`re_trace_leafBadProj_le`** (Lemma 12): `tr(B⁺_j Φ_{W++l} ρ₀) ≤ 4 d_c (4^{-s'} + (2 P d_c²)^{s'} η)` for every
  `Q`-supported state `ρ₀`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

/-! ## Closed walks -/

section Walks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed walks of length `ℓ` at `w`. -/
def closedWalks (Gc : SimpleGraph V) [DecidableRel Gc.Adj] (w : V) (ℓ : ℕ) : Finset (Gc.Walk w w) :=
  Gc.finsetWalkLength ℓ w w

theorem mem_closedWalks {Gc : SimpleGraph V} [DecidableRel Gc.Adj] {w : V} {ℓ : ℕ} {ω : Gc.Walk w w} :
    ω ∈ closedWalks Gc w ℓ ↔ ω.length = ℓ :=
  SimpleGraph.mem_finsetWalkLength_iff

/-- At most `Δ ^ ℓ` closed walks of length `ℓ` at a vertex of a graph of maximum degree `Δ`. -/
theorem card_closedWalks_le (Gc : SimpleGraph V) [DecidableRel Gc.Adj] {Δ : ℕ}
    (hdeg : ∀ v, (Gc.neighborFinset v).card ≤ Δ) (w : V) (ℓ : ℕ) : (closedWalks Gc w ℓ).card ≤ Δ ^ ℓ :=
  (Finset.single_le_sum (f := fun u => (Gc.finsetWalkLength ℓ w u).card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ w)).trans (sum_card_finsetWalkLength_le Gc hdeg ℓ w)

end Walks

/-! ## Pattern domination -/

section Domination

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem bw_posSemidef_nsmul {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (c : ℕ) : (c • A).PosSemidef := by
  rw [← Finset.card_range c, ← Finset.sum_const]
  exact Matrix.posSemidef_sum _ fun _ _ => hA

/-- If each pattern of `bad` is paired (`false`) on one of the sets `T i`, `i ∈ I`, then
`Σ_{s ∈ bad} P_s ≤ Σ_{i ∈ I} cylProj Q (T i)`. -/
theorem sum_cylProj_sub_sum_patProj_posSemidef {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q)
    {κ : Type*} (I : Finset κ) (T : κ → Finset (Fin M)) (bad : Finset (Fin M → Bool))
    (hcov : ∀ s ∈ bad, ∃ i ∈ I, ∀ b ∈ T i, s b = false) :
    (∑ i ∈ I, cylProj Q (T i) - ∑ s ∈ bad, patProj Q s).PosSemidef := by
  have h1 : ∑ i ∈ I, cylProj Q (T i) =
      ∑ s, (I.filter fun i => ∀ b ∈ T i, s b = false).card • patProj Q s := by
    simp only [cylProj, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const]
  have h2 : ∑ s ∈ bad, patProj Q s = ∑ s, if s ∈ bad then patProj Q s else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum _ fun s _ => ?_
  set N := (I.filter fun i => ∀ b ∈ T i, s b = false).card with hN
  by_cases hs : s ∈ bad
  · obtain ⟨i, hi, hcond⟩ := hcov s hs
    have hpos : 0 < N := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hcond⟩⟩
    obtain ⟨c, hc⟩ : ∃ c, N = c + 1 := ⟨N - 1, by omega⟩
    rw [ite_eq_left hs, hc, succ_nsmul, add_sub_cancel_right]
    exact bw_posSemidef_nsmul (hQ.posSemidef_patProj s) c
  · rw [ite_eq_right hs, sub_zero]
    exact bw_posSemidef_nsmul (hQ.posSemidef_patProj s) N

/-- The nested form of `sum_cylProj_sub_sum_patProj_posSemidef`. -/
theorem sum_sum_cylProj_sub_posSemidef {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q)
    {κ : Type*} {τ : κ → Type*} (I : Finset κ) (J : (i : κ) → Finset (τ i)) (T : (i : κ) → τ i → Finset (Fin M))
    (bad : Finset (Fin M → Bool)) (hcov : ∀ s ∈ bad, ∃ i ∈ I, ∃ x ∈ J i, ∀ b ∈ T i x, s b = false) :
    (∑ i ∈ I, ∑ x ∈ J i, cylProj Q (T i x) - ∑ s ∈ bad, patProj Q s).PosSemidef := by
  rw [Finset.sum_sigma']
  exact sum_cylProj_sub_sum_patProj_posSemidef hQ (I.sigma J) (fun x => T x.1 x.2) bad fun s hs => by
    obtain ⟨i, hi, x, hx, h⟩ := hcov s hs
    exact ⟨⟨i, x⟩, Finset.mem_sigma.2 ⟨hi, hx⟩, h⟩

/-- **Lemma 11, general form.** In a graph of maximum degree `Δ`, for a set `L` of at most two vertices and
`S ≥ 4 Δ s' + 4`, the bad patterns of `L` are dominated by the cylinder projectors of the supports of the closed
walks of length `2 (s' - 1)` through exactly `s'` vertices, at the neighbours of `L` outside `L`. -/
theorem leafBadProj_le_sum_cylProj_gen {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q)
    (Gc : SimpleGraph (Fin M)) [DecidableRel Gc.Adj] {Δ : ℕ} (hdeg : ∀ v, (Gc.neighborFinset v).card ≤ Δ)
    {L : Finset (Fin M)} (hL : L.card ≤ 2) {S s' : ℕ} (hS : 4 * Δ * s' + 4 ≤ S) (hs' : 1 ≤ s') :
    ((∑ w ∈ Finset.univ.filter (fun w => w ∉ L ∧ ∃ a ∈ L, Gc.Adj a w),
        ∑ ω ∈ closedWalks Gc w (2 * (s' - 1)) with ω.support.toFinset.card = s',
          cylProj Q ω.support.toFinset) - leafBadProj Q Gc L S).PosSemidef := by
  refine sum_sum_cylProj_sub_posSemidef hQ (τ := fun w => Gc.Walk w w) _
    (fun w => (closedWalks Gc w (2 * (s' - 1))).filter fun ω => ω.support.toFinset.card = s')
    (fun w ω => ω.support.toFinset)
    (Finset.univ.filter fun s : Fin M → Bool => S ≤ (clusterOf Gc L (pairedSet s)).card) ?_
  intro s hs
  have hbig : 4 * Δ * s' + 4 ≤ (clusterOf Gc L (pairedSet s)).card := hS.trans (Finset.mem_filter.1 hs).2
  obtain ⟨w, hwL, ⟨a, haL, hadj⟩, -, T, hwT, hTsub, hcard, hconn⟩ := exists_big_part Gc hdeg hL hbig
  obtain ⟨ω, hlen, hsupp, hsub⟩ := exists_closedWalk_card Gc hwT hconn hs' hcard
  refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hwL, a, haL, hadj⟩, ω,
    Finset.mem_filter.2 ⟨mem_closedWalks.2 hlen, hsupp⟩, fun b hb => ?_⟩
  have hbT := hTsub (hsub b (List.mem_toFinset.1 hb))
  exact mem_pairedSet.1 (Finset.mem_sdiff.1 hbT).1

end Domination

/-- **Lemma 11 for the cells.** For `G` of maximum degree `d` and `S ≥ 4 (m + 1) d s' + 4`, the bad patterns of the
leaf `j` are dominated by the cylinder projectors of the supports of the closed walks of length `2 (s' - 1)` with
exactly `s'` cells, at the neighbours of the leaf outside it. -/
theorem leafBadProj_le_sum_cylProj {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {d : ℕ} (hdeg : MaxDegLe G d) (v : Fin n ≃ Fin n) {m : ℕ}
    (hm : 2 ≤ m) (hr : n % m ≤ n / m) (S s' : ℕ) (hS : 4 * ((m + 1) * d) * s' + 4 ≤ S) (hs' : 1 ≤ s') (j : ℕ) :
    ((∑ w ∈ Finset.univ.filter (fun w => w ∉ leafCells n m j ∧ ∃ a ∈ leafCells n m j, (cellGraph G v m).Adj a w),
        ∑ ω ∈ closedWalks (cellGraph G v m) w (2 * (s' - 1)) with ω.support.toFinset.card = s',
          Rqc.cylProj (cellQ (q := q) p p' α v m) ω.support.toFinset) -
      leafBadProj (cellQ (q := q) p p' α v m) (cellGraph G v m) (leafCells n m j) S).PosSemidef :=
  leafBadProj_le_sum_cylProj_gen (isProjFamily_cellQ p p' α v m) (cellGraph G v m)
    (cellGraph_degree_le hdeg v hm hr) (card_leafCells_le j) hS hs'

/-- The counting inequality of Lemma 12: with `D ≥ 1`, `0 ≤ P_r ≤ P`, `η ≥ 0`, `s ≥ 1`,
`2D · D^{2(s-1)} ((2/(8D²))^s + (2P_r)^s η) ≤ 4D (4^{-s} + (2 P D²)^s η)`. -/
theorem bw_arith {D Pr Pk η : ℝ} (hD : 1 ≤ D) (hPr : 0 ≤ Pr) (hP : Pr ≤ Pk) (hη : 0 ≤ η) {s : ℕ} (hs : 1 ≤ s) :
    2 * D * (D ^ (2 * (s - 1)) * ((2 / (8 * D ^ 2)) ^ s + (2 * Pr) ^ s * η)) ≤
      4 * D * ((1 / 4) ^ s + (2 * Pk * D ^ 2) ^ s * η) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_mul]
  have hX1 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hX0 : 0 < D ^ 2 := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hq4 : (0 : ℝ) ≤ (1 / 4) ^ (t + 1) := by positivity
  have e1 : (2 / (8 * D ^ 2)) ^ (t + 1) = (1 / 4) ^ (t + 1) * ((D ^ 2) ^ (t + 1))⁻¹ := by
    rw [show 2 / (8 * D ^ 2) = 1 / 4 * (D ^ 2)⁻¹ by ring, mul_pow, inv_pow]
  have e2 : (D ^ 2) ^ t * ((D ^ 2) ^ (t + 1))⁻¹ = (D ^ 2)⁻¹ := by
    rw [pow_succ (D ^ 2) t, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero t hX0.ne'), one_mul]
  have hXi : (D ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX1
  have h1 : 2 * D * ((D ^ 2) ^ t * (2 / (8 * D ^ 2)) ^ (t + 1)) ≤ 4 * D * (1 / 4) ^ (t + 1) := by
    rw [e1, show (D ^ 2) ^ t * ((1 / 4) ^ (t + 1) * ((D ^ 2) ^ (t + 1))⁻¹) =
      (1 / 4) ^ (t + 1) * ((D ^ 2) ^ t * ((D ^ 2) ^ (t + 1))⁻¹) by ring, e2]
    have h3 : (1 / 4 : ℝ) ^ (t + 1) * (D ^ 2)⁻¹ ≤ (1 / 4) ^ (t + 1) := by
      have h5 := mul_le_mul_of_nonneg_left hXi hq4
      rwa [mul_one] at h5
    have h4 : 0 ≤ D * (1 / 4 : ℝ) ^ (t + 1) := mul_nonneg hD0 hq4
    calc 2 * D * ((1 / 4) ^ (t + 1) * (D ^ 2)⁻¹) ≤ 2 * D * (1 / 4) ^ (t + 1) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ ≤ 4 * D * (1 / 4) ^ (t + 1) := by linarith
  have h2 : 2 * D * ((D ^ 2) ^ t * ((2 * Pr) ^ (t + 1) * η)) ≤
      4 * D * ((2 * Pk * D ^ 2) ^ (t + 1) * η) := by
    have a1 : (D ^ 2) ^ t ≤ (D ^ 2) ^ (t + 1) := pow_le_pow_right₀ hX1 (Nat.le_succ t)
    have a2 : (2 * Pr) ^ (t + 1) ≤ (2 * Pk) ^ (t + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have b1 : 0 ≤ (2 * Pr) ^ (t + 1) := pow_nonneg (by linarith) _
    have b2 : 0 ≤ (2 * Pk) ^ (t + 1) := pow_nonneg (by linarith) _
    have b3 : 0 ≤ (D ^ 2) ^ (t + 1) := by positivity
    have hY : 0 ≤ 2 * D * ((D ^ 2) ^ (t + 1) * ((2 * Pk) ^ (t + 1) * η)) :=
      mul_nonneg (mul_nonneg zero_le_two hD0) (mul_nonneg b3 (mul_nonneg b2 hη))
    calc 2 * D * ((D ^ 2) ^ t * ((2 * Pr) ^ (t + 1) * η))
        ≤ 2 * D * ((D ^ 2) ^ (t + 1) * ((2 * Pk) ^ (t + 1) * η)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hD0)
          exact mul_le_mul a1 (mul_le_mul_of_nonneg_right a2 hη) (mul_nonneg b1 hη) b3
      _ ≤ 2 * (2 * D * ((D ^ 2) ^ (t + 1) * ((2 * Pk) ^ (t + 1) * η))) := by linarith
      _ = 4 * D * ((2 * Pk * D ^ 2) ^ (t + 1) * η) := by rw [mul_pow (2 * Pk)]; ring
  calc 2 * D * ((D ^ 2) ^ t * ((2 / (8 * D ^ 2)) ^ (t + 1) + (2 * Pr) ^ (t + 1) * η))
      = 2 * D * ((D ^ 2) ^ t * (2 / (8 * D ^ 2)) ^ (t + 1)) +
          2 * D * ((D ^ 2) ^ t * ((2 * Pr) ^ (t + 1) * η)) := by ring
    _ ≤ 4 * D * (1 / 4) ^ (t + 1) + 4 * D * ((2 * Pk * D ^ 2) ^ (t + 1) * η) := add_le_add h1 h2
    _ = 4 * D * ((1 / 4) ^ (t + 1) + (2 * Pk * D ^ 2) ^ (t + 1) * η) := by ring

/-! ## Lemma 12 -/

section Weight

variable {n q : ℕ} {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **Lemma 12 (M17).** Cells of the order `v` with `m ≥ 2`, `G` of maximum degree `d ≥ 1`, cell condition
`(8 d_c² P)^P ≤ q^{2m}` and `2k ≤ q^m` (`d_c = (m + 1) d`, `P = ⌊k²/4⌋`), a sector with `r + r' + 2 ≤ k` and
`S ≥ 4 d_c s' + 4`. For a `Q`-supported state `ρ₀`, a seed `W` with `m(ν_W) ≤ η` and any list `l`, the bad
patterns of the leaf `j` have weight `tr(B⁺_j Φ_{W++l} ρ₀) ≤ 4 d_c (4^{-s'} + (2 P d_c²)^{s'} η)`. -/
theorem re_trace_leafBadProj_le (hq : 2 ≤ q) (hn : 1 ≤ n) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m)
    (hr : n % m ≤ n / m) {k d : ℕ} (hd : 1 ≤ d) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : MaxDegLe G d) (hm8 : (8 * ((m + 1) * d) ^ 2 * sleP k) ^ sleP k ≤ q ^ (2 * m))
    (hα : 2 * k ≤ q ^ m) (hrk : r + r' + 2 ≤ k) (S s' : ℕ) (hS : 4 * ((m + 1) * d) * s' + 4 ≤ S)
    (hs' : 1 ≤ s') (j : ℕ) {b : ℕ} (W : Fin b → Edge n) {η : ℝ} (hη : 0 ≤ η) (hW : MErrLe (q := q) W η)
    (l : List (Edge n)) {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) :
    (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (cellGraph G v m) (leafCells n m j) S *
        chanList (r + 1) (r' + 1) α (List.ofFn W ++ l) ρ₀).trace.re ≤
      4 * (((m + 1) * d : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ s' +
        (2 * (sleP k : ℝ) * (((m + 1) * d : ℕ) : ℝ) ^ 2) ^ s' * η) := by
  have hq1 : 1 ≤ q := by omega
  have hdc : 1 ≤ (m + 1) * d := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have e : List.ofFn W ++ l = List.ofFn (cat W l.get) := by
    rw [List.ofFn_fin_append, List.ofFn_get]
  have hS' := (mErrLe_cat_right W l.get hW).1
  rw [e]
  have hσ := posSemidef_chanList (r + 1) (r' + 1) α (List.ofFn (cat W l.get)) hρ₀.1
  have hcap : ∀ (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α B i j * chanList (r + 1) (r' + 1) α (List.ofFn (cat W l.get)) ρ₀).trace.re ≤
        1 / ((q : ℝ) ^ B.card) ^ 2 + η :=
    fun B i j => latPair_weight_le_of_Q hq hn B i j (cat W l.get) hS' hρ₀ hQ
  -- the number of pairs of the sector is at most `⌊k²/4⌋`
  have hPr : (r + 1) * (r' + 1) ≤ sleP k := by
    unfold sleP
    rw [Nat.le_div_iff_mul_le (show 0 < 4 by norm_num)]
    have h1 : (r + 1) * (r' + 1) * 4 ≤ (r + 1 + (r' + 1)) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((r : ℤ) - r')]
    exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
  have hPr1 : 1 ≤ (r + 1) * (r' + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hlam : 2 ≤ 8 * ((m + 1) * d) ^ 2 := by
    have h1 : 1 ≤ ((m + 1) * d) ^ 2 := Nat.one_le_pow _ _ hdc
    generalize ((m + 1) * d) ^ 2 = X at h1 ⊢
    omega
  have hbase : 0 < 8 * ((m + 1) * d) ^ 2 * sleP k :=
    Nat.mul_pos ((show 0 < 2 by norm_num).trans_le hlam) (hPr1.trans hPr)
  have hmP : (8 * ((m + 1) * d) ^ 2 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m) :=
    calc (8 * ((m + 1) * d) ^ 2 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1))
        ≤ (8 * ((m + 1) * d) ^ 2 * sleP k) ^ ((r + 1) * (r' + 1)) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hPr) _
      _ ≤ (8 * ((m + 1) * d) ^ 2 * sleP k) ^ sleP k := Nat.pow_le_pow_right hbase hPr
      _ ≤ q ^ (2 * m) := hm8
  have hα' : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m := le_trans (by omega) hα
  have hPW : ∀ T : Finset (Fin (n / m)),
      (Rqc.cylProj (cellQ (q := q) (r + 1) (r' + 1) α v m) T *
          chanList (r + 1) (r' + 1) α (List.ofFn (cat W l.get)) ρ₀).trace.re ≤
        (2 / ((8 * ((m + 1) * d) ^ 2 : ℕ) : ℝ)) ^ T.card +
          (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ T.card * η :=
    fun T => re_trace_cylProj_le_of_caps_gen (J := fun i : Fin (n / m) => cellSites v m i) hq1
      (fun b c hbc => disjoint_cellSites v fun h => hbc (Fin.ext h)) (fun b => (card_cellSites hm hr v b.2).1)
      hlam hmP hα' hη hσ hcap T
  -- the operator inequality (Lemma 11)
  have hDom := leafBadProj_le_sum_cylProj (q := q) (r + 1) (r' + 1) α G hdeg v hm hr S s' hS hs' j
  have hdegc := cellGraph_degree_le hdeg v hm hr
  set σ := chanList (r + 1) (r' + 1) α (List.ofFn (cat W l.get)) ρ₀
  set Wf := Finset.univ.filter
    (fun w => w ∉ leafCells n m j ∧ ∃ a ∈ leafCells n m j, (cellGraph G v m).Adj a w)
  set ℓ := 2 * (s' - 1) with hℓ
  set D : ℝ := (((m + 1) * d : ℕ) : ℝ) with hD
  set X0 : ℝ := (2 / ((8 * ((m + 1) * d) ^ 2 : ℕ) : ℝ)) ^ s' +
    (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ s' * η with hX0
  have hX0nn : 0 ≤ X0 := by
    rw [hX0]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) hη)
  have hle : (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (cellGraph G v m) (leafCells n m j) S *
      σ).trace.re ≤ ((∑ w ∈ Wf, ∑ ω ∈ closedWalks (cellGraph G v m) w ℓ with ω.support.toFinset.card = s',
        Rqc.cylProj (cellQ (q := q) (r + 1) (r' + 1) α v m) ω.support.toFinset) * σ).trace.re := by
    have h0 := Rqc.re_trace_mul_nonneg hDom hσ
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h0
    linarith
  have hWcard : Wf.card ≤ 2 * ((m + 1) * d) := by
    calc Wf.card ≤ ((leafCells n m j).biUnion fun a => (cellGraph G v m).neighborFinset a).card := by
          refine Finset.card_le_card fun w hw => ?_
          obtain ⟨-, -, a, ha, hadj⟩ := Finset.mem_filter.1 hw
          exact Finset.mem_biUnion.2 ⟨a, ha, by simpa using hadj⟩
      _ ≤ ∑ a ∈ leafCells n m j, ((cellGraph G v m).neighborFinset a).card := Finset.card_biUnion_le
      _ ≤ (leafCells n m j).card * ((m + 1) * d) := by
          simpa using Finset.sum_le_card_nsmul (leafCells n m j)
            (fun a => ((cellGraph G v m).neighborFinset a).card) ((m + 1) * d) (fun a _ => hdegc a)
      _ ≤ 2 * ((m + 1) * d) := Nat.mul_le_mul_right _ (card_leafCells_le j)
  have hWcardR : (Wf.card : ℝ) ≤ 2 * D := by
    rw [hD]
    exact_mod_cast hWcard
  have hinner : ∀ w ∈ Wf, ((∑ ω ∈ closedWalks (cellGraph G v m) w ℓ with ω.support.toFinset.card = s',
      Rqc.cylProj (cellQ (q := q) (r + 1) (r' + 1) α v m) ω.support.toFinset) * σ).trace.re ≤ D ^ ℓ * X0 := by
    intro w _
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    have hcardN : ((closedWalks (cellGraph G v m) w ℓ).filter
        fun ω => ω.support.toFinset.card = s').card ≤ ((m + 1) * d) ^ ℓ :=
      (Finset.card_filter_le _ _).trans (card_closedWalks_le (cellGraph G v m) hdegc w ℓ)
    have hcardR : (((closedWalks (cellGraph G v m) w ℓ).filter
        fun ω => ω.support.toFinset.card = s').card : ℝ) ≤ D ^ ℓ := by
      rw [hD]
      exact_mod_cast hcardN
    calc ∑ ω ∈ closedWalks (cellGraph G v m) w ℓ with ω.support.toFinset.card = s',
          (Rqc.cylProj (cellQ (q := q) (r + 1) (r' + 1) α v m) ω.support.toFinset * σ).trace.re
        ≤ ∑ ω ∈ closedWalks (cellGraph G v m) w ℓ with ω.support.toFinset.card = s', X0 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have h := hPW ω.support.toFinset
          rw [(Finset.mem_filter.1 hω).2] at h
          exact h
      _ = (((closedWalks (cellGraph G v m) w ℓ).filter
            fun ω => ω.support.toFinset.card = s').card : ℝ) * X0 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ ℓ * X0 := mul_le_mul_of_nonneg_right hcardR hX0nn
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact_mod_cast hdc
  have hlamR : ((8 * ((m + 1) * d) ^ 2 : ℕ) : ℝ) = 8 * D ^ 2 := by
    simp only [hD, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hPrR : (((r + 1) * (r' + 1) : ℕ) : ℝ) ≤ (sleP k : ℝ) := by exact_mod_cast hPr
  refine hle.trans ?_
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  calc ∑ w ∈ Wf, ((∑ ω ∈ closedWalks (cellGraph G v m) w ℓ with ω.support.toFinset.card = s',
          Rqc.cylProj (cellQ (q := q) (r + 1) (r' + 1) α v m) ω.support.toFinset) * σ).trace.re
      ≤ ∑ _w ∈ Wf, D ^ ℓ * X0 := Finset.sum_le_sum hinner
    _ = (Wf.card : ℝ) * (D ^ ℓ * X0) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * D * (D ^ ℓ * X0) := mul_le_mul_of_nonneg_right hWcardR (mul_nonneg (pow_nonneg (by linarith) _) hX0nn)
    _ ≤ 4 * D * ((1 / 4 : ℝ) ^ s' + (2 * (sleP k : ℝ) * D ^ 2) ^ s' * η) := by
      rw [hX0, hlamR, hℓ]
      exact bw_arith hD1 (Nat.cast_nonneg _) hPrR hη hs'

end Weight

end StrongKDesign

end
