import Misc.Designs.StrongKDesign.RandomEdge.Exp.WeightW
import Misc.Designs.StrongKDesign.Graph.Cells.TheoremM
import Misc.Designs.StrongKDesign.Graph.Cells.BadWeight
import Misc.Designs.StrongKDesign.Graph.Cells.Defs
import Misc.Designs.StrongKDesign.Graph.Cells.PairWeightGen
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogConst
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# The bad weight of Theorem M on the averaged trajectory

Notation of `Misc/Designs/StrongKDesign/RandomEdge/Exp/Base.lean`: `w : Edge n → ℝ` a probability vector,
`Φ^T = annChanW p p' α w T`.
The additive term `tr(Bad σ)` of Theorem M (`sleBadOp`, `Misc/Designs/StrongKDesign/Graph/Cells/TheoremM.lean`) is
bounded by `tmin / 4` in `re_trace_sleBadOp_le_tmin` for the states `Φ_{W++l} ρ₀` of a seed `W` and a list `l`. That
proof uses the state only through `σ ⪰ 0` and the single-pair caps `tr(Ω^{ij}_B σ) ≤ q^{-2|B|} + η`. Here the bound is
restated with the caps as hypotheses, and the caps are supplied on the averaged trajectory `σ = Φ_w^{a+s} ρ₀` from the
`(1,1)` error of `iidLawW n q w a` (`latPair_annChanW_cap`, `parErrLe11_iidLawW_add`).

## Main results

* `re_trace_leafBadProj_le_of_caps`: Lemma 12 (`re_trace_leafBadProj_le`) for every `σ ⪰ 0` with the pair caps at
  accuracy `η`: `tr(B⁺_j σ) ≤ 4 d_c (4^{-s'} + (2 P d_c²)^{s'} η)`;
* `re_trace_sleBadOp_le_tmin_of_caps`: for every state with the pair caps at `0 ≤ η ≤ sleEtaM`,
  `tr(Bad σ) ≤ tmin / 4`;
* `re_trace_sleBadOp_annChanW_le`: `tr(Bad Φ_w^{a+s} ρ₀) ≤ tmin / 4` for a `Q`-supported state `ρ₀` once
  `ParErrLe (iidLawW n q w a) 1 1 η`;
* `re_trace_sleBadOp_annChanW_mixId_le`: for the mixture `mixId δ ρ₀`,
  `tr(Bad Φ_w^{a+s} (mixId δ ρ₀)) ≤ tmin / 4 + δ b_max`, `b_max = 2 C_path b_L n`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q k : ℕ} {Δ θ : ℝ}

section Lattice

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **Lemma 12, caps form.** Cells of the order `v` with `m ≥ 2`, `G` of maximum degree `d ≥ 1`, the cell conditions
of `re_trace_leafBadProj_le`, `S ≥ 4 d_c s' + 4`. For every `σ ⪰ 0` whose single-pair weights are capped,
`tr(Ω^{ij}_B σ) ≤ q^{-2|B|} + η`, the bad patterns of the leaf `j` have weight
`tr(B⁺_j σ) ≤ 4 d_c (4^{-s'} + (2 P d_c²)^{s'} η)`. -/
theorem re_trace_leafBadProj_le_of_caps (hq : 1 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m)
    (hr : n % m ≤ n / m) {d : ℕ} (hd : 1 ≤ d) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : MaxDegLe G d) (hm8 : (8 * ((m + 1) * d) ^ 2 * sleP k) ^ sleP k ≤ q ^ (2 * m))
    (hα : 2 * k ≤ q ^ m) (hrk : r + r' + 2 ≤ k) (S s' : ℕ) (hS : 4 * ((m + 1) * d) * s' + 4 ≤ S)
    (hs' : 1 ≤ s') (j : ℕ) {η : ℝ} (hη : 0 ≤ η) {σ : LatW} (hσ : σ.PosSemidef)
    (hcap : ∀ (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α B i j * σ).trace.re ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + η) :
    (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (cellGraph G v m) (leafCells n m j) S * σ).trace.re ≤
      4 * (((m + 1) * d : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ s' +
        (2 * (sleP k : ℝ) * (((m + 1) * d : ℕ) : ℝ) ^ 2) ^ s' * η) := by
  have hdc : 1 ≤ (m + 1) * d := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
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
      (Rqc.cylProj (cellQ (q := q) (r + 1) (r' + 1) α v m) T * σ).trace.re ≤
        (2 / ((8 * ((m + 1) * d) ^ 2 : ℕ) : ℝ)) ^ T.card +
          (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ T.card * η :=
    fun T => re_trace_cylProj_le_of_caps_gen (J := fun i : Fin (n / m) => cellSites v m i) hq
      (fun b c hbc => disjoint_cellSites v fun h => hbc (Fin.ext h)) (fun b => (card_cellSites hm hr v b.2).1)
      hlam hmP hα' hη hσ hcap T
  -- the operator inequality (Lemma 11)
  have hDom := leafBadProj_le_sum_cylProj (q := q) (r + 1) (r' + 1) α G hdeg v hm hr S s' hS hs' j
  have hdegc := cellGraph_degree_le hdeg v hm hr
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
    _ ≤ 2 * D * (D ^ ℓ * X0) :=
        mul_le_mul_of_nonneg_right hWcardR (mul_nonneg (pow_nonneg (by linarith) _) hX0nn)
    _ ≤ 4 * D * ((1 / 4 : ℝ) ^ s' + (2 * (sleP k : ℝ) * D ^ 2) ^ s' * η) := by
      rw [hX0, hlamR, hℓ]
      exact bw_arith hD1 (Nat.cast_nonneg _) hPrR hη hs'

/-- **The bad event, caps form.** Under `SleLarge`, for every state `σ` whose single-pair weights are capped at
accuracy `0 ≤ η ≤ sleEtaM`, the additive term of Theorem M is at most `tmin / 4`. -/
theorem re_trace_sleBadOp_le_tmin_of_caps (hq : 2 ≤ q) {d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hΔ : 0 < Δ)
    (hθ : 0 < θ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hdeg : MaxDegLe G d)
    (hL : SleLarge n q k d Δ θ) (v : Fin n ≃ Fin n) (hrk : r + r' + 2 ≤ k) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ sleEtaM n q k d Δ θ) {σ : LatW} (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hcap : ∀ (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α B i j * σ).trace.re ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + η) :
    (sleBadOp G v q k d Δ θ r r' α * σ).trace.re ≤ midTmin k θ / 4 := by
  obtain ⟨hr, hn2⟩ := sleLarge_cells hq hL
  have hn : 1 ≤ n := by omega
  have hm := two_le_sleM0 (k := k) (d := d) hq
  have hbud := bad_budget hq hk hn hd hΔ hθ hη
  have hC := sleCpath_pos (q := q) (k := k) hΔ.le
  have hbL := sleBL_pos (k := k) (d := d) hq
  have hc : 0 ≤ 2 * sleCpath q k Δ * sleBL q k d := mul_nonneg (mul_nonneg (by norm_num) hC.le) hbL.le
  have hdc : (1 : ℝ) ≤ (sleDc q k d : ℝ) := by exact_mod_cast one_le_sleDc (q := q) (k := k) hd
  have hX0 : 0 ≤ (1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
      (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hη0)
  rcases Nat.eq_zero_or_pos (sleSp n q k d Δ θ) with h0 | hpos
  · have hb := re_trace_sleBadOp_le_bmax (k := k) (d := d) (θ := θ) hq hΔ.le G v hσ
    simp only [h0, pow_zero, one_mul] at hbud
    have hP : 0 ≤ sleCpath q k Δ * sleBL q k d * (n : ℝ) :=
      mul_nonneg (mul_nonneg hC.le hbL.le) (Nat.cast_nonneg n)
    have h2 : 1 ≤ (sleDc q k d : ℝ) * (1 + η) := one_le_mul_of_one_le_of_one_le hdc (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hP
    have h4 : 2 * sleCpath q k Δ * sleBL q k d * n ≤ sleBn n q k d Δ * (1 + η) := by
      unfold sleBn
      linarith
    linarith
  · rw [re_trace_sleBadOp_mul]
    have hj : ∀ j ∈ Finset.range (n - 1),
        (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v (sleM0 q k d)) (cellGraph G v (sleM0 q k d))
          (leafCells n (sleM0 q k d) j) (sleSstar n q k d Δ θ) * σ).trace.re ≤
          4 * (sleDc q k d : ℝ) * ((1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
            (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η) :=
      fun j _ => re_trace_leafBadProj_le_of_caps (by omega) v hm hr hd hdeg
        (walk_cell_le_pow_sleM0 (k := k) (d := d) hq) (two_mul_le_pow_sleM0 (k := k) (d := d) hq) hrk
        (sleSstar n q k d Δ θ) (sleSp n q k d Δ θ) le_rfl (by omega) j hη0 hσ.1 hcap
    have hsum := Finset.sum_le_sum hj
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hn' : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hY0 : 0 ≤ 4 * (sleDc q k d : ℝ) * ((1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
        (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η) :=
      mul_nonneg (by positivity) hX0
    have key := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hn' hY0)) hc
    have e : 2 * sleCpath q k Δ * sleBL q k d * ((n : ℝ) * (4 * (sleDc q k d : ℝ) *
        ((1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
          (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η))) =
        sleBn n q k d Δ * ((1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
          (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η) := by
      unfold sleBn
      ring
    linarith

/-- **The bad weight on the averaged trajectory (M6).** Under `SleLarge`, after `a` random gates from `w` with
`(1,1)` error at most `0 ≤ η ≤ sleEtaM` and `s` further gates, the additive term of Theorem M on `Φ_w^{a+s} ρ₀` is at
most `tmin / 4` for every state `ρ₀` supported on `Q = 1 − pairProj`. -/
theorem re_trace_sleBadOp_annChanW_le (hq : 2 ≤ q) {d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hΔ : 0 < Δ)
    (hθ : 0 < θ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hdeg : MaxDegLe G d)
    (hL : SleLarge n q k d Δ θ) (v : Fin n ≃ Fin n) (hrk : r + r' + 2 ≤ k) {w : Edge n → ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {a : ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ sleEtaM n q k d Δ θ) (hW : ParErrLe (iidLawW n q w a) 1 1 η) (s : ℕ) {ρ₀ : LatW}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) :
    (sleBadOp G v q k d Δ θ r r' α * annChanW (r + 1) (r' + 1) α w (a + s) ρ₀).trace.re ≤
      midTmin k θ / 4 :=
  re_trace_sleBadOp_le_tmin_of_caps hq hk hd hΔ hθ hdeg hL v hrk hη0 hη
    (mem_stateSet_annChanW (r + 1) (r' + 1) α w hw0 hw1 (a + s) hρ₀)
    (latPair_annChanW_cap hq hw1 (parErrLe11_iidLawW_add (b := s) hw0 hw1 hW) hρ₀ hQ)

/-- `mixId δ ρ = (1 − δ) ρ + δ · mixId 1 ρ` (the maximally mixed state is `mixId 1 ρ`). -/
private theorem bww_mixId_eq (δ : ℝ) (ρ : LatW) :
    Rqc.mixId δ ρ = (1 - δ) • ρ + δ • Rqc.mixId 1 ρ := by
  unfold Rqc.mixId
  rw [sub_self, zero_smul, zero_add, smul_smul, ← div_eq_mul_one_div]

/-- **The bad weight for the mixture with the maximally mixed state.** As `re_trace_sleBadOp_annChanW_le`, for the
input `mixId δ ρ₀`, `0 ≤ δ ≤ 1`: `tr(Bad Φ_w^{a+s} (mixId δ ρ₀)) ≤ tmin / 4 + δ b_max`. -/
theorem re_trace_sleBadOp_annChanW_mixId_le (hq : 2 ≤ q) {d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hΔ : 0 < Δ)
    (hθ : 0 < θ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hdeg : MaxDegLe G d)
    (hL : SleLarge n q k d Δ θ) (v : Fin n ≃ Fin n) (hrk : r + r' + 2 ≤ k) {w : Edge n → ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {a : ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ sleEtaM n q k d Δ θ) (hW : ParErrLe (iidLawW n q w a) 1 1 η) (s : ℕ) {ρ₀ : LatW}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (sleBadOp G v q k d Δ θ r r' α * annChanW (r + 1) (r' + 1) α w (a + s) (Rqc.mixId δ ρ₀)).trace.re ≤
      midTmin k θ / 4 + δ * (2 * sleCpath q k Δ * sleBL q k d * n) := by
  have hY : Rqc.mixId 1 ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
    Rqc.mixId_mem_stateSet hρ₀ one_pos le_rfl
  have h1 := re_trace_sleBadOp_annChanW_le hq hk hd hΔ hθ hdeg hL v hrk hw0 hw1 hη0 hη hW s hρ₀ hQ
  have h2 := re_trace_sleBadOp_le_bmax (k := k) (d := d) (θ := θ) hq hΔ.le G v
    (mem_stateSet_annChanW (r + 1) (r' + 1) α w hw0 hw1 (a + s) hY)
  have ht := (midTmin_pos (k := k) hθ).le
  rw [bww_mixId_eq, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have h3 : (1 - δ) * (sleBadOp G v q k d Δ θ r r' α * annChanW (r + 1) (r' + 1) α w (a + s) ρ₀).trace.re ≤
      midTmin k θ / 4 :=
    (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (by nlinarith only [ht, hδ0])
  have h4 := mul_le_mul_of_nonneg_left h2 hδ0
  linarith

end Lattice

end StrongKDesign

end
