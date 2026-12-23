import Architectures.Sweeps.DiamPathProof

/-!
# The `D^α n^{1−α}` bound: proof of `PathPowerK2`

The weights and paths of `DiamPathWeight.lean` are put into the supermartingale of `DiamPathProof.lean`: every pair of
sites gets a shortest walk between them.

## Main results

* `pair_gate`: the one-path inequality at a gate on an edge of `G`.
* `good_paths`: the chosen paths and weights satisfy `Good`.
* `pathPowerK2 : PathPowerK2`.
-/

open Finset

noncomputable section

namespace StrongKDesign.Diam

open StrongDesign StrongDesign.Coins

variable {n q Δ : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- A shortest walk between the two sites of a pair. -/
def pwalk (hG : G.Connected) (p : Fin n × Fin n) : G.Walk p.1 p.2 :=
  Classical.choose (hG.exists_walk_length_eq_dist p.1 p.2)

omit [DecidableRel G.Adj] in
theorem pwalk_length (hG : G.Connected) (p : Fin n × Fin n) : (pwalk hG p).length = G.dist p.1 p.2 :=
  Classical.choose_spec (hG.exists_walk_length_eq_dist p.1 p.2)

/-- The weight of a site. -/
def vw (G : SimpleGraph (Fin n)) (q : ℕ) (L : List (Fin n)) (v : Fin n) : ℝ :=
  Real.log (1 + zseq ((q : ℝ) ^ 2) (level G L v))

/-- The data of the exponent. -/
def pathPar (hG : G.Connected) (q Δ : ℕ) (φ : ℝ) : Par n where
  D := G.diam
  α := pathAlpha q Δ
  φ := φ
  W p V := ∑ v ∈ V, vw G q (pwalk hG p).support v
  inc p e := decide (e.1.1 ∈ (pwalk hG p).support ∨ e.1.2 ∈ (pwalk hG p).support)

theorem four_le_q2 (hq : 2 ≤ q) : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

omit [DecidableRel G.Adj] in
/-- **The one-path inequality.** -/
theorem pair_gate (hG : G.Connected) (hq : 2 ≤ q) (φ : ℝ) (p : Fin n × Fin n) {V : Finset (Fin n)} {e : Edge n}
    (he : G.Adj e.1.1 e.1.2) (hc : IsConflict V e) :
    let P := pathPar hG q Δ φ
    coefP q * Real.exp (Real.log (5 / 4) * (if P.inc p e then 1 else 0) - (P.W p (step V e true) - P.W p V)) +
      (1 - coefP q) * Real.exp (Real.log (5 / 4) * (if P.inc p e then 1 else 0) - (P.W p (step V e false) - P.W p V))
      ≤ 1 := by
  intro P
  have hQ := four_le_q2 hq
  obtain ⟨y, x, hs, hy, hx⟩ := conflict_split hc
  obtain ⟨ht, hf⟩ := card_insert_of_conflict hs hy hx
  have hadj : G.Adj y x := by
    have h' : (e.1.1 = y ∧ e.1.2 = x) ∨ (e.1.1 = x ∧ e.1.2 = y) := Sym2.eq_iff.1 hs
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2] at he
    · rw [h1, h2] at he; exact he.symm
  set L := (pwalk hG p).support with hL
  have hLne : L ≠ [] := SimpleGraph.Walk.support_ne_nil _
  have hWt : P.W p (step V e true) - P.W p V = vw G q L x := by
    show (∑ v ∈ step V e true, vw G q L v) - ∑ v ∈ V, vw G q L v = _
    rw [ht, sum_insert hx, add_sub_cancel_right]
  have hWf : P.W p (step V e false) - P.W p V = -vw G q L y := by
    show (∑ v ∈ step V e false, vw G q L v) - ∑ v ∈ V, vw G q L v = _
    rw [hf, ← sum_erase_add V _ hy]; ring
  have hz : ∀ j, 0 < 1 + zseq ((q : ℝ) ^ 2) j := fun j => by linarith [(zseq_bounds hQ j).1]
  have ex : Real.exp (-vw G q L x) = (1 + zseq ((q : ℝ) ^ 2) (level G L x))⁻¹ := by
    rw [Real.exp_neg, vw, Real.exp_log (hz _)]
  have ey : Real.exp (vw G q L y) = 1 + zseq ((q : ℝ) ^ 2) (level G L y) := by
    rw [vw, Real.exp_log (hz _)]
  have hp : coefP q = (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := rfl
  set c := Real.log (5 / 4) * (if P.inc p e then 1 else 0) with hcdef
  have e1 : c - (P.W p (step V e true) - P.W p V) = c + -vw G q L x := by rw [hWt]; ring
  have e2 : c - (P.W p (step V e false) - P.W p V) = c + vw G q L y := by rw [hWf]; ring
  rw [e1, e2, Real.exp_add, Real.exp_add, ex, ey, hp]
  set Q : ℝ := (q : ℝ) ^ 2 with hQdef
  have hQ1 : (0 : ℝ) < Q + 1 := by linarith
  have h1p : 1 - Q / (Q + 1) = 1 / (Q + 1) := by field_simp; ring
  rw [h1p]
  by_cases hi : e.1.1 ∈ L ∨ e.1.2 ∈ L
  · have hci : c = Real.log (5 / 4) := by
      have : P.inc p e = true := decide_eq_true hi
      rw [hcdef, this]; simp
    have hlev : level G L x = 0 ∧ level G L y = 0 := by
      have h' : (e.1.1 = y ∧ e.1.2 = x) ∨ (e.1.1 = x ∧ e.1.2 = y) := Sym2.eq_iff.1 hs
      have : y ∈ L ∨ x ∈ L := by
        rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hi
        exacts [hi, hi.symm]
      rcases this with h | h
      · exact (level_of_adj_mem h hadj).symm
      · exact level_of_adj_mem h hadj.symm
    rw [hci, hlev.1, hlev.2, Real.exp_log (by norm_num), show zseq Q 0 = 1 from rfl]
    have e3 : Q / (Q + 1) * (5 / 4 * (1 + 1)⁻¹) + 1 / (Q + 1) * (5 / 4 * (1 + 1)) =
        (5 * Q + 20) / (8 * (Q + 1)) := by field_simp; ring
    rw [e3, div_le_one (by linarith)]
    linarith
  · have hci : c = 0 := by
      have : P.inc p e = false := decide_eq_false hi
      rw [hcdef, this]; simp
    rw [hci, Real.exp_zero, one_mul, one_mul]
    have hz0 := zseq_bounds hQ (level G L y)
    have hmono : zseq Q (level G L y + 1) ≤ zseq Q (level G L x) :=
      zseq_anti hQ (level_adj hG hLne hadj)
    have h1 := (zseq_bounds hQ (level G L y + 1)).1
    have h2 : (1 + zseq Q (level G L x))⁻¹ ≤ (1 + zseq Q (level G L y + 1))⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    have h3 : 0 < Q - zseq Q (level G L y) := by linarith [hz0.2]
    have h4 : 1 + zseq Q (level G L y + 1) = Q / (Q - zseq Q (level G L y)) := by
      show 1 + zseq Q (level G L y) / (Q - zseq Q (level G L y)) = _
      field_simp
      ring
    rw [h4, inv_div] at h2
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Q / (Q + 1) from div_nonneg (by linarith) hQ1.le)
    have hQ0 : Q ≠ 0 := by linarith
    have e3 : Q / (Q + 1) * ((Q - zseq Q (level G L y)) / Q) + 1 / (Q + 1) * (1 + zseq Q (level G L y)) = 1 := by
      field_simp
      ring
    linarith

omit [DecidableRel G.Adj] in
/-- Along a walk whose steps do not change the value, the two ends agree. -/
theorem walk_mem_iff {U : Finset (Fin n)} {u v : Fin n} (w : G.Walk u v)
    (h : ∀ a b, G.Adj a b → a ∈ w.support → b ∈ w.support → (a ∈ U ↔ b ∈ U)) : u ∈ U ↔ v ∈ U := by
  induction w with
  | nil => rfl
  | cons hadj w ih =>
    refine (h _ _ hadj (by simp) (by simp)).trans (ih fun a b hab ha hb => h a b hab ?_ ?_)
    exacts [by simp [ha], by simp [hb]]

theorem good_paths (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) (hq : 2 ≤ q) (hΔ : q ^ 2 + 1 < Δ)
    (hD : 1 ≤ G.diam) (φ : ℝ) :
    Good G (pathPar hG q Δ φ) (wK ((q : ℝ) ^ 2) Δ) (fun p => (pwalk hG p).support.toFinset) := by
  have hQ := four_le_q2 hq
  have hQΔ : (q : ℝ) ^ 2 < (Δ : ℝ) - 1 := by
    have : ((q ^ 2 + 1 : ℕ) : ℝ) < Δ := by exact_mod_cast hΔ
    push_cast at this
    linarith
  refine ⟨fun p e h => ?_, fun p _ U hU1 hU2 B hB h => ?_, fun p U U' T m hm hsame hT => ?_⟩
  · simp only [List.mem_toFinset] at h
    exact decide_eq_true h
  · refine hU2 ((walk_mem_iff (pwalk hG p) fun a b hab ha hb => ?_).1 hU1)
    obtain ⟨e, he, hes⟩ := hB a b hab
    have h' : (e.1.1 = a ∧ e.1.2 = b) ∨ (e.1.1 = b ∧ e.1.2 = a) := Sym2.eq_iff.1 hes
    have key := h e he
    simp only [List.mem_toFinset] at key
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at key
    exacts [key ha hb, (key hb ha).symm]
  · set L := (pwalk hG p).support with hL
    have hLne : L ≠ [] := SimpleGraph.Walk.support_ne_nil _
    have hlen : L.length ≤ G.diam + 1 := by
      have : Nonempty (Fin n) := ⟨p.1⟩
      rw [hL, SimpleGraph.Walk.length_support, pwalk_length]
      exact Nat.succ_le_succ (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hG))
    have h0 : ∀ v, 0 ≤ vw G q L v ∧ vw G q L v ≤ zseq ((q : ℝ) ^ 2) (level G L v) := fun v => by
      have hz := (zseq_bounds hQ (level G L v)).1
      refine ⟨Real.log_nonneg (by linarith), ?_⟩
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + zseq ((q : ℝ) ^ 2) (level G L v) by linarith)
      unfold vw; linarith
    have hdiff : |(∑ v ∈ U', vw G q L v) - ∑ v ∈ U, vw G q L v| ≤ ∑ v ∈ T, vw G q L v := by
      have e : (∑ v ∈ U', vw G q L v) - ∑ v ∈ U, vw G q L v =
          ∑ v ∈ T, ((if v ∈ U' then vw G q L v else 0) - (if v ∈ U then vw G q L v else 0)) := by
        have h1 : ∀ A : Finset (Fin n), ∑ v ∈ A, vw G q L v = ∑ v, if v ∈ A then vw G q L v else 0 := fun A => by
          rw [sum_ite_mem, univ_inter]
        rw [h1, h1, ← sum_sub_distrib]
        refine (sum_subset (subset_univ T) fun v _ hv => ?_).symm
        simp only [hsame v hv, sub_self]
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
      have := (h0 v).1
      rw [abs_le]
      constructor <;> split_ifs <;> linarith
    refine hdiff.trans ((sum_le_sum fun v _ => (h0 v).2).trans ?_)
    exact sum_zseq_le hG hdeg hQ hQΔ hLne hD hlen T hm hT

/-- The constant of `pathPowerK2`: the mixing weight. -/
def pathPhi (q Δ : ℕ) : ℝ := (100 * (3 * Real.log (5 / 4) / 2 + 3 * wK ((q : ℝ) ^ 2) Δ) + 1)⁻¹

/-- The rate per sweep. -/
def pathRate (q Δ : ℕ) : ℝ := pathPhi q Δ * Real.log (5 / 4) / 4

/-- The coefficient of `D^α n^{1−α}` in the exponent. -/
def pathLoss (q Δ : ℕ) : ℝ :=
  pathPhi q Δ * (Real.log (5 / 4) / 2 + 3 * wK ((q : ℝ) ^ 2) Δ) + 1 / (5 * (1 - pathAlpha q Δ))

/-- The constant of `pathPowerK2`. -/
def pathC (q Δ : ℕ) : ℝ := (pathLoss q Δ + 1) / pathRate q Δ + 18

section Constants

variable (hq : 2 ≤ q) (hΔ : q ^ 2 + 1 < Δ)
include hq hΔ

theorem alpha_bounds : 0 < pathAlpha q Δ ∧ pathAlpha q Δ < 1 := by
  have hQ := four_le_q2 hq
  have hQΔ : (q : ℝ) ^ 2 < (Δ : ℝ) - 1 := by
    have : ((q ^ 2 + 1 : ℕ) : ℝ) < Δ := by exact_mod_cast hΔ
    push_cast at this
    linarith
  have h1 : 0 < Real.log ((q : ℝ) ^ 2) := Real.log_pos (by linarith)
  have h2 : Real.log ((q : ℝ) ^ 2) < Real.log ((Δ : ℝ) - 1) := Real.log_lt_log (by linarith) hQΔ
  exact ⟨div_pos h1 (h1.trans h2), (div_lt_one (h1.trans h2)).2 h2⟩

theorem wK_q_nonneg : 0 ≤ wK ((q : ℝ) ^ 2) Δ := by
  refine wK_nonneg (four_le_q2 hq) ?_
  have : ((q ^ 2 + 1 : ℕ) : ℝ) < Δ := by exact_mod_cast hΔ
  push_cast at this
  linarith

theorem phi_bounds : 0 < pathPhi q Δ ∧ pathPhi q Δ ≤ 1 ∧
    pathPhi q Δ * (100 * (3 * Real.log (5 / 4) / 2 + 3 * wK ((q : ℝ) ^ 2) Δ) + 1) = 1 := by
  have hK := wK_q_nonneg hq hΔ
  have hc : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have h : 1 ≤ 100 * (3 * Real.log (5 / 4) / 2 + 3 * wK ((q : ℝ) ^ 2) Δ) + 1 := by linarith
  exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ h, inv_mul_cancel₀ (by linarith)⟩

theorem rate_pos : 0 < pathRate q Δ :=
  div_pos (mul_pos (phi_bounds hq hΔ).1 (Real.log_pos (by norm_num))) (by norm_num)

theorem loss_nonneg : 0 ≤ pathLoss q Δ := by
  have hc : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have h1 := (alpha_bounds hq hΔ).2
  exact add_nonneg (mul_nonneg (phi_bounds hq hΔ).1.le (by linarith [wK_q_nonneg hq hΔ]))
    (div_nonneg one_pos.le (by linarith))

theorem pathC_ge : 18 ≤ pathC q Δ :=
  le_add_of_nonneg_left (div_nonneg (by linarith [loss_nonneg hq hΔ]) (rate_pos hq hΔ).le)

end Constants

/-- Consensus fails with probability at most `ε / n` after `pathC (D^α n^{1−α} + log (n / ε))` sweeps. -/
theorem path_alpha_le (hq : 2 ≤ q) (hΔ : q ^ 2 + 1 < Δ) (hn : 2 ≤ n) (hG : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hD : 1 ≤ G.diam) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {R : ℕ}
    (hR : pathC q Δ * (sizeM n G.diam (pathAlpha q Δ) + Real.log ((n : ℝ) / ε)) ≤ R) {B : List (Edge n)}
    (hB : Grid.HW B R (CoversG G)) (hadj : ∀ e ∈ B, G.Adj e.1.1 e.1.2) (y : Fin n) :
    ex q B {y} notAbs ≤ ε / n := by
  obtain ⟨hα0, hα1⟩ := alpha_bounds hq hΔ
  obtain ⟨hφ0, hφ1, hφ⟩ := phi_bounds hq hΔ
  have hK := wK_q_nonneg hq hΔ
  have hc : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  set P : Par n := pathPar hG q Δ (pathPhi q Δ) with hP
  set M := sizeM n G.diam (pathAlpha q Δ) with hMdef
  set L := Real.log ((n : ℝ) / ε) with hL
  have hM : 1 ≤ M := one_le_sizeM hD hα0 hα1 (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ L := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]; linarith
  have hmain := ex_le_of_paths (q := q) P (fun e => G.Adj e.1.1 e.1.2)
    (fun st e he => gate_le_one P hα0 hα1 hφ0.le hφ1 hq st e
      fun p _ hcf => pair_gate (Δ := Δ) hG hq (pathPhi q Δ) p he hcf)
    B (fresh {y}) (pathRate q Δ * R - pathLoss q Δ * M) hadj (fun ω hω => by
      have h := path_lower hG (good_paths hG hdeg hq hΔ hD (pathPhi q Δ)) hK hD hα0 hα1 hφ0.le hφ
        B.length B R {y} ω rfl hB hω
      refine le_trans ?_ h
      have hF : Ffun n G.diam (pathAlpha q Δ) n ≤ 2 / (1 - pathAlpha q Δ) * M := Ffun_le hα0 hα1
      have hF1 := Ffun_nonneg (n := n) (D := G.diam) (α := pathAlpha q Δ) ({y} : Finset (Fin n)).card
      have hFn := Ffun_nonneg (n := n) (D := G.diam) (α := pathAlpha q Δ) n
      change pathRate q Δ * R - pathLoss q Δ * M ≤
        pathPhi q Δ * Real.log (5 / 4) / 4 * R -
          pathPhi q Δ * (Real.log (5 / 4) / 2 + 3 * wK ((q : ℝ) ^ 2) Δ * M) -
          (1 - pathPhi q Δ) * (1 / 10) * (Ffun n G.diam (pathAlpha q Δ) n -
            Ffun n G.diam (pathAlpha q Δ) ({y} : Finset (Fin n)).card)
      have h1 : (1 - pathPhi q Δ) * (1 / 10) * (Ffun n G.diam (pathAlpha q Δ) n -
            Ffun n G.diam (pathAlpha q Δ) ({y} : Finset (Fin n)).card) ≤
          1 / 10 * (2 / (1 - pathAlpha q Δ) * M) := by
        have h2 : (1 - pathPhi q Δ) * (1 / 10) ≤ 1 / 10 := by linarith
        refine (mul_le_mul_of_nonneg_left (show _ ≤ Ffun n G.diam (pathAlpha q Δ) n by linarith)
          (mul_nonneg (by linarith) (by norm_num))).trans ?_
        exact (mul_le_mul_of_nonneg_right h2 hFn).trans (mul_le_mul_of_nonneg_left hF (by norm_num))
      have h3 : pathPhi q Δ * (Real.log (5 / 4) / 2 + 3 * wK ((q : ℝ) ^ 2) Δ * M) ≤
          pathPhi q Δ * (Real.log (5 / 4) / 2 + 3 * wK ((q : ℝ) ^ 2) Δ) * M := by
        rw [mul_assoc (pathPhi q Δ)]
        refine mul_le_mul_of_nonneg_left ?_ hφ0.le
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ Real.log (5 / 4) / 2 by linarith)
        linarith
      have e1 : 1 / 10 * (2 / (1 - pathAlpha q Δ) * M) = 1 / (5 * (1 - pathAlpha q Δ)) * M := by
        have : 1 - pathAlpha q Δ ≠ 0 := by linarith
        field_simp
        ring
      unfold pathLoss pathRate
      rw [add_mul]
      linarith)
  refine (show ex q B {y} notAbs ≤ _ from hmain).trans ?_
  have hεn : ε / n = Real.exp (-L) := by
    rw [Real.exp_neg, hL, Real.exp_log (by positivity), inv_div]
  rw [hεn, Real.exp_le_exp, neg_le_neg_iff]
  have ha := rate_pos hq hΔ
  have hb := loss_nonneg hq hΔ
  have h1 : (pathLoss q Δ + 1) / pathRate q Δ * (M + L) ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hR
    exact le_add_of_nonneg_right (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ ha] at h1
  have h2 := mul_nonneg hb hL0
  linarith

/-- `R` blocks in a class give `R` windows. -/
theorem hw_flatten {α : Type*} {Pw Q : List α → Prop} (h : ∀ B, Pw B → Q B) (R : ℕ) (Bw : Fin R → List α)
    (hB : ∀ k, Pw (Bw k)) : Grid.HW (List.ofFn Bw).flatten R Q := by
  induction R with
  | zero => exact ⟨fun _ => (List.ofFn Bw).flatten, Fin.elim0, fun k => k.elim0, by simp⟩
  | succ R ih =>
    refine Grid.HW_succ.2 ⟨[], Bw 0, (List.ofFn fun i => Bw i.succ).flatten, ?_, h _ (hB 0),
      ih _ fun k => hB k.succ⟩
    rw [List.ofFn_succ, List.flatten_cons, List.nil_append]

end StrongKDesign.Diam

namespace StrongKDesign

open StrongDesign StrongDesign.Coins Diam

/-- **Strong `2`-designs from `O (D^α n^{1−α} + log (n / ε))` sweeps above the degree threshold.** -/
theorem pathPowerK2 : PathPowerK2 := by
  intro q Δ hq hΔ
  have hC := pathC_ge hq hΔ
  refine ⟨pathC q Δ, by linarith, ?_⟩
  intro n G _ hn hG hdeg ε hε hε1 R M S hS hR
  have : NeZero q := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 1 ≤ G.diam :=
    Nat.one_le_iff_ne_zero.2 (SimpleGraph.diam_ne_zero_of_ediam_ne_top
      (SimpleGraph.connected_iff_ediam_ne_top.1 hG))
  obtain ⟨hα0, hα1⟩ := alpha_bounds hq hΔ
  have hMs : 1 ≤ sizeM n G.diam (pathAlpha q Δ) := one_le_sizeM hD hα0 hα1 (by omega)
  have hR' : pathC q Δ * (sizeM n G.diam (pathAlpha q Δ) + Real.log ((n : ℝ) / ε)) ≤ R := hR
  have hlpos : 0 < Real.log ((n : ℝ) / ε) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hε]; linarith
  have hR1 : 1 ≤ R := by
    have : (0 : ℝ) < R := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hR'
    exact_mod_cast this
  obtain ⟨Bw, hBw, hlist⟩ := hS
  have hW0 : Grid.HW (List.ofFn S) R (CoversG G) := by
    rw [hlist]; exact hw_flatten (fun _ h => h.1) R Bw hBw
  have hadj : ∀ e ∈ List.ofFn S, G.Adj e.1.1 e.1.2 := by
    intro e he
    rw [hlist, List.mem_flatten] at he
    obtain ⟨l, hl, hel⟩ := he
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hl
    exact (hBw k).2 e hel
  have hW : HasWindows S R (CoversG G) := hW0
  have hwin : ∀ B, CoversG G B → IsWindow B := fun B hB => by
    refine hG.mono fun x y hxy => ?_
    unfold gateGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    obtain ⟨e, he, hes⟩ := hB x y hxy
    exact ⟨⟨e, he, hes.symm⟩, hxy.ne⟩
  have hcov : ∀ B, CoversG G B → CoversG G B.reverse := fun B hB x y h => by
    obtain ⟨e, he, hs⟩ := hB x y h
    exact ⟨e, List.mem_reverse.2 he, hs⟩
  have hWr : HasWindows (rev S) R (CoversG G) := hasWindows_rev_of hcov hW
  have htau : ∀ S' : Fin M → Edge n, HasWindows S' R (CoversG G) → (∀ e ∈ List.ofFn S', G.Adj e.1.1 e.1.2) →
      tau (q := q) S' ≤ ε := by
    intro S' hS' hadj'
    refine tau_le_of_alphaAt hq hn S' (Grid.everyTouched_of hn S' hR1 (hasWindows_mono hwin hS')) ε fun y => ?_
    rw [Coins.alphaAt_eq_alphaFrom, alphaFrom_eq_ex]
    exact path_alpha_le hq hΔ hn hG hdeg hD hε hε1 hR' hS' hadj' y
  have hcount : sameTypeCount n q ε ≤ R := by
    refine (sameTypeCount_le n q ε (by omega) hq hε hε1).trans (le_trans ?_ hR')
    have e1 : Real.log ((n : ℝ) / ε) = Real.log n + Real.log (1 / ε) := by
      rw [← Real.log_mul (by linarith : (n : ℝ) ≠ 0) (one_div_pos.2 hε).ne', mul_one_div]
    rw [← e1]
    exact mul_le_mul hC (le_add_of_nonneg_left (by linarith)) hlpos.le (by linarith)
  have hadjr : ∀ e ∈ List.ofFn (rev S), G.Adj e.1.1 e.1.2 := by
    intro e he
    have h : List.ofFn (rev S) = (List.ofFn S).reverse := Grid.ofFn_rev S
    rw [h, List.mem_reverse] at he
    exact hadj e he
  have hmeas : MeasErrLe (q := q) S ε := by
    refine measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => ?_
    by_cases hfw : Q₁.forward = Q₂.forward
    · exact sameTypeWindows n q M R S ε hn hq hε hε1 (hasWindows_mono hwin hW) hcount Q₁ Q₂ hfw α x
    · exact mixed_le hq S (Grid.everyTouched_of hn S hR1 (hasWindows_mono hwin hW)) ε (htau S hW hadj)
        (htau (rev S) hWr hadjr) Q₁ Q₂ hfw α x
  exact ⟨sErrLe_two_of_measErrLe hmeas, mErrLe_of_measErrLe hmeas⟩

end StrongKDesign

end
