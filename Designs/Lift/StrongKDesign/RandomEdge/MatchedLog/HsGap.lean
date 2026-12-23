import RqcLean.Entropy.BlockFactor
import StrongKDesign.BlockMiddle.TreeGap
import StrongKDesign.Middle.PathGapSanity
import StrongKDesign.RandomEdge.GraphPacking
import StrongKDesign.RandomEdge.Exp.Static
import StrongKDesign.Tools.BellDefect.DefectStep

/-!
# The Hilbert–Schmidt gap of random edges of a connected graph, and the relaxation of bounded-index states

`G` is a connected `c`-edge-connected graph with `E = reE G` edges, `Φ = Σ_e w_e E_e` the averaged one-gate channel of
a uniformly random edge (`avgGateCEw p p' α (reW G)`) in a sector `(p, p')`, `1 ≤ p + p' ≤ k`, and `haarCE` the global
twirl. `hsN X = re tr(Xᴴ X)` is the *squared* Hilbert–Schmidt norm.

## Main definitions

* `mlGap Δ E c = Δ² rcSigma c / (2 E)`: the gap of `Φ` in squared Hilbert–Schmidt norm, from `PathGapGe q k Δ`.

## Main results

* `mlGap_nonneg`, `mlGap_le_one`: `0 ≤ mlGap ≤ 1`.
* `mlGap_mul_hsF_haarCE_le`: `mlGap · hsF haarCE X ≤ Σ_e w_e hsF E_e X`, by averaging the tree comparison
  `treeGap_haarCE` over a packing of spanning trees of value `rcSigma c`.
* `hsN_annChanW_sub_haarCE_le`: `‖Φ^s X − E X‖₂² ≤ (1 − mlGap)^s ‖X‖₂²`.
* `Drel_annChanW_le_of_index`: for a state `ρ ≻ 0` with `E ρ = τ ≻ 0` and `ρ ≤ R τ`, `R ≥ 1`,
  `D(Φ^s ρ‖τ) ≤ (1 − mlGap)^s · 2 R log R`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ : ℝ}

/-- The gap of the averaged one-gate channel of a uniformly random edge, in squared Hilbert–Schmidt norm:
`Δ² rcSigma c / (2 E)` for a `c`-edge-connected graph with `E` edges and path gap at least `Δ`. -/
def mlGap (Δ : ℝ) (E c : ℕ) : ℝ := Δ ^ 2 * rcSigma c / (2 * E)

theorem mlGap_nonneg (Δ : ℝ) (E c : ℕ) : 0 ≤ mlGap Δ E c :=
  div_nonneg (mul_nonneg (sq_nonneg _) (rcSigma_pos c).le) (by positivity)

theorem mlGap_pos (hΔ : 0 < Δ) {E : ℕ} (hE : 0 < E) (c : ℕ) : 0 < mlGap Δ E c :=
  div_pos (mul_pos (pow_pos hΔ 2) (rcSigma_pos c)) (by positivity)

theorem mlGap_le_one (hq : 2 ≤ q) (hk : 1 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ} (hconn : G.Connected) (hc : G.IsEdgeConnected c) :
    mlGap Δ (reE G) c ≤ 1 := by
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  have hΔ1 : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ.le (hgap.le_one hq hk)
  have hσ : rcSigma c ≤ (reE G : ℝ) := by
    have h1 := rcSigma_le_card_bd hconn hc ({⟨0, by omega⟩} : Finset (Fin n)) (by simp) (by simp; omega)
    have h2 : ((SetChain.bd G {(⟨0, by omega⟩ : Fin n)}).card : ℝ) ≤ (reE G : ℝ) := by
      rw [reE_eq_card_edgeFinset]
      exact_mod_cast SetChain.card_bd_le G _
    exact h1.trans h2
  have h := mul_le_mul hΔ1 hσ (rcSigma_pos c).le one_pos.le
  rw [mlGap, div_le_one (by positivity)]
  linarith

/-- Convexity of the squared Hilbert–Schmidt norm: `‖Σ w_i X_i‖² ≤ Σ w_i ‖X_i‖²` for a probability vector `w`. -/
theorem hsN_sum_smul_le {ι κ : Type*} [Fintype ι] [Fintype κ] {w : κ → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (X : κ → Matrix ι ι ℂ) :
    hsN (∑ i, ((w i : ℝ) : ℂ) • X i) ≤ ∑ i, w i * hsN (X i) := by
  set Y := ∑ i, ((w i : ℝ) : ℂ) • X i with hY
  have h2 : ∀ i, (Yᴴ * X i).trace.re ≤ (hsN Y + hsN (X i)) / 2 := fun i => by
    have h := hsN_nonneg (Y + -X i)
    rw [hsN_add, hsN_neg, Matrix.mul_neg, trace_neg, Complex.neg_re] at h
    linarith
  have h1 : hsN Y = ∑ i, w i * (Yᴴ * X i).trace.re := by
    conv_lhs => rw [hsN]
    nth_rewrite 2 [hY]
    simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, Complex.re_sum, smul_eq_mul,
      Complex.re_ofReal_mul]
  have h3 : hsN Y ≤ ∑ i, w i * ((hsN Y + hsN (X i)) / 2) :=
    h1.le.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (hw0 i))
  have h4 : ∑ i, w i * ((hsN Y + hsN (X i)) / 2) = hsN Y / 2 + (∑ i, w i * hsN (X i)) / 2 := by
    calc _ = ∑ i, (w i * (hsN Y / 2) + w i * hsN (X i) / 2) := Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.sum_div]
  linarith

section Gap

variable {p p' : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ}

/-- **The gap of one random gate**: `mlGap · hsF haarCE X ≤ Σ_e w_e hsF E_e X`. -/
theorem mlGap_mul_hsF_haarCE_le (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (h1 : 1 ≤ p + p') (hpk : p + p' ≤ k)
    (hn : 2 ≤ n) (hconn : G.Connected) (hc : G.IsEdgeConnected c) (α : Type*) [Fintype α] [DecidableEq α]
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    mlGap Δ (reE G) c * hsF (haarCE p p' α) X ≤ ∑ e, reW G e * hsF (gateCE p p' α e) X := by
  obtain ⟨m, π, Tr, hπ0, hπ1, hTr, hadj, hcount⟩ := graphPacking_rcSigma hn hconn hc
  have hσ := rcSigma_pos c
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  set D : Edge n → ℝ := fun e => hsF (gateCE p p' α e) X with hDdef
  have hD0 : ∀ e, 0 ≤ D e := fun e => hsF_nonneg (isCondExp_gateCE (q := q) p p' α e) X
  have hDs : ∀ e, D (edgeSwap e) = D e := fun e => by simp only [hDdef, gateCE_edgeSwap]
  set a : Edge n → ℝ := fun e => ∑ i, π i * ((Tr i).count e : ℝ) with hadef
  set x := Δ ^ 2 / 2 * hsF (haarCE p p' α) X with hxdef
  have hx : x ≤ ∑ e, a e * D e := by
    have h : ∀ i, x ≤ ∑ e, ((Tr i).count e : ℝ) * D e := fun i => by
      have h := treeGap_haarCE p p' α hΔ hgap h1 hpk hn (hTr i).1 X
      rw [← sum_getElem_eq_sum_count (Tr i) D]
      exact h
    calc x = ∑ i, π i * x := by rw [← Finset.sum_mul, hπ1, one_mul]
      _ ≤ ∑ i, π i * ∑ e, ((Tr i).count e : ℝ) * D e :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hπ0 i)
      _ = ∑ e, a e * D e := by
          simp only [hadef, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring
  let sw : Equiv.Perm (Edge n) := Function.Involutive.toPerm edgeSwap edgeSwap_edgeSwap
  have hsym : ∀ f : Edge n → ℝ, ∑ e, f (edgeSwap e) = ∑ e, f e := fun f => Equiv.sum_comp sw f
  have hsplit : 2 * ∑ e, a e * D e = ∑ e, (a e + a (edgeSwap e)) * D e := by
    rw [two_mul]
    nth_rewrite 2 [← hsym (fun e => a e * D e)]
    simp only [hDs, ← Finset.sum_add_distrib, add_mul]
  have hae : ∀ e, a e + a (edgeSwap e) ≤ 1 / rcSigma c * (2 * (reE G : ℝ) * reW G e) := fun e => by
    by_cases h : G.Adj e.1.1 e.1.2
    · have : 2 * (reE G : ℝ) * reW G e = 1 := by
        simp only [reW, h, ite_true]; field_simp
      rw [this, mul_one]
      refine le_trans (le_of_eq ?_) (hcount e)
      simp only [hadef, ← Finset.sum_add_distrib, Nat.cast_add, mul_add]
    · have h' : ¬ G.Adj (edgeSwap e).1.1 (edgeSwap e).1.2 := fun hh => h hh.symm
      have h0 : ∀ f : Edge n, ¬ G.Adj f.1.1 f.1.2 → a f = 0 := fun f hf => by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [List.count_eq_zero.mpr fun hm => hf (hadj i f hm)]
        simp
      rw [h0 e h, h0 _ h']
      simp [reW, h]
  have hsum : 2 * ∑ e, a e * D e ≤ 2 * ((reE G : ℝ) / rcSigma c * ∑ e, reW G e * D e) := by
    rw [hsplit, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    calc (a e + a (edgeSwap e)) * D e ≤ 1 / rcSigma c * (2 * (reE G : ℝ) * reW G e) * D e :=
          mul_le_mul_of_nonneg_right (hae e) (hD0 e)
      _ = 2 * ((reE G : ℝ) / rcSigma c * (reW G e * D e)) := by ring
  have hfin : x ≤ (reE G : ℝ) / rcSigma c * ∑ e, reW G e * D e := by linarith
  calc mlGap Δ (reE G) c * hsF (haarCE p p' α) X = rcSigma c / reE G * x := by
        rw [hxdef, mlGap]; field_simp
    _ ≤ rcSigma c / reE G * ((reE G : ℝ) / rcSigma c * ∑ e, reW G e * D e) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = ∑ e, reW G e * D e := by field_simp

/-- One random gate contracts the squared Hilbert–Schmidt norm on the kernel of the global twirl. -/
theorem hsN_avgGateCEw_le (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (h1 : 1 ≤ p + p') (hpk : p + p' ≤ k)
    (hn : 2 ≤ n) (hconn : G.Connected) (hc : G.IsEdgeConnected c) (α : Type*) [Fintype α] [DecidableEq α]
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : haarCE p p' α X = 0) :
    hsN (avgGateCEw p p' α (reW G) X) ≤ (1 - mlGap Δ (reE G) c) * hsN X := by
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have h2 := mlGap_mul_hsF_haarCE_le (q := q) hΔ hgap h1 hpk hn hconn hc α X
  have h3 : hsF (haarCE p p' α) X = hsN X := by rw [hsF_eq (isCondExp_haarCE p p' α), hX, sub_zero]
  rw [h3] at h2
  rw [avgGateCEw_apply]
  refine (hsN_sum_smul_le (reW_nonneg G) hw1 _).trans ?_
  have h4 : ∑ e, reW G e * hsN (gateCE p p' α e X) = hsN X - ∑ e, reW G e * hsF (gateCE p p' α e) X := by
    simp only [hsF_eq_sub (isCondExp_gateCE (q := q) p p' α _), mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hw1]
    ring
  rw [h4]
  linarith

/-- **The gap of `s` random gates**: `‖Φ^s X − E X‖₂² ≤ (1 − mlGap)^s ‖X‖₂²` (`hsN` is the squared norm). -/
theorem hsN_annChanW_sub_haarCE_le (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (h1 : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hn : 2 ≤ n) (hconn : G.Connected) (hc : G.IsEdgeConnected c)
    (α : Type*) [Fintype α] [DecidableEq α] (s : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (annChanW p p' α (reW G) s X - haarCE p p' α X) ≤ (1 - mlGap Δ (reE G) c) ^ s * hsN X := by
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hg : 0 ≤ 1 - mlGap Δ (reE G) c :=
    sub_nonneg.2 (mlGap_le_one hq (h1.trans hpk) hΔ hgap hn hconn hc)
  induction s with
  | zero => rw [annChanW_zero, pow_zero, one_mul]; exact hsN_sub_map_le hE X
  | succ s ih =>
    have h0 : haarCE p p' α (annChanW p p' α (reW G) s X - haarCE p p' α X) = 0 := by
      rw [map_sub, haarCE_annChanW p p' α _ hw1, hE.idem, sub_self]
    have hfix : avgGateCEw p p' α (reW G) (haarCE p p' α X) = haarCE p p' α X := by
      have h := annChanW_haarCE p p' α (reW G) hw1 1 X
      rwa [annChanW_succ, annChanW_zero] at h
    have h := hsN_avgGateCEw_le (q := q) hΔ hgap h1 hpk hn hconn hc α h0
    rw [map_sub, hfix, ← annChanW_succ] at h
    calc _ ≤ _ := h
      _ ≤ (1 - mlGap Δ (reE G) c) * ((1 - mlGap Δ (reE G) c) ^ s * hsN X) := mul_le_mul_of_nonneg_left ih hg
      _ = _ := by ring

/-- `Φ^s` is a bimodule map over the fixed points of the global twirl. -/
theorem annChanW_mul_mul_of_fixed (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ) (s : ℕ)
    {a b : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (ha : haarCE p p' α a = a) (hb : haarCE p p' α b = b)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChanW p p' α w s (a * X * b) = a * annChanW p p' α w s X * b := by
  induction s with
  | zero => simp only [annChanW_zero]
  | succ s ih =>
    rw [annChanW_succ, annChanW_succ, ih, avgGateCEw_apply, avgGateCEw_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [((isCondExp_gateCE (q := q) p p' α e).isBimodSA (gateCE_haarCE p p' α e)).bimod a b _ ha hb,
      Matrix.mul_smul, Matrix.smul_mul]

/-- **Relaxation of a state of bounded index.** If `ρ ≻ 0` has trace one, `E ρ = τ ≻ 0` and `ρ ≤ R τ` with `R ≥ 1`,
then `D(Φ^s ρ‖τ) ≤ (1 − mlGap)^s · 2 R log R`. -/
theorem Drel_annChanW_le_of_index (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (h1 : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hn : 2 ≤ n) (hconn : G.Connected) (hc : G.IsEdgeConnected c)
    (α : Type*) [Fintype α] [DecidableEq α] {τ ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hτ : τ.PosDef) (hE : haarCE p p' α ρ = τ) (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) {R : ℝ} (hR : 1 ≤ R)
    (hle : (R • τ - ρ).PosSemidef) (s : ℕ) :
    Rqc.Drel (annChanW p p' α (reW G) s ρ) τ ≤ (1 - mlGap Δ (reE G) c) ^ s * (2 * R * Real.log R) := by
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hEc := isCondExp_haarCE (n := n) (q := q) p p' α
  have hg : 0 ≤ (1 - mlGap Δ (reE G) c) ^ s :=
    pow_nonneg (sub_nonneg.2 (mlGap_le_one hq (h1.trans hpk) hΔ hgap hn hconn hc)) s
  have hfix : haarCE p p' α τ = τ := by rw [← hE, hEc.idem]
  have hτtr : τ.trace.re = 1 := by rw [← hE, hEc.trace, htr]
  have hΦfix : annChanW p p' α (reW G) s τ = τ := by
    have h := annChanW_haarCE p p' α (reW G) hw1 s ρ
    rwa [hE] at h
  have hσ := posDef_annChanW p p' α (reW G) (reW_nonneg G) hw1 s hρ
  have hσtr : (annChanW p p' α (reW G) s ρ).trace.re = τ.trace.re := by
    rw [trace_annChanW p p' α _ hw1, htr, hτtr]
  have hdiff : annChanW p p' α (reW G) s ρ - τ =
      annChanW p p' α (reW G) s (ρ - τ) - haarCE p p' α (ρ - τ) := by
    rw [map_sub, map_sub, hΦfix, hE, hfix, sub_self, sub_zero]
  have hbkm : Rqc.bkm τ (annChanW p p' α (reW G) s (ρ - τ) - haarCE p p' α (ρ - τ)) ≤
      (1 - mlGap Δ (reE G) c) ^ s * Rqc.bkm τ (ρ - τ) := by
    refine Rqc.bkm_map_le hτ (fun X => annChanW p p' α (reW G) s X - haarCE p p' α X) (fun f X => ?_)
      (fun X => hsN_annChanW_sub_haarCE_le hq hΔ hgap h1 hpk hn hconn hc α s X) (ρ - τ)
    have hf := hEc.cfc_mem_fixed hfix f
    rw [annChanW_mul_mul_of_fixed α (reW G) s hf hf X, hEc.map_mul_mul_of_fixed hf hf X, Matrix.mul_sub,
      Matrix.sub_mul]
  calc Rqc.Drel (annChanW p p' α (reW G) s ρ) τ ≤ Rqc.bkm τ (annChanW p p' α (reW G) s ρ - τ) :=
        Rqc.Drel_le_bkm hσ hτ hσtr
    _ ≤ (1 - mlGap Δ (reE G) c) ^ s * Rqc.bkm τ (ρ - τ) := by rw [hdiff]; exact hbkm
    _ ≤ (1 - mlGap Δ (reE G) c) ^ s * (2 * R * Rqc.Drel ρ τ) :=
        mul_le_mul_of_nonneg_left (Rqc.bkm_sub_le_Drel hρ hτ (by rw [htr, hτtr]) hR hle) hg
    _ ≤ (1 - mlGap Δ (reE G) c) ^ s * (2 * R * Real.log R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Rqc.Drel_le_log hρ hτ htr (by linarith) hle) (by linarith)) hg

end Gap

end StrongKDesign

end
