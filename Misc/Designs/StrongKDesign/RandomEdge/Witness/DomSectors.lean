import Misc.Designs.StrongKDesign.RandomEdge.Exp.ArbLevelsW
import Misc.Designs.StrongKDesign.RandomEdge.Witness.Dom

/-!
# Ordinary sectors and the level step for a gate law that dominates the uniform one

Gates are Haar on `U(q²)` on an ordered pair drawn from an edge law `w` (`0 ≤ w`, `∑ w = 1`) with
`GDomLe n q k w C`: the uniform entropy production `g = gAvg` is at most `C` times the production
`g_w = gAvgW w` of one gate drawn from `w`. Notation of `Misc/Designs/StrongKDesign/RandomEdge/Exp/Base.lean`:
`Φ^T = annChanW p p' α w T`, `E = haarCE`, `x(σ) = D(σ‖Eσ)`, `tmin = midTmin k θ`, `ℓ = arbEll n q k θ`.
Every static bound `x ≤ c g + β` of the all-to-all proof becomes `x ≤ (C c) g_w + β`.

* Ordinary sectors `p = 0 ∨ p' = 0`: the path bound `x ≤ pfCpath (n − 1) g` (averaged over orders) gives
  `x ≤ C pfCpath (n − 1) g_w`, and `annEngineW` with `A = C witA` gives `x ≤ tmin/2` after
  `⌈(1 + C witA) Λ⌉₊` gates.
* Level step: the chain rule through the twirl `F` of the first `2ℓ` sites of an order `v` and the pinch onto
  the pair projection; `regionStat_ann` chooses `v` with `D(σ‖Fσ) ≤ annA0 g ≤ C annA0 g_w`, and the coherence
  term is `cohLeRW_arb` (seed accuracy `etaArb`).

## Main results

* **`secLeW_ordinary_dom`**: ordinary sectors after `a + s` gates, `s ≥ ⌈(1 + C witA) Λ⌉₊`.
* **`lvlStepW_dom`**: the level step at rate `C annA0` on a large system (`2ℓ ≤ n`), seed accuracy `etaArb`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **Ordinary sectors for a dominating gate law**: for `p = 0` or `p' = 0`, after any `a` gates and
`s ≥ ⌈(1 + C witA) Λ⌉₊` further gates drawn from `w`, `D(Φ^{a+s}ρ‖E Φ^{a+s}ρ) ≤ tmin`. -/
theorem secLeW_ordinary_dom (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {C : ℝ}
    (hC : 0 ≤ C) (hdom : GDomLe n q k w C) {p p' : ℕ} (hs0 : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) (a : ℕ)
    {s : ℕ} (hs : ⌈(1 + C * witA n q k Δ θ) * arbLam n q k θ⌉₊ ≤ s) :
    SecLeW n q w p p' (a + s) (midTmin k θ) := by
  intro α _ _ ρ0 hρ0 hpd0
  set ρ := annChanW p p' α w a ρ0 with hρdef
  have hρpd : ρ.PosDef := posDef_annChanW p p' α w hw0 hw1 a hpd0
  have hρtr : ρ.trace.re = 1 := by rw [hρdef, trace_annChanW p p' α w hw1]; exact hρ0.2
  rw [annChanW_add]
  have ht := midTmin_pos (k := k) hθ
  have hP : 0 ≤ pfCpath q k Δ :=
    mul_nonneg (le_trans (by norm_num) (pfKleaf_ge_four (by omega) hΔ)) (by unfold pfGamma; positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hc0 : 0 ≤ pfCpath q k Δ * ((n : ℝ) - 1) := mul_nonneg hP (by linarith)
  have hc : 0 ≤ C * (pfCpath q k Δ * ((n : ℝ) - 1)) := mul_nonneg hC hc0
  have hcA : C * (pfCpath q k Δ * ((n : ℝ) - 1)) ≤ C * witA n q k Δ θ :=
    mul_le_mul_of_nonneg_left (pfCpath_mul_le_witA (θ := θ) hq hΔ) hC
  have hN : (1 + C * witA n q k Δ θ) * arbLam n q k θ ≤ s := (Nat.le_ceil _).trans (by exact_mod_cast hs)
  have heng := annEngineW (β := 0) hq hk hn2 hθ hθ2 hw0 hw1 hpk hc hcA le_rfl hρpd hρtr hN ?_
  · linarith
  intro s' _
  set σ := annChanW p p' α w s' ρ with hσdef
  have hσpd : σ.PosDef := posDef_annChanW p p' α w hw0 hw1 s' hρpd
  have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_annChanW p p' α w hw1]; exact hρtr
  obtain ⟨v, hv⟩ := vAvg hn2 p p' α σ n (by omega) le_rfl
  have h1 := Drel_haarCE_le_pfCpath_vEdgeSum p p' α hq hΔ hgap hs0 hpk hn2 v hσpd hσtr
  rw [vEdgeSum_eq_sum_range] at h1
  have h3 := mul_le_mul_of_nonneg_left hv hP
  have hd := mul_le_mul_of_nonneg_left (hdom p p' hpk α σ hσpd hσtr) hc0
  have e : pfCpath q k Δ * (((n : ℝ) - 1) * gAvg p p' α σ) =
      pfCpath q k Δ * ((n : ℝ) - 1) * gAvg p p' α σ := by ring
  have e2 : pfCpath q k Δ * ((n : ℝ) - 1) * (C * gAvgW p p' α w σ) =
      C * (pfCpath q k Δ * ((n : ℝ) - 1)) * gAvgW p p' α w σ := by ring
  linarith

section Lattice

variable {r r' : ℕ}

/-- **The level step for a dominating gate law** (`2ℓ ≤ n`): if the first `a` gates drawn from `w` have
`(1,1)` error `etaArb`, the level step holds after `a + s` gates at rate `C annA0` with slack `midTmin k θ`. -/
theorem lvlStepW_dom (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : 2 * arbEll n q k θ ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {C : ℝ} (hdom : GDomLe n q k w C) (hrk : r + r' + 2 ≤ k) {a : ℕ}
    (hW : ParErrLe (iidLawW n q w a) 1 1 (etaArb n q k θ)) (s : ℕ) :
    LvlStepW n q w r r' (C * annA0 n q k Δ θ) (a + s) (midTmin k θ) := by
  intro β _ _ ρ0 hρ0 hpd0
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  set σ := annChanW (r + 1) (r' + 1) β w (a + s) ρ0 with hσdef
  have hσ : σ.PosDef := posDef_annChanW _ _ β _ hw0 hw1 _ hpd0
  have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_annChanW _ _ β _ hw1]; exact hρ0.2
  obtain ⟨v, hv⟩ := regionStat_ann hq hk hn2 hθ hθ2 hΔ hgap hn hpk β hσ hσtr
  set B := pathSitesV v 0 (2 * arbEll n q k θ) with hBdef
  have hcard : B.card = 2 * arbEll n q k θ := by rw [hBdef, card_pathSitesV v hn]; omega
  set F := regionCE (q := q) (r + 1) (r' + 1) β B with hFdef
  -- the chain `x(σ) ≤ D(σ‖Fσ) + D(Fσ‖Z Fσ) + D(Zσ‖E Zσ)`
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) β
  have hF : Rqc.IsCondExp F := isCondExp_regionCE (r + 1) (r' + 1) β _
  have hFP : F (pairProj r r' β) = pairProj r r' β := regionCE_pairProj β _
  have hFZ : ∀ X, Rqc.pinch (pairProj r r' β) (F X) = F (Rqc.pinch (pairProj r r' β) X) := fun X =>
    Rqc.pinch_map_of_fixed hF hFP X
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') β
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') β
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') β
  have hZ := Rqc.isCondExp_pinch hPh hPP
  have hEZ : ∀ X, haarCE (r + 1) (r' + 1) β (Rqc.pinch (pairProj r r' β) X) = haarCE (r + 1) (r' + 1) β X :=
    fun X => haarCE_pinch hPP hPc (pairCentral n q r r' β) X
  have hdec := Rqc.Drel_le_add_pinch hE hF hZ hFZ hEZ hσ hσtr
  -- the region term
  have hA0 := annA0_nonneg (n := n) (q := q) (k := k) (Δ := Δ) (θ := θ) hq hk hn2 hθ hθ2 hΔ
  have hd := mul_le_mul_of_nonneg_left (hdom (r + 1) (r' + 1) hpk β σ hσ hσtr) hA0
  have hreg : Rqc.Drel σ (F σ) ≤ C * annA0 n q k Δ θ * gAvgW (r + 1) (r' + 1) β w σ := by
    have e : annA0 n q k Δ θ * (C * gAvgW (r + 1) (r' + 1) β w σ) =
        C * annA0 n q k Δ θ * gAvgW (r + 1) (r' + 1) β w σ := by ring
    exact hv.trans (hd.trans e.le)
  -- the coherence term
  have hc : Rqc.Drel (F σ) (Rqc.pinch (pairProj r r' β) (F σ)) ≤ midTmin k θ :=
    cohLeRW_arb hq hk hn2 hθ hθ2 hw0 hw1 hcard hW s hrk β ρ0 hρ0 hpd0
  linarith only [hdec, hreg, hc]

end Lattice

end StrongKDesign

end
