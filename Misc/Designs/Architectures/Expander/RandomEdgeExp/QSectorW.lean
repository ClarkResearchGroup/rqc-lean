import Misc.Designs.StrongKDesign.RandomEdge.Exp.BadWeightW
import Misc.Designs.StrongKDesign.RandomEdge.Exp.Const
import Misc.Designs.StrongKDesign.RandomEdge.Exp.Static
import Misc.Designs.StrongKDesign.Graph.Cells.TheoremM
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogConst
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# The `Q` sectors and the ordinary sectors for random edges of an expander

Gates are Haar on `U(q²)` on an ordered edge of the graph `G` drawn from `w_G = reW G` (uniform on the ordered
adjacent pairs). Notation of `RandomEdgeExp/Base.lean`: `Φ^T = annChanW p p' α w_G T`, `E = haarCE`,
`x(σ) = D(σ‖Eσ)`, `g(σ) = gAvgW p p' α w_G σ`, `tmin = midTmin k θ`.

* Ordinary sectors `p = 0 ∨ p' = 0`: the static bound `x ≤ reAord · g` (`Drel_haarCE_le_reAord`) along the
  trajectory and the relaxation engine `annEngineW` with `β = 0` give `x ≤ tmin/2` after `s ≥ (1 + A) Λ` gates.
* Mixed sectors `(r + 1, r' + 1)`, inputs supported on `Q = 1 − pairProj` (Theorem B_RE). Theorem M per averaged
  gate (`staticM_reW`) gives `x ≤ reAQ · g + tr(Bad σ)`; on the trajectory of the mixture `mixId δ ρ₀` the bad
  weight is at most `tmin/4 + δ b_max` once a prefix of `a` gates has `(1,1)` parallel error `sleEtaM`
  (`re_trace_sleBadOp_annChanW_mixId_le`). The engine with `c = reAQ ≤ A = max reAQ reAord` and
  `β = tmin/4 + δ b_max` gives `x ≤ tmin` for `δ ≤ tmin/(4 b_max)`; then `δ → 0` by continuity
  (`annW_continuousWithinAt`).

## Main results

* `secLeW_ordinary_reW`: ordinary sectors after `a + s` gates, `s ≥ (1 + A) Λ`, `A ≥ reAord`.
* **`qsecLeW_RE`** (Theorem B_RE): `Q`-supported inputs of the sector `(r + 1, r' + 1)` after `a + s` gates,
  `s ≥ reNQ`, if the first `a` gates have `(1,1)` parallel error `sleEtaM`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **Ordinary sectors for random edges of a connected graph**: for `p = 0` or `p' = 0`, after any `a` gates and
`s ≥ (1 + A) Λ` further gates (`A ≥ reAord`), `D(Φ^{a+s}ρ‖E Φ^{a+s}ρ) ≤ tmin`. -/
theorem secLeW_ordinary_reW (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {p p' : ℕ}
    (hs0 : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {A : ℝ} (hA : reAord q k (reE G) Δ ≤ A) (a : ℕ) {s : ℕ}
    (hs : (1 + A) * arbLam n q k θ ≤ s) : SecLeW n q (reW G) p p' (a + s) (midTmin k θ) := by
  intro α _ _ ρ0 hρ0 hpd0
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn hconn)
  have hρpd := posDef_annChanW p p' α (reW G) hw0 hw1 a hpd0
  have hρtr : (annChanW p p' α (reW G) a ρ0).trace.re = 1 := by
    rw [trace_annChanW p p' α (reW G) hw1]; exact hρ0.2
  have hstat : ∀ t < s,
      Rqc.Drel (annChanW p p' α (reW G) t (annChanW p p' α (reW G) a ρ0))
        (haarCE p p' α (annChanW p p' α (reW G) t (annChanW p p' α (reW G) a ρ0))) ≤
      reAord q k (reE G) Δ *
        gAvgW p p' α (reW G) (annChanW p p' α (reW G) t (annChanW p p' α (reW G) a ρ0)) + 0 := by
    intro t _
    rw [add_zero]
    refine Drel_haarCE_le_reAord hq hΔ hgap hs0 hpk hn hconn α
      (posDef_annChanW p p' α (reW G) hw0 hw1 t hρpd) ?_
    rw [trace_annChanW p p' α (reW G) hw1]; exact hρtr
  have heng := annEngineW (β := 0) hq hk hn hθ hθ2 hw0 hw1 hpk (reAord_nonneg hq hΔ) hA le_rfl hρpd hρtr hs
    hstat
  have ht := midTmin_pos (k := k) hθ
  rw [annChanW_add]
  linarith

/-- **Theorem B_RE.** For a connected graph `G` of maximum degree `≤ d` and edge expansion `≥ h` on a large
system (`SleLarge`), if the first `a` gates drawn from `reW G` have `(1,1)` parallel error at most `sleEtaM`, then
every state of the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies
`D(Φ^{a+s}ρ‖E Φ^{a+s}ρ) ≤ midTmin k θ` for `s ≥ reNQ`. -/
theorem qsecLeW_RE (hq : 2 ≤ q) (hk : 2 ≤ k) {d : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h) (hL : SleLarge n q k d Δ θ)
    {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {a : ℕ} (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (sleEtaM n q k d Δ θ))
    {s : ℕ} (hs : reNQ n q k d (reE G) h Δ θ ≤ s) : QSecLeW n q (reW G) r r' (a + s) (midTmin k θ) := by
  intro α _ _ ρ₀ hρ₀ hQ
  have hn : 2 ≤ n := (sleLarge_cells hq hL).2
  obtain ⟨VP⟩ := vPath_exists hn (isWindow_gEdges hconn)
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn hconn)
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  have htm := midTmin_pos (k := k) hθ
  have hη0 : 0 ≤ sleEtaM n q k d Δ θ :=
    (sleEtaM_pos (n := n) (k := k) (d := d) (Δ := Δ) (θ := θ) hq hk (by omega) hd hΔ hθ).le
  set bmax : ℝ := 2 * sleCpath q k Δ * sleBL q k d * n with hbmax
  have hb : 0 < bmax := by
    have h1 := sleCpath_pos (q := q) (k := k) hΔ.le
    have h2 := sleBL_pos (k := k) (d := d) hq
    have h3 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [hbmax]
    positivity
  have hδ₀ : 0 < min (1 / 2 : ℝ) (midTmin k θ / (4 * bmax)) := lt_min (by norm_num) (by positivity)
  refine le_of_tendsto ((annW_continuousWithinAt hw0 hw1 (a + s) α hρ₀).tendsto.comp
    (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδb : δ * bmax ≤ midTmin k θ / 4 := by
    have h1 : δ ≤ midTmin k θ / (4 * bmax) := hδ.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * bmax)] at h1
    calc δ * bmax = δ * (4 * bmax) / 4 := by ring
      _ ≤ midTmin k θ / 4 := by linarith
  set ρδ := Rqc.mixId δ ρ₀ with hρδ
  have hpdδ : ρδ.PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith)
  have htrδ : ρδ.trace.re = 1 := Rqc.re_trace_mixId hρ₀.2 δ
  -- the starting state of the engine: `a` gates applied to the mixture
  set ρ := annChanW (r + 1) (r' + 1) α (reW G) a ρδ with hρdef
  have hpd : ρ.PosDef := posDef_annChanW _ _ α (reW G) hw0 hw1 a hpdδ
  have htr : ρ.trace.re = 1 := by rw [hρdef, trace_annChanW _ _ α (reW G) hw1]; exact htrδ
  have htraj : ∀ t, annChanW (r + 1) (r' + 1) α (reW G) t ρ = annChanW (r + 1) (r' + 1) α (reW G) (a + t) ρδ :=
    fun t => by rw [hρdef, annChanW_add]
  have hβ0 : 0 ≤ midTmin k θ / 4 + δ * bmax := by
    have := mul_nonneg hδ.1.le hb.le
    linarith
  have hstat : ∀ t < s,
      Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) t ρ)
        (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) t ρ)) ≤
      reAQ q k d (reE G) h Δ * gAvgW (r + 1) (r' + 1) α (reW G) (annChanW (r + 1) (r' + 1) α (reW G) t ρ) +
        (midTmin k θ / 4 + δ * bmax) := by
    intro t _
    have hσ := posDef_annChanW (r + 1) (r' + 1) α (reW G) hw0 hw1 t hpd
    have hσtr : (annChanW (r + 1) (r' + 1) α (reW G) t ρ).trace.re = 1 := by
      rw [trace_annChanW _ _ α (reW G) hw1]; exact htr
    have hM := staticM_reW hq hd hh hΔ hgap hdeg hexp hL VP hrk hσ hσtr
    have hB : (sleBadOp G VP.v q k d Δ θ r r' α * annChanW (r + 1) (r' + 1) α (reW G) t ρ).trace.re ≤
        midTmin k θ / 4 + δ * bmax := by
      rw [htraj, hρδ, hbmax]
      exact re_trace_sleBadOp_annChanW_mixId_le hq hk hd hΔ hθ hdeg hL VP.v hrk hw0 hw1 hη0 le_rfl hW t hρ₀ hQ
        hδ.1.le (by linarith)
    linarith
  have key := annEngineW (A := max (reAQ q k d (reE G) h Δ) (reAord q k (reE G) Δ)) hq (by omega) hn hθ hθ2
    hw0 hw1 hpk (reAQ_nonneg hq hh hΔ) (le_max_left _ _) hβ0 hpd htr
    (le_reNQ.trans (by exact_mod_cast hs)) hstat
  show Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + s) ρδ)
    (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + s) ρδ)) ≤ _
  rw [← htraj]
  linarith

end StrongKDesign

end
