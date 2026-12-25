import Misc.Designs.StrongKDesign.Graph.Cells.TheoremM
import Misc.Designs.StrongKDesign.Graph.Cells.BadWeight
import Designs.Graphs.GraphWindow
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogConst
import Designs.Strong.Additive.HigherMoments.Criteria.MixedSectors
import Designs.Strong.Additive.HigherMoments.Criteria.StartValues
import Designs.Constants.PairRecursion
import Designs.Graphs.VirtualPathExists
import Misc.Designs.StrongKDesign.Middle.OrdinaryRoute
import Misc.Designs.StrongKDesign.Graph.Cells.GraphWindow
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# Theorem B: the `Q` sectors and the ordinary sectors along graph windows

For a connected graph `G` of maximum degree `≤ d` and edge expansion `≥ h` on a large system (`SleLarge`), and a
sequence `S` of graph windows of `G` (`g`-sweeps in which every edge of `G` is a gate), the sectors of the middle
reach `midTmin k θ` after `sleNQ` windows (step M18 of `Notes/wip/witness/expander_blueprint.md`).

Write `x_s = D(ρ_s‖E ρ_s)` for the state after `s` windows and `ρ'_s` for the state after window `s` but before its
extra gates. Theorem M (`staticM`) at `ρ'_s` with the gate bound of a graph window (`sum_gEdges_qjs_le_gates`) and
the sweep bound `sum_qjs_gateSweep_le_vnEntropy` give `x'_s ≤ 2 g² C_M (x_s − x'_s) + re tr(Bad ρ'_s)`; extra gates
only decrease `x`, and the relaxation recursion `midRec_le_half` at `L := n`, `D := 1` closes the argument when the
additive terms are at most `midTmin k θ / 2`. For a `Q`-supported input the input is mixed with the maximally mixed
state (weight `δ`): the additive term is at most `midTmin/4` on the `Q` part (`re_trace_sleBadOp_le_tmin`) and at most
`b_max = 2 C_path b_L n` on the mixed part (`re_trace_sleBadOp_le_bmax`), and `δ → 0` by continuity.

## Main results

* `Drel_sweepSeq_le_graphWin`: the recursion along graph windows for a positive definite input, given a bound on
  the additive term after every window;
* **`qsecLe_graphWin`** (Theorem B): the `Q` sectors after a seed `W` with `m(ν_W) ≤ sleEtaM` and `sleNQ` windows;
* `secLe_ordinary_graphWin`: the ordinary sectors after `sleNQ` windows.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

/-! ## The recursion along graph windows -/

section Dynamic

variable {n q k g d : ℕ} {h Δ θ : ℝ} {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **The recursion along graph windows, positive definite inputs.** Sector `(r + 1, r' + 1)`, `r + r' + 2 ≤ k`.
If after every window `s < N` the additive term of Theorem M is at most `β ≤ midTmin k θ / 2`, then
`D(ρ_N‖E ρ_N) ≤ midTmin k θ` for `N ≥ sleNQ`. -/
theorem Drel_sweepSeq_le_graphWin (hq : 2 ≤ q) (hk : 1 ≤ k) (hd : 1 ≤ d) (hh : 0 < h) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h) (hL : SleLarge n q k d Δ θ)
    (VP : VPath (gEdges G).toList) (hrk : r + r' + 2 ≤ k) (S : SweepSeq n g)
    (hS : ∀ s, GraphWin G g (S.win s)) {N : ℕ} (hN : sleNQ n q k g d h Δ θ ≤ N) {ρ : LatW} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ midTmin k θ / 2)
    (hbad : ∀ s < N, (sleBadOp G VP.v q k d Δ θ r r' α *
      chanList (r + 1) (r' + 1) α (S.win s) (chanList (r + 1) (r' + 1) α (S.list s) ρ)).trace.re ≤ β) :
    Rqc.Drel (chanList (r + 1) (r' + 1) α (S.list N) ρ)
      (haarCE (r + 1) (r' + 1) α (chanList (r + 1) (r' + 1) α (S.list N) ρ)) ≤ midTmin k θ := by
  obtain ⟨_, hn2⟩ := sleLarge_cells hq hL
  have hCM := (sleCM_pos (k := k) (d := d) hq hh hΔ).le
  set c : ℝ := 2 * (g : ℝ) ^ 2 * sleCM q k d h Δ with hcdef
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) hCM
  set ρs : ℕ → LatW := fun s => chanList (r + 1) (r' + 1) α (S.list s) ρ with hρs
  set x : ℕ → ℝ := fun s => Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s))
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  have hpd : ∀ s, (ρs s).PosDef := fun s => posDef_chanList _ _ α _ hρ
  have htrs : ∀ s, (ρs s).trace.re = 1 := fun s => by rw [hρs]; dsimp only; rw [trace_chanList]; exact htr
  have hstep : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + β := by
    intro s hs
    set ρ' : LatW := chanList (r + 1) (r' + 1) α (S.win s) (ρs s) with hρ'
    have hρ'pd : ρ'.PosDef := posDef_chanList _ _ α _ (hpd s)
    have hρ'tr : ρ'.trace.re = 1 := by rw [hρ', trace_chanList]; exact htrs s
    have hnext : ρs (s + 1) = chanList (r + 1) (r' + 1) α (S.gap s) ρ' := by
      simp only [hρs, hρ', SweepSeq.list_succ, chanList_append]
    -- the entropy identities
    have hxs := Drel_haarCE_eq_vnEntropy_sub (r + 1) (r' + 1) α (hpd s).posSemidef (htrs s)
    have hxs' := Drel_haarCE_eq_vnEntropy_sub (r + 1) (r' + 1) α hρ'pd.posSemidef hρ'tr
    have hEρ' : haarCE (r + 1) (r' + 1) α ρ' = haarCE (r + 1) (r' + 1) α (ρs s) := haarCE_chanList _ _ α _ _
    have hSE : Rqc.vnEntropy (haarCE (r + 1) (r' + 1) α ρ') =
        Rqc.vnEntropy (haarCE (r + 1) (r' + 1) α (ρs s)) := by rw [hEρ']
    have hxs0 : x s = Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s)) := rfl
    -- extra gates only decrease `x`
    have hgapx : x (s + 1) ≤ Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') := by
      show Rqc.Drel (ρs (s + 1)) (haarCE (r + 1) (r' + 1) α (ρs (s + 1))) ≤ _
      rw [hnext]
      exact Drel_haarCE_chanList_le _ _ α _ hρ'pd.posSemidef hρ'tr
    -- Theorem M at `ρ'`
    have hM := staticM hq hd hh hΔ hgap hdeg hexp hL VP hrk hρ'pd hρ'tr
    have hnn : ∀ i, 0 ≤ Rqc.qjs ρ' (gateSeq (r + 1) (r' + 1) α (S.win s) i ρ') := fun i => by
      have hG := isCondExp_gateSeq (q := q) (r + 1) (r' + 1) α (S.win s) i
      exact Rqc.qjs_nonneg_of_trace_re_eq hρ'pd (hG.posDef hρ'pd) (by rw [hG.trace])
    have hG1 := sum_gEdges_qjs_le_gates (r + 1) (r' + 1) α (hS s) ρ' hnn
    have hG2 : ∑ i ∈ Finset.range (S.win s).length, Rqc.qjs ρ' (gateSeq (r + 1) (r' + 1) α (S.win s) i ρ') ≤
        2 * (g : ℝ) ^ 2 * (Rqc.vnEntropy ρ' - Rqc.vnEntropy (ρs s)) :=
      sum_qjs_gateSweep_le_vnEntropy (r + 1) (r' + 1) α (S.isGSweep s) (hpd s) (htrs s)
    have hb : (sleBadOp G VP.v q k d Δ θ r r' α * ρ').trace.re ≤ β := hbad s hs
    have hent : Rqc.vnEntropy ρ' - Rqc.vnEntropy (ρs s) = x s - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') := by
      rw [hxs0, hxs, hxs', hSE]; ring
    have h1 : ∑ e ∈ gEdges G, Rqc.qjs ρ' (gateCE (r + 1) (r' + 1) α e ρ') ≤
        2 * (g : ℝ) ^ 2 * (x s - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ')) := by
      rw [← hent]; exact hG1.trans hG2
    have h2 := mul_le_mul_of_nonneg_left h1 hCM
    have hx' : Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') ≤
        c * (x s - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ')) + β := by
      have e : c * (x s - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ')) =
          sleCM q k d h Δ * (2 * (g : ℝ) ^ 2 * (x s - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ'))) := by
        rw [hcdef]; ring
      rw [e]
      linarith
    have hdiff : x s - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') ≤ x s - x (s + 1) := by linarith
    linarith [mul_le_mul_of_nonneg_left hdiff hc0]
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd 0).posSemidef (hE.posDef (hpd 0)) (htrs 0)
    (by rw [hE.trace]; exact htrs 0)
  have hxI : x 0 ≤ 2 * (k : ℝ) * (n : ℝ) ^ 1 * Real.log q := by
    have h := Drel_haarCE_le_index_n (r + 1) (r' + 1) α (by omega : 1 ≤ q) (hpd 0) (htrs 0)
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hm : ((n * (r + 1 + (r' + 1)) : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      have : n * (r + 1 + (r' + 1)) ≤ k * n := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast this
    rw [pow_one]
    refine h.trans ?_
    nlinarith
  have hN' : (1 + c) * midLam n 1 q k θ ≤ N := by
    rw [← arbLam_eq]
    have hc : (1 + c) * arbLam n q k θ ≤ (sleNQ n q k g d h Δ θ : ℝ) := Nat.le_ceil _
    exact hc.trans (by exact_mod_cast hN)
  have := midRec_le_half (L := n) (D := 1) hq hk hn2 le_rfl hθ hθ2 hc0 le_rfl hβ0 hx0 hxI hN' hstep
  show x N ≤ _
  linarith

end Dynamic

/-! ## Theorem B and the ordinary sectors -/

section QSector

variable {n q k g d : ℕ}

/-- **Theorem B (step M18).** For a connected graph `G` of maximum degree `≤ d` and edge expansion `≥ h` on a large
system, after a seed `W` with `m(ν_W) ≤ sleEtaM` and `N ≥ sleNQ` graph windows of `G`, every state of the sector
`(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies `D(Φρ‖EΦρ) ≤ midTmin k θ`. -/
theorem qsecLe_graphWin (hq : 2 ≤ q) (hk : 3 ≤ k) (hd : 1 ≤ d) {h Δ θ : ℝ} (hh : 0 < h) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h) (hL : SleLarge n q k d Δ θ)
    {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {b : ℕ} (W : Fin b → Edge n)
    (hW : MErrLe (q := q) W (sleEtaM n q k d Δ θ)) (S : SweepSeq n g) (hS : ∀ s, GraphWin G g (S.win s))
    {N : ℕ} (hN : sleNQ n q k g d h Δ θ ≤ N) :
    QSecLe n q r r' (List.ofFn W ++ S.list N) (midTmin k θ) := by
  intro α _ _ ρ₀ hρ₀ hQ
  obtain ⟨_, hn2⟩ := sleLarge_cells hq hL
  obtain ⟨VP⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  set bmax : ℝ := 2 * sleCpath q k Δ * sleBL q k d * n
  have hbmax0 : 0 ≤ bmax :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sleCpath_pos (q := q) (k := k) hΔ.le).le)
      (sleBL_pos (k := k) (d := d) hq).le) (Nat.cast_nonneg _)
  have htm := midTmin_pos (k := k) hθ
  have hη0 : 0 ≤ sleEtaM n q k d Δ θ := (sleEtaM_pos hq (by omega) (by omega) hd hΔ hθ).le
  set δ₀ := min (1 / 2) (midTmin k θ / (4 * (bmax + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  refine le_of_tendsto ((continuousWithinAt_Drel_chanList _ α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδb : δ * bmax ≤ midTmin k θ / 4 := by
    have h1 : δ ≤ midTmin k θ / (4 * (bmax + 1)) := hδ.2.le.trans (min_le_right _ _)
    have h2 : δ * (bmax + 1) ≤ midTmin k θ / 4 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (bmax + 1))] at h1
      linarith
    nlinarith [hδ.1]
  -- the positive definite input after the prefix
  set ρ := chanList (r + 1) (r' + 1) α (List.ofFn W) (Rqc.mixId δ ρ₀) with hρdef
  have hpd : ρ.PosDef := posDef_chanList _ _ α _ (Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith))
  have htr : ρ.trace.re = 1 := by rw [hρdef, trace_chanList]; exact Rqc.re_trace_mixId hρ₀.2 δ
  -- the mixture splits into the `Q` part and the maximally mixed state
  set σ₁ := Rqc.mixId 1 ρ₀ with hσ₁def
  have hσ₁ : σ₁ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := Rqc.mixId_mem_stateSet hρ₀ one_pos le_rfl
  have hmix : Rqc.mixId δ ρ₀ = (1 - δ) • ρ₀ + δ • σ₁ := by
    rw [hσ₁def, Rqc.mixId, Rqc.mixId, sub_self, zero_smul, zero_add, smul_smul, mul_one_div]
  -- the additive term after every window
  have hbad : ∀ t < N, (sleBadOp G VP.v q k d Δ θ r r' α *
      chanList (r + 1) (r' + 1) α (S.win t) (chanList (r + 1) (r' + 1) α (S.list t) ρ)).trace.re ≤
        midTmin k θ / 4 + δ * bmax := by
    intro t _
    set Ψ := chanList (q := q) (r + 1) (r' + 1) α (List.ofFn W ++ (S.list t ++ S.win t)) with hΨ
    have hst : ∀ Y, chanList (r + 1) (r' + 1) α (S.win t)
        (chanList (r + 1) (r' + 1) α (S.list t) (chanList (r + 1) (r' + 1) α (List.ofFn W) Y)) = Ψ Y :=
      fun Y => by rw [hΨ, chanList_append, chanList_append]
    have hA : (sleBadOp G VP.v q k d Δ θ r r' α * Ψ ρ₀).trace.re ≤ midTmin k θ / 4 :=
      re_trace_sleBadOp_le_tmin hq (by omega) hd hΔ hθ hdeg hL VP.v hrk W hW hη0 le_rfl
        (S.list t ++ S.win t) hρ₀ hQ
    have hB : (sleBadOp G VP.v q k d Δ θ r r' α * Ψ σ₁).trace.re ≤ bmax :=
      re_trace_sleBadOp_le_bmax hq hΔ.le G VP.v (mem_stateSet_chanList _ _ α _ hσ₁)
    rw [hρdef, hst, hmix, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re,
      Complex.smul_re, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 1 - δ)
    have h2 := mul_le_mul_of_nonneg_left hB hδ.1.le
    nlinarith [mul_nonneg hδ.1.le htm.le]
  have key := Drel_sweepSeq_le_graphWin hq (by omega) hd hh hΔ hgap hθ hθ2 hdeg hexp hL VP hrk S hS hN hpd htr
    (by linarith [mul_nonneg hδ.1.le hbmax0]) (by linarith) hbad
  show Rqc.Drel (chanList (r + 1) (r' + 1) α (List.ofFn W ++ S.list N) (Rqc.mixId δ ρ₀))
    (haarCE (r + 1) (r' + 1) α (chanList (r + 1) (r' + 1) α (List.ofFn W ++ S.list N) (Rqc.mixId δ ρ₀))) ≤ _
  rw [chanList_append]
  exact key

/-- **Ordinary sectors along graph windows.** In the sectors `p = 0 ∨ p' = 0`, `p + p' ≤ k`: after any prefix `l`
and `N ≥ sleNQ` windows of a `SweepSeq`, `D(Φρ‖EΦρ) ≤ midTmin k θ`. -/
theorem secLe_ordinary_graphWin (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) {h Δ θ : ℝ} (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hh : 0 < h) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {p p' : ℕ} (hs : p = 0 ∨ p' = 0)
    (hpk : p + p' ≤ k) (l : List (Edge n)) (S : SweepSeq n g) {N : ℕ} (hN : sleNQ n q k g d h Δ θ ≤ N) :
    SecLe n q p p' (l ++ S.list N) (midTmin k θ) :=
  secLe_ordinary_arb_logR hq hk hn hΔ hgap hs hpk (midTmin_pos hθ) l S
    ((ordinary_le_sleNQ (d := d) hq hk hn hθ hθ2 hh hΔ).trans (by exact_mod_cast hN))

end QSector

end StrongKDesign

end
