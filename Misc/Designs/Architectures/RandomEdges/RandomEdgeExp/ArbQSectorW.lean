import Misc.Designs.StrongKDesign.RandomEdge.Annealed.QSector
import Misc.Designs.StrongKDesign.RandomEdge.Exp.ArbWeightW
import Misc.Designs.StrongKDesign.RandomEdge.Exp.Const
import Misc.Designs.StrongKDesign.RandomEdge.Exp.Static
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogConst
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# The `Q` sectors on every system size, along the virtual order of `G`

Theorem RE′ of `Notes/wip/witness/random_edge_expander.md` (blueprint section 5.AQ, section 2 M12): the
`w`-copy of `qsecLeI_ann` (`Misc/Designs/StrongKDesign/RandomEdge/Annealed/QSector.lean`) for random edges of a
connected graph `G`, with the averaging over virtual orders replaced by one fixed virtual order `v = VP.v` of the window
`(gEdges G).toList`.

For a positive definite state `σ` of the sector `(r + 1, r' + 1)` whose pairing weights on the blocks of `v` are
at most `w`, the static inequality (5.17) along `v` (`Drel_haarCE_le_of_indepV`) and Lemma 4.3 on its blocks
(`sum_Drel_regionCE_blocksV_le`) give `x(σ) ≤ 2 Kblk · vEdgeSum_v(σ) + β_tot`; the virtual order is turned into
gates by `vEdgeSum_le_reW`, so `x(σ) ≤ 66 κ_J Kblk E · g_{w_G}(σ) + β_tot`. The engine `annEngineW` with
`c = 66 κ_J Kblk E ≤ reAarb` and `β = β_tot ≤ tmin/2` gives `x ≤ tmin` after `reNarbQ` gates; the density step
mixes the `Q`-supported input with the maximally mixed state.

## Main results

* **`qsecLeW_arb`**: on a large system (`2 arbEll ≤ n`), if `a` random edges of `G` have `(1,1)` error at most
  `etaArb`, then every `Q`-supported state of the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) satisfies
  `D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ` for `s ≥ reNarbQ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- The constants of (5.17) (copy of the private `annQ_betaTot_le` of
`Misc/Designs/StrongKDesign/RandomEdge/Annealed/QSector.lean`): with `96 k n log q · w ≤ midTmin` and `ℓ = arbEll`, the
total error `m (6 k ℓ log q · w + 4 k²/q^{4ℓ}) + midTmin/8` lies in `[0, midTmin/2]`. -/
private theorem aq_betaTot_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) {w : ℝ} (hw0 : 0 ≤ w)
    (hwt : 96 * (k : ℝ) * (n : ℝ) * Real.log q * w ≤ midTmin k θ) :
    0 ≤ ((n / arbEll n q k θ - 1 : ℕ) : ℝ) * (6 * k * arbEll n q k θ * Real.log q * w +
        4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * arbEll n q k θ)) + midTmin k θ / 8 ∧
      ((n / arbEll n q k θ - 1 : ℕ) : ℝ) * (6 * k * arbEll n q k θ * Real.log q * w +
        4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * arbEll n q k θ)) + midTmin k θ / 8 ≤ midTmin k θ / 2 := by
  set ℓ := arbEll n q k θ with hℓdef
  have htm := midTmin_pos (k := k) hθ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hk0 : (0 : ℝ) ≤ k := by positivity
  set m : ℕ := n / ℓ - 1 with hm
  have hmℓ : (m : ℝ) * ℓ ≤ (n : ℝ) := by
    have : m * ℓ ≤ n := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _)
    exact_mod_cast this
  have hmn : (m : ℝ) ≤ (n : ℝ) := by
    have : m ≤ n := le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
    exact_mod_cast this
  have hT1 : (m : ℝ) * (6 * k * ℓ * Real.log q * w) ≤ midTmin k θ / 8 := by
    have h1 : (m : ℝ) * (6 * k * ℓ * Real.log q * w) = 6 * ((m : ℝ) * ℓ) * ((k : ℝ) * Real.log q * w) := by
      ring
    have h2 : 0 ≤ (k : ℝ) * Real.log q * w := mul_nonneg (mul_nonneg hk0 hlogq) hw0
    have h3 := mul_le_mul_of_nonneg_left hmℓ h2
    rw [h1]
    nlinarith
  have hT2 : (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) ≤ midTmin k θ / 8 := by
    have hQ := mul_le_midTmin_mul_pow_midEll (D := 1) (L := n) hq hk hn2 hθ
    rw [← arbEll_eq, pow_one] at hQ
    have hQℓ : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos hq0 _
    have hpowℓ : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ (4 * ℓ) := pow_le_pow_right₀ hq1 (by omega)
    have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    have h1 : (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) ≤
        (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hQℓ hpowℓ) (by positivity)
    have h2 : (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ) ≤ midTmin k θ / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ hQℓ (by norm_num)]
      have h5 := mul_le_mul_of_nonneg_left hmn hk2
      have h6 : 0 ≤ (k : ℝ) ^ 2 * (n : ℝ) := by positivity
      have : (m : ℝ) * (4 * (k : ℝ) ^ 2) * 8 ≤ 64 * (k : ℝ) ^ 2 * (n : ℝ) := by linarith
      linarith
    exact h1.trans h2
  have hdel0 : (0 : ℝ) ≤ 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ) := by positivity
  have hc0 : (0 : ℝ) ≤ 6 * k * ℓ * Real.log q := by positivity
  have hsplit : (m : ℝ) * (6 * k * ℓ * Real.log q * w + 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) =
      (m : ℝ) * (6 * k * ℓ * Real.log q * w) + (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) := by
    ring
  have h0 : 0 ≤ (m : ℝ) * (6 * k * ℓ * Real.log q * w + 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) := by
    have : 0 ≤ 6 * k * ℓ * Real.log q * w := mul_nonneg hc0 hw0
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    exact mul_nonneg hm0 (add_nonneg this hdel0)
  constructor
  · linarith
  · rw [hsplit]; linarith

/-- **The static bound along the fixed virtual order `VP.v`.** Sector `(p, p')`, `p, p' ≥ 1`, `p + p' ≤ k`.
Given the gluing of the independent twirls over the blocks of `VP.v` (error `midTmin/8`), a positive definite state
`σ` of trace one whose pairing weights on the blocks of `VP.v` are at most `w` obeys
`D(σ‖Eσ) ≤ 66 κ_J Kblk E · g_{w_G}(σ) + β_tot`, `β_tot = m (6 k ℓ log q · w + 4 k²/q^{4ℓ}) + midTmin/8`. -/
private theorem aq_static_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (VP : VPath (gEdges G).toList) {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k)
    {α : Type} [Fintype α] [DecidableEq α]
    (hglue : IndepGlueV p p' α (arbEll n q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) p p' α))
      (fun i => regionIndepCE (regionMixedEquiv (q := q) (blockSitesV VP.v (arbEll n q k θ) i) p p' α))
      (midTmin k θ / 8))
    {w : ℝ} {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1)
    (hw : ∀ i : Fin (n / arbEll n q k θ - 1),
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSitesV VP.v (arbEll n q k θ) i) p p' α)) *
        σ).trace.re ≤ w) :
    Rqc.Drel σ (haarCE p p' α σ) ≤
      66 * sleKJ q k * arbKblk n q k Δ θ * (reE G : ℝ) * gAvgW p p' α (reW G) σ +
        (((n / arbEll n q k θ - 1 : ℕ) : ℝ) * (6 * k * arbEll n q k θ * Real.log q * w +
          4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * arbEll n q k θ)) + midTmin k θ / 8) := by
  have : Nonempty α := nonempty_of_trace_re_eq_one htr
  have hc0 : (0 : ℝ) ≤ 6 * k * arbEll n q k θ * Real.log q :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  have hst := Drel_haarCE_le_of_indepV (indepTwirlDataV_regions hq hk hn2 hθ hθ2 hp hp' hpk VP.v) hglue hc0
    hσ htr hw
  have hblk := sum_Drel_regionCE_blocksV_le p p' α hq hk hn2 hθ hθ2 hΔ hgap hpk VP.v hσ htr
  have hv := vEdgeSum_le_reW (by omega : 1 ≤ q) hpk VP α hσ
  have hK : 0 ≤ arbKblk n q k Δ θ := le_trans (by norm_num) (arbKblk_ge_four hq hΔ)
  have h1 := mul_le_mul_of_nonneg_left hv (by linarith : (0 : ℝ) ≤ 2 * arbKblk n q k Δ θ)
  have heq : 2 * arbKblk n q k Δ θ * (33 * sleKJ q k * (reE G : ℝ) * gAvgW p p' α (reW G) σ) =
      66 * sleKJ q k * arbKblk n q k Δ θ * (reE G : ℝ) * gAvgW p p' α (reW G) σ := by ring
  linarith only [hst, hblk, h1, heq]

/-- **Eisert Prop 5.4 for random edges of `G`, every system size, `Q`-supported inputs.** On a large system
(`2 arbEll ≤ n`), if `a` i.i.d. random edges of a connected graph `G` have `(1,1)` error at most `etaArb`, every
state of the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies
`D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ` for `s ≥ reNarbQ`. -/
theorem qsecLeW_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : 2 * arbEll n q k θ ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {a : ℕ}
    (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (etaArb n q k θ)) {s : ℕ}
    (hs : reNarbQ n q k (reE G) Δ θ ≤ s) : QSecLeW n q (reW G) r r' (a + s) (midTmin k θ) := by
  intro α _ _ ρ₀ hρ₀ hQ
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  obtain ⟨VP⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  set η := etaArb n q k θ with hηdef
  have hη : 0 < η := etaArb_pos hq hk hn2 hθ
  set X := (q : ℝ) ^ arbEll n q k θ with hXdef
  set w₀ := (k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + η) with hw₀def
  have hX : 0 < X := by positivity
  have hw₀ : 0 ≤ w₀ := by positivity
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  set δ₀ := min (1 / 2) ((k : ℝ) ^ 2 * η / 2) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have : Nonempty α := nonempty_of_trace_re_eq_one hρ₀.2
  have : NeZero q := ⟨by omega⟩
  have hN : (0 : ℝ) < Fintype.card (PReg n q (r + 1) (r' + 1) × α) := by
    exact_mod_cast Fintype.card_pos
  refine le_of_tendsto
    ((annW_continuousWithinAt hw0 hw1 (a + s) α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδη : δ ≤ (k : ℝ) ^ 2 * η / 2 := hδ.2.le.trans (min_le_right _ _)
  set ρδ := Rqc.mixId δ ρ₀ with hρδ
  have hpdδ : ρδ.PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith)
  have htrδ : ρδ.trace.re = 1 := Rqc.re_trace_mixId hρ₀.2 δ
  -- the starting state of the engine: `a` gates applied to the mixture
  set ρ := annChanW (r + 1) (r' + 1) α (reW G) a ρδ with hρdef
  have hpd : ρ.PosDef := posDef_annChanW _ _ α _ hw0 hw1 a hpdδ
  have htr : ρ.trace.re = 1 := by rw [hρdef, trace_annChanW _ _ α _ hw1]; exact htrδ
  have htraj : ∀ t, annChanW (r + 1) (r' + 1) α (reW G) t ρ =
      annChanW (r + 1) (r' + 1) α (reW G) (a + t) ρδ := fun t => by
    rw [hρdef, annChanW_add]
  -- the weight bound for the mixture
  have hwt : 96 * (k : ℝ) * (n : ℝ) * Real.log q * (w₀ + δ) ≤ midTmin k θ := by
    have hη2 : η + 2 * δ / (k : ℝ) ^ 2 ≤ eta2 n 1 q k θ := by
      have h1 : 2 * δ / (k : ℝ) ^ 2 ≤ η := by
        rw [div_le_iff₀ hk0]; linarith
      have h2 := two_mul_etaMid_le_eta2 (L := n) (D := 1) hq hk hn2 hθ hθ2
      rw [← etaArb_eq] at h2
      linarith
    have e : w₀ + δ = (k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + (η + 2 * δ / (k : ℝ) ^ 2)) := by
      rw [hw₀def]; field_simp; ring
    rw [e]
    have h := weight_const_le_midTmin (L := n) (D := 1) hq hk hn2 le_rfl hθ hθ2 hη2
    rw [← arbEll_eq, pow_one] at h
    exact h
  have hw : ∀ (t : ℕ) (i : Fin (n / arbEll n q k θ - 1)),
      ((1 - regionPairKerProj
          (regionMixedEquiv (q := q) (blockSitesV VP.v (arbEll n q k θ) i) (r + 1) (r' + 1) α)) *
        annChanW (r + 1) (r' + 1) α (reW G) (a + t) ρδ).trace.re ≤ w₀ + δ := by
    intro t i
    have hℓ : 1 ≤ arbEll n q k θ := one_le_arbEll hq hk hn2 hθ hθ2
    have hi : (i : ℕ) + 1 < n / arbEll n q k θ := by have := i.2; omega
    have hcard := (card_blockSitesV VP.v hℓ hi).1
    set P := 1 - regionPairKerProj
      (regionMixedEquiv (q := q) (blockSitesV VP.v (arbEll n q k θ) i) (r + 1) (r' + 1) α)
    set Ψ := annChanW (n := n) (q := q) (r + 1) (r' + 1) α (reW G) (a + t) with hΨ
    have hsplit : Ψ (Rqc.mixId δ ρ₀) = (1 - δ) • Ψ ρ₀ +
        (δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α)) • Ψ 1 := by
      rw [Rqc.mixId, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    have hA : (P * Ψ ρ₀).trace.re ≤ w₀ :=
      pairWeightLeW_arb hq hk hn2 hθ hθ2 hw0 hw1 hpk hη.le hW t hcard α ρ₀ hρ₀ hQ
    have hB : (P * Ψ 1).trace.re ≤ Fintype.card (PReg n q (r + 1) (r' + 1) × α) := by
      refine (re_trace_one_sub_regionPairKerProj_mul_le _
        (posSemidef_annChanW _ _ α _ hw0 _ PosSemidef.one)).trans ?_
      rw [trace_annChanW _ _ α _ hw1, trace_one, Complex.natCast_re]
    rw [hρδ, hsplit, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    have h1 : (1 - δ) * (P * Ψ ρ₀).trace.re ≤ (1 - δ) * w₀ := mul_le_mul_of_nonneg_left hA (by linarith)
    have h2 : δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α) * (P * Ψ 1).trace.re ≤ δ := by
      calc δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α) * (P * Ψ 1).trace.re
          ≤ δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α) *
            Fintype.card (PReg n q (r + 1) (r' + 1) × α) :=
            mul_le_mul_of_nonneg_left hB (div_nonneg hδ.1.le hN.le)
        _ = δ := div_mul_cancel₀ _ hN.ne'
    nlinarith [mul_nonneg hδ.1.le hw₀]
  -- the gluing along `VP.v`
  have hglue : IndepGlueV (r + 1) (r' + 1) α (arbEll n q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α))
      (fun i => regionIndepCE
        (regionMixedEquiv (q := q) (blockSitesV VP.v (arbEll n q k θ) i) (r + 1) (r' + 1) α))
      (midTmin k θ / 8) := by
    intro σ hσ hσtr
    have hb₀ := indepBridge_regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α
    rw [IndepBridge] at hb₀
    have hb : ∀ i : Fin (n / arbEll n q k θ - 1),
        regionIndepCE (regionMixedEquiv (q := q) (blockSitesV VP.v (arbEll n q k θ) i) (r + 1) (r' + 1) α) =
          latIndepCE (r + 1) (r' + 1) α (blockSitesV VP.v (arbEll n q k θ) i) := fun i =>
      indepBridge_regionMixedEquiv (q := q) _ (r + 1) (r' + 1) α
    simp only [hb₀, hb]
    exact Drel_latIndepCE_le_sum_blocksV VP.v hq hk hn2 hθ hθ2 hn hpk hσ hσtr
  -- the constants
  obtain ⟨hβ0, hβ1⟩ := aq_betaTot_le (n := n) hq hk hn2 hθ (by linarith [hδ.1] : 0 ≤ w₀ + δ) hwt
  have hKJ := ten_le_sleKJ (q := q) (k := k)
  have hK := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have hc0 : 0 ≤ 66 * sleKJ q k * arbKblk n q k Δ θ * (reE G : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (Nat.cast_nonneg _)
  have hcA : 66 * sleKJ q k * arbKblk n q k Δ θ * (reE G : ℝ) ≤ reAarb n q k (reE G) Δ θ :=
    mul_arbKblk_le_reAarb
  have hNs : (1 + reAarb n q k (reE G) Δ θ) * arbLam n q k θ ≤ (s : ℝ) :=
    le_trans le_reNarbQ (by exact_mod_cast hs)
  -- the engine
  have key := annEngineW hq hk hn2 hθ hθ2 hw0 hw1 hpk hc0 hcA hβ0 hpd htr hNs
    (fun t _ => by
      have hσ := posDef_annChanW _ _ α _ hw0 hw1 t hpd
      have hσtr : (annChanW (r + 1) (r' + 1) α (reW G) t ρ).trace.re = 1 := by
        rw [trace_annChanW _ _ α _ hw1]; exact htr
      refine aq_static_le hq hk hn2 hθ hθ2 hΔ hgap VP (by omega) (by omega) hpk hglue hσ hσtr ?_
      intro i
      rw [htraj]
      exact hw t i)
  show Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + s) ρδ)
    (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + s) ρδ)) ≤ _
  rw [← htraj]
  linarith

end StrongKDesign

end
