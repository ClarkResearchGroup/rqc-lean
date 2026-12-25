import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Base

/-!
# Eisert's Proposition 5.4 for the i.i.d. channel

Brief `Notes/plans/ANNEALED_BRIEF.md`, track T5. The annealed version of
`Designs/Strong/Additive/HigherMoments/Criteria/MixedSectors.lean`: the trajectory is `Φ^s ρ` (`annChan`) instead of a
sequence of `g`-sweeps, and the per-window block bound is replaced by averaging over virtual orders (`VAvg`) and the
per-gate relaxation engine (`AnnEngine`).

For a positive definite state `σ` of the sector `(r + 1, r' + 1)` whose pairing weights on all blocks of all
virtual orders are at most `w`, the static inequality (5.17) along any order `v` and Lemma 4.3 on its blocks give
`x(σ) ≤ 2 Kblk · vEdgeSum v σ + β_tot`; `VAvg` at `b = n` picks `v` with `vEdgeSum v σ ≤ (n − 1) g(σ)`, so
`x(σ) ≤ 2 Kblk (n − 1) g(σ) + β_tot ≤ annA · g(σ) + β_tot` (`annA = 4 Kblk (n − 1)` is twice what this step needs). The engine with `c = A = annA` and `β = β_tot ≤ tmin/2` gives `x ≤ tmin` after
`annNord` gates. The density step mixes the `Q`-supported input with the maximally mixed state.

## Main results

* **`qsecLeI_ann`**: Prop 5.4 for `Q`-supported inputs after `a + s` i.i.d. gates, `s ≥ annNord`;
* `annQ_continuousWithinAt`: `ρ ↦ D(Φ^T ρ‖E Φ^T ρ)` is continuous on states.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- The constants of (5.17) (copy of the private `betaTot_le` of
`Designs/Strong/Additive/HigherMoments/Criteria/MixedSectors.lean`): with `96 k n log q · w ≤ midTmin` and `ℓ = arbEll`,
the total error `m (6 k ℓ log q · w + 4 k²/q^{4ℓ}) + midTmin/8` lies in `[0, midTmin/2]`. -/
private theorem annQ_betaTot_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) {w : ℝ} (hw0 : 0 ≤ w)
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

/-- **The static bound of the annealed `Q` sector.** Sector `(p, p')`, `p, p' ≥ 1`, `p + p' ≤ k`. Given the
gluing of the independent twirls over the blocks of every virtual order (error `midTmin/8`) and averaging over
orders, a positive definite state `σ` of trace one whose pairing weights on all blocks of all orders are at most
`w` obeys `D(σ‖Eσ) ≤ annA · g(σ) + β_tot`, `β_tot = m (6 k ℓ log q · w + 4 k²/q^{4ℓ}) + midTmin/8`. -/
private theorem annQ_static_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hav : VAvg n q) {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (hpk : p + p' ≤ k) {α : Type} [Fintype α] [DecidableEq α]
    (hglue : ∀ v : Fin n ≃ Fin n, IndepGlueV p p' α (arbEll n q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) p p' α))
      (fun i => regionIndepCE (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) p p' α))
      (midTmin k θ / 8))
    {w : ℝ} {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1)
    (hw : ∀ (v : Fin n ≃ Fin n) (i : Fin (n / arbEll n q k θ - 1)),
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) p p' α)) *
        σ).trace.re ≤ w) :
    Rqc.Drel σ (haarCE p p' α σ) ≤ annA n q k Δ θ * gAvg p p' α σ +
      (((n / arbEll n q k θ - 1 : ℕ) : ℝ) * (6 * k * arbEll n q k θ * Real.log q * w +
        4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * arbEll n q k θ)) + midTmin k θ / 8) := by
  have : Nonempty α := nonempty_of_trace_re_eq_one htr
  have hc0 : (0 : ℝ) ≤ 6 * k * arbEll n q k θ * Real.log q :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  obtain ⟨v, hv⟩ := hav p p' α σ n (by omega) le_rfl
  have hst := Drel_haarCE_le_of_indepV (indepTwirlDataV_regions hq hk hn2 hθ hθ2 hp hp' hpk v) (hglue v) hc0
    hσ htr (hw v)
  have hblk := sum_Drel_regionCE_blocksV_le p p' α hq hk hn2 hθ hθ2 hΔ hgap hpk v hσ htr
  rw [vEdgeSum_eq_sum_range] at hblk
  have hK : 0 ≤ arbKblk n q k Δ θ := le_trans (by norm_num) (arbKblk_ge_four hq hΔ)
  have h1 := mul_le_mul_of_nonneg_left hv (by linarith : (0 : ℝ) ≤ 4 * arbKblk n q k Δ θ)
  have hnn : 0 ≤ arbKblk n q k Δ θ * ∑ j ∈ Finset.range (n - 1), vEdgeDrel p p' α v σ j :=
    mul_nonneg hK (Finset.sum_nonneg fun j _ => vEdgeDrel_nonneg p p' α v hσ htr j)
  have hA : annA n q k Δ θ * gAvg p p' α σ = 4 * arbKblk n q k Δ θ * (((n : ℝ) - 1) * gAvg p p' α σ) := by
    unfold annA; ring
  rw [hA]
  linarith

/-- `ρ ↦ D(Φ^T ρ‖E Φ^T ρ)` is continuous on states. -/
theorem annQ_continuousWithinAt (hn : 2 ≤ n) {p p' : ℕ} (T : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    ContinuousWithinAt (fun σ => Rqc.Drel (annChan p p' α T σ) (haarCE p p' α (annChan p p' α T σ)))
      (Rqc.stateSet (PReg n q p p' × α)) ρ := by
  set Φ := annChan (n := n) (q := q) p p' α T
  set E := haarCE (n := n) (q := q) p p' α
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hΦc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hEc : Continuous E := LinearMap.continuous_of_finiteDimensional E
  have hΦs : Set.MapsTo Φ (Rqc.stateSet _) (Rqc.stateSet _) := fun σ hσ => mem_stateSet_annChan p p' α hn T hσ
  have hEs : Set.MapsTo E (Rqc.stateSet _) (Rqc.stateSet _) := fun σ hσ =>
    ⟨hE.posSemidef σ hσ.1, by rw [hE.trace]; exact hσ.2⟩
  have hF : ContinuousOn (fun σ => Rqc.vnEntropy (E (Φ σ)) - Rqc.vnEntropy (Φ σ)) (Rqc.stateSet _) :=
    (Rqc.continuousOn_vnEntropy_stateSet.comp (hEc.comp hΦc).continuousOn (hEs.comp hΦs)).sub
      (Rqc.continuousOn_vnEntropy_stateSet.comp hΦc.continuousOn hΦs)
  have heq : ∀ σ ∈ Rqc.stateSet (PReg n q p p' × α),
      Rqc.Drel (Φ σ) (E (Φ σ)) = Rqc.vnEntropy (E (Φ σ)) - Rqc.vnEntropy (Φ σ) := fun σ hσ =>
    hE.Drel_eq_vnEntropy_sub' (hΦs hσ).1 (hΦs hσ).2
  exact (hF ρ hρ).congr heq (heq ρ hρ)

/-- **Eisert Prop 5.4 for the i.i.d. channel, `Q`-supported inputs.** On a large system (`2 arbEll ≤ n`), given
the relaxation engine, averaging over orders, the gluing of the independent twirl over the blocks of every virtual
order and Lemma 5.2 after `a + s` gates for every large region, every state of the sector `(r + 1, r' + 1)`
(`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies `D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ` for
`s ≥ annNord`. -/
theorem qsecLeI_ann (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : 2 * arbEll n q k θ ≤ n) {r r' : ℕ} (hrk : r + r' + 2 ≤ k)
    (heng : AnnEngine n q k θ) (hav : VAvg n q)
    (hglueI : ∀ (v : Fin n ≃ Fin n) (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α Finset.univ ρ) ≤
        ∑ i : Fin (n / arbEll n q k θ - 1),
          Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 8)
    {a : ℕ}
    (hpw : ∀ (s : ℕ) (B : Finset (Fin n)), 2 * arbEll n q k θ ≤ B.card →
      PairWeightLeI n q r r' B (a + s) ((k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ arbEll n q k θ) ^ 4 + etaArb n q k θ)))
    {s : ℕ} (hs : annNord n q k Δ θ ≤ s) :
    QSecLeI n q r r' (a + s) (midTmin k θ) := by
  -- `2ℓ ≤ n` is not needed in the proof (it is part of the statement of the brief)
  have _hn : 2 * arbEll n q k θ ≤ n := hn
  intro α _ _ ρ₀ hρ₀ hQ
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
  refine le_of_tendsto ((annQ_continuousWithinAt hn2 (a + s) α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδη : δ ≤ (k : ℝ) ^ 2 * η / 2 := hδ.2.le.trans (min_le_right _ _)
  set ρδ := Rqc.mixId δ ρ₀ with hρδ
  have hpdδ : ρδ.PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith)
  have htrδ : ρδ.trace.re = 1 := Rqc.re_trace_mixId hρ₀.2 δ
  -- the starting state of the engine: `a` gates applied to the mixture
  set ρ := annChan (r + 1) (r' + 1) α a ρδ with hρdef
  have hpd : ρ.PosDef := posDef_annChan _ _ α hn2 a hpdδ
  have htr : ρ.trace.re = 1 := by rw [hρdef, trace_annChan _ _ α hn2]; exact htrδ
  have htraj : ∀ t, annChan (r + 1) (r' + 1) α t ρ = annChan (r + 1) (r' + 1) α (a + t) ρδ := fun t => by
    rw [hρdef, annChan_add]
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
  have hw : ∀ t : ℕ, ∀ (v : Fin n ≃ Fin n) (i : Fin (n / arbEll n q k θ - 1)),
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) (r + 1) (r' + 1) α)) *
        annChan (r + 1) (r' + 1) α (a + t) ρδ).trace.re ≤ w₀ + δ := by
    intro t v i
    have hℓ : 1 ≤ arbEll n q k θ := one_le_arbEll hq hk hn2 hθ hθ2
    have hi : (i : ℕ) + 1 < n / arbEll n q k θ := by have := i.2; omega
    have hcard := (card_blockSitesV v hℓ hi).1
    set P := 1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) (r + 1) (r' + 1) α)
    set Ψ := annChan (n := n) (q := q) (r + 1) (r' + 1) α (a + t) with hΨ
    have hsplit : Ψ (Rqc.mixId δ ρ₀) = (1 - δ) • Ψ ρ₀ +
        (δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α)) • Ψ 1 := by
      rw [Rqc.mixId, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    have hA : (P * Ψ ρ₀).trace.re ≤ w₀ := hpw t _ hcard α ρ₀ hρ₀ hQ
    have hB : (P * Ψ 1).trace.re ≤ Fintype.card (PReg n q (r + 1) (r' + 1) × α) := by
      refine (re_trace_one_sub_regionPairKerProj_mul_le _
        (posSemidef_annChan _ _ α _ PosSemidef.one)).trans ?_
      rw [trace_annChan _ _ α hn2, trace_one, Complex.natCast_re]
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
  have hglue : ∀ v : Fin n ≃ Fin n, IndepGlueV (r + 1) (r' + 1) α (arbEll n q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α))
      (fun i => regionIndepCE (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) (r + 1) (r' + 1) α))
      (midTmin k θ / 8) := by
    intro v σ hσ hσtr
    have hb₀ := indepBridge_regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α
    rw [IndepBridge] at hb₀
    have hb : ∀ i : Fin (n / arbEll n q k θ - 1),
        regionIndepCE (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) (r + 1) (r' + 1) α) =
          latIndepCE (r + 1) (r' + 1) α (blockSitesV v (arbEll n q k θ) i) := fun i =>
      indepBridge_regionMixedEquiv (q := q) _ (r + 1) (r' + 1) α
    simp only [hb₀, hb]
    exact hglueI v α σ hσ hσtr
  -- the constants
  obtain ⟨hβ0, hβ1⟩ := annQ_betaTot_le (n := n) hq hk hn2 hθ (by linarith [hδ.1] : 0 ≤ w₀ + δ) hwt
  have hA0 : 0 ≤ annA n q k Δ θ := annA_nonneg hq (by omega) hΔ
  have hNs : (1 + annA n q k Δ θ) * arbLam n q k θ ≤ (s : ℝ) :=
    le_trans le_annNord (by exact_mod_cast hs)
  -- the engine
  have key := heng (r + 1) (r' + 1) hpk (annA n q k Δ θ) (annA n q k Δ θ) _ hA0 le_rfl hβ0 α ρ hpd htr s hNs
    (fun t _ => by
      have hσ := posDef_annChan _ _ α hn2 t hpd
      have hσtr : (annChan (r + 1) (r' + 1) α t ρ).trace.re = 1 := by rw [trace_annChan _ _ α hn2]; exact htr
      refine annQ_static_le hq hk hn2 hθ hθ2 hΔ hgap hav (by omega) (by omega) hpk (hglue) hσ hσtr ?_
      intro v i
      rw [htraj]
      exact hw t v i)
  show Rqc.Drel (annChan (r + 1) (r' + 1) α (a + s) ρδ)
    (haarCE (r + 1) (r' + 1) α (annChan (r + 1) (r' + 1) α (a + s) ρδ)) ≤ _
  rw [← htraj]
  linarith

end StrongKDesign

end
