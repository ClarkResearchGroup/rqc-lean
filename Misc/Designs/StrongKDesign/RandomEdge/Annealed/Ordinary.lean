import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Engine

/-!
# The annealed middle theorem: static bounds averaged over orders, ordinary sectors

Notation of `Misc/Designs/StrongKDesign/RandomEdge/Annealed/Base.lean`. Every static bound of the g-sweep work holds
along an arbitrary
order `v` of the sites; `vAvg` picks, for each state, an order whose virtual pairs carry at most the average
entropy production `g`. This turns the static bounds into the form `x ≤ c g + β` that `annEngine` consumes.

* `Drel_pathSitesV_le_prefix`: Lemma 4.3 on the first `b` sites of `v`, with the sum over the first `b − 1`
  virtual pairs only;
* `regionStat_ann`: for every state some `v` has `D(ρ‖F_{first 2ℓ sites of v} ρ) ≤ Kblk (2ℓ − 1) g(ρ)`;
* `secLeI_ordinary`: ordinary sectors `(p, 0)`, `(0, p')` on a large system (`2ℓ ≤ n`): additive gluing along `v`
  gives `x ≤ 2 Kblk (n − 1) g + tmin/16`, hence `x ≤ tmin` after `annNord` further gates;
* `secLeI_small`: every sector on a small system (`n < 2ℓ`): `x ≤ Kblk (n − 1) g`, hence `x ≤ tmin/2`.

## Main results

* `Drel_pathSitesV_le_prefix`, `regionStat_ann`, `secLeI_ordinary`, `secLeI_small`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **Lemma 4.3 on the first `b` sites of `v`, prefix form**: for `2 ≤ b ≤ 3ℓ`, `b ≤ n` (`ℓ = arbEll`),
`D(ρ‖E_{pathSitesV v 0 b} ρ) ≤ arbKblk · Σ_{j < b − 1} D(ρ‖E_{(v j, v (j+1))} ρ)`. -/
theorem Drel_pathSitesV_le_prefix (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {p p' : ℕ}
    (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {b : ℕ} (hb : 2 ≤ b) (hbℓ : b ≤ 3 * arbEll n q k θ) (hbn : b ≤ n)
    {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV v 0 b) ρ) ≤
      arbKblk n q k Δ θ * ∑ j ∈ Finset.range (b - 1), vEdgeDrel p p' α v ρ j := by
  rw [regionCE_pathSitesV_eq_blockTwirl p p' α v (Nat.zero_le b) hbn]
  have h := Drel_blockTwirl_vInterval_le p p' α v (k := k) (ℓ := arbEll n q k θ) (by omega) hΔ hgap hpk
    (show 0 + (b - 0) ≤ n by omega) (by omega) (by omega) hρ htr
  rw [show 0 + (b - 0) - 1 = b - 1 by omega, ← Finset.range_eq_Ico] at h
  exact h

/-- **The region bound averaged over orders**: on a large system, for every state some order `v` has
`D(ρ‖F_{pathSitesV v 0 (2ℓ)} ρ) ≤ annA0 · g(ρ)`, `annA0 = Kblk (2ℓ − 1)`. -/
theorem regionStat_ann (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : 2 * arbEll n q k θ ≤ n) {p p' : ℕ} (hpk : p + p' ≤ k)
    (α : Type) [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∃ v : Fin n ≃ Fin n, Rqc.Drel ρ (regionCE p p' α (pathSitesV v 0 (2 * arbEll n q k θ)) ρ) ≤
      annA0 n q k Δ θ * gAvg p p' α ρ := by
  have hℓ := one_le_arbEll hq hk hn2 hθ hθ2
  obtain ⟨v, hv⟩ := vAvg hn2 p p' α ρ (2 * arbEll n q k θ) (by omega) hn
  refine ⟨v, (Drel_pathSitesV_le_prefix (θ := θ) hq hΔ hgap hpk v (by omega) (by omega) hn hρ htr).trans ?_⟩
  have hK : 0 ≤ arbKblk n q k Δ θ := le_trans (by norm_num) (arbKblk_ge_four hq hΔ)
  refine (mul_le_mul_of_nonneg_left hv hK).trans (le_of_eq ?_)
  rw [annA0]
  push_cast
  ring

/-- **Ordinary sectors on a large system**: for `p = 0` or `p' = 0`, after any `a` gates and `s ≥ annNord`
further gates, `D(Φ^{a+s}ρ‖E Φ^{a+s}ρ) ≤ tmin`. -/
theorem secLeI_ordinary (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : 2 * arbEll n q k θ ≤ n) {p p' : ℕ} (hs0 : p = 0 ∨ p' = 0)
    (hpk : p + p' ≤ k) (a : ℕ) {s : ℕ} (hs : annNord n q k Δ θ ≤ s) :
    SecLeI n q p p' (a + s) (midTmin k θ) := by
  intro α _ _ ρ0 hρ0 hpd0
  set ρ := annChan p p' α a ρ0 with hρdef
  have hρpd : ρ.PosDef := posDef_annChan p p' α hn2 a hpd0
  have hρtr : ρ.trace.re = 1 := by rw [hρdef, trace_annChan p p' α hn2]; exact hρ0.2
  rw [annChan_add]
  have ht := midTmin_pos (k := k) hθ
  have hK4 := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hc : 0 ≤ 2 * arbKblk n q k Δ θ * ((n : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hN : (1 + annA n q k Δ θ) * arbLam n q k θ ≤ s := le_annNord.trans (by exact_mod_cast hs)
  have heng := annEngine hq hk hn2 hθ hθ2 p p' hpk _ _ _ hc (two_mul_le_annA hq (by omega) hΔ)
    (by positivity : 0 ≤ midTmin k θ / 16) α ρ hρpd hρtr s hN ?_
  · linarith
  intro s' _
  set σ := annChan p p' α s' ρ with hσdef
  have hσpd : σ.PosDef := posDef_annChan p p' α hn2 s' hρpd
  have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_annChan p p' α hn2]; exact hρtr
  obtain ⟨v, hv⟩ := vAvg hn2 p p' α σ n (by omega) le_rfl
  have h1 := Drel_haarCE_le_sum_blocksV_arbEll v hq hk hn2 hθ hθ2 hn p p' hs0 hpk α hσpd hσtr
  have h2 := sum_Drel_regionCE_blocksV_le p p' α hq hk hn2 hθ hθ2 hΔ hgap hpk v hσpd hσtr
  rw [vEdgeSum_eq_sum_range] at h2
  have h3 := mul_le_mul_of_nonneg_left hv (by linarith : (0 : ℝ) ≤ 2 * arbKblk n q k Δ θ)
  have e : 2 * arbKblk n q k Δ θ * (((n : ℝ) - 1) * gAvg p p' α σ) =
      2 * arbKblk n q k Δ θ * ((n : ℝ) - 1) * gAvg p p' α σ := by ring
  linarith

/-- **Small system, every sector**: for `n < 2ℓ`, after any `a` gates and `s ≥ annNord` further gates,
`D(Φ^{a+s}ρ‖E Φ^{a+s}ρ) ≤ tmin / 2`. -/
theorem secLeI_small (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : n < 2 * arbEll n q k θ) {p p' : ℕ} (hpk : p + p' ≤ k)
    (a : ℕ) {s : ℕ} (hs : annNord n q k Δ θ ≤ s) :
    SecLeI n q p p' (a + s) (midTmin k θ / 2) := by
  intro α _ _ ρ0 hρ0 hpd0
  set ρ := annChan p p' α a ρ0 with hρdef
  have hρpd : ρ.PosDef := posDef_annChan p p' α hn2 a hpd0
  have hρtr : ρ.trace.re = 1 := by rw [hρdef, trace_annChan p p' α hn2]; exact hρ0.2
  rw [annChan_add]
  have hK4 := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hc : 0 ≤ arbKblk n q k Δ θ * ((n : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  have hN : (1 + annA n q k Δ θ) * arbLam n q k θ ≤ s := le_annNord.trans (by exact_mod_cast hs)
  have heng := annEngine hq hk hn2 hθ hθ2 p p' hpk _ _ 0 hc (kblk_mul_le_annA hq (by omega) hΔ) le_rfl
    α ρ hρpd hρtr s hN ?_
  · linarith
  intro s' _
  set σ := annChan p p' α s' ρ with hσdef
  have hσpd : σ.PosDef := posDef_annChan p p' α hn2 s' hρpd
  have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_annChan p p' α hn2]; exact hρtr
  obtain ⟨v, hv⟩ := vAvg hn2 p p' α σ n (by omega) le_rfl
  have h1 := Drel_pathSitesV_le_prefix hq hΔ hgap hpk v hn2 (by omega : n ≤ 3 * arbEll n q k θ) le_rfl
    hσpd hσtr
  rw [pathSitesV_zero_full, ← haarCE_eq_regionCE_univ p p' α] at h1
  have h3 := mul_le_mul_of_nonneg_left hv (by linarith : (0 : ℝ) ≤ arbKblk n q k Δ θ)
  have e : arbKblk n q k Δ θ * (((n : ℝ) - 1) * gAvg p p' α σ) =
      arbKblk n q k Δ θ * ((n : ℝ) - 1) * gAvg p p' α σ := by ring
  linarith

end StrongKDesign
