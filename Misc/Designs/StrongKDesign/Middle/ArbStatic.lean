import Designs.Strong.Additive.HigherMoments.Criteria.OneState
import Designs.KCopies.Step2GatesToRegion.VirtualPairs
import Misc.Designs.StrongKDesign.Middle.SweepBrickwork
import Misc.Designs.StrongKDesign.Tools.SweepProductionJS
import Designs.Strong.Additive.HigherMoments.Criteria.Definitions

/-!
# Per-window bounds for arbitrary `g`-sweeps: superseded part

The part of `Designs/Strong/Additive/HigherMoments/Criteria/OneState.lean` that the main line does not use.

## Main declarations

* **`winBlk_arb`**, **`winCoh_arb`**: the per-window block and single-region bounds (`WinBlk`, `WinCoh`).
* **`winBound_small`** (`n < 2ℓ`, every sector) and **`winBound_large`** (`2ℓ ≤ n`, given the gluing bound
  `hglue` along every virtual order): the per-window bounds `WinBound` on `D(ρ'‖E ρ')`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ : ℝ}

/-! ## Per-window bounds -/

section Window

/-- The gate sum of a `g`-sweep times `2 K4`: `2 K4 Σ_m D(ρ'‖E_{B_m} ρ') ≤ 2 K4 P (S(ρ') − S(ρ))`. -/
private theorem vEdgeSum_chanList_le (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {p p' : ℕ} (hpk : p + p' ≤ k)
    {B : List (Edge n)} (hB : IsGSweep g B) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    vEdgeSum p p' α (hVP B hB.1).some.v (chanList p p' α B ρ) ≤
      2 * arbK4 q k Δ * arbPsweep q k g * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  have hρ' := posDef_chanList p p' α B hρ
  have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have h1 := sum_Drel_vEdge_le p p' α hq hΔ hgap hpk (hVP B hB.1).some hρ' htr'
  have h2 := sum_Drel_gateSweep_le_vnEntropy p p' α hq hpk hB hρ htr
  have hK : 0 ≤ 2 * arbK4 q k Δ := by linarith [arbK4_ge_four (k := k) hq hΔ]
  calc _ ≤ _ := h1
    _ ≤ 2 * arbK4 q k Δ * (sweepConstJSLog g ((q : ℝ) ^ (4 * k)) *
          (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ)) := mul_le_mul_of_nonneg_left h2 hK
    _ = _ := by
        rw [show sweepConstJSLog g ((q : ℝ) ^ (4 * k)) = arbPsweep q k g from sweepConstJSLog_pow g q k]; ring

/-- Blocks of the virtual order chosen by `hVP`, after a `g`-sweep. -/
private theorem sum_blocksV_chanList_le (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {p p' : ℕ} (hpk : p + p' ≤ k) {B : List (Edge n)} (hB : IsGSweep g B)
    (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ i : Fin (n / arbEll n q k θ - 1), Rqc.Drel (chanList p p' α B ρ)
        (regionCE p p' α (blockSitesV (hVP B hB.1).some.v (arbEll n q k θ) i) (chanList p p' α B ρ)) ≤
      2 * arbA0 n q k g Δ θ * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  have hρ' := posDef_chanList p p' α B hρ
  have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have h1 := sum_Drel_regionCE_blocksV_le p p' α hq hk hn2 hθ hθ2 hΔ hgap hpk (hVP B hB.1).some.v hρ' htr'
  have h2 := vEdgeSum_chanList_le hVP (by omega) hΔ hgap hpk hB α hρ htr
  have hK : 0 ≤ 2 * arbKblk n q k Δ θ := by linarith [arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans (le_of_eq ?_))
  unfold arbA0
  ring

/-- **Per-window block bound**: after every `g`-sweep `B`, for the virtual order of a virtual path of `B`,
`Σ_i D(ρ'‖E_{blockSitesV v ℓ i} ρ') ≤ 2 a0 (S(ρ') − S(ρ))`, `ρ' = chanList B ρ`, every sector. -/
theorem winBlk_arb (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {p p' : ℕ} (hpk : p + p' ≤ k) :
    WinBlk n q g p p' (arbEll n q k θ) (2 * arbA0 n q k g Δ θ) := fun B hB =>
  ⟨(hVP B hB.1).some.v, fun α _ _ _ hρ htr =>
    sum_blocksV_chanList_le hVP hq hk hn2 hθ hθ2 hΔ hgap hpk hB α hρ htr⟩

/-- **Per-window single-region bound**: after every `g`-sweep `B`, for the virtual order of a virtual path of `B`
and `2 ≤ b ≤ 3ℓ`, `b ≤ n`: `D(ρ'‖E_{pathSitesV v 0 b} ρ') ≤ a0 (S(ρ') − S(ρ))`, every sector. -/
theorem winCoh_arb (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 2 ≤ q) (_hk : 1 ≤ k) (_hn2 : 2 ≤ n) (_hθ : 0 < θ) (_hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {p p' : ℕ} (hpk : p + p' ≤ k) {b : ℕ} (hb : 2 ≤ b)
    (hbℓ : b ≤ 3 * arbEll n q k θ) (hbn : b ≤ n) :
    WinCoh n q g p p' b (arbA0 n q k g Δ θ) := fun B hB =>
  ⟨(hVP B hB.1).some.v, fun α _ _ ρ hρ htr => by
    have hρ' := posDef_chanList p p' α B hρ
    have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
    have h1 := Drel_pathSitesV_le p p' α hq hΔ hgap hpk (hVP B hB.1).some.v hb hbℓ hbn hρ' htr'
    have h2 := vEdgeSum_chanList_le hVP (by omega) hΔ hgap hpk hB α hρ htr
    have hK : 0 ≤ arbKblk n q k Δ θ := le_trans (by norm_num) (arbKblk_ge_four hq hΔ)
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans (le_of_eq ?_))
    unfold arbA0
    ring⟩

/-- **Per-window bound on a small system** (`n < 2ℓ`, every sector): the whole order `v` is one block, so
`D(ρ'‖E ρ') ≤ a0 (S(ρ') − S(ρ))` after every `g`-sweep. -/
theorem winBound_small (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : n < 2 * arbEll n q k θ) {p p' : ℕ} (hpk : p + p' ≤ k) :
    WinBound n q g p p' (arbA0 n q k g Δ θ) 0 := fun B hB α _ _ ρ hρ htr => by
  obtain ⟨v, hv⟩ := winCoh_arb (g := g) hVP hq hk hn2 hθ hθ2 hΔ hgap hpk (b := n) hn2 (by omega) le_rfl B hB
  rw [haarCE_eq_regionCE_univ, ← pathSitesV_zero_full v, add_zero]
  exact hv α ρ hρ htr

/-- **Per-window bound on a large system** (`2ℓ ≤ n`), given the gluing bound `hglue` along every virtual order
(Lemma 4.4; ordinary sectors in the application): `D(ρ'‖E ρ') ≤ 2 a0 (S(ρ') − S(ρ)) + tmin/16` after every
`g`-sweep. -/
theorem winBound_large (hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B))
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (_hn : 2 * arbEll n q k θ ≤ n) {p p' : ℕ}
    (hpk : p + p' ≤ k)
    (hglue : ∀ (v : Fin n ≃ Fin n) (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel ρ (haarCE p p' α ρ) ≤ ∑ i : Fin (n / arbEll n q k θ - 1),
        Rqc.Drel ρ (regionCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 16) :
    WinBound n q g p p' (2 * arbA0 n q k g Δ θ) (midTmin k θ / 16) := fun B hB α _ _ ρ hρ htr => by
  have hρ' := posDef_chanList p p' α B hρ
  have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have h1 := hglue (hVP B hB.1).some.v α (chanList p p' α B ρ) hρ' htr'
  have h2 := sum_blocksV_chanList_le hVP hq hk hn2 hθ hθ2 hΔ hgap hpk hB α hρ htr
  linarith

end Window

end StrongKDesign
