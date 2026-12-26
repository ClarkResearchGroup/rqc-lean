import Designs.KCopies.Pairs.Sectors
import RqcLean.Entropy.Pinching.BlockSum
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.KCopies.Pairs.PairInsertion
import Designs.KCopies.Pairs.Pinching
import Misc.Designs.StrongKDesign.Brickwork.Middle.Cor45
import Misc.Designs.StrongKDesign.Brickwork.Middle.Reduction
import Misc.Designs.StrongKDesign.Brickwork.Middle.Snake
import Misc.Designs.StrongKDesign.Middle.PathBlock
import Misc.Designs.StrongKDesign.Middle.Recursion
import Misc.Designs.StrongKDesign.MiddleConst
import Misc.Designs.StrongKDesign.MiddleConstStatement
import Misc.Designs.StrongKDesign.PairLevels.SectorLemmas

/-!
# The induction on `min(p, p')` (Eisert §6) and `MiddleBrickwork` with explicit constants: superseded part

The part of `Designs/KCopies/Pairs/Sectors.lean` that the main line does not use.

## Main declarations

* `CohLe` — Lemma 6.2 after the block twirl `F`; `cohLe_of_localProj` derives it from the local pairing projection
  `R = P_B` (`P ≤ R`, `R` central for `F`) and the weight bound `q_B ≤ τ` of Lemma 5.2
  (`mixedInputs_coherence_etaMid`, `Designs/KCopies/Pairs/PairBridge.lean`).
* `Drel_brickState_le_large_nord`: Cor 4.5 in the ordinary sectors after `midNord` sweeps;
* `secLe_step`: Steps 2–3 of Eisert's proof, one level of the induction;
* **`secLe_level`**, **`entropyLe_mixed`**: the induction;
* `MixedInputs`: the inputs of Eisert §5–6 (`PairCentral`, `QSecLe`, `CohLe`), required only after the prefix `W` (with
  `m(ν_W) ≤ η θ`) and at least `midNord` sweeps;
* **`middleBrickwork_of_inputs`**, **`middleBrickwork_explicit`**: `MiddleBrickwork L D q k (Nmid L D q k Δ) η`
  (resp. `η = etaMid L D q k`) from `0 < Δ`, `PathGapGe q k Δ` and `MixedInputs`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## Definitions -/

section DefsGrid

variable {L D q : ℕ}

/-- **Hypothesis form of Eisert Lemma 6.2 after the block twirl.** For the region twirl `F` of the snake positions
`[0, b)`, every finite reference `α` and every positive definite state `ρ`, the coherence of `F Φρ` between the
paired sector and its complement is at most `t`: `D(F Φρ‖Z F Φρ) ≤ t`, `Z` the pinching by `P = pairProj`. -/
def CohLe (L D q r r' b : ℕ) (l : List (Edge (L ^ D))) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α) → ρ.PosDef →
      Rqc.Drel (regionCE (r + 1) (r' + 1) α (pathSites L D 0 b) (chanList (r + 1) (r' + 1) α l ρ))
        (Rqc.pinch (pairProj r r' α)
          (regionCE (r + 1) (r' + 1) α (pathSites L D 0 b) (chanList (r + 1) (r' + 1) α l ρ))) ≤ t

theorem CohLe.mono {r r' b : ℕ} {l : List (Edge (L ^ D))} {t t' : ℝ} (h : CohLe L D q r r' b l t)
    (ht : t ≤ t') : CohLe L D q r r' b l t' :=
  fun α _ _ ρ hρ hpd => (h α ρ hρ hpd).trans ht

end DefsGrid

/-! ## Lemma 6.2 from the local pairing projection -/

section Coherence

variable {L D q : ℕ}

/-- **`CohLe` from Eisert Lemma 6.2.** Suppose that for every reference `α` there is an orthogonal projection `R`
(the local pairing projection `P_B` of the block) with `P R = P` (Eisert (6.8)) that commutes with every output of
the block twirl `F` (`P_B` is central in the fixed algebra of `F`), and that the weight `q_B = re tr(F Φρ (R − P))`
is at most `τ ≤ 1/2` for every positive definite input state (Eisert (6.10), from Lemma 5.2). If `h(τ) ≤ t`, then
`CohLe L D q r r' b l t`. -/
theorem cohLe_of_localProj {r r' b : ℕ} {l : List (Edge (L ^ D))} {t τ : ℝ} (hτ : τ ≤ 1 / 2)
    (hτt : Real.binEntropy τ ≤ t)
    (R : ∀ (α : Type) [Fintype α] [DecidableEq α],
      Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ)
    (hRh : ∀ (α : Type) [Fintype α] [DecidableEq α], (R α)ᴴ = R α)
    (hRR : ∀ (α : Type) [Fintype α] [DecidableEq α], R α * R α = R α)
    (hPR : ∀ (α : Type) [Fintype α] [DecidableEq α], pairProj r r' α * R α = pairProj r r' α)
    (hFR : ∀ (α : Type) [Fintype α] [DecidableEq α]
      (X : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ),
      regionCE (r + 1) (r' + 1) α (pathSites L D 0 b) X * R α = R α * regionCE (r + 1) (r' + 1) α (pathSites L D 0 b) X)
    (hw : ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ),
      ρ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α) → ρ.PosDef →
        (regionCE (r + 1) (r' + 1) α (pathSites L D 0 b) (chanList (r + 1) (r' + 1) α l ρ) *
          (R α - pairProj r r' α)).trace.re ≤ τ) :
    CohLe L D q r r' b l t := by
  intro α _ _ ρ hρ hpd
  have h := Drel_pinch_le_binEntropy_of_block (isCondExp_regionCE (r + 1) (r' + 1) α (pathSites L D 0 b))
    (conjTranspose_pairProj α) (pairProj_mul_self α) (hRh α) (hRR α) (hPR α) (posDef_chanList _ _ α l hpd)
    (by rw [trace_chanList]; exact hρ.2) (hFR α _) (hw α ρ hρ hpd) hτ
  exact h.trans hτt

end Coherence

/-! ## Cor 4.5 in the ordinary sectors after `midNord` sweeps -/

section Ordinary

variable {L D q k : ℕ} {Δ θ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Eisert Cor 4.5, ordinary sector, large system, after `midNord` sweeps.** As `Drel_brickState_le_large`, with
`N ≥ midNord` in place of `N ≥ Nmid`. `Δ` bounds the path gap for paths of ALL lengths. The sweep constant
`midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon
divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ`
(`Rqc.Drel_le_log_mul_qjs`). -/
theorem Drel_brickState_le_large_nord (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D)
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {N : ℕ}
    (hN : midNord L D q k Δ θ ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ midTmin k θ := by
  set x : ℕ → ℝ := fun s => Rqc.Drel (brickState p p' α σ ρ s) (haarCE p p' α (brickState p p' α σ ρ s))
  set τ : ℕ → ℝ := fun s => edgeSum p p' α (brickState p p' α σ ρ (s + 1))
  have hpd := posDef_brickState p p' α σ hρ
  have htrs : ∀ s, (brickState p p' α σ ρ s).trace.re = 1 := fun s => by rw [trace_brickState]; exact htr
  have hsweep : ∀ s < N, τ s ≤ midPsweep D q k * (x s - x (s + 1)) := fun s _ =>
    edgeSum_le_midPsweep_mul p p' α hL (by omega) hpk hσ hρ htr s
  have hmono : ∀ s < N, x (s + 1) ≤ x s := by
    intro s hs
    have h1 := hsweep s hs
    have h2 : 0 ≤ τ s := edgeSum_nonneg p p' α (hpd (s + 1)) (htrs (s + 1))
    have hP := midPsweep_pos (k := k) (by omega : 1 ≤ q) hD
    by_contra hc
    have : midPsweep D q k * (x s - x (s + 1)) < 0 := mul_neg_of_pos_of_neg hP (by linarith)
    linarith
  have hglue : ∀ s < N, x (s + 1) ≤ 2 * midKblk L D q k Δ θ * τ s + midTmin k θ / 16 := fun s _ =>
    Drel_haarCE_le_edgeSum_large p p' α hq hk hL hD hθ hθ2 hΔ hgap hn hs hpk (hpd (s + 1)) (htrs (s + 1))
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd 0).posSemidef ((isCondExp_haarCE p p' α).posDef (hpd 0)) (htrs 0)
    (by rw [(isCondExp_haarCE p p' α).trace]; exact htrs 0)
  have hxI : x 0 ≤ 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q := by
    have h := Drel_haarCE_le_index p p' α (by omega : 1 ≤ q) (hpd 0) (htrs 0)
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hm : ((L ^ D * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (L : ℝ) ^ D := by
      have : L ^ D * (p + p') ≤ k * L ^ D := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hpk
      exact_mod_cast this
    refine h.trans ?_
    nlinarith
  have hK0 : 0 ≤ midKblk L D q k Δ θ := le_trans (by norm_num) (midKblk_ge_four hq hΔ)
  have ht := midTmin_pos (k := k) hθ
  have hN' : (1 + midA L D q k Δ θ) * midLam L D q k θ ≤ N := le_trans le_midNord (by exact_mod_cast hN)
  have hstep : ∀ s < N, x (s + 1) ≤ midA L D q k Δ θ * (x s - x (s + 1)) + midTmin k θ / 16 := fun s hs =>
    midStep_large hK0 le_rfl midPsweep_nonneg le_rfl (hmono s hs) (hglue s hs) (hsweep s hs)
  have hA0 : 0 ≤ midA L D q k Δ θ := le_trans (midA0_nonneg hq hΔ) (midA0_le_midA hq hΔ)
  have := midRec_le_half hq hk hL hD hθ hθ2 hA0 le_rfl (by linarith) hx0 hxI hN' hstep
  linarith

/-- The ordinary-sector bound in `SecLe` form, after any prefix `l` and `s ≥ midNord` sweeps. -/
theorem secLe_ordinary (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D)
    {p p' : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (l : List (Edge (L ^ D))) {s : ℕ} (hN : midNord L D q k Δ θ ≤ s) :
    SecLe (L ^ D) q p p' (l ++ brickwork L D (2 * D * s) σ) (midTmin k θ) := by
  intro α _ _ ρ hρ hpd
  rw [chanList_append]
  exact Drel_brickState_le_large_nord p p' α hq hk hL hD hθ hθ2 hΔ hgap hn hs hpk hσ hN
    (posDef_chanList p p' α l hpd) (by rw [trace_chanList]; exact hρ.2)

end Ordinary

/-! ## Steps 2–3: one level of the induction -/

section Step

variable {L D q k : ℕ} {Δ θ : ℝ}

/-- **One level of Eisert's induction (Steps 2–3 of the proof of Theorem 2.2, eqs. (6.12)–(6.15)).** Let
`p = r + 1`, `p' = r' + 1`, `p + p' ≤ k`, on a large system (`2ℓ ≤ n`, `ℓ = midEll`), with `PathGapGe q k Δ`, `Δ > 0`
(paths of ALL lengths), `PairCentral`, and a target `t ≥ midTmin`. Suppose that from `N₁` sweeps on (after the prefix
`l`) the lower sector `(r, r')` and the `Q` sector are within `t/4` and the coherence after the block twirl of the
first `2ℓ` snake positions is at most `t/4`. Then after `N ≥ N₁ + midNq` sweeps the sector `(p, p')` is within `t`.
The rate is `midA0 = midKblk · midPsweep`; `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma
4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison
`D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem secLe_step (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D) {r r' : ℕ} (hpk : r + r' + 2 ≤ k)
    {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (l : List (Edge (L ^ D))) {t : ℝ} (ht : midTmin k θ ≤ t)
    (hcent : PairCentral (L ^ D) q r r') {N₁ : ℕ}
    (hlow : ∀ s, N₁ ≤ s → SecLe (L ^ D) q r r' (l ++ brickwork L D (2 * D * s) σ) (t / 4))
    (hQ : ∀ s, N₁ ≤ s → QSecLe (L ^ D) q r r' (l ++ brickwork L D (2 * D * s) σ) (t / 4))
    (hcoh : ∀ s, N₁ ≤ s → CohLe L D q r r' (2 * midEll L D q k θ) (l ++ brickwork L D (2 * D * s) σ) (t / 4))
    {N : ℕ} (hN : N₁ + midNq L D q k Δ θ ≤ N) :
    SecLe (L ^ D) q (r + 1) (r' + 1) (l ++ brickwork L D (2 * D * N) σ) t := by
  intro α _ _ ρ0 hρ0 hpd0
  have htm := midTmin_pos (k := k) hθ
  have ht0 : 0 < t := lt_of_lt_of_le htm ht
  have hpk' : r + 1 + (r' + 1) ≤ k := by omega
  set ℓ := midEll L D q k θ with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_midEll hq hk hL hD hθ hθ2
  set ρ := chanList (r + 1) (r' + 1) α l ρ0 with hρdef
  have hρpd : ρ.PosDef := posDef_chanList _ _ α l hpd0
  have hρtr : ρ.trace.re = 1 := by rw [hρdef, trace_chanList]; exact hρ0.2
  have hst : ∀ s, chanList (r + 1) (r' + 1) α (l ++ brickwork L D (2 * D * s) σ) ρ0 =
      brickState (r + 1) (r' + 1) α σ ρ s := fun s => by rw [chanList_append]; rfl
  have hpd := posDef_brickState (r + 1) (r' + 1) α σ hρpd
  have htrs : ∀ s, (brickState (r + 1) (r' + 1) α σ ρ s).trace.re = 1 := fun s => by
    rw [trace_brickState]; exact hρtr
  -- the maps
  set F := regionCE (q := q) (r + 1) (r' + 1) α (pathSites L D 0 (2 * ℓ)) with hFdef
  have hF : Rqc.IsCondExp F := isCondExp_regionCE (r + 1) (r' + 1) α _
  have hE := isCondExp_haarCE (n := L ^ D) (q := q) (r + 1) (r' + 1) α
  have hPh := conjTranspose_pairProj (n := L ^ D) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := L ^ D) (q := q) (r := r) (r' := r') α
  have hPc := inRepCommutant_pairProj (n := L ^ D) (q := q) (r := r) (r' := r') α
  have hZ := Rqc.isCondExp_pinch hPh hPP
  have hFP : F (pairProj r r' α) = pairProj r r' α := regionCE_pairProj α _
  have hFZ : ∀ X, Rqc.pinch (pairProj r r' α) (F X) = F (Rqc.pinch (pairProj r r' α) X) := fun X =>
    Rqc.pinch_map_of_fixed hF hFP X
  have hEZ : ∀ X, haarCE (r + 1) (r' + 1) α (Rqc.pinch (pairProj r r' α) X) = haarCE (r + 1) (r' + 1) α X :=
    fun X => haarCE_pinch hPP hPc (hcent α) X
  -- the per-sweep inequality
  set x : ℕ → ℝ := fun j => Rqc.Drel (brickState (r + 1) (r' + 1) α σ ρ (N₁ + j))
    (haarCE (r + 1) (r' + 1) α (brickState (r + 1) (r' + 1) α σ ρ (N₁ + j))) with hxdef
  have hK0 : 0 ≤ midKblk L D q k Δ θ := le_trans (by norm_num) (midKblk_ge_four hq hΔ)
  have hstep : ∀ j < N - N₁, x (j + 1) ≤ midA0 L D q k Δ θ * (x j - x (j + 1)) + t / 2 := by
    intro j _
    set s := N₁ + j + 1 with hs
    have hsx : x (j + 1) = Rqc.Drel (brickState (r + 1) (r' + 1) α σ ρ s)
        (haarCE (r + 1) (r' + 1) α (brickState (r + 1) (r' + 1) α σ ρ s)) := rfl
    have hdec := Rqc.Drel_le_add_pinch hE hF hZ hFZ hEZ (hpd s) (htrs s)
    -- Lemma 4.3 on the block of the first `2ℓ` snake positions
    have hblock : Rqc.Drel (brickState (r + 1) (r' + 1) α σ ρ s) (F (brickState (r + 1) (r' + 1) α σ ρ s)) ≤
        midKblk L D q k Δ θ * edgeSum (r + 1) (r' + 1) α (brickState (r + 1) (r' + 1) α σ ρ s) := by
      rw [hFdef, regionCE_pathSites_eq_blockTwirl (r + 1) (r' + 1) α (Nat.zero_le _) hn]
      have h1 := Drel_blockTwirl_snakeInterval_le (r + 1) (r' + 1) α (by omega : 1 ≤ q) hΔ hgap hpk'
        (a := 0) (b := 2 * ℓ - 0) (ℓ := ℓ) (by omega) (by omega) (by omega) (hpd s) (htrs s)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [edgeSum_eq_sum_range, ← Finset.range_eq_Ico]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) ?_
      intro j _ _
      exact snakeEdgeDrel_nonneg _ _ α (hpd s) (htrs s) j
    -- the coherence after the block twirl (Lemma 6.2)
    have hc := hcoh s (by omega) α ρ0 hρ0 hpd0
    rw [hst] at hc
    -- the pinched state (Step 1)
    have hz := Drel_pinch_chanList_le (l ++ brickwork L D (2 * D * s) σ) (by linarith) (hlow s (by omega))
      (hQ s (by omega)) α hρ0
    rw [hst] at hz
    -- Lemma 4.2 on the sweep
    have hsw := edgeSum_le_midPsweep_mul (r + 1) (r' + 1) α hL (by omega) hpk' hσ hρpd hρtr (N₁ + j)
    have hxj : x j = Rqc.Drel (brickState (r + 1) (r' + 1) α σ ρ (N₁ + j))
        (haarCE (r + 1) (r' + 1) α (brickState (r + 1) (r' + 1) α σ ρ (N₁ + j))) := rfl
    rw [← hxj, ← hs, ← hsx] at hsw
    rw [← hsx] at hdec
    have hmul := mul_le_mul_of_nonneg_left hsw hK0
    have hA0 : midA0 L D q k Δ θ = midKblk L D q k Δ θ * midPsweep D q k := rfl
    rw [hA0]
    nlinarith
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd _).posSemidef (hE.posDef (hpd _)) (htrs _)
    (by rw [hE.trace]; exact htrs _)
  have hxI : x 0 ≤ 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q := by
    have h := Drel_haarCE_le_index (r + 1) (r' + 1) α (by omega : 1 ≤ q) (hpd (N₁ + 0)) (htrs _)
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hm : ((L ^ D * (r + 1 + (r' + 1)) : ℕ) : ℝ) ≤ (k : ℝ) * (L : ℝ) ^ D := by
      have : L ^ D * (r + 1 + (r' + 1)) ≤ k * L ^ D := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hpk'
      exact_mod_cast this
    refine h.trans ?_
    nlinarith
  have hNq : (1 + midA0 L D q k Δ θ) * midLam L D q k θ ≤ (N - N₁ : ℕ) := le_of_midNq_le (by omega)
  have hrec := midRec_le_half hq hk hL hD hθ hθ2 (midA0_nonneg hq hΔ) le_rfl (by linarith) hx0 hxI hNq hstep
  have hNN : N₁ + (N - N₁) = N := by omega
  have hxN : x (N - N₁) = Rqc.Drel (brickState (r + 1) (r' + 1) α σ ρ N)
      (haarCE (r + 1) (r' + 1) α (brickState (r + 1) (r' + 1) α σ ρ N)) := by
    simp only [hxdef, hNN]
  rw [hst, ← hxN]
  linarith

end Step

/-! ## The induction on `min(p, p')` -/

section Induction

variable {L D q k : ℕ} {Δ θ : ℝ}

/-- **Eisert's induction on `min(p, p')`** (proof of Theorem 2.2), on a large system (`2ℓ ≤ n`). Under
`PathGapGe q k Δ`, `Δ > 0` (paths of ALL lengths), and, for every mixed sector `(r + 1, r' + 1)` with `r + r' + 2 ≤ k`,
`PairCentral`, the `Q`-sector bound and the coherence bound (target `midTmin`, from `midNord` sweeps on, after the
prefix `l`): every sector with `min(p, p') = m`, `p + p' ≤ k` is within `4^m · midTmin k θ` after
`midNord + m · midNq` sweeps. The rates contain `midPsweep`, which is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from
Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison
`D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem secLe_level (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (l : List (Edge (L ^ D)))
    (hcent : ∀ r r', r + r' + 2 ≤ k → PairCentral (L ^ D) q r r')
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      QSecLe (L ^ D) q r r' (l ++ brickwork L D (2 * D * s) σ) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      CohLe L D q r r' (2 * midEll L D q k θ) (l ++ brickwork L D (2 * D * s) σ) (midTmin k θ)) :
    ∀ m p p', min p p' = m → p + p' ≤ k → ∀ s, midNord L D q k Δ θ + m * midNq L D q k Δ θ ≤ s →
      SecLe (L ^ D) q p p' (l ++ brickwork L D (2 * D * s) σ) (4 ^ m * midTmin k θ) := by
  intro m
  induction m with
  | zero =>
    intro p p' hm hpk s hs
    rw [pow_zero, one_mul]
    exact secLe_ordinary hq hk hL hD hθ hθ2 hΔ hgap hn (by omega) hpk hσ l (by simpa using hs)
  | succ m ih =>
    intro p p' hm hpk s hs
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', p' = r' + 1 := ⟨p' - 1, by omega⟩
    have hmin : min r r' = m := by omega
    have htm := midTmin_pos (k := k) hθ
    have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have ht4 : 4 ^ (m + 1) * midTmin k θ / 4 = 4 ^ m * midTmin k θ := by rw [pow_succ]; ring
    have hle : midTmin k θ ≤ 4 ^ m * midTmin k θ := le_mul_of_one_le_left htm.le h4
    have hle' : midTmin k θ ≤ 4 ^ (m + 1) * midTmin k θ :=
      le_mul_of_one_le_left htm.le (one_le_pow₀ (by norm_num))
    have hs' : midNord L D q k Δ θ + m * midNq L D q k Δ θ + midNq L D q k Δ θ ≤ s := by
      rw [add_mul, one_mul] at hs
      omega
    refine secLe_step hq hk hL hD hθ hθ2 hΔ hgap hn (by omega) hσ l hle' (hcent r r' (by omega))
      (N₁ := midNord L D q k Δ θ + m * midNq L D q k Δ θ) ?_ ?_ ?_ hs'
    · intro s' hs'
      rw [ht4]
      exact ih r r' hmin (by omega) s' hs'
    · intro s' hs'
      rw [ht4]
      exact (hQ r r' (by omega) s' (by omega)).mono hle
    · intro s' hs'
      rw [ht4]
      exact (hcoh r r' (by omega) s' (by omega)).mono hle

/-- **The mixed sectors** (`p, p' ≥ 1`, `p + p' ≤ k`) on a large system, after `s ≥ Nmid` sweeps:
`EntropyLe (L^D) q p p' (l ++ brickwork L D (2Ds) σ) θ`, under the hypotheses of `secLe_level`. Here
`4^{min(p,p')} midTmin ≤ 4^{k/2} midTmin = 2θ²`. -/
theorem entropyLe_mixed (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (l : List (Edge (L ^ D)))
    (hcent : ∀ r r', r + r' + 2 ≤ k → PairCentral (L ^ D) q r r')
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      QSecLe (L ^ D) q r r' (l ++ brickwork L D (2 * D * s) σ) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      CohLe L D q r r' (2 * midEll L D q k θ) (l ++ brickwork L D (2 * D * s) σ) (midTmin k θ))
    {p p' : ℕ} (hpk : p + p' ≤ k) {s : ℕ} (hs : Nmid L D q k Δ θ ≤ s) :
    EntropyLe (L ^ D) q p p' (l ++ brickwork L D (2 * D * s) σ) θ := by
  have hmJ : min p p' ≤ midJ k := by unfold midJ; omega
  have hNs : midNord L D q k Δ θ + min p p' * midNq L D q k Δ θ ≤ s := by
    have := Nat.mul_le_mul_right (midNq L D q k Δ θ) hmJ
    unfold Nmid at hs
    omega
  have h := secLe_level hq hk hL hD hθ hθ2 hΔ hgap hn hσ l hcent hQ hcoh (min p p') p p' rfl hpk s hNs
  refine h.mono ?_
  have h4 : (4 : ℝ) ^ min p p' ≤ 4 ^ midJ k := pow_le_pow_right₀ (by norm_num) hmJ
  have htm := midTmin_pos (k := k) hθ
  have e : (4 : ℝ) ^ midJ k * midTmin k θ = 2 * θ ^ 2 := by
    unfold midTmin midT
    field_simp
  calc (4 : ℝ) ^ min p p' * midTmin k θ ≤ 4 ^ midJ k * midTmin k θ := mul_le_mul_of_nonneg_right h4 htm.le
    _ = 2 * θ ^ 2 := e

end Induction

/-! ## `MiddleBrickwork` with explicit constants (P12) -/

section Explicit

/-- **The inputs of Eisert §5–6** for every mixed sector `(r + 1, r' + 1)`, `r + r' + 2 ≤ k`, on a large system
(`2 midEll ≤ L^D`), after a prefix `W` with `m(ν_W) ≤ η θ` and `s ≥ midNord` brickwork sweeps in any brick order:
* `central`: `PairCentral` (Eisert (5.9), global form);
* `qsector`: Prop 5.4 for `Q`-supported inputs, target `midTmin k θ`
  (`Designs/Strong/Additive/HigherMoments/Criteria/LargeRegions.lean` reduces it, for positive definite inputs, to
  `IndepGlue`, `RegionMixedBridge` and the weight bound of Lemma 5.2; a density step passes to `Q`-supported inputs);
* `coherence`: Lemma 6.2 after the block twirl of the first `2 midEll` snake positions, target `midTmin k θ`
  (`cohLe_of_localProj` reduces it to the local pairing projection and Lemma 5.2).
The field `qsector` refers to `midNord L D q k Δ θ`, so it can only hold for a `Δ` that bounds the path gap: this
structure is meant to be discharged under `PathGapGe q k Δ`, which `mixedInputs_of_pathGap`
(`Designs/Strong/Additive/HigherMoments/Criteria/StartValues.lean`) does for `η = etaMid L D q k` and `0 < Δ`. -/
structure MixedInputs (L D q k : ℕ) (Δ : ℝ) (η : ℝ → ℝ) : Prop where
  central : ∀ r r', r + r' + 2 ≤ k → PairCentral (L ^ D) q r r'
  qsector : 1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
    ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)), MErrLe (q := q) W (η θ) →
    ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      QSecLe (L ^ D) q r r' (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ)
  coherence : 1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
    ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)), MErrLe (q := q) W (η θ) →
    ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      CohLe L D q r r' (2 * midEll L D q k θ) (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ)

variable {L D q k : ℕ} {Δ : ℝ}

/-- **`MiddleBrickwork` from the §5–6 inputs (P11 + P12).** With `PathGapGe q k Δ`, `Δ > 0` (`Δ` bounds the gap of
paths of ALL lengths) and `MixedInputs L D q k Δ η`: `MiddleBrickwork L D q k (Nmid L D q k Δ) η`. Small systems and
the ordinary sectors come from Cor 4.5 (`Designs/KCopies/Step2GatesToRegion/BlockAsRegion.lean`), the mixed sectors from
the induction `entropyLe_mixed`. The sweep constant `midPsweep` inside `Nmid` is `4 (5 + (104/5) k ln q) g²`
(`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the
logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem middleBrickwork_of_inputs (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (η : ℝ → ℝ)
    (hin : MixedInputs L D q k Δ η) : MiddleBrickwork L D q k (Nmid L D q k Δ) η := by
  refine middleBrickwork_of_entropy _ η ?_
  intro hD hL hq θ hθ hθ2 σ hσ s hs a W hW p p' hpk
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · have hp : p = 0 := by omega
    have hp' : p' = 0 := by omega
    subst hp hp'
    exact entropyLe_zero_sector (by omega) _ θ
  rcases Nat.lt_or_ge (L ^ D) (2 * midEll L D q k θ) with hn | hn
  · exact entropyLe_brickwork_small hq hk hL hD hθ hθ2 hΔ hgap hn hpk hσ hs _
  rcases Nat.eq_zero_or_pos p with hp | hp
  · exact entropyLe_brickwork_ordinary hq hk hL hD hθ hθ2 hΔ hgap hn (Or.inl hp) hpk hσ hs _
  rcases Nat.eq_zero_or_pos p' with hp' | hp'
  · exact entropyLe_brickwork_ordinary hq hk hL hD hθ hθ2 hΔ hgap hn (Or.inr hp') hpk hσ hs _
  exact entropyLe_mixed hq hk hL hD hθ hθ2 hΔ hgap hn hσ (List.ofFn W) hin.central
    (hin.qsector hD hL hq θ hθ hθ2 hn σ hσ a W hW) (hin.coherence hD hL hq θ hθ hθ2 hn σ hσ a W hW) hpk hs

/-- **`MiddleBrickwork` with the explicit constants of `MiddleConstStatement.lean`**: `N = Nmid L D q k Δ`,
`η = etaMid L D q k`, from `0 < Δ`, `PathGapGe q k Δ` (`Δ` bounds the gap of paths of ALL lengths) and the §5–6 inputs
`MixedInputs L D q k Δ (etaMid L D q k)`. No slack was added to `Nmid` or `etaMid`. The sweep constant `midPsweep`
inside `Nmid` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon
divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ`
(`Rqc.Drel_le_log_mul_qjs`). -/
theorem middleBrickwork_explicit (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hin : MixedInputs L D q k Δ (etaMid L D q k)) :
    MiddleBrickwork L D q k (Nmid L D q k Δ) (etaMid L D q k) :=
  middleBrickwork_of_inputs hΔ hgap _ hin

end Explicit

end StrongKDesign

end
