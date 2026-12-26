import Designs.Strong.Additive.HigherMoments.Criteria.Definitions
import Designs.Strong.Additive.HigherMoments.Criteria.PairConstants
import Designs.KCopies.Step4PairsAreRare.TwoDesign
import Misc.Designs.StrongKDesign.PairLevels.SectorLemmas

/-!
# Coherence (Eisert Lemma 6.2) for an arbitrary region

Brief `Notes/plans/ARB_BRIEF.md`, track T5. Lemma 6.2 bounds the coherence, between the paired sector and its
complement, of a state twirled over a region `B`. The proof uses only that `B` is a `Finset` of sites, so `B` is a
parameter (`CohLeR`) and may change from window to window. Eisert Lemma 5.2
(`pairWeightLe_of_parErrLe`) holds after every list that starts with the prefix `W`, which gives the bound for
every region of `2 arbEll` sites after `List.ofFn W ++ l`, for any `l`. The versions for the snake region of the
brickwork (`cohLe_of_localProj`, `cohLe_of_pairWeightLe`) are in `Misc/Designs/StrongKDesign/Middle/`.

## Main results

* `cohLeR_of_localProj`, `cohLeR_of_pairWeightLe_binEntropy`: Lemma 6.2 for the region `B`;
* **`cohLeR_of_pairWeightLe`**: `CohLeR` from `PairWeightLe` with `2√τ ≤ t`;
* `pairWeightLe_cohRegion_arb`: Lemma 5.2 for a region of `2 arbEll` sites after `List.ofFn W ++ l`, weight
  `midTmin k θ² / 4`;
* **`cohLeR_arb`**: `CohLeR n q r r' B (List.ofFn W ++ l) (midTmin k θ)` for every region `B` of `2 arbEll n q k θ`
  sites, every prefix `W` with `m(ν_W) ≤ etaArb n q k θ` and every list `l`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick Rqc Rqc.Weingarten

/-! ## The constant -/

section Const

variable {L D q k : ℕ} {θ : ℝ}

/-- **The coherence weight constant** (Eisert, Step 2 of Theorem 2.2): with `η = etaMid L D q k θ` the weight bound
`(k²/2)(q^{-4ℓ} + η)`, `ℓ = midEll L D q k θ`, is at most `midTmin k θ² / 4`, the `τ` of
`cohLeR_of_pairWeightLe` (`Misc/Designs/StrongKDesign/PairLevels/Coherence.lean`, `h(τ) ≤ 2√τ = midTmin`). -/
theorem coh_const_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ) ≤ midTmin k θ ^ 2 / 4 := by
  set X := (q : ℝ) ^ midEll L D q k θ with hXdef
  set t := midTmin k θ with htdef
  have ht0 : 0 < t := midTmin_pos hθ
  have h64 : 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D ≤ t * X := mul_le_midTmin_mul_pow_midEll hq hk hL hθ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ (L : ℝ) ^ D := two_le_pow_sites hL hD
  have hlog : 1 / 2 ≤ Real.log q := half_le_log_q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hX1 : 1 ≤ X := one_le_pow₀ hq1
  have hX0 : 0 < X := by linarith
  -- `t² / 4 ≥ θ⁴ / 4^k`
  have hj : (4 : ℝ) ^ midJ k * 4 ^ midJ k ≤ 4 ^ k := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold midJ; omega)
  have hj0 : (0 : ℝ) < 4 ^ midJ k := by positivity
  have ht2 : θ ^ 4 / 4 ^ k ≤ t ^ 2 / 4 := by
    have e : t ^ 2 / 4 = θ ^ 4 / (4 ^ midJ k * 4 ^ midJ k) := by
      rw [htdef, midTmin, midT]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hj
  -- the Haar part: `(k²/2)/X⁴ ≤ t²/8`
  have hA : (k : ℝ) ^ 2 / 2 * (1 / X ^ 4) ≤ t ^ 2 / 8 := by
    have h1 : 128 * (k : ℝ) ^ 2 ≤ t * X := by nlinarith
    have h1' : 2 * (k : ℝ) ≤ t * X := by nlinarith
    have h2 : 4 * (k : ℝ) ^ 2 ≤ (t * X) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1' 2
      nlinarith
    have h3 : (t * X) ^ 2 ≤ t ^ 2 * X ^ 4 := by
      have : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg t)]
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the prefix part: `(k²/2) etaMid ≤ θ⁴/(2 · 4^k) ≤ t²/8`
  have hB : (k : ℝ) ^ 2 / 2 * etaMid L D q k θ ≤ t ^ 2 / 8 := by
    have hkn : 2 ≤ (k : ℝ) * (L : ℝ) ^ D := by nlinarith
    have hknl : 1 ≤ (k : ℝ) * (L : ℝ) ^ D * Real.log q := by nlinarith
    have hK : 1 ≤ 64 * (k : ℝ) * (L : ℝ) ^ D * Real.log q := by nlinarith
    have e : (k : ℝ) ^ 2 / 2 * etaMid L D q k θ =
        θ ^ 4 / 4 ^ k / (2 * (64 * (k : ℝ) * (L : ℝ) ^ D * Real.log q)) := by
      unfold etaMid
      have : (0 : ℝ) < k := by linarith
      field_simp
    rw [e]
    have hθ4 : 0 ≤ θ ^ 4 / 4 ^ k := by positivity
    calc θ ^ 4 / 4 ^ k / (2 * (64 * (k : ℝ) * (L : ℝ) ^ D * Real.log q)) ≤ θ ^ 4 / 4 ^ k / 2 :=
          div_le_div_of_nonneg_left hθ4 (by norm_num) (by linarith)
      _ ≤ t ^ 2 / 8 := by linarith
  have e : (k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + etaMid L D q k θ) =
      (k : ℝ) ^ 2 / 2 * (1 / X ^ 4) + (k : ℝ) ^ 2 / 2 * etaMid L D q k θ := by ring
  rw [e]
  linarith

end Const

/-! ## Lemma 6.2 for an arbitrary region -/

section Coherence

variable {n q : ℕ}

/-- Lemma 6.2 hypothesis form with the region `B` as a parameter: after the gate list `l`, the coherence of the
region-twirled state between the paired sector and its complement is at most `t`. -/
def CohLeR (n q r r' : ℕ) (B : Finset (Fin n)) (l : List (Edge n)) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → ρ.PosDef →
      Rqc.Drel (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α l ρ))
        (Rqc.pinch (pairProj r r' α)
          (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α l ρ))) ≤ t

/-- **Lemma 6.2 for the region `B`**: a projection `R` with `P R = P` commuting with
the region twirl, whose weight above `P` after `l` is at most `τ ≤ 1/2`, gives `CohLeR … t` for `h(τ) ≤ t`. -/
theorem cohLeR_of_localProj {r r' : ℕ} {B : Finset (Fin n)} {l : List (Edge n)} {t τ : ℝ} (hτ : τ ≤ 1 / 2)
    (hτt : Real.binEntropy τ ≤ t)
    (R : ∀ (α : Type) [Fintype α] [DecidableEq α],
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)
    (hRh : ∀ (α : Type) [Fintype α] [DecidableEq α], (R α)ᴴ = R α)
    (hRR : ∀ (α : Type) [Fintype α] [DecidableEq α], R α * R α = R α)
    (hPR : ∀ (α : Type) [Fintype α] [DecidableEq α], pairProj r r' α * R α = pairProj r r' α)
    (hFR : ∀ (α : Type) [Fintype α] [DecidableEq α]
      (X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
      regionCE (r + 1) (r' + 1) α B X * R α = R α * regionCE (r + 1) (r' + 1) α B X)
    (hw : ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
      ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → ρ.PosDef →
        (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α l ρ) *
          (R α - pairProj r r' α)).trace.re ≤ τ) :
    CohLeR n q r r' B l t := by
  intro α _ _ ρ hρ hpd
  have h := Drel_pinch_le_binEntropy_of_block (isCondExp_regionCE (r + 1) (r' + 1) α B)
    (conjTranspose_pairProj α) (pairProj_mul_self α) (hRh α) (hRR α) (hPR α) (posDef_chanList _ _ α l hpd)
    (by rw [trace_chanList]; exact hρ.2) (hFR α _) (hw α ρ hρ hpd) hτ
  exact h.trans hτt

/-- **`CohLeR` from Eisert Lemma 5.2**, with `h(τ) ≤ t`. -/
theorem cohLeR_of_pairWeightLe_binEntropy (hq : 0 < q) {r r' : ℕ} {B : Finset (Fin n)} {l : List (Edge n)}
    {t τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hτt : Real.binEntropy τ ≤ t) (hw : PairWeightLe n q r r' B l τ) :
    CohLeR n q r r' B l t :=
  cohLeR_of_localProj hτ hτt (fun α _ _ => localPairProj B (r + 1) (r' + 1) α)
    (fun α _ _ => conjTranspose_localPairProj _ _ _ α) (fun α _ _ => localPairProj_mul_self _ _ _ α)
    (fun α _ _ => pairProj_mul_localPairProj _ α hq) (fun α _ _ X => regionCE_mul_localPairProj _ _ _ α X)
    (fun α _ _ _ hρ _ => weight_le_of_pairWeightLe hq hτ0 hw α hρ)

/-- **`CohLeR` from Eisert Lemma 5.2, with `h(τ) ≤ 2√τ`**: `2√τ ≤ t` suffices. -/
theorem cohLeR_of_pairWeightLe (hq : 0 < q) {r r' : ℕ} {B : Finset (Fin n)} {l : List (Edge n)} {t τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (ht : 2 * Real.sqrt τ ≤ t) (hw : PairWeightLe n q r r' B l τ) :
    CohLeR n q r r' B l t :=
  cohLeR_of_pairWeightLe_binEntropy hq hτ0 hτ ((binEntropy_le_two_sqrt hτ0 (by linarith)).trans ht) hw

end Coherence

/-! ## Lemma 5.2 and the coherence bound for a region of `2 arbEll` sites -/

section Arb

variable {n q k : ℕ} {θ : ℝ}

/-- **Lemma 5.2 for a region of `2 arbEll` sites** after `List.ofFn W ++ l`, `m(ν_W) ≤ etaArb n q k θ`: the local
pairing weight is at most `midTmin k θ² / 4`. -/
theorem pairWeightLe_cohRegion_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {B : Finset (Fin n)} (hB : B.card = 2 * arbEll n q k θ) {a : ℕ} (W : Fin a → Edge n)
    (hW : MErrLe (q := q) W (etaArb n q k θ)) (l : List (Edge n)) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) :
    PairWeightLe n q r r' B (List.ofFn W ++ l) (midTmin k θ ^ 2 / 4) := by
  rw [arbEll_eq] at hB
  rw [etaArb_eq] at hW
  have hn1 : 1 ≤ n := by omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have h2k : 2 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ midEll n 1 q k θ :=
    two_mul_sq_le_pow_midEll hq hk hn2 le_rfl hθ hθ2
  have hpow : (q : ℝ) ^ midEll n 1 q k θ ≤ (q : ℝ) ^ B.card := by
    rw [hB]; exact pow_le_pow_right₀ hq1 (by omega)
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  have hhb : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card := by
    have hk2 : (2 * ((r + 1) + (r' + 1)) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
      have : ((r + 1 + (r' + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
      have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      push_cast at this
      linarith
    exact_mod_cast hk2.trans (h2k.trans hpow)
  have hαh := pairAlpha_ge_half hhb
  have hα0 : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1) := by linarith
  have e : List.ofFn W ++ l = List.ofFn (cat W l.get) := by
    rw [List.ofFn_fin_append, List.ofFn_get]
  rw [e]
  refine (pairWeightLe_of_parErrLe hq hn1 B _ (mErrLe_cat_right W _ hW).1 hα0).mono ?_
  have hinv : (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hα0 (by norm_num)]; linarith
  have hη0 : 0 ≤ etaMid n 1 q k θ := by
    rw [← etaArb_eq]; exact (etaArb_pos hq hk hn2 hθ).le
  have hsq : ((q : ℝ) ^ B.card) ^ 2 = ((q : ℝ) ^ midEll n 1 q k θ) ^ 4 := by
    rw [hB, ← pow_mul, ← pow_mul]; ring_nf
  rw [hsq]
  have hpairs := two_mul_pairs_le (k := k) hpk
  have hnn : 0 ≤ ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ midEll n 1 q k θ) ^ 4 + etaMid n 1 q k θ) := by
    positivity
  calc (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ *
        (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ midEll n 1 q k θ) ^ 4 + etaMid n 1 q k θ))
      ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ midEll n 1 q k θ) ^ 4 + etaMid n 1 q k θ)) :=
        mul_le_mul_of_nonneg_right hinv hnn
    _ = 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (1 / ((q : ℝ) ^ midEll n 1 q k θ) ^ 4 + etaMid n 1 q k θ) := by
        ring
    _ ≤ (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll n 1 q k θ) ^ 4 + etaMid n 1 q k θ) :=
        mul_le_mul_of_nonneg_right hpairs (by positivity)
    _ ≤ midTmin k θ ^ 2 / 4 := coh_const_le hq hk hn2 le_rfl hθ hθ2

/-- **Coherence for any region of `2 arbEll` sites** (Eisert Lemma 6.2 with Lemma 5.2): after the prefix `W` with
`m(ν_W) ≤ etaArb n q k θ` followed by any list `l`, for the mixed sector `(r + 1, r' + 1)` with `r + r' + 2 ≤ k`,
`CohLeR n q r r' B (List.ofFn W ++ l) (midTmin k θ)`. -/
theorem cohLeR_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {B : Finset (Fin n)} (hB : B.card = 2 * arbEll n q k θ) {a : ℕ} (W : Fin a → Edge n)
    (hW : MErrLe (q := q) W (etaArb n q k θ)) (l : List (Edge n)) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) :
    CohLeR n q r r' B (List.ofFn W ++ l) (midTmin k θ) := by
  have ht0 := (midTmin_pos (k := k) hθ).le
  have ht1 := midTmin_le_half (k := k) hθ hθ2
  refine cohLeR_of_pairWeightLe (by omega) (by positivity) (by nlinarith) (le_of_eq ?_)
    (pairWeightLe_cohRegion_arb hq hk hn2 hθ hθ2 hB W hW l hrk)
  rw [show midTmin k θ ^ 2 / 4 = (midTmin k θ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

end Arb

end StrongKDesign

end
