import StrongKDesign.Middle.Lemma52
import RqcLean.Haar.MixedTwirl11
import StrongKDesign.Middle.QSector
import StrongKDesign.Middle.SectorInduction
import Misc.StrongKDesign.Brickwork.Middle.Cor45
import Misc.StrongKDesign.Brickwork.Middle.Snake

/-!
# Eisert's Lemma 5.2: pairing weights after a two-design prefix: superseded part

Declarations moved from `Designs/Lift/StrongKDesign/Middle/Lemma52.lean`; what the main line still uses is there.

## Main declarations

* `brickState_chanList_eq`, **`trajWeight_le_general`**, **`trajWeight_le`** (along `W ++ brickwork`);
* **`qsector_weight_le`**: the hypothesis `hw` of `Drel_brickState_le_qsector_explicit` with
  `w = (k²/2)(q^{-4ℓ} + η)` for the input `chanList W ρ₀`;
* `trajWeight_le_general`
* `submatrix_sum_equiv`
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## Along the trajectory `W ++ brickwork` -/

section Traj

variable {L D q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The state after the prefix `W` and `s` brickwork sweeps is the image under the law of one schedule. -/
theorem brickState_chanList_eq (σ : ℕ → Fin D × Fin 2) {a : ℕ} (W : Fin a → Edge (L ^ D))
    (ρ₀ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ) (s : ℕ) :
    brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀) s =
      chanList (r + 1) (r' + 1) α (List.ofFn (cat W (brickwork L D (2 * D * s) σ).get)) ρ₀ := by
  rw [brickState, ← chanList_append, List.ofFn_fin_append, List.ofFn_get]

/-- **Lemma 5.2 along the trajectory, any input state.** If `m(ν_W) ≤ η` (`MErrLe W η`) and `P ≤ c Σ_{ij} Ω_{ij,B}`,
then after the prefix `W` and any number `s` of brickwork sweeps,
`re tr(P ρ_s) ≤ c ((r + 1)(r' + 1)(h⁻² + η) + Σ_{ij} re tr(Ω_{ij} ρ₀))`, `h = q^{|B|}`. -/
theorem trajWeight_le_general (hq : 2 ≤ q) (hn : 1 ≤ L ^ D) {a : ℕ} (W : Fin a → Edge (L ^ D)) {η c : ℝ}
    (hW : MErrLe (q := q) W η) (hc : 0 ≤ c) (σ : ℕ → Fin D × Fin 2) (s : ℕ) (B : Finset (Fin (L ^ D)))
    {P : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hP : PairDominated α B c P)
    {ρ₀ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α)) :
    (P * brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀) s).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η) +
        ∑ i, ∑ j, (globalPair α i j * ρ₀).trace.re) := by
  rw [brickState_chanList_eq]
  exact proj_weight_le hq hn B _ (mErrLe_cat_right W _ hW).1 hc hP hρ₀

/-- **Lemma 5.2 along the trajectory** (Eisert: "the bound remains valid after further independent gates"): for a
state `ρ₀` supported on the global `Q`, `re tr(P ρ_s) ≤ c (r + 1)(r' + 1)(h⁻² + η)` for every `s`. -/
theorem trajWeight_le (hq : 2 ≤ q) (hn : 1 ≤ L ^ D) {a : ℕ} (W : Fin a → Edge (L ^ D)) {η c : ℝ}
    (hW : MErrLe (q := q) W η) (hc : 0 ≤ c) (σ : ℕ → Fin D × Fin 2) (s : ℕ) (B : Finset (Fin (L ^ D)))
    {P : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hP : PairDominated α B c P)
    {ρ₀ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := L ^ D) (q := q) r r' α) * ρ₀ = ρ₀) :
    (P * brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀) s).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) := by
  rw [brickState_chanList_eq]
  exact proj_weight_le_of_Q hq hn B _ (mErrLe_cat_right W _ hW).1 hc hP hρ₀ hQ

end Traj

/-! ## The weight hypothesis of Prop 5.4 -/

section QSectorHw

variable {L D q k r r' : ℕ} {θ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

/-- **The trajectory weight hypothesis `hw` of `Drel_brickState_le_qsector_explicit` from Lemma 5.2.** Let the
block projectors `P i` (in `QSector.lean`: `1 − regionPairKerProj (e i)`) satisfy Lemma 5.1 with constant `2`
(`α_h ≥ 1/2`), `PairDominated α (blockSites L D ℓ i) 2 (P i)`, `ℓ = midEll L D q k θ`. If `m(ν_W) ≤ η`,
`η ≥ 0`, `(r + 1) + (r' + 1) ≤ k` and `ρ₀` is a state supported on the global `Q`, then for every number `s` of
sweeps and every block `i`, `re tr(P_i ρ_s) ≤ (k²/2)(q^{-4ℓ} + η)`, where `ρ_s` is the state after `W` and `s`
sweeps (`brickState … (chanList W ρ₀) s`). With `η ≤ eta2 L D q k θ` (for instance `η = etaMid`,
`etaMid_le_eta2`) the bound satisfies `hwt` (`weight_const_le_midTmin`). -/
theorem qsector_weight_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hpk : r + 1 + (r' + 1) ≤ k) {a : ℕ} (W : Fin a → Edge (L ^ D)) {η : ℝ} (hη0 : 0 ≤ η)
    (hW : MErrLe (q := q) W η) (σ : ℕ → Fin D × Fin 2)
    {P : Fin (L ^ D / midEll L D q k θ - 1) →
      Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hP : ∀ i : Fin (L ^ D / midEll L D q k θ - 1), PairDominated α (blockSites L D (midEll L D q k θ) i) 2 (P i))
    {ρ₀ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := L ^ D) (q := q) r r' α) * ρ₀ = ρ₀) (s : ℕ)
    (i : Fin (L ^ D / midEll L D q k θ - 1)) :
    (P i * brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀) s).trace.re ≤
      (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + η) := by
  have hn : 1 ≤ L ^ D := Nat.one_le_pow _ _ (by omega)
  have h := trajWeight_le hq hn W hW (by norm_num) σ s _ (hP i) hρ₀ hQ
  refine h.trans ?_
  have hℓ : 1 ≤ (midEll L D q k θ) := one_le_midEll hq hk hL hD hθ hθ2
  have hi : (i : ℕ) + 1 < L ^ D / (midEll L D q k θ) := by have := i.2; omega
  have hcard := (card_blockSites (L := L) (D := D) hℓ hi).1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hpow : ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 ≤ ((q : ℝ) ^ (blockSites L D (midEll L D q k θ) i).card) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hq1 (by omega)
  have hinv : 1 / ((q : ℝ) ^ (blockSites L D (midEll L D q k θ) i).card) ^ 2 ≤ 1 / ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 :=
    one_div_le_one_div_of_le (by positivity) hpow
  have hpairs := two_mul_pairs_le (k := k) hpk
  have hnn : 0 ≤ 1 / ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 + η := by positivity
  calc 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ (blockSites L D (midEll L D q k θ) i).card) ^ 2 + η))
      ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 + η)) := by
        have : (0 : ℝ) ≤ ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add_right hinv η) this]
    _ = 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (1 / ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 + η) := by ring
    _ ≤ (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 + η) := mul_le_mul_of_nonneg_right hpairs hnn

end QSectorHw

/-! ## Lemma 5.1 through a region bridge -/

section Compat

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {h : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] in
theorem submatrix_sum_equiv {ι κ : Type*} [Fintype ι] (e : κ ≃ ι) {γ : Type*} (s : Finset γ)
    (f : γ → Matrix ι ι ℂ) : (∑ c ∈ s, f c).submatrix e e = ∑ c ∈ s, (f c).submatrix e e := by
  ext x y
  simp [Matrix.sum_apply]

end Compat

end StrongKDesign

end
