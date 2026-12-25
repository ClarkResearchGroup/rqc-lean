import Misc.RqcLean.Entropy.FamilyPinch
import Misc.Designs.StrongKDesign.RandomEdge.Witness.Dom
import Misc.Designs.StrongKDesign.RandomEdge.Witness.PairWeightW
import Misc.Designs.StrongKDesign.Witness.QSector

/-!
# The `Q` sector with the single-log gate count, gates drawn from a dominating law `w`

The `w`-copy of the `Q`-sector part of `Witness/QSector.lean`. Notation of
`Misc/Designs/StrongKDesign/RandomEdge/Exp/Base.lean`:
`w : Edge n → ℝ` a probability vector, `Φ^T = annChanW p p' α w T`, `g_w = gAvgW w`. The law `w` dominates the
uniform entropy production with constant `C` (`GDomLe n q k w C`): `gAvg ≤ C g_w` on states of every sector
`p + p' ≤ k`.

* Lemma W along the trajectory holds for gates drawn from `w` (`badWeightLeW_of_parErrLe`).
* The static inequality `x(σ) ≤ witA · gAvg σ + β` (`witQ_static_le`) and the domination give
  `x(σ) ≤ (C witA) · g_w(σ) + β`.
* The engine `annEngineW` with `c = A = C witA` gives `x ≤ tmin` after `(1 + C witA) Λ` further gates; the
  mixture with the maximally mixed state and continuity (`annW_continuousWithinAt`) handle inputs that are not
  positive definite.

## Main results

* `badWeightLeW_witBlock`: Lemma W for the witness family of an order, gates drawn from `w`.
* `re_trace_badProj_annChanW_mixId_le`: the bad weight of the mixture with the maximally mixed state.
* `Drel_annChanW_le_of_badWeight_dom`: the engine step for gates drawn from a dominating law.
* **`qsecLeW_witDom`**: Prop 5.4 for `Q`-supported inputs after `a + s` gates drawn from `w`,
  `s ≥ ⌈(1 + C witA) Λ⌉`, if the first `a` gates have `(1,1)` parallel error `etaWit` and `2 M m₁ + witW ≤ n`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## The bad weight along the trajectory -/

/-- **Lemma W for the witness family of an order, gates drawn from `w`.** Sector `(r + 1, r' + 1)` with
`r + 1 + (r' + 1) ≤ k`, `M` witness blocks of `witM1 q k` sites inside the system. If the law of `T` i.i.d. gates
drawn from `w` has `(1,1)` parallel error at most `η`, then for every input supported on the global `Q` the weight
of the patterns with fewer than half of the blocks pair-free is at most `2^{-M} + k^{2M} η`. -/
theorem badWeightLeW_witBlock (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {r r' : ℕ} (hpk : r + 1 + (r' + 1) ≤ k) (v : Fin n ≃ Fin n) {N M : ℕ} (hNM : N + M * witM1 q k ≤ n)
    {T : ℕ} {η : ℝ} (hη : 0 ≤ η) (hS : ParErrLe (iidLawW n q w T) 1 1 η) :
    BadWeightLeW n q w r r' (fun b : Fin M => witBlock v N (witM1 q k) b) T
      ((1 / 2 : ℝ) ^ M + (k : ℝ) ^ (2 * M) * η) := by
  have hJc : ∀ b : Fin M, (witBlock v N (witM1 q k) b).card = witM1 q k := fun b => card_witBlock v hNM b.2
  intro α _ _ ρ hρ hQ
  refine (badWeightLeW_of_parErrLe hq hw0 hw1 (fun b : Fin M => witBlock v N (witM1 q k) b)
    (fun b c hbc => disjoint_witBlock v N (witM1 q k) fun h => hbc (Fin.ext h)) hJc
    (witM1_spec_pairs hq hpk) (two_mul_pairs_le_pow_witM1 hq hpk) hη hS α ρ hρ hQ).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (four_mul_pairs_pow_le hpk M) hη)

/-- The bad weight of the mixture with the maximally mixed state, gates drawn from `w`: if
`tr(badProj · Φ^T ρ₀) ≤ w₀` for a state `ρ₀`, then `tr(badProj · Φ^T ((1 − δ) ρ₀ + δ · 1/N)) ≤ w₀ + δ` for
`0 ≤ δ ≤ 1`. -/
theorem re_trace_badProj_annChanW_mixId_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {Q : Fin M → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hQ : Rqc.IsProjFamily Q) (T : ℕ)
    {ρ₀ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (htr : ρ₀.trace.re = 1) {w₀ δ : ℝ}
    (hw₀ : 0 ≤ w₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : (Rqc.badProj Q * annChanW p p' α w T ρ₀).trace.re ≤ w₀) :
    (Rqc.badProj Q * annChanW p p' α w T (Rqc.mixId δ ρ₀)).trace.re ≤ w₀ + δ := by
  have hN : (0 : ℝ) < Fintype.card (PReg n q p p' × α) := by
    exact_mod_cast Rqc.card_pos_of_re_trace htr
  set Ψ := annChanW (n := n) (q := q) p p' α w T
  have hsplit : Ψ (Rqc.mixId δ ρ₀) = (1 - δ) • Ψ ρ₀ + (δ / Fintype.card (PReg n q p p' × α)) • Ψ 1 := by
    rw [Rqc.mixId, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  have hB : (Rqc.badProj Q * Ψ 1).trace.re ≤ Fintype.card (PReg n q p p' × α) := by
    refine (hQ.re_trace_badProj_mul_le_trace (posSemidef_annChanW p p' α w hw0 T PosSemidef.one)).trans ?_
    rw [trace_annChanW p p' α w hw1, trace_one, Complex.natCast_re]
  rw [hsplit, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
    Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have h1 : (1 - δ) * (Rqc.badProj Q * Ψ ρ₀).trace.re ≤ (1 - δ) * w₀ :=
    mul_le_mul_of_nonneg_left hA (by linarith)
  have h2 : δ / Fintype.card (PReg n q p p' × α) * (Rqc.badProj Q * Ψ 1).trace.re ≤ δ := by
    calc δ / Fintype.card (PReg n q p p' × α) * (Rqc.badProj Q * Ψ 1).trace.re
        ≤ δ / Fintype.card (PReg n q p p' × α) * Fintype.card (PReg n q p p' × α) :=
          mul_le_mul_of_nonneg_left hB (div_nonneg hδ0 hN.le)
      _ = δ := div_mul_cancel₀ _ hN.ne'
  nlinarith [mul_nonneg hδ0 hw₀]

/-! ## The `Q` sector -/

/-- **The engine step of the `Q` sector, gates drawn from a dominating law.** Sector `(r + 1, r' + 1)`,
`r + 1 + (r' + 1) ≤ k`, on a system with `2 M m₁ + witW ≤ n`, and `GDomLe n q k w C`, `0 ≤ C`. A positive definite
state `ρ` of trace one whose bad weights `tr(badProj · Φ^t ρ)` on the witness family of every order are at most
`wb` for all `t`, with `9 e^{33/32} k n ln q · wb ≤ tmin/2`, satisfies `D(Φ^s ρ‖E Φ^s ρ) ≤ tmin` for
`s ≥ (1 + C witA) Λ`. -/
theorem Drel_annChanW_le_of_badWeight_dom (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hlarge : 2 * witM n q k θ * witM1 q k + witW q k ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {C : ℝ} (hC : 0 ≤ C) (hdom : GDomLe n q k w C) {r r' : ℕ}
    (hpk : r + 1 + (r' + 1) ≤ k) {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) {wb : ℝ} (hwb0 : 0 ≤ wb)
    (hwβ : 9 * witGamma * (k : ℝ) * (n : ℝ) * Real.log q * wb ≤ midTmin k θ / 2)
    (hw : ∀ (t : ℕ) (v : Fin n ≃ Fin n),
      (Rqc.badProj (witQ (r + 1) (r' + 1) α v (n - witM n q k θ * witM1 q k) (witM1 q k) (witM n q k θ)) *
        annChanW (r + 1) (r' + 1) α w t ρ).trace.re ≤ wb)
    {s : ℕ} (hs : (1 + C * witA n q k Δ θ) * arbLam n q k θ ≤ s) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α w s ρ)
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α w s ρ)) ≤ midTmin k θ := by
  have hβ0 : 0 ≤ 9 * witGamma * (k : ℝ) * (n : ℝ) * Real.log q * wb :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) witGamma_pos.le)
      (Nat.cast_nonneg k)) (Nat.cast_nonneg n)) (log_q_pos hq).le) hwb0
  have hA0 : 0 ≤ witA n q k Δ θ := witA_nonneg hq hΔ
  have hcA0 : 0 ≤ C * witA n q k Δ θ := mul_nonneg hC hA0
  have key := annEngineW hq hk hn2 hθ hθ2 hw0 hw1 hpk hcA0 le_rfl hβ0 hρ htr hs (fun t _ => by
    have hσ := posDef_annChanW (r + 1) (r' + 1) α w hw0 hw1 t hρ
    have hσtr : (annChanW (r + 1) (r' + 1) α w t ρ).trace.re = 1 := by
      rw [trace_annChanW _ _ α _ hw1]
      exact htr
    have hst := witQ_static_le hq hk hn2 hθ hθ2 hΔ hgap hlarge hpk hσ hσtr (hw t)
    have hd := hdom (r + 1) (r' + 1) hpk α _ hσ hσtr
    have hm := mul_le_mul_of_nonneg_left hd hA0
    have e : witA n q k Δ θ * (C * gAvgW (r + 1) (r' + 1) α w (annChanW (r + 1) (r' + 1) α w t ρ)) =
        C * witA n q k Δ θ * gAvgW (r + 1) (r' + 1) α w (annChanW (r + 1) (r' + 1) α w t ρ) := by ring
    linarith)
  linarith

/-- **Prop 5.4 for `Q`-supported inputs with the single-log count, gates drawn from a dominating law.** On a system
with `2 M m₁ + witW ≤ n` (`M = witM n q k θ`, `m₁ = witM1 q k`), for a law `w` with `GDomLe n q k w C`, `0 ≤ C`: if
the first `a` i.i.d. gates drawn from `w` have `(1,1)` parallel error at most `etaWit n q k θ`, then every state of
the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies
`D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ` for `s ≥ ⌈(1 + C witA) Λ⌉`. -/
theorem qsecLeW_witDom (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hlarge : 2 * witM n q k θ * witM1 q k + witW q k ≤ n) {w : Edge n → ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {C : ℝ} (hC : 0 ≤ C) (hdom : GDomLe n q k w C) {r r' : ℕ}
    (hrk : r + r' + 2 ≤ k) {a : ℕ} (hW : ParErrLe (iidLawW n q w a) 1 1 (etaWit n q k θ)) {s : ℕ}
    (hs : ⌈(1 + C * witA n q k Δ θ) * arbLam n q k θ⌉₊ ≤ s) :
    QSecLeW n q w r r' (a + s) (midTmin k θ) := by
  intro α _ _ ρ₀ hρ₀ hQ
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  have hroom := witM_mul_witM1_add_le hlarge
  have hNM : n - witM n q k θ * witM1 q k + witM n q k θ * witM1 q k ≤ n := by omega
  have hη : 0 < etaWit n q k θ := etaWit_pos hq hk hn2 hθ
  have hD : 0 < 256 * (k : ℝ) * (n : ℝ) * Real.log q := witDen_pos hq hk hn2
  have htm := midTmin_pos (k := k) hθ
  have hsR : (1 + C * witA n q k Δ θ) * arbLam n q k θ ≤ (s : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hs)
  have hw₀ : 0 ≤ (1 / 2 : ℝ) ^ witM n q k θ + (k : ℝ) ^ (2 * witM n q k θ) * etaWit n q k θ :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hη.le)
  have hδ₀ : 0 < min (1 / 2 : ℝ) (midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q)) :=
    lt_min (by norm_num) (div_pos htm hD)
  refine le_of_tendsto
    ((annW_continuousWithinAt hw0 hw1 (a + s) α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδD : δ ≤ midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q) := hδ.2.le.trans (min_le_right _ _)
  set ρδ := Rqc.mixId δ ρ₀ with hρδ
  have hpdδ : ρδ.PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith)
  have htrδ : ρδ.trace.re = 1 := Rqc.re_trace_mixId hρ₀.2 δ
  -- the starting state of the engine: `a` gates applied to the mixture
  set ρ := annChanW (r + 1) (r' + 1) α w a ρδ with hρdef
  have hpd : ρ.PosDef := posDef_annChanW _ _ α _ hw0 hw1 a hpdδ
  have htr : ρ.trace.re = 1 := by rw [hρdef, trace_annChanW _ _ α _ hw1]; exact htrδ
  have htraj : ∀ t, annChanW (r + 1) (r' + 1) α w t ρ = annChanW (r + 1) (r' + 1) α w (a + t) ρδ :=
    fun t => by rw [hρdef, annChanW_add]
  -- Lemma W along the trajectory, for the mixture
  have hw : ∀ (t : ℕ) (v : Fin n ≃ Fin n),
      (Rqc.badProj (witQ (r + 1) (r' + 1) α v (n - witM n q k θ * witM1 q k) (witM1 q k) (witM n q k θ)) *
        annChanW (r + 1) (r' + 1) α w t ρ).trace.re ≤
        (1 / 2 : ℝ) ^ witM n q k θ + (k : ℝ) ^ (2 * witM n q k θ) * etaWit n q k θ + δ := by
    intro t v
    rw [htraj, hρδ]
    refine re_trace_badProj_annChanW_mixId_le hw0 hw1 (isProjFamily_witQ (r + 1) (r' + 1) α v _ _ _) (a + t)
      hρ₀.2 hw₀ hδ.1.le (by linarith) ?_
    exact badWeightLeW_witBlock hq hw0 hw1 hpk v hNM hη.le (parErrLe11_iidLawW_add hw0 hw1 hW) α ρ₀ hρ₀ hQ
  have key := Drel_annChanW_le_of_badWeight_dom hq hk hn2 hθ hθ2 hΔ hgap hlarge hw0 hw1 hC hdom hpk hpd htr
    (by linarith [hδ.1]) (bad_const_le hq hk hn2 hθ hδD) hw hsR
  show Rqc.Drel (annChanW (r + 1) (r' + 1) α w (a + s) ρδ)
    (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α w (a + s) ρδ)) ≤ _
  rw [← htraj]
  exact key

end StrongKDesign

end
