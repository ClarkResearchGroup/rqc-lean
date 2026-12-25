import Misc.RqcLean.Entropy.FamilyPinch
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Ordinary
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.QSector
import Misc.Designs.StrongKDesign.Witness.PairWeight
import Misc.Designs.StrongKDesign.Witness.Static

/-!
# The `Q` sector and the ordinary sectors with the single-log gate count

For the single-log strong `k`-design theorem with random all-to-all gates (steps S10, S11 of the plan). The
trajectory is `Φ^s ρ` (`annChan`), `x(σ) = D(σ‖Eσ)` and `g(σ) = gAvg σ` is the average entropy production of one
gate. With `M = witM n q k θ` witness blocks of `m₁ = witM1 q k` sites behind the prefix of `n − M m₁` positions
of an order `v` (`Witness/Leaf.lean`), `w_bad(σ) = tr(badProj · σ)` is the weight of the patterns with fewer than
`M/2` pair-free blocks.

* Mixed sectors `(r + 1, r' + 1)`, inputs supported on `Q = 1 − pairProj`. The static inequality
  `x(σ) ≤ witA · g(σ) + 9 e^{33/32} k n ln q · w` (`witQ_static_le`) holds when `w_bad(σ) ≤ w` for the family of
  every order. Lemma W (`badWeightLeI_of_parErrLe`) bounds `w_bad` along the trajectory by
  `2^{−M} + k^{2M} η`, `η = etaWit`, once a prefix of `a` gates has `(1,1)` parallel error `η`; the mixture of
  the input with the maximally mixed state costs an additional `δ`. The relaxation engine (`annEngine`) with
  `c = A = witA` and `β = 9 e^{33/32} k n ln q · (2^{−M} + k^{2M} η + δ) ≤ tmin/2` gives `x ≤ tmin` after
  `witNord` further gates; `δ → 0` by continuity.
* Ordinary sectors `(p, 0)`, `(0, p')`. The path factorization along an order `v` gives
  `x ≤ pfCpath · vEdgeSum v`, averaging over orders gives `x ≤ pfCpath (n − 1) g`, and
  `pfCpath (n − 1) ≤ witA`; the engine with `β = 0` gives `x ≤ tmin/2` after `witNord` gates. No condition on
  the size of the system.

## Main results

* `card_witBlock`: a witness block inside the system has `m₁` sites.
* `badWeightLeI_witBlock`: Lemma W for the witness family of an order, with the uniform constant `k^{2M}`.
* `re_trace_badProj_annChan_mixId_le`: the bad weight of the mixture with the maximally mixed state.
* `Drel_annChan_le_of_badWeight`: the engine step for a positive definite state whose bad weights along the
  trajectory are at most `w`, `9 e^{33/32} k n ln q · w ≤ tmin/2`.
* **`qsecLeI_wit`**: Prop 5.4 for `Q`-supported inputs after `a + s` i.i.d. gates, `s ≥ witNord`, if the first
  `a` gates have `(1,1)` parallel error `etaWit` and `2 M m₁ + witW ≤ n`.
* **`secLeI_ordinary_pf`**: ordinary sectors after `a + s` i.i.d. gates, `s ≥ witNord`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## The bad weight along the trajectory -/

/-- A witness block that lies inside the system has `m1` sites. -/
theorem card_witBlock (v : Fin n ≃ Fin n) {N m1 M b : ℕ} (hNM : N + M * m1 ≤ n) (hb : b < M) :
    (witBlock v N m1 b).card = m1 := by
  have h1 : (b + 1) * m1 ≤ M * m1 := Nat.mul_le_mul_right m1 hb
  have h2 : (b + 1) * m1 = b * m1 + m1 := Nat.succ_mul b m1
  rw [witBlock, card_pathSitesV v (show N + (b + 1) * m1 ≤ n by omega)]
  omega

/-- **Lemma W for the witness family of an order.** Sector `(r + 1, r' + 1)` with `r + 1 + (r' + 1) ≤ k`, `M`
witness blocks of `witM1 q k` sites inside the system. If the law of `T` i.i.d. gates has `(1,1)` parallel error
at most `η`, then for every input supported on the global `Q` the weight of the patterns with fewer than half of
the blocks pair-free is at most `2^{-M} + k^{2M} η`. -/
theorem badWeightLeI_witBlock (hq : 2 ≤ q) (hn2 : 2 ≤ n) {r r' : ℕ} (hpk : r + 1 + (r' + 1) ≤ k)
    (v : Fin n ≃ Fin n) {N M : ℕ} (hNM : N + M * witM1 q k ≤ n) {T : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hS : ParErrLe (iidLaw n q T) 1 1 η) :
    BadWeightLeI n q r r' (fun b : Fin M => witBlock v N (witM1 q k) b) T
      ((1 / 2 : ℝ) ^ M + (k : ℝ) ^ (2 * M) * η) := by
  have hJc : ∀ b : Fin M, (witBlock v N (witM1 q k) b).card = witM1 q k := fun b => card_witBlock v hNM b.2
  intro α _ _ ρ hρ hQ
  refine (badWeightLeI_of_parErrLe hq hn2 (fun b : Fin M => witBlock v N (witM1 q k) b)
    (fun b c hbc => disjoint_witBlock v N (witM1 q k) fun h => hbc (Fin.ext h)) hJc
    (witM1_spec_pairs hq hpk) (two_mul_pairs_le_pow_witM1 hq hpk) hη hS α ρ hρ hQ).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (four_mul_pairs_pow_le hpk M) hη)

/-- The bad weight of the mixture with the maximally mixed state: if `tr(badProj · Φ^T ρ₀) ≤ w₀` for a state
`ρ₀`, then `tr(badProj · Φ^T ((1 − δ) ρ₀ + δ · 1/N)) ≤ w₀ + δ` for `0 ≤ δ ≤ 1`. -/
theorem re_trace_badProj_annChan_mixId_le (hn2 : 2 ≤ n) {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {Q : Fin M → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hQ : Rqc.IsProjFamily Q) (T : ℕ)
    {ρ₀ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (htr : ρ₀.trace.re = 1) {w₀ δ : ℝ}
    (hw₀ : 0 ≤ w₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : (Rqc.badProj Q * annChan p p' α T ρ₀).trace.re ≤ w₀) :
    (Rqc.badProj Q * annChan p p' α T (Rqc.mixId δ ρ₀)).trace.re ≤ w₀ + δ := by
  have hN : (0 : ℝ) < Fintype.card (PReg n q p p' × α) := by
    exact_mod_cast Rqc.card_pos_of_re_trace htr
  set Ψ := annChan (n := n) (q := q) p p' α T
  have hsplit : Ψ (Rqc.mixId δ ρ₀) = (1 - δ) • Ψ ρ₀ + (δ / Fintype.card (PReg n q p p' × α)) • Ψ 1 := by
    rw [Rqc.mixId, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  have hB : (Rqc.badProj Q * Ψ 1).trace.re ≤ Fintype.card (PReg n q p p' × α) := by
    refine (hQ.re_trace_badProj_mul_le_trace (posSemidef_annChan p p' α T PosSemidef.one)).trans ?_
    rw [trace_annChan p p' α hn2, trace_one, Complex.natCast_re]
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

/-- **The engine step of the `Q` sector.** Sector `(r + 1, r' + 1)`, `r + 1 + (r' + 1) ≤ k`, on a system with
`2 M m₁ + witW ≤ n`. A positive definite state `ρ` of trace one whose bad weights `tr(badProj · Φ^t ρ)` on the
witness family of every order are at most `w` for all `t`, with `9 e^{33/32} k n ln q · w ≤ tmin/2`, satisfies
`D(Φ^s ρ‖E Φ^s ρ) ≤ tmin` for `s ≥ witNord`. -/
theorem Drel_annChan_le_of_badWeight (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hlarge : 2 * witM n q k θ * witM1 q k + witW q k ≤ n) {r r' : ℕ}
    (hpk : r + 1 + (r' + 1) ≤ k) {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) {w : ℝ} (hw0 : 0 ≤ w)
    (hwβ : 9 * witGamma * (k : ℝ) * (n : ℝ) * Real.log q * w ≤ midTmin k θ / 2)
    (hw : ∀ (t : ℕ) (v : Fin n ≃ Fin n),
      (Rqc.badProj (witQ (r + 1) (r' + 1) α v (n - witM n q k θ * witM1 q k) (witM1 q k) (witM n q k θ)) *
        annChan (r + 1) (r' + 1) α t ρ).trace.re ≤ w)
    {s : ℕ} (hs : witNord n q k Δ θ ≤ s) :
    Rqc.Drel (annChan (r + 1) (r' + 1) α s ρ)
      (haarCE (r + 1) (r' + 1) α (annChan (r + 1) (r' + 1) α s ρ)) ≤ midTmin k θ := by
  have hβ0 : 0 ≤ 9 * witGamma * (k : ℝ) * (n : ℝ) * Real.log q * w :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) witGamma_pos.le)
      (Nat.cast_nonneg k)) (Nat.cast_nonneg n)) (log_q_pos hq).le) hw0
  have hNs : (1 + witA n q k Δ θ) * arbLam n q k θ ≤ (s : ℝ) :=
    le_trans le_witNord (by exact_mod_cast hs)
  have key := annEngine hq hk hn2 hθ hθ2 (r + 1) (r' + 1) hpk (witA n q k Δ θ) (witA n q k Δ θ) _
    (witA_nonneg hq hΔ) le_rfl hβ0 α ρ hρ htr s hNs (fun t _ => by
      have hσ := posDef_annChan (r + 1) (r' + 1) α hn2 t hρ
      have hσtr : (annChan (r + 1) (r' + 1) α t ρ).trace.re = 1 := by
        rw [trace_annChan (r + 1) (r' + 1) α hn2]
        exact htr
      exact witQ_static_le hq hk hn2 hθ hθ2 hΔ hgap hlarge hpk hσ hσtr (hw t))
  linarith

/-- **Prop 5.4 for `Q`-supported inputs with the single-log count.** On a system with `2 M m₁ + witW ≤ n`
(`M = witM n q k θ`, `m₁ = witM1 q k`), if the first `a` i.i.d. gates have `(1,1)` parallel error at most
`etaWit n q k θ`, then every state of the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on
`Q = 1 − pairProj` satisfies `D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ` for `s ≥ witNord`. -/
theorem qsecLeI_wit (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hlarge : 2 * witM n q k θ * witM1 q k + witW q k ≤ n) {r r' : ℕ}
    (hrk : r + r' + 2 ≤ k) {a : ℕ} (hW : ParErrLe (iidLaw n q a) 1 1 (etaWit n q k θ)) {s : ℕ}
    (hs : witNord n q k Δ θ ≤ s) : QSecLeI n q r r' (a + s) (midTmin k θ) := by
  intro α _ _ ρ₀ hρ₀ hQ
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  have hroom := witM_mul_witM1_add_le hlarge
  have hNM : n - witM n q k θ * witM1 q k + witM n q k θ * witM1 q k ≤ n := by omega
  have hη : 0 < etaWit n q k θ := etaWit_pos hq hk hn2 hθ
  have hD : 0 < 256 * (k : ℝ) * (n : ℝ) * Real.log q := witDen_pos hq hk hn2
  have htm := midTmin_pos (k := k) hθ
  have hw₀ : 0 ≤ (1 / 2 : ℝ) ^ witM n q k θ + (k : ℝ) ^ (2 * witM n q k θ) * etaWit n q k θ :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hη.le)
  have hδ₀ : 0 < min (1 / 2 : ℝ) (midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q)) :=
    lt_min (by norm_num) (div_pos htm hD)
  refine le_of_tendsto ((annQ_continuousWithinAt hn2 (a + s) α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδD : δ ≤ midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q) := hδ.2.le.trans (min_le_right _ _)
  set ρδ := Rqc.mixId δ ρ₀ with hρδ
  have hpdδ : ρδ.PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith)
  have htrδ : ρδ.trace.re = 1 := Rqc.re_trace_mixId hρ₀.2 δ
  -- the starting state of the engine: `a` gates applied to the mixture
  set ρ := annChan (r + 1) (r' + 1) α a ρδ with hρdef
  have hpd : ρ.PosDef := posDef_annChan _ _ α hn2 a hpdδ
  have htr : ρ.trace.re = 1 := by rw [hρdef, trace_annChan _ _ α hn2]; exact htrδ
  have htraj : ∀ t, annChan (r + 1) (r' + 1) α t ρ = annChan (r + 1) (r' + 1) α (a + t) ρδ := fun t => by
    rw [hρdef, annChan_add]
  -- Lemma W along the trajectory, for the mixture
  have hw : ∀ (t : ℕ) (v : Fin n ≃ Fin n),
      (Rqc.badProj (witQ (r + 1) (r' + 1) α v (n - witM n q k θ * witM1 q k) (witM1 q k) (witM n q k θ)) *
        annChan (r + 1) (r' + 1) α t ρ).trace.re ≤
        (1 / 2 : ℝ) ^ witM n q k θ + (k : ℝ) ^ (2 * witM n q k θ) * etaWit n q k θ + δ := by
    intro t v
    rw [htraj, hρδ]
    refine re_trace_badProj_annChan_mixId_le hn2 (isProjFamily_witQ (r + 1) (r' + 1) α v _ _ _) (a + t)
      hρ₀.2 hw₀ hδ.1.le (by linarith) ?_
    exact badWeightLeI_witBlock hq hn2 hpk v hNM hη.le (parErrLe11_iidLaw_add hn2 hW) α ρ₀ hρ₀ hQ
  have key := Drel_annChan_le_of_badWeight hq hk hn2 hθ hθ2 hΔ hgap hlarge hpk hpd htr
    (by linarith [hδ.1]) (bad_const_le hq hk hn2 hθ hδD) hw hs
  show Rqc.Drel (annChan (r + 1) (r' + 1) α (a + s) ρδ)
    (haarCE (r + 1) (r' + 1) α (annChan (r + 1) (r' + 1) α (a + s) ρδ)) ≤ _
  rw [← htraj]
  exact key

/-! ## Ordinary sectors -/

/-- **Ordinary sectors with the `n`-independent path constant**: for `p = 0` or `p' = 0`, after any `a` gates
and `s ≥ witNord` further gates, `D(Φ^{a+s}ρ‖E Φ^{a+s}ρ) ≤ tmin`. No condition on the size of the system. -/
theorem secLeI_ordinary_pf (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {p p' : ℕ} (hs0 : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) (a : ℕ) {s : ℕ}
    (hs : witNord n q k Δ θ ≤ s) : SecLeI n q p p' (a + s) (midTmin k θ) := by
  intro α _ _ ρ0 hρ0 hpd0
  set ρ := annChan p p' α a ρ0 with hρdef
  have hρpd : ρ.PosDef := posDef_annChan p p' α hn2 a hpd0
  have hρtr : ρ.trace.re = 1 := by rw [hρdef, trace_annChan p p' α hn2]; exact hρ0.2
  rw [annChan_add]
  have ht := midTmin_pos (k := k) hθ
  have hC : 0 ≤ pfCpath q k Δ :=
    mul_nonneg (le_trans (by norm_num) (pfKleaf_ge_four (by omega) hΔ)) (by unfold pfGamma; positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hc : 0 ≤ pfCpath q k Δ * ((n : ℝ) - 1) := mul_nonneg hC (by linarith)
  have hN : (1 + witA n q k Δ θ) * arbLam n q k θ ≤ s := le_witNord.trans (by exact_mod_cast hs)
  have heng := annEngine hq hk hn2 hθ hθ2 p p' hpk _ _ 0 hc (pfCpath_mul_le_witA (θ := θ) hq hΔ) le_rfl
    α ρ hρpd hρtr s hN ?_
  · linarith
  intro s' _
  set σ := annChan p p' α s' ρ with hσdef
  have hσpd : σ.PosDef := posDef_annChan p p' α hn2 s' hρpd
  have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_annChan p p' α hn2]; exact hρtr
  obtain ⟨v, hv⟩ := vAvg hn2 p p' α σ n (by omega) le_rfl
  have h1 := Drel_haarCE_le_pfCpath_vEdgeSum p p' α hq hΔ hgap hs0 hpk hn2 v hσpd hσtr
  rw [vEdgeSum_eq_sum_range] at h1
  have h3 := mul_le_mul_of_nonneg_left hv hC
  have e : pfCpath q k Δ * (((n : ℝ) - 1) * gAvg p p' α σ) =
      pfCpath q k Δ * ((n : ℝ) - 1) * gAvg p p' α σ := by ring
  linarith

end StrongKDesign

end
