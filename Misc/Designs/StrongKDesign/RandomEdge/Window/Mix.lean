import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.MixtureInvariance
import Misc.Designs.StrongKDesign.RandomEdge.Window.Static
import Misc.Designs.StrongKDesign.RandomEdge.Window.Bell
import Misc.Designs.StrongKDesign.RandomEdge.Window.Defs
import Misc.Designs.StrongKDesign.RandomEdge.Window.GateMix
import Designs.KCopies.Step4PairsAreRare.TwoDesign

/-!
# Entropy decay over blocks and decay of the pair weights (rows X4, (2a))

Notation of `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/Mixtures.lean`; `Φ = winAvg w`,
`w = (1 − b) v + b u`, `P = winP A`, `U = winAvg u`, `x(σ) = D(σ‖Eσ)` (`winX`).

## Main results

* **`win_decay`** (X4): let `x(σ) ≤ C D(σ‖E_e σ) + ε` for coarse `σ` with `BellCap` and crossing `e` (`WinStatic`), and
  let `Θ = Φ^H (s P + S)`, `s = (1 − b)^N`, `S` a mixture of mass `1 − s`, `b H ≥ 1`. If
  `2 C log((4 k log q · C + ε)/ε) ≤ s R`, then `Θ^R M` maps coarse states with `BellCap` to states with `x ≤ 2 ε`, for every
  mixture `M` of mass one. One block turns `x ≤ ε + y` into `x ≤ ε + (1 − s/(2C)) y` (`win_block`): the part `Φ^H P` gains
  the factor (`win_run`), the rest does not increase `x`.
* **`win_seed_weight`** ((2a)): for a state supported on `1 − pairProj`, the pair weights on `A` and on `Aᶜ` after
  `(P U)^j P` are at most `(2/5)^j + q²/q^(2m)`, `m ≤ |A|, |Aᶜ|`. One step (`win_cross_weight`,
  `win_seed_step`): one crossing gate followed by `P` takes the weight `t` of a part to at most
  `(2 t + q²/q^(2m))/(q² + 1)`.

The mass of the blocks "quiet, exactly one crossing gate" is in `win_oneCross_split` and `win_seed_eq`
(`Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/MixtureInvariance.lean`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## Relative entropy to the global twirl under mixtures -/

section Decay

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "SecM" => Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

/-- `x(τ) = D(τ‖Eτ)`. -/
def winX (τ : SecM) : ℝ := Rqc.Drel τ (haarCE p p' α τ)

/-- `x` is convex. -/
theorem winX_combo {τ τ' : SecM} (h : τ.PosDef) (h' : τ'.PosDef) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : winX (s • τ + t • τ') ≤ s * winX τ + t * winX τ' := by
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  unfold winX
  rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  exact Rqc.Drel_convex_comb_le h h' (hE.posDef h) (hE.posDef h') hs ht hst

theorem winX_ev_le {a : WinAlg n} (ha : GateMix 1 a) {τ : SecM} (h : τ.PosDef) (htr : τ.trace.re = 1) :
    winX (winEv q p p' α a τ) ≤ winX τ := ha.Drel_haarCE_le h htr

/-- A mixture of mass `t` acts as `t` times a mixture of mass one, on positive semidefinite matrices. -/
theorem win_normalize {t : ℝ} {a : WinAlg n} (ha : GateMix t a) :
    ∃ a' : WinAlg n, GateMix 1 a' ∧ ∀ τ : SecM, τ.PosSemidef →
      winEv q p p' α a τ = t • winEv q p p' α a' τ := by
  rcases ha.nonneg.eq_or_lt with h0 | h0
  · refine ⟨1, GateMix.one, fun τ hτ => ?_⟩
    subst h0
    rw [zero_smul]
    refine (ha.posSemidef hτ).trace_eq_zero_iff.1 ?_
    rw [ha.trace, Complex.ofReal_zero, zero_mul]
  · refine ⟨t⁻¹ • a, (ha.smul (inv_nonneg.2 h0.le)).congr (inv_mul_cancel₀ h0.ne'), fun τ _ => ?_⟩
    rw [winEv_smul_apply, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

/-- `P` maps everything to coarse operators. -/
theorem win_coarse_P (A : Finset (Fin n)) (τ : SecM) : Coarse A (winEv q p p' α (winP A) τ) := by
  have hc : ∀ Y, regionCE (q := q) p p' α A (regionCE p p' α Aᶜ Y) = regionCE p p' α Aᶜ (regionCE p p' α A Y) :=
    fun Y => LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) p p' α (disjoint_compl_right (a := A))) Y
  rw [winEv_winP_apply]
  constructor
  · rw [(isCondExp_regionCE p p' α A).idem]
  · rw [hc, (isCondExp_regionCE p p' α Aᶜ).idem]

/-- Gates inside the parts fix coarse operators. -/
theorem win_inner_coarse {A : Finset (Fin n)} {v : Edge n → ℝ} (hv : IsProbW v)
    (hs : ∀ e, IsConflict A e → v e = 0) {σ : SecM} (hc : Coarse A σ) : winEv q p p' α (winAvg v) σ = σ := by
  have h1 : winEv q p p' α (winP A) σ = σ := by rw [winEv_winP_apply, hc.2, hc.1]
  have h2 := LinearMap.congr_fun (win_inner_P (q := q) hv hs p p' α) σ
  rwa [winEv_mul_apply, h1] at h2

variable {w v u : Edge n → ℝ} {A : Finset (Fin n)} {b C ε : ℝ}

/-- One crossing gate on a coarse state: `x ≤ ε + y` becomes `x ≤ ε + (1 − 1/C) y`. -/
theorem win_cross_step (hu : IsProbW u) (hs : ∀ e, ¬ IsConflict A e → u e = 0) (hst : WinStaticAt q p p' A C ε)
    (hC : 1 ≤ C) {σ : SecM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) (hc : Coarse A σ) (hb : BellCap σ) {y : ℝ}
    (hy : winX σ ≤ ε + y) : winX (winEv q p p' α (winAvg u) σ) ≤ ε + (1 - 1 / C) * y := by
  have hC0 : 0 < C := by linarith
  have h1 := Drel_haarCE_avgGateCEw_le p p' α u hu.1 hu.2 hσ htr
  rw [← winEv_winAvg] at h1
  have h2 : (winX σ - ε) / C ≤ gAvgW p p' α u σ := by
    have h3 : (winX σ - ε) / C = ∑ e, u e * ((winX σ - ε) / C) := by rw [← Finset.sum_mul, hu.2, one_mul]
    rw [h3, gAvgW]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases he : IsConflict A e
    · refine mul_le_mul_of_nonneg_left ?_ (hu.1 e)
      rw [div_le_iff₀ hC0]
      have := hst α e he σ hσ htr hc hb
      unfold winX
      linarith
    · rw [hs e he, zero_mul, zero_mul]
  have h4 : winX (winEv q p p' α (winAvg u) σ) ≤ winX σ - (winX σ - ε) / C := h1.trans (sub_le_sub_left h2 _)
  have h5 : 0 ≤ 1 - 1 / C := by
    rw [sub_nonneg, div_le_one hC0]
    exact hC
  have h6 := mul_le_mul_of_nonneg_left (show winX σ - ε ≤ y by linarith) h5
  have h7 : winX σ - (winX σ - ε) / C = ε + (1 - 1 / C) * (winX σ - ε) := by ring
  linarith

/-- `H` gates on a coarse state. -/
theorem win_run_aux (h : WinSplit w A b v u) (hst : WinStaticAt q p p' A C ε)
    (hC : 1 ≤ C) {σ : SecM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) (hc : Coarse A σ) (hb : BellCap σ) {y : ℝ}
    (hy : winX σ ≤ ε + y) (H : ℕ) :
    winX (winEv q p p' α (winAvg w ^ H) σ) ≤ ε + (1 - (1 - (1 - b) ^ H) / C) * y := by
  have hb0 := h.b_pos
  have hb1 := h.b_le
  have mw := h.isProbW.gateMix
  induction H with
  | zero => simpa using hy
  | succ H ih =>
    have hU := win_cross_step h.cross h.cross_supp hst hC hσ htr hc hb hy
    have mU := h.cross.gateMix
    have hUpd := mU.posDef one_pos hσ
    have hUtr : (winEv q p p' α (winAvg u) σ).trace.re = 1 := by rw [mU.re_trace, htr, one_mul]
    have hU2 := (winX_ev_le (mw.pow_one H) hUpd hUtr).trans hU
    have e1 : winEv q p p' α (winAvg w ^ (H + 1)) σ = (1 - b) • winEv q p p' α (winAvg w ^ H) σ +
        b • winEv q p p' α (winAvg w ^ H) (winEv q p p' α (winAvg u) σ) := by
      have e2 : winEv q p p' α (winAvg w) σ = (1 - b) • σ + b • winEv q p p' α (winAvg u) σ := by
        rw [h.winAvg_eq, winEv_add_apply, winEv_smul_apply, winEv_smul_apply, win_inner_coarse h.inner h.inner_supp hc]
      rw [pow_succ, winEv_mul_apply, e2, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    rw [e1]
    refine (winX_combo ((mw.pow_one H).posDef one_pos hσ) ((mw.pow_one H).posDef one_pos hUpd) (by linarith) hb0.le
      (by ring)).trans ?_
    have h3 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - b by linarith)
    have h4 := mul_le_mul_of_nonneg_left hU2 hb0.le
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    rw [pow_succ]
    ring

/-- `H ≥ 1/b` gates on a coarse state: `x ≤ ε + y` becomes `x ≤ ε + (1 − 1/(2C)) y`. -/
theorem win_run (h : WinSplit w A b v u) (hst : WinStaticAt q p p' A C ε) (hC : 1 ≤ C) {H : ℕ} (hH : 1 ≤ b * H)
    {σ : SecM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) (hc : Coarse A σ) (hb : BellCap σ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : winX σ ≤ ε + y) : winX (winEv q p p' α (winAvg w ^ H) σ) ≤ ε + (1 - 1 / (2 * C)) * y := by
  have hC0 : 0 < C := by linarith
  refine (win_run_aux h hst hC hσ htr hc hb hy H).trans ?_
  have h1 : (1 - b) ^ H ≤ 1 / 2 := by
    have h2 : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
    have h3 : (1 - b) ^ H ≤ Real.exp (-1) :=
      calc (1 - b) ^ H ≤ Real.exp (-b) ^ H := pow_le_pow_left₀ (by linarith [h.b_le]) h2 H
        _ = Real.exp (-(b * H)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    refine h3.trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h4 : 1 / (2 * C) ≤ (1 - (1 - b) ^ H) / C := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) hC0.le
  have h5 := mul_le_mul_of_nonneg_right h4 hy0
  linarith

/-- One block `Θ = Φ^H (s P + S)`, `s = (1 − b)^N`, on any state with `BellCap`. -/
theorem win_block (hq : 2 ≤ q) (h : WinSplit w A b v u) (hst : WinStaticAt q p p' A C ε) (hC : 1 ≤ C) {H : ℕ}
    (hH : 1 ≤ b * H) {s : ℝ} (hs0 : 0 ≤ s) {S : WinAlg n} (hS : GateMix (1 - s) S)
    {τ : SecM} (hτ : τ.PosDef) (htr : τ.trace.re = 1) (hb : BellCap τ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : winX τ ≤ ε + y) :
    winX (winEv q p p' α (winAvg w ^ H * (s • winP A + S)) τ) ≤ ε + (1 - s / (2 * C)) * y := by
  have mw := h.isProbW.gateMix.pow_one H
  have mP := gateMix_winP A
  obtain ⟨S', hS', hSS⟩ := win_normalize (q := q) (p := p) (p' := p') (α := α) hS
  have e1 : winEv q p p' α (winAvg w ^ H * (s • winP A + S)) τ =
      s • winEv q p p' α (winAvg w ^ H) (winEv q p p' α (winP A) τ) +
        (1 - s) • winEv q p p' α (winAvg w ^ H * S') τ := by
    rw [winEv_mul_apply, winEv_add_apply, winEv_smul_apply, hSS τ hτ.posSemidef, map_add, LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower, winEv_mul_apply]
  have hPpd := mP.posDef one_pos hτ
  have hPtr : (winEv q p p' α (winP A) τ).trace.re = 1 := by rw [mP.re_trace, htr, one_mul]
  have h1 := win_run h hst hC hH hPpd hPtr (win_coarse_P A τ) (win_bellCap_gateMix hq mP hb) hy0
    ((winX_ev_le mP hτ htr).trans hy)
  have h2 := (winX_ev_le (mw.mul_one' hS') hτ htr).trans hy
  rw [e1]
  refine (winX_combo (mw.posDef one_pos hPpd) ((mw.mul_one' hS').posDef one_pos hτ) hs0 hS.nonneg (by ring)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hs0) (mul_le_mul_of_nonneg_left h2 hS.nonneg)).trans (le_of_eq ?_)
  ring

end Decay

/-- **X4.** After `R` blocks `Θ = Φ^H (s P + S)`, `s = (1 − b)^N`, the relative entropy to the global twirl is at most
`2 ε`, whatever mixture `M` acts before. -/
theorem win_decay (hq : 2 ≤ q) {w v u : Edge n → ℝ} {A : Finset (Fin n)} {b C ε : ℝ} (h : WinSplit w A b v u)
    (hst : WinStatic q k A C ε) (hC : 1 ≤ C) (hε : 0 < ε) {H N R : ℕ} (hH : 1 ≤ b * H) {S M : WinAlg n}
    (hS : GateMix (1 - (1 - b) ^ N) S) (hM : GateMix 1 M)
    (hR : 2 * C * Real.log ((4 * k * Real.log q * C + ε) / ε) ≤ (1 - b) ^ N * R) :
    WinTail q k A ((winAvg w ^ H * ((1 - b) ^ N • winP A + S)) ^ R * M) (2 * ε) := by
  intro p p' hp α _ _ σ hσ htr hc hb
  have hC0 : 0 < C := by linarith
  have hs0 : 0 ≤ (1 - b) ^ N := pow_nonneg (by linarith [h.b_le]) N
  set s := (1 - b) ^ N with hs
  have hs1 : s ≤ 1 := by linarith [hS.nonneg]
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  set y : ℝ := 4 * k * Real.log q * C with hy
  have hy0 : 0 ≤ y := by positivity
  -- a crossing edge
  obtain ⟨e, he⟩ : ∃ e, IsConflict A e := by
    by_contra hne
    push Not at hne
    have h1 := h.cross.2
    rw [Finset.sum_eq_zero fun e _ => h.cross_supp e (hne e)] at h1
    exact zero_ne_one h1
  have hstart : winX σ ≤ ε + y := by
    have h1 := hst p p' hp α e he σ hσ htr hc hb
    have h2 := mul_le_mul_of_nonneg_left (win_free_start hq hp e hσ htr) hC0.le
    unfold winX
    linarith
  set Θ := winAvg w ^ H * (s • winP A + S) with hΘ
  have mΘ : GateMix 1 Θ := (h.isProbW.gateMix.pow_one H).mul_one'
    ((((gateMix_winP A).smul hs0).add hS).congr (by ring))
  set c : ℝ := 1 - s / (2 * C) with hc'
  have hc0 : 0 ≤ c := by
    have : s / (2 * C) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have key : ∀ R : ℕ, winX (winEv q p p' α (Θ ^ R * M) σ) ≤ ε + c ^ R * y := by
    intro R
    induction R with
    | zero =>
      rw [pow_zero, pow_zero, one_mul, one_mul]
      exact (winX_ev_le hM hσ htr).trans hstart
    | succ R ih =>
      have mR := (mΘ.pow_one R).mul_one' hM
      rw [pow_succ', mul_assoc, winEv_mul_apply]
      refine (win_block hq h (hst p p' hp) hC hH hs0 hS (mR.posDef one_pos hσ)
        (by rw [mR.re_trace, htr, one_mul]) (win_bellCap_gateMix hq mR hb) (mul_nonneg (pow_nonneg hc0 R) hy0)
        ih).trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  refine (key R).trans ?_
  have h1 : c ^ R ≤ ε / (y + ε) := by
    have h2 : c ≤ Real.exp (-(s / (2 * C))) := by linarith [Real.add_one_le_exp (-(s / (2 * C)))]
    have h3 : Real.log ((y + ε) / ε) ≤ s * R / (2 * C) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc c ^ R ≤ Real.exp (-(s / (2 * C))) ^ R := pow_le_pow_left₀ hc0 h2 R
      _ = Real.exp (-(s * R / (2 * C))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log ((y + ε) / ε)) := Real.exp_le_exp.2 (by linarith)
      _ = ε / (y + ε) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have h4 : c ^ R * y ≤ ε := by
    refine (mul_le_mul_of_nonneg_right h1 hy0).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hε hε]
  linarith

/-! ## Pair weights under crossing gates -/

section Seed

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "SecW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

omit [Fintype α] in
/-- The pair projector of all sites is the global pair projector. -/
theorem win_latPair_univ (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (n := n) (q := q) α Finset.univ i j = globalPair α i j := by
  have h : regionEpr (n := n) (q := q) Finset.univ = (Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [regionEpr_apply, Matrix.smul_apply, Rqc.eprOp_apply]
    simp [funext_iff, Reg]
  rw [latPair, globalPair, h]

/-- The twirl of both parts does not increase the pair weight of a part, for operators without global pairs. -/
theorem win_weight_P_le (hq : 2 ≤ q) {A B : Finset (Fin n)} (hB : B = A ∨ B = Aᶜ) (hBn : B.Nonempty)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) {X : SecW} (hX : X.PosSemidef)
    (h0 : (latPair (q := q) α Finset.univ i j * X).trace.re = 0) :
    (latPair (q := q) α B i j * winEv q (r + 1) (r' + 1) α (winP A) X).trace.re ≤
      (latPair (q := q) α B i j * X).trace.re := by
  have hq1 : 1 ≤ q := by omega
  have h1 : winEv q (r + 1) (r' + 1) α (winP A) X =
      regionCE (r + 1) (r' + 1) α B (regionCE (r + 1) (r' + 1) α Bᶜ X) := by
    rw [winEv_winP_apply]
    rcases hB with rfl | rfl
    · rfl
    · rw [compl_compl]
      exact LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) _ _ α (disjoint_compl_right (a := A))) X
  obtain ⟨a, b, ha, ha1, hb, -, -, hE⟩ := win_regionCE_latPair_gen (α := α) (q := q) hq B Bᶜ i j
  have e1 : B \ Bᶜ = B := by ext t; simp
  have e2 : B ∪ Bᶜ = Finset.univ := Finset.union_compl B
  have e3 : B ∩ Bᶜ = ∅ := Finset.inter_compl B
  rw [e1, e2] at hE
  rw [e3, bellU, Finset.card_empty, pow_zero, one_pow, inv_one] at ha1
  rw [h1, ← (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α B).trace_mul, win_regionCE_latPair_self hq hBn,
    ← (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α Bᶜ).trace_mul, hE, win_re_trace_combo, h0, mul_zero, add_zero]
  exact mul_le_of_le_one_left (Rqc.re_trace_mul_nonneg (posSemidef_latPair α hq1 B i j) hX) ha1

/-- One crossing gate on a coarse state without global pairs: the pair weight `t` of the part `B` becomes at most
`(2 t + q²/q^(2m))/(q² + 1)`. -/
theorem win_cross_weight (hq : 2 ≤ q) {m : ℕ} {B : Finset (Fin n)} (hm : m ≤ B.card) {e : Edge n}
    (he : IsConflict B e) (i : Fin (r + 1)) (j : Fin (r' + 1)) {σ : SecW}
    (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) (hc : Coarse B σ)
    (h0 : (latPair (q := q) α Finset.univ i j * σ).trace.re = 0) :
    (latPair (q := q) α B i j * gateCE (r + 1) (r' + 1) α e σ).trace.re ≤
      (2 * (latPair (q := q) α B i j * σ).trace.re + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2) / ((q : ℝ) ^ 2 + 1) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set t := (latPair (q := q) α B i j * σ).trace.re with ht
  have ht0 : 0 ≤ t := Rqc.re_trace_mul_nonneg (posSemidef_latPair α hq1 B i j) hσ.1
  -- one site less
  have h1 : ∀ x ∈ B, (latPair (q := q) α (B.erase x) i j * σ).trace.re ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 + t := by
    intro x hx
    obtain ⟨a, b, -, ha, -, hb, -, hE⟩ := win_regionCE_latPair (α := α) (q := q) hq (Finset.erase_subset x B) i j
    have e1 := (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α B).trace_mul (latPair α (B.erase x) i j) σ
    rw [hc.1] at e1
    rw [← e1, hE, win_re_trace_combo, Matrix.one_mul, hσ.2, mul_one]
    have h2 : bellU q (B.erase x) ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 := by
      unfold bellU
      rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow, ← pow_succ,
        Finset.card_erase_add_one hx]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hq1' hm) 2
    exact add_le_add (ha.trans h2) (mul_le_of_le_one_left ht0 hb)
  -- one site more
  have h2 : ∀ y ∉ B, (latPair (q := q) α (insert y B) i j * σ).trace.re ≤ ((q : ℝ) ^ 2)⁻¹ * t := by
    intro y hy
    obtain ⟨a, b, -, ha, -, -, -, hE⟩ := win_regionCE_latPair_gen (α := α) (q := q) hq (insert y B) Bᶜ i j
    have e1 := (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α Bᶜ).trace_mul (latPair α (insert y B) i j) σ
    rw [hc.2] at e1
    have s1 : insert y B \ Bᶜ = B := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_compl, not_not]
      tauto
    have s2 : insert y B ∪ Bᶜ = Finset.univ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_compl, Finset.mem_univ, iff_true]
      tauto
    have s3 : insert y B ∩ Bᶜ = {y} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
      constructor
      · tauto
      · rintro rfl
        exact ⟨Or.inl rfl, hy⟩
    rw [s1, s2] at hE
    rw [s3, bellU, Finset.card_singleton, pow_one] at ha
    rw [← e1, hE, win_re_trace_combo, h0, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right ha ht0
  have c1 : ((q : ℂ) ^ 2 + 1)⁻¹ = ((((q : ℝ) ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have c2 : ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) = (((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
  have fin : ∀ x ∈ B, ∀ y ∉ B, ((q : ℝ) ^ 2 + 1)⁻¹ * (latPair (q := q) α (B.erase x) i j * σ).trace.re +
      ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)) * (latPair (q := q) α (insert y B) i j * σ).trace.re ≤
        (2 * t + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2) / ((q : ℝ) ^ 2 + 1) := by
    intro x hx y hy
    refine (add_le_add (mul_le_mul_of_nonneg_left (h1 x hx) (by positivity))
      (mul_le_mul_of_nonneg_left (h2 y hy) (by positivity))).trans (le_of_eq ?_)
    field_simp
    ring
  rw [← (isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e).trace_mul]
  rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [gateCE_latPair_cross α hq e hx hy, c1, c2, win_re_trace_combo]
    exact fin _ hx _ hy
  · rw [gateCE_latPair_cross' α hq e hy hx, c1, c2, win_re_trace_combo]
    exact fin _ hy _ hx

/-- One crossing gate drawn from `u`, then `P`: the pair weight of a part goes from `t` to at most `(2 t + c)/5`,
`c = q²/q^(2m)`. -/
theorem win_seed_step (hq : 2 ≤ q) {u : Edge n → ℝ} {A B : Finset (Fin n)} (hB : B = A ∨ B = Aᶜ) (hu : IsProbW u)
    (hs : ∀ e, ¬ IsConflict B e → u e = 0) {m : ℕ} (hm : 1 ≤ m) (hBm : m ≤ B.card) (i : Fin (r + 1))
    (i' : Fin (r' + 1)) {σ : SecW} (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) (hco : Coarse B σ)
    (h0 : (latPair (q := q) α Finset.univ i i' * σ).trace.re = 0)
    (h1 : (latPair (q := q) α Finset.univ i i' * winEv q (r + 1) (r' + 1) α (winAvg u) σ).trace.re = 0) :
    (latPair (q := q) α B i i' * winEv q (r + 1) (r' + 1) α (winP A)
        (winEv q (r + 1) (r' + 1) α (winAvg u) σ)).trace.re ≤
      (2 * (latPair (q := q) α B i i' * σ).trace.re + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2) / 5 := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hBn : B.Nonempty := Finset.card_pos.1 (by omega)
  refine (win_weight_P_le hq hB hBn i i' (hu.gateMix.posSemidef hσ.1) h1).trans ?_
  have ht0 : 0 ≤ (latPair (q := q) α B i i' * σ).trace.re :=
    Rqc.re_trace_mul_nonneg (posSemidef_latPair α hq1 B i i') hσ.1
  have hc0 : 0 ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 := by positivity
  have hg := fun (e : Edge n) (he : IsConflict B e) => win_cross_weight hq hBm he i i' hσ hco h0
  have e2 : (latPair (q := q) α B i i' * winEv q (r + 1) (r' + 1) α (winAvg u) σ).trace.re =
      ∑ e, u e * (latPair (q := q) α B i i' * gateCE (r + 1) (r' + 1) α e σ).trace.re := by
    rw [winEv_winAvg, avgGateCEw_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [e2]
  generalize (latPair (q := q) α B i i' * σ).trace.re = t at ht0 hg ⊢
  generalize (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 = c at hc0 hg ⊢
  have h5 : (2 * t + c) / ((q : ℝ) ^ 2 + 1) ≤ (2 * t + c) / 5 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith only [hq2])
  have hgate : ∀ e, u e * (latPair (q := q) α B i i' * gateCE (r + 1) (r' + 1) α e σ).trace.re ≤
      u e * ((2 * t + c) / 5) := by
    intro e
    by_cases he : IsConflict B e
    · exact mul_le_mul_of_nonneg_left ((hg e he).trans h5) (hu.1 e)
    · rw [hs e he, zero_mul, zero_mul]
  refine (Finset.sum_le_sum fun e _ => hgate e).trans ?_
  rw [← Finset.sum_mul, hu.2, one_mul]

/-- No global pairs at any time, if there are none in the input. -/
theorem win_no_global {ρ : SecW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hP : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (i : Fin (r + 1)) (i' : Fin (r' + 1)) {a : WinAlg n}
    (ha : GateMix 1 a) : (latPair (q := q) α Finset.univ i i' * winEv q (r + 1) (r' + 1) α a ρ).trace.re = 0 := by
  rw [win_latPair_univ]
  have hQ : Rqc.InRepCommutant (parRepA (r + 1) (r' + 1) α) (1 - pairProj (n := n) (q := q) r r' α) := fun g => by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, inRepCommutant_pairProj α g]
  exact globalPair_weight_eq_zero (ha.posSemidef hρ.1) (by rw [ha.mul_ev hQ, hP]) i i'

/-- The seed produces coarse states. -/
theorem win_seed_coarse (A : Finset (Fin n)) (u : Edge n → ℝ) (j : ℕ) (ρ : SecW) :
    Coarse A (winEv q (r + 1) (r' + 1) α ((winP A * winAvg u) ^ j * winP A) ρ) := by
  rcases j with _ | j
  · rw [pow_zero, one_mul]
    exact win_coarse_P A ρ
  · rw [pow_succ', mul_assoc, mul_assoc, winEv_mul_apply]
    exact win_coarse_P A _

/-- **(2a).** The pair weights on both parts after the seed `(P U)^j P`, for an input without global pairs. -/
theorem win_seed_weight (hq : 2 ≤ q) {u : Edge n → ℝ} {A : Finset (Fin n)} (hu : IsProbW u)
    (hs : ∀ e, ¬ IsConflict A e → u e = 0) {m : ℕ} (hm : 1 ≤ m) (hA : m ≤ A.card) (hA' : m ≤ Aᶜ.card) {r r' : ℕ}
    {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) (hP : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ)
    (j : ℕ) (i : Fin (r + 1)) (i' : Fin (r' + 1)) :
    (latPair (q := q) α A i i' * winEv q (r + 1) (r' + 1) α ((winP A * winAvg u) ^ j * winP A) ρ).trace.re ≤
        (2 / 5) ^ j + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 ∧
      (latPair (q := q) α Aᶜ i i' * winEv q (r + 1) (r' + 1) α ((winP A * winAvg u) ^ j * winP A) ρ).trace.re ≤
        (2 / 5) ^ j + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have hc0 : 0 ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 := by positivity
  have mP := gateMix_winP A
  have mU := hu.gateMix
  suffices key : ∀ j, ∀ B : Finset (Fin n), B = A ∨ B = Aᶜ →
      (latPair (q := q) α B i i' * winEv q (r + 1) (r' + 1) α ((winP A * winAvg u) ^ j * winP A) ρ).trace.re ≤
        (2 / 5) ^ j + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 from ⟨key j A (Or.inl rfl), key j Aᶜ (Or.inr rfl)⟩
  intro j B hB
  have hBm : m ≤ B.card := by rcases hB with rfl | rfl <;> assumption
  have hsB : ∀ e, ¬ IsConflict B e → u e = 0 := by
    intro e he
    refine hs e fun h => he ?_
    rcases hB with rfl | rfl
    · exact h
    · unfold IsConflict at h ⊢
      simp only [Finset.mem_compl, not_not]
      tauto
  induction j with
  | zero =>
    have hσ := mP.mem_stateSet hρ
    rw [pow_zero, pow_zero, one_mul]
    have := (win_re_trace_effect (posSemidef_latPair α hq1 B i i') (posSemidef_one_sub_latPair α hq1 B i i') hσ.1).2
    rw [hσ.2] at this
    linarith
  | succ j ih =>
    have mj : GateMix 1 ((winP A * winAvg u) ^ j * winP A) := ((mP.mul_one' mU).pow_one j).mul_one' mP
    have hcoA := win_seed_coarse (α := α) (r := r) (r' := r') A u j ρ
    have hco : Coarse B (winEv q (r + 1) (r' + 1) α ((winP A * winAvg u) ^ j * winP A) ρ) := by
      rcases hB with rfl | rfl
      · exact hcoA
      · exact ⟨hcoA.2, by rw [compl_compl]; exact hcoA.1⟩
    have h1 := win_no_global hρ hP i i' (mU.mul_one' mj)
    rw [winEv_mul_apply] at h1
    have h2 := win_seed_step hq hB hu hsB hm hBm i i' (mj.mem_stateSet hρ) hco (win_no_global hρ hP i i' mj) h1
    rw [pow_succ' (winP A * winAvg u), mul_assoc, mul_assoc, winEv_mul_apply, winEv_mul_apply]
    refine h2.trans ?_
    rw [pow_succ (2 / 5 : ℝ) j]
    linarith only [ih, hc0]

end Seed

end StrongKDesign

end
