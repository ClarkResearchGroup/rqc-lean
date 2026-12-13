import RqcLean.Entropy.JSBounds
import RqcLean.Entropy.JSLog
import RqcLean.Entropy.JSMetric
import StrongKDesign.Tools.SweepProduction

/-!
# Entropy produced by a bounded-overlap sweep (Eisert notes Lemma 4.2, Jensen–Shannon route)

Setting of `StrongKDesign/Tools/SweepProduction.lean`: conditional expectations `F₀, …, F_{M−1}` with index constant
`c ≥ 1` (`X ≤ c F_j X` for `X ⪰ 0`), each failing to commute with at most `g` later and at most `g` earlier
updates, applied to `ρ ≻ 0` (`ρ_j = sweepState F ρ j`). With the triangle inequality of `√JS` on positive
definite matrices (Virosztek, `sqrt_qjs_triangle` in `RqcLean/Entropy/JSMetric.lean`), Eisert's argument
(4.16)–(4.17) gives

  `Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 16 (c + 1) g² · Σ_{j<M} D(ρ_j‖F_j ρ_j) = 16 (c + 1) g² · (S(ρ_M) − S(ρ₀))`,

and the same bounds hold with `4 (5 + 26/5 · log c)` in place of `16 (c + 1)`. The two versions differ only in
the comparison `D(ρ‖σ) ≤ K · JS(ρ, σ)` for `ρ ≤ c σ` that is used in step 4 below: `K = 8 (c + 1)`
(`Drel_le_mul_qjs`) or `K = 10 + 52/5 · log c` (`Drel_le_log_mul_qjs`). The argument is carried out once for an
abstract `K ≥ 0` and gives the constant `2 K g²`.

## Proof

Fix `i`, let `S` be the later updates that do not commute with `F_i`, `P_m` the pruned suffixes (updates in `S`
skipped) and `x_m = P_m ρ_m`, so `x_M = ρ_M` and `ω = x_{i+1}` is fixed by `F_i`. With `β = F_i ρ_M`:

1. `√JS(ρ_M, β) ≤ √JS(ρ_M, ω) + √JS(F_i ω, F_i ρ_M) ≤ 2 √JS(ρ_M, ω)` (triangle inequality, L3 for `F_i`);
2. `√JS(ω, ρ_M) ≤ Σ_{i<m<M} √JS(x_m, x_{m+1}) ≤ Σ_{m∈S} √JS(ρ_m, ρ_{m+1})` (triangle inequality along the chain;
   `x_m = x_{m+1}` for `m ∉ S`, and L3 for `P_{m+1}` for `m ∈ S`);
3. Cauchy–Schwarz: `JS(ρ_M, β) ≤ 4 |S| Σ_{m∈S} JS(ρ_m, ρ_{m+1})`;
4. `D(ρ_M‖β) ≤ K · JS(ρ_M, β)` (`ρ_M ≤ c β`; L5′ for `K = 8 (c + 1)`) and
   `JS(ρ_m, ρ_{m+1}) ≤ ½ D(ρ_m‖ρ_{m+1})` (L4).

So `D(ρ_M‖F_i ρ_M) ≤ 2 K g Σ_{m∈S_i} D(ρ_m‖F_m ρ_m)`, and each `m` lies in at most `g` of the `S_i`.

## Main results

* Jensen–Shannon form (no comparison constant): `qjs_sweep_last_le_of_later` (`JS(ρ_M, F_i ρ_M) ≤ 2 g Σ_{j∈S_i} D`),
  `sum_qjs_sweep_le_of_overlap` (constant `2 g²`), `sum_qjs_sweep_le_vnEntropy_of_overlap` (entropy form);
* `sweepConstJS g c = 16 (c + 1) g²` and `sweepConstJSLog g c = 4 (5 + 26/5 · log c) g²`;
* for an abstract comparison constant `K`: `Drel_sweep_last_le_of_later_of_qjs_le` (one `i`, constant `2 K g`) and
  `sum_Drel_sweep_le_of_overlap_of_qjs_le` (sum form, constant `2 K g²`);
* with `16 (c + 1)`: `Drel_sweep_last_le_of_later_js` (one `i`), `sum_Drel_sweep_le_of_overlap_js` (sum form),
  `sum_Drel_sweep_le_vnEntropy_of_overlap_js` (entropy form, `ρ` a positive definite state);
* with `4 (5 + 26/5 · log c)`: `Drel_sweep_last_le_of_later_js_log`, `sum_Drel_sweep_le_of_overlap_js_log`,
  `sum_Drel_sweep_le_vnEntropy_of_overlap_js_log`;
* `sum_Drel_sweepState_eq_vnEntropy_sub`: `Σ_{j<M} D(ρ_j‖F_j ρ_j) = S(ρ_M) − S(ρ)` for a positive definite state.
-/

noncomputable section

namespace StrongKDesign

open Rqc
open Matrix
open scoped ComplexOrder

/-- **The sweep constant** `16 (c + 1) g²` of Eisert Lemma 4.2 by the Jensen–Shannon route. -/
def sweepConstJS (g : ℕ) (c : ℝ) : ℝ := 16 * (c + 1) * (g : ℝ) ^ 2

/-- **The sweep constant** `4 (5 + 26/5 · log c) g²` of Eisert Lemma 4.2 by the Jensen–Shannon route with the
logarithmic comparison `Drel_le_log_mul_qjs`. -/
def sweepConstJSLog (g : ℕ) (c : ℝ) : ℝ := 4 * (5 + 26 / 5 * Real.log c) * (g : ℝ) ^ 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- **Eisert Lemma 4.2, one edge, Jensen–Shannon form.** Let `F₀, …, F_{M−1}` be conditional expectations,
`ρ ≻ 0` and `i < M` such that at most `g` later updates `j > i` fail to commute with `F_i`. Then
`JS(ρ_M, F_i ρ_M) ≤ 2 g Σ_{j∈S_i} D(ρ_j‖F_j ρ_j)`, where `S_i` is the set of those later updates (steps 1–3 and L4). -/
theorem qjs_sweep_last_le_of_later
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} (hF : ∀ j < M, IsCondExp (F j))
    {ρ : Mat} (hρ : ρ.PosDef) {i : ℕ} (hi : i < M) (hg : ((sweepNonComm F M i).filter (i < ·)).card ≤ g) :
    qjs (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      2 * g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
        Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hTri : ∀ {ρ σ τ : Mat}, ρ.PosDef → σ.PosDef → τ.PosDef → √(qjs ρ τ) ≤ √(qjs ρ σ) + √(qjs σ τ) :=
    fun hρ hσ hτ => sqrt_qjs_triangle hρ hσ hτ
  have hst := sweepState_posDef_trace F hF hρ
  obtain ⟨R, hR⟩ : ∃ R, R = sweepState F ρ := ⟨_, rfl⟩
  rw [← hR] at hst ⊢
  have hRsucc : ∀ j, R (j + 1) = F j (R j) := fun j => by rw [hR]; rfl
  obtain ⟨S, hS⟩ : ∃ S, S = (sweepNonComm F M i).filter (i < ·) := ⟨_, rfl⟩
  rw [← hS]
  have hSmem : ∀ j, j ∈ S ↔ (j < M ∧ F i ∘ₗ F j ≠ F j ∘ₗ F i) ∧ i < j := fun j => by
    rw [hS, Finset.mem_filter, mem_sweepNonComm]
  have hScard : S.card ≤ g := by
    rw [hS]
    exact hg
  have hSsub : S ⊆ Finset.Ico (i + 1) M := fun j hj => by
    obtain ⟨⟨h1, -⟩, h2⟩ := (hSmem j).1 hj
    exact Finset.mem_Ico.2 ⟨by omega, h1⟩
  -- the pruned updates `G l` (identity on `S`) and the pruned suffixes `P m`
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Mat →ₗ[ℂ] Mat, G = fun l => if l ∈ S then LinearMap.id else F l := ⟨_, rfl⟩
  have hGce : ∀ l < M, IsCondExp (G l) := fun l hl => by
    rw [hG]
    by_cases h : l ∈ S
    · simp only [h, ↓reduceIte]; exact isCondExp_linearMap_id
    · simp only [h, ↓reduceIte]; exact hF l hl
  have hGin : ∀ l ∈ S, ∀ X, G l X = X := fun l h X => by
    rw [hG]; simp only [h, ↓reduceIte, LinearMap.id_apply]
  have hGout : ∀ l ∉ S, ∀ X, G l X = F l X := fun l h X => by
    rw [hG]; simp only [h, ↓reduceIte]
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → Mat →ₗ[ℂ] Mat, P = fun m => sweepComp G m (M - m) := ⟨_, rfl⟩
  have hP : ∀ m, (∀ X : Mat, X.PosSemidef → (P m X).PosSemidef) ∧ (∀ X : Mat, (P m X).trace = X.trace) ∧
      P m 1 = 1 := fun m => by
    rw [hPdef]
    exact sweepComp_props G (M - m) m fun l hl1 hl2 => hGce l (by omega)
  have hPpd : ∀ m (X : Mat), X.PosDef → (P m X).PosDef := fun m X hX =>
    posDef_map_of_unital (P m) (hP m).1 (hP m).2.2 hX
  have hPstep : ∀ m < M, ∀ Y, P m Y = P (m + 1) (G m Y) := by
    intro m hm Y
    obtain ⟨k, hk⟩ : ∃ k, M - m = k + 1 := ⟨M - (m + 1), by omega⟩
    have hk' : M - (m + 1) = k := by omega
    rw [hPdef]
    show sweepComp G m (M - m) Y = sweepComp G (m + 1) (M - (m + 1)) (G m Y)
    rw [hk, hk']
    rfl
  have hPM : ∀ Y, P M Y = Y := fun Y => by
    rw [hPdef]
    show sweepComp G M (M - M) Y = Y
    rw [Nat.sub_self]
    rfl
  -- the reference state `β = F_i ρ_M`
  have hRM := hst M le_rfl
  have hFi := hF i hi
  obtain ⟨β, hβ⟩ : ∃ β, β = F i (R M) := ⟨_, rfl⟩
  rw [← hβ]
  have hβpd : β.PosDef := by rw [hβ]; exact hFi.posDef hRM.1
  have hβtr : (R M).trace.re = β.trace.re := by rw [hβ, hFi.trace]
  -- `P_{i+1}` commutes with `F_i`, so `ω = P_{i+1} ρ_{i+1}` is fixed by `F_i`
  have hcommP : ∀ X, F i (P (i + 1) X) = P (i + 1) (F i X) := by
    intro X
    rw [hPdef]
    refine sweepComp_comm G (F i) (M - (i + 1)) (i + 1) (fun l hl1 hl2 Y => ?_) X
    by_cases hlS : l ∈ S
    · simp only [hGin l hlS]
    · simp only [hGout l hlS]
      exact comm_of_not_mem_sweepNonComm (by omega)
        (fun h => hlS ((hSmem l).2 ⟨mem_sweepNonComm.1 h, by omega⟩)) Y
  obtain ⟨ω, hω⟩ : ∃ ω, ω = P (i + 1) (R (i + 1)) := ⟨_, rfl⟩
  have hωfix : F i ω = ω := by
    rw [hω, hcommP, hRsucc i, hFi.idem]
  have hωpd : ω.PosDef := by rw [hω]; exact hPpd _ _ (hst (i + 1) hi).1
  have hωtr : ω.trace.re = (R M).trace.re := by
    rw [hω, (hP _).2.1, (hst (i + 1) hi).2, hRM.2]
  -- Jensen–Shannon divergences of consecutive states and their bound by `½ D`
  have hJSj : ∀ m < M, 0 ≤ qjs (R m) (R (m + 1)) ∧ 2 * qjs (R m) (R (m + 1)) ≤ Drel (R m) (F m (R m)) := by
    intro m hmM
    have hRm := hst m hmM.le
    have hRm1 := hst (m + 1) hmM
    have htrm : (R m).trace.re = (R (m + 1)).trace.re := by rw [hRm.2, hRm1.2]
    refine ⟨qjs_nonneg_of_trace_re_eq hRm.1 hRm1.1 htrm, ?_⟩
    rw [← hRsucc]
    exact two_mul_qjs_le_Drel hRm.1 hRm1.1 htrm
  -- step 2: the chain from `ω` to `ρ_M`
  have hchain : √(qjs ω (R M)) ≤ ∑ m ∈ S, √(qjs (R m) (R (m + 1))) := by
    have h := sqrt_qjs_le_sum_Ico hTri (fun m => P m (R m)) (a := i + 1) (b := M) (by omega)
      (fun m _ hm2 => hPpd _ _ (hst m hm2).1)
    simp only [hPM] at h
    rw [← hω] at h
    refine h.trans ?_
    have h2 : ∀ m ∈ Finset.Ico (i + 1) M, √(qjs (P m (R m)) (P (m + 1) (R (m + 1))))
        ≤ if m ∈ S then √(qjs (R m) (R (m + 1))) else 0 := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [hPstep m hm.2]
      by_cases hmS : m ∈ S
      · simp only [hmS, ↓reduceIte]
        rw [hGin m hmS]
        exact Real.sqrt_le_sqrt (qjs_map_le_of_unital (P (m + 1)) (hP _).1 (hP _).2.1 (hP _).2.2
          (hst m hm.2.le).1 (hst (m + 1) hm.2).1)
      · simp only [hmS, ↓reduceIte]
        rw [hGout m hmS, ← hRsucc, qjs_self_eq_zero, Real.sqrt_zero]
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSsub]
  -- step 1: the doubling step
  have hdouble : √(qjs (R M) β) ≤ 2 * √(qjs ω (R M)) := by
    have h1 := hTri hRM.1 hωpd hβpd
    have h2 : qjs ω β ≤ qjs ω (R M) := by
      have h := qjs_map_le_of_unital (F i) hFi.posSemidef hFi.trace hFi.map_one hωpd hRM.1
      rwa [hωfix, ← hβ] at h
    rw [qjs_comm (R M) ω] at h1
    linarith [Real.sqrt_le_sqrt h2]
  -- step 3: Cauchy–Schwarz
  have hJSM : qjs (R M) β ≤ 4 * S.card * ∑ m ∈ S, qjs (R m) (R (m + 1)) := by
    have h0 : 0 ≤ qjs (R M) β := qjs_nonneg_of_trace_re_eq hRM.1 hβpd hβtr
    have hs := hdouble.trans (mul_le_mul_of_nonneg_left hchain (by norm_num))
    have hcs : (∑ m ∈ S, √(qjs (R m) (R (m + 1)))) ^ 2 ≤ S.card * ∑ m ∈ S, √(qjs (R m) (R (m + 1))) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsq : ∑ m ∈ S, √(qjs (R m) (R (m + 1))) ^ 2 = ∑ m ∈ S, qjs (R m) (R (m + 1)) :=
      Finset.sum_congr rfl fun m hm => Real.sq_sqrt (hJSj m ((hSmem m).1 hm).1.1).1
    have hsq0 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt h0, mul_pow] at hsq0
    rw [hsq] at hcs
    nlinarith
  -- step 4: comparison with the relative entropy
  have hL4 : ∑ m ∈ S, qjs (R m) (R (m + 1)) ≤ (1 / 2) * ∑ m ∈ S, Drel (R m) (F m (R m)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm => by linarith [(hJSj m ((hSmem m).1 hm).1.1).2]
  have hDnn : 0 ≤ ∑ m ∈ S, Drel (R m) (F m (R m)) :=
    Finset.sum_nonneg fun m hm => by
      have h := hJSj m ((hSmem m).1 hm).1.1
      linarith
  have hScard' : (S.card : ℝ) ≤ g := by exact_mod_cast hScard
  calc qjs (R M) β ≤ 4 * S.card * ∑ m ∈ S, qjs (R m) (R (m + 1)) := hJSM
    _ ≤ 4 * S.card * ((1 / 2) * ∑ m ∈ S, Drel (R m) (F m (R m))) :=
        mul_le_mul_of_nonneg_left hL4 (by positivity)
    _ = 2 * S.card * ∑ m ∈ S, Drel (R m) (F m (R m)) := by ring
    _ ≤ 2 * g * ∑ m ∈ S, Drel (R m) (F m (R m)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScard' (by norm_num)) hDnn

/-- **Eisert Lemma 4.2, one edge (Jensen–Shannon route), with an abstract comparison constant.** Let
`F₀, …, F_{M−1}` be conditional expectations with index constant `c` (`X ≤ c F_j X` for `X ⪰ 0`), and let `K ≥ 0`
be such that `D(ρ'‖σ') ≤ K · JS(ρ', σ')` for positive definite `ρ' ≤ c σ'` with `re tr ρ' = re tr σ'`. For `ρ ≻ 0`
and `i < M` such that at most `g` later updates `j > i` fail to commute with `F_i`:
`D(ρ_M‖F_i ρ_M) ≤ 2 K g Σ_{j∈S_i} D(ρ_j‖F_j ρ_j)`, where `S_i` is the set of those later updates. -/
theorem Drel_sweep_last_le_of_later_of_qjs_le
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c K : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hK0 : 0 ≤ K)
    (hK : ∀ ρ' σ' : Mat, ρ'.PosDef → σ'.PosDef → ρ'.trace.re = σ'.trace.re → (c • σ' - ρ').PosSemidef →
      Drel ρ' σ' ≤ K * qjs ρ' σ')
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) {i : ℕ} (hi : i < M) (hg : ((sweepNonComm F M i).filter (i < ·)).card ≤ g) :
    Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      2 * K * g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
        Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have h := qjs_sweep_last_le_of_later F hF hρ hi hg
  have hRM := sweepState_posDef_trace F hF hρ M le_rfl
  have hFi := hF i hi
  have hL5 := hK _ _ hRM.1 (hFi.posDef hRM.1) (by rw [hFi.trace]) (hidx i hi _ hRM.1.posSemidef)
  calc _ ≤ K * qjs (sweepState F ρ M) (F i (sweepState F ρ M)) := hL5
    _ ≤ K * (2 * g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
          Drel (sweepState F ρ j) (F j (sweepState F ρ j))) := mul_le_mul_of_nonneg_left h hK0
    _ = _ := by ring

/-- **Eisert Lemma 4.2, one edge (Jensen–Shannon route).** For conditional expectations `F₀, …, F_{M−1}` with
index constant `c ≥ 1`, `ρ ≻ 0` and `i < M` such that at most `g` later updates `j > i` fail to commute with `F_i`:
`D(ρ_M‖F_i ρ_M) ≤ 16 (c + 1) g Σ_{j∈S_i} D(ρ_j‖F_j ρ_j)`, where `S_i` is the set of those later updates. -/
theorem Drel_sweep_last_le_of_later_js
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) {i : ℕ} (hi : i < M) (hg : ((sweepNonComm F M i).filter (i < ·)).card ≤ g) :
    Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      16 * (c + 1) * g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
        Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  refine (Drel_sweep_last_le_of_later_of_qjs_le F hF (K := 8 * (c + 1)) (by linarith)
    (fun _ _ h1 h2 h3 h4 => Drel_le_mul_qjs h1 h2 h3 hc h4) hidx hρ hi hg).trans (le_of_eq ?_)
  ring

/-- **Eisert Lemma 4.2, one edge (Jensen–Shannon route, logarithmic constant).** Under the hypotheses of
`Drel_sweep_last_le_of_later_js`: `D(ρ_M‖F_i ρ_M) ≤ 4 (5 + 26/5 · log c) g Σ_{j∈S_i} D(ρ_j‖F_j ρ_j)`. -/
theorem Drel_sweep_last_le_of_later_js_log
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) {i : ℕ} (hi : i < M) (hg : ((sweepNonComm F M i).filter (i < ·)).card ≤ g) :
    Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      4 * (5 + 26 / 5 * Real.log c) * g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
        Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hlog := Real.log_nonneg hc
  refine (Drel_sweep_last_le_of_later_of_qjs_le F hF (K := 10 + 52 / 5 * Real.log c) (by linarith)
    (fun _ _ h1 h2 h3 h4 => Drel_le_log_mul_qjs h1 h2 h3 hc h4) hidx hρ hi hg).trans (le_of_eq ?_)
  ring

/-- **Eisert Lemma 4.2, sum form (Jensen–Shannon route), with one-sided overlaps and an abstract comparison
constant.** Let `F₀, …, F_{M−1}` be conditional expectations with index constant `c` (`X ≤ c F_j X` for `X ⪰ 0`)
such that each `F_i` fails to commute with at most `g` later and at most `g` earlier `F_j` (`j < M`), let `K ≥ 0` be
such that `D(ρ'‖σ') ≤ K · JS(ρ', σ')` for positive definite `ρ' ≤ c σ'` with `re tr ρ' = re tr σ'`, and let `ρ ≻ 0`,
`ρ_j = sweepState F ρ j`. Then `Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 2 K g² Σ_{j<M} D(ρ_j‖F_j ρ_j)`. -/
theorem sum_Drel_sweep_le_of_overlap_of_qjs_le
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c K : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hK0 : 0 ≤ K)
    (hK : ∀ ρ' σ' : Mat, ρ'.PosDef → σ'.PosDef → ρ'.trace.re = σ'.trace.re → (c • σ' - ρ').PosSemidef →
      Drel ρ' σ' ≤ K * qjs ρ' σ')
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      2 * K * (g : ℝ) ^ 2 * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hDnn : ∀ j < M, 0 ≤ Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
    intro j hj
    obtain ⟨hpd, -⟩ := sweepState_posDef_trace F hF hρ j hj.le
    exact Drel_nonneg_of_trace_re_eq hpd ((hF j hj).posDef hpd) (by rw [(hF j hj).trace])
  have hcnt : ∀ j < M,
      ((Finset.range M).filter (fun i => j ∈ (sweepNonComm F M i).filter (i < ·))).card ≤ g := by
    intro j hj
    refine (Finset.card_le_card fun i hi => ?_).trans (hearlier j hj)
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_filter, mem_sweepNonComm] at hi
    exact Finset.mem_filter.2 ⟨mem_sweepNonComm.2 ⟨hi.1, Ne.symm hi.2.1.2⟩, hi.2.2⟩
  have hS : ∀ i < M, (sweepNonComm F M i).filter (i < ·) ⊆ Finset.range M := fun i _ j hj => by
    rw [Finset.mem_filter, mem_sweepNonComm] at hj
    exact Finset.mem_range.2 hj.1.1
  have hKg : 0 ≤ 2 * K * (g : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hK0) (Nat.cast_nonneg _)
  calc ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M))
      ≤ ∑ i ∈ Finset.range M, 2 * K * (g : ℝ) * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
          Drel (sweepState F ρ j) (F j (sweepState F ρ j)) :=
        Finset.sum_le_sum fun i hi => Drel_sweep_last_le_of_later_of_qjs_le F hF hK0 hK hidx hρ
          (Finset.mem_range.1 hi) (hlater i (Finset.mem_range.1 hi))
    _ = 2 * K * (g : ℝ) * ∑ i ∈ Finset.range M, ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
          Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * K * (g : ℝ) * ((g : ℝ) * ∑ j ∈ Finset.range M,
          Drel (sweepState F ρ j) (F j (sweepState F ρ j))) :=
        mul_le_mul_of_nonneg_left (sum_sum_le_mul_sum_of_card_le (fun i => (sweepNonComm F M i).filter (i < ·))
          (fun j => Drel (sweepState F ρ j) (F j (sweepState F ρ j))) hS hDnn hcnt) hKg
    _ = 2 * K * (g : ℝ) ^ 2 * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
        ring

/-- **Eisert Lemma 4.2, sum form (Jensen–Shannon route), with one-sided overlaps.** Let `F₀, …, F_{M−1}` be
conditional expectations with index constant `c ≥ 1` (`X ≤ c F_j X` for `X ⪰ 0`) such that each `F_i` fails to
commute with at most `g` later and at most `g` earlier `F_j` (`j < M`), and let `ρ ≻ 0`, `ρ_j = sweepState F ρ j`. Then
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 16 (c + 1) g² Σ_{j<M} D(ρ_j‖F_j ρ_j)`. -/
theorem sum_Drel_sweep_le_of_overlap_js
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConstJS g c * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  refine (sum_Drel_sweep_le_of_overlap_of_qjs_le F hF (K := 8 * (c + 1)) (by linarith)
    (fun _ _ h1 h2 h3 h4 => Drel_le_mul_qjs h1 h2 h3 hc h4) hidx hlater hearlier hρ).trans (le_of_eq ?_)
  unfold sweepConstJS
  ring

/-- **Eisert Lemma 4.2, sum form (Jensen–Shannon route, logarithmic constant), with one-sided overlaps.** Under
the hypotheses of `sum_Drel_sweep_le_of_overlap_js`:
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 4 (5 + 26/5 · log c) g² Σ_{j<M} D(ρ_j‖F_j ρ_j)`. -/
theorem sum_Drel_sweep_le_of_overlap_js_log
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConstJSLog g c * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hlog := Real.log_nonneg hc
  refine (sum_Drel_sweep_le_of_overlap_of_qjs_le F hF (K := 10 + 52 / 5 * Real.log c) (by linarith)
    (fun _ _ h1 h2 h3 h4 => Drel_le_log_mul_qjs h1 h2 h3 hc h4) hidx hlater hearlier hρ).trans (le_of_eq ?_)
  unfold sweepConstJSLog
  ring

/-- **The entropy produced by a sweep.** For conditional expectations `F₀, …, F_{M−1}` and a positive definite
state `ρ`, `ρ_j = sweepState F ρ j`: `Σ_{j<M} D(ρ_j‖F_j ρ_j) = S(ρ_M) − S(ρ)`. -/
theorem sum_Drel_sweepState_eq_vnEntropy_sub
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M : ℕ} (hF : ∀ j < M, IsCondExp (F j)) {ρ : Mat} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j))
      = vnEntropy (sweepState F ρ M) - vnEntropy ρ := by
  have hs : ∑ j ∈ Finset.range M,
      (vnEntropy (sweepState F ρ (j + 1)) - vnEntropy (sweepState F ρ j))
      = vnEntropy (sweepState F ρ M) - vnEntropy (sweepState F ρ 0) :=
    Finset.sum_range_sub (fun j => vnEntropy (sweepState F ρ j)) M
  show _ = vnEntropy (sweepState F ρ M) - vnEntropy (sweepState F ρ 0)
  rw [← hs]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  obtain ⟨hpd, htrj⟩ := sweepState_posDef_trace F hF hρ j hj'.le
  exact (hF j hj').Drel_eq_vnEntropy_sub' hpd.posSemidef (by rw [htrj, htr])

/-- **Eisert Lemma 4.2 (4.11), Jensen–Shannon route, with one-sided overlaps.** Under the hypotheses of
`sum_Drel_sweep_le_of_overlap_js`, for a positive definite state `ρ`:
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 16 (c + 1) g² (S(ρ_M) − S(ρ))`. -/
theorem sum_Drel_sweep_le_vnEntropy_of_overlap_js
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConstJS g c * (vnEntropy (sweepState F ρ M) - vnEntropy ρ) := by
  have h := sum_Drel_sweep_le_of_overlap_js F hF hc hidx hlater hearlier hρ
  rwa [sum_Drel_sweepState_eq_vnEntropy_sub F hF hρ htr] at h

/-- **Eisert Lemma 4.2 (4.11), Jensen–Shannon route with the logarithmic constant, with one-sided overlaps.**
Under the hypotheses of `sum_Drel_sweep_le_of_overlap_js`, for a positive definite state `ρ`:
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 4 (5 + 26/5 · log c) g² (S(ρ_M) − S(ρ))`. -/
theorem sum_Drel_sweep_le_vnEntropy_of_overlap_js_log
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConstJSLog g c * (vnEntropy (sweepState F ρ M) - vnEntropy ρ) := by
  have h := sum_Drel_sweep_le_of_overlap_js_log F hF hc hidx hlater hearlier hρ
  rwa [sum_Drel_sweepState_eq_vnEntropy_sub F hF hρ htr] at h

/-- **Eisert Lemma 4.2, sum form, Jensen–Shannon form.** For conditional expectations `F₀, …, F_{M−1}` each failing
to commute with at most `g` later and at most `g` earlier `F_j`, and `ρ ≻ 0`:
`Σ_{i<M} JS(ρ_M, F_i ρ_M) ≤ 2 g² Σ_{j<M} D(ρ_j‖F_j ρ_j)`. -/
theorem sum_qjs_sweep_le_of_overlap
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} (hF : ∀ j < M, IsCondExp (F j))
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) :
    ∑ i ∈ Finset.range M, qjs (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      2 * (g : ℝ) ^ 2 * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hDnn : ∀ j < M, 0 ≤ Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
    intro j hj
    obtain ⟨hpd, -⟩ := sweepState_posDef_trace F hF hρ j hj.le
    exact Drel_nonneg_of_trace_re_eq hpd ((hF j hj).posDef hpd) (by rw [(hF j hj).trace])
  have hcnt : ∀ j < M,
      ((Finset.range M).filter (fun i => j ∈ (sweepNonComm F M i).filter (i < ·))).card ≤ g := by
    intro j hj
    refine (Finset.card_le_card fun i hi => ?_).trans (hearlier j hj)
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_filter, mem_sweepNonComm] at hi
    exact Finset.mem_filter.2 ⟨mem_sweepNonComm.2 ⟨hi.1, Ne.symm hi.2.1.2⟩, hi.2.2⟩
  have hS : ∀ i < M, (sweepNonComm F M i).filter (i < ·) ⊆ Finset.range M := fun i _ j hj => by
    rw [Finset.mem_filter, mem_sweepNonComm] at hj
    exact Finset.mem_range.2 hj.1.1
  have hg : 0 ≤ 2 * (g : ℝ) := by positivity
  calc ∑ i ∈ Finset.range M, qjs (sweepState F ρ M) (F i (sweepState F ρ M))
      ≤ ∑ i ∈ Finset.range M, 2 * (g : ℝ) * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
          Drel (sweepState F ρ j) (F j (sweepState F ρ j)) :=
        Finset.sum_le_sum fun i hi => qjs_sweep_last_le_of_later F hF hρ
          (Finset.mem_range.1 hi) (hlater i (Finset.mem_range.1 hi))
    _ = 2 * (g : ℝ) * ∑ i ∈ Finset.range M, ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
          Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (g : ℝ) * ((g : ℝ) * ∑ j ∈ Finset.range M,
          Drel (sweepState F ρ j) (F j (sweepState F ρ j))) :=
        mul_le_mul_of_nonneg_left (sum_sum_le_mul_sum_of_card_le (fun i => (sweepNonComm F M i).filter (i < ·))
          (fun j => Drel (sweepState F ρ j) (F j (sweepState F ρ j))) hS hDnn hcnt) hg
    _ = 2 * (g : ℝ) ^ 2 * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
        ring

/-- **Eisert Lemma 4.2, entropy form, Jensen–Shannon form.** Under the hypotheses of `sum_qjs_sweep_le_of_overlap`,
for a positive definite state `ρ`: `Σ_{i<M} JS(ρ_M, F_i ρ_M) ≤ 2 g² (S(ρ_M) − S(ρ))`. -/
theorem sum_qjs_sweep_le_vnEntropy_of_overlap
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} (hF : ∀ j < M, IsCondExp (F j))
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range M, qjs (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      2 * (g : ℝ) ^ 2 * (vnEntropy (sweepState F ρ M) - vnEntropy ρ) := by
  have h := sum_qjs_sweep_le_of_overlap F hF hlater hearlier hρ
  rwa [sum_Drel_sweepState_eq_vnEntropy_sub F hF hρ htr] at h

end StrongKDesign

end
