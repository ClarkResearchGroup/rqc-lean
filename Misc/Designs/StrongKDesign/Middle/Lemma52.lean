import Designs.KCopies.Step4PairsAreRare.TwoDesign
import RqcLean.Haar.Mixed.Twirl11
import Designs.Strong.Additive.HigherMoments.Criteria.LargeRegions
import Designs.KCopies.Pairs.Sectors
import Misc.Designs.StrongKDesign.Brickwork.Middle.Cor45
import Misc.Designs.StrongKDesign.Brickwork.Middle.Snake
import Designs.Strong.Additive.HigherMoments.Criteria.PairConstants
import Misc.Designs.StrongKDesign.PairLevels.SectorLemmas

/-!
# Eisert's Lemma 5.2: pairing weights after a two-design prefix: superseded part

The part of `Designs/KCopies/Step4PairsAreRare/TwoDesign.lean` that the main line does not use.

## Main declarations

* `brickState_chanList_eq`, **`trajWeight_le_general`**, **`trajWeight_le`** (along `W ++ brickwork`);
* **`qsector_weight_le`**: the hypothesis `hw` of `Drel_brickState_le_qsector_explicit` with
  `w = (k²/2)(q^{-4ℓ} + η)` for the input `chanList W ρ₀`;
* `etaMid_le_eta2`: `etaMid L D q k θ ≤ eta2 L D q k θ`;
* `coh_weight_le`, `coh_weight_le_traj`: Eisert (6.10), the hypothesis `hw` of `cohLeR_of_localProj`, for a
  local projector `R` with `P R = P`, `F R = R`, `R ≤ c Σ Ω_{ij,B}`.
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

/-! ## The two-design accuracy -/

section Const

variable {L D q k : ℕ} {θ : ℝ}

/-- `etaMid ≤ eta2`: the prefix accuracy `etaMid` of `MiddleBrickwork` is enough for Lemma 5.2 (no change to
`etaMid` is needed). -/
theorem etaMid_le_eta2 (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    etaMid L D q k θ ≤ eta2 L D q k θ := by
  have hK : 0 < (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    exact mul_pos (mul_pos (pow_pos hk0 3) (pow_pos hL0 D)) (log_q_pos hq)
  set K := (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q
  have hj : (4 : ℝ) ^ midJ k ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self k 2)
  have hj0 : (0 : ℝ) < 4 ^ midJ k := by positivity
  have hθsq : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have e1 : etaMid L D q k θ = θ ^ 4 / (64 * 4 ^ k * K) := by
    unfold etaMid; congr 1; simp only [K]; ring
  have e2 : eta2 L D q k θ = 2 * θ ^ 2 / (4 ^ midJ k * (96 * K)) := by
    unfold eta2 midTmin midT; rw [div_div]; congr 1; simp only [K]; ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : θ ^ 4 * (4 ^ midJ k * (96 * K)) ≤ θ ^ 2 * (1 / 4) * (4 ^ k * (96 * K)) := by
    have : θ ^ 4 = θ ^ 2 * θ ^ 2 := by ring
    rw [this]
    have hθ2' : 0 ≤ θ ^ 2 := by positivity
    have := mul_le_mul hθsq (mul_le_mul_of_nonneg_right hj (by positivity)) (by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this hθ2']
  nlinarith [mul_pos (pow_pos hθ 2) (mul_pos (show (0 : ℝ) < 4 ^ k by positivity) hK)]

end Const

/-! ## The coherence weight of Eisert (6.10) -/

section Coh

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **Eisert (6.10) from Lemma 5.2.** Let `F = regionCE B` be the twirl of the region `B`, `P = pairProj` the global
paired projector, and `R` a Hermitian projector-like operator with `P R = P` (Eisert (6.8)), `F R = R` and
`R ≤ c Σ_{ij} Ω_{ij,B}` (Lemma 5.1; `R = P_B`). If the prefix `S` has `(1,1)` error at most `η ≥ 0`, then for
every state `ρ`, `re tr(F(Φ_S ρ)(R − P)) ≤ c (r + 1)(r' + 1)(h⁻² + η)`, `h = q^{|B|}`. This is the hypothesis `hw` of
`cohLeR_of_localProj` with `τ = c (r + 1)(r' + 1)(h⁻² + η)`.

Proof: `R − P = Q R Q` (`Q = 1 − P`), `F(Q X Q) = Q F(X) Q` (`P` is fixed by `F`, bimodularity), `F` is
trace-self-adjoint with `F R = R`, and `Q Φ(ρ) Q = Φ(Q ρ Q)`; so the weight is `re tr(R Φ(QρQ))`, and `QρQ` is
`Q`-supported with trace at most `1` (`proj_weight_le_of_Q`). -/
theorem coh_weight_le (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) {a : ℕ} (S : Fin a → Edge n) {η c : ℝ}
    (hS : ParErrLe (lawAvg (q := q) S) 1 1 η) (hη : 0 ≤ η) (hc : 0 ≤ c)
    {R : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hRh : Rᴴ = R)
    (hPR : pairProj (n := n) (q := q) r r' α * R = pairProj r r' α)
    (hFR : regionCE (r + 1) (r' + 1) α B R = R) (hdom : PairDominated α B c R)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α (List.ofFn S) ρ) *
      (R - pairProj r r' α)).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) := by
  set P := pairProj (n := n) (q := q) r r' α with hPdef
  set F := regionCE (q := q) (r + 1) (r' + 1) α B with hFdef
  set Φ := chanList (q := q) (r + 1) (r' + 1) α (List.ofFn S) with hΦdef
  set bound := c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) with hbound
  have hb0 : 0 ≤ bound := by positivity
  have hP2 : P * P = P := pairProj_mul_self α
  have hPh : Pᴴ = P := conjTranspose_pairProj α
  have hRP : R * P = P := by
    have h := congrArg Matrix.conjTranspose hPR
    rwa [conjTranspose_mul, hRh, hPh] at h
  have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α B
  have hFP : F P = P := regionCE_pairProj α B
  have hFl : ∀ X, F (P * X) = P * F X := fun X => by
    have h := hE.mul_left P X; rwa [hFP] at h
  have hFr : ∀ X, F (X * P) = F X * P := fun X => by
    have h := hE.mul_right X P; rwa [hFP] at h
  have hQXQ : ∀ X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      (1 - P) * X * (1 - P) = X - P * X - X * P + P * X * P := fun X => by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  have hFQ : ∀ X, F ((1 - P) * X * (1 - P)) = (1 - P) * F X * (1 - P) := fun X => by
    rw [hQXQ, hQXQ, map_add, map_sub, map_sub, hFl, hFr, Matrix.mul_assoc, hFl, hFr, ← Matrix.mul_assoc]
  have hRmP : R - P = (1 - P) * R * (1 - P) := by
    rw [hQXQ, hPR, hRP, hP2]; abel
  -- `Q Φ(X) Q = Φ(Q X Q)`
  have hA := isSectorIntertwiner_eprIso (n := n) (q := q) r r' α
  have hΦl : ∀ X, P * Φ X = Φ (P * X) := fun X => rangeProj_mul_chanList hA _ X
  have hΦr : ∀ X, Φ X * P = Φ (X * P) := fun X => chanList_mul_rangeProj hA _ X
  have hΦQ : ∀ X, (1 - P) * Φ X * (1 - P) = Φ ((1 - P) * X * (1 - P)) := fun X => by
    rw [hQXQ, hQXQ, map_add, map_sub, map_sub, hΦl, hΦr, hΦr]
  -- the weight is `re tr(R Φ(QρQ))`
  set σ' := (1 - P) * ρ * (1 - P) with hσ'def
  have hweight : (F (Φ ρ) * (R - P)).trace = (R * Φ σ').trace := by
    rw [hRmP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← hFQ, hE.trace_mul, hFR, hΦQ, Matrix.trace_mul_comm]
  rw [hweight]
  -- `σ' = QρQ` is positive semidefinite, `Q`-supported, with trace `t ∈ [0, 1]`
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hP2, sub_self, sub_zero]
  have hσ'ps : σ'.PosSemidef := by
    have h := hρ.1.mul_mul_conjTranspose_same (1 - P)
    rwa [hQh] at h
  set t := σ'.trace.re with htdef
  have ht0 : 0 ≤ t := by simpa using re_trace_mul_nonneg PosSemidef.one hσ'ps
  have ht1 : t ≤ 1 := by
    have e : σ'.trace = ρ.trace - (P * ρ).trace := by
      rw [hσ'def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ2, sub_mul, Matrix.one_mul, trace_sub]
    have hPρ := re_trace_mul_nonneg (Rqc.posSemidef_of_proj hPh hP2) hρ.1
    rw [htdef, e, Complex.sub_re, hρ.2]
    linarith
  rcases ht0.lt_or_eq with htpos | htz
  · -- normalize
    set σ := ((t⁻¹ : ℝ) : ℂ) • σ' with hσdef
    have hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := by
      refine ⟨hσ'ps.smul (Complex.zero_le_real.2 (by positivity)), ?_⟩
      rw [hσdef, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← htdef, inv_mul_cancel₀ htpos.ne']
    have hσQ : (1 - P) * σ = σ := by
      rw [hσdef, Matrix.mul_smul, hσ'def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ2]
    have h := proj_weight_le_of_Q hq hn B S hS hc hdom hσ hσQ
    have hlin : Φ σ' = (t : ℂ) • Φ σ := by
      rw [hσdef, map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ htpos.ne',
        Complex.ofReal_one, one_smul]
    rw [hlin, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    calc t * (R * Φ σ).trace.re ≤ t * bound := mul_le_mul_of_nonneg_left h ht0
      _ ≤ 1 * bound := mul_le_mul_of_nonneg_right ht1 hb0
      _ = bound := one_mul _
  · -- `σ' = 0`
    have htr : σ'.trace = 0 := by
      have him := (Complex.nonneg_iff.1 hσ'ps.trace_nonneg).2
      exact Complex.ext (by rw [← htdef, ← htz]; rfl) (by simpa using him.symm)
    rw [hσ'ps.trace_eq_zero_iff.1 htr, map_zero, Matrix.mul_zero, trace_zero, Complex.zero_re]
    exact hb0

/-- **Eisert (6.10) along the trajectory**, in the form of the hypothesis `hw` of `cohLeR_of_localProj`:
for the edge list `List.ofFn W ++ brickwork L D (2 D s) σ`, with `m(ν_W) ≤ η`. -/
theorem coh_weight_le_traj {L D : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ L ^ D) (B : Finset (Fin (L ^ D))) {a : ℕ}
    (W : Fin a → Edge (L ^ D)) {η c : ℝ} (hW : MErrLe (q := q) W η) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (σ : ℕ → Fin D × Fin 2) (s : ℕ)
    {R : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ} (hRh : Rᴴ = R)
    (hPR : pairProj (n := L ^ D) (q := q) r r' α * R = pairProj r r' α)
    (hFR : regionCE (r + 1) (r' + 1) α B R = R) (hdom : PairDominated α B c R)
    {ρ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α)) :
    (regionCE (r + 1) (r' + 1) α B
        (chanList (r + 1) (r' + 1) α (List.ofFn W ++ brickwork L D (2 * D * s) σ) ρ) *
      (R - pairProj r r' α)).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) := by
  have e : List.ofFn W ++ brickwork L D (2 * D * s) σ =
      List.ofFn (cat W (brickwork L D (2 * D * s) σ).get) := by
    rw [List.ofFn_fin_append, List.ofFn_get]
  rw [e]
  exact coh_weight_le hq hn B _ (mErrLe_cat_right W _ hW).1 hη hc hRh hPR hFR hdom hρ

end Coh

end StrongKDesign

end
