import Misc.Designs.Sharpenings.MatchingStrongAdditive.Harmonic
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Coverage
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SmoothCaps
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SmoothState
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Support

/-!
# The error of one sector, for every circuit

The shared argument for one sector of `p` forward and `p'` conjugate copies.

1. The support of the state grows to a constant fraction of the sites. After a small change of the state no pair of a forward and
   a conjugate copy is maximally entangled on almost all sites.
2. The relative entropy to the Haar average falls to a small multiple of `n`.
3. So the state is close to a smooth operator, one below a small exponential times the maximally mixed state.
4. For smooth operators the circuit converges in the Hilbert-Schmidt norm (`SmoothMixes`).

## Main results

* `Circuit.traceNorm_err_of_drel`: steps 3 and 4;
* `Circuit.traceNorm_err_mixed`: all steps for `p, p' ≥ 1`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux

variable {n q : ℕ}

/-- **Smooth operators converge**: after `T` steps and one-site twirls the distance to the Haar average is at most `ε`. -/
def Circuit.SmoothMixes (𝒞 : Circuit n) (q p p' T : ℕ) (Λ ε : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : Matrix α α ℂ) (Y : SecOp n q p p' α), G.PosDef →
    Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y →
      ApproxDesign.traceNorm (siteTwAll p p' α (𝒞.run q p p' α T Y) - haarCE p p' α Y) ≤ G.trace.re * ε

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The error after `T` steps and one-site twirls. -/
def Circuit.err (𝒞 : Circuit n) (T : ℕ) (X : SecOp n q p p' α) : SecOp n q p p' α :=
  siteTwAll p p' α (𝒞.run q p p' α T X) - haarCE p p' α X

variable {𝒞 : Circuit n}

theorem Circuit.run_map_add (T : ℕ) (X Y : SecOp n q p p' α) :
    𝒞.run q p p' α T (X + Y) = 𝒞.run q p p' α T X + 𝒞.run q p p' α T Y := map_add _ _ _

theorem Circuit.err_add (T : ℕ) (X Y : SecOp n q p p' α) : 𝒞.err T (X + Y) = 𝒞.err T X + 𝒞.err T Y := by
  unfold Circuit.err
  rw [Circuit.run_map_add, map_add, map_add]
  abel

theorem Circuit.err_run (s T : ℕ) (X : SecOp n q p p' α) : 𝒞.err (s + T) X = 𝒞.err T (𝒞.run q p p' α s X) := by
  unfold Circuit.err
  rw [Circuit.run_add]
  congr 1
  exact ((𝒞.many s).haarCE_ch X).symm

theorem Circuit.isHermitian_run (T : ℕ) {X : SecOp n q p p' α} (hX : X.IsHermitian) : (𝒞.run q p p' α T X).IsHermitian :=
  (𝒞.many T).isHermitian_ch hX

theorem isHermitian_siteTwAll {X : SecOp n q p p' α} (hX : X.IsHermitian) : (siteTwAll p p' α X).IsHermitian := by
  show (siteTwAll p p' α X)ᴴ = _
  rw [conjTranspose_siteTwAll, hX.eq]

theorem Circuit.isHermitian_err (T : ℕ) {X : SecOp n q p p' α} (hX : X.IsHermitian) : (𝒞.err T X).IsHermitian :=
  (isHermitian_siteTwAll (Circuit.isHermitian_run T hX)).sub (isHermitian_haarCE hX)

/-- The error is at most twice the trace norm. -/
theorem Circuit.traceNorm_err_le (T : ℕ) {X : SecOp n q p p' α} (hX : X.IsHermitian) :
    ApproxDesign.traceNorm (𝒞.err T X) ≤ 2 * ApproxDesign.traceNorm X := by
  have h1 := traceNorm_sub_le (isHermitian_siteTwAll (Circuit.isHermitian_run (𝒞 := 𝒞) T hX)) (isHermitian_haarCE hX)
  have h2 := traceNorm_siteTwAll_le (Circuit.isHermitian_run (𝒞 := 𝒞) T hX)
  have h3 : ApproxDesign.traceNorm (𝒞.run q p p' α T X) ≤ ApproxDesign.traceNorm X := (𝒞.many T).traceNorm_ch_le hX
  have h4 := traceNorm_haarCE_le hX
  unfold Circuit.err
  linarith only [h1, h2, h3, h4]

/-- A change of the state by `e` changes the error by at most `2 e`. -/
theorem Circuit.traceNorm_err_le_add (T : ℕ) {X Y : SecOp n q p p' α} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ApproxDesign.traceNorm (𝒞.err T X) ≤ ApproxDesign.traceNorm (𝒞.err T Y) + 2 * ApproxDesign.traceNorm (X - Y) := by
  have e : 𝒞.err T X = 𝒞.err T Y + 𝒞.err T (X - Y) := by rw [← Circuit.err_add, add_sub_cancel]
  rw [e]
  exact (traceNorm_add_le (Circuit.isHermitian_err T hY) (Circuit.isHermitian_err T (hX.sub hY))).trans
    (add_le_add le_rfl (Circuit.traceNorm_err_le T (hX.sub hY)))

theorem traceNorm_sub_mixId_le {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X ∈ Rqc.stateSet ι) {δ : ℝ}
    (hδ : 0 ≤ δ) : ApproxDesign.traceNorm (X - Rqc.mixId δ X) ≤ 2 * δ := by
  have hM : Rqc.mixId 1 X ∈ Rqc.stateSet ι := Rqc.mixId_mem_stateSet hX one_pos le_rfl
  have e : X - Rqc.mixId δ X = (δ : ℂ) • (X - Rqc.mixId 1 X) := by
    rw [mixId_eq_mix, Complex.coe_smul]
    module
  have hH : (X - Rqc.mixId 1 X).IsHermitian := hX.1.isHermitian.sub hM.1.isHermitian
  have h1 := traceNorm_sub_le hX.1.isHermitian hM.1.isHermitian
  have h2 := traceNorm_le_trace hX.1
  have h3 := traceNorm_le_trace hM.1
  rw [hX.2] at h2
  rw [hM.2] at h3
  rw [e]
  refine (traceNorm_smul_le hδ hH).trans ?_
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) hδ
  linarith only [h4]

/-- **From small relative entropy to small error**, for a state without maximally entangled pairs of a forward and a conjugate
copy. -/
theorem Circuit.traceNorm_err_of_drel (hq : 2 ≤ q) (hn : 2 * (p + p') ^ 2 ≤ n) {X : SecOp n q p p' α}
    (hX : X ∈ Rqc.stateSet (PReg n q p p' × α))
    (hN : ∀ (g : Matrix α α ℂ) (π : Equiv.Perm (Fin (p + p'))), gᴴ = g → ¬ IsThrough p p' π →
      compNorm π ∅ (pT (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * X *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g))) = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {t T : ℕ} {d η Λ ε : ℝ} (hε : 0 ≤ ε)
    (hd : Rqc.Drel (𝒞.run q p p' α t (Rqc.mixId δ X)) (haarCE p p' α (Rqc.mixId δ X)) ≤ d) (hη : 0 < η) (hη1 : η ≤ 1)
    (hΛ : 2 * (d + Real.log 2) / η ≤ Real.log (Λ / (16 * (p + p').factorial))) (hΛ' : 16 * (p + p').factorial < Λ)
    (hmix : 𝒞.SmoothMixes q p p' T Λ ε) :
    ApproxDesign.traceNorm (𝒞.err (t + T) X) ≤ 4 * δ + 6 * √η + 2 * ε := by
  obtain ⟨G, Y, hG, hG2, hYp, hY, hYd⟩ := exists_smooth_of_drel hq hn hX hN hδ hδ1 (𝒞.many t) hd hη hη1 hΛ hΛ'
  have hM : Rqc.mixId δ X ∈ Rqc.stateSet (PReg n q p p' × α) := Rqc.mixId_mem_stateSet hX hδ hδ1
  have h1 := Circuit.traceNorm_err_le_add (𝒞 := 𝒞) (t + T) hX.1.isHermitian hM.1.isHermitian
  have h2 := traceNorm_sub_mixId_le hX hδ.le
  have h3 := Circuit.traceNorm_err_le_add (𝒞 := 𝒞) T (Circuit.isHermitian_run (𝒞 := 𝒞) t hM.1.isHermitian) hYp.isHermitian
  have h4 : ApproxDesign.traceNorm (𝒞.err T Y) ≤ 2 * ε := (hmix α G Y hG hY).trans (mul_le_mul_of_nonneg_right hG2 hε)
  have h5 : ApproxDesign.traceNorm (𝒞.run q p p' α t (Rqc.mixId δ X) - Y) ≤ 3 * √η := hYd
  rw [Circuit.err_run t T (Rqc.mixId δ X)] at h1
  linarith only [h1, h2, h3, h4, h5]

/-- The symmetrized state with the cap on the weights of the Bell pairs. -/
def Circuit.Symmetrizes (𝒞 : Circuit n) (q : ℕ) (β c₀ : ℝ) : Prop :=
  ∀ (r r' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (X : SecOp n q (r + 1) (r' + 1) α),
    X ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → Typ ((1 - β) * n) X →
    ∃ X' : SecOp n q (r + 1) (r' + 1) (α × Equiv.Perm (Fin n)),
      X' ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × (α × Equiv.Perm (Fin n))) ∧ Typ ((1 - β) * n) X' ∧
      (∀ T : ℕ, ApproxDesign.traceNorm (siteTwAll (r + 1) (r' + 1) α (𝒞.run q (r + 1) (r' + 1) α T X) -
          haarCE (r + 1) (r' + 1) α X) ≤
        ApproxDesign.traceNorm (siteTwAll (r + 1) (r' + 1) _ (𝒞.run q (r + 1) (r' + 1) (α × Equiv.Perm (Fin n)) T X') -
          haarCE (r + 1) (r' + 1) _ X')) ∧
      ∀ (ℓ a : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → (1 - (1 - β) / 5 * c₀) ^ a + β ^ (n / 2) + δ ≤ (1 / (q : ℝ) ^ 2) ^ ℓ →
        ∀ (l : List (Edge n)) (S : Finset (Fin n)), S.card ≤ ℓ → (bellK (α × Equiv.Perm (Fin n)) S *
          chanList (r + 1) (r' + 1) _ l (𝒞.run q (r + 1) (r' + 1) _ a (Rqc.mixId δ X'))).trace.re ≤ 3 * bellU q S

/-- A positive operator of trace close to one is close to a state. -/
theorem exists_state_near {ι : Type} [Fintype ι] [DecidableEq ι] {W X : Matrix ι ι ℂ} (hW : W ∈ Rqc.stateSet ι)
    (hX : X.PosSemidef) (hX1 : X.trace.re ≤ 1) {κ : ℝ} (hκ : κ ≤ 1 / 2) (h : ApproxDesign.traceNorm (W - X) ≤ κ) :
    ∃ c : ℝ, c • X ∈ Rqc.stateSet ι ∧ ApproxDesign.traceNorm (W - c • X) ≤ 2 * κ := by
  have h1 : 1 - X.trace.re ≤ κ := by
    have h2 := re_trace_sign_mul_le (S := 1) (hW.1.isHermitian.sub hX.isHermitian) conjTranspose_one (one_mul 1)
    rw [Matrix.one_mul, trace_sub, Complex.sub_re, hW.2] at h2
    exact h2.trans h
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = X.trace.re := ⟨_, rfl⟩
  rw [← ht] at h1 hX1
  have ht0 : 0 < t := by linarith only [h1, hκ]
  have hti : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 hX1
  have hS : t⁻¹ • X ∈ Rqc.stateSet ι := by
    refine ⟨hX.smul (inv_nonneg.2 ht0.le), ?_⟩
    rw [trace_smul, Complex.smul_re, smul_eq_mul, ← ht, inv_mul_cancel₀ ht0.ne']
  refine ⟨t⁻¹, hS, ?_⟩
  have e : W - t⁻¹ • X = (W - X) + -((t⁻¹ - 1) • X) := by
    rw [sub_smul, one_smul]
    abel
  have hN : ((t⁻¹ - 1) • X).PosSemidef := hX.smul (sub_nonneg.2 hti)
  have h3 := traceNorm_sub_le (hW.1.isHermitian.sub hX.isHermitian) hN.isHermitian
  have h4 := traceNorm_le_trace hN
  rw [trace_smul, Complex.smul_re, smul_eq_mul, ← ht, sub_mul, inv_mul_cancel₀ ht0.ne', one_mul] at h4
  rw [e, ← sub_eq_add_neg]
  linarith only [h, h1, h3, h4]

/-- **The error of a mixed sector**, from the properties of the circuit. -/
theorem Circuit.traceNorm_err_mixed (hq : 2 ≤ q) (hdisj : 𝒞.Disj) {β c₀ : ℝ} (hβ1 : β < 1) (hsym : 𝒞.Symmetrizes q β c₀)
    {r r' k : ℕ} (hk : (r + 1) + (r' + 1) ≤ k) (hn : 2 * k ^ 2 ≤ n)
    {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ} (hP : IsTrunc ((1 - β) * n) P)
    {T₁ : ℕ} {δg κ : ℝ} (hδg : 0 ≤ δg) (hgrow : 𝒞.Grows q T₁ ((1 - β) * n) δg)
    (hκ : 2 * √(2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * δg) ≤ κ) (hκ1 : κ ≤ 1 / 2)
    {ℓ a T₀ : ℕ} {d δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcap : (1 - (1 - β) / 5 * c₀) ^ a + β ^ (n / 2) + δ ≤ (1 / (q : ℝ) ^ 2) ^ ℓ) (hent : 𝒞.EntropyDecays q k ℓ T₀ d)
    {T : ℕ} {η Λ ε : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) (hη1 : η ≤ 1)
    (hΛ : 2 * (d + Real.log 2) / η ≤ Real.log (Λ / (16 * (r + 1 + (r' + 1)).factorial)))
    (hΛ' : 16 * (r + 1 + (r' + 1)).factorial < Λ) (hmix : 𝒞.SmoothMixes q (r + 1) (r' + 1) T Λ ε)
    {ρ : SecOp n q (r + 1) (r' + 1) α} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hharm : harmProj n q (r + 1) (r' + 1) α * ρ = ρ) :
    ApproxDesign.traceNorm (𝒞.err (T₁ + (a + T₀ + T)) ρ) ≤ 4 * κ + 4 * δ + 6 * √η + 2 * ε := by
  obtain ⟨W, hW⟩ : ∃ W, W = 𝒞.run q (r + 1) (r' + 1) α T₁ ρ := ⟨_, rfl⟩
  have hWs : W ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := by
    rw [hW]
    exact ⟨(𝒞.many T₁).posSemidef_ch hρ.1, (congrArg Complex.re ((𝒞.many T₁).trace_ch ρ)).trans hρ.2⟩
  have h1 := traceNorm_sub_truncOut_of_grows hdisj hq hP hδg hgrow hρ.1 hharm
  rw [← hW, hρ.2, mul_one] at h1
  obtain ⟨c, hXs, hXd⟩ := exists_state_near hWs (posSemidef_truncOut hP hWs.1)
    ((re_trace_truncOut_le hP hWs.1).trans hWs.2.le) hκ1 (h1.trans hκ)
  have hXT : Typ ((1 - β) * n) (c • truncOut P W) := by
    intro V i j hV
    rw [Matrix.mul_smul, typ_truncOut hP W V i j hV, smul_zero]
  obtain ⟨X', hX's, hX'T, hX'e, hX'c⟩ := hsym r r' α _ hXs hXT
  have h2 := Circuit.traceNorm_err_le_add (𝒞 := 𝒞) (a + T₀ + T) hWs.1.isHermitian hXs.1.isHermitian
  have h3 := hX'e (a + T₀ + T)
  have hD := hent r r' hk _ X' hX's δ hδ hδ1 a (hX'c ℓ a δ hδ.le hδ1 hcap) T₀ le_rfl
  have hn' : 2 * (r + 1 + (r' + 1)) ^ 2 ≤ n := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 2)).trans hn
  have h0 : Typ 0 X' := hX'T.mono (mul_nonneg (by linarith only [hβ1]) (Nat.cast_nonneg n))
  have h4 := Circuit.traceNorm_err_of_drel (𝒞 := 𝒞) hq hn' hX's
    (notThrough_of_typ (by omega) h0)
    hδ hδ1 hε hD hη hη1 hΛ hΛ' hmix
  rw [Circuit.err_run, ← hW]
  have h3' : ApproxDesign.traceNorm (𝒞.err (a + T₀ + T) (c • truncOut P W)) ≤
    ApproxDesign.traceNorm (𝒞.err (a + T₀ + T) X') := h3
  linarith only [h2, h3', h4, hXd]

/-- **The error of a sector with forward copies only.** -/
theorem Circuit.traceNorm_err_fwd (hq : 2 ≤ q) {k : ℕ} (hp : 1 ≤ p) (hk : p ≤ k) (hn : 2 * k ^ 2 ≤ n) {T₀ : ℕ} {d δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hent : 𝒞.EntropyDecaysFwd q k T₀ d) {T : ℕ} {η Λ ε : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (hη1 : η ≤ 1) (hΛ : 2 * (d + Real.log 2) / η ≤ Real.log (Λ / (16 * (p + 0).factorial)))
    (hΛ' : 16 * (p + 0).factorial < Λ) (hmix : 𝒞.SmoothMixes q p 0 T Λ ε)
    {ρ : SecOp n q p 0 α} (hρ : ρ ∈ Rqc.stateSet (PReg n q p 0 × α)) :
    ApproxDesign.traceNorm (𝒞.err (T₀ + T) ρ) ≤ 4 * δ + 6 * √η + 2 * ε :=
  Circuit.traceNorm_err_of_drel (𝒞 := 𝒞) hq ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 2)).trans hn) hρ
    notThrough_of_fwd hδ hδ1 hε
    (hent p hp hk α ρ hρ δ hδ hδ1 T₀ le_rfl) hη hη1 hΛ hΛ' hmix

/-- **The distance to the Haar average** after a circuit that touches every site. -/
theorem Circuit.traceNorm_run_le_of_err {T : ℕ} {εc e : ℝ} (hcov : 𝒞.Covers q T εc) {t : ℕ} (ht : t ≤ T) {ρ : SecOp n q p p' α}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) (h : ApproxDesign.traceNorm (𝒞.err t ρ) ≤ e) :
    ApproxDesign.traceNorm (𝒞.run q p p' α T ρ - haarCE p p' α ρ) ≤ εc + e := by
  have h1 := hcov p p' α ρ hρ.1
  rw [hρ.2, mul_one] at h1
  have h2 : ApproxDesign.traceNorm (𝒞.err T ρ) ≤ e := by
    refine le_trans ?_ h
    obtain ⟨s, rfl⟩ : ∃ s, T = t + s := ⟨T - t, by omega⟩
    have e1 : 𝒞.err (t + s) ρ = 𝒞.run q p p' α s (𝒞.err t ρ) := by
      unfold Circuit.err
      rw [Circuit.run_add, siteTwAll_run]
      show _ = (𝒞.many s).ch q p p' α (_ - _)
      rw [map_sub, SiteLaw.ch_haarCE]
      rfl
    rw [e1]
    exact (𝒞.many s).traceNorm_ch_le (Circuit.isHermitian_err t hρ.1.isHermitian)
  have hH := Circuit.isHermitian_run (𝒞 := 𝒞) T hρ.1.isHermitian
  have e : 𝒞.run q p p' α T ρ - haarCE p p' α ρ =
      (𝒞.run q p p' α T ρ - siteTwAll p p' α (𝒞.run q p p' α T ρ)) + 𝒞.err T ρ := by
    unfold Circuit.err
    abel
  rw [e]
  exact (traceNorm_add_le (hH.sub (isHermitian_siteTwAll hH)) (Circuit.isHermitian_err T hρ.1.isHermitian)).trans
    (add_le_add h1 h2)

end StrongKDesign.UnifAdd

end
