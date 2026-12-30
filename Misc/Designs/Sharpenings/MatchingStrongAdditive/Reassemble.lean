import Designs.ApproxDesign.TraceNorm
import Designs.Strong.Additive.HigherMoments.Matchings.Middle
import Designs.Strong.Relative.FromTwoDesigns.TraceBound
import RqcLean.Matrix.Functions.PowersStormer

/-!
# The error of all sectors from the harmonic parts, in trace norm

`parErrLe_matchLaw_of_harm` (`Designs/Strong/Additive/HigherMoments/Matchings/Middle.lean`) reassembles a sector from its
harmonic parts, if these are close to Haar in relative entropy. Here the hypothesis is closeness in trace norm. The
Powers–Størmer inequality gives the closeness in Hellinger distance that the reassembly on the direct sum
(`SectorDecomp.reassembly`) needs.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign

/-! ## Trace norm and Hellinger distance -/

/-- An effect sees at most half of the trace norm of a Hermitian matrix of trace zero. -/
theorem abs_re_trace_mul_le_half_traceNorm {m : Type} [Fintype m] [DecidableEq m] {A M : Matrix m m ℂ}
    (hA : A.IsHermitian) (h0 : A.trace = 0) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * A).trace.re| ≤ ApproxDesign.traceNorm A / 2 := by
  have h := ApproxDesign.sum_abs_trace_le_traceNorm hA (M := fun b : Bool => cond b M (1 - M))
    (fun b => by
      cases b
      exacts [hM1, hM]) (by
      rw [Fintype.sum_bool]
      exact add_sub_cancel M 1)
  rw [Fintype.sum_bool] at h
  change |(M * A).trace.re| + |((1 - M) * A).trace.re| ≤ _ at h
  have h1 : ((1 - M) * A).trace.re = -(M * A).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, h0, zero_sub, Complex.neg_re]
  rw [h1, abs_neg] at h
  linarith only [h]

/-- **Powers–Størmer**: the squared Hellinger distance is at most the trace norm of the difference. -/
theorem hell_le_traceNorm {m : Type} [Fintype m] [DecidableEq m] {A B : Matrix m m ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (htr : A.trace = B.trace) :
    ((Rqc.msqrt A - Rqc.msqrt B) * (Rqc.msqrt A - Rqc.msqrt B)).trace.re ≤ ApproxDesign.traceNorm (A - B) := by
  have h := Rqc.trace_sq_sub_le_of_effect (Rqc.msqrt_posSemidef hA) (Rqc.msqrt_posSemidef hB)
    (δ := ApproxDesign.traceNorm (A - B) / 2) fun M hM hM1 => by
      rw [Rqc.msqrt_mul_msqrt_of_posSemidef hA, Rqc.msqrt_mul_msqrt_of_posSemidef hB]
      exact abs_re_trace_mul_le_half_traceNorm (hA.isHermitian.sub hB.isHermitian)
        (by rw [trace_sub, htr, sub_self]) hM hM1
  linarith only [h]

theorem traceNorm_zero_le {m : Type} [Fintype m] [DecidableEq m] :
    ApproxDesign.traceNorm (0 : Matrix m m ℂ) ≤ 0 := by
  have h := traceNorm_smul_le (le_refl (0 : ℝ)) (A := (0 : Matrix m m ℂ)) Matrix.conjTranspose_zero
  rwa [zero_mul, smul_zero] at h

/-- The Hellinger distance of the block-diagonal part from its twirl is at most the sum of the trace distances of the
blocks. -/
theorem levels_hell_le_sum_traceNorm {n q p r : ℕ} (D : Levels p r) {X : Matrix (D.Idx n q) (D.Idx n q) ℂ}
    (hX : X.PosSemidef) :
    ((Rqc.msqrt (Rqc.blockPinch Sigma.fst X) -
        Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst X))) ^ 2).trace.re ≤
      ∑ x, ApproxDesign.traceNorm
        (X.submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x)
            (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) -
          haarCE (D.P x) (D.R x) (D.Mu x)
            (X.submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x)
              (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x))) := by
  set A := fun x => X.submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x)
    (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) with hA
  have hApsd : ∀ x, (A x).PosSemidef := fun x => hX.submatrix _
  have hE : ∀ x, Rqc.IsCondExp (haarCE (n := n) (q := q) (D.P x) (D.R x) (D.Mu x)) := fun x => isCondExp_haarCE _ _ _
  rw [blockPinch_eq_blockDiagonal', ← hA, D.repHaar_blockDiagonal', msqrt_blockDiagonal' hApsd,
    msqrt_blockDiagonal' fun x => (hE x).posSemidef _ (hApsd x), ← blockDiagonal'_sub, sq,
    ← blockDiagonal'_mul, trace_blockDiagonal', Complex.re_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  exact hell_le_traceNorm (hApsd x) ((hE x).posSemidef _ (hApsd x)) ((hE x).trace (A x)).symm

/-! ## Reassembly -/

/-- **The blocks of a lifted state** have a total trace distance of at most `τ` to their twirls, if the harmonic sectors are
within `τ`. -/
theorem sectorDecomp_sum_traceNorm_le {n q p p' A : ℕ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 ≤ τ)
    (hharm : ∀ j a b : ℕ, a + j = p → b + j = p' → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q a b × α) (PReg n q a b × α) ℂ), ρ ∈ Rqc.stateSet (PReg n q a b × α) →
        harmProj n q a b α * ρ = ρ → ApproxDesign.traceNorm (matchOut a b α n A ρ - haarCE a b α ρ) ≤ τ)
    {α : Type} [Fintype α] [DecidableEq α] (D : SectorDecomp n q p p' α)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    ((Rqc.msqrt (Rqc.blockPinch Sigma.fst (D.lift * matchOut p p' α n A ρ * D.liftᴴ)) -
      Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst (D.lift * matchOut p p' α n A ρ * D.liftᴴ)))) ^ 2).trace.re ≤
        τ := by
  have _ := hq
  have _ := hτ
  have hσ : (matchOut p p' α n A ρ).PosSemidef := (matchOut_mem_stateSet p p' α A hρ).1
  refine (levels_hell_le_sum_traceNorm D.toLevels (hσ.mul_mul_conjTranspose_same D.lift)).trans ?_
  obtain ⟨η, hη⟩ : ∃ η : ∀ x, Matrix (PReg n q (D.P x) (D.R x) × D.Mu x) (PReg n q (D.P x) (D.R x) × D.Mu x) ℂ,
      ∀ x, η x = D.J x * ρ * (D.J x)ᴴ := ⟨fun x => D.J x * ρ * (D.J x)ᴴ, fun _ => rfl⟩
  have hηpsd : ∀ x, (η x).PosSemidef := fun x => by
    rw [hη]
    exact hρ.1.mul_mul_conjTranspose_same _
  have hsub : ∀ x, (D.lift * matchOut p p' α n A ρ * D.liftᴴ).submatrix
      (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x)
      (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) =
      matchOut (D.P x) (D.R x) (D.Mu x) n A (η x) := fun x => by
    have h1 : (D.lift * matchOut p p' α n A ρ * D.liftᴴ).submatrix
        (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x)
        (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) =
        D.J x * matchOut p p' α n A ρ * (D.J x)ᴴ := by
      ext a b
      simp only [submatrix_apply, mul_apply, conjTranspose_apply, SectorDecomp.lift, of_apply]
    rw [h1, hη, ← mixChan_matchOut p p' α A, ← mixChan_matchOut (D.P x) (D.R x) (D.Mu x) A, mixChan_eq_repMix p p' α,
      mixChan_eq_repMix (D.P x) (D.R x) (D.Mu x)]
    exact conj_repMix (D.intertwine x) _ _ ρ
  have hw_nn : ∀ x, 0 ≤ (η x).trace.re := fun x => (Complex.le_def.mp (hηpsd x).trace_nonneg).1
  have hw_sum : ∑ x, (η x).trace.re = 1 := by
    have h : ∑ x, (η x).trace = ρ.trace := by
      have h1 : ∀ x, (η x).trace = ((D.J x)ᴴ * D.J x * ρ).trace := fun x => by
        rw [hη]
        exact Matrix.trace_mul_cycle _ _ _
      simp only [h1]
      rw [← trace_sum, ← Matrix.sum_mul, D.complete, Matrix.one_mul]
    rw [← Complex.re_sum, h, hρ.2]
  refine (Finset.sum_le_sum (g := fun x => (η x).trace.re * τ) fun x _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, hw_sum, one_mul])
  rw [hsub, haarCE_matchOut]
  rcases (hw_nn x).eq_or_lt with h0 | hpos
  · have him : (η x).trace.im = 0 := ((Complex.le_def.mp (hηpsd x).trace_nonneg).2).symm
    have hη0 : η x = 0 := (hηpsd x).trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
    rw [← h0, zero_mul, hη0, map_zero, map_zero, sub_zero]
    exact traceNorm_zero_le
  · obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (η x).trace.re := ⟨_, rfl⟩
    rw [← hw] at hpos ⊢
    obtain ⟨η₀, hη₀⟩ : ∃ η₀ : Matrix (PReg n q (D.P x) (D.R x) × D.Mu x) (PReg n q (D.P x) (D.R x) × D.Mu x) ℂ,
      η₀ = (w⁻¹ : ℝ) • η x := ⟨_, rfl⟩
    have hη₀s : η₀ ∈ Rqc.stateSet (PReg n q (D.P x) (D.R x) × D.Mu x) := by
      refine ⟨by rw [hη₀]; exact (hηpsd x).smul (inv_nonneg.2 hpos.le), ?_⟩
      rw [hη₀, trace_smul, Complex.smul_re, smul_eq_mul, ← hw, inv_mul_cancel₀ hpos.ne']
    have hharm₀ : harmProj n q (D.P x) (D.R x) (D.Mu x) * η₀ = η₀ := by
      rw [hη₀, Matrix.mul_smul, hη]
      simp only [← Matrix.mul_assoc, D.harm]
    have hD := hharm (D.d x) (D.P x) (D.R x) (D.hP x) (D.hR x) (D.Mu x) η₀ hη₀s hharm₀
    have e1 : η x = w • η₀ := by rw [hη₀, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have e : η x = (w : ℂ) • η₀ := e1.trans (Complex.coe_smul w η₀).symm
    have hherm : (matchOut (D.P x) (D.R x) (D.Mu x) n A η₀ - haarCE (D.P x) (D.R x) (D.Mu x) η₀).IsHermitian :=
      (matchOut_mem_stateSet (D.P x) (D.R x) (D.Mu x) A hη₀s).1.isHermitian.sub
        ((isCondExp_haarCE (D.P x) (D.R x) (D.Mu x)).posSemidef _ hη₀s.1).isHermitian
    rw [e, map_smul, map_smul, ← smul_sub]
    exact (traceNorm_smul_le hpos.le hherm).trans (mul_le_mul_of_nonneg_left hD hpos.le)

/-- **The parallel error from the harmonic sectors in trace norm.** `A` layers bring every harmonic sector within `θ²/4`, and
`T₂` further layers contract by `(9/10)^(2 T₂)`, with `(9/10)^(2 T₂) k ≤ θ²`. -/
theorem parErrLe_matchLaw_of_traceNorm {n q p p' k A T₂ : ℕ} {θ : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hθ : 0 < θ)
    (hpk : p + p' ≤ k) (hc : ((9 / 10 : ℝ) ^ T₂) ^ 2 * k ≤ θ ^ 2)
    (hharm : ∀ j a b : ℕ, a + j = p → b + j = p' → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q a b × α) (PReg n q a b × α) ℂ), ρ ∈ Rqc.stateSet (PReg n q a b × α) →
        harmProj n q a b α * ρ = ρ → ApproxDesign.traceNorm (matchOut a b α n A ρ - haarCE a b α ρ) ≤ θ ^ 2 / 4) :
    ParErrLe (matchLaw n q (A + T₂)) p p' θ := by
  refine parErrLe_matchLaw_of_matchOut p p' fun α Ω _ _ _ M hM hsum ρ hρ => ?_
  have : NeZero q := ⟨by omega⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ((9 / 10 : ℝ) ^ T₂) ^ 2 := ⟨_, rfl⟩
  rw [← hcdef] at hc
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact sq_nonneg _
  have hcontr : HsContr n q p p' (fun _ : Fin T₂ → Equiv.Perm (Fin n) =>
      (Fintype.card (Fin T₂ → Equiv.Perm (Fin n)) : ℝ)⁻¹) matchSched c := by
    intro β _ _ X hX
    rw [mixChan_matchOut, hcdef]
    have h := hsN_matchOut_sub_haarCE_le p p' β hq hn T₂ X
    rwa [hX, sub_zero] at h
  obtain ⟨D⟩ := exists_sectorDecomp (n := n) (q := q) p p' α
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = matchOut p p' α n A ρ := ⟨_, rfl⟩
  have hσ : σ ∈ Rqc.stateSet (PReg n q p p' × α) := by
    rw [hσdef]
    exact matchOut_mem_stateSet p p' α A hρ
  have hρhpsd : (D.lift * σ * D.liftᴴ).PosSemidef := hσ.1.mul_mul_conjTranspose_same _
  have hρhtr : (D.lift * σ * D.liftᴴ).trace.re ≤ 1 := by rw [D.trace_lift_conj, hσ.2]
  have hHρh : D.harmSum n q * (D.lift * σ * D.liftᴴ) = D.lift * σ * D.liftᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, D.harmSum_mul_lift]
  have hhell : ((Rqc.msqrt (Rqc.blockPinch Sigma.fst (D.lift * σ * D.liftᴴ)) -
      Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst (D.lift * σ * D.liftᴴ)))) ^ 2).trace.re ≤ (θ / 2) ^ 2 := by
    have h := sectorDecomp_sum_traceNorm_le (by omega : 1 ≤ q) (by positivity : (0 : ℝ) ≤ θ ^ 2 / 4) hharm D hρ
    rw [← hσdef] at h
    exact h.trans (le_of_eq (by ring))
  have hmain : ∑ o, |(M o * matchOut p p' α n T₂ σ).trace.re - (M o * haarCE p p' α σ).trace.re| ≤
      2 * (θ / 2) + Real.sqrt (c * (min p p' : ℕ)) := by
    refine D.sum_povm_le_of_lift (by positivity) (fun M' hM' hsum' => ?_) M hM hsum
    rw [← mixChan_matchOut, D.lift_mixChan, D.lift_haarCE]
    exact D.reassembly (isMixWeight_match n T₂) hc0 hcontr hρhpsd hρhtr hHρh (by positivity) hhell M' hM' hsum'
  rw [hσdef, ← matchOut_add, haarCE_matchOut] at hmain
  have h2 : Real.sqrt (c * (min p p' : ℕ)) ≤ θ := by
    have hm : c * (min p p' : ℕ) ≤ c * k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : min p p' ≤ k)) hc0
    exact (Real.sqrt_le_sqrt (hm.trans hc)).trans_eq (Real.sqrt_sq hθ.le)
  linarith only [hmain, h2]

end StrongKDesign.MatchAdd

end
