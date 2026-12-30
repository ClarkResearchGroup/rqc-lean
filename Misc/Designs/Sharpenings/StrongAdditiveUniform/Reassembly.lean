import Designs.Strong.Additive.HigherMoments.Matchings.Design
import Designs.Strong.Additive.HigherMoments.RandomEdges.Cascade
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Reassemble
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit

/-!
# From the harmonic sectors of a circuit to a strong design

`Misc/Designs/Sharpenings/MatchingStrongAdditive/Reassemble.lean` reassembles every sector from its harmonic parts for
random matchings. Here the same is done for every `Circuit` with a gap, and the two halves of a circuit are joined by the
two-block lift.

## Main results

* `Circuit.parErrLe_of_traceNorm`: if `A` steps bring every harmonic sector within `θ²/4` of Haar in trace norm and
  `g ^ T₂ * k ≤ θ²` for the gap `g`, then `A + T₂` steps have parallel error `θ` in every sector `p + p' ≤ k`.
* `isCoherentDesign_match_of_law`, `isCoherentDesign_pairs_of_law`: two blocks with parallel error `θ` form a coherent
  `k`-design with error `(2k+1) · 2√(2θ)`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

/-- The law of the unitary after `T` steps, as an average. -/
def Circuit.law {n : ℕ} (𝒞 : Circuit n) (q T : ℕ) : Avg n q :=
  fun f => ∑ ω, (𝒞.many T).wt ω * lawAvg (q := q) ((𝒞.many T).gates ω).get f

variable {n q p p' : ℕ} {𝒞 : Circuit n}

/-! ## The average channel -/

theorem mixChan_eq_run {α : Type} [Fintype α] [DecidableEq α] (T : ℕ) :
    mixChan p p' α (𝒞.many T).wt (𝒞.many T).gates = (𝒞.many T).ch q p p' α := by
  refine LinearMap.ext fun X => ?_
  rw [SiteLaw.ch_apply]
  simp only [mixChan, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun ω _ => Complex.coe_smul _ _

theorem haarCE_run {α : Type} [Fintype α] [DecidableEq α] (T : ℕ) (X : SecOp n q p p' α) :
    haarCE p p' α (𝒞.run q p p' α T X) = haarCE p p' α X :=
  (𝒞.many T).haarCE_ch X

theorem run_mem_stateSet {α : Type} [Fintype α] [DecidableEq α] (T : ℕ) {ρ : SecOp n q p p' α}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) : 𝒞.run q p p' α T ρ ∈ Rqc.stateSet (PReg n q p p' × α) :=
  ⟨(𝒞.many T).posSemidef_ch hρ.1, ((congrArg Complex.re ((𝒞.many T).trace_ch ρ))).trans hρ.2⟩

/-- The parallel error of the law of a circuit from the total variation distance of the average channel. -/
theorem Circuit.parErrLe_law_of_run {T : ℕ} {ε : ℝ}
    (h : ∀ (α Ω : Type) [Fintype α] [DecidableEq α] [Fintype Ω] (M : Ω → SecOp n q p p' α), (∀ o, (M o).PosSemidef) →
      ∑ o, M o = 1 → ∀ ρ : SecOp n q p p' α, ρ ∈ Rqc.stateSet (PReg n q p p' × α) →
        (1 / 2 : ℝ) * ∑ o, |(M o * 𝒞.run q p p' α T ρ).trace.re - (M o * haarCE p p' α ρ).trace.re| ≤ ε) :
    ParErrLe (𝒞.law q T) p p' ε := by
  intro α Ω _ _ _ t
  have hρ : t.ρ ∈ Rqc.stateSet (PReg n q p p' × α) := ⟨t.ρ_psd, by rw [t.ρ_trace, Complex.one_re]⟩
  have e1 : ∀ o, 𝒞.law q T (fun U => parProb t U o) = (t.M o * 𝒞.run q p p' α T t.ρ).trace.re := by
    intro o
    refine Eq.trans ?_ ((𝒞.many T).re_trace_mul_ch (t.M o) t.ρ).symm
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [lawAvg_parProb, circChan_eq_chanList, List.ofFn_get]
  have e2 : ∀ o, haarLaw (fun U => parProb t U o) = (t.M o * haarCE p p' α t.ρ).trace.re :=
    fun o => haarLaw_parProb p p' t o
  show (1 / 2 : ℝ) * ∑ o, |𝒞.law q T (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| ≤ ε
  simp only [e1, e2]
  exact h α Ω t.M t.M_psd t.M_sum t.ρ hρ

/-! ## Reassembly -/

/-- **The blocks of a lifted state** have a total trace distance of at most `τ` to their twirls, if the harmonic sectors are
within `τ`. -/
theorem sectorDecomp_sum_traceNorm_run_le {A : ℕ} {τ : ℝ}
    (hharm : ∀ j a b : ℕ, a + j = p → b + j = p' → ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : SecOp n q a b α),
      ρ ∈ Rqc.stateSet (PReg n q a b × α) → harmProj n q a b α * ρ = ρ →
        ApproxDesign.traceNorm (𝒞.run q a b α A ρ - haarCE a b α ρ) ≤ τ)
    {α : Type} [Fintype α] [DecidableEq α] (D : SectorDecomp n q p p' α)
    {ρ : SecOp n q p p' α} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    ((Rqc.msqrt (Rqc.blockPinch Sigma.fst (D.lift * 𝒞.run q p p' α A ρ * D.liftᴴ)) -
      Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst (D.lift * 𝒞.run q p p' α A ρ * D.liftᴴ)))) ^ 2).trace.re ≤
        τ := by
  have hσ : (𝒞.run q p p' α A ρ).PosSemidef := (run_mem_stateSet A hρ).1
  refine (levels_hell_le_sum_traceNorm D.toLevels (hσ.mul_mul_conjTranspose_same D.lift)).trans ?_
  obtain ⟨η, hη⟩ : ∃ η : ∀ x, SecOp n q (D.P x) (D.R x) (D.Mu x), ∀ x, η x = D.J x * ρ * (D.J x)ᴴ :=
    ⟨fun x => D.J x * ρ * (D.J x)ᴴ, fun _ => rfl⟩
  have hηpsd : ∀ x, (η x).PosSemidef := fun x => by
    rw [hη]
    exact hρ.1.mul_mul_conjTranspose_same _
  have hsub : ∀ x, (D.lift * 𝒞.run q p p' α A ρ * D.liftᴴ).submatrix
      (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x)
      (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) =
      𝒞.run q (D.P x) (D.R x) (D.Mu x) A (η x) := fun x => by
    have h1 : (D.lift * 𝒞.run q p p' α A ρ * D.liftᴴ).submatrix
        (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x)
        (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) =
        D.J x * 𝒞.run q p p' α A ρ * (D.J x)ᴴ := by
      ext a b
      simp only [submatrix_apply, mul_apply, conjTranspose_apply, SectorDecomp.lift, of_apply]
    rw [h1, hη]
    simp only [Circuit.run]
    rw [← mixChan_eq_run (p := p) (p' := p') (α := α) A,
      ← mixChan_eq_run (p := D.P x) (p' := D.R x) (α := D.Mu x) A, mixChan_eq_repMix p p' α,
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
  rw [hsub, haarCE_run]
  rcases (hw_nn x).eq_or_lt with h0 | hpos
  · have him : (η x).trace.im = 0 := ((Complex.le_def.mp (hηpsd x).trace_nonneg).2).symm
    have hη0 : η x = 0 := (hηpsd x).trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
    simp only [Circuit.run]
    rw [← h0, zero_mul, hη0, map_zero, map_zero, sub_zero]
    exact traceNorm_zero_le
  · obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (η x).trace.re := ⟨_, rfl⟩
    rw [← hw] at hpos ⊢
    obtain ⟨η₀, hη₀⟩ : ∃ η₀ : SecOp n q (D.P x) (D.R x) (D.Mu x), η₀ = (w⁻¹ : ℝ) • η x := ⟨_, rfl⟩
    have hη₀s : η₀ ∈ Rqc.stateSet (PReg n q (D.P x) (D.R x) × D.Mu x) := by
      refine ⟨by rw [hη₀]; exact (hηpsd x).smul (inv_nonneg.2 hpos.le), ?_⟩
      rw [hη₀, trace_smul, Complex.smul_re, smul_eq_mul, ← hw, inv_mul_cancel₀ hpos.ne']
    have hharm₀ : harmProj n q (D.P x) (D.R x) (D.Mu x) * η₀ = η₀ := by
      rw [hη₀, Matrix.mul_smul, hη]
      simp only [← Matrix.mul_assoc, D.harm]
    have hD := hharm (D.d x) (D.P x) (D.R x) (D.hP x) (D.hR x) (D.Mu x) η₀ hη₀s hharm₀
    have e1 : η x = w • η₀ := by rw [hη₀, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have e : η x = (w : ℂ) • η₀ := e1.trans (Complex.coe_smul w η₀).symm
    have hherm : (𝒞.run q (D.P x) (D.R x) (D.Mu x) A η₀ - haarCE (D.P x) (D.R x) (D.Mu x) η₀).IsHermitian :=
      (run_mem_stateSet A hη₀s).1.isHermitian.sub
        ((isCondExp_haarCE (D.P x) (D.R x) (D.Mu x)).posSemidef _ hη₀s.1).isHermitian
    simp only [Circuit.run] at hD hherm ⊢
    rw [e, map_smul, map_smul, ← smul_sub]
    exact (traceNorm_smul_le hpos.le hherm).trans (mul_le_mul_of_nonneg_left hD hpos.le)

/-- The parallel error of all sectors from the harmonic states, in trace norm, for every circuit with a gap. -/
theorem Circuit.parErrLe_of_traceNorm {𝒞 : Circuit n} {p p' k A T₂ : ℕ} {θ g : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hθ : 0 < θ) (hpk : p + p' ≤ k) (hg0 : 0 ≤ g) (hgap : 𝒞.HasGap q k g) (hc : g ^ T₂ * k ≤ θ ^ 2)
    (hharm : ∀ j a b : ℕ, a + j = p → b + j = p' → ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : SecOp n q a b α),
      ρ ∈ Rqc.stateSet (PReg n q a b × α) → harmProj n q a b α * ρ = ρ →
        ApproxDesign.traceNorm (𝒞.run q a b α A ρ - haarCE a b α ρ) ≤ θ ^ 2 / 4) :
    ParErrLe (𝒞.law q (A + T₂)) p p' θ := by
  have _ := hn
  refine Circuit.parErrLe_law_of_run fun α Ω _ _ _ M hM hsum ρ hρ => ?_
  have : NeZero q := ⟨by omega⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = g ^ T₂ := ⟨_, rfl⟩
  rw [← hcdef] at hc
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact pow_nonneg hg0 _
  have hcontr : HsContr n q p p' (𝒞.many T₂).wt (𝒞.many T₂).gates c := by
    intro β _ _ X hX
    rw [mixChan_eq_run, hcdef]
    have h := hgap p p' hpk β X T₂
    rwa [hX, sub_zero] at h
  obtain ⟨D⟩ := exists_sectorDecomp (n := n) (q := q) p p' α
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = 𝒞.run q p p' α A ρ := ⟨_, rfl⟩
  have hσ : σ ∈ Rqc.stateSet (PReg n q p p' × α) := by
    rw [hσdef]
    exact run_mem_stateSet A hρ
  have hρhpsd : (D.lift * σ * D.liftᴴ).PosSemidef := hσ.1.mul_mul_conjTranspose_same _
  have hρhtr : (D.lift * σ * D.liftᴴ).trace.re ≤ 1 := by rw [D.trace_lift_conj, hσ.2]
  have hHρh : D.harmSum n q * (D.lift * σ * D.liftᴴ) = D.lift * σ * D.liftᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, D.harmSum_mul_lift]
  have hhell : ((Rqc.msqrt (Rqc.blockPinch Sigma.fst (D.lift * σ * D.liftᴴ)) -
      Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst (D.lift * σ * D.liftᴴ)))) ^ 2).trace.re ≤ (θ / 2) ^ 2 := by
    have h := sectorDecomp_sum_traceNorm_run_le hharm D hρ
    rw [← hσdef] at h
    exact h.trans (le_of_eq (by ring))
  have hw : IsMixWeight (𝒞.many T₂).wt := ⟨(𝒞.many T₂).wt_nonneg, (𝒞.many T₂).wt_sum⟩
  have hmain : ∑ o, |(M o * 𝒞.run q p p' α T₂ σ).trace.re - (M o * haarCE p p' α σ).trace.re| ≤
      2 * (θ / 2) + Real.sqrt (c * (min p p' : ℕ)) := by
    refine D.sum_povm_le_of_lift (by positivity) (fun M' hM' hsum' => ?_) M hM hsum
    simp only [Circuit.run]
    rw [← mixChan_eq_run, D.lift_mixChan, D.lift_haarCE]
    exact D.reassembly hw hc0 hcontr hρhpsd hρhtr hHρh (by positivity) hhell M' hM' hsum'
  rw [hσdef, ← Circuit.run_add, haarCE_run] at hmain
  have h2 : Real.sqrt (c * (min p p' : ℕ)) ≤ θ := by
    have hm : c * (min p p' : ℕ) ≤ c * k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : min p p' ≤ k)) hc0
    exact (Real.sqrt_le_sqrt (hm.trans hc)).trans_eq (Real.sqrt_sq hθ.le)
  linarith only [hmain, h2]

/-! ## Random matchings -/

theorem law_matchCircuit (T : ℕ) : (matchCircuit n).law q T = matchLaw n q T := rfl

/-- **Two blocks of matching layers** with parallel error `θ` form a coherent design. -/
theorem isCoherentDesign_match_of_law (hn : 2 ≤ n) {k T₁ T₂ : ℕ} {θ : ℝ} (hT₁ : 0 < T₁)
    (h₁ : AFwdLe ((matchCircuit n).law q T₁) k θ) (h₂ : AFwdLe ((matchCircuit n).law q T₂) k θ) :
    ApproxDesign.IsCoherentDesign (ApproxDesign.scheduleLaw q (matchingSchedule n (T₁ + T₂))) k
      ((2 * k + 1) * (√(2 * θ) + √(2 * θ))) :=
  isCoherentDesign_matching_of_aFwdLe hn hT₁ h₁ h₂

/-! ## Random pairs -/

theorem lawAvg_ofFn_get {T : ℕ} (S : Fin T → Edge n) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    lawAvg (q := q) (List.ofFn S).get f = lawAvg S f := by
  have key : ∀ (m : ℕ) (h : m = T), lawAvg (q := q) (fun i : Fin m => S (Fin.cast h i)) f = lawAvg S f := by
    intro m h
    subst h
    rfl
  have e : (List.ofFn S).get = fun i => S (Fin.cast List.length_ofFn i) := funext fun i => List.get_ofFn S i
  rw [e]
  exact key _ _

theorem law_pairCircuit (hn : 2 ≤ n) (T : ℕ) : (pairCircuit hn).law q T = iidLawW n q (unifW n) T := by
  funext f
  show ∑ S : Fin T → Edge n, schedWeight (unifW n) S * lawAvg (q := q) (List.ofFn S).get f = _
  simp only [lawAvg_ofFn_get]
  rfl

/-- **Two blocks of i.i.d. random gates** with parallel error `θ` form a coherent design. -/
theorem isCoherentDesign_randomEdge_of_aFwdLe {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {k T₁ T₂ : ℕ} {θ : ℝ} (hT₁ : 0 < T₁) (h₁ : AFwdLe (iidLawW n q w T₁) k θ) (h₂ : AFwdLe (iidLawW n q w T₂) k θ) :
    ApproxDesign.IsCoherentDesign (ApproxDesign.randomEdgeLaw q w (T₁ + T₂)) k
      ((2 * k + 1) * (√(2 * θ) + √(2 * θ))) := by
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 T₁
  have := IidMeasW.isProbabilityMeasure (q := q) hw0 hw1 T₂
  let A : IidSpace n q T₁ → UG (Reg n q) := fun x => ⟨IidMeas.circ x, IidMeas.circ_mem_unitary x⟩
  let B : IidSpace n q T₂ → UG (Reg n q) := fun x => ⟨IidMeas.circ x, IidMeas.circ_mem_unitary x⟩
  have hA : Measurable A := IidMeas.continuous_circ.measurable.subtype_mk
  have hB : Measurable B := IidMeas.continuous_circ.measurable.subtype_mk
  have h₁' : AFwdLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂IidMeasW.measure n q w T₁) k θ :=
    (IidMeas.aFwdLe_congr fun f hf => IidMeasW.law_eq_integral hw0 hw1 hf).1 h₁
  have h₂' : AFwdLe (fun f => ∫ y, f (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂IidMeasW.measure n q w T₂) k θ := by
    refine (IidMeas.aFwdLe_congr fun f hf => ?_).1 h₂
    rw [← IidMeasW.law_conjTranspose w f]
    exact IidMeasW.law_eq_integral hw0 hw1 (f := fun U => f Uᴴ) (hf.comp continuous_id.matrix_conjTranspose)
  have := ApproxDesign.isProbabilityMeasure_randomEdgeLaw (q := q) hw0 hw1 (T₁ + T₂)
  have hphase : ∀ ζ : ℂ, star ζ * ζ = 1 → ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f →
      ∫ x, f (ζ • (A x : Matrix (Reg n q) (Reg n q) ℂ)) ∂IidMeasW.measure n q w T₁ =
        ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂IidMeasW.measure n q w T₁ := fun ζ hζ f hf =>
    (IidMeasW.law_eq_integral hw0 hw1 (f := fun U => f (ζ • U)) (hf.comp (continuous_id.const_smul ζ))).symm.trans
      ((iidLawW_phase hT₁ w hζ f).trans (IidMeasW.law_eq_integral hw0 hw1 hf))
  exact ApproxDesign.isCoherentDesign_of_measure (ν := ApproxDesign.randomEdgeLaw q w (T₁ + T₂)) hA hB hphase h₁' h₂'
    (fun f hf => by
      refine (ApproxDesign.measureLaw_randomEdgeLaw hw0 (T₁ + T₂) hf).trans ?_
      rw [IidMeasW.law_add_eq_integral hw0 hw1 hf]
      exact (integral_prod (fun p : IidSpace n q T₁ × IidSpace n q T₂ => f (IidMeas.circ p.2 * IidMeas.circ p.1))
        (Rqc.integrable_of_continuous _ (hf.comp ((IidMeas.continuous_circ.comp continuous_snd).matrix_mul
          (IidMeas.continuous_circ.comp continuous_fst))))).symm)

/-- **Two blocks of gates on random pairs** with parallel error `θ` form a coherent design. -/
theorem isCoherentDesign_pairs_of_law (hq : 2 ≤ q) (hn : 2 ≤ n) {k T₁ T₂ : ℕ} {θ : ℝ} (hT₁ : 0 < T₁)
    (h₁ : AFwdLe ((pairCircuit hn).law q T₁) k θ) (h₂ : AFwdLe ((pairCircuit hn).law q T₂) k θ) :
    ApproxDesign.IsCoherentDesign (ApproxDesign.randomEdgeLaw q (unifW n) (T₁ + T₂)) k
      ((2 * k + 1) * (√(2 * θ) + √(2 * θ))) := by
  have _ := hq
  rw [law_pairCircuit] at h₁ h₂
  exact isCoherentDesign_randomEdge_of_aFwdLe (ApproxDesign.unifW_nonneg hn) (sum_unifW hn) hT₁ h₁ h₂

end StrongKDesign.UnifAdd

end
