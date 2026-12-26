import Designs.Strong.Additive.HigherMoments.Sweeps.MiddleSeed
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.SeedMarginals
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.MixedChannel

/-!
# The error of one sector from the decay of traceless states

A sector `(p, r)` is embedded into the direct sum of its traceless parts `(p − j, r − j)`. A seed of `T₁` random gates
with `(1,1)` error `z` gives the pair marginals of every part (`margH_annChanW`); a filter moves the state by
`√(4 p r z)` to one whose parts have Bell weights at most `max 4 z⁻¹ · α^|A|` (`exists_filtered`); `S` gates bring every
part within relative entropy `t` of Haar; `s₂` gates contract the rest. This is `sum_abs_le_of_filtered`
(`Sweeps/MiddleSeed.lean`) for averaged channels.

## Main definition

* `annRep π w T`: the averaged channel of `T` random gates in any representation `π`; on the direct sum of the traceless
  parts it acts block by block as `annChanW` (`blk_annRep`), and the embedding intertwines the two (`lift_annChanW`).

## Main results

* **`sum_abs_le_of_filtered_annChanW`**: the bound `4 √(4 p r z) + 2 √t + √(c min p r)` for one measurement;
* `parErrLe_iidLawW_of_filtered`: the parallel error is at most `β` if `k² z ≤ (β/8)²`, `t ≤ (β/4)²`, `c k ≤ β²`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour

variable {n q k : ℕ}

/-! ## The averaged channel in any representation -/

section AnnRep

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The averaged channel of `T` independent gates with edge weights `w`, for the representation `π`: the mixture of
the gate twirls along all edge lists of length `T`. For `π = parRepA p r α` it is `annChanW p r α w T`. -/
def annRep (π : UG (Reg n q) →ₜ* unitaryGroup m ℂ) (w : Edge n → ℝ) (T : ℕ) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
  repMix π (fun τ : Fin T → Edge n => schedWeight w τ) (fun τ => List.ofFn τ)

theorem annChanW_eq_annRep (p r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ) (T : ℕ) :
    annChanW p r α w T = annRep (parRepA (n := n) (q := q) p r α) w T := by
  rw [← mixChan_schedWeight, mixChan_eq_repMix, annRep]

variable {π : UG (Reg n q) →ₜ* unitaryGroup m ℂ} {w : Edge n → ℝ}

theorem posSemidef_annRep (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) {X : Matrix m m ℂ}
    (hX : X.PosSemidef) : (annRep π w T X).PosSemidef :=
  posSemidef_repMix (isMixWeight_sched hw0 hw1 T) _ hX

theorem trace_annRep (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) (X : Matrix m m ℂ) :
    (annRep π w T X).trace = X.trace :=
  trace_repMix (isMixWeight_sched hw0 hw1 T) _ X

/-- A factor that commutes with the representation passes through the averaged channel. -/
theorem annRep_mul_fixed (T : ℕ) {F : Matrix m m ℂ} (hF : Rqc.InRepCommutant π F) (X : Matrix m m ℂ) :
    annRep π w T (X * F) = annRep π w T X * F :=
  repMix_mul_fixed _ _ hF X

/-- The global twirl absorbs the averaged channel. -/
theorem repHaar_annRep (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) (X : Matrix m m ℂ) :
    repHaar π (annRep π w T X) = repHaar π X := by
  rw [annRep, repMix_apply, map_sum]
  simp only [map_smul, repHaar_repChan]
  rw [← Finset.sum_smul, sum_weight (isMixWeight_sched hw0 hw1 T), one_smul]

end AnnRep

/-! ## The averaged channel on the direct sum of the traceless parts -/

section Blocks

variable {p r : ℕ}

theorem blk_complex_smul (D : Levels p r) (a : ℂ) (X : Matrix (D.Idx n q) (D.Idx n q) ℂ) (x : D.L) :
    blk D x (a • X) = a • blk D x X := rfl

/-- The averaged channel of the direct sum acts on each diagonal block as the averaged channel of its sector. -/
theorem blk_annRep (D : Levels p r) (x : D.L) (w : Edge n → ℝ) (T : ℕ) (X : Matrix (D.Idx n q) (D.Idx n q) ℂ) :
    blk D x (annRep (D.rep n q) w T X) = annChanW (D.P x) (D.R x) (D.Mu x) w T (blk D x X) := by
  rw [annRep, repMix_apply, blk_sum, annChanW_eq_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [blk_complex_smul, blk_repChan]

variable {α : Type} [Fintype α] [DecidableEq α] (D : SectorDecomp n q p r α)

/-- The embedding into the direct sum intertwines the averaged channels. -/
theorem lift_annChanW (w : Edge n → ℝ) (T : ℕ) (X : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ) :
    D.lift * annChanW p r α w T X * D.liftᴴ = annRep (D.rep n q) w T (D.lift * X * D.liftᴴ) := by
  rw [← mixChan_schedWeight]
  exact D.lift_mixChan _ _ X

/-- The component of the embedding in one block intertwines the averaged channels. -/
theorem conj_block_annChanW (x : D.L) (w : Edge n → ℝ) (T : ℕ)
    (X : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ) :
    D.J x * annChanW p r α w T X * (D.J x)ᴴ =
      annChanW (D.P x) (D.R x) (D.Mu x) w T (D.J x * X * (D.J x)ᴴ) := by
  rw [annChanW_eq_annRep p r α w T, annChanW_eq_annRep (D.P x) (D.R x) (D.Mu x) w T]
  exact conj_repMix (D.intertwine x) _ _ X

end Blocks

/-! ## One sector -/

/-- **One sector**: seed, decay of the traceless parts, contraction. -/
theorem sum_abs_le_of_filtered_annChanW (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n) {p r : ℕ} (hpr : p + r ≤ k)
    {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T₁ S s₂ : ℕ} {z : ℝ} (hz : 0 < z)
    (hz1 : 8 * ((p : ℝ) * r) * z ≤ 1) (hW : ParErrLe (iidLawW n q w T₁) 1 1 z) {t c : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c)
    (hdecay : ∀ (P R : ℕ), P + R ≤ k → ∀ (β : Type) [Fintype β] [DecidableEq β]
      (σ : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ), σ ∈ Rqc.stateSet (PReg n q P R × β) →
      harmProj n q P R β * σ = σ → CapH n q (fun A => max 4 z⁻¹ * colourAlpha q k ^ A.card) P R β σ →
      Rqc.Drel (annChanW P R β w S σ) (haarCE P R β (annChanW P R β w S σ)) ≤ t)
    (hc : ∀ (β : Type) [Fintype β] [DecidableEq β] (X : Matrix (PReg n q p r × β) (PReg n q p r × β) ℂ),
      haarCE p r β X = 0 → hsN (annChanW p r β w s₂ X) ≤ c * hsN X)
    {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω] {ρ : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p r × α)) (M : Ω → Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ)
    (hM : ∀ o, (M o).PosSemidef) (hsum : ∑ o, M o = 1) :
    ∑ o, |(M o * annChanW p r α w s₂ (annChanW p r α w S (annChanW p r α w T₁ ρ))).trace.re -
        (M o * haarCE p r α ρ).trace.re| ≤
      4 * Real.sqrt (4 * ((p : ℝ) * r) * z) + 2 * Real.sqrt t + Real.sqrt (c * (min p r : ℕ)) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have : NeZero q := ⟨by omega⟩
  have hc' : HsContr n q p r (fun τ : Fin s₂ → Edge n => schedWeight w τ) (fun τ => List.ofFn τ) c := by
    intro β _ _ X hX
    rw [mixChan_schedWeight]
    exact hc β X hX
  obtain ⟨D⟩ := exists_sectorDecomp (n := n) (q := q) p r α
  set β₀ := Real.sqrt (4 * ((p : ℝ) * r) * z) with hβ₀
  set ρW := annChanW p r α w T₁ ρ with hρW
  have hρWs : ρW ∈ Rqc.stateSet (PReg n q p r × α) := mem_stateSet_annChanW p r α w hw0 hw1 T₁ hρ
  set X := D.lift * ρW * D.liftᴴ with hX
  have hXpsd : X.PosSemidef := hρWs.1.mul_mul_conjTranspose_same _
  have hXtr : X.trace.re = 1 := by rw [hX, D.trace_lift_conj]; exact hρWs.2
  have hXH : D.harmSum n q * X = X := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.harmSum_mul_lift]
  have hmarg : ∀ x, MargH n q z (D.P x) (D.R x) (D.Mu x) (blk D.toLevels x X) := fun x => by
    have h1 : blk D.toLevels x X = D.J x * ρW * (D.J x)ᴴ := by
      ext a b
      simp only [submatrix_apply, hX, mul_apply, conjTranspose_apply, SectorDecomp.lift, of_apply]
    have h2 : D.J x * ρW * (D.J x)ᴴ =
        annChanW (D.P x) (D.R x) (D.Mu x) w T₁ (D.J x * ρ * (D.J x)ᴴ) := by
      rw [hρW]
      exact conj_block_annChanW D x w T₁ ρ
    rw [h1, h2]
    refine margH_annChanW hq hn hw1 hW _ _ _ _ (hρ.1.mul_mul_conjTranspose_same _) ?_
    simp only [← Matrix.mul_assoc, D.harm]
  obtain ⟨X', hX'psd, hX'tr, hX'H, hclose, hcap⟩ := exists_filtered D.toLevels (d := k) hq hn (by omega)
    (by omega) (by omega) hz hz1 hXpsd hXtr hXH hmarg
  set Φ₁ := annRep (D.rep n q) w S X' with hΦ₁
  have hΦpsd : Φ₁.PosSemidef := posSemidef_annRep hw0 hw1 S hX'psd
  have hΦtr : Φ₁.trace.re = 1 := by rw [hΦ₁, trace_annRep hw0 hw1]; exact hX'tr
  -- the blocks
  have hblock : ∀ x, Rqc.Drel (blk D.toLevels x Φ₁)
      (haarCE (D.P x) (D.R x) (D.Mu x) (blk D.toLevels x Φ₁)) ≤ (blk D.toLevels x X').trace.re * t := by
    intro x
    rw [hΦ₁, blk_annRep]
    set Y := blk D.toLevels x X' with hY
    have hYpsd : Y.PosSemidef := hX'psd.submatrix _
    have hv0 : 0 ≤ Y.trace.re := (Complex.le_def.mp hYpsd.trace_nonneg).1
    rcases hv0.eq_or_lt with h0 | hpos
    · have him : Y.trace.im = 0 := ((Complex.le_def.mp hYpsd.trace_nonneg).2).symm
      have hY0 : Y = 0 := hYpsd.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
      rw [← h0, zero_mul, hY0]
      simp [Rqc.Drel]
    · set v := Y.trace.re with hv
      set σ := (v⁻¹ : ℝ) • Y with hσdef
      have hσ : σ ∈ Rqc.stateSet (PReg n q (D.P x) (D.R x) × D.Mu x) := by
        refine ⟨hYpsd.smul (inv_nonneg.2 hpos.le), ?_⟩
        rw [hσdef, trace_smul, Complex.smul_re, smul_eq_mul, ← hv, inv_mul_cancel₀ hpos.ne']
      have hharm : harmProj n q (D.P x) (D.R x) (D.Mu x) * σ = σ := by
        have h := congrArg (blk D.toLevels x) hX'H
        rw [Levels.harmSum, blk_blockDiagonal'_mul, ← hY] at h
        rw [hσdef, Matrix.mul_smul, h]
      have hPR : D.P x + D.R x ≤ k := by
        have h1 := D.hP x
        have h2 := D.hR x
        omega
      have hcapσ := capH_inv_smul (q := q) hpos (hcap x)
      have h := hdecay (D.P x) (D.R x) hPR (D.Mu x) σ hσ hharm hcapσ
      set ξ := annChanW (D.P x) (D.R x) (D.Mu x) w S σ with hξ
      have hξpsd : ξ.PosSemidef := posSemidef_annChanW _ _ _ w hw0 S hσ.1
      have e : annChanW (D.P x) (D.R x) (D.Mu x) w S Y = v • ξ := by
        have e1 : Y = v • σ := by rw [hσdef, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [hξ, e1, LinearMap.map_smul_of_tower]
      rw [e, (isCondExp_haarCE (D.P x) (D.R x) (D.Mu x)).Drel_smul hξpsd.isHermitian hpos]
      exact mul_le_mul_of_nonneg_left h hpos.le
  have hhell : ((Rqc.msqrt (Rqc.blockPinch Sigma.fst Φ₁) -
      Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst Φ₁))) ^ 2).trace.re ≤ Real.sqrt t ^ 2 := by
    rw [Real.sq_sqrt ht]
    refine (D.hell_le_sum_Drel hΦpsd).trans ((Finset.sum_le_sum fun x _ => hblock x).trans_eq ?_)
    rw [← Finset.sum_mul, ← trace_eq_sum_blk, hX'tr, one_mul]
  have hΦH : D.harmSum n q * Φ₁ = Φ₁ := by
    have hX'R : X' * D.harmSum n q = X' := by
      have h := congrArg conjTranspose hX'H
      rwa [conjTranspose_mul, D.conjTranspose_harmSum, hX'psd.isHermitian.eq] at h
    have h : Φ₁ * D.harmSum n q = Φ₁ := by
      rw [hΦ₁, ← annRep_mul_fixed S D.inRepCommutant_harmSum, hX'R]
    have h' := congrArg conjTranspose h
    rwa [conjTranspose_mul, D.conjTranspose_harmSum, hΦpsd.isHermitian.eq] at h'
  have hE : Rqc.IsCondExp (repHaar (D.rep n q)) := Rqc.isCondExp_groupTwirl _ _
  refine D.sum_povm_le_of_lift (by positivity) (fun M' hM' hsum' => ?_) M hM hsum
  have e1 : D.lift * annChanW p r α w s₂ (annChanW p r α w S ρW) * D.liftᴴ =
      annRep (D.rep n q) w s₂ (annRep (D.rep n q) w S X) := by
    rw [lift_annChanW, lift_annChanW, ← hX]
  have e2 : D.lift * haarCE p r α ρ * D.liftᴴ = repHaar (D.rep n q) X := by
    rw [← haarCE_annChanW p r α w hw1 T₁ ρ, ← hρW, D.lift_haarCE, ← hX]
  rw [e1, e2]
  have htrX : X.trace.re = X'.trace.re := by rw [hXtr, hX'tr]
  have h1 : ∑ o, |(M' o * annRep (D.rep n q) w s₂ (annRep (D.rep n q) w S X)).trace.re -
      (M' o * annRep (D.rep n q) w s₂ Φ₁).trace.re| ≤ 2 * β₀ := by
    have htr₂ : (annRep (D.rep n q) w s₂ (annRep (D.rep n q) w S X)).trace.re =
        (annRep (D.rep n q) w s₂ Φ₁).trace.re := by
      rw [trace_annRep hw0 hw1 s₂ (annRep (D.rep n q) w S X), trace_annRep hw0 hw1 S X,
        trace_annRep hw0 hw1 s₂ Φ₁, hΦtr, hXtr]
    refine sum_abs_povm_le_of_effClose ?_ htr₂ M' hM' hsum'
    rw [hΦ₁]
    exact effClose_map (fun Y hY => posSemidef_annRep hw0 hw1 _ hY) (fun Y => trace_annRep hw0 hw1 _ Y)
      (effClose_map (fun Y hY => posSemidef_annRep hw0 hw1 _ hY) (fun Y => trace_annRep hw0 hw1 _ Y) hclose)
  have h2 : ∑ o, |(M' o * annRep (D.rep n q) w s₂ Φ₁).trace.re - (M' o * repHaar (D.rep n q) X').trace.re| ≤
      2 * Real.sqrt t + Real.sqrt (c * (min p r : ℕ)) := by
    have h := D.reassembly (w := fun τ : Fin s₂ → Edge n => schedWeight w τ) (ls := fun τ => List.ofFn τ)
      (isMixWeight_sched hw0 hw1 s₂) hc0 hc' hΦpsd hΦtr.le hΦH (Real.sqrt_nonneg t) hhell M' hM' hsum'
    rw [show repHaar (D.rep n q) Φ₁ = repHaar (D.rep n q) X' from repHaar_annRep hw0 hw1 S X'] at h
    exact h
  have h3 : ∑ o, |(M' o * repHaar (D.rep n q) X').trace.re - (M' o * repHaar (D.rep n q) X).trace.re| ≤
      2 * β₀ := by
    have h := sum_abs_povm_le_of_effClose (effClose_map (fun Y hY => hE.posSemidef Y hY) (fun Y => hE.trace Y) hclose)
      (by rw [hE.trace, hE.trace]; exact htrX) M' hM' hsum'
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => abs_sub_comm _ _)) h
  have tri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |c - d| := fun a b c d => by
    have h1 := abs_sub_le a b d
    have h2 := abs_sub_le b c d
    linarith
  refine (Finset.sum_le_sum fun o _ => tri _ ((M' o * annRep (D.rep n q) w s₂ Φ₁).trace.re)
    ((M' o * repHaar (D.rep n q) X').trace.re) _).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

/-- **The parallel error of one sector**, at accuracy `β`. -/
theorem parErrLe_iidLawW_of_filtered (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n) {p r : ℕ} (hpr : p + r ≤ k)
    {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T₁ S s₂ : ℕ} {z β : ℝ} (hβ : 0 < β) (hz : 0 < z)
    (hz1 : 8 * ((p : ℝ) * r) * z ≤ 1) (hW : ParErrLe (iidLawW n q w T₁) 1 1 z) {t c : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c)
    (hdecay : ∀ (P R : ℕ), P + R ≤ k → ∀ (β' : Type) [Fintype β'] [DecidableEq β']
      (σ : Matrix (PReg n q P R × β') (PReg n q P R × β') ℂ), σ ∈ Rqc.stateSet (PReg n q P R × β') →
      harmProj n q P R β' * σ = σ → CapH n q (fun A => max 4 z⁻¹ * colourAlpha q k ^ A.card) P R β' σ →
      Rqc.Drel (annChanW P R β' w S σ) (haarCE P R β' (annChanW P R β' w S σ)) ≤ t)
    (hc : ∀ (β' : Type) [Fintype β'] [DecidableEq β'] (X : Matrix (PReg n q p r × β') (PReg n q p r × β') ℂ),
      haarCE p r β' X = 0 → hsN (annChanW p r β' w s₂ X) ≤ c * hsN X)
    (hzβ : (k : ℝ) ^ 2 * z ≤ (β / 8) ^ 2) (htβ : t ≤ (β / 4) ^ 2) (hcβ : c * k ≤ β ^ 2) :
    ParErrLe (iidLawW n q w (T₁ + S + s₂)) p r β := by
  intro α Ω _ _ _ x
  have hρ : x.ρ ∈ Rqc.stateSet (PReg n q p r × α) := ⟨x.ρ_psd, by rw [x.ρ_trace, Complex.one_re]⟩
  show (1 / 2 : ℝ) * ∑ o, |iidLawW n q w (T₁ + S + s₂) (fun U => parProb x U o) -
    haarLaw (fun U => parProb x U o)| ≤ β
  simp only [iidLawW_parProb, haarLaw_parProb]
  have h := sum_abs_le_of_filtered_annChanW hq hk hn hpr hw0 hw1 hz hz1 hW ht hc0 hdecay hc hρ x.M x.M_psd x.M_sum
  have e : annChanW p r α w s₂ (annChanW p r α w S (annChanW p r α w T₁ x.ρ)) =
      annChanW p r α w (T₁ + S + s₂) x.ρ := by
    rw [annChanW_add p r α w (T₁ + S) s₂, annChanW_add p r α w T₁ S]
  rw [e] at h
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hprR : (p : ℝ) + r ≤ k := by exact_mod_cast hpr
  have hsq : 4 * ((p : ℝ) * r) ≤ (k : ℝ) ^ 2 := by
    have h1 : ((p : ℝ) + r) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hprR 2
    nlinarith only [h1, sq_nonneg ((p : ℝ) - r)]
  have h1 : Real.sqrt (4 * ((p : ℝ) * r) * z) ≤ β / 8 :=
    (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hsq hz.le).trans hzβ)).trans_eq (Real.sqrt_sq (by positivity))
  have h2 : Real.sqrt t ≤ β / 4 := (Real.sqrt_le_sqrt htβ).trans_eq (Real.sqrt_sq (by positivity))
  have h3 : Real.sqrt (c * (min p r : ℕ)) ≤ β := by
    have hm : c * (min p r : ℕ) ≤ c * k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : min p r ≤ k)) hc0
    exact (Real.sqrt_le_sqrt (hm.trans hcβ)).trans_eq (Real.sqrt_sq hβ.le)
  linarith only [h, h1, h2, h3]

end StrongKDesign

end
