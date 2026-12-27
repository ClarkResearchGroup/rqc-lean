import Designs.Strong.Additive.HigherMoments.Sweeps.Chosen.ColouredSweep
import Designs.Strong.Additive.SecondMoments.Sweeps.Chosen.Proof
import Designs.Strong.Additive.HigherMoments.Sweeps.Chosen.MixedBlocks
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import RqcLean.Matrix.Functions.PowersStormer

/-!
# One half of the designed schedule: forward parallel error

The schedule is a seed of two-copy accuracy `θ² / (64 n k²)` (`twoDesignChosen`), the block schedule
(`exists_blockSchedule`) and `O(log (k / θ))` sweeps of all edges. In every harmonic sector the seed followed by the
blocks is within `θ² / 8` of Haar in effects; the harmonic sectors are reassembled with the Powers–Størmer
inequality and
the Hilbert–Schmidt contraction of the last sweeps. Small systems (`n < 2 ℓ`) use sweeps alone.

## Main results

* `effClose_seed_blocks`: the harmonic sectors after the seed and the blocks;
* `tvLe_of_harm_effClose`: from the harmonic sectors to a whole sector;
* **`exists_half`**: a layered schedule of depth `C (diam G + k log (2 n k / θ))` with forward error at most `θ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign SweepColour

variable {n q : ℕ}

/-! ## Effects and tests -/

section Tv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem effClose_of_tvLe' {X Y : Matrix ι ι ℂ} (htr : X.trace = Y.trace) {δ : ℝ} (h : TvLe X Y δ) :
    EffClose X Y δ := by
  intro M hM hM1
  have := abs_effect_le_of_povm htr (B := 2 * δ) (fun M' hM' hsum => by
    have := h Bool M' hM' hsum
    linarith) hM hM1
  linarith

theorem tvLe_of_effClose' {X Y : Matrix ι ι ℂ} (htr : X.trace = Y.trace) {δ : ℝ} (h : EffClose X Y δ) :
    TvLe X Y δ := by
  intro Ω _ M hM hsum
  have := sum_abs_povm_le_of_effClose h (by rw [htr]) M hM hsum
  linarith

end Tv

/-! ## The harmonic sectors after the seed and the blocks -/

/-- **The seed and the blocks on a harmonic state.** -/
theorem effClose_seed_blocks (hq : 2 ≤ q) (hn : 1 ≤ n) {k ℓ M a : ℕ} (W0 : Fin a → Edge n) {z δ : ℝ}
    (hW0 : ParErrLe (lawAvg (q := q) W0) 1 1 z) (hz : 0 ≤ z)
    {A : Fin (M + 1) → Finset (Fin n)} (BC : BlockChain A ℓ) (W : List (Edge n))
    (hW : ∀ (p p' : ℕ), p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
      ChanTvLe (chanList (q := q) p p' α W) (seqComp fun j => regionCE p p' α (A j)) ((M + 1 : ℕ) * δ))
    (h2k : 2 * k ^ 2 ≤ q ^ ℓ) {P R : ℕ} (hPR : P + R ≤ k) (β : Type) [Fintype β] [DecidableEq β]
    (ξ : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ) (hξ : ξ ∈ Rqc.stateSet (PReg n q P R × β))
    (hh : harmProj n q P R β * ξ = ξ) :
    EffClose (chanList P R β (List.ofFn W0 ++ W) ξ) (haarCE P R β ξ)
      ((M + 1 : ℕ) * δ + (((M : ℝ) + 2) * (2 * (k : ℝ) ^ 2 * (z + 3 / (q : ℝ) ^ (2 * ℓ))) +
        (Real.exp (2 * ((M : ℝ) + 1) * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ) - 1))) := by
  have hq1 : 1 ≤ q := by omega
  set ρ' := chanList P R β (List.ofFn W0) ξ with hρ'
  have hρ's : ρ' ∈ Rqc.stateSet (PReg n q P R × β) := mem_stateSet_chanList _ _ β _ hξ
  have hseq := seqComp_mem_stateSet (E := fun j => regionCE (q := q) P R β (A j))
    (fun j => isCondExp_regionCE P R β _) hρ's
  rw [chanList_append, ← hρ']
  have h1 : EffClose (chanList P R β W ρ') (seqComp (fun j => regionCE P R β (A j)) ρ') ((M + 1 : ℕ) * δ) := by
    refine effClose_of_tvLe' ?_ (hW P R hPR β ρ' hρ's)
    have e : (seqComp (fun j => regionCE (q := q) P R β (A j)) ρ').trace.re = 1 := hseq.2
    have e' : (chanList P R β W ρ').trace.re = 1 := by rw [trace_chanList]; exact hρ's.2
    have him : ∀ X : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ, X.PosSemidef → X.trace.im = 0 :=
      fun X hX => ((Complex.le_def.mp hX.trace_nonneg).2).symm
    exact Complex.ext (e'.trans e.symm)
      ((him _ (posSemidef_chanList _ _ _ _ hρ's.1)).trans (him _ hseq.1).symm)
  refine effClose_trans h1 ?_
  rw [show haarCE P R β ξ = haarCE P R β ρ' from (haarCE_chanList _ _ β _ ξ).symm]
  have hz' : 0 ≤ ((M : ℝ) + 2) * (2 * (k : ℝ) ^ 2 * (z + 3 / (q : ℝ) ^ (2 * ℓ))) := by positivity
  by_cases h0 : P = 0 ∨ R = 0
  · have h2t : 2 * (P + R) ^ 2 ≤ q ^ ℓ :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPR _)).trans h2k
    refine effClose_mono (effClose_ordinary_blocks β hq1 BC P R h0 h2t hρ's) ?_
    have hPRk : ((P + R : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hPR) 2
    have : Real.exp (2 * ((M : ℝ) + 1) * ((P + R : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) ≤
        Real.exp (2 * ((M : ℝ) + 1) * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ) := by
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left hPRk (by positivity)
    linarith
  · obtain ⟨r, rfl⟩ : ∃ r, P = r + 1 := ⟨P - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', R = r' + 1 := ⟨R - 1, by omega⟩
    have hm : PairMarg ρ' z := pairMarg_of_seed hq hn W0 hW0 hξ hh
    refine effClose_mono (effClose_mixed_blocks (α := β) hq BC hPR h2k hρ's hm) ?_
    have hk : ((r : ℝ) + 1) + ((r' : ℝ) + 1) ≤ k := by exact_mod_cast hPR
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hr' : (0 : ℝ) ≤ r' := Nat.cast_nonneg r'
    have h2 := pow_le_pow_left₀ (by positivity) hk 2
    have hpp : ((r : ℝ) + 1) * ((r' : ℝ) + 1) ≤ (k : ℝ) ^ 2 := by nlinarith only [h2, hr, hr']
    have hsq : ((r : ℝ) + 1) ^ 2 + ((r' : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith only [h2, hr, hr']
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right (by linarith only [hpp]) ?_
      positivity
    · refine sub_le_sub_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))) _
      exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-! ## From the harmonic sectors to a whole sector -/

/-- **Reassembly from effect distances.** Suppose `l₁` brings every harmonic state of the sectors `a + b ≤ k` within `B`
of Haar in effects, `B ≤ θ² / 8`, and `l₂` contracts the sector `(p, r)` by `c` with `c k ≤ θ²`. Then `l₁ l₂` is within
`θ` of Haar in total variation on every state of the sector `(p, r)`. -/
theorem tvLe_of_harm_effClose (hq : 1 ≤ q) {k p r : ℕ} (hpr : p + r ≤ k) (l₁ l₂ : List (Edge n)) {B c θ : ℝ}
    (hθ : 0 ≤ θ) (hB0 : 0 ≤ B) (hB : B ≤ θ ^ 2 / 8) (hc0 : 0 ≤ c) (hck : c * k ≤ θ ^ 2)
    (hc : HsContr n q p r (fun _ : Unit => 1) (fun _ => l₂) c)
    (hharm : ∀ (P R : ℕ), P + R ≤ k → ∀ (β : Type) [Fintype β] [DecidableEq β]
      (ξ : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ), ξ ∈ Rqc.stateSet (PReg n q P R × β) →
      harmProj n q P R β * ξ = ξ → EffClose (chanList P R β l₁ ξ) (haarCE P R β ξ) B)
    {α : Type} [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ)
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p r × α)) :
    TvLe (chanList p r α (l₁ ++ l₂) ρ) (haarCE p r α ρ) θ := by
  classical
  intro Ω _ M hM hsum
  have : NeZero q := ⟨by omega⟩
  obtain ⟨D⟩ := exists_sectorDecomp (n := n) (q := q) p r α
  set σ := chanList p r α l₁ ρ with hσ
  have hσs : σ ∈ Rqc.stateSet (PReg n q p r × α) := mem_stateSet_chanList _ _ α _ hρ
  set ρh := D.lift * σ * D.liftᴴ with hρh
  have hρhpsd : ρh.PosSemidef := hσs.1.mul_mul_conjTranspose_same _
  have hρhtr : ρh.trace.re ≤ 1 := by rw [hρh, D.trace_lift_conj, hσs.2]
  have hHρh : D.harmSum n q * ρh = ρh := by
    rw [hρh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.harmSum_mul_lift]
  have hblk : ∀ (Z : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ) (x : D.L),
      blk D.toLevels x (D.lift * Z * D.liftᴴ) = D.J x * Z * (D.J x)ᴴ := fun Z x => by
    ext a b
    simp only [submatrix_apply, mul_apply, conjTranspose_apply, SectorDecomp.lift, of_apply]
  set A := fun x => blk D.toLevels x ρh with hA
  have hApsd : ∀ x, (A x).PosSemidef := fun x => hρhpsd.submatrix _
  have hE : ∀ x, Rqc.IsCondExp (haarCE (n := n) (q := q) (D.P x) (D.R x) (D.Mu x)) := fun x =>
    isCondExp_haarCE _ _ _
  have hblock : ∀ x, ((Rqc.msqrt (A x) - Rqc.msqrt (haarCE (D.P x) (D.R x) (D.Mu x) (A x))) *
      (Rqc.msqrt (A x) - Rqc.msqrt (haarCE (D.P x) (D.R x) (D.Mu x) (A x)))).trace.re ≤
        2 * B * (D.J x * ρ * (D.J x)ᴴ).trace.re := by
    intro x
    set Y := D.J x * ρ * (D.J x)ᴴ with hY
    have hYpsd : Y.PosSemidef := hρ.1.mul_mul_conjTranspose_same _
    have hAY : A x = chanList (D.P x) (D.R x) (D.Mu x) l₁ Y := by
      have h2 : D.J x * σ * (D.J x)ᴴ = chanList (D.P x) (D.R x) (D.Mu x) l₁ Y := by
        rw [hσ, hY, chanList_eq_repChan, chanList_eq_repChan]
        exact conj_repChan (D.intertwine x) l₁ ρ
      exact (hblk σ x).trans h2
    have hv0 : 0 ≤ Y.trace.re := (Complex.le_def.mp hYpsd.trace_nonneg).1
    rcases hv0.eq_or_lt with h0 | hpos
    · have him : Y.trace.im = 0 := ((Complex.le_def.mp hYpsd.trace_nonneg).2).symm
      have hY0 : Y = 0 := hYpsd.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
      rw [← h0, mul_zero, hAY, hY0, map_zero, map_zero, sub_self, Matrix.zero_mul, trace_zero, Complex.zero_re]
    · set v := Y.trace.re with hv
      set ξ := (v⁻¹ : ℝ) • Y with hξdef
      have hξ : ξ ∈ Rqc.stateSet (PReg n q (D.P x) (D.R x) × D.Mu x) := by
        refine ⟨hYpsd.smul (inv_nonneg.2 hpos.le), ?_⟩
        rw [hξdef, trace_smul, Complex.smul_re, smul_eq_mul, ← hv, inv_mul_cancel₀ hpos.ne']
      have hharmξ : harmProj n q (D.P x) (D.R x) (D.Mu x) * ξ = ξ := by
        rw [hξdef, Matrix.mul_smul, hY]
        simp only [← Matrix.mul_assoc, D.harm]
      have hPR : D.P x + D.R x ≤ k := by
        have h1 := D.hP x
        have h2 := D.hR x
        omega
      have h := hharm (D.P x) (D.R x) hPR (D.Mu x) ξ hξ hharmξ
      have eY : Y = v • ξ := by rw [hξdef, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have e1 : A x = v • chanList (D.P x) (D.R x) (D.Mu x) l₁ ξ := by
        rw [hAY, eY, LinearMap.map_smul_of_tower]
      have e2 : haarCE (D.P x) (D.R x) (D.Mu x) (A x) = v • haarCE (D.P x) (D.R x) (D.Mu x) ξ := by
        rw [e1, LinearMap.map_smul_of_tower, haarCE_chanList]
      have hEpsd := (hE x).posSemidef _ (hApsd x)
      have key := Rqc.trace_sq_sub_le_of_effect (Rqc.msqrt_posSemidef (hApsd x)) (Rqc.msqrt_posSemidef hEpsd)
        (δ := v * B) (fun M' hM' hM1' => by
          rw [Rqc.msqrt_mul_msqrt_of_posSemidef (hApsd x), Rqc.msqrt_mul_msqrt_of_posSemidef hEpsd, e2, e1,
            ← smul_sub, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, abs_mul,
            abs_of_pos hpos, Matrix.mul_sub, trace_sub, Complex.sub_re]
          exact mul_le_mul_of_nonneg_left (h M' hM' hM1') hpos.le)
      exact key.trans_eq (by ring)
  have htot : ∑ x, (D.J x * ρ * (D.J x)ᴴ).trace.re = 1 := by
    have h := trace_eq_sum_blk D.toLevels (D.lift * ρ * D.liftᴴ)
    rw [D.trace_lift_conj, hρ.2] at h
    rw [h]
    exact Finset.sum_congr rfl fun x _ => by rw [hblk]
  have hhell : ((Rqc.msqrt (Rqc.blockPinch Sigma.fst ρh) -
      Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst ρh))) ^ 2).trace.re ≤ Real.sqrt (2 * B) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), blockPinch_eq_blockDiagonal']
    change ((Rqc.msqrt (blockDiagonal' A) - Rqc.msqrt (repHaar (D.rep n q) (blockDiagonal' A))) ^ 2).trace.re ≤ _
    rw [D.repHaar_blockDiagonal', msqrt_blockDiagonal' hApsd,
      msqrt_blockDiagonal' fun x => (hE x).posSemidef _ (hApsd x), ← blockDiagonal'_sub, sq,
      ← blockDiagonal'_mul, trace_blockDiagonal', Complex.re_sum]
    refine (Finset.sum_le_sum fun x _ => hblock x).trans_eq ?_
    rw [← Finset.mul_sum, htot, mul_one]
  have hsqB : Real.sqrt (2 * B) ≤ θ / 2 := by
    refine (Real.sqrt_le_sqrt (show 2 * B ≤ (θ / 2) ^ 2 by
      rw [show (θ / 2) ^ 2 = 2 * (θ ^ 2 / 8) by ring]; linarith)).trans_eq (Real.sqrt_sq (by positivity))
  have hsqc : Real.sqrt (c * (min p r : ℕ)) ≤ θ := by
    refine (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left ?_ hc0).trans hck)).trans_eq (Real.sqrt_sq hθ)
    exact_mod_cast (by omega : min p r ≤ k)
  have main : ∑ o, |(M o * chanList p r α l₂ σ).trace.re - (M o * haarCE p r α ρ).trace.re| ≤
      2 * Real.sqrt (2 * B) + Real.sqrt (c * (min p r : ℕ)) := by
    refine D.sum_povm_le_of_lift (by positivity) (fun M' hM' hsum' => ?_) M hM hsum
    have e1 : D.lift * chanList p r α l₂ σ * D.liftᴴ = repChan (D.rep n q) l₂ ρh := by
      rw [chanList_eq_repChan, conj_repChan D.rep_mul_lift, ← hρh]
    have e2 : D.lift * haarCE p r α ρ * D.liftᴴ = repHaar (D.rep n q) ρh := by
      rw [← haarCE_chanList p r α l₁ ρ, ← hσ, D.lift_haarCE, ← hρh]
    rw [e1, e2]
    have h := D.reassembly (w := fun _ : Unit => 1) (ls := fun _ => l₂) isMixWeight_unit hc0 hc hρhpsd hρhtr hHρh
      (Real.sqrt_nonneg (2 * B)) hhell M' hM' hsum'
    simpa only [repMix_unit] using h
  rw [chanList_append, ← hσ]
  linarith

/-! ## Arithmetic -/

/-- The logarithms of the parameters of one half in terms of `log (2 n k / θ)`, and the error budget. -/
theorem half_params {k n q ℓ M : ℕ} {θ z δ : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hq : 2 ≤ q) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hz : z = θ ^ 2 / (64 * n * (k : ℝ) ^ 2)) (hδ : δ = θ ^ 2 / (32 * n))
    (hℓ : ℓ = ⌈Real.log (192 * n * (k : ℝ) ^ 2 / θ ^ 2) / Real.log 2⌉₊) (hM : (M : ℝ) + 2 ≤ n) :
    0 < z ∧ z ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ 7 * Real.log (2 * n * k / θ) ∧
      Real.log (n / z) ≤ 4 * Real.log (2 * n * k / θ) ∧ Real.log (1 / δ) ≤ 4 * Real.log (2 * n * k / θ) ∧
      2 * k ^ 2 ≤ q ^ ℓ ∧
      (M + 1 : ℕ) * δ + (((M : ℝ) + 2) * (2 * (k : ℝ) ^ 2 * (z + 3 / (q : ℝ) ^ (2 * ℓ))) +
        (Real.exp (2 * ((M : ℝ) + 1) * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ) - 1)) ≤ θ ^ 2 / 8 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hθsq : θ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hθ.le hθ2 2
    linarith
  have hθsq0 : 0 < θ ^ 2 := by positivity
  have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hk' 2
    linarith
  obtain ⟨hΛ1, -, -, -⟩ := mw_logs hk hn hθ hθ2
  set Y : ℝ := 2 * n * k / θ with hY
  have hY16 : 16 ≤ Y := by
    rw [hY, le_div_iff₀ hθ]
    nlinarith
  have hY0 : 0 < Y := by linarith
  have hY2 : Y ^ 2 = 4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 / θ ^ 2 := by rw [hY]; ring
  have hlog4 : ∀ x : ℝ, 0 < x → x ≤ Y ^ 4 → Real.log x ≤ 4 * Real.log Y := fun x hx h => by
    have h' := Real.log_le_log hx h
    rwa [Real.log_pow, Nat.cast_ofNat] at h'
  have hY24 : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
  have hY256 : 256 ≤ Y ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hY16 2
    linarith
  set T : ℝ := 192 * n * (k : ℝ) ^ 2 / θ ^ 2 with hT
  have hT0 : 0 < T := by positivity
  have hTk : 2 * (k : ℝ) ^ 2 ≤ T := by
    rw [hT, le_div_iff₀ hθsq0]
    have : 2 * (k : ℝ) ^ 2 * θ ^ 2 ≤ 1 * (k : ℝ) ^ 2 := by
      nlinarith only [hθsq, hk2]
    have : (1 : ℝ) * (k : ℝ) ^ 2 ≤ 192 * n * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hT1 : 1 < T := by linarith
  have hTY : T ≤ Y ^ 4 := by
    have h1 : T ≤ 24 * Y ^ 2 := by
      have e : 24 * Y ^ 2 = 96 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 / θ ^ 2 := by rw [hY2]; ring
      rw [e, hT]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hθsq0.le
      nlinarith only [hn']
    rw [hY24]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogT0 : 0 < Real.log T := Real.log_pos hT1
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ]
    exact Nat.ceil_pos.2 (div_pos hlogT0 hlog2)
  have hℓup : (ℓ : ℝ) ≤ 7 * Real.log Y := by
    have h1 : (ℓ : ℝ) ≤ Real.log T / Real.log 2 + 1 := by
      rw [hℓ]
      exact (Nat.ceil_lt_add_one (div_pos hlogT0 hlog2).le).le
    have h2 : Real.log T / Real.log 2 ≤ 6 * Real.log Y := by
      rw [div_le_iff₀ hlog2]
      have h3 := hlog4 T hT0 hTY
      have h4 : 0.69 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 6 * Real.log Y by linarith)
      linarith
    linarith
  have hqℓ : T ≤ (q : ℝ) ^ ℓ := by
    have h1 : Real.log T ≤ ℓ * Real.log 2 := by
      rw [← div_le_iff₀ hlog2, hℓ]
      exact Nat.le_ceil _
    have h2 : T ≤ (2 : ℝ) ^ ℓ := by
      have h := Real.exp_le_exp.2 h1
      rwa [Real.exp_log hT0, Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
    exact h2.trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) ℓ)
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one (by positivity)]
    have : (1 : ℝ) * 1 ≤ (n : ℝ) * (k : ℝ) ^ 2 := mul_le_mul (by linarith) (by linarith) (by norm_num) hn0.le
    linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hnz : Real.log (n / z) ≤ 4 * Real.log Y := by
    refine hlog4 _ (div_pos hn0 hz0) ?_
    have e : (n : ℝ) / z = 16 * Y ^ 2 := by
      rw [hY2, hz]; field_simp; ring
    rw [e, hY24]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hδlog : Real.log (1 / δ) ≤ 4 * Real.log Y := by
    refine hlog4 _ (div_pos one_pos hδ0) ?_
    have h1 : 1 / δ ≤ 8 * Y ^ 2 := by
      have e : 8 * Y ^ 2 = 32 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 / θ ^ 2 := by rw [hY2]; ring
      have e' : 1 / δ = 32 * n / θ ^ 2 := by rw [hδ, one_div_div]
      rw [e, e']
      refine div_le_div_of_nonneg_right ?_ hθsq0.le
      have : (n : ℝ) * 1 ≤ (n : ℝ) ^ 2 * (k : ℝ) ^ 2 :=
        mul_le_mul (le_self_pow₀ (by linarith) two_ne_zero) (by linarith) (by norm_num) (by positivity)
      linarith
    rw [hY24]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2k : 2 * k ^ 2 ≤ q ^ ℓ := by exact_mod_cast hTk.trans hqℓ
  refine ⟨hz0, hz1, hδ0, hδ1, hℓ1, hℓup, hnz, hδlog, h2k, ?_⟩
  set Q : ℝ := (q : ℝ) ^ ℓ with hQ
  have hQ0 : 0 < Q := lt_of_lt_of_le hT0 hqℓ
  have hQ2 : (q : ℝ) ^ (2 * ℓ) = Q ^ 2 := by rw [hQ, mul_comm, pow_mul]
  have hnkQ : (n : ℝ) * (k : ℝ) ^ 2 / Q ≤ θ ^ 2 / 192 := by
    rw [div_le_iff₀ hQ0]
    have h := mul_le_mul_of_nonneg_left hqℓ (show 0 ≤ θ ^ 2 / 192 by positivity)
    have e : θ ^ 2 / 192 * T = n * (k : ℝ) ^ 2 := by rw [hT]; field_simp
    linarith
  have h1 : ((M + 1 : ℕ) : ℝ) * δ ≤ θ ^ 2 / 32 := by
    have e : (n : ℝ) * δ = θ ^ 2 / 32 := by rw [hδ]; field_simp
    rw [← e]
    refine mul_le_mul_of_nonneg_right ?_ hδ0.le
    push_cast
    linarith
  have h2 : ((M : ℝ) + 2) * (2 * (k : ℝ) ^ 2 * z) ≤ θ ^ 2 / 32 := by
    have e : (n : ℝ) * (2 * (k : ℝ) ^ 2 * z) = θ ^ 2 / 32 := by rw [hz]; field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  have h3 : ((M : ℝ) + 2) * (2 * (k : ℝ) ^ 2 * (3 / (q : ℝ) ^ (2 * ℓ))) ≤ θ ^ 2 / 32 := by
    rw [hQ2]
    have h4 : (1 : ℝ) / Q ^ 2 ≤ 1 / Q :=
      one_div_le_one_div_of_le hQ0 (le_self_pow₀ (hT1.le.trans hqℓ) two_ne_zero)
    have h5 : ((M : ℝ) + 2) * (2 * (k : ℝ) ^ 2 * (3 / Q ^ 2)) ≤ (n : ℝ) * (2 * (k : ℝ) ^ 2 * (3 / Q)) := by
      refine mul_le_mul hM (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) hn0.le
      rw [div_eq_mul_one_div 3, div_eq_mul_one_div 3 Q]
      exact mul_le_mul_of_nonneg_left h4 (by norm_num)
    have e : (n : ℝ) * (2 * (k : ℝ) ^ 2 * (3 / Q)) = 6 * ((n : ℝ) * (k : ℝ) ^ 2 / Q) := by ring
    linarith
  have h6 : Real.exp (2 * ((M : ℝ) + 1) * (k : ℝ) ^ 2 / Q) - 1 ≤ θ ^ 2 / 32 := by
    set ν := 2 * ((M : ℝ) + 1) * (k : ℝ) ^ 2 / Q with hν
    have hν0 : 0 ≤ ν := by positivity
    have hνb : ν ≤ θ ^ 2 / 96 := by
      have h : ν ≤ 2 * (n : ℝ) * (k : ℝ) ^ 2 / Q := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hQ0.le
        linarith
      have e : 2 * (n : ℝ) * (k : ℝ) ^ 2 / Q = 2 * ((n : ℝ) * (k : ℝ) ^ 2 / Q) := by ring
      linarith
    have hν1 : |ν| ≤ 1 := by
      rw [abs_of_nonneg hν0]
      linarith
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_le hν1)
    rw [abs_of_nonneg hν0] at h
    linarith
  have e : ((M : ℝ) + 2) * (2 * (k : ℝ) ^ 2 * (z + 3 / (q : ℝ) ^ (2 * ℓ))) =
      ((M : ℝ) + 2) * (2 * (k : ℝ) ^ 2 * z) + ((M : ℝ) + 2) * (2 * (k : ℝ) ^ 2 * (3 / (q : ℝ) ^ (2 * ℓ))) := by
    ring
  linarith

/-! ## One half -/

theorem flatten_flatten_replicate {β : Type*} (L : List (List β)) (N : ℕ) :
    (List.replicate N L).flatten.flatten = (List.replicate N L.flatten).flatten := by
  have h := flatMap_flatten_replicate L (fun x => x) N
  simpa only [List.flatMap_id'] using h

theorem length_flatten_replicate' {β : Type*} (L : List β) (N : ℕ) :
    (List.replicate N L).flatten.length = N * L.length := by
  simp

/-- **One half of the designed schedule**: layers of disjoint gates on edges of `G`, at most
`C (diam G + k log (2 n k / θ))` of them, with forward parallel error at most `θ` through order `k`. -/
theorem exists_half (q Δ : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ k → 2 ≤ n → PathGapGe q k γ → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 →
        ∃ layers : List (List (Edge n)), (∀ M ∈ layers, M.Pairwise GateDisjoint) ∧
          (∀ e ∈ layers.flatten, G.Adj e.1.1 e.1.2) ∧
          (layers.length : ℝ) ≤ C * ((G.diam : ℝ) + (k : ℝ) * Real.log (2 * n * k / θ)) ∧
          AFwdLe (lawAvg (q := q) layers.flatten.get) k θ := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨Cs, hCs, Hs⟩ := twoDesignChosen q Δ hq
  obtain ⟨Cb, hCb, Hb⟩ := exists_blockSchedule q Δ γ hq hγ
  set D := max Δ 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hg : 1 ≤ 2 * D := by omega
  obtain ⟨hCsm, Hsm⟩ := middleWinAt_small_sweeps q (2 * D) γ hq hg hγ
  generalize smallSweepsC q (2 * D) γ = Csm at hCsm Hsm
  set Cm : ℝ := 2 / Real.log (1 + γ ^ 2 / (2 * ((2 * D : ℕ) : ℝ) ^ 2)) + 1 with hCm
  have hCm0 : 0 ≤ Cm := by
    have : (0 : ℝ) < ((2 * D : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * D by omega)
    have : 0 < Real.log (1 + γ ^ 2 / (2 * ((2 * D : ℕ) : ℝ) ^ 2)) :=
      Real.log_pos (lt_add_of_pos_right _ (by positivity))
    rw [hCm]; positivity
  set χ : ℝ := ((2 * D + 1 : ℕ) : ℝ) with hχ
  have hχ0 : 0 ≤ χ := Nat.cast_nonneg _
  set C : ℝ := 4 * Cs + 11 * Cb + χ * (Cm + 15 * Csm + 1) with hC
  have hχm : 0 ≤ χ * (Cm + 15 * Csm + 1) := mul_nonneg hχ0 (by linarith)
  refine ⟨C, by rw [hC]; linarith, fun k n G _ hk hn hgap hconn hΔ θ hθ hθ2 => ?_⟩
  classical
  have hΔD : ∀ v, G.degree v ≤ D := fun v => (hΔ v).trans (le_max_left _ _)
  obtain ⟨ecol, hecol⟩ := exists_edgeColouring G D hΔD
  set sw := colourLayers G ecol with hsw
  set T := sw.flatten with hT
  have hTs : GraphSweep G (2 * D) T := graphSweep_colourLayers G ecol hconn hΔD
  have hswlen : sw.length = 2 * D + 1 := length_colourLayers G ecol
  have hswpw : ∀ M ∈ sw, M.Pairwise GateDisjoint := pairwise_colourLayers G ecol hecol
  have hTadj : ∀ e ∈ T, G.Adj e.1.1 e.1.2 := fun e he => adj_of_mem_colourLayers G ecol he
  set Λ := Real.log (2 * n * k / θ) with hΛ
  obtain ⟨hΛ1, -, -, -⟩ := mw_logs hk hn hθ hθ2
  rw [← hΛ] at hΛ1
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkΛ : Λ ≤ k * Λ := le_mul_of_one_le_left (by linarith) (by linarith)
  set z : ℝ := θ ^ 2 / (64 * n * (k : ℝ) ^ 2) with hz
  set δ : ℝ := θ ^ 2 / (32 * n) with hδ
  set ℓ := ⌈Real.log (192 * n * (k : ℝ) ^ 2 / θ ^ 2) / Real.log 2⌉₊ with hℓ
  obtain ⟨hz0, hz1, hδ0, hδ1, hℓ1, hℓup, hnz, hδlog, h2k, -⟩ :=
    half_params (M := 0) hk hn hq hθ hθ2 hz hδ hℓ (by exact_mod_cast hn)
  rw [← hΛ] at hℓup hnz hδlog
  -- the seed
  obtain ⟨L, R0, S0, ⟨lay0, hlen0, hpw0, hfl0⟩, hR0, hadj0, hs0⟩ := Hs n G hn hconn hΔ z hz0 hz1
  have hm0 : MErrLe (q := q) S0 z := mErrLe_of_sErrLe_two ((ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S0 2 z).1 hs0)
  have hlen0' : (lay0.length : ℝ) ≤ Cs * ((G.diam : ℝ) + 4 * Λ) := by
    rw [hlen0]
    exact hR0.trans (mul_le_mul_of_nonneg_left (by linarith) hCs.le)
  have hadj0' : ∀ e ∈ lay0.flatten, G.Adj e.1.1 e.1.2 := fun e he => by
    rw [← hfl0] at he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact hadj0 i
  have hrep : ∀ (N : ℕ), (∀ M ∈ (List.replicate N sw).flatten, M.Pairwise GateDisjoint) ∧
      (∀ e ∈ (List.replicate N T).flatten, G.Adj e.1.1 e.1.2) ∧
      (List.replicate N sw).flatten.flatten = (List.replicate N T).flatten ∧
      (((List.replicate N sw).flatten.length : ℕ) : ℝ) = N * χ := fun N => by
    refine ⟨fun M hM => ?_, fun e he => ?_, flatten_flatten_replicate sw N, ?_⟩
    · obtain ⟨l, hl, hMl⟩ := List.mem_flatten.1 hM
      rw [List.eq_of_mem_replicate hl] at hMl
      exact hswpw M hMl
    · obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
      rw [List.eq_of_mem_replicate hl] at hel
      exact hTadj e hel
    · rw [length_flatten_replicate', hswlen, hχ]
      push_cast
      ring
  have hdiam : (0 : ℝ) ≤ (G.diam : ℝ) := Nat.cast_nonneg _
  have hdepth : ∀ x y : ℝ, x ≤ Cs * ((G.diam : ℝ) + 4 * Λ) → y ≤ (11 * Cb + χ * (Cm + 15 * Csm + 1)) * (k * Λ) →
      x + y ≤ C * ((G.diam : ℝ) + k * Λ) := fun x y hx hy => by
    have h1 : Cs * ((G.diam : ℝ) + 4 * Λ) ≤ Cs * (G.diam : ℝ) + 4 * Cs * (k * Λ) := by
      have := mul_le_mul_of_nonneg_left hkΛ (show 0 ≤ 4 * Cs by linarith)
      linarith
    have h2 : Cs * (G.diam : ℝ) ≤ C * (G.diam : ℝ) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hdiam
    have e : C * ((G.diam : ℝ) + k * Λ) = C * (G.diam : ℝ) + 4 * Cs * (k * Λ) +
        (11 * Cb + χ * (Cm + 15 * Csm + 1)) * (k * Λ) := by rw [hC]; ring
    linarith
  have hkΛ0 : 0 ≤ (k : ℝ) * Λ := by linarith
  by_cases hsmall : n < 2 * ℓ
  · -- small systems: sweeps only
    obtain ⟨N₀, hN₀, h⟩ := Hsm k n θ G hk hn hθ (by linarith) hgap
    obtain ⟨hpwN, hadjN, hflN, hlenN⟩ := hrep N₀
    set B := (List.replicate N₀ T).flatten with hB
    refine ⟨lay0 ++ (List.replicate N₀ sw).flatten, ?_, ?_, ?_, ?_⟩
    · intro M hM
      rcases List.mem_append.1 hM with h | h
      exacts [hpw0 M h, hpwN M h]
    · intro e he
      rw [List.flatten_append, hflN] at he
      rcases List.mem_append.1 he with h | h
      exacts [hadj0' e h, hadjN e h]
    · rw [List.length_append, Nat.cast_add]
      refine hdepth _ _ hlen0' ?_
      rw [hlenN]
      have hn14 : (n : ℝ) ≤ 14 * Λ := by
        have h1 : (n : ℝ) ≤ 2 * ℓ := by exact_mod_cast hsmall.le
        linarith
      have hlθ : Real.log (1 / θ) ≤ Λ := by
        refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hθ.le)
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith only [this, hk']
      have hN : (N₀ : ℝ) ≤ 15 * Csm * (k * Λ) := by
        refine hN₀.trans ?_
        have h1 : (k : ℝ) * n + Real.log (1 / θ) ≤ 15 * (k * Λ) := by
          have h2 := mul_le_mul_of_nonneg_left hn14 (show (0 : ℝ) ≤ k by linarith)
          linarith
        exact (mul_le_mul_of_nonneg_left h1 hCsm.le).trans_eq (by ring)
      have h3 := mul_le_mul_of_nonneg_right hN hχ0
      have h4 : 0 ≤ (11 * Cb + χ * (Cm + 1)) * (k * Λ) :=
        mul_nonneg (add_nonneg (by linarith) (mul_nonneg hχ0 (by linarith))) hkΛ0
      have e : (11 * Cb + χ * (Cm + 15 * Csm + 1)) * (k * Λ) =
          15 * Csm * (k * Λ) * χ + (11 * Cb + χ * (Cm + 1)) * (k * Λ) := by ring
      linarith
    · have hBt : Tiled N₀ (GraphSweep G (2 * D)) B :=
        ⟨fun _ => T, fun _ => hTs, by rw [List.ofFn_const]⟩
      have hwin : HasWindows B.get 1 (Tiled N₀ (GraphSweep G (2 * D))) := by
        rw [hasWindows_get_iff]
        exact ⟨fun _ => [], fun _ => B, fun _ => hBt, by simp⟩
      have hA := (h N₀ le_rfl z L B.length S0 B.get hm0 hwin).1
      have e : lawAvg (q := q) (cat S0 B.get) = lawAvg (lay0 ++ (List.replicate N₀ sw).flatten).flatten.get := by
        refine lawAvg_eq_of_ofFn_eq ?_
        rw [show List.ofFn (cat S0 B.get) = List.ofFn S0 ++ List.ofFn B.get from List.ofFn_fin_append _ _,
          List.ofFn_get, List.ofFn_get, hfl0, List.flatten_append, hflN]
      rwa [e] at hA
  · push Not at hsmall
    obtain ⟨M, cov, ord, W, RW, hM, ⟨BC⟩, hadjW, ⟨layW, hlenW, hpwW, hflW⟩, hRW, hWtv⟩ :=
      Hb k n G (by omega) hgap hconn hΔ ℓ δ hℓ1 hsmall hδ0 hδ1
    rw [List.ofFn_get] at hflW
    have hMn : (M : ℝ) + 2 ≤ n := by
      have : M + 2 ≤ n := hM ▸ Nat.div_le_self _ _
      exact_mod_cast this
    obtain ⟨-, -, -, -, -, -, -, -, -, hbudget⟩ := half_params (M := M) hk hn hq hθ hθ2 hz hδ hℓ hMn
    set N := mwN2 k (2 * D) γ θ with hN
    obtain ⟨hpwN, hadjN, hflN, hlenN⟩ := hrep N
    set F := (List.replicate N T).flatten with hF
    set layers := lay0 ++ (layW ++ (List.replicate N sw).flatten) with hlayers
    have hflat : layers.flatten = (List.ofFn S0 ++ W) ++ F := by
      rw [hlayers, List.flatten_append, List.flatten_append, hflN, ← hfl0, ← hflW, List.append_assoc]
    refine ⟨layers, ?_, ?_, ?_, ?_⟩
    · intro M' hM'
      rcases List.mem_append.1 hM' with h | h
      · exact hpw0 M' h
      rcases List.mem_append.1 h with h | h
      exacts [hpwW M' h, hpwN M' h]
    · intro e he
      rw [hflat, ← hfl0] at *
      rcases List.mem_append.1 he with h | h
      · rcases List.mem_append.1 h with h | h
        exacts [hadj0' e h, hadjW e h]
      · exact hadjN e h
    · rw [hlayers, List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
      refine hdepth _ _ hlen0' ?_
      have hW : (layW.length : ℝ) ≤ 11 * Cb * (k * Λ) := by
        rw [hlenW]
        refine hRW.trans ?_
        have h1 : (k : ℝ) * ℓ + Real.log (1 / δ) ≤ 11 * (k * Λ) := by
          have h2 := mul_le_mul_of_nonneg_left hℓup (show (0 : ℝ) ≤ k by linarith)
          linarith
        exact (mul_le_mul_of_nonneg_left h1 hCb.le).trans_eq (by ring)
      have hNb : (N : ℝ) ≤ Cm * (k * Λ) := by
        have h := mwN2_le (k := k) (n := n) (g := 2 * D) (γ := γ) hg hγ hk hn hθ hθ2
        rw [← hN, ← hCm, ← hΛ] at h
        exact h.trans (mul_le_mul_of_nonneg_left hkΛ hCm0)
      rw [hlenN]
      have h3 := mul_le_mul_of_nonneg_right hNb hχ0
      have h4 : 0 ≤ χ * (15 * Csm + 1) * (k * Λ) :=
        mul_nonneg (mul_nonneg hχ0 (by linarith)) hkΛ0
      have e : (11 * Cb + χ * (Cm + 15 * Csm + 1)) * (k * Λ) =
          11 * Cb * (k * Λ) + Cm * (k * Λ) * χ + χ * (15 * Csm + 1) * (k * Λ) := by ring
      linarith
    · intro p r hpr
      refine parErrLe_of_tvLe _ p r fun α _ _ ρ hρ => ?_
      rw [List.ofFn_get, hflat]
      have hharm := fun (P R : ℕ) (hPR : P + R ≤ k) (β : Type) [Fintype β] [DecidableEq β]
          (ξ : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ) (hξ : ξ ∈ Rqc.stateSet (PReg n q P R × β))
          (hh : harmProj n q P R β * ξ = ξ) =>
        effClose_mono (effClose_seed_blocks (A := fun j => cov.A (ord j)) hq (by omega) S0 hm0.1 hz0.le BC W
          hWtv h2k hPR β ξ hξ hh) hbudget
      rcases Nat.eq_zero_or_pos (p + r) with h0 | hr
      · obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := by omega
        have h := hharm 0 0 (by omega) α ρ hρ (Matrix.one_mul _)
        have h' := effClose_map (Λ := chanList 0 0 α F) (fun X hX => posSemidef_chanList _ _ _ _ hX)
          (fun X => trace_chanList _ _ _ _ _) h
        have eF : chanList 0 0 α F (haarCE 0 0 α ρ) = haarCE (n := n) (q := q) 0 0 α ρ := chanList_haarCE ..
        rw [eF, ← chanList_append] at h'
        refine tvLe_of_effClose' ?_ (effClose_mono h' (show θ ^ 2 / 8 ≤ θ by nlinarith only [hθ, hθ2]))
        rw [trace_chanList, (isCondExp_haarCE 0 0 α).trace]
      · have hcontr : HsContr n q p r (fun _ : Unit => 1) (fun _ => F) (sweepRate (2 * D) γ ^ N) := by
          refine hsContr_sweeps (q := q) (k := k) hγ hgap hr hpr hg hn (hasWindowsL_of_tiled (tiled_iff.2
            ⟨List.replicate N T, List.length_replicate, fun T' hT' => ?_, hF⟩))
          rw [List.eq_of_mem_replicate hT']
          exact hTs.1.1
        exact tvLe_of_harm_effClose hq1 hpr (List.ofFn S0 ++ W) F hθ.le (by positivity) le_rfl
          (pow_nonneg (sweepRate_nonneg _ _) _) (sweepRate_pow_mul_le hg hγ (by omega) hθ le_rfl) hcontr
          (fun P R hPR β _ _ ξ hξ hh => hharm P R hPR β ξ hξ hh) ρ hρ

end Chosen

end StrongKDesign

end
