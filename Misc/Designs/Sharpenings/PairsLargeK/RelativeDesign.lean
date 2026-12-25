import Designs.KCopies.Step8PairsBack.Definitions
import Designs.Strong.Relative.MatchingDesign
import Misc.Designs.Sharpenings.PairsLargeK.PathBlock
import Misc.Designs.Sharpenings.PairsLargeK.SandwichEntropy

/-!
# Relative entropy to the Haar twirl from a strong relative-error design

Let `X` be a random schedule whose circuit is a strong `k`-design with relative error `ε ≤ 1/100`. For every state `ρ` on
`p + p' ≤ k` copies and any reference, `D(ρ‖E ρ)` is at most `8/5` times the mean over the schedule of the sum of
`D(ρ‖E_e ρ)` over its gates. Any strong relative-error design is therefore also an entropy estimate, with a constant equal
to its number of gates.

`staticLe_layers` (`PathBlock.lean`) uses the Hilbert–Schmidt norm of brickwork directly and has a smaller constant than
this route for paths, so `randomPairsLargeK` does not depend on this file.

## Main results

* `chanList_conj_reference`, `haarCE_conj_reference`: the channels commute with operators on the reference;
* `mixChan_sandwich_of_strongRelLe`: strong relative error bounds the averaged channel on every reference;
* **`Drel_haarCE_le_of_strongRelativeDesign`**: the entropy estimate;
* **`Drel_haarCE_le_matchings`**: the instance of independent random matchings, by `matchingRelDesign_all`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} (p p' : ℕ) {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-! ## Operators on the reference -/

/-- Conjugation by the operator `1 ⊗ M` on the reference. -/
def refConj (M : Matrix α β ℂ) : Matrix (PReg n q p p' × β) (PReg n q p p' × β) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ where
  toFun X := ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ M) * X *
    ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ M)ᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem refConj_conj (M : Matrix α β ℂ) (R : Matrix (PReg n q p p') (PReg n q p p') ℂ)
    (X : Matrix (PReg n q p p' × β) (PReg n q p p' × β) ℂ) :
    refConj p p' M ((R ⊗ₖ (1 : Matrix β β ℂ)) * X * (R ⊗ₖ (1 : Matrix β β ℂ))ᴴ) =
      (R ⊗ₖ (1 : Matrix α α ℂ)) * refConj p p' M X * (R ⊗ₖ (1 : Matrix α α ℂ))ᴴ := by
  have h : ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ M) * (R ⊗ₖ (1 : Matrix β β ℂ)) =
      (R ⊗ₖ (1 : Matrix α α ℂ)) * ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ M) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  show _ * (_ * X * _) * _ = _ * (_ * X * _) * _
  calc ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ M) *
        ((R ⊗ₖ (1 : Matrix β β ℂ)) * X * (R ⊗ₖ (1 : Matrix β β ℂ))ᴴ) *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ M)ᴴ
      = (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ M) * (R ⊗ₖ (1 : Matrix β β ℂ))) * X *
          (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ M) * (R ⊗ₖ (1 : Matrix β β ℂ)))ᴴ := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h, conjTranspose_mul]
        simp only [Matrix.mul_assoc]

theorem haarCE_conj_reference (M : Matrix α β ℂ) (X : Matrix (PReg n q p p' × β) (PReg n q p p' × β) ℂ) :
    refConj p p' M (haarCE p p' β X) = haarCE p p' α (refConj p p' M X) :=
  Rqc.map_groupTwirl _ (refConj p p' M) (fun U Y => refConj_conj p p' M _ Y) X

theorem chanList_conj_reference (M : Matrix α β ℂ) (l : List (Edge n))
    (X : Matrix (PReg n q p p' × β) (PReg n q p p' × β) ℂ) :
    refConj p p' M (chanList p p' β l X) = chanList p p' α l (refConj p p' M X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    rw [chanList_cons, chanList_cons, ih]
    exact congrArg _ (Rqc.map_groupTwirl _ (refConj p p' M) (fun u Y => refConj_conj p p' M _ Y) X)

/-- Every positive matrix is a sum of images of the entangled state under operators on the reference. -/
theorem exists_sum_refConj_bellOmega {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hY : Y.PosSemidef) :
    ∃ (r : ℕ) (M : Fin r → Matrix α (PReg n q p p') ℂ),
      Y = ∑ i, refConj p p' (M i) (bellOmega (PReg n q p p')) := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hY
  refine ⟨r, fun i => Matrix.of fun a s => v i (s, a), ?_⟩
  rw [hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Matrix.of fun a s => v i (s, a)) *ᵥ
      bellVec (PReg n q p p') = v i := by
    ext ⟨s, a⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, bellVec, Matrix.one_apply,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    simp
  show _ = _ * bellOmega (PReg n q p p') * _
  rw [bellOmega, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, h]

/-! ## Strong relative error on every reference -/

theorem secChoi_randLaw_eq_mixChan (X : RandomSchedule n) :
    secChoi p p' (cAvg (randLaw q X)) =
      mixChan p p' (PReg n q p p') X.prob X.sched (bellOmega (PReg n q p p')) := by
  rw [secChoi_randLaw]
  ext s s'
  rw [mixChan, LinearMap.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [LinearMap.smul_apply, Matrix.smul_apply, ← secChoi_circuitAvgC]
  rfl

/-- **Strong relative error bounds the averaged channel on every reference**: `(1 − ε) E Y ≤ Φ Y ≤ (1 + ε) E Y` for
`Y ≥ 0`. -/
theorem mixChan_sandwich_of_strongRelLe {X : RandomSchedule n} {k : ℕ} {ε : ℝ} (h : StrongRelLe (randLaw q X) k ε)
    (hpk : p + p' ≤ k) {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hY : Y.PosSemidef) :
    (mixChan p p' α X.prob X.sched Y - (1 - ε) • haarCE p p' α Y).PosSemidef ∧
      ((1 + ε) • haarCE p p' α Y - mixChan p p' α X.prob X.sched Y).PosSemidef := by
  obtain ⟨h1, h2⟩ := h p p' hpk
  unfold SecRelLower at h1
  unfold SecRelUpper at h2
  have eH : secChoi p p' (cAvg (haarLaw : Avg n q)) = haarCE p p' (PReg n q p p') (bellOmega (PReg n q p p')) :=
    (secChoi_haarLaw p p').trans (secChoi_haarAvgC n q p p')
  rw [eH, secChoi_randLaw_eq_mixChan] at h1 h2
  obtain ⟨r, M, rfl⟩ := exists_sum_refConj_bellOmega p p' hY
  have hmix : ∀ i, mixChan p p' α X.prob X.sched (refConj p p' (M i) (bellOmega (PReg n q p p'))) =
      refConj p p' (M i) (mixChan p p' (PReg n q p p') X.prob X.sched (bellOmega (PReg n q p p'))) := fun i => by
    simp only [mixChan, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, chanList_conj_reference]
  have hpos : ∀ i Z, Z.PosSemidef → (refConj (n := n) (q := q) p p' (M i) Z).PosSemidef := fun i Z hZ =>
    hZ.mul_mul_conjTranspose_same _
  simp only [map_sum, hmix, ← haarCE_conj_reference, Rqc.real_smul_eq, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← map_smul, ← map_sub]
  exact ⟨posSemidef_sum _ fun i _ => hpos i _ h1, posSemidef_sum _ fun i _ => hpos i _ h2⟩

/-! ## The entropy estimate -/

/-- **Relative entropy to the Haar twirl from a strong relative-error design.** If the circuit of the random schedule `X`
is a strong `k`-design with relative error `ε ≤ 1/100`, then `D(ρ‖E ρ) ≤ (8/5) 𝔼_X Σ_{e ∈ X} D(ρ‖E_e ρ)` for every
`p + p' ≤ k`, every reference and every density matrix `ρ ≻ 0`. -/
theorem Drel_haarCE_le_of_strongRelativeDesign (hq : 1 ≤ q) {X : RandomSchedule n} {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (h : ApproxDesign.IsStrongRelativeDesign (ApproxDesign.scheduleLaw q X) k ε)
    (hpk : p + p' ≤ k) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      8 / 5 * X.mean fun l => (l.map fun e => Rqc.Drel ρ (gateCE p p' α e ρ)).sum := by
  have hS := (isStrongRelativeDesign_scheduleLaw_iff hq X k ε).1 h
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hsum1 : ∑ ω, (X.prob ω : ℂ) = 1 := by exact_mod_cast X.sum_prob
  have hap : ∀ Y, mixChan p p' α X.prob X.sched Y = ∑ ω, X.prob ω • chanList p p' α (X.sched ω) Y := fun Y => by
    simp only [mixChan, LinearMap.sum_apply, LinearMap.smul_apply, Rqc.real_smul_eq]
  have h1 := Drel_condExp_le_of_sandwich (Φ := mixChan p p' α X.prob X.sched) hE (fun Y => by
      simp only [mixChan, LinearMap.sum_apply, LinearMap.smul_apply, trace_sum, trace_smul, trace_chanList]
      rw [← Finset.sum_smul, hsum1, one_smul]) (fun Y => by
      simp only [mixChan, LinearMap.sum_apply, LinearMap.smul_apply, chanList_haarCE]
      rw [← Finset.sum_smul, hsum1, one_smul]) hε (by linarith)
    (fun Y hY => (mixChan_sandwich_of_strongRelLe p p' hS hpk hY).1) hρ
    (mixChan_sandwich_of_strongRelLe p p' hS hpk hρ.posSemidef).2 (s := 1 / 4) (by norm_num)
  have hD : 0 ≤ Rqc.Drel ρ (haarCE p p' α ρ) :=
    Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)
  -- convexity and the chain inequality
  have h2 : Rqc.Drel ρ (mixChan p p' α X.prob X.sched ρ) ≤
      X.mean fun l => (l.map fun e => Rqc.Drel ρ (gateCE p p' α e ρ)).sum := by
    have h3 := Rqc.Drel_sum_smul_le Finset.univ X.prob (fun _ => ρ) (fun ω => chanList p p' α (X.sched ω) ρ)
      (fun ω _ => X.prob_nonneg ω) X.sum_prob (fun _ _ => hρ) (fun ω _ => posDef_chanList p p' α _ hρ)
    rw [← Finset.sum_smul, X.sum_prob, one_smul, ← hap] at h3
    refine h3.trans (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (X.prob_nonneg ω))
    have h4 := Drel_chanList_le p p' α (X.sched ω) hρ hρ
    rwa [Rqc.Drel_self, add_zero] at h4
  set D := Rqc.Drel ρ (haarCE p p' α ρ)
  set S := X.mean fun l => (l.map fun e => Rqc.Drel ρ (gateCE p p' α e ρ)).sum
  have h5 : 4 * ε * (1 + ε) * (1 + 1 / (1 / 4)) ≤ 101 / 500 := by
    have := mul_le_mul hε1 (show 1 + ε ≤ 101 / 100 by linarith) (by linarith) (by norm_num)
    linarith
  have h6 := mul_le_mul_of_nonneg_right (show 399 / 500 ≤ 1 - 4 * ε * (1 + ε) * (1 + 1 / (1 / 4)) by linarith) hD
  have h7 : 0 ≤ Rqc.Drel ρ (mixChan p p' α X.prob X.sched ρ) := by
    have hpos : 0 < (1 + 1 / 4) * (1 + ε) := by linarith
    refine nonneg_of_mul_nonneg_right ?_ hpos
    exact le_trans (by linarith) h1
  have h8 := mul_le_mul_of_nonneg_right (show (1 + 1 / 4) * (1 + ε) ≤ 101 / 80 by linarith) h7
  linarith

/-- **Independent random matchings.** `T ≥ (2nk log q + log 100) / log (2 (q² + 1)/(q + 1)²)` layers of independent uniform
maximum matchings give `D(ρ‖E ρ) ≤ (8/5) 𝔼 Σ_e D(ρ‖E_e ρ)`, with the sum over the at most `T n/2` gates of the circuit. -/
theorem Drel_haarCE_le_matchings {k T : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hpk : p + p' ≤ k)
    (hT : (2 * n * k * Real.log q + Real.log 100) / Real.log (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2) ≤ T)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      8 / 5 * (matchingSchedule n T).mean fun l => (l.map fun e => Rqc.Drel ρ (gateCE p p' α e ρ)).sum :=
  Drel_haarCE_le_of_strongRelativeDesign p p' (by omega) (by norm_num) le_rfl
    (matchingRelDesign_all q k n (1 / 100) hq hn (by norm_num) T (by rwa [one_div_one_div])) hpk hρ htr

end StrongKDesign

end
