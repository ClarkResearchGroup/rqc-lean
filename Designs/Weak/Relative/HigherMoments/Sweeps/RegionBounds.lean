import RqcLean.Haar.Weingarten.GluingRegion
import Designs.KCopies.HilbertSchmidt.BlockSweeps
import RqcLean.Channel.HSToTotalVariation
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.Weak.Relative.HigherMoments.Sweeps.Projections
import Designs.KCopies.Step2GatesToRegion.PathBlockRegister
import RqcLean.Matrix.Positive.Factorization

/-!
# Comparison of twirls of arbitrary regions

`E_S` is the twirl `regionCE k 0 α S` of the region `S` on `k` copies, and `b` is a number of sites with `24 k² ≤ q ^ b`.

## Main results

* `id_cpLe`: `1 ≤ q ^ (2 m k) E_W` in the completely positive order for a region `W` with at most `m` sites.
* `regionCE_comp_cpLe_union`: `E_S ∘ E_T ≤ 4 q ^ (4 b k) E_{S ∪ T}` for all regions `S` and `T`, also disjoint ones.
* `hsNorm_region_le`: `‖E_B X‖ ≤ glueG q k b ‖E_{B ∪ P ∪ A} X‖` for a positive semidefinite matrix `X`, if `A` has at most
  `2 b` sites and `P` has at most `2 b` sites or `X` is invariant under `E_P`.
* `hsN_univ_le`: `‖E_univ X‖² ≤ 2 k! (tr X)² / D` for a positive semidefinite `D × D` matrix `X`.

The first two bounds are the comparison of regions in the relative-error argument for a constant number of sites, with an
overlap of `b` sites. The last bound uses the approximate twirl `D⁻¹ ∑_σ tr (P_σ† X) P_σ`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

/-! ## Positive maps and the Hilbert–Schmidt norm -/

section Norm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem hsN_smul_real (c : ℝ) (X : Matrix ι ι ℂ) : hsN ((c : ℂ) • X) = c ^ 2 * hsN X := by
  rw [hsN_eq_sum, hsN_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

omit [DecidableEq ι] in
theorem hsNorm_smul_real {c : ℝ} (hc : 0 ≤ c) (X : Matrix ι ι ℂ) : hsNorm ((c : ℂ) • X) = c * hsNorm X := by
  rw [hsNorm, hsN_smul_real, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, hsNorm]

/-- `Φ ≤ c Ψ` in the completely positive order gives `‖Φ X‖ ≤ c ‖Ψ X‖` for positive semidefinite `X`. -/
theorem hsNorm_le_of_cpLe {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : Rqc.IsCP Φ) {c : ℝ} (hc : 0 ≤ c)
    (h : Rqc.CPLe Φ ((c : ℂ) • Ψ)) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : hsNorm (Φ X) ≤ c * hsNorm (Ψ X) := by
  have h1 : (Φ X).PosSemidef := hΦ.posSemidef_apply hX
  have h2 : ((c : ℂ) • Ψ X - Φ X).PosSemidef := Rqc.IsCP.posSemidef_apply h hX
  have h3 : ((c : ℂ) • Ψ X).PosSemidef := by
    have := h2.add h1
    rwa [sub_add_cancel] at this
  rw [← hsNorm_smul_real hc]
  exact hsNorm_le_of_hsN_le (hsN_le_of_sub h1 h3 h2)

omit [Fintype ι] [DecidableEq ι] in
theorem cpLe_smul_mono {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΨ : Rqc.IsCP Ψ) {c c' : ℝ}
    (h : Rqc.CPLe Φ ((c : ℂ) • Ψ)) (hc : c ≤ c') : Rqc.CPLe Φ ((c' : ℂ) • Ψ) := by
  refine h.trans ?_
  have e : (c' : ℂ) • Ψ - (c : ℂ) • Ψ = ((c' - c : ℝ) : ℂ) • Ψ := LinearMap.ext fun X => by
    simp [_root_.sub_smul]
  rw [Rqc.CPLe, e]
  exact hΨ.smul (Complex.zero_le_real.2 (sub_nonneg.2 hc))

/-- Enlarging a region, for an abstract family of completely positive maps. -/
theorem enlarge_le {V : Type*} [DecidableEq V] {F : Finset V → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hF : ∀ S, Rqc.IsCP (F S)) {c : ℝ} (hc1 : 1 ≤ c) {b : ℕ}
    (hid : ∀ W : Finset V, W.card ≤ 2 * b → Rqc.CPLe LinearMap.id ((c : ℂ) • F W))
    (hcomp : ∀ S T, Rqc.CPLe (F S ∘ₗ F T) ((c : ℂ) • F (S ∪ T))) (B P A : Finset V) (hA : A.card ≤ 2 * b)
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (hP : P.card ≤ 2 * b ∨ F P X = X) :
    hsNorm (F B X) ≤ c ^ 4 * hsNorm (F (B ∪ P ∪ A) X) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hcc : (0 : ℂ) ≤ (c : ℂ) := Complex.zero_le_real.2 hc0
  -- `‖E_S X‖ ≤ c² ‖E_{S ∪ W} X‖` for small `W`
  have small : ∀ S W : Finset V, W.card ≤ 2 * b → hsNorm (F S X) ≤ c ^ 2 * hsNorm (F (S ∪ W) X) := fun S W hW => by
    have h1 := Rqc.CPLe.comp_left (hF S) (hid W hW)
    have h2 := (hcomp S W).smul hcc
    rw [LinearMap.comp_id, LinearMap.comp_smul] at h1
    have h3 := h1.trans h2
    rw [smul_smul, ← Complex.ofReal_mul, ← sq] at h3
    exact hsNorm_le_of_cpLe (hF S) (sq_nonneg c) h3 hX
  have h1 : hsNorm (F B X) ≤ c ^ 2 * hsNorm (F (B ∪ P) X) := by
    rcases hP with hP | hP
    · exact small B P hP
    · have h2 := hsNorm_le_of_cpLe ((hF B).comp (hF P)) hc0 (hcomp B P) hX
      rw [LinearMap.comp_apply, hP] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (hsNorm_nonneg _))
      nlinarith
  refine h1.trans ((mul_le_mul_of_nonneg_left (small (B ∪ P) A hA) (sq_nonneg c)).trans (le_of_eq ?_))
  ring

theorem norm_sum_perm_le {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (f : ι ≃ ι) : ‖∑ i, X i (f i)‖ ≤ X.trace.re := by
  obtain ⟨B, rfl⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hX
  have hd : ∀ i, ((Bᴴ * B) i i).re = ∑ l, ‖B l i‖ ^ 2 := fun i => by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.sq_norm, Complex.normSq_apply]
    simp
  have he : ∀ i j, ‖(Bᴴ * B) i j‖ ≤ (((Bᴴ * B) i i).re + ((Bᴴ * B) j j).re) / 2 := fun i j => by
    rw [hd, hd, ← Finset.sum_add_distrib, Finset.sum_div, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [Matrix.conjTranspose_apply, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖B l i‖ - ‖B l j‖)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => he i (f i)).trans (le_of_eq ?_))
  rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp f fun i => ((Bᴴ * B) i i).re, Matrix.trace,
    Complex.re_sum]
  simp only [Matrix.diag]
  ring

end Norm

/-! ## Two regions -/

section Region

variable {N q k : ℕ} (α : Type*) [Fintype α] [DecidableEq α]

/-- The identity is at most `q ^ (2 m k)` times the twirl of a region with at most `m` sites. -/
theorem id_cpLe (hq : 1 ≤ q) {W : Finset (Fin N)} {m : ℕ} (hW : W.card ≤ m) :
    Rqc.CPLe LinearMap.id ((((q : ℝ) ^ (2 * m * k) : ℝ) : ℂ) • regionCE (q := q) k 0 α W) := by
  obtain ⟨σ, hσ⟩ := exists_numbering W
  have hdim : Rqc.twirlDim (blockRep (q := q) σ k 0 α) ≤ q ^ (2 * m * k) := by
    refine (twirlDim_blockRep_le σ k 0 α).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right hq ?_
    calc W.card * (k + 0) * 2 ≤ m * k * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hW le_rfl)
      _ = 2 * m * k := by ring
  have h := Rqc.cpLe_groupTwirl_of_le (haar (Reg W.card q)) (blockRep (q := q) σ k 0 α) hdim
  have hC : (0 : ℝ) < (q : ℝ) ^ (2 * m * k) := pow_pos (by exact_mod_cast hq) _
  have hC' : (((q : ℝ) ^ (2 * m * k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.ne'
  have h' := h.smul (Complex.zero_le_real.2 hC.le)
  have hcast : ((q ^ (2 * m * k) : ℕ) : ℂ) = (((q : ℝ) ^ (2 * m * k) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, smul_smul, mul_inv_cancel₀ hC', one_smul] at h'
  rw [regionCE_eq_blockTwirl σ hσ]
  exact h'

theorem isCP_regionCE (S : Finset (Fin N)) : Rqc.IsCP (regionCE (q := q) k 0 α S) := Rqc.isCP_groupTwirl _ _

/-- A larger region absorbs a smaller one from the left. -/
theorem regionCE_absorb (hq : 1 ≤ q) {S T : Finset (Fin N)} (h : T ⊆ S)
    (X : Matrix (PReg N q k 0 × α) (PReg N q k 0 × α) ℂ) :
    regionCE (q := q) k 0 α S (regionCE k 0 α T X) = regionCE k 0 α S X := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  rw [(isCondExp_regionCE k 0 α S).trace_mul, (isCondExp_regionCE k 0 α T).trace_mul,
    regionCE_regionCE_of_subset k 0 α hq h, ← (isCondExp_regionCE k 0 α S).trace_mul]

/-- Two regions that contain each other or overlap in `b` sites. -/
theorem glue_two (hq : 1 ≤ q) {b : ℕ} (hb : 24 * k ^ 2 ≤ q ^ b) {S T : Finset (Fin N)}
    (h : S ⊆ T ∨ T ⊆ S ∨ b ≤ (S ∩ T).card) :
    Rqc.CPLe (regionCE (q := q) k 0 α S ∘ₗ regionCE k 0 α T) (((2 : ℝ) : ℂ) • regionCE k 0 α (S ∪ T)) := by
  rcases h with h | h | h
  · have h1 : regionCE (q := q) k 0 α S ∘ₗ regionCE k 0 α T = ((1 : ℝ) : ℂ) • regionCE k 0 α T := by
      rw [Complex.ofReal_one, one_smul]
      exact LinearMap.ext fun X => regionCE_regionCE_of_subset k 0 α hq h X
    rw [h1, Finset.union_eq_right.2 h]
    exact Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl _ _) one_le_two
  · have h1 : regionCE (q := q) k 0 α S ∘ₗ regionCE k 0 α T = ((1 : ℝ) : ℂ) • regionCE k 0 α S := by
      rw [Complex.ofReal_one, one_smul]
      exact LinearMap.ext fun X => regionCE_absorb α hq h X
    rw [h1, Finset.union_eq_left.2 h]
    exact Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl _ _) one_le_two
  · have h1 : 24 * k ^ 2 ≤ q ^ (S ∩ T).card := hb.trans (Nat.pow_le_pow_right hq h)
    have h2 := regionCE_glue_cpLe' (q := q) (α := α) (p := k) (p' := 0) hq (Or.inr rfl) S T (by
      rw [Nat.add_zero]; omega)
    refine h2.trans (Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl _ _) ?_)
    have h3 : (24 : ℝ) * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ (S ∩ T).card := by exact_mod_cast h1
    have h4 : (0 : ℝ) < (q : ℝ) ^ (S ∩ T).card := pow_pos (by exact_mod_cast hq) _
    have h5 : 4 * ((k + 0 : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ (S ∩ T).card ≤ 1 / 2 := by
      rw [div_le_iff₀ h4, Nat.add_zero]
      linarith
    have h6 : Real.exp (1 / 2) ≤ 2 := by
      rw [← Real.le_log_iff_exp_le two_pos]
      linarith [Real.log_two_gt_d9]
    exact (Real.exp_le_exp.2 h5).trans h6

theorem exists_core (b : ℕ) (S : Finset (Fin N)) : ∃ S₀ ⊆ S, S₀.card ≤ b ∧ (S₀ = S ∨ S₀.card = b) := by
  rcases le_total S.card b with h | h
  · exact ⟨S, subset_rfl, h, Or.inl rfl⟩
  · obtain ⟨S₀, h₀, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨S₀, h₀, hc.le, Or.inr hc⟩

/-- **Two arbitrary regions.** -/
theorem regionCE_comp_cpLe_union (hq : 1 ≤ q) {b : ℕ} (hb : 24 * k ^ 2 ≤ q ^ b) (S T : Finset (Fin N)) :
    Rqc.CPLe (regionCE (q := q) k 0 α S ∘ₗ regionCE k 0 α T)
      (((4 * (q : ℝ) ^ (4 * b * k) : ℝ) : ℂ) • regionCE k 0 α (S ∪ T)) := by
  obtain ⟨S₀, hS, hSc, hS'⟩ := exists_core b S
  obtain ⟨T₀, hT, hTc, hT'⟩ := exists_core b T
  set C : ℝ := (q : ℝ) ^ (2 * (2 * b) * k) with hC
  have hC0 : (0 : ℂ) ≤ (C : ℂ) := Complex.zero_le_real.2 (by positivity)
  have h20 : (0 : ℂ) ≤ ((2 : ℝ) : ℂ) := Complex.zero_le_real.2 zero_le_two
  have hW : (S₀ ∪ T₀).card ≤ 2 * b := (Finset.card_union_le _ _).trans (by omega)
  have h1 := Rqc.CPLe.comp_left (isCP_regionCE α S)
    (Rqc.CPLe.comp_right (isCP_regionCE α T) (id_cpLe (q := q) (k := k) α hq hW))
  have g1 : S ⊆ S₀ ∪ T₀ ∨ S₀ ∪ T₀ ⊆ S ∨ b ≤ (S ∩ (S₀ ∪ T₀)).card := by
    rcases hS' with h | h
    · exact Or.inl (h ▸ Finset.subset_union_left)
    · exact Or.inr (Or.inr (h ▸ Finset.card_le_card (Finset.subset_inter hS Finset.subset_union_left)))
  have hTV : T₀ ⊆ S ∪ (S₀ ∪ T₀) := Finset.subset_union_right.trans Finset.subset_union_right
  have g2 : S ∪ (S₀ ∪ T₀) ⊆ T ∨ T ⊆ S ∪ (S₀ ∪ T₀) ∨ b ≤ ((S ∪ (S₀ ∪ T₀)) ∩ T).card := by
    rcases hT' with h | h
    · refine Or.inr (Or.inl ?_)
      rw [h] at hTV ⊢
      exact hTV
    · exact Or.inr (Or.inr (h ▸ Finset.card_le_card (Finset.subset_inter hTV hT)))
  have h2 := Rqc.CPLe.comp_right (isCP_regionCE (q := q) (k := k) α T) (glue_two α hq hb g1)
  have h3 := glue_two (q := q) (k := k) α hq hb g2
  have hU : S ∪ (S₀ ∪ T₀) ∪ T = S ∪ T := by
    rw [← Finset.union_assoc, Finset.union_eq_left.2 hS, Finset.union_assoc, Finset.union_eq_right.2 hT]
  have hκ : ((4 * (q : ℝ) ^ (4 * b * k) : ℝ) : ℂ) = (C : ℂ) * (((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    refine congrArg _ ?_
    rw [hC, show 2 * (2 * b) * k = 4 * b * k by ring]
    ring
  rw [hU] at h3
  rw [LinearMap.smul_comp] at h2
  rw [LinearMap.id_comp, LinearMap.smul_comp, LinearMap.comp_smul, ← LinearMap.comp_assoc] at h1
  rw [hκ, ← smul_smul, ← smul_smul]
  exact h1.trans ((h2.trans (h3.smul h20)).smul hC0)

theorem one_le_glueC1 (hq : 1 ≤ q) (b : ℕ) : 1 ≤ 4 * (q : ℝ) ^ (4 * b * k) := by
  have : (1 : ℝ) ≤ (q : ℝ) ^ (4 * b * k) := one_le_pow₀ (by exact_mod_cast hq)
  linarith

theorem small_cpLe (hq : 1 ≤ q) (b : ℕ) (W : Finset (Fin N)) (hW : W.card ≤ 2 * b) :
    Rqc.CPLe LinearMap.id (((4 * (q : ℝ) ^ (4 * b * k) : ℝ) : ℂ) • regionCE (q := q) k 0 α W) := by
  refine cpLe_smul_mono (isCP_regionCE α W) (id_cpLe α hq hW) ?_
  have h1 : (0 : ℝ) ≤ (q : ℝ) ^ (4 * b * k) := by positivity
  have h2 : 2 * (2 * b) * k = 4 * b * k := by ring
  rw [h2]
  linarith

/-- The constant of `hsNorm_region_le`. -/
def glueG (q k b : ℕ) : ℝ := (4 * (q : ℝ) ^ (4 * b * k)) ^ 4

theorem one_le_glueG (hq : 1 ≤ q) (b : ℕ) : 1 ≤ glueG q k b := by
  have : (1 : ℝ) ≤ (q : ℝ) ^ (4 * b * k) := one_le_pow₀ (by exact_mod_cast hq)
  exact one_le_pow₀ (by linarith)

/-- **Enlarging a region.** `‖E_B X‖ ≤ G ‖E_{B ∪ P ∪ A} X‖` for positive semidefinite `X`, if `A` is small, and `P` is small
or `E_P X = X`. -/
theorem hsNorm_region_le (hq : 1 ≤ q) {b : ℕ} (hb : 24 * k ^ 2 ≤ q ^ b) (B P A : Finset (Fin N)) (hA : A.card ≤ 2 * b)
    {X : Matrix (PReg N q k 0 × α) (PReg N q k 0 × α) ℂ} (hX : X.PosSemidef)
    (hP : P.card ≤ 2 * b ∨ regionCE (q := q) k 0 α P X = X) :
    hsNorm (regionCE (q := q) k 0 α B X) ≤ glueG q k b * hsNorm (regionCE (q := q) k 0 α (B ∪ P ∪ A) X) := by
  exact enlarge_le (isCP_regionCE α) (one_le_glueC1 hq b) (small_cpLe α hq b) (regionCE_comp_cpLe_union α hq hb) B P A
    hA hX hP

/-- `‖X‖ ≤ ‖E_∅ X‖` for positive semidefinite `X`. -/
theorem hsNorm_le_region_empty (hq : 1 ≤ q) {X : Matrix (PReg N q k 0 × α) (PReg N q k 0 × α) ℂ} (hX : X.PosSemidef) :
    hsNorm X ≤ hsNorm (regionCE (q := q) k 0 α (∅ : Finset (Fin N)) X) := by
  have h := id_cpLe (q := q) (k := k) α hq (W := (∅ : Finset (Fin N))) (m := 0) (by simp)
  have h1 := hsNorm_le_of_cpLe Rqc.isCP_id (by positivity) h hX
  simpa using h1

end Region

/-! ## The twirl of all sites -/

section Univ

variable {N q k : ℕ} (α : Type*) [Fintype α] [DecidableEq α]

theorem haarCE_eq_regionTwirl :
    haarCE (n := N) (q := q) k 0 α = Rqc.Weingarten.regionTwirl (Reg N q) k (glueGP α k) := by
  have key : ∀ U : UG (Reg N q), (parRepA (n := N) k 0 α U : Matrix (PReg N q k 0 × α) (PReg N q k 0 × α) ℂ) =
      Rqc.Weingarten.regionMat (Reg N q) k (glueGP α k) (U : Matrix (Reg N q) (Reg N q) ℂ) := by
    intro U
    ext X Y
    have h0 : X.1.2 = Y.1.2 := Subsingleton.elim _ _
    simp [parRep, Rqc.Weingarten.regionMat, Rqc.tpowι_apply, glueGP, Matrix.kroneckerMap_apply,
      Matrix.one_apply, h0]
  exact LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range (haar (Reg N q)) (Rqc.haarι (Reg N q))
    (fun u => ⟨u, key u⟩) (fun u => ⟨u, (key u).symm⟩) X

/-- The approximate twirl without spectator and the trace. -/
theorem re_trace_approxMap_le {κ S I : Type*} [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] [Fintype I]
    [DecidableEq I] (e : I ≃ (Fin k → κ) × S) (hS : ∀ x y : S, x = y) {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    0 ≤ (X * Rqc.Weingarten.approxMap κ k e X).trace.re ∧
    (X * Rqc.Weingarten.approxMap κ k e X).trace.re ≤
      k.factorial / (Fintype.card κ : ℝ) ^ k * X.trace.re ^ 2 := by
  -- the permutation of the copies
  let f : Equiv.Perm (Fin k) → I ≃ I := fun σ =>
    (e.trans ((Equiv.arrowCongr σ.symm (Equiv.refl κ)).prodCongr (Equiv.refl S))).trans e.symm
  have hf : ∀ σ i, (e (f σ i)).1 = (e i).1 ∘ σ := fun σ i => by
    simp only [f, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_fst]
    rfl
  have hiff : ∀ (σ : Equiv.Perm (Fin k)) (i j : I), (e j).1 = (e i).1 ∘ σ ↔ j = f σ i := fun σ i j => by
    rw [← hf]
    refine ⟨fun h => e.injective (Prod.ext h (hS _ _)), fun h => by rw [h]⟩
  set d : ℂ := ((Fintype.card κ : ℂ) ^ k)⁻¹ with hd
  have hAX : ∀ a b, Rqc.Weingarten.approxMap κ k e X a b =
      d * ∑ σ : Equiv.Perm (Fin k), (∑ i, X i (f σ i)) * if b = f σ a then 1 else 0 := by
    intro a b
    show ∑ i, ∑ j, X i j * Rqc.Weingarten.liftChoi e (Rqc.Weingarten.approxChoi κ k) (i, a) (j, b) = _
    have h1 : ∀ i j, Rqc.Weingarten.liftChoi e (Rqc.Weingarten.approxChoi κ k) (i, a) (j, b) =
        d * ∑ σ : Equiv.Perm (Fin k), (if j = f σ i then 1 else 0) * if b = f σ a then 1 else 0 := by
      intro i j
      rw [Rqc.Weingarten.liftChoi, Matrix.of_apply, ite_eq_left (hS _ _), ite_eq_left (hS _ _), one_mul, one_mul,
        Rqc.Weingarten.approxChoi, Matrix.of_apply]
      refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
      rw [Rqc.Weingarten.pairAct_apply, if_congr (Prod.mk.injEq _ _ _ _ ▸ and_congr (hiff σ i j) (hiff σ a b)) rfl rfl,
        ite_and]
      split_ifs <;> simp
    have h2 : ∀ i, ∑ j, X i j * Rqc.Weingarten.liftChoi e (Rqc.Weingarten.approxChoi κ k) (i, a) (j, b) =
        ∑ σ : Equiv.Perm (Fin k), d * (X i (f σ i) * if b = f σ a then 1 else 0) := by
      intro i
      simp only [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (f σ i) (fun j _ hj => by rw [ite_eq_right hj]; ring)
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  have ht : (X * Rqc.Weingarten.approxMap κ k e X).trace = d * ∑ σ : Equiv.Perm (Fin k), (∑ i, X i (f σ i)) * star (∑ i, X i (f σ i)) := by
    have h1 : ∀ σ, star (∑ i, X i (f σ i)) = ∑ i, ∑ a, X a i * if a = f σ i then 1 else 0 := by
      intro σ
      rw [star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (f σ i) (fun j _ hj => by rw [ite_eq_right hj, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one, ← Matrix.conjTranspose_apply, hX.1.eq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hAX, h1]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have ht' : (X * Rqc.Weingarten.approxMap κ k e X).trace.re =
      ((Fintype.card κ : ℝ) ^ k)⁻¹ * ∑ σ : Equiv.Perm (Fin k), ‖∑ i, X i (f σ i)‖ ^ 2 := by
    have h1 : d = ((((Fintype.card κ : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by rw [hd]; push_cast; rfl
    rw [ht, h1, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [ht']
  refine ⟨by positivity, ?_⟩
  have h1 : ∑ σ : Equiv.Perm (Fin k), ‖∑ i, X i (f σ i)‖ ^ 2 ≤ k.factorial * X.trace.re ^ 2 := by
    refine (Finset.sum_le_sum fun σ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sum_perm_le hX (f σ)) 2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [div_eq_inv_mul, mul_assoc]

/-- **The twirl of all sites and the trace.** -/
theorem hsN_univ_le [Subsingleton α] (hq : 1 ≤ q) (hN : 24 * k ^ 2 ≤ q ^ N)
    {X : Matrix (PReg N q k 0 × α) (PReg N q k 0 × α) ℂ} (hX : X.PosSemidef) :
    hsN (regionCE (q := q) k 0 α (Finset.univ : Finset (Fin N)) X) ≤
      2 * k.factorial / ((q : ℝ) ^ N) ^ k * X.trace.re ^ 2 := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hcard : Fintype.card (Reg N q) = q ^ N := by simp [Reg]
  have hk : k ≤ Fintype.card (Reg N q) := by
    rw [hcard]
    refine le_trans ?_ hN
    nlinarith
  have hq0 : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (by exact_mod_cast hq) _
  have hγ : Rqc.Weingarten.glueGamma (Fintype.card (Reg N q)) k ≤ 1 / 2 := by
    refine (Rqc.Weingarten.glueGamma_le_exp _ _).trans ?_
    have h1 : (24 : ℝ) * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ N := by exact_mod_cast hN
    have h2 : (k : ℝ) * (k - 1) / (2 * (Fintype.card (Reg N q) : ℝ)) ≤ 1 / 4 := by
      rw [hcard, Nat.cast_pow, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h3 : Real.exp (1 / 4) ≤ 4 / 3 := Rqc.Weingarten.exp_quarter_le
    linarith [Real.exp_le_exp.2 h2]
  have hγ0 := Rqc.Weingarten.glueGamma_nonneg (Fintype.card (Reg N q)) k
  set c : ℝ := (1 - Rqc.Weingarten.glueGamma (Fintype.card (Reg N q)) k)⁻¹ with hc
  have hc2 : c ≤ 2 := by
    rw [hc, inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hc0 : 0 ≤ c := inv_nonneg.2 (by linarith)
  have hle := Rqc.Weingarten.regionTwirl_cpLe_approxMap hk (by linarith) (glueGP (n := N) (q := q) α k)
  rw [← haarCE_eq_regionTwirl, haarCE_eq_regionCE_univ, ← hc] at hle
  set A := Rqc.Weingarten.approxMap (Reg N q) k (glueGP (n := N) (q := q) α k) with hA
  have h1 : hsN (regionCE (q := q) k 0 α (Finset.univ : Finset (Fin N)) X) =
      (X * regionCE (q := q) k 0 α (Finset.univ : Finset (Fin N)) X).trace.re := by
    have := Rqc.hsRe_condExp (isCondExp_regionCE (q := q) k 0 α (Finset.univ : Finset (Fin N))) X
      (regionCE (q := q) k 0 α (Finset.univ : Finset (Fin N)) X)
    rw [(isCondExp_regionCE (q := q) k 0 α (Finset.univ : Finset (Fin N))).idem] at this
    rw [hsN]
    refine Eq.trans this ?_
    rw [Rqc.hsRe, hX.1.eq]
  have h2 : (X * regionCE (q := q) k 0 α (Finset.univ : Finset (Fin N)) X).trace.re ≤ c * (X * A X).trace.re := by
    have h3 := Rqc.re_trace_mul_nonneg hX (Rqc.IsCP.posSemidef_apply hle hX)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h3
    linarith
  have h3 := re_trace_approxMap_le (glueGP (n := N) (q := q) α k) (fun x y => by
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    rw [Subsingleton.elim x1 y1, Subsingleton.elim x2 y2]) hX
  rw [hcard, ← hA, Nat.cast_pow] at h3
  rw [h1]
  refine h2.trans ((mul_le_mul_of_nonneg_right hc2 ?_).trans ?_)
  · exact h3.1
  · refine (mul_le_mul_of_nonneg_left h3.2 zero_le_two).trans (le_of_eq ?_)
    ring

end Univ

end IntervalProj

end StrongKDesign

end
