import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import RqcLean.Channel.Cascade.Moments

/-!
# Replacing a measure by a law with finite support

For finitely many continuous functions `F i` on a compact space and a random point `c x` of it, there is a `FinLaw`
under which every `F i` has the same mean. The vector of means lies in the convex hull of the compact set of values
`(F i g)_i`; the hull is compact by Carathéodory's theorem.

## Main results

* `exists_finLaw_integral`: the statement above.
* `exists_finLaw_moments`: a probability measure on a compact group can be replaced by a finite law with the same
  averages on all moment functions of a continuous representation; `avg_real_eq` is its form for real functions.
* `isCompact_convexHull_of_finiteDimensional`: the convex hull of a compact set in a finite-dimensional space is
  compact.

Source: Anthropic note 000117, "Two weak make one strong, against quantum queries"
(github.com/anthropics/crypto-notes, MIT / CC0), `TwoWeak/Background/Cubature.lean`, whose argument is adapted.
-/

open Matrix MeasureTheory

namespace Rqc.Cascade

/-- The convex hull of a compact set in a finite-dimensional space is compact. -/
theorem isCompact_convexHull_of_finiteDimensional {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  set N := Module.finrank ℝ E + 1
  set Δ : Set (Fin N → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} with hΔ
  have hΔc : IsCompact Δ := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ fun w hw j _ =>
      ⟨hw.1 j, hw.2 ▸ Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)⟩
    rw [hΔ, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  have e : convexHull ℝ s = (fun p : (Fin N → ℝ) × (Fin N → E) => ∑ j, p.1 j • p.2 j) ''
      (Δ ×ˢ Set.univ.pi fun _ => s) := by
    refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨ι, _, z, w, hz, hind, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin N) := by
        rw [Fintype.card_fin]
        exact (AffineIndependent.card_le_finrank_succ hind).trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
      set w' : Fin N → ℝ := Function.extend f w 0
      set z' : Fin N → E := Function.extend f z fun _ => x₀
      refine ⟨(w', z'), ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
      · by_cases h : ∃ i, f i = j
        · obtain ⟨i, rfl⟩ := h
          simpa only [w', f.injective.extend_apply] using (hw i).le
        · simp only [w', Function.extend_apply' _ _ _ h, Pi.zero_apply, le_refl]
      · rw [← hw1]
        refine (Fintype.sum_of_injective f f.injective w w' (fun j h => ?_) fun i => ?_).symm
        · simp only [w', Function.extend_apply' _ _ _ (show ¬∃ i, f i = j from h), Pi.zero_apply]
        · simp only [w', f.injective.extend_apply]
      · by_cases h : ∃ i, f i = j
        · obtain ⟨i, rfl⟩ := h
          simpa only [z', f.injective.extend_apply] using hz (Set.mem_range_self i)
        · simpa only [z', Function.extend_apply' _ _ _ h] using hx₀
      · rw [← hx]
        refine (Fintype.sum_of_injective f f.injective (fun i => w i • z i) (fun j => w' j • z' j) (fun j h => ?_)
          fun i => ?_).symm
        · simp only [w', Function.extend_apply' _ _ _ (show ¬∃ i, f i = j from h), Pi.zero_apply, zero_smul]
        · simp only [w', z', f.injective.extend_apply]
    · rintro _ ⟨⟨w, z⟩, ⟨⟨h0, h1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun j _ => h0 j) h1 fun j _ => subset_convexHull ℝ s (hz j trivial)
  rw [e]
  exact (hΔc.prod (isCompact_univ_pi fun _ => hs)).image (by fun_prop)

/-- Finitely many continuous functions on a compact space have the same means at a random point as under some law with
finite support. -/
theorem exists_finLaw_integral {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (c : X → G) (hc : AEMeasurable c m) {ι : Type} [Fintype ι] (F : ι → G → ℝ) (hF : ∀ i, Continuous (F i)) :
    ∃ (I : Type) (_ : Fintype I) (μ : FinLaw G I), ∀ i, μ.avg (F i) = ∫ x, F i (c x) ∂m := by
  classical
  set Φ : G → ι → ℝ := fun g i => F i g
  have hΦ : Continuous Φ := continuous_pi hF
  have hint (i : ι) : Integrable (fun x => F i (c x)) m := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hF i).continuousOn
    exact Integrable.of_bound ((hF i).measurable.comp_aemeasurable hc).aestronglyMeasurable C
      (.of_forall fun x => hC _ trivial)
  have hmem : (∫ x, Φ (c x) ∂m) ∈ convexHull ℝ (Set.range Φ) :=
    (convex_convexHull ℝ _).integral_mem (isCompact_convexHull_of_finiteDimensional (isCompact_range hΦ)).isClosed
      (.of_forall fun x => subset_convexHull ℝ _ (Set.mem_range_self _)) (.of_eval hint)
  obtain ⟨I, _, z, w, hw, -, hz, hw1, hsum⟩ :
      ∃ (I : Type) (_ : Fintype I) (z : I → ι → ℝ) (w : I → ℝ), (∀ i, 0 < w i) ∧ True ∧
        Set.range z ⊆ Set.range Φ ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = ∫ x, Φ (c x) ∂m := by
    obtain ⟨I, hI, z, w, hz, -, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
    exact ⟨I, hI, z, w, hw, trivial, hz, hw1, hsum⟩
  choose g hg using fun j => hz (Set.mem_range_self j)
  refine ⟨I, inferInstance, ⟨w, g, fun j => (hw j).le, hw1⟩, fun i => ?_⟩
  have h := congrFun hsum i
  rw [eval_integral (f := fun x => Φ (c x)) hint] at h
  rw [← h, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, ← hg j]

section Moments

variable {G Y : Type} [Group G] [Fintype Y] [DecidableEq Y] {τ : G →* unitaryGroup Y ℂ}

/-- **Finite laws with the same moments.** A probability measure on a compact group (here, the law of a random point
`c x`) can be replaced by a finite law with the same average on every moment function of a continuous `τ`. -/
theorem exists_finLaw_moments [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (hτ : Continuous fun g => (τ g : Matrix Y Y ℂ)) {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsProbabilityMeasure m] (c : X → G) (hc : AEMeasurable c m) :
    ∃ (I : Type) (_ : Fintype I) (μ : FinLaw G I), ∀ f ∈ moments τ, μ.avg f = ∫ x, f (c x) ∂m := by
  have hmom (p : (Y × Y) × (Y × Y)) : Continuous (moment τ p) :=
    (continuous_star.comp (hτ.matrix_elem _ _)).mul (hτ.matrix_elem _ _)
  have hint {f : G → ℂ} (hf : Continuous f) : Integrable (fun x => f (c x)) m := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound (hf.measurable.comp_aemeasurable hc).aestronglyMeasurable C
      (.of_forall fun x => hC _ trivial)
  let F : ((Y × Y) × (Y × Y)) ⊕ ((Y × Y) × (Y × Y)) → G → ℝ :=
    Sum.elim (fun p g => (moment τ p g).re) (fun p g => (moment τ p g).im)
  have hF : ∀ i, Continuous (F i) := by
    rintro (p | p)
    · exact Complex.continuous_re.comp (hmom p)
    · exact Complex.continuous_im.comp (hmom p)
  obtain ⟨I, hI, μ, hμ⟩ := exists_finLaw_integral m c hc F hF
  refine ⟨I, hI, μ, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    apply Complex.ext
    · rw [FinLaw.avg_re]
      exact (hμ (.inl p)).trans (integral_re (hint (hmom p)))
    · rw [FinLaw.avg_im]
      exact (hμ (.inr p)).trans (integral_im (hint (hmom p)))
  | zero => simp [FinLaw.avg]
  | add f f' hf hf' ih ih' =>
    rw [FinLaw.avg_add_complex, ih, ih']
    exact (integral_add (hint (continuous_of_mem_moments hτ hf))
      (hint (continuous_of_mem_moments hτ hf'))).symm
  | smul a f _ ih =>
    rw [FinLaw.avg_smul_complex, ih]
    exact (integral_const_mul a _).symm

/-- The real form of `exists_finLaw_moments`: a real function whose complexification is a moment function. -/
theorem avg_real_eq {X : Type*} [MeasurableSpace X] {m : Measure X} {c : X → G} {I : Type} [Fintype I]
    {μ : FinLaw G I} (hμ : ∀ f ∈ moments τ, μ.avg f = ∫ x, f (c x) ∂m) {f : G → ℝ}
    (hf : (fun g => (f g : ℂ)) ∈ moments τ) : μ.avg f = ∫ x, f (c x) ∂m := by
  have h := congrArg Complex.re (hμ _ hf)
  rw [FinLaw.avg_re, integral_complex_ofReal] at h
  simpa using h

end Moments

end Rqc.Cascade
