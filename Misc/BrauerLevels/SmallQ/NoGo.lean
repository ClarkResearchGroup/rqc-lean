import Mathlib
import Misc.BrauerLevels.SmallQ.Strata

/-!
# Proposition nogo: no adapted basis beyond Möbius (note §5, L323–340)

Proofs for `Misc/BrauerLevels/SmallQ/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.
Hypothesis (H) (L325) enters as the explicit hypothesis `HypH q hq t`.

Main results:

* `noGoMobius : NoGoMobius`: under (H), a basis of `A` spanning every `𝒮_e ∩ T` by a subset has
  `dim A = d^M` (inclusion–exclusion, L335–336);
* `noGoMobiusKernel : NoGoMobiusKernel`: equivalently `dim K = dim T - d^M`;
* `adaptedOfStrata : AdaptedOfStrata` (the converse, L330, L338): if `∑_{π > 0̂} dim Ŷ_π = dim A`,
  the union of bases of the `Ŷ_π` is a basis of `A` spanning every `𝒮_π ∩ T`, `π > 0̂`, by a subset.

Not formalized: the Möbius form `d^M = dim T - κ^M`, `κ^M = ∑_π μ(0̂, π) dim(𝒮_π ∩ T)` (L327, L337),
which needs the crosscut identity `∑_{F : ∨F = π} (-1)^{|F|} = μ(0̂, π)` on the partition lattice (not in
Mathlib), and "the same holds in each copy".

Helpers on linearly independent families: `SmallQ.iInf_span_image` (intersections of spans of subsets
are spans of intersections), `SmallQ.mem_of_mem_span_image`, `SmallQ.finrank_span_image`.
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

namespace SmallQ

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : Type*} {B : ι → M}

/-- For a linearly independent family, `⋂_{e ∈ F} span(B '' s_e) = span(B '' ⋂_{e ∈ F} s_e)`. -/
theorem iInf_span_image (hB : LinearIndependent ℂ B) {κ : Type*} (F : Finset κ) (hF : F.Nonempty)
    (s : κ → Set ι) :
    ⨅ e ∈ F, Submodule.span ℂ (B '' s e) = Submodule.span ℂ (B '' ⋂ e ∈ F, s e) := by
  refine le_antisymm (fun m hm => ?_)
    (le_iInf₂ fun e he => Submodule.span_mono (Set.image_mono (Set.biInter_subset_of_mem he)))
  obtain ⟨e₀, he₀⟩ := hF
  have hm' : ∀ e ∈ F, m ∈ Submodule.span ℂ (B '' s e) := fun e he =>
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hm e) he
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 (hm' e₀ he₀)
  refine (Finsupp.mem_span_image_iff_linearCombination ℂ).2 ⟨l, ?_, rfl⟩
  rw [Finsupp.mem_supported]
  refine Set.subset_iInter₂ fun e he => ?_
  obtain ⟨l', hl', hll'⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 (hm' e he)
  rw [hB hll'] at hl'
  exact (Finsupp.mem_supported _ _).1 hl'

theorem mem_of_mem_span_image (hB : LinearIndependent ℂ B) {s : Set ι} {i : ι}
    (h : B i ∈ Submodule.span ℂ (B '' s)) : i ∈ s := by
  obtain ⟨l, hl, hli⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h
  have : l = Finsupp.single i 1 := hB (by rw [hli, Finsupp.linearCombination_single, one_smul])
  subst this
  exact (Finsupp.mem_supported _ _).1 hl (by simp)

theorem finrank_span_image (hB : LinearIndependent ℂ B) (s : Finset ι) :
    Module.finrank ℂ (Submodule.span ℂ (B '' (s : Set ι))) = s.card := by
  have h := finrank_span_eq_card (hB.comp ((↑) : s → ι) Subtype.val_injective)
  rw [Fintype.card_coe] at h
  rw [← h, Set.image_eq_range]
  rfl

/-- `π_{xy} = π_{yx}`. -/
theorem pairSetoid_comm {N : ℕ} (x y : Fin N) : pairSetoid x y = pairSetoid y x := by
  ext a b
  rw [pairSetoid_iff, pairSetoid_iff]
  tauto

variable {N : ℕ} {q : Fin N → ℕ} {hq : ConfigObligations q} {t : ℕ}

/-- `A = ∑_{e} (𝒮_e ∩ T)`, the sum over pairs `x < y`. -/
theorem configA_eq_iSup_pair :
    configA q hq t = ⨆ e : Pair N, (configS q t (pairS e) ⊓ topC hq t) := by
  rw [splitActive q hq t]
  refine le_antisymm (iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_)
    (iSup_le fun e => le_iSup_of_le e.1.1 (le_iSup_of_le e.1.2 (le_iSup_of_le e.2.ne le_rfl)))
  rcases lt_or_gt_of_ne hxy with h | h
  · exact le_iSup_of_le ⟨(x, y), h⟩ le_rfl
  · refine le_iSup_of_le ⟨(y, x), h⟩ ?_
    rw [pairS, ← pairSetoid_comm]

/-- Under the hypotheses of `NoGoMobius`, the inclusion–exclusion count. -/
theorem finrank_configA_eq_dMob (hH : HypH q hq t) {ι : Type} [Fintype ι] (B : ι → permSpan q t)
    (hB : LinearIndependent ℂ B) (hspan : Submodule.span ℂ (Set.range B) = configA q hq t)
    (hadapt : ∀ e : Pair N, ∃ s : Set ι,
      Submodule.span ℂ (B '' s) = configS q t (pairS e) ⊓ topC hq t) :
    (Module.finrank ℂ (configA q hq t) : ℤ) = dMob q hq t := by
  classical
  have hH' : ∀ F : Finset (Pair N), F.Nonempty →
      ⨅ e ∈ F, (configS q t (pairS e) ⊓ topC hq t) = configS q t (veeF F) ⊓ topC hq t := hH
  have hdM : dMob q hq t = ∑ F ∈ (Finset.univ : Finset (Pair N)).powerset with F.Nonempty,
      (-1) ^ (F.card + 1) *
        (Module.finrank ℂ (configS q t (veeF F) ⊓ topC hq t : Submodule ℂ (permSpan q t)) : ℤ) := rfl
  let Be : Pair N → Finset ι := fun e => Finset.univ.filter fun i => B i ∈ configS q t (pairS e) ⊓ topC hq t
  have hBe : ∀ e, Submodule.span ℂ (B '' (Be e : Set ι)) = configS q t (pairS e) ⊓ topC hq t := by
    intro e
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.1 hi).2
    · obtain ⟨s, hs⟩ := hadapt e
      rw [← hs]
      refine Submodule.span_mono (Set.image_mono fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      rw [← hs]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hinf : ∀ (F : Finset (Pair N)) (hF : F.Nonempty),
      Module.finrank ℂ (configS q t (veeF F) ⊓ topC hq t : Submodule ℂ (permSpan q t)) =
        (F.inf' hF Be).card := by
    intro F hF
    rw [← hH' F hF, show (⨅ e ∈ F, (configS q t (pairS e) ⊓ topC hq t)) =
      ⨅ e ∈ F, Submodule.span ℂ (B '' (Be e : Set ι)) from iInf_congr fun e => iInf_congr fun _ => (hBe e).symm]
    have hset : (⋂ e ∈ F, (Be e : Set ι)) = ↑(F.inf' hF Be) := by
      ext i
      simp [Finset.mem_inf' hF]
    rw [iInf_span_image hB F hF, hset, finrank_span_image hB]
  have hunion : (Finset.univ.biUnion Be) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    have hi : B i ∈ configA q hq t := by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [configA_eq_iSup_pair] at hi
    simp only [← hBe, ← Submodule.span_iUnion, ← Set.image_iUnion] at hi
    have := mem_of_mem_span_image hB hi
    simp only [Set.mem_iUnion, Finset.mem_coe] at this
    obtain ⟨e, he⟩ := this
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, he⟩
  have hcard : Module.finrank ℂ (configA q hq t) = Fintype.card ι := by
    rw [← hspan, finrank_span_eq_card hB]
  rw [hcard, ← Finset.card_univ, ← hunion]
  have hie := Finset.inclusion_exclusion_card_biUnion (Finset.univ : Finset (Pair N)) Be
  rw [hie, hdM]
  symm
  rw [← Finset.sum_coe_sort]
  refine Fintype.sum_congr _ _ fun F => ?_
  exact congrArg (fun n : ℕ => (-1 : ℤ) ^ (F.1.card + 1) * (n : ℤ)) (hinf F.1 (Finset.mem_filter.1 F.2).2)

end SmallQ

open SmallQ

/-- **Prop. nogo** (L326–327): under (H), `dim A = d^M` for an adapted basis. -/
theorem noGoMobius : NoGoMobius (N := N) :=
  fun _ _ _ hH _ _ B hB hspan hadapt => finrank_configA_eq_dMob hH B hB hspan hadapt

/-- `dim T = dim A + dim K` (Prop. split (b)). -/
theorem finrank_top_eq {q : Fin N → ℕ} (hq : ConfigObligations q) (t : ℕ) :
    Module.finrank ℂ ((configTower q hq).top t) =
      Module.finrank ℂ (configA q hq t) + Module.finrank ℂ (configK q hq t) := by
  obtain ⟨hortho, hsup⟩ := splitOrth q hq t
  have h := Submodule.finrank_sup_add_finrank_inf_eq (configA q hq t) (configK q hq t)
  rw [hsup, (Submodule.IsOrtho.disjoint (𝕜 := ℂ) (E := permSpan q t) hortho).eq_bot,
    finrank_bot, add_zero] at h
  exact h

/-- **Prop. nogo** (L328): equivalently `dim K = dim T - d^M`. -/
theorem noGoMobiusKernel : NoGoMobiusKernel (N := N) := by
  intro q hq t hH ι _ B hB hspan hadapt
  rw [← finrank_configA_eq_dMob hH B hB hspan hadapt, finrank_top_eq hq t]
  push_cast
  ring

/-- **Prop. nogo**, converse (L330, L338). -/
theorem adaptedOfStrata : AdaptedOfStrata (N := N) := by
  intro q hq t ι _ b hli hspan hsum
  set Bc : (Σ π : posPart N, ι π) → permSpan q t := fun p => b p.1 p.2 with hBc
  have hmem : ∀ π : Setoid (Fin N), π ∈ posPart N ↔ ⊥ < π := fun π => by
    simp [posPart]
  have hspanBc : Submodule.span ℂ (Set.range Bc) = configA q hq t := by
    rw [Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion, strataActive q hq t]
    simp only [hBc, hspan]
    refine le_antisymm (iSup_le fun π => le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ : Setoid (Fin N) |
      ⊥ < σ}) => hatY q hq t σ) π.1 ((hmem π.1).1 π.2) le_rfl) (iSup₂_le fun π hπ => ?_)
    exact le_iSup_of_le (⟨π, (hmem π).2 hπ⟩ : posPart N) le_rfl
  refine ⟨?_, hspanBc, fun π hπ => ⟨{p | π ≤ p.1.1}, ?_⟩⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspanBc, ← hsum,
      Fintype.card_sigma, ← Finset.sum_coe_sort (posPart N)]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← hspan, finrank_span_eq_card (hli π)]
  · have himg : Bc '' {p | π ≤ p.1.1} = ⋃ σ : posPart N, ⋃ (_ : π ≤ σ.1), Set.range (b σ) := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range, hBc]
      constructor
      · rintro ⟨⟨σ, i⟩, hσ, rfl⟩
        exact ⟨σ, hσ, i, rfl⟩
      · rintro ⟨σ, hσ, i, rfl⟩
        exact ⟨⟨σ, i⟩, hσ, rfl⟩
    rw [himg, Submodule.span_iUnion, strataSup q hq t π]
    simp only [Submodule.span_iUnion, hspan]
    refine le_antisymm (iSup_le fun σ => iSup_le fun hσ => le_iSup₂_of_le
      (f := fun σ (_ : σ ∈ {σ | π ≤ σ}) => hatY q hq t σ) σ.1 hσ le_rfl) (iSup₂_le fun σ hσ => ?_)
    exact le_iSup_of_le (⟨σ, (hmem σ).2 (lt_of_lt_of_le hπ hσ)⟩ : posPart N)
      (le_iSup_of_le (show π ≤ σ from hσ) le_rfl)

end BrauerLevels
