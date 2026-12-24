import RqcLean.Channel.CondExp

/-!
# The index constant of a group twirl through a linear lift

For the twirl `groupTwirl μ π X = ∫ π(g) X π(g)† dμ` (`RqcLean/Haar/GroupTwirl.lean`, which also proves that twirls
over commuting representations commute, `groupTwirl_comm_of_commute`, and that twirls over representations with the
same image are equal, `groupTwirl_eq_of_range`):

* **Index constant through a linear lift.** If `π(g) = T (s g)` for a linear map `T : Matrix m m ℂ → Matrix n n ℂ`,
  then `twirlDim π = dim span {π(g)} ≤ (card m)²` (`twirlDim_le_of_lift`). For a gate acting on a few sites of a
  large register this bounds the index constant by the local dimension instead of the register dimension.
* `posSemidef_smul_groupTwirl_sub_of_le`: `X ≤ c E X` for `X ⪰ 0` and any real `c ≥ twirlDim π`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace Rqc

section Lift

variable {G : Type*} [Group G] [TopologicalSpace G] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Index constant through a linear lift**: if `π(g) = T (s g)` with `T` linear on `Matrix m m ℂ`, then
`twirlDim π ≤ (card m)²`. -/
theorem twirlDim_le_of_lift (π : G →ₜ* Matrix.unitaryGroup n ℂ) (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (s : G → Matrix m m ℂ) (h : ∀ g, (π g : Matrix n n ℂ) = T (s g)) :
    twirlDim π ≤ Fintype.card m ^ 2 := by
  unfold twirlDim
  have hle : Submodule.span ℂ (Set.range fun g => (π g : Matrix n n ℂ)) ≤ LinearMap.range T := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨s g, (h g).symm⟩
  calc Module.finrank ℂ (Submodule.span ℂ (Set.range fun g => (π g : Matrix n n ℂ)))
      ≤ Module.finrank ℂ (LinearMap.range T) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (Matrix m m ℂ) := LinearMap.finrank_range_le T
    _ = Fintype.card m ^ 2 := by rw [Module.finrank_matrix, Module.finrank_self, sq, mul_one]

end Lift

section Twirls

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [MeasurableMul G] [μ.IsMulLeftInvariant]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- `X ≤ c E X` for `X ⪰ 0` and any `c ≥ twirlDim π`. -/
theorem posSemidef_smul_groupTwirl_sub_of_le (π : G →ₜ* Matrix.unitaryGroup n ℂ) {c : ℝ}
    (hc : (twirlDim π : ℝ) ≤ c) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (c • groupTwirl μ π X - X).PosSemidef := by
  have h1 := posSemidef_smul_groupTwirl_sub μ π hX
  have h2 : ((c - twirlDim π) • groupTwirl μ π X).PosSemidef :=
    (posSemidef_groupTwirl μ π hX).smul (sub_nonneg.2 hc)
  have e : c • groupTwirl μ π X - X =
      (c - twirlDim π) • groupTwirl μ π X + ((twirlDim π : ℝ) • groupTwirl μ π X - X) := by
    module
  rw [e]
  exact h2.add h1

end Twirls

end Rqc

end
