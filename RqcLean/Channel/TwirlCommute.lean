import RqcLean.Channel.CondExp

/-!
# Commuting group twirls, and the index constant through a linear lift

Two facts about group twirls `groupTwirl μ π X = ∫ π(g) X π(g)† dμ` (`RqcLean/Channel/Index.lean`):

* **Commuting representations give commuting twirls.** If `π(g) σ(h) = σ(h) π(g)` for all `g, h`, then
  `E_π ∘ E_σ = E_σ ∘ E_π` (`groupTwirl_comm_of_commute`). Proof: `E_π` maps the commutant of `σ` (the range of
  `E_σ`) into itself (`inRepCommutant_groupTwirl_of_commute`, bimodularity of `E_π` over `σ(h)`), so
  `E_σ E_π E_σ = E_π E_σ` and symmetrically; Hilbert–Schmidt self-adjointness of both twirls then gives
  `E_π E_σ = E_σ E_π`.
* **Index constant through a linear lift.** If `π(g) = T (s g)` for a linear map `T : Matrix m m ℂ → Matrix n n ℂ`,
  then `twirlDim π = dim span {π(g)} ≤ (card m)²` (`twirlDim_le_of_lift`). For a gate acting on a few sites of a
  large register this bounds the index constant by the local dimension instead of the register dimension.
* **Twirls over representations with the same image are equal** (`groupTwirl_eq_of_range`): both are the
  Hilbert–Schmidt projection onto the same commutant.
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

variable {G H : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [MeasurableMul G] [μ.IsMulLeftInvariant]
  [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
  [OpensMeasurableSpace H] (ν : Measure H) [IsProbabilityMeasure ν] [MeasurableMul H] [ν.IsMulLeftInvariant]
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

omit [MeasurableMul G] [μ.IsMulLeftInvariant] [CompactSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  [MeasurableMul H] in
/-- If `π` and `σ` commute elementwise, the twirl over `π` maps the commutant of `σ` into itself. -/
theorem inRepCommutant_groupTwirl_of_commute {π : G →ₜ* Matrix.unitaryGroup n ℂ}
    {σ : H →ₜ* Matrix.unitaryGroup n ℂ}
    (hc : ∀ g h, (π g : Matrix n n ℂ) * (σ h : Matrix n n ℂ) = (σ h : Matrix n n ℂ) * (π g : Matrix n n ℂ))
    {Y : Matrix n n ℂ} (hY : InRepCommutant σ Y) : InRepCommutant σ (groupTwirl μ π Y) := fun h => by
  have hσ : InRepCommutant π (σ h : Matrix n n ℂ) := fun g => hc g h
  rw [← groupTwirl_mul_left μ hσ, hY h, groupTwirl_mul_right μ hσ]

/-- **Twirls over commuting representations commute**: `E_π (E_σ X) = E_σ (E_π X)`. -/
theorem groupTwirl_comm_of_commute {π : G →ₜ* Matrix.unitaryGroup n ℂ} {σ : H →ₜ* Matrix.unitaryGroup n ℂ}
    (hc : ∀ g h, (π g : Matrix n n ℂ) * (σ h : Matrix n n ℂ) = (σ h : Matrix n n ℂ) * (π g : Matrix n n ℂ))
    (X : Matrix n n ℂ) : groupTwirl μ π (groupTwirl ν σ X) = groupTwirl ν σ (groupTwirl μ π X) := by
  have hc' : ∀ h g, (σ h : Matrix n n ℂ) * (π g : Matrix n n ℂ) = (π g : Matrix n n ℂ) * (σ h : Matrix n n ℂ) :=
    fun h g => (hc g h).symm
  have h2 : ∀ Y, groupTwirl μ π (groupTwirl ν σ (groupTwirl μ π Y)) = groupTwirl ν σ (groupTwirl μ π Y) :=
    fun Y => groupTwirl_of_inRepCommutant μ
      (inRepCommutant_groupTwirl_of_commute ν hc' (inRepCommutant_groupTwirl μ π Y))
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  calc (groupTwirl μ π (groupTwirl ν σ X) * Y).trace
      = (groupTwirl ν σ X * groupTwirl μ π Y).trace := trace_groupTwirl_mul μ π _ _
    _ = (X * groupTwirl ν σ (groupTwirl μ π Y)).trace := trace_groupTwirl_mul ν σ _ _
    _ = (X * groupTwirl μ π (groupTwirl ν σ (groupTwirl μ π Y))).trace := by rw [h2]
    _ = (groupTwirl μ π X * groupTwirl ν σ (groupTwirl μ π Y)).trace := (trace_groupTwirl_mul μ π _ _).symm
    _ = (groupTwirl ν σ (groupTwirl μ π X) * groupTwirl μ π Y).trace := (trace_groupTwirl_mul ν σ _ _).symm
    _ = (groupTwirl μ π (groupTwirl ν σ (groupTwirl μ π X)) * Y).trace := (trace_groupTwirl_mul μ π _ _).symm
    _ = (groupTwirl ν σ (groupTwirl μ π X) * Y).trace := by rw [h2]

/-- **Twirls over representations with the same image are equal**: if every `π(g)` is some `σ(h)` and every
`σ(h)` is some `π(g)`, then `E_π = E_σ` (both are the Hilbert–Schmidt projection onto the same commutant). -/
theorem groupTwirl_eq_of_range {π : G →ₜ* Matrix.unitaryGroup n ℂ} {σ : H →ₜ* Matrix.unitaryGroup n ℂ}
    (h1 : ∀ g, ∃ h, (π g : Matrix n n ℂ) = (σ h : Matrix n n ℂ))
    (h2 : ∀ h, ∃ g, (σ h : Matrix n n ℂ) = (π g : Matrix n n ℂ)) (X : Matrix n n ℂ) :
    groupTwirl μ π X = groupTwirl ν σ X := by
  have c1 : ∀ Y, InRepCommutant π Y → InRepCommutant σ Y := fun Y hY h => by
    obtain ⟨g, hg⟩ := h2 h
    rw [hg]
    exact hY g
  have c2 : ∀ Y, InRepCommutant σ Y → InRepCommutant π Y := fun Y hY g => by
    obtain ⟨h, hh⟩ := h1 g
    rw [hh]
    exact hY h
  have f1 : ∀ Y, groupTwirl ν σ (groupTwirl μ π Y) = groupTwirl μ π Y := fun Y =>
    groupTwirl_of_inRepCommutant ν (c1 _ (inRepCommutant_groupTwirl μ π Y))
  have f2 : ∀ Y, groupTwirl μ π (groupTwirl ν σ Y) = groupTwirl ν σ Y := fun Y =>
    groupTwirl_of_inRepCommutant μ (c2 _ (inRepCommutant_groupTwirl ν σ Y))
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  calc (groupTwirl μ π X * Y).trace = (groupTwirl ν σ (groupTwirl μ π X) * Y).trace := by rw [f1]
    _ = (groupTwirl μ π X * groupTwirl ν σ Y).trace := trace_groupTwirl_mul ν σ _ _
    _ = (X * groupTwirl μ π (groupTwirl ν σ Y)).trace := trace_groupTwirl_mul μ π _ _
    _ = (X * groupTwirl ν σ Y).trace := by rw [f2]
    _ = (groupTwirl ν σ X * Y).trace := (trace_groupTwirl_mul ν σ _ _).symm

end Twirls

end Rqc

end
