import Mathlib

/-!
# Measurable sections of continuous surjections

* **`exists_measurable_section`**: a continuous surjective map from a compact space with a countable basis to a
  Hausdorff space has a Borel measurable right inverse.

**Proof idea.** Fix a dense sequence `d` in the compact space, and let `y` be a point of the target. Choose the first
index `i₀` for which the fibre of `y` meets the closed ball of radius `R` at `d i₀`, then the first index `i₁` for which
the fibre of `y` meets the intersection of this ball and the ball of radius `R / 2` at `d i₁`, and so on. The points
`d iₙ` converge to a point of the fibre. The index `iₙ` depends measurably on `y`, because images of closed sets are
closed.
-/

open MeasureTheory Filter Metric
open scoped Topology

namespace Rqc

/-- One step in the choice of a measurable section: from the closed balls of radius `ε` at `d (K y)`, which meet the
fibres of `F`, to closed balls of radius `ε'` at `d (K' y)`. -/
theorem exists_measurable_index_step {X Y : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : X → Y} (hF : Continuous F) {d : ℕ → X} (hd : DenseRange d) {ε ε' : ℝ}
    (hε' : 0 < ε') {K : Y → ℕ} (hK : Measurable K) (hKF : ∀ y, ∃ x, F x = y ∧ dist x (d (K y)) ≤ ε) :
    ∃ K' : Y → ℕ, Measurable K' ∧ (∀ y, ∃ x, F x = y ∧ dist x (d (K' y)) ≤ ε') ∧
      ∀ y, dist (d (K y)) (d (K' y)) ≤ ε + ε' := by
  classical
  let p : Y → ℕ → Prop := fun y i => y ∈ F '' (closedBall (d i) ε' ∩ closedBall (d (K y)) ε)
  have hp : ∀ y, ∃ i, p y i := fun y => by
    obtain ⟨x, hx, hxd⟩ := hKF y
    obtain ⟨i, hi⟩ := hd.exists_dist_lt x hε'
    exact ⟨i, x, ⟨hi.le, hxd⟩, hx⟩
  have hm : ∀ i, MeasurableSet {y | p y i} := fun i => by
    have h1 : {y | p y i} = ⋃ j, (K ⁻¹' {j} ∩ F '' (closedBall (d i) ε' ∩ closedBall (d j) ε)) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        exact ⟨K y, rfl, h⟩
      · rintro ⟨j, hj, h⟩
        subst hj
        exact h
    rw [h1]
    refine MeasurableSet.iUnion fun j => (hK (measurableSet_singleton j)).inter ?_
    exact ((isClosed_closedBall.inter isClosed_closedBall).isCompact.image hF).isClosed.measurableSet
  refine ⟨fun y => Nat.find (hp y), measurable_find hp hm, fun y => ?_, fun y => ?_⟩
  · obtain ⟨x, ⟨h1, -⟩, h3⟩ := Nat.find_spec (hp y)
    exact ⟨x, h3, h1⟩
  · obtain ⟨x, ⟨h1, h2⟩, -⟩ := Nat.find_spec (hp y)
    have h3 : dist (d (K y)) x ≤ ε := by
      rw [dist_comm]
      exact h2
    exact (dist_triangle _ x _).trans (add_le_add h3 h1)

/-- **A continuous surjection from a compact space with a countable basis has a measurable section.** -/
theorem exists_measurable_section {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] {F : X → Y} (hF : Continuous F) (hs : Function.Surjective F) :
    ∃ s : Y → X, Measurable s ∧ ∀ y, F (s y) = y := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun y => hY.elim y, measurable_of_empty _, fun y => hY.elim y⟩
  have : Nonempty X := ⟨(hs hY.some).choose⟩
  have : TopologicalSpace.MetrizableSpace X := TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let d : ℕ → X := TopologicalSpace.denseSeq X
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x x' : X, dist x x' ≤ R := by
    refine ⟨diam (Set.univ : Set X) + 1, by linarith [diam_nonneg (s := (Set.univ : Set X))], fun x x' => ?_⟩
    have h := dist_le_diam_of_mem (isCompact_univ (X := X)).isBounded (Set.mem_univ x) (Set.mem_univ x')
    linarith
  let ε : ℕ → ℝ := fun n => R * (1 / 2) ^ n
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  let T : ℕ → Type _ := fun n => {K : Y → ℕ // Measurable K ∧ ∀ y, ∃ x, F x = y ∧ dist x (d (K y)) ≤ ε n}
  have hstep : ∀ (n : ℕ) (K : T n), ∃ K' : T (n + 1), ∀ y, dist (d (K.1 y)) (d (K'.1 y)) ≤ ε n + ε (n + 1) :=
    fun n K => by
      obtain ⟨K', h1, h2, h3⟩ := exists_measurable_index_step hF hd (hε (n + 1)) K.2.1 K.2.2
      exact ⟨⟨K', h1, h2⟩, h3⟩
  choose next hnext using hstep
  let S : ∀ n, T n := fun n => Nat.rec (motive := T)
    ⟨fun _ => 0, measurable_const, fun y => by
      obtain ⟨x, hx⟩ := hs y
      exact ⟨x, hx, (hR _ _).trans_eq (by simp [ε])⟩⟩ (fun n K => next n K) n
  have hS : ∀ n y, dist (d ((S n).1 y)) (d ((S (n + 1)).1 y)) ≤ 2 * R * (1 / 2) ^ n := fun n y => by
    refine (hnext n (S n) y).trans ?_
    have h1 : ε (n + 1) = ε n / 2 := by
      simp only [ε, pow_succ]
      ring
    have h2 := hε n
    rw [h1, show 2 * R * (1 / 2) ^ n = 2 * ε n by simp only [ε]; ring]
    linarith
  have hlim : ∀ y, ∃ x, Tendsto (fun n => d ((S n).1 y)) atTop (𝓝 x) := fun y =>
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 2) (2 * R) (by norm_num) fun n => hS n y)
  choose s hs' using hlim
  refine ⟨s, ?_, fun y => ?_⟩
  · have hd' : Measurable d := measurable_of_countable d
    exact measurable_of_tendsto_metrizable (fun n => hd'.comp (S n).2.1) (tendsto_pi_nhds.2 hs')
  · choose x hx hxd using fun n => (S n).2.2 y
    have hε0 : Tendsto ε atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul R
      rwa [mul_zero] at h1
    have h1 : Tendsto (fun n => dist (d ((S n).1 y)) (x n)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact hxd n) hε0
    have h2 : Tendsto x atTop (𝓝 (s y)) := (hs' y).congr_dist h1
    have h3 : Tendsto (fun n => F (x n)) atTop (𝓝 (F (s y))) := (hF.tendsto _).comp h2
    simp only [hx] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds

end Rqc
