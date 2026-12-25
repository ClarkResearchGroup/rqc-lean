import Designs.Model.TwoCopies
import Misc.Designs.Architectures.AllToAll.CutUniform
import Misc.Designs.StrongDesign.RandomEdge.ProofStrong
import Misc.Designs.StrongDesign.RandomEdge.Statement
import Misc.Designs.StrongDesign.RandomEdge.StrongStatement
import Misc.Designs.StrongDesign.RandomEdge.TheoremU

/-!
# Quenched strong 2-designs for blocks of uniformly random pairs

The `L` blocks of the all-to-all strong `k`-design need, for each fixed schedule `S` of a block, the bounds
`s_2(ν_S) ≤ ε₂` and `m(ν_S) ≤ ε_m` (the `L`-block hypotheses of `ArbBlocksK`). `k2_of_goodL` proves them for every
schedule of a "good" set: the voter bounds `∑_y α_y(S)` and `∑_y α_y(S^rev)` are at most `ε`, and `S` contains at least
`sameTypeCount n q ε` windows. The file also bounds the weight of the bad set under i.i.d. uniform ordered pairs
`w ≡ 1/(n(n − 1))`: the proof of `theoremUSparsestTau` at `ĉ = 2/(n(n − 1))` (`cutW_uniform`), stopped before the
averaging over experiments, bounds `∑_y ᾱ_y(T)`, and Markov's inequality (`markov_alpha_schedFor`) does the rest.

## Main results

* `measErrLe_of_goodL`: a good schedule has measurable error at most `ε`.
* `k2_of_measErrLe`, **`k2_of_goodL`**: `s_2(ν_S) ≤ ε₂` and `m(ν_S) ≤ ε_m` for `ε ≤ ε₂`, `ε ≤ ε_m`, from the measurable
  error and for a good schedule.
* `markov_alpha_schedFor`: for any nonnegative edge weights, if `∑_y ᾱ_y(T) ≤ δ`, the weight of the schedules with
  `∑_y α_y(schedFor Q₂ S) > ε` is at most `δ/ε`.
* `sum_abar_uniform_le`: `T ≥ randMixedTime n q (2/(n(n − 1))) δ` gives `∑_y ᾱ_y(T) ≤ δ` for uniform pairs.
* `markov_alpha`, `markov_alpha_rev`, `markov_alpha_either`: if `∑_y ᾱ_y(T) ≤ δ`, the weight of the schedules with
  `∑_y α_y(S) > ε` (resp. `S^rev`, resp. either) is at most `δ/ε` (resp. `δ/ε`, `2δ/ε`).
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Markov's inequality for the quenched voter bound -/

/-- The weight of the schedules whose voter bound `∑_y α_y(schedFor Q₂ S)` exceeds `ε` is at most `δ/ε` when
`∑_y ᾱ_y(T) ≤ δ`. -/
theorem markov_alpha_schedFor {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ) (Q₂ : Query) {ε δ : ℝ} (hε : 0 < ε)
    (hab : ∑ y, abarFrom q w T {y} ≤ δ) :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q (schedFor Q₂ S) y), schedWeight w S
      ≤ δ / ε := by
  rw [le_div_iff₀ hε, Finset.sum_mul]
  calc ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q (schedFor Q₂ S) y), schedWeight w S * ε
      ≤ ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q (schedFor Q₂ S) y),
          schedWeight w S * ∑ y, alphaAt q (schedFor Q₂ S) y :=
        Finset.sum_le_sum fun S hS =>
          mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hS).2.le (schedWeight_nonneg w hw S)
    _ ≤ ∑ S : Fin T → Edge n, schedWeight w S * ∑ y, alphaAt q (schedFor Q₂ S) y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
          mul_nonneg (schedWeight_nonneg w hw S) (Finset.sum_nonneg fun y _ => alphaAt_nonneg _ y)
    _ = ∑ y, abarFrom q w T {y} := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => sum_schedWeight_alphaAt w T Q₂ y
    _ ≤ δ := hab

/-! ## The quenched strong 2-design on a good schedule -/

/-- A schedule with small voter bounds for `S` and `S^rev` and `R ≥ sameTypeCount n q ε` windows has measurable
error at most `ε`. -/
theorem measErrLe_of_goodL [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {L R : ℕ} (S : Fin L → Edge n) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hα : ∑ y, alphaAt q S y ≤ ε) (hα' : ∑ y, alphaAt q (rev S) y ≤ ε)
    (hW : HasWindows S R IsWindow) (hR : sameTypeCount n q ε ≤ R) : MeasErrLe (q := q) S ε := by
  refine measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => ?_
  by_cases hQ : Q₁.forward = Q₂.forward
  · exact sameTypeWindows n q L R S ε hn hq h0 h1 hW hR Q₁ Q₂ hQ α x
  · refine (advantage_le_sum_alphaAt hq hn S Q₁ Q₂ hQ α x).trans ?_
    cases Q₂ <;> first | exact hα | exact hα'

theorem measErrLe_mono {L : ℕ} {S : Fin L → Edge n} {ε ε' : ℝ} (h : MeasErrLe (q := q) S ε) (hle : ε ≤ ε') :
    MeasErrLe (q := q) S ε' :=
  fun Q₁ Q₂ α κ Ω _ _ _ _ _ c => (h Q₁ Q₂ α κ Ω c).trans hle

/-- `MeasErrLe S ε` gives strong 2-error at most `ε₂` and `m(ν_S) ≤ ε_m` at any `ε₂, ε_m ≥ ε`. -/
theorem k2_of_measErrLe {L : ℕ} {S : Fin L → Edge n} {ε ε₂ εm : ℝ} (h : MeasErrLe (q := q) S ε)
    (h2 : ε ≤ ε₂) (hm : ε ≤ εm) : SErrLe (lawAvg (q := q) S) 2 ε₂ ∧ MErrLe (q := q) S εm :=
  ⟨sErrLe_two_of_measErrLe (measErrLe_mono h h2), mErrLe_of_measErrLe (measErrLe_mono h hm)⟩

/-- On a good schedule: `s_2(ν_S) ≤ ε₂` and `m(ν_S) ≤ ε_m` for `ε ≤ ε₂`, `ε ≤ ε_m`. -/
theorem k2_of_goodL [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {L R : ℕ} (S : Fin L → Edge n) {ε ε₂ εm : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hα : ∑ y, alphaAt q S y ≤ ε) (hα' : ∑ y, alphaAt q (rev S) y ≤ ε)
    (hW : HasWindows S R IsWindow) (hR : sameTypeCount n q ε ≤ R) (h2 : ε ≤ ε₂) (hm : ε ≤ εm) :
    SErrLe (lawAvg (q := q) S) 2 ε₂ ∧ MErrLe (q := q) S εm :=
  k2_of_measErrLe (measErrLe_of_goodL hq hn S h0 h1 hα hα' hW hR) h2 hm

/-! ## The uniform weight -/

theorem unif_nonneg (n : ℕ) : 0 ≤ 1 / ((n : ℝ) * (n - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    have h2 : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity

theorem sum_unif_eq_one (hn : 2 ≤ n) : ∑ _e : Edge n, 1 / ((n : ℝ) * (n - 1)) = 1 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [Finset.sum_const, Finset.card_univ, card_edge, nsmul_eq_mul]
  have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * (n - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  rw [this]
  field_simp

/-! ## The annealed voter bound for uniform pairs -/

/-- `T ≥ randMixedTime n q (2/(n(n − 1))) δ` gives `∑_y ᾱ_y(T) ≤ δ` for i.i.d. uniform ordered pairs (the core of
`theoremUSparsestTau`, `Designs/TwoCopies/WeightFunction/WeightRandomEdges.lean`). -/
theorem sum_abar_uniform_le (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ}
    (hw : w = fun _ => 1 / ((n : ℝ) * (n - 1))) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {T : ℕ}
    (hT : randMixedTime n q (2 / ((n : ℝ) * (n - 1))) δ ≤ T) :
    ∑ y, abarFrom q w T {y} ≤ δ := by
  subst hw
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnn : 0 < (n : ℝ) * (n - 1) := by nlinarith
  have hq1 : (1 : ℝ) < (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hw0 : ∀ e : Edge n, 0 ≤ (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) e := fun _ => unif_nonneg n
  have hw1 : ∑ e : Edge n, (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) e = 1 := sum_unif_eq_one hn
  have hchat : (0 : ℝ) < 2 / ((n : ℝ) * (n - 1)) := by positivity
  have hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → 2 / ((n : ℝ) * (n - 1)) * (A.card * (n - A.card : ℝ)) ≤
      cutW (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) A := by
    intro A _
    rw [cutW_uniform]
    exact le_of_eq (by ring)
  have hs : IsSampling (⊤ : SimpleGraph (Fin n)) (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) :=
    ⟨hw0, hw1, fun e _ => (SimpleGraph.top_adj _ _).2 e.2⟩
  have hκ := lemmaBa n q ⊤ _ _ hq hn hs hchat.le hcut
  have hvol : ∀ o, volW (⊤ : SimpleGraph (Fin n)) 1 o ≤ (n : ℝ) := fun o => by
    simp [volW, kWt]
  obtain ⟨hr, hbar⟩ := theoremU_aux n q ⊤ _ 1 n _ hq hn SimpleGraph.connected_top hs le_rfl hq1 hvol hκ
  have hc := cU_pos q 1 hq1
  have hm0 := m0U_pos q 1 hq1
  have hκpos : 0 < kappaA n q (2 / ((n : ℝ) * (n - 1))) := by
    unfold kappaA; positivity
  set x' := cU q 1 * kappaA n q (2 / ((n : ℝ) * (n - 1))) with hx'
  have hx0 : 0 < x' := mul_pos hc hκpos
  have hx1 : x' ≤ 1 := by linarith
  have hT0 := (sparsestTau_le_randMixedTime hq hn hchat hδ hδ1).trans hT
  have hT' : ((0 : ℕ) : ℝ) * Real.log 1 + 2 * Real.log n + Real.log (n / δ) ≤ x' * T := by
    have := (div_le_iff₀ hx0).1 hT0
    simp only [Nat.cast_zero, zero_mul, zero_add]
    linarith
  calc ∑ y, abarFrom q (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) T {y}
      ≤ ∑ _y : Fin n, (n : ℝ) ^ 2 * (1 : ℝ) ^ (0 : ℕ) * (1 - x') ^ T :=
        Finset.sum_le_sum fun y _ => by simpa using hbar T {y}
    _ = (n : ℝ) * ((n : ℝ) ^ 2 * (1 : ℝ) ^ (0 : ℕ) * (1 - x') ^ T) := by simp
    _ ≤ δ := tail_le hn0 hn0 one_pos 0 hx0 hx1 hδ T hT'

/-! ## Markov's inequality for uniform pairs -/

/-- Markov's inequality for `∑_y α_y(S)` under i.i.d. uniform pairs. -/
theorem markov_alpha {w : Edge n → ℝ} (hw : w = fun _ => 1 / ((n : ℝ) * (n - 1))) (T : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hab : ∑ y, abarFrom q w T {y} ≤ δ) :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q S y), schedWeight w S ≤ δ / ε :=
  markov_alpha_schedFor (fun _ => hw ▸ unif_nonneg n) T .adj hε hab

/-- Markov's inequality for `∑_y α_y(S^rev)` under i.i.d. uniform pairs. -/
theorem markov_alpha_rev {w : Edge n → ℝ} (hw : w = fun _ => 1 / ((n : ℝ) * (n - 1))) (T : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hab : ∑ y, abarFrom q w T {y} ≤ δ) :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q (rev S) y), schedWeight w S ≤ δ / ε :=
  markov_alpha_schedFor (fun _ => hw ▸ unif_nonneg n) T .fwd hε hab

/-- The weight of the schedules with `∑_y α_y(S) > ε` or `∑_y α_y(S^rev) > ε` is at most `2δ/ε`. -/
theorem markov_alpha_either {w : Edge n → ℝ} (hw : w = fun _ => 1 / ((n : ℝ) * (n - 1))) (T : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hab : ∑ y, abarFrom q w T {y} ≤ δ) :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q S y ∨ ε < ∑ y, alphaAt q (rev S) y),
      schedWeight w S ≤ 2 * (δ / ε) := by
  have hw0 : ∀ e, 0 ≤ w e := fun _ => hw ▸ unif_nonneg n
  rw [Finset.filter_or]
  have h := Finset.sum_union_inter (s₁ := univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q S y))
    (s₂ := univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q (rev S) y)) (f := schedWeight w)
  have hi : 0 ≤ ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q S y) ∩
      univ.filter (fun S : Fin T → Edge n => ε < ∑ y, alphaAt q (rev S) y), schedWeight w S :=
    Finset.sum_nonneg fun S _ => schedWeight_nonneg w hw0 S
  have h1 := markov_alpha (q := q) hw T hε hab
  have h2 := markov_alpha_rev (q := q) hw T hε hab
  linarith

end StrongKDesign
