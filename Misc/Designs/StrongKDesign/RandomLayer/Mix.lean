import Designs.Model.ChoiAdaptive
import Misc.Designs.StrongKDesign.Sandwich.Assembly2
import Designs.Model.AllToAllStatement

/-!
# Random-pairs layer: finite mixtures of schedule laws

Route A of `Notes/plans/RANDOM_LAYER_SCOUT.md` §1: the i.i.d. law of a random schedule is the finite mixture
`∑ᵢ wᵢ · lawAvg (S i)` of fixed-schedule laws. The strong error of a mixture is at most the error on a good set of
schedules plus the weight of the bad set, because the total variation distance is convex and at most `1`.

## Main definitions

* `unifW n`: the uniform weight `1 / (n (n − 1))` on the ordered pairs `Edge n` (defined in
  `Misc/Designs/StrongKDesign/AllToAllStatement.lean`).

## Main results

* `kProb_nonneg`: outcome probabilities of a `k`-query experiment are nonnegative, for every matrix `U`.
* `tv_le_one`: the total variation distance of two probability vectors is at most `1`.
* `tv_mix_le`: convexity of `tv` in its first argument under a finite mixture.
* `wordErr_lawAvg_le_one`: every word error of a fixed-schedule law is at most `1`.
* `sErrLe_mix`: if every good schedule has strong `k`-error `≤ ε` and the bad schedules have total weight `≤ p`,
  the mixture has strong `k`-error `≤ ε + p`.
-/

open Matrix MeasureTheory Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Outcome probabilities -/

section Prob

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

theorem queryStep_posSemidef (Q : Query) (U : Matrix (Reg n q) (Reg n q) ℂ)
    (K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ) {X : Matrix (Reg n q × α) (Reg n q × α) ℂ}
    (hX : X.PosSemidef) : (queryStep Q U K X).PosSemidef := by
  unfold queryStep krausApply
  exact (posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same (K i)).mul_mul_conjTranspose_same _

theorem foldl_queryStep_posSemidef (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ∀ (r : ℕ) (w : Word r) (K : Fin r → κ → Matrix (Reg n q × α) (Reg n q × α) ℂ)
      (ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ), ρ.PosSemidef →
      (Fin.foldl r (fun X j => queryStep (w j) U (K j) X) ρ).PosSemidef
  | 0, _, _, _, hρ => by simpa using hρ
  | r + 1, w, K, ρ, hρ => by
    rw [Fin.foldl_succ_last]
    exact queryStep_posSemidef _ _ _
      (foldl_queryStep_posSemidef U r (fun j => w j.castSucc) (fun j => K j.castSucc) ρ hρ)

/-- Outcome probabilities are nonnegative (for every matrix `U`, unitary or not). -/
theorem kProb_nonneg {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    0 ≤ kProb w c U o :=
  re_trace_mul_nonneg (c.M_psd o) (foldl_queryStep_posSemidef U r w c.K c.ρ c.ρ_psd)

end Prob

/-! ## Total variation -/

/-- The total variation distance of two probability vectors is at most `1`. -/
theorem tv_le_one {β : Type*} [Fintype β] {p h : β → ℝ} (hp0 : ∀ b, 0 ≤ p b) (hh0 : ∀ b, 0 ≤ h b)
    (hp1 : ∑ b, p b = 1) (hh1 : ∑ b, h b = 1) : tv p h ≤ 1 := by
  unfold tv
  have : ∑ b, |p b - h b| ≤ ∑ b, (p b + h b) :=
    sum_le_sum fun b _ => (abs_sub _ _).trans (by rw [abs_of_nonneg (hp0 b), abs_of_nonneg (hh0 b)])
  rw [sum_add_distrib, hp1, hh1] at this
  linarith

/-- Convexity of `tv` in the first argument: `tv (∑ᵢ wᵢ Pᵢ) H ≤ ∑ᵢ wᵢ tv Pᵢ H` for weights summing to `1`. -/
theorem tv_mix_le {ι β : Type*} [Fintype ι] [Fintype β] (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (P : ι → β → ℝ) (H : β → ℝ) : tv (fun b => ∑ i, w i * P i b) H ≤ ∑ i, w i * tv (P i) H := by
  unfold tv
  have e : ∀ b, (∑ i, w i * P i b) - H b = ∑ i, w i * (P i b - H b) := fun b => by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
  calc (1 / 2) * ∑ b, |(∑ i, w i * P i b) - H b|
      ≤ (1 / 2) * ∑ b, ∑ i, w i * |P i b - H b| := by
        gcongr with b
        rw [e]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
        rw [abs_mul, abs_of_nonneg (hw0 i)]
    _ = ∑ i, w i * ((1 / 2) * ∑ b, |P i b - H b|) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun b _ => by ring

/-! ## Word errors of fixed schedules -/

section Word

variable {α κ Ω : Type} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

theorem lawAvg_kProb_nonneg {L : ℕ} (S : Fin L → Edge n) {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (o : Ω) :
    0 ≤ lawAvg (q := q) S fun U => kProb w c U o :=
  integral_nonneg fun _ => kProb_nonneg w c _ o

theorem sum_lawAvg_kProb {L : ℕ} (S : Fin L → Edge n) {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) :
    ∑ o, lawAvg (q := q) S (fun U => kProb w c U o) = 1 := by
  rw [← lawAvg_sum S univ (f := fun o U => kProb w c U o) fun o _ => continuous_kProb w c continuous_id o]
  unfold lawAvg
  simp_rw [sum_kProb w c (circuit_mem_unitary S _)]
  simp

theorem haarLaw_kProb_nonneg {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (o : Ω) :
    0 ≤ haarLaw (n := n) (q := q) fun U => kProb w c U o :=
  integral_nonneg fun _ => kProb_nonneg w c _ o

theorem sum_haarLaw_kProb {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) :
    ∑ o, haarLaw (n := n) (q := q) (fun U => kProb w c U o) = 1 := by
  rw [← haarLaw_sum univ (f := fun o U => kProb w c U o) fun o _ => continuous_kProb w c continuous_id o]
  unfold haarLaw
  simp_rw [sum_kProb w c (Subtype.prop _)]
  simp

/-- Every word error of a fixed-schedule law is at most `1`. -/
theorem wordErr_lawAvg_le_one {L : ℕ} (S : Fin L → Edge n) {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) :
    wordErr (lawAvg (q := q) S) w c ≤ 1 :=
  tv_le_one (lawAvg_kProb_nonneg S w c) (haarLaw_kProb_nonneg w c) (sum_lawAvg_kProb S w c)
    (sum_haarLaw_kProb w c)

end Word

/-! ## Mixtures -/

/-- The strong error of a finite mixture of schedule laws: good schedules (`G i`) have strong `k`-error `≤ ε`, the
bad ones have total weight `≤ p`, and the mixture has strong `k`-error `≤ ε + p`. -/
theorem sErrLe_mix {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (S : ι → Σ L, Fin L → Edge n) (G : ι → Prop) [DecidablePred G] {k : ℕ} {ε p : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ i, G i → SErrLe (lawAvg (q := q) (S i).2) k ε)
    (hB : ∑ i ∈ univ.filter (¬ G ·), w i ≤ p) :
    SErrLe (fun f => ∑ i, w i * lawAvg (q := q) (S i).2 f) k (ε + p) := by
  intro r _ wd α κ Ω _ _ _ _ _ c
  unfold wordErr
  refine (tv_mix_le w hw0 hw1 (fun i o => lawAvg (q := q) (S i).2 fun U => kProb wd c U o) _).trans ?_
  have hi : ∀ i, w i * tv (fun o => lawAvg (q := q) (S i).2 fun U => kProb wd c U o)
      (fun o => haarLaw fun U => kProb wd c U o) ≤ w i * ε + (if G i then 0 else w i) := fun i => by
    split_ifs with h
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (hG i h r (by assumption) wd α κ Ω c) (hw0 i)
    · have := wordErr_lawAvg_le_one (q := q) (S i).2 wd c
      unfold wordErr at this
      nlinarith [hw0 i]
  refine (sum_le_sum fun i _ => hi i).trans ?_
  have hf : ∑ i, (if G i then 0 else w i) = ∑ i ∈ univ.filter (¬ G ·), w i := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by by_cases h : G i <;> simp [h]
  rw [sum_add_distrib, ← sum_mul, hw1, one_mul, hf]
  linarith

end StrongKDesign
