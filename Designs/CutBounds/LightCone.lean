import Designs.CutBounds.OneCut
import Designs.Graphs.EdgeWeight
import Designs.KCopies.Step4PairsAreRare.TwoDesign
import Designs.Model.Compose
import Designs.Model.RandomSchedule
import Designs.TwoCopies.Criteria.InfluenceDecay
import Designs.TwoCopies.Criteria.MixedLower
import Designs.TwoCopies.Criteria.OperatorInfluence
import Designs.TwoCopies.Criteria.RandomEdgePowers
import Designs.TwoCopies.VoterReduction.LightConeProof

/-!
# Lower bound from the distance between two sites, for random edges

`T` i.i.d. Haar two-site gates on random edges of a graph `G` cannot have small `(1, 1)` parallel error
(`ParErrLe _ 1 1 ε`, `ε ≤ 1/4`) before a one-site operator has spread across the graph.

## The test

Fix two sites `x, y`. The test applies `U ⊗ Ū` to `|P⟩⟩ / q^{n/2}`, where `P` is a Pauli string that is nontrivial at
`x` only, and measures the result `|U P U†⟩⟩ / q^{n/2}` in the Bell basis `|P_s⟩⟩ / q^{n/2}`; it accepts if the string
`s` is trivial at `y` (`bellTest`). There is no reference system.

* For Haar `U` it accepts with probability `(q^{2(n-1)} - 1)/(q^{2n} - 1) ≤ 1/q²`.
* For the random circuit it accepts with probability `1 - Pr[y ∈ D_T]`, where `D_0 = {x}` and `D_t` is the annealed
  voter chain `annVoter q w`: a gate with exactly one site in `D` adds both its sites with probability `q²/(q² + 1)`
  and removes both otherwise. The operator `U P U†` meets the gates in the opposite order to `U† P U`, and exchanging
  the order of the gates exchanges the start and the target of the chain (`voterInfluence_rev`).

So `Pr[y ∈ D_T] ≥ 1 - 1/q² - ε ≥ 1/2` (`one_sub_le_hit`, `half_le_hit`).

## Growth of the chain

One gate turns `D` into a subset of `lcStep e D`, which adds both sites of `e` if one of them is in `D`. Let `λ ≥ 1` and
`φ(D) = ∑_{z ∈ D} λ^{dist(x, z)}`. If the total weight of the ordered pairs at every site is at most `r`, one random
gate multiplies the expectation of `φ` by at most `1 + r λ`. Hence `Pr[y ∈ D_T] λ^{dist(x, y)} ≤ exp(r λ T)`. For
uniformly random edges of a graph with `E` edges and maximum degree `d`, `r = d/E`.

## Main results

* `one_sub_le_hit`: `1 - 1/q² - ε ≤ Pr[y ∈ D_T]` for every error bound `ε`.
* `cone_lower_general`: `(1 - 1/q² - ε) λ^{dist(x, y)} ≤ exp(d λ T / E)`, for every `λ ≥ 1` and every `ε`.
* `cone_lower_dist`: `ε ≤ 1/4` implies `T ≥ (log 2 / 4) (E/d) dist(x, y)`, with no additive constant.
* `cone_lower_dist_exp`: `ε ≤ 1/4` implies `T ≥ (E/(e d)) (dist(x, y) - log 2)`.
* `cone_lower_diam_quarter`, `cone_lower_diam_exp`: the same with the diameter of `G`; `cone_lower_diam` has the
  constant `log 2 / 8`.
* `diam_add_log_le`: together with the one-site cut, `E (diam G + log (1/θ)) ≤ 10 d T₂` on at least three sites, if `T₂`
  gates have parallel error at most `θ ≤ 1/4` in all sectors of order at most 2; `mc_lower` has the constant `36`.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.ConeLower

open StrongDesign
open StrongDesign.MixedLower (pc sum_pc_smul trivialOn re_trace_effect_proj_sum)

variable {n q : ℕ}

/-! ## The test -/

section Test

variable [NeZero q]

/-- `U ⊗ Ū` maps the Bell vector of `P_{s₀}` to the vector of `U P_{s₀} U†`. -/
theorem kron_star_mulVec_bellA (s₀ : PString n q) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (U ⊗ₖ U.map star) *ᵥ bellA s₀ = ∑ s, pc (tw2 s₀ U) s • bellA s := by
  funext z
  have h1 : tw2 s₀ U z.1 z.2 = ∑ s, pc (tw2 s₀ U) s * pauli s z.1 z.2 := by
    have h := congrFun (congrFun (sum_pc_smul (tw2 s₀ U)) z.1) z.2
    rw [← h, Matrix.sum_apply]
    rfl
  have h2 : tw2 s₀ U z.1 z.2 =
      ∑ w : Reg n q × Reg n q, U z.1 w.1 * star (U z.2 w.2) * pauli s₀ w.1 w.2 := by
    rw [tw2, Matrix.mul_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply]
    ring
  calc ((U ⊗ₖ U.map star) *ᵥ bellA s₀) z
      = ∑ w : Reg n q × Reg n q, U z.1 w.1 * star (U z.2 w.2) * (pauli s₀ w.1 w.2 / cc n q) := rfl
    _ = (∑ w : Reg n q × Reg n q, U z.1 w.1 * star (U z.2 w.2) * pauli s₀ w.1 w.2) / cc n q := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => (mul_div_assoc _ _ _).symm
    _ = (∑ s, pc (tw2 s₀ U) s * pauli s z.1 z.2) / cc n q := by rw [← h2, h1]
    _ = (∑ s, pc (tw2 s₀ U) s • bellA s) z := by
        rw [Finset.sum_div, Finset.sum_apply]
        exact Finset.sum_congr rfl fun s _ => mul_div_assoc _ _ _

/-- The Bell vector of `P_{s₀}`, with a trivial reference, is a state. -/
theorem bellState_mem (s₀ : PString n q) :
    proj (bellA s₀) ⊗ₖ (1 : Matrix Unit Unit ℂ) ∈ Rqc.stateSet ((Reg n q × Reg n q) × Unit) :=
  ⟨(proj_posSemidef _).kronecker PosSemidef.one, by
    rw [trace_kronecker, proj_trace, sum_bellA_self, trace_one]
    simp⟩

/-- The test: input the Bell vector of `P_{s₀}` on the two copies, Bell measurement, outcome `true` if the label is in
`A`. -/
def bellTest (s₀ : PString n q) (A : Finset (PString n q)) : ParTest n q 1 1 Unit Bool :=
  pairTest (effect bellA A) (effect_posSemidef bellA A) (one_sub_effect_posSemidef orth_bellA A)
    (proj (bellA s₀) ⊗ₖ (1 : Matrix Unit Unit ℂ)) (bellState_mem s₀)

/-- **Outcome probability of the test**: the weight of `U P_{s₀} U†` on the strings in `A`. -/
theorem parProb_bellTest (s₀ : PString n q) (A : Finset (PString n q)) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    parProb (bellTest s₀ A) U true = ∑ s ∈ A, ‖pc (tw2 s₀ U) s‖ ^ 2 := by
  have h : ∀ W : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ,
      ((effect bellA A ⊗ₖ (1 : Matrix Unit Unit ℂ)) * ((W ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (proj (bellA s₀) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (W ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ)).trace =
        (effect bellA A * proj (W *ᵥ bellA s₀)).trace := by
    intro W
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      conj_proj, trace_kronecker]
    simp
  refine (parProb_pairTest_true _ _ _ _ (bellState_mem s₀) U).trans ?_
  rw [h, kron_star_mulVec_bellA]
  exact re_trace_effect_proj_sum orth_bellA A _

end Test

/-- **The chain must reach every site.** If the `(1, 1)` error of `T` i.i.d. gates on edges drawn from `w` is at most
`ε`, then the voter chain started at `{x}` contains `y` after `T` steps with probability at least `1 - 1/q² - ε`. -/
theorem one_sub_le_hit (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ}
    (hε : ParErrLe (iidLawW n q w T) 1 1 ε) (x y : Fin n) :
    1 - 1 / (q : ℝ) ^ 2 - ε ≤ ∑ D, (annVoter q w ^ T) {x} D * if y ∈ D then 1 else 0 := by
  have : NeZero q := ⟨by omega⟩
  have hn : 1 ≤ n := Fin.pos x
  set X := iidSchedule w hw0 hw1 T
  obtain ⟨a, ha, h⟩ := influence_lower_set (n := n) hq hn
  obtain ⟨s₀, e, hacc, hadv⟩ := h X .fwd .conj (by simp [Query.forward]) x {y}
  simp only [reduceCtorEq, or_false, ↓reduceIte, Finset.sum_singleton, Finset.card_singleton, mul_one] at hacc hadv
  rw [X.rev.influence_eq_voterInfluence hq ha x y, voterInfluence_rev hq] at hadv
  -- the advantage is an error of the test
  set t := bellTest s₀ (trivialOn q {y})
  have hpt : ∀ U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ), accept .fwd .conj e U = parProb t U true :=
    fun U hU => (hacc U hU).trans (parProb_bellTest s₀ _ U).symm
  have hle : X.advantage .fwd .conj e ≤ ε := by
    have h1 : X.mean (fun S => ∫ g, accept .fwd .conj e (circuit S.get g) ∂gateMeasure q S.length) =
        iidLawW n q w T fun U => parProb t U true := by
      rw [← randLaw_iidSchedule w hw0 hw1 T]
      refine congrArg X.mean (funext fun S => ?_)
      show _ = ∫ g, parProb t (circuit S.get g) true ∂gateMeasure q S.length
      exact integral_congr_ae (Filter.Eventually.of_forall fun g => hpt _ (circuit_mem_unitary S.get g))
    have h2 : ∫ U, accept .fwd .conj e (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) =
        haarLaw fun U => parProb t U true :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => hpt _ U.2)
    unfold RandomSchedule.advantage
    rw [h1, h2, iidLawW_parProb, haarLaw_parProb, ← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
    exact (abs_true_le_parErr hw1 t T).trans (hε Unit Bool t)
  -- the influence is a hitting probability of the annealed chain
  have hhit : X.voterInfluence q y x = ∑ D, (annVoter q w ^ T) {x} D * if y ∈ D then 1 else 0 := by
    change ∑ S : Fin T → Edge n, schedWeight w S * Coins.ex q (List.ofFn S) {x} (fun D => if y ∈ D then 1 else 0) = _
    rw [← sum_schedWeight_voterKernel q w T]
    simp only [Coins.ex_ofFn_eq, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun S _ => (mul_assoc _ _ _).symm
  rw [hhit] at hadv
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hN : 1 < (q : ℝ) ^ (2 * n) := one_lt_pow₀ hq1 (by omega)
  have hQ : 1 / (q : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hq1.le) (by positivity)
  have hd0 : 0 < 1 - 1 / (q : ℝ) ^ (2 * n) := sub_pos.2 ((div_lt_one (by linarith)).2 hN)
  have hd1 : 1 - 1 / (q : ℝ) ^ (2 * n) ≤ 1 := sub_le_self _ (by positivity)
  have hdiv := le_div_self (sub_nonneg.2 hQ) hd0 hd1
  linarith

/-- An error at most `1/4` forces the chain started at `{x}` to contain `y` with probability at least `1/2`. -/
theorem half_le_hit (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ}
    (hε4 : ε ≤ 1 / 4) (hε : ParErrLe (iidLawW n q w T) 1 1 ε) (x y : Fin n) :
    1 / 2 ≤ ∑ D, (annVoter q w ^ T) {x} D * if y ∈ D then 1 else 0 := by
  have h := one_sub_le_hit hq hw0 hw1 hε x y
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  linarith

/-! ## Growth of the chain -/

/-- One gate of the voter model stays inside one step of the light cone. -/
theorem step_subset_lcStep (V : Finset (Fin n)) (e : Edge n) (β : Bool) : Coins.step V e β ⊆ lcStep e V := by
  intro x hx
  rw [mem_lcStep]
  by_cases h : IsConflict V e
  · cases β
    · rw [Coins.step_false h] at hx
      exact Or.inl (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    · rw [Coins.step_true h, Finset.mem_insert, Finset.mem_insert] at hx
      rcases h with ⟨h1, -⟩ | ⟨-, h1⟩ <;> tauto
  · rw [Coins.step_of_not_conflict h] at hx
    exact Or.inl hx

/-- One step of the annealed chain raises a monotone function at most as much as one step of the light cone. -/
theorem annVoter_apply_le_lcStep {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) {Ψ : Finset (Fin n) → ℝ} (hΨ : Monotone Ψ)
    (V : Finset (Fin n)) : ∑ D, annVoter q w V D * Ψ D ≤ ∑ e, w e * Ψ (lcStep e V) := by
  rw [annVoter_apply_sum_step]
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw0 e)
  have h1 := mul_le_mul_of_nonneg_left (hΨ (step_subset_lcStep V e true)) (Coins.coefP_nonneg q)
  have h2 := mul_le_mul_of_nonneg_left (hΨ (step_subset_lcStep V e false)) (Coins.one_sub_coefP_nonneg q)
  linarith

/-- If `Ψ ≥ 0` and `Ψ D ≥ v` for every `D` that contains `y`, then `v` times the probability that the chain contains `y`
is at most the expectation of `Ψ`. -/
theorem hit_mul_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) {Ψ : Finset (Fin n) → ℝ} (h0 : ∀ D, 0 ≤ Ψ D) {y : Fin n}
    {v : ℝ} (hv : ∀ D, y ∈ D → v ≤ Ψ D) (T : ℕ) (V : Finset (Fin n)) :
    (∑ D, (annVoter q w ^ T) V D * if y ∈ D then 1 else 0) * v ≤ ∑ D, (annVoter q w ^ T) V D * Ψ D := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun D _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (annVoter_pow_nonneg hw0 T V D)
  split_ifs with hy
  · rw [one_mul]
    exact hv D hy
  · rw [zero_mul]
    exact h0 D

/-- One gate adds at most `lam` times the weight of the sites of the gate already in `C`. -/
theorem sum_lcStep_le {h : Fin n → ℝ} (h0 : ∀ z, 0 ≤ h z) {lam : ℝ} (hl : 0 ≤ lam) {e : Edge n}
    (h1 : h e.1.1 ≤ lam * h e.1.2) (h2 : h e.1.2 ≤ lam * h e.1.1) (C : Finset (Fin n)) :
    ∑ z ∈ lcStep e C, h z ≤
      ∑ z ∈ C, h z + lam * ∑ z ∈ C, h z * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) := by
  have hs : ∑ z ∈ C, h z * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) =
      (if e.1.1 ∈ C then h e.1.1 else 0) + if e.1.2 ∈ C then h e.1.2 else 0 := by
    simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq]
  rw [hs]
  have p1 := mul_nonneg hl (h0 e.1.1)
  have p2 := mul_nonneg hl (h0 e.1.2)
  by_cases c1 : e.1.1 ∈ C <;> by_cases c2 : e.1.2 ∈ C
  · rw [lcStep_pos (Or.inl c1), Finset.insert_eq_of_mem c2, Finset.insert_eq_of_mem c1]
    simp only [c1, c2, ite_true]
    linarith
  · rw [lcStep_pos (Or.inl c1), Finset.insert_eq_of_mem (Finset.mem_insert_of_mem c1), Finset.sum_insert c2]
    simp only [c1, c2, ite_true, ite_false]
    linarith
  · rw [lcStep_pos (Or.inr c2), Finset.insert_eq_of_mem c2, Finset.sum_insert c1]
    simp only [c1, c2, ite_true, ite_false]
    linarith
  · rw [lcStep_neg (by tauto)]
    simp [c1, c2]

/-- The expected weight of the chain grows by at most a factor `1 + r lam` per gate. -/
theorem annVoter_potential_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {h : Fin n → ℝ} (h0 : ∀ z, 0 ≤ h z) {lam r : ℝ} (hl : 0 ≤ lam)
    (hadj : ∀ e, w e ≠ 0 → h e.1.1 ≤ lam * h e.1.2 ∧ h e.1.2 ≤ lam * h e.1.1)
    (hr : ∀ z, ∑ e, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) ≤ r) (V : Finset (Fin n)) :
    ∑ D, annVoter q w V D * ∑ z ∈ D, h z ≤ (1 + r * lam) * ∑ z ∈ V, h z := by
  have hmono : Monotone fun D : Finset (Fin n) => ∑ z ∈ D, h z := fun A B hAB =>
    Finset.sum_le_sum_of_subset_of_nonneg hAB fun z _ _ => h0 z
  refine (annVoter_apply_le_lcStep (q := q) hw0 hmono V).trans ?_
  set Φ := ∑ z ∈ V, h z with hΦ
  calc ∑ e, w e * ∑ z ∈ lcStep e V, h z
      ≤ ∑ e, (w e * Φ + lam *
          ∑ z ∈ V, h z * (w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0))) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases he : w e = 0
        · simp [he]
        obtain ⟨a1, a2⟩ := hadj e he
        refine (mul_le_mul_of_nonneg_left (sum_lcStep_le h0 hl a1 a2 V) (hw0 e)).trans (le_of_eq ?_)
        have : ∑ z ∈ V, h z * (w e * ((if e.1.1 = z then (1 : ℝ) else 0) + if e.1.2 = z then 1 else 0)) =
            w e * ∑ z ∈ V, h z * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [this]
        ring
    _ = Φ + lam * ∑ z ∈ V, h z *
          ∑ e, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, ← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ Φ + lam * ∑ z ∈ V, h z * r := by
        have := Finset.sum_le_sum fun z (_ : z ∈ V) => mul_le_mul_of_nonneg_left (hr z) (h0 z)
        have := mul_le_mul_of_nonneg_left this hl
        linarith
    _ = (1 + r * lam) * Φ := by
        rw [← Finset.sum_mul, ← hΦ]
        ring

/-- **The chain spreads at a bounded speed.** If the ordered pairs at every site have total weight at most `r` and `w`
is supported on the edges of the connected graph `G`, then the chain started at `{x}` contains `y` after `T` gates with
probability at most `lam^{-dist(x, y)} exp(r lam T)`, for every `lam ≥ 1`. -/
theorem hit_mul_pow_dist_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hG : ∀ e, w e ≠ 0 → G.Adj e.1.1 e.1.2) {lam r : ℝ}
    (hl : 1 ≤ lam) (hr : ∀ z, ∑ e, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) ≤ r)
    (T : ℕ) (x y : Fin n) :
    (∑ D, (annVoter q w ^ T) {x} D * if y ∈ D then 1 else 0) * lam ^ G.dist x y ≤ Real.exp (r * lam * T) := by
  have hl0 : (0 : ℝ) ≤ lam := zero_le_one.trans hl
  have hstep : ∀ a b : Fin n, G.Adj a b → lam ^ G.dist x a ≤ lam * lam ^ G.dist x b := by
    intro a b hab
    rw [← pow_succ']
    refine pow_le_pow_right₀ hl ?_
    have h1 := hconn.dist_triangle (u := x) (v := b) (w := a)
    have h2 : G.dist b a = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hab.symm
    omega
  have hr0 : 0 ≤ r := by
    refine le_trans (Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) ?_) (hr x)
    split_ifs <;> norm_num
  have hpot := annVoter_pow_apply_le_mul (q := q) (F := fun D => ∑ z ∈ D, lam ^ G.dist x z)
    (by positivity : 0 ≤ 1 + r * lam) hw0
    (annVoter_potential_le hw0 hw1 (h := fun z => lam ^ G.dist x z) (fun z => by positivity) hl0
      (fun e he => ⟨hstep _ _ (hG e he), hstep _ _ (hG e he).symm⟩) hr) T {x}
  have hexp : (1 + r * lam) ^ T ≤ Real.exp (r * lam * T) := by
    have h1 : 1 + r * lam ≤ Real.exp (r * lam) := by
      have := Real.add_one_le_exp (r * lam)
      linarith
    calc (1 + r * lam) ^ T ≤ Real.exp (r * lam) ^ T := pow_le_pow_left₀ (by positivity) h1 T
      _ = Real.exp (r * lam * T) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hhit := hit_mul_le (q := q) hw0 (Ψ := fun D => ∑ z ∈ D, lam ^ G.dist x z)
    (fun D => Finset.sum_nonneg fun z _ => by positivity) (y := y) (v := lam ^ G.dist x y)
    (fun D hy => Finset.single_le_sum (f := fun z => lam ^ G.dist x z) (fun z _ => by positivity) hy) T {x}
  exact hhit.trans (hpot.trans (by simpa using hexp))

/-! ## Uniformly random edges of a graph -/

/-- In a graph of maximum degree `d` with `E` edges, a uniformly random edge contains a given site with probability at
most `d/E`. -/
theorem sum_reW_site_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {d : ℕ} (hd : MaxDegLe G d) (z : Fin n) :
    ∑ e, reW G e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) ≤ (d : ℝ) / reE G := by
  have hc : (0 : ℝ) ≤ 1 / (2 * (reE G : ℝ)) := by positivity
  have key : ∀ f g : Edge n → Fin n, (∀ e e' : Edge n, f e = f e' → g e = g e' → e = e') →
      (∀ e : Edge n, G.Adj e.1.1 e.1.2 → G.Adj (f e) (g e)) →
      ∑ e, reW G e * (if f e = z then 1 else 0) ≤ d * (1 / (2 * (reE G : ℝ))) := by
    intro f g hinj hadj
    have h1 : ∀ e, reW G e * (if f e = z then (1 : ℝ) else 0) =
        if G.Adj e.1.1 e.1.2 ∧ f e = z then 1 / (2 * (reE G : ℝ)) else 0 := by
      intro e
      unfold reW
      by_cases ha : G.Adj e.1.1 e.1.2 <;> by_cases hz : f e = z <;> simp [ha, hz]
    simp only [h1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hc
    refine Nat.cast_le.2 (le_trans (Finset.card_le_card_of_injOn g ?_ ?_) (hd z))
    · intro e he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
      have := hadj e he.1
      rwa [he.2] at this
    · intro e he e' he' hee
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
      exact hinj e e' (he.2.trans he'.2.symm) hee
  have k1 := key (fun e => e.1.1) (fun e => e.1.2) (fun e e' h h' => Subtype.ext (Prod.ext h h')) fun _ h => h
  have k2 := key (fun e => e.1.2) (fun e => e.1.1) (fun e e' h h' => Subtype.ext (Prod.ext h' h)) fun _ h => h.symm
  simp only [mul_add, Finset.sum_add_distrib]
  have : (d : ℝ) / reE G = d * (1 / (2 * (reE G : ℝ))) + d * (1 / (2 * (reE G : ℝ))) := by
    rcases eq_or_ne (reE G : ℝ) 0 with h | h
    · simp [h]
    · field_simp; ring
  rw [this]
  exact add_le_add k1 k2

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {d T : ℕ} {ε : ℝ}

/-- **Lower bound from a distance, general form.** For i.i.d. Haar gates on uniformly random edges of a connected graph
with `E` edges and maximum degree at most `d`, a `(1, 1)` error at most `ε` forces
`(1 - 1/q² - ε) lam^{dist(x, y)} ≤ exp(d lam T / E)` for all sites `x, y` and every `lam ≥ 1`. -/
theorem cone_lower_general (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) {lam : ℝ} (hl : 1 ≤ lam) (x y : Fin n) :
    (1 - 1 / (q : ℝ) ^ 2 - ε) * lam ^ G.dist x y ≤ Real.exp ((d : ℝ) / reE G * lam * T) := by
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hG : ∀ e, reW G e ≠ 0 → G.Adj e.1.1 e.1.2 := by
    intro e he
    by_contra h
    exact he (by simp [reW, h])
  exact (mul_le_mul_of_nonneg_right (one_sub_le_hit hq (reW_nonneg G) hw1 hε x y) (by positivity)).trans
    (hit_mul_pow_dist_le (reW_nonneg G) hw1 hconn hG hl (sum_reW_site_le G hd) T x y)

/-- Logarithmic form of `cone_lower_general` at `ε ≤ 1/4`. -/
theorem cone_lower_log (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) {lam : ℝ} (hl : 1 ≤ lam) (x y : Fin n) :
    (reE G : ℝ) * (G.dist x y * Real.log lam - Real.log 2) ≤ d * lam * T := by
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  have hl0 : 0 < lam := by linarith
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4 : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h1 := cone_lower_general hq hn hconn hd hε hl x y
  have hp : 0 < lam ^ G.dist x y := by positivity
  have h2 : 1 / 2 * lam ^ G.dist x y ≤ Real.exp ((d : ℝ) / reE G * lam * T) :=
    (mul_le_mul_of_nonneg_right (by linarith) hp.le).trans h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_exp, Real.log_mul (by norm_num) hp.ne', Real.log_pow, one_div, Real.log_inv] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hE.le
  have h5 : (reE G : ℝ) * ((d : ℝ) / reE G * lam * T) = d * lam * T := by field_simp
  rw [h5] at h4
  linarith

/-- **Lower bound from a distance at constant error**, without additive constant: `ε ≤ 1/4` implies
`T ≥ (log 2 / 4) (E/d) dist(x, y)`. -/
theorem cone_lower_dist (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) (x y : Fin n) :
    Real.log 2 / 4 * ((reE G : ℝ) / d) * G.dist x y ≤ T := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  rcases Nat.eq_zero_or_pos (G.dist x y) with hD | hD
  · rw [hD]; simp
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hDr : (1 : ℝ) ≤ G.dist x y := by exact_mod_cast hD
  have h := cone_lower_log hq hn hconn hd hε4 hε (lam := 4) (by norm_num) x y
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4] at h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE : (0 : ℝ) ≤ reE G := Nat.cast_nonneg _
  have h1 : (reE G : ℝ) * (G.dist x y * Real.log 2) ≤ d * 4 * T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hE) h
    have := mul_le_mul_of_nonneg_right hDr hlog.le
    linarith
  have h2 : Real.log 2 / 4 * ((reE G : ℝ) / d) * G.dist x y =
      (reE G : ℝ) * (G.dist x y * Real.log 2) / (d * 4) := by field_simp
  rw [h2, div_le_iff₀ (by positivity)]
  linarith

/-- The same with the better leading constant `1/e` and an additive constant: `ε ≤ 1/4` implies
`T ≥ (E/(e d)) (dist(x, y) - log 2)`. -/
theorem cone_lower_dist_exp (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) (x y : Fin n) :
    (reE G : ℝ) / (Real.exp 1 * d) * (G.dist x y - Real.log 2) ≤ T := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have h := cone_lower_log hq hn hconn hd hε4 hε (lam := Real.exp 1) (Real.one_le_exp (by norm_num)) x y
  rw [Real.log_exp, mul_one] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Lower bound from the diameter at constant error**: for a connected graph with `E` edges, maximum degree at most
`d` and diameter `D`, a `(1, 1)` error at most `ε ≤ 1/4` needs `T ≥ (log 2 / 4) (E/d) D` gates. -/
theorem cone_lower_diam_quarter (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) : Real.log 2 / 4 * ((reE G : ℝ) / d) * G.diam ≤ T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  rw [← hxy]
  exact cone_lower_dist hq hn hconn hd hε4 hε x y

/-- `cone_lower_diam_quarter` with the constant `log 2 / 8`. -/
theorem cone_lower_diam (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) : Real.log 2 / 8 * ((reE G : ℝ) / d) * G.diam ≤ T := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h0 : 0 ≤ Real.log 2 * (((reE G : ℝ) / d) * G.diam) := mul_nonneg hlog (by positivity)
  have h1 := cone_lower_diam_quarter hq hn hconn hd hε4 hε
  linarith

/-- Diameter form of `cone_lower_dist_exp`: `T ≥ (E/(e d)) (D - log 2)`. -/
theorem cone_lower_diam_exp (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) :
    (reE G : ℝ) / (Real.exp 1 * d) * (G.diam - Real.log 2) ≤ T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  rw [← hxy]
  exact cone_lower_dist_exp hq hn hconn hd hε4 hε x y

end StrongKDesign.ConeLower

namespace StrongKDesign

/-! ## The diameter and one site together -/

section CountLower

open StrongDesign

variable {n q : ℕ} {θ : ℝ}

/-- **Lower bound at `k = 2`** on at least three sites of maximum degree `d`: `E (diam G + log (1/θ)) ≤ 10 d T₂`. -/
theorem diam_add_log_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hn : 3 ≤ n) (hconn : G.Connected)
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (hθ4 : θ ≤ 1 / 4) {T₂ : ℕ}
    (h : AFwdLe (iidLawW n q (reW G) T₂) 2 θ) :
    (reE G : ℝ) * (G.diam + Real.log (1 / θ)) ≤ 10 * d * T₂ := by
  classical
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos (by omega) hconn
  let x : Fin n := ⟨0, by omega⟩
  have hT : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hdx : 0 < G.degree x := hconn.preconnected.degree_pos_of_nontrivial x
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hdx.trans_le (hdeg x)
  have hmd : MaxDegLe G d := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have h1 := ConeLower.cone_lower_diam_quarter hq (by omega) hconn hmd hθ4 (h 1 1 (by norm_num))
  have hl2 := Real.log_two_gt_d9
  norm_num at hl2
  have hcone : (reE G : ℝ) * G.diam ≤ 6 * d * T₂ := by
    have e : Real.log 2 / 4 * ((reE G : ℝ) / d) * G.diam = Real.log 2 * (reE G * G.diam) / (4 * d) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ (reE G : ℝ) * G.diam := by positivity
    have h3 := mul_le_mul_of_nonneg_right hl2.le h2
    linarith
  have hne : ({x} : Finset (Fin n)) ≠ Finset.univ := fun h => by
    have := congrArg Finset.card h
    simp at this
    omega
  have hbd : (SetChain.bd G {x}).card ≤ d := by
    refine le_trans ?_ (hdeg x)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      obtain ⟨hp1, -, hp3⟩ := SetChain.mem_bd.1 hp
      rw [Finset.mem_singleton] at hp1
      simpa [hp1] using hp3
    · intro p hp p' hp' hpp
      have h1 := Finset.mem_singleton.1 (SetChain.mem_bd.1 hp).1
      have h2 := Finset.mem_singleton.1 (SetChain.mem_bd.1 hp').1
      exact Prod.ext (h1.trans h2.symm) hpp
  have h4 := log_le_of_parErrLe hq hn (reW_nonneg G) (sum_reW (reE_pos (by omega) hconn))
    (Finset.singleton_nonempty x) hne hθ4 (h 2 0 (by norm_num))
  rw [cutW_reW_eq_bd] at h4
  have hcut : (reE G : ℝ) * Real.log (1 / θ) ≤ 4 * d * T₂ := by
    have hbd' : ((SetChain.bd G {x}).card : ℝ) ≤ d := by exact_mod_cast hbd
    calc (reE G : ℝ) * Real.log (1 / θ)
        ≤ reE G * (4 * (((SetChain.bd G {x}).card : ℝ) / reE G) * T₂) := mul_le_mul_of_nonneg_left h4 hE.le
      _ = 4 * ((SetChain.bd G {x}).card : ℝ) * T₂ := by field_simp
      _ ≤ _ := by gcongr
  have h0 : 0 ≤ (d : ℝ) * T₂ := mul_nonneg hd0.le hT
  linarith

/-- `diam_add_log_le` with the constant `36`. -/
theorem mc_lower {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hn : 3 ≤ n) (hconn : G.Connected)
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (hθ4 : θ ≤ 1 / 4) {T₂ : ℕ}
    (h : AFwdLe (iidLawW n q (reW G) T₂) 2 θ) :
    (reE G : ℝ) * (G.diam + Real.log (1 / θ)) ≤ 36 * d * T₂ := by
  have h1 := diam_add_log_le hq hn hconn hdeg hθ4 h
  have h0 : 0 ≤ (d : ℝ) * T₂ := by positivity
  linarith

end CountLower

end StrongKDesign
