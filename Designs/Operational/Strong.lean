import Designs.ApproxDesign.Equivalence
import Designs.ApproxDesign.Parallel
import Designs.ApproxDesign.StrongMono
import Designs.Model.RandomEdgeMeasure
import Designs.Model.RandomSchedule
import Designs.Model.WeakStatement
import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Designs.TwoCopies.VoterReduction.MixedUnitary
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw
import Results.Weak.Additive
import RqcLean.Channel.Dilation
import RqcLean.Probability.Integrable

/-!
# The operational definitions and the additive errors `SErrLe`, `WeakErrLe`

`Designs/ApproxDesign/{Statement, VariantStatement}.lean` define approximate designs by what an experimenter can
achieve, for an ensemble given by a measure `ν` on the unitary group. The proofs in `StrongKDesign` use an expectation
functional `μ : Avg n q` and the errors `SErrLe μ k ε` (adaptive experiments, any queries) and `WeakErrLe μ k ε` (all
queries to `U`, made in parallel). This file relates the two for `measureLaw ν`, the functional `f ↦ ∫ f dν`, and for
the laws of random circuits (`Results/Definitions/Laws.lean`).

## Averages

* `integral_circuitLaw`, `integral_randomEdgeLaw`, `integral_scheduleLaw`: for continuous `f` the integral over the law
  is `lawAvg S f`, `iidLawW n q w T f` and `randLaw q X f`. All three laws are probability measures.
* `scheduleLaw_fixed`, `scheduleLaw_iidSchedule`: a fixed schedule gives `circuitLaw`, independent edges give
  `randomEdgeLaw`. `measureLaw_matchingSchedule`: random matchings give `matchLaw`.

## Strong designs

* `Experiment.toKComb`, `ofKComb`: an `Experiment` with `t` queries is the same as a word of length `t` with a `KComb`.
  All the identities between their probabilities hold by `rfl`.
* `isStrongDesign_iff_sErrLe`: `IsStrongDesign ν k ε ↔ SErrLe (measureLaw ν) k ε`, for every probability measure `ν` and
  every `k`, with the same `ε`. `isStrongDesign_scheduleLaw_iff`, `isStrongDesign_circuitLaw_iff_sErrLe`,
  `isStrongDesign_randomEdgeLaw_iff`, `isStrongDesign_matchingSchedule_iff` are the cases of random circuits.
* `IsStrongRelativeDesign.isStrongDesign`: strong relative error `ε` implies additive error `ε / 2`.

## Weak designs

`IsWeakDesign` allows adaptive experiments, `WeakErrLe` only parallel ones.

* `isWeakDesign_iff_wordErrLe`: `IsWeakDesign ν k ε` is the bound `WordErrLe` for the word `U, …, U` of length `k`.
* `weakErrLe_of_isWeakDesign`: `IsWeakDesign ν k ε` implies `WeakErrLe (measureLaw ν) k ε`, with the same `ε`. So a
  lower bound that assumes `WeakErrLe` holds for `IsWeakDesign`.
* The converse is false for general ensembles, even if `ε` is replaced by a larger bound that does not depend on the
  dimension `d`. Example for `k = 2` (not formalized): draw a random unit vector `ψ` orthogonal to `e₀`, let `U`
  exchange `e₀` and `ψ`, and let `U` be Haar random on their orthogonal complement. Two queries in sequence map `e₀` to
  itself, which has probability `O(1/d)` under Haar. Two parallel queries see a difference of order at most `d^{-1/2}`,
  because `ψ` is independent of their input.
* Hence an upper bound on `WeakErrLe` does not give `IsWeakDesign`. An upper bound on `SErrLe` does, with the same `ε`
  (`IsStrongDesign.isWeakDesign`), and so does a relative error `ε`, with `ε / 2` (`IsRelativeDesign.isWeakDesign`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q L : ℕ}

/-! ## The laws of random circuits -/

/-- The circuit as an element of the unitary group. -/
def circuitUnitary (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q)) : UG (Reg n q) :=
  ⟨circuit S g, circuit_mem_unitary S g⟩

theorem continuous_circuitUnitary (S : Fin L → Edge n) : Continuous (circuitUnitary (q := q) S) :=
  (continuous_circuit S).subtype_mk _

theorem circuitLaw_eq_map (S : Fin L → Edge n) :
    circuitLaw q S = (gateMeasure q L).map (circuitUnitary S) := by
  have he : MeasurableEmbedding (Subtype.val : UG (Reg n q) → Matrix (Reg n q) (Reg n q) ℂ) :=
    MeasurableEmbedding.subtype_coe (isClosed_unitary (R := Matrix (Reg n q) (Reg n q) ℂ)).measurableSet
  have h : (gateMeasure q L).map (circuit S) = ((gateMeasure q L).map (circuitUnitary S)).map Subtype.val := by
    rw [Measure.map_map measurable_subtype_coe (continuous_circuitUnitary S).measurable]
    rfl
  rw [circuitLaw, h, he.comap_map]

instance instIsProbabilityMeasureCircuitLaw (S : Fin L → Edge n) : IsProbabilityMeasure (circuitLaw q S) := by
  rw [circuitLaw_eq_map]
  constructor
  rw [Measure.map_apply (continuous_circuitUnitary S).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]

instance instIsProbabilityMeasureScheduleLaw (X : RandomSchedule n) : IsProbabilityMeasure (scheduleLaw q X) := by
  constructor
  simp only [scheduleLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => X.prob_nonneg ω, X.sum_prob, ENNReal.ofReal_one]

theorem isProbabilityMeasure_randomEdgeLaw {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    IsProbabilityMeasure (randomEdgeLaw q w T) := by
  constructor
  simp only [randomEdgeLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => schedWeight_nonneg w hw S, sum_schedWeight w T hw1, ENNReal.ofReal_one]

/-! ### Special cases of random schedules -/

theorem circuitLaw_comp_cast {L L' : ℕ} (h : L = L') (S : Fin L' → Edge n) :
    circuitLaw q (S ∘ Fin.cast h) = circuitLaw q S := by
  subst h
  rfl

theorem circuitLaw_get_ofFn (S : Fin L → Edge n) : circuitLaw q (List.ofFn S).get = circuitLaw q S := by
  have h : (List.ofFn S).get = S ∘ Fin.cast (List.length_ofFn) := by
    funext i
    exact List.get_ofFn _ _
  rw [h, circuitLaw_comp_cast]

/-- The law of the deterministic schedule `l`, a list of edges. -/
theorem scheduleLaw_fixed_list (l : List (Edge n)) : scheduleLaw q (RandomSchedule.fixed l) = circuitLaw q l.get := by
  show ∑ _ω : Unit, ENNReal.ofReal 1 • circuitLaw q l.get = _
  rw [Fintype.sum_unique, ENNReal.ofReal_one, one_smul]

/-- A deterministic schedule gives the law of the fixed circuit. -/
theorem scheduleLaw_fixed (S : Fin L → Edge n) :
    scheduleLaw q (RandomSchedule.fixed (List.ofFn S)) = circuitLaw q S := by
  rw [scheduleLaw_fixed_list, circuitLaw_get_ofFn]

/-- Independent edges drawn from `w` give the law of random edges. -/
theorem scheduleLaw_iidSchedule (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) :
    scheduleLaw q (iidSchedule w h0 h1 T) = randomEdgeLaw q w T := by
  show ∑ S : Fin T → Edge n, ENNReal.ofReal (schedWeight w S) • circuitLaw q (List.ofFn S).get = _
  simp only [circuitLaw_get_ofFn]
  rfl

/-! ### Averages -/

/-- An average over `circuitLaw q S` is an average over the gates. For real `f` the right side is `lawAvg S f`. -/
theorem integral_circuitLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Fin L → Edge n)
    {f : Matrix (Reg n q) (Reg n q) ℂ → E} (hf : Continuous f) :
    ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂circuitLaw q S = ∫ g, f (circuit S g) ∂gateMeasure q L := by
  rw [circuitLaw_eq_map]
  exact integral_map (continuous_circuitUnitary S).measurable.aemeasurable
    (hf.comp continuous_subtype_val).aestronglyMeasurable

/-- An average over `randomEdgeLaw q w T` is an average over the edges and the gates. -/
theorem integral_randomEdgeLaw {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ)
    {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂randomEdgeLaw q w T =
      ∑ S : Fin T → Edge n, schedWeight w S * ∫ g, f (circuit S g) ∂gateMeasure q T := by
  have hint : ∀ S : Fin T → Edge n, Integrable (fun U : UG (Reg n q) => f (U : Matrix (Reg n q) (Reg n q) ℂ))
      (circuitLaw q S) := fun S => Rqc.integrable_of_continuous _ (hf.comp continuous_subtype_val)
  rw [randomEdgeLaw, integral_finsetSum_measure fun S _ => (hint S).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (schedWeight_nonneg w hw S), smul_eq_mul, integral_circuitLaw S hf]

/-- An average over `scheduleLaw q X` is an average over the schedule and the gates. -/
theorem integral_scheduleLaw (X : RandomSchedule n) {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂scheduleLaw q X =
      ∑ ω, X.prob ω * ∫ g, f (circuit (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length := by
  have hint : ∀ ω, Integrable (fun U : UG (Reg n q) => f (U : Matrix (Reg n q) (Reg n q) ℂ))
      (circuitLaw q (X.sched ω).get) := fun ω => Rqc.integrable_of_continuous _ (hf.comp continuous_subtype_val)
  rw [scheduleLaw, integral_finsetSum_measure fun ω _ => (hint ω).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (X.prob_nonneg ω), smul_eq_mul, integral_circuitLaw _ hf]

/-! ## The expectation functional of a measure -/

/-- The expectation functional `f ↦ ∫ f dν` of a measure `ν` on the unitary group of the register. -/
def measureLaw (ν : Measure (UG (Reg n q))) : Avg n q :=
  fun f => ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν

theorem measureLaw_haar : measureLaw (haar (Reg n q)) = haarLaw := rfl

theorem measureLaw_circuitLaw (S : Fin L → Edge n) {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    measureLaw (circuitLaw q S) f = lawAvg (q := q) S f :=
  integral_circuitLaw S hf

theorem measureLaw_randomEdgeLaw {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ)
    {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    measureLaw (randomEdgeLaw q w T) f = iidLawW n q w T f :=
  integral_randomEdgeLaw hw T hf

theorem measureLaw_scheduleLaw (X : RandomSchedule n) {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    measureLaw (scheduleLaw q X) f = randLaw q X f :=
  integral_scheduleLaw X hf

/-- The averages over `T` independent random matchings. -/
theorem measureLaw_matchingSchedule (T : ℕ) {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    measureLaw (scheduleLaw q (matchingSchedule n T)) f = matchLaw n q T f := by
  rw [measureLaw_scheduleLaw _ hf, randLaw_matchingSchedule]

/-! ## Experiments and combs -/

section Comb

variable {t : ℕ}

/-- The comb of an experiment on the register. Its word is `x.query`. -/
abbrev Experiment.toKComb (x : Experiment (Reg n q) t) : KComb n q t x.Memory x.Kraus x.Outcome where
  ρ := x.ρ
  ρ_psd := x.ρ_psd
  ρ_trace := x.ρ_trace
  K := x.K
  K_tp := x.K_sum
  M := x.M
  M_psd := x.M_psd
  M_sum := x.M_sum

theorem Experiment.run_eq_kOutput (x : Experiment (Reg n q) t) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    x.run U = kOutput x.query x.toKComb U := rfl

theorem Experiment.prob_eq_kProb (x : Experiment (Reg n q) t) (ν : Measure (UG (Reg n q))) (o : x.Outcome) :
    x.prob ν o = measureLaw ν fun U => kProb x.query x.toKComb U o := rfl

theorem Experiment.tv_prob_eq_wordErr (x : Experiment (Reg n q) t) (ν : Measure (UG (Reg n q))) :
    tv (x.prob ν) (x.prob (haar (Reg n q))) = wordErr (measureLaw ν) x.query x.toKComb := rfl

variable {α κ Ω : Type} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

/-- The experiment of a comb on the word `w`. -/
abbrev ofKComb (w : Word t) (c : KComb n q t α κ Ω) : Experiment (Reg n q) t where
  Memory := α
  Kraus := κ
  Outcome := Ω
  query := w
  ρ := c.ρ
  ρ_psd := c.ρ_psd
  ρ_trace := c.ρ_trace
  K := c.K
  K_sum := c.K_tp
  M := c.M
  M_psd := c.M_psd
  M_sum := c.M_sum

theorem prob_ofKComb (w : Word t) (c : KComb n q t α κ Ω) (ν : Measure (UG (Reg n q))) (o : Ω) :
    (ofKComb w c).prob ν o = measureLaw ν fun U => kProb w c U o := rfl

theorem tv_prob_ofKComb (w : Word t) (c : KComb n q t α κ Ω) (ν : Measure (UG (Reg n q))) :
    tv ((ofKComb w c).prob ν) ((ofKComb w c).prob (haar (Reg n q))) = wordErr (measureLaw ν) w c := rfl

end Comb

/-- If Bob is right with probability at most `1/2 + ε/2` for every guess, the total variation distance is at most
`ε`. -/
theorem Experiment.tv_le_of_successProb_le {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} (x : Experiment ι t)
    (ν : Measure (UG ι)) [IsProbabilityMeasure ν] {ε : ℝ} (h : ∀ guess, x.successProb ν guess ≤ 1 / 2 + ε / 2) :
    tv (x.prob ν) (x.prob (haar ι)) ≤ ε := by
  obtain ⟨guess, hg⟩ := x.exists_successProb_eq_tv ν
  linarith [h guess]

/-! ## Strong designs -/

/-- A strong design for exactly `t` queries: every word of length `t` has error at most `ε`. -/
theorem isStrongDesign_iff_forall_wordErrLe (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ) :
    IsStrongDesign ν t ε ↔ ∀ w : Word t, WordErrLe (measureLaw ν) w ε := by
  refine (strongIffTV (Reg n q) ν t ε).trans ⟨?_, ?_⟩
  · intro h w α κ Ω _ _ _ _ _ c
    exact h (ofKComb w c)
  · intro h x
    classical
    exact h x.query x.Memory x.Kraus x.Outcome x.toKComb

/-- **The operational strong design is the strong error `SErrLe`**, for every probability measure and every `k`. -/
theorem isStrongDesign_iff_sErrLe (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν] (k : ℕ) (ε : ℝ) :
    IsStrongDesign ν k ε ↔ SErrLe (measureLaw ν) k ε :=
  ⟨fun h r hr => (isStrongDesign_iff_forall_wordErrLe ν r ε).1 (IsStrongDesign.of_le hr h),
    fun h => (isStrongDesign_iff_forall_wordErrLe ν k ε).2 (h k le_rfl)⟩

/-- Circuits with a random schedule. -/
theorem isStrongDesign_scheduleLaw_iff (X : RandomSchedule n) (k : ℕ) (ε : ℝ) :
    IsStrongDesign (scheduleLaw q X) k ε ↔ SErrLe (randLaw q X) k ε :=
  (isStrongDesign_iff_sErrLe _ k ε).trans (IidMeas.sErrLe_congr fun _ hf => measureLaw_scheduleLaw X hf)

/-- Circuits with a fixed schedule. -/
theorem isStrongDesign_circuitLaw_iff_sErrLe (S : Fin L → Edge n) (k : ℕ) (ε : ℝ) :
    IsStrongDesign (circuitLaw q S) k ε ↔ SErrLe (lawAvg (q := q) S) k ε :=
  (isStrongDesign_iff_sErrLe _ k ε).trans (IidMeas.sErrLe_congr fun _ hf => measureLaw_circuitLaw S hf)

/-- Circuits on random edges, drawn from the probability vector `w`. -/
theorem isStrongDesign_randomEdgeLaw_iff {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T k : ℕ)
    (ε : ℝ) : IsStrongDesign (randomEdgeLaw q w T) k ε ↔ SErrLe (iidLawW n q w T) k ε := by
  have := isProbabilityMeasure_randomEdgeLaw (q := q) hw hw1 T
  exact (isStrongDesign_iff_sErrLe _ k ε).trans
    (IidMeas.sErrLe_congr fun _ hf => measureLaw_randomEdgeLaw hw T hf)

/-- Independent random matchings of the complete graph. -/
theorem isStrongDesign_matchingSchedule_iff (T k : ℕ) (ε : ℝ) :
    IsStrongDesign (scheduleLaw q (matchingSchedule n T)) k ε ↔ SErrLe (matchLaw n q T) k ε :=
  isStrongDesign_scheduleLaw_iff (matchingSchedule n T) k ε

/-- A strong design with relative error `ε` is a strong design with additive error `ε / 2`, for every ensemble. -/
theorem IsStrongRelativeDesign.isStrongDesign {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} {ν : Measure (UG ι)} {ε : ℝ}
    (h : IsStrongRelativeDesign ν t ε) : IsStrongDesign ν t (ε / 2) := by
  have := h.1
  refine (strongIffTV ι ν t (ε / 2)).2 fun x => ?_
  have hsum : ∑ o, |x.prob ν o - x.prob (haar ι) o| ≤ ε * ∑ o, x.prob (haar ι) o := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun o _ => h.2 x o
  rw [x.sum_prob (haar ι), mul_one] at hsum
  rw [tv]
  linarith only [hsum]

/-! ## Weak designs -/

section Weak

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} {ν : Measure (UG ι)} {ε : ℝ}

/-- A strong design is a weak one. -/
theorem IsStrongDesign.isWeakDesign (h : IsStrongDesign ν t ε) : IsWeakDesign ν t ε :=
  ⟨h.1, fun x _ guess => h.2 x guess⟩

/-- A design with relative error `ε` is a weak design with additive error `ε / 2`. -/
theorem IsRelativeDesign.isWeakDesign (h : IsRelativeDesign ν t ε) : IsWeakDesign ν t (ε / 2) :=
  ⟨h.1, fun x hx guess => (relativeSuccess ι ν t ε h x hx guess).trans (by linarith)⟩

/-- Relative error `ε` implies the weak design property with error `ε / 2`, for every ensemble. -/
theorem relativeImpliesWeak : RelativeImpliesWeak := by
  intro ι _ _ ν t ε h
  exact h.isWeakDesign

/-- A weak design for `t + 1` queries is one for `t` queries. -/
theorem IsWeakDesign.of_succ (h : IsWeakDesign ν (t + 1) ε) : IsWeakDesign ν t ε := by
  refine ⟨h.1, fun x hx guess => ?_⟩
  have := h.1
  obtain ⟨y, f, hf, hy⟩ := x.exists_succ
  have h1 : tv (y.prob ν) (y.prob (haar ι)) ≤ ε := y.tv_le_of_successProb_le ν (h.2 y (hf hx))
  have h2 : tv (y.prob ν) (y.prob (haar ι)) = tv (x.prob ν) (x.prob (haar ι)) := by
    simp only [tv, hy]
    exact congrArg (fun z : ℝ => 1 / 2 * z) (f.sum_comp fun o => |x.prob ν o - x.prob (haar ι) o|)
  linarith [x.successProb_le_tv ν guess]

/-- A weak design for `t` queries is one for any smaller number of queries. -/
theorem IsWeakDesign.of_le {s : ℕ} (hst : s ≤ t) (h : IsWeakDesign ν t ε) : IsWeakDesign ν s ε := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

end Weak

/-- A weak design is a bound on the adaptive experiments for the word `U, …, U`. -/
theorem isWeakDesign_iff_wordErrLe (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ) :
    IsWeakDesign ν t ε ↔ WordErrLe (measureLaw ν) (fun _ : Fin t => Query.fwd) ε := by
  constructor
  · intro h α κ Ω _ _ _ _ _ c
    exact (ofKComb (fun _ : Fin t => Query.fwd) c).tv_le_of_successProb_le ν
      (h.2 (ofKComb (fun _ : Fin t => Query.fwd) c) fun _ => rfl)
  · refine fun h => ⟨inferInstance, fun x hx guess => ?_⟩
    classical
    have h1 : ∀ w : Word t, w = (fun _ => Query.fwd) → WordErrLe (measureLaw ν) w ε := by
      rintro w rfl
      exact h
    have h2 : tv (x.prob ν) (x.prob (haar (Reg n q))) ≤ ε :=
      h1 x.query (funext hx) x.Memory x.Kraus x.Outcome x.toKComb
    linarith [x.successProb_le_tv ν guess]

/-- The form of `isWeakDesign_iff_wordErrLe` for circuits with a random schedule. -/
theorem isWeakDesign_scheduleLaw_iff (X : RandomSchedule n) (k : ℕ) (ε : ℝ) :
    IsWeakDesign (scheduleLaw q X) k ε ↔ WordErrLe (randLaw q X) (fun _ : Fin k => Query.fwd) ε :=
  (isWeakDesign_iff_wordErrLe _ k ε).trans (IidMeas.wordErrLe_congr (fun _ hf => measureLaw_scheduleLaw X hf) _)

/-! ### Parallel queries -/

section Parallel

variable {p : ℕ} {ε : ℝ}

/-- The register of `p` copies of `U` and no copy of `Ū`, with a reference `α`. -/
def fwdEquiv (n q p : ℕ) (α : Type) : (Fin p → Reg n q) × α ≃ PReg n q p 0 × α where
  toFun a := ((a.1, fun j => j.elim0), a.2)
  invFun a := (a.1.1, a.2)
  left_inv _ := rfl
  right_inv _ := Prod.ext (Prod.ext rfl (funext fun j => j.elim0)) rfl

theorem tensorPow_kronecker_one {α : Type} [DecidableEq α] (U : Matrix (Reg n q) (Reg n q) ℂ) :
    tensorPow p U ⊗ₖ (1 : Matrix α α ℂ) =
      (parRep p 0 U ⊗ₖ (1 : Matrix α α ℂ)).submatrix (fwdEquiv n q p α) (fwdEquiv n q p α) := by
  ext a b
  simp [tensorPow, parRep, fwdEquiv, kroneckerMap_apply]

/-- A weak design for `p` queries bounds the parallel error of the sector `(p, 0)`: Bob can make the queries of a
parallel test one after the other (`exists_parallel`). -/
theorem parErrLe_of_isWeakDesign (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))} (h : IsWeakDesign ν p ε) :
    ParErrLe (measureLaw ν) p 0 ε := by
  intro α Ω _ _ _ y
  have := h.1
  have : Nonempty (Reg n q) := ⟨fun _ => ⟨0, hq⟩⟩
  have hM : ∑ o, (y.M o).submatrix (fwdEquiv n q p α) (fwdEquiv n q p α) = 1 := by
    calc ∑ o, (y.M o).submatrix (fwdEquiv n q p α) (fwdEquiv n q p α)
        = (∑ o, y.M o).submatrix (fwdEquiv n q p α) (fwdEquiv n q p α) := by
          ext a b
          simp [Matrix.sum_apply]
      _ = 1 := by rw [y.M_sum, submatrix_one_equiv]
  obtain ⟨x, e, hx, hy⟩ := exists_parallel p (y.ρ.submatrix (fwdEquiv n q p α) (fwdEquiv n q p α))
    (y.ρ_psd.submatrix _) (by rw [Rqc.trace_submatrix_equiv, y.ρ_trace])
    (fun o => (y.M o).submatrix (fwdEquiv n q p α) (fwdEquiv n q p α)) (fun o => (y.M_psd o).submatrix _) hM
  have hp (U : Matrix (Reg n q) (Reg n q) ℂ) (o : x.Outcome) :
      (x.M o * x.run U).trace.re = parProb y U (e o) := by
    have hy' : (x.M o * x.run U).trace =
        ((y.M (e o)).submatrix (fwdEquiv n q p α) (fwdEquiv n q p α) *
          ((tensorPow p U ⊗ₖ (1 : Matrix α α ℂ)) * y.ρ.submatrix (fwdEquiv n q p α) (fwdEquiv n q p α) *
            (tensorPow p U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace := hy U o
    show (x.M o * x.run U).trace.re = (y.M (e o) * ((parRep p 0 U ⊗ₖ (1 : Matrix α α ℂ)) * y.ρ *
      (parRep p 0 U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re
    rw [hy', tensorPow_kronecker_one, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_mul_equiv, Rqc.trace_submatrix_equiv]
  have hν (μ : Measure (UG (Reg n q))) (o : x.Outcome) :
      ∫ U, parProb y (U : Matrix (Reg n q) (Reg n q) ℂ) (e o) ∂μ = x.prob μ o := by
    simp only [Experiment.prob, hp]
  have h2 : parErr (measureLaw ν) y = tv (x.prob ν) (x.prob (haar (Reg n q))) := by
    show 1 / 2 * ∑ o, |(∫ U, parProb y (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂ν) -
        ∫ U, parProb y (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂haar (Reg n q)| =
      1 / 2 * ∑ o, |x.prob ν o - x.prob (haar (Reg n q)) o|
    rw [← e.sum_comp]
    simp only [hν]
  rw [h2]
  exact x.tv_le_of_successProb_le ν (h.2 x hx)

/-- **An operational weak design has small weak error `WeakErrLe`**, with the same `ε`. The converse is false in
general: `IsWeakDesign` also covers adaptive experiments (see the head of this file). -/
theorem weakErrLe_of_isWeakDesign (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))} {k : ℕ} (h : IsWeakDesign ν k ε) :
    WeakErrLe (measureLaw ν) k ε :=
  fun _ hp => parErrLe_of_isWeakDesign hq (IsWeakDesign.of_le hp h)

/-- Circuits with a random schedule. -/
theorem weakErrLe_randLaw_of_isWeakDesign (hq : 1 ≤ q) {X : RandomSchedule n} {k : ℕ}
    (h : IsWeakDesign (scheduleLaw q X) k ε) : WeakErrLe (randLaw q X) k ε :=
  fun r hr => (IidMeas.parErrLe_congr fun _ hf => measureLaw_scheduleLaw X hf).1
    (weakErrLe_of_isWeakDesign hq h r hr)

/-- Circuits with a fixed schedule. -/
theorem weakErrLe_lawAvg_of_isWeakDesign (hq : 1 ≤ q) {S : Fin L → Edge n} {k : ℕ}
    (h : IsWeakDesign (circuitLaw q S) k ε) : WeakErrLe (lawAvg (q := q) S) k ε :=
  fun r hr => (IidMeas.parErrLe_congr fun _ hf => measureLaw_circuitLaw S hf).1
    (weakErrLe_of_isWeakDesign hq h r hr)

/-- Circuits on random edges. -/
theorem weakErrLe_iidLawW_of_isWeakDesign (hq : 1 ≤ q) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) {T k : ℕ}
    (h : IsWeakDesign (randomEdgeLaw q w T) k ε) : WeakErrLe (iidLawW n q w T) k ε :=
  fun r hr => (IidMeas.parErrLe_congr fun _ hf => measureLaw_randomEdgeLaw hw T hf).1
    (weakErrLe_of_isWeakDesign hq h r hr)

end Parallel

end ApproxDesign
