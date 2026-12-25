import Designs.Strong.Additive.HigherMoments.Matchings.Law
import Designs.Model.Compose

/-!
# Independent random matchings: the law as an integral over a probability space

`matchLaw n q T` is the law of a measurable unitary-valued map `matchA` on the probability space `MatchSpace n q T`
of the choices of the `T` matchings (indices of permutations, uniform) and of the gates (independent Haar; every layer
has exactly `n / 2` gates).

## Main results

* `matchLaw_eq_integral`: `matchLaw n q T f = ∫ f (matchA x)` for continuous `f`.
* `matchLaw_eq_integral_conjTranspose`: the same with `(matchA x)ᴴ`.
* `matchLaw_add_eq_integral`: `matchLaw n q (T₁ + T₂) f = ∫ f (matchA p.2 * matchA p.1)` for continuous `f`
  (`p.1` fires first).
* `aFwdLe_matchLaw_iff`, `sErrLe_matchLaw_iff` and the inverse forms: the error notions of `matchLaw` are those of
  these integrals.
* `parErrLe_matchLaw_add`: later layers do not increase a parallel error.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q T : ℕ}

/-! ## The probability space -/

/-- The sample space of `T` matching layers: one permutation index and `n / 2` gates per layer. -/
abbrev MatchSpace (n q T : ℕ) :=
  (Fin T → Fin (Fintype.card (Equiv.Perm (Fin n)))) × (Fin T → Fin (n / 2) → UG (Fin q × Fin q))

instance : SecondCountableTopology (UG (Fin q × Fin q)) := Rqc.instSecondCountableUGι

instance : BorelSpace (MatchSpace n q T) := by
  have h1 : BorelSpace (Fin T → Fin (n / 2) → UG (Fin q × Fin q)) := by infer_instance
  have h2 : SecondCountableTopology (Fin T → Fin (n / 2) → UG (Fin q × Fin q)) := by infer_instance
  infer_instance

instance : SecondCountableTopology (MatchSpace n q T) := by
  have h2 : SecondCountableTopology (Fin T → Fin (n / 2) → UG (Fin q × Fin q)) := by infer_instance
  infer_instance

/-- The permutation with index `i`. -/
def permOfIdx (n : ℕ) : Fin (Fintype.card (Equiv.Perm (Fin n))) ≃ Equiv.Perm (Fin n) :=
  (Fintype.equivFin _).symm

/-- The circuit of the matching layers `σ` with the gates `g`. -/
def matchU (σ : Fin T → Equiv.Perm (Fin n)) (g : Fin T → Fin (n / 2) → UG (Fin q × Fin q)) :
    Matrix (Reg n q) (Reg n q) ℂ :=
  (List.ofFn fun t => circuit (matchGate (σ t)) (g t)).reverse.prod

theorem matchU_mem (σ : Fin T → Equiv.Perm (Fin n)) (g : Fin T → Fin (n / 2) → UG (Fin q × Fin q)) :
    matchU σ g ∈ unitaryGroup (Reg n q) ℂ := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨t, rfl⟩ := hx
  exact circuit_mem_unitary _ _

theorem continuous_matchU (σ : Fin T → Equiv.Perm (Fin n)) : Continuous (matchU (q := q) σ) := by
  have h : matchU (q := q) σ = fun g =>
      (((List.finRange T).map fun t => circuit (matchGate (σ t)) (g t)).reverse).prod := by
    funext g
    unfold matchU
    rw [List.ofFn_eq_map]
  rw [h]
  simp_rw [← List.map_reverse]
  exact continuous_list_prod _ fun t _ => (continuous_circuit _).comp (continuous_apply t)

/-- The unitary of the sample `x`. -/
def matchA (x : MatchSpace n q T) : UG (Reg n q) :=
  ⟨matchU (fun t => permOfIdx n (x.1 t)) x.2, matchU_mem _ _⟩

theorem continuous_matchA : Continuous (matchA (n := n) (q := q) (T := T)) := by
  refine Continuous.subtype_mk ?_ _
  have h : ∀ s : Fin T → Fin (Fintype.card (Equiv.Perm (Fin n))),
      Continuous fun g : Fin T → Fin (n / 2) → UG (Fin q × Fin q) => matchU (fun t => permOfIdx n (s t)) g :=
    fun s => continuous_matchU _
  exact (continuous_prod_of_discrete_left (f := fun x : MatchSpace n q T =>
    matchU (fun t => permOfIdx n (x.1 t)) x.2)).2 h

theorem measurable_matchA : Measurable (matchA (n := n) (q := q) (T := T)) :=
  continuous_matchA.measurable

instance : Nonempty (Fin T → Fin (Fintype.card (Equiv.Perm (Fin n)))) :=
  ⟨fun _ => (permOfIdx n).symm 1⟩

/-- The gate measure of `T` matching layers. -/
def matchGateMeasure (n q T : ℕ) : Measure (Fin T → Fin (n / 2) → UG (Fin q × Fin q)) :=
  Measure.pi fun _ => gateMeasure q (n / 2)

instance : IsProbabilityMeasure (matchGateMeasure n q T) := by
  unfold matchGateMeasure
  infer_instance

/-- The measure of the sample space: uniform matchings, independent Haar gates. -/
def matchMeasure (n q T : ℕ) : Measure (MatchSpace n q T) :=
  (PMF.uniformOfFintype (Fin T → Fin (Fintype.card (Equiv.Perm (Fin n))))).toMeasure.prod (matchGateMeasure n q T)

instance : IsProbabilityMeasure (matchMeasure n q T) := by
  unfold matchMeasure
  infer_instance

/-- Integration over the sample space: average over the matchings, then over the gates. -/
theorem integral_matchMeasure (F : MatchSpace n q T → ℝ) (hF : Continuous F) :
    ∫ x, F x ∂matchMeasure n q T = ∑ σ : Fin T → Equiv.Perm (Fin n),
      (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∫ g, F (fun t => (permOfIdx n).symm (σ t), g) ∂matchGateMeasure n q T := by
  unfold matchMeasure
  rw [integral_prod _ (Rqc.integrable_of_continuous _ hF), PMF.integral_eq_sum]
  refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin T)) (permOfIdx n).symm) _ _ fun σ => ?_).symm
  have hc : (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ) =
      Fintype.card (Fin T → Fin (Fintype.card (Equiv.Perm (Fin n)))) := by
    simp
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, hc]
  rfl

/-! ## The law of a schedule of matchings -/

theorem lawAvg_nil (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) : lawAvg (q := q) ([] : List (Edge n)).get f = f 1 := by
  unfold lawAvg
  have h : ∀ g : Fin ([] : List (Edge n)).length → UG (Fin q × Fin q), circuit ([] : List (Edge n)).get g = 1 :=
    fun g => by simp [circuit]
  simp_rw [h]
  simp

/-- The circuit of `l₁ ++ l₂` is the circuit of `l₂` after an independent circuit of `l₁`. -/
theorem lawAvg_get_append (l₁ l₂ : List (Edge n)) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    lawAvg (q := q) (l₁ ++ l₂).get f = ∫ p, f (circuit l₂.get p.2 * circuit l₁.get p.1)
      ∂(gateMeasure q l₁.length).prod (gateMeasure q l₂.length) := by
  have h : List.ofFn (cat l₁.get l₂.get) = l₁ ++ l₂ := by
    rw [List.ofFn_fin_append, List.ofFn_get, List.ofFn_get]
  rw [← h, lawAvg_get_ofFn, lawAvg_cat]

theorem continuous_circuit_mul_circuit {a b : ℕ} (S : Fin a → Edge n) (R : Fin b → Edge n)
    {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    Continuous fun p : (Fin a → UG (Fin q × Fin q)) × (Fin b → UG (Fin q × Fin q)) =>
      f (circuit R p.2 * circuit S p.1) :=
  hf.comp (((continuous_circuit R).comp continuous_snd).matrix_mul ((continuous_circuit S).comp continuous_fst))

/-- A product integral over `Fin (T + 1)` is an integral over the head and the tail. -/
theorem integral_pi_cons {β : Type*} [MeasurableSpace β] (μ : Measure β) [SigmaFinite μ]
    (F : (Fin (T + 1) → β) → ℝ) :
    ∫ g, F g ∂Measure.pi (fun _ : Fin (T + 1) => μ) =
      ∫ p, F (Fin.cons p.1 p.2) ∂μ.prod (Measure.pi fun _ : Fin T => μ) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => μ) 0).symm
  rw [← hmp.integral_comp' F]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']

theorem lawAvg_matchSched (σ : Fin T → Equiv.Perm (Fin n)) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ)
    (hf : Continuous f) :
    lawAvg (q := q) (matchSched σ).get f = ∫ g, f (matchU σ g) ∂matchGateMeasure n q T := by
  induction T generalizing f with
  | zero =>
    rw [matchSched_zero, lawAvg_nil]
    have h : ∀ g : Fin 0 → Fin (n / 2) → UG (Fin q × Fin q), matchU σ g = 1 := fun g => by simp [matchU]
    simp_rw [h]
    simp
  | succ T ih =>
    set τ : Fin T → Equiv.Perm (Fin n) := fun t => σ t.succ with hτ
    set l := matchSched τ with hl
    have h1 : List.ofFn (cat (matchGate (σ 0)) l.get) = matchSched σ := by
      rw [List.ofFn_fin_append, List.ofFn_get, ← matchLayer_eq_ofFn, matchSched_succ]
    have hsplit : ∀ (g0 : Fin (n / 2) → UG (Fin q × Fin q)) (g : Fin T → Fin (n / 2) → UG (Fin q × Fin q)),
        matchU σ (Fin.cons g0 g) = matchU τ g * circuit (matchGate (σ 0)) g0 := by
      intro g0 g
      simp [matchU, List.ofFn_succ, hτ]
    have h2 : ∀ g0 : Fin (n / 2) → UG (Fin q × Fin q),
        ∫ h, f (circuit l.get h * circuit (matchGate (σ 0)) g0) ∂gateMeasure q l.length =
          ∫ g, f (matchU σ (Fin.cons g0 g)) ∂matchGateMeasure n q T := by
      intro g0
      simp_rw [hsplit]
      exact ih τ (fun U => f (U * circuit (matchGate (σ 0)) g0))
        (hf.comp (continuous_id.matrix_mul continuous_const))
    rw [← h1, lawAvg_get_ofFn, lawAvg_cat,
      integral_prod _ (Rqc.integrable_of_continuous _ (continuous_circuit_mul_circuit _ _ hf))]
    simp_rw [h2]
    have hc : Continuous fun p : (Fin (n / 2) → UG (Fin q × Fin q)) × (Fin T → Fin (n / 2) → UG (Fin q × Fin q)) =>
        f (matchU σ (Fin.cons p.1 p.2)) := by
      refine (hf.comp (continuous_matchU σ)).comp (continuous_pi fun i => ?_)
      induction i using Fin.cases with
      | zero => exact continuous_fst
      | succ i => exact (continuous_apply i).comp continuous_snd
    refine (integral_prod _ (Rqc.integrable_of_continuous _ hc)).symm.trans ?_
    exact (integral_pi_cons (gateMeasure q (n / 2)) fun g => f (matchU σ g)).symm

/-! ## The integral forms -/

/-- `matchLaw` is the law of `matchA`, on every continuous test function. -/
theorem matchLaw_eq_integral (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) (hf : Continuous f) :
    matchLaw n q T f = ∫ x, f (matchA (n := n) (q := q) (T := T) x).1 ∂matchMeasure n q T := by
  have hF : Continuous fun x : MatchSpace n q T => f (matchA x).1 :=
    hf.comp (continuous_subtype_val.comp continuous_matchA)
  rw [integral_matchMeasure _ hF]
  unfold matchLaw matchAvg
  refine Finset.sum_congr rfl fun σ _ => ?_
  beta_reduce
  rw [lawAvg_matchSched σ f hf]
  simp [matchA]

/-- The inverse form: `matchLaw` is also the law of `(matchA x)ᴴ`. -/
theorem matchLaw_eq_integral_conjTranspose (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) (hf : Continuous f) :
    matchLaw n q T f = ∫ x, f (matchA (n := n) (q := q) (T := T) x).1ᴴ ∂matchMeasure n q T := by
  have h : matchLaw n q T f = matchLaw n q T fun U => f Uᴴ := by
    conv_lhs => rw [← matchInvLaw_eq]
    rfl
  rw [h]
  exact matchLaw_eq_integral (fun U => f Uᴴ) (hf.comp continuous_id.matrix_conjTranspose)

/-- The product form for one pair of schedules. -/
theorem lawAvg_matchSched_append {a b : ℕ} (σ : Fin a → Equiv.Perm (Fin n)) (τ : Fin b → Equiv.Perm (Fin n))
    (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) (hf : Continuous f) :
    lawAvg (q := q) (matchSched σ ++ matchSched τ).get f =
      ∫ g, ∫ h, f (matchU τ h * matchU σ g) ∂matchGateMeasure n q b ∂matchGateMeasure n q a := by
  rw [lawAvg_get_append,
    integral_prod _ (Rqc.integrable_of_continuous _ (continuous_circuit_mul_circuit _ _ hf))]
  have h1 : ∀ g : Fin (matchSched σ).length → UG (Fin q × Fin q),
      ∫ h, f (circuit (matchSched τ).get h * circuit (matchSched σ).get g) ∂gateMeasure q (matchSched τ).length =
        ∫ h', f (matchU τ h' * circuit (matchSched σ).get g) ∂matchGateMeasure n q b := fun g =>
    lawAvg_matchSched τ (fun U => f (U * circuit (matchSched σ).get g))
      (hf.comp (continuous_id.matrix_mul continuous_const))
  simp_rw [h1]
  have hc : Continuous fun p : (Fin (matchSched σ).length → UG (Fin q × Fin q)) ×
      (Fin b → Fin (n / 2) → UG (Fin q × Fin q)) => f (matchU τ p.2 * circuit (matchSched σ).get p.1) :=
    hf.comp (((continuous_matchU τ).comp continuous_snd).matrix_mul
      ((continuous_circuit _).comp continuous_fst))
  have h2 : ∀ h' : Fin b → Fin (n / 2) → UG (Fin q × Fin q),
      ∫ g, f (matchU τ h' * circuit (matchSched σ).get g) ∂gateMeasure q (matchSched σ).length =
        ∫ g', f (matchU τ h' * matchU σ g') ∂matchGateMeasure n q a := fun h' =>
    lawAvg_matchSched σ (fun U => f (matchU τ h' * U)) (hf.comp (continuous_const.matrix_mul continuous_id))
  have hc' : Continuous fun p : (Fin a → Fin (n / 2) → UG (Fin q × Fin q)) ×
      (Fin b → Fin (n / 2) → UG (Fin q × Fin q)) => f (matchU τ p.2 * matchU σ p.1) :=
    hf.comp (((continuous_matchU τ).comp continuous_snd).matrix_mul ((continuous_matchU σ).comp continuous_fst))
  rw [integral_integral_swap (Rqc.integrable_of_continuous _ hc)]
  simp_rw [h2]
  exact (integral_integral_swap (Rqc.integrable_of_continuous _ hc')).symm

/-- **The product form.** The first `T₁` layers and the last `T₂` layers are independent samples; `p.1` fires
first. -/
theorem matchLaw_add_eq_integral (T₁ T₂ : ℕ) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) (hf : Continuous f) :
    matchLaw n q (T₁ + T₂) f =
      ∫ p, f ((matchA (n := n) (q := q) (T := T₂) p.2).1 * (matchA (n := n) (q := q) (T := T₁) p.1).1)
        ∂(matchMeasure n q T₁).prod (matchMeasure n q T₂) := by
  have hF : Continuous fun p : MatchSpace n q T₁ × MatchSpace n q T₂ => f ((matchA p.2).1 * (matchA p.1).1) :=
    hf.comp (((continuous_subtype_val.comp continuous_matchA).comp continuous_snd).matrix_mul
      ((continuous_subtype_val.comp continuous_matchA).comp continuous_fst))
  rw [integral_prod _ (Rqc.integrable_of_continuous _ hF)]
  have hinner : ∀ x : MatchSpace n q T₁, ∫ y, f ((matchA y).1 * (matchA x).1) ∂matchMeasure n q T₂ =
      matchLaw n q T₂ fun V => f (V * (matchA x).1) := fun x =>
    (matchLaw_eq_integral (fun V => f (V * (matchA x).1))
      (hf.comp (continuous_id.matrix_mul continuous_const))).symm
  have hco : Continuous fun x : MatchSpace n q T₁ => ∫ y, f ((matchA y).1 * (matchA x).1) ∂matchMeasure n q T₂ := by
    have := continuous_parametric_integral_of_continuous (μ := matchMeasure n q T₂)
      (f := fun (x : MatchSpace n q T₁) (y : MatchSpace n q T₂) => f ((matchA y).1 * (matchA x).1))
      (by exact hF) isCompact_univ
    simpa using this
  rw [integral_matchMeasure _ hco]
  unfold matchLaw
  rw [matchAvg_append]
  unfold matchAvg
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  have hx : ∀ g : Fin T₁ → Fin (n / 2) → UG (Fin q × Fin q),
      (matchA ((fun t => (permOfIdx n).symm (σ t), g) : MatchSpace n q T₁)).1 = matchU σ g := fun g => by
    simp [matchA]
  have hin : ∀ g : Fin T₁ → Fin (n / 2) → UG (Fin q × Fin q),
      ∫ y, f ((matchA y).1 * matchU σ g) ∂matchMeasure n q T₂ =
        ∑ τ : Fin T₂ → Equiv.Perm (Fin n), (Fintype.card (Fin T₂ → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∫ h, f (matchU τ h * matchU σ g) ∂matchGateMeasure n q T₂ := by
    intro g
    rw [integral_matchMeasure (fun y => f ((matchA y).1 * matchU σ g))
      (hf.comp ((continuous_subtype_val.comp continuous_matchA).matrix_mul continuous_const))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [matchA]
  simp_rw [hx, hin]
  have hint : ∀ τ : Fin T₂ → Equiv.Perm (Fin n),
      Integrable (fun g => ∫ h, f (matchU τ h * matchU σ g) ∂matchGateMeasure n q T₂) (matchGateMeasure n q T₁) := by
    intro τ
    have hc : Continuous fun p : (Fin T₁ → Fin (n / 2) → UG (Fin q × Fin q)) ×
        (Fin T₂ → Fin (n / 2) → UG (Fin q × Fin q)) => f (matchU τ p.2 * matchU σ p.1) :=
      hf.comp (((continuous_matchU τ).comp continuous_snd).matrix_mul
        ((continuous_matchU σ).comp continuous_fst))
    exact (Rqc.integrable_of_continuous _ hc).integral_prod_left
  rw [integral_finsetSum _ fun τ _ => (hint τ).const_mul _]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_const_mul, lawAvg_matchSched_append σ τ f hf]

/-! ## The error notions -/

/-- Parallel errors only see continuous test functions. -/
theorem parErrLe_congr {μ ν : Avg n q} (h : ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f → μ f = ν f)
    {p p' : ℕ} {ε : ℝ} : ParErrLe μ p p' ε ↔ ParErrLe ν p p' ε := by
  refine forall_congr' fun α => forall_congr' fun Ω => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun t => ?_
  have e : ∀ o, (μ fun U => parProb t U o) = ν fun U => parProb t U o := fun o =>
    h _ (continuous_parProb t continuous_id o)
  unfold parErr
  simp_rw [e]

theorem aFwdLe_congr {μ ν : Avg n q} (h : ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f → μ f = ν f)
    {k : ℕ} {ε : ℝ} : AFwdLe μ k ε ↔ AFwdLe ν k ε :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => parErrLe_congr h

theorem sErrLe_congr {μ ν : Avg n q} (h : ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f → μ f = ν f)
    {k : ℕ} {ε : ℝ} : SErrLe μ k ε ↔ SErrLe ν k ε := by
  refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun w => ?_
  refine forall_congr' fun α => forall_congr' fun κ => forall_congr' fun Ω => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun c => ?_
  have e : ∀ o, (μ fun U => kProb w c U o) = ν fun U => kProb w c U o := fun o =>
    h _ (continuous_kProb w c continuous_id o)
  unfold wordErr
  simp_rw [e]

theorem aFwdLe_matchLaw_iff {k : ℕ} {ε : ℝ} : AFwdLe (matchLaw n q T) k ε ↔
    AFwdLe (fun f => ∫ x, f (matchA (n := n) (q := q) (T := T) x).1 ∂matchMeasure n q T) k ε :=
  aFwdLe_congr fun f hf => matchLaw_eq_integral f hf

theorem aFwdLe_matchLaw_iff_conjTranspose {k : ℕ} {ε : ℝ} : AFwdLe (matchLaw n q T) k ε ↔
    AFwdLe (fun f => ∫ x, f (matchA (n := n) (q := q) (T := T) x).1ᴴ ∂matchMeasure n q T) k ε :=
  aFwdLe_congr fun f hf => matchLaw_eq_integral_conjTranspose f hf

theorem sErrLe_matchLaw_add_iff (T₁ T₂ : ℕ) {k : ℕ} {ε : ℝ} : SErrLe (matchLaw n q (T₁ + T₂)) k ε ↔
    SErrLe (fun f => ∫ p, f ((matchA (n := n) (q := q) (T := T₂) p.2).1 *
      (matchA (n := n) (q := q) (T := T₁) p.1).1) ∂(matchMeasure n q T₁).prod (matchMeasure n q T₂)) k ε :=
  sErrLe_congr fun f hf => matchLaw_add_eq_integral T₁ T₂ f hf

/-! ## Later layers -/

/-- Later layers do not increase a parallel error. -/
theorem parErrLe_matchLaw_add {a : ℕ} (b : ℕ) {p p' : ℕ} {ε : ℝ} (h : ParErrLe (matchLaw n q a) p p' ε) :
    ParErrLe (matchLaw n q (a + b)) p p' ε := by
  have hA : ∀ c : ℕ, Continuous fun x : MatchSpace n q c => (matchA x).1 := fun c =>
    continuous_subtype_val.comp continuous_matchA
  have h1 : ParErrLe (baseAvg (matchMeasure n q a) fun x => (matchA x).1) p p' ε :=
    (parErrLe_congr fun f hf => matchLaw_eq_integral f hf).1 h
  have h2 := parErrLe_sand (matchMeasure n q b) (matchMeasure n q a) (Y := fun x => (matchA x).1)
    (Zf := matchA) (Xf := fun _ => 1) (hA a) continuous_matchA continuous_const h1
  refine (parErrLe_congr fun f hf => ?_).2 h2
  rw [matchLaw_add_eq_integral a b f hf]
  unfold sandAvg
  rw [← integral_prod_swap]
  simp

end StrongKDesign

end
