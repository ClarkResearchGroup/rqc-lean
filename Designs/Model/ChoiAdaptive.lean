import Designs.TwoCopies.VoterReduction.SameTypes
import Designs.Model.TwoCopies
import Designs.Model.ChoiStatement

/-!
# Strong `k`-designs at large local dimension: the adaptive step

Notes: TEX Theorem 11, sketch step (2); plan `Notes/plans/ANALYSIS.md` §4(c)1 and E10. This generalizes
`Designs/TwoCopies/VoterReduction/SameTypes.lean` (two queries) to `r` queries with interleaved channels: if the
`r`-fold Choi matrix of the law of `S` dominates `(1 − δ)` times that of Haar in PSD order, every fixed-word `r`-query
experiment whose queries are all forward (`U`, `Uᵀ`) or all backward (`U†`, `Ū`) has error at most `δ` (half trace
norm). No upper bound on the Choi matrix is needed.

## Proof

* `foldl_rep`: unrolling the `r` rounds along Kraus paths, the output state is `∑_i A_i(U) ρ A_i(U)†`, and each
  `A_i(U) = ∑_t c_t(U) N_{i,t}` with fixed matrices `N_{i,t}` and coefficients `c_t(U) = (U^{⊗r})_{e t}` (forward
  words) or its complex conjugate (backward words), because the entry `(a, b)` of `Uᵀ` is the entry `(b, a)` of `U`,
  and that of `Ū` (of `U†`) is the conjugate of the entry `(a, b)` (`(b, a)`) of `U`.
* `avg_kOutput`: hence the average output over an ensemble is `∑_i Phi (N_i) ρ (Pm fw e J)` with `J` the `r`-fold
  Choi matrix of the ensemble (`Phi`, `Pm` of `Designs/TwoCopies/VoterReduction/SameTypes.lean`).
* `Phi` and `Pm` preserve positivity, so `J_S ≥ (1 − δ) J_H` gives `p_S(o) ≥ (1 − δ) p_H(o)` for every outcome.
  Both distributions sum to `1` (`sum_kProb`, the rounds preserve the trace), so
  `TV = ∑_o (p_H(o) − p_S(o))⁺ ≤ δ ∑_o p_H(o) = δ` (`tv_le_of_lower`).

## Main results

* `tv_le_of_lower`: the total variation bound from a one-sided multiplicative bound.
* `kOutput_rep`, `avg_kOutput`: the expansion of the output state and of its average.
* `wordErrLe_of_choi_lower`: `J_S − (1 − δ) J_H ⪰ 0` and `0 ≤ δ` give `WordErrLe (lawAvg S) w δ` for every word
  `w ∈ {U, Uᵀ}^r` and every `w ∈ {U†, Ū}^r`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Total variation from a one-sided bound -/

/-- If `a ≥ (1 − δ) b` pointwise, `b ≥ 0`, `δ ≥ 0` and both sum to `1`, then `TV(a, b) ≤ δ`. -/
theorem tv_le_of_lower {Ω : Type*} [Fintype Ω] (a b : Ω → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ o, 0 ≤ b o)
    (hab : ∀ o, (1 - δ) * b o ≤ a o) (ha1 : ∑ o, a o = 1) (hb1 : ∑ o, b o = 1) : tv a b ≤ δ := by
  unfold tv
  have h : ∀ o, |a o - b o| ≤ (a o - b o) + 2 * δ * b o := fun o => by
    rcases le_total 0 (a o - b o) with h | h
    · rw [abs_of_nonneg h]; nlinarith [mul_nonneg hδ (hb o)]
    · rw [abs_of_nonpos h]; nlinarith [hab o]
  have hs := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => h o
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ha1, hb1] at hs
  linarith

/-! ## Coefficients -/

/-- `z` for forward queries, `z̄` for backward ones. -/
def cf (fw : Bool) (z : ℂ) : ℂ := if fw then z else star z

theorem cf_mul (fw : Bool) (a b : ℂ) : cf fw (a * b) = cf fw a * cf fw b := by
  cases fw
  · simp [cf, star_mul']
  · simp [cf]

theorem cf_one (fw : Bool) : cf fw 1 = 1 := by
  cases fw <;> simp [cf]

theorem continuous_cf (fw : Bool) : Continuous (cf fw) := by
  cases fw
  · exact (continuous_star : Continuous fun z : ℂ => star z).congr fun z => by simp [cf]
  · exact continuous_id.congr fun z => by simp [cf]

theorem Query.apply_cf {ι : Type*} {Q : Query} {fw : Bool} (h : Q.forward = fw) (U : Matrix ι ι ℂ) (i j : ι) :
    Q.apply U i j = cf fw (U (Q.idx (i, j)).1 (Q.idx (i, j)).2) := by
  cases fw
  · rw [Query.apply_bwd h]; simp [cf]
  · rw [Query.apply_fwd h]; simp [cf]

theorem vecT_snoc (r : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) (s : TIdx n q r) (a b : Reg n q) :
    vecT (r + 1) U ((Fin.snoc s.1 a : Fin (r + 1) → Reg n q), (Fin.snoc s.2 b : Fin (r + 1) → Reg n q)) =
      vecT r U s * U a b := by
  simp [vecT, Fin.prod_univ_castSucc]

theorem continuous_vecT (r : ℕ) (s : TIdx n q r) {G : Type*} [TopologicalSpace G]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) : Continuous fun g => vecT r (Ψ g) s :=
  continuous_finsetProd _ fun _ _ => hΨ.matrix_elem _ _

/-! ## Expansion along Kraus paths -/

section Rep

variable {α : Type} [Fintype α] [DecidableEq α] {κ : Type} [Fintype κ]

theorem queryStep_sum (Q : Query) (U : Matrix (Reg n q) (Reg n q) ℂ)
    (K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ) {I : Type} [Fintype I]
    (A : I → Matrix (Reg n q × α) (Reg n q × α) ℂ) (ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    queryStep Q U K (∑ i, A i * ρ * (A i)ᴴ) =
      ∑ p : I × κ, ((Q.apply U ⊗ₖ (1 : Matrix α α ℂ)) * K p.2 * A p.1) * ρ *
        ((Q.apply U ⊗ₖ (1 : Matrix α α ℂ)) * K p.2 * A p.1)ᴴ := by
  unfold queryStep krausApply
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- Left multiplication by `Q(U) ⊗ 1` and `M`, expanded in the entries of `U`. -/
theorem kron_mul_sum {T : Type} [Fintype T] {fw : Bool} {Q : Query} (hQ : Q.forward = fw)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (M : Matrix (Reg n q × α) (Reg n q × α) ℂ) (c : T → ℂ)
    (N : T → Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    (Q.apply U ⊗ₖ (1 : Matrix α α ℂ)) * M * (∑ t, c t • N t) =
      ∑ x : (Reg n q × Reg n q) × T, (cf fw (U (Q.idx x.1).1 (Q.idx x.1).2) * c x.2) •
        (Dm α x.1.1 x.1.2 * M * N x.2) := by
  rw [kron_one_expand]
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.smul_sum, Query.apply_cf hQ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm]

/-- The `r` rounds of a fixed word, all forward (`fw = true`) or all backward (`fw = false`), as a sum over Kraus
paths `i` of `A_i ρ A_i†`, with `A_i = ∑_t c_t(U) N_{i,t}` and `c_t(U)` the entry `e t` of `U^{⊗r}`, conjugated for
backward words. -/
theorem foldl_rep (fw : Bool) (ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    ∀ (r : ℕ) (w : Word r), (∀ j, (w j).forward = fw) →
      ∀ K : Fin r → κ → Matrix (Reg n q × α) (Reg n q × α) ℂ,
      ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T) (N : I → T → Matrix (Reg n q × α) (Reg n q × α) ℂ)
        (e : T → TIdx n q r), ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
        Fin.foldl r (fun X j => queryStep (w j) U (K j) X) ρ =
          ∑ i, (∑ t, cf fw (vecT r U (e t)) • N i t) * ρ * (∑ t, cf fw (vecT r U (e t)) • N i t)ᴴ
  | 0, _, _, _ => ⟨Unit, Unit, inferInstance, inferInstance, fun _ _ => 1, fun _ => (Fin.elim0, Fin.elim0),
      fun U => by simp [vecT, cf_one]⟩
  | r + 1, w, hw, K => by
    obtain ⟨I, T, _, _, N, e, h⟩ :=
      foldl_rep fw ρ r (fun j => w j.castSucc) (fun j => hw _) (fun j => K j.castSucc)
    refine ⟨I × κ, (Reg n q × Reg n q) × T, inferInstance, inferInstance,
      fun p x => Dm α x.1.1 x.1.2 * K (Fin.last r) p.2 * N p.1 x.2,
      fun x => ((Fin.snoc (e x.2).1 ((w (Fin.last r)).idx x.1).1 : Fin (r + 1) → Reg n q),
        (Fin.snoc (e x.2).2 ((w (Fin.last r)).idx x.1).2 : Fin (r + 1) → Reg n q)), fun U => ?_⟩
    have hA : ∀ p : I × κ,
        (∑ x : (Reg n q × Reg n q) × T,
          cf fw (vecT (r + 1) U ((Fin.snoc (e x.2).1 ((w (Fin.last r)).idx x.1).1 : Fin (r + 1) → Reg n q),
            (Fin.snoc (e x.2).2 ((w (Fin.last r)).idx x.1).2 : Fin (r + 1) → Reg n q))) •
            (Dm α x.1.1 x.1.2 * K (Fin.last r) p.2 * N p.1 x.2)) =
          (((w (Fin.last r)).apply U ⊗ₖ (1 : Matrix α α ℂ)) * K (Fin.last r) p.2 *
            (∑ t, cf fw (vecT r U (e t)) • N p.1 t)) := fun p => by
      rw [kron_mul_sum (hw _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [vecT_snoc, cf_mul, mul_comm]
    rw [Fin.foldl_succ_last]
    erw [h U]
    rw [queryStep_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hA p]

variable {Ω : Type*} [Fintype Ω]

theorem kOutput_rep (fw : Bool) {r : ℕ} (w : Word r) (hw : ∀ j, (w j).forward = fw) (c : KComb n q r α κ Ω) :
    ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T) (N : I → T → Matrix (Reg n q × α) (Reg n q × α) ℂ)
      (e : T → TIdx n q r), ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
      kOutput w c U =
        ∑ i, (∑ t, cf fw (vecT r U (e t)) • N i t) * c.ρ * (∑ t, cf fw (vecT r U (e t)) • N i t)ᴴ :=
  foldl_rep fw c.ρ r w hw c.K

/-! ## Trace -/

theorem trace_queryStep (Q : Query) {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitaryGroup (Reg n q) ℂ)
    {K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ} (hK : ∑ i, (K i)ᴴ * K i = 1)
    (X : Matrix (Reg n q × α) (Reg n q × α) ℂ) : (queryStep Q U K X).trace = X.trace := by
  have hY : Q.apply U ⊗ₖ (1 : Matrix α α ℂ) ∈ unitaryGroup (Reg n q × α) ℂ :=
    kron_one_mem_unitary (query_apply_mem Q hU)
  unfold queryStep
  rw [Matrix.trace_mul_cycle, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hY, Matrix.one_mul,
    trace_krausApply hK]

theorem trace_foldl {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitaryGroup (Reg n q) ℂ) :
    ∀ (r : ℕ) (w : Word r) (K : Fin r → κ → Matrix (Reg n q × α) (Reg n q × α) ℂ),
      (∀ j, ∑ i, (K j i)ᴴ * K j i = 1) → ∀ ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ,
      (Fin.foldl r (fun X j => queryStep (w j) U (K j) X) ρ).trace = ρ.trace
  | 0, _, _, _, _ => by simp
  | r + 1, w, K, hK, ρ => by
    rw [Fin.foldl_succ_last, trace_queryStep _ hU (hK _)]
    exact trace_foldl hU r (fun j => w j.castSucc) (fun j => K j.castSucc) (fun j => hK _) ρ

theorem sum_kProb {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) {U : Matrix (Reg n q) (Reg n q) ℂ}
    (hU : U ∈ unitaryGroup (Reg n q) ℂ) : ∑ o, kProb w c U o = 1 := by
  unfold kProb
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, c.M_sum, Matrix.one_mul]
  have : (kOutput w c U).trace = 1 := by
    rw [← c.ρ_trace]
    exact trace_foldl hU r w c.K c.K_tp c.ρ
  rw [this, Complex.one_re]

/-! ## Averages -/

variable {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]

/-- The `r`-fold Choi matrix of the ensemble `Ψ_* μ`. -/
def choiOf (r : ℕ) (μ : Measure G) (Ψ : G → Matrix (Reg n q) (Reg n q) ℂ) : Matrix (TIdx n q r) (TIdx n q r) ℂ :=
  choiT r fun F => ∫ g, F (Ψ g) ∂μ

omit [DecidableEq α] [MeasurableSpace G] [CompactSpace G] [OpensMeasurableSpace G] in
theorem continuous_rep {fw : Bool} {r : ℕ} {I T : Type} [Fintype I] [Fintype T]
    (N : I → T → Matrix (Reg n q × α) (Reg n q × α) ℂ) (e : T → TIdx n q r) (ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ)
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    Continuous fun g => ∑ i, (∑ t, cf fw (vecT r (Ψ g) (e t)) • N i t) * ρ *
      (∑ t, cf fw (vecT r (Ψ g) (e t)) • N i t)ᴴ := by
  have hA : ∀ i, Continuous fun g => ∑ t, cf fw (vecT r (Ψ g) (e t)) • N i t := fun i =>
    continuous_finsetSum _ fun t _ => ((continuous_cf fw).comp (continuous_vecT r (e t) hΨ)).smul continuous_const
  exact continuous_finsetSum _ fun i _ =>
    ((hA i).matrix_mul continuous_const).matrix_mul (hA i).matrix_conjTranspose

omit [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G] in
theorem integral_coef (μ : Measure G) (fw : Bool) {r : ℕ} {T : Type} (e : T → TIdx n q r)
    (Ψ : G → Matrix (Reg n q) (Reg n q) ℂ) (t t' : T) :
    ∫ g, cf fw (vecT r (Ψ g) (e t)) * star (cf fw (vecT r (Ψ g) (e t'))) ∂μ = Pm fw e (choiOf r μ Ψ) t t' := by
  cases fw
  · simp only [Pm, cf, Bool.false_eq_true, ite_false, Matrix.map_apply, Matrix.submatrix_apply, choiOf, choiT,
      Matrix.of_apply, star_star]
    have h : star (∫ g, vecT r (Ψ g) (e t) * star (vecT r (Ψ g) (e t')) ∂μ) =
        ∫ g, star (vecT r (Ψ g) (e t) * star (vecT r (Ψ g) (e t'))) ∂μ := integral_conj.symm
    rw [h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp [star_mul']
  · simp [Pm, cf, choiOf, choiT]

omit [DecidableEq α] in
/-- The average output state over `Ψ_* μ` is `∑_i Phi (N_i) ρ (Pm fw e J)`, `J` the `r`-fold Choi matrix. -/
theorem avg_rep (μ : Measure G) [IsProbabilityMeasure μ] (fw : Bool) {r : ℕ} {I T : Type} [Fintype I] [Fintype T]
    (N : I → T → Matrix (Reg n q × α) (Reg n q × α) ℂ) (e : T → TIdx n q r) (ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ)
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    (Matrix.of fun x y => ∫ g, (∑ i, (∑ t, cf fw (vecT r (Ψ g) (e t)) • N i t) * ρ *
      (∑ t, cf fw (vecT r (Ψ g) (e t)) • N i t)ᴴ) x y ∂μ) = ∑ i, Phi (N i) ρ (Pm fw e (choiOf r μ Ψ)) := by
  have hc : ∀ t t', Continuous fun g => cf fw (vecT r (Ψ g) (e t)) * star (cf fw (vecT r (Ψ g) (e t'))) :=
    fun t t' => ((continuous_cf fw).comp (continuous_vecT r (e t) hΨ)).mul
      (continuous_star.comp ((continuous_cf fw).comp (continuous_vecT r (e t') hΨ)))
  have hint : ∀ t t' (z : ℂ), Integrable
      (fun g => cf fw (vecT r (Ψ g) (e t)) * star (cf fw (vecT r (Ψ g) (e t'))) * z) μ :=
    fun t t' z => Rqc.integrable_of_continuous μ ((hc t t').mul continuous_const)
  ext x y
  simp only [expand_sandwich, Matrix.of_apply, Phi, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ =>
    hint t t' _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ => hint t t' _]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ fun t' _ => hint t t' _]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [integral_mul_const, integral_coef]

end Rep

/-! ## The adaptive step -/

section Adaptive

variable {α : Type} [Fintype α] [DecidableEq α] {κ : Type} [Fintype κ] {Ω : Type*} [Fintype Ω]
variable {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]

/-- One-sided Choi bound to total variation: if `J_μ ⪰ (1 − δ) J_H` (`r`-fold Choi matrices) and `0 ≤ δ`, every
experiment on a word in `{U, Uᵀ}^r` or in `{U†, Ū}^r` has outcome distributions within `δ` in total variation. -/
theorem tv_kProb_le (μ : Measure G) [IsProbabilityMeasure μ] {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ}
    (hΨ : Continuous Ψ) (hU : ∀ g, Ψ g ∈ unitaryGroup (Reg n q) ℂ) (fw : Bool) {r : ℕ} (w : Word r)
    (hw : ∀ j, (w j).forward = fw) {δ : ℝ} (hδ : 0 ≤ δ)
    (hJ : (choiOf r μ Ψ - ((1 - δ : ℝ) : ℂ) • haarChoi (n := n) (q := q) r).PosSemidef)
    (c : KComb n q r α κ Ω) :
    tv (fun o => ∫ g, kProb w c (Ψ g) o ∂μ)
      (fun o => ∫ U, kProb w c (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂haar (Reg n q)) ≤ δ := by
  obtain ⟨I, T, _, _, N, e, hrep⟩ := kOutput_rep fw w hw c
  have hcontG : Continuous fun g => kOutput w c (Ψ g) := by
    simp_rw [hrep]; exact continuous_rep N e c.ρ hΨ
  have hcontH : Continuous fun U : UG (Reg n q) => kOutput w c (U : Matrix (Reg n q) (Reg n q) ℂ) := by
    simp_rw [hrep]; exact continuous_rep N e c.ρ continuous_subtype_val
  -- average output states
  set σG := Matrix.of fun x y => ∫ g, kOutput w c (Ψ g) x y ∂μ with hσG
  set σH := Matrix.of fun x y => ∫ U : UG (Reg n q), kOutput w c (U : Matrix (Reg n q) (Reg n q) ℂ) x y
    ∂haar (Reg n q) with hσH
  have eG : σG = ∑ i, Phi (N i) c.ρ (Pm fw e (choiOf r μ Ψ)) := by
    rw [hσG, ← avg_rep μ fw N e c.ρ hΨ]; simp_rw [hrep]
  have eH : σH = ∑ i, Phi (N i) c.ρ (Pm fw e (haarChoi (n := n) (q := q) r)) := by
    rw [hσH, show haarChoi (n := n) (q := q) r = choiOf r (haar (Reg n q)) Subtype.val from rfl,
      ← avg_rep (haar (Reg n q)) fw N e c.ρ continuous_subtype_val]; simp_rw [hrep]
  have hPSD : (σG - ((1 - δ : ℝ) : ℂ) • σH).PosSemidef := by
    have : σG - ((1 - δ : ℝ) : ℂ) • σH =
        ∑ i, Phi (N i) c.ρ (Pm fw e (choiOf r μ Ψ - ((1 - δ : ℝ) : ℂ) • haarChoi (n := n) (q := q) r)) := by
      rw [eG, eH, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Phi_smul, ← Phi_sub, Pm_sub_smul]
    rw [this]
    exact posSemidef_sum _ fun i _ => Phi_posSemidef _ c.ρ_psd (Pm_posSemidef _ _ hJ)
  -- probabilities
  have pG : ∀ o, ∫ g, kProb w c (Ψ g) o ∂μ = (c.M o * σG).trace.re := fun o =>
    integral_re_trace_mul μ (c.M o) _ fun x y => Rqc.integrable_of_continuous μ (hcontG.matrix_elem x y)
  have pH : ∀ o, ∫ U : UG (Reg n q), kProb w c (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂haar (Reg n q) =
      (c.M o * σH).trace.re := fun o =>
    integral_re_trace_mul _ (c.M o) _ fun x y => Rqc.integrable_of_continuous _ (hcontH.matrix_elem x y)
  have kcG : ∀ o, Continuous fun g => kProb w c (Ψ g) o := fun o =>
    Complex.continuous_re.comp (continuous_const.matrix_mul hcontG).matrix_trace
  have kcH : ∀ o, Continuous fun U : UG (Reg n q) => kProb w c (U : Matrix (Reg n q) (Reg n q) ℂ) o := fun o =>
    Complex.continuous_re.comp (continuous_const.matrix_mul hcontH).matrix_trace
  refine tv_le_of_lower _ _ hδ (fun o => integral_nonneg fun U => ?_) (fun o => ?_) ?_ ?_
  · exact re_trace_mul_nonneg (c.M_psd o) (hrep _ ▸ posSemidef_sum _ fun i _ =>
      c.ρ_psd.mul_mul_conjTranspose_same _)
  · have h := re_trace_mul_nonneg (c.M_psd o) hPSD
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul] at h
    simp only [smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h
    rw [pG, pH]
    linarith
  · rw [← integral_finsetSum _ fun o _ => Rqc.integrable_of_continuous μ (kcG o)]
    simp_rw [sum_kProb w c (hU _)]
    simp
  · rw [← integral_finsetSum _ fun o _ => Rqc.integrable_of_continuous _ (kcH o)]
    simp_rw [sum_kProb w c (Subtype.prop _)]
    simp

end Adaptive

/-- The adaptive step (TEX Theorem 11, step (2)), one-sided: if `J_S − (1 − δ) J_H ⪰ 0` for the `r`-fold Choi
matrices of `ν_S` and of Haar, and `0 ≤ δ`, then every word in `{U, Uᵀ}^r` (`fw = true`) or in `{U†, Ū}^r`
(`fw = false`) has error at most `δ` (half trace norm). -/
theorem wordErrLe_of_choi_lower {L : ℕ} (S : Fin L → Edge n) (fw : Bool) {r : ℕ} (w : Word r)
    (hw : ∀ j, (w j).forward = fw) {δ : ℝ} (hδ : 0 ≤ δ)
    (hJ : (lawChoi (q := q) r S - ((1 - δ : ℝ) : ℂ) • haarChoi r).PosSemidef) :
    WordErrLe (lawAvg (q := q) S) w δ := by
  intro α κ Ω _ _ _ _ _ c
  exact tv_kProb_le (gateMeasure q L) (continuous_circuit S) (fun g => circuit_mem_unitary S g) fw w hw hδ hJ c

end StrongKDesign
