import ExactEntropy.Noisy.Proof

/-!
# Born versus forced measure transfer (Lemma T, core) for the effect chain started at `1`

Built on Theorems P and N(1) (`ExactEntropy/Noisy/Statement.lean`, proofs in `Noisy/Proof*.lean`).
Blueprint: `claude/born_forced_transfer.md`, Lemmas 1–2 (project docs).

**Setting.** `K` a finite Kraus family on `ℂ^d` with `tr L = d` (`L = Φ*(1) = ∑ Kᵢ†Kᵢ`), the effect chain
`X_t = chain K t 1 V` on the product Haar path space `P = pathMeasure t` (the *forced* measure).

* `bornDensity K t V = Z_t(V) = tr X_t(V) / d`;
* `bornMeasure K t = P.withDensity (ofReal ∘ Z_t)` is the *Born* measure `Q`, `dQ = Z_t dP`.

**Statements** (each is a closed `Prop` quantified over `d ≥ 2`, `ι`, `K`, `tr L = d`, `t`):

* `BornTransferProb`: `Z_t ≥ 0`, `E_P Z_t = 1` (Theorem P, first-moment part), `E_P (Z_t − 1)² = W_t − 1`
  (Theorem N(1), second-moment part, `W_t = (Wy K t).1`), and `Q` is a probability measure.
* `BornTransferTV`: `BornClose K t (W_t − 1)`, i.e. with `B = W_t − 1 = Var_P Z_t`:
  for every measurable event `A`, `|Q(A) − P(A)| ≤ ½ √B`;
  for every measurable `f` with `a ≤ f ≤ b`, `|E_Q f − E_P f| ≤ ((b − a)/2) √B`;
  for every measurable `f` with `|f| ≤ C`, `|E_Q f − E_P f| ≤ C √B`.
* `BornTransferExplicit` (`purity K < 1`): `BornClose K t (exp (t ε ȳ) − 1)`, `ȳ = v*/(1 − p)`, the same
  exponential as in `TheoremN1explicit`.
* `BornTransferCrude` (no purity hypothesis): `BornClose K t (exp (t v♯/(d+1)) − 1)`, from the cap
  `ŷ_t ≤ (d − 1) W_t` (`tr X² ≤ (tr X)²` for `X ⪰ 0`), i.e. `W_{t+1} ≤ (1 + ε (d − 1)) W_t`,
  `ε (d − 1) = v♯/(d + 1)`.

Proofs follow the statements.
-/

open Matrix MeasureTheory Rqc
open scoped ComplexOrder

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

/-! ## Statements -/

section Statements

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- the Born/forced likelihood ratio `Z_t(V) = tr X_t(V) / d` of the effect chain started at `1` -/
def bornDensity (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (V : Fin t → U d) : ℝ :=
  (chain K t 1 V).trace.re / d

/-- the Born measure `dQ = Z_t dP` on path space, `P = pathMeasure t` the forced measure -/
def bornMeasure (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) : Measure (Fin t → U d) :=
  (pathMeasure t).withDensity fun V => ENNReal.ofReal (bornDensity K t V)

/-- `Q = bornMeasure K t` and `P = pathMeasure t` are close, with variance budget `B`: events differ by at most
`√B / 2`, expectations of functions with values in `[a, b]` by at most `(b − a)/2 · √B`, and of functions
with `|f| ≤ C` by at most `C √B`. -/
def BornClose (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (B : ℝ) : Prop :=
  (∀ A : Set (Fin t → U d), MeasurableSet A →
      |(bornMeasure K t A).toReal - (pathMeasure t A).toReal| ≤ Real.sqrt B / 2)
  ∧ (∀ (f : (Fin t → U d) → ℝ) (a b : ℝ), Measurable f → (∀ V, a ≤ f V ∧ f V ≤ b) →
      |∫ V, f V ∂(bornMeasure K t) - ∫ V, f V ∂(pathMeasure t)| ≤ (b - a) / 2 * Real.sqrt B)
  ∧ (∀ (f : (Fin t → U d) → ℝ) (C : ℝ), Measurable f → (∀ V, |f V| ≤ C) →
      |∫ V, f V ∂(bornMeasure K t) - ∫ V, f V ∂(pathMeasure t)| ≤ C * Real.sqrt B)

/-- **(a), (b): the Born measure is a probability measure.** `Z_t ≥ 0`, `E_P Z_t = 1`,
`Var_P Z_t = E_P (Z_t − 1)² = W_t − 1`, and `Q = P.withDensity Z_t` is a probability measure. -/
def BornTransferProb : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → ∀ t : ℕ,
      (∀ V, 0 ≤ bornDensity K t V)
      ∧ ∫ V, bornDensity K t V ∂(pathMeasure t) = 1
      ∧ ∫ V, (bornDensity K t V - 1) ^ 2 ∂(pathMeasure t) = (Wy K t).1 - 1
      ∧ IsProbabilityMeasure (bornMeasure K t)

/-- **(c): total-variation bound with the exact variance.** `Var_P Z_t = W_t − 1`, `W_t = (Wy K t).1`. In
particular `|Q(A) − P(A)| ≤ ½ √(W_t − 1)` for every measurable `A`. -/
def BornTransferTV : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → ∀ t : ℕ, BornClose K t ((Wy K t).1 - 1)

/-- **(d): explicit form** (`p < 1`, `ȳ = v*/(1 − p)`): `W_t ≤ exp (t ε ȳ)`. -/
def BornTransferExplicit : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → purity K < 1 → ∀ t : ℕ,
      BornClose K t (Real.exp (t * epsK K * (vS K / (1 - purity K))) - 1)

/-- **Crude bound**, no hypothesis on the purity: `W_t ≤ exp (t v♯/(d + 1))`, `v♯ = tr (Φ(1) − 1)²/d`. -/
def BornTransferCrude : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → ∀ t : ℕ,
      BornClose K t (Real.exp (t * (vF K / ((d : ℝ) + 1))) - 1)

end Statements

/-! ## Proofs -/

section Proofs

variable {d : ℕ} {ι : Type} [Fintype ι]

theorem bornDensity_nonneg (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (V : Fin t → U d) :
    0 ≤ bornDensity K t V := by
  have h := chain_posSemidef K t 1 V Matrix.PosSemidef.one
  unfold bornDensity
  exact div_nonneg (Complex.nonneg_iff.mp h.trace_nonneg).1 (Nat.cast_nonneg d)

theorem continuous_bornDensity (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) :
    Continuous (bornDensity K t) := by
  unfold bornDensity
  exact (Complex.continuous_re.comp (continuous_chain_one K t).matrix_trace).div_const _

theorem integrable_of_continuous_path {t : ℕ} {g : (Fin t → U d) → ℝ} (hg : Continuous g) :
    Integrable g (pathMeasure t) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `E_P Z_t = 1`, from the first-moment part of Theorem P -/
theorem integral_bornDensity (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d)
    (hL : (Lst K).trace.re = d) (t : ℕ) : ∫ V, bornDensity K t V ∂(pathMeasure t) = 1 := by
  have hdC := natCast_ne_zero_of_two_le hd
  have hherm : ∀ V, (chain K t 1 V).IsHermitian := fun V =>
    (chain_posSemidef K t 1 V Matrix.PosSemidef.one).1
  have h := integral_chain_real K (fun Y => Y.trace.re / d) (fun Y => (1 / (d : ℂ)) * Y.trace)
    (continuous_const.mul continuous_id.matrix_trace) t 1 (fun V => by
      rw [Complex.ofReal_div, trace_ofReal_re (hherm V)]
      push_cast; ring)
  show ∫ V, (chain K t 1 V).trace.re / d ∂(pathMeasure t) = 1
  rw [h, Ek_const_mul, (theoremP d hd ι K t 1).2, trace_Lst_eq K hL, div_self hdC, one_pow, one_mul,
    Matrix.trace_one, Fintype.card_fin, one_div, inv_mul_cancel₀ hdC, Complex.one_re]

/-- `E_P Z_t² = W_t` and `E_P (Z_t − 1)² = W_t − 1` -/
theorem integral_bornDensity_sub_one_sq (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d)
    (hL : (Lst K).trace.re = d) (t : ℕ) :
    ∫ V, (bornDensity K t V - 1) ^ 2 ∂(pathMeasure t) = (Wy K t).1 - 1 := by
  have hZ2 : ∫ V, bornDensity K t V ^ 2 ∂(pathMeasure t) = (Wy K t).1 := (theoremN1 d hd ι K hL t).1
  have hZ1 := integral_bornDensity K hd hL t
  have hZc := continuous_bornDensity K t
  have hi2 : Integrable (fun V => bornDensity K t V ^ 2) (pathMeasure t) :=
    integrable_of_continuous_path (hZc.pow 2)
  have hi1 : Integrable (fun V => 2 * bornDensity K t V) (pathMeasure t) :=
    (integrable_of_continuous_path hZc).const_mul 2
  have e : (fun V => (bornDensity K t V - 1) ^ 2)
      = fun V => (bornDensity K t V ^ 2 - 2 * bornDensity K t V) + 1 := by funext V; ring
  have hi3 : Integrable (fun V => bornDensity K t V ^ 2 - 2 * bornDensity K t V) (pathMeasure t) :=
    hi2.sub hi1
  rw [e, integral_add hi3 (integrable_const _), integral_sub hi2 hi1, integral_const_mul, hZ2, hZ1]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

theorem isProbabilityMeasure_bornMeasure (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d)
    (hL : (Lst K).trace.re = d) (t : ℕ) : IsProbabilityMeasure (bornMeasure K t) := by
  refine ⟨?_⟩
  unfold bornMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_path (continuous_bornDensity K t))
      (ae_of_all _ (bornDensity_nonneg K t)), integral_bornDensity K hd hL t, ENNReal.ofReal_one]

/-- `∫ f dQ = ∫ Z f dP` -/
theorem integral_bornMeasure (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (f : (Fin t → U d) → ℝ) :
    ∫ V, f V ∂(bornMeasure K t) = ∫ V, bornDensity K t V * f V ∂(pathMeasure t) := by
  have hm : Measurable fun V => ENNReal.ofReal (bornDensity K t V) :=
    ENNReal.measurable_ofReal.comp (continuous_bornDensity K t).measurable
  unfold bornMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun V => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (bornDensity_nonneg K t V)]

/-- `E |g| ≤ √(E g²)` for a continuous `g` on the probability space -/
theorem integral_abs_le_sqrt {t : ℕ} {g : (Fin t → U d) → ℝ} (hg : Continuous g) :
    ∫ V, |g V| ∂(pathMeasure t) ≤ Real.sqrt (∫ V, g V ^ 2 ∂(pathMeasure t)) := by
  set m := ∫ V, |g V| ∂(pathMeasure t) with hm
  have hgc : Continuous fun V => |g V| := hg.abs
  have h0 : 0 ≤ ∫ V, (|g V| - m) ^ 2 ∂(pathMeasure t) :=
    integral_nonneg fun V => sq_nonneg _
  have hi2 : Integrable (fun V => |g V| ^ 2) (pathMeasure t) := integrable_of_continuous_path (hgc.pow 2)
  have hi1 : Integrable (fun V => 2 * m * |g V|) (pathMeasure t) :=
    (integrable_of_continuous_path hgc).const_mul _
  have e : (fun V => (|g V| - m) ^ 2) = fun V => (|g V| ^ 2 - 2 * m * |g V|) + m ^ 2 := by
    funext V; ring
  have hi3 : Integrable (fun V => |g V| ^ 2 - 2 * m * |g V|) (pathMeasure t) := hi2.sub hi1
  rw [e, integral_add hi3 (integrable_const _), integral_sub hi2 hi1, integral_const_mul,
    ← hm] at h0
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sq_abs] at h0
  exact (le_abs_self m).trans (Real.abs_le_sqrt (by nlinarith))

/-- the abstract transfer: `E_P Z = 1` and `E_P (Z − 1)² ≤ B` give `BornClose` -/
theorem bornClose_of_var (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) {B : ℝ}
    (h1 : ∫ V, bornDensity K t V ∂(pathMeasure t) = 1)
    (h2 : ∫ V, (bornDensity K t V - 1) ^ 2 ∂(pathMeasure t) ≤ B) : BornClose K t B := by
  set Z := bornDensity K t with hZdef
  have hZc : Continuous Z := continuous_bornDensity K t
  have hZi : Integrable Z (pathMeasure t) := integrable_of_continuous_path hZc
  have hZ1i : Integrable (fun V => Z V - 1) (pathMeasure t) := hZi.sub (integrable_const _)
  have hE : ∫ V, (Z V - 1) ∂(pathMeasure t) = 0 := by
    rw [integral_sub hZi (integrable_const _), h1]
    simp
  -- E |Z − 1| ≤ √B
  have habs : ∫ V, |Z V - 1| ∂(pathMeasure t) ≤ Real.sqrt B :=
    (integral_abs_le_sqrt (hZc.sub continuous_const)).trans (Real.sqrt_le_sqrt h2)
  -- main estimate
  have key : ∀ (f : (Fin t → U d) → ℝ) (a b : ℝ), Measurable f → (∀ V, a ≤ f V ∧ f V ≤ b) →
      |∫ V, f V ∂(bornMeasure K t) - ∫ V, f V ∂(pathMeasure t)| ≤ (b - a) / 2 * Real.sqrt B := by
    intro f a b hf hab
    have hfb : ∀ V, ‖f V‖ ≤ max |a| |b| := fun V => by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [(hab V).1, neg_abs_le a, le_max_left |a| |b|]
      · linarith [(hab V).2, le_abs_self b, le_max_right |a| |b|]
    have hfi : Integrable f (pathMeasure t) :=
      Integrable.of_bound hf.aestronglyMeasurable (max |a| |b|) (ae_of_all _ hfb)
    have hZfi : Integrable (fun V => Z V * f V) (pathMeasure t) :=
      hZi.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hfb)
    set m := (a + b) / 2 with hm
    -- E_Q f − E_P f = E_P [(Z − 1)(f − m)]
    have hdiff : ∫ V, f V ∂(bornMeasure K t) - ∫ V, f V ∂(pathMeasure t)
        = ∫ V, (Z V - 1) * (f V - m) ∂(pathMeasure t) := by
      have e : (fun V => (Z V - 1) * (f V - m)) = fun V => (Z V * f V - f V) - m * (Z V - 1) := by
        funext V; ring
      have hi3 : Integrable (fun V => m * (Z V - 1)) (pathMeasure t) := hZ1i.const_mul m
      have hi4 : Integrable (fun V => Z V * f V - f V) (pathMeasure t) := hZfi.sub hfi
      rw [e, integral_sub hi4 hi3, integral_sub hZfi hfi, integral_const_mul, hE,
        integral_bornMeasure]
      ring
    rw [hdiff]
    have hbound : ∀ V, ‖(Z V - 1) * (f V - m)‖ ≤ (b - a) / 2 * |Z V - 1| := by
      intro V
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      have : |f V - m| ≤ (b - a) / 2 := by
        rw [abs_le]
        constructor <;> linarith [(hab V).1, (hab V).2]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hgi : Integrable (fun V => (b - a) / 2 * |Z V - 1|) (pathMeasure t) :=
      (integrable_of_continuous_path (hZc.sub continuous_const).abs).const_mul _
    have hba : 0 ≤ (b - a) / 2 := by
      have := (hab (Classical.arbitrary _)).1
      have := (hab (Classical.arbitrary _)).2
      linarith
    calc |∫ V, (Z V - 1) * (f V - m) ∂(pathMeasure t)|
        = ‖∫ V, (Z V - 1) * (f V - m) ∂(pathMeasure t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ V, (b - a) / 2 * |Z V - 1| ∂(pathMeasure t) :=
          norm_integral_le_of_norm_le hgi (ae_of_all _ hbound)
      _ = (b - a) / 2 * ∫ V, |Z V - 1| ∂(pathMeasure t) := integral_const_mul _ _
      _ ≤ (b - a) / 2 * Real.sqrt B := mul_le_mul_of_nonneg_left habs hba
  refine ⟨?_, key, ?_⟩
  · intro A hA
    have h := key (A.indicator 1) 0 1 (measurable_const.indicator hA) (fun V => by
      by_cases hV : V ∈ A <;> simp [hV])
    rw [integral_indicator_one hA, integral_indicator_one hA] at h
    simpa [Measure.real, div_eq_mul_inv, mul_comm, mul_left_comm] using h
  · intro f C hf hC
    have h := key f (-C) C hf (fun V => abs_le.mp (hC V))
    have e : (C - -C) / 2 = C := by ring
    rwa [e] at h

/-! ### Bounds on `W_t` -/

theorem Wy_snd_nonneg (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d) (t : ℕ) :
    0 ≤ (Wy K t).2 := by
  rw [← (theoremN1 d hd ι K hL t).2.1]
  refine integral_nonneg fun V => div_nonneg ?_ (by positivity)
  have := N_nonneg_re (chain_posSemidef K t 1 V Matrix.PosSemidef.one).1
  linarith

theorem one_le_Wy_fst (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d) (t : ℕ) :
    1 ≤ (Wy K t).1 := by
  have h := integral_bornDensity_sub_one_sq K hd hL t
  have : 0 ≤ ∫ V, (bornDensity K t V - 1) ^ 2 ∂(pathMeasure t) := integral_nonneg fun V => sq_nonneg _
  linarith

theorem WyFrom_zero_eq_Wy (K : ι → Matrix (Fin d) (Fin d) ℂ) : ∀ t, WyFrom K 0 t = Wy K t
  | 0 => rfl
  | t + 1 => by simp only [WyFrom, Wy, WyFrom_zero_eq_Wy K t]

/-- explicit bound `W_t ≤ exp (t ε ȳ)` (the one inside `theoremN1explicit`), from `WyFrom_bounds` at `y₀ = 0` -/
theorem Wy_fst_le_exp (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d)
    (hp1 : purity K < 1) (t : ℕ) :
    (Wy K t).1 ≤ Real.exp (t * epsK K * (vS K / (1 - purity K))) := by
  have hpos : ∀ t, 0 ≤ (WyFrom K 0 t).2 := fun t => by
    rw [WyFrom_zero_eq_Wy]; exact Wy_snd_nonneg K hd hL t
  have h := (WyFrom_bounds K hd hp1 le_rfl hpos t).1
  rw [WyFrom_zero_eq_Wy] at h
  have e : epsK K * ((t : ℝ) * yBar K + 0 / (1 - purity K)) = t * epsK K * (vS K / (1 - purity K)) := by
    rw [zero_div, add_zero]; unfold yBar; ring
  rwa [e] at h

/-- cap: `ŷ_t ≤ (d − 1) W_t` (from `tr X² ≤ (tr X)²` for `X ⪰ 0`) -/
theorem Wy_snd_le (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d) (t : ℕ) :
    (Wy K t).2 ≤ ((d : ℝ) - 1) * (Wy K t).1 := by
  obtain ⟨h1, h2, -⟩ := theoremN1 d hd ι K hL t
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hc1 : Continuous fun V : Fin t → U d => (chain K t 1 V).trace.re :=
    Complex.continuous_re.comp (continuous_chain_one K t).matrix_trace
  have hc2 : Continuous fun V : Fin t → U d => (chain K t 1 V * chain K t 1 V).trace.re :=
    Complex.continuous_re.comp ((continuous_chain_one K t).matrix_mul (continuous_chain_one K t)).matrix_trace
  have hiN : Integrable (fun V : Fin t → U d => (d * (chain K t 1 V * chain K t 1 V).trace.re
      - (chain K t 1 V).trace.re ^ 2) / (d : ℝ) ^ 2) (pathMeasure t) :=
    integrable_of_continuous_path (((continuous_const.mul hc2).sub (hc1.pow 2)).div_const _)
  have hiZ : Integrable (fun V : Fin t → U d => ((d : ℝ) - 1) * ((chain K t 1 V).trace.re / d) ^ 2)
      (pathMeasure t) :=
    integrable_of_continuous_path (continuous_const.mul ((hc1.div_const _).pow 2))
  rw [← h2, ← h1, ← integral_const_mul]
  refine integral_mono hiN hiZ fun V => ?_
  have hq := trace_mul_self_le_sq (chain_posSemidef K t 1 V Matrix.PosSemidef.one)
  simp only
  rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- `W_t ≤ exp (t ε (d − 1))`, `ε (d − 1) = v♯/(d + 1)` -/
theorem Wy_fst_le_exp_crude (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d)
    (t : ℕ) : (Wy K t).1 ≤ Real.exp (t * (vF K / ((d : ℝ) + 1))) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : epsK K * ((d : ℝ) - 1) = vF K / ((d : ℝ) + 1) := by
    unfold epsK
    have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (d : ℝ) + 1 ≠ 0 := by linarith
    rw [show (d : ℝ) ^ 2 - 1 = ((d : ℝ) - 1) * ((d : ℝ) + 1) by ring]
    field_simp
  have hc0 : 0 ≤ epsK K * ((d : ℝ) - 1) := mul_nonneg (epsK_nonneg K hd) (by linarith)
  rw [← hc]
  induction t with
  | zero => simp [Wy]
  | succ t ih =>
    have hW0 : 0 ≤ (Wy K t).1 := by linarith [one_le_Wy_fst K hd hL t]
    have hy := Wy_snd_le K hd hL t
    calc (Wy K (t + 1)).1 = (Wy K t).1 + epsK K * (Wy K t).2 := rfl
      _ ≤ (Wy K t).1 * (1 + epsK K * ((d : ℝ) - 1)) := by
          nlinarith [mul_le_mul_of_nonneg_left hy (epsK_nonneg K hd)]
      _ ≤ Real.exp (t * (epsK K * ((d : ℝ) - 1))) * Real.exp (epsK K * ((d : ℝ) - 1)) :=
          mul_le_mul ih (by linarith [Real.add_one_le_exp (epsK K * ((d : ℝ) - 1))]) (by linarith) (Real.exp_pos _).le
      _ = Real.exp (((t + 1 : ℕ) : ℝ) * (epsK K * ((d : ℝ) - 1))) := by
          rw [← Real.exp_add]; push_cast; ring_nf

end Proofs

/-! ### The theorems -/

theorem bornTransferProb : BornTransferProb := by
  intro d hd ι _ K hL t
  exact ⟨bornDensity_nonneg K t, integral_bornDensity K hd hL t,
    integral_bornDensity_sub_one_sq K hd hL t, isProbabilityMeasure_bornMeasure K hd hL t⟩

theorem bornTransferTV : BornTransferTV := by
  intro d hd ι _ K hL t
  exact bornClose_of_var K t (integral_bornDensity K hd hL t)
    (integral_bornDensity_sub_one_sq K hd hL t).le

theorem bornTransferExplicit : BornTransferExplicit := by
  intro d hd ι _ K hL hp1 t
  refine bornClose_of_var K t (integral_bornDensity K hd hL t) ?_
  rw [integral_bornDensity_sub_one_sq K hd hL t]
  linarith [Wy_fst_le_exp K hd hL hp1 t]

theorem bornTransferCrude : BornTransferCrude := by
  intro d hd ι _ K hL t
  refine bornClose_of_var K t (integral_bornDensity K hd hL t) ?_
  rw [integral_bornDensity_sub_one_sq K hd hL t]
  linarith [Wy_fst_le_exp_crude K hd hL t]

end NoisyStatement

#print axioms NoisyStatement.bornTransferProb
#print axioms NoisyStatement.bornTransferTV
#print axioms NoisyStatement.bornTransferExplicit
#print axioms NoisyStatement.bornTransferCrude
