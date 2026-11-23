import ExactEntropy.Walk.Process
import RqcLean.Channel.HaarStep
import RqcLean.Circuit.Chain

/-!
# The monitored walk as an `Rqc.Chain`

`Walk.X B t V` (with `V : Fin t → U(d)`, the newest unitary in slot `0`) is the chain of the one-step
map `HaarStep.step B U X = B† U† X U B` driven by i.i.d. Haar unitaries, started at `X_0 = 1`:

* `X_cons`: `X_{t+1}(cons u V) = step B u (X_t V)`;
* `X_eq_chain`: `X B t V = Rqc.Chain.chain (step B) 1 t (V ∘ Fin.rev)` (`Rqc.Chain.chain` applies slot `0`
  first, the walk applies it last), so `Walk.P t`-integrals are `Rqc.Chain` path integrals
  (`integral_X_eq_chain`, by `Rqc.Chain.integral_eq_chain`);
* `chainIntegrable_of_continuous_X` (`Chain.ChainIntegrable.of_continuous_process`): an observable `f` with
  `V ↦ f (X B t V)` continuous for every `t` is integrable along the chain, which is all that the generic
  Markov/telescope results of `Rqc.Chain` (`integral_chain`, `tower`, `var_telescope`) require.

The general facts about *newest-first* processes (a process `X` with `X (t+1) (cons u V) = φ u (X t V)` is the
chain read through `Fin.rev`) are in the second half of this file, in the namespace `Chain`.
-/

open MeasureTheory Matrix Rqc

noncomputable section

/-! ## Newest-first processes are chains -/

namespace Chain

open Rqc.Chain

variable {G S : Type*}

/-- With the newest gate in slot `0`, `X_{t+1}(cons u V) = φ u (X_t V)`: this is `chain` composed with
`Fin.rev`. -/
theorem chain_comp_rev_cons (φ : G → S → S) (x : S) {t : ℕ} (u : G) (V : Fin t → G) :
    chain φ x (t + 1) ((Fin.cons u V : Fin (t + 1) → G) ∘ Fin.rev)
      = φ u (chain φ x t (V ∘ Fin.rev)) := by
  rw [chain_succ_last]
  have h1 : ((Fin.cons u V : Fin (t + 1) → G) ∘ Fin.rev) (Fin.last t) = u := by simp
  have h2 : Fin.init ((Fin.cons u V : Fin (t + 1) → G) ∘ Fin.rev) = V ∘ Fin.rev := by
    funext i; simp [Fin.init, Fin.rev_castSucc]
  rw [h1, h2]

section Process

variable [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ] {φ : G → S → S}
  {X : (t : ℕ) → (Fin t → G) → S} {x : S}

omit [MeasurableSpace G] [IsProbabilityMeasure μ] in
/-- **A newest-first process is a chain.**  If `X t V` starts at `x` and satisfies
`X (t+1) (cons u V) = φ u (X t V)`, then `X t V = chain φ x t (V ∘ Fin.rev)`. -/
theorem eq_chain_comp_rev (h0 : ∀ V, X 0 V = x)
    (hs : ∀ (t : ℕ) (u : G) (V : Fin t → G), X (t + 1) (Fin.cons u V) = φ u (X t V)) :
    ∀ (t : ℕ) (V : Fin t → G), X t V = chain φ x t (V ∘ Fin.rev)
  | 0, V => h0 V
  | t + 1, V => by
    rw [← Fin.cons_self_tail V, hs, chain_comp_rev_cons, eq_chain_comp_rev h0 hs t]

/-- the path integral of a function of a newest-first process is that of the chain:
`∫ F (X t V) dμ^t = ∫ F (chain φ x t g) dμ^t`. -/
theorem integral_eq_chain (h0 : ∀ V, X 0 V = x)
    (hs : ∀ (t : ℕ) (u : G) (V : Fin t → G), X (t + 1) (Fin.cons u V) = φ u (X t V))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : S → E) (t : ℕ) :
    ∫ V, F (X t V) ∂(Measure.pi fun _ : Fin t => μ)
      = ∫ g, F (chain φ x t g) ∂(Measure.pi fun _ : Fin t => μ) := by
  simp_rw [eq_chain_comp_rev h0 hs t]
  exact integral_comp_rev t fun g => F (chain φ x t g)

end Process

section ProcessTopology

variable [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [OpensMeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ] {φ : G → S → S}
  {X : (t : ℕ) → (Fin t → G) → S} {x : S} {E : Type*} [NormedAddCommGroup E]

/-- **Integrability for a newest-first process**: if `V ↦ f (X t V)` is continuous on the (compact) path
space for every `t`, then `f` is integrable along the chain. -/
theorem ChainIntegrable.of_continuous_process (h0 : ∀ V, X 0 V = x)
    (hs : ∀ (t : ℕ) (u : G) (V : Fin t → G), X (t + 1) (Fin.cons u V) = φ u (X t V))
    {f : S → E} (hf : ∀ t, Continuous fun V : Fin t → G => f (X t V)) : ChainIntegrable μ φ x f :=
  .of_continuous_comp fun s => by
    have h := (hf s).comp (continuous_pi fun i => continuous_apply (Fin.rev i)
      : Continuous fun g : Fin s → G => g ∘ Fin.rev)
    refine h.congr fun g => ?_
    simp only [Function.comp_apply, eq_chain_comp_rev h0 hs s (g ∘ Fin.rev), Function.comp_assoc]
    congr 3
    funext i
    simp [Fin.rev_rev]

end ProcessTopology

end Chain

namespace Walk

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `X_{t+1}(cons u V) = B† u† X_t(V) u B`: the newest unitary `u = U 0` acts last -/
theorem X_cons (t : ℕ) (u : UG d) (V : Fin t → UG d) :
    X B (t + 1) (Fin.cons u V) = HaarStep.step B u (X B t V) := by
  unfold X HaarStep.step
  rw [W_cons, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- the walk is the `Rqc.Chain` of `step B` from `1` (read with the newest gate first) -/
theorem X_eq_chain (t : ℕ) (V : Fin t → UG d) :
    X B t V = Chain.chain (HaarStep.step B) 1 t (V ∘ Fin.rev) :=
  Chain.eq_chain_comp_rev (fun V => X_zero B V) (fun t u V => X_cons B t u V) t V

/-- path integrals of functions of `X_t` are `Rqc.Chain` path integrals -/
theorem integral_X_eq_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Matrix (Fin d) (Fin d) ℂ → E)
    (t : ℕ) :
    ∫ V, F (X B t V) ∂P t
      = ∫ g, F (Chain.chain (HaarStep.step B) 1 t g) ∂(Measure.pi fun _ : Fin t => haarU) :=
  Chain.integral_eq_chain (fun V => X_zero B V) (fun t u V => X_cons B t u V) F t

/-- An observable whose composition with `X_t` is continuous on the path space for every `t` is
integrable along the chain of `step B`. -/
theorem chainIntegrable_of_continuous_X {E : Type*} [NormedAddCommGroup E]
    {f : Matrix (Fin d) (Fin d) ℂ → E} (hf : ∀ t, Continuous fun V => f (X B t V)) :
    Chain.ChainIntegrable haarU (HaarStep.step B) 1 f :=
  Chain.ChainIntegrable.of_continuous_process (fun V => X_zero B V) (fun t u V => X_cons B t u V) hf

end Walk
