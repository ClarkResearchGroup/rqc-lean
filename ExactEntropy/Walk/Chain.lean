import ExactEntropy.Walk.Process
import ExactEntropy.HaarStep
import RqcLean.Circuit.Chain

/-!
# The monitored walk as an `Rqc.Chain`

`Walk.X B t V` (with `V : Fin t → U(d)`, the newest unitary in slot `0`) is the chain of the one-step
map `HaarTwirl.step B U X = B† U† X U B` driven by i.i.d. Haar unitaries, started at `X_0 = 1`:

* `X_cons`: `X_{t+1}(cons u V) = step B u (X_t V)`;
* `X_eq_chain`: `X B t V = Rqc.Chain.chain (step B) 1 t (V ∘ Fin.rev)` (`Rqc.Chain.chain` applies slot `0`
  first, the walk applies it last), so `Walk.P t`-integrals are `Rqc.Chain` path integrals
  (`integral_X_eq_chain`, by `Rqc.Chain.integral_eq_chain`);
* `chainIntegrable_of_continuous_X` (`Rqc.Chain.ChainIntegrable.of_continuous_process`): an observable `f` with `V ↦ f (X B t V)` continuous for every `t`
  is integrable along the chain, which is all that the generic Markov/telescope results of
  `Rqc.Chain` (`integral_chain`, `tower`, `var_telescope`) require.
-/

open MeasureTheory Matrix Rqc

noncomputable section

namespace Walk

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `X_{t+1}(cons u V) = B† u† X_t(V) u B`: the newest unitary `u = U 0` acts last -/
theorem X_cons (t : ℕ) (u : UG d) (V : Fin t → UG d) :
    X B (t + 1) (Fin.cons u V) = HaarTwirl.step B u (X B t V) := by
  unfold X HaarTwirl.step
  rw [W_cons, star_mul, star_mul]
  simp only [Matrix.mul_assoc]

/-- the walk is the `Rqc.Chain` of `step B` from `1` (read with the newest gate first) -/
theorem X_eq_chain (t : ℕ) (V : Fin t → UG d) :
    X B t V = Chain.chain (HaarTwirl.step B) 1 t (V ∘ Fin.rev) :=
  Chain.eq_chain_comp_rev (fun V => X_zero B V) (fun t u V => X_cons B t u V) t V

/-- path integrals of functions of `X_t` are `Rqc.Chain` path integrals -/
theorem integral_X_eq_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Matrix (Fin d) (Fin d) ℂ → E)
    (t : ℕ) :
    ∫ V, F (X B t V) ∂P t
      = ∫ g, F (Chain.chain (HaarTwirl.step B) 1 t g) ∂(Measure.pi fun _ : Fin t => haarU) :=
  Chain.integral_eq_chain (fun V => X_zero B V) (fun t u V => X_cons B t u V) F t

/-- An observable whose composition with `X_t` is continuous on the path space for every `t` is
integrable along the chain of `step B`. -/
theorem chainIntegrable_of_continuous_X {E : Type*} [NormedAddCommGroup E]
    {f : Matrix (Fin d) (Fin d) ℂ → E} (hf : ∀ t, Continuous fun V => f (X B t V)) :
    Chain.ChainIntegrable haarU (HaarTwirl.step B) 1 f :=
  Chain.ChainIntegrable.of_continuous_process (fun V => X_zero B V) (fun t u V => X_cons B t u V) hf

end Walk
