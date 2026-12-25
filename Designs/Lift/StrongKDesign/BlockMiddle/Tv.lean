import StrongKDesign.BlockMiddle.Defs
import StrongKDesign.Middle.Reduction
import RqcLean.Channel.EffectDistance

/-!
# From total variation over POVM tests to the parallel error

Plan `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, work package 1. `TvLe X Y δ` bounds the total variation of the outcome
distributions of every POVM test on `X` and on `Y`; the definition and its rules are in
`RqcLean/Channel/EffectDistance.lean`.

## Main definitions

* `ceComp F L`: the composition of the maps `F i` along the list `L`, head first.

## Main results

* `parErrLe_of_tvLe`: total variation of the circuit channel against the global twirl on all states gives
  `ParErrLe` of the law of the schedule.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Data processing -/

section Contr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The composition of the maps `F i` along `L`, head first. -/
def ceComp {κ : Type*} (F : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) :
    List κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
  | [] => LinearMap.id
  | i :: L => ceComp F L ∘ₗ F i

variable {κ : Type*} (F : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem ceComp_nil : ceComp F [] = LinearMap.id := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem ceComp_cons (i : κ) (L : List κ) : ceComp F (i :: L) = ceComp F L ∘ₗ F i := rfl

end Contr

/-! ## From total variation to the parallel error -/

section Par

variable {n q : ℕ}

/-- **`ParErrLe` from total variation on states**: if `chanList (List.ofFn S)` is `ε`-close to the global twirl on
every state with every reference, the parallel error of the law of `S` in the sector `(p, p')` is at most `ε`. -/
theorem parErrLe_of_tvLe {L : ℕ} (S : Fin L → Edge n) (p p' : ℕ) {ε : ℝ}
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ ∈ Rqc.stateSet (PReg n q p p' × α) → TvLe (chanList p p' α (List.ofFn S) ρ) (haarCE p p' α ρ) ε) :
    ParErrLe (lawAvg (q := q) S) p p' ε := by
  intro α Ω _ _ _ t
  have hρ : t.ρ ∈ Rqc.stateSet (PReg n q p p' × α) := ⟨t.ρ_psd, by rw [t.ρ_trace, Complex.one_re]⟩
  have e1 : ∀ o, lawAvg S (fun U => parProb t U o) = (t.M o * chanList p p' α (List.ofFn S) t.ρ).trace.re :=
    fun o => by rw [lawAvg_parProb, circChan_eq_chanList]
  have e2 : ∀ o, haarLaw (fun U => parProb t U o) = (t.M o * haarCE p p' α t.ρ).trace.re :=
    fun o => haarLaw_parProb p p' t o
  show (1 / 2 : ℝ) * ∑ o, |lawAvg S (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| ≤ ε
  simp only [e1, e2]
  exact h α t.ρ hρ Ω t.M t.M_psd t.M_sum

/-- The mirror form: the inverse law of `S` from the reversed edge list. -/
theorem parErrLe_inv_of_tvLe {L : ℕ} (S : Fin L → Edge n) (p p' : ℕ) {ε : ℝ}
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ ∈ Rqc.stateSet (PReg n q p p' × α) → TvLe (chanList p p' α (List.ofFn S).reverse ρ) (haarCE p p' α ρ) ε) :
    ParErrLe (lawInvAvg (q := q) S) p p' ε := by
  rw [lawInvAvg_eq_lawAvg_rev]
  refine parErrLe_of_tvLe (rev S) p p' fun α _ _ ρ hρ => ?_
  rw [chanList_ofFn_rev]
  exact h α ρ hρ

end Par

end StrongKDesign
