import StrongKDesign.BlockMiddle.Defs
import StrongKDesign.Middle.Reduction
import RqcLean.Channel.TesterPerturb

/-!
# Total variation over POVM tests

Plan `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, work package 1. `TvLe X Y δ` (`BlockMiddle/Defs.lean`) bounds the
total variation of the outcome distributions of every POVM test on `X` and on `Y`. This file is the calculus of
that bound, in the difference form `DiffLe (X − Y) δ`.

## Main definitions

* `DiffLe D δ`: `½ Σ_o |re tr(M_o D)| ≤ δ` for every POVM `M`; `TvLe X Y δ ↔ DiffLe (X − Y) δ`.
* `ceComp F L`: the composition of the maps `F i` along the list `L`, head first.

## Main results

* `DiffLe.add`, `TvLe.trans`, `TvLe.symm`, `tvLe_self`: triangle inequality and symmetry;
* `parErrLe_of_tvLe`: total variation of the circuit channel against the global twirl on all states gives
  `ParErrLe` of the law of the schedule.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

section Diff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every POVM test sees `D` with `½ Σ_o |re tr(M_o D)| ≤ δ`. -/
def DiffLe (D : Matrix ι ι ℂ) (δ : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (M : Ω → Matrix ι ι ℂ), (∀ o, (M o).PosSemidef) → ∑ o, M o = 1 →
    (1 / 2 : ℝ) * ∑ o, |(M o * D).trace.re| ≤ δ

theorem tvLe_iff_diffLe {X Y : Matrix ι ι ℂ} {δ : ℝ} : TvLe X Y δ ↔ DiffLe (X - Y) δ := by
  have e : ∀ M : Matrix ι ι ℂ, (M * X).trace.re - (M * Y).trace.re = (M * (X - Y)).trace.re := fun M => by
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  simp only [TvLe, DiffLe, e]

theorem DiffLe.mono {D : Matrix ι ι ℂ} {δ δ' : ℝ} (h : DiffLe D δ) (hδ : δ ≤ δ') : DiffLe D δ' :=
  fun Ω _ M hM hs => (h Ω M hM hs).trans hδ

theorem DiffLe.add {D₁ D₂ : Matrix ι ι ℂ} {δ₁ δ₂ : ℝ} (h₁ : DiffLe D₁ δ₁) (h₂ : DiffLe D₂ δ₂) :
    DiffLe (D₁ + D₂) (δ₁ + δ₂) := by
  intro Ω _ M hM hs
  have e : ∀ o, (M o * (D₁ + D₂)).trace.re = (M o * D₁).trace.re + (M o * D₂).trace.re := fun o => by
    rw [Matrix.mul_add, trace_add, Complex.add_re]
  have h : ∑ o, |(M o * (D₁ + D₂)).trace.re| ≤ ∑ o, |(M o * D₁).trace.re| + ∑ o, |(M o * D₂).trace.re| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun o _ => by rw [e]; exact abs_add_le _ _
  have := h₁ Ω M hM hs
  have := h₂ Ω M hM hs
  nlinarith

theorem diffLe_zero : DiffLe (0 : Matrix ι ι ℂ) 0 := fun Ω _ M _ _ => by simp

theorem TvLe.mono {X Y : Matrix ι ι ℂ} {δ δ' : ℝ} (h : TvLe X Y δ) (hδ : δ ≤ δ') : TvLe X Y δ' :=
  tvLe_iff_diffLe.2 ((tvLe_iff_diffLe.1 h).mono hδ)

theorem TvLe.trans {X Y Z : Matrix ι ι ℂ} {δ₁ δ₂ : ℝ} (h₁ : TvLe X Y δ₁) (h₂ : TvLe Y Z δ₂) :
    TvLe X Z (δ₁ + δ₂) := by
  rw [tvLe_iff_diffLe] at *
  have := h₁.add h₂
  rwa [sub_add_sub_cancel] at this

theorem tvLe_self (X : Matrix ι ι ℂ) : TvLe X X 0 := by
  rw [tvLe_iff_diffLe, sub_self]; exact diffLe_zero

end Diff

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
