import Designs.Operational.Coherent.PureState
import RqcLean.Channel.Cascade.SecondOrder

/-!
# Coherent queries: the hybrid argument of the two-block lift

`coherent_hybrid_tv_le` is `StrongKDesign.hybrid_tv_le` for coherent queries, with the same bound.

**Difference from prescribed types.** `Q(g₁ᴴ g₂) = sndOp · fstOp`, and whether the first of the two calls goes to `g₁` or to
`g₂` depends on `Q`. In superposition a query is therefore three calls: `callA` to `g₁` (the first call for `Uᵀ, U†`),
`callB` to `g₂` (the first call for `U, Ū`, the second for `Uᵀ, U†`), `callC` to `g₁` (the second call for `U, Ū`).

**Why the count stays `2t + 1`.** Between `callC` of one query and `callA` of the next there is only a channel of Bob, so
both together are one call to `g₁`. The `callA` of the first query acts on a constant state and costs no more than the start
of the hybrid argument (`hdist_start_le`). So `t` queries cost `t` calls to `g₂`, `t` calls to `g₁`, and the start.

**Degrees.** The entries of the state no longer have one common bidegree. `DegLe d F` says that every entry is a sum of terms
of bidegrees `(a, b)` with `a + b ≤ d`; this is enough for `IsCoeff`.

**States.** Within query `j + 1`, `afterA` is the state after `callA` and `afterB` the state after `callB`; `cpsi` at `j + 1`
is the state after `callC` (`cpsi_succ_eq`). `midOp` is the call to `g₁` that leads from `afterB` of one query to `afterA` of
the next (`afterA_succ`).

## Main results

* `coherent_hybrid_tv_le`: the total variation bound.
* `outcome_mem_moments_right`, `outcome_mem_moments_left`: the outcome probabilities are moment functions of each factor.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q t : ℕ}

/-! ## Degree -/

/-- Functions that are sums of terms of bidegrees `(a, b)` with `a + b ≤ d`. -/
def degLe (n q d : ℕ) : Submodule ℂ (UG (Reg n q) → ℂ) := ⨆ (a : ℕ) (b : ℕ) (_ : a + b ≤ d), degSpan n q a b

/-- Every entry of `F` has degree at most `d`. -/
def DegLe {X : Type} (d : ℕ) (F : UG (Reg n q) → X → ℂ) : Prop := ∀ x, (fun g => F g x) ∈ degLe n q d

section Degree

theorem degSpan_le_degLe {a b d : ℕ} (h : a + b ≤ d) : degSpan n q a b ≤ degLe n q d := by
  unfold degLe
  exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le h le_rfl))

theorem degLe_le {d : ℕ} {S : Submodule ℂ (UG (Reg n q) → ℂ)} (h : ∀ a b, a + b ≤ d → degSpan n q a b ≤ S) :
    degLe n q d ≤ S := by
  unfold degLe
  exact iSup_le fun a => iSup_le fun b => iSup_le fun hab => h a b hab

theorem degLe_mono {d d' : ℕ} (h : d ≤ d') : degLe n q d ≤ degLe n q d' :=
  degLe_le fun _ _ hab => degSpan_le_degLe (hab.trans h)

theorem const_mem_degLe (c : ℂ) (d : ℕ) : (fun _ : UG (Reg n q) => c) ∈ degLe n q d :=
  degSpan_le_degLe (a := 0) (b := 0) (Nat.zero_le d) (const_mem_degSpan c)

/-- The functions `f` with `f * f' ∈ S`. -/
def mulComap (S : Submodule ℂ (UG (Reg n q) → ℂ)) (f' : UG (Reg n q) → ℂ) : Submodule ℂ (UG (Reg n q) → ℂ) where
  carrier := {f | f * f' ∈ S}
  add_mem' {a b} ha hb := by
    have ha' : a * f' ∈ S := ha
    have hb' : b * f' ∈ S := hb
    show (a + b) * f' ∈ S
    rw [add_mul]
    exact S.add_mem ha' hb'
  zero_mem' := by
    show (0 : UG (Reg n q) → ℂ) * f' ∈ S
    rw [zero_mul]
    exact S.zero_mem
  smul_mem' c a ha := by
    have ha' : a * f' ∈ S := ha
    have e : (c • a) * f' = c • (a * f') := by
      funext g
      show c * a g * f' g = c * (a g * f' g)
      ring
    show (c • a) * f' ∈ S
    rw [e]
    exact S.smul_mem c ha'

/-- Degrees add under products. -/
theorem mul_mem_degLe {d d' : ℕ} {f f' : UG (Reg n q) → ℂ} (hf : f ∈ degLe n q d) (hf' : f' ∈ degLe n q d') :
    f * f' ∈ degLe n q (d + d') := by
  have h₁ : ∀ a b, a + b ≤ d → ∀ g ∈ degSpan n q a b, f' * g ∈ degLe n q (d + d') := by
    intro a b hab g hg
    have hle : degLe n q d' ≤ mulComap (degLe n q (d + d')) g := by
      refine degLe_le fun a' b' hab' => ?_
      intro g' hg'
      have hs : a' + a + (b' + b) ≤ d + d' := by omega
      have h : g' * g ∈ degLe n q (d + d') := degSpan_le_degLe hs (mul_mem_degSpan hg' hg)
      exact h
    exact hle hf'
  have hle : degLe n q d ≤ mulComap (degLe n q (d + d')) f' := by
    refine degLe_le fun a b hab => ?_
    intro g hg
    have h : g * f' ∈ degLe n q (d + d') := by
      rw [mul_comm g f']
      exact h₁ a b hab g hg
    exact h
  exact hle hf

theorem DegLe.mono {X : Type} {d d' : ℕ} (h : d ≤ d') {F : UG (Reg n q) → X → ℂ} (hF : DegLe d F) : DegLe d' F :=
  fun x => degLe_mono h (hF x)

theorem DegLe.mulVec_const {X X' : Type} [Fintype X] {d : ℕ} {F : UG (Reg n q) → X → ℂ} (hF : DegLe d F)
    (M : Matrix X' X ℂ) : DegLe d fun g => M *ᵥ F g := fun x => by
  convert (degLe n q d).sum_mem (t := Finset.univ) fun y _ => (degLe n q d).smul_mem (M x y) (hF y) using 1
  funext g; simp [mulVec, dotProduct, Finset.sum_apply]

theorem DegLe.mulVec_linFam {X X' : Type} [Fintype X] {d d' e : ℕ} {F : UG (Reg n q) → X → ℂ} (hF : DegLe d F)
    {P : UG (Reg n q) → Matrix X' X ℂ} (hP : LinFam (degLe n q d') P) (h : d' + d ≤ e) :
    DegLe e fun g => P g *ᵥ F g := fun x => by
  have hxy (y : X) : ((fun g : UG (Reg n q) => P g x y) * fun g : UG (Reg n q) => F g y) ∈ degLe n q e :=
    degLe_mono h (mul_mem_degLe (hP x y) (hF y))
  convert (degLe n q e).sum_mem (t := Finset.univ) fun y _ => hxy y using 1
  funext g; simp [mulVec, dotProduct, Finset.sum_apply]

theorem DegLe.isCoeff {Y X : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k d : ℕ}
    (hτ : CarriesDeg τ k) (hd : d ≤ k) {F : UG (Reg n q) → X → ℂ} (hF : DegLe d F) : IsCoeff τ F := by
  have hle : degLe n q d ≤ coeffs τ := degLe_le fun a b hab => hτ a b (hab.trans hd)
  exact fun x => hle (hF x)

theorem linFam_const {ι ι' : Type} (M : Matrix ι ι' ℂ) (d : ℕ) : LinFam (degLe n q d) fun _ : UG (Reg n q) => M :=
  fun x y => const_mem_degLe (M x y) d

theorem linFam_of_degSpan {ι ι' : Type} {P : UG (Reg n q) → Matrix ι ι' ℂ}
    (h : ∃ a b, a + b = 1 ∧ LinFam (degSpan n q a b) P) : LinFam (degLe n q 1) P := by
  obtain ⟨a, b, hab, hP⟩ := h
  exact fun x y => degSpan_le_degLe (Nat.le_of_eq hab) (hP x y)

/-- A block-diagonal matrix has its entries in `S` when the blocks do. -/
theorem linFam_ctl {N : Type} [DecidableEq N] {S : Submodule ℂ (UG (Reg n q) → ℂ)} (f : N → Option Query)
    {P : UG (Reg n q) → Option Query → Matrix (Reg n q) (Reg n q) ℂ} (hP : ∀ o, LinFam S fun g => P g o) :
    LinFam S fun g => ctl f (P g) := by
  intro x y
  show (fun g : UG (Reg n q) => if x.2 = y.2 then P g (f x.2) x.1 y.1 else 0) ∈ S
  by_cases h : x.2 = y.2
  · have e : (fun g : UG (Reg n q) => if x.2 = y.2 then P g (f x.2) x.1 y.1 else 0) =
        fun g => P g (f x.2) x.1 y.1 := funext fun g => ite_eq_left h
    rw [e]
    exact hP (f x.2) x.1 y.1
  · have e : (fun g : UG (Reg n q) => if x.2 = y.2 then P g (f x.2) x.1 y.1 else 0) = 0 :=
      funext fun g => ite_eq_right h
    rw [e]
    exact S.zero_mem

end Degree

/-! ## The three calls of a query -/

/-- First call to `g₁`: `fstOp` for `Uᵀ, U†`, nothing otherwise. -/
def callA (o : Option Query) (g : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  o.elim 1 fun Q => if Q.fstTwo then 1 else Q.fstOp g

/-- Call to `g₂`: `fstOp` for `U, Ū`, `sndOp` for `Uᵀ, U†`. -/
def callB (o : Option Query) (g : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  o.elim 1 fun Q => if Q.fstTwo then Q.fstOp g else Q.sndOp g

/-- Second call to `g₁`: `sndOp` for `U, Ū`, nothing otherwise. -/
def callC (o : Option Query) (g : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  o.elim 1 fun Q => if Q.fstTwo then Q.sndOp g else 1

section Calls

theorem callA_of_true {Q : Query} (hQ : Q.fstTwo = true) (g : Matrix (Reg n q) (Reg n q) ℂ) : callA (some Q) g = 1 := by
  show (if Q.fstTwo then (1 : Matrix (Reg n q) (Reg n q) ℂ) else Q.fstOp g) = 1
  rw [ite_eq_left hQ]

theorem callA_of_false {Q : Query} (hQ : ¬ Q.fstTwo = true) (g : Matrix (Reg n q) (Reg n q) ℂ) :
    callA (some Q) g = Q.fstOp g := by
  show (if Q.fstTwo then (1 : Matrix (Reg n q) (Reg n q) ℂ) else Q.fstOp g) = Q.fstOp g
  rw [ite_eq_right hQ]

theorem callB_of_true {Q : Query} (hQ : Q.fstTwo = true) (g : Matrix (Reg n q) (Reg n q) ℂ) :
    callB (some Q) g = Q.fstOp g := by
  show (if Q.fstTwo then Q.fstOp g else Q.sndOp g) = Q.fstOp g
  rw [ite_eq_left hQ]

theorem callB_of_false {Q : Query} (hQ : ¬ Q.fstTwo = true) (g : Matrix (Reg n q) (Reg n q) ℂ) :
    callB (some Q) g = Q.sndOp g := by
  show (if Q.fstTwo then Q.fstOp g else Q.sndOp g) = Q.sndOp g
  rw [ite_eq_right hQ]

theorem callC_of_true {Q : Query} (hQ : Q.fstTwo = true) (g : Matrix (Reg n q) (Reg n q) ℂ) :
    callC (some Q) g = Q.sndOp g := by
  show (if Q.fstTwo then Q.sndOp g else (1 : Matrix (Reg n q) (Reg n q) ℂ)) = Q.sndOp g
  rw [ite_eq_left hQ]

theorem callC_of_false {Q : Query} (hQ : ¬ Q.fstTwo = true) (g : Matrix (Reg n q) (Reg n q) ℂ) :
    callC (some Q) g = 1 := by
  show (if Q.fstTwo then Q.sndOp g else (1 : Matrix (Reg n q) (Reg n q) ℂ)) = 1
  rw [ite_eq_right hQ]

theorem optApply_split (o : Option Query) (g₁ g₂ : Matrix (Reg n q) (Reg n q) ℂ) :
    optApply o (g₁ᴴ * g₂) = callC o g₁ * (callB o g₂ * callA o g₁) := by
  cases o with
  | none =>
    show (1 : Matrix (Reg n q) (Reg n q) ℂ) = 1 * (1 * 1)
    simp only [Matrix.one_mul]
  | some Q =>
    show Q.apply (g₁ᴴ * g₂) = callC (some Q) g₁ * (callB (some Q) g₂ * callA (some Q) g₁)
    rw [StrongKDesign.Query.apply_split]
    by_cases hQ : Q.fstTwo = true
    · rw [ite_eq_left hQ, callC_of_true hQ, callB_of_true hQ, callA_of_true hQ, Matrix.mul_one]
    · rw [ite_eq_right hQ, callC_of_false hQ, callB_of_false hQ, callA_of_false hQ, Matrix.one_mul]

/-- How the state after `callB` changes under `(g₁, g₂) ↦ (h g₁, h g₂)`: `fstOp h` for `U, Ū`, nothing otherwise. -/
def leftB (o : Option Query) (h : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  o.elim 1 fun Q => if Q.fstTwo then Q.fstOp h else 1

theorem leftB_of_true {Q : Query} (hQ : Q.fstTwo = true) (h : Matrix (Reg n q) (Reg n q) ℂ) :
    leftB (some Q) h = Q.fstOp h := by
  show (if Q.fstTwo then Q.fstOp h else (1 : Matrix (Reg n q) (Reg n q) ℂ)) = Q.fstOp h
  rw [ite_eq_left hQ]

theorem leftB_of_false {Q : Query} (hQ : ¬ Q.fstTwo = true) (h : Matrix (Reg n q) (Reg n q) ℂ) :
    leftB (some Q) h = 1 := by
  show (if Q.fstTwo then Q.fstOp h else (1 : Matrix (Reg n q) (Reg n q) ℂ)) = 1
  rw [ite_eq_right hQ]

theorem one_isometry : (1 : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * 1 = 1 := by
  rw [conjTranspose_one, Matrix.one_mul]

theorem callA_isometry (o : Option Query) {g : Matrix (Reg n q) (Reg n q) ℂ} (hg : g ∈ unitaryGroup (Reg n q) ℂ) :
    (callA o g)ᴴ * callA o g = 1 := by
  cases o with
  | none => exact one_isometry
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · rw [callA_of_true hQ]; exact one_isometry
    · rw [callA_of_false hQ]; exact StrongKDesign.Query.fstOp_isometry Q hg

theorem callB_isometry (o : Option Query) {g : Matrix (Reg n q) (Reg n q) ℂ} (hg : g ∈ unitaryGroup (Reg n q) ℂ) :
    (callB o g)ᴴ * callB o g = 1 := by
  cases o with
  | none => exact one_isometry
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · rw [callB_of_true hQ]; exact StrongKDesign.Query.fstOp_isometry Q hg
    · rw [callB_of_false hQ]; exact StrongKDesign.Query.sndOp_isometry Q hg

theorem callC_isometry (o : Option Query) {g : Matrix (Reg n q) (Reg n q) ℂ} (hg : g ∈ unitaryGroup (Reg n q) ℂ) :
    (callC o g)ᴴ * callC o g = 1 := by
  cases o with
  | none => exact one_isometry
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · rw [callC_of_true hQ]; exact StrongKDesign.Query.sndOp_isometry Q hg
    · rw [callC_of_false hQ]; exact one_isometry

theorem leftB_isometry (o : Option Query) {g : Matrix (Reg n q) (Reg n q) ℂ} (hg : g ∈ unitaryGroup (Reg n q) ℂ) :
    (leftB o g)ᴴ * leftB o g = 1 := by
  cases o with
  | none => exact one_isometry
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · rw [leftB_of_true hQ]; exact StrongKDesign.Query.fstOp_isometry Q hg
    · rw [leftB_of_false hQ]; exact one_isometry

theorem callA_mul (o : Option Query) (h g : UG (Reg n q)) :
    callA o ((h * g : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) =
      callA o (h : Matrix (Reg n q) (Reg n q) ℂ) * callA o (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  cases o with
  | none =>
    show (1 : Matrix (Reg n q) (Reg n q) ℂ) = 1 * 1
    simp only [Matrix.one_mul]
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · simp only [callA_of_true hQ, Matrix.one_mul]
    · simp only [callA_of_false hQ]
      rw [coe_mul_UG, StrongKDesign.Query.fstOp_mul]

/-- For `Uᵀ, U†` the product of the two calls is `Q(g₁ᴴ g₂)`, which `(g₁, g₂) ↦ (h g₁, h g₂)` does not change. -/
theorem callB_mul_callA (o : Option Query) (h g₁ g₂ : UG (Reg n q)) :
    callB o ((h * g₂ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) *
        callA o ((h * g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) =
      leftB o (h : Matrix (Reg n q) (Reg n q) ℂ) *
        (callB o (g₂ : Matrix (Reg n q) (Reg n q) ℂ) * callA o (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) := by
  cases o with
  | none =>
    show (1 : Matrix (Reg n q) (Reg n q) ℂ) * 1 = 1 * (1 * 1)
    simp only [Matrix.one_mul]
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · simp only [callB_of_true hQ, callA_of_true hQ, leftB_of_true hQ, Matrix.mul_one]
      rw [coe_mul_UG, StrongKDesign.Query.fstOp_mul]
    · simp only [callB_of_false hQ, callA_of_false hQ, leftB_of_false hQ, Matrix.one_mul]
      have e₁ := StrongKDesign.Query.apply_split Q ((h * g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)
        ((h * g₂ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)
      have e₂ := StrongKDesign.Query.apply_split Q (g₁ : Matrix (Reg n q) (Reg n q) ℂ)
        (g₂ : Matrix (Reg n q) (Reg n q) ℂ)
      rw [ite_eq_right hQ, conjTranspose_mul_mul_cancel] at e₁
      rw [ite_eq_right hQ] at e₂
      exact e₁.symm.trans e₂

theorem linFam_callA (o : Option Query) :
    LinFam (degLe n q 1) fun g : UG (Reg n q) => callA o (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  cases o with
  | none => exact linFam_const (1 : Matrix (Reg n q) (Reg n q) ℂ) 1
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · have e : (fun g : UG (Reg n q) => callA (some Q) (g : Matrix (Reg n q) (Reg n q) ℂ)) = fun _ => 1 :=
        funext fun g => callA_of_true hQ _
      rw [e]
      exact linFam_const (1 : Matrix (Reg n q) (Reg n q) ℂ) 1
    · have e : (fun g : UG (Reg n q) => callA (some Q) (g : Matrix (Reg n q) (Reg n q) ℂ)) =
          fun g : UG (Reg n q) => Q.fstOp (g : Matrix (Reg n q) (Reg n q) ℂ) := funext fun g => callA_of_false hQ _
      rw [e]
      exact linFam_of_degSpan (StrongKDesign.Query.linFam_fstOp Q)

theorem linFam_callB (o : Option Query) :
    LinFam (degLe n q 1) fun g : UG (Reg n q) => callB o (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  cases o with
  | none => exact linFam_const (1 : Matrix (Reg n q) (Reg n q) ℂ) 1
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · have e : (fun g : UG (Reg n q) => callB (some Q) (g : Matrix (Reg n q) (Reg n q) ℂ)) =
          fun g : UG (Reg n q) => Q.fstOp (g : Matrix (Reg n q) (Reg n q) ℂ) := funext fun g => callB_of_true hQ _
      rw [e]
      exact linFam_of_degSpan (StrongKDesign.Query.linFam_fstOp Q)
    · have e : (fun g : UG (Reg n q) => callB (some Q) (g : Matrix (Reg n q) (Reg n q) ℂ)) =
          fun g : UG (Reg n q) => Q.sndOp (g : Matrix (Reg n q) (Reg n q) ℂ) := funext fun g => callB_of_false hQ _
      rw [e]
      exact linFam_of_degSpan (StrongKDesign.Query.linFam_sndOp Q)

theorem linFam_callC (o : Option Query) :
    LinFam (degLe n q 1) fun g : UG (Reg n q) => callC o (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  cases o with
  | none => exact linFam_const (1 : Matrix (Reg n q) (Reg n q) ℂ) 1
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · have e : (fun g : UG (Reg n q) => callC (some Q) (g : Matrix (Reg n q) (Reg n q) ℂ)) =
          fun g : UG (Reg n q) => Q.sndOp (g : Matrix (Reg n q) (Reg n q) ℂ) := funext fun g => callC_of_true hQ _
      rw [e]
      exact linFam_of_degSpan (StrongKDesign.Query.linFam_sndOp Q)
    · have e : (fun g : UG (Reg n q) => callC (some Q) (g : Matrix (Reg n q) (Reg n q) ℂ)) = fun _ => 1 :=
        funext fun g => callC_of_false hQ _
      rw [e]
      exact linFam_const (1 : Matrix (Reg n q) (Reg n q) ℂ) 1

theorem linFam_optApply_mul_left (A : Matrix (Reg n q) (Reg n q) ℂ) (o : Option Query) :
    LinFam (degLe n q 1) fun g : UG (Reg n q) => optApply o (A * (g : Matrix (Reg n q) (Reg n q) ℂ)) := by
  cases o with
  | none => exact linFam_const (1 : Matrix (Reg n q) (Reg n q) ℂ) 1
  | some Q => exact linFam_of_degSpan (StrongKDesign.Query.linFam_apply_mul_left Q A)

theorem linFam_optApply_conjTranspose_mul (B : Matrix (Reg n q) (Reg n q) ℂ) (o : Option Query) :
    LinFam (degLe n q 1) fun g : UG (Reg n q) => optApply o ((g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * B) := by
  cases o with
  | none => exact linFam_const (1 : Matrix (Reg n q) (Reg n q) ℂ) 1
  | some Q => exact linFam_of_degSpan (StrongKDesign.Query.linFam_apply_conjTranspose_mul Q B)

end Calls

/-! ## The states between the calls -/

section States

theorem isometry_comp {H₁ H₂ H₃ : Type} [Fintype H₁] [Fintype H₂] [DecidableEq H₂] [DecidableEq H₃]
    {V : Matrix H₁ H₂ ℂ} {W : Matrix H₂ H₃ ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) : (V * W)ᴴ * (V * W) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V W, hV, Matrix.one_mul, hW]

variable (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus]

/-- The operation `G o` on the register, where `o` is the type of query `j + 1`, beside the environment. -/
def roundOp {j : ℕ} (hj : j < t) (G : Option Query → Matrix (Reg n q) (Reg n q) ℂ) :
    Matrix (Sp n q x.Memory x.Kraus (j + 1)) (Sp n q x.Memory x.Kraus (j + 1)) ℂ :=
  ctl (x.query ⟨j, hj⟩) G ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus (j + 1)) (Env n q x.Memory x.Kraus (j + 1)) ℂ)

theorem roundOp_mul {j : ℕ} (hj : j < t) (G H : Option Query → Matrix (Reg n q) (Reg n q) ℂ) :
    roundOp x hj (fun o => G o * H o) = roundOp x hj G * roundOp x hj H := by
  unfold roundOp
  rw [← mul_kronecker_mul, ctl_mul, Matrix.mul_one]

theorem roundOp_isometry {j : ℕ} (hj : j < t) {G : Option Query → Matrix (Reg n q) (Reg n q) ℂ}
    (hG : ∀ o, (G o)ᴴ * G o = 1) : (roundOp x hj G)ᴴ * roundOp x hj G = 1 := by
  unfold roundOp
  exact conjTranspose_kronecker_one_mul_self (ctl_isometry (x.query ⟨j, hj⟩) hG)

theorem linFam_roundOp {j : ℕ} (hj : j < t) {S : Submodule ℂ (UG (Reg n q) → ℂ)}
    {P : UG (Reg n q) → Option Query → Matrix (Reg n q) (Reg n q) ℂ} (hP : ∀ o, LinFam S fun g => P g o) :
    LinFam S fun g => roundOp x hj (P g) := by
  have h := (linFam_ctl (x.query ⟨j, hj⟩) hP).kronecker_one (E := Env n q x.Memory x.Kraus (j + 1))
  exact h

variable (v₀ : Sp n q x.Memory x.Kraus 0 → ℂ)

theorem cpsi_zero (U : Matrix (Reg n q) (Reg n q) ℂ) : cpsi x v₀ U 0 = v₀ := rfl

theorem cpsi_succ_roundOp {j : ℕ} (hj : j < t) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    cpsi x v₀ U (j + 1) =
      roundOp x hj (fun o => optApply o U) *ᵥ (dil (x.K ⟨j, hj⟩) j *ᵥ cpsi x v₀ U j) :=
  cpsi_succ x v₀ hj U

/-- The state after `j` queries, the next channel, and `callA` of query `j + 1`. -/
def afterA {j : ℕ} (hj : j < t) (g₁ g₂ : UG (Reg n q)) : Sp n q x.Memory x.Kraus (j + 1) → ℂ :=
  roundOp x hj (fun o => callA o (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
    (dil (x.K ⟨j, hj⟩) j *ᵥ cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j)

/-- The state after `callB` of query `j + 1`. -/
def afterB {j : ℕ} (hj : j < t) (g₁ g₂ : UG (Reg n q)) : Sp n q x.Memory x.Kraus (j + 1) → ℂ :=
  roundOp x hj (fun o => callB o (g₂ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ afterA x v₀ hj g₁ g₂

/-- `callC` of query `j + 1`, the next channel, and `callA` of query `j + 2`: one call to `g`. -/
def midOp {j : ℕ} (hj' : j + 1 < t) (hj : j < t) (g : UG (Reg n q)) :
    Matrix (Sp n q x.Memory x.Kraus (j + 1 + 1)) (Sp n q x.Memory x.Kraus (j + 1)) ℂ :=
  roundOp x hj' (fun o => callA o (g : Matrix (Reg n q) (Reg n q) ℂ)) *
    (dil (x.K ⟨j + 1, hj'⟩) (j + 1) * roundOp x hj (fun o => callC o (g : Matrix (Reg n q) (Reg n q) ℂ)))

/-- `callC` completes the query. -/
theorem cpsi_succ_eq {j : ℕ} (hj : j < t) (g₁ g₂ : UG (Reg n q)) :
    cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1) =
      roundOp x hj (fun o => callC o (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ afterB x v₀ hj g₁ g₂ := by
  have e : roundOp x hj (fun o => optApply o ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
      roundOp x hj (fun o => callC o (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) *
        (roundOp x hj (fun o => callB o (g₂ : Matrix (Reg n q) (Reg n q) ℂ)) *
          roundOp x hj (fun o => callA o (g₁ : Matrix (Reg n q) (Reg n q) ℂ))) := by
    rw [← roundOp_mul, ← roundOp_mul]
    exact congrArg (roundOp x hj) (funext fun o => optApply_split o _ _)
  rw [cpsi_succ_roundOp x v₀ hj, e, ← mulVec_mulVec, ← mulVec_mulVec, afterB, afterA]

/-- Between two queries there is one call to `g₁`. -/
theorem afterA_succ {j : ℕ} (hj' : j + 1 < t) (hj : j < t) (g₁ g₂ : UG (Reg n q)) :
    afterA x v₀ hj' g₁ g₂ = midOp x hj' hj g₁ *ᵥ afterB x v₀ hj g₁ g₂ := by
  rw [afterA, cpsi_succ_eq x v₀ hj g₁ g₂, midOp, ← mulVec_mulVec, ← mulVec_mulVec]

/-- The `callA` of the first query acts on a constant state. -/
theorem afterA_zero (hj : 0 < t) (g₁ g₂ : UG (Reg n q)) : afterA x v₀ hj g₁ g₂ = afterA x v₀ hj g₁ 1 := by
  simp only [afterA, cpsi_zero]

/-! ### Symmetry -/

theorem afterA_mul {j : ℕ} (hj : j < t) (h g₁ g₂ : UG (Reg n q)) :
    afterA x v₀ hj (h * g₁) (h * g₂) =
      roundOp x hj (fun o => callA o (h : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ afterA x v₀ hj g₁ g₂ := by
  have e : roundOp x hj (fun o => callA o ((h * g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) =
      roundOp x hj (fun o => callA o (h : Matrix (Reg n q) (Reg n q) ℂ)) *
        roundOp x hj (fun o => callA o (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) := by
    rw [← roundOp_mul]
    exact congrArg (roundOp x hj) (funext fun o => callA_mul o h g₁)
  unfold afterA
  rw [conjTranspose_mul_mul_cancel, e, ← mulVec_mulVec]

theorem afterB_mul {j : ℕ} (hj : j < t) (h g₁ g₂ : UG (Reg n q)) :
    afterB x v₀ hj (h * g₁) (h * g₂) =
      roundOp x hj (fun o => leftB o (h : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ afterB x v₀ hj g₁ g₂ := by
  have e : roundOp x hj (fun o => callB o ((h * g₂ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) *
        roundOp x hj (fun o => callA o ((h * g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) =
      roundOp x hj (fun o => leftB o (h : Matrix (Reg n q) (Reg n q) ℂ)) *
        (roundOp x hj (fun o => callB o (g₂ : Matrix (Reg n q) (Reg n q) ℂ)) *
          roundOp x hj (fun o => callA o (g₁ : Matrix (Reg n q) (Reg n q) ℂ))) := by
    rw [← roundOp_mul, ← roundOp_mul, ← roundOp_mul]
    exact congrArg (roundOp x hj) (funext fun o => callB_mul_callA o h g₁ g₂)
  have key (d : Sp n q x.Memory x.Kraus (j + 1) → ℂ) :
      roundOp x hj (fun o => callB o ((h * g₂ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
          (roundOp x hj (fun o => callA o ((h * g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ d) =
        roundOp x hj (fun o => leftB o (h : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
          (roundOp x hj (fun o => callB o (g₂ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
            (roundOp x hj (fun o => callA o (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ d)) := by
    rw [mulVec_mulVec, e, ← mulVec_mulVec, ← mulVec_mulVec]
  unfold afterB afterA
  rw [conjTranspose_mul_mul_cancel]
  exact key _

/-! ### Norms -/

theorem midOp_isometry {j : ℕ} (hj' : j + 1 < t) (hj : j < t) (g : UG (Reg n q)) :
    (midOp x hj' hj g)ᴴ * midOp x hj' hj g = 1 := by
  have hA := roundOp_isometry x hj' (G := fun o => callA o (g : Matrix (Reg n q) (Reg n q) ℂ))
    fun o => callA_isometry o g.2
  have hC := roundOp_isometry x hj (G := fun o => callC o (g : Matrix (Reg n q) (Reg n q) ℂ))
    fun o => callC_isometry o g.2
  unfold midOp
  exact isometry_comp hA (isometry_comp (dil_isometry (x.K_sum ⟨j + 1, hj'⟩) (j + 1)) hC)

variable {v₀}

theorem vecNormSq_cpsi_pair (hv₀ : vecNormSq v₀ = 1) {j : ℕ} (hj : j ≤ t) (g₁ g₂ : UG (Reg n q)) :
    vecNormSq (cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) = 1 := by
  have h := vecNormSq_cpsi x hv₀ (g₁⁻¹ * g₂) j hj
  rw [coe_mul_UG, Rqc.coe_inv_unitaryGroup] at h
  exact h

theorem vecNormSq_afterA (hv₀ : vecNormSq v₀ = 1) {j : ℕ} (hj : j < t) (g₁ g₂ : UG (Reg n q)) :
    vecNormSq (afterA x v₀ hj g₁ g₂) = 1 := by
  have hA := roundOp_isometry x hj (G := fun o => callA o (g₁ : Matrix (Reg n q) (Reg n q) ℂ))
    fun o => callA_isometry o g₁.2
  rw [afterA, vecNormSq_mulVec hA, vecNormSq_mulVec (dil_isometry (x.K_sum ⟨j, hj⟩) j)]
  exact vecNormSq_cpsi_pair x hv₀ (Nat.le_of_lt hj) g₁ g₂

theorem vecNormSq_afterB (hv₀ : vecNormSq v₀ = 1) {j : ℕ} (hj : j < t) (g₁ g₂ : UG (Reg n q)) :
    vecNormSq (afterB x v₀ hj g₁ g₂) = 1 := by
  have hB := roundOp_isometry x hj (G := fun o => callB o (g₂ : Matrix (Reg n q) (Reg n q) ℂ))
    fun o => callB_isometry o g₂.2
  rw [afterB, vecNormSq_mulVec hB]
  exact vecNormSq_afterA x hv₀ hj g₁ g₂

variable (v₀)

/-! ### Degrees -/

/-- The state after `j` queries has degree at most `j` in `g`, when each query type applied to `F g` has degree at most
`1`. -/
theorem degLe_cpsi (F : UG (Reg n q) → Matrix (Reg n q) (Reg n q) ℂ)
    (hF : ∀ o, LinFam (degLe n q 1) fun g => optApply o (F g)) (j : ℕ) :
    DegLe j fun g : UG (Reg n q) => cpsi x v₀ (F g) j := by
  induction j with
  | zero =>
    intro y
    exact const_mem_degLe (v₀ y) 0
  | succ j ih =>
    by_cases hj : j < t
    · have e : (fun g : UG (Reg n q) => cpsi x v₀ (F g) (j + 1)) =
          fun g => roundOp x hj (fun o => optApply o (F g)) *ᵥ (dil (x.K ⟨j, hj⟩) j *ᵥ cpsi x v₀ (F g) j) :=
        funext fun g => cpsi_succ_roundOp x v₀ hj (F g)
      have h := (ih.mulVec_const (dil (x.K ⟨j, hj⟩) j)).mulVec_linFam
        (linFam_roundOp x hj (P := fun g o => optApply o (F g)) hF) (Nat.le_of_eq (Nat.add_comm 1 j))
      rw [e]
      exact h
    · have e : (fun g : UG (Reg n q) => cpsi x v₀ (F g) (j + 1)) = fun _ => 0 := funext fun g => by
        show cpsi x v₀ (F g) (j + 1) = 0
        rw [cpsi, dite_eq_right_of_eq_false (eq_false hj)]
      rw [e]
      intro y
      exact const_mem_degLe (0 : ℂ) (j + 1)

theorem degLe_cpsi_left (g₂ : UG (Reg n q)) (j : ℕ) :
    DegLe j fun g₁ : UG (Reg n q) => cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j :=
  degLe_cpsi x v₀ (fun g => (g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (linFam_optApply_conjTranspose_mul _) j

theorem degLe_cpsi_right (g₁ : UG (Reg n q)) (j : ℕ) :
    DegLe j fun g₂ : UG (Reg n q) => cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j :=
  degLe_cpsi x v₀ (fun g => (g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g) (linFam_optApply_mul_left _) j

theorem degLe_afterA_left {j : ℕ} (hj : j < t) (g₂ : UG (Reg n q)) :
    DegLe (j + 1) fun g₁ : UG (Reg n q) => afterA x v₀ hj g₁ g₂ := by
  have h := ((degLe_cpsi_left x v₀ g₂ j).mulVec_const (dil (x.K ⟨j, hj⟩) j)).mulVec_linFam
    (linFam_roundOp x hj (P := fun g o => callA o (g : Matrix (Reg n q) (Reg n q) ℂ)) linFam_callA)
    (Nat.le_of_eq (Nat.add_comm 1 j))
  exact h

theorem degLe_afterA_right {j : ℕ} (hj : j < t) (g₁ : UG (Reg n q)) :
    DegLe j fun g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂ := by
  have h := ((degLe_cpsi_right x v₀ g₁ j).mulVec_const (dil (x.K ⟨j, hj⟩) j)).mulVec_const
    (roundOp x hj fun o => callA o (g₁ : Matrix (Reg n q) (Reg n q) ℂ))
  exact h

theorem degLe_afterB_left {j : ℕ} (hj : j < t) (g₂ : UG (Reg n q)) :
    DegLe (j + 1) fun g₁ : UG (Reg n q) => afterB x v₀ hj g₁ g₂ := by
  have h := (degLe_afterA_left x v₀ hj g₂).mulVec_const
    (roundOp x hj fun o => callB o (g₂ : Matrix (Reg n q) (Reg n q) ℂ))
  exact h

theorem degLe_afterB_right {j : ℕ} (hj : j < t) (g₁ : UG (Reg n q)) :
    DegLe (j + 1) fun g₂ : UG (Reg n q) => afterB x v₀ hj g₁ g₂ := by
  have h := (degLe_afterA_right x v₀ hj g₁).mulVec_linFam
    (linFam_roundOp x hj (P := fun g o => callB o (g : Matrix (Reg n q) (Reg n q) ℂ)) linFam_callB)
    (Nat.le_of_eq (Nat.add_comm 1 j))
  exact h

/-! ### Joint families -/

variable {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}

/-- `StrongKDesign.joint_of` for `DegLe`: a two-variable family of degree at most `d ≤ k` in each variable, on which left
multiplication acts by isometries, is a joint family. -/
theorem joint_of_degLe (hτ : CarriesDeg τ k) {d : ℕ} (hd : d ≤ k) {X : Type} [Fintype X] [DecidableEq X]
    {u : UG (Reg n q) → UG (Reg n q) → X → ℂ} (h₁ : ∀ g₂, DegLe d fun g₁ => u g₁ g₂)
    (h₂ : ∀ g₁, DegLe d fun g₂ => u g₁ g₂)
    (hS : ∀ h, ∃ S : Matrix X X ℂ, Sᴴ * S = 1 ∧ ∀ g₁ g₂, u (h * g₁) (h * g₂) = S *ᵥ u g₁ g₂) : Joint τ u where
  c₁ g₂ := (h₁ g₂).isCoeff hτ hd
  c₂ g₁ := (h₂ g₁).isCoeff hτ hd
  upd h g₁ g₂ g₁' g₂' := by
    obtain ⟨S, hS, hu⟩ := hS h
    rw [hu, hu, star_mulVec_dotProduct_mulVec hS]

theorem joint_cpsi (hτ : CarriesDeg τ k) {j : ℕ} (hjk : j ≤ k) :
    Joint τ fun g₁ g₂ : UG (Reg n q) => cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j :=
  joint_of_degLe (X := Sp n q x.Memory x.Kraus j) hτ hjk (fun g₂ => degLe_cpsi_left x v₀ g₂ j)
    (fun g₁ => degLe_cpsi_right x v₀ g₁ j) fun h =>
      ⟨1, by rw [conjTranspose_one, Matrix.one_mul], fun g₁ g₂ => by rw [conjTranspose_mul_mul_cancel, one_mulVec]⟩

theorem joint_afterA (hτ : CarriesDeg τ k) {j : ℕ} (hj : j < t) (hjk : j + 1 ≤ k) :
    Joint τ fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂ :=
  joint_of_degLe (X := Sp n q x.Memory x.Kraus (j + 1)) hτ hjk (fun g₂ => degLe_afterA_left x v₀ hj g₂)
    (fun g₁ => (degLe_afterA_right x v₀ hj g₁).mono (Nat.le_succ j)) fun h =>
      ⟨roundOp x hj fun o => callA o (h : Matrix (Reg n q) (Reg n q) ℂ),
        roundOp_isometry x hj fun o => callA_isometry o h.2, fun g₁ g₂ => afterA_mul x v₀ hj h g₁ g₂⟩

theorem joint_afterB (hτ : CarriesDeg τ k) {j : ℕ} (hj : j < t) (hjk : j + 1 ≤ k) :
    Joint τ fun g₁ g₂ : UG (Reg n q) => afterB x v₀ hj g₁ g₂ :=
  joint_of_degLe (X := Sp n q x.Memory x.Kraus (j + 1)) hτ hjk (fun g₂ => degLe_afterB_left x v₀ hj g₂)
    (fun g₁ => degLe_afterB_right x v₀ hj g₁) fun h =>
      ⟨roundOp x hj fun o => leftB o (h : Matrix (Reg n q) (Reg n q) ℂ),
        roundOp_isometry x hj fun o => leftB_isometry o h.2, fun g₁ g₂ => afterB_mul x v₀ hj h g₁ g₂⟩

end States

/-! ## The hybrid argument -/

/-- **The start.** A joint family of unit vectors that depends only on the first variable is within
`√(2η₁) + √(2η₂)` of itself in the two experiments (`hdist_const_le` for a state that has already seen `g₁`). -/
theorem hdist_start_le {G Y X I₁ I₂ J L₁ L₂ : Type} [Group G] [Fintype Y] [DecidableEq Y] {τ : G →* unitaryGroup Y ℂ}
    [Fintype X] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J] [DecidableEq J] [Fintype L₁]
    [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] {μ₁ : FinLaw G I₁} {μ₂ : FinLaw G I₂} {ν : FinLaw G J} {η₁ η₂ : ℝ}
    {R₁ : Matrix L₁ I₁ ℂ} {K₁ : Matrix L₁ J ℂ} {R₂ : Matrix L₂ I₂ ℂ} {K₂ : Matrix L₂ J ℂ} (hν : LeftInv τ ν)
    (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁) (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hconst : (fun _ : G => (1 : ℂ)) ∈ coeffs τ)
    {φ : G → X → ℂ} (hφ : Joint τ fun g₁ _ => φ g₁) (unit : ∀ g, vecNormSq (φ g) = 1) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ _ => φ g₁) ≤ √(2 * η₁) + √(2 * η₂) := by
  unfold hdist pur2
  -- the second factor: a constant family at each fixed `g₁`
  have d2 : √(vecNormSq ((μ₁.purify R₁ fun g => μ₂.purify R₂ fun _ => φ g) -
      μ₁.purify R₁ fun g => ν.purify K₂ fun _ => φ g)) ≤ √(2 * η₂) := by
    rw [← FinLaw.purify_sub, μ₁.vecNormSq_purify h₁.hR]
    refine Real.sqrt_le_sqrt (μ₁.avg_le_of_le fun g => ?_)
    have h : vecNormSq ((μ₂.purify R₂ fun _ => φ g) - ν.purify K₂ fun _ => φ g) ≤ 2 * η₂ * vecNormSq (φ g) :=
      h₂.close X (fun _ => φ g) (equivariant_const (φ g)) (isCoeff_const hconst (φ g))
    rw [unit g, mul_one] at h
    exact h
  -- the first factor: the joint family, with the second factor ideal
  have d1 : √(vecNormSq ((μ₁.purify R₁ fun g => ν.purify K₂ fun _ => φ g) -
      ν.purify K₁ fun g => ν.purify K₂ fun _ => φ g)) ≤ √(2 * η₁) := by
    refine Real.sqrt_le_sqrt ?_
    have hw : vecNormSq (ν.purify K₂ fun _ => φ 1) = 1 := by
      rw [ν.vecNormSq_purify h₂.hK]; simp only [unit, ν.avg_const]
    have h : vecNormSq ((μ₁.purify R₁ fun g => ν.purify K₂ fun _ => φ g) -
        ν.purify K₁ fun g => ν.purify K₂ fun _ => φ g) ≤ 2 * η₁ * vecNormSq (ν.purify K₂ fun _ => φ 1) :=
      h₁.close (X × L₂) (fun g => ν.purify K₂ fun _ => φ g) (hφ.equiv hν h₂.hK) (hφ.coeff K₂)
    rw [hw, mul_one] at h
    exact h
  have tri := sqrt_vecNormSq_sub_le (μ₁.purify R₁ fun g => μ₂.purify R₂ fun _ => φ g)
    (μ₁.purify R₁ fun g => ν.purify K₂ fun _ => φ g) (ν.purify K₁ fun g => ν.purify K₂ fun _ => φ g)
  exact tri.trans (by linarith)

section Hybrid

variable {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ} {I₁ I₂ J L₁ L₂ : Type}
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J] [DecidableEq J] [Fintype L₁] [DecidableEq L₁]
  [Fintype L₂] [DecidableEq L₂] {μ₁ : FinLaw (UG (Reg n q)) I₁} {μ₂ : FinLaw (UG (Reg n q)) I₂}
  {ν : FinLaw (UG (Reg n q)) J} {η₁ η₂ : ℝ} {R₁ : Matrix L₁ I₁ ℂ} {K₁ : Matrix L₁ J ℂ} {R₂ : Matrix L₂ I₂ ℂ}
  {K₂ : Matrix L₂ J ℂ} (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus]
  {v₀ : Sp n q x.Memory x.Kraus 0 → ℂ}

omit [DecidableEq L₂] in
/-- `callB` is a call to `g₂`. -/
theorem hdist_afterB_le (hτ : CarriesDeg τ k) (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁)
    (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hv₀ : vecNormSq v₀ = 1) {j : ℕ} (hj : j < t) (hjk : j + 1 ≤ k) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => afterB x v₀ hj g₁ g₂) ≤
      hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂) + 2 * √(2 * η₂) := by
  have hB (g : UG (Reg n q)) := roundOp_isometry x hj (G := fun o => callB o (g : Matrix (Reg n q) (Reg n q) ℂ))
    fun o => callB_isometry o g.2
  have hJ : Joint τ fun g₁ g₂ : UG (Reg n q) =>
      roundOp x hj (fun o => callB o (g₂ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ afterA x v₀ hj g₁ g₂ :=
    joint_afterB x v₀ hτ hj hjk
  have e := hdist_call₂_le (μ₁ := μ₁) hν R₁ h₁.hK h₂.hR h₂.close (joint_afterA x v₀ hτ hj hjk)
    (fun g₁ g₂ => vecNormSq_afterA x hv₀ hj g₁ g₂)
    (fun g : UG (Reg n q) => roundOp x hj fun o => callB o (g : Matrix (Reg n q) (Reg n q) ℂ)) hB hJ
  exact e

omit [DecidableEq L₁] in
/-- From one query to the next there is one call to `g₁`. -/
theorem hdist_afterA_succ_le (hτ : CarriesDeg τ k) (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁)
    (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hv₀ : vecNormSq v₀ = 1) {j : ℕ} (hj' : j + 1 < t) (hj : j < t)
    (hjk : j + 1 + 1 ≤ k) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj' g₁ g₂) ≤
      hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => afterB x v₀ hj g₁ g₂) + 2 * √(2 * η₁) := by
  have e₀ : (fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj' g₁ g₂) =
      fun g₁ g₂ => midOp x hj' hj g₁ *ᵥ afterB x v₀ hj g₁ g₂ :=
    funext fun g₁ => funext fun g₂ => afterA_succ x v₀ hj' hj g₁ g₂
  have hJ := joint_afterA x v₀ hτ hj' hjk
  rw [e₀] at hJ ⊢
  exact hdist_call₁_le (μ₂ := μ₂) hν h₁.hR h₁.close R₂ h₂.hK (joint_afterB x v₀ hτ hj (Nat.le_of_succ_le hjk))
    (fun g₁ g₂ => vecNormSq_afterB x hv₀ hj g₁ g₂) (fun g : UG (Reg n q) => midOp x hj' hj g)
    (fun g => midOp_isometry x hj' hj g) hJ

/-- The distance after `callA` of query `j + 1`. -/
theorem hdist_afterA_le (hτ : CarriesDeg τ k) (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁)
    (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hconst : (fun _ : UG (Reg n q) => (1 : ℂ)) ∈ coeffs τ) (ht : t ≤ k)
    (hv₀ : vecNormSq v₀ = 1) (j : ℕ) : ∀ hj : j < t,
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂) ≤
      (2 * j + 1) * (√(2 * η₁) + √(2 * η₂)) := by
  induction j with
  | zero =>
    intro hj
    have e₀ : (fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂) = fun g₁ _ => afterA x v₀ hj g₁ 1 :=
      funext fun g₁ => funext fun g₂ => afterA_zero x v₀ hj g₁ g₂
    have hJ := joint_afterA x v₀ hτ hj (by omega : 0 + 1 ≤ k)
    rw [e₀] at hJ ⊢
    have h := hdist_start_le (φ := fun g₁ : UG (Reg n q) => afterA x v₀ hj g₁ 1) hν h₁ h₂ hconst hJ
      fun g => vecNormSq_afterA x hv₀ hj g 1
    exact h.trans_eq (by push_cast; ring)
  | succ j ih =>
    intro hj'
    have hj : j < t := Nat.lt_of_succ_lt hj'
    have a := ih hj
    have b := hdist_afterB_le x hτ hν h₁ h₂ hv₀ hj (by omega)
    have c := hdist_afterA_succ_le x hτ hν h₁ h₂ hv₀ hj' hj (by omega)
    have e : (2 * ((j + 1 : ℕ) : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) =
        (2 * (j : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) + (2 * √(2 * η₁) + 2 * √(2 * η₂)) := by
      push_cast; ring
    rw [e]
    linarith

/-- **The hybrid bound after `j` queries.** -/
theorem hdist_cpsi_le (hτ : CarriesDeg τ k) (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁)
    (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hconst : (fun _ : UG (Reg n q) => (1 : ℂ)) ∈ coeffs τ) (ht : t ≤ k)
    (hv₀ : vecNormSq v₀ = 1) (j : ℕ) (hjt : j ≤ t) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) =>
        cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) ≤
      (2 * j + 1) * (√(2 * η₁) + √(2 * η₂)) := by
  cases j with
  | zero =>
    have e₀ : (fun g₁ g₂ : UG (Reg n q) => cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) 0) =
        fun _ _ => v₀ := funext fun g₁ => funext fun g₂ => cpsi_zero x v₀ _
    rw [e₀]
    exact (hdist_const_le (μ₂ := μ₂) hconst h₁.hR h₁.close h₂.hK h₂.close v₀ hv₀).trans_eq (by push_cast; ring)
  | succ j =>
    have hj : j < t := Nat.lt_of_succ_le hjt
    have hjk : j + 1 ≤ k := hjt.trans ht
    have a := hdist_afterA_le x hτ hν h₁ h₂ hconst ht hv₀ j hj
    have b := hdist_afterB_le x hτ hν h₁ h₂ hv₀ hj hjk
    have e₀ : (fun g₁ g₂ : UG (Reg n q) => cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1)) =
        fun g₁ g₂ : UG (Reg n q) => roundOp x hj (fun o => callC o (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ afterB x v₀ hj g₁ g₂ :=
      funext fun g₁ => funext fun g₂ => cpsi_succ_eq x v₀ hj g₁ g₂
    have hC (g : UG (Reg n q)) := roundOp_isometry x hj (G := fun o => callC o (g : Matrix (Reg n q) (Reg n q) ℂ))
      fun o => callC_isometry o g.2
    have hJ := joint_cpsi x v₀ hτ hjk
    rw [e₀] at hJ ⊢
    have c := hdist_call₁_le (μ₂ := μ₂) hν h₁.hR h₁.close R₂ h₂.hK (joint_afterB x v₀ hτ hj hjk)
      (fun g₁ g₂ => vecNormSq_afterB x hv₀ hj g₁ g₂)
      (fun g : UG (Reg n q) => roundOp x hj fun o => callC o (g : Matrix (Reg n q) (Reg n q) ℂ)) hC hJ
    have e : (2 * ((j + 1 : ℕ) : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) =
        (2 * (j : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) + (2 * √(2 * η₁) + 2 * √(2 * η₂)) := by
      push_cast; ring
    rw [e]
    refine c.trans ?_
    linarith

end Hybrid

/-- **The hybrid bound for coherent queries.** Let `τ` carry the degrees up to `k`, let `ν` be left invariant on the moments
of `τ`, and let `μᵢ` and `ν` satisfy the overlap bound with `ηᵢ`. Then an experiment with `t ≤ k` coherent queries to `g₁ᴴ g₂` has
outcome distributions under `(μ₁, μ₂)` and under `(ν, ν)` at total variation distance at most
`(2t + 1)(√(2η₁) + √(2η₂))`. -/
theorem coherent_hybrid_tv_le {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}
    (hτ : CarriesDeg τ k) {I₁ I₂ J : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J]
    [DecidableEq J] {μ₁ : FinLaw (UG (Reg n q)) I₁} {μ₂ : FinLaw (UG (Reg n q)) I₂} {ν : FinLaw (UG (Reg n q)) J}
    (hν : LeftInv τ ν) {η₁ η₂ : ℝ} (h₁ : OverlapBound τ μ₁ ν η₁) (h₂ : OverlapBound τ μ₂ ν η₂) (ht : t ≤ k)
    (x : CoherentExperiment (Reg n q) t) :
    tv (fun o => μ₁.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re)
      (fun o => ν.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) ≤
      (2 * t + 1) * (√(2 * η₁) + √(2 * η₂)) := by
  have : DecidableEq x.Kraus := Classical.decEq x.Kraus
  obtain ⟨R₁, K₁, c₁⟩ := h₁.exists_closeReg
  obtain ⟨R₂, K₂, c₂⟩ := h₂.exists_closeReg
  have hconst : (fun _ : UG (Reg n q) => (1 : ℂ)) ∈ coeffs τ := hτ 0 0 (Nat.zero_le _) (const_mem_degSpan 1)
  obtain ⟨B, hBpsd, hBB⟩ := exists_posSemidef_mul_self x.ρ_psd
  have hB : B * Bᴴ = x.ρ := by rw [hBpsd.isHermitian.eq, hBB]
  obtain ⟨S, hS, hSsum⟩ := exists_povm_factor x.M x.M_psd x.M_sum
  have hv₀ : vecNormSq (vin (κ := x.Kraus) B) = 1 := x.vecNormSq_vin hB
  have hunit (g₁ g₂ : UG (Reg n q)) :
      vecNormSq (cpsi x (vin (κ := x.Kraus) B) ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) t) = 1 :=
    vecNormSq_cpsi_pair x hv₀ le_rfl g₁ g₂
  have hd := hdist_cpsi_le x hτ hν c₁ c₂ hconst ht hv₀ t le_rfl
  have hN := sum_vecNormSq_kronecker (E := Env n q x.Memory x.Kraus t) S hSsum
  have hT := sum_vecNormSq_kronecker (E := I₁ ⊕ J) _ (sum_vecNormSq_kronecker (E := I₂ ⊕ J) _ hN)
  have hk (g₁ g₂ : UG (Reg n q)) (o : x.Outcome) :
      (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re =
        vecNormSq ((S o ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus t) (Env n q x.Memory x.Kraus t) ℂ)) *ᵥ
          cpsi x (vin (κ := x.Kraus) B) ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) t) :=
    x.outcome_eq_vecNormSq hB hS ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o
  have hreal (o : x.Outcome) : (μ₁.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
      (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) =
      vecNormSq ((((S o ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus t) (Env n q x.Memory x.Kraus t) ℂ)) ⊗ₖ
        (1 : Matrix (I₂ ⊕ J) (I₂ ⊕ J) ℂ)) ⊗ₖ (1 : Matrix (I₁ ⊕ J) (I₁ ⊕ J) ℂ)) *ᵥ
          pur2 μ₁ R₁ μ₂ R₂ (fun g₁ g₂ : UG (Reg n q) =>
            cpsi x (vin (κ := x.Kraus) B) ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) t)) := by
    rw [vecNormSq_kronecker_mulVec_pur2 μ₁ c₁.hR μ₂ c₂.hR]
    simp only [hk]
  have hideal (o : x.Outcome) : (ν.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) =>
      (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) =
      vecNormSq ((((S o ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus t) (Env n q x.Memory x.Kraus t) ℂ)) ⊗ₖ
        (1 : Matrix (I₂ ⊕ J) (I₂ ⊕ J) ℂ)) ⊗ₖ (1 : Matrix (I₁ ⊕ J) (I₁ ⊕ J) ℂ)) *ᵥ
          pur2 ν K₁ ν K₂ (fun g₁ g₂ : UG (Reg n q) =>
            cpsi x (vin (κ := x.Kraus) B) ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) t)) := by
    rw [vecNormSq_kronecker_mulVec_pur2 ν c₁.hK ν c₂.hK]
    simp only [hk]
  unfold tv
  simp only [hreal, hideal]
  refine (half_sum_abs_sub_le _ hT ?_ ?_).trans hd
  · rw [vecNormSq_pur2 μ₁ c₁.hR μ₂ c₂.hR]
    simp only [hunit, FinLaw.avg_const, le_refl]
  · rw [vecNormSq_pur2 ν c₁.hK ν c₂.hK]
    simp only [hunit, FinLaw.avg_const, le_refl]

/-- The outcome probabilities on `F g` are moment functions when each query type applied to `F g` has degree at most
`1`. -/
theorem outcome_mem_moments_of {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}
    (hτ : CarriesDeg τ k) (ht : t ≤ k) (x : CoherentExperiment (Reg n q) t) (o : x.Outcome)
    (F : UG (Reg n q) → Matrix (Reg n q) (Reg n q) ℂ) (hF : ∀ o, LinFam (degLe n q 1) fun g => optApply o (F g)) :
    (fun g : UG (Reg n q) => ((x.M o * x.run (F g)).trace.re : ℂ)) ∈ moments τ := by
  have : DecidableEq x.Kraus := Classical.decEq x.Kraus
  obtain ⟨B, hBpsd, hBB⟩ := exists_posSemidef_mul_self x.ρ_psd
  have hB : B * Bᴴ = x.ρ := by rw [hBpsd.isHermitian.eq, hBB]
  obtain ⟨S, hS, -⟩ := exists_povm_factor x.M x.M_psd x.M_sum
  have hc := ((degLe_cpsi x (vin (κ := x.Kraus) B) F hF t).mulVec_const
    (S o ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus t) (Env n q x.Memory x.Kraus t) ℂ))).isCoeff hτ ht
  have e : (fun g : UG (Reg n q) => ((x.M o * x.run (F g)).trace.re : ℂ)) = ∑ y, fun g : UG (Reg n q) =>
      star (((S o ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus t) (Env n q x.Memory x.Kraus t) ℂ)) *ᵥ
        cpsi x (vin (κ := x.Kraus) B) (F g) t) y) *
          ((S o ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus t) (Env n q x.Memory x.Kraus t) ℂ)) *ᵥ
            cpsi x (vin (κ := x.Kraus) B) (F g) t) y := by
    funext g
    rw [x.outcome_eq_vecNormSq hB hS (F g) o, ← star_dotProduct_self, Finset.sum_apply]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun y _ => star_mul_mem_moments (hc y) (hc y)

/-- The outcome probabilities on `A g` are moment functions of `τ`. -/
theorem outcome_mem_moments_right {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}
    (hτ : CarriesDeg τ k) (ht : t ≤ k) (x : CoherentExperiment (Reg n q) t) (o : x.Outcome)
    (A : Matrix (Reg n q) (Reg n q) ℂ) :
    (fun g : UG (Reg n q) => ((x.M o * x.run (A * g)).trace.re : ℂ)) ∈ moments τ :=
  outcome_mem_moments_of hτ ht x o (fun g => A * g) (linFam_optApply_mul_left A)

/-- The outcome probabilities on `gᴴ B` are moment functions of `τ`. -/
theorem outcome_mem_moments_left {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}
    (hτ : CarriesDeg τ k) (ht : t ≤ k) (x : CoherentExperiment (Reg n q) t) (o : x.Outcome)
    (B : Matrix (Reg n q) (Reg n q) ℂ) :
    (fun g : UG (Reg n q) => ((x.M o * x.run ((g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * B)).trace.re : ℂ)) ∈ moments τ :=
  outcome_mem_moments_of hτ ht x o (fun g => (g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * B) (linFam_optApply_conjTranspose_mul B)

end ApproxDesign
