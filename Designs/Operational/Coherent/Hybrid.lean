import Designs.Operational.Coherent.PureState

/-!
# Coherent queries: the hybrid argument of the two-block lift

`coherent_hybrid_tv_le` is `StrongKDesign.hybrid_tv_le` for coherent queries, with the same bound.

**Difference from prescribed types.** `Q(g₁ᴴ g₂) = sndOp · fstOp`, and whether the first of the two calls goes to `g₁` or to `g₂`
depends on `Q`. In superposition a query is therefore three calls: `callA` to `g₁` (the first call for `Uᵀ, U†`), `callB` to
`g₂` (the first call for `U, Ū`, the second for `Uᵀ, U†`), `callC` to `g₁` (the second call for `U, Ū`).

**Why the count stays `2t + 1`.** Between `callC` of one query and `callA` of the next there is only a channel of Bob, so both
together are one call to `g₁`. The `callA` of the first query acts on a constant state and costs no more than the start of
the hybrid argument (`hdist_start_le`). So `t` queries cost `t` calls to `g₂`, `t` calls to `g₁`, and the start.

**Degrees.** The entries of the state no longer have one common bidegree. `DegLe d F` says that every entry is a sum of terms
of bidegrees `(a, b)` with `a + b ≤ d`; this is enough for `IsCoeff`.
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

theorem optApply_split (o : Option Query) (g₁ g₂ : Matrix (Reg n q) (Reg n q) ℂ) :
    optApply o (g₁ᴴ * g₂) = callC o g₁ * (callB o g₂ * callA o g₁) := by
  sorry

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
  sorry

/-- **The hybrid bound for coherent queries.** Let `τ` carry the degrees up to `k`, let `ν` be left invariant on the moments of
`τ`, and let `μᵢ` and `ν` pass the test bound with `ηᵢ`. Then an experiment with `t ≤ k` coherent queries to `g₁ᴴ g₂` has
outcome distributions under `(μ₁, μ₂)` and under `(ν, ν)` at total variation distance at most
`(2t + 1)(√(2η₁) + √(2η₂))`. -/
theorem coherent_hybrid_tv_le {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}
    (hτ : CarriesDeg τ k) {I₁ I₂ J : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J]
    [DecidableEq J] {μ₁ : FinLaw (UG (Reg n q)) I₁} {μ₂ : FinLaw (UG (Reg n q)) I₂} {ν : FinLaw (UG (Reg n q)) J}
    (hν : LeftInv τ ν) {η₁ η₂ : ℝ} (h₁ : TestBound τ μ₁ ν η₁) (h₂ : TestBound τ μ₂ ν η₂) (ht : t ≤ k)
    (x : CoherentExperiment (Reg n q) t) :
    tv (fun o => μ₁.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re)
      (fun o => ν.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) ≤
      (2 * t + 1) * (√(2 * η₁) + √(2 * η₂)) := by
  sorry

/-- The outcome probabilities on `A g` are moment functions of `τ`. -/
theorem outcome_mem_moments_right {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}
    (hτ : CarriesDeg τ k) (ht : t ≤ k) (x : CoherentExperiment (Reg n q) t) (o : x.Outcome)
    (A : Matrix (Reg n q) (Reg n q) ℂ) :
    (fun g : UG (Reg n q) => ((x.M o * x.run (A * g)).trace.re : ℂ)) ∈ moments τ := by
  sorry

/-- The outcome probabilities on `gᴴ B` are moment functions of `τ`. -/
theorem outcome_mem_moments_left {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}
    (hτ : CarriesDeg τ k) (ht : t ≤ k) (x : CoherentExperiment (Reg n q) t) (o : x.Outcome)
    (B : Matrix (Reg n q) (Reg n q) ℂ) :
    (fun g : UG (Reg n q) => ((x.M o * x.run ((g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * B)).trace.re : ℂ)) ∈ moments τ := by
  sorry

end ApproxDesign
