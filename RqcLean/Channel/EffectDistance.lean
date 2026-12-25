import RqcLean.Entropy.Pinching.Reassembly

/-!
# Distance of two matrices on tests

Two ways to say that the matrices `X` and `Y` (usually states) are hard to distinguish, with their elementary rules.

## Main definitions

* `TvLe X Y δ`: every POVM test distinguishes `X` from `Y` with total variation at most `δ`;
* `DiffLe D δ`: `½ Σ_o |re tr(M_o D)| ≤ δ` for every POVM `M`; `TvLe X Y δ ↔ DiffLe (X − Y) δ` (`tvLe_iff_diffLe`);
* `EffClose X Y δ`: every effect `0 ≤ M ≤ 1` has probabilities in `X` and in `Y` that differ by at most `δ`.

## Main results

* `DiffLe.add`, `TvLe.trans`, `TvLe.mono`, `tvLe_self`: rules for `DiffLe` and `TvLe`;
* `Chosen.effClose_trans`, `Chosen.effClose_symm`, `Chosen.effClose_refl`, `Chosen.effClose_mono`: rules for `EffClose`;
* `effClose_map`: a positive trace-preserving map does not increase the distance on effects;
* `abs_effect_le_of_povm`, `sum_abs_povm_le_of_effClose`: for matrices of equal trace, a bound `B` for the sum over the
  outcomes of every POVM gives `B / 2` on every effect, and `β` on every effect gives `2β` for every POVM.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

/-! ## Total variation over POVM tests -/

/-- Every POVM test distinguishes `X` from `Y` with total variation at most `δ`. -/
def TvLe {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) (δ : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (M : Ω → Matrix ι ι ℂ), (∀ o, (M o).PosSemidef) → ∑ o, M o = 1 →
    (1 / 2 : ℝ) * ∑ o, |(M o * X).trace.re - (M o * Y).trace.re| ≤ δ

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

/-! ## Distance on effects -/

/-- Every effect has probabilities in `ρ` and `σ` that differ by at most `β` (half trace norm). -/
def EffClose {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ σ : Matrix κ κ ℂ) (β : ℝ) : Prop :=
  ∀ M : Matrix κ κ ℂ, M.PosSemidef → (1 - M).PosSemidef → |(M * ρ).trace.re - (M * σ).trace.re| ≤ β

namespace Chosen

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem effClose_trans {ρ σ τ : Matrix J J ℂ} {a b : ℝ} (h : EffClose ρ σ a) (h' : EffClose σ τ b) :
    EffClose ρ τ (a + b) := fun M hM hM1 =>
  (abs_sub_le _ (M * σ).trace.re _).trans (add_le_add (h M hM hM1) (h' M hM hM1))

theorem effClose_refl (ρ : Matrix J J ℂ) : EffClose ρ ρ 0 := fun M _ _ => by simp

theorem effClose_symm {ρ σ : Matrix J J ℂ} {a : ℝ} (h : EffClose ρ σ a) : EffClose σ ρ a := fun M hM hM1 => by
  rw [abs_sub_comm]; exact h M hM hM1

theorem effClose_mono {ρ σ : Matrix J J ℂ} {a b : ℝ} (h : EffClose ρ σ a) (hab : a ≤ b) : EffClose ρ σ b :=
  fun M hM hM1 => (h M hM hM1).trans hab

end Chosen

section Effects

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive trace-preserving map does not increase the effect distance. -/
theorem effClose_map {Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hpos : ∀ X, X.PosSemidef → (Λ X).PosSemidef)
    (htr : ∀ X, (Λ X).trace = X.trace) {X Y : Matrix ι ι ℂ} {β : ℝ} (h : EffClose X Y β) :
    EffClose (Λ X) (Λ Y) β := by
  intro M hM hM1
  have h1 : (1 - Rqc.dualOf Λ M).PosSemidef := by
    have e : 1 - Rqc.dualOf Λ M = Rqc.dualOf Λ (1 - M) := by
      refine Matrix.ext_iff_trace_mul_right.2 fun Z => ?_
      rw [Rqc.trace_dualOf_mul, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, Rqc.trace_dualOf_mul,
        Matrix.one_mul, Matrix.one_mul, htr]
    rw [e]
    exact Rqc.posSemidef_dualOf hpos hM1
  have := h _ (Rqc.posSemidef_dualOf hpos hM) h1
  rwa [Rqc.trace_dualOf_mul, Rqc.trace_dualOf_mul] at this

/-- Two matrices of equal trace within effect distance `β` are within `2β` against every POVM. -/
theorem sum_abs_povm_le_of_effClose {X Y : Matrix ι ι ℂ} {β : ℝ} (h : EffClose X Y β)
    (htr : X.trace.re = Y.trace.re) {Ω : Type*} [Fintype Ω] (M : Ω → Matrix ι ι ℂ) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) :
    ∑ o, |(M o * X).trace.re - (M o * Y).trace.re| ≤ 2 * β := by
  classical
  set f : Ω → ℝ := fun o => (M o * X).trace.re - (M o * Y).trace.re with hf
  have h0 : ∑ o, f o = 0 := by
    simp only [hf, Finset.sum_sub_distrib, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hsum, Matrix.one_mul]
    rw [htr, sub_self]
  set S := Finset.univ.filter fun o => 0 ≤ f o with hS
  set N := ∑ o ∈ S, M o with hN
  have hNpsd : N.PosSemidef := Matrix.posSemidef_sum _ fun o _ => hM o
  have hN1 : (1 - N).PosSemidef := by
    have e : 1 - N = ∑ o ∈ Finset.univ.filter (fun o => ¬ 0 ≤ f o), M o := by
      rw [← hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ f o), ← hS, ← hN,
        add_sub_cancel_left]
    rw [e]
    exact Matrix.posSemidef_sum _ fun o _ => hM o
  have hNf : (N * X).trace.re - (N * Y).trace.re = ∑ o ∈ S, f o := by
    simp only [hN, hf, Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_sub_distrib]
  have h1 := h N hNpsd hN1
  rw [hNf] at h1
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ f o) f
  have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ f o) (fun o => |f o|)
  have h4 : ∑ o ∈ S, |f o| = ∑ o ∈ S, f o :=
    Finset.sum_congr rfl fun o ho => abs_of_nonneg (Finset.mem_filter.1 ho).2
  have h5 : ∑ o ∈ Finset.univ.filter (fun o => ¬ 0 ≤ f o), |f o| =
      -∑ o ∈ Finset.univ.filter (fun o => ¬ 0 ≤ f o), f o := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun o ho => abs_of_neg (not_le.1 (Finset.mem_filter.1 ho).2)
  rw [← hS] at h2 h3
  have h6 := (le_abs_self _).trans h1
  change ∑ o, |f o| ≤ 2 * β
  linarith

/-- A bound against POVMs bounds every effect `0 ≤ M ≤ 1` by half, for two matrices of equal trace. -/
theorem abs_effect_le_of_povm {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ}
    (htr : X.trace = Y.trace) {B : ℝ}
    (h : ∀ M : Bool → Matrix ι ι ℂ, (∀ o, (M o).PosSemidef) → ∑ o, M o = 1 →
      ∑ o, |(M o * X).trace.re - (M o * Y).trace.re| ≤ B)
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * X).trace.re - (M * Y).trace.re| ≤ B / 2 := by
  have h2 := h (fun o => bif o then M else 1 - M) (fun o => by cases o <;> assumption)
    (by rw [Fintype.sum_bool]; exact add_sub_cancel M 1)
  rw [Fintype.sum_bool] at h2
  have e : ((1 - M) * X).trace.re - ((1 - M) * Y).trace.re = -((M * X).trace.re - (M * Y).trace.re) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, trace_sub, trace_sub, Complex.sub_re,
      Complex.sub_re, htr]
    ring
  simp only [Bool.cond_true, Bool.cond_false] at h2
  rw [e, abs_neg] at h2
  linarith

end Effects

end StrongKDesign
