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
* `TvContr Φ`: `Φ` does not increase `DiffLe` (data processing). Every conditional expectation is one
  (`Rqc.IsCondExp.tvContr`; its dual maps POVMs to POVMs), and the class is closed under composition.
* `ceComp F L`: the composition of the maps `F i` along the list `L`, head first.

## Main results

* `DiffLe.add`, `TvLe.trans`, `TvLe.symm`, `tvLe_self`: triangle inequality and symmetry;
* `diffLe_sub_of_posSemidef`: `½ (tr X + tr Y)` for `X, Y ⪰ 0`; `diffLe_of_lower`: `X ⪰ (1 − ε) Y` with equal traces
  gives `ε tr Y`; `tvLe_of_cpLe`: `Ψ ≤_CP c F` with both trace preserving gives `c − 1` on states;
* `DiffLe.of_isometry`: transport along a partial isometry `J` (`D = J†J D J†J`): a bound for `J D J†` is a bound
  for `D`;
* `sum_abs_re_trace_le_sqrt`: Cauchy–Schwarz over a POVM, `Σ_o |tr(M_o A σ B†)| ≤ √tr(Aσ A†) √tr(Bσ B†)`;
* `tvLe_ceComp_hybrid`: the hybrid argument along a list of maps;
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

theorem DiffLe.smul {D : Matrix ι ι ℂ} {δ : ℝ} (h : DiffLe D δ) (r : ℝ) : DiffLe (r • D) (|r| * δ) := by
  intro Ω _ M hM hs
  have e : ∀ o, (M o * (r • D)).trace.re = r * (M o * D).trace.re := fun o => by
    rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
  simp only [e, abs_mul, ← Finset.mul_sum]
  have := h Ω M hM hs
  have h0 : 0 ≤ |r| := abs_nonneg r
  nlinarith

theorem DiffLe.neg {D : Matrix ι ι ℂ} {δ : ℝ} (h : DiffLe D δ) : DiffLe (-D) δ := by
  have := h.smul (-1)
  simpa using this

theorem diffLe_zero : DiffLe (0 : Matrix ι ι ℂ) 0 := fun Ω _ M _ _ => by simp

theorem TvLe.mono {X Y : Matrix ι ι ℂ} {δ δ' : ℝ} (h : TvLe X Y δ) (hδ : δ ≤ δ') : TvLe X Y δ' :=
  tvLe_iff_diffLe.2 ((tvLe_iff_diffLe.1 h).mono hδ)

theorem TvLe.trans {X Y Z : Matrix ι ι ℂ} {δ₁ δ₂ : ℝ} (h₁ : TvLe X Y δ₁) (h₂ : TvLe Y Z δ₂) :
    TvLe X Z (δ₁ + δ₂) := by
  rw [tvLe_iff_diffLe] at *
  have := h₁.add h₂
  rwa [sub_add_sub_cancel] at this

theorem TvLe.symm {X Y : Matrix ι ι ℂ} {δ : ℝ} (h : TvLe X Y δ) : TvLe Y X δ := by
  rw [tvLe_iff_diffLe] at *
  have := h.neg
  rwa [neg_sub] at this

theorem tvLe_self (X : Matrix ι ι ℂ) : TvLe X X 0 := by
  rw [tvLe_iff_diffLe, sub_self]; exact diffLe_zero

/-- For a POVM and `X ⪰ 0`, `Σ_o re tr(M_o X) = re tr X`. -/
theorem sum_re_trace_povm {Ω : Type} [Fintype Ω] {M : Ω → Matrix ι ι ℂ} (hs : ∑ o, M o = 1)
    (X : Matrix ι ι ℂ) : ∑ o, (M o * X).trace.re = X.trace.re := by
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hs, Matrix.one_mul]

/-- `½ Σ_o |re tr(M_o X)| = ½ re tr X` for `X ⪰ 0`. -/
theorem diffLe_of_posSemidef {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : DiffLe X (X.trace.re / 2) := by
  intro Ω _ M hM hs
  have e : ∀ o, |(M o * X).trace.re| = (M o * X).trace.re := fun o =>
    abs_of_nonneg (Rqc.re_trace_mul_nonneg (hM o) hX)
  simp only [e, sum_re_trace_povm hs]
  linarith

theorem diffLe_sub_of_posSemidef {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    DiffLe (X - Y) ((X.trace.re + Y.trace.re) / 2) := by
  have := (diffLe_of_posSemidef hX).add (diffLe_of_posSemidef hY).neg
  rw [← sub_eq_add_neg] at this
  exact this.mono (by linarith)

/-- **Lower bound.** If `X − (1 − ε) Y ⪰ 0`, `Y ⪰ 0`, `tr X = tr Y` and `0 ≤ ε`, then `DiffLe (X − Y) (ε tr Y)`. -/
theorem diffLe_of_lower {X Y : Matrix ι ι ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hXY : (X - (1 - ε) • Y).PosSemidef)
    (hY : Y.PosSemidef) (htr : X.trace = Y.trace) : DiffLe (X - Y) (ε * Y.trace.re) := by
  have hD := diffLe_of_posSemidef hXY
  have hYd := (diffLe_of_posSemidef hY).smul (-ε)
  have e : X - (1 - ε) • Y + (-ε) • Y = X - Y := by
    rw [sub_smul, one_smul, neg_smul]; abel
  have := hD.add hYd
  rw [e] at this
  refine this.mono (le_of_eq ?_)
  rw [trace_sub, Complex.sub_re, trace_smul, Complex.smul_re, smul_eq_mul, htr, abs_neg, abs_of_nonneg hε]
  ring

/-- **Sub-POVM tests.** A `DiffLe` bound holds for every family `M_o ⪰ 0` with `Σ M_o ⪯ 1`. -/
theorem DiffLe.subPovm {D : Matrix ι ι ℂ} {δ : ℝ} (h : DiffLe D δ) {Ω : Type} [Fintype Ω]
    {M : Ω → Matrix ι ι ℂ} (hM : ∀ o, (M o).PosSemidef) (hs : (1 - ∑ o, M o).PosSemidef) :
    (1 / 2 : ℝ) * ∑ o, |(M o * D).trace.re| ≤ δ := by
  let M' : Option Ω → Matrix ι ι ℂ := fun o => o.elim (1 - ∑ o, M o) M
  have hM' : ∀ o, (M' o).PosSemidef := fun o => by cases o <;> simp [M', hs, hM]
  have hs' : ∑ o, M' o = 1 := by
    rw [Fintype.sum_option]; simp [M']
  have := h (Option Ω) M' hM' hs'
  rw [Fintype.sum_option] at this
  have h0 : 0 ≤ |(M' none * D).trace.re| := abs_nonneg _
  simp only [M', Option.elim_some] at this
  nlinarith

/-- **Transport along a partial isometry.** If `J†J D J†J = D` and `J J†` is a projection, a bound for `J D J†` is
a bound for `D`. -/
theorem DiffLe.of_isometry {κ : Type*} [Fintype κ] [DecidableEq κ] {J : Matrix κ ι ℂ} {D : Matrix ι ι ℂ}
    {δ : ℝ} (hJ : J * Jᴴ * (J * Jᴴ) = J * Jᴴ) (hD : Jᴴ * J * D * (Jᴴ * J) = D) (h : DiffLe (J * D * Jᴴ) δ) :
    DiffLe D δ := by
  intro Ω _ M hM hs
  have hN : ∀ o, (J * M o * Jᴴ).PosSemidef := fun o => (hM o).mul_mul_conjTranspose_same J
  have hsum : ∑ o, J * M o * Jᴴ = J * Jᴴ := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hs, Matrix.mul_one]
  have hP : (1 - J * Jᴴ).PosSemidef := by
    have hh : (1 - J * Jᴴ)ᴴ = 1 - J * Jᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    have hidem : (1 - J * Jᴴ) * (1 - J * Jᴴ) = 1 - J * Jᴴ := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hJ]
      abel
    have := posSemidef_conjTranspose_mul_self (1 - J * Jᴴ)
    rwa [hh, hidem] at this
  have e : ∀ o, (M o * D).trace = (J * M o * Jᴴ * (J * D * Jᴴ)).trace := fun o => by
    calc (M o * D).trace = (M o * (Jᴴ * J * D * (Jᴴ * J))).trace := by rw [hD]
      _ = ((M o * Jᴴ * J * D * Jᴴ) * J).trace := by simp only [Matrix.mul_assoc]
      _ = (J * (M o * Jᴴ * J * D * Jᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (J * M o * Jᴴ * (J * D * Jᴴ)).trace := by simp only [Matrix.mul_assoc]
  simp only [e]
  exact h.subPovm hN (by rw [hsum]; exact hP)

end Diff

/-! ## Data processing -/

section Contr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Φ` does not increase `DiffLe` bounds. -/
def TvContr (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop :=
  ∀ (D : Matrix ι ι ℂ) (δ : ℝ), DiffLe D δ → DiffLe (Φ D) δ

/-- **Data processing for a conditional expectation**: its dual is itself, which maps POVMs to POVMs. -/
theorem _root_.Rqc.IsCondExp.tvContr {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : Rqc.IsCondExp E) : TvContr E := by
  intro D δ h Ω _ M hM hs
  have e : ∀ o, (M o * E D).trace = (E (M o) * D).trace := fun o => (hE.trace_mul _ _).symm
  simp only [e]
  refine h Ω (fun o => E (M o)) (fun o => hE.posSemidef _ (hM o)) ?_
  rw [← map_sum, hs, hE.map_one]

theorem tvContr_id : TvContr (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) := fun _ _ h => h

theorem TvContr.comp {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : TvContr Φ) (hΨ : TvContr Ψ) :
    TvContr (Φ ∘ₗ Ψ) := fun D δ h => hΦ _ _ (hΨ D δ h)

theorem TvContr.tvLe {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : TvContr Φ) {X Y : Matrix ι ι ℂ} {δ : ℝ}
    (h : TvLe X Y δ) : TvLe (Φ X) (Φ Y) δ := by
  rw [tvLe_iff_diffLe] at *
  rw [← map_sub]
  exact hΦ _ _ h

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

omit [Fintype ι] [DecidableEq ι] in
theorem ceComp_append (L L' : List κ) : ceComp F (L ++ L') = ceComp F L' ∘ₗ ceComp F L := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.cons_append, ceComp_cons, ih, ceComp_cons, LinearMap.comp_assoc]

theorem tvContr_ceComp {F : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} (hF : ∀ i, TvContr (F i)) :
    ∀ L : List κ, TvContr (ceComp F L)
  | [] => tvContr_id
  | i :: L => (tvContr_ceComp hF L).comp (hF i)

/-- **The hybrid argument.** If replacing `Φ i` by `Ψ i` on the state reached by the `Φ`'s costs `d i`, and the
`Ψ`'s are contractive, the whole composition costs `Σ d i`. -/
theorem tvLe_ceComp_hybrid {Φ Ψ : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} (hΨ : ∀ i, TvContr (Ψ i)) (d : κ → ℝ) :
    ∀ (L : List κ) (ρ : Matrix ι ι ℂ),
      (∀ pre i post, L = pre ++ i :: post → TvLe (Φ i (ceComp Φ pre ρ)) (Ψ i (ceComp Φ pre ρ)) (d i)) →
      TvLe (ceComp Φ L ρ) (ceComp Ψ L ρ) (L.map d).sum
  | [], ρ, _ => by simpa using tvLe_self ρ
  | i :: L, ρ, h => by
    have h1 := tvLe_ceComp_hybrid hΨ d L (Φ i ρ) fun pre j post hL => by
      have := h (i :: pre) j post (by rw [hL]; rfl)
      simpa using this
    have h2 := (tvContr_ceComp hΨ L).tvLe (h [] i L rfl)
    simp only [ceComp_cons, LinearMap.comp_apply, ceComp_nil, LinearMap.id_apply] at h1 h2 ⊢
    rw [List.map_cons, List.sum_cons, add_comm]
    exact h1.trans h2

end Contr

/-! ## Completely positive order -/

section CP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`Ψ ≤_CP c F` gives `c − 1` on states**, for `Ψ`, `F` trace preserving, `Ψ` positive and `c ≥ 1`. -/
theorem tvLe_of_cpLe {Ψ F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {c : ℝ} (hc : 1 ≤ c)
    (h : Rqc.CPLe Ψ ((c : ℂ) • F)) (hΨ : ∀ X, (Ψ X).trace = X.trace) (hF : ∀ X, (F X).trace = X.trace)
    (hΨp : ∀ X, X.PosSemidef → (Ψ X).PosSemidef) {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ Rqc.stateSet ι) :
    TvLe (Ψ ρ) (F ρ) (c - 1) := by
  have hc0 : 0 < c := by linarith
  have hsub := h.posSemidef_sub_apply hρ.1
  rw [LinearMap.smul_apply] at hsub
  have hlow : (F ρ - (1 - (1 - c⁻¹)) • Ψ ρ).PosSemidef := by
    have := hsub.smul (inv_nonneg.2 hc0.le)
    have key : (c⁻¹ : ℝ) • ((c : ℂ) • F ρ) = F ρ := by
      rw [Complex.coe_smul, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
    convert this using 1
    rw [sub_sub_cancel, smul_sub, key]
  have hε : 0 ≤ 1 - c⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hc)
  have htr : (F ρ).trace = (Ψ ρ).trace := by rw [hF, hΨ]
  have hΨtr : (Ψ ρ).trace.re = 1 := by rw [hΨ]; exact hρ.2
  have hd := diffLe_of_lower hε hlow (hΨp ρ hρ.1) htr
  rw [hΨtr, mul_one] at hd
  refine (tvLe_iff_diffLe.2 hd).symm.mono ?_
  have : 0 ≤ (c - 1) ^ 2 / c := by positivity
  have e : c - 1 - (1 - c⁻¹) = (c - 1) ^ 2 / c := by field_simp
  linarith

end CP

/-! ## Cauchy–Schwarz over a POVM -/

section CS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|re tr(N A σ B†)| ≤ √re tr(N A σ A†) · √re tr(N B σ B†)` for `N, σ ⪰ 0`. -/
theorem abs_re_trace_mul_le_sqrt {N σ : Matrix ι ι ℂ} (hN : N.PosSemidef) (hσ : σ.PosSemidef)
    (A B : Matrix ι ι ℂ) :
    |(N * (A * σ * Bᴴ)).trace.re| ≤
      √((N * (A * σ * Aᴴ)).trace.re) * √((N * (B * σ * Bᴴ)).trace.re) := by
  obtain ⟨G, rfl⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hN
  obtain ⟨S, rfl⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hσ
  have e : ∀ X Y : Matrix ι ι ℂ, (Gᴴ * G * (X * (Sᴴ * S) * Yᴴ)).trace = ((G * X * Sᴴ) * (G * Y * Sᴴ)ᴴ).trace := by
    intro X Y
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e, e, e]
  exact (Complex.abs_re_le_norm _).trans (Rqc.norm_trace_mul_conjTranspose_le _ _)

/-- **Cauchy–Schwarz over a POVM**: `Σ_o |re tr(M_o A σ B†)| ≤ √re tr(A σ A†) · √re tr(B σ B†)`. -/
theorem sum_abs_re_trace_le_sqrt {Ω : Type} [Fintype Ω] {M : Ω → Matrix ι ι ℂ} (hM : ∀ o, (M o).PosSemidef)
    (hs : ∑ o, M o = 1) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (A B : Matrix ι ι ℂ) :
    ∑ o, |(M o * (A * σ * Bᴴ)).trace.re| ≤ √((A * σ * Aᴴ).trace.re) * √((B * σ * Bᴴ).trace.re) := by
  calc ∑ o, |(M o * (A * σ * Bᴴ)).trace.re|
      ≤ ∑ o, √((M o * (A * σ * Aᴴ)).trace.re) * √((M o * (B * σ * Bᴴ)).trace.re) :=
        Finset.sum_le_sum fun o _ => abs_re_trace_mul_le_sqrt (hM o) hσ A B
    _ ≤ √(∑ o, (M o * (A * σ * Aᴴ)).trace.re) * √(∑ o, (M o * (B * σ * Bᴴ)).trace.re) := by
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
        congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun o _ => Real.sq_sqrt ?_
        · exact Rqc.re_trace_mul_nonneg (hM o) (hσ.mul_mul_conjTranspose_same A)
        · exact Rqc.re_trace_mul_nonneg (hM o) (hσ.mul_mul_conjTranspose_same B)
    _ = _ := by rw [sum_re_trace_povm hs, sum_re_trace_povm hs]

end CS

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
