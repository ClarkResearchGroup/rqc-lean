import StrongKDesign.Tools.SetChain.Basic

/-!
# The resolvent of the lazy random walk on a graph

For `λ ≥ 0`, `δ > 0` and a graph with all degrees at least `1`, the operator
`(helm λ δ r) x = (λ/2 + δ) deg x · r x − (λ/2) ∑_{y ∼ x} r y` is strictly diagonally dominant. We prove a minimum
principle for it, deduce that it is invertible, and define `res λ δ u` as the solution of
`helm λ δ r = 𝟙_u` (Lemma 4 of `Notes/13_12_single_log_middle_any_graph.tex`, Section 5).

## Main results

* `helm_min_principle`: `helm λ δ r ≥ 0` pointwise implies `r ≥ 0`.
* `helm_res`: `res λ δ u` solves `helm λ δ r = 𝟙_u`.
* `res_nonneg`: `0 ≤ res λ δ u x`.
* `sum_deg_mul_res`: `∑ₓ deg x · res λ δ u x = 1/δ`.
* `res_anti`: `δ ≤ δ'` implies `res λ δ' u x ≤ res λ δ u x`.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `(helm λ δ r) x = (λ/2 + δ) deg x · r x − (λ/2) ∑_{y ∼ x} r y`. -/
def helm (lam δ : ℝ) (r : V → ℝ) (x : V) : ℝ :=
  (lam / 2 + δ) * deg G x * r x - lam / 2 * ∑ y ∈ nbr G x, r y

/-- `helm λ δ` as a linear map. -/
def helmL (lam δ : ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun r := helm G lam δ r
  map_add' r s := by
    funext x
    simp only [helm, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' c r := by
    funext x
    simp only [helm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    ring

/-- The resolvent column `res λ δ u`: a solution of `helm λ δ r = 𝟙_u` (it exists under the hypotheses of
`helm_res`). -/
def res (lam δ : ℝ) (u : V) : V → ℝ :=
  Function.invFun (helmL G lam δ) (fun x => if x = u then 1 else 0)

variable {G}
variable {lam δ : ℝ}

omit [DecidableEq V] in
/-- Minimum principle: `helm λ δ r ≥ 0` implies `r ≥ 0`. -/
theorem helm_min_principle (hlam : 0 ≤ lam) (hδ : 0 < δ) (hdeg : ∀ x, 1 ≤ deg G x) (r : V → ℝ)
    (h : ∀ x, 0 ≤ helm G lam δ r x) (x : V) : 0 ≤ r x := by
  have : Nonempty V := ⟨x⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_min r
  have h1 : (deg G x0 : ℝ) * r x0 ≤ ∑ y ∈ nbr G x0, r y := by
    have := card_nsmul_le_sum (nbr G x0) r (r x0) (fun y _ => hx0 y)
    simpa [deg, nsmul_eq_mul] using this
  have h2 := h x0
  simp only [helm] at h2
  have h3 : lam / 2 * ((deg G x0 : ℝ) * r x0) ≤ lam / 2 * ∑ y ∈ nbr G x0, r y :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hd : (0 : ℝ) < δ * deg G x0 := mul_pos hδ (by exact_mod_cast hdeg x0)
  have h4 : 0 ≤ δ * deg G x0 * r x0 := by nlinarith
  have h5 : 0 ≤ r x0 := by
    by_contra hneg
    have := not_le.mp hneg
    nlinarith
  exact h5.trans (hx0 x)

omit [DecidableEq V] in
theorem helmL_injective (hlam : 0 ≤ lam) (hδ : 0 < δ) (hdeg : ∀ x, 1 ≤ deg G x) :
    Function.Injective (helmL G lam δ) := by
  intro a b hab
  have h0 : helmL G lam δ (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have h1 : helmL G lam δ (b - a) = 0 := by rw [map_sub, hab, sub_self]
  funext x
  have ha := helm_min_principle hlam hδ hdeg (a - b) (fun y => by
    have := congrFun h0 y; simp only [Pi.zero_apply] at this; exact this.symm ▸ le_refl _) x
  have hb := helm_min_principle hlam hδ hdeg (b - a) (fun y => by
    have := congrFun h1 y; simp only [Pi.zero_apply] at this; exact this.symm ▸ le_refl _) x
  simp only [Pi.sub_apply] at ha hb
  linarith

/-- `res λ δ u` solves `helm λ δ r = 𝟙_u`. -/
theorem helm_res (hlam : 0 ≤ lam) (hδ : 0 < δ) (hdeg : ∀ x, 1 ≤ deg G x) (u : V) :
    helm G lam δ (res G lam δ u) = fun x => if x = u then 1 else 0 := by
  have hsurj := LinearMap.injective_iff_surjective.mp (helmL_injective hlam hδ hdeg)
  exact Function.invFun_eq (hsurj _)

theorem res_nonneg (hlam : 0 ≤ lam) (hδ : 0 < δ) (hdeg : ∀ x, 1 ≤ deg G x) (u x : V) :
    0 ≤ res G lam δ u x := by
  refine helm_min_principle hlam hδ hdeg _ (fun y => ?_) x
  rw [helm_res hlam hδ hdeg u]
  dsimp only
  split_ifs <;> norm_num

/-- `∑ₓ deg x · res λ δ u x = 1/δ`. -/
theorem sum_deg_mul_res (hlam : 0 ≤ lam) (hδ : 0 < δ) (hdeg : ∀ x, 1 ≤ deg G x) (u : V) :
    ∑ x, (deg G x : ℝ) * res G lam δ u x = 1 / δ := by
  have h := congrArg (fun f : V → ℝ => ∑ x, f x) (helm_res hlam hδ hdeg u)
  simp only [helm, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true] at h
  rw [sum_sum_nbr] at h
  have h' : ∑ x, (lam / 2 + δ) * (deg G x : ℝ) * res G lam δ u x =
      (lam / 2 + δ) * ∑ x, (deg G x : ℝ) * res G lam δ u x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [h'] at h
  field_simp
  linarith

/-- The resolvent decreases in `δ`. -/
theorem res_anti (hlam : 0 ≤ lam) (hδ : 0 < δ) {δ' : ℝ} (hδδ' : δ ≤ δ')
    (hdeg : ∀ x, 1 ≤ deg G x) (u x : V) : res G lam δ' u x ≤ res G lam δ u x := by
  have hδ' : 0 < δ' := lt_of_lt_of_le hδ hδδ'
  have key : ∀ y, 0 ≤ helm G lam δ (res G lam δ u - res G lam δ' u) y := by
    intro y
    have e1 := congrFun (helm_res hlam hδ hdeg u) y
    have e2 := congrFun (helm_res hlam hδ' hdeg u) y
    have hnn := res_nonneg hlam hδ' hdeg u y
    simp only [helm, Pi.sub_apply, sum_sub_distrib] at e1 e2 ⊢
    have hd : (0 : ℝ) ≤ (δ' - δ) * deg G y * res G lam δ' u y :=
      mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hnn
    nlinarith
  have := helm_min_principle hlam hδ hdeg _ key x
  simp only [Pi.sub_apply] at this
  linarith

end StrongKDesign.SetChain
