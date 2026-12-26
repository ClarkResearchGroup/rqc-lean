import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters
import Designs.TwoCopies.Criteria.SameKernel
import Designs.Weak.Relative.SecondMoments.SignChain.Algebra

/-!
# The sign kernel of a circuit in the basis of characters

The sign kernel `P_S` of a circuit `S` (`BlockEquilibration.schedKernel`) acts on the characters `χ_A`, `A` a set of
sites, with nonnegative coefficients. This file follows the row sums of these coefficients through the circuit.

* `gateAct q e F`: one gate `e` acting on a function `F` of the set `A`. If `e` has exactly one end in `A`, the value is
  `β (F (A \ e) + F (A ∪ e))` with `β = q/(q² + 1)`, otherwise it is `F A`. `schedAct q S F` is the action of `S`.
* `mulVec_charF`: `(P_S χ_A)(x) = schedAct q S (B ↦ χ_B(x)) A`.
* `pow_mul_schedKernel`: `2^n P_S(+, +) = ∑_A schedAct q S 1 A`, where `+` is the all-true configuration.
* `schedAct_compl`: `schedAct q S 1` takes the same value on `A` and on its complement.
* `gateUpd q e y`: the numbers `y'` with `y'_i = y'_j = β (1 + y_i y_j)` at the ends `i`, `j` of `e` and `y' = y`
  elsewhere. `prod_gateUpd_le`: `∏_{i ∈ A} y'_i ≤ gateAct q e (B ↦ ∏_{i ∈ B} y_i) A` if all `y_i` are in `[1/q, 1]`.
* `chainVal q S`: these numbers after the circuit, from `y = 1`. `prod_chainVal_le`: `∏_{i ∈ A} y_i ≤ schedAct q S 1 A`.
-/

open Finset

noncomputable section

namespace StrongDesign.WeakRelativeLower

open BlockEquilibration

variable {n : ℕ}

/-! ## Splitting two sites out of a product -/

/-- Split the two sites `u`, `v` out of a product. -/
theorem prod_split_two (s : Finset (Fin n)) (f : Fin n → ℝ) {u v : Fin n} (h : u ≠ v) :
    ∏ i ∈ s, f i = (if u ∈ s then f u else 1) * (if v ∈ s then f v else 1) * ∏ i ∈ (s.erase u).erase v, f i := by
  have hu : ∏ i ∈ s, f i = (if u ∈ s then f u else 1) * ∏ i ∈ s.erase u, f i := by
    split_ifs with h1
    · exact (Finset.mul_prod_erase s f h1).symm
    · rw [Finset.erase_eq_of_notMem h1, one_mul]
  have hmem : v ∈ s.erase u ↔ v ∈ s := by simp [Finset.mem_erase, h.symm]
  have hv : ∏ i ∈ s.erase u, f i = (if v ∈ s then f v else 1) * ∏ i ∈ (s.erase u).erase v, f i := by
    split_ifs with h1
    · exact (Finset.mul_prod_erase _ f (hmem.2 h1)).symm
    · rw [Finset.erase_eq_of_notMem (fun h2 => h1 (hmem.1 h2)), one_mul]
  rw [hu, hv, mul_assoc]

/-- The same for the product over all sites. -/
theorem prod_univ_split_two (f : Fin n → ℝ) {u v : Fin n} (h : u ≠ v) :
    ∏ i, f i = f u * f v * ∏ i ∈ ((univ : Finset (Fin n)).erase u).erase v, f i := by
  have h1 := prod_split_two univ f h
  rwa [ite_eq_left (mem_univ u), ite_eq_left (mem_univ v)] at h1

/-- The product over the set in which `u` has copied the membership of `v`. -/
theorem prod_pullback (A : Finset (Fin n)) (f : Fin n → ℝ) {u v : Fin n} (h : u ≠ v) :
    ∏ i ∈ pullback A u v, f i = (if v ∈ A then f u * f v else 1) * ∏ i ∈ (A.erase u).erase v, f i := by
  have hm : ∀ i, i ∈ pullback A u v ↔ relabel u v i ∈ A := fun i =>
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
  have h1 : u ∈ pullback A u v ↔ v ∈ A := by rw [hm, relabel, Function.update_self]
  have h2 : v ∈ pullback A u v ↔ v ∈ A := by rw [hm, relabel, Function.update_of_ne h.symm, id]
  have h3 : ((pullback A u v).erase u).erase v = (A.erase u).erase v := by
    ext i
    simp only [Finset.mem_erase, hm]
    constructor
    · rintro ⟨a1, a2, a3⟩
      rw [relabel, Function.update_of_ne a2] at a3
      exact ⟨a1, a2, a3⟩
    · rintro ⟨a1, a2, a3⟩
      refine ⟨a1, a2, ?_⟩
      rw [relabel, Function.update_of_ne a2]
      exact a3
  rw [prod_split_two _ f h, h3]
  by_cases hv : v ∈ A
  · rw [ite_eq_left (h1.2 hv), ite_eq_left (h2.2 hv), ite_eq_left hv]
  · rw [ite_eq_right (fun h' => hv (h1.1 h')), ite_eq_right (fun h' => hv (h2.1 h')), ite_eq_right hv]
    ring

/-! ## The action on functions of a set -/

/-- One gate `e` acting on a function `F` of the set of sites. `pullback A u v` is `A` after `u` has copied the
membership of `v`. If `e` has exactly one end in `A`, the two sets are `A` without `e` and `A` with `e`; otherwise both
are `A`. The factor is `η = 2q/(q² + 1)` in the first case and `1` in the second. -/
def gateAct (q : ℝ) (e : Edge n) (F : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  (if Crosses A (e.1.1, e.1.2) then eta q else 1) *
    ((F (pullback A e.1.1 e.1.2) + F (pullback A e.1.2 e.1.1)) / 2)

/-- The action of a circuit. The last gate acts first on `F`. -/
def schedAct (q : ℝ) (S : List (Edge n)) (F : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ := S.foldr (gateAct q) F

theorem schedAct_cons (q : ℝ) (e : Edge n) (S : List (Edge n)) (F : Finset (Fin n) → ℝ) :
    schedAct q (e :: S) F = gateAct q e (schedAct q S F) := rfl

theorem gateAct_mono {q : ℝ} (hq : 1 < q) (e : Edge n) {F G : Finset (Fin n) → ℝ} (h : ∀ A, F A ≤ G A)
    (A : Finset (Fin n)) : gateAct q e F A ≤ gateAct q e G A := by
  have hc : 0 ≤ if Crosses A (e.1.1, e.1.2) then eta q else 1 := by
    split_ifs
    · exact (zero_lt_eta hq).le
    · exact zero_le_one
  have h1 := h (pullback A e.1.1 e.1.2)
  have h2 := h (pullback A e.1.2 e.1.1)
  unfold gateAct
  exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hc

/-- A gate treats a set and its complement alike. -/
theorem gateAct_compl (q : ℝ) (e : Edge n) {F : Finset (Fin n) → ℝ} (hF : ∀ A, F Aᶜ = F A) (A : Finset (Fin n)) :
    gateAct q e F Aᶜ = gateAct q e F A := by
  have h1 : ∀ u v : Fin n, pullback Aᶜ u v = (pullback A u v)ᶜ := by
    intro u v
    ext i
    simp only [pullback, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  have h2 : Crosses Aᶜ (e.1.1, e.1.2) ↔ Crosses A (e.1.1, e.1.2) := by
    simp only [Crosses, Finset.mem_compl, not_iff_not]
  unfold gateAct
  rw [h1, h1, hF, hF]
  by_cases h : Crosses A (e.1.1, e.1.2)
  · rw [ite_eq_left h, ite_eq_left (h2.2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h2.1 h')]

theorem schedAct_compl (q : ℝ) (S : List (Edge n)) (A : Finset (Fin n)) :
    schedAct q S (fun _ => 1) Aᶜ = schedAct q S (fun _ => 1) A := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih => exact gateAct_compl q e ih A

/-! ## The sign kernel -/

theorem schedKernel_get_cons (q : ℝ) (e : Edge n) (S : List (Edge n)) :
    schedKernel q (toGateList (e :: S).get) =
      schedKernel q (toGateList S.get) * BlockEquilibration.gateKernel q (toGate e) := by
  have h : ∀ (W : List (Gate n)) (g : Gate n),
      schedKernel q (W ++ [g]) = schedKernel q W * BlockEquilibration.gateKernel q g :=
    fun W g => by simp [schedKernel, List.prod_append]
  rw [toGateList_get, toGateList_get, List.map_cons, List.reverse_cons, h]

/-- **The sign kernel on characters.** -/
theorem mulVec_charF {q : ℝ} (hq : 1 < q) (S : List (Edge n)) (A : Finset (Fin n)) (x : Config n) :
    (schedKernel q (toGateList S.get)).mulVec (charF A) x = schedAct q S (fun B => charF B x) A := by
  induction S generalizing A with
  | nil =>
    rw [toGateList_get]
    simp [schedKernel, schedAct]
  | cons e S ih =>
    have h : (BlockEquilibration.gateKernel q (toGate e)).mulVec (charF A) =
        ((if Crosses A (e.1.1, e.1.2) then eta q else 1) / 2) •
          (charF (pullback A e.1.1 e.1.2) + charF (pullback A e.1.2 e.1.1)) := by
      funext y
      refine (gate_char hq (toGate e) A y).trans ?_
      change (if Crosses A (e.1.1, e.1.2) then eta q else 1) *
          ((charF (pullback A e.1.1 e.1.2) y + charF (pullback A e.1.2 e.1.1) y) / 2) =
        (if Crosses A (e.1.1, e.1.2) then eta q else 1) / 2 *
          (charF (pullback A e.1.1 e.1.2) y + charF (pullback A e.1.2 e.1.1) y)
      ring
    rw [schedKernel_get_cons, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply,
      Pi.add_apply, ih, ih, smul_eq_mul, schedAct_cons, gateAct]
    ring

/-- The all-true configuration `+`. -/
def plus (n : ℕ) : Config n := fun _ => true

theorem charF_plus (A : Finset (Fin n)) : charF A (plus n) = 1 :=
  Finset.prod_eq_one fun _ _ => by simp [plus, spin]

/-- **The entry of the sign kernel at `(+, +)`.** -/
theorem pow_mul_schedKernel {q : ℝ} (hq : 1 < q) (S : List (Edge n)) :
    2 ^ n * schedKernel q (toGateList S.get) (plus n) (plus n) = ∑ A, schedAct q S (fun _ => 1) A := by
  set K := schedKernel q (toGateList S.get)
  have h1 : ∀ A, schedAct q S (fun _ => 1) A = ∑ τ, K (plus n) τ * charF A τ := fun A => by
    have h2 := mulVec_charF hq S A (plus n)
    simp only [charF_plus] at h2
    rw [← h2]
    rfl
  calc 2 ^ n * K (plus n) (plus n) = ∑ τ, K (plus n) τ * (2 ^ n * if plus n = τ then 1 else 0) := by
        rw [Finset.sum_eq_single (plus n)]
        · rw [ite_eq_left rfl, mul_one, mul_comm]
        · intro τ _ hτ
          rw [ite_eq_right (Ne.symm hτ), mul_zero, mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
    _ = ∑ τ, ∑ A, K (plus n) τ * charF A τ := Finset.sum_congr rfl fun τ _ => by
        rw [indicator_expansion τ (plus n), Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => by rw [charF_plus, mul_one]
    _ = ∑ A, ∑ τ, K (plus n) τ * charF A τ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun A _ => (h1 A).symm

/-! ## One gate on a product -/

/-- The numbers `y` after the gate `e`: both ends get the value `β (1 + y_i y_j)`, `β = q/(q² + 1) = η/2`. -/
def gateUpd (q : ℝ) (e : Edge n) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i = e.1.1 ∨ i = e.1.2 then eta q / 2 * (1 + y e.1.1 * y e.1.2) else y i

theorem gateUpd_fst (q : ℝ) (e : Edge n) (y : Fin n → ℝ) :
    gateUpd q e y e.1.1 = eta q / 2 * (1 + y e.1.1 * y e.1.2) := ite_eq_left (Or.inl rfl)

theorem gateUpd_snd (q : ℝ) (e : Edge n) (y : Fin n → ℝ) :
    gateUpd q e y e.1.2 = eta q / 2 * (1 + y e.1.1 * y e.1.2) := ite_eq_left (Or.inr rfl)

/-- The sites away from the gate do not change. -/
theorem prod_gateUpd_rest (q : ℝ) (e : Edge n) (y : Fin n → ℝ) (A : Finset (Fin n)) (g : ℝ → ℝ) :
    ∏ i ∈ (A.erase e.1.1).erase e.1.2, g (gateUpd q e y i) = ∏ i ∈ (A.erase e.1.1).erase e.1.2, g (y i) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
  have h3 : ¬ (i = e.1.1 ∨ i = e.1.2) := not_or.2 ⟨(Finset.mem_erase.1 h2).1, h1⟩
  rw [gateUpd, ite_eq_right h3]

theorem half_eta_mul (q s : ℝ) : eta q / 2 * (1 + s) = q * (1 + s) / (q ^ 2 + 1) := by
  unfold eta
  ring

/-- `(β (1 + s))² ≤ s` for `1/q² ≤ s ≤ 1`. -/
theorem half_eta_sq_le {q s : ℝ} (hq : 1 < q) (h1 : 1 ≤ q ^ 2 * s) (h2 : s ≤ 1) :
    eta q / 2 * (1 + s) * (eta q / 2 * (1 + s)) ≤ s := by
  have hD : 0 < q ^ 2 + 1 := by positivity
  have h3 : 0 ≤ q ^ 2 - s := by nlinarith only [hq, h2]
  have h4 := mul_nonneg (sub_nonneg.2 h1) h3
  rw [half_eta_mul, div_mul_div_comm, div_le_iff₀ (mul_pos hD hD)]
  nlinarith only [h4]

theorem nonneg_of_one_le_mul {q t : ℝ} (hq : 1 < q) (h : 1 ≤ q * t) : 0 ≤ t := by
  have h1 : 0 ≤ t * q := by linarith only [h]
  exact nonneg_of_mul_nonneg_left h1 (by linarith only [hq])

/-- The value of `gateAct` at a product. -/
theorem gateAct_prod (q : ℝ) (y : Fin n → ℝ) (e : Edge n) (A : Finset (Fin n)) :
    gateAct q e (fun B => ∏ i ∈ B, y i) A = (if Crosses A (e.1.1, e.1.2) then eta q else 1) *
      (((if e.1.2 ∈ A then y e.1.1 * y e.1.2 else 1) + if e.1.1 ∈ A then y e.1.1 * y e.1.2 else 1) / 2) *
        ∏ i ∈ (A.erase e.1.1).erase e.1.2, y i := by
  change (if Crosses A (e.1.1, e.1.2) then eta q else 1) *
    (((∏ i ∈ pullback A e.1.1 e.1.2, y i) + (∏ i ∈ pullback A e.1.2 e.1.1, y i)) / 2) = _
  rw [prod_pullback A y e.2, prod_pullback A y (Ne.symm e.2), Finset.erase_right_comm (a := e.1.2),
    mul_comm (y e.1.2) (y e.1.1)]
  ring

/-- **One gate**: for numbers in `[1/q, 1]`, the product of the new numbers over `A` is at most the action of the gate
on the product of the old ones. It is an equality if at most one end of the gate is in `A`. -/
theorem prod_gateUpd_le {q : ℝ} (hq : 1 < q) (e : Edge n) {y : Fin n → ℝ} (hy : ∀ i, 1 ≤ q * y i ∧ y i ≤ 1)
    (A : Finset (Fin n)) : ∏ i ∈ A, gateUpd q e y i ≤ gateAct q e (fun B => ∏ i ∈ B, y i) A := by
  have hq0 : 0 < q := by linarith only [hq]
  have hy0 : ∀ i, 0 ≤ y i := fun i => nonneg_of_one_le_mul hq (hy i).1
  have hR : 0 ≤ ∏ i ∈ (A.erase e.1.1).erase e.1.2, y i := Finset.prod_nonneg fun i _ => hy0 i
  have hrest : ∏ i ∈ (A.erase e.1.1).erase e.1.2, gateUpd q e y i = ∏ i ∈ (A.erase e.1.1).erase e.1.2, y i :=
    prod_gateUpd_rest q e y A fun t => t
  have hs1 : 1 ≤ q ^ 2 * (y e.1.1 * y e.1.2) := by
    have h := mul_le_mul (hy e.1.1).1 (hy e.1.2).1 zero_le_one (mul_nonneg hq0.le (hy0 _))
    linarith only [h]
  have hs2 : y e.1.1 * y e.1.2 ≤ 1 := (mul_le_of_le_one_left (hy0 _) (hy e.1.1).2).trans (hy e.1.2).2
  have hkey := half_eta_sq_le hq hs1 hs2
  rw [gateAct_prod q y e A, prod_split_two A (gateUpd q e y) e.2, hrest, gateUpd_fst, gateUpd_snd]
  by_cases ha : e.1.1 ∈ A <;> by_cases hb : e.1.2 ∈ A
  · have hc : ¬ Crosses A (e.1.1, e.1.2) := fun h => h (iff_of_true ha hb)
    rw [ite_eq_left ha, ite_eq_left hb, ite_eq_right hc, ite_eq_left hb, ite_eq_left ha]
    refine (mul_le_mul_of_nonneg_right hkey hR).trans (le_of_eq ?_)
    ring
  · have hc : Crosses A (e.1.1, e.1.2) := fun h => hb (h.1 ha)
    rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left hc, ite_eq_right hb, ite_eq_left ha]
    refine le_of_eq ?_
    ring
  · have hc : Crosses A (e.1.1, e.1.2) := fun h => ha (h.2 hb)
    rw [ite_eq_right ha, ite_eq_left hb, ite_eq_left hc, ite_eq_left hb, ite_eq_right ha]
    refine le_of_eq ?_
    ring
  · have hc : ¬ Crosses A (e.1.1, e.1.2) := fun h => h (iff_of_false ha hb)
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, ite_eq_right hb, ite_eq_right ha]
    refine le_of_eq ?_
    ring

/-! ## The numbers after a circuit -/

/-- The numbers after the circuit `S`, from `y = 1`. -/
def chainVal (q : ℝ) (S : List (Edge n)) : Fin n → ℝ := S.foldr (gateUpd q) fun _ => 1

theorem chainVal_cons (q : ℝ) (e : Edge n) (S : List (Edge n)) :
    chainVal q (e :: S) = gateUpd q e (chainVal q S) := rfl

theorem gateUpd_bounds {q : ℝ} (hq : 1 < q) (e : Edge n) {y : Fin n → ℝ} (hy : ∀ i, 1 ≤ q * y i ∧ y i ≤ 1)
    (i : Fin n) : 1 ≤ q * gateUpd q e y i ∧ gateUpd q e y i ≤ 1 := by
  have hq0 : 0 < q := by linarith only [hq]
  have hD : 0 < q ^ 2 + 1 := by positivity
  have hy0 : ∀ i, 0 ≤ y i := fun i => nonneg_of_one_le_mul hq (hy i).1
  by_cases h : i = e.1.1 ∨ i = e.1.2
  · have hs1 : 1 ≤ q ^ 2 * (y e.1.1 * y e.1.2) := by
      have h := mul_le_mul (hy e.1.1).1 (hy e.1.2).1 zero_le_one (mul_nonneg hq0.le (hy0 _))
      linarith only [h]
    have hs2 : y e.1.1 * y e.1.2 ≤ 1 := (mul_le_of_le_one_left (hy0 _) (hy e.1.1).2).trans (hy e.1.2).2
    rw [gateUpd, ite_eq_left h, half_eta_mul]
    constructor
    · rw [← mul_div_assoc, le_div_iff₀ hD]
      nlinarith only [hs1]
    · rw [div_le_iff₀ hD]
      have h1 := mul_le_mul_of_nonneg_left hs2 hq0.le
      nlinarith only [h1, sq_nonneg (q - 1)]
  · rw [gateUpd, ite_eq_right h]
    exact hy i

theorem chainVal_bounds {q : ℝ} (hq : 1 < q) (S : List (Edge n)) (i : Fin n) :
    1 ≤ q * chainVal q S i ∧ chainVal q S i ≤ 1 := by
  induction S generalizing i with
  | nil =>
    change 1 ≤ q * 1 ∧ (1 : ℝ) ≤ 1
    exact ⟨by linarith only [hq], le_rfl⟩
  | cons e S ih => exact gateUpd_bounds hq e ih i

theorem chainVal_nonneg {q : ℝ} (hq : 1 < q) (S : List (Edge n)) (i : Fin n) : 0 ≤ chainVal q S i :=
  nonneg_of_one_le_mul hq (chainVal_bounds hq S i).1

/-- **The lower bound for the action of a circuit on the constant function.** -/
theorem prod_chainVal_le {q : ℝ} (hq : 1 < q) (S : List (Edge n)) (A : Finset (Fin n)) :
    ∏ i ∈ A, chainVal q S i ≤ schedAct q S (fun _ => 1) A := by
  induction S generalizing A with
  | nil => exact (Finset.prod_eq_one fun _ _ => rfl).le
  | cons e S ih => exact (prod_gateUpd_le hq e (chainVal_bounds hq S) A).trans (gateAct_mono hq e ih A)

/-- A site with a gate has a value of at most `η = 2q/(q² + 1)`. -/
theorem chainVal_le_eta {q : ℝ} (hq : 1 < q) {S : List (Edge n)} {i : Fin n}
    (h : ∃ e ∈ S, e.1.1 = i ∨ e.1.2 = i) : chainVal q S i ≤ eta q := by
  induction S with
  | nil =>
    obtain ⟨e, he, -⟩ := h
    exact absurd he List.not_mem_nil
  | cons e S ih =>
    rw [chainVal_cons, gateUpd]
    by_cases hi : i = e.1.1 ∨ i = e.1.2
    · rw [ite_eq_left hi]
      have h1 : chainVal q S e.1.1 * chainVal q S e.1.2 ≤ 1 :=
        (mul_le_of_le_one_left (chainVal_nonneg hq S _) (chainVal_bounds hq S _).2).trans (chainVal_bounds hq S _).2
      have h2 := mul_le_mul_of_nonneg_left h1 (zero_lt_eta hq).le
      linarith only [h2]
    · rw [ite_eq_right hi]
      refine ih ?_
      obtain ⟨e', he', h'⟩ := h
      rcases List.mem_cons.1 he' with rfl | he'
      · exact absurd (h'.imp Eq.symm Eq.symm) hi
      · exact ⟨e', he', h'⟩

/-- The step of `le_prod_chainVal_sub`, for `a = q y_i - 1` and `b = q y_j - 1`. -/
theorem sq_mul_le (q : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 / (q ^ 2 + 1)) ^ 2 * (a * b) ≤ (a + b + a * b) / (q ^ 2 + 1) * ((a + b + a * b) / (q ^ 2 + 1)) := by
  have h1 : 0 ≤ a * b := mul_nonneg ha hb
  have h3 : (a + b) * (a + b) ≤ (a + b + a * b) * (a + b + a * b) :=
    mul_self_le_mul_self (add_nonneg ha hb) (le_add_of_nonneg_right h1)
  have h2 : 2 ^ 2 * (a * b) ≤ (a + b + a * b) * (a + b + a * b) := by
    refine le_trans ?_ h3
    nlinarith only [sq_nonneg (a - b)]
  rw [div_mul_div_comm, div_pow, div_mul_eq_mul_div, ← sq (q ^ 2 + 1)]
  exact div_le_div_of_nonneg_right h2 (sq_nonneg _)

/-- **The product of the distances from `1/q`**: every gate multiplies it by at least `(2/(q² + 1))²`. -/
theorem le_prod_chainVal_sub {q : ℝ} (hq : 1 < q) (S : List (Edge n)) :
    (q - 1) ^ n * ((2 / (q ^ 2 + 1)) ^ 2) ^ S.length ≤ ∏ i, (q * chainVal q S i - 1) := by
  have hD : 0 < q ^ 2 + 1 := by positivity
  induction S with
  | nil =>
    have h : ∀ i : Fin n, q * chainVal q ([] : List (Edge n)) i - 1 = q - 1 := fun i => by
      change q * 1 - 1 = q - 1
      rw [mul_one]
    refine le_of_eq ?_
    simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, List.length_nil, pow_zero, mul_one]
  | cons e S ih =>
    have hw : ∀ i, 0 ≤ q * chainVal q S i - 1 := fun i => sub_nonneg.2 (chainVal_bounds hq S i).1
    have hR : 0 ≤ ∏ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, (q * chainVal q S i - 1) :=
      Finset.prod_nonneg fun i _ => hw i
    have hrest : ∏ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, (q * gateUpd q e (chainVal q S) i - 1) =
        ∏ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, (q * chainVal q S i - 1) :=
      prod_gateUpd_rest q e (chainVal q S) univ fun t => q * t - 1
    have hold : ∏ i, (q * chainVal q S i - 1) = (q * chainVal q S e.1.1 - 1) * (q * chainVal q S e.1.2 - 1) *
        ∏ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, (q * chainVal q S i - 1) :=
      prod_univ_split_two (fun i => q * chainVal q S i - 1) e.2
    have hnew : ∏ i, (q * gateUpd q e (chainVal q S) i - 1) =
        (q * gateUpd q e (chainVal q S) e.1.1 - 1) * (q * gateUpd q e (chainVal q S) e.1.2 - 1) *
          ∏ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, (q * gateUpd q e (chainVal q S) i - 1) :=
      prod_univ_split_two (fun i => q * gateUpd q e (chainVal q S) i - 1) e.2
    have hval : q * (eta q / 2 * (1 + chainVal q S e.1.1 * chainVal q S e.1.2)) - 1 =
        ((q * chainVal q S e.1.1 - 1) + (q * chainVal q S e.1.2 - 1) +
          (q * chainVal q S e.1.1 - 1) * (q * chainVal q S e.1.2 - 1)) / (q ^ 2 + 1) := by
      have h := div_mul_cancel₀ (q * (1 + chainVal q S e.1.1 * chainVal q S e.1.2)) hD.ne'
      rw [half_eta_mul, eq_div_iff hD.ne']
      linear_combination q * h
    have hp : ((2 / (q ^ 2 + 1)) ^ 2) ^ (e :: S).length =
        ((2 / (q ^ 2 + 1)) ^ 2) ^ S.length * (2 / (q ^ 2 + 1)) ^ 2 := pow_succ _ _
    have hstep := sq_mul_le q (hw e.1.1) (hw e.1.2)
    rw [chainVal_cons, hnew, hrest, gateUpd_fst, gateUpd_snd, hval, hp]
    rw [hold] at ih
    have h1 := mul_le_mul_of_nonneg_left ih (sq_nonneg (2 / (q ^ 2 + 1)))
    have h2 := mul_le_mul_of_nonneg_right hstep hR
    refine le_trans (le_of_eq ?_) (h1.trans (le_trans (le_of_eq ?_) h2))
    · ring
    · ring

end StrongDesign.WeakRelativeLower

end
