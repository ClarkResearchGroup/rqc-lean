import Designs.LowerBounds.WeakRelative.Characters

/-!
# The site matrix of one random gate

For a pair of sites `e` let `A_e` be the symmetric `n × n` matrix that is `u` times the all-ones matrix on the two sites
of `e` and the identity elsewhere, `0 ≤ u ≤ 1/2`. For probabilities `w` of the pairs let `A = ∑ w_e A_e`. Then
`⟨1, A 1⟩ = n − 2 + 4u` for every `w`. Because `A` is positive semidefinite, the masses `a_t = ⟨1, A^t 1⟩` satisfy
`a_{t+2} − 2 r a_{t+1} + r² a_t ≥ 0` for every `r`, and with `r = a_1 / a_0` induction gives `a_{t+1} ≥ r a_t`.

The matrices are written as operators on `Fin n → ℝ`.

## Main definitions

* `siteOp u e`: the matrix `A_e`; `avgOp u w`: the matrix `A`; `siteAct u l`: the product of the `A_e` over a list.
* `siteMass u w t = ⟨1, A^t 1⟩`.

## Main results

* `sum_siteAct_reverse`: `⟨1, A_l 1⟩` does not change when the list is reversed.
* `pow_mul_le_siteMass`: `n r^t ≤ ⟨1, A^t 1⟩` if `n r = n − 2 + 4u` and `r ≥ 0`, for every `w`.
-/

open StrongDesign Finset

noncomputable section

namespace StrongKDesign.RandomEdgeSharp

variable {n : ℕ}

/-! ## One pair -/

/-- The matrix `A_e`: both sites of `e` get `u` times the sum of their two values. -/
def siteOp (u : ℝ) (e : Edge n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i = e.1.1 ∨ i = e.1.2 then u * (x e.1.1 + x e.1.2) else x i

theorem siteOp_fst (u : ℝ) (e : Edge n) (x : Fin n → ℝ) : siteOp u e x e.1.1 = u * (x e.1.1 + x e.1.2) :=
  ite_eq_left (Or.inl rfl)

theorem siteOp_snd (u : ℝ) (e : Edge n) (x : Fin n → ℝ) : siteOp u e x e.1.2 = u * (x e.1.1 + x e.1.2) :=
  ite_eq_left (Or.inr rfl)

/-- The sum over all sites with the two sites of `e` split off. -/
theorem sum_eq_pair_add (e : Edge n) (f : Fin n → ℝ) :
    ∑ i, f i = f e.1.1 + f e.1.2 + ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, f i := by
  have h1 := Finset.add_sum_erase (univ : Finset (Fin n)) f (mem_univ e.1.1)
  have h2 := Finset.add_sum_erase ((univ : Finset (Fin n)).erase e.1.1) f
    (Finset.mem_erase.2 ⟨Ne.symm e.2, mem_univ e.1.2⟩)
  linarith only [h1, h2]

/-- The sites away from the pair do not change. -/
theorem sum_siteOp_rest (u : ℝ) (e : Edge n) (x : Fin n → ℝ) (g : Fin n → ℝ → ℝ) :
    ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, g i (siteOp u e x i) =
      ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, g i (x i) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
  have h3 : ¬ (i = e.1.1 ∨ i = e.1.2) := not_or.2 ⟨(Finset.mem_erase.1 h2).1, h1⟩
  rw [siteOp, ite_eq_right h3]

/-- The bilinear form of `A_e`. -/
theorem sum_siteOp_mul (u : ℝ) (e : Edge n) (x y : Fin n → ℝ) :
    ∑ i, siteOp u e x i * y i = u * (x e.1.1 + x e.1.2) * (y e.1.1 + y e.1.2) +
      ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, x i * y i := by
  have h1 : ∑ i, siteOp u e x i * y i = siteOp u e x e.1.1 * y e.1.1 + siteOp u e x e.1.2 * y e.1.2 +
      ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, siteOp u e x i * y i :=
    sum_eq_pair_add e fun i => siteOp u e x i * y i
  have h2 : ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, siteOp u e x i * y i =
      ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, x i * y i :=
    sum_siteOp_rest u e x fun i s => s * y i
  rw [h1, h2, siteOp_fst, siteOp_snd]
  ring

/-- `A_e` is symmetric. -/
theorem sum_mul_siteOp (u : ℝ) (e : Edge n) (x y : Fin n → ℝ) :
    ∑ i, x i * siteOp u e y i = ∑ i, siteOp u e x i * y i := by
  have h0 : ∑ i, x i * siteOp u e y i = ∑ i, siteOp u e y i * x i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h1 : ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, y i * x i =
      ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, x i * y i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h0, sum_siteOp_mul u e y x, sum_siteOp_mul u e x y, h1]
  ring

/-- The sum of the entries of `A_e` is `n − 2 + 4u`. -/
theorem sum_siteOp_one (u : ℝ) (e : Edge n) : ∑ i, siteOp u e (fun _ => 1) i = (n : ℝ) - 2 + 4 * u := by
  have h1 : ∑ i, siteOp u e (fun _ => 1) i = siteOp u e (fun _ => 1) e.1.1 + siteOp u e (fun _ => 1) e.1.2 +
      ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, siteOp u e (fun _ => 1) i :=
    sum_eq_pair_add e fun i => siteOp u e (fun _ => 1) i
  have h2 : ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, siteOp u e (fun _ => 1) i =
      ∑ _i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, (1 : ℝ) :=
    sum_siteOp_rest u e (fun _ => 1) fun _ s => s
  have h3 : ∑ _i : Fin n, (1 : ℝ) = 1 + 1 + ∑ _i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, (1 : ℝ) :=
    sum_eq_pair_add e fun _ => (1 : ℝ)
  have h4 : ∑ _i : Fin n, (1 : ℝ) = n := by simp
  have h5 : siteOp u e (fun _ => 1) e.1.1 = u * (1 + 1) := siteOp_fst u e fun _ => 1
  have h6 : siteOp u e (fun _ => 1) e.1.2 = u * (1 + 1) := siteOp_snd u e fun _ => 1
  rw [h1, h2, h5, h6]
  linarith only [h3, h4]

theorem siteOp_add_mul (u : ℝ) (e : Edge n) (c : ℝ) (y z : Fin n → ℝ) (i : Fin n) :
    siteOp u e (fun j => y j + c * z j) i = siteOp u e y i + c * siteOp u e z i := by
  simp only [siteOp]
  split_ifs <;> ring

/-- `A_e` keeps vectors with entries in `[0, 1]`. -/
theorem siteOp_mem {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (e : Edge n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : Fin n) : 0 ≤ siteOp u e x i ∧ siteOp u e x i ≤ 1 := by
  by_cases h : i = e.1.1 ∨ i = e.1.2
  · rw [siteOp, ite_eq_left h]
    have h1 : 0 ≤ x e.1.1 + x e.1.2 := add_nonneg (hx _).1 (hx _).1
    have h2 : x e.1.1 + x e.1.2 ≤ 2 := by linarith only [(hx e.1.1).2, (hx e.1.2).2]
    refine ⟨mul_nonneg hu0 h1, ?_⟩
    have h3 : u * (x e.1.1 + x e.1.2) ≤ 1 / 2 * 2 := mul_le_mul hu h2 h1 (by norm_num)
    linarith only [h3]
  · rw [siteOp, ite_eq_right h]
    exact hx i

/-! ## The mean over the pairs -/

/-- The matrix `A = ∑ w_e A_e`. -/
def avgOp (u : ℝ) (w : Edge n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ e, w e * siteOp u e x i

theorem sum_mul_avgOp (u : ℝ) (w : Edge n → ℝ) (x y : Fin n → ℝ) :
    ∑ i, x i * avgOp u w y i = ∑ e, w e * ∑ i, x i * siteOp u e y i := by
  simp only [avgOp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- `A` is symmetric. -/
theorem sum_avgOp_mul (u : ℝ) (w : Edge n → ℝ) (x y : Fin n → ℝ) :
    ∑ i, avgOp u w x i * y i = ∑ i, x i * avgOp u w y i := by
  have h0 : ∑ i, avgOp u w x i * y i = ∑ i, y i * avgOp u w x i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h1 : ∀ e : Edge n, ∑ i, y i * siteOp u e x i = ∑ i, x i * siteOp u e y i := fun e =>
    (Finset.sum_congr rfl fun i _ => mul_comm (y i) (siteOp u e x i)).trans (sum_mul_siteOp u e x y).symm
  rw [h0, sum_mul_avgOp u w y x, sum_mul_avgOp u w x y]
  exact Finset.sum_congr rfl fun e _ => by rw [h1 e]

/-- `A` is positive semidefinite. -/
theorem sum_mul_avgOp_self_nonneg {u : ℝ} (hu0 : 0 ≤ u) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (x : Fin n → ℝ) :
    0 ≤ ∑ i, x i * avgOp u w x i := by
  rw [sum_mul_avgOp]
  refine Finset.sum_nonneg fun e _ => mul_nonneg (h0 e) ?_
  rw [sum_mul_siteOp, sum_siteOp_mul, mul_assoc]
  exact add_nonneg (mul_nonneg hu0 (mul_self_nonneg _)) (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

theorem avgOp_add_mul (u : ℝ) (w : Edge n → ℝ) (c : ℝ) (y z : Fin n → ℝ) :
    avgOp u w (fun j => y j + c * z j) = fun j => avgOp u w y j + c * avgOp u w z j := by
  funext i
  simp only [avgOp]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [siteOp_add_mul]
  ring

/-- `A` keeps vectors with entries in `[0, 1]`. -/
theorem avgOp_mem {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : Fin n) : 0 ≤ avgOp u w x i ∧ avgOp u w x i ≤ 1 := by
  have h2 : ∀ e : Edge n, 0 ≤ siteOp u e x i ∧ siteOp u e x i ≤ 1 := fun e => siteOp_mem hu0 hu e hx i
  constructor
  · exact Finset.sum_nonneg fun e _ => mul_nonneg (h0 e) (h2 e).1
  · calc avgOp u w x i ≤ ∑ e, w e * 1 := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h2 e).2 (h0 e)
      _ = 1 := by
        simp only [mul_one]
        exact h1

/-! ## The powers -/

theorem iterate_mem {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (t : ℕ) (i : Fin n) : 0 ≤ (avgOp u w)^[t] (fun _ => 1) i ∧ (avgOp u w)^[t] (fun _ => 1) i ≤ 1 := by
  induction t generalizing i with
  | zero =>
    change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
    exact ⟨zero_le_one, le_rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact avgOp_mem hu0 hu h0 h1 ih i

theorem iterate_add_mul (u : ℝ) (w : Edge n → ℝ) (c : ℝ) (t : ℕ) (y z : Fin n → ℝ) :
    (avgOp u w)^[t] (fun j => y j + c * z j) = fun j => (avgOp u w)^[t] y j + c * (avgOp u w)^[t] z j := by
  induction t generalizing y z with
  | zero => rfl
  | succ t ih =>
    calc (avgOp u w)^[t + 1] (fun j => y j + c * z j)
        = (avgOp u w)^[t] (avgOp u w fun j => y j + c * z j) := Function.iterate_succ_apply _ _ _
      _ = (avgOp u w)^[t] (fun j => avgOp u w y j + c * avgOp u w z j) := by rw [avgOp_add_mul]
      _ = fun j => (avgOp u w)^[t] (avgOp u w y) j + c * (avgOp u w)^[t] (avgOp u w z) j := ih _ _
      _ = _ := rfl

/-- All powers of `A` are positive semidefinite. -/
theorem iterate_form_nonneg {u : ℝ} (hu0 : 0 ≤ u) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) :
    ∀ (t : ℕ) (x : Fin n → ℝ), 0 ≤ ∑ i, x i * (avgOp u w)^[t] x i
  | 0, x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  | 1, x => by
    rw [Function.iterate_one]
    exact sum_mul_avgOp_self_nonneg hu0 h0 x
  | t + 2, x => by
    have h := iterate_form_nonneg hu0 h0 t (avgOp u w x)
    have e : (avgOp u w)^[t + 2] x = avgOp u w ((avgOp u w)^[t] (avgOp u w x)) :=
      Function.iterate_succ_apply' (avgOp u w) (t + 1) x
    rw [e, ← sum_avgOp_mul]
    exact h

/-- The form of `A^t` at the vector `A o + c o`. -/
theorem form_expand (u : ℝ) (w : Edge n → ℝ) (c : ℝ) (t : ℕ) (o : Fin n → ℝ) :
    ∑ i, (avgOp u w o i + c * o i) * (avgOp u w)^[t] (fun j => avgOp u w o j + c * o j) i =
      ∑ i, o i * (avgOp u w)^[t + 2] o i + 2 * c * ∑ i, o i * (avgOp u w)^[t + 1] o i +
        c ^ 2 * ∑ i, o i * (avgOp u w)^[t] o i := by
  obtain ⟨p, hp⟩ : ∃ p, p = (avgOp u w)^[t + 1] o := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (avgOp u w)^[t] o := ⟨_, rfl⟩
  have hp' : (avgOp u w)^[t] (avgOp u w o) = p := by rw [hp, Function.iterate_succ_apply]
  have e2 : (avgOp u w)^[t + 2] o = avgOp u w p := by
    rw [hp]
    exact Function.iterate_succ_apply' (avgOp u w) (t + 1) o
  have e1 : p = avgOp u w s := by rw [hp, hs, Function.iterate_succ_apply']
  have h1 : ∑ i, avgOp u w o i * p i = ∑ i, o i * avgOp u w p i := sum_avgOp_mul u w o p
  have h2 : ∑ i, avgOp u w o i * s i = ∑ i, o i * p i := by
    rw [e1]
    exact sum_avgOp_mul u w o s
  have h3 : ∑ i, (avgOp u w o i + c * o i) * (p i + c * s i) = ∑ i, avgOp u w o i * p i +
      c * ∑ i, avgOp u w o i * s i + c * ∑ i, o i * p i + c ^ 2 * ∑ i, o i * s i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [iterate_add_mul u w c t (avgOp u w o) o, hp', e2, ← hp, ← hs]
  refine h3.trans ?_
  rw [h1, h2]
  ring

/-! ## The masses -/

/-- The sum of all entries of `A^t`. -/
def siteMass (u : ℝ) (w : Edge n → ℝ) (t : ℕ) : ℝ := ∑ i, (avgOp u w)^[t] (fun _ => 1) i

theorem siteMass_zero (u : ℝ) (w : Edge n → ℝ) : siteMass u w 0 = n := by
  change ∑ _i : Fin n, (1 : ℝ) = n
  simp

/-- `⟨1, A 1⟩` does not depend on `w`. -/
theorem siteMass_one (u : ℝ) {w : Edge n → ℝ} (h1 : ∑ e, w e = 1) : siteMass u w 1 = (n : ℝ) - 2 + 4 * u := by
  have h2 : ∀ e : Edge n, ∑ i, w e * siteOp u e (fun _ => 1) i = w e * ((n : ℝ) - 2 + 4 * u) := fun e => by
    rw [← Finset.mul_sum, sum_siteOp_one]
  change ∑ i, ∑ e, w e * siteOp u e (fun _ => 1) i = _
  rw [Finset.sum_comm, Finset.sum_congr rfl fun e _ => h2 e, ← Finset.sum_mul, h1, one_mul]

/-- Second differences of the masses. -/
theorem siteMass_second_nonneg {u : ℝ} (hu0 : 0 ≤ u) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (r : ℝ) (t : ℕ) :
    0 ≤ siteMass u w (t + 2) + 2 * (-r) * siteMass u w (t + 1) + (-r) ^ 2 * siteMass u w t := by
  have hone : ∀ s : ℕ, ∑ i, (1 : ℝ) * (avgOp u w)^[s] (fun _ => 1) i = siteMass u w s := fun s =>
    Finset.sum_congr rfl fun i _ => one_mul _
  have h := iterate_form_nonneg hu0 h0 t fun j => avgOp u w (fun _ => 1) j + (-r) * (fun _ : Fin n => (1 : ℝ)) j
  have h2 : 0 ≤ ∑ i, (1 : ℝ) * (avgOp u w)^[t + 2] (fun _ => 1) i +
      2 * (-r) * ∑ i, (1 : ℝ) * (avgOp u w)^[t + 1] (fun _ => 1) i +
        (-r) ^ 2 * ∑ i, (1 : ℝ) * (avgOp u w)^[t] (fun _ => 1) i :=
    h.trans_eq (form_expand u w (-r) t fun _ => 1)
  rw [hone, hone, hone] at h2
  exact h2

/-- **The masses fall at most by the factor `r = ⟨1, A 1⟩/n` per step.** -/
theorem mul_siteMass_le {u : ℝ} (hu0 : 0 ≤ u) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r * siteMass u w 0 = siteMass u w 1) (t : ℕ) : r * siteMass u w t ≤ siteMass u w (t + 1) := by
  induction t with
  | zero => exact hr.le
  | succ t ih =>
    have h1 := siteMass_second_nonneg hu0 h0 r t
    have h2 := mul_le_mul_of_nonneg_left ih hr0
    change r * siteMass u w (t + 1) ≤ siteMass u w (t + 2)
    nlinarith only [h1, h2]

/-- **The bound for every `w`**: `n r^t ≤ ⟨1, A^t 1⟩` if `r n = n − 2 + 4u`. -/
theorem pow_mul_le_siteMass {u : ℝ} (hu0 : 0 ≤ u) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r * n = (n : ℝ) - 2 + 4 * u) (t : ℕ) : (n : ℝ) * r ^ t ≤ siteMass u w t := by
  have hr' : r * siteMass u w 0 = siteMass u w 1 := by rw [siteMass_zero, siteMass_one u h1, hr]
  induction t with
  | zero => exact le_of_eq (by rw [pow_zero, mul_one, siteMass_zero])
  | succ t ih =>
    calc (n : ℝ) * r ^ (t + 1) = r * ((n : ℝ) * r ^ t) := by ring
      _ ≤ r * siteMass u w t := mul_le_mul_of_nonneg_left ih hr0
      _ ≤ siteMass u w (t + 1) := mul_siteMass_le hu0 h0 hr0 hr' t

/-! ## Lists of pairs -/

/-- The product of the matrices `A_e` over a list. The last pair acts first. -/
def siteAct (u : ℝ) (l : List (Edge n)) (x : Fin n → ℝ) : Fin n → ℝ := l.foldr (siteOp u) x

theorem siteAct_cons (u : ℝ) (e : Edge n) (l : List (Edge n)) (x : Fin n → ℝ) :
    siteAct u (e :: l) x = siteOp u e (siteAct u l x) := rfl

theorem siteAct_append_singleton (u : ℝ) (l : List (Edge n)) (e : Edge n) (x : Fin n → ℝ) :
    siteAct u (l ++ [e]) x = siteAct u l (siteOp u e x) := by
  simp only [siteAct, List.foldr_append, List.foldr_cons, List.foldr_nil]

theorem sum_siteAct_mul (u : ℝ) (l : List (Edge n)) (x y : Fin n → ℝ) :
    ∑ i, siteAct u l x i * y i = ∑ i, x i * siteAct u l.reverse y i := by
  induction l generalizing x y with
  | nil => rfl
  | cons e l ih =>
    rw [siteAct_cons, ← sum_mul_siteOp, ih, List.reverse_cons, siteAct_append_singleton]

theorem sum_siteAct_reverse (u : ℝ) (l : List (Edge n)) :
    ∑ i, siteAct u l.reverse (fun _ => 1) i = ∑ i, siteAct u l (fun _ => 1) i := by
  have h : ∑ i, siteAct u l (fun _ => 1) i * 1 = ∑ i, 1 * siteAct u l.reverse (fun _ => 1) i :=
    sum_siteAct_mul u l (fun _ => 1) fun _ => 1
  simp only [mul_one, one_mul] at h
  exact h.symm

end StrongKDesign.RandomEdgeSharp

end
