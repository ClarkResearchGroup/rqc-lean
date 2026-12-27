import Designs.Weak.Relative.SecondMoments.Collision.Defs
import Designs.Weak.Relative.SecondMoments.SignChain.Labels

/-!
# Gates in the basis indexed by sets

A gate acts on the coefficients in `setBasis` with nonnegative weights (`act_sum_setBasis`), so it preserves the
coefficientwise order (`act_plus_le_of_coeff_le`). `transient_sum_le`: the values at `plus` of all basis functions of
transient sets are controlled by the deviation of the collision probability. `exists_coeff_blockProd`: the coefficients
of a product of coloured blocks that partition the sites.

The rule for one gate is `gateAvg_setBasis`: the function of a set that the gate separates is mapped to zero, and the
function of any other set `A` to itself plus `u` times the functions of the two sets obtained from `A` by changing the
membership of one end of the gate. The two expansions rest on `prod_expand`, which writes a product over the sites of
combinations of `x_i - 1/q` and `1 - x_i/q` in the basis.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

/-! ## The action of a schedule on densities -/

private theorem gateAvg_apply (q : ℝ) (e : Gate n) (f : Config n → ℝ) :
    gateAvg q e f = (gateKernel q e).mulVec f := by
  unfold gateAvg
  exact Matrix.mulVecLin_apply _ _

/-- Applying the gates of `S` to a density is multiplication by the kernel of the reversed schedule. -/
private theorem act_eq_mulVec (S : List (Gate n)) (f : Config n → ℝ) :
    act q S f = (schedKernel q S.reverse).mulVec f := by
  induction S generalizing f with
  | nil =>
    have h : schedKernel q ([] : List (Gate n)).reverse = 1 := by simp [schedKernel]
    have h2 : (schedKernel q ([] : List (Gate n)).reverse).mulVec f = f := by rw [h, Matrix.one_mulVec]
    exact h2.symm
  | cons e S ih =>
    have h : schedKernel q (e :: S).reverse = schedKernel q S.reverse * gateKernel q e := by
      simp [schedKernel, List.prod_append]
    have h1 : act q (e :: S) f = act q S (gateAvg q e f) := rfl
    rw [h1, ih, gateAvg_apply, Matrix.mulVec_mulVec, h]

/-- The kernel of a schedule in terms of `act`. -/
theorem act_pointDensity (hq : 1 < q) (S : List (Gate n)) (a b : Config n) :
    act q S (pointDensity q a) b = schedKernel q S a b / piWeight q b := by
  have ha : piWeight q a ≠ 0 := (piWeight_pos hq a).ne'
  have hb : piWeight q b ≠ 0 := (piWeight_pos hq b).ne'
  have h1 : (schedKernel q S.reverse).mulVec (pointDensity q a) b =
      schedKernel q S.reverse b a * (piWeight q a)⁻¹ := by
    simp only [Matrix.mulVec, dotProduct, pointDensity, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have h2 : piWeight q a * schedKernel q S a b = piWeight q b * schedKernel q S.reverse b a :=
    StrongDesign.sched_balance S a b
  rw [act_eq_mulVec, h1, eq_div_iff hb]
  calc schedKernel q S.reverse b a * (piWeight q a)⁻¹ * piWeight q b
      = piWeight q b * schedKernel q S.reverse b a * (piWeight q a)⁻¹ := by ring
    _ = piWeight q a * schedKernel q S a b * (piWeight q a)⁻¹ := by rw [h2]
    _ = schedKernel q S a b * (piWeight q a * (piWeight q a)⁻¹) := by ring
    _ = schedKernel q S a b := by rw [mul_inv_cancel₀ ha, mul_one]

theorem act_append (S T : List (Gate n)) (f : Config n → ℝ) : act q (S ++ T) f = act q T (act q S f) := by
  induction S generalizing f with
  | nil => rfl
  | cons e S ih => exact ih (gateAvg q e f)

theorem setAct_append (S T : List (Gate n)) (c : Finset (Fin n) → ℝ) :
    setAct q (S ++ T) c = setAct q T (setAct q S c) := by
  induction S generalizing c with
  | nil => rfl
  | cons e S ih => exact ih (setStep q e c)

/-- Split two sites out of a product over all sites. -/
private theorem prod_two (f : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    ∏ k, f k = f i * f j * ∏ k ∈ ((univ : Finset (Fin n)).erase i).erase j, f k := by
  have h1 := Finset.mul_prod_erase (univ : Finset (Fin n)) f (Finset.mem_univ i)
  have h2 := Finset.mul_prod_erase ((univ : Finset (Fin n)).erase i) f
    (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ j⟩)
  rw [← h1, ← h2]
  ring

private theorem parity_flip_eq (e : Gate n) (x : Config n) : parity (e.flip x) = parity x := by
  have h1 : parity (e.flip x) = spin (e.flip x e.fst) * spin (e.flip x e.snd) *
      ∏ k ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, spin (e.flip x k) :=
    prod_two (fun k => spin (e.flip x k)) e.ne
  have h2 : parity x = spin (x e.fst) * spin (x e.snd) *
      ∏ k ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, spin (x k) :=
    prod_two (fun k => spin (x k)) e.ne
  have h3 : ∏ k ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, spin (e.flip x k) =
      ∏ k ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, spin (x k) :=
    Finset.prod_congr rfl fun k hk => by rw [flip_rest e x _ hk]
  rw [h1, h2, h3, flip_fst, flip_snd, spin_not, spin_not, neg_mul_neg]

/-- The Haar density depends on the parity only. -/
private theorem haarDensity_eq (hq : 1 < q) (a b : Config n) :
    haarDensity q a b = if parity a = parity b then (sectorMass n q (parity b))⁻¹ else 0 := by
  have hb : piWeight q b ≠ 0 := (piWeight_pos hq b).ne'
  change sectorKernel q a b / piWeight q b = _
  unfold sectorKernel
  split_ifs with h
  · rw [sectorWeight_eq, div_div, mul_comm, ← div_div, div_self hb, one_div]
  · exact zero_div _

/-- A gate fixes the functions that do not change when both of its sites are flipped. -/
private theorem gateAvg_fixed (hq : 1 < q) (e : Gate n) (f : Config n → ℝ) (hf : ∀ x, f (e.flip x) = f x) :
    gateAvg q e f = f := by
  funext x
  have h : piWeight q x + piWeight q (e.flip x) ≠ 0 :=
    (add_pos (piWeight_pos hq x) (piWeight_pos hq (e.flip x))).ne'
  rw [gateAvg_apply, mulVec_gate, hf x, ← add_mul, div_eq_iff h, mul_comm]

/-- The Haar density is fixed by every schedule. -/
theorem act_haarDensity (hq : 1 < q) (S : List (Gate n)) (a : Config n) :
    act q S (haarDensity q a) = haarDensity q a := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    have h1 : gateAvg q e (haarDensity q a) = haarDensity q a :=
      gateAvg_fixed hq e _ fun x => by
        rw [haarDensity_eq hq a (e.flip x), haarDensity_eq hq a x, parity_flip_eq]
    have h2 : act q (e :: S) (haarDensity q a) = act q S (gateAvg q e (haarDensity q a)) := rfl
    rw [h2, h1, ih]

/-! ## Changing the membership of one site -/

/-- `A` with the membership of `i` changed. -/
private def toggle (i : Fin n) (A : Finset (Fin n)) : Finset (Fin n) := if i ∈ A then A.erase i else insert i A

private theorem mem_toggle_self (i : Fin n) (A : Finset (Fin n)) : i ∈ toggle i A ↔ i ∉ A := by
  unfold toggle
  by_cases h : i ∈ A
  · rw [ite_eq_left h]
    exact ⟨fun h' => absurd h' (Finset.notMem_erase i A), fun h' => absurd h h'⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => h, fun _ => Finset.mem_insert_self i A⟩

private theorem mem_toggle_of_ne {i k : Fin n} (h : k ≠ i) (A : Finset (Fin n)) : k ∈ toggle i A ↔ k ∈ A := by
  unfold toggle
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    exact ⟨fun h' => Finset.mem_of_mem_erase h', fun h' => Finset.mem_erase.2 ⟨h, h'⟩⟩
  · rw [ite_eq_right hi]
    exact ⟨fun h' => (Finset.mem_insert.1 h').resolve_left h, fun h' => Finset.mem_insert_of_mem h'⟩

private theorem toggle_toggle (i : Fin n) (A : Finset (Fin n)) : toggle i (toggle i A) = A := by
  ext k
  by_cases h : k = i
  · rw [h, mem_toggle_self, mem_toggle_self, not_not]
  · rw [mem_toggle_of_ne h, mem_toggle_of_ne h]

private theorem sum_toggle_mul (i : Fin n) (h k : Finset (Fin n) → ℝ) :
    ∑ A, h A * k (toggle i A) = ∑ A, h (toggle i A) * k A := by
  have h1 : ∑ A, h (toggle i (toggle i A)) * k (toggle i A) = ∑ A, h (toggle i A) * k A :=
    Equiv.sum_comp (Function.Involutive.toPerm (toggle i) (toggle_toggle i)) fun A => h (toggle i A) * k A
  rw [← h1]
  exact Finset.sum_congr rfl fun A _ => by rw [toggle_toggle]

/-! ## One gate on one basis function -/

/-- The factor of one site with value `s`: `s - Q` if the site is in the set, `1 - Q s` if it is not. -/
private def sideFactor (Q : ℝ) (p : Prop) [Decidable p] (s : ℝ) : ℝ := if p then s - Q else 1 - Q * s

private theorem sideFactor_pos {p : Prop} {_ : Decidable p} (h : p) (Q s : ℝ) : sideFactor Q p s = s - Q :=
  ite_eq_left h

private theorem sideFactor_neg {p : Prop} {_ : Decidable p} (h : ¬p) (Q s : ℝ) : sideFactor Q p s = 1 - Q * s :=
  ite_eq_right h

/-- The factors of `setBasis` at the sites outside the gate. -/
private def restProd (q : ℝ) (e : Gate n) (A : Finset (Fin n)) (x : Config n) : ℝ :=
  ∏ k ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, if k ∈ A then spin (x k) - q⁻¹ else 1 - q⁻¹ * spin (x k)

private theorem setBasis_split (q : ℝ) (e : Gate n) (A : Finset (Fin n)) (x : Config n) :
    setBasis q A x = sideFactor q⁻¹ (e.fst ∈ A) (spin (x e.fst)) * sideFactor q⁻¹ (e.snd ∈ A) (spin (x e.snd)) *
      restProd q e A x :=
  prod_two (fun k => if k ∈ A then spin (x k) - q⁻¹ else 1 - q⁻¹ * spin (x k)) e.ne

private theorem restProd_flip (q : ℝ) (e : Gate n) (A : Finset (Fin n)) (x : Config n) :
    restProd q e A (e.flip x) = restProd q e A x := by
  unfold restProd
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [flip_rest e x _ hk]

private theorem setBasis_split_flip (q : ℝ) (e : Gate n) (A : Finset (Fin n)) (x : Config n) :
    setBasis q A (e.flip x) = sideFactor q⁻¹ (e.fst ∈ A) (-spin (x e.fst)) *
      sideFactor q⁻¹ (e.snd ∈ A) (-spin (x e.snd)) * restProd q e A x := by
  rw [setBasis_split q e A (e.flip x), restProd_flip, flip_fst, flip_snd, spin_not, spin_not]

private theorem restProd_toggle_fst (q : ℝ) (e : Gate n) (A : Finset (Fin n)) (x : Config n) :
    restProd q e (toggle e.fst A) x = restProd q e A x := by
  unfold restProd
  refine Finset.prod_congr rfl fun k hk => ?_
  have h1 : k ≠ e.fst := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
  exact if_congr (mem_toggle_of_ne h1 A) rfl rfl

private theorem restProd_toggle_snd (q : ℝ) (e : Gate n) (A : Finset (Fin n)) (x : Config n) :
    restProd q e (toggle e.snd A) x = restProd q e A x := by
  unfold restProd
  refine Finset.prod_congr rfl fun k hk => ?_
  have h1 : k ≠ e.snd := (Finset.mem_erase.1 hk).1
  exact if_congr (mem_toggle_of_ne h1 A) rfl rfl

private theorem moveRate_mul (hq : 1 < q) : moveRate q * (1 + q⁻¹ ^ 2) = q⁻¹ := by
  have hq0 : q ≠ 0 := by linarith
  have h1 : q ^ 2 + 1 ≠ 0 := by positivity
  have h2 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
  unfold moveRate
  rw [div_mul_eq_mul_div, div_eq_iff h1]
  linear_combination (q⁻¹ - q) * h2

private theorem moveRate_nonneg (hq : 1 < q) : 0 ≤ moveRate q := by
  have hq0 : 0 < q := by linarith
  unfold moveRate
  positivity

private theorem siteW_eq (q : ℝ) (b : Bool) : siteW q b = (1 + q⁻¹ * spin b) / 2 := by
  unfold siteW
  ring

private theorem spin_sq (b : Bool) : spin b ^ 2 = 1 := by
  rcases spin_cases b with h | h <;> rw [h] <;> norm_num

/-- `E(x_i x_j) = x_i x_j + u (z_i x_j + x_i z_j)`, times the common denominator. -/
private theorem gate_alg_both {Q u a b : ℝ} (P Z : ℝ) (hu : u * (1 + Q ^ 2) = Q) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (1 + Q * a) / 2 * ((1 + Q * b) / 2) * P * ((a - Q) * (b - Q) * Z) +
        (1 + Q * -a) / 2 * ((1 + Q * -b) / 2) * P * ((-a - Q) * (-b - Q) * Z) =
      ((a - Q) * (b - Q) * Z + u * ((1 - Q * a) * (b - Q) * Z + (a - Q) * (1 - Q * b) * Z)) *
        ((1 + Q * a) / 2 * ((1 + Q * b) / 2) * P + (1 + Q * -a) / 2 * ((1 + Q * -b) / 2) * P) := by
  linear_combination (P * Q ^ 2 * Z * (-Q ^ 2 * b * u + 2 * Q * b ^ 2 * u + Q * b - b * u - 1) / 2) * ha +
    (-P * Q ^ 2 * Z * (Q ^ 2 * a * u - Q * a - 2 * Q * u + a * u + 1) / 2) * hb +
    (P * Z * (-Q ^ 2 * a - Q ^ 2 * b + 2 * Q * a * b + 2 * Q - a - b) / 2) * hu

/-- `E(z_i z_j) = z_i z_j + u (x_i z_j + z_i x_j)`, times the common denominator. -/
private theorem gate_alg_none {Q u a b : ℝ} (P Z : ℝ) (hu : u * (1 + Q ^ 2) = Q) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (1 + Q * a) / 2 * ((1 + Q * b) / 2) * P * ((1 - Q * a) * (1 - Q * b) * Z) +
        (1 + Q * -a) / 2 * ((1 + Q * -b) / 2) * P * ((1 - Q * -a) * (1 - Q * -b) * Z) =
      ((1 - Q * a) * (1 - Q * b) * Z + u * ((a - Q) * (1 - Q * b) * Z + (1 - Q * a) * (b - Q) * Z)) *
        ((1 + Q * a) / 2 * ((1 + Q * b) / 2) * P + (1 + Q * -a) / 2 * ((1 + Q * -b) / 2) * P) := by
  linear_combination (P * Q ^ 2 * Z * (-Q ^ 2 * b * u + 2 * Q * b ^ 2 * u + Q * b - b * u - 1) / 2) * ha +
    (-P * Q ^ 2 * Z * (Q ^ 2 * a * u - Q * a - 2 * Q * u + a * u + 1) / 2) * hb +
    (P * Z * (-Q ^ 2 * a - Q ^ 2 * b + 2 * Q * a * b + 2 * Q - a - b) / 2) * hu

/-- `E(x_i z_j) = 0`, times the common denominator. -/
private theorem gate_alg_fst {Q a b : ℝ} (P Z : ℝ) (ha : a ^ 2 = 1) :
    (1 + Q * a) / 2 * ((1 + Q * b) / 2) * P * ((a - Q) * (1 - Q * b) * Z) +
        (1 + Q * -a) / 2 * ((1 + Q * -b) / 2) * P * ((-a - Q) * (1 - Q * -b) * Z) = 0 := by
  linear_combination (-P * Q * Z * (Q * b - 1) * (Q * b + 1) / 2) * ha

/-- `E(z_i x_j) = 0`, times the common denominator. -/
private theorem gate_alg_snd {Q a b : ℝ} (P Z : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (1 + Q * a) / 2 * ((1 + Q * b) / 2) * P * ((1 - Q * a) * (b - Q) * Z) +
        (1 + Q * -a) / 2 * ((1 + Q * -b) / 2) * P * ((1 - Q * -a) * (-b - Q) * Z) = 0 := by
  linear_combination (-P * Q ^ 3 * Z * (b - 1) * (b + 1) / 2) * ha + (-P * Q * Z * (Q - 1) * (Q + 1) / 2) * hb

/-- One gate on one basis function. -/
private theorem gateAvg_setBasis (hq : 1 < q) (e : Gate n) (A : Finset (Fin n)) (x : Config n) :
    gateAvg q e (setBasis q A) x = if (e.fst ∈ A ↔ e.snd ∈ A) then
      setBasis q A x + moveRate q * (setBasis q (toggle e.fst A) x + setBasis q (toggle e.snd A) x) else 0 := by
  have hden : piWeight q x + piWeight q (e.flip x) ≠ 0 :=
    (add_pos (piWeight_pos hq x) (piWeight_pos hq (e.flip x))).ne'
  have hne : e.fst ≠ e.snd := e.ne
  have hu := moveRate_mul hq
  have ha := spin_sq (x e.fst)
  have hb := spin_sq (x e.snd)
  rw [gateAvg_apply, mulVec_gate, div_eq_iff hden, piWeight_split q e x, piWeight_split_flip q e x,
    setBasis_split_flip q e A x, setBasis_split q e A x, setBasis_split q e (toggle e.fst A) x,
    setBasis_split q e (toggle e.snd A) x, restProd_toggle_fst, restProd_toggle_snd]
  generalize (∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW q (x i)) = P
  generalize restProd q e A x = Z
  rw [siteW_eq q (x e.fst), siteW_eq q (x e.snd), siteW_eq q (!x e.fst), siteW_eq q (!x e.snd), spin_not, spin_not]
  by_cases hi : e.fst ∈ A
  · by_cases hj : e.snd ∈ A
    · have h1 : e.fst ∉ toggle e.fst A := fun h => (mem_toggle_self _ _).1 h hi
      have h2 : e.snd ∈ toggle e.fst A := (mem_toggle_of_ne hne.symm A).2 hj
      have h3 : e.fst ∈ toggle e.snd A := (mem_toggle_of_ne hne A).2 hi
      have h4 : e.snd ∉ toggle e.snd A := fun h => (mem_toggle_self _ _).1 h hj
      rw [ite_eq_left (iff_of_true hi hj)]
      simp only [sideFactor_pos hi, sideFactor_pos hj, sideFactor_neg h1, sideFactor_pos h2, sideFactor_pos h3,
        sideFactor_neg h4]
      linear_combination gate_alg_both P Z hu ha hb
    · have hn : ¬(e.fst ∈ A ↔ e.snd ∈ A) := fun h => hj (h.1 hi)
      rw [ite_eq_right hn]
      simp only [sideFactor_pos hi, sideFactor_neg hj]
      linear_combination gate_alg_fst (Q := q⁻¹) (b := spin (x e.snd)) P Z ha
  · by_cases hj : e.snd ∈ A
    · have hn : ¬(e.fst ∈ A ↔ e.snd ∈ A) := fun h => hi (h.2 hj)
      rw [ite_eq_right hn]
      simp only [sideFactor_neg hi, sideFactor_pos hj]
      linear_combination gate_alg_snd (Q := q⁻¹) P Z ha hb
    · have h1 : e.fst ∈ toggle e.fst A := (mem_toggle_self _ _).2 hi
      have h2 : e.snd ∉ toggle e.fst A := fun h => hj ((mem_toggle_of_ne hne.symm A).1 h)
      have h3 : e.fst ∉ toggle e.snd A := fun h => hi ((mem_toggle_of_ne hne A).1 h)
      have h4 : e.snd ∈ toggle e.snd A := (mem_toggle_self _ _).2 hj
      rw [ite_eq_left (iff_of_false hi hj)]
      simp only [sideFactor_neg hi, sideFactor_neg hj, sideFactor_pos h1, sideFactor_neg h2, sideFactor_neg h3,
        sideFactor_pos h4]
      linear_combination gate_alg_none P Z hu ha hb

/-! ## Schedules on coefficients -/

/-- A linear map applied to a combination of functions. -/
private theorem lin_apply_sum (T : (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ)) (c : Finset (Fin n) → ℝ)
    (f : Finset (Fin n) → Config n → ℝ) (x : Config n) :
    T (fun y => ∑ A, c A * f A y) x = ∑ A, c A * T (f A) x := by
  have h : (fun y => ∑ A, c A * f A y) = ∑ A, c A • f A := by
    funext y
    have h1 : (∑ A, c A • f A) y = ∑ A, (c A • f A) y := by rw [Finset.sum_apply]
    exact h1.symm
  have h2 : ∀ A, T (c A • f A) x = c A * T (f A) x := fun A => congrFun (map_smul T (c A) (f A)) x
  rw [h, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun A _ => h2 A

/-- `u c(A)` if the gate does not separate `A`, else `0`. -/
private def pairWeight (q : ℝ) (e : Gate n) (c : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  if (e.fst ∈ A ↔ e.snd ∈ A) then moveRate q * c A else 0

private theorem setStep_eq (q : ℝ) (e : Gate n) (c : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    (if (e.fst ∈ A ↔ e.snd ∈ A) then c A else 0) + pairWeight q e c (toggle e.fst A) +
      pairWeight q e c (toggle e.snd A) = setStep q e c A := by
  have hne : e.fst ≠ e.snd := e.ne
  have k1 : (e.fst ∈ toggle e.fst A ↔ e.snd ∈ toggle e.fst A) ↔ (e.fst ∉ A ↔ e.snd ∈ A) := by
    rw [mem_toggle_self, mem_toggle_of_ne hne.symm]
  have k2 : (e.fst ∈ toggle e.snd A ↔ e.snd ∈ toggle e.snd A) ↔ (e.fst ∈ A ↔ e.snd ∉ A) := by
    rw [mem_toggle_self, mem_toggle_of_ne hne]
  unfold pairWeight setStep
  by_cases h : (e.fst ∈ A ↔ e.snd ∈ A)
  · have n1 : ¬(e.fst ∈ toggle e.fst A ↔ e.snd ∈ toggle e.fst A) := by
      intro h'
      have h2 := k1.1 h'
      by_cases hi : e.fst ∈ A
      · exact h2.2 (h.1 hi) hi
      · exact hi (h.2 (h2.1 hi))
    have n2 : ¬(e.fst ∈ toggle e.snd A ↔ e.snd ∈ toggle e.snd A) := by
      intro h'
      have h2 := k2.1 h'
      by_cases hi : e.fst ∈ A
      · exact h2.1 hi (h.1 hi)
      · exact hi (h2.2 fun hj => hi (h.2 hj))
    rw [ite_eq_left h, ite_eq_right n1, ite_eq_right n2, ite_eq_left h, add_zero, add_zero]
  · by_cases hi : e.fst ∈ A
    · have hj : e.snd ∉ A := fun hj => h (iff_of_true hi hj)
      have p1 : (e.fst ∈ toggle e.fst A ↔ e.snd ∈ toggle e.fst A) := k1.2 (iff_of_false (fun h' => h' hi) hj)
      have p2 : (e.fst ∈ toggle e.snd A ↔ e.snd ∈ toggle e.snd A) := k2.2 (iff_of_true hi hj)
      have t1 : toggle e.fst A = (A.erase e.fst).erase e.snd := by
        have h3 : e.snd ∉ A.erase e.fst := fun h' => hj (Finset.mem_of_mem_erase h')
        unfold toggle
        rw [ite_eq_left hi, Finset.erase_eq_of_notMem h3]
      have t2 : toggle e.snd A = insert e.fst (insert e.snd A) := by
        have h3 : e.fst ∈ insert e.snd A := Finset.mem_insert_of_mem hi
        unfold toggle
        rw [ite_eq_right hj, Finset.insert_eq_of_mem h3]
      rw [ite_eq_right h, ite_eq_left p1, ite_eq_left p2, ite_eq_right h, t1, t2]
      ring
    · have hj : e.snd ∈ A := by
        by_contra hj
        exact h (iff_of_false hi hj)
      have p1 : (e.fst ∈ toggle e.fst A ↔ e.snd ∈ toggle e.fst A) := k1.2 (iff_of_true hi hj)
      have p2 : (e.fst ∈ toggle e.snd A ↔ e.snd ∈ toggle e.snd A) := k2.2 (iff_of_false hi fun h' => h' hj)
      have t1 : toggle e.fst A = insert e.fst (insert e.snd A) := by
        unfold toggle
        rw [ite_eq_right hi, Finset.insert_eq_of_mem hj]
      have t2 : toggle e.snd A = (A.erase e.fst).erase e.snd := by
        unfold toggle
        rw [ite_eq_left hj, Finset.erase_eq_of_notMem hi]
      rw [ite_eq_right h, ite_eq_left p1, ite_eq_left p2, ite_eq_right h, t1, t2]
      ring

/-- One gate on a combination of basis functions. -/
private theorem gateAvg_sum_setBasis (hq : 1 < q) (e : Gate n) (c : Finset (Fin n) → ℝ) :
    gateAvg q e (fun x => ∑ A, c A * setBasis q A x) = fun x => ∑ A, setStep q e c A * setBasis q A x := by
  funext x
  have h1 : ∑ A, pairWeight q e c A * setBasis q (toggle e.fst A) x =
      ∑ A, pairWeight q e c (toggle e.fst A) * setBasis q A x :=
    sum_toggle_mul e.fst (pairWeight q e c) fun A => setBasis q A x
  have h2 : ∑ A, pairWeight q e c A * setBasis q (toggle e.snd A) x =
      ∑ A, pairWeight q e c (toggle e.snd A) * setBasis q A x :=
    sum_toggle_mul e.snd (pairWeight q e c) fun A => setBasis q A x
  calc gateAvg q e (fun x => ∑ A, c A * setBasis q A x) x
      = ∑ A, c A * gateAvg q e (setBasis q A) x := lin_apply_sum (gateAvg q e) c (setBasis q) x
    _ = ∑ A, ((if (e.fst ∈ A ↔ e.snd ∈ A) then c A else 0) * setBasis q A x +
          pairWeight q e c A * setBasis q (toggle e.fst A) x +
          pairWeight q e c A * setBasis q (toggle e.snd A) x) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [gateAvg_setBasis hq]
        unfold pairWeight
        by_cases h : (e.fst ∈ A ↔ e.snd ∈ A)
        · simp only [ite_eq_left h]
          ring
        · simp only [ite_eq_right h]
          ring
    _ = ∑ A, (if (e.fst ∈ A ↔ e.snd ∈ A) then c A else 0) * setBasis q A x +
          ∑ A, pairWeight q e c (toggle e.fst A) * setBasis q A x +
          ∑ A, pairWeight q e c (toggle e.snd A) * setBasis q A x := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
    _ = ∑ A, setStep q e c A * setBasis q A x := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← add_mul, ← add_mul, setStep_eq]

theorem act_sum_setBasis (hq : 1 < q) (S : List (Gate n)) (c : Finset (Fin n) → ℝ) :
    act q S (fun x => ∑ A, c A * setBasis q A x) = fun x => ∑ A, setAct q S c A * setBasis q A x := by
  induction S generalizing c with
  | nil => rfl
  | cons e S ih =>
    have h1 : act q (e :: S) (fun x => ∑ A, c A * setBasis q A x) =
        act q S (gateAvg q e (fun x => ∑ A, c A * setBasis q A x)) := rfl
    rw [h1, gateAvg_sum_setBasis hq]
    exact ih (setStep q e c)

private theorem spin_plus (i : Fin n) : spin ((plus : Config n) i) = 1 := by
  simp [plus, spin]

private theorem inv_pos_of (hq : 1 < q) : 0 < q⁻¹ := inv_pos.2 (by linarith)

private theorem inv_lt_one_of (hq : 1 < q) : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq

theorem setBasis_plus_pos (hq : 1 < q) (A : Finset (Fin n)) : 0 < setBasis q A plus := by
  have h1 := inv_lt_one_of hq
  unfold setBasis
  refine Finset.prod_pos fun i _ => ?_
  rw [spin_plus]
  split_ifs
  · linarith
  · linarith

private theorem setStep_mono (hq : 1 < q) (e : Gate n) {c d : Finset (Fin n) → ℝ} (h : ∀ A, c A ≤ d A)
    (A : Finset (Fin n)) : setStep q e c A ≤ setStep q e d A := by
  unfold setStep
  split_ifs
  · exact h A
  · exact mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (moveRate_nonneg hq)

private theorem setAct_le (hq : 1 < q) (S : List (Gate n)) {c d : Finset (Fin n) → ℝ} (h : ∀ A, c A ≤ d A)
    (A : Finset (Fin n)) : setAct q S c A ≤ setAct q S d A := by
  induction S generalizing c d with
  | nil => exact h A
  | cons e S ih => exact ih (c := setStep q e c) (d := setStep q e d) (setStep_mono hq e h)

private theorem setAct_nonneg (hq : 1 < q) (S : List (Gate n)) {c : Finset (Fin n) → ℝ} (h : ∀ A, 0 ≤ c A)
    (A : Finset (Fin n)) : 0 ≤ setAct q S c A := by
  induction S generalizing c with
  | nil => exact h A
  | cons e S ih =>
    refine ih (c := setStep q e c) fun B => ?_
    unfold setStep
    split_ifs
    · exact h B
    · exact mul_nonneg (moveRate_nonneg hq) (add_nonneg (h _) (h _))

theorem setAct_mono (hq : 1 < q) (S : List (Gate n)) : Monotone (setAct (n := n) q S) :=
  fun _ _ h A => setAct_le hq S (fun B => h B) A

/-- Coefficientwise domination implies domination at `plus` after every schedule. -/
theorem act_plus_le_of_coeff_le (hq : 1 < q) (S : List (Gate n)) {c d : Finset (Fin n) → ℝ} (h : ∀ A, c A ≤ d A) :
    act q S (fun x => ∑ A, c A * setBasis q A x) plus ≤ act q S (fun x => ∑ A, d A * setBasis q A x) plus := by
  rw [act_sum_setBasis hq, act_sum_setBasis hq]
  exact Finset.sum_le_sum fun A _ =>
    mul_le_mul_of_nonneg_right (setAct_le hq S h A) (setBasis_plus_pos hq A).le

/-- A schedule keeps the basis functions nonnegative at `plus`. -/
theorem act_setBasis_plus_nonneg (hq : 1 < q) (S : List (Gate n)) (A : Finset (Fin n)) :
    0 ≤ act q S (setBasis q A) plus := by
  have e : setBasis q A = fun x => ∑ B, (if B = A then (1 : ℝ) else 0) * setBasis q B x := by
    funext x
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h0 : ∀ B : Finset (Fin n), 0 ≤ (if B = A then (1 : ℝ) else 0) := by
    intro B
    split_ifs <;> norm_num
  have h1 : act q S (setBasis q A) plus =
      ∑ B, setAct q S (fun B => if B = A then (1 : ℝ) else 0) B * setBasis q B plus := by
    rw [e]
    exact congrFun (act_sum_setBasis hq S fun B => if B = A then (1 : ℝ) else 0) plus
  rw [h1]
  exact Finset.sum_nonneg fun B _ => mul_nonneg (setAct_nonneg hq S h0 B) (setBasis_plus_pos hq B).le

/-! ## Expansion of products in the basis -/

/-- `κ = 1/(1 - q^{-2})`. -/
private def kappa (q : ℝ) : ℝ := (1 - q⁻¹ ^ 2)⁻¹

private theorem kappa_den_pos (hq : 1 < q) : 0 < 1 - q⁻¹ ^ 2 :=
  sub_pos.2 (pow_lt_one₀ (inv_pos_of hq).le (inv_lt_one_of hq) two_ne_zero)

private theorem kappa_mul (hq : 1 < q) : kappa q * (1 - q⁻¹ ^ 2) = 1 := inv_mul_cancel₀ (kappa_den_pos hq).ne'

private theorem kappa_nonneg (hq : 1 < q) : 0 ≤ kappa q := (inv_pos.2 (kappa_den_pos hq)).le

private theorem prod_mem_ite (A : Finset (Fin n)) (f g : Fin n → ℝ) :
    ∏ i, (if i ∈ A then f i else g i) = (∏ i ∈ A, f i) * ∏ i ∈ univ \ A, g i := by
  rw [Finset.prod_ite]
  exact congrArg₂ (· * ·) (Finset.prod_congr (by ext i; simp) fun _ _ => rfl)
    (Finset.prod_congr (by ext i; simp) fun _ _ => rfl)

/-- A product over the sites of combinations of `x_i - 1/q` and `1 - x_i/q`. -/
private theorem prod_expand (q : ℝ) (α β : Fin n → ℝ) (x : Config n) :
    ∏ i, (α i * (spin (x i) - q⁻¹) + β i * (1 - q⁻¹ * spin (x i))) =
      ∑ A : Finset (Fin n), (∏ i, if i ∈ A then α i else β i) * setBasis q A x := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  have h1 : setBasis q A x = (∏ i ∈ A, (spin (x i) - q⁻¹)) * ∏ i ∈ univ \ A, (1 - q⁻¹ * spin (x i)) :=
    prod_mem_ite A (fun i => spin (x i) - q⁻¹) fun i => 1 - q⁻¹ * spin (x i)
  rw [h1, prod_mem_ite A α β, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

private theorem card_compl_add (A : Finset (Fin n)) : (univ \ A).card + A.card = n := by
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]

/-- The density of the point mass at `plus`: all coefficients are `κⁿ`. -/
private theorem pointDensity_plus (hq : 1 < q) (x : Config n) :
    pointDensity q plus x = ∑ A : Finset (Fin n), kappa q ^ n * setBasis q A x := by
  have h1 : ∏ i, (kappa q * (spin (x i) - q⁻¹) + kappa q * (1 - q⁻¹ * spin (x i))) =
      ∑ A : Finset (Fin n), (∏ i, if i ∈ A then kappa q else kappa q) * setBasis q A x :=
    prod_expand q (fun _ => kappa q) (fun _ => kappa q) x
  have h2 : ∀ A : Finset (Fin n), (∏ i, if i ∈ A then kappa q else kappa q) = kappa q ^ n := by
    intro A
    simp only [ite_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : ∑ A : Finset (Fin n), kappa q ^ n * setBasis q A x =
      ∑ A : Finset (Fin n), (∏ i, if i ∈ A then kappa q else kappa q) * setBasis q A x :=
    Finset.sum_congr rfl fun A _ => by rw [h2 A]
  rw [h3, ← h1]
  by_cases hx : x = plus
  · have h4 : pointDensity q plus x = (piWeight q (plus : Config n))⁻¹ := ite_eq_left hx
    rw [h4, hx]
    unfold piWeight
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [spin_plus]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination kappa_mul hq
  · have h4 : pointDensity q plus x = 0 := ite_eq_right hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h5 : x i = false := Bool.eq_false_iff.2 hi
    have h6 : spin (x i) = -1 := by simp [spin, h5]
    rw [h4]
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [h6]
    ring

private theorem haarDensity_plus_eq (hq : 1 < q) (x : Config n) :
    haarDensity q plus x = (1 + parity x) / (1 + q⁻¹ ^ n) := by
  have hp : parity (plus : Config n) = 1 := Finset.prod_eq_one fun i _ => spin_plus i
  have hx : parity x = 1 ∨ parity x = -1 := charF_cases univ x
  rw [haarDensity_eq hq, hp]
  rcases hx with h | h
  · rw [h, ite_eq_left rfl, sectorMass_eq hq (Or.inl rfl), inv_div, one_mul, one_add_one_eq_two]
  · have h1 : ¬((1 : ℝ) = -1) := by norm_num
    rw [h, ite_eq_right h1, add_neg_cancel, zero_div]

/-- The density of the Haar distribution started at `plus`. -/
private theorem haarDensity_plus (hq : 1 < q) (x : Config n) :
    haarDensity q plus x = ∑ A : Finset (Fin n),
      kappa q ^ n * ((q⁻¹ ^ A.card + q⁻¹ ^ (univ \ A).card) / (1 + q⁻¹ ^ n)) * setBasis q A x := by
  have hκ := kappa_mul hq
  have hpow : ∀ A : Finset (Fin n), kappa q ^ n = kappa q ^ (univ \ A).card * kappa q ^ A.card := by
    intro A
    rw [← pow_add, card_compl_add]
  have c1 : ∀ A : Finset (Fin n), (∏ i, if i ∈ A then kappa q * q⁻¹ else kappa q) =
      kappa q ^ n * q⁻¹ ^ A.card := by
    intro A
    have h : (∏ i, if i ∈ A then kappa q * q⁻¹ else kappa q) =
        (∏ _i ∈ A, kappa q * q⁻¹) * ∏ _i ∈ univ \ A, kappa q :=
      prod_mem_ite A (fun _ => kappa q * q⁻¹) fun _ => kappa q
    rw [h, Finset.prod_const, Finset.prod_const, mul_pow, hpow A]
    ring
  have c2 : ∀ A : Finset (Fin n), (∏ i, if i ∈ A then kappa q else kappa q * q⁻¹) =
      kappa q ^ n * q⁻¹ ^ (univ \ A).card := by
    intro A
    have h : (∏ i, if i ∈ A then kappa q else kappa q * q⁻¹) =
        (∏ _i ∈ A, kappa q) * ∏ _i ∈ univ \ A, kappa q * q⁻¹ :=
      prod_mem_ite A (fun _ => kappa q) fun _ => kappa q * q⁻¹
    rw [h, Finset.prod_const, Finset.prod_const, mul_pow, hpow A]
    ring
  have s1 : ∑ A : Finset (Fin n), kappa q ^ n * q⁻¹ ^ A.card * setBasis q A x = 1 := by
    have h : ∏ i, (kappa q * q⁻¹ * (spin (x i) - q⁻¹) + kappa q * (1 - q⁻¹ * spin (x i))) =
        ∑ A : Finset (Fin n), (∏ i, if i ∈ A then kappa q * q⁻¹ else kappa q) * setBasis q A x :=
      prod_expand q (fun _ => kappa q * q⁻¹) (fun _ => kappa q) x
    have h' : ∏ i, (kappa q * q⁻¹ * (spin (x i) - q⁻¹) + kappa q * (1 - q⁻¹ * spin (x i))) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      linear_combination hκ
    have h4 : ∑ A : Finset (Fin n), kappa q ^ n * q⁻¹ ^ A.card * setBasis q A x =
        ∑ A : Finset (Fin n), (∏ i, if i ∈ A then kappa q * q⁻¹ else kappa q) * setBasis q A x :=
      Finset.sum_congr rfl fun A _ => by rw [c1 A]
    exact h4.trans (h.symm.trans h')
  have s2 : ∑ A : Finset (Fin n), kappa q ^ n * q⁻¹ ^ (univ \ A).card * setBasis q A x = parity x := by
    have h : ∏ i, (kappa q * (spin (x i) - q⁻¹) + kappa q * q⁻¹ * (1 - q⁻¹ * spin (x i))) =
        ∑ A : Finset (Fin n), (∏ i, if i ∈ A then kappa q else kappa q * q⁻¹) * setBasis q A x :=
      prod_expand q (fun _ => kappa q) (fun _ => kappa q * q⁻¹) x
    have h' : ∏ i, (kappa q * (spin (x i) - q⁻¹) + kappa q * q⁻¹ * (1 - q⁻¹ * spin (x i))) = parity x := by
      unfold parity
      refine Finset.prod_congr rfl fun i _ => ?_
      linear_combination spin (x i) * hκ
    have h4 : ∑ A : Finset (Fin n), kappa q ^ n * q⁻¹ ^ (univ \ A).card * setBasis q A x =
        ∑ A : Finset (Fin n), (∏ i, if i ∈ A then kappa q else kappa q * q⁻¹) * setBasis q A x :=
      Finset.sum_congr rfl fun A _ => by rw [c2 A]
    exact h4.trans (h.symm.trans h')
  rw [haarDensity_plus_eq hq]
  calc (1 + parity x) / (1 + q⁻¹ ^ n)
      = (∑ A : Finset (Fin n), kappa q ^ n * q⁻¹ ^ A.card * setBasis q A x +
          ∑ A : Finset (Fin n), kappa q ^ n * q⁻¹ ^ (univ \ A).card * setBasis q A x) / (1 + q⁻¹ ^ n) := by
        rw [s1, s2]
    _ = ∑ A : Finset (Fin n),
          kappa q ^ n * ((q⁻¹ ^ A.card + q⁻¹ ^ (univ \ A).card) / (1 + q⁻¹ ^ n)) * setBasis q A x := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun A _ => ?_
        generalize 1 + q⁻¹ ^ n = D
        ring

/-! ## The sum over transient sets -/

private theorem weight_eq {Q : ℝ} (hQ : 0 < Q) {a b m : ℕ} (h : b + a = m) :
    1 - (Q ^ a + Q ^ b) / (1 + Q ^ m) = (1 - Q ^ a) * (1 - Q ^ b) / (1 + Q ^ m) := by
  have hD : 1 + Q ^ m ≠ 0 := (add_pos one_pos (pow_pos hQ m)).ne'
  have h1 : (Q ^ a + Q ^ b) / (1 + Q ^ m) * (1 + Q ^ m) = Q ^ a + Q ^ b := div_mul_cancel₀ _ hD
  have h2 : Q ^ m = Q ^ b * Q ^ a := by rw [← h, pow_add]
  rw [eq_div_iff hD]
  linear_combination h2 - h1

private theorem weight_lower {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : b + a = m) : (1 - Q) * (1 - Q ^ (m - 1)) ≤ (1 - Q ^ a) * (1 - Q ^ b) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  have hm : m - 1 = j + k + 1 := by omega
  have hj : 0 ≤ 1 - Q ^ j := sub_nonneg.2 (pow_le_one₀ h0 h1)
  have hk : 0 ≤ 1 - Q ^ k := sub_nonneg.2 (pow_le_one₀ h0 h1)
  have h3 : 0 ≤ Q * (1 - Q ^ j) * (1 - Q ^ k) := mul_nonneg (mul_nonneg h0 hj) hk
  have h4 : (1 - Q ^ (j + 1)) * (1 - Q ^ (k + 1)) - (1 - Q) * (1 - Q ^ (j + k + 1)) =
      Q * (1 - Q ^ j) * (1 - Q ^ k) := by ring
  rw [hm]
  linarith

private theorem relDev_mul (hq : 1 < q) (S : List (Gate n)) :
    relDev q S (plus : Config n) plus * haarDensity q (plus : Config n) plus =
      act q S (pointDensity q (plus : Config n)) plus - haarDensity q (plus : Config n) plus := by
  have hs : haarDensity q (plus : Config n) plus = sectorWeight q (plus : Config n) / piWeight q (plus : Config n) := by
    change sectorKernel q (plus : Config n) plus / piWeight q (plus : Config n) = _
    unfold sectorKernel
    rw [ite_eq_left rfl]
  have h1 : sectorWeight q (plus : Config n) ≠ 0 := (sectorWeight_pos hq _).ne'
  have h2 : piWeight q (plus : Config n) ≠ 0 := (piWeight_pos hq _).ne'
  have h3 : schedKernel q S (plus : Config n) plus / sectorWeight q (plus : Config n) *
      (sectorWeight q (plus : Config n) / piWeight q (plus : Config n)) =
      schedKernel q S (plus : Config n) plus / piWeight q (plus : Config n) := by
    first
    | exact div_mul_div_cancel₀ h1
    | field_simp
  rw [act_pointDensity hq, hs]
  unfold relDev
  rw [sub_mul, one_mul, h3]

/-- Section 2.3 of `r2_conjI_prove.md`. -/
theorem transient_sum_le (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Gate n)) :
    (1 - q⁻¹ ^ 2)⁻¹ ^ n * ∑ A with Transient A, act q S (setBasis q A) plus ≤
      2 * relDev q S (plus : Config n) plus / ((1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1))) := by
  have hq1 : 1 < q := by linarith
  have hQ0 := inv_pos_of hq1
  have hQ1 := inv_lt_one_of hq1
  have hD : 0 < 1 + q⁻¹ ^ n := add_pos one_pos (pow_pos hQ0 n)
  have hκ : 0 ≤ kappa q ^ n := pow_nonneg (kappa_nonneg hq1) n
  have hpos : ∀ A, 0 ≤ act q S (setBasis q A) plus := act_setBasis_plus_nonneg hq1 S
  have hδ : 0 < (1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1)) :=
    mul_pos (sub_pos.2 hQ1) (sub_pos.2 (pow_lt_one₀ hQ0.le hQ1 (by omega)))
  have e1 : act q S (pointDensity q (plus : Config n)) plus =
      ∑ A : Finset (Fin n), kappa q ^ n * act q S (setBasis q A) plus := by
    have h : pointDensity q (plus : Config n) = fun x => ∑ A : Finset (Fin n), kappa q ^ n * setBasis q A x :=
      funext (pointDensity_plus hq1)
    rw [h]
    exact lin_apply_sum (act q S) (fun _ => kappa q ^ n) (setBasis q) plus
  have e2 : haarDensity q (plus : Config n) plus = ∑ A : Finset (Fin n),
      kappa q ^ n * ((q⁻¹ ^ A.card + q⁻¹ ^ (univ \ A).card) / (1 + q⁻¹ ^ n)) * act q S (setBasis q A) plus := by
    have h : haarDensity q (plus : Config n) = fun x => ∑ A : Finset (Fin n),
        kappa q ^ n * ((q⁻¹ ^ A.card + q⁻¹ ^ (univ \ A).card) / (1 + q⁻¹ ^ n)) * setBasis q A x :=
      funext (haarDensity_plus hq1)
    have h' : act q S (haarDensity q (plus : Config n)) plus = haarDensity q (plus : Config n) plus :=
      congrFun (act_haarDensity hq1 S plus) plus
    rw [← h', h]
    exact lin_apply_sum (act q S)
      (fun A => kappa q ^ n * ((q⁻¹ ^ A.card + q⁻¹ ^ (univ \ A).card) / (1 + q⁻¹ ^ n))) (setBasis q) plus
  have e3 : relDev q S (plus : Config n) plus * haarDensity q (plus : Config n) plus = ∑ A : Finset (Fin n),
      kappa q ^ n * ((1 - q⁻¹ ^ A.card) * (1 - q⁻¹ ^ (univ \ A).card) / (1 + q⁻¹ ^ n)) *
        act q S (setBasis q A) plus := by
    rw [relDev_mul hq1, e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← weight_eq hQ0 (card_compl_add A)]
    ring
  have e4 : haarDensity q (plus : Config n) plus = 2 / (1 + q⁻¹ ^ n) := by
    have hp : parity (plus : Config n) = 1 := Finset.prod_eq_one fun i _ => spin_plus i
    rw [haarDensity_plus_eq hq1, hp, one_add_one_eq_two]
  have e5 : ∑ A : Finset (Fin n) with Transient A,
      kappa q ^ n * ((1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1)) / (1 + q⁻¹ ^ n)) * act q S (setBasis q A) plus ≤
      ∑ A : Finset (Fin n), kappa q ^ n * ((1 - q⁻¹ ^ A.card) * (1 - q⁻¹ ^ (univ \ A).card) / (1 + q⁻¹ ^ n)) *
        act q S (setBasis q A) plus := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun A _ => ?_
    by_cases hA : Transient A
    · rw [ite_eq_left hA]
      have ha : 0 < A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA.1)
      have hb : 0 < (univ \ A).card :=
        Finset.card_pos.2 (Finset.sdiff_nonempty.2 fun h => hA.2 (Finset.univ_subset_iff.1 h))
      have hw := weight_lower hQ0.le hQ1.le ha hb (card_compl_add A)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw hD.le) hκ) (hpos A)
    · rw [ite_eq_right hA]
      have h1 : 0 ≤ 1 - q⁻¹ ^ A.card := sub_nonneg.2 (pow_le_one₀ hQ0.le hQ1.le)
      have h2 : 0 ≤ 1 - q⁻¹ ^ (univ \ A).card := sub_nonneg.2 (pow_le_one₀ hQ0.le hQ1.le)
      exact mul_nonneg (mul_nonneg hκ (div_nonneg (mul_nonneg h1 h2) hD.le)) (hpos A)
  have e6 : ∑ A : Finset (Fin n) with Transient A,
      kappa q ^ n * ((1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1)) / (1 + q⁻¹ ^ n)) * act q S (setBasis q A) plus =
      kappa q ^ n * (∑ A : Finset (Fin n) with Transient A, act q S (setBasis q A) plus) *
        ((1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1))) / (1 + q⁻¹ ^ n) := by
    rw [← Finset.mul_sum]
    ring
  have e7 : relDev q S (plus : Config n) plus * (2 / (1 + q⁻¹ ^ n)) =
      2 * relDev q S (plus : Config n) plus / (1 + q⁻¹ ^ n) := by ring
  rw [e4, e7] at e3
  rw [e6, ← e3] at e5
  change kappa q ^ n * _ ≤ _
  rw [le_div_iff₀ hδ]
  exact (div_le_div_iff_of_pos_right hD).1 e5

/-! ## Coefficients of products of coloured blocks -/

/-- `∏_{i ∈ V} κ (α_i (x_i - 1/q) + β_i (1 - x_i/q))`. -/
private def mixProd (q : ℝ) (x : Config n) (V : Finset (Fin n)) (α β : Fin n → ℝ) : ℝ :=
  ∏ i ∈ V, kappa q * (α i * (spin (x i) - q⁻¹) + β i * (1 - q⁻¹ * spin (x i)))

/-- The coefficient of the set `B` in `mixProd`, without the powers of `κ`. -/
private def mixCoeff (V : Finset (Fin n)) (α β : Fin n → ℝ) (B : Finset (Fin n)) : ℝ :=
  ∏ i ∈ V, if i ∈ B then α i else β i

/-- Weight of a site inside the set in a block of colour `c`. -/
private def inW (Q : ℝ) (c : Bool) : ℝ := if c = true then 1 else Q

/-- Weight of a site outside the set in a block of colour `c`. -/
private def outW (Q : ℝ) (c : Bool) : ℝ := if c = true then Q else 1

/-- The coefficient of one coloured block, without the powers of `κ`. -/
private def blockCoeff (q : ℝ) (p : Bool × Finset (Fin n)) (B : Finset (Fin n)) : ℝ :=
  q⁻¹ ^ (p.2.filter fun i => ¬(i ∈ B ↔ p.1 = true)).card -
    q⁻¹ ^ p.2.card * q⁻¹ ^ (p.2.filter fun i => (i ∈ B ↔ p.1 = true)).card

private def listCoeff (q : ℝ) (L : List (Bool × Finset (Fin n))) (B : Finset (Fin n)) : ℝ :=
  (L.map fun p => blockCoeff q p B).prod

private theorem listCoeff_cons (q : ℝ) (p : Bool × Finset (Fin n)) (L : List (Bool × Finset (Fin n)))
    (B : Finset (Fin n)) : listCoeff q (p :: L) B = blockCoeff q p B * listCoeff q L B := by
  simp only [listCoeff, List.map_cons, List.prod_cons]

private theorem blockProd_cons (q : ℝ) (p : Bool × Finset (Fin n)) (L : List (Bool × Finset (Fin n)))
    (x : Config n) : blockProd q (p :: L) x = factor q p.1 p.2 x * blockProd q L x := by
  simp only [blockProd, List.map_cons, List.prod_cons]

private theorem blockCoeff_nonneg {q : ℝ} (hq : 1 < q) (p : Bool × Finset (Fin n)) (B : Finset (Fin n)) :
    0 ≤ blockCoeff q p B := by
  have h0 := (inv_pos_of hq).le
  have h1 := (inv_lt_one_of hq).le
  unfold blockCoeff
  exact sub_nonneg.2 ((mul_le_of_le_one_right (pow_nonneg h0 _) (pow_le_one₀ h0 h1)).trans
    (pow_le_pow_of_le_one h0 h1 (Finset.card_filter_le _ _)))

private theorem blockCoeff_le {q : ℝ} (hq : 1 < q) (p : Bool × Finset (Fin n)) (B : Finset (Fin n)) :
    blockCoeff q p B ≤ q⁻¹ ^ (p.2.filter fun i => ¬(i ∈ B ↔ p.1 = true)).card := by
  have h0 := (inv_pos_of hq).le
  unfold blockCoeff
  exact sub_le_self _ (mul_nonneg (pow_nonneg h0 _) (pow_nonneg h0 _))

private theorem blockCoeff_eq_zero (q : ℝ) (p : Bool × Finset (Fin n)) (B : Finset (Fin n))
    (h : ∀ i ∈ p.2, ¬(i ∈ B ↔ p.1 = true)) : blockCoeff q p B = 0 := by
  have h1 : (p.2.filter fun i => ¬(i ∈ B ↔ p.1 = true)) = p.2 := Finset.filter_true_of_mem h
  have h2 : (p.2.filter fun i => (i ∈ B ↔ p.1 = true)) = ∅ := Finset.filter_eq_empty_iff.2 fun i hi => h i hi
  unfold blockCoeff
  rw [h1, h2, Finset.card_empty, pow_zero, mul_one, sub_self]

private theorem listCoeff_nonneg {q : ℝ} (hq : 1 < q) (L : List (Bool × Finset (Fin n))) (B : Finset (Fin n)) :
    0 ≤ listCoeff q L B := by
  induction L with
  | nil => simp [listCoeff]
  | cons p L ih =>
    rw [listCoeff_cons]
    exact mul_nonneg (blockCoeff_nonneg hq p B) ih

private theorem listCoeff_le {q : ℝ} (hq : 1 < q) (L : List (Bool × Finset (Fin n))) (B : Finset (Fin n)) :
    listCoeff q L B ≤ q⁻¹ ^ (L.map fun p => (p.2.filter fun i => ¬(i ∈ B ↔ p.1 = true)).card).sum := by
  induction L with
  | nil => simp [listCoeff]
  | cons p L ih =>
    rw [listCoeff_cons, List.map_cons, List.sum_cons, pow_add]
    exact mul_le_mul (blockCoeff_le hq p B) ih (listCoeff_nonneg hq L B) (pow_nonneg (inv_pos_of hq).le _)

private theorem listCoeff_eq_zero (q : ℝ) (L : List (Bool × Finset (Fin n))) (B : Finset (Fin n))
    {p : Bool × Finset (Fin n)} (hp : p ∈ L) (h : ∀ i ∈ p.2, ¬(i ∈ B ↔ p.1 = true)) : listCoeff q L B = 0 := by
  induction L with
  | nil => exact absurd hp List.not_mem_nil
  | cons p' L ih =>
    rw [listCoeff_cons]
    rcases List.mem_cons.1 hp with h' | h'
    · rw [← h', blockCoeff_eq_zero q p B h, zero_mul]
    · rw [ih h', mul_zero]

/-- A coloured factor is a difference of two products over the sites of the block. -/
private theorem factor_eq (hq : 1 < q) (c : Bool) (R : Finset (Fin n)) (x : Config n) :
    factor q c R x = mixProd q x R (fun _ => inW q⁻¹ c) (fun _ => outW q⁻¹ c) -
      q⁻¹ ^ R.card * mixProd q x R (fun _ => outW q⁻¹ c) (fun _ => inW q⁻¹ c) := by
  have hκ := kappa_mul hq
  have hs : mixProd q x R (fun _ => 1) (fun _ => q⁻¹) = charF R x := by
    unfold mixProd charF
    refine Finset.prod_congr rfl fun i _ => ?_
    change kappa q * (1 * (spin (x i) - q⁻¹) + q⁻¹ * (1 - q⁻¹ * spin (x i))) = spin (x i)
    linear_combination spin (x i) * hκ
  have h1 : mixProd q x R (fun _ => q⁻¹) (fun _ => 1) = 1 := by
    unfold mixProd
    refine Finset.prod_eq_one fun i _ => ?_
    change kappa q * (q⁻¹ * (spin (x i) - q⁻¹) + 1 * (1 - q⁻¹ * spin (x i))) = 1
    linear_combination hκ
  cases c
  · have e1 : inW q⁻¹ false = q⁻¹ := by simp [inW]
    have e2 : outW q⁻¹ false = 1 := by simp [outW]
    have e3 : factor q false R x = 1 - q⁻¹ ^ R.card * charF R x := by
      first
      | rfl
      | simp [factor, zFactor]
    rw [e1, e2, h1, hs, e3]
  · have e1 : inW q⁻¹ true = 1 := by simp [inW]
    have e2 : outW q⁻¹ true = q⁻¹ := by simp [outW]
    have e3 : factor q true R x = charF R x - q⁻¹ ^ R.card := by
      first
      | rfl
      | simp [factor, xFactor]
    rw [e1, e2, h1, hs, e3, mul_one]

private theorem prod_ite_pow (R : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] (Q : ℝ) :
    ∏ i ∈ R, (if P i then Q else 1) = Q ^ (R.filter P).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private theorem mixCoeff_in (Q : ℝ) (c : Bool) (R B : Finset (Fin n)) :
    mixCoeff R (fun _ => inW Q c) (fun _ => outW Q c) B = Q ^ (R.filter fun i => ¬(i ∈ B ↔ c = true)).card := by
  have h : ∀ i, (if i ∈ B then inW Q c else outW Q c) = if ¬(i ∈ B ↔ c = true) then Q else 1 := by
    intro i
    by_cases hi : i ∈ B <;> cases c <;> simp [inW, outW, hi]
  exact (Finset.prod_congr rfl fun i _ => h i).trans (prod_ite_pow R (fun i => ¬(i ∈ B ↔ c = true)) Q)

private theorem mixCoeff_out (Q : ℝ) (c : Bool) (R B : Finset (Fin n)) :
    mixCoeff R (fun _ => outW Q c) (fun _ => inW Q c) B = Q ^ (R.filter fun i => (i ∈ B ↔ c = true)).card := by
  have h : ∀ i, (if i ∈ B then outW Q c else inW Q c) = if (i ∈ B ↔ c = true) then Q else 1 := by
    intro i
    by_cases hi : i ∈ B <;> cases c <;> simp [inW, outW, hi]
  exact (Finset.prod_congr rfl fun i _ => h i).trans (prod_ite_pow R (fun i => (i ∈ B ↔ c = true)) Q)

/-- A product over a disjoint union whose weights are constant on the first part. -/
private theorem prod_union_ite {R V : Finset (Fin n)} (hd : Disjoint R V) (F : Fin n → ℝ → ℝ → ℝ) (a b : ℝ)
    (α β : Fin n → ℝ) :
    ∏ i ∈ R ∪ V, F i (if i ∈ R then a else α i) (if i ∈ R then b else β i) =
      (∏ i ∈ R, F i a b) * ∏ i ∈ V, F i (α i) (β i) := by
  have h1 : ∏ i ∈ R, F i (if i ∈ R then a else α i) (if i ∈ R then b else β i) = ∏ i ∈ R, F i a b := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [ite_eq_left hi]
  have h2 : ∏ i ∈ V, F i (if i ∈ R then a else α i) (if i ∈ R then b else β i) = ∏ i ∈ V, F i (α i) (β i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have h : i ∉ R := fun h' => Finset.disjoint_left.1 hd h' hi
    simp only [ite_eq_right h]
  rw [Finset.prod_union hd, h1, h2]

/-- Expansion of a product of coloured blocks times free factors on the remaining sites `V`. -/
private theorem blockProd_mul_mixProd (hq : 1 < q) (x : Config n) (L : List (Bool × Finset (Fin n))) :
    (L.Pairwise fun p p' => Disjoint p.2 p'.2) → ∀ V : Finset (Fin n), (∀ i, i ∈ V ↔ ∀ p ∈ L, i ∉ p.2) →
    ∀ α β : Fin n → ℝ, blockProd q L x * mixProd q x V α β =
      ∑ B : Finset (Fin n), kappa q ^ n * (listCoeff q L B * mixCoeff V α β B) * setBasis q B x := by
  induction L with
  | nil =>
    intro _ V hV α β
    have hVu : V = univ := Finset.eq_univ_iff_forall.2 fun i => (hV i).2 fun p hp => absurd hp List.not_mem_nil
    have h1 : blockProd q ([] : List (Bool × Finset (Fin n))) x = 1 := by simp [blockProd]
    have h2 : ∀ B : Finset (Fin n), listCoeff q ([] : List (Bool × Finset (Fin n))) B = 1 := fun B => by
      simp [listCoeff]
    have h3 : mixProd q x univ α β =
        kappa q ^ n * ∏ i, (α i * (spin (x i) - q⁻¹) + β i * (1 - q⁻¹ * spin (x i))) := by
      unfold mixProd
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hVu, h1, one_mul, h3, prod_expand q α β x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    have h4 : mixCoeff univ α β B = ∏ i, if i ∈ B then α i else β i := rfl
    rw [h2 B, h4]
    ring
  | cons p L ih =>
    intro hd V hV α β
    obtain ⟨hd1, hd2⟩ := List.pairwise_cons.1 hd
    have hRV : Disjoint p.2 V :=
      Finset.disjoint_left.2 fun i hi hiV => (hV i).1 hiV p (List.mem_cons.2 (Or.inl rfl)) hi
    have hV' : ∀ i, i ∈ p.2 ∪ V ↔ ∀ p' ∈ L, i ∉ p'.2 := by
      intro i
      constructor
      · intro h p' hp' hi'
        have hd3 : Disjoint p.2 p'.2 := hd1 p' hp'
        rcases Finset.mem_union.1 h with h | h
        · exact Finset.disjoint_left.1 hd3 h hi'
        · exact (hV i).1 h p' (List.mem_cons.2 (Or.inr hp')) hi'
      · intro h
        by_cases hi : i ∈ p.2
        · exact Finset.mem_union.2 (Or.inl hi)
        · refine Finset.mem_union.2 (Or.inr ((hV i).2 fun p' hp' => ?_))
          rcases List.mem_cons.1 hp' with h' | h'
          · rw [h']
            exact hi
          · exact h p' h'
    have key : ∀ a b : ℝ, blockProd q L x * (mixProd q x p.2 (fun _ => a) (fun _ => b) * mixProd q x V α β) =
        ∑ B : Finset (Fin n), kappa q ^ n *
          (listCoeff q L B * (mixCoeff p.2 (fun _ => a) (fun _ => b) B * mixCoeff V α β B)) * setBasis q B x := by
      intro a b
      have s1 : mixProd q x (p.2 ∪ V) (fun i => if i ∈ p.2 then a else α i) (fun i => if i ∈ p.2 then b else β i) =
          mixProd q x p.2 (fun _ => a) (fun _ => b) * mixProd q x V α β :=
        prod_union_ite hRV (fun i s t => kappa q * (s * (spin (x i) - q⁻¹) + t * (1 - q⁻¹ * spin (x i)))) a b α β
      have s2 : ∀ B : Finset (Fin n),
          mixCoeff (p.2 ∪ V) (fun i => if i ∈ p.2 then a else α i) (fun i => if i ∈ p.2 then b else β i) B =
          mixCoeff p.2 (fun _ => a) (fun _ => b) B * mixCoeff V α β B := fun B =>
        prod_union_ite hRV (fun i s t => if i ∈ B then s else t) a b α β
      have h := ih hd2 (p.2 ∪ V) hV' (fun i => if i ∈ p.2 then a else α i) (fun i => if i ∈ p.2 then b else β i)
      rw [s1] at h
      rw [h]
      exact Finset.sum_congr rfl fun B _ => by rw [s2 B]
    calc blockProd q (p :: L) x * mixProd q x V α β
        = blockProd q L x *
            (mixProd q x p.2 (fun _ => inW q⁻¹ p.1) (fun _ => outW q⁻¹ p.1) * mixProd q x V α β) -
          q⁻¹ ^ p.2.card * (blockProd q L x *
            (mixProd q x p.2 (fun _ => outW q⁻¹ p.1) (fun _ => inW q⁻¹ p.1) * mixProd q x V α β)) := by
          rw [blockProd_cons, factor_eq hq]
          ring
      _ = ∑ B : Finset (Fin n), kappa q ^ n * (listCoeff q (p :: L) B * mixCoeff V α β B) * setBasis q B x := by
          rw [key (inW q⁻¹ p.1) (outW q⁻¹ p.1), key (outW q⁻¹ p.1) (inW q⁻¹ p.1), Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [listCoeff_cons, mixCoeff_in, mixCoeff_out]
          unfold blockCoeff
          ring

/-- The coefficients of a product of coloured blocks that partition the sites: nonnegative, at most `κⁿ q^{-(number of
sites where the colouring and the set disagree)}`, and zero if the set disagrees with the colour of some block on the
whole block. -/
theorem exists_coeff_blockProd (hq : 1 < q) (L : List (Bool × Finset (Fin n)))
    (hd : L.Pairwise fun p p' => Disjoint p.2 p'.2) (hne : ∀ p ∈ L, p.2.Nonempty) (hc : ∀ i, ∃ p ∈ L, i ∈ p.2) :
    ∃ c : Finset (Fin n) → ℝ, (∀ x, blockProd q L x = ∑ B, c B * setBasis q B x) ∧ (∀ B, 0 ≤ c B) ∧
      (∀ B, c B ≤ (1 - q⁻¹ ^ 2)⁻¹ ^ n *
        q⁻¹ ^ (L.map fun p => (p.2.filter fun i => ¬(i ∈ B ↔ p.1 = true)).card).sum) ∧
      ∀ B, (∃ p ∈ L, ∀ i ∈ p.2, ¬(i ∈ B ↔ p.1 = true)) → c B = 0 := by
  -- the proof does not use that the blocks are nonempty
  have _ := hne
  have hκ : 0 ≤ kappa q ^ n := pow_nonneg (kappa_nonneg hq) n
  refine ⟨fun B => kappa q ^ n * listCoeff q L B, ?_, ?_, ?_, ?_⟩
  · intro x
    have hV : ∀ i, i ∈ (∅ : Finset (Fin n)) ↔ ∀ p ∈ L, i ∉ p.2 := by
      intro i
      refine ⟨fun h => absurd h (Finset.notMem_empty i), fun h => ?_⟩
      obtain ⟨p, hp, hi⟩ := hc i
      exact absurd hi (h p hp)
    have h := blockProd_mul_mixProd hq x L hd ∅ hV (fun _ => 1) (fun _ => 1)
    have h1 : mixProd q x (∅ : Finset (Fin n)) (fun _ => 1) (fun _ => 1) = 1 := Finset.prod_empty
    have h2 : ∀ B : Finset (Fin n), mixCoeff (∅ : Finset (Fin n)) (fun _ => 1) (fun _ => 1) B = 1 :=
      fun B => Finset.prod_empty
    rw [h1, mul_one] at h
    rw [h]
    exact Finset.sum_congr rfl fun B _ => by rw [h2 B, mul_one]
  · intro B
    exact mul_nonneg hκ (listCoeff_nonneg hq L B)
  · intro B
    exact mul_le_mul_of_nonneg_left (listCoeff_le hq L B) hκ
  · rintro B ⟨p, hp, h⟩
    have h1 := listCoeff_eq_zero q L B hp h
    change kappa q ^ n * listCoeff q L B = 0
    rw [h1, mul_zero]

end BlockEquilibration.Collision

end
