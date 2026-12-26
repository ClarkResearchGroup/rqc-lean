import Designs.Graphs.EdgeWeight
import Designs.CutBounds.CollisionTest
import Designs.Model.Compose
import Designs.TwoCopies.VoterReduction.LightConeProof
import Designs.TwoCopies.VoterReduction.MixedCov
import Designs.TwoCopies.VoterReduction.MixedUnitary
import Designs.Model.TwoQueries.CircuitTwirl
import Designs.CutBounds.OneCut

/-!
# Light-cone lower bound at constant error for random edges

`T` i.i.d. Haar two-site gates on random edges of a graph `G` cannot have small `(1, 1)` parallel error
(`ParErrLe _ 1 1 ε`, `ε ≤ 1/4`) before the light cone of a site has crossed the graph.

## The test

Fix two sites `x, y`. The test applies `U ⊗ Ū` to `|P⟩⟩ / q^{n/2}`, where `P` is the Pauli string with `Z` at `x`
and the identity elsewhere (maximally entangled pairs between the two copies, with `Z` applied at `x`), and
measures the site `y` of both copies in the computational basis; it accepts if the two results agree. The state after
`U ⊗ Ū` is `|U P U†⟩⟩ / q^{n/2}`, so the acceptance probability is `q^{-n} ∑_{a_y = b_y} |(U P U†)_{ab}|²`.
There is no reference system.

* If `y` is outside the light cone of `x` then `U P U†` commutes with every operator at `y`, its entries with
  `a_y ≠ b_y` vanish, and the test accepts with probability `1` (for every choice of the gates).
* For Haar `U` it accepts with probability `(q^{2n-1} - 1)/(q^{2n} - 1) ≤ 1/q`.

So the error is at least `1 - 1/q - Pr[y in the light cone of x]`.

## The light cone of random edges

Let `λ ≥ 1` and `φ(C) = ∑_{z ∈ C} λ^{dist(x, z)}`. If the total weight of the ordered pairs at every site is at most
`r`, one random gate multiplies the expectation of `φ` of the light cone by at most `1 + r λ`. Hence
`Pr[y in the light cone of x] λ^{dist(x, y)} ≤ exp(r λ T)`. For uniformly random edges of a graph with `E` edges and
maximum degree `d`, `r = d/E`.

## Main results

* `coneSites S C`: the light cone of `C` in firing order; `isTriv_circuit_conj`.
* `sum_schedWeight_coneSites_le`: the bound on the probability that the light cone reaches `y`.
* `cone_error_lower`: `1 - 1/q - ε ≤ Pr[y in the light cone of x]` for every error bound `ε`.
* `cone_lower_general`: `(1 - 1/q - ε) λ^{dist(x, y)} ≤ exp(d λ T / E)`, for every `λ ≥ 1` and every `ε`.
* `cone_lower_dist`: `ε ≤ 1/4` implies `T ≥ (log 2 / 8) (E/d) dist(x, y)`, with no additive constant.
* `cone_lower_dist_exp`: `ε ≤ 1/4` implies `T ≥ (E/(e d)) (dist(x, y) - log 4)`.
* `cone_lower_diam`, `cone_lower_diam_exp`: the same with the diameter of `G`.
* `mc_lower`: together with the one-site cut, `E (diam G + log (1/θ)) ≤ 36 d T₂` on at least three sites, if `T₂`
  gates have parallel error at most `θ ≤ 1/4` in all sectors of order at most 2.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.ConeLower

open StrongDesign StrongKDesign.WeakLower

variable {n q : ℕ}

/-! ## Operators at one site -/

/-- The operator `m` at the site `z`. -/
def siteOp (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y => if ∀ k, k ≠ z → x k = y k then m (x z) (y z) else 0

theorem siteOp_apply (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) (x y : Reg n q) :
    siteOp z m x y = if ∀ k, k ≠ z → x k = y k then m (x z) (y z) else 0 := rfl

/-- A sum over the strings that agree with `x` off `z` is a sum over the value at `z`. -/
theorem sum_agree (z : Fin n) (x : Reg n q) (f : Reg n q → ℂ) :
    ∑ w, (if ∀ k, k ≠ z → x k = w k then f w else 0) = ∑ c, f (Function.update x z c) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun c => Function.update x z c) (fun w => w z) ?_ ?_ ?_ ?_ ?_
  · intro c _
    simp only [mem_filter, mem_univ, true_and]
    intro k hk
    rw [Function.update_of_ne hk]
  · intro w _
    exact mem_univ _
  · intro c _
    simp
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    funext k
    by_cases hk : k = z
    · subst hk; simp
    · rw [Function.update_of_ne hk, hw k hk]
  · intro c _
    rfl

theorem siteOp_mul_apply (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) (A : Matrix (Reg n q) (Reg n q) ℂ)
    (x y : Reg n q) : (siteOp z m * A) x y = ∑ c, m (x z) c * A (Function.update x z c) y := by
  rw [Matrix.mul_apply]
  simp only [siteOp_apply, ite_mul, zero_mul]
  rw [sum_agree z x fun w => m (x z) (w z) * A w y]
  simp

theorem mul_siteOp_apply (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) (A : Matrix (Reg n q) (Reg n q) ℂ)
    (x y : Reg n q) : (A * siteOp z m) x y = ∑ c, A x (Function.update y z c) * m c (y z) := by
  rw [Matrix.mul_apply]
  have h : ∀ w : Reg n q, A x w * siteOp z m w y =
      if ∀ k, k ≠ z → y k = w k then A x w * m (w z) (y z) else 0 := by
    intro w
    have hiff : (∀ k, k ≠ z → w k = y k) ↔ ∀ k, k ≠ z → y k = w k :=
      ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
    simp only [siteOp_apply, hiff, mul_ite, mul_zero]
  simp only [h]
  rw [sum_agree z y fun w => A x w * m (w z) (y z)]
  simp

theorem siteOp_mul_siteOp_apply {i j : Fin n} (hij : i ≠ j) (m m' : Matrix (Fin q) (Fin q) ℂ) (x y : Reg n q) :
    (siteOp i m * siteOp j m') x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then m (x i) (y i) * m' (x j) (y j) else 0 := by
  rw [siteOp_mul_apply, Finset.sum_eq_single (y i)]
  · rw [siteOp_apply, Function.update_of_ne hij.symm]
    have hiff : (∀ k, k ≠ j → Function.update x i (y i) k = y k) ↔ ∀ k, k ≠ i → k ≠ j → x k = y k := by
      constructor
      · intro h k hi hj
        have := h k hj
        rwa [Function.update_of_ne hi] at this
      · intro h k hj
        by_cases hi : k = i
        · subst hi; simp
        · rw [Function.update_of_ne hi]; exact h k hi hj
    simp only [hiff, mul_ite, mul_zero]
  · intro c _ hc
    rw [siteOp_apply, ite_eq_right, mul_zero]
    intro h
    have := h i hij
    rw [Function.update_self] at this
    exact hc this
  · intro h; exact absurd (mem_univ _) h

/-- A two-site gate is a combination of products of one-site operators. -/
theorem embedGate_eq_sum (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate e u = ∑ p, ∑ p', u p p' •
      (siteOp e.1.1 (Matrix.single p.1 p'.1 1) * siteOp e.1.2 (Matrix.single p.2 p'.2 1)) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, siteOp_mul_siteOp_apply e.2, smul_eq_mul]
  rw [embedGate_apply]
  by_cases h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · simp only [ite_eq_left h]
    rw [Finset.sum_eq_single (x e.1.1, x e.1.2), Finset.sum_eq_single (y e.1.1, y e.1.2)]
    · simp
    · rintro ⟨a, b⟩ _ hab
      simp only [Matrix.single_apply]
      by_cases h1 : a = y e.1.1
      · have h2 : b ≠ y e.1.2 := fun h2 => hab (by rw [h1, h2])
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (mem_univ _) h
    · rintro ⟨a, b⟩ _ hab
      refine Finset.sum_eq_zero fun p' _ => ?_
      simp only [Matrix.single_apply]
      by_cases h1 : a = x e.1.1
      · have h2 : b ≠ x e.1.2 := fun h2 => hab (by rw [h1, h2])
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (mem_univ _) h
  · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

/-! ## Operators that are trivial at a site -/

/-- `A` commutes with every operator at the site `z`. -/
def IsTriv (z : Fin n) (A : Matrix (Reg n q) (Reg n q) ℂ) : Prop :=
  ∀ m : Matrix (Fin q) (Fin q) ℂ, Commute (siteOp z m) A

theorem IsTriv.mul {z : Fin n} {A B : Matrix (Reg n q) (Reg n q) ℂ} (hA : IsTriv z A) (hB : IsTriv z B) :
    IsTriv z (A * B) := fun m => (hA m).mul_right (hB m)

/-- A gate that does not touch `z` is trivial at `z`. -/
theorem isTriv_embedGate {e : Edge n} {z : Fin n} (h1 : z ≠ e.1.1) (h2 : z ≠ e.1.2)
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : IsTriv z (embedGate e u) := by
  intro m
  show siteOp z m * embedGate e u = embedGate e u * siteOp z m
  ext x y
  rw [siteOp_mul_apply, mul_siteOp_apply, Finset.sum_eq_single (y z), Finset.sum_eq_single (x z)]
  · rw [embedGate_apply, embedGate_apply]
    have hiff : (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → Function.update x z (y z) k = y k) ↔
        ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = Function.update y z (x z) k := by
      refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_
      by_cases hk : k = z
      · subst hk; simp
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    simp only [hiff, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]
    ring
  · intro c _ hc
    rw [embedGate_apply, ite_eq_right, zero_mul]
    intro h
    have := h z h1 h2
    rw [Function.update_self] at this
    exact hc this.symm
  · intro h; exact absurd (mem_univ _) h
  · intro c _ hc
    rw [embedGate_apply, ite_eq_right, mul_zero]
    intro h
    have := h z h1 h2
    rw [Function.update_self] at this
    exact hc this
  · intro h; exact absurd (mem_univ _) h

/-- An operator that is trivial at both sites of `e` commutes with the gates on `e`. -/
theorem commute_embedGate {e : Edge n} {A : Matrix (Reg n q) (Reg n q) ℂ} (h1 : IsTriv e.1.1 A)
    (h2 : IsTriv e.1.2 A) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : Commute (embedGate e u) A := by
  rw [embedGate_eq_sum]
  refine Commute.sum_left _ _ _ fun p _ => Commute.sum_left _ _ _ fun p' _ => ?_
  exact ((h1 _).mul_left (h2 _)).smul_left _

/-- Entries of an operator trivial at `z` vanish between strings that differ at `z`. -/
theorem IsTriv.apply_eq_zero {z : Fin n} {A : Matrix (Reg n q) (Reg n q) ℂ} (h : IsTriv z A) {a b : Reg n q}
    (hab : a z ≠ b z) : A a b = 0 := by
  have h0 := congrFun (congrFun (h (Matrix.single (a z) (a z) 1)).eq a) b
  rw [siteOp_mul_apply, mul_siteOp_apply, Finset.sum_eq_single (a z)] at h0
  · simpa [Matrix.single_apply, hab] using h0
  · intro c _ hc
    simp [hc.symm]
  · intro h; exact absurd (mem_univ _) h

/-! ## The light cone in firing order -/

/-- The light cone of the sites `C` under the schedule `S`, in firing order (`S 0` first). -/
def coneSites : {L : ℕ} → (Fin L → Edge n) → Finset (Fin n) → Finset (Fin n)
  | 0, _, C => C
  | _ + 1, S, C => coneSites (fun k => S k.succ) (lcStep (S 0) C)

/-- If `A` is trivial off `C` then `U A U†` is trivial off the light cone of `C`. -/
theorem isTriv_circuit_conj : ∀ {L : ℕ} (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q))
    (A : Matrix (Reg n q) (Reg n q) ℂ) (C : Finset (Fin n)), (∀ z ∉ C, IsTriv z A) →
      ∀ z ∉ coneSites S C, IsTriv z (circuit S g * A * (circuit S g)ᴴ)
  | 0, S, g, A, C, h, z, hz => by
    rw [circuit_zero]
    simpa using h z hz
  | L + 1, S, g, A, C, h, z, hz => by
    obtain ⟨u, g', rfl⟩ : ∃ u g', g = Fin.cons u g' := ⟨g 0, fun k => g k.succ, (Fin.cons_self_tail g).symm⟩
    rw [circuit_cons]
    set V : Matrix (Reg n q) (Reg n q) ℂ := embedGate (S 0) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) with hV
    set W := circuit (fun k => S k.succ) g'
    have hassoc : W * V * A * (W * V)ᴴ = W * (V * A * Vᴴ) * Wᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    refine isTriv_circuit_conj (fun k => S k.succ) g' (V * A * Vᴴ) (lcStep (S 0) C) ?_ z hz
    intro z' hz'
    rw [mem_lcStep, not_or] at hz'
    by_cases hm : (S 0).1.1 ∈ C ∨ (S 0).1.2 ∈ C
    · have hne : ¬(z' = (S 0).1.1 ∨ z' = (S 0).1.2) := fun h' => hz'.2 ⟨hm, h'⟩
      rw [not_or] at hne
      have h1 : IsTriv z' V := isTriv_embedGate hne.1 hne.2 _
      have h2 : IsTriv z' Vᴴ := by
        rw [hV, conjTranspose_embedGate]
        exact isTriv_embedGate hne.1 hne.2 _
      exact (h1.mul (h z' hz'.1)).mul h2
    · rw [not_or] at hm
      have hc : V * A = A * V := (commute_embedGate (h _ hm.1) (h _ hm.2) _).eq
      have hu : V * Vᴴ = 1 := by
        have h' : V ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) := by
          have := circuit_mem_unitary (fun _ : Fin 1 => S 0) (fun _ => u)
          simpa [circuit] using this
        exact (Unitary.mem_iff.1 h').2
      rw [hc, Matrix.mul_assoc, hu, Matrix.mul_one]
      exact h z' hz'.1

/-! ## The probability that the light cone reaches a site -/

/-- One gate adds at most `lam` times the weight of the sites of the gate already in `C`. -/
theorem sum_lcStep_le {h : Fin n → ℝ} (h0 : ∀ z, 0 ≤ h z) {lam : ℝ} (hl : 0 ≤ lam) {e : Edge n}
    (h1 : h e.1.1 ≤ lam * h e.1.2) (h2 : h e.1.2 ≤ lam * h e.1.1) (C : Finset (Fin n)) :
    ∑ z ∈ lcStep e C, h z ≤
      ∑ z ∈ C, h z + lam * ∑ z ∈ C, h z * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) := by
  have hs : ∑ z ∈ C, h z * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) =
      (if e.1.1 ∈ C then h e.1.1 else 0) + if e.1.2 ∈ C then h e.1.2 else 0 := by
    simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq]
  rw [hs]
  have p1 := mul_nonneg hl (h0 e.1.1)
  have p2 := mul_nonneg hl (h0 e.1.2)
  by_cases c1 : e.1.1 ∈ C <;> by_cases c2 : e.1.2 ∈ C
  · rw [lcStep_pos (Or.inl c1), Finset.insert_eq_of_mem c2, Finset.insert_eq_of_mem c1]
    simp only [c1, c2, ite_true]
    linarith
  · rw [lcStep_pos (Or.inl c1), Finset.insert_eq_of_mem (Finset.mem_insert_of_mem c1), Finset.sum_insert c2]
    simp only [c1, c2, ite_true, ite_false]
    linarith
  · rw [lcStep_pos (Or.inr c2), Finset.insert_eq_of_mem c2, Finset.sum_insert c1]
    simp only [c1, c2, ite_true, ite_false]
    linarith
  · rw [lcStep_neg (by tauto)]
    simp [c1, c2]

/-- The expected weight of the light cone grows by at most a factor `1 + r lam` per gate. -/
theorem sum_schedWeight_potential_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {h : Fin n → ℝ} (h0 : ∀ z, 0 ≤ h z) {lam r : ℝ} (hl : 0 ≤ lam)
    (hadj : ∀ e, w e ≠ 0 → h e.1.1 ≤ lam * h e.1.2 ∧ h e.1.2 ≤ lam * h e.1.1)
    (hr : ∀ z, ∑ e, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) ≤ r) :
    ∀ (T : ℕ) (C : Finset (Fin n)),
      ∑ S : Fin T → Edge n, schedWeight w S * ∑ z ∈ coneSites S C, h z ≤ (1 + r * lam) ^ T * ∑ z ∈ C, h z := by
  intro T
  induction T with
  | zero =>
    intro C
    simp [schedWeight, coneSites]
  | succ T ih =>
    intro C
    rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => Edge n)).sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ e : Edge n, ∑ S : Fin T → Edge n,
        schedWeight w ((Fin.consEquiv (fun _ : Fin (T + 1) => Edge n)) (e, S)) *
          ∑ z ∈ coneSites ((Fin.consEquiv (fun _ : Fin (T + 1) => Edge n)) (e, S)) C, h z =
        w e * ∑ S : Fin T → Edge n, schedWeight w S * ∑ z ∈ coneSites S (lcStep e C), h z := by
      intro e
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hc : (Fin.consEquiv (fun _ : Fin (T + 1) => Edge n)) (e, S) = Fin.cons e S := rfl
      rw [hc, schedWeight_succ]
      simp only [coneSites, Fin.cons_zero, Fin.cons_succ]
      ring
    simp only [hstep]
    have hr0 : 0 ≤ r ∨ C = ∅ := by
      rcases C.eq_empty_or_nonempty with hC | ⟨z, _⟩
      · exact Or.inr hC
      · refine Or.inl (le_trans (Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) ?_) (hr z))
        split_ifs <;> norm_num
    rcases hr0 with hr0 | rfl
    swap
    · have hz : ∀ e : Edge n, lcStep e (∅ : Finset (Fin n)) = ∅ := fun e => lcStep_neg (by simp)
      simp only [hz]
      have : ∀ e : Edge n, w e * ∑ S : Fin T → Edge n, schedWeight w S * ∑ z ∈ coneSites S ∅, h z ≤ 0 := by
        intro e
        refine mul_nonpos_of_nonneg_of_nonpos (hw0 e) ?_
        simpa using ih ∅
      simpa using Finset.sum_nonpos fun e (_ : e ∈ univ) => this e
    have hM : 0 ≤ (1 + r * lam) ^ T := by positivity
    set Φ := ∑ z ∈ C, h z with hΦ
    calc ∑ e, w e * ∑ S : Fin T → Edge n, schedWeight w S * ∑ z ∈ coneSites S (lcStep e C), h z
        ≤ ∑ e, (1 + r * lam) ^ T * (w e * Φ + lam *
            ∑ z ∈ C, h z * (w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0))) := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases he : w e = 0
          · simp [he]
          obtain ⟨a1, a2⟩ := hadj e he
          have b1 := mul_le_mul_of_nonneg_left ((ih (lcStep e C)).trans
            (mul_le_mul_of_nonneg_left (sum_lcStep_le h0 hl a1 a2 C) hM)) (hw0 e)
          refine b1.trans (le_of_eq ?_)
          have : ∑ z ∈ C, h z * (w e * ((if e.1.1 = z then (1 : ℝ) else 0) + if e.1.2 = z then 1 else 0)) =
              w e * ∑ z ∈ C, h z * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
          rw [this]
          ring
      _ = (1 + r * lam) ^ T * (Φ + lam * ∑ z ∈ C, h z *
            ∑ e, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, ← Finset.mul_sum,
            Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ (1 + r * lam) ^ T * (Φ + lam * ∑ z ∈ C, h z * r) := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          have := Finset.sum_le_sum fun z (_ : z ∈ C) => mul_le_mul_of_nonneg_left (hr z) (h0 z)
          have := mul_le_mul_of_nonneg_left this hl
          linarith
      _ = (1 + r * lam) ^ (T + 1) * Φ := by
          rw [← Finset.sum_mul, ← hΦ]
          ring

/-- **The light cone of random edges.** If the ordered pairs at every site have total weight at most `r` and `w` is
supported on the edges of the connected graph `G`, then after `T` gates the light cone of `x` contains `y` with
probability at most `lam^{-dist(x, y)} exp(r lam T)`, for every `lam ≥ 1`. -/
theorem sum_schedWeight_coneSites_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hG : ∀ e, w e ≠ 0 → G.Adj e.1.1 e.1.2) {lam r : ℝ}
    (hl : 1 ≤ lam) (hr : ∀ z, ∑ e, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) ≤ r)
    (T : ℕ) (x y : Fin n) :
    (∑ S : Fin T → Edge n, schedWeight w S * if y ∈ coneSites S {x} then 1 else 0) * lam ^ G.dist x y ≤
      Real.exp (r * lam * T) := by
  have hl0 : (0 : ℝ) ≤ lam := zero_le_one.trans hl
  have hstep : ∀ a b : Fin n, G.Adj a b → lam ^ G.dist x a ≤ lam * lam ^ G.dist x b := by
    intro a b hab
    rw [← pow_succ']
    refine pow_le_pow_right₀ hl ?_
    have h1 := hconn.dist_triangle (u := x) (v := b) (w := a)
    have h2 : G.dist b a = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hab.symm
    omega
  have hpot := sum_schedWeight_potential_le hw0 hw1 (h := fun z => lam ^ G.dist x z) (fun z => by positivity) hl0
    (fun e he => ⟨hstep _ _ (hG e he), hstep _ _ (hG e he).symm⟩) hr T {x}
  have hr0 : 0 ≤ r := by
    refine le_trans (Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) ?_) (hr x)
    split_ifs <;> norm_num
  have hexp : (1 + r * lam) ^ T ≤ Real.exp (r * lam * T) := by
    have h1 : 1 + r * lam ≤ Real.exp (r * lam) := by
      have := Real.add_one_le_exp (r * lam)
      linarith
    calc (1 + r * lam) ^ T ≤ Real.exp (r * lam) ^ T := pow_le_pow_left₀ (by positivity) h1 T
      _ = Real.exp (r * lam * T) := by rw [← Real.exp_nat_mul]; congr 1; ring
  refine le_trans ?_ (hpot.trans (by simpa using hexp))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (schedWeight_nonneg w hw0 S)
  split_ifs with hy
  · rw [one_mul]
    exact Finset.single_le_sum (f := fun z => lam ^ G.dist x z) (fun z _ => by positivity) hy
  · rw [zero_mul]
    exact Finset.sum_nonneg fun z _ => by positivity

/-! ## The test -/

section Test

variable [NeZero q]

/-- The input vector `|P⟩⟩`. -/
def coneVec (P : Matrix (Reg n q) (Reg n q) ℂ) : PReg n q 1 1 × Unit → ℂ := fun a => P (a.1.1 0) (a.1.2 0)

omit [NeZero q] in
/-- Sums over the basis of the `(1, 1)` sector without reference. -/
theorem sum_preg {M : Type*} [AddCommMonoid M] (f : Reg n q → Reg n q → M) :
    ∑ a : PReg n q 1 1 × Unit, f (a.1.1 0) (a.1.2 0) = ∑ x, ∑ y, f x y := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [Fintype.sum_prod_type]
  rw [← (Equiv.funUnique (Fin 1) (Reg n q)).sum_comp fun x => ∑ y, f x y]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Equiv.funUnique (Fin 1) (Reg n q)).sum_comp fun y => f _ y]
  rfl

omit [NeZero q] in
theorem sum_normSq_of_unitary {A : Matrix (Reg n q) (Reg n q) ℂ} (h : A * Aᴴ = 1) :
    ∑ a, ∑ b, Complex.normSq (A a b) = (q : ℝ) ^ n := by
  have h1 : ∀ a, ∑ b, Complex.normSq (A a b) = 1 := by
    intro a
    have := congrFun (congrFun h a) a
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← this]
    exact Finset.sum_congr rfl fun b _ => by
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]
  simp [h1]

/-- The test: input `|P⟩⟩ / q^{n/2}`, computational-basis measurement of the site `y` of both copies, outcome
`true` if the results agree. -/
def coneTest (P : Matrix (Reg n q) (Reg n q) ℂ) (hP : P * Pᴴ = 1) (y : Fin n) : ParTest n q 1 1 Unit Bool where
  ρ := ((((q : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • vecMulVec (coneVec P) (star (coneVec P))
  ρ_psd := (posSemidef_vecMulVec_self_star _).smul (by
    rw [Complex.zero_le_real]
    positivity)
  ρ_trace := by
    have hq0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q))
    rw [Matrix.trace_smul, Matrix.trace]
    have h1 : ∀ a : PReg n q 1 1 × Unit, (vecMulVec (coneVec P) (star (coneVec P))).diag a =
        ((Complex.normSq (P (a.1.1 0) (a.1.2 0)) : ℝ) : ℂ) := by
      intro a
      rw [Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj]
      rfl
    simp only [h1]
    rw [sum_preg fun x y => ((Complex.normSq (P x y) : ℝ) : ℂ)]
    have h2 := congrArg (fun r : ℝ => (r : ℂ)) (sum_normSq_of_unitary hP)
    simp only [Complex.ofReal_sum] at h2
    rw [h2, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hq0, Complex.ofReal_one]
  M o := diagonal fun a => if decide (a.1.1 0 y = a.1.2 0 y) = o then 1 else 0
  M_psd o := PosSemidef.diagonal fun a => by
    simp only [Pi.zero_apply]
    split_ifs <;> simp
  M_sum := by
    rw [Fintype.sum_bool, diagonal_add, ← diagonal_one]
    congr 1
    funext a
    cases decide (a.1.1 0 y = a.1.2 0 y) <;> simp

/-- **Outcome probabilities of the test.** -/
theorem parProb_coneTest (P : Matrix (Reg n q) (Reg n q) ℂ) (hP : P * Pᴴ = 1) (y : Fin n)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Bool) :
    parProb (coneTest P hP y) U o = ((q : ℝ) ^ n)⁻¹ *
      ∑ a, ∑ b, if decide (a y = b y) = o then Complex.normSq ((U * P * Uᴴ) a b) else 0 := by
  unfold parProb coneTest
  simp only
  set Y := parRep 1 1 U ⊗ₖ (1 : Matrix Unit Unit ℂ) with hYdef
  have hY : ∀ a, (Y *ᵥ coneVec P) a = (U * P * Uᴴ) (a.1.1 0) (a.1.2 0) := by
    intro a
    have h1 : ∀ b, Y a b * coneVec P b =
        (fun s t => U (a.1.1 0) s * star (U (a.1.2 0) t) * P s t) (b.1.1 0) (b.1.2 0) := by
      intro b
      simp [Y, parRep, coneVec, kroneckerMap_apply]
    rw [Matrix.mulVec, dotProduct]
    simp only [h1]
    rw [sum_preg fun s t => U (a.1.1 0) s * star (U (a.1.2 0) t) * P s t, Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.conjTranspose_apply]
    ring
  have hX : Y * ((((q : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • vecMulVec (coneVec P) (star (coneVec P)) * Yᴴ =
      ((((q : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • vecMulVec (Y *ᵥ coneVec P) (star (Y *ᵥ coneVec P)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  have hX' : ∀ a, (Y * ((((q : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • vecMulVec (coneVec P) (star (coneVec P)) * Yᴴ) a a =
      ((((q : ℝ) ^ n)⁻¹ * Complex.normSq ((U * P * Uᴴ) (a.1.1 0) (a.1.2 0)) : ℝ) : ℂ) := by
    intro a
    rw [hX, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, hY, Complex.star_def, Complex.mul_conj,
      smul_eq_mul, ← Complex.ofReal_mul]
  rw [Matrix.trace]
  simp only [Matrix.diag, diagonal_mul, hX']
  rw [Complex.re_sum, Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [← sum_preg fun a b => ((q : ℝ) ^ n)⁻¹ *
    if decide (a y = b y) = o then Complex.normSq ((U * P * Uᴴ) a b) else 0]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [one_mul, Complex.ofReal_re]
  · simp

theorem parProb_coneTest_nonneg (P : Matrix (Reg n q) (Reg n q) ℂ) (hP : P * Pᴴ = 1) (y : Fin n)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Bool) : 0 ≤ parProb (coneTest P hP y) U o := by
  rw [parProb_coneTest]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
  split_ifs
  · exact Complex.normSq_nonneg _
  · exact le_rfl

omit [NeZero q] in
theorem conj_mul_conjTranspose {P U : Matrix (Reg n q) (Reg n q) ℂ} (hP : P * Pᴴ = 1)
    (hU : U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) : (U * P * Uᴴ) * (U * P * Uᴴ)ᴴ = 1 := by
  have h1 : Uᴴ * U = 1 := (Unitary.mem_iff.1 hU).1
  have h2 : U * Uᴴ = 1 := (Unitary.mem_iff.1 hU).2
  calc (U * P * Uᴴ) * (U * P * Uᴴ)ᴴ = U * (P * ((Uᴴ * U) * Pᴴ)) * Uᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.one_mul, hP, Matrix.mul_one, h2]

theorem sum_parProb_coneTest {P : Matrix (Reg n q) (Reg n q) ℂ} (hP : P * Pᴴ = 1) (y : Fin n)
    {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) :
    parProb (coneTest P hP y) U true + parProb (coneTest P hP y) U false = 1 := by
  have hq0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q))
  rw [parProb_coneTest, parProb_coneTest, ← mul_add, ← Finset.sum_add_distrib]
  have h1 : ∀ a : Reg n q,
      ((∑ b, if decide (a y = b y) = true then Complex.normSq ((U * P * Uᴴ) a b) else 0) +
        ∑ b, if decide (a y = b y) = false then Complex.normSq ((U * P * Uᴴ) a b) else 0) =
      ∑ b, Complex.normSq ((U * P * Uᴴ) a b) := by
    intro a
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    cases decide (a y = b y) <;> simp
  simp only [h1]
  rw [sum_normSq_of_unitary (conj_mul_conjTranspose hP hU), inv_mul_cancel₀ hq0]

/-- If `U P U†` is trivial at `y` the test accepts with certainty. -/
theorem parProb_coneTest_of_isTriv {P : Matrix (Reg n q) (Reg n q) ℂ} (hP : P * Pᴴ = 1) {y : Fin n}
    {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ))
    (h : IsTriv y (U * P * Uᴴ)) : parProb (coneTest P hP y) U true = 1 := by
  have h0 : parProb (coneTest P hP y) U false = 0 := by
    rw [parProb_coneTest]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_)
    split_ifs with hab
    · rw [h.apply_eq_zero (by simpa using hab), map_zero]
    · rfl
  have := sum_parProb_coneTest hP y hU
  linarith

/-! ## The Haar value -/

/-- Haar second moments of one entry of `U s U†`, `s ≠ 0`. -/
theorem haar_normSq_conj_pauli (hq : 2 ≤ q) (hn : 1 ≤ n) {s : PString n q} (hs : s ≠ 0) (a b : Reg n q) :
    ∫ U : UG (Reg n q), Complex.normSq
        (((U : Matrix (Reg n q) (Reg n q) ℂ) * pauli s * (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ) a b) ∂haar (Reg n q) =
      1 / ((q : ℝ) ^ (2 * n) - 1) * ((q : ℝ) ^ n - if a = b then 1 else 0) := by
  have h := covHaar2 haarPauliTwirl hq hn s s a b a b
  simp only [tw2, Complex.star_def, Complex.mul_conj, integral_complex_ofReal, ite_true] at h
  have hsum : ∑ s' : PString n q, Complex.normSq (pauli s' a b) = (q : ℝ) ^ n := by
    have h1 := congrFun (congrFun (Rqc.sum_pauliStr_mul_mul_conjTranspose (n := n) (q := q)
      (Matrix.single b b 1)) a) a
    rw [Matrix.sum_apply] at h1
    have h2 : ∀ s' : PString n q, (Rqc.pauliStr s' * Matrix.single b b (1 : ℂ) * (Rqc.pauliStr s')ᴴ) a a =
        ((Complex.normSq (pauli s' a b) : ℝ) : ℂ) := by
      intro s'
      rw [← pauli_eq_pauliStr, Matrix.mul_apply, Finset.sum_eq_single b]
      · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]
      · intro c _ hc
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, ← Finset.sum_congr rfl fun s' _ => h2 s', h1]
    simp [Matrix.trace_single_eq_same]
  have h0 : Complex.normSq (pauli (0 : PString n q) a b) = if a = b then 1 else 0 := by
    rw [pauli_eq_pauliStr, Rqc.pauliStr_zero, Matrix.one_apply]
    split_ifs <;> simp
  apply Complex.ofReal_injective
  rw [h, ← hsum, ← h0, ← Finset.sum_erase_eq_sub (mem_univ (0 : PString n q)), Finset.mul_sum,
    Complex.ofReal_sum, ← Finset.sum_erase_add _ _ (mem_univ (0 : PString n q))]
  have hz : haarKernel s (0 : PString n q) = 0 := by simp [haarKernel, hs]
  rw [hz]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun s' hs' => ?_
  have hk : haarKernel s s' = 1 / ((q : ℝ) ^ (2 * n) - 1) := by
    simp [haarKernel, hs, Finset.ne_of_mem_erase hs']
  rw [hk, ← Complex.ofReal_mul]

omit [NeZero q] in
/-- The strings with a given value at `y` are a fraction `1/q` of all strings. -/
theorem sum_eq_at (y : Fin n) (v : Fin q) : (q : ℝ) * ∑ b : Reg n q, (if v = b y then (1 : ℝ) else 0) = (q : ℝ) ^ n := by
  have h1 : ∀ b : Reg n q, (if v = b y then (1 : ℝ) else 0) =
      ∏ i, (fun (i : Fin n) (c : Fin q) => if i = y then (if v = c then (1 : ℝ) else 0) else 1) i (b i) := by
    intro b
    simp only
    rw [Finset.prod_eq_single y]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (mem_univ _) h
  rw [Finset.sum_congr rfl fun b _ => h1 b, ← Fintype.prod_sum fun (i : Fin n) (c : Fin q) =>
    if i = y then (if v = c then (1 : ℝ) else 0) else 1, ← Finset.mul_prod_erase _ _ (mem_univ y)]
  have h2 : ∏ i ∈ univ.erase y, ∑ c : Fin q, (if i = y then (if v = c then (1 : ℝ) else 0) else 1) =
      (q : ℝ) ^ (n - 1) := by
    rw [Finset.prod_congr rfl (g := fun _ => (q : ℝ))]
    · simp [Finset.card_erase_of_mem]
    · intro i hi
      simp [Finset.ne_of_mem_erase hi]
  rw [h2]
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Fin.pos y)
  simp only [ite_true, Finset.sum_ite_eq, mem_univ, one_mul]
  rw [← pow_succ', hn]

/-- **Haar value of the test**: at most `1/q`. -/
theorem haarLaw_coneTest_le (hq : 2 ≤ q) {s : PString n q} (hs : s ≠ 0) (hP : pauli s * (pauli s)ᴴ = 1)
    (y : Fin n) : haarLaw (fun U => parProb (coneTest (pauli s) hP y) U true) ≤ 1 / q := by
  have hn : 1 ≤ n := Fin.pos y
  have hq0 : (0 : ℝ) < q := by positivity
  have hcont : ∀ a b : Reg n q, Continuous fun U : UG (Reg n q) => Complex.normSq
      (((U : Matrix (Reg n q) (Reg n q) ℂ) * pauli s * (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ) a b) := fun a b =>
    Complex.continuous_normSq.comp (((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.matrix_conjTranspose).matrix_elem a b)
  have hval : haarLaw (fun U => parProb (coneTest (pauli s) hP y) U true) =
      ((q : ℝ) ^ n)⁻¹ * ∑ a : Reg n q, ∑ b : Reg n q, if a y = b y then
        1 / ((q : ℝ) ^ (2 * n) - 1) * ((q : ℝ) ^ n - if a = b then 1 else 0) else 0 := by
    unfold haarLaw
    simp only [parProb_coneTest, decide_eq_true_eq]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs with hab hab'
        · rw [haar_normSq_conj_pauli hq hn hs, ite_eq_left hab']
        · rw [haar_normSq_conj_pauli hq hn hs, ite_eq_right hab']
        · simp
      · intro b _
        split_ifs
        · exact integrable_haar_of_continuous (hcont a b)
        · exact integrable_const _
    · intro a _
      refine integrable_finsetSum _ fun b _ => ?_
      split_ifs
      · exact integrable_haar_of_continuous (hcont a b)
      · exact integrable_const _
  rw [hval]
  set N : ℝ := (q : ℝ) ^ n with hN
  have hN2 : (q : ℝ) ^ (2 * n) = N ^ 2 := by rw [hN, ← pow_mul, mul_comm]
  have hqN : (q : ℝ) ≤ N := by
    calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hn
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hrow : ∀ a : Reg n q, (∑ b : Reg n q, if a y = b y then
      1 / ((q : ℝ) ^ (2 * n) - 1) * (N - if a = b then 1 else 0) else 0) =
      1 / (N ^ 2 - 1) * (N * (N / q) - 1) := by
    intro a
    have h1 : ∀ b : Reg n q, (if a y = b y then
        1 / ((q : ℝ) ^ (2 * n) - 1) * (N - if a = b then 1 else 0) else 0) =
        1 / (N ^ 2 - 1) * (N * (if a y = b y then 1 else 0) - if a = b then 1 else 0) := by
      intro b
      rw [hN2]
      by_cases hab : a = b
      · subst hab; simp
      · by_cases h' : a y = b y <;> simp [hab, h']
    simp only [h1]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ b : Reg n q, (if a y = b y then (1 : ℝ) else 0) = N / q := by
      rw [eq_div_iff hq0.ne', mul_comm]
      exact sum_eq_at y (a y)
    rw [h2]
    simp
  simp only [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, ← hN, ← mul_assoc, inv_mul_cancel₀ (by linarith : N ≠ 0) , one_mul]
  have hpos : 0 < N ^ 2 - 1 := by nlinarith
  rw [one_div_mul_eq_div, div_le_div_iff₀ hpos hq0]
  have : (N * (N / q) - 1) * q = N ^ 2 - q := by field_simp
  rw [this]
  linarith

/-! ## The error of a random-edge circuit -/

/-- The Pauli string with `Z` at `x` and the identity elsewhere. -/
def zAt (hq : 2 ≤ q) (x : Fin n) : PString n q := zstr (Pi.single x ⟨1, hq⟩)

theorem zAt_ne_zero (hq : 2 ≤ q) (x : Fin n) : zAt hq x ≠ 0 := by
  intro h
  have := congrArg (fun p : Fin q × Fin q => (p.2 : ℕ)) (congrFun h x)
  simp [zAt, zstr] at this

theorem isTriv_zAt (hq : 2 ≤ q) (x : Fin n) : ∀ z ∉ ({x} : Finset (Fin n)), IsTriv z (pauli (zAt hq x)) := by
  intro z hz m
  rw [Finset.mem_singleton] at hz
  have hd : pauli (zAt hq x) = diagonal (chi (Pi.single x ⟨1, hq⟩ : Reg n q)) := by
    ext a b
    rw [zAt, pauli_zstr_apply, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h]
    · rfl
  show siteOp z m * _ = _ * siteOp z m
  ext a b
  rw [hd, Matrix.mul_diagonal, Matrix.diagonal_mul, siteOp_apply]
  split_ifs with hab
  · rw [mul_comm]
    congr 1
    unfold chi
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = z
    · subst hi
      simp [Pi.single_eq_of_ne hz]
    · rw [hab i hi]
  · simp

/-- **Error of a random-edge circuit from the light cone.** If the `(1, 1)` error of `T` i.i.d. gates on edges drawn
from `w` is at most `ε`, then the light cone of `x` contains `y` with probability at least `1 - 1/q - ε`. -/
theorem cone_error_lower (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ}
    (hε : ParErrLe (iidLawW n q w T) 1 1 ε) (x y : Fin n) :
    1 - 1 / (q : ℝ) - ε ≤ ∑ S : Fin T → Edge n, schedWeight w S * if y ∈ coneSites S {x} then 1 else 0 := by
  have hP : pauli (zAt hq x) * (pauli (zAt hq x))ᴴ = 1 := Rqc.pauliStr_mul_conjTranspose_self _
  set t := coneTest (pauli (zAt hq x)) hP y with ht
  have herr := hε Unit Bool t
  have hint : ∀ (S : Fin T → Edge n) (o : Bool), Integrable (fun g => parProb t (circuit S g) o) (gateMeasure q T) :=
    fun S o => integrable_gate_of_continuous (continuous_parProb t (continuous_circuit S) o)
  have hlaw : ∀ S : Fin T → Edge n,
      lawAvg S (fun U => parProb t U true) + lawAvg S (fun U => parProb t U false) = 1 := by
    intro S
    unfold lawAvg
    rw [← integral_add (hint S true) (hint S false)]
    simp only [ht, sum_parProb_coneTest hP y (circuit_mem_unitary S _)]
    simp
  have hiid : iidLawW n q w T (fun U => parProb t U true) + iidLawW n q w T (fun U => parProb t U false) = 1 := by
    unfold iidLawW
    rw [← Finset.sum_add_distrib, ← sum_schedWeight w T hw1]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_add, hlaw S, mul_one]
  have hhaar : haarLaw (fun U => parProb t U true) + haarLaw (fun U => parProb t U false) = 1 := by
    unfold haarLaw
    rw [← integral_add (integrable_haar_of_continuous (continuous_parProb t continuous_subtype_val true))
      (integrable_haar_of_continuous (continuous_parProb t continuous_subtype_val false))]
    simp only [ht, sum_parProb_coneTest hP y (SetLike.coe_mem _)]
    simp
  have htv := Graphical.sub_le_tv (fun o => iidLawW n q w T fun U => parProb t U o)
    (fun o => haarLaw fun U => parProb t U o) (by simp only [Fintype.sum_bool]; rw [hiid, hhaar]) (fun o => o = true)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_zero] at htv
  have hH : haarLaw (fun U => parProb t U true) ≤ 1 / q := haarLaw_coneTest_le hq (zAt_ne_zero hq x) hP y
  have hC : 1 - ∑ S : Fin T → Edge n, schedWeight w S * (if y ∈ coneSites S {x} then 1 else 0) ≤
      iidLawW n q w T (fun U => parProb t U true) := by
    have hsub : 1 - ∑ S : Fin T → Edge n, schedWeight w S * (if y ∈ coneSites S {x} then 1 else 0) =
        ∑ S : Fin T → Edge n, (schedWeight w S - schedWeight w S * if y ∈ coneSites S {x} then 1 else 0) := by
      rw [Finset.sum_sub_distrib, sum_schedWeight w T hw1]
    rw [hsub]
    unfold iidLawW
    refine Finset.sum_le_sum fun S _ => ?_
    have hS := schedWeight_nonneg w hw0 S
    split_ifs with hy
    · have h0 : 0 ≤ lawAvg S (fun U => parProb t U true) :=
        integral_nonneg fun g => parProb_coneTest_nonneg _ hP y _ true
      have := mul_nonneg hS h0
      linarith
    · have h1 : lawAvg S (fun U => parProb t U true) = 1 := by
        unfold lawAvg
        have : ∀ g, parProb t (circuit S g) true = 1 := fun g =>
          parProb_coneTest_of_isTriv hP (circuit_mem_unitary S g)
            (isTriv_circuit_conj S g _ {x} (isTriv_zAt hq x) y hy)
        simp only [this]
        simp
      rw [h1]
      linarith
  have herr' : tv (fun o => iidLawW n q w T fun U => parProb t U o) (fun o => haarLaw fun U => parProb t U o) ≤ ε :=
    herr
  linarith

end Test

/-! ## Uniformly random edges of a graph -/

/-- In a graph of maximum degree `d` with `E` edges, a uniformly random edge contains a given site with probability at
most `d/E`. -/
theorem sum_reW_site_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {d : ℕ} (hd : MaxDegLe G d) (z : Fin n) :
    ∑ e, reW G e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0) ≤ (d : ℝ) / reE G := by
  have hc : (0 : ℝ) ≤ 1 / (2 * (reE G : ℝ)) := by positivity
  have key : ∀ f g : Edge n → Fin n, (∀ e e' : Edge n, f e = f e' → g e = g e' → e = e') →
      (∀ e : Edge n, G.Adj e.1.1 e.1.2 → G.Adj (f e) (g e)) →
      ∑ e, reW G e * (if f e = z then 1 else 0) ≤ d * (1 / (2 * (reE G : ℝ))) := by
    intro f g hinj hadj
    have h1 : ∀ e, reW G e * (if f e = z then (1 : ℝ) else 0) =
        if G.Adj e.1.1 e.1.2 ∧ f e = z then 1 / (2 * (reE G : ℝ)) else 0 := by
      intro e
      unfold reW
      by_cases ha : G.Adj e.1.1 e.1.2 <;> by_cases hz : f e = z <;> simp [ha, hz]
    simp only [h1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hc
    refine Nat.cast_le.2 (le_trans (Finset.card_le_card_of_injOn g ?_ ?_) (hd z))
    · intro e he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
      have := hadj e he.1
      rwa [he.2] at this
    · intro e he e' he' hee
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
      exact hinj e e' (he.2.trans he'.2.symm) hee
  have k1 := key (fun e => e.1.1) (fun e => e.1.2) (fun e e' h h' => Subtype.ext (Prod.ext h h')) fun _ h => h
  have k2 := key (fun e => e.1.2) (fun e => e.1.1) (fun e e' h h' => Subtype.ext (Prod.ext h' h)) fun _ h => h.symm
  simp only [mul_add, Finset.sum_add_distrib]
  have : (d : ℝ) / reE G = d * (1 / (2 * (reE G : ℝ))) + d * (1 / (2 * (reE G : ℝ))) := by
    rcases eq_or_ne (reE G : ℝ) 0 with h | h
    · simp [h]
    · field_simp; ring
  rw [this]
  exact add_le_add k1 k2

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {d T : ℕ} {ε : ℝ}

/-- **Light-cone lower bound, general form.** For i.i.d. Haar gates on uniformly random edges of a connected graph
with `E` edges and maximum degree at most `d`, a `(1, 1)` error at most `ε` forces
`(1 - 1/q - ε) lam^{dist(x, y)} ≤ exp(d lam T / E)` for all sites `x, y` and every `lam ≥ 1`. -/
theorem cone_lower_general (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) {lam : ℝ} (hl : 1 ≤ lam) (x y : Fin n) :
    (1 - 1 / (q : ℝ) - ε) * lam ^ G.dist x y ≤ Real.exp ((d : ℝ) / reE G * lam * T) := by
  have : NeZero q := ⟨by omega⟩
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hG : ∀ e, reW G e ≠ 0 → G.Adj e.1.1 e.1.2 := by
    intro e he
    by_contra h
    exact he (by simp [reW, h])
  have h1 := cone_error_lower hq (reW_nonneg G) hw1 hε x y
  have h2 := sum_schedWeight_coneSites_le (reW_nonneg G) hw1 hconn hG hl (sum_reW_site_le G hd) T x y
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2

/-- Logarithmic form of `cone_lower_general` at `ε ≤ 1/4`. -/
theorem cone_lower_log (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) {lam : ℝ} (hl : 1 ≤ lam) (x y : Fin n) :
    (reE G : ℝ) * (G.dist x y * Real.log lam - Real.log 4) ≤ d * lam * T := by
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  have hl0 : 0 < lam := by linarith
  have hq2 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have h1 := cone_lower_general hq hn hconn hd hε hl x y
  have hp : 0 < lam ^ G.dist x y := by positivity
  have h2 : 1 / 4 * lam ^ G.dist x y ≤ Real.exp ((d : ℝ) / reE G * lam * T) :=
    (mul_le_mul_of_nonneg_right (by linarith) hp.le).trans h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_exp, Real.log_mul (by norm_num) hp.ne', Real.log_pow, one_div, Real.log_inv] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hE.le
  have h5 : (reE G : ℝ) * ((d : ℝ) / reE G * lam * T) = d * lam * T := by field_simp
  rw [h5] at h4
  linarith

/-- **Light-cone lower bound at constant error**, without additive constant: `ε ≤ 1/4` implies
`T ≥ (log 2 / 8) (E/d) dist(x, y)`. -/
theorem cone_lower_dist (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) (x y : Fin n) :
    Real.log 2 / 8 * ((reE G : ℝ) / d) * G.dist x y ≤ T := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  rcases Nat.eq_zero_or_pos (G.dist x y) with hD | hD
  · rw [hD]; simp
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hDr : (1 : ℝ) ≤ G.dist x y := by exact_mod_cast hD
  have h := cone_lower_log hq hn hconn hd hε4 hε (lam := 8) (by norm_num) x y
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h8, h4] at h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE : (0 : ℝ) ≤ reE G := Nat.cast_nonneg _
  have h1 : (reE G : ℝ) * (G.dist x y * Real.log 2) ≤ d * 8 * T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hE) h
    nlinarith
  have h2 : Real.log 2 / 8 * ((reE G : ℝ) / d) * G.dist x y =
      (reE G : ℝ) * (G.dist x y * Real.log 2) / (d * 8) := by field_simp
  rw [h2, div_le_iff₀ (by positivity)]
  linarith

/-- Light-cone lower bound at constant error with the better leading constant `1/e`: `ε ≤ 1/4` implies
`T ≥ (E/(e d)) (dist(x, y) - log 4)`. -/
theorem cone_lower_dist_exp (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) (x y : Fin n) :
    (reE G : ℝ) / (Real.exp 1 * d) * (G.dist x y - Real.log 4) ≤ T := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have h := cone_lower_log hq hn hconn hd hε4 hε (lam := Real.exp 1) (Real.one_le_exp (by norm_num)) x y
  rw [Real.log_exp, mul_one] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Light-cone lower bound at constant error, diameter form**: for a connected graph with `E` edges, maximum degree
at most `d` and diameter `D`, a `(1, 1)` error at most `ε ≤ 1/4` needs `T ≥ (log 2 / 8) (E/d) D` gates. -/
theorem cone_lower_diam (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) : Real.log 2 / 8 * ((reE G : ℝ) / d) * G.diam ≤ T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  rw [← hxy]
  exact cone_lower_dist hq hn hconn hd hε4 hε x y

/-- Diameter form of `cone_lower_dist_exp`: `T ≥ (E/(e d)) (D - log 4)`. -/
theorem cone_lower_diam_exp (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hd : MaxDegLe G d) (hε4 : ε ≤ 1 / 4)
    (hε : ParErrLe (iidLawW n q (reW G) T) 1 1 ε) :
    (reE G : ℝ) / (Real.exp 1 * d) * (G.diam - Real.log 4) ≤ T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  rw [← hxy]
  exact cone_lower_dist_exp hq hn hconn hd hε4 hε x y

end StrongKDesign.ConeLower

namespace StrongKDesign

/-! ## The light cone and one site together -/

section CountLower

open StrongDesign

variable {n q : ℕ} {θ : ℝ}

/-- **Lower bound at `k = 2`** on at least three sites of maximum degree `d`: `E (diam G + log (1/θ)) ≤ 36 d T₂`. -/
theorem mc_lower {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hn : 3 ≤ n) (hconn : G.Connected)
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (hθ4 : θ ≤ 1 / 4) {T₂ : ℕ}
    (h : AFwdLe (iidLawW n q (reW G) T₂) 2 θ) :
    (reE G : ℝ) * (G.diam + Real.log (1 / θ)) ≤ 36 * d * T₂ := by
  classical
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos (by omega) hconn
  let x : Fin n := ⟨0, by omega⟩
  have hT : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hdx : 0 < G.degree x := hconn.preconnected.degree_pos_of_nontrivial x
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hdx.trans_le (hdeg x)
  have hmd : MaxDegLe G d := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have h1 := ConeLower.cone_lower_diam hq (by omega) hconn hmd hθ4 (h 1 1 (by norm_num))
  have hl2 := Real.log_two_gt_d9
  norm_num at hl2
  have hcone : (reE G : ℝ) * G.diam ≤ 12 * d * T₂ := by
    have e : Real.log 2 / 8 * ((reE G : ℝ) / d) * G.diam = Real.log 2 * (reE G * G.diam) / (8 * d) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ (reE G : ℝ) * G.diam := by positivity
    have h3 := mul_le_mul_of_nonneg_right hl2.le h2
    linarith
  have hne : ({x} : Finset (Fin n)) ≠ Finset.univ := fun h => by
    have := congrArg Finset.card h
    simp at this
    omega
  have hbd : (SetChain.bd G {x}).card ≤ d := by
    refine le_trans ?_ (hdeg x)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      obtain ⟨hp1, -, hp3⟩ := SetChain.mem_bd.1 hp
      rw [Finset.mem_singleton] at hp1
      simpa [hp1] using hp3
    · intro p hp p' hp' hpp
      have h1 := Finset.mem_singleton.1 (SetChain.mem_bd.1 hp).1
      have h2 := Finset.mem_singleton.1 (SetChain.mem_bd.1 hp').1
      exact Prod.ext (h1.trans h2.symm) hpp
  have h4 := log_le_of_parErrLe hq hn (reW_nonneg G) (sum_reW (reE_pos (by omega) hconn))
    (Finset.singleton_nonempty x) hne hθ4 (h 2 0 (by norm_num))
  rw [cutW_reW_eq_bd] at h4
  have hcut : (reE G : ℝ) * Real.log (1 / θ) ≤ 4 * d * T₂ := by
    have hbd' : ((SetChain.bd G {x}).card : ℝ) ≤ d := by exact_mod_cast hbd
    calc (reE G : ℝ) * Real.log (1 / θ)
        ≤ reE G * (4 * (((SetChain.bd G {x}).card : ℝ) / reE G) * T₂) := mul_le_mul_of_nonneg_left h4 hE.le
      _ = 4 * ((SetChain.bd G {x}).card : ℝ) * T₂ := by field_simp
      _ ≤ _ := by gcongr
  have h0 : 0 ≤ (d : ℝ) * T₂ := mul_nonneg hd0.le hT
  linarith

end CountLower

end StrongKDesign
