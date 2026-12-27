import Designs.Model.Compose
import Designs.Operational.Coherent.Basic
import RqcLean.Matrix.Adjoint

/-!
# Ensembles that are invariant under one-site unitaries

* `LocallyInvariant ν`: the law of `U` does not change when a unitary on one site acts before or after `U`.
* `locallyInvariant_scheduleLaw`: every random circuit in which each site is touched by a gate has this property. The first
  (last) gate that touches the site absorbs the unitary.
* `LocallyInvariant.integral_phase`: it implies invariance under a global phase.

## Method

* `siteOp k` is multiplicative and commutes with the gates that do not touch `k` (`siteOp_comm_embedGate`); if a gate touches
  `k`, then `siteOp k a` is a gate on the same edge (`exists_gate_eq_siteOp`).
* `exists_gates_mul_left`, `exists_gates_mul_right`: hence multiplying the circuit by `siteOp k a` on the left (right) has
  the same effect as multiplying its gates by a fixed family of unitaries, by induction on the length.
* The measure of the gates is invariant under such a multiplication (`map_circuitLaw_eq`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {n q : ℕ}

/-! ## Operators at one site -/

private theorem siteOp_apply (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) (x y : Reg n q) :
    siteOp z m x y = if ∀ k, k ≠ z → x k = y k then m (x z) (y z) else 0 := rfl

/-- A sum over the strings that agree with `x` off `z` is a sum over the value at `z`. -/
private theorem sum_agree (z : Fin n) (x : Reg n q) (f : Reg n q → ℂ) :
    ∑ w, (if ∀ k, k ≠ z → x k = w k then f w else 0) = ∑ c, f (Function.update x z c) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun c => Function.update x z c) (fun w => w z) ?_ ?_ ?_ ?_ ?_
  · intro c _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hk
    rw [Function.update_of_ne hk]
  · intro w _
    exact Finset.mem_univ _
  · intro c _
    simp
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    funext k
    by_cases hk : k = z
    · subst hk; simp
    · rw [Function.update_of_ne hk, hw k hk]
  · intro c _
    rfl

private theorem siteOp_mul_apply (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) (A : Matrix (Reg n q) (Reg n q) ℂ)
    (x y : Reg n q) : (siteOp z m * A) x y = ∑ c, m (x z) c * A (Function.update x z c) y := by
  rw [Matrix.mul_apply]
  simp only [siteOp_apply, ite_mul, zero_mul]
  rw [sum_agree z x fun w => m (x z) (w z) * A w y]
  simp

private theorem mul_siteOp_apply (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) (A : Matrix (Reg n q) (Reg n q) ℂ)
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

private theorem siteOp_update (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) (x y : Reg n q) (c : Fin q) :
    siteOp z m (Function.update x z c) y = if ∀ k, k ≠ z → x k = y k then m c (y z) else 0 := by
  have hiff : (∀ k, k ≠ z → Function.update x z c k = y k) ↔ ∀ k, k ≠ z → x k = y k :=
    ⟨fun h k hk => by rw [← h k hk, Function.update_of_ne hk], fun h k hk => by rw [Function.update_of_ne hk, h k hk]⟩
  rw [siteOp_apply, Function.update_self]
  by_cases H : ∀ k, k ≠ z → x k = y k
  · rw [ite_eq_left (hiff.2 H), ite_eq_left H]
  · rw [ite_eq_right (fun h => H (hiff.1 h)), ite_eq_right H]

private theorem siteOp_mul (z : Fin n) (a b : Matrix (Fin q) (Fin q) ℂ) :
    (siteOp z a * siteOp z b : Matrix (Reg n q) (Reg n q) ℂ) = siteOp z (a * b) := by
  ext x y
  rw [siteOp_mul_apply, siteOp_apply]
  simp only [siteOp_update]
  by_cases H : ∀ k, k ≠ z → x k = y k
  · simp only [ite_eq_left H]
    exact Matrix.mul_apply.symm
  · simp only [ite_eq_right H, mul_zero, Finset.sum_const_zero]

private theorem siteOp_one (z : Fin n) :
    siteOp z (1 : Matrix (Fin q) (Fin q) ℂ) = (1 : Matrix (Reg n q) (Reg n q) ℂ) := by
  ext x y
  rw [siteOp_apply]
  by_cases H : ∀ k, k ≠ z → x k = y k
  · rw [ite_eq_left H]
    by_cases hz : x z = y z
    · have hxy : x = y := by
        funext k
        by_cases hk : k = z
        · rw [hk]
          exact hz
        · exact H k hk
      rw [hxy, Matrix.one_apply_eq, Matrix.one_apply_eq]
    · have hxy : x ≠ y := fun h => hz (congrFun h z)
      rw [Matrix.one_apply_ne hz, Matrix.one_apply_ne hxy]
  · have hxy : x ≠ y := fun h => H fun k _ => congrFun h k
    rw [ite_eq_right H, Matrix.one_apply_ne hxy]

private theorem siteOp_smul (z : Fin n) (c : ℂ) (m : Matrix (Fin q) (Fin q) ℂ) :
    (siteOp z (c • m) : Matrix (Reg n q) (Reg n q) ℂ) = c • siteOp z m := by
  ext x y
  have h1 : siteOp z (c • m) x y = if ∀ k, k ≠ z → x k = y k then c * m (x z) (y z) else 0 := rfl
  have h2 : (c • (siteOp z m : Matrix (Reg n q) (Reg n q) ℂ)) x y =
      c * (if ∀ k, k ≠ z → x k = y k then m (x z) (y z) else 0) := rfl
  rw [h1, h2]
  by_cases H : ∀ k, k ≠ z → x k = y k
  · rw [ite_eq_left H, ite_eq_left H]
  · rw [ite_eq_right H, ite_eq_right H, mul_zero]

private theorem conjTranspose_siteOp (z : Fin n) (a : Matrix (Fin q) (Fin q) ℂ) :
    (siteOp z a : Matrix (Reg n q) (Reg n q) ℂ)ᴴ = siteOp z aᴴ := by
  ext x y
  have h1 : (siteOp z a : Matrix (Reg n q) (Reg n q) ℂ)ᴴ x y =
      star (if ∀ k, k ≠ z → y k = x k then a (y z) (x z) else 0) := rfl
  have h2 : siteOp z aᴴ x y = if ∀ k, k ≠ z → x k = y k then star (a (y z) (x z)) else 0 := rfl
  rw [h1, h2]
  by_cases H : ∀ k, k ≠ z → x k = y k
  · have H' : ∀ k, k ≠ z → y k = x k := fun k hk => (H k hk).symm
    rw [ite_eq_left H', ite_eq_left H]
  · have H' : ¬∀ k, k ≠ z → y k = x k := fun h => H fun k hk => (h k hk).symm
    rw [ite_eq_right H', ite_eq_right H, star_zero]

theorem siteOp_mem_unitary (k : Fin n) (a : UG (Fin q)) :
    siteOp k (a : Matrix (Fin q) (Fin q) ℂ) ∈ unitaryGroup (Reg n q) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, conjTranspose_siteOp, siteOp_mul,
    Rqc.conjTranspose_mul_self_of_mem_unitaryGroup a.2, siteOp_one]

/-! ## Operators at one site and gates -/

/-- A gate that does not touch `z` commutes with the operators at `z`. -/
private theorem siteOp_comm_embedGate {e : Edge n} {z : Fin n} (h1 : z ≠ e.1.1) (h2 : z ≠ e.1.2)
    (m : Matrix (Fin q) (Fin q) ℂ) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    siteOp z m * embedGate e u = embedGate e u * siteOp z m := by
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
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [embedGate_apply, ite_eq_right, mul_zero]
    intro h
    have := h z h1 h2
    rw [Function.update_self] at this
    exact hc this
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem embedGate_kronecker_one (e : Edge n) (a : Matrix (Fin q) (Fin q) ℂ) :
    (embedGate e (a ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) : Matrix (Reg n q) (Reg n q) ℂ) = siteOp e.1.1 a := by
  ext x y
  have h1 : embedGate e (a ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) x y =
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k then
        a (x e.1.1) (y e.1.1) * (1 : Matrix (Fin q) (Fin q) ℂ) (x e.1.2) (y e.1.2) else 0 := rfl
  rw [h1, siteOp_apply]
  by_cases H : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · rw [ite_eq_left H]
    by_cases h2 : x e.1.2 = y e.1.2
    · have H' : ∀ k, k ≠ e.1.1 → x k = y k := by
        intro k hk
        by_cases hk2 : k = e.1.2
        · rw [hk2]
          exact h2
        · exact H k hk hk2
      rw [ite_eq_left H', h2, Matrix.one_apply_eq, mul_one]
    · have H' : ¬∀ k, k ≠ e.1.1 → x k = y k := fun h => h2 (h e.1.2 (Ne.symm e.2))
      rw [ite_eq_right H', Matrix.one_apply_ne h2, mul_zero]
  · have H' : ¬∀ k, k ≠ e.1.1 → x k = y k := fun h => H fun k hk _ => h k hk
    rw [ite_eq_right H, ite_eq_right H']

private theorem embedGate_one_kronecker (e : Edge n) (a : Matrix (Fin q) (Fin q) ℂ) :
    (embedGate e ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ a) : Matrix (Reg n q) (Reg n q) ℂ) = siteOp e.1.2 a := by
  ext x y
  have h1 : embedGate e ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ a) x y =
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k then
        (1 : Matrix (Fin q) (Fin q) ℂ) (x e.1.1) (y e.1.1) * a (x e.1.2) (y e.1.2) else 0 := rfl
  rw [h1, siteOp_apply]
  by_cases H : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · rw [ite_eq_left H]
    by_cases h2 : x e.1.1 = y e.1.1
    · have H' : ∀ k, k ≠ e.1.2 → x k = y k := by
        intro k hk
        by_cases hk2 : k = e.1.1
        · rw [hk2]
          exact h2
        · exact H k hk2 hk
      rw [ite_eq_left H', h2, Matrix.one_apply_eq, one_mul]
    · have H' : ¬∀ k, k ≠ e.1.2 → x k = y k := fun h => h2 (h e.1.1 e.2)
      rw [ite_eq_right H', Matrix.one_apply_ne h2, zero_mul]
  · have H' : ¬∀ k, k ≠ e.1.2 → x k = y k := fun h => H fun k _ hk => h k hk
    rw [ite_eq_right H, ite_eq_right H']

/-- A unitary on a site of the edge `e` is a gate on `e`. -/
private theorem exists_gate_eq_siteOp (e : Edge n) {k : Fin n} (h : e.1.1 = k ∨ e.1.2 = k) (a : UG (Fin q)) :
    ∃ w : UG (Fin q × Fin q), (embedGate e (w : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
      Matrix (Reg n q) (Reg n q) ℂ) = siteOp k (a : Matrix (Fin q) (Fin q) ℂ) := by
  rcases h with h | h
  · subst h
    exact ⟨⟨(a : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ),
      Matrix.kronecker_mem_unitary a.2 (one_mem _)⟩, embedGate_kronecker_one e (a : Matrix (Fin q) (Fin q) ℂ)⟩
  · subst h
    exact ⟨⟨(1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (a : Matrix (Fin q) (Fin q) ℂ),
      Matrix.kronecker_mem_unitary (one_mem _) a.2⟩, embedGate_one_kronecker e (a : Matrix (Fin q) (Fin q) ℂ)⟩

/-! ## Changing the gates of a circuit -/

/-- The first gate of a circuit is its rightmost factor. -/
theorem circuit_succ_first {L : ℕ} (S : Fin (L + 1) → Edge n) (g : Fin (L + 1) → UG (Fin q × Fin q)) :
    circuit S g = circuit (fun i : Fin L => S i.succ) (fun i : Fin L => g i.succ) *
      embedGate (S 0) (g 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := by
  have e : (Fin.cons (g 0) (fun i : Fin L => g i.succ) : Fin (L + 1) → UG (Fin q × Fin q)) = g := Fin.cons_self_tail g
  calc circuit S g = circuit S (Fin.cons (g 0) (fun i : Fin L => g i.succ) : Fin (L + 1) → UG (Fin q × Fin q)) := by
        rw [e]
    _ = _ := circuit_cons S (fun i : Fin L => g i.succ) (g 0)

/-- The last gate of a circuit is its leftmost factor. -/
theorem circuit_succ_last {L : ℕ} (S : Fin (L + 1) → Edge n) (g : Fin (L + 1) → UG (Fin q × Fin q)) :
    circuit S g = embedGate (S (Fin.last L)) (g (Fin.last L) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) *
      circuit (fun i : Fin L => S i.castSucc) (fun i : Fin L => g i.castSucc) := by
  have e : (Fin.snoc (fun i : Fin L => g i.castSucc) (g (Fin.last L)) : Fin (L + 1) → UG (Fin q × Fin q)) = g :=
    Fin.snoc_init_self g
  calc circuit S g =
      circuit S (Fin.snoc (fun i : Fin L => g i.castSucc) (g (Fin.last L)) : Fin (L + 1) → UG (Fin q × Fin q)) := by
        rw [e]
    _ = _ := circuit_snoc S (fun i : Fin L => g i.castSucc) (g (Fin.last L))

private theorem embedGate_coe_mul (e : Edge n) (v u : UG (Fin q × Fin q)) :
    (embedGate e ((v * u : UG (Fin q × Fin q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
      Matrix (Reg n q) (Reg n q) ℂ) =
      embedGate e (v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) *
        embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :=
  (embedGate_mul (e := e) (v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)).symm

/-- Multiplying the gates on the left by `c` (all but the last one) and `w` (the last one). -/
private theorem circuit_snoc_mul {L : ℕ} (S : Fin (L + 1) → Edge n) (c : Fin L → UG (Fin q × Fin q))
    (w : UG (Fin q × Fin q)) (g : Fin (L + 1) → UG (Fin q × Fin q)) :
    circuit S ((Fin.snoc c w : Fin (L + 1) → UG (Fin q × Fin q)) * g) =
      (embedGate (S (Fin.last L)) (w : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) *
        embedGate (S (Fin.last L)) (g (Fin.last L) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
        circuit (fun i : Fin L => S i.castSucc) (c * fun i : Fin L => g i.castSucc) := by
  have h1 : ((Fin.snoc c w : Fin (L + 1) → UG (Fin q × Fin q)) * g) (Fin.last L) = w * g (Fin.last L) := by
    simp only [Pi.mul_apply, Fin.snoc_last]
  have h2 : (fun i : Fin L => ((Fin.snoc c w : Fin (L + 1) → UG (Fin q × Fin q)) * g) i.castSucc) =
      c * fun i : Fin L => g i.castSucc := by
    funext i
    simp only [Pi.mul_apply, Fin.snoc_castSucc]
  rw [circuit_succ_last S ((Fin.snoc c w : Fin (L + 1) → UG (Fin q × Fin q)) * g), h1, h2, embedGate_coe_mul]

/-- Multiplying the gates on the right by `w` (the first one) and `c` (all others). -/
private theorem circuit_mul_cons {L : ℕ} (S : Fin (L + 1) → Edge n) (c : Fin L → UG (Fin q × Fin q))
    (w : UG (Fin q × Fin q)) (g : Fin (L + 1) → UG (Fin q × Fin q)) :
    circuit S (g * (Fin.cons w c : Fin (L + 1) → UG (Fin q × Fin q))) =
      circuit (fun i : Fin L => S i.succ) ((fun i : Fin L => g i.succ) * c) *
        (embedGate (S 0) (g 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) *
          embedGate (S 0) (w : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) := by
  have h1 : (g * (Fin.cons w c : Fin (L + 1) → UG (Fin q × Fin q))) 0 = g 0 * w := by
    simp only [Pi.mul_apply, Fin.cons_zero]
  have h2 : (fun i : Fin L => (g * (Fin.cons w c : Fin (L + 1) → UG (Fin q × Fin q))) i.succ) =
      (fun i : Fin L => g i.succ) * c := by
    funext i
    simp only [Pi.mul_apply, Fin.cons_succ]
  rw [circuit_succ_first S (g * (Fin.cons w c : Fin (L + 1) → UG (Fin q × Fin q))), h1, h2, embedGate_coe_mul]

private theorem embedGate_coe_one (e : Edge n) :
    (embedGate e ((1 : UG (Fin q × Fin q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
      Matrix (Reg n q) (Reg n q) ℂ) = 1 :=
  Mixed.embedGate_one

/-- **The last gate that touches `k` absorbs a unitary on `k`** that acts after the circuit. -/
theorem exists_gates_mul_left (k : Fin n) (a : UG (Fin q)) : ∀ {L : ℕ} (S : Fin L → Edge n)
    (_ : ∃ i, (S i).1.1 = k ∨ (S i).1.2 = k), ∃ c : Fin L → UG (Fin q × Fin q), ∀ g : Fin L → UG (Fin q × Fin q),
      circuit S (c * g) = siteOp k (a : Matrix (Fin q) (Fin q) ℂ) * circuit S g
  | 0, _, h => by
    obtain ⟨i, _⟩ := h
    exact i.elim0
  | L + 1, S, h => by
    by_cases hl : (S (Fin.last L)).1.1 = k ∨ (S (Fin.last L)).1.2 = k
    · obtain ⟨w, hw⟩ := exists_gate_eq_siteOp (S (Fin.last L)) hl a
      refine ⟨(Fin.snoc (1 : Fin L → UG (Fin q × Fin q)) w : Fin (L + 1) → UG (Fin q × Fin q)), fun g => ?_⟩
      have h1 : (1 : Fin L → UG (Fin q × Fin q)) * (fun i : Fin L => g i.castSucc) = fun i : Fin L => g i.castSucc :=
        one_mul _
      refine (circuit_snoc_mul S 1 w g).trans ?_
      rw [h1, hw, circuit_succ_last S g, Matrix.mul_assoc]
    · have hS : ∃ i : Fin L, (S i.castSucc).1.1 = k ∨ (S i.castSucc).1.2 = k := by
        obtain ⟨i, hi⟩ := h
        exact Fin.lastCases (motive := fun i : Fin (L + 1) => ((S i).1.1 = k ∨ (S i).1.2 = k) →
          ∃ j : Fin L, (S j.castSucc).1.1 = k ∨ (S j.castSucc).1.2 = k)
          (fun h0 => absurd h0 hl) (fun j hj => ⟨j, hj⟩) i hi
      obtain ⟨c, hc⟩ := exists_gates_mul_left k a (fun i : Fin L => S i.castSucc) hS
      refine ⟨(Fin.snoc c 1 : Fin (L + 1) → UG (Fin q × Fin q)), fun g => ?_⟩
      have hcomm := siteOp_comm_embedGate (e := S (Fin.last L)) (z := k) (fun h0 => hl (Or.inl h0.symm))
        (fun h0 => hl (Or.inr h0.symm)) (a : Matrix (Fin q) (Fin q) ℂ)
        (g (Fin.last L) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
      refine (circuit_snoc_mul S c 1 g).trans ?_
      rw [embedGate_coe_one, Matrix.one_mul, hc, circuit_succ_last S g, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm]

/-- **The first gate that touches `k` absorbs a unitary on `k`** that acts before the circuit. -/
theorem exists_gates_mul_right (k : Fin n) (a : UG (Fin q)) : ∀ {L : ℕ} (S : Fin L → Edge n)
    (_ : ∃ i, (S i).1.1 = k ∨ (S i).1.2 = k), ∃ c : Fin L → UG (Fin q × Fin q), ∀ g : Fin L → UG (Fin q × Fin q),
      circuit S (g * c) = circuit S g * siteOp k (a : Matrix (Fin q) (Fin q) ℂ)
  | 0, _, h => by
    obtain ⟨i, _⟩ := h
    exact i.elim0
  | L + 1, S, h => by
    by_cases hl : (S 0).1.1 = k ∨ (S 0).1.2 = k
    · obtain ⟨w, hw⟩ := exists_gate_eq_siteOp (S 0) hl a
      refine ⟨(Fin.cons w (1 : Fin L → UG (Fin q × Fin q)) : Fin (L + 1) → UG (Fin q × Fin q)), fun g => ?_⟩
      have h1 : (fun i : Fin L => g i.succ) * (1 : Fin L → UG (Fin q × Fin q)) = fun i : Fin L => g i.succ :=
        mul_one _
      refine (circuit_mul_cons S 1 w g).trans ?_
      rw [h1, hw, circuit_succ_first S g, Matrix.mul_assoc]
    · have hS : ∃ i : Fin L, (S i.succ).1.1 = k ∨ (S i.succ).1.2 = k := by
        obtain ⟨i, hi⟩ := h
        exact Fin.cases (motive := fun i : Fin (L + 1) => ((S i).1.1 = k ∨ (S i).1.2 = k) →
          ∃ j : Fin L, (S j.succ).1.1 = k ∨ (S j.succ).1.2 = k)
          (fun h0 => absurd h0 hl) (fun j hj => ⟨j, hj⟩) i hi
      obtain ⟨c, hc⟩ := exists_gates_mul_right k a (fun i : Fin L => S i.succ) hS
      refine ⟨(Fin.cons 1 c : Fin (L + 1) → UG (Fin q × Fin q)), fun g => ?_⟩
      have hcomm := siteOp_comm_embedGate (e := S 0) (z := k) (fun h0 => hl (Or.inl h0.symm))
        (fun h0 => hl (Or.inr h0.symm)) (a : Matrix (Fin q) (Fin q) ℂ)
        (g 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
      refine (circuit_mul_cons S c 1 g).trans ?_
      rw [embedGate_coe_one, Matrix.mul_one, hc, circuit_succ_first S g, Matrix.mul_assoc, Matrix.mul_assoc, hcomm]

/-! ## The measure of the gates -/

section Translations

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G] [BorelSpace G]

private theorem measurable_mul_left (w : G) : Measurable fun U : G => w * U := by
  have h : Continuous fun U : G => w * U := continuous_const.mul continuous_id
  exact h.measurable

private theorem measurable_mul_right (w : G) : Measurable fun U : G => U * w := by
  have h : Continuous fun U : G => U * w := continuous_id.mul continuous_const
  exact h.measurable

/-- Left multiplication by `w`, as a measurable equivalence. -/
private def mulLeftEquiv (w : G) : G ≃ᵐ G where
  toFun U := w * U
  invFun U := w⁻¹ * U
  left_inv U := inv_mul_cancel_left w U
  right_inv U := mul_inv_cancel_left w U
  measurable_toFun := measurable_mul_left w
  measurable_invFun := measurable_mul_left w⁻¹

/-- Right multiplication by `w`, as a measurable equivalence. -/
private def mulRightEquiv (w : G) : G ≃ᵐ G where
  toFun U := U * w
  invFun U := U * w⁻¹
  left_inv U := mul_inv_cancel_right U w
  right_inv U := inv_mul_cancel_right U w
  measurable_toFun := measurable_mul_right w
  measurable_invFun := measurable_mul_right w⁻¹

end Translations

instance instIsMulLeftInvariantGateMeasure (q L : ℕ) : (gateMeasure q L).IsMulLeftInvariant := by
  unfold gateMeasure
  infer_instance

instance instIsMulRightInvariantGateMeasure (q L : ℕ) : (gateMeasure q L).IsMulRightInvariant := by
  unfold gateMeasure
  first
    | infer_instance
    | exact ⟨fun d => (Measure.pi_map_pi fun i => (measurable_mul_right (d i)).aemeasurable).trans
        (congrArg Measure.pi (funext fun i => Measure.IsMulRightInvariant.map_mul_right_eq_self (d i)))⟩

/-- If a map `ψ` of the circuit is the effect of a measure-preserving map `φ` of its gates, then `ψ` preserves the law of the
circuit. -/
private theorem map_circuitLaw_eq {L : ℕ} (S : Fin L → Edge n)
    {φ : (Fin L → UG (Fin q × Fin q)) → Fin L → UG (Fin q × Fin q)} {ψ : UG (Reg n q) → UG (Reg n q)}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hinv : (gateMeasure q L).map φ = gateMeasure q L)
    (h : ∀ g, circuitUnitary S (φ g) = ψ (circuitUnitary S g)) : (circuitLaw q S).map ψ = circuitLaw q S := by
  have hc : Measurable (circuitUnitary (q := q) S) := (continuous_circuitUnitary S).measurable
  have e : ψ ∘ circuitUnitary (q := q) S = circuitUnitary (q := q) S ∘ φ := funext fun g => (h g).symm
  calc (circuitLaw q S).map ψ = ((gateMeasure q L).map (circuitUnitary S)).map ψ := by rw [circuitLaw_eq_map]
    _ = (gateMeasure q L).map (ψ ∘ circuitUnitary S) := Measure.map_map hψ hc
    _ = (gateMeasure q L).map (circuitUnitary S ∘ φ) := by rw [e]
    _ = ((gateMeasure q L).map φ).map (circuitUnitary S) := (Measure.map_map hc hφ).symm
    _ = circuitLaw q S := by rw [hinv, circuitLaw_eq_map]

/-! ## Locally invariant ensembles -/

/-- The unitary `a` on the site `k`. -/
def siteU (k : Fin n) (a : UG (Fin q)) : UG (Reg n q) := ⟨siteOp k a, siteOp_mem_unitary k a⟩

/-- The law of `U` is that of `(siteU k a) U` and of `U (siteU k a)`, for every site `k` and every unitary `a`. -/
def LocallyInvariant (ν : Measure (UG (Reg n q))) : Prop :=
  ∀ (k : Fin n) (a : UG (Fin q)), ν.map (fun U => siteU k a * U) = ν ∧ ν.map (fun U => U * siteU k a) = ν

theorem LocallyInvariant.integral_mul_left {ν : Measure (UG (Reg n q))} (h : LocallyInvariant ν) (k : Fin n)
    (a : UG (Fin q)) (f : UG (Reg n q) → ℂ) : ∫ U, f (siteU k a * U) ∂ν = ∫ U, f U ∂ν := by
  have hm : MeasurePreserving (mulLeftEquiv (siteU k a)) ν ν :=
    ⟨(mulLeftEquiv (siteU k a)).measurable, (h k a).1⟩
  exact hm.integral_comp (mulLeftEquiv (siteU k a)).measurableEmbedding f

theorem LocallyInvariant.integral_mul_right {ν : Measure (UG (Reg n q))} (h : LocallyInvariant ν) (k : Fin n)
    (a : UG (Fin q)) (f : UG (Reg n q) → ℂ) : ∫ U, f (U * siteU k a) ∂ν = ∫ U, f U ∂ν := by
  have hm : MeasurePreserving (mulRightEquiv (siteU k a)) ν ν :=
    ⟨(mulRightEquiv (siteU k a)).measurable, (h k a).2⟩
  exact hm.integral_comp (mulRightEquiv (siteU k a)).measurableEmbedding f

theorem locallyInvariant_haar : LocallyInvariant (haar (Reg n q)) := by
  intro k a
  exact ⟨Measure.IsMulLeftInvariant.map_mul_left_eq_self (siteU k a),
    Measure.IsMulRightInvariant.map_mul_right_eq_self (siteU k a)⟩

/-- A global phase, as a unitary. -/
def phaseU (ι : Type) [Fintype ι] [DecidableEq ι] (ζ : ℂ) (hζ : star ζ * ζ = 1) : UG ι :=
  ⟨ζ • (1 : Matrix ι ι ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, mul_comm, hζ, one_smul]⟩

theorem LocallyInvariant.integral_phase {ν : Measure (UG (Reg n q))} (h : LocallyInvariant ν) (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : star ζ * ζ = 1) (f : UG (Reg n q) → ℂ) : ∫ U, f (phaseU (Reg n q) ζ hζ * U) ∂ν = ∫ U, f U ∂ν := by
  have e : phaseU (Reg n q) ζ hζ = siteU (⟨0, by omega⟩ : Fin n) (phaseU (Fin q) ζ hζ) := by
    refine Subtype.ext ?_
    show ζ • (1 : Matrix (Reg n q) (Reg n q) ℂ) =
      siteOp (⟨0, by omega⟩ : Fin n) (ζ • (1 : Matrix (Fin q) (Fin q) ℂ))
    rw [siteOp_smul, siteOp_one]
  rw [e]
  exact h.integral_mul_left _ _ f

/-- A circuit that touches every site is locally invariant. -/
theorem locallyInvariant_circuitLaw {L : ℕ} (S : Fin L → Edge n) (hS : EveryTouched S) :
    LocallyInvariant (circuitLaw q S) := by
  intro k a
  obtain ⟨c, hc⟩ := exists_gates_mul_left k a S (hS k)
  obtain ⟨d, hd⟩ := exists_gates_mul_right k a S (hS k)
  constructor
  · exact map_circuitLaw_eq S (φ := fun g => c * g) (ψ := fun U => siteU k a * U) (measurable_mul_left c)
      (measurable_mul_left (siteU k a)) (Measure.IsMulLeftInvariant.map_mul_left_eq_self c) fun g => Subtype.ext (hc g)
  · exact map_circuitLaw_eq S (φ := fun g => g * d) (ψ := fun U => U * siteU k a) (measurable_mul_right d)
      (measurable_mul_right (siteU k a)) (Measure.IsMulRightInvariant.map_mul_right_eq_self d)
      fun g => Subtype.ext (hd g)

/-- A map that preserves the law of every schedule of `X` preserves the law of `X`. -/
private theorem map_scheduleLaw_eq (X : RandomSchedule n) {ψ : UG (Reg n q) → UG (Reg n q)} (hψ : Measurable ψ)
    (h : ∀ ω, X.prob ω ≠ 0 → (circuitLaw q (X.sched ω).get).map ψ = circuitLaw q (X.sched ω).get) :
    (scheduleLaw q X).map ψ = scheduleLaw q X := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hψ hs]
  simp only [scheduleLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h0 : X.prob ω = 0
  · rw [h0, ENNReal.ofReal_zero, zero_mul, zero_mul]
  · have h1 : circuitLaw q (X.sched ω).get (ψ ⁻¹' s) = circuitLaw q (X.sched ω).get s := by
      calc circuitLaw q (X.sched ω).get (ψ ⁻¹' s) = (circuitLaw q (X.sched ω).get).map ψ s :=
            (Measure.map_apply hψ hs).symm
        _ = circuitLaw q (X.sched ω).get s := by rw [h ω h0]
    rw [h1]

theorem locallyInvariant_scheduleLaw (X : RandomSchedule n) (hX : ∀ ω, X.prob ω ≠ 0 → EveryTouched (X.sched ω).get) :
    LocallyInvariant (scheduleLaw q X) := by
  intro k a
  constructor
  · exact map_scheduleLaw_eq X (ψ := fun U => siteU k a * U) (measurable_mul_left (siteU k a))
      fun ω hω => (locallyInvariant_circuitLaw (X.sched ω).get (hX ω hω) k a).1
  · exact map_scheduleLaw_eq X (ψ := fun U => U * siteU k a) (measurable_mul_right (siteU k a))
      fun ω hω => (locallyInvariant_circuitLaw (X.sched ω).get (hX ω hω) k a).2

end ApproxDesign
