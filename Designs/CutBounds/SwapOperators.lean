import Designs.CutBounds.WallOperator
import Designs.Graphs.EdgeWeight
import Designs.Model.Sanity
import Designs.KCopies.Step6DefectShrinks.Scaled
import Designs.CutBounds.SignChain

/-!
# Swap operators under random gates and under Haar

Quantum input of `cut_lower_of_parErrLe` (`OneCut.lean`) and `manyCuts_lower` (`ManyCuts.lean`). On two copies of
the register (sector `(2, 0)`), `wallOp Bᶜ` is the swap of the two copies of the sites of `B`.

## Main results

* `gateCE_wallOp_cross`: a Haar gate on an edge `xy` that crosses the cut maps `wallOp S` to
  `q/(q²+1) · (wallOp (S ∪ {x, y}) + wallOp (S \ {x, y}))`.
* `trace_wallOp_avgGateCEw`: the mean of `wallOp Bᶜ` after one random gate is `Qe` of the means before it, with
  `λ = 2q/(q²+1)`.
* `trace_wallOp_annChanW`: after `T` gates on an input with all means `1`, the mean of `wallOp Bᶜ` is `(Qe^T 1) B`.
* `trace_wallOp_haarCE`: under Haar it is `(q^|B| + q^(n−|B|))/(q^n + 1)`.
* `trace_wallOp_zero`: all means are `1` on the input `|0…0⟩` (`zeroTwo`).
-/

open Matrix StrongDesign
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

variable {n q : ℕ}

/-! ## Operators on the two copies of the endpoints of an edge -/

/-- The values of the copy `i` on the endpoints of `e`. -/
def pairVal (e : Edge n) (a : Two n q) (i : Fin 2) : Fin q × Fin q := (a.1.1 i e.1.1, a.1.1 i e.1.2)

/-- An operator on the two copies of the endpoints of `e`, tensor the identity on the other sites. -/
def pairJ (e : Edge n) (A : Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ) :
    Matrix (Two n q) (Two n q) ℂ :=
  Matrix.of fun a b =>
    if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 0 k = b.1.1 0 k then
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 1 k = b.1.1 1 k then
        A (pairVal e a 0, pairVal e a 1) (pairVal e b 0, pairVal e b 1) else 0 else 0

theorem pairJ_add (e : Edge n) (A B : Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ) :
    pairJ e (A + B) = pairJ e A + pairJ e B := by
  ext a b
  simp only [pairJ, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem pairJ_smul (e : Edge n) (c : ℂ)
    (A : Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ) :
    pairJ e (c • A) = c • pairJ e A := by
  ext a b
  simp only [pairJ, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem conjTranspose_pairJ (e : Edge n)
    (A : Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ) :
    (pairJ e A)ᴴ = pairJ e Aᴴ := by
  ext a b
  simp only [pairJ, Matrix.of_apply, conjTranspose_apply, eq_comm (a := b.1.1 _ _)]
  split_ifs <;> simp

theorem sum_two (f : Reg n q → Reg n q → ℂ) :
    ∑ c : Two n q, f (c.1.1 0) (c.1.1 1) = ∑ a, ∑ b, f a b := by
  rw [← (pairE n q).sum_comp, Fintype.sum_prod_type]
  rfl

theorem pairJ_mul (e : Edge n)
    (A B : Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ) :
    pairJ e A * pairJ e B = pairJ e (A * B) := by
  ext a b
  rw [Matrix.mul_apply]
  refine (sum_two fun c d =>
    (if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 0 k = c k then
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 1 k = d k then
        A (pairVal e a 0, pairVal e a 1) ((c e.1.1, c e.1.2), (d e.1.1, d e.1.2)) else 0 else 0) *
    (if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → c k = b.1.1 0 k then
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → d k = b.1.1 1 k then
        B ((c e.1.1, c e.1.2), (d e.1.1, d e.1.2)) (pairVal e b 0, pairVal e b 1) else 0 else 0)).trans ?_
  simp only [ite_mul, zero_mul, pairJ, Matrix.of_apply]
  have hirr : ∀ (P : Prop) [Decidable P] (f : Reg n q → ℂ),
      ∑ d, (if P then f d else 0) = if P then ∑ d, f d else 0 := by
    intro P _ f
    split_ifs <;> simp
  simp only [hirr]
  rw [sum_agree_off (e := e) (a.1.1 0)]
  simp only [sum_agree_off (e := e) (a.1.1 1), agree_upd_iff, upd_fst, upd_snd]
  by_cases h0 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 0 k = b.1.1 0 k
  · by_cases h1 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 1 k = b.1.1 1 k
    · simp only [ite_eq_left h0, ite_eq_left h1, Matrix.mul_apply]
      exact (Fintype.sum_prod_type fun p : (Fin q × Fin q) × (Fin q × Fin q) =>
        A (pairVal e a 0, pairVal e a 1) p * B p (pairVal e b 0, pairVal e b 1)).symm
    · simp only [ite_eq_right h1, ite_self, mul_zero, Finset.sum_const_zero]
  · simp only [ite_eq_right h0, mul_zero, Finset.sum_const_zero]

/-- Two copies of a gate. -/
theorem parRepA_gateRep_eq_pairJ (e : Edge n) (u : UG (Fin q × Fin q)) :
    (parRepA 2 0 Unit (gateRep e u) : Matrix (Two n q) (Two n q) ℂ) =
      pairJ e ((u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ⊗ₖ (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) := by
  ext a b
  rw [parRepA_two_apply, coe_gateRep, embedGate_apply, embedGate_apply, pairJ, Matrix.of_apply]
  split_ifs <;> simp [pairVal]

/-- The gate twirl of an operator on the endpoints is the Haar twirl on `ℂ^{q²} ⊗ ℂ^{q²}`. -/
theorem gateCE_pairJ (hq : 2 ≤ q) (e : Edge n)
    (A : Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ) :
    gateCE 2 0 Unit e (pairJ e A) =
      ((A.trace - (Rqc.swapOp * A).trace / ((q : ℂ) ^ 2)) / (((q : ℂ) ^ 2) ^ 2 - 1)) •
          pairJ e (1 : Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ) +
        (((Rqc.swapOp * A).trace - A.trace / ((q : ℂ) ^ 2)) / (((q : ℂ) ^ 2) ^ 2 - 1)) • pairJ e Rqc.swapOp := by
  have hc : 2 ≤ Fintype.card (Fin q × Fin q) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  have hcast : (Fintype.card (Fin q × Fin q) : ℂ) = (q : ℂ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h := Rqc.twirl2_operatorι hc A
  rw [hcast] at h
  rw [← pairJ_smul, ← pairJ_smul, ← pairJ_add, ← h]
  ext a b
  rw [gateCE, Rqc.groupTwirl_apply, Rqc.mint, Matrix.of_apply]
  have h1 : ∀ u : UG (Fin q × Fin q),
      (((parRepA (n := n) 2 0 Unit).comp (gateRep e) u : Matrix (Two n q) (Two n q) ℂ) * pairJ e A *
        ((parRepA (n := n) 2 0 Unit).comp (gateRep e) u : Matrix (Two n q) (Two n q) ℂ)ᴴ) =
      pairJ e (((u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ⊗ₖ (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * A *
        ((u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ⊗ₖ (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))ᴴ) := by
    intro u
    change (parRepA 2 0 Unit (gateRep e u) : Matrix (Two n q) (Two n q) ℂ) * pairJ e A *
      (parRepA 2 0 Unit (gateRep e u) : Matrix (Two n q) (Two n q) ℂ)ᴴ = _
    rw [parRepA_gateRep_eq_pairJ, conjTranspose_pairJ, pairJ_mul, pairJ_mul]
  simp only [h1]
  simp only [pairJ, Matrix.of_apply]
  split_ifs
  · rfl
  · exact MeasureTheory.integral_zero _ _
  · exact MeasureTheory.integral_zero _ _

/-! ## The gate twirl of a swap that crosses the cut -/

/-- `wallPerm S` on the endpoints of `e`. -/
def pairPerm (e : Edge n) (S : Finset (Fin n)) (a : (Fin q × Fin q) × (Fin q × Fin q)) :
    (Fin q × Fin q) × (Fin q × Fin q) :=
  ((if e.1.1 ∈ S then a.1.1 else a.2.1, if e.1.2 ∈ S then a.1.2 else a.2.2),
    (if e.1.1 ∈ S then a.2.1 else a.1.1, if e.1.2 ∈ S then a.2.2 else a.1.2))

/-- `wallOp S` on the endpoints of `e`. -/
def pairWall (e : Edge n) (S : Finset (Fin n)) :
    Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ :=
  Matrix.of fun a b => if b = pairPerm e S a then 1 else 0

theorem eq_wallPerm_iff_pair (e : Edge n) (S : Finset (Fin n)) (a b : Two n q) :
    b = wallPerm S a ↔
      (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 0 k = (wallPerm (S ∪ {e.1.1, e.1.2}) b).1.1 0 k) ∧
      (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 1 k = (wallPerm (S ∪ {e.1.1, e.1.2}) b).1.1 1 k) ∧
      (pairVal e (wallPerm (S ∪ {e.1.1, e.1.2}) b) 0, pairVal e (wallPerm (S ∪ {e.1.1, e.1.2}) b) 1) =
        pairPerm e S (pairVal e a 0, pairVal e a 1) := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  constructor
  · rintro rfl
    refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_, ?_⟩
    · by_cases hk : k ∈ S <;> simp [wallPerm, h1, h2, hk]
    · by_cases hk : k ∈ S <;> simp [wallPerm, h1, h2, hk]
    · simp [wallPerm, pairPerm, pairVal, r0, r1]
  · rintro ⟨h0, h1, h2⟩
    simp only [pairPerm, pairVal, wallPerm, Prod.mk.injEq, Finset.mem_union, Finset.mem_insert, true_or, or_true,
      Finset.mem_singleton, ite_true] at h2
    refine Prod.ext (Prod.ext ?_ (funext fun i => i.elim0)) rfl
    funext i k
    by_cases hx : k = e.1.1
    · subst hx
      fin_cases i
      · exact h2.1.1
      · exact h2.2.1
    by_cases hy : k = e.1.2
    · subst hy
      fin_cases i
      · exact h2.1.2
      · exact h2.2.2
    have h0 := h0 k hx hy
    have h1 := h1 k hx hy
    by_cases hk : k ∈ S
    · fin_cases i <;> simp_all [wallPerm]
    · fin_cases i <;> simp_all [wallPerm]

theorem wallOp_eq_pairJ_mul (e : Edge n) (S : Finset (Fin n)) :
    wallOp (q := q) S = pairJ e (pairWall e S) * wallOp (S ∪ {e.1.1, e.1.2}) := by
  ext a b
  rw [mul_wallOp_apply, wallOp, Matrix.of_apply, pairJ, Matrix.of_apply, pairWall, Matrix.of_apply, ← ite_and,
    ← ite_and]
  exact if_congr (by rw [eq_wallPerm_iff_pair e S a b, and_assoc]) rfl rfl

theorem trace_pairWall (e : Edge n) {S : Finset (Fin n)} (he : IsConflict S e) :
    (pairWall (q := q) e S).trace = (q : ℂ) ^ 3 := by
  have h : ∀ a : (Fin q × Fin q) × (Fin q × Fin q), a = pairPerm e S a ↔
      (if e.1.1 ∈ S then a.1.2 = a.2.2 else a.1.1 = a.2.1) := by
    rintro ⟨⟨a, b⟩, c, d⟩
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [pairPerm, h1, h2, ite_true, ite_false, Prod.mk.injEq]
      exact ⟨fun h => h.1.2, fun h => ⟨⟨trivial, h⟩, trivial, h.symm⟩⟩
    · simp only [pairPerm, h1, h2, ite_true, ite_false, Prod.mk.injEq]
      exact ⟨fun h => h.1.1, fun h => ⟨⟨h, trivial⟩, h.symm, trivial⟩⟩
  simp only [Matrix.trace, Matrix.diag_apply, pairWall, Matrix.of_apply, h]
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, ite_true, Fintype.sum_prod_type]
    simp
    ring
  · simp only [h1, ite_false, Fintype.sum_prod_type]
    simp [apply_ite Finset.card]
    ring

theorem trace_swapOp_mul_pairWall (e : Edge n) {S : Finset (Fin n)} (he : IsConflict S e) :
    (Rqc.swapOp * pairWall (q := q) e S).trace = (q : ℂ) ^ 3 := by
  have h : ∀ a : (Fin q × Fin q) × (Fin q × Fin q), a = pairPerm e S (a.2, a.1) ↔
      (if e.1.1 ∈ S then a.1.1 = a.2.1 else a.1.2 = a.2.2) := by
    rintro ⟨⟨a, b⟩, c, d⟩
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [pairPerm, h1, h2, ite_true, ite_false, Prod.mk.injEq]
      exact ⟨fun h => h.1.1, fun h => ⟨⟨h, trivial⟩, h.symm, trivial⟩⟩
    · simp only [pairPerm, h1, h2, ite_true, ite_false, Prod.mk.injEq]
      exact ⟨fun h => h.1.2, fun h => ⟨⟨trivial, h⟩, trivial, h.symm⟩⟩
  simp only [Matrix.trace, Matrix.diag_apply, Rqc.twirl2op_swapOp_mul_apply, pairWall, Matrix.of_apply, h]
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, ite_true, Fintype.sum_prod_type]
    simp [apply_ite Finset.card]
    ring
  · simp only [h1, ite_false, Fintype.sum_prod_type]
    simp
    ring

theorem pairJ_one (e : Edge n) :
    pairJ e (1 : Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ) = 1 := by
  have h := parRepA_gateRep_eq_pairJ (n := n) (q := q) e 1
  rw [map_one, map_one] at h
  simpa using h.symm

theorem pairWall_sdiff (e : Edge n) (S : Finset (Fin n)) :
    pairWall (q := q) e (S \ {e.1.1, e.1.2}) = Rqc.swapOp := by
  ext a b
  rw [pairWall, Matrix.of_apply, Rqc.swapOp, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  simp only [pairPerm, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, not_true,
    and_false, ite_false]
  exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => Prod.ext h.2.symm h.1.symm⟩

/-- **A gate that crosses the cut.** -/
theorem gateCE_wallOp_cross (hq : 2 ≤ q) {S : Finset (Fin n)} {e : Edge n} (he : IsConflict S e) :
    gateCE 2 0 Unit e (wallOp (q := q) S) =
      ((q : ℂ) / ((q : ℂ) ^ 2 + 1)) • (wallOp (S ∪ {e.1.1, e.1.2}) + wallOp (S \ {e.1.1, e.1.2})) := by
  have hx : e.1.1 ∈ S ∪ {e.1.1, e.1.2} := by simp
  have hy : e.1.2 ∈ S ∪ {e.1.1, e.1.2} := by simp
  have hfix := gateCE_wallOp (q := q) (S ∪ {e.1.1, e.1.2}) e fun h => h.elim (fun h => h.2 hy) fun h => h.1 hx
  have h2 := wallOp_eq_pairJ_mul (q := q) e (S \ {e.1.1, e.1.2})
  rw [pairWall_sdiff, Finset.sdiff_union_self_eq_union] at h2
  have h3 := (isCondExp_gateCE (n := n) (q := q) 2 0 Unit e).mul_right (pairJ e (pairWall e S))
    (wallOp (S ∪ {e.1.1, e.1.2}))
  rw [hfix, ← wallOp_eq_pairJ_mul, gateCE_pairJ hq, trace_pairWall e he, trace_swapOp_mul_pairWall e he, pairJ_one]
    at h3
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq1 : (q : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast (show q ^ 2 + 1 ≠ 0 by omega)
  have hq2 : (q : ℂ) ^ 2 - 1 ≠ 0 := Rqc.natCast_sq_sub_one_ne_zero hq
  have hq3 : ((q : ℂ) ^ 2) ^ 2 - 1 ≠ 0 := by
    rw [show ((q : ℂ) ^ 2) ^ 2 - 1 = ((q : ℂ) ^ 2 + 1) * ((q : ℂ) ^ 2 - 1) by ring]
    exact mul_ne_zero hq1 hq2
  have hc : ((q : ℂ) ^ 3 - (q : ℂ) ^ 3 / (q : ℂ) ^ 2) / (((q : ℂ) ^ 2) ^ 2 - 1) = (q : ℂ) / ((q : ℂ) ^ 2 + 1) := by
    rw [div_eq_div_iff hq3 hq1]
    field_simp
    ring
  rw [h3, hc, h2, ← smul_add, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]

/-! ## Means after random gates -/

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem trace_mul_gateCE_wallOp (hq : 2 ≤ q) (B : Finset (Fin n)) (e : Edge n)
    (X : Matrix (Two n q) (Two n q) ℂ) :
    (wallOp Bᶜ * gateCE 2 0 Unit e X).trace.re =
      if IsConflict B e then (q : ℝ) / ((q : ℝ) ^ 2 + 1) *
        ((wallOp (B \ {e.1.1, e.1.2})ᶜ * X).trace.re + (wallOp (B ∪ {e.1.1, e.1.2})ᶜ * X).trace.re)
      else (wallOp Bᶜ * X).trace.re := by
  have hiff : IsConflict Bᶜ e ↔ IsConflict B e := by
    simp only [IsConflict, Finset.mem_compl, not_not]
    tauto
  rw [← (isCondExp_gateCE (n := n) (q := q) 2 0 Unit e).trace_mul]
  split_ifs with h
  · have h1 : Bᶜ ∪ {e.1.1, e.1.2} = (B \ {e.1.1, e.1.2})ᶜ := by ext; simp; tauto
    have h2 : Bᶜ \ {e.1.1, e.1.2} = (B ∪ {e.1.1, e.1.2})ᶜ := by ext; simp; tauto
    rw [gateCE_wallOp_cross hq (hiff.2 h), h1, h2, Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add,
      ← Complex.add_re, smul_eq_mul, ← Complex.re_ofReal_mul]
    push_cast
    rfl
  · rw [gateCE_wallOp _ e fun h' => h (hiff.1 h')]

/-- The mean of a swap after one random gate. -/
theorem trace_wallOp_avgGateCEw (hq : 2 ≤ q) (hE : 0 < reE G) (B : Finset (Fin n))
    (X : Matrix (Two n q) (Two n q) ℂ) :
    (wallOp Bᶜ * avgGateCEw 2 0 Unit (reW G) X).trace.re =
      SetChain.Qe G (2 * q / ((q : ℝ) ^ 2 + 1)) (reE G) (fun A => (wallOp Aᶜ * X).trace.re) B := by
  set f : Finset (Fin n) → ℝ := fun A => (wallOp Aᶜ * X).trace.re with hf
  set F : Fin n × Fin n → ℝ := fun p => (q : ℝ) / ((q : ℝ) ^ 2 + 1) * (f (B.erase p.1) + f (insert p.2 B)) with hF
  have hEr : (reE G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hE.ne'
  have h1 : (wallOp Bᶜ * avgGateCEw 2 0 Unit (reW G) X).trace.re =
      ∑ e, reW G e * (wallOp Bᶜ * gateCE 2 0 Unit e X).trace.re := by
    rw [avgGateCEw_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have h2 : ∀ e : Edge n, reW G e * (wallOp Bᶜ * gateCE 2 0 Unit e X).trace.re =
      1 / (2 * (reE G : ℝ)) * ((if G.Adj e.1.1 e.1.2 then f B else 0) +
        (if e.1.1 ∈ B ∧ e.1.2 ∉ B ∧ G.Adj e.1.1 e.1.2 then F e.1 - f B else 0) +
        (if e.1.2 ∈ B ∧ e.1.1 ∉ B ∧ G.Adj e.1.1 e.1.2 then F (e.1.2, e.1.1) - f B else 0)) := by
    intro e
    have e1 : ∀ {x y : Fin n}, y ∉ B → B \ {x, y} = B.erase x := by
      intro x y hy
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · tauto
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun h => h.elim h1 fun h => hy (h ▸ h2)⟩
    have e2 : ∀ {x y : Fin n}, x ∈ B → B ∪ {x, y} = insert y B := by
      intro x y hx
      ext k
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        exacts [Or.inr h, Or.inr (h ▸ hx), Or.inl h]
      · tauto
    rw [trace_mul_gateCE_wallOp hq, reW]
    by_cases ha : G.Adj e.1.1 e.1.2
    · by_cases hx : e.1.1 ∈ B <;> by_cases hy : e.1.2 ∈ B
      · simp [IsConflict, hx, hy, ha, hf]
      · rw [e1 hy, e2 hx]
        simp [IsConflict, hx, hy, ha, hF, hf]
      · rw [Finset.pair_comm, e1 hx, e2 hy]
        simp [IsConflict, hx, hy, ha, hF, hf]
      · simp [IsConflict, hx, hy, ha, hf]
    · simp [ha]
  rw [h1, Finset.sum_congr rfl fun e _ => h2 e, sum_edge_bound, SetChain.Qe, Finset.sum_sub_distrib, hF,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- The mean of the wall operator after `T` gates; `wallOp Bᶜ` is the swap on the sites of `B`. -/
theorem trace_wallOp_annChanW (hq : 2 ≤ q) (hE : 0 < reE G) (B : Finset (Fin n)) (T : ℕ)
    (ρ₀ : Matrix (Two n q) (Two n q) ℂ) (hρ₀ : ∀ S : Finset (Fin n), (wallOp S * ρ₀).trace.re = 1) :
    (wallOp Bᶜ * annChanW 2 0 Unit (reW G) T ρ₀).trace.re =
      ((SetChain.Qe G (2 * q / ((q : ℝ) ^ 2 + 1)) (reE G))^[T] fun _ => 1) B := by
  induction T generalizing B with
  | zero => rw [annChanW_zero]; exact hρ₀ _
  | succ T ih =>
    rw [annChanW_succ, trace_wallOp_avgGateCEw hq hE, Function.iterate_succ_apply']
    congr 1
    funext A
    exact ih A

/-! ## Means under Haar -/

/-- The Haar mean of the swap on `b` sites. -/
def haarSwap (n q b : ℕ) : ℝ := ((q : ℝ) ^ b + (q : ℝ) ^ n / (q : ℝ) ^ b) / ((q : ℝ) ^ n + 1)

theorem haarCE_wallOp_empty : haarCE 2 0 Unit (wallOp (q := q) (∅ : Finset (Fin n))) = wallOp ∅ := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun U => ?_
  ext a b
  rw [wallOp_mul_apply, mul_wallOp_apply, parRepA_two_apply, parRepA_two_apply]
  simp [wallPerm, mul_comm]

theorem trace_wallOp_haarCE (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n))
    (ρ₀ : Matrix (Two n q) (Two n q) ℂ) (h1 : ρ₀.trace = 1) (h0 : (wallOp ∅ * ρ₀).trace = 1) :
    (wallOp Bᶜ * haarCE 2 0 Unit ρ₀).trace.re = haarSwap n q B.card := by
  have hE := isCondExp_haarCE (n := n) (q := q) 2 0 Unit
  obtain ⟨x, y, hxy⟩ := haarCE_two_mem_span hq hn (wallOp (q := q) Bᶜ)
  have hcB : B.card ≤ n := by simpa using Finset.card_le_univ B
  have hcc : Bᶜ.card = n - B.card := by rw [Finset.card_compl, Fintype.card_fin]
  have t1 := hE.trace (wallOp (q := q) Bᶜ)
  have t2 := hE.trace_mul_of_fixed haarCE_wallOp_empty (wallOp (q := q) Bᶜ)
  rw [hxy, trace_add, trace_smul, trace_smul, trace_one_two, trace_wallOp, trace_wallOp, Finset.card_empty, pow_zero,
    mul_one, smul_eq_mul, smul_eq_mul, hcc] at t1
  rw [hxy, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, wallOp_mul_self, wallOp_mul_empty,
    trace_add, trace_smul, trace_smul, trace_one_two, trace_wallOp, trace_wallOp, compl_compl, Finset.card_empty,
    pow_zero, mul_one, smul_eq_mul, smul_eq_mul] at t2
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hN : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ hq0
  have hN1 : (q : ℂ) ^ n + 1 ≠ 0 := by exact_mod_cast (show q ^ n + 1 ≠ 0 by omega)
  have hsub : (q : ℂ) ^ (n - B.card) = (q : ℂ) ^ n / (q : ℂ) ^ B.card := by
    rw [pow_sub₀ _ hq0 hcB, div_eq_mul_inv]
  have hsum : x + y = ((haarSwap n q B.card : ℝ) : ℂ) := by
    have h3 : (x + y) * ((q : ℂ) ^ n + 1) = (q : ℂ) ^ B.card + (q : ℂ) ^ n / (q : ℂ) ^ B.card := by
      apply mul_left_cancel₀ hN
      rw [← hsub]
      linear_combination t1 + t2
    rw [haarSwap]
    push_cast
    rw [eq_div_iff hN1, h3]
  rw [← hE.trace_mul, hxy, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, h1, h0, mul_one, mul_one, hsum, Complex.ofReal_re]

/-! ## The input `|0…0⟩` -/

section Zero

variable [NeZero q]

/-- `|0…0⟩` on both copies. -/
def zeroTwo (n q : ℕ) [NeZero q] : Two n q := siteE n q fun _ => (0, 0)

theorem wallPerm_zeroTwo (S : Finset (Fin n)) : wallPerm S (zeroTwo n q) = zeroTwo n q := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext i k
  by_cases h : k ∈ S <;> fin_cases i <;> simp [wallPerm, h, zeroTwo, siteE] <;> rfl

theorem trace_wallOp_zero (S : Finset (Fin n)) : (wallOp S * pure (zeroTwo n q)).trace = 1 := by
  rw [Matrix.trace, Finset.sum_eq_single (zeroTwo n q)]
  · rw [Matrix.diag_apply, wallOp_mul_apply, wallPerm_zeroTwo]
    simp [pure]
  · intro x _ hx
    rw [Matrix.diag_apply, wallOp_mul_apply]
    have h : wallPerm S x ≠ zeroTwo n q := fun h => hx (by
      rw [← wallPerm_wallPerm S x, h, wallPerm_zeroTwo])
    simp [pure, Matrix.diagonal_apply, h]
  · simp

end Zero

end StrongKDesign

end
