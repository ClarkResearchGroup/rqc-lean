import StrongKDesign.Witness.PairWeight
import StrongKDesign.Tools.BellDefect.Crossing
import StrongKDesign.SweepSharp.ColourAtoms

/-!
# Single-site Bell tests

The pair projectors `Ω_{ij,x}` (`latPair α {x} i j`) of one site act on the two coordinates `(forward i, x)` and
`(conjugate j, x)`. Two of them commute as soon as their coordinate pairs are disjoint (`latPair_single_comm`), and
`Ω_{ij,A} = ∏_{x ∈ A} Ω_{ij,x}`. `pairLift α i j` is the embedding of the operators of the copies `i, j`.

## Main results

* `latPair_single_mul_apply`, **`latPair_single_comm`**;
* `pairLift`, `latPair_eq_pairLift`, `pairLift_injective`;
* `trace_regionEpr`, `trace_regionEpr_mul_eprOp`, `latPair_univ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.SweepColour

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' : ℕ}

/-! ## The embedding of the copies `i`, `j` -/

section Lift

variable (α : Type) [Fintype α] [DecidableEq α]

/-- An operator on the forward copy `i` and the conjugate copy `j`, with the identity on everything else. -/
def pairLift (i : Fin (r + 1)) (j : Fin (r' + 1)) (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  (M ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)).submatrix (pairSplit α i j) (pairSplit α i j)

variable (i : Fin (r + 1)) (j : Fin (r' + 1))

omit [Fintype α] in
theorem latPair_eq_pairLift (B : Finset (Fin n)) :
    latPair (q := q) α B i j = pairLift α i j (regionEpr B) := rfl

omit [Fintype α] in
theorem globalPair_eq_pairLift :
    globalPair (n := n) (q := q) α i j =
      pairLift α i j ((Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q)) := rfl

theorem pairLift_mul (M N : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    pairLift α i j (M * N) = pairLift α i j M * pairLift α i j N := by
  unfold pairLift
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype α] in
theorem pairLift_one : pairLift α i j (1 : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) = 1 := by
  classical
  unfold pairLift
  rw [one_kronecker_one]
  convert submatrix_one_equiv (α := ℂ) (pairSplit (n := n) (q := q) (r := r) (r' := r') α i j)

omit [Fintype α] in
theorem pairLift_add (M N : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    pairLift α i j (M + N) = pairLift α i j M + pairLift α i j N := by
  unfold pairLift
  rw [add_kronecker, submatrix_add]
  rfl

omit [Fintype α] in
theorem pairLift_sub (M N : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    pairLift α i j (M - N) = pairLift α i j M - pairLift α i j N := by
  rw [eq_sub_iff_add_eq, ← pairLift_add, sub_add_cancel]

omit [Fintype α] in
theorem pairLift_zero : pairLift α i j (0 : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) = 0 := by
  unfold pairLift
  rw [zero_kronecker]
  rfl

omit [Fintype α] in
theorem pairLift_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    pairLift α i j (∑ t ∈ s, M t) = ∑ t ∈ s, pairLift α i j (M t) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pairLift_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairLift_add, ih]

omit [Fintype α] in
theorem conjTranspose_pairLift (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    (pairLift α i j M)ᴴ = pairLift α i j Mᴴ := by
  unfold pairLift
  rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

omit [Fintype α] in
theorem pairLift_injective [Nonempty (PReg n q r r' × α)] :
    Function.Injective (pairLift (n := n) (q := q) α i j) := by
  intro M N h
  obtain ⟨c⟩ := (inferInstance : Nonempty (PReg n q r r' × α))
  ext a b
  have h' := congrFun (congrFun h ((pairSplit α i j).symm (a, c))) ((pairSplit α i j).symm (b, c))
  simpa [pairLift, kroneckerMap_apply] using h'

/-- A projection upstairs comes from a projection on the two copies. -/
theorem isProj_of_pairLift [Nonempty (PReg n q r r' × α)] {M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ}
    (h : IsProj (pairLift α i j M)) : IsProj M := by
  refine ⟨pairLift_injective α i j ?_, pairLift_injective α i j ?_⟩
  · rw [← conjTranspose_pairLift]; exact h.1
  · rw [pairLift_mul]; exact h.2

end Lift

/-! ## Commutation of single-site tests -/

section Comm

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Set the two coordinates `(forward i, x)` and `(conjugate j, x)` to the value `c`. -/
def setPair (i : Fin (r + 1)) (j : Fin (r' + 1)) (x : Fin n) (c : Fin q)
    (z : PReg n q (r + 1) (r' + 1) × α) : PReg n q (r + 1) (r' + 1) × α :=
  ((Function.update z.1.1 i (Function.update (z.1.1 i) x c),
    Function.update z.1.2 j (Function.update (z.1.2 j) x c)), z.2)

omit [Fintype α] [DecidableEq α] in
theorem setPair_fst_apply (i : Fin (r + 1)) (j : Fin (r' + 1)) (x : Fin n) (c : Fin q)
    (z : PReg n q (r + 1) (r' + 1) × α) (m : Fin (r + 1)) (t : Fin n) :
    (setPair i j x c z).1.1 m t = if m = i ∧ t = x then c else z.1.1 m t := by
  simp only [setPair, Function.update_apply]
  by_cases hm : m = i
  · subst hm
    simp [Function.update_apply]
  · simp [hm]

omit [Fintype α] [DecidableEq α] in
theorem setPair_snd_apply (i : Fin (r + 1)) (j : Fin (r' + 1)) (x : Fin n) (c : Fin q)
    (z : PReg n q (r + 1) (r' + 1) × α) (l : Fin (r' + 1)) (t : Fin n) :
    (setPair i j x c z).1.2 l t = if l = j ∧ t = x then c else z.1.2 l t := by
  simp only [setPair, Function.update_apply]
  by_cases hl : l = j
  · subst hl
    simp [Function.update_apply]
  · simp [hl]

omit [Fintype α] [DecidableEq α] in
theorem pairOn_single_iff (i : Fin (r + 1)) (j : Fin (r' + 1)) (x : Fin n) (z w : PReg n q (r + 1) (r' + 1) × α) :
    (PairOn {x} i j z w ∧ AgreeOffP (r + 1) (r' + 1) α {x} z w) ↔
      z.1.1 i x = z.1.2 j x ∧ ∃ c, setPair i j x c z = w := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, a1, a2, a3⟩
    refine ⟨h1 x (Finset.mem_singleton_self x), w.1.1 i x, ?_⟩
    refine Prod.ext (Prod.ext (funext fun m => funext fun t => ?_) (funext fun l => funext fun t => ?_)) a3
    · rw [setPair_fst_apply]
      split_ifs with h
      · rw [h.1, h.2]
      · by_cases ht : t = x
        · exact h3 m (fun hm => h ⟨hm, ht⟩) t (Finset.mem_singleton.2 ht)
        · exact a1 m t (by simpa using ht)
    · rw [setPair_snd_apply]
      split_ifs with h
      · rw [h.1, h.2]; exact h2 x (Finset.mem_singleton_self x)
      · by_cases ht : t = x
        · exact h4 l (fun hl => h ⟨hl, ht⟩) t (Finset.mem_singleton.2 ht)
        · exact a2 l t (by simpa using ht)
  · rintro ⟨h, c, rfl⟩
    refine ⟨⟨fun t ht => ?_, fun t ht => ?_, fun m hm t _ => ?_, fun l hl t _ => ?_⟩, fun m t ht => ?_,
      fun l t ht => ?_, rfl⟩
    · rw [Finset.mem_singleton.1 ht]; exact h
    · rw [setPair_fst_apply, setPair_snd_apply, Finset.mem_singleton.1 ht]; simp
    · rw [setPair_fst_apply, ite_eq_right (fun h => hm h.1)]
    · rw [setPair_snd_apply, ite_eq_right (fun h => hl h.1)]
    · rw [setPair_fst_apply, ite_eq_right (fun h => ht (Finset.mem_singleton.2 h.2))]
    · rw [setPair_snd_apply, ite_eq_right (fun h => ht (Finset.mem_singleton.2 h.2))]

theorem latPair_single_mul_apply (hq : 1 ≤ q) (i : Fin (r + 1)) (j : Fin (r' + 1)) (x : Fin n)
    (M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)
    (z z' : PReg n q (r + 1) (r' + 1) × α) :
    (latPair (q := q) α {x} i j * M) z z' =
      if z.1.1 i x = z.1.2 j x then (q : ℂ)⁻¹ * ∑ c : Fin q, M (setPair i j x c z) z' else 0 := by
  have hinj : Function.Injective fun c : Fin q => setPair i j x c z := by
    intro c d h
    have h' := congrFun (congrFun (congrArg (fun w => w.1.1) h) i) x
    simpa [setPair_fst_apply] using h'
  have e : ∀ w, latPair (q := q) α {x} i j z w =
      if z.1.1 i x = z.1.2 j x ∧ w ∈ Finset.univ.image (fun c : Fin q => setPair i j x c z) then (q : ℂ)⁻¹
      else 0 := by
    intro w
    rw [latPair_apply_pairOn hq, Finset.card_singleton, pow_one]
    refine if_congr ((pairOn_single_iff i j x z w).trans (and_congr Iff.rfl ?_)) rfl rfl
    simp
  rw [Matrix.mul_apply]
  simp_rw [e, ite_and, ite_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image (fun a _ b _ h => hinj h), Finset.mul_sum]
  · exact Finset.sum_const_zero

omit [Fintype α] [DecidableEq α] in
theorem setPair_comm {i i' : Fin (r + 1)} {j j' : Fin (r' + 1)} {x y : Fin n} (h : x ≠ y ∨ (i ≠ i' ∧ j ≠ j'))
    (c d : Fin q) (z : PReg n q (r + 1) (r' + 1) × α) :
    setPair i' j' y d (setPair i j x c z) = setPair i j x c (setPair i' j' y d z) := by
  refine Prod.ext (Prod.ext (funext fun m => funext fun t => ?_) (funext fun l => funext fun t => ?_)) rfl
  · simp only [setPair_fst_apply]
    split_ifs with h1 h2 <;> try rfl
    exfalso
    rcases h with h | h
    · exact h (h2.2.symm.trans h1.2)
    · exact h.1 (h2.1.symm.trans h1.1)
  · simp only [setPair_snd_apply]
    split_ifs with h1 h2 <;> try rfl
    exfalso
    rcases h with h | h
    · exact h (h2.2.symm.trans h1.2)
    · exact h.2 (h2.1.symm.trans h1.1)

/-- **Single-site Bell tests on disjoint coordinates commute.** -/
theorem latPair_single_comm (hq : 1 ≤ q) {i i' : Fin (r + 1)} {j j' : Fin (r' + 1)} {x y : Fin n}
    (h : x ≠ y ∨ (i ≠ i' ∧ j ≠ j')) :
    latPair (q := q) α {x} i j * latPair α {y} i' j' = latPair α {y} i' j' * latPair α {x} i j := by
  have key : ∀ (i i' : Fin (r + 1)) (j j' : Fin (r' + 1)) (x y : Fin n), (x ≠ y ∨ (i ≠ i' ∧ j ≠ j')) →
      ∀ z z' : PReg n q (r + 1) (r' + 1) × α, (latPair (q := q) α {x} i j *
        (latPair α {y} i' j' : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)) z z' =
        if z.1.1 i x = z.1.2 j x ∧ z.1.1 i' y = z.1.2 j' y then
          (q : ℂ)⁻¹ * ((q : ℂ)⁻¹ * ∑ c, ∑ d, (1 : Matrix (PReg n q (r + 1) (r' + 1) × α)
            (PReg n q (r + 1) (r' + 1) × α) ℂ) (setPair i' j' y d (setPair i j x c z)) z')
        else 0 := by
    intro i i' j j' x y h z z'
    rw [latPair_single_mul_apply hq, ite_and]
    refine if_congr Iff.rfl ?_ rfl
    have hc : ∀ c, latPair (q := q) α {y} i' j' (setPair i j x c z) z' =
        if z.1.1 i' y = z.1.2 j' y then (q : ℂ)⁻¹ * ∑ d, (1 : Matrix (PReg n q (r + 1) (r' + 1) × α)
          (PReg n q (r + 1) (r' + 1) × α) ℂ) (setPair i' j' y d (setPair i j x c z)) z' else 0 := by
      intro c
      have h1 := latPair_single_mul_apply hq i' j' y (1 : Matrix (PReg n q (r + 1) (r' + 1) × α)
        (PReg n q (r + 1) (r' + 1) × α) ℂ) (setPair i j x c z) z'
      rw [Matrix.mul_one] at h1
      have e1 : (setPair i j x c z).1.1 i' y = z.1.1 i' y := by
        rw [setPair_fst_apply, ite_eq_right]
        rintro ⟨a, b⟩
        rcases h with h | h
        · exact h b.symm
        · exact h.1 a.symm
      have e2 : (setPair i j x c z).1.2 j' y = z.1.2 j' y := by
        rw [setPair_snd_apply, ite_eq_right]
        rintro ⟨a, b⟩
        rcases h with h | h
        · exact h b.symm
        · exact h.2 a.symm
      rw [h1, e1, e2]
    simp_rw [hc]
    split_ifs with h2
    · rw [← Finset.mul_sum, ← mul_assoc]
      try rfl
    · simp
  have h' : y ≠ x ∨ (i' ≠ i ∧ j' ≠ j) := h.imp Ne.symm fun h => ⟨h.1.symm, h.2.symm⟩
  ext z z'
  rw [key i i' j j' x y h, key i' i j' j y x h']
  refine if_congr and_comm ?_ rfl
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by rw [setPair_comm h]

end Comm

/-! ## Traces of the region projectors -/

section Traces

theorem card_reg_compl (B : Finset (Fin n)) : Fintype.card ({s // s ∉ B} → Fin q) = q ^ (n - B.card) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

theorem trace_regionEpr (hq : 1 ≤ q) (B : Finset (Fin n)) :
    (regionEpr (q := q) B).trace = ((q : ℂ) ^ (n - B.card)) ^ 2 := by
  have h0 : (Fintype.card ({s // s ∈ B} → Fin q) : ℂ) ≠ 0 := by exact_mod_cast (card_region_pos hq B).ne'
  rw [regionEpr, trace_smul, Rqc.trace_splitEprOp, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h0, one_mul,
    card_reg_compl]
  push_cast
  rfl

theorem trace_regionEpr_mul_eprOp (hq : 1 ≤ q) (B : Finset (Fin n)) :
    (regionEpr (q := q) B * ((Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q))).trace = 1 := by
  have h0 : (Fintype.card ({s // s ∈ B} → Fin q) : ℂ) ≠ 0 := by exact_mod_cast (card_region_pos hq B).ne'
  have hD : (Fintype.card (Reg n q) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (Reg n q) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
    exact_mod_cast this.ne'
  have hcard : (Fintype.card (Reg n q) : ℂ) =
      (Fintype.card ({s // s ∈ B} → Fin q) : ℂ) * (Fintype.card ({s // s ∉ B} → Fin q) : ℂ) := by
    rw [Fintype.card_congr (pairRegionSplit (q := q) B), Fintype.card_prod]
    push_cast; rfl
  rw [regionEpr, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, Rqc.trace_splitEprOp_mul_eprOp,
    smul_eq_mul, smul_eq_mul, hcard]
  rw [hcard] at hD
  have h1 := left_ne_zero_of_mul hD
  have h2 := right_ne_zero_of_mul hD
  field_simp

theorem regionEpr_univ :
    regionEpr (n := n) (q := q) Finset.univ = (Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [regionEpr_apply, Matrix.smul_apply, Rqc.eprOp_apply]
  simp [funext_iff, Reg]

theorem latPair_univ {α : Type} [DecidableEq α] (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (n := n) (q := q) α Finset.univ i j = globalPair α i j := by
  rw [latPair_eq_pairLift, globalPair_eq_pairLift, regionEpr_univ]

end Traces

end StrongKDesign.SweepColour

end
