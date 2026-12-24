import PathGap.Twirl
import PathGap.ReductionStatement
import RqcLean.Haar.Weingarten.Casimir

/-!
# Contractions, the Casimir operator and the twirls

A linear map on operators that intertwines conjugation by two unitary representations also intertwines the two twirls
(`Rqc.map_groupTwirl`). This is applied to three maps: the contraction of a row index with a column index, the Casimir
operator, and the tensor product with the identity on one more copy.

## Main results

* `map_edgeTwirl`, `map_globalTwirl`: a linear map that intertwines conjugation by the tensor powers of every unitary
  commutes with the edge twirls and with the global twirl;
* `contract r s`: the contraction of the row index `r` with the column index `s`, from `t + 1` copies to `t` copies;
* **`contract_edgeTwirl`**: contractions commute with the edge twirls;
* `isTraceless_iff_contract`: an operator is traceless iff all its contractions vanish;
* `casimir_eq_casimir`: the Casimir operator of the statement file is the one of the core;
* **`casimir_edgeTwirl`**: the Casimir operator commutes with the edge twirls;
* `addCopy`: the tensor product with the identity on one more copy;
* **`threeSiteBound_of_succ`**: the three-site bound at order `t + 1` implies the one at order `t`.
-/

open Matrix MeasureTheory Rqc

noncomputable section

namespace PathGap

variable {n q t : ℕ}

/-! ## Intertwiners and twirls -/

/-- A linear map that intertwines conjugation by `V^{⊗t}` and by `V^{⊗t'}`, for all unitaries `V`, commutes with the
edge twirls. -/
theorem map_edgeTwirl {t' : ℕ} (T : Op n q t →ₗ[ℂ] Op n q t')
    (h : ∀ V : UG (Reg n q), ∀ X, T (tpowι t (V : Matrix (Reg n q) (Reg n q) ℂ) * X * (tpowι t (V : Matrix _ _ ℂ))ᴴ) =
      tpowι t' (V : Matrix (Reg n q) (Reg n q) ℂ) * T X * (tpowι t' (V : Matrix _ _ ℂ))ᴴ)
    (i : Fin (n - 1)) (X : Op n q t) : T (edgeTwirl q t i X) = edgeTwirl q t' i (T X) :=
  map_groupTwirl (haarι (Fin q × Fin q)) (π := (tpowRepι t (Reg n q)).comp (gateRep i))
    (σ := (tpowRepι t' (Reg n q)).comp (gateRep i)) T (fun u => h (gateRep i u)) X

/-- A linear map that intertwines conjugation by `V^{⊗t}` and by `V^{⊗t'}`, for all unitaries `V`, commutes with the
global twirl. -/
theorem map_globalTwirl {t' : ℕ} (T : Op n q t →ₗ[ℂ] Op n q t')
    (h : ∀ V : UG (Reg n q), ∀ X, T (tpowι t (V : Matrix (Reg n q) (Reg n q) ℂ) * X * (tpowι t (V : Matrix _ _ ℂ))ᴴ) =
      tpowι t' (V : Matrix (Reg n q) (Reg n q) ℂ) * T X * (tpowι t' (V : Matrix _ _ ℂ))ᴴ)
    (X : Op n q t) : T (globalTwirl q t n X) = globalTwirl q t' n (T X) :=
  map_groupTwirl (haarι (Reg n q)) (π := tpowRepι t (Reg n q)) (σ := tpowRepι t' (Reg n q)) T h X

/-! ## Contractions -/

/-- The contraction of the row index `r` with the column index `s`. -/
def contract (r s : Fin (t + 1)) : Op n q (t + 1) →ₗ[ℂ] Op n q t where
  toFun X := Matrix.of fun I J =>
    ∑ c, X (Fin.insertNth (α := fun _ => Reg n q) r c I) (Fin.insertNth (α := fun _ => Reg n q) s c J)
  map_add' X Y := by
    ext I J
    simp [Finset.sum_add_distrib]
  map_smul' a X := by
    ext I J
    simp [Finset.mul_sum]

/-- The entries of a contraction. -/
theorem contract_apply (r s : Fin (t + 1)) (X : Op n q (t + 1)) (I J : Fin t → Reg n q) :
    contract r s X I J =
      ∑ c, X (Fin.insertNth (α := fun _ => Reg n q) r c I) (Fin.insertNth (α := fun _ => Reg n q) s c J) := rfl

/-- Contractions intertwine conjugation by `V^{⊗(t+1)}` with conjugation by `V^{⊗t}`, for every unitary `V`. -/
theorem contract_conj (r s : Fin (t + 1)) (V : UG (Reg n q)) (X : Op n q (t + 1)) :
    contract r s (tpowι (t + 1) (V : Matrix (Reg n q) (Reg n q) ℂ) * X * (tpowι (t + 1) (V : Matrix _ _ ℂ))ᴴ) =
      tpowι t (V : Matrix (Reg n q) (Reg n q) ℂ) * contract r s X * (tpowι t (V : Matrix _ _ ℂ))ᴴ := by
  have hV : ∀ a b, ∑ c, (V : Matrix (Reg n q) (Reg n q) ℂ) c a * star ((V : Matrix (Reg n q) (Reg n q) ℂ) c b) =
      if b = a then 1 else 0 := fun a b => by
    have h := congrFun (congrFun (conjTranspose_mul_self_of_mem_unitaryGroup V.2) b) a
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hcomm : ∀ F : Reg n q → Reg n q → (Fin t → Reg n q) → Reg n q → (Fin t → Reg n q) → ℂ,
      ∑ c, ∑ a, ∑ K, ∑ b, ∑ L, F c a K b L = ∑ K, ∑ L, ∑ a, ∑ b, ∑ c, F c a K b L := fun F =>
    calc _ = ∑ a, ∑ K, ∑ b, ∑ L, ∑ c, F c a K b L := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ K, ∑ a, ∑ L, ∑ b, ∑ c, F c a K b L := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun K _ => Finset.sum_comm
  ext I J
  rw [contract_apply, conj_tpowι_apply]
  simp only [conj_tpowι_apply, contract_apply]
  calc _ = ∑ c, ∑ a, ∑ K, ∑ b, ∑ L, (V : Matrix (Reg n q) (Reg n q) ℂ) c a *
        star ((V : Matrix (Reg n q) (Reg n q) ℂ) c b) * (tpowι t (V : Matrix (Reg n q) (Reg n q) ℂ) I K *
          X (Fin.insertNth (α := fun _ => Reg n q) r a K) (Fin.insertNth (α := fun _ => Reg n q) s b L) *
          star (tpowι t (V : Matrix (Reg n q) (Reg n q) ℂ) J L)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [sum_insertNth r]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun K _ => ?_
        rw [sum_insertNth s]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun L _ => ?_
        rw [tpowι_insertNth, tpowι_insertNth, star_mul']
        ring
    _ = ∑ K, ∑ L, ∑ a, ∑ b, (∑ c, (V : Matrix (Reg n q) (Reg n q) ℂ) c a *
        star ((V : Matrix (Reg n q) (Reg n q) ℂ) c b)) * (tpowι t (V : Matrix (Reg n q) (Reg n q) ℂ) I K *
          X (Fin.insertNth (α := fun _ => Reg n q) r a K) (Fin.insertNth (α := fun _ => Reg n q) s b L) *
          star (tpowι t (V : Matrix (Reg n q) (Reg n q) ℂ) J L)) := by
        simp only [Finset.sum_mul]
        exact hcomm _
    _ = _ := by
        refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => ?_
        simp only [hV, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
          Finset.sum_mul]

/-- **Contractions commute with the edge twirls.** -/
theorem contract_edgeTwirl (r s : Fin (t + 1)) (i : Fin (n - 1)) (X : Op n q (t + 1)) :
    contract r s (edgeTwirl q (t + 1) i X) = edgeTwirl q t i (contract r s X) :=
  map_edgeTwirl (contract r s) (contract_conj r s) i X

/-- An operator on `t + 1` copies is traceless iff all its contractions vanish. -/
theorem isTraceless_iff_contract {X : Op n q (t + 1)} :
    Rqc.Weingarten.IsTraceless X ↔ ∀ r s, contract r s X = 0 := by
  constructor
  · intro h r s
    ext I J
    rw [contract_apply, Matrix.zero_apply]
    rcases isEmpty_or_nonempty (Reg n q) with _ | ⟨⟨c₀⟩⟩
    · exact Finset.sum_of_isEmpty _
    · simpa only [Fin.update_insertNth] using h r s (Fin.insertNth (α := fun _ => Reg n q) r c₀ I)
        (Fin.insertNth (α := fun _ => Reg n q) s c₀ J)
  · intro h r s I J
    have h' := congrFun (congrFun (h r s) (r.removeNth I)) (s.removeNth J)
    simpa only [contract_apply, Fin.insertNth_removeNth, Matrix.zero_apply] using h'

/-! ## The Casimir operator -/

/-- The Casimir operator of the statement file is the one of the core. -/
theorem casimir_eq_casimir (X : Op n q t) : casimir X = Rqc.Weingarten.casimir X := rfl

/-- **The Casimir operator commutes with the edge twirls.** -/
theorem casimir_edgeTwirl (i : Fin (n - 1)) (X : Op n q t) :
    casimir (edgeTwirl q t i X) = edgeTwirl q t i (casimir X) :=
  map_edgeTwirl Rqc.Weingarten.casimirL (fun V => Rqc.Weingarten.casimir_conj V.2) i X

/-! ## One more copy -/

/-- The tensor product of the identity on one more copy, the first one, with `X`. -/
def addCopy : Op n q t →ₗ[ℂ] Op n q (t + 1) where
  toFun X := Matrix.of fun I J =>
    (1 : Matrix (Reg n q) (Reg n q) ℂ) (I 0) (J 0) * X (Fin.removeNth 0 I) (Fin.removeNth 0 J)
  map_add' X Y := by
    ext I J
    simp [mul_add]
  map_smul' a X := by
    ext I J
    simp [mul_left_comm]

/-- The entries of `addCopy X`, with the indices of the first copy split off. -/
theorem addCopy_insertNth (X : Op n q t) (a b : Reg n q) (I J : Fin t → Reg n q) :
    addCopy X (Fin.insertNth (α := fun _ => Reg n q) 0 a I) (Fin.insertNth (α := fun _ => Reg n q) 0 b J) =
      (1 : Matrix (Reg n q) (Reg n q) ℂ) a b * X I J :=
  congrArg₂ (· * ·)
    (congrArg₂ (1 : Matrix (Reg n q) (Reg n q) ℂ) (Fin.insertNth_apply_same (α := fun _ => Reg n q) 0 a I)
      (Fin.insertNth_apply_same (α := fun _ => Reg n q) 0 b J))
    (congrArg₂ X (Fin.removeNth_insertNth (α := fun _ => Reg n q) 0 a I)
      (Fin.removeNth_insertNth (α := fun _ => Reg n q) 0 b J))

/-- `addCopy` intertwines conjugation by `V^{⊗t}` with conjugation by `V^{⊗(t+1)}`, for every unitary `V`. -/
theorem addCopy_conj (V : UG (Reg n q)) (X : Op n q t) :
    addCopy (tpowι t (V : Matrix (Reg n q) (Reg n q) ℂ) * X * (tpowι t (V : Matrix _ _ ℂ))ᴴ) =
      tpowι (t + 1) (V : Matrix (Reg n q) (Reg n q) ℂ) * addCopy X * (tpowι (t + 1) (V : Matrix _ _ ℂ))ᴴ := by
  ext I J
  obtain ⟨⟨a, I⟩, rfl⟩ := (Fin.insertNthEquiv (fun _ => Reg n q) 0).surjective I
  obtain ⟨⟨b, J⟩, rfl⟩ := (Fin.insertNthEquiv (fun _ => Reg n q) 0).surjective J
  change addCopy _ (Fin.insertNth 0 a I) (Fin.insertNth 0 b J) =
    (_ : Op n q (t + 1)) (Fin.insertNth 0 a I) (Fin.insertNth 0 b J)
  have hV := congrFun (congrFun (mul_conjTranspose_self_of_mem_unitaryGroup V.2) a) b
  rw [addCopy_insertNth, conj_tpowι_apply, conj_tpowι_apply, ← hV, Matrix.mul_apply, sum_insertNth 0]
  simp only [sum_insertNth 0, addCopy_insertNth, tpowι_insertNth, Matrix.one_apply, ite_mul, mul_ite, one_mul,
    zero_mul, mul_zero, Matrix.conjTranspose_apply, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ c)]
  ring

/-- One more copy multiplies the Hilbert–Schmidt square by the dimension `q ^ n` of the register. -/
theorem trace_addCopy (X : Op n q t) :
    ((addCopy X)ᴴ * addCopy X).trace = (q : ℂ) ^ n * (Xᴴ * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [sum_insertNth 0]
  simp only [sum_insertNth 0, addCopy_insertNth, Matrix.one_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
    apply_ite star, star_zero]
  simp [Finset.sum_comm (γ := Reg n q) (α := Fin t → Reg n q), Finset.mul_sum]

/-- **The three-site bound at order `t + 1` implies the one at order `t`.** -/
theorem threeSiteBound_of_succ {q t : ℕ} (hq : 1 ≤ q) (h : ThreeSiteBound q (t + 1)) : ThreeSiteBound q t := by
  intro X
  have hX := h (addCopy X)
  rw [← map_edgeTwirl addCopy addCopy_conj, ← map_edgeTwirl addCopy addCopy_conj,
    ← map_globalTwirl addCopy addCopy_conj, ← map_sub, trace_addCopy, trace_addCopy] at hX
  have hre : ∀ z : ℂ, ((q : ℂ) ^ 3 * z).re = (q : ℝ) ^ 3 * z.re := fun z => by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hre, hre, mul_left_comm] at hX
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  exact le_of_mul_le_mul_left hX (by positivity)

end PathGap

end
