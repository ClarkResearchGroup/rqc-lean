import Designs.KCopies.Averages.DisjointGates
import Designs.Weak.Relative.HigherMoments.Sweeps.RelativeBound
import Designs.Weak.Relative.HigherMoments.Sweeps.SweepSmoothing

/-!
# Choi matrices as states of two copies of the sites

`dblOmega` is the unnormalised maximally entangled state between the left and the right copy of `n` sites, in `k` copies of the
register on `n + n` sites. A gate on the right copy acts on it like the same gate on the left copy (`gateCE_inR_dblOmega`), because
Haar measure is invariant under transposition. So the sweep on two copies adds one sweep before and one sweep after
(`iterate_dblSweep`), and the Choi matrices are submatrices of the images of `dblOmega` under twirls of the left copy
(`lawChoi_eq_dbl`, `haarChoi_eq_dbl`).

## Main results

* `gateCE_inR_dblOmega`, `iterate_dblSweep`, `dblSweep_left`;
* `chanList_inL`: gates on the left copy are gates on `n` sites with the right copy as reference;
* `lawChoi_eq_dbl`, `haarChoi_eq_dbl`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

variable {n q : ℕ} (k : ℕ)

/-! ## The entangled state on `n` sites with a reference -/

/-- The unnormalised maximally entangled vector between `k` copies of the register and the reference. -/
def entVec (x : PReg n q k 0 × (Fin k → Reg n q)) : ℂ := if x.1.1 = x.2 then 1 else 0

/-- The unnormalised maximally entangled state. -/
def entOmega : Matrix (PReg n q k 0 × (Fin k → Reg n q)) (PReg n q k 0 × (Fin k → Reg n q)) ℂ :=
  vecMulVec (entVec k) (star (entVec k))

/-- The index pair of `U^{⊗k}` as an index of register and reference. -/
def entIdx (s : TIdx n q k) : PReg n q k 0 × (Fin k → Reg n q) := ((s.1, Fin.elim0), s.2)

theorem entIdx_surj (x : PReg n q k 0 × (Fin k → Reg n q)) : entIdx k (x.1.1, x.2) = x := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  simp only [entIdx, Prod.mk.injEq, and_true, true_and]
  exact Subsingleton.elim _ _

theorem entVec_mulVec (U : Matrix (Reg n q) (Reg n q) ℂ) (s : TIdx n q k) :
    ((parRep k 0 U ⊗ₖ (1 : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ)) *ᵥ entVec k) (entIdx k s) =
      vecT k U s := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, entIdx, entVec, parRep,
    Matrix.of_apply, Matrix.one_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul]
  simp [vecT]

theorem entOmega_conj_apply (U : Matrix (Reg n q) (Reg n q) ℂ) (s s' : TIdx n q k) :
    ((parRep k 0 U ⊗ₖ (1 : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ)) * entOmega k *
      (parRep k 0 U ⊗ₖ (1 : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ))ᴴ :
        Matrix (PReg n q k 0 × (Fin k → Reg n q)) (PReg n q k 0 × (Fin k → Reg n q)) ℂ) (entIdx k s) (entIdx k s') =
      vecT k U s * star (vecT k U s') := by
  rw [entOmega, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.vecMulVec_apply,
    Pi.star_apply, entVec_mulVec, entVec_mulVec]

theorem lawChoi_eq_ent {L : ℕ} (S : Fin L → Edge n) :
    lawChoi (q := q) k S =
      (chanList k 0 (Fin k → Reg n q) (List.ofFn S) (entOmega k)).submatrix (entIdx k) (entIdx k) := by
  rw [← circChan_eq_chanList]
  ext s s'
  simp only [lawChoi, choiT, circChan, Matrix.of_apply, Matrix.submatrix_apply, entOmega_conj_apply]

theorem haarChoi_eq_ent :
    haarChoi (n := n) (q := q) k =
      (haarCE k 0 (Fin k → Reg n q) (entOmega k)).submatrix (entIdx k) (entIdx k) := by
  ext s s'
  rw [haarCE, Rqc.groupTwirl_apply]
  simp only [haarChoi, choiT, Rqc.mint, Matrix.of_apply, Matrix.submatrix_apply, coe_parRepA, entOmega_conj_apply]

/-! ## Splitting the sites into two copies -/

/-- The left and the right part of a configuration of `k` copies on `n + n` sites. -/
def spl (n q k : ℕ) : PReg (n + n) q k 0 × Unit ≃ PReg n q k 0 × (Fin k → Reg n q) where
  toFun x := ((fun i s => x.1.1 i (inL n s), Fin.elim0), fun i s => x.1.1 i (inR n s))
  invFun y := ((fun i => Fin.append (y.1.1 i) (y.2 i), Fin.elim0), ())
  left_inv x := by
    obtain ⟨⟨a, b⟩, c⟩ := x
    refine Prod.ext (Prod.ext (funext fun i => funext fun s => ?_) (Subsingleton.elim _ _)) rfl
    refine Fin.addCases (fun j => ?_) (fun j => ?_) s
    · exact Fin.append_left (fun s => a i (inL n s)) (fun s => a i (inR n s)) j
    · exact Fin.append_right (fun s => a i (inL n s)) (fun s => a i (inR n s)) j
  right_inv y := by
    obtain ⟨⟨a, b⟩, c⟩ := y
    refine Prod.ext (Prod.ext (funext fun i => funext fun s => ?_) (Subsingleton.elim _ _))
      (funext fun i => funext fun s => ?_)
    · exact Fin.append_left (a i) (c i) s
    · exact Fin.append_right (a i) (c i) s

/-- The entangled state between the two copies of the sites. -/
def dblOmega : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ :=
  (entOmega k).submatrix (spl n q k) (spl n q k)

theorem embedGate_inL (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg (n + n) q) :
    embedGate (mapE (inL n) e) u x y =
      (if (fun s => x (inR n s)) = (fun s => y (inR n s)) then 1 else 0) *
        embedGate e u (fun s => x (inL n s)) (fun s => y (inL n s)) := by
  have h : (∀ j, j ≠ inL n e.1.1 → j ≠ inL n e.1.2 → x j = y j) ↔
      (fun s => x (inR n s)) = (fun s => y (inR n s)) ∧ ∀ j, j ≠ e.1.1 → j ≠ e.1.2 → x (inL n j) = y (inL n j) := by
    constructor
    · intro h
      exact ⟨funext fun s => h _ (inL_ne_inR _ _).symm (inL_ne_inR _ _).symm, fun j h1 h2 =>
        h _ (fun h3 => h1 ((inL n).injective h3)) fun h3 => h2 ((inL n).injective h3)⟩
    · rintro ⟨h1, h2⟩ j
      refine Fin.addCases (fun s => ?_) (fun s => ?_) j
      · intro h3 h4
        exact h2 s (fun h5 => h3 (h5 ▸ rfl)) fun h5 => h4 (h5 ▸ rfl)
      · intro _ _
        exact congrFun h1 s
  simp only [embedGate, mapE, Matrix.of_apply, h, ite_and]
  split_ifs <;> simp

theorem embedGate_inR (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg (n + n) q) :
    embedGate (mapE (inR n) e) u x y =
      (if (fun s => x (inL n s)) = (fun s => y (inL n s)) then 1 else 0) *
        embedGate e u (fun s => x (inR n s)) (fun s => y (inR n s)) := by
  have h : (∀ j, j ≠ inR n e.1.1 → j ≠ inR n e.1.2 → x j = y j) ↔
      (fun s => x (inL n s)) = (fun s => y (inL n s)) ∧ ∀ j, j ≠ e.1.1 → j ≠ e.1.2 → x (inR n j) = y (inR n j) := by
    constructor
    · intro h
      exact ⟨funext fun s => h _ (inL_ne_inR _ _) (inL_ne_inR _ _), fun j h1 h2 =>
        h _ (fun h3 => h1 ((inR n).injective h3)) fun h3 => h2 ((inR n).injective h3)⟩
    · rintro ⟨h1, h2⟩ j
      refine Fin.addCases (fun s => ?_) (fun s => ?_) j
      · intro _ _
        exact congrFun h1 s
      · intro h3 h4
        exact h2 s (fun h5 => h3 (h5 ▸ rfl)) fun h5 => h4 (h5 ▸ rfl)
  simp only [embedGate, mapE, Matrix.of_apply, h, ite_and]
  split_ifs <;> simp

/-- A gate on the left copy is the gate on `n` sites, with the right copy as reference. -/
theorem parRep_inL (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    parRep k 0 (embedGate (mapE (inL n) e) u) ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      (parRep k 0 (embedGate e u) ⊗ₖ (1 : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ)).submatrix
        (spl n q k) (spl n q k) := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.submatrix_apply, parRep, Matrix.of_apply, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, embedGate_inL, Finset.prod_mul_distrib, Finset.prod_boole, Finset.mem_univ, true_imp_iff,
    spl, Equiv.coe_fn_mk, Matrix.one_apply, funext_iff, ite_true]
  rw [mul_comm]

theorem gateCE_inL (e : Edge n) (X : Matrix (PReg n q k 0 × (Fin k → Reg n q)) (PReg n q k 0 × (Fin k → Reg n q)) ℂ) :
    gateCE k 0 Unit (mapE (inL n) e) (X.submatrix (spl n q k) (spl n q k)) =
      (gateCE k 0 (Fin k → Reg n q) e X).submatrix (spl n q k) (spl n q k) := by
  ext x y
  simp only [gateCE, Rqc.groupTwirl_apply, Rqc.mint, Matrix.of_apply, Matrix.submatrix_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  beta_reduce
  rw [coe_parRepA_comp_gateRep, coe_parRepA_comp_gateRep, parRep_inL, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, Matrix.submatrix_apply]

theorem chanList_inL : ∀ (l : List (Edge n))
    (X : Matrix (PReg n q k 0 × (Fin k → Reg n q)) (PReg n q k 0 × (Fin k → Reg n q)) ℂ),
    chanList k 0 Unit (l.map (mapE (inL n))) (X.submatrix (spl n q k) (spl n q k)) =
      (chanList k 0 (Fin k → Reg n q) l X).submatrix (spl n q k) (spl n q k)
  | [], _ => rfl
  | e :: l, X => by rw [List.map_cons, chanList_cons, chanList_cons, gateCE_inL, chanList_inL l]

/-! ## Transposition -/

/-- Complex conjugation of the entries, as a homomorphism of the unitary group. -/
def conjHom (ι : Type*) [Fintype ι] [DecidableEq ι] : UG ι →ₜ* UG ι where
  toFun u := ⟨((u : Matrix ι ι ℂ)ᴴ)ᵀ, by
    rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose]
    have h2 : (((u : Matrix ι ι ℂ)ᴴ)ᵀ)ᴴ = (u : Matrix ι ι ℂ)ᵀ := by ext; simp
    rw [h2, ← Matrix.transpose_mul, Rqc.mul_conjTranspose_self_of_mem_unitaryGroup u.2, Matrix.transpose_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp [conjTranspose_mul, Matrix.transpose_mul])
  continuous_toFun := (continuous_subtype_val.matrix_conjTranspose.matrix_transpose).subtype_mk _

theorem conjHom_conjHom {ι : Type*} [Fintype ι] [DecidableEq ι] (u : UG ι) : conjHom ι (conjHom ι u) = u :=
  Subtype.ext (by
    show ((((u : Matrix ι ι ℂ)ᴴ)ᵀ)ᴴ)ᵀ = (u : Matrix ι ι ℂ)
    ext
    simp)

/-- Conjugation by `R(u)` and by `R(ū)` have the same Haar average. -/
theorem gateCE_eq_conj {N : ℕ} (e : Edge N) (X : Matrix (PReg N q k 0 × Unit) (PReg N q k 0 × Unit) ℂ) :
    gateCE k 0 Unit e X =
      Rqc.groupTwirl (haar (Fin q × Fin q)) (((parRepA k 0 Unit).comp (gateRep e)).comp (conjHom _)) X :=
  Rqc.groupTwirl_eq_of_range _ _ (fun g => ⟨conjHom _ g, by
    show (((parRepA k 0 Unit).comp (gateRep e)) g : Matrix (PReg N q k 0 × Unit) (PReg N q k 0 × Unit) ℂ) =
      (((parRepA k 0 Unit).comp (gateRep e)) (conjHom _ (conjHom _ g)) :
        Matrix (PReg N q k 0 × Unit) (PReg N q k 0 × Unit) ℂ)
    rw [conjHom_conjHom]⟩) (fun g => ⟨conjHom _ g, rfl⟩) X

theorem conj_dblOmega_inL (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (x y : PReg (n + n) q k 0 × Unit) :
    ((parRep k 0 (embedGate (mapE (inL n) e) u) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * dblOmega k *
      (parRep k 0 (embedGate (mapE (inL n) e) u) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ :
        Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) x y =
      vecT k (embedGate e u) ((spl n q k x).1.1, (spl n q k x).2) *
        star (vecT k (embedGate e u) ((spl n q k y).1.1, (spl n q k y).2)) := by
  rw [parRep_inL, dblOmega, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, Matrix.submatrix_apply]
  have h := entOmega_conj_apply k (embedGate e u) ((spl n q k x).1.1, (spl n q k x).2) ((spl n q k y).1.1, (spl n q k y).2)
  rwa [entIdx_surj, entIdx_surj] at h

theorem embedGate_transpose (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg n q) :
    embedGate e uᵀ x y = embedGate e u y x := by
  simp only [embedGate, Matrix.of_apply, Matrix.transpose_apply, eq_comm]

theorem mulVec_inR (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x : PReg (n + n) q k 0 × Unit) :
    ((parRep k 0 (embedGate (mapE (inR n) e) u) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ
      (entVec k ∘ spl n q k)) x = vecT k (embedGate e uᵀ) ((spl n q k x).1.1, (spl n q k x).2) := by
  have h : ∀ y, (parRep k 0 (embedGate (mapE (inR n) e) u) ⊗ₖ (1 : Matrix Unit Unit ℂ)) x y =
      (if (spl n q k x).1.1 = (spl n q k y).1.1 then 1 else 0) *
        ∏ i, embedGate e u ((spl n q k x).2 i) ((spl n q k y).2 i) := by
    intro y
    simp only [kroneckerMap_apply, parRep, Matrix.of_apply, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, embedGate_inR, Finset.prod_mul_distrib, Finset.prod_boole, Finset.mem_univ, true_imp_iff,
      spl, Equiv.coe_fn_mk, Matrix.one_apply, funext_iff, ite_true]
  simp only [Matrix.mulVec, dotProduct, h, Function.comp_apply]
  rw [Equiv.sum_comp (spl n q k) fun z => (if (spl n q k x).1.1 = z.1.1 then 1 else 0) *
        (∏ i, embedGate e u ((spl n q k x).2 i) (z.2 i)) * entVec k z]
  simp only [Fintype.sum_prod_type, entVec, vecT, embedGate_transpose]
  simp

theorem conj_dblOmega_inR (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (x y : PReg (n + n) q k 0 × Unit) :
    ((parRep k 0 (embedGate (mapE (inR n) e) u) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * dblOmega k *
      (parRep k 0 (embedGate (mapE (inR n) e) u) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ :
        Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) x y =
      vecT k (embedGate e uᵀ) ((spl n q k x).1.1, (spl n q k x).2) *
        star (vecT k (embedGate e uᵀ) ((spl n q k y).1.1, (spl n q k y).2)) := by
  have h : dblOmega (n := n) (q := q) k = vecMulVec (entVec k ∘ spl n q k) (star (entVec k ∘ spl n q k)) := rfl
  rw [h, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.vecMulVec_apply,
    Pi.star_apply, mulVec_inR, mulVec_inR]

/-- **A gate on the right copy acts on the entangled state like the same gate on the left copy.** -/
theorem gateCE_inR_dblOmega (e : Edge n) :
    gateCE k 0 Unit (mapE (inR n) e) (dblOmega (q := q) k) = gateCE k 0 Unit (mapE (inL n) e) (dblOmega k) := by
  rw [gateCE_eq_conj k (mapE (inL n) e)]
  ext x y
  simp only [gateCE, Rqc.groupTwirl_apply, Rqc.mint, Matrix.of_apply]
  refine Eq.trans ?_ (integral_inv_eq_self (fun u : UG (Fin q × Fin q) =>
    ((((parRepA k 0 Unit).comp (gateRep (mapE (inL n) e))).comp (conjHom _) u :
      Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) * dblOmega k *
      (((parRepA k 0 Unit).comp (gateRep (mapE (inL n) e))).comp (conjHom _) u :
      Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ)ᴴ :
        Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) x y) (haar (Fin q × Fin q)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  beta_reduce
  have h1 := conj_dblOmega_inR k e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) x y
  have h2 := conj_dblOmega_inL k e ((conjHom _ u⁻¹ : UG (Fin q × Fin q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) x y
  have h3 : ((conjHom _ u⁻¹ : UG (Fin q × Fin q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) =
      (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)ᵀ := by
    show ((((u⁻¹ : UG (Fin q × Fin q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))ᴴ)ᵀ = _
    rw [Rqc.coe_inv_unitaryGroup, conjTranspose_conjTranspose]
  rw [h3] at h2
  refine Eq.trans h1 (Eq.trans h2.symm ?_)
  rw [← h3]
  rfl

/-! ## Words of gates on the left copy -/

/-- The entangled state after the gates `a` on the left copy. -/
def lw (a : List (Edge n)) : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ :=
  chanList k 0 Unit (a.map (mapE (inL n))) (dblOmega k)

theorem lw_append (a b : List (Edge n)) :
    chanList k 0 Unit (b.map (mapE (inL n))) (lw (q := q) k a) = lw k (a ++ b) := by
  rw [lw, lw, List.map_append, chanList_append]

theorem gateCE_inR_lw (e : Edge n) (a : List (Edge n)) :
    gateCE k 0 Unit (mapE (inR n) e) (lw (q := q) k a) = lw k (e :: a) := by
  rw [lw, ← gateCE_comm_chanList, gateCE_inR_dblOmega, lw, List.map_cons, chanList_cons]
  intro f hf
  obtain ⟨f', _, rfl⟩ := List.mem_map.1 hf
  rintro (h | h | h | h) <;> exact inL_ne_inR _ _ h.symm

theorem chanList_inR_lw : ∀ l a : List (Edge n),
    chanList k 0 Unit (l.map (mapE (inR n))) (lw (q := q) k a) = lw k (l.reverse ++ a)
  | [], _ => rfl
  | e :: l, a => by
    rw [List.map_cons, chanList_cons, gateCE_inR_lw, chanList_inR_lw l, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- **One sweep on two copies adds one sweep before and one sweep after.** -/
theorem dblSweep_lw (B a : List (Edge n)) :
    chanList k 0 Unit (dblSweep B) (lw (q := q) k a) = lw k (B ++ (a ++ B)) := by
  rw [dblSweep, chanList_append, lw_append, chanList_inR_lw, List.reverse_reverse]

theorem replicate_flatten_comm {V : Type*} (B : List V) (l : ℕ) :
    B ++ (List.replicate l B).flatten = (List.replicate l B).flatten ++ B := by
  induction l with
  | zero => simp
  | succ l ih => rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih]

theorem iterate_dblSweep (B : List (Edge n)) : ∀ (l : ℕ) (a : List (Edge n)),
    (chanList k 0 Unit (dblSweep B))^[l] (lw (q := q) k a) =
      lw k ((List.replicate l B).flatten ++ (a ++ (List.replicate l B).flatten))
  | 0, a => by simp
  | l + 1, a => by
    rw [Function.iterate_succ_apply, dblSweep_lw, iterate_dblSweep B l, List.replicate_succ, List.flatten_cons]
    congr 1
    simp only [List.append_assoc]
    rw [← List.append_assoc, ← replicate_flatten_comm, List.append_assoc]

/-- The twirl of the left copy. -/
abbrev lE (n q k : ℕ) : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ →ₗ[ℂ]
    Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ :=
  regionCE k 0 Unit (Finset.univ.map (inL n))

theorem inL_mem (l : List (Edge n)) : ∀ e ∈ l.map (mapE (inL n)),
    e.1.1 ∈ Finset.univ.map (inL n) ∧ e.1.2 ∈ Finset.univ.map (inL n) := by
  intro e he
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 he
  exact ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _), Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩

theorem lE_lw (a : List (Edge n)) : lE n q k (lw k a) = lE n q k (dblOmega k) :=
  regionCE_chanList k 0 Unit (inL_mem a) _

theorem chanList_inL_lE (l : List (Edge n)) (X : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) :
    chanList k 0 Unit (l.map (mapE (inL n))) (lE n q k X) = lE n q k X := chanList_regionCE k 0 Unit (inL_mem l) X

theorem gateCE_inR_lE (e : Edge n) :
    gateCE k 0 Unit (mapE (inR n) e) (lE n q k (dblOmega k)) = lE n q k (dblOmega k) := by
  have hd : Disjoint ({(mapE (inR n) e).1.1, (mapE (inR n) e).1.2} : Finset (Fin (n + n))) (Finset.univ.map (inL n)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hx'
    rcases Finset.mem_insert.1 hx with h | h
    · exact inL_ne_inR _ _ h
    · exact inL_ne_inR _ _ (Finset.mem_singleton.1 h)
  have h := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) (p := k) (p' := 0) (α := Unit) hd) (dblOmega k)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [gateCE_eq_regionCE_pair, h, ← gateCE_eq_regionCE_pair, gateCE_inR_dblOmega]
  exact regionCE_gateCE k 0 Unit _ (Finset.mem_map_of_mem _ (Finset.mem_univ _)) (Finset.mem_map_of_mem _ (Finset.mem_univ _)) _

theorem chanList_inR_lE : ∀ l : List (Edge n),
    chanList k 0 Unit (l.map (mapE (inR n))) (lE n q k (dblOmega k)) = lE n q k (dblOmega k)
  | [] => rfl
  | e :: l => by rw [List.map_cons, chanList_cons, gateCE_inR_lE, chanList_inR_lE l]

theorem dblSweep_lE (B : List (Edge n)) :
    chanList k 0 Unit (dblSweep B) (lE n q k (dblOmega k)) = lE n q k (dblOmega k) := by
  rw [dblSweep, chanList_append, chanList_inL_lE, chanList_inR_lE]

/-! ## Size of the entangled state -/

theorem posSemidef_dblOmega : (dblOmega (n := n) (q := q) k).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).submatrix _

theorem trace_dblOmega : (dblOmega (n := n) (q := q) k).trace.re = ((q : ℝ) ^ n) ^ k := by
  have h : (dblOmega (n := n) (q := q) k).trace = ∑ x, entOmega k x x :=
    Equiv.sum_comp (spl n q k) fun x => entOmega k x x
  rw [h]
  simp only [entOmega, vecMulVec_apply, entVec, Pi.star_apply, Fintype.sum_prod_type]
  simp only [apply_ite, star_one, star_zero, mul_one, mul_zero]
  simp only [← ite_and, and_self, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have h5 : ((q : ℂ) ^ n) ^ k = ((((q : ℝ) ^ n) ^ k : ℝ) : ℂ) := by push_cast; rfl
  simp [Reg]
  rw [h5, Complex.ofReal_re]

theorem hsN_dblOmega : hsN (dblOmega (n := n) (q := q) k) = (((q : ℝ) ^ n) ^ k) ^ 2 := by
  have h : dblOmega (n := n) (q := q) k = vecMulVec (entVec k ∘ spl n q k) (star (entVec k ∘ spl n q k)) := rfl
  have h2 : star (entVec k ∘ spl n q k) ⬝ᵥ (entVec k ∘ spl n q k) = (dblOmega (n := n) (q := q) k).trace := by
    rw [h, Matrix.trace_vecMulVec, dotProduct_comm]
  have h3 : (dblOmega (n := n) (q := q) k)ᴴ * dblOmega k =
      (dblOmega (n := n) (q := q) k).trace • dblOmega k := by
    rw [(posSemidef_dblOmega k).1.eq, ← h2, h, Matrix.vecMulVec_mul_vecMulVec]
    ext x y
    simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h4 : ((dblOmega (n := n) (q := q) k).trace).im = 0 :=
    (Complex.nonneg_iff.1 (posSemidef_dblOmega k).trace_nonneg).2.symm
  rw [hsN, h3, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, h4, trace_dblOmega]
  ring

/-! ## The Choi matrices -/

/-- The index pair of `U^{⊗k}` as an index of two copies. -/
def dblIdx (s : TIdx n q k) : PReg (n + n) q k 0 × Unit := (spl n q k).symm (entIdx k s)

theorem dblIdx_injective : Function.Injective (dblIdx (n := n) (q := q) k) := by
  intro s t h
  have h1 := (spl n q k).symm.injective h
  simp only [entIdx, Prod.mk.injEq, and_true] at h1
  exact Prod.ext h1.1 h1.2

theorem submatrix_dblIdx (X : Matrix (PReg n q k 0 × (Fin k → Reg n q)) (PReg n q k 0 × (Fin k → Reg n q)) ℂ) :
    (X.submatrix (spl n q k) (spl n q k)).submatrix (dblIdx k) (dblIdx k) = X.submatrix (entIdx k) (entIdx k) := by
  ext s t
  simp only [Matrix.submatrix_apply, dblIdx, Equiv.apply_symm_apply]

theorem lw_eq (a : List (Edge n)) :
    lw (q := q) k a = (chanList k 0 (Fin k → Reg n q) a (entOmega k)).submatrix (spl n q k) (spl n q k) :=
  chanList_inL k a _

theorem lawChoi_eq_dbl {L : ℕ} (S : Fin L → Edge n) :
    lawChoi (q := q) k S = (lw k (List.ofFn S)).submatrix (dblIdx k) (dblIdx k) := by
  rw [lw_eq, submatrix_dblIdx, lawChoi_eq_ent]

theorem hsN_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (X : Matrix ι ι ℂ) :
    hsN (X.submatrix e e) = hsN X := by
  rw [hsN_eq_sum, hsN_eq_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  rfl

theorem eq_of_hsN_le {ι : Type*} [Fintype ι] {X Y : Matrix ι ι ℂ} {Z : ℕ → Matrix ι ι ℂ} {r C : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) (h1 : ∀ s, hsN (Z s - X) ≤ r ^ s * C) (h2 : ∀ s, hsN (Z s - Y) ≤ r ^ s * C) : X = Y := by
  have h3 : ∀ s, hsNorm (X - Y) ≤ 2 * Real.sqrt (r ^ s * C) := fun s => by
    have h4 : X - Y = (Z s - Y) + -(Z s - X) := by abel
    have h5 : hsNorm (-(Z s - X)) = hsNorm (Z s - X) := by rw [hsNorm, hsN_neg, hsNorm]
    rw [h4]
    refine (hsNorm_add_le _ _).trans ?_
    rw [h5, two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (h2 s)) (Real.sqrt_le_sqrt (h1 s))
  have h6 : Filter.Tendsto (fun s : ℕ => 2 * Real.sqrt (r ^ s * C)) Filter.atTop (nhds 0) := by
    have h7 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const C).sqrt.const_mul 2
    simpa using h7
  have h8 : hsNorm (X - Y) ≤ 0 := ge_of_tendsto' h6 h3
  have h9 : hsN (X - Y) = 0 := by
    rw [← hsNorm_sq, le_antisymm h8 (hsNorm_nonneg _)]; norm_num
  rw [hsN_eq_sum] at h9
  have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 h9
  ext j i
  have h11 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 (h10 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h11))

/-- The Haar Choi matrix is a submatrix of the twirl of the left copy. -/
theorem haarChoi_eq_dbl {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    {B : List (Edge n)} (hB : FiresOnce G B) :
    haarChoi (n := n) (q := q) k = (lE n q k (dblOmega k)).submatrix (dblIdx k) (dblIdx k) := by
  have hD1 := one_le_of_degree hn hG hD
  have h : (haarCE k 0 (Fin k → Reg n q) (entOmega k)).submatrix (spl n q k) (spl n q k) = lE n q k (dblOmega k) := by
    refine eq_of_hsN_le (Z := fun s => lw k (List.replicate s B).flatten) (r := sweepRate (2 * D) γ)
      (C := hsN (dblOmega (n := n) (q := q) k)) (sweepRate_nonneg _ _) (sweepRate_lt_one (by omega) hγ) (fun s => ?_)
      (fun s => ?_)
    · have h1 := sweep_contraction (q := q) k 0 (Fin k → Reg n q) hγ hgap (by omega) (by omega) hn hG hD hB s (entOmega k)
      rw [← hsN_submatrix_equiv (spl n q k), ← hsN_submatrix_equiv (spl n q k) (entOmega k)] at h1
      rw [lw_eq]
      exact h1
    · have h1 := sweep_contraction_region (q := q) k 0 Unit (inL n) hγ hgap (by omega) (by omega) hD1 hn (hB.isWindow hG)
        (hB.siteLe hD) s (dblOmega k)
      rw [lw, List.map_flatten, List.map_replicate]
      exact h1
  rw [← h, submatrix_dblIdx, haarChoi_eq_ent]

end IntervalProj

end StrongKDesign

end
