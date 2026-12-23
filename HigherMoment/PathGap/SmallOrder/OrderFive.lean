import PathGap.SmallOrder.OrderFiveChecks
import PathGap.SmallOrder.TransferWalk

/-!
# The trace criterion of order five for `q = 3`

* `traceCriterion_five : TraceCriterion 3 5 4`.

The transfer map is the square of a walk on functions of pairs of permutations (`TransferWalk.lean`), so the trace of
its fourth power is `120 ∑ σ, D σ`, with `D σ` a diagonal entry of the eighth power of the walk that depends only on the
conjugacy class of `σ`. The seven values of `D` are computed exactly in integer arithmetic modulo `2 ^ 170`
(`OrderFiveProgram.lean`, `OrderFiveChecks.lean`); an a priori bound on the entries shows that the residues determine
them. All computations are carried out by the Lean kernel; no compiled code is trusted and no hypothesis is left open.
-/

open Matrix Equiv

namespace PathGap

namespace OrderFive

-- The elaborator must not evaluate the tables or the evaluator.
attribute [local irreducible] img mulIx invIx cls conjIx fIx modulus next

/-! ### The numbering of the permutations -/

/-- Permutation number `i`. -/
def perm (i : Fin 120) : Perm (Fin 5) where
  toFun k := ⟨img i k, (ixs_spec i i.2).2.2.2.2 k k.2⟩
  invFun k := ⟨img (invIx i) k, (ixs_spec _ (ixs_spec i i.2).1).2.2.2.2 k k.2⟩
  left_inv k := by
    have h := ixs_spec i i.2
    apply Fin.ext
    change img (invIx i) (img i k) = k
    rw [← (mulIx_spec _ h.1 i i.2).2 k k.2, h.2.2.1, img_zero k k.2]
  right_inv k := by
    have h := ixs_spec i i.2
    apply Fin.ext
    change img i (img (invIx i) k) = k
    rw [← (mulIx_spec i i.2 _ h.1).2 k k.2, h.2.1, img_zero k k.2]

/-- The product of indices. -/
def mulF (i j : Fin 120) : Fin 120 := ⟨mulIx i j, (mulIx_spec i i.2 j j.2).1⟩

/-- The inverse of an index. -/
def invF (i : Fin 120) : Fin 120 := ⟨invIx i, (ixs_spec i i.2).1⟩

/-- The index of the representative of a class. -/
def repF (c : Fin 7) : Fin 120 := ⟨rep c, (rep_spec c c.2).1⟩

/-- The class of an index. -/
def clsF (i : Fin 120) : Fin 7 := ⟨cls i, (conj_spec i i.2).1⟩

/-- The index of the conjugator. -/
def conjF (i : Fin 120) : Fin 120 := ⟨conjIx i, (conj_spec i i.2).2.1⟩

theorem val_mulF (i j : Fin 120) : (mulF i j : ℕ) = mulIx i j := rfl

theorem val_invF (i : Fin 120) : (invF i : ℕ) = invIx i := rfl

theorem val_repF (c : Fin 7) : (repF c : ℕ) = rep c := rfl

theorem val_clsF (i : Fin 120) : (clsF i : ℕ) = cls i := rfl

theorem val_conjF (i : Fin 120) : (conjF i : ℕ) = conjIx i := rfl

theorem val_zero : ((0 : Fin 120) : ℕ) = 0 := rfl

theorem repF_eq_zero : ∀ c : Fin 7, repF c = 0 ↔ (c : ℕ) = 0 := by decide

theorem perm_mulF (i j : Fin 120) : perm (mulF i j) = perm i * perm j := by
  ext k; exact (mulIx_spec i i.2 j j.2).2 k k.2

theorem perm_zero : perm 0 = 1 := by
  ext k; exact img_zero k k.2

theorem perm_invF (i : Fin 120) : perm (invF i) = (perm i)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← perm_mulF, ← perm_zero]
  refine congrArg perm (Fin.ext ?_)
  rw [val_mulF, val_invF, val_zero]
  exact (ixs_spec i i.2).2.2.1

theorem perm_injective : Function.Injective perm := fun i j h => by
  have h1 : ∀ k < 5, img i k = img j k := fun k hk => by
    have h0 := congrArg Fin.val (DFunLike.congr_fun h (⟨k, hk⟩ : Fin 5))
    exact h0
  have h2 : ∀ k < 5, img 0 k < 5 := (ixs_spec 0 (by norm_num)).2.2.2.2
  apply Fin.ext
  rw [← (ixs_spec i i.2).2.2.2.1, ← (ixs_spec j j.2).2.2.2.1]
  unfold mulIx
  rw [h1 _ (h2 0 (by norm_num)), h1 _ (h2 1 (by norm_num)), h1 _ (h2 2 (by norm_num)), h1 _ (h2 3 (by norm_num))]

/-- The numbering as a bijection. -/
noncomputable def permEquiv : Fin 120 ≃ Perm (Fin 5) :=
  Equiv.ofBijective perm ((Fintype.bijective_iff_injective_and_card perm).mpr
    ⟨perm_injective, by rw [Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]; rfl⟩)

theorem permEquiv_apply (i : Fin 120) : permEquiv i = perm i := rfl

theorem permEquiv_symm_perm (i : Fin 120) : permEquiv.symm (perm i) = i := permEquiv.symm_apply_apply i

theorem sum_perm {M : Type*} [AddCommMonoid M] (f : Perm (Fin 5) → M) : ∑ σ, f σ = ∑ i, f (perm i) :=
  (permEquiv.sum_comp f).symm

theorem sum_list {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl

/-- Conjugation to the representative of the class. -/
theorem perm_conj (i : Fin 120) : perm (conjF i) * perm i * (perm (conjF i))⁻¹ = perm (repF (clsF i)) := by
  rw [mul_inv_eq_iff_eq_mul, ← perm_mulF, ← perm_mulF]
  refine congrArg perm (Fin.ext ?_)
  rw [val_mulF, val_mulF, val_conjF, val_repF, val_clsF]
  exact (conj_spec i i.2).2.2

/-! ### Class functions -/

/-- The number of fixed points. -/
def fixCount (σ : Perm (Fin 5)) : ℕ := (Finset.univ.filter fun i => σ i = i).card

theorem fixCount_eq (σ : Perm (Fin 5)) : fixCount σ = 5 - σ.cycleType.sum := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5))) fun i => σ i = i
  have h2 : (Finset.univ.filter fun i => ¬σ i = i) = σ.support := by ext i; simp
  rw [h2, ← Perm.sum_cycleType, Finset.card_univ, Fintype.card_fin] at h
  unfold fixCount
  omega

theorem cyc_eq (σ : Perm (Fin 5)) : cyc σ = σ.cycleType.card + (5 - σ.cycleType.sum) :=
  congrArg (σ.cycleType.card + ·) (fixCount_eq σ)

theorem cyc_conj (h σ : Perm (Fin 5)) : cyc (h * σ * h⁻¹) = cyc σ := by rw [cyc_eq, cyc_eq, Perm.cycleType_conj]

theorem cyc_rep : ∀ c : Fin 7, cyc (perm (repF c)) = cycOf c ∧ fixCount (perm (repF c)) = fixOf c := by
  decide +kernel

theorem cycOf_injective : ∀ c d : Fin 7, cycOf c = cycOf d → fixOf c = fixOf d → c = d := by decide

theorem cycleType_perm (i : Fin 120) : (perm i).cycleType = (perm (repF (clsF i))).cycleType := by
  rw [← perm_conj, Perm.cycleType_conj]

theorem cyc_perm (i : Fin 120) : cyc (perm i) = cycOf (cls i) := by
  rw [cyc_eq, cycleType_perm, ← cyc_eq]; exact (cyc_rep _).1

theorem clsF_eq {i j : Fin 120} (h : (perm i).cycleType = (perm j).cycleType) : clsF i = clsF j := by
  rw [cycleType_perm i, cycleType_perm j] at h
  refine cycOf_injective _ _ ?_ ?_
  · rw [← (cyc_rep _).1, ← (cyc_rep _).1, cyc_eq, cyc_eq, h]
  · rw [← (cyc_rep _).2, ← (cyc_rep _).2, fixCount_eq, fixCount_eq, h]

/-- The class function `3 ^ (number of cycles)`. -/
def g (σ : Perm (Fin 5)) : ℚ := 3 ^ cyc σ

/-- The convolution inverse of `9 ^ (number of cycles)`. -/
noncomputable def w (σ : Perm (Fin 5)) : ℚ := wOf (clsF (permEquiv.symm σ)) / 778377600

theorem w_perm (i : Fin 120) : w (perm i) = wOf (cls i) / 778377600 := by rw [w, permEquiv_symm_perm]; rfl

theorem w_congr {σ τ : Perm (Fin 5)} (h : σ.cycleType = τ.cycleType) : w σ = w τ := by
  obtain ⟨i, rfl⟩ := permEquiv.surjective σ
  obtain ⟨j, rfl⟩ := permEquiv.surjective τ
  rw [w, w, Equiv.symm_apply_apply, Equiv.symm_apply_apply, clsF_eq h]

theorem w_conj (h x : Perm (Fin 5)) : w (h * x * h⁻¹) = w x := w_congr Perm.cycleType_conj

theorem w_inv (x : Perm (Fin 5)) : w x⁻¹ = w x := w_congr (Perm.cycleType_inv x)

theorem g_conj (h x : Perm (Fin 5)) : g (h * x * h⁻¹) = g x := by rw [g, g, cyc_conj]

theorem g_inv (x : Perm (Fin 5)) : g x⁻¹ = g x := by rw [g, g, cyc_inv]

/-! ### The inverse Gram matrix -/

theorem convolution_rep (c : Fin 7) :
    ∑ s, w s * 9 ^ cyc (s⁻¹ * perm (repF c)) = if perm (repF c) = 1 then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (gram_inverse_check c c.2)
  rw [sum_list, Int.cast_sum] at h
  have h1 : ∑ s, w s * 9 ^ cyc (s⁻¹ * perm (repF c)) = (if (c : ℕ) = 0 then 778377600 else 0 : ℤ) / 778377600 := by
    rw [← h, sum_perm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w_perm, ← perm_invF, ← perm_mulF, cyc_perm]
    push_cast
    rw [div_mul_eq_mul_div]; rfl
  have h2 : perm (repF c) = 1 ↔ (c : ℕ) = 0 := by
    rw [← perm_zero, perm_injective.eq_iff, repF_eq_zero]
  rw [h1]
  by_cases hc : (c : ℕ) = 0
  · rw [ite_eq_left hc, ite_eq_left (h2.mpr hc)]; norm_num
  · rw [ite_eq_right hc, ite_eq_right fun h => hc (h2.mp h)]; norm_num

theorem convolution (v : Perm (Fin 5)) : ∑ s, w s * 9 ^ cyc (s⁻¹ * v) = if v = 1 then 1 else 0 := by
  obtain ⟨i, rfl⟩ := permEquiv.surjective v
  rw [permEquiv_apply]
  have h := convolution_rep (clsF i)
  rw [← perm_conj] at h
  simp only [conj_eq_one_iff] at h
  rw [← h]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) ((MulAut.conj (perm (conjF i))).toEquiv.sum_comp _)
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
  rw [w_conj, ← cyc_conj (perm (conjF i)) (s⁻¹ * perm i)]
  congr 3
  group

/-- The inverse of the Gram matrix in dimension `9`. -/
noncomputable def gramInv : Matrix (Perm (Fin 5)) (Perm (Fin 5)) ℚ := Matrix.of fun π σ => w (π⁻¹ * σ)

theorem gramInv_mul : gramInv * permGram (3 ^ 2) 5 = 1 := by
  ext π σ
  rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.mulLeft π), Matrix.one_apply]
  have h := convolution (π⁻¹ * σ)
  rw [if_congr (inv_mul_eq_one (a := π) (b := σ)) rfl rfl] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [gramInv, permGram, Matrix.of_apply, Equiv.coe_mulLeft, inv_mul_cancel_left, _root_.mul_inv_rev, mul_assoc]
  norm_num

/-! ### The matrix of the walk -/

/-- The entries of the walk matrix, times `270270`. -/
def entry (i j : Fin 120) : ℤ := (fIx i j : ℤ) - 5616

theorem walkKernel_rep (c : Fin 7) (p : Fin 120) :
    walkKernel w g (perm (repF c)) (perm p) * 270270 = entry (repF c) p := by
  have h := congrArg (Int.cast : ℤ → ℚ) (f_check c c.2 p p.2)
  rw [sum_list, Int.cast_sum] at h
  have h1 : walkKernel w g (perm (repF c)) (perm p) * 778377600 = ((2880 * ((fIx (rep c) p : ℤ) - 5616) : ℤ) : ℚ) := by
    rw [← h, walkKernel, sum_perm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← perm_invF, ← perm_mulF, ← perm_invF, ← perm_mulF, w_perm, g, g, cyc_perm, cyc_perm]
    push_cast
    rw [mul_assoc, mul_assoc, div_mul_eq_mul_div, div_eq_iff (by norm_num)]
    simp only [val_mulF, val_invF, val_repF]
    ring
  rw [entry]
  change _ = (((fIx (rep c) p : ℤ) - 5616 : ℤ) : ℚ)
  push_cast at h1 ⊢
  linarith

theorem walkKernel_perm (i j : Fin 120) : walkKernel w g (perm i) (perm j) * 270270 = entry i j := by
  have h := walkKernel_rep (clsF i) (mulF (mulF (conjF i) j) (invF (conjF i)))
  rw [← perm_conj, perm_mulF, perm_mulF, perm_invF, walkKernel_conj w_conj g_conj] at h
  rw [h, entry, entry]
  have h1 : fIx (repF (clsF i)) (mulF (mulF (conjF i) j) (invF (conjF i))) = fIx i j := by
    have h2 := conj_rep_spec (clsF i) (clsF i).2 _ (mulF (mulF (conjF i) j) (invF (conjF i))).2
    have h3 := (rep_spec (clsF i) (clsF i).2).2
    unfold fIx
    rw [val_repF, h2, h3, val_mulF, val_mulF, val_invF, val_conjF, val_clsF]
  rw [h1]

theorem sum_abs_entry (i : Fin 120) : ∑ j, |entry i j| ≤ 2164680 := by
  have hq : ∀ i, ((∑ j, |entry i j| : ℤ) : ℚ) = 270270 * ∑ p, |walkKernel w g (perm i) p| := fun i => by
    rw [sum_perm, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_abs, ← walkKernel_perm, abs_mul, mul_comm]
    norm_num
  have h := f_abs_check (clsF i) (clsF i).2
  rw [sum_list] at h
  have h1 : ∑ j, |entry i j| = ∑ j, |entry (repF (clsF i)) j| := by
    have : ((∑ j, |entry i j| : ℤ) : ℚ) = ((∑ j, |entry (repF (clsF i)) j| : ℤ) : ℚ) := by
      rw [hq, hq, ← perm_conj, ← (MulAut.conj (perm (conjF i))).toEquiv.sum_comp
        fun p => |walkKernel w g (perm (conjF i) * perm i * (perm (conjF i))⁻¹) p|]
      simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, walkKernel_conj w_conj g_conj]
    exact_mod_cast this
  rw [h1]
  exact h

/-! ### The walk in integers -/

/-- One step of the walk on integer functions of two indices, times `270270`. -/
def stepInt (z : Fin 120 → Fin 120 → ℤ) (r a : Fin 120) : ℤ := ∑ p, entry (invF r) p * z p (mulF (invF r) a)

theorem walk_stepInt (X : Perm (Fin 5) × Perm (Fin 5) → ℚ) (z : Fin 120 → Fin 120 → ℤ) (C : ℚ)
    (h : ∀ i j, X (perm i, perm j) * C = z i j) (i j : Fin 120) :
    walk w g X (perm i, perm j) * (C * 270270) = stepInt z i j := by
  rw [walk_apply, sum_perm, Finset.sum_mul, stepInt, Int.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Int.cast_mul, ← walkKernel_perm, ← h, perm_invF, perm_mulF, perm_invF]
  ring

theorem abs_stepInt_le (z : Fin 120 → Fin 120 → ℤ) (B : ℤ) (h : ∀ i j, |z i j| ≤ B) (i j : Fin 120) :
    |stepInt z i j| ≤ 2164680 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h i j)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_abs_entry (invF i)) hB)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)

theorem next_cast (x : ℕ → ℕ → ℕ) (z : Fin 120 → Fin 120 → ℤ) (hx : ∀ p b, x p b < modulus)
    (h : ∀ i j : Fin 120, ((x i j : ℕ) : ZMod modulus) = z i j) (i j : Fin 120) :
    ((next x i j : ℕ) : ZMod modulus) = stepInt z i j := by
  have hle : 5616 * ∑ p ∈ Finset.range 120, x p (mulIx (invIx i) j) ≤ modulus * 2 ^ 20 := by
    have : ∑ p ∈ Finset.range 120, x p (mulIx (invIx i) j) ≤ 120 * modulus := by
      simpa using Finset.sum_le_card_nsmul (Finset.range 120) (fun p => x p (mulIx (invIx i) j)) modulus
        fun p _ => (hx p _).le
    omega
  have hM : 2 ^ 190 = modulus * 2 ^ 20 := by rw [modulus, ← pow_add]
  rw [next, ZMod.natCast_mod, hM, Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul modulus, ZMod.natCast_self, zero_mul,
    zero_sub, Finset.sum_range, Finset.sum_range, stepInt, Int.cast_sum, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum,
    Finset.mul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hz := h p (mulF (invF i) j)
  change ((x p (mulIx (invIx i) j) : ℕ) : ZMod modulus) = _ at hz
  rw [Int.cast_mul, ← hz, entry, Nat.cast_mul]
  change _ = ((((fIx (invIx i) p : ℕ) : ℤ) - 5616 : ℤ) : ZMod modulus) * _
  push_cast
  ring

/-- The integer function reached after `n` steps from the unit function at `(c, 0)`. -/
def walkInt (c : Fin 120) (n : ℕ) : Fin 120 → Fin 120 → ℤ := stepInt^[n] fun p b => if p = c ∧ b = 0 then 1 else 0

theorem walkInt_succ (c : Fin 120) (n : ℕ) : walkInt c (n + 1) = stepInt (walkInt c n) :=
  Function.iterate_succ_apply' _ _ _

theorem walk_eq_walkInt (c : Fin 120) (n : ℕ) (i j : Fin 120) :
    (walk w g ^ n) (Pi.single (perm c, 1) 1) (perm i, perm j) * 270270 ^ n = walkInt c n i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, Module.End.one_apply, Pi.single_apply, ← perm_zero, walkInt,
      Function.iterate_zero, id_eq, Int.cast_ite, Int.cast_one, Int.cast_zero]
    exact if_congr (by rw [Prod.mk.injEq, perm_injective.eq_iff, perm_injective.eq_iff]) rfl rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ, walkInt_succ]
    exact walk_stepInt _ _ _ ih i j

theorem abs_walkInt_le (c : Fin 120) (n : ℕ) (i j : Fin 120) : |walkInt c n i j| ≤ 2164680 ^ n := by
  induction n generalizing i j with
  | zero => unfold walkInt; simp only [Function.iterate_zero, id_eq]; split_ifs <;> simp
  | succ n ih => rw [walkInt_succ, pow_succ']; exact abs_stepInt_le _ _ ih i j

theorem next_iterate_lt (c n p b : ℕ) : next^[n] (unitAt c) p b < modulus := by
  cases n with
  | zero => exact unitAt_lt c p b
  | succ n => rw [Function.iterate_succ_apply']; exact next_lt _ _ _

theorem next_iterate_cast (c : Fin 120) (n : ℕ) (i j : Fin 120) :
    ((next^[n] (unitAt c) i j : ℕ) : ZMod modulus) = walkInt c n i j := by
  induction n generalizing i j with
  | zero =>
    rw [walkInt, Function.iterate_zero, Function.iterate_zero, id_eq, id_eq, unitAt, Nat.cast_ite, Int.cast_ite,
      Nat.cast_one, Nat.cast_zero, Int.cast_one, Int.cast_zero]
    exact if_congr (by rw [Fin.ext_iff, Fin.ext_iff, val_zero]) rfl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', walkInt_succ]
    exact next_cast _ _ (next_iterate_lt c n) ih i j

theorem next_iterate_rep (c : ℕ) (hc : c < 7) :
    next^[8] (unitAt (rep c)) (rep c) 0 = (valOf c % (2 : ℤ) ^ 170).toNat := by
  have h := run_check
  rw [run_eq (fun i hi j hj => (mulIx_spec _ (ixs_spec i hi).1 j hj).1) 8 _ fun d hd => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    exact (rep_spec e (List.mem_range.mp he)).1, List.map_map] at h
  have h2 := List.map_inj_left.mp h c (List.mem_range.mpr hc)
  rwa [Function.comp_apply] at h2

theorem abs_valOf_le : ∀ c < 7, |valOf c| ≤ 2164680 ^ 8 := by decide +kernel

theorem modulus_cast : ((modulus : ℕ) : ℤ) = (2 : ℤ) ^ 170 := by rw [modulus, Nat.cast_pow, Nat.cast_ofNat]

/-- The diagonal entry of the eighth power at a class representative. -/
theorem walkInt_eight (c : Fin 7) : walkInt (repF c) 8 (repF c) 0 = valOf c := by
  have h3 := next_iterate_cast (repF c) 8 (repF c) 0
  have h4 : (((valOf c % (2 : ℤ) ^ 170).toNat : ℕ) : ℤ) = valOf c % (2 : ℤ) ^ 170 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  rw [val_repF, val_zero, next_iterate_rep c c.2, ← Int.cast_natCast, h4, ZMod.intCast_eq_intCast_iff_dvd_sub,
    modulus_cast] at h3
  have h6 : (2 : ℤ) ^ 170 ∣ walkInt (repF c) 8 (repF c) 0 - valOf c := by
    have h5 := dvd_sub h3 (Int.dvd_self_sub_emod (x := valOf c) (m := (2 : ℤ) ^ 170))
    rwa [sub_sub_sub_cancel_right] at h5
  refine sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h6 ?_)
  calc |walkInt (repF c) 8 (repF c) 0 - valOf c| ≤ 2164680 ^ 8 + 2164680 ^ 8 :=
        (abs_sub _ _).trans (add_le_add (abs_walkInt_le _ 8 _ 0) (abs_valOf_le c c.2))
    _ < 2 ^ 170 := by norm_num

theorem walk_diag (i : Fin 120) :
    (walk w g ^ 8) (Pi.single (perm i, 1) 1) (perm i, 1) * 270270 ^ 8 = valOf (cls i) := by
  have h := walk_eq_walkInt (repF (clsF i)) 8 (repF (clsF i)) 0
  rw [walkInt_eight, perm_zero] at h
  have h1 := walk_pow_diag_conj w_conj g_conj 8 (perm (conjF i)) (perm (conjF i))⁻¹ (perm i) 1
  rw [mul_one, mul_inv_cancel, perm_conj] at h1
  rw [← h1, h]
  rfl

theorem trace_walk : LinearMap.trace ℚ _ (walk w g ^ 8) * 270270 ^ 8 =
    120 * 28488372922586958330788988824727797816962350 := by
  have h := congrArg (Int.cast : ℤ → ℚ) sum_check
  rw [sum_list, Int.cast_sum] at h
  rw [trace_walk_pow w_conj g_conj, sum_perm, mul_assoc, Finset.sum_mul]
  simp only [walk_diag]
  rw [h, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

end OrderFive

/-- The trace criterion of order five for `q = 3`, with exponent four. -/
theorem traceCriterion_five : TraceCriterion 3 5 4 := by
  refine ⟨OrderFive.gramInv, OrderFive.gramInv_mul, ?_⟩
  have h1 : LinearMap.trace ℚ _ (transfer 3 OrderFive.gramInv ^ 4) =
      LinearMap.trace ℚ _ (walk OrderFive.w OrderFive.g ^ 8) :=
    trace_transfer_eq_walk OrderFive.w_inv OrderFive.g_inv (by ext π σ; simp [permGram, OrderFive.g]) 4
  have h2 := OrderFive.trace_walk
  rw [h1, eq_div_of_mul_eq (by norm_num) h2]
  norm_num [overlapSq, Nat.factorial, Nat.choose]

end PathGap
