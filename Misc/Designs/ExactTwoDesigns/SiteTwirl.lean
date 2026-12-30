import Designs.CutBounds.SiteTwirl
import Misc.Designs.ExactTwoDesigns.Basics

/-!
# Exact strong 2-designs in one dimension: gates on a domain wall

The one-site twirls are in `Designs/CutBounds/SiteTwirl.lean`.

* `gateConj_swapTwo`: the gate SWAP on a bond that crosses `S` exchanges the two sites of the bond in `S`.
* `regionCE_gateConj_perfect`: a perfect tensor on a bond `e` that crosses `S`, followed by the twirl at one site of
  `e`, maps `wallOp S` to `q/(q²-1) (wallOp (S ∪ e) + wallOp (S \ e)) - 1/(q²-1) (wallOp S + wallOp (S ∆ e))`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## A gate on a domain wall -/

/-- Operators on two copies of the two sites of an edge. -/
abbrev PairMat (q : ℕ) := Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ

/-- Conjugation with two copies of `g`. -/
def conjPair (g : UG (Fin q × Fin q)) (M : PairMat q) : PairMat q :=
  ((g : M2 q) ⊗ₖ (g : M2 q)) * M * ((g : M2 q) ⊗ₖ (g : M2 q))ᴴ

/-- If `w` commutes with `R'`, it can be moved out of `R (P w) R'`. -/
theorem mul_mul_right_comm_of_comm {ι : Type*} [Fintype ι] {R P w R' : Matrix ι ι ℂ} (h : w * R' = R' * w) :
    R * (P * w) * R' = R * P * R' * w := by
  rw [Matrix.mul_assoc R (P * w) R', Matrix.mul_assoc P w R', h, ← Matrix.mul_assoc P R' w,
    ← Matrix.mul_assoc R (P * R') w, ← Matrix.mul_assoc R P R']

/-- Every gate on an edge that does not cross `S` commutes with `wallOp S`. -/
theorem inRepCommutant_gate_wallOp {S : Finset (Fin n)} {e : Edge n} (he : ¬ IsConflict S e) :
    Rqc.InRepCommutant ((parRepA (n := n) (q := q) 2 0 Unit).comp (gateRep e)) (wallOp S) :=
  (Rqc.groupTwirl_eq_self_iff (haar (Fin q × Fin q))).1 (gateCE_wallOp S e he)

theorem gateConj_wallOp (e : Edge n) (g : UG (Fin q × Fin q)) (S : Finset (Fin n)) :
    gateConj e g (wallOp S) = pairJ e (conjPair g (pairWall e S)) * wallOp (S ∪ {e.1.1, e.1.2}) := by
  have hc : wallOp (S ∪ {e.1.1, e.1.2}) * (parRepA 2 0 Unit (gateRep e g) : TwoMat n q)ᴴ =
      (parRepA 2 0 Unit (gateRep e g) : TwoMat n q)ᴴ * wallOp (S ∪ {e.1.1, e.1.2}) :=
    (inRepCommutant_gate_wallOp (q := q) (not_isConflict_union_ends S e)).conjTranspose_comm g
  calc gateConj e g (wallOp S)
      = (parRepA 2 0 Unit (gateRep e g) : TwoMat n q) * (pairJ e (pairWall e S) * wallOp (S ∪ {e.1.1, e.1.2})) *
          (parRepA 2 0 Unit (gateRep e g) : TwoMat n q)ᴴ :=
        congrArg (fun M : TwoMat n q => (parRepA 2 0 Unit (gateRep e g) : TwoMat n q) * M *
          (parRepA 2 0 Unit (gateRep e g) : TwoMat n q)ᴴ) (wallOp_eq_pairJ_mul e S)
    _ = (parRepA 2 0 Unit (gateRep e g) : TwoMat n q) * pairJ e (pairWall e S) *
          (parRepA 2 0 Unit (gateRep e g) : TwoMat n q)ᴴ * wallOp (S ∪ {e.1.1, e.1.2}) :=
        mul_mul_right_comm_of_comm hc
    _ = _ := by
        rw [parRepA_gateRep_eq_pairJ, conjTranspose_pairJ, pairJ_mul, pairJ_mul, conjPair]

/-- `x` with the values of the two copies of the second site exchanged. -/
def flipSnd (x : (Fin q × Fin q) × (Fin q × Fin q)) : (Fin q × Fin q) × (Fin q × Fin q) :=
  ((x.1.1, x.2.2), (x.2.1, x.1.2))

/-- The identity on the first site and the swap of the two copies of the second site. -/
def swapSnd (q : ℕ) : PairMat q := Matrix.of fun x y => if y = flipSnd x then 1 else 0

theorem swapSnd_mul_apply (M : PairMat q) (x w : (Fin q × Fin q) × (Fin q × Fin q)) :
    (swapSnd q * M : PairMat q) x w = M (flipSnd x) w := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipSnd x)]
  · have h : swapSnd q x (flipSnd x) = 1 := ite_eq_left rfl
    rw [h, one_mul]
  · intro z _ hz
    have h : swapSnd q x z = 0 := ite_eq_right hz
    rw [h, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem mul_swapSnd_apply (M : PairMat q) (x w : (Fin q × Fin q) × (Fin q × Fin q)) :
    (M * swapSnd q : PairMat q) x w = M x (flipSnd w) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipSnd w)]
  · have h : swapSnd q (flipSnd w) w = 1 := ite_eq_left rfl
    rw [h, mul_one]
  · intro z _ hz
    have h : swapSnd q z w = 0 := ite_eq_right fun h' : w = flipSnd z => hz (congrArg flipSnd h').symm
    rw [h, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem pairWall_of_fst_mem {S : Finset (Fin n)} {e : Edge n} (h1 : e.1.1 ∈ S) (h2 : e.1.2 ∉ S) :
    pairWall e S = swapSnd q := by
  ext x y
  have hp : pairPerm e S x = flipSnd x := by
    simp only [pairPerm, flipSnd, h1, h2, ite_true, ite_false]
  show (if y = pairPerm e S x then (1 : ℂ) else 0) = if y = flipSnd x then 1 else 0
  rw [hp]

theorem pairWall_of_snd_mem {S : Finset (Fin n)} {e : Edge n} (h1 : e.1.1 ∉ S) (h2 : e.1.2 ∈ S) :
    pairWall e S = swapSnd q * Rqc.swapOp := by
  ext x y
  have hp : pairPerm e S x = ((flipSnd x).2, (flipSnd x).1) := by
    simp only [pairPerm, flipSnd, h1, h2, ite_true, ite_false]
  rw [Rqc.twirl2op_mul_swapOp_apply]
  show (if y = pairPerm e S x then (1 : ℂ) else 0) = if (y.2, y.1) = flipSnd x then 1 else 0
  rw [hp]
  exact if_congr ⟨fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
    fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩ rfl rfl

theorem conjPair_mul_swapOp (g : UG (Fin q × Fin q)) (M : PairMat q) :
    conjPair g (M * Rqc.swapOp) = conjPair g M * Rqc.swapOp :=
  mul_mul_right_comm_of_comm (Rqc.mul_conjTranspose_comm_of_comm (kronecker_mem_unitary g.2 g.2)
    (Rqc.twirl2op_swapOp_mul_kk g).symm)

theorem symmDiff_union_edge (S : Finset (Fin n)) (e : Edge n) :
    symmDiff S {e.1.1, e.1.2} ∪ {e.1.1, e.1.2} = S ∪ {e.1.1, e.1.2} := by
  ext x
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_symmDiff]
  tauto

/-- `wallOp S` and `wallOp (S ∆ e)` on a crossing edge `e`: one is `swapSnd`, the other `swapSnd * swapOp`. -/
theorem pairWall_cases {S : Finset (Fin n)} {e : Edge n} (he : IsConflict S e) :
    (pairWall e S = swapSnd q ∧ pairWall e (symmDiff S {e.1.1, e.1.2}) = swapSnd q * Rqc.swapOp) ∨
      (pairWall e S = swapSnd q * Rqc.swapOp ∧ pairWall e (symmDiff S {e.1.1, e.1.2}) = swapSnd q) := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨pairWall_of_fst_mem h1 h2,
      pairWall_of_snd_mem (by simp [Finset.mem_symmDiff, h1]) (by simp [Finset.mem_symmDiff, h2])⟩
  · exact Or.inr ⟨pairWall_of_snd_mem h1 h2,
      pairWall_of_fst_mem (by simp [Finset.mem_symmDiff, h1]) (by simp [Finset.mem_symmDiff, h2])⟩

/-! ### The gate SWAP -/

theorem swapTwo_kron_apply (x w : (Fin q × Fin q) × (Fin q × Fin q)) :
    ((swapTwo q : M2 q) ⊗ₖ (swapTwo q : M2 q)) x w =
      if x.1 = w.1.swap ∧ x.2 = w.2.swap then (1 : ℂ) else 0 := by
  show (if x.1 = w.1.swap then (1 : ℂ) else 0) * (if x.2 = w.2.swap then (1 : ℂ) else 0) = _
  rw [ite_zero_mul_ite_zero, mul_one]

theorem conjPair_swapTwo_swapSnd : conjPair (swapTwo q) (swapSnd q) = swapSnd q * Rqc.swapOp := by
  have h : ((swapTwo q : M2 q) ⊗ₖ (swapTwo q : M2 q)) * swapSnd q =
      swapSnd q * Rqc.swapOp * ((swapTwo q : M2 q) ⊗ₖ (swapTwo q : M2 q)) := by
    ext x w
    rw [mul_swapSnd_apply, Matrix.mul_assoc, swapSnd_mul_apply, Rqc.twirl2op_swapOp_mul_apply, swapTwo_kron_apply,
      swapTwo_kron_apply]
    refine if_congr ?_ rfl rfl
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
    obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := w
    show ((a, b) = (d', a') ∧ (c, d) = (b', c')) ↔ ((c, b) = (b', a') ∧ (a, d) = (d', c'))
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    tauto
  have hu : ((swapTwo q : M2 q) ⊗ₖ (swapTwo q : M2 q)) * ((swapTwo q : M2 q) ⊗ₖ (swapTwo q : M2 q))ᴴ = 1 :=
    Rqc.mul_conjTranspose_self_of_mem_unitaryGroup (kronecker_mem_unitary (swapTwo q).2 (swapTwo q).2)
  rw [conjPair, h, Matrix.mul_assoc, hu, Matrix.mul_one]

/-- **SWAP on a crossing bond exchanges the two sites of the bond in `S`.** -/
theorem gateConj_swapTwo {S : Finset (Fin n)} {e : Edge n} (he : IsConflict S e) :
    gateConj e (swapTwo q) (wallOp S) = wallOp (symmDiff S {e.1.1, e.1.2}) := by
  have h1 := gateConj_wallOp e (swapTwo q) S
  have h2 := wallOp_eq_pairJ_mul (q := q) e (symmDiff S {e.1.1, e.1.2})
  rw [symmDiff_union_edge] at h2
  rw [h1, h2]
  have h3 : conjPair (swapTwo q) (pairWall e S) = pairWall e (symmDiff S {e.1.1, e.1.2}) := by
    rcases pairWall_cases (q := q) he with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h', conjPair_swapTwo_swapSnd]
    · rw [h, h', conjPair_mul_swapOp, conjPair_swapTwo_swapSnd, Matrix.mul_assoc, Rqc.twirl2op_swapOp_mul_self,
        Matrix.mul_one]
  rw [h3]

/-! ### Sums over the legs of a perfect tensor -/

private theorem sum_factor_outer (p r : Fin q → Fin q → Fin q → ℂ) :
    ∑ u, ∑ v, ∑ c, ∑ d, p u c d * r v c d = ∑ c, ∑ d, (∑ u, p u c d) * ∑ v, r v c d := by
  calc ∑ u, ∑ v, ∑ c, ∑ d, p u c d * r v c d
      = ∑ u, ∑ c, ∑ v, ∑ d, p u c d * r v c d := Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ c, ∑ u, ∑ v, ∑ d, p u c d * r v c d := Finset.sum_comm
    _ = ∑ c, ∑ u, ∑ d, ∑ v, p u c d * r v c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ u, ∑ v, p u c d * r v c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => (Finset.sum_mul_sum _ _ _ _).symm

private theorem sum_factor_snd (p r : Fin q → Fin q → Fin q → ℂ) :
    ∑ c, ∑ d, ∑ c', ∑ d', p c d d' * r c' d d' = ∑ d, ∑ d', (∑ c, p c d d') * ∑ c', r c' d d' := by
  calc ∑ c, ∑ d, ∑ c', ∑ d', p c d d' * r c' d d'
      = ∑ d, ∑ c, ∑ c', ∑ d', p c d d' * r c' d d' := Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ d', ∑ c', p c d d' * r c' d d' :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ d, ∑ d', ∑ c, ∑ c', p c d d' * r c' d d' := Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => (Finset.sum_mul_sum _ _ _ _).symm

private theorem sum_factor_fst (p r : Fin q → Fin q → Fin q → ℂ) :
    ∑ c, ∑ d, ∑ c', ∑ d', p d' c c' * r d c c' = ∑ c, ∑ c', (∑ d', p d' c c') * ∑ d, r d c c' := by
  calc ∑ c, ∑ d, ∑ c', ∑ d', p d' c c' * r d c c'
      = ∑ c, ∑ c', ∑ d, ∑ d', p d' c c' * r d c c' := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ c', ∑ d', ∑ d, p d' c c' * r d c c' :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => (Finset.sum_mul_sum _ _ _ _).symm

private theorem sum_delta (P Q : Prop) [Decidable P] [Decidable Q] :
    ∑ c : Fin q, ∑ c' : Fin q, (if P ∧ c = c' then (1 : ℂ) else 0) * (if Q ∧ c' = c then (1 : ℂ) else 0) =
      (q : ℂ) * if P ∧ Q then 1 else 0 := by
  have h : ∀ c : Fin q, ∑ c' : Fin q, (if P ∧ c = c' then (1 : ℂ) else 0) * (if Q ∧ c' = c then (1 : ℂ) else 0) =
      if P ∧ Q then 1 else 0 := by
    intro c
    rw [Finset.sum_eq_single c]
    · rw [ite_zero_mul_ite_zero, mul_one]
      exact if_congr ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, rfl⟩, h.2, rfl⟩⟩ rfl rfl
    · intro c' _ hc
      rw [ite_eq_right fun h' : Q ∧ c' = c => hc h'.2, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Unitarity of the reshuffle `(ad | bc)`. -/
theorem perfect_sum_fst {W : UG (Fin q × Fin q)} (hW : IsPerfectTensor W) (b c f c' : Fin q) :
    ∑ u, ∑ d, (W : M2 q) (u, b) (c, d) * star ((W : M2 q) (u, f) (c', d)) = if b = f ∧ c = c' then 1 else 0 := by
  have h := congrFun (congrFun (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hW.1) (f, c')) (b, c)
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h
  have h1 : ∑ u, ∑ d, (W : M2 q) (u, b) (c, d) * star ((W : M2 q) (u, f) (c', d)) =
      ∑ u, ∑ d, star ((W : M2 q) (u, f) (c', d)) * (W : M2 q) (u, b) (c, d) :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
  refine h1.trans (Eq.trans h ?_)
  exact if_congr ⟨fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
    fun h => Prod.ext h.1.symm h.2.symm⟩ rfl rfl

/-- Unitarity of the reshuffle `(bd | ac)`. -/
theorem perfect_sum_snd {W : UG (Fin q × Fin q)} (hW : IsPerfectTensor W) (b d f d' : Fin q) :
    ∑ u, ∑ c, (W : M2 q) (u, b) (c, d) * star ((W : M2 q) (u, f) (c, d')) = if b = f ∧ d' = d then 1 else 0 := by
  have h := congrFun (congrFun (Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hW.2) (b, d)) (f, d')
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h
  refine Eq.trans h ?_
  exact if_congr ⟨fun h => ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩,
    fun h => Prod.ext h.1 h.2.symm⟩ rfl rfl

theorem conjPair_swapSnd_apply (W : UG (Fin q × Fin q)) (x y : (Fin q × Fin q) × (Fin q × Fin q)) :
    conjPair W (swapSnd q) x y = ∑ c, ∑ d, ∑ c', ∑ d', (W : M2 q) x.1 (c, d') * (W : M2 q) x.2 (c', d) *
      star ((W : M2 q) y.1 (c, d) * (W : M2 q) y.2 (c', d')) := by
  rw [conjPair, Matrix.mul_apply]
  have h : ∀ w, (((W : M2 q) ⊗ₖ (W : M2 q)) * swapSnd q : PairMat q) x w * ((W : M2 q) ⊗ₖ (W : M2 q))ᴴ w y =
      (W : M2 q) x.1 (w.1.1, w.2.2) * (W : M2 q) x.2 (w.2.1, w.1.2) *
        star ((W : M2 q) y.1 w.1 * (W : M2 q) y.2 w.2) := by
    intro w
    rw [mul_swapSnd_apply, Matrix.conjTranspose_apply]
    rfl
  rw [Finset.sum_congr rfl fun w _ => h w, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Fintype.sum_prod_type _

private theorem regroup_parallel (a b c d : ℂ) : a * b * star (c * d) = a * star c * (b * star d) := by
  rw [star_mul']
  ring

private theorem regroup_cross (a b c d : ℂ) : a * b * star (c * d) = a * star d * (b * star c) := by
  rw [star_mul']
  ring

theorem conjPair_swapSnd_trace {W : UG (Fin q × Fin q)} (hW : IsPerfectTensor W) (b b' f f' : Fin q) :
    ∑ u, ∑ v, conjPair W (swapSnd q) ((u, b), (v, b')) ((u, f), (v, f')) =
      (q : ℂ) * if b = f ∧ b' = f' then 1 else 0 := by
  have h1 : ∀ u v, conjPair W (swapSnd q) ((u, b), (v, b')) ((u, f), (v, f')) =
      ∑ d, ∑ d', (∑ c, (W : M2 q) (u, b) (c, d') * star ((W : M2 q) (u, f) (c, d))) *
        ∑ c', (W : M2 q) (v, b') (c', d) * star ((W : M2 q) (v, f') (c', d')) := by
    intro u v
    rw [conjPair_swapSnd_apply]
    refine Eq.trans ?_ (sum_factor_snd (fun c d d' => (W : M2 q) (u, b) (c, d') * star ((W : M2 q) (u, f) (c, d)))
      fun c' d d' => (W : M2 q) (v, b') (c', d) * star ((W : M2 q) (v, f') (c', d')))
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c' _ =>
      Finset.sum_congr rfl fun d' _ => regroup_parallel _ _ _ _
  refine Eq.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h1 u v) ?_
  refine Eq.trans (sum_factor_outer
    (fun u d d' => ∑ c, (W : M2 q) (u, b) (c, d') * star ((W : M2 q) (u, f) (c, d)))
    fun v d d' => ∑ c', (W : M2 q) (v, b') (c', d) * star ((W : M2 q) (v, f') (c', d'))) ?_
  refine Eq.trans (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ =>
    congrArg₂ (· * ·) (perfect_sum_snd hW b d' f d) (perfect_sum_snd hW b' d f' d')) ?_
  exact sum_delta (b = f) (b' = f')

theorem conjPair_swapSnd_trace_swap {W : UG (Fin q × Fin q)} (hW : IsPerfectTensor W) (b b' f f' : Fin q) :
    ∑ u, ∑ v, conjPair W (swapSnd q) ((u, b), (v, b')) ((v, f), (u, f')) =
      (q : ℂ) * if b = f' ∧ b' = f then 1 else 0 := by
  have h1 : ∀ u v, conjPair W (swapSnd q) ((u, b), (v, b')) ((v, f), (u, f')) =
      ∑ c, ∑ c', (∑ d', (W : M2 q) (u, b) (c, d') * star ((W : M2 q) (u, f') (c', d'))) *
        ∑ d, (W : M2 q) (v, b') (c', d) * star ((W : M2 q) (v, f) (c, d)) := by
    intro u v
    rw [conjPair_swapSnd_apply]
    refine Eq.trans ?_ (sum_factor_fst (fun d' c c' => (W : M2 q) (u, b) (c, d') * star ((W : M2 q) (u, f') (c', d')))
      fun d c c' => (W : M2 q) (v, b') (c', d) * star ((W : M2 q) (v, f) (c, d)))
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c' _ =>
      Finset.sum_congr rfl fun d' _ => regroup_cross _ _ _ _
  refine Eq.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h1 u v) ?_
  refine Eq.trans (sum_factor_outer
    (fun u c c' => ∑ d', (W : M2 q) (u, b) (c, d') * star ((W : M2 q) (u, f') (c', d')))
    fun v c c' => ∑ d, (W : M2 q) (v, b') (c', d) * star ((W : M2 q) (v, f) (c, d))) ?_
  refine Eq.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
    congrArg₂ (· * ·) (perfect_sum_fst hW b c f' c') (perfect_sum_fst hW b' c' f c)) ?_
  exact sum_delta (b = f') (b' = f)

/-- The two partial traces over the first site of a perfect tensor acting on `wallOp S`, `e` crossing `S`. -/
theorem conjPair_pairWall_trace {W : UG (Fin q × Fin q)} (hW : IsPerfectTensor W) {S : Finset (Fin n)} {e : Edge n}
    (he : IsConflict S e) :
    (∀ b b' f f' : Fin q, ∑ u, ∑ v, conjPair W (pairWall e S) ((u, b), (v, b')) ((u, f), (v, f')) =
        (q : ℂ) * if b = f ∧ b' = f' then 1 else 0) ∧
      ∀ b b' f f' : Fin q, ∑ u, ∑ v, conjPair W (pairWall e S) ((u, b), (v, b')) ((v, f), (u, f')) =
        (q : ℂ) * if b = f' ∧ b' = f then 1 else 0 := by
  rcases pairWall_cases (q := q) he with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    exact ⟨conjPair_swapSnd_trace hW, conjPair_swapSnd_trace_swap hW⟩
  · rw [h, conjPair_mul_swapOp]
    have hs : ∀ x y, (conjPair W (swapSnd q) * Rqc.swapOp : PairMat q) x y = conjPair W (swapSnd q) x (y.2, y.1) :=
      Rqc.twirl2op_mul_swapOp_apply _
    constructor
    · intro b b' f f'
      refine Eq.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hs _ _) ?_
      exact conjPair_swapSnd_trace_swap hW b b' f' f
    · intro b b' f f'
      refine Eq.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hs _ _) ?_
      exact conjPair_swapSnd_trace hW b b' f' f

/-! ### The one-site twirl of an operator on the two sites of an edge -/

/-- The one-site twirl at the first site, for an operator on the two copies of two sites. -/
def pairSiteAvg (A : PairMat q) : PairMat q := Matrix.of fun x y => ((q : ℂ) ^ 2 - 1)⁻¹ *
  (((∑ u, ∑ v, A ((u, x.1.2), (v, x.2.2)) ((u, y.1.2), (v, y.2.2))) -
      (∑ u, ∑ v, A ((u, x.1.2), (v, x.2.2)) ((v, y.1.2), (u, y.2.2))) / q) *
        (if x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 then 1 else 0) +
    ((∑ u, ∑ v, A ((u, x.1.2), (v, x.2.2)) ((v, y.1.2), (u, y.2.2))) -
      (∑ u, ∑ v, A ((u, x.1.2), (v, x.2.2)) ((u, y.1.2), (v, y.2.2))) / q) *
        (if x.1.1 = y.2.1 ∧ x.2.1 = y.1.1 then 1 else 0))

theorem pairJ_setSite (e : Edge n) (A : PairMat q) (a b : Two n q) (u v u' v' : Fin q) :
    pairJ e A (setSite e.1.1 a u v) (setSite e.1.1 b u' v') =
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 0 k = b.1.1 0 k then
        if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 1 k = b.1.1 1 k then
          A ((u, a.1.1 0 e.1.2), (v, a.1.1 1 e.1.2)) ((u', b.1.1 0 e.1.2), (v', b.1.1 1 e.1.2)) else 0 else 0 := by
  have p0 : ∀ (a : Two n q) (u v : Fin q), pairVal e (setSite e.1.1 a u v) 0 = (u, a.1.1 0 e.1.2) := fun a u v =>
    Prod.ext (setSite_zero_self e.1.1 a u v) (setSite_zero_of_ne e.2.symm a u v)
  have p1 : ∀ (a : Two n q) (u v : Fin q), pairVal e (setSite e.1.1 a u v) 1 = (v, a.1.1 1 e.1.2) := fun a u v =>
    Prod.ext (setSite_one_self e.1.1 a u v) (setSite_one_of_ne e.2.symm a u v)
  have i0 : (∀ k, k ≠ e.1.1 → k ≠ e.1.2 →
      (setSite e.1.1 a u v).1.1 0 k = (setSite e.1.1 b u' v').1.1 0 k) ↔
      ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 0 k = b.1.1 0 k := by
    refine forall_congr' fun k => imp_congr_right fun hk => imp_congr_right fun _ => ?_
    rw [setSite_zero_of_ne hk, setSite_zero_of_ne hk]
  have i1 : (∀ k, k ≠ e.1.1 → k ≠ e.1.2 →
      (setSite e.1.1 a u v).1.1 1 k = (setSite e.1.1 b u' v').1.1 1 k) ↔
      ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 1 k = b.1.1 1 k := by
    refine forall_congr' fun k => imp_congr_right fun hk => imp_congr_right fun _ => ?_
    rw [setSite_one_of_ne hk, setSite_one_of_ne hk]
  rw [pairJ, Matrix.of_apply, p0, p1, p0, p1]
  exact if_congr i0 (if_congr i1 rfl rfl) rfl

theorem regionCE_pairJ (hq : 2 ≤ q) (e : Edge n) (A : PairMat q) :
    regionCE 2 0 Unit {e.1.1} (pairJ e A) = pairJ e (pairSiteAvg A) := by
  ext a b
  rw [regionCE_site_apply hq]
  simp only [pairJ_setSite]
  show _ = if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 0 k = b.1.1 0 k then
    if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 1 k = b.1.1 1 k then
      pairSiteAvg A (pairVal e a 0, pairVal e a 1) (pairVal e b 0, pairVal e b 1) else 0 else 0
  by_cases h0 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 0 k = b.1.1 0 k
  · by_cases h1 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 1 k = b.1.1 1 k
    · simp only [ite_eq_left h0, ite_eq_left h1]
      rfl
    · simp only [ite_eq_right h1, ite_self, Finset.sum_const_zero, zero_div, sub_zero, zero_mul, add_zero, mul_zero]
  · simp only [ite_eq_right h0, Finset.sum_const_zero, zero_div, sub_zero, zero_mul, add_zero, mul_zero]

private theorem ite_eq_mul_of_iff {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : P ↔ Q ∧ R) :
    (if P then (1 : ℂ) else 0) = (if Q then (1 : ℂ) else 0) * (if R then (1 : ℂ) else 0) := by
  rw [ite_zero_mul_ite_zero, mul_one]
  exact if_congr h rfl rfl

private theorem perfect_arith {c a b i j : ℂ} (hc : c ≠ 0) :
    (c ^ 2 - 1)⁻¹ * ((c * a - c * b / c) * i + (c * b - c * a / c) * j) =
      c / (c ^ 2 - 1) * (i * a) + c / (c ^ 2 - 1) * (j * b) + -(c ^ 2 - 1)⁻¹ * (i * b) +
        -(c ^ 2 - 1)⁻¹ * (j * a) := by
  rw [mul_div_cancel_left₀ b hc, mul_div_cancel_left₀ a hc]
  ring

theorem pairSiteAvg_eq (hq : 2 ≤ q) {A : PairMat q}
    (ht : ∀ b b' f f' : Fin q, ∑ u, ∑ v, A ((u, b), (v, b')) ((u, f), (v, f')) =
      (q : ℂ) * if b = f ∧ b' = f' then 1 else 0)
    (hs : ∀ b b' f f' : Fin q, ∑ u, ∑ v, A ((u, b), (v, b')) ((v, f), (u, f')) =
      (q : ℂ) * if b = f' ∧ b' = f then 1 else 0) :
    pairSiteAvg A = ((q : ℂ) / ((q : ℂ) ^ 2 - 1)) • (1 : PairMat q) + ((q : ℂ) / ((q : ℂ) ^ 2 - 1)) • Rqc.swapOp +
      (-((q : ℂ) ^ 2 - 1)⁻¹) • swapSnd q + (-((q : ℂ) ^ 2 - 1)⁻¹) • (swapSnd q * Rqc.swapOp) := by
  have hq0 : (q : ℂ) ≠ 0 := Rqc.natCast_ne_zero_of_two_le hq
  ext x y
  have e1 : (1 : PairMat q) x y = (if x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 then (1 : ℂ) else 0) *
      (if x.1.2 = y.1.2 ∧ x.2.2 = y.2.2 then (1 : ℂ) else 0) := by
    rw [Matrix.one_apply]
    refine ite_eq_mul_of_iff ⟨fun h => ?_, fun h => ?_⟩
    · rw [h]
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2)
  have e2 : (Rqc.swapOp : PairMat q) x y = (if x.1.1 = y.2.1 ∧ x.2.1 = y.1.1 then (1 : ℂ) else 0) *
      (if x.1.2 = y.2.2 ∧ x.2.2 = y.1.2 then (1 : ℂ) else 0) := by
    show (if x.1 = y.2 ∧ x.2 = y.1 then (1 : ℂ) else 0) = _
    refine ite_eq_mul_of_iff ⟨fun h => ?_, fun h => ?_⟩
    · exact ⟨⟨congrArg Prod.fst h.1, congrArg Prod.fst h.2⟩, congrArg Prod.snd h.1, congrArg Prod.snd h.2⟩
    · exact ⟨Prod.ext h.1.1 h.2.1, Prod.ext h.1.2 h.2.2⟩
  have e3 : swapSnd q x y = (if x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 then (1 : ℂ) else 0) *
      (if x.1.2 = y.2.2 ∧ x.2.2 = y.1.2 then (1 : ℂ) else 0) := by
    show (if y = flipSnd x then (1 : ℂ) else 0) = _
    refine ite_eq_mul_of_iff ⟨fun h => ?_, fun h => ?_⟩
    · rw [h]
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · exact Prod.ext (Prod.ext h.1.1.symm h.2.2.symm) (Prod.ext h.1.2.symm h.2.1.symm)
  have e4 : (swapSnd q * Rqc.swapOp : PairMat q) x y = (if x.1.1 = y.2.1 ∧ x.2.1 = y.1.1 then (1 : ℂ) else 0) *
      (if x.1.2 = y.1.2 ∧ x.2.2 = y.2.2 then (1 : ℂ) else 0) := by
    rw [Rqc.twirl2op_mul_swapOp_apply]
    show (if (y.2, y.1) = flipSnd x then (1 : ℂ) else 0) = _
    refine ite_eq_mul_of_iff ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := congrArg (fun z : (Fin q × Fin q) × (Fin q × Fin q) => z.1) h
      have h2 := congrArg (fun z : (Fin q × Fin q) × (Fin q × Fin q) => z.2) h
      exact ⟨⟨(congrArg Prod.fst h1).symm, (congrArg Prod.fst h2).symm⟩,
        (congrArg Prod.snd h2).symm, (congrArg Prod.snd h1).symm⟩
    · exact Prod.ext (Prod.ext h.1.1.symm h.2.2.symm) (Prod.ext h.1.2.symm h.2.1.symm)
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, e1, e2, e3, e4, pairSiteAvg, Matrix.of_apply, ht, hs]
  simp only [smul_eq_mul]
  exact perfect_arith hq0

/-- **A perfect tensor on a crossing bond, followed by the twirl at one of its sites.** -/
theorem regionCE_gateConj_perfect (hq : 2 ≤ q) {W : UG (Fin q × Fin q)} (hW : IsPerfectTensor W)
    {S : Finset (Fin n)} {e : Edge n} (he : IsConflict S e) :
    regionCE 2 0 Unit {e.1.1} (gateConj e W (wallOp S)) =
      ((q : ℂ) / ((q : ℂ) ^ 2 - 1)) • (wallOp (S ∪ {e.1.1, e.1.2}) + wallOp (S \ {e.1.1, e.1.2})) -
        ((q : ℂ) ^ 2 - 1)⁻¹ • (wallOp S + wallOp (symmDiff S {e.1.1, e.1.2})) := by
  obtain ⟨ht, hs⟩ := conjPair_pairWall_trace hW he
  have h1 : regionCE 2 0 Unit {e.1.1} (gateConj e W (wallOp S)) =
      pairJ e (pairSiteAvg (conjPair W (pairWall e S))) * wallOp (S ∪ {e.1.1, e.1.2}) := by
    rw [gateConj_wallOp, ← regionCE_pairJ hq]
    exact Rqc.groupTwirl_mul_right _ (inRepCommutant_site_wallOp e.1.1 (S ∪ {e.1.1, e.1.2})) _
  have key : pairSiteAvg (conjPair W (pairWall e S)) =
      ((q : ℂ) / ((q : ℂ) ^ 2 - 1)) • (1 : PairMat q) + ((q : ℂ) / ((q : ℂ) ^ 2 - 1)) • Rqc.swapOp +
        (-((q : ℂ) ^ 2 - 1)⁻¹) • pairWall e S +
        (-((q : ℂ) ^ 2 - 1)⁻¹) • pairWall e (symmDiff S {e.1.1, e.1.2}) := by
    rw [pairSiteAvg_eq hq ht hs]
    rcases pairWall_cases (q := q) he with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    · rw [h, h']
      exact add_right_comm _ _ _
  have w1 : pairJ e (1 : PairMat q) * wallOp (S ∪ {e.1.1, e.1.2}) = wallOp (S ∪ {e.1.1, e.1.2}) := by
    rw [pairJ_one, Matrix.one_mul]
  have w2 : pairJ e (Rqc.swapOp : PairMat q) * wallOp (S ∪ {e.1.1, e.1.2}) = wallOp (S \ {e.1.1, e.1.2}) := by
    have h := wallOp_eq_pairJ_mul (q := q) e (S \ {e.1.1, e.1.2})
    rw [pairWall_sdiff, Finset.sdiff_union_self_eq_union] at h
    exact h.symm
  have w3 : pairJ e (pairWall (q := q) e S) * wallOp (S ∪ {e.1.1, e.1.2}) = wallOp S :=
    (wallOp_eq_pairJ_mul e S).symm
  have w4 : pairJ e (pairWall (q := q) e (symmDiff S {e.1.1, e.1.2})) * wallOp (S ∪ {e.1.1, e.1.2}) =
      wallOp (symmDiff S {e.1.1, e.1.2}) := by
    have h := wallOp_eq_pairJ_mul (q := q) e (symmDiff S {e.1.1, e.1.2})
    rw [symmDiff_union_edge] at h
    exact h.symm
  rw [h1, key, pairJ_add, pairJ_add, pairJ_add, pairJ_smul, pairJ_smul, pairJ_smul, pairJ_smul, Matrix.add_mul,
    Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, w1, w2, w3, w4]
  module

end StrongKDesign
