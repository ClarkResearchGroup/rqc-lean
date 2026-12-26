import Misc.Designs.ExactTwoDesigns.Design
import Misc.Designs.ExactTwoDesigns.PerfectTensor

/-!
# Exact strong 2-designs for qubits

Proof of `ExactQubitChain`: for even `n = 2 m ≥ 4` there is a joint law of the gates of `2 n + 1` layers on `n` qubits
that gives an exact strong 2-design. Two neighbouring qubits form one site of dimension `4` (`pairBits`), and the
circuit of `m` layers with the gates `exactGates m W` on `m` such sites is written with gates on neighbouring qubits.

* `groupTwirl_map_reindexUG`: a relabelling of the basis states keeps the property that the twirl is that of Haar
  measure.
* `bits_three`, `reindex_choice`: the identity, the swap and the perfect tensor `fourPerm` on two pairs of qubits are
  each a product of three layers of gates on neighbouring qubits.
* `chainGates_mul`, `reindex_layer`: a layer is multiplicative in its gates, so one layer on pairs is five layers on
  qubits: one-site gates, three layers for the choice, one-site gates.
* `exists_qubit_gates`: neighbouring layers of one-site gates are merged. So `m` layers on pairs are `4 m + 1` layers
  on qubits, for every choice of the factors of the dressed gates.
* `exactQubitChain`: the theorem.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Relabelling the basis states -/

/-- A relabelling of the basis states maps a law with the two-copy twirl of Haar measure to such a law. -/
theorem groupTwirl_map_reindexUG {m r : ℕ} (φ : Reg m r ≃ Reg n q) {ν : Measure (UG (Reg m r))}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure (ν.map (Rqc.reindexUG φ))]
    (h : Rqc.groupTwirl ν (parRepA 2 0 Unit) = haarCE 2 0 Unit) :
    Rqc.groupTwirl (ν.map (Rqc.reindexUG φ)) (parRepA (n := n) (q := q) 2 0 Unit) = haarCE 2 0 Unit := by
  let E : Two m r ≃ Two n q := (pairE m r).symm.trans ((Equiv.prodCongr φ φ).trans (pairE n q))
  have hR : ∀ U : UG (Reg m r), (parRepA 2 0 Unit (Rqc.reindexUG φ U) : TwoMat n q) =
      (parRepA 2 0 Unit U : TwoMat m r).submatrix E.symm E.symm := by
    intro U
    ext x y
    rw [Matrix.submatrix_apply, parRepA_two_apply, parRepA_two_apply]
    rfl
  have key : ∀ (η : Measure (UG (Reg m r))) [IsProbabilityMeasure η] (X : TwoMat n q) (i j : Two n q),
      ∫ V : UG (Reg n q), ((parRepA 2 0 Unit V : TwoMat n q) * X * (parRepA 2 0 Unit V : TwoMat n q)ᴴ) i j
          ∂(η.map (Rqc.reindexUG φ)) =
        Rqc.groupTwirl η (parRepA 2 0 Unit) (X.submatrix E E) (E.symm i) (E.symm j) := by
    intro η _ X i j
    have hF : Continuous fun V : UG (Reg n q) =>
        ((parRepA 2 0 Unit V : TwoMat n q) * X * (parRepA 2 0 Unit V : TwoMat n q)ᴴ) i j :=
      (Rqc.continuous_conj_rep (parRepA 2 0 Unit) X).matrix_elem i j
    have hX : X = (X.submatrix E E).submatrix E.symm E.symm := by
      rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    rw [Rqc.groupTwirl_apply, Rqc.mint, Matrix.of_apply]
    refine (integral_map (Rqc.continuous_reindexUG φ).measurable.aemeasurable hF.aestronglyMeasurable).trans ?_
    refine integral_congr_ae (.of_forall fun U => ?_)
    have h1 : (parRepA 2 0 Unit (Rqc.reindexUG φ U) : TwoMat n q) * X *
        (parRepA 2 0 Unit (Rqc.reindexUG φ U) : TwoMat n q)ᴴ =
          ((parRepA 2 0 Unit U : TwoMat m r) * X.submatrix E E * (parRepA 2 0 Unit U : TwoMat m r)ᴴ).submatrix
            E.symm E.symm := by
      rw [hR, conjTranspose_submatrix, ← submatrix_mul_equiv _ _ E.symm E.symm E.symm,
        ← submatrix_mul_equiv _ _ E.symm E.symm E.symm, ← hX]
    exact congrFun (congrFun h1 i) j
  refine LinearMap.ext fun X => Matrix.ext fun i j => ?_
  have h1 := key ν X i j
  have h2 := key (haar (Reg m r)) X i j
  have hmap : (haar (Reg m r)).map (Rqc.reindexUG φ) = haar (Reg n q) := Rqc.map_reindexUG_haarι φ
  rw [hmap] at h2
  have h3 : Rqc.groupTwirl ν (parRepA 2 0 Unit) (X.submatrix E E) (E.symm i) (E.symm j) =
      Rqc.groupTwirl (haar (Reg m r)) (parRepA 2 0 Unit) (X.submatrix E E) (E.symm i) (E.symm j) :=
    congrFun (congrFun (LinearMap.congr_fun h (X.submatrix E E)) (E.symm i)) (E.symm j)
  exact h1.trans (h3.trans h2.symm)

/-- The values `x j` of the pairs of qubits as `2 m` bits: `x j = 2 (bit 2 j) + (bit 2 j + 1)`. -/
def pairBits (m : ℕ) : Reg m 4 ≃ Reg (2 * m) 2 where
  toFun x i := if i.1 % 2 = 0 then ((finProdFinEquiv (m := 2) (n := 2)).symm (x ⟨i.1 / 2, by omega⟩)).1
    else ((finProdFinEquiv (m := 2) (n := 2)).symm (x ⟨i.1 / 2, by omega⟩)).2
  invFun y j := finProdFinEquiv (m := 2) (n := 2) (y ⟨2 * j.1, by omega⟩, y ⟨2 * j.1 + 1, by omega⟩)
  left_inv x := by
    funext j
    have e0 : 2 * j.1 % 2 = 0 := by omega
    have e1 : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
    have h0 : (⟨2 * j.1 / 2, by omega⟩ : Fin m) = j := Fin.ext (by show 2 * j.1 / 2 = j.1; omega)
    have h1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by show (2 * j.1 + 1) / 2 = j.1; omega)
    have a0 : (if 2 * j.1 % 2 = 0 then (fourBits (x ⟨2 * j.1 / 2, by omega⟩)).1
        else (fourBits (x ⟨2 * j.1 / 2, by omega⟩)).2) = (fourBits (x j)).1 := by rw [ite_eq_left e0, h0]
    have a1 : (if (2 * j.1 + 1) % 2 = 0 then (fourBits (x ⟨(2 * j.1 + 1) / 2, by omega⟩)).1
        else (fourBits (x ⟨(2 * j.1 + 1) / 2, by omega⟩)).2) = (fourBits (x j)).2 := by rw [ite_eq_right e1, h1]
    exact (congrArg fourBits.symm (congrArg₂ Prod.mk a0 a1)).trans (fourBits.symm_apply_apply (x j))
  right_inv y := by
    funext i
    have h := fourBits.apply_symm_apply (y ⟨2 * (i.1 / 2), by omega⟩, y ⟨2 * (i.1 / 2) + 1, by omega⟩)
    by_cases hi : i.1 % 2 = 0
    · have e : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * m)) = i := Fin.ext (by show 2 * (i.1 / 2) = i.1; omega)
      exact (ite_eq_left hi).trans ((congrArg Prod.fst h).trans (congrArg y e))
    · have e : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * m)) = i :=
        Fin.ext (by show 2 * (i.1 / 2) + 1 = i.1; omega)
      exact (ite_eq_right hi).trans ((congrArg Prod.snd h).trans (congrArg y e))

section Pairs

variable {m : ℕ}

private theorem pairBits_even (x : Reg m 4) {K : Fin m} {k : Fin (2 * m)} (h : k.1 = 2 * K.1) :
    pairBits m x k = (fourBits (x K)).1 := by
  have h1 : k.1 % 2 = 0 := by omega
  have h2 : (⟨k.1 / 2, by omega⟩ : Fin m) = K := Fin.ext (by show k.1 / 2 = K.1; omega)
  rw [← h2]
  exact ite_eq_left h1

private theorem pairBits_odd (x : Reg m 4) {K : Fin m} {k : Fin (2 * m)} (h : k.1 = 2 * K.1 + 1) :
    pairBits m x k = (fourBits (x K)).2 := by
  have h1 : ¬ k.1 % 2 = 0 := by omega
  have h2 : (⟨k.1 / 2, by omega⟩ : Fin m) = K := Fin.ext (by show k.1 / 2 = K.1; omega)
  rw [← h2]
  exact ite_eq_right h1

private theorem pairBits_symm_apply (y : Reg (2 * m) 2) {K : Fin m} {a b : Fin (2 * m)} (ha : a.1 = 2 * K.1)
    (hb : b.1 = 2 * K.1 + 1) : (pairBits m).symm y K = fourBits.symm (y a, y b) := by
  have e1 : a = ⟨2 * K.1, by omega⟩ := Fin.ext ha
  have e2 : b = ⟨2 * K.1 + 1, by omega⟩ := Fin.ext hb
  rw [e1, e2]
  rfl

/-- An operator on the pairs as an operator on the qubits. -/
private def pairHom (m : ℕ) : Matrix (Reg m 4) (Reg m 4) ℂ →* Matrix (Reg (2 * m) 2) (Reg (2 * m) 2) ℂ where
  toFun := Matrix.reindex (pairBits m) (pairBits m)
  map_one' := by simp [Matrix.reindex_apply]
  map_mul' := Rqc.reindex_mul_equiv (pairBits m)

end Pairs

/-! ## Products of lists -/

section Lists

variable {M N : Type*} [Monoid M] [Monoid N]

private theorem hom_ofFn (φ : M →* N) {k : ℕ} (g : Fin k → M) :
    φ (List.ofFn g).prod = (List.ofFn fun i => φ (g i)).prod := by
  have h : (List.ofFn g).map φ = List.ofFn (φ ∘ g) := by rw [List.map_ofFn]
  exact (map_list_prod φ _).trans (congrArg List.prod h)

/-- The product of the `a i * b i` is the product of the `a i` times the product of the `b i`, if factors with
different indices commute. -/
private theorem ofFn_prod_mul {k : ℕ} (a b : Fin k → M) (h : ∀ i j, i ≠ j → Commute (b i) (a j)) :
    (List.ofFn fun i => a i * b i).prod = (List.ofFn a).prod * (List.ofFn b).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Commute (b 0) (List.ofFn fun i : Fin k => a i.succ).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact h 0 i.succ (Fin.succ_ne_zero i).symm
    have h2 := ih (fun i => a i.succ) (fun i => b i.succ) fun i j hij =>
      h i.succ j.succ fun e => hij (Fin.succ_injective _ e)
    have e1 : (List.ofFn fun i => a i * b i).prod =
        a 0 * b 0 * (List.ofFn fun i : Fin k => a i.succ * b i.succ).prod := by
      rw [List.ofFn_succ, List.prod_cons]
    have e2 : (List.ofFn a).prod = a 0 * (List.ofFn fun i : Fin k => a i.succ).prod := by
      rw [List.ofFn_succ, List.prod_cons]
    have e3 : (List.ofFn b).prod = b 0 * (List.ofFn fun i : Fin k => b i.succ).prod := by
      rw [List.ofFn_succ, List.prod_cons]
    rw [e1, e2, e3, h2]
    exact h1.mul_mul_mul_comm _ _

private theorem ofFn_prod_single {k : ℕ} (f : Fin k → M) (i : Fin k) (h : ∀ j, j ≠ i → f j = 1) :
    (List.ofFn f).prod = f i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have h1 : (List.ofFn fun i : Fin k => f i.succ).prod = 1 := by
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        exact h j.succ (Fin.succ_ne_zero j)
      rw [h1, mul_one]
    · rw [h 0 (Fin.succ_ne_zero j).symm, one_mul]
      exact ih (fun i => f i.succ) j fun l hl => h l.succ fun e => hl (Fin.succ_injective _ e)

/-- The product `f (T - 1) * ⋯ * f 1 * f 0`. -/
private def desc (f : ℕ → M) : ℕ → M
  | 0 => 1
  | T + 1 => f T * desc f T

private theorem ofFn_reverse_prod (f : ℕ → M) (T : ℕ) :
    (List.ofFn fun t : Fin T => f t.1).reverse.prod = desc f T := by
  induction T with
  | zero => simp [desc]
  | succ T ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.prod_append, List.reverse_singleton,
      List.prod_singleton]
    exact congrArg (fun x => f T * x) ih

private theorem desc_four (f : ℕ → M) (K : ℕ) : desc f (4 * (K + 1)) =
    f (4 * K + 1 + 1 + 1) * (f (4 * K + 1 + 1) * (f (4 * K + 1) * (f (4 * K) * desc f (4 * K)))) := by
  have h : 4 * (K + 1) = 4 * K + 1 + 1 + 1 + 1 := by omega
  exact (congrArg (desc f) h).trans rfl

end Lists

/-! ## Layers of gates -/

/-- The gate `g` on the sites `(i, i + 1)`. -/
private def bondGate (i : Fin (n - 1)) (g : UG (Fin q × Fin q)) : Matrix (Reg n q) (Reg n q) ℂ :=
  embedGate (pathEdge n i) (g : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)

private theorem bondGate_one (i : Fin (n - 1)) : bondGate (q := q) i 1 = 1 := Mixed.embedGate_one

private theorem bondGate_mul (i : Fin (n - 1)) (g g' : UG (Fin q × Fin q)) :
    bondGate i (g * g') = bondGate i g * bondGate i g' :=
  (Mixed.embedGate_mul (e := pathEdge n i) (g : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) g').symm

private theorem not_touches_bond {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    ¬ Touches (pathEdge n i) (pathEdge n j) := by
  refine not_touches_iff.2 ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have h1 : i.1 = j.1 := (congrArg Fin.val e :)
    omega
  · have h1 : i.1 = j.1 + 1 := congrArg Fin.val e
    omega
  · have h1 : i.1 + 1 = j.1 := congrArg Fin.val e
    omega
  · have h1 : i.1 + 1 = j.1 + 1 := congrArg Fin.val e
    omega

private theorem commute_bondGate {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1)
    (g g' : UG (Fin q × Fin q)) : Commute (bondGate i g) (bondGate j g') :=
  embedGate_comm (not_touches_bond h) _ _

private theorem chainGates_eq (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)) :
    chainGates r h = (List.ofFn fun i : Fin (n - 1) => if i.1 % 2 = r then bondGate i (h i) else 1).prod := rfl

/-- A layer is multiplicative in its gates. -/
theorem chainGates_mul (r : ℕ) (h h' : Fin (n - 1) → UG (Fin q × Fin q)) :
    chainGates r (h * h') = chainGates r h * chainGates r h' := by
  have hc : ∀ i j : Fin (n - 1), i ≠ j → Commute (if i.1 % 2 = r then bondGate i (h' i) else 1)
      (if j.1 % 2 = r then bondGate j (h j) else 1) := by
    intro i j hij
    by_cases hi : i.1 % 2 = r
    · by_cases hj : j.1 % 2 = r
      · have h1 : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
        rw [ite_eq_left hi, ite_eq_left hj]
        exact commute_bondGate (by omega) _ _
      · rw [ite_eq_right hj]
        exact Commute.one_right _
    · rw [ite_eq_right hi]
      exact Commute.one_left _
  rw [chainGates_eq, chainGates_eq, chainGates_eq]
  refine Eq.trans ?_ (ofFn_prod_mul (fun j : Fin (n - 1) => if j.1 % 2 = r then bondGate j (h j) else 1)
    (fun i : Fin (n - 1) => if i.1 % 2 = r then bondGate i (h' i) else 1) hc)
  refine congrArg (fun f : Fin (n - 1) → Matrix (Reg n q) (Reg n q) ℂ => (List.ofFn f).prod) (funext fun i => ?_)
  by_cases hi : i.1 % 2 = r
  · simp only [ite_eq_left hi]
    exact bondGate_mul i (h i) (h' i)
  · simp only [ite_eq_right hi, mul_one]

theorem chainGates_one (r : ℕ) : chainGates r (1 : Fin (n - 1) → UG (Fin q × Fin q)) = 1 := by
  rw [chainGates_eq]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  by_cases hi : i.1 % 2 = r
  · simp only [ite_eq_left hi]
    exact bondGate_one i
  · simp only [ite_eq_right hi]

private theorem chainGates_ofFn (r : ℕ) {k : ℕ} (G : Fin k → Fin (n - 1) → UG (Fin q × Fin q)) :
    chainGates r (List.ofFn G).prod = (List.ofFn fun j => chainGates r (G j)).prod := by
  let φ : (Fin (n - 1) → UG (Fin q × Fin q)) →* Matrix (Reg n q) (Reg n q) ℂ :=
    { toFun := chainGates r
      map_one' := chainGates_one r
      map_mul' := chainGates_mul r }
  exact hom_ofFn φ G

/-- The gates of a layer with only one gate, `g` on the bond `i`. -/
private def oneGate (i : Fin (n - 1)) (g : UG (Fin q × Fin q)) : Fin (n - 1) → UG (Fin q × Fin q) :=
  fun k => if k = i then g else 1

private theorem continuous_oneGate (i : Fin (n - 1)) : Continuous (oneGate (q := q) i) :=
  continuous_pi fun _ => Continuous.if_const _ continuous_id continuous_const

private theorem chainGates_oneGate {r : ℕ} {i : Fin (n - 1)} (hi : i.1 % 2 = r) (g : UG (Fin q × Fin q)) :
    chainGates r (oneGate i g) = bondGate i g := by
  rw [chainGates_eq]
  refine (ofFn_prod_single _ i fun j hj => ?_).trans ?_
  · show (if j.1 % 2 = r then bondGate j (oneGate i g j) else 1) = 1
    have h1 : oneGate i g j = 1 := ite_eq_right hj
    by_cases hj' : j.1 % 2 = r
    · rw [ite_eq_left hj', h1]
      exact bondGate_one j
    · exact ite_eq_right hj'
  · show (if i.1 % 2 = r then bondGate i (oneGate i g i) else 1) = bondGate i g
    have h1 : oneGate i g i = g := ite_eq_left rfl
    rw [ite_eq_left hi, h1]

/-! ## Gates that permute the basis states -/

/-- The operator `|y⟩ ↦ |F y⟩`. -/
private def mapOp {X : Type*} [DecidableEq X] (F : X → X) : Matrix X X ℂ :=
  Matrix.of fun x y => if x = F y then 1 else 0

private theorem mapOp_apply {X : Type*} [DecidableEq X] (F : X → X) (x y : X) :
    mapOp F x y = if x = F y then 1 else 0 := rfl

private theorem mapOp_mul {X : Type*} [Fintype X] [DecidableEq X] (F G : X → X) :
    mapOp F * mapOp G = mapOp fun y => F (G y) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (G y)]
  · rw [mapOp_apply G, ite_eq_left (rfl : G y = G y), mul_one]
    rfl
  · intro z _ hz
    rw [mapOp_apply G, ite_eq_right hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The map `f` on the values at the sites `(i, i + 1)`. -/
private def bondMap (i : Fin (n - 1)) (f : Equiv.Perm (Fin q × Fin q)) (y : Reg n q) : Reg n q := fun k =>
  if k.1 = i.1 then (f (y (pathEdge n i).1.1, y (pathEdge n i).1.2)).1
  else if k.1 = i.1 + 1 then (f (y (pathEdge n i).1.1, y (pathEdge n i).1.2)).2 else y k

section BondMap

variable {i : Fin (n - 1)} (f : Equiv.Perm (Fin q × Fin q)) (y : Reg n q)

private theorem bondMap_fst {a b : Fin n} (ha : a.1 = i.1) (hb : b.1 = i.1 + 1) :
    bondMap i f y a = (f (y a, y b)).1 := by
  have e1 : (pathEdge n i).1.1 = a := Fin.ext ha.symm
  have e2 : (pathEdge n i).1.2 = b := Fin.ext hb.symm
  have h : bondMap i f y a = (f (y (pathEdge n i).1.1, y (pathEdge n i).1.2)).1 := ite_eq_left ha
  rw [h, e1, e2]

private theorem bondMap_snd {a b : Fin n} (ha : a.1 = i.1) (hb : b.1 = i.1 + 1) :
    bondMap i f y b = (f (y a, y b)).2 := by
  have hb' : ¬ b.1 = i.1 := by omega
  have e1 : (pathEdge n i).1.1 = a := Fin.ext ha.symm
  have e2 : (pathEdge n i).1.2 = b := Fin.ext hb.symm
  have h : bondMap i f y b = (f (y (pathEdge n i).1.1, y (pathEdge n i).1.2)).2 :=
    (ite_eq_right hb').trans (ite_eq_left hb)
  rw [h, e1, e2]

private theorem bondMap_off {k : Fin n} (h1 : k.1 ≠ i.1) (h2 : k.1 ≠ i.1 + 1) : bondMap i f y k = y k :=
  (ite_eq_right h1).trans (ite_eq_right h2)

end BondMap

private theorem bondGate_permGate (i : Fin (n - 1)) (f : Equiv.Perm (Fin q × Fin q)) :
    bondGate i (permGate f) = mapOp (bondMap i f) := by
  ext x y
  have b1 := bondMap_fst (i := i) f y (a := (pathEdge n i).1.1) (b := (pathEdge n i).1.2) rfl rfl
  have b2 := bondMap_snd (i := i) f y (a := (pathEdge n i).1.1) (b := (pathEdge n i).1.2) rfl rfl
  rw [bondGate, embedGate_apply, permGate_apply, mapOp_apply]
  by_cases hx : x = bondMap i f y
  · have h1 : ∀ k, k ≠ (pathEdge n i).1.1 → k ≠ (pathEdge n i).1.2 → x k = y k := fun k k1 k2 => by
      rw [hx]
      exact bondMap_off (i := i) (k := k) f y (fun e => k1 (Fin.ext e)) fun e => k2 (Fin.ext e)
    have h2 : (x (pathEdge n i).1.1, x (pathEdge n i).1.2) = f (y (pathEdge n i).1.1, y (pathEdge n i).1.2) := by
      rw [hx]
      exact Prod.ext b1 b2
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hx]
  · rw [ite_eq_right hx]
    by_cases h1 : ∀ k, k ≠ (pathEdge n i).1.1 → k ≠ (pathEdge n i).1.2 → x k = y k
    · have h2 : ¬ (x (pathEdge n i).1.1, x (pathEdge n i).1.2) =
          f (y (pathEdge n i).1.1, y (pathEdge n i).1.2) := by
        intro h2
        refine hx (funext fun k => ?_)
        by_cases k1 : k = (pathEdge n i).1.1
        · rw [k1]
          exact (congrArg Prod.fst h2).trans b1.symm
        by_cases k2 : k = (pathEdge n i).1.2
        · rw [k2]
          exact (congrArg Prod.snd h2).trans b2.symm
        · rw [bondMap_off (i := i) (k := k) f y (fun e => k1 (Fin.ext e)) fun e => k2 (Fin.ext e)]
          exact h1 k k1 k2
      rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

/-! ## One gate on two pairs as three layers on four qubits -/

/-- In bits, `(x, y) ↦ (y, x + y)`. -/
private def bitShear : Equiv.Perm (Fin 2 × Fin 2) where
  toFun x := (x.2, x.1 + x.2)
  invFun z := (z.1 + z.2, z.1)
  left_inv := by
    rintro ⟨a, b⟩
    revert a b
    decide +kernel
  right_inv := by
    rintro ⟨a, b⟩
    revert a b
    decide +kernel

/-- The three choices for the gate `g` of a dressed gate: identity, swap, perfect tensor. -/
private def choicePerm : Fin 3 → Equiv.Perm (Fin 4 × Fin 4) := ![Equiv.refl _, Equiv.prodComm _ _, fourPerm]

/-- The gates on qubits for the three choices: `bitGate c` in the first and the third layer, its inverse in the second
layer. -/
private def bitGate : Fin 3 → Equiv.Perm (Fin 2 × Fin 2) := ![Equiv.refl _, Equiv.prodComm _ _, bitShear]

private theorem choice_eq : ∀ c : Fin 3,
    (![1, swapTwo 4, permGate fourPerm] : Fin 3 → UG (Fin 4 × Fin 4)) c = permGate (choicePerm c)
  | 0 => Subtype.ext (Matrix.ext fun a b =>
      show (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) a b = if a = b then 1 else 0 from Matrix.one_apply)
  | 1 => rfl
  | 2 => rfl

/-- On four bits `a, b | d, e`: the map `choicePerm c` is `bitGate c` on the middle bits, then its inverse on the first
two and on the last two bits, then `bitGate c` on the middle bits. -/
private theorem bits_three : ∀ (c : Fin 3) (a b d e : Fin 2),
    fourBits (choicePerm c (fourBits.symm (a, b), fourBits.symm (d, e))).1 =
        (((bitGate c).symm (a, (bitGate c (b, d)).1)).1,
          (bitGate c (((bitGate c).symm (a, (bitGate c (b, d)).1)).2,
            ((bitGate c).symm ((bitGate c (b, d)).2, e)).1)).1) ∧
      fourBits (choicePerm c (fourBits.symm (a, b), fourBits.symm (d, e))).2 =
        ((bitGate c (((bitGate c).symm (a, (bitGate c (b, d)).1)).2,
            ((bitGate c).symm ((bitGate c (b, d)).2, e)).1)).2,
          ((bitGate c).symm ((bitGate c (b, d)).2, e)).2) := by
  decide +kernel

section Pairs

variable {m : ℕ}

private theorem pairHom_mapOp (F : Reg m 4 → Reg m 4) :
    pairHom m (mapOp F) = mapOp fun y => pairBits m (F ((pairBits m).symm y)) := by
  ext x y
  show mapOp F ((pairBits m).symm x) ((pairBits m).symm y) = _
  rw [mapOp_apply, mapOp_apply]
  exact if_congr (pairBits m).symm_apply_eq rfl rfl

/-- The map `choicePerm c` on the pairs `(j, j + 1)` in terms of the qubits. -/
private theorem pairBits_bondMap {j : Fin (m - 1)} {i₀ i₁ i₂ : Fin (2 * m - 1)} (h₀ : i₀.1 = 2 * j.1)
    (h₁ : i₁.1 = 2 * j.1 + 1) (h₂ : i₂.1 = 2 * j.1 + 2) (c : Fin 3) (y : Reg (2 * m) 2) :
    pairBits m (bondMap j (choicePerm c) ((pairBits m).symm y)) = bondMap i₁ (bitGate c)
      (bondMap i₀ (bitGate c).symm (bondMap i₂ (bitGate c).symm (bondMap i₁ (bitGate c) y))) := by
  have hj := j.2
  -- the four qubits and the two pairs
  obtain ⟨s0, e0⟩ : ∃ s : Fin (2 * m), s.1 = 2 * j.1 := ⟨⟨2 * j.1, by omega⟩, rfl⟩
  obtain ⟨s1, e1⟩ : ∃ s : Fin (2 * m), s.1 = 2 * j.1 + 1 := ⟨⟨2 * j.1 + 1, by omega⟩, rfl⟩
  obtain ⟨s2, e2⟩ : ∃ s : Fin (2 * m), s.1 = 2 * j.1 + 2 := ⟨⟨2 * j.1 + 2, by omega⟩, rfl⟩
  obtain ⟨s3, e3⟩ : ∃ s : Fin (2 * m), s.1 = 2 * j.1 + 3 := ⟨⟨2 * j.1 + 3, by omega⟩, rfl⟩
  obtain ⟨J0, f0⟩ : ∃ J : Fin m, J.1 = j.1 := ⟨⟨j.1, by omega⟩, rfl⟩
  obtain ⟨J1, f1⟩ : ∃ J : Fin m, J.1 = j.1 + 1 := ⟨⟨j.1 + 1, by omega⟩, rfl⟩
  -- the three layers
  obtain ⟨z1, hz1⟩ : ∃ z, z = bondMap i₁ (bitGate c) y := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z, z = bondMap i₂ (bitGate c).symm z1 := ⟨_, rfl⟩
  obtain ⟨z3, hz3⟩ : ∃ z, z = bondMap i₀ (bitGate c).symm z2 := ⟨_, rfl⟩
  rw [← hz1, ← hz2, ← hz3]
  have a0 : z1 s0 = y s0 := by rw [hz1]; exact bondMap_off _ _ (by omega) (by omega)
  have a1 : z1 s1 = (bitGate c (y s1, y s2)).1 := by rw [hz1]; exact bondMap_fst _ _ (by omega) (by omega)
  have a2 : z1 s2 = (bitGate c (y s1, y s2)).2 := by rw [hz1]; exact bondMap_snd _ _ (by omega) (by omega)
  have a3 : z1 s3 = y s3 := by rw [hz1]; exact bondMap_off _ _ (by omega) (by omega)
  have b0 : z2 s0 = z1 s0 := by rw [hz2]; exact bondMap_off _ _ (by omega) (by omega)
  have b1 : z2 s1 = z1 s1 := by rw [hz2]; exact bondMap_off _ _ (by omega) (by omega)
  have b2 : z2 s2 = ((bitGate c).symm (z1 s2, z1 s3)).1 := by
    rw [hz2]; exact bondMap_fst _ _ (by omega) (by omega)
  have b3 : z2 s3 = ((bitGate c).symm (z1 s2, z1 s3)).2 := by
    rw [hz2]; exact bondMap_snd _ _ (by omega) (by omega)
  have c0 : z3 s0 = ((bitGate c).symm (z2 s0, z2 s1)).1 := by
    rw [hz3]; exact bondMap_fst _ _ (by omega) (by omega)
  have c1 : z3 s1 = ((bitGate c).symm (z2 s0, z2 s1)).2 := by
    rw [hz3]; exact bondMap_snd _ _ (by omega) (by omega)
  have c2 : z3 s2 = z2 s2 := by rw [hz3]; exact bondMap_off _ _ (by omega) (by omega)
  have c3 : z3 s3 = z2 s3 := by rw [hz3]; exact bondMap_off _ _ (by omega) (by omega)
  have d0 : bondMap i₁ (bitGate c) z3 s0 = z3 s0 := bondMap_off _ _ (by omega) (by omega)
  have d1 : bondMap i₁ (bitGate c) z3 s1 = (bitGate c (z3 s1, z3 s2)).1 := bondMap_fst _ _ (by omega) (by omega)
  have d2 : bondMap i₁ (bitGate c) z3 s2 = (bitGate c (z3 s1, z3 s2)).2 := bondMap_snd _ _ (by omega) (by omega)
  have d3 : bondMap i₁ (bitGate c) z3 s3 = z3 s3 := bondMap_off _ _ (by omega) (by omega)
  -- the gate on the pairs
  obtain ⟨X, hX⟩ : ∃ X, X = bondMap j (choicePerm c) ((pairBits m).symm y) := ⟨_, rfl⟩
  rw [← hX]
  have y0 : (pairBits m).symm y J0 = fourBits.symm (y s0, y s1) := pairBits_symm_apply y (by omega) (by omega)
  have y1 : (pairBits m).symm y J1 = fourBits.symm (y s2, y s3) := pairBits_symm_apply y (by omega) (by omega)
  have x0 : X J0 = (choicePerm c (fourBits.symm (y s0, y s1), fourBits.symm (y s2, y s3))).1 := by
    rw [hX, bondMap_fst (a := J0) (b := J1) _ _ f0 f1, y0, y1]
  have x1 : X J1 = (choicePerm c (fourBits.symm (y s0, y s1), fourBits.symm (y s2, y s3))).2 := by
    rw [hX, bondMap_snd (a := J0) (b := J1) _ _ f0 f1, y0, y1]
  obtain ⟨B1, B2⟩ := bits_three c (y s0) (y s1) (y s2) (y s3)
  have p0 : pairBits m X s0 = (fourBits (X J0)).1 := pairBits_even X (by omega)
  have p1 : pairBits m X s1 = (fourBits (X J0)).2 := pairBits_odd X (by omega)
  have p2 : pairBits m X s2 = (fourBits (X J1)).1 := pairBits_even X (by omega)
  have p3 : pairBits m X s3 = (fourBits (X J1)).2 := pairBits_odd X (by omega)
  funext k
  by_cases k0 : k.1 = 2 * j.1
  · rw [show k = s0 from Fin.ext (k0.trans e0.symm)]
    simp only [p0, x0, B1, d0, c0, b0, b1, a0, a1]
  by_cases k1 : k.1 = 2 * j.1 + 1
  · rw [show k = s1 from Fin.ext (k1.trans e1.symm)]
    simp only [p1, x0, B1, d1, c1, c2, b0, b1, b2, a0, a1, a2, a3]
  by_cases k2 : k.1 = 2 * j.1 + 2
  · rw [show k = s2 from Fin.ext (k2.trans e2.symm)]
    simp only [p2, x1, B2, d2, c1, c2, b0, b1, b2, a0, a1, a2, a3]
  by_cases k3 : k.1 = 2 * j.1 + 3
  · rw [show k = s3 from Fin.ext (k3.trans e3.symm)]
    simp only [p3, x1, B2, d3, c3, b3, a2, a3]
  -- the other qubits do not change
  have hk := k.2
  obtain ⟨K, hK⟩ : ∃ K : Fin m, K.1 = k.1 / 2 := ⟨⟨k.1 / 2, by omega⟩, rfl⟩
  have xK : X K = (pairBits m).symm y K := by rw [hX]; exact bondMap_off _ _ (by omega) (by omega)
  have w1 : pairBits m X k = pairBits m ((pairBits m).symm y) k := by
    rcases Nat.mod_two_eq_zero_or_one k.1 with h | h
    · rw [pairBits_even X (K := K) (k := k) (by omega), pairBits_even _ (K := K) (k := k) (by omega), xK]
    · rw [pairBits_odd X (K := K) (k := k) (by omega), pairBits_odd _ (K := K) (k := k) (by omega), xK]
  have w2 : bondMap i₁ (bitGate c) z3 k = z3 k := bondMap_off _ _ (by omega) (by omega)
  have w3 : z3 k = z2 k := by rw [hz3]; exact bondMap_off _ _ (by omega) (by omega)
  have w4 : z2 k = z1 k := by rw [hz2]; exact bondMap_off _ _ (by omega) (by omega)
  have w5 : z1 k = y k := by rw [hz1]; exact bondMap_off _ _ (by omega) (by omega)
  rw [w1, Equiv.apply_symm_apply, w2, w3, w4, w5]

private theorem reindex_choice {j : Fin (m - 1)} {i₀ i₁ i₂ : Fin (2 * m - 1)} (h₀ : i₀.1 = 2 * j.1)
    (h₁ : i₁.1 = 2 * j.1 + 1) (h₂ : i₂.1 = 2 * j.1 + 2) (c : Fin 3) :
    pairHom m (bondGate j (permGate (choicePerm c))) = bondGate i₁ (permGate (bitGate c)) *
      (bondGate i₀ (permGate (bitGate c).symm) * bondGate i₂ (permGate (bitGate c).symm)) *
        bondGate i₁ (permGate (bitGate c)) := by
  rw [bondGate_permGate j, bondGate_permGate i₀, bondGate_permGate i₁, bondGate_permGate i₂, pairHom_mapOp, mapOp_mul,
    mapOp_mul, mapOp_mul]
  exact congrArg mapOp (funext fun y => pairBits_bondMap h₀ h₁ h₂ c y)

/-- A one-site gate on a pair, as a gate on two qubits. -/
private def siteGate (u : UG (Fin 4)) : UG (Fin 2 × Fin 2) := Rqc.reindexUG fourBits u

private theorem reindex_local {j : Fin (m - 1)} {i₀ i₂ : Fin (2 * m - 1)} (h₀ : i₀.1 = 2 * j.1)
    (h₂ : i₂.1 = 2 * j.1 + 2) (x : UG (Fin 4) × UG (Fin 4)) :
    pairHom m (bondGate j (localGate x)) = bondGate i₀ (siteGate x.1) * bondGate i₂ (siteGate x.2) := by
  have ht : ¬ Touches (pathEdge (2 * m) i₀) (pathEdge (2 * m) i₂) := not_touches_bond (Or.inl (by omega))
  ext y y'
  rw [bondGate, bondGate, bondGate, embedGate_mul_embedGate ht]
  show embedGate (pathEdge m j) (localGate x : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) ((pairBits m).symm y)
    ((pairBits m).symm y') = _
  rw [embedGate_apply]
  have s1 : ∀ z : Reg (2 * m) 2, (pairBits m).symm z (pathEdge m j).1.1 =
      fourBits.symm (z (pathEdge (2 * m) i₀).1.1, z (pathEdge (2 * m) i₀).1.2) := fun z =>
    pairBits_symm_apply z (K := (pathEdge m j).1.1) (a := (pathEdge (2 * m) i₀).1.1) (b := (pathEdge (2 * m) i₀).1.2)
      (show i₀.1 = 2 * j.1 from h₀) (show i₀.1 + 1 = 2 * j.1 + 1 by omega)
  have s2 : ∀ z : Reg (2 * m) 2, (pairBits m).symm z (pathEdge m j).1.2 =
      fourBits.symm (z (pathEdge (2 * m) i₂).1.1, z (pathEdge (2 * m) i₂).1.2) := fun z =>
    pairBits_symm_apply z (K := (pathEdge m j).1.2) (a := (pathEdge (2 * m) i₂).1.1) (b := (pathEdge (2 * m) i₂).1.2)
      (show i₂.1 = 2 * (j.1 + 1) by omega) (show i₂.1 + 1 = 2 * (j.1 + 1) + 1 by omega)
  refine if_congr ⟨fun h k k1 k2 k3 k4 => ?_, fun h K K1 K2 => ?_⟩ ?_ rfl
  · have k1' : k.1 ≠ i₀.1 := fun e => k1 (Fin.ext e)
    have k2' : k.1 ≠ i₀.1 + 1 := fun e => k2 (Fin.ext e)
    have k3' : k.1 ≠ i₂.1 := fun e => k3 (Fin.ext e)
    have k4' : k.1 ≠ i₂.1 + 1 := fun e => k4 (Fin.ext e)
    have hk := k.2
    obtain ⟨K, hK⟩ : ∃ K : Fin m, K.1 = k.1 / 2 := ⟨⟨k.1 / 2, by omega⟩, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : Fin (2 * m), a.1 = 2 * K.1 := ⟨⟨2 * K.1, by omega⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin (2 * m), b.1 = 2 * K.1 + 1 := ⟨⟨2 * K.1 + 1, by omega⟩, rfl⟩
    have h5 := h K
      (fun e => by
        have e' : K.1 = j.1 := congrArg Fin.val e
        omega)
      (fun e => by
        have e' : K.1 = j.1 + 1 := congrArg Fin.val e
        omega)
    rw [pairBits_symm_apply y ha hb, pairBits_symm_apply y' ha hb] at h5
    have h6 := Prod.ext_iff.1 (fourBits.symm.injective h5)
    rcases (show k.1 = a.1 ∨ k.1 = b.1 by omega) with e | e
    · rw [Fin.ext e]
      exact h6.1
    · rw [Fin.ext e]
      exact h6.2
  · have K1' : K.1 ≠ j.1 := fun e => K1 (Fin.ext e)
    have K2' : K.1 ≠ j.1 + 1 := fun e => K2 (Fin.ext e)
    have hK := K.2
    have off : ∀ k : Fin (2 * m), k.1 / 2 = K.1 → y k = y' k := by
      intro k hk
      refine h k (fun e => ?_) (fun e => ?_) (fun e => ?_) (fun e => ?_)
      · have e' : k.1 = i₀.1 := congrArg Fin.val e
        omega
      · have e' : k.1 = i₀.1 + 1 := congrArg Fin.val e
        omega
      · have e' : k.1 = i₂.1 := congrArg Fin.val e
        omega
      · have e' : k.1 = i₂.1 + 1 := congrArg Fin.val e
        omega
    obtain ⟨a, ha⟩ : ∃ a : Fin (2 * m), a.1 = 2 * K.1 := ⟨⟨2 * K.1, by omega⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin (2 * m), b.1 = 2 * K.1 + 1 := ⟨⟨2 * K.1 + 1, by omega⟩, rfl⟩
    rw [pairBits_symm_apply y ha hb, pairBits_symm_apply y' ha hb, off a (by omega), off b (by omega)]
  · rw [s1 y, s1 y', s2 y, s2 y']
    rfl

/-! ## One layer on pairs as five layers on qubits -/

/-- The bond `2 j + a` of the qubits, for the bond `j` of the pairs. -/
private def subBond (j : Fin (m - 1)) (a : ℕ) (ha : a ≤ 2) : Fin (2 * m - 1) :=
  ⟨2 * j.1 + a, by have := j.2; omega⟩

/-- The gates on qubits for the one-site gates `x j` on the pairs `j, j + 1`, for the bonds `j` of the layer `r`. -/
private def evenGates (r : ℕ) (x : Fin (m - 1) → UG (Fin 4) × UG (Fin 4)) : Fin (2 * m - 1) → UG (Fin 2 × Fin 2) :=
  (List.ofFn fun j : Fin (m - 1) => if j.1 % 2 = r then
    oneGate (subBond j 0 (by omega)) (siteGate (x j).1) * oneGate (subBond j 2 (by omega)) (siteGate (x j).2)
    else 1).prod

/-- The gates of the first and of the third layer for the choices `c j`. -/
private def outerGates (r : ℕ) (c : Fin (m - 1) → Fin 3) : Fin (2 * m - 1) → UG (Fin 2 × Fin 2) :=
  (List.ofFn fun j : Fin (m - 1) => if j.1 % 2 = r then
    oneGate (subBond j 1 (by omega)) (permGate (bitGate (c j))) else 1).prod

/-- The gates of the second layer for the choices `c j`. -/
private def innerGates (r : ℕ) (c : Fin (m - 1) → Fin 3) : Fin (2 * m - 1) → UG (Fin 2 × Fin 2) :=
  (List.ofFn fun j : Fin (m - 1) => if j.1 % 2 = r then
    oneGate (subBond j 0 (by omega)) (permGate (bitGate (c j)).symm) *
      oneGate (subBond j 2 (by omega)) (permGate (bitGate (c j)).symm) else 1).prod

private theorem subBond_mod (j : Fin (m - 1)) (a : ℕ) (ha : a ≤ 2) : (subBond j a ha).1 % 2 = a % 2 := by
  show (2 * j.1 + a) % 2 = a % 2
  omega

private theorem chainGates_even (j : Fin (m - 1)) (g g' : UG (Fin 2 × Fin 2)) :
    chainGates 0 (oneGate (subBond j 0 (by omega)) g * oneGate (subBond j 2 (by omega)) g') =
      bondGate (subBond j 0 (by omega)) g * bondGate (subBond j 2 (by omega)) g' := by
  have h0 : (subBond j 0 (by omega)).1 % 2 = 0 := subBond_mod j 0 _
  have h2 : (subBond j 2 (by omega)).1 % 2 = 0 := subBond_mod j 2 _
  rw [chainGates_mul, chainGates_oneGate h0, chainGates_oneGate h2]

private theorem pairHom_chainGates (r : ℕ) (h : Fin (m - 1) → UG (Fin 4 × Fin 4)) : pairHom m (chainGates r h) =
    (List.ofFn fun j : Fin (m - 1) => pairHom m (if j.1 % 2 = r then bondGate j (h j) else 1)).prod := by
  rw [chainGates_eq]
  exact hom_ofFn (pairHom m) fun j : Fin (m - 1) => if j.1 % 2 = r then bondGate j (h j) else 1

private theorem reindex_localLayer (r : ℕ) (x : Fin (m - 1) → UG (Fin 4) × UG (Fin 4)) :
    pairHom m (chainGates r fun j => localGate (x j)) = chainGates 0 (evenGates r x) := by
  rw [pairHom_chainGates, evenGates, chainGates_ofFn]
  refine congrArg (fun f : Fin (m - 1) → Matrix (Reg (2 * m) 2) (Reg (2 * m) 2) ℂ => (List.ofFn f).prod)
    (funext fun j => ?_)
  by_cases hj : j.1 % 2 = r
  · simp only [ite_eq_left hj]
    rw [chainGates_even]
    have h0 : (subBond j 0 (by omega)).1 = 2 * j.1 := rfl
    have h2 : (subBond j 2 (by omega)).1 = 2 * j.1 + 2 := rfl
    exact reindex_local h0 h2 (x j)
  · simp only [ite_eq_right hj]
    rw [map_one, chainGates_one]

/-- The operator of the bond `j` in the first and the third layer. -/
private def outerOp (r : ℕ) (c : Fin (m - 1) → Fin 3) (j : Fin (m - 1)) : Matrix (Reg (2 * m) 2) (Reg (2 * m) 2) ℂ :=
  if j.1 % 2 = r then bondGate (subBond j 1 (by omega)) (permGate (bitGate (c j))) else 1

/-- The operator of the bond `j` in the second layer. -/
private def innerOp (r : ℕ) (c : Fin (m - 1) → Fin 3) (j : Fin (m - 1)) : Matrix (Reg (2 * m) 2) (Reg (2 * m) 2) ℂ :=
  if j.1 % 2 = r then bondGate (subBond j 0 (by omega)) (permGate (bitGate (c j)).symm) *
    bondGate (subBond j 2 (by omega)) (permGate (bitGate (c j)).symm) else 1

private theorem chainGates_outerGates (r : ℕ) (c : Fin (m - 1) → Fin 3) :
    chainGates 1 (outerGates r c) = (List.ofFn (outerOp r c)).prod := by
  rw [outerGates, chainGates_ofFn]
  refine congrArg (fun f : Fin (m - 1) → Matrix (Reg (2 * m) 2) (Reg (2 * m) 2) ℂ => (List.ofFn f).prod)
    (funext fun j => ?_)
  by_cases hj : j.1 % 2 = r
  · have h1 : (subBond j 1 (by omega)).1 % 2 = 1 := subBond_mod j 1 _
    rw [outerOp, ite_eq_left hj, ite_eq_left hj, chainGates_oneGate h1]
  · rw [outerOp, ite_eq_right hj, ite_eq_right hj, chainGates_one]

private theorem chainGates_innerGates (r : ℕ) (c : Fin (m - 1) → Fin 3) :
    chainGates 0 (innerGates r c) = (List.ofFn (innerOp r c)).prod := by
  rw [innerGates, chainGates_ofFn]
  refine congrArg (fun f : Fin (m - 1) → Matrix (Reg (2 * m) 2) (Reg (2 * m) 2) ℂ => (List.ofFn f).prod)
    (funext fun j => ?_)
  by_cases hj : j.1 % 2 = r
  · rw [innerOp, ite_eq_left hj, ite_eq_left hj, chainGates_even]
  · rw [innerOp, ite_eq_right hj, ite_eq_right hj, chainGates_one]

/-- Two bonds of the pairs in the same layer have bonds of the qubits without a common site. -/
private theorem commute_subBond {i j : Fin (m - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) {a b : ℕ} (ha : a ≤ 2)
    (hb : b ≤ 2) (hab : a = 1 ∨ b = 1) (g g' : UG (Fin 2 × Fin 2)) :
    Commute (bondGate (subBond i a ha) g) (bondGate (subBond j b hb) g') := by
  refine commute_bondGate ?_ g g'
  show 2 * i.1 + a + 2 ≤ 2 * j.1 + b ∨ 2 * j.1 + b + 2 ≤ 2 * i.1 + a
  omega

private theorem commute_ops (r : ℕ) (c : Fin (m - 1) → Fin 3) {i j : Fin (m - 1)} (hij : i ≠ j) :
    Commute (outerOp r c i) (outerOp r c j) ∧ Commute (innerOp r c i) (outerOp r c j) := by
  unfold outerOp innerOp
  by_cases hj : j.1 % 2 = r
  · by_cases hi : i.1 % 2 = r
    · have h1 : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
      have h2 : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 := by omega
      rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hj]
      exact ⟨commute_subBond h2 _ _ (Or.inr rfl) _ _,
        (commute_subBond h2 _ _ (Or.inr rfl) _ _).mul_left (commute_subBond h2 _ _ (Or.inr rfl) _ _)⟩
    · rw [ite_eq_right hi, ite_eq_right hi]
      exact ⟨Commute.one_left _, Commute.one_left _⟩
  · rw [ite_eq_right hj]
    exact ⟨Commute.one_right _, Commute.one_right _⟩

private theorem reindex_choiceLayer (r : ℕ) (c : Fin (m - 1) → Fin 3) :
    pairHom m (chainGates r fun j => permGate (choicePerm (c j))) =
      chainGates 1 (outerGates r c) * chainGates 0 (innerGates r c) * chainGates 1 (outerGates r c) := by
  have h1 : (List.ofFn fun j => outerOp r c j * innerOp r c j).prod =
      (List.ofFn (outerOp r c)).prod * (List.ofFn (innerOp r c)).prod :=
    ofFn_prod_mul _ _ fun i j hij => (commute_ops r c hij).2
  have h2 : (List.ofFn fun j => outerOp r c j * innerOp r c j * outerOp r c j).prod =
      (List.ofFn fun j => outerOp r c j * innerOp r c j).prod * (List.ofFn (outerOp r c)).prod :=
    ofFn_prod_mul (fun j => outerOp r c j * innerOp r c j) (outerOp r c) fun i j hij =>
      (commute_ops r c hij).1.mul_right (commute_ops r c hij.symm).2.symm
  rw [chainGates_outerGates, chainGates_innerGates, ← h1, ← h2, pairHom_chainGates]
  refine congrArg (fun f : Fin (m - 1) → Matrix (Reg (2 * m) 2) (Reg (2 * m) 2) ℂ => (List.ofFn f).prod)
    (funext fun j => ?_)
  by_cases hj : j.1 % 2 = r
  · rw [outerOp, innerOp, ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
    have h0 : (subBond j 0 (by omega)).1 = 2 * j.1 := rfl
    have h1 : (subBond j 1 (by omega)).1 = 2 * j.1 + 1 := rfl
    have h2 : (subBond j 2 (by omega)).1 = 2 * j.1 + 2 := rfl
    exact reindex_choice h0 h1 h2 (c j)
  · rw [outerOp, innerOp, ite_eq_right hj, ite_eq_right hj, ite_eq_right hj, map_one, mul_one, mul_one]

end Pairs

/-! ## The circuit -/

/-- The data of one dressed gate: `(u₁, u₂)`, the choice of `g` among `1`, swap, `W`, and `(v₁, v₂)`. -/
abbrev GateData := (UG (Fin 4) × UG (Fin 4)) × Fin 3 × (UG (Fin 4) × UG (Fin 4))

/-- The dressed gate `(u₁ ⊗ u₂) g (v₁ ⊗ v₂)` with the data `d`. -/
def ofData (W : UG (Fin 4 × Fin 4)) (d : GateData) : UG (Fin 4 × Fin 4) :=
  localGate d.1 * ![1, swapTwo 4, W] d.2.1 * localGate d.2.2

section Circuit

variable {m : ℕ}

private theorem reindex_layer (r : ℕ) (d : Fin (m - 1) → GateData) :
    pairHom m (chainGates r fun j => ofData (permGate fourPerm) (d j)) =
      chainGates 0 (evenGates r fun j => (d j).1) *
        (chainGates 1 (outerGates r fun j => (d j).2.1) * chainGates 0 (innerGates r fun j => (d j).2.1) *
          chainGates 1 (outerGates r fun j => (d j).2.1)) * chainGates 0 (evenGates r fun j => (d j).2.2) := by
  have h : (fun j => ofData (permGate fourPerm) (d j)) = (fun j => localGate (d j).1) *
      (fun j => permGate (choicePerm (d j).2.1)) * fun j => localGate (d j).2.2 := by
    funext j
    exact congrArg (fun g => localGate (d j).1 * g * localGate (d j).2.2) (choice_eq (d j).2.1)
  rw [h, chainGates_mul, chainGates_mul, map_mul, map_mul, reindex_localLayer r fun j => (d j).1,
    reindex_localLayer r fun j => (d j).2.2, reindex_choiceLayer r fun j => (d j).2.1]

variable (ω : Fin m → Fin (m - 1) → GateData)

/-- The gates for the `v` of the pair layer `k`, and `1` if there is no such layer. -/
private def vGates (k : ℕ) : Fin (2 * m - 1) → UG (Fin 2 × Fin 2) :=
  if h : k < m then evenGates (k % 2) fun j => (ω ⟨k, h⟩ j).2.2 else 1

/-- The gates for the `u` of the pair layer `k - 1`, and `1` if there is no such layer. -/
private def uGates : ℕ → Fin (2 * m - 1) → UG (Fin 2 × Fin 2)
  | 0 => 1
  | k + 1 => if h : k < m then evenGates (k % 2) fun j => (ω ⟨k, h⟩ j).1 else 1

private def oGates (k : ℕ) : Fin (2 * m - 1) → UG (Fin 2 × Fin 2) :=
  if h : k < m then outerGates (k % 2) fun j => (ω ⟨k, h⟩ j).2.1 else 1

private def iGates (k : ℕ) : Fin (2 * m - 1) → UG (Fin 2 × Fin 2) :=
  if h : k < m then innerGates (k % 2) fun j => (ω ⟨k, h⟩ j).2.1 else 1

/-- The gates of the qubit layer `t`. The pair layer `k` gives the layers `4 k + 1`, `4 k + 2`, `4 k + 3` and parts of
the layers `4 k` and `4 k + 4`. -/
private def qubitGates (t : ℕ) : Fin (2 * m - 1) → UG (Fin 2 × Fin 2) :=
  if t % 4 = 0 then vGates ω (t / 4) * uGates ω (t / 4)
  else if t % 4 = 2 then iGates ω (t / 4) else oGates ω (t / 4)

/-- The qubit layer `t`. -/
private def qubitLayer (t : ℕ) : Matrix (Reg (2 * m) 2) (Reg (2 * m) 2) ℂ := chainGates (t % 2) (qubitGates ω t)

/-- The pair layer `k`. -/
private def pairLayer (k : ℕ) : Matrix (Reg m 4) (Reg m 4) ℂ :=
  if h : k < m then chainGates (k % 2) fun j => ofData (permGate fourPerm) (ω ⟨k, h⟩ j) else 1

private theorem qubitLayer_zero (K : ℕ) :
    qubitLayer ω (4 * K) = chainGates 0 (vGates ω K) * chainGates 0 (uGates ω K) := by
  have h1 : 4 * K % 2 = 0 := by omega
  have h2 : 4 * K % 4 = 0 := by omega
  have h3 : 4 * K / 4 = K := by omega
  rw [qubitLayer, qubitGates, h1, ite_eq_left h2, h3, chainGates_mul]

private theorem qubitLayer_one (K : ℕ) : qubitLayer ω (4 * K + 1) = chainGates 1 (oGates ω K) := by
  have h1 : (4 * K + 1) % 2 = 1 := by omega
  have h2 : ¬ (4 * K + 1) % 4 = 0 := by omega
  have h3 : ¬ (4 * K + 1) % 4 = 2 := by omega
  have h4 : (4 * K + 1) / 4 = K := by omega
  rw [qubitLayer, qubitGates, h1, ite_eq_right h2, ite_eq_right h3, h4]

private theorem qubitLayer_two (K : ℕ) : qubitLayer ω (4 * K + 1 + 1) = chainGates 0 (iGates ω K) := by
  have h1 : (4 * K + 1 + 1) % 2 = 0 := by omega
  have h2 : ¬ (4 * K + 1 + 1) % 4 = 0 := by omega
  have h3 : (4 * K + 1 + 1) % 4 = 2 := by omega
  have h4 : (4 * K + 1 + 1) / 4 = K := by omega
  rw [qubitLayer, qubitGates, h1, ite_eq_right h2, ite_eq_left h3, h4]

private theorem qubitLayer_three (K : ℕ) : qubitLayer ω (4 * K + 1 + 1 + 1) = chainGates 1 (oGates ω K) := by
  have h1 : (4 * K + 1 + 1 + 1) % 2 = 1 := by omega
  have h2 : ¬ (4 * K + 1 + 1 + 1) % 4 = 0 := by omega
  have h3 : ¬ (4 * K + 1 + 1 + 1) % 4 = 2 := by omega
  have h4 : (4 * K + 1 + 1 + 1) / 4 = K := by omega
  rw [qubitLayer, qubitGates, h1, ite_eq_right h2, ite_eq_right h3, h4]

/-- After `4 K` qubit layers, only the `u` of the last pair layer are missing. -/
private theorem uGates_mul_desc (K : ℕ) (hK : K ≤ m) :
    chainGates 0 (uGates ω K) * desc (qubitLayer ω) (4 * K) = pairHom m (desc (pairLayer ω) K) := by
  induction K with
  | zero =>
    show chainGates 0 (1 : Fin (2 * m - 1) → UG (Fin 2 × Fin 2)) * 1 = pairHom m 1
    rw [chainGates_one, map_one, mul_one]
  | succ K ih =>
    have hK' : K < m := hK
    have hu : uGates ω (K + 1) = evenGates (K % 2) fun j => (ω ⟨K, hK'⟩ j).1 := dite_eq_left hK'
    have hv : vGates ω K = evenGates (K % 2) fun j => (ω ⟨K, hK'⟩ j).2.2 := dite_eq_left hK'
    have ho : oGates ω K = outerGates (K % 2) fun j => (ω ⟨K, hK'⟩ j).2.1 := dite_eq_left hK'
    have hi : iGates ω K = innerGates (K % 2) fun j => (ω ⟨K, hK'⟩ j).2.1 := dite_eq_left hK'
    have hp : pairLayer ω K = chainGates (K % 2) fun j => ofData (permGate fourPerm) (ω ⟨K, hK'⟩ j) := dite_eq_left hK'
    have h1 : pairHom m (pairLayer ω K) = chainGates 0 (uGates ω (K + 1)) *
        (chainGates 1 (oGates ω K) * chainGates 0 (iGates ω K) * chainGates 1 (oGates ω K)) *
          chainGates 0 (vGates ω K) := by
      rw [hu, hv, ho, hi, hp]
      exact reindex_layer (K % 2) (ω ⟨K, hK'⟩)
    have h2 : desc (pairLayer ω) (K + 1) = pairLayer ω K * desc (pairLayer ω) K := rfl
    rw [desc_four, qubitLayer_three, qubitLayer_two, qubitLayer_one, qubitLayer_zero, h2, map_mul, h1,
      ← ih hK'.le]
    simp only [mul_assoc]

private theorem chainCircuit_zero_eq {T : ℕ} (g : GateArray n q T) (f : ℕ → Matrix (Reg n q) (Reg n q) ℂ)
    (hf : ∀ t : Fin T, f t.1 = chainGates (t.1 % 2) (g t)) : chainCircuit 0 g = desc f T := by
  rw [← ofFn_reverse_prod, chainCircuit]
  refine congrArg (fun F : Fin T → Matrix (Reg n q) (Reg n q) ℂ => (List.ofFn F).reverse.prod) (funext fun t => ?_)
  rw [Nat.zero_add, hf]

/-! ### The gates are measurable functions of the data -/

private theorem continuous_evenGates (r : ℕ) : Continuous (evenGates (m := m) r) := by
  have h1 : evenGates (m := m) r = fun x => ((List.finRange (m - 1)).map fun j : Fin (m - 1) => if j.1 % 2 = r then
      oneGate (subBond j 0 (by omega)) (siteGate (x j).1) * oneGate (subBond j 2 (by omega)) (siteGate (x j).2)
      else 1).prod := funext fun x => by rw [evenGates, List.ofFn_eq_map]
  rw [h1]
  refine continuous_list_prod _ fun j _ => ?_
  have hs : Continuous siteGate := Rqc.continuous_reindexUG fourBits
  have h2 : Continuous fun x : Fin (m - 1) → UG (Fin 4) × UG (Fin 4) =>
      oneGate (subBond j 0 (by omega)) (siteGate (x j).1) :=
    (continuous_oneGate _).comp (hs.comp (continuous_fst.comp (continuous_apply j)))
  have h3 : Continuous fun x : Fin (m - 1) → UG (Fin 4) × UG (Fin 4) =>
      oneGate (subBond j 2 (by omega)) (siteGate (x j).2) :=
    (continuous_oneGate _).comp (hs.comp (continuous_snd.comp (continuous_apply j)))
  exact Continuous.if_const _ (h2.mul h3) continuous_const

private theorem measurable_gates {F : ℕ → (Fin (m - 1) → GateData) → Fin (2 * m - 1) → UG (Fin 2 × Fin 2)}
    (hF : ∀ r, Measurable (F r)) (k : ℕ) : Measurable fun ω : Fin m → Fin (m - 1) → GateData =>
      if h : k < m then F (k % 2) (ω ⟨k, h⟩) else 1 := by
  by_cases h : k < m
  · simp only [dite_eq_left h]
    exact (hF (k % 2)).comp (measurable_pi_apply _)
  · simp only [dite_eq_right h]
    exact measurable_const

/-- Functions of the choices in a pair layer are measurable, because there are finitely many choices. -/
private theorem measurable_choice (G : ℕ → (Fin (m - 1) → Fin 3) → Fin (2 * m - 1) → UG (Fin 2 × Fin 2)) (r : ℕ) :
    Measurable fun d : Fin (m - 1) → GateData => G r fun j => (d j).2.1 :=
  (measurable_of_finite (G r)).comp (measurable_pi_iff.2 fun j =>
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j)))

private theorem measurable_mul_gates {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {v u : Ω → Fin N → UG (Fin 2 × Fin 2)}
    (hv : Measurable v) (hu : Measurable u) : Measurable fun ω => v ω * u ω := by
  have hm : Continuous fun p : UG (Fin 2 × Fin 2) × UG (Fin 2 × Fin 2) => p.1 * p.2 :=
    continuous_fst.mul continuous_snd
  exact measurable_pi_iff.2 fun i => hm.measurable.comp
    (((measurable_pi_apply i).comp hv).prodMk ((measurable_pi_apply i).comp hu))

private theorem measurable_qubitGates (t : ℕ) :
    Measurable fun ω : Fin m → Fin (m - 1) → GateData => qubitGates ω t := by
  have hv : ∀ k, Measurable fun ω : Fin m → Fin (m - 1) → GateData => vGates ω k :=
    measurable_gates (F := fun r d => evenGates r fun j => (d j).2.2) fun r =>
      (continuous_evenGates r).measurable.comp (measurable_pi_iff.2 fun j =>
        measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))
  have hu : ∀ k, Measurable fun ω : Fin m → Fin (m - 1) → GateData => uGates ω k
    | 0 => measurable_const
    | k + 1 => measurable_gates (F := fun r d => evenGates r fun j => (d j).1) (fun r =>
        (continuous_evenGates r).measurable.comp (measurable_pi_iff.2 fun j =>
          measurable_fst.comp (measurable_pi_apply j))) k
  unfold qubitGates
  by_cases h0 : t % 4 = 0
  · simp only [ite_eq_left h0]
    exact measurable_mul_gates (hv (t / 4)) (hu (t / 4))
  · by_cases h2 : t % 4 = 2
    · simp only [ite_eq_right h0, ite_eq_left h2]
      exact measurable_gates (F := fun r d => innerGates r fun j => (d j).2.1) (measurable_choice innerGates) (t / 4)
    · simp only [ite_eq_right h0, ite_eq_right h2]
      exact measurable_gates (F := fun r d => outerGates r fun j => (d j).2.1) (measurable_choice outerGates) (t / 4)

end Circuit

/-- **The circuit on pairs is a circuit on qubits**: for one perfect tensor `W` and every choice `ω` of the factors of
the dressed gates, `m` layers on `m` pairs of qubits are `4 m + 1` layers of gates on neighbouring qubits. -/
theorem exists_qubit_gates : ∃ W : UG (Fin 4 × Fin 4), IsPerfectTensor W ∧ ∀ m : ℕ, 2 ≤ m →
    ∃ γ : (Fin m → Fin (m - 1) → GateData) → GateArray (2 * m) 2 (2 * (2 * m) + 1), Measurable γ ∧
      ∀ ω, chainCircuit 0 (γ ω) =
        Matrix.reindex (pairBits m) (pairBits m) (chainCircuit 0 fun t i => ofData W (ω t i)) := by
  refine ⟨permGate fourPerm, isPerfectTensor_fourPerm, fun m _ => ⟨fun ω t => qubitGates ω t.1, ?_, fun ω => ?_⟩⟩
  · exact measurable_pi_iff.2 fun t => measurable_qubitGates t.1
  · have h1 : chainCircuit 0 (fun t : Fin (2 * (2 * m) + 1) => qubitGates ω t.1) =
        desc (qubitLayer ω) (2 * (2 * m) + 1) := chainCircuit_zero_eq _ _ fun t => rfl
    have h2 : chainCircuit 0 (fun t i => ofData (permGate fourPerm) (ω t i)) = desc (pairLayer ω) m :=
      chainCircuit_zero_eq _ _ fun t => dite_eq_left t.2
    have h3 : 2 * (2 * m) = 4 * m := by omega
    have h4 : desc (qubitLayer ω) (4 * m + 1) = qubitLayer ω (4 * m) * desc (qubitLayer ω) (4 * m) := rfl
    have h5 : vGates ω m = 1 := dite_eq_right (lt_irrefl m)
    have h6 : desc (qubitLayer ω) (2 * (2 * m) + 1) = pairHom m (desc (pairLayer ω) m) := by
      rw [h3, h4, qubitLayer_zero, h5, chainGates_one, one_mul]
      exact uGates_mul_desc ω m le_rfl
    exact h1.trans (h6.trans (congrArg (pairHom m) h2).symm)

/-! ## The law of the data -/

/-- The law of the choice among `1`, swap and `W` in `gateMix W b`. -/
private def choiceLaw (b : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (1 - ((4 : ℕ) : ℝ) ^ 2 * b) • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac 1 +
    ENNReal.ofReal ((((4 : ℕ) : ℝ) ^ 2 - 1) * b) • Measure.dirac 2

private theorem map_choiceLaw (W : UG (Fin 4 × Fin 4)) (b : ℝ) :
    (choiceLaw b).map ![1, swapTwo 4, W] = gateMix W b := by
  have hf : Measurable (![1, swapTwo 4, W] : Fin 3 → UG (Fin 4 × Fin 4)) := measurable_of_finite _
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hf hs]
  simp only [choiceLaw, gateMix, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (hf hs)]
  rfl

/-- The law of the data of a dressed gate with swap probability `b`. -/
private def dataLaw (b : ℝ) : Measure GateData :=
  ((haar (Fin 4)).prod (haar (Fin 4))).prod ((choiceLaw b).prod ((haar (Fin 4)).prod (haar (Fin 4))))

private theorem isProbabilityMeasure_choiceLaw {b : ℝ} (h0 : 0 ≤ b) (h1 : ((4 : ℕ) : ℝ) ^ 2 * b ≤ 1) :
    IsProbabilityMeasure (choiceLaw b) := by
  have h2 := (isProbabilityMeasure_gateMix (q := 4) (by norm_num) (swapTwo 4) h0 h1).measure_univ
  rw [← map_choiceLaw, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ] at h2
  exact ⟨h2⟩

private theorem isProbabilityMeasure_dataLaw {b : ℝ} (h0 : 0 ≤ b) (h1 : ((4 : ℕ) : ℝ) ^ 2 * b ≤ 1) :
    IsProbabilityMeasure (dataLaw b) := by
  have h := isProbabilityMeasure_choiceLaw h0 h1
  unfold dataLaw
  infer_instance

/-- The factors of a dressed gate as a function of its data. -/
private theorem measurable_factors (W : UG (Fin 4 × Fin 4)) : Measurable
    (Prod.map id (Prod.map ![1, swapTwo 4, W] id) :
      GateData → (UG (Fin 4) × UG (Fin 4)) × (UG (Fin 4 × Fin 4) × (UG (Fin 4) × UG (Fin 4)))) := by
  have hG : Measurable (![1, swapTwo 4, W] : Fin 3 → UG (Fin 4 × Fin 4)) := measurable_of_finite _
  have h : Measurable fun d : GateData => (d.1, ((![1, swapTwo 4, W] : Fin 3 → UG (Fin 4 × Fin 4)) d.2.1, d.2.2)) :=
    measurable_fst.prodMk ((hG.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  exact h

private theorem ofData_eq (W : UG (Fin 4 × Fin 4)) : ofData W =
    (fun x : (UG (Fin 4) × UG (Fin 4)) × (UG (Fin 4 × Fin 4) × (UG (Fin 4) × UG (Fin 4))) =>
      localGate x.1 * x.2.1 * localGate x.2.2) ∘ Prod.map id (Prod.map ![1, swapTwo 4, W] id) := by
  funext d
  rfl

private theorem measurable_ofData (W : UG (Fin 4 × Fin 4)) : Measurable (ofData W) := by
  rw [ofData_eq]
  exact continuous_dressed.measurable.comp (measurable_factors W)

private theorem map_ofData (W : UG (Fin 4 × Fin 4)) {b : ℝ} (h0 : 0 ≤ b) (h1 : ((4 : ℕ) : ℝ) ^ 2 * b ≤ 1) :
    (dataLaw b).map (ofData W) = dressedGate W b := by
  have hc := isProbabilityMeasure_choiceLaw h0 h1
  have hG : Measurable (![1, swapTwo 4, W] : Fin 3 → UG (Fin 4 × Fin 4)) := measurable_of_finite _
  have hid : Measurable (id : UG (Fin 4) × UG (Fin 4) → UG (Fin 4) × UG (Fin 4)) := measurable_id
  have hGi : Measurable (Prod.map ![1, swapTwo 4, W] id :
      Fin 3 × (UG (Fin 4) × UG (Fin 4)) → UG (Fin 4 × Fin 4) × (UG (Fin 4) × UG (Fin 4))) := by
    have h : Measurable fun x : Fin 3 × (UG (Fin 4) × UG (Fin 4)) =>
        ((![1, swapTwo 4, W] : Fin 3 → UG (Fin 4 × Fin 4)) x.1, x.2) := (hG.comp measurable_fst).prodMk measurable_snd
    exact h
  have e1 := Measure.map_prod_map (choiceLaw b) ((haar (Fin 4)).prod (haar (Fin 4))) hG hid
  rw [Measure.map_id, map_choiceLaw] at e1
  have e2 := Measure.map_prod_map ((haar (Fin 4)).prod (haar (Fin 4)))
    ((choiceLaw b).prod ((haar (Fin 4)).prod (haar (Fin 4)))) hid hGi
  rw [Measure.map_id, ← e1] at e2
  rw [dressedGate, e2]
  exact (Measure.map_map continuous_dressed.measurable (measurable_factors W)).symm

private theorem pi_map_eq {N : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (ν : Fin N → Measure Y) {f : X → Y} (hf : Measurable f)
    (h : ∀ i, (μ i).map f = ν i) : (Measure.pi μ).map (fun x i => f (x i)) = Measure.pi ν := by
  have hf' : ∀ i, AEMeasurable f (μ i) := fun i => hf.aemeasurable
  exact (Measure.pi_map_pi hf').trans (congrArg Measure.pi (funext h))

/-! ## The theorem -/

/-- **Qubits: an exact strong 2-design in `2 n + 1` layers**, for even `n ≥ 4`. -/
theorem exactQubitChain : ExactQubitChain := by
  intro n hn hev
  obtain ⟨m, hm⟩ := hev
  obtain rfl : n = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨W, hW, hγ⟩ := exists_qubit_gates
  obtain ⟨γ, hγ1, hγ2⟩ := hγ m hm2
  have hb : ∀ u : ℕ, 0 ≤ swapWeight 4 u ∧ ((4 : ℕ) : ℝ) ^ 2 * swapWeight 4 u ≤ 1 :=
    swapWeight_bounds (q := 4) (by norm_num)
  -- the swap probabilities, the law of the data of all gates, and its image
  obtain ⟨b, hbt⟩ : ∃ b : Fin m → Fin (m - 1) → ℝ, b = fun t i => swapWeight 4 (crossGap m t.1 i.1) := ⟨_, rfl⟩
  have hb0 : ∀ t i, 0 ≤ b t i := fun t i => by rw [hbt]; exact (hb _).1
  have hb1 : ∀ t i, ((4 : ℕ) : ℝ) ^ 2 * b t i ≤ 1 := fun t i => by rw [hbt]; exact (hb _).2
  have hw : ∀ t i, IsProbabilityMeasure (dataLaw (b t i)) := fun t i =>
    isProbabilityMeasure_dataLaw (hb0 t i) (hb1 t i)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Measure (Fin m → Fin (m - 1) → GateData),
    Λ = Measure.pi fun t => Measure.pi fun i => dataLaw (b t i) := ⟨_, rfl⟩
  have hΛ1 : IsProbabilityMeasure Λ := by
    rw [hΛ]
    infer_instance
  have hD0 : Measurable fun (x : Fin (m - 1) → GateData) (i : Fin (m - 1)) => ofData W (x i) :=
    measurable_pi_iff.2 fun i => (measurable_ofData W).comp (measurable_pi_apply i)
  have hD : Measurable fun (ω : Fin m → Fin (m - 1) → GateData) (t : Fin m) (i : Fin (m - 1)) => ofData W (ω t i) :=
    measurable_pi_iff.2 fun t => hD0.comp (measurable_pi_apply t)
  have hE : Λ.map (fun ω t i => ofData W (ω t i)) = exactGates m W := by
    have h1 : ∀ t, (Measure.pi fun i => dataLaw (b t i)).map (fun x i => ofData W (x i)) =
        Measure.pi fun i => dressedGate W (b t i) := fun t =>
      pi_map_eq (fun i => dataLaw (b t i)) (fun i => dressedGate W (b t i)) (measurable_ofData W) fun i =>
        map_ofData W (hb0 t i) (hb1 t i)
    have h2 : exactGates m W = Measure.pi fun t => Measure.pi fun i => dressedGate W (b t i) := by
      rw [hbt]
      rfl
    rw [hΛ, h2]
    exact pi_map_eq (fun t => Measure.pi fun i => dataLaw (b t i)) (fun t => Measure.pi fun i => dressedGate W (b t i))
      hD0 h1
  have hE1 : IsProbabilityMeasure (exactGates m W) := by
    rw [← hE]
    exact ⟨by rw [Measure.map_apply hD MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP : IsProbabilityMeasure (Λ.map γ) :=
    ⟨by rw [Measure.map_apply hγ1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  -- the circuit on the qubits is the relabelled circuit on the pairs
  have hc1 : Measurable fun g : GateArray (2 * m) 2 (2 * (2 * m) + 1) =>
      (⟨chainCircuit 0 g, chainCircuit_mem_unitary 0 g⟩ : UG (Reg (2 * m) 2)) :=
    (continuous_chainCircuit_ug 0).measurable
  have hc2 : Measurable fun g : GateArray m 4 m =>
      (⟨chainCircuit 0 g, chainCircuit_mem_unitary 0 g⟩ : UG (Reg m 4)) := (continuous_chainCircuit_ug 0).measurable
  have hlaw : chainLaw 0 (Λ.map γ) = (chainLaw 0 (exactGates m W)).map (Rqc.reindexUG (pairBits m)) := by
    rw [chainLaw_eq_map, chainLaw_eq_map, ← hE, Measure.map_map hc1 hγ1, Measure.map_map hc2 hD,
      Measure.map_map (Rqc.continuous_reindexUG (pairBits m)).measurable (hc2.comp hD)]
    exact congrArg (fun f : (Fin m → Fin (m - 1) → GateData) → UG (Reg (2 * m) 2) => Measure.map f Λ)
      (funext fun ω => Subtype.ext (hγ2 ω))
  have h1 : IsProbabilityMeasure (chainLaw 0 (exactGates m W)) := isProbabilityMeasure_chainLaw 0 (exactGates m W)
  have h2 : IsProbabilityMeasure (chainLaw 0 (Λ.map γ)) := isProbabilityMeasure_chainLaw 0 (Λ.map γ)
  have h3 : IsProbabilityMeasure ((chainLaw 0 (exactGates m W)).map (Rqc.reindexUG (pairBits m))) := by
    rw [← hlaw]
    exact h2
  refine ⟨Λ.map γ, hP, ?_⟩
  rw [hlaw]
  exact isStrongDesign_of_groupTwirl_eq
    (groupTwirl_map_reindexUG (pairBits m) (groupTwirl_exactGates (q := 4) (by norm_num) hm2 0 hW))

end StrongKDesign

end
