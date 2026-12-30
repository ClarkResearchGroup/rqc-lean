import Designs.LowerBounds.SharpTwoDesign.MatchingMoments
import Misc.Designs.Sharpenings.MatchingStrongAdditive.LocalMixing
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.LightCones
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.OneGate
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.TreeFamily

/-!
# A traceless operator on one site, seen by a typical state

Let `E` be a traceless operator on the site `i` with `E E† ≤ 1`, and `A` the operator `E` before `s` matching layers in which
the backward light cone of `i` is a tree. The last `j` layers make the normalised Hilbert–Schmidt norm of `E` small. The first
`m` layers make a typical state look mixed on the `2^j` sites on which the evolved operator acts. So `A A†` has a small
expectation in a typical state, if the sites are at random positions.

The site `i` itself is prescribed and not at a random position. It is removed at the cost of a constant factor, because `G ≤
q^(2t) (tr_i G ⊗ 1/q^t)` for `G ≥ 0`.

## Main results

* `trace_evolved_le`: the normalised norm after `j` layers;
* **`exists_cone_operator`**: an upper bound `g` of `A A†` that acts on the cone without `i` and is small on typical states.

## Method

`ConeOp.depW V` replaces the sites of `V` by the maximally mixed state in a mixed sector. An operator acts on `W` if and only if
`depW Wᶜ` fixes it (`ConeOp.actsOn_iff_depW`). The first `m` layers of a given tree are compared with random layers in
`ConeOp.tree_le_average`: a relabelling of the sites turns one layer without pairs inside `D` into any other such layer, and
most layers have no pair inside a small set `D`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

variable {n q r r' : ℕ}

/-- A contraction on the site `i` with trace zero. -/
structure SiteTester (n q p p' : ℕ) (i : Fin n) (E : SecOp n q p p' Unit) : Prop where
  acts : ActsOn p p' Unit {i} E
  trace_eq : E.trace = 0
  contr : (1 - E * Eᴴ).PosSemidef

namespace ConeOp

/-! ## Maximally mixed sites in a mixed sector -/

section Mixed

variable {p p' : ℕ}

/-- The configuration with the first `p` copies of `x` and the last `p'` copies of `y`. -/
def mixP (x y : PReg n q (p + p') 0 × Unit) : PReg n q p p' × Unit :=
  (((splitPA n q p p' Unit x).1.1, (splitPA n q p p' Unit y).1.2), (splitPA n q p p' Unit x).2)

theorem pT_mixP (X : SecOp n q p p' Unit) (x y : PReg n q (p + p') 0 × Unit) :
    pT X x y = X (mixP x y) (mixP y x) := rfl

theorem exists_mixP (z w : PReg n q p p' × Unit) :
    ∃ x y : PReg n q (p + p') 0 × Unit, mixP x y = z ∧ mixP y x = w := by
  have h1 := Equiv.apply_symm_apply (splitPA n q p p' Unit) (((z.1.1, w.1.2), z.2) : PReg n q p p' × Unit)
  have h2 := Equiv.apply_symm_apply (splitPA n q p p' Unit) (((w.1.1, z.1.2), w.2) : PReg n q p p' × Unit)
  refine ⟨(splitPA n q p p' Unit).symm ((z.1.1, w.1.2), z.2), (splitPA n q p p' Unit).symm ((w.1.1, z.1.2), w.2), ?_, ?_⟩
  · have a1 := congrArg (fun v : PReg n q p p' × Unit => v.1.1) h1
    have a2 := congrArg (fun v : PReg n q p p' × Unit => v.1.2) h2
    exact Prod.ext (Prod.ext a1 a2) (Subsingleton.elim _ _)
  · have a1 := congrArg (fun v : PReg n q p p' × Unit => v.1.1) h2
    have a2 := congrArg (fun v : PReg n q p p' × Unit => v.1.2) h1
    exact Prod.ext (Prod.ext a1 a2) (Subsingleton.elim _ _)

theorem pT_injective {X Y : SecOp n q p p' Unit} (h : pT X = pT Y) : X = Y := by
  ext z w
  obtain ⟨x, y, h1, h2⟩ := exists_mixP z w
  have h3 := congrFun (congrFun h x) y
  rw [pT_mixP, pT_mixP, h1, h2] at h3
  exact h3

/-- `mixP`, as a configuration of `p + p'` forward copies. -/
def mixS (x y : PReg n q (p + p') 0 × Unit) : PReg n q (p + p') 0 × Unit := (splitPA n q p p' Unit).symm (mixP x y)

theorem splitPA_mixS (x y : PReg n q (p + p') 0 × Unit) : splitPA n q p p' Unit (mixS x y) = mixP x y :=
  Equiv.apply_symm_apply _ _

theorem mixS_left (x y : PReg n q (p + p') 0 × Unit) (c : Fin p) :
    (mixS x y).1.1 (Fin.castAdd p' c) = x.1.1 (Fin.castAdd p' c) := by
  show Fin.append (mixP x y).1.1 (mixP x y).1.2 (Fin.castAdd p' c) = _
  exact Fin.append_left _ _ c

theorem mixS_right (x y : PReg n q (p + p') 0 × Unit) (c : Fin p') :
    (mixS x y).1.1 (Fin.natAdd p c) = y.1.1 (Fin.natAdd p c) := by
  show Fin.append (mixP x y).1.1 (mixP x y).1.2 (Fin.natAdd p c) = _
  exact Fin.append_right _ _ c

theorem putCells_mixS (C : Finset (Fin (p + p') × Fin n)) (z : Fin (p + p') → Reg n q)
    (x y : PReg n q (p + p') 0 × Unit) : putCells C z (mixS x y) = mixS (putCells C z x) (putCells C z y) := by
  have h : ∀ (c : Fin (p + p')) (i : Fin n),
      (putCells C z (mixS x y)).1.1 c i = (mixS (putCells C z x) (putCells C z y)).1.1 c i := by
    intro c i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) c
    · rw [congrFun (mixS_left (putCells C z x) (putCells C z y) a) i, putCells_val, putCells_val,
        congrFun (mixS_left x y a) i]
    · rw [congrFun (mixS_right (putCells C z x) (putCells C z y) b) i, putCells_val, putCells_val,
        congrFun (mixS_right x y b) i]
  exact cfg_ext h (Subsingleton.elim _ _)

theorem agreeCells_mixS {C : Finset (Fin (p + p') × Fin n)} {x y : PReg n q (p + p') 0 × Unit} :
    AgreeCells C (mixS x y) (mixS y x) ↔ AgreeCells C x y := by
  constructor
  · intro h
    have key : ∀ (c : Fin (p + p')) (i : Fin n), (c, i) ∈ C → x.1.1 c i = y.1.1 c i := by
      intro c i
      refine Fin.addCases (fun a hc => ?_) (fun b hc => ?_) c
      · have h1 := agreeCells_iff.1 h _ i hc
        rw [congrFun (mixS_left x y a) i, congrFun (mixS_left y x a) i] at h1
        exact h1
      · have h1 := agreeCells_iff.1 h _ i hc
        rw [congrFun (mixS_right x y b) i, congrFun (mixS_right y x b) i] at h1
        exact h1.symm
    exact agreeCells_iff.2 key
  · intro h
    have key : ∀ (c : Fin (p + p')) (i : Fin n), (c, i) ∈ C → (mixS x y).1.1 c i = (mixS y x).1.1 c i := by
      intro c i
      refine Fin.addCases (fun a hc => ?_) (fun b hc => ?_) c
      · rw [congrFun (mixS_left x y a) i, congrFun (mixS_left y x a) i]
        exact agreeCells_iff.1 h _ i hc
      · rw [congrFun (mixS_right x y b) i, congrFun (mixS_right y x b) i]
        exact (agreeCells_iff.1 h _ i hc).symm
    exact agreeCells_iff.2 key

/-- **All copies of the sites of `V` are replaced by the maximally mixed state**, in the sector `(p, p')`. -/
def depW (V : Finset (Fin n)) : SecOp n q p p' Unit →ₗ[ℂ] SecOp n q p p' Unit where
  toFun X := (depol V (X.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit))).submatrix
    (splitPA n q p p' Unit).symm (splitPA n q p p' Unit).symm
  map_add' X Y := by
    have h := map_add (depol (q := q) (t := p + p') (α := Unit) V)
      (X.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit))
      (Y.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit))
    ext x y
    exact congrFun (congrFun h ((splitPA n q p p' Unit).symm x)) ((splitPA n q p p' Unit).symm y)
  map_smul' c X := by
    have h := map_smul (depol (q := q) (t := p + p') (α := Unit) V) c
      (X.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit))
    ext x y
    exact congrFun (congrFun h ((splitPA n q p p' Unit).symm x)) ((splitPA n q p p' Unit).symm y)

theorem depW_def (V : Finset (Fin n)) (X : SecOp n q p p' Unit) : depW V X =
    (depol V (X.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit))).submatrix
      (splitPA n q p p' Unit).symm (splitPA n q p p' Unit).symm := rfl

theorem depW_submatrix (V : Finset (Fin n)) (X : SecOp n q p p' Unit) :
    (depW V X).submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit) =
      depol V (X.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit)) := by
  rw [depW_def]
  ext x y
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]

/-- In the picture with forward copies only, `depW` is `depol`. -/
theorem pT_depW (V : Finset (Fin n)) (X : SecOp n q p p' Unit) : pT (depW V X) = depol V (pT X) := by
  ext x y
  have h1 : pT (depW V X) x y = depolC (Finset.univ ×ˢ V) (X.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit))
      (mixS x y) (mixS y x) := rfl
  have h2 : depol V (pT X) x y = depolC (Finset.univ ×ˢ V) (pT X) x y := rfl
  rw [h1, h2]
  by_cases h : AgreeCells (Finset.univ ×ˢ V) x y
  · rw [depolC_of_agree _ (agreeCells_mixS.2 h), depolC_of_agree _ h]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.submatrix_apply, putCells_mixS, putCells_mixS, splitPA_mixS, splitPA_mixS, pT_mixP]
  · have h3 : ¬ AgreeCells (Finset.univ ×ˢ V) (mixS x y) (mixS y x) := fun h' => h (agreeCells_mixS.1 h')
    rw [depolC_of_not _ h3, depolC_of_not _ h]

/-- A conditional expectation in other coordinates. -/
theorem isCondExp_of_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    {F : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hF : Rqc.IsCondExp F) {G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hG : ∀ X, (G X).submatrix e e = F (X.submatrix e e)) : Rqc.IsCondExp G := by
  have hinj : ∀ A B : Matrix ι ι ℂ, A.submatrix e e = B.submatrix e e → A = B := by
    intro A B h
    ext i j
    have h1 := congrFun (congrFun h (e.symm i)) (e.symm j)
    simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using h1
  have hmul : ∀ A B : Matrix ι ι ℂ, (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := fun A B =>
    (submatrix_mul_equiv A B e e e).symm
  have hone : (1 : Matrix ι ι ℂ).submatrix e e = 1 := submatrix_one_equiv e
  have hadj : ∀ A : Matrix ι ι ℂ, Aᴴ.submatrix e e = (A.submatrix e e)ᴴ := fun _ => rfl
  refine ⟨fun X => hinj _ _ ?_, hinj _ _ ?_, fun X => hinj _ _ ?_, fun X hX => ?_, fun A X => hinj _ _ ?_,
    fun X B => hinj _ _ ?_, fun X Y => ?_⟩
  · rw [hG, hG, hF.idem]
  · rw [hG, hone, hF.map_one]
  · rw [hG, hadj, hadj, hG, hF.map_conjTranspose]
  · have h := hF.posSemidef _ (hX.submatrix e)
    rw [← hG] at h
    exact (Matrix.posSemidef_submatrix_equiv e).1 h
  · rw [hG, hmul, hmul, hG, hG, hF.mul_left]
  · rw [hG, hmul, hmul, hG, hG, hF.mul_right]
  · rw [← Rqc.trace_submatrix_equiv (G X * Y) e, ← Rqc.trace_submatrix_equiv (X * G Y) e, hmul, hmul, hG, hG,
      hF.trace_mul]

theorem isCondExp_depW (hq : 1 ≤ q) (V : Finset (Fin n)) : Rqc.IsCondExp (depW (q := q) (p := p) (p' := p') V) :=
  isCondExp_of_submatrix (splitPA n q p p' Unit) (isCondExp_depol hq V) (depW_submatrix V)

theorem depW_depW (hq : 1 ≤ q) (V W : Finset (Fin n)) (X : SecOp n q p p' Unit) :
    depW V (depW W X) = depW (V ∪ W) X :=
  pT_injective (by rw [pT_depW, pT_depW, pT_depW, depol_depol hq])

theorem gateCE_depW_of_mem (hq : 1 ≤ q) {V : Finset (Fin n)} {e : Edge n} (h₁ : e.1.1 ∈ V) (h₂ : e.1.2 ∈ V)
    (X : SecOp n q p p' Unit) : gateCE p p' Unit e (depW V X) = depW V X :=
  pT_injective (by rw [pT_gateCE, pT_depW, gateCE_depol_of_mem hq h₁ h₂])

theorem depW_gateCE_of_disjoint {V : Finset (Fin n)} {e : Edge n} (h₁ : e.1.1 ∉ V) (h₂ : e.1.2 ∉ V)
    (X : SecOp n q p p' Unit) : depW V (gateCE p p' Unit e X) = gateCE p p' Unit e (depW V X) :=
  pT_injective (by rw [pT_gateCE, pT_depW, pT_depW, pT_gateCE, depol_gateCE_of_disjoint h₁ h₂])

/-- `G ≤ q^(2t) depW {i} G` for `t = p + p'` copies. -/
theorem posSemidef_index_depW (hq : 1 ≤ q) (i : Fin n) {G : SecOp n q p p' Unit} (hG : G.PosSemidef) :
    ((q : ℝ) ^ (2 * (p + p')) • depW {i} G - G).PosSemidef := by
  have h := posSemidef_index_depol hq i (hG.submatrix (splitPA n q p p' Unit))
  rw [← depW_submatrix] at h
  exact (Matrix.posSemidef_submatrix_equiv (M := (q : ℝ) ^ (2 * (p + p')) • depW {i} G - G)
    (splitPA n q p p' Unit)).1 h

/-! ## The support of an operator -/

theorem agreeOnP_mixP {V : Finset (Fin n)} {x y : PReg n q (p + p') 0 × Unit} :
    AgreeOnP p p' Unit V (mixP x y) (mixP y x) ↔ AgreeCells (Finset.univ ×ˢ V) x y := by
  constructor
  · intro h
    have key : ∀ (c : Fin (p + p')) (i : Fin n), i ∈ V → x.1.1 c i = y.1.1 c i := by
      intro c i hi
      refine Fin.addCases (fun a => ?_) (fun b => ?_) c
      · exact h.1 a i hi
      · exact (h.2 b i hi).symm
    exact agreeCells_iff.2 fun c i hc => key c i (mem_rows.1 hc)
  · intro h
    exact ⟨fun a i hi => agreeCells_iff.1 h (Fin.castAdd p' a) i (mem_rows.2 hi),
      fun b i hi => (agreeCells_iff.1 h (Fin.natAdd p b) i (mem_rows.2 hi)).symm⟩

theorem agreeOffP_mixP {W : Finset (Fin n)} {x y : PReg n q (p + p') 0 × Unit} :
    AgreeOffP p p' Unit W (mixP x y) (mixP y x) ↔ AgreeCells (Finset.univ ×ˢ Wᶜ) x y := by
  rw [← agreeOnP_mixP]
  constructor
  · intro h
    exact ⟨fun a i hi => h.1 a i (Finset.mem_compl.1 hi), fun b i hi => h.2.1 b i (Finset.mem_compl.1 hi)⟩
  · intro h
    exact ⟨fun a i hi => h.1 a i (Finset.mem_compl.2 hi), fun b i hi => h.2 b i (Finset.mem_compl.2 hi),
      Subsingleton.elim _ _⟩

theorem idOn_of_actsOn {W : Finset (Fin n)} {X : SecOp n q p p' Unit} (hX : ActsOn p p' Unit W X) :
    IdOn (Finset.univ ×ˢ Wᶜ) (pT X) := by
  refine ⟨fun x y h => ?_, fun z x y h => ?_⟩
  · rw [pT_mixP]
    exact hX.eq_zero fun h' => h (agreeOffP_mixP.1 h')
  · rw [pT_mixP, pT_mixP]
    have hput : ∀ (x : PReg n q (p + p') 0 × Unit) (c : Fin (p + p')) (i : Fin n), i ∈ W →
        (putCells (Finset.univ ×ˢ Wᶜ) z x).1.1 c i = x.1.1 c i := fun x c i hi =>
      putCells_notMem z x fun hc => Finset.mem_compl.1 (mem_rows.1 hc) hi
    exact hX.dep _ _ _ _ (agreeOffP_mixP.2 (agreeCells_put _ z x y)) (agreeOffP_mixP.2 h)
      ⟨fun a i hi => hput x (Fin.castAdd p' a) i hi, fun b i hi => hput y (Fin.natAdd p b) i hi⟩
      ⟨fun a i hi => hput y (Fin.castAdd p' a) i hi, fun b i hi => hput x (Fin.natAdd p b) i hi⟩

theorem actsOn_of_idOn {W : Finset (Fin n)} {X : SecOp n q p p' Unit} (h : IdOn (Finset.univ ×ˢ Wᶜ) (pT X)) :
    ActsOn p p' Unit W X := by
  refine ⟨fun z w h0 => ?_, fun z w z₁ w₁ h1 h2 h3 h4 => ?_⟩
  · obtain ⟨x, y, rfl, rfl⟩ := exists_mixP z w
    by_contra hn
    exact h0 (h.1 x y fun h' => hn (agreeOffP_mixP.2 h'))
  · obtain ⟨x, y, rfl, rfl⟩ := exists_mixP z w
    obtain ⟨x₁, y₁, rfl, rfl⟩ := exists_mixP z₁ w₁
    have a1 := agreeOffP_mixP.1 h1
    have a2 := agreeOffP_mixP.1 h2
    have hx : ∀ (c : Fin (p + p')) (i : Fin n), i ∈ W → x.1.1 c i = x₁.1.1 c i := by
      intro c i hi
      refine Fin.addCases (fun a => ?_) (fun b => ?_) c
      · exact h3.1 a i hi
      · exact h4.2 b i hi
    have hy : ∀ (c : Fin (p + p')) (i : Fin n), i ∈ W → y.1.1 c i = y₁.1.1 c i := by
      intro c i hi
      refine Fin.addCases (fun a => ?_) (fun b => ?_) c
      · exact h4.1 a i hi
      · exact h3.2 b i hi
    have e1 : putCells (Finset.univ ×ˢ Wᶜ) x₁.1.1 x = x₁ := by
      refine cfg_ext (fun c i => ?_) (Subsingleton.elim _ _)
      by_cases hc : (c, i) ∈ (Finset.univ : Finset (Fin (p + p'))) ×ˢ Wᶜ
      · exact putCells_mem _ _ hc
      · rw [putCells_notMem _ _ hc]
        exact hx c i (Classical.byContradiction fun hi => hc (mem_rows.2 (Finset.mem_compl.2 hi)))
    have e2 : putCells (Finset.univ ×ˢ Wᶜ) x₁.1.1 y = y₁ := by
      refine cfg_ext (fun c i => ?_) (Subsingleton.elim _ _)
      by_cases hc : (c, i) ∈ (Finset.univ : Finset (Fin (p + p'))) ×ˢ Wᶜ
      · rw [putCells_mem _ _ hc]
        exact agreeCells_iff.1 a2 c i hc
      · rw [putCells_notMem _ _ hc]
        exact hy c i (Classical.byContradiction fun hi => hc (mem_rows.2 (Finset.mem_compl.2 hi)))
    have h5 := h.2 x₁.1.1 x y a1
    rw [e1, e2] at h5
    exact h5.symm

/-- **An operator acts on `W` if and only if the other sites can be replaced by the maximally mixed state.** -/
theorem actsOn_iff_depW (hq : 1 ≤ q) {W : Finset (Fin n)} {X : SecOp n q p p' Unit} :
    ActsOn p p' Unit W X ↔ depW Wᶜ X = X := by
  constructor
  · intro hX
    have h : depol Wᶜ (pT X) = pT X := IdOn.depolC_eq hq (idOn_of_actsOn hX)
    exact pT_injective (by rw [pT_depW, h])
  · intro h
    have h1 : depol Wᶜ (pT X) = pT X := by rw [← pT_depW, h]
    have h2 : IdOn (Finset.univ ×ˢ Wᶜ) (depol Wᶜ (pT X)) := idOn_depolC _ (pT X)
    rw [h1] at h2
    exact actsOn_of_idOn h2

/-- `depW V` does nothing off the support. -/
theorem depW_of_disjoint (hq : 1 ≤ q) {V W : Finset (Fin n)} (h : Disjoint V W) {X : SecOp n q p p' Unit}
    (hX : ActsOn p p' Unit W X) : depW V X = X := by
  have h1 := (actsOn_iff_depW hq).1 hX
  have h2 := depW_depW hq V Wᶜ X
  have h3 : V ⊆ Wᶜ := fun v hv => Finset.mem_compl.2 (Finset.disjoint_left.1 h hv)
  rw [Finset.union_eq_right.2 h3, h1] at h2
  exact h2

theorem actsOn_mono (hq : 1 ≤ q) {W W' : Finset (Fin n)} (h : W ⊆ W') {X : SecOp n q p p' Unit}
    (hX : ActsOn p p' Unit W X) : ActsOn p p' Unit W' X :=
  (actsOn_iff_depW hq).2 (depW_of_disjoint hq
    (Finset.disjoint_left.2 fun _ hv hv' => Finset.mem_compl.1 hv (h hv')) hX)

/-- `depW V` removes the sites `V` from the support. -/
theorem actsOn_depW (hq : 1 ≤ q) {V W W' : Finset (Fin n)} (h : ∀ v, v ∈ W → v ∉ V → v ∈ W') {X : SecOp n q p p' Unit}
    (hX : ActsOn p p' Unit W X) : ActsOn p p' Unit W' (depW V X) := by
  have h1 : depW V X = depW (V ∪ Wᶜ) X := by rw [← depW_depW hq, (actsOn_iff_depW hq).1 hX]
  have h2 : W'ᶜ ⊆ V ∪ Wᶜ := fun v hv => by
    by_cases hv1 : v ∈ V
    · exact Finset.mem_union_left _ hv1
    · exact Finset.mem_union_right _ (Finset.mem_compl.2 fun hv2 => Finset.mem_compl.1 hv (h v hv2 hv1))
  refine (actsOn_iff_depW hq).2 ?_
  rw [h1, depW_depW hq, Finset.union_eq_right.2 h2]

theorem actsOn_mul (hq : 1 ≤ q) {W : Finset (Fin n)} {X Y : SecOp n q p p' Unit} (hX : ActsOn p p' Unit W X)
    (hY : ActsOn p p' Unit W Y) : ActsOn p p' Unit W (X * Y) := by
  have h1 := (actsOn_iff_depW hq).1 hX
  have h2 := (actsOn_iff_depW hq).1 hY
  have h3 := (isCondExp_depW (p := p) (p' := p') hq Wᶜ).mul_left X Y
  rw [h1, h2] at h3
  exact (actsOn_iff_depW hq).2 h3

theorem actsOn_conjTranspose (hq : 1 ≤ q) {W : Finset (Fin n)} {X : SecOp n q p p' Unit} (hX : ActsOn p p' Unit W X) :
    ActsOn p p' Unit W Xᴴ :=
  (actsOn_iff_depW hq).2 (by
    rw [(isCondExp_depW (p := p) (p' := p') hq Wᶜ).map_conjTranspose, (actsOn_iff_depW hq).1 hX])

/-! ## Gates and supports -/

/-- A gate off the support does not change the operator. -/
theorem gateCE_of_actsOn (hq : 1 ≤ q) {W : Finset (Fin n)} {X : SecOp n q p p' Unit} (hX : ActsOn p p' Unit W X) {e : Edge n}
    (h1 : e.1.1 ∉ W) (h2 : e.1.2 ∉ W) : gateCE p p' Unit e X = X := by
  have h := gateCE_depW_of_mem hq (Finset.mem_compl.2 h1) (Finset.mem_compl.2 h2) X
  rw [(actsOn_iff_depW hq).1 hX] at h
  exact h

theorem actsOn_gateCE (hq : 1 ≤ q) {W : Finset (Fin n)} {X : SecOp n q p p' Unit} (hX : ActsOn p p' Unit W X) {e : Edge n}
    (h : (e.1.1 ∈ W ∧ e.1.2 ∈ W) ∨ (e.1.1 ∉ W ∧ e.1.2 ∉ W)) : ActsOn p p' Unit W (gateCE p p' Unit e X) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine (actsOn_iff_depW hq).2 ?_
    rw [depW_gateCE_of_disjoint (fun h' => Finset.mem_compl.1 h' h1) (fun h' => Finset.mem_compl.1 h' h2),
      (actsOn_iff_depW hq).1 hX]
  · rw [gateCE_of_actsOn hq hX h1 h2]
    exact hX

theorem actsOn_chanList (hq : 1 ≤ q) {W : Finset (Fin n)} (l : List (Edge n)) (hl : Ops.Closed W l)
    {X : SecOp n q p p' Unit} (hX : ActsOn p p' Unit W X) : ActsOn p p' Unit W (chanList p p' Unit l X) := by
  induction l generalizing X with
  | nil => exact hX
  | cons e l ih =>
    exact ih (fun f hf => hl f (List.mem_cons_of_mem e hf)) (actsOn_gateCE hq hX (hl e (List.mem_cons_self ..)))

theorem chanList_mul_of_closed (hq : 1 ≤ q) {W W' : Finset (Fin n)} (hW : Disjoint W W') (l : List (Edge n))
    (hl : Ops.Closed W l) (hl' : Ops.Closed W' l) {X X' : SecOp n q p p' Unit} (hX : ActsOn p p' Unit W X)
    (hX' : ActsOn p p' Unit W' X') :
    chanList p p' Unit l (X * X') = chanList p p' Unit l X * chanList p p' Unit l X' := by
  induction l generalizing X X' with
  | nil => rfl
  | cons e l ih =>
    have hF := isCondExp_gateCE (q := q) p p' Unit e
    have he := hl e (List.mem_cons_self ..)
    have he' := hl' e (List.mem_cons_self ..)
    have h1 : gateCE p p' Unit e (X * X') = gateCE p p' Unit e X * gateCE p p' Unit e X' := by
      rcases he with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · have h2 : gateCE p p' Unit e X' = X' :=
          gateCE_of_actsOn hq hX' (Finset.disjoint_left.1 hW a1) (Finset.disjoint_left.1 hW a2)
        have h3 := hF.mul_right X X'
        rw [h2] at h3 ⊢
        exact h3
      · have h2 : gateCE p p' Unit e X = X := gateCE_of_actsOn hq hX a1 a2
        have h3 := hF.mul_left X X'
        rw [h2] at h3 ⊢
        exact h3
    rw [chanList_cons, chanList_cons, chanList_cons, h1]
    exact ih (fun f hf => hl f (List.mem_cons_of_mem e hf)) (fun f hf => hl' f (List.mem_cons_of_mem e hf))
      (actsOn_gateCE hq hX he) (actsOn_gateCE hq hX' he')

/-- An operator on the sites `D`, moved through the layers, acts on the cones of `D`. -/
theorem actsOn_layersOf (hq : 1 ≤ q) (Λ : List (Equiv.Perm (Fin n))) (D : Finset (Fin n)) {E : SecOp n q p p' Unit}
    (hE : ActsOn p p' Unit D E) :
    ActsOn p p' Unit (D.biUnion (cone Λ)) (chanList p p' Unit (layersOf Λ).reverse E) := by
  induction Λ generalizing D E with
  | nil =>
    rw [Ops.biUnion_cone_nil, Ops.layersOf_nil_reverse, chanList_nil]
    exact hE
  | cons σ Λ ih =>
    rw [Ops.biUnion_cone_cons, Ops.layersOf_cons_reverse, chanList_append]
    exact ih (Ops.withMates σ D) (actsOn_chanList hq _ (Ops.closed_withMates σ D)
      (actsOn_mono hq (fun i hi => Ops.mem_withMates_of_mem hi) hE))

/-- **Operators with disjoint cones evolve independently.** -/
theorem chanList_layersOf_mul (hq : 1 ≤ q) (Λ : List (Equiv.Perm (Fin n))) {D D' : Finset (Fin n)}
    (hD : Disjoint (D.biUnion (cone Λ)) (D'.biUnion (cone Λ))) {E E' : SecOp n q p p' Unit}
    (hE : ActsOn p p' Unit D E) (hE' : ActsOn p p' Unit D' E') :
    chanList p p' Unit (layersOf Λ).reverse (E * E') =
      chanList p p' Unit (layersOf Λ).reverse E * chanList p p' Unit (layersOf Λ).reverse E' := by
  induction Λ generalizing D D' E E' with
  | nil => simp only [Ops.layersOf_nil_reverse, chanList_nil]
  | cons σ Λ ih =>
    rw [Ops.biUnion_cone_cons, Ops.biUnion_cone_cons] at hD
    have hW : Disjoint (Ops.withMates σ D) (Ops.withMates σ D') := Finset.disjoint_left.2 fun i hi hi' =>
      Finset.disjoint_left.1 hD (Finset.mem_biUnion.2 ⟨i, hi, Ops.mem_cone_self Λ i⟩)
        (Finset.mem_biUnion.2 ⟨i, hi', Ops.mem_cone_self Λ i⟩)
    have h1 := actsOn_mono hq (fun i hi => Ops.mem_withMates_of_mem (σ := σ) hi) hE
    have h2 := actsOn_mono hq (fun i hi => Ops.mem_withMates_of_mem (σ := σ) hi) hE'
    have c1 := Ops.closed_withMates σ D
    have c2 := Ops.closed_withMates σ D'
    rw [Ops.layersOf_cons_reverse, chanList_append, chanList_append, chanList_append,
      chanList_mul_of_closed hq hW _ c1 c2 h1 h2]
    exact ih hD (actsOn_chanList hq _ c1 h1) (actsOn_chanList hq _ c2 h2)

/-! ## Positivity -/

/-- **Kadison–Schwarz** for a conditional expectation. -/
theorem posSemidef_map_mul_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hF : Rqc.IsCondExp F) (A : Matrix ι ι ℂ) : (F (A * Aᴴ) - F A * (F A)ᴴ).PosSemidef := by
  have e1 : F ((A - F A) * (A - F A)ᴴ) = F (A * Aᴴ) - F A * F Aᴴ := by
    rw [conjTranspose_sub, ← hF.map_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, map_sub, hF.mul_right, hF.mul_left, hF.idem, sub_self, sub_zero]
  rw [← hF.map_conjTranspose, ← e1]
  exact hF.posSemidef _ (posSemidef_self_mul_conjTranspose _)

theorem chanList_one (l : List (Edge n)) : chanList p p' Unit l (1 : SecOp n q p p' Unit) = 1 := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, (isCondExp_gateCE (q := q) p p' Unit e).map_one, ih]

theorem trace_chanList_reverse_mul (l : List (Edge n)) (M Z : SecOp n q p p' Unit) :
    (chanList p p' Unit l.reverse M * Z).trace = (M * chanList p p' Unit l Z).trace := by
  induction l generalizing Z with
  | nil => rfl
  | cons e l ih =>
    have h1 : chanList p p' Unit (e :: l).reverse M = gateCE p p' Unit e (chanList p p' Unit l.reverse M) := by
      rw [List.reverse_cons]
      exact chanList_append p p' Unit l.reverse [e] M
    rw [h1, (isCondExp_gateCE p p' Unit e).trace_mul]
    exact ih _

end Mixed

/-! ## The norm of an operator on the root of a tree -/

section TreeNorm

variable {t : ℕ}

theorem depol_fix_mono (hq : 1 ≤ q) {U V : Finset (Fin n)} (h : V ⊆ U) {X : SecOp n q t 0 Unit} (hX : depol U X = X) :
    depol V X = X := by
  have h2 := depol_depol hq V U X
  rw [Finset.union_eq_right.2 h, hX] at h2
  exact h2

/-- Gates on depolarized sites do nothing. -/
theorem chanList_of_depol (hq : 1 ≤ q) {V : Finset (Fin n)} (l : List (Edge n)) (hl : ∀ e ∈ l, e.1.1 ∈ V ∧ e.1.2 ∈ V)
    {X : SecOp n q t 0 Unit} (hX : depol V X = X) : chanList t 0 Unit l X = X := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he := hl e (List.mem_cons_self ..)
    have h1 := gateCE_depol_of_mem hq he.1 he.2 X
    rw [hX] at h1
    rw [chanList_cons, h1]
    exact ih fun f hf => hl f (List.mem_cons_of_mem e hf)

theorem depol_chanList_of_mem (hq : 1 ≤ q) {V : Finset (Fin n)} (l : List (Edge n))
    (hl : ∀ e ∈ l, e.1.1 ∈ V ∧ e.1.2 ∈ V) (X : SecOp n q t 0 Unit) : depol V (chanList t 0 Unit l X) = depol V X := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have he := hl e (List.mem_cons_self ..)
    rw [chanList_cons, ih (fun f hf => hl f (List.mem_cons_of_mem e hf)), depol_gateCE_of_mem hq he.1 he.2]

theorem depol_chanList_of_disjoint {V : Finset (Fin n)} (l : List (Edge n)) (hl : ∀ e ∈ l, e.1.1 ∉ V ∧ e.1.2 ∉ V)
    (X : SecOp n q t 0 Unit) : depol V (chanList t 0 Unit l X) = chanList t 0 Unit l (depol V X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have he := hl e (List.mem_cons_self ..)
    rw [chanList_cons, chanList_cons, ih (fun f hf => hl f (List.mem_cons_of_mem e hf)),
      depol_gateCE_of_disjoint he.1 he.2]

/-- **A traceless operator on the root of a tree** loses the factor `1/(q² + 1)` of its squared norm in every layer. -/
theorem hsN_tree_le (hq : 2 ≤ q) (s : ℕ) {i : Fin n} {ℓ : List (Edge n)} {S : Finset (Fin n)} (h : IsTree s i ℓ S)
    {X : SecOp n q t 0 Unit} (h0 : depol {i} X = 0) (h1 : depol (S.erase i) X = X) :
    hsN (chanList t 0 Unit ℓ.reverse X) ≤ (1 / ((q : ℝ) ^ 2 + 1)) ^ s * hsN X := by
  have hq1 : 1 ≤ q := by omega
  have hc : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ 2 + 1) := by positivity
  induction s generalizing i ℓ S X with
  | zero =>
    have hl : ℓ = [] := by
      cases h
      rfl
    have e : hsN (chanList t 0 Unit ℓ.reverse X) = (1 / ((q : ℝ) ^ 2 + 1)) ^ 0 * hsN X := by
      rw [hl, List.reverse_nil, chanList_nil, pow_zero, one_mul]
    exact e.le
  | succ s ih =>
    obtain ⟨j, ℓ₁, ℓ₂, S₁, S₂, e, he, t1, t2, hd, hl, hS⟩ := h.exists_node
    have hi1 : i ∈ S₁ := t1.root_mem
    have hj2 : j ∈ S₂ := t2.root_mem
    have hi2 : i ∉ S₂ := Finset.disjoint_left.1 hd hi1
    have hj1 : j ∉ S₁ := Finset.disjoint_right.1 hd hj2
    have hij : i ≠ j := fun h' => hi2 (by rw [h']; exact hj2)
    have sub : ∀ V : Finset (Fin n), (∀ v ∈ V, v ≠ i ∧ (v ∈ S₁ ∨ v ∈ S₂)) → depol V X = X := by
      intro V hV
      refine depol_fix_mono hq1 (fun v hv => Finset.mem_erase.2 ⟨(hV v hv).1, ?_⟩) h1
      rw [hS]
      exact Finset.mem_union.2 (hV v hv).2
    have hjX : depol {j} X = X := sub {j} fun v hv => by
      rw [Finset.mem_singleton.1 hv]
      exact ⟨hij.symm, Or.inr hj2⟩
    -- the root gate
    obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = gateCE t 0 Unit e X := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = depol {j} X₁ := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = X₁ - Y := ⟨_, rfl⟩
    have g1 : hsN X₁ ≤ 1 / ((q : ℝ) ^ 2 + 1) * hsN X := by
      rw [hX₁]
      exact hsN_gateCE_le_of_oneSite hq he h0 hjX
    have hEj := isCondExp_depol (t := t) (α := Unit) hq1 ({j} : Finset (Fin n))
    have g2 : hsN X₁ = hsN Y + hsN Z := by
      rw [hZ, hY]
      exact hsN_pythagoras hEj X₁
    -- the sites that the root gate does not touch
    have fixX₁ : ∀ V : Finset (Fin n), i ∉ V → j ∉ V → (∀ v ∈ V, v ∈ S₁ ∨ v ∈ S₂) → depol V X₁ = X₁ := by
      intro V hiV hjV hV
      have he' := MatchWeak.edge_notMem he hiV hjV
      rw [hX₁, depol_gateCE_of_disjoint he'.1 he'.2, sub V fun v hv => ⟨fun h' => hiV (by rw [← h']; exact hv), hV v hv⟩]
    have fixY : ∀ V : Finset (Fin n), i ∉ V → j ∉ V → (∀ v ∈ V, v ∈ S₁ ∨ v ∈ S₂) → depol V Y = Y := by
      intro V hiV hjV hV
      rw [hY, depol_depol hq1, Finset.union_comm, ← depol_depol hq1, fixX₁ V hiV hjV hV]
    have fixZ : ∀ V : Finset (Fin n), i ∉ V → j ∉ V → (∀ v ∈ V, v ∈ S₁ ∨ v ∈ S₂) → depol V Z = Z := by
      intro V hiV hjV hV
      rw [hZ, map_sub, fixX₁ V hiV hjV hV, fixY V hiV hjV hV]
    have hjY : depol {j} Y = Y := by
      rw [hY]
      exact hEj.idem X₁
    have hS₂Y : depol S₂ Y = Y := by
      have a1 : depol (S₂.erase j) Y = Y := fixY _ (fun h' => hi2 (Finset.mem_of_mem_erase h')) (Finset.notMem_erase j S₂)
        fun v hv => Or.inr (Finset.mem_of_mem_erase hv)
      have a2 : {j} ∪ S₂.erase j = S₂ := by
        ext v
        rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (hv | hv)
          · rw [hv]
            exact hj2
          · exact hv.2
        · intro hv
          by_cases hvj : v = j
          · exact Or.inl hvj
          · exact Or.inr ⟨hvj, hv⟩
      have a3 := depol_depol hq1 {j} (S₂.erase j) Y
      rw [a1, hjY, a2] at a3
      exact a3.symm
    have hiY : depol {i} Y = 0 := by
      have b1 : i ∈ ({i} ∪ {j} : Finset (Fin n)) := Finset.mem_union_left _ (Finset.mem_singleton_self i)
      have b2 : j ∈ ({i} ∪ {j} : Finset (Fin n)) := Finset.mem_union_right _ (Finset.mem_singleton_self j)
      have he' := MatchWeak.edge_mem he b1 b2
      rw [hY, depol_depol hq1, hX₁, depol_gateCE_of_mem hq1 he'.1 he'.2]
      exact Ops.depol_eq_zero_of_mem hq1 b1 h0
    have hjZ : depol {j} Z = 0 := by rw [hZ, map_sub, hjY, ← hY, sub_self]
    -- the two subtrees
    have k1 : hsN (chanList t 0 Unit ℓ₁.reverse Y) ≤ (1 / ((q : ℝ) ^ 2 + 1)) ^ s * hsN Y :=
      ih t1 hiY (fixY _ (Finset.notMem_erase i S₁) (fun h' => hj1 (Finset.mem_of_mem_erase h'))
        fun v hv => Or.inl (Finset.mem_of_mem_erase hv))
    obtain ⟨W, hW⟩ : ∃ W, W = chanList t 0 Unit ℓ₂.reverse Z := ⟨_, rfl⟩
    have k2 : hsN W ≤ (1 / ((q : ℝ) ^ 2 + 1)) ^ s * hsN Z := by
      rw [hW]
      exact ih t2 hjZ (fixZ _ (fun h' => hi2 (Finset.mem_of_mem_erase h')) (Finset.notMem_erase j S₂)
        fun v hv => Or.inr (Finset.mem_of_mem_erase hv))
    have m1 : ∀ f ∈ ℓ₁.reverse, f.1.1 ∉ S₂ ∧ f.1.2 ∉ S₂ := fun f hf =>
      ⟨Finset.disjoint_left.1 hd (t1.mem_of_mem (List.mem_reverse.1 hf)).1,
        Finset.disjoint_left.1 hd (t1.mem_of_mem (List.mem_reverse.1 hf)).2⟩
    have m2 : ∀ f ∈ ℓ₂.reverse, f.1.1 ∈ S₂ ∧ f.1.2 ∈ S₂ := fun f hf => t2.mem_of_mem (List.mem_reverse.1 hf)
    obtain ⟨A, hA⟩ : ∃ A, A = chanList t 0 Unit ℓ₁.reverse Y := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = chanList t 0 Unit ℓ₁.reverse W := ⟨_, rfl⟩
    have hAS : depol S₂ A = A := by rw [hA, depol_chanList_of_disjoint _ m1, hS₂Y]
    have hBS : depol S₂ B = 0 := by
      rw [hB, depol_chanList_of_disjoint _ m1, hW, depol_chanList_of_mem hq1 _ m2,
        Ops.depol_eq_zero_of_mem hq1 hj2 hjZ, map_zero]
    have total : chanList t 0 Unit ℓ.reverse X = A + B := by
      have a1 : chanList t 0 Unit ℓ.reverse X =
          chanList t 0 Unit ℓ₁.reverse (chanList t 0 Unit ℓ₂.reverse (chanList t 0 Unit [e].reverse X)) := by
        rw [hl, List.reverse_append, List.reverse_append, chanList_append, chanList_append]
      have a2 : chanList t 0 Unit [e].reverse X = X₁ := by
        rw [hX₁]
        rfl
      have a3 : X₁ = Y + Z := by
        rw [hZ]
        abel
      rw [a1, a2, a3, map_add, map_add, chanList_of_depol hq1 _ m2 hS₂Y, hA, hB, hW]
    have g3 : hsN (A + B) = hsN A + hsN B := by
      have a1 := hsN_pythagoras (isCondExp_depol (t := t) (α := Unit) hq1 S₂) (A + B)
      rw [map_add, hAS, hBS, add_zero, add_sub_cancel_left] at a1
      exact a1
    have g4 : hsN B ≤ hsN W := by
      rw [hB]
      exact hsN_chanList_le_hsN Unit ℓ₁.reverse W
    have g5 : (1 / ((q : ℝ) ^ 2 + 1)) ^ s * hsN X₁ ≤
        (1 / ((q : ℝ) ^ 2 + 1)) ^ s * (1 / ((q : ℝ) ^ 2 + 1) * hsN X) :=
      mul_le_mul_of_nonneg_left g1 (pow_nonneg hc s)
    have g6 : (1 / ((q : ℝ) ^ 2 + 1)) ^ (s + 1) * hsN X =
        (1 / ((q : ℝ) ^ 2 + 1)) ^ s * (1 / ((q : ℝ) ^ 2 + 1) * hsN X) := by
      rw [pow_succ, mul_assoc]
    rw [← hA] at k1
    rw [total, g3, g6]
    refine le_trans ?_ g5
    rw [g2, mul_add]
    linarith only [k1, k2, g4]

end TreeNorm

end ConeOp

open ConeOp

theorem hsN_siteTester_le {p p' : ℕ} {i : Fin n} {E : SecOp n q p p' Unit} (hE : SiteTester n q p p' i E) :
    hsN E ≤ Fintype.card (PReg n q p p' × Unit) := by
  have h1 : hsN E = (E * Eᴴ).trace.re := congrArg Complex.re (trace_mul_comm Eᴴ E)
  have h2 := (Complex.nonneg_iff.1 hE.contr.trace_nonneg).1
  rw [trace_sub, trace_one, Complex.sub_re, Complex.natCast_re] at h2
  rw [h1]
  linarith only [h2]

/-- **The normalised norm of the evolved operator** on a tree: a factor `1/(q² + 1)` for every layer. -/
theorem trace_evolved_le (hq : 2 ≤ q) (hn : Even n) {p p' : ℕ} {Λ : List (Equiv.Perm (Fin n))} {i : Fin n} (hΛ : TreeOK Λ i)
    {E : SecOp n q p p' Unit} (hE : SiteTester n q p p' i E) :
    hsN (chanList p p' Unit (layersOf Λ).reverse E) ≤
      (1 / ((q : ℝ) ^ 2 + 1)) ^ Λ.length * Fintype.card (PReg n q p p' × Unit) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨ℓ, ht, hℓ⟩ := exists_isTree_of_treeOK hn hΛ
  have a1 : depol ({i} : Finset (Fin n))ᶜ (pT E) = pT E := by
    rw [← pT_depW, (actsOn_iff_depW hq1).1 hE.acts]
  have a2 : depol (Finset.univ.erase i) (pT E) = pT E := by
    rw [← Finset.compl_singleton]
    exact a1
  have a3 : (pT E).trace = 0 := by
    have b1 : (pT E).trace = E.trace := by
      show ∑ x : PReg n q (p + p') 0 × Unit, pT E x x = ∑ v : PReg n q p p' × Unit, E v v
      exact Equiv.sum_comp (splitPA n q p p' Unit) fun v => E v v
    rw [b1, hE.trace_eq]
  have a4 : depol {i} (pT E) = 0 := by
    have b1 : depol Finset.univ (pT E) = 0 := by
      rw [Ops.depol_univ_eq, a3, mul_zero, zero_smul]
    have b2 := depol_depol hq1 {i} ({i} : Finset (Fin n))ᶜ (pT E)
    rw [a1, Finset.union_compl, b1] at b2
    exact b2
  have a5 : hsN (chanList p p' Unit (layersOf Λ).reverse E) = hsN (chanList (p + p') 0 Unit ℓ.reverse (pT E)) := by
    rw [← hℓ q (p + p') (pT E) hq1 a2, ← pT_chanList]
    exact (hsN_pT _).symm
  have a6 : depol ((cone Λ i).erase i) (pT E) = pT E :=
    depol_fix_mono hq1 (Finset.erase_subset_erase i (Finset.subset_univ _)) a2
  have hc : (0 : ℝ) ≤ (1 / ((q : ℝ) ^ 2 + 1)) ^ Λ.length := by positivity
  rw [a5]
  refine (hsN_tree_le hq Λ.length ht a4 a6).trans ?_
  rw [hsN_pT]
  exact mul_le_mul_of_nonneg_left (hsN_siteTester_le hE) hc

theorem actsOn_evolved (hn : Even n) {p p' : ℕ} (Λ : List (Equiv.Perm (Fin n))) {i : Fin n} {E : SecOp n q p p' Unit}
    (hE : ActsOn p p' Unit {i} E) : ActsOn p p' Unit (cone Λ i) (chanList p p' Unit (layersOf Λ).reverse E) := by
  have _ := hn
  rcases Nat.eq_zero_or_pos q with h0 | hq
  · subst h0
    have hs : ∀ x y : PReg n 0 p p' × Unit, x = y := fun x y =>
      Prod.ext (Prod.ext (funext fun c => (x.1.1 c i).elim0) (funext fun c => (x.1.2 c i).elim0)) (Subsingleton.elim _ _)
    exact ⟨fun z w _ => ⟨fun c => (z.1.1 c i).elim0, fun c => (z.1.2 c i).elim0, Subsingleton.elim _ _⟩,
      fun z w z₁ w₁ _ _ _ _ => by rw [hs z z₁, hs w w₁]⟩
  · have h := actsOn_layersOf (p := p) (p' := p') hq Λ {i} hE
    rw [Finset.singleton_biUnion] at h
    exact h

/-- **Kadison–Schwarz** for the channel of a circuit. -/
theorem posSemidef_chanList_mul_conjTranspose_sub {p p' : ℕ} (l : List (Edge n)) (X : SecOp n q p p' Unit) :
    (chanList p p' Unit l (X * Xᴴ) - chanList p p' Unit l X * (chanList p p' Unit l X)ᴴ).PosSemidef := by
  induction l generalizing X with
  | nil =>
    rw [chanList_nil, chanList_nil, sub_self]
    exact Matrix.PosSemidef.zero
  | cons e l ih =>
    have h1 := posSemidef_chanList p p' Unit l
      (posSemidef_map_mul_sub (isCondExp_gateCE (q := q) p p' Unit e) X)
    have h2 := h1.add (ih (gateCE p p' Unit e X))
    rw [map_sub, sub_add_sub_cancel] at h2
    exact h2

/-- **One site can be removed** from the support of a positive semidefinite operator. -/
theorem exists_remove_site (hq : 1 ≤ q) {p p' : ℕ} {W : Finset (Fin n)} (i : Fin n) {G : SecOp n q p p' Unit}
    (hG : G.PosSemidef) (hW : ActsOn p p' Unit W G) :
    ∃ G' : SecOp n q p p' Unit, G'.PosSemidef ∧ ActsOn p p' Unit (W.erase i) G' ∧ G'.trace = G.trace ∧
      ((q : ℝ) ^ (2 * (p + p')) • G' - G).PosSemidef :=
  ⟨depW {i} G, (isCondExp_depW hq _).posSemidef _ hG,
    actsOn_depW hq (fun _ hv hvi => Finset.mem_erase.2 ⟨fun h => hvi (Finset.mem_singleton.2 h), hv⟩) hW,
    (isCondExp_depW hq _).trace G, posSemidef_index_depW hq i hG⟩

namespace ConeOp

/-! ## Relabelling the sites -/

section Shift

variable {p p' : ℕ}

theorem siteShift_comp (ν μ : Equiv.Perm (Fin n)) (X : SecOp n q p p' Unit) :
    siteShift ν (siteShift μ X) = siteShift (ν * μ) X := rfl

theorem siteShift_one (X : SecOp n q p p' Unit) : siteShift 1 X = X := by
  ext x y
  rfl

theorem siteShift_inv_siteShift (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' Unit) :
    siteShift ν⁻¹ (siteShift ν X) = X := by
  rw [siteShift_comp, inv_mul_cancel, siteShift_one]

theorem siteShift_siteShift_inv (ν : Equiv.Perm (Fin n)) (X : SecOp n q p p' Unit) :
    siteShift ν (siteShift ν⁻¹ X) = X := by
  rw [siteShift_comp, mul_inv_cancel, siteShift_one]

theorem siteShift_one_op (ν : Equiv.Perm (Fin n)) : siteShift ν (1 : SecOp n q p p' Unit) = 1 :=
  submatrix_one_equiv (siteEquiv n q p p' Unit ν)

theorem posSemidef_siteShift (ν : Equiv.Perm (Fin n)) {X : SecOp n q p p' Unit} (hX : X.PosSemidef) :
    (siteShift ν X).PosSemidef := hX.submatrix (siteEquiv n q p p' Unit ν)

theorem siteShift_layer (ν σ : Equiv.Perm (Fin n)) (X : SecOp n q p p' Unit) :
    siteShift ν (chanList p p' Unit (matchLayer σ).reverse X) =
      chanList p p' Unit (matchLayer (ν * σ)).reverse (siteShift ν X) := by
  rw [siteShift_chanList, matchLayer_mul, List.map_reverse]

theorem siteShift_layersOf (ν : Equiv.Perm (Fin n)) (Λ : List (Equiv.Perm (Fin n))) (X : SecOp n q p p' Unit) :
    siteShift ν (chanList p p' Unit (layersOf Λ).reverse X) =
      chanList p p' Unit (layersOf (Λ.map fun σ => ν * σ)).reverse (siteShift ν X) := by
  induction Λ generalizing X with
  | nil => rfl
  | cons σ Λ ih =>
    have h : (σ :: Λ).map (fun σ => ν * σ) = (ν * σ) :: Λ.map fun σ => ν * σ := rfl
    rw [h, Ops.layersOf_cons_reverse, Ops.layersOf_cons_reverse, chanList_append, chanList_append, ih, siteShift_layer]

theorem mateSite_mul (hn : Even n) (ν σ : Equiv.Perm (Fin n)) (i : Fin n) :
    mateSite (ν * σ) (ν i) = ν (mateSite σ i) := by
  obtain ⟨k, h | h⟩ := exists_pt hn σ i
  · rw [h, mateSite_ptA]
    exact mateSite_ptA (ν * σ) k
  · rw [h, mateSite_ptB]
    exact mateSite_ptB (ν * σ) k

/-- A relabelling that fixes the sites of the support does not change the operator. -/
theorem siteShift_of_fixed {W : Finset (Fin n)} {X : SecOp n q p p' Unit} (hX : ActsOn p p' Unit W X)
    {ν : Equiv.Perm (Fin n)} (h : ∀ v ∈ W, ν v = v) : siteShift ν X = X := by
  have hW : W.map ν.toEmbedding = W := by
    ext t
    rw [Finset.mem_map]
    constructor
    · rintro ⟨v, hv, hvt⟩
      have h1 : v = t := (h v hv).symm.trans hvt
      rw [← h1]
      exact hv
    · intro ht
      exact ⟨t, ht, h t ht⟩
  ext z w
  have hoff := agreeOffP_siteEquiv ν W z w
  rw [hW] at hoff
  rw [siteShift_apply]
  by_cases ha : AgreeOffP p p' Unit W z w
  · exact hX.dep _ _ _ _ (hoff.2 ha) ha
      ⟨fun c k hk => congrArg (z.1.1 c) (h k hk), fun c k hk => congrArg (z.1.2 c) (h k hk)⟩
      ⟨fun c k hk => congrArg (w.1.1 c) (h k hk), fun c k hk => congrArg (w.1.2 c) (h k hk)⟩
  · rw [hX.eq_zero ha, hX.eq_zero fun h' => ha (hoff.1 h')]

/-- A relabelling only matters on the support. -/
theorem siteShift_congr {W : Finset (Fin n)} {X : SecOp n q p p' Unit} (hX : ActsOn p p' Unit W X)
    {ν μ : Equiv.Perm (Fin n)} (h : ∀ v ∈ W, ν v = μ v) : siteShift ν X = siteShift μ X := by
  have h1 : siteShift (μ⁻¹ * ν) X = X := siteShift_of_fixed hX fun v hv => by
    show μ⁻¹ (ν v) = v
    rw [h v hv]
    exact Equiv.symm_apply_apply μ v
  have h2 : siteShift μ (siteShift (μ⁻¹ * ν) X) = siteShift ν X := by
    rw [siteShift_comp, mul_inv_cancel_left]
  rw [← h2, h1]

/-- An injective map on a set of sites extends to a permutation. -/
theorem exists_perm_eqOn (U : Finset (Fin n)) (f : Fin n → Fin n) (hf : ∀ a ∈ U, ∀ b ∈ U, f a = f b → a = b) :
    ∃ ν : Equiv.Perm (Fin n), ∀ v ∈ U, ν v = f v := by
  obtain ⟨e, he⟩ : ∃ e : {x // x ∈ U} ≃ {x // x ∈ U.image f}, ∀ x, (e x).1 = f x.1 :=
    ⟨Equiv.ofBijective (fun x => ⟨f x.1, Finset.mem_image_of_mem f x.2⟩)
      ⟨fun a b h => Subtype.ext (hf a.1 a.2 b.1 b.2 (congrArg Subtype.val h)), fun y => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩, fun _ => rfl⟩
  refine ⟨e.extendSubtype, fun v hv => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e v hv]
  exact he ⟨v, hv⟩

/-! ## One layer before an operator on `D` -/

theorem chanList_of_fixed (l : List (Edge n)) {X : SecOp n q p p' Unit} (h : ∀ e ∈ l, gateCE p p' Unit e X = X) :
    chanList p p' Unit l X = X := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [chanList_cons, h e (List.mem_cons_self ..)]
    exact ih fun f hf => h f (List.mem_cons_of_mem e hf)

theorem pairwise_reverse_layer (σ : Equiv.Perm (Fin n)) :
    (matchLayer σ).reverse.Pairwise fun e f => ¬ Touches e f := by
  rw [List.pairwise_reverse]
  exact (pairwise_matchLayer σ).imp fun h => not_touches_comm h

/-- Every site has its gate in the layer. -/
theorem exists_layer_gate (hn : Even n) (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    ∃ f : Edge n, f ∈ (matchLayer σ).reverse ∧ edgeSym f = s(a, mateSite σ a) := by
  obtain ⟨k, h⟩ := exists_pt hn σ a
  obtain ⟨f, hf, h1, h2⟩ : ∃ f : Edge n, f ∈ matchLayer σ ∧ f.1.1 = ptA σ k ∧ f.1.2 = ptB σ k := by
    unfold matchLayer
    exact ⟨_, List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩, rfl, rfl⟩
  refine ⟨f, List.mem_reverse.2 hf, ?_⟩
  have h3 : edgeSym f = s(ptA σ k, ptB σ k) := by
    show s(f.1.1, f.1.2) = s(ptA σ k, ptB σ k)
    rw [h1, h2]
  rcases h with h | h
  · rw [h3, h, mateSite_ptA]
  · rw [h, mateSite_ptB]
    exact h3.trans Sym2.eq_swap

/-- If two layers pair the sites of `D` in the same way, then each gate of the second fixes the output of the first. -/
theorem gateCE_layer_of_mate (hq : 1 ≤ q) (hn : Even n) {D : Finset (Fin n)} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h : ∀ v ∈ D, mateSite σ₁ v = mateSite σ₂ v) {H : SecOp n q p p' Unit} (hH : ActsOn p p' Unit D H) {e : Edge n}
    (he : e ∈ (matchLayer σ₂).reverse) :
    gateCE p p' Unit e (chanList p p' Unit (matchLayer σ₁).reverse H) =
      chanList p p' Unit (matchLayer σ₁).reverse H := by
  obtain ⟨m1, m2⟩ := Ops.edge_mate (List.mem_reverse.1 he)
  have touch : ∀ a : Fin n, a ∈ D → edgeSym e = s(a, mateSite σ₂ a) →
      gateCE p p' Unit e (chanList p p' Unit (matchLayer σ₁).reverse H) =
        chanList p p' Unit (matchLayer σ₁).reverse H := by
    intro a ha hs
    obtain ⟨f, hf, hfs⟩ := exists_layer_gate hn σ₁ a
    have h5 : edgeSym e = edgeSym f := by rw [hs, hfs, h a ha]
    rw [gateCE_eq_of_edgeSym_eq (q := q) p p' Unit h5]
    exact BrickWalls.gateCE_chanList_of_mem (pairwise_reverse_layer σ₁) hf H
  by_cases h1 : e.1.1 ∈ D
  · refine touch e.1.1 h1 ?_
    show s(e.1.1, e.1.2) = s(e.1.1, mateSite σ₂ e.1.1)
    rw [m1]
  by_cases h2 : e.1.2 ∈ D
  · refine touch e.1.2 h2 ?_
    have h3 : s(e.1.2, e.1.1) = s(e.1.2, mateSite σ₂ e.1.2) := by rw [m2]
    exact Eq.trans (show s(e.1.1, e.1.2) = s(e.1.2, e.1.1) from Sym2.eq_swap) h3
  have n1 : e.1.1 ∉ Ops.withMates σ₁ D := by
    intro h'
    obtain ⟨i, hi, hj | hj⟩ := Ops.mem_withMates h'
    · exact h1 (by rw [hj]; exact hi)
    · have h3 : e.1.2 = i := by rw [← m1, hj, h i hi, Ops.mateSite_invol]
      exact h2 (by rw [h3]; exact hi)
  have n2 : e.1.2 ∉ Ops.withMates σ₁ D := by
    intro h'
    obtain ⟨i, hi, hj | hj⟩ := Ops.mem_withMates h'
    · exact h2 (by rw [hj]; exact hi)
    · have h3 : e.1.1 = i := by rw [← m2, hj, h i hi, Ops.mateSite_invol]
      exact h1 (by rw [h3]; exact hi)
  exact gateCE_of_actsOn hq (actsOn_chanList hq _ (Ops.closed_withMates σ₁ D)
    (actsOn_mono hq (fun i hi => Ops.mem_withMates_of_mem hi) hH)) n1 n2

/-- **Only the partners of the sites of `D` matter** for a layer before an operator on `D`. -/
theorem chanList_layer_congr (hq : 1 ≤ q) (hn : Even n) {D : Finset (Fin n)} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h : ∀ v ∈ D, mateSite σ₁ v = mateSite σ₂ v) {H : SecOp n q p p' Unit} (hH : ActsOn p p' Unit D H) :
    chanList p p' Unit (matchLayer σ₁).reverse H = chanList p p' Unit (matchLayer σ₂).reverse H := by
  obtain ⟨A, hA⟩ : ∃ A, A = chanList p p' Unit (matchLayer σ₁).reverse H := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = chanList p p' Unit (matchLayer σ₂).reverse H := ⟨_, rfl⟩
  have a1 : chanList p p' Unit (matchLayer σ₂).reverse A = A :=
    chanList_of_fixed _ fun e he => by rw [hA]; exact gateCE_layer_of_mate hq hn h hH he
  have a2 : chanList p p' Unit (matchLayer σ₁).reverse B = B :=
    chanList_of_fixed _ fun e he => by rw [hB]; exact gateCE_layer_of_mate hq hn (fun v hv => (h v hv).symm) hH he
  have b1 := trace_chanList_adjoint _ (pairwise_reverse_layer σ₁) H H
  have b2 := trace_chanList_adjoint _ (pairwise_reverse_layer σ₂) H H
  have b3 := trace_chanList_adjoint _ (pairwise_reverse_layer σ₂) H A
  have b4 := trace_chanList_adjoint _ (pairwise_reverse_layer σ₁) H B
  rw [← hA] at b1 b4
  rw [← hB] at b2 b3
  rw [a1] at b3
  rw [a2] at b4
  have c1 : (Bᴴ * A).trace = (Aᴴ * A).trace := b3.symm.trans b1
  have c2 : (Aᴴ * B).trace = (Bᴴ * B).trace := b4.symm.trans b2
  have c3 : hsN (A - B) = 0 := by
    show ((A - B)ᴴ * (A - B)).trace.re = 0
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, c1, c2,
      sub_self, Complex.zero_re]
  rw [← hA, ← hB]
  exact sub_eq_zero.1 (eq_zero_of_hsN c3)

/-- **All layers without pairs inside `D` act on an operator on `D` in the same way**, up to a relabelling. -/
theorem exists_layer_shift (hq : 1 ≤ q) (hn : Even n) {D : Finset (Fin n)} {σ σ' : Equiv.Perm (Fin n)}
    (h : ∀ v ∈ D, mateSite σ v ∉ D) (h' : ∀ v ∈ D, mateSite σ' v ∉ D) {H : SecOp n q p p' Unit}
    (hH : ActsOn p p' Unit D H) : ∃ ν : Equiv.Perm (Fin n),
      chanList p p' Unit (matchLayer σ').reverse H = siteShift ν (chanList p p' Unit (matchLayer σ).reverse H) := by
  obtain ⟨f, hf1, hf2⟩ : ∃ f : Fin n → Fin n, (∀ v, v ∈ D → f v = v) ∧
      ∀ v, v ∉ D → f v = mateSite σ' (mateSite σ v) :=
    ⟨fun v => if v ∈ D then v else mateSite σ' (mateSite σ v), fun v hv => ite_eq_left hv, fun v hv => ite_eq_right hv⟩
  have hmate : ∀ v, v ∈ Ops.withMates σ D → v ∉ D → mateSite σ v ∈ D := by
    intro v hv hvD
    obtain ⟨i, hi, hj | hj⟩ := Ops.mem_withMates hv
    · exact absurd (by rw [hj]; exact hi) hvD
    · rw [hj, Ops.mateSite_invol]
      exact hi
  have hinj : ∀ a ∈ Ops.withMates σ D, ∀ b ∈ Ops.withMates σ D, f a = f b → a = b := by
    intro a ha b hb hab
    by_cases haD : a ∈ D
    · by_cases hbD : b ∈ D
      · rwa [hf1 a haD, hf1 b hbD] at hab
      · rw [hf1 a haD, hf2 b hbD] at hab
        exact absurd (by rw [← hab]; exact haD) (h' _ (hmate b hb hbD))
    · by_cases hbD : b ∈ D
      · rw [hf2 a haD, hf1 b hbD] at hab
        exact absurd (by rw [hab]; exact hbD) (h' _ (hmate a ha haD))
      · rw [hf2 a haD, hf2 b hbD] at hab
        exact mateSite_injective hn σ (mateSite_injective hn σ' hab)
  obtain ⟨ν, hν⟩ := exists_perm_eqOn (Ops.withMates σ D) f hinj
  have hν1 : ∀ v ∈ D, ν v = v := fun v hv => (hν v (Ops.mem_withMates_of_mem hv)).trans (hf1 v hv)
  have hν2 : ∀ v ∈ D, ν (mateSite σ v) = mateSite σ' v := by
    intro v hv
    rw [hν _ (Ops.mate_mem_withMates_of_mem hv), hf2 _ (h v hv), Ops.mateSite_invol]
  refine ⟨ν, ?_⟩
  rw [siteShift_layer, siteShift_of_fixed hH hν1]
  refine chanList_layer_congr hq hn (fun v hv => ?_) hH
  have h3 := mateSite_mul hn ν σ v
  rw [hν1 v hv, hν2 v hv] at h3
  exact h3.symm

/-! ## Averages over the layers -/

theorem listAvg_nonneg (s : ℕ) {F : List (Equiv.Perm (Fin n)) → ℝ} (h : ∀ Λ, 0 ≤ F Λ) : 0 ≤ MatchWeak.listAvg n s F := by
  unfold MatchWeak.listAvg
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun τ _ => h _)

/-- The average does not change when all layers are relabelled. -/
theorem listAvg_map_mul (s : ℕ) (ν : Equiv.Perm (Fin n)) (F : List (Equiv.Perm (Fin n)) → ℝ) :
    MatchWeak.listAvg n s (fun Λ => F (Λ.map fun σ => ν * σ)) = MatchWeak.listAvg n s F := by
  unfold MatchWeak.listAvg
  have h : ∑ τ : Fin s → Equiv.Perm (Fin n), F ((List.ofFn τ).map fun σ => ν * σ) =
      ∑ τ : Fin s → Equiv.Perm (Fin n), F (List.ofFn τ) := by
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.mulLeft ν) _ _ fun τ => congrArg F ?_
    rw [List.map_ofFn]
    rfl
  exact congrArg (fun z => (Fintype.card (Fin s → Equiv.Perm (Fin n)) : ℝ)⁻¹ * z) h

theorem trace_siteShift_mul {y : SecOp n q p p' Unit} (hy : SiteInv y) (ν : Equiv.Perm (Fin n)) (Z : SecOp n q p p' Unit) :
    (siteShift ν Z * y).trace = (Z * y).trace := by
  have h : siteShift ν Z * y = siteShift ν (Z * y) := by rw [siteShift_mul, hy ν]
  rw [h, trace_siteShift]

/-- The average over the layers in front of a layer does not depend on that layer, if it has no pair inside `D`. -/
theorem listAvg_layer_eq (hq : 1 ≤ q) (hn : Even n) {D : Finset (Fin n)} {σ σ' : Equiv.Perm (Fin n)}
    (h : ∀ v ∈ D, mateSite σ v ∉ D) (h' : ∀ v ∈ D, mateSite σ' v ∉ D) {H y : SecOp n q p p' Unit}
    (hH : ActsOn p p' Unit D H) (hy : SiteInv y) (s : ℕ) :
    MatchWeak.listAvg n s (fun Λ => (chanList p p' Unit (layersOf Λ).reverse
        (chanList p p' Unit (matchLayer σ').reverse H) * y).trace.re) =
      MatchWeak.listAvg n s fun Λ => (chanList p p' Unit (layersOf Λ).reverse
        (chanList p p' Unit (matchLayer σ).reverse H) * y).trace.re := by
  obtain ⟨ν, hν⟩ := exists_layer_shift hq hn h h' hH
  rw [← listAvg_map_mul s ν, hν]
  refine congrArg (MatchWeak.listAvg n s) (funext fun Λ => congrArg Complex.re ?_)
  rw [← siteShift_layersOf]
  exact trace_siteShift_mul hy ν _

/-! ## Sets of sites whose cones are disjoint trees -/

/-- The cones of the sites of `D` are disjoint trees. -/
def Sep (Λ : List (Equiv.Perm (Fin n))) (D : Finset (Fin n)) : Prop :=
  (∀ i ∈ D, TreeOK Λ i) ∧ ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (cone Λ i) (cone Λ j)

theorem sep_cons (hn : Even n) {σ : Equiv.Perm (Fin n)} {Λ : List (Equiv.Perm (Fin n))} {D : Finset (Fin n)}
    (h : Sep (σ :: Λ) D) : (∀ v ∈ D, mateSite σ v ∉ D) ∧ Sep Λ (Ops.withMates σ D) := by
  have sub1 : ∀ v, cone Λ v ⊆ cone (σ :: Λ) v := fun v => Finset.subset_union_left
  have sub2 : ∀ v, cone Λ (mateSite σ v) ⊆ cone (σ :: Λ) v := fun v => Finset.subset_union_right
  have ht : ∀ v ∈ D, TreeOK Λ v ∧ TreeOK Λ (mateSite σ v) ∧ Disjoint (cone Λ v) (cone Λ (mateSite σ v)) :=
    fun v hv => h.1 v hv
  refine ⟨fun v hv hm => ?_, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · have h1 := h.2 v hv _ hm (mateSite_ne hn σ v).symm
    exact Finset.disjoint_left.1 h1 (sub2 v (Ops.mem_cone_self Λ _)) (sub1 _ (Ops.mem_cone_self Λ _))
  · obtain ⟨v, hv, h1 | h1⟩ := Ops.mem_withMates ha
    · rw [h1]
      exact (ht v hv).1
    · rw [h1]
      exact (ht v hv).2.1
  · obtain ⟨v, hv, h1⟩ := Ops.mem_withMates ha
    obtain ⟨w, hw, h2⟩ := Ops.mem_withMates hb
    by_cases hvw : v = w
    · rw [← hvw] at h2
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hab
        · rw [h1, h2]
          exact (ht v hv).2.2
      · rcases h2 with h2 | h2
        · rw [h1, h2]
          exact (ht v hv).2.2.symm
        · exact absurd (h1.trans h2.symm) hab
    · have h3 := h.2 v hv w hw hvw
      have s1 : cone Λ a ⊆ cone (σ :: Λ) v := by
        rcases h1 with h1 | h1
        · rw [h1]
          exact sub1 v
        · rw [h1]
          exact sub2 v
      have s2 : cone Λ b ⊆ cone (σ :: Λ) w := by
        rcases h2 with h2 | h2
        · rw [h2]
          exact sub1 w
        · rw [h2]
          exact sub2 w
      exact Finset.disjoint_left.2 fun u hu hu' => Finset.disjoint_left.1 h3 (s1 hu) (s2 hu')

theorem card_withMates_le (σ : Equiv.Perm (Fin n)) (D : Finset (Fin n)) : (Ops.withMates σ D).card ≤ 2 * D.card := by
  have h1 := Finset.card_union_le D (D.image (mateSite σ))
  have h2 : (D.image (mateSite σ)).card ≤ D.card := Finset.card_image_le
  show (D ∪ D.image (mateSite σ)).card ≤ 2 * D.card
  omega

/-- **A given tree is no worse than random layers**: for `n` large, the expectation of an operator before given layers in an
invariant state is at most `1/(1 - ε)` times the average over all layers. -/
theorem tree_le_average (hq : 1 ≤ q) (s : ℕ) : ∀ (b : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 → ∃ n₀ : ℕ,
    ∀ (n : ℕ) (y : SecOp n q p p' Unit) (D : Finset (Fin n)) (Λ : List (Equiv.Perm (Fin n))) (H : SecOp n q p p' Unit),
      n₀ ≤ n → Even n → y.PosSemidef → SiteInv y → D.card ≤ b → Λ.length = s → Sep Λ D → H.PosSemidef →
        ActsOn p p' Unit D H →
          (1 - ε) * (chanList p p' Unit (layersOf Λ).reverse H * y).trace.re ≤
            MatchWeak.listAvg n s fun Λ' => (chanList p p' Unit (layersOf Λ').reverse H * y).trace.re := by
  induction s with
  | zero =>
    intro b ε hε _
    refine ⟨0, fun n y D Λ H _ _ hy _ _ hΛ _ hH _ => ?_⟩
    obtain rfl : Λ = [] := by
      cases Λ with
      | nil => rfl
      | cons σ Λ => exact absurd hΛ (Nat.succ_ne_zero _)
    have h1 : 0 ≤ (chanList p p' Unit (layersOf ([] : List (Equiv.Perm (Fin n)))).reverse H * y).trace.re :=
      Rqc.re_trace_mul_nonneg (posSemidef_chanList p p' Unit _ hH) hy
    have h2 := mul_nonneg hε.le h1
    rw [MatchWeak.listAvg_zero]
    linarith only [h1, h2]
  | succ s ih =>
    intro b ε hε hε1
    obtain ⟨N₁, hN₁⟩ := ih (2 * b) (ε / 2) (by linarith only [hε]) (by linarith only [hε1, hε])
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (1 + ε / 2) := ⟨_, rfl⟩
    have hL0 : 0 < L := by
      rw [hL]
      exact Real.log_pos (by linarith only [hε])
    have hLe : Real.exp L = 1 + ε / 2 := by
      rw [hL]
      exact Real.exp_log (by linarith only [hε])
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((b : ℝ) ^ 2 / (2 * L))
    refine ⟨max N₁ (max N₂ 2), fun n y D Λ H hn0 hn hy hinv hD hΛ hsep hH hDH => ?_⟩
    have n1 : N₁ ≤ n := (le_max_left _ _).trans hn0
    have n2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn0
    have n3 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn0
    obtain ⟨σ, Λ₀, rfl⟩ : ∃ σ Λ₀, Λ = σ :: Λ₀ := by
      cases Λ with
      | nil => exact absurd hΛ.symm (Nat.succ_ne_zero _)
      | cons σ Λ₀ => exact ⟨σ, Λ₀, rfl⟩
    have hΛ₀ : Λ₀.length = s := Nat.succ.inj hΛ
    obtain ⟨hgood, hsep'⟩ := sep_cons hn hsep
    obtain ⟨H₁, hH₁⟩ : ∃ H₁, H₁ = chanList p p' Unit (matchLayer σ).reverse H := ⟨_, rfl⟩
    have hP₁ : H₁.PosSemidef := by
      rw [hH₁]
      exact posSemidef_chanList p p' Unit _ hH
    have hA₁ : ActsOn p p' Unit (Ops.withMates σ D) H₁ := by
      rw [hH₁]
      exact actsOn_chanList hq _ (Ops.closed_withMates σ D) (actsOn_mono hq (fun i hi => Ops.mem_withMates_of_mem hi) hDH)
    have hcard : (Ops.withMates σ D).card ≤ 2 * b := (card_withMates_le σ D).trans (Nat.mul_le_mul_left 2 hD)
    have k1 := hN₁ n y (Ops.withMates σ D) Λ₀ H₁ n1 hn hy hinv hcard hΛ₀ hsep' hP₁ hA₁
    have hsplit : ∀ (τ : Equiv.Perm (Fin n)) (Λ' : List (Equiv.Perm (Fin n))),
        chanList p p' Unit (layersOf (τ :: Λ')).reverse H =
          chanList p p' Unit (layersOf Λ').reverse (chanList p p' Unit (matchLayer τ).reverse H) := by
      intro τ Λ'
      rw [Ops.layersOf_cons_reverse, chanList_append]
    rw [hsplit σ Λ₀, ← hH₁, MatchWeak.listAvg_succ]
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (chanList p p' Unit (layersOf Λ₀).reverse H₁ * y).trace.re := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = MatchWeak.listAvg n s fun Λ' =>
      (chanList p p' Unit (layersOf Λ').reverse H₁ * y).trace.re := ⟨_, rfl⟩
    rw [← hv, ← ha] at k1
    rw [← hv]
    have hv0 : 0 ≤ v := by
      rw [hv]
      exact Rqc.re_trace_mul_nonneg (posSemidef_chanList p p' Unit _ hP₁) hy
    have ha0 : 0 ≤ a := by
      rw [ha]
      exact listAvg_nonneg s fun Λ' => Rqc.re_trace_mul_nonneg (posSemidef_chanList p p' Unit _ hP₁) hy
    -- the first layer has a pair inside `D` with small probability
    have key : ∀ σ' : Equiv.Perm (Fin n), a * (2 - (2 : ℝ) ^ insideCount D σ') ≤
        MatchWeak.listAvg n s fun Λ' => (chanList p p' Unit (layersOf (σ' :: Λ')).reverse H * y).trace.re := by
      intro σ'
      by_cases h0 : insideCount D σ' = 0
      · have hgood' : ∀ v ∈ D, mateSite σ' v ∉ D := by
          intro v hv hm
          have h1 := card_filter_mateSite_le hn σ' D
          rw [h0, Nat.mul_zero] at h1
          have h2 := Finset.card_eq_zero.1 (Nat.le_zero.1 h1)
          have h3 : v ∈ D.filter fun i => mateSite σ' i ∈ D := Finset.mem_filter.2 ⟨hv, hm⟩
          rw [h2] at h3
          exact Finset.notMem_empty v h3
        have e1 : MatchWeak.listAvg n s (fun Λ' => (chanList p p' Unit (layersOf (σ' :: Λ')).reverse H * y).trace.re) = a := by
          rw [ha, hH₁, ← listAvg_layer_eq hq hn hgood hgood' hDH hinv s]
          exact congrArg (MatchWeak.listAvg n s) (funext fun Λ' => by rw [hsplit σ' Λ'])
        have e2 : a * (2 - (2 : ℝ) ^ insideCount D σ') = a := by
          rw [h0, pow_zero]
          ring
        rw [e1, e2]
      · obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (2 : ℝ) ^ insideCount D σ' := ⟨_, rfl⟩
        have h1 : (2 : ℝ) ≤ T := by
          have h2 : (2 : ℝ) ^ 1 ≤ 2 ^ insideCount D σ' :=
            pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 h0)
          rw [pow_one] at h2
          rw [hT]
          exact h2
        have h3 : 0 ≤ MatchWeak.listAvg n s fun Λ' => (chanList p p' Unit (layersOf (σ' :: Λ')).reverse H * y).trace.re :=
          listAvg_nonneg s fun Λ' => Rqc.re_trace_mul_nonneg (posSemidef_chanList p p' Unit _ hH) hy
        have h4 := mul_nonneg ha0 (sub_nonneg.2 h1)
        rw [← hT]
        refine le_trans ?_ h3
        linarith only [h4]
    refine le_trans ?_ (permAvg_mono key)
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = StrongKDesign.permAvg n fun σ' => (2 : ℝ) ^ insideCount D σ' := ⟨_, rfl⟩
    have e3 : StrongKDesign.permAvg n (fun σ' => a * (2 - (2 : ℝ) ^ insideCount D σ')) = a * (2 - P) := by
      rw [permAvg_const_mul, permAvg_sub, permAvg_const, hP]
    rw [e3]
    have hPle : P ≤ 1 + ε / 2 := by
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have h1 := permAvg_pow_insideCount_le hn n3 D (one_le_two : (1 : ℝ) ≤ 2)
      rw [← hP] at h1
      refine h1.trans ?_
      rw [← hLe]
      refine Real.exp_le_exp.2 ?_
      have h2 : (D.card : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hD) 2
      have h3 : (b : ℝ) ^ 2 ≤ n * (2 * L) :=
        (div_le_iff₀ (by linarith only [hL0])).1 (hN₂.trans (Nat.cast_le.2 n2))
      have h4 : (D.card : ℝ) ^ 2 / (2 * n) ≤ L := by
        rw [div_le_iff₀ (by linarith only [hn'])]
        linarith only [h2, h3]
      linarith only [h4]
    have q1 := mul_le_mul_of_nonneg_left hPle ha0
    have q2 := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 1 - ε / 2 by linarith only [hε1, hε])
    have q3 := mul_nonneg (sq_nonneg ε) hv0
    have q4 : (1 - ε / 2) * ((1 - ε / 2) * v) = v - ε * v + ε ^ 2 * v / 4 := by ring
    rw [q4] at q2
    linarith only [q1, q2, q3]

/-! ## The average over the relabellings -/

/-- The average of `y` over all relabellings of the sites. -/
def avgShift (y : SecOp n q p p' Unit) : SecOp n q p p' Unit :=
  ((n.factorial : ℝ)⁻¹) • ∑ ν : Equiv.Perm (Fin n), siteShift ν⁻¹ y

theorem posSemidef_avgShift {y : SecOp n q p p' Unit} (hy : y.PosSemidef) : (avgShift y).PosSemidef :=
  Matrix.PosSemidef.smul (posSemidef_sum Finset.univ fun ν _ => posSemidef_siteShift ν⁻¹ hy)
    (inv_nonneg.2 (Nat.cast_nonneg _))

theorem siteInv_avgShift (y : SecOp n q p p' Unit) : SiteInv (avgShift y) := by
  intro μ
  have h1 : siteShift μ (avgShift y) =
      ((n.factorial : ℝ)⁻¹) • siteShift μ (∑ ν : Equiv.Perm (Fin n), siteShift ν⁻¹ y) := rfl
  have h2 : ∑ ν : Equiv.Perm (Fin n), siteShift μ (siteShift ν⁻¹ y) = ∑ ν : Equiv.Perm (Fin n), siteShift ν⁻¹ y := by
    refine Fintype.sum_equiv (Equiv.mulRight μ⁻¹) _ _ fun ν => ?_
    show siteShift (μ * ν⁻¹) y = siteShift (ν * μ⁻¹)⁻¹ y
    rw [_root_.mul_inv_rev, inv_inv]
  have h3 : ((n.factorial : ℝ)⁻¹) • siteShift μ (∑ ν : Equiv.Perm (Fin n), siteShift ν⁻¹ y) =
      ((n.factorial : ℝ)⁻¹) • ∑ ν : Equiv.Perm (Fin n), siteShift ν⁻¹ y := by
    rw [siteShift_sum, h2]
  exact h1.trans h3

theorem typ_avgShift {x : ℝ} {y : SecOp n q (r + 1) (r' + 1) Unit} (hy : Typ x y) : Typ x (avgShift y) := by
  intro V i j hV
  have h : ∀ ν : Equiv.Perm (Fin n), latPair Unit V i j * siteShift ν⁻¹ y = 0 := fun ν => typ_siteShift hy ν⁻¹ V i j hV
  unfold avgShift
  rw [Matrix.mul_smul, Matrix.mul_sum, Finset.sum_eq_zero fun ν _ => h ν, smul_zero]

theorem permAvg_trace_siteShift (g y : SecOp n q p p' Unit) :
    StrongKDesign.permAvg n (fun ν => (siteShift ν g * y).trace.re) = (g * avgShift y).trace.re := by
  have h : ∀ ν : Equiv.Perm (Fin n), (siteShift ν g * y).trace.re = (g * siteShift ν⁻¹ y).trace.re := by
    intro ν
    rw [← trace_siteShift ν⁻¹ (siteShift ν g * y), siteShift_mul, siteShift_inv_siteShift]
  have h1 : (g * avgShift y).trace.re =
      (n.factorial : ℝ)⁻¹ * ∑ ν : Equiv.Perm (Fin n), (g * siteShift ν⁻¹ y).trace.re := by
    unfold avgShift
    rw [Matrix.mul_smul, trace_smul, Complex.smul_re, Matrix.mul_sum, trace_sum, Complex.re_sum, smul_eq_mul]
  have h2 : ∑ ν : Equiv.Perm (Fin n), (siteShift ν g * y).trace.re =
      ∑ ν : Equiv.Perm (Fin n), (g * siteShift ν⁻¹ y).trace.re := Finset.sum_congr rfl fun ν _ => h ν
  rw [h1, ← h2]
  rfl

theorem re_trace_avgShift (y : SecOp n q p p' Unit) : (avgShift y).trace.re = y.trace.re := by
  have h := permAvg_trace_siteShift 1 y
  have h1 : (fun ν : Equiv.Perm (Fin n) => (siteShift ν (1 : SecOp n q p p' Unit) * y).trace.re) = fun _ => y.trace.re :=
    funext fun ν => by rw [siteShift_one_op, Matrix.one_mul]
  rw [h1, permAvg_const, Matrix.one_mul] at h
  exact h.symm

/-- The average over random layers is the averaged channel. -/
theorem listAvg_eq_matchOut (m : ℕ) (G y : SecOp n q p p' Unit) :
    MatchWeak.listAvg n m (fun Λ => (chanList p p' Unit (layersOf Λ).reverse G * y).trace.re) =
      (G * matchOut p p' Unit n m y).trace.re := by
  have hrev : Function.Involutive fun τ : Fin m → Equiv.Perm (Fin n) => fun i => τ (Fin.rev i) := fun τ =>
    funext fun i => congrArg τ (Fin.rev_rev i)
  rw [re_trace_mul_matchOut]
  unfold MatchWeak.listAvg matchAvg
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (hrev.toPerm _) _ _ fun τ => ?_
  have h : layersOf (List.ofFn τ) = matchSched fun i => τ (Fin.rev i) := by
    have h1 : (List.ofFn τ).reverse = List.ofFn fun i => τ (Fin.rev i) := (ofFn_comp_rev' τ).symm
    unfold layersOf matchSched
    rw [h1, List.map_ofFn]
    rfl
  show (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      (chanList p p' Unit (layersOf (List.ofFn τ)).reverse G * y).trace.re =
    (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      (G * chanList p p' Unit (matchSched fun i => τ (Fin.rev i)) y).trace.re
  rw [h, trace_chanList_reverse_mul]

end Shift

/-! ## The cone of a tree, cut after the last layers -/

section Cut

theorem layersOf_append_reverse (Λ₁ Λ₂ : List (Equiv.Perm (Fin n))) :
    (layersOf (Λ₁ ++ Λ₂)).reverse = (layersOf Λ₁).reverse ++ (layersOf Λ₂).reverse := by
  induction Λ₁ with
  | nil => rfl
  | cons σ Λ₁ ih =>
    have h : (σ :: Λ₁) ++ Λ₂ = σ :: (Λ₁ ++ Λ₂) := rfl
    rw [h, Ops.layersOf_cons_reverse, Ops.layersOf_cons_reverse, ih, List.append_assoc]

theorem mem_cone_append {Λ₁ Λ₂ : List (Equiv.Perm (Fin n))} {i x : Fin n} :
    x ∈ cone (Λ₁ ++ Λ₂) i ↔ ∃ a ∈ cone Λ₁ i, x ∈ cone Λ₂ a := by
  induction Λ₁ generalizing i with
  | nil =>
    constructor
    · intro h
      exact ⟨i, Finset.mem_singleton_self i, h⟩
    · rintro ⟨a, ha, hx⟩
      have h1 : a = i := Finset.mem_singleton.1 ha
      rw [h1] at hx
      exact hx
  | cons σ Λ₁ ih =>
    constructor
    · intro h
      rcases Finset.mem_union.1 (show x ∈ cone (Λ₁ ++ Λ₂) i ∪ cone (Λ₁ ++ Λ₂) (mateSite σ i) from h) with h1 | h1
      · obtain ⟨a, ha, hx⟩ := ih.1 h1
        exact ⟨a, Finset.mem_union_left _ ha, hx⟩
      · obtain ⟨a, ha, hx⟩ := ih.1 h1
        exact ⟨a, Finset.mem_union_right _ ha, hx⟩
    · rintro ⟨a, ha, hx⟩
      show x ∈ cone (Λ₁ ++ Λ₂) i ∪ cone (Λ₁ ++ Λ₂) (mateSite σ i)
      rcases Finset.mem_union.1 (show a ∈ cone Λ₁ i ∪ cone Λ₁ (mateSite σ i) from ha) with h1 | h1
      · exact Finset.mem_union_left _ (ih.2 ⟨a, h1, hx⟩)
      · exact Finset.mem_union_right _ (ih.2 ⟨a, h1, hx⟩)

theorem treeOK_append {Λ₁ Λ₂ : List (Equiv.Perm (Fin n))} {i : Fin n} (h : TreeOK (Λ₁ ++ Λ₂) i) :
    TreeOK Λ₁ i ∧ Sep Λ₂ (cone Λ₁ i) := by
  induction Λ₁ generalizing i with
  | nil =>
    refine ⟨trivial, fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · rw [Finset.mem_singleton.1 (show a ∈ ({i} : Finset (Fin n)) from ha)]
      exact h
    · exact absurd ((Finset.mem_singleton.1 (show a ∈ ({i} : Finset (Fin n)) from ha)).trans
        (Finset.mem_singleton.1 (show b ∈ ({i} : Finset (Fin n)) from hb)).symm) hab
  | cons σ Λ₁ ih =>
    have h' : TreeOK (Λ₁ ++ Λ₂) i ∧ TreeOK (Λ₁ ++ Λ₂) (mateSite σ i) ∧
        Disjoint (cone (Λ₁ ++ Λ₂) i) (cone (Λ₁ ++ Λ₂) (mateSite σ i)) := h
    obtain ⟨h1, h2, h3⟩ := h'
    obtain ⟨t1, s1, d1⟩ := ih h1
    obtain ⟨t2, s2, d2⟩ := ih h2
    have cross : ∀ a ∈ cone Λ₁ i, ∀ b ∈ cone Λ₁ (mateSite σ i), Disjoint (cone Λ₂ a) (cone Λ₂ b) := fun a ha b hb =>
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 h3 (mem_cone_append.2 ⟨a, ha, hx⟩) (mem_cone_append.2 ⟨b, hb, hx'⟩)
    have hd : Disjoint (cone Λ₁ i) (cone Λ₁ (mateSite σ i)) := Finset.disjoint_left.2 fun a ha ha' =>
      Finset.disjoint_left.1 (cross a ha a ha') (Ops.mem_cone_self Λ₂ a) (Ops.mem_cone_self Λ₂ a)
    refine ⟨⟨t1, t2, hd⟩, fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · rcases Finset.mem_union.1 (show a ∈ cone Λ₁ i ∪ cone Λ₁ (mateSite σ i) from ha) with g | g
      · exact s1 a g
      · exact s2 a g
    · rcases Finset.mem_union.1 (show a ∈ cone Λ₁ i ∪ cone Λ₁ (mateSite σ i) from ha) with g | g
      · rcases Finset.mem_union.1 (show b ∈ cone Λ₁ i ∪ cone Λ₁ (mateSite σ i) from hb) with g' | g'
        · exact d1 a g b g' hab
        · exact cross a g b g'
      · rcases Finset.mem_union.1 (show b ∈ cone Λ₁ i ∪ cone Λ₁ (mateSite σ i) from hb) with g' | g'
        · exact (cross b g' a g).symm
        · exact d2 a g b g' hab

theorem card_cone_le (Λ : List (Equiv.Perm (Fin n))) (i : Fin n) : (cone Λ i).card ≤ 2 ^ Λ.length := by
  induction Λ generalizing i with
  | nil => exact (Finset.card_singleton i).le
  | cons σ Λ ih =>
    have h1 := Finset.card_union_le (cone Λ i) (cone Λ (mateSite σ i))
    have h2 := ih i
    have h3 := ih (mateSite σ i)
    have h4 : 2 ^ (σ :: Λ).length = 2 ^ Λ.length + 2 ^ Λ.length := by
      rw [List.length_cons, pow_succ, Nat.mul_two]
    rw [h4]
    exact h1.trans (Nat.add_le_add h2 h3)

theorem sep_mono {Λ : List (Equiv.Perm (Fin n))} {D D' : Finset (Fin n)} (h : D' ⊆ D) (hD : Sep Λ D) : Sep Λ D' :=
  ⟨fun a ha => hD.1 a (h ha), fun a ha b hb hab => hD.2 a (h ha) b (h hb) hab⟩

theorem contr_chanList {p p' : ℕ} (l : List (Edge n)) {E : SecOp n q p p' Unit} (h : (1 - E * Eᴴ).PosSemidef) :
    (1 - chanList p p' Unit l E * (chanList p p' Unit l E)ᴴ).PosSemidef := by
  have h1 := (posSemidef_chanList p p' Unit l h).add (posSemidef_chanList_mul_conjTranspose_sub l E)
  rw [map_sub, chanList_one, sub_add_sub_cancel] at h1
  exact h1

end Cut

end ConeOp

/-- **The operator of a tree.** `s` depends on `q`, `r`, `r'`, `δ` and `κ` only. -/
theorem exists_cone_operator {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) : ∃ s n₀ : ℕ,
    ∀ (n : ℕ) (Λ : List (Equiv.Perm (Fin n))) (i : Fin n) (E : SecOp n q (r + 1) (r' + 1) Unit), n₀ ≤ n → Even n →
      Λ.length = s → TreeOK Λ i → SiteTester n q (r + 1) (r' + 1) i E →
        ∃ g : SecOp n q (r + 1) (r' + 1) Unit, g.PosSemidef ∧ ActsOn (r + 1) (r' + 1) Unit ((cone Λ i).erase i) g ∧
          (g - chanList (r + 1) (r' + 1) Unit (layersOf Λ).reverse E *
            (chanList (r + 1) (r' + 1) Unit (layersOf Λ).reverse E)ᴴ).PosSemidef ∧
          ∀ y : SecOp n q (r + 1) (r' + 1) Unit, y.PosSemidef → Typ (δ * n) y →
            StrongKDesign.permAvg n (fun ν => (siteShift ν g * y).trace.re) ≤ κ * y.trace.re := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (2 * (r + 1 + (r' + 1))) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact pow_pos hq0 _
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ, κ₂ = κ / (4 * Q) := ⟨_, rfl⟩
  have hκ₂0 : 0 < κ₂ := by
    rw [hκ₂]
    exact div_pos hκ (by linarith only [hQ0])
  have hQκ : 4 * Q * κ₂ = κ := by
    rw [hκ₂]
    have h4 : 4 * Q ≠ 0 := (show 0 < 4 * Q by linarith only [hQ0]).ne'
    rw [mul_comm]
    exact div_mul_cancel₀ κ h4
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((q : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos hq0 2
  have hc1 : c < 1 := by
    rw [hc, div_lt_one (by linarith only [hq2])]
    linarith only [hq2]
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hκ₂0 hc1
  obtain ⟨m, N₁, hmix⟩ := exists_local_mixing hq r r' (2 ^ j) hδ hκ₂0
  obtain ⟨N₂, htree⟩ := tree_le_average (p := r + 1) (p' := r' + 1) hq1 m (2 ^ j) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨j + m, max N₁ N₂, fun n Λ i E hn0 hn hlen hT hE => ?_⟩
  have n1 : N₁ ≤ n := (le_max_left _ _).trans hn0
  have n2 : N₂ ≤ n := (le_max_right _ _).trans hn0
  obtain ⟨Λ₁, Λ₂, rfl, l1, l2⟩ : ∃ Λ₁ Λ₂ : List (Equiv.Perm (Fin n)), Λ = Λ₁ ++ Λ₂ ∧ Λ₁.length = j ∧ Λ₂.length = m := by
    refine ⟨Λ.take j, Λ.drop j, (List.take_append_drop j Λ).symm, ?_, ?_⟩
    · rw [List.length_take, hlen]
      omega
    · rw [List.length_drop, hlen]
      omega
  obtain ⟨hT₁, hsep⟩ := treeOK_append hT
  -- the last layers
  obtain ⟨X, hX⟩ : ∃ X, X = chanList (r + 1) (r' + 1) Unit (layersOf Λ₁).reverse E := ⟨_, rfl⟩
  have hXa : ActsOn (r + 1) (r' + 1) Unit (cone Λ₁ i) X := by
    rw [hX]
    exact actsOn_evolved hn Λ₁ hE.acts
  obtain ⟨G, hG⟩ : ∃ G, G = X * Xᴴ := ⟨_, rfl⟩
  have hG0 : G.PosSemidef := by
    rw [hG]
    exact posSemidef_self_mul_conjTranspose X
  have hG1 : (1 - G).PosSemidef := by
    rw [hG, hX]
    exact contr_chanList _ hE.contr
  have hGa : ActsOn (r + 1) (r' + 1) Unit (cone Λ₁ i) G := by
    rw [hG]
    exact actsOn_mul hq1 hXa (actsOn_conjTranspose hq1 hXa)
  have hGt : G.trace.re ≤ c ^ j * Fintype.card (PReg n q (r + 1) (r' + 1) × Unit) := by
    have h1 : G.trace.re = hsN X := by
      rw [hG]
      exact congrArg Complex.re (trace_mul_comm X Xᴴ)
    have h2 := trace_evolved_le hq hn hT₁ hE
    rw [← hX, ← hc, l1] at h2
    rw [h1]
    exact h2
  -- the site `i` is removed
  have hF := isCondExp_depW (q := q) (p := r + 1) (p' := r' + 1) hq1 ({i} : Finset (Fin n))
  obtain ⟨G', hG'⟩ : ∃ G', G' = depW {i} G := ⟨_, rfl⟩
  have hG'0 : G'.PosSemidef := by
    rw [hG']
    exact hF.posSemidef _ hG0
  have hG'1 : (1 - G').PosSemidef := by
    have h := hF.posSemidef _ hG1
    rw [map_sub, hF.map_one, ← hG'] at h
    exact h
  have hG'a : ActsOn (r + 1) (r' + 1) Unit ((cone Λ₁ i).erase i) G' := by
    rw [hG']
    exact actsOn_depW hq1 (fun v hv hvi => Finset.mem_erase.2 ⟨fun h => hvi (Finset.mem_singleton.2 h), hv⟩) hGa
  have hG't : G'.trace.re = G.trace.re := by rw [hG', hF.trace]
  have hQG : (Q • G' - G).PosSemidef := by
    rw [hQ, hG']
    exact posSemidef_index_depW hq1 i hG0
  have hsep' : Sep Λ₂ ((cone Λ₁ i).erase i) := sep_mono (Finset.erase_subset _ _) hsep
  have hcard : ((cone Λ₁ i).erase i).card ≤ 2 ^ j := by
    refine (Finset.card_le_card (Finset.erase_subset _ _)).trans ?_
    rw [← l1]
    exact card_cone_le Λ₁ i
  have hchan : chanList (r + 1) (r' + 1) Unit (layersOf (Λ₁ ++ Λ₂)).reverse E =
      chanList (r + 1) (r' + 1) Unit (layersOf Λ₂).reverse X := by
    rw [layersOf_append_reverse, chanList_append, hX]
  obtain ⟨K, hK⟩ : ∃ K, K = chanList (r + 1) (r' + 1) Unit (layersOf Λ₂).reverse G' := ⟨_, rfl⟩
  have hK0 : K.PosSemidef := by
    rw [hK]
    exact posSemidef_chanList (r + 1) (r' + 1) Unit _ hG'0
  refine ⟨Q • K, Matrix.PosSemidef.smul hK0 hQ0.le, ?_, ?_, fun y hy hTy => ?_⟩
  · -- the support
    have h1 := actsOn_layersOf hq1 Λ₂ ((cone Λ₁ i).erase i) hG'a
    rw [← hK] at h1
    have h2 : ((cone Λ₁ i).erase i).biUnion (cone Λ₂) ⊆ (cone (Λ₁ ++ Λ₂) i).erase i := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨ha1, ha2⟩ := Finset.mem_erase.1 ha
      refine Finset.mem_erase.2 ⟨fun hxi => ?_, mem_cone_append.2 ⟨a, ha2, hxa⟩⟩
      rw [hxi] at hxa
      exact Finset.disjoint_left.1 (hsep.2 a ha2 i (Ops.mem_cone_self Λ₁ i) ha1) hxa (Ops.mem_cone_self Λ₂ i)
    have h3 : Q • K = (Q : ℂ) • K := by
      ext a b
      rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [h3]
    exact (actsOn_mono hq1 h2 h1).smul _
  · -- the upper bound
    rw [hchan]
    have h1 := posSemidef_chanList (r + 1) (r' + 1) Unit (layersOf Λ₂).reverse hQG
    have h2 := h1.add (posSemidef_chanList_mul_conjTranspose_sub (layersOf Λ₂).reverse X)
    rw [map_sub, ← hG, sub_add_sub_cancel, LinearMap.map_smul_of_tower, ← hK] at h2
    exact h2
  · -- the average over the positions
    have hz := posSemidef_avgShift hy
    have hzi := siteInv_avgShift y
    have hzt := typ_avgShift hTy
    have hτ : (avgShift y).trace.re = y.trace.re := re_trace_avgShift y
    have hτ0 : 0 ≤ y.trace.re := (Complex.nonneg_iff.1 hy.trace_nonneg).1
    have k1 := htree n (avgShift y) ((cone Λ₁ i).erase i) Λ₂ G' n2 hn hz hzi hcard l2 hsep' hG'0 hG'a
    rw [listAvg_eq_matchOut, ← hK] at k1
    have k2 := hmix n (avgShift y) n1 hn hz hzi hzt ((cone Λ₁ i).erase i) G' hcard hG'a hG'0 hG'1
    rw [hτ] at k2
    have k3 : G'.trace.re / Fintype.card (PReg n q (r + 1) (r' + 1) × Unit) ≤ κ₂ := by
      refine le_trans ?_ hj.le
      rw [hG't]
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (pow_nonneg ?_ j) hGt
      rw [hc]
      exact div_nonneg zero_le_one (by linarith only [hq2])
    have k4 := mul_le_mul_of_nonneg_right k3 hτ0
    have k5 : (K * avgShift y).trace.re ≤ 4 * κ₂ * y.trace.re := by
      rw [add_mul] at k2
      linarith only [k1, k2, k4]
    have k6 : StrongKDesign.permAvg n (fun ν => (siteShift ν (Q • K) * y).trace.re) = Q * (K * avgShift y).trace.re := by
      rw [permAvg_trace_siteShift, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
    rw [k6]
    have k7 := mul_le_mul_of_nonneg_left k5 hQ0.le
    have k8 : Q * (4 * κ₂ * y.trace.re) = κ * y.trace.re := by
      rw [← hQκ]
      ring
    rw [k8] at k7
    exact k7

end StrongKDesign.MatchAdd

end
