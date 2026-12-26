import Misc.Designs.ExactTwoDesigns.SiteTwirl

/-!
# Exact strong 2-designs in one dimension: the twirl over a dressed gate

`lawTw ν e` is the average over the gate law `ν` on the edge `e`, on two copies of the register. `pairTw e` is the
twirl over independent Haar gates on the two sites of `e`.

* `swapWeight_bounds`, `isProbabilityMeasure_dressedGate`: the weights of a dressed gate are probabilities.
* `lawTw_dressedGate_eq`: the average over a dressed gate is `pairTw e ∘ M ∘ pairTw e`, with `M` the mixture of the
  conjugations with the identity, SWAP and `W`.
* `pairTw_wallOp`, `pairTw_regionCE`: `pairTw e` fixes the domain walls and absorbs the twirls at the sites of `e`.
* `lawTw_dressedGate_wallOp`: on the domain walls, the average over a dressed gate with a perfect tensor acts by the
  kernel `gateKer`.
* `lawTw_dressedGate_regionCE`, `lawTw_regionCE_comm`: the average over a dressed gate absorbs the one-site twirls at
  its two sites; the average over any gate law commutes with the one-site twirls at the other sites.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The weights -/

private theorem four_le_sq (hq : 2 ≤ q) : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

theorem swapWeight_bounds (hq : 2 ≤ q) (u : ℕ) :
    0 ≤ swapWeight q u ∧ (q : ℝ) ^ 2 * swapWeight q u ≤ 1 := by
  have h4 := four_le_sq hq
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hQ : (1 : ℝ) ≤ (q : ℝ) ^ (2 * u) := one_le_pow₀ hq'
  have hp : (q : ℝ) ^ (2 * u + 2) = (q : ℝ) ^ (2 * u) * (q : ℝ) ^ 2 := pow_add _ _ _
  have hge : (4 : ℝ) ≤ (q : ℝ) ^ (2 * u) * (q : ℝ) ^ 2 := by
    calc (4 : ℝ) = 1 * 4 := by norm_num
      _ ≤ (q : ℝ) ^ (2 * u) * (q : ℝ) ^ 2 := mul_le_mul hQ h4 (by norm_num) (by linarith)
  have hden : 0 < (q : ℝ) ^ (2 * u + 2) - 1 := by
    rw [hp]
    linarith
  refine ⟨div_nonneg (by linarith) hden.le, ?_⟩
  rw [swapWeight, ← mul_div_assoc, div_le_one hden, hp]
  have he : (q : ℝ) ^ 2 * ((q : ℝ) ^ (2 * u) - 1) = (q : ℝ) ^ (2 * u) * (q : ℝ) ^ 2 - (q : ℝ) ^ 2 := by ring
  rw [he]
  linarith

theorem isProbabilityMeasure_gateMix (hq : 2 ≤ q) (W : UG (Fin q × Fin q)) {b : ℝ} (h0 : 0 ≤ b)
    (h1 : (q : ℝ) ^ 2 * b ≤ 1) : IsProbabilityMeasure (gateMix W b) := by
  have h4 := four_le_sq hq
  have p0 : 0 ≤ 1 - (q : ℝ) ^ 2 * b := by linarith
  have p2 : 0 ≤ ((q : ℝ) ^ 2 - 1) * b := mul_nonneg (by linarith) h0
  constructor
  simp only [gateMix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add p0 h0, ← ENNReal.ofReal_add (add_nonneg p0 h0) p2,
    show 1 - (q : ℝ) ^ 2 * b + b + ((q : ℝ) ^ 2 - 1) * b = 1 by ring, ENNReal.ofReal_one]

theorem continuous_localGate : Continuous (localGate (q := q)) := by
  have h : Continuous fun x : UG (Fin q) × UG (Fin q) =>
      (x.1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (x.2 : Matrix (Fin q) (Fin q) ℂ) := by
    refine continuous_matrix fun a b => ?_
    exact ((continuous_subtype_val.comp continuous_fst).matrix_elem a.1 b.1).mul
      ((continuous_subtype_val.comp continuous_snd).matrix_elem a.2 b.2)
  exact h.subtype_mk _

/-- The gate of `dressedGate` depends continuously on its factors. -/
theorem continuous_dressed : Continuous
    fun x : (UG (Fin q) × UG (Fin q)) × (UG (Fin q × Fin q) × (UG (Fin q) × UG (Fin q))) =>
      localGate x.1 * x.2.1 * localGate x.2.2 :=
  ((continuous_localGate.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).mul
    (continuous_localGate.comp (continuous_snd.comp continuous_snd))

theorem isProbabilityMeasure_dressedGate (hq : 2 ≤ q) (W : UG (Fin q × Fin q)) {b : ℝ} (h0 : 0 ≤ b)
    (h1 : (q : ℝ) ^ 2 * b ≤ 1) : IsProbabilityMeasure (dressedGate W b) := by
  have hm := isProbabilityMeasure_gateMix hq W h0 h1
  constructor
  rw [dressedGate, Measure.map_apply continuous_dressed.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-! ## Independent Haar gates on the two sites of an edge -/

/-- `u ⊗ v` as a continuous homomorphism -/
def localRep (q : ℕ) : UG (Fin q) × UG (Fin q) →ₜ* UG (Fin q × Fin q) where
  toFun := localGate
  map_one' := Subtype.ext Matrix.one_kronecker_one
  map_mul' x y := Subtype.ext (Matrix.mul_kronecker_mul (x.1 : Matrix (Fin q) (Fin q) ℂ)
    (y.1 : Matrix (Fin q) (Fin q) ℂ) (x.2 : Matrix (Fin q) (Fin q) ℂ) (y.2 : Matrix (Fin q) (Fin q) ℂ))
  continuous_toFun := continuous_localGate

/-- twirl over independent Haar gates on the two sites of `e` -/
def pairTw (e : Edge n) : Module.End ℂ (TwoMat n q) :=
  Rqc.groupTwirl ((haar (Fin q)).prod (haar (Fin q))) ((parRepA 2 0 Unit).comp ((gateRep e).comp (localRep q)))

theorem isCondExp_pairTw (e : Edge n) : Rqc.IsCondExp (pairTw (q := q) e) :=
  Rqc.isCondExp_groupTwirl _ _

/-- The gate `u ⊗ v` on `e` is the product of `u` at the first site and `v` at the second site. -/
theorem gateRep_localGate (e : Edge n) (u v : UG (Fin q)) :
    gateRep e (localGate (u, v)) = regionRep {e.1.1} (siteUG e.1.1 u) * regionRep {e.1.2} (siteUG e.1.2 v) := by
  have hd : Disjoint ({e.1.1} : Finset (Fin n)) {e.1.2} := Finset.disjoint_singleton.2 e.2
  have hiff : ∀ x y : Reg n q, (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) ↔ AgreeOff ({e.1.1} ∪ {e.1.2}) x y := by
    intro x y
    constructor
    · intro h k hk
      exact h k (fun h' => hk (Finset.mem_union_left _ (Finset.mem_singleton.2 h')))
        fun h' => hk (Finset.mem_union_right _ (Finset.mem_singleton.2 h'))
    · intro h k hk1 hk2
      refine h k fun hk => ?_
      rcases Finset.mem_union.1 hk with h' | h'
      · exact hk1 (Finset.mem_singleton.1 h')
      · exact hk2 (Finset.mem_singleton.1 h')
  refine Subtype.ext (Matrix.ext fun x y => ?_)
  show embedGate e ((u : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (v : Matrix (Fin q) (Fin q) ℂ)) x y =
    (embedRegion {e.1.1} (siteUG e.1.1 u : Matrix (↥({e.1.1} : Finset (Fin n)) → Fin q) _ ℂ) *
      embedRegion {e.1.2} (siteUG e.1.2 v : Matrix (↥({e.1.2} : Finset (Fin n)) → Fin q) _ ℂ) :
        Matrix (Reg n q) (Reg n q) ℂ) x y
  rw [embedRegion_mul_apply_of_disjoint hd, embedGate_apply]
  exact if_congr (hiff x y) rfl rfl

theorem coe_parRepA_two_mul (U V : UG (Reg n q)) :
    (parRepA 2 0 Unit (U * V) : TwoMat n q) = (parRepA 2 0 Unit U : TwoMat n q) * (parRepA 2 0 Unit V : TwoMat n q) :=
  congrArg Subtype.val (map_mul (parRepA (n := n) (q := q) 2 0 Unit) U V)

theorem inRepCommutant_local_wallOp (e : Edge n) (S : Finset (Fin n)) :
    Rqc.InRepCommutant ((parRepA (n := n) (q := q) 2 0 Unit).comp ((gateRep e).comp (localRep q))) (wallOp S) := by
  intro x
  show (parRepA 2 0 Unit (gateRep e (localGate (x.1, x.2))) : TwoMat n q) * wallOp S =
    wallOp S * (parRepA 2 0 Unit (gateRep e (localGate (x.1, x.2))) : TwoMat n q)
  rw [gateRep_localGate, coe_parRepA_two_mul]
  have h1 : (parRepA 2 0 Unit (regionRep {e.1.1} (siteUG e.1.1 x.1)) : TwoMat n q) * wallOp S =
      wallOp S * (parRepA 2 0 Unit (regionRep {e.1.1} (siteUG e.1.1 x.1)) : TwoMat n q) :=
    inRepCommutant_site_wallOp e.1.1 S (siteUG e.1.1 x.1)
  have h2 : (parRepA 2 0 Unit (regionRep {e.1.2} (siteUG e.1.2 x.2)) : TwoMat n q) * wallOp S =
      wallOp S * (parRepA 2 0 Unit (regionRep {e.1.2} (siteUG e.1.2 x.2)) : TwoMat n q) :=
    inRepCommutant_site_wallOp e.1.2 S (siteUG e.1.2 x.2)
  generalize (parRepA 2 0 Unit (regionRep {e.1.1} (siteUG e.1.1 x.1)) : TwoMat n q) = A at h1 ⊢
  generalize (parRepA 2 0 Unit (regionRep {e.1.2} (siteUG e.1.2 x.2)) : TwoMat n q) = B at h2 ⊢
  rw [Matrix.mul_assoc A B (wallOp S), h2, ← Matrix.mul_assoc A (wallOp S) B, h1, Matrix.mul_assoc (wallOp S) A B]

/-- The twirl over the two sites of `e` fixes every domain wall. -/
theorem pairTw_wallOp (e : Edge n) (S : Finset (Fin n)) : pairTw e (wallOp (q := q) S) = wallOp S :=
  Rqc.groupTwirl_of_inRepCommutant _ (inRepCommutant_local_wallOp e S)

theorem regionCE_pairTw (e : Edge n) {k : Fin n} (hk : k = e.1.1 ∨ k = e.1.2) (X : TwoMat n q) :
    regionCE 2 0 Unit {k} (pairTw e X) = pairTw e X := by
  have hX := Rqc.inRepCommutant_groupTwirl ((haar (Fin q)).prod (haar (Fin q)))
    ((parRepA (n := n) (q := q) 2 0 Unit).comp ((gateRep e).comp (localRep q))) X
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  show (parRepA 2 0 Unit (regionRep {k} u) : TwoMat n q) * pairTw e X =
    pairTw e X * (parRepA 2 0 Unit (regionRep {k} u) : TwoMat n q)
  have hg : ∃ x : UG (Fin q) × UG (Fin q), gateRep e (localGate x) = regionRep {k} u := by
    rcases hk with hk | hk
    · subst hk
      refine ⟨(Rqc.reindexUG (siteConf q e.1.1) u, 1), ?_⟩
      rw [gateRep_localGate, siteUG_reindexUG, map_one, map_one, mul_one]
    · subst hk
      refine ⟨(1, Rqc.reindexUG (siteConf q e.1.2) u), ?_⟩
      rw [gateRep_localGate, siteUG_reindexUG, map_one, map_one, one_mul]
  obtain ⟨x, hx⟩ := hg
  rw [← hx]
  exact hX x

/-- **The twirl over the two sites of `e` absorbs the twirl at one of them.** -/
theorem pairTw_regionCE (e : Edge n) {k : Fin n} (hk : k = e.1.1 ∨ k = e.1.2) (X : TwoMat n q) :
    pairTw e (regionCE 2 0 Unit {k} X) = pairTw e X :=
  (isCondExp_regionCE (q := q) 2 0 Unit {k}).comp_eq_of_comp_eq (isCondExp_pairTw e)
    (fun Y => regionCE_pairTw e hk Y) X

/-! ## Conjugation with a fixed gate -/

theorem gateConj_mul (e : Edge n) (g h : UG (Fin q × Fin q)) (X : TwoMat n q) :
    gateConj e (g * h) X = gateConj e g (gateConj e h X) := by
  have hm : (parRepA 2 0 Unit (gateRep e (g * h)) : TwoMat n q) =
      (parRepA 2 0 Unit (gateRep e g) : TwoMat n q) * (parRepA 2 0 Unit (gateRep e h) : TwoMat n q) := by
    rw [map_mul (gateRep e) g h, coe_parRepA_two_mul]
  unfold gateConj
  rw [hm, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem gateConj_add (e : Edge n) (g : UG (Fin q × Fin q)) (X Y : TwoMat n q) :
    gateConj e g (X + Y) = gateConj e g X + gateConj e g Y := by
  unfold gateConj
  rw [Matrix.mul_add, Matrix.add_mul]

theorem gateConj_smul (e : Edge n) (g : UG (Fin q × Fin q)) (c : ℂ) (X : TwoMat n q) :
    gateConj e g (c • X) = c • gateConj e g X := by
  unfold gateConj
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem continuous_gateConj (e : Edge n) (X : TwoMat n q) : Continuous fun g => gateConj e g X :=
  Rqc.continuous_conj_rep ((parRepA (n := n) (q := q) 2 0 Unit).comp (gateRep e)) X

/-- Conjugation with a fixed gate commutes with the average over the two one-site gates. -/
theorem gateConj_pairTw (e : Edge n) (g : UG (Fin q × Fin q)) (X : TwoMat n q) (i j : Two n q) :
    gateConj e g (pairTw e X) i j =
      ∫ x, gateConj e (g * localGate x) X i j ∂(haar (Fin q)).prod (haar (Fin q)) := by
  have hc : Continuous fun x : UG (Fin q) × UG (Fin q) => gateConj e (localGate x) X :=
    (continuous_gateConj e X).comp continuous_localGate
  have hp : pairTw e X = Rqc.mint ((haar (Fin q)).prod (haar (Fin q))) fun x => gateConj e (localGate x) X := rfl
  have h1 : gateConj e g (pairTw e X) =
      Rqc.mint ((haar (Fin q)).prod (haar (Fin q))) fun x => gateConj e g (gateConj e (localGate x) X) := by
    rw [hp]
    show (parRepA 2 0 Unit (gateRep e g) : TwoMat n q) * _ * (parRepA 2 0 Unit (gateRep e g) : TwoMat n q)ᴴ = _
    rw [Rqc.mint_mul_left _ hc, Rqc.mint_mul_right _ (continuous_const.matrix_mul hc)]
    rfl
  rw [h1]
  show ∫ x, gateConj e g (gateConj e (localGate x) X) i j ∂(haar (Fin q)).prod (haar (Fin q)) = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact congrFun (congrFun (gateConj_mul e g (localGate x) X).symm i) j

/-! ## The average over a dressed gate -/

theorem integral_gateMix (hq : 2 ≤ q) (W : UG (Fin q × Fin q)) {b : ℝ} (h0 : 0 ≤ b) (h1 : (q : ℝ) ^ 2 * b ≤ 1)
    {f : UG (Fin q × Fin q) → ℂ} (hf : Continuous f) :
    ∫ g, f g ∂gateMix W b = ((1 - (q : ℝ) ^ 2 * b : ℝ) : ℂ) * f 1 + (b : ℂ) * f (swapTwo q) +
      ((((q : ℝ) ^ 2 - 1) * b : ℝ) : ℂ) * f W := by
  have h4 := four_le_sq hq
  have p0 : 0 ≤ 1 - (q : ℝ) ^ 2 * b := by linarith
  have p2 : 0 ≤ ((q : ℝ) ^ 2 - 1) * b := mul_nonneg (by linarith) h0
  have hi : ∀ (r : ℝ) (g : UG (Fin q × Fin q)), Integrable f (ENNReal.ofReal r • Measure.dirac g) := fun r g =>
    (Rqc.integrable_of_continuous (Measure.dirac g) hf).smul_measure ENNReal.ofReal_ne_top
  rw [gateMix, integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _), integral_add_measure (hi _ _) (hi _ _),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal p0, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal p2, Complex.real_smul,
    Complex.real_smul, Complex.real_smul]

/-- **The average over a dressed gate.** -/
theorem lawTw_dressedGate_eq (hq : 2 ≤ q) (W : UG (Fin q × Fin q)) {b : ℝ} (h0 : 0 ≤ b) (h1 : (q : ℝ) ^ 2 * b ≤ 1)
    [IsProbabilityMeasure (dressedGate W b)] (e : Edge n) (X : TwoMat n q) :
    lawTw (dressedGate W b) e X = pairTw e (((1 - (q : ℝ) ^ 2 * b : ℝ) : ℂ) • pairTw e X +
      (b : ℂ) • gateConj e (swapTwo q) (pairTw e X) +
      ((((q : ℝ) ^ 2 - 1) * b : ℝ) : ℂ) • gateConj e W (pairTw e X)) := by
  have hm := isProbabilityMeasure_gateMix hq W h0 h1
  ext i j
  have hf : Continuous fun g : UG (Fin q × Fin q) => gateConj e g X i j := (continuous_gateConj e X).matrix_elem i j
  have hfd : Continuous fun x : (UG (Fin q) × UG (Fin q)) × (UG (Fin q × Fin q) × (UG (Fin q) × UG (Fin q))) =>
      gateConj e (localGate x.1 * x.2.1 * localGate x.2.2) X i j := hf.comp continuous_dressed
  -- the integral over the inner one-site gates and over the choice of the gate
  have hin : ∀ u : UG (Fin q) × UG (Fin q),
      ∫ y, gateConj e (localGate u * y.1 * localGate y.2) X i j
          ∂(gateMix W b).prod ((haar (Fin q)).prod (haar (Fin q))) =
        gateConj e (localGate u) (((1 - (q : ℝ) ^ 2 * b : ℝ) : ℂ) • pairTw e X +
          (b : ℂ) • gateConj e (swapTwo q) (pairTw e X) +
          ((((q : ℝ) ^ 2 - 1) * b : ℝ) : ℂ) • gateConj e W (pairTw e X)) i j := by
    intro u
    have hcy : Continuous fun y : UG (Fin q × Fin q) × (UG (Fin q) × UG (Fin q)) =>
        gateConj e (localGate u * y.1 * localGate y.2) X i j :=
      hf.comp ((continuous_const.mul continuous_fst).mul (continuous_localGate.comp continuous_snd))
    have hcg : Continuous fun g : UG (Fin q × Fin q) => gateConj e (localGate u * g) (pairTw e X) i j :=
      ((continuous_gateConj e (pairTw e X)).comp (continuous_const.mul continuous_id)).matrix_elem i j
    calc ∫ y, gateConj e (localGate u * y.1 * localGate y.2) X i j
          ∂(gateMix W b).prod ((haar (Fin q)).prod (haar (Fin q)))
        = ∫ g, ∫ x, gateConj e (localGate u * g * localGate x) X i j ∂(haar (Fin q)).prod (haar (Fin q))
            ∂gateMix W b := integral_prod _ (Rqc.integrable_of_continuous _ hcy)
      _ = ∫ g, gateConj e (localGate u * g) (pairTw e X) i j ∂gateMix W b :=
          integral_congr_ae (Filter.Eventually.of_forall fun g => (gateConj_pairTw e (localGate u * g) X i j).symm)
      _ = ((1 - (q : ℝ) ^ 2 * b : ℝ) : ℂ) * gateConj e (localGate u * 1) (pairTw e X) i j +
            (b : ℂ) * gateConj e (localGate u * swapTwo q) (pairTw e X) i j +
            ((((q : ℝ) ^ 2 - 1) * b : ℝ) : ℂ) * gateConj e (localGate u * W) (pairTw e X) i j :=
          integral_gateMix hq W h0 h1 hcg
      _ = _ := by
          rw [gateConj_add, gateConj_add, gateConj_smul, gateConj_smul, gateConj_smul, mul_one, gateConj_mul,
            gateConj_mul, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]
  calc lawTw (dressedGate W b) e X i j = ∫ g, gateConj e g X i j ∂dressedGate W b := rfl
    _ = ∫ x, gateConj e (localGate x.1 * x.2.1 * localGate x.2.2) X i j ∂((haar (Fin q)).prod (haar (Fin q))).prod
          ((gateMix W b).prod ((haar (Fin q)).prod (haar (Fin q)))) :=
        integral_map continuous_dressed.measurable.aemeasurable hf.aestronglyMeasurable
    _ = ∫ u, ∫ y, gateConj e (localGate u * y.1 * localGate y.2) X i j
          ∂(gateMix W b).prod ((haar (Fin q)).prod (haar (Fin q))) ∂(haar (Fin q)).prod (haar (Fin q)) :=
        integral_prod _ (Rqc.integrable_of_continuous _ hfd)
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hin)

/-- **A dressed gate acts on the domain walls by `gateKer`.** For a crossing bond the terms `wallOp (S ∆ e)` from SWAP
and from the perfect tensor cancel. -/
theorem lawTw_dressedGate_wallOp (hq : 2 ≤ q) {W : UG (Fin q × Fin q)} (hW : IsPerfectTensor W) {b : ℝ}
    (h0 : 0 ≤ b) (h1 : (q : ℝ) ^ 2 * b ≤ 1) [IsProbabilityMeasure (dressedGate W b)] (e : Edge n)
    (S : Finset (Fin n)) (l : TwoMat n q →ₗ[ℂ] ℂ) :
    l (lawTw (dressedGate W b) e (wallOp S)) = gateKer q b e (fun S' => l (wallOp S')) S := by
  have hk : gateKer q b e (fun S' => l (wallOp S')) S =
      (1 - ((q : ℝ) ^ 2 + 1) * b) • l (wallOp S) +
        (((q : ℝ) ^ 2 + 1) * b) • cutAvg q e (fun S' => l (wallOp S')) S := rfl
  by_cases he : IsConflict S e
  · have hcut : cutAvg q e (fun S' => l (wallOp S')) S = ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) •
        (l (wallOp (S ∪ {e.1.1, e.1.2})) + l (wallOp (S \ {e.1.1, e.1.2}))) := ite_eq_left he
    have h2 : lawTw (dressedGate W b) e (wallOp S) = pairTw e (((1 - (q : ℝ) ^ 2 * b : ℝ) : ℂ) • wallOp S +
        (b : ℂ) • wallOp (symmDiff S {e.1.1, e.1.2}) +
        ((((q : ℝ) ^ 2 - 1) * b : ℝ) : ℂ) • gateConj e W (wallOp S)) := by
      rw [lawTw_dressedGate_eq hq W h0 h1, pairTw_wallOp, gateConj_swapTwo he]
    have h3 : lawTw (dressedGate W b) e (wallOp S) = ((1 - (q : ℝ) ^ 2 * b : ℝ) : ℂ) • wallOp S +
        (b : ℂ) • wallOp (symmDiff S {e.1.1, e.1.2}) + ((((q : ℝ) ^ 2 - 1) * b : ℝ) : ℂ) •
          (((q : ℂ) / ((q : ℂ) ^ 2 - 1)) • (wallOp (S ∪ {e.1.1, e.1.2}) + wallOp (S \ {e.1.1, e.1.2})) -
            ((q : ℂ) ^ 2 - 1)⁻¹ • (wallOp S + wallOp (symmDiff S {e.1.1, e.1.2}))) := by
      have hR : ∀ (x y z : ℂ) (A B C : TwoMat n q), regionCE 2 0 Unit {e.1.1} (x • A + y • B + z • C) =
          x • regionCE 2 0 Unit {e.1.1} A + y • regionCE 2 0 Unit {e.1.1} B + z • regionCE 2 0 Unit {e.1.1} C := by
        intro x y z A B C
        simp only [map_add, map_smul]
      rw [h2, ← pairTw_regionCE e (k := e.1.1) (Or.inl rfl), hR, regionCE_wallOp, regionCE_wallOp,
        regionCE_gateConj_perfect hq hW he]
      simp only [map_add, map_sub, map_smul, pairTw_wallOp]
    rw [h3, hk, hcut]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, Complex.real_smul]
    push_cast
    have hQ : (q : ℂ) ^ 2 - 1 ≠ 0 := Rqc.natCast_sq_sub_one_ne_zero hq
    have hQ' : (q : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast (show q ^ 2 + 1 ≠ 0 by omega)
    have a1 : ((q : ℂ) ^ 2 - 1) * ((q : ℂ) / ((q : ℂ) ^ 2 - 1)) = q := mul_div_cancel₀ _ hQ
    have a2 : ((q : ℂ) ^ 2 - 1) * ((q : ℂ) ^ 2 - 1)⁻¹ = 1 := mul_inv_cancel₀ hQ
    have a3 : ((q : ℂ) ^ 2 + 1) * ((q : ℂ) / ((q : ℂ) ^ 2 + 1)) = q := mul_div_cancel₀ _ hQ'
    generalize (q : ℂ) / ((q : ℂ) ^ 2 - 1) = c1 at a1 ⊢
    generalize ((q : ℂ) ^ 2 - 1)⁻¹ = c2 at a2 ⊢
    generalize (q : ℂ) / ((q : ℂ) ^ 2 + 1) = c3 at a3 ⊢
    generalize l (wallOp S) = x0
    generalize l (wallOp (symmDiff S {e.1.1, e.1.2})) = x1
    generalize l (wallOp (S ∪ {e.1.1, e.1.2})) = x2
    generalize l (wallOp (S \ {e.1.1, e.1.2})) = x3
    linear_combination (b : ℂ) * (x2 + x3) * a1 - (b : ℂ) * (x0 + x1) * a2 - (b : ℂ) * (x2 + x3) * a3
  · have hcut : cutAvg q e (fun S' => l (wallOp S')) S = l (wallOp S) := ite_eq_right he
    have h2 : lawTw (dressedGate W b) e (wallOp S) = wallOp S :=
      Rqc.groupTwirl_of_inRepCommutant (dressedGate W b) (inRepCommutant_gate_wallOp he)
    rw [h2, hk, hcut, ← add_smul, sub_add_cancel, one_smul]

/-- **The average over a dressed gate absorbs the twirls at its two sites.** -/
theorem lawTw_dressedGate_regionCE (hq : 2 ≤ q) (W : UG (Fin q × Fin q)) {b : ℝ} (h0 : 0 ≤ b)
    (h1 : (q : ℝ) ^ 2 * b ≤ 1)
    [IsProbabilityMeasure (dressedGate W b)] (e : Edge n) {k : Fin n} (hk : k = e.1.1 ∨ k = e.1.2) (X : TwoMat n q) :
    lawTw (dressedGate W b) e (regionCE 2 0 Unit {k} X) = lawTw (dressedGate W b) e X := by
  rw [lawTw_dressedGate_eq hq W h0 h1, lawTw_dressedGate_eq hq W h0 h1, pairTw_regionCE e hk]

/-- **The average over any gate law on `e` commutes with the twirl at a site that is not in `e`.** -/
theorem lawTw_regionCE_comm (ν : Measure (UG (Fin q × Fin q))) [IsProbabilityMeasure ν] (e : Edge n) {k : Fin n}
    (hk : k ≠ e.1.1 ∧ k ≠ e.1.2) (X : TwoMat n q) :
    lawTw ν e (regionCE 2 0 Unit {k} X) = regionCE 2 0 Unit {k} (lawTw ν e X) := by
  have m1 : e.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := Finset.mem_insert_self _ _
  have m2 : e.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) {k} := by
    refine Finset.disjoint_singleton_right.2 fun h => ?_
    rcases Finset.mem_insert.1 h with h' | h'
    · exact hk.1 h'
    · exact hk.2 (Finset.mem_singleton.1 h')
  have hc : ∀ (g : UG (Fin q × Fin q)) (u : UG (↥({k} : Finset (Fin n)) → Fin q)),
      gateRep e g * regionRep {k} u = regionRep {k} u * gateRep e g := by
    intro g u
    rw [← regionRep_gateLocalU e m1 m2 g]
    exact Subtype.ext (embedRegion_comm_of_disjoint hd _ _)
  have hA : ∀ u : UG (↥({k} : Finset (Fin n)) → Fin q),
      Rqc.InRepCommutant ((parRepA (n := n) (q := q) 2 0 Unit).comp (gateRep e))
        (parRepA 2 0 Unit (regionRep {k} u) : TwoMat n q) := by
    intro u g
    show (parRepA 2 0 Unit (gateRep e g) : TwoMat n q) * (parRepA 2 0 Unit (regionRep {k} u) : TwoMat n q) =
      (parRepA 2 0 Unit (regionRep {k} u) : TwoMat n q) * (parRepA 2 0 Unit (gateRep e g) : TwoMat n q)
    rw [← coe_parRepA_two_mul, ← coe_parRepA_two_mul, hc]
  refine Rqc.map_groupTwirl (haar (↥({k} : Finset (Fin n)) → Fin q))
    (π := (parRepA (n := n) (q := q) 2 0 Unit).comp (regionRep {k}))
    (σ := (parRepA (n := n) (q := q) 2 0 Unit).comp (regionRep {k})) (lawTw ν e) (fun u Y => ?_) X
  show lawTw ν e ((parRepA 2 0 Unit (regionRep {k} u) : TwoMat n q) * Y *
      (parRepA 2 0 Unit (regionRep {k} u) : TwoMat n q)ᴴ) =
    (parRepA 2 0 Unit (regionRep {k} u) : TwoMat n q) * lawTw ν e Y *
      (parRepA 2 0 Unit (regionRep {k} u) : TwoMat n q)ᴴ
  have e1 := Rqc.groupTwirl_mul_right ν (hA u).conjTranspose
    ((parRepA 2 0 Unit (regionRep {k} u) : TwoMat n q) * Y)
  have e2 := Rqc.groupTwirl_mul_left ν (hA u) Y
  rw [e2] at e1
  exact e1

end StrongKDesign
