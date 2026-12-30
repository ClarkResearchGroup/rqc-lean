import Designs.Strong.Relative.DegreeDecay.ShortChain
import Designs.Weak.Relative.HigherMoments.OneCopy.RegionCasimir
import RqcLean.Haar.Weingarten.SiteMomentBound
import RqcLean.Matrix.Projections.ShiftedPower

/-!
# One gate that leaves a region

Part C of the plan, first piece; also used in part D. Let `S` be a set of sites and `e` a gate with exactly one end in
`S`. After the average over the gate, a small Casimir operator of `S` implies a small one of `S` together with the
other end of the gate, up to a factor and a power.

## Main results

* **`exists_gate_shiftRpow_le`**: the inequality for the powers `(L + regionV)^(-r)`, for all small `r`.
* **`exists_norm_gate_leaving_le`**: the same with the spectral projections. This is (3.2) of the paper proof.

**Proof idea.** `LieAction.exists_integral_conj_le_site` (`RqcLean/Haar/Weingarten/GateAverage.lean`) is this
inequality for the exponent `1/512` and the register `α × (Fin q × Fin q)` (`exists_gateAverageBound`). A region `S` and
a gate in any position give such a splitting of the register (`exists_pairSplitting`). Smaller exponents and the
spectral projections follow by `RqcLean/Matrix/Projections/ShiftedPower.lean`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM shiftRpow splitReg vecE)

/-! ## The bound for one gate, for every site dimension -/

/-- The bound for the average over one gate holds for every `q ≥ 2`, with constants that depend on `q`. -/
theorem exists_gateAverageBound {q : ℕ} (hq : 2 ≤ q) : ∃ κ L : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 1 ≤ L ∧
    GateAverageBound q κ L 0 1 := by
  have : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  -- the negative moments of the scalar functions of the gate
  obtain ⟨W, _, _, e, he, lam, M₄, hlam, hmom⟩ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (e : W → Matrix (Fin q) (Fin q) ℂ) (_ : IsTracelessBasis e) (lam M₄ : ℝ), 0 < lam ∧
      SiteMoments (fun a => siteEmb (Fin q) (e a)) lam M₄ := by
    rcases (by omega : q = 2 ∨ 3 ≤ q) with rfl | hq3
    · refine ⟨Fin 3, inferInstance, inferInstance, _, isTracelessBasis_pauliMat, 10 / 89, 2, by norm_num, ?_⟩
      simp only [siteEmb_pauliMat]
      exact siteMoments_halfPauli
    · obtain ⟨T, hT⟩ := exists_isTracelessBasis (Fin q)
      have h := siteMoments_of_three_le (δ := Fin q) (by rwa [Fintype.card_fin]) hT
      refine ⟨Fin (Fintype.card (Fin q) * Fintype.card (Fin q) - 1), inferInstance, inferInstance, T, hT, _, _, ?_, h⟩
      rw [Fintype.card_fin]
      exact (inv_pos.2 (pow_pos hq0 3)).trans (lt_siteMomentConst hq3)
  -- a smaller constant, so that `mu q² ≤ 1`
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = min lam ((q : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hmu0 : 0 < mu := by
    rw [hmu]
    exact lt_min hlam (inv_pos.2 (pow_pos hq0 2))
  have hmu1 : mu ≤ lam := by
    rw [hmu]
    exact min_le_left _ _
  have hmu2 : mu * (q : ℝ) ^ 2 ≤ 1 := by
    have h1 : mu ≤ ((q : ℝ) ^ 2)⁻¹ := by
      rw [hmu]
      exact min_le_right _ _
    have h := mul_le_mul_of_nonneg_right h1 (sq_nonneg (q : ℝ))
    rwa [inv_mul_cancel₀ (pow_pos hq0 2).ne'] at h
  have hmom' : SiteMoments (fun a => siteEmb (Fin q) (e a)) mu M₄ := fun ω h1 h2 h3 => by
    refine ⟨(hmom ω h1 h2 h3).1.trans ?_, (hmom ω h1 h2 h3).2⟩
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmu1) (by norm_num)
  have h0 : 0 < mu * (q : ℝ) ^ 2 := mul_pos hmu0 (pow_pos hq0 2)
  obtain ⟨L, hL, hb⟩ := LieAction.exists_integral_conj_le_site (δ₂ := Fin q) (κ := mu * (q : ℝ) ^ 2 / 2) he hmom' hmu0
    (by rwa [Fintype.card_fin]) (half_pos h0) (by
      rw [Fintype.card_fin]
      exact half_lt_self h0)
  exact ⟨mu * (q : ℝ) ^ 2 / 2, L, half_pos h0, by linarith only [hmu2, h0], hL, hb⟩

/-! ## A region and a gate in any position -/

section Splitting

variable {n : ℕ}

/-- Configurations on two sites are pairs of values. -/
def pairEquiv {x y : Fin n} (hxy : x ≠ y) (q : ℕ) :
    Rqc.SiteReg ({x, y} : Finset (Fin n)) q ≃ Fin q × Fin q where
  toFun z := (z ⟨x, by simp⟩, z ⟨y, by simp⟩)
  invFun p k := if k.1 = x then p.1 else p.2
  left_inv z := by
    funext ⟨k, hk⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simp
    · obtain rfl := Finset.mem_singleton.1 hk
      simp [hxy.symm]
  right_inv p := by simp [hxy.symm]

/-- **The splitting of the register for a set `A` and two sites `x` and `y` off `A`.** The clauses identify the matrices
on `A ∪ {x}` and on `A ∪ {x, y}`, and the matrices on the two sites. -/
theorem exists_pairSplitting {A B C : Finset (Fin n)} {x y : Fin n} (hx : x ∉ A) (hy : y ∉ B) (hxy : x ≠ y)
    (hB : ∀ k, k ∈ B ↔ k ∈ A ∨ k = x) (hC : ∀ k, k ∈ C ↔ k ∈ B ∨ k = y) (q : ℕ) :
    ∃ (e : Reg n q ≃ (Rqc.SiteReg A q × (Fin q × Fin q)) × Rqc.CompReg C q)
      (f : (Rqc.SiteReg A q × Fin q) ≃ Rqc.SiteReg B q)
      (f' : (Rqc.SiteReg A q × (Fin q × Fin q)) ≃ Rqc.SiteReg C q),
      (∀ M, embFst (nestEquiv e (Equiv.prodAssoc _ (Fin q) (Fin q)).symm) (M.submatrix f f) =
        embFst (splitReg B q) M) ∧
      (∀ M, embFst e (M.submatrix f' f') = embFst (splitReg C q) M) ∧
      ∀ M, embFst e (embSnd (Equiv.refl _) M) =
        embFst (splitReg ({x, y} : Finset (Fin n)) q) (M.submatrix (pairEquiv hxy q) (pairEquiv hxy q)) := by
  let f : (Rqc.SiteReg A q × Fin q) ≃ Rqc.SiteReg B q := addSiteEquiv hx hB q
  let f' : (Rqc.SiteReg A q × (Fin q × Fin q)) ≃ Rqc.SiteReg C q :=
    ((Equiv.prodAssoc (Rqc.SiteReg A q) (Fin q) (Fin q)).symm.trans (f.prodCongr (Equiv.refl (Fin q)))).trans
      (addSiteEquiv hy hC q)
  let e : Reg n q ≃ (Rqc.SiteReg A q × (Fin q × Fin q)) × Rqc.CompReg C q :=
    (splitReg C q).trans (f'.symm.prodCongr (Equiv.refl _))
  have hBC : ∀ k, k ∈ C ↔ k ∈ A ∨ k = x ∨ k = y := fun k => by rw [hC, hB, or_assoc]
  refine ⟨e, f, f', fun M => ?_, fun M => ?_, fun M => ?_⟩
  · refine embFst_submatrix_eq (e := nestEquiv e (Equiv.prodAssoc _ (Fin q) (Fin q)).symm) (e' := splitReg B q) f
      (fun z => ?_) (fun z w => ?_) M
    · exact f.apply_symm_apply (splitReg B q z).1
    · change (z y, (splitReg C q z).2) = (w y, (splitReg C q w).2) ↔ _
      rw [Prod.mk.injEq, Rqc.splitReg_snd_eq_iff, Rqc.splitReg_snd_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        by_cases hkC : k ∈ C
        · rw [((hC k).1 hkC).resolve_left hk]
          exact h1
        · exact h2 k hkC
      · exact fun h => ⟨h y hy, fun k hk => h k fun hkB => hk ((hC k).2 (Or.inl hkB))⟩
  · exact embFst_submatrix_eq (e := e) (e' := splitReg C q) f' (fun z => f'.apply_symm_apply _) (fun z w => Iff.rfl) M
  · rw [← embFst_prodComm, embFst_embFst]
    refine (embFst_submatrix_eq (e := splitReg ({x, y} : Finset (Fin n)) q)
      (e' := nestEquiv e ((Equiv.refl (Rqc.SiteReg A q × (Fin q × Fin q))).trans
        (Equiv.prodComm (Rqc.SiteReg A q) (Fin q × Fin q)))) (pairEquiv hxy q) (fun z => rfl) (fun z w => ?_) M).symm
    change _ ↔ ((fun k : A => z k.1), (splitReg C q z).2) = ((fun k : A => w k.1), (splitReg C q w).2)
    rw [Prod.mk.injEq, Rqc.splitReg_snd_eq_iff, Rqc.splitReg_snd_eq_iff]
    constructor
    · refine fun h => ⟨funext fun k => h k.1 fun hk => ?_, fun k hk => h k fun hk' => hk ((hBC k).2 (Or.inr ?_))⟩
      · rcases Finset.mem_insert.1 hk with h' | h'
        · exact hx (h' ▸ k.2)
        · exact hy ((hB y).2 (Or.inl (Finset.mem_singleton.1 h' ▸ k.2)))
      · exact (Finset.mem_insert.1 hk').imp_right Finset.mem_singleton.1
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkC : k ∈ C
      · refine congrFun h1 ⟨k, ((hBC k).1 hkC).resolve_right fun h' => hk (Finset.mem_insert.2 ?_)⟩
        exact h'.imp_right Finset.mem_singleton.2
      · exact h2 k hkC

end Splitting

/-! ## One gate at a region -/

section Region

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The average over a region absorbs the unitaries on the region. -/
theorem refAction_R_mul_regionCE (S : Finset (Fin n)) (u : UG (↥S → Fin q)) :
    ((refAction n q t α).R (embFstU (splitReg S q) u) : OpSpace n q t α →L[ℂ] OpSpace n q t α) *
      hsCLM (regionCE t 0 α S) = hsCLM (regionCE t 0 α S) :=
  Rqc.clm_ext_vecE fun X => by
    rw [mul_apply_eq_comp, Rqc.hsCLM_vecE, refAction_R_vecE]
    exact congrArg vecE ((Rqc.inRepCommutant_groupTwirl (haar (↥S → Fin q)) ((parRepA t 0 α).comp (regionRep S))
      X).conj_eq u)

/-- One gate at a region, for the exponent `1/512`. The gate acts on the sites `x ∈ S` and `y ∉ S`. -/
theorem region_shiftRpow_mul_le {κ L : ℝ} (hq : 1 ≤ q) (hb : GateAverageBound q κ L 0 1)
    {S : Finset (Fin n)} {x y : Fin n} (hx : x ∈ S) (hy : y ∉ S) :
    hsCLM (regionCE t 0 α {x, y}) * shiftRpow L (regionV q t α S) (-(1 / 512)) * hsCLM (regionCE t 0 α {x, y}) ≤
      κ ^ (-(1 / 512) : ℝ) • (shiftRpow L (regionV q t α (S ∪ {x, y})) (-(1 / 512)) *
        hsCLM (regionCE t 0 α {x, y})) := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  obtain ⟨e, f, f', h1, h2, h3⟩ := exists_pairSplitting (A := S.erase x) (B := S) (C := S ∪ {x, y})
    (Finset.notMem_erase x S) hy hxy
    (fun k => by
      by_cases hk : k = x
      · simp [hk, hx]
      · simp [hk])
    (fun k => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | rfl | h)
        exacts [Or.inl h, Or.inl hx, Or.inr h]
      · exact fun h => h.imp_right Or.inr) q
  have := nonempty_region hq (S.erase x)
  obtain ⟨E, hE⟩ : ∃ E, E = hsCLM (regionCE (q := q) t 0 α ({x, y} : Finset (Fin n))) := ⟨_, rfl⟩
  have hEp : IsStarProjection E := by
    rw [hE]
    exact Rqc.IsHSProjection.isStarProjection_hsCLM (Rqc.isHSProjection_groupTwirl _ _)
  have hEE : E * E = E := hEp.isIdempotentElem.eq
  -- the average absorbs the gates of the splitting
  have hR : ∀ g : Matrix.unitaryGroup (Fin q × Fin q) ℂ, (((refAction n q t α).restrict e).R
      (embSndU (Equiv.refl (Rqc.SiteReg (S.erase x) q × (Fin q × Fin q))) g) :
        OpSpace n q t α →L[ℂ] OpSpace n q t α) * E = E := by
    intro g
    let u : UG (↥({x, y} : Finset (Fin n)) → Fin q) := ⟨_, Rqc.reindex_mem_unitary (pairEquiv hxy q).symm g.2⟩
    have h4 : embFstU e (embSndU (Equiv.refl (Rqc.SiteReg (S.erase x) q × (Fin q × Fin q))) g) =
        embFstU (splitReg ({x, y} : Finset (Fin n)) q) u := Subtype.ext (h3 _)
    rw [LieAction.restrict_R, h4, hE]
    exact refAction_R_mul_regionCE _ u
  have h5 := proj_mul_shiftRpow_mul_proj_le hb ((refAction n q t α).restrict e) hEp hR
  have e1 : ((refAction n q t α).restrict e).V (Equiv.prodAssoc (Rqc.SiteReg (S.erase x) q) (Fin q) (Fin q)).symm =
      regionV q t α S := by
    rw [LieAction.V_restrict]
    exact (refAction n q t α).V_congr f h1
  have e2 : (((Fintype.card (Rqc.SiteReg (S.erase x) q × (Fin q × Fin q)) : ℝ)⁻¹ : ℝ) : ℂ) •
      ((refAction n q t α).restrict e).cas = regionV q t α (S ∪ {x, y}) := (refAction n q t α).V_congr f' h2
  have hc : Commute E (regionV q t α (S ∪ {x, y})) := by
    rw [hE]
    exact (commute_regionV_regionCE (Or.inl Finset.subset_union_right)).symm
  rw [e1, e2, zero_mul, neg_zero, Rqc.shiftRpow_zero (LieAction.V_nonneg _ _), mul_one, one_mul,
    (Rqc.commute_shiftRpow hc _).eq, mul_assoc _ E E, hEE] at h5
  rw [← hE]
  exact h5

/-- One gate at a region, for the exponent `1/512` and both directions of the gate. -/
theorem gate_shiftRpow_le_of_bound {κ L : ℝ} (hq : 1 ≤ q) (hb : GateAverageBound q κ L 0 1)
    {S : Finset (Fin n)} {e : Edge n} (h : IsConflict S e) :
    hsCLM (gateCE t 0 α e) * shiftRpow L (regionV q t α S) (-(1 / 512)) * hsCLM (gateCE t 0 α e) ≤
      κ ^ (-(1 / 512) : ℝ) • (shiftRpow L (regionV q t α (S ∪ {e.1.1, e.1.2})) (-(1 / 512)) *
        hsCLM (gateCE t 0 α e)) := by
  rw [gateCE_eq_regionCE_pair]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact region_shiftRpow_mul_le hq hb h1 h2
  · rw [Finset.pair_comm]
    exact region_shiftRpow_mul_le hq hb h2 h1

end Region

/-- **One gate at a region, for powers.** The constants depend on `q` only. The set `S ∪ {e.1.1, e.1.2}` is `S` and the
other end of the gate. -/
theorem exists_gate_shiftRpow_le {q : ℕ} (hq : 2 ≤ q) : ∃ L C r₀ : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
    ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {S : Finset (Fin n)} {e : Edge n}, IsConflict S e →
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        hsCLM (gateCE t 0 α e) * shiftRpow L (regionV q t α S) (-r) * hsCLM (gateCE t 0 α e) ≤
          C • (shiftRpow L (regionV q t α (S ∪ {e.1.1, e.1.2})) (-r) * hsCLM (gateCE t 0 α e)) := by
  obtain ⟨κ, L, hκ, hκ1, hL, hb⟩ := exists_gateAverageBound hq
  have hκc : 1 ≤ κ ^ (-(1 / 512) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ hκ1 (by norm_num)
  refine ⟨L, κ ^ (-(1 / 512) : ℝ), 1 / 512, hL, hκc, by norm_num, by norm_num, fun {n t} α _ _ {S e} he r hr hr' => ?_⟩
  have hE : IsStarProjection (hsCLM (gateCE (q := q) t 0 α e)) :=
    Rqc.IsHSProjection.isStarProjection_hsCLM (Rqc.isHSProjection_groupTwirl _ _)
  have hEW : Commute (hsCLM (gateCE t 0 α e)) (regionV q t α (S ∪ {e.1.1, e.1.2})) := by
    rw [gateCE_eq_regionCE_pair]
    exact (commute_regionV_regionCE (Or.inl Finset.subset_union_right)).symm
  have h := Rqc.conj_shiftRpow_le_of_le (one_pos.trans_le hL) hE (regionV_nonneg S) (regionV_nonneg _)
    (commute_regionV (Or.inl Finset.subset_union_left)) hEW (one_pos.trans_le hκc) (by norm_num)
    (gate_shiftRpow_le_of_bound (by omega) hb he) hr.le hr'
  refine h.trans ?_
  -- the constant `C^(r/r₀)` is at most `C`
  have hpos : 0 ≤ shiftRpow L (regionV q t α (S ∪ {e.1.1, e.1.2})) (-r) * hsCLM (gateCE t 0 α e) :=
    (Rqc.commute_shiftRpow hEW (-r)).symm.mul_nonneg (cfc_nonneg fun v hv => Real.rpow_nonneg
      (add_nonneg (zero_le_one.trans hL) (spectrum_nonneg_of_nonneg (regionV_nonneg _) hv)) _) hE.nonneg
  refine smul_le_smul_of_nonneg_right ?_ hpos
  calc _ ≤ (κ ^ (-(1 / 512) : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hκc ((div_le_one (by norm_num)).2 hr')
    _ = _ := Real.rpow_one _

/-- **One gate at a region, for spectral projections.** On operators with `regionV ≤ τ` on `S` and `regionV > w` on
`S` and the other end of the gate, the average over the gate has norm at most a power of `(1 + τ) / (1 + w)`. -/
theorem exists_norm_gate_leaving_le {q : ℕ} (hq : 2 ≤ q) : ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {n t : ℕ} (α : Type)
    [Fintype α] [DecidableEq α] {S : Finset (Fin n)} {e : Edge n}, IsConflict S e → ∀ τ w : ℝ, 0 ≤ τ → 0 ≤ w →
      ‖hsCLM (gateCE t 0 α e) * regionVLow q t α S τ * (1 - regionVLow q t α (S ∪ {e.1.1, e.1.2}) w)‖ ^ 2 ≤
        C * ((1 + τ) / (1 + w)) ^ c := by
  obtain ⟨L, C, r, hL, hC, hr, -, h⟩ := exists_gate_shiftRpow_le hq
  refine ⟨C * L ^ r, r, one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hL hr.le), hr,
    fun {n t} α _ _ {S e} he τ w hτ hw => ?_⟩
  refine Rqc.norm_sq_mul_specLow_mul_le hL (Rqc.IsHSProjection.isStarProjection_hsCLM (Rqc.isHSProjection_groupTwirl _ _))
    (regionV_nonneg S) (regionV_nonneg _) (commute_regionV (Or.inl Finset.subset_union_left)) ?_
    (zero_le_one.trans hC) hr.le (h α he r hr le_rfl) hτ hw
  rw [gateCE_eq_regionCE_pair]
  exact (commute_regionV_regionCE (Or.inl Finset.subset_union_right)).symm

end StrongKDesign

end
