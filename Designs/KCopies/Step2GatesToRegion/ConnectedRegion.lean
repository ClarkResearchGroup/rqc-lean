import RqcLean.Entropy.Factorization.JensenShannon
import Designs.KCopies.Step2GatesToRegion.RelativeEntropyForm
import Designs.KCopies.Step5OneUnitaryOrTwo.Defect
import Designs.KCopies.HilbertSchmidt.WindowGap

/-!
# The cost of a connected set of sites in `qjs` form

For a connected set of edges `Γ` with vertex set `U` (`ConnOn Γ U`), the twirl `T` on the sites of `U`, shared
(`regionCE`) or independent (`latIndepCE`), satisfies

  `D(ρ‖T_U ρ) ≤ locC q γ · k · |U| · Σ_{g ∈ Γ} qjs(ρ, T_g ρ)`

for `p + p' ≤ k` and `PathGapGe q k γ`, with an arbitrary finite reference. The coefficient is linear in `k`.

## Main results

* `gapE_regionCE`, `gapF_latIndepCE`: the Hilbert–Schmidt gap of the gates of `Γ` below the twirl on `U`;
* **`Drel_regionCE_le_sum_qjs`**, **`Drel_latIndepCE_le_sum_qjs`**: the two estimates.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

/-- The constant of the cost of a connected set. -/
def locC (q : ℕ) (γ : ℝ) : ℝ := 64 * (7 / 10 + 2 * Real.log q) / γ ^ 2 + 8

theorem locC_nonneg {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) : 0 ≤ locC q γ := by
  unfold locC
  have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  positivity

/-- The arithmetic of the constant: `C = (q^a)^{2r}`, gap `c ≥ γ²/4`, `m ≥ 1` gates. -/
theorem coef_le_locC {q k a r m : ℕ} {γ c : ℝ} (hq : 1 ≤ q) (hγ : 0 < γ) (hc : γ ^ 2 / 4 ≤ c) (hr : 1 ≤ r)
    (hrk : r ≤ k) (ha : 2 ≤ a) (hm : 1 ≤ m) :
    16 * Real.log (4 * (((q ^ a : ℕ) : ℝ) ^ (2 * r))) / c + 16 / m ≤ locC q γ * k * a := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq := Real.log_nonneg hq1
  have hka : (2 : ℝ) ≤ (k : ℝ) * a := by
    have : 2 ≤ k * a := le_trans ha (Nat.le_mul_of_pos_left a (by omega))
    exact_mod_cast this
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hlog4 : Real.log 4 ≤ 14 / 10 := by
    have h := Real.log_two_lt_d9
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog : Real.log (4 * (((q ^ a : ℕ) : ℝ) ^ (2 * r))) ≤ (7 / 10 + 2 * Real.log q) * ((k : ℝ) * a) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by positivity)), Real.log_pow, Nat.cast_pow, Real.log_pow]
    have h1 : ((2 * r : ℕ) : ℝ) * ((a : ℝ) * Real.log q) ≤ 2 * ((k : ℝ) * a) * Real.log q := by
      have h2 : (r : ℝ) * a ≤ (k : ℝ) * a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrk) (Nat.cast_nonneg a)
      have h3 := mul_le_mul_of_nonneg_right h2 hlq
      push_cast
      linarith
    linarith
  have h4 : 16 * Real.log (4 * (((q ^ a : ℕ) : ℝ) ^ (2 * r))) / c ≤
      64 * (7 / 10 + 2 * Real.log q) / γ ^ 2 * ((k : ℝ) * a) := by
    have hnum : 0 ≤ 16 * ((7 / 10 + 2 * Real.log q) * ((k : ℝ) * a)) := by positivity
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hc0.le).trans ?_
    refine (div_le_div_of_nonneg_left hnum (by positivity) hc).trans (le_of_eq ?_)
    field_simp
    ring
  have h5 : (16 : ℝ) / m ≤ 8 * ((k : ℝ) * a) := by
    have h6 : (16 : ℝ) / m ≤ 16 := div_le_self (by norm_num) (by exact_mod_cast hm)
    linarith
  have e : locC q γ * k * a = 64 * (7 / 10 + 2 * Real.log q) / γ ^ 2 * ((k : ℝ) * a) + 8 * ((k : ℝ) * a) := by
    unfold locC; ring
  linarith

/-! ## Hilbert–Schmidt facts -/

section HSFacts

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- `hsF` is invariant under a relabelling of the basis. -/
theorem hsF_pullMap (e : ι ≃ κ) (E : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    hsF (pullMap e E) X = hsF E (X.submatrix e.symm e.symm) := by
  have h : Xᴴ * (X - pullMap e E X) = ((X.submatrix e.symm e.symm)ᴴ *
      (X.submatrix e.symm e.symm - E (X.submatrix e.symm e.symm))).submatrix e e := by
    rw [← submatrix_mul_equiv _ _ e e e, ← conjTranspose_submatrix, submatrix_sub, Pi.sub_apply,
      Pi.sub_apply, submatrix_symm_submatrix, pullMap_apply]
  unfold hsF
  rw [h, Rqc.trace_submatrix_equiv]

/-- For commuting conditional expectations `C, G`: `hsF (C ∘ G) ≤ hsF C + hsF G`. -/
theorem hsF_comp_le {C G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hC : IsCondExp C) (hG : IsCondExp G)
    (hCG : IsCondExp (C ∘ₗ G)) (h : ∀ X, G (C X) = C (G X)) (X : Matrix ι ι ℂ) :
    hsF (C ∘ₗ G) X ≤ hsF C X + hsF G X := by
  rw [hsF_eq_sub hCG, hsF_eq_sub hC, LinearMap.comp_apply, ← h X]
  have h1 := hsF_eq_sub hG (C X)
  rw [hsF_eq hG] at h1
  have e : C X - G (C X) = C (X - G X) := by rw [h X, map_sub]
  rw [e] at h1
  have h2 := hsN_map_le hC (X - G X)
  rw [← hsF_eq hG] at h2
  linarith

end HSFacts

/-! ## The edge channels -/

section Edge

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The shared twirl `E_z` on the edge `z` (the identity on a loop). -/
def edgeCE (z : Sym2 (Fin n)) : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  if h : (Quot.out z).1 ≠ (Quot.out z).2 then gateCE p p' α ⟨Quot.out z, h⟩ else LinearMap.id

/-- `qjs(ρ, E_z ρ)`. -/
def edgeQJS (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (z : Sym2 (Fin n)) : ℝ :=
  Rqc.qjs ρ (edgeCE p p' α z ρ)

/-- `qjs(ρ, F_z ρ)`, the independent twirl on the sites of `z`. -/
def edgeQJSF (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (z : Sym2 (Fin n)) : ℝ :=
  Rqc.qjs ρ (latIndepCE p p' α z.toFinset ρ)

theorem isCondExp_edgeCE (z : Sym2 (Fin n)) : IsCondExp (edgeCE (q := q) p p' α z) := by
  unfold edgeCE
  split_ifs
  · exact isCondExp_gateCE (q := q) p p' α _
  · exact Rqc.isCondExp_linearMap_id

theorem edgeCE_edgeSym (e : Edge n) : edgeCE (q := q) p p' α (edgeSym e) = gateCE p p' α e := by
  set w := Quot.out (edgeSym e) with hwdef
  have hw : s(w.1, w.2) = s(e.1.1, e.1.2) := Quot.out_eq (edgeSym e)
  have hne : w.1 ≠ w.2 := by
    intro h
    apply e.2
    rw [← Sym2.mk_isDiag_iff, ← hw, Sym2.mk_isDiag_iff]
    exact h
  unfold edgeCE
  rw [dite_eq_left hne, gateCE_eq_of_edgeSym_eq (q := q) p p' α (e := ⟨Quot.out (edgeSym e), hne⟩) (f := e) hw]

theorem edgeQJS_nonneg {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (z : Sym2 (Fin n)) : 0 ≤ edgeQJS p p' α ρ z := by
  have hE := isCondExp_edgeCE (q := q) p p' α z
  exact qjs_nonneg_of_trace_re_eq hρ (hE.posDef hρ) (by rw [hE.trace])

theorem edgeQJSF_nonneg {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (z : Sym2 (Fin n)) : 0 ≤ edgeQJSF p p' α ρ z := by
  have hE := isCondExp_latIndepCE (q := q) p p' α z.toFinset
  exact qjs_nonneg_of_trace_re_eq hρ (hE.posDef hρ) (by rw [hE.trace])

end Edge

/-! ## The Hilbert–Schmidt gap on a connected set -/

section Gap

variable {n q k : ℕ} {γ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
variable {Γ : Finset (Sym2 (Fin n))} {U : Finset (Fin n)}

/-- **The tree comparison on a connected set**: any edge functional `f` above the gate forms `hsF E_e X` satisfies
`γ² hsF E_U X ≤ 2 Σ_{z ∈ Γ} f z`. -/
theorem gap_of_listing (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p') (hpk : p + p' ≤ k)
    (P : SubVPath Γ U) (h2 : 2 ≤ U.card) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {f : Sym2 (Fin n) → ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hf : ∀ e : Edge n, hsF (gateCE p p' α e) X ≤ f (edgeSym e)) :
    γ ^ 2 * hsF (regionCE p p' α U) X ≤ 2 * ∑ z ∈ Γ, f z := by
  have hcard : U.card ≤ n := card_le_of_finset U
  have hn0 : 0 + U.card ≤ n := by omega
  have hpath := hsGap_blockTwirl (vInterval P.v 0 U.card hn0) p p' α hgap hr hpk h2
    (fun i => (parRepA p p' α).comp (gateRep (blockEdge (vInterval P.v 0 U.card hn0) i))) (fun i u => rfl) X
  have hreg := regionCE_pathSitesV_eq_blockTwirl (q := q) p p' α P.v (a := 0) (c := U.card) (by omega) hcard
  rw [P.sites] at hreg
  have hreg2 : regionCE (q := q) p p' α U = blockTwirl (vInterval P.v 0 U.card hn0) p p' α := hreg
  rw [← hreg2] at hpath
  have hsum : γ * hsF (regionCE p p' α U) X ≤ ∑ j : Fin (U.card - 1),
      hsF (gateCE p p' α (vEdge P.v j (by have := j.2; omega))) X := by
    refine hpath.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    have := blockEdge_vInterval P.v hn0 j
    simp only [Nat.zero_add] at this
    rw [this]
    rfl
  have hj : ∀ j : Fin (U.card - 1),
      γ * hsF (gateCE p p' α (vEdge P.v j (by have := j.2; omega))) X ≤ segSum P f j := by
    intro j
    have hjn : j.1 + 1 < n := by have := j.2; omega
    have h := hsF_gateCE_le_seg p p' α hγ hgap hr hpk (P.seg j) (P.two_le_len j) (vEdge P.v j hjn)
      (P.ends_mem j hjn).1 (P.ends_mem j hjn).2 X
    unfold segSum
    rw [dite_eq_left j.2]
    exact h.trans (Finset.sum_le_sum fun i _ => hf _)
  have h3 : γ * (γ * hsF (regionCE p p' α U) X) ≤ 2 * ∑ z ∈ Γ, f z :=
    calc γ * (γ * hsF (regionCE p p' α U) X)
        ≤ γ * ∑ j : Fin (U.card - 1), hsF (gateCE p p' α (vEdge P.v j (by have := j.2; omega))) X :=
          mul_le_mul_of_nonneg_left hsum hγ.le
      _ = ∑ j : Fin (U.card - 1), γ * hsF (gateCE p p' α (vEdge P.v j (by have := j.2; omega))) X := by
          rw [Finset.mul_sum]
      _ ≤ ∑ j : Fin (U.card - 1), segSum P f j := Finset.sum_le_sum fun j _ => hj j
      _ = ∑ j ∈ Finset.range (U.card - 1), segSum P f j := (Finset.sum_range fun j => segSum P f j).symm
      _ ≤ _ := sum_segSum_le P hf0
  nlinarith [h3]

/-- **The gap of the gates of `Γ` below the shared twirl on `U`.** -/
theorem gapE_regionCE (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p') (hpk : p + p' ≤ k)
    (hU : ConnOn Γ U) (hΓ : Γ.Nonempty) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    γ ^ 2 / 2 * hsF (regionCE p p' α U) X ≤ ∑ z ∈ Γ, hsF (edgeCE p p' α z) X := by
  have h2 := connOn_two_le_card hU hΓ
  obtain ⟨P⟩ := subVPath_exists hU h2
  have h := gap_of_listing p p' α hγ hgap hr hpk P h2 X (f := fun z => hsF (edgeCE p p' α z) X)
    (fun z => hsF_nonneg (isCondExp_edgeCE p p' α z) X) (fun e => by rw [edgeCE_edgeSym])
  linarith

/-- **The gap of the independent gates of `Γ` below the independent twirl on `U`.** -/
theorem gapF_latIndepCE (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (hpk : p + p' ≤ k) (hU : ConnOn Γ U) (hΓ : Γ.Nonempty)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    γ ^ 2 / 4 * hsF (latIndepCE p p' α U) X ≤ ∑ z ∈ Γ, hsF (latIndepCE p p' α z.toFinset) X := by
  have h2 := connOn_two_le_card hU hΓ
  obtain ⟨P⟩ := subVPath_exists hU h2
  have hsplit : hsF (latIndepCE p p' α U) X ≤ hsF (latConjCE p p' α U) X + hsF (latFwdCE p p' α U) X :=
    hsF_comp_le (isCondExp_latConjCE p p' α U) (isCondExp_latFwdCE p p' α U)
      (isCondExp_latIndepCE (q := q) p p' α U) (fun Y => latFwdCE_latConjCE_comm p p' α U U Y) X
  have hfwd : γ ^ 2 * hsF (latFwdCE p p' α U) X ≤ 2 * ∑ z ∈ Γ, hsF (latIndepCE p p' α z.toFinset) X := by
    have h := gap_of_listing p 0 ((Fin p' → StrongDesign.Reg n q) × α) hγ hgap (by omega) (by omega) P h2
      (X.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)
      (f := fun z => hsF (latFwdCE p p' α z.toFinset) X)
      (fun z => hsF_nonneg (isCondExp_latFwdCE p p' α _) X) (fun e => by
        simp only [latFwdCE, hsF_pullMap, edgeSym, Sym2.toFinset_mk_eq]
        exact hsF_le_of_comp (isCondExp_gateCE (q := q) p 0 _ e) (isCondExp_regionCE (q := q) p 0 _ _)
          (fun Y => regionCE_gateCE p 0 _ e (by simp) (by simp) Y) _)
    rw [latFwdCE, hsF_pullMap]
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by norm_num))
    refine hsF_le_of_comp (isCondExp_latFwdCE p p' α _) (isCondExp_latIndepCE (q := q) p p' α _) (fun Y => ?_) X
    show latConjCE p p' α z.toFinset (latFwdCE p p' α z.toFinset (latFwdCE p p' α z.toFinset Y)) = _
    rw [(isCondExp_latFwdCE p p' α _).idem]
    rfl
  have hconj : γ ^ 2 * hsF (latConjCE p p' α U) X ≤ 2 * ∑ z ∈ Γ, hsF (latIndepCE p p' α z.toFinset) X := by
    have h := gap_of_listing 0 p' ((Fin p → StrongDesign.Reg n q) × α) hγ hgap (by omega) (by omega) P h2
      (X.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)
      (f := fun z => hsF (latConjCE p p' α z.toFinset) X)
      (fun z => hsF_nonneg (isCondExp_latConjCE p p' α _) X) (fun e => by
        simp only [latConjCE, hsF_pullMap, edgeSym, Sym2.toFinset_mk_eq]
        exact hsF_le_of_comp (isCondExp_gateCE (q := q) 0 p' _ e) (isCondExp_regionCE (q := q) 0 p' _ _)
          (fun Y => regionCE_gateCE 0 p' _ e (by simp) (by simp) Y) _)
    rw [latConjCE, hsF_pullMap]
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by norm_num))
    refine hsF_le_of_comp (isCondExp_latConjCE p p' α _) (isCondExp_latIndepCE (q := q) p p' α _) (fun Y => ?_) X
    show latConjCE p p' α z.toFinset (latFwdCE p p' α z.toFinset (latConjCE p p' α z.toFinset Y)) = _
    rw [latFwdCE_latConjCE_comm, (isCondExp_latConjCE p p' α _).idem]
    rfl
  have h := mul_le_mul_of_nonneg_left hsplit (sq_nonneg γ)
  rw [mul_add] at h
  linarith

end Gap

/-! ## The cost of a connected set -/

section Cost

variable {n q k : ℕ} {γ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
variable {Γ : Finset (Sym2 (Fin n))} {U : Finset (Fin n)}

theorem sum_fin_equivFin (Γ : Finset (Sym2 (Fin n))) (g : Sym2 (Fin n) → ℝ) :
    ∑ i : Fin Γ.card, g (Γ.equivFin.symm i).1 = ∑ z ∈ Γ, g z := by
  rw [Equiv.sum_comp Γ.equivFin.symm (fun z => g z.1)]
  exact Finset.sum_coe_sort Γ g

/-- **Index bound of the shared twirl on a connected set**: `ρ ≤ (q^{|U|})^{2(p+p')} E_U ρ`. -/
theorem posSemidef_smul_regionCE_sub_of_listing (P : SubVPath Γ U) (h2 : 2 ≤ U.card)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosSemidef) :
    ((((q ^ U.card : ℕ) : ℝ) ^ (2 * (p + p'))) • regionCE p p' α U ρ - ρ).PosSemidef := by
  have hcard : U.card ≤ n := card_le_of_finset U
  have hn0 : 0 + U.card ≤ n := by omega
  have hreg := regionCE_pathSitesV_eq_blockTwirl (q := q) p p' α P.v (a := 0) (c := U.card) (by omega) hcard
  rw [P.sites] at hreg
  have hreg2 : regionCE (q := q) p p' α U = blockTwirl (vInterval P.v 0 U.card hn0) p p' α := hreg
  have hE := isCondExp_regionCE (q := q) p p' α U
  set D := twirlDim (blockRep (q := q) (vInterval P.v 0 U.card hn0) p p' α) with hD
  have h1 : ((D : ℝ) • regionCE p p' α U ρ - ρ).PosSemidef := by
    rw [hreg2]
    exact posSemidef_smul_groupTwirl_sub (haar (StrongDesign.Reg U.card q)) (blockRep _ p p' α) hρ
  have hDle : (D : ℝ) ≤ (((q ^ U.card : ℕ) : ℝ) ^ (2 * (p + p'))) := by
    have h := twirlDim_blockRep_le (q := q) (vInterval P.v 0 U.card hn0) p p' α
    rw [← hD] at h
    have e : (q ^ (U.card * (p + p'))) ^ 2 = (q ^ U.card) ^ (2 * (p + p')) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    rw [e] at h
    exact_mod_cast h
  have h3 := h1.add ((hE.posSemidef ρ hρ).smul (sub_nonneg.2 hDle))
  convert h3 using 1
  rw [sub_smul]
  abel

/-- **The cost of a connected set, shared twirl.** -/
theorem Drel_regionCE_le_sum_qjs (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hU : ConnOn Γ U) (hΓ : Γ.Nonempty)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    Rqc.Drel ρ (regionCE p p' α U ρ) ≤ locC q γ * k * U.card * ∑ z ∈ Γ, edgeQJS p p' α ρ z := by
  have h2 := connOn_two_le_card hU hΓ
  obtain ⟨P⟩ := subVPath_exists hU h2
  have hm : 0 < Γ.card := Finset.card_pos.2 hΓ
  have hfix : ∀ (i : Fin Γ.card) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      edgeCE p p' α (Γ.equivFin.symm i).1 (regionCE p p' α U X) = regionCE p p' α U X := by
    intro i X
    have hz := (Γ.equivFin.symm i).2
    set z := (Γ.equivFin.symm i).1
    have hw : s((Quot.out z).1, (Quot.out z).2) = z := Quot.out_eq z
    have hne : (Quot.out z).1 ≠ (Quot.out z).2 := by
      intro h
      exact hU.1 z hz (by rw [← hw, Sym2.mk_isDiag_iff]; exact h)
    have hm₁ : (Quot.out z).1 ∈ U := (hU.2.1 _).2 ⟨z, hz, Sym2.out_fst_mem z⟩
    have hm₂ : (Quot.out z).2 ∈ U := (hU.2.1 _).2 ⟨z, hz, Sym2.out_snd_mem z⟩
    unfold edgeCE
    rw [dite_eq_left hne]
    exact gateCE_regionCE p p' α _ hm₁ hm₂ X
  have h := Drel_le_sum_qjs hm (E := fun i => edgeCE (q := q) p p' α (Γ.equivFin.symm i).1)
    (fun i => isCondExp_edgeCE p p' α _) (isCondExp_regionCE (q := q) p p' α U) hfix
    (c := γ ^ 2 / 2) (by positivity)
    (fun X => by
      rw [sum_fin_equivFin Γ fun z => hsF (edgeCE p p' α z) X]
      exact gapE_regionCE p p' α hγ hgap hr hpk hU hΓ X)
    (C := (((q ^ U.card : ℕ) : ℝ) ^ (2 * (p + p')))) (one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ hq)) hρ
    (posSemidef_smul_regionCE_sub_of_listing p p' α P h2 hρ.posSemidef)
  rw [sum_fin_equivFin Γ fun z => Rqc.qjs ρ (edgeCE p p' α z ρ)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun z _ => edgeQJS_nonneg p p' α hρ z))
  exact coef_le_locC hq hγ (by have := sq_nonneg γ; linarith) hr hpk h2 hm

/-- **The cost of a connected set, independent twirl.** -/
theorem Drel_latIndepCE_le_sum_qjs (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (hpk : p + p' ≤ k) (hU : ConnOn Γ U) (hΓ : Γ.Nonempty)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    Rqc.Drel ρ (latIndepCE p p' α U ρ) ≤ locC q γ * k * U.card * ∑ z ∈ Γ, edgeQJSF p p' α ρ z := by
  have h2 := connOn_two_le_card hU hΓ
  have hm : 0 < Γ.card := Finset.card_pos.2 hΓ
  have hsub : ∀ z ∈ Γ, z.toFinset ⊆ U := fun z hz x hx => (hU.2.1 x).2 ⟨z, hz, Sym2.mem_toFinset.1 hx⟩
  have h := Drel_le_sum_qjs hm (E := fun i => latIndepCE (q := q) p p' α (Γ.equivFin.symm i).1.toFinset)
    (fun i => isCondExp_latIndepCE p p' α _) (isCondExp_latIndepCE (q := q) p p' α U)
    (fun i X => latIndepCE_latIndepCE_of_subset p p' α hq (hsub _ (Γ.equivFin.symm i).2) _)
    (c := γ ^ 2 / 4) (by positivity)
    (fun X => by
      rw [sum_fin_equivFin Γ fun z => hsF (latIndepCE p p' α z.toFinset) X]
      exact gapF_latIndepCE p p' α hγ hgap hp hp' hpk hU hΓ X)
    (C := (((q ^ U.card : ℕ) : ℝ) ^ (2 * (p + p')))) (one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ hq)) hρ
    (posSemidef_smul_latIndepCE_sub U hρ.posSemidef)
  rw [sum_fin_equivFin Γ fun z => Rqc.qjs ρ (latIndepCE p p' α z.toFinset ρ)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun z _ => edgeQJSF_nonneg p p' α hρ z))
  exact coef_le_locC hq hγ le_rfl (by omega) hpk h2 hm

end Cost

end StrongKDesign

end
