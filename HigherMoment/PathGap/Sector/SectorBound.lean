import PathGap.Sector.Assembly
import PathGap.Sector.OpRep
import PathGap.Sector.LargeQ
import PathGap.Sector.QThree
import PathGap.Contraction
import PathGap.Spectral

/-!
# The Casimir sector bound

Let `M` be a normalised eigenvector of `E₀ E₁ E₀` with eigenvalue `x > 0` and of the Casimir operator with eigenvalue
`L`, where `E₀, E₁` are the edge twirls on three sites. Then `M` is fixed by the unitaries on the sites `0, 1` and by
those on the site `2`, and `E₁ M / √x` is a unit vector fixed by the unitaries on the sites `1, 2` and by those on the
site `0`. The two vectors have overlap `√x`, and they satisfy the relations `SectorGram`.

* `exists_sectorGram`: this statement;
* `casimirSectorBound_of_four_le`: `CasimirSectorBound q t (8 q³ − 24)` for `q ≥ 4`;
* `casimirSectorBound_three`: `CasimirSectorBound 3 t 264`.
-/

open Matrix Kronecker Rqc

noncomputable section

namespace PathGap

variable {q t : ℕ}

/-- The basis of three sites as triples, with the site `2` first. -/
def sitesDown (q : ℕ) : Fin q × Fin q × Fin q ≃ Reg 3 q where
  toFun p := ![p.2.2, p.2.1, p.1]
  invFun x := (x 2, x 1, x 0)
  left_inv _ := rfl
  right_inv x := by ext k; fin_cases k <;> rfl

/-- The basis of three sites as triples, with the site `0` first. -/
def sitesUp (q : ℕ) : Fin q × Fin q × Fin q ≃ Reg 3 q where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := by ext k; fin_cases k <;> rfl

theorem mirror_sitesDown :
    ((opRep t (Reg 3 q)).reindex (sitesDown q)).mirror = (opRep t (Reg 3 q)).reindex (sitesUp q) :=
  rfl

/-! ## Gates in these coordinates -/

theorem gateAt_zero_apply (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg 3 q) :
    gateAt (n := 3) 0 u x y = if x 2 = y 2 then u (x 0, x 1) (y 0, y 1) else 0 := by
  have h : (∀ k, k ≠ siteL (n := 3) 0 → k ≠ siteR (n := 3) 0 → x k = y k) ↔ x 2 = y 2 :=
    ⟨fun h => h 2 (by decide) (by decide), fun h k h0 h1 => by
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact h⟩
  exact if_congr h rfl rfl

theorem gateAt_one_apply (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg 3 q) :
    gateAt (n := 3) 1 u x y = if x 0 = y 0 then u (x 1, x 2) (y 1, y 2) else 0 := by
  have h : (∀ k, k ≠ siteL (n := 3) 1 → k ≠ siteR (n := 3) 1 → x k = y k) ↔ x 0 = y 0 :=
    ⟨fun h => h 0 (by decide) (by decide), fun h k h0 h1 => by
      fin_cases k
      · exact h
      · exact absurd rfl h0
      · exact absurd rfl h1⟩
  exact if_congr h rfl rfl

theorem gateAt_zero_eq (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    gateAt (n := 3) 0 u = embRight (sitesDown q) (u.submatrix Prod.swap Prod.swap) := by
  ext x y
  rw [gateAt_zero_apply]
  change _ = (1 : Matrix (Fin q) (Fin q) ℂ) (x 2) (y 2) * u (x 0, x 1) (y 0, y 1)
  rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]

theorem gateAt_one_eq (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    gateAt (n := 3) 1 u = embRight (sitesUp q) u := by
  ext x y
  rw [gateAt_one_apply]
  change _ = (1 : Matrix (Fin q) (Fin q) ℂ) (x 0) (y 0) * u (x 1, x 2) (y 1, y 2)
  rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]

theorem embLeft_sitesDown (b : Matrix (Fin q) (Fin q) ℂ) :
    embLeft (sitesDown q) b = gateAt (n := 3) 1 ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ b) := by
  ext x y
  rw [gateAt_one_apply]
  change b (x 2) (y 2) * (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x 1, x 0) (y 1, y 0) =
    if x 0 = y 0 then (1 : Matrix (Fin q) (Fin q) ℂ) (x 1) (y 1) * b (x 2) (y 2) else 0
  by_cases h0 : x 0 = y 0 <;> by_cases h1 : x 1 = y 1 <;> simp [Matrix.one_apply, h0, h1]

theorem embLeft_sitesUp (b : Matrix (Fin q) (Fin q) ℂ) :
    embLeft (sitesUp q) b = gateAt (n := 3) 0 (b ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  ext x y
  rw [gateAt_zero_apply]
  change b (x 0) (y 0) * (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x 1, x 2) (y 1, y 2) =
    if x 2 = y 2 then b (x 0) (y 0) * (1 : Matrix (Fin q) (Fin q) ℂ) (x 1) (y 1) else 0
  by_cases h1 : x 1 = y 1 <;> by_cases h2 : x 2 = y 2 <;> simp [Matrix.one_apply, h1, h2]

/-! ## Operators that commute with gates -/

/-- `E_i X` commutes with the gates on the edge `i`. -/
theorem edgeTwirl_comm_gate (i : Fin (3 - 1)) (X : Op 3 q t) (u : UG (Fin q × Fin q)) :
    tpowι t (gateAt i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * edgeTwirl q t (n := 3) i X =
      edgeTwirl q t (n := 3) i X * tpowι t (gateAt i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) :=
  inRepCommutant_groupTwirl (haarι (Fin q × Fin q)) ((tpowRepι t (Reg 3 q)).comp (gateRep i)) X u

/-- If `A` commutes with `X` and with the gates on the edge `i`, then it commutes with `E_i X`. -/
theorem comm_edgeTwirl (i : Fin (3 - 1)) {A X : Op 3 q t}
    (hA : ∀ u : UG (Fin q × Fin q), tpowι t (gateAt i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * A =
      A * tpowι t (gateAt i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))
    (hX : A * X = X * A) : A * edgeTwirl q t (n := 3) i X = edgeTwirl q t (n := 3) i X * A := by
  have hA' : InRepCommutant ((tpowRepι t (Reg 3 q)).comp (gateRep i)) A := hA
  have h1 := groupTwirl_mul_left (haarι (Fin q × Fin q)) hA' X
  have h2 := groupTwirl_mul_right (haarι (Fin q × Fin q)) hA' X
  exact h1.symm.trans ((congrArg _ hX).trans h2)

theorem swap_mem_unitaryGroup {u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ} (hu : u ∈ UG (Fin q × Fin q)) :
    u.submatrix Prod.swap Prod.swap ∈ UG (Fin q × Fin q) :=
  reindex_mem_unitary (Equiv.prodComm (Fin q) (Fin q)) hu

theorem one_kronecker_mem {b : Matrix (Fin q) (Fin q) ℂ} (hb : b ∈ Matrix.unitaryGroup (Fin q) ℂ) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ b ∈ UG (Fin q × Fin q) :=
  Matrix.kronecker_mem_unitary (one_mem _) hb

theorem kronecker_one_mem {b : Matrix (Fin q) (Fin q) ℂ} (hb : b ∈ Matrix.unitaryGroup (Fin q) ℂ) :
    b ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) ∈ UG (Fin q × Fin q) :=
  Matrix.kronecker_mem_unitary hb (one_mem _)

/-! ## The two vectors -/

/-- Hypotheses: `q ≥ 2`; `X ≠ 0` is an eigenvector of the Casimir operator with eigenvalue `L` (`hL`) and of `E₀ E₁ E₀`
with eigenvalue `x > 0` (`hx`). -/
theorem exists_sectorGram (hq : 2 ≤ q) {L x : ℝ} {X : Op 3 q t} (hX : X ≠ 0) (hL : casimir X = (L : ℂ) • X)
    (hx : edgeTwirl q t (n := 3) 0 (edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X)) = (x : ℂ) • X)
    (hx0 : 0 < x) :
    ∃ (y v My Cy Mv Cv : EuclideanSpace ℂ ((Fin t → Reg 3 q) × (Fin t → Reg 3 q))) (tS tA tS' tA' : ℝ),
      SectorGram q L (Real.sqrt x) y v My Cy Mv Cv tS tA tS' tA' := by
  -- the normalised eigenvector `M`
  have hr : ‖vecE X‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hX (vecE.map_eq_zero_iff.1 h)
  obtain ⟨M, hMdef⟩ : ∃ M : Op 3 q t, M = ((‖vecE X‖⁻¹ : ℝ) : ℂ) • X := ⟨_, rfl⟩
  have hMn : ‖vecE M‖ = 1 := by
    rw [hMdef, map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hr]
  have hML : Rqc.Weingarten.casimir M = (L : ℂ) • M := by
    have h : Rqc.Weingarten.casimirL X = (L : ℂ) • X := hL
    change Rqc.Weingarten.casimirL M = _
    rw [hMdef, map_smul, h, smul_comm]
  have hMx : edgeTwirl q t (n := 3) 0 (edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 M)) = (x : ℂ) • M := by
    simp only [← edgeTwirlL_apply] at hx ⊢
    rw [hMdef, map_smul, map_smul, map_smul, hx, smul_comm]
  have hM0 := edgeTwirl_eq_of_eigenvector hx0.ne' hMx
  have hMx' : edgeTwirl q t (n := 3) 0 (edgeTwirl q t (n := 3) 1 M) = (x : ℂ) • M := by rw [hM0] at hMx; exact hMx
  have hMM : (Mᴴ * M).trace = 1 := by
    rw [← inner_vecE, inner_self_eq_norm_sq_to_K, hMn]; simp
  -- `M` commutes with the gates on the sites `0, 1` and on the site `2`
  have gM : ∀ u : UG (Fin q × Fin q), tpowι t (gateAt (n := 3) 0 (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * M =
      M * tpowι t (gateAt (n := 3) 0 (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) := fun u => by
    have h := edgeTwirl_comm_gate 0 M u
    rwa [hM0] at h
  have sM : ∀ b : UGι (Fin q), tpowι t (embLeft (sitesDown q) (b : Matrix (Fin q) (Fin q) ℂ)) * M =
      M * tpowι t (embLeft (sitesDown q) (b : Matrix (Fin q) (Fin q) ℂ)) := fun b => by
    have h1 := edgeTwirl_comm_gate 1 M ⟨_, one_kronecker_mem b.2⟩
    rw [← embLeft_sitesDown] at h1
    have h2 := comm_edgeTwirl 0 (fun u => by
      rw [gateAt_zero_eq, ← tpowι_mul, ← tpowι_mul, embLeft_mul_embRight]) h1
    rw [hMx', Matrix.mul_smul, Matrix.smul_mul] at h2
    exact smul_right_injective _ (Complex.ofReal_ne_zero.2 hx0.ne') h2
  -- the vector `N = E₁ M / √x`
  have hz : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hzz : (Real.sqrt x : ℂ) * Real.sqrt x = x := by exact_mod_cast Real.mul_self_sqrt hx0.le
  have hz0 : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
  have t1 : ((edgeTwirl q t (n := 3) 1 M)ᴴ * M).trace = x := by
    have a := (isHSProjection_edgeTwirlL q t (n := 3) 1).trace_symm M M
    have b := (isHSProjection_edgeTwirlL q t (n := 3) 0).trace_symm M (edgeTwirl q t (n := 3) 1 M)
    simp only [edgeTwirlL_apply] at a b
    rw [a]
    rw [hM0, hMx', Matrix.mul_smul, Matrix.trace_smul, hMM, smul_eq_mul, mul_one] at b
    exact b
  have t2 : ((edgeTwirl q t (n := 3) 1 M)ᴴ * edgeTwirl q t (n := 3) 1 M).trace = x := by
    have a := (isHSProjection_edgeTwirlL q t (n := 3) 1).trace_symm (edgeTwirl q t (n := 3) 1 M) M
    have b := (isHSProjection_edgeTwirlL q t (n := 3) 1).idem M
    simp only [edgeTwirlL_apply] at a b
    rw [← a, b, t1]
  obtain ⟨N, hNdef⟩ : ∃ N : Op 3 q t, N = ((Real.sqrt x : ℂ)⁻¹) • edgeTwirl q t (n := 3) 1 M := ⟨_, rfl⟩
  have hcz : star ((Real.sqrt x : ℂ)⁻¹) = (Real.sqrt x : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
  have hNM : inner ℂ (vecE N) (vecE M) = (Real.sqrt x : ℂ) := by
    rw [inner_vecE, hNdef, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, t1, hcz, smul_eq_mul, ← hzz]
    field_simp
  have hNn : ‖vecE N‖ = 1 := by
    have h : inner ℂ (vecE N) (vecE N) = (1 : ℂ) := by
      rw [inner_vecE, hNdef, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, t2, hcz, smul_eq_mul, smul_eq_mul, ← hzz]
      field_simp
    rw [inner_self_eq_norm_sq_to_K] at h
    have h' : ‖vecE N‖ ^ 2 = 1 := Complex.ofReal_injective (by rw [Complex.ofReal_pow, Complex.ofReal_one]; exact h)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
  have hNL : Rqc.Weingarten.casimir N = (L : ℂ) • N := by
    have h : Rqc.Weingarten.casimir (edgeTwirl q t (n := 3) 1 M) = (L : ℂ) • edgeTwirl q t (n := 3) 1 M := by
      have h1 := casimir_edgeTwirl (n := 3) (1 : Fin (3 - 1)) M
      rw [casimir_eq_casimir, casimir_eq_casimir, hML] at h1
      exact h1.trans ((edgeTwirlL q t (n := 3) 1).map_smul _ M)
    change Rqc.Weingarten.casimirL N = _
    rw [hNdef, map_smul]
    change _ • Rqc.Weingarten.casimir _ = _
    rw [h, smul_comm]
  have scale : ∀ A : Op 3 q t, A * edgeTwirl q t (n := 3) 1 M = edgeTwirl q t (n := 3) 1 M * A → A * N = N * A :=
    fun A h => by rw [hNdef, Matrix.mul_smul, Matrix.smul_mul, h]
  have hv := isFixedEigenvector_opRep (sitesDown q) hMn hML sM fun u => by
    have h := gM ⟨_, swap_mem_unitaryGroup u.2⟩
    rw [gateAt_zero_eq] at h
    exact h
  have hy := isFixedEigenvector_opRep (sitesUp q) hNn hNL
    (fun b => scale _ (comm_edgeTwirl 1 (fun u => by
      rw [gateAt_one_eq, ← tpowι_mul, ← tpowι_mul, embLeft_mul_embRight])
      (by rw [embLeft_sitesUp]; exact gM ⟨_, kronecker_one_mem b.2⟩)))
    (fun u => scale _ (by rw [← gateAt_one_eq]; exact edgeTwirl_comm_gate 1 M u))
  rw [← mirror_sitesDown] at hy
  exact ⟨_, _, _, _, _, _, _, _, _, _, sectorGram_of_fixed hq (Fintype.card_fin q) (Fintype.card_fin q)
    (Fintype.card_fin q) hv hy hz.le hNM⟩

/-- A bound `√x ≤ overlap q` from the Gram relations gives the Casimir sector bound. -/
theorem casimirSectorBound_of_gram (hq : 2 ≤ q) {L₀ : ℝ}
    (h : ∀ (L z : ℝ), L₀ ≤ L →
      ∀ (y v My Cy Mv Cv : EuclideanSpace ℂ ((Fin t → Reg 3 q) × (Fin t → Reg 3 q))) (tS tA tS' tA' : ℝ),
        SectorGram q L z y v My Cy Mv Cv tS tA tS' tA' → z ≤ overlap q) : CasimirSectorBound q t L₀ := by
  intro L x X hL hX hcas hx _
  rcases le_or_gt x 0 with hx0 | hx0
  · exact hx0.trans (sq_nonneg _)
  · obtain ⟨y, v, My, Cy, Mv, Cv, tS, tA, tS', tA', hG⟩ := exists_sectorGram hq hX hcas hx hx0
    exact (Real.sqrt_le_left (hG.nonneg.trans (h L _ hL _ _ _ _ _ _ _ _ _ _ hG))).1 (h L _ hL _ _ _ _ _ _ _ _ _ _ hG)

/-- **The Casimir sector bound for `q ≥ 4`**, on the eigenvalues `L ≥ 8 q³ − 24`. -/
theorem casimirSectorBound_of_four_le (hq : 4 ≤ q) (t : ℕ) : CasimirSectorBound q t (8 * (q : ℝ) ^ 3 - 24) :=
  casimirSectorBound_of_gram (by omega) fun _ _ hL _ _ _ _ _ _ _ _ _ _ hG => hG.le_overlap_of_four_le hq hL

/-- **The Casimir sector bound for `q = 3`**, on the eigenvalues `L ≥ 264`. -/
theorem casimirSectorBound_three (t : ℕ) : CasimirSectorBound 3 t 264 :=
  casimirSectorBound_of_gram (by norm_num) fun _ _ hL _ _ _ _ _ _ _ _ _ _ hG => by
    have h := SectorGram.lt_of_three hL (by exact_mod_cast hG)
    rw [overlap]
    norm_num
    linarith

end PathGap

end
