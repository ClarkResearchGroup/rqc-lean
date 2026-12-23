import StrongKDesign.Chosen.GlueBlocks
import StrongKDesign.Tools.BellDefect.Detect
import StrongKDesign.SweepSharp.ColourLemma

/-!
# Mixed moments of overlapping block twirls

Sector `(p, p') = (r+1, r'+1)`. Let the blocks `A_0, …, A_M` be as in `BlockChain A ℓ`, applied in the order of their
indices, `2 k² ≤ q^ℓ`, `p + p' ≤ k`, and let `ρ` be a state whose opposite pairs have marginals within `z` of the
two-copy Haar marginal (`PairMarg`, as given by `pairMarg_of_seed`). Then (`effClose_mixed_blocks`) every effect has
probabilities in `E_{A_M} ⋯ E_{A_0} ρ` and in the global Haar average `E ρ` which differ by at most

  `(M + 2) · 2 p p' (z + 3 q^{-2ℓ}) + exp(2 (M+1) (p² + p'²) / q^ℓ) - 1`.

Harmonicity of `ρ` is not used beyond `PairMarg`. Steps: the shared twirl `E_A` of a block is close to the
independent twirl `F_A` on states with small pair marginals (`effClose_regionCE_latIndepCE`); `E_A` preserves
`PairMarg` (`pairMarg_regionCE`), so the `E_{A_j}` can be replaced by the `F_{A_j}` one at a time
(`effClose_seqComp`); the `F_{A_j}` factor into a forward and a conjugate family, to which the gluing lemma
`regionCE_blocks_cpLe` applies (`latIndepCE_blocks_le`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.Chosen

open StrongDesign StrongKDesign.SweepColour
open Rqc hiding Reg UG embedGate

/-! ## Closeness in effects -/

section Eff

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem effClose_trans {ρ σ τ : Matrix J J ℂ} {a b : ℝ} (h : EffClose ρ σ a) (h' : EffClose σ τ b) :
    EffClose ρ τ (a + b) := fun M hM hM1 =>
  (abs_sub_le _ (M * σ).trace.re _).trans (add_le_add (h M hM hM1) (h' M hM hM1))

theorem effClose_refl (ρ : Matrix J J ℂ) : EffClose ρ ρ 0 := fun M _ _ => by simp

theorem effClose_symm {ρ σ : Matrix J J ℂ} {a : ℝ} (h : EffClose ρ σ a) : EffClose σ ρ a := fun M hM hM1 => by
  rw [abs_sub_comm]; exact h M hM hM1

theorem effClose_mono {ρ σ : Matrix J J ℂ} {a b : ℝ} (h : EffClose ρ σ a) (hab : a ≤ b) : EffClose ρ σ b :=
  fun M hM hM1 => (h M hM hM1).trans hab

/-- A conditional expectation does not increase the distance. -/
theorem effClose_condExp {F : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ} (hF : IsCondExp F) {ρ σ : Matrix J J ℂ} {a : ℝ}
    (h : EffClose ρ σ a) : EffClose (F ρ) (F σ) a := by
  intro M hM hM1
  have h1 : (1 - F M).PosSemidef := by
    have := hF.posSemidef _ hM1
    rwa [map_sub, hF.map_one] at this
  have := h (F M) (hF.posSemidef _ hM) h1
  rw [hF.trace_mul M ρ, hF.trace_mul M σ] at this
  exact this

theorem condExp_mem_stateSet {F : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ} (hF : IsCondExp F) {ρ : Matrix J J ℂ}
    (hρ : ρ ∈ stateSet J) : F ρ ∈ stateSet J :=
  ⟨hF.posSemidef _ hρ.1, by rw [hF.trace]; exact hρ.2⟩

theorem seqComp_mem_stateSet {m : ℕ} {E : Fin m → (Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)} (hE : ∀ j, IsCondExp (E j))
    {ρ : Matrix J J ℂ} (hρ : ρ ∈ stateSet J) : seqComp E ρ ∈ stateSet J := by
  induction m with
  | zero => exact hρ
  | succ m ih =>
    rw [seqComp_succ, LinearMap.comp_apply]
    exact condExp_mem_stateSet (hE _) (ih fun _ => hE _)

/-- **Replacing a composition of channels one at a time.** If on every state with the property `P` (preserved by the
`E j`) the channels `E j`, `F j` differ by at most `β j`, then so do the compositions. -/
theorem effClose_seqComp {m : ℕ} {E F : Fin m → (Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)} (hE : ∀ j, IsCondExp (E j))
    (hF : ∀ j, IsCondExp (F j)) (P : Matrix J J ℂ → Prop) (hP : ∀ j ξ, ξ ∈ stateSet J → P ξ → P (E j ξ))
    {β : Fin m → ℝ} (h : ∀ j ξ, ξ ∈ stateSet J → P ξ → EffClose (E j ξ) (F j ξ) (β j))
    {ρ : Matrix J J ℂ} (hρ : ρ ∈ stateSet J) (hPρ : P ρ) :
    EffClose (seqComp E ρ) (seqComp F ρ) (∑ j, β j) ∧ seqComp E ρ ∈ stateSet J ∧ P (seqComp E ρ) := by
  induction m with
  | zero => exact ⟨by simpa using effClose_refl ρ, hρ, hPρ⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih (E := fun i => E i.castSucc) (F := fun i => F i.castSucc) (fun _ => hE _)
      (fun _ => hF _) (fun _ => hP _) (β := fun i => β i.castSucc) (fun _ => h _)
    refine ⟨?_, ?_, ?_⟩
    · rw [seqComp_succ, seqComp_succ, Fin.sum_univ_castSucc, add_comm]
      exact effClose_trans (h _ _ h2 h3) (effClose_condExp (hF _) h1)
    · exact condExp_mem_stateSet (hE _) h2
    · exact hP _ _ h2 h3

/-- `tr(M X)` lies between `0` and `tr X` for an effect `M` and `X ⪰ 0`. -/
theorem re_trace_effect_mul {M X : Matrix J J ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hX : X.PosSemidef) : 0 ≤ (M * X).trace.re ∧ (M * X).trace.re ≤ X.trace.re := by
  refine ⟨Rqc.re_trace_mul_nonneg hM hX, ?_⟩
  have h := Rqc.re_trace_mul_nonneg hM1 hX
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h
  linarith

/-- A multiplicative upper bound between states bounds the distance. -/
theorem effClose_of_le {Z Y : Matrix J J ℂ} {c : ℝ} (hZ : Z.trace.re = 1) (hY : Y.trace.re = 1)
    (hYp : Y.PosSemidef) (h : ((c : ℂ) • Y - Z).PosSemidef) : EffClose Z Y (c - 1) := by
  have key : ∀ M : Matrix J J ℂ, M.PosSemidef → (1 - M).PosSemidef →
      (M * Z).trace.re - (M * Y).trace.re ≤ c - 1 := by
    intro M hM hM1
    have h2 := (re_trace_effect_mul hM hM1 (X := (c : ℂ) • Y - Z) h).1
    have hc : 1 ≤ c := by
      have := (Complex.nonneg_iff.1 h.trace_nonneg).1
      rw [trace_sub, trace_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hY, hZ] at this
      linarith
    have hMY : (M * Y).trace.re ≤ 1 := hY ▸ (re_trace_effect_mul hM hM1 hYp).2
    rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, smul_eq_mul,
      Complex.re_ofReal_mul] at h2
    have := mul_le_mul_of_nonneg_left hMY (by linarith : 0 ≤ c - 1)
    linarith
  intro M hM hM1
  rw [abs_le]
  refine ⟨?_, key M hM hM1⟩
  have h' := key (1 - M) hM1 (by rwa [sub_sub_cancel])
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, trace_sub, trace_sub, Complex.sub_re,
    Complex.sub_re, hY, hZ] at h'
  linarith

end Eff

/-! ## The pair marginals are preserved by region twirls -/

section Marg

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- `(g ⊗ ḡ)` fixes the maximally entangled operator. -/
theorem kron_conj_eprOp {g : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
    (hg : g ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) :
    (g ⊗ₖ g.map star) * eprOp (StrongDesign.Reg n q) * (g ⊗ₖ g.map star)ᴴ = eprOp (StrongDesign.Reg n q) := by
  set v : StrongDesign.Reg n q × StrongDesign.Reg n q → ℂ := fun x => if x.1 = x.2 then 1 else 0 with hv
  have hepr : eprOp (StrongDesign.Reg n q) = vecMulVec v (star v) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [eprOp_apply, vecMulVec_apply, hv, Pi.star_apply]
    by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]
  have hfix : (g ⊗ₖ g.map star) *ᵥ v = v := by
    funext ⟨a, b⟩
    have h := congrFun (congrFun (mul_conjTranspose_self_of_mem_unitaryGroup hg) a) b
    simp only [Matrix.mul_apply, conjTranspose_apply] at h
    simp only [mulVec, dotProduct, hv, kroneckerMap_apply, map_apply, mul_ite, mul_one, mul_zero,
      Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h, Matrix.one_apply]
  rw [hepr, mul_vecMulVec, vecMulVec_mul, hfix]
  congr 1
  rw [← star_mulVec, hfix]

/-- **A region twirl preserves the pair marginals.** -/
theorem pairMarg_regionCE (A : Finset (Fin n)) {ρ : LatM} {z : ℝ} (h : PairMarg ρ z) :
    PairMarg (regionCE (r + 1) (r' + 1) α A ρ) z := by
  intro i j M hM hM1
  set π := (parRepA (n := n) (q := q) (r + 1) (r' + 1) α).comp (regionRep A) with hπ
  have hc : Continuous fun u => (π u : LatM) * ρ * (π u : LatM)ᴴ := by
    have : Continuous fun u => (π u : LatM) := continuous_subtype_val.comp π.continuous
    exact (this.matrix_mul continuous_const).matrix_mul this.matrix_conjTranspose
  have hE : regionCE (r + 1) (r' + 1) α A ρ =
      mint (haar (↥A → Fin q)) (fun u => (π u : LatM) * ρ * (π u : LatM)ᴴ) := rfl
  set L := pairLift (q := q) α i j M with hL
  have hcL : Continuous fun u => (L * ((π u : LatM) * ρ * (π u : LatM)ᴴ)).trace :=
    (continuous_const.matrix_mul hc).matrix_trace
  rw [hE, mint_mul_left L hc, trace_mint (continuous_const.matrix_mul hc)]
  have hint : Integrable (fun u => (L * ((π u : LatM) * ρ * (π u : LatM)ᴴ)).trace) (haar (↥A → Fin q)) :=
    hcL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ u, (L * ((π u : LatM) * ρ * (π u : LatM)ᴴ)).trace ∂haar (↥A → Fin q)).re =
      ∫ u, (L * ((π u : LatM) * ρ * (π u : LatM)ᴴ)).trace.re ∂haar (↥A → Fin q) := (integral_re hint).symm
  rw [hre]
  have hbound : ∀ u, (L * ((π u : LatM) * ρ * (π u : LatM)ᴴ)).trace.re ≤ (M * tauPair n q).trace.re + z := by
    intro u
    set g := embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) with hg
    have hgu : g ∈ unitaryGroup (StrongDesign.Reg n q) ℂ := embedRegion_mem_unitary A u.2
    set G := g ⊗ₖ g.map star with hG
    have hGu : G ∈ unitaryGroup (StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ :=
      kronecker_mem_unitary hgu (Matrix.map_star_mem_unitaryGroup_iff.mpr hgu)
    set R := parRep r r' g ⊗ₖ (1 : Matrix α α ℂ) with hR
    have hRu : Rᴴ * R = 1 := mem_unitaryGroup_iff_conjTranspose_mul.1 (parRep_kron_one_mem r r' α hgu)
    set ps := pairSplit (n := n) (q := q) (r := r) (r' := r') α i j with hps
    have hW : (π u : LatM) = (G ⊗ₖ R).submatrix ps ps := by
      have h1 := parRep_kron_one_submatrix_pairSplit (r := r) (r' := r') α g i j
      have h2 := congrArg (fun Z => Z.submatrix ps ps) h1
      simp only [submatrix_submatrix, ← hps, Equiv.symm_comp_self, submatrix_id_id] at h2
      exact h2
    have hM' : (Gᴴ * M * G).PosSemidef := hM.conjTranspose_mul_mul_same G
    have hM'1 : (1 - Gᴴ * M * G).PosSemidef := by
      have h1 := hM1.conjTranspose_mul_mul_same G
      rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mem_unitaryGroup_iff_conjTranspose_mul.1 hGu] at h1
    have hpull : (π u : LatM)ᴴ * L * (π u : LatM) = pairLift (q := q) α i j (Gᴴ * M * G) := by
      rw [hW, hL, pairLift, pairLift, ← hps, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
        conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hRu]
    have hcyc : (L * ((π u : LatM) * ρ * (π u : LatM)ᴴ)).trace =
        (((π u : LatM)ᴴ * L * (π u : LatM)) * ρ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have htau : (Gᴴ * M * G * tauPair n q).trace = (M * tauPair n q).trace := by
      have hinv : G * tauPair n q * Gᴴ = tauPair n q := by
        have h1 : G * Gᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hGu
        rw [tauPair, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1,
          Matrix.mul_smul, Matrix.smul_mul, hG, kron_conj_eprOp hgu]
      conv_rhs => rw [← hinv]
      rw [Matrix.mul_assoc (Gᴴ * M), Matrix.mul_assoc Gᴴ, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc, hpull, ← htau]
    exact h i j _ hM' hM'1
  refine (integral_mono (hint.re) (integrable_const _) hbound).trans ?_
  rw [integral_const, probReal_univ, one_smul]

end Marg

/-! ## Shared against independent twirl on one block -/

section Block

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The shared twirl fixes the range of the independent twirl, so `F_A E_A = F_A`. -/
theorem latIndepCE_regionCE (A : Finset (Fin n)) (X : LatM) :
    latIndepCE (r + 1) (r' + 1) α A (regionCE (r + 1) (r' + 1) α A X) = latIndepCE (r + 1) (r' + 1) α A X := by
  refine (isCondExp_regionCE (r + 1) (r' + 1) α A).comp_eq_of_comp_eq
    (isCondExp_latIndepCE (r + 1) (r' + 1) α A) (fun Y => ?_) X
  refine groupTwirl_of_inRepCommutant _ fun u => ?_
  set F := latIndepCE (q := q) (r + 1) (r' + 1) α A Y with hF
  have h1 : latFwdCE (r + 1) (r' + 1) α A F = F := by
    rw [hF, latIndepCE, LinearMap.comp_apply, latFwdCE_latConjCE_comm,
      (isCondExp_latFwdCE (r + 1) (r' + 1) α A).idem]
  have h2 : latConjCE (r + 1) (r' + 1) α A F = F := by
    rw [hF, latIndepCE, LinearMap.comp_apply, (isCondExp_latConjCE (r + 1) (r' + 1) α A).idem]
  have c1 : (latFwdRep (r + 1) (r' + 1) α A u : LatM) * F = F * (latFwdRep (r + 1) (r' + 1) α A u : LatM) := by
    rw [← h1, latFwdCE_eq_groupTwirl]
    exact inRepCommutant_groupTwirl _ _ _ u
  have c2 : (latConjRep (r + 1) (r' + 1) α A u : LatM) * F =
      F * (latConjRep (r + 1) (r' + 1) α A u : LatM) := by
    rw [← h2, latConjCE_eq_groupTwirl]
    exact inRepCommutant_groupTwirl _ _ _ u
  have hsplit : ((parRepA (n := n) (q := q) (r + 1) (r' + 1) α).comp (regionRep A) u : LatM) =
      (latFwdRep (r + 1) (r' + 1) α A u : LatM) * (latConjRep (r + 1) (r' + 1) α A u : LatM) := by
    rw [coe_latFwdRep, coe_latConjRep, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
    rfl
  rw [hsplit, Matrix.mul_assoc, c2, ← Matrix.mul_assoc, c1, Matrix.mul_assoc]

/-- The bound for a positive definite `E_A`-fixed state, in terms of its local pair weight. -/
theorem effClose_latIndepCE_posDef [Nonempty α] (hq : 1 ≤ q) {A : Finset (Fin n)}
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1)
    (hE : regionCE (r + 1) (r' + 1) α A σ = σ) :
    EffClose σ (latIndepCE (r + 1) (r' + 1) α A σ)
      (2 * (∑ i, ∑ j, latPair (q := q) α A i j * σ).trace.re +
        3 * ((((r : ℝ) + 1) * ((r' : ℝ) + 1)) * bellU q A)) := by
  intro M hM hM1
  obtain ⟨B, hB, hFB, hQB⟩ := exists_detect_xi (α := α) hq hd hσ hE
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  set F := latIndepCE (q := q) (r + 1) (r' + 1) α A with hFdef
  set Q : LatM := latQ (r + 1) (r' + 1) α A with hQdef
  set P : LatM := localPairProj A (r + 1) (r' + 1) α with hPdef
  have hPQ : P = 1 - Q := localPairProj_eq_one_sub α A
  have hQh : Qᴴ = Q := conjTranspose_latQ (r + 1) (r' + 1) α A
  have hPh : Pᴴ = P := conjTranspose_localPairProj A (r + 1) (r' + 1) α
  have hPP : P * P = P := localPairProj_mul_self A (r + 1) (r' + 1) α
  have hPpsd : P.PosSemidef := posSemidef_of_proj hPh hPP
  have hQσ : Commute Q σ := commute_latQ_of_regionCE hq hE
  have hQBc : Commute Q B := commute_latQ_of_latIndepCE hFB
  have hPσ : Commute P σ := commute_localPairProj_of_regionCE hq hE
  have hPB : Commute P B := commute_localPairProj_of_latIndepCE hFB
  set c : ℝ := 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ A.card) ^ 2 with hc
  set T : LatM := F P with hT
  have hTle : ((c : ℂ) • (1 : LatM) - T).PosSemidef := latIndepCE_localPairProj_le' (α := α) hq hd
  have hTpsd : T.PosSemidef := hF.posSemidef _ hPpsd
  have hFQ : F Q = 1 - T := by
    have : Q = 1 - P := by rw [hPQ, sub_sub_cancel]
    rw [this, map_sub, hF.map_one]
  have hFQB : F (Q * B) = (1 - T) * B := by
    have h := hF.mul_right Q B
    rw [hFB, hFQ] at h
    exact h
  have hTB : Commute T B := by
    have h := hF.mul_left B Q
    rw [hFB, hFQ, ← hQBc.eq, hFQB] at h
    have h' : T * B = B * T := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one] at h
      exact sub_right_injective h
    exact h'
  have hsplitσ : σ = Q * σ + P * σ := by rw [hPQ, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have hFσ : F σ = (1 - T) * B + F (P * σ) := by
    conv_lhs => rw [hsplitσ]
    rw [map_add, ← hQB, hFQB]
  have hσB : σ = B - P * B + P * σ := by
    conv_lhs => rw [hsplitσ, ← hQB]
    rw [hPQ, Matrix.sub_mul 1 Q B, Matrix.one_mul, sub_sub_cancel]
  have hTBpsd : (T * B).PosSemidef := posSemidef_mul_of_commute hTpsd hB.posSemidef hTB
  have hPBpsd : (P * B).PosSemidef := posSemidef_mul_of_commute hPpsd hB.posSemidef hPB
  have hPσpsd : (P * σ).PosSemidef := posSemidef_mul_of_commute hPpsd hσ.posSemidef hPσ
  have hFPσpsd := hF.posSemidef _ hPσpsd
  have htrPB : (P * B).trace = (T * B).trace := by
    have h := hF.mul_right P B
    rw [hFB] at h
    rw [← hF.trace (P * B), h]
  have hdiff : σ - F σ = T * B - P * B + (P * σ - F (P * σ)) := by
    rw [hFσ]
    conv_lhs => arg 1; rw [hσB]
    rw [Matrix.sub_mul 1 T B, Matrix.one_mul]
    abel
  have e1 := re_trace_effect_mul hM hM1 hTBpsd
  have e2 := re_trace_effect_mul hM hM1 hPBpsd
  have e3 := re_trace_effect_mul hM hM1 hPσpsd
  have e4 := re_trace_effect_mul hM hM1 hFPσpsd
  rw [htrPB] at e2
  rw [hF.trace] at e4
  have habs : |(M * σ).trace.re - (M * F σ).trace.re| ≤ (T * B).trace.re + (P * σ).trace.re := by
    have h : (M * σ).trace.re - (M * F σ).trace.re = ((M * (T * B)).trace.re - (M * (P * B)).trace.re) +
        ((M * (P * σ)).trace.re - (M * F (P * σ)).trace.re) := by
      rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub, hdiff, Matrix.mul_add, Matrix.mul_sub,
        Matrix.mul_sub, trace_add, trace_sub, trace_sub]
      simp only [Complex.add_re, Complex.sub_re]
    rw [h, abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  -- the sizes of the two traces
  have hTBc : (T * B).trace.re ≤ c * B.trace.re := by
    have h := Rqc.re_trace_mul_nonneg hTle hB.posSemidef
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, Complex.sub_re, smul_eq_mul,
      Complex.re_ofReal_mul] at h
    linarith
  have hBtr : B.trace.re - (T * B).trace.re + (P * σ).trace.re = 1 := by
    have h := congrArg (fun Z : LatM => Z.trace.re) hFσ
    simp only [hF.trace, trace_add, Complex.add_re, htr] at h
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h
    linarith
  have hBnn : 0 ≤ B.trace.re := (Complex.nonneg_iff.1 hB.posSemidef.trace_nonneg).1
  have hPσnn : 0 ≤ (P * σ).trace.re := (Complex.nonneg_iff.1 hPσpsd.trace_nonneg).1
  have hc8 : c ≤ 1 / 8 := pairWeight_le (r := r) (r' := r') hd
  have hc0 : 0 ≤ c := by positivity
  have hB8 : B.trace.re ≤ 8 / 7 := by
    have := mul_le_mul_of_nonneg_right hc8 hBnn
    linarith
  have hTB' : (T * B).trace.re ≤ c * (8 / 7) := hTBc.trans (mul_le_mul_of_nonneg_left hB8 hc0)
  -- `P ≤ 2 Σ Ω`
  have hPle : (P * σ).trace.re ≤ 2 * (∑ i, ∑ j, latPair (q := q) α A i j * σ).trace.re := by
    have hα : 0 < pairAlpha (q ^ A.card) (r + 1) (r' + 1) := by
      have := half_le_pairAlpha hd; linarith
    have hdom : PairDominated α A 2 P := by
      refine (pairDominated_localPairProj (α := α) hq A hα).mono hq ?_
      rw [inv_le_comm₀ hα (by norm_num)]
      have := half_le_pairAlpha hd
      linarith
    have h := Rqc.re_trace_mul_nonneg hdom hσ.posSemidef
    rw [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, Complex.sub_re, smul_eq_mul,
      Complex.re_ofReal_mul] at h
    have e : (∑ i, ∑ j, latPair (q := q) α A i j) * σ = ∑ i, ∑ j, latPair (q := q) α A i j * σ := by
      simp only [Matrix.sum_mul]
    rw [e] at h
    linarith
  have hu : c = 2 * ((((r : ℝ) + 1) * ((r' : ℝ) + 1)) * bellU q A) := by
    rw [hc, bellU]
    push_cast
    ring
  have hu0 : 0 ≤ (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * bellU q A :=
    mul_nonneg (by positivity) (bellU_nonneg A)
  refine habs.trans ?_
  linarith

/-- **PDF (12.3)**: for a state whose pair marginals are within `z` of the Haar value, the shared and the
independent twirls of a block `A` with `2 (p + p') ≤ q^{|A|}` differ by at most `2 p p' (z + 3 q^{-2|A|})`. -/
theorem effClose_regionCE_latIndepCE (hq : 2 ≤ q) (hn : 1 ≤ n) {A : Finset (Fin n)}
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) {ρ : LatM} {z : ℝ}
    (hρ : ρ ∈ stateSet (PReg n q (r + 1) (r' + 1) × α)) (hm : PairMarg ρ z) :
    EffClose (regionCE (r + 1) (r' + 1) α A ρ) (latIndepCE (r + 1) (r' + 1) α A ρ)
      (2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (z + 3 * bellU q A)) := by
  have hq1 : 1 ≤ q := by omega
  have : Nonempty (Fin q) := ⟨⟨0, hq1⟩⟩
  have : Nonempty α := by
    rcases isEmpty_or_nonempty α with h | h
    · have := hρ.2
      simp [Matrix.trace] at this
    · exact h
  have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α A
  set E := regionCE (q := q) (r + 1) (r' + 1) α A with hEdef
  set F := latIndepCE (q := q) (r + 1) (r' + 1) α A with hFdef
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  rw [← hFdef] at hF
  set R := E ρ with hR
  have hRs : R ∈ stateSet (PReg n q (r + 1) (r' + 1) × α) := condExp_mem_stateSet hE hρ
  have hFR : F R = F ρ := latIndepCE_regionCE α A ρ
  rw [← hFR]
  -- the local pair weight of `R`
  set Ω : LatM := ∑ i, ∑ j, latPair (q := q) α A i j with hΩ
  set w : LatM → ℝ := fun X => (∑ i, ∑ j, latPair (q := q) α A i j * X).trace.re with hw
  have hwΩ : ∀ X, w X = (Ω * X).trace.re := fun X => by
    simp only [hw, hΩ, Matrix.sum_mul]
  have hEΩ : E Ω = Ω := by
    have h := regionCE_bellK (q := q) (r := r) (r' := r') α hq1 A
    rw [bellK, map_smul] at h
    have h0 : ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r')).ne')
    exact smul_right_injective LatM h0 h
  have hbell : bellU q A = (((q : ℝ) ^ 2)⁻¹) ^ A.card := by
    rw [bellU, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hwR : w R ≤ (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (z + bellU q A) := by
    rw [hwΩ, hR, ← hE.trace_mul, hEΩ, ← hwΩ]
    simp only [hw, trace_sum, Complex.re_sum]
    have h1 : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)),
        (latPair (q := q) α A i j * ρ).trace.re ≤ z + bellU q A := by
      intro i j
      have h := hm i j (regionEpr A) (posSemidef_of_proj (conjTranspose_regionEpr A) (regionEpr_mul_self hq1 A))
        (posSemidef_one_sub_of_proj (conjTranspose_regionEpr A) (regionEpr_mul_self hq1 A))
      have h2 := re_trace_regionEpr_tauPair_le hq hn A
      rw [← hbell] at h2
      have e : pairLift (q := q) α i j (regionEpr A) = latPair α A i j := rfl
      rw [e] at h
      linarith
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- approximate `R` by positive definite fixed states
  intro M hM hM1
  set d : ℝ := (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℝ) with hdc
  have hne : Nonempty (PReg n q (r + 1) (r' + 1) × α) := by infer_instance
  have hd0 : 0 < d := by rw [hdc]; exact_mod_cast Fintype.card_pos
  set I : LatM := ((d⁻¹ : ℝ) : ℂ) • 1 with hI
  have hIpd : I.PosDef := by
    rw [hI, Complex.coe_smul]
    exact PosDef.one.smul (inv_pos.2 hd0)
  have hItr : I.trace.re = 1 := by
    rw [hI, trace_smul, trace_one, smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re, ← hdc,
      inv_mul_cancel₀ hd0.ne']
  have hEI : E I = I := by rw [hI, map_smul, hE.map_one]
  have hRfix : E R = R := hE.idem _
  set f : LatM → ℝ := fun X => (M * X).trace.re - (M * F X).trace.re with hf
  have hmain : ∀ ε : ℝ, 0 < ε → ε < 1 → |(1 - ε) * f R + ε * f I| ≤
      2 * ((1 - ε) * w R + ε * w I) + 3 * ((((r : ℝ) + 1) * ((r' : ℝ) + 1)) * bellU q A) := by
    intro ε hε hε1
    set σ : LatM := ((1 - ε : ℝ) : ℂ) • R + ((ε : ℝ) : ℂ) • I with hσ
    have hσpd : σ.PosDef := by
      refine PosDef.posSemidef_add ?_ ?_
      · rw [Complex.coe_smul]
        exact hRs.1.smul (by linarith)
      · rw [Complex.coe_smul]
        exact hIpd.smul hε
    have hlin : ∀ (L : LatM →ₗ[ℂ] ℂ), (L σ).re = (1 - ε) * (L R).re + ε * (L I).re := by
      intro L
      rw [hσ, map_add, map_smul, map_smul, Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
    have htr : σ.trace.re = 1 := by
      have h := hlin (traceLinearMap _ ℂ ℂ)
      simp only [traceLinearMap_apply] at h
      rw [h, hRs.2, hItr]
      ring
    have hfix : E σ = σ := by rw [hσ, map_add, map_smul, map_smul, hRfix, hEI]
    have h := effClose_latIndepCE_posDef α hq1 hd hσpd htr hfix M hM hM1
    have hfσ : f σ = (1 - ε) * f R + ε * f I := by
      have h1 := hlin ((traceLinearMap _ ℂ ℂ).comp (LinearMap.mulLeft ℂ M))
      have h2 := hlin (((traceLinearMap _ ℂ ℂ).comp (LinearMap.mulLeft ℂ M)).comp F)
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, traceLinearMap_apply] at h1 h2
      simp only [hf, h1, h2]
      ring
    have hwσ : w σ = (1 - ε) * w R + ε * w I := by
      have h1 := hlin ((traceLinearMap _ ℂ ℂ).comp (LinearMap.mulLeft ℂ Ω))
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, traceLinearMap_apply] at h1
      simp only [hwΩ, h1]
    rw [← hfσ, ← hwσ]
    exact h
  have hfR : |f R| ≤ 2 * w R + 3 * ((((r : ℝ) + 1) * ((r' : ℝ) + 1)) * bellU q A) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set K : ℝ := |f R| + |f I| + 2 * |w I| + 2 * |w R| + 1 with hK
    have hKpos : 0 < K := by positivity
    set ε : ℝ := min (1 / 2) (δ / K) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ hKpos)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hεK : ε * K ≤ δ := (le_div_iff₀ hKpos).1 (min_le_right _ _)
    have h := hmain ε hε0 hε1
    have h1 : (1 - ε) * |f R| - ε * |f I| ≤ |(1 - ε) * f R + ε * f I| := by
      have := abs_sub_abs_le_abs_add ((1 - ε) * f R) (ε * f I)
      rwa [abs_mul, abs_mul, abs_of_pos hε0, abs_of_pos (by linarith : (0 : ℝ) < 1 - ε)] at this
    have h2 : ε * (w I - w R) ≤ ε * (|w I| + |w R|) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (w I), neg_le_abs (w R)]) hε0.le
    have h3 : ε * (|f R| + |f I| + 2 * |w I| + 2 * |w R|) ≤ δ :=
      (mul_le_mul_of_nonneg_left (by rw [hK]; linarith) hε0.le).trans hεK
    linarith
  refine hfR.trans ?_
  have hu0 : 0 ≤ (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * bellU q A := mul_nonneg (by positivity) (bellU_nonneg A)
  linarith

end Block

/-! ## The independent block twirls -/

section Indep

variable {n q M p p' : ℕ} (α : Type*) [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

theorem seqComp_comp_of_comm {J : Type*} [Fintype J] [DecidableEq J] :
    ∀ {m : ℕ} (G H : Fin m → (Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)), (∀ i j X, G i (H j X) = H j (G i X)) →
      seqComp (fun j => G j ∘ₗ H j) = seqComp G ∘ₗ seqComp H := by
  intro m
  induction m with
  | zero => intro G H _; rfl
  | succ m ih =>
    intro G H h
    have hc : ∀ (k : ℕ) (H' : Fin k → (Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)) (K : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ),
        (∀ j X, H' j (K X) = K (H' j X)) → ∀ X, seqComp H' (K X) = K (seqComp H' X) := by
      intro k
      induction k with
      | zero => intro H' K _ X; rfl
      | succ k ih' =>
        intro H' K h' X
        simp only [seqComp_succ, LinearMap.comp_apply]
        rw [ih' (fun i => H' i.castSucc) K (fun j Y => h' _ Y), h']
    rw [seqComp_succ, seqComp_succ G, seqComp_succ H,
      ih (fun i => G i.castSucc) (fun i => H i.castSucc) (fun i j X => h _ _ X)]
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.comp_apply]
    congr 1
    exact (hc m (fun i => G i.castSucc) (H (Fin.last m)) (fun j Y => h _ _ Y) _).symm

theorem seqComp_pullMap {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] (f : J ≃ K) :
    ∀ {m : ℕ} (G : Fin m → (Matrix K K ℂ →ₗ[ℂ] Matrix K K ℂ)),
      seqComp (fun j => pullMap f (G j)) = pullMap f (seqComp G) := by
  intro m
  induction m with
  | zero =>
    intro G
    refine LinearMap.ext fun X => ?_
    simp [pullMap_apply, submatrix_submatrix]
  | succ m ih =>
    intro G
    refine LinearMap.ext fun X => ?_
    rw [seqComp_succ, seqComp_succ G, ih fun i => G i.castSucc]
    simp [pullMap_apply, submatrix_submatrix]

/-- **The independent block twirls** are bounded by the independent global twirl. -/
theorem latIndepCE_blocks_le {A : Fin (M + 1) → Finset (Fin n)} {ℓ : ℕ} (hq : 1 ≤ q) (G : BlockChain A ℓ)
    (h2p : 2 * p ^ 2 ≤ q ^ ℓ) (h2p' : 2 * p' ^ 2 ≤ q ^ ℓ) {X : LatM} (hX : X.PosSemidef) :
    (((Real.exp (2 * ((M : ℝ) + 1) * ((p : ℝ) ^ 2 + (p' : ℝ) ^ 2) / (q : ℝ) ^ ℓ) : ℝ) : ℂ) •
        latIndepCE p p' α Finset.univ X -
      seqComp (fun j => latIndepCE (q := q) p p' α (A j)) X).PosSemidef := by
  set c₁ : ℝ := Real.exp (2 * ((M : ℝ) + 1) * (p : ℝ) ^ 2 / (q : ℝ) ^ ℓ) with hc₁
  set c₂ : ℝ := Real.exp (2 * ((M : ℝ) + 1) * (p' : ℝ) ^ 2 / (q : ℝ) ^ ℓ) with hc₂
  have hfam : ∀ (a b : ℕ) (hs : a = 0 ∨ b = 0) (h2 : 2 * (a + b) ^ 2 ≤ q ^ ℓ) (β : Type _) [Fintype β]
      [DecidableEq β] (Y : Matrix (PReg n q a b × β) (PReg n q a b × β) ℂ), Y.PosSemidef →
      (((Real.exp (2 * ((M : ℝ) + 1) * ((a + b : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) : ℝ) : ℂ) •
          regionCE a b β Finset.univ Y -
        seqComp (fun j => regionCE (q := q) a b β (A j)) Y).PosSemidef := by
    intro a b hs h2 β _ _ Y hY
    have h := (regionCE_blocks_cpLe β hq G a b hs h2).posSemidef_sub_apply hY
    rwa [LinearMap.smul_apply, haarCE_eq_regionCE_univ] at h
  have hfwd : ∀ Y : LatM, Y.PosSemidef → ((c₁ : ℂ) • latFwdCE p p' α Finset.univ Y -
      seqComp (fun j => latFwdCE (q := q) p p' α (A j)) Y).PosSemidef := by
    intro Y hY
    have h := hfam p 0 (Or.inr rfl) (by simpa using h2p) _ _ (hY.submatrix (fwdSplit p p' α).symm)
    have e : seqComp (fun j => latFwdCE (q := q) p p' α (A j)) =
        pullMap (fwdSplit p p' α) (seqComp fun j => regionCE (q := q) p 0 _ (A j)) := seqComp_pullMap _ _
    rw [e, latFwdCE, pullMap_apply, pullMap_apply]
    exact h.submatrix (fwdSplit p p' α)
  have hconj : ∀ Y : LatM, Y.PosSemidef → ((c₂ : ℂ) • latConjCE p p' α Finset.univ Y -
      seqComp (fun j => latConjCE (q := q) p p' α (A j)) Y).PosSemidef := by
    intro Y hY
    have h := hfam 0 p' (Or.inl rfl) (by simpa using h2p') _ _ (hY.submatrix (conjSplit p p' α).symm)
    have e : seqComp (fun j => latConjCE (q := q) p p' α (A j)) =
        pullMap (conjSplit p p' α) (seqComp fun j => regionCE (q := q) 0 p' _ (A j)) := seqComp_pullMap _ _
    rw [e, latConjCE, pullMap_apply, pullMap_apply]
    have e0 : (((0 + p' : ℕ)) : ℝ) = (p' : ℝ) := by rw [Nat.zero_add]
    rw [e0] at h
    exact h.submatrix (conjSplit p p' α)
  have hsplit : seqComp (fun j => latIndepCE (q := q) p p' α (A j)) =
      seqComp (fun j => latConjCE (q := q) p p' α (A j)) ∘ₗ seqComp (fun j => latFwdCE (q := q) p p' α (A j)) :=
    seqComp_comp_of_comm _ _ fun i j Y => (latFwdCE_latConjCE_comm p p' α (A j) (A i) Y).symm
  have hCE : ∀ j, IsCP (latFwdCE (q := q) p p' α (A j)) := fun j => by
    rw [latFwdCE_eq_groupTwirl]; exact isCP_groupTwirl _ _
  set Z := seqComp (fun j => latFwdCE (q := q) p p' α (A j)) X with hZ
  have hZpsd : Z.PosSemidef := (isCP_seqComp hCE).posSemidef_apply hX
  have hcexp : c₁ * c₂ =
      Real.exp (2 * ((M : ℝ) + 1) * ((p : ℝ) ^ 2 + (p' : ℝ) ^ 2) / (q : ℝ) ^ ℓ) := by
    rw [hc₁, hc₂, ← Real.exp_add]
    congr 1
    ring
  have h1 := hconj Z hZpsd
  have h2 := (isCondExp_latConjCE (q := q) p p' α Finset.univ).posSemidef _ (hfwd X hX)
  rw [map_sub, map_smul] at h2
  have h3 : (((c₂ : ℂ) * (c₁ : ℂ)) • latIndepCE p p' α Finset.univ X -
      (c₂ : ℂ) • latConjCE p p' α Finset.univ Z).PosSemidef := by
    have h4 := h2.smul (a := c₂) (Real.exp_pos _).le
    rw [← Complex.coe_smul, smul_sub, smul_smul] at h4
    exact h4
  have h5 := h3.add h1
  rw [sub_add_sub_cancel, ← Complex.ofReal_mul, mul_comm c₂ c₁, hcexp] at h5
  rw [hsplit, LinearMap.comp_apply]
  exact h5

end Indep

/-! ## The end results -/

section End

variable {n q M : ℕ} (α : Type) [Fintype α] [DecidableEq α]

/-- **Ordinary moments** (`p' = 0` or `p = 0`): the block twirls in any order are within `exp ν - 1` of the global
Haar average, `ν = 2 (M+1) (p+p')² / q^ℓ`. -/
theorem effClose_ordinary_blocks {A : Fin (M + 1) → Finset (Fin n)} {ℓ : ℕ} (hq : 1 ≤ q) (G : BlockChain A ℓ)
    (p p' : ℕ) (hs : p = 0 ∨ p' = 0) (h2t : 2 * (p + p') ^ 2 ≤ q ^ ℓ)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ stateSet (PReg n q p p' × α)) :
    EffClose (seqComp (fun j => regionCE (q := q) p p' α (A j)) ρ) (haarCE p p' α ρ)
      (Real.exp (2 * ((M : ℝ) + 1) * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) - 1) := by
  have hst := seqComp_mem_stateSet (E := fun j => regionCE (q := q) p p' α (A j))
    (fun j => isCondExp_regionCE p p' α _) hρ
  refine effClose_of_le hst.2 (condExp_mem_stateSet (isCondExp_haarCE p p' α) hρ).2
    (condExp_mem_stateSet (isCondExp_haarCE p p' α) hρ).1 ?_
  exact (regionCE_blocks_cpLe α hq G p p' hs h2t).posSemidef_sub_apply hρ.1

/-- **Mixed moments of overlapping block twirls (PDF section 12.3).** Blocks as in `BlockChain A ℓ`, applied in the
order of their indices, `p = r+1`, `p' = r'+1`, `p + p' ≤ k`, `2 k² ≤ q^ℓ`, and `ρ` a state with pair marginals
within `z` of the Haar value. Then the composition of the mixed block twirls brings `ρ` within
`(M+2) · 2 p p' (z + 3 q^{-2ℓ}) + exp ν - 1` of its global Haar average, `ν = 2 (M+1) (p² + p'²) / q^ℓ`. -/
theorem effClose_mixed_blocks {r r' k : ℕ} {A : Fin (M + 1) → Finset (Fin n)} {ℓ : ℕ} (hq : 2 ≤ q)
    (G : BlockChain A ℓ) (hk : (r + 1) + (r' + 1) ≤ k) (h2k : 2 * k ^ 2 ≤ q ^ ℓ)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} {z : ℝ}
    (hρ : ρ ∈ stateSet (PReg n q (r + 1) (r' + 1) × α)) (hm : PairMarg ρ z) :
    EffClose (seqComp (fun j => regionCE (q := q) (r + 1) (r' + 1) α (A j)) ρ) (haarCE (r + 1) (r' + 1) α ρ)
      (((M : ℝ) + 2) * (2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (z + 3 / (q : ℝ) ^ (2 * ℓ))) +
        (Real.exp (2 * ((M : ℝ) + 1) * (((r : ℝ) + 1) ^ 2 + ((r' : ℝ) + 1) ^ 2) / (q : ℝ) ^ ℓ) - 1)) := by
  have hq1 : 1 ≤ q := by omega
  have hℓ1 : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · subst h
      have : 2 * 2 ^ 2 ≤ 2 * k ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      simp at h2k
      omega
    · exact h
  have hℓn : ℓ ≤ n := (G.card_block 0).trans (by simpa using Finset.card_le_univ (A 0))
  have hn : 1 ≤ n := hℓ1.trans hℓn
  have hdim : ∀ B : Finset (Fin n), ℓ ≤ B.card → 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card := by
    intro B hB
    have h1 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
    exact ((by omega : 2 * ((r + 1) + (r' + 1)) ≤ 2 * k ^ 2).trans h2k).trans (Nat.pow_le_pow_right (by omega) hB)
  set z' : ℝ := 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (z + 3 / (q : ℝ) ^ (2 * ℓ)) with hz'
  have hβ : ∀ B : Finset (Fin n), ℓ ≤ B.card →
      2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (z + 3 * bellU q B) ≤ z' := by
    intro B hB
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have h : bellU q B ≤ ((q : ℝ) ^ (2 * ℓ))⁻¹ := by
      rw [bellU, ← pow_mul]
      refine inv_anti₀ (pow_pos hq0 _) (pow_le_pow_right₀ (by exact_mod_cast hq1) (by omega))
    rw [hz', div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have huniv : ℓ ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hℓn
  -- shared to independent, one block at a time
  have h1 := (effClose_seqComp (E := fun j => regionCE (q := q) (r + 1) (r' + 1) α (A j))
    (F := fun j => latIndepCE (q := q) (r + 1) (r' + 1) α (A j)) (fun j => isCondExp_regionCE _ _ α _)
    (fun j => isCondExp_latIndepCE _ _ α _) (fun ξ => PairMarg ξ z)
    (fun j ξ _ h => pairMarg_regionCE α (A j) h) (β := fun _ => z')
    (fun j ξ hξ h => effClose_mono (effClose_regionCE_latIndepCE α hq hn (hdim _ (G.card_block j)) hξ h)
      (hβ _ (G.card_block j))) hρ hm).1
  -- independent blocks to the independent global twirl
  have hpk : ∀ a : ℕ, a ≤ k → 2 * a ^ 2 ≤ q ^ ℓ := fun a ha =>
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)).trans h2k
  have hs := seqComp_mem_stateSet (E := fun j => latIndepCE (q := q) (r + 1) (r' + 1) α (A j))
    (fun j => isCondExp_latIndepCE _ _ α _) hρ
  have h4 := latIndepCE_blocks_le α hq1 G (hpk (r + 1) (by omega)) (hpk (r' + 1) (by omega)) hρ.1
  rw [Nat.cast_add_one r, Nat.cast_add_one r'] at h4
  have hU := condExp_mem_stateSet (isCondExp_latIndepCE (r + 1) (r' + 1) α Finset.univ) hρ
  have h2 := effClose_of_le hs.2 hU.2 hU.1 h4
  -- back to the shared global twirl
  have h3 := effClose_mono (effClose_symm (effClose_regionCE_latIndepCE α hq hn (hdim _ huniv) hρ hm))
    (hβ _ huniv)
  rw [haarCE_eq_regionCE_univ]
  refine effClose_mono (effClose_trans h1 (effClose_trans h2 h3)) (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end End

end StrongKDesign.Chosen
