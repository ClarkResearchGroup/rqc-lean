import Designs.Weak.Relative.HigherMoments.Sweeps.RegionBounds
import Designs.Weak.Relative.HigherMoments.Sweeps.Weight.Powers

/-!
# The fourth-moment bound for the exponential weight

`M_B(y) = ‖E_B (y† y)‖` for a region `B` and a matrix `y`, with the Hilbert–Schmidt norm. For `B = ∅` this is at least
`‖y† y‖`, and for the region of all sites it is at most a constant times `‖y‖² / √D`.

## Main results

* `hsNorm_step`: `M_B(z) ≤ M_B(E z) + 4 M_B(z - E z)` for a conditional expectation `E` that commutes with `E_B`.
* `fourth_run`: for a chain of blocks, a bound for the regions behind the chain gives a bound for the regions before it, with
  the exponential weight `wRun β` for a large `β`.
* `fourth_two`: `‖y† y‖ ≤ C D^{-1/2} ⟨y, W y⟩` for the weight `W` of two chains that contain all sites, the replacement of
  Lemma 14.1. The proof is an induction over the blocks and does not decompose `y` into its levels.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

section Step

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem hsN_adj (X : Matrix ι ι ℂ) : hsN Xᴴ = hsN X := by
  rw [hsN, hsN, conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-- Cauchy–Schwarz for a completely positive map. -/
theorem hsN_map_mul_le {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : Rqc.IsCP Φ) (b d : Matrix ι ι ℂ) :
    hsN (Φ (bᴴ * d)) ≤ hsNorm (Φ (bᴴ * b)) * hsNorm (Φ (dᴴ * d)) := by
  obtain ⟨r, K, rfl⟩ := hΦ.exists_krausL
  let st : Matrix ι ι ℂ → Matrix (Fin r × ι) ι ℂ := fun x => Matrix.of fun p j => (x * (K p.1)ᴴ) p.2 j
  have key : ∀ x y : Matrix ι ι ℂ, Rqc.krausL K (xᴴ * y) = (st x)ᴴ * st y := by
    intro x y
    ext i j
    rw [Rqc.krausL_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : K c * (xᴴ * y) * (K c)ᴴ = (x * (K c)ᴴ)ᴴ * (y * (K c)ᴴ) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.mul_apply]
    rfl
  rw [key, key, key]
  set V := st b
  set W := st d
  have h1 : ∀ U : Matrix (Fin r × ι) ι ℂ, hsN (U * Uᴴ) = hsN (Uᴴ * U) := fun U => by
    rw [hsN, hsN, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : hsN (Vᴴ * W) = ((V * Vᴴ)ᴴ * (W * Wᴴ)).trace.re := by
    rw [hsN, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, Matrix.trace_mul_comm Wᴴ]
    simp only [Matrix.mul_assoc]
  rw [h2]
  refine (le_abs_self _).trans ((abs_re_trace_le _ _).trans (le_of_eq ?_))
  rw [hsNorm, hsNorm, h1, h1]
  rfl

/-- **One step.** -/
theorem hsNorm_step {E B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : Rqc.IsCondExp E) (hB : Rqc.IsCP B)
    (hBs : ∀ X, B Xᴴ = (B X)ᴴ) (hc : ∀ X, E (B X) = B (E X)) (z : Matrix ι ι ℂ) :
    hsNorm (B (zᴴ * z)) ≤ hsNorm (B ((E z)ᴴ * E z)) + 4 * hsNorm (B ((z - E z)ᴴ * (z - E z))) := by
  set b := E z with hb
  set d := z - E z with hd
  have hEb : E bᴴ = bᴴ := by rw [hE.map_conjTranspose, hb, hE.idem]
  have hEd : E d = 0 := by rw [hd, map_sub, hE.idem, sub_self]
  have e1 : ∀ X, E (bᴴ * X) = bᴴ * E X := fun X => by
    have := hE.mul_left bᴴ X
    rwa [hEb] at this
  set a := B (bᴴ * b) with ha
  set e := B (dᴴ * d) with he
  set c := B (bᴴ * d) with hc'
  have hEa : E a = a := by rw [ha, hc, e1, hb, hE.idem]
  have hEc : E c = 0 := by rw [hc', hc, e1, hEd, Matrix.mul_zero, map_zero]
  have hEs : E (c + cᴴ) = 0 := by rw [map_add, hE.map_conjTranspose, hEc, conjTranspose_zero, add_zero]
  have hz : B (zᴴ * z) = a + e + (c + cᴴ) := by
    have h1 : zᴴ * z = bᴴ * b + dᴴ * d + (bᴴ * d + (bᴴ * d)ᴴ) := by
      have h2 : z = b + d := by rw [hd]; abel
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      conv_lhs => rw [h2]
      rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    rw [h1, map_add, map_add, map_add, hBs]
  have h1 : hsN c ≤ hsNorm a * hsNorm e := hsN_map_mul_le hB b d
  have h2 : (aᴴ * (c + cᴴ)).trace.re = 0 := by
    have h3 := Rqc.hsRe_condExp hE a (c + cᴴ)
    rw [hEa, hEs] at h3
    refine Eq.trans h3 ?_
    simp [Rqc.hsRe]
  have h3 : hsNorm (c + cᴴ) ≤ 2 * hsNorm c := by
    refine (hsNorm_add_le _ _).trans (le_of_eq ?_)
    rw [hsNorm, hsNorm, hsN_adj]
    ring
  have h4 := (le_abs_self _).trans (abs_re_trace_le a e)
  have h5 := (le_abs_self _).trans (abs_re_trace_le e (c + cᴴ))
  have h6 : hsN (B (zᴴ * z)) = hsN a + hsN e + 2 * (aᴴ * e).trace.re + hsN (c + cᴴ) +
      2 * (eᴴ * (c + cᴴ)).trace.re := by
    rw [hz, hsN_add, hsN_add, conjTranspose_add, Matrix.add_mul, trace_add, Complex.add_re, h2, zero_add]
  have n1 := hsNorm_nonneg a
  have n2 := hsNorm_nonneg e
  have n3 := hsNorm_nonneg c
  have n4 := hsNorm_nonneg (c + cᴴ)
  rw [← hsNorm_sq c] at h1
  have h7 : hsNorm (c + cᴴ) ^ 2 ≤ 4 * hsNorm c ^ 2 := by nlinarith only [h3, n4, n3]
  have h8 : hsNorm e * hsNorm (c + cᴴ) ≤ hsNorm e ^ 2 + hsNorm c ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h3 n2, sq_nonneg (hsNorm e - hsNorm c)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [h6, ← hsNorm_sq a, ← hsNorm_sq e, ← hsNorm_sq (c + cᴴ)]
  nlinarith only [h1, h4, h5, h7, h8, n1, n2, mul_nonneg n1 n2]

end Step

/-! ## The induction over the blocks -/

section Chain

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [DecidableEq V]

/-- The properties of the twirls that the induction uses: `F` is a family of conditional expectations, and a region can be
enlarged at the price of a constant `G`. -/
structure RegFam (F : Finset V → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (b : ℕ) (G : ℝ) : Prop where
  ce : ∀ S, Rqc.IsCondExp (F S)
  cp : ∀ S, Rqc.IsCP (F S)
  tw : TwirlFam fun S => Op (F S)
  one_le : 1 ≤ G
  enlarge : ∀ (B P A : Finset V) (X : Matrix ι ι ℂ), A.card ≤ 2 * b → X.PosSemidef →
    (P.card ≤ 2 * b ∨ F P X = X) → hsNorm (F B X) ≤ G * hsNorm (F (B ∪ P ∪ A) X)

variable {F : Finset V → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} {b : ℕ} {G : ℝ}

omit [DecidableEq V] [DecidableEq ι] in
theorem comm_of_commute {A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : Commute (Op A) (Op B)) (X : Matrix ι ι ℂ) :
    A (B X) = B (A X) := by
  have h1 := congrArg (fun T => T (ten X)) h.eq
  simp only [mul_apply_eq_comp, Op_ten] at h1
  exact ten.injective h1

/-- `h = 1` and `P` is small, or `h = E_P`. -/
def RunOK (F : Finset V → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (b : ℕ) (P : Finset V)
    (H : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop := (H = LinearMap.id ∧ P.card ≤ 2 * b) ∨ H = F P

omit [DecidableEq V] [DecidableEq ι] in
theorem RunOK.isTw {P : Finset V} {H : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : RunOK F b P H) :
    IsTw (fun S => Op (F S)) P (Op H) := by
  rcases h with ⟨rfl, _⟩ | rfl
  · exact Or.inl Op_id
  · exact Or.inr rfl

theorem fourth_run (hF : RegFam F b G) {β : ℝ} (hβ : 4 * G ≤ β) {T : HS ι →L[ℂ] HS ι} {UT B' : Finset V}
    (hT : Loc (fun S => Op (F S)) UT T) {c : ℝ} (htail : ∀ y, hsNorm (F B' (yᴴ * y)) ≤ c * fm T y) :
    ∀ L : List (Finset V), BlkChain (fun A => A.card ≤ 2 * b) UT L →
      (∀ (H : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (P B : Finset V), RunOK F b P H → B ∪ P ∪ un ∅ L = B' →
        Disjoint B (P ∪ un UT L) → Disjoint P (un UT L) → ∀ y,
          hsNorm (F B ((H y)ᴴ * H y)) ≤ G * c * fm (wRun (fun S => Op (F S)) β T L (Op H) P) y) ∧
      ∀ B : Finset V, B ∪ un ∅ L = B' → Disjoint B (un UT L) → ∀ y,
        hsNorm (F B (yᴴ * y)) ≤ G * c * fm (wBlk (fun S => Op (F S)) β T L) y := by
  have hG0 : 0 ≤ G := zero_le_one.trans hF.one_le
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨fun H P B hH hB hd1 hd2 y => ?_, fun B hB _ y => ?_⟩
    · have hB : B ∪ P ∪ ∅ = B' := hB
      have hX : ((H y)ᴴ * H y).PosSemidef := posSemidef_conjTranspose_mul_self _
      have h1 := hF.enlarge B P ∅ ((H y)ᴴ * H y) (by simp) hX (by
        rcases hH with ⟨_, h⟩ | rfl
        · exact Or.inl h
        · right
          have := (hF.ce P).mul_left (yᴴ) (F P y)
          rwa [(hF.ce P).map_conjTranspose, (hF.ce P).idem] at this)
      rw [hB] at h1
      refine h1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((htail _).trans (le_of_eq ?_)) hG0
      congr 1
      have hp := hH.isTw.proj hF.tw
      have hcm : Commute (Op H) T := hH.isTw.commute hT hd2.symm
      show _ = fm (Op H * T) y
      rw [← fm_conj (Op H) T H rfl y, hp.isSelfAdjoint.star_eq, mul_assoc, ← hcm.eq, ← mul_assoc,
        hp.isIdempotentElem.eq]
    · have hB : B ∪ ∅ = B' := hB
      rw [Finset.union_empty] at hB
      subst hB
      have h1 := htail y
      rw [mul_assoc]
      exact h1.trans (le_mul_of_one_le_left ((hsNorm_nonneg _).trans h1) hF.one_le)
  | cons A L ih =>
    intro hch
    obtain ⟨ih1, ih2⟩ := ih hch.2.2
    refine ⟨fun H P B hH hB hd1 hd2 y => ?_, fun B hB hd y => ?_⟩
    · have hB2 : B ∪ (P ∪ A) ∪ un ∅ L = B' := by
        rw [← hB]
        show _ = B ∪ P ∪ (A ∪ un ∅ L)
        simp only [Finset.union_assoc]
      have hsL : un UT L ⊆ un UT (A :: L) := un_subset_cons UT A L
      have hsA : A ⊆ un UT (A :: L) := subset_un_cons UT A L
      have dPA : Disjoint (P ∪ A) (un UT L) :=
        Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_right hsL hd2, hch.2.1⟩
      have hsub : P ∪ A ∪ un UT L ⊆ P ∪ un UT (A :: L) := by
        rw [Finset.union_assoc]
        exact subset_rfl
      have dB : Disjoint B (P ∪ A ∪ un UT L) := Finset.disjoint_of_subset_right hsub hd1
      have dBQ : Disjoint (P ∪ A) B := (Finset.disjoint_of_subset_right Finset.subset_union_left dB).symm
      set Q := P ∪ A with hQ
      have hHQ : F Q ∘ₗ H = F Q := by
        rcases hH with ⟨rfl, _⟩ | rfl
        · exact LinearMap.comp_id _
        · have h1 := hF.tw.absorb' (Finset.subset_union_left : P ⊆ Q)
          exact LinearMap.ext fun X => ten.injective (by
            have h2 := congrArg (fun T => T (ten X)) h1
            simp only [mul_apply_eq_comp, Op_ten] at h2
            exact h2)
      have hHQ' : ∀ X, H (F Q X) = F Q X := by
        rcases hH with ⟨rfl, _⟩ | rfl
        · exact fun _ => rfl
        · have h1 := hF.tw.absorb (Finset.subset_union_left : P ⊆ Q)
          exact fun X => ten.injective (by
            have h2 := congrArg (fun T => T (ten X)) h1
            simp only [mul_apply_eq_comp, Op_ten] at h2
            exact h2)
      have hE : F Q (H y) = F Q y := LinearMap.congr_fun hHQ y
      have hstep := hsNorm_step (hF.ce Q) (hF.cp B) (hF.ce B).map_conjTranspose
        (comm_of_commute (hF.tw.comm dBQ)) (H y)
      rw [hE] at hstep
      have h1 := ih1 (F Q) Q B (Or.inr rfl) hB2 dB dPA y
      set d := H y - F Q y with hd
      have h2 : hsNorm (F B (dᴴ * d)) ≤ G * hsNorm (F (B ∪ P ∪ A) (dᴴ * d)) := by
        refine hF.enlarge B P A _ hch.1 (posSemidef_conjTranspose_mul_self _) ?_
        rcases hH with ⟨_, h⟩ | rfl
        · exact Or.inl h
        · right
          have hdP : F P d = d := by rw [hd, map_sub, (hF.ce P).idem, hHQ']
          have := (hF.ce P).mul_left dᴴ d
          rwa [(hF.ce P).map_conjTranspose, hdP] at this
      have h3 := ih2 (B ∪ P ∪ A) (by rw [Finset.union_assoc B P A]; exact hB2) (by
        rw [Finset.union_assoc B P A]
        exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_right Finset.subset_union_right dB, dPA⟩) d
      -- the weight of the failure term
      have h4 : fm (wBlk (fun S => Op (F S)) β T L) d =
          fm ((Op H - Op (F Q)) * wBlk (fun S => Op (F S)) β T L) y := by
        have lw := wBlk_loc hF.tw (β := β) hT L
        have hp := hH.isTw.proj hF.tw
        have hq := hF.tw.proj Q
        have h5 : Op H * Op (F Q) = Op (F Q) := hH.isTw.below hF.tw Finset.subset_union_left
        have h6 : Op (F Q) * Op H = Op (F Q) := proj_mul_comm_of hp hq h5
        have pD : IsStarProjection (Op H - Op (F Q)) := hq.sub_of_mul_eq_left hp h6
        have hcm : Commute (Op H - Op (F Q)) (wBlk (fun S => Op (F S)) β T L) :=
          (hH.isTw.commute lw (Finset.disjoint_of_subset_left Finset.subset_union_left dPA).symm).sub_left
            (lw Q dPA.symm).symm
        have h7 : Op H - Op (F Q) = Op (H - F Q) := ext_ten fun X => by
          rw [_root_.sub_apply, Op_ten, Op_ten, Op_ten, ← map_sub]
          rfl
        have h8 := fm_conj (Op H - Op (F Q)) (wBlk (fun S => Op (F S)) β T L) (H - F Q) h7 y
        rw [pD.isSelfAdjoint.star_eq, mul_assoc, ← hcm.eq, ← mul_assoc, pD.isIdempotentElem.eq] at h8
        exact h8.symm
      rw [h4] at h3
      have h9 := (hsNorm_nonneg _).trans h3
      rw [wRun_cons, fm_add, fm_smul, mul_add]
      refine hstep.trans (add_le_add h1 ?_)
      have h10 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hG0)) (by norm_num : (0 : ℝ) ≤ 4)
      refine h10.trans ?_
      have h11 := mul_le_mul_of_nonneg_right hβ h9
      refine le_trans (le_of_eq ?_) (h11.trans (le_of_eq ?_)) <;> ring
    · exact ih1 LinearMap.id A B (Or.inl ⟨rfl, hch.1⟩) (by rw [Finset.union_assoc]; exact hB) hd hch.2.1 y |>.trans
        (le_of_eq (by rw [Op_id]; rfl))

/-- The bound for two chains that contain all sites. -/
theorem fourth_two [Fintype V] (hF : RegFam F b G) (hempty : ∀ X : Matrix ι ι ℂ, X.PosSemidef → hsNorm X ≤ hsNorm (F ∅ X))
    {β : ℝ} (hβ : 4 * G ≤ β) {c : ℝ} (huniv : ∀ y, hsNorm (F Finset.univ (yᴴ * y)) ≤ c * hsN y)
    {L₁ L₂ : List (Finset V)} (h₂ : BlkChain (fun A => A.card ≤ 2 * b) ∅ L₂)
    (h₁ : BlkChain (fun A => A.card ≤ 2 * b) (un ∅ L₂) L₁) (hd : Disjoint (un ∅ L₁) (un ∅ L₂))
    (hall : un ∅ L₁ ∪ un ∅ L₂ = Finset.univ) (y : Matrix ι ι ℂ) :
    hsNorm (yᴴ * y) ≤ G ^ 2 * c *
      fm (wBlk (fun S => Op (F S)) β (wBlk (fun S => Op (F S)) β 1 L₂) L₁) y := by
  have t1 := (fourth_run hF hβ (T := 1) (UT := ∅) (B' := Finset.univ) (c := c) Loc.one
    (fun y => by rw [fm_one]; exact huniv y) L₂ h₂).2 (un ∅ L₁) hall hd
  have t2 := (fourth_run hF hβ (B' := un ∅ L₁) (c := G * c) (wBlk_loc hF.tw Loc.one L₂) t1 L₁ h₁).2 ∅
    (Finset.empty_union _) (Finset.disjoint_empty_left _) y
  refine (hempty _ (posSemidef_conjTranspose_mul_self y)).trans (t2.trans (le_of_eq ?_))
  ring

end Chain

end IntervalProj

end StrongKDesign

end
