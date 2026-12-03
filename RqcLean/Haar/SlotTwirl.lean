import RqcLean.Haar.MixedPairing
import RqcLean.Haar.Twirl1
import RqcLean.Channel.TwirlCommute

/-!
# The independent twirl of `U^{⊗p} ⊗ V̄^{⊗p'}` and the value `F(Ω_{ij}) = I/d²`

On the register `(Idx d p × Idx d p') × α` (`p` forward and `p'` conjugate replicas of `ℂ^d`, and a spectator or
reference `α`), let

* `fwdCE`: the Haar twirl of `U ↦ (U^{⊗p} ⊗ 1) ⊗ 1` (forward replicas only);
* `conjCE`: the Haar twirl of `V ↦ (1 ⊗ V̄^{⊗p'}) ⊗ 1` (conjugate replicas only);
* `indepCE = conjCE ∘ fwdCE`: the independent twirl (`F_B = E_B^{(p)} ⊗ E_B^{(p')}` of Eisert's notes, (4.23));
* `mixedCE`: the Haar twirl of `U ↦ (U^{⊗p} ⊗ Ū^{⊗p'}) ⊗ 1` (`E_B^{p,p'}` of the notes).

## Main results

* `IsCondExp.comp_of_comm`: the composition of two commuting conditional expectations is one;
  `IsCondExp.comp_eq_of_comp_eq`: `E ∘ F = F` implies `F ∘ E = F`;
* `tslot`, `tslot_mul`, `tpow_eq_tslot`: a tensor power with one slot replaced; `slotOp i M` (the operator `M` on
  slot `i`, identity elsewhere), `tpow_mul_slotOp_mul`: `U^{⊗p} (M on slot i) U^{⊗p}† = (U M U†) on slot i`;
* `pairOp_eq_sum_kron_slotOp`: `pairOp d i j = Σ_{c,c'} (e_{cc'} on slot i) ⊗ (e_{cc'} on slot j)`;
* `isCondExp_indepCE`, `indepCE_mixedCE`, `mixedCE_indepCE`: `indepCE` is a CE and `Fix indepCE ⊆ Fix mixedCE`;
* **`indepCE_pairOp_kron_one`**: `F(pairOp d i j ⊗ 1) = d⁻¹ • 1`, i.e. `F(Ω_{ij}) = I/d²` (`d = h` of the notes);
* `posSemidef_smul_indepCE_sub`: the index bound `X ⪯ d^{2(p+p')} F X` for `X ⪰ 0` (Eisert (4.8), `h^{2r}`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

/-! ## Composition of commuting conditional expectations -/

section CompCE

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `E ∘ F = F` for conditional expectations, then `F ∘ E = F` (Hilbert–Schmidt duality). -/
theorem IsCondExp.comp_eq_of_comp_eq {E F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : IsCondExp E)
    (hF : IsCondExp F) (h : ∀ X, E (F X) = F X) (X : Matrix n n ℂ) : F (E X) = F X := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  rw [hF.trace_mul, hE.trace_mul, h, ← hF.trace_mul]

/-- **The composition of two commuting conditional expectations is a conditional expectation.** -/
theorem IsCondExp.comp_of_comm {E F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : IsCondExp E) (hF : IsCondExp F)
    (hc : ∀ X, E (F X) = F (E X)) : IsCondExp (E ∘ₗ F) where
  idem X := by
    simp only [LinearMap.comp_apply]
    rw [← hc (F X), hF.idem, hE.idem]
  map_one := by simp only [LinearMap.comp_apply, hF.map_one, hE.map_one]
  map_conjTranspose X := by simp only [LinearMap.comp_apply, hF.map_conjTranspose, hE.map_conjTranspose]
  posSemidef X hX := hE.posSemidef _ (hF.posSemidef _ hX)
  mul_left A X := by
    simp only [LinearMap.comp_apply]
    have hB : F (E (F A)) = E (F A) := by rw [← hc, hF.idem]
    calc E (F (E (F A) * X)) = E (F (F (E (F A)) * X)) := by rw [hB]
      _ = E (F (E (F A)) * F X) := by rw [hF.mul_left]
      _ = E (E (F A) * F X) := by rw [hB]
      _ = E (F A) * E (F X) := hE.mul_left _ _
  mul_right X B := by
    simp only [LinearMap.comp_apply]
    have hB : F (E (F B)) = E (F B) := by rw [← hc, hF.idem]
    calc E (F (X * E (F B))) = E (F (X * F (E (F B)))) := by rw [hB]
      _ = E (F X * F (E (F B))) := by rw [hF.mul_right]
      _ = E (F X * E (F B)) := by rw [hB]
      _ = E (F X) * E (F B) := hE.mul_right _ _
  trace_mul X Y := by
    simp only [LinearMap.comp_apply]
    rw [hE.trace_mul, hF.trace_mul, hc]

end CompCE

namespace Weingarten

variable {d p p' : ℕ}

/-! ## Slot operators under conjugation by a tensor power -/

section Slot

theorem tpow_eq_tensorProd (A : Matrix (Fin d) (Fin d) ℂ) : tpow p A = tensorProd fun _ => A := rfl

theorem conjTranspose_tensorProd (A : Fin p → Matrix (Fin d) (Fin d) ℂ) :
    (tensorProd A)ᴴ = tensorProd fun m => (A m)ᴴ := by
  ext a x
  simp only [conjTranspose_apply, tensorProd_apply, star_prod]

theorem slotOp_one' (i : Fin p) : slotOp (d := d) i 1 = 1 := by
  rw [slotOp_eq_tensorProd, Function.update_eq_self_iff.2 rfl, tensorProd_one]

theorem slotOp_sum {κ : Type*} (s : Finset κ) (i : Fin p) (M : κ → Matrix (Fin d) (Fin d) ℂ) :
    slotOp i (∑ c ∈ s, M c) = ∑ c ∈ s, slotOp i (M c) := by
  ext a x
  simp only [slotOp, of_apply, Matrix.sum_apply, Finset.mul_sum]

theorem slotOp_smul (i : Fin p) (r : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    slotOp i (r • M) = r • slotOp i M := by
  ext a x
  simp only [slotOp, of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `U^{⊗p} (M on slot i) U^{⊗p}† = (U M U†) on slot i` for unitary `U`. -/
theorem tpow_mul_slotOp_mul (i : Fin p) {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    tpow p U * slotOp i M * (tpow p U)ᴴ = slotOp i (U * M * Uᴴ) := by
  rw [tpow_eq_tensorProd, slotOp_eq_tensorProd, slotOp_eq_tensorProd, conjTranspose_tensorProd, tensorProd_mul,
    tensorProd_mul]
  congr 1
  funext m
  by_cases hm : m = i
  · subst hm; simp only [Function.update_self]
  · simp only [Function.update_of_ne hm, Matrix.mul_one, mul_conjTranspose_self_of_mem_unitaryGroup hU]

/-- The pair operator as a sum of products of slot operators:
`pairOp d i j = Σ_{c,c'} (e_{cc'} on forward slot i) ⊗ (e_{cc'} on conjugate slot j)`. -/
theorem pairOp_eq_sum_kron_slotOp (i : Fin p) (j : Fin p') :
    pairOp d i j = ∑ c : Fin d, ∑ c' : Fin d,
      slotOp i (Matrix.single c c' (1 : ℂ)) ⊗ₖ slotOp j (Matrix.single c c' (1 : ℂ)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, slotOp, of_apply, one_apply, Matrix.single_apply]
  rw [Finset.prod_boole, Finset.prod_boole]
  rw [Finset.sum_eq_single (a i), Finset.sum_eq_single (a' i)]
  · rw [pairOp, mixedPermOp_apply]
    have key : (Sum.elim a' b = Sum.elim a b' ∘ Equiv.swap (Sum.inl i) (Sum.inr j)) ↔
        ((∀ m ∈ Finset.univ.erase i, a m = a' m) ∧ (∀ n ∈ Finset.univ.erase j, b n = b' n) ∧
          a i = b j ∧ a' i = b' j) := by
      simp only [funext_iff, Sum.forall, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun m hm => ?_, fun n hn => ?_, ?_, ?_⟩
        · have := h1 m
          rwa [Equiv.swap_apply_of_ne_of_ne (by simpa using hm) (by simp), Sum.elim_inl, eq_comm] at this
        · have := h2 n
          rwa [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hn), Sum.elim_inr] at this
        · have := h2 j
          rw [Equiv.swap_apply_right, Sum.elim_inl] at this
          exact this.symm
        · have := h1 i
          rwa [Equiv.swap_apply_left, Sum.elim_inr] at this
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨fun m => ?_, fun n => ?_⟩
        · by_cases hm : m = i
          · subst hm; rw [Equiv.swap_apply_left, Sum.elim_inr]; exact h4
          · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hm) (by simp), Sum.elim_inl]
            exact (h1 m hm).symm
        · by_cases hn : n = j
          · subst hn; rw [Equiv.swap_apply_right, Sum.elim_inl]; exact h3.symm
          · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hn), Sum.elim_inr]
            exact h2 n hn
    rw [if_congr key rfl rfl]
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
    split_ifs <;> simp_all
  · intro c' _ hc'
    simp [hc']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

end Slot

end Weingarten

/-! ## The forward, conjugate, independent and mixed twirls with a spectator -/

section Twirls

open Weingarten

variable (d p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The register of `p` forward and `p'` conjugate replicas of `ℂ^d`, with a spectator `α`. -/
abbrev MReg := (Idx d p × Idx d p') × α

/-- `U ↦ (U^{⊗p} ⊗ 1) ⊗ 1_α`. -/
def fwdRepA : UG d →ₜ* unitaryGroup (MReg d p p' α) ℂ := kronRep (kronRep (tpowRep d p) 1) 1

/-- `V ↦ (1 ⊗ V̄^{⊗p'}) ⊗ 1_α`. -/
def conjRepA : UG d →ₜ* unitaryGroup (MReg d p p' α) ℂ := kronRep (kronRep 1 (conjRep (tpowRep d p'))) 1

/-- `U ↦ (U^{⊗p} ⊗ Ū^{⊗p'}) ⊗ 1_α`. -/
def mixedRepA : UG d →ₜ* unitaryGroup (MReg d p p' α) ℂ := kronRep (mixedRep d p p') 1

variable {d p p' α}

theorem coe_fwdRepA (U : UG d) :
    (fwdRepA d p p' α U : Matrix (MReg d p p' α) (MReg d p p' α) ℂ)
      = (tpow p (U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) ⊗ₖ (1 : Matrix α α ℂ) :=
  rfl

theorem coe_conjRepA (U : UG d) :
    (conjRepA d p p' α U : Matrix (MReg d p p' α) (MReg d p p' α) ℂ)
      = ((1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ (tpow p' (U : Matrix (Fin d) (Fin d) ℂ)).map (starRingEnd ℂ))
        ⊗ₖ (1 : Matrix α α ℂ) :=
  rfl

theorem coe_mixedRepA (U : UG d) :
    (mixedRepA d p p' α U : Matrix (MReg d p p' α) (MReg d p p' α) ℂ)
      = (tpow p (U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (tpow p' (U : Matrix (Fin d) (Fin d) ℂ)).map (starRingEnd ℂ))
        ⊗ₖ (1 : Matrix α α ℂ) :=
  rfl

theorem coe_mixedRepA_eq_mul (U : UG d) :
    (mixedRepA d p p' α U : Matrix (MReg d p p' α) (MReg d p p' α) ℂ)
      = (fwdRepA d p p' α U : Matrix _ _ ℂ) * (conjRepA d p p' α U : Matrix _ _ ℂ) := by
  rw [coe_mixedRepA, coe_fwdRepA, coe_conjRepA, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

theorem fwdRepA_mul_conjRepA (U V : UG d) :
    (fwdRepA d p p' α U : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) * (conjRepA d p p' α V : Matrix _ _ ℂ)
      = (conjRepA d p p' α V : Matrix _ _ ℂ) * (fwdRepA d p p' α U : Matrix _ _ ℂ) := by
  rw [coe_fwdRepA, coe_conjRepA, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

variable (d p p' α)

/-- The forward twirl `X ↦ ∫ ((U^{⊗p} ⊗ 1) ⊗ 1) X (·)† dU`. -/
def fwdCE : Matrix (MReg d p p' α) (MReg d p p' α) ℂ →ₗ[ℂ] Matrix (MReg d p p' α) (MReg d p p' α) ℂ :=
  groupTwirl haarU (fwdRepA d p p' α)

/-- The conjugate twirl `X ↦ ∫ ((1 ⊗ V̄^{⊗p'}) ⊗ 1) X (·)† dV`. -/
def conjCE : Matrix (MReg d p p' α) (MReg d p p' α) ℂ →ₗ[ℂ] Matrix (MReg d p p' α) (MReg d p p' α) ℂ :=
  groupTwirl haarU (conjRepA d p p' α)

/-- The independent twirl `F = conjCE ∘ fwdCE` (`F_B` of Eisert's notes, (4.23)). -/
def indepCE : Matrix (MReg d p p' α) (MReg d p p' α) ℂ →ₗ[ℂ] Matrix (MReg d p p' α) (MReg d p p' α) ℂ :=
  conjCE d p p' α ∘ₗ fwdCE d p p' α

/-- The mixed twirl `X ↦ ∫ ((U^{⊗p} ⊗ Ū^{⊗p'}) ⊗ 1) X (·)† dU` (`E_B^{p,p'}` of Eisert's notes). -/
def mixedCE : Matrix (MReg d p p' α) (MReg d p p' α) ℂ →ₗ[ℂ] Matrix (MReg d p p' α) (MReg d p p' α) ℂ :=
  groupTwirl haarU (mixedRepA d p p' α)

theorem isCondExp_fwdCE : IsCondExp (fwdCE d p p' α) := isCondExp_groupTwirl haarU _

theorem isCondExp_conjCE : IsCondExp (conjCE d p p' α) := isCondExp_groupTwirl haarU _

theorem isCondExp_mixedCE : IsCondExp (mixedCE d p p' α) := isCondExp_groupTwirl haarU _

theorem conjCE_fwdCE_comm (X : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) :
    conjCE d p p' α (fwdCE d p p' α X) = fwdCE d p p' α (conjCE d p p' α X) :=
  groupTwirl_comm_of_commute haarU haarU (fun V U => (fwdRepA_mul_conjRepA U V).symm) X

theorem isCondExp_indepCE : IsCondExp (indepCE d p p' α) :=
  (isCondExp_conjCE d p p' α).comp_of_comm (isCondExp_fwdCE d p p' α) (conjCE_fwdCE_comm d p p' α)

variable {d p p' α}

theorem inRepCommutant_fwdRepA_indepCE (X : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) :
    InRepCommutant (fwdRepA d p p' α) (indepCE d p p' α X) := by
  rw [indepCE, LinearMap.comp_apply, conjCE_fwdCE_comm]
  exact inRepCommutant_groupTwirl haarU _ _

theorem inRepCommutant_conjRepA_indepCE (X : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) :
    InRepCommutant (conjRepA d p p' α) (indepCE d p p' α X) :=
  inRepCommutant_groupTwirl haarU _ _

/-- `Fix F ⊆ Fix E`: the mixed twirl fixes the range of the independent twirl. -/
theorem mixedCE_indepCE (X : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) :
    mixedCE d p p' α (indepCE d p p' α X) = indepCE d p p' α X := by
  refine groupTwirl_of_inRepCommutant haarU fun U => ?_
  have h1 := inRepCommutant_fwdRepA_indepCE X U
  have h2 := inRepCommutant_conjRepA_indepCE X U
  rw [coe_mixedRepA_eq_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]

theorem indepCE_mixedCE (X : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) :
    indepCE d p p' α (mixedCE d p p' α X) = indepCE d p p' α X :=
  IsCondExp.comp_eq_of_comp_eq (isCondExp_mixedCE d p p' α) (isCondExp_indepCE d p p' α) mixedCE_indepCE X

/-! ### `F(Ω_{ij}) = I/d²` -/

theorem sum_kronecker_right {κ m n : Type*} (s : Finset κ) (A : κ → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ c ∈ s, A c) ⊗ₖ B = ∑ c ∈ s, A c ⊗ₖ B := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The forward twirl of an operator on one forward slot: `fwdCE ((M on slot i) ⊗ 1 ⊗ 1) = (tr M / d) • 1`. -/
theorem fwdCE_slotOp (hd : 0 < d) (i : Fin p) (M : Matrix (Fin d) (Fin d) ℂ) :
    fwdCE d p p' α ((slotOp i M ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) ⊗ₖ (1 : Matrix α α ℂ))
      = (M.trace / d) • (1 : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) := by
  have hconj : ∀ U : UG d, (fwdRepA d p p' α U : Matrix (MReg d p p' α) (MReg d p p' α) ℂ)
      * ((slotOp i M ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) ⊗ₖ (1 : Matrix α α ℂ))
      * (fwdRepA d p p' α U : Matrix (MReg d p p' α) (MReg d p p' α) ℂ)ᴴ
      = (slotOp i (cj U M) ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) ⊗ₖ (1 : Matrix α α ℂ) := by
    intro U
    rw [coe_fwdRepA, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      tpow_mul_slotOp_mul i U.2]
    simp only [Matrix.mul_one]
  rw [fwdCE, groupTwirl_apply]
  simp_rw [hconj]
  have h1 : mint haarU (fun U : UG d =>
      (slotOp i (cj U M) ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) ⊗ₖ (1 : Matrix α α ℂ))
      = (slotOp i (twirl M) ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) ⊗ₖ (1 : Matrix α α ℂ) := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp only [mint, of_apply, kroneckerMap_apply, slotOp, twirl]
    rw [integral_mul_const, integral_mul_const, integral_const_mul]
  rw [h1, twirl_eq M hd, slotOp_smul, slotOp_one', smul_kronecker, smul_kronecker, one_kronecker_one,
    one_kronecker_one]

theorem fwdCE_mul_comm {B : Matrix (MReg d p p' α) (MReg d p p' α) ℂ}
    (hB : InRepCommutant (fwdRepA d p p' α) B) (X : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) :
    fwdCE d p p' α (X * B) = fwdCE d p p' α X * B :=
  groupTwirl_mul_right haarU hB X

/-- **`F(pairOp d i j ⊗ 1) = d⁻¹ • 1`**, i.e. `F_B(Ω_{ij}) = I/h²` (Eisert's notes, proof of Lemma 5.3):
the independent twirl of the (unnormalized) maximally entangled projector of forward slot `i` and conjugate slot
`j` is a multiple of the identity. -/
theorem indepCE_pairOp_kron_one (hd : 0 < d) (i : Fin p) (j : Fin p') :
    indepCE d p p' α (pairOp d i j ⊗ₖ (1 : Matrix α α ℂ))
      = (d : ℂ)⁻¹ • (1 : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) := by
  -- `pairOp ⊗ 1 = Σ_{cc'} ((A ⊗ 1) ⊗ 1) ((1 ⊗ B) ⊗ 1)`
  have hsplit : pairOp d i j ⊗ₖ (1 : Matrix α α ℂ)
      = ∑ c : Fin d, ∑ c' : Fin d,
        ((slotOp i (Matrix.single c c' (1 : ℂ)) ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) ⊗ₖ (1 : Matrix α α ℂ))
          * (((1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ slotOp j (Matrix.single c c' (1 : ℂ)))
            ⊗ₖ (1 : Matrix α α ℂ)) := by
    rw [pairOp_eq_sum_kron_slotOp, sum_kronecker_right]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_kronecker_right]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hcomm : ∀ (B : Matrix (Idx d p') (Idx d p') ℂ),
      InRepCommutant (fwdRepA d p p' α) (((1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix α α ℂ)) := by
    intro B U
    rw [coe_fwdRepA, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have hfwd : fwdCE d p p' α (pairOp d i j ⊗ₖ (1 : Matrix α α ℂ))
      = (d : ℂ)⁻¹ • (1 : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) := by
    rw [hsplit, map_sum]
    simp_rw [map_sum]
    simp_rw [fwdCE_mul_comm (hcomm _), fwdCE_slotOp hd, Matrix.smul_mul, Matrix.one_mul]
    have htr : ∀ c c' : Fin d, (Matrix.single c c' (1 : ℂ)).trace = if c = c' then 1 else 0 := by
      intro c c'
      split_ifs with h
      · subst h; exact trace_single_eq_same _ _
      · exact trace_single_eq_of_ne _ _ _ h
    have hinner : ∀ c : Fin d, ∑ c' : Fin d, ((Matrix.single c c' (1 : ℂ)).trace / d) •
        (((1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ slotOp j (Matrix.single c c' (1 : ℂ))) ⊗ₖ (1 : Matrix α α ℂ))
        = (d : ℂ)⁻¹ • (((1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ slotOp j (Matrix.single c c (1 : ℂ)))
          ⊗ₖ (1 : Matrix α α ℂ)) := by
      intro c
      simp only [htr]
      rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [ite_eq_right (Ne.symm hc'), zero_div, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_div]
    simp_rw [hinner]
    rw [← Finset.smul_sum, ← sum_kronecker_right]
    congr 1
    have hsum : ∑ c : Fin d, (1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ slotOp j (Matrix.single c c (1 : ℂ))
        = (1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ slotOp j (1 : Matrix (Fin d) (Fin d) ℂ) := by
      conv_rhs => rw [← Matrix.sum_single_one (m := Fin d) (α := ℂ)]
      rw [slotOp_sum]
      ext x y
      simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hsum, slotOp_one', one_kronecker_one, one_kronecker_one]
  rw [indepCE, LinearMap.comp_apply, hfwd, map_smul, conjCE, groupTwirl_one]

/-! ### The index bound -/

theorem twirlDim_fwdRepA_le : twirlDim (fwdRepA d p p' α) ≤ d ^ (2 * p) := by
  let T : Matrix (Idx d p) (Idx d p) ℂ →ₗ[ℂ] Matrix (MReg d p p' α) (MReg d p p' α) ℂ :=
    { toFun := fun M => (M ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) ⊗ₖ (1 : Matrix α α ℂ)
      map_add' := fun M N => by rw [add_kronecker, add_kronecker]
      map_smul' := fun c M => by rw [smul_kronecker, smul_kronecker]; rfl }
  have h := twirlDim_le_of_lift (fwdRepA d p p' α) T (fun U => tpow p (U : Matrix (Fin d) (Fin d) ℂ))
    (fun U => rfl)
  simpa [Fintype.card_fun, pow_mul, mul_comm] using h

theorem twirlDim_conjRepA_le : twirlDim (conjRepA d p p' α) ≤ d ^ (2 * p') := by
  let T : Matrix (Idx d p') (Idx d p') ℂ →ₗ[ℂ] Matrix (MReg d p p' α) (MReg d p p' α) ℂ :=
    { toFun := fun M => ((1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ M) ⊗ₖ (1 : Matrix α α ℂ)
      map_add' := fun M N => by rw [kronecker_add, add_kronecker]
      map_smul' := fun c M => by rw [kronecker_smul, smul_kronecker]; rfl }
  have h := twirlDim_le_of_lift (conjRepA d p p' α) T
    (fun U => (tpow p' (U : Matrix (Fin d) (Fin d) ℂ)).map (starRingEnd ℂ)) (fun U => rfl)
  simpa [Fintype.card_fun, pow_mul, mul_comm] using h

/-- **Index bound for the independent twirl** (Eisert (4.8), `C = h^{2r}` with `h = d`, `r = p + p'`):
`X ⪯ d^{2(p+p')} F X` for `X ⪰ 0`. -/
theorem posSemidef_smul_indepCE_sub {X : Matrix (MReg d p p' α) (MReg d p p' α) ℂ} (hX : X.PosSemidef) :
    (((d : ℝ) ^ (2 * (p + p'))) • indepCE d p p' α X - X).PosSemidef := by
  have h1 := posSemidef_smul_groupTwirl_sub_of_le haarU (fwdRepA d p p' α)
    (c := (d : ℝ) ^ (2 * p)) (by exact_mod_cast twirlDim_fwdRepA_le) hX
  have h2 := posSemidef_smul_groupTwirl_sub_of_le haarU (conjRepA d p p' α)
    (c := (d : ℝ) ^ (2 * p')) (by exact_mod_cast twirlDim_conjRepA_le)
    (posSemidef_groupTwirl haarU (fwdRepA d p p' α) hX)
  have h3 := (h2.smul (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ (2 * p))).add h1
  convert h3 using 1
  rw [indepCE, LinearMap.comp_apply, fwdCE, conjCE, smul_sub, smul_smul, ← pow_add, mul_add]
  abel

end Twirls

end Rqc
