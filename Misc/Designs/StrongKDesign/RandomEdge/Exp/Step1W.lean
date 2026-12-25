import Misc.Designs.StrongKDesign.RandomEdge.Exp.Base

/-!
# Step 1 for random gates drawn from `w`: the pinched state

`w`-copy of `Misc/Designs/Architectures/AllToAll/Annealed/Step1.lean`. The channel `Φ^T = annChanW p p' α w T` of `T`
i.i.d. gates on edges drawn from a probability vector `w` (`Designs/KCopies/Averages/RandomEdge.lean`) replaces the
uniform averaged channel `annChan`. The proof uses only linearity, positivity, trace preservation and the commutation of
the channel with the polar isometry, the range projection and the pinching
(`Misc/Designs/StrongKDesign/RandomEdge/Exp/Base.lean`).

## Main results

* `Drel_pinch_annChanW_le`: **Step 1** (Eisert eq. (6.9)) for `annChanW`: if the lower sector `(r, r')` satisfies
  `SecLeW … T t` and the `Q`-supported states of the sector `(r + 1, r' + 1)` satisfy `QSecLeW … T t`, then the
  pinched output of every state of the sector `(r + 1, r' + 1)` is within `t`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- `SecLeW` for all states (density from positive definite states). -/
private theorem s1w_secLeW_psd {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {p p' T : ℕ}
    {t : ℝ} (h : SecLeW n q w p p' T t) (α : Type) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    Rqc.Drel (annChanW p p' α w T ρ) (haarCE p p' α (annChanW p p' α w T ρ)) ≤ t :=
  Rqc.le_of_le_on_posDef (f := fun σ => Rqc.Drel (annChanW p p' α w T σ) (haarCE p p' α (annChanW p p' α w T σ)))
    hρ (annW_continuousWithinAt hw0 hw1 T α hρ) continuousWithinAt_const (fun σ hσ hpd => h α σ hσ hpd)

/-- **Eisert Lemma 6.1 for `annChanW`** (transport along an intertwiner). -/
private theorem s1w_Drel_annChanW_le_of_intertwiner {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {p p' r r' : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix (PReg n q p p' × α) (PReg n q r r' × β) ℂ}
    (hA : IsSectorIntertwiner p p' r r' α β A) (T : ℕ) {t : ℝ} (hlow : SecLeW n q w r r' T t)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) (hsupp : Rqc.rangeProj A * ρ = ρ) :
    Rqc.Drel (annChanW p p' α w T ρ) (haarCE p p' α (annChanW p p' α w T ρ)) ≤ t := by
  set J := Rqc.polarIso A with hJ
  set Pr := Rqc.rangeProj A with hPr
  have hJJ : Jᴴ * J = Pr := Rqc.conjTranspose_polarIso_mul_polarIso A
  have hPrh : Prᴴ = Pr := Rqc.conjTranspose_rangeProj A
  have hρh : ρᴴ = ρ := hρ.1.isHermitian.eq
  have hsupp' : ρ * Pr = ρ := by
    have := congrArg conjTranspose hsupp
    rwa [conjTranspose_mul, hPrh, hρh] at this
  set X := annChanW p p' α w T ρ with hX
  set Y := haarCE p p' α X with hY
  have hXps : X.PosSemidef := posSemidef_annChanW p p' α w hw0 T hρ.1
  have hYps : Y.PosSemidef := (isCondExp_haarCE p p' α).posSemidef X hXps
  have hPrX : Pr * X = X := by rw [hX, hPr, rangeProj_mul_annChanW hA, hsupp]
  have hXPr : X * Pr = X := by rw [hX, hPr, annChanW_mul_rangeProj hA, hsupp']
  have hPrY : Pr * Y = Y := by rw [hY, hPr, rangeProj_mul_haarCE hA, ← hPr, hPrX]
  have hiso := Rqc.Drel_conj_of_supp (K := J) hXps.isHermitian hYps.isHermitian (by rw [hJJ, hPrX])
    (by rw [hJJ, hXPr]) (by rw [hJJ, hPrY])
  rw [← hiso, hY, polarIso_haarCE hA, hX, polarIso_annChanW hA]
  have hσ : J * ρ * Jᴴ ∈ Rqc.stateSet (PReg n q r r' × β) := by
    refine ⟨hρ.1.mul_mul_conjTranspose_same J, ?_⟩
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJJ, hsupp]
    exact hρ.2
  exact s1w_secLeW_psd hw0 hw1 hlow β hσ

/-- A positive semidefinite `X` of weight `m = re tr X`: if every normalization `c X` (`c > 0`, trace one)
satisfies `D(Φ^T(cX)‖E Φ^T(cX)) ≤ t`, then `D(Φ^T X‖E Φ^T X) ≤ m t`. -/
private theorem s1w_Drel_annChanW_le_weight {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) {p p' : ℕ} {α : Type}
    [Fintype α] [DecidableEq α] (T : ℕ) {t : ℝ}
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosSemidef)
    (h : ∀ c : ℝ, 0 < c → (c • X).trace.re = 1 →
      Rqc.Drel (annChanW p p' α w T (c • X)) (haarCE p p' α (annChanW p p' α w T (c • X))) ≤ t) :
    Rqc.Drel (annChanW p p' α w T X) (haarCE p p' α (annChanW p p' α w T X)) ≤ X.trace.re * t := by
  have hnn : 0 ≤ X.trace.re := (Complex.le_def.mp hX.trace_nonneg).1
  rcases hnn.eq_or_lt with h0 | hpos
  · have him : X.trace.im = 0 := ((Complex.le_def.mp hX.trace_nonneg).2).symm
    have hX0 : X = 0 := hX.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
    subst hX0
    simp [Rqc.Drel]
  · set m := X.trace.re with hm
    have hc : ((m⁻¹ : ℝ) • X).trace.re = 1 := by
      rw [trace_smul, Complex.smul_re, smul_eq_mul, ← hm, inv_mul_cancel₀ hpos.ne']
    have hΦX : annChanW p p' α w T X = m • annChanW p p' α w T ((m⁻¹ : ℝ) • X) := by
      rw [← LinearMap.map_smul_of_tower, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hherm : (annChanW p p' α w T ((m⁻¹ : ℝ) • X)).IsHermitian :=
      (posSemidef_annChanW p p' α w hw0 T (hX.smul (inv_nonneg.2 hpos.le))).isHermitian
    rw [hΦX, (isCondExp_haarCE p p' α).Drel_smul hherm hpos]
    exact mul_le_mul_of_nonneg_left (h _ (inv_pos.2 hpos) hc) hpos.le

/-- **Step 1 of Eisert's proof of Theorem 2.2 (eq. (6.9)) for `T` i.i.d. gates drawn from `w`.** If the lower sector
`(r, r')` satisfies `SecLeW … T t` and the `Q`-supported states of the sector `(r + 1, r' + 1)` satisfy
`QSecLeW … T t`, then for every state `ρ` of the sector `(r + 1, r' + 1)` the pinched output satisfies
`D(Z Φ^T ρ‖E Z Φ^T ρ) ≤ t`. The `P` part uses Lemma 6.1 (transport along Eisert's `A`). -/
theorem Drel_pinch_annChanW_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {r r' T : ℕ}
    {t : ℝ} (ht : 0 ≤ t) (hlow : SecLeW n q w r r' T t) (hQ : QSecLeW n q w r r' T t) (α : Type) [Fintype α]
    [DecidableEq α] {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    Rqc.Drel (Rqc.pinch (pairProj r r' α) (annChanW (r + 1) (r' + 1) α w T ρ))
      (haarCE (r + 1) (r' + 1) α (Rqc.pinch (pairProj r r' α) (annChanW (r + 1) (r' + 1) α w T ρ))) ≤ t := by
  have _ := ht
  have hA := isSectorIntertwiner_eprIso (n := n) (q := q) r r' α
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  have hEP : haarCE (r + 1) (r' + 1) α (pairProj r r' α) = pairProj (n := n) (q := q) r r' α :=
    haarCE_of_inRepCommutant hPc
  have hPl : ∀ X, pairProj r r' α * annChanW (r + 1) (r' + 1) α w T X =
      annChanW (r + 1) (r' + 1) α w T (pairProj r r' α * X) := fun X => rangeProj_mul_annChanW hA w T X
  have hPr : ∀ X, annChanW (r + 1) (r' + 1) α w T X * pairProj r r' α =
      annChanW (r + 1) (r' + 1) α w T (X * pairProj r r' α) := fun X => annChanW_mul_rangeProj hA w T X
  generalize hPdef : pairProj (n := n) (q := q) r r' α = P at hPh hPP hPc hEP hPl hPr ⊢
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hX0ps : (P * ρ * P).PosSemidef := by
    have := hρ.1.conjTranspose_mul_mul_same P
    rwa [hPh] at this
  have hY0ps : ((1 - P) * ρ * (1 - P)).PosSemidef := by
    have := hρ.1.conjTranspose_mul_mul_same (1 - P)
    rwa [hQh] at this
  have hpin : Rqc.pinch P (annChanW (r + 1) (r' + 1) α w T ρ) =
      annChanW (r + 1) (r' + 1) α w T (P * ρ * P) +
        annChanW (r + 1) (r' + 1) α w T ((1 - P) * ρ * (1 - P)) := by
    rw [pinch_annChanW hPc w T ρ, Rqc.pinch_apply, map_add]
  have hXP1 : P * annChanW (r + 1) (r' + 1) α w T (P * ρ * P) = annChanW (r + 1) (r' + 1) α w T (P * ρ * P) := by
    rw [hPl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
  have hXP2 : annChanW (r + 1) (r' + 1) α w T (P * ρ * P) * P = annChanW (r + 1) (r' + 1) α w T (P * ρ * P) := by
    rw [hPr, Matrix.mul_assoc (P * ρ) P P, hPP]
  have hYP1 : P * annChanW (r + 1) (r' + 1) α w T ((1 - P) * ρ * (1 - P)) = 0 := by
    rw [hPl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.zero_mul, Matrix.zero_mul, map_zero]
  have hYP2 : annChanW (r + 1) (r' + 1) α w T ((1 - P) * ρ * (1 - P)) * P = 0 := by
    rw [hPr, Matrix.mul_assoc ((1 - P) * ρ) (1 - P) P, hQP, Matrix.mul_zero, map_zero]
  rw [hpin, hE.Drel_add_of_proj hPP hEP (posSemidef_annChanW _ _ α w hw0 T hX0ps).isHermitian
    (posSemidef_annChanW _ _ α w hw0 T hY0ps).isHermitian hXP1 hXP2 hYP1 hYP2]
  have htrP : (P * ρ * P).trace = (P * ρ).trace := by
    rw [Matrix.trace_mul_cycle, hPP]
  have htrQ : ((1 - P) * ρ * (1 - P)).trace = ρ.trace - (P * ρ).trace := by
    rw [Matrix.trace_mul_cycle, hQQ, Matrix.sub_mul, Matrix.one_mul, trace_sub]
  have hwsum : (P * ρ * P).trace.re + ((1 - P) * ρ * (1 - P)).trace.re = 1 := by
    rw [htrP, htrQ, Complex.sub_re, hρ.2]
    ring
  -- the `P` block: Lemma 6.1 applied to the normalized block
  have hb1 := s1w_Drel_annChanW_le_weight hw0 T hX0ps (t := t) fun c hc htr1 => by
    have hσ : c • (P * ρ * P) ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := ⟨hX0ps.smul hc.le, htr1⟩
    have hsupp : Rqc.rangeProj (eprIso r r' α) * (c • (P * ρ * P)) = c • (P * ρ * P) := by
      show pairProj r r' α * _ = _
      rw [hPdef, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
    exact s1w_Drel_annChanW_le_of_intertwiner hw0 hw1 hA T hlow hσ hsupp
  -- the `Q` block: the `Q`-sector bound applied to the normalized block
  have hb2 := s1w_Drel_annChanW_le_weight hw0 T hY0ps (t := t) fun c hc htr1 => by
    have hσ : c • ((1 - P) * ρ * (1 - P)) ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
      ⟨hY0ps.smul hc.le, htr1⟩
    have hsupp : (1 - pairProj r r' α) * (c • ((1 - P) * ρ * (1 - P))) = c • ((1 - P) * ρ * (1 - P)) := by
      rw [hPdef, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
    exact hQ α _ hσ hsupp
  calc _ ≤ (P * ρ * P).trace.re * t + ((1 - P) * ρ * (1 - P)).trace.re * t := add_le_add hb1 hb2
    _ = t := by rw [← add_mul, hwsum, one_mul]

end StrongKDesign
