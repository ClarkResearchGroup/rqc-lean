import StrongKDesign.Middle.LocalProj
import StrongKDesign.KCopies.Pairs.PairOperators

/-!
# The local pairing projections of the region bridge are dominated by the pair projectors

Notes `Notes/strong_designs_lattice_rewrite.pdf`, Lemmas 5.1–5.2; wave-5 step 4. `StrongKDesign/Middle/Lemma52.lean`
proves Eisert's Lemma 5.2 for any projector `P` with `P ≤ c Σ_{ij} Ω_{ij,B}` (`PairDominated`). This file supplies that
hypothesis for the local pairing projection `P_B = 1 − regionPairKerProj (regionMixedEquiv B …)` of
`StrongKDesign/Middle/RegionBridge.lean` and `StrongKDesign/Middle/LocalProj.lean`: the region relabelling carries
`pairOp h i j ⊗ 1` to `h Ω_{ij,B}` (`bridgePairCompat_regionEquiv`, an entry computation), so Lemma 5.1 gives
`P_B ≤ α_h⁻¹ Σ_{ij} Ω_{ij,B}` (`pairDominated_localPairProj`).

## Main definitions

* `PairDominated`: the comparison `P ≤ c Σ_{ij} Ω_{ij,B}`;
* `BridgePairCompat`: a region bridge carries `pairOp h i j ⊗ 1` to `h Ω_{ij,B}`.

## Main results

* `pairDominated_of_compat`: Lemma 5.1 through a region bridge;
* `pairOp_apply_iff`: the entries of the pair operator `pairOp d i j`;
* `latPair_apply`, `pairOpSub_apply`: the entries of `Ω_{ij,B}` and of `pairOp h i j ⊗ 1` in the region relabelling;
* **`bridgePairCompat_regionEquiv`**, **`pairDominated_localPairProj`**, `PairDominated.mono`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## A projection dominated by the pair projections -/

section Dominated

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

variable (α) in
/-- **Eisert's Lemma 5.1 in the form used here** (a hypothesis of precise form): the projector `P` (the local pairing
projector `P_B` of the region `B`) satisfies `P ≤ c Σ_{ij} Ω_{ij,B}` in Loewner order. Lemma 5.1 gives it with
`c = 1/α_h`, `α_h = 1 − (p + p' − 2)/h` (see `pairDominated_of_compat`). -/
def PairDominated (B : Finset (Fin n)) (c : ℝ)
    (P : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) : Prop :=
  ((c : ℂ) • (∑ i, ∑ j, latPair (q := q) α B i j) - P).PosSemidef

end Dominated

section CompatDef

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {h : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- **Compatibility of a region bridge with the pair projectors** (a hypothesis of precise form): the relabelling
`e` of the lattice register onto the mixed register `(Idx h p × Idx h p') × β` of the region `B` carries
`pairOp h i j ⊗ 1_β = h Ω_{ij} ⊗ 1` to `h · Ω_{ij,B}`. A bridge built from `(↥B → Fin q) ≃ Fin h` on every copy
(with the complement in `β`) has this property. -/
def BridgePairCompat (B : Finset (Fin n))
    (e : PReg n q (r + 1) (r' + 1) × α ≃ MReg h (r + 1) (r' + 1) β) : Prop :=
  ∀ i j, ((Rqc.Weingarten.pairOp h i j) ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e = (h : ℂ) • latPair α B i j

omit [Fintype α] in
/-- **Eisert's Lemma 5.1 on a region, through a compatible bridge**: `1 − Q_B ≤ α_h⁻¹ Σ_{ij} Ω_{ij,B}`, i.e.
`PairDominated α B α_h⁻¹ (1 − regionPairKerProj e)`. -/
theorem pairDominated_of_compat (hh : 0 < h) (hα : 0 < pairAlpha h (r + 1) (r' + 1))
    {B : Finset (Fin n)} {e : PReg n q (r + 1) (r' + 1) × α ≃ MReg h (r + 1) (r' + 1) β}
    (hc : BridgePairCompat B e) :
    PairDominated α B (pairAlpha h (r + 1) (r' + 1))⁻¹ (1 - regionPairKerProj e) := by
  have h51 := ((pairKerCompl_le_pairSum_div (p := r + 1) (p' := r' + 1) hh hα).kronecker
    (PosSemidef.one (n := β) (R := ℂ))).submatrix e
  unfold PairDominated
  convert h51 using 1
  set a := pairAlpha h (r + 1) (r' + 1)
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hsum : (((a * h)⁻¹ • Rqc.Weingarten.pairSum h (r + 1) (r' + 1)) ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e =
      ((a⁻¹ : ℝ) : ℂ) • ∑ i, ∑ j, latPair (q := q) α B i j := by
    rw [smul_kronecker, Rqc.Weingarten.pairSum, sum_kronecker_right]
    simp_rw [sum_kronecker_right]
    have hsplit : (((a * h)⁻¹ : ℝ) • ∑ i, ∑ j,
        Rqc.Weingarten.pairOp h i j ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e =
        ((a * h)⁻¹ : ℝ) • ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1),
          (Rqc.Weingarten.pairOp h i j ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e := by
      ext x y
      simp [Matrix.sum_apply]
    rw [hsplit]
    unfold BridgePairCompat at hc
    simp_rw [hc, ← Finset.smul_sum]
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  have hone : ((1 - Rqc.Weingarten.pairKerProj h (r + 1) (r' + 1)) ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e =
      1 - regionPairKerProj e := by
    rw [← one_sub_pairKerProjA]
    change (1 : Matrix (MReg h (r + 1) (r' + 1) β) _ ℂ).submatrix e e -
      (pairKerProjA h (r + 1) (r' + 1) β).submatrix e e = _
    rw [submatrix_one_equiv]
    rfl
  rw [Rqc.sub_kronecker']
  change _ = (((a * h)⁻¹ • Rqc.Weingarten.pairSum h (r + 1) (r' + 1)) ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e -
    ((1 - Rqc.Weingarten.pairKerProj h (r + 1) (r' + 1)) ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e
  rw [hsum, hone]

end CompatDef

/-! ## Entries -/

section Entries

/-- The entries of the pair operator: `pairOp d i j (a, b) (a', b') = 1` iff `a i = b j`, `a' i = b' j` and the
other copies agree. -/
theorem pairOp_apply_iff {d p p' : ℕ} (i : Fin p) (j : Fin p') (a a' : Rqc.Weingarten.Idx d p)
    (b b' : Rqc.Weingarten.Idx d p') :
    Rqc.Weingarten.pairOp d i j (a, b) (a', b') =
      if a i = b j ∧ a' i = b' j ∧ (∀ m, m ≠ i → a m = a' m) ∧ (∀ l, l ≠ j → b l = b' l) then 1 else 0 := by
  rw [Rqc.Weingarten.pairOp, Rqc.Weingarten.mixedPermOp_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · have hl := fun m => congrFun h (Sum.inl m)
    have hr := fun l => congrFun h (Sum.inr l)
    refine ⟨?_, ?_, fun m hm => ?_, fun l hl' => ?_⟩
    · have := hr j
      simp only [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inr, Sum.elim_inl] at this
      exact this.symm
    · have := hl i
      simpa only [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inr, Sum.elim_inl] using this
    · have := hl m
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm) (by simp)] at this
      simpa using this.symm
    · have := hr l
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hl')] at this
      simpa using this
  · obtain ⟨h1, h2, h3, h4⟩ := h
    funext t
    rcases t with m | l
    · by_cases hm : m = i
      · subst hm
        simp only [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inr, Sum.elim_inl]
        exact h2
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm) (by simp)]
        simpa using (h3 m hm).symm
    · by_cases hl : l = j
      · subst hl
        simp only [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inr, Sum.elim_inl]
        exact h1.symm
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hl)]
        simpa using h4 l hl

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- The entries of `Ω_{ij,B}`. -/
theorem latPair_apply (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (x x' : PReg n q (r + 1) (r' + 1)) (s s' : α) :
    latPair (q := q) α B i j (x, s) (x', s') =
      if ((∀ t ∈ B, x.1 i t = x.2 j t) ∧ (∀ t ∈ B, x'.1 i t = x'.2 j t)) ∧
          ((∀ t ∉ B, x.1 i t = x'.1 i t) ∧ (∀ t ∉ B, x.2 j t = x'.2 j t)) ∧
          ((Fin.removeNth i x.1 = Fin.removeNth i x'.1 ∧ Fin.removeNth j x.2 = Fin.removeNth j x'.2) ∧ s = s')
        then (Fintype.card ({t // t ∈ B} → Fin q) : ℂ)⁻¹ else 0 := by
  have hB : ∀ u v : Reg n q, ((pairRegionSplit (q := q) B u).1 = (pairRegionSplit B v).1) ↔ ∀ t ∈ B, u t = v t :=
    fun u v => by
      simp only [pairRegionSplit, Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall]
  have hC : ∀ u v : Reg n q, ((pairRegionSplit (q := q) B u).2 = (pairRegionSplit B v).2) ↔ ∀ t ∉ B, u t = v t :=
    fun u v => by
      simp only [pairRegionSplit, Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall]
  simp only [latPair, submatrix_apply, kroneckerMap_apply, pairSplit, Equiv.coe_fn_mk, regionEpr,
    Matrix.smul_apply, Rqc.splitEprOp, Rqc.splitPair, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.prodProdProdComm_apply, Rqc.eprOp_apply, one_apply, Prod.mk.injEq, smul_eq_mul]
  simp only [hB, hC]
  split_ifs <;> simp_all

omit [Fintype α] in
/-- The entries of `pairOp h i j ⊗ 1` in the region relabelling `regionEquiv B φ`. -/
theorem pairOpSub_apply (B : Finset (Fin n)) {h : ℕ} (φ : (↥B → Fin q) ≃ Fin h) (i : Fin (r + 1))
    (j : Fin (r' + 1)) (x x' : PReg n q (r + 1) (r' + 1)) (s s' : α) :
    ((Rqc.Weingarten.pairOp h i j ⊗ₖ
        (1 : Matrix (RegionSpec q B (r + 1) (r' + 1) α) (RegionSpec q B (r + 1) (r' + 1) α) ℂ)).submatrix
        (regionEquiv B φ) (regionEquiv B φ)) (x, s) (x', s') =
      if ((∀ t ∈ B, x.1 i t = x.2 j t) ∧ (∀ t ∈ B, x'.1 i t = x'.2 j t) ∧
          (∀ m, m ≠ i → ∀ t ∈ B, x.1 m t = x'.1 m t) ∧ (∀ l, l ≠ j → ∀ t ∈ B, x.2 l t = x'.2 l t)) ∧
          ((∀ m, ∀ t ∉ B, x.1 m t = x'.1 m t) ∧ (∀ l, ∀ t ∉ B, x.2 l t = x'.2 l t)) ∧ s = s'
        then 1 else 0 := by
  have hB : ∀ u v : Reg n q, φ (restrictB B u) = φ (restrictB B v) ↔ ∀ t ∈ B, u t = v t := fun u v => by
    rw [φ.apply_eq_iff_eq]
    simp only [restrictB, funext_iff, Subtype.forall]
  have hC : ∀ u v : Reg n q, restrictB Bᶜ u = restrictB Bᶜ v ↔ ∀ t ∉ B, u t = v t := fun u v => by
    simp only [restrictB, funext_iff, Subtype.forall, Finset.mem_compl]
  simp only [submatrix_apply, kroneckerMap_apply, regionEquiv_apply, one_apply]
  rw [pairOp_apply_iff, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ?_ rfl rfl
  simp only [Prod.mk.injEq, funext_iff, hB, hC]

end Entries

/-! ## Lemma 5.1 for the local pairing projection -/

section Compat

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Agreement of two configurations, split into the region and its complement. -/
theorem eq_iff_on_off (B : Finset (Fin n)) (u v : Reg n q) : u = v ↔ (∀ t ∈ B, u t = v t) ∧ (∀ t ∉ B, u t = v t) :=
  ⟨fun h => ⟨fun t _ => h ▸ rfl, fun t _ => h ▸ rfl⟩, fun h => funext fun t => by
    by_cases ht : t ∈ B
    · exact h.1 t ht
    · exact h.2 t ht⟩

/-- `removeNth i a = removeNth i a'` iff `a` and `a'` agree away from `i`. -/
theorem removeNth_eq_iff {m : ℕ} {γ : Type*} (i : Fin (m + 1)) (a a' : Fin (m + 1) → γ) :
    Fin.removeNth i a = Fin.removeNth i a' ↔ ∀ k, k ≠ i → a k = a' k := by
  constructor
  · intro h k hk
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
    exact congrFun h k'
  · intro h
    funext k'
    exact h _ (Fin.succAbove_ne i k')

omit [Fintype α] in
/-- **The region relabelling is compatible with the pair projectors**: `pairOp h i j ⊗ 1 = h Ω_{ij,B}` in
`regionEquiv B φ`, whenever `h` is the number of configurations of `B`. -/
theorem bridgePairCompat_regionEquiv (B : Finset (Fin n)) {h : ℕ} (hh : 0 < h) (φ : (↥B → Fin q) ≃ Fin h) :
    BridgePairCompat (r := r) (r' := r') (α := α) B (regionEquiv B φ) := by
  intro i j
  have hcard : (h : ℂ) * (Fintype.card ({t // t ∈ B} → Fin q) : ℂ)⁻¹ = 1 := by
    have e : Fintype.card ({t // t ∈ B} → Fin q) = h := by
      rw [← Fintype.card_fin h]; exact Fintype.card_congr φ
    rw [e]
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  ext ⟨x, s⟩ ⟨x', s'⟩
  rw [pairOpSub_apply, Matrix.smul_apply, latPair_apply, smul_eq_mul, mul_ite, hcard, mul_zero]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩, h7⟩
    refine ⟨⟨h1, h2⟩, ⟨h5 i, h6 j⟩, ⟨?_, ?_⟩, h7⟩
    · rw [removeNth_eq_iff]
      intro m hm
      exact (eq_iff_on_off B _ _).2 ⟨h3 m hm, h5 m⟩
    · rw [removeNth_eq_iff]
      intro l hl
      exact (eq_iff_on_off B _ _).2 ⟨h4 l hl, h6 l⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h5, h6⟩, ⟨h3, h4⟩, h7⟩
    rw [removeNth_eq_iff] at h3 h4
    refine ⟨⟨h1, h2, fun m hm => ((eq_iff_on_off B _ _).1 (h3 m hm)).1,
      fun l hl => ((eq_iff_on_off B _ _).1 (h4 l hl)).1⟩, ⟨fun m => ?_, fun l => ?_⟩, h7⟩
    · by_cases hm : m = i
      · subst hm; exact h5
      · exact ((eq_iff_on_off B _ _).1 (h3 m hm)).2
    · by_cases hl : l = j
      · subst hl; exact h6
      · exact ((eq_iff_on_off B _ _).1 (h4 l hl)).2

/-- `PairDominated` is monotone in the constant. -/
theorem PairDominated.mono (hq : 1 ≤ q) {B : Finset (Fin n)} {c c' : ℝ}
    {P : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (h : PairDominated α B c P) (hcc : c ≤ c') : PairDominated α B c' P := by
  unfold PairDominated at h ⊢
  have hS : (∑ i, ∑ j, latPair (q := q) (r := r) (r' := r') α B i j : Matrix _ _ ℂ).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun j _ => posSemidef_latPair α hq B i j
  have e : (c' : ℂ) • (∑ i, ∑ j, latPair (q := q) (r := r) (r' := r') α B i j) - P =
      ((c : ℂ) • (∑ i, ∑ j, latPair (q := q) (r := r) (r' := r') α B i j) - P) +
        (((c' - c : ℝ) : ℂ) • ∑ i, ∑ j, latPair (q := q) (r := r) (r' := r') α B i j) := by
    push_cast
    rw [sub_smul]
    abel
  rw [e]
  exact h.add (hS.smul (Complex.zero_le_real.2 (by linarith)))

/-- **Lemma 5.1 for the local pairing projection** `P_B = localPairProj B (r + 1) (r' + 1) α`:
`P_B ≤ α_h⁻¹ Σ_{ij} Ω_{ij,B}`, `h = q^{|B|}`, `α_h = pairAlpha h (r + 1) (r' + 1) > 0`. -/
theorem pairDominated_localPairProj (hq : 1 ≤ q) (B : Finset (Fin n))
    (hα : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1)) :
    PairDominated α B (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹
      (localPairProj (q := q) B (r + 1) (r' + 1) α) :=
  pairDominated_of_compat (pow_pos (by omega) _) hα
    (bridgePairCompat_regionEquiv B (pow_pos (by omega) _) (regionFinEquiv B))

end Compat

end StrongKDesign

end
