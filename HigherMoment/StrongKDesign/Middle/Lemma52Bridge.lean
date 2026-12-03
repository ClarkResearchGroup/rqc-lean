import StrongKDesign.Middle.Lemma52
import StrongKDesign.Middle.LocalProj

/-!
# Lemma 5.2 for the local pairing projections of the region bridge

Notes `Notes/strong_designs_lattice_rewrite.pdf`, Lemmas 5.1–5.2; wave-5 step 4. `StrongKDesign/Middle/Lemma52.lean`
proves Eisert's Lemma 5.2 for any projector `P` with `P ≤ c Σ_{ij} Ω_{ij,B}` (`PairDominated`). This file supplies that
hypothesis for the local pairing projection `P_B = 1 − regionPairKerProj (regionMixedEquiv B …)` of
`StrongKDesign/Middle/RegionBridge.lean` and `StrongKDesign/Middle/LocalProj.lean`: the region relabelling carries
`pairOp h i j ⊗ 1` to `h Ω_{ij,B}` (`bridgePairCompat_regionMixedEquiv`, an entry computation), so Lemma 5.1 gives
`P_B ≤ α_h⁻¹ Σ_{ij} Ω_{ij,B}` (`pairDominated_localPairProj`).

## Main results

* `pairOp_apply_iff`: the entries of the pair operator `pairOp d i j`;
* `latPair_apply`, `pairOpSub_apply`: the entries of `Ω_{ij,B}` and of `pairOp h i j ⊗ 1` in the region relabelling;
* **`bridgePairCompat_regionMixedEquiv`**, **`pairDominated_localPairProj`**, `PairDominated.mono`;
* **`pairWeightLe_of_parErrLe`**, **`pairWeightLe_of_mErrLe`**: the hypothesis `PairWeightLe` of `LocalProj.lean`
  (Lemma 5.2 in hypothesis form) from the `(1,1)` error of the prefix, with
  `τ = α_h⁻¹ (r + 1)(r' + 1)(h⁻² + η)`, `h = q^{|B|}`;
* **`pairWeightLe_coherence`**, **`mixedInputs_coherence_etaMid`**: the field `coherence` of
  `MixedInputs L D q k Δ (etaMid L D q k)` (with `coherence_of_pairWeightLe`, `LocalProj.lean`);
* **`qsector_weight_le_regions`**: the hypothesis `hw` of `Drel_brickState_le_qsector_regions` (`RegionBridge.lean`)
  for the input `chanList W ρ₀`, `ρ₀` supported on the global `Q`, with `w = (k²/2)(q^{-4ℓ} + η)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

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
    (hα : 0 < Rqc.Weingarten.pairAlpha (q ^ B.card) (r + 1) (r' + 1)) :
    PairDominated α B (Rqc.Weingarten.pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹
      (localPairProj (q := q) B (r + 1) (r' + 1) α) :=
  pairDominated_of_compat (pow_pos (by omega) _) hα
    (bridgePairCompat_regionEquiv B (pow_pos (by omega) _) (regionFinEquiv B))

end Compat

/-! ## `PairWeightLe` and the weight hypothesis of Prop 5.4 -/

section Weight

variable {n q r r' : ℕ}

/-- **Eisert's Lemma 5.2 in the hypothesis form `PairWeightLe` of `LocalProj.lean`.** If the schedule `S` has
`(1,1)` error at most `η` and `α_h > 0` (`h = q^{|B|}`), then
`PairWeightLe n q r r' B (List.ofFn S) (α_h⁻¹ (r + 1)(r' + 1)(h⁻² + η))`. -/
theorem pairWeightLe_of_parErrLe (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) {a : ℕ} (S : Fin a → Edge n)
    {η : ℝ} (hS : ParErrLe (lawAvg (q := q) S) 1 1 η)
    (hα : 0 < Rqc.Weingarten.pairAlpha (q ^ B.card) (r + 1) (r' + 1)) :
    PairWeightLe n q r r' B (List.ofFn S) ((Rqc.Weingarten.pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ *
      (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η))) := by
  intro α _ _ ρ hρ hQ
  exact proj_weight_le_of_Q hq hn B S hS (inv_nonneg.2 hα.le)
    (pairDominated_localPairProj (α := α) (by omega) B hα) hρ hQ

/-- **Eisert's Lemma 5.2 after the prefix `W` and `s` sweeps**, in the form `PairWeightLe` for the edge list
`List.ofFn W ++ brickwork L D (2 D s) σ` of `MixedInputs`. -/
theorem pairWeightLe_of_mErrLe {L D : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ L ^ D) (B : Finset (Fin (L ^ D))) {a : ℕ}
    (W : Fin a → Edge (L ^ D)) {η : ℝ} (hW : MErrLe (q := q) W η) (σ : ℕ → Fin D × Fin 2) (s : ℕ)
    (hα : 0 < Rqc.Weingarten.pairAlpha (q ^ B.card) (r + 1) (r' + 1)) :
    PairWeightLe (L ^ D) q r r' B (List.ofFn W ++ brickwork L D (2 * D * s) σ)
      ((Rqc.Weingarten.pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ *
        (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η))) := by
  have e : List.ofFn W ++ brickwork L D (2 * D * s) σ =
      List.ofFn (cat W (brickwork L D (2 * D * s) σ).get) := by
    rw [List.ofFn_fin_append, List.ofFn_get]
  rw [e]
  exact pairWeightLe_of_parErrLe hq hn B _ (mErrLe_cat_right W _ hW).1 hα

variable {L D k : ℕ} {θ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

/-- **The hypothesis `hw` of `Drel_brickState_le_qsector_regions` from Lemma 5.2.** For `(r + 1) + (r' + 1) ≤ k`,
a prefix `W` with `m(ν_W) ≤ η`, `η ≥ 0`, and a state `ρ₀` supported on the global `Q`: for every number `s` of
sweeps and every block `B_i = blockSites L D ℓ i` (`ℓ = midEll L D q k θ`),
`re tr((1 − Q_{B_i}) ρ_s) ≤ (k²/2)(q^{-4ℓ} + η)`, where `Q_{B_i} = regionPairKerProj (regionMixedEquiv B_i …)` and
`ρ_s = brickState … (chanList W ρ₀) s`. With `η ≤ eta2 L D q k θ` (e.g. `η = etaMid`) this `w` satisfies `hwt`
(`weight_const_le_midTmin`). -/
theorem qsector_weight_le_regions (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hpk : r + 1 + (r' + 1) ≤ k) {a : ℕ} (W : Fin a → Edge (L ^ D)) {η : ℝ} (hη0 : 0 ≤ η)
    (hW : MErrLe (q := q) W η) (σ : ℕ → Fin D × Fin 2)
    {ρ₀ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := L ^ D) (q := q) r r' α) * ρ₀ = ρ₀) (s : ℕ)
    (i : Fin (L ^ D / midEll L D q k θ - 1)) :
    ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i) (r + 1) (r' + 1) α)) *
      brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀) s).trace.re ≤
      (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + η) := by
  refine qsector_weight_le (P := fun i' => 1 - regionPairKerProj
    (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i') (r + 1) (r' + 1) α))
    hq hk hL hD hθ hθ2 hpk W hη0 hW σ (fun i' => ?_) hρ₀ hQ s i
  -- `α_h ≥ 1/2` on every block
  have hℓ : 1 ≤ midEll L D q k θ := one_le_midEll hq hk hL hD hθ hθ2
  have hi : (i' : ℕ) + 1 < L ^ D / midEll L D q k θ := by have := i'.2; omega
  have hcard := (card_blockSites (L := L) (D := D) hℓ hi).1
  have h2k : 2 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ midEll L D q k θ := two_mul_sq_le_pow_midEll hq hk hL hD hθ hθ2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hpow : (q : ℝ) ^ midEll L D q k θ ≤ (q : ℝ) ^ (blockSites L D (midEll L D q k θ) i').card :=
    pow_le_pow_right₀ hq1 (by omega)
  have hhb : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (blockSites L D (midEll L D q k θ) i').card := by
    have hk2 : (2 * ((r + 1) + (r' + 1)) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
      have : ((r + 1 + (r' + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
      have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      push_cast at this
      linarith
    exact_mod_cast hk2.trans (h2k.trans hpow)
  have hαh := pairAlpha_ge_half hhb
  have hα0 : 0 < Rqc.Weingarten.pairAlpha (q ^ (blockSites L D (midEll L D q k θ) i').card) (r + 1) (r' + 1) := by
    linarith
  have hinv : (Rqc.Weingarten.pairAlpha (q ^ (blockSites L D (midEll L D q k θ) i').card) (r + 1) (r' + 1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hα0 (by norm_num)]; linarith
  exact (pairDominated_localPairProj (α := α) (by omega) _ hα0).mono (by omega) hinv

end Weight

/-! ## The field `coherence` of `MixedInputs` -/

section Coherence

variable {L D q k : ℕ} {Δ : ℝ}

/-- **Lemma 5.2 for the coherence block**, in the form required by `coherence_of_pairWeightLe`
(`LocalProj.lean`): for the prefix accuracy `η = etaMid L D q k`, the local pairing weight of the block of the first
`2 midEll` snake positions is at most `midTmin k θ² / 4` after `W ++ brickwork`. -/
theorem pairWeightLe_coherence :
    1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
      ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)),
      MErrLe (q := q) W (etaMid L D q k θ) →
      ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
        PairWeightLe (L ^ D) q r r' (pathSites L D 0 (2 * midEll L D q k θ))
          (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ ^ 2 / 4) := by
  intro hD hL hq θ hθ hθ2 hn σ _ a W hW r r' hrk s _
  have hk : 1 ≤ k := by omega
  have hn1 : 1 ≤ L ^ D := Nat.one_le_pow _ _ (by omega)
  have hcard : (pathSites L D 0 (2 * midEll L D q k θ)).card = 2 * midEll L D q k θ := by
    rw [card_pathSites hn]; omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have h2k : 2 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ midEll L D q k θ := two_mul_sq_le_pow_midEll hq hk hL hD hθ hθ2
  have hpow : (q : ℝ) ^ midEll L D q k θ ≤ (q : ℝ) ^ (pathSites L D 0 (2 * midEll L D q k θ)).card := by
    rw [hcard]; exact pow_le_pow_right₀ hq1 (by omega)
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  have hhb : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (pathSites L D 0 (2 * midEll L D q k θ)).card := by
    have hk2 : (2 * ((r + 1) + (r' + 1)) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
      have : ((r + 1 + (r' + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
      have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      push_cast at this
      linarith
    exact_mod_cast hk2.trans (h2k.trans hpow)
  have hαh := pairAlpha_ge_half hhb
  have hα0 : 0 < Rqc.Weingarten.pairAlpha (q ^ (pathSites L D 0 (2 * midEll L D q k θ)).card) (r + 1) (r' + 1) := by
    linarith
  refine (pairWeightLe_of_mErrLe hq hn1 _ W hW σ s hα0).mono ?_
  have hinv : (Rqc.Weingarten.pairAlpha (q ^ (pathSites L D 0 (2 * midEll L D q k θ)).card) (r + 1) (r' + 1))⁻¹
      ≤ 2 := by
    rw [inv_le_comm₀ hα0 (by norm_num)]; linarith
  have hη0 : 0 ≤ etaMid L D q k θ := (etaMid_pos hq hk hL hθ).le
  have hsq : ((q : ℝ) ^ (pathSites L D 0 (2 * midEll L D q k θ)).card) ^ 2 = ((q : ℝ) ^ midEll L D q k θ) ^ 4 := by
    rw [hcard, ← pow_mul, ← pow_mul]; ring_nf
  rw [hsq]
  have hpairs := two_mul_pairs_le (k := k) hpk
  have hnn : 0 ≤ ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ) := by
    positivity
  calc (Rqc.Weingarten.pairAlpha (q ^ (pathSites L D 0 (2 * midEll L D q k θ)).card) (r + 1) (r' + 1))⁻¹ *
        (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ))
      ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ)) :=
        mul_le_mul_of_nonneg_right hinv hnn
    _ = 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ) := by
        ring
    _ ≤ (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ) :=
        mul_le_mul_of_nonneg_right hpairs (by positivity)
    _ ≤ midTmin k θ ^ 2 / 4 := coh_const_le hq hk hL hD hθ hθ2

/-- **The field `coherence` of `MixedInputs L D q k Δ (etaMid L D q k)`**, from Eisert Lemma 5.2
(`pairWeightLe_coherence`) and Lemma 6.2 (`coherence_of_pairWeightLe`). -/
theorem mixedInputs_coherence_etaMid :
    1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
      ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)),
      MErrLe (q := q) W (etaMid L D q k θ) →
      ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
        CohLe L D q r r' (2 * midEll L D q k θ) (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ) :=
  coherence_of_pairWeightLe (etaMid L D q k) pairWeightLe_coherence

end Coherence

end StrongKDesign

end
