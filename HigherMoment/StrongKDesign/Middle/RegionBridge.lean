import RqcLean.Channel.PullTwirl
import StrongKDesign.Middle.QSector

/-!
# The region bridge: the region twirl as a mixed twirl

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P8/P9 (wave 5, step 1); Eisert notes
(`Notes/strong_designs_lattice_rewrite.pdf`) §5. For a region `B` of the lattice register `Reg n q`, this file
constructs the relabelling

  `regionEquiv B φ : PReg n q p p' × α ≃ MReg h p p' (RegionSpec q B p p' α)`

from a numbering `φ : (↥B → Fin q) ≃ Fin h` of the configurations of `B` and the region/outside split
`regionSplit B : Reg n q ≃ (↥B → Fin q) × (↥Bᶜ → Fin q)`: each of the `p` forward and `p'` conjugate copies is cut
into its `B` part (numbered by `φ`) and its outside part, and the outside parts of all copies go, together with the
reference `α`, into the spectator `RegionSpec q B p p' α = ((Fin p → (↥Bᶜ → Fin q)) × (Fin p' → (↥Bᶜ → Fin q))) × α`.
Under this relabelling, `R(u on B) ⊗ 1_α` is `(ũ^{⊗p} ⊗ conj ũ^{⊗p'}) ⊗ 1` with `ũ = reindex φ φ u`, so the two
representations have the same range of matrices and the twirls agree (`Rqc.groupTwirl_eq_of_range`): no transport
of Haar measure is needed.

## Main definitions

* `regionSplit B`, `RegionSpec q B p p' α`, `regionEquiv B φ`;
* `regionFinEquiv B : (↥B → Fin q) ≃ Fin (q ^ B.card)` and `regionMixedEquiv B p p' α := regionEquiv B
  (regionFinEquiv B)`, the bridge with the block dimension `h = q^{|B|}` used by `QSector.lean`.

## Main results

* `parRep_embedRegion_kron_one`: the matrix identity behind the bridge;
* **`regionMixedBridge_regionEquiv`**: `RegionMixedBridge p p' α B h (RegionSpec q B p p' α) (regionEquiv B φ)`,
  i.e. `regionCE p p' α B = pullMap (regionEquiv B φ) (mixedCE h p p' _)`, for every numbering `φ`;
* **`regionMixedBridge`**: the same for `regionMixedEquiv`, with `h = q ^ B.card` (this discharges the hypotheses
  `hbr₀` (with `B = univ`, `h₀ = q ^ n`) and `hbr` of `QSector.lean`);
* **`Drel_brickState_le_qsector_regions`**: Eisert Prop 5.4 with explicit constants
  (`Drel_brickState_le_qsector_explicit`) with the region bridges discharged. It keeps the hypotheses `IndepGlue`
  and the trajectory weight bound (Lemma 5.2), now stated for the concrete maps `regionIndepCE (regionMixedEquiv …)`
  and projectors `regionPairKerProj (regionMixedEquiv …)`.

Throughout, `Δ` bounds the path gap for paths of ALL lengths (`PathGapGe q k Δ`), not just long ones. The sweep
constant `midPsweep` (inside `midNord`) is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the
quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS`
for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## The region/outside split of the register -/

section Split

variable (B : Finset (Fin n))

/-- A configuration of the register is a configuration of the region `B` and one of its complement. -/
def regionSplit : StrongDesign.Reg n q ≃ (↥B → Fin q) × (↥Bᶜ → Fin q) where
  toFun x := (restrictB B x, restrictB Bᶜ x)
  invFun t k := if h : k ∈ B then t.1 ⟨k, h⟩ else t.2 ⟨k, Finset.mem_compl.2 h⟩
  left_inv x := by
    funext k
    by_cases h : k ∈ B
    · simp [h, restrictB]
    · simp [h, restrictB]
  right_inv t := by
    obtain ⟨a, o⟩ := t
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [restrictB, i.2]
    · have hi : (i : Fin n) ∉ B := Finset.mem_compl.1 i.2
      simp [restrictB, hi]

theorem regionSplit_apply (x : StrongDesign.Reg n q) : regionSplit B x = (restrictB B x, restrictB Bᶜ x) := rfl

theorem regionSplit_symm_restrictB (x : StrongDesign.Reg n q) :
    (regionSplit B).symm (restrictB B x, restrictB Bᶜ x) = x :=
  (regionSplit B).symm_apply_apply x

theorem restrictB_regionSplit_symm (t : (↥B → Fin q) × (↥Bᶜ → Fin q)) :
    restrictB B ((regionSplit B).symm t) = t.1 :=
  congrArg Prod.fst ((regionSplit B).apply_symm_apply t)

theorem restrictB_compl_regionSplit_symm (t : (↥B → Fin q) × (↥Bᶜ → Fin q)) :
    restrictB Bᶜ ((regionSplit B).symm t) = t.2 :=
  congrArg Prod.snd ((regionSplit B).apply_symm_apply t)

end Split

/-! ## The relabelling of the parallel register -/

section Equiv

/-- The spectator of the region bridge: the outside parts of the `p` forward and `p'` conjugate copies, and the
reference `α`. -/
abbrev RegionSpec (q : ℕ) (B : Finset (Fin n)) (p p' : ℕ) (α : Type*) :=
  ((Fin p → (↥Bᶜ → Fin q)) × (Fin p' → (↥Bᶜ → Fin q))) × α

instance instDecidableEqRegionSpec (q : ℕ) (B : Finset (Fin n)) (p p' : ℕ) (α : Type*) [DecidableEq α] :
    DecidableEq (RegionSpec q B p p' α) :=
  inferInstanceAs (DecidableEq (((Fin p → (↥Bᶜ → Fin q)) × (Fin p' → (↥Bᶜ → Fin q))) × α))

instance instNonemptyRegionSpec (q : ℕ) [NeZero q] (B : Finset (Fin n)) (p p' : ℕ) (α : Type*) [Nonempty α] :
    Nonempty (RegionSpec q B p p' α) :=
  inferInstanceAs (Nonempty (((Fin p → (↥Bᶜ → Fin q)) × (Fin p' → (↥Bᶜ → Fin q))) × α))

variable (B : Finset (Fin n)) {h : ℕ} {p p' : ℕ} {α : Type*}

/-- **The region relabelling**: each copy is cut into its `B` part (numbered by `φ`) and its outside part; the
outside parts and the reference form the spectator. -/
def regionEquiv (φ : (↥B → Fin q) ≃ Fin h) : PReg n q p p' × α ≃ MReg h p p' (RegionSpec q B p p' α) where
  toFun X := ((fun i => φ (restrictB B (X.1.1 i)), fun j => φ (restrictB B (X.1.2 j))),
    ((fun i => restrictB Bᶜ (X.1.1 i), fun j => restrictB Bᶜ (X.1.2 j)), X.2))
  invFun Y := ((fun i => (regionSplit B).symm (φ.symm (Y.1.1 i), Y.2.1.1 i),
    fun j => (regionSplit B).symm (φ.symm (Y.1.2 j), Y.2.1.2 j)), Y.2.2)
  left_inv X := by
    obtain ⟨⟨x₁, x₂⟩, a⟩ := X
    simp only [Equiv.symm_apply_apply, regionSplit_symm_restrictB]
  right_inv Y := by
    obtain ⟨⟨y₁, y₂⟩, ⟨o₁, o₂⟩, b⟩ := Y
    simp only [restrictB_regionSplit_symm, restrictB_compl_regionSplit_symm, Equiv.apply_symm_apply]

theorem regionEquiv_apply (φ : (↥B → Fin q) ≃ Fin h) (X : PReg n q p p' × α) :
    regionEquiv B φ X = ((fun i => φ (restrictB B (X.1.1 i)), fun j => φ (restrictB B (X.1.2 j))),
      ((fun i => restrictB Bᶜ (X.1.1 i), fun j => restrictB Bᶜ (X.1.2 j)), X.2)) := rfl

/-- The numbering of the configurations of `B` used for the block dimension `h = q^{|B|}`. -/
def regionFinEquiv : (↥B → Fin q) ≃ Fin (q ^ B.card) :=
  Fintype.equivFinOfCardEq (by simp)

variable (p p' α) in
/-- The region relabelling with the block dimension `h = q^{|B|}`. -/
def regionMixedEquiv : PReg n q p p' × α ≃ MReg (q ^ B.card) p p' (RegionSpec q B p p' α) :=
  regionEquiv B (regionFinEquiv B)

end Equiv

/-! ## The bridge -/

section Bridge

variable (B : Finset (Fin n)) {h : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- **The matrix identity behind the bridge**: in the region relabelling, `R(u on B) ⊗ 1_α` is
`(ũ^{⊗p} ⊗ conj ũ^{⊗p'}) ⊗ 1`, `ũ = reindex φ φ u`. -/
theorem parRep_embedRegion_kron_one (φ : (↥B → Fin q) ≃ Fin h) (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) :
    parRep p p' (embedRegion B u) ⊗ₖ (1 : Matrix α α ℂ) =
      ((tpow p (Matrix.reindex φ φ u) ⊗ₖ (tpow p' (Matrix.reindex φ φ u)).map (starRingEnd ℂ)) ⊗ₖ
        (1 : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ)).submatrix
        (regionEquiv B φ) (regionEquiv B φ) := by
  ext ⟨⟨x₁, x₂⟩, a⟩ ⟨⟨y₁, y₂⟩, b⟩
  have hO : (((fun i => restrictB Bᶜ (x₁ i), fun j => restrictB Bᶜ (x₂ j)), a) :
        RegionSpec q B p p' α) = ((fun i => restrictB Bᶜ (y₁ i), fun j => restrictB Bᶜ (y₂ j)), b) ↔
      ((∀ i, AgreeOff B (x₁ i) (y₁ i)) ∧ ∀ j, AgreeOff B (x₂ j) (y₂ j)) ∧ a = b := by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨fun i => agreeOff_iff_compl.2 (congrFun h1 i), fun j => agreeOff_iff_compl.2 (congrFun h2 j)⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨funext fun i => agreeOff_iff_compl.1 (h1 i), funext fun j => agreeOff_iff_compl.1 (h2 j)⟩, h3⟩
  rw [Matrix.submatrix_apply, regionEquiv_apply, regionEquiv_apply]
  simp only [kroneckerMap_apply, parRep, Matrix.of_apply, embedRegion, tpow_apply, Matrix.map_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, map_prod, Matrix.one_apply]
  by_cases hA : (∀ i, AgreeOff B (x₁ i) (y₁ i)) ∧ ∀ j, AgreeOff B (x₂ j) (y₂ j)
  · have e1 : ∏ i, (if AgreeOff B (x₁ i) (y₁ i) then u (restrictB B (x₁ i)) (restrictB B (y₁ i)) else 0) =
        ∏ i, u (restrictB B (x₁ i)) (restrictB B (y₁ i)) :=
      Finset.prod_congr rfl fun i _ => ite_eq_left (hA.1 i)
    have e2 : ∏ j, star (if AgreeOff B (x₂ j) (y₂ j) then u (restrictB B (x₂ j)) (restrictB B (y₂ j)) else 0) =
        ∏ j, starRingEnd ℂ (u (restrictB B (x₂ j)) (restrictB B (y₂ j))) :=
      Finset.prod_congr rfl fun j _ => by rw [ite_eq_left (hA.2 j)]; rfl
    rw [e1, e2]
    by_cases hab : a = b
    · rw [ite_eq_left hab, ite_eq_left (hO.2 ⟨hA, hab⟩)]
    · rw [ite_eq_right hab, ite_eq_right fun h' => hab (hO.1 h').2, mul_zero]
  · rw [ite_eq_right fun h' => hA (hO.1 h').1, mul_zero]
    simp only [not_and_or, not_forall] at hA
    rcases hA with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ite_eq_right hj, star_zero]), mul_zero, zero_mul]

/-- **The region bridge**: for every numbering `φ : (↥B → Fin q) ≃ Fin h` of the configurations of `B`, the region
twirl is the mixed twirl in the region relabelling,
`regionCE p p' α B = pullMap (regionEquiv B φ) (mixedCE h p p' (RegionSpec q B p p' α))`. -/
theorem regionMixedBridge_regionEquiv (φ : (↥B → Fin q) ≃ Fin h) :
    RegionMixedBridge p p' α B h (RegionSpec q B p p' α) (regionEquiv B φ) := by
  unfold RegionMixedBridge
  rw [mixedCE, pullMap_groupTwirl]
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range _ _ ?_ ?_ X
  · intro u
    refine ⟨⟨Matrix.reindex φ φ (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ), Rqc.reindex_mem_unitary φ u.2⟩, ?_⟩
    show parRep p p' (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) = _
    rw [coe_pullRep, coe_mixedRepA]
    exact parRep_embedRegion_kron_one B p p' α φ _
  · intro V
    refine ⟨⟨Matrix.reindex φ.symm φ.symm (V : Matrix (Fin h) (Fin h) ℂ), Rqc.reindex_mem_unitary φ.symm V.2⟩, ?_⟩
    show _ = parRep p p' (embedRegion B (Matrix.reindex φ.symm φ.symm (V : Matrix (Fin h) (Fin h) ℂ))) ⊗ₖ
      (1 : Matrix α α ℂ)
    have hre : Matrix.reindex φ φ (Matrix.reindex φ.symm φ.symm (V : Matrix (Fin h) (Fin h) ℂ)) = V := by
      ext i j
      simp
    rw [coe_pullRep, coe_mixedRepA, parRep_embedRegion_kron_one B p p' α φ, hre]

/-- **The region bridge with block dimension `h = q^{|B|}`** (discharges `RegionMixedBridge` in `QSector.lean`,
for the blocks and, with `B = univ`, for the whole lattice). -/
theorem regionMixedBridge :
    RegionMixedBridge p p' α B (q ^ B.card) (RegionSpec q B p p' α) (regionMixedEquiv (q := q) B p p' α) :=
  regionMixedBridge_regionEquiv B p p' α (regionFinEquiv B)

end Bridge

/-! ## Prop 5.4 with the region bridges discharged -/

section Explicit

variable {L D q k : ℕ} {Δ θ : ℝ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- A state (trace one) of `PReg n q p p' × α` forces the reference `α` to be nonempty. -/
theorem nonempty_of_trace_re_eq_one {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (htr : ρ.trace.re = 1) : Nonempty α := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h0 : ρ.trace = 0 := by simp [Matrix.trace]
  rw [h0] at htr
  simp at htr

/-- **Eisert Prop 5.4 with explicit constants, region bridges discharged.** As
`Drel_brickState_le_qsector_explicit`, with the region bridges `e₀ = regionMixedEquiv univ` (whole lattice) and
`e i = regionMixedEquiv (blockSites L D ℓ i)` (blocks, `h_i = q^{|B_i|}`), `ℓ = midEll L D q k θ`. Remaining
hypotheses: the gluing `IndepGlue` of the independent twirls `regionIndepCE (regionMixedEquiv …)` with error
`0 ≤ β ≤ midTmin/8`, and the pairing weights `re tr((1 − Q_{B_i}) ρ_{s+1}) ≤ w` along the trajectory (Eisert
Lemma 5.2), `Q_{B_i} = regionPairKerProj (regionMixedEquiv (blockSites L D ℓ i))`, with
`96 k n log q · w ≤ midTmin k θ`. Then `D(ρ_N‖E ρ_N) ≤ midTmin k θ` for `N ≥ midNord L D q k Δ θ`.
`Δ` bounds the path gap for paths of ALL lengths. The sweep constant `midPsweep` (inside `midNord`) is
`4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's
metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem Drel_brickState_le_qsector_regions (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k)
    {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {β w : ℝ}
    (hglue : IndepGlue p p' α L D q (midEll L D q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin (L ^ D))) p p' α))
      (fun i => regionIndepCE (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i) p p' α)) β)
    (hβ0 : 0 ≤ β) (hβ : β ≤ midTmin k θ / 8) (hw0 : 0 ≤ w)
    (hwt : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * w ≤ midTmin k θ)
    {N : ℕ} (hN : midNord L D q k Δ θ ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hw : ∀ s < N, ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i) p p' α)) *
        brickState p p' α σ ρ (s + 1)).trace.re ≤ w) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ midTmin k θ := by
  have : Nonempty α := nonempty_of_trace_re_eq_one htr
  have : NeZero q := ⟨by omega⟩
  exact Drel_brickState_le_qsector_explicit hq hk hL hD hθ hθ2 hΔ hgap hp hp' hpk hσ
    (regionMixedBridge _ p p' α) (fun i => regionMixedBridge _ p p' α) hglue hβ0 hβ hw0 hwt hN hρ htr hw

end Explicit

end StrongKDesign

end
