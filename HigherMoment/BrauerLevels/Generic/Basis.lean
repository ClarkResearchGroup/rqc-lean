import Mathlib
import BrauerLevels.Generic.Dual

/-!
# Theorem 4.1 (d)–(g): the stratified basis (note §4, L245–275)

Proofs for `BrauerLevels/Generic/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.
`T = (configTower q hq).top t`, all spaces inside `permSpan q t`, and `t ≤ qₓ` for every site (except in
(g)).

Main results:

* (d) `genericY : GenericY` (L245–248, L264–266). The inclusion `Y_π ⊆ (𝒮_π ∩ T) ⊖ (U_π ∩ T)` is the
  note's; for the reverse inclusion we do not count dimensions as the note does (L260–262), but expand
  `v ∈ (𝒮_π ∩ T) ⊖ (U_π ∩ T)` as `∑_c ⟨[c], v⟩ P_π c*` and show that only the terms with `c ∈ R`,
  `π(c) = π` survive: `⟨[c], v⟩ = 0` for `c ∉ R` (as `v ∈ T`) and for `π(c) > π` (as
  `⟨[c], v⟩ = ⟨P_T [c], v⟩` and `P_T [c] ∈ U_π ∩ T`, Prop. split (a)).
* (e) `genericSum : GenericSum`, `genericBasisBeta : GenericBasisBeta` (L249, L267–268): downward induction
  on `π` (the lattice of partitions is finite) with `𝒮_π ∩ T = (U_π ∩ T) ⊕ Y_π` and `SplitSupInf`; then
  `{β_c : c ∈ R}` spans `T` and has `|R| = dim T` elements (Theorem 4.1 (a)), so it is independent, which
  gives the independence of the `Y_π`.
* (f) `genericKernel : GenericKernel` (L250, L270): `U_{0̂} = W` (`UEqSpan`, `WEqSpan`), `P_{0̂} = id`.
* (g) `genericEquivariance : GenericEquivariance` (L251, L272): `G_t` is invariant under
  `c ↦ g c h⁻¹`, hence so is `G_t⁻¹` (`Matrix.inv_submatrix_equiv`); holds for every `q`.
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ} {q : Fin N → ℕ} {t : ℕ}

/-! ### Generalities -/

instance : Finite (Setoid (Fin N)) :=
  Finite.of_injective (fun s : Setoid (Fin N) => (s.r : Fin N → Fin N → Prop)) fun _ _ h =>
    Setoid.ext fun x y => Iff.of_eq (congrFun (congrFun h x) y)

theorem configS_anti {π σ : Setoid (Fin N)} (h : π ≤ σ) : configS q t σ ≤ configS q t π := by
  refine Submodule.comap_mono (Submodule.span_mono (Set.image_mono fun c hc => ?_))
  rw [mem_cfgOf_iff] at hc ⊢
  exact h.trans hc

theorem configS_bot : configS q t (⊥ : Setoid (Fin N)) = ⊤ := by
  have h : cfgOf t (⊥ : Setoid (Fin N)) = Set.univ := by
    ext c
    simp only [Set.mem_univ, mem_cfgOf_iff, bot_le]
  rw [configS, S, h, ← permSpan_eq_span_image, Submodule.comap_subtype_self]

theorem configP_bot (v : permSpan q t) : configP q t ⊥ v = v :=
  (mem_configS_iff ⊥ v).1 (by rw [configS_bot]; exact Submodule.mem_top)

theorem genU_le_configS (π : Setoid (Fin N)) : genU q t π ≤ configS q t π :=
  iSup₂_le fun _ hσ => configS_anti (le_of_lt hσ)

theorem iSup_gt_iSup_ge {α : Type*} [CompleteLattice α] (f : Setoid (Fin N) → α)
    (π : Setoid (Fin N)) :
    (⨆ σ ∈ {σ | π < σ}, ⨆ τ ∈ {τ | σ ≤ τ}, f τ) = ⨆ τ ∈ {τ | π < τ}, f τ := by
  refine le_antisymm (iSup₂_le fun σ hσ => iSup₂_le fun τ hτ =>
    le_iSup₂_of_le (f := fun τ (_ : τ ∈ {τ | π < τ}) => f τ) τ
      (show π < τ from lt_of_lt_of_le hσ hτ) le_rfl) (iSup₂_le fun τ hτ => ?_)
  refine le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ | π < σ}) => ⨆ τ ∈ {τ | σ ≤ τ}, f τ) τ hτ ?_
  exact le_iSup₂_of_le (f := fun τ' (_ : τ' ∈ {τ' | τ ≤ τ'}) => f τ') τ (le_refl τ) le_rfl

theorem stratDual_eq {c : Fin N → Perm (Fin t)} {π : Setoid (Fin N)} (hc : coinc c = π) :
    stratDual q t c = configP q t π (cstar q t c) := by
  rw [stratDual, hc]

/-! ### (d) -/

section D

variable (hq : ConfigObligations q) (ht : ∀ x, t ≤ q x)
include ht

theorem stratDual_mem_top {c : Fin N → Perm (Fin t)} (hc : c ∈ coderanged N t) :
    stratDual q t c ∈ topC hq t :=
  configP_mem_topC _ (cstar_mem_top hq ht hc)

omit ht in
theorem inner_stateC (c : Fin N → Perm (Fin t)) (v : permSpan q t) :
    inner ℂ (⟨permStateN q t c, Submodule.subset_span ⟨c, rfl⟩⟩ : permSpan q t) v =
      inner ℂ (permStateN q t c) (v : Hilb q t) := rfl

theorem linearIndependent_stratDual_eq (π : Setoid (Fin N)) :
    LinearIndependent ℂ (fun c : {c // c ∈ coderanged N t ∧ coinc c = π} => stratDual q t c.1) := by
  classical
  refine linearIndependent_of_dual _ (fun c => permStateN q t c.1) fun i j => ?_
  rw [stratDual_eq j.2.2, coe_configP_apply,
    inner_permStateN_P_cstar ht ((mem_cfgOf_iff _).2 i.2.2.symm.le)]
  exact if_congr Subtype.ext_iff.symm rfl rfl

/-- `β_c ⊥ U_π` for `π(c) = π`. -/
theorem stratDual_mem_orth_genU {c : Fin N → Perm (Fin t)} {π : Setoid (Fin N)} (hc : coinc c = π) :
    stratDual q t c ∈ orthC (genU q t π) := by
  have hle : genU q t π ≤ orthC (Submodule.span ℂ {stratDual q t c}) := by
    refine iSup₂_le fun σ hσ u hu => ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, Submodule.coe_inner]
    have hβ : (stratDual q t c : Hilb q t) ∈
        (Submodule.span ℂ (permStateN q t '' cfgOf t σ))ᗮ := by
      refine (Abstract.mem_orthogonal_span_image_iff _ _).2 fun c' hc' => ?_
      rw [mem_cfgOf_iff] at hc'
      rw [stratDual_eq hc, coe_configP_apply,
        inner_permStateN_P_cstar ht ((mem_cfgOf_iff _).2 (hσ.le.trans hc')), ite_eq_right_iff]
      rintro rfl
      exact absurd (hc ▸ hσ) (not_lt_of_ge hc')
    exact Submodule.inner_right_of_mem_orthogonal hu hβ
  refine (Submodule.mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) _ _).2 fun u hu => ?_
  exact (Submodule.mem_orthogonal_singleton_iff_inner_left (𝕜 := ℂ) (E := permSpan q t)).1 (hle hu)

theorem genY_le (π : Setoid (Fin N)) :
    genY q t π ≤ (configS q t π ⊓ topC hq t) ⊓ orthC (genU q t π ⊓ topC hq t) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨c, ⟨hR, hc⟩, rfl⟩
  refine ⟨⟨?_, stratDual_mem_top hq ht hR⟩, ?_⟩
  · rw [stratDual_eq hc]
    exact configP_mem_configS π _
  · exact Submodule.orthogonal_le (𝕜 := ℂ) (E := permSpan q t) inf_le_left
      (stratDual_mem_orth_genU ht hc)

omit ht in
/-- For `v ∈ T` and `c` with `π(c) > π`: `⟨[c], v⟩ = 0` once `v ⊥ U_π ∩ T`. -/
theorem inner_eq_zero_of_lt {π : Setoid (Fin N)} {v : permSpan q t} (hvT : v ∈ topC hq t)
    (hvU : v ∈ orthC (genU q t π ⊓ topC hq t)) {c : Fin N → Perm (Fin t)} (hc : π < coinc c) :
    inner ℂ (permStateN q t c) (v : Hilb q t) = 0 := by
  set x : permSpan q t := ⟨permStateN q t c, Submodule.subset_span ⟨c, rfl⟩⟩
  have hx : x ∈ configS q t (coinc c) :=
    (mem_configS_iff_coe _ x).2 (Submodule.subset_span ⟨c, (mem_cfgOf_iff c).2 le_rfl, rfl⟩)
  have hPx : projTc hq t x ∈ genU q t π ⊓ topC hq t := by
    have := map_projT_configS (hq := hq) (coinc c) ⟨x, hx, rfl⟩
    exact ⟨le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ | π < σ}) => configS q t σ) (coinc c) hc le_rfl
      this.1, this.2⟩
  rw [← inner_stateC, ← projTc_eq_self hvT, ← inner_projTc]
  exact Submodule.inner_right_of_mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) hPx hvU

theorem le_genY (π : Setoid (Fin N)) :
    (configS q t π ⊓ topC hq t) ⊓ orthC (genU q t π ⊓ topC hq t) ≤ genY q t π := by
  rintro v ⟨⟨hvS, hvT⟩, hvU⟩
  rw [eq_sum_inner_smul_configP_cstar ht π hvS]
  refine Submodule.sum_mem _ fun c _ => ?_
  by_cases h1 : c ∈ cfgOf t π
  swap
  · rw [configP_cstar_eq_zero ht h1, smul_zero]; exact zero_mem _
  by_cases h2 : c ∈ coderanged N t
  swap
  · rw [(configTop q hq t v).1 hvT c h2, zero_smul]; exact zero_mem _
  by_cases h3 : π < coinc c
  · rw [inner_eq_zero_of_lt hq hvT hvU h3, zero_smul]; exact zero_mem _
  have h4 : coinc c = π :=
    ((lt_or_eq_of_le ((mem_cfgOf_iff c).1 h1)).resolve_left h3).symm
  rw [← stratDual_eq h4]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, ⟨h2, h4⟩, rfl⟩)

theorem genY_eq (π : Setoid (Fin N)) :
    genY q t π = (configS q t π ⊓ topC hq t) ⊓ orthC (genU q t π ⊓ topC hq t) :=
  le_antisymm (genY_le hq ht π) (le_genY hq ht π)

omit ht in
/-- **Theorem 4.1 (d)** (L245–248). -/
theorem genericY : GenericY (N := N) := fun _ hq _ ht π =>
  ⟨linearIndependent_stratDual_eq ht π, genY_eq hq ht π⟩

/-! ### (e) -/

theorem configS_inf_top_eq_sup (π : Setoid (Fin N)) :
    configS q t π ⊓ topC hq t = (genU q t π ⊓ topC hq t) ⊔ genY q t π := by
  have hle : genU q t π ⊓ topC hq t ≤ configS q t π ⊓ topC hq t :=
    inf_le_inf_right _ (genU_le_configS π)
  rw [genY_eq hq ht, inf_comm (configS q t π ⊓ topC hq t)]
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (𝕜 := ℂ) (E := permSpan q t)
    hle).symm

theorem genY_le_configS_inf_top (π : Setoid (Fin N)) :
    genY q t π ≤ configS q t π ⊓ topC hq t :=
  (genY_le hq ht π).trans inf_le_left

theorem configS_inf_top_eq_iSup (π : Setoid (Fin N)) :
    configS q t π ⊓ topC hq t = ⨆ σ ∈ {σ | π ≤ σ}, genY q t σ := by
  induction π using WellFoundedGT.induction with
  | _ π IH =>
    refine le_antisymm ?_ (iSup₂_le fun σ hσ =>
      (genY_le_configS_inf_top hq ht σ).trans (inf_le_inf_right _ (configS_anti hσ)))
    rw [configS_inf_top_eq_sup hq ht π]
    refine sup_le ?_ (le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ | π ≤ σ}) => genY q t σ) π
      (le_refl π) le_rfl)
    have hsup := splitSupInf q hq t {σ | π < σ}
    change genU q t π ⊓ topC hq t = ⨆ σ ∈ {σ | π < σ}, (configS q t σ ⊓ topC hq t) at hsup
    rw [hsup]
    refine iSup₂_le fun σ hσ => ?_
    rw [IH σ hσ]
    exact iSup₂_le fun τ hτ =>
      le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ | π ≤ σ}) => genY q t σ) τ
        (show π ≤ τ from le_trans (le_of_lt hσ) hτ) le_rfl

theorem iSup_genY : (⨆ π, genY q t π) = topC hq t := by
  have h := configS_inf_top_eq_iSup hq ht ⊥
  rw [configS_bot, top_inf_eq] at h
  rw [h]
  simp only [Set.mem_ofPred_eq, bot_le, iSup_pos]

omit ht in
theorem span_stratDual_le_eq (π : Setoid (Fin N)) :
    Submodule.span ℂ (stratDual q t '' {c | c ∈ coderanged N t ∧ π ≤ coinc c}) =
      ⨆ σ ∈ {σ | π ≤ σ}, genY q t σ := by
  have hset : {c : Fin N → Perm (Fin t) | c ∈ coderanged N t ∧ π ≤ coinc c} =
      ⋃ σ ∈ {σ | π ≤ σ}, {c | c ∈ coderanged N t ∧ coinc c = σ} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨h1, h2⟩ => ⟨coinc c, h2, h1, rfl⟩, fun ⟨σ, h1, h2, h3⟩ => ⟨h2, h3 ▸ h1⟩⟩
  rw [hset, Set.image_iUnion₂, Submodule.span_iUnion₂]
  rfl

theorem span_stratDual_eq_top : Submodule.span ℂ (stratDual q t '' coderanged N t) = topC hq t := by
  have h := span_stratDual_le_eq (q := q) (t := t) ⊥
  have hset : {c : Fin N → Perm (Fin t) | c ∈ coderanged N t ∧ ⊥ ≤ coinc c} = coderanged N t := by
    ext c; simp
  rw [hset] at h
  rw [h, ← configS_inf_top_eq_iSup hq ht, configS_bot, top_inf_eq]

include hq in
theorem linearIndependent_stratDual :
    LinearIndependent ℂ (fun c : coderanged N t => stratDual q t c) := by
  classical
  let b : coderanged N t → topC hq t := fun c => ⟨stratDual q t c, stratDual_mem_top hq ht c.2⟩
  have hspan : Submodule.span ℂ (Set.range b) = ⊤ := by
    refine Submodule.map_injective_of_injective (topC hq t).injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
    have : (topC hq t).subtype ∘ b = fun c : coderanged N t => stratDual q t c := rfl
    rw [this, ← Set.image_eq_range, span_stratDual_eq_top hq ht]
  have hcard : Fintype.card (coderanged N t) = Module.finrank ℂ (topC hq t) := by
    exact ((genericBasisA q hq t ht).2.2.trans Nat.card_eq_fintype_card).symm
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard
  exact hli.map' (topC hq t).subtype (Submodule.ker_subtype _)

include hq in
theorem iSupIndep_genY : iSupIndep (genY q t) := by
  rw [iSupIndep_def]
  intro π
  have hli := linearIndependent_stratDual hq ht
  have hd := hli.disjoint_span_image (s := {c | coinc c.1 = π}) (t := {c | coinc c.1 ≠ π})
    (Set.disjoint_left.2 fun c h1 h2 => h2 h1)
  refine hd.mono (le_of_eq ?_) (iSup₂_le fun σ hσ => Submodule.span_mono ?_)
  · rw [genY]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨c, ⟨h1, h2⟩, h3⟩ => ⟨c, h1, h2, h3⟩, fun ⟨c, h1, h2, h3⟩ => ⟨c, ⟨h1, h2⟩, h3⟩⟩
  · rintro _ ⟨c, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨c, h1⟩, show coinc c ≠ π from h2 ▸ hσ, rfl⟩

omit ht in
/-- **Theorem 4.1 (e)** (L249). -/
theorem genericSum : GenericSum (N := N) := fun _ hq _ ht =>
  ⟨configS_inf_top_eq_iSup hq ht, fun _ => (iSupIndep_genY hq ht).comp Subtype.val_injective,
    iSupIndep_genY hq ht, iSup_genY hq ht⟩

omit ht in
/-- **Theorem 4.1 (e)** (L249): the basis `{β_c : c ∈ R}`. -/
theorem genericBasisBeta : GenericBasisBeta (N := N) := fun _ hq _ ht =>
  ⟨linearIndependent_stratDual hq ht, span_stratDual_eq_top hq ht, fun π =>
    (span_stratDual_le_eq π).trans (configS_inf_top_eq_iSup hq ht π).symm⟩

/-! ### (f) -/

omit ht in
theorem genU_bot : genU q t ⊥ = configW q t := by
  refine Submodule.map_injective_of_injective (permSpan q t).injective_subtype ?_
  exact (uEqSpan q t ⊥).trans (by rw [wEqSpan q t])

theorem genY_bot : genY q t ⊥ = configK q hq t := by
  rw [genY_eq hq ht, configS_bot, top_inf_eq, genU_bot]
  change topC hq t ⊓ orthC (configW q t ⊓ topC hq t) = topC hq t ⊓ orthC (configW q t)
  refine le_antisymm ?_ (inf_le_inf_left _ (Submodule.orthogonal_le inf_le_left))
  rintro v ⟨hvT, hvW⟩
  refine ⟨hvT, (Submodule.mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) _ _).2 fun w hw => ?_⟩
  rw [← projTc_eq_self hvT, ← inner_projTc]
  exact Submodule.inner_right_of_mem_orthogonal (𝕜 := ℂ) (E := permSpan q t)
    (Submodule.mem_inf.2 ⟨map_projT_configW ⟨w, hw, rfl⟩, projTc_mem w⟩) hvW

omit ht in
theorem genY_bot_eq_span :
    genY q t ⊥ = Submodule.span ℂ (cstar q t '' {c | c ∈ coderanged N t ∧ coinc c = ⊥}) := by
  rw [genY]
  congr 1
  refine Set.image_congr fun c hc => ?_
  rw [stratDual_eq hc.2, configP_bot]

omit ht in
/-- **Theorem 4.1 (f)** (L250). -/
theorem genericKernel : GenericKernel (N := N) := by
  intro q hq t ht
  refine ⟨(genY_bot hq ht).symm, genY_bot_eq_span, ?_⟩
  change topC hq t ⊓ configW q t = _
  rw [← genU_bot, inf_comm]
  have hsup := splitSupInf q hq t {σ | ⊥ < σ}
  change genU q t ⊥ ⊓ topC hq t = ⨆ σ ∈ {σ | ⊥ < σ}, (configS q t σ ⊓ topC hq t) at hsup
  rw [hsup]
  simp only [configS_inf_top_eq_iSup hq ht]
  exact iSup_gt_iSup_ge (genY q t) ⊥

end D

/-! ### (g) -/

/-- The relabelling `c ↦ g c h⁻¹`. -/
def relabel (g h : Perm (Fin t)) : (Fin N → Perm (Fin t)) ≃ (Fin N → Perm (Fin t)) where
  toFun c x := g * c x * h⁻¹
  invFun c x := g⁻¹ * c x * h
  left_inv c := by funext x; simp [mul_assoc]
  right_inv c := by funext x; simp [mul_assoc]

theorem L_R_permStateN (g h : Perm (Fin t)) (c : Fin N → Perm (Fin t)) :
    L g (R h (permStateN q t c)) = permStateN q t (relabel g h c) := by
  rw [R_permStateN, L_permStateN]
  rfl

theorem genGram_relabel (g h : Perm (Fin t)) (a b : Fin N → Perm (Fin t)) :
    genGram q t (relabel g h a) (relabel g h b) = genGram q t a b := by
  simp only [genGram, Matrix.gram_apply]
  rw [← L_R_permStateN, ← L_R_permStateN, inner_L_L, inner_R_R]

theorem genGram_inv_relabel (g h : Perm (Fin t)) (a b : Fin N → Perm (Fin t)) :
    (genGram q t)⁻¹ (relabel g h a) (relabel g h b) = (genGram q t)⁻¹ a b := by
  have h1 : (genGram q t).submatrix (relabel g h) (relabel g h) = genGram q t := by
    ext a b
    exact genGram_relabel g h a b
  have h2 := Matrix.inv_submatrix_equiv (genGram q t) (relabel g h) (relabel g h)
  rw [h1] at h2
  exact (congrFun (congrFun h2 a) b).symm

theorem L_R_cstar (g h : Perm (Fin t)) (c : Fin N → Perm (Fin t)) :
    L g (R h (cstar q t c : Hilb q t)) = (cstar q t (relabel g h c) : Hilb q t) := by
  simp only [coe_cstar, map_sum, map_smul, L_R_permStateN]
  rw [← Equiv.sum_comp (relabel g h) (fun c' => (genGram q t)⁻¹ c' (relabel g h c) • permStateN q t c')]
  simp only [genGram_inv_relabel]

theorem coinc_relabel (g h : Perm (Fin t)) (c : Fin N → Perm (Fin t)) :
    coinc (relabel g h c) = coinc c :=
  Setoid.ext fun x y => by
    show g * c x * h⁻¹ = g * c y * h⁻¹ ↔ c x = c y
    rw [mul_left_inj, mul_right_inj]

theorem relabel_mem_coderanged (g h : Perm (Fin t)) (c : Fin N → Perm (Fin t)) :
    relabel g h c ∈ coderanged N t ↔ c ∈ coderanged N t := by
  simp only [coderanged, Set.mem_ofPred_eq, relabel, Equiv.coe_fn_mk, Perm.mul_apply]
  refine not_congr ⟨fun ⟨a, b, hab⟩ => ⟨g⁻¹ a, h⁻¹ b, fun x => ?_⟩,
    fun ⟨a, b, hab⟩ => ⟨g a, h b, fun x => ?_⟩⟩
  · rw [← hab x]; simp
  · simp [hab x]

/-- **Theorem 4.1 (g)** (L251). -/
theorem genericEquivariance : GenericEquivariance (N := N) := by
  intro q hq t g h c
  have hc : (fun x => g * c x * h⁻¹) = relabel g h c := rfl
  rw [hc]
  refine ⟨Subtype.ext (L_R_cstar g h c), Subtype.ext ?_, relabel_mem_coderanged g h c,
    coinc_relabel g h c⟩
  change L g (R h (P q t (coinc c) (cstar q t c : Hilb q t))) =
    P q t (coinc (relabel g h c)) (cstar q t (relabel g h c) : Hilb q t)
  rw [coinc_relabel, ← P_R, ← P_L, L_R_cstar]

end BrauerLevels
