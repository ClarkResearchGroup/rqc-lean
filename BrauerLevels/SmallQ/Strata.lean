import Mathlib
import BrauerLevels.SmallQ.Eval
import BrickworkGap.Coderanged.GramFormula

/-!
# Proposition strata: band-limited strata (note §5, L304–321)

Proofs for `BrauerLevels/SmallQ/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.
Valid for every integer `q : Fin N → ℕ`. Throughout `T = (configTower q hq).top t`,
`Û_π = ∑_{σ > π} 𝒮_σ` and `Ŷ_π = (𝒮_π ∩ T) ⊖ (Û_π ∩ T)`.

Main results:

* (a) `strataSup : StrataSup` (`𝒮_π ∩ T = ∑_{σ ≥ π} Ŷ_σ`, downward induction on the finite partition
  lattice, L314), `strataActive : StrataActive`, `strataKernel : StrataKernel`.
* (b) `blockGramKron : BlockGramKron` (L316), `evBlockInjective : EvBlockInjective`, `evBlockRange : EvBlockRange`,
  `evBlockStratum : EvBlockStratum` (L316–319).

Intermediate facts: `SmallQ.hatY_eq` (`Ŷ_π = (𝒮_π ∩ T) ∩ Û_πᗮ`, since `Û_π` is `P_T`-invariant, L319),
`SmallQ.mem_top_iff_of_mem_S` (for `v ∈ 𝒮_π`: `v ∈ T` iff `⟨[c], v⟩ = 0` for all
`c ∈ 𝒞(π) ∖ R`, L318), `SmallQ.cfgOf_eq_range` (`𝒞(π) = {c_ρ}`).
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

namespace SmallQ

variable {N : ℕ} {q : Fin N → ℕ} {hq : ConfigObligations q} {t : ℕ}

/-! ### Order facts -/

theorem configS_anti {π σ : Setoid (Fin N)} (h : π ≤ σ) : configS q t σ ≤ configS q t π :=
  Submodule.comap_mono (Submodule.span_mono (Set.image_mono fun c hc =>
    (mem_cfgOf_iff c).2 (h.trans ((mem_cfgOf_iff c).1 hc))))

theorem hatU_le (π : Setoid (Fin N)) : hatU q t π ≤ configS q t π :=
  iSup₂_le fun _ hσ => configS_anti (le_of_lt hσ)

theorem configS_bot : configS q t (⊥ : Setoid (Fin N)) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  show (v : Hilb q t) ∈ S q t ⊥
  have : cfgOf t (⊥ : Setoid (Fin N)) = Set.univ :=
    Set.eq_univ_of_forall fun c => (mem_cfgOf_iff c).2 bot_le
  rw [S, this, Set.image_univ]
  exact v.2

theorem configW_eq_hatU_bot : configW q t = hatU q t (⊥ : Setoid (Fin N)) :=
  Submodule.map_injective_of_injective (Submodule.injective_subtype _)
    ((wEqSpan q t).trans (uEqSpan q t ⊥).symm)

/-! ### `Ŷ_π = (𝒮_π ∩ T) ∩ Û_πᗮ` -/

theorem map_projT_hatU_le (π : Setoid (Fin N)) : (hatU q t π).map (projT hq t) ≤ hatU q t π := by
  simp only [hatU, Submodule.map_iSup]
  exact iSup₂_mono fun σ _ => (map_projT_configS σ).trans inf_le_left

/-- For a `P_T`-invariant `U`: `T ∩ (U ∩ T)ᗮ = T ∩ Uᗮ` (L319). -/
theorem topC_inf_orthC_inf {U : Submodule ℂ (permSpan q t)} (hU : U.map (projT hq t) ≤ U) :
    topC hq t ⊓ orthC (U ⊓ topC hq t) = topC hq t ⊓ orthC U := by
  refine le_antisymm (fun v hv => ⟨hv.1, ?_⟩)
    (inf_le_inf_left _ (Submodule.orthogonal_le inf_le_left))
  refine (Submodule.mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) _ _).2 fun w hw => ?_
  have hPw : projTc hq t w ∈ U ⊓ topC hq t := ⟨hU ⟨w, hw, rfl⟩, projTc_mem w⟩
  rw [← projTc_eq_self hv.1, ← inner_projTc]
  exact Submodule.inner_right_of_mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) hPw hv.2

theorem hatY_eq (π : Setoid (Fin N)) :
    hatY q hq t π = configS q t π ⊓ topC hq t ⊓ orthC (hatU q t π) := by
  show configS q t π ⊓ topC hq t ⊓ orthC (hatU q t π ⊓ topC hq t) = _
  rw [inf_assoc, topC_inf_orthC_inf (map_projT_hatU_le π), ← inf_assoc]

/-! ### (a) -/

theorem configS_inf_top_eq_sup (π : Setoid (Fin N)) :
    configS q t π ⊓ topC hq t = (hatU q t π ⊓ topC hq t) ⊔ hatY q hq t π := by
  have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (𝕜 := ℂ) (E := permSpan q t)
    (K₁ := hatU q t π ⊓ topC hq t) (K₂ := configS q t π ⊓ topC hq t)
    (inf_le_inf_right _ (hatU_le π))
  rw [← h]
  congr 1
  exact inf_comm _ _

theorem hatU_inf_top (π : Setoid (Fin N)) :
    hatU q t π ⊓ topC hq t = ⨆ σ ∈ {σ | π < σ}, (configS q t σ ⊓ topC hq t) :=
  splitSupInf q hq t {σ | π < σ}

theorem strataSup' (π : Setoid (Fin N)) :
    configS q t π ⊓ topC hq t = ⨆ σ ∈ {σ | π ≤ σ}, hatY q hq t σ := by
  have : WellFoundedGT (Setoid (Fin N)) := Finite.to_wellFoundedGT
  induction π using WellFoundedGT.induction with
  | _ π ih =>
    rw [configS_inf_top_eq_sup, hatU_inf_top]
    refine le_antisymm (sup_le (iSup₂_le fun σ hσ => ?_) ?_) (iSup₂_le fun ρ hρ => ?_)
    · rw [ih σ hσ]
      exact iSup₂_le fun ρ hρ => le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ | π ≤ σ}) => hatY q hq t σ)
        ρ (le_of_lt (lt_of_lt_of_le hσ hρ) : π ≤ ρ) le_rfl
    · exact le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ | π ≤ σ}) => hatY q hq t σ) π (le_rfl : π ≤ π) le_rfl
    · rcases eq_or_lt_of_le (show π ≤ ρ from hρ) with rfl | hlt
      · exact le_sup_right
      · refine le_sup_of_le_left (le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ | π < σ}) =>
          configS q t σ ⊓ topC hq t) ρ hlt ?_)
        rw [ih ρ hlt]
        exact le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ | ρ ≤ σ}) => hatY q hq t σ) ρ (le_rfl : ρ ≤ ρ) le_rfl

end SmallQ

open SmallQ

/-- **Prop. strata (a)** (L307): `𝒮_π ∩ T = ∑_{σ ≥ π} Ŷ_σ`. -/
theorem strataSup : StrataSup (N := N) := fun _ _ _ π => strataSup' π

/-- **Prop. strata (a)** (L307): `A = ∑_{π > 0̂} Ŷ_π`. -/
theorem strataActive : StrataActive (N := N) := by
  intro q hq t
  show topC hq t ⊓ configW q t = _
  rw [configW_eq_hatU_bot, inf_comm, hatU_inf_top]
  refine le_antisymm (iSup₂_le fun σ hσ => ?_) (iSup₂_le fun ρ hρ => ?_)
  · rw [strataSup' σ]
    exact iSup₂_le fun ρ hρ => le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ : Setoid (Fin N) | ⊥ < σ}) =>
      hatY q hq t σ) ρ (lt_of_lt_of_le hσ hρ : ⊥ < ρ) le_rfl
  · refine le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ : Setoid (Fin N) | ⊥ < σ}) =>
      configS q t σ ⊓ topC hq t) ρ hρ ?_
    rw [strataSup' ρ]
    exact le_iSup₂_of_le (f := fun σ (_ : σ ∈ {σ | ρ ≤ σ}) => hatY q hq t σ) ρ (le_rfl : ρ ≤ ρ) le_rfl

/-- **Prop. strata (a)** (L307): `K = Ŷ_{0̂}`. -/
theorem strataKernel : StrataKernel (N := N) := by
  intro q hq t
  rw [hatY_eq, configS_bot, top_inf_eq, ← configW_eq_hatU_bot]
  rfl

/-! ### (b) -/

namespace SmallQ

variable {N : ℕ} {q : Fin N → ℕ} {t : ℕ}

theorem blockCfgS_mem (π : Setoid (Fin N)) (ρ : Quotient π → Perm (Fin t)) :
    blockCfgS π ρ ∈ cfgOf t π :=
  fun _ _ h => congrArg ρ (Quotient.sound h)

/-- `𝒞(π) = {c_ρ : ρ ∈ S_t^π}` (L242). -/
theorem cfgOf_eq_range (π : Setoid (Fin N)) :
    cfgOf t π = Set.range (blockCfgS (t := t) π) := by
  refine Set.Subset.antisymm (fun c hc => ⟨Quotient.lift c fun x y h => hc x y h, rfl⟩) ?_
  rintro _ ⟨ρ, rfl⟩
  exact blockCfgS_mem π ρ

theorem S_eq_span_range (π : Setoid (Fin N)) :
    S q t π = Submodule.span ℂ (Set.range fun ρ => permStateN q t (blockCfgS π ρ)) := by
  rw [S, cfgOf_eq_range, ← Set.range_comp]
  rfl

theorem evBlock_eq_comp (π : Setoid (Fin N)) :
    evBlock q t π =
      (innerEval fun ρ => permStateN q t (blockCfgS π ρ)).comp (permSpan q t).subtype := rfl

theorem map_subtype_configS (π : Setoid (Fin N)) :
    (configS q t π).map (permSpan q t).subtype = S q t π := by
  rw [configS, Submodule.map_comap_subtype]
  exact inf_eq_right.2 S_le_permSpan

/-- For `v ∈ 𝒮_π`: `v ∈ T` iff `⟨[c], v⟩ = 0` for all `c ∈ 𝒞(π) ∖ R` (L318). -/
theorem mem_top_iff_of_mem_S (hq : ConfigObligations q) {π : Setoid (Fin N)} {v : permSpan q t}
    (hv : (v : Hilb q t) ∈ S q t π) :
    v ∈ (configTower q hq).top t ↔
      ∀ c ∈ cfgOf t π, c ∉ coderanged N t → inner ℂ (permStateN q t c) (v : Hilb q t) = 0 := by
  rw [configTop q hq t v]
  refine ⟨fun h c _ hc => h c hc, fun h c hc => ?_⟩
  have hperp : (v : Hilb q t) ∈
      (Submodule.span ℂ (permStateN q t '' (cfgOf t π ∩ (coderanged N t)ᶜ)))ᗮ :=
    (Abstract.mem_orthogonal_span_image_iff _ _).2 fun c hc => h c hc.1 hc.2
  have hPv : P q t π (v : Hilb q t) = v := Submodule.starProjection_eq_self_iff.2 hv
  rw [← hPv]
  change inner ℂ _ ((S q t π).starProjection _) = 0
  rw [← Submodule.inner_starProjection_left_eq_right]
  refine Submodule.inner_right_of_mem_orthogonal ?_ hperp
  change P q t π (permStateN q t c) ∈ _
  cases t with
  | zero => exact absurd (show c ∈ coderanged N 0 from fun h => by obtain ⟨a, _, _⟩ := h; exact a.elim0) hc
  | succ s =>
    obtain ⟨g, h', c₀, rfl⟩ := (hasMatching_iff (t := s) (k := 1) c).1
      ((not_mem_coderanged_iff c).1 hc)
    have key := L_R_iotaPow_permStateN (q := q) (k := 1) g h' c₀
    set α := (∏ s, ((Real.sqrt (q s) : ℝ) : ℂ)) ^ 1
    by_cases h0 : α = 0
    · obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 (pow_eq_zero_iff one_ne_zero |>.1 h0)
      have hqx : q x = 0 := by
        have : Real.sqrt (q x) = 0 := by exact_mod_cast hx
        exact_mod_cast (Real.sqrt_eq_zero (Nat.cast_nonneg _)).1 this
      rw [hilb_eq_zero_of_q_eq_zero (by omega) hqx (P q (s + 1) π _)]
      exact Submodule.zero_mem _
    · have hc : permStateN q (s + 1) (fun x => g * inclPow 1 (c₀ x) * h'⁻¹) =
          α⁻¹ • L g (R h' (iota (permStateN q s c₀))) := by
        rw [show iota (permStateN q s c₀) = iotaPow 1 (permStateN q s c₀) from rfl, key,
          smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [hc, map_smul, P_L, P_R, P_iota]
      refine Submodule.smul_mem _ _ ?_
      exact mem_span_of_permStateN (L g ∘ₗ R h' ∘ₗ iota) (cfgOf s π)
        (cfgOf (s + 1) π ∩ (coderanged N (s + 1))ᶜ)
        (fun c x => g * inclPow 1 (c x) * h'⁻¹) (fun _ => α)
        (fun c => L_R_iotaPow_permStateN g h' c)
        (fun c hc' => ⟨fun x y hxy => by simp [hc' x y hxy],
          (not_mem_coderanged_iff _).2 (hasMatching_inclPow g h' c)⟩)
        (P_mem_S (permStateN q s c₀))

end SmallQ

/-- **Prop. strata (b)** (L308, L316): `ev_π` is injective on `𝒮_π`. -/
theorem evBlockInjective : EvBlockInjective (N := N) := by
  intro q t π v hv w hw h
  have hv' : (v : Hilb q t) ∈ Submodule.span ℂ (Set.range fun ρ => permStateN q t (blockCfgS π ρ)) := by
    rw [← S_eq_span_range]; exact hv
  have hw' : (w : Hilb q t) ∈ Submodule.span ℂ (Set.range fun ρ => permStateN q t (blockCfgS π ρ)) := by
    rw [← S_eq_span_range]; exact hw
  exact Subtype.ext (injOn_innerEval_span _ hv' hw' h)

/-- **Prop. strata (b)** (L308, L316): `ev_π(𝒮_π)` is the range of the block Gram matrix. -/
theorem evBlockRange : EvBlockRange (N := N) := by
  intro q t π
  classical
  rw [evBlock_eq_comp, Submodule.map_comp, map_subtype_configS, S_eq_span_range]
  rw [map_innerEval_span]
  rfl

/-- **Prop. strata (b)** (L309): `ev_π(Ŷ_π) = ⊗_B F_{q^{|B|}} ∩ ℂ^{{ρ : c_ρ ∈ R, π(c_ρ) = π}}`. -/
theorem evBlockStratum : EvBlockStratum (N := N) := by
  intro q hq t π
  have hY : hatY q hq t π = configS q t π ⊓ (vanishingOn
      {ρ | ¬ (blockCfgS π ρ ∈ coderanged N t ∧ coinc (blockCfgS π ρ) = π)}).comap (evBlock q t π) := by
    rw [hatY_eq]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_comap]
    constructor
    · rintro ⟨⟨hS, hT⟩, hU⟩
      refine ⟨hS, fun ρ hρ => ?_⟩
      have hle : π ≤ coinc (blockCfgS π ρ) := (mem_cfgOf_iff _).1 (blockCfgS_mem π ρ)
      by_cases hR : blockCfgS π ρ ∈ coderanged N t
      · have hlt : π < coinc (blockCfgS π ρ) := lt_of_le_of_ne hle fun h => hρ ⟨hR, h.symm⟩
        exact (mem_orthC_iff (uEqSpan q t π) v).1 hU _ hlt
      · exact (mem_top_iff_of_mem_S hq hS).1 hT _ (blockCfgS_mem π ρ) hR
    · rintro ⟨hS, h⟩
      refine ⟨⟨hS, (mem_top_iff_of_mem_S hq hS).2 fun c hc hR => ?_⟩,
        (mem_orthC_iff (uEqSpan q t π) v).2 fun c hc => ?_⟩
      · obtain ⟨ρ, rfl⟩ := (cfgOf_eq_range π).subset hc
        exact h ρ fun h' => hR h'.1
      · obtain ⟨ρ, rfl⟩ := (cfgOf_eq_range π).subset ((mem_cfgOf_iff c).2 (le_of_lt hc))
        exact h ρ fun h' => hc.ne' h'.2
  rw [hY, map_inf_comap, evBlockRange]

/-- `g_q(σ, τ) = q^{cyc(σ⁻¹τ)} / q^t` for every `q`, including `q = 0` (`BrickworkGap.gramFormula`
assumes `0 < q`, but its proof does not use it). -/
theorem SmallQ.gram1_eq_pow (q t : ℕ) (σ τ : Perm (Fin t)) :
    gram1 q t σ τ = (q : ℂ) ^ (σ⁻¹ * τ).partition.parts.card / (q : ℂ) ^ t := by
  rw [GramAux.gram1_eq_card, card_fun_comp_perm_eq, GramAux.sqrt_inv_pow_sq, div_eq_mul_inv]
  simp

/-- **Prop. strata (b)**, proof (L316): the block Gram matrix is `⊗_B g_{∏_{x ∈ B} qₓ}`. -/
theorem blockGramKron : BlockGramKron (N := N) := by
  classical
  intro q t π
  ext ρ ρ'
  have h := congrFun (congrFun (gramKron q t) (blockCfgS π ρ)) (blockCfgS π ρ')
  simp only [Matrix.gram_apply, Matrix.of_apply] at h ⊢
  rw [h, ← Finset.prod_fiberwise Finset.univ (Quotient.mk π)]
  refine Finset.prod_congr rfl fun B _ => ?_
  have hB : ∀ x ∈ Finset.univ.filter (fun x => Quotient.mk π x = B),
      gram1 (q x) t (blockCfgS π ρ x) (blockCfgS π ρ' x) = gram1 (q x) t (ρ B) (ρ' B) := by
    intro x hx
    simp only [blockCfgS, (Finset.mem_filter.1 hx).2]
  rw [Finset.prod_congr rfl hB]
  simp only [SmallQ.gram1_eq_pow, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_pow]

end BrauerLevels
