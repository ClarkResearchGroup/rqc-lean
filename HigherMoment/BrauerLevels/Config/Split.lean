import Mathlib
import BrauerLevels.Config.Tower

/-!
# The kernel/active split of the top level (note §3, Proposition split, L209–228)

Proofs for `BrauerLevels/Config/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.
Throughout, `T = (configTower q hq).top t`, `W = configW q t = ∑_{x ≠ y} 𝒮_{π_{xy}}`, `K = T ⊓ Wᗮ`,
`A = T ⊓ W`, all subspaces of the configuration space `permSpan q t`.

Main results:

* (a) `splitProjComm : SplitProjComm` (`P_T P_π = P_π P_T`: `P_π` is self-adjoint and preserves `T`
  by Lemma Padm and Theorem 1.5(a)), `splitSupInf : SplitSupInf`.
* (b) `splitOrth : SplitOrth`, `splitActive : SplitActive`, `splitActiveImage : SplitActiveImage`,
  `splitPImage : SplitPImage`.
* (c) `splitKill : SplitKill`, `splitAlgebra : SplitAlgebra`.
* `wEqSpan : WEqSpan` (L211), `uEqSpan : UEqSpan` (`∑_{σ > π} 𝒮_σ = span{|c⟩ : π(c) > π}`, §4).
* `configP_eq_starProjection`: `P_π` on `permSpan` is the orthogonal projector onto `configS`.

Not formalized: the closing sentence of the proposition (everything restricts to each
`S_t × S_t`-isotypic component).
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ} {q : Fin N → ℕ} (hq : ConfigObligations q) (t : ℕ)

/-- The top level `T_t`, typed as a subspace of `permSpan q t`. -/
noncomputable abbrev topC : Submodule ℂ (permSpan q t) := (configTower q hq).top t

/-- `P_T`, the orthogonal projection onto `T_t`. -/
abbrev projTc : permSpan q t →L[ℂ] permSpan q t :=
  Submodule.starProjection (𝕜 := ℂ) (E := permSpan q t) (topC hq t)

/-- `P_T` as a linear map. -/
abbrev projT : permSpan q t →ₗ[ℂ] permSpan q t := (projTc hq t : permSpan q t →ₗ[ℂ] permSpan q t)

variable {hq t}

/-- The orthogonal complement inside `permSpan q t`. -/
abbrev orthC (U : Submodule ℂ (permSpan q t)) : Submodule ℂ (permSpan q t) :=
  Submodule.orthogonal (𝕜 := ℂ) (E := permSpan q t) U

theorem projTc_mem (v : permSpan q t) : projTc hq t v ∈ topC hq t := by
  have := Submodule.starProjection_apply_mem (𝕜 := ℂ) (E := permSpan q t) (topC hq t) v
  exact this

theorem projTc_eq_self {v : permSpan q t} (hv : v ∈ topC hq t) : projTc hq t v = v := by
  have := Submodule.starProjection_eq_self_iff (𝕜 := ℂ) (E := permSpan q t) (K := topC hq t) (v := v)
  exact this.2 hv

theorem sub_projTc_mem (v : permSpan q t) : v - projTc hq t v ∈ orthC (topC hq t) := by
  have := Submodule.sub_starProjection_mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) (K := topC hq t) v
  exact this

theorem inner_projTc (u v : permSpan q t) :
    inner ℂ (projTc hq t u) v = inner ℂ u (projTc hq t v) := by
  have := Submodule.inner_starProjection_left_eq_right (𝕜 := ℂ) (E := permSpan q t) (K := topC hq t) u v
  exact this

theorem configP_mem_topC (π : Setoid (Fin N)) {v : permSpan q t} (hv : v ∈ topC hq t) :
    configP q t π v ∈ topC hq t :=
  topInvariant (configTower q hq) _ (configPadm q hq π) t v hv

/-- `P_π` is self-adjoint on `permSpan`. -/
theorem inner_configP_left (π : Setoid (Fin N)) (u v : permSpan q t) :
    inner ℂ (configP q t π u) v = inner ℂ u (configP q t π v) := by
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_configP, coe_configP]
  exact Submodule.inner_starProjection_left_eq_right (𝕜 := ℂ) _ _ _

theorem configP_mem_topC_orth (π : Setoid (Fin N)) {v : permSpan q t} (hv : v ∈ orthC (topC hq t)) :
    configP q t π v ∈ orthC (topC hq t) := by
  refine (Submodule.mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) _ _).2 fun u hu => ?_
  rw [← inner_configP_left]
  exact Submodule.inner_right_of_mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) (configP_mem_topC π hu) hv

theorem mem_configS_iff (π : Setoid (Fin N)) (v : permSpan q t) :
    v ∈ configS q t π ↔ configP q t π v = v := by
  rw [Subtype.ext_iff, coe_configP]
  exact (Submodule.starProjection_eq_self_iff (𝕜 := ℂ) (K := S q t π)).symm

theorem configP_mem_configS (π : Setoid (Fin N)) (v : permSpan q t) :
    configP q t π v ∈ configS q t π :=
  P_mem_S (π := π) (v : Hilb q t)

/-- `P_π` on `permSpan` is the orthogonal projector onto `𝒮_π`. -/
theorem configP_eq_starProjection (π : Setoid (Fin N)) :
    (configP q t π : permSpan q t →ₗ[ℂ] permSpan q t) =
      ((Submodule.starProjection (𝕜 := ℂ) (E := permSpan q t) (configS q t π) :
        permSpan q t →L[ℂ] permSpan q t) : permSpan q t →ₗ[ℂ] permSpan q t) := by
  ext1 v
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝕜 := ℂ) (E := permSpan q t)
    (configP_mem_configS π v) fun w hw => ?_
  rw [inner_sub_left, inner_configP_left, (mem_configS_iff π w).1 hw, sub_self]

/-- **(a)** `P_T P_π = P_π P_T`. -/
theorem projT_configP (π : Setoid (Fin N)) (v : permSpan q t) :
    projTc hq t (configP q t π v) =
      configP q t π (projTc hq t v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝕜 := ℂ) (E := permSpan q t)
    (configP_mem_topC π (projTc_mem v)) fun w hw => ?_
  rw [← map_sub]
  exact Submodule.inner_left_of_mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) hw
    (configP_mem_topC_orth π (sub_projTc_mem v))

theorem splitProjComm : SplitProjComm (N := N) := fun _ _ _ π v => projT_configP π v

/-- `P_T 𝒮_π ⊆ 𝒮_π ∩ T`. -/
theorem map_projT_configS (π : Setoid (Fin N)) :
    (configS q t π).map (projT hq t) ≤ configS q t π ⊓ topC hq t := by
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe] at hw
  refine ⟨?_, projTc_mem w⟩
  rw [mem_configS_iff] at hw
  refine (mem_configS_iff π _).2 ?_
  show configP q t π (projTc hq t w) = projTc hq t w
  rw [← projT_configP, hw]

/-- `U ∩ T ⊆ P_T U`. -/
theorem inf_topC_le_map (U : Submodule ℂ (permSpan q t)) : U ⊓ topC hq t ≤ U.map (projT hq t) :=
  fun v hv => by
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
    refine ⟨v, h1, ?_⟩
    exact projTc_eq_self h2

/-- **(a)** `(∑_{σ ∈ Π} 𝒮_σ) ∩ T = ∑_{σ ∈ Π} (𝒮_σ ∩ T)`. -/
theorem splitSupInf : SplitSupInf (N := N) := by
  intro q hq t ps
  show (⨆ σ ∈ ps, configS q t σ) ⊓ topC hq t = ⨆ σ ∈ ps, (configS q t σ ⊓ topC hq t)
  refine le_antisymm ((inf_topC_le_map _).trans ?_) ?_
  · simp only [Submodule.map_iSup]
    exact iSup₂_mono fun σ _ => map_projT_configS σ
  · exact iSup₂_le fun σ hσ =>
      inf_le_inf_right _ (le_iSup₂ (f := fun σ (_ : σ ∈ ps) => configS q t σ) σ hσ)

theorem configS_le_configW {x y : Fin N} (hxy : x ≠ y) :
    configS q t (pairSetoid x y) ≤ configW q t :=
  le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hxy le_rfl))

/-- `T ∩ W ≤ ∑_e (𝒮_e ∩ T)`. -/
theorem topC_inf_configW_le :
    topC hq t ⊓ configW q t ≤
      ⨆ (x : Fin N) (y : Fin N) (_ : x ≠ y), configS q t (pairSetoid x y) ⊓ topC hq t := by
  rw [inf_comm]
  refine (inf_topC_le_map _).trans ?_
  simp only [configW, Submodule.map_iSup]
  exact iSup_mono fun x => iSup_mono fun y => iSup_mono fun _ => map_projT_configS _

theorem map_projT_configW : (configW q t).map (projT hq t) ≤ configW q t := by
  simp only [configW, Submodule.map_iSup]
  exact iSup_mono fun x => iSup_mono fun y => iSup_mono fun _ =>
    (map_projT_configS _).trans inf_le_left

theorem map_projT_configW_orth :
    (orthC (configW q t)).map (projT hq t) ≤ topC hq t ⊓ orthC (configW q t) := by
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨projTc_mem u, (Submodule.mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) _ _).2 fun w hw => ?_⟩
  show inner ℂ w (projTc hq t u) = 0
  refine (inner_projTc w u).symm.trans ?_
  exact Submodule.inner_right_of_mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) (map_projT_configW ⟨w, hw, rfl⟩) hu

/-- **(b)** `T = A ⊕ K` orthogonally. -/
theorem splitOrth : SplitOrth (N := N) := by
  intro q hq t
  refine ⟨(Submodule.isOrtho_orthogonal_right (𝕜 := ℂ) (E := permSpan q t) (configW q t)).mono
    inf_le_right inf_le_right, ?_⟩
  show topC hq t ⊓ configW q t ⊔ topC hq t ⊓ orthC (configW q t) = topC hq t
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  have h1 : topC hq t ≤ (configW q t ⊔ orthC (configW q t)) ⊓ topC hq t := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (𝕜 := ℂ) (E := permSpan q t)
      (K := configW q t), top_inf_eq]
  refine h1.trans ((inf_topC_le_map _).trans ?_)
  rw [Submodule.map_sup]
  refine sup_le_sup ?_ map_projT_configW_orth
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨projTc_mem u, map_projT_configW ⟨u, hu, rfl⟩⟩

/-- **(b)** `A = ∑_e (𝒮_e ∩ T)`. -/
theorem splitActive : SplitActive (N := N) := by
  intro q hq t
  show topC hq t ⊓ configW q t = _
  refine le_antisymm topC_inf_configW_le ?_
  exact iSup_le fun x => iSup_le fun y => iSup_le fun hxy =>
    le_inf inf_le_right (inf_le_left.trans (configS_le_configW hxy))

/-- **(b)** `P_π T = 𝒮_π ∩ T`. -/
theorem splitPImage : SplitPImage (N := N) := by
  intro q hq t π
  show (topC hq t).map (configP q t π) = configS q t π ⊓ topC hq t
  refine le_antisymm ?_ fun v hv => ⟨v, hv.2, (mem_configS_iff π v).1 hv.1⟩
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨configP_mem_configS π v, configP_mem_topC π hv⟩

/-- **(b)** `A = ∑_e P_e T`. -/
theorem splitActiveImage : SplitActiveImage (N := N) := by
  intro q hq t
  rw [splitActive q hq t]
  simp only [splitPImage q hq t]

theorem configP_eq_zero_of_mem_orth {x y : Fin N} (hxy : x ≠ y) {v : permSpan q t}
    (hv : v ∈ orthC (configW q t)) : configP q t (pairSetoid x y) v = 0 := by
  refine Subtype.ext ?_
  rw [coe_configP, ZeroMemClass.coe_zero]
  change (S q t (pairSetoid x y)).starProjection (v : Hilb q t) = 0
  rw [Submodule.starProjection_apply_eq_zero_iff]
  refine (Submodule.mem_orthogonal (𝕜 := ℂ) _ _).2 fun s hs => ?_
  have hs' : (⟨s, S_le_permSpan hs⟩ : permSpan q t) ∈ configW q t := configS_le_configW hxy hs
  have := Submodule.inner_right_of_mem_orthogonal (𝕜 := ℂ) (E := permSpan q t) hs' hv
  rwa [Submodule.coe_inner] at this

/-- **(c)** `P_e K = 0` and `P_e T ⊆ A`. -/
theorem splitKill : SplitKill (N := N) := by
  intro q hq t x y hxy
  refine ⟨fun v hv => configP_eq_zero_of_mem_orth hxy hv.2, fun v hv => ?_⟩
  exact ⟨configP_mem_topC _ hv, configS_le_configW hxy (configP_mem_configS _ v)⟩

/-- **(c)** The non-unital algebra generated by the `P_e` kills `K` and preserves `A`. -/
theorem splitAlgebra : SplitAlgebra (N := N) := by
  intro q hq t f hf
  induction hf using NonUnitalAlgebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨x, y, hxy, rfl⟩ := hf
    exact ⟨(splitKill q hq t x y hxy).1, fun v hv => (splitKill q hq t x y hxy).2 v hv.1⟩
  | add f g _ _ hf hg =>
    exact ⟨fun v hv => by rw [LinearMap.add_apply, hf.1 v hv, hg.1 v hv, add_zero],
      fun v hv => add_mem (hf.2 v hv) (hg.2 v hv)⟩
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => zero_mem _⟩
  | mul f g _ _ hf hg =>
    exact ⟨fun v hv => by rw [Module.End.mul_apply, hg.1 v hv, map_zero],
      fun v hv => hf.2 _ (hg.2 v hv)⟩
  | smul r f _ hf =>
    exact ⟨fun v hv => by rw [LinearMap.smul_apply, hf.1 v hv, smul_zero],
      fun v hv => Submodule.smul_mem _ r (hf.2 v hv)⟩

/-! ### `W = span{|c⟩ : π(c) > 0̂}` -/

theorem mem_cfgOf_pairSetoid {x y : Fin N} (hxy : x ≠ y) (c : Fin N → Perm (Fin t)) :
    c ∈ cfgOf t (pairSetoid x y) ↔ c x = c y := by
  constructor
  · intro h
    exact h x y ((pairSetoid_iff x y x y).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · intro h a b hab
    rcases (pairSetoid_iff x y a b).1 hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact h
    · exact h.symm

theorem bot_lt_coinc_iff (c : Fin N → Perm (Fin t)) :
    ⊥ < coinc c ↔ ∃ x y : Fin N, x ≠ y ∧ c x = c y := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    refine absurd (Setoid.le_def.2 fun {x y} hxy => ?_ : coinc c ≤ ⊥) (not_le_of_gt h)
    show (⊥ : Setoid (Fin N)) x y
    rw [Setoid.bot_def]
    by_contra hne'
    exact hne x y hne' (Setoid.ker_def.1 hxy)
  · rintro ⟨x, y, hxy, he⟩
    refine bot_lt_iff_ne_bot.2 fun h => hxy ?_
    have : coinc c x y := Setoid.ker_def.2 he
    rw [h] at this
    change (⊥ : Setoid (Fin N)) x y at this
    rwa [Setoid.bot_def] at this

/-- `W = span{|c⟩ : π(c) > 0̂}` (L211). -/
theorem wEqSpan : WEqSpan (N := N) := by
  intro q t
  have hset : {c : Fin N → Perm (Fin t) | ⊥ < coinc c} =
      ⋃ (x : Fin N) (y : Fin N) (_ : x ≠ y), cfgOf t (pairSetoid x y) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, bot_lt_coinc_iff]
    exact exists_congr fun x => exists_congr fun y =>
      ⟨fun ⟨hxy, hc⟩ => ⟨hxy, (mem_cfgOf_pairSetoid hxy c).2 hc⟩,
        fun ⟨hxy, hc⟩ => ⟨hxy, (mem_cfgOf_pairSetoid hxy c).1 hc⟩⟩
  rw [hset]
  simp only [Set.image_iUnion, Submodule.span_iUnion, configW, Submodule.map_iSup, configS,
    Submodule.map_comap_subtype]
  exact iSup_congr fun x => iSup_congr fun y => iSup_congr fun _ => inf_eq_right.2 S_le_permSpan

/-- `∑_{σ > π} 𝒮_σ = span{|c⟩ : π(c) > π}` (used in §4). -/
theorem uEqSpan : UEqSpan (N := N) := by
  intro q t π
  have hset : {c : Fin N → Perm (Fin t) | π < coinc c} = ⋃ σ ∈ {σ | π < σ}, cfgOf t σ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_cfgOf_iff, exists_prop]
    exact ⟨fun h => ⟨coinc c, h, le_rfl⟩, fun ⟨σ, h1, h2⟩ => lt_of_lt_of_le h1 h2⟩
  rw [hset]
  simp only [Set.image_iUnion, Submodule.span_iUnion, Submodule.map_iSup, configS,
    Submodule.map_comap_subtype]
  exact iSup_congr fun σ => iSup_congr fun _ => inf_eq_right.2 S_le_permSpan

end BrauerLevels
