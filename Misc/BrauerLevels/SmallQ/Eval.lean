import Mathlib
import Misc.BrauerLevels.SmallQ.Statement
import BrauerLevels.Config.Split
import BrauerLevels.Config.Jcomb
import BrickworkGap.Coderanged.Abstract
import BrickworkGap.Coderanged.Product

/-!
# Proposition ev: the evaluation picture (note §5, L295–302)

Proofs for `Misc/BrauerLevels/SmallQ/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.
Valid for every integer `q : Fin N → ℕ` (no assumption `q < t`).

Main results:

* `evInjective : EvInjective`, `evRange : EvRange` (the image of `ev` is the range of the Gram
  matrix), `gramKron : GramKron`;
* `evTop : EvTop` (`ev(T) = F ∩ ℂ^R`) and `evKernel : EvKernel` (`ev(K) = F ∩ ℂ^{R_0}`).

Generic helpers (also used by `SmallQ/Strata.lean`): `SmallQ.innerEval f` (`v ↦ (⟨f c, v⟩)_c`) and
`SmallQ.map_innerEval_span` (it maps `span (range f)` onto the range of the Gram matrix of `f`);
`SmallQ.mem_orthC_iff` (orthogonality to a subspace of `permSpan` spanned by permutation states).
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

namespace SmallQ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `v ↦ (⟨f c, v⟩)_c`. -/
def innerEval {κ : Type*} (f : κ → E) : E →ₗ[ℂ] (κ → ℂ) where
  toFun v c := inner ℂ (f c) v
  map_add' v w := funext fun c => by simp
  map_smul' a v := funext fun c => by simp

@[simp] theorem innerEval_apply {κ : Type*} (f : κ → E) (v : E) (c : κ) :
    innerEval f v c = inner ℂ (f c) v := rfl

/-- `innerEval f (∑ a_c f_c) = G a`, with `G` the Gram matrix of `f`. -/
theorem innerEval_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → E) (a : κ → ℂ) :
    innerEval f (∑ c, a c • f c) = Matrix.toLin' (Matrix.gram ℂ f) a := by
  funext c
  simp only [innerEval_apply, inner_sum, inner_smul_right, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Matrix.gram_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `innerEval f` maps `span (range f)` onto the range of the Gram matrix of `f`. -/
theorem map_innerEval_span {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → E) :
    (Submodule.span ℂ (Set.range f)).map (innerEval f) =
      LinearMap.range (Matrix.toLin' (Matrix.gram ℂ f)) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
    exact ⟨a, (innerEval_sum f a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨∑ c, a c • f c, (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨a, rfl⟩,
      innerEval_sum f a⟩

/-- `innerEval f` is injective on `span (range f)`. -/
theorem injOn_innerEval_span {κ : Type*} (f : κ → E) :
    Set.InjOn (innerEval f) (Submodule.span ℂ (Set.range f)) := by
  intro v hv w hw h
  have hvw : v - w ∈ Submodule.span ℂ (Set.range f) := sub_mem hv hw
  refine sub_eq_zero.1 (Abstract.eq_zero_of_mem_span_of_inner_eq_zero hvw fun c => ?_)
  rw [inner_sub_right]
  exact sub_eq_zero.2 (congrFun h c)

/-- `map f (p ⊓ comap f q) = map f p ⊓ q`. -/
theorem map_inf_comap {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    (f : M →ₗ[ℂ] M') (p : Submodule ℂ M) (q : Submodule ℂ M') :
    (p ⊓ q.comap f).map f = p.map f ⊓ q := by
  ext y
  constructor
  · rintro ⟨x, ⟨hp, hq⟩, rfl⟩
    exact ⟨⟨x, hp, rfl⟩, hq⟩
  · rintro ⟨⟨x, hp, rfl⟩, hq⟩
    exact ⟨x, ⟨hp, hq⟩, rfl⟩

variable {N : ℕ} {q : Fin N → ℕ} {t : ℕ}

/-- Orthogonality, inside `permSpan`, to a subspace spanned (in `Hilb`) by permutation states. -/
theorem mem_orthC_iff {U : Submodule ℂ (permSpan q t)} {X : Set (Fin N → Perm (Fin t))}
    (hU : U.map (permSpan q t).subtype = Submodule.span ℂ (permStateN q t '' X)) (v : permSpan q t) :
    v ∈ Submodule.orthogonal (𝕜 := ℂ) (E := permSpan q t) U ↔
      ∀ c ∈ X, inner ℂ (permStateN q t c) (v : Hilb q t) = 0 := by
  rw [← Abstract.mem_orthogonal_span_image_iff, ← hU,
    Submodule.mem_orthogonal (𝕜 := ℂ) (E := permSpan q t), Submodule.mem_orthogonal]
  constructor
  · rintro h _ ⟨u, hu, rfl⟩
    have := h u hu
    rwa [Submodule.coe_inner] at this
  · intro h u hu
    rw [Submodule.coe_inner]
    exact h _ ⟨u, hu, rfl⟩

theorem ev_eq_comp (q : Fin N → ℕ) (t : ℕ) :
    ev q t = (innerEval (permStateN q t)).comp (permSpan q t).subtype := rfl

theorem range_ev (q : Fin N → ℕ) (t : ℕ) :
    LinearMap.range (ev q t) = (permSpan q t).map (innerEval (permStateN q t)) := by
  rw [ev_eq_comp, LinearMap.range_comp, Submodule.range_subtype]

/-- `T = ev⁻¹(ℂ^R)` (Remark after Lemma Jcomb). -/
theorem top_eq_comap (hq : ConfigObligations q) (t : ℕ) :
    (configTower q hq).top t = (vanishingOn (coderanged N t)ᶜ).comap (ev q t) := by
  ext v
  exact (configTop q hq t v).trans Iff.rfl

theorem mem_orthC_configW_iff (v : permSpan q t) :
    v ∈ Submodule.orthogonal (𝕜 := ℂ) (E := permSpan q t) (configW q t) ↔
      ∀ c, ⊥ < coinc c → inner ℂ (permStateN q t c) (v : Hilb q t) = 0 :=
  mem_orthC_iff (wEqSpan q t) v

/-- `K = ev⁻¹(ℂ^{R_0})`. -/
theorem configK_eq_comap (hq : ConfigObligations q) (t : ℕ) :
    configK q hq t = (vanishingOn (coderanged0 N t)ᶜ).comap (ev q t) := by
  ext v
  change _ ↔ ∀ c ∈ (coderanged0 N t)ᶜ, inner ℂ (permStateN q t c) (v : Hilb q t) = 0
  constructor
  · intro hv c hc
    have h1 := (configTop q hq t v).1 hv.1
    have h2 := (mem_orthC_configW_iff v).1 hv.2
    by_cases hR : c ∈ coderanged N t
    · exact h2 c (bot_lt_iff_ne_bot.2 fun h => hc ⟨hR, h⟩)
    · exact h1 c hR
  · intro h
    exact ⟨(configTop q hq t v).2 fun c hc => h c fun h' => hc h'.1,
      (mem_orthC_configW_iff v).2 fun c hc => h c fun h' => hc.ne' h'.2⟩

end SmallQ

open SmallQ

/-- **Prop. ev**: `ev` is injective (L301). -/
theorem evInjective : EvInjective (N := N) := by
  intro q t v w h
  exact Subtype.ext (injOn_innerEval_span (permStateN q t) v.2 w.2 h)

/-- **Prop. ev**: the image of `ev` is the range of the Gram matrix (L301). -/
theorem evRange : EvRange (N := N) := by
  intro q t
  rw [range_ev]
  exact map_innerEval_span (permStateN q t)

/-- **Prop. ev** (L301): `G_t = ⊗ₓ g_{qₓ}`. -/
theorem gramKron : GramKron (N := N) := by
  intro q t
  rw [gram_permStateN]
  rfl

/-- **Prop. ev**: `ev(T) = F_q^{⊗N} ∩ ℂ^R` (L297). -/
theorem evTop : EvTop (N := N) := by
  intro q hq t
  rw [top_eq_comap, Submodule.map_comap_eq, evRange]

/-- **Prop. ev**: `ev(K) = F_q^{⊗N} ∩ ℂ^{R_0}` (L297). -/
theorem evKernel : EvKernel (N := N) := by
  intro q hq t
  rw [configK_eq_comap, Submodule.map_comap_eq, evRange]

end BrauerLevels
