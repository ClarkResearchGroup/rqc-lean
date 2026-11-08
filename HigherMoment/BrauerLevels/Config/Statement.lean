import Mathlib
import BrauerLevels.PermDefs
import BrauerLevels.Levels.Statement
import BrauerLevels.Config.Defs

/-!
# The configuration tower and the kernel/active split (note §2–3): statements

Imports only Mathlib and the trust-base files `PermDefs`, `Levels/Statement`, `Config/Defs`; this file
is the audit surface for §2–3. Line numbers refer to `BrauerLevels/note/main.tex`. Proofs are in
`Config/Tower.lean` (the tower, Corollary adj, Lemma Padm), `Config/Jcomb.lean` (Lemma Jcomb and the
Remark after it) and `Config/Split.lean` (Proposition split).

## How the tower is defined here

The configuration tower (L135–169) has `H t = permSpan q t` (README: integer `q`, no quotient) and the
restrictions of `L`, `R`, `iota` of `Config/Defs.lean`. A `Tower` needs proofs (invariance of
`permSpan`, unitarity, (A1)), and these live in the proof file `Config/Operator.lean`, which a
Statement file may not import. So `configTower q hq` takes these facts as an argument
`hq : ConfigObligations q`, a `Prop`-valued structure that only lists them; the data of the tower
(`H`, `L`, `R`, `ι`) do not depend on `hq`. The obligations hold for every `q`
(`ConfigObligationsHold`), so every statement below is of the form `∀ hq, …` and is not vacuous.
The restricted projectors `configP q t π` (the note's `P_π` on `𝒮_t`) and subspaces `configS q t π`
(the note's `𝒮_{t,π}`) need no obligation.

## Main definitions

* `ConfigObligations q`, `configTower q hq` (L135–169); `configP q t π`, `configS q t π` (L171–179);
* `configW q t` `= ∑_{e} 𝒮_e` (sum over pairs `x ≠ y`), `configK q hq t = T ⊓ Wᗮ`,
  `configA q hq t = T ⊓ W` (§3, L211).

## Main statements

* `ConfigObligationsHold`; `ConfigA2` (Corollary adj, (A2), L166); `ConfigTrEq` (the tower's `Tr` is
  the restriction of `Tr` on `Hilb`, L164); `ConfigTrPtrace` (`Tr` is the partial trace over the last
  replica, L164, L168); `ConfigInnerIota` (`⟨ι u, ι u'⟩ = ∏ₓ qₓ ⟨u, u'⟩`, L165); `ConfigIotaInjective`.
* `ConfigJcomb` (Lemma Jcomb, L193–201), for every `k` (both sides are `0` when `k > t`);
  `ConfigJOne` (L197) and `ConfigTop` (Remark, first equality, L204).
* `ConfigPadm` (Lemma Padm, L181–191).
* Proposition split (L209–228): (a) `SplitProjComm`, `SplitSupInf`; (b) `SplitOrth`, `SplitActive`,
  `SplitActiveImage`, `SplitPImage` (stated for every partition `π`, not only pairs); (c) `SplitKill`, `SplitAlgebra`;
  `WEqSpan` (`W = span{|c⟩ : π(c) > 0̂}`, L211) and `UEqSpan` (`∑_{σ > π} 𝒮_σ = span{|c⟩ : π(c) > π}`, for §4). The last sentence of the proposition
  (restriction to `S_t × S_t`-isotypic components) is not formalized.
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ}

/-- The facts needed to build the configuration tower (all proved in `Config/Operator.lean`, see
`ConfigObligationsHold`): `L`, `R`, `ι` preserve `permSpan`, `L` and `R` are unitary, and (A1). -/
structure ConfigObligations (q : Fin N → ℕ) : Prop where
  L_mem : ∀ t (g : Perm (Fin t)), ∀ v ∈ permSpan q t, L g v ∈ permSpan q t
  R_mem : ∀ t (h : Perm (Fin t)), ∀ v ∈ permSpan q t, R h v ∈ permSpan q t
  iota_mem : ∀ t, ∀ v ∈ permSpan q t, (iota v : Hilb q (t + 1)) ∈ permSpan q (t + 1)
  inner_L : ∀ t (g : Perm (Fin t)) (v w : Hilb q t), inner ℂ (L g v) w = inner ℂ v (L g⁻¹ w)
  inner_R : ∀ t (h : Perm (Fin t)) (v w : Hilb q t), inner ℂ (R h v) w = inner ℂ v (R h⁻¹ w)
  iota_L : ∀ t (g : Perm (Fin t)) (v : Hilb q t), iota (L g v) = L (incl g) (iota v)
  iota_R : ∀ t (h : Perm (Fin t)) (v : Hilb q t), iota (R h v) = R (incl h) (iota v)

/-- The configuration tower (L135–169): `H t = permSpan q t` with the restrictions of `L`, `R`, `ι`. -/
def configTower (q : Fin N → ℕ) (hq : ConfigObligations q) : Tower where
  H t := permSpan q t
  L t :=
    { toFun := fun g => (L g).restrict (hq.L_mem t g)
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl }
  R t :=
    { toFun := fun h => (R h).restrict (hq.R_mem t h)
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl }
  L_comm_R _ _ _ := LinearMap.ext fun _ => rfl
  L_unitary t g := by
    symm
    refine (LinearMap.eq_adjoint_iff (𝕜 := ℂ) (E := permSpan q t) (F := permSpan q t) _ _).2 ?_
    intro v w
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Submodule.coe_inner, Submodule.coe_inner]
    exact (hq.inner_L t g⁻¹ v w).trans (by rw [inv_inv]; rfl)
  R_unitary t h := by
    symm
    refine (LinearMap.eq_adjoint_iff (𝕜 := ℂ) (E := permSpan q t) (F := permSpan q t) _ _).2 ?_
    intro v w
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Submodule.coe_inner, Submodule.coe_inner]
    exact (hq.inner_R t h⁻¹ v w).trans (by rw [inv_inv]; rfl)
  ι t := iota.restrict (hq.iota_mem t)
  A1_L t g := LinearMap.ext fun v => Subtype.ext (hq.iota_L t g v)
  A1_R t h := LinearMap.ext fun v => Subtype.ext (hq.iota_R t h v)

/-- `P_π` restricted to the configuration space `permSpan q t` (L175). -/
def configP (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)) : Module.End ℂ (permSpan q t) :=
  (P q t π : Hilb q t →ₗ[ℂ] Hilb q t).restrict fun v _ =>
    Submodule.span_mono (Set.image_subset_range _ _) ((S q t π).starProjection_apply_mem v)

/-- The coincidence subspace `𝒮_{t,π}` (L174) as a subspace of the configuration space. -/
def configS (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)) : Submodule ℂ (permSpan q t) :=
  (S q t π).comap (permSpan q t).subtype

/-- `W = ∑_e 𝒮_e` (L211), the sum over the pairs `e = {x, y}`, `x ≠ y`. -/
def configW (q : Fin N → ℕ) (t : ℕ) : Submodule ℂ (permSpan q t) :=
  ⨆ (x : Fin N) (y : Fin N) (_ : x ≠ y), configS q t (pairSetoid x y)

/-- The kernel `K = T ∩ Wᗮ` (L211). -/
def configK (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) : Submodule ℂ (permSpan q t) :=
  (configTower q hq).top t ⊓ Submodule.orthogonal (𝕜 := ℂ) (E := permSpan q t) (configW q t)

/-- The active part `A = T ∩ W` (L211). -/
def configA (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) : Submodule ℂ (permSpan q t) :=
  (configTower q hq).top t ⊓ configW q t

/-! ### The tower and Corollary adj (L159–169) -/

/-- The obligations hold, so `configTower q hq` exists for every `q`. -/
def ConfigObligationsHold : Prop := ∀ (N : ℕ) (q : Fin N → ℕ), ConfigObligations q

/-- **Corollary adj**, (A2) (L166). -/
def ConfigA2 : Prop := ∀ (q : Fin N → ℕ) (hq : ConfigObligations q), (configTower q hq).A2

/-- **Corollary adj** (L164): the tower's `Tr = ι†` is the restriction of `Tr = ι†` on `Hilb`
(`Config/Defs.lean`). The partial-trace content is `ConfigTrPtrace`. -/
def ConfigTrEq : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (w : permSpan q (t + 1)),
    (permSpan q t).subtype ((configTower q hq).Tr t w) = Tr (w : Hilb q (t + 1))

/-- **Corollary adj** (L164, L168): the tower's `Tr = ι†` is the partial trace over the last
replica of every site, `(Tr w)(y) = ∑_a w(y, a)`, where `(y, a)` extends the ket and the bra of
each site `s` by the same value `a s` on the last replica. -/
def ConfigTrPtrace : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (w : permSpan q (t + 1)) (y : Cfg q t),
    (permSpan q t).subtype ((configTower q hq).Tr t w) y =
      ∑ a : (s : Fin N) → Fin (q s), (w : Hilb q (t + 1)) (fun s =>
        (Fin.snoc (α := fun _ => Fin (q s)) (y s).1 (a s),
          Fin.snoc (α := fun _ => Fin (q s)) (y s).2 (a s)))

/-- **Corollary adj** (L165): `⟨ι u, ι u'⟩ = (∏ₓ qₓ) ⟨u, u'⟩`. -/
def ConfigInnerIota : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (u u' : permSpan q t),
    inner ℂ ((configTower q hq).ι t u) ((configTower q hq).ι t u') =
      ((∏ x, q x : ℕ) : ℂ) * inner ℂ u u'

/-- **Corollary adj** (L165): `ι` is injective when every `qₓ ≥ 1`. -/
def ConfigIotaInjective : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q), (∀ x, 0 < q x) → ∀ t,
    Function.Injective ((configTower q hq).ι t)

/-! ### Lemma Jcomb (L193–201) and the Remark after it (L204) -/

/-- **Lemma Jcomb.** `J^{(k)}_t = span{|c⟩ : c has a common partial matching of size k}`, as subspaces
of `Hilb q t`. Holds for every `k` (for `k > t` both sides are `0`). -/
def ConfigJcomb : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t k : ℕ),
    ((configTower q hq).J t k).map (permSpan q t).subtype =
      Submodule.span ℂ (permStateN q t '' {c | HasMatching c k})

/-- **Lemma Jcomb**, `k = 1` (L197): `J^{(1)}_t = span{|c⟩ : c ∉ R_t}`. -/
def ConfigJOne : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ),
    ((configTower q hq).J t 1).map (permSpan q t).subtype =
      Submodule.span ℂ (permStateN q t '' (coderanged N t)ᶜ)

/-- **Remark** (L204): `T_t = {v : ⟨|c⟩, v⟩ = 0 for all c ∉ R_t}`. -/
def ConfigTop : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (v : permSpan q t),
    v ∈ (configTower q hq).top t ↔
      ∀ c ∉ coderanged N t, inner ℂ (permStateN q t c) (v : Hilb q t) = 0

/-! ### Lemma Padm (L181–191) -/

/-- **Lemma Padm.** For each partition `π`, the family `t ↦ P_π` is admissible. -/
def ConfigPadm : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (π : Setoid (Fin N)),
    (configTower q hq).Admissible fun t => configP q t π

/-! ### Proposition split (L209–228) -/

/-- **Prop. split (a).** `P_T` commutes with every `P_π`. -/
def SplitProjComm : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (π : Setoid (Fin N)) (v : permSpan q t),
    ((configTower q hq).top t).starProjection (configP q t π v) =
      configP q t π (((configTower q hq).top t).starProjection v)

/-- **Prop. split (a).** `(∑_{σ ∈ Π} 𝒮_σ) ∩ T = ∑_{σ ∈ Π} (𝒮_σ ∩ T)`. -/
def SplitSupInf : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (ps : Set (Setoid (Fin N))),
    (⨆ σ ∈ ps, configS q t σ) ⊓ (configTower q hq).top t =
      ⨆ σ ∈ ps, (configS q t σ ⊓ (configTower q hq).top t)

/-- **Prop. split (b).** `T = A ⊕ K` orthogonally. -/
def SplitOrth : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ),
    Submodule.IsOrtho (𝕜 := ℂ) (E := permSpan q t) (configA q hq t) (configK q hq t) ∧ configA q hq t ⊔ configK q hq t = (configTower q hq).top t

/-- **Prop. split (b).** `A = ∑_e (𝒮_e ∩ T)`. -/
def SplitActive : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ),
    configA q hq t =
      ⨆ (x : Fin N) (y : Fin N) (_ : x ≠ y), configS q t (pairSetoid x y) ⊓ (configTower q hq).top t

/-- **Prop. split (b).** `A = ∑_e P_e T` (the first equality of (b)). -/
def SplitActiveImage : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ),
    configA q hq t =
      ⨆ (x : Fin N) (y : Fin N) (_ : x ≠ y),
        ((configTower q hq).top t).map (configP q t (pairSetoid x y))

/-- **Prop. split (b).** `P_π T = 𝒮_π ∩ T` (the note states it for pairs `π = π_e`). -/
def SplitPImage : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (π : Setoid (Fin N)),
    ((configTower q hq).top t).map (configP q t π) = configS q t π ⊓ (configTower q hq).top t

/-- **Prop. split (c).** `P_e K = 0` and `P_e T ⊆ A` for every pair `e = {x, y}`, `x ≠ y`. -/
def SplitKill : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (x y : Fin N), x ≠ y →
    (∀ v ∈ configK q hq t, configP q t (pairSetoid x y) v = 0) ∧
      ∀ v ∈ (configTower q hq).top t, configP q t (pairSetoid x y) v ∈ configA q hq t

/-- **Prop. split (c).** Every element of the non-unital algebra generated by the `P_e` (the
noncommutative polynomials in the `P_e` without constant term) vanishes on `K` and preserves `A`. -/
def SplitAlgebra : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ),
    ∀ f ∈ NonUnitalAlgebra.adjoin ℂ
        {f : Module.End ℂ (permSpan q t) | ∃ x y : Fin N, x ≠ y ∧ f = configP q t (pairSetoid x y)},
      (∀ v ∈ configK q hq t, f v = 0) ∧ ∀ v ∈ configA q hq t, f v ∈ configA q hq t

/-- `W = span{|c⟩ : π(c) > 0̂}` (L211), as subspaces of `Hilb q t`. -/
def WEqSpan : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ),
    (configW q t).map (permSpan q t).subtype =
      Submodule.span ℂ (permStateN q t '' {c | ⊥ < coinc c})

/-- `U_π := ∑_{σ > π} 𝒮_σ = span{|c⟩ : π(c) > π}` (used in §4), as subspaces of `Hilb q t`;
`WEqSpan` is the case `π = 0̂` up to `W = ∑_e 𝒮_e`. -/
def UEqSpan : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)),
    (⨆ σ ∈ {σ | π < σ}, configS q t σ).map (permSpan q t).subtype =
      Submodule.span ℂ (permStateN q t '' {c | π < coinc c})

end BrauerLevels
