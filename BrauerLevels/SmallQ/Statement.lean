import Mathlib
import BrauerLevels.PermDefs
import BrauerLevels.Levels.Statement
import BrauerLevels.Config.Defs
import BrauerLevels.Config.Statement
import BrickworkGap.Coderanged.Statement

/-!
# Integer `q < t` (note §5): statements

Imports only Mathlib and the trust-base files `PermDefs`, `Levels/Statement`, `Config/Defs`,
`Config/Statement` and `BrickworkGap/Coderanged/Statement`; this file is the audit surface for §5.
Line numbers refer to `BrauerLevels/note/main.tex`. Proofs are in `SmallQ/Eval.lean`
(Prop. ev), `SmallQ/Strata.lean` (Prop. strata), `SmallQ/NoGo.lean` (Prop. nogo), `SmallQ/Site.lean`
and `SmallQ/Count.lean` (Prop. site).

## Conventions

* `q : Fin N → ℕ` is any integer local dimension, site-dependent (the note's constant `q` is the
  special case). Nothing assumes `q < t`: the statements hold for every integer `q`.
* Index shift (README): the note's step `t-1 → t` is `t → t+1` here.
* The states are BrickworkGap's `permStateN`, normalized by `q^{-t/2}` per site, so the Gram matrix has
  entries `∏ₓ qₓ^{cyc(σₓ⁻¹σ'ₓ) - t}` (`BrickworkGap.GramFormula`), against the note's `∏ₓ q^{cyc}`
  (L139). For `qₓ ≥ 1` the two Gram matrices differ by the positive factor `∏ₓ qₓ^t`, so they have the
  same range (the note's `F_q^{⊗N}`), and all statements below are insensitive to this normalization.
  Likewise the block Gram matrix of `BlockGramKron` has entries `∏_B (∏_{x ∈ B} qₓ)^{cyc - t}`, the note's
  `∏_B (q^{|B|})^{cyc}` up to a positive factor.
* (F3) (the description of `ran g_q` by irreps, L291) and (F3') (the `q = 2` antisymmetrizer criterion,
  L292–293) are not formalized: the image of `ev` is stated as the range of the Gram matrix. (F3) and
  Schensted's theorem enter Prop. site only as the explicit hypothesis of `SiteNoAdaptedF3`, and (H)
  enters Prop. nogo as the explicit hypothesis `HypH`.
* The identification of the range of a Kronecker product with the tensor product of the ranges
  (`ran G_t = ⊗ₓ ran g_{qₓ}`, `ran G_t|_{𝒞(π)} = ⊗_B ran g_{q^{|B|}}`) is not formalized; `GramKron` and
  `BlockGramKron` state the entrywise matrix identities. Nor is the `q = 2` reading `d_t = Cat_t` of
  Prop. site (c) (L347; via (F3) and Schensted it says that 321-avoiding permutations are counted by
  Catalan numbers): `CatalanIneq` is only the arithmetic.

## Main definitions

* `ev q t` (L296): `ev v c = ⟨|c⟩, v⟩` on `permSpan q t`; `gramRange q t`, the range of the Gram matrix;
  `coderanged0 N t` `= R_0 = {c ∈ R : π(c) = 0̂}` (L297).
* `hatU q t π = ∑_{σ > π} 𝒮_σ`, `hatY q hq t π = (𝒮_π ∩ T) ⊖ (Û_π ∩ T)` (L305); `blockCfgS π ρ`, the
  configuration `c_ρ` equal to `ρ_B` on the block `B` (L242, L308); `evBlock q t π` (L308).
* `Pair N` (pairs `x < y`), `pairS e`, `veeF F` `= ∨F`, `HypH` (hypothesis (H), L325), `dMob`
  `= d^M` (L327).
* `Uab q t a b = span{[σ] : σ b = a}` (one site, L343); `HasDecSubseq`, `avoidCount` (L361).

## Main statements

* Prop. ev (L295–302): `EvInjective`, `EvRange`, `GramKron` (the Gram matrix is entrywise the Kronecker
  product `⊗ₓ g_{qₓ}`), `EvTop`, `EvKernel`.
* Prop. strata (L304–321): (a) `StrataSup`, `StrataActive`, `StrataKernel`; (b) `BlockGramKron` (the block Gram
  matrix is entrywise `⊗_B g_{∏_{x∈B} qₓ}`), `EvBlockInjective`, `EvBlockRange`, `EvBlockStratum`. Part (c) (`Ŷ_π = Y_π` for `q ≥ t`) is left to the integration with
  `Generic/`.
* Prop. nogo (L323–340): `NoGoMobius` (inclusion–exclusion form `dim A = d^M`), `NoGoMobiusKernel`
  (`dim K = dim T - d^M`), `AdaptedOfStrata` (the converse). The Möbius form `κ^M` (crosscut identity)
  and "the same holds in each copy" are not formalized.
* Prop. site (L342–368): (a) `SiteDim`; (b) `SiteDisjointLeft`, `SiteDisjointRight`; (c)
  `SiteNoAdapted` (double counting), `AvoidCountLt` (the fibre argument), `SiteDimLtF3` (`d_{t+1} <
  (t+1) d_t`) and `SiteNoAdaptedF3` (both with the (F3)+Schensted hypothesis), `CatalanIneq`.
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ}

/-- There are finitely many partitions of `Fin N`. -/
instance finite_setoid_fin (N : ℕ) : Finite (Setoid (Fin N)) :=
  Finite.of_injective (fun s : Setoid (Fin N) => (s.r : Fin N → Fin N → Prop))
    fun _ _ h => Setoid.ext fun x y => by simp only at h; rw [h]

/-! ### Proposition ev (L295–302) -/

/-- The evaluation map `ev(v)(c) = ⟨[c], v⟩` (L296) on the configuration space `permSpan q t`. -/
def ev (q : Fin N → ℕ) (t : ℕ) : permSpan q t →ₗ[ℂ] ((Fin N → Perm (Fin t)) → ℂ) where
  toFun v c := inner ℂ (permStateN q t c) (v : Hilb q t)
  map_add' v w := funext fun c => by simp
  map_smul' a v := funext fun c => by simp

/-- The range of the Gram matrix `G_t` (the note's `F_q^{⊗N}`, L296, L301). -/
def gramRange (q : Fin N → ℕ) (t : ℕ) : Submodule ℂ ((Fin N → Perm (Fin t)) → ℂ) :=
  LinearMap.range (Matrix.toLin' (Matrix.gram ℂ (permStateN q t)))

/-- `R_0 = {c ∈ R : π(c) = 0̂}` (L297). -/
def coderanged0 (N t : ℕ) : Set (Fin N → Perm (Fin t)) :=
  {c | c ∈ coderanged N t ∧ coinc c = ⊥}

/-- **Prop. ev**: `ev` is injective (L296, L301). -/
def EvInjective : Prop := ∀ (q : Fin N → ℕ) (t : ℕ), Function.Injective (ev q t)

/-- **Prop. ev**: the image of `ev` is the range of the Gram matrix (L296, L301). -/
def EvRange : Prop := ∀ (q : Fin N → ℕ) (t : ℕ), LinearMap.range (ev q t) = gramRange q t

/-- **Prop. ev** (L301): the Gram matrix is (entrywise) the Kronecker product `⊗ₓ g_{qₓ}` of the
one-site Gram matrices; the identification of its range with `⊗ₓ ran g_{qₓ}` is not formalized. -/
def GramKron : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ),
    Matrix.gram ℂ (permStateN q t) = Matrix.of fun c c' => ∏ x, gram1 (q x) t (c x) (c' x)

/-- **Prop. ev**: `ev(T) = F_q^{⊗N} ∩ ℂ^R` (L297). -/
def EvTop : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ),
    ((configTower q hq).top t).map (ev q t) = gramRange q t ⊓ vanishingOn (coderanged N t)ᶜ

/-- **Prop. ev**: `ev(K) = F_q^{⊗N} ∩ ℂ^{R_0}` (L297). -/
def EvKernel : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ),
    (configK q hq t).map (ev q t) = gramRange q t ⊓ vanishingOn (coderanged0 N t)ᶜ

/-! ### Proposition strata (L304–321) -/

/-- `Û_π = U_π = ∑_{σ > π} 𝒮_σ` (L246, L305). -/
def hatU (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)) : Submodule ℂ (permSpan q t) :=
  ⨆ σ ∈ {σ | π < σ}, configS q t σ

/-- `Ŷ_π = (𝒮_π ∩ T) ⊖ (U_π ∩ T)` (L305). -/
def hatY (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (π : Setoid (Fin N)) :
    Submodule ℂ (permSpan q t) :=
  (configS q t π ⊓ (configTower q hq).top t) ⊓
    Submodule.orthogonal (𝕜 := ℂ) (E := permSpan q t) (hatU q t π ⊓ (configTower q hq).top t)

/-- **Prop. strata (a)** (L307): `𝒮_π ∩ T = ∑_{σ ≥ π} Ŷ_σ`. -/
def StrataSup : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (π : Setoid (Fin N)),
    configS q t π ⊓ (configTower q hq).top t = ⨆ σ ∈ {σ | π ≤ σ}, hatY q hq t σ

/-- **Prop. strata (a)** (L307): `A = ∑_{π > 0̂} Ŷ_π`. -/
def StrataActive : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ),
    configA q hq t = ⨆ π ∈ {π : Setoid (Fin N) | ⊥ < π}, hatY q hq t π

/-- **Prop. strata (a)** (L307): `K = Ŷ_{0̂}`. -/
def StrataKernel : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ), configK q hq t = hatY q hq t ⊥

/-- The configuration `c_ρ` equal to `ρ_B` on each block `B` of `π` (L242). -/
def blockCfgS {t : ℕ} (π : Setoid (Fin N)) (ρ : Quotient π → Perm (Fin t)) : Fin N → Perm (Fin t) :=
  fun x => ρ (Quotient.mk π x)

/-- `ev_π(v)(ρ) = ⟨[c_ρ], v⟩` (L308). -/
def evBlock (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)) :
    permSpan q t →ₗ[ℂ] ((Quotient π → Perm (Fin t)) → ℂ) where
  toFun v ρ := inner ℂ (permStateN q t (blockCfgS π ρ)) (v : Hilb q t)
  map_add' v w := funext fun c => by simp
  map_smul' a v := funext fun c => by simp

open Classical in
/-- The range of the block Gram matrix `(⟨[c_ρ], [c_ρ']⟩)_{ρ ρ'}` (the note's `⊗_B F_{q^{|B|}}`, L308;
`BlockGramKron` gives the Kronecker form of the matrix, the identification of the range with the tensor
product of the ranges is not formalized). -/
def blockGramRange (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)) :
    Submodule ℂ ((Quotient π → Perm (Fin t)) → ℂ) :=
  LinearMap.range (Matrix.toLin' (Matrix.gram ℂ fun ρ => permStateN q t (blockCfgS π ρ)))

open Classical in
/-- **Prop. strata (b)**, proof (L242, L316): the block Gram matrix is (entrywise) the Kronecker product
`⊗_B g_{q_B}` with `q_B = ∏_{x ∈ B} qₓ` (the note's `q^{|B|}`). No extra factor appears with the
`q^{-t/2}`-per-site normalization: `∏_{x ∈ B} qₓ^{cyc - t} = q_B^{cyc - t}`. -/
def BlockGramKron : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)),
    Matrix.gram ℂ (fun ρ : Quotient π → Perm (Fin t) => permStateN q t (blockCfgS π ρ)) =
      Matrix.of fun ρ ρ' => ∏ B : Quotient π,
        gram1 (∏ x ∈ Finset.univ.filter (fun x => Quotient.mk π x = B), q x) t (ρ B) (ρ' B)

/-- **Prop. strata (b)** (L308, L316): `ev_π` is injective on `𝒮_π`. -/
def EvBlockInjective : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)), Set.InjOn (evBlock q t π) (configS q t π)

/-- **Prop. strata (b)** (L308, L316): `ev_π(𝒮_π)` is the range of the block Gram matrix. -/
def EvBlockRange : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)),
    (configS q t π).map (evBlock q t π) = blockGramRange q t π

/-- **Prop. strata (b)** (L309): `ev_π(Ŷ_π) = ⊗_B F_{q^{|B|}} ∩ ℂ^{{ρ : c_ρ ∈ R, π(c_ρ) = π}}`, with `⊗_B F_{q^{|B|}}` read as
the range of the block Gram matrix. -/
def EvBlockStratum : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (π : Setoid (Fin N)),
    (hatY q hq t π).map (evBlock q t π) = blockGramRange q t π ⊓
      vanishingOn {ρ | ¬ (blockCfgS π ρ ∈ coderanged N t ∧ coinc (blockCfgS π ρ) = π)}

/-! ### Proposition nogo (L323–340) -/

/-- Pairs `e = {x, y}`, written `x < y`. -/
abbrev Pair (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

/-- The partition `π_e` of a pair. -/
def pairS (e : Pair N) : Setoid (Fin N) := pairSetoid e.1.1 e.1.2

/-- `∨F` (L326): the finest partition in which every `e ∈ F` lies inside a block. -/
def veeF (F : Finset (Pair N)) : Setoid (Fin N) := ⨆ e ∈ F, pairS e

/-- Hypothesis (H) (L325): `⋂_{e ∈ F} (𝒮_e ∩ T) = 𝒮_{∨F} ∩ T` for every nonempty set `F` of pairs. -/
def HypH (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) : Prop :=
  ∀ F : Finset (Pair N), F.Nonempty →
    ⨅ e ∈ F, (configS q t (pairS e) ⊓ (configTower q hq).top t) =
      configS q t (veeF F) ⊓ (configTower q hq).top t

/-- `d^M = ∑_{∅ ≠ F} (-1)^{|F|+1} dim(𝒮_{∨F} ∩ T)` (L327). -/
def dMob (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) : ℤ :=
  ∑ F ∈ (Finset.univ : Finset (Pair N)).powerset with F.Nonempty,
    (-1) ^ (F.card + 1) *
      (Module.finrank ℂ (configS q t (veeF F) ⊓ (configTower q hq).top t : Submodule ℂ _) : ℤ)

/-- **Prop. nogo** (L326–327): under (H), if a basis `B` of `A` spans every `𝒮_e ∩ T` by a subset, then
`dim A = d^M`. -/
def NoGoMobius : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ), HypH q hq t →
    ∀ (ι : Type) [Fintype ι] (B : ι → permSpan q t), LinearIndependent ℂ B →
      Submodule.span ℂ (Set.range B) = configA q hq t →
      (∀ e : Pair N, ∃ s : Set ι,
        Submodule.span ℂ (B '' s) = configS q t (pairS e) ⊓ (configTower q hq).top t) →
      (Module.finrank ℂ (configA q hq t) : ℤ) = dMob q hq t

/-- **Prop. nogo** (L328), equivalent form: `dim K = dim T - d^M`. -/
def NoGoMobiusKernel : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ), HypH q hq t →
    ∀ (ι : Type) [Fintype ι] (B : ι → permSpan q t), LinearIndependent ℂ B →
      Submodule.span ℂ (Set.range B) = configA q hq t →
      (∀ e : Pair N, ∃ s : Set ι,
        Submodule.span ℂ (B '' s) = configS q t (pairS e) ⊓ (configTower q hq).top t) →
      (Module.finrank ℂ (configK q hq t) : ℤ) =
        (Module.finrank ℂ ((configTower q hq).top t) : ℤ) - dMob q hq t

/-- The partitions `π > 0̂`, as a finset. -/
def posPart (N : ℕ) : Finset (Setoid (Fin N)) := (Set.toFinite {π : Setoid (Fin N) | ⊥ < π}).toFinset

/-- **Prop. nogo**, converse (L330): if `∑_{π > 0̂} dim Ŷ_π = dim A`, then the union of bases `b π` of the
`Ŷ_π`, `π > 0̂`, is a basis of `A` that spans every `𝒮_π ∩ T`, `π > 0̂` (in particular every
`𝒮_e ∩ T`), by a subset. -/
def AdaptedOfStrata : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (ι : Setoid (Fin N) → Type)
    [∀ π, Fintype (ι π)] (b : ∀ π, ι π → permSpan q t),
    (∀ π, LinearIndependent ℂ (b π)) →
    (∀ π, Submodule.span ℂ (Set.range (b π)) = hatY q hq t π) →
    ∑ π ∈ posPart N, Module.finrank ℂ (hatY q hq t π) = Module.finrank ℂ (configA q hq t) →
    LinearIndependent ℂ (fun p : (Σ π : posPart N, ι π) => b p.1 p.2) ∧
      Submodule.span ℂ (Set.range fun p : (Σ π : posPart N, ι π) => b p.1 p.2) = configA q hq t ∧
      ∀ π : Setoid (Fin N), ⊥ < π → ∃ s : Set (Σ π : posPart N, ι π),
        Submodule.span ℂ ((fun p : (Σ π : posPart N, ι π) => b p.1 p.2) '' s) =
          configS q t π ⊓ (configTower q hq).top t

/-! ### Proposition site (L342–368), one site -/

/-- `U_ab = span{[σ] : σ(b) = a}` (L343), one site of dimension `q`, as a subspace of `Hilb`. -/
def Uab (q t : ℕ) (a b : Fin t) : Submodule ℂ (Hilb (fun _ : Fin 1 => q) t) :=
  Submodule.span ℂ ((fun σ : Perm (Fin t) => permStateN (fun _ : Fin 1 => q) t fun _ => σ) ''
    {σ | σ b = a})

/-- **Prop. site (a)** (L345): `dim U_ab = d_{t-1}` (shifted: `U_ab ⊆ 𝒮_{t+1}` has dimension
`d_t = dim 𝒮_t`), for `q ≥ 1`. -/
def SiteDim : Prop :=
  ∀ (q t : ℕ), 1 ≤ q → ∀ a b : Fin (t + 1),
    Module.finrank ℂ (Uab q (t + 1) a b) = Module.finrank ℂ (permSpan (fun _ : Fin 1 => q) t)

/-- **Prop. site (b)** (L346): `U_ab ∩ U_{a'b} = 0` for `a ≠ a'`, when `q ≥ 2`. -/
def SiteDisjointLeft : Prop :=
  ∀ (q t : ℕ), 2 ≤ q → ∀ a a' b : Fin t, a ≠ a' → Uab q t a b ⊓ Uab q t a' b = ⊥

/-- **Prop. site (b)** (L346): `U_ab ∩ U_{ab'} = 0` for `b ≠ b'`, when `q ≥ 2`. -/
def SiteDisjointRight : Prop :=
  ∀ (q t : ℕ), 2 ≤ q → ∀ a b b' : Fin t, b ≠ b' → Uab q t a b ⊓ Uab q t a b' = ⊥

/-- **Prop. site (c)** (L347, L365–366), double counting: if `d_{t+1} < (t+1) d_t` and `q ≥ 2`, no basis of
`𝒮_{t+1}` spans every `U_ab` by a subset. -/
def SiteNoAdapted : Prop :=
  ∀ (q t : ℕ), 2 ≤ q →
    Module.finrank ℂ (permSpan (fun _ : Fin 1 => q) (t + 1)) <
      (t + 1) * Module.finrank ℂ (permSpan (fun _ : Fin 1 => q) t) →
    ¬ ∃ (ι : Type) (_ : Fintype ι) (B : ι → Hilb (fun _ : Fin 1 => q) (t + 1)),
      LinearIndependent ℂ B ∧
        Submodule.span ℂ (Set.range B) = permSpan (fun _ : Fin 1 => q) (t + 1) ∧
        ∀ a b : Fin (t + 1), ∃ s : Set ι, Submodule.span ℂ (B '' s) = Uab q (t + 1) a b

/-- `σ` (in one-line notation `σ(0), σ(1), …`) has a decreasing subsequence of length `k`. -/
def HasDecSubseq {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ StrictAnti (σ ∘ f)

open Classical in
/-- The number of `σ ∈ S_n` with no decreasing subsequence of length `k` (L361). -/
def avoidCount (n k : ℕ) : ℕ := Fintype.card {σ : Perm (Fin n) // ¬ HasDecSubseq σ k}

/-- **Prop. site (c)**, the fibre argument (L363–364): for `1 ≤ q ≤ t`,
`#{σ ∈ S_{t+1} avoiding q+1} < (t+1) · #{σ ∈ S_t avoiding q+1}`. -/
def AvoidCountLt : Prop :=
  ∀ q t : ℕ, 1 ≤ q → q ≤ t → avoidCount (t + 1) (q + 1) < (t + 1) * avoidCount t (q + 1)

/-- **Prop. site (c)** (L347, L361–364), first claim: with (F3) and Schensted's theorem as the explicit
hypothesis `d_s = #{σ ∈ S_s with no decreasing subsequence of length q+1}` for `s = t, t+1`, if
`1 ≤ q < t+1` then `d_{t+1} < (t+1) d_t`. -/
def SiteDimLtF3 : Prop :=
  ∀ (q t : ℕ), 1 ≤ q → q < t + 1 →
    (∀ s ∈ ({t, t + 1} : Finset ℕ),
      Module.finrank ℂ (permSpan (fun _ : Fin 1 => q) s) = avoidCount s (q + 1)) →
    Module.finrank ℂ (permSpan (fun _ : Fin 1 => q) (t + 1)) <
      (t + 1) * Module.finrank ℂ (permSpan (fun _ : Fin 1 => q) t)

/-- **Prop. site (c)** (L347, L361), with (F3) and Schensted's theorem as the explicit hypothesis
`d_s = #{σ ∈ S_s with no decreasing subsequence of length q+1}` for `s = t, t+1`: if `2 ≤ q < t+1`, no
basis of `𝒮_{t+1}` spans every `U_ab` by a subset. -/
def SiteNoAdaptedF3 : Prop :=
  ∀ (q t : ℕ), 2 ≤ q → q < t + 1 →
    (∀ s ∈ ({t, t + 1} : Finset ℕ),
      Module.finrank ℂ (permSpan (fun _ : Fin 1 => q) s) = avoidCount s (q + 1)) →
    ¬ ∃ (ι : Type) (_ : Fintype ι) (B : ι → Hilb (fun _ : Fin 1 => q) (t + 1)),
      LinearIndependent ℂ B ∧
        Submodule.span ℂ (Set.range B) = permSpan (fun _ : Fin 1 => q) (t + 1) ∧
        ∀ a b : Fin (t + 1), ∃ s : Set ι, Submodule.span ℂ (B '' s) = Uab q (t + 1) a b

/-- **Prop. site (c)** (L347), the `q = 2` arithmetic: `Cat_t < t Cat_{t-1} ⟺ (t-1)(t-2) > 0`, written
with `t = n + 1`. -/
def CatalanIneq : Prop := ∀ n : ℕ, catalan (n + 1) < (n + 1) * catalan n ↔ 0 < n * (n - 1)

end BrauerLevels
