import Mathlib
import BrauerLevels.PermDefs
import BrauerLevels.Config.Defs
import BrauerLevels.Config.Statement
import BrickworkGap.Coderanged.Statement

/-!
# The block-adapted basis at generic `q` (note §4, Theorem 4.1 "Block-adapted basis"): statements

Imports only Mathlib and the trust-base files `PermDefs`, `Config/Defs`, `Config/Statement` and
`BrickworkGap/Coderanged/Statement`; this file is the audit surface for §4. Line numbers refer to
`BrauerLevels/note/main.tex` (§4 is L231–288). Proofs: `Generic/Dual.lean` (duality, (F2), (a), (b)),
`Generic/ClosedForm.lean` ((c)), `Generic/Basis.lean` ((d)–(g)).

## Conventions (see `BrauerLevels/README.md`)

* Integer local dimensions, site-dependent: `q : Fin N → ℕ`; the note's constant `q` is the special case
  `q = fun _ => q`. The note's hypothesis `q > t-1` (L231, L238) is `∀ x, t ≤ q x` here. Under it the
  permutation states `[c] = permStateN q t c` are linearly independent (this is (F2), L399; proved,
  `GenericF2`), so `{[c]}` is a basis of the configuration space `permSpan q t` and no quotient is needed.
* Normalization. BrickworkGap's `[c] = ⊗ₓ |σₓ⟩` carries the factor `∏ₓ qₓ^{-t/2}`, so the Gram matrix is
  `genGram q t c c' = ∏ₓ qₓ^{cyc(σₓ⁻¹σ'ₓ) - t}` instead of the note's `∏ₓ q^{cyc(σₓ⁻¹σ'ₓ)}` (L139). Write
  `λ = ∏ₓ qₓ^{t/2}`; then `[c]_note = λ [c]`, `c*_note = λ⁻¹ c*`, `β_note = λ⁻¹ β`, and the single-site Gram
  matrix at dimension `Q` is `gram1 Q t = Q^{-t} g_Q` (`GenericGramOne`), so `Wg_Q` here is `Q^t` times the
  note's. All statements below are the note's after this rescaling; in particular the closed form (c) has
  the same shape, the factors `λ` cancelling (`∏_B Q_B^{t} = λ²`).
* The index shift of the README plays no role in §4 (everything is at a single level `t`).

## Main definitions

* `genGram q t` = `G_t` (L139), `cstar q t c` = `c*` (L233–234), the dual vectors, `⟨[c'], c*⟩ = δ_{cc'}`;
* `stratDual q t c` = `β_c = P_{π(c)} c*` (L235), the stratified duals;
* `genY q t π` = `Y_π = span{β_c : c ∈ R, π(c) = π}` (L246) and `genU q t π` = `U_π = ∑_{σ > π} 𝒮_σ` (L247);
* `blockCfg π ρ` = `c_ρ` (L242), the configuration equal to `ρ B` on the block `B` (`ρ : Quotient π → S_t`),
  and `blockDim q π B = ∏_{x ∈ B} qₓ` (the note's `q^{|B|}`).

All spaces are subspaces of the configuration space `permSpan q t`; `T = (configTower q hq).top t`.

## Main statements (Theorem 4.1, L237–275)

* `GenericF2` ((F2), L399), `GenericDual` (`⟨[c'], c*⟩ = δ`, L234).
* (a) `GenericBasisA`: `{c* : c ∈ R}` is a basis of `T`, `dim T = |R|`.
* (b) `GenericProjDual`: `P_π c*` is the unique vector of `𝒮_π` dual to `[c]` on `𝒞(π)`, or `0`.
* (c) `GenericBlockCfg` (`ρ ↦ c_ρ` is a bijection onto `𝒞(π)`), `GenericGramOne` (`gram1 Q t = Q^{cyc - t}`),
  `GenericGramBlock` (`G_t|_{𝒞(π)} = ⊗_B gram1 (Q_B) t`), `GenericClosedForm` (`P_π c*` for `c ∈ 𝒞(π)`),
  `GenericClosedFormBeta` (`β_c`).
* (d) `GenericY`: the `β_c`, `π(c) = π`, `c ∈ R`, are independent, and `Y_π = (𝒮_π ∩ T) ⊖ (U_π ∩ T)`.
* (e) `GenericSum`: `𝒮_π ∩ T = ⊕_{σ ≥ π} Y_σ`, `T = ⊕_π Y_π`; `GenericBasisBeta`: `{β_c : c ∈ R}` is a basis
  of `T` and `{β_c : c ∈ R, π(c) ≥ π}` spans `𝒮_π ∩ T`.
* (f) `GenericKernel`: `K = Y_{0̂} = span{c* : c ∈ R, π(c) = 0̂}`, `A = ⨆_{π > 0̂} Y_π`.
* (g) `GenericEquivariance`: `L(g) R(h) β_c = β_{g c h⁻¹}` (and the same for `c*`), and `R`, `π(·)` are
  invariant. The permutation-module isomorphisms `T ≅ ℂ[R]`, `Y_π ≅ ℂ[...]` of (g) are the consequence
  of this and (d)–(e) and are not stated separately.

Not formalized: the Remark "Copies and the `[μ, ν]` labels" (L277–288), which the note lists as numerically
verified only (L405). The real-`q` case (`q > t-1` not an integer) is not formalized (README).
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ}

/-! ### Definitions -/

/-- The Gram matrix `G_t(c, c') = ⟨[c], [c']⟩` of the configuration states (L139), in BrickworkGap's
normalization (`∏ₓ qₓ^{cyc(σₓ⁻¹σ'ₓ) - t}`). -/
def genGram (q : Fin N → ℕ) (t : ℕ) : Matrix (Fin N → Perm (Fin t)) (Fin N → Perm (Fin t)) ℂ :=
  Matrix.gram ℂ (permStateN q t)

/-- The dual vector `c* = ∑_{c'} (G_t⁻¹)_{c' c} [c']` (L233), an element of the configuration space.
(`⁻¹` is Mathlib's `Matrix.inv`; `G_t` is invertible when every `qₓ ≥ t`.) -/
def cstar (q : Fin N → ℕ) (t : ℕ) (c : Fin N → Perm (Fin t)) : permSpan q t :=
  ⟨∑ c', (genGram q t)⁻¹ c' c • permStateN q t c',
    Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c', rfl⟩)⟩

/-- The stratified dual `β_c = P_{π(c)} c*` (L235). -/
def stratDual (q : Fin N → ℕ) (t : ℕ) (c : Fin N → Perm (Fin t)) : permSpan q t :=
  configP q t (coinc c) (cstar q t c)

/-- `Y_π = span{β_c : c ∈ R, π(c) = π}` (L246). -/
def genY (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)) : Submodule ℂ (permSpan q t) :=
  Submodule.span ℂ (stratDual q t '' {c | c ∈ coderanged N t ∧ coinc c = π})

/-- `U_π = ∑_{σ > π} 𝒮_σ` (L247); it is `span{[c] : π(c) > π}` by `UEqSpan`. -/
def genU (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)) : Submodule ℂ (permSpan q t) :=
  ⨆ σ ∈ {σ | π < σ}, configS q t σ

/-- `c_ρ` (L242): the configuration equal to `ρ B` on each block `B` of `π`. -/
def blockCfg {t : ℕ} (π : Setoid (Fin N)) (ρ : Quotient π → Perm (Fin t)) : Fin N → Perm (Fin t) :=
  fun x => ρ (Quotient.mk π x)

open Classical in
/-- The block dimension `Q_B = ∏_{x ∈ B} qₓ` (the note's `q^{|B|}`, L242). -/
def blockDim (q : Fin N → ℕ) (π : Setoid (Fin N)) (B : Quotient π) : ℕ :=
  ∏ x ∈ Finset.univ.filter (fun x => Quotient.mk π x = B), q x

/-! ### (F2) and duality -/

/-- **(F2)** (L399), integer form: for `t ≤ qₓ` the permutation states are linearly independent. -/
def GenericF2 : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ), (∀ x, t ≤ q x) → LinearIndependent ℂ (permStateN q t)

/-- Duality (L234): `⟨[c'], c*⟩ = δ_{c c'}`. -/
def GenericDual : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ), (∀ x, t ≤ q x) → ∀ c c' : Fin N → Perm (Fin t),
    inner ℂ (permStateN q t c') (cstar q t c : Hilb q t) = if c' = c then 1 else 0

/-! ### Theorem 4.1 -/

/-- **Theorem 4.1 (a)** (L239): `{c* : c ∈ R}` is a basis of `T`; `dim T = |R|`. -/
def GenericBasisA : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ), (∀ x, t ≤ q x) →
    LinearIndependent ℂ (fun c : coderanged N t => cstar q t c) ∧
      Submodule.span ℂ (cstar q t '' coderanged N t) = (configTower q hq).top t ∧
      Module.finrank ℂ ((configTower q hq).top t) = Nat.card (coderanged N t)

/-- **Theorem 4.1 (b)** (L240): for `c ∈ 𝒞(π)`, `P_π c*` is the unique vector of `𝒮_π` with
`⟨[c'], P_π c*⟩ = δ_{cc'}` for all `c' ∈ 𝒞(π)`; for `c ∉ 𝒞(π)`, `P_π c* = 0`. -/
def GenericProjDual : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ), (∀ x, t ≤ q x) → ∀ (π : Setoid (Fin N)) (c : Fin N → Perm (Fin t)),
    (c ∈ cfgOf t π →
      configP q t π (cstar q t c) ∈ configS q t π ∧
      (∀ c' ∈ cfgOf t π, inner ℂ (permStateN q t c') (configP q t π (cstar q t c) : Hilb q t) =
        if c' = c then 1 else 0) ∧
      ∀ v ∈ configS q t π, (∀ c' ∈ cfgOf t π, inner ℂ (permStateN q t c') (v : Hilb q t) =
        if c' = c then 1 else 0) → v = configP q t π (cstar q t c)) ∧
    (c ∉ cfgOf t π → configP q t π (cstar q t c) = 0)

/-- **Theorem 4.1 (c)**, the identification `𝒞(π) ≅ S_t^π` (L242): `ρ ↦ c_ρ` is injective with image
`𝒞(π)`. -/
def GenericBlockCfg : Prop :=
  ∀ (t : ℕ) (π : Setoid (Fin N)),
    Function.Injective (blockCfg (t := t) π) ∧ Set.range (blockCfg (t := t) π) = cfgOf t π

/-- The single-site Gram matrix at dimension `Q` is `gram1 Q t σ τ = Q^{cyc(σ⁻¹τ)} / Q^t`, i.e. `Q^{-t}`
times the note's `g_Q(σ, τ) = Q^{cyc(σ⁻¹τ)}` (L242). No positivity is needed. -/
def GenericGramOne : Prop :=
  ∀ (Q t : ℕ) (σ τ : Perm (Fin t)), gram1 Q t σ τ = (Q : ℂ) ^ cyc (σ⁻¹ * τ) / (Q : ℂ) ^ t

open Classical in
/-- **Theorem 4.1 (c)** (L242): `G_t|_{𝒞(π)} = ⊗_{B ∈ π} g_{Q_B}`, i.e.
`G_t(c_ρ, c_ρ') = ∏_B gram1 (Q_B) t (ρ_B, ρ'_B)` with `Q_B = ∏_{x ∈ B} qₓ`. Holds for every `q`. -/
def GenericGramBlock : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)) (ρ ρ' : Quotient π → Perm (Fin t)),
    genGram q t (blockCfg π ρ) (blockCfg π ρ') = ∏ B, gram1 (blockDim q π B) t (ρ B) (ρ' B)

open Classical in
/-- **Theorem 4.1 (c)** (L242–244), for any `π` and `c = c_σ ∈ 𝒞(π)`:
`P_π c_σ* = ∑_{ρ ∈ S_t^π} ∏_B Wg_{Q_B}(σ_B, ρ_B) [c_ρ]` with `Wg_Q = (gram1 Q t)⁻¹`. -/
def GenericClosedForm : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ), (∀ x, t ≤ q x) → ∀ (π : Setoid (Fin N)) (σ : Quotient π → Perm (Fin t)),
    (configP q t π (cstar q t (blockCfg π σ)) : Hilb q t) =
      ∑ ρ : Quotient π → Perm (Fin t),
        (∏ B, (gram1 (blockDim q π B) t)⁻¹ (σ B) (ρ B)) • permStateN q t (blockCfg π ρ)

open Classical in
/-- **Theorem 4.1 (c)** (L243), the closed form of `β_c`: with `π = π(c)` and `σ_B` the common value of
`c` on the block `B` (`Setoid.kerLift c B`),
`β_c = ∑_{ρ ∈ S_t^{π(c)}} ∏_B Wg_{Q_B}(σ_B, ρ_B) [c_ρ]`. -/
def GenericClosedFormBeta : Prop :=
  ∀ (q : Fin N → ℕ) (t : ℕ), (∀ x, t ≤ q x) → ∀ c : Fin N → Perm (Fin t),
    (stratDual q t c : Hilb q t) =
      ∑ ρ : Quotient (coinc c) → Perm (Fin t),
        (∏ B, (gram1 (blockDim q (coinc c) B) t)⁻¹ (Setoid.kerLift c B) (ρ B)) •
          permStateN q t (blockCfg (coinc c) ρ)

/-- **Theorem 4.1 (d)** (L245–248): the `β_c` with `c ∈ R`, `π(c) = π` are linearly independent (so a
basis of `Y_π`), and `Y_π = (𝒮_π ∩ T) ⊖ (U_π ∩ T)`, the orthogonal complement taken in `permSpan`. -/
def GenericY : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ), (∀ x, t ≤ q x) → ∀ π : Setoid (Fin N),
    LinearIndependent ℂ (fun c : {c // c ∈ coderanged N t ∧ coinc c = π} => stratDual q t c.1) ∧
      genY q t π = (configS q t π ⊓ (configTower q hq).top t) ⊓
        Submodule.orthogonal (𝕜 := ℂ) (E := permSpan q t) (genU q t π ⊓ (configTower q hq).top t)

/-- **Theorem 4.1 (e)** (L249): `𝒮_π ∩ T = ⊕_{σ ≥ π} Y_σ` for every `π` (the family `σ ≥ π` being
independent), and `T = ⊕_π Y_π`. -/
def GenericSum : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ), (∀ x, t ≤ q x) →
    (∀ π : Setoid (Fin N), configS q t π ⊓ (configTower q hq).top t = ⨆ σ ∈ {σ | π ≤ σ}, genY q t σ) ∧
      (∀ π : Setoid (Fin N), iSupIndep fun σ : {σ : Setoid (Fin N) // π ≤ σ} => genY q t σ) ∧
      iSupIndep (genY q t) ∧ (⨆ π, genY q t π) = (configTower q hq).top t

/-- **Theorem 4.1 (e)** (L249): `{β_c : c ∈ R}` is a basis of `T`, and its subset `{β_c : c ∈ R, π(c) ≥ π}`
spans `𝒮_π ∩ T`. -/
def GenericBasisBeta : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ), (∀ x, t ≤ q x) →
    LinearIndependent ℂ (fun c : coderanged N t => stratDual q t c) ∧
      Submodule.span ℂ (stratDual q t '' coderanged N t) = (configTower q hq).top t ∧
      ∀ π : Setoid (Fin N), Submodule.span ℂ (stratDual q t '' {c | c ∈ coderanged N t ∧ π ≤ coinc c}) =
        configS q t π ⊓ (configTower q hq).top t

/-- **Theorem 4.1 (f)** (L250): `K = Y_{0̂} = span{c* : c ∈ R, π(c) = 0̂}` and `A = ⨆_{π > 0̂} Y_π`
(independent by `GenericSum`). -/
def GenericKernel : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ), (∀ x, t ≤ q x) →
    configK q hq t = genY q t ⊥ ∧
      genY q t ⊥ = Submodule.span ℂ (cstar q t '' {c | c ∈ coderanged N t ∧ coinc c = ⊥}) ∧
      configA q hq t = ⨆ π ∈ {π : Setoid (Fin N) | ⊥ < π}, genY q t π

/-- **Theorem 4.1 (g)** (L251): `L(g) R(h) c* = (g c h⁻¹)*`, `L(g) R(h) β_c = β_{g c h⁻¹}`, and `R`,
`π(·)` are invariant under `c ↦ g c h⁻¹`. Holds for every `q`. -/
def GenericEquivariance : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ) (g h : Perm (Fin t)) (c : Fin N → Perm (Fin t)),
    (configTower q hq).L t g ((configTower q hq).R t h (cstar q t c)) =
        cstar q t (fun x => g * c x * h⁻¹) ∧
      (configTower q hq).L t g ((configTower q hq).R t h (stratDual q t c)) =
        stratDual q t (fun x => g * c x * h⁻¹) ∧
      ((fun x => g * c x * h⁻¹) ∈ coderanged N t ↔ c ∈ coderanged N t) ∧
      coinc (fun x => g * c x * h⁻¹) = coinc c

end BrauerLevels
