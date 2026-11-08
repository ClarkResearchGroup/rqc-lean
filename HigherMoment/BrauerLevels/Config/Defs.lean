import Mathlib
import BrauerLevels.PermDefs
import BrickworkGap.Coderanged.Statement

/-!
# The concrete tower of the note's §2: definitions (trust base)

Imports only Mathlib, `BrauerLevels.PermDefs` and `BrickworkGap.Coderanged.Statement`. Line numbers
refer to `BrauerLevels/note/main.tex`. Proofs are in `BrauerLevels/Config/Operator.lean`.

## Model

The space is `BrickworkGap.Hilb q t = ℂ^{Cfg q t}` with `N` sites of local dimensions `q : Fin N → ℕ`
(the note takes a constant `q`). A site index `x = (i, j) : Site q t` is read as the matrix entry
`X_{j i}` of an operator `X` on `(ℂ^q)^{⊗t}`: `j = x.2` is the ket (row) multi-index and `i = x.1` the
bra (column) multi-index. With BrickworkGap's convention `|σ⟩ ∝ ∑_i |i⟩ ⊗ |i ∘ σ⁻¹⟩` the state `|σ⟩` is
then the replica permutation `V_q(σ)` of L119 (`V(σ)_{j i} = [j = i ∘ σ⁻¹]`), up to the factor
`q^{-t/2}`. The maps of the operator model (L117–122) become:

* `L g`, the vectorization of `X ↦ V(g) X`: `(L g v)(i, j) = v(i, j ∘ g)` on each site;
* `R h`, the vectorization of `X ↦ X V(h)⁻¹`: `(R h v)(i, j) = v(i ∘ h, j)` on each site;
* `iota`, the vectorization of `Y ↦ Y ⊗ 1_q` on every site, the new factor being the last replica
  `Fin.last t`: `(iota v)(x) = v(restrict x) * ∏ₛ [ket_last = bra_last]`;
* `Tr := adjoint iota`, the partial trace over the last replica of every site;
* `iotaPow k`, the iterate `ι^{(k)} : Hilb q t → Hilb q (t + k)` of L45; `inclPow k`, the iterate
  `S_t → S_{t+k}` of `incl`.

With these index actions, `L g |c⟩ = |g c⟩` and `R h |c⟩ = |c h⁻¹⟩` hold on the nose (no inverse or
opposite is needed), and `L`, `R` are representations (`Operator.lean`).

## Configurations, coincidences, levels (L134–207)

* `cfgOf π`: configurations `c : Fin N → Perm (Fin t)` constant on the blocks of the partition `π`
  (`Setoid (Fin N)`, Mathlib order: `π ≤ σ` iff `π` is finer, as in the note, L172);
  `coinc c = Setoid.ker c`, the coincidence partition `π(c)` of L176;
* `S π`: the coincidence subspace `𝒮_{t,π}` (L174), the span of the product states `|c⟩`, `c ∈ cfgOf π`;
  `P π` its orthogonal projector (L175); `pairSetoid x y`, the partition `π_e` with one block `{x, y}`;
* `coderanged N t`: the coderanged configurations `R_t` of L196, no common matched pair;
* `HasMatching c k`: `c` has a common partial matching of size `k` (Lemma Jcomb, L194–195).
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ}

/-! ### The operator-model maps -/

/-- `L g`: the replica permutation `X ↦ V(g) X` on every site (L120), acting on ket indices:
`(L g v)(x) = v(i, j ∘ g)` site-wise, where `x s = (i, j)`. -/
def L {q : Fin N → ℕ} {t : ℕ} (g : Perm (Fin t)) : Hilb q t →ₗ[ℂ] Hilb q t where
  toFun v := WithLp.toLp 2 fun x => v fun s => ((x s).1, (x s).2 ∘ g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `R h`: the replica permutation `X ↦ X V(h)⁻¹` on every site (L120), acting on bra indices:
`(R h v)(x) = v(i ∘ h, j)` site-wise, where `x s = (i, j)`. -/
def R {q : Fin N → ℕ} {t : ℕ} (h : Perm (Fin t)) : Hilb q t →ₗ[ℂ] Hilb q t where
  toFun v := WithLp.toLp 2 fun x => v fun s => ((x s).1 ∘ h, (x s).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of a configuration index to the first `t` replicas. -/
def restrict {q : Fin N → ℕ} {t : ℕ} (x : Cfg q (t + 1)) : Cfg q t :=
  fun s => ((x s).1 ∘ Fin.castSucc, (x s).2 ∘ Fin.castSucc)

/-- `ι`: the vectorization of `Y ↦ Y ⊗ 1_q` on every site, the new factor being the last replica
(L122): `(iota v)(x) = v(restrict x) * ∏ₛ [bra_last = ket_last]`. -/
def iota {q : Fin N → ℕ} {t : ℕ} : Hilb q t →ₗ[ℂ] Hilb q (t + 1) where
  toFun v := WithLp.toLp 2 fun x =>
    v (restrict x) * ∏ s, if (x s).1 (Fin.last t) = (x s).2 (Fin.last t) then (1 : ℂ) else 0
  map_add' v w := by
    ext x
    simp [add_mul]
  map_smul' c v := by
    ext x
    simp [mul_assoc]

/-- `Tr := ι†` (L45), the partial trace over the last replica of every site (L122). -/
def Tr {q : Fin N → ℕ} {t : ℕ} : Hilb q (t + 1) →ₗ[ℂ] Hilb q t :=
  LinearMap.adjoint iota

/-- The iterate `ι^{(k)} = ι ∘ ⋯ ∘ ι : Hilb q t → Hilb q (t + k)` (L45), with `ι^{(0)} = id`. -/
def iotaPow {q : Fin N → ℕ} {t : ℕ} : (k : ℕ) → Hilb q t →ₗ[ℂ] Hilb q (t + k)
  | 0 => LinearMap.id
  | k + 1 => iota ∘ₗ iotaPow k

/-- The iterate `incl^{(k)} : S_t → S_{t+k}` (fixing the last `k` points), with `incl^{(0)} = id`. -/
def inclPow {t : ℕ} : (k : ℕ) → Perm (Fin t) → Perm (Fin (t + k))
  | 0, σ => σ
  | k + 1, σ => incl (inclPow k σ)

/-! ### Coincidence subspaces -/

/-- `𝒞_t(π)` (L174): configurations with `σ_x = σ_y` whenever `x ∼_π y`. -/
def cfgOf (t : ℕ) (π : Setoid (Fin N)) : Set (Fin N → Perm (Fin t)) :=
  {c | ∀ x y, π x y → c x = c y}

/-- The coincidence partition `π(c)` (L176): `x ∼ y` iff `σ_x = σ_y`. -/
def coinc {t : ℕ} (c : Fin N → Perm (Fin t)) : Setoid (Fin N) :=
  Setoid.ker c

/-- The coincidence subspace `𝒮_{t,π} = span{|c⟩ : c ∈ 𝒞_t(π)}` (L174). -/
def S (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)) : Submodule ℂ (Hilb q t) :=
  Submodule.span ℂ (permStateN q t '' cfgOf t π)

/-- The orthogonal projector `P_π` onto `𝒮_{t,π}` (L175). -/
def P (q : Fin N → ℕ) (t : ℕ) (π : Setoid (Fin N)) : Hilb q t →L[ℂ] Hilb q t :=
  (S q t π).starProjection

/-- The pair partition `π_e`, `e = {x, y}` (L175): its only non-singleton block is `{x, y}` (when
`x ≠ y`; it is `⊥` when `x = y`). It is the kernel of the map sending `y` to `x` and fixing the rest. -/
def pairSetoid (x y : Fin N) : Setoid (Fin N) :=
  Setoid.ker fun a => if a = y then x else a

/-! ### Labels -/

/-- The coderanged configurations `R_t` (L196): no `a, b` with `σ_x(b) = a` for every site `x`. -/
def coderanged (N t : ℕ) : Set (Fin N → Perm (Fin t)) :=
  {c | ¬ ∃ a b : Fin t, ∀ x, c x b = a}

/-- `c` has a common partial matching of size `k` (L194–195): distinct `a₁, …, a_k` and distinct
`b₁, …, b_k` with `σ_x(b_i) = a_i` for every site `x` and every `i`. -/
def HasMatching {t : ℕ} (c : Fin N → Perm (Fin t)) (k : ℕ) : Prop :=
  ∃ a b : Fin k ↪ Fin t, ∀ x i, c x (b i) = a i

end BrauerLevels
