import Mathlib

/-!
# Theorem 34 of arXiv 2411.13739 (characterization of the co-deranged subspace): statements

Paper: J. Allen, D. Belkin, B. K. Clark, *Conditional t-independent spectral gap for random quantum
circuits and implications for t-design depths*, arXiv:2411.13739v2. Theorems, lemmas, corollaries and
definitions share one counter; the numbers below are the paper's (see `BrickworkGap/paper/numbering.txt`;
line numbers refer to `BrickworkGap/paper/main.tex`).

This file imports only Mathlib and is the audit surface for the results it states. Proofs are in
`BrickworkGap/Coderanged/Proof.lean`.

## Setting and conventions

* One site of local dimension `q` carrying `2t` copies: the space `ℂ^{(Fin t → Fin q) × (Fin t → Fin q)}`
  (ket multi-index `i`, bra multi-index `j`), here `EuclideanSpace ℂ (Site q t)`.
* Permutation state (L289–292): `|σ⟩ = q^{-t/2} ∑_i |i⟩ ⊗ |σ(i)⟩`, where `σ` reorders the entries of `i`;
  we take `σ(i) = i ∘ σ⁻¹`. Then `⟨σ|τ⟩ = q^{-|σ⁻¹τ|}` (L298), stated below as `GramFormula`.
* `N` sites with local dimensions `q : Fin N → ℕ`. A configuration is a function
  `(i : Fin N) → Site (q i) t`, and the product state `|σ₁, …, σ_N⟩` is the pointwise product.
* Weingarten matrix. The paper uses the pseudo-normalized Weingarten function of Collins (L294–297),
  `W_{στ} = Wg(σ⁻¹τ, q)`, which is the Moore–Penrose pseudo-inverse of the Gram matrix
  `G_{στ} = ⟨σ|τ⟩` (the ordinary inverse when `t ≤ q`). We do not construct it from characters; instead
  `IsWeingarten q t W` says that `W` satisfies the four Penrose equations for `G`, which determine `W`
  uniquely. `WeingartenExistsUnique` shows this hypothesis is satisfiable, and `WeingartenInv` that it is
  `G⁻¹` when `t ≤ q`.
* Co-basis (Definition 32, L675–681): `|σ̃⟩ = ∑_τ Wg(σ⁻¹τ)|τ⟩ = ∑_τ W_{στ} |τ⟩`, and on `N` sites
  `|σ̃₁, …, σ̃_N⟩` is the product of single-site co-basis states (with the site's own `q`).
* `X_{στ}(q, t) = ⟨σ|τ̃⟩` (L689–691) and `X(q⃗, t) = ⊗ᵢ X(qᵢ, t)` (L692).
* "Orthogonal complement of the non-deranged subspace" is taken inside the span of all permutation
  product states (the space the moment operators act on); the paper leaves the ambient space implicit.
-/

open Equiv Matrix

noncomputable section

namespace BrickworkGap

/-! ### Single site -/

/-- Index set of the `2t`-copy space of one site with local dimension `q`. -/
abbrev Site (q t : ℕ) : Type := (Fin t → Fin q) × (Fin t → Fin q)

/-- The permutation state `|σ⟩ = q^{-t/2} ∑_i |i⟩ ⊗ |i ∘ σ⁻¹⟩` (L289–292). -/
def permState (q t : ℕ) (σ : Perm (Fin t)) : EuclideanSpace ℂ (Site q t) :=
  WithLp.toLp 2 fun x => if x.2 = x.1 ∘ σ.symm then (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) else 0

/-- Gram matrix `G_{στ} = ⟨σ|τ⟩` of the single-site permutation states. -/
def gram1 (q t : ℕ) : Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ :=
  Matrix.gram ℂ (permState q t)

/-- `W` is the (pseudo-normalized) Weingarten matrix: the Moore–Penrose pseudo-inverse of `gram1 q t`,
characterized by the four Penrose equations. -/
def IsWeingarten (q t : ℕ) (W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ) : Prop :=
  gram1 q t * W * gram1 q t = gram1 q t ∧ W * gram1 q t * W = W ∧
    (gram1 q t * W)ᴴ = gram1 q t * W ∧ (W * gram1 q t)ᴴ = W * gram1 q t

/-- Single-site co-basis state `|σ̃⟩ = ∑_τ W_{στ} |τ⟩` (Definition 32). -/
def cobasis1 (q t : ℕ) (W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ) (σ : Perm (Fin t)) :
    EuclideanSpace ℂ (Site q t) :=
  ∑ τ, W σ τ • permState q t τ

/-- `X_{στ}(q, t) = ⟨σ|τ̃⟩` (L689–691). -/
def Xmat1 (q t : ℕ) (W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ) :
    Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ :=
  Matrix.of fun σ τ => inner ℂ (permState q t σ) (cobasis1 q t W τ)

/-! ### `N` sites -/

variable {N : ℕ}

/-- Configurations of `N` sites, site `i` having local dimension `q i`. -/
abbrev Cfg (q : Fin N → ℕ) (t : ℕ) : Type := (i : Fin N) → Site (q i) t

/-- The `N`-site space `ℂ^{Cfg q t}`, i.e. `⊗ᵢ (ℂ^{qᵢ})^{⊗ 2t}`. -/
abbrev Hilb (q : Fin N → ℕ) (t : ℕ) : Type := EuclideanSpace ℂ (Cfg q t)

/-- Product of single-site vectors: `(⊗ᵢ vᵢ)(x) = ∏ᵢ vᵢ(xᵢ)`. -/
def prodState {q : Fin N → ℕ} {t : ℕ} (v : (i : Fin N) → EuclideanSpace ℂ (Site (q i) t)) :
    Hilb q t :=
  WithLp.toLp 2 fun x => ∏ i, v i (x i)

/-- Product permutation state `|σ₁, …, σ_N⟩`. -/
def permStateN (q : Fin N → ℕ) (t : ℕ) (σ : Fin N → Perm (Fin t)) : Hilb q t :=
  prodState fun i => permState (q i) t (σ i)

/-- Product co-basis state `|σ̃₁, …, σ̃_N⟩`, site `i` using the Weingarten matrix `W i`. -/
def cobasisN (q : Fin N → ℕ) (t : ℕ) (W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ)
    (σ : Fin N → Perm (Fin t)) : Hilb q t :=
  prodState fun i => cobasis1 (q i) t (W i) (σ i)

/-- `X(q⃗, t) = ⊗ᵢ X(qᵢ, t)` (L692). -/
def XmatN (q : Fin N → ℕ) (t : ℕ) (W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ) :
    Matrix (Fin N → Perm (Fin t)) (Fin N → Perm (Fin t)) ℂ :=
  Matrix.of fun σ τ => ∏ i, Xmat1 (q i) t (W i) (σ i) (τ i)

/-- The embedding `E(v) = ∑_σ v_σ |σ̃₁, …, σ̃_N⟩` (L698–700). -/
def embedding (q : Fin N → ℕ) (t : ℕ) (W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ) :
    ((Fin N → Perm (Fin t)) → ℂ) →ₗ[ℂ] Hilb q t :=
  Fintype.linearCombination ℂ (cobasisN q t W)

/-! ### Deranged and non-deranged labels and subspaces -/

/-- Complete derangement labels `𝔇_N` (Definition 27, L599–604): there is no `k` with
`σ₁(k) = σ₂(k) = ⋯ = σ_N(k)`. -/
def completeDerangement (N t : ℕ) : Set (Fin N → Perm (Fin t)) :=
  {σ | ¬ ∃ k : Fin t, ∀ i j, σ i k = σ j k}

/-- Non-deranged labels `S_t² ∘ S_{t-1}^{×N}`: tuples `(π τ₁ ρ, …, π τ_N ρ)` with every `τᵢ` in the
stabilizer `S_{t-1}` of a point `k`. The paper takes `k = t`; any fixed `k` gives the same set when
`t ≥ 1` (conjugate by the transposition `(k t)`), and quantifying over `k` avoids `S_{-1}` at `t = 0`. -/
def nonDeranged (N t : ℕ) : Set (Fin N → Perm (Fin t)) :=
  {σ | ∃ (k : Fin t) (π ρ : Perm (Fin t)) (τ : Fin N → Perm (Fin t)),
    (∀ i, τ i k = k) ∧ ∀ i, σ i = π * τ i * ρ}

/-- Span of all permutation product states (the ambient space of the moment operators). -/
def permSpan (q : Fin N → ℕ) (t : ℕ) : Submodule ℂ (Hilb q t) :=
  Submodule.span ℂ (Set.range (permStateN q t))

/-- The non-deranged subspace `span(S_t² ∘ S_{t-1}^{×N})`. -/
def nonDerangedSpan (q : Fin N → ℕ) (t : ℕ) : Submodule ℂ (Hilb q t) :=
  Submodule.span ℂ (permStateN q t '' nonDeranged N t)

/-- The deranged subspace `span(𝔇_N)`. -/
def derangedSpan (q : Fin N → ℕ) (t : ℕ) : Submodule ℂ (Hilb q t) :=
  Submodule.span ℂ (permStateN q t '' completeDerangement N t)

/-- The co-deranged subspace `span(𝔇̃_N)`, spanned by co-basis states with deranged labels. -/
def coderangedSpan (q : Fin N → ℕ) (t : ℕ) (W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ) :
    Submodule ℂ (Hilb q t) :=
  Submodule.span ℂ (cobasisN q t W '' completeDerangement N t)

/-- Orthogonal complement of the non-deranged subspace inside `permSpan`. -/
def nonDerangedPerp (q : Fin N → ℕ) (t : ℕ) : Submodule ℂ (Hilb q t) :=
  permSpan q t ⊓ (nonDerangedSpan q t)ᗮ

/-- Coefficient vectors vanishing on a set of labels. -/
def vanishingOn {ι : Type*} (S : Set ι) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ σ ∈ S, v σ = 0}
  add_mem' ha hb σ hσ := by simp [ha σ hσ, hb σ hσ]
  zero_mem' _ _ := rfl
  smul_mem' c v hv σ hσ := by simp [hv σ hσ]

/-- The intersection space `𝓘 = {v : v_σ = 0 ∀ σ ∈ S_t² ∘ S_{t-1}^{×N}} ∩ im X(q⃗, t)` (L695–697). -/
def intersectionSpace (q : Fin N → ℕ) (t : ℕ)
    (W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ) :
    Submodule ℂ ((Fin N → Perm (Fin t)) → ℂ) :=
  vanishingOn (nonDeranged N t) ⊓ LinearMap.range (Matrix.toLin' (XmatN q t W))

/-! ### Statements -/

/-- Normalization check (L298): `⟨σ|τ⟩ = q^{-|σ⁻¹τ|} = q^{c(σ⁻¹τ) - t}`, where `c` counts cycles
including fixed points (`Perm.partition` has one part per cycle). -/
def GramFormula : Prop :=
  ∀ (q t : ℕ), 0 < q → ∀ σ τ : Perm (Fin t),
    gram1 q t σ τ = (q : ℂ) ^ (σ⁻¹ * τ).partition.parts.card / (q : ℂ) ^ t

/-- The Weingarten matrix exists and is unique, so `IsWeingarten` pins down the paper's `Wg`. -/
def WeingartenExistsUnique : Prop :=
  ∀ q t : ℕ, ∃! W, IsWeingarten q t W

/-- "When `t ≤ q`, the basis states are linearly independent" (used in Lemma 28, Corollary 29). -/
def PermStatesLinearIndependent : Prop :=
  ∀ (N t : ℕ) (q : Fin N → ℕ), (∀ i, t ≤ q i) → LinearIndependent ℂ (permStateN q t)

/-- When `t ≤ q`, the Gram matrix is invertible and the Weingarten matrix is its inverse. -/
def WeingartenInv : Prop :=
  ∀ q t : ℕ, t ≤ q → IsUnit (gram1 q t) ∧ ∀ W, IsWeingarten q t W ↔ W = (gram1 q t)⁻¹

/-- **Lemma 28, combinatorial part** (L611–621): a label tuple is non-deranged iff it is not a
complete derangement. This holds for all `q`; it is a statement about labels. -/
def Lemma28Labels : Prop :=
  ∀ N t : ℕ, nonDeranged N t = (completeDerangement N t)ᶜ

/-- **Lemma 28** (L608–610): if `t ≤ q`, the deranged subspace is a complement of the non-deranged
subspace inside the span of all permutation states. -/
def Lemma28 : Prop :=
  ∀ (N t : ℕ) (q : Fin N → ℕ), (∀ i, t ≤ q i) →
    Disjoint (derangedSpan q t) (nonDerangedSpan q t) ∧
      derangedSpan q t ⊔ nonDerangedSpan q t = permSpan q t

/-- **Lemma 59, claims 1–3** (L1611–1621), for `N` sites: `X` is an orthogonal projection,
`E(Xv) = E(v)`, and `E(v) = 0 ↔ Xv = 0`. (Claim 4, `X = ∑_{ℓ(ν) ≤ q} P_ν`, needs the irreducible
representations of `S_t` and is not formalized.) -/
def Lemma59 : Prop :=
  ∀ (N t : ℕ) (q : Fin N → ℕ) (W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ),
    (∀ i, IsWeingarten (q i) t (W i)) →
    XmatN q t W * XmatN q t W = XmatN q t W ∧ (XmatN q t W)ᴴ = XmatN q t W ∧
      (∀ v, embedding q t W (XmatN q t W *ᵥ v) = embedding q t W v) ∧
      (∀ v, embedding q t W v = 0 ↔ XmatN q t W *ᵥ v = 0)

/-- **Theorem 34** (L693–704, proof L1600–1670): the embedding `E` restricted to the intersection
space `𝓘` is a linear isomorphism onto the orthogonal complement of the non-deranged subspace. -/
def Theorem34 : Prop :=
  ∀ (N t : ℕ) (q : Fin N → ℕ) (W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ),
    (∀ i, IsWeingarten (q i) t (W i)) →
    ∃ e : intersectionSpace q t W ≃ₗ[ℂ] nonDerangedPerp q t,
      ∀ v, (e v : Hilb q t) = embedding q t W v

/-- **Corollary 33** (L683–685): if `t ≤ q` the co-deranged subspace is the orthogonal complement of
the non-deranged subspace; for all `t, q` it contains that complement. -/
def Corollary33 : Prop :=
  ∀ (N t : ℕ) (q : Fin N → ℕ) (W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ),
    (∀ i, IsWeingarten (q i) t (W i)) →
    nonDerangedPerp q t ≤ coderangedSpan q t W ∧
      ((∀ i, t ≤ q i) → nonDerangedPerp q t = coderangedSpan q t W)

end BrickworkGap
