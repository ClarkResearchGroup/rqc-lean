import Misc.AdaptiveTests.Link
import Designs.Model.ErrorStatement

/-!
# The link operator of a query word and the wire permutation to `U^{⊗p} ⊗ Ū^{⊗p'}`

Eisert notes §3.1–3.2, eqs. (3.2) and (3.14). For a word `w` of `r` letters (`U, Uᵀ, U†, Ū`), the link (Choi)
operator `J_w(U) = ⊗_j |U^{w_j}⟩⟩⟨⟨U^{w_j}|` lives on the physical wires `Fin r → ι × ι`, one pair
`(output O_j, input I_j)` per query (`wordLink`, conventions of `Misc/AdaptiveTests/Link.lean`).

Each letter is a base matrix (`U` for the forward letters `U, Uᵀ`, `Ū` for `U†, Ū`: `Query.base`), transposed for
the letters `Uᵀ` and `U† = Ūᵀ` (`Query.swaps`). The canonical wire ordering `canonWires w` swaps output and input in
the transposed slots, groups all outputs before all inputs, and sorts the slots into the `p = numFwd w` forward
slots and the `p' = numBwd w` backward ones. In this ordering the link operator is the rank-one operator of the
parallel moment `R_{p,p'}(U) = U^{⊗p} ⊗ Ū^{⊗p'}` (`parRep`, `Designs/Model/ErrorStatement.lean`):

`Π_w J_w(U) Π_w† = |R_{p,p'}(U)⟩⟩⟨⟨R_{p,p'}(U)|` (`reindex_canonWires_wordLink`).

The permutation `canonWires w` depends on the word only, not on `U`: it is an ordinary wire permutation, not a
partial transpose.

Main results:
* `Query.apply_eq : Q.apply U = if Q.swaps then (Q.base U)ᵀ else Q.base U`;
* `reindex_wireSwap_wordLink : Π J_w(U) Π† = |⊗_j base_j(U)⟩⟩⟨⟨⊗_j base_j(U)|` (before sorting the slots);
* `reindex_sortWires_kronPi : ⊗_j base_j(U) ≅ U^{⊗p} ⊗ Ū^{⊗p'}` (sorting the slots);
* `reindex_canonWires_wordLink` (Eisert (3.14));
* `isStrategy_wordLink`: for unitary `U`, `J_w(U)` is a deterministic `r`-round strategy.
-/

open Matrix Rqc
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Letters -/

/-- Whether the letter swaps the output and input wires: `Uᵀ` and `U†`. -/
def _root_.StrongDesign.Query.swaps : Query → Bool
  | .fwd => false
  | .trans => true
  | .adj => true
  | .conj => false

/-- The base matrix of a letter: `U` for the forward letters `U, Uᵀ`, `Ū` for the backward letters `U†, Ū`. -/
def _root_.StrongDesign.Query.base {ι : Type*} (Q : Query) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if Q.forward then U else U.map star

/-- Every letter is its base matrix, transposed for `Uᵀ` and `U† = Ūᵀ`. -/
theorem _root_.StrongDesign.Query.apply_eq {ι : Type*} (Q : Query) (U : Matrix ι ι ℂ) :
    Q.apply U = if Q.swaps then (Q.base U)ᵀ else Q.base U := by
  cases Q <;> ext i j <;> simp [Query.apply, Query.swaps, Query.base, Query.forward]

/-- For unitary `U`, every letter is unitary: `(Q U)† (Q U) = 1`. -/
theorem _root_.StrongDesign.Query.apply_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Query)
    {U : Matrix ι ι ℂ} (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1) : (Q.apply U)ᴴ * Q.apply U = 1 := by
  cases Q with
  | fwd => exact h1
  | trans =>
    have h := congrArg Matrix.transpose h2
    rwa [Matrix.transpose_mul, Matrix.transpose_one] at h
  | adj => simpa [Query.apply] using h2
  | conj =>
    have h := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    show (U.map star)ᴴ * U.map star = 1
    rw [show (U.map star)ᴴ = Uᵀ by ext i j; simp]
    exact h

/-! ## The link operator of a word -/

variable {ι : Type*} {r : ℕ}

/-- `J_w(U) = ⊗_j |U^{w_j}⟩⟩⟨⟨U^{w_j}|` on the physical wires `Fin r → ι × ι` (`(output, input)` per query). -/
def wordLink (w : Word r) (U : Matrix ι ι ℂ) : Matrix (Fin r → ι × ι) (Fin r → ι × ι) ℂ :=
  linkOp fun j => (w j).apply U

/-- For unitary `U`, `J_w(U)` is a deterministic `r`-round strategy. -/
theorem isStrategy_wordLink [Fintype ι] [DecidableEq ι] (w : Word r) {U : Matrix ι ι ℂ} (h1 : Uᴴ * U = 1)
    (h2 : U * Uᴴ = 1) : IsStrategy r (wordLink w U) :=
  isStrategy_linkOp _ fun j => (w j).apply_conjTranspose_mul_self h1 h2

/-- The wire permutation of the transposed slots: `Π J_w(U) Π† = |⊗_j base_j(U)⟩⟩⟨⟨⊗_j base_j(U)|`. -/
theorem reindex_wireSwap_wordLink (w : Word r) (U : Matrix ι ι ℂ) :
    reindex (wireSwap fun j => (w j).swaps) (wireSwap fun j => (w j).swaps) (wordLink w U) =
      vecProj (kronPi fun j => (w j).base U) := by
  have h : (fun j => (w j).apply U) = fun j => if (w j).swaps then ((w j).base U)ᵀ else (w j).base U :=
    funext fun j => Query.apply_eq _ _
  rw [wordLink, h]
  exact reindex_wireSwap_linkOp _ _

/-! ## Sorting the slots -/

/-- The number `p` of forward letters (`U`, `Uᵀ`) of the word. -/
abbrev numFwd (w : Word r) : ℕ := Fintype.card {j // (w j).forward = true}

/-- The number `p'` of backward letters (`U†`, `Ū`) of the word. -/
abbrev numBwd (w : Word r) : ℕ := Fintype.card {j // ¬(w j).forward = true}

/-- The slots split into forward and backward ones. -/
def slotSplit (w : Word r) : Fin r ≃ Fin (numFwd w) ⊕ Fin (numBwd w) :=
  (Equiv.sumCompl fun j => (w j).forward = true).symm.trans
    (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))

theorem forward_slotSplit_symm_inl (w : Word r) (i : Fin (numFwd w)) :
    (w ((slotSplit w).symm (Sum.inl i))).forward = true :=
  ((Fintype.equivFin {j // (w j).forward = true}).symm i).2

theorem forward_slotSplit_symm_inr (w : Word r) (i : Fin (numBwd w)) :
    (w ((slotSplit w).symm (Sum.inr i))).forward = false :=
  Bool.eq_false_iff.2 ((Fintype.equivFin {j // ¬(w j).forward = true}).symm i).2

/-- Sorting the slots: `(Fin r → ι) ≃ (Fin p → ι) × (Fin p' → ι)`, forward slots first. -/
def sortWires (w : Word r) : (Fin r → ι) ≃ (Fin (numFwd w) → ι) × (Fin (numBwd w) → ι) :=
  ((slotSplit w).arrowCongr (Equiv.refl ι)).trans (Equiv.sumArrowEquivProdArrow _ _ ι)

variable {n q : ℕ}

/-- Sorting the slots identifies `⊗_j base_j(U)` with `R_{p,p'}(U) = U^{⊗p} ⊗ Ū^{⊗p'}`. -/
theorem reindex_sortWires_kronPi (w : Word r) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    reindex (sortWires w) (sortWires w) (kronPi fun j => (w j).base U) = parRep (numFwd w) (numBwd w) U := by
  have h2 : (kronPi fun j => (w ((slotSplit w).symm j)).base U) =
      kronPi (Sum.elim (fun _ => U) (fun _ => U.map star)) := by
    congr 1
    funext j
    cases j with
    | inl i => simp [Query.base, forward_slotSplit_symm_inl]
    | inr i => simp [Query.base, forward_slotSplit_symm_inr]
  rw [sortWires, reindex_reindex]
  simp only [reindex_kronPi_arrowCongr]
  rw [h2, reindex_kronPi_sumElim]
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp [parRep, kroneckerMap_apply]

/-- The canonical wire ordering `Π_w` of Eisert §3.2: swap output and input in the slots `Uᵀ`, `U†`, group the
outputs before the inputs, and sort each group into forward and backward slots. -/
def canonWires (w : Word r) :
    (Fin r → Reg n q × Reg n q) ≃ PReg n q (numFwd w) (numBwd w) × PReg n q (numFwd w) (numBwd w) :=
  (wireSwap fun j => (w j).swaps).trans ((sortWires w).prodCongr (sortWires w))

/-- **Eisert (3.14).** In the canonical wire ordering, the link operator of the word `w` is the rank-one operator
of the parallel moment: `Π_w J_w(U) Π_w† = |R_{p,p'}(U)⟩⟩⟨⟨R_{p,p'}(U)|`. -/
theorem reindex_canonWires_wordLink (w : Word r) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    reindex (canonWires w) (canonWires w) (wordLink w U) = vecProj (parRep (numFwd w) (numBwd w) U) := by
  rw [canonWires, reindex_reindex, reindex_wireSwap_wordLink, reindex_prodCongr_vecProj,
    reindex_sortWires_kronPi]

end StrongKDesign
