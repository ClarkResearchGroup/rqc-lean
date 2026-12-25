import Misc.AdaptiveTests.Link
import Misc.AdaptiveTests.PositiveLink

/-!
# Co-strategies are invariant under local unitaries on the wires

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), end of the proof of Lemma 3.4: conjugation by products of
separate input- and output-wire unitaries preserves the co-strategy equations (3.4). The identity on the last output
survives, the last input unitary disappears under the partial trace over the last input, and the argument repeats
on the preceding round.

`localOp A B = ⊗_j (A_j ⊗ B_j)` acts on the wires `Wires β α r` (`Misc/AdaptiveTests/Strategy.lean`) by `A_j` on the
output and `B_j` on the input of round `j`.

## Main results

* `IsCoStrategy.conj_localOp`: if `N` is an `r`-round co-strategy, `A_jᴴ A_j = 1` and `B_j B_jᴴ = 1`, then
  `(localOp A B)ᴴ N (localOp A B)` is an `r`-round co-strategy;
* `reindex_lastSplit_localOp`: `localOp` splits off the last round as `(localOp' ⊗ B_last) ⊗ A_last`;
* `ptraceRight_one_kronecker_conj`: `Tr₂((1 ⊗ Bᴴ) M (1 ⊗ B)) = Tr₂ M` for `B Bᴴ = 1`;
* `reindex_wireSwap_symm_kronPi_kronecker`, `kronPi_one`, `reindex_mul_reindex`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

/-- `reindex e e M * reindex e e N = reindex e e (M N)`. -/
theorem reindex_mul_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) (M N : Matrix m m ℂ) :
    reindex e e M * reindex e e N = reindex e e (M * N) := by
  simp only [reindex_apply]
  exact submatrix_mul_equiv M N _ _ _

/-- `Tr₂((1 ⊗ Bᴴ) M (1 ⊗ B)) = Tr₂ M` for `B Bᴴ = 1`. -/
theorem ptraceRight_one_kronecker_conj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B : Matrix κ κ ℂ} (hB : B * Bᴴ = 1) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    ptraceRight (((1 : Matrix ι ι ℂ) ⊗ₖ Bᴴ) * M * ((1 : Matrix ι ι ℂ) ⊗ₖ B)) = ptraceRight M := by
  ext i j
  simp only [ptraceRight_apply, mul_one_kronecker_apply, one_kronecker_mul_apply, Finset.sum_mul]
  rw [sum_comm_out]
  refine Finset.sum_congr rfl fun k' _ => ?_
  calc ∑ k, ∑ l', Bᴴ k k' * M (i, k') (j, l') * B l' k = ∑ l', ∑ k, Bᴴ k k' * M (i, k') (j, l') * B l' k :=
        Finset.sum_comm
    _ = ∑ l', M (i, k') (j, l') * (B * Bᴴ) l' k' := by
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = M (i, k') (j, k') := by simp [hB, one_apply]

/-- `⊗_j 1 = 1`. -/
theorem kronPi_one {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] :
    kronPi (fun _ : κ => (1 : Matrix ι ι ℂ)) = 1 := by
  ext x y
  simp only [kronPi_apply, one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  by_cases h : x = y
  · subst h; simp
  · have h' : ¬∀ j, x j = y j := fun h' => h (funext h')
    simp [h, h']

/-- Undoing the wire swap of `Misc/AdaptiveTests/Link.lean` on a product of slot operators: in the swapped slots the
output and input factors trade places. -/
theorem reindex_wireSwap_symm_kronPi_kronecker {κ ι : Type*} [Fintype κ] (s : κ → Bool)
    (D C : κ → Matrix ι ι ℂ) :
    reindex (wireSwap s).symm (wireSwap s).symm (kronPi D ⊗ₖ kronPi C) =
      kronPi fun j => (if s j then C j else D j) ⊗ₖ (if s j then D j else C j) := by
  ext x y
  simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, kroneckerMap_apply, kronPi_apply, wireSwap_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : s j <;> simp [h, mul_comm]

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The local operator `⊗_j (A_j ⊗ B_j)` on the wires: `A_j` on the output, `B_j` on the input of round `j`. -/
def localOp {r : ℕ} (A : Fin r → Matrix β β ℂ) (B : Fin r → Matrix α α ℂ) :
    Matrix (Wires β α r) (Wires β α r) ℂ :=
  kronPi fun j => A j ⊗ₖ B j

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem localOp_apply {r : ℕ} (A : Fin r → Matrix β β ℂ) (B : Fin r → Matrix α α ℂ) (x y : Wires β α r) :
    localOp A B x y = ∏ j, A j (x j).1 (y j).1 * B j (x j).2 (y j).2 := by
  simp [localOp, kronPi_apply, kroneckerMap_apply]

omit [Fintype α] [Fintype β] in
theorem localOp_zero (A : Fin 0 → Matrix β β ℂ) (B : Fin 0 → Matrix α α ℂ) : localOp A B = 1 := by
  ext x y
  rw [localOp_apply, Fin.prod_univ_zero, Subsingleton.elim x y, one_apply_eq]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
/-- Splitting off the last round: `localOp A B = (localOp' ⊗ B_last) ⊗ A_last` in the ordering of `lastSplit`. -/
theorem reindex_lastSplit_localOp {r : ℕ} (A : Fin (r + 1) → Matrix β β ℂ) (B : Fin (r + 1) → Matrix α α ℂ) :
    reindex (lastSplit β α r) (lastSplit β α r) (localOp A B) =
      (localOp (fun j => A j.castSucc) (fun j => B j.castSucc) ⊗ₖ B (Fin.last r)) ⊗ₖ A (Fin.last r) := by
  ext ⟨⟨x, a⟩, b⟩ ⟨⟨y, a'⟩, b'⟩
  simp only [reindex_apply, submatrix_apply, lastSplit_symm_apply, kroneckerMap_apply,
    localOp_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

omit [DecidableEq α] in
/-- `(localOp A B)ᴴ (1_{O_r} ⊗ Ξ) (localOp A B) = 1_{O_r} ⊗ (L Ξ Lᴴ-conjugate)` with `L = localOp' ⊗ B_last`, for
`A_lastᴴ A_last = 1`. -/
theorem conjTranspose_localOp_mul_idLastOut_mul {r : ℕ} (A : Fin (r + 1) → Matrix β β ℂ)
    (B : Fin (r + 1) → Matrix α α ℂ) (hA : (A (Fin.last r))ᴴ * A (Fin.last r) = 1)
    (Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ) :
    (localOp A B)ᴴ * idLastOut Ξ * localOp A B =
      idLastOut ((localOp (fun j => A j.castSucc) (fun j => B j.castSucc) ⊗ₖ B (Fin.last r))ᴴ * Ξ *
        (localOp (fun j => A j.castSucc) (fun j => B j.castSucc) ⊗ₖ B (Fin.last r))) := by
  have hL : localOp A B = reindex (lastSplit β α r).symm (lastSplit β α r).symm
      ((localOp (fun j => A j.castSucc) (fun j => B j.castSucc) ⊗ₖ B (Fin.last r)) ⊗ₖ A (Fin.last r)) := by
    rw [← reindex_lastSplit_localOp]
    ext x y
    simp
  rw [hL, idLastOut, idLastOut, conjTranspose_reindex, reindex_mul_reindex, reindex_mul_reindex,
    conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hA]

/-- **Co-strategies are invariant under local unitaries** (end of the proof of Eisert Lemma 3.4). -/
theorem IsCoStrategy.conj_localOp : ∀ {r : ℕ} {N : Matrix (Wires β α r) (Wires β α r) ℂ},
    IsCoStrategy r N → ∀ (A : Fin r → Matrix β β ℂ) (B : Fin r → Matrix α α ℂ),
    (∀ j, (A j)ᴴ * A j = 1) → (∀ j, B j * (B j)ᴴ = 1) →
    IsCoStrategy r ((localOp A B)ᴴ * N * localOp A B)
  | 0, N, hN, A, B, _, _ => by
    rw [isCoStrategy_zero] at hN ⊢
    rw [hN, localOp_zero, conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
  | r + 1, N, hN, A, B, hA, hB => by
    obtain ⟨Ξ, hΞ, rfl, N', hN', hpt⟩ := hN
    set P := localOp (fun j => A j.castSucc) (fun j => B j.castSucc) with hP
    refine ⟨(P ⊗ₖ B (Fin.last r))ᴴ * Ξ * (P ⊗ₖ B (Fin.last r)), hΞ.conjTranspose_mul_mul_same _,
      conjTranspose_localOp_mul_idLastOut_mul A B (hA _) Ξ, Pᴴ * N' * P,
      IsCoStrategy.conj_localOp hN' _ _ (fun j => hA _) (fun j => hB _), ?_⟩
    have e1 : Pᴴ ⊗ₖ (B (Fin.last r))ᴴ =
        (Pᴴ ⊗ₖ (1 : Matrix α α ℂ)) * ((1 : Matrix (Wires β α r) (Wires β α r) ℂ) ⊗ₖ (B (Fin.last r))ᴴ) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have e2 : P ⊗ₖ B (Fin.last r) =
        ((1 : Matrix (Wires β α r) (Wires β α r) ℂ) ⊗ₖ B (Fin.last r)) * (P ⊗ₖ (1 : Matrix α α ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [conjTranspose_kronecker, e1, e2,
      show Pᴴ ⊗ₖ (1 : Matrix α α ℂ) * ((1 : Matrix (Wires β α r) (Wires β α r) ℂ) ⊗ₖ (B (Fin.last r))ᴴ) * Ξ *
          (((1 : Matrix (Wires β α r) (Wires β α r) ℂ) ⊗ₖ B (Fin.last r)) * (P ⊗ₖ (1 : Matrix α α ℂ))) =
        Pᴴ ⊗ₖ (1 : Matrix α α ℂ) * (((1 : Matrix (Wires β α r) (Wires β α r) ℂ) ⊗ₖ (B (Fin.last r))ᴴ) * Ξ *
          ((1 : Matrix (Wires β α r) (Wires β α r) ℂ) ⊗ₖ B (Fin.last r))) * (P ⊗ₖ (1 : Matrix α α ℂ)) by
        simp only [Matrix.mul_assoc],
      ptraceRight_kronecker_one_mul_mul, ptraceRight_one_kronecker_conj (hB _), hpt]

end Rqc
