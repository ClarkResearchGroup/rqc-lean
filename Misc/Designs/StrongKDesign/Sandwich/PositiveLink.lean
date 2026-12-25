import Misc.AdaptiveTests.CoStrategyConj
import Designs.Model.Compose
import Misc.Designs.StrongKDesign.Sandwich.Link

/-!
# The positive link and its normalization (Eisert notes, §3.2 and Lemma 3.4)

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), eqs. (3.15)–(3.20), on the physical wires
`Fin (r + 1) → Reg × Reg` (`(output, input)` per query, `Misc/AdaptiveTests/Strategy.lean`).

Let `w` be a word of `r + 1` letters and `w' = (w 0, …, w (r − 1))` its first `r` letters, with canonical wire
ordering `Π_r = canonWires w'` (`Sandwich/Link.lean`). A co-strategy `N = 1_{O_r} ⊗ Ξ` (`idLastOut Ξ`) gives the
link

  `L_N(X) = 1_{O_r} ⊗ Π⁻¹ (Γ_{Π_r X Π_r†}† ⊗ id)(Ξ^c)`   (`posLink w Ξ X`, eq. (3.16)),

where `Ξ^c` is `Ξ` in the ordering `(b[r], a[r]), a_r` and `Γ_X†` acts on the output wires `b[r]`
(`Rqc.linkMapL`, `Misc/AdaptiveTests/PositiveLink.lean`). It is positive for `X ⪰ 0` (`posSemidef_posLink`) and
real-linear in `X` (`posLink_add`, `posLink_sub`).

## Main results

* `trace_posLink_mul_wordLink`: `Tr(L_N(X) J_w(W)) = Tr(X K_Wᴴ N_r K_W)` for every unitary `W` and every `X`,
  where `N_r = Tr_{I_r} Ξ` and `K_W = linkConj w W` is the product of the per-slot factors of the table of the
  proof of Lemma 3.4: `1 ⊗ base(W)ᵀ` on `O_j ⊗ I_j` for `U, Ū`, and `base(W)ᵀ ⊗ 1` for `Uᵀ, U†`, where
  `base(W) = W` for `U, Uᵀ` and `W̄` for `U†, Ū` (so the factors are `Wᵀ`, `W†`, `Wᵀ`, `W†` as in the notes);
* `exists_coStrategy_trace_posLink` (**Lemma 3.4**): if `N_r` is a co-strategy, then for every unitary `W` there is
  an `r`-round co-strategy `N'_W = K_Wᴴ N_r K_W` with `Tr(L_N(X) J_w(W)) = Tr(X N'_W)` for all `X`.

The last letter of `w` is arbitrary here: tracing out the last output of `J_w(W)` gives the identity on the last
input for every letter. The notes need a forward last letter only later, in (3.22).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q r : ℕ}

/-- The first `r` letters of a word of `r + 1` letters. -/
abbrev initWord (w : Word (r + 1)) : Word r := fun j => w j.castSucc

/-- The canonical ordering of `(earlier wires, last input)`: `Π_r × id`. -/
def canonLast (w : Word (r + 1)) :
    (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q ≃
      (PReg n q (numFwd (initWord w)) (numBwd (initWord w)) ×
        PReg n q (numFwd (initWord w)) (numBwd (initWord w))) × StrongDesign.Reg n q :=
  (canonWires (initWord w)).prodCongr (Equiv.refl _)

/-- **The positive link** `L_N(X)` of Eisert (3.16), for the co-strategy `N = 1_{O_r} ⊗ Ξ`. -/
def posLink (w : Word (r + 1))
    (Ξ : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ)
    (X : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ) :
    Matrix (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ :=
  Rqc.idLastOut (β := StrongDesign.Reg n q) (α := StrongDesign.Reg n q)
    (reindex (canonLast w).symm (canonLast w).symm
      (Rqc.linkMapL (reindex (canonWires (initWord w)) (canonWires (initWord w)) X)
        (reindex (canonLast w) (canonLast w) Ξ)))

variable (w : Word (r + 1))
  {Ξ : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ}

/-- Positivity of the link: `X ⪰ 0` and `Ξ ⪰ 0` give `L_N(X) ⪰ 0`. -/
theorem posSemidef_posLink (hΞ : Ξ.PosSemidef)
    {X : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ} (hX : X.PosSemidef) :
    (posLink w Ξ X).PosSemidef := by
  refine Rqc.posSemidef_idLastOut ?_
  rw [reindex_apply]
  refine (Rqc.posSemidef_linkMapL ?_ ?_).submatrix _
  · rw [reindex_apply]; exact hX.submatrix _
  · rw [reindex_apply]; exact hΞ.submatrix _

theorem posLink_add
    (X X' : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ) :
    posLink w Ξ (X + X') = posLink w Ξ X + posLink w Ξ X' := by
  have hr : ∀ {m m' : Type} (e : m ≃ m') (A B : Matrix m m ℂ), reindex e e (A + B) = reindex e e A + reindex e e B :=
    fun _ _ _ => by ext; rfl
  have hk : ∀ A B : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ,
      (A + B) ⊗ₖ (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) =
        A ⊗ₖ (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) +
          B ⊗ₖ (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) := fun A B => by
    ext; simp [kroneckerMap_apply, add_mul]
  rw [posLink, posLink, posLink, hr, Rqc.linkMapL_add, hr, Rqc.idLastOut, Rqc.idLastOut, Rqc.idLastOut, hk, hr]

theorem posLink_sub
    (X X' : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ) :
    posLink w Ξ (X - X') = posLink w Ξ X - posLink w Ξ X' := by
  have hr : ∀ {m m' : Type} (e : m ≃ m') (A B : Matrix m m ℂ), reindex e e (A - B) = reindex e e A - reindex e e B :=
    fun _ _ _ => by ext; rfl
  have hk : ∀ A B : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ,
      (A - B) ⊗ₖ (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) =
        A ⊗ₖ (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) -
          B ⊗ₖ (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) := fun A B => by
    ext; simp [kroneckerMap_apply, sub_mul]
  rw [posLink, posLink, posLink, hr, Rqc.linkMapL_sub, hr, Rqc.idLastOut, Rqc.idLastOut, Rqc.idLastOut, hk, hr]

/-- The per-slot factors of the proof of Lemma 3.4: `K_W = ⊗_j K_j` with `K_j = 1 ⊗ base(W)ᵀ` for the letters
`U, Ū` and `K_j = base(W)ᵀ ⊗ 1` for `Uᵀ, U†` (output factor first). -/
def linkConj (w : Word (r + 1)) (W : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ :=
  Rqc.localOp (fun j => if (initWord w j).swaps then ((initWord w j).base W)ᵀ else 1)
    (fun j => if (initWord w j).swaps then 1 else ((initWord w j).base W)ᵀ)

/-- In canonical ordering, `1 ⊗ R(W)ᵀ` is the product of the per-slot factors `K_W`. -/
theorem reindex_canonWires_symm_one_kronecker (W : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    reindex (canonWires (initWord w)).symm (canonWires (initWord w)).symm
      ((1 : Matrix (PReg n q (numFwd (initWord w)) (numBwd (initWord w)))
        (PReg n q (numFwd (initWord w)) (numBwd (initWord w))) ℂ) ⊗ₖ
        (parRep (numFwd (initWord w)) (numBwd (initWord w)) W)ᵀ) = linkConj w W := by
  have hP : (parRep (numFwd (initWord w)) (numBwd (initWord w)) W)ᵀ =
      reindex (sortWires (initWord w)) (sortWires (initWord w))
        (Rqc.kronPi fun j => ((initWord w j).base W)ᵀ) := by
    rw [← reindex_sortWires_kronPi, transpose_reindex, Rqc.kronPi_transpose]
  have h1 : (1 : Matrix (PReg n q (numFwd (initWord w)) (numBwd (initWord w)))
      (PReg n q (numFwd (initWord w)) (numBwd (initWord w))) ℂ) =
      reindex (sortWires (initWord w)) (sortWires (initWord w))
        (Rqc.kronPi fun _ : Fin r => (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) := by
    rw [Rqc.kronPi_one, reindex_apply, submatrix_one_equiv]
  have he : ((sortWires (initWord w)).prodCongr (sortWires (initWord w))).trans
      (canonWires (n := n) (q := q) (initWord w)).symm =
      (Rqc.wireSwap fun j => (initWord w j).swaps).symm :=
    Equiv.ext fun ⟨x1, x2⟩ => by simp [canonWires]
  rw [hP, h1, kroneckerMap_reindex, ← Rqc.reindex_reindex, he, Rqc.reindex_wireSwap_symm_kronPi_kronecker]
  rfl

/-- **Eisert (3.19).** `Tr(L_N(X) J_w(W)) = Tr(X K_Wᴴ (Tr_{I_r} Ξ) K_W)` for every unitary `W` and every `X`. -/
theorem trace_posLink_mul_wordLink
    (X : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ)
    {W : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
    (hW : W ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) :
    (posLink w Ξ X * wordLink w W).trace =
      (X * ((linkConj w W)ᴴ * Rqc.ptraceRight Ξ * linkConj w W)).trace := by
  have h1 : Wᴴ * W = 1 := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hW
  have h2 : W * Wᴴ = 1 := Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hW
  have hJ : Rqc.traceLastOut (wordLink w W) =
      wordLink (initWord w) W ⊗ₖ (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :=
    Rqc.traceLastOut_linkOp _ ((w (Fin.last r)).apply_conjTranspose_mul_self h1 h2)
  have hJ' : reindex (canonLast w) (canonLast w)
      (wordLink (initWord w) W ⊗ₖ (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) =
      Rqc.vecProj (parRep (numFwd (initWord w)) (numBwd (initWord w)) W) ⊗ₖ
        (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) := by
    rw [← reindex_canonWires_wordLink]
    ext ⟨x, a⟩ ⟨y, a'⟩
    rfl
  have hpt : Rqc.ptraceRight (reindex (canonLast w) (canonLast w) Ξ) =
      reindex (canonWires (initWord w)) (canonWires (initWord w)) (Rqc.ptraceRight Ξ) := by
    ext x y
    rfl
  rw [posLink, Rqc.trace_idLastOut_mul, hJ, Rqc.trace_reindex_symm_mul, hJ', trace_mul_comm,
    Rqc.trace_kronecker_one_mul, trace_mul_comm, Rqc.ptraceRight_linkMapL, Rqc.trace_linkMap0_mul_vecProj, hpt,
    ← reindex_canonWires_symm_one_kronecker w W]
  have hX := Rqc.trace_reindex_symm_mul (canonWires (n := n) (q := q) (initWord w)).symm X
    ((((1 : Matrix (PReg n q (numFwd (initWord w)) (numBwd (initWord w)))
        (PReg n q (numFwd (initWord w)) (numBwd (initWord w))) ℂ) ⊗ₖ
        (parRep (numFwd (initWord w)) (numBwd (initWord w)) W)ᵀ)ᴴ *
      reindex (canonWires (initWord w)) (canonWires (initWord w)) (Rqc.ptraceRight Ξ) *
      ((1 : Matrix (PReg n q (numFwd (initWord w)) (numBwd (initWord w)))
        (PReg n q (numFwd (initWord w)) (numBwd (initWord w))) ℂ) ⊗ₖ
        (parRep (numFwd (initWord w)) (numBwd (initWord w)) W)ᵀ)))
  rw [Equiv.symm_symm] at hX
  rw [hX, ← Rqc.reindex_mul_reindex, ← Rqc.reindex_mul_reindex, conjTranspose_reindex,
    show reindex (canonWires (initWord w)).symm (canonWires (initWord w)).symm
        (reindex (canonWires (initWord w)) (canonWires (initWord w)) (Rqc.ptraceRight Ξ)) = Rqc.ptraceRight Ξ by
      ext x y; simp]

/-- **Eisert notes, Lemma 3.4.** Let `N = 1_{O_r} ⊗ Ξ` be a co-strategy, so that `Tr_{I_r} Ξ` is an `r`-round
co-strategy. For every unitary `W` there is a deterministic `r`-round co-strategy `N'_W` with
`Tr(L_N(X) J_w(W)) = Tr(X N'_W)` for every `X` (in particular every `X ⪰ 0`, including strategies with memory). -/
theorem exists_coStrategy_trace_posLink (hN : Rqc.IsCoStrategy r (Rqc.ptraceRight Ξ))
    {W : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
    (hW : W ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) :
    ∃ N' : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ,
      Rqc.IsCoStrategy r N' ∧ ∀ X, (posLink w Ξ X * wordLink w W).trace = (X * N').trace := by
  have hb : ∀ Q : Query, (Q.base W)ᵀ ∈ unitaryGroup (StrongDesign.Reg n q) ℂ := fun Q =>
    transpose_mem_unitaryGroup (by unfold Query.base; split_ifs; exacts [hW, map_star_mem_unitaryGroup hW])
  refine ⟨_, hN.conj_localOp (fun j => if (initWord w j).swaps then ((initWord w j).base W)ᵀ else 1)
    (fun j => if (initWord w j).swaps then 1 else ((initWord w j).base W)ᵀ) (fun j => ?_) (fun j => ?_),
    fun X => trace_posLink_mul_wordLink w X hW⟩
  · split_ifs
    · exact Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (hb _)
    · rw [conjTranspose_one, Matrix.mul_one]
  · split_ifs
    · rw [conjTranspose_one, Matrix.mul_one]
    · exact Rqc.mul_conjTranspose_self_of_mem_unitaryGroup (hb _)

end StrongKDesign
