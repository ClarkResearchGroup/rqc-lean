import Misc.AdaptiveTests.LinkAvg
import RqcLean.Channel.Index
import Misc.Designs.StrongKDesign.Sandwich.PositiveLink
import Misc.Designs.StrongKDesign.Sandwich.ParallelTest
import Misc.Designs.StrongKDesign.Sandwich.Link

/-!
# Averaging the outer segment (Eisert notes, §3.3, eqs. (3.21)–(3.24))

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), §3.3, on the physical wires `Fin r → Reg × Reg`
(`(output, input)` per query, `Misc/AdaptiveTests/Strategy.lean`).

## The outer factor on the physical wires

For a word `w`, `R_w(A) ⊗ 1` in the canonical ordering `canonWires w` (`Sandwich/Link.lean`) is, on the physical
wires, the local operator `outerOp w A` with factor `base(A)` on the output of the slots `U, Ū` and on the input of
the slots `Uᵀ, U†` (`base(A) = A` for `U, Uᵀ` and `Ā` for `U†, Ū`):

* `reindex_canonWires_outerOp`: `Π_w (outerOp w A) Π_w† = R_{p,p'}(A) ⊗ 1` (**the wire-order bridge**);
* `wordLink_mul`: `J_w(A V) = outerOp w A · J_w(V) · (outerOp w A)†` (the outer segment is absorbed into the tester:
  `Tr(T J_w(A V)) = Tr((outerOp w A)† T (outerOp w A) J_w(V))`);
* `outerOp_mul`, `conjTranspose_outerOp`, `conjTranspose_outerOp_mul_self`, `outerOp_mul_conjTranspose_self`.

## Lemma 3.3 on the physical wires

`abs_sub_le_of_parErrLe_wires` restates Lemma 3.3 (`abs_sub_le_of_parErrLe`, stated in the canonical ordering of
`PReg × PReg`) for operators on the physical wires: the invariance hypothesis becomes `Commute H (outerOp w U)`, the
normalization `⟨⟨I|H|I⟩⟩ = 1` becomes `Tr(H J_w(1)) = 1`, and the pairing is `Tr(T₀ J_w(U))`.

## Eqs. (3.21)–(3.24)

Let `w` be a word of `r + 1` letters whose last letter does not swap the wires (`U` or `Ū`), `w' = initWord w`, and
`N = 1_{O_r} ⊗ Ξ`. For a continuous family `g : Ω → U(D)` on a compact probability space (the outer segment):

* `avgConj w ν g T = E_x (outerOp w (g x))† T (outerOp w (g x))`, the averaged tester `T_av` of (3.21);
* `avgLink w' ν g = E_x J_{w'}(g x)`, the strategy `S_A` of the outer segment (`isStrategy_avgLink`);
* `outerOp_conj_idLastOut`: for unitary `A`, `(outerOp w A)† N (outerOp w A) = L_N(J_{w'}(A))`: the last factor
  cancels against `1_{O_r}` and the remaining conjugation is `Γ†_{J_{w'}(A)}` (`Rqc.linkMapL_vecProj`);
* `posLink_avgLink`: `L_N(S_A) = E_x (outerOp w (g x))† N (outerOp w (g x))`, and **(3.22)**
  `posSemidef_posLink_avgLink_sub_avgConj`: `0 ⪯ T ⪯ N` gives `T_av ⪯ L_N(S_A)`;
* **(3.23)** `haarNorm_eq`: `H = L_N(S_Haar) = ∫ (outerOp w U)† N (outerOp w U) dU`;
* `commute_haarNorm_outerOp`: `H` commutes with every `outerOp w V` (`V` unitary);
* **(3.24)** `trace_haarNorm_mul_wordLink`: `Tr(H J_w(W)) = 1` for every unitary `W` when `N` is a co-strategy;
* `trace_avgConj_mul_wordLink`: `Tr(T_av J_w(V)) = E_x Tr(T J_w(g x · V))`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The outer factor -/

section Outer

variable {r : ℕ}

/-- `R_w(A) ⊗ 1` on the physical wires: `base(A)` on the output of the slots `U, Ū` and on the input of the slots
`Uᵀ, U†`. -/
def outerOp (w : Word r) (A : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ :=
  Rqc.localOp (fun j => if (w j).swaps then 1 else (w j).base A)
    (fun j => if (w j).swaps then (w j).base A else 1)

/-- **The wire-order bridge**, inverse form: pulling `R_{p,p'}(A) ⊗ 1` back from the canonical ordering gives
`outerOp w A`. -/
theorem reindex_canonWires_symm_parRep_kronecker (w : Word r)
    (A : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    reindex (canonWires w).symm (canonWires w).symm
      (parRep (numFwd w) (numBwd w) A ⊗ₖ (1 : Matrix (PReg n q (numFwd w) (numBwd w))
        (PReg n q (numFwd w) (numBwd w)) ℂ)) = outerOp w A := by
  have hP : parRep (numFwd w) (numBwd w) A =
      reindex (sortWires w) (sortWires w) (Rqc.kronPi fun j => (w j).base A) :=
    (reindex_sortWires_kronPi w A).symm
  have h1 : (1 : Matrix (PReg n q (numFwd w) (numBwd w)) (PReg n q (numFwd w) (numBwd w)) ℂ) =
      reindex (sortWires w) (sortWires w)
        (Rqc.kronPi fun _ : Fin r => (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) := by
    rw [Rqc.kronPi_one, reindex_apply, submatrix_one_equiv]
  have he : ((sortWires w).prodCongr (sortWires w)).trans (canonWires (n := n) (q := q) w).symm =
      (Rqc.wireSwap fun j => (w j).swaps).symm :=
    Equiv.ext fun ⟨x1, x2⟩ => by simp [canonWires]
  rw [hP, h1, kroneckerMap_reindex, ← Rqc.reindex_reindex, he, Rqc.reindex_wireSwap_symm_kronPi_kronecker]
  rfl

theorem outerOp_eq (w : Word r) (A : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    outerOp w A = reindex (canonWires w).symm (canonWires w).symm
      (parRep (numFwd w) (numBwd w) A ⊗ₖ (1 : Matrix (PReg n q (numFwd w) (numBwd w))
        (PReg n q (numFwd w) (numBwd w)) ℂ)) :=
  (reindex_canonWires_symm_parRep_kronecker w A).symm

/-- **The wire-order bridge.** In the canonical ordering `Π_w` of Eisert (3.14), `outerOp w A` is
`R_{p,p'}(A) ⊗ 1`. -/
theorem reindex_canonWires_outerOp (w : Word r) (A : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    reindex (canonWires w) (canonWires w) (outerOp w A) =
      parRep (numFwd w) (numBwd w) A ⊗ₖ (1 : Matrix (PReg n q (numFwd w) (numBwd w))
        (PReg n q (numFwd w) (numBwd w)) ℂ) := by
  rw [outerOp_eq]
  ext x y
  simp

theorem outerOp_mul (w : Word r) (A B : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    outerOp w (A * B) = outerOp w A * outerOp w B := by
  rw [outerOp_eq, outerOp_eq, outerOp_eq, Rqc.reindex_mul_reindex, ← mul_kronecker_mul, Matrix.one_mul,
    parRep_mul]

theorem conjTranspose_outerOp (w : Word r) (A : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    (outerOp w A)ᴴ = outerOp w Aᴴ := by
  rw [outerOp_eq, outerOp_eq, conjTranspose_reindex, conjTranspose_kronecker, conjTranspose_one,
    parRep_conjTranspose]

theorem outerOp_one (w : Word r) :
    outerOp w (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) = 1 := by
  rw [outerOp_eq, parRep_one, one_kronecker_one]
  ext x y
  simp [one_apply]

theorem conjTranspose_outerOp_mul_self (w : Word r) {A : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
    (hA : A ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) : (outerOp w A)ᴴ * outerOp w A = 1 := by
  rw [conjTranspose_outerOp, ← outerOp_mul, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hA, outerOp_one]

theorem outerOp_mul_conjTranspose_self (w : Word r) {A : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
    (hA : A ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) : outerOp w A * (outerOp w A)ᴴ = 1 := by
  rw [conjTranspose_outerOp, ← outerOp_mul, Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hA, outerOp_one]

/-- `J_w(V) = Π_w† |R_{p,p'}(V)⟩⟩⟨⟨R_{p,p'}(V)| Π_w`. -/
theorem wordLink_eq (w : Word r) (V : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    wordLink w V = reindex (canonWires w).symm (canonWires w).symm
      (Rqc.vecProj (parRep (numFwd w) (numBwd w) V)) := by
  rw [← reindex_canonWires_wordLink]
  ext x y
  simp

/-- **The outer segment is absorbed into the tester:** `J_w(A V) = outerOp w A · J_w(V) · (outerOp w A)†`
(any matrices `A`, `V`). -/
theorem wordLink_mul (w : Word r) (A V : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    wordLink w (A * V) = outerOp w A * wordLink w V * (outerOp w A)ᴴ := by
  have h := Rqc.vecProj_mul_mul (parRep (numFwd w) (numBwd w) A) (parRep (numFwd w) (numBwd w) V)
    (1 : Matrix (PReg n q (numFwd w) (numBwd w)) (PReg n q (numFwd w) (numBwd w)) ℂ)
  rw [Matrix.mul_one, ← parRep_mul, transpose_one] at h
  rw [wordLink_eq, wordLink_eq, outerOp_eq, h, conjTranspose_reindex, Rqc.reindex_mul_reindex,
    Rqc.reindex_mul_reindex]

/-- The pairing with the link operator in the canonical ordering. -/
theorem trace_mul_wordLink_eq (w : Word r)
    (X : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ)
    (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    (X * wordLink w U).trace =
      (reindex (canonWires w) (canonWires w) X * Rqc.vecProj (parRep (numFwd w) (numBwd w) U)).trace := by
  rw [wordLink_eq, ← Rqc.trace_reindex_symm_mul, Equiv.symm_symm]

end Outer

/-! ## Lemma 3.3 on the physical wires -/

/-- **Eisert notes, Lemma 3.3, on the physical wires** (half norm). Let `H ⪰ 0` on the wires of the word `w`
commute with every `outerOp w U` (`U` unitary; this is `[H, R_w(U) ⊗ 1] = 0`) with `Tr(H J_w(1)) = 1` (this is
`⟨⟨I|H|I⟩⟩ = 1`), and let `0 ⪯ T₀ ⪯ H`. If every parallel test of the sector `(p, p') = (numFwd w, numBwd w)` has
error at most `ε` for `μ`, then `|E_μ Tr(T₀ J_w(U)) − E_Haar Tr(T₀ J_w(U))| ≤ ε`. -/
theorem abs_sub_le_of_parErrLe_wires {μ : Avg n q} (hμ : IsUnitaryAvg μ) {r : ℕ} (w : Word r) {ε : ℝ}
    (hε : ParErrLe μ (numFwd w) (numBwd w) ε)
    {H T₀ : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ} (hH : H.PosSemidef)
    (hinv : ∀ U ∈ unitaryGroup (StrongDesign.Reg n q) ℂ, Commute H (outerOp w U))
    (hnorm : (H * wordLink w 1).trace = 1) (hT : T₀.PosSemidef) (hTH : (H - T₀).PosSemidef) :
    |μ (fun U => (T₀ * wordLink w U).trace.re) - haarLaw (fun U => (T₀ * wordLink w U).trace.re)| ≤ ε := by
  have e : (fun U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ => (T₀ * wordLink w U).trace.re) =
      fun U => (reindex (canonWires w) (canonWires w) T₀ *
        Rqc.vecProj (parRep (numFwd w) (numBwd w) U)).trace.re :=
    funext fun U => by rw [trace_mul_wordLink_eq]
  rw [e]
  refine abs_sub_le_of_parErrLe (H := reindex (canonWires w) (canonWires w) H) hμ hε ?_ (fun U hU => ?_) ?_ ?_ ?_
  · rw [reindex_apply]; exact hH.submatrix _
  · rw [← reindex_canonWires_outerOp]
    show _ * _ = _ * _
    rw [Rqc.reindex_mul_reindex, Rqc.reindex_mul_reindex, (hinv U hU).eq]
  · rw [← parRep_one (n := n) (q := q) (numFwd w) (numBwd w), ← trace_mul_wordLink_eq]
    exact hnorm
  · rw [reindex_apply]; exact hT.submatrix _
  · have h := hTH.submatrix (canonWires w).symm
    rwa [submatrix_sub] at h

/-! ## Eq. (3.22): the averaged normalizer -/

section Link

variable {r : ℕ} (w : Word (r + 1))

theorem posLink_smul
    {Ξ : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ} (c : ℂ)
    (X : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ) :
    posLink w Ξ (c • X) = c • posLink w Ξ X := by
  have hr : ∀ {m m' : Type} (e : m ≃ m') (A : Matrix m m ℂ), reindex e e (c • A) = c • reindex e e A :=
    fun _ _ => by ext; rfl
  rw [posLink, posLink, hr, Rqc.linkMapL_smul, hr, Rqc.idLastOut, Rqc.idLastOut, smul_kronecker, hr]

/-- `L_N` as a `ℂ`-linear map. -/
def posLinkLM
    (Ξ : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ) :
    Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ →ₗ[ℂ]
    Matrix (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ where
  toFun := posLink w Ξ
  map_add' := posLink_add w
  map_smul' := posLink_smul w

/-- **Pointwise (3.22)/(3.23).** If the last letter of `w` does not swap the wires (`U` or `Ū`) and `A` is unitary,
then `(outerOp w A)† (1_{O_r} ⊗ Ξ) (outerOp w A) = L_N(J_{w'}(A))`: the factor of `A` on the last output cancels
against `1_{O_r}`, and the conjugation by the earlier factors is `Γ†_{J_{w'}(A)}`. -/
theorem outerOp_conj_idLastOut (hlast : (w (Fin.last r)).swaps = false)
    {A : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ} (hA : A ∈ unitaryGroup (StrongDesign.Reg n q) ℂ)
    (Ξ : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ) :
    (outerOp w A)ᴴ * Rqc.idLastOut Ξ * outerOp w A = posLink w Ξ (wordLink (initWord w) A) := by
  have hb : ((w (Fin.last r)).base A)ᴴ * (w (Fin.last r)).base A = 1 := by
    have h : (w (Fin.last r)).base A ∈ unitaryGroup (StrongDesign.Reg n q) ℂ := by
      unfold Query.base; split_ifs; exacts [hA, map_star_mem_unitaryGroup hA]
    exact Rqc.conjTranspose_mul_self_of_mem_unitaryGroup h
  rw [outerOp, Rqc.conjTranspose_localOp_mul_idLastOut_mul _ _ (by simp only [hlast]; exact hb), posLink]
  congr 1
  have hM : reindex (canonLast w) (canonLast w)
      (outerOp (initWord w) A ⊗ₖ (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) =
      (parRep (numFwd (initWord w)) (numBwd (initWord w)) A ⊗ₖ
        (1 : Matrix (PReg n q (numFwd (initWord w)) (numBwd (initWord w)))
          (PReg n q (numFwd (initWord w)) (numBwd (initWord w))) ℂ)) ⊗ₖ
        (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) := by
    rw [← reindex_canonWires_outerOp]
    ext ⟨x, a⟩ ⟨y, b⟩
    rfl
  rw [reindex_canonWires_wordLink, Rqc.linkMapL_vecProj, ← hM, conjTranspose_reindex, Rqc.reindex_mul_reindex,
    Rqc.reindex_mul_reindex]
  have hs : ∀ M : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ,
      reindex (canonLast w).symm (canonLast w).symm (reindex (canonLast w) (canonLast w) M) = M :=
    fun M => by ext; simp
  rw [hs]
  simp only [hlast]
  rfl

end Link

/-! ## Averages over the outer segment -/

section Avg

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  (ν : Measure Ω) [IsProbabilityMeasure ν] {r : ℕ}

/-- The averaged tester `T_av = E_x (outerOp w (g x))† T (outerOp w (g x))` of Eisert (3.21). -/
def avgConj (w : Word r) (g : Ω → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)
    (T : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ) :
    Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ :=
  Rqc.mint ν fun x => (outerOp w (g x))ᴴ * T * outerOp w (g x)

/-- The averaged link operator `E_x J_w(g x)`: the strategy `S_A` of the outer segment. -/
def avgLink (w : Word r) (g : Ω → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ :=
  Rqc.mint ν fun x => wordLink w (g x)

variable {ν} {g : Ω → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem continuous_outerOp (w : Word r) (hg : Continuous g) : Continuous fun x => outerOp w (g x) := by
  have h := continuous_kron_one (α := PReg n q (numFwd w) (numBwd w)) (continuous_parRep (numFwd w) (numBwd w) hg)
  simp only [outerOp_eq]
  exact continuous_matrix fun _ _ => h.matrix_elem _ _

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem continuous_wordLink (w : Word r) (hg : Continuous g) : Continuous fun x => wordLink w (g x) := by
  have h := (continuous_vecProj_parRep (n := n) (q := q) (numFwd w) (numBwd w)).comp hg
  simp only [wordLink_eq]
  exact continuous_matrix fun _ _ => h.matrix_elem _ _

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem continuous_outerOp_conj (w : Word r) (hg : Continuous g)
    (T : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ) :
    Continuous fun x => (outerOp w (g x))ᴴ * T * outerOp w (g x) :=
  ((continuous_outerOp w hg).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul (continuous_outerOp w hg)

/-- The averaged tester is positive. -/
theorem posSemidef_avgConj (w : Word r) (hg : Continuous g)
    {T : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ} (hT : T.PosSemidef) :
    (avgConj ν w g T).PosSemidef :=
  Rqc.posSemidef_mint (continuous_outerOp_conj w hg T) fun _ => hT.conjTranspose_mul_mul_same _

/-- **Acceptance of the averaged tester:** `Tr(T_av J_w(V)) = E_x Tr(T J_w(g x · V))`. -/
theorem trace_avgConj_mul_wordLink (w : Word r) (hg : Continuous g)
    (T : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ)
    (V : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    (avgConj ν w g T * wordLink w V).trace = ∫ x, (T * wordLink w (g x * V)).trace ∂ν := by
  rw [avgConj, Rqc.mint_mul_right _ (continuous_outerOp_conj w hg T),
    Rqc.trace_mint ((continuous_outerOp_conj w hg T).matrix_mul continuous_const)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [wordLink_mul, show (outerOp w (g x))ᴴ * T * outerOp w (g x) * wordLink w V =
    (outerOp w (g x))ᴴ * (T * (outerOp w (g x) * wordLink w V)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Pairing with the averaged strategy:** `Tr(X S_A) = E_x Tr(X J_w(g x))`. -/
theorem trace_mul_avgLink (w : Word r) (hg : Continuous g)
    (X : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ) :
    (X * avgLink ν w g).trace = ∫ x, (X * wordLink w (g x)).trace ∂ν := by
  rw [avgLink, Rqc.mint_mul_left _ (continuous_wordLink w hg),
    Rqc.trace_mint (continuous_const.matrix_mul (continuous_wordLink w hg))]

/-- `Tr_{O_r}` as a `ℂ`-linear map. -/
def traceLastOutLM (r : ℕ) :
    Matrix (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ →ₗ[ℂ]
    Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ where
  toFun := Rqc.traceLastOut
  map_add' S S' := by
    ext ⟨x, a⟩ ⟨y, a'⟩
    simp only [Rqc.traceLastOut_apply, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c S := by
    ext ⟨x, a⟩ ⟨y, a'⟩
    simp only [Rqc.traceLastOut_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

/-- **The outer segment gives a strategy:** for a continuous family of unitaries, `S_A = E_x J_w(g x)` is a
deterministic `r`-round strategy. -/
theorem isStrategy_avgLink (hg : Continuous g) (hgU : ∀ x, g x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) :
    ∀ {r : ℕ} (w : Word r), Rqc.IsStrategy r (avgLink ν w g)
  | 0, w => by
    rw [Rqc.isStrategy_zero, avgLink]
    have h : ∀ x, wordLink w (g x) = 1 := fun x =>
      Rqc.isStrategy_zero.1 (isStrategy_wordLink w (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (hgU x))
        (Rqc.mul_conjTranspose_self_of_mem_unitaryGroup (hgU x)))
    simp only [h]
    exact Rqc.mint_const ν _
  | r + 1, w => by
    refine Rqc.isStrategy_succ.2 ⟨Rqc.posSemidef_mint (continuous_wordLink w hg) fun x => Rqc.posSemidef_linkOp _,
      avgLink ν (initWord w) g, isStrategy_avgLink hg hgU (initWord w), ?_⟩
    have h : ∀ x, Rqc.traceLastOut (wordLink w (g x)) =
        wordLink (initWord w) (g x) ⊗ₖ (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) := fun x =>
      Rqc.traceLastOut_linkOp _ ((w (Fin.last r)).apply_conjTranspose_mul_self
        (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (hgU x)) (Rqc.mul_conjTranspose_self_of_mem_unitaryGroup (hgU x)))
    have e : Rqc.traceLastOut (Rqc.mint ν fun x => wordLink w (g x)) =
        Rqc.mint ν (fun x => Rqc.traceLastOut (wordLink w (g x))) :=
      Rqc.linearMap_mint (μ := ν) (traceLastOutLM (n := n) (q := q) r) (continuous_wordLink w hg)
    show Rqc.traceLastOut (Rqc.mint ν fun x => wordLink w (g x)) = _
    rw [e]
    simp only [h]
    rw [avgLink, Rqc.mint_kronecker_one]

variable (w : Word (r + 1))

/-- **(3.22), the identity.** `L_N(S_A) = E_x (outerOp w (g x))† N (outerOp w (g x))` with `N = 1_{O_r} ⊗ Ξ`,
for a word whose last letter does not swap the wires. -/
theorem posLink_avgLink (hlast : (w (Fin.last r)).swaps = false) (hg : Continuous g)
    (hgU : ∀ x, g x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ)
    (Ξ : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ) :
    posLink w Ξ (avgLink ν (initWord w) g) = avgConj ν w g (Rqc.idLastOut Ξ) := by
  have e := Rqc.linearMap_mint (μ := ν) (posLinkLM w Ξ) (continuous_wordLink (initWord w) hg)
  change posLink w Ξ (avgLink ν (initWord w) g) = Rqc.mint ν (fun x => posLink w Ξ (wordLink (initWord w) (g x)))
    at e
  rw [e, avgConj]
  congr 1
  funext x
  exact (outerOp_conj_idLastOut w hlast (hgU x) Ξ).symm

/-- **Eisert (3.22).** If `0 ⪯ T ⪯ N = 1_{O_r} ⊗ Ξ` and the last letter of `w` does not swap the wires, then the
averaged tester satisfies `T_av ⪯ L_N(S_A)`. -/
theorem posSemidef_posLink_avgLink_sub_avgConj (hlast : (w (Fin.last r)).swaps = false) (hg : Continuous g)
    (hgU : ∀ x, g x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ)
    {Ξ : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ}
    {T : Matrix (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ}
    (hTN : (Rqc.idLastOut Ξ - T).PosSemidef) :
    (posLink w Ξ (avgLink ν (initWord w) g) - avgConj ν w g T).PosSemidef := by
  rw [posLink_avgLink w hlast hg hgU, avgConj, avgConj,
    Rqc.mint_sub (continuous_outerOp_conj w hg _) (continuous_outerOp_conj w hg _)]
  refine Rqc.posSemidef_mint ((continuous_outerOp_conj w hg _).sub (continuous_outerOp_conj w hg _)) fun x => ?_
  have h := hTN.conjTranspose_mul_mul_same (outerOp w (g x))
  rwa [Matrix.mul_sub, Matrix.sub_mul] at h

end Avg

/-! ## Eq. (3.23): the Haar normalizer -/

section Haar

variable {r : ℕ} (w : Word (r + 1))

/-- The Haar normalizer `H = L_N(S_Haar)` of Eisert (3.23), with `S_Haar = E_Haar J_{w'}(U)`. -/
def haarNorm
    (Ξ : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ) :
    Matrix (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ :=
  posLink w Ξ (avgLink (haar (StrongDesign.Reg n q)) (initWord w)
    (fun U : UG (StrongDesign.Reg n q) => (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)))

variable {Ξ : Matrix ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q)
      ((Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) × StrongDesign.Reg n q) ℂ}

/-- **Eisert (3.23).** `H = ∫ (outerOp w U)† N (outerOp w U) dU` (Haar), for a word whose last letter does not swap
the wires. -/
theorem haarNorm_eq (hlast : (w (Fin.last r)).swaps = false) :
    haarNorm w Ξ = avgConj (haar (StrongDesign.Reg n q)) w
      (fun U : UG (StrongDesign.Reg n q) => (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ))
      (Rqc.idLastOut Ξ) :=
  posLink_avgLink w hlast continuous_subtype_val (fun U => U.2) Ξ

theorem posSemidef_haarNorm (hlast : (w (Fin.last r)).swaps = false) (hΞ : Ξ.PosSemidef) :
    (haarNorm w Ξ).PosSemidef := by
  rw [haarNorm_eq w hlast]
  exact posSemidef_avgConj w continuous_subtype_val (Rqc.posSemidef_idLastOut hΞ)

/-- **Haar averages are invariant:** `(outerOp w V)† T_av (outerOp w V) = T_av` for the Haar average
`T_av = ∫ (outerOp w U)† T (outerOp w U) dU` and unitary `V`. -/
theorem conj_avgConj_haar {r : ℕ} (w' : Word r)
    (T : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ)
    {V : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ} (hV : V ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) :
    (outerOp w' V)ᴴ * avgConj (haar (StrongDesign.Reg n q)) w'
        (fun U : UG (StrongDesign.Reg n q) => (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) T *
      outerOp w' V =
    avgConj (haar (StrongDesign.Reg n q)) w'
        (fun U : UG (StrongDesign.Reg n q) => (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) T := by
  have hFc := continuous_outerOp_conj w' (continuous_subtype_val (p := fun U => U ∈ unitaryGroup _ ℂ)) T
  rw [avgConj, Rqc.mint_mul_left _ hFc, Rqc.mint_mul_right _ (continuous_const.matrix_mul hFc)]
  have h := Rqc.mint_mul_right_eq_self (ν := haar (StrongDesign.Reg n q))
    (fun U : UG (StrongDesign.Reg n q) =>
      (outerOp w' (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ))ᴴ * T *
        outerOp w' (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) ⟨V, hV⟩
  refine Eq.trans (congrArg (Rqc.mint (haar (StrongDesign.Reg n q))) (funext fun U => ?_)) h
  have hc : ((U * ⟨V, hV⟩ : UG (StrongDesign.Reg n q)) : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) =
      (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) * V := rfl
  rw [hc, outerOp_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **`H` is invariant:** it commutes with every `outerOp w V`, i.e. with `R_w(V) ⊗ 1` (`V` unitary). -/
theorem commute_haarNorm_outerOp (hlast : (w (Fin.last r)).swaps = false)
    {V : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ} (hV : V ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) :
    Commute (haarNorm w Ξ) (outerOp w V) := by
  have hinv := conj_avgConj_haar w (Rqc.idLastOut Ξ) hV
  rw [← haarNorm_eq w hlast] at hinv
  show haarNorm w Ξ * outerOp w V = outerOp w V * haarNorm w Ξ
  calc haarNorm w Ξ * outerOp w V = outerOp w V * ((outerOp w V)ᴴ * haarNorm w Ξ * outerOp w V) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, outerOp_mul_conjTranspose_self w hV, Matrix.one_mul]
    _ = outerOp w V * haarNorm w Ξ := by rw [hinv]

/-- **Eisert (3.24).** If `N = 1_{O_r} ⊗ Ξ` is a co-strategy, then `Tr(H J_w(W)) = 1` for every unitary `W`
(in particular `Tr(H J_w(1)) = 1`, which is `⟨⟨I|H|I⟩⟩ = 1` in the canonical ordering). -/
theorem trace_haarNorm_mul_wordLink (hlast : (w (Fin.last r)).swaps = false)
    (hN : Rqc.IsCoStrategy (r + 1) (Rqc.idLastOut Ξ))
    {W : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ} (hW : W ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) :
    (haarNorm w Ξ * wordLink w W).trace = 1 := by
  rw [haarNorm_eq w hlast, trace_avgConj_mul_wordLink w continuous_subtype_val]
  have h : ∀ U : UG (StrongDesign.Reg n q),
      (Rqc.idLastOut Ξ * wordLink w ((U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) * W)).trace = 1 :=
    fun U => by
      have hUW : (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) * W ∈
          unitaryGroup (StrongDesign.Reg n q) ℂ := Submonoid.mul_mem _ U.2 hW
      exact Rqc.trace_mul_eq_one hN (isStrategy_wordLink w (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hUW)
        (Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hUW))
  simp only [h, integral_const]
  simp

end Haar

end StrongKDesign
