import Mathlib.Logic.Equiv.Prod
import RqcLean.Channel.Strategy

/-!
# Vectorization, link operators of query sequences, and the wire permutation to parallel moments

Conventions of the Eisert notes, §3.1–3.2 (eqs. (3.1), (3.2), (3.14)). The unnormalized vectorization of
`V : Matrix β α ℂ` is `|V⟩⟩ = ∑_{b,a} V_{ba} |b⟩|a⟩`, a vector on `β × α`: the first factor is the output, the
second the input (`vec`). The Choi operator of the channel `X ↦ V X V†` is `|V⟩⟩⟨⟨V|` (`vecProj`).

For a sequence `V : κ → Matrix β α ℂ` of queries (one per slot `j : κ`), the link operator is
`J = ⊗_j |V_j⟩⟩⟨⟨V_j|` on the wires `κ → β × α` (`linkOp`); it is the rank-one operator of `tvec V = ⊗_j |V_j⟩⟩`.
For `κ = Fin r` and every `V_j` an isometry, `J` is a deterministic `r`-round strategy (`isStrategy_linkOp`).

**Wire permutation.** Given a swap pattern `s : κ → Bool`, `wireSwap s : (κ → ι × ι) ≃ (κ → ι) × (κ → ι)` swaps
output and input of every slot with `s j = true` and then groups all outputs before all inputs. With
`|Wᵀ⟩⟩ = SWAP |W⟩⟩`, the slots `Wᵀ` (swapped) and `W` (not swapped) both become `|W⟩⟩`, and
`⊗_j |V_j⟩⟩ = |⊗_j W_j⟩⟩` after the permutation (`tvec_wireSwap`, `reindex_wireSwap_linkOp`):

`Π (⊗_j |V_j⟩⟩⟨⟨V_j|) Π† = |kronPi W⟩⟩⟨⟨kronPi W|`, `V_j = if s j then (W j)ᵀ else W j`,

where `kronPi W = ⊗_j W_j` on `κ → ι` (`kronPi`). This is Eisert (3.14): the letters `Uᵀ` and `U† = Ūᵀ` are
swapped slots with `W_j = U` and `W_j = Ū`. Sorting the slots into two groups identifies `kronPi` of a
`Sum.elim` with a Kronecker product (`reindex_kronPi_sumElim`), and a relabelling of slots is a reindexing
(`reindex_kronPi_arrowCongr`); `Misc/Designs/StrongKDesign/Sandwich/Link.lean` combines them into `R_w(U) ≅ U^{⊗p} ⊗ Ū^{⊗p'}`.

Main results:
* `vec_transpose`, `vec_conjTranspose`, `vec_map_star`, `vec_mul_mul : vec (A V B) = (A ⊗ Bᵀ) vec V`,
  `star_vec_dotProduct_vec : ⟨⟨A|B⟩⟩ = tr(A† B)`;
* `vecProj_mul_mul : |A V B⟩⟩⟨⟨A V B| = (A ⊗ Bᵀ) |V⟩⟩⟨⟨V| (A ⊗ Bᵀ)†`, `reindex_prodCongr_vecProj`;
* `linkOp_apply`, `tvec_wireSwap`, `reindex_wireSwap_linkOp`;
* `kronPi_mul`, `kronPi_conjTranspose`, `reindex_kronPi_arrowCongr`, `reindex_kronPi_sumElim`;
* `isStrategy_linkOp`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

variable {ι α β κ : Type*}

/-! ## Vectorization -/

/-- The unnormalized vectorization `|V⟩⟩ = ∑_{b,a} V_{ba} |b⟩|a⟩` (output first, input second). -/
def vec (V : Matrix β α ℂ) : β × α → ℂ := fun p => V p.1 p.2

@[simp] theorem vec_apply (V : Matrix β α ℂ) (b : β) (a : α) : vec V (b, a) = V b a := rfl

/-- `|Vᵀ⟩⟩ = SWAP |V⟩⟩`. -/
theorem vec_transpose (V : Matrix β α ℂ) : vec Vᵀ = vec V ∘ Prod.swap := rfl

/-- `|V†⟩⟩ = SWAP |V̄⟩⟩`. -/
theorem vec_conjTranspose (V : Matrix β α ℂ) : vec Vᴴ = star (vec V ∘ Prod.swap) := rfl

/-- `|V̄⟩⟩ = conj |V⟩⟩`. -/
theorem vec_map_star (V : Matrix β α ℂ) : vec (V.map star) = star (vec V) := rfl

theorem vec_add (V W : Matrix β α ℂ) : vec (V + W) = vec V + vec W := rfl

theorem vec_smul (c : ℂ) (V : Matrix β α ℂ) : vec (c • V) = c • vec V := rfl

/-- `|A V B⟩⟩ = (A ⊗ Bᵀ) |V⟩⟩`. -/
theorem vec_mul_mul {β' α' : Type*} [Fintype β] [Fintype α] (A : Matrix β' β ℂ) (V : Matrix β α ℂ)
    (B : Matrix α α' ℂ) : vec (A * V * B) = (A ⊗ₖ Bᵀ) *ᵥ vec V := by
  funext p
  obtain ⟨b, a⟩ := p
  simp only [vec, Matrix.mulVec, dotProduct, Matrix.mul_apply, kroneckerMap_apply, transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- `⟨⟨A|B⟩⟩ = tr(A† B)`. -/
theorem star_vec_dotProduct_vec [Fintype β] [Fintype α] (A B : Matrix β α ℂ) :
    star (vec A) ⬝ᵥ vec B = (Aᴴ * B).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Pi.star_apply, vec_apply]
  exact Finset.sum_comm

/-- `|V⟩⟩⟨⟨V|`, the Choi operator of the channel `X ↦ V X V†`. -/
def vecProj (V : Matrix β α ℂ) : Matrix (β × α) (β × α) ℂ := vecMulVec (vec V) (star (vec V))

theorem vecProj_apply (V : Matrix β α ℂ) (x y : β × α) :
    vecProj V x y = V x.1 x.2 * star (V y.1 y.2) := rfl

theorem posSemidef_vecProj [Fintype β] [Fintype α] (V : Matrix β α ℂ) : (vecProj V).PosSemidef :=
  posSemidef_vecMulVec_self_star _

/-- `|M u⟩⟨M u| = M |u⟩⟨u| M†`. -/
theorem vecMulVec_mulVec_star {m n : Type*} [Fintype m] (M : Matrix n m ℂ) (u : m → ℂ) :
    vecMulVec (M *ᵥ u) (star (M *ᵥ u)) = M * vecMulVec u (star u) * Mᴴ := by
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `|A V B⟩⟩⟨⟨A V B| = (A ⊗ Bᵀ) |V⟩⟩⟨⟨V| (A ⊗ Bᵀ)†`. -/
theorem vecProj_mul_mul {β' α' : Type*} [Fintype β] [Fintype α] (A : Matrix β' β ℂ) (V : Matrix β α ℂ)
    (B : Matrix α α' ℂ) : vecProj (A * V * B) = (A ⊗ₖ Bᵀ) * vecProj V * (A ⊗ₖ Bᵀ)ᴴ := by
  rw [vecProj, vecProj, vec_mul_mul, vecMulVec_mulVec_star]

/-- Reindexing input and output: `|reindex e f V⟩⟩⟨⟨reindex e f V| = reindex (e × f) |V⟩⟩⟨⟨V|`. -/
theorem reindex_prodCongr_vecProj {β' α' : Type*} (e : β ≃ β') (f : α ≃ α') (V : Matrix β α ℂ) :
    reindex (e.prodCongr f) (e.prodCongr f) (vecProj V) = vecProj (reindex e f V) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rfl

/-- `reindex (e.trans f) = reindex f ∘ reindex e` on square matrices. -/
theorem reindex_reindex {m m' m'' : Type*} (e : m ≃ m') (f : m' ≃ m'') (M : Matrix m m ℂ) :
    reindex (e.trans f) (e.trans f) M = reindex f f (reindex e e M) :=
  (congrArg (fun g : Matrix m m ℂ ≃ Matrix m'' m'' ℂ => g M) (Matrix.reindex_trans e e f f)).symm

/-! ## Link operators of query sequences -/

section Link

variable [Fintype κ]

/-- `⊗_j |V_j⟩⟩` on the wires `κ → β × α`. -/
def tvec (V : κ → Matrix β α ℂ) : (κ → β × α) → ℂ := fun x => ∏ j, V j (x j).1 (x j).2

/-- The link (Choi) operator `⊗_j |V_j⟩⟩⟨⟨V_j|` of the query sequence `V`. -/
def linkOp (V : κ → Matrix β α ℂ) : Matrix (κ → β × α) (κ → β × α) ℂ := vecMulVec (tvec V) (star (tvec V))

theorem linkOp_apply' (V : κ → Matrix β α ℂ) (x y : κ → β × α) :
    linkOp V x y = tvec V x * star (tvec V y) := rfl

/-- `J = ⊗_j |V_j⟩⟩⟨⟨V_j|` entrywise. -/
theorem linkOp_apply (V : κ → Matrix β α ℂ) (x y : κ → β × α) :
    linkOp V x y = ∏ j, vecProj (V j) (x j) (y j) := by
  rw [linkOp_apply', tvec, tvec, star_prod, ← Finset.prod_mul_distrib]
  rfl

theorem posSemidef_linkOp [Fintype β] [Fintype α] (V : κ → Matrix β α ℂ) : (linkOp V).PosSemidef :=
  posSemidef_vecMulVec_self_star _

end Link

/-! ## Kronecker products over slots -/

section KronPi

variable [Fintype κ]

/-- `⊗_j W_j` on `κ → ι`. -/
def kronPi (W : κ → Matrix ι ι ℂ) : Matrix (κ → ι) (κ → ι) ℂ := Matrix.of fun x y => ∏ j, W j (x j) (y j)

@[simp] theorem kronPi_apply (W : κ → Matrix ι ι ℂ) (x y : κ → ι) : kronPi W x y = ∏ j, W j (x j) (y j) := rfl

theorem kronPi_mul [Fintype ι] [DecidableEq κ] (A B : κ → Matrix ι ι ℂ) : kronPi A * kronPi B = kronPi fun j => A j * B j := by
  ext x y
  simp only [Matrix.mul_apply, kronPi_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j (c : ι) => A j (x j) c * B j c (y j)).symm

theorem kronPi_conjTranspose (A : κ → Matrix ι ι ℂ) : (kronPi A)ᴴ = kronPi fun j => (A j)ᴴ := by
  ext x y
  simp [Matrix.conjTranspose_apply, star_prod]

theorem kronPi_transpose (A : κ → Matrix ι ι ℂ) : (kronPi A)ᵀ = kronPi fun j => (A j)ᵀ := by
  ext x y
  simp

theorem kronPi_map_star (A : κ → Matrix ι ι ℂ) : (kronPi A).map star = kronPi fun j => (A j).map star := by
  ext x y
  simp

/-- Relabelling the slots by `e : κ ≃ κ'` is a reindexing. -/
theorem reindex_kronPi_arrowCongr {κ' : Type*} [Fintype κ'] (e : κ ≃ κ') (W : κ → Matrix ι ι ℂ) :
    reindex (e.arrowCongr (Equiv.refl ι)) (e.arrowCongr (Equiv.refl ι)) (kronPi W) =
      kronPi fun j => W (e.symm j) := by
  ext x y
  simp only [reindex_apply, submatrix_apply, kronPi_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
    Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id]
  exact Fintype.prod_equiv e _ _ fun j => by simp

/-- Two groups of slots: `⊗_{κ₁ ⊕ κ₂} = (⊗_{κ₁}) ⊗ (⊗_{κ₂})`. -/
theorem reindex_kronPi_sumElim {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (A : κ₁ → Matrix ι ι ℂ)
    (B : κ₂ → Matrix ι ι ℂ) :
    reindex (Equiv.sumArrowEquivProdArrow κ₁ κ₂ ι) (Equiv.sumArrowEquivProdArrow κ₁ κ₂ ι)
      (kronPi (Sum.elim A B)) = kronPi A ⊗ₖ kronPi B := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp [Fintype.prod_sum_type, kroneckerMap_apply, Equiv.sumArrowEquivProdArrow]

end KronPi

/-! ## The wire permutation -/

section Wire

/-- Swap output and input of the slots with `s j = true`, then group all outputs before all inputs. -/
def wireSwap (s : κ → Bool) : (κ → ι × ι) ≃ (κ → ι) × (κ → ι) where
  toFun x := (fun j => if s j then (x j).2 else (x j).1, fun j => if s j then (x j).1 else (x j).2)
  invFun p := fun j => if s j then (p.2 j, p.1 j) else (p.1 j, p.2 j)
  left_inv x := by
    funext j
    by_cases h : s j <;> simp [h]
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> by_cases h : s j <;> simp [h]

@[simp] theorem wireSwap_apply (s : κ → Bool) (x : κ → ι × ι) :
    wireSwap s x = (fun j => if s j then (x j).2 else (x j).1, fun j => if s j then (x j).1 else (x j).2) :=
  rfl

variable [Fintype κ]

/-- Eisert (3.14) for vectors: after the wire permutation, `⊗_j |V_j⟩⟩ = |⊗_j W_j⟩⟩`, where
`V_j = (W j)ᵀ` on swapped slots and `V_j = W j` otherwise. -/
theorem tvec_wireSwap (s : κ → Bool) (W : κ → Matrix ι ι ℂ) (x : κ → ι × ι) :
    tvec (fun j => if s j then (W j)ᵀ else W j) x = vec (kronPi W) (wireSwap s x) := by
  simp only [tvec, wireSwap_apply, vec, kronPi_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : s j <;> simp [h]

/-- Eisert (3.14): the wire permutation `Π = wireSwap s` takes the link operator of the sequence
`V_j = if s j then (W j)ᵀ else W j` to `|⊗_j W_j⟩⟩⟨⟨⊗_j W_j|`: `Π J Π† = |kronPi W⟩⟩⟨⟨kronPi W|`. -/
theorem reindex_wireSwap_linkOp (s : κ → Bool) (W : κ → Matrix ι ι ℂ) :
    reindex (wireSwap s) (wireSwap s) (linkOp fun j => if s j then (W j)ᵀ else W j) = vecProj (kronPi W) := by
  ext x y
  simp only [reindex_apply, submatrix_apply, linkOp_apply', tvec_wireSwap, Equiv.apply_symm_apply]
  rfl

/-- `J = Π† |kronPi W⟩⟩⟨⟨kronPi W| Π`, the inverse form of `reindex_wireSwap_linkOp`. -/
theorem linkOp_eq_submatrix_wireSwap (s : κ → Bool) (W : κ → Matrix ι ι ℂ) :
    (linkOp fun j => if s j then (W j)ᵀ else W j) = (vecProj (kronPi W)).submatrix (wireSwap s) (wireSwap s) := by
  rw [← reindex_wireSwap_linkOp s W, reindex_apply, submatrix_submatrix]
  simp

end Wire

/-! ## Link operators of isometries are strategies -/

section Strategy

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem tvec_snoc {r : ℕ} (V : Fin (r + 1) → Matrix β α ℂ) (x : Wires β α r) (c : β × α) :
    tvec V (Fin.snoc (α := fun _ => β × α) x c) = tvec (fun j => V j.castSucc) x * V (Fin.last r) c.1 c.2 := by
  simp [tvec, Fin.prod_univ_castSucc]

omit [Fintype α] [DecidableEq β] in
/-- `Tr_{O_r}` of the link operator of isometries `V_j† V_j = 1` is `J' ⊗ 1_{I_r}`, `J'` the link operator of the
first `r` queries. -/
theorem traceLastOut_linkOp {r : ℕ} (V : Fin (r + 1) → Matrix β α ℂ) (hV : (V (Fin.last r))ᴴ * V (Fin.last r) = 1) :
    traceLastOut (linkOp V) = linkOp (fun j => V j.castSucc) ⊗ₖ (1 : Matrix α α ℂ) := by
  ext ⟨x, a⟩ ⟨y, a'⟩
  have hsum : ∑ b, V (Fin.last r) b a * star (V (Fin.last r) b a') = (1 : Matrix α α ℂ) a a' := by
    have h := congrFun (congrFun hV a') a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    have e1 : (1 : Matrix α α ℂ) a' a = (1 : Matrix α α ℂ) a a' := by
      show (1 : Matrix α α ℂ)ᵀ a a' = _
      rw [Matrix.transpose_one]
    rw [← e1, ← h]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [traceLastOut_apply, kroneckerMap_apply, linkOp_apply', ← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [linkOp_apply', tvec_snoc, tvec_snoc, star_mul']
  ring

/-- The link operator of a sequence of isometries `V_j† V_j = 1` (in particular of unitary queries) is a
deterministic `r`-round strategy. -/
theorem isStrategy_linkOp {r : ℕ} (V : Fin r → Matrix β α ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1) :
    IsStrategy r (linkOp V) := by
  induction r with
  | zero =>
    rw [isStrategy_zero]
    ext x y
    rw [Subsingleton.elim x y, Matrix.one_apply_eq, linkOp_apply]
    simp
  | succ r ih =>
    exact isStrategy_succ.2 ⟨posSemidef_linkOp V, _, ih _ fun j => hV j.castSucc,
      traceLastOut_linkOp V (hV _)⟩

end Strategy

end Rqc
