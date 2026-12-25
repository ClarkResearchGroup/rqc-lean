import RqcLean.Entropy.Factorization.GapFactor
import RqcLean.Haar.PauliTwirl

/-!
# Moving a gap inequality between registers: slices, reindexing, partial transposition

Tools for the gap of the strong-design proof (`StrongKDesign/Middle/PathBlock.lean`,
`StrongKDesign/Middle/PathBlockReg.lean`). A gap inequality `Δ ⟨X, (id − F) X⟩ ≤ Σᵢ ⟨X, (id − Eᵢ) X⟩`
(`RqcLean/Entropy/GapFactor.lean`) moves between registers along entry bijections (slices, reindexing) that
preserve the Hilbert–Schmidt pairing and intertwine the maps; the partial transpose of the second tensor factor
turns the conjugation by `A ⊗ B̄` into the conjugation by `A ⊗ B`.

## Main results

* `sliceMap σ w`, `sum_trace_sliceMap`, `sliceMap_mint`: the slices of an entry bijection
  `σ : W × (κ × κ) ≃ ι × ι` preserve the summed Hilbert–Schmidt pairing and commute with entrywise integrals;
  `hsGap_of_slices`: a gap inequality transfers along such slices.
* `ptSwap` (partial transpose of the second factor), `ptSwap_kron_conj`:
  `ptSwap ((A ⊗ B̄) Y (A ⊗ B̄)†) = (A ⊗ B) (ptSwap Y) (A ⊗ B)†`; `submatrix_conj`, `blk_kron_one_conj`,
  `copySplit` (`Fin (p + p') → R ≃ (Fin p → R) × (Fin p' → R)`).
-/

noncomputable section

namespace StrongKDesign

open Rqc
open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

/-! ## Slices of an entry bijection -/

section Entries

variable {ι : Type*} [Fintype ι]
variable {κ W : Type*}

/-- The slice `w` of an entry bijection `σ : W × (κ × κ) ≃ ι × ι`: `(sliceMap σ w X)_{kl} = X_{σ(w, k, l)}`. -/
def sliceMap (σ : W × (κ × κ) ≃ ι × ι) (w : W) : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun X := Matrix.of fun k l => X (σ (w, (k, l))).1 (σ (w, (k, l))).2
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

omit [Fintype ι] in
theorem sliceMap_apply (σ : W × (κ × κ) ≃ ι × ι) (w : W) (X : Matrix ι ι ℂ) (k l : κ) :
    sliceMap σ w X k l = X (σ (w, (k, l))).1 (σ (w, (k, l))).2 := rfl

/-- The slices of an entry bijection preserve the Hilbert–Schmidt pairing: `Σ_w tr((X_w)† Y_w) = tr(X† Y)`. -/
theorem sum_trace_sliceMap [Fintype κ] [Fintype W] (σ : W × (κ × κ) ≃ ι × ι) (X Y : Matrix ι ι ℂ) :
    ∑ w, ((sliceMap σ w X)ᴴ * sliceMap σ w Y).trace = (Xᴴ * Y).trace := by
  have h := Fintype.sum_equiv σ (fun x : W × (κ × κ) => star (X (σ x).1 (σ x).2) * Y (σ x).1 (σ x).2)
    (fun p : ι × ι => star (X p.1 p.2) * Y p.1 p.2) (fun _ => rfl)
  conv_rhs => rw [trace_conjTranspose_mul_eq_sum, ← h, Fintype.sum_prod_type]
  simp only [trace_conjTranspose_mul_eq_sum]
  rfl

omit [Fintype ι] in
/-- Slices commute with entrywise integrals. -/
theorem sliceMap_mint {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : W × (κ × κ) ≃ ι × ι) (w : W)
    (f : Ω → Matrix ι ι ℂ) : sliceMap σ w (mint μ f) = mint μ fun x => sliceMap σ w (f x) := rfl

end Entries

/-! ## Conjugations under reindexing, slicing and partial transposition -/

section Conj

variable {ι κ β : Type*} [Fintype ι] [Fintype κ] [Fintype β]

/-- Reindexing by an equivalence commutes with conjugation. -/
theorem submatrix_conj (e : κ ≃ ι) (K X : Matrix ι ι ℂ) :
    (K * X * Kᴴ).submatrix e e = K.submatrix e e * X.submatrix e e * (K.submatrix e e)ᴴ := by
  rw [← submatrix_mul_equiv _ _ _ e _, ← submatrix_mul_equiv _ _ _ e _, conjTranspose_submatrix]

/-- Conjugation by `A ⊗ 1` acts on each block `(a, b)` of the second factor as conjugation by `A`. -/
theorem blk_kron_one_conj [DecidableEq κ] [DecidableEq β] (A : Matrix κ κ ℂ) (Y : Matrix (κ × β) (κ × β) ℂ)
    (a b : β) : blk ((A ⊗ₖ (1 : Matrix β β ℂ)) * Y * (A ⊗ₖ (1 : Matrix β β ℂ))ᴴ) a b = A * blk Y a b * Aᴴ := by
  ext i j
  exact kron_one_mul_mul_apply A A Y i j a b

/-- The partial transpose of the second tensor factor: `(ptSwap Y)_{(a,c),(a',c')} = Y_{(a,c'),(a',c)}`. -/
def ptSwap (Y : Matrix (κ × β) (κ × β) ℂ) : Matrix (κ × β) (κ × β) ℂ :=
  Matrix.of fun x y => Y (x.1, y.2) (y.1, x.2)

/-- **Partial transposition turns `A ⊗ B̄` into `A ⊗ B`**:
`ptSwap ((A ⊗ B̄) Y (A ⊗ B̄)†) = (A ⊗ B) (ptSwap Y) (A ⊗ B)†`. -/
theorem ptSwap_kron_conj (A : Matrix κ κ ℂ) (B : Matrix β β ℂ) (Y : Matrix (κ × β) (κ × β) ℂ) :
    ptSwap ((A ⊗ₖ B.map (starRingEnd ℂ)) * Y * (A ⊗ₖ B.map (starRingEnd ℂ))ᴴ) =
      (A ⊗ₖ B) * ptSwap Y * (A ⊗ₖ B)ᴴ := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  simp only [ptSwap, of_apply, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
    map_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v1 _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v2 _ => Finset.sum_congr rfl fun u2 _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_conj]
  ring

/-- `Fin (p + p') → R ≃ (Fin p → R) × (Fin p' → R)`: the first `p` and the last `p'` coordinates. -/
def copySplit (p p' : ℕ) (R : Type*) : (Fin (p + p') → R) ≃ (Fin p → R) × (Fin p' → R) where
  toFun x := (fun i => x (Fin.castAdd p' i), fun j => x (Fin.natAdd p j))
  invFun a := Fin.append a.1 a.2
  left_inv x := Fin.append_castAdd_natAdd
  right_inv a := by ext i <;> simp

theorem copySplit_apply (p p' : ℕ) {R : Type*} (x : Fin (p + p') → R) :
    copySplit p p' R x = (fun i => x (Fin.castAdd p' i), fun j => x (Fin.natAdd p j)) := rfl

end Conj

/-! ## Moving a gap inequality along slices -/

section Transfer

variable {ι κ W : Type*} [Fintype ι] [Fintype κ] [Fintype W] {M : ℕ}

/-- **Gap transfer along slices.** Let `S w` (`w ∈ W`) be linear maps that preserve the summed Hilbert–Schmidt
pairing and intertwine `Eᵢ, F` with `E'ᵢ, F'`. A gap inequality for `E', F'` gives the same one for `E, F`. -/
theorem hsGap_of_slices (S : W → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (hS : ∀ X Y : Matrix ι ι ℂ, ∑ w, ((S w X)ᴴ * S w Y).trace = (Xᴴ * Y).trace)
    {E : Fin M → Matrix ι ι ℂ → Matrix ι ι ℂ} {F : Matrix ι ι ℂ → Matrix ι ι ℂ}
    {E' : Fin M → Matrix κ κ ℂ → Matrix κ κ ℂ} {F' : Matrix κ κ ℂ → Matrix κ κ ℂ}
    (hE : ∀ w i X, S w (E i X) = E' i (S w X)) (hF : ∀ w X, S w (F X) = F' (S w X)) {Δ : ℝ}
    (hgap : ∀ Y : Matrix κ κ ℂ, Δ * (Yᴴ * (Y - F' Y)).trace.re ≤ ∑ i, (Yᴴ * (Y - E' i Y)).trace.re)
    (X : Matrix ι ι ℂ) : Δ * (Xᴴ * (X - F X)).trace.re ≤ ∑ i, (Xᴴ * (X - E i X)).trace.re := by
  have hre : ∀ Z : Matrix ι ι ℂ, (Xᴴ * Z).trace.re = ∑ w, ((S w X)ᴴ * S w Z).trace.re := fun Z => by
    rw [← hS, Complex.re_sum]
  rw [hre]
  simp only [hre, map_sub, hE, hF]
  rw [Finset.mul_sum, Finset.sum_comm]
  exact Finset.sum_le_sum fun w _ => hgap (S w X)

end Transfer

end StrongKDesign

end
