import PathGap.Region
import RqcLean.Haar.PauliTwirl

/-!
# Three consecutive sites inside a longer path

Let `s` embed the sites of a path of length `ℓ` into `n` sites. Fixing the values of all copies on the sites outside the
image of `s`, for the row and the column index, cuts an operator on `t` copies of the `n` sites into operators on `t`
copies of the `ℓ` sites, its slices.

## Main results

* `sum_trace_slice`: the Hilbert–Schmidt pairings of the slices add up to the pairing of the operators, and
  `eq_of_slice_eq`: the slices determine the operator;
* `slice_edgeTwirlL`: slicing turns the twirl over an edge inside the image of `s` into the corresponding edge twirl on
  `ℓ` sites;
* `slice_regionTwirl`: slicing turns the twirl over the image of `s` into the global twirl on `ℓ` sites;
* **`neighbour_of_threeSiteBound`**: the three-site bound gives `‖E_{i+1} E_i − G‖ ≤ overlap q` on `n` sites, with `G`
  the twirl over the sites `i, i + 1, i + 2`.
-/

open Matrix MeasureTheory Rqc
open scoped Kronecker

noncomputable section

namespace PathGap

variable {n ℓ q : ℕ}

/-! ## The sites inside and outside -/

section Sites

variable (s : Fin ℓ ↪ Fin n)

/-- The sites `0, …, ℓ − 1` as the sites of the image of `s`. -/
def blockSiteEquiv : Fin ℓ ≃ ↥(Finset.univ.map s) :=
  Equiv.ofBijective (fun j => ⟨s j, Finset.mem_map_of_mem s (Finset.mem_univ j)⟩)
    ⟨fun _ _ h => s.injective (congrArg Subtype.val h), fun k => by
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 k.2
      exact ⟨j, Subtype.ext hj⟩⟩

/-- Configurations of the `ℓ` sites as configurations of the image of `s`. -/
def blockConfEquiv (q : ℕ) : Reg ℓ q ≃ (↥(Finset.univ.map s) → Fin q) :=
  Equiv.arrowCongr (blockSiteEquiv s) (Equiv.refl _)

/-- Configurations of the sites outside the image of `s`. -/
abbrev OutReg (q : ℕ) := CompReg (Finset.univ.map s) q

/-- A configuration of the `n` sites is one of the `ℓ` sites, along `s`, and one of the sites outside. -/
def siteEquiv (q : ℕ) : Reg n q ≃ Reg ℓ q × OutReg s q :=
  (splitReg (Finset.univ.map s) q).trans ((blockConfEquiv s q).symm.prodCongr (Equiv.refl _))

/-- The operator `U` on the image of `s`, extended by the identity on the other sites. -/
def embedBlock (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  embedGate (Finset.univ.map s) (Matrix.reindex (blockConfEquiv s q) (blockConfEquiv s q) U)

theorem embedBlock_apply (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) (x y : Reg n q) :
    embedBlock s U x y = U (siteEquiv s q x).1 (siteEquiv s q y).1 *
      (1 : Matrix (OutReg s q) (OutReg s q) ℂ) (siteEquiv s q x).2 (siteEquiv s q y).2 :=
  embedGate_apply _ _ x y

theorem embedBlock_apply' (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) (x y : Reg n q) :
    embedBlock s U x y = U (fun j => x (s j)) (fun j => y (s j)) *
      if ∀ k, k ∉ Finset.univ.map s → x k = y k then 1 else 0 :=
  embedGate_apply' _ _ x y

/-- A gate on an edge inside the image of `s` is the embedding of the gate on the corresponding edge. -/
theorem gateAt_eq_embedBlock {i : Fin (n - 1)} {e : Fin (ℓ - 1)} (hL : s (siteL e) = siteL i)
    (hR : s (siteR e) = siteR i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    gateAt i u = embedBlock s (gateAt e u) := by
  ext x y
  have hs : ∀ j, s j ∈ Finset.univ.map s := fun j => Finset.mem_map_of_mem s (Finset.mem_univ j)
  have hcond : (∀ k, k ≠ siteL i → k ≠ siteR i → x k = y k) ↔
      (∀ j, j ≠ siteL e → j ≠ siteR e → x (s j) = y (s j)) ∧ ∀ k, k ∉ Finset.univ.map s → x k = y k := by
    rw [← hL, ← hR]
    constructor
    · intro h
      exact ⟨fun j h1 h2 => h (s j) (fun h' => h1 (s.injective h')) (fun h' => h2 (s.injective h')),
        fun k hk => h k (fun h' => hk (h' ▸ hs _)) (fun h' => hk (h' ▸ hs _))⟩
    · rintro ⟨h1, h2⟩ k hk1 hk2
      by_cases hk : k ∈ Finset.univ.map s
      · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hk
        exact h1 j (fun h' => hk1 (by rw [h'])) (fun h' => hk2 (by rw [h']))
      · exact h2 k hk
  rw [embedBlock_apply']
  simp only [gateAt, Matrix.of_apply, hcond, hL, hR, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

end Sites

/-! ## Slices -/

section Slices

variable (s : Fin ℓ ↪ Fin n) (t : ℕ)

/-- Values of all copies on the sites outside the image of `s`, for the row and for the column index. -/
abbrev OutPair (q : ℕ) := (Fin t → OutReg s q) × (Fin t → OutReg s q)

/-- `t` copies of the `n` sites as `t` copies of the `ℓ` sites and `t` copies of the sites outside. -/
def copiesEquiv (q : ℕ) : (Fin t → Reg n q) ≃ (Fin t → Reg ℓ q) × (Fin t → OutReg s q) where
  toFun x := (fun c => (siteEquiv s q (x c)).1, fun c => (siteEquiv s q (x c)).2)
  invFun y := fun c => (siteEquiv s q).symm (y.1 c, y.2 c)
  left_inv x := by simp
  right_inv y := by simp

/-- The slice of `X` at `w`: the values on the sites outside the image of `s` are `w.1` in the row index and `w.2` in
the column index. -/
def slice (w : OutPair s t q) : Op n q t →ₗ[ℂ] Op ℓ q t where
  toFun X := blk (X.submatrix (copiesEquiv s t q).symm (copiesEquiv s t q).symm) w.1 w.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_apply (w : OutPair s t q) (X : Op n q t) :
    slice s t w X = blk (X.submatrix (copiesEquiv s t q).symm (copiesEquiv s t q).symm) w.1 w.2 := rfl

/-- The slices determine the operator. -/
theorem eq_of_slice_eq {X Y : Op n q t} (h : ∀ w, slice s t w X = slice s t w Y) : X = Y := by
  ext x y
  have h' := congrFun (congrFun (h ((copiesEquiv s t q x).2, (copiesEquiv s t q y).2)) (copiesEquiv s t q x).1)
    (copiesEquiv s t q y).1
  simpa [slice_apply, blk] using h'

/-- The Hilbert–Schmidt pairings of the slices add up to the pairing of the operators. -/
theorem sum_trace_slice (X Y : Op n q t) :
    ∑ w : OutPair s t q, ((slice s t w X)ᴴ * slice s t w Y).trace = (Xᴴ * Y).trace := by
  -- the entry bijection `((w₁, w₂), (a, b)) ↦ ((a, w₁), (b, w₂))`
  let σ : OutPair s t q × ((Fin t → Reg ℓ q) × (Fin t → Reg ℓ q)) ≃ (Fin t → Reg n q) × (Fin t → Reg n q) :=
    ((Equiv.prodComm _ _).trans (Equiv.prodProdProdComm _ _ _ _)).trans
      ((copiesEquiv s t q).symm.prodCongr (copiesEquiv s t q).symm)
  have h := Fintype.sum_equiv σ _ (fun p => inner ℂ (X p.1 p.2) (Y p.1 p.2)) fun _ => rfl
  simp only [← inner_vecE, PiLp.inner_apply, vecE_apply]
  conv_rhs => rw [← h, Fintype.sum_prod_type]
  rfl

theorem sum_hsRe_slice (X Y : Op n q t) : ∑ w : OutPair s t q, hsRe (slice s t w X) (slice s t w Y) = hsRe X Y := by
  simp only [hsRe]
  rw [← sum_trace_slice s t X Y, Complex.re_sum]

/-! ### Conjugations -/

/-- Reindexing by an equivalence commutes with conjugation. -/
theorem submatrix_conj {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (K X : Matrix ι ι ℂ) :
    (K * X * Kᴴ).submatrix e e = K.submatrix e e * X.submatrix e e * (K.submatrix e e)ᴴ := by
  rw [← submatrix_mul_equiv _ _ _ e _, ← submatrix_mul_equiv _ _ _ e _, conjTranspose_submatrix]

/-- Conjugation by `A ⊗ 1` acts on each block of the second factor as conjugation by `A`. -/
theorem blk_kron_one_conj {κ β : Type*} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (A : Matrix κ κ ℂ)
    (Y : Matrix (κ × β) (κ × β) ℂ) (a b : β) :
    blk ((A ⊗ₖ (1 : Matrix β β ℂ)) * Y * (A ⊗ₖ (1 : Matrix β β ℂ))ᴴ) a b = A * blk Y a b * Aᴴ := by
  ext i j
  exact kron_one_mul_mul_apply A A Y i j a b

/-- `(U ⊗ 1)^{⊗t}` is `U^{⊗t} ⊗ 1` after splitting off the outside sites of all copies. -/
theorem tpowι_embedBlock_submatrix (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) :
    (tpowι t (embedBlock s U)).submatrix (copiesEquiv s t q).symm (copiesEquiv s t q).symm =
      tpowι t U ⊗ₖ (1 : Matrix (Fin t → OutReg s q) (Fin t → OutReg s q) ℂ) := by
  ext ⟨a, z⟩ ⟨a', z'⟩
  rw [← tpowι_one (ι := OutReg s q) t]
  change ∏ c, embedBlock s U ((siteEquiv s q).symm (a c, z c)) ((siteEquiv s q).symm (a' c, z' c)) =
    (∏ c, U (a c) (a' c)) * ∏ c, (1 : Matrix (OutReg s q) (OutReg s q) ℂ) (z c) (z' c)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [embedBlock_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Slicing turns the conjugation by `(U ⊗ 1)^{⊗t}` into the conjugation by `U^{⊗t}`. -/
theorem slice_conj (w : OutPair s t q) (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) (X : Op n q t) :
    slice s t w (tpowι t (embedBlock s U) * X * (tpowι t (embedBlock s U))ᴴ) =
      tpowι t U * slice s t w X * (tpowι t U)ᴴ := by
  rw [slice_apply, slice_apply, submatrix_conj, tpowι_embedBlock_submatrix, blk_kron_one_conj]

/-- Slicing commutes with entrywise integrals. -/
theorem slice_mint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : OutPair s t q) (f : Ω → Op n q t) :
    slice s t w (mint μ f) = mint μ fun x => slice s t w (f x) := rfl

/-! ### Twirls -/

/-- Slicing turns the twirl over an edge inside the image of `s` into the twirl over the corresponding edge. -/
theorem slice_edgeTwirlL {i : Fin (n - 1)} {e : Fin (ℓ - 1)} (hL : s (siteL e) = siteL i) (hR : s (siteR e) = siteR i)
    (w : OutPair s t q) (X : Op n q t) :
    slice s t w (edgeTwirlL q t i X) = edgeTwirlL q t e (slice s t w X) := by
  rw [edgeTwirlL, edgeTwirlL, groupTwirl_apply, groupTwirl_apply, slice_mint]
  refine congrArg (mint (haarι (Fin q × Fin q))) (funext fun u => ?_)
  change slice s t w (tpowι t (gateAt i _) * X * (tpowι t (gateAt i _))ᴴ) = _
  rw [gateAt_eq_embedBlock s hL hR, slice_conj]
  rfl

/-- The twirl over the image of `s` as an integral over the unitary group of the `ℓ` sites. -/
theorem regionTwirl_eq_mint (X : Op n q t) :
    regionTwirl q t (Finset.univ.map s) X = mint (haarι (Reg ℓ q)) fun U =>
      tpowι t (embedBlock s (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ)) * X *
        (tpowι t (embedBlock s (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ)))ᴴ := by
  let F : UGι (↥(Finset.univ.map s) → Fin q) → Op n q t := fun u =>
    tpowι t (embedGate (Finset.univ.map s) (u : Matrix _ _ ℂ)) * X *
      (tpowι t (embedGate (Finset.univ.map s) (u : Matrix _ _ ℂ)))ᴴ
  have hF : ∀ U : UGι (Reg ℓ q), F (reindexUG (blockConfEquiv s q) U) =
      tpowι t (embedBlock s (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ)) * X *
        (tpowι t (embedBlock s (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ)))ᴴ := fun _ => rfl
  ext x y
  simp only [mint, Matrix.of_apply, ← hF]
  exact (integral_reindexUG (blockConfEquiv s q) fun u => F u x y).symm

/-- Slicing turns the twirl over the image of `s` into the global twirl. -/
theorem slice_regionTwirl (w : OutPair s t q) (X : Op n q t) :
    slice s t w (regionTwirl q t (Finset.univ.map s) X) = globalTwirlL q t ℓ (slice s t w X) := by
  rw [regionTwirl_eq_mint, slice_mint, globalTwirlL, groupTwirl_apply]
  exact congrArg (mint (haarι (Reg ℓ q))) (funext fun U => slice_conj s t w _ X)

end Slices

/-! ## Two neighbouring edges -/

/-- The sites `i, i + 1, i + 2`. -/
def threeSites (i : ℕ) (hi : i + 2 < n) : Fin 3 ↪ Fin n where
  toFun j := ⟨i + j.1, by omega⟩
  inj' j j' h := by
    have h' := congrArg Fin.val h
    simp only at h'
    exact Fin.ext (by omega)

/-- **The three-site bound on a path of any length.** For neighbouring edges `i, j = i + 1` there is a projection `G`,
the twirl over the sites `i, i + 1, i + 2`, whose range both edge twirls fix, with `‖E_j E_i − G‖ ≤ overlap q`. -/
theorem neighbour_of_threeSiteBound {t : ℕ} (h3 : ThreeSiteBound q t) (i j : Fin (n - 1)) (hij : i.1 + 1 = j.1) :
    ∃ G : Op n q t →ₗ[ℂ] Op n q t, IsHSProjection G ∧ (∀ X, edgeTwirlL q t i (G X) = G X) ∧
      (∀ X, edgeTwirlL q t j (G X) = G X) ∧
      ∀ X, hsRe (edgeTwirlL q t j (edgeTwirlL q t i X) - G X) (edgeTwirlL q t j (edgeTwirlL q t i X) - G X) ≤
        overlap q ^ 2 * hsRe X X := by
  have hi : i.1 + 2 < n := by omega
  let s := threeSites i.1 hi
  have hiL : s (siteL (n := 3) 0) = siteL i := Fin.ext rfl
  have hiR : s (siteR (n := 3) 0) = siteR i := Fin.ext rfl
  have hjL : s (siteL (n := 3) 1) = siteL j := Fin.ext hij
  have hjR : s (siteR (n := 3) 1) = siteR j := Fin.ext (congrArg (· + 1) hij)
  refine ⟨regionTwirl q t (Finset.univ.map s), isHSProjection_regionTwirl q t _, fun X => ?_, fun X => ?_, fun X => ?_⟩
  · refine eq_of_slice_eq s t fun w => ?_
    rw [slice_edgeTwirlL s t hiL hiR, slice_regionTwirl]
    exact edgeTwirl_globalTwirl q t (n := 3) 0 _
  · refine eq_of_slice_eq s t fun w => ?_
    rw [slice_edgeTwirlL s t hjL hjR, slice_regionTwirl]
    exact edgeTwirl_globalTwirl q t (n := 3) 1 _
  · rw [← sum_hsRe_slice s t, ← sum_hsRe_slice s t X X, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [map_sub, slice_edgeTwirlL s t hjL hjR, slice_edgeTwirlL s t hiL hiR, slice_regionTwirl]
    exact h3 (slice s t w X)

end PathGap

end
