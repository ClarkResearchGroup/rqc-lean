import RqcLean.Haar.Weingarten.GluingRegion
import RqcLean.Haar.Weingarten.InvariantForm
import RqcLean.Matrix.Functions.SquareRoot

/-!
# Twirling one of `t + 1` copies

Let `Y ⪰ 0` commute with all `U^{⊗(t+1)} ⊗ 1`. The Haar twirl of the first copy alone replaces the first tensor factor
by the maximally mixed state, and `(t+1)²` times the result dominates `Y`. The constant does not depend on the dimension
of the copies.

## Main results

* `firstCopyE e`: the decomposition of `I ≃ (Fin (t+1) → κ) × S` with the first copy as the region and everything else
  as the spectator. `regionTwirl κ 1 (firstCopyE e)` is the twirl of the first copy.
* `regionTwirl_one_apply`: the entries of the twirl of one copy.
* `exists_eq_sum_swap_mul`: a matrix in the commutant of `U^{⊗(t+1)} ⊗ 1` is `Σ_p S_p A_p`, where `S_p` exchanges the
  copies `0` and `p`, and `A_p` commutes with every unitary on the first copy.
* **`posSemidef_sq_smul_firstCopyTwirl_sub`**: `Y ≤ (t+1)² · E₀ Y` for `Y ⪰ 0` in the commutant of `U^{⊗(t+1)} ⊗ 1`,
  where `E₀` is the twirl of the first copy.

## Proof

Let `T = t + 1` and `m = card κ`. If `m < T`, the index bound `Y ≤ m² · E₀ Y` for the twirl over `U(κ)` suffices.

If `T ≤ m`, write `√Y = Σ_p S_p A_p`. This is the first fundamental theorem, together with the fact that a permutation
`σ` with `σ 0 = p` is the transposition `(0 p)` times a permutation that fixes `0`. The Cauchy–Schwarz inequality gives
`Y ≤ T Σ_p A_pᴴ A_p`. Moreover `E₀ Y = Σ_{p, p'} A_pᴴ E₀(S_pᴴ S_p') A_p'`, where `E₀(S_pᴴ S_p) = 1`, and `E₀(S_pᴴ S_p')`
is `1/m` times a unitary for `p ≠ p'`. Hence `E₀ Y ≥ (1 - (T-1)/m) Σ_p A_pᴴ A_p ≥ (1/T) Σ_p A_pᴴ A_p`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc.Weingarten

/-! ## Entries of region twirls -/

section Slices

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype κ] [DecidableEq κ] [Fintype S] [Fintype I] [DecidableEq I] in
/-- The entries of `U^{⊗k} ⊗ 1` in the coordinates `(Fin k → κ) × S`. -/
theorem regionMat_symm_symm (f : I ≃ (Fin k → κ) × S) (U : Matrix κ κ ℂ) (i i' : Fin k → κ) (s s' : S) :
    regionMat κ k f U (f.symm (i, s)) (f.symm (i', s')) = tpowι k U i i' * (if s = s' then 1 else 0) := by
  simp only [regionMat, Matrix.of_apply, Equiv.apply_symm_apply]

omit [Fintype κ] [DecidableEq κ] [Fintype S] [Fintype I] [DecidableEq I] in
/-- The adjoint of `U^{⊗k} ⊗ 1` is `(Uᴴ)^{⊗k} ⊗ 1`. -/
theorem conjTranspose_regionMat (f : I ≃ (Fin k → κ) × S) (U : Matrix κ κ ℂ) :
    (regionMat κ k f U)ᴴ = regionMat κ k f Uᴴ := by
  ext x y
  change star (tpowι k U (f y).1 (f x).1 * (if (f y).2 = (f x).2 then 1 else 0))
    = tpowι k Uᴴ (f x).1 (f y).1 * (if (f x).2 = (f y).2 then 1 else 0)
  rw [← conjTranspose_tpowι k U, Matrix.conjTranspose_apply]
  by_cases h : (f x).2 = (f y).2
  · rw [ite_eq_left h, ite_eq_left h.symm, mul_one, mul_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero, star_zero]

/-- The block of `M` between the spectator indices `s` and `s'`. -/
def regionSlice (f : I ≃ (Fin k → κ) × S) (M : Matrix I I ℂ) (s s' : S) : Matrix (Fin k → κ) (Fin k → κ) ℂ :=
  Matrix.of fun i j => M (f.symm (i, s)) (f.symm (j, s'))

omit [DecidableEq κ] [DecidableEq I] in
theorem regionSlice_regionMat_mul (f : I ≃ (Fin k → κ) × S) (U : Matrix κ κ ℂ) (M : Matrix I I ℂ) (s s' : S) :
    regionSlice f (regionMat κ k f U * M) s s' = tpowι k U * regionSlice f M s s' := by
  ext i j
  change (regionMat κ k f U * M) (f.symm (i, s)) (f.symm (j, s'))
    = ∑ i' : Fin k → κ, tpowι k U i i' * M (f.symm (i', s)) (f.symm (j, s'))
  rw [Matrix.mul_apply, ← f.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single s]
  · rw [regionMat_symm_symm, ite_eq_left rfl, mul_one]
  · intro s₁ _ hs
    rw [regionMat_symm_symm, ite_eq_right (Ne.symm hs), mul_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [DecidableEq κ] [DecidableEq I] in
theorem regionSlice_mul_regionMat (f : I ≃ (Fin k → κ) × S) (U : Matrix κ κ ℂ) (M : Matrix I I ℂ) (s s' : S) :
    regionSlice f (M * regionMat κ k f U) s s' = regionSlice f M s s' * tpowι k U := by
  ext i j
  change (M * regionMat κ k f U) (f.symm (i, s)) (f.symm (j, s'))
    = ∑ j' : Fin k → κ, M (f.symm (i, s)) (f.symm (j', s')) * tpowι k U j' j
  rw [Matrix.mul_apply, ← f.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_eq_single s']
  · rw [regionMat_symm_symm, ite_eq_left rfl, mul_one]
  · intro s₁ _ hs
    rw [regionMat_symm_symm, ite_eq_right hs, mul_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- An index of one copy as a tuple of length one. -/
def constEquiv (κ : Type*) : κ ≃ (Fin 1 → κ) where
  toFun c := fun _ => c
  invFun g := g 0
  left_inv _ := rfl
  right_inv g := funext fun i => congrArg g (Subsingleton.elim 0 i)

omit [Fintype κ] [DecidableEq κ] in
theorem const_apply_zero (g : Fin 1 → κ) : (fun _ : Fin 1 => g 0) = g :=
  funext fun i => congrArg g (Subsingleton.elim 0 i)

omit [Fintype κ] [DecidableEq κ] in
theorem tpowι_one_copy (U : Matrix κ κ ℂ) (g h : Fin 1 → κ) : tpowι 1 U g h = U (g 0) (h 0) := by
  rw [tpowι_apply, Fin.prod_univ_one]

omit [Fintype κ] [DecidableEq κ] in
theorem tpowι_one_copy_eq_reindex (U : Matrix κ κ ℂ) :
    tpowι 1 U = Matrix.reindex (constEquiv κ) (constEquiv κ) U := by
  ext g h
  exact tpowι_one_copy U g h

/-- The block of `M` between the spectator indices `s` and `s'`, for a region with one copy, as a matrix over `κ`. -/
def copySlice (f : I ≃ (Fin 1 → κ) × S) (M : Matrix I I ℂ) (s s' : S) : Matrix κ κ ℂ :=
  Matrix.of fun a b => M (f.symm (fun _ => a, s)) (f.symm (fun _ => b, s'))

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] in
theorem regionSlice_eq_reindex (f : I ≃ (Fin 1 → κ) × S) (M : Matrix I I ℂ) (s s' : S) :
    regionSlice f M s s' = Matrix.reindex (constEquiv κ) (constEquiv κ) (copySlice f M s s') := by
  ext i j
  change M (f.symm (i, s)) (f.symm (j, s')) = M (f.symm (fun _ => i 0, s)) (f.symm (fun _ => j 0, s'))
  rw [const_apply_zero i, const_apply_zero j]

/-- **The entries of the twirl of one copy**: the normalised partial trace over that copy, times the identity on it. -/
theorem regionTwirl_one_apply (f : I ≃ (Fin 1 → κ) × S) (M : Matrix I I ℂ) (i j : Fin 1 → κ) (s s' : S) :
    regionTwirl κ 1 f M (f.symm (i, s)) (f.symm (j, s'))
      = (∑ c : κ, M (f.symm (fun _ => c, s)) (f.symm (fun _ => c, s'))) / (Fintype.card κ : ℂ)
        * (if i 0 = j 0 then 1 else 0) := by
  have h : ∀ U : UGι κ, ((regionRep κ 1 f U : Matrix I I ℂ) * M * (regionRep κ 1 f U : Matrix I I ℂ)ᴴ)
      (f.symm (i, s)) (f.symm (j, s')) = (cjι U (copySlice f M s s')) (i 0) (j 0) := by
    intro U
    have h1 : regionSlice f (regionMat κ 1 f (U : Matrix κ κ ℂ) * M * (regionMat κ 1 f (U : Matrix κ κ ℂ))ᴴ) s s'
        = Matrix.reindex (constEquiv κ) (constEquiv κ)
          ((U : Matrix κ κ ℂ) * copySlice f M s s' * (U : Matrix κ κ ℂ)ᴴ) := by
      rw [conjTranspose_regionMat, regionSlice_mul_regionMat, regionSlice_regionMat_mul, regionSlice_eq_reindex,
        tpowι_one_copy_eq_reindex, tpowι_one_copy_eq_reindex, reindex_mul_equiv, reindex_mul_equiv]
    exact congrFun (congrFun h1 i) j
  have h2 : regionTwirl κ 1 f M (f.symm (i, s)) (f.symm (j, s')) = twirlι κ (copySlice f M s s') (i 0) (j 0) := by
    have h3 := congrArg (fun F : UGι κ → ℂ => ∫ U, F U ∂haarι κ) (funext h)
    exact h3
  have htr : (copySlice f M s s').trace = ∑ c : κ, M (f.symm (fun _ => c, s)) (f.symm (fun _ => c, s')) := rfl
  rw [h2, twirlι_eq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, htr]

/-- The linear span of the matrices `U ⊗ 1` has dimension at most `(card κ)²`. -/
theorem twirlDim_regionRep_one_le (f : I ≃ (Fin 1 → κ) × S) :
    twirlDim (regionRep κ 1 f) ≤ Fintype.card κ ^ 2 := by
  let L : Matrix κ κ ℂ →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := fun U => regionMat κ 1 f U
      map_add' := fun U V => by
        ext x y
        simp only [regionMat, Matrix.of_apply, tpowι_one_copy, Matrix.add_apply, add_mul]
      map_smul' := fun c U => by
        ext x y
        simp only [regionMat, Matrix.of_apply, tpowι_one_copy, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc] }
  have hsub : Submodule.span ℂ (Set.range fun U : UGι κ => (regionRep κ 1 f U : Matrix I I ℂ))
      ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨U, rfl⟩
    exact ⟨(U : Matrix κ κ ℂ), rfl⟩
  unfold twirlDim
  calc Module.finrank ℂ (Submodule.span ℂ (Set.range fun U : UGι κ => (regionRep κ 1 f U : Matrix I I ℂ)))
      ≤ Module.finrank ℂ (LinearMap.range L) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℂ (Matrix κ κ ℂ) := LinearMap.finrank_range_le L
    _ = Fintype.card κ ^ 2 := by rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]

end Slices

/-! ## Real quadratic forms -/

section Quad

variable {I : Type*} [Fintype I]

theorem re_dotProduct_smul_mulVec (v : I → ℂ) (c : ℝ) (M : Matrix I I ℂ) :
    (star v ⬝ᵥ ((c • M) *ᵥ v)).re = c * (star v ⬝ᵥ (M *ᵥ v)).re := by
  rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem re_dotProduct_add_mulVec (v : I → ℂ) (M N : Matrix I I ℂ) :
    (star v ⬝ᵥ ((M + N) *ᵥ v)).re = (star v ⬝ᵥ (M *ᵥ v)).re + (star v ⬝ᵥ (N *ᵥ v)).re := by
  rw [add_mulVec, dotProduct_add, Complex.add_re]

/-- `M ↦ re ⟨v, M v⟩` as a real linear functional. -/
def reQuad (v : I → ℂ) : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun M := (star v ⬝ᵥ (M *ᵥ v)).re
  map_add' M N := re_dotProduct_add_mulVec v M N
  map_smul' c M := re_dotProduct_smul_mulVec v c M

theorem reQuad_conjTranspose (v : I → ℂ) (M : Matrix I I ℂ) : reQuad v Mᴴ = reQuad v M := by
  have h : star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
    rw [star_dotProduct v (Mᴴ *ᵥ v), star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  change (star v ⬝ᵥ (Mᴴ *ᵥ v)).re = (star v ⬝ᵥ (M *ᵥ v)).re
  rw [h, Complex.star_def, Complex.conj_re]

theorem reQuad_conjTranspose_mul_self_nonneg (v : I → ℂ) (M : Matrix I I ℂ) : 0 ≤ reQuad v (Mᴴ * M) :=
  (Complex.nonneg_iff.1 ((posSemidef_conjTranspose_mul_self M).dotProduct_mulVec_nonneg v)).1

theorem reQuad_conjTranspose_mul_comm (v : I → ℂ) (M N : Matrix I I ℂ) :
    reQuad v (Nᴴ * M) = reQuad v (Mᴴ * N) := by
  have h := reQuad_conjTranspose v (Mᴴ * N)
  rwa [conjTranspose_mul, conjTranspose_conjTranspose] at h

/-- `2 re ⟨M v, N v⟩ ≤ ‖M v‖² + ‖N v‖²`. -/
theorem two_mul_reQuad_le (v : I → ℂ) (M N : Matrix I I ℂ) :
    2 * reQuad v (Mᴴ * N) ≤ reQuad v (Mᴴ * M) + reQuad v (Nᴴ * N) := by
  have h := reQuad_conjTranspose_mul_self_nonneg v (M - N)
  have e : (M - N)ᴴ * (M - N) = Mᴴ * M - Mᴴ * N - (Nᴴ * M - Nᴴ * N) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  rw [e, map_sub, map_sub, map_sub, reQuad_conjTranspose_mul_comm v M N] at h
  linarith only [h]

/-- `-(‖M v‖² + ‖N v‖²) ≤ 2 re ⟨M v, N v⟩`. -/
theorem neg_le_two_mul_reQuad (v : I → ℂ) (M N : Matrix I I ℂ) :
    -(reQuad v (Mᴴ * M) + reQuad v (Nᴴ * N)) ≤ 2 * reQuad v (Mᴴ * N) := by
  have h := reQuad_conjTranspose_mul_self_nonneg v (M + N)
  have e : (M + N)ᴴ * (M + N) = Mᴴ * M + Mᴴ * N + (Nᴴ * M + Nᴴ * N) := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  rw [e, map_add, map_add, map_add, reQuad_conjTranspose_mul_comm v M N] at h
  linarith only [h]

theorem zero_sub_half_mul_le {r a b x : ℝ} (hr : 0 ≤ r) (h : -(a + b) ≤ 2 * x) : 0 - r / 2 * (a + b) ≤ r * x :=
  calc 0 - r / 2 * (a + b) = 1 / 2 * (r * (-(a + b))) := by ring
    _ ≤ 1 / 2 * (r * (2 * x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hr) (by norm_num)
    _ = r * x := by ring

/-- The comparison of the two double sums in the case `T ≤ m`, with `r = 1/m`. -/
theorem sum_sum_le_sq_mul_sum_sum {T : ℕ} (hT : 1 ≤ T) {r : ℝ} (hTr : (T : ℝ) * r ≤ 1) {a : Fin T → ℝ}
    (ha : ∀ p, 0 ≤ a p) {g h : Fin T → Fin T → ℝ}
    (hg : ∀ p p', (if p = p' then (1 + r) * a p else 0) - r / 2 * (a p + a p') ≤ g p p')
    (hh : ∀ p p', h p p' ≤ 1 / 2 * (a p + a p')) :
    ∑ p, ∑ p', h p p' ≤ (T : ℝ) ^ 2 * ∑ p, ∑ p', g p p' := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hQ : 0 ≤ ∑ p, a p := Finset.sum_nonneg fun p _ => ha p
  have hs : ∀ c : ℝ, ∑ p, ∑ p', c * (a p + a p') = c * (2 * T * ∑ p, a p) := by
    intro c
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hd : ∑ p, ∑ p', (if p = p' then (1 + r) * a p else 0) = (1 + r) * ∑ p, a p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have hup : ∑ p, ∑ p', h p p' ≤ T * ∑ p, a p := by
    calc ∑ p, ∑ p', h p p' ≤ ∑ p, ∑ p', 1 / 2 * (a p + a p') :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => hh p p'
      _ = 1 / 2 * (2 * T * ∑ p, a p) := hs (1 / 2)
      _ = T * ∑ p, a p := by ring
  have hlow : (1 + r - T * r) * ∑ p, a p ≤ ∑ p, ∑ p', g p p' := by
    calc (1 + r - T * r) * ∑ p, a p = (1 + r) * ∑ p, a p - r / 2 * (2 * T * ∑ p, a p) := by ring
      _ = ∑ p, ∑ p', (if p = p' then (1 + r) * a p else 0) - ∑ p, ∑ p', r / 2 * (a p + a p') := by
          rw [hd, hs (r / 2)]
      _ = ∑ p, ∑ p', ((if p = p' then (1 + r) * a p else 0) - r / 2 * (a p + a p')) := by
          simp only [Finset.sum_sub_distrib]
      _ ≤ ∑ p, ∑ p', g p p' := Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => hg p p'
  have h1 : 0 ≤ ((T : ℝ) - 1) * T * (1 - T * r) * ∑ p, a p :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hT']) (by linarith only [hT'])) (by linarith only [hTr])) hQ
  calc ∑ p, ∑ p', h p p' ≤ T * ∑ p, a p := hup
    _ ≤ T * ∑ p, a p + ((T : ℝ) - 1) * T * (1 - T * r) * ∑ p, a p := le_add_of_nonneg_right h1
    _ = (T : ℝ) ^ 2 * ((1 + r - T * r) * ∑ p, a p) := by ring
    _ ≤ (T : ℝ) ^ 2 * ∑ p, ∑ p', g p p' := mul_le_mul_of_nonneg_left hlow (sq_nonneg _)

end Quad

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {t : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {I : Type*} [Fintype I] [DecidableEq I]

/-! ## The first copy as a region -/

/-- The decomposition of `I ≃ (Fin (t+1) → κ) × S` with the first copy as the region. The other `t` copies belong to the
spectator. -/
def firstCopyE (e : I ≃ (Fin (t + 1) → κ) × S) : I ≃ (Fin 1 → κ) × ((Fin t → κ) × S) where
  toFun i := (fun _ => (e i).1 0, (fun j => (e i).1 j.succ, (e i).2))
  invFun p := e.symm (Fin.cons (p.1 0) p.2.1, p.2.2)
  left_inv i := by
    have h : (Fin.cons ((e i).1 0) (fun j : Fin t => (e i).1 j.succ) : Fin (t + 1) → κ) = (e i).1 :=
      Fin.cons_self_tail (e i).1
    exact (congrArg (fun g : Fin (t + 1) → κ => e.symm (g, (e i).2)) h).trans (e.symm_apply_apply i)
  right_inv p := by
    have h : e (e.symm ((Fin.cons (p.1 0) p.2.1 : Fin (t + 1) → κ), p.2.2))
        = ((Fin.cons (p.1 0) p.2.1 : Fin (t + 1) → κ), p.2.2) := e.apply_symm_apply _
    have h0 : (Fin.cons (p.1 0) p.2.1 : Fin (t + 1) → κ) 0 = p.1 0 := by simp only [Fin.cons_zero]
    have hs : ∀ j : Fin t, (Fin.cons (p.1 0) p.2.1 : Fin (t + 1) → κ) j.succ = p.2.1 j := fun j => by
      simp only [Fin.cons_succ]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) ?_)
    · exact (congrArg (fun z : (Fin (t + 1) → κ) × S => z.1 0) h).trans
        (h0.trans (congrArg p.1 (Subsingleton.elim 0 i)))
    · exact (congrArg (fun z : (Fin (t + 1) → κ) × S => z.1 j.succ) h).trans (hs j)
    · exact (congrArg Prod.snd h :)

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] in
/-- Two indices agree on the spectator of the first copy if and only if they agree on the other copies and on `S`. -/
theorem firstCopyE_snd_eq_iff (e : I ≃ (Fin (t + 1) → κ) × S) (x y : I) :
    (firstCopyE e x).2 = (firstCopyE e y).2 ↔
      (∀ i : Fin (t + 1), i ≠ 0 → (e x).1 i = (e y).1 i) ∧ (e x).2 = (e y).2 := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, (congrArg Prod.snd h :)⟩
    rcases Fin.eq_zero_or_eq_succ i with h0 | ⟨j, hj⟩
    · exact absurd h0 hi
    · rw [hj]
      exact congrFun (congrArg Prod.fst h) j
  · rintro ⟨h1, h2⟩
    exact Prod.ext (funext fun j => h1 j.succ (Fin.succ_ne_zero j)) h2

omit [Fintype κ] [Fintype S] [Fintype I] [DecidableEq I] in
theorem regionMat_firstCopyE_apply (e : I ≃ (Fin (t + 1) → κ) × S) (U : Matrix κ κ ℂ) (x y : I) :
    regionMat κ 1 (firstCopyE e) U x y
      = U ((e x).1 0) ((e y).1 0) * (if (firstCopyE e x).2 = (firstCopyE e y).2 then 1 else 0) :=
  congrArg (fun z : ℂ => z * (if (firstCopyE e x).2 = (firstCopyE e y).2 then 1 else 0))
    (tpowι_one_copy U (firstCopyE e x).1 (firstCopyE e y).1)

/-! ## Permutations of the copies -/

/-- The action of a permutation of the copies on the index set. -/
def permCopies (e : I ≃ (Fin (t + 1) → κ) × S) (σ : Equiv.Perm (Fin (t + 1))) (x : I) : I :=
  e.symm ((e x).1 ∘ σ, (e x).2)

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] in
theorem permCopies_fst (e : I ≃ (Fin (t + 1) → κ) × S) (σ : Equiv.Perm (Fin (t + 1))) (x : I) :
    (e (permCopies e σ x)).1 = (e x).1 ∘ σ :=
  congrArg Prod.fst (e.apply_symm_apply ((e x).1 ∘ σ, (e x).2))

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] in
theorem permCopies_snd (e : I ≃ (Fin (t + 1) → κ) × S) (σ : Equiv.Perm (Fin (t + 1))) (x : I) :
    (e (permCopies e σ x)).2 = (e x).2 :=
  (congrArg Prod.snd (e.apply_symm_apply ((e x).1 ∘ σ, (e x).2)) :)

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] in
theorem permCopies_permCopies (e : I ≃ (Fin (t + 1) → κ) × S) (σ τ : Equiv.Perm (Fin (t + 1))) (x : I) :
    permCopies e τ (permCopies e σ x) = permCopies e (σ * τ) x := by
  change e.symm ((e (permCopies e σ x)).1 ∘ τ, (e (permCopies e σ x)).2) = e.symm (((e x).1 ∘ σ) ∘ τ, (e x).2)
  rw [permCopies_fst, permCopies_snd]

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] in
theorem permCopies_one (e : I ≃ (Fin (t + 1) → κ) × S) (x : I) : permCopies e 1 x = x :=
  e.symm_apply_apply x

/-- The permutation operator of the copies, tensored with the identity on `S`. -/
def copyPermMat (e : I ≃ (Fin (t + 1) → κ) × S) (σ : Equiv.Perm (Fin (t + 1))) : Matrix I I ℂ :=
  Matrix.of fun x y => if y = permCopies e σ x then 1 else 0

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] [Fintype I] in
theorem copyPermMat_apply (e : I ≃ (Fin (t + 1) → κ) × S) (σ : Equiv.Perm (Fin (t + 1))) (x y : I) :
    copyPermMat e σ x y = if y = permCopies e σ x then 1 else 0 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] in
theorem copyPermMat_mul_apply (e : I ≃ (Fin (t + 1) → κ) × S) (σ : Equiv.Perm (Fin (t + 1))) (M : Matrix I I ℂ)
    (x y : I) : (copyPermMat e σ * M) x y = M (permCopies e σ x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (permCopies e σ x)]
  · rw [copyPermMat_apply, ite_eq_left rfl, one_mul]
  · intro z _ hz
    rw [copyPermMat_apply, ite_eq_right hz, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] in
theorem copyPermMat_mul (e : I ≃ (Fin (t + 1) → κ) × S) (σ τ : Equiv.Perm (Fin (t + 1))) :
    copyPermMat e σ * copyPermMat e τ = copyPermMat e (σ * τ) := by
  ext x y
  rw [copyPermMat_mul_apply, copyPermMat_apply, copyPermMat_apply, permCopies_permCopies]

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] [Fintype I] in
theorem copyPermMat_one (e : I ≃ (Fin (t + 1) → κ) × S) : copyPermMat e 1 = 1 := by
  ext x y
  rw [copyPermMat_apply, permCopies_one, Matrix.one_apply]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

omit [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] [Fintype I] in
theorem conjTranspose_copyPermMat (e : I ≃ (Fin (t + 1) → κ) × S) (σ : Equiv.Perm (Fin (t + 1))) :
    (copyPermMat e σ)ᴴ = copyPermMat e σ⁻¹ := by
  ext x y
  rw [Matrix.conjTranspose_apply, copyPermMat_apply, copyPermMat_apply]
  have hiff : x = permCopies e σ y ↔ y = permCopies e σ⁻¹ x := by
    constructor
    · intro h
      rw [h, permCopies_permCopies, mul_inv_cancel, permCopies_one]
    · intro h
      rw [h, permCopies_permCopies, inv_mul_cancel, permCopies_one]
  by_cases h : x = permCopies e σ y
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h), star_one]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h), star_zero]

omit [Fintype κ] [Fintype S] [Fintype I] [DecidableEq I] in
/-- A permutation that fixes the first copy leaves the entries of `U ⊗ 1` unchanged. -/
theorem regionMat_firstCopyE_permCopies (e : I ≃ (Fin (t + 1) → κ) × S) {σ : Equiv.Perm (Fin (t + 1))}
    (hσ : σ 0 = 0) (U : Matrix κ κ ℂ) (x y : I) :
    regionMat κ 1 (firstCopyE e) U (permCopies e σ x) (permCopies e σ y) = regionMat κ 1 (firstCopyE e) U x y := by
  have h0 : ∀ z, (e (permCopies e σ z)).1 0 = (e z).1 0 := fun z => by
    rw [permCopies_fst, Function.comp_apply, hσ]
  have hr : (firstCopyE e (permCopies e σ x)).2 = (firstCopyE e (permCopies e σ y)).2
      ↔ (firstCopyE e x).2 = (firstCopyE e y).2 := by
    rw [firstCopyE_snd_eq_iff e (permCopies e σ x), firstCopyE_snd_eq_iff e x, permCopies_fst, permCopies_fst,
      permCopies_snd, permCopies_snd]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => ?_, h2⟩
      have hs : σ (σ.symm i) = i := σ.apply_symm_apply i
      have h3 := h1 (σ.symm i) fun h => hi (hs.symm.trans ((congrArg σ h).trans hσ))
      rwa [Function.comp_apply, Function.comp_apply, hs] at h3
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => h1 (σ i) fun h => hi (σ.injective (h.trans hσ.symm)), h2⟩
  rw [regionMat_firstCopyE_apply e U (permCopies e σ x), regionMat_firstCopyE_apply e U x, h0, h0]
  by_cases h : (firstCopyE e x).2 = (firstCopyE e y).2
  · rw [ite_eq_left h, ite_eq_left (hr.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt hr.1 h)]

/-- A permutation that fixes the first copy commutes with the unitaries on the first copy. -/
theorem inRepCommutant_copyPermMat (e : I ≃ (Fin (t + 1) → κ) × S) {σ : Equiv.Perm (Fin (t + 1))} (hσ : σ 0 = 0) :
    InRepCommutant (regionRep κ 1 (firstCopyE e)) (copyPermMat e σ) := fun U => by
  rw [coe_regionRep]
  ext x y
  have hy : permCopies e σ (permCopies e σ⁻¹ y) = y := by
    rw [permCopies_permCopies, inv_mul_cancel, permCopies_one]
  rw [copyPermMat_mul_apply, Matrix.mul_apply, Finset.sum_eq_single (permCopies e σ⁻¹ y)]
  · rw [copyPermMat_apply, ite_eq_left hy.symm, mul_one,
      ← regionMat_firstCopyE_permCopies e hσ (U : Matrix κ κ ℂ) x (permCopies e σ⁻¹ y), hy]
  · intro z _ hz
    have hz' : ¬ y = permCopies e σ z := fun h =>
      hz (by rw [h, permCopies_permCopies, mul_inv_cancel, permCopies_one])
    rw [copyPermMat_apply, ite_eq_right hz', mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ## Operators on the spectator -/

/-- The matrix `1 ⊗ C`, with the identity on all copies and `C` on `S`. -/
def spectatorMat (e : I ≃ (Fin (t + 1) → κ) × S) (C : Matrix S S ℂ) : Matrix I I ℂ :=
  Matrix.reindex (firstCopyE e).symm (firstCopyE e).symm
    ((1 : Matrix (Fin 1 → κ) (Fin 1 → κ) ℂ) ⊗ₖ ((1 : Matrix (Fin t → κ) (Fin t → κ) ℂ) ⊗ₖ C))

omit [Fintype κ] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] in
theorem spectatorMat_apply (e : I ≃ (Fin (t + 1) → κ) × S) (C : Matrix S S ℂ) (x y : I) :
    spectatorMat e C x y = if (e x).1 = (e y).1 then C (e x).2 (e y).2 else 0 := by
  change (1 : Matrix (Fin 1 → κ) (Fin 1 → κ) ℂ) (firstCopyE e x).1 (firstCopyE e y).1
    * ((1 : Matrix (Fin t → κ) (Fin t → κ) ℂ) (firstCopyE e x).2.1 (firstCopyE e y).2.1 * C (e x).2 (e y).2) = _
  by_cases h : (e x).1 = (e y).1
  · have h1 : (firstCopyE e x).1 = (firstCopyE e y).1 := funext fun _ => congrFun h 0
    have h2 : (firstCopyE e x).2.1 = (firstCopyE e y).2.1 := funext fun j => congrFun h j.succ
    rw [h1, h2, Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, one_mul, ite_eq_left h]
  · by_cases h1 : (e x).1 0 = (e y).1 0
    · have h2 : (firstCopyE e x).2.1 ≠ (firstCopyE e y).2.1 := fun h' => h (funext fun i => by
        rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, hi⟩
        · rw [hi]
          exact h1
        · rw [hi]
          exact congrFun h' j)
      rw [Matrix.one_apply_ne h2, zero_mul, mul_zero, ite_eq_right h]
    · have h2 : (firstCopyE e x).1 ≠ (firstCopyE e y).1 := fun h' => h1 (congrFun h' 0)
      rw [Matrix.one_apply_ne h2, zero_mul, ite_eq_right h]

theorem inRepCommutant_spectatorMat (e : I ≃ (Fin (t + 1) → κ) × S) (C : Matrix S S ℂ) :
    InRepCommutant (regionRep κ 1 (firstCopyE e)) (spectatorMat e C) := fun U => by
  rw [coe_regionRep, regionMat_eq_reindex, spectatorMat, ← reindex_mul_equiv, ← reindex_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-! ## The commutant of `U^{⊗(t+1)} ⊗ 1` over the commutant of the first copy -/

/-- **Decomposition of the commutant.** A matrix that commutes with all `U^{⊗(t+1)} ⊗ 1` is `Σ_p S_p A_p`, where `S_p`
exchanges the copies `0` and `p`, and `A_p` commutes with all unitaries on the first copy. -/
theorem exists_eq_sum_swap_mul (e : I ≃ (Fin (t + 1) → κ) × S) {X : Matrix I I ℂ}
    (hX : InRepCommutant (regionRep κ (t + 1) e) X) :
    ∃ A : Fin (t + 1) → Matrix I I ℂ, (∀ p, InRepCommutant (regionRep κ 1 (firstCopyE e)) (A p)) ∧
      X = ∑ p, copyPermMat e (Equiv.swap 0 p) * A p := by
  have hc : ∀ s s' : S, ∃ c : Equiv.Perm (Fin (t + 1)) → ℂ, ∀ i j,
      regionSlice e X s s' i j = ∑ σ, c σ * if j = i ∘ σ then 1 else 0 := fun s s' =>
    exists_apply_eq_sum_perm (regionSlice e X s s') fun U => by
      have h : regionMat κ (t + 1) e (U : Matrix κ κ ℂ) * X = X * regionMat κ (t + 1) e (U : Matrix κ κ ℂ) := hX U
      rw [← regionSlice_regionMat_mul e (U : Matrix κ κ ℂ) X s s',
        ← regionSlice_mul_regionMat e (U : Matrix κ κ ℂ) X s s', h]
  choose c hc using hc
  obtain ⟨D, hD⟩ : ∃ D : Equiv.Perm (Fin (t + 1)) → Matrix I I ℂ,
      ∀ σ, D σ = spectatorMat e (Matrix.of fun s s' => c s s' σ) :=
    ⟨fun σ => spectatorMat e (Matrix.of fun s s' => c s s' σ), fun _ => rfl⟩
  have hDcomm : ∀ σ, InRepCommutant (regionRep κ 1 (firstCopyE e)) (D σ) := fun σ => by
    rw [hD]
    exact inRepCommutant_spectatorMat e _
  have hXD : X = ∑ σ, copyPermMat e σ * D σ := by
    ext x y
    have h : X x y = ∑ σ : Equiv.Perm (Fin (t + 1)),
        c (e x).2 (e y).2 σ * if (e y).1 = (e x).1 ∘ σ then 1 else 0 := by
      have h1 : X (e.symm ((e x).1, (e x).2)) (e.symm ((e y).1, (e y).2))
          = ∑ σ : Equiv.Perm (Fin (t + 1)), c (e x).2 (e y).2 σ * if (e y).1 = (e x).1 ∘ σ then 1 else 0 :=
        hc (e x).2 (e y).2 (e x).1 (e y).1
      have hx : e.symm ((e x).1, (e x).2) = x := e.symm_apply_apply x
      have hy : e.symm ((e y).1, (e y).2) = y := e.symm_apply_apply y
      rwa [hx, hy] at h1
    rw [h, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h2 : D σ (permCopies e σ x) y = if (e x).1 ∘ σ = (e y).1 then c (e x).2 (e y).2 σ else 0 := by
      rw [hD, spectatorMat_apply, permCopies_fst, permCopies_snd, Matrix.of_apply]
    rw [copyPermMat_mul_apply, h2]
    by_cases h3 : (e x).1 ∘ σ = (e y).1
    · rw [ite_eq_left h3, ite_eq_left h3.symm, mul_one]
    · rw [ite_eq_right h3, ite_eq_right (Ne.symm h3), mul_zero]
  obtain ⟨A, hA⟩ : ∃ A : Fin (t + 1) → Matrix I I ℂ, ∀ p, A p = ∑ σ : Equiv.Perm (Fin (t + 1)),
      if σ 0 = p then copyPermMat e (Equiv.swap 0 p * σ) * D σ else 0 :=
    ⟨fun p => ∑ σ : Equiv.Perm (Fin (t + 1)),
      if σ 0 = p then copyPermMat e (Equiv.swap 0 p * σ) * D σ else 0, fun _ => rfl⟩
  refine ⟨A, fun p U => ?_, ?_⟩
  · rw [hA, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : σ 0 = p
    · have h0 : (Equiv.swap 0 p * σ) 0 = 0 := by
        rw [Equiv.Perm.mul_apply, h, Equiv.swap_apply_right]
      have h1 := inRepCommutant_copyPermMat e h0 U
      have h2 := hDcomm σ U
      rw [ite_eq_left h, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]
    · rw [ite_eq_right h, Matrix.mul_zero, Matrix.zero_mul]
  · have h1 : ∀ p : Fin (t + 1), copyPermMat e (Equiv.swap 0 p) * A p
        = ∑ σ : Equiv.Perm (Fin (t + 1)), if σ 0 = p then copyPermMat e σ * D σ else 0 := by
      intro p
      rw [hA, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : σ 0 = p
      · rw [ite_eq_left h, ite_eq_left h, ← Matrix.mul_assoc, copyPermMat_mul, ← mul_assoc, Equiv.swap_mul_self,
          one_mul]
      · rw [ite_eq_right h, ite_eq_right h, Matrix.mul_zero]
    have h2 : ∀ σ : Equiv.Perm (Fin (t + 1)),
        ∑ p : Fin (t + 1), (if σ 0 = p then copyPermMat e σ * D σ else 0) = copyPermMat e σ * D σ := by
      intro σ
      rw [Finset.sum_eq_single (σ 0)]
      · rw [ite_eq_left rfl]
      · intro p _ hp
        rw [ite_eq_right (Ne.symm hp)]
      · exact fun h => absurd (Finset.mem_univ _) h
    calc X = ∑ σ, copyPermMat e σ * D σ := hXD
      _ = ∑ σ : Equiv.Perm (Fin (t + 1)), ∑ p : Fin (t + 1), (if σ 0 = p then copyPermMat e σ * D σ else 0) :=
          Finset.sum_congr rfl fun σ _ => (h2 σ).symm
      _ = ∑ p : Fin (t + 1), ∑ σ : Equiv.Perm (Fin (t + 1)), (if σ 0 = p then copyPermMat e σ * D σ else 0) :=
          Finset.sum_comm
      _ = ∑ p, copyPermMat e (Equiv.swap 0 p) * A p := Finset.sum_congr rfl fun p _ => (h1 p).symm

/-! ## The twirl of a transposition -/

omit [Fintype κ] [Fintype S] [Fintype I] in
/-- The diagonal entries, on the first copy, of the operator that exchanges the copies `0` and `j + 1`. -/
theorem copyPermMat_swap_firstCopyE_symm (e : I ≃ (Fin (t + 1) → κ) × S) (j : Fin t) (r r' : (Fin t → κ) × S)
    (c : κ) : copyPermMat e (Equiv.swap 0 j.succ) ((firstCopyE e).symm (fun _ => c, r))
      ((firstCopyE e).symm (fun _ => c, r')) = if r = r' ∧ c = r.1 j then 1 else 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = (firstCopyE e).symm (fun _ => c, r) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (firstCopyE e).symm (fun _ => c, r') := ⟨_, rfl⟩
  have hfx : firstCopyE e x = ((fun _ => c, r) : (Fin 1 → κ) × ((Fin t → κ) × S)) :=
    (congrArg (firstCopyE e) hx).trans ((firstCopyE e).apply_symm_apply _)
  have hfy : firstCopyE e y = ((fun _ => c, r') : (Fin 1 → κ) × ((Fin t → κ) × S)) :=
    (congrArg (firstCopyE e) hy).trans ((firstCopyE e).apply_symm_apply _)
  have x0 : (e x).1 0 = c := congrArg (fun z : (Fin 1 → κ) × ((Fin t → κ) × S) => z.1 0) hfx
  have y0 : (e y).1 0 = c := congrArg (fun z : (Fin 1 → κ) × ((Fin t → κ) × S) => z.1 0) hfy
  have xs : ∀ i : Fin t, (e x).1 i.succ = r.1 i := fun i =>
    congrArg (fun z : (Fin 1 → κ) × ((Fin t → κ) × S) => z.2.1 i) hfx
  have ys : ∀ i : Fin t, (e y).1 i.succ = r'.1 i := fun i =>
    congrArg (fun z : (Fin 1 → κ) × ((Fin t → κ) × S) => z.2.1 i) hfy
  have x2 : (e x).2 = r.2 := congrArg (fun z : (Fin 1 → κ) × ((Fin t → κ) × S) => z.2.2) hfx
  have y2 : (e y).2 = r'.2 := congrArg (fun z : (Fin 1 → κ) × ((Fin t → κ) × S) => z.2.2) hfy
  have hsw : ∀ i : Fin t, i ≠ j → Equiv.swap 0 j.succ i.succ = i.succ := fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) fun h => hi (Fin.succ_injective _ h)
  have hiff : y = permCopies e (Equiv.swap 0 j.succ) x ↔ r = r' ∧ c = r.1 j := by
    constructor
    · intro h
      have h1 : ∀ i, (e y).1 i = (e x).1 (Equiv.swap 0 j.succ i) := fun i => by
        rw [h, permCopies_fst, Function.comp_apply]
      have h2 : (e y).2 = (e x).2 := by rw [h, permCopies_snd]
      have hc : c = r.1 j := by
        have h3 := h1 0
        rwa [Equiv.swap_apply_left, y0, xs] at h3
      refine ⟨Prod.ext (funext fun i => ?_) (x2.symm.trans (h2.symm.trans y2)), hc⟩
      by_cases hi : i = j
      · have h3 := h1 j.succ
        rw [Equiv.swap_apply_right, x0, ys] at h3
        rw [hi]
        exact hc.symm.trans h3.symm
      · have h3 := h1 i.succ
        rw [hsw i hi, ys, xs] at h3
        exact h3.symm
    · rintro ⟨hr, hc⟩
      refine e.injective (Prod.ext (funext fun i => ?_) ?_)
      · rw [permCopies_fst, Function.comp_apply]
        rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i', hi⟩
        · rw [hi, Equiv.swap_apply_left, y0, xs]
          exact hc
        · rw [hi]
          by_cases h' : i' = j
          · rw [h', Equiv.swap_apply_right, ys, x0, ← hr]
            exact hc.symm
          · rw [hsw i' h', ys, xs, hr]
      · rw [permCopies_snd, x2, y2, hr]
  rw [← hx, ← hy, copyPermMat_apply]
  by_cases h : r = r' ∧ c = r.1 j
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.1 h)]

/-- The twirl of the first copy maps the exchange of the copies `0` and `j + 1` to `1/m`. -/
theorem regionTwirl_copyPermMat_swap (e : I ≃ (Fin (t + 1) → κ) × S) (j : Fin t) :
    regionTwirl κ 1 (firstCopyE e) (copyPermMat e (Equiv.swap 0 j.succ))
      = ((Fintype.card κ : ℝ)⁻¹) • (1 : Matrix I I ℂ) := by
  ext x y
  obtain ⟨⟨i, r⟩, rfl⟩ := (firstCopyE e).symm.surjective x
  obtain ⟨⟨i', r'⟩, rfl⟩ := (firstCopyE e).symm.surjective y
  have hsum : ∑ c : κ, copyPermMat e (Equiv.swap 0 j.succ) ((firstCopyE e).symm (fun _ => c, r))
      ((firstCopyE e).symm (fun _ => c, r')) = ∑ c : κ, if r = r' ∧ c = r.1 j then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun c _ => copyPermMat_swap_firstCopyE_symm e j r r' c
  rw [regionTwirl_one_apply, hsum, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : r = r'
  · have hs : ∑ c : κ, (if r = r' ∧ c = r.1 j then (1 : ℂ) else 0) = 1 := by
      have hj : r = r' ∧ r.1 j = r.1 j := ⟨h, rfl⟩
      rw [Finset.sum_eq_single (r.1 j)]
      · rw [ite_eq_left hj]
      · intro c _ hc
        have hc' : ¬ (r = r' ∧ c = r.1 j) := fun h' => hc h'.2
        rw [ite_eq_right hc']
      · exact fun h' => absurd (Finset.mem_univ _) h'
    by_cases h0 : i 0 = i' 0
    · have hi : i = i' := funext fun a => by
        rw [Subsingleton.elim a 0]
        exact h0
      have he : (firstCopyE e).symm (i, r) = (firstCopyE e).symm (i', r') := by rw [hi, h]
      rw [hs, ite_eq_left h0, ite_eq_left he, mul_one, one_div, Complex.real_smul, mul_one, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    · have he : ¬ (firstCopyE e).symm (i, r) = (firstCopyE e).symm (i', r') := fun h' =>
        h0 (congrFun (congrArg Prod.fst ((firstCopyE e).symm.injective h')) 0)
      rw [ite_eq_right h0, ite_eq_right he, mul_zero, smul_zero]
  · have hs : ∑ c : κ, (if r = r' ∧ c = r.1 j then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hc' : ¬ (r = r' ∧ c = r.1 j) := fun h' => h h'.1
      rw [ite_eq_right hc']
    have he : ¬ (firstCopyE e).symm (i, r) = (firstCopyE e).symm (i', r') := fun h' =>
      h (congrArg Prod.snd ((firstCopyE e).symm.injective h'))
    rw [hs, zero_div, zero_mul, ite_eq_right he, smul_zero]

/-- For `p ≠ p'` the twirl of the first copy maps `S_pᴴ S_p'` to `1/m` times a unitary. -/
theorem exists_regionTwirl_swap_mul_swap (e : I ≃ (Fin (t + 1) → κ) × S) {p p' : Fin (t + 1)} (h : p ≠ p') :
    ∃ W : Matrix I I ℂ, Wᴴ * W = 1 ∧ regionTwirl κ 1 (firstCopyE e)
      ((copyPermMat e (Equiv.swap 0 p))ᴴ * copyPermMat e (Equiv.swap 0 p')) = ((Fintype.card κ : ℝ)⁻¹) • W := by
  have h00 : Equiv.swap (0 : Fin (t + 1)) 0 = 1 := Equiv.swap_self 0
  rw [conjTranspose_copyPermMat, Equiv.swap_inv, copyPermMat_mul]
  rcases Fin.eq_zero_or_eq_succ p with hp | ⟨j, hp⟩
  · rcases Fin.eq_zero_or_eq_succ p' with hp' | ⟨j', hp'⟩
    · exact absurd (hp.trans hp'.symm) h
    · refine ⟨1, by rw [conjTranspose_one, Matrix.one_mul], ?_⟩
      have h1 : Equiv.swap 0 p * Equiv.swap 0 p' = Equiv.swap 0 j'.succ := by rw [hp, hp', h00, one_mul]
      rw [h1, regionTwirl_copyPermMat_swap]
  · rcases Fin.eq_zero_or_eq_succ p' with hp' | ⟨j', hp'⟩
    · refine ⟨1, by rw [conjTranspose_one, Matrix.one_mul], ?_⟩
      have h1 : Equiv.swap 0 p * Equiv.swap 0 p' = Equiv.swap 0 j.succ := by rw [hp, hp', h00, mul_one]
      rw [h1, regionTwirl_copyPermMat_swap]
    · have hp0 : p ≠ 0 := by
        rw [hp]
        exact Fin.succ_ne_zero j
      have hp0' : p' ≠ 0 := by
        rw [hp']
        exact Fin.succ_ne_zero j'
      have h1 : Equiv.swap 0 p * Equiv.swap 0 p' = Equiv.swap p p' * Equiv.swap 0 p := by
        have h2 : Equiv.swap (Equiv.swap 0 p 0) (Equiv.swap 0 p p')
            = Equiv.swap 0 p * Equiv.swap 0 p' * (Equiv.swap 0 p)⁻¹ := by rw [Equiv.swap_apply_apply]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp0' h.symm] at h2
        rw [h2, inv_mul_cancel_right]
      have h3 : Equiv.swap p p' 0 = 0 := Equiv.swap_apply_of_ne_of_ne hp0.symm hp0'.symm
      refine ⟨copyPermMat e (Equiv.swap p p'), ?_, ?_⟩
      · rw [conjTranspose_copyPermMat, copyPermMat_mul, inv_mul_cancel, copyPermMat_one]
      · have h4 : regionTwirl κ 1 (firstCopyE e) (copyPermMat e (Equiv.swap p p') * copyPermMat e (Equiv.swap 0 p))
            = copyPermMat e (Equiv.swap p p')
              * regionTwirl κ 1 (firstCopyE e) (copyPermMat e (Equiv.swap 0 p)) :=
          groupTwirl_mul_left (haarι κ) (inRepCommutant_copyPermMat e h3) _
        have h5 : regionTwirl κ 1 (firstCopyE e) (copyPermMat e (Equiv.swap 0 p))
            = ((Fintype.card κ : ℝ)⁻¹) • (1 : Matrix I I ℂ) := by
          rw [hp]
          exact regionTwirl_copyPermMat_swap e j
        rw [h1, ← copyPermMat_mul, h4, h5, Matrix.mul_smul, Matrix.mul_one]

/-! ## The bound -/

/-- Factors that commute with the unitaries on the first copy can be taken out of the twirl. -/
theorem regionTwirl_conjTranspose_mul (e : I ≃ (Fin (t + 1) → κ) × S) {A₁ A₂ : Matrix I I ℂ}
    (h₁ : InRepCommutant (regionRep κ 1 (firstCopyE e)) A₁) (h₂ : InRepCommutant (regionRep κ 1 (firstCopyE e)) A₂)
    (S₁ S₂ : Matrix I I ℂ) :
    regionTwirl κ 1 (firstCopyE e) ((S₁ * A₁)ᴴ * (S₂ * A₂))
      = A₁ᴴ * regionTwirl κ 1 (firstCopyE e) (S₁ᴴ * S₂) * A₂ := by
  have h₁' : InRepCommutant (regionRep κ 1 (firstCopyE e)) A₁ᴴ := fun U => by
    have h := congrArg Matrix.conjTranspose (h₁.conjTranspose_comm U)
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h
  have h : (S₁ * A₁)ᴴ * (S₂ * A₂) = A₁ᴴ * (S₁ᴴ * S₂ * A₂) := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h]
  calc regionTwirl κ 1 (firstCopyE e) (A₁ᴴ * (S₁ᴴ * S₂ * A₂))
      = A₁ᴴ * regionTwirl κ 1 (firstCopyE e) (S₁ᴴ * S₂ * A₂) := groupTwirl_mul_left (haarι κ) h₁' _
    _ = A₁ᴴ * (regionTwirl κ 1 (firstCopyE e) (S₁ᴴ * S₂) * A₂) :=
      congrArg (fun M : Matrix I I ℂ => A₁ᴴ * M) (groupTwirl_mul_right (haarι κ) h₂ _)
    _ = A₁ᴴ * regionTwirl κ 1 (firstCopyE e) (S₁ᴴ * S₂) * A₂ := (Matrix.mul_assoc _ _ _).symm

/-- The bound when the dimension of a copy is at least the number of copies. -/
theorem posSemidef_sq_smul_firstCopyTwirl_sub_of_le (e : I ≃ (Fin (t + 1) → κ) × S) {Y : Matrix I I ℂ}
    (hY : Y.PosSemidef) (hcomm : InRepCommutant (regionRep κ (t + 1) e) Y) (hm : t + 1 ≤ Fintype.card κ) :
    ((((t + 1 : ℕ) : ℝ) ^ 2) • regionTwirl κ 1 (firstCopyE e) Y - Y).PosSemidef := by
  have hXcomm : InRepCommutant (regionRep κ (t + 1) e) (msqrt Y) := fun U =>
    (commute_msqrt (show Commute (regionRep κ (t + 1) e U : Matrix I I ℂ) Y from hcomm U)).eq
  obtain ⟨A, hA, hX⟩ := exists_eq_sum_swap_mul e hXcomm
  have hXX : (msqrt Y)ᴴ * msqrt Y = Y := by
    rw [msqrt_conjTranspose, msqrt_mul_msqrt_of_posSemidef hY]
  have hYs : Y = ∑ p, ∑ p', (copyPermMat e (Equiv.swap 0 p) * A p)ᴴ * (copyPermMat e (Equiv.swap 0 p') * A p') := by
    refine hXX.symm.trans ?_
    rw [hX, Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_sum]
  have hS : ∀ p : Fin (t + 1), (copyPermMat e (Equiv.swap 0 p))ᴴ * copyPermMat e (Equiv.swap 0 p) = 1 := fun p => by
    rw [conjTranspose_copyPermMat, copyPermMat_mul, inv_mul_cancel, copyPermMat_one]
  have hB : ∀ p, (copyPermMat e (Equiv.swap 0 p) * A p)ᴴ * (copyPermMat e (Equiv.swap 0 p) * A p)
      = (A p)ᴴ * A p := fun p => by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (copyPermMat e (Equiv.swap 0 p))ᴴ, hS p,
      Matrix.one_mul]
  have hE1 : regionTwirl κ 1 (firstCopyE e) (1 : Matrix I I ℂ) = 1 :=
    groupTwirl_of_inRepCommutant (haarι κ) fun U => by rw [Matrix.mul_one, Matrix.one_mul]
  have hr : 0 ≤ (Fintype.card κ : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hmpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 (lt_of_lt_of_le (Nat.succ_pos t) hm)
  have hTr : ((t + 1 : ℕ) : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hmpos]
    exact Nat.cast_le.2 hm
  have hEY : (regionTwirl κ 1 (firstCopyE e) Y).PosSemidef := (isCP_regionTwirl (firstCopyE e)).posSemidef_apply hY
  have hH : ((((t + 1 : ℕ) : ℝ) ^ 2) • regionTwirl κ 1 (firstCopyE e) Y - Y).IsHermitian :=
    (hEY.smul (sq_nonneg ((t + 1 : ℕ) : ℝ))).1.sub hY.1
  refine posSemidef_of_re_nonneg hH fun v => ?_
  have hg : ∀ p p' : Fin (t + 1), (if p = p' then (1 + (Fintype.card κ : ℝ)⁻¹) * reQuad v ((A p)ᴴ * A p) else 0)
      - (Fintype.card κ : ℝ)⁻¹ / 2 * (reQuad v ((A p)ᴴ * A p) + reQuad v ((A p')ᴴ * A p'))
      ≤ reQuad v (regionTwirl κ 1 (firstCopyE e)
        ((copyPermMat e (Equiv.swap 0 p) * A p)ᴴ * (copyPermMat e (Equiv.swap 0 p') * A p'))) := by
    intro p p'
    by_cases h : p = p'
    · rw [← h, regionTwirl_conjTranspose_mul e (hA p) (hA p), hS p, hE1, Matrix.mul_one, ite_eq_left rfl]
      exact le_of_eq (by ring)
    · obtain ⟨W, hW, hEW⟩ := exists_regionTwirl_swap_mul_swap e h
      have h2 : (W * A p')ᴴ * (W * A p') = (A p')ᴴ * A p' := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
      have h3 := neg_le_two_mul_reQuad v (A p) (W * A p')
      rw [h2] at h3
      rw [regionTwirl_conjTranspose_mul e (hA p) (hA p'), hEW, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        map_smul, smul_eq_mul, ite_eq_right h]
      exact zero_sub_half_mul_le hr h3
  have hh : ∀ p p' : Fin (t + 1),
      reQuad v ((copyPermMat e (Equiv.swap 0 p) * A p)ᴴ * (copyPermMat e (Equiv.swap 0 p') * A p'))
      ≤ 1 / 2 * (reQuad v ((A p)ᴴ * A p) + reQuad v ((A p')ᴴ * A p')) := by
    intro p p'
    have h := two_mul_reQuad_le v (copyPermMat e (Equiv.swap 0 p) * A p) (copyPermMat e (Equiv.swap 0 p') * A p')
    rw [hB p, hB p'] at h
    linarith only [h]
  have key := sum_sum_le_sq_mul_sum_sum (T := t + 1) (Nat.succ_pos t) hTr
    (a := fun p => reQuad v ((A p)ᴴ * A p)) (fun p => reQuad_conjTranspose_mul_self_nonneg v (A p)) hg hh
  have e1 : reQuad v Y = ∑ p, ∑ p',
      reQuad v ((copyPermMat e (Equiv.swap 0 p) * A p)ᴴ * (copyPermMat e (Equiv.swap 0 p') * A p')) :=
    (congrArg (reQuad v) hYs).trans (by simp only [map_sum])
  have e2 : reQuad v (regionTwirl κ 1 (firstCopyE e) Y) = ∑ p, ∑ p', reQuad v (regionTwirl κ 1 (firstCopyE e)
      ((copyPermMat e (Equiv.swap 0 p) * A p)ᴴ * (copyPermMat e (Equiv.swap 0 p') * A p'))) :=
    (congrArg (fun M => reQuad v (regionTwirl κ 1 (firstCopyE e) M)) hYs).trans (by simp only [map_sum])
  have h0 : 0 ≤ reQuad v ((((t + 1 : ℕ) : ℝ) ^ 2) • regionTwirl κ 1 (firstCopyE e) Y - Y) := by
    rw [map_sub, map_smul, smul_eq_mul, sub_nonneg, e1, e2]
    exact key
  exact h0

/-- **Twirling one copy costs at most the square of the number of copies.** If `Y ⪰ 0` commutes with all
`U^{⊗(t+1)} ⊗ 1`, then `Y ≤ (t+1)² · E₀ Y`, where `E₀` is the Haar twirl of the first copy. -/
theorem posSemidef_sq_smul_firstCopyTwirl_sub (e : I ≃ (Fin (t + 1) → κ) × S) {Y : Matrix I I ℂ} (hY : Y.PosSemidef)
    (hcomm : InRepCommutant (regionRep κ (t + 1) e) Y) :
    ((((t + 1 : ℕ) : ℝ) ^ 2) • regionTwirl κ 1 (firstCopyE e) Y - Y).PosSemidef := by
  rcases le_or_gt (t + 1) (Fintype.card κ) with hm | hm
  · exact posSemidef_sq_smul_firstCopyTwirl_sub_of_le e hY hcomm hm
  have hEY : (regionTwirl κ 1 (firstCopyE e) Y).PosSemidef := (isCP_regionTwirl (firstCopyE e)).posSemidef_apply hY
  have h1 : ((twirlDim (regionRep κ 1 (firstCopyE e)) : ℝ) • regionTwirl κ 1 (firstCopyE e) Y - Y).PosSemidef :=
    posSemidef_smul_groupTwirl_sub (haarι κ) (regionRep κ 1 (firstCopyE e)) hY
  have h2 : (twirlDim (regionRep κ 1 (firstCopyE e)) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (twirlDim_regionRep_one_le (firstCopyE e)).trans (Nat.pow_le_pow_left hm.le 2)
  have h3 := (hEY.smul (sub_nonneg.2 h2)).add h1
  have h4 : (((t + 1 : ℕ) : ℝ) ^ 2 - (twirlDim (regionRep κ 1 (firstCopyE e)) : ℝ))
      • regionTwirl κ 1 (firstCopyE e) Y
      + ((twirlDim (regionRep κ 1 (firstCopyE e)) : ℝ) • regionTwirl κ 1 (firstCopyE e) Y - Y)
      = (((t + 1 : ℕ) : ℝ) ^ 2) • regionTwirl κ 1 (firstCopyE e) Y - Y := by
    rw [sub_smul, sub_add_sub_cancel]
  rwa [h4] at h3

end Rqc.Weingarten

end
