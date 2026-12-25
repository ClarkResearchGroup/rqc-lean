import PathGap.Qubit.OpSystem
import PathGap.Qubit.Planes
import PathGap.Qubit.TraceBound

/-!
# The bound for the Clifford layers

The projections onto the operators on `t` copies of `n` qubits that are fixed by the two Clifford layers satisfy
`‖P₁ P₀ - Π‖ ≤ (4 / 5) cos (π / n)`. This is Section 5 of Z. Dong and X. Fan, arXiv:2609.40164.

For two neighbouring edges on the sites `i, i + 1, i + 2`, the bound `2 / 5` is
`PathGap.Planes.norm_siteProj_comp_sub_le` for the group `threeGroup s`, which acts on the whole space of operators
on `n` qubits. The bound for the layers follows with the path matrix of `RqcLean/Matrix/Projections/EvenOddChain.lean`.

## Main results

* `threeGroup s`: the pairs `(U, σ)` of a unitary `U` and a symplectic permutation `σ` of the labels of three
  sites, such that conjugation by `U` maps the Pauli strings on the sites `s 0, s 1, s 2` to each other up to sign,
  according to `σ`, and fixes the Pauli strings on the other sites;
* `exists_eq_smul_hPauli`: if conjugation by `U` multiplies every Pauli string by a scalar, then `U` is a multiple
  of a Pauli string;
* `locallyFixed_iff_mem_cliffFixOn`: the vectors locally fixed at one of the three sites are those fixed by the quarter
  rotations about the labels on this site and on the two others;
* `norm_edge_comp_sub_le`: `‖P_{i+1} P_i - G‖ ≤ 2 / 5` for the projections of two neighbouring edges;
* **`opSystem_cliffordBound`**: `‖P₁ P₀ - Π‖ ≤ (4 / 5) cos (π / n)`;
* **`labelGap`**: the same bound for the averages `layerAvg 0`, `layerAvg 1` on functions of labels.
-/

open Matrix Rqc Rqc.PauliLabel
open PathGap.Planes (symplPerm app tv siteLabels localLabels LocallyFixed)

noncomputable section

namespace PathGap.Qubit

variable {n t : ℕ}

/-! ## Labels on three sites -/

/-- The label on `n` sites with the entries of `x` on the sites `s 0, s 1, s 2`, and `0` on the others. -/
def embLabel (s : Fin 3 ↪ Fin n) (x : PauliLabel 3) : PauliLabel n := Function.extend s x 0

section Emb

variable (s : Fin 3 ↪ Fin n)

@[simp] theorem embLabel_apply (x : PauliLabel 3) (j : Fin 3) : embLabel s x (s j) = x j :=
  s.injective.extend_apply _ _ _

theorem embLabel_of_notMem (x : PauliLabel 3) {k : Fin n} (hk : ∀ j, s j ≠ k) : embLabel s x k = 0 :=
  Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hk j hj

theorem embLabel_ext {p q : PauliLabel n} (h : ∀ j, p (s j) = q (s j)) (h' : ∀ k, (∀ j, s j ≠ k) → p k = q k) :
    p = q := by
  funext k
  by_cases hk : ∃ j, s j = k
  · obtain ⟨j, rfl⟩ := hk
    exact h j
  · exact h' k (not_exists.1 hk)

theorem embLabel_add (x y : PauliLabel 3) : embLabel s (x + y) = embLabel s x + embLabel s y :=
  embLabel_ext s (fun j => by simp) fun k hk => by simp [embLabel_of_notMem s _ hk]

theorem embLabel_smul (c : ZMod 2) (x : PauliLabel 3) : embLabel s (c • x) = c • embLabel s x :=
  embLabel_ext s (fun j => by simp) fun k hk => by simp [embLabel_of_notMem s _ hk]

theorem sympl_embLabel (x y : PauliLabel 3) : sympl (embLabel s x) (embLabel s y) = sympl x y := by
  unfold sympl
  refine (Fintype.sum_of_injective s s.injective _ _ (fun k hk => ?_) fun j => ?_).symm
  · rw [embLabel_of_notMem s x fun j hj => hk ⟨j, hj⟩]
    simp
  · simp

theorem transvection_embLabel (w x : PauliLabel 3) :
    transvection (embLabel s w) (embLabel s x) = embLabel s (app (tv w) x) := by
  rw [Planes.app_tv, embLabel_add, embLabel_smul, ← sympl_embLabel s x w]
  rfl

theorem sympl_embLabel_of_off {y : PauliLabel n} (hy : ∀ j, y (s j) = 0) (x : PauliLabel 3) :
    sympl y (embLabel s x) = 0 := by
  refine sympl_eq_zero_of_disjoint fun k => ?_
  by_cases hk : ∃ j, s j = k
  · obtain ⟨j, rfl⟩ := hk
    exact Or.inl (hy j)
  · exact Or.inr (embLabel_of_notMem s x (not_exists.1 hk))

/-- A label is the sum of a label on the three sites and a label on the other sites. -/
theorem exists_embLabel_add (p : PauliLabel n) : ∃ x y, (∀ j, y (s j) = 0) ∧ p = embLabel s x + y :=
  ⟨fun j => p (s j), p - embLabel s fun j => p (s j), fun j => by simp, by abel⟩

end Emb

/-- The labels supported on the three sites are the images of the labels on three sites. -/
theorem mem_image_embLabel (s : Fin 3 ↪ Fin n) (S : Set (Fin 3)) (r : PauliLabel n) :
    r ∈ embLabel s '' (siteLabels S : Set (PauliLabel 3)) ↔ ∀ k, (∀ j ∈ S, s j ≠ k) → r k = 0 := by
  constructor
  · rintro ⟨w, hw, rfl⟩ k hk
    by_cases h : ∃ j, s j = k
    · obtain ⟨j, rfl⟩ := h
      rw [embLabel_apply]
      exact hw j fun hj => hk j hj rfl
    · exact embLabel_of_notMem s w (not_exists.1 h)
  · intro h
    refine ⟨fun j => r (s j), fun j hj => h _ fun j' hj' e => hj (s.injective e ▸ hj'), ?_⟩
    exact embLabel_ext s (fun j => by simp) fun k hk => by rw [embLabel_of_notMem s _ hk, h k fun j _ => hk j]

/-! ## Unitaries that preserve the Pauli strings up to sign -/

theorem hPauli_add (p q : PauliLabel n) : hPauli (p + q) = pauliPhase q p • (hPauli p * hPauli q) := by
  rw [hPauli_mul, smul_smul, pauliPhase_mul_swap, one_smul]

theorem sgn_mul_self (x : ZMod 2) : (sgn x : ℂ) * (sgn x : ℂ) = 1 := by
  rcases zmod_two_cases x with h | h <;> simp [h]

theorem hPauli_conj (q z : PauliLabel n) :
    hPauli z * hPauli q * hPauli z = (sgn (sympl q z) : ℂ) • hPauli q := by
  rw [Matrix.mul_assoc, hPauli_mul_comm q z, Matrix.mul_smul, ← Matrix.mul_assoc, hPauli_mul_self, Matrix.one_mul]

/-- If `U P_z = ε P_z U` and `U` has a component along `P_q`, then `ε` is the sign of `P_q` and `P_z`. -/
theorem sign_eq_of_trace_ne_zero {U : Matrix (Reg n 2) (Reg n 2) ℂ} {q z : PauliLabel n} {ε : ℂ}
    (h : U * hPauli z = ε • (hPauli z * U)) (hq : (hPauli q * U).trace ≠ 0) : ε = (sgn (sympl q z) : ℂ) := by
  have h1 : (hPauli q * U).trace = ε * (sgn (sympl q z) : ℂ) * (hPauli q * U).trace := by
    calc (hPauli q * U).trace = (hPauli q * (U * hPauli z) * hPauli z).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hPauli_mul_self, Matrix.mul_one]
      _ = ε * (hPauli z * hPauli q * hPauli z * U).trace := by
          rw [h, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPauli_conj, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_assoc]
  have h2 : ε * (sgn (sympl q z) : ℂ) = 1 := mul_right_cancel₀ hq (by rw [← h1, one_mul])
  calc ε = ε * ((sgn (sympl q z) : ℂ) * (sgn (sympl q z) : ℂ)) := by rw [sgn_mul_self, mul_one]
    _ = _ := by rw [← mul_assoc, h2, one_mul]

/-- If `U ≠ 0` commutes with every Pauli string up to a scalar factor, then `U` is a multiple of a Pauli string `P_q`.
If `U` commutes with `P_z`, then so does `P_q`. -/
theorem exists_eq_smul_hPauli {U : Matrix (Reg n 2) (Reg n 2) ℂ} (hU : U ≠ 0)
    (h : ∀ z, ∃ ε : ℂ, U * hPauli z = ε • (hPauli z * U)) :
    ∃ (q : PauliLabel n) (c : ℂ), U = c • hPauli q ∧ ∀ z, U * hPauli z = hPauli z * U → sympl q z = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : PauliLabel n, (hPauli q * U).trace ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hU (by rw [eq_hPauli_expansion U]; simp [hc])
  refine ⟨q, ((2 : ℂ) ^ n)⁻¹ * (hPauli q * U).trace, ?_, fun z hz => ?_⟩
  · conv_lhs => rw [eq_hPauli_expansion U]
    rw [Finset.sum_eq_single q, smul_smul]
    · intro p _ hp
      rw [smul_eq_zero]
      refine Or.inl (by_contra fun hp' => hp ?_)
      by_contra hne
      obtain ⟨v, hv⟩ := exists_sympl_eq_one fun h0 => hne ((add_eq_zero_iff_eq p q).1 h0)
      obtain ⟨ε, hε⟩ := h v
      have e := (sign_eq_of_trace_ne_zero hε hp').symm.trans (sign_eq_of_trace_ne_zero hε hq)
      rw [sympl_add_left] at hv
      rcases zmod_two_cases (sympl p v) with h1 | h1 <;> rcases zmod_two_cases (sympl q v) with h2 | h2 <;>
        rw [h1, h2] at e hv
      · exact absurd hv (by decide)
      · norm_num at e
      · norm_num at e
      · exact absurd hv (by decide)
    · exact fun h => absurd (Finset.mem_univ q) h
  · have e := sign_eq_of_trace_ne_zero (ε := 1) (by rw [one_smul, hz]) hq
    rcases zmod_two_cases (sympl q z) with h1 | h1
    · exact h1
    · rw [h1] at e
      norm_num at e

/-! ## Conjugation on `t` copies -/

/-- The map `X ↦ U^{⊗t} X (U^{⊗t})ᴴ` on vectorised operators. -/
def conjE (t : ℕ) (U : Matrix (Reg n 2) (Reg n 2) ℂ) : OpVec n t →ₗ[ℂ] OpVec n t :=
  hsOp (LinearMap.mulRight ℂ (tpowι t U)ᴴ ∘ₗ LinearMap.mulLeft ℂ (tpowι t U))

theorem conjE_vecE (U : Matrix (Reg n 2) (Reg n 2) ℂ) (X : Op n 2 t) :
    conjE t U (vecE X) = vecE (tpowι t U * X * (tpowι t U)ᴴ) := hsOp_vecE _ X

theorem conjE_quarter (r : PauliLabel n) (x : OpVec n t) : conjE t (quarter r) x = (opSystem n t).C r x := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [conjE_vecE, opSystem_C_vecE, quarterConj_apply]

theorem conjE_one (x : OpVec n t) : conjE t (1 : Matrix (Reg n 2) (Reg n 2) ℂ) x = x := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [conjE_vecE, tpowι_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem conjE_mul (U W : Matrix (Reg n 2) (Reg n 2) ℂ) (x : OpVec n t) :
    conjE t (U * W) x = conjE t U (conjE t W x) := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  simp only [conjE_vecE, tpowι_mul, conjTranspose_mul, Matrix.mul_assoc]

theorem norm_conjE {U : Matrix (Reg n 2) (Reg n 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Reg n 2) ℂ) (x : OpVec n t) :
    ‖conjE t U x‖ = ‖x‖ := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  have h := conjTranspose_mul_self_of_mem_unitaryGroup (tpowι_mem_unitaryGroup t ⟨U, hU⟩)
  simp only at h
  rw [conjE_vecE, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecE, norm_sq_vecE, hsRe, hsRe]
  congr 1
  calc ((tpowι t U * X * (tpowι t U)ᴴ)ᴴ * (tpowι t U * X * (tpowι t U)ᴴ)).trace
      = (tpowι t U * (Xᴴ * ((tpowι t U)ᴴ * tpowι t U) * X) * (tpowι t U)ᴴ).trace := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (Xᴴ * X).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one]

/-- Two unitaries that differ by a scalar factor act in the same way. -/
theorem conjE_eq_of_smul {U W : Matrix (Reg n 2) (Reg n 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Reg n 2) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Reg n 2) ℂ) {c : ℂ} (h : U = c • W) (x : OpVec n t) :
    conjE t U x = conjE t W x := by
  have hc : c * star c = 1 := by
    have h1 := conjTranspose_mul_self_of_mem_unitaryGroup hU
    rw [h, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      conjTranspose_mul_self_of_mem_unitaryGroup hW] at h1
    have h2 := congrFun (congrFun h1 0) 0
    rwa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_comm] at h2
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [conjE_vecE, conjE_vecE, h, tpowι_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, star_pow, ← mul_pow, hc, one_pow, one_smul]

theorem quarter_mul_self (r : PauliLabel n) : quarter r * quarter r = Complex.I • hPauli r := by
  rw [quarter, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_two_inv_mul_self, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hPauli_mul_self,
    smul_smul, Complex.I_mul_I]
  module

/-- Conjugation by a Pauli string is the square of the conjugation by the quarter rotation. -/
theorem conjE_hPauli (r : PauliLabel n) (x : OpVec n t) :
    conjE t (hPauli r) x = (opSystem n t).C r ((opSystem n t).C r x) := by
  rw [← conjE_quarter, ← conjE_quarter, ← conjE_mul]
  exact (conjE_eq_of_smul (mul_mem (quarter_mem_unitaryGroup r) (quarter_mem_unitaryGroup r))
    (hPauli_mem_unitaryGroup r) (quarter_mul_self r) x).symm

/-- The quarter rotations about commuting labels commute. -/
theorem opSystem_C_comm {p q : PauliLabel n} (h : sympl p q = 0) (x : OpVec n t) :
    (opSystem n t).C p ((opSystem n t).C q x) = (opSystem n t).C q ((opSystem n t).C p x) := by
  have e : quarter p * quarter q = quarter q * quarter p := by
    simp only [quarter, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hPauli_comm h]
    module
  rw [← conjE_quarter, ← conjE_quarter, ← conjE_mul, e, conjE_mul, conjE_quarter, conjE_quarter]

/-! ## The group for three sites -/

/-- The pairs `(U, σ)` such that conjugation by `U` permutes the Pauli strings on the sites `s 0, s 1, s 2` up to sign
as `σ` permutes their labels, and fixes the Pauli strings on the other sites. -/
def threeGroup (s : Fin 3 ↪ Fin n) : Subgroup (Matrix.unitaryGroup (Reg n 2) ℂ × symplPerm 3) where
  carrier := {g | (∀ x, ∃ ε : ℂ, ε * ε = 1 ∧ (g.1 : Matrix (Reg n 2) (Reg n 2) ℂ) * hPauli (embLabel s x) =
      ε • (hPauli (embLabel s (app g.2 x)) * (g.1 : Matrix (Reg n 2) (Reg n 2) ℂ))) ∧
    ∀ y : PauliLabel n, (∀ j, y (s j) = 0) → (g.1 : Matrix (Reg n 2) (Reg n 2) ℂ) * hPauli y =
      hPauli y * (g.1 : Matrix (Reg n 2) (Reg n 2) ℂ)}
  one_mem' := ⟨fun x => ⟨1, one_mul 1, by simp [Planes.app_one]⟩, fun y _ => by simp⟩
  mul_mem' := by
    rintro ⟨U, σ⟩ ⟨W, τ⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · obtain ⟨ε, hε, e⟩ := h3 x
      obtain ⟨δ, hδ, e'⟩ := h1 (app τ x)
      refine ⟨ε * δ, by linear_combination δ * δ * hε + hδ, ?_⟩
      simp only at e e'
      simp only [Prod.mk_mul_mk, Submonoid.coe_mul, Planes.app_mul]
      rw [Matrix.mul_assoc, e, Matrix.mul_smul, ← Matrix.mul_assoc, e', Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    · have e := h2 y hy
      have e' := h4 y hy
      simp only at e e'
      simp only [Prod.mk_mul_mk, Submonoid.coe_mul]
      rw [Matrix.mul_assoc, e', ← Matrix.mul_assoc, e, Matrix.mul_assoc]
  inv_mem' := by
    rintro ⟨U, σ⟩ ⟨h1, h2⟩
    have hU : (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * (U : Matrix (Reg n 2) (Reg n 2) ℂ) = 1 :=
      conjTranspose_mul_self_of_mem_unitaryGroup U.2
    have hU' : (U : Matrix (Reg n 2) (Reg n 2) ℂ) * (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ = 1 := mul_eq_one_comm.1 hU
    have key : ∀ {A B : Matrix (Reg n 2) (Reg n 2) ℂ} {ε : ℂ}, ε * ε = 1 →
        (U : Matrix (Reg n 2) (Reg n 2) ℂ) * A = ε • (B * (U : Matrix (Reg n 2) (Reg n 2) ℂ)) →
        (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * B = ε • (A * (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ) := by
      intro A B ε hε h
      have h' : A * (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ = ε • ((U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * B) := by
        calc A * (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ
            = (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * A) *
              (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
          _ = _ := by
            rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hU', Matrix.mul_one]
      rw [h', smul_smul, hε, one_smul]
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · obtain ⟨ε, hε, e⟩ := h1 (app σ⁻¹ x)
      refine ⟨ε, hε, ?_⟩
      simp only [Planes.app_app_inv] at e
      exact key hε e
    · have e := key (A := hPauli y) (B := hPauli y) (ε := 1) (one_mul 1) (by rw [one_smul]; exact h2 y hy)
      rw [one_smul] at e
      exact e

/-- The quarter rotation about a label on the three sites belongs to the group. -/
theorem quarter_mem_threeGroup (s : Fin 3 ↪ Fin n) (w : PauliLabel 3) :
    ((⟨quarter (embLabel s w), quarter_mem_unitaryGroup _⟩, tv w) :
      Matrix.unitaryGroup (Reg n 2) ℂ × symplPerm 3) ∈ threeGroup s := by
  have hU := conjTranspose_mul_self_of_mem_unitaryGroup (quarter_mem_unitaryGroup (embLabel s w))
  have key : ∀ {A B : Matrix (Reg n 2) (Reg n 2) ℂ},
      quarter (embLabel s w) * A * (quarter (embLabel s w))ᴴ = B →
      quarter (embLabel s w) * A = B * quarter (embLabel s w) := by
    rintro A B rfl
    rw [Matrix.mul_assoc _ _ (quarter _), hU, Matrix.mul_one]
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · rcases quarter_conj_hPauli (embLabel s w) (embLabel s x) with h | h
    · refine ⟨1, one_mul 1, ?_⟩
      rw [one_smul, ← transvection_embLabel]
      exact key h
    · refine ⟨-1, by norm_num, ?_⟩
      rw [neg_one_smul, ← transvection_embLabel, ← Matrix.neg_mul]
      exact key h
  · exact key (quarter_conj_of_comm (sympl_embLabel_of_off s hy w))

/-- The projection of the group to the permutations of labels. -/
def labelHom (s : Fin 3 ↪ Fin n) : threeGroup s →* symplPerm 3 :=
  (MonoidHom.snd _ _).comp (threeGroup s).subtype

/-- The action of the group on vectorised operators. -/
def threeAct (t : ℕ) (s : Fin 3 ↪ Fin n) (g : threeGroup s) : OpVec n t →ₗ[ℂ] OpVec n t :=
  conjE t (g.1.1 : Matrix (Reg n 2) (Reg n 2) ℂ)

theorem threeAct_mul (s : Fin 3 ↪ Fin n) (g h : threeGroup s) (x : OpVec n t) :
    threeAct t s (g * h) x = threeAct t s g (threeAct t s h x) := conjE_mul _ _ x

/-- An element that acts trivially on labels is a multiple of a Pauli string on the three sites. -/
theorem exists_eq_smul_of_labelHom_eq_one (s : Fin 3 ↪ Fin n) {g : threeGroup s} (hg : labelHom s g = 1) :
    ∃ (w : PauliLabel 3) (c : ℂ), (g.1.1 : Matrix (Reg n 2) (Reg n 2) ℂ) = c • hPauli (embLabel s w) := by
  obtain ⟨⟨⟨U, hU⟩, σ⟩, h1, h2⟩ := g
  obtain rfl : σ = 1 := hg
  simp only [Planes.app_one] at h1 h2 ⊢
  have hU0 : U ≠ 0 := by
    rintro rfl
    have h := conjTranspose_mul_self_of_mem_unitaryGroup hU
    rw [Matrix.mul_zero] at h
    exact zero_ne_one h
  obtain ⟨q, c, hq, hz⟩ := exists_eq_smul_hPauli hU0 fun z => by
    obtain ⟨x, y, hy, rfl⟩ := exists_embLabel_add s z
    obtain ⟨ε, -, e⟩ := h1 x
    refine ⟨ε, ?_⟩
    rw [hPauli_add, Matrix.mul_smul, ← Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.mul_assoc, h2 y hy,
      ← Matrix.mul_assoc, Matrix.smul_mul, smul_comm]
  refine ⟨fun j => q (s j), c, ?_⟩
  have e : embLabel s (fun j => q (s j)) = q := by
    refine embLabel_ext s (fun j => by simp) fun k hk => ?_
    rw [embLabel_of_notMem s _ hk]
    by_contra hne
    obtain ⟨b, hb⟩ := exists_site_pairing (q k) (Ne.symm hne)
    have h0 := hz (Pi.single k b) (h2 _ fun j => Pi.single_eq_of_ne (M := fun _ => ZMod 2 × ZMod 2) (hk j) b)
    rw [sympl_single_right, hb] at h0
    exact absurd h0 (by decide)
  rw [e, hq]

/-- The vectors locally fixed at the site `i` are those fixed by the quarter rotations about the labels on the site
`s i` and about the labels on the two others. -/
theorem locallyFixed_iff_mem_cliffFixOn (s : Fin 3 ↪ Fin n) (i : Fin 3) (x : OpVec n t) :
    LocallyFixed (labelHom s) (fun g => threeAct t s g) i x ↔
      x ∈ (opSystem n t).cliffFixOn (embLabel s '' localLabels i) := by
  constructor
  · rintro ⟨-, h⟩ _ ⟨w, hw, rfl⟩
    rw [← conjE_quarter]
    exact h w hw ⟨_, quarter_mem_threeGroup s w⟩ rfl
  · intro h
    have h1 : ∀ g, labelHom s g = 1 → threeAct t s g x = x := by
      intro g hg
      obtain ⟨w, c, hc⟩ := exists_eq_smul_of_labelHom_eq_one s hg
      obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, a ∈ localLabels i ∧ b ∈ localLabels i ∧ w = a + b := by
        refine ⟨Pi.single i (w i), w - Pi.single i (w i), Or.inl fun l hl => ?_, Or.inr fun l hl => ?_, by abel⟩
        · exact Pi.single_eq_of_ne (by simpa using hl) _
        · obtain rfl : l = i := by simpa using hl
          simp
      rw [embLabel_add, hPauli_add, smul_smul] at hc
      rw [threeAct, conjE_eq_of_smul g.1.1.2 (mul_mem (hPauli_mem_unitaryGroup _) (hPauli_mem_unitaryGroup _)) hc,
        conjE_mul, conjE_hPauli, conjE_hPauli, h _ ⟨b, hb, rfl⟩, h _ ⟨b, hb, rfl⟩, h _ ⟨a, ha, rfl⟩, h _ ⟨a, ha, rfl⟩]
    refine ⟨h1, fun w hw g hg => ?_⟩
    let k : threeGroup s := ⟨_, quarter_mem_threeGroup s w⟩
    have hk : labelHom s k = tv w := rfl
    have h2 := h1 (k⁻¹ * g) (by rw [map_mul, map_inv, hg, hk, inv_mul_cancel])
    have h3 : threeAct t s k x = x := (conjE_quarter _ x).trans (h _ ⟨w, hw, rfl⟩)
    calc threeAct t s g x = threeAct t s (k * (k⁻¹ * g)) x := by rw [mul_inv_cancel_left]
      _ = x := by rw [threeAct_mul, h2, h3]

/-! ## Two neighbouring edges -/

/-- The projections onto the vectors fixed by two commuting families of quarter rotations commute. -/
theorem fixProj_cliffFixOn_comm {A B : Set (PauliLabel n)} (h : ∀ p ∈ A, ∀ q ∈ B, sympl p q = 0) (x : OpVec n t) :
    fixProj ((opSystem n t).cliffFixOn A) (fixProj ((opSystem n t).cliffFixOn B) x) =
      fixProj ((opSystem n t).cliffFixOn B) (fixProj ((opSystem n t).cliffFixOn A) x) := by
  refine starProjection_map_comm (K := (opSystem n t).cliffFixOn A)
    (fixProj_isSymmetricProjection ((opSystem n t).cliffFixOn B)).isSymmetric (fun y hy r hr => ?_) x
  rw [← fixProj_map_isometry ((opSystem n t).inner_C r) (K := (opSystem n t).cliffFixOn B) fun z => ?_, hy r hr]
  have hinj : Function.Injective ((opSystem n t).C r) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h := (opSystem n t).inner_C r z z
    rw [hz, inner_zero_left] at h
    exact inner_self_eq_zero.1 h.symm
  refine forall₂_congr fun q hq => ?_
  rw [← opSystem_C_comm (h r hr q hq), hinj.eq_iff]

/-- For commuting families the projection onto the vectors fixed by both is the composition. -/
theorem fixProj_cliffFixOn_union {A B : Set (PauliLabel n)} (h : ∀ p ∈ A, ∀ q ∈ B, sympl p q = 0) (x : OpVec n t) :
    fixProj ((opSystem n t).cliffFixOn (A ∪ B)) x =
      fixProj ((opSystem n t).cliffFixOn A) (fixProj ((opSystem n t).cliffFixOn B) x) := by
  refine fixProj_eq_of_mem_of_orthogonal (fun r hr => ?_) fun w hw => ?_
  · rcases hr with hr | hr
    · exact fixProj_mem ((opSystem n t).cliffFixOn A) _ r hr
    · rw [fixProj_cliffFixOn_comm h]
      exact fixProj_mem ((opSystem n t).cliffFixOn B) _ r hr
  · rw [inner_sub_right, inner_fixProj_right (K := (opSystem n t).cliffFixOn A) fun r hr => hw r (Or.inl hr),
      inner_fixProj_right (K := (opSystem n t).cliffFixOn B) fun r hr => hw r (Or.inr hr), sub_self]

/-- The projection onto the vectors fixed by the quarter rotations of the edge `i`. -/
def edgeProj (t : ℕ) (i : Fin (n - 1)) : OpVec n t →ₗ[ℂ] OpVec n t :=
  fixProj ((opSystem n t).cliffFixOn {r | OnEdge i r})

/-- The projections of two disjoint edges commute. -/
theorem edgeProj_comm {i j : Fin (n - 1)} (hij : i.1 + 1 < j.1) (x : OpVec n t) :
    edgeProj t i (edgeProj t j x) = edgeProj t j (edgeProj t i x) := by
  refine fixProj_cliffFixOn_comm (fun p hp q hq => sympl_eq_zero_of_disjoint fun k => ?_) x
  by_cases hk : k.1 ≤ i.1 + 1
  · exact Or.inr (hq k (fun h => by simp [h, siteL] at hk; omega) fun h => by simp [h, siteR] at hk; omega)
  · exact Or.inl (hp k (fun h => by simp [h, siteL] at hk) fun h => by simp [h, siteR] at hk)

/-- **Two neighbouring edges.** `‖P_{i+1} P_i - G‖ ≤ 2 / 5` for a projection `G` onto vectors fixed by both edges. -/
theorem norm_edge_comp_sub_le (t : ℕ) {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    ∃ G : OpVec n t →ₗ[ℂ] OpVec n t, G.IsSymmetricProjection ∧ (∀ x, edgeProj t i (G x) = G x) ∧
      (∀ x, edgeProj t j (G x) = G x) ∧ ∀ x, ‖edgeProj t j (edgeProj t i x) - G x‖ ≤ 2 / 5 * ‖x‖ := by
  let s : Fin 3 ↪ Fin n := ⟨fun k => ⟨i.1 + k.1, by have := j.2; have := k.2; omega⟩, fun k l h => by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)⟩
  have hs0 : s 0 = siteL i := rfl
  have hs1 : s 1 = siteR i := rfl
  have hs1' : s 1 = siteL j := Fin.ext hij
  have hs2 : s 2 = siteR j := Fin.ext (by change i.1 + 2 = j.1 + 1; omega)
  -- the labels attached to the outer sites
  have hA : embLabel s '' localLabels 2 = {r | OnEdge i r} ∪ {r | OnSite (siteR j) r} := by
    have e : localLabels 2 = ((siteLabels {2}ᶜ : AddSubgroup (PauliLabel 3)) : Set (PauliLabel 3)) ∪
        ((siteLabels {2} : AddSubgroup (PauliLabel 3)) : Set (PauliLabel 3)) := Set.ext fun w => or_comm
    rw [e, Set.image_union]
    refine congrArg₂ _ (Set.ext fun r => ?_) (Set.ext fun r => ?_)
    · rw [mem_image_embLabel]
      refine forall_congr' fun k => ?_
      simp [Fin.forall_fin_succ, ← hs0, ← hs1, eq_comm (a := k)]
    · rw [mem_image_embLabel]
      refine forall_congr' fun k => ?_
      simp [← hs2, eq_comm (a := k)]
  have hB : embLabel s '' localLabels 0 = {r | OnEdge j r} ∪ {r | OnSite (siteL i) r} := by
    have e : localLabels 0 = ((siteLabels {0}ᶜ : AddSubgroup (PauliLabel 3)) : Set (PauliLabel 3)) ∪
        ((siteLabels {0} : AddSubgroup (PauliLabel 3)) : Set (PauliLabel 3)) := Set.ext fun w => or_comm
    rw [e, Set.image_union]
    refine congrArg₂ _ (Set.ext fun r => ?_) (Set.ext fun r => ?_)
    · rw [mem_image_embLabel]
      refine forall_congr' fun k => ?_
      simp [Fin.forall_fin_succ, ← hs1', ← hs2, eq_comm (a := k)]
    · rw [mem_image_embLabel]
      refine forall_congr' fun k => ?_
      simp [← hs0, eq_comm (a := k)]
  let K : Submodule ℂ (OpVec n t) :=
    { carrier := {x | ∀ g, threeAct t s g x = x}
      add_mem' := fun {x y} hx hy g => by rw [map_add, hx g, hy g]
      zero_mem' := fun g => map_zero _
      smul_mem' := fun c x hx g => by rw [map_smul, hx g] }
  have hK : ∀ w, ∀ x ∈ K, (opSystem n t).C (embLabel s w) x = x := fun w x hx => by
    rw [← conjE_quarter]
    exact hx ⟨_, quarter_mem_threeGroup s w⟩
  have hKA : ∀ x, fixProj K x ∈ (opSystem n t).cliffFixOn (embLabel s '' localLabels 2) := by
    rintro x _ ⟨w, -, rfl⟩
    exact hK w _ (fixProj_mem K x)
  have hKB : ∀ x, fixProj K x ∈ (opSystem n t).cliffFixOn (embLabel s '' localLabels 0) := by
    rintro x _ ⟨w, -, rfl⟩
    exact hK w _ (fixProj_mem K x)
  rw [hA] at hKA
  rw [hB] at hKB
  refine ⟨fixProj K, fixProj_isSymmetricProjection K, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact fixProj_eq_self_iff.2 fun r hr => hKA x r (Or.inl hr)
  · exact fixProj_eq_self_iff.2 fun r hr => hKB x r (Or.inl hr)
  · have key := Planes.norm_siteProj_comp_sub_le (labelHom s) (threeAct t s) conjE_one (threeAct_mul s)
      (fun g v => norm_conjE g.1.1.2 v) (fun w => ⟨⟨_, quarter_mem_threeGroup s w⟩, rfl⟩)
      (show (2 : Fin 3) ≠ 0 by decide)
      (fixProj_isSymmetricProjection ((opSystem n t).cliffFixOn (embLabel s '' localLabels 2)))
      (fixProj_isSymmetricProjection ((opSystem n t).cliffFixOn (embLabel s '' localLabels 0)))
      (fixProj_isSymmetricProjection K)
      (fun x => fixProj_eq_self_iff.trans (locallyFixed_iff_mem_cliffFixOn s 2 x).symm)
      (fun x => fixProj_eq_self_iff.trans (locallyFixed_iff_mem_cliffFixOn s 0 x).symm)
      (fun x => fixProj_eq_self_iff) x
    have hne : siteR j ≠ siteL i ∧ siteR j ≠ siteR i ∧ siteL i ≠ siteL j ∧ siteL i ≠ siteR j := by
      simp only [siteL, siteR, ne_eq, Fin.mk.injEq]
      omega
    have hcA : ∀ p ∈ {r : PauliLabel n | OnEdge i r}, ∀ q ∈ {r : PauliLabel n | OnSite (siteR j) r}, sympl p q = 0 :=
      fun p hp q hq => sympl_eq_zero_of_disjoint fun k => by
        by_cases hk : k = siteR j
        · exact Or.inl (hp k (hk ▸ hne.1) (hk ▸ hne.2.1))
        · exact Or.inr (hq k hk)
    have hcB : ∀ p ∈ {r : PauliLabel n | OnEdge j r}, ∀ q ∈ {r : PauliLabel n | OnSite (siteL i) r}, sympl p q = 0 :=
      fun p hp q hq => sympl_eq_zero_of_disjoint fun k => by
        by_cases hk : k = siteL i
        · exact Or.inl (hp k (hk ▸ hne.2.2.1) (hk ▸ hne.2.2.2))
        · exact Or.inr (hq k hk)
    have hL : {r : PauliLabel n | OnSite (siteL i) r} ⊆ {r | OnEdge i r} := fun r hr k hk _ => hr k hk
    have hR : {r : PauliLabel n | OnSite (siteR j) r} ⊆ {r | OnEdge j r} := fun r hr k _ hk => hr k hk
    -- the projections of the single sites are absorbed by the edges
    have e : fixProj ((opSystem n t).cliffFixOn (embLabel s '' localLabels 0))
        (fixProj ((opSystem n t).cliffFixOn (embLabel s '' localLabels 2)) x) = edgeProj t j (edgeProj t i x) := by
      rw [hA, hB, fixProj_cliffFixOn_union hcB, fixProj_cliffFixOn_union hcA]
      have habs : ∀ y, fixProj ((opSystem n t).cliffFixOn {r | OnSite (siteL i) r})
          (fixProj ((opSystem n t).cliffFixOn {r | OnEdge i r}) y) =
            fixProj ((opSystem n t).cliffFixOn {r | OnEdge i r}) y := fun y =>
        fixProj_eq_self_iff.2 ((opSystem n t).cliffFixOn_anti hL (fixProj_mem _ y))
      rw [habs, fixProj_cliffFixOn_comm hcA]
      exact fixProj_comp_of_le ((opSystem n t).cliffFixOn_anti hR) _
    rwa [e] at key

/-! ## The bound for the layers -/

/-- **The Clifford layers.** `‖P₁ P₀ - Π‖ ≤ (4 / 5) cos (π / n)` for the projections `P₀`, `P₁` onto the operators on
`t` copies of `n` qubits fixed by the two Clifford layers, and the projection `Π` onto those fixed by both. -/
theorem opSystem_cliffordBound (hn : 2 ≤ n) (t : ℕ) :
    (opSystem n t).CliffordBound (4 / 5 * Real.cos (Real.pi / n)) := by
  have hN : 1 ≤ n - 1 := by omega
  have hη : (0 : ℝ) ≤ 2 / 5 := by norm_num
  have hP : ∀ i : Fin (n - 1), (edgeProj t i).IsSymmetricProjection := fun i => fixProj_isSymmetricProjection _
  have hcomm : ∀ i j : Fin (n - 1), i.1 + 1 < j.1 → ∀ x, edgeProj t i (edgeProj t j x) =
      edgeProj t j (edgeProj t i x) := fun i j h => edgeProj_comm h
  have hpar : ∀ i j : Fin (n - 1), i.1 % 2 = j.1 % 2 → ∀ x, edgeProj t i (edgeProj t j x) =
      edgeProj t j (edgeProj t i x) := by
    intro i j hij x
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact hcomm i j (by omega) x
    · rw [Fin.ext h]
    · exact (hcomm j i (by omega) x).symm
  have hfix : ∀ ℓ x, fixProj ((opSystem n t).cliffFix ℓ) x = x ↔
      ∀ i : {i : Fin (n - 1) // i.1 % 2 = ℓ}, edgeProj t i.1 x = x := by
    intro ℓ x
    simp only [edgeProj, fixProj_eq_self_iff]
    exact ⟨fun h i r hr => h r ⟨i.1, i.2, hr⟩, fun h r ⟨i, hi, hr⟩ => h ⟨i, hi⟩ r hr⟩
  have h := norm_layer_sub_le (P := fun i : {i : Fin (n - 1) // i.1 % 2 = 0} => edgeProj t i.1)
    (R := fun j : {j : Fin (n - 1) // j.1 % 2 = 1} => edgeProj t j.1) (A := fixProj ((opSystem n t).cliffFix 0))
    (B := fixProj ((opSystem n t).cliffFix 1)) (F := fixProj (opSystem n t).cliffAll)
    (c := fun i j => pathWeight (2 / 5) i.1.1 j.1.1) (fun i => hP i.1) (fun j => hP j.1)
    (fun i k => hpar i.1 k.1 (i.2.trans k.2.symm)) (fun j k => hpar j.1 k.1 (j.2.trans k.2.symm))
    (fixProj_isSymmetricProjection _) (fixProj_isSymmetricProjection _) (fixProj_isSymmetricProjection _)
    (hfix 0) (hfix 1) (fun x => by simp only [fixProj_eq_self_iff]; exact Submodule.mem_inf)
    (fun i j => by unfold pathWeight; split_ifs <;> norm_num)
    (fun i j a b ha hb hort => inner_le_pathWeight hP hcomm hη (fun i j hij => norm_edge_comp_sub_le t hij)
      i.2 j.2 ha hb hort)
    (two_mul_cos_path_nonneg hN hη) (sum_pathWeight_sq_le (2 / 5))
  have e : 2 * (2 / 5) * Real.cos (Real.pi / (((n - 1 : ℕ) : ℝ) + 1)) = 4 / 5 * Real.cos (Real.pi / n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    norm_num
  rw [e] at h
  exact symProj_norm_swap_sub_le (fixProj_isSymmetricProjection _) (fixProj_isSymmetricProjection _)
    (fixProj_isSymmetricProjection _) h

/-! ## Functions of labels -/

/-- A Pauli string with a nonzero label has trace zero. -/
theorem trace_hPauli_of_ne {p : PauliLabel n} (hp : p ≠ 0) : (hPauli p).trace = 0 := by
  obtain ⟨v, hv⟩ := exists_sympl_eq_one hp
  have h : (hPauli v * hPauli p * hPauli v).trace = (hPauli p).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPauli_mul_self, Matrix.one_mul]
  rw [hPauli_conj, hv, sgn_one, trace_smul, smul_eq_mul] at h
  push_cast at h
  linear_combination (-1 / 2 : ℂ) * h

/-- The vectorised operator `P ⊗ P` for the Pauli string `P` with label `p`. -/
def pairVec (p : PauliLabel n) : OpVec n 2 := vecE (tpowι 2 (hPauli p))

theorem trace_tpowι_two (M : Matrix (Reg n 2) (Reg n 2) ℂ) : (tpowι 2 M).trace = M.trace ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, tpowι_apply]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : Fin 2 => Finset.univ) fun _ x => M x x]
  simp

theorem inner_pairVec (p q : PauliLabel n) :
    inner ℂ (pairVec p) (pairVec q) = if p = q then ((2 : ℂ) ^ n) ^ 2 else 0 := by
  rw [pairVec, pairVec, inner_vecE, conjTranspose_tpowι, ← tpowι_mul, trace_tpowι_two, conjTranspose_hPauli]
  split_ifs with h
  · rw [h, hPauli_mul_self, Matrix.trace_one]
    simp
  · rw [hPauli_mul, trace_smul, trace_hPauli_of_ne fun h0 => h ((add_eq_zero_iff_eq p q).1 h0)]
    simp

theorem opSystem_C_pairVec (r p : PauliLabel n) :
    (opSystem n 2).C r (pairVec p) = pairVec (transvectionPerm r p) := by
  rw [pairVec, opSystem_C_vecE, quarterConj_apply, conjTranspose_tpowι, ← tpowι_mul, ← tpowι_mul, pairVec,
    transvectionPerm_apply]
  rcases quarter_conj_hPauli r p with h | h <;> rw [h]
  rw [← neg_one_smul ℂ, tpowι_smul]
  norm_num

/-- The squared norm of a combination of the operators `P ⊗ P`. -/
theorem norm_sq_sum_pairVec (f : PauliLabel n → ℝ) :
    ‖∑ p, (f p : ℂ) • pairVec p‖ ^ 2 = ((2 : ℝ) ^ n) ^ 2 * ∑ p, f p ^ 2 := by
  have h : inner ℂ (∑ p, (f p : ℂ) • pairVec p) (∑ p, (f p : ℂ) • pairVec p) =
      ((((2 : ℝ) ^ n) ^ 2 * ∑ p, f p ^ 2 : ℝ) : ℂ) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_pairVec, Complex.conj_ofReal, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h2 : (inner ℂ (∑ p, (f p : ℂ) • pairVec p) (∑ p, (f p : ℂ) • pairVec p)).re =
      ‖∑ p, (f p : ℂ) • pairVec p‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h2, h, Complex.ofReal_re]

/-- **The Clifford bound on functions of labels**, from the case of two copies. -/
theorem labelGap (hn : 2 ≤ n) : LabelGap n (4 / 5 * Real.cos (Real.pi / n)) := by
  intro f h0 hsum hf
  have hlayer : ∀ ℓ, fixProj ((opSystem n 2).cliffFix ℓ) (∑ p, (f p : ℂ) • pairVec p) =
      ∑ p, (layerAvg ℓ f p : ℂ) • pairVec p := by
    intro ℓ
    refine (opSystem n 2).fixProj_sum_smul {r | OnLayer ℓ r} transvectionPerm (fun r _ p => opSystem_C_pairVec r p)
      (fun r hr p => ?_) fun ψ hψ => ?_
    · exact layerAvg_eq_self_iff.1 (layerAvg_idem ℓ f) r hr p
    · have h := layerAvg_dot ℓ f ψ
      rw [layerAvg_eq_self_iff.2 hψ] at h
      exact h.symm
  have hall : fixProj (opSystem n 2).cliffAll (∑ p, (f p : ℂ) • pairVec p) = 0 := by
    have e : (opSystem n 2).cliffAll = (opSystem n 2).cliffFixOn {r | IsLocal r} :=
      Submodule.ext fun x => (opSystem n 2).mem_cliffAll_iff
    rw [e, (opSystem n 2).fixProj_sum_smul {r | IsLocal r} transvectionPerm (fun r _ p => opSystem_C_pairVec r p)
      (g := fun _ => 0) (fun _ _ _ => rfl) fun ψ hψ => ?_]
    · simp
    · obtain ⟨v, hv⟩ : ∃ v : PauliLabel n, v ≠ 0 :=
        ⟨Pi.single ⟨0, by omega⟩ (1, 0), fun h => by simpa using congrFun h ⟨0, by omega⟩⟩
      have hc : ∀ p, f p * ψ p = f p * ψ v := fun p => by
        rcases eq_or_ne p 0 with rfl | hp
        · rw [h0, zero_mul, zero_mul]
        · rw [invariant_diag_eq hn (f := fun p _ : Nonzero n => ψ p.1) (fun u hu p _ => by
            simp only [coe_transvectionNonzero]
            exact hψ u hu p.1) ⟨p, hp⟩ ⟨v, hv⟩]
      simp only [hc, zero_mul, Finset.sum_const_zero]
      rw [← Finset.sum_mul, hsum, zero_mul]
  have h := opSystem_cliffordBound hn 2 (∑ p, (f p : ℂ) • pairVec p)
  rw [hall, hlayer, hf, hlayer, sub_zero] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, norm_sq_sum_pairVec, norm_sq_sum_pairVec] at h2
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 by positivity)
  linarith only [h2]

end PathGap.Qubit

end
