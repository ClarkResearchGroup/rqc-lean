import RqcLean.Matrix.Projections.CommutingFamilies
import RqcLean.Matrix.Projections.Eigenspaces

/-!
# Products of commuting self-adjoint maps on matrices

A lower bound for the quadratic form of a product of commuting self-adjoint maps in terms of the means of the factors.
It is Jensen's inequality for the exponential function in a joint eigenbasis.

## Main results

* `exists_joint_eigenvector_list`: commuting self-adjoint maps have a joint eigenvector in every nonzero subspace that
  they all preserve;
* `hsRe_nonneg_of_joint_eigenvector`: a self-adjoint map that commutes with a commuting family is nonnegative if its
  quadratic form is nonnegative on the joint eigenvectors of the family;
* **`exp_mul_le_hsRe_listComp`**: let `0 ≤ R i ≤ c i` be commuting self-adjoint maps with
  `exp (-(a i + w i (c i - L))) ≤ L + ε i` for `0 ≤ L ≤ c i`. If the mean of `∑ i, (a i + w i (c i - R i))` at `X` is at
  most `h`, then `⟨X, ∏ i, (R i + ε i) X⟩ ≥ exp (-h) ‖X‖²`.
-/

open Matrix

noncomputable section

namespace Rqc

variable {ι κ : Type*} [Fintype ι]

/-! ## Joint eigenvectors -/

/-- Commuting self-adjoint maps on matrices have a joint eigenvector in every nonzero subspace that they preserve. -/
theorem exists_joint_eigenvector_list {A : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}
    (hs : ∀ i ∈ l, ∀ X Y, ((A i X)ᴴ * Y).trace = (Xᴴ * A i Y).trace)
    (hc : ∀ i ∈ l, ∀ j ∈ l, ∀ X, A i (A j X) = A j (A i X)) {W : Submodule ℂ (Matrix ι ι ℂ)}
    (hW : ∀ i ∈ l, ∀ X ∈ W, A i X ∈ W) (hne : ∃ X ∈ W, X ≠ 0) :
    ∃ X ∈ W, X ≠ 0 ∧ ∀ i ∈ l, ∃ L : ℝ, A i X = (L : ℂ) • X := by
  induction l generalizing W with
  | nil =>
    obtain ⟨X, hX, hX0⟩ := hne
    exact ⟨X, hX, hX0, fun i hi => absurd hi List.not_mem_nil⟩
  | cons i l ih =>
    obtain ⟨X, hX, hX0⟩ := hne
    obtain ⟨L, Y, hY, hY0, -, hL⟩ := exists_joint_eigenvector (A := LinearMap.id) (B := A i) (fun _ => rfl)
      (hs i List.mem_cons_self) (hW i List.mem_cons_self) (x := 1) hX hX0
      (by rw [LinearMap.id_apply, one_smul])
    let W' : Submodule ℂ (Matrix ι ι ℂ) := W ⊓ LinearMap.ker (A i - (L : ℂ) • LinearMap.id)
    have hmem : ∀ Z, Z ∈ W' ↔ Z ∈ W ∧ A i Z = (L : ℂ) • Z := fun Z => by
      rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
    obtain ⟨Z, hZ, hZ0, hZl⟩ := ih (W := W') (fun j hj => hs j (List.mem_cons_of_mem i hj))
      (fun j hj k hk => hc j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk))
      (fun j hj Z hZ => by
        obtain ⟨h1, h2⟩ := (hmem Z).1 hZ
        refine (hmem _).2 ⟨hW j (List.mem_cons_of_mem i hj) Z h1, ?_⟩
        rw [hc i List.mem_cons_self j (List.mem_cons_of_mem i hj), h2, map_smul])
      ⟨Y, (hmem Y).2 ⟨hY, hL⟩, hY0⟩
    refine ⟨Z, ((hmem Z).1 hZ).1, hZ0, fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨L, ((hmem Z).1 hZ).2⟩
    · exact hZl j hj

/-- A self-adjoint map that commutes with a commuting family of self-adjoint maps is nonnegative, if its quadratic form
is nonnegative on the joint eigenvectors of the family. -/
theorem hsRe_nonneg_of_joint_eigenvector {A : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}
    (hs : ∀ i ∈ l, ∀ X Y, ((A i X)ᴴ * Y).trace = (Xᴴ * A i Y).trace)
    (hc : ∀ i ∈ l, ∀ j ∈ l, ∀ X, A i (A j X) = A j (A i X)) {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hT : ∀ X Y, ((T X)ᴴ * Y).trace = (Xᴴ * T Y).trace) (hTA : ∀ i ∈ l, ∀ X, T (A i X) = A i (T X))
    (h : ∀ X, X ≠ 0 → (∀ i ∈ l, ∃ L : ℝ, A i X = (L : ℂ) • X) → 0 ≤ hsRe X (T X)) (X : Matrix ι ι ℂ) :
    0 ≤ hsRe X (T X) := by
  have h1 := hsRe_le_of_eigenvalue_le (T := -T) (fun X Y => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.trace_neg, Matrix.trace_neg, hT]) (c := 0) (fun x Y hY hx => ?_) X
  · rw [LinearMap.neg_apply, zero_mul, hsRe, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] at h1
    exact neg_nonpos.1 h1
  · let W : Submodule ℂ (Matrix ι ι ℂ) := LinearMap.ker (-T - (x : ℂ) • LinearMap.id)
    have hmem : ∀ Z, Z ∈ W ↔ T Z = ((-x : ℝ) : ℂ) • Z := fun Z => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, Complex.ofReal_neg, neg_smul, neg_eq_iff_eq_neg]
    have hYW : Y ∈ W := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hx, sub_self]
    obtain ⟨Z, hZ, hZ0, hZl⟩ := exists_joint_eigenvector_list hs hc (W := W)
      (fun i hi Z hZ => (hmem _).2 (by rw [hTA i hi, (hmem Z).1 hZ, map_smul])) ⟨Y, hYW, hY⟩
    have h2 := h Z hZ0 hZl
    rw [(hmem Z).1 hZ, hsRe_smul_right] at h2
    have h3 := hsRe_self_pos hZ0
    by_contra hcon
    have h4 := mul_neg_of_neg_of_pos (neg_lt_zero.2 (not_le.1 hcon)) h3
    exact absurd h2 (not_le.2 h4)

/-! ## The product -/

/-- The composition of commuting self-adjoint maps is self-adjoint. -/
theorem trace_listComp_symm {B : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}
    (hs : ∀ i ∈ l, ∀ X Y, ((B i X)ᴴ * Y).trace = (Xᴴ * B i Y).trace)
    (hc : ∀ i ∈ l, ∀ j ∈ l, ∀ X, B i (B j X) = B j (B i X)) (X Y : Matrix ι ι ℂ) :
    ((listComp B l X)ᴴ * Y).trace = (Xᴴ * listComp B l Y).trace := by
  induction l generalizing X Y with
  | nil => rfl
  | cons i l ih =>
    rw [listComp_cons, listComp_cons, hs i List.mem_cons_self,
      ih (fun j hj => hs j (List.mem_cons_of_mem i hj))
        fun j hj k hk => hc j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk),
      comm_listComp fun j hj => hc i List.mem_cons_self j (List.mem_cons_of_mem i hj)]

variable {R : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}

omit [Fintype ι] in
/-- The product of the maps `R i + ε i` on a joint eigenvector. -/
theorem listComp_add_smul_of_eigenvector {L ε : κ → ℝ} {X : Matrix ι ι ℂ} (h : ∀ i ∈ l, R i X = (L i : ℂ) • X) :
    listComp (fun i => R i + (ε i : ℂ) • LinearMap.id) l X = (((l.map fun i => L i + ε i).prod : ℝ) : ℂ) • X := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, Complex.ofReal_one, one_smul]
    rfl
  | cons i l ih =>
    rw [listComp_cons, ih fun j hj => h j (List.mem_cons_of_mem i hj), map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, h i List.mem_cons_self, ← add_smul, smul_smul, List.map_cons,
      List.prod_cons, Complex.ofReal_mul, Complex.ofReal_add, mul_comm]

/-- The sum of the maps `b i - w i R i` over a list, with its elementary properties. -/
theorem exists_list_sum_map (hs : ∀ i ∈ l, ∀ X Y, ((R i X)ᴴ * Y).trace = (Xᴴ * R i Y).trace) (b w : κ → ℝ) :
    ∃ S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, (∀ X Y, ((S X)ᴴ * Y).trace = (Xᴴ * S Y).trace) ∧
      (∀ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, (∀ i ∈ l, ∀ X, Ψ (R i X) = R i (Ψ X)) → ∀ X, Ψ (S X) = S (Ψ X)) ∧
      ∀ X, hsRe X (S X) = (l.map fun i => b i * hsRe X X - w i * hsRe X (R i X)).sum := by
  induction l with
  | nil =>
    refine ⟨0, fun X Y => ?_, fun Ψ _ X => ?_, fun X => ?_⟩
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero]
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · rw [LinearMap.zero_apply, hsRe, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, List.map_nil,
        List.sum_nil]
  | cons i l ih =>
    obtain ⟨S, hS1, hS2, hS3⟩ := ih fun j hj => hs j (List.mem_cons_of_mem i hj)
    refine ⟨((b i : ℂ) • LinearMap.id - (w i : ℂ) • R i) + S, fun X Y => ?_, fun Ψ hΨ X => ?_, fun X => ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hS1, hs i List.mem_cons_self]
    · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
        map_sub, map_smul, hΨ i List.mem_cons_self, hS2 Ψ fun j hj => hΨ j (List.mem_cons_of_mem i hj)]
    · rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hsRe_add_right, hsRe_sub_right, hsRe_smul_right, hsRe_smul_right, hS3, List.map_cons, List.sum_cons]

/-- **Jensen's inequality for a product of commuting maps.** Let `R i`, `i ∈ l`, be commuting self-adjoint maps with
`0 ≤ R i ≤ c i`, and let `exp (-(a i + w i (c i - L))) ≤ L + ε i` for all `0 ≤ L ≤ c i`. If the mean of
`∑ i, (a i + w i (c i - R i))` in `X` is at most `h`, then `⟨X, ∏ i, (R i + ε i) X⟩ ≥ exp (-h) ‖X‖²`. -/
theorem exp_mul_le_hsRe_listComp (hs : ∀ i ∈ l, ∀ X Y, ((R i X)ᴴ * Y).trace = (Xᴴ * R i Y).trace)
    (hc : ∀ i ∈ l, ∀ j ∈ l, ∀ X, R i (R j X) = R j (R i X)) {a w c ε : κ → ℝ}
    (h0 : ∀ i ∈ l, ∀ X, 0 ≤ hsRe X (R i X)) (h1 : ∀ i ∈ l, ∀ X, hsRe X (R i X) ≤ c i * hsRe X X)
    (hexp : ∀ i ∈ l, ∀ L : ℝ, 0 ≤ L → L ≤ c i → Real.exp (-(a i + w i * (c i - L))) ≤ L + ε i) {h : ℝ}
    {X : Matrix ι ι ℂ}
    (hX : (l.map fun i => (a i + w i * c i) * hsRe X X - w i * hsRe X (R i X)).sum ≤ h * hsRe X X) :
    Real.exp (-h) * hsRe X X ≤ hsRe X (listComp (fun i => R i + (ε i : ℂ) • LinearMap.id) l X) := by
  obtain ⟨B, hB⟩ : ∃ B : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, B = fun i => R i + (ε i : ℂ) • LinearMap.id :=
    ⟨_, rfl⟩
  have hBa : ∀ i X, B i X = R i X + (ε i : ℂ) • X := fun i X => by rw [hB]; rfl
  have hBs : ∀ i ∈ l, ∀ X Y, ((B i X)ᴴ * Y).trace = (Xᴴ * B i Y).trace := fun i hi X Y => by
    simp only [hBa, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, hs i hi]
  have hRB : ∀ i ∈ l, ∀ j ∈ l, ∀ X, R i (B j X) = B j (R i X) := fun i hi j hj X => by
    rw [hBa, hBa, map_add, map_smul, hc i hi j hj]
  have hBc : ∀ i ∈ l, ∀ j ∈ l, ∀ X, B i (B j X) = B j (B i X) := fun i hi j hj X => by
    rw [hBa i, hRB i hi j hj, hBa i, map_add, map_smul]
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_list_sum_map hs (fun i => a i + w i * c i) w
  -- the map that is nonnegative
  let T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    listComp B l - ((Real.exp (-h) : ℝ) : ℂ) • (((1 + h : ℝ) : ℂ) • LinearMap.id - S)
  have hTa : ∀ X, T X = listComp B l X - ((Real.exp (-h) : ℝ) : ℂ) • (((1 + h : ℝ) : ℂ) • X - S X) := fun _ => rfl
  have hTf : ∀ X, hsRe X (T X) =
      hsRe X (listComp B l X) - Real.exp (-h) * ((1 + h) * hsRe X X - hsRe X (S X)) := fun X => by
    rw [hTa, hsRe_sub_right, hsRe_smul_right, hsRe_sub_right, hsRe_smul_right]
  have hT : 0 ≤ hsRe X (T X) := by
    refine hsRe_nonneg_of_joint_eigenvector hs hc (T := T) (fun X Y => ?_) (fun i hi X => ?_) (fun Y hY hYl => ?_) X
    · simp only [hTa, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hS1,
        trace_listComp_symm hBs hBc]
    · have h2 : R i (listComp B l X) = listComp B l (R i X) := comm_listComp (fun j hj => hRB i hi j hj) X
      have h3 : R i (S X) = S (R i X) := hS2 (R i) (fun j hj => hc i hi j hj) X
      rw [hTa, hTa, map_sub, map_smul, map_sub, map_smul, h2, h3]
    · -- on a joint eigenvector everything is a number
      have hY0 := hsRe_self_pos hY
      obtain ⟨L, hL⟩ : ∃ L : κ → ℝ, ∀ i, L i = hsRe Y (R i Y) / hsRe Y Y := ⟨_, fun _ => rfl⟩
      have hLY : ∀ i, hsRe Y (R i Y) = L i * hsRe Y Y := fun i => by rw [hL, div_mul_cancel₀ _ hY0.ne']
      have hLe : ∀ i ∈ l, R i Y = (L i : ℂ) • Y := fun i hi => by
        obtain ⟨x, hx⟩ := hYl i hi
        have h2 := hLY i
        rw [hx, hsRe_smul_right] at h2
        rw [hx, mul_right_cancel₀ hY0.ne' h2]
      have hL0 : ∀ i ∈ l, 0 ≤ L i := fun i hi => by
        have h2 := h0 i hi Y
        rw [hLY] at h2
        exact nonneg_of_mul_nonneg_left h2 hY0
      have hL1 : ∀ i ∈ l, L i ≤ c i := fun i hi => by
        have h2 := h1 i hi Y
        rw [hLY] at h2
        exact le_of_mul_le_mul_right h2 hY0
      have hSY : hsRe Y (S Y) = (l.map fun i => a i + w i * (c i - L i)).sum * hsRe Y Y := by
        rw [hS3, ← List.sum_map_mul_right]
        refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
        rw [hLY]
        ring
      have hprod : Real.exp (-(l.map fun i => a i + w i * (c i - L i)).sum) ≤
          (l.map fun i => L i + ε i).prod := by
        have key : ∀ l' : List κ, (∀ i ∈ l', i ∈ l) →
            Real.exp (-(l'.map fun i => a i + w i * (c i - L i)).sum) ≤ (l'.map fun i => L i + ε i).prod := by
          intro l' hl'
          induction l' with
          | nil => rw [List.map_nil, List.map_nil, List.sum_nil, List.prod_nil, neg_zero, Real.exp_zero]
          | cons i l' ih =>
            have hi := hl' i List.mem_cons_self
            have h2 := hexp i hi (L i) (hL0 i hi) (hL1 i hi)
            rw [List.map_cons, List.map_cons, List.sum_cons, List.prod_cons, neg_add, Real.exp_add]
            exact mul_le_mul h2 (ih fun j hj => hl' j (List.mem_cons_of_mem i hj)) (Real.exp_pos _).le
              ((Real.exp_pos _).le.trans h2)
        exact key l fun _ hi => hi
      rw [hTf, hSY, hB, listComp_add_smul_of_eigenvector hLe, hsRe_smul_right]
      obtain ⟨s, hsdef⟩ : ∃ s, s = (l.map fun i => a i + w i * (c i - L i)).sum := ⟨_, rfl⟩
      obtain ⟨p, hpdef⟩ : ∃ p, p = (l.map fun i => L i + ε i).prod := ⟨_, rfl⟩
      rw [← hsdef, ← hpdef] at hprod
      rw [← hsdef, ← hpdef]
      have h2 : Real.exp (-h) * (1 + h - s) ≤ p := by
        refine le_trans ?_ hprod
        have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (h - s)) (Real.exp_pos (-h)).le
        rw [← Real.exp_add] at h3
        have h4 : -h + (h - s) = -s := by ring
        rw [h4] at h3
        linarith only [h3]
      have h3 := mul_le_mul_of_nonneg_right h2 hY0.le
      linarith only [h3]
  rw [hTf, hS3] at hT
  have h2 := mul_le_mul_of_nonneg_left hX (Real.exp_pos (-h)).le
  rw [← hB]
  linarith only [hT, h2]

end Rqc

end
