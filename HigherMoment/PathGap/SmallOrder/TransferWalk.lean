import PathGap.SmallOrder.Defs

/-!
# The transfer map as the square of a walk on pairs of permutations

For class functions `w`, `g` on a finite group `S` that are invariant under inversion, the map
`X ↦ ((Y G) ⊙ G) W`, `Y = W ((G X) ⊙ G)`, with `G = g (π⁻¹ σ)` and `W = w (π⁻¹ σ)`, becomes in the coordinates
`X (b⁻¹ p) b⁻¹` the square of

`walk w g X (r, a) = ∑ p, walkKernel w g r⁻¹ p * X (p, r⁻¹ a)`, `walkKernel w g q p = ∑ s, w (q⁻¹ s) g s g (s⁻¹ p)`.

* `trace_transfer_eq_walk`: the trace of `transfer q W ^ k` is the trace of `walk w g ^ (2 k)`;
* `walk_pow_diag_conj`: the diagonal entries of the powers of the walk at `(p, b)` depend only on the conjugacy class
  of `p`;
* `trace_walk_pow`: the trace of a power of the walk is `|S|` times the sum of its diagonal entries at `(p, 1)`.
-/

open Matrix Equiv

namespace PathGap

section Walk

variable {S : Type*} [Group S] [Fintype S]

/-- The matrix of one half step. -/
def walkKernel (w g : S → ℚ) (q p : S) : ℚ := ∑ s, w (q⁻¹ * s) * g s * g (s⁻¹ * p)

/-- The walk on functions of pairs of group elements. -/
def walk (w g : S → ℚ) : (S × S → ℚ) →ₗ[ℚ] (S × S → ℚ) where
  toFun X x := ∑ p, walkKernel w g x.1⁻¹ p * X (p, x.1⁻¹ * x.2)
  map_add' X Y := by ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply, mul_left_comm]

theorem walk_apply (w g : S → ℚ) (X : S × S → ℚ) (r a : S) :
    walk w g X (r, a) = ∑ p, walkKernel w g r⁻¹ p * X (p, r⁻¹ * a) := rfl

/-- The coordinates `X (b⁻¹ p) b⁻¹` of a matrix `X`. -/
def pairCoords (S : Type*) [Group S] : Matrix S S ℚ ≃ₗ[ℚ] (S × S → ℚ) where
  toFun X x := X (x.2⁻¹ * x.1) x.2⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun X := Matrix.of fun α β => X (β⁻¹ * α, β⁻¹)
  left_inv X := by ext α β; simp
  right_inv X := by ext ⟨p, b⟩; simp

omit [Fintype S] in
theorem pairCoords_apply (X : Matrix S S ℚ) (p b : S) : pairCoords S X (p, b) = X (b⁻¹ * p) b⁻¹ := rfl

theorem walkKernel_conj {w g : S → ℚ} (hw : ∀ h x, w (h * x * h⁻¹) = w x) (hg : ∀ h x, g (h * x * h⁻¹) = g x)
    (h q p : S) : walkKernel w g (h * q * h⁻¹) (h * p * h⁻¹) = walkKernel w g q p := by
  unfold walkKernel
  rw [← (MulAut.conj h).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
  rw [show (h * q * h⁻¹)⁻¹ * (h * s * h⁻¹) = h * (q⁻¹ * s) * h⁻¹ by group,
    show (h * s * h⁻¹)⁻¹ * (h * p * h⁻¹) = h * (s⁻¹ * p) * h⁻¹ by group, hw, hg, hg]

/-- The walk commutes with `(p, b) ↦ (h p h⁻¹, h b k)`. -/
theorem walk_comp {w g : S → ℚ} (hw : ∀ h x, w (h * x * h⁻¹) = w x) (hg : ∀ h x, g (h * x * h⁻¹) = g x)
    (h k : S) (X : S × S → ℚ) : walk w g (fun x => X (h * x.1 * h⁻¹, h * x.2 * k)) =
      fun x => walk w g X (h * x.1 * h⁻¹, h * x.2 * k) := by
  ext ⟨r, a⟩
  simp only [walk_apply]
  rw [← (MulAut.conj h).toEquiv.sum_comp fun p => walkKernel w g (h * r * h⁻¹)⁻¹ p * _]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
  rw [show (h * r * h⁻¹)⁻¹ = h * r⁻¹ * h⁻¹ by group, walkKernel_conj hw hg,
    show h * r⁻¹ * h⁻¹ * (h * a * k) = h * (r⁻¹ * a) * k by group]

theorem walk_pow_comp {w g : S → ℚ} (hw : ∀ h x, w (h * x * h⁻¹) = w x) (hg : ∀ h x, g (h * x * h⁻¹) = g x)
    (h k : S) (n : ℕ) (X : S × S → ℚ) : (walk w g ^ n) (fun x => X (h * x.1 * h⁻¹, h * x.2 * k)) =
      fun x => (walk w g ^ n) X (h * x.1 * h⁻¹, h * x.2 * k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, walk_comp hw hg]; rfl

variable [DecidableEq S]

/-- The diagonal entry of a power of the walk at `(p, b)` depends only on the conjugacy class of `p`. -/
theorem walk_pow_diag_conj {w g : S → ℚ} (hw : ∀ h x, w (h * x * h⁻¹) = w x) (hg : ∀ h x, g (h * x * h⁻¹) = g x)
    (n : ℕ) (h k p b : S) :
    (walk w g ^ n) (Pi.single (h * p * h⁻¹, h * b * k) 1) (h * p * h⁻¹, h * b * k) =
      (walk w g ^ n) (Pi.single (p, b) 1) (p, b) := by
  have := congrFun (walk_pow_comp hw hg h k n (Pi.single (h * p * h⁻¹, h * b * k) 1)) (p, b)
  refine this.symm.trans (congrFun (congrArg _ ?_) _)
  funext x
  simp [Pi.single_apply, Prod.ext_iff]

theorem trace_walk_pow {w g : S → ℚ} (hw : ∀ h x, w (h * x * h⁻¹) = w x) (hg : ∀ h x, g (h * x * h⁻¹) = g x)
    (n : ℕ) : LinearMap.trace ℚ _ (walk w g ^ n) =
      Fintype.card S * ∑ p, (walk w g ^ n) (Pi.single (p, 1) 1) (p, 1) := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (S × S)), Matrix.trace, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := walk_pow_diag_conj hw hg n 1 b p 1
  simp only [one_mul, inv_one, mul_one] at this
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, this]

omit [DecidableEq S] in
/-- The first half of the transfer map, in the coordinates of pairs. -/
theorem walk_pairCoords {w g : S → ℚ} (hg : ∀ x, g x⁻¹ = g x) (X : Matrix S S ℚ) (r a : S) :
    walk w g (pairCoords S X) (r, a) =
      (Matrix.of (fun π σ => w (π⁻¹ * σ)) * ((Matrix.of (fun π σ => g (π⁻¹ * σ)) * X) ⊙
        Matrix.of fun π σ => g (π⁻¹ * σ))) a⁻¹ (a⁻¹ * r) := by
  simp only [walk_apply, pairCoords_apply, walkKernel, Matrix.mul_apply, Matrix.hadamard_apply, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (Equiv.sum_comp (Equiv.mulLeft (a⁻¹ * r)) _)
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (Equiv.sum_comp (Equiv.mulLeft (a⁻¹ * r)) _)
  simp only [Equiv.coe_mulLeft]
  rw [show (r⁻¹ * a)⁻¹ = a⁻¹ * r by group, show a⁻¹⁻¹ * (a⁻¹ * r * s) = r⁻¹⁻¹ * s by group,
    show (a⁻¹ * r * s)⁻¹ * (a⁻¹ * r * p) = s⁻¹ * p by group,
    show (a⁻¹ * r * s)⁻¹ * (a⁻¹ * r) = s⁻¹ by group, hg]
  ring

omit [DecidableEq S] in
/-- The transfer map is the square of the walk. -/
theorem pairCoords_transfer {w g : S → ℚ} (hw : ∀ x, w x⁻¹ = w x) (hg : ∀ x, g x⁻¹ = g x) (X : Matrix S S ℚ) :
    pairCoords S ((((Matrix.of (fun π σ => w (π⁻¹ * σ)) * ((Matrix.of (fun π σ => g (π⁻¹ * σ)) * X) ⊙
        Matrix.of fun π σ => g (π⁻¹ * σ))) * Matrix.of fun π σ => g (π⁻¹ * σ)) ⊙
        Matrix.of fun π σ => g (π⁻¹ * σ)) * Matrix.of fun π σ => w (π⁻¹ * σ)) =
      walk w g (walk w g (pairCoords S X)) := by
  ext ⟨r, a⟩
  rw [walk_apply]
  simp only [walk_pairCoords hg]
  generalize Matrix.of (fun π σ => w (π⁻¹ * σ)) * ((Matrix.of (fun π σ => g (π⁻¹ * σ)) * X) ⊙
        Matrix.of fun π σ => g (π⁻¹ * σ)) = Y
  simp only [pairCoords_apply, walkKernel, Matrix.mul_apply, Matrix.hadamard_apply, Matrix.of_apply, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (Equiv.sum_comp (Equiv.mulLeft (a⁻¹ * r)) _)
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (Equiv.sum_comp (Equiv.mulLeft (a⁻¹ * r)) _)
  simp only [Equiv.coe_mulLeft]
  rw [show (r⁻¹ * a)⁻¹ = a⁻¹ * r by group, show (a⁻¹ * r * p)⁻¹ * (a⁻¹ * r * s) = (s⁻¹ * p)⁻¹ by group,
    show (a⁻¹ * r)⁻¹ * (a⁻¹ * r * s) = s by group,
    show (a⁻¹ * r * s)⁻¹ * a⁻¹ = (r⁻¹⁻¹ * s)⁻¹ by group, hg, hw]
  ring

end Walk

/-- The trace of a power of the transfer map, as the trace of a power of the walk. -/
theorem trace_transfer_eq_walk {q t : ℕ} {w g : Perm (Fin t) → ℚ} (hw : ∀ x, w x⁻¹ = w x) (hg : ∀ x, g x⁻¹ = g x)
    (hG : permGram q t = Matrix.of fun π σ => g (π⁻¹ * σ)) (k : ℕ) :
    LinearMap.trace ℚ _ (transfer q (Matrix.of fun π σ => w (π⁻¹ * σ)) ^ k) =
      LinearMap.trace ℚ _ (walk w g ^ (2 * k)) := by
  have h1 : (pairCoords (Perm (Fin t))).conj (transfer q (Matrix.of fun π σ => w (π⁻¹ * σ))) = walk w g ^ 2 := by
    refine LinearMap.ext fun X => ?_
    obtain ⟨X, rfl⟩ := (pairCoords (Perm (Fin t))).surjective X
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, pow_two, Module.End.mul_apply,
      ← pairCoords_transfer hw hg, ← hG]
    rfl
  rw [pow_mul, ← h1, ← LinearMap.trace_conj' _ (pairCoords (Perm (Fin t)))]
  congr 1
  exact map_pow (pairCoords (Perm (Fin t))).conjRingEquiv _ k

end PathGap
