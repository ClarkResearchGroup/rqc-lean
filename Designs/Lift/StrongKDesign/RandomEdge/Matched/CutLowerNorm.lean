import StrongKDesign.RandomEdge.Chan
import RqcLean.Haar.Twirl2Operator

/-!
# The domain wall across a cut: moments and projection norm

Tools for the `k = 2` lower bound of `RandomEdge/Matched/CutLower.lean`. Paper: `Notes/14_12_tree_packing_lift.tex`,
section `s:lower`.

## Main definitions

* `hsForm L`: the real bilinear form `(X, Y) ↦ re tr(X† L(Y))`.
* `wallOp S`: on two copies of the register (sector `(2, 0)`, trivial reference), the identity on the two copies of
  the sites of `S` and the swap of the two copies of the sites outside `S`.

## Main results

* `pow_mul_le_moment`: for `M` self-adjoint and positive for the Hilbert–Schmidt form,
  `r ⟨d, d⟩ ≤ ⟨d, M d⟩` implies `r^t ⟨d, d⟩ ≤ ⟨d, M^t d⟩` (log-convexity of the moments).
* `gateCE_wallOp`: a gate that does not cross the cut fixes `wallOp S`.
* `trace_wallOp`: `tr (wallOp S) = q^n q^|S|`.
* `wall_proj_le`: the Haar twirl `Π` satisfies `tr (w Π(w)) ≤ (2/5) q^{2n}` for `w = wallOp S`, `S` nonempty and
  proper, `q ≥ 2`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Log-convexity of moments -/

section Moments

/-- A nonnegative log-convex sequence with `r m₀ ≤ m₁` satisfies `r^t m₀ ≤ m_t`. -/
theorem pow_mul_le_of_logConvex {m : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hnn : ∀ t, 0 ≤ m t) (h1 : r * m 0 ≤ m 1)
    (hcs : ∀ t, m (t + 1) ^ 2 ≤ m t * m (t + 2)) (t : ℕ) : r ^ t * m 0 ≤ m t := by
  rcases hr.eq_or_lt with h | hr
  · subst h
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp
    · rw [zero_pow h.ne', zero_mul]; exact hnn t
  rcases (hnn 0).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hnn t
  have key : ∀ s, 0 < m s ∧ r * m s ≤ m (s + 1) := by
    intro s
    induction s with
    | zero => exact ⟨h0, h1⟩
    | succ s ih =>
      obtain ⟨hs, hs1⟩ := ih
      have hpos : 0 < m (s + 1) := lt_of_lt_of_le (mul_pos hr hs) hs1
      refine ⟨hpos, ?_⟩
      have h2 : m s * (r * m (s + 1)) ≤ m s * m (s + 2) :=
        calc m s * (r * m (s + 1)) = (r * m s) * m (s + 1) := by ring
          _ ≤ m (s + 1) * m (s + 1) := mul_le_mul_of_nonneg_right hs1 hpos.le
          _ = m (s + 1) ^ 2 := by ring
          _ ≤ _ := hcs s
      exact le_of_mul_le_mul_left h2 hs
  induction t with
  | zero => simp
  | succ t ih =>
    calc r ^ (t + 1) * m 0 = r * (r ^ t * m 0) := by ring
      _ ≤ r * m t := mul_le_mul_of_nonneg_left ih hr.le
      _ ≤ m (t + 1) := (key t).2

variable {ι : Type*} [Fintype ι]

/-- The real bilinear form `(X, Y) ↦ re tr(X† L(Y))`. -/
def hsForm (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : LinearMap.BilinForm ℝ (Matrix ι ι ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y => (Xᴴ * L Y).trace.re)
    (fun X X' Y => by simp [conjTranspose_add, Matrix.add_mul])
    (fun c X Y => by simp [conjTranspose_smul])
    (fun X Y Y' => by simp [Matrix.mul_add])
    (fun c X Y => by simp [LinearMap.map_smul_of_tower])

theorem hsForm_apply (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X Y : Matrix ι ι ℂ) :
    hsForm L X Y = (Xᴴ * L Y).trace.re := rfl

theorem hsForm_id_self_nonneg (X : Matrix ι ι ℂ) : 0 ≤ hsForm LinearMap.id X X := by
  rw [hsForm_apply]
  exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

theorem hsForm_id_comm (X Y : Matrix ι ι ℂ) : hsForm LinearMap.id X Y = hsForm LinearMap.id Y X := by
  rw [hsForm_apply, hsForm_apply, LinearMap.id_apply, LinearMap.id_apply]
  have h : (Yᴴ * X) = (Xᴴ * Y)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- Cauchy–Schwarz for a symmetric nonnegative form. -/
theorem hsForm_sq_le {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h0 : ∀ X, 0 ≤ hsForm L X X)
    (hs : ∀ X Y, hsForm L X Y = hsForm L Y X) (X Y : Matrix ι ι ℂ) :
    hsForm L X Y ^ 2 ≤ hsForm L X X * hsForm L Y Y := by
  have h := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le (hsForm L) h0 X Y
  rwa [← hs X Y, ← sq] at h

/-- **Moments of a positive self-adjoint map.** -/
theorem pow_mul_le_moment {M : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h0 : ∀ X, 0 ≤ hsForm M X X)
    (hs : ∀ X Y, hsForm M X Y = hsForm LinearMap.id (M X) Y) (d : Matrix ι ι ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h1 : r * hsForm LinearMap.id d d ≤ hsForm M d d) (t : ℕ) :
    r ^ t * hsForm LinearMap.id d d ≤ hsForm LinearMap.id d ((M ^ t) d) := by
  have hMs : ∀ X Y, hsForm M X Y = hsForm M Y X := fun X Y => by
    rw [hs X Y, hsForm_id_comm]; rfl
  have hshift : ∀ (a b : ℕ), hsForm LinearMap.id d ((M ^ (a + b)) d) =
      hsForm LinearMap.id ((M ^ a) d) ((M ^ b) d) := by
    intro a
    induction a with
    | zero => intro b; simp
    | succ a ih =>
      intro b
      rw [show a + 1 + b = a + (b + 1) by ring, ih (b + 1), pow_succ' M b, pow_succ' M a, Module.End.mul_apply,
        Module.End.mul_apply, ← hs]
      rfl
  have hodd : ∀ (a b : ℕ), hsForm LinearMap.id d ((M ^ (a + b + 1)) d) =
      hsForm M ((M ^ a) d) ((M ^ b) d) := by
    intro a b
    rw [add_assoc, hshift, pow_succ' M b, Module.End.mul_apply]
    rfl
  have hev : ∀ s : ℕ, ∃ a, s = a + a ∨ s = a + a + 1 := fun s => ⟨s / 2, by omega⟩
  have := pow_mul_le_of_logConvex (m := fun s => hsForm LinearMap.id d ((M ^ s) d)) hr ?_ ?_ ?_ t
  · simpa using this
  · intro s
    obtain ⟨a, rfl | rfl⟩ := hev s
    · rw [hshift]; exact hsForm_id_self_nonneg _
    · rw [hodd]; exact h0 _
  · simp only [pow_zero, pow_one, Module.End.one_apply]
    exact h1
  · intro s
    obtain ⟨a, rfl | rfl⟩ := hev s
    · rw [show a + a + 1 = a + (a + 1) by ring, show a + a + 2 = (a + 1) + (a + 1) by ring, hshift, hshift, hshift]
      exact hsForm_sq_le hsForm_id_self_nonneg hsForm_id_comm _ _
    · rw [show a + a + 1 + 1 = a + (a + 1) + 1 by ring, show a + a + 1 + 2 = (a + 1) + (a + 1) + 1 by ring, hodd,
        hodd, hodd]
      exact hsForm_sq_le h0 hMs _ _

end Moments

/-! ## The domain wall operator -/

variable {n q : ℕ}

/-- Two copies of the register with trivial reference. -/
abbrev Two (n q : ℕ) := PReg n q 2 0 × Unit

/-- Exchange the two copies of the sites outside `S`. -/
def wallPerm (S : Finset (Fin n)) (x : Two n q) : Two n q :=
  ((fun i k => if k ∈ S then x.1.1 i k else x.1.1 (Fin.rev i) k, x.1.2), x.2)

/-- The identity on the two copies of the sites of `S` tensor the swap of the two copies of the others. -/
def wallOp (S : Finset (Fin n)) : Matrix (Two n q) (Two n q) ℂ :=
  Matrix.of fun x y => if y = wallPerm S x then 1 else 0

theorem wallPerm_wallPerm (S : Finset (Fin n)) (x : Two n q) : wallPerm S (wallPerm S x) = x := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext i k
  by_cases h : k ∈ S <;> simp [wallPerm, h]

theorem eq_wallPerm_iff (S : Finset (Fin n)) (x y : Two n q) : y = wallPerm S x ↔ x = wallPerm S y :=
  ⟨fun h => by rw [h, wallPerm_wallPerm], fun h => by rw [h, wallPerm_wallPerm]⟩

theorem wallOp_mul_apply (S : Finset (Fin n)) (M : Matrix (Two n q) (Two n q) ℂ) (x y : Two n q) :
    (wallOp S * M : Matrix (Two n q) (Two n q) ℂ) x y = M (wallPerm S x) y := by
  simp [Matrix.mul_apply, wallOp]

theorem mul_wallOp_apply (S : Finset (Fin n)) (M : Matrix (Two n q) (Two n q) ℂ) (x y : Two n q) :
    (M * wallOp S : Matrix (Two n q) (Two n q) ℂ) x y = M x (wallPerm S y) := by
  simp [Matrix.mul_apply, wallOp, eq_wallPerm_iff S _ y]

theorem wallOp_conjTranspose (S : Finset (Fin n)) : (wallOp (q := q) S)ᴴ = wallOp S := by
  ext x y
  simp only [conjTranspose_apply, wallOp, Matrix.of_apply, eq_wallPerm_iff S y x]
  split_ifs <;> simp

theorem wallOp_mul_self (S : Finset (Fin n)) : wallOp (q := q) S * wallOp S = 1 := by
  ext x y
  rw [wallOp_mul_apply, wallOp, Matrix.of_apply, wallPerm_wallPerm, Matrix.one_apply]
  simp only [eq_comm]

theorem wallOp_mul_empty (S : Finset (Fin n)) : wallOp (q := q) S * wallOp ∅ = wallOp Sᶜ := by
  ext x y
  rw [wallOp_mul_apply, wallOp, Matrix.of_apply, wallOp, Matrix.of_apply]
  have : wallPerm ∅ (wallPerm S x) = wallPerm Sᶜ x := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i k
    by_cases h : k ∈ S <;> simp [wallPerm, h]
  rw [this]

/-- Two copies of the register, site by site. -/
def siteE (n q : ℕ) : (Fin n → Fin q × Fin q) ≃ Two n q where
  toFun f := ((![fun k => (f k).1, fun k => (f k).2], Fin.elim0), ())
  invFun x k := (x.1.1 0 k, x.1.1 1 k)
  left_inv f := rfl
  right_inv x := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => i.elim0)) rfl
    funext i
    fin_cases i <;> rfl

theorem siteE_zero (f : Fin n → Fin q × Fin q) (k : Fin n) : (siteE n q f).1.1 0 k = (f k).1 := rfl

theorem siteE_one (f : Fin n → Fin q × Fin q) (k : Fin n) : (siteE n q f).1.1 1 k = (f k).2 := rfl

theorem trace_wallOp (S : Finset (Fin n)) : (wallOp (q := q) S).trace = (q : ℂ) ^ n * (q : ℂ) ^ S.card := by
  have h1 : (wallOp (q := q) S).trace =
      ∑ f : Fin n → Fin q × Fin q, ∏ k, (if k ∈ S then (1 : ℂ) else if (f k).1 = (f k).2 then 1 else 0) := by
    rw [Matrix.trace, ← (siteE n q).sum_comp]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.diag_apply, wallOp, Matrix.of_apply]
    have hiff : siteE n q f = wallPerm S (siteE n q f) ↔ ∀ k, k ∈ S ∨ (f k).1 = (f k).2 := by
      constructor
      · intro h k
        by_cases hk : k ∈ S
        · exact Or.inl hk
        · right
          have := congrFun (congrFun (congrArg (fun x : Two n q => x.1.1) h) 0) k
          simpa [wallPerm, hk, siteE_zero, siteE_one] using this
      · intro h
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        funext i k
        rcases h k with hk | hk
        · simp [wallPerm, hk]
        · fin_cases i <;> simp [wallPerm, siteE_zero, siteE_one, hk]
    by_cases h : ∀ k, k ∈ S ∨ (f k).1 = (f k).2
    · rw [ite_eq_left (hiff.2 h)]
      refine (Finset.prod_eq_one fun k _ => ?_).symm
      rcases h k with hk | hk <;> simp [hk]
    · rw [ite_eq_right fun h' => h (hiff.1 h')]
      push Not at h
      obtain ⟨k, hk, hk'⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, hk'])).symm
  rw [h1, ← Fintype.prod_sum fun (k : Fin n) (p : Fin q × Fin q) =>
    (if k ∈ S then (1 : ℂ) else if p.1 = p.2 then 1 else 0)]
  have h2 : ∀ k : Fin n, (∑ p : Fin q × Fin q, (if k ∈ S then (1 : ℂ) else if p.1 = p.2 then 1 else 0)) =
      (q : ℂ) * (if k ∈ S then (q : ℂ) else 1) := by
    intro k
    by_cases hk : k ∈ S
    · simp [hk]
    · rw [Fintype.sum_prod_type]; simp [hk]
  rw [Finset.prod_congr rfl fun k _ => h2 k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem trace_one_two : (1 : Matrix (Two n q) (Two n q) ℂ).trace = (q : ℂ) ^ n * (q : ℂ) ^ n := by
  have h := trace_wallOp (q := q) (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext x y
  rw [wallOp, Matrix.of_apply, Matrix.one_apply]
  have : wallPerm Finset.univ x = x := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i k
    simp [wallPerm]
  rw [this]
  simp only [eq_comm]

/-! ## Gates that do not cross the cut -/

theorem parRepA_two_apply (U : UG (Reg n q)) (x y : Two n q) :
    (parRepA 2 0 Unit U : Matrix (Two n q) (Two n q) ℂ) x y =
      (U : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 0) (y.1.1 0) * (U : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 1) (y.1.1 1) := by
  rw [coe_parRepA, Matrix.kroneckerMap_apply]
  simp [parRep, Fin.prod_univ_two]

private theorem embedGate_wall (S : Finset (Fin n)) (e : Edge n) (he : ¬ IsConflict S e)
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (a b c d : Reg n q) :
    embedGate e u a (fun k => if k ∈ S then c k else d k) * embedGate e u b (fun k => if k ∈ S then d k else c k) =
      embedGate e u (fun k => if k ∈ S then a k else b k) c *
        embedGate e u (fun k => if k ∈ S then b k else a k) d := by
  have hiff : ((∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a k = if k ∈ S then c k else d k) ∧
      (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → b k = if k ∈ S then d k else c k)) ↔
      ((∀ k, k ≠ e.1.1 → k ≠ e.1.2 → (if k ∈ S then a k else b k) = c k) ∧
      (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → (if k ∈ S then b k else a k) = d k)) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun k h h' => ?_, fun k h h' => ?_⟩ <;>
        (have h1 := h1 k h h'; have h2 := h2 k h h'; by_cases hk : k ∈ S <;> simp_all)
    · rintro ⟨h1, h2⟩
      refine ⟨fun k h h' => ?_, fun k h h' => ?_⟩ <;>
        (have h1 := h1 k h h'; have h2 := h2 k h h'; by_cases hk : k ∈ S <;> simp_all)
  simp only [embedGate, Matrix.of_apply, ite_zero_mul_ite_zero]
  refine if_congr hiff ?_ rfl
  by_cases h1 : e.1.1 ∈ S
  · have h2 : e.1.2 ∈ S := by by_contra h2; exact he (Or.inl ⟨h1, h2⟩)
    simp only [h1, h2, ite_true]
  · have h2 : e.1.2 ∉ S := fun h2 => he (Or.inr ⟨h1, h2⟩)
    simp only [h1, h2, ite_false]
    exact mul_comm _ _

/-- A gate that does not cross the cut fixes the domain wall. -/
theorem gateCE_wallOp (S : Finset (Fin n)) (e : Edge n) (he : ¬ IsConflict S e) :
    gateCE 2 0 Unit e (wallOp (q := q) S) = wallOp S := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  ext x y
  rw [wallOp_mul_apply, mul_wallOp_apply]
  change (parRepA 2 0 Unit (gateRep e u) : Matrix (Two n q) (Two n q) ℂ) _ _ =
    (parRepA 2 0 Unit (gateRep e u) : Matrix (Two n q) (Two n q) ℂ) _ _
  rw [parRepA_two_apply, parRepA_two_apply]
  exact embedGate_wall S e he (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x.1.1 0) (x.1.1 1) (y.1.1 0) (y.1.1 1)

/-! ## The Haar twirl of the domain wall -/

/-- Two copies of the register as a pair. -/
def pairE (n q : ℕ) : Reg n q × Reg n q ≃ Two n q where
  toFun p := ((![p.1, p.2], Fin.elim0), ())
  invFun x := (x.1.1 0, x.1.1 1)
  left_inv p := rfl
  right_inv x := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => i.elim0)) rfl
    funext i
    fin_cases i <;> rfl

theorem pairE_zero (p : Reg n q × Reg n q) : (pairE n q p).1.1 0 = p.1 := rfl

theorem pairE_one (p : Reg n q × Reg n q) : (pairE n q p).1.1 1 = p.2 := rfl

theorem parRepA_two_submatrix (U : UG (Reg n q)) :
    (parRepA 2 0 Unit U : Matrix (Two n q) (Two n q) ℂ).submatrix (pairE n q) (pairE n q) =
      (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ) := by
  ext x y
  rw [Matrix.submatrix_apply, parRepA_two_apply]
  rfl

theorem wallOp_empty_submatrix :
    (wallOp (q := q) (∅ : Finset (Fin n))).submatrix (pairE n q) (pairE n q) = Rqc.swapOp := by
  ext x y
  rw [Matrix.submatrix_apply, wallOp, Matrix.of_apply, Rqc.swapOp, Matrix.of_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · have h0 := congrFun (congrArg (fun x : Two n q => x.1.1) h) 0
    have h1 := congrFun (congrArg (fun x : Two n q => x.1.1) h) 1
    simp only [pairE, wallPerm, Finset.notMem_empty, ite_false] at h0 h1
    exact ⟨h1.symm, h0.symm⟩
  · refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i k
    fin_cases i
    · simp [pairE_zero, pairE_one, wallPerm, h.2]
    · simp [pairE_zero, pairE_one, wallPerm, h.1]

/-- The Haar twirl of two copies lands in the span of the identity and the swap. -/
theorem haarCE_two_mem_span (hq : 2 ≤ q) (hn : 1 ≤ n) (X : Matrix (Two n q) (Two n q) ℂ) :
    ∃ x y : ℂ, haarCE 2 0 Unit X = x • (1 : Matrix (Two n q) (Two n q) ℂ) + y • wallOp ∅ := by
  have hc := Rqc.inRepCommutant_groupTwirl (haar (Reg n q)) (parRepA 2 0 Unit) X
  have hcard : 2 ≤ Fintype.card (Reg n q) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hq.trans (Nat.le_self_pow (by omega) q)
  obtain ⟨x, y, hxy⟩ := Rqc.eq_of_invariantι ((haarCE 2 0 Unit X).submatrix (pairE n q) (pairE n q)) (fun V => by
    rw [← parRepA_two_submatrix V, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    exact congrArg (fun M : Matrix (Two n q) (Two n q) ℂ => M.submatrix (pairE n q) (pairE n q)) (hc.conj_eq V)) hcard
  refine ⟨x, y, ?_⟩
  rw [← wallOp_empty_submatrix, ← submatrix_one_equiv (pairE n q)] at hxy
  ext a b
  have h := congrFun (congrFun hxy ((pairE n q).symm a)) ((pairE n q).symm b)
  simpa [Matrix.one_apply] using h

private theorem wall_arith {A B D x y : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B) (hD : A * B = D)
    (h1 : x * (D * D) + y * D = D * A) (h2 : x * D + y * (D * D) = D * B) :
    x * (D * A) + y * (D * B) ≤ 2 / 5 * (D * D) := by
  have hD4 : 4 ≤ D := by rw [← hD]; nlinarith
  have hD0 : 0 < D := by linarith
  have e1 : x * D + y = A := by
    have : D * (x * D + y) = D * A := by linarith
    exact mul_left_cancel₀ hD0.ne' this
  have e2 : x + y * D = B := by
    have : D * (x + y * D) = D * B := by linarith
    exact mul_left_cancel₀ hD0.ne' this
  have hs : 0 < D ^ 2 - 1 := by nlinarith
  have ex : x * (D ^ 2 - 1) = D * A - B := by rw [← e1, ← e2]; ring
  have ey : y * (D ^ 2 - 1) = D * B - A := by rw [← e1, ← e2]; ring
  have e3 : (x * A + y * B) * (D ^ 2 - 1) = D * (A ^ 2 + B ^ 2 - 2) := by
    calc (x * A + y * B) * (D ^ 2 - 1) = (x * (D ^ 2 - 1)) * A + (y * (D ^ 2 - 1)) * B := by ring
      _ = D * (A ^ 2 + B ^ 2) - 2 * (A * B) := by rw [ex, ey]; ring
      _ = _ := by rw [hD]; ring
  have hA2 : 4 ≤ A ^ 2 := by nlinarith
  have hB2 : 4 ≤ B ^ 2 := by nlinarith
  have e4 : 5 * (A ^ 2 + B ^ 2 - 2) ≤ 2 * (D ^ 2 - 1) := by
    rw [← hD]
    nlinarith [mul_nonneg (sub_nonneg.2 hA2) (sub_nonneg.2 hB2)]
  have e5 : x * A + y * B ≤ 2 / 5 * D := by
    refine le_of_mul_le_mul_right ?_ hs
    rw [e3]
    nlinarith [mul_le_mul_of_nonneg_left e4 hD0.le]
  nlinarith [mul_le_mul_of_nonneg_left e5 hD0.le]

/-- **Projection norm of the domain wall**: `tr (w Π(w)) ≤ (2/5) q^{2n}`. -/
theorem wall_proj_le (hq : 2 ≤ q) {S : Finset (Fin n)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    (wallOp (q := q) S * haarCE 2 0 Unit (wallOp S)).trace.re ≤ 2 / 5 * ((q : ℝ) ^ n * (q : ℝ) ^ n) := by
  have hcS : 1 ≤ S.card := hS.card_pos
  have hcS' : S.card < n := by simpa using (Finset.card_lt_iff_ne_univ S).2 hS'
  have hcc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  obtain ⟨x, y, hxy⟩ := haarCE_two_mem_span hq (by omega) (wallOp (q := q) S)
  have hE := isCondExp_haarCE (n := n) (q := q) 2 0 Unit
  have hF : haarCE 2 0 Unit (wallOp (q := q) (∅ : Finset (Fin n))) = wallOp ∅ := by
    refine Rqc.groupTwirl_of_inRepCommutant _ fun U => ?_
    ext a b
    rw [wallOp_mul_apply, mul_wallOp_apply, parRepA_two_apply, parRepA_two_apply]
    simp [wallPerm, mul_comm]
  -- the two trace identities
  have t1 := hE.trace (wallOp (q := q) S)
  have t2 := hE.trace_mul_of_fixed hF (wallOp (q := q) S)
  have t3 : (wallOp (q := q) S * haarCE 2 0 Unit (wallOp S)).trace =
      x * ((q : ℂ) ^ n * (q : ℂ) ^ S.card) + y * ((q : ℂ) ^ n * (q : ℂ) ^ (n - S.card)) := by
    rw [hxy, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, wallOp_mul_empty, trace_add, trace_smul,
      trace_smul, trace_wallOp, trace_wallOp, hcc, smul_eq_mul, smul_eq_mul]
  rw [hxy, trace_add, trace_smul, trace_smul, trace_one_two, trace_wallOp, trace_wallOp, Finset.card_empty, pow_zero,
    mul_one, smul_eq_mul, smul_eq_mul] at t1
  rw [hxy, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, wallOp_mul_self, wallOp_mul_empty,
    trace_add, trace_smul, trace_smul, trace_one_two, trace_wallOp, trace_wallOp, hcc, Finset.card_empty, pow_zero,
    mul_one, smul_eq_mul, smul_eq_mul] at t2
  have re : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r => Complex.re_mul_ofReal z r
  have r1 : x.re * ((q : ℝ) ^ n * (q : ℝ) ^ n) + y.re * (q : ℝ) ^ n = (q : ℝ) ^ n * (q : ℝ) ^ S.card := by
    have := congrArg Complex.re t1
    rw [Complex.add_re] at this
    rw [← re, ← re, ← Complex.ofReal_re ((q : ℝ) ^ n * (q : ℝ) ^ S.card)]
    push_cast
    exact this
  have r2 : x.re * (q : ℝ) ^ n + y.re * ((q : ℝ) ^ n * (q : ℝ) ^ n) = (q : ℝ) ^ n * (q : ℝ) ^ (n - S.card) := by
    have := congrArg Complex.re t2
    rw [Complex.add_re] at this
    rw [← re, ← re, ← Complex.ofReal_re ((q : ℝ) ^ n * (q : ℝ) ^ (n - S.card))]
    push_cast
    exact this
  have r3 : (wallOp (q := q) S * haarCE 2 0 Unit (wallOp S)).trace.re =
      x.re * ((q : ℝ) ^ n * (q : ℝ) ^ S.card) + y.re * ((q : ℝ) ^ n * (q : ℝ) ^ (n - S.card)) := by
    rw [t3, Complex.add_re, ← re, ← re]
    push_cast
    rfl
  rw [r3]
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hge : ∀ m : ℕ, 1 ≤ m → (2 : ℝ) ≤ (q : ℝ) ^ m := fun m hm =>
    hqr.trans (le_self_pow₀ (by linarith) (by omega))
  exact wall_arith (hge _ hcS) (hge _ (by omega)) (by rw [← pow_add]; congr 1; omega) r1 r2

end StrongKDesign

end
