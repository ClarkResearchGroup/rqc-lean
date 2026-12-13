import RqcLean.Probability.Path
import StrongDesign.GateTwirl

/-!
# Strong designs: the Pauli twirl of a circuit (Lemma 2)

Note `StrongDesign/note/strong_additive.md` §2, Lemma 2. For a schedule `S` the pair kernel on pairs of Pauli
strings is the product of the one-gate kernels `pairGate` of `StrongDesign/GateTwirl.lean`:
`pairKernel S = K_{e_L} ⋯ K_{e_1}` (`U† s U`, last gate processed first) and `pairKernelRev S = K_{e_1} ⋯ K_{e_L}`
(`U s U†`); `pairKernelL l` is the product along a list of edges.

* `circ_twirl_conj`, `circ_twirl_cj`: for every schedule,
  `E_S[(U† s U) X (U† t U)†] = ∑_{(s', t')} pairKernel S ((s, t), (s', t')) • s' X t'†`, and the same for
  `U s U†` with `pairKernelRev S`. Proof by induction on the length, averaging the gate next to the Pauli strings
  first (`inner_conj`, `inner_cj`; Fubini through `Rqc.integral_pi_snoc` / `Rqc.integral_pi_cons`).
* `pairKernelL_diag`: on the diagonal the pair kernel stays on the diagonal and equals the string kernel;
  `pairKernelL_support`, `pairKernelL_eq_zero`: off the diagonal the set of sites where the two strings differ
  is preserved and missed by every gate with nonzero weight, so the kernel vanishes when every site is touched.
* `circuitPauliTwirl : CircuitPauliTwirl` (Lemma 2 as stated in `StrongDesign/Statement.lean`).
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## Circuits gate by gate -/

theorem ofFn_comp_rev' {α : Type*} {L : ℕ} (f : Fin L → α) :
    List.ofFn (fun k => f (Fin.rev k)) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Fin.rev]
    congr 1
    ext
    simp only
    omega

theorem circuit_zero (S : Fin 0 → Edge n) (g : Fin 0 → UG (Fin q × Fin q)) : circuit S g = 1 := by
  simp [circuit]

theorem circuit_snoc {L : ℕ} (S : Fin (L + 1) → Edge n) (g : Fin L → UG (Fin q × Fin q))
    (u : UG (Fin q × Fin q)) :
    circuit S (Fin.snoc g u) = embedGate (S (Fin.last L)) (u : M2 q) * circuit (fun k => S k.castSucc) g := by
  unfold circuit
  rw [List.ofFn_succ']
  simp [Fin.snoc_last, Fin.snoc_castSucc]

theorem circuit_cons {L : ℕ} (S : Fin (L + 1) → Edge n) (g : Fin L → UG (Fin q × Fin q))
    (u : UG (Fin q × Fin q)) :
    circuit S (Fin.cons u g) = circuit (fun k => S k.succ) g * embedGate (S 0) (u : M2 q) := by
  unfold circuit
  rw [List.ofFn_succ]
  simp [List.prod_append]

/-! ## Analytic helpers -/

theorem continuous_conjForm {α ι : Type*} [TopologicalSpace α] [Fintype ι] {f : α → Matrix ι ι ℂ}
    (hf : Continuous f) (P Q X : Matrix ι ι ℂ) :
    Continuous fun a => (f a)ᴴ * P * f a * X * ((f a)ᴴ * Q * f a)ᴴ :=
  (((hf.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hf).matrix_mul continuous_const).matrix_mul
    (((hf.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hf).matrix_conjTranspose)

theorem continuous_cjForm {α ι : Type*} [TopologicalSpace α] [Fintype ι] {f : α → Matrix ι ι ℂ}
    (hf : Continuous f) (P Q X : Matrix ι ι ℂ) :
    Continuous fun a => f a * P * (f a)ᴴ * X * (f a * Q * (f a)ᴴ)ᴴ :=
  (((hf.matrix_mul continuous_const).matrix_mul hf.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
    (((hf.matrix_mul continuous_const).matrix_mul hf.matrix_conjTranspose).matrix_conjTranspose)

theorem continuous_embedGate_ug (e : Edge n) :
    Continuous fun u : UG (Fin q × Fin q) => embedGate e (u : M2 q) :=
  (continuous_embedGate e).comp continuous_subtype_val

/-- The entrywise integral commutes with a constant sandwich `A · B`. -/
theorem integral_sandwich_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (A B : Matrix ι ι ℂ) (M : Ω → Matrix ι ι ℂ) (hM : ∀ a b, Integrable (fun u => M u a b) μ) (x y : ι) :
    ∫ u, (A * M u * B) x y ∂μ = (A * (Matrix.of fun a b => ∫ u, M u a b ∂μ) * B) x y := by
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum _ fun b _ => (integrable_finsetSum _ fun a _ => (hM a b).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, integral_finsetSum _ fun a _ => (hM a b).const_mul _]
  congr 1
  exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _

/-! ## Algebra of one step -/

theorem conj_form_mul {ι : Type*} [Fintype ι] (A W P Q X : Matrix ι ι ℂ) :
    (A * W)ᴴ * P * (A * W) * X * ((A * W)ᴴ * Q * (A * W))ᴴ =
      Wᴴ * ((Aᴴ * P * A) * (W * X * Wᴴ) * (Aᴴ * Q * A)ᴴ) * W := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem cj_form_mul {ι : Type*} [Fintype ι] (A W P Q X : Matrix ι ι ℂ) :
    (W * A) * P * (W * A)ᴴ * X * ((W * A) * Q * (W * A)ᴴ)ᴴ =
      W * ((A * P * Aᴴ) * (Wᴴ * X * W) * (A * Q * Aᴴ)ᴴ) * Wᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem conj_sum_mul {ι β : Type*} [Fintype ι] [Fintype β] (c : β → ℂ) (P₁ P₂ : β → Matrix ι ι ℂ)
    (W X : Matrix ι ι ℂ) :
    Wᴴ * (∑ p, c p • (P₁ p * (W * X * Wᴴ) * (P₂ p)ᴴ)) * W =
      ∑ p, c p • ((Wᴴ * P₁ p * W) * X * (Wᴴ * P₂ p * W)ᴴ) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem cj_sum_mul {ι β : Type*} [Fintype ι] [Fintype β] (c : β → ℂ) (P₁ P₂ : β → Matrix ι ι ℂ)
    (W X : Matrix ι ι ℂ) :
    W * (∑ p, c p • (P₁ p * (Wᴴ * X * W) * (P₂ p)ᴴ)) * Wᴴ =
      ∑ p, c p • ((W * P₁ p * Wᴴ) * X * (W * P₂ p * Wᴴ)ᴴ) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Composing kernels inside a weighted sum. -/
theorem sum_smul_sum_kernel {β ι : Type*} [Fintype β] (K₁ K : Matrix β β ℝ) (a : β)
    (A : β → Matrix ι ι ℂ) :
    ∑ p, ((K₁ a p : ℝ) : ℂ) • ∑ p', ((K p p' : ℝ) : ℂ) • A p' = ∑ p', (((K₁ * K) a p' : ℝ) : ℂ) • A p' := by
  simp only [Matrix.mul_apply]
  push_cast
  simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-! ## The pair kernel of a schedule -/

variable [NeZero q]

/-- The pair kernel of a list of gates: `K_{l₀} K_{l₁} ⋯` (the first gate of the list is processed first). -/
def pairKernelL (l : List (Edge n)) : Matrix (PString n q × PString n q) (PString n q × PString n q) ℝ :=
  (l.map fun e => pairGate (q := q) e).prod

/-- The pair kernel of `(s, t) ↦ (U† s U, U† t U)`: `K_{e_L} ⋯ K_{e_1}`. -/
def pairKernel {L : ℕ} (S : Fin L → Edge n) : Matrix (PString n q × PString n q) (PString n q × PString n q) ℝ :=
  pairKernelL (List.ofFn S).reverse

/-- The pair kernel of `(s, t) ↦ (U s U†, U t U†)`: `K_{e_1} ⋯ K_{e_L}`. -/
def pairKernelRev {L : ℕ} (S : Fin L → Edge n) :
    Matrix (PString n q × PString n q) (PString n q × PString n q) ℝ :=
  pairKernelL (List.ofFn S)

theorem pairKernel_zero (S : Fin 0 → Edge n) : pairKernel (q := q) S = 1 := by
  simp [pairKernel, pairKernelL]

theorem pairKernelRev_zero (S : Fin 0 → Edge n) : pairKernelRev (q := q) S = 1 := by
  simp [pairKernelRev, pairKernelL]

theorem pairKernel_succ {L : ℕ} (S : Fin (L + 1) → Edge n) :
    pairKernel (q := q) S = pairGate (S (Fin.last L)) * pairKernel (fun k => S k.castSucc) := by
  unfold pairKernel pairKernelL
  rw [List.ofFn_succ']
  simp

theorem pairKernelRev_succ {L : ℕ} (S : Fin (L + 1) → Edge n) :
    pairKernelRev (q := q) S = pairGate (S 0) * pairKernelRev (fun k => S k.succ) := by
  unfold pairKernelRev pairKernelL
  rw [List.ofFn_succ]
  simp

/-! ## Averaging one gate next to the Pauli strings -/

/-- Average over the last gate `G` of `U = G W` (`U† s U` form). -/
theorem inner_conj (hq : 2 ≤ q) (e : Edge n) (W : Matrix (Reg n q) (Reg n q) ℂ) (s t : PString n q)
    (X : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q) :
    ∫ u : UG (Fin q × Fin q),
      ((embedGate e (u : M2 q) * W)ᴴ * pauli s * (embedGate e (u : M2 q) * W) * X *
        ((embedGate e (u : M2 q) * W)ᴴ * pauli t * (embedGate e (u : M2 q) * W))ᴴ) x y ∂haar (Fin q × Fin q) =
      (∑ p : PString n q × PString n q, ((pairGate e (s, t) p : ℝ) : ℂ) •
        ((Wᴴ * pauli p.1 * W) * X * (Wᴴ * pauli p.2 * W)ᴴ)) x y := by
  simp_rw [conj_form_mul]
  rw [integral_sandwich_apply _ _ _ _ (fun a b => integrable_haar_of_continuous
    ((continuous_conjForm (continuous_embedGate_ug e) _ _ _).matrix_elem a b))]
  rw [gate_twirl_conj_pair (e := e) hq, conj_sum_mul]

/-- Average over the first gate `G` of `U = W G` (`U s U†` form). -/
theorem inner_cj (hq : 2 ≤ q) (e : Edge n) (W : Matrix (Reg n q) (Reg n q) ℂ) (s t : PString n q)
    (X : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q) :
    ∫ u : UG (Fin q × Fin q),
      ((W * embedGate e (u : M2 q)) * pauli s * (W * embedGate e (u : M2 q))ᴴ * X *
        ((W * embedGate e (u : M2 q)) * pauli t * (W * embedGate e (u : M2 q))ᴴ)ᴴ) x y ∂haar (Fin q × Fin q) =
      (∑ p : PString n q × PString n q, ((pairGate e (s, t) p : ℝ) : ℂ) •
        ((W * pauli p.1 * Wᴴ) * X * (W * pauli p.2 * Wᴴ)ᴴ)) x y := by
  simp_rw [cj_form_mul]
  rw [integral_sandwich_apply _ _ _ _ (fun a b => integrable_haar_of_continuous
    ((continuous_cjForm (continuous_embedGate_ug e) _ _ _).matrix_elem a b))]
  rw [gate_twirl_cj_pair (e := e) hq, cj_sum_mul]

/-! ## Lemma 2 with the pair kernel -/

/-- **Lemma 2, pair-kernel form (`U† s U`).** For every schedule,
`E[(U† s U) X (U† t U)†] = ∑_{(s', t')} pairKernel S ((s, t), (s', t')) · s' X t'†`. -/
theorem circ_twirl_conj (hq : 2 ≤ q) : ∀ (L : ℕ) (S : Fin L → Edge n) (s t : PString n q)
    (X : Matrix (Reg n q) (Reg n q) ℂ),
    circAvgMat S (fun U => Uᴴ * pauli s * U * X * (Uᴴ * pauli t * U)ᴴ) =
      ∑ p : PString n q × PString n q, ((pairKernel S (s, t) p : ℝ) : ℂ) • (pauli p.1 * X * (pauli p.2)ᴴ)
  | 0, S, s, t, X => by
    ext x y
    rw [pairKernel_zero, Finset.sum_eq_single (s, t)]
    · simp [circAvgMat, circuit_zero]
    · intro p _ hp
      rw [Matrix.one_apply_ne' hp]; simp
    · simp
  | L + 1, S, s, t, X => by
    ext x y
    simp only [circAvgMat, Matrix.of_apply]
    unfold gateMeasure
    rw [Rqc.integral_pi_snoc (haar (Fin q × Fin q)) L (integrable_gate_of_continuous
      ((continuous_conjForm (continuous_circuit S) _ _ _).matrix_elem x y))]
    simp_rw [circuit_snoc, inner_conj hq]
    have hint : ∀ p : PString n q × PString n q, Integrable (fun g : Fin L → UG (Fin q × Fin q) =>
        ((circuit (fun k => S k.castSucc) g)ᴴ * pauli p.1 * circuit (fun k => S k.castSucc) g * X *
          ((circuit (fun k => S k.castSucc) g)ᴴ * pauli p.2 * circuit (fun k => S k.castSucc) g)ᴴ) x y)
        (Measure.pi fun _ : Fin L => haar (Fin q × Fin q)) := fun p =>
      integrable_gate_of_continuous ((continuous_conjForm (continuous_circuit _) _ _ _).matrix_elem x y)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ fun p _ => (hint p).const_mul _]
    simp_rw [integral_const_mul]
    have hIH : ∀ p : PString n q × PString n q,
        ∫ g : Fin L → UG (Fin q × Fin q),
          ((circuit (fun k => S k.castSucc) g)ᴴ * pauli p.1 * circuit (fun k => S k.castSucc) g * X *
            ((circuit (fun k => S k.castSucc) g)ᴴ * pauli p.2 * circuit (fun k => S k.castSucc) g)ᴴ) x y
          ∂(Measure.pi fun _ : Fin L => haar (Fin q × Fin q)) =
        (∑ p' : PString n q × PString n q, ((pairKernel (fun k => S k.castSucc) p p' : ℝ) : ℂ) •
          (pauli p'.1 * X * (pauli p'.2)ᴴ)) x y := by
      intro p
      have := congrFun (congrFun (circ_twirl_conj hq L (fun k => S k.castSucc) p.1 p.2 X) x) y
      simpa [circAvgMat, gateMeasure] using this
    simp_rw [hIH]
    rw [pairKernel_succ]
    have hk := congrFun (congrFun (sum_smul_sum_kernel (pairGate (S (Fin.last L)))
      (pairKernel (q := q) fun k => S k.castSucc) (s, t) fun p' => pauli p'.1 * X * (pauli p'.2)ᴴ) x) y
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hk

/-- **Lemma 2, pair-kernel form (`U s U†`).** -/
theorem circ_twirl_cj (hq : 2 ≤ q) : ∀ (L : ℕ) (S : Fin L → Edge n) (s t : PString n q)
    (X : Matrix (Reg n q) (Reg n q) ℂ),
    circAvgMat S (fun U => U * pauli s * Uᴴ * X * (U * pauli t * Uᴴ)ᴴ) =
      ∑ p : PString n q × PString n q, ((pairKernelRev S (s, t) p : ℝ) : ℂ) • (pauli p.1 * X * (pauli p.2)ᴴ)
  | 0, S, s, t, X => by
    ext x y
    rw [pairKernelRev_zero, Finset.sum_eq_single (s, t)]
    · simp [circAvgMat, circuit_zero]
    · intro p _ hp
      rw [Matrix.one_apply_ne' hp]; simp
    · simp
  | L + 1, S, s, t, X => by
    ext x y
    simp only [circAvgMat, Matrix.of_apply]
    unfold gateMeasure
    rw [Rqc.integral_pi_cons (haar (Fin q × Fin q)) L (integrable_gate_of_continuous
      ((continuous_cjForm (continuous_circuit S) _ _ _).matrix_elem x y))]
    simp_rw [circuit_cons, inner_cj hq]
    have hint : ∀ p : PString n q × PString n q, Integrable (fun g : Fin L → UG (Fin q × Fin q) =>
        (circuit (fun k => S k.succ) g * pauli p.1 * (circuit (fun k => S k.succ) g)ᴴ * X *
          (circuit (fun k => S k.succ) g * pauli p.2 * (circuit (fun k => S k.succ) g)ᴴ)ᴴ) x y)
        (Measure.pi fun _ : Fin L => haar (Fin q × Fin q)) := fun p =>
      integrable_gate_of_continuous ((continuous_cjForm (continuous_circuit _) _ _ _).matrix_elem x y)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ fun p _ => (hint p).const_mul _]
    simp_rw [integral_const_mul]
    have hIH : ∀ p : PString n q × PString n q,
        ∫ g : Fin L → UG (Fin q × Fin q),
          (circuit (fun k => S k.succ) g * pauli p.1 * (circuit (fun k => S k.succ) g)ᴴ * X *
            (circuit (fun k => S k.succ) g * pauli p.2 * (circuit (fun k => S k.succ) g)ᴴ)ᴴ) x y
          ∂(Measure.pi fun _ : Fin L => haar (Fin q × Fin q)) =
        (∑ p' : PString n q × PString n q, ((pairKernelRev (fun k => S k.succ) p p' : ℝ) : ℂ) •
          (pauli p'.1 * X * (pauli p'.2)ᴴ)) x y := by
      intro p
      have := congrFun (congrFun (circ_twirl_cj hq L (fun k => S k.succ) p.1 p.2 X) x) y
      simpa [circAvgMat, gateMeasure] using this
    simp_rw [hIH]
    rw [pairKernelRev_succ]
    have hk := congrFun (congrFun (sum_smul_sum_kernel (pairGate (S 0))
      (pairKernelRev (q := q) fun k => S k.succ) (s, t) fun p' => pauli p'.1 * X * (pauli p'.2)ᴴ) x) y
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hk

/-! ## The pair kernel on and off the diagonal -/

/-- On the diagonal the pair kernel is the string kernel, and it stays on the diagonal. -/
theorem pairKernelL_diag (l : List (Edge n)) (s : PString n q) (p : PString n q × PString n q) :
    pairKernelL l (s, s) p = if p.1 = p.2 then (l.map fun e => gateKernel (q := q) e).prod s p.1 else 0 := by
  induction l generalizing s with
  | nil =>
    obtain ⟨a, b⟩ := p
    simp only [pairKernelL, List.map_nil, List.prod_nil, Matrix.one_apply, Prod.mk.injEq]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ite_false]
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hab
      · rfl
  | cons e l ih =>
    simp only [pairKernelL, List.map_cons, List.prod_cons] at ih ⊢
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [pairGate_diag, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [ih, mul_ite, mul_zero]
    split_ifs with h
    · rw [Matrix.mul_apply]
    · simp

/-- One gate: a pair with nonzero weight has the same set of sites where its two strings differ, and the gate
misses that set. -/
theorem pairGate_support (e : Edge n) (s t : PString n q) (m : PString n q × PString n q)
    (h : pairGate e (s, t) m ≠ 0) :
    (∀ x, (s x = t x ↔ m.1 x = m.2 x)) ∧ ∀ x, s x ≠ t x → x ≠ e.1.1 ∧ x ≠ e.1.2 := by
  by_cases h1 : s e.1.1 = t e.1.1 ∧ s e.1.2 = t e.1.2
  · have hmiss : ∀ x, s x ≠ t x → x ≠ e.1.1 ∧ x ≠ e.1.2 := by
      intro x hx
      exact ⟨fun hi => hx (hi ▸ h1.1), fun hj => hx (hj ▸ h1.2)⟩
    refine ⟨?_, hmiss⟩
    by_cases h2 : s e.1.1 = 0 ∧ s e.1.2 = 0
    · rw [pairGate_stay h1 h2] at h
      have hm : m = (s, t) := by by_contra hc; exact h (by simp [hc])
      subst hm
      exact fun x => Iff.rfl
    · rw [pairGate_move h1 h2] at h
      split_ifs at h with hc
      · intro x
        by_cases hi : x = e.1.1
        · subst hi; exact ⟨fun _ => hc.2.1, fun _ => h1.1⟩
        by_cases hj : x = e.1.2
        · subst hj; exact ⟨fun _ => hc.2.2.1, fun _ => h1.2⟩
        rw [(hc.1 x hi hj).1, (hc.1 x hi hj).2]
      · exact absurd rfl h
  · exact absurd (pairGate_kill h1 m) h

/-- A list of gates: the same, for every gate of the list. -/
theorem pairKernelL_support (l : List (Edge n)) (s t : PString n q) (p : PString n q × PString n q)
    (h : pairKernelL l (s, t) p ≠ 0) :
    (∀ x, (s x = t x ↔ p.1 x = p.2 x)) ∧ ∀ e ∈ l, ∀ x, s x ≠ t x → x ≠ e.1.1 ∧ x ≠ e.1.2 := by
  induction l generalizing s t with
  | nil =>
    simp only [pairKernelL, List.map_nil, List.prod_nil] at h
    have hp : (s, t) = p := by by_contra hc; exact h (Matrix.one_apply_ne hc)
    subst hp
    exact ⟨fun x => Iff.rfl, fun e he => absurd he List.not_mem_nil⟩
  | cons e l ih =>
    simp only [pairKernelL, List.map_cons, List.prod_cons] at h ih
    rw [Matrix.mul_apply] at h
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hg, hk⟩ := mul_ne_zero_iff.mp hm
    obtain ⟨g1, g2⟩ := pairGate_support e s t m hg
    obtain ⟨k1, k2⟩ := ih m.1 m.2 hk
    refine ⟨fun x => (g1 x).trans (k1 x), fun e' he' x hx => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact g2 x hx
    · exact k2 e' he' x (fun h' => hx ((g1 x).mpr h'))

/-- Off the diagonal the pair kernel vanishes once every site is touched. -/
theorem pairKernelL_eq_zero (l : List (Edge n)) (htouch : ∀ x, ∃ e ∈ l, e.1.1 = x ∨ e.1.2 = x)
    {s t : PString n q} (hst : s ≠ t) (p : PString n q × PString n q) : pairKernelL l (s, t) p = 0 := by
  by_contra h
  obtain ⟨-, h2⟩ := pairKernelL_support l s t p h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hst
  obtain ⟨e, he, hex⟩ := htouch x
  rcases hex with h' | h'
  · exact (h2 e he x hx).1 h'.symm
  · exact (h2 e he x hx).2 h'.symm

/-! ## Lemma 2 -/

theorem circuitKernel_eq (L : ℕ) (S : Fin L → Edge n) :
    circuitKernel (q := q) S = (((List.ofFn S).reverse).map fun e => gateKernel (q := q) e).prod := by
  unfold circuitKernel
  rw [List.map_reverse, List.map_ofFn]
  rfl

theorem circuitKernel_rev_eq (L : ℕ) (S : Fin L → Edge n) :
    circuitKernel (q := q) (rev S) = ((List.ofFn S).map fun e => gateKernel (q := q) e).prod := by
  unfold circuitKernel rev
  rw [List.map_ofFn]
  simp only [Function.comp_apply]
  rw [ofFn_comp_rev' (fun k => gateKernel (q := q) (S k)), List.reverse_reverse]
  rfl

theorem touch_ofFn {L : ℕ} {S : Fin L → Edge n} (hS : EveryTouched S) :
    ∀ x, ∃ e ∈ List.ofFn S, e.1.1 = x ∨ e.1.2 = x := by
  intro x
  obtain ⟨k, hk⟩ := hS x
  exact ⟨S k, List.mem_ofFn.mpr ⟨k, rfl⟩, hk⟩

/-- Collapse a sum against a pair kernel that is diagonal. -/
theorem sum_diag {K : Matrix (PString n q × PString n q) (PString n q × PString n q) ℝ}
    {G : Matrix (PString n q) (PString n q) ℝ} (s : PString n q)
    (hK : ∀ p, K (s, s) p = if p.1 = p.2 then G s p.1 else 0) (X : Matrix (Reg n q) (Reg n q) ℂ) :
    ∑ p : PString n q × PString n q, ((K (s, s) p : ℝ) : ℂ) • (pauli p.1 * X * (pauli p.2)ᴴ) =
      ∑ s', ((G s s' : ℝ) : ℂ) • (pauli s' * X * (pauli s')ᴴ) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [hK]
  · intro b _ hb
    simp [hK, Ne.symm hb]
  · simp

/-- **Lemma 2** (`StrongDesign.CircuitPauliTwirl`). -/
theorem circuitPauliTwirl : CircuitPauliTwirl := by
  intro n q _ hq L S hS s t X
  constructor
  · rw [circ_twirl_conj hq L S s t X]
    split_ifs with hst
    · subst hst
      rw [circuitKernel_eq]
      exact sum_diag s (fun p => pairKernelL_diag _ s p) X
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [show pairKernel S (s, t) p = 0 from pairKernelL_eq_zero _ (fun x => by
        obtain ⟨e, he, h⟩ := touch_ofFn hS x
        exact ⟨e, List.mem_reverse.mpr he, h⟩) hst p]
      simp
  · rw [circ_twirl_cj hq L S s t X]
    split_ifs with hst
    · subst hst
      rw [circuitKernel_rev_eq]
      exact sum_diag s (fun p => pairKernelL_diag _ s p) X
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [show pairKernelRev S (s, t) p = 0 from pairKernelL_eq_zero _ (touch_ofFn hS) hst p]
      simp

end StrongDesign
