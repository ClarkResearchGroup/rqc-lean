import Designs.Model.TwoQueries.CircuitTwirl
import Designs.TwoCopies.VoterReduction.MixedUnitary
import Designs.TwoCopies.Criteria.ScheduleAverages

/-!
# The influence is the voter influence

For an operator `a` on one site that is not a multiple of the identity, the influence of a random schedule equals
the hitting probability of the biased voter model; in particular it does not depend on `a`.

The proof follows the squared norm of the partial average `avgOn D A` of the evolved operator, which replaces
every site of `D` by its normalized trace. Averaging one Haar gate that has exactly one end in `D` gives
`p` times the value at `D` with both ends added plus `1 - p` times the value at `D` with both ends removed,
where `p = q² / (q² + 1)`. A gate with zero or two ends in `D` changes nothing. These are the voter dynamics.

Main results:

* `integral_hsSq_avgOn_gate`: the one-gate recursion.
* `integral_hsSq_avgOn_circuit`: the circuit average is the voter expectation from `D`, in firing order.
* `RandomSchedule.influence_eq_voterInfluence`: `X.influence a x y = X.voterInfluence q x y`.
* `influenceIndependent`: the statement `InfluenceIndependent`.
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## The average over the sites of a set -/

/-- Every site of `D` is replaced by its normalized trace. -/
def avgOn (D : Finset (Fin n)) (A : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun i j =>
    if ∀ k ∈ D, i k = j k then (∑ z, A (D.piecewise z i) (D.piecewise z j)) / (Fintype.card (Reg n q) : ℂ) else 0

private theorem sum_update (y : Fin n) (f : Reg n q → ℂ) :
    ∑ x : Reg n q, ∑ c, f (Function.update x y c) = (q : ℂ) * ∑ x, f x := by
  have h : ∑ p : Reg n q × Fin q, f (Function.update p.1 y p.2) = ∑ p : Reg n q × Fin q, f p.1 := by
    let σ : Reg n q × Fin q → Reg n q × Fin q := fun p => (Function.update p.1 y p.2, p.1 y)
    have hσ : Function.Involutive σ := fun p => by simp [σ]
    exact Equiv.sum_comp hσ.toPerm (fun p : Reg n q × Fin q => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h, Finset.mul_sum]
  simp

private theorem sum_upd (e : Edge n) (f : Reg n q → ℂ) :
    ∑ x : Reg n q, ∑ a, f (upd e x a) = (q : ℂ) ^ 2 * ∑ x, f x := by
  have h : ∑ p : Reg n q × (Fin q × Fin q), f (upd e p.1 p.2) =
      ∑ p : Reg n q × (Fin q × Fin q), f p.1 := by
    let σ : Reg n q × (Fin q × Fin q) → Reg n q × (Fin q × Fin q) :=
      fun p => (upd e p.1 p.2, (p.1 e.1.1, p.1 e.1.2))
    have hσ : Function.Involutive σ := fun p => by simp [σ]
    exact Equiv.sum_comp hσ.toPerm (fun p : Reg n q × (Fin q × Fin q) => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h, Finset.mul_sum]
  simp [sq]

private theorem avgOn_singleton [NeZero q] (y : Fin n) (A : Matrix (Reg n q) (Reg n q) ℂ) :
    avgOn {y} A = siteAvg y A := by
  ext i j
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hc : (Fintype.card (Reg n q) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [avgOn, siteAvg, Matrix.of_apply, Finset.mem_singleton, forall_eq, Finset.piecewise_singleton]
  refine if_congr Iff.rfl ?_ rfl
  have h := sum_update y (fun z : Reg n q => A (Function.update i y (z y)) (Function.update j y (z y)))
  simp only [Function.update_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [div_eq_div_iff hc hq, mul_comm _ (q : ℂ), ← h, mul_comm]

private theorem avgOn_union {D D' : Finset (Fin n)} [NeZero q] (hd : Disjoint D D')
    (A : Matrix (Reg n q) (Reg n q) ℂ) : avgOn D (avgOn D' A) = avgOn (D ∪ D') A := by
  ext i j
  have hc : (Fintype.card (Reg n q) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hoff : ∀ k ∈ D', k ∉ D := fun k hk h => Finset.disjoint_left.1 hd h hk
  have hcond : ∀ z : Reg n q, (∀ k ∈ D', D.piecewise z i k = D.piecewise z j k) ↔ ∀ k ∈ D', i k = j k := by
    intro z
    refine forall₂_congr fun k hk => ?_
    simp [Finset.piecewise_eq_of_notMem, hoff k hk]
  simp only [avgOn, Matrix.of_apply, Finset.mem_union, or_imp, forall_and, hcond]
  by_cases h1 : ∀ k ∈ D, i k = j k
  swap
  · simp [h1]
  by_cases h2 : ∀ k ∈ D', i k = j k
  swap
  · simp [h2]
  rw [ite_eq_left h1, ite_eq_left (And.intro h1 h2)]
  simp only [ite_eq_left h2]
  congr 1
  rw [← Finset.sum_div, div_eq_iff hc]
  have hmix : ∀ (z w x : Reg n q), D'.piecewise w (D.piecewise z x) =
      (D ∪ D').piecewise (D'.piecewise w z) x := by
    intro z w x
    funext k
    by_cases hk' : k ∈ D'
    · simp [hk']
    by_cases hk : k ∈ D
    · simp [hk, hk']
    simp [hk, hk']
  simp only [hmix]
  let F : Reg n q → ℂ := fun t => A ((D ∪ D').piecewise t i) ((D ∪ D').piecewise t j)
  show ∑ z : Reg n q, ∑ w : Reg n q, F (D'.piecewise w z) = (∑ t, F t) * (Fintype.card (Reg n q) : ℂ)
  have h : ∑ p : Reg n q × Reg n q, F (D'.piecewise p.2 p.1) = ∑ p : Reg n q × Reg n q, F p.1 := by
    let σ : Reg n q × Reg n q → Reg n q × Reg n q :=
      fun p => (D'.piecewise p.2 p.1, D'.piecewise p.1 p.2)
    have hσ : Function.Involutive σ := fun p => by
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
        by_cases hk : k ∈ D' <;> simp [σ, hk]
    exact Equiv.sum_comp hσ.toPerm (fun p : Reg n q × Reg n q => F p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_comm]

/-- Averaging over sites outside a gate commutes with conjugation by the gate. -/
private theorem avgOn_conj_gate {D : Finset (Fin n)} {e : Edge n} (h1 : e.1.1 ∉ D) (h2 : e.1.2 ∉ D)
    (u : M2 q) (A : Matrix (Reg n q) (Reg n q) ℂ) :
    avgOn D ((embedGate e u)ᴴ * A * embedGate e u) = (embedGate e u)ᴴ * avgOn D A * embedGate e u := by
  have key : ∀ (B : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q),
      ((embedGate e u)ᴴ * B * embedGate e u) x y =
        (uᴴ * blkE (e := e) x y B * u) (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) := by
    intro B x y
    have h := embedGate_mul_mul_apply (e := e) uᴴ uᴴ B x y
    rwa [← conjTranspose_embedGate, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h
  have hupd : ∀ (z x : Reg n q) (a : Fin q × Fin q),
      D.piecewise z (upd e x a) = upd e (D.piecewise z x) a := by
    intro z x a
    funext k
    by_cases hi : k = e.1.1
    · subst hi; simp [h1]
    by_cases hj : k = e.1.2
    · subst hj; simp [h2]
    by_cases hk : k ∈ D <;> simp [hk, upd_off _ _ hi hj]
  have hoff : ∀ (x : Reg n q) (a : Fin q × Fin q), ∀ k ∈ D, upd e x a k = x k := fun x a k hk =>
    upd_off x a (fun h => h1 (h ▸ hk)) (fun h => h2 (h ▸ hk))
  ext x y
  have hb : blkE (e := e) x y (avgOn D A) =
      if ∀ k ∈ D, x k = y k then
        (Fintype.card (Reg n q) : ℂ)⁻¹ • ∑ z, blkE (e := e) (D.piecewise z x) (D.piecewise z y) A
      else 0 := by
    ext a b
    have hcond : (∀ k ∈ D, upd e x a k = upd e y b k) ↔ ∀ k ∈ D, x k = y k :=
      forall₂_congr fun k hk => by rw [hoff x a k hk, hoff y b k hk]
    simp only [blkE, avgOn, Matrix.of_apply, hcond, hupd]
    split_ifs
    · simp [Matrix.sum_apply, div_eq_inv_mul]
    · simp
  have hkeep : ∀ z w : Reg n q, ((D.piecewise z w) e.1.1, (D.piecewise z w) e.1.2) = (w e.1.1, w e.1.2) := by
    intro z w
    simp [h1, h2]
  rw [key, hb]
  by_cases h : ∀ k ∈ D, x k = y k
  · rw [ite_eq_left h]
    simp only [avgOn, Matrix.of_apply, ite_eq_left h, key, hkeep]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, div_eq_inv_mul]
  · rw [ite_eq_right h]
    simp only [avgOn, Matrix.of_apply, ite_eq_right h, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]

/-! ## Squared norms -/

private theorem ofReal_hsSq (A : Matrix (Reg n q) (Reg n q) ℂ) : (hsSq A : ℂ) = (Aᴴ * A).trace := by
  simp only [hsSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem hsSq_conj_gate (e : Edge n) (u : UG (Fin q × Fin q)) (A : Matrix (Reg n q) (Reg n q) ℂ) :
    hsSq ((embedGate e (u : M2 q))ᴴ * A * embedGate e (u : M2 q)) = hsSq A := by
  have hu := Mixed.embedGate_mem_unitary (e := e) u.2
  have h2 : embedGate (n := n) e (u : M2 q) * (embedGate e (u : M2 q))ᴴ = 1 := Unitary.mul_star_self_of_mem hu
  apply Complex.ofReal_injective
  rw [ofReal_hsSq, ofReal_hsSq]
  generalize embedGate (n := n) e (u : M2 q) = G at h2 ⊢
  have h : (Gᴴ * A * G)ᴴ * (Gᴴ * A * G) = Gᴴ * (Aᴴ * A) * G := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G Gᴴ, h2, Matrix.one_mul]
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- The squared norm as a sum over the two-site blocks of an edge. -/
private theorem hsSq_blocks (e : Edge n) (X : Matrix (Reg n q) (Reg n q) ℂ) :
    ((q : ℝ) ^ 2) ^ 2 * hsSq X = ∑ x : Reg n q, ∑ y : Reg n q, ∑ a, ∑ b, ‖blkE (e := e) x y X a b‖ ^ 2 := by
  have hr : ∀ f : Reg n q → ℝ, ∑ x : Reg n q, ∑ a, f (upd e x a) = (q : ℝ) ^ 2 * ∑ x, f x := by
    intro f
    apply Complex.ofReal_injective
    push_cast
    exact sum_upd e (fun x => (f x : ℂ))
  have h : ∀ x : Reg n q, ∑ y : Reg n q, ∑ a, ∑ b, ‖blkE (e := e) x y X a b‖ ^ 2 =
      (q : ℝ) ^ 2 * ∑ a, ∑ y, ‖X (upd e x a) y‖ ^ 2 := by
    intro x
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact hr (fun y => ‖X (upd e x a) y‖ ^ 2)
  simp only [h]
  rw [← Finset.mul_sum, hr (fun x => ∑ y, ‖X x y‖ ^ 2), hsSq]
  ring

/-! ## The two-site second moment -/

private theorem continuous_sandwich (M : M2 q) :
    Continuous fun u : UG (Fin q × Fin q) => (u : M2 q)ᴴ * M * (u : M2 q) :=
  (continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_subtype_val

/-- The Haar average of the squared norm of a partial trace of `u† M u`. Here `f c a` puts the traced label
`c` and the kept label `a` into the two tensor factors. -/
private theorem integral_ptrace_sq (hq : 2 ≤ q) (f : Fin q → Fin q → Fin q × Fin q)
    (hf : ∀ c a c' a', f c a = f c' a' ↔ c = c' ∧ a = a') (M : M2 q) :
    ∫ u : UG (Fin q × Fin q), ∑ a, ∑ a', ‖∑ c, ((u : M2 q)ᴴ * M * (u : M2 q)) (f c a) (f c a')‖ ^ 2
        ∂haar (Fin q × Fin q) =
      (q : ℝ) / ((q : ℝ) ^ 2 + 1) * (‖M.trace‖ ^ 2 + ∑ p, ∑ r, ‖M p r‖ ^ 2) := by
  have hd : 2 ≤ Fintype.card (Fin q × Fin q) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, haar_eq_haarι,
    ← integral_inv_eq_self (fun u : UG (Fin q × Fin q) =>
      ((∑ a, ∑ a', ‖∑ c, ((u : M2 q)ᴴ * M * (u : M2 q)) (f c a) (f c a')‖ ^ 2 : ℝ) : ℂ))
      (Rqc.haarι (Fin q × Fin q))]
  have hpt : ∀ u : UG (Fin q × Fin q),
      ((∑ a, ∑ a', ‖∑ c, (((u⁻¹ : UG (Fin q × Fin q)) : M2 q)ᴴ * M * ((u⁻¹ : UG (Fin q × Fin q)) : M2 q))
        (f c a) (f c a')‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ a', ∑ c, ∑ c', (Rqc.cjι u M ⊗ₖ Rqc.cjι u Mᴴ) (f c a, f c' a') (f c a', f c' a) := by
    intro u
    have hinv : ((u⁻¹ : UG (Fin q × Fin q)) : M2 q) = (u : M2 q)ᴴ := rfl
    have hcj : ∀ N : M2 q, (u : M2 q) * N * (u : M2 q)ᴴ = Rqc.cjι u N := fun _ => rfl
    simp only [hinv, conjTranspose_conjTranspose, hcj]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    have hstar : ∀ c, star (Rqc.cjι u M (f c a) (f c a')) = Rqc.cjι u Mᴴ (f c a') (f c a) := by
      intro c
      have h : (Rqc.cjι u M)ᴴ = Rqc.cjι u Mᴴ := by
        simp only [Rqc.cjι, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← h, conjTranspose_apply]
    rw [← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul_sum]
    simp only [hstar, Matrix.kroneckerMap_apply]
  have hint : ∀ p r, Integrable (fun u => (Rqc.cjι u M ⊗ₖ Rqc.cjι u Mᴴ) p r) (Rqc.haarι (Fin q × Fin q)) :=
    fun p r => Rqc.integrable_of_continuous _ ((Rqc.continuous_kron M Mᴴ).matrix_elem p r)
  have htw : ∀ p r, ∫ u, (Rqc.cjι u M ⊗ₖ Rqc.cjι u Mᴴ) p r ∂(Rqc.haarι (Fin q × Fin q)) =
      Rqc.twirl2gι (Fin q × Fin q) M Mᴴ p r := fun _ _ => rfl
  simp only [hpt]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ =>
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ => hint _ _]
  have hsum : ∀ a, ∫ u, ∑ a', ∑ c, ∑ c', (Rqc.cjι u M ⊗ₖ Rqc.cjι u Mᴴ) (f c a, f c' a') (f c a', f c' a)
        ∂(Rqc.haarι (Fin q × Fin q)) =
      ∑ a', ∑ c, ∑ c', Rqc.twirl2gι (Fin q × Fin q) M Mᴴ (f c a, f c' a') (f c a', f c' a) := by
    intro a
    rw [integral_finsetSum _ fun a' _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ => hint _ _]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ => hint _ _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun c' _ => hint _ _]
    exact Finset.sum_congr rfl fun c' _ => htw _ _
  simp only [hsum, Rqc.twirl2gι_eq M Mᴴ hd]
  have h1 : ∀ a a' c c', (1 : Matrix _ _ ℂ) (f c a, f c' a') (f c a', f c' a) = if a = a' then 1 else 0 := by
    intro a a' c c'
    rw [Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, hf, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  have h2 : ∀ a a' c c', Rqc.swapOp (ι := Fin q × Fin q) (f c a, f c' a') (f c a', f c' a) =
      if c = c' then 1 else 0 := by
    intro a a' c c'
    simp only [Rqc.swapOp, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    simp only [hf, and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, h1, h2, smul_eq_mul, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htr : Mᴴ.trace = star M.trace := Matrix.trace_conjTranspose M
  have hfr : (M * Mᴴ).trace = ((∑ p, ∑ r, ‖M p r‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
  have htt : M.trace * star M.trace = ((‖M.trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  rw [htr, hfr, htt]
  have hc : (Fintype.card (Fin q × Fin q) : ℂ) = (q : ℂ) ^ 2 := by simp [sq]
  rw [hc]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hqm : ((q : ℂ) ^ 2) ^ 2 - 1 ≠ 0 := by
    have : (1 : ℕ) < (q ^ 2) ^ 2 := Nat.one_lt_pow two_ne_zero (Nat.one_lt_pow two_ne_zero (by omega))
    rw [sub_ne_zero]
    exact_mod_cast this.ne'
  have hqp : (q : ℂ) ^ 2 + 1 ≠ 0 := by
    have : q ^ 2 + 1 ≠ 0 := by positivity
    exact_mod_cast this
  have hqm' : (-1 + (q : ℂ) ^ 4) ≠ 0 := by
    have h : (-1 + (q : ℂ) ^ 4) = ((q : ℂ) ^ 2) ^ 2 - 1 := by ring
    rwa [h]
  push_cast
  field_simp
  ring_nf
  field_simp
  ring

/-! ## One gate with exactly one end in the set -/

/-- The one-gate average of `‖E_k (G† B G)‖²` for one end `k` of the gate. The labels `f c a` of the block put
`c` on the site `k`. -/
private theorem integral_hsSq_siteAvg_gate [NeZero q] (hq : 2 ≤ q) (e : Edge n) (k : Fin n)
    (f : Fin q → Fin q → Fin q × Fin q) (g : Fin q × Fin q → Fin q × Fin q)
    (hf : ∀ c a c' a', f c a = f c' a' ↔ c = c' ∧ a = a') (hg : ∀ c a, g (c, a) = f c a)
    (hgs : Function.Bijective g)
    (hupd : ∀ (x : Reg n q) (c c' a : Fin q), Function.update (upd e x (f c a)) k c' = upd e x (f c' a))
    (hk : ∀ (x : Reg n q) (c a : Fin q), upd e x (f c a) k = c)
    (B : Matrix (Reg n q) (Reg n q) ℂ)
    (hE : ∀ x y : Reg n q, ∀ a b, blkE (e := e) x y (avgOn {e.1.1, e.1.2} B) a b =
      if a = b then (blkE (e := e) x y B).trace / (q : ℂ) ^ 2 else 0) :
    ∫ u : UG (Fin q × Fin q), hsSq (siteAvg k ((embedGate e (u : M2 q))ᴴ * B * embedGate e (u : M2 q)))
        ∂haar (Fin q × Fin q) =
      coefP q * hsSq (avgOn {e.1.1, e.1.2} B) + (1 - coefP q) * hsSq B := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hqp : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  set N : ℝ := ((q : ℝ) ^ 2) ^ 2 with hN
  have hN0 : N ≠ 0 := by positivity
  have hpair : ∀ F : Fin q × Fin q → ℝ, ∑ p, F p = ∑ c, ∑ a, F (f c a) := by
    intro F
    rw [← (Equiv.ofBijective g hgs).sum_comp F, Fintype.sum_prod_type]
    simp only [Equiv.ofBijective_apply, hg]
  have hblk : ∀ (u : UG (Fin q × Fin q)) (x y : Reg n q),
      ∑ a, ∑ b, ‖blkE (e := e) x y (siteAvg k ((embedGate e (u : M2 q))ᴴ * B * embedGate e (u : M2 q))) a b‖ ^ 2 =
        (q : ℝ)⁻¹ * ∑ a, ∑ a', ‖∑ c, ((u : M2 q)ᴴ * blkE (e := e) x y B * (u : M2 q)) (f c a) (f c a')‖ ^ 2 := by
    intro u x y
    set M' := (u : M2 q)ᴴ * blkE (e := e) x y B * (u : M2 q) with hM'
    have hG : ∀ a b : Fin q × Fin q,
        ((embedGate e (u : M2 q))ᴴ * B * embedGate e (u : M2 q)) (upd e x a) (upd e y b) = M' a b := by
      intro a b
      have h := embedGate_mul_mul_apply (e := e) (u : M2 q)ᴴ (u : M2 q)ᴴ B (upd e x a) (upd e y b)
      rw [← conjTranspose_embedGate, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h
      have hb : blkE (e := e) (upd e x a) (upd e y b) B = blkE (e := e) x y B := by
        ext c d
        simp only [blkE, Matrix.of_apply, upd_upd]
      rw [h, hb, ← hM']
      simp only [upd_fst, upd_snd, Prod.mk.eta]
    have hval : ∀ c a c' a', blkE (e := e) x y
          (siteAvg k ((embedGate e (u : M2 q))ᴴ * B * embedGate e (u : M2 q))) (f c a) (f c' a') =
        if c = c' then (∑ d, M' (f d a) (f d a')) / (q : ℂ) else 0 := by
      intro c a c' a'
      simp only [blkE, siteAvg, Matrix.of_apply, hk, hupd, hG]
    rw [hpair]
    simp only [hpair (fun b => ‖blkE (e := e) x y _ _ b‖ ^ 2), hval]
    have hsq : ∀ (c c' a a' : Fin q),
        ‖(if c = c' then (∑ d, M' (f d a) (f d a')) / (q : ℂ) else 0)‖ ^ 2 =
          if c = c' then ‖∑ d, M' (f d a) (f d a')‖ ^ 2 / (q : ℝ) ^ 2 else 0 := by
      intro c c' a a'
      split_ifs
      · rw [norm_div, div_pow, Complex.norm_natCast]
      · simp
    simp only [hsq, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [← Finset.sum_div]
    field_simp
  have hEblk : ∀ x y : Reg n q, ∑ a, ∑ b, ‖blkE (e := e) x y (avgOn {e.1.1, e.1.2} B) a b‖ ^ 2 =
      ‖(blkE (e := e) x y B).trace‖ ^ 2 / (q : ℝ) ^ 2 := by
    intro x y
    have hsq : ∀ a b : Fin q × Fin q,
        ‖(if a = b then (blkE (e := e) x y B).trace / (q : ℂ) ^ 2 else 0)‖ ^ 2 =
          if a = b then ‖(blkE (e := e) x y B).trace‖ ^ 2 / N else 0 := by
      intro a b
      split_ifs
      · rw [norm_div, div_pow, norm_pow, Complex.norm_natCast]
      · simp
    simp only [hE, hsq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, hN]
    push_cast
    field_simp
  have hcont : ∀ x y : Reg n q, Continuous fun u : UG (Fin q × Fin q) =>
      ∑ a, ∑ a', ‖∑ c, ((u : M2 q)ᴴ * blkE (e := e) x y B * (u : M2 q)) (f c a) (f c a')‖ ^ 2 :=
    fun x y => continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun a' _ =>
      (continuous_finsetSum _ fun c _ => (continuous_sandwich _).matrix_elem _ _).norm.pow 2
  have hint : ∀ x y : Reg n q, Integrable (fun u : UG (Fin q × Fin q) => (q : ℝ)⁻¹ *
      ∑ a, ∑ a', ‖∑ c, ((u : M2 q)ᴴ * blkE (e := e) x y B * (u : M2 q)) (f c a) (f c a')‖ ^ 2)
      (haar (Fin q × Fin q)) :=
    fun x y => integrable_haar_of_continuous (continuous_const.mul (hcont x y))
  apply mul_left_cancel₀ hN0
  rw [mul_add, mul_left_comm N, mul_left_comm N, ← integral_const_mul]
  simp only [hN, hsSq_blocks e, hblk]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y]
  simp only [Finset.mul_sum (s := (Finset.univ : Finset (Reg n q))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hint x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_ptrace_sq hq f hf, hEblk, coefP]
  field_simp
  ring

/-- The two-site blocks of the average over both ends of a gate. -/
private theorem blkE_avgOn_edge [NeZero q] (e : Edge n) (B : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q)
    (a b : Fin q × Fin q) :
    blkE (e := e) x y (avgOn {e.1.1, e.1.2} B) a b =
      if a = b then (blkE (e := e) x y B).trace / (q : ℂ) ^ 2 else 0 := by
  have hu1 : ∀ (z : Reg n q) (c : Fin q × Fin q) (d : Fin q),
      Function.update (upd e z c) e.1.1 d = upd e z (d, c.2) := by
    intro z c d
    funext k
    by_cases hi : k = e.1.1
    · subst hi; simp
    by_cases hj : k = e.1.2
    · subst hj; simp [Function.update_of_ne hi]
    rw [Function.update_of_ne hi, upd_off _ _ hi hj, upd_off _ _ hi hj]
  have hu2 : ∀ (z : Reg n q) (c : Fin q × Fin q) (d : Fin q),
      Function.update (upd e z c) e.1.2 d = upd e z (c.1, d) := by
    intro z c d
    funext k
    by_cases hj : k = e.1.2
    · subst hj; simp
    by_cases hi : k = e.1.1
    · subst hi; simp [Function.update_of_ne hj]
    rw [Function.update_of_ne hj, upd_off _ _ hi hj, upd_off _ _ hi hj]
  have h : avgOn {e.1.1, e.1.2} B = siteAvg e.1.1 (siteAvg e.1.2 B) := by
    rw [← avgOn_singleton, ← avgOn_singleton, avgOn_union (Finset.disjoint_singleton.2 e.2),
      ← Finset.insert_eq]
  rw [h]
  simp only [blkE, siteAvg, Matrix.of_apply, upd_fst, upd_snd, hu1, hu2, Matrix.trace, Matrix.diag,
    Fintype.sum_prod_type, Prod.ext_iff, ite_and]
  split_ifs with h1 h2
  · rw [← Finset.sum_div, div_div, sq]
  · simp
  · rfl

private theorem integral_hsSq_siteAvg_fst [NeZero q] (hq : 2 ≤ q) (e : Edge n)
    (B : Matrix (Reg n q) (Reg n q) ℂ) :
    ∫ u : UG (Fin q × Fin q), hsSq (siteAvg e.1.1 ((embedGate e (u : M2 q))ᴴ * B * embedGate e (u : M2 q)))
        ∂haar (Fin q × Fin q) =
      coefP q * hsSq (avgOn {e.1.1, e.1.2} B) + (1 - coefP q) * hsSq B := by
  refine integral_hsSq_siteAvg_gate hq e e.1.1 (fun c a => (c, a)) id (fun _ _ _ _ => Prod.ext_iff)
    (fun _ _ => rfl) Function.bijective_id ?_ (fun _ _ _ => upd_fst _ _) B (blkE_avgOn_edge e B)
  intro x c c' a
  funext k
  by_cases hi : k = e.1.1
  · subst hi; simp
  by_cases hj : k = e.1.2
  · subst hj; simp [Function.update_of_ne hi]
  rw [Function.update_of_ne hi, upd_off _ _ hi hj, upd_off _ _ hi hj]

private theorem integral_hsSq_siteAvg_snd [NeZero q] (hq : 2 ≤ q) (e : Edge n)
    (B : Matrix (Reg n q) (Reg n q) ℂ) :
    ∫ u : UG (Fin q × Fin q), hsSq (siteAvg e.1.2 ((embedGate e (u : M2 q))ᴴ * B * embedGate e (u : M2 q)))
        ∂haar (Fin q × Fin q) =
      coefP q * hsSq (avgOn {e.1.1, e.1.2} B) + (1 - coefP q) * hsSq B := by
  refine integral_hsSq_siteAvg_gate hq e e.1.2 (fun c a => (a, c)) Prod.swap
    (fun _ _ _ _ => by rw [Prod.ext_iff, and_comm]) (fun _ _ => rfl) Prod.swap_bijective ?_
    (fun _ _ _ => upd_snd _ _) B (blkE_avgOn_edge e B)
  intro x c c' a
  funext k
  by_cases hj : k = e.1.2
  · subst hj; simp
  by_cases hi : k = e.1.1
  · subst hi; simp [Function.update_of_ne hj]
  rw [Function.update_of_ne hj, upd_off _ _ hi hj, upd_off _ _ hi hj]

/-- **The one-gate recursion.** A Haar gate acts on `D ↦ ‖E_D A‖²` as one step of the voter model. -/
theorem integral_hsSq_avgOn_gate [NeZero q] (hq : 2 ≤ q) (e : Edge n) (D : Finset (Fin n))
    (A : Matrix (Reg n q) (Reg n q) ℂ) :
    ∫ u : UG (Fin q × Fin q), hsSq (avgOn D ((embedGate e (u : M2 q))ᴴ * A * embedGate e (u : M2 q)))
        ∂haar (Fin q × Fin q) =
      coefP q * hsSq (avgOn (Coins.step D e true) A) + (1 - coefP q) * hsSq (avgOn (Coins.step D e false) A) := by
  by_cases hc : IsConflict D e
  swap
  · have hpt : ∀ u : UG (Fin q × Fin q),
        hsSq (avgOn D ((embedGate e (u : M2 q))ᴴ * A * embedGate e (u : M2 q))) = hsSq (avgOn D A) := by
      intro u
      by_cases h1 : e.1.1 ∈ D
      swap
      · have h2 : e.1.2 ∉ D := fun h2 => hc (Or.inr ⟨h1, h2⟩)
        rw [avgOn_conj_gate h1 h2, hsSq_conj_gate]
      have h2 : e.1.2 ∈ D := by
        by_contra h2
        exact hc (Or.inl ⟨h1, h2⟩)
      set D' := (D.erase e.1.1).erase e.1.2 with hD'
      have h1' : e.1.1 ∉ D' := by simp [hD']
      have h2' : e.1.2 ∉ D' := by simp [hD']
      have hdis : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) D' := by
        simp [h1', h2']
      have hD : D = {e.1.1, e.1.2} ∪ D' := by
        ext k
        simp only [hD', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · intro hk; by_cases a : k = e.1.1 <;> by_cases b : k = e.1.2 <;> simp [a, b, hk]
        · rintro ((rfl | rfl) | ⟨_, _, hk⟩) <;> assumption
      have key : ∀ B : Matrix (Reg n q) (Reg n q) ℂ,
          avgOn {e.1.1, e.1.2} ((embedGate e (u : M2 q))ᴴ * B * embedGate e (u : M2 q)) =
            avgOn {e.1.1, e.1.2} B := by
        intro B
        ext x y
        have hbl : blkE (e := e) x y ((embedGate e (u : M2 q))ᴴ * B * embedGate e (u : M2 q)) =
            (u : M2 q)ᴴ * blkE (e := e) x y B * (u : M2 q) := by
          ext a b
          have h := embedGate_mul_mul_apply (e := e) (u : M2 q)ᴴ (u : M2 q)ᴴ B (upd e x a) (upd e y b)
          rw [← conjTranspose_embedGate, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h
          have hb : blkE (e := e) (upd e x a) (upd e y b) B = blkE (e := e) x y B := by
            ext c d
            simp only [blkE, Matrix.of_apply, upd_upd]
          rw [blkE, Matrix.of_apply, h, hb]
          simp only [upd_fst, upd_snd, Prod.mk.eta]
        have htr : ((u : M2 q)ᴴ * blkE (e := e) x y B * (u : M2 q)).trace = (blkE (e := e) x y B).trace := by
          have h2 : (u : M2 q) * (u : M2 q)ᴴ = 1 := Unitary.mul_star_self_of_mem u.2
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]
        have h := blkE_avgOn_edge e ((embedGate e (u : M2 q))ᴴ * B * embedGate e (u : M2 q)) x y
          (x e.1.1, x e.1.2) (y e.1.1, y e.1.2)
        rw [hbl, htr, ← blkE_avgOn_edge e B x y] at h
        simpa only [blkE, Matrix.of_apply, upd_self] using h
      rw [hD, ← avgOn_union hdis, ← avgOn_union hdis, avgOn_conj_gate h1' h2', key]
    simp only [hpt, Coins.step_of_not_conflict hc]
    rw [integral_const, probReal_univ, one_smul]
    ring
  · rw [Coins.step_true hc, Coins.step_false hc]
    have main : ∀ k o : Fin n, k ∈ D → o ∉ D → ({k, o} : Finset (Fin n)) = {e.1.1, e.1.2} →
        (∀ B : Matrix (Reg n q) (Reg n q) ℂ,
          ∫ u : UG (Fin q × Fin q), hsSq (siteAvg k ((embedGate e (u : M2 q))ᴴ * B * embedGate e (u : M2 q)))
              ∂haar (Fin q × Fin q) =
            coefP q * hsSq (avgOn {e.1.1, e.1.2} B) + (1 - coefP q) * hsSq B) →
        ∫ u : UG (Fin q × Fin q), hsSq (avgOn D ((embedGate e (u : M2 q))ᴴ * A * embedGate e (u : M2 q)))
            ∂haar (Fin q × Fin q) =
          coefP q * hsSq (avgOn (insert e.1.1 (insert e.1.2 D)) A) +
            (1 - coefP q) * hsSq (avgOn ((D.erase e.1.1).erase e.1.2) A) := by
      intro k o hk ho hko hgate
      have hko' : k ≠ o := fun h => ho (h ▸ hk)
      set D' := D.erase k with hD'
      have hkD' : k ∉ D' := by simp [hD']
      have hoD' : o ∉ D' := fun h => ho (Finset.mem_of_mem_erase h)
      have hmem : ∀ j, j = e.1.1 ∨ j = e.1.2 ↔ j = k ∨ j = o := by
        intro j
        have h := Finset.ext_iff.1 hko j
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.symm
      have h1' : e.1.1 ∉ D' := by
        rcases (hmem e.1.1).1 (Or.inl rfl) with h | h <;> rw [h] <;> assumption
      have h2' : e.1.2 ∉ D' := by
        rcases (hmem e.1.2).1 (Or.inr rfl) with h | h <;> rw [h] <;> assumption
      have hdis : Disjoint ({k} : Finset (Fin n)) D' := Finset.disjoint_singleton_left.2 hkD'
      have hDk : D = {k} ∪ D' := by rw [← Finset.insert_eq, hD', Finset.insert_erase hk]
      have hpt : ∀ u : UG (Fin q × Fin q),
          avgOn D ((embedGate e (u : M2 q))ᴴ * A * embedGate e (u : M2 q)) =
            siteAvg k ((embedGate e (u : M2 q))ᴴ * avgOn D' A * embedGate e (u : M2 q)) := by
        intro u
        rw [hDk, ← avgOn_union hdis, avgOn_conj_gate h1' h2', avgOn_singleton]
      have hins : insert e.1.1 (insert e.1.2 D) = {e.1.1, e.1.2} ∪ D' := by
        rw [Finset.insert_union, ← Finset.insert_eq]
        ext j
        have h := hmem j
        simp only [Finset.mem_insert, hD', Finset.mem_erase]
        by_cases hjk : j = k
        · subst hjk
          simp only [true_or, iff_true] at h
          rcases h with h | h <;> simp [← h]
        · simp [hjk]
      have her : (D.erase e.1.1).erase e.1.2 = D' := by
        ext j
        have h := hmem j
        simp only [Finset.mem_erase, hD']
        constructor
        · rintro ⟨hj2, hj1, hj⟩
          refine ⟨fun hjk => ?_, hj⟩
          rcases h.2 (Or.inl hjk) with h | h
          · exact hj1 h
          · exact hj2 h
        · rintro ⟨hjk, hj⟩
          have hjo : j ≠ o := fun h => ho (h ▸ hj)
          have hne : ¬ (j = e.1.1 ∨ j = e.1.2) := fun hc' => (h.1 hc').elim hjk hjo
          exact ⟨fun h => hne (Or.inr h), fun h => hne (Or.inl h), hj⟩
      have hdis2 : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) D' := by
        simp [h1', h2']
      simp only [hpt]
      rw [hgate, hins, her, avgOn_union hdis2]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact main e.1.1 e.1.2 h1 h2 rfl (integral_hsSq_siteAvg_fst hq e)
    · exact main e.1.2 e.1.1 h2 h1 (Finset.pair_comm _ _) (integral_hsSq_siteAvg_snd hq e)

/-! ## Circuits -/

private theorem continuous_hsSq_avgOn {α : Type*} [TopologicalSpace α] (D : Finset (Fin n))
    {F : α → Matrix (Reg n q) (Reg n q) ℂ} (hF : Continuous F) : Continuous fun t => hsSq (avgOn D (F t)) := by
  have h : ∀ i j, Continuous fun t => avgOn D (F t) i j := by
    intro i j
    simp only [avgOn, Matrix.of_apply]
    split_ifs
    · exact (continuous_finsetSum _ fun z _ => hF.matrix_elem _ _).div_const _
    · exact continuous_const
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (h i j).norm.pow 2

/-- **The circuit average.** `E ‖E_D (U† O U)‖²` is the voter expectation of `‖E_{D'} O‖²` from `D`, with the
gates taken in firing order. -/
theorem integral_hsSq_avgOn_circuit [NeZero q] (hq : 2 ≤ q) (O : Matrix (Reg n q) (Reg n q) ℂ)
    (S : List (Edge n)) (D : Finset (Fin n)) :
    ∫ g, hsSq (avgOn D ((circuit S.get g)ᴴ * O * circuit S.get g)) ∂gateMeasure q S.length =
      Coins.ex q S D fun D' => hsSq (avgOn D' O) := by
  induction S generalizing D with
  | nil =>
    have h : ∀ g : Fin 0 → UG (Fin q × Fin q), circuit ([] : List (Edge n)).get g = 1 := fun g =>
      circuit_zero _ g
    simp only [h, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Coins.ex_nil]
    rw [integral_const, probReal_univ, one_smul]
  | cons e S ih =>
    have hcont : ∀ (D : Finset (Fin n)) {L : ℕ} (T : Fin L → Edge n), Continuous fun g =>
        hsSq (avgOn D ((circuit T g)ᴴ * O * circuit T g)) := fun D L T =>
      continuous_hsSq_avgOn D (((continuous_circuit T).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
        (continuous_circuit T))
    have hint : ∀ D : Finset (Fin n), Integrable (fun g =>
        hsSq (avgOn D ((circuit S.get g)ᴴ * O * circuit S.get g))) (gateMeasure q S.length) := fun D =>
      integrable_gate_of_continuous (hcont D S.get)
    have hstep : ∀ (g : Fin S.length → UG (Fin q × Fin q)) (u : UG (Fin q × Fin q)),
        (circuit (e :: S).get (Fin.cons u g))ᴴ * O * circuit (e :: S).get (Fin.cons u g) =
          (embedGate e (u : M2 q))ᴴ * ((circuit S.get g)ᴴ * O * circuit S.get g) * embedGate e (u : M2 q) := by
      intro g u
      have h : circuit (e :: S).get (Fin.cons u g) = circuit S.get g * embedGate e (u : M2 q) :=
        circuit_cons (e :: S).get g u
      simp only [h, conjTranspose_mul, Matrix.mul_assoc]
    have h := Rqc.integral_pi_cons (haar (Fin q × Fin q)) S.length
      (f := fun g => hsSq (avgOn D ((circuit (e :: S).get g)ᴴ * O * circuit (e :: S).get g)))
      (integrable_gate_of_continuous (hcont D (e :: S).get))
    refine h.trans ?_
    simp only [hstep, integral_hsSq_avgOn_gate hq]
    change ∫ g, _ ∂gateMeasure q S.length = _
    rw [integral_add ((hint _).const_mul _) ((hint _).const_mul _), integral_const_mul, integral_const_mul,
      ih, ih, Coins.ex_cons]

/-! ## The operator on one site -/

/-- The average over any set of sites does to `siteOp x a` what the average over `x` does, if the set contains
`x`, and nothing otherwise. -/
private theorem avgOn_siteOp [NeZero q] (x : Fin n) (a : Matrix (Fin q) (Fin q) ℂ) (D : Finset (Fin n)) :
    avgOn D (siteOp x a) = if x ∈ D then avgOn {x} (siteOp (n := n) x a) else siteOp x a := by
  have hc : (Fintype.card (Reg n q) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  split_ifs with hx
  swap
  · ext i j
    simp only [avgOn, Matrix.of_apply]
    split_ifs with h
    swap
    · rw [siteOp, Matrix.of_apply, ite_eq_right]
      intro h'
      exact h fun k hk => h' k fun hkx => hx (hkx ▸ hk)
    have hz : ∀ z : Reg n q, siteOp x a (D.piecewise z i) (D.piecewise z j) = siteOp x a i j := by
      intro z
      simp only [siteOp, Matrix.of_apply, Finset.piecewise_eq_of_notMem _ _ _ hx]
      refine if_congr (forall₂_congr fun k _ => ?_) rfl rfl
      by_cases hk : k ∈ D
      · simp [hk, h k hk]
      · simp [hk]
    simp only [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hc]
  · set c : ℂ := (∑ d, a d d) / q with hcdef
    have h1 : avgOn {x} (siteOp (n := n) x a) = c • 1 := by
      rw [avgOn_singleton]
      ext i j
      have hsame : ∀ d : Fin q, siteOp x a (Function.update i x d) (Function.update j x d) =
          if ∀ k, k ≠ x → i k = j k then a d d else 0 := by
        intro d
        simp only [siteOp, Matrix.of_apply, Function.update_self]
        refine if_congr (forall₂_congr fun k hk => ?_) rfl rfl
        rw [Function.update_of_ne hk, Function.update_of_ne hk]
      have hiff : i x = j x → ((∀ k, k ≠ x → i k = j k) ↔ i = j) := by
        intro hx'
        refine ⟨fun h => funext fun k => ?_, fun h k _ => by rw [h]⟩
        by_cases hk : k = x
        · rw [hk, hx']
        · exact h k hk
      simp only [siteAvg, Matrix.of_apply, hsame, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hx' : i x = j x
      · by_cases hij : i = j
        · simp [hij, hcdef]
        · simp [hx', hiff hx', hij]
      · have hij : i ≠ j := fun h => hx' (by rw [h])
        simp [hx', hij]
    have h2 : ∀ D' : Finset (Fin n), avgOn D' (c • (1 : Matrix (Reg n q) (Reg n q) ℂ)) = c • 1 := by
      intro D'
      ext i j
      simp only [avgOn, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hz : ∀ z : Reg n q, (∀ k ∈ D', i k = j k) → (D'.piecewise z i = D'.piecewise z j ↔ i = j) := by
        intro z h
        constructor
        · intro hp
          funext k
          by_cases hk : k ∈ D'
          · exact h k hk
          · simpa [hk] using congrFun hp k
        · rintro rfl; rfl
      split_ifs with h hij hij
      · simp only [hz _ h, ite_eq_left hij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [mul_div_cancel_left₀ _ hc]
      · simp [hz _ h, hij]
      · exact absurd (fun k _ => congrFun hij k) h
      · simp
    have hdis : Disjoint (D.erase x) ({x} : Finset (Fin n)) :=
      Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _)
    have hD : D = D.erase x ∪ {x} := by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hx]
    conv_lhs => rw [hD]
    rw [← avgOn_union hdis, h1, h2]

/-- Pythagoras for the average over one site. -/
private theorem hsSq_sub_siteAvg [NeZero q] (y : Fin n) (A : Matrix (Reg n q) (Reg n q) ℂ) :
    hsSq (A - siteAvg y A) = hsSq A - hsSq (siteAvg y A) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  set Y := siteAvg y A with hY
  let T : Reg n q → Reg n q → ℂ := fun i j => ∑ e, A (Function.update i y e) (Function.update j y e)
  have hval : ∀ (i j : Reg n q) (c d : Fin q),
      Y (Function.update i y c) (Function.update j y d) = if c = d then T i j / q else 0 := by
    intro i j c d
    simp only [hY, siteAvg, Matrix.of_apply, Function.update_self, Function.update_idem, T]
  have hsum : ∀ F : Reg n q → Reg n q → ℂ,
      ∑ i : Reg n q, ∑ j : Reg n q, ∑ c, ∑ d, F (Function.update i y c) (Function.update j y d) =
        (q : ℂ) * ((q : ℂ) * ∑ i, ∑ j, F i j) := by
    intro F
    have h1 : ∀ i : Reg n q, ∑ j : Reg n q, ∑ c, ∑ d, F (Function.update i y c) (Function.update j y d) =
        (q : ℂ) * ∑ c, ∑ j, F (Function.update i y c) j := by
      intro i
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => sum_update y (fun j => F (Function.update i y c) j)
    simp only [h1]
    rw [← Finset.mul_sum, sum_update y (fun i => ∑ j, F i j)]
  have hcross : ∑ i, ∑ j, star (Y i j) * A i j = ∑ i, ∑ j, star (Y i j) * Y i j := by
    apply mul_left_cancel₀ hq
    apply mul_left_cancel₀ hq
    rw [← hsum fun i j => star (Y i j) * A i j, ← hsum fun i j => star (Y i j) * Y i j]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hval, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change star (T i j / q) * T i j = (q : ℂ) * (star (T i j / q) * (T i j / q))
    field_simp
  have htr : ∀ M N : Matrix (Reg n q) (Reg n q) ℂ, (Mᴴ * N).trace = ∑ i, ∑ j, star (M i j) * N i j := by
    intro M N
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  have h1 : (Yᴴ * A).trace = (Yᴴ * Y).trace := by rw [htr, htr, hcross]
  have h2 : (Aᴴ * Y).trace = (Yᴴ * Y).trace := by
    have h := congrArg star h1
    rwa [← Matrix.trace_conjTranspose, ← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose] at h
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_hsSq, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, h1, h2]
  ring

private theorem hsSq_siteOp_sub_ne_zero [NeZero q] (x : Fin n) {a : Matrix (Fin q) (Fin q) ℂ} (ha : NotScalar a) :
    hsSq (siteOp (n := n) x a - siteAvg x (siteOp x a)) ≠ 0 := by
  intro h
  have h0 : ∀ i j : Reg n q, (siteOp x a - siteAvg x (siteOp x a)) i j = 0 := by
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _).1 h i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (Finset.mem_univ j)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 h2)
  apply ha ((∑ d, a d d) / q)
  ext α β
  let i0 : Reg n q := fun _ => 0
  have h := h0 (Function.update i0 x α) (Function.update i0 x β)
  have hop : ∀ α β : Fin q, siteOp x a (Function.update i0 x α) (Function.update i0 x β) = a α β := by
    intro α β
    rw [siteOp, Matrix.of_apply, ite_eq_left fun k hk => by simp [hk], Function.update_self, Function.update_self]
  rw [Matrix.sub_apply, sub_eq_zero, hop] at h
  rw [h]
  simp only [siteAvg, Matrix.of_apply, Function.update_self, Function.update_idem, hop, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-! ## The influence -/

/-- **The influence is the voter influence**, for every operator that is not a multiple of the identity. -/
theorem RandomSchedule.influence_eq_voterInfluence [NeZero q] (hq : 2 ≤ q) (X : RandomSchedule n)
    {a : Matrix (Fin q) (Fin q) ℂ} (ha : NotScalar a) (x y : Fin n) :
    X.influence a x y = X.voterInfluence q x y := by
  set O := siteOp (n := n) x a with hO
  set N := hsSq (O - siteAvg x O) with hN
  have hN0 : N ≠ 0 := hsSq_siteOp_sub_ne_zero x ha
  have hfix : ∀ S : List (Edge n),
      ∫ g, hsSq ((circuit S.get g)ᴴ * O * circuit S.get g -
          siteAvg y ((circuit S.get g)ᴴ * O * circuit S.get g)) ∂gateMeasure q S.length =
        N * Coins.ex q S {y} fun D => if x ∈ D then 1 else 0 := by
    intro S
    have hunit : ∀ g : Fin S.length → UG (Fin q × Fin q),
        hsSq ((circuit S.get g)ᴴ * O * circuit S.get g) = hsSq O := by
      intro g
      have h2 : circuit S.get g * (circuit S.get g)ᴴ = 1 :=
        Unitary.mul_star_self_of_mem (circuit_mem_unitary S.get g)
      apply Complex.ofReal_injective
      rw [ofReal_hsSq, ofReal_hsSq]
      generalize circuit S.get g = G at h2 ⊢
      have h : (Gᴴ * O * G)ᴴ * (Gᴴ * O * G) = Gᴴ * (Oᴴ * O) * G := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc G Gᴴ, h2, Matrix.one_mul]
      rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have hint : Integrable (fun g => hsSq (avgOn {y} ((circuit S.get g)ᴴ * O * circuit S.get g)))
        (gateMeasure q S.length) :=
      integrable_gate_of_continuous (continuous_hsSq_avgOn {y}
        (((continuous_circuit S.get).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
          (continuous_circuit S.get)))
    simp only [hsSq_sub_siteAvg, hunit]
    simp only [← avgOn_singleton y]
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
      integral_hsSq_avgOn_circuit hq]
    have hpt : ∀ D : Finset (Fin n), hsSq (avgOn D O) = hsSq O + (-N) * (if x ∈ D then 1 else 0) := by
      intro D
      rw [hO, avgOn_siteOp, ← hO]
      split_ifs
      · rw [avgOn_singleton, hN, hsSq_sub_siteAvg]
        ring
      · ring
    rw [Coins.ex_congr q S {y} hpt, Coins.ex_add, Coins.ex_const, Coins.ex_smul]
    ring
  unfold RandomSchedule.influence RandomSchedule.voterInfluence
  rw [← hO, ← hN]
  simp only [hfix]
  rw [RandomSchedule.mean_const_mul, mul_div_cancel_left₀ _ hN0]

/-- The influence does not depend on the operator. -/
theorem influenceIndependent : InfluenceIndependent := by
  intro n q _ hq X a b ha hb x y
  rw [X.influence_eq_voterInfluence hq ha, X.influence_eq_voterInfluence hq hb]

end StrongDesign
