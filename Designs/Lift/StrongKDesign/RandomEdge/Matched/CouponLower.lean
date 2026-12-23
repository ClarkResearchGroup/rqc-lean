import StrongKDesign.RandomEdge.Exp.Graph
import StrongKDesign.Sanity
import StrongKDesign.WeakLower.Test

/-!
# Coupon-collector lower bound for random edges at constant error

Paper: L2 of `Notes/wip/path/P_t2.md`. A one-copy test (sector `(1, 0)`, no reference): prepare `|0⟩`, apply `U`,
measure in the computational basis, outcome the string `x`. A site that no gate touched is still `0`. The statistic
is `f(x) = ∑_{i ∈ I} ([x_i = 0] − 1/q)`; it has mean `0` under Haar and mean `(1 − 1/q) E N` under the circuit, `N`
the number of untouched sites of `I`. Cauchy–Schwarz gives
`(E_P f − E_Q f)² ≤ 2 TV(P, Q) (E_P f² + E_Q f²)`, and the pair correlations of the untouched events are bounded by
products, so an error `≤ 1/4` forces `E N = O(√|I|)`.

## Main results

Here `E = reE G` and `T` gates are drawn from `reW G`; the error hypothesis is
`ParErrLe (iidLawW n q (reW G) T) 1 0 ε` with `ε ≤ 1/4`, and `q ≥ 2`. The constants do not depend on `q`.

* `coupon_moment`: the second-moment inequality for any probability vector `w` on the ordered pairs.
* `couponLower`: if every site of `F` has degree at most `d`, then `T ≥ (E / (8 d)) (log |F| − 6)`. No condition on
  `G` (`F` need not be independent and `d` may be large).
* `couponLower_maxDeg`: `T ≥ (E / (8 D)) (log n − 6)` for maximum degree at most `D`.
* `couponLower_all`: `T ≥ (n / 32) (log n − 7)` on every graph with an edge.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.Coupon

open StrongDesign StrongKDesign.WeakLower

variable {n q : ℕ}

/-! ## The test -/

section Quantum

variable [NeZero q]

/-- Input `|0⟩`, computational-basis measurement; the outcome is the measured string. -/
def basisTest (n q : ℕ) [NeZero q] : ParTest n q 1 0 Unit (Reg n q) where
  ρ := pure (0, ())
  ρ_psd := posSemidef_pure _
  ρ_trace := trace_pure _
  M x := diagonal fun a => if a.1.1 0 = x then 1 else 0
  M_psd x := PosSemidef.diagonal fun a => by
    simp only [Pi.zero_apply]
    split_ifs <;> simp
  M_sum := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h]

theorem parProb_basisTest (U : Matrix (Reg n q) (Reg n q) ℂ) (x : Reg n q) :
    parProb (basisTest n q) U x = nsq U x := by
  unfold parProb basisTest
  simp only
  rw [trace_diagonal_mul_pure, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Reg n q)) _
    (fun y => (if y = x then (1 : ℂ) else 0) * (U y 0 * star (U y 0)))]
  · rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    rw [nsq, ← Complex.ofReal_re (Complex.normSq (U x 0)), ← Complex.mul_conj]
    simp
  · intro v
    simp [parRep, kroneckerMap_apply, Equiv.funUnique]

/-! ## One gate -/

/-- Average of one gate: the output distribution becomes uniform on the two sites of the gate. -/
theorem integral_nsq_gate (e : Edge n) (V : Matrix (Reg n q) (Reg n q) ℂ) (x : Reg n q) :
    ∫ u : UG (Fin q × Fin q), nsq (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * V) x
      ∂haar (Fin q × Fin q) = 1 / (q : ℝ) ^ 2 * ∑ a, nsq V (upd e x a) := by
  set Y : Matrix (Reg n q) (Reg n q) ℂ := V * pure 0 * Vᴴ with hY
  have hent : ∀ (W : Matrix (Reg n q) (Reg n q) ℂ) (y : Reg n q),
      (W * pure 0 * Wᴴ : Matrix (Reg n q) (Reg n q) ℂ) y y = ((nsq W y : ℝ) : ℂ) := by
    intro W y
    rw [nsq, ← Complex.mul_conj, Matrix.mul_apply]
    simp [pure, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  set B := blkE (e := e) x x Y
  have h1 : ∀ u : UG (Fin q × Fin q),
      nsq (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * V) x =
        (Rqc.cjι u B (x e.1.1, x e.1.2) (x e.1.1, x e.1.2)).re := by
    intro u
    have h2 := embedGate_mul_mul_apply (e := e) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) u Y x x
    have h3 := hent (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * V) x
    rw [conjTranspose_mul] at h3
    have h4 : (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * Y *
        (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))ᴴ) x x =
        ((nsq (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * V) x : ℝ) : ℂ) := by
      rw [← h3, hY]
      simp only [Matrix.mul_assoc]
    rw [h4] at h2
    have h5 := congrArg Complex.re h2
    rw [Complex.ofReal_re] at h5
    exact h5
  simp_rw [h1]
  have hint : Integrable (fun u : UG (Fin q × Fin q) =>
      Rqc.cjι u B (x e.1.1, x e.1.2) (x e.1.1, x e.1.2)) (haar (Fin q × Fin q)) :=
    integrable_haar_of_continuous ((Rqc.continuous_cjι _).matrix_elem _ _)
  rw [show (∫ u : UG (Fin q × Fin q), (Rqc.cjι u B (x e.1.1, x e.1.2) (x e.1.1, x e.1.2)).re
      ∂haar (Fin q × Fin q)) = (∫ u : UG (Fin q × Fin q), Rqc.cjι u B (x e.1.1, x e.1.2) (x e.1.1, x e.1.2)
      ∂haar (Fin q × Fin q)).re from integral_re hint]
  rw [show ∫ u : UG (Fin q × Fin q), Rqc.cjι u B (x e.1.1, x e.1.2) (x e.1.1, x e.1.2) ∂haar (Fin q × Fin q) =
      Rqc.twirlι (Fin q × Fin q) B (x e.1.1, x e.1.2) (x e.1.1, x e.1.2) from rfl, Rqc.twirlι_eq]
  have htr : B.trace = ((∑ a, nsq V (upd e x a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Matrix.trace]
    exact Finset.sum_congr rfl fun a _ => hent V (upd e x a)
  rw [htr, card_pair_cast]
  have h6 : ((((∑ a, nsq V (upd e x a) : ℝ) : ℂ) / (q : ℂ) ^ 2) •
      (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) (x e.1.1, x e.1.2) (x e.1.1, x e.1.2) =
      (((1 / (q : ℝ) ^ 2 * ∑ a, nsq V (upd e x a)) : ℝ) : ℂ) := by
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    push_cast
    ring
  rw [h6, Complex.ofReal_re]

/-- Haar: the output distribution is uniform. -/
theorem integral_nsq_haar (x : Reg n q) :
    ∫ U : UG (Reg n q), nsq (U : Matrix (Reg n q) (Reg n q) ℂ) x ∂haar (Reg n q) =
      1 / Fintype.card (Reg n q) := by
  have h : ∀ U : UG (Reg n q), nsq (U : Matrix (Reg n q) (Reg n q) ℂ) x = (Rqc.cjι U (pure 0) x x).re := by
    intro U
    have : Rqc.cjι U (pure 0) x x = ((nsq (U : Matrix (Reg n q) (Reg n q) ℂ) x : ℝ) : ℂ) := by
      rw [nsq, ← Complex.mul_conj, Rqc.cjι, Matrix.mul_apply]
      simp [pure, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [this, Complex.ofReal_re]
  simp_rw [h]
  have hint : Integrable (fun U : UG (Reg n q) => Rqc.cjι U (pure 0) x x) (haar (Reg n q)) :=
    integrable_haar_of_continuous ((Rqc.continuous_cjι _).matrix_elem _ _)
  rw [show (∫ U : UG (Reg n q), (Rqc.cjι U (pure 0) x x).re ∂haar (Reg n q)) =
      (∫ U : UG (Reg n q), Rqc.cjι U (pure 0) x x ∂haar (Reg n q)).re from integral_re hint]
  rw [show ∫ U : UG (Reg n q), Rqc.cjι U (pure 0) x x ∂haar (Reg n q) =
      Rqc.twirlι (Reg n q) (pure 0) x x from rfl, Rqc.twirlι_eq, trace_pure]
  have h2 : (((1 : ℂ) / (Fintype.card (Reg n q) : ℂ)) • (1 : Matrix (Reg n q) (Reg n q) ℂ)) x x =
      ((1 / (Fintype.card (Reg n q) : ℝ) : ℝ) : ℂ) := by
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
  rw [h2, Complex.ofReal_re]

/-! ## Correlations of the centred indicators -/

/-- `[a = 0] − 1/q`. -/
def cen (a : Fin q) : ℝ := (if a = 0 then 1 else 0) - 1 / (q : ℝ)

theorem sum_cen : ∑ a : Fin q, cen a = 0 := by
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  simp [cen, Finset.sum_sub_distrib, this]

theorem cen_sq_le (a : Fin q) : cen a * cen a ≤ 1 := by
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h2 : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
  have h3 : 0 ≤ 1 / (q : ℝ) := by positivity
  unfold cen
  split_ifs <;> nlinarith

/-- `φ_A(x) = ∏_{i ∈ A} ([x_i = 0] − 1/q)`. -/
def phi (A : Finset (Fin n)) (x : Reg n q) : ℝ := ∏ i ∈ A, cen (x i)

/-- The gate `e` misses the set `A`. -/
abbrev Miss (A : Finset (Fin n)) (e : Edge n) : Prop := e.1.1 ∉ A ∧ e.1.2 ∉ A

theorem sum_phi {A : Finset (Fin n)} (hA : A.Nonempty) : ∑ x : Reg n q, phi A x = 0 := by
  have h : ∀ x : Reg n q, phi A x = ∏ i, (if i ∈ A then cen (x i) else 1) := by
    intro x
    rw [Finset.prod_ite_mem, Finset.univ_inter, phi]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i a => if i ∈ A then cen (q := q) a else 1)]
  obtain ⟨i, hi⟩ := hA
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, sum_cen])

theorem phi_upd_miss {A : Finset (Fin n)} {e : Edge n} (h : Miss A e) (x : Reg n q) (a : Fin q × Fin q) :
    phi A (upd e x a) = phi A x := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [upd_off x a (fun h' => h.1 (h' ▸ hi)) (fun h' => h.2 (h' ▸ hi))]

theorem sum_phi_upd {A : Finset (Fin n)} {e : Edge n} (h : ¬ Miss A e) (x : Reg n q) :
    ∑ a, phi A (upd e x a) = 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h1 : e.1.1 ∈ A
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a₂ _ => ?_
    have h2 : ∀ a₁, phi A (upd e x (a₁, a₂)) = cen a₁ * ∏ i ∈ A.erase e.1.1, cen (upd e x (0, a₂) i) := by
      intro a₁
      rw [phi, ← Finset.mul_prod_erase A _ h1, upd_fst]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [upd, Finset.ne_of_mem_erase hi]
    simp_rw [h2]
    rw [← Finset.sum_mul, sum_cen, zero_mul]
  · have h1' : e.1.2 ∈ A := by
      by_contra h2
      exact h ⟨h1, h2⟩
    refine Finset.sum_eq_zero fun a₁ _ => ?_
    have h2 : ∀ a₂, phi A (upd e x (a₁, a₂)) = cen a₂ * ∏ i ∈ A.erase e.1.2, cen (upd e x (a₁, 0) i) := by
      intro a₂
      rw [phi, ← Finset.mul_prod_erase A _ h1', upd_snd]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [upd, Finset.ne_of_mem_erase hi]
    simp_rw [h2]
    rw [← Finset.sum_mul, sum_cen, zero_mul]

omit [NeZero q] in
/-- Exchange of `x` and its overwritten version. -/
theorem sum_upd_symm (e : Edge n) (F : Reg n q → Reg n q → ℝ) :
    ∑ x, ∑ a, F x (upd e x a) = ∑ x, ∑ a, F (upd e x a) x := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hinv : Function.Involutive fun p : Reg n q × (Fin q × Fin q) =>
      ((upd e p.1 p.2, (p.1 e.1.1, p.1 e.1.2)) : Reg n q × (Fin q × Fin q)) := by
    rintro ⟨x, a⟩
    simp
  refine Fintype.sum_equiv hinv.toPerm _ _ ?_
  rintro ⟨x, a⟩
  simp [Function.Involutive.toPerm]

/-- One gate acting on `φ_A`: it is killed if the gate touches `A`, unchanged otherwise. -/
theorem sum_phi_gate (A : Finset (Fin n)) (e : Edge n) (P : Reg n q → ℝ) :
    ∑ x, phi A x * (1 / (q : ℝ) ^ 2 * ∑ a, P (upd e x a)) =
      (if Miss A e then 1 else 0) * ∑ x, phi A x * P x := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have h1 : ∑ x, phi A x * (1 / (q : ℝ) ^ 2 * ∑ a, P (upd e x a)) =
      1 / (q : ℝ) ^ 2 * ∑ x, (∑ a, phi A (upd e x a)) * P x := by
    have h := sum_upd_symm e fun x y : Reg n q => phi A x * P y
    simp_rw [Finset.sum_mul]
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [h1]
  split_ifs with h
  · simp_rw [phi_upd_miss h, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum, one_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    field_simp
  · simp_rw [sum_phi_upd h]
    simp

/-- Output distribution of a schedule on input `|0⟩`. -/
def outS {L : ℕ} (S : Fin L → Edge n) (x : Reg n q) : ℝ := lawAvg (q := q) S fun U => nsq U x

theorem outS_succ {L : ℕ} (S : Fin (L + 1) → Edge n) (x : Reg n q) :
    outS (q := q) S x = 1 / (q : ℝ) ^ 2 * ∑ a, outS (q := q) (fun k => S k.castSucc) (upd (S (Fin.last L)) x a) := by
  unfold outS lawAvg gateMeasure
  dsimp only
  have hint : Integrable (fun g : Fin (L + 1) → UG (Fin q × Fin q) => nsq (circuit S g) x)
      (Measure.pi fun _ => haar (Fin q × Fin q)) :=
    integrable_gate_of_continuous ((continuous_nsq x).comp (continuous_circuit S))
  rw [Rqc.integral_pi_snoc (haar (Fin q × Fin q)) L hint]
  simp_rw [circuit_snoc, integral_nsq_gate]
  have hint' : ∀ a, Integrable (fun g : Fin L → UG (Fin q × Fin q) =>
      nsq (circuit (fun k => S k.castSucc) g) (upd (S (Fin.last L)) x a))
      (Measure.pi fun _ => haar (Fin q × Fin q)) := fun a =>
    integrable_gate_of_continuous ((continuous_nsq _).comp (continuous_circuit _))
  rw [integral_const_mul, integral_finsetSum _ fun a _ => hint' a]

/-- `E φ_A(x) = (1 − 1/q)^{|A|}` if every gate misses `A`, else `0`. -/
theorem sum_phi_outS (A : Finset (Fin n)) : ∀ (L : ℕ) (S : Fin L → Edge n),
    ∑ x, phi A x * outS (q := q) S x =
      (∏ t, if Miss A (S t) then (1 : ℝ) else 0) * (1 - 1 / (q : ℝ)) ^ A.card
  | 0, S => by
    have h : ∀ x : Reg n q, outS (q := q) S x = if x = 0 then 1 else 0 := by
      intro x
      rw [outS, lawAvg_empty, nsq, Matrix.one_apply]
      split_ifs <;> simp
    simp_rw [h]
    simp [phi, cen]
  | L + 1, S => by
    simp_rw [outS_succ S]
    rw [sum_phi_gate, sum_phi_outS A L, Fin.prod_univ_castSucc]
    ring

theorem outS_nonneg {L : ℕ} (S : Fin L → Edge n) (x : Reg n q) : 0 ≤ outS (q := q) S x :=
  integral_nonneg fun _ => Complex.normSq_nonneg _

theorem sum_outS {L : ℕ} (S : Fin L → Edge n) : ∑ x, outS (q := q) S x = 1 := by
  have h := sum_phi_outS (q := q) (∅ : Finset (Fin n)) L S
  simpa [phi, Miss] using h

/-! ## The second-moment inequality -/

/-- Weight of the edges that miss `A`. -/
def missW (w : Edge n → ℝ) (A : Finset (Fin n)) : ℝ := ∑ e, w e * if Miss A e then 1 else 0

/-- Output distribution of the random circuit. -/
def outW (w : Edge n → ℝ) (T : ℕ) (x : Reg n q) : ℝ := iidLawW n q w T fun U => nsq U x

theorem sum_phi_outW (w : Edge n → ℝ) (T : ℕ) (A : Finset (Fin n)) :
    ∑ x, phi A x * outW (q := q) w T x = missW w A ^ T * (1 - 1 / (q : ℝ)) ^ A.card := by
  have h1 : ∑ x, phi A x * outW (q := q) w T x =
      ∑ S : Fin T → Edge n, schedWeight w S * ∑ x, phi A x * outS (q := q) S x := by
    simp_rw [outW, iidLawW, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by rw [outS]; ring
  rw [h1]
  simp_rw [sum_phi_outS, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  unfold schedWeight missW
  rw [← Fin.prod_const, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun S _ => by rw [Finset.prod_mul_distrib]

theorem outW_nonneg {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ) (x : Reg n q) : 0 ≤ outW (q := q) w T x :=
  Finset.sum_nonneg fun S _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hw _) (outS_nonneg S x)

theorem sum_outW {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) (T : ℕ) : ∑ x, outW (q := q) w T x = 1 := by
  have h := sum_phi_outW (q := q) w T (∅ : Finset (Fin n))
  simpa [phi, missW, Miss, hw1] using h

/-- Second moment of `f = ∑_{i ∈ I} ([x_i = 0] − 1/q)` in terms of pair correlations. -/
theorem second_moment_le (I : Finset (Fin n)) (P : Reg n q → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) :
    ∑ x, (∑ i ∈ I, cen (x i)) ^ 2 * P x ≤
      I.card + ∑ i ∈ I, ∑ j ∈ I.erase i, ∑ x, phi {i, j} x * P x := by
  have h1 : ∑ x, (∑ i ∈ I, cen (x i)) ^ 2 * P x =
      ∑ i ∈ I, ∑ j ∈ I, ∑ x, cen (x i) * cen (x j) * P x := by
    simp_rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h1, Finset.cast_card, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.add_sum_erase I _ hi]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [← hP1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (hP x) (cen_sq_le _)
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun x _ => ?_
    rw [phi, Finset.prod_pair (Finset.ne_of_mem_erase hj).symm]

/-- **Second-moment inequality.** With `c = 1 − 1/q` and `u_A = (missW w A)^T` the probability that `A` is untouched:
`(c ∑_{i ∈ I} u_i)² ≤ 2 ε (2 |I| + c² ∑_{i ≠ j ∈ I} u_{ij})`. -/
theorem coupon_moment {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ}
    (h : ParErrLe (iidLawW n q w T) 1 0 ε) (I : Finset (Fin n)) :
    ((1 - 1 / (q : ℝ)) * ∑ i ∈ I, missW w {i} ^ T) ^ 2 ≤
      2 * ε * (2 * I.card + (1 - 1 / (q : ℝ)) ^ 2 * ∑ i ∈ I, ∑ j ∈ I.erase i, missW w {i, j} ^ T) := by
  set P : Reg n q → ℝ := outW w T
  set Q : Reg n q → ℝ := fun _ => 1 / (Fintype.card (Reg n q) : ℝ) with hQ
  have hcard : (0 : ℝ) < Fintype.card (Reg n q) := by exact_mod_cast Fintype.card_pos
  have htv : ∑ x, |P x - Q x| ≤ 2 * ε := by
    have h1 := h Unit (Reg n q) (basisTest n q)
    unfold parErr tv at h1
    simp only [parProb_basisTest] at h1
    have h2 : ∀ x : Reg n q, haarLaw (fun U => nsq U x) = Q x := fun x => integral_nsq_haar x
    simp only [h2] at h1
    change 1 / 2 * ∑ x, |P x - Q x| ≤ ε at h1
    linarith
  have hP0 : ∀ x, 0 ≤ P x := outW_nonneg hw T
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => by positivity
  have hP1 : ∑ x, P x = 1 := sum_outW hw1 T
  have hQ1 : ∑ x, Q x = 1 := by
    simp only [hQ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hQphi : ∀ A : Finset (Fin n), A.Nonempty → ∑ x, phi A x * Q x = 0 := by
    intro A hA
    simp only [hQ]
    rw [← Finset.sum_mul, sum_phi hA, zero_mul]
  set f : Reg n q → ℝ := fun x => ∑ i ∈ I, cen (x i) with hf
  have hmean : ∀ R : Reg n q → ℝ, ∑ x, f x * R x = ∑ i ∈ I, ∑ x, phi {i} x * R x := by
    intro R
    simp only [hf, Finset.sum_mul, phi, Finset.prod_singleton]
    exact Finset.sum_comm
  have hmP : ∑ x, f x * P x = (1 - 1 / (q : ℝ)) * ∑ i ∈ I, missW w {i} ^ T := by
    rw [hmean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_phi_outW, Finset.card_singleton, pow_one, mul_comm]
  have hmQ : ∑ x, f x * Q x = 0 := by
    rw [hmean]
    exact Finset.sum_eq_zero fun i _ => hQphi _ (Finset.singleton_nonempty i)
  have hsP : ∑ x, f x ^ 2 * P x ≤
      I.card + (1 - 1 / (q : ℝ)) ^ 2 * ∑ i ∈ I, ∑ j ∈ I.erase i, missW w {i, j} ^ T := by
    refine (second_moment_le I P hP0 hP1).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [sum_phi_outW, Finset.card_pair (Finset.ne_of_mem_erase hj).symm, mul_comm]
  have hsQ : ∑ x, f x ^ 2 * Q x ≤ I.card := by
    refine (second_moment_le I Q hQ0 hQ1).trans (le_of_eq ?_)
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hQphi _ (Finset.insert_nonempty i _), add_zero]
  have hcs : (∑ x, f x * (P x - Q x)) ^ 2 ≤ (∑ x, |P x - Q x|) * ∑ x, |P x - Q x| * f x ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => abs_nonneg _)
      (fun x _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun x _ => le_of_eq ?_
    rw [mul_pow, ← sq_abs (P x - Q x)]
    ring
  have hdiff : ∑ x, f x * (P x - Q x) = (1 - 1 / (q : ℝ)) * ∑ i ∈ I, missW w {i} ^ T := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hmP, hmQ, sub_zero]
  have hsum : ∑ x, |P x - Q x| * f x ^ 2 ≤ ∑ x, f x ^ 2 * P x + ∑ x, f x ^ 2 * Q x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have : |P x - Q x| ≤ P x + Q x := abs_le.2 ⟨by linarith [hP0 x, hQ0 x], by linarith [hP0 x, hQ0 x]⟩
    nlinarith [sq_nonneg (f x)]
  rw [← hdiff]
  refine hcs.trans (mul_le_mul htv (by linarith) (Finset.sum_nonneg fun x _ => ?_)
    ((Finset.sum_nonneg fun x _ => abs_nonneg _).trans htv))
  positivity

end Quantum

/-! ## Untouched probabilities on a graph -/

section GraphPart

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Weight of the edges that touch the site `i`. -/
def touchW (w : Edge n → ℝ) (i : Fin n) : ℝ := ∑ e, w e * if e.1.1 = i ∨ e.1.2 = i then 1 else 0

theorem touchW_nonneg {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (i : Fin n) : 0 ≤ touchW w i :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (by split_ifs <;> simp)

theorem missW_nonneg {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (A : Finset (Fin n)) : 0 ≤ missW w A :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (by split_ifs <;> simp)

theorem missW_singleton {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) (i : Fin n) : missW w {i} = 1 - touchW w i := by
  rw [← hw1, missW, touchW, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : e.1.1 = i <;> by_cases h2 : e.1.2 = i <;> simp [Miss, h1, h2]

theorem missW_pair {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) (i j : Fin n) :
    missW w {i, j} = 1 - touchW w i - touchW w j +
      ∑ e, w e * if (e.1.1 = i ∨ e.1.2 = i) ∧ (e.1.1 = j ∨ e.1.2 = j) then 1 else 0 := by
  rw [show (1 : ℝ) - touchW w i - touchW w j = ∑ e, w e - touchW w i - touchW w j by rw [hw1], missW, touchW,
    touchW, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : e.1.1 = i <;> by_cases h2 : e.1.2 = i <;> by_cases h3 : e.1.1 = j <;>
    by_cases h4 : e.1.2 = j <;> simp [Miss, h1, h2, h3, h4]

theorem sum_touchW {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) : ∑ i, touchW w i = 2 := by
  unfold touchW
  rw [Finset.sum_comm]
  have h : ∀ e : Edge n, ∑ i, w e * (if e.1.1 = i ∨ e.1.2 = i then (1 : ℝ) else 0) = w e * 2 := by
    intro e
    rw [← Finset.mul_sum]
    congr 1
    have h2 : ∀ i, (if e.1.1 = i ∨ e.1.2 = i then (1 : ℝ) else 0) =
        (if e.1.1 = i then 1 else 0) + if e.1.2 = i then 1 else 0 := by
      intro i
      have := e.2
      by_cases h1 : e.1.1 = i <;> by_cases h2 : e.1.2 = i
      · exact absurd (h1.trans h2.symm) this
      all_goals simp [h1, h2]
    simp_rw [h2, Finset.sum_add_distrib]
    simp
    norm_num
  rw [Finset.sum_congr rfl fun e _ => h e, ← Finset.sum_mul, hw1, one_mul]

/-- `touchW (reW G) i ≤ deg i / E`. -/
theorem touchW_reW_le (i : Fin n) :
    touchW (reW G) i ≤ ((Finset.univ.filter fun v => G.Adj i v).card : ℝ) / reE G := by
  have h1 : touchW (reW G) i = cutW (reW G) {i} := by
    unfold touchW cutW
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := e.2
    by_cases h1 : e.1.1 = i <;> by_cases h2 : e.1.2 = i
    · exact absurd (h1.trans h2.symm) this
    all_goals simp [IsConflict, h1, h2]
  rw [h1, cutW_reW]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_singleton, Set.mem_ofPred_eq] at hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← hx.1.1]
    exact hx.2
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_singleton, Set.mem_ofPred_eq] at hx hy
    exact Prod.ext (hx.1.1.trans hy.1.1.symm) hxy

theorem pairW_reW_le {i j : Fin n} (hij : i ≠ j) :
    ∑ e, reW G e * (if (e.1.1 = i ∨ e.1.2 = i) ∧ (e.1.1 = j ∨ e.1.2 = j) then 1 else 0) ≤
      if G.Adj i j then 1 / (reE G : ℝ) else 0 := by
  have h1 : ∀ e : Edge n, reW G e * (if (e.1.1 = i ∨ e.1.2 = i) ∧ (e.1.1 = j ∨ e.1.2 = j) then 1 else 0) ≤
      (if e = ⟨(i, j), hij⟩ then (if G.Adj i j then 1 / (2 * (reE G : ℝ)) else 0) else 0) +
        if e = ⟨(j, i), hij.symm⟩ then (if G.Adj i j then 1 / (2 * (reE G : ℝ)) else 0) else 0 := by
    intro e
    have h0 : (0 : ℝ) ≤ if G.Adj i j then 1 / (2 * (reE G : ℝ)) else 0 := by split_ifs <;> positivity
    by_cases he : (e.1.1 = i ∨ e.1.2 = i) ∧ (e.1.1 = j ∨ e.1.2 = j)
    · obtain ⟨⟨a, b⟩, hab⟩ := e
      simp only at he
      rcases he with ⟨h1 | h1, h2 | h2⟩
      · exact absurd (h1.symm.trans h2) hij
      · subst h1; subst h2
        simp only [reW, and_self, or_true, true_or, ite_true, mul_one]
        refine le_add_of_nonneg_right ?_
        split_ifs <;> positivity
      · subst h1; subst h2
        simp only [reW, and_self, or_true, true_or, ite_true, mul_one, G.adj_comm a b]
        refine le_add_of_nonneg_left ?_
        split_ifs <;> positivity
      · exact absurd (h1.symm.trans h2) hij
    · rw [ite_eq_right he, mul_zero]
      refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity
  refine (Finset.sum_le_sum fun e _ => h1 e).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' , Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  split_ifs
  · rw [← two_mul, mul_one_div, mul_comm (2 : ℝ), ← div_div, div_right_comm, div_self two_ne_zero]
  · simp

/-- Greedy independent subset. -/
theorem exists_indep (D : ℕ) : ∀ (m : ℕ) (F : Finset (Fin n)), F.card = m →
    (∀ v ∈ F, (Finset.univ.filter fun u => G.Adj v u).card ≤ D) →
    ∃ I ⊆ F, (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ F.card ≤ (D + 1) * I.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F hF hD
    rcases F.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    set N := insert v (Finset.univ.filter fun u => G.Adj v u) with hN
    have hNc : N.card ≤ D + 1 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hD v hv))
    have hsub : F \ N ⊂ F := Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => by
      have : v ∈ F \ N := h.symm ▸ hv
      simp [hN] at this⟩
    obtain ⟨I, hI, hind, hc⟩ := ih (F \ N).card (hF ▸ Finset.card_lt_card hsub) (F \ N) rfl
      fun u hu => hD u (Finset.mem_sdiff.1 hu).1
    have hna : ∀ u ∈ I, ¬ G.Adj v u ∧ u ≠ v := by
      intro u hu
      have := (Finset.mem_sdiff.1 (hI hu)).2
      simp only [hN, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at this
      exact ⟨this.2, this.1⟩
    have hvI : v ∉ I := fun h => (hna v h).2 rfl
    refine ⟨insert v I, Finset.insert_subset hv (hI.trans Finset.sdiff_subset), ?_, ?_⟩
    · intro i hi j hj
      rcases Finset.mem_insert.1 hi with hi' | hi' <;> rcases Finset.mem_insert.1 hj with hj' | hj'
      · rw [hi', hj']; exact G.irrefl
      · rw [hi']; exact (hna j hj').1
      · rw [hj']; exact fun h => (hna i hi').1 h.symm
      · exact hind i hi' j hj'
    · rw [Finset.card_insert_of_notMem hvI]
      have h1 : F.card ≤ (F \ N).card + N.card := by
        have := Finset.le_card_sdiff N F
        omega
      calc F.card ≤ (D + 1) * I.card + (D + 1) := h1.trans (add_le_add hc hNc)
        _ = _ := by ring

end GraphPart

/-! ## Arithmetic -/

theorem exp_neg_two_mul_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) : Real.exp (-(2 * a)) ≤ 1 - a := by
  rw [Real.exp_neg]
  have h2 : 2 * a + 1 ≤ Real.exp (2 * a) := Real.add_one_le_exp _
  rw [inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h2
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- `(1 − a − b + r)^T ≤ (5/4) ((1 − a)(1 − b))^T` for `a, b ≤ 1/2` and `4 r T ≤ 1/5`. -/
theorem pair_pow_le {a b r s : ℝ} {T : ℕ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ 1 / 2) (hb : b ≤ 1 / 2)
    (hr : 0 ≤ r) (hs0 : 0 ≤ s) (hs : s ≤ 1 - a - b + r) (hT : 4 * r * T ≤ 1 / 5) :
    s ^ T ≤ 5 / 4 * ((1 - a) ^ T * (1 - b) ^ T) := by
  have hy : 1 / 4 ≤ (1 - a) * (1 - b) := by nlinarith
  have h1 : s ≤ (1 - a) * (1 - b) * Real.exp (4 * r) := by
    have h2 : 4 * r + 1 ≤ Real.exp (4 * r) := Real.add_one_le_exp _
    have h3 : (1 - a) * (1 - b) * (4 * r + 1) ≤ (1 - a) * (1 - b) * Real.exp (4 * r) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith [mul_nonneg ha0 hb0]
  have h4 : Real.exp (4 * r) ^ T ≤ 5 / 4 := by
    rw [← Real.exp_nat_mul]
    calc Real.exp (T * (4 * r)) ≤ Real.exp (1 / 5) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 5 / 4 := by
        have h5 := Real.add_one_le_exp (-(1 / 5) : ℝ)
        rw [Real.exp_neg] at h5
        have h6 := Real.exp_pos (1 / 5 : ℝ)
        rw [le_inv_comm₀ (by norm_num) h6] at h5
        norm_num at h5 ⊢
        exact h5
  calc s ^ T ≤ ((1 - a) * (1 - b) * Real.exp (4 * r)) ^ T := pow_le_pow_left₀ hs0 h1 T
    _ = ((1 - a) * (1 - b)) ^ T * Real.exp (4 * r) ^ T := mul_pow _ _ _
    _ ≤ ((1 - a) * (1 - b)) ^ T * (5 / 4) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-! ## The lower bound -/

section Lower

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- If the pairs of `I` are nearly uncorrelated and every site of `I` is touched with probability at most
`min (x, 1/2)` per gate, an error `≤ 1/4` forces `|I| e^{−4xT} ≤ 11`. -/
theorem card_le_of_parErrLe (hq : 2 ≤ q) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {T : ℕ} {ε x : ℝ} (hε : ε ≤ 1 / 4) (h : ParErrLe (iidLawW n q w T) 1 0 ε) {I : Finset (Fin n)}
    (hx : ∀ i ∈ I, touchW w i ≤ x) (hhalf : ∀ i ∈ I, touchW w i ≤ 1 / 2)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      missW w {i, j} ^ T ≤ 5 / 4 * ((1 - touchW w i) ^ T * (1 - touchW w j) ^ T)) :
    (I.card : ℝ) ≤ 11 * Real.exp (4 * x * T) := by
  have : NeZero q := ⟨by omega⟩
  have hm := coupon_moment hw hw1 h I
  simp_rw [missW_singleton hw1] at hm
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hc : 1 / 2 ≤ 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    linarith
  set c := 1 - 1 / (q : ℝ)
  set u : Fin n → ℝ := fun i => (1 - touchW w i) ^ T with hu
  set X := ∑ i ∈ I, u i with hX
  have hu0 : ∀ i ∈ I, 0 ≤ u i := fun i hi => pow_nonneg (by linarith [hhalf i hi]) T
  have hP : ∑ i ∈ I, ∑ j ∈ I.erase i, missW w {i, j} ^ T ≤ 5 / 4 * X ^ 2 := by
    rw [sq, hX, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => hpair i hi j (Finset.mem_of_mem_erase hj)
      (Finset.ne_of_mem_erase hj).symm).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j hj _ =>
      mul_nonneg (by norm_num) (mul_nonneg (hu0 i hi) (hu0 j hj))
  have hP0 : 0 ≤ ∑ i ∈ I, ∑ j ∈ I.erase i, missW w {i, j} ^ T :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pow_nonneg (missW_nonneg hw _) T
  have h1 : (c * X) ^ 2 ≤ 1 / 2 * (2 * I.card + c ^ 2 * (5 / 4 * X ^ 2)) := by
    refine hm.trans (mul_le_mul (by linarith) ?_ (by positivity) (by norm_num))
    have := mul_le_mul_of_nonneg_left hP (sq_nonneg c)
    linarith
  have h2 : 3 / 8 * (c * X) ^ 2 ≤ I.card := by
    have : (c * X) ^ 2 = c ^ 2 * X ^ 2 := mul_pow _ _ _
    nlinarith
  have hXl : (I.card : ℝ) * Real.exp (-(2 * x * T)) ≤ X := by
    rw [hX, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum I _ _ fun i hi => ?_
    have h3 := exp_neg_two_mul_le (touchW_nonneg hw i) (hhalf i hi)
    calc Real.exp (-(2 * x * T)) ≤ Real.exp (T * (-(2 * touchW w i))) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_right (hx i hi) (Nat.cast_nonneg (α := ℝ) T)
          linarith
      _ = Real.exp (-(2 * touchW w i)) ^ T := Real.exp_nat_mul _ _
      _ ≤ u i := pow_le_pow_left₀ (Real.exp_pos _).le h3 T
  set s : ℝ := (I.card : ℝ) with hs
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  set p := Real.exp (-(2 * x * T)) with hp
  have hp0 : 0 < p := Real.exp_pos _
  have h4 : 1 / 2 * (s * p) ≤ c * X := mul_le_mul hc hXl (by positivity) (by linarith)
  have h5 : (1 / 2 * (s * p)) ^ 2 ≤ (c * X) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  have h6 : s * (s * p ^ 2) ≤ s * 11 := by nlinarith
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h7 : s * p ^ 2 ≤ 11 := le_of_mul_le_mul_left h6 h0
  have h8 : p ^ 2 * Real.exp (4 * x * T) = 1 := by
    rw [hp, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  calc s = s * p ^ 2 * Real.exp (4 * x * T) := by rw [mul_assoc, h8, mul_one]
    _ ≤ 11 * Real.exp (4 * x * T) := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le

theorem exp_six_ge : (403 : ℝ) ≤ Real.exp 6 := by
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (403 : ℝ) ≤ (2.718 : ℝ) ^ 6 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 6

/-- **Coupon-collector lower bound at constant error.** If every site of `F` has degree at most `d`, then `T` random
edges with one-copy error at most `ε ≤ 1/4` satisfy `T ≥ (E / (8 d)) (log |F| − 6)`. -/
theorem couponLower (hq : 2 ≤ q) {T : ℕ} {ε d : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) T) 1 0 ε) (hd0 : 0 ≤ d) (F : Finset (Fin n))
    (hd : ∀ v ∈ F, ((Finset.univ.filter fun u => G.Adj v u).card : ℝ) ≤ d) :
    (reE G : ℝ) / (8 * d) * (Real.log F.card - 6) ≤ T := by
  by_contra hcon
  push Not at hcon
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hEd0 : 0 ≤ (reE G : ℝ) / (8 * d) := by positivity
  have hprod : 0 < (reE G : ℝ) / (8 * d) * (Real.log F.card - 6) := hT0.trans_lt hcon
  have hEd : 0 < (reE G : ℝ) / (8 * d) := hEd0.lt_of_ne fun h0 => by rw [← h0, zero_mul] at hprod; exact lt_irrefl _ hprod
  have hdpos : 0 < d := hd0.lt_of_ne fun h0 => by rw [← h0] at hEd; simp at hEd
  have hEn : 0 < reE G := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hEd; simp at hEd
  have hE : (0 : ℝ) < reE G := Nat.cast_pos.2 hEn
  set E : ℝ := (reE G : ℝ) with hEdef
  set z : ℝ := Real.log F.card - 6 with hz
  have hz0 : 0 < z := pos_of_mul_pos_right hprod hEd0
  set m : ℝ := (F.card : ℝ) with hm
  have hmpos : 0 < m := by
    rcases (Nat.cast_nonneg (α := ℝ) F.card).eq_or_lt with h0 | h0
    · exfalso; rw [hz, hm, ← h0, Real.log_zero] at hz0; linarith
    · exact h0
  have hmexp : m = Real.exp 6 * Real.exp z := by
    rw [← Real.exp_add, hz, add_sub_cancel, Real.exp_log hmpos]
  have hdT : 8 * (d / E) * T < z := by
    have h1 : 8 * (d / E) * (E / (8 * d) * z) = z := by field_simp
    rw [← h1]
    exact mul_lt_mul_of_pos_left hcon (by positivity)
  have hw := reW_nonneg G
  have hw1 := sum_reW hEn
  -- the sites of `F` that a gate touches with probability at most `1/2`
  set F' := F.filter fun v => touchW (reW G) v ≤ 1 / 2 with hF'
  have hF'c : m - 4 ≤ (F'.card : ℝ) := by
    have h1 : ((F.filter fun v => ¬ touchW (reW G) v ≤ 1 / 2).card : ℝ) * (1 / 2) ≤ 2 := by
      rw [← sum_touchW hw1, ← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ (touchW (reW G)) _ fun v hv => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => touchW_nonneg hw v)
      exact (not_le.1 (Finset.mem_filter.1 hv).2).le
    have h2 : (F'.card : ℝ) + ((F.filter fun v => ¬ touchW (reW G) v ≤ 1 / 2).card : ℝ) = m := by
      rw [hm, hF']
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) fun v => touchW (reW G) v ≤ 1 / 2
    linarith
  have hx : ∀ i ∈ F', touchW (reW G) i ≤ d / E := fun i hi =>
    (touchW_reW_le i).trans (div_le_div_of_nonneg_right (hd i (Finset.mem_filter.1 hi).1) hE.le)
  have hhalf : ∀ i ∈ F', touchW (reW G) i ≤ 1 / 2 := fun i hi => (Finset.mem_filter.1 hi).2
  have he6 := exp_six_ge
  have hz1 : z + 1 ≤ Real.exp z := Real.add_one_le_exp z
  have hm403 : 403 * Real.exp z ≤ m := by
    rw [hmexp]; exact mul_le_mul_of_nonneg_right he6 (Real.exp_pos _).le
  -- a nearly uncorrelated subset cannot have `√|F'|` sites
  have key : ∀ I ⊆ F', (F'.card : ℝ) ≤ (I.card : ℝ) ^ 2 →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → missW (reW G) {i, j} ^ T ≤
        5 / 4 * ((1 - touchW (reW G) i) ^ T * (1 - touchW (reW G) j) ^ T)) → False := by
    intro I hI hcard hpair
    have h1 := card_le_of_parErrLe hq hw hw1 hε h (fun i hi => hx i (hI hi)) (fun i hi => hhalf i (hI hi)) hpair
    have h2 : (I.card : ℝ) ^ 2 ≤ (11 * Real.exp (4 * (d / E) * T)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    have h3 : (11 * Real.exp (4 * (d / E) * T)) ^ 2 = 121 * Real.exp (8 * (d / E) * T) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      norm_num
      ring
    have h4 : Real.exp (8 * (d / E) * T) ≤ Real.exp z := Real.exp_le_exp.2 hdT.le
    rw [h3] at h2
    linarith
  rcases le_or_gt ((d + 1) ^ 2) (F'.card : ℝ) with hcase | hcase
  · -- small degree: a greedy independent subset
    obtain ⟨I, hI, hind, hc⟩ := exists_indep (G := G) ⌊d⌋₊ F'.card F' rfl fun v hv =>
      Nat.le_floor (hd v (Finset.mem_filter.1 hv).1)
    refine key I hI ?_ fun i hi j hj hij => ?_
    · have h1 : (F'.card : ℝ) ≤ (d + 1) * I.card := by
        have h2 : (F'.card : ℝ) ≤ ((⌊d⌋₊ : ℝ) + 1) * I.card := by exact_mod_cast hc
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
        linarith [Nat.floor_le hd0]
      have h3 : (0 : ℝ) < F'.card := lt_of_lt_of_le (by positivity) hcase
      have h4 : (F'.card : ℝ) ^ 2 ≤ (d + 1) ^ 2 * (I.card : ℝ) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ h3.le h1 2
      have h5 : (F'.card : ℝ) * F'.card ≤ F'.card * (I.card : ℝ) ^ 2 := by
        rw [← sq]
        exact h4.trans (mul_le_mul_of_nonneg_right hcase (sq_nonneg _))
      exact le_of_mul_le_mul_left h5 h3
    · refine pair_pow_le (r := 0) (touchW_nonneg hw i) (touchW_nonneg hw j) (hhalf i (hI hi)) (hhalf j (hI hj))
        le_rfl (missW_nonneg hw _) ?_ (by norm_num)
      rw [missW_pair hw1]
      have := pairW_reW_le (G := G) hij
      rw [ite_eq_right (hind i hi j hj)] at this
      linarith
  · -- large degree: all pairs are nearly uncorrelated
    have hquad : z ^ 2 / 2 + z + 1 ≤ Real.exp z := by
      linarith [Real.quadratic_le_exp_of_nonneg hz0.le]
    have h5z : 5 * z ≤ 2 * d := by
      by_contra hlt
      push Not at hlt
      have : (d + 1) ^ 2 ≤ (5 / 2 * z + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
    have hT5 : 4 * (1 / E) * T ≤ 1 / 5 := by
      have h1 : 8 * (d / E) * T = 2 * d * (4 * (1 / E) * T) := by ring
      rw [h1] at hdT
      by_contra hlt
      push Not at hlt
      have := mul_lt_mul_of_pos_left hlt (show 0 < 2 * d by linarith)
      linarith
    refine key F' subset_rfl ?_ fun i hi j hj hij => ?_
    · have : (1 : ℝ) ≤ F'.card := by nlinarith
      nlinarith
    · refine pair_pow_le (r := 1 / E) (touchW_nonneg hw i) (touchW_nonneg hw j) (hhalf i hi) (hhalf j hj)
        (by positivity) (missW_nonneg hw _) ?_ hT5
      rw [missW_pair hw1]
      have h1 := pairW_reW_le (G := G) hij
      have h2 : (if G.Adj i j then 1 / (reE G : ℝ) else 0) ≤ 1 / E := by
        split_ifs
        · exact le_rfl
        · positivity
      linarith

/-- Maximum degree at most `D`: `T ≥ (E / (8 D)) (log n − 6)`. -/
theorem couponLower_maxDeg (hq : 2 ≤ q) {T D : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) T) 1 0 ε) (hD : MaxDegLe G D) :
    (reE G : ℝ) / (8 * D) * (Real.log n - 6) ≤ T := by
  have := couponLower hq hε h (Nat.cast_nonneg D) Finset.univ fun v _ => by exact_mod_cast hD v
  simpa using this

/-- On every graph with an edge, `T ≥ (n / 32) (log n − 7)`. -/
theorem couponLower_all (hq : 2 ≤ q) {T : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) T) 1 0 ε) (hEn : 0 < reE G) :
    (n : ℝ) / 32 * (Real.log n - 7) ≤ T := by
  have hE : (0 : ℝ) < reE G := Nat.cast_pos.2 hEn
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hw := reW_nonneg G
  have hw1 := sum_reW hEn
  set dg : Fin n → ℝ := fun v => ((Finset.univ.filter fun u => G.Adj v u).card : ℝ) with hdg
  set d : ℝ := 4 * reE G / n with hd
  have hdpos : 0 < d := by positivity
  set F := Finset.univ.filter fun v => dg v ≤ d with hF
  have hsum : ∑ v, dg v = 2 * reE G := by
    have h1 : ∑ v, (Finset.univ.filter fun u => G.Adj v u).card = 2 * reE G := by
      rw [← reCard_filter_adj, ← Finset.card_sigma]
      refine Finset.card_bij' (fun x hx => ⟨(x.1, x.2), ?_⟩) (fun e _ => ⟨e.1.1, e.1.2⟩) ?_ ?_ ?_ ?_
      · exact (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2.ne
      · intro x hx
        simpa using hx
      · intro e he
        simpa using he
      · intro x hx; rfl
      · intro e he; rfl
    simp only [hdg]
    exact_mod_cast h1
  have hFc : (n : ℝ) / 2 ≤ F.card := by
    have h1 : ((Finset.univ.filter fun v => ¬ dg v ≤ d).card : ℝ) * d ≤ 2 * reE G := by
      rw [← hsum, ← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ dg _ fun v hv => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => Nat.cast_nonneg _)
      exact (not_le.1 (Finset.mem_filter.1 hv).2).le
    have h2 : (F.card : ℝ) + ((Finset.univ.filter fun v => ¬ dg v ≤ d).card : ℝ) = n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fun v => dg v ≤ d
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h3 : ((Finset.univ.filter fun v => ¬ dg v ≤ d).card : ℝ) ≤ n / 2 := by
      have h4 : 2 * (reE G : ℝ) = n / 2 * d := by rw [hd]; field_simp; norm_num
      rw [h4] at h1
      exact le_of_mul_le_mul_right h1 hdpos
    linarith
  have hmain := couponLower hq hε h hdpos.le F fun v hv => (Finset.mem_filter.1 hv).2
  have hcoef : (reE G : ℝ) / (8 * d) = n / 32 := by rw [hd]; field_simp; norm_num
  rw [hcoef] at hmain
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hmain
  have h5 : Real.log ((n : ℝ) / 2) ≤ Real.log F.card := Real.log_le_log (by positivity) hFc
  rw [Real.log_div hn'.ne' two_ne_zero] at h5
  linarith [Real.log_two_lt_d9]

end Lower

end StrongKDesign.Coupon
