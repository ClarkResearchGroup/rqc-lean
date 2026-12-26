import Designs.LowerBounds.StrongRelativeOrder.Haar
import Designs.Model.TwoQueries.CircuitMeasure
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Operational.Relative
import Designs.Operational.Strong
import Designs.TwoCopies.VoterReduction.MixedUnitary
import RqcLean.Matrix.Adjoint

/-!
# A test for an untouched site

Fix a site `v` and two values `a ≠ b` of it. For a configuration `y` of the other sites let `siteIns v a y` be the
configuration with the value `a` at `v` and `y` elsewhere. The test function is
`F(U) = ∑_{y, y'} U_{b y, b y'} conj U_{a y, a y'}` (`cornerSum`), and `F(U)^k` is a linear form in the entries of
`U^{⊗k} ⊗ Ū^{⊗k}` with coefficients `cornerVec`.

## Main results

* `IsTriv z A`: `A` commutes with every operator at the site `z`; `isTriv_embedGate`: gates that do not touch `z`.
* `secForm_cornerVec`: `F(U)^k` is the form `secForm (cornerVec _ _ k) U`, and `formAvg_cornerVec` for its averages.
* `formAvg_haar_siteVec_le`: the Haar average of `|F|^(2k)` is at most `4^k k!`.
* `cornerSum_of_isTriv`: `F(U) = q^(n−1)` if the unitary `U` commutes with all operators at `v`.
* `formAvg_circuitLaw_siteVec`: hence `𝔼 |F|^(2k) = q^(2k(n−1))` for a circuit without a gate at `v`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.StrongRelativeOrder

open StrongDesign
open ApproxDesign (circuitLaw integral_circuitLaw)

variable {n q : ℕ}

/-! ## Powers of the test function as forms in the sector `(k, k)` -/

section Corner

variable {β : Type*} [Fintype β]

/-- `F(U) = ∑_{y, y'} U_{i₁ y, i₁ y'} conj U_{i₀ y, i₀ y'}`. -/
def cornerSum (i₀ i₁ : β → Reg n q) (U : Matrix (Reg n q) (Reg n q) ℂ) : ℂ :=
  ∑ p : β × β, U (i₁ p.1) (i₁ p.2) * star (U (i₀ p.1) (i₀ p.2))

/-- The row and column indices of the monomial of `F(U)^k` with the pair `g m` in the `m`-th factor. -/
def cornerIdx {k : ℕ} (i₀ i₁ : β → Reg n q) (g : Fin k → β × β) : PReg n q k k × PReg n q k k :=
  ((fun m => i₁ (g m).1, fun m => i₀ (g m).1), (fun m => i₁ (g m).2, fun m => i₀ (g m).2))

/-- The coefficients of `F(U)^k`. -/
def cornerVec (i₀ i₁ : β → Reg n q) (k : ℕ) (s : PReg n q k k × PReg n q k k) : ℂ :=
  ∑ g : Fin k → β × β, if s = cornerIdx i₀ i₁ g then 1 else 0

theorem star_cornerVec (i₀ i₁ : β → Reg n q) (k : ℕ) (s : PReg n q k k × PReg n q k k) :
    star (cornerVec i₀ i₁ k s) = ∑ g : Fin k → β × β, if s = cornerIdx i₀ i₁ g then (1 : ℂ) else 0 := by
  rw [cornerVec, star_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs
  · simp
  · simp

/-- `F(U)^k` is a linear form in the entries of `U^{⊗k} ⊗ Ū^{⊗k}`. -/
theorem secForm_cornerVec (i₀ i₁ : β → Reg n q) (k : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    secForm (cornerVec i₀ i₁ k) U = cornerSum i₀ i₁ U ^ k := by
  unfold secForm
  simp only [star_cornerVec, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [cornerSum, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun g _ => ?_
  change (∏ m, U (i₁ (g m).1) (i₁ (g m).2)) * ∏ m, star (U (i₀ (g m).1) (i₀ (g m).2)) = _
  rw [Finset.prod_mul_distrib]

theorem formAvg_cornerVec (ν : Measure (UG (Reg n q))) (i₀ i₁ : β → Reg n q) (k : ℕ) :
    formAvg ν (cornerVec i₀ i₁ k) =
      ∫ U : UG (Reg n q), ‖cornerSum i₀ i₁ (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ (2 * k) ∂ν := by
  refine integral_congr_ae (.of_forall fun U => ?_)
  change Complex.normSq (secForm (cornerVec i₀ i₁ k) (U : Matrix (Reg n q) (Reg n q) ℂ)) =
    ‖cornerSum i₀ i₁ (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ (2 * k)
  rw [secForm_cornerVec, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm k 2]

theorem continuous_norm_cornerSum_pow (i₀ i₁ : β → Reg n q) (m : ℕ) :
    Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => ‖cornerSum i₀ i₁ M‖ ^ m := by
  have h : Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => cornerSum i₀ i₁ M := by
    unfold cornerSum
    exact continuous_finsetSum _ fun p _ => (continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _).star
  exact h.norm.pow m

/-- The Haar average of `|F|^(2k)` is at most `4^k k!`. -/
theorem formAvg_haar_cornerVec_le [DecidableEq β] {i₀ i₁ : β → Reg n q} (h₀ : Function.Injective i₀)
    (h₁ : Function.Injective i₁) (h : ∀ y y', i₀ y ≠ i₁ y') (k : ℕ) :
    formAvg (haar (Reg n q)) (cornerVec i₀ i₁ k) ≤ 4 ^ k * (k.factorial : ℝ) := by
  rw [formAvg_cornerVec]
  exact integral_corner_pow_le i₀ i₁ h₀ h₁ h k

end Corner

theorem formAvg_nonneg {p p' : ℕ} (ν : Measure (UG (Reg n q))) (z : PReg n q p p' × PReg n q p p' → ℂ) :
    0 ≤ formAvg ν z :=
  integral_nonneg fun _ => Complex.normSq_nonneg _

/-! ## Configurations with a given value at one site -/

/-- The configurations of the sites other than `v`. -/
abbrev OffReg (q : ℕ) (v : Fin n) := {j : Fin n // j ≠ v} → Fin q

/-- The configuration with the value `a` at `v` and `y` elsewhere. -/
def siteIns (v : Fin n) (a : Fin q) (y : OffReg q v) : Reg n q := fun j => if h : j = v then a else y ⟨j, h⟩

theorem siteIns_self (v : Fin n) (a : Fin q) (y : OffReg q v) : siteIns v a y v = a := by
  simp [siteIns]

theorem siteIns_of_ne {v : Fin n} (a : Fin q) (y : OffReg q v) {j : Fin n} (h : j ≠ v) :
    siteIns v a y j = y ⟨j, h⟩ := by
  simp [siteIns, h]

theorem siteIns_injective (v : Fin n) (a : Fin q) : Function.Injective (siteIns v a) := by
  intro y y' h
  funext j
  have h1 := congrFun h j.1
  rw [siteIns_of_ne a y j.2, siteIns_of_ne a y' j.2] at h1
  exact h1

theorem siteIns_ne (v : Fin n) {a b : Fin q} (hab : a ≠ b) (y y' : OffReg q v) : siteIns v a y ≠ siteIns v b y' := by
  intro h
  have h1 := congrFun h v
  rw [siteIns_self, siteIns_self] at h1
  exact hab h1

theorem update_siteIns (v : Fin n) (a b : Fin q) (y : OffReg q v) :
    Function.update (siteIns v a y) v b = siteIns v b y := by
  funext j
  by_cases h : j = v
  · rw [h, Function.update_self, siteIns_self]
  · rw [Function.update_of_ne h, siteIns_of_ne a y h, siteIns_of_ne b y h]

theorem card_offReg (q : ℕ) (v : Fin n) : Fintype.card (OffReg q v) = q ^ (n - 1) := by
  have h : Fintype.card {j : Fin n // j ≠ v} = n - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin]
  rw [Fintype.card_fun, h, Fintype.card_fin]

/-! ## Operators at one site -/

theorem siteOp_apply (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) (x y : Reg n q) :
    siteOp z m x y = if ∀ k, k ≠ z → x k = y k then m (x z) (y z) else 0 := rfl

/-- A sum over the strings that agree with `x` off `z` is a sum over the value at `z`. -/
theorem sum_agree (z : Fin n) (x : Reg n q) (f : Reg n q → ℂ) :
    ∑ w, (if ∀ k, k ≠ z → x k = w k then f w else 0) = ∑ c, f (Function.update x z c) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun c => Function.update x z c) (fun w => w z) ?_ ?_ ?_ ?_ ?_
  · intro c _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hk
    rw [Function.update_of_ne hk]
  · intro w _
    exact Finset.mem_univ _
  · intro c _
    simp
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    funext k
    by_cases hk : k = z
    · subst hk; simp
    · rw [Function.update_of_ne hk, hw k hk]
  · intro c _
    rfl

theorem siteOp_mul_apply (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) (A : Matrix (Reg n q) (Reg n q) ℂ)
    (x y : Reg n q) : (siteOp z m * A) x y = ∑ c, m (x z) c * A (Function.update x z c) y := by
  rw [Matrix.mul_apply]
  simp only [siteOp_apply, ite_mul, zero_mul]
  rw [sum_agree z x fun w => m (x z) (w z) * A w y]
  simp

theorem mul_siteOp_apply (z : Fin n) (m : Matrix (Fin q) (Fin q) ℂ) (A : Matrix (Reg n q) (Reg n q) ℂ)
    (x y : Reg n q) : (A * siteOp z m) x y = ∑ c, A x (Function.update y z c) * m c (y z) := by
  rw [Matrix.mul_apply]
  have h : ∀ w : Reg n q, A x w * siteOp z m w y =
      if ∀ k, k ≠ z → y k = w k then A x w * m (w z) (y z) else 0 := by
    intro w
    have hiff : (∀ k, k ≠ z → w k = y k) ↔ ∀ k, k ≠ z → y k = w k :=
      ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
    simp only [siteOp_apply, hiff, mul_ite, mul_zero]
  simp only [h]
  rw [sum_agree z y fun w => A x w * m (w z) (y z)]
  simp

/-! ## Operators that are trivial at a site -/

/-- `A` commutes with every operator at the site `z`. -/
def IsTriv (z : Fin n) (A : Matrix (Reg n q) (Reg n q) ℂ) : Prop :=
  ∀ m : Matrix (Fin q) (Fin q) ℂ, Commute (siteOp z m) A

theorem IsTriv.mul {z : Fin n} {A B : Matrix (Reg n q) (Reg n q) ℂ} (hA : IsTriv z A) (hB : IsTriv z B) :
    IsTriv z (A * B) := fun m => (hA m).mul_right (hB m)

/-- Entries of an operator trivial at `z` vanish between strings that differ at `z`. -/
theorem IsTriv.apply_eq_zero {z : Fin n} {A : Matrix (Reg n q) (Reg n q) ℂ} (h : IsTriv z A) {a b : Reg n q}
    (hab : a z ≠ b z) : A a b = 0 := by
  have h0 := congrFun (congrFun (h (Matrix.single (a z) (a z) 1)).eq a) b
  rw [siteOp_mul_apply, mul_siteOp_apply, Finset.sum_eq_single (a z)] at h0
  · simpa [Matrix.single_apply, hab] using h0
  · intro c _ hc
    simp [hc.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A gate that does not touch `z` is trivial at `z`. -/
theorem isTriv_embedGate {e : Edge n} {z : Fin n} (h1 : z ≠ e.1.1) (h2 : z ≠ e.1.2)
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : IsTriv z (embedGate e u) := by
  intro m
  show siteOp z m * embedGate e u = embedGate e u * siteOp z m
  ext x y
  rw [siteOp_mul_apply, mul_siteOp_apply, Finset.sum_eq_single (y z), Finset.sum_eq_single (x z)]
  · rw [embedGate_apply, embedGate_apply]
    have hiff : (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → Function.update x z (y z) k = y k) ↔
        ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = Function.update y z (x z) k := by
      refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_
      by_cases hk : k = z
      · subst hk; simp
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    simp only [hiff, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]
    ring
  · intro c _ hc
    rw [embedGate_apply, ite_eq_right, zero_mul]
    intro h
    have := h z h1 h2
    rw [Function.update_self] at this
    exact hc this.symm
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [embedGate_apply, ite_eq_right, mul_zero]
    intro h
    have := h z h1 h2
    rw [Function.update_self] at this
    exact hc this
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Unitaries that act trivially at `v` -/

/-- An operator that is trivial at `v` has the same entries for every value of `v`. -/
theorem apply_siteIns {v : Fin n} {A : Matrix (Reg n q) (Reg n q) ℂ} (h : IsTriv v A) (a b : Fin q)
    (y y' : OffReg q v) : A (siteIns v a y) (siteIns v a y') = A (siteIns v b y) (siteIns v b y') := by
  have e1 : (siteOp v (Matrix.single b a 1) * A) (siteIns v b y) (siteIns v a y') =
      A (siteIns v a y) (siteIns v a y') := by
    rw [siteOp_mul_apply, Finset.sum_eq_single a]
    · rw [siteIns_self v b y, update_siteIns]
      simp
    · intro c _ hc
      rw [siteIns_self v b y]
      simp [hc.symm]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  have e2 : (A * siteOp v (Matrix.single b a 1)) (siteIns v b y) (siteIns v a y') =
      A (siteIns v b y) (siteIns v b y') := by
    rw [mul_siteOp_apply, Finset.sum_eq_single b]
    · rw [siteIns_self v a y', update_siteIns]
      simp
    · intro c _ hc
      rw [siteIns_self v a y']
      simp [hc.symm]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  have h0 := congrFun (congrFun (h (Matrix.single b a 1)).eq (siteIns v b y)) (siteIns v a y')
  exact e1.symm.trans (h0.trans e2)

/-- **The value on an untouched site**: `F(U) = q^(n−1)`. -/
theorem cornerSum_of_isTriv {v : Fin n} {U : Matrix (Reg n q) (Reg n q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Reg n q) ℂ) (h : IsTriv v U) (a b : Fin q) :
    cornerSum (siteIns v a) (siteIns v b) U = (q : ℂ) ^ (n - 1) := by
  -- the columns of `U` are normalised, and `U` does not change the value of `v`
  have hcol : ∀ y' : OffReg q v,
      ∑ y : OffReg q v, U (siteIns v a y) (siteIns v a y') * star (U (siteIns v a y) (siteIns v a y')) = 1 := by
    intro y'
    have h1 := congrFun (congrFun (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hU) (siteIns v a y'))
      (siteIns v a y')
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    refine Eq.trans ?_ h1
    refine Fintype.sum_of_injective (siteIns v a) (siteIns_injective v a) _ _ (fun x hx => ?_) fun y => ?_
    · have hxv : x v ≠ siteIns v a y' v := by
        rw [siteIns_self]
        intro e
        refine hx ⟨fun j => x j.1, ?_⟩
        funext j
        by_cases hj : j = v
        · rw [hj, siteIns_self, e]
        · rw [siteIns_of_ne _ _ hj]
      change Uᴴ (siteIns v a y') x * U x (siteIns v a y') = 0
      rw [h.apply_eq_zero hxv, mul_zero]
    · rw [Matrix.conjTranspose_apply, mul_comm]
  calc cornerSum (siteIns v a) (siteIns v b) U
      = ∑ y' : OffReg q v, ∑ y : OffReg q v,
          U (siteIns v b y) (siteIns v b y') * star (U (siteIns v a y) (siteIns v a y')) := by
        rw [cornerSum, Fintype.sum_prod_type_right]
    _ = ∑ _y' : OffReg q v, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun y' _ => Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (hcol y')
        rw [apply_siteIns h b a y y']
    _ = (q : ℂ) ^ (n - 1) := by
        rw [Finset.sum_const, Finset.card_univ, card_offReg, nsmul_eq_mul, mul_one, Nat.cast_pow]

/-- A circuit without a gate at `v` is trivial at `v`. -/
theorem isTriv_circuit {L : ℕ} (S : Fin L → Edge n) {v : Fin n} (hS : ∀ t, (S t).1.1 ≠ v ∧ (S t).1.2 ≠ v)
    (g : Fin L → UG (Fin q × Fin q)) : IsTriv v (circuit S g) := by
  unfold circuit
  refine List.prod_induction (IsTriv v) (fun _ _ => IsTriv.mul)
    (fun _ => Commute.one_right _) fun M hM => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hM
  obtain ⟨t, rfl⟩ := hM
  exact isTriv_embedGate (hS t).1.symm (hS t).2.symm _

/-! ## The test vector at a site -/

/-- The coefficients of `F(U)^k` for the site `v` and the values `0`, `1`. -/
def siteVec (hq : 2 ≤ q) (v : Fin n) (k : ℕ) : PReg n q k k × PReg n q k k → ℂ :=
  cornerVec (siteIns v (⟨0, by omega⟩ : Fin q)) (siteIns v (⟨1, by omega⟩ : Fin q)) k

/-- Haar: the average of `|F|^(2k)` is at most `4^k k!`. -/
theorem formAvg_haar_siteVec_le (hq : 2 ≤ q) (v : Fin n) (k : ℕ) :
    formAvg (haar (Reg n q)) (siteVec hq v k) ≤ 4 ^ k * (k.factorial : ℝ) := by
  have h01 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := by
    intro h
    have h' : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  exact formAvg_haar_cornerVec_le (siteIns_injective v _) (siteIns_injective v _) (siteIns_ne v h01) k

/-- **No gate at `v`**: the average of `|F|^(2k)` is `q^(2k(n−1))`. -/
theorem formAvg_circuitLaw_siteVec (hq : 2 ≤ q) {v : Fin n} {L : ℕ} (S : Fin L → Edge n)
    (hS : ∀ t, (S t).1.1 ≠ v ∧ (S t).1.2 ≠ v) (k : ℕ) :
    formAvg (circuitLaw q S) (siteVec hq v k) = ((q : ℝ) ^ (n - 1)) ^ (2 * k) := by
  have hc := continuous_norm_cornerSum_pow (siteIns v (⟨0, by omega⟩ : Fin q)) (siteIns v (⟨1, by omega⟩ : Fin q))
    (2 * k)
  rw [siteVec, formAvg_cornerVec, integral_circuitLaw S hc]
  have h : ∀ g : Fin L → UG (Fin q × Fin q),
      ‖cornerSum (siteIns v (⟨0, by omega⟩ : Fin q)) (siteIns v (⟨1, by omega⟩ : Fin q)) (circuit S g)‖ ^ (2 * k) =
        ((q : ℝ) ^ (n - 1)) ^ (2 * k) := by
    intro g
    rw [cornerSum_of_isTriv (circuit_mem_unitary S g) (isTriv_circuit S hS g), norm_pow, Complex.norm_natCast]
  simp only [h, integral_const, probReal_univ, one_smul]

end StrongKDesign.StrongRelativeOrder

end
