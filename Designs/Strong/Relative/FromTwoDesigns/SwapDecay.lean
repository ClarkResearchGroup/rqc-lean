import Designs.Strong.Relative.FromTwoDesigns.Blocks
import Designs.Strong.Relative.FromTwoDesigns.SwapMoments

/-!
# The purities decay by an exponentially small factor in every strong 2-design

Let `Φ` be the average over a random circuit on two copies, and let `F_A` be the swap of the two copies of the sites outside
`A` (`wallOp A`). Suppose that the circuit is a strong 2-design with relative error `ε`. Then one circuit reduces the purities
by the factor

`θ = n ε / (q^n + 1 - n)`,

which is exponentially small in `n`, also when `ε` is a constant.

1. **The swaps with nonnegative coefficients are closed under `Φ`** (`SwapSum.schedCE`): a gate maps `F_A` to itself or to
   `q/(q²+1) (F_{A ∪ e} + F_{A \ e})`.
2. **One test functional.** `siteMass X` is the sum of the pairings of `X` with the swaps outside one site and with the swaps on
   one site. For `X = F_B - E F_B` it is at least `q^n (q - 1/q) (q^|B| + q^(n-|B|)) (q^n + 1 - n)/(q^n + 1)`
   (`le_siteMass_sub`).
3. The strong error bounds `siteMass (Φ F_B - E F_B)` by `n ε q^n (q - 1/q) (q^|B| + q^(n-|B|)) / (q^n + 1)`
   (`siteMass_schedCE_sub_le`, from `abs_wallPair_sub_le_of_strongRel`). The quotient of the two is `θ`.
4. By step 1 the factor holds for all sums of swaps with nonnegative coefficients, so it holds again after every circuit
   (`SiteContraction`), and for `Φ†` as well (`swapBound_reversed`). Start with the sum of all swaps: this is a multiple of
   the average of a random product state, and all its pairings are positive.

## Main results

* `siteContraction_of_strongRel`: the factor `θ` for one circuit;
* **`purityDecay_concat`**: `T` independent circuits, each a strong 2-design with relative error `ε`, have the rate `θ^T`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign scheduleLaw)

variable {n q : ℕ}

/-! ## Sums of swaps with nonnegative coefficients -/

/-- The sums of the swaps with nonnegative coefficients. -/
inductive SwapSum : TwoMat n q → Prop
  | swap (A : Finset (Fin n)) : SwapSum (wallOp A)
  | add {X Y : TwoMat n q} : SwapSum X → SwapSum Y → SwapSum (X + Y)
  | smul {X : TwoMat n q} (c : ℝ) : 0 ≤ c → SwapSum X → SwapSum ((c : ℂ) • X)

theorem SwapSum.zero : SwapSum (0 : TwoMat n q) := by
  have h := SwapSum.smul 0 le_rfl (SwapSum.swap (q := q) (∅ : Finset (Fin n)))
  rwa [Complex.ofReal_zero, zero_smul] at h

theorem SwapSum.sum {ι : Type*} (s : Finset ι) {f : ι → TwoMat n q} (h : ∀ i, SwapSum (f i)) :
    SwapSum (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem SwapSum.gateCE (hq : 2 ≤ q) (e : Edge n) {X : TwoMat n q} (h : SwapSum X) :
    SwapSum (StrongKDesign.gateCE 2 0 Unit e X) := by
  induction h with
  | swap A =>
    by_cases he : IsConflict A e
    · rw [gateCE_wallOp_cross hq he, show (q : ℂ) / ((q : ℂ) ^ 2 + 1) = (((q : ℝ) / ((q : ℝ) ^ 2 + 1) : ℝ) : ℂ) by
        push_cast; rfl]
      exact .smul _ (by positivity) (.add (.swap _) (.swap _))
    · rw [gateCE_wallOp A e he]
      exact .swap A
  | add _ _ h1 h2 =>
    rw [map_add]
    exact h1.add h2
  | smul c hc _ h1 =>
    rw [map_smul]
    exact h1.smul c hc

theorem SwapSum.chanList (hq : 2 ≤ q) (l : List (Edge n)) {X : TwoMat n q} (h : SwapSum X) :
    SwapSum (StrongKDesign.chanList 2 0 Unit l X) := by
  induction l generalizing X with
  | nil => exact h
  | cons e l ih => exact ih (h.gateCE hq e)

theorem SwapSum.schedCE (hq : 2 ≤ q) (S : RandomSchedule n) {X : TwoMat n q} (h : SwapSum X) :
    SwapSum (StrongKDesign.schedCE 2 0 Unit S X) := by
  rw [schedCE_apply]
  exact .sum _ fun ω => (h.chanList hq (S.sched ω)).smul _ (S.prob_nonneg ω)

/-! ## The pairings of two swaps -/

theorem q_pow_mul_pow_compl (q : ℕ) (A : Finset (Fin n)) : (q : ℝ) ^ A.card * (q : ℝ) ^ Aᶜ.card = (q : ℝ) ^ n := by
  rw [← pow_add, Finset.card_add_card_compl, Fintype.card_fin]

theorem empty_mul_wallOp (A : Finset (Fin n)) : wallOp (q := q) ∅ * wallOp A = wallOp Aᶜ := by
  have h := congrArg conjTranspose (wallOp_mul_empty (q := q) A)
  rwa [conjTranspose_mul, wallOp_conjTranspose, wallOp_conjTranspose, wallOp_conjTranspose] at h

/-- `tr (F_A F_B) = q^n q^|(A ∆ B)ᶜ|`. -/
theorem wallPair_wallOp (A B : Finset (Fin n)) :
    wallPair (wallOp (q := q) B) A = (((q : ℝ) ^ n * (q : ℝ) ^ (symmDiff A B)ᶜ.card : ℝ) : ℂ) := by
  have h := wallOp_mul_wallOp (q := q) Aᶜ Bᶜ
  rw [compl_compl, compl_compl, compl_symmDiff_compl] at h
  rw [wallPair, h, trace_wallOp]
  push_cast
  rfl

/-- `tr (F_A E(F_B))`, with `w = q^|A|`, `w' = q^(n-|A|)`, `y = q^|B|`, `y' = q^(n-|B|)` and `N = q^n`. -/
theorem wallPair_haarCE_wallOp (hq : 2 ≤ q) (hn : 1 ≤ n) (A B : Finset (Fin n)) :
    wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A = (((q : ℝ) ^ n * ((q : ℝ) ^ A.card * ((q : ℝ) ^ n * (q : ℝ) ^ B.card -
      (q : ℝ) ^ Bᶜ.card) + (q : ℝ) ^ Aᶜ.card * ((q : ℝ) ^ n * (q : ℝ) ^ Bᶜ.card - (q : ℝ) ^ B.card)) /
        (((q : ℝ) ^ n) ^ 2 - 1) : ℝ) : ℂ) := by
  have hE := isCondExp_haarCE (n := n) (q := q) 2 0 Unit
  obtain ⟨x, y, hxy⟩ := haarCE_two_mem_span hq hn (wallOp (q := q) B)
  have t1 := hE.trace (wallOp (q := q) B)
  have t2 := hE.trace_mul_of_fixed haarCE_wallOp_empty (wallOp (q := q) B)
  rw [hxy, trace_add, trace_smul, trace_smul, trace_one_two, trace_wallOp, trace_wallOp, Finset.card_empty, pow_zero,
    mul_one, smul_eq_mul, smul_eq_mul] at t1
  rw [hxy, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, wallOp_mul_self, wallOp_mul_empty,
    trace_add, trace_smul, trace_smul, trace_one_two, trace_wallOp, trace_wallOp, Finset.card_empty,
    pow_zero, mul_one, smul_eq_mul, smul_eq_mul] at t2
  have h1 : wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A =
      x * ((q : ℂ) ^ n * (q : ℂ) ^ A.card) + y * ((q : ℂ) ^ n * (q : ℂ) ^ Aᶜ.card) := by
    rw [wallPair, hxy, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, wallOp_mul_empty, trace_add,
      trace_smul, trace_smul, trace_wallOp, trace_wallOp, smul_eq_mul, smul_eq_mul]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hN2 : (2 : ℝ) ≤ (q : ℝ) ^ n := hq2.trans (le_self_pow₀ (by linarith only [hq2]) (by omega))
  have hN : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show q ≠ 0 by omega))
  have hD : ((q : ℂ) ^ n) ^ 2 - 1 ≠ 0 := by
    have h2 : ((q : ℝ) ^ n) ^ 2 - 1 ≠ 0 := by nlinarith only [hN2]
    exact_mod_cast h2
  have t1' : x * (q : ℂ) ^ n + y = (q : ℂ) ^ B.card := mul_left_cancel₀ hN (by linear_combination t1)
  have t2' : x + y * (q : ℂ) ^ n = (q : ℂ) ^ Bᶜ.card := mul_left_cancel₀ hN (by linear_combination t2)
  rw [h1]
  push_cast
  rw [eq_div_iff hD]
  linear_combination ((q : ℂ) ^ n * ((q : ℂ) ^ n * (q : ℂ) ^ A.card - (q : ℂ) ^ Aᶜ.card)) * t1' +
    ((q : ℂ) ^ n * ((q : ℂ) ^ n * (q : ℂ) ^ Aᶜ.card - (q : ℂ) ^ A.card)) * t2'

/-- The part of `tr (F_A E(F_B))` that belongs to traceless operators. -/
theorem re_wallPair_haarCE_sub (hq : 2 ≤ q) (hn : 1 ≤ n) (A B : Finset (Fin n)) :
    (wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A).re - (q : ℝ) ^ A.card * (q : ℝ) ^ B.card =
      ((q : ℝ) ^ n * (q : ℝ) ^ Aᶜ.card - (q : ℝ) ^ A.card) * ((q : ℝ) ^ n * (q : ℝ) ^ Bᶜ.card - (q : ℝ) ^ B.card) /
        (((q : ℝ) ^ n) ^ 2 - 1) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hN2 : (2 : ℝ) ≤ (q : ℝ) ^ n := hq2.trans (le_self_pow₀ (by linarith only [hq2]) (by omega))
  have hD : ((q : ℝ) ^ n) ^ 2 - 1 ≠ 0 := by nlinarith only [hN2]
  rw [wallPair_haarCE_wallOp hq hn, Complex.ofReal_re, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  ring

/-! ## The strong error -/

/-- The average over the circuit moves the pairings of the swaps by at most `ε` times the traceless part of the Haar value. -/
def SwapBound (q : ℕ) (S : RandomSchedule n) (ε : ℝ) : Prop :=
  ∀ A B : Finset (Fin n), |(wallPair (schedCE 2 0 Unit S (wallOp (q := q) B)) A).re -
      (wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A).re| ≤
    ε * ((wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A).re - (q : ℝ) ^ A.card * (q : ℝ) ^ B.card)

theorem swapBound_of_strongRel (hq : 1 ≤ q) {S : RandomSchedule n} {ε : ℝ}
    (h : IsStrongRelativeDesign (scheduleLaw q S) 2 ε) : SwapBound q S ε := fun A B => by
  rw [← groupTwirl_scheduleLaw_parRepA]
  exact abs_wallPair_sub_le_of_strongRel hq h A B

theorem re_wallPair_eq_hsRe (Z : TwoMat n q) (A : Finset (Fin n)) : (wallPair Z A).re = Rqc.hsRe (wallOp A) Z := by
  rw [wallPair, Rqc.hsRe, wallOp_conjTranspose]

/-- The bound is symmetric, so it holds for the adjoint of the average. -/
theorem swapBound_reversed {S : RandomSchedule n} {ε : ℝ} (h : SwapBound q S ε) :
    SwapBound q (reversedSchedule S) ε := fun A B => by
  have h1 : (wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A).re =
      (wallPair (haarCE 2 0 Unit (wallOp (q := q) A)) B).re := by
    rw [wallPair, ← (isCondExp_haarCE (n := n) (q := q) 2 0 Unit).trace_mul, trace_mul_comm]
    rfl
  have h2 : (wallPair (schedCE 2 0 Unit (reversedSchedule S) (wallOp (q := q) B)) A).re =
      (wallPair (schedCE 2 0 Unit S (wallOp (q := q) A)) B).re := by
    rw [re_wallPair_eq_hsRe, re_wallPair_eq_hsRe, hsRe_schedCE, reversedSchedule_reversedSchedule, Rqc.hsRe_symm]
  rw [h1, h2, mul_comm ((q : ℝ) ^ A.card)]
  exact h B A

/-- The averages commute with the multiplication by the global swap. -/
theorem chanList_mul_empty (l : List (Edge n)) (X : TwoMat n q) :
    chanList 2 0 Unit l (X * wallOp ∅) = chanList 2 0 Unit l X * wallOp ∅ := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have h1 : gateCE 2 0 Unit e (wallOp (q := q) (∅ : Finset (Fin n))) = wallOp ∅ :=
      gateCE_wallOp ∅ e fun h => h.elim (fun h => Finset.notMem_empty _ h.1) fun h => Finset.notMem_empty _ h.2
    have h2 := (isCondExp_gateCE (n := n) (q := q) 2 0 Unit e).mul_right X (wallOp ∅)
    rw [h1] at h2
    rw [chanList_cons, chanList_cons, h2, ih]

theorem schedCE_mul_empty (S : RandomSchedule n) (X : TwoMat n q) :
    schedCE 2 0 Unit S (X * wallOp ∅) = schedCE 2 0 Unit S X * wallOp ∅ := by
  rw [schedCE_apply, schedCE_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by rw [chanList_mul_empty, Matrix.smul_mul]

theorem haarCE_mul_empty (X : TwoMat n q) : haarCE 2 0 Unit (X * wallOp ∅) = haarCE 2 0 Unit X * wallOp ∅ := by
  have h := (isCondExp_haarCE (n := n) (q := q) 2 0 Unit).mul_right X (wallOp ∅)
  rwa [haarCE_wallOp_empty] at h

theorem wallPair_mul_empty (X : TwoMat n q) (A : Finset (Fin n)) : wallPair (X * wallOp ∅) Aᶜ = wallPair X A := by
  rw [wallPair, wallPair, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, empty_mul_wallOp, compl_compl]

/-- The bound for the complements. -/
theorem SwapBound.compl {S : RandomSchedule n} {ε : ℝ} (h : SwapBound q S ε) (A B : Finset (Fin n)) :
    |(wallPair (schedCE 2 0 Unit S (wallOp (q := q) B)) A).re - (wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A).re| ≤
      ε * ((wallPair (haarCE 2 0 Unit (wallOp (q := q) Bᶜ)) Aᶜ).re - (q : ℝ) ^ Aᶜ.card * (q : ℝ) ^ Bᶜ.card) := by
  have h1 := h Aᶜ Bᶜ
  have h2 : wallPair (schedCE 2 0 Unit S (wallOp (q := q) Bᶜ)) Aᶜ = wallPair (schedCE 2 0 Unit S (wallOp (q := q) B)) A := by
    rw [← wallOp_mul_empty, schedCE_mul_empty, wallPair_mul_empty]
  have h3 : wallPair (haarCE 2 0 Unit (wallOp (q := q) Bᶜ)) Aᶜ = wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A := by
    rw [← wallOp_mul_empty, haarCE_mul_empty, wallPair_mul_empty]
  rw [h2] at h1
  rw [h3] at h1 ⊢
  exact h1

/-! ## The test functional -/

/-- The sum of the pairings with the swaps outside one site and with the swaps on one site. -/
def siteMass (X : TwoMat n q) : ℝ := ∑ x : Fin n, ((wallPair X {x}).re + (wallPair X {x}ᶜ).re)

theorem wallPair_add (X Y : TwoMat n q) (A : Finset (Fin n)) : wallPair (X + Y) A = wallPair X A + wallPair Y A := by
  rw [wallPair, Matrix.mul_add, trace_add]
  rfl

theorem wallPair_sub (X Y : TwoMat n q) (A : Finset (Fin n)) : wallPair (X - Y) A = wallPair X A - wallPair Y A := by
  rw [wallPair, Matrix.mul_sub, trace_sub]
  rfl

theorem re_wallPair_smul (c : ℝ) (X : TwoMat n q) (A : Finset (Fin n)) :
    (wallPair ((c : ℂ) • X) A).re = c * (wallPair X A).re := by
  rw [wallPair, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

theorem siteMass_add (X Y : TwoMat n q) : siteMass (X + Y) = siteMass X + siteMass Y := by
  simp only [siteMass, wallPair_add, Complex.add_re, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem siteMass_smul (c : ℝ) (X : TwoMat n q) : siteMass ((c : ℂ) • X) = c * siteMass X := by
  simp only [siteMass, re_wallPair_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem siteMass_zero : siteMass (0 : TwoMat n q) = 0 := by
  have h := siteMass_smul 0 (0 : TwoMat n q)
  rwa [Complex.ofReal_zero, zero_smul, zero_mul] at h

theorem re_wallPair_le_siteMass {X : TwoMat n q} (h : ∀ A, 0 ≤ (wallPair X A).re) (x : Fin n) :
    (wallPair X {x}).re ≤ siteMass X :=
  (le_add_of_nonneg_right (h {x}ᶜ)).trans (Finset.single_le_sum
    (f := fun y : Fin n => (wallPair X {y}).re + (wallPair X {y}ᶜ).re) (fun _ _ => add_nonneg (h _) (h _))
    (Finset.mem_univ x))

/-- For sites in `B` and for sites outside `B`: the size of `{x} ∆ B`. -/
theorem q_pow_symmDiff (hq : 1 ≤ q) (x : Fin n) (B : Finset (Fin n)) :
    (q : ℝ) ^ (symmDiff {x} B).card = (if x ∈ B then (q : ℝ) ^ B.card / q else (q : ℝ) ^ B.card * q) ∧
      (q : ℝ) ^ (symmDiff {x} B)ᶜ.card = if x ∈ B then (q : ℝ) ^ Bᶜ.card * q else (q : ℝ) ^ Bᶜ.card / q := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have key : ∀ (C : Finset (Fin n)), x ∈ C → (q : ℝ) ^ (C.erase x).card = (q : ℝ) ^ C.card / q := fun C hx => by
    rw [eq_div_iff hq0, ← pow_succ, Finset.card_erase_add_one hx]
  have key' : ∀ (C : Finset (Fin n)), x ∉ C → (q : ℝ) ^ (insert x C).card = (q : ℝ) ^ C.card * q := fun C hx => by
    rw [Finset.card_insert_of_notMem hx, pow_succ]
  by_cases hx : x ∈ B
  · have h1 : symmDiff {x} B = B.erase x := by
      ext y
      by_cases hy : y = x <;> simp [Finset.mem_symmDiff, hy, hx]
    have h2 : (symmDiff {x} B)ᶜ = insert x Bᶜ := by rw [h1, Finset.compl_erase]
    rw [ite_eq_left hx, ite_eq_left hx, h2, h1, key B hx, key' Bᶜ (by simpa using hx)]
    exact ⟨rfl, rfl⟩
  · have h1 : symmDiff {x} B = insert x B := by
      ext y
      by_cases hy : y = x <;> simp [Finset.mem_symmDiff, hy, hx]
    have h2 : (symmDiff {x} B)ᶜ = Bᶜ.erase x := by rw [h1, Finset.compl_insert]
    rw [ite_eq_right hx, ite_eq_right hx, h2, h1, key' B hx, key Bᶜ (by simpa using hx)]
    exact ⟨rfl, rfl⟩

theorem sum_ite_mem_const (B : Finset (Fin n)) (α β : ℝ) :
    ∑ x : Fin n, (if x ∈ B then α else β) = B.card * α + (n - B.card) * β := by
  have h : ∀ x : Fin n, (if x ∈ B then α else β) = β + if x ∈ B then α - β else 0 := fun x => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- The test functional of a swap. -/
theorem siteMass_wallOp (hq : 1 ≤ q) (B : Finset (Fin n)) : siteMass (wallOp (q := q) B) =
    (q : ℝ) ^ n * (B.card * ((q : ℝ) ^ Bᶜ.card * q + (q : ℝ) ^ B.card / q) +
      (n - B.card) * ((q : ℝ) ^ Bᶜ.card / q + (q : ℝ) ^ B.card * q)) := by
  have h : ∀ x : Fin n, (wallPair (wallOp (q := q) B) {x}).re + (wallPair (wallOp (q := q) B) {x}ᶜ).re =
      if x ∈ B then (q : ℝ) ^ n * ((q : ℝ) ^ Bᶜ.card * q + (q : ℝ) ^ B.card / q)
        else (q : ℝ) ^ n * ((q : ℝ) ^ Bᶜ.card / q + (q : ℝ) ^ B.card * q) := fun x => by
    have h1 : (symmDiff ({x} : Finset (Fin n))ᶜ B)ᶜ = symmDiff {x} B := by
      ext y
      by_cases hy : y = x <;> by_cases hy' : y ∈ B <;> simp_all [Finset.mem_symmDiff]
    rw [wallPair_wallOp, wallPair_wallOp, h1, (q_pow_symmDiff hq x B).1, (q_pow_symmDiff hq x B).2, Complex.ofReal_re,
      Complex.ofReal_re]
    split_ifs <;> ring
  rw [siteMass, Finset.sum_congr rfl fun x _ => h x, sum_ite_mem_const]
  ring

/-- The test functional of the Haar average of a swap. -/
theorem siteMass_haarCE_wallOp (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) :
    siteMass (haarCE 2 0 Unit (wallOp (q := q) B)) = (q : ℝ) ^ n * (n * (q + (q : ℝ) ^ n / q) *
      ((q : ℝ) ^ B.card + (q : ℝ) ^ Bᶜ.card) / ((q : ℝ) ^ n + 1)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith only [hq2]
  have hN2 : (2 : ℝ) ≤ (q : ℝ) ^ n := hq2.trans (le_self_pow₀ (by linarith only [hq2]) (by omega))
  have h : ∀ x : Fin n, (wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) {x}).re +
      (wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) {x}ᶜ).re = (q : ℝ) ^ n * ((q + (q : ℝ) ^ n / q) *
        ((q : ℝ) ^ B.card + (q : ℝ) ^ Bᶜ.card) / ((q : ℝ) ^ n + 1)) := fun x => by
    have h1 : (q : ℝ) ^ ({x} : Finset (Fin n))ᶜ.card = (q : ℝ) ^ n / q := by
      rw [eq_div_iff hq0, ← q_pow_mul_pow_compl q {x}, Finset.card_singleton, pow_one, mul_comm]
    rw [wallPair_haarCE_wallOp hq hn, wallPair_haarCE_wallOp hq hn, compl_compl, h1, Finset.card_singleton, pow_one,
      Complex.ofReal_re, Complex.ofReal_re]
    generalize (q : ℝ) ^ n = N at *
    have hD : N ^ 2 - 1 ≠ 0 := by nlinarith only [hN2]
    have hD' : N + 1 ≠ 0 := by linarith only [hN2]
    rw [← add_div, ← mul_div_assoc, div_eq_div_iff hD hD']
    ring
  rw [siteMass, Finset.sum_congr rfl fun x _ => h x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The test functional is large on `F_B - E F_B`.** -/
theorem le_siteMass_sub (hq : 2 ≤ q) (hn : 1 ≤ n) {B : Finset (Fin n)} (hB : ¬ Absorbed B) :
    (q : ℝ) ^ n * ((q - 1 / q) * ((q : ℝ) ^ B.card + (q : ℝ) ^ Bᶜ.card) * ((q : ℝ) ^ n + 1 - n) / ((q : ℝ) ^ n + 1)) ≤
      siteMass (wallOp (q := q) B - haarCE 2 0 Unit (wallOp B)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith only [hq2]
  have e : siteMass (wallOp (q := q) B - haarCE 2 0 Unit (wallOp B)) =
      siteMass (wallOp (q := q) B) - siteMass (haarCE 2 0 Unit (wallOp (q := q) B)) := by
    rw [eq_sub_iff_add_eq, ← siteMass_add, sub_add_cancel]
  have hb1 : (1 : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hB (Or.inl h))
  have hb2 : (1 : ℝ) ≤ n - B.card := by
    have h1 : 1 ≤ Bᶜ.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h =>
      hB (Or.inr (Finset.compl_eq_empty_iff B |>.1 h)))
    have h2 : (B.card : ℝ) + Bᶜ.card = n := by exact_mod_cast (Finset.card_add_card_compl B).trans (Fintype.card_fin n)
    have h3 : (1 : ℝ) ≤ Bᶜ.card := by exact_mod_cast h1
    linarith only [h2, h3]
  rw [e, siteMass_wallOp (by omega), siteMass_haarCE_wallOp hq hn, ← mul_sub]
  have hN0 : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hy : (0 : ℝ) ≤ (q : ℝ) ^ B.card := by positivity
  have hy' : (0 : ℝ) ≤ (q : ℝ) ^ Bᶜ.card := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hN0.le
  generalize (q : ℝ) ^ n = N at *
  generalize (q : ℝ) ^ B.card = y at *
  generalize (q : ℝ) ^ Bᶜ.card = y' at *
  generalize (B.card : ℝ) = b at *
  have hN1 : N + 1 ≠ 0 := by linarith only [hN0]
  have h1 : b * (y' * q + y / q) + (n - b) * (y' / q + y * q) - n * (q + N / q) * (y + y') / (N + 1) -
      (q - 1 / q) * (y + y') * (N + 1 - n) / (N + 1) = (q - 1 / q) * ((b - 1) * y' + (n - b - 1) * y) := by
    field_simp
    ring
  have h2 : 0 ≤ (q - 1 / q : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ (by linarith only [hq2])]
    nlinarith only [hq2]
  have h3 : 0 ≤ (b - 1) * y' + (n - b - 1) * y :=
    add_nonneg (mul_nonneg (by linarith only [hb1]) hy') (mul_nonneg (by linarith only [hb2]) hy)
  linarith only [h1, mul_nonneg h2 h3]

/-- **The strong error bounds the test functional after the circuit.** -/
theorem siteMass_schedCE_sub_le (hq : 2 ≤ q) (hn : 1 ≤ n) {S : RandomSchedule n} {ε : ℝ} (h : SwapBound q S ε)
    (B : Finset (Fin n)) : siteMass (schedCE 2 0 Unit S (wallOp (q := q) B) - haarCE 2 0 Unit (wallOp B)) ≤
      n * ε * ((q : ℝ) ^ n * ((q - 1 / q) * ((q : ℝ) ^ B.card + (q : ℝ) ^ Bᶜ.card) / ((q : ℝ) ^ n + 1))) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith only [hq2]
  have hN2 : (2 : ℝ) ≤ (q : ℝ) ^ n := hq2.trans (le_self_pow₀ (by linarith only [hq2]) (by omega))
  have h1 : ∀ x : Fin n, (wallPair (schedCE 2 0 Unit S (wallOp (q := q) B) - haarCE 2 0 Unit (wallOp B)) {x}).re +
      (wallPair (schedCE 2 0 Unit S (wallOp (q := q) B) - haarCE 2 0 Unit (wallOp B)) {x}ᶜ).re ≤
        ε * ((q : ℝ) ^ n * ((q - 1 / q) * ((q : ℝ) ^ B.card + (q : ℝ) ^ Bᶜ.card) / ((q : ℝ) ^ n + 1))) := fun x => by
    have h2 : (q : ℝ) ^ ({x} : Finset (Fin n))ᶜ.card = (q : ℝ) ^ n / q := by
      rw [eq_div_iff hq0, ← q_pow_mul_pow_compl q {x}, Finset.card_singleton, pow_one, mul_comm]
    have h3 := (le_abs_self _).trans (h.compl {x} B)
    have h4 := (le_abs_self _).trans (h {x}ᶜ B)
    rw [re_wallPair_haarCE_sub hq hn, compl_compl, compl_compl, h2, Finset.card_singleton, pow_one] at h3
    rw [re_wallPair_haarCE_sub hq hn, compl_compl, h2, Finset.card_singleton, pow_one] at h4
    rw [wallPair_sub, wallPair_sub, Complex.sub_re, Complex.sub_re]
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    generalize (q : ℝ) ^ n = N at *
    have hD : N ^ 2 - 1 ≠ 0 := by nlinarith only [hN2]
    have hD' : N + 1 ≠ 0 := by linarith only [hN2]
    rw [← mul_add, ← add_div]
    congr 1
    rw [← mul_div_assoc, div_eq_div_iff hD hD']
    field_simp
    ring
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The factor for one circuit -/

/-- The circuit reduces the test functional by the factor `θ`, for all sums of swaps with nonnegative coefficients. -/
def SiteContraction (q : ℕ) (S : RandomSchedule n) (θ : ℝ) : Prop :=
  ∀ X : TwoMat n q, SwapSum X →
    siteMass (schedCE 2 0 Unit S X - haarCE 2 0 Unit X) ≤ θ * siteMass (X - haarCE 2 0 Unit X)

theorem siteContraction_of_swapBound (hq : 2 ≤ q) (hn : 1 ≤ n) {S : RandomSchedule n} {ε : ℝ} (hε : 0 ≤ ε)
    (h : SwapBound q S ε) : SiteContraction q S (n * ε / ((q : ℝ) ^ n + 1 - n)) := by
  intro X hX
  induction hX with
  | swap B =>
    by_cases hB : Absorbed B
    · have h1 : haarCE 2 0 Unit (wallOp (q := q) B) = wallOp B := by
        rcases hB with rfl | rfl
        · exact haarCE_wallOp_empty
        · rw [wallOp_univ]
          exact (isCondExp_haarCE (n := n) (q := q) 2 0 Unit).map_one
      have h2 := schedCE_haarCE 2 0 Unit S (wallOp (q := q) B)
      rw [h1] at h2
      rw [h1, h2, sub_self, siteMass_zero, mul_zero]
    · have hNn : (0 : ℝ) < (q : ℝ) ^ n + 1 - n := by
        have h1 : (n : ℝ) < (q : ℝ) ^ n := by exact_mod_cast Nat.lt_pow_self (by omega : 1 < q)
        linarith only [h1]
      have hN1 : (0 : ℝ) < (q : ℝ) ^ n + 1 := by positivity
      have hθ : 0 ≤ n * ε / ((q : ℝ) ^ n + 1 - n) := by positivity
      refine (siteMass_schedCE_sub_le hq hn h B).trans (le_of_eq_of_le ?_
        (mul_le_mul_of_nonneg_left (le_siteMass_sub hq hn hB) hθ))
      field_simp
  | add _ _ h1 h2 =>
    rw [map_add, map_add, add_sub_add_comm, add_sub_add_comm, siteMass_add, siteMass_add, mul_add]
    exact add_le_add h1 h2
  | smul c hc _ h1 =>
    rw [map_smul, map_smul, ← smul_sub, ← smul_sub, siteMass_smul, siteMass_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 hc

/-- **One circuit that is a strong 2-design reduces the purities by the factor `n ε / (q^n + 1 - n)`**, in both
directions. -/
theorem siteContraction_of_strongRel (hq : 2 ≤ q) (hn : 1 ≤ n) {S : RandomSchedule n} {ε : ℝ} (hε : 0 ≤ ε)
    (h : IsStrongRelativeDesign (scheduleLaw q S) 2 ε) :
    SiteContraction q S (n * ε / ((q : ℝ) ^ n + 1 - n)) ∧
      SiteContraction q (reversedSchedule S) (n * ε / ((q : ℝ) ^ n + 1 - n)) :=
  have h1 := swapBound_of_strongRel (by omega) h
  ⟨siteContraction_of_swapBound hq hn hε h1, siteContraction_of_swapBound hq hn hε (swapBound_reversed h1)⟩

/-! ## Many circuits -/

/-- The composition of two averages has the product of the factors. -/
theorem SiteContraction.comp (hq : 2 ≤ q) {A B S : RandomSchedule n} {a b : ℝ} (hb : 0 ≤ b) (hA : SiteContraction q A a)
    (hB : SiteContraction q B b)
    (hS : ∀ X : TwoMat n q, schedCE 2 0 Unit S X = schedCE 2 0 Unit B (schedCE 2 0 Unit A X)) :
    SiteContraction q S (b * a) := by
  intro X hX
  have h1 := hB _ (hX.schedCE hq A)
  rw [haarCE_schedCE] at h1
  rw [hS, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (hA X hX) hb)

theorem siteContraction_concat (hq : 2 ≤ q) {θ : ℝ} (hθ : 0 ≤ θ) (Bs : List (RandomSchedule n))
    (h : ∀ B ∈ Bs, SiteContraction q B θ ∧ SiteContraction q (reversedSchedule B) θ) :
    SiteContraction q (RandomSchedule.concat Bs) (θ ^ Bs.length) ∧
      SiteContraction q (reversedSchedule (RandomSchedule.concat Bs)) (θ ^ Bs.length) := by
  induction Bs with
  | nil =>
    have h1 : SiteContraction q (RandomSchedule.fixed ([] : List (Edge n))) (θ ^ 0) := fun X _ => by
      rw [schedCE_fixed_nil, pow_zero, one_mul]
    exact ⟨h1, h1⟩
  | cons B Bs ih =>
    obtain ⟨h1, h2⟩ := ih fun C hC => h C (List.mem_cons_of_mem _ hC)
    obtain ⟨h3, h4⟩ := h B List.mem_cons_self
    rw [List.length_cons]
    constructor
    · rw [pow_succ]
      exact h3.comp hq (pow_nonneg hθ _) h1 (schedCE_append 2 0 Unit B (RandomSchedule.concat Bs))
    · rw [pow_succ']
      exact h2.comp hq hθ h4 (schedCE_reversed_append 2 0 Unit B (RandomSchedule.concat Bs))

/-- After `m` round trips the test functional is smaller by the factor `θ^(2m)`. -/
theorem siteMass_schedSq_pow_le (hq : 2 ≤ q) {S : RandomSchedule n} {θ : ℝ} (hθ : 0 ≤ θ) (h : SiteContraction q S θ)
    (h' : SiteContraction q (reversedSchedule S) θ) {X : TwoMat n q} (hX : SwapSum X) (m : ℕ) :
    SwapSum ((schedSq 2 0 Unit S ^ m) X) ∧ siteMass ((schedSq 2 0 Unit S ^ m) X - haarCE 2 0 Unit X) ≤
      θ ^ (2 * m) * siteMass (X - haarCE 2 0 Unit X) := by
  induction m with
  | zero =>
    refine ⟨hX, le_of_eq ?_⟩
    rw [Nat.mul_zero, pow_zero, pow_zero, one_mul, Module.End.one_apply]
  | succ m ih =>
    rw [schedSq_pow_succ]
    have h1 := ih.1.schedCE hq S
    refine ⟨h1.schedCE hq (reversedSchedule S), ?_⟩
    have h2 := h' _ h1
    have h3 := h _ ih.1
    rw [haarCE_schedCE, haarCE_schedSq_pow] at h2
    rw [haarCE_schedSq_pow] at h3
    calc _ ≤ _ := h2
      _ ≤ θ * (θ * (θ ^ (2 * m) * siteMass (X - haarCE 2 0 Unit X))) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left ih.2 hθ)) hθ
      _ = _ := by ring

/-! ## The start -/

/-- The sum of all swaps. -/
def allSwaps (n q : ℕ) : TwoMat n q := ∑ B : Finset (Fin n), wallOp B

/-- The pairings of the sum of all swaps with the swaps are equal. -/
theorem wallPair_allSwaps (q : ℕ) (A : Finset (Fin n)) : wallPair (allSwaps n q) A =
    ((∑ B : Finset (Fin n), (q : ℝ) ^ n * (q : ℝ) ^ B.card : ℝ) : ℂ) := by
  have h1 : Function.Involutive fun B : Finset (Fin n) => (symmDiff A B)ᶜ := fun B => by
    ext x
    simp only [Finset.mem_compl, Finset.mem_symmDiff]
    tauto
  have h2 := h1.bijective.sum_comp fun B : Finset (Fin n) => (((q : ℝ) ^ n * (q : ℝ) ^ B.card : ℝ) : ℂ)
  rw [wallPair, allSwaps, Finset.mul_sum, trace_sum, Complex.ofReal_sum]
  exact (Finset.sum_congr rfl fun B _ => wallPair_wallOp A B).trans h2

/-- The pairings of the sum of all swaps, without its Haar average, are those of a product state up to a constant. -/
theorem re_wallPair_allSwaps_sub [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) (A : Finset (Fin n)) :
    (wallPair (allSwaps n q - haarCE 2 0 Unit (allSwaps n q)) A).re =
      (∑ B : Finset (Fin n), (q : ℝ) ^ n * (q : ℝ) ^ B.card) * (wallPair (purityExcess n q) A).re := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∑ B : Finset (Fin n), (q : ℝ) ^ n * (q : ℝ) ^ B.card := ⟨_, rfl⟩
  have hc0 : (c : ℂ) ≠ 0 := by
    have h1 : 0 < c := by
      rw [hc]
      exact Finset.sum_pos (fun B _ => by positivity) Finset.univ_nonempty
    exact_mod_cast h1.ne'
  have hp : ∀ A : Finset (Fin n), wallPair (allSwaps n q) A = (c : ℂ) := fun A => by rw [hc, wallPair_allSwaps]
  have h2 := trace_wallOp_haarCE hq hn Aᶜ (((c⁻¹ : ℝ) : ℂ) • allSwaps n q) (by
      have h3 := hp Finset.univ
      rw [wallPair, wallOp_univ, Matrix.one_mul] at h3
      rw [trace_smul, h3, smul_eq_mul, Complex.ofReal_inv, inv_mul_cancel₀ hc0]) (by
      have h3 := hp ∅
      rw [wallPair] at h3
      rw [Matrix.mul_smul, trace_smul, h3, smul_eq_mul, Complex.ofReal_inv, inv_mul_cancel₀ hc0])
  rw [compl_compl, map_smul] at h2
  have h4 := re_wallPair_smul c⁻¹ (haarCE 2 0 Unit (allSwaps n q)) A
  rw [wallPair, h2] at h4
  have hc1 : c ≠ 0 := fun h => hc0 (by rw [h, Complex.ofReal_zero])
  rw [wallPair_sub, Complex.sub_re, hp, Complex.ofReal_re, wallPair_purityExcess hq hn, ← hc, h4]
  field_simp

/-- **The rate for many circuits.** `T` independent random circuits, run one after the other, each a strong 2-design with
relative error `ε`: the purities decay with the rate `(n ε / (q^n + 1 - n))^T`. -/
theorem purityDecay_concat (hq : 2 ≤ q) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (Bs : List (RandomSchedule n))
    (h : ∀ B ∈ Bs, IsStrongRelativeDesign (scheduleLaw q B) 2 ε) :
    PurityDecay q (RandomSchedule.concat Bs) ((n * ε / ((q : ℝ) ^ n + 1 - n)) ^ Bs.length) := by
  have : NeZero q := ⟨by omega⟩
  have hNn : (0 : ℝ) < (q : ℝ) ^ n + 1 - n := by
    have h1 : (n : ℝ) < (q : ℝ) ^ n := by exact_mod_cast Nat.lt_pow_self (by omega : 1 < q)
    linarith only [h1]
  have hθ : 0 ≤ n * ε / ((q : ℝ) ^ n + 1 - n) := by positivity
  obtain ⟨h1, h2⟩ := siteContraction_concat hq hθ Bs fun B hB => siteContraction_of_strongRel hq hn hε (h B hB)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∑ B : Finset (Fin n), (q : ℝ) ^ n * (q : ℝ) ^ B.card := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact Finset.sum_pos (fun B _ => by positivity) Finset.univ_nonempty
  have hZ : ∀ A, (wallPair (allSwaps n q - haarCE 2 0 Unit (allSwaps n q)) A).re = c * (wallPair (purityExcess n q) A).re :=
    fun A => by rw [hc, re_wallPair_allSwaps_sub hq hn]
  have hnn : ∀ A, 0 ≤ (wallPair (allSwaps n q - haarCE 2 0 Unit (allSwaps n q)) A).re := fun A => by
    rw [hZ]
    exact mul_nonneg hc0.le (wallPair_purityExcess_nonneg hq A)
  have hsum : SwapSum (allSwaps n q) := .sum _ fun B => .swap B
  have hfix : ∀ m : ℕ, (schedSq 2 0 Unit (RandomSchedule.concat Bs) ^ m) (haarCE 2 0 Unit (allSwaps n q)) =
      haarCE 2 0 Unit (allSwaps n q) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [schedSq_pow_succ, ih, schedCE_haarCE, schedCE_haarCE]
  have hm0 : ∀ (m : ℕ) (A : Finset (Fin n)), 0 ≤ (wallPair ((schedSq 2 0 Unit (RandomSchedule.concat Bs) ^ m)
      (allSwaps n q - haarCE 2 0 Unit (allSwaps n q))) A).re := fun m => by
    induction m with
    | zero => exact hnn
    | succ m ih =>
      rw [schedSq_pow_succ]
      exact re_wallPair_schedCE_nonneg hq _ (re_wallPair_schedCE_nonneg hq _ ih)
  refine ⟨allSwaps n q - haarCE 2 0 Unit (allSwaps n q), hnn, fun A hA => ?_, siteMass (allSwaps n q - haarCE 2 0 Unit
    (allSwaps n q)), Finset.sum_nonneg fun x _ => add_nonneg (hnn _) (hnn _), fun m x => ?_⟩
  · rw [hZ]
    exact mul_pos hc0 (wallPair_purityExcess_pos hq hA)
  · have h3 := (siteMass_schedSq_pow_le hq (pow_nonneg hθ _) h1 h2 hsum m).2
    have h4 := (map_sub (schedSq 2 0 Unit (RandomSchedule.concat Bs) ^ m) (allSwaps n q)
      (haarCE 2 0 Unit (allSwaps n q))).trans (congrArg _ (hfix m))
    exact ((re_wallPair_le_siteMass (hm0 m) x).trans_eq (congrArg siteMass h4)).trans (h3.trans_eq (mul_comm _ _))

end StrongKDesign

end
