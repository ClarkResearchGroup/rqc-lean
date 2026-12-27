import Designs.LowerBounds.RelativeMixed.Proof
import Designs.TwoCopies.Criteria.ScheduleAverages
import Misc.Designs.Sharpenings.GridStrongRel.Rate
import Misc.Designs.Sharpenings.GridWeak.Conflicts

/-!
# Grid brickwork, strong relative error: the lower bound on the depth, with the term `log (1/ε)`

`nontrivWeight q C = q^(-|C|)` for a set `C` other than `∅` and the set of all sites. A strong relative-error design
makes the weight `schedAct q S (nontrivWeight q) {y}` as small as `ε q^(-2n)`, up to factors of order `n`. On the other
hand, one block of `s` periods returns at least the fraction `κ` of this weight to every set that is not almost full,
where `2 n κ` is a lower bound for the one-site probability of the block. So the weight decays at most like `κ` per
block, which gives a lower bound on the depth.

## Main results

* `suppKernel_le_of_design`: from any start the support ends on the site `y` with probability at most
  `(1 + ε) pihat {y}`. Hence `siteRow_le_of_design` and `weight_le_of_design`.
* `schedAct_nontrivWeight_le`: gates do not increase the weight; `schedAct_nontrivWeight_ge`: the estimate for a block.
* `le_suppKernel_reach`: in `D L` periods the support moves from any site to any other with probability at least
  `(q² + 1)^(-(4 D + 1) D L)`.
* `depth_ge_of_design`: the lower bound on the depth, for all orders `k ≥ 2` and all `0 < ε ≤ 1`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridSharp

open BlockEquilibration (eta)
open WeakRelativeLower (schedAct schedAct_cons)
open StrongKDesign (siteProb IsSiteRate SecRelUpper randLaw randLaw_fixed isStrongRelativeDesign_circuitLaw_iff)
open StrongKDesign.RelativeMixed (inside mem_inside_iff_supp exists_supp_eq mean_le_haar pcCoeff sum_pcCoeff sum_haar
  integral_pc_sq)
open GridWeak (dg dg_lt dg_ext st dg_st_self dg_st_ne st_dg st_st exists_gate)

variable {n L D : ℕ}

/-! ## The support chain under a design -/

private theorem one_lt_cast {q : ℕ} (hq : 2 ≤ q) : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)

private theorem four_le_sq {q : ℕ} (hq : 2 ≤ q) : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith only [h]

private theorem one_lt_sq_pow {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : (1 : ℝ) < ((q : ℝ) ^ 2) ^ n :=
  one_lt_pow₀ (by linarith only [four_le_sq hq]) (by omega)

private theorem kernel_nonneg {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) (A B : Finset (Fin n)) :
    0 ≤ suppKernel q S.get A B := by
  have h : ∀ m : Fin S.length → Graphical.Mark,
      (0 : ℝ) ≤ if Graphical.suppMap S.get m A = B then 1 else 0 := fun m => by split_ifs <;> norm_num
  rw [Graphical.suppKernel_apply]
  exact sum_nonneg fun m _ => mul_nonneg (Graphical.wtSeq_nonneg hq m) (h m)

private theorem kernel_reverse {q : ℕ} (hq : 2 ≤ q) (S : List (Edge n)) (x y : Fin n) :
    suppKernel q S.reverse.get {x} {y} = suppKernel q S.get {y} {x} := by
  have h := suppKernel_reverse q S {y} {x}
  simp only [Graphical.rho, Finset.card_singleton, pow_one] at h
  exact (mul_left_cancel₀ (by linarith only [four_le_sq hq] : (0 : ℝ) < (q : ℝ) ^ 2 - 1).ne' h).symm

private theorem pihat_singleton (q : ℕ) (y : Fin n) :
    pihat q n {y} = ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2) ^ n - 1) := by
  rw [pihat, ite_eq_right (Finset.singleton_ne_empty y), Finset.card_singleton, pow_one, pow_mul]

/-- **One query to `U` and one to `Ū`**: under a design the support started from any nonempty set ends on the site `y`
with probability at most `1 + ε` times the stationary one. -/
theorem suppKernel_le_of_design {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {S : List (Edge n)} {ε : ℝ}
    (h : ApproxDesign.IsStrongRelativeDesign (ApproxDesign.circuitLaw q S.get) k ε) {T : Finset (Fin n)}
    (hT : T.Nonempty) (y : Fin n) : suppKernel q S.get T {y} ≤ (1 + ε) * pihat q n {y} := by
  have : NeZero q := ⟨by omega⟩
  have hn : 1 ≤ n := by
    have := y.2
    omega
  obtain ⟨X, hX, hlaw⟩ : ∃ X : RandomSchedule n, (∀ f : List (Edge n) → ℝ, X.mean f = f S) ∧
      randLaw q X = StrongKDesign.lawAvg (q := q) S.get := by
    refine ⟨RandomSchedule.fixed S, RandomSchedule.mean_fixed S, ?_⟩
    have h1 := randLaw_fixed (q := q) S.get
    rwa [List.ofFn_get] at h1
  have hrel : SecRelUpper (randLaw q X) 1 1 (1 + ε) := by
    rw [hlaw]
    exact ((isStrongRelativeDesign_circuitLaw_iff (by omega) S.get k ε).1 h 1 1 (by omega)).2
  obtain ⟨s, hsT⟩ := exists_supp_eq hq T
  have hs : s ≠ 0 := fun h0 => hT.ne_empty (hsT.symm.trans ((supp_eq_empty_iff s).2 h0))
  have hsum := Finset.sum_le_sum (s := inside q {y}) fun a _ => mean_le_haar hrel (pcCoeff (pauli s) a)
  simp only [sum_pcCoeff] at hsum
  rw [← Finset.mul_sum, sum_haar hq hn {y} hs, ← X.mean_sum] at hsum
  simp only [integral_pc_sq hq] at hsum
  have h2 : ∑ a ∈ inside q {y}, circuitKernel S.get s a ≤
      (1 + ε) * ((((q : ℝ) ^ 2) ^ ({y} : Finset (Fin n)).card - 1) / (((q : ℝ) ^ 2) ^ n - 1)) :=
    (hX fun S' => ∑ a ∈ inside q {y}, circuitKernel S'.get s a).symm.trans_le hsum
  have hmem : ∀ a : PString n q, a ∈ inside q {y} ↔ supp a = {y} := by
    intro a
    rw [mem_inside_iff_supp]
    constructor
    · rintro ⟨a1, a2⟩
      refine (Finset.subset_singleton_iff.1 fun i hi => ?_).resolve_left a1.ne_empty
      by_contra hne
      exact Finset.disjoint_left.1 a2 hi (Finset.mem_compl.2 hne)
    · intro a1
      rw [a1]
      exact ⟨Finset.singleton_nonempty y, Finset.disjoint_left.2 fun i hi hic => Finset.mem_compl.1 hic hi⟩
  have h3 : ∑ a ∈ inside q {y}, circuitKernel S.get s a = suppKernel q S.get T {y} := by
    have h4 := sum_circuitKernel_supp hq S.get s fun U => if U = {y} then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h4
    rw [← hsT, ← h4, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun a => ?_) fun _ _ => rfl
    rw [hmem a, Finset.mem_filter]
    exact ⟨fun h' => ⟨Finset.mem_univ a, h'⟩, fun h' => h'.2⟩
  rw [h3, Finset.card_singleton, pow_one, ← pihat_singleton q y] at h2
  exact h2

private theorem siteRow_le_card_mul {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {S : List (Edge n)} {ε : ℝ}
    (h : ApproxDesign.IsStrongRelativeDesign (ApproxDesign.circuitLaw q S.get) k ε) (x : Fin n) :
    siteRow q S x ≤ n * ((1 + ε) * pihat q n {x}) := by
  unfold siteRow
  calc ∑ y, suppKernel q S.reverse.get {x} {y} ≤ ∑ _y : Fin n, (1 + ε) * pihat q n {x} :=
        Finset.sum_le_sum fun y _ =>
          (kernel_reverse hq S x y).le.trans (suppKernel_le_of_design hq hk h (Finset.singleton_nonempty y) x)
    _ = n * ((1 + ε) * pihat q n {x}) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A strong relative design makes the one-site probability small, for every circuit. -/
theorem siteRow_le_of_design {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {S : List (Edge n)} {ε : ℝ} (hε : ε ≤ 1)
    (h : ApproxDesign.IsStrongRelativeDesign (ApproxDesign.circuitLaw q S.get) k ε) (x : Fin n) :
    siteRow q S x * (((q : ℝ) ^ 2) ^ n - 1) ≤ 2 * n * (q : ℝ) ^ 4 := by
  have hn : 1 ≤ n := by
    have := x.2
    omega
  have hP : 0 < ((q : ℝ) ^ 2) ^ n - 1 := by linarith only [one_lt_sq_pow hq hn]
  have h4 := four_le_sq hq
  have hp : pihat q n {x} * (((q : ℝ) ^ 2) ^ n - 1) = (q : ℝ) ^ 2 - 1 := by
    rw [pihat_singleton, div_mul_cancel₀ _ hP.ne']
  have h1 := mul_le_mul_of_nonneg_right (siteRow_le_card_mul hq hk h x) hP.le
  have h2 : (1 + ε) * ((q : ℝ) ^ 2 - 1) ≤ 2 * ((q : ℝ) ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (by linarith only [hε]) (by linarith only [h4])
  have h3 : 2 * ((q : ℝ) ^ 2 - 1) ≤ 2 * (q : ℝ) ^ 4 := by
    nlinarith only [sq_nonneg ((q : ℝ) ^ 2 - 1), sq_nonneg (q : ℝ)]
  calc siteRow q S x * (((q : ℝ) ^ 2) ^ n - 1)
      ≤ n * ((1 + ε) * pihat q n {x}) * (((q : ℝ) ^ 2) ^ n - 1) := h1
    _ = n * ((1 + ε) * ((q : ℝ) ^ 2 - 1)) := by rw [← hp]; ring
    _ ≤ n * (2 * (q : ℝ) ^ 4) := mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg n)
    _ = 2 * n * (q : ℝ) ^ 4 := by ring

/-! ## The weight -/

/-- `q^(-|C|)` if `C` is neither empty nor the set of all sites, and `0` otherwise. -/
def nontrivWeight (q : ℝ) (C : Finset (Fin n)) : ℝ := nontriv C * (q ^ C.card)⁻¹

private theorem weight_of_trivial (q : ℝ) {C : Finset (Fin n)} (h : C = ∅ ∨ C = univ) : nontrivWeight q C = 0 := by
  rw [nontrivWeight, nontriv_of_trivial h, zero_mul]

private theorem weight_of_not (q : ℝ) {C : Finset (Fin n)} (h : ¬ (C = ∅ ∨ C = univ)) :
    nontrivWeight q C = (q ^ C.card)⁻¹ := by
  rw [nontrivWeight, nontriv_of_not h, one_mul]

private theorem weight_nonneg {q : ℝ} (hq : 0 < q) (C : Finset (Fin n)) : 0 ≤ nontrivWeight q C :=
  mul_nonneg (nontriv_nonneg C) (inv_nonneg.2 (pow_pos hq _).le)

private theorem schedAct_comb (q : ℝ) (S : List (Edge n)) (a b : ℝ) (F G : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    schedAct q S (fun C => a * F C - b * G C) A = a * schedAct q S F A - b * schedAct q S G A :=
  (schedAct_sub q S (fun C => a * F C) (fun C => b * G C) A).trans
    (congrArg₂ (fun u v : ℝ => u - v) (schedAct_const_mul q S a F A) (schedAct_const_mul q S b G A))

private theorem inv_pow_alg {q : ℝ} (hq : 0 < q) (m : ℕ) :
    eta q / 2 * ((q ^ (m + 1 + 1))⁻¹ + (q ^ m)⁻¹) = (q ^ (m + 1))⁻¹ := by
  have hD : q ^ 2 + 1 ≠ 0 := by positivity
  have h1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  have e1 : (q ^ (m + 1))⁻¹ = (q ^ m)⁻¹ * q⁻¹ := by rw [pow_succ, mul_inv]
  have e2 : (q ^ (m + 1 + 1))⁻¹ = (q ^ m)⁻¹ * q⁻¹ * q⁻¹ := by rw [pow_succ, mul_inv, e1]
  rw [e2, e1]
  unfold eta
  rw [div_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hD two_ne_zero)]
  linear_combination (2 * (q ^ m)⁻¹ * q⁻¹ - 2 * (q ^ m)⁻¹ * q) * h1

/-- The function `C ↦ q^(-|C|)` is invariant. -/
private theorem schedAct_inv_pow_card {q : ℝ} (hq : 0 < q) (S : List (Edge n)) (A : Finset (Fin n)) :
    schedAct q S (fun C => (q ^ C.card)⁻¹) A = (q ^ A.card)⁻¹ := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    have h : schedAct q S (fun C => (q ^ C.card)⁻¹) = fun C => (q ^ C.card)⁻¹ := funext ih
    rw [schedAct_cons, h]
    by_cases hc : IsConflict A e
    · obtain ⟨h1, h2⟩ := card_of_conflict hc
      refine (gateAct_of_conflict q hc _).trans ?_
      change eta q / 2 * ((q ^ (insert e.1.1 (insert e.1.2 A)).card)⁻¹ +
        (q ^ ((A.erase e.1.1).erase e.1.2).card)⁻¹) = (q ^ A.card)⁻¹
      rw [h1, ← h2]
      exact inv_pow_alg hq _
    · exact gateAct_of_not_conflict q hc _

/-- Gates do not increase the weight. -/
theorem schedAct_nontrivWeight_le {q : ℝ} (hq : 1 < q) (S : List (Edge n)) (A : Finset (Fin n)) :
    schedAct q S (nontrivWeight q) A ≤ nontrivWeight q A := by
  have hq0 : 0 < q := one_pos.trans hq
  by_cases hA : A = ∅ ∨ A = univ
  · rcases hA with rfl | rfl
    · exact (schedAct_empty q S _).le
    · exact (schedAct_univ q S _).le
  · rw [weight_of_not q hA, ← schedAct_inv_pow_card hq0 S A]
    refine schedAct_mono hq S (fun C => ?_) A
    exact mul_le_of_le_one_left (inv_nonneg.2 (pow_pos hq0 _).le) (nontriv_le_one C)

/-! ## A design makes the weight small -/

/-- `4 n (Q^j - 1) ≤ (j + 1) (Q^n - 1)` for `j < n` and `Q ≥ 4`. -/
private theorem weight_arith {Q : ℝ} (hQ : 4 ≤ Q) (j i : ℕ) :
    4 * ((j : ℝ) + (i + 1)) * (Q ^ j - 1) ≤ (j + 1) * (Q ^ (j + (i + 1)) - 1) := by
  have h0 : i < 4 ^ i := Nat.lt_pow_self (by norm_num : 1 < 4)
  have h1 : (i : ℝ) + 1 ≤ 4 ^ i := by exact_mod_cast Nat.succ_le_of_lt h0
  have h2 : (4 : ℝ) ^ (i + 1) ≤ Q ^ (i + 1) := pow_le_pow_left₀ (by norm_num) hQ _
  have h3 : 4 * ((i : ℝ) + 1) ≤ Q ^ (i + 1) := by
    rw [pow_succ] at h2
    linarith only [h1, h2]
  have hQj : 1 ≤ Q ^ j := one_le_pow₀ (by linarith only [hQ])
  have hA : 0 ≤ Q ^ j - 1 := by linarith only [hQj]
  have hB : 1 ≤ Q ^ (i + 1) := one_le_pow₀ (by linarith only [hQ])
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  calc 4 * ((j : ℝ) + (i + 1)) * (Q ^ j - 1) ≤ (j + 1) * (4 * ((i : ℝ) + 1)) * (Q ^ j - 1) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hj hi]) hA
    _ ≤ (j + 1) * Q ^ (i + 1) * (Q ^ j - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by linarith only [hj])) hA
    _ = (j + 1) * (Q ^ (i + 1) * (Q ^ j - 1)) := mul_assoc _ _ _
    _ ≤ (j + 1) * (Q ^ (j + (i + 1)) - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hj])
        rw [pow_add Q j (i + 1)]
        linarith only [hB]

private theorem weight_alg_univ {a x v j : ℝ} (hxv : x * v = 1) (h : a * (x * x - 1) = j) :
    0 = 2 * (j * v) - 2 * a * (x - v) := by
  linear_combination 2 * v * h - 2 * a * x * hxv

private theorem weight_alg {a x v j : ℝ} (hxv : x * v = 1) (hv : 0 ≤ v) (hj : 1 ≤ j)
    (h : a * (x * x - 1) ≤ (j + 1) / 4) : v ≤ 2 * (j * v) - 2 * a * (x - v) := by
  have h1 : v * 1 ≤ v * (2 * j - 2 * (a * (x * x - 1))) :=
    mul_le_mul_of_nonneg_left (by linarith only [h, hj]) hv
  calc v = v * 1 := (mul_one v).symm
    _ ≤ v * (2 * j - 2 * (a * (x * x - 1))) := h1
    _ = 2 * (j * v) - 2 * a * (x - v) := by linear_combination (-2 * a * x) * hxv

/-- The weight of a set against its size and the stationary part. -/
private theorem weight_point {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (C : Finset (Fin n)) :
    nontrivWeight (q : ℝ) C ≤ 2 * ((C.card : ℝ) * ((q : ℝ) ^ C.card)⁻¹) -
      2 * (n / (((q : ℝ) ^ 2) ^ n - 1)) * ((q : ℝ) ^ C.card - ((q : ℝ) ^ C.card)⁻¹) := by
  have hq0 : (0 : ℝ) < q := one_pos.trans (one_lt_cast hq)
  have hP : 0 < ((q : ℝ) ^ 2) ^ n - 1 := by linarith only [one_lt_sq_pow hq hn]
  have hx : ∀ j : ℕ, (q : ℝ) ^ j * ((q : ℝ) ^ j)⁻¹ = 1 := fun j => mul_inv_cancel₀ (pow_pos hq0 j).ne'
  have hsq : ∀ j : ℕ, (q : ℝ) ^ j * (q : ℝ) ^ j = ((q : ℝ) ^ 2) ^ j := fun j => by
    rw [← pow_mul, ← pow_add, two_mul]
  by_cases hC : C = ∅ ∨ C = univ
  · rw [weight_of_trivial _ hC]
    rcases hC with rfl | rfl
    · simp
    · rw [Finset.card_univ, Fintype.card_fin]
      refine (weight_alg_univ (hx n) ?_).le
      rw [hsq, div_mul_cancel₀ _ hP.ne']
  · rw [weight_of_not _ hC]
    have h1 : 1 ≤ C.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hC (Or.inl h))
    have h2 : C.card < n := by
      have h := Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun h => hC (Or.inr h))
      rwa [Finset.card_univ, Fintype.card_fin] at h
    obtain ⟨j, hj⟩ : ∃ j, j = C.card := ⟨_, rfl⟩
    rw [← hj] at h1 h2 ⊢
    obtain ⟨i, hi⟩ : ∃ i, n = j + (i + 1) := ⟨n - j - 1, by omega⟩
    refine weight_alg (hx j) (inv_nonneg.2 (pow_pos hq0 _).le) (by exact_mod_cast h1) ?_
    have h3 := weight_arith (four_le_sq hq) j i
    rw [← hi] at h3
    have h4 : (n : ℝ) = (j : ℝ) + (i + 1) := by exact_mod_cast hi
    rw [← h4] at h3
    rw [hsq, div_mul_eq_mul_div, div_le_div_iff₀ hP (by norm_num)]
    linarith only [h3]

/-- **The error bounds the weight.** The sum over all start sites of the excess of the support chain over its stationary
law, at the end site `y`, is at least `q/2` times the weight. -/
theorem weight_le_of_design {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {S : List (Edge n)} {ε : ℝ}
    (h : ApproxDesign.IsStrongRelativeDesign (ApproxDesign.circuitLaw q S.get) k ε) (y : Fin n) :
    (q : ℝ) / 2 * schedAct (q : ℝ) S (nontrivWeight q) {y} ≤ n * ε * pihat q n {y} := by
  have hn : 1 ≤ n := by
    have := y.2
    omega
  have hq1 := one_lt_cast hq
  have hq0 : (0 : ℝ) < q := one_pos.trans hq1
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = n / (((q : ℝ) ^ 2) ^ n - 1) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin n) → ℝ, F = fun C => (C.card : ℝ) * ((q : ℝ) ^ C.card)⁻¹ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = schedAct (q : ℝ) S (nontrivWeight q) {y} := ⟨_, rfl⟩
  have h1 : W ≤ 2 * schedAct (q : ℝ) S F {y} -
      2 * a * schedAct (q : ℝ) S (fun C => (q : ℝ) ^ C.card - ((q : ℝ) ^ C.card)⁻¹) {y} := by
    rw [hW, ← schedAct_comb]
    refine schedAct_mono hq1 S (fun C => ?_) {y}
    rw [ha, hF]
    exact weight_point hq hn C
  have h2 : schedAct (q : ℝ) S (fun C => (q : ℝ) ^ C.card - ((q : ℝ) ^ C.card)⁻¹) {y} = q - (q : ℝ)⁻¹ := by
    refine (schedAct_sub (q : ℝ) S (fun C => (q : ℝ) ^ C.card) (fun C => ((q : ℝ) ^ C.card)⁻¹) {y}).trans ?_
    rw [schedAct_pow_card hq1, schedAct_inv_pow_card hq0, Finset.card_singleton, pow_one]
  have h3 : siteRow q S y = q * schedAct (q : ℝ) S F {y} := by
    rw [hF]
    exact siteRow_eq hq S y
  have h4 := siteRow_le_card_mul hq hk h y
  have h5 : a * ((q : ℝ) ^ 2 - 1) = n * pihat q n {y} := by
    rw [ha, pihat_singleton]
    ring
  have h6 : (q : ℝ) * (q : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
  rw [h2] at h1
  rw [h3] at h4
  have h7 := mul_le_mul_of_nonneg_left h1 (half_pos hq0).le
  have h8 : (q : ℝ) / 2 * (2 * schedAct (q : ℝ) S F {y} - 2 * a * (q - (q : ℝ)⁻¹)) =
      q * schedAct (q : ℝ) S F {y} - n * pihat q n {y} := by
    linear_combination a * h6 - h5
  rw [h8] at h7
  rw [← hW]
  linarith only [h4, h7]

/-! ## One block returns weight -/

private theorem sum_lowWeight (q : ℝ) (C : Finset (Fin n)) :
    ∑ y, lowWeight q {y} C = C.card * (q ^ C.card)⁻¹ := by
  have h : ∀ y, lowWeight q {y} C = if y ∈ C then (q ^ C.card)⁻¹ else 0 := by
    intro y
    by_cases hy : y ∈ C
    · rw [lowWeight_of (Finset.singleton_subset_iff.2 hy), ite_eq_left hy]
    · rw [lowWeight_of_not fun h' => hy (Finset.singleton_subset_iff.1 h'), ite_eq_right hy]
  simp only [h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- The chain started at `A` meets small sets at least as often as the support that starts on a site `a ∈ A` returns to
one site. -/
private theorem siteRow_le_schedAct {q : ℕ} (hq : 2 ≤ q) (S : List (Edge n)) {A : Finset (Fin n)} {a : Fin n}
    (ha : a ∈ A) :
    siteRow q S a * ((q : ℝ) ^ A.card)⁻¹ ≤
      schedAct (q : ℝ) S (fun C => (C.card : ℝ) * ((q : ℝ) ^ C.card)⁻¹) A := by
  have hq1 : 1 ≤ q := by omega
  have h1 := schedAct_sum (q : ℝ) S (univ : Finset (Fin n)) (fun _ => 1) (fun y => lowWeight (q : ℝ) {y}) A
  simp only [one_mul, sum_lowWeight] at h1
  rw [h1]
  unfold siteRow
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← suppKernel_low hq1 S {y} A, kernel_reverse hq S a y, ← lowWeight_of (Finset.singleton_subset_iff.2 ha)]
  exact Finset.single_le_sum (f := fun T => suppKernel q S.get {y} T * lowWeight (q : ℝ) T A)
    (fun T _ => mul_nonneg (kernel_nonneg hq1 S _ _) (lowWeight_nonneg (Nat.cast_nonneg q) T A))
    (Finset.mem_univ ({a} : Finset (Fin n)))

/-- `|C| q^(-|C|)` is at most `n` times the weight, up to an invariant function that takes care of the full set. -/
private theorem card_weight_le {q : ℕ} (hq : 2 ≤ q) (C : Finset (Fin n)) :
    (C.card : ℝ) * ((q : ℝ) ^ C.card)⁻¹ ≤
      n * nontrivWeight (q : ℝ) C - -(n * ((q : ℝ) ^ (2 * n))⁻¹) * (q : ℝ) ^ C.card := by
  have hq0 : (0 : ℝ) < q := one_pos.trans (one_lt_cast hq)
  have hc : 0 ≤ n * ((q : ℝ) ^ (2 * n))⁻¹ * (q : ℝ) ^ C.card := by positivity
  rw [neg_mul, sub_neg_eq_add]
  by_cases hC : C = ∅ ∨ C = univ
  · rw [weight_of_trivial _ hC, mul_zero, zero_add]
    rcases hC with rfl | rfl
    · rw [Finset.card_empty, Nat.cast_zero, zero_mul]
      rwa [Finset.card_empty] at hc
    · have h1 : (q : ℝ) ^ n * ((q : ℝ) ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hq0 n).ne'
      rw [Finset.card_univ, Fintype.card_fin, two_mul, pow_add, mul_inv]
      refine le_of_eq ?_
      linear_combination (-(n * ((q : ℝ) ^ n)⁻¹)) * h1
  · rw [weight_of_not _ hC]
    have h1 : (C.card : ℝ) ≤ n := by exact_mod_cast C.card_le_univ.trans_eq (Fintype.card_fin n)
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (pow_pos hq0 C.card).le)
    linarith only [h2, hc]

/-- **A block returns weight to every set that is not almost full.** -/
theorem schedAct_nontrivWeight_ge {q : ℕ} (hq : 2 ≤ q) {S : List (Edge n)} {κ : ℝ}
    (hκ : ∀ a, 2 * n * κ ≤ siteRow q S a) (hκ' : 1 / (q : ℝ) ^ (2 * n / 3) ≤ κ) (hκ0 : 0 ≤ κ) (A : Finset (Fin n)) :
    κ * nontrivWeight q A - κ / (q : ℝ) ^ (2 * n / 3) * nontriv A ≤ schedAct (q : ℝ) S (nontrivWeight q) A := by
  have hq1 := one_lt_cast hq
  have hq0 : (0 : ℝ) < q := one_pos.trans hq1
  by_cases hA : A = ∅ ∨ A = univ
  · have h1 : schedAct (q : ℝ) S (nontrivWeight q) A = nontrivWeight (q : ℝ) A := by
      rcases hA with rfl | rfl
      · exact schedAct_empty _ S _
      · exact schedAct_univ _ S _
    exact le_of_eq (by rw [h1, weight_of_trivial _ hA, nontriv_of_trivial hA, mul_zero, mul_zero, sub_zero])
  by_cases hj : 2 * n / 3 ≤ A.card
  · -- an almost full set: the left side is not positive
    have h1 : 0 ≤ schedAct (q : ℝ) S (nontrivWeight q) A := by
      have h2 := schedAct_mono hq1 S (F := fun C => 0 * nontrivWeight (q : ℝ) C) (G := nontrivWeight q)
        (fun C => (zero_mul _).trans_le (weight_nonneg hq0 C)) A
      rwa [schedAct_const_mul, zero_mul] at h2
    have h2 : ((q : ℝ) ^ A.card)⁻¹ ≤ ((q : ℝ) ^ (2 * n / 3))⁻¹ :=
      inv_anti₀ (pow_pos hq0 _) (pow_le_pow_right₀ hq1.le hj)
    have h3 := mul_le_mul_of_nonneg_left h2 hκ0
    rw [weight_of_not _ hA, nontriv_of_not hA, mul_one, div_eq_mul_inv]
    linarith only [h1, h3]
  · obtain ⟨a, ha⟩ : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hA (Or.inl h)
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by
        have := a.2
        omega
      exact_mod_cast this
    have h1 := siteRow_le_schedAct hq S ha
    have h2 : schedAct (q : ℝ) S (fun C => (C.card : ℝ) * ((q : ℝ) ^ C.card)⁻¹) A ≤
        n * schedAct (q : ℝ) S (nontrivWeight q) A - -(n * ((q : ℝ) ^ (2 * n))⁻¹) * (q : ℝ) ^ A.card := by
      rw [← schedAct_pow_card hq1 S A, ← schedAct_comb]
      exact schedAct_mono hq1 S (card_weight_le hq) A
    have hi : 0 ≤ ((q : ℝ) ^ A.card)⁻¹ := inv_nonneg.2 (pow_pos hq0 _).le
    have h3 := mul_le_mul_of_nonneg_right (hκ a) hi
    -- the term of the full set
    have h4 : ((q : ℝ) ^ (2 * n))⁻¹ * (q : ℝ) ^ A.card ≤ κ * ((q : ℝ) ^ A.card)⁻¹ := by
      have h5 : (q : ℝ) ^ (2 * n / 3) * ((q : ℝ) ^ A.card * (q : ℝ) ^ A.card) ≤ (q : ℝ) ^ (2 * n) := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hq1.le (by omega)
      have h6 : (q : ℝ) ^ A.card * (q : ℝ) ^ A.card / (q : ℝ) ^ (2 * n) ≤ 1 / (q : ℝ) ^ (2 * n / 3) := by
        rw [div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _), one_mul,
          mul_comm ((q : ℝ) ^ A.card * (q : ℝ) ^ A.card)]
        exact h5
      have h7 := mul_le_mul_of_nonneg_right (h6.trans hκ') hi
      have h8 : (q : ℝ) ^ A.card * ((q : ℝ) ^ A.card)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hq0 _).ne'
      refine le_trans (le_of_eq ?_) h7
      rw [div_eq_mul_inv]
      linear_combination (-(((q : ℝ) ^ (2 * n))⁻¹ * (q : ℝ) ^ A.card)) * h8
    have h9 := mul_le_mul_of_nonneg_left h4 hn0.le
    have h10 : n * (κ * ((q : ℝ) ^ A.card)⁻¹) ≤ n * schedAct (q : ℝ) S (nontrivWeight q) A := by
      linarith only [h1, h2, h3, h9]
    have h11 : 0 ≤ κ / (q : ℝ) ^ (2 * n / 3) := div_nonneg hκ0 (pow_pos hq0 _).le
    rw [weight_of_not _ hA, nontriv_of_not hA, mul_one]
    linarith only [le_of_mul_le_mul_left h10 hn0, h11]

/-! ## From any site to any other -/

private theorem brickwork_split (L D : ℕ) (σ : ℕ → Fin D × Fin 2) (a b : ℕ) :
    brickwork L D (a + b) σ = brickwork L D a σ ++ brickwork L D b fun t => σ (a + t) := by
  simp only [brickwork, List.range_add, List.flatMap_append, List.flatMap_map]

private theorem brickwork_one (L D : ℕ) (σ : ℕ → Fin D × Fin 2) :
    brickwork L D 1 σ = brickLayer L D (σ 0).1 (σ 0).2 := by
  simp [brickwork]

private theorem brickwork_isLayered (T : ℕ) (σ : ℕ → Fin D × Fin 2) : IsLayered (brickwork L D T σ).get T :=
  GridDBrick.brickwork_layered (List.ofFn_get _)

private theorem isLayered_one {M : List (Edge n)} (h : M.Pairwise GateDisjoint) : IsLayered M.get 1 := by
  refine ⟨[M], rfl, fun N hN => ?_, ?_⟩
  · rw [List.mem_singleton.1 hN]
    exact h
  · rw [List.ofFn_get]
    simp

private theorem reach_append {q : ℕ} (hq : 1 ≤ q) (S S' : List (Edge n)) {A B C : Finset (Fin n)} {a b : ℕ}
    (h1 : (((q : ℝ) ^ 2 + 1) ^ a)⁻¹ ≤ suppKernel q S'.get A B)
    (h2 : (((q : ℝ) ^ 2 + 1) ^ b)⁻¹ ≤ suppKernel q S.get B C) :
    (((q : ℝ) ^ 2 + 1) ^ (a + b))⁻¹ ≤ suppKernel q (S ++ S').get A C := by
  have hb : (0 : ℝ) ≤ (((q : ℝ) ^ 2 + 1) ^ b)⁻¹ := by positivity
  rw [suppKernel_append, Matrix.mul_apply, pow_add, mul_inv]
  exact (mul_le_mul h1 h2 hb (kernel_nonneg hq S' A B)).trans
    (Finset.single_le_sum (f := fun U => suppKernel q S'.get A U * suppKernel q S.get U C)
      (fun U _ => mul_nonneg (kernel_nonneg hq S' _ _) (kernel_nonneg hq S _ _)) (Finset.mem_univ B))

private theorem reach_weaken {q a b : ℕ} (hab : a ≤ b) {x : ℝ} (h : (((q : ℝ) ^ 2 + 1) ^ a)⁻¹ ≤ x) :
    (((q : ℝ) ^ 2 + 1) ^ b)⁻¹ ≤ x := by
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg _)
  exact (inv_anti₀ (pow_pos (one_pos.trans_le h1) _) (pow_le_pow_right₀ h1 hab)).trans h

/-- The two sites are the ends of the gate `e`. -/
private def Joins (e : Edge n) (v w : Fin n) : Prop := (e.1.1 = v ∧ e.1.2 = w) ∨ (e.1.1 = w ∧ e.1.2 = v)

/-- A gate moves the support from one of its ends to the other with probability at least `1/(q² + 1)`. -/
private theorem suppGate_move {q : ℕ} (hq : 2 ≤ q) {e : Edge n} {v w : Fin n} (h : Joins e v w) :
    ((q : ℝ) ^ 2 + 1)⁻¹ ≤ suppGate q e {v} {w} := by
  have hb : coefB q = ((q : ℝ) ^ 2 + 1)⁻¹ := by rw [coefB, one_div]
  have ha : ((q : ℝ) ^ 2 + 1)⁻¹ ≤ coefA q := by
    rw [coefA, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith only [four_le_sq hq]) (by positivity)
  unfold suppGate
  by_cases c1 : e.1.1 ∉ ({v} : Finset (Fin n)) ∧ e.1.2 ∉ ({v} : Finset (Fin n))
  · rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd (Finset.mem_singleton.2 h1) c1.1
    · exact absurd (Finset.mem_singleton.2 h2) c1.2
  rw [ite_eq_right c1]
  by_cases c2 : ({w} : Finset (Fin n)) = insert e.1.1 (insert e.1.2 {v})
  · rw [ite_eq_left c2]
    exact ha
  rw [ite_eq_right c2]
  by_cases c3 : ({w} : Finset (Fin n)) = insert e.1.1 (({v} : Finset (Fin n)).erase e.1.2)
  · rw [ite_eq_left c3]
    exact hb.ge
  rw [ite_eq_right c3]
  have c4 : ({w} : Finset (Fin n)) = insert e.1.2 (({v} : Finset (Fin n)).erase e.1.1) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      ext z
      simp
    · refine absurd ?_ c3
      rw [h1, h2]
      ext z
      simp
  rw [ite_eq_left c4]
  exact hb.ge

private theorem kernel_singleton (q : ℕ) (e : Edge n) : suppKernel q [e].get = suppGate q e := by
  have h : suppKernel q [e].get = suppKernel q ([] : List (Edge n)).get * suppGate q e :=
    Graphical.suppKernel_succ q (L := ([] : List (Edge n)).length) [e].get
  have h' : ∀ S₀ : Fin 0 → Edge n, suppKernel q S₀ = 1 := fun S₀ => by simp [suppKernel]
  have h0 : suppKernel q ([] : List (Edge n)).get = 1 := h' _
  rw [h, h0, Matrix.one_mul]

/-- A layer that contains the gate `{v, w}`. -/
private theorem layer_move {q : ℕ} (hq : 2 ≤ q) {M : List (Edge n)} (hM : M.Pairwise GateDisjoint) {e : Edge n}
    (he : e ∈ M) {v w : Fin n} (h : Joins e v w) :
    (((q : ℝ) ^ 2 + 1) ^ 3)⁻¹ ≤ suppKernel q M.get {v} {w} := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨M₁, M₂, hs⟩ := List.append_of_mem he
  have hs' : M = M₁ ++ ([e] ++ M₂) := hs
  rw [hs] at hM
  obtain ⟨hM₁, hM₂, -⟩ := List.pairwise_append.1 hM
  have h1 := suppKernel_stay hq (isLayered_one (List.pairwise_cons.1 hM₂).2) v
  have h2 : (((q : ℝ) ^ 2 + 1) ^ 1)⁻¹ ≤ suppKernel q [e].get {v} {w} := by
    rw [kernel_singleton, pow_one]
    exact suppGate_move hq h
  have h3 := suppKernel_stay hq (isLayered_one hM₁) w
  have h4 := reach_append hq1 M₁ ([e] ++ M₂) (reach_append hq1 [e] M₂ h1 h2) h3
  rw [← hs'] at h4
  exact h4

/-- One period moves the support along any edge of the grid. -/
private theorem period_move {q : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {j : Fin D} {p : Fin 2} {e : Edge (L ^ D)} (he : e ∈ brickLayer L D j p) {v w : Fin (L ^ D)} (h : Joins e v w) :
    (((q : ℝ) ^ 2 + 1) ^ (4 * D + 1))⁻¹ ≤ suppKernel q (periods L D σ 1).get {v} {w} := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨t, ht, hta⟩ := hσ.2 (j, p)
  obtain ⟨r, hr⟩ : ∃ r, 2 * D * 1 = t + (1 + r) := ⟨2 * D - t - 1, by omega⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℕ → Fin D × Fin 2, σ' = fun i => σ (t + i) := ⟨_, rfl⟩
  have hσ0 : σ' 0 = (j, p) := by
    rw [hσ']
    exact hta
  have h0 : brickwork L D 1 σ' = brickLayer L D j p := by rw [brickwork_one, hσ0]
  have hsplit : periods L D σ 1 =
      brickwork L D t σ ++ (brickLayer L D j p ++ brickwork L D r fun i => σ' (1 + i)) := by
    change brickwork L D (2 * D * 1) σ = _
    rw [hr, brickwork_split L D σ t (1 + r), ← hσ', brickwork_split L D σ' 1 r, h0]
  have h1 := suppKernel_stay hq (brickwork_isLayered (L := L) r fun i => σ' (1 + i)) v
  have h2 := layer_move hq (GridDBrick.brickLayer_pairwise j p) he h
  have h3 := suppKernel_stay hq (brickwork_isLayered (L := L) t σ) w
  have h4 := reach_append hq1 _ _ (reach_append hq1 _ _ h1 h2) h3
  rw [← hsplit] at h4
  exact reach_weaken (by omega) h4

/-- The distance of two sites on the grid. -/
private def gridDist (x a : Fin (L ^ D)) : ℕ := ∑ i, (dg x i - dg a i + (dg a i - dg x i))

private theorem gridDist_st {x a : Fin (L ^ D)} {i : Fin D} {c : ℕ} (hc : c < L)
    (h : c - dg a i + (dg a i - c) < dg x i - dg a i + (dg a i - dg x i)) :
    gridDist (st x i c) a < gridDist x a := by
  unfold gridDist
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · by_cases hl : l = i
    · rw [hl, dg_st_self x i hc]
      exact h.le
    · exact le_of_eq (by rw [dg_st_ne x hl])
  · rw [dg_st_self x i hc]
    exact h

private theorem gridDist_le (x a : Fin (L ^ D)) : gridDist x a ≤ D * L := by
  unfold gridDist
  calc ∑ i, (dg x i - dg a i + (dg a i - dg x i)) ≤ ∑ _i : Fin D, L := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := dg_lt x i
        have h2 := dg_lt a i
        omega
    _ = D * L := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- From `x` one gate leads closer to `a`. -/
private theorem exists_closer {x a : Fin (L ^ D)} (hne : x ≠ a) :
    ∃ (w : Fin (L ^ D)) (j : Fin D) (p : Fin 2) (e : Edge (L ^ D)), e ∈ brickLayer L D j p ∧ Joins e x w ∧
      gridDist w a < gridDist x a := by
  obtain ⟨i, hi⟩ : ∃ i, dg x i ≠ dg a i := by
    by_contra h
    exact hne (dg_ext fun i => by
      by_contra h'
      exact h ⟨i, h'⟩)
  have h1 := dg_lt x i
  have h2 := dg_lt a i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hc : dg x i + 1 < L := by omega
    obtain ⟨e, he, e1, e2⟩ := exists_gate (j := i) (p := ⟨dg x i % 2, Nat.mod_lt _ two_pos⟩) (x := x) rfl hc
    exact ⟨st x i (dg x i + 1), i, _, e, he, Or.inl ⟨e1, e2⟩, gridDist_st hc (by omega)⟩
  · obtain ⟨c, hc⟩ : ∃ c, dg x i = c + 1 := ⟨dg x i - 1, by omega⟩
    have hcL : c < L := by omega
    have hy : dg (st x i c) i = c := dg_st_self x i hcL
    obtain ⟨e, he, e1, e2⟩ := exists_gate (j := i) (p := ⟨dg (st x i c) i % 2, Nat.mod_lt _ two_pos⟩)
      (x := st x i c) rfl (by rw [hy]; omega)
    refine ⟨st x i c, i, _, e, he, Or.inr ⟨e1, ?_⟩, gridDist_st hcL (by omega)⟩
    rw [e2, hy, st_st x i c (b := c + 1) (by omega), ← hc, st_dg]

private theorem reach_of_dist {q : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (a : Fin (L ^ D)) : ∀ (m : ℕ) (x : Fin (L ^ D)), gridDist x a ≤ m →
      (((q : ℝ) ^ 2 + 1) ^ ((4 * D + 1) * m))⁻¹ ≤ suppKernel q (periods L D σ m).get {x} {a} := by
  have hstay : ∀ m : ℕ, (((q : ℝ) ^ 2 + 1) ^ ((4 * D + 1) * m))⁻¹ ≤ suppKernel q (periods L D σ m).get {a} {a} :=
    fun m => reach_weaken (Nat.mul_le_mul_right m (by omega))
      (suppKernel_stay hq (brickwork_isLayered (L := L) (2 * D * m) σ) a)
  intro m
  induction m with
  | zero =>
    intro x hx
    by_cases hxa : x = a
    · rw [hxa]
      exact hstay 0
    · obtain ⟨w, _, _, _, _, _, hw⟩ := exists_closer hxa
      omega
  | succ m ih =>
    intro x hx
    by_cases hxa : x = a
    · rw [hxa]
      exact hstay (m + 1)
    · obtain ⟨w, j, p, e, he, hj, hw⟩ := exists_closer hxa
      have h1 := period_move hq hD hσ he hj
      have h2 := reach_append (by omega : 1 ≤ q) _ _ h1 (ih w (by omega))
      rw [← periods_add hσ, show 4 * D + 1 + (4 * D + 1) * m = (4 * D + 1) * (m + 1) by ring] at h2
      exact h2

/-- **From any site to any other in `D L` periods.** -/
theorem le_suppKernel_reach {q : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (a x : Fin (L ^ D)) :
    ((((q : ℝ) ^ 2 + 1) ^ (4 * D + 1)) ^ (D * L))⁻¹ ≤ suppKernel q (periods L D σ (D * L)).reverse.get {a} {x} := by
  rw [kernel_reverse hq, ← pow_mul]
  exact reach_of_dist hq hD hσ a (D * L) x (gridDist_le x a)

/-- After `D L` periods every start is as good as the best one. -/
private theorem siteProb_le_siteRow {q : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (t : ℕ) (a : Fin (L ^ D)) :
    ((((q : ℝ) ^ 2 + 1) ^ (4 * D + 1)) ^ (D * L))⁻¹ * siteProb q D σ L t ≤ siteRow q (periods L D σ (D * L + t)) a := by
  have hq1 : 1 ≤ q := by omega
  haveI : Nonempty (Fin (L ^ D)) := ⟨a⟩
  obtain ⟨x₀, hx₀⟩ := exists_eq_ciSup_of_finite (f := fun x => siteRow q (periods L D σ t) x)
  have h0 : siteProb q D σ L t = siteRow q (periods L D σ t) x₀ := hx₀.symm
  have hk := le_suppKernel_reach hq hD hσ a x₀
  rw [h0]
  unfold siteRow
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h2 : suppKernel q (periods L D σ (D * L + t)).reverse.get {a} {y} =
      ∑ U, suppKernel q (periods L D σ (D * L)).reverse.get {a} U *
        suppKernel q (periods L D σ t).reverse.get U {y} := by
    rw [periods_add hσ, List.reverse_append, suppKernel_append, Matrix.mul_apply]
  rw [h2]
  exact (mul_le_mul_of_nonneg_right hk (kernel_nonneg hq1 _ _ _)).trans
    (Finset.single_le_sum (f := fun U => suppKernel q (periods L D σ (D * L)).reverse.get {a} U *
        suppKernel q (periods L D σ t).reverse.get U {y})
      (fun U _ => mul_nonneg (kernel_nonneg hq1 _ _ _) (kernel_nonneg hq1 _ _ _))
      (Finset.mem_univ ({x₀} : Finset (Fin (L ^ D)))))

/-! ## The iteration over blocks -/

private theorem iterate_blocks {q : ℕ} (hq : 2 ≤ q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {s M : ℕ}
    {κ θ B : ℝ} (hκ : 0 ≤ κ) (hθ : 0 ≤ θ)
    (hblock : ∀ A : Finset (Fin (L ^ D)), κ * nontrivWeight (q : ℝ) A - κ * θ * nontriv A ≤
      schedAct (q : ℝ) (periods L D σ s) (nontrivWeight q) A)
    (hw : ∀ m ≤ M, RowLe (q : ℝ) (periods L D σ (s * m)) (κ ^ m * B)) :
    ∀ m ≤ M, ∀ A : Finset (Fin (L ^ D)), κ ^ m * (nontrivWeight (q : ℝ) A - m * (θ * B)) ≤
      schedAct (q : ℝ) (periods L D σ (s * m)) (nontrivWeight q) A := by
  have hq1 := one_lt_cast hq
  intro m
  induction m with
  | zero =>
    intro _ A
    have h : periods L D σ (s * 0) = [] := by simp [periods, brickwork]
    rw [h, pow_zero, Nat.cast_zero, zero_mul, sub_zero, one_mul]
    exact le_rfl
  | succ m ih =>
    intro hm A
    have h1 := mul_le_mul_of_nonneg_left (ih (by omega) A) hκ
    have h2 := mul_le_mul_of_nonneg_left (hw m (by omega) A) (mul_nonneg hκ hθ)
    have h3 := schedAct_mono hq1 (periods L D σ (s * m)) hblock A
    rw [schedAct_comb] at h3
    rw [mul_add_one, periods_add hσ, schedAct_append]
    refine le_trans (le_trans (le_of_eq ?_) (sub_le_sub h1 h2)) h3
    push_cast
    ring

/-- After `M` blocks of `s` periods, and after any smaller number of layers, the weight is at least of order `κ ^ M`. -/
private theorem weight_ge_of_blocks {q : ℕ} (hq : 2 ≤ q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {s M T : ℕ}
    {κ θ B : ℝ} (hκ : 0 ≤ κ) (hθ : 0 ≤ θ)
    (hblock : ∀ A : Finset (Fin (L ^ D)), κ * nontrivWeight (q : ℝ) A - κ * θ * nontriv A ≤
      schedAct (q : ℝ) (periods L D σ s) (nontrivWeight q) A)
    (hw : ∀ m ≤ M, RowLe (q : ℝ) (periods L D σ (s * m)) (κ ^ m * B)) (hT : T ≤ 2 * D * (s * M)) (hn : 2 ≤ L ^ D)
    (hsmall : M * (θ * B) ≤ (2 * (q : ℝ))⁻¹) (y : Fin (L ^ D)) :
    κ ^ M * (2 * (q : ℝ))⁻¹ ≤ schedAct (q : ℝ) (brickwork L D T σ) (nontrivWeight q) {y} := by
  have hq1 := one_lt_cast hq
  have h1 := iterate_blocks hq hσ hκ hθ hblock hw M le_rfl {y}
  have hy : ¬ (({y} : Finset (Fin (L ^ D))) = ∅ ∨ ({y} : Finset (Fin (L ^ D))) = univ) := by
    rintro (h | h)
    · exact Finset.singleton_ne_empty y h
    · have h' := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h'
      omega
  rw [weight_of_not _ hy, Finset.card_singleton, pow_one] at h1
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hT
  have h2 : periods L D σ (s * M) = brickwork L D T σ ++ brickwork L D r fun t => σ (T + t) := by
    change brickwork L D (2 * D * (s * M)) σ = _
    rw [hr, brickwork_split]
  rw [h2, schedAct_append] at h1
  have h3 := schedAct_mono hq1 (brickwork L D T σ)
    (schedAct_nontrivWeight_le hq1 (brickwork L D r fun t => σ (T + t))) {y}
  have h4 : (q : ℝ)⁻¹ = 2 * (2 * (q : ℝ))⁻¹ := by
    rw [mul_inv]
    ring
  exact (mul_le_mul_of_nonneg_left (by linarith only [hsmall, h4]) (pow_nonneg hκ M)).trans (h1.trans h3)

/-! ## Estimates for the choice of the parameters -/

private theorem exists_mul_le_exp {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → C * n ≤ Real.exp (c * n) := by
  refine ⟨⌈2 * C / c ^ 2⌉₊, fun n hn => ?_⟩
  have h1 : 2 * C / c ^ 2 ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  rw [div_le_iff₀ (pow_pos hc 2)] at h1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le hn0)
  have h3 := mul_le_mul_of_nonneg_right h1 hn0
  have h4 := mul_nonneg hc.le hn0
  have h5 := mul_nonneg hC hn0
  nlinarith only [h2, h3, h4, h5]

private theorem inv_pow_floor_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ((q : ℝ) ^ (2 * n / 3))⁻¹ ≤ Real.exp (-(Real.log q * ((2 * n - 2) / 3))) := by
  have hq1 := one_lt_cast hq
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * n / 3 := ⟨_, rfl⟩
  rw [← hm]
  have h1 : 2 * n ≤ 3 * m + 2 := by omega
  have h2 : 2 * (n : ℝ) ≤ 3 * m + 2 := by exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.log_pos hq1).le
  calc ((q : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log q)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (one_pos.trans hq1)]
    _ ≤ Real.exp (-(Real.log q * ((2 * n - 2) / 3))) := Real.exp_le_exp.2 (by linarith only [h3])

private theorem pihat_singleton_le {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (y : Fin n) :
    pihat q n {y} ≤ (q : ℝ) ^ 2 * Real.exp (-(2 * n * Real.log q)) := by
  have hq0 : (0 : ℝ) < q := one_pos.trans (one_lt_cast hq)
  have h1 := one_lt_sq_pow hq hn
  have h2 : (q : ℝ) ^ 2 ≤ ((q : ℝ) ^ 2) ^ n := le_self_pow₀ (by linarith only [four_le_sq hq]) (by omega)
  have h3 : ((q : ℝ) ^ 2) ^ n = Real.exp (2 * n * Real.log q) := by
    have h := Real.exp_nat_mul (Real.log q) (2 * n)
    rw [Real.exp_log hq0, pow_mul] at h
    rw [← h, Nat.cast_mul, Nat.cast_ofNat]
  rw [pihat_singleton, Real.exp_neg, ← h3, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith only [h1])
    (one_pos.trans h1)]
  nlinarith only [h2]

/-- **The one-site probability of a block** of `ω L` periods, from every site, is at least `2 n` times
`exp (-(ℓ + η) ω L)` on large grids. -/
private theorem exists_block {q b : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hb : b < 2) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) {lam ℓ η : ℝ} (hℓ : 0 < ℓ) (hlam : lam = Real.exp (-ℓ)) (h : IsSiteRate q D σ b lam)
    (hη : 0 < η) :
    ∃ ω L₁ : ℕ, 1 ≤ ω ∧ ∀ L, L₁ ≤ L → 1 ≤ L → L % 2 = b → ∀ a : Fin (L ^ D),
      2 * ((L ^ D : ℕ) : ℝ) * Real.exp (-((ℓ + η) * ((ω * L : ℕ) : ℝ))) ≤ siteRow q (periods L D σ (ω * L)) a := by
  obtain ⟨t₀, ht₀⟩ := le_siteProb_of_rate hq hD hb h (ν := Real.exp (-(ℓ + η / 2))) (Real.exp_pos _)
    (by rw [hlam]; exact Real.exp_lt_exp.2 (by linarith only [hη]))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((q : ℝ) ^ 2 + 1) ^ (4 * D + 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * 2 ^ D * c ^ D := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = ⌈2 * C / η⌉₊ + 1 := ⟨_, rfl⟩
  have hCω : C ≤ Real.exp (η * ((D + g : ℕ) : ℝ) / 2) := by
    have h1 : 2 * C / η ≤ (⌈2 * C / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * C / η⌉₊ : ℝ) ≤ ((D + g : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
    have h3 := (div_le_iff₀ hη).1 (h1.trans h2)
    linarith only [h3, Real.add_one_le_exp (η * ((D + g : ℕ) : ℝ) / 2)]
  refine ⟨D + g, t₀, by omega, fun L hL hL1 hLb a => ?_⟩
  have h1 := ht₀ (g * L) L (hL.trans (Nat.le_mul_of_pos_left L (by omega))) hL1 hLb
  have h2 := siteProb_le_siteRow hq (by omega : 1 ≤ D) hσ (g * L) a
  rw [← hc, ← add_mul] at h2
  have hcL : 0 < c ^ (D * L) := pow_pos hc0 _
  have h3 : 2 * ((L ^ D : ℕ) : ℝ) * c ^ (D * L) ≤ Real.exp (η * ((D + g : ℕ) : ℝ) / 2) ^ L := by
    have hL2 : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have h2L : (2 : ℝ) ≤ 2 ^ L := le_self_pow₀ one_le_two (by omega)
    calc 2 * ((L ^ D : ℕ) : ℝ) * c ^ (D * L) = 2 * (L : ℝ) ^ D * c ^ (D * L) := by rw [Nat.cast_pow]
      _ ≤ 2 ^ L * ((2 : ℝ) ^ L) ^ D * c ^ (D * L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2L (pow_le_pow_left₀ (Nat.cast_nonneg L) hL2 D)
            (pow_nonneg (Nat.cast_nonneg L) D) (by positivity)) hcL.le
      _ = C ^ L := by rw [hC, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm L D]
      _ ≤ Real.exp (η * ((D + g : ℕ) : ℝ) / 2) ^ L := pow_le_pow_left₀ hC0 hCω L
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp (-((ℓ + η) * (((D + g) * L : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact (Real.exp_pos _).le
  have h4 : κ * Real.exp (η * ((D + g : ℕ) : ℝ) / 2) ^ L ≤ Real.exp (-(ℓ + η / 2)) ^ (g * L) := by
    rw [hκ, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : 0 ≤ (ℓ + η / 2) * ((D : ℝ) * L) := by positivity
    push_cast
    linarith only [h5]
  rw [← hκ]
  have h6 : (c ^ (D * L))⁻¹ * c ^ (D * L) = 1 := inv_mul_cancel₀ hcL.ne'
  calc 2 * ((L ^ D : ℕ) : ℝ) * κ = (c ^ (D * L))⁻¹ * (κ * (2 * ((L ^ D : ℕ) : ℝ) * c ^ (D * L))) := by
        linear_combination (-(2 * ((L ^ D : ℕ) : ℝ) * κ)) * h6
    _ ≤ (c ^ (D * L))⁻¹ * siteProb q D σ L (g * L) :=
        mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_left h3 hκ0).trans h4).trans h1) (inv_nonneg.2 hcL.le)
    _ ≤ siteRow q (periods L D σ ((D + g) * L)) a := h2

/-- The exponent after `N ≤ t + S` periods, if `t` stays below `(1 - δ) X / ℓ`. -/
private theorem exponent_le {ℓ η δ X t S N z : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (hδ : 0 < δ)
    (hηδ : η ≤ δ * ℓ / 2) (hX : 2 * z ≤ X) (hX0 : 0 ≤ X) (ht : t * ℓ ≤ (1 - δ) * X) (hN : N ≤ t + S)
    (hS : (ℓ + η) * S ≤ δ / 2 * z) : (ℓ + η) * N ≤ X - δ / 2 * z := by
  have hs : 0 ≤ ℓ + η := by linarith only [hℓ, hη]
  have h1 : (ℓ + η) * (1 - δ) ≤ (1 - δ / 2) * ℓ := by nlinarith only [hηδ, mul_pos hη hδ]
  have h2 : ((ℓ + η) * t) * ℓ ≤ ((1 - δ / 2) * X) * ℓ := by
    calc ((ℓ + η) * t) * ℓ = (ℓ + η) * (t * ℓ) := by ring
      _ ≤ (ℓ + η) * ((1 - δ) * X) := mul_le_mul_of_nonneg_left ht hs
      _ = (ℓ + η) * (1 - δ) * X := by ring
      _ ≤ (1 - δ / 2) * ℓ * X := mul_le_mul_of_nonneg_right h1 hX0
      _ = ((1 - δ / 2) * X) * ℓ := by ring
  have h3 := le_of_mul_le_mul_right h2 hℓ
  have h4 := mul_le_mul_of_nonneg_left hN hs
  have h5 := mul_le_mul_of_nonneg_left hX hδ.le
  linarith only [h3, h4, h5, hS]

/-- The row sums after `m` blocks in terms of `κ ^ m`. -/
private theorem rowLe_blocks {q : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {ℓ η : ℝ} (hη : 0 < η) (hηℓ : η < ℓ) {s₁ s M : ℕ} (hs₁ : 1 ≤ s₁)
    (hrow : RowLe (q : ℝ) (periods L D σ s₁) (Real.exp (-(ℓ - η)) ^ s₁)) {m : ℕ} (hm : m ≤ M) :
    RowLe (q : ℝ) (periods L D σ (s * m))
      (Real.exp (-((ℓ + η) * s)) ^ m * Real.exp ((1 + s₁) * ℓ + 2 * η * (s * M))) := by
  have hμ1 : Real.exp (-(ℓ - η)) < 1 := Real.exp_lt_one_iff.2 (by linarith only [hηℓ])
  have h2D : (0 : ℝ) < 2 * D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith only [this]
  have hdiv : ((2 * D * (s * m) : ℕ) : ℝ) / (2 * D) = s * m := by
    rw [div_eq_iff h2D.ne']
    push_cast
    ring
  intro A
  refine (rowLe_brickwork hq hD hσ (Real.exp_pos _) hμ1 hs₁ hrow (2 * D * (s * m)) A).trans ?_
  rw [hdiv, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : (s : ℝ) * m ≤ s * M := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hm) (Nat.cast_nonneg s)
  have h2 := mul_le_mul_of_nonneg_left h1 hη.le
  have h3 : 0 ≤ η * (1 + s₁) := by positivity
  linarith only [h2, h3]

/-! ## The lower bound on the depth -/

/-- The case `δ < 1`, with `lam = exp (-ℓ)`. -/
private theorem depth_ge_aux {q b : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hb : b < 2) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) {lam ℓ : ℝ} (hℓ : 0 < ℓ) (hlam : lam = Real.exp (-ℓ)) (hrate : IsSiteRate q D σ b lam)
    (hrow : ∀ μ : ℝ, lam < μ → μ < 1 →
      ∃ s L₁ : ℕ, 1 ≤ s ∧ ∀ L, L₁ ≤ L → L % 2 = b → RowLe (q : ℝ) (periods L D σ s) (μ ^ s))
    {δ K : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K) :
    ∃ L₀ : ℕ, ∀ (L T k : ℕ) (ε : ℝ), L₀ ≤ L → L % 2 = b → 2 ≤ k → 0 < ε → ε ≤ 1 →
      ApproxDesign.IsStrongRelativeDesign (ApproxDesign.circuitLaw q (brickwork L D T σ).get) k ε →
        (1 - δ) * (2 * D * (2 * (L : ℝ) ^ D * Real.log q + min (Real.log (1 / ε)) (K * (L : ℝ) ^ D)) / ℓ) ≤ T := by
  have hq1 := one_lt_cast hq
  have hq0 : (0 : ℝ) < q := one_pos.trans hq1
  have h2D : (0 : ℝ) < 2 * D := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith only [this]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log q := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    exact Real.log_pos hq1
  -- the constants
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (2 * x + K) / ℓ + 1 := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by
    rw [hK₁]
    positivity
  have hK₁ℓ : K₁ * ℓ = 2 * x + K + ℓ := by rw [hK₁, add_mul, div_mul_cancel₀ _ hℓ.ne', one_mul]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (δ * ℓ / 2) (x / (6 * K₁)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by positivity) (by positivity)
  have hηδ : η ≤ δ * ℓ / 2 := hη.trans_le (min_le_left _ _)
  have hηK : η * (6 * K₁) ≤ x := (le_div_iff₀ (by positivity)).1 (hη.trans_le (min_le_right _ _))
  have hηℓ : η < ℓ := by nlinarith only [hηδ, mul_pos (sub_pos.2 hδ1) hℓ, hℓ]
  obtain ⟨s₁, L₁, hs₁, hrow₁⟩ := hrow (Real.exp (-(ℓ - η)))
    (by rw [hlam]; exact Real.exp_lt_exp.2 (by linarith only [hη0]))
    (Real.exp_lt_one_iff.2 (by linarith only [hηℓ]))
  obtain ⟨ω, L₂, hω, hsite⟩ := exists_block hq hD hb hσ hℓ hlam hrate hη0
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = x + (1 + s₁) * ℓ := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ := exists_mul_le_exp (C := 2 * q * K₁ * Real.exp c₀) (c := x / 3) (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_mul_le_exp (C := 8 * (q : ℝ) ^ 2) (c := δ / 2 * x) (by positivity) (by positivity)
  obtain ⟨L₃, hL₃⟩ : ∃ L₃ : ℕ, L₃ = ⌈(ℓ + η) * ω / (δ / 2 * x)⌉₊ := ⟨_, rfl⟩
  refine ⟨L₁ + L₂ + L₃ + N₁ + N₂ + ω + 4, fun L T k ε hL hLb hk hε hε1 hdes => ?_⟩
  by_contra hcon
  have hlt := (not_le.1 hcon).le
  rw [← hx] at hlt
  -- the number of sites
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = L ^ D := ⟨_, rfl⟩
  have hLn : L ≤ n := by
    rw [hn]
    exact Nat.le_self_pow (by omega) L
  have hLLn : L * L ≤ n := by
    rw [hn, ← sq]
    exact Nat.pow_le_pow_right (by omega) hD
  have hnr : (L : ℝ) ^ D = n := by rw [hn, Nat.cast_pow]
  rw [hnr] at hlt
  have hLLr : (L : ℝ) * L ≤ n := by exact_mod_cast hLLn
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have hxn : 0 < x * n := mul_pos hx0 hn0
  -- the blocks
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ω * L := ⟨_, rfl⟩
  have hs0 : 1 ≤ s := by
    rw [hs]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = T / (2 * D) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = P / s + 1 := ⟨_, rfl⟩
  have hTM : T ≤ 2 * D * (s * M) := by
    have h1 : T < 2 * D * (P + 1) := by
      rw [hP]
      exact Nat.lt_mul_div_succ T (by omega)
    have h2 : P < s * M := by
      rw [hM]
      exact Nat.lt_mul_div_succ P (by omega)
    exact h1.le.trans (Nat.mul_le_mul_left _ h2)
  have hsM : s * M ≤ P + s := by
    rw [hM, mul_add_one]
    exact Nat.add_le_add_right (Nat.mul_div_le P s) s
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (T : ℝ) / (2 * D) := ⟨_, rfl⟩
  have hPt : (P : ℝ) ≤ t := by
    rw [ht, le_div_iff₀ h2D, hP]
    exact_mod_cast Nat.div_mul_le_self T (2 * D)
  have hNt : (s : ℝ) * M ≤ t + s := by
    have h1 : (s : ℝ) * M ≤ P + s := by exact_mod_cast hsM
    linarith only [h1, hPt]
  -- the exponent of the assumed error
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = min (Real.log (1 / ε)) (K * n) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact le_min (Real.log_nonneg (one_le_one_div hε hε1)) (by positivity)
  have hvK : v ≤ K * n := hv.trans_le (min_le_right _ _)
  have hεv : ε ≤ Real.exp (-v) := by
    have h1 : v ≤ Real.log (1 / ε) := hv.trans_le (min_le_left _ _)
    rw [one_div, Real.log_inv] at h1
    calc ε = Real.exp (Real.log ε) := (Real.exp_log hε).symm
      _ ≤ Real.exp (-v) := Real.exp_le_exp.2 (by linarith only [h1])
  rw [← hv] at hlt
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * n * x + v := ⟨_, rfl⟩
  rw [← hX] at hlt
  have hX2 : 2 * (x * n) ≤ X := by linarith only [hX, hv0]
  have hX0 : 0 ≤ X := by linarith only [hX2, hxn]
  have htX : t * ℓ ≤ (1 - δ) * X := by
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ h2D]
    have h1 := mul_le_mul_of_nonneg_right hlt hℓ.le
    have h2 : (1 - δ) * (2 * D * X / ℓ) * ℓ = (1 - δ) * X * (2 * D) := by
      rw [mul_assoc, div_mul_cancel₀ _ hℓ.ne']
      ring
    exact h1.trans_eq h2
  have hsn : (ℓ + η) * s ≤ δ / 2 * (x * n) := by
    have h1 : (ℓ + η) * ω / (δ / 2 * x) ≤ L := by
      refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
      rw [← hL₃]
      omega
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    have h3 := mul_le_mul_of_nonneg_left hLLr (by positivity : 0 ≤ δ / 2 * x)
    have h4 : (s : ℝ) = ω * L := by rw [hs, Nat.cast_mul]
    rw [h4]
    linarith only [h2, h3]
  have hexp := exponent_le hℓ hη0 hδ hηδ hX2 hX0 htX hNt hsn
  have hNK : (s : ℝ) * M ≤ K₁ * n := by
    have h1 : (s : ℝ) ≤ n := by
      have h2 : s ≤ n := by
        rw [hs]
        exact (Nat.mul_le_mul_right L (by omega)).trans hLLn
      exact_mod_cast h2
    refine le_of_mul_le_mul_right ?_ hℓ
    have h3 := mul_le_mul_of_nonneg_right hNt hℓ.le
    have h4 := mul_le_mul_of_nonneg_right h1 hℓ.le
    have h5 := mul_nonneg hδ.le hX0
    have h6 : K₁ * n * ℓ = 2 * n * x + K * n + n * ℓ := by linear_combination (n : ℝ) * hK₁ℓ
    rw [h6]
    linarith only [h3, h4, h5, htX, hX, hvK]
  -- the parameters of the iteration
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp (-((ℓ + η) * s)) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact (Real.exp_pos _).le
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((q : ℝ) ^ (2 * n / 3))⁻¹ := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    positivity
  have hθx : θ ≤ Real.exp (-(x * ((2 * n - 2) / 3))) := by
    rw [hθ, hx]
    exact inv_pow_floor_le hq n
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp ((1 + s₁) * ℓ + 2 * η * (s * M)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact (Real.exp_pos _).le
  have hblock : ∀ A : Finset (Fin (L ^ D)), κ * nontrivWeight (q : ℝ) A - κ * θ * nontriv A ≤
      schedAct (q : ℝ) (periods L D σ s) (nontrivWeight q) A := by
    have h1 : ∀ a : Fin (L ^ D), 2 * ((L ^ D : ℕ) : ℝ) * κ ≤ siteRow q (periods L D σ s) a := by
      rw [hκ, hs]
      exact hsite L (by omega) (by omega) hLb
    have h2 : 1 / (q : ℝ) ^ (2 * L ^ D / 3) ≤ κ := by
      rw [← hn, one_div, ← hθ]
      refine hθx.trans ?_
      rw [hκ]
      refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_right hδ1.le hxn.le
      have h4 := mul_le_mul_of_nonneg_left hn4 hx0.le
      linarith only [h3, h4, hsn]
    have h5 : κ / (q : ℝ) ^ (2 * L ^ D / 3) = κ * θ := by rw [hθ, hn, div_eq_mul_inv]
    intro A
    have h6 := schedAct_nontrivWeight_ge hq h1 h2 hκ0 A
    rwa [h5] at h6
  have hw : ∀ m ≤ M, RowLe (q : ℝ) (periods L D σ (s * m)) (κ ^ m * B) := by
    intro m hm
    rw [hκ, hB]
    exact rowLe_blocks hq (by omega) hσ hη0 hηℓ hs₁ (hrow₁ L (by omega) hLb) hm
  have hsmall : M * (θ * B) ≤ (2 * (q : ℝ))⁻¹ := by
    have h1 : (M : ℝ) ≤ K₁ * n := by
      have h2 : (1 : ℝ) ≤ s := by exact_mod_cast hs0
      have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
      linarith only [h3, hNK]
    have h4 : θ * B ≤ Real.exp (c₀ + -(x / 3 * n)) := by
      rw [hB]
      refine (mul_le_mul_of_nonneg_right hθx (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h5 := mul_le_mul_of_nonneg_left hNK hη0.le
      have h6 := mul_le_mul_of_nonneg_right hηK hn0.le
      linarith only [h5, h6, hc₀, hx0]
    have h7 : (0 : ℝ) < 2 * q := by linarith only [hq0]
    rw [← one_div, le_div_iff₀ h7]
    calc M * (θ * B) * (2 * q) ≤ K₁ * n * Real.exp (c₀ + -(x / 3 * n)) * (2 * q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h4 (mul_nonneg hθ0 hB0) (by positivity)) h7.le
      _ = 2 * q * K₁ * Real.exp c₀ * n * Real.exp (-(x / 3 * n)) := by
          rw [Real.exp_add]
          ring
      _ ≤ Real.exp (x / 3 * n) * Real.exp (-(x / 3 * n)) :=
          mul_le_mul_of_nonneg_right (hN₁ n (by omega)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  -- the two bounds on the weight
  have hn2 : 2 ≤ L ^ D := by
    rw [← hn]
    omega
  obtain ⟨y⟩ : Nonempty (Fin (L ^ D)) := ⟨⟨0, by omega⟩⟩
  have hW := weight_ge_of_blocks hq hσ hκ0 hθ0 hblock hw hTM hn2 hsmall y
  have hW' := weight_le_of_design hq hk hdes y
  have hp := pihat_singleton_le hq (by omega) y
  have hcast : ((L ^ D : ℕ) : ℝ) = n := by rw [hn]
  rw [hcast] at hW' hp
  rw [← hx] at hp
  have hp0 : 0 ≤ pihat q (L ^ D) {y} := by
    rw [pihat_singleton]
    exact div_nonneg (by linarith only [four_le_sq hq])
      (by linarith only [one_lt_sq_pow hq (by omega : 1 ≤ L ^ D)])
  have h1 : κ ^ M / 4 ≤ n * ε * pihat q (L ^ D) {y} := by
    have h2 := mul_le_mul_of_nonneg_left hW (half_pos hq0).le
    have h3 : (q : ℝ) / 2 * (κ ^ M * (2 * (q : ℝ))⁻¹) = κ ^ M / 4 := by
      rw [mul_inv]
      linear_combination κ ^ M / 4 * mul_inv_cancel₀ hq0.ne'
    exact h3.symm.trans_le (h2.trans hW')
  have h2 : Real.exp (-X) * Real.exp (δ / 2 * x * n) ≤ κ ^ M := by
    have h3 : κ ^ M = Real.exp (-((ℓ + η) * (s * M))) := by
      rw [hκ, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [h3, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hexp])
  have h4 : n * ε * pihat q (L ^ D) {y} ≤ n * Real.exp (-v) * ((q : ℝ) ^ 2 * Real.exp (-(2 * n * x))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hεv hn0.le) hp hp0 (by positivity)
  have h5 : n * Real.exp (-v) * ((q : ℝ) ^ 2 * Real.exp (-(2 * n * x))) = Real.exp (-X) * ((q : ℝ) ^ 2 * n) := by
    rw [hX, neg_add, Real.exp_add]
    ring
  have h6 := mul_le_mul_of_nonneg_left (hN₂ n (by omega)) (Real.exp_pos (-X)).le
  have h7 : 0 < Real.exp (-X) * ((q : ℝ) ^ 2 * n) := by positivity
  linarith only [h1, h2, h4, h5, h6, h7]

/-- **The lower bound on the depth.** If brickwork is a strong relative design of any order `k ≥ 2` with error
`ε ≤ 1` on a large grid, its depth is at least `(1 - δ) 2 D (2 n log q + min (log (1/ε)) (K n)) / log (1/lam)`. The
last hypothesis is the property of `lam` in `exists_rate`. -/
theorem depth_ge_of_design {q b : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hb : b < 2) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hrate : IsSiteRate q D σ b lam)
    (hrow : ∀ μ : ℝ, lam < μ → μ < 1 →
      ∃ s L₁ : ℕ, 1 ≤ s ∧ ∀ L, L₁ ≤ L → L % 2 = b → RowLe (q : ℝ) (periods L D σ s) (μ ^ s))
    {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) :
    ∃ L₀ : ℕ, ∀ (L T k : ℕ) (ε : ℝ), L₀ ≤ L → L % 2 = b → 2 ≤ k → 0 < ε → ε ≤ 1 →
      ApproxDesign.IsStrongRelativeDesign (ApproxDesign.circuitLaw q (brickwork L D T σ).get) k ε →
        (1 - δ) * (2 * D * (2 * (L : ℝ) ^ D * Real.log q + min (Real.log (1 / ε)) (K * (L : ℝ) ^ D)) /
          Real.log (1 / lam)) ≤ T := by
  have h1 : Real.log (1 / lam) = -Real.log lam := by rw [one_div, Real.log_inv]
  have hℓ : 0 < Real.log (1 / lam) := by
    rw [h1]
    exact neg_pos.2 (Real.log_neg hlam0 hlam1)
  rcases lt_or_ge δ 1 with hδ1 | hδ1
  · exact depth_ge_aux hq hD hb hσ hℓ (by rw [h1, neg_neg, Real.exp_log hlam0]) hrate hrow hδ hδ1 hK
  · refine ⟨0, fun L T k ε _ _ _ hε hε1 _ => ?_⟩
    have h2 : 0 ≤ min (Real.log (1 / ε)) (K * (L : ℝ) ^ D) :=
      le_min (Real.log_nonneg (one_le_one_div hε hε1)) (by positivity)
    have h3 : 0 ≤ 2 * (L : ℝ) ^ D * Real.log q := mul_nonneg (by positivity) (Real.log_pos (one_lt_cast hq)).le
    have h4 : 0 ≤ 2 * D * (2 * (L : ℝ) ^ D * Real.log q + min (Real.log (1 / ε)) (K * (L : ℝ) ^ D)) /
        Real.log (1 / lam) := div_nonneg (mul_nonneg (by positivity) (add_nonneg h3 h2)) hℓ.le
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hδ1]) h4).trans (Nat.cast_nonneg T)

end StrongDesign.GridSharp

end
