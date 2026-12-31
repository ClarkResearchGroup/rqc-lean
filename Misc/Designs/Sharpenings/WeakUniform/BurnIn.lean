import Misc.Designs.Sharpenings.Merge.InitialCost
import Misc.Designs.Sharpenings.WeakUniform.FreeMerging
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.GlobalBurnIn

/-!
# Burn-in for positive operators

For a positive semidefinite operator `Y`, a number of steps independent of `n` (in units of `1 / μ`) brings the squared norm of
the average over the circuit below `exp (x n)` times that of the Haar average, for every `x > 0`. No twirl is applied to the
output.

## Main results

* `hsN_partCE_bigP_le_start`: the bound at every time, `exp (A sepRho P)` with `A = burnA q k`;
* `Circuit.MergesFree.hsN_run_le_exp`: the burn-in.

**Proof idea.** At the start the sites `S` outside of the blocks with at least two sites are twirled together, which costs a
factor `q ^ (2 |S| k)`. The set `S` and the blocks with at least two sites form a partition with at most as many separated pairs
as `P`, so that the index bound `hsN_partCE_le` applies. The burn-in combines this bound, for partitions with few separated
pairs, with the merging inequality for the others.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

variable {n q : ℕ}

/-- The constant in the exponent at the start. -/
def burnA (q k : ℕ) : ℝ := 1 + Real.log (relKappa q k) + 4 * k * Real.log q

/-- `burnA` has the order `k log (2k)`. -/
theorem burnA_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    burnA q k ≤ (34 + 8 * (Real.log q / Real.log 2)) * (k * Real.log (2 * k)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log two_pos (by linarith only [hk1])
  have h2 : Real.log q ≤ Real.log q / Real.log 2 * Real.log (2 * k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
    exact mul_le_mul_of_nonneg_left hL (Real.log_natCast_nonneg q)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * k)
  unfold burnA
  linarith only [relKappa_log_le hq hk, h3]

theorem one_le_burnA {q : ℕ} (hq : 1 ≤ q) (k : ℕ) : 1 ≤ burnA q k := by
  have h1 : 0 ≤ Real.log (relKappa q k) := Real.log_nonneg (one_le_relKappa hq)
  have h2 : 0 ≤ 4 * (k : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) (Real.log_natCast_nonneg q)
  unfold burnA
  linarith only [h1, h2]

/-! ## The start -/

/-- The sites outside of the blocks with at least two sites. -/
theorem exists_smallSites (P : List (Finset (Fin n))) :
    ∃ S : Finset (Fin n), ∀ x, x ∈ S ↔ ∀ A ∈ bigP P, x ∉ A := by
  classical
  exact ⟨univ.filter (fun x => ∀ A ∈ bigP P, x ∉ A),
    fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))⟩

/-- A block with at least two sites belongs to `bigP P`. -/
theorem mem_bigP_of_two_le {P : List (Finset (Fin n))} {A : Finset (Fin n)} (hA : A ∈ P) (hc : 2 ≤ A.card) :
    A ∈ bigP P := List.mem_filter.2 ⟨hA, decide_eq_true hc⟩

/-- The remaining sites together with the blocks with at least two sites form a partition. -/
theorem validP_smallSites_cons {P : List (Finset (Fin n))} (hP : ValidP P) {S : Finset (Fin n)}
    (hS : ∀ x, x ∈ S ↔ ∀ A ∈ bigP P, x ∉ A) : ValidP (S :: bigP P) := by
  refine ⟨List.pairwise_cons.2 ⟨fun A hA => Finset.disjoint_left.2 fun x hx hxA => (hS x).1 hx A hA hxA,
    pairwise_bigP hP⟩, fun x => ?_⟩
  by_cases h : ∃ A ∈ bigP P, x ∈ A
  · obtain ⟨A, hA, hx⟩ := h
    exact ⟨A, List.mem_cons_of_mem _ hA, hx⟩
  · exact ⟨S, List.mem_cons_self, (hS x).2 fun A hA hx => h ⟨A, hA, hx⟩⟩

/-- This partition has at most as many separated pairs as `P`. -/
theorem sepRho_smallSites_cons_le {P : List (Finset (Fin n))} (hP : ValidP P) {S : Finset (Fin n)}
    (hS : ∀ x, x ∈ S ↔ ∀ A ∈ bigP P, x ∉ A) : sepRho (S :: bigP P) ≤ sepRho P := by
  have hQ := validP_smallSites_cons hP hS
  have h : ∀ x y : Fin n, sepInd (S :: bigP P) x y ≤ sepInd P x y := by
    intro x y
    by_cases h : ∃ A ∈ P, x ∈ A ∧ y ∈ A
    · obtain ⟨A, hA, hx, hy⟩ := h
      rw [sepInd_eq_zero hA hx hy]
      by_cases hc : 2 ≤ A.card
      · exact (sepInd_eq_zero (List.mem_cons_of_mem _ (mem_bigP_of_two_le hA hc)) hx hy).le
      · have h1 : A.card ≤ 1 := by omega
        have hxy : x = y := Finset.card_le_one.1 h1 x hx y hy
        rw [hxy]
        exact (sepInd_self hQ y).le
    · rw [sepInd_eq_one h]
      exact sepInd_le_one _ x y
  unfold sepRho sepSum
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y)
    (Nat.cast_nonneg n)

/-- The number of sites outside of the blocks with at least two sites is at most `2 sepRho P`. -/
theorem card_smallSites_le {P : List (Finset (Fin n))} (hn : 2 ≤ n) {S : Finset (Fin n)}
    (hS : ∀ x, x ∈ S ↔ ∀ A ∈ bigP P, x ∉ A) : (S.card : ℝ) ≤ 2 * sepRho P := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hrow : ∀ x ∈ S, (n : ℝ) / 2 ≤ ∑ y, sepInd P x y := by
    intro x hx
    have h1 : ∀ y ∈ ({x} : Finset (Fin n))ᶜ, (1 : ℝ) ≤ sepInd P x y := by
      intro y hy
      have hyx : y ≠ x := fun h => Finset.mem_compl.1 hy (Finset.mem_singleton.2 h)
      refine le_of_eq (sepInd_eq_one ?_).symm
      rintro ⟨C, hC, hxC, hyC⟩
      have h2 : 2 ≤ C.card := by
        by_contra hc
        have h3 : C.card ≤ 1 := by omega
        exact hyx (Finset.card_le_one.1 h3 y hyC x hxC)
      exact (hS x).1 hx C (mem_bigP_of_two_le hC h2) hxC
    have h2 : (({x} : Finset (Fin n))ᶜ).card + 1 = n := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      omega
    have h3 : ((({x} : Finset (Fin n))ᶜ).card : ℝ) + 1 = n := by exact_mod_cast h2
    calc (n : ℝ) / 2 ≤ (({x} : Finset (Fin n))ᶜ).card := by linarith only [h3, hnR]
      _ = ∑ _y ∈ ({x} : Finset (Fin n))ᶜ, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ y ∈ ({x} : Finset (Fin n))ᶜ, sepInd P x y := Finset.sum_le_sum h1
      _ ≤ ∑ y, sepInd P x y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => sepInd_nonneg P x y
  have e : sepSum P (fun x : Fin n => x) = ∑ x, ∑ y, sepInd P x y := rfl
  have h4 : (S.card : ℝ) * (n / 2) ≤ sepSum P (fun x : Fin n => x) := by
    rw [e]
    calc (S.card : ℝ) * (n / 2) = ∑ _x ∈ S, (n : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, ∑ y, sepInd P x y := Finset.sum_le_sum hrow
      _ ≤ ∑ x, ∑ y, sepInd P x y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
            Finset.sum_nonneg fun y _ => sepInd_nonneg P x y
  have h5 : (S.card : ℝ) / 2 ≤ sepRho P := by
    unfold sepRho
    rw [le_div_iff₀ hn0]
    linarith only [h4]
  linarith only [h5]

/-- **The start.** For a positive operator the squared norm after the twirls of the blocks with at least two sites is at most
`exp (A sepRho P)` times the one after the global twirl. -/
theorem hsN_partCE_bigP_le_start {k t : ℕ} (α : Type) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 2 ≤ n) (ht : t ≤ k)
    {Y : SecOp n q t 0 α} (hY : Y.PosSemidef) {P : List (Finset (Fin n))} (hP : ValidP P) :
    hsN (partCE t α (bigP P) Y) ≤ Real.exp (burnA q k * sepRho P) * hsN (haarCE t 0 α Y) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hκ : 1 ≤ relKappa q k := one_le_relKappa hq1
  have hκ0 : 0 < relKappa q k := one_pos.trans_le hκ
  have hlκ : 0 ≤ Real.log (relKappa q k) := Real.log_nonneg hκ
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  obtain ⟨S, hS⟩ := exists_smallSites P
  have hQ := validP_smallSites_cons hP hS
  have hdis : ∀ A ∈ bigP P, Disjoint S A := (List.pairwise_cons.1 hQ.1).1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = nBlocks (S :: bigP P) - 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = S.card := ⟨_, rfl⟩
  have hmρ : (m : ℝ) ≤ sepRho P := by
    rw [hm]
    exact (nBlocks_sub_one_le_sepRho hQ (by omega)).trans (sepRho_smallSites_cons_le hP hS)
  have hbρ : (b : ℝ) ≤ 2 * sepRho P := by
    rw [hb]
    exact card_smallSites_le hn hS
  have hρ0 := sepRho_nonneg P
  -- one twirl of all remaining sites
  have hV : (partCE t α (bigP P) Y).PosSemidef := (isCondExp_partCE t α (pairwise_bigP hP)).posSemidef Y hY
  have hid : Rqc.IsCondExp (LinearMap.id : SecOp n q t 0 α →ₗ[ℂ] SecOp n q t 0 α) := Rqc.isCondExp_linearMap_id
  have h1 := hsN_le_of_cpLe hid (isCondExp_regionCE (q := q) t 0 α S)
    (relIdx_id_cpLe (q := q) α hq1 ht (W := S) (b := b) hb.ge) hV
  rw [LinearMap.id_apply] at h1
  have h2 : regionCE t 0 α S (partCE t α (bigP P) Y) = partCE t α (S :: bigP P) Y := by
    rw [siteTw_partCE_cons, siteTw_regionCE_partCE_comm t α hdis]
  have h3 := hsN_partCE_le α hq ht hQ hY
  rw [h2] at h1
  rw [← hm] at h3
  -- the constants
  have hN := hsN_nonneg (haarCE t 0 α Y)
  have e1 : (q : ℝ) ^ (2 * b * k) = Real.exp (((2 * b * k : ℕ) : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq0]
  have e2 : relKappa q k ^ m = Real.exp ((m : ℝ) * Real.log (relKappa q k)) := by
    rw [Real.exp_nat_mul, Real.exp_log hκ0]
  have e3 : ((2 * b * k : ℕ) : ℝ) = 2 * b * k := by
    push_cast
    ring
  have h4 : (q : ℝ) ^ (2 * b * k) * relKappa q k ^ m ≤ Real.exp (burnA q k * sepRho P) := by
    rw [e1, e2, ← Real.exp_add, e3]
    refine Real.exp_le_exp.2 ?_
    have h5 := mul_le_mul_of_nonneg_right hmρ hlκ
    have h6 := mul_le_mul_of_nonneg_right hbρ (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k)) hlq :
      (0 : ℝ) ≤ 2 * k * Real.log q)
    unfold burnA
    linarith only [h5, h6, hρ0]
  have hqp : (0 : ℝ) ≤ (q : ℝ) ^ (2 * b * k) := pow_nonneg hq0.le _
  calc hsN (partCE t α (bigP P) Y) ≤ (q : ℝ) ^ (2 * b * k) * hsN (partCE t α (S :: bigP P) Y) := h1
    _ ≤ (q : ℝ) ^ (2 * b * k) * (relKappa q k ^ m * hsN (haarCE t 0 α Y)) := mul_le_mul_of_nonneg_left h3 hqp
    _ = (q : ℝ) ^ (2 * b * k) * relKappa q k ^ m * hsN (haarCE t 0 α Y) := (mul_assoc _ _ _).symm
    _ ≤ Real.exp (burnA q k * sepRho P) * hsN (haarCE t 0 α Y) := mul_le_mul_of_nonneg_right h4 hN

/-- **The start at every time.** -/
theorem hsN_partCE_bigP_run_le_start (𝒞 : Circuit n) {k t : ℕ} (α : Type) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    (hn : 2 ≤ n) (ht : t ≤ k) {Y : SecOp n q t 0 α} (hY : Y.PosSemidef) (T : ℕ) {P : List (Finset (Fin n))}
    (hP : ValidP P) :
    hsN (partCE t α (bigP P) (𝒞.run q t 0 α T Y)) ≤ Real.exp (burnA q k * sepRho P) * hsN (haarCE t 0 α Y) := by
  have h1 : (𝒞.run q t 0 α T Y).PosSemidef := SiteLaw.posSemidef_ch (𝒞.many T) hY
  have h2 : haarCE t 0 α (𝒞.run q t 0 α T Y) = haarCE t 0 α Y := SiteLaw.haarCE_ch (𝒞.many T) Y
  have h3 := hsN_partCE_bigP_le_start α hq hn ht h1 hP
  rw [h2] at h3
  exact h3

/-! ## The burn-in -/

/-- **The burn-in after `T` steps**, for all partitions. With `A = burnA q k` and `y = μ / (4 A)` the constant in the exponent is
`(1 - y)^T A n`. -/
theorem Circuit.MergesFree.hsN_partCE_bigP_run_le {𝒞 : Circuit n} {k t : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hM : 𝒞.MergesFree q t μ) (hq : 2 ≤ q) (hn : 2 ≤ n) (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : SecOp n q t 0 α} (hY : Y.PosSemidef) (hH : 0 < hsN (haarCE t 0 α Y)) {A y : ℝ} (hA : A = burnA q k)
    (hy : y * A = μ / 4) (T : ℕ) :
    ∀ P, ValidP P → hsN (partCE t α (bigP P) (𝒞.run q t 0 α T Y)) ≤
      Real.exp ((1 - y) ^ T * (A * n) + 1 / 2 * crossPot P) * hsN (haarCE t 0 α Y) := by
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact one_le_burnA (by omega) k
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hy0 : 0 < y := by
    refine pos_of_mul_pos_left ?_ hA0.le
    rw [hy]
    linarith only [hμ0]
  have hy1 : y ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left hA1 hy0.le
    linarith only [h, hy, hμ1]
  induction T with
  | zero =>
    intro P hP
    refine (hsN_partCE_bigP_run_le_start 𝒞 α hq hn ht hY 0 hP).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH.le)
    rw [← hA, pow_zero, one_mul]
    have h1 := mul_le_mul_of_nonneg_left (sepRho_le P) hA0.le
    linarith only [h1, crossPot_nonneg P]
  | succ T ih =>
    intro P hP
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (1 - y) ^ T * (A * n) := ⟨_, rfl⟩
    have hb0 : 0 ≤ b := by
      rw [hb]
      exact mul_nonneg (pow_nonneg (by linarith only [hy1]) T) (mul_nonneg hA0.le (Nat.cast_nonneg n))
    have hb' : (1 - y) ^ (T + 1) * (A * n) = b - y * b := by
      rw [hb, pow_succ]
      ring
    rw [← hb] at ih
    rw [hb']
    rcases le_total (y * b) (μ / 2 * sepRho P) with h | h
    · -- many separated pairs: the gain of one step
      have h1 := hM α (𝒞.run q t 0 α T Y) (1 / 2) b 0 (hsN (haarCE t 0 α Y)) (by norm_num) (by norm_num) le_rfl hH
        (fun Q hQ => by
          rw [zero_add]
          exact ih Q hQ) P hP
      rw [zero_add] at h1
      rw [Circuit.run_succ]
      refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH.le)
      linarith only [h]
    · -- few separated pairs: the start
      refine (hsN_partCE_bigP_run_le_start 𝒞 α hq hn ht hY (T + 1) hP).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH.le)
      rw [← hA]
      have h1 := mul_le_mul_of_nonneg_left h hA0.le
      have h2 : A * (y * b) = μ * (b / 4) := by
        calc A * (y * b) = y * A * b := by ring
          _ = μ * (b / 4) := by
            rw [hy]
            ring
      have h3 : μ * (A * sepRho P) ≤ μ * (b / 2) := by linarith only [h1, h2]
      have h4 := le_of_mul_le_mul_left h3 hμ0
      have h5 := mul_le_mul_of_nonneg_right hy1 hb0
      linarith only [h4, h5, hb0, crossPot_nonneg P]

/-- **The burn-in.** -/
theorem Circuit.MergesFree.hsN_run_le_exp {𝒞 : Circuit n} {k t : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hM : 𝒞.MergesFree q t μ) (hq : 2 ≤ q) (hn : 2 ≤ n) (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : SecOp n q t 0 α} (hY : Y.PosSemidef) (T i : ℕ) :
    hsN (𝒞.run q t 0 α (T + i) Y) ≤
      Real.exp ((1 - μ / (4 * burnA q k)) ^ T * (burnA q k * n) + 1 + (1 - μ / 2) ^ i * (3 * n)) * hsN (haarCE t 0 α Y) := by
  have hn1 : 1 ≤ n := by omega
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rcases (hsN_nonneg (haarCE t 0 α Y)).eq_or_lt with h0 | hH
  · have h := hsN_partCE_bigP_run_le_start 𝒞 α hq hn ht hY (T + i) (validP_singlesP n)
    rw [partCE_bigP_singlesP, ← h0, mul_zero] at h
    rw [← h0, mul_zero]
    exact h
  · obtain ⟨A, hA⟩ : ∃ A : ℝ, A = burnA q k := ⟨_, rfl⟩
    have hA1 : 1 ≤ A := by
      rw [hA]
      exact one_le_burnA (by omega) k
    have hA0 : A ≠ 0 := (one_pos.trans_le hA1).ne'
    obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = μ / (4 * A) := ⟨_, rfl⟩
    have hy : y * A = μ / 4 := by
      rw [hyd, div_mul_eq_mul_div, mul_div_mul_right _ _ hA0]
    rw [← hA, ← hyd]
    have hT := Circuit.MergesFree.hsN_partCE_bigP_run_le hμ0 hμ1 hM hq hn ht α hY hH hA hy T
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (1 - y) ^ T * (A * n) := ⟨_, rfl⟩
    rw [← hb] at hT ⊢
    have hstart : ∀ P, ValidP P → hsN (partCE t α (bigP P) (𝒞.run q t 0 α T Y)) ≤
        (0 + Real.exp (b + crossPot P)) * hsN (haarCE t 0 α Y) := by
      intro P hP
      rw [zero_add]
      refine (hT P hP).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH.le)
      linarith only [crossPot_nonneg P]
    have h1 := Circuit.MergesFree.decay hμ0.le hμ1 hM hn1 α (𝒞.run q t 0 α T Y) le_rfl hH hstart i (singlesP n)
      (validP_singlesP n)
    rw [partCE_bigP_singlesP, ← Circuit.run_add, zero_add] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH.le)
    have hx0 : 0 ≤ (1 - μ / 2) ^ i := pow_nonneg (by linarith only [hμ1]) _
    have hcp : crossPot (singlesP n) ≤ 3 * n := by
      linarith only [crossPot_le (validP_singlesP n) hn1, sepRho_le (singlesP n), hn1R]
    have h3 := mul_le_mul_of_nonneg_left hcp hx0
    linarith only [h3]

end StrongKDesign.UnifAdd

end
