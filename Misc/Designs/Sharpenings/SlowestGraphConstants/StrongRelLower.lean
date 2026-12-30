import Designs.LowerBounds.EveryCircuitStrongRel.Proof
import Misc.Designs.Sharpenings.GridStrongRel.KernelBounds
import Misc.Designs.Sharpenings.SlowestGraphConstants.IidMean
import Misc.Designs.Sharpenings.SlowestGraphConstants.Statement
import Misc.Designs.Sharpenings.SlowestGraphConstants.WeakAdditiveLower
import Misc.Designs.Sharpenings.SlowestGraphWeak.Proof

/-!
# Strong relative error on a lollipop: the lower bound

A Pauli operator at the first site of the path must leave the first `m + 1` sites with probability close to one. On a
lollipop the probability to stay is at least `q^(-m-1) (1 - κ/E)^T / (4 m)` with `κ` close to `weakGap q`.

## Main results

* `sum_inside_eq_schedAct`: the probability to stay in a set `A`, for a fixed list of gates.
* `mean_schedAct_lowWeight_le`: under strong relative error the probability to stay in a set `A` is at most
  `C (q^(2|A|) - 1)/(q^(2n) - 1)`.
* `lollipop_strongRel_finite`: the bound before the choice of the number of gates.
* `lollipopStrongRelLower : LollipopStrongRelLower`.
-/

open Finset

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign StrongDesign.SlowestGraphWeak
open BlockEquilibration (cWall)
open StrongDesign.GridSharp (lowWeight)
open StrongDesign.WeakRelativeLower (schedAct)
open ApproxDesign (IsStrongRelativeDesign randomEdgeLaw)

open private pow_le_wall_diag from Misc.Designs.Sharpenings.SlowestGraphWeak.Walls

variable {n q : ℕ}

/-! ## The probability to stay in a set -/

/-- The support of a Pauli operator never becomes empty. -/
theorem suppKernel_empty (q : ℕ) (S : List (Edge n)) {B : Finset (Fin n)} (hB : B.Nonempty) :
    suppKernel q S.get B ∅ = 0 := by
  rw [Graphical.suppKernel_apply]
  change ∑ m : Fin S.length → Graphical.Mark, Graphical.wtSeq q m *
    (if Graphical.suppMap S.get m B = ∅ then (1 : ℝ) else 0) = 0
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [ite_eq_right (suppMap_nonempty S.get m hB).ne_empty, mul_zero]

/-- The probability that the support of a string lies in `A` after the gates, in terms of the two-copy process. -/
theorem sum_inside_eq_schedAct [NeZero q] (hq : 2 ≤ q) (S : List (Edge n)) {s : PString n q} (hs : (supp s).Nonempty)
    (A : Finset (Fin n)) :
    ∑ a ∈ RelativeMixed.inside q A, circuitKernel S.get s a =
      (q : ℝ) ^ A.card * schedAct (q : ℝ) S (lowWeight (q : ℝ) (supp s)) A := by
  have hq0 : (q : ℝ) ^ A.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  obtain ⟨φ, hφ1, hφ0⟩ : ∃ φ : Finset (Fin n) → ℝ, (∀ T, T.Nonempty → T ⊆ A → φ T = 1) ∧
      ∀ T, ¬ (T.Nonempty ∧ T ⊆ A) → φ T = 0 :=
    ⟨fun T => if T.Nonempty ∧ T ⊆ A then 1 else 0, fun T h1 h2 => ite_eq_left ⟨h1, h2⟩, fun T h => ite_eq_right h⟩
  have hmem : ∀ a : PString n q, a ∈ RelativeMixed.inside q A ↔ (supp a).Nonempty ∧ supp a ⊆ A := fun a => by
    rw [RelativeMixed.mem_inside_iff_supp]
    refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h => ?_⟩
    · by_contra hne
      exact Finset.disjoint_left.1 h hi (Finset.mem_compl.2 hne)
    · exact Finset.disjoint_left.2 fun i hi hic => Finset.mem_compl.1 hic (h hi)
  have h1 : ∑ a ∈ RelativeMixed.inside q A, circuitKernel S.get s a = ∑ a, circuitKernel S.get s a * φ (supp a) := by
    have h : ∀ a, circuitKernel S.get s a * φ (supp a) =
        if a ∈ RelativeMixed.inside q A then circuitKernel S.get s a else 0 := by
      intro a
      by_cases ha : a ∈ RelativeMixed.inside q A
      · obtain ⟨b1, b2⟩ := (hmem a).1 ha
        rw [ite_eq_left ha, hφ1 _ b1 b2, mul_one]
      · have h0 : φ (supp a) = 0 := hφ0 _ fun h' => ha ((hmem a).2 h')
        rw [ite_eq_right ha, h0, mul_zero]
    simp only [h, Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∑ a, circuitKernel S.get s a * φ (supp a) = ∑ T, suppKernel q S.get (supp s) T * φ T :=
    sum_circuitKernel_supp hq S.get s φ
  have h3 : ∀ T, suppKernel q S.get (supp s) T * φ T =
      (q : ℝ) ^ A.card * (suppKernel q S.get (supp s) T * lowWeight (q : ℝ) T A) := by
    intro T
    by_cases hT : T ⊆ A
    · rcases T.eq_empty_or_nonempty with h0 | h0
      · have h4 : suppKernel q S.get (supp s) T = 0 := by
          rw [h0]
          exact suppKernel_empty q S hs
        rw [h4, zero_mul, zero_mul, mul_zero]
      · rw [hφ1 T h0 hT, StrongDesign.GridSharp.lowWeight_of hT, mul_left_comm, mul_inv_cancel₀ hq0]
    · rw [hφ0 T fun h => hT h.2, StrongDesign.GridSharp.lowWeight_of_not hT, mul_zero, mul_zero]
  rw [h1, h2, Finset.sum_congr rfl fun T _ => h3 T, ← Finset.mul_sum,
    StrongDesign.GridSharp.suppKernel_low (q := q) (by omega) S (supp s) A]

/-- **The test at the start site `x`, for a set `A`.** The left side is `q^(-|A|)` times the probability that the support
of a Pauli operator on `x` lies in `A` after the circuit. -/
theorem mean_schedAct_lowWeight_le (hq : 2 ≤ q) {X : RandomSchedule n} {C : ℝ} (hrel : SecRelUpper (randLaw q X) 1 1 C)
    (x : Fin n) (A : Finset (Fin n)) :
    X.mean (fun S => schedAct (q : ℝ) S (lowWeight (q : ℝ) {x}) A) ≤
      C * (((q : ℝ) ^ (2 * A.card) - 1) / ((q : ℝ) ^ (2 * n) - 1)) * ((q : ℝ) ^ A.card)⁻¹ := by
  have : NeZero q := ⟨by omega⟩
  have hn : 1 ≤ n := by
    have := x.2
    omega
  have hp : (0 : ℝ) < (q : ℝ) ^ A.card := pow_pos (Nat.cast_pos.2 (by omega)) _
  obtain ⟨s, hsx⟩ := RelativeMixed.exists_supp_eq hq ({x} : Finset (Fin n))
  have hsn : (supp s).Nonempty := by
    rw [hsx]
    exact Finset.singleton_nonempty x
  have hs : s ≠ 0 := fun h0 => hsn.ne_empty ((supp_eq_empty_iff s).2 h0)
  have hsum := Finset.sum_le_sum (s := RelativeMixed.inside q A) fun a _ =>
    RelativeMixed.mean_le_haar hrel (RelativeMixed.pcCoeff (pauli s) a)
  simp only [RelativeMixed.sum_pcCoeff] at hsum
  rw [← Finset.mul_sum, RelativeMixed.sum_haar hq hn A hs, ← X.mean_sum] at hsum
  simp only [RelativeMixed.integral_pc_sq hq] at hsum
  have hS : ∀ S : List (Edge n), ∑ a ∈ RelativeMixed.inside q A, circuitKernel S.get s a =
      (q : ℝ) ^ A.card * schedAct (q : ℝ) S (lowWeight (q : ℝ) {x}) A := fun S => by
    rw [sum_inside_eq_schedAct hq S hsn A, hsx]
  have h1 : X.mean (fun S => ∑ a ∈ RelativeMixed.inside q A, circuitKernel S.get s a) =
      (q : ℝ) ^ A.card * X.mean fun S => schedAct (q : ℝ) S (lowWeight (q : ℝ) {x}) A :=
    (congrArg X.mean (funext hS)).trans (X.mean_const_mul _ _)
  have h2 := h1.symm.le.trans hsum
  rw [← pow_mul, ← pow_mul] at h2
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  exact (mul_comm _ _).le.trans h2

/-- **The bound before the choice of the number of gates.** -/
theorem lollipop_strongRel_finite {L m T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hL : L < n) (hm : 1 ≤ m) (hmL : 2 * m + 1 ≤ L)
    (hE : 2 ≤ reE (lollipop n L)) (h : IsStrongRelativeDesign (randomEdgeLaw q (reW (lollipop n L)) T) 2 ε) :
    (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T ≤
      4 * m * ((1 + ε) * (((q : ℝ) ^ (2 * (m + 1)) - 1) / ((q : ℝ) ^ (2 * n) - 1))) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  have hw0 := StrongKDesign.reW_nonneg (lollipop n L)
  have hw1 : ∑ e, reW (lollipop n L) e = 1 := StrongKDesign.sum_reW (by omega)
  rw [← ApproxDesign.scheduleLaw_iidSchedule _ hw0 hw1 T] at h
  have hrel : SecRelUpper (randLaw q (iidSchedule (reW (lollipop n L)) hw0 hw1 T)) 1 1 (1 + ε) :=
    ((isStrongRelativeDesign_scheduleLaw_iff (by omega) _ 2 ε).1 h 1 1 (by omega)).2
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n), A = wall n (m + 1) := ⟨_, rfl⟩
  have hcard : A.card = m + 1 := by
    rw [hA, wall, Fin.card_filter_val_lt, min_eq_right (by omega)]
  obtain ⟨x, hx⟩ : ∃ x : Fin n, x ∈ A := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [hA]
    exact mem_wall.2 (Nat.succ_pos m)
  have h1 := mean_schedAct_lowWeight_le hq hrel x A
  rw [mean_iid_schedAct (q : ℝ) hw0 hw1 T (lowWeight (q : ℝ) {x}) A, hcard] at h1
  -- the set `A` itself is one term of the sum
  have h2 : (avgCharMat (q : ℝ) (reW (lollipop n L)) ^ T) A A * lowWeight (q : ℝ) {x} A ≤
      ∑ U, (avgCharMat (q : ℝ) (reW (lollipop n L)) ^ T) U A * lowWeight (q : ℝ) {x} U :=
    Finset.single_le_sum
      (f := fun U => (avgCharMat (q : ℝ) (reW (lollipop n L)) ^ T) U A * lowWeight (q : ℝ) {x} U)
      (fun U _ => mul_nonneg (pow_entry_nonneg (avgCharMat_nonneg hq' hw0) T U A)
        (StrongDesign.GridSharp.lowWeight_nonneg hq0.le {x} U)) (Finset.mem_univ A)
  rw [StrongDesign.GridSharp.lowWeight_of (Finset.singleton_subset_iff.2 hx), hcard] at h2
  have h3 := le_of_mul_le_mul_right (h2.trans h1) (inv_pos.2 (pow_pos hq0 (m + 1)))
  have h4 := pow_le_wall_diag hq' hL hm hE T (j := m) le_rfl (by omega)
  rw [← hA] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- `(Q - 1)/(Z - 1) ≤ 2 Q/Z` for `Z ≥ 2`. -/
theorem haar_ratio_le {Q Z : ℝ} (hQ : 0 ≤ Q) (hZ : 2 ≤ Z) : (Q - 1) / (Z - 1) ≤ 2 * Q / Z := by
  rw [div_le_div_iff₀ (by linarith only [hZ]) (by linarith only [hZ])]
  have h1 := mul_nonneg hQ (sub_nonneg.2 hZ)
  linarith only [h1, hZ]

/-- **The number of gates.** For `T ≤ (1 - δ) n³ log q / weakGap q` the finite bound fails. -/
theorem lollipop_strongRel_arith (q : ℕ) (ε δ : ℝ) (hq : 2 ≤ q) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (m n₀ : ℕ) (a : ℝ), 1 ≤ m ∧ 0 < a ∧ ∀ n L : ℕ, n₀ ≤ n → 2 * m + 1 ≤ L → (L : ℝ) ≤ a * n →
      L < n ∧ 2 ≤ reE (lollipop n L) ∧ ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * ((n : ℝ) ^ 3 * Real.log q / weakGap q) →
        4 * m * ((1 + ε) * (((q : ℝ) ^ (2 * (m + 1)) - 1) / ((q : ℝ) ^ (2 * n) - 1))) <
          (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T := by
  have hg := weakGap_pos hq
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  have hl : 0 < Real.log q := Real.log_pos hq'
  obtain ⟨a, m, ha0, ha1, haδ, hm1, hκ0, hκ2, hκ1⟩ := exists_lollipop_params q δ hq hδ
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 8 * m * (1 + ε) * (q : ℝ) ^ (2 * (m + 1)) := ⟨_, rfl⟩
  have hη : 0 < 16 * a * Real.log q := mul_pos (mul_pos (by norm_num) ha0) hl
  obtain ⟨x₀, hx₀⟩ := TorusWeak.poly_le_exp hη (B + 1) 0
  obtain ⟨n₁, h₁⟩ := exists_nat_ge x₀
  obtain ⟨n₂, h₂⟩ := exists_nat_ge (2 / a)
  refine ⟨m, max (max n₁ n₂) 4, a, hm1, ha0, fun n L hn _ hLa => ?_⟩
  obtain ⟨hn₁, hn₂⟩ : n₁ ≤ n ∧ n₂ ≤ n := max_le_iff.1 ((le_max_left _ _).trans hn)
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith only [hn4']
  have han : 2 ≤ a * n := by
    have h4 : 2 / a ≤ (n : ℝ) := h₂.trans (Nat.cast_le.2 hn₂)
    rw [div_le_iff₀ ha0] at h4
    linarith only [h4]
  have hL : L < n := by
    have h4 : a * (n : ℝ) ≤ 1 / 16 * n := mul_le_mul_of_nonneg_right ha1 hn0.le
    have h5 : (L : ℝ) < n := by linarith only [hLa, h4, hn0]
    exact_mod_cast h5
  have hexp : B + 1 ≤ Real.exp (16 * a * Real.log q * n) := by
    have h4 := hx₀ (n : ℝ) (h₁.trans (Nat.cast_le.2 hn₁))
    rwa [pow_zero, mul_one] at h4
  have hE2 := two_le_reE_lollipop ha0 ha1 hn4' han hL.le hLa
  refine ⟨hL, by exact_mod_cast hE2, fun T hT => ?_⟩
  -- the number of gates
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * n * Real.log q := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg (by linarith only [hn0]) hl.le
  have hT2 : (T : ℝ) * (2 * weakGap q) ≤ (1 - 16 * a) * ((n : ℝ) ^ 2 * x) := by
    have h4 := mul_le_mul_of_nonneg_right hT (mul_pos two_pos hg).le
    have h5 : (n : ℝ) ^ 3 * Real.log q / weakGap q * (2 * weakGap q) = (n : ℝ) ^ 2 * x := by
      rw [hx, div_mul_eq_mul_div, div_eq_iff hg.ne']
      ring
    rw [mul_assoc (1 - δ), h5] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (by linarith only [haδ]) (mul_nonneg (sq_nonneg _) hx0))
  obtain ⟨-, g2⟩ := gates_arith ha0 ha1 hκ1 hx0 (by linarith only [hn4']) han hLa
    (SlowestGraph.le_two_mul_reE_lollipop hL.le) (Nat.cast_nonneg T) hT2
  refine lt_of_lt_of_le ?_ (exp_neg_le_pow hκ0 hκ2 hE2 g2)
  -- the dimension
  have hZ : Real.exp x = (q : ℝ) ^ (2 * n) := by
    have h4 : Real.exp (((2 * n : ℕ) : ℝ) * Real.log q) = Real.exp (Real.log q) ^ (2 * n) := Real.exp_nat_mul _ _
    rw [Real.exp_log hq0, Nat.cast_mul, Nat.cast_ofNat, ← hx] at h4
    exact h4
  have hZ2 : 2 ≤ Real.exp x := by
    rw [hZ]
    exact hq2.trans (le_self_pow₀ hq'.le (by omega))
  have hZ0 : 0 < Real.exp x := Real.exp_pos x
  rw [← hZ]
  have hQ0 : (0 : ℝ) ≤ (q : ℝ) ^ (2 * (m + 1)) := pow_nonneg hq0.le _
  have hc : (0 : ℝ) ≤ 1 + ε := by linarith only [hε]
  calc 4 * m * ((1 + ε) * (((q : ℝ) ^ (2 * (m + 1)) - 1) / (Real.exp x - 1)))
      ≤ 4 * m * ((1 + ε) * (2 * (q : ℝ) ^ (2 * (m + 1)) / Real.exp x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (haar_ratio_le hQ0 hZ2) hc) (by positivity)
    _ = B / Real.exp x := by
        rw [hB]
        ring
    _ < Real.exp (16 * a * Real.log q * n) / Real.exp x := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_lt_mul_of_pos_right (by linarith only [hexp]) (inv_pos.2 hZ0)
    _ = Real.exp (-((1 - 8 * a) * x)) := by
        rw [← Real.exp_sub]
        congr 1
        rw [hx]
        ring

/-- **The lower bound on a lollipop** (`LollipopStrongRelLower`). -/
theorem lollipopStrongRelLower : LollipopStrongRelLower := by
  intro q ε δ hq hε hδ
  obtain ⟨m, n₀, a, hm, ha, h⟩ := lollipop_strongRel_arith q ε δ hq hε hδ
  refine ⟨n₀, 2 * m + 1, a, ha, fun n L hn hL hLa => ?_⟩
  obtain ⟨hLn, hE, hT⟩ := h n L hn hL hLa
  refine ⟨SlowestGraph.lollipop_connected (by omega), fun T hT' k hk hD => ?_⟩
  exact absurd (lollipop_strongRel_finite hq hLn hm hL hE (hD.of_le hk)) (not_le.2 (hT T hT'))

end StrongKDesign.SlowestGraphConstants

end
