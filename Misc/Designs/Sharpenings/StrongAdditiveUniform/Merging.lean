import Designs.Strong.Relative.RandomGateGap
import Designs.Weak.Relative.HigherMoments.BoundaryExamples
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit

/-!
# Merging, the rounds, the one-site twirls and the gap of the two circuits

## Main results

* `merges_matchCircuit`, `merges_pairCircuit`: one layer on a random matching merges at the rate `1 / 2000`, one gate on a
  random pair at the rate `1 / (200 n)`;
* `Circuit.Merges.decay`: merging makes the potential of a partition decay, with an additive constant;
* `Circuit.Merges.round`: if the partitions with a very large block are bounded, the exponent decreases by `η n / 800 - 1`;
* `Circuit.partCE_singlesP_run`: the independent one-site twirls commute with every circuit;
* `hasGap_matchCircuit`, `hasGap_pairCircuit`: the gaps `81 / 100` and `1 - c / n` with `c` independent of `n` and `k`.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

variable {n q : ℕ}

/-! ## Merging -/

/-- **One layer on a random perfect matching** merges at the rate `1 / 2000`. -/
theorem merges_matchCircuit (hq : 2 ≤ q) (hn : 1 ≤ n) (t : ℕ) : (matchCircuit n).Merges q t (1 / 2000) := by
  intro α _ _ Z a b D N ha ha' hD hN h P hP
  have h0 : ∀ Q, ValidP Q → hsN (partCE t α Q (matchOut t 0 α n 0 Z)) ≤ (D + Real.exp (b + a * crossPot Q)) * N := by
    intro Q hQ
    rw [matchOut_zero]
    exact h Q hQ
  have h1 := hsN_partCE_matchOut_succ_le_add t α hq hn Z 0 ha ha' hD hN h0 hP
  rw [show a * (1 / 2000) * sepRho P = a / 2000 * sepRho P by ring]
  exact h1

/-- A sum over the ordered pairs of distinct sites of a function that vanishes on the diagonal. -/
theorem sum_edge_eq_sum_sum (f : Fin n → Fin n → ℝ) (hf : ∀ x, f x x = 0) :
    ∑ e : Edge n, f e.1.1 e.1.2 = ∑ x, ∑ y, f x y := by
  rw [← Fintype.sum_prod_type' f,
    ← Finset.sum_subtype (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) (fun p => by simp) (fun p => f p.1 p.2)]
  refine Finset.sum_filter_of_ne fun p _ h h' => h ?_
  rw [h', hf]

/-- The probability that a random pair is separated is at least `sepRho P / n`. -/
theorem sepRho_div_le_sum_unifW (hn : 2 ≤ n) {P : List (Finset (Fin n))} (hP : ValidP P) :
    sepRho P / n ≤ ∑ e : Edge n, unifW n e * sepInd P e.1.1 e.1.2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hnR]
  have h : ∑ e : Edge n, unifW n e * sepInd P e.1.1 e.1.2 = sepRho P / ((n : ℝ) - 1) := by
    unfold unifW sepRho sepSum
    rw [← Finset.mul_sum, sum_edge_eq_sum_sum (sepInd P) (sepInd_self hP)]
    field_simp
  rw [h]
  exact div_le_div_of_nonneg_left (sepRho_nonneg P) hn1 (by linarith only)

/-- One fixed gate, with an additive constant: the bound improves if the gate joins two different blocks. -/
theorem procK_single_le (hq : 2 ≤ q) (hn : 1 ≤ n) (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Z : SecOp n q t 0 α) {a b D N : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hN : 0 < N)
    (h : ∀ P, ValidP P → hsN (partCE t α P Z) ≤ (D + Real.exp (b + a * crossPot P)) * N) (e : Edge n)
    {P : List (Finset (Fin n))} (hP : ValidP P) :
    procK t α Z [e] P ≤ (D + Real.exp (b + a * crossPot P - a / 100 * sepInd P e.1.1 e.1.2)) * N := by
  have hK := (mergeRec_procK t α hq Z).affine (inv_nonneg.2 hN.le) (-D)
  have hc : Function.Injective (Fin.elim0 : Fin 0 → Fin n) := Function.injective_of_subsingleton _
  have ih : ∀ Q, ValidP Q → ∑ _ρ : Unit, (N⁻¹ * procK t α Z [] Q + -D) ≤
      1 * Real.exp (b + a * crossPot Q - a / (2000 * (n : ℝ) ^ 2) * (0 : ℕ) * sepSum Q (Fin.elim0 : Fin 0 → Fin n)) := by
    intro Q hQ
    have h1 := h Q hQ
    have h2 : procK t α Z [] Q = hsN (partCE t α Q Z) := by
      unfold procK
      rw [chanList_nil]
    have h3 : N⁻¹ * procK t α Z [] Q ≤ D + Real.exp (b + a * crossPot Q) := by
      rw [inv_mul_le_iff₀ hN, mul_comm N, h2]
      exact h1
    rw [Fintype.sum_unique, Nat.cast_zero, mul_zero, zero_mul, sub_zero, one_mul]
    linarith only [h3]
  have h1 := sum_gate_le hK hn ha ha' rfl (fun _ : Unit => []) hc zero_le_one ih e hP
  rw [Fintype.sum_unique, Nat.cast_zero, mul_zero, zero_mul, sub_zero, one_mul, List.nil_append] at h1
  have h2 : N⁻¹ * procK t α Z [e] P ≤ D + Real.exp (b + a * crossPot P - a / 100 * sepInd P e.1.1 e.1.2) := by
    linarith only [h1]
  rw [inv_mul_le_iff₀ hN, mul_comm N] at h2
  exact h2

/-- **One gate on a random pair of sites** merges at the rate `1 / (200 n)`. -/
theorem merges_pairCircuit (hq : 2 ≤ q) (hn : 2 ≤ n) (t : ℕ) : (pairCircuit hn).Merges q t (1 / (200 * n)) := by
  intro α _ _ Z a b D N ha ha' hD hN h P hP
  have hw0 := ApproxDesign.unifW_nonneg hn
  have hw1 := sum_unifW hn
  have hone : (pairCircuit hn).one.ch q t 0 α Z = annChanW t 0 α (unifW n) 1 Z := by
    show (pairSL hn 1).ch q t 0 α Z = _
    rw [ch_pairSL]
  rw [hone]
  have h1 := annK_succ_le t α hw0 hw1 Z 0 P
  rw [annChanW_zero] at h1
  refine h1.trans ?_
  obtain ⟨X, hX⟩ : ∃ X, X = b + a * crossPot P := ⟨_, rfl⟩
  have hterm : ∀ e : Edge n, unifW n e * procK t α Z [e] P ≤
      unifW n e * ((D + Real.exp X) * N) - (unifW n e * sepInd P e.1.1 e.1.2) * (a / 200 * Real.exp X * N) := by
    intro e
    have h2 := procK_single_le hq (by omega) t α Z ha ha' hN h e hP
    rw [← hX] at h2
    obtain ⟨y, hy⟩ : ∃ y, y = sepInd P e.1.1 e.1.2 := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := hy ▸ sepInd_nonneg _ _ _
    have hy1 : y ≤ 1 := hy ▸ sepInd_le_one _ _ _
    rw [← hy] at h2 ⊢
    have h3 : Real.exp (X - a / 100 * y) ≤ Real.exp X * (1 - a / 200 * y) := by
      rw [sub_eq_add_neg, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos X).le
      have h4 : a / 100 * y ≤ 1 := by
        have := mul_le_mul (by linarith only [ha'] : a / 100 ≤ 1) hy1 hy0 zero_le_one
        linarith only [this]
      refine (Rqc.exp_neg_le_one_sub_half (mul_nonneg (by positivity) hy0) h4).trans_eq (by ring)
    have h5 := mul_le_mul_of_nonneg_right h3 hN.le
    refine (mul_le_mul_of_nonneg_left h2 (hw0 e)).trans ?_
    have h6 : (D + Real.exp (X - a / 100 * y)) * N ≤ (D + Real.exp X) * N - y * (a / 200 * Real.exp X * N) := by
      linarith only [h5]
    refine (mul_le_mul_of_nonneg_left h6 (hw0 e)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1, one_mul, ← hX]
  have h7 := sepRho_div_le_sum_unifW hn hP
  have h8 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ a / 200 * Real.exp X * N by
    have := Real.exp_pos X
    positivity)
  have e : X - a * (1 / (200 * n)) * sepRho P = X + -(a / 200 * (sepRho P / n)) := by ring
  have h9 : Real.exp X * (1 - a / 200 * (sepRho P / n)) ≤ Real.exp (X - a * (1 / (200 * n)) * sepRho P) := by
    rw [e, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos X).le
    linarith only [Real.add_one_le_exp (-(a / 200 * (sepRho P / n)))]
  have h10 := mul_le_mul_of_nonneg_right h9 hN.le
  linarith only [h8, h10]

/-! ## The decay of the potential and one round -/

/-- **The decay of the potential**, with an additive constant. -/
theorem Circuit.Merges.decay {𝒞 : Circuit n} {t : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 𝒞.Merges q t μ)
    (hn : 1 ≤ n) (α : Type) [Fintype α] [DecidableEq α] (Z : SecOp n q t 0 α) {b D N : ℝ} (hD : 0 ≤ D) (hN : 0 < N)
    (h : ∀ P, ValidP P → hsN (partCE t α P Z) ≤ (D + Real.exp (b + crossPot P)) * N) (i : ℕ) :
    ∀ P, ValidP P → hsN (partCE t α P (𝒞.run q t 0 α i Z)) ≤
      (D + Real.exp (b + 1 + (1 - μ / 2) ^ i * crossPot P)) * N := by
  have hr0 : 0 ≤ 1 - μ / 2 := by linarith only [hμ1]
  have hr1 : 1 - μ / 2 ≤ 1 := by linarith only [hμ0]
  have key : ∀ i : ℕ, ∀ P, ValidP P → hsN (partCE t α P (𝒞.run q t 0 α i Z)) ≤
      (D + Real.exp (b + (1 - (1 - μ / 2) ^ i) + (1 - μ / 2) ^ i * crossPot P)) * N := by
    intro i
    induction i with
    | zero =>
      intro P hP
      rw [Circuit.run_zero]
      simp only [pow_zero, sub_self, add_zero, one_mul]
      exact h P hP
    | succ i ih =>
      intro P hP
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 - μ / 2) ^ i := ⟨_, rfl⟩
      have hx0 : 0 ≤ x := hx ▸ pow_nonneg hr0 i
      have hx1 : x ≤ 1 := hx ▸ pow_le_one₀ hr0 hr1
      rw [← hx] at ih
      have h1 := hM α (𝒞.run q t 0 α i Z) x (b + (1 - x)) D N hx0 hx1 hD hN ih P hP
      rw [Circuit.run_succ]
      refine h1.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.2 ?_)) hN.le)
      have h2 := mul_le_mul_of_nonneg_left (crossPot_le hP hn) (mul_nonneg hx0 hμ0)
      rw [pow_succ, ← hx]
      linarith only [h2]
  intro P hP
  refine (key i P hP).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.2 ?_)) hN.le)
  have hx0 : 0 ≤ (1 - μ / 2) ^ i := pow_nonneg hr0 i
  linarith only [hx0]

/-- **One round.** If the partitions with a very large block are bounded by `D N`, then `i` steps with
`(1 - μ / 2) ^ i ≤ η / 2400` decrease the exponent `h` by `η n / 800 - 1`. -/
theorem Circuit.Merges.round {𝒞 : Circuit n} {t : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 𝒞.Merges q t μ)
    (hn : 1 ≤ n) (α : Type) [Fintype α] [DecidableEq α] (Z : SecOp n q t 0 α) {D N η h : ℝ} (hD : 0 ≤ D) (hN : 0 < N)
    (_hη : 0 < η) {i : ℕ} (hi : (1 - μ / 2) ^ i ≤ η / 2400)
    (hgiant : ∀ Qs : List (Finset (Fin n)), ValidP Qs → ∀ A ∈ Qs, ((Aᶜ).card : ℝ) ≤ η * n →
      hsN (partCE t α Qs Z) ≤ D * N)
    (hZ : hsN Z ≤ (D + Real.exp h) * N) :
    hsN (partCE t α (singlesP n) (𝒞.run q t 0 α i Z)) ≤ (D + Real.exp (h - η / 800 * n + 1)) * N := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hstart : ∀ Qs : List (Finset (Fin n)), ValidP Qs →
      hsN (partCE t α Qs Z) ≤ (D + Real.exp (h - η * n / 400 + crossPot Qs)) * N := by
    intro Qs hQs
    by_cases hA : ∃ A ∈ Qs, ((Aᶜ).card : ℝ) ≤ η * n
    · obtain ⟨A, hA, hAc⟩ := hA
      refine (hgiant Qs hQs A hA hAc).trans (mul_le_mul_of_nonneg_right ?_ hN.le)
      have h1 := Real.exp_pos (h - η * n / 400 + crossPot Qs)
      linarith only [h1]
    · have h1 := crossPot_ge_of_no_giant (η := η) hQs fun A hA' => not_le.1 fun h' => hA ⟨A, hA', h'⟩
      refine (hsN_map_le (isCondExp_partCE t α hQs.1) Z).trans (hZ.trans (mul_le_mul_of_nonneg_right ?_ hN.le))
      have h2 := Real.exp_le_exp.2 (show h ≤ h - η * n / 400 + crossPot Qs by linarith only [h1])
      linarith only [h2]
  have h1 := Circuit.Merges.decay hμ0 hμ1 hM hn α Z hD hN hstart i (singlesP n) (validP_singlesP n)
  refine h1.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.2 ?_)) hN.le)
  have hx0 : 0 ≤ (1 - μ / 2) ^ i := pow_nonneg (by linarith only [hμ1]) _
  have hcp : crossPot (singlesP n) ≤ 3 * n := by
    linarith only [crossPot_le (validP_singlesP n) hn, sepRho_le (singlesP n), hn1R]
  have h3 := mul_le_mul_of_nonneg_left hcp hx0
  have h4 := mul_le_mul_of_nonneg_right hi (mul_nonneg (by norm_num) hnR : (0 : ℝ) ≤ 3 * n)
  linarith only [h3, h4]

/-! ## The one-site twirls -/

/-- The independent one-site twirls commute with the twirl of one gate. -/
theorem partCE_singlesP_gateCE (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (e : Edge n) (Y : SecOp n q t 0 α) :
    partCE t α (singlesP n) (gateCE t 0 α e Y) = gateCE t 0 α e (partCE t α (singlesP n) Y) := by
  obtain ⟨x, hx⟩ : ∃ x, x = e.1.1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = e.1.2 := ⟨_, rfl⟩
  have hxy : x ≠ y := by
    rw [hx, hy]
    exact e.2
  obtain ⟨R, hR⟩ : ∃ R, R = (((List.finRange n).erase x).erase y).map fun z => ({z} : Finset (Fin n)) := ⟨_, rfl⟩
  have hperm : (singlesP n).Perm ({x} :: {y} :: R) := by
    have h1 := List.perm_cons_erase (List.mem_finRange x)
    have h2 := List.perm_cons_erase ((List.mem_erase_of_ne hxy.symm).2 (List.mem_finRange y))
    rw [hR]
    exact (h1.trans (h2.cons x)).map fun z => ({z} : Finset (Fin n))
  have hdis : ∀ T ∈ R, Disjoint ({x, y} : Finset (Fin n)) T := by
    intro T hT
    rw [hR] at hT
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hT
    have hnd := List.nodup_finRange n
    have hzy := (List.Nodup.mem_erase_iff (hnd.erase x)).1 hz
    have hzx := (List.Nodup.mem_erase_iff hnd).1 hzy.2
    rw [disjoint_singleton_right, mem_insert, mem_singleton, not_or]
    exact ⟨hzx.1, hzy.1⟩
  have hpair : ({e.1.1, e.1.2} : Finset (Fin n)) = {x, y} := by rw [hx, hy]
  have hsub : ∀ z ∈ ({x, y} : Finset (Fin n)), ({z} : Finset (Fin n)) ⊆ {x, y} :=
    fun z hz => singleton_subset_iff.2 hz
  have hsplit : ∀ X : SecOp n q t 0 α, partCE t α (singlesP n) X =
      partCE t α R (regionCE t 0 α {y} (regionCE t 0 α {x} X)) := by
    intro X
    rw [partCE_perm t α (validP_singlesP n).1 hperm]
    rfl
  rw [gateCE_eq_regionCE_pair, hpair, hsplit, hsplit,
    siteTw_regionCE_subset_fix α t 0 (hsub x (by simp)),
    siteTw_regionCE_subset_fix α t 0 (hsub y (by simp)),
    siteTw_regionCE_partCE_comm t α hdis,
    ← siteTw_regionCE_partCE_comm t α hdis (regionCE t 0 α {y} (regionCE t 0 α {x} Y)),
    regionCE_regionCE_of_subset' α t 0 (hsub y (by simp)),
    regionCE_regionCE_of_subset' α t 0 (hsub x (by simp))]
  exact (siteTw_regionCE_partCE_comm t α hdis Y).symm

/-- The independent one-site twirls commute with every list of gates. -/
theorem partCE_singlesP_chanList_comm (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (l : List (Edge n))
    (Z : SecOp n q t 0 α) :
    partCE t α (singlesP n) (chanList t 0 α l Z) = chanList t 0 α l (partCE t α (singlesP n) Z) := by
  induction l generalizing Z with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, partCE_singlesP_gateCE]

/-- **The independent one-site twirls commute with every circuit.** -/
theorem Circuit.partCE_singlesP_run (𝒞 : Circuit n) (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (T : ℕ)
    (Z : SecOp n q t 0 α) :
    partCE t α (singlesP n) (𝒞.run q t 0 α T Z) = 𝒞.run q t 0 α T (partCE t α (singlesP n) Z) := by
  unfold Circuit.run
  rw [SiteLaw.ch_apply, SiteLaw.ch_apply, map_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← ofReal_smul_matrix, map_smul, partCE_singlesP_chanList_comm, ofReal_smul_matrix]

/-! ## The gap -/

/-- **The gap of random matchings**: the squared distance to the Haar average decreases by `81 / 100` in every layer. -/
theorem hasGap_matchCircuit {k : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (_he : Even n) :
    (matchCircuit n).HasGap q k (81 / 100) := by
  intro p p' _ α _ _ X T
  rw [run_matchCircuit]
  refine (hsN_matchOut_sub_haarCE_le p p' α hq hn T X).trans_eq ?_
  rw [← pow_mul, mul_comm T 2, pow_mul]
  norm_num

/-- **The gap of random pairs**: the squared distance to the Haar average decreases by `1 - c / n` in every gate, with
`c = (q - 1)² / (2 (q² + 1))`, which depends on neither `n` nor `k`. -/
theorem hasGap_pairCircuit (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (k : ℕ), (pairCircuit hn).HasGap q k (1 - c / n) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    have : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq2]
    positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    nlinarith only [hq2]
  refine ⟨c, hc0, hc1, fun n hn k p p' _ α _ _ X T => ?_⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hcn : (0 : ℝ) ≤ 1 / n := (one_div_pos.2 hn0).le
  have hcut : IsCutBoundE (unifW n) (1 / n) := by
    refine isCutBoundE_of_cutW (ApproxDesign.unifW_nonneg hn) (sum_unifW hn) hcn fun A hA hA' => ?_
    refine le_trans ?_ (min_card_le_unifW hn A)
    refine le_mul_of_one_le_right hcn ?_
    exact_mod_cast one_le_min_card hA hA'
  rw [run_pairCircuit]
  refine (hsN_annChanW_sub_haarCE_le_of_cut hq hn hcut T X).trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg X))
  rw [← hc, show 1 / (n : ℝ) * c = c / n by ring]
  have h1 : c / n ≤ 1 := by
    rw [div_le_one hn0]
    linarith only [hc1, hnR]
  have h2 : 0 ≤ 1 - c / n := by linarith only [h1]
  have h3 : 1 - c / n ≤ 1 := by
    have : 0 ≤ c / n := div_nonneg hc0.le hn0.le
    linarith only [this]
  rw [← pow_mul, mul_comm T 2, pow_mul]
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ T
  rw [sq]
  exact mul_le_of_le_one_left h2 h3

end StrongKDesign.UnifAdd

end
