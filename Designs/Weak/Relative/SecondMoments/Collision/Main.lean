import Designs.Weak.Relative.SecondMoments.Collision.BlockProducts
import Designs.Weak.Relative.SecondMoments.Collision.MainSteps
import Designs.Weak.Relative.SecondMoments.Collision.SiteOrder
import Designs.Weak.Relative.SecondMoments.Collision.SmallBlocks.Loose
import Designs.Weak.Relative.SecondMoments.Collision.Statement
import Designs.Weak.Relative.SecondMoments.Collision.UnitAverage
import Designs.Weak.Relative.SecondMoments.Collision.Walks

/-!
# Collision probability and relative error: proof for the label chain

`collisionRelative` proves `CollisionRelative`: small blocks are rare after a constant number of words, the expansion
along a path of units is summed over all colourings, a constant number of further words removes the cost of the cuts,
and every additional word gives a factor `2q/(q² + 1)`.

* `abs_relDev_le`: the relative deviation of the kernel is at most the deviation of the density of the point mass.
* `relDev_reverse`: exchanging the labels reverses the schedule.
* `sum_setAct_mul`: the words act on the coefficients, the remaining circuit on the basis functions.
* `exists_words`: for the coefficients of the mixture, a constant number of words brings the cost of the cuts below a
  constant (`iterate_le`).
* `relDev_repeated_append`: the bound for the words before the circuit. The other order follows by reversal.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision.MainSteps

variable {n : ℕ} {q : ℝ}

/-! ## The relative deviation -/

private theorem ratio_eq {s p M : ℝ} (hp : p ≠ 0) (hM : M ≠ 0) : s / (p / M) - 1 = (s / p - p / M / p) * M := by
  have h1 : s / (p / M) = s / p * M := by rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  have h2 : p / M / p * M = 1 := by
    rw [div_div, mul_comm M p, ← div_div, div_self hp, one_div, inv_mul_cancel₀ hM]
  rw [sub_mul, h1, h2]

theorem sectorMass_pos (hq : 1 < q) (b : Config n) : 0 < sectorMass n q (parity b) := by
  unfold sectorMass
  exact Finset.sum_pos (fun y _ => piWeight_pos hq y) ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, rfl⟩⟩

theorem sectorMass_le_one (hq : 1 < q) (s : ℝ) : sectorMass n q s ≤ 1 := by
  have hq0 : q ≠ 0 := by linarith only [hq]
  have h1 : ∑ y : Config n, piWeight q y = 1 := SLab.sum_piWeight q hq0
  unfold sectorMass
  refine le_trans ?_ (le_of_eq h1)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => (piWeight_pos hq y).le

/-- The Haar density at a label of equal parity. -/
theorem haarDensity_of_parity {a b : Config n} (hab : parity a = parity b) :
    haarDensity q a b = sectorWeight q b / piWeight q b := by
  have h : sectorKernel q a b = sectorWeight q b := ite_eq_left hab
  unfold haarDensity
  rw [h]

/-- The relative deviation is at most the deviation of the density of the point mass at `a` from the Haar density. -/
theorem abs_relDev_le (hq : 1 < q) (S : List (Gate n)) {a b : Config n} (hab : parity a = parity b) :
    |relDev q S a b| ≤ |act q S (pointDensity q a) b - haarDensity q a b| := by
  have hp : piWeight q b ≠ 0 := (piWeight_pos hq b).ne'
  have hM : 0 < sectorMass n q (parity b) := sectorMass_pos hq b
  have h1 : relDev q S a b =
      (act q S (pointDensity q a) b - haarDensity q a b) * sectorMass n q (parity b) := by
    rw [act_pointDensity hq, haarDensity_of_parity hab]
    unfold relDev
    rw [sectorWeight_eq]
    exact ratio_eq hp hM.ne'
  rw [h1, abs_mul, abs_of_pos hM]
  exact mul_le_of_le_one_right (abs_nonneg _) (sectorMass_le_one hq _)

/-- Exchanging the labels reverses the schedule. -/
theorem relDev_reverse (hq : 1 < q) (S : List (Gate n)) {a b : Config n} (hab : parity a = parity b) :
    relDev q S a b = relDev q S.reverse b a := by
  have hbal : piWeight q a * schedKernel q S a b = piWeight q b * schedKernel q S.reverse b a :=
    StrongDesign.sched_balance S a b
  have hsa : sectorWeight q a = piWeight q a / sectorMass n q (parity b) := by rw [sectorWeight_eq, hab]
  have hsb : sectorWeight q b = piWeight q b / sectorMass n q (parity b) := sectorWeight_eq q b
  have ha0 : sectorWeight q a ≠ 0 := (sectorWeight_pos hq a).ne'
  have hb0 : sectorWeight q b ≠ 0 := (sectorWeight_pos hq b).ne'
  have h : schedKernel q S a b / sectorWeight q b = schedKernel q S.reverse b a / sectorWeight q a := by
    rw [div_eq_div_iff hb0 ha0, hsa, hsb]
    linear_combination (sectorMass n q (parity b))⁻¹ * hbal
  unfold relDev
  rw [h]

/-! ## Repeated words -/

theorem repeated_succ (W : List (Gate n)) (m : ℕ) : repeated W (m + 1) = W ++ repeated W m := rfl

theorem repeated_add (W : List (Gate n)) (l m : ℕ) : repeated W (l + m) = repeated W l ++ repeated W m := by
  induction l with
  | zero =>
    have h : repeated W 0 = [] := rfl
    rw [Nat.zero_add, h, List.nil_append]
  | succ l ih =>
    have h : l + 1 + m = l + m + 1 := by omega
    rw [h, repeated_succ W (l + m), repeated_succ W l, ih, List.append_assoc]

theorem reverse_repeated (W : List (Gate n)) (m : ℕ) : (repeated W m).reverse = repeated W.reverse m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : repeated W.reverse 1 = W.reverse := by
      have h : repeated W.reverse 1 = W.reverse ++ [] := rfl
      rw [h, List.append_nil]
    rw [repeated_succ W m, List.reverse_append, ih, repeated_add W.reverse m 1, h1]

theorem connectedWord_reverse {W : List (Gate n)} (hW : ConnectedWord W) : ConnectedWord W.reverse := by
  have h : gateGraph W.reverse = gateGraph W := by
    have hs : {z : Sym2 (Fin n) | ∃ e ∈ W.reverse, z = s(e.fst, e.snd)} =
        {z : Sym2 (Fin n) | ∃ e ∈ W, z = s(e.fst, e.snd)} := by
      ext z
      constructor
      · rintro ⟨e, he, hz⟩
        exact ⟨e, List.mem_reverse.1 he, hz⟩
      · rintro ⟨e, he, hz⟩
        exact ⟨e, List.mem_reverse.2 he, hz⟩
    unfold gateGraph
    rw [hs]
  unfold ConnectedWord
  rw [h]
  exact hW

/-! ## A word acting on coefficients -/

theorem setStep_add (e : Gate n) (f g : Finset (Fin n) → ℝ) : setStep q e (f + g) = setStep q e f + setStep q e g := by
  funext A
  change setStep q e (f + g) A = setStep q e f A + setStep q e g A
  have h1 : ∀ B, (f + g) B = f B + g B := fun B => rfl
  unfold setStep
  by_cases h : e.fst ∈ A ↔ e.snd ∈ A
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, h1 A]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, h1, h1]
    ring

theorem setStep_smul (e : Gate n) (c : ℝ) (f : Finset (Fin n) → ℝ) : setStep q e (c • f) = c • setStep q e f := by
  funext A
  change setStep q e (c • f) A = c * setStep q e f A
  have h1 : ∀ B, (c • f) B = c * f B := fun B => rfl
  unfold setStep
  by_cases h : e.fst ∈ A ↔ e.snd ∈ A
  · rw [ite_eq_left h, ite_eq_left h, h1 A]
  · rw [ite_eq_right h, ite_eq_right h, h1, h1]
    ring

theorem setAct_add (W : List (Gate n)) :
    ∀ f g : Finset (Fin n) → ℝ, setAct q W (f + g) = setAct q W f + setAct q W g := by
  induction W with
  | nil => exact fun _ _ => rfl
  | cons e W ih =>
    intro f g
    change setAct q W (setStep q e (f + g)) = setAct q W (setStep q e f) + setAct q W (setStep q e g)
    rw [setStep_add, ih]

theorem setAct_smul (W : List (Gate n)) :
    ∀ (c : ℝ) (f : Finset (Fin n) → ℝ), setAct q W (c • f) = c • setAct q W f := by
  induction W with
  | nil => exact fun _ _ => rfl
  | cons e W ih =>
    intro c f
    change setAct q W (setStep q e (c • f)) = c • setAct q W (setStep q e f)
    rw [setStep_smul, ih]

/-- The empty set and the set of all sites do not move. -/
theorem setAct_fixed (W : List (Gate n)) {A : Finset (Fin n)} (hA : ∀ i j : Fin n, i ∈ A ↔ j ∈ A) :
    ∀ c : Finset (Fin n) → ℝ, setAct q W c A = c A := by
  induction W with
  | nil => exact fun _ => rfl
  | cons e W ih =>
    intro c
    have h1 : setAct q (e :: W) c A = setAct q W (setStep q e c) A := rfl
    have h2 : setStep q e c A = c A := ite_eq_left (hA e.fst e.snd)
    rw [h1, ih (setStep q e c), h2]

theorem setAct_empty (W : List (Gate n)) (c : Finset (Fin n) → ℝ) : setAct q W c ∅ = c ∅ :=
  setAct_fixed W (fun i j => iff_of_false (Finset.notMem_empty i) (Finset.notMem_empty j)) c

theorem setAct_univ (W : List (Gate n)) (c : Finset (Fin n) → ℝ) : setAct q W c univ = c univ :=
  setAct_fixed W (fun i j => iff_of_true (Finset.mem_univ i) (Finset.mem_univ j)) c

theorem setAct_repeated (W : List (Gate n)) (k : ℕ) :
    ∀ c : Finset (Fin n) → ℝ, setAct q (repeated W k) c = (setAct q W)^[k] c := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro c
    have h : (setAct q W)^[k + 1] c = (setAct q W)^[k] (setAct q W c) := rfl
    rw [repeated_succ, setAct_append, ih, h]

/-- Every connected word gives a factor `2u`. -/
theorem setAct_repeated_le (hq : 1 < q) {W : List (Gate n)} (hW : ConnectedWord W) (m : ℕ) :
    ∀ (c : Finset (Fin n) → ℝ) (M : ℝ), 0 ≤ M → (∀ A, c A ≤ if Transient A then M else 0) →
      ∀ A, setAct q (repeated W m) c A ≤ if Transient A then (2 * moveRate q) ^ m * M else 0 := by
  have hu : 0 ≤ 2 * moveRate q := by
    unfold moveRate
    have hq0 : 0 ≤ q := by linarith only [hq]
    exact mul_nonneg zero_le_two (div_nonneg hq0 (add_nonneg (sq_nonneg q) zero_le_one))
  induction m with
  | zero =>
    intro c M _ hc A
    have h : setAct q (repeated W 0) c A = c A := rfl
    rw [h, pow_zero, one_mul]
    exact hc A
  | succ m ih =>
    intro c M hM hc A
    have h1 : ∀ B, setAct q W c B ≤ if Transient B then 2 * moveRate q * M else 0 :=
      setAct_transient_le hq W hW hM hc
    have h2 := ih (setAct q W c) (2 * moveRate q * M) (mul_nonneg hu hM) h1 A
    have h3 : (2 * moveRate q) ^ m * (2 * moveRate q * M) = (2 * moveRate q) ^ (m + 1) * M := by ring
    rw [h3] at h2
    rw [repeated_succ, setAct_append]
    exact h2

/-- The first part of a schedule moves the coefficients, the second part acts on the basis functions. -/
theorem sum_setAct_mul (hq : 1 < q) (V S : List (Gate n)) (c : Finset (Fin n) → ℝ) :
    ∑ B, c B * plusValue q (V ++ S) B = ∑ B, setAct q V c B * plusValue q S B := by
  have h1 : act q (V ++ S) (fun x => ∑ B, c B * setBasis q B x) plus = ∑ B, c B * plusValue q (V ++ S) B :=
    act_sum_apply (V ++ S) univ c (setBasis q) plus
  have h2 : act q S (fun x => ∑ B, setAct q V c B * setBasis q B x) plus =
      ∑ B, setAct q V c B * plusValue q S B := act_sum_apply S univ (setAct q V c) (setBasis q) plus
  rw [← h1, ← h2, act_append, act_sum_setBasis hq]

/-! ## The number of words that removes the cost of the cuts -/

theorem exists_power {ϖ R : ℝ} (h0 : 0 ≤ ϖ) (h1 : ϖ < 1) (hR : 1 ≤ R) :
    ∃ k : ℕ, ∀ m : ℕ, 1 ≤ m → R ^ m * (ϖ ^ ((m + 1) / 2)) ^ k ≤ (1 / 2) ^ m := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = R⁻¹ / 2 := ⟨_, rfl⟩
  have hinv : 0 < R⁻¹ := inv_pos.2 hR0
  have hinv1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hinv two_pos
  have hρ1 : ρ ≤ 1 := by rw [hρ]; linarith only [hinv1, hinv]
  have hRρ : R * ρ = 1 / 2 := by rw [hρ, ← mul_div_assoc, mul_inv_cancel₀ hR0.ne']
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos hρ0 2) h1
  refine ⟨k, fun m _ => ?_⟩
  have h2 : (ϖ ^ ((m + 1) / 2)) ^ k = (ϖ ^ k) ^ ((m + 1) / 2) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have h3 : (ϖ ^ k) ^ ((m + 1) / 2) ≤ (ρ ^ 2) ^ ((m + 1) / 2) := pow_le_pow_left₀ (pow_nonneg h0 k) hk.le _
  have h4 : (ρ ^ 2) ^ ((m + 1) / 2) ≤ ρ ^ m := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
  calc R ^ m * (ϖ ^ ((m + 1) / 2)) ^ k ≤ R ^ m * ρ ^ m := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left (h3.trans h4) (pow_nonneg hR0.le m)
    _ = (1 / 2) ^ m := by rw [← mul_pow, hRρ]

theorem stepBound_mono {F : List (Fin n)} {y : ℝ} {κ κ' : ℕ → ℝ} {T : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ}
    (h : StepBound F y κ T) (hy : 0 ≤ y) (hκ : ∀ m, κ m ≤ κ' m) : StepBound F y κ' T :=
  ⟨h.1, fun E A m hm hA hc => (h.2 E A m hm hA hc).trans (mul_le_mul_of_nonneg_right (hκ m) (pow_nonneg hy _))⟩

/-- The constants: after `t` words the point mass is a mixture of unit states whose weights `G` satisfy the bound of
`exists_average_bound`, and after `k` more words the weights are at most `runCost q`. -/
theorem exists_words (hq : 2 ≤ q) :
    ∃ t k : ℕ, ∀ (n : ℕ) (W : List (Gate n)), 2 ≤ n → ConnectedWord W → ∀ a : Config n,
      ∃ G : Finset (Fin n) → ℝ, (∀ A, setAct q (repeated W k) G A ≤ if Transient A then runCost q else 0) ∧
        ∀ (T : List (Gate n)) (b : Config n),
          |act q T (act q (repeated W t) (pointDensity q a)) b - act q T (haarDensity q a) b| ≤
            ∑ B, 2 * kappaPow n q * G B * plusValue q T B := by
  have hq1 : 1 < q := by linarith only [hq]
  have hK1 : 1 ≤ runCost q := one_le_runCost hq1
  have hK0 : 0 ≤ runCost q := zero_le_one.trans hK1
  have hu : 0 ≤ 2 * moveRate q := by
    unfold moveRate
    have hq0 : 0 ≤ q := by linarith only [hq]
    exact mul_nonneg zero_le_two (div_nonneg hq0 (add_nonneg (sq_nonneg q) zero_le_one))
  obtain ⟨c, η, y, R, _, hη, hy, hϖ, hR, havg⟩ := exists_average_bound hq hK1
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hϖ0 : 0 ≤ 2 * moveRate q * y := mul_nonneg hu hy0
  obtain ⟨k, hk⟩ := exists_power hϖ0 hϖ hR
  obtain ⟨t, ht⟩ := looseRare_words hq c hη
  refine ⟨t, k, fun n W hn hW a => ?_⟩
  obtain ⟨F, hF, hstep⟩ := exists_order hq1 W hW
  have hloose : LooseRare q c η (act q (repeated W t) (pointDensity q a)) :=
    ht n (List.replicate t W) hn List.length_replicate
      (fun W' hW' => by rw [List.eq_of_mem_replicate hW']; exact hW) a
  obtain ⟨Ω, hΩ, w, P, ζ, hw0, hw1, hf, hparts, hrare⟩ := hloose
  refine ⟨fun B => ∑ ω, w ω * colourWeight q (runCost q) F (P ω) B, ?_, ?_⟩
  · -- the words act on the weights of the colourings
    have hG0 : ∀ B, 0 ≤ ∑ ω, w ω * colourWeight q (runCost q) F (P ω) B := fun B =>
      Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (colourWeight_nonneg hq1 hK0 F (P ω) B)
    have hGe : ∑ ω, w ω * colourWeight q (runCost q) F (P ω) ∅ = 0 :=
      Finset.sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (colourWeight_empty q (runCost q) F (P ω))
    have hGu : ∑ ω, w ω * colourWeight q (runCost q) F (P ω) univ = 0 :=
      Finset.sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (colourWeight_univ q (runCost q) F (P ω))
    have hG : ∀ E B : Finset (Fin n), Transient B → ∑ ω, w ω * colourWeight q (runCost q) F (P ω) B ≤
        runCost q * R ^ cuts F E * y ^ (symmDiff E B).card := havg n F hn hF Ω hΩ w P hw0 hw1 hparts hrare
    have hT : StepBound F y (fun m => (2 * moveRate q * y) ^ ((m + 1) / 2)) (setAct q W) := hstep y hy hϖ.le
    have h2u : 2 * moveRate q * 1 ≤ 2 * moveRate q * y := mul_le_mul_of_nonneg_left hy hu
    have h2u0 : 0 ≤ 2 * moveRate q * 1 := mul_nonneg hu zero_le_one
    have hT1 : StepBound F 1 (fun m => (2 * moveRate q * y) ^ ((m + 1) / 2)) (setAct q W) :=
      stepBound_mono (hstep 1 le_rfl (h2u.trans hϖ.le)) zero_le_one fun m => pow_le_pow_left₀ h2u0 h2u _
    have habs : ∀ f : Finset (Fin n) → ℝ, f ∅ = 0 → f univ = 0 → setAct q W f ∅ = 0 ∧ setAct q W f univ = 0 :=
      fun f h1 h2 => ⟨(setAct_empty W f).trans h1, (setAct_univ W f).trans h2⟩
    have hit : ∀ A, (setAct q W)^[k] (fun B => ∑ ω, w ω * colourWeight q (runCost q) F (P ω) B) A ≤ runCost q :=
      fun A => iterate_le (κ := fun m => (2 * moveRate q * y) ^ ((m + 1) / 2)) (T := setAct q W)
        (f := fun B => ∑ ω, w ω * colourWeight q (runCost q) F (P ω) B) F hF hy hK0 hR
        (fun m => pow_nonneg hϖ0 _) (fun m => pow_le_one₀ hϖ0 hϖ.le) (setAct_add W) (setAct_smul W) hT hT1 habs
        hG0 hGe hGu hG hk A
    intro A
    by_cases hA : Transient A
    · rw [ite_eq_left hA, setAct_repeated]
      exact hit A
    · rw [ite_eq_right hA]
      rcases Walks.eq_of_not_transient hA with h | h
      · rw [h, setAct_empty]
        exact le_of_eq hGe
      · rw [h, setAct_univ]
        exact le_of_eq hGu
  · -- the point mass after `t` words is a mixture of unit states
    intro T b
    have hsupp : ∀ x, parity a ≠ parity x → act q (repeated W t) (pointDensity q a) x = 0 := by
      intro x hx
      rw [act_pointDensity hq1, sched_parity hq1 _ hx, zero_div]
    exact abs_act_mixture_sub_le hq T hF hw0 hw1 hf hsupp b

/-! ## The bound for words before the circuit -/

/-- The values at `plus` of the basis functions of transient sets, with the numerical constant. -/
theorem transient_sum_le_relDev (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Gate n)) :
    kappaPow n q * ∑ B with Transient B, plusValue q S B ≤ 8 * relDev q S (plus : Config n) plus := by
  have hq1 : 1 < q := by linarith only [hq]
  have h0 : 0 ≤ q⁻¹ := inv_nonneg.2 (by linarith only [hq])
  have h1 : q⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos hq
  have h2 : q⁻¹ ^ (n - 1) ≤ q⁻¹ := pow_le_of_le_one h0 (by linarith only [h1]) (by omega)
  have h3 : 1 / 2 ≤ 1 - q⁻¹ := by linarith only [h1]
  have h4 : 1 / 2 ≤ 1 - q⁻¹ ^ (n - 1) := by linarith only [h1, h2]
  have hD : 1 / 4 ≤ (1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1)) := by
    calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
      _ ≤ (1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1)) :=
        mul_le_mul h3 h4 (by norm_num) (by linarith only [h3])
  have hD0 : 0 < (1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1)) := lt_of_lt_of_le (by norm_num) hD
  have h5 : kappaPow n q * ∑ B with Transient B, plusValue q S B ≤
      2 * relDev q S (plus : Config n) plus / ((1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1))) := transient_sum_le hq hn S
  have h6 : 0 ≤ kappaPow n q * ∑ B with Transient B, plusValue q S B :=
    mul_nonneg (kappaPow_nonneg n hq1) (Finset.sum_nonneg fun B _ => plusValue_nonneg hq1 S B)
  rw [le_div_iff₀ hD0] at h5
  have h7 : kappaPow n q * (∑ B with Transient B, plusValue q S B) * (1 / 4) ≤
      kappaPow n q * (∑ B with Transient B, plusValue q S B) * ((1 - q⁻¹) * (1 - q⁻¹ ^ (n - 1))) :=
    mul_le_mul_of_nonneg_left hD h6
  linarith only [h5, h7]

/-- **The words act before the circuit.** -/
theorem relDev_repeated_append (hq : 2 ≤ q) :
    ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n m : ℕ) (W S : List (Gate n)), 2 ≤ n → ConnectedWord W →
      ∀ a b : Config n, parity a = parity b →
        |relDev q (repeated W (L₀ + m) ++ S) a b| ≤ C * (2 * q / (q ^ 2 + 1)) ^ m * relDev q S plus plus := by
  have hq1 : 1 < q := by linarith only [hq]
  have hK1 : 1 ≤ runCost q := one_le_runCost hq1
  have hK0 : 0 ≤ runCost q := zero_le_one.trans hK1
  have hu : 2 * moveRate q = 2 * q / (q ^ 2 + 1) := by
    unfold moveRate
    exact (mul_div_assoc 2 q (q ^ 2 + 1)).symm
  have hu0 : 0 ≤ 2 * moveRate q := by
    rw [hu]
    have hq0 : 0 ≤ q := by linarith only [hq]
    exact div_nonneg (mul_nonneg zero_le_two hq0) (add_nonneg (sq_nonneg q) zero_le_one)
  obtain ⟨t, k, hwords⟩ := exists_words hq
  refine ⟨t + k, 16 * runCost q, by linarith only [hK1], ?_⟩
  intro n m W S hn hW a b hab
  obtain ⟨G, hG, hdev⟩ := hwords n W hn hW a
  have hκ : 0 ≤ kappaPow n q := kappaPow_nonneg n hq1
  -- the schedule in three parts
  have hlist : repeated W (t + k + m) ++ S = repeated W t ++ (repeated W (k + m) ++ S) := by
    rw [Nat.add_assoc, repeated_add W t (k + m), List.append_assoc]
  have e1 : act q (repeated W (t + k + m) ++ S) (pointDensity q a) b - haarDensity q a b =
      act q (repeated W (k + m) ++ S) (act q (repeated W t) (pointDensity q a)) b -
        act q (repeated W (k + m) ++ S) (haarDensity q a) b := by
    rw [hlist, act_append (repeated W t) (repeated W (k + m) ++ S), act_haarDensity hq1]
  have h1 : |relDev q (repeated W (t + k + m) ++ S) a b| ≤
      ∑ B, 2 * kappaPow n q * G B * plusValue q (repeated W (k + m) ++ S) B := by
    refine (abs_relDev_le hq1 _ hab).trans ?_
    rw [e1]
    exact hdev _ b
  -- the words act on the coefficients
  have h2 : ∀ B, setAct q (repeated W (k + m)) G B ≤
      if Transient B then (2 * moveRate q) ^ m * runCost q else 0 := by
    intro B
    rw [repeated_add, setAct_append]
    exact setAct_repeated_le hq1 hW m _ _ hK0 hG B
  have h3 : ∑ B, 2 * kappaPow n q * G B * plusValue q (repeated W (k + m) ++ S) B =
      2 * kappaPow n q * ∑ B, setAct q (repeated W (k + m)) G B * plusValue q S B := by
    rw [← sum_setAct_mul hq1 (repeated W (k + m)) S G, Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => mul_assoc _ _ _
  have h4 : ∑ B, setAct q (repeated W (k + m)) G B * plusValue q S B ≤
      (2 * moveRate q) ^ m * runCost q * ∑ B with Transient B, plusValue q S B := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun B _ => ?_
    have h5 := mul_le_mul_of_nonneg_right (h2 B) (plusValue_nonneg hq1 S B)
    by_cases hB : Transient B
    · rw [ite_eq_left hB] at h5 ⊢
      exact h5
    · rw [ite_eq_right hB] at h5 ⊢
      rw [zero_mul] at h5
      exact h5
  have h5 := transient_sum_le_relDev hq hn S
  have h6 : 0 ≤ 2 * ((2 * moveRate q) ^ m * runCost q) :=
    mul_nonneg zero_le_two (mul_nonneg (pow_nonneg hu0 m) hK0)
  rw [← hu]
  calc |relDev q (repeated W (t + k + m) ++ S) a b|
      ≤ 2 * kappaPow n q * ∑ B, setAct q (repeated W (k + m)) G B * plusValue q S B := h1.trans (le_of_eq h3)
    _ ≤ 2 * kappaPow n q * ((2 * moveRate q) ^ m * runCost q * ∑ B with Transient B, plusValue q S B) :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg zero_le_two hκ)
    _ = 2 * ((2 * moveRate q) ^ m * runCost q) * (kappaPow n q * ∑ B with Transient B, plusValue q S B) := by ring
    _ ≤ 2 * ((2 * moveRate q) ^ m * runCost q) * (8 * relDev q S plus plus) := mul_le_mul_of_nonneg_left h5 h6
    _ = 16 * runCost q * (2 * moveRate q) ^ m * relDev q S plus plus := by ring

end MainSteps

open MainSteps in
/-- **Anticoncentration controls the relative error**, repeated layout, label chain. -/
theorem collisionRelative : CollisionRelative := by
  intro q hq
  have hq1 : 1 < q := by linarith only [hq]
  obtain ⟨L₀, C, hC, h⟩ := relDev_repeated_append hq
  refine ⟨L₀, C, hC, fun n m W S hn hW a b hab => ⟨?_, ?_⟩⟩
  · have h1 : relDev q (S ++ repeated W (L₀ + m)) a b = relDev q (repeated W.reverse (L₀ + m) ++ S.reverse) b a := by
      rw [relDev_reverse hq1 _ hab, List.reverse_append, reverse_repeated]
    have h2 : relDev q S.reverse (plus : Config n) plus = relDev q S plus plus :=
      (relDev_reverse hq1 S (a := plus) (b := plus) rfl).symm
    have h3 := h n m W.reverse S.reverse hn (connectedWord_reverse (W := W) hW) b a hab.symm
    rw [h2, ← h1] at h3
    exact h3
  · exact h n m W S hn hW a b hab

end BlockEquilibration.Collision

end
