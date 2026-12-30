import Designs.Weak.Relative.SecondMoments.SharpWindows.Correction

/-!
# The first windows: an exponential potential that loses a factor `η` per window

Let `N` be the number of parts of the signed partition. In each window the mean of `N - 1` falls to `η` times its value,
up to the defect of the merge probability, which `Correction.lean` collects in the term `corr`. The function
`exp (wgt j (N - 1) + corr/h)`, where `j` windows are still to come, does not increase in the mean if `θ` is small
(`SmallWeight`).

## Main results

* `gate_exp_le`: the inequality for one gate, for real numbers.
* `tilt_expPot_window_le`: the bound for a part of a window.
* `tilt_exp_parts_le`: after the windows `Ws` the mean of `exp (θ (N - 1))` is at most `exp (wgt |Ws| (m - 1) + corr/h)`
  if the process starts with `m` parts.
* `tilt_exp_parts_start_le`: the same bound without the correction: `exp (m (wgt (T+1) + corrLip T))` for `T + 1`
  windows and `m + 1` parts.
-/

open private tilt tilt_append tilt_mono pPrime_nonneg from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

open Finset

noncomputable section

namespace StrongDesign.SharpWindows

open BlockEquilibration

variable {n : ℕ} {q θ : ℝ}

/-! ## One gate, for real numbers -/

private theorem mul_exp_le {p y δ : ℝ} (hp : 0 ≤ p) (hδ : δ ≤ 1) (hy : 0 < p → |y| ≤ δ) :
    p * Real.exp y ≤ p * (1 + y + δ ^ 2) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  · have h1 := hy hp'
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (h1.trans hδ))).2
    have h3 : y ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    exact mul_le_mul_of_nonneg_left (by linarith) hp

/-- **One gate.** `pM`, `pI`, `pJ` are the weights of the merge and of the two moves, `H` their sum, and `D`, `DM`, `DI`,
`DJ` the values of the correction before and after the gate. -/
theorem gate_exp_le {pM pI pJ H w w' η DM DI DJ D l δ B : ℝ} (hM : 0 ≤ pM) (hI : 0 ≤ pI) (hJ : 0 ≤ pJ)
    (hsum : pM + pI + pJ = H) (hH : 0 < H)
    (hD : pM * DM + pI * DI + pJ * DJ - H * D = -(w * ((1 - η) * H - pM)))
    (hDI : 0 < pI → |DI - DM| ≤ l) (hDJ : 0 < pJ → |DJ - DM| ≤ l) (hw : 0 ≤ w) (hw1 : η * w ≤ w')
    (hw2 : w' ≤ w) (hw3 : (w' - η * w) * H ≤ w * pM) (hl : 0 ≤ l) (hδ : w + 2 * l ≤ δ) (hδ1 : δ ≤ 1)
    (hδ2 : δ ^ 2 ≤ w' - η * w) :
    pM * Real.exp (B - w' + DM) + pI * Real.exp (B + (w - w') + DI) + pJ * Real.exp (B + (w - w') + DJ) ≤
      Real.exp (B + D) * H := by
  have hIl : |pI * (DI - DM)| ≤ pI * l := by
    rw [abs_mul, abs_of_nonneg hI]
    rcases hI.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hDI h) hI
  have hJl : |pJ * (DJ - DM)| ≤ pJ * l := by
    rw [abs_mul, abs_of_nonneg hJ]
    rcases hJ.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hDJ h) hJ
  obtain ⟨i1, i2⟩ := abs_le.1 hIl
  obtain ⟨j1, j2⟩ := abs_le.1 hJl
  have hDM : H * (DM - D) = -(pI * (DI - DM)) - pJ * (DJ - DM) - w * ((1 - η) * H - pM) := by
    rw [← hsum] at hD ⊢
    linear_combination hD
  have hMl : 0 ≤ pM * l := mul_nonneg hM hl
  have hIl0 : 0 ≤ pI * l := mul_nonneg hI hl
  have hJl0 : 0 ≤ pJ * l := mul_nonneg hJ hl
  have hHl : H * l = pM * l + pI * l + pJ * l := by rw [← hsum]; ring
  have hwM : w * pM ≤ w * H := mul_le_mul_of_nonneg_left (by linarith) hw
  have hwM0 : 0 ≤ w * pM := mul_nonneg hw hM
  have hwH1 : η * w * H ≤ w' * H := mul_le_mul_of_nonneg_right hw1 hH.le
  have hwH2 : w' * H ≤ w * H := mul_le_mul_of_nonneg_right hw2 hH.le
  have hδH : w * H + 2 * (H * l) ≤ H * δ := by
    have := mul_le_mul_of_nonneg_left hδ hH.le
    linarith
  have bd : ∀ {y : ℝ}, H * y ≤ H * δ → -(H * δ) ≤ H * y → |y| ≤ δ := fun h1 h2 =>
    abs_le.2 ⟨le_of_mul_le_mul_left (by linarith) hH, le_of_mul_le_mul_left h1 hH⟩
  have yM : |-w' + (DM - D)| ≤ δ := bd (by linarith) (by linarith)
  have yI : 0 < pI → |w - w' + (DM - D) + (DI - DM)| ≤ δ := fun h => by
    have h1 := abs_le.1 (hDI h)
    have h2 := mul_le_mul_of_nonneg_left h1.1 hH.le
    have h3 := mul_le_mul_of_nonneg_left h1.2 hH.le
    exact bd (by linarith) (by linarith)
  have yJ : 0 < pJ → |w - w' + (DM - D) + (DJ - DM)| ≤ δ := fun h => by
    have h1 := abs_le.1 (hDJ h)
    have h2 := mul_le_mul_of_nonneg_left h1.1 hH.le
    have h3 := mul_le_mul_of_nonneg_left h1.2 hH.le
    exact bd (by linarith) (by linarith)
  have eM : Real.exp (B - w' + DM) = Real.exp (B + D) * Real.exp (-w' + (DM - D)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have eI : Real.exp (B + (w - w') + DI) = Real.exp (B + D) * Real.exp (w - w' + (DM - D) + (DI - DM)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have eJ : Real.exp (B + (w - w') + DJ) = Real.exp (B + D) * Real.exp (w - w' + (DM - D) + (DJ - DM)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 := mul_exp_le hM hδ1 fun _ => yM
  have h2 := mul_exp_le hI hδ1 yI
  have h3 := mul_exp_le hJ hδ1 yJ
  have h4 : pM * (1 + (-w' + (DM - D)) + δ ^ 2) + pI * (1 + (w - w' + (DM - D) + (DI - DM)) + δ ^ 2) +
      pJ * (1 + (w - w' + (DM - D) + (DJ - DM)) + δ ^ 2) = H + (δ ^ 2 - (w' - η * w)) * H := by
    rw [← hsum] at hD ⊢
    linear_combination hD
  have h5 : (δ ^ 2 - (w' - η * w)) * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hH.le
  rw [eM, eI, eJ]
  have h6 := mul_le_mul_of_nonneg_left
    (show pM * Real.exp (-w' + (DM - D)) + pI * Real.exp (w - w' + (DM - D) + (DI - DM)) +
      pJ * Real.exp (w - w' + (DM - D) + (DJ - DM)) ≤ H by linarith) (Real.exp_pos (B + D)).le
  linarith

/-! ## Small weights -/

/-- The condition on `θ`: `θ η^j (8 + 9 γ j)² ≤ (η/10) (9/10)^j` for all `j`. -/
def SmallWeight (q θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∀ j : ℕ, θ * eta q ^ j * (8 + 9 * pPrime q * j) ^ 2 ≤ eta q * (9 / 10) ^ j / 10

/-- The bound for the change of the exponent at one gate. -/
private theorem step_bounds (hq : 2 ≤ q) (hθ : SmallWeight q θ) (j : ℕ) :
    ∃ δ : ℝ, wgt q θ j + 2 * corrLip q θ j ≤ δ ∧ δ ≤ 1 ∧ δ ^ 2 ≤ wgt q θ (j + 1) - eta q * wgt q θ j := by
  have hq1 : 1 < q := by linarith
  have h0 := zero_lt_eta hq1
  have h1 := eta_lt_one' hq1
  obtain ⟨hθ0, hj⟩ := hθ
  have hp : 0 ≤ θ * eta q ^ j := mul_nonneg hθ0 (pow_nonneg h0.le j)
  have hθ1 : θ ≤ 1 := by
    have := hj 0
    norm_num at this
    linarith
  have hγ := pPrime_nonneg q
  have hsq : (θ * eta q ^ j * (8 + 9 * pPrime q * j)) ^ 2 ≤ θ * eta q ^ (j + 1) * (9 / 10) ^ j / 10 := by
    have := mul_le_mul_of_nonneg_left (hj j) hp
    rw [pow_succ (eta q)]
    linarith
  refine ⟨θ * eta q ^ j * (8 + 9 * pPrime q * j), ?_, ?_, ?_⟩
  · have := wgt_le hq1 hθ0 j
    unfold corrLip
    linarith
  · have h2 : θ * eta q ^ (j + 1) * (9 / 10) ^ j ≤ 1 := by
      have a1 : eta q ^ (j + 1) ≤ 1 := pow_le_one₀ h0.le h1.le
      have a2 : (9 / 10 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have a3 : θ * eta q ^ (j + 1) ≤ 1 := (mul_le_of_le_one_right hθ0 a1).trans hθ1
      exact (mul_le_of_le_one_right (by positivity) a2).trans a3
    have h3 : 0 ≤ θ * eta q ^ j * (8 + 9 * pPrime q * j) := by positivity
    nlinarith
  · rw [wgt_succ_sub]
    exact hsq

/-- `η/10 ≤ γ`. -/
theorem eta_div_ten_le (hq : 2 ≤ q) : eta q / 10 ≤ pPrime q := by
  unfold eta pPrime
  have h1 : 0 < q ^ 2 + 1 := by positivity
  have h2 : 0 < q + 1 := by linarith
  have h3 : 0 ≤ q - 2 := by linarith
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by ring⟩
  have hr : 0 ≤ r := by linarith
  have e : (r + 2 - 1) ^ 2 * (((r + 2) ^ 2 + 1) * 10) - 2 * (r + 2) * (r + 2 + 1) ^ 2 =
      10 * r ^ 4 + 58 * r ^ 3 + 124 * r ^ 2 + 98 * r + 14 := by ring
  have : 0 ≤ 10 * r ^ 4 + 58 * r ^ 3 + 124 * r ^ 2 + 98 * r + 14 := by positivity
  linarith

/-! ## A part of a window -/

/-- After a site has moved from the part `a` to the part `b`, the merge of `a` and `b` is the merge before the move. -/
theorem merge_move_fst (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) :
    (X.move e.1.1 (X.l e.1.2)).merge (X.l e.1.1) (X.l e.1.2) = X.merge (X.l e.1.1) (X.l e.1.2) := by
  unfold SLab.merge SLab.move
  simp only [SLab.mk.injEq, and_true]
  funext s
  by_cases h : s = e.1.1
  · subst h
    simp [hab.symm]
  · simp [Function.update_of_ne h]

/-- The same for a move from `b` to `a`. -/
theorem merge_move_snd (X : SLab n) (e : Edge n) :
    (X.move e.1.2 (X.l e.1.1)).merge (X.l e.1.1) (X.l e.1.2) = X.merge (X.l e.1.1) (X.l e.1.2) := by
  unfold SLab.merge SLab.move
  simp only [SLab.mk.injEq, and_true]
  funext s
  by_cases h : s = e.1.2
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- The weighted mean of the correction after a gate between two parts. -/
private theorem corrAt_gate (hq : 1 < q) (θ : ℝ) (L : List (Edge n)) (Ws : List (List (Edge n))) (X : SLab n)
    (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) :
    (1 - eta q) / 2 * corrAt q θ L Ws (X.merge (X.l e.1.1) (X.l e.1.2)) +
        eta q / 2 * corrAt q θ L Ws (X.move e.1.1 (X.l e.1.2)) +
        eta q / 2 * corrAt q θ L Ws (X.move e.1.2 (X.l e.1.1)) - corrAt q θ (e :: L) Ws X =
      -(wgt q θ Ws.length * ((1 - eta q) * X.h q - (1 - eta q) / 2 * (X.merge (X.l e.1.1) (X.l e.1.2)).h q)) := by
  have h := swapSum_gate hq X e hab
  simp only [corrAt, tilt, hab, ite_false]
  linear_combination (-wgt q θ Ws.length) * h

/-- **A part of a window.** The gates `L` of the present window are still to come, then the windows `Ws`. -/
theorem tilt_expPot_window_le (hq : 2 ≤ q) (hn : 1 ≤ n) (hθ : SmallWeight q θ) {Ws : List (List (Edge n))}
    (hW : ∀ W ∈ Ws, IsWindow W) (L : List (Edge n)) : ∀ X : SLab n,
    tilt q (fun Y => Real.exp (wgt q θ Ws.length * ((Y.parts : ℝ) - 1) + corr q θ Ws Y / Y.h q) * Y.h q) L X ≤
      Real.exp (wgt q θ (Ws.length + 1) * ((X.parts : ℝ) - 1) +
        (wgt q θ Ws.length - wgt q θ (Ws.length + 1)) * ((comps L X : ℝ) - 1) + corrAt q θ L Ws X / X.h q) * X.h q := by
  have hq1 : 1 < q := by linarith
  have hη0 := zero_lt_eta hq1
  have hη1 := eta_lt_one' hq1
  have hw := wgt_nonneg hq1 hθ.1 Ws.length
  have hw2 := wgt_succ_le hq hθ.1 Ws.length
  have hws := wgt_succ_sub q θ Ws.length
  have hθ0 := hθ.1
  have hw1 : eta q * wgt q θ Ws.length ≤ wgt q θ (Ws.length + 1) := by
    have : 0 ≤ θ * eta q ^ (Ws.length + 1) * (9 / 10) ^ Ws.length / 10 := by positivity
    linarith
  -- the gain per gate is at most `η/10` times the weight
  have hw10 : wgt q θ (Ws.length + 1) - eta q * wgt q θ Ws.length ≤ eta q / 10 * wgt q θ Ws.length := by
    have h1 : (9 / 10 : ℝ) ^ Ws.length ≤ 2 - (9 / 10) ^ Ws.length := by
      have : (9 / 10 : ℝ) ^ Ws.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ θ * eta q ^ Ws.length * (eta q / 10) by positivity)
    rw [hws, pow_succ]
    unfold wgt
    linarith
  have hγ := eta_div_ten_le hq
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := step_bounds hq hθ Ws.length
  have hl : 0 ≤ corrLip q θ Ws.length := by
    have := pPrime_nonneg q
    unfold corrLip
    positivity
  induction L with
  | nil =>
    intro X
    rw [comps_nil, corrAt_nil]
    simp only [tilt]
    refine le_of_eq ?_
    congr 2
    ring
  | cons e L ih =>
    intro X
    by_cases hab : X.l e.1.1 = X.l e.1.2
    · have h1 : corrAt q θ (e :: L) Ws X = corrAt q θ L Ws X := by simp only [corrAt, tilt, hab, ite_true]
      rw [comps_cons_same L hab, h1]
      simp only [tilt, hab, ite_true]
      exact ih X
    have hsplit := SLab.h_split hq1 X (toGate e) hab
    have hmerge := SLab.h_merge_ge hq1 X (toGate e) hab
    have hpm := parts_merge_edge X e hab
    have hcI := parts_comps_move_fst L X e hab
    have hcJ := parts_comps_move_snd L X e hab
    have hcM := comps_merge L X e
    have hgate := corrAt_gate hq1 θ L Ws X e hab
    have hhM := (X.merge (X.l e.1.1) (X.l e.1.2)).h_nonneg hq1
    have hhI := (X.move e.1.1 (X.l e.1.2)).h_nonneg hq1
    have hhJ := (X.move e.1.2 (X.l e.1.1)).h_nonneg hq1
    have hlip := mergeLip_corrAt hq hθ0 L hW
    have hneI : ((X.move e.1.1 (X.l e.1.2)).fib (X.l e.1.1) ∪ (X.move e.1.1 (X.l e.1.2)).fib (X.l e.1.2)).Nonempty :=
      ⟨e.1.1, mem_union_right _ (SLab.mem_fib.2 (by simp [SLab.move]))⟩
    have hneJ : ((X.move e.1.2 (X.l e.1.1)).fib (X.l e.1.1) ∪ (X.move e.1.2 (X.l e.1.1)).fib (X.l e.1.2)).Nonempty :=
      ⟨e.1.2, mem_union_left _ (SLab.mem_fib.2 (by simp [SLab.move]))⟩
    have hlI := hlip (X.move e.1.1 (X.l e.1.2)) _ _ hab hneI
    have hlJ := hlip (X.move e.1.2 (X.l e.1.1)) _ _ hab hneJ
    rw [merge_move_fst X e hab] at hlI
    rw [merge_move_snd X e] at hlJ
    have hvan := vanishes_corrAt hq1 θ L Ws
    have hdiv : ∀ Y : SLab n, corrAt q θ L Ws Y = Y.h q * (corrAt q θ L Ws Y / Y.h q) := fun Y => by
      by_cases h : Y.h q = 0
      · rw [hvan Y h, h, zero_mul]
      · field_simp
    have hMih := ih (X.merge (X.l e.1.1) (X.l e.1.2))
    have hIih := ih (X.move e.1.1 (X.l e.1.2))
    have hJih := ih (X.move e.1.2 (X.l e.1.1))
    simp only [toGate] at hsplit hmerge
    rw [hcM] at hMih
    simp only [tilt, hab, ite_false]
    rcases (X.h_nonneg hq1).eq_or_lt with hX | hX
    · -- weight zero
      obtain ⟨z1, z2, z3⟩ := h_eq_zero_of_gate hq1 X e hab hX.symm
      rw [z1, mul_zero] at hMih
      rw [z2, mul_zero] at hIih
      rw [z3, mul_zero] at hJih
      rw [← hX, mul_zero]
      have t1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1 - eta q) / 2 by linarith) hMih
      have t2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ eta q / 2 by linarith) hIih
      have t3 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ eta q / 2 by linarith) hJih
      linarith
    have hXdiv : corrAt q θ (e :: L) Ws X = X.h q * (corrAt q θ (e :: L) Ws X / X.h q) := by field_simp
    rw [hdiv (X.merge (X.l e.1.1) (X.l e.1.2)), hdiv (X.move e.1.1 (X.l e.1.2)), hdiv (X.move e.1.2 (X.l e.1.1)),
      hXdiv] at hgate
    have hc1 : (1 : ℝ) ≤ comps (e :: L) X := by exact_mod_cast one_le_comps hn (e :: L) X
    generalize corrAt q θ (e :: L) Ws X / X.h q = D at *
    generalize corrAt q θ L Ws (X.merge (X.l e.1.1) (X.l e.1.2)) / (X.merge (X.l e.1.1) (X.l e.1.2)).h q = DM at *
    generalize corrAt q θ L Ws (X.move e.1.1 (X.l e.1.2)) / (X.move e.1.1 (X.l e.1.2)).h q = DI at *
    generalize corrAt q θ L Ws (X.move e.1.2 (X.l e.1.1)) / (X.move e.1.2 (X.l e.1.1)).h q = DJ at *
    clear hvan hdiv hlip ih hXdiv hcM
    have hpM : ((X.merge (X.l e.1.1) (X.l e.1.2)).parts : ℝ) = X.parts - 1 := by
      rw [← hpm]
      push_cast
      ring
    -- the exponents after the two moves
    have hexp : ∀ Y : SLab n, (Y.parts = X.parts ∧ comps L Y ≤ comps (e :: L) X + 1 ∨
        Y.parts + 1 = X.parts ∧ comps L Y ≤ comps (e :: L) X) →
        wgt q θ (Ws.length + 1) * ((Y.parts : ℝ) - 1) +
            (wgt q θ Ws.length - wgt q θ (Ws.length + 1)) * ((comps L Y : ℝ) - 1) ≤
          wgt q θ (Ws.length + 1) * ((X.parts : ℝ) - 1) +
            (wgt q θ Ws.length - wgt q θ (Ws.length + 1)) * ((comps (e :: L) X : ℝ) - 1) +
            (wgt q θ Ws.length - wgt q θ (Ws.length + 1)) := by
      intro Y hY
      have hd := sub_nonneg.2 hw2
      have hw'0 : 0 ≤ wgt q θ (Ws.length + 1) := wgt_nonneg hq1 hθ0 _
      rcases hY with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2' : (comps L Y : ℝ) ≤ comps (e :: L) X + 1 := by exact_mod_cast h2
        have h3 := mul_le_mul_of_nonneg_left h2' hd
        rw [h1]
        linarith
      · have h1' : (Y.parts : ℝ) = X.parts - 1 := by
          rw [← h1]
          push_cast
          ring
        have h2' : (comps L Y : ℝ) ≤ comps (e :: L) X := by exact_mod_cast h2
        have h3 := mul_le_mul_of_nonneg_left h2' hd
        rw [h1']
        linarith
    have hEI := hexp _ hcI
    have hEJ := hexp _ hcJ
    set B : ℝ := wgt q θ (Ws.length + 1) * ((X.parts : ℝ) - 1) +
      (wgt q θ Ws.length - wgt q θ (Ws.length + 1)) * ((comps (e :: L) X : ℝ) - 1) with hB
    have hEM : wgt q θ (Ws.length + 1) * (((X.merge (X.l e.1.1) (X.l e.1.2)).parts : ℝ) - 1) +
        (wgt q θ Ws.length - wgt q θ (Ws.length + 1)) * ((comps (e :: L) X : ℝ) - 1) =
        B - wgt q θ (Ws.length + 1) := by
      rw [hpM, hB]
      ring
    rw [hEM] at hMih
    replace hIih := hIih.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (add_le_add_left hEI DI)) hhI)
    replace hJih := hJih.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (add_le_add_left hEJ DJ)) hhJ)
    have c1 : 0 < (1 - eta q) / 2 := by linarith
    have c2 : 0 < eta q / 2 := by linarith
    have key := gate_exp_le (B := B) (pM := (1 - eta q) / 2 * (X.merge (X.l e.1.1) (X.l e.1.2)).h q)
      (pI := eta q / 2 * (X.move e.1.1 (X.l e.1.2)).h q) (pJ := eta q / 2 * (X.move e.1.2 (X.l e.1.1)).h q)
      (H := X.h q) (w := wgt q θ Ws.length) (w' := wgt q θ (Ws.length + 1)) (η := eta q) (DM := DM) (DI := DI)
      (DJ := DJ) (D := D) (mul_nonneg c1.le hhM) (mul_nonneg c2.le hhI) (mul_nonneg c2.le hhJ) hsplit hX
      (by linarith) (fun h => hlI ((mul_pos_iff_of_pos_left c2).1 h)) (fun h => hlJ ((mul_pos_iff_of_pos_left c2).1 h))
      hw hw1 hw2 ?_ hl hδ hδ1 hδ2
    · have t1 := mul_le_mul_of_nonneg_left hMih c1.le
      have t2 := mul_le_mul_of_nonneg_left hIih c2.le
      have t3 := mul_le_mul_of_nonneg_left hJih c2.le
      linarith
    · have t1 := mul_le_mul_of_nonneg_right hw10 hX.le
      have t2 := mul_le_mul_of_nonneg_left hmerge hw
      have t3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ hX.le) hw
      linarith

/-! ## All windows -/

/-- **The potential after the windows `Ws`.** -/
theorem tilt_exp_parts_le (hq : 2 ≤ q) (hn : 1 ≤ n) (hθ : SmallWeight q θ) : ∀ {Ws : List (List (Edge n))},
    (∀ W ∈ Ws, IsWindow W) → ∀ X : SLab n,
      tilt q (fun Y => Real.exp (θ * ((Y.parts : ℝ) - 1)) * Y.h q) Ws.flatten X ≤
        Real.exp (wgt q θ Ws.length * ((X.parts : ℝ) - 1) + corr q θ Ws X / X.h q) * X.h q := by
  intro Ws
  induction Ws with
  | nil =>
    intro _ X
    simp [tilt, corr, wgt_zero]
  | cons W Ws ih =>
    intro hW X
    have hWs : ∀ W' ∈ Ws, IsWindow W' := fun W' h => hW W' (by simp [h])
    rw [List.flatten_cons, tilt_append]
    refine (tilt_mono (by linarith) W X fun Y _ => ih hWs Y).trans ?_
    refine (tilt_expPot_window_le hq hn hθ hWs W X).trans (le_of_eq ?_)
    rw [comps_window hn (hW W (by simp)), corr_cons, List.length_cons]
    congr 2
    push_cast
    ring

/-- **The potential after `T + 1` windows**, started from `m + 1` parts. -/
theorem tilt_exp_parts_start_le (hq : 2 ≤ q) (hn : 1 ≤ n) (hθ : SmallWeight q θ) {Ws : List (List (Edge n))}
    (hW : ∀ W ∈ Ws, IsWindow W) {T m : ℕ} (hT : Ws.length = T + 1) {X : SLab n} (hX : X.parts = m + 1) :
    tilt q (fun Y => Real.exp (θ * ((Y.parts : ℝ) - 1)) * Y.h q) Ws.flatten X ≤
      Real.exp (m * (wgt q θ (T + 1) + corrLip q θ T)) * X.h q := by
  have hq1 : 1 < q := by linarith
  refine (tilt_exp_parts_le hq hn hθ hW X).trans ?_
  rcases (X.h_nonneg hq1).eq_or_lt with h | h
  · rw [← h, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h.le
  cases Ws with
  | nil => simp at hT
  | cons W Ws =>
    have hl : Ws.length = T := by simpa using hT
    have h1 := (abs_le.1 (abs_corr_le hq hθ.1 W (Ws := Ws) (fun W' h' => hW W' (List.mem_cons_of_mem W h')) hX h)).2
    rw [hl] at h1
    rw [hT, hX]
    push_cast
    linarith

end StrongDesign.SharpWindows
