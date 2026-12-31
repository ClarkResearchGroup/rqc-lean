import Misc.Designs.Sharpenings.GridWeakAdditive.StripNumbers

/-!
# Numbers for one period on the strip: qubits

For `q = 2` the hopping weight and the rate are both `2/5`.

* `seq_bounds_two`: the weights after at least one block are close to their limits `1/2` and `1/4`.
* `site_diff_two`: the difference of the total and the empty weight of a gate of the first layer falls by `(2/5)²` per
  block, with the constant `3/2`.
* `twin_diff_two`: the same for a gate in both columns, with the constant `41/50`.
* **`numbers_two`**: all inequalities, with `d = 7/8`, `w = 23/10`, `g = 41/50`.
-/

noncomputable section

namespace StrongDesign.GridAdditive.Strip

/-! ## Bounds on the weights -/

private theorem one_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : oneStep (2 / 5) a ≤ oneStep (2 / 5) b := by
  unfold oneStep
  gcongr

private theorem two_mono {a b A B : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (hA : 0 ≤ A) (h' : A ≤ B) :
    twoStep (2 / 5) a A ≤ twoStep (2 / 5) b B := by
  unfold twoStep
  gcongr

/-- One layer, total weight. -/
private theorem up_half {a A : ℝ} (h1 : 1 / 2 ≤ a) (h2 : a ≤ 5722 / 10000) (h3 : 1 / 4 ≤ A) (h4 : A ≤ 3418 / 10000) :
    1 / 2 ≤ oneStep (2 / 5) a ∧ oneStep (2 / 5) a ≤ 531 / 1000 ∧
      1 / 4 ≤ twoStep (2 / 5) a A ∧ twoStep (2 / 5) a A ≤ 2835 / 10000 := by
  refine ⟨le_trans ?_ (one_mono (by norm_num) h1), (one_mono (by linarith only [h1]) h2).trans ?_,
    le_trans ?_ (two_mono (by norm_num) h1 (by norm_num) h3),
    (two_mono (by linarith only [h1]) h2 (by linarith only [h3]) h4).trans ?_⟩ <;>
  norm_num [oneStep, twoStep]

/-- One block, total weight. -/
private theorem up_step {a A : ℝ} (h1 : 1 / 2 ≤ a) (h2 : a ≤ 5722 / 10000) (h3 : 1 / 4 ≤ A) (h4 : A ≤ 3418 / 10000) :
    1 / 2 ≤ oneStep (2 / 5) (oneStep (2 / 5) a) ∧ oneStep (2 / 5) (oneStep (2 / 5) a) ≤ 5128 / 10000 ∧
      1 / 4 ≤ twoStep (2 / 5) (oneStep (2 / 5) a) (twoStep (2 / 5) a A) ∧
      twoStep (2 / 5) (oneStep (2 / 5) a) (twoStep (2 / 5) a A) ≤ 26312 / 100000 := by
  obtain ⟨k1, k2, k3, k4⟩ := up_half h1 h2 h3 h4
  refine ⟨le_trans ?_ (one_mono (by norm_num) k1), (one_mono (by linarith only [k1]) k2).trans ?_,
    le_trans ?_ (two_mono (by norm_num) k1 (by norm_num) k3),
    (two_mono (by linarith only [k1]) k2 (by linarith only [k3]) k4).trans ?_⟩ <;>
  norm_num [oneStep, twoStep]

/-- One layer, empty weight. -/
private theorem low_half {z B : ℝ} (h1 : 486 / 1000 ≤ z) (h2 : z ≤ 1 / 2) (h3 : 236 / 1000 ≤ B) (h4 : B ≤ 1 / 4) :
    486 / 1000 ≤ oneStep (2 / 5) z ∧ oneStep (2 / 5) z ≤ 1 / 2 ∧
      236 / 1000 ≤ twoStep (2 / 5) z B ∧ twoStep (2 / 5) z B ≤ 1 / 4 := by
  refine ⟨le_trans ?_ (one_mono (by norm_num) h1), (one_mono (by linarith only [h1]) h2).trans ?_,
    le_trans ?_ (two_mono (by norm_num) h1 (by norm_num) h3),
    (two_mono (by linarith only [h1]) h2 (by linarith only [h3]) h4).trans ?_⟩ <;>
  norm_num [oneStep, twoStep]

/-- The weights after at least one block. -/
theorem seq_bounds_two {j : ℕ} (hj : 1 ≤ j) :
    1 / 2 ≤ siteSeq (2 / 5) (2 * (2 / 5)) j ∧ siteSeq (2 / 5) (2 * (2 / 5)) j ≤ 5722 / 10000 ∧
      486 / 1000 ≤ siteSeq (2 / 5) (2 / 5) j ∧ siteSeq (2 / 5) (2 / 5) j ≤ 1 / 2 ∧
      1 / 4 ≤ twinSeq (2 / 5) (2 * (2 / 5)) 1 j ∧ twinSeq (2 / 5) (2 * (2 / 5)) 1 j ≤ 3418 / 10000 ∧
      236 / 1000 ≤ twinSeq (2 / 5) (2 / 5) 0 j ∧ twinSeq (2 / 5) (2 / 5) 0 j ≤ 1 / 4 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [siteSeq, twinSeq, oneStep, twoStep]
  | succ j _ ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    obtain ⟨k1, k2, k3, k4⟩ := up_step h1 h2 h5 h6
    obtain ⟨l1, l2, l3, l4⟩ := low_half h3 h4 h7 h8
    obtain ⟨m1, m2, m3, m4⟩ := low_half l1 l2 l3 l4
    exact ⟨k1, k2.trans (by norm_num), m1, m2, k3, k4.trans (by norm_num), m3, m4⟩

/-- The total weights after at least two blocks. -/
private theorem seq_bounds_two' (k : ℕ) : siteSeq (2 / 5) (2 * (2 / 5)) (k + 2) ≤ 5128 / 10000 ∧
    twinSeq (2 / 5) (2 * (2 / 5)) 1 (k + 2) ≤ 26312 / 100000 := by
  obtain ⟨h1, h2, _, _, h5, h6, _, _⟩ := seq_bounds_two (Nat.le_add_left 1 k)
  obtain ⟨_, k2, _, k4⟩ := up_step h1 h2 h5 h6
  exact ⟨k2, k4⟩

/-! ## The differences -/

/-- The factor for one block, together with the change of the correction `2 a`. -/
private theorem site_factor {a z : ℝ} (h1 : 1 / 2 ≤ a) (h2 : a ≤ 5128 / 10000) (h3 : 0 ≤ z) (h4 : z ≤ 1 / 2) :
    2 / 5 * ((a + z) * (2 + a ^ 2 + z ^ 2)) * oneStep (2 / 5) (oneStep (2 / 5) a) ≤ a := by
  have h5 : 0 ≤ oneStep (2 / 5) (oneStep (2 / 5) a) := by unfold oneStep; positivity
  have h6 : (a + z) * (2 + a ^ 2 + z ^ 2) ≤ (a + 1 / 2) * (2 + a ^ 2 + (1 / 2) ^ 2) := by gcongr
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by norm_num)) h5).trans ?_
  obtain ⟨s, rfl⟩ : ∃ s, a = 1 / 2 + s := ⟨a - 1 / 2, by ring⟩
  have s0 : 0 ≤ s := by linarith only [h1]
  have s1 : s ≤ 1 / 70 := by linarith only [h2]
  have p2 : s ^ 2 ≤ 1 / 70 * s := by nlinarith only [s0, s1]
  have p : ∀ n : ℕ, s ^ (n + 2) ≤ 1 / 70 * s := fun n => by
    refine le_trans ?_ p2
    exact pow_le_pow_of_le_one s0 (by linarith only [s1]) (Nat.le_add_left 2 n)
  unfold oneStep
  nlinarith only [s0, p 0, p 1, p 2, p 3, p 4, p 5]

/-- The difference after one more block. -/
private theorem site_diff_succ (c a z : ℝ) : oneStep c (oneStep c (oneStep c a)) ^ 2 -
    oneStep c (oneStep c (oneStep c z)) ^ 2 = c ^ 3 * (oneStep c a ^ 2 - oneStep c z ^ 2) *
      ((oneStep c (oneStep c a) + oneStep c (oneStep c z)) *
        (2 + oneStep c (oneStep c a) ^ 2 + oneStep c (oneStep c z) ^ 2)) := by
  unfold oneStep
  ring

private theorem site_diff_nonneg {a z : ℝ} (h1 : 1 / 2 ≤ a) (h3 : 0 ≤ z) (h4 : z ≤ 1 / 2) :
    0 ≤ oneStep (2 / 5) a ^ 2 - oneStep (2 / 5) z ^ 2 := by
  have h := one_mono h3 (h4.trans h1)
  have h0 : 0 ≤ oneStep (2 / 5) z := by unfold oneStep; positivity
  exact sub_nonneg.2 (pow_le_pow_left₀ h0 h 2)

/-- The bound with the correction `2 a`, where `a` is the total weight after the next block. -/
private theorem site_diff_two_aux (k : ℕ) :
    (oneStep (2 / 5) (siteSeq (2 / 5) (2 * (2 / 5)) (k + 1)) ^ 2 -
      oneStep (2 / 5) (siteSeq (2 / 5) (2 / 5) (k + 1)) ^ 2) * siteSeq (2 / 5) (2 * (2 / 5)) (k + 2) ≤
      3 / 4 * (2 / 5) ^ (2 * (k + 2)) := by
  induction k with
  | zero => norm_num [siteSeq, oneStep]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, _⟩ := seq_bounds_two (Nat.le_add_left 1 k)
    obtain ⟨k1, _, k3, k4, _⟩ := seq_bounds_two (Nat.le_add_left 1 (k + 1))
    have hD := site_diff_nonneg h1 (by linarith only [h3]) h4
    have hf := site_factor k1 (seq_bounds_two' k).1 (by linarith only [k3]) k4
    have e := site_diff_succ (2 / 5) (siteSeq (2 / 5) (2 * (2 / 5)) (k + 1)) (siteSeq (2 / 5) (2 / 5) (k + 1))
    change (oneStep (2 / 5) (oneStep (2 / 5) (oneStep (2 / 5) (siteSeq (2 / 5) (2 * (2 / 5)) (k + 1)))) ^ 2 -
      oneStep (2 / 5) (oneStep (2 / 5) (oneStep (2 / 5) (siteSeq (2 / 5) (2 / 5) (k + 1)))) ^ 2) *
      oneStep (2 / 5) (oneStep (2 / 5) (siteSeq (2 / 5) (2 * (2 / 5)) (k + 2))) ≤ _
    rw [e]
    change (2 / 5) ^ 3 * _ * ((siteSeq (2 / 5) (2 * (2 / 5)) (k + 2) + siteSeq (2 / 5) (2 / 5) (k + 2)) *
      (2 + siteSeq (2 / 5) (2 * (2 / 5)) (k + 2) ^ 2 + siteSeq (2 / 5) (2 / 5) (k + 2) ^ 2)) * _ ≤ _
    have e2 : ((2 / 5 : ℝ)) ^ (2 * (k + 1 + 2)) = (2 / 5) ^ 2 * (2 / 5) ^ (2 * (k + 2)) := by ring
    rw [e2]
    have h5 := mul_le_mul_of_nonneg_left hf hD
    linarith only [h5, ih]

/-- **One gate of the first layer.** -/
theorem site_diff_two (j : ℕ) :
    oneStep (2 / 5) (siteSeq (2 / 5) (2 * (2 / 5)) j) ^ 2 - oneStep (2 / 5) (siteSeq (2 / 5) (2 / 5) j) ^ 2 ≤
      3 / 2 * (2 / 5) ^ (2 * (j + 1)) := by
  rcases j with - | k
  · norm_num [siteSeq, oneStep]
  · obtain ⟨h1, _, h3, h4, _⟩ := seq_bounds_two (Nat.le_add_left 1 k)
    obtain ⟨k1, _⟩ := seq_bounds_two (Nat.le_add_left 1 (k + 1))
    have hD := site_diff_nonneg h1 (by linarith only [h3]) h4
    have h5 := mul_le_mul_of_nonneg_left k1 hD
    linarith only [h5, site_diff_two_aux k]

/-- The step of `twin_diff_two`: `a`, `z`, `A`, `B` are the weights before the last block, and `D`, `F` the two
differences one block earlier. -/
private theorem twin_step {a z A B D F U : ℝ} (hU : 0 ≤ U) (h1 : 1 / 2 ≤ a) (h2 : a ≤ 5128 / 10000)
    (h3 : 486 / 1000 ≤ z) (h4 : z ≤ 1 / 2) (h5 : 1 / 4 ≤ A) (h6 : A ≤ 26312 / 100000) (h7 : 236 / 1000 ≤ B)
    (h8 : B ≤ 1 / 4) (ha : a - z = 2 / 5 * D) (hA : A - B = 4 / 25 * (2 * D + F)) (hD : D ≤ 3 / 2 * U)
    (hF : F ≤ 41 / 50 * U) : twoStep (2 / 5) a A ^ 2 - twoStep (2 / 5) z B ^ 2 ≤ 41 / 50 * (4 / 25 * U) := by
  have e1 : (a - z) * (a + z) ≤ 3 / 5 * U * (10128 / 10000) :=
    mul_le_mul (by linarith only [ha, hD]) (by linarith only [h2, h4]) (by linarith only [h1, h3])
      (by linarith only [hU])
  have e2 : (A - B) * (A + B) ≤ 4 / 25 * (191 / 50) * U * (51312 / 100000) :=
    mul_le_mul (by linarith only [hA, hD, hF]) (by linarith only [h6, h8]) (by linarith only [h5, h7])
      (by linarith only [hU])
  have e3 : twoStep (2 / 5) a A ≤ 2555 / 10000 :=
    (two_mono (by linarith only [h1]) h2 (by linarith only [h5]) h6).trans (by norm_num [twoStep])
  have e4 : twoStep (2 / 5) z B ≤ 1 / 4 := (low_half h3 h4 h7 h8).2.2.2
  have e5 : 0 ≤ twoStep (2 / 5) a A + twoStep (2 / 5) z B := by unfold twoStep; positivity
  have e6 : twoStep (2 / 5) a A - twoStep (2 / 5) z B =
      4 / 25 * (2 * ((a - z) * (a + z)) + (A - B) * (A + B)) := by unfold twoStep; ring
  have e7 : (twoStep (2 / 5) a A - twoStep (2 / 5) z B) * (twoStep (2 / 5) a A + twoStep (2 / 5) z B) ≤
      2447 / 10000 * U * (5055 / 10000) :=
    mul_le_mul (by linarith only [e1, e2, e6, hU]) (by linarith only [e3, e4]) e5 (by linarith only [hU])
  linarith only [e7, hU]

/-- **One gate of the first layer in both columns.** -/
theorem twin_diff_two {j : ℕ} (hj : 1 ≤ j) :
    twoStep (2 / 5) (siteSeq (2 / 5) (2 * (2 / 5)) j) (twinSeq (2 / 5) (2 * (2 / 5)) 1 j) ^ 2 -
      twoStep (2 / 5) (siteSeq (2 / 5) (2 / 5) j) (twinSeq (2 / 5) (2 / 5) 0 j) ^ 2 ≤
        41 / 50 * (2 / 5) ^ (2 * (j + 1)) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [siteSeq, twinSeq, oneStep, twoStep]
  | succ j hj ih =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
    obtain ⟨h1, _, h3, h4, h5, _, h7, h8⟩ := seq_bounds_two (Nat.le_add_left 1 (k + 1))
    obtain ⟨h2, h6⟩ := seq_bounds_two' k
    have e2 : ((2 / 5 : ℝ)) ^ (2 * (k + 1 + 1 + 1)) = 4 / 25 * (2 / 5) ^ (2 * (k + 1 + 1)) := by ring
    rw [e2]
    refine twin_step (by positivity) h1 h2 h3 h4 h5 h6 h7 h8 ?_ ?_ (site_diff_two (k + 1)) ih
    · simp only [siteSeq]
      unfold oneStep
      ring
    · simp only [twinSeq]
      unfold twoStep
      ring

/-! ## All inequalities -/

private theorem base_two : BaseNum (2 / 5) (7 / 8 * (2 / 5) ^ 2) where
  c_pos := by norm_num
  c_le := le_rfl
  pair := by norm_num [oneStep]
  site := by norm_num [siteSeq, oneStep]
  line := by norm_num [oneStep]
  lines := by norm_num
  open_pair := by norm_num [oneStep]
  open_none := by norm_num [oneStep]

/-- The inequalities for a further block, in real variables. -/
private theorem step_two {a z U : ℝ} (hU : 0 ≤ U) (h1 : 1 / 2 ≤ a) (h2 : a ≤ 5722 / 10000) (h3 : 486 / 1000 ≤ z)
    (h4 : z ≤ 1 / 2) (hd : a - z ≤ 3 / 5 * U)
    (hD : oneStep (2 / 5) a ^ 2 - oneStep (2 / 5) z ^ 2 ≤ 3 / 2 * (4 / 25 * U)) :
    StepNum (2 / 5) a z (7 / 8 * U) (7 / 8 * (4 / 25 * U)) (23 / 10 * (4 / 25 * U)) := by
  obtain ⟨t1, t2, -, -⟩ := up_half h1 h2 le_rfl (by norm_num)
  obtain ⟨z1, z2, -, -⟩ := low_half h3 h4 (by norm_num) le_rfl
  have a2 : a ^ 2 ≤ (5722 / 10000) ^ 2 := pow_le_pow_left₀ (by linarith only [h1]) h2 2
  have T2 : oneStep (2 / 5) a ^ 2 ≤ (531 / 1000) ^ 2 := pow_le_pow_left₀ (by linarith only [t1]) t2 2
  have T3 : oneStep (2 / 5) a ^ 3 ≤ (531 / 1000) ^ 3 := pow_le_pow_left₀ (by linarith only [t1]) t2 3
  have Z2 : oneStep (2 / 5) z ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by linarith only [z1]) z2 2
  have hT : oneStep (2 / 5) a = 2 / 5 * (1 + a ^ 2) := rfl
  have hD0 := site_diff_nonneg h1 (by linarith only [h3]) h4
  have hW : 0 ≤ 4 / 25 * U := by linarith only [hU]
  refine ⟨by norm_num, le_rfl, by linarith only [h3], h4.trans h1, ?_, ?_, ?_, by linarith only [hU], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [a2]
  · linarith only [a2, hT]
  · linarith only [T2]
  · linarith only [hD, hU]
  · have e1 : (oneStep (2 / 5) a ^ 2 - oneStep (2 / 5) z ^ 2) * oneStep (2 / 5) a ≤
        3 / 2 * (4 / 25 * U) * (531 / 1000) :=
      mul_le_mul hD t2 (by linarith only [t1]) (by linarith only [hU])
    have e2 : (a - z) * (a + z) ≤ 3 / 5 * U * (10722 / 10000) :=
      mul_le_mul hd (by linarith only [h2, h4]) (by linarith only [h1, h3]) (by linarith only [hU])
    have e3 : oneStep (2 / 5) z ^ 2 * (a ^ 2 - z ^ 2) ≤ (1 / 2) ^ 2 * (3 / 5 * U * (10722 / 10000)) :=
      mul_le_mul Z2 (by linarith only [e2]) (by nlinarith only [h1, h3, h4]) (by norm_num)
    linarith only [e1, e3, hU]
  · linarith only [hU]
  · obtain ⟨s1, s2, -, -⟩ := up_half t1 (t2.trans (by norm_num)) le_rfl (by norm_num)
    obtain ⟨-, s4, -, -⟩ := low_half z1 z2 (by norm_num) le_rfl
    have e0 : oneStep (2 / 5) (oneStep (2 / 5) a) - oneStep (2 / 5) (oneStep (2 / 5) z) =
        2 / 5 * (oneStep (2 / 5) a ^ 2 - oneStep (2 / 5) z ^ 2) := by unfold oneStep; ring
    have e1 : (oneStep (2 / 5) (oneStep (2 / 5) a) - oneStep (2 / 5) (oneStep (2 / 5) z)) *
        (oneStep (2 / 5) (oneStep (2 / 5) a) + oneStep (2 / 5) (oneStep (2 / 5) z)) ≤
          3 / 5 * (4 / 25 * U) * (1031 / 1000) :=
      mul_le_mul (by linarith only [e0, hD]) (by linarith only [s2, s4]) (by unfold oneStep; positivity)
        (by linarith only [hU])
    linarith only [e1, hU]
  · have e1 : (oneStep (2 / 5) a ^ 2 - oneStep (2 / 5) z ^ 2) * (oneStep (2 / 5) a ^ 2 + oneStep (2 / 5) z ^ 2) ≤
        3 / 2 * (4 / 25 * U) * ((531 / 1000) ^ 2 + (1 / 2) ^ 2) :=
      mul_le_mul hD (add_le_add T2 Z2) (by positivity) (by linarith only [hU])
    linarith only [e1, hU]
  · linarith only [mul_le_mul_of_nonneg_right T3 hW, hU]
  · linarith only [mul_le_mul_of_nonneg_right a2 hW, hU]
  · linarith only [mul_le_mul_of_nonneg_right T2 hW, hU]
  · linarith only [mul_le_mul_of_nonneg_right T2 hW, hU]

/-- The inequalities for the last block, in real variables. -/
private theorem period_two {a z A B U : ℝ} (hU : 0 ≤ U) (h1 : 1 / 2 ≤ a) (h2 : a ≤ 5722 / 10000)
    (h3 : 486 / 1000 ≤ z) (h4 : z ≤ 1 / 2) (h5 : 1 / 4 ≤ A) (h7 : 236 / 1000 ≤ B) (h8 : B ≤ 1 / 4)
    (hD : oneStep (2 / 5) a ^ 2 - oneStep (2 / 5) z ^ 2 ≤ 3 / 2 * (4 / 25 * U))
    (hE : twoStep (2 / 5) a A ^ 2 - twoStep (2 / 5) z B ^ 2 ≤ 41 / 50 * (4 / 25 * U)) :
    PeriodNum (2 / 5) a z A B (7 / 8 * U) (23 / 10 * (4 / 25 * U)) (4 / 25 * U) (41 / 50 * (4 / 25 * U)) := by
  obtain ⟨-, -, g1, g2⟩ := low_half h3 h4 h7 h8
  have a2 : a ^ 2 ≤ (5722 / 10000) ^ 2 := pow_le_pow_left₀ (by linarith only [h1]) h2 2
  have G2 : twoStep (2 / 5) z B ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (by linarith only [g1]) g2 2
  refine ⟨by linarith only [h7], h8.trans h5, by linarith only [hU], hE, ?_, by linarith only [hU],
    by linarith only [hU], by linarith only [hU, hD, hE], by linarith only [hU], by linarith only [hU]⟩
  have e1 : max (a ^ 2) ((2 / 5) ^ 2 * (1 + 3 * a ^ 2)) ≤ 33 / 100 :=
    max_le (by linarith only [a2]) (by linarith only [a2])
  have e2 : (twoStep (2 / 5) a A ^ 2 - twoStep (2 / 5) z B ^ 2) * max (a ^ 2) ((2 / 5) ^ 2 * (1 + 3 * a ^ 2)) ≤
      41 / 50 * (4 / 25 * U) * (33 / 100) :=
    mul_le_mul hE e1 (le_max_of_le_left (sq_nonneg a)) (by linarith only [hU])
  have e3 := mul_le_mul_of_nonneg_right G2 (by linarith only [hU] : 0 ≤ 7 / 8 * U)
  linarith only [e2, e3, hU]

/-- **All inequalities for qubits.** -/
theorem numbers_two : Numbers (2 / 5) (2 / 5) (7 / 8) (23 / 10) (41 / 50) := by
  have e : ∀ j : ℕ, ((2 / 5 : ℝ)) ^ (2 * (j + 1)) = 4 / 25 * (2 / 5) ^ (2 * j) := fun j => by ring
  refine ⟨base_two, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := seq_bounds_two hj
    have hD := site_diff_two j
    rw [e] at hD ⊢
    refine step_two (by positivity) h1 h2 h3 h4 ?_ hD
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
    have hd : siteSeq (2 / 5) (2 * (2 / 5)) (k + 1) - siteSeq (2 / 5) (2 / 5) (k + 1) =
        2 / 5 * (oneStep (2 / 5) (siteSeq (2 / 5) (2 * (2 / 5)) k) ^ 2 -
          oneStep (2 / 5) (siteSeq (2 / 5) (2 / 5) k) ^ 2) := by
      simp only [siteSeq]
      unfold oneStep
      ring
    linarith only [hd, site_diff_two k]
  · obtain ⟨h1, h2, h3, h4, h5, -, h7, h8⟩ := seq_bounds_two hj
    have hD := site_diff_two j
    have hE := twin_diff_two hj
    rw [e] at hD hE ⊢
    exact period_two (by positivity) h1 h2 h3 h4 h5 h7 h8 hD hE

end StrongDesign.GridAdditive.Strip

end
