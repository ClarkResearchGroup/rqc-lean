import Designs.TwoCopies.ConflictCounts.BlockCriterionStatement
import Designs.TwoCopies.Criteria.InfluenceDecay

/-!
# The tail lemma for independent blocks of the voter model

A conflict of the biased voter model at the set `D` costs `1 / g |D|`, with `g ≥ 1`, and `G = ∑_{0<k<n} 1/g(k)`.

## Main results

* `mean_concat_notAbs_le_charge`: if `R` of the independent blocks have `E min(1, minCharge) ≥ β` from every
  nontrivial set, then from one site the probability of not being absorbed after all blocks is at most
  `exp(G/2 - β R/9)`.

The proof uses an explicit function `W ≥ 1` of the size of the set, equal to `0` at the absorbed sets. A conflict at `D`
decreases its expectation by the factor `exp(-1/(8 g |D|))`, so a block decreases it by `exp(-minCharge/8)`, and
`W ≤ exp(G/2)` at one site.
-/

open Finset

noncomputable section

namespace StrongDesign

open Coins

variable {n : ℕ} {q : ℕ} {g : ℕ → ℝ}

/-! ## The supermartingale -/

private theorem exp_mul_le_chord {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (t : ℝ) :
    Real.exp (α * t) ≤ 1 - α + α * Real.exp t := by
  have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t) (sub_nonneg.2 h1) h0 (by ring)
  simpa using this

private theorem two_point_bound {p y w : ℝ} (hp : 4 / 5 ≤ p) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (hw0 : 0 ≤ w)
    (hw : w ≤ 1 / 8) : p * Real.exp (-y / 2 - w) + (1 - p) * Real.exp (y + w) ≤ 1 := by
  have hle : Real.exp (-y / 2 - w) ≤ Real.exp (y + w) := Real.exp_le_exp.2 (by linarith only [hy0, hw0])
  have h45 : p * Real.exp (-y / 2 - w) + (1 - p) * Real.exp (y + w) ≤
      4 / 5 * Real.exp (-y / 2 - w) + 1 / 5 * Real.exp (y + w) := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hle)]
  refine h45.trans ?_
  set α := 2 * y with hα
  set γ := 8 * w with hγ
  have hα0 : 0 ≤ α := by linarith only [hα, hy0]
  have hα1 : α ≤ 1 := by linarith only [hα, hy]
  have hγ0 : 0 ≤ γ := by linarith only [hγ, hw0]
  have hγ1 : γ ≤ 1 := by linarith only [hγ, hw]
  have low : ∀ x : ℝ, 0 ≤ x → 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    intro x hx
    have := Real.sum_le_exp_of_nonneg hx 4
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have up : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96 := by
    intro x hx hx1
    have := Real.exp_bound' hx hx1 (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith only [this]
  have neg : ∀ x c : ℝ, 0 ≤ x → 0 ≤ c → 1 ≤ c * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) → Real.exp (-x) ≤ c := by
    intro x c hx hc h
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
    exact h.trans (mul_le_mul_of_nonneg_left (low x hx) hc)
  have e1 : Real.exp (-(1 / 4)) ≤ 0.779 := neg _ _ (by norm_num) (by norm_num) (by norm_num)
  have e2 : Real.exp (-(1 / 8)) ≤ 0.883 := neg _ _ (by norm_num) (by norm_num) (by norm_num)
  have e3 : Real.exp (1 / 2) ≤ 1.65 := (up _ (by norm_num) (by norm_num)).trans (by norm_num)
  have e4 : Real.exp (1 / 8) ≤ 1.134 := (up _ (by norm_num) (by norm_num)).trans (by norm_num)
  have chord : ∀ a t c : ℝ, 0 ≤ a → a ≤ 1 → Real.exp t ≤ c → Real.exp (a * t) ≤ 1 - a + a * c := by
    intro a t c ha ha1 h
    exact (exp_mul_le_chord ha ha1 t).trans (by linarith only [mul_le_mul_of_nonneg_left h ha])
  have A : Real.exp (-y / 2 - w) ≤ (1 - α + α * 0.779) * (1 - γ + γ * 0.883) := by
    have : -y / 2 - w = α * (-(1 / 4)) + γ * (-(1 / 8)) := by rw [hα, hγ]; ring
    rw [this, Real.exp_add]
    exact mul_le_mul (chord _ _ _ hα0 hα1 e1) (chord _ _ _ hγ0 hγ1 e2) (Real.exp_pos _).le
      (by linarith only [hα1])
  have B : Real.exp (y + w) ≤ (1 - α + α * 1.65) * (1 - γ + γ * 1.134) := by
    have : y + w = α * (1 / 2) + γ * (1 / 8) := by rw [hα, hγ]; ring
    rw [this, Real.exp_add]
    exact mul_le_mul (chord _ _ _ hα0 hα1 e3) (chord _ _ _ hγ0 hγ1 e4) (Real.exp_pos _).le
      (by linarith only [hα0])
  nlinarith only [A, B, hα0, hα1, hγ0, hγ1, mul_nonneg hα0 (sub_nonneg.2 hγ1), mul_nonneg hγ0 (sub_nonneg.2 hα1),
    mul_nonneg hα0 hγ0]

/-- The exponents of the supermartingale, `a_k = a_{k-1}/2 + 1/(4 g k)`. -/
private def slope (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => slope g k / 2 + 2 * (1 / (8 * g (k + 1)))

/-- The supermartingale `h k = exp (∑_{k ≤ j < n} a_j)`. -/
private def weight (g : ℕ → ℝ) (n k : ℕ) : ℝ := Real.exp (∑ j ∈ Finset.Ico k n, slope g j)

variable (hg : ∀ k, 1 ≤ k → k < n → 1 ≤ g k)
include hg

private theorem step_size {k : ℕ} (h1 : 1 ≤ k) (hk : k < n) : 0 ≤ 1 / (8 * g k) ∧ 1 / (8 * g k) ≤ 1 / 8 := by
  have := hg k h1 hk
  refine ⟨div_nonneg zero_le_one (by linarith only [this]), ?_⟩
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [this])

private theorem slope_mem {k : ℕ} (hk : k < n) : 0 ≤ slope g k ∧ slope g k ≤ 1 / 2 := by
  induction k with
  | zero => norm_num [slope]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    obtain ⟨w0, w1⟩ := step_size hg (k := k + 1) (by omega) hk
    simp only [slope]
    exact ⟨by linarith only [h0, w0], by linarith only [h1, w1]⟩

private theorem weight_step {p : ℝ} (hp : 4 / 5 ≤ p) {k : ℕ} (hk : k + 1 < n) :
    Real.exp (1 / g (k + 1) / 8) * (p * weight g n (k + 2) + (1 - p) * weight g n k) ≤ weight g n (k + 1) := by
  have e1 : weight g n k = Real.exp (slope g k) * weight g n (k + 1) := by
    rw [weight, weight, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < n), Real.exp_add]
  have e2 : weight g n (k + 2) = Real.exp (-slope g (k + 1)) * weight g n (k + 1) := by
    rw [weight, weight, Finset.sum_eq_sum_Ico_succ_bot hk, Real.exp_add, ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]
  obtain ⟨y0, y1⟩ := slope_mem hg (k := k) (by omega)
  obtain ⟨w0, w1⟩ := step_size hg (k := k + 1) (by omega) hk
  have hc : 1 / g (k + 1) / 8 = 1 / (8 * g (k + 1)) := by rw [div_div, mul_comm]
  have hs : slope g (k + 1) = slope g k / 2 + 2 * (1 / (8 * g (k + 1))) := rfl
  rw [e1, e2, hc, hs]
  set w := 1 / (8 * g (k + 1))
  set y := slope g k
  have key := two_point_bound hp y0 y1 w0 w1
  have a1 : Real.exp (-y / 2 - w) = Real.exp w * Real.exp (-(y / 2 + 2 * w)) := by
    rw [← Real.exp_add]; congr 1; ring
  have a2 : Real.exp (y + w) = Real.exp w * Real.exp y := by rw [← Real.exp_add, add_comm]
  rw [a1, a2] at key
  have := mul_le_mul_of_nonneg_right key (show 0 ≤ weight g n (k + 1) from (Real.exp_pos _).le)
  rw [one_mul] at this
  refine le_trans (le_of_eq ?_) this
  ring

private theorem one_le_weight (k : ℕ) : 1 ≤ weight g n k :=
  Real.one_le_exp (Finset.sum_nonneg fun _ hj => (slope_mem hg (Finset.mem_Ico.1 hj).2).1)

private theorem weight_one_le (hn : 1 ≤ n) :
    weight g n 1 ≤ Real.exp ((∑ k ∈ Finset.Ico 1 n, 1 / g k) / 2) := by
  have inv : ∀ m, ∑ j ∈ Finset.range (m + 1), slope g j + slope g m =
      4 * ∑ j ∈ Finset.range m, 1 / (8 * g (1 + j)) := by
    intro m
    induction m with
    | zero => simp [slope]
    | succ m ih =>
      have hs : slope g (m + 1) = slope g m / 2 + 2 * (1 / (8 * g (1 + m))) := by
        rw [add_comm 1 m]; rfl
      rw [Finset.sum_range_succ (fun j => slope g j) (m + 1),
        Finset.sum_range_succ (fun j => 1 / (8 * g (1 + j))) m]
      linarith only [ih, hs]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : ∑ j ∈ Finset.Ico 1 (m + 1), slope g j = ∑ j ∈ Finset.range (m + 1), slope g j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]
    simp [slope]
  have h2 : 4 * ∑ j ∈ Finset.range m, 1 / (8 * g (1 + j)) = (∑ k ∈ Finset.Ico 1 (m + 1), 1 / g k) / 2 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine Real.exp_le_exp.2 ?_
  have := inv m
  have := (slope_mem hg (k := m) (by omega)).1
  linarith only [h1, h2, inv m, this]

private theorem minCharge_nonneg (S : List (Edge n)) (D : Finset (Fin n)) : 0 ≤ minCharge g S D := by
  induction S generalizing D with
  | nil => exact le_rfl
  | cons e S ih =>
    simp only [minCharge]
    split_ifs with hd
    · have hD : 1 ≤ D.card ∧ D.card < n := by
        refine ⟨Finset.card_pos.2 ?_, ?_⟩
        · rcases hd with ⟨a, _⟩ | ⟨_, b⟩
          exacts [⟨_, a⟩, ⟨_, b⟩]
        · have : ∃ x, x ∉ D := by
            rcases hd with ⟨_, b⟩ | ⟨a, _⟩
            exacts [⟨_, b⟩, ⟨_, a⟩]
          obtain ⟨x, hx⟩ := this
          simpa using Finset.card_lt_univ_of_notMem hx
      have := hg _ hD.1 hD.2
      exact add_nonneg (div_nonneg zero_le_one (by linarith only [this])) (le_min (ih _) (ih _))
    · exact ih D

/-- The supermartingale, set to `0` at the absorbed sets. -/
private def alive (g : ℕ → ℝ) (D : Finset (Fin n)) : ℝ := notAbs D * weight g n D.card

omit hg in
private theorem notAbs_bounds (D : Finset (Fin n)) : 0 ≤ notAbs D ∧ notAbs D ≤ 1 := by
  unfold notAbs; split_ifs <;> norm_num

omit hg in
private theorem alive_nonneg (D : Finset (Fin n)) : 0 ≤ alive g D :=
  mul_nonneg (notAbs_bounds D).1 (Real.exp_pos _).le

omit hg in
private theorem alive_le (D : Finset (Fin n)) : alive g D ≤ weight g n D.card :=
  mul_le_of_le_one_left (Real.exp_pos _).le (notAbs_bounds D).2

private theorem ex_alive_le (hq : 2 ≤ q) (S : List (Edge n)) (D : Finset (Fin n)) :
    ex q S D (alive g) ≤ Real.exp (-(minCharge g S D / 8)) * alive g D := by
  induction S generalizing D with
  | nil => simp [minCharge]
  | cons e S ih =>
    rw [ex_cons]
    by_cases hd : IsConflict D e
    · have hne : e.1.1 ≠ e.1.2 := by
        intro h
        have hd' : (e.1.1 ∈ D ∧ e.1.2 ∉ D) ∨ (e.1.1 ∉ D ∧ e.1.2 ∈ D) := hd
        rw [h] at hd'
        rcases hd' with ⟨a, b⟩ | ⟨a, b⟩
        exacts [b a, a b]
      have cards : ∃ k, D.card = k + 1 ∧ k + 1 < n ∧ (step D e true).card = k + 2 ∧
          (step D e false).card = k := by
        have main : ∀ a b : Fin n, a ≠ b → a ∈ D → b ∉ D → ∃ k, D.card = k + 1 ∧ k + 1 < n ∧
            (insert a (insert b D)).card = k + 2 ∧ ((D.erase a).erase b).card = k := by
          intro a b _ ha hb
          have h1 : 0 < D.card := Finset.card_pos.2 ⟨a, ha⟩
          have h2 : (insert b D).card = D.card + 1 := Finset.card_insert_of_notMem hb
          have h3 : (insert b D).card ≤ n := by simpa using Finset.card_le_univ (insert b D)
          refine ⟨D.card - 1, by omega, by omega, ?_, ?_⟩
          · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)]; omega
          · rw [Finset.erase_eq_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem ha]
        rw [step_true hd, step_false hd]
        have hd' : (e.1.1 ∈ D ∧ e.1.2 ∉ D) ∨ (e.1.1 ∉ D ∧ e.1.2 ∈ D) := hd
        rcases hd' with ⟨a, b⟩ | ⟨a, b⟩
        · exact main _ _ hne a b
        · rw [Finset.insert_comm, Finset.erase_right_comm]
          exact main _ _ hne.symm b a
      obtain ⟨k, hk, hkn, ht, hf⟩ := cards
      have hp : 4 / 5 ≤ coefP q := by
        have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
        unfold coefP
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith only [h2]
      have hstep := weight_step hg hp hkn
      have hD : alive g D = weight g n (k + 1) := by
        have : ¬ Absorbed D := fun h => not_isConflict_of_absorbed h e hd
        rw [alive, notAbs, ite_eq_right this, one_mul, hk]
      set m := min (minCharge g S (step D e true)) (minCharge g S (step D e false)) with hm
      have hcost : minCharge g (e :: S) D = 1 / g (k + 1) + m := by
        simp only [minCharge, ite_eq_left hd, hk]
        rw [hm, step_true hd, step_false hd]
      have hb : ∀ β, m ≤ minCharge g S (step D e β) →
          ex q S (step D e β) (alive g) ≤ Real.exp (-(m / 8)) * weight g n (step D e β).card := by
        intro β hβ
        refine (ih _).trans (mul_le_mul (Real.exp_le_exp.2 ?_) (alive_le _) (alive_nonneg _) (Real.exp_pos _).le)
        linarith only [hβ]
      have h1 := hb true (min_le_left _ _)
      have h2 := hb false (min_le_right _ _)
      rw [ht] at h1
      rw [hf] at h2
      refine (add_le_add (mul_le_mul_of_nonneg_left h1 (coefP_nonneg q))
        (mul_le_mul_of_nonneg_left h2 (one_sub_coefP_nonneg q))).trans ?_
      have e1 : Real.exp (-(minCharge g (e :: S) D / 8)) =
          Real.exp (-(m / 8)) * Real.exp (-(1 / g (k + 1) / 8)) := by
        rw [hcost, ← Real.exp_add]; congr 1; ring
      have h3 : coefP q * weight g n (k + 2) + (1 - coefP q) * weight g n k ≤
          Real.exp (-(1 / g (k + 1) / 8)) * weight g n (k + 1) := by
        rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]
        exact hstep
      rw [e1, hD, mul_assoc]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
      ring
    · rw [step_of_not_conflict hd, step_of_not_conflict hd]
      simp only [minCharge, ite_eq_right hd]
      refine le_trans (le_of_eq ?_) (ih D)
      ring

/-! ## The blocks -/

/-- A block that charges at least `β` contracts the supermartingale by `exp(-(1 - exp(-1/8)) β)`. -/
private theorem block_alive_le (hq : 2 ≤ q) {β : ℝ} (B : RandomSchedule n)
    (hB : ∀ A : Finset (Fin n), ¬ Absorbed A → β ≤ B.mean (fun S => min 1 (minCharge g S A)))
    (D : Finset (Fin n)) :
    B.mean (fun S => ex q S D (alive g)) ≤ Real.exp (-((1 - Real.exp (-(1 / 8))) * β)) * alive g D := by
  set t := 1 - Real.exp (-(1 / 8)) with ht
  have ht0 : 0 ≤ t := by
    have : Real.exp (-(1 / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith only [ht, this]
  have hS : ∀ S : List (Edge n), ex q S D (alive g) ≤ alive g D * (1 - t * min 1 (minCharge g S D)) := by
    intro S
    refine (ex_alive_le hg hq S D).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (alive_nonneg D)
    have hm0 : 0 ≤ min 1 (minCharge g S D) := le_min zero_le_one (minCharge_nonneg hg S D)
    have h1 := exp_mul_le_chord hm0 (min_le_left _ _) (-(1 / 8))
    have h2 : Real.exp (-(minCharge g S D / 8)) ≤ Real.exp (min 1 (minCharge g S D) * -(1 / 8)) :=
      Real.exp_le_exp.2 (by linarith only [min_le_right 1 (minCharge g S D)])
    refine h2.trans (h1.trans (le_of_eq ?_))
    rw [ht]; ring
  refine (B.mean_mono hS).trans ?_
  rw [B.mean_const_mul, B.mean_sub, B.mean_const, B.mean_const_mul, mul_comm]
  by_cases hD : Absorbed D
  · simp [alive, notAbs, hD]
  refine mul_le_mul_of_nonneg_right ?_ (alive_nonneg D)
  have h3 := mul_le_mul_of_nonneg_left (hB D hD) ht0
  have h4 := Real.add_one_le_exp (-(t * β))
  linarith only [h3, h4]

private theorem concat_alive_le (hq : 2 ≤ q) {β : ℝ} (Bs : List (RandomSchedule n)) (D : Finset (Fin n)) :
    (RandomSchedule.concat Bs).mean (fun S => ex q S D (alive g)) ≤
      Real.exp (-((1 - Real.exp (-(1 / 8))) * β)) ^ countBlocks (fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
        β ≤ B.mean (fun S => min 1 (minCharge g S A))) Bs * alive g D := by
  classical
  set P : RandomSchedule n → Prop := fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
    β ≤ B.mean (fun S => min 1 (minCharge g S A)) with hP
  set κ := Real.exp (-((1 - Real.exp (-(1 / 8))) * β))
  have hκ : 0 ≤ κ := (Real.exp_pos _).le
  induction Bs generalizing D with
  | nil => simp [countBlocks, RandomSchedule.mean_concat_nil]
  | cons B Bs ih =>
    have h1 : (RandomSchedule.concat (B :: Bs)).mean (fun S => ex q S D (alive g)) ≤
        κ ^ countBlocks P Bs * B.mean (fun S => ex q S D (alive g)) := by
      rw [RandomSchedule.mean_concat_cons, ← RandomSchedule.mean_const_mul]
      refine B.mean_mono fun S => ?_
      simp only [ex_append]
      rw [← ex_mean, ← ex_smul]
      exact ex_mono q _ _ fun D => ih D
    refine h1.trans ?_
    by_cases hB : P B
    · have : countBlocks P (B :: Bs) = countBlocks P Bs + 1 := by simp [countBlocks, hB]
      rw [this, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (block_alive_le hg hq B hB D) (pow_nonneg hκ _)
    · have : countBlocks P (B :: Bs) = countBlocks P Bs := by simp [countBlocks, hB]
      rw [this]
      refine mul_le_mul_of_nonneg_left ((B.mean_mono fun S => ?_).trans_eq (B.mean_const _)) (pow_nonneg hκ _)
      refine (ex_alive_le hg hq S D).trans (mul_le_of_le_one_left (alive_nonneg D) (Real.exp_le_one_iff.2 ?_))
      linarith only [minCharge_nonneg hg S D]

/-- **The tail lemma.** If `R` blocks charge at least `β` from every nontrivial set, then from one site the
probability of not being absorbed is at most `exp(G/2 - β R/9)`. -/
theorem mean_concat_notAbs_le_charge (hq : 2 ≤ q) (hn : 2 ≤ n) {β : ℝ} (hβ : 0 ≤ β)
    (Bs : List (RandomSchedule n)) (R : ℕ)
    (hR : R ≤ countBlocks
      (fun B => ∀ A : Finset (Fin n), ¬ Absorbed A → β ≤ B.mean (fun S => min 1 (minCharge g S A))) Bs)
    (y : Fin n) :
    (RandomSchedule.concat Bs).mean (fun S => Coins.ex q S {y} Coins.notAbs) ≤
      Real.exp ((∑ k ∈ Finset.Ico 1 n, 1 / g k) / 2 - β * R / 9) := by
  have h1 : (RandomSchedule.concat Bs).mean (fun S => ex q S {y} notAbs) ≤
      (RandomSchedule.concat Bs).mean (fun S => ex q S {y} (alive g)) :=
    RandomSchedule.mean_mono _ fun S => ex_mono q S _ fun D =>
      le_mul_of_one_le_right (notAbs_bounds D).1 (one_le_weight hg D.card)
  have hy : alive g ({y} : Finset (Fin n)) ≤ Real.exp ((∑ k ∈ Finset.Ico 1 n, 1 / g k) / 2) := by
    refine (alive_le _).trans ?_
    rw [Finset.card_singleton]
    exact weight_one_le hg (by omega)
  -- `1 - exp(-1/8) ≥ 1/9`
  have ht : 1 / 9 ≤ 1 - Real.exp (-(1 / 8)) := by
    have h2 : Real.exp (-(1 / 8)) ≤ 8 / 9 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 / 8 : ℝ)
      linarith only [this]
    linarith only [h2]
  refine h1.trans ((concat_alive_le hg hq (β := β) Bs {y}).trans ?_)
  have e : Real.exp ((∑ k ∈ Finset.Ico 1 n, 1 / g k) / 2 - β * R / 9) =
      Real.exp (-(β * R / 9)) * Real.exp ((∑ k ∈ Finset.Ico 1 n, 1 / g k) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  refine mul_le_mul ?_ hy (alive_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h3 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hR) hβ
  have h4 := mul_le_mul_of_nonneg_right ht (mul_nonneg hβ (Nat.cast_nonneg R))
  have h5 := mul_le_mul_of_nonneg_left h3 (le_trans (by norm_num) ht)
  linarith only [h4, h5]

end StrongDesign
