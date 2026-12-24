import StrongDesign.BlockStatement
import StrongDesign.Core.Basic

/-!
# The tail lemma for independent blocks of the voter model

A conflict of the biased voter model at the set `D` costs `1 / g |D|`, with `g ≥ 1`, and `G = ∑_{0<k<n} 1/g(k)`.

## Main results

* `mean_concat_notAbs_le_charge`: if `R` of the independent blocks have `E min(1, minCharge) ≥ β` from every
  nontrivial set, then from one site the probability of not being absorbed after all blocks is at most
  `2 exp(G/2 - β R/16)`.

The proof compares two recursively defined expectations: `exp(-∑ min(1, block cost))` on the event of not being
absorbed, and `exp(total cost / 8)`, which is controlled by an explicit supermartingale.
-/

open Finset

noncomputable section

namespace StrongDesign

open Coins

variable {n : ℕ}

/-! ## Expectations of the final set and the accumulated cost -/

/-- The cost of the gate `e` at the set `D`. -/
private def charge (g : ℕ → ℝ) (D : Finset (Fin n)) (e : Edge n) : ℝ := if IsConflict D e then 1 / g D.card else 0

/-- Expectation over the coins of a function of the final set and of the total cost. -/
private def costEx (q : ℕ) (g : ℕ → ℝ) : List (Edge n) → Finset (Fin n) → (Finset (Fin n) → ℝ → ℝ) → ℝ
  | [], D, F => F D 0
  | e :: S, D, F =>
    coefP q * costEx q g S (step D e true) (fun V c => F V (charge g D e + c)) +
      (1 - coefP q) * costEx q g S (step D e false) (fun V c => F V (charge g D e + c))

variable {q : ℕ} {g : ℕ → ℝ}

private theorem costEx_mono_of_le (S : List (Edge n)) (D : Finset (Fin n)) {F H : Finset (Fin n) → ℝ → ℝ}
    (h : ∀ V c, minCharge g S D ≤ c → F V c ≤ H V c) : costEx q g S D F ≤ costEx q g S D H := by
  induction S generalizing D F H with
  | nil => exact h D 0 le_rfl
  | cons e S ih =>
    have key : ∀ β : Bool, costEx q g S (step D e β) (fun V c => F V (charge g D e + c)) ≤
        costEx q g S (step D e β) (fun V c => H V (charge g D e + c)) := by
      intro β
      refine ih _ fun V c hc => h V _ ?_
      by_cases hd : IsConflict D e
      · simp only [minCharge, charge, ite_eq_left hd]
        refine add_le_add le_rfl (le_trans ?_ hc)
        cases β
        · rw [step_false hd]; exact min_le_right _ _
        · rw [step_true hd]; exact min_le_left _ _
      · rw [step_of_not_conflict hd] at hc
        simpa only [minCharge, charge, ite_eq_right hd, zero_add] using hc
    exact add_le_add (mul_le_mul_of_nonneg_left (key true) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (key false) (one_sub_coefP_nonneg q))

private theorem costEx_mono (S : List (Edge n)) (D : Finset (Fin n)) {F H : Finset (Fin n) → ℝ → ℝ}
    (h : ∀ V c, F V c ≤ H V c) : costEx q g S D F ≤ costEx q g S D H :=
  costEx_mono_of_le S D fun V c _ => h V c

private theorem costEx_add (S : List (Edge n)) (D : Finset (Fin n)) (F H : Finset (Fin n) → ℝ → ℝ) :
    costEx q g S D (fun V c => F V c + H V c) = costEx q g S D F + costEx q g S D H := by
  induction S generalizing D F H with
  | nil => rfl
  | cons e S ih => simp only [costEx, ih]; ring

private theorem costEx_smul (S : List (Edge n)) (D : Finset (Fin n)) (a : ℝ) (F : Finset (Fin n) → ℝ → ℝ) :
    costEx q g S D (fun V c => a * F V c) = a * costEx q g S D F := by
  induction S generalizing D F with
  | nil => rfl
  | cons e S ih => simp only [costEx, ih]; ring

private theorem costEx_mean (S : List (Edge n)) (D : Finset (Fin n)) (Y : RandomSchedule n)
    (f : Finset (Fin n) → ℝ → List (Edge n) → ℝ) :
    costEx q g S D (fun V c => Y.mean (f V c)) = Y.mean fun T => costEx q g S D (fun V c => f V c T) := by
  have zero : costEx q g S D (fun _ _ => 0) = 0 := by
    simpa using costEx_smul (q := q) (g := g) S D 0 (fun _ _ => 0)
  have sum : ∀ s : Finset Y.Ω, costEx q g S D (fun V c => ∑ ω ∈ s, Y.prob ω * f V c (Y.sched ω)) =
      ∑ ω ∈ s, Y.prob ω * costEx q g S D (fun V c => f V c (Y.sched ω)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | insert a s ha ih => simp only [Finset.sum_insert ha, costEx_add, costEx_smul, ih]
  exact sum Finset.univ

private theorem costEx_forget (S : List (Edge n)) (D : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    costEx q g S D (fun V _ => F V) = ex q S D F := by
  induction S generalizing D with
  | nil => rfl
  | cons e S ih => simp only [costEx, ex_cons, ih]

private theorem ex_append_costEx (S T : List (Edge n)) (D : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ex q (S ++ T) D F = costEx q g S D (fun V _ => ex q T V F) := by
  rw [ex_append, costEx_forget]

private theorem costEx_append (S T : List (Edge n)) (D : Finset (Fin n)) (F : Finset (Fin n) → ℝ → ℝ) :
    costEx q g (S ++ T) D F = costEx q g S D (fun V c => costEx q g T V (fun W c' => F W (c + c'))) := by
  induction S generalizing D F with
  | nil => simp [costEx]
  | cons e S ih => simp only [List.cons_append, costEx, ih, add_assoc]

private theorem costEx_exp_append (S T : List (Edge n)) (D : Finset (Fin n)) :
    costEx q g (S ++ T) D (fun _ c => Real.exp (c / 8)) =
      costEx q g S D (fun V c => Real.exp (c / 8) * costEx q g T V (fun _ c' => Real.exp (c' / 8))) := by
  rw [costEx_append]
  congr 1
  funext V c
  rw [← costEx_smul]
  congr 1
  funext W c'
  rw [add_div, Real.exp_add]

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

private theorem costEx_weight_le (hq : 2 ≤ q) (S : List (Edge n)) (D : Finset (Fin n)) :
    costEx q g S D (fun V c => Real.exp (c / 8) * weight g n V.card) ≤ weight g n D.card := by
  induction S generalizing D with
  | nil => simp [costEx]
  | cons e S ih =>
    have shift : (fun (V : Finset (Fin n)) c => Real.exp ((charge g D e + c) / 8) * weight g n V.card) =
        fun V c => Real.exp (charge g D e / 8) * (Real.exp (c / 8) * weight g n V.card) := by
      funext V c
      rw [add_div, Real.exp_add, mul_assoc]
    have hb : ∀ β, costEx q g S (step D e β)
        (fun V c => Real.exp ((charge g D e + c) / 8) * weight g n V.card) ≤
        Real.exp (charge g D e / 8) * weight g n (step D e β).card := by
      intro β
      rw [shift, costEx_smul]
      exact mul_le_mul_of_nonneg_left (ih _) (Real.exp_pos _).le
    refine (add_le_add (mul_le_mul_of_nonneg_left (hb true) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (hb false) (one_sub_coefP_nonneg q))).trans ?_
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
      have := weight_step hg hp hkn
      rw [charge, ite_eq_left hd, ht, hf, hk]
      refine le_trans (le_of_eq ?_) this
      ring
    · rw [charge, ite_eq_right hd, step_of_not_conflict hd, step_of_not_conflict hd, zero_div, Real.exp_zero]
      exact le_of_eq (by ring)

private theorem costEx_exp_le (hq : 2 ≤ q) (S : List (Edge n)) (D : Finset (Fin n)) :
    costEx q g S D (fun _ c => Real.exp (c / 8)) ≤ weight g n D.card :=
  (costEx_mono S D fun V _ => le_mul_of_one_le_right (Real.exp_pos _).le (one_le_weight hg V.card)).trans
    (costEx_weight_le hg hq S D)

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

omit hg

/-! ## The blocks -/

/-- The block property of the tail lemma. -/
private def Good (g : ℕ → ℝ) (β : ℝ) (B : RandomSchedule n) : Prop :=
  ∀ A : Finset (Fin n), ¬ Absorbed A → β ≤ B.mean (fun S => min 1 (minCharge g S A))

open Classical in
/-- `E[alive · exp(-∑ min(1, cost))]`, the sum over the good blocks. -/
private def discounted (q : ℕ) (g : ℕ → ℝ) (β : ℝ) : List (RandomSchedule n) → Finset (Fin n) → ℝ
  | [], D => notAbs D
  | B :: Bs, D => B.mean fun S =>
      costEx q g S D (fun V c => Real.exp (-(if Good g β B then min 1 c else 0)) * discounted q g β Bs V)

private theorem split_bound (hg : ∀ k, 1 ≤ k → k < n → 1 ≤ g k) (β : ℝ) (Bs : List (RandomSchedule n))
    (D : Finset (Fin n)) (T : ℝ) :
    (RandomSchedule.concat Bs).mean (fun S => ex q S D notAbs) ≤
      Real.exp T * discounted q g β Bs D + Real.exp (-T / 8) *
        (RandomSchedule.concat Bs).mean (fun S => costEx q g S D (fun _ c => Real.exp (c / 8))) := by
  classical
  induction Bs generalizing D T with
  | nil =>
    simp only [RandomSchedule.mean_concat_nil, ex_nil, discounted, costEx, zero_div, Real.exp_zero, mul_one]
    have h0 : 0 ≤ notAbs D := by unfold notAbs; split_ifs <;> norm_num
    have h1 : notAbs D ≤ 1 := by unfold notAbs; split_ifs <;> norm_num
    rcases le_total 0 T with hT | hT
    · have := le_mul_of_one_le_left h0 (Real.one_le_exp hT)
      linarith only [this, Real.exp_pos (-T / 8)]
    · have : 1 ≤ Real.exp (-T / 8) := Real.one_le_exp (by linarith only [hT])
      linarith only [this, h1, mul_nonneg (Real.exp_pos T).le h0]
  | cons B Bs ih =>
    simp only [RandomSchedule.mean_concat_cons, discounted]
    rw [← B.mean_const_mul, ← B.mean_const_mul, ← B.mean_add]
    refine B.mean_mono fun S => ?_
    set Z : ℝ → ℝ := fun c => if Good g β B then min 1 c else 0 with hZ
    set M : Finset (Fin n) → ℝ := fun V =>
      (RandomSchedule.concat Bs).mean (fun S' => costEx q g S' V (fun _ c => Real.exp (c / 8))) with hM
    have lhs : (RandomSchedule.concat Bs).mean (fun S' => ex q (S ++ S') D notAbs) =
        costEx q g S D (fun V _ => (RandomSchedule.concat Bs).mean fun S' => ex q S' V notAbs) := by
      rw [costEx_mean]
      simp only [← ex_append_costEx]
    have rhs : (RandomSchedule.concat Bs).mean (fun S' => costEx q g (S ++ S') D (fun _ c => Real.exp (c / 8))) =
        costEx q g S D (fun V c => Real.exp (c / 8) * M V) := by
      simp only [hM, ← RandomSchedule.mean_const_mul]
      rw [costEx_mean]
      simp only [costEx_exp_append]
    rw [lhs, rhs, ← costEx_smul, ← costEx_smul, ← costEx_add]
    refine costEx_mono_of_le S D fun V c hc => ?_
    refine (ih V (T - Z c)).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
    · have h0 : 0 ≤ c := (minCharge_nonneg hg S D).trans hc
      have hc0 : Z c / 8 ≤ c / 8 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        simp only [hZ]
        split_ifs
        exacts [min_le_right _ _, h0]
      have hM0 : 0 ≤ M V := by
        refine RandomSchedule.mean_nonneg _ fun S' => ?_
        have := costEx_mono (q := q) (g := g) S' V (F := fun _ _ => 0) (H := fun _ c => Real.exp (c / 8))
          fun _ _ => (Real.exp_pos _).le
        have z : costEx q g S' V (fun _ _ => 0) = 0 := by
          simpa using costEx_smul (q := q) (g := g) S' V 0 (fun _ _ => 0)
        rwa [z] at this
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hM0
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [hc0])

private theorem discounted_le (hg : ∀ k, 1 ≤ k → k < n → 1 ≤ g k) (β : ℝ) (Bs : List (RandomSchedule n))
    (D : Finset (Fin n)) :
    discounted q g β Bs D ≤
      Real.exp (-((1 - Real.exp (-1)) * β * countBlocks (Good g β) Bs)) * notAbs D := by
  classical
  induction Bs generalizing D with
  | nil => simp [discounted, countBlocks]
  | cons B Bs ih =>
    set κ := Real.exp (-((1 - Real.exp (-1)) * β)) with hκ
    set N := countBlocks (Good g β) Bs with hN
    have pow : ∀ m : ℕ, Real.exp (-((1 - Real.exp (-1)) * β * m)) = κ ^ m := by
      intro m
      rw [hκ, ← Real.exp_nat_mul]; congr 1; ring
    have hcount : countBlocks (Good g β) (B :: Bs) = N + if Good g β B then 1 else 0 := by
      simp only [hN, countBlocks, List.countP_cons, decide_eq_true_eq]
    simp only [pow] at ih ⊢
    have hκ0 : 0 ≤ κ := (Real.exp_pos _).le
    have habs : ∀ V : Finset (Fin n), 0 ≤ notAbs V ∧ notAbs V ≤ 1 := by
      intro V; unfold notAbs; split_ifs <;> norm_num
    have hle : ∀ V, discounted q g β Bs V ≤ κ ^ N := fun V =>
      (ih V).trans (mul_le_of_le_one_right (pow_nonneg hκ0 _) (habs V).2)
    -- an absorbed start stays absorbed
    have gone : ∀ (S : List (Edge n)) (Z : ℝ → ℝ), Absorbed D →
        costEx q g S D (fun V c => Real.exp (-Z c) * discounted q g β Bs V) ≤ 0 := by
      intro S Z hD
      have : costEx q g S D (fun V c => Real.exp (-Z c) * discounted q g β Bs V) ≤
          costEx q g S D (fun _ _ => 0) := by
        induction S generalizing Z with
        | nil =>
          simp only [costEx]
          refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ((ih D).trans (le_of_eq ?_))
          simp [notAbs, hD]
        | cons e S ih' =>
          have hc := not_isConflict_of_absorbed hD e
          simp only [costEx, step_of_not_conflict hc]
          exact add_le_add (mul_le_mul_of_nonneg_left (ih' _) (coefP_nonneg q))
            (mul_le_mul_of_nonneg_left (ih' _) (one_sub_coefP_nonneg q))
      have z : costEx q g S D (fun _ _ => 0) = 0 := by
        simpa using costEx_smul (q := q) (g := g) S D 0 (fun _ _ => 0)
      rwa [z] at this
    simp only [discounted]
    by_cases hD : Absorbed D
    · have h0 : notAbs D = 0 := by simp [notAbs, hD]
      rw [h0, mul_zero, ← B.mean_const 0]
      exact B.mean_mono fun S => gone S _ hD
    have h1 : notAbs D = 1 := by simp [notAbs, hD]
    rw [h1, mul_one, hcount]
    by_cases hB : Good g β B
    swap
    · simp only [ite_eq_right hB, neg_zero, Real.exp_zero, one_mul, add_zero]
      refine (B.mean_mono fun S => ?_).trans_eq (B.mean_const _)
      refine (costEx_mono S D fun V _ => hle V).trans_eq ?_
      rw [costEx_forget S D (fun _ => κ ^ N), ex_const]
    simp only [ite_eq_left hB]
    set t := 1 - Real.exp (-1) with ht
    have ht0 : 0 ≤ t := by
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      linarith only [ht, this]
    have block : ∀ S : List (Edge n),
        costEx q g S D (fun V c => Real.exp (-min 1 c) * discounted q g β Bs V) ≤
          κ ^ N * (1 - t * min 1 (minCharge g S D)) := by
      intro S
      refine (costEx_mono_of_le S D (H := fun _ _ => κ ^ N * (1 - t * min 1 (minCharge g S D)))
        fun V c hc => ?_).trans_eq ?_
      · have hm0 : 0 ≤ min 1 (minCharge g S D) := le_min zero_le_one (minCharge_nonneg hg S D)
        have he : Real.exp (-min 1 c) ≤ 1 - t * min 1 (minCharge g S D) := by
          refine (Real.exp_le_exp.2 (neg_le_neg (min_le_min le_rfl hc))).trans ?_
          have := exp_mul_le_chord hm0 (min_le_left _ _) (-1)
          rw [mul_neg_one] at this
          refine this.trans (le_of_eq ?_)
          rw [ht]; ring
        rw [mul_comm (κ ^ N)]
        exact (mul_le_mul_of_nonneg_left (hle V) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_right he (pow_nonneg hκ0 _))
      · rw [costEx_forget S D (fun _ => κ ^ N * (1 - t * min 1 (minCharge g S D))), ex_const]
    refine (B.mean_mono block).trans ?_
    rw [B.mean_const_mul, B.mean_sub, B.mean_const, B.mean_const_mul, pow_succ]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hκ0 _)
    have hβ := mul_le_mul_of_nonneg_left (hB D hD) ht0
    have := Real.add_one_le_exp (-(t * β))
    rw [hκ]
    linarith only [hβ, this]

/-- **The tail lemma.** If `R` blocks charge at least `β` from every nontrivial set, then from one site the
probability of not being absorbed is at most `2 exp(G/2 - β R/16)`. -/
theorem mean_concat_notAbs_le_charge {q : ℕ} {g : ℕ → ℝ} {β : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hg : ∀ k, 1 ≤ k → k < n → 1 ≤ g k) (hβ : 0 ≤ β) (Bs : List (RandomSchedule n)) (R : ℕ)
    (hR : R ≤ countBlocks
      (fun B => ∀ A : Finset (Fin n), ¬ Absorbed A → β ≤ B.mean (fun S => min 1 (minCharge g S A))) Bs)
    (y : Fin n) :
    (RandomSchedule.concat Bs).mean (fun S => Coins.ex q S {y} Coins.notAbs) ≤
      2 * Real.exp ((∑ k ∈ Finset.Ico 1 n, 1 / g k) / 2 - β * R / 16) := by
  set G := ∑ k ∈ Finset.Ico 1 n, 1 / g k with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
    exact div_nonneg zero_le_one (by linarith only [hg k h1 h2])
  set N := countBlocks (Good g β) Bs with hN
  have hRN : (R : ℝ) ≤ N := by exact_mod_cast (show R ≤ N from hR)
  have hβR : 0 ≤ β * R := mul_nonneg hβ (Nat.cast_nonneg R)
  have hA : discounted q g β Bs {y} ≤ Real.exp (-(0.63 * (β * R))) := by
    have h := discounted_le (q := q) hg β Bs {y}
    have habs : notAbs ({y} : Finset (Fin n)) ≤ 1 := by unfold notAbs; split_ifs <;> norm_num
    refine h.trans ((mul_le_of_le_one_right (Real.exp_pos _).le habs).trans (Real.exp_le_exp.2 ?_))
    have he : 0.63 ≤ 1 - Real.exp (-1) := by
      have := Real.exp_neg_one_lt_d9
      norm_num at this ⊢
      linarith only [this]
    have := mul_le_mul he (mul_le_mul_of_nonneg_left hRN hβ) hβR (le_trans (by norm_num) he)
    rw [← hN, mul_assoc]
    exact neg_le_neg this
  have hM : (RandomSchedule.concat Bs).mean (fun S => costEx q g S {y} (fun _ c => Real.exp (c / 8))) ≤
      Real.exp (G / 2) := by
    refine (RandomSchedule.mean_mono _ fun S => ?_).trans_eq (RandomSchedule.mean_const _ _)
    have := costEx_exp_le hg hq S {y}
    rw [Finset.card_singleton] at this
    exact this.trans (weight_one_le hg (by omega))
  refine (split_bound hg β Bs {y} (β * R / 2)).trans ?_
  rw [two_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    norm_num
    linarith only [hG0, hβR]
  · refine (mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring

end StrongDesign
