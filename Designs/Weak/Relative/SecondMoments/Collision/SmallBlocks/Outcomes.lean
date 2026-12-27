import Designs.Weak.Relative.SecondMoments.Collision.Defs
import Designs.Weak.Relative.SecondMoments.SignChain.GateSplit
import Designs.Weak.Relative.SecondMoments.SignChain.Labels

/-!
# Outcomes of the gates

A gate `(i, j)` has three outcomes: `j` joins the block of `i`, `i` joins the block of `j`, or the two blocks merge.
The probability `rate q o` of an outcome depends on the labels of `i` and `j` before the gate. For a word `W`,
`Outs W` is the type of the lists with one outcome per gate, and `chance q W ω b` is the probability of the list `ω` if
the labels before `W` are `b`.

* `act_point`: after the word `W`, the point mass at `b` is the mixture of the states
  `labelState q (endLab W ω (init b))` with the weights `chance q W ω b`.
* `endLab_l`: the blocks at the end are a function `endLabels W ω` of the outcomes alone.
* `track W ω D`: a set `D` followed through the word. `oneBlock_track`: a set inside one block stays inside one block.
  `track_mono`, `track_cover`: inclusions are kept, and a family that covers all sites still covers them.
  `labStep_none_eq`: a merge at a gate that joins two sets puts both of them into one block.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

/-! ## One gate as a conditional expectation -/

theorem gateAvg_apply (q : ℝ) (e : Gate n) (f : Config n → ℝ) (x : Config n) :
    gateAvg q e f x = (piWeight q x * f x + piWeight q (e.flip x) * f (e.flip x)) /
      (piWeight q x + piWeight q (e.flip x)) :=
  mulVec_gate q e f x

theorem gate_den_pos (hq : 1 < q) (e : Gate n) (x : Config n) : 0 < piWeight q x + piWeight q (e.flip x) :=
  add_pos (piWeight_pos hq _) (piWeight_pos hq _)

theorem gateAvg_nonneg (hq : 1 < q) (e : Gate n) {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Config n) :
    0 ≤ gateAvg q e f x := by
  rw [gateAvg_apply]
  exact div_nonneg (add_nonneg (mul_nonneg (piWeight_pos hq _).le (hf _)) (mul_nonneg (piWeight_pos hq _).le (hf _)))
    (gate_den_pos hq e x).le

theorem gateAvg_one (hq : 1 < q) (e : Gate n) : gateAvg q e (fun _ => 1) = fun _ => 1 := by
  funext x
  rw [gateAvg_apply, mul_one, mul_one, div_self (gate_den_pos hq e x).ne']

theorem act_cons (q : ℝ) (e : Gate n) (S : List (Gate n)) (f : Config n → ℝ) :
    act q (e :: S) f = act q S (gateAvg q e f) := rfl

theorem act_append_list (q : ℝ) (S T : List (Gate n)) (f : Config n → ℝ) : act q (S ++ T) f = act q T (act q S f) := by
  induction S generalizing f with
  | nil => rfl
  | cons e S ih =>
    rw [List.cons_append, act_cons, act_cons]
    exact ih _

theorem act_nonneg (hq : 1 < q) (S : List (Gate n)) {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Config n) :
    0 ≤ act q S f x := by
  induction S generalizing f with
  | nil => exact hf x
  | cons e S ih =>
    rw [act_cons]
    exact ih (gateAvg_nonneg hq e hf)

theorem act_one (hq : 1 < q) (S : List (Gate n)) : act q S (fun _ => 1) = fun _ => 1 := by
  induction S with
  | nil => rfl
  | cons e S ih => rw [act_cons, gateAvg_one hq, ih]

/-- The reversed schedule acts on functions as the kernel of the schedule. -/
theorem act_reverse (q : ℝ) (S : List (Gate n)) (f : Config n → ℝ) :
    act q S.reverse f = (schedKernel q S).mulVec f := by
  induction S with
  | nil =>
    have h : schedKernel q ([] : List (Gate n)) = 1 := by simp [schedKernel]
    rw [h, Matrix.one_mulVec]
    rfl
  | cons e S ih =>
    have h1 : schedKernel q (e :: S) = gateKernel q e * schedKernel q S := by simp [schedKernel]
    have h2 : act q (e :: S).reverse f = gateAvg q e (act q S.reverse f) := by
      rw [List.reverse_cons, act_append_list]
      rfl
    rw [h2, ih, h1, ← Matrix.mulVec_mulVec]
    rfl

/-- The adjoint of a schedule is the reversed schedule. -/
theorem sum_mul_act (q : ℝ) (S : List (Gate n)) (f g : Config n → ℝ) :
    ∑ x, piWeight q x * (f x * act q S g x) = ∑ x, piWeight q x * (act q S.reverse f x * g x) := by
  have h1 : act q S g = (schedKernel q S.reverse).mulVec g := by
    have h := act_reverse q S.reverse g
    rwa [List.reverse_reverse] at h
  rw [h1, act_reverse]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have h := StrongDesign.sched_balance (r := q) S y x
  linear_combination (-(f x * g y)) * h

theorem sum_mul_gateAvg (q : ℝ) (e : Gate n) (f g : Config n → ℝ) :
    ∑ x, piWeight q x * (f x * gateAvg q e g x) = ∑ x, piWeight q x * (gateAvg q e f x * g x) :=
  sum_mul_act q [e] f g

theorem pointDensity_self (q : ℝ) (a : Config n) : pointDensity q a a = (piWeight q a)⁻¹ := ite_eq_left rfl

theorem pointDensity_of_ne (q : ℝ) {a b : Config n} (h : b ≠ a) : pointDensity q a b = 0 := ite_eq_right h

theorem pointDensity_nonneg (hq : 1 < q) (a b : Config n) : 0 ≤ pointDensity q a b := by
  by_cases h : b = a
  · rw [h, pointDensity_self]
    exact inv_nonneg.2 (piWeight_pos hq a).le
  · exact le_of_eq (pointDensity_of_ne q h).symm

theorem sum_mul_pointDensity (hq : 1 < q) (f : Config n → ℝ) (a : Config n) :
    ∑ x, piWeight q x * (f x * pointDensity q a x) = f a := by
  have h0 : ∀ b ∈ (univ : Finset (Config n)), b ≠ a → piWeight q b * (f b * pointDensity q a b) = 0 := by
    intro b _ hb
    rw [pointDensity_of_ne q hb, mul_zero, mul_zero]
  have h1 : a ∉ (univ : Finset (Config n)) → piWeight q a * (f a * pointDensity q a a) = 0 :=
    fun h => absurd (Finset.mem_univ a) h
  rw [Finset.sum_eq_single a h0 h1, pointDensity_self, mul_left_comm, mul_inv_cancel₀ (piWeight_pos hq a).ne', mul_one]

/-- A density is the mixture of the point masses with its own weights. -/
theorem eq_sum_pointDensity (hq : 1 < q) (f : Config n → ℝ) :
    f = ∑ b, (piWeight q b * f b) • pointDensity q b := by
  funext x
  have h0 : ∀ b ∈ (univ : Finset (Config n)), b ≠ x → ((piWeight q b * f b) • pointDensity q b) x = 0 := by
    intro b _ hb
    show piWeight q b * f b * pointDensity q b x = 0
    rw [pointDensity_of_ne q (Ne.symm hb), mul_zero]
  have h1 : x ∉ (univ : Finset (Config n)) → ((piWeight q x * f x) • pointDensity q x) x = 0 :=
    fun h => absurd (Finset.mem_univ x) h
  rw [Finset.sum_apply, Finset.sum_eq_single x h0 h1]
  show f x = piWeight q x * f x * pointDensity q x x
  rw [pointDensity_self, mul_comm (piWeight q x), mul_assoc, mul_inv_cancel₀ (piWeight_pos hq x).ne', mul_one]

/-! ## The three outcomes -/

/-- The outcomes of a gate: `some true` means that the second site joins the block of the first, `some false` that the
first site joins the block of the second, `none` that the two blocks merge. -/
abbrev Outcome : Type := Option Bool

theorem moveRate_pos (hq : 1 < q) : 0 < moveRate q := div_pos (by linarith) (by positivity)

theorem two_mul_moveRate_lt (hq : 1 < q) : 2 * moveRate q < 1 := by
  have h : 0 < q ^ 2 + 1 := by positivity
  unfold moveRate
  rw [← mul_div_assoc, div_lt_one h]
  nlinarith [sq_nonneg (q - 1), mul_pos (sub_pos.2 hq) (sub_pos.2 hq)]

theorem eta_eq (q : ℝ) : eta q = 2 * moveRate q := by
  unfold eta moveRate
  ring

/-- `1/q = u (1 + 1/q²)`. -/
theorem inv_eq_moveRate (hq : 1 < q) : q⁻¹ = moveRate q * (1 + q⁻¹ ^ 2) := by
  have h0 : q ≠ 0 := by linarith
  have h1 : q ^ 2 + 1 ≠ 0 := by positivity
  unfold moveRate
  field_simp <;> ring

/-- The probability that the site with label `t` joins the block of the site with label `s`. -/
def joinRate (q : ℝ) (s t : Bool) : ℝ := if t then (if s then 2 * q / (q + 1) ^ 2 else 2 * moveRate q) else 0

/-- The probability of an outcome, given the labels `s`, `t` of the two sites before the gate. -/
def rate (q : ℝ) : Outcome → Bool → Bool → ℝ
  | some true, s, t => joinRate q s t
  | some false, s, t => joinRate q t s
  | none, s, t => 1 - joinRate q s t - joinRate q t s

/-- The probability of an outcome for labels with the product law. -/
def freeRate (q : ℝ) : Outcome → ℝ
  | some _ => moveRate q
  | none => 1 - 2 * moveRate q

theorem freeRate_nonneg (hq : 1 < q) (o : Outcome) : 0 ≤ freeRate q o := by
  rcases o with _ | b
  · show 0 ≤ 1 - 2 * moveRate q
    linarith [two_mul_moveRate_lt hq]
  · exact (moveRate_pos hq).le

theorem joinRate_tt (q : ℝ) : joinRate q true true = 2 * q / (q + 1) ^ 2 := rfl

theorem joinRate_ft (q : ℝ) : joinRate q false true = 2 * moveRate q := rfl

theorem joinRate_f (q : ℝ) (s : Bool) : joinRate q s false = 0 := rfl

theorem joinRate_nonneg (hq : 1 < q) (s t : Bool) : 0 ≤ joinRate q s t := by
  have h0 : 0 < q := by linarith
  cases t
  · exact le_of_eq (joinRate_f q s).symm
  · cases s
    · rw [joinRate_ft]
      linarith [moveRate_pos hq]
    · rw [joinRate_tt]
      positivity

theorem outcome_rate_nonneg (hq : 1 < q) (o : Outcome) (s t : Bool) : 0 ≤ rate q o s t := by
  rcases o with _ | b
  · show 0 ≤ 1 - joinRate q s t - joinRate q t s
    have h2 := two_mul_moveRate_lt hq
    have h3 : 2 * q / (q + 1) ^ 2 ≤ 1 / 2 := by
      have h4 : 0 < (q + 1) ^ 2 := by
        have h5 : 0 < q + 1 := by linarith
        positivity
      rw [div_le_iff₀ h4]
      nlinarith [sq_nonneg (q - 1)]
    cases s <;> cases t
    · rw [joinRate_f]
      norm_num
    · rw [joinRate_f, joinRate_ft]
      linarith
    · rw [joinRate_f, joinRate_ft]
      linarith
    · rw [joinRate_tt]
      linarith
  · cases b
    · exact joinRate_nonneg hq t s
    · exact joinRate_nonneg hq s t

theorem sum_rate (q : ℝ) (s t : Bool) : ∑ o : Outcome, rate q o s t = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  show (1 - joinRate q s t - joinRate q t s) + (joinRate q s t + joinRate q t s) = 1
  ring

private theorem join_even (hq : 1 < q) :
    siteW q true * siteW q true * joinRate q true true + siteW q false * siteW q false * joinRate q false false =
      moveRate q * ((1 + q⁻¹ ^ 2) / 2) := by
  have h0 : q ≠ 0 := by linarith
  have h1 : q + 1 ≠ 0 := by linarith
  have h2 : q ^ 2 + 1 ≠ 0 := by positivity
  rw [joinRate_tt, joinRate_f, siteW_true hq, mul_zero, add_zero, moveRate]
  field_simp <;> ring

private theorem join_odd (hq : 1 < q) :
    siteW q true * siteW q false * joinRate q true false + siteW q false * siteW q true * joinRate q false true =
      moveRate q * ((1 - q⁻¹ ^ 2) / 2) := by
  have h0 : q ≠ 0 := by linarith
  have h2 : q ^ 2 + 1 ≠ 0 := by positivity
  rw [joinRate_ft, joinRate_f, siteW_true hq, siteW_false hq, mul_zero, zero_add, moveRate]
  field_simp <;> ring

private theorem site_even (hq : 1 < q) :
    siteW q true * siteW q true + siteW q false * siteW q false = (1 + q⁻¹ ^ 2) / 2 := by
  have h0 : q ≠ 0 := by linarith
  rw [siteW_true hq, siteW_false hq]
  field_simp <;> ring

private theorem site_odd (hq : 1 < q) :
    siteW q true * siteW q false + siteW q false * siteW q true = (1 - q⁻¹ ^ 2) / 2 := by
  have h0 : q ≠ 0 := by linarith
  rw [siteW_true hq, siteW_false hq]
  field_simp <;> ring

/-- Two sites with the product law and equal labels: the outcomes have their free probabilities. -/
theorem rate_even (hq : 1 < q) (o : Outcome) :
    siteW q true * siteW q true * rate q o true true + siteW q false * siteW q false * rate q o false false =
      freeRate q o * ((1 + q⁻¹ ^ 2) / 2) := by
  have h1 := join_even hq
  have h2 := site_even hq
  rcases o with _ | b
  · show siteW q true * siteW q true * (1 - joinRate q true true - joinRate q true true) +
        siteW q false * siteW q false * (1 - joinRate q false false - joinRate q false false) =
      (1 - 2 * moveRate q) * ((1 + q⁻¹ ^ 2) / 2)
    linear_combination h2 - 2 * h1
  · cases b
    · exact h1
    · exact h1

/-- Two sites with the product law and different labels: the outcomes have their free probabilities. -/
theorem rate_odd (hq : 1 < q) (o : Outcome) :
    siteW q true * siteW q false * rate q o true false + siteW q false * siteW q true * rate q o false true =
      freeRate q o * ((1 - q⁻¹ ^ 2) / 2) := by
  have h1 := join_odd hq
  have h2 := site_odd hq
  rcases o with _ | b
  · show siteW q true * siteW q false * (1 - joinRate q true false - joinRate q false true) +
        siteW q false * siteW q true * (1 - joinRate q false true - joinRate q true false) =
      (1 - 2 * moveRate q) * ((1 - q⁻¹ ^ 2) / 2)
    linear_combination h2 - 2 * h1
  · cases b
    · show siteW q true * siteW q false * joinRate q false true + siteW q false * siteW q true * joinRate q true false =
        moveRate q * ((1 - q⁻¹ ^ 2) / 2)
      linear_combination h1
    · exact h1

/-- Multiplication by the probability of the outcome `o` of the gate `e`. -/
def rateMul (q : ℝ) (e : Gate n) (o : Outcome) : (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ) where
  toFun f := fun x => rate q o (x e.fst) (x e.snd) * f x
  map_add' f g := funext fun x => mul_add (rate q o (x e.fst) (x e.snd)) (f x) (g x)
  map_smul' c f := funext fun x => mul_left_comm (rate q o (x e.fst) (x e.snd)) c (f x)

theorem rateMul_apply (q : ℝ) (e : Gate n) (o : Outcome) (f : Config n → ℝ) (x : Config n) :
    rateMul q e o f x = rate q o (x e.fst) (x e.snd) * f x := rfl

theorem rateMul_nonneg (hq : 1 < q) (e : Gate n) (o : Outcome) {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Config n) :
    0 ≤ rateMul q e o f x := mul_nonneg (outcome_rate_nonneg hq o _ _) (hf x)

theorem sum_rateMul (q : ℝ) (e : Gate n) (f : Config n → ℝ) : ∑ o : Outcome, rateMul q e o f = f := by
  funext x
  rw [Finset.sum_apply]
  simp only [rateMul_apply]
  rw [← Finset.sum_mul, sum_rate, one_mul]

/-! ## Lists of outcomes -/

/-- One outcome for every gate of a word. -/
def Outs : List (Gate n) → Type
  | [] => Unit
  | _ :: W => Outcome × Outs W

instance instFintypeOuts : (W : List (Gate n)) → Fintype (Outs W)
  | [] => (inferInstance : Fintype Unit)
  | _ :: W =>
    letI := instFintypeOuts W
    (inferInstance : Fintype (Outcome × Outs W))

/-- The outcome of the first gate. -/
def Outs.head {e : Gate n} {W : List (Gate n)} (ω : Outs (e :: W)) : Outcome :=
  Prod.fst (α := Outcome) (β := Outs W) ω

/-- The outcomes of the gates after the first. -/
def Outs.tail {e : Gate n} {W : List (Gate n)} (ω : Outs (e :: W)) : Outs W :=
  Prod.snd (α := Outcome) (β := Outs W) ω

/-- Outcome `o` of the first gate and the outcomes `ω` of the others. -/
def Outs.cons (e : Gate n) {W : List (Gate n)} (o : Outcome) (ω : Outs W) : Outs (e :: W) :=
  Prod.mk (α := Outcome) (β := Outs W) o ω

theorem Outs.cons_head_tail {e : Gate n} {W : List (Gate n)} (ω : Outs (e :: W)) :
    Outs.cons e (Outs.head ω) (Outs.tail ω) = ω := rfl

theorem sum_outs_nil (f : Outs ([] : List (Gate n)) → ℝ) : ∑ ω, f ω = f () :=
  Fintype.sum_unique (fun p : Unit => f p)

theorem sum_outs_cons (e : Gate n) (W : List (Gate n)) (f : Outs (e :: W) → ℝ) :
    ∑ ω, f ω = ∑ o : Outcome, ∑ ω : Outs W, f (Outs.cons e o ω) :=
  Fintype.sum_prod_type (fun p : Outcome × Outs W => f p)

/-- The probability of the outcomes `ω` for given labels before the word. -/
def chance (q : ℝ) : (W : List (Gate n)) → Outs W → Config n → ℝ
  | [], _ => fun _ => 1
  | e :: W, ω => rateMul q e (Outs.head ω) (gateAvg q e (chance q W (Outs.tail ω)))

theorem chance_cons (q : ℝ) (e : Gate n) (W : List (Gate n)) (o : Outcome) (ω : Outs W) :
    chance q (e :: W) (Outs.cons e o ω) = rateMul q e o (gateAvg q e (chance q W ω)) := rfl

theorem chance_nonneg (hq : 1 < q) : ∀ (W : List (Gate n)) (ω : Outs W) (b : Config n), 0 ≤ chance q W ω b
  | [], _, _ => (zero_le_one : (0 : ℝ) ≤ 1)
  | e :: W, ω, b => rateMul_nonneg hq e (Outs.head ω) (gateAvg_nonneg hq e (chance_nonneg hq W (Outs.tail ω))) b

theorem sum_chance (hq : 1 < q) : ∀ (W : List (Gate n)) (b : Config n), ∑ ω, chance q W ω b = 1
  | [], b => sum_outs_nil fun ω => chance q [] ω b
  | e :: W, b => by
    have h1 : ∑ ω : Outs W, chance q W ω = fun _ => 1 := by
      funext c
      rw [Finset.sum_apply]
      exact sum_chance hq W c
    have h2 : ∑ ω : Outs W, gateAvg q e (chance q W ω) b = 1 := by
      have h3 := map_sum (gateAvg q e) (fun ω : Outs W => chance q W ω) Finset.univ
      rw [h1, gateAvg_one hq] at h3
      have h4 := congrFun h3 b
      rw [Finset.sum_apply] at h4
      exact h4.symm
    calc ∑ ω : Outs (e :: W), chance q (e :: W) ω b
        = ∑ o : Outcome, ∑ ω : Outs W, rate q o (b e.fst) (b e.snd) * gateAvg q e (chance q W ω) b :=
          sum_outs_cons e W fun ω => chance q (e :: W) ω b
      _ = ∑ o : Outcome, rate q o (b e.fst) (b e.snd) := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [← Finset.mul_sum, h2, mul_one]
      _ = 1 := sum_rate q _ _

/-- A density restricted to the outcomes `ω`, after the word. -/
def forward (q : ℝ) : (W : List (Gate n)) → Outs W → (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ)
  | [], _ => LinearMap.id
  | e :: W, ω => forward q W (Outs.tail ω) ∘ₗ gateAvg q e ∘ₗ rateMul q e (Outs.head ω)

theorem forward_cons (q : ℝ) (e : Gate n) (W : List (Gate n)) (ω : Outs (e :: W)) (f : Config n → ℝ) :
    forward q (e :: W) ω f = forward q W (Outs.tail ω) (gateAvg q e (rateMul q e (Outs.head ω) f)) := rfl

theorem act_eq_sum (q : ℝ) : ∀ (W : List (Gate n)) (f : Config n → ℝ), act q W f = ∑ ω : Outs W, forward q W ω f
  | [], f => by
    funext x
    rw [Finset.sum_apply]
    exact (sum_outs_nil fun ω => forward q [] ω f x).symm
  | e :: W, f => by
    have h1 : gateAvg q e f = ∑ o : Outcome, gateAvg q e (rateMul q e o f) := by
      have h := map_sum (gateAvg q e) (fun o : Outcome => rateMul q e o f) Finset.univ
      rw [sum_rateMul] at h
      exact h
    have h2 : act q W (gateAvg q e f) = ∑ o : Outcome, act q W (gateAvg q e (rateMul q e o f)) := by
      have h := map_sum (act q W) (fun o : Outcome => gateAvg q e (rateMul q e o f)) Finset.univ
      rw [← h1] at h
      exact h
    funext x
    have h3 : (∑ ω : Outs (e :: W), forward q (e :: W) ω f) x =
        ∑ o : Outcome, ∑ ω : Outs W, forward q W ω (gateAvg q e (rateMul q e o f)) x := by
      rw [Finset.sum_apply]
      exact sum_outs_cons e W fun ω => forward q (e :: W) ω f x
    rw [h3, act_cons, h2, Finset.sum_apply]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [act_eq_sum q W, Finset.sum_apply]

theorem sum_forward (q : ℝ) : ∀ (W : List (Gate n)) (ω : Outs W) (f : Config n → ℝ),
    ∑ x, piWeight q x * forward q W ω f x = ∑ x, piWeight q x * (chance q W ω x * f x)
  | [], _, f => by
    refine Finset.sum_congr rfl fun x _ => ?_
    show piWeight q x * f x = piWeight q x * (1 * f x)
    rw [one_mul]
  | e :: W, ω, f => by
    calc ∑ x, piWeight q x * forward q (e :: W) ω f x
        = ∑ x, piWeight q x * forward q W (Outs.tail ω) (gateAvg q e (rateMul q e (Outs.head ω) f)) x := rfl
      _ = ∑ x, piWeight q x * (chance q W (Outs.tail ω) x * gateAvg q e (rateMul q e (Outs.head ω) f) x) :=
          sum_forward q W (Outs.tail ω) _
      _ = ∑ x, piWeight q x * (gateAvg q e (chance q W (Outs.tail ω)) x * rateMul q e (Outs.head ω) f x) :=
          sum_mul_gateAvg q e _ _
      _ = ∑ x, piWeight q x * (chance q (e :: W) ω x * f x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          show piWeight q x * (gateAvg q e (chance q W (Outs.tail ω)) x *
              (rate q (Outs.head ω) (x e.fst) (x e.snd) * f x)) =
            piWeight q x * (rate q (Outs.head ω) (x e.fst) (x e.snd) *
              gateAvg q e (chance q W (Outs.tail ω)) x * f x)
          ring

/-! ## Outcomes and blocks -/

/-- The blocks after a gate `e` with the outcome `o`. -/
def stepLab (e : Gate n) (X : SLab n) : Outcome → SLab n
  | some true => X.move e.snd (X.l e.fst)
  | some false => X.move e.fst (X.l e.snd)
  | none => if X.l e.fst = X.l e.snd then X else X.merge (X.l e.fst) (X.l e.snd)

private theorem join_alg (hq : 1 < q) {R : ℝ} (hR : 0 < R) (s t : Bool) (a b : ℝ) :
    (siteW q s * siteW q t * R * (joinRate q s t * a) +
        siteW q (!s) * siteW q (!t) * R * (joinRate q (!s) (!t) * b)) /
      (siteW q s * siteW q t * R + siteW q (!s) * siteW q (!t) * R) = moveRate q * (if t then a else b) := by
  have hden : siteW q s * siteW q t * R + siteW q (!s) * siteW q (!t) * R ≠ 0 := by
    have h1 := siteW_pos hq s
    have h2 := siteW_pos hq t
    have h3 := siteW_pos hq (!s)
    have h4 := siteW_pos hq (!t)
    positivity
  rw [div_eq_iff hden]
  have h0 : q ≠ 0 := by linarith
  have h1 : q + 1 ≠ 0 := by linarith
  have h2 : q ^ 2 + 1 ≠ 0 := by positivity
  have hT := siteW_true hq
  have hF := siteW_false hq
  cases s <;> cases t <;>
    simp only [Bool.not_true, Bool.not_false, joinRate_tt, joinRate_ft, joinRate_f, hT, hF, moveRate, ite_true,
      Bool.false_eq_true, ite_false] <;> field_simp <;> ring

/-- The gate average of a function restricted to the outcome "second site joins first": the second label becomes `+`. -/
theorem gateAvg_rateMul_true (hq : 1 < q) (e : Gate n) (f : Config n → ℝ) (x : Config n) :
    gateAvg q e (rateMul q e (some true) f) x = moveRate q * f (if x e.snd then x else e.flip x) := by
  have hR : 0 < ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW q (x i) :=
    Finset.prod_pos fun i _ => siteW_pos hq (x i)
  have h := join_alg hq hR (x e.fst) (x e.snd) (f x) (f (e.flip x))
  have h1 : rateMul q e (some true) f x = joinRate q (x e.fst) (x e.snd) * f x := rfl
  have h2 : rateMul q e (some true) f (e.flip x) = joinRate q (!x e.fst) (!x e.snd) * f (e.flip x) := by
    rw [rateMul_apply, flip_fst, flip_snd]
    rfl
  rw [gateAvg_apply, h1, h2, piWeight_split_flip q e x, piWeight_split q e x, h]
  by_cases ht : x e.snd = true
  · rw [ite_eq_left ht, ite_eq_left ht]
  · rw [ite_eq_right ht, ite_eq_right ht]

/-- The gate with its two sites exchanged. -/
def exchGate (e : Gate n) : Gate n := ⟨e.snd, e.fst, e.ne.symm⟩

theorem flip_exchGate (e : Gate n) (x : Config n) : (exchGate e).flip x = e.flip x := by
  funext k
  by_cases h1 : k = e.fst
  · simp [Gate.flip, exchGate, h1]
  · by_cases h2 : k = e.snd
    · simp [Gate.flip, exchGate, h2]
    · simp [Gate.flip, exchGate, h1, h2]

theorem gateAvg_exchGate (q : ℝ) (e : Gate n) (f : Config n → ℝ) : gateAvg q (exchGate e) f = gateAvg q e f := by
  funext x
  rw [gateAvg_apply, gateAvg_apply, flip_exchGate]

/-- A character after the second site has taken over the membership of the first. -/
theorem charF_join (e : Gate n) {T T' : Finset (Fin n)} (h : e.snd ∈ T' ↔ e.fst ∈ T)
    (h' : ∀ k, k ≠ e.snd → (k ∈ T' ↔ k ∈ T)) (x : Config n) :
    charF T' x = charF T (if x e.snd then x else e.flip x) := by
  have hf : e.fst ∈ T' ↔ e.fst ∈ T := h' _ e.ne
  have he : (T'.erase e.fst).erase e.snd = (T.erase e.fst).erase e.snd := by
    ext k
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (h' k h1).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (h' k h1).2 h3⟩
  by_cases hx : x e.snd = true
  · rw [ite_eq_left hx, charF_split T' x e.ne, charF_split T x e.ne, he, hx]
    by_cases hi : e.fst ∈ T <;> by_cases hj : e.snd ∈ T <;> simp [hi, hj, h, hf, spin]
  · have hx' : x e.snd = false := by simpa using hx
    rw [ite_eq_right hx, charF_split T' x e.ne, charF_split T (e.flip x) e.ne, he, flip_fst, flip_snd,
      charF_flip_rest, hx']
    cases x e.fst <;> by_cases hi : e.fst ∈ T <;> by_cases hj : e.snd ∈ T <;> simp [hi, hj, h, hf, spin]

theorem g_move_join (e : Gate n) (X : SLab n) (x : Config n) :
    (X.move e.snd (X.l e.fst)).g x = X.g (if x e.snd then x else e.flip x) := by
  unfold SLab.g
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 : e.snd ∈ (X.move e.snd (X.l e.fst)).fib k ↔ e.fst ∈ X.fib k := by
    rw [SLab.mem_fib, SLab.mem_fib]
    show Function.update X.l e.snd (X.l e.fst) e.snd = k ↔ X.l e.fst = k
    rw [Function.update_self]
  have h2 : ∀ s, s ≠ e.snd → (s ∈ (X.move e.snd (X.l e.fst)).fib k ↔ s ∈ X.fib k) := by
    intro s hs
    rw [SLab.mem_fib, SLab.mem_fib]
    show Function.update X.l e.snd (X.l e.fst) s = k ↔ X.l s = k
    rw [Function.update_of_ne hs]
  rw [charF_join e h1 h2 x]
  rfl

theorem gateAvg_true_g (hq : 1 < q) (e : Gate n) (X : SLab n) (x : Config n) :
    gateAvg q e (rateMul q e (some true) X.g) x = moveRate q * (X.move e.snd (X.l e.fst)).g x := by
  rw [gateAvg_rateMul_true hq, ← g_move_join]

theorem gateAvg_false_g (hq : 1 < q) (e : Gate n) (X : SLab n) (x : Config n) :
    gateAvg q e (rateMul q e (some false) X.g) x = moveRate q * (X.move e.fst (X.l e.snd)).g x := by
  have h := gateAvg_true_g hq (exchGate e) X x
  rw [gateAvg_exchGate] at h
  exact h

theorem gateAvg_none (q : ℝ) (e : Gate n) (f : Config n → ℝ) (x : Config n) :
    gateAvg q e (rateMul q e none f) x =
      gateAvg q e f x - gateAvg q e (rateMul q e (some true) f) x - gateAvg q e (rateMul q e (some false) f) x := by
  have h : rateMul q e none f = f - rateMul q e (some true) f - rateMul q e (some false) f := by
    funext y
    show (1 - joinRate q (y e.fst) (y e.snd) - joinRate q (y e.snd) (y e.fst)) * f y =
      f y - joinRate q (y e.fst) (y e.snd) * f y - joinRate q (y e.snd) (y e.fst) * f y
    ring
  have h1 : gateAvg q e (rateMul q e none f) =
      gateAvg q e f - gateAvg q e (rateMul q e (some true) f) - gateAvg q e (rateMul q e (some false) f) := by
    rw [h, map_sub, map_sub]
  exact congrFun h1 x

theorem move_self (X : SLab n) {i b : Fin n} (h : X.l i = b) : X.move i b = X := by
  subst h
  show SLab.mk (Function.update X.l i (X.l i)) X.t = X
  rw [Function.update_eq_self]

/-- **One gate and one outcome.** Restricted to an outcome, a block state becomes a multiple of a block state. -/
theorem gateAvg_rateMul_g (hq : 1 < q) (e : Gate n) (X : SLab n) (o : Outcome) :
    ∃ c : ℝ, 0 ≤ c ∧ gateAvg q e (rateMul q e o X.g) = c • (stepLab e X o).g := by
  rcases o with _ | b
  · by_cases hab : X.l e.fst = X.l e.snd
    · refine ⟨1 - 2 * moveRate q, by linarith [two_mul_moveRate_lt hq], funext fun x => ?_⟩
      have h1 : gateAvg q e X.g x = X.g x := congrFun (SLab.gate_same hq X e hab) x
      have h2 : stepLab e X none = X := ite_eq_left hab
      rw [h2, gateAvg_none, h1, gateAvg_true_g hq, gateAvg_false_g hq, move_self X hab.symm, move_self X hab]
      show X.g x - moveRate q * X.g x - moveRate q * X.g x = (1 - 2 * moveRate q) * X.g x
      ring
    · refine ⟨(1 - eta q) / 2, by linarith [eta_lt_one' hq], funext fun x => ?_⟩
      have h1 : gateAvg q e X.g x = (1 - eta q) / 2 * (X.merge (X.l e.fst) (X.l e.snd)).g x +
          eta q / 2 * (X.move e.fst (X.l e.snd)).g x + eta q / 2 * (X.move e.snd (X.l e.fst)).g x :=
        congrFun (SLab.gate_split hq X e hab) x
      have h2 : stepLab e X none = X.merge (X.l e.fst) (X.l e.snd) := ite_eq_right hab
      rw [h2, gateAvg_none, h1, gateAvg_true_g hq, gateAvg_false_g hq, eta_eq]
      show (1 - 2 * moveRate q) / 2 * (X.merge (X.l e.fst) (X.l e.snd)).g x +
          2 * moveRate q / 2 * (X.move e.fst (X.l e.snd)).g x + 2 * moveRate q / 2 * (X.move e.snd (X.l e.fst)).g x -
          moveRate q * (X.move e.snd (X.l e.fst)).g x - moveRate q * (X.move e.fst (X.l e.snd)).g x =
        (1 - 2 * moveRate q) / 2 * (X.merge (X.l e.fst) (X.l e.snd)).g x
      ring
  · refine ⟨moveRate q, (moveRate_pos hq).le, funext fun x => ?_⟩
    cases b
    · exact gateAvg_false_g hq e X x
    · exact gateAvg_true_g hq e X x

/-- The blocks at the end of a word. -/
def endLab : (W : List (Gate n)) → Outs W → SLab n → SLab n
  | [], _, X => X
  | e :: W, ω, X => endLab W (Outs.tail ω) (stepLab e X (Outs.head ω))

theorem forward_g (hq : 1 < q) : ∀ (W : List (Gate n)) (ω : Outs W) (X : SLab n),
    ∃ c : ℝ, 0 ≤ c ∧ forward q W ω X.g = c • (endLab W ω X).g
  | [], _, X => ⟨1, zero_le_one, (one_smul ℝ X.g).symm⟩
  | e :: W, ω, X => by
    obtain ⟨c, hc, h1⟩ := gateAvg_rateMul_g hq e X (Outs.head ω)
    obtain ⟨c', hc', h2⟩ := forward_g hq W (Outs.tail ω) (stepLab e X (Outs.head ω))
    refine ⟨c * c', mul_nonneg hc hc', ?_⟩
    have h3 : forward q (e :: W) ω X.g = (c * c') • (endLab W (Outs.tail ω) (stepLab e X (Outs.head ω))).g := by
      rw [forward_cons, h1, map_smul, h2, smul_smul]
    exact h3

/-! ## Normalised states -/

theorem one_add_pos (hq : 1 < q) (t : Bool) {m : ℕ} (hm : 1 ≤ m) : 0 < 1 + spin t * q⁻¹ ^ m := by
  have hq0 : 0 < q := by linarith
  have h0 : 0 < q⁻¹ ^ m := pow_pos (inv_pos.2 hq0) m
  have h1 : q⁻¹ ^ m < 1 :=
    calc q⁻¹ ^ m ≤ q⁻¹ ^ 1 := pow_le_pow_of_le_one (inv_pos.2 hq0).le (inv_le_one_of_one_le₀ hq.le) hm
      _ = q⁻¹ := pow_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hq
  rcases spin_cases t with h | h
  · rw [h]
    linarith
  · rw [h]
    linarith

/-- The state of the signed blocks `X`: the product over the non-empty blocks of `(1 + t χ)/(1 + t q^{-size})`. -/
def labelState (q : ℝ) (X : SLab n) (x : Config n) : ℝ :=
  ∏ k ∈ univ.image X.l, (1 + spin (X.t k) * charF (X.fib k) x) / (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card)

theorem one_le_card_fib (X : SLab n) {k : Fin n} (hk : k ∈ univ.image X.l) : 1 ≤ (X.fib k).card := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hk
  exact Finset.card_pos.2 ⟨i, SLab.mem_fib.2 hi⟩

theorem fib_disjoint (X : SLab n) {a b : Fin n} (h : a ≠ b) : Disjoint (X.fib a) (X.fib b) :=
  Finset.disjoint_left.2 fun _ h1 h2 => h ((SLab.mem_fib.1 h1).symm.trans (SLab.mem_fib.1 h2))

theorem charF_empty (x : Config n) : charF (∅ : Finset (Fin n)) x = 1 := Finset.prod_empty

theorem sum_piWeight_charF (q : ℝ) (T : Finset (Fin n)) : ∑ x, piWeight q x * charF T x = q⁻¹ ^ T.card := by
  have h1 : ∀ x : Config n, piWeight q x * charF T x =
      ∏ i, (1 + spin (x i) / q) / 2 * (if i ∈ T then spin (x i) else 1) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => (1 + spin b / q) / 2 * (if i ∈ T then spin b else 1))
  rw [Fintype.piFinset_univ] at h2
  have h3 : ∀ i, ∑ b, (1 + spin b / q) / 2 * (if i ∈ T then spin b else 1) = if i ∈ T then 1 / q else 1 := by
    intro i
    have s1 : spin true = 1 := rfl
    have s2 : spin false = -1 := rfl
    by_cases hi : i ∈ T
    · have k : ∀ b, (1 + spin b / q) / 2 * (if i ∈ T then spin b else 1) = (1 + spin b / q) / 2 * spin b := by
        intro b
        rw [ite_eq_left hi]
      rw [Finset.sum_congr rfl fun b _ => k b, Fintype.sum_bool, s1, s2, ite_eq_left hi]
      ring
    · have k : ∀ b, (1 + spin b / q) / 2 * (if i ∈ T then spin b else 1) = (1 + spin b / q) / 2 := by
        intro b
        rw [ite_eq_right hi, mul_one]
      rw [Finset.sum_congr rfl fun b _ => k b, Fintype.sum_bool, s1, s2, ite_eq_right hi]
      ring
  calc ∑ x, piWeight q x * charF T x
      = ∑ x : Config n, ∏ i, (1 + spin (x i) / q) / 2 * (if i ∈ T then spin (x i) else 1) :=
        Finset.sum_congr rfl fun x _ => h1 x
    _ = ∏ i, ∑ b, (1 + spin b / q) / 2 * (if i ∈ T then spin b else 1) := h2.symm
    _ = ∏ i, (if i ∈ T then 1 / q else 1) := Finset.prod_congr rfl fun i _ => h3 i
    _ = q⁻¹ ^ T.card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, one_div]

theorem sum_charF_mul_prod (q : ℝ) (X : SLab n) (K : Finset (Fin n)) :
    ∀ T : Finset (Fin n), (∀ k ∈ K, Disjoint T (X.fib k)) →
      ∑ y, piWeight q y * (charF T y * ∏ k ∈ K, (1 + spin (X.t k) * charF (X.fib k) y)) =
        q⁻¹ ^ T.card * ∏ k ∈ K, (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card) := by
  induction K using Finset.induction_on with
  | empty =>
    intro T _
    simp only [Finset.prod_empty, mul_one]
    exact sum_piWeight_charF q T
  | insert a s ha ih =>
    intro T hT
    have hTa : Disjoint T (X.fib a) := hT a (Finset.mem_insert_self a s)
    have hTs : ∀ k ∈ s, Disjoint T (X.fib k) := fun k hk => hT k (Finset.mem_insert_of_mem hk)
    have hU : ∀ k ∈ s, Disjoint (T ∪ X.fib a) (X.fib k) := by
      intro k hk
      have hak : a ≠ k := fun h => ha (by rw [h]; exact hk)
      exact Finset.disjoint_union_left.2 ⟨hTs k hk, fib_disjoint X hak⟩
    have hc : (T ∪ X.fib a).card = T.card + (X.fib a).card := Finset.card_union_of_disjoint hTa
    have hchi : ∀ y, charF (T ∪ X.fib a) y = charF T y * charF (X.fib a) y := fun y => Finset.prod_union hTa
    have h1 := ih T hTs
    have h2 := ih (T ∪ X.fib a) hU
    rw [hc, pow_add] at h2
    have h3 : ∀ y, piWeight q y * (charF T y * ∏ k ∈ insert a s, (1 + spin (X.t k) * charF (X.fib k) y)) =
        piWeight q y * (charF T y * ∏ k ∈ s, (1 + spin (X.t k) * charF (X.fib k) y)) + spin (X.t a) *
          (piWeight q y * (charF (T ∪ X.fib a) y * ∏ k ∈ s, (1 + spin (X.t k) * charF (X.fib k) y))) := by
      intro y
      rw [Finset.prod_insert ha, hchi y]
      ring
    rw [Finset.sum_congr rfl fun y _ => h3 y, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, Finset.prod_insert ha]
    ring

/-- The states are normalised. -/
theorem sum_labelState (hq : 1 < q) (X : SLab n) : ∑ y, piWeight q y * labelState q X y = 1 := by
  have hB : ∏ k ∈ univ.image X.l, (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card) ≠ 0 :=
    (Finset.prod_pos fun k hk => one_add_pos hq (X.t k) (one_le_card_fib X hk)).ne'
  have h := sum_charF_mul_prod q X (univ.image X.l) ∅ fun k _ => Finset.disjoint_empty_left _
  have h' : ∀ y, piWeight q y * labelState q X y =
      piWeight q y * (charF ∅ y * ∏ k ∈ univ.image X.l, (1 + spin (X.t k) * charF (X.fib k) y)) /
        ∏ k ∈ univ.image X.l, (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card) := by
    intro y
    rw [labelState, Finset.prod_div_distrib, charF_empty, one_mul, mul_div_assoc]
  rw [Finset.sum_congr rfl fun y _ => h' y, ← Finset.sum_div, h, Finset.card_empty, pow_zero, one_mul, div_self hB]

theorem g_eq_labelState (hq : 1 < q) (X : SLab n) : ∃ c : ℝ, 0 ≤ c ∧ X.g = c • labelState q X := by
  have hpos : ∀ k ∈ univ.image X.l, 0 < 1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card :=
    fun k hk => one_add_pos hq (X.t k) (one_le_card_fib X hk)
  refine ⟨(∏ k ∈ univ \ univ.image X.l, (1 + spin (X.t k))) *
    ∏ k ∈ univ.image X.l, (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card), ?_, funext fun x => ?_⟩
  · refine mul_nonneg (Finset.prod_nonneg fun k _ => ?_) (Finset.prod_nonneg fun k hk => (hpos k hk).le)
    rcases spin_cases (X.t k) with h | h <;> rw [h] <;> norm_num
  · have h1 : ∏ k ∈ univ \ univ.image X.l, (1 + spin (X.t k) * charF (X.fib k) x) =
        ∏ k ∈ univ \ univ.image X.l, (1 + spin (X.t k)) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k ∉ univ.image X.l := (Finset.mem_sdiff.1 hk).2
      have hf : X.fib k = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
        exact hk' (Finset.mem_image.2 ⟨i, Finset.mem_univ i, SLab.mem_fib.1 hi⟩)
      rw [hf, charF_empty, mul_one]
    have h2 : ∏ k ∈ univ.image X.l, (1 + spin (X.t k) * charF (X.fib k) x) =
        (∏ k ∈ univ.image X.l, (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card)) * labelState q X x := by
      rw [labelState, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      exact (div_mul_cancel₀ (1 + spin (X.t k) * charF (X.fib k) x) (hpos k hk).ne').symm.trans (mul_comm _ _)
    have h3 : X.g x = (∏ k ∈ univ \ univ.image X.l, (1 + spin (X.t k) * charF (X.fib k) x)) *
        ∏ k ∈ univ.image X.l, (1 + spin (X.t k) * charF (X.fib k) x) :=
      (Finset.prod_sdiff (Finset.subset_univ (univ.image X.l))).symm
    rw [Pi.smul_apply, smul_eq_mul, h3, h1, h2, ← mul_assoc]

theorem pointDensity_eq (hq : 1 < q) (b : Config n) :
    pointDensity q b = (2 ^ n * piWeight q b)⁻¹ • (SLab.init b).g := by
  funext y
  show pointDensity q b y = (2 ^ n * piWeight q b)⁻¹ * (SLab.init b).g y
  rw [SLab.init_g]
  by_cases h : y = b
  · have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    rw [h, pointDensity_self, ite_eq_left (rfl : b = b), mul_one, mul_inv, mul_comm ((2 : ℝ) ^ n)⁻¹, mul_assoc,
      inv_mul_cancel₀ h2, mul_one]
  · rw [pointDensity_of_ne q h, ite_eq_right h, mul_zero, mul_zero]

/-- The part of the outcomes `ω` in the density that starts at `b`. -/
theorem forward_point (hq : 1 < q) (W : List (Gate n)) (ω : Outs W) (b : Config n) :
    forward q W ω (pointDensity q b) = chance q W ω b • labelState q (endLab W ω (SLab.init b)) := by
  obtain ⟨c, -, h1⟩ := forward_g hq W ω (SLab.init b)
  obtain ⟨c', -, h2⟩ := g_eq_labelState hq (endLab W ω (SLab.init b))
  have h3 : forward q W ω (pointDensity q b) =
      ((2 ^ n * piWeight q b)⁻¹ * c * c') • labelState q (endLab W ω (SLab.init b)) := by
    rw [pointDensity_eq hq, map_smul, h1, h2, smul_smul, smul_smul]
  have h4 : ∑ x, piWeight q x * forward q W ω (pointDensity q b) x = chance q W ω b := by
    rw [sum_forward]
    exact sum_mul_pointDensity hq (chance q W ω) b
  have h5 : ∑ x, piWeight q x * forward q W ω (pointDensity q b) x = (2 ^ n * piWeight q b)⁻¹ * c * c' := by
    have h6 : ∀ x, piWeight q x * forward q W ω (pointDensity q b) x = (2 ^ n * piWeight q b)⁻¹ * c * c' *
        (piWeight q x * labelState q (endLab W ω (SLab.init b)) x) := by
      intro x
      rw [h3, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun x _ => h6 x, ← Finset.mul_sum, sum_labelState hq, mul_one]
  rw [h3, ← h5, h4]

/-- **The density after a word is a mixture over the lists of outcomes.** -/
theorem act_point (hq : 1 < q) (W : List (Gate n)) (b x : Config n) :
    act q W (pointDensity q b) x = ∑ ω, chance q W ω b * labelState q (endLab W ω (SLab.init b)) x := by
  rw [act_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [forward_point hq, Pi.smul_apply, smul_eq_mul]

/-! ## Blocks and tracked sets as functions of the outcomes -/

/-- The labels of the blocks after one gate. -/
def labStep (e : Gate n) (l : Fin n → Fin n) : Outcome → Fin n → Fin n
  | some true => fun s => l (relabel e.snd e.fst s)
  | some false => fun s => l (relabel e.fst e.snd s)
  | none => fun s => if l s = l e.fst then l e.snd else l s

/-- The labels of the blocks at the end of a word. -/
def endLabels : (W : List (Gate n)) → Outs W → (Fin n → Fin n) → Fin n → Fin n
  | [], _, l => l
  | e :: W, ω, l => endLabels W (Outs.tail ω) (labStep e l (Outs.head ω))

theorem relabel_left (u v : Fin n) : relabel u v u = v := Function.update_self _ _ _

theorem relabel_ne {u v i : Fin n} (h : i ≠ u) : relabel u v i = i := Function.update_of_ne h _ _

private theorem update_eq_relabel (l : Fin n → Fin n) (i j : Fin n) :
    Function.update l i (l j) = fun s => l (relabel i j s) := by
  funext s
  by_cases h : s = i
  · rw [h, Function.update_self, relabel_left]
  · rw [Function.update_of_ne h, relabel_ne h]

theorem stepLab_l (e : Gate n) (X : SLab n) (o : Outcome) : (stepLab e X o).l = labStep e X.l o := by
  rcases o with _ | b
  · by_cases h : X.l e.fst = X.l e.snd
    · have h1 : stepLab e X none = X := ite_eq_left h
      rw [h1]
      funext s
      show X.l s = if X.l s = X.l e.fst then X.l e.snd else X.l s
      by_cases hs : X.l s = X.l e.fst
      · rw [ite_eq_left hs, hs, h]
      · rw [ite_eq_right hs]
    · have h1 : stepLab e X none = X.merge (X.l e.fst) (X.l e.snd) := ite_eq_right h
      rw [h1]
      rfl
  · cases b
    · exact update_eq_relabel X.l e.fst e.snd
    · exact update_eq_relabel X.l e.snd e.fst

/-- The blocks at the end depend on the outcomes only, not on the labels at the start. -/
theorem endLab_l : ∀ (W : List (Gate n)) (ω : Outs W) (X : SLab n), (endLab W ω X).l = endLabels W ω X.l
  | [], _, _ => rfl
  | e :: W, ω, X => by
    show (endLab W (Outs.tail ω) (stepLab e X (Outs.head ω))).l =
      endLabels W (Outs.tail ω) (labStep e X.l (Outs.head ω))
    rw [endLab_l W, stepLab_l]

/-- A set followed through one gate. -/
def trackStep (e : Gate n) (o : Outcome) (D : Finset (Fin n)) : Finset (Fin n) :=
  match o with
  | some true => pullback D e.snd e.fst
  | some false => pullback D e.fst e.snd
  | none => if e.fst ∈ D ∨ e.snd ∈ D then insert e.fst (insert e.snd D) else D

/-- A set followed through a word. -/
def track : (W : List (Gate n)) → Outs W → Finset (Fin n) → Finset (Fin n)
  | [], _, D => D
  | e :: W, ω, D => track W (Outs.tail ω) (trackStep e (Outs.head ω) D)

/-- All sites of `D` have the same label. -/
def OneBlock (l : Fin n → Fin n) (D : Finset (Fin n)) : Prop := ∀ i ∈ D, ∀ j ∈ D, l i = l j

theorem mem_pullback_iff (T : Finset (Fin n)) (u v i : Fin n) : i ∈ pullback T u v ↔ relabel u v i ∈ T :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- After a merge, a set inside one block that the gate meets has the label of the second site. -/
theorem labStep_none_eq {e : Gate n} {l : Fin n → Fin n} {D : Finset (Fin n)} (h : OneBlock l D)
    (hc : e.fst ∈ D ∨ e.snd ∈ D) {s : Fin n} (hs : s ∈ trackStep e none D) : labStep e l none s = l e.snd := by
  have hs' : s ∈ insert e.fst (insert e.snd D) := by
    have h1 : trackStep e none D = insert e.fst (insert e.snd D) := ite_eq_left hc
    rwa [h1] at hs
  show (if l s = l e.fst then l e.snd else l s) = l e.snd
  by_cases h1 : l s = l e.fst
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    rcases Finset.mem_insert.1 hs' with h2 | h2
    · exact absurd (congrArg l h2) h1
    · rcases Finset.mem_insert.1 h2 with h3 | h3
      · rw [h3]
      · rcases hc with h4 | h4
        · exact absurd (h s h3 _ h4) h1
        · exact h s h3 _ h4

/-- Fact (a): a set inside one block stays inside one block. -/
theorem oneBlock_step (e : Gate n) (o : Outcome) {l : Fin n → Fin n} {D : Finset (Fin n)} (h : OneBlock l D) :
    OneBlock (labStep e l o) (trackStep e o D) := by
  rcases o with _ | b
  · by_cases hc : e.fst ∈ D ∨ e.snd ∈ D
    · intro i hi j hj
      rw [labStep_none_eq h hc hi, labStep_none_eq h hc hj]
    · have h1 : trackStep e none D = D := ite_eq_right hc
      rw [h1]
      intro i hi j hj
      show (if l i = l e.fst then l e.snd else l i) = if l j = l e.fst then l e.snd else l j
      rw [h i hi j hj]
  · cases b
    · intro i hi j hj
      exact h _ ((mem_pullback_iff D e.fst e.snd i).1 hi) _ ((mem_pullback_iff D e.fst e.snd j).1 hj)
    · intro i hi j hj
      exact h _ ((mem_pullback_iff D e.snd e.fst i).1 hi) _ ((mem_pullback_iff D e.snd e.fst j).1 hj)

theorem oneBlock_track : ∀ (W : List (Gate n)) (ω : Outs W) (l : Fin n → Fin n) (D : Finset (Fin n)),
    OneBlock l D → OneBlock (endLabels W ω l) (track W ω D)
  | [], _, _, _, h => h
  | e :: W, ω, _, _, h => oneBlock_track W (Outs.tail ω) _ _ (oneBlock_step e (Outs.head ω) h)

/-- Following a set respects inclusions. -/
theorem trackStep_mono (e : Gate n) (o : Outcome) {D U : Finset (Fin n)} (h : D ⊆ U) :
    trackStep e o D ⊆ trackStep e o U := by
  rcases o with _ | b
  · have h1 : ∀ {T : Finset (Fin n)}, e.fst ∈ T ∨ e.snd ∈ T →
        trackStep e none T = insert e.fst (insert e.snd T) := fun hc => ite_eq_left hc
    have h2 : ∀ {T : Finset (Fin n)}, ¬(e.fst ∈ T ∨ e.snd ∈ T) → trackStep e none T = T := fun hc => ite_eq_right hc
    by_cases hD : e.fst ∈ D ∨ e.snd ∈ D
    · have hU : e.fst ∈ U ∨ e.snd ∈ U := hD.imp (fun hi => h hi) fun hi => h hi
      rw [h1 hD, h1 hU]
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ h)
    · rw [h2 hD]
      by_cases hU : e.fst ∈ U ∨ e.snd ∈ U
      · rw [h1 hU]
        exact fun s hs => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h hs))
      · rw [h2 hU]
        exact h
  · cases b
    · intro s hs
      exact (mem_pullback_iff U e.fst e.snd s).2 (h ((mem_pullback_iff D e.fst e.snd s).1 hs))
    · intro s hs
      exact (mem_pullback_iff U e.snd e.fst s).2 (h ((mem_pullback_iff D e.snd e.fst s).1 hs))

theorem track_mono : ∀ (W : List (Gate n)) (ω : Outs W) (D U : Finset (Fin n)), D ⊆ U → track W ω D ⊆ track W ω U
  | [], _, _, _, h => h
  | e :: W, ω, _, _, h => track_mono W (Outs.tail ω) _ _ (trackStep_mono e (Outs.head ω) h)

/-- Fact (b): a family of sets that covers all sites covers them after one gate. -/
theorem trackStep_cover {ι : Type*} (e : Gate n) (o : Outcome) {D : ι → Finset (Fin n)} (h : ∀ i, ∃ y, i ∈ D y) :
    ∀ i, ∃ y, i ∈ trackStep e o (D y) := by
  intro i
  rcases o with _ | b
  · obtain ⟨y, hy⟩ := h i
    refine ⟨y, ?_⟩
    show i ∈ if e.fst ∈ D y ∨ e.snd ∈ D y then insert e.fst (insert e.snd (D y)) else D y
    by_cases hc : e.fst ∈ D y ∨ e.snd ∈ D y
    · rw [ite_eq_left hc]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
    · rw [ite_eq_right hc]
      exact hy
  · cases b
    · obtain ⟨y, hy⟩ := h (relabel e.fst e.snd i)
      exact ⟨y, (mem_pullback_iff (D y) e.fst e.snd i).2 hy⟩
    · obtain ⟨y, hy⟩ := h (relabel e.snd e.fst i)
      exact ⟨y, (mem_pullback_iff (D y) e.snd e.fst i).2 hy⟩

theorem track_cover {ι : Type*} : ∀ (W : List (Gate n)) (ω : Outs W) (D : ι → Finset (Fin n)),
    (∀ i, ∃ y, i ∈ D y) → ∀ i, ∃ y, i ∈ track W ω (D y)
  | [], _, _, h => h
  | e :: W, ω, _, h => track_cover W (Outs.tail ω) _ (trackStep_cover e (Outs.head ω) h)

/-- A gate that has both ends in `D` or none does not change `D`. -/
theorem trackStep_eq_self {e : Gate n} {D : Finset (Fin n)} (h : e.fst ∈ D ↔ e.snd ∈ D) (o : Outcome) :
    trackStep e o D = D := by
  rcases o with _ | b
  · show (if e.fst ∈ D ∨ e.snd ∈ D then insert e.fst (insert e.snd D) else D) = D
    by_cases h1 : e.fst ∈ D
    · rw [ite_eq_left (Or.inl h1), Finset.insert_eq_of_mem (h.1 h1), Finset.insert_eq_of_mem h1]
    · have h2 : ¬(e.fst ∈ D ∨ e.snd ∈ D) := fun h3 => h3.elim h1 fun h4 => h1 (h.2 h4)
      rw [ite_eq_right h2]
  · cases b
    · ext s
      refine (mem_pullback_iff D e.fst e.snd s).trans ?_
      by_cases hs : s = e.fst
      · rw [hs, relabel_left]
        exact h.symm
      · rw [relabel_ne hs]
    · ext s
      refine (mem_pullback_iff D e.snd e.fst s).trans ?_
      by_cases hs : s = e.snd
      · rw [hs, relabel_left]
        exact h
      · rw [relabel_ne hs]

end BlockEquilibration.Collision

end
