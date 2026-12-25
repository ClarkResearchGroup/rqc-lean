import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters

/-!
# How a gate changes the ratio under one pair flip

`FlipLe f e w` says that flipping both signs of the pair `e` lowers the function `f` at most by the factor `w`. A gate
acts on functions of the labels by `f ↦ gateKernel q e *ᵥ f`, a weighted mean of `f x` and `f (e.flip x)`
(`mulVec_gate_eq`). The effect on the bounds `FlipLe`, on every graph and for every order of the gates:

* `flipLe_gate_self`: after a gate on `e` the function does not change under the flip of `e`;
* `flipLe_gate_of_disjoint`: a gate on a pair disjoint from `e'` keeps the bound for `e'`;
* `flipLe_gate_of_share`: a gate on a pair `e` that shares one site with `e'` multiplies the bound for `e'` by
  `flipGain (eta q) w = 1 - η (1 - w)/(1 + w)`, where `w` is the bound for `e` before the gate and `η = 2q/(q² + 1)`.

A quotient of two sums with positive terms is at most the largest quotient of terms, so nothing is lost by the mean
over the other sites. This is why the rate is `η` and not `θ = 4q/(q + 1)²`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- Flipping the pair `e` lowers `f` at most by the factor `w`. -/
def FlipLe (f : Config n → ℝ) (e : Gate n) (w : ℝ) : Prop := ∀ x, w * f (e.flip x) ≤ f x

theorem FlipLe.mono {f : Config n → ℝ} {e : Gate n} {w w' : ℝ} (hf : ∀ x, 0 ≤ f x) (h : FlipLe f e w)
    (hw : w' ≤ w) : FlipLe f e w' := fun x =>
  (mul_le_mul_of_nonneg_right hw (hf _)).trans (h x)

/-- The factor by which a gate lowers the bound of a neighbouring pair. -/
def flipGain (r w : ℝ) : ℝ := 1 - r * ((1 - w) / (1 + w))

theorem flipGain_one (r : ℝ) : flipGain r 1 = 1 := by simp [flipGain]

theorem flipGain_le_one {r w : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ w) (h1 : w ≤ 1) : flipGain r w ≤ 1 := by
  have : 0 ≤ r * ((1 - w) / (1 + w)) := mul_nonneg hr (div_nonneg (by linarith) (by linarith))
  unfold flipGain
  linarith

theorem flipGain_nonneg {r w : ℝ} (hr1 : r ≤ 1) (h0 : 0 ≤ w) (h1 : w ≤ 1) : 0 ≤ flipGain r w := by
  have h2 : (1 - w) / (1 + w) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h3 : 0 ≤ (1 - w) / (1 + w) := div_nonneg (by linarith) (by linarith)
  have := (mul_le_of_le_one_left h3 hr1).trans h2
  unfold flipGain
  linarith

theorem eta_nonneg {q : ℝ} (hq : 1 < q) : 0 ≤ eta q := by
  unfold eta
  positivity

theorem eta_le_one {q : ℝ} (hq : 1 < q) : eta q ≤ 1 := by
  unfold eta
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (q - 1)]

/-! ## The mean over one gate -/

theorem flip_comm (e e' : Gate n) (x : Config n) : e.flip (e'.flip x) = e'.flip (e.flip x) := by
  funext k
  by_cases h : k = e.fst ∨ k = e.snd <;> by_cases h' : k = e'.fst ∨ k = e'.snd <;> simp [Gate.flip, h, h']

/-- The bias of a gate at the label `x`: `1` or `-1` if the two signs agree, and `0` otherwise. -/
def bias (e : Gate n) (x : Config n) : ℝ := (spin (x e.fst) + spin (x e.snd)) / 2

/-- One gate, as a mean of the two values with weights `(1 ± η · bias)/2`. -/
theorem mulVec_gate_eq {q : ℝ} (hq : 1 < q) (e : Gate n) (f : Config n → ℝ) (x : Config n) :
    (gateKernel q e).mulVec f x =
      ((f x + f (e.flip x)) + eta q * bias e x * (f x - f (e.flip x))) / 2 := by
  have hR : 0 < ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW q (x i) :=
    Finset.prod_pos fun i _ => siteW_pos hq (x i)
  rw [mulVec_gate, piWeight_split q e x, piWeight_split_flip q e x]
  generalize (∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW q (x i)) = R at hR ⊢
  generalize f x = A
  generalize f (e.flip x) = B
  unfold bias
  generalize x e.fst = s
  generalize x e.snd = t
  have hden : siteW q s * siteW q t * R + siteW q (!s) * siteW q (!t) * R ≠ 0 := by
    have := siteW_pos hq s
    have := siteW_pos hq t
    have := siteW_pos hq (!s)
    have := siteW_pos hq (!t)
    positivity
  rw [div_eq_iff hden]
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
  have hT := siteW_true hq
  have hF := siteW_false hq
  cases s <;> cases t <;>
    simp only [Bool.not_true, Bool.not_false, hT, hF, spin, Bool.false_eq_true, ite_true, ite_false, eta] <;>
    field_simp <;> ring

theorem abs_bias_le (e : Gate n) (x : Config n) : |bias e x| ≤ 1 := by
  unfold bias
  cases x e.fst <;> cases x e.snd <;> norm_num [spin]

/-- The mean is monotone in the two values. -/
theorem mean_le_mean {t A B A' B' : ℝ} (ht : |t| ≤ 1) (hA : A' ≤ A) (hB : B' ≤ B) :
    ((A' + B') + t * (A' - B')) / 2 ≤ ((A + B) + t * (A - B)) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  nlinarith only [mul_nonneg (by linarith : 0 ≤ 1 + t) (sub_nonneg.2 hA),
    mul_nonneg (by linarith : 0 ≤ 1 - t) (sub_nonneg.2 hB)]

theorem abs_eta_mul_bias_le {q : ℝ} (hq : 1 < q) (e : Gate n) (x : Config n) : |eta q * bias e x| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (eta_nonneg hq)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (eta_le_one hq)).trans (abs_bias_le e x)

theorem mulVec_gate_nonneg {q : ℝ} (hq : 1 < q) (e : Gate n) {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : Config n) : 0 ≤ (gateKernel q e).mulVec f x := by
  rw [mulVec_gate_eq hq]
  have := mean_le_mean (abs_eta_mul_bias_le hq e x) (hf x) (hf (e.flip x))
  simpa using this

/-! ## The three cases -/

theorem flipLe_gate_self (q : ℝ) (e : Gate n) (f : Config n → ℝ) :
    FlipLe ((gateKernel q e).mulVec f) e 1 := by
  intro x
  rw [one_mul, mulVec_gate, mulVec_gate, flip_flip]
  apply le_of_eq
  congr 1 <;> ring

/-- Two values with the weights of the label `x`, against the values at the flipped label with the same weights. -/
theorem mul_mean_le {q w : ℝ} (hq : 1 < q) {f : Config n → ℝ} {e e' : Gate n} (h : FlipLe f e' w) (x : Config n) :
    w * (((f (e'.flip x) + f (e.flip (e'.flip x))) +
      eta q * bias e x * (f (e'.flip x) - f (e.flip (e'.flip x)))) / 2) ≤ (gateKernel q e).mulVec f x := by
  rw [mulVec_gate_eq hq]
  have h2 : w * f (e.flip (e'.flip x)) ≤ f (e.flip x) := by
    rw [flip_comm]
    exact h _
  refine le_trans (le_of_eq ?_) (mean_le_mean (abs_eta_mul_bias_le hq e x) (h x) h2)
  ring

theorem flipLe_gate_of_disjoint {q w : ℝ} (hq : 1 < q) {f : Config n → ℝ} {e e' : Gate n}
    (h1 : ¬ (e.fst = e'.fst ∨ e.fst = e'.snd)) (h2 : ¬ (e.snd = e'.fst ∨ e.snd = e'.snd)) (h : FlipLe f e' w) :
    FlipLe ((gateKernel q e).mulVec f) e' w := by
  intro x
  have hb : bias e (e'.flip x) = bias e x := by simp [bias, Gate.flip, h1, h2]
  rw [mulVec_gate_eq hq e f (e'.flip x), hb]
  exact mul_mean_le hq h x

/-- Two positive numbers whose quotient is between `w` and `1/w`. -/
theorem abs_sub_le_of_ratio {w A B : ℝ} (h0 : 0 ≤ w) (hAB : w * B ≤ A) (hBA : w * A ≤ B) :
    |A - B| ≤ (1 - w) / (1 + w) * (A + B) := by
  have hw : 0 < 1 + w := by linarith
  rw [div_mul_eq_mul_div, abs_le, ← neg_div, div_le_iff₀ hw, le_div_iff₀ hw]
  constructor <;> nlinarith only [hAB, hBA]

/-- The scalar inequality behind `flipLe_gate_of_share`: `b` and `b'` are the biases at the two labels. -/
theorem flipGain_mul_mean_le {r w A B b b' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : w * B ≤ A) (hBA : w * A ≤ B)
    (hb : b = 0 ∧ |b'| ≤ 1 ∨ b' = 0 ∧ |b| ≤ 1) :
    flipGain r w * (((A + B) + r * b' * (A - B)) / 2) ≤ ((A + B) + r * b * (A - B)) / 2 := by
  have hd := abs_sub_le_of_ratio h0 hAB hBA
  have hg0 := flipGain_nonneg hr1 h0 h1
  have key : ∀ c : ℝ, |c| ≤ 1 → |r * c * (A - B)| ≤ r * ((1 - w) / (1 + w)) * (A + B) := by
    intro c hc
    rw [abs_mul, abs_mul, abs_of_nonneg hr0, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr0
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hd
  unfold flipGain at hg0 ⊢
  generalize r * ((1 - w) / (1 + w)) = κ at hg0 key ⊢
  rcases hb with ⟨rfl, hb'⟩ | ⟨rfl, hb⟩
  · have h2 := (abs_le.1 (key b' hb')).2
    have h3 := mul_le_mul_of_nonneg_left h2 hg0
    have h4 : 0 ≤ κ ^ 2 * (A + B) := by positivity
    rw [mul_zero, zero_mul]
    linarith only [h3, h4]
  · have h2 := (abs_le.1 (key b hb)).1
    rw [mul_zero, zero_mul]
    linarith only [h2]

theorem flipLe_gate_of_share {q w w' : ℝ} (hq : 1 < q) {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) {e e' : Gate n}
    (hs : (e.fst = e'.fst ∨ e.fst = e'.snd) ∧ ¬ (e.snd = e'.fst ∨ e.snd = e'.snd) ∨
      ¬ (e.fst = e'.fst ∨ e.fst = e'.snd) ∧ (e.snd = e'.fst ∨ e.snd = e'.snd))
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (hw' : 0 ≤ w') (h : FlipLe f e w) (h' : FlipLe f e' w') :
    FlipLe ((gateKernel q e).mulVec f) e' (w' * flipGain (eta q) w) := by
  intro x
  have hb : bias e x = 0 ∧ |bias e (e'.flip x)| ≤ 1 ∨ bias e (e'.flip x) = 0 ∧ |bias e x| ≤ 1 := by
    have hx := abs_bias_le e x
    have hx' := abs_bias_le e (e'.flip x)
    have : bias e x = 0 ∨ bias e (e'.flip x) = 0 := by
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [bias, Gate.flip, a, b, ite_true, ite_false] <;>
        cases x e.fst <;> cases x e.snd <;> norm_num [spin]
    exact this.imp (fun t => ⟨t, hx'⟩) (fun t => ⟨t, hx⟩)
  refine le_trans ?_ (mul_mean_le hq h' x)
  rw [mulVec_gate_eq hq e f (e'.flip x), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hw'
  refine flipGain_mul_mean_le (eta_nonneg hq) (eta_le_one hq) h0 h1 (hf _) (hf _) (h _) ?_ hb
  have := h (e.flip (e'.flip x))
  rwa [flip_flip] at this

end BlockEquilibration

end
