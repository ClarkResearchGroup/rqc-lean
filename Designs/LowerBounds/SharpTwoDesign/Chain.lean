import Mathlib

/-!
# A lower-tail bound for a chain that grows from a small start

Let `K` be an averaging operator (one step of a Markov chain) and `w` a function of the state with values `1` or at
least `2`. Suppose that for every state

* `w` grows in the mean at most by the factor `μ`, and from `w = 1` its mean is at most `2 - κ`;
* the distance to a level `ws` contracts in the mean at most by the factor `ρ`: `ρ (ws - w) ≤ ws - K w`;
* the variance of `w` after one step is at most `v`.

Started at `w = 1`, the chain then stays at `1` for `g` steps with probability at least `κ^g`, is still below `ws - y0`
after `s` more steps with probability at least `1/2` if `μ^s` is small enough, and is still below `ws - θ` after `r`
more steps with probability at least `3/4` if `ρ^r y0 ≥ 2 θ` and `θ²` is large compared with `v / (1 - ρ²)`.

## Main definitions

* `IsMarkov P K`: `K` is linear, maps constants to themselves, and is monotone on the states with `P`.

## Main results

* `IsMarkov.sq_step`, `IsMarkov.sq_iterate`: the function `max (c - a z) 0 ^ 2` after one step and after `r` steps.
* `chain_tail`: the probability of `w ≤ ws - θ` after `g + s + r` steps is at least `(3/8) κ^g`.
-/

noncomputable section

namespace StrongDesign.SharpLower

variable {Ω : Type*} {P : Ω → Prop} {K : (Ω → ℝ) → Ω → ℝ}

/-- `K` is an averaging operator: `K f x` is the mean of `f` after one step from `x`. The states with `P` are closed
under the steps. -/
structure IsMarkov (P : Ω → Prop) (K : (Ω → ℝ) → Ω → ℝ) : Prop where
  mono : ∀ f g : Ω → ℝ, (∀ x, P x → f x ≤ g x) → ∀ x, P x → K f x ≤ K g x
  const : ∀ (c : ℝ) (x : Ω), K (fun _ => c) x = c
  linear : ∀ (a b : ℝ) (f g : Ω → ℝ) (x : Ω), K (fun y => a * f y + b * g y) x = a * K f x + b * K g x

theorem max_sq_le {t B : ℝ} (h : t ≤ B) : (max t 0) ^ 2 ≤ B ^ 2 := by
  rcases le_total t 0 with h0 | h0
  · rw [max_eq_right h0, zero_pow two_ne_zero]
    exact sq_nonneg B
  · rw [max_eq_left h0]
    exact pow_le_pow_left₀ h0 h 2

namespace IsMarkov

theorem affine (h : IsMarkov P K) (a b : ℝ) (f : Ω → ℝ) (x : Ω) : K (fun y => a * f y + b) x = a * K f x + b := by
  have e : K (fun y => a * f y + b * 1) x = a * K f x + b * K (fun _ => 1) x := h.linear a b f (fun _ => 1) x
  rw [h.const 1 x, mul_one] at e
  exact e

theorem nonneg (h : IsMarkov P K) {f : Ω → ℝ} (hf : ∀ x, P x → 0 ≤ f x) {x : Ω} (hx : P x) : 0 ≤ K f x :=
  (h.const 0 x).symm.le.trans (h.mono (fun _ => 0) f hf x hx)

theorem iterate (h : IsMarkov P K) (r : ℕ) : IsMarkov P K^[r] := by
  induction r with
  | zero => exact ⟨fun f g hfg x hx => hfg x hx, fun c x => rfl, fun a b f g x => rfl⟩
  | succ r ih =>
    refine ⟨fun f g hfg x hx => ?_, fun c x => ?_, fun a b f g x => ?_⟩
    · simp only [Function.iterate_succ_apply']
      exact h.mono _ _ (ih.mono f g hfg) x hx
    · have e : K^[r] (fun _ => c) = fun _ => c := funext (ih.const c)
      rw [Function.iterate_succ_apply', e]
      exact h.const c x
    · have e : K^[r] (fun y => a * f y + b * g y) = fun y => a * K^[r] f y + b * K^[r] g y :=
        funext (ih.linear a b f g)
      simp only [Function.iterate_succ_apply']
      rw [e]
      exact h.linear a b (K^[r] f) (K^[r] g) x

/-- The variance is at most the second moment around any number. -/
theorem var_le (h : IsMarkov P K) (z : Ω → ℝ) (b : ℝ) (x : Ω) :
    K (fun y => (z y - K z x) ^ 2) x ≤ K (fun y => (z y - b) ^ 2) x := by
  obtain ⟨c, hc⟩ : ∃ c, c = K z x := ⟨_, rfl⟩
  have e1 : (fun y => (z y - c) ^ 2) = fun y => 1 * (z y - b) ^ 2 + 1 * (2 * (b - c) * z y + (c ^ 2 - b ^ 2)) := by
    funext y
    ring
  have e2 := h.linear 1 1 (fun y => (z y - b) ^ 2) (fun y => 2 * (b - c) * z y + (c ^ 2 - b ^ 2)) x
  rw [h.affine (2 * (b - c)) (c ^ 2 - b ^ 2) z x, ← hc] at e2
  rw [← hc, e1]
  refine e2.trans_le ?_
  linarith only [sq_nonneg (b - c)]

/-! ## The last steps -/

/-- One step for the function `max (c - a z) 0 ^ 2`. -/
theorem sq_step (h : IsMarkov P K) {z : Ω → ℝ} {ρ v a : ℝ} {x : Ω} (hx : P x) (hz : ρ * z x ≤ K z x)
    (hv : K (fun y => (z y - K z x) ^ 2) x ≤ v) (ha : 0 ≤ a) (c : ℝ) :
    K (fun y => (max (c - a * z y) 0) ^ 2) x ≤ (max (c - a * ρ * z x) 0) ^ 2 + a ^ 2 * v := by
  obtain ⟨A, hA⟩ : ∃ A, max (c - a * K z x) 0 = A := ⟨_, rfl⟩
  have hA1 : c - a * K z x ≤ A := by
    rw [← hA]
    exact le_max_left _ _
  have hpt : ∀ y, P y → (max (c - a * z y) 0) ^ 2 ≤
      a ^ 2 * (z y - K z x) ^ 2 + 1 * (-(2 * A * a) * z y + (A ^ 2 + 2 * A * a * K z x)) := by
    intro y _
    refine (max_sq_le (B := A - a * (z y - K z x)) ?_).trans_eq ?_
    · linarith only [hA1]
    · ring
  have h1 : K (fun y => (max (c - a * z y) 0) ^ 2) x ≤
      K (fun y => a ^ 2 * (z y - K z x) ^ 2 + 1 * (-(2 * A * a) * z y + (A ^ 2 + 2 * A * a * K z x))) x :=
    h.mono _ _ hpt x hx
  have h2 : K (fun y => a ^ 2 * (z y - K z x) ^ 2 + 1 * (-(2 * A * a) * z y + (A ^ 2 + 2 * A * a * K z x))) x =
      a ^ 2 * K (fun y => (z y - K z x) ^ 2) x + 1 * (-(2 * A * a) * K z x + (A ^ 2 + 2 * A * a * K z x)) := by
    have e := h.linear (a ^ 2) 1 (fun y => (z y - K z x) ^ 2)
      (fun y => -(2 * A * a) * z y + (A ^ 2 + 2 * A * a * K z x)) x
    rw [h.affine (-(2 * A * a)) (A ^ 2 + 2 * A * a * K z x) z x] at e
    exact e
  have h3 : A ^ 2 ≤ (max (c - a * ρ * z x) 0) ^ 2 := by
    rw [← hA]
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) 2
    have := mul_le_mul_of_nonneg_left hz ha
    linarith only [this]
  have h4 := mul_le_mul_of_nonneg_left hv (sq_nonneg a)
  rw [h2] at h1
  linarith only [h1, h3, h4]

/-- `r` steps for the function `max (c - z) 0 ^ 2`. -/
theorem sq_iterate (h : IsMarkov P K) {z : Ω → ℝ} {ρ v V : ℝ} (hρ : 0 ≤ ρ) (hdrift : ∀ x, P x → ρ * z x ≤ K z x)
    (hvar : ∀ x, P x → K (fun y => (z y - K z x) ^ 2) x ≤ v) (hV : v ≤ (1 - ρ ^ 2) * V) (c : ℝ) (r : ℕ) :
    ∀ x, P x → K^[r] (fun y => (max (c - z y) 0) ^ 2) x ≤
      (max (c - ρ ^ r * z x) 0) ^ 2 + V * (1 - (ρ ^ r) ^ 2) := by
  induction r with
  | zero =>
    intro x _
    simp only [Function.iterate_zero_apply, pow_zero, one_mul, one_pow, sub_self, mul_zero, add_zero, le_refl]
  | succ r ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    have hpt : ∀ y, P y → K^[r] (fun y => (max (c - z y) 0) ^ 2) y ≤
        1 * (max (c - ρ ^ r * z y) 0) ^ 2 + V * (1 - (ρ ^ r) ^ 2) := by
      intro y hy
      rw [one_mul]
      exact ih y hy
    have h1 : K (K^[r] fun y => (max (c - z y) 0) ^ 2) x ≤
        K (fun y => 1 * (max (c - ρ ^ r * z y) 0) ^ 2 + V * (1 - (ρ ^ r) ^ 2)) x := h.mono _ _ hpt x hx
    rw [h.affine 1 (V * (1 - (ρ ^ r) ^ 2)) (fun y => (max (c - ρ ^ r * z y) 0) ^ 2) x] at h1
    have h2 := h.sq_step hx (hdrift x hx) (hvar x hx) (pow_nonneg hρ r) c
    have h3 := mul_le_mul_of_nonneg_left hV (sq_nonneg (ρ ^ r))
    have h4 : (ρ ^ r) ^ 2 * ((1 - ρ ^ 2) * V) = V * (1 - (ρ ^ r * ρ) ^ 2) - V * (1 - (ρ ^ r) ^ 2) := by ring
    rw [pow_succ ρ r]
    linarith only [h1, h2, h3, h4]

/-- The last steps: a state with `w ≤ ws - y0` is below `ws - θ` after `r` steps with probability at least `3/4`. -/
theorem tail_of_far (h : IsMarkov P K) {w : Ω → ℝ} {ws y0 ρ v V θ : ℝ} (hρ : 0 ≤ ρ) (hV0 : 0 ≤ V) (hθ : 0 < θ)
    (hdrift : ∀ x, P x → ρ * (ws - w x) ≤ ws - K w x) (hvar : ∀ x, P x → K (fun y => (w y - K w x) ^ 2) x ≤ v)
    (hV : v ≤ (1 - ρ ^ 2) * V) (hVθ : 4 * V ≤ θ ^ 2) {r : ℕ} (hr : 2 * θ ≤ ρ ^ r * y0) {x : Ω} (hx : P x)
    (hxy : y0 ≤ ws - w x) : 3 / 4 ≤ K^[r] (fun y => if w y ≤ ws - θ then 1 else 0) x := by
  have hz : ∀ x, K (fun y => ws - w y) x = ws - K w x := by
    intro x
    have e : (fun y => ws - w y) = fun y => (-1) * w y + ws := by
      funext y
      ring
    rw [e, h.affine (-1) ws w x]
    ring
  have hd : ∀ y, P y → ρ * (ws - w y) ≤ K (fun u => ws - w u) y := by
    intro y hy
    rw [hz]
    exact hdrift y hy
  have hv : ∀ y, P y → K (fun u => ((ws - w u) - K (fun u => ws - w u) y) ^ 2) y ≤ v := by
    intro y hy
    have e : (fun u => ((ws - w u) - K (fun u => ws - w u) y) ^ 2) = fun u => (w u - K w y) ^ 2 := by
      funext u
      rw [hz]
      ring
    rw [e]
    exact hvar y hy
  have h1 : K^[r] (fun y => (max (2 * θ - (ws - w y)) 0) ^ 2) x ≤
      (max (2 * θ - ρ ^ r * (ws - w x)) 0) ^ 2 + V * (1 - (ρ ^ r) ^ 2) :=
    h.sq_iterate (z := fun y => ws - w y) hρ hd hv hV (2 * θ) r x hx
  have h2 : 2 * θ - ρ ^ r * (ws - w x) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hxy (pow_nonneg hρ r)
    linarith only [this, hr]
  rw [max_eq_right h2, zero_pow two_ne_zero, zero_add] at h1
  have h3 : V * (1 - (ρ ^ r) ^ 2) ≤ V := by
    have := mul_nonneg hV0 (sq_nonneg (ρ ^ r))
    linarith only [this]
  have hθ2 : 0 < θ ^ 2 := pow_pos hθ 2
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c * θ ^ 2 = 1 := ⟨(θ ^ 2)⁻¹, inv_nonneg.2 hθ2.le, inv_mul_cancel₀ hθ2.ne'⟩
  have hpt : ∀ y, P y → -c * (max (2 * θ - (ws - w y)) 0) ^ 2 + 1 ≤ if w y ≤ ws - θ then (1 : ℝ) else 0 := by
    intro y _
    by_cases hy : w y ≤ ws - θ
    · rw [ite_eq_left hy]
      have := mul_nonneg hc0 (sq_nonneg (max (2 * θ - (ws - w y)) 0))
      linarith only [this]
    · rw [ite_eq_right hy]
      have h4 : θ ≤ 2 * θ - (ws - w y) := by linarith only [not_le.1 hy]
      have h5 : θ ^ 2 ≤ (max (2 * θ - (ws - w y)) 0) ^ 2 :=
        pow_le_pow_left₀ hθ.le (h4.trans (le_max_left _ _)) 2
      have h6 := mul_le_mul_of_nonneg_left h5 hc0
      linarith only [h6, hc]
  have h7 : K^[r] (fun y => -c * (max (2 * θ - (ws - w y)) 0) ^ 2 + 1) x ≤
      K^[r] (fun y => if w y ≤ ws - θ then (1 : ℝ) else 0) x := (h.iterate r).mono _ _ hpt x hx
  rw [(h.iterate r).affine (-c) 1 (fun y => (max (2 * θ - (ws - w y)) 0) ^ 2) x] at h7
  have h8 := mul_le_mul_of_nonneg_left (h1.trans h3) hc0
  have h9 := mul_le_mul_of_nonneg_left hVθ hc0
  linarith only [h7, h8, h9, hc]

/-! ## The first steps -/

theorem iterate_le (h : IsMarkov P K) {w : Ω → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (hgrow : ∀ x, P x → K w x ≤ μ * w x)
    (s : ℕ) : ∀ x, P x → K^[s] w x ≤ μ ^ s * w x := by
  induction s with
  | zero =>
    intro x _
    simp only [Function.iterate_zero_apply, pow_zero, one_mul, le_refl]
  | succ s ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    have hpt : ∀ y, P y → K^[s] w y ≤ μ ^ s * w y + 0 := by
      intro y hy
      rw [add_zero]
      exact ih y hy
    have h1 : K (K^[s] w) x ≤ K (fun y => μ ^ s * w y + 0) x := h.mono _ _ hpt x hx
    rw [h.affine (μ ^ s) 0 w x] at h1
    have h2 := mul_le_mul_of_nonneg_left (hgrow x hx) (pow_nonneg hμ s)
    rw [pow_succ μ s]
    linarith only [h1, h2]

/-- The chain stays at `w = 1` for `g` steps with probability at least `κ^g`. -/
theorem stay_iterate (h : IsMarkov P K) {w : Ω → ℝ} {κ c : ℝ} (hw : ∀ x, P x → w x = 1 ∨ 2 ≤ w x) (hκ : 0 ≤ κ)
    (hstay : ∀ x, P x → w x = 1 → K w x ≤ 2 - κ) {f : Ω → ℝ} (hc : 0 ≤ c) (hf0 : ∀ y, P y → 0 ≤ f y)
    (hf1 : ∀ y, P y → w y = 1 → c ≤ f y) (g : ℕ) : ∀ x, P x → w x = 1 → κ ^ g * c ≤ K^[g] f x := by
  induction g with
  | zero =>
    intro x hx hx1
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    exact hf1 x hx hx1
  | succ g ih =>
    intro x hx hx1
    rw [Function.iterate_succ_apply']
    have hc' : 0 ≤ κ ^ g * c := mul_nonneg (pow_nonneg hκ g) hc
    have hpt : ∀ y, P y → -(κ ^ g * c) * w y + 2 * (κ ^ g * c) ≤ K^[g] f y := by
      intro y hy
      rcases hw y hy with h1 | h2
      · have h3 := ih y hy h1
        rw [h1]
        linarith only [h3]
      · have h3 := (h.iterate g).nonneg hf0 hy
        have h4 := mul_le_mul_of_nonneg_left h2 hc'
        linarith only [h3, h4]
    have h1 : K (fun y => -(κ ^ g * c) * w y + 2 * (κ ^ g * c)) x ≤ K (K^[g] f) x := h.mono _ _ hpt x hx
    rw [h.affine (-(κ ^ g * c)) (2 * (κ ^ g * c)) w x] at h1
    have h2 := mul_le_mul_of_nonneg_left (hstay x hx hx1) hc'
    rw [pow_succ κ g]
    linarith only [h1, h2]

end IsMarkov

/-- **The chain lemma.** -/
theorem chain_tail (h : IsMarkov P K) {w : Ω → ℝ} {ws y0 ρ v V μ κ θ : ℝ} (hw : ∀ x, P x → w x = 1 ∨ 2 ≤ w x)
    (hρ : 0 ≤ ρ) (hμ : 0 ≤ μ) (hκ : 0 ≤ κ) (hV0 : 0 ≤ V) (hθ : 0 < θ) (hy : y0 < ws)
    (hdrift : ∀ x, P x → ρ * (ws - w x) ≤ ws - K w x) (hvar : ∀ x, P x → K (fun y => (w y - K w x) ^ 2) x ≤ v)
    (hgrow : ∀ x, P x → K w x ≤ μ * w x) (hstay : ∀ x, P x → w x = 1 → K w x ≤ 2 - κ)
    (hV : v ≤ (1 - ρ ^ 2) * V) (hVθ : 4 * V ≤ θ ^ 2) {g s r : ℕ} (hs : 2 * μ ^ s ≤ ws - y0)
    (hr : 2 * θ ≤ ρ ^ r * y0) {x : Ω} (hx : P x) (hx1 : w x = 1) :
    3 / 8 * κ ^ g ≤ K^[g + s + r] (fun y => if w y ≤ ws - θ then 1 else 0) x := by
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  have hF : ∀ y, P y → 0 ≤ if w y ≤ ws - θ then (1 : ℝ) else 0 := by
    intro y _
    split_ifs
    exacts [zero_le_one, le_rfl]
  have hF1 : ∀ y, P y → 0 ≤ K^[r] (fun y => if w y ≤ ws - θ then (1 : ℝ) else 0) y :=
    fun y hy' => (h.iterate r).nonneg hF hy'
  have hF2 : ∀ y, P y → 0 ≤ K^[s] (K^[r] fun y => if w y ≤ ws - θ then (1 : ℝ) else 0) y :=
    fun y hy' => (h.iterate s).nonneg hF1 hy'
  have hd : 0 < ws - y0 := sub_pos.2 hy
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c * (ws - y0) = 1 :=
    ⟨(ws - y0)⁻¹, inv_nonneg.2 hd.le, inv_mul_cancel₀ hd.ne'⟩
  have hF3 : ∀ y, P y → w y = 1 → 3 / 8 ≤ K^[s] (K^[r] fun y => if w y ≤ ws - θ then (1 : ℝ) else 0) y := by
    intro y hy' hy1
    have hpt : ∀ u, P u → -(3 / 4 * c) * w u + 3 / 4 ≤ K^[r] (fun y => if w y ≤ ws - θ then (1 : ℝ) else 0) u := by
      intro u hu
      rcases le_total y0 (ws - w u) with h1 | h1
      · have h2 := h.tail_of_far hρ hV0 hθ hdrift hvar hV hVθ hr hu h1
        have h3 : 0 ≤ w u := by
          rcases hw u hu with h3 | h3 <;> linarith only [h3]
        have h4 := mul_nonneg hc0 h3
        linarith only [h2, h4]
      · have h2 := hF1 u hu
        have h3 : c * (ws - y0) ≤ c * w u := mul_le_mul_of_nonneg_left (by linarith only [h1]) hc0
        linarith only [h2, h3, hc]
    have h1 : K^[s] (fun u => -(3 / 4 * c) * w u + 3 / 4) y ≤
        K^[s] (K^[r] fun y => if w y ≤ ws - θ then (1 : ℝ) else 0) y := (h.iterate s).mono _ _ hpt y hy'
    rw [(h.iterate s).affine (-(3 / 4 * c)) (3 / 4) w y] at h1
    have h2 := h.iterate_le hμ hgrow s y hy'
    rw [hy1, mul_one] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have h4 := mul_le_mul_of_nonneg_left hs hc0
    linarith only [h1, h3, h4, hc]
  exact (mul_comm _ _).trans_le
    (h.stay_iterate hw hκ hstay (by norm_num : (0 : ℝ) ≤ 3 / 8) hF2 hF3 g x hx hx1)

end StrongDesign.SharpLower

end
