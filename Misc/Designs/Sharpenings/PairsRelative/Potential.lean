import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters

/-!
# A weight for the parts of a signed partition

In the process on signed partitions behind the relative error (`SignChain/GateSplit.lean`) a part of size `a` and sign
`t` has the factor `h(a, t) = 1 + t q^{-a}`. We look for a potential `∏ (h + θ ψ)` over the parts. A gate between a
part of size `a` and a large part removes or adds one site or merges the two. For the linear part in `θ` the function
`a q^{-a}` is an exact eigenfunction with the rate `2 (q² - 1)/(q² + 1)`. Adding `h` makes `ψ` positive, and costs an
arbitrarily small part of the rate.

## Main definitions

* `partH q a t = 1 + t q^{-a}`.
* `pairGain q Φ a s b t`: the mean change of the factor `Φ(a, s) Φ(b, t)` of two parts when a gate joins them.
* `PartWeight q κ`: a weight `ψ` with rate `κ` against parts of size at least `b₀`. No gate raises the mean of the
  product of the factors of two parts (`gain_nonpos`).

## Main result

* `exists_partWeight`: such a weight exists for every `κ < 2 (q² - 1)/(q² + 1)`.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration Filter

/-- `1 + t q^{-a}`. -/
def partH (q : ℝ) (a : ℕ) (t : Bool) : ℝ := 1 + spin t * q⁻¹ ^ a

/-- The mean of the factor of two parts after a gate that joins them, minus the factor before. -/
def pairGain (q : ℝ) (Φ : ℕ → Bool → ℝ) (a : ℕ) (s : Bool) (b : ℕ) (t : Bool) : ℝ :=
  (1 - eta q) * Φ (a + b) (s == t) + eta q / 2 * (Φ (a - 1) s * Φ (b + 1) t) +
    eta q / 2 * (Φ (a + 1) s * Φ (b - 1) t) - Φ a s * Φ b t

/-- A weight for the parts, with rate `κ` against parts of size at least `b₀`. -/
structure PartWeight (q κ : ℝ) where
  /-- The weight of a part of given size and sign. -/
  ψ : ℕ → Bool → ℝ
  /-- An upper bound on `ψ`. -/
  B : ℝ
  /-- The margin in the inequality against large parts. -/
  δ : ℝ
  /-- The size from which a part is large. -/
  b₀ : ℕ
  δ_pos : 0 < δ
  one_le_B : 1 ≤ B
  one_le_b₀ : 1 ≤ b₀
  ψ_zero : ∀ t, ψ 0 t = 0
  h_le : ∀ a t, 1 ≤ a → partH q a t ≤ ψ a t
  ψ_le : ∀ a t, ψ a t ≤ B
  ψ_large : ∀ b t, b₀ ≤ b → ψ b t = partH q b t
  gain_large : ∀ θ : ℝ, 0 ≤ θ → ∀ a s b t, 1 ≤ a → b₀ ≤ b →
    pairGain q (fun a t => partH q a t + θ * ψ a t) a s b t ≤
      -(θ * (κ / 2 * (ψ a s / a) + δ) * (partH q b t + θ * ψ b t))
  gain_nonpos : ∀ θ : ℝ, 0 ≤ θ → ∀ a s b t, 1 ≤ a → 1 ≤ b →
    pairGain q (fun a t => partH q a t + θ * ψ a t) a s b t ≤ 0

section Basic

variable {q : ℝ}

theorem inv_bounds (hq : 2 ≤ q) : 0 < q⁻¹ ∧ q⁻¹ ≤ 1 / 2 := by
  refine ⟨by positivity, ?_⟩
  rw [one_div]
  exact inv_anti₀ two_pos hq

theorem partH_bounds (hq : 2 ≤ q) (a : ℕ) (t : Bool) : 1 - q⁻¹ ^ a ≤ partH q a t ∧ partH q a t ≤ 1 + q⁻¹ ^ a := by
  have h := pow_pos (inv_bounds hq).1 a
  unfold partH
  cases t <;> simp only [spin, ite_true, Bool.false_eq_true, ite_false] <;> constructor <;> linarith only [h]

theorem partH_nonneg (hq : 2 ≤ q) (a : ℕ) (t : Bool) : 0 ≤ partH q a t := by
  obtain ⟨h0, h1⟩ := inv_bounds hq
  have := pow_le_one₀ (n := a) h0.le (by linarith only [h1])
  linarith only [this, (partH_bounds hq a t).1]

theorem partH_le_two (hq : 2 ≤ q) (a : ℕ) (t : Bool) : partH q a t ≤ 2 := by
  obtain ⟨h0, h1⟩ := inv_bounds hq
  have := pow_le_one₀ (n := a) h0.le (by linarith only [h1])
  linarith only [this, (partH_bounds hq a t).2]

theorem half_le_partH (hq : 2 ≤ q) {a : ℕ} (ha : 1 ≤ a) (t : Bool) : 1 / 2 ≤ partH q a t := by
  obtain ⟨h0, h1⟩ := inv_bounds hq
  have h := pow_le_pow_of_le_one h0.le (by linarith only [h1]) ha
  rw [pow_one] at h
  linarith only [h, h1, (partH_bounds hq a t).1]

theorem eta_bounds (hq : 2 ≤ q) : 0 < eta q ∧ eta q < 1 := by
  have h : 0 < q ^ 2 + 1 := by positivity
  constructor
  · unfold eta
    positivity
  · rw [eta, div_lt_one h]
    nlinarith only [hq]

/-- The mean of the factors `h` of two parts is conserved. -/
theorem pairGain_partH (hq : 2 ≤ q) (a : ℕ) (s : Bool) (b : ℕ) (t : Bool) :
    pairGain q (partH q) (a + 1) s (b + 1) t = 0 := by
  have h0 : q ≠ 0 := by linarith only [hq]
  have h1 : q ^ 2 + 1 ≠ 0 := by positivity
  simp only [pairGain, partH, Nat.add_sub_cancel, show a + 1 + (b + 1) = a + b + 2 by ring, pow_succ, pow_add, eta]
  generalize q⁻¹ ^ a = x
  generalize q⁻¹ ^ b = y
  cases s <;> cases t <;> simp [spin] <;> field_simp <;> ring

/-- `h` is harmonic up to a constant for the motion against a large part. -/
theorem partH_rec (hq : 2 ≤ q) (a : ℕ) (t : Bool) :
    eta q / 2 * (partH q a t + partH q (a + 2) t) = partH q (a + 1) t - (1 - eta q) := by
  have h0 : q ≠ 0 := by linarith only [hq]
  have h1 : q ^ 2 + 1 ≠ 0 := by positivity
  simp only [partH, eta, pow_succ]
  generalize q⁻¹ ^ a = x
  field_simp
  ring

/-- `a q^{-a}` is an eigenfunction of the motion against a large part. -/
theorem linear_rec (hq : 2 ≤ q) (a : ℕ) :
    eta q / 2 * (a * q⁻¹ ^ a + (a + 2) * q⁻¹ ^ (a + 2)) =
      (a + 1) * q⁻¹ ^ (a + 1) - (q ^ 2 - 1) / (q ^ 2 + 1) * q⁻¹ ^ (a + 1) := by
  have h0 : q ≠ 0 := by linarith only [hq]
  have h1 : q ^ 2 + 1 ≠ 0 := by positivity
  simp only [eta, pow_succ]
  generalize q⁻¹ ^ a = x
  field_simp
  ring

theorem linear_le (hq : 2 ≤ q) (a : ℕ) : a * q⁻¹ ^ a ≤ 1 := by
  have h0 : 0 < q := by linarith only [hq]
  rw [inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
  calc (a : ℝ) ≤ 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ q ^ a := pow_le_pow_left₀ zero_le_two hq a

theorem linear_le_half (hq : 2 ≤ q) (a : ℕ) : ((a : ℝ) + 1) * q⁻¹ ^ (a + 1) ≤ 1 / 2 := by
  obtain ⟨hi0, hi1⟩ := inv_bounds hq
  have h1 : (a : ℝ) + 1 ≤ 2 ^ a := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h2 : q⁻¹ ^ (a + 1) ≤ (1 / 2 : ℝ) ^ (a + 1) := pow_le_pow_left₀ hi0.le hi1 _
  calc ((a : ℝ) + 1) * q⁻¹ ^ (a + 1) ≤ 2 ^ a * (1 / 2 : ℝ) ^ (a + 1) :=
        mul_le_mul h1 h2 (pow_nonneg hi0.le _) (by positivity)
    _ = 1 / 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        norm_num

theorem spin_bounds (t : Bool) : -1 ≤ spin t ∧ spin t ≤ 1 := by
  cases t <;> norm_num [spin]

/-- `1 - η ≤ (q² - 1)/(q² + 1)`. -/
theorem one_sub_eta_le (hq : 2 ≤ q) : 1 - eta q ≤ (q ^ 2 - 1) / (q ^ 2 + 1) := by
  have h : 0 < q ^ 2 + 1 := by positivity
  have h1 : eta q * (q ^ 2 + 1) = 2 * q := div_mul_cancel₀ _ h.ne'
  rw [le_div_iff₀ h]
  linarith only [h1, hq]

/-- The motion of `a q^{-a}` against a part of any size. -/
theorem linear_cross (hq : 2 ≤ q) (a b : ℕ) (t : Bool) :
    eta q / 2 * (a * q⁻¹ ^ a * partH q (b + 2) t) + eta q / 2 * ((a + 2) * q⁻¹ ^ (a + 2) * partH q b t) -
        (a + 1) * q⁻¹ ^ (a + 1) * partH q (b + 1) t =
      -((q ^ 2 - 1) / (q ^ 2 + 1) * q⁻¹ ^ (a + 1)) -
        (1 - eta q) * ((a + 1) * q⁻¹ ^ (a + 1) * (spin t * q⁻¹ ^ (b + 1))) := by
  have h0 : q ≠ 0 := by linarith only [hq]
  have h1 : q ^ 2 + 1 ≠ 0 := by positivity
  have hD : eta q * (q ^ 2 + 1) = 2 * q := div_mul_cancel₀ _ h1
  obtain ⟨g, hg⟩ : ∃ g, g = (q ^ 2 - 1) / (q ^ 2 + 1) := ⟨_, rfl⟩
  have hG : g * (q ^ 2 + 1) = q ^ 2 - 1 := by
    rw [hg]
    exact div_mul_cancel₀ _ h1
  unfold partH
  rw [← hg]
  obtain ⟨p, hp⟩ : ∃ p, p = q⁻¹ := ⟨_, rfl⟩
  have hqp : q * p = 1 := by
    rw [hp]
    exact mul_inv_cancel₀ h0
  rw [← hp]
  have e1 : eta q / 2 * (1 + p * p) = p := by
    linear_combination p ^ 2 / 2 * hD - (eta q / 2 * (1 + q * p) - p) * hqp
  have e3 : g * (1 + p * p) = 1 - p * p := by
    linear_combination p ^ 2 * hG - (g - 1) * (1 + q * p) * hqp
  have e2 : eta q / 2 * (1 - p * p) = g * p := by
    linear_combination g * e1 - eta q / 2 * e3
  have a1 : p ^ (a + 1) = p ^ a * p := pow_succ _ _
  have a2 : p ^ (a + 2) = p ^ a * p * p := by
    rw [← a1]
    exact pow_succ p (a + 1)
  have b1 : p ^ (b + 1) = p ^ b * p := pow_succ _ _
  have b2 : p ^ (b + 2) = p ^ b * p * p := by
    rw [← b1]
    exact pow_succ p (b + 1)
  rw [a1, a2, b1, b2]
  linear_combination ((a : ℝ) + 1) * p ^ a * e1 - p ^ a * e2

end Basic

/-! ## Construction of the weight -/

section Construct

variable (q K : ℝ) (A : ℕ)

/-- `a q^{-a}` for `a < A`. -/
private def cutLinear (a : ℕ) : ℝ := if a < A then a * q⁻¹ ^ a else 0

/-- `h + K a q^{-a} 1(a < A)` for `a ≥ 1`. -/
private def psi (a : ℕ) (t : Bool) : ℝ := if a = 0 then 0 else partH q a t + K * cutLinear q A a

variable {q K A}

private theorem cutLinear_bounds (hq : 2 ≤ q) (a : ℕ) : 0 ≤ cutLinear q A a ∧ cutLinear q A a ≤ a * q⁻¹ ^ a := by
  have h : 0 ≤ a * q⁻¹ ^ a := mul_nonneg (Nat.cast_nonneg a) (pow_nonneg (inv_bounds hq).1.le a)
  unfold cutLinear
  split_ifs
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

private theorem psi_nonneg (hq : 2 ≤ q) (hK : 0 ≤ K) (a : ℕ) (t : Bool) : 0 ≤ psi q K A a t := by
  unfold psi
  split_ifs
  · exact le_rfl
  · exact add_nonneg (partH_nonneg hq a t) (mul_nonneg hK (cutLinear_bounds hq a).1)

private theorem psi_le (hq : 2 ≤ q) (hK : 0 ≤ K) (a : ℕ) (t : Bool) : psi q K A a t ≤ 2 + K := by
  have h1 := mul_le_mul_of_nonneg_left ((cutLinear_bounds (A := A) hq a).2.trans (linear_le hq a)) hK
  have h2 := partH_le_two hq a t
  unfold psi
  split_ifs
  · linarith only [hK]
  · linarith only [h1, h2]

private theorem psi_le' (hq : 2 ≤ q) (a : ℕ) (t : Bool) : psi q K A a t ≤ partH q a t + K * cutLinear q A a := by
  unfold psi
  split_ifs with h
  · have := partH_nonneg hq a t
    rw [h] at this ⊢
    simpa [cutLinear] using this
  · exact le_rfl

/-- The motion against an infinitely large part. -/
private theorem exists_psi_rec (hq : 2 ≤ q) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 2 * (q ^ 2 - 1) / (q ^ 2 + 1)) :
    ∃ (K : ℝ) (A : ℕ), 0 ≤ K ∧ (∀ c : ℕ, A ≤ c + 1 → K * (2 + K) * (c * q⁻¹ ^ c) ≤ 3 * (1 - eta q) / 4) ∧
      ∀ a t, eta q / 2 * (psi q K A a t + psi q K A (a + 2) t) ≤
      psi q K A (a + 1) t * (1 - κ / (2 * (a + 1))) - (1 - eta q) / 4 := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hq
  obtain ⟨hi0, hi1⟩ := inv_bounds hq
  have hw : 0 < 1 - eta q := by linarith only [hη1]
  set w := 1 - eta q with hwdef
  set g := (q ^ 2 - 1) / (q ^ 2 + 1) with hg
  have hκ' : κ < 2 * g := by rwa [hg, ← mul_div_assoc]
  have hg1 : g ≤ 1 := by
    rw [hg, div_le_one (by positivity)]
    linarith only
  obtain ⟨a₀, ha₀⟩ := exists_nat_ge (8 / w)
  have hgk : 0 < g - κ / 2 := by linarith only [hκ']
  set K := 2 / (q⁻¹ ^ a₀ * (g - κ / 2)) with hKdef
  have hK : 0 ≤ K := by positivity
  have hKa : K * (q⁻¹ ^ a₀ * (g - κ / 2)) = 2 := div_mul_cancel₀ _ (by positivity)
  have hlim : Tendsto (fun a : ℕ => K * (a * q⁻¹ ^ a)) atTop (nhds (K * 0)) :=
    (tendsto_self_mul_const_pow_of_lt_one hi0.le (by linarith only [hi1])).const_mul K
  rw [mul_zero] at hlim
  have hK2 : 0 < 2 + K := by linarith only [hK]
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < w / (4 * (2 + K)) by positivity)))
  have hw4 : w / (4 * (2 + K)) ≤ w / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_nonneg hw.le hK
    linarith only [this, hw]
  refine ⟨K, max a₀ (A₁ + 1), hK, fun c hc => ?_, fun a t => ?_⟩
  · have h1 : K * (c * q⁻¹ ^ c) < w / (4 * (2 + K)) := hA₁ c (by omega)
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith only [h1, hw, hwdef]
  set A := max a₀ (A₁ + 1)
  have hc0 := cutLinear_bounds (A := A) hq a
  have hc2 := cutLinear_bounds (A := A) hq (a + 2)
  have hrec := partH_rec hq a t
  have hL : eta q / 2 * (psi q K A a t + psi q K A (a + 2) t) ≤
      partH q (a + 1) t - w + eta q / 2 * (K * (cutLinear q A a + cutLinear q A (a + 2))) := by
    have h1 := mul_le_mul_of_nonneg_left
      (add_le_add (psi_le' (K := K) (A := A) hq a t) (psi_le' (K := K) (A := A) hq (a + 2) t)) (half_pos hη0).le
    linarith only [h1, hrec]
  have hR : psi q K A (a + 1) t = partH q (a + 1) t + K * cutLinear q A (a + 1) := by simp [psi]
  rw [hR]
  have ha1 : (0 : ℝ) < a + 1 := by positivity
  have hh2 := partH_le_two hq (a + 1) t
  have hh0 := partH_nonneg hq (a + 1) t
  have hκ2 : κ ≤ 2 := by linarith only [hκ', hg1]
  -- the loss of the constant part
  have hloss : partH q (a + 1) t * (κ / (2 * (a + 1))) ≤ 2 / (a + 1) := by
    calc partH q (a + 1) t * (κ / (2 * (a + 1))) ≤ 2 * (2 / (2 * (a + 1))) := by gcongr
      _ = 2 / (a + 1) := by field_simp
  have hbig : a₀ ≤ a + 1 → 2 / ((a : ℝ) + 1) ≤ w / 4 := fun h => by
    have h1 : 8 / w ≤ (a : ℝ) + 1 := ha₀.trans (by exact_mod_cast h)
    rw [div_le_iff₀ hw] at h1
    rw [div_le_iff₀ ha1]
    linarith only [h1]
  by_cases hA : a + 1 < A
  · have e1 : cutLinear q A (a + 1) = (a + 1) * q⁻¹ ^ (a + 1) := by simp [cutLinear, hA]
    have e2 := linear_rec hq a
    have e3 : (((a + 2 : ℕ)) : ℝ) = a + 2 := by push_cast; ring
    rw [e3] at hc2
    have h1 : eta q / 2 * (K * (cutLinear q A a + cutLinear q A (a + 2))) ≤
        K * ((a + 1) * q⁻¹ ^ (a + 1) - g * q⁻¹ ^ (a + 1)) := by
      rw [← e2]
      have := mul_le_mul_of_nonneg_left (add_le_add hc0.2 hc2.2) (mul_nonneg (half_pos hη0).le hK)
      linarith only [this]
    have h2 : K * ((a + 1) * q⁻¹ ^ (a + 1)) * (κ / (2 * (a + 1))) = K * q⁻¹ ^ (a + 1) * (κ / 2) := by
      field_simp
    have h3 : 2 / ((a : ℝ) + 1) ≤ w / 4 + K * q⁻¹ ^ (a + 1) * (g - κ / 2) := by
      have hp : 0 ≤ K * q⁻¹ ^ (a + 1) * (g - κ / 2) := by positivity
      rcases Nat.lt_or_ge (a + 1) a₀ with h | h
      · have h4 : 2 ≤ K * q⁻¹ ^ (a + 1) * (g - κ / 2) := by
          have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hi0.le (by linarith only [hi1]) h.le) hK) hgk.le
          linarith only [h6, hKa]
        have h5 : 2 / ((a : ℝ) + 1) ≤ 2 := div_le_self zero_le_two (by linarith only [Nat.cast_nonneg (α := ℝ) a])
        linarith only [h4, h5, hw]
      · linarith only [hbig h, hp]
    rw [e1]
    linarith only [hL, h1, h2, h3, hloss, hw]
  · have hA' : max a₀ (A₁ + 1) ≤ a + 1 := not_lt.1 hA
    have e1 : cutLinear q A (a + 1) = 0 := by simp [cutLinear, hA]
    have e2 : cutLinear q A (a + 2) = 0 := by simp [cutLinear, show ¬ a + 2 < A by omega]
    have h1 : K * (a * q⁻¹ ^ a) < w / 4 := (hA₁ a (by omega)).trans_le hw4
    have h2 := mul_le_mul_of_nonneg_left hc0.2 hK
    have h3 : 0 ≤ K * cutLinear q A a := mul_nonneg hK hc0.1
    have h4 : eta q / 2 * (K * cutLinear q A a) ≤ 1 * (w / 4) := by
      refine mul_le_mul (by linarith only [hη1]) (h2.trans h1.le) h3 zero_le_one
    have h5 := hbig (by omega)
    rw [e1]
    rw [e2, add_zero] at hL
    linarith only [hL, h4, h5, hloss, hw]

/-! ### No gate raises the product of two factors -/

private theorem cutLinear_eq_zero {a : ℕ} (h : A ≤ a) : cutLinear q A a = 0 := by
  simp [cutLinear, not_lt.2 h]

/-- The part linear in the cut-off term of the first part, below the cut-off. -/
private theorem cross_le (hq : 2 ≤ q) {a : ℕ} (b : ℕ) (t : Bool) (ha : a + 1 < A) :
    eta q / 2 * (cutLinear q A a * partH q (b + 2) t) + eta q / 2 * (cutLinear q A (a + 2) * partH q b t) -
        cutLinear q A (a + 1) * partH q (b + 1) t ≤
      -((q ^ 2 - 1) / (q ^ 2 + 1) * q⁻¹ ^ (a + 1)) -
        (1 - eta q) * ((a + 1) * q⁻¹ ^ (a + 1) * (spin t * q⁻¹ ^ (b + 1))) := by
  obtain ⟨hη0, -⟩ := eta_bounds hq
  have e1 : cutLinear q A (a + 1) = (a + 1) * q⁻¹ ^ (a + 1) := by simp [cutLinear, ha]
  have e2 : (((a + 2 : ℕ)) : ℝ) = a + 2 := by norm_num
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cutLinear_bounds (A := A) hq a).2
    (partH_nonneg hq (b + 2) t)) (half_pos hη0).le
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cutLinear_bounds (A := A) hq (a + 2)).2
    (partH_nonneg hq b t)) (half_pos hη0).le
  rw [e2] at h2
  have h3 := linear_cross hq a b t
  rw [e1]
  linarith only [h1, h2, h3]

/-- The same if only the first part is below the cut-off. -/
private theorem cross_le_zero (hq : 2 ≤ q) {a b : ℕ} (t : Bool) (ha : a + 1 < A) (hb : A ≤ b + 1) :
    eta q / 2 * (cutLinear q A a * partH q (b + 2) t) + eta q / 2 * (cutLinear q A (a + 2) * partH q b t) -
        cutLinear q A (a + 1) * partH q (b + 1) t ≤ 0 := by
  obtain ⟨-, hη1⟩ := eta_bounds hq
  have hi0 := (inv_bounds hq).1
  have h1 := cross_le hq b t ha
  have hg := one_sub_eta_le hq
  have hX : 0 < q⁻¹ ^ (a + 1) := pow_pos hi0 _
  have hY : 0 < q⁻¹ ^ (b + 1) := pow_pos hi0 _
  have hw : 0 ≤ 1 - eta q := by linarith only [hη1]
  have hab : (a : ℝ) + 1 ≤ b + 1 := by exact_mod_cast (by omega : a + 1 ≤ b + 1)
  have ha0 : (0 : ℝ) ≤ a + 1 := by positivity
  have hs := (spin_bounds t).1
  have hhalf := linear_le_half hq b
  generalize (q ^ 2 - 1) / (q ^ 2 + 1) = g at h1 hg
  generalize q⁻¹ ^ (a + 1) = x at h1 hX
  generalize q⁻¹ ^ (b + 1) = y at h1 hY hhalf
  generalize 1 - eta q = w at h1 hg hw
  have k1 : ((a : ℝ) + 1) * y ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hab hY.le
    linarith only [this, hhalf]
  have k2 : 0 ≤ w * (((a : ℝ) + 1) * x * y * (1 + spin t)) :=
    mul_nonneg hw (mul_nonneg (mul_nonneg (mul_nonneg ha0 hX.le) hY.le) (by linarith only [hs]))
  have k3 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hw hX.le)
  have k4 := mul_le_mul_of_nonneg_right hg hX.le
  linarith only [h1, k2, k3, k4]

/-- The part linear in the cut-off term of the first part, if this part is not below the cut-off. -/
private theorem cross_le_of_ge (hq : 2 ≤ q) {a : ℕ} (b : ℕ) (t : Bool) (ha : A ≤ a + 1) {e : ℝ} (he0 : 0 ≤ e)
    (he : ∀ c, A ≤ c + 1 → cutLinear q A c ≤ e) :
    eta q / 2 * (cutLinear q A a * partH q (b + 2) t) + eta q / 2 * (cutLinear q A (a + 2) * partH q b t) -
        cutLinear q A (a + 1) * partH q (b + 1) t ≤ e := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hq
  have e1 : cutLinear q A (a + 1) = 0 := cutLinear_eq_zero ha
  have e2 : cutLinear q A (a + 2) = 0 := cutLinear_eq_zero (by omega)
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul (he a ha) (partH_le_two hq (b + 2) t)
    (partH_nonneg hq (b + 2) t) he0) (half_pos hη0).le
  have h2 : eta q * e ≤ e := mul_le_of_le_one_left he0 hη1.le
  rw [e1, e2]
  linarith only [h1, h2]

/-- The part quadratic in the cut-off terms. -/
private theorem quad_le (hq : 2 ≤ q) (a b : ℕ) {e : ℝ} (he0 : 0 ≤ e) (he : ∀ c, A ≤ c + 1 → cutLinear q A c ≤ e) :
    eta q / 2 * (cutLinear q A a * cutLinear q A (b + 2)) + eta q / 2 * (cutLinear q A (a + 2) * cutLinear q A b) -
      cutLinear q A (a + 1) * cutLinear q A (b + 1) ≤ e / 2 := by
  obtain ⟨-, hη1⟩ := eta_bounds hq
  have hi0 := (inv_bounds hq).1
  have hα : eta q / 2 ≤ 1 / 2 := by linarith only [hη1]
  have hF0 : ∀ c, 0 ≤ cutLinear q A c := fun c => (cutLinear_bounds hq c).1
  have hF1 : ∀ c, cutLinear q A c ≤ 1 := fun c => (cutLinear_bounds hq c).2.trans (linear_le hq c)
  rcases Nat.lt_or_ge (a + 1) A with ha | ha <;> rcases Nat.lt_or_ge (b + 1) A with hb | hb
  · have a1 : cutLinear q A (a + 1) = (a + 1) * q⁻¹ ^ (a + 1) := by simp [cutLinear, ha]
    have b1 : cutLinear q A (b + 1) = (b + 1) * q⁻¹ ^ (b + 1) := by simp [cutLinear, hb]
    have a2 : (((a + 2 : ℕ)) : ℝ) = a + 2 := by norm_num
    have b2 : (((b + 2 : ℕ)) : ℝ) = b + 2 := by norm_num
    have ka := (cutLinear_bounds (A := A) hq a).2
    have kb := (cutLinear_bounds (A := A) hq b).2
    have ka2 := (cutLinear_bounds (A := A) hq (a + 2)).2
    have kb2 := (cutLinear_bounds (A := A) hq (b + 2)).2
    rw [a2] at ka2
    rw [b2] at kb2
    have k1 := mul_le_mul ka kb2 (hF0 _) ((hF0 _).trans ka)
    have k2 := mul_le_mul ka2 kb (hF0 _) ((hF0 _).trans ka2)
    have k3 : 0 ≤ cutLinear q A a * cutLinear q A (b + 2) + cutLinear q A (a + 2) * cutLinear q A b :=
      add_nonneg (mul_nonneg (hF0 _) (hF0 _)) (mul_nonneg (hF0 _) (hF0 _))
    have k4 := mul_le_mul_of_nonneg_right hα k3
    have pa1 : q⁻¹ ^ (a + 1) = q⁻¹ ^ a * q⁻¹ := pow_succ _ _
    have pa2 : q⁻¹ ^ (a + 2) = q⁻¹ ^ a * q⁻¹ * q⁻¹ := by
      rw [← pa1]
      exact pow_succ q⁻¹ (a + 1)
    have pb1 : q⁻¹ ^ (b + 1) = q⁻¹ ^ b * q⁻¹ := pow_succ _ _
    have pb2 : q⁻¹ ^ (b + 2) = q⁻¹ ^ b * q⁻¹ * q⁻¹ := by
      rw [← pb1]
      exact pow_succ q⁻¹ (b + 1)
    have hu : 0 ≤ q⁻¹ ^ a * q⁻¹ ^ b * (q⁻¹ * q⁻¹) :=
      mul_nonneg (mul_nonneg (pow_nonneg hi0.le _) (pow_nonneg hi0.le _)) (mul_nonneg hi0.le hi0.le)
    rw [pb2] at k1
    rw [pa2] at k2
    rw [a1, b1, pa1, pb1]
    generalize q⁻¹ ^ a = x at k1 k2 hu ⊢
    generalize q⁻¹ ^ b = y at k1 k2 hu ⊢
    generalize q⁻¹ = p at k1 k2 hu ⊢
    linarith only [k1, k2, k4, hu, he0]
  · have b1 : cutLinear q A (b + 1) = 0 := cutLinear_eq_zero hb
    have b2 : cutLinear q A (b + 2) = 0 := cutLinear_eq_zero (by omega)
    have h1 := mul_le_mul (hF1 (a + 2)) (he b hb) (hF0 b) zero_le_one
    have h2 := mul_le_mul hα h1 (mul_nonneg (hF0 _) (hF0 _)) (by norm_num)
    rw [b1, b2]
    linarith only [h2]
  · have a1 : cutLinear q A (a + 1) = 0 := cutLinear_eq_zero ha
    have a2 : cutLinear q A (a + 2) = 0 := cutLinear_eq_zero (by omega)
    have h1 := mul_le_mul (he a ha) (hF1 (b + 2)) (hF0 (b + 2)) he0
    have h2 := mul_le_mul hα h1 (mul_nonneg (hF0 _) (hF0 _)) (by norm_num)
    rw [a1, a2]
    linarith only [h2]
  · have a1 : cutLinear q A (a + 1) = 0 := cutLinear_eq_zero ha
    have a2 : cutLinear q A (a + 2) = 0 := cutLinear_eq_zero (by omega)
    have b2 : cutLinear q A (b + 2) = 0 := cutLinear_eq_zero (by omega)
    rw [a1, a2, b2]
    linarith only [he0]

/-- The parts linear in the cut-off terms and the merge term. -/
private theorem cross_sum_le (hq : 2 ≤ q) (a b : ℕ) (s t : Bool) {e : ℝ} (he0 : 0 ≤ e)
    (he : ∀ c, A ≤ c + 1 → cutLinear q A c ≤ e) :
    (eta q / 2 * (cutLinear q A a * partH q (b + 2) t) + eta q / 2 * (cutLinear q A (a + 2) * partH q b t) -
        cutLinear q A (a + 1) * partH q (b + 1) t) +
      (eta q / 2 * (cutLinear q A b * partH q (a + 2) s) + eta q / 2 * (cutLinear q A (b + 2) * partH q a s) -
        cutLinear q A (b + 1) * partH q (a + 1) s) +
      (1 - eta q) * cutLinear q A (a + 1 + (b + 1)) ≤ 2 * e := by
  obtain ⟨-, hη1⟩ := eta_bounds hq
  have hi0 := (inv_bounds hq).1
  have hw : 0 ≤ 1 - eta q := by linarith only [hη1]
  rcases Nat.lt_or_ge (a + 1) A with ha | ha <;> rcases Nat.lt_or_ge (b + 1) A with hb | hb
  · have c1 := cross_le hq b t ha
    have c2 := cross_le hq a s hb
    have c3 := mul_le_mul_of_nonneg_left (cutLinear_bounds (A := A) hq (a + 1 + (b + 1))).2 hw
    have e3 : (((a + 1 + (b + 1) : ℕ)) : ℝ) = a + 1 + (b + 1) := by norm_num
    rw [e3, pow_add] at c3
    have hg := one_sub_eta_le hq
    have hX : 0 < q⁻¹ ^ (a + 1) := pow_pos hi0 _
    have hY : 0 < q⁻¹ ^ (b + 1) := pow_pos hi0 _
    have ha1 := linear_le_half hq a
    have hb1 := linear_le_half hq b
    have hs := (spin_bounds s).1
    have ht := (spin_bounds t).1
    generalize (q ^ 2 - 1) / (q ^ 2 + 1) = g at c1 c2 hg
    generalize q⁻¹ ^ (a + 1) = x at c1 c2 c3 hX ha1
    generalize q⁻¹ ^ (b + 1) = y at c1 c2 c3 hY hb1
    have k1 : ((a : ℝ) + 1) * x * (y * (1 - spin t)) ≤ 1 / 2 * (y * 2) := by
      refine mul_le_mul ha1 (mul_le_mul_of_nonneg_left (by linarith only [ht]) hY.le) ?_ (by norm_num)
      exact mul_nonneg hY.le (by linarith only [(spin_bounds t).2])
    have k2 : ((b : ℝ) + 1) * y * (x * (1 - spin s)) ≤ 1 / 2 * (x * 2) := by
      refine mul_le_mul hb1 (mul_le_mul_of_nonneg_left (by linarith only [hs]) hX.le) ?_ (by norm_num)
      exact mul_nonneg hX.le (by linarith only [(spin_bounds s).2])
    have k3 := mul_le_mul_of_nonneg_left k1 hw
    have k4 := mul_le_mul_of_nonneg_left k2 hw
    have k5 := mul_le_mul_of_nonneg_right hg hX.le
    have k6 := mul_le_mul_of_nonneg_right hg hY.le
    linarith only [c1, c2, c3, k3, k4, k5, k6, he0]
  · have c1 := cross_le_zero hq t ha hb
    have c2 := cross_le_of_ge hq a s hb he0 he
    rw [cutLinear_eq_zero (q := q) (by omega : A ≤ a + 1 + (b + 1))]
    linarith only [c1, c2, he0]
  · have c1 := cross_le_of_ge hq b t ha he0 he
    have c2 := cross_le_zero hq s hb ha
    rw [cutLinear_eq_zero (q := q) (by omega : A ≤ a + 1 + (b + 1))]
    linarith only [c1, c2, he0]
  · have c1 := cross_le_of_ge hq b t ha he0 he
    have c2 := cross_le_of_ge hq a s hb he0 he
    rw [cutLinear_eq_zero (q := q) (by omega : A ≤ a + 1 + (b + 1))]
    linarith only [c1, c2]

/-- **No gate raises the mean of the product of the factors of two parts.** -/
private theorem pairGain_psi_nonpos (hq : 2 ≤ q) (hK : 0 ≤ K)
    (hKA : ∀ c : ℕ, A ≤ c + 1 → K * (2 + K) * (c * q⁻¹ ^ c) ≤ 3 * (1 - eta q) / 4) {θ : ℝ} (hθ : 0 ≤ θ) (a : ℕ)
    (s : Bool) (b : ℕ) (t : Bool) :
    pairGain q (fun c u => partH q c u + θ * psi q K A c u) (a + 1) s (b + 1) t ≤ 0 := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hq
  obtain ⟨hi0, hi1⟩ := inv_bounds hq
  have hw : 0 ≤ 1 - eta q := by linarith only [hη1]
  have hK2 : 0 ≤ K * (2 + K) := mul_nonneg hK (by linarith only [hK])
  -- the largest value of the cut-off term near the cut-off
  obtain ⟨e, he_def⟩ : ∃ e, e = cutLinear q A (A - 1) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he_def]
    exact (cutLinear_bounds hq _).1
  have he : ∀ c, A ≤ c + 1 → cutLinear q A c ≤ e := by
    intro c hc
    rcases Nat.lt_or_ge c A with h | h
    · rw [he_def, show A - 1 = c by omega]
    · rw [cutLinear_eq_zero h]
      exact he0
  have hKe : K * (2 + K) * e ≤ 3 * (1 - eta q) / 4 := by
    rw [he_def]
    exact (mul_le_mul_of_nonneg_left (cutLinear_bounds hq _).2 hK2).trans (hKA (A - 1) (by omega))
  -- the factor and its upper bound
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → Bool → ℝ, Φ = fun c u => partH q c u + θ * psi q K A c u := ⟨_, rfl⟩
  have hΦ0 : ∀ c u, 0 ≤ Φ c u := fun c u => by
    rw [hΦ]
    exact add_nonneg (partH_nonneg hq c u) (mul_nonneg hθ (psi_nonneg hq hK c u))
  have hΦ1 : ∀ c u, Φ c u ≤ (1 + θ) * partH q c u + θ * K * cutLinear q A c := fun c u => by
    have h := mul_le_mul_of_nonneg_left (psi_le' (K := K) (A := A) hq c u) hθ
    rw [hΦ]
    change partH q c u + θ * psi q K A c u ≤ _
    linarith only [h]
  have hΦ2 : ∀ c u, Φ (c + 1) u = (1 + θ) * partH q (c + 1) u + θ * K * cutLinear q A (c + 1) := fun c u => by
    have h : psi q K A (c + 1) u = partH q (c + 1) u + K * cutLinear q A (c + 1) := by simp [psi]
    rw [hΦ]
    change partH q (c + 1) u + θ * psi q K A (c + 1) u = _
    rw [h]
    ring
  suffices h : pairGain q Φ (a + 1) s (b + 1) t ≤ 0 by
    rw [hΦ] at h
    exact h
  have hh : (1 - eta q) * partH q (a + 1 + (b + 1)) (s == t) + eta q / 2 * (partH q a s * partH q (b + 2) t) +
      eta q / 2 * (partH q (a + 2) s * partH q b t) - partH q (a + 1) s * partH q (b + 1) t = 0 :=
    pairGain_partH hq a s b t
  change (1 - eta q) * Φ (a + 1 + (b + 1)) (s == t) + eta q / 2 * (Φ a s * Φ (b + 2) t) +
    eta q / 2 * (Φ (a + 2) s * Φ b t) - Φ (a + 1) s * Φ (b + 1) t ≤ 0
  rw [hΦ2 a s, hΦ2 b t]
  have hM : 3 / 4 ≤ partH q (a + 1 + (b + 1)) (s == t) := by
    have h1 := (partH_bounds hq (a + 1 + (b + 1)) (s == t)).1
    have h2 : q⁻¹ ^ (a + 1 + (b + 1)) ≤ q⁻¹ ^ 2 :=
      pow_le_pow_of_le_one hi0.le (by linarith only [hi1]) (by omega)
    have h3 : q⁻¹ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hi0.le hi1 2
    have h4 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [h4] at h3
    linarith only [h1, h2, h3]
  have g1 := mul_le_mul_of_nonneg_left (hΦ1 (a + 1 + (b + 1)) (s == t)) hw
  have g2 := mul_le_mul_of_nonneg_left (mul_le_mul (hΦ1 a s) (hΦ1 (b + 2) t) (hΦ0 _ _)
    ((hΦ0 _ _).trans (hΦ1 a s))) (half_pos hη0).le
  have g3 := mul_le_mul_of_nonneg_left (mul_le_mul (hΦ1 (a + 2) s) (hΦ1 b t) (hΦ0 _ _)
    ((hΦ0 _ _).trans (hΦ1 (a + 2) s))) (half_pos hη0).le
  have hm : 0 ≤ 1 + θ := by linarith only [hθ]
  have hr : 0 ≤ θ * K := mul_nonneg hθ hK
  have g5 := mul_le_mul_of_nonneg_left (cross_sum_le hq a b s t he0 he) (mul_nonneg hm hr)
  have g6 := mul_le_mul_of_nonneg_left (quad_le hq a b he0 he) (mul_nonneg hr hr)
  have g7 : 0 ≤ θ * K * θ * ((1 - eta q) * cutLinear q A (a + 1 + (b + 1))) :=
    mul_nonneg (mul_nonneg hr hθ) (mul_nonneg hw (cutLinear_bounds hq _).1)
  have g8 := mul_le_mul_of_nonneg_left hM (mul_nonneg (mul_nonneg hm hθ) hw)
  have g9 := mul_le_mul_of_nonneg_left hKe (mul_nonneg hm hθ)
  have g10 : 0 ≤ (1 + θ / 2) * θ * K ^ 2 * e := by positivity
  have g4 : (1 + θ) * (1 + θ) * ((1 - eta q) * partH q (a + 1 + (b + 1)) (s == t) +
      eta q / 2 * (partH q a s * partH q (b + 2) t) + eta q / 2 * (partH q (a + 2) s * partH q b t) -
      partH q (a + 1) s * partH q (b + 1) t) = 0 := by rw [hh, mul_zero]
  linear_combination g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8 + g9 + g10

/-- **The weight of the parts**, with every rate below `2 (q² - 1)/(q² + 1)`. -/
theorem exists_partWeight (hq : 2 ≤ q) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 2 * (q ^ 2 - 1) / (q ^ 2 + 1)) :
    Nonempty (PartWeight q κ) := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hq
  obtain ⟨hi0, hi1⟩ := inv_bounds hq
  obtain ⟨K, A, hK, hKA, hrec⟩ := exists_psi_rec hq hκ0 hκ
  have hw : 0 < 1 - eta q := by linarith only [hη1]
  have hlim : Tendsto (fun b : ℕ => q⁻¹ ^ b) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hi0.le (by linarith only [hi1])
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (show 0 < (1 - eta q) / (16 * (2 + K)) by positivity)))
  have hlarge : ∀ b t, A ≤ b → 1 ≤ b → psi q K A b t = partH q b t := fun b t hb hb1 => by
    simp [psi, cutLinear, show b ≠ 0 by omega, not_lt.2 hb]
  refine ⟨{
    ψ := psi q K A
    B := 2 + K
    δ := (1 - eta q) / 8
    b₀ := max A b₁ + 2
    δ_pos := by positivity
    one_le_B := by linarith only [hK]
    one_le_b₀ := by omega
    ψ_zero := fun t => by simp [psi]
    h_le := ?_
    ψ_le := psi_le hq hK
    ψ_large := fun b t hb => hlarge b t (by omega) (by omega)
    gain_large := ?_
    gain_nonpos := ?_ }⟩
  · intro a t ha
    simp only [psi, show a ≠ 0 by omega, ite_false]
    linarith only [mul_nonneg hK (cutLinear_bounds (A := A) hq a).1]
  rotate_left
  · intro θ hθ a s b t ha hb
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    exact pairGain_psi_nonpos hq hK hKA hθ a s b t
  intro θ hθ a s b t ha hb
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hh := pairGain_partH hq a s b t
  have e1 := hlarge (a + 1 + (b + 1)) (s == t) (by omega) (by omega)
  have e2 := hlarge (b + 1 + 1) t (by omega) (by omega)
  have e3 := hlarge b t (by omega) (by omega)
  have e4 := hlarge (b + 1) t (by omega) (by omega)
  have hsmall := (hb₁ b (by omega)).le
  rw [le_div_iff₀ (by positivity)] at hsmall
  -- the linear part, against a finite part
  have key : eta q / 2 * (psi q K A a s * partH q (b + 2) t) + eta q / 2 * (psi q K A (a + 2) s * partH q b t) ≤
      (psi q K A (a + 1) s * (1 - κ / (2 * (a + 1))) - (1 - eta q) / 8) * partH q (b + 1) t := by
    have h0 := psi_nonneg (A := A) hq hK a s
    have h1 := psi_nonneg (A := A) hq hK (a + 1) s
    have h2 := psi_nonneg (A := A) hq hK (a + 2) s
    have h3 := psi_le (A := A) hq hK (a + 1) s
    have hr := hrec a s
    have hp := pow_pos hi0 b
    have hp1 : q⁻¹ ^ (b + 1) ≤ q⁻¹ ^ b := pow_le_pow_of_le_one hi0.le (by linarith only [hi1]) (by omega)
    have hp2 : q⁻¹ ^ (b + 2) ≤ q⁻¹ ^ b := pow_le_pow_of_le_one hi0.le (by linarith only [hi1]) (by omega)
    have g0 := (partH_bounds hq b t).2
    have g1 := (partH_bounds hq (b + 1) t).1
    have g2 := (partH_bounds hq (b + 2) t).2
    set e := q⁻¹ ^ b
    have hκa : 0 < κ / (2 * ((a : ℝ) + 1)) := by positivity
    have hLx : 0 ≤ eta q / 2 * (psi q K A a s + psi q K A (a + 2) s) :=
      mul_nonneg (half_pos hη0).le (add_nonneg h0 h2)
    set R := psi q K A (a + 1) s * (1 - κ / (2 * (a + 1))) with hR
    have hR1 : R ≤ 2 + K := by
      have := mul_nonneg h1 hκa.le
      rw [hR, mul_sub, mul_one]
      linarith only [this, h3]
    have s1 : eta q / 2 * (psi q K A a s * partH q (b + 2) t) + eta q / 2 * (psi q K A (a + 2) s * partH q b t) ≤
        eta q / 2 * (psi q K A a s + psi q K A (a + 2) s) * (1 + e) := by
      have i1 := mul_le_mul_of_nonneg_left (g2.trans (add_le_add_right hp2 1)) (mul_nonneg (half_pos hη0).le h0)
      have i2 := mul_le_mul_of_nonneg_left g0 (mul_nonneg (half_pos hη0).le h2)
      linarith only [i1, i2]
    have s2 := mul_le_mul_of_nonneg_right hr (show 0 ≤ 1 + e by linarith only [hp])
    have s3 := mul_le_mul_of_nonneg_left ((sub_le_sub_left hp1 1).trans g1)
      (show 0 ≤ R - (1 - eta q) / 8 by linarith only [hLx, hr, hw])
    have s4 := mul_le_mul_of_nonneg_right hR1 hp.le
    have s5 : 0 ≤ (1 - eta q) * e := mul_nonneg hw.le hp.le
    linarith only [s1, s2, s3, s4, s5, hsmall]
  have h4 := mul_le_mul_of_nonneg_left key (mul_nonneg hθ (show 0 ≤ 1 + θ by linarith only [hθ]))
  simp only [pairGain, Nat.add_sub_cancel, add_assoc, Nat.reduceAdd] at hh e1 e2 ⊢
  rw [e1, e2, e3, e4]
  have e5 : (((a + 1 : ℕ)) : ℝ) = a + 1 := by push_cast; ring
  rw [e5]
  have e6 : κ / 2 * (psi q K A (a + 1) s / (a + 1)) = psi q K A (a + 1) s * (κ / (2 * (a + 1))) := by
    field_simp
  rw [e6]
  have hh' := congrArg (fun z => (1 + θ) * z) hh
  simp only [mul_zero] at hh'
  linear_combination h4 + hh'

end Construct

end StrongDesign

end
