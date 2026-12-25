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
* `PartWeight q κ`: a weight `ψ` with rate `κ` against parts of size at least `b₀`.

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
    ∃ (K : ℝ) (A : ℕ), 0 ≤ K ∧ ∀ a t, eta q / 2 * (psi q K A a t + psi q K A (a + 2) t) ≤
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
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < w / 4 by positivity)))
  refine ⟨K, max a₀ (A₁ + 1), hK, fun a t => ?_⟩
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
    have h1 := hA₁ a (by omega)
    have h2 := mul_le_mul_of_nonneg_left hc0.2 hK
    have h3 : 0 ≤ K * cutLinear q A a := mul_nonneg hK hc0.1
    have h4 : eta q / 2 * (K * cutLinear q A a) ≤ 1 * (w / 4) := by
      refine mul_le_mul (by linarith only [hη1]) (h2.trans h1.le) h3 zero_le_one
    have h5 := hbig (by omega)
    rw [e1]
    rw [e2, add_zero] at hL
    linarith only [hL, h4, h5, hloss, hw]

/-- **The weight of the parts**, with every rate below `2 (q² - 1)/(q² + 1)`. -/
theorem exists_partWeight (hq : 2 ≤ q) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 2 * (q ^ 2 - 1) / (q ^ 2 + 1)) :
    Nonempty (PartWeight q κ) := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hq
  obtain ⟨hi0, hi1⟩ := inv_bounds hq
  obtain ⟨K, A, hK, hrec⟩ := exists_psi_rec hq hκ0 hκ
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
    gain_large := ?_ }⟩
  · intro a t ha
    simp only [psi, show a ≠ 0 by omega, ite_false]
    linarith only [mul_nonneg hK (cutLinear_bounds (A := A) hq a).1]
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
