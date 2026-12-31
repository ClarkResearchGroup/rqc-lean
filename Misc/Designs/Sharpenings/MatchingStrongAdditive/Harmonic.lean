import Misc.Designs.Sharpenings.MatchingStrongAdditive.Growth
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Relaxation

/-!
# The harmonic states of a mixed sector

A harmonic state has no pair in the maximally entangled state on all sites. After `(1 + η) log n/log (2 - u)` layers, `u =
2/(q² + 1)`, it is typical up to a small weight (`exists_growth`). After `(1 + η) log n/(2 log (1/u))` further layers it is
close to its Haar average (`exists_typical_relaxation`).

## Main result

* **`exists_traceNorm_harmonic`**: the number of layers has the leading term `(1/log (2 - u) + 1/(2 log (1/u))) log n`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak RoundsAux

/-- The coefficient of `log n` for one half of the circuit. For qubits it is `2.67`. -/
def leadCoef (q : ℕ) : ℝ :=
  1 / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) + 1 / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2))

/-! ## Constants -/

theorem log_two_sub_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 2 / ((q : ℝ) ^ 2 + 1) ≤ 2 / 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hq'])
  exact Real.log_pos (by linarith only [h1])

theorem log_half_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log (((q : ℝ) ^ 2 + 1) / 2) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact Real.log_pos (by nlinarith only [hq'])

/-- A multiple of `log n` exceeds every constant. -/
theorem exists_le_mul_log {c : ℝ} (hc : 0 < c) (M : ℝ) : ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → M ≤ c * Real.log n := by
  refine ⟨max 2 ⌈Real.exp (M / c)⌉₊, le_max_left _ _, fun n hn => ?_⟩
  have h1 : Real.exp (M / c) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp, div_le_iff₀ hc] at h2
  linarith only [h2]

/-! ## The averaged channel -/

theorem isHermitian_haarCE {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {X : SecOp n q p p' α}
    (hX : X.IsHermitian) : (haarCE p p' α X).IsHermitian := by
  have h := (isCondExp_haarCE (n := n) (q := q) p p' α).map_conjTranspose X
  rw [hX.eq] at h
  exact h.symm

/-- The Haar average does not increase the trace norm. -/
theorem traceNorm_haarCE_le {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {X : SecOp n q p p' α}
    (hX : X.IsHermitian) : ApproxDesign.traceNorm (haarCE p p' α X) ≤ ApproxDesign.traceNorm X :=
  traceNorm_map_le (haarCE p p' α) (fun Y hY => (isCondExp_haarCE p p' α).posSemidef Y hY)
    (fun Y => congrArg Complex.re ((isCondExp_haarCE p p' α).trace Y)) hX

/-- More layers do not increase the distance to the Haar average. -/
theorem traceNorm_matchOut_add_le {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (T s : ℕ) {X : SecOp n q p p' α}
    (hX : X.IsHermitian) :
    ApproxDesign.traceNorm (matchOut p p' α n (T + s) X - haarCE p p' α X) ≤
      ApproxDesign.traceNorm (matchOut p p' α n T X - haarCE p p' α X) := by
  have e : matchOut p p' α n (T + s) X - haarCE p p' α X =
      matchOut p p' α n s (matchOut p p' α n T X - haarCE p p' α X) := by
    rw [matchOut_add, map_sub, matchOut_haarCE]
  rw [e]
  exact traceNorm_matchOut_le s ((isHermitian_matchOut T hX).sub (isHermitian_haarCE hX))

/-! ## The growth of the support -/

/-- **Harmonic states are typical** up to a weight `κ` after the growth of the support. -/
theorem exists_typical_after_growth {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ n₀ : ℕ,
      ∀ (n T : ℕ) (α : Type) [Fintype α] [DecidableEq α] (ρ : SecOp n q (r + 1) (r' + 1) α), n₀ ≤ n → Even n →
        (1 + η) * (Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1))) ≤ T → T ≤ n →
        ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → harmProj n q (r + 1) (r' + 1) α * ρ = ρ →
          ∃ X : SecOp n q (r + 1) (r' + 1) α, X.PosSemidef ∧ X.trace.re ≤ 1 ∧ Typ (δ * n) X ∧
            ApproxDesign.traceNorm (matchOut (r + 1) (r' + 1) α n T ρ - X) ≤ κ := by
  have hq1 : 1 ≤ q := by omega
  have hR : 0 < 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) := by positivity
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℝ, κ' = κ ^ 2 / 4 / (2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1))) := ⟨_, rfl⟩
  have hκ'0 : 0 < κ' := by
    rw [hκ']
    exact div_pos (by positivity) hR
  have hκ'1 : 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * κ' = κ ^ 2 / 4 := by
    rw [hκ']
    exact (mul_comm _ _).trans (div_mul_cancel₀ _ hR.ne')
  obtain ⟨δa, hδa, ha⟩ := exists_isTrunc hq r r'
  obtain ⟨δb, hδb, hb⟩ := exists_growth hq hκ'0 hη
  refine ⟨min δa δb, lt_min hδa hδb, fun δ hδ hδ0 => ?_⟩
  obtain ⟨n₁, h₁⟩ := ha δ hδ (hδ0.trans (min_le_left _ _))
  obtain ⟨n₂, h₂⟩ := hb δ hδ (hδ0.trans (min_le_right _ _))
  refine ⟨max n₁ n₂, ?_⟩
  intro n T α _ _ ρ hn he hT hTn hρ hharm
  obtain ⟨P, hP⟩ := h₁ n ((le_max_left _ _).trans hn)
  have hgr := h₂ n T ((le_max_right _ _).trans hn) he hT hTn
  have hρ0 : ρ.PosSemidef := hρ.1
  have hρ1 : ρ.trace.re = 1 := hρ.2
  have hW : (matchOut (r + 1) (r' + 1) α n T ρ).PosSemidef := posSemidef_matchOut (r + 1) (r' + 1) α T hρ0
  have hW1 : (matchOut (r + 1) (r' + 1) α n T ρ).trace.re = 1 := by rw [re_trace_matchOut, hρ1]
  have hwt := re_trace_trunc_le hq hP (x' := 0) (κ := κ') (T := T)
    (fun V hV => hgr V (Finset.card_pos.1 (by exact_mod_cast hV))) hρ0 (typ_zero_of_harm hq1 hharm)
  rw [hκ'1, hρ1, mul_one] at hwt
  refine ⟨truncOut P (matchOut (r + 1) (r' + 1) α n T ρ), posSemidef_truncOut hP hW,
    (re_trace_truncOut_le hP hW).trans hW1.le, typ_truncOut hP _, ?_⟩
  refine (traceNorm_sub_truncOut_le hP hW hwt).trans (le_of_eq ?_)
  rw [hW1, mul_one, show κ ^ 2 / 4 = (κ / 2) ^ 2 by ring, Real.sqrt_sq (half_pos hκ).le]
  ring

/-! ## The number of layers -/

/-- The rate `w = exp (-ℓ/b)` with `b > 1` is above `2/(q² + 1) = exp (-ℓ)`, and `log (1/w) = ℓ/b`. -/
theorem exists_rate {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hb : 1 < b) : ∃ w : ℝ, 2 / ((q : ℝ) ^ 2 + 1) < w ∧ w < 1 ∧
    Real.log (1 / w) = Real.log (((q : ℝ) ^ 2 + 1) / 2) / b := by
  have hℓ := log_half_pos hq
  have hb0 : 0 < b := lt_trans one_pos hb
  have hq0 : (0 : ℝ) < ((q : ℝ) ^ 2 + 1) / 2 := by positivity
  refine ⟨Real.exp (-(Real.log (((q : ℝ) ^ 2 + 1) / 2) / b)), ?_, ?_, ?_⟩
  · have e : 2 / ((q : ℝ) ^ 2 + 1) = Real.exp (-Real.log (((q : ℝ) ^ 2 + 1) / 2)) := by
      rw [Real.exp_neg, Real.exp_log hq0, inv_div]
    rw [e]
    exact Real.exp_lt_exp.2 (neg_lt_neg (div_lt_self hℓ hb))
  · exact lt_of_lt_of_eq (Real.exp_lt_exp.2 (neg_neg_of_pos (div_pos hℓ hb0))) Real.exp_zero
  · rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

theorem div_two_mul_div {b ℓ : ℝ} (hb : b ≠ 0) (hℓ : ℓ ≠ 0) (y : ℝ) : y / (2 * (ℓ / b)) = b * (1 / (2 * ℓ) * y) := by
  rw [div_eq_iff (mul_ne_zero two_ne_zero (div_ne_zero hℓ hb))]
  have e : b * (1 / (2 * ℓ) * y) * (2 * (ℓ / b)) = b * b⁻¹ * (ℓ * ℓ⁻¹) * y := by ring
  rw [e, mul_inv_cancel₀ hb, mul_inv_cancel₀ hℓ, one_mul, one_mul]

/-- The sum of the three numbers of layers: growth, burn-in and a constant `s`. -/
theorem layers_sum_le {g ℓ x η C : ℝ} {T₁ a s T : ℝ} (hT₁ : T₁ ≤ (1 + η) * (x / g) + 1)
    (ha : a ≤ (1 + η / 2) * (1 / (2 * ℓ) * x) + C + 1) (hs : C + 2 + s ≤ η / 2 * (1 / (2 * ℓ)) * x)
    (hT : (1 + η) * ((1 / g + 1 / (2 * ℓ)) * x) ≤ T) : T₁ + (a + s) ≤ T := by
  have e : (1 + η) * ((1 / g + 1 / (2 * ℓ)) * x) =
      (1 + η) * (x / g) + (1 + η / 2) * (1 / (2 * ℓ) * x) + η / 2 * (1 / (2 * ℓ)) * x := by ring
  linarith only [hT₁, ha, hs, hT, e]

/-! ## The main result -/

/-- **Harmonic states of a mixed sector.** -/
theorem exists_traceNorm_harmonic {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) : ∃ n₀ : ℕ,
    ∀ n T : ℕ, n₀ ≤ n → Even n → (1 + η) * (leadCoef q * Real.log n) ≤ T →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : SecOp n q (r + 1) (r' + 1) α),
        ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → harmProj n q (r + 1) (r' + 1) α * ρ = ρ →
          ApproxDesign.traceNorm (matchOut (r + 1) (r' + 1) α n T ρ - haarCE (r + 1) (r' + 1) α ρ) ≤ τ := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (((q : ℝ) ^ 2 + 1) / 2) := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    exact log_two_sub_pos hq
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    exact log_half_pos hq
  have hb1 : 1 < 1 + η / 2 := by linarith only [hη]
  have hb0 : 0 < 1 + η / 2 := lt_trans one_pos hb1
  have hℓ2 : 0 < 1 / (2 * ℓ) := one_div_pos.2 (mul_pos two_pos hℓ0)
  have hτ4 : 0 < τ / 4 := by positivity
  obtain ⟨w, hw, hw1, hwlog⟩ := exists_rate hq hb1
  rw [← hℓ] at hwlog
  obtain ⟨δa, hδa, ha⟩ := exists_typical_relaxation hq r r' hw hw1
  obtain ⟨δb, hδb, hb⟩ := exists_typical_after_growth hq r r' hη hτ4
  obtain ⟨c, C, D, n₁, hc, hD, h₁⟩ := ha (min δa δb) (lt_min hδa hδb) (min_le_left _ _)
  obtain ⟨n₂, h₂⟩ := hb (min δa δb) (lt_min hδa hδb) (min_le_right _ _)
  -- the constant number of layers at the end
  have hD1 : 0 < 4 * (D + 1) := by linarith only [hD]
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (div_pos hτ hD1) (show (9 / 10 : ℝ) < 1 by norm_num)
  have hsD : D * (9 / 10 : ℝ) ^ s ≤ τ / 4 := by
    rw [lt_div_iff₀ hD1] at hs
    have h : (0 : ℝ) ≤ (9 / 10) ^ s := pow_nonneg (by norm_num) s
    linarith only [hs, h]
  obtain ⟨n₃, h₃⟩ := exists_le_exp (4 / τ) hc
  obtain ⟨n₄, -, h₄⟩ := exists_le_mul_log (mul_pos (half_pos hη) hℓ2) (|C| + 2 + s)
  obtain ⟨n₅, h₅⟩ := exists_log_le ((1 + η) / g) 1 one_pos
  obtain ⟨n₆, h₆⟩ := exists_log_le ((1 + η / 2) * (1 / (2 * ℓ))) (|C| + 1) one_pos
  refine ⟨max (max n₁ n₂) (max (max n₃ n₄) (max n₅ n₆)), ?_⟩
  intro n T hn he hT α _ _ ρ hρ hharm
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn4 : n₄ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn5 : n₅ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn6 : n₆ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hx : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hη1 : 0 ≤ 1 + η := by linarith only [hη]
  -- the growth of the support
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℕ, T₁ = ⌈(1 + η) * (Real.log (n : ℝ) / g)⌉₊ := ⟨_, rfl⟩
  have hT₁a : (1 + η) * (Real.log (n : ℝ) / g) ≤ T₁ := by
    rw [hT₁]
    exact Nat.le_ceil _
  have hT₁b : (T₁ : ℝ) ≤ (1 + η) * (Real.log (n : ℝ) / g) + 1 := by
    rw [hT₁]
    exact (Nat.ceil_lt_add_one (mul_nonneg hη1 (div_nonneg hx hg0.le))).le
  have hT₁n : T₁ ≤ n := by
    have h := h₅ n hn5
    have e : (1 + η) * (Real.log (n : ℝ) / g) = (1 + η) / g * Real.log (n : ℝ) := by ring
    have h' : (T₁ : ℝ) ≤ n := by linarith only [h, e, hT₁b]
    exact_mod_cast h'
  -- the burn-in
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 + η / 2) * (1 / (2 * ℓ) * Real.log (n : ℝ)) + |C| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact add_nonneg (mul_nonneg hb0.le (mul_nonneg hℓ2.le hx)) (abs_nonneg C)
  obtain ⟨a, haA⟩ : ∃ a : ℕ, a = ⌈A⌉₊ := ⟨_, rfl⟩
  have haa : A ≤ a := by
    rw [haA]
    exact Nat.le_ceil _
  have hab : (a : ℝ) ≤ A + 1 := by
    rw [haA]
    exact (Nat.ceil_lt_add_one hA0).le
  rw [hA] at haa hab
  have hab' : Real.log (n : ℝ) / (2 * Real.log (1 / w)) + C ≤ a := by
    rw [hwlog, div_two_mul_div hb0.ne' hℓ0.ne']
    linarith only [haa, le_abs_self C]
  have han : a ≤ n := by
    have h := h₆ n hn6
    have h' : (a : ℝ) ≤ n := by linarith only [h, hab]
    exact_mod_cast h'
  -- the total number of layers
  have hsum : T₁ + (a + s) ≤ T := by
    have hT' : (1 + η) * ((1 / g + 1 / (2 * ℓ)) * Real.log (n : ℝ)) ≤ T := by
      rw [hg, hℓ]
      exact hT
    have h := layers_sum_le hT₁b hab (h₄ n hn4) hT'
    exact_mod_cast h
  obtain ⟨k, rfl⟩ : ∃ k, T = T₁ + (a + s) + k := ⟨T - (T₁ + (a + s)), by omega⟩
  -- the trace norm
  have hρH : ρ.IsHermitian := hρ.1.isHermitian
  refine (traceNorm_matchOut_add_le (T₁ + (a + s)) k hρH).trans ?_
  rw [hg] at hT₁a
  obtain ⟨X, hX, hX1, hXT, hXd⟩ := h₂ n T₁ α ρ hn2 he hT₁a hT₁n hρ hharm
  have hrel := h₁ n a s α X hn1 he hX hX1 hXT hab' han
  have hMX : (matchOut (r + 1) (r' + 1) α n T₁ ρ - X).IsHermitian := (isHermitian_matchOut T₁ hρH).sub hX.isHermitian
  have e : matchOut (r + 1) (r' + 1) α n (T₁ + (a + s)) ρ - haarCE (r + 1) (r' + 1) α ρ =
      (matchOut (r + 1) (r' + 1) α n (a + s) (matchOut (r + 1) (r' + 1) α n T₁ ρ - X) +
        (matchOut (r + 1) (r' + 1) α n (a + s) X - haarCE (r + 1) (r' + 1) α X)) -
          haarCE (r + 1) (r' + 1) α (matchOut (r + 1) (r' + 1) α n T₁ ρ - X) := by
    rw [matchOut_add (r + 1) (r' + 1) α T₁ (a + s),
      map_sub (matchOut (q := q) (r + 1) (r' + 1) α n (a + s)), map_sub (haarCE (n := n) (q := q) (r + 1) (r' + 1) α),
      haarCE_matchOut]
    abel
  have hH1 := isHermitian_matchOut (a + s) hMX
  have hH2 := (isHermitian_matchOut (a + s) hX.isHermitian).sub (isHermitian_haarCE hX.isHermitian)
  have hN1 := traceNorm_sub_le (hH1.add hH2) (isHermitian_haarCE hMX)
  have hN2 := traceNorm_add_le hH1 hH2
  have hN3 := traceNorm_matchOut_le (a + s) hMX
  have hN4 := traceNorm_haarCE_le hMX
  have hexp : Real.exp (-c * n) ≤ τ / 4 := by
    have h := h₃ n hn3
    have h' : 4 / τ ≤ Real.exp (c * n) := by linarith only [h, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [div_le_iff₀ hτ] at h'
    have h2 := mul_le_mul_of_nonneg_left h' (Real.exp_pos (-c * n)).le
    have h3 : Real.exp (-c * n) * Real.exp (c * n) = 1 := by
      rw [← Real.exp_add, show -c * (n : ℝ) + c * n = 0 by ring, Real.exp_zero]
    rw [← mul_assoc, h3, one_mul] at h2
    linarith only [h2]
  rw [e]
  linarith only [hN1, hN2, hN3, hN4, hXd, hrel, hexp, hsD]

end StrongKDesign.MatchAdd

end
