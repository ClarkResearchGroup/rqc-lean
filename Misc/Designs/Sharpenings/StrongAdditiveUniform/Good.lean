import Misc.Designs.Sharpenings.StrongAdditiveUniform.Decay
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SectorBound
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SmallComps

/-!
# The properties of a circuit that the bound needs, and smooth operators

`Circuit.Good` lists what the shared proof uses of a random circuit. Times are measured in the unit `u`: one layer for perfect
matchings, `n` gates for random pairs. The leading terms in `n` are `t₁` for the growth of the support and `t₂` for the decay of
the components. All other times are multiples of `u`.

`Circuit.Good.smoothMixes`: smooth operators converge within `t₂ + O(u k log(2k) L)` steps, for `n ≥ exp(A L)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux

variable {n : ℕ}

/-- **The properties of a circuit used in the proof**, with the time unit `u`, the leading terms `t₁`, `t₂` and one constant `C`. -/
structure Circuit.Good (𝒞 : Circuit n) (q : ℕ) (u t₁ t₂ C β z a : ℝ) : Prop where
  one_le_u : 1 ≤ u
  t₁_nonneg : 0 ≤ t₁
  t₂_nonneg : 0 ≤ t₂
  one_le_C : 1 ≤ C
  z_pos : 0 < z
  z_lt_one : z < 1
  le_log_z : 1 / C ≤ Real.log (1 / z)
  a_ge : 3 + 4 * Real.log q + 2 * Real.log (1 / z) ≤ a
  a_le : a ≤ C
  β_ge : 1 - β ≤ 1 / 64
  β_le : 1 / C ≤ 1 - β
  disj : 𝒞.Disj
  /-- the support of an operator grows to a constant fraction of the sites -/
  grows : ∀ δ : ℝ, 0 < δ → 1 / √n ≤ δ ^ 2 → δ ≤ 1 → ∃ T : ℕ, (T : ℝ) ≤ t₁ + C * u * Real.log (2 / δ) + 1 ∧ 𝒞.Grows q T ((1 - β) * n) δ
  /-- the weights of the Bell pairs become small -/
  sym : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 5 / ((1 - β) * c₀) ≤ C * u ∧ 𝒞.Symmetrizes q β c₀
  /-- the relative entropy decays -/
  ent : ∀ (k : ℕ) (e : ℝ), 2 ≤ k → 0 < e → e ≤ 1 → C * (k + Real.log (1 / e)) ≤ n → ∃ ℓ T₀ : ℕ,
    (ℓ : ℝ) ≤ C * (k + Real.log (1 / e)) ∧ (T₀ : ℝ) ≤ C * u * (k * Real.log (2 * k)) * (k + Real.log (1 / e)) ∧
      𝒞.EntropyDecays q k ℓ T₀ (e * n) ∧ 𝒞.EntropyDecaysFwd q k T₀ (e * n)
  /-- the light cones of few sites are disjoint -/
  cones : ∀ (k : ℕ) (L : ℝ), 2 ≤ L → (k : ℝ) ≤ L → ∃ s b : ℕ, (s : ℝ) ≤ C * u * L ∧ (b : ℝ) ≤ Real.exp (C * L) ∧
    ∀ J : ℕ, (J : ℝ) ≤ Real.exp (-(C * L)) * n → ∀ p p' : ℕ, p + p' ≤ k → ∃ κ : ℝ, 0 < κ ∧
      Real.exp 1 * κ ≤ Real.exp (-(a * L)) / 2 ∧ ∀ B : Finset (Fin n), B.card ≤ J →
        ConeLaw (𝒞.many s) q p p' B b κ ((q : ℝ) ^ (2 * (p + p')) * Real.exp (-(a * L)))⁻¹
  /-- small components decay -/
  comp : ∀ J J' : ℕ, 1 ≤ J → J' ≤ J → (J : ℝ) ≤ Real.exp (-C) * n → J' * Real.log (3 * n / J') ≤ J * Real.log (1 / z) →
    ∀ t : ℕ, 𝒞.CompDecays q t J J' z C ⌈t₂⌉₊
  /-- blocks of a partition merge -/
  merges : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ 1 / μ ≤ C * u ∧ ∀ t : ℕ, 𝒞.Merges q t μ
  gap : ∀ k : ℕ, 𝒞.HasGap q k (1 - 1 / (C * u))
  /-- the gates touch every site -/
  cover : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ, t₁ + t₂ + C * u * Real.log (2 / ε) ≤ T → 𝒞.Covers q T ε

theorem re_trace_nonneg_of_posSemidef' {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    0 ≤ X.trace.re := (Complex.le_def.1 hX.trace_nonneg).1

theorem le_exp_self (x : ℝ) : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]

/-- Half of a large number survives rounding down. -/
theorem half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  linarith only [h1, h2]

theorem factorial_le_exp {j k : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) : (j.factorial : ℝ) ≤ Real.exp (k * Real.log (2 * k)) := by
  have hk0 : (0 : ℝ) < 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have h1 : (j.factorial : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast (Nat.factorial_le hj).trans (Nat.factorial_le_pow k)
  rw [mul_comm, ← Real.rpow_def_of_pos hk0, Real.rpow_natCast]
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith only [hk0]) k)

/-- `k log (2 k)` is at least one. -/
theorem one_le_mul_log_two_mul {k : ℕ} (hk : 2 ≤ k) : 1 ≤ k * Real.log (2 * k) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.log 4 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith only [hk2])
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h3 : 1 ≤ Real.log (2 * k) := by linarith only [h1, h2, Real.log_two_gt_d9]
  exact one_le_mul_of_one_le_of_one_le (by linarith only [hk2]) h3

/-- `T ≥ v y` steps with the gap `1 / v` give the factor `exp (-y)`. -/
theorem gap_pow_le_exp {v y : ℝ} (hv : 1 ≤ v) {T : ℕ} (hT : v * y ≤ T) : (1 - 1 / v) ^ T ≤ Real.exp (-y) := by
  have hv0 : 0 < v := by linarith only [hv]
  have hgg : 0 ≤ 1 - 1 / v := by
    have : 1 / v ≤ 1 := (div_le_one hv0).2 hv
    linarith only [this]
  have h3 : 1 - 1 / v ≤ Real.exp (-(1 / v)) := by linarith only [Real.add_one_le_exp (-(1 / v))]
  refine (pow_le_pow_left₀ hgg h3 T).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h4 := (le_div_iff₀' hv0).2 hT
  have h5 : (T : ℝ) * -(1 / v) = -(T / v) := by ring
  rw [h5]
  exact neg_le_neg h4

/-- The prefactor in the decay of smooth operators. -/
theorem prefactor_le_exp {j k : ℕ} (hk : 2 ≤ k) (hj : j ≤ k) {C : ℝ} (hC : 1 ≤ C) :
    2 * (j.factorial : ℝ) * (C + 5) + 2 ≤ Real.exp (k * Real.log (2 * k)) * Real.exp (2 * C + 12) := by
  obtain ⟨R, hR⟩ : ∃ R, R = k * Real.log (2 * k) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact one_le_mul_log_two_mul hk
  have h4 := factorial_le_exp (show 1 ≤ k by omega) hj
  rw [← hR] at h4 ⊢
  have h5 : (1 : ℝ) ≤ Real.exp R := Real.one_le_exp (by linarith only [hR1])
  have h6 := mul_le_mul_of_nonneg_left (le_exp_self (2 * C + 12)) (Real.exp_pos R).le
  have h7 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2 * (C + 5) by linarith only [hC])
  linarith only [h5, h6, h7]

/-- **The sizes of the small sets**, for `n ≥ exp ((2 g + 5) L)` with `g = 3 C + 6`: after `s` steps all components of smooth
operators on at most `J` sites are small, and those on at most `J'` sites decay. The smoothness constant is
`exp (exp (-(3 g L)) n)`, and `J' ≥ exp (-(2 g L)) n / 2` is large enough for one round of merging. -/
theorem Circuit.Good.smooth_params {q : ℕ} (hq : 2 ≤ q) {C g : ℝ} (hC : 1 ≤ C) (hg : g = 3 * C + 6) {𝒞 : Circuit n}
    {u t₁ t₂ β z a : ℝ} (G : 𝒞.Good q u t₁ t₂ C β z a) {k : ℕ} {L : ℝ} (hk : 2 ≤ k) (hkL : (k : ℝ) ≤ L)
    (hN1 : Real.exp ((2 * g + 5) * L) ≤ n) : ∃ s J J' : ℕ, (s : ℝ) ≤ C * u * L ∧
      (∀ p p' : ℕ, p + p' ≤ k → 𝒞.SmallComps q p p' s J z (Real.exp (Real.exp (-(3 * g * L)) * n))) ∧
      (∀ t : ℕ, 𝒞.CompDecays q t J J' z C ⌈t₂⌉₊) ∧ 1 ≤ J' ∧ (∀ t : ℕ, t ≤ k → J' + 2 * t ^ 2 ≤ n) ∧
      (∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ i : ℕ, 2 * (2 * g + 5) * L / μ ≤ i → (1 - μ / 2) ^ i ≤ (J' / n : ℝ) / 2400) ∧
      Real.log (Real.exp (Real.exp (-(3 * g * L)) * n)) + 1 ≤ (J' : ℝ) / 800 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 2 ≤ L := hk2.trans hkL
  have hL0 : 0 < L := by linarith only [hL]
  have hC0 : 0 < C := by linarith only [hC]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith only [hq2])
  have hlz : 0 ≤ Real.log (1 / z) := le_trans (by positivity) G.le_log_z
  have hlzC : 2 * Real.log (1 / z) ≤ C := by linarith only [G.a_ge, G.a_le, hlq]
  have ha3 : 3 ≤ a := by linarith only [G.a_ge, hlq, hlz]
  have hgC : C ≤ g := by linarith only [hg, hC]
  have hg9 : 9 ≤ g := by linarith only [hg, hC]
  have hCL : C ≤ C * L := le_mul_of_one_le_right hC0.le (by linarith only [hL])
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hN1
  have exN : ∀ c d : ℝ, c + d ≤ 2 * g + 5 → Real.exp (c * L) ≤ Real.exp (-(d * L)) * n := by
    intro c d hcd
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hN1 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hcd hL0.le
    linarith only [this]
  have hsm : ∀ c : ℝ, 0 ≤ c → Real.exp (-(c * L)) ≤ Real.exp (-(c * 2)) := fun c hc =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hL hc))
  -- numerical values
  have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have e10 : (10000 : ℝ) ≤ Real.exp 10 := by
    have h1 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e1 10)
  have e6 : (100 : ℝ) ≤ Real.exp 6 := by
    have h1 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e1 6)
  have s6 : Real.exp (-(3 * L)) ≤ 1 / 100 := by
    refine (hsm 3 (by norm_num)).trans ?_
    rw [show -(3 * 2 : ℝ) = -6 by norm_num, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [e6]
  have s10 : Real.exp (-(5 * L)) ≤ 1 / 10000 := by
    refine (hsm 5 (by norm_num)).trans ?_
    rw [show -(5 * 2 : ℝ) = -10 by norm_num, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [e10]
  -- the parameters
  obtain ⟨s, b, hs, hb, hcone⟩ := G.cones k L hL hkL
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (-(a * L)) := ⟨_, rfl⟩
  rw [← hx] at hcone
  have hx0 : 0 < x := by rw [hx]; exact Real.exp_pos _
  have hxs : x ≤ 1 / 100 := by
    rw [hx]
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) s6
    exact mul_le_mul_of_nonneg_right ha3 hL0.le
  have hlx : Real.log (1 / x) = a * L := by rw [hx, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌊Real.exp (-(g * L)) * n⌋₊ := ⟨_, rfl⟩
  obtain ⟨J', hJ'⟩ : ∃ J' : ℕ, J' = ⌊Real.exp (-(2 * g * L)) * n⌋₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ Real.exp (-(g * L)) * n := le_trans (Real.one_le_exp (by linarith only [hL0])) (exN 1 g (by linarith only [hg9]))
  have hy2 : 1 ≤ Real.exp (-(2 * g * L)) * n := le_trans (Real.one_le_exp (by linarith only [hL0])) (exN 1 (2 * g) (by linarith only))
  have hJu : (J : ℝ) ≤ Real.exp (-(g * L)) * n := by rw [hJ]; exact Nat.floor_le (by linarith only [hy1])
  have hJl : Real.exp (-(g * L)) * n / 2 ≤ J := by rw [hJ]; exact half_le_floor hy1
  have hJ'u : (J' : ℝ) ≤ Real.exp (-(2 * g * L)) * n := by rw [hJ']; exact Nat.floor_le (by linarith only [hy2])
  have hJ'l : Real.exp (-(2 * g * L)) * n / 2 ≤ J' := by rw [hJ']; exact half_le_floor hy2
  have hJ1 : 1 ≤ J := by
    rw [hJ]; exact Nat.le_floor (by simpa using hy1)
  have hJ'1 : 1 ≤ J' := by
    rw [hJ']; exact Nat.le_floor (by simpa using hy2)
  have hJJ : J' ≤ J := by
    rw [hJ, hJ']
    refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hn0.le)
    have : 0 ≤ g * L := mul_nonneg (by linarith only [hg9]) hL0.le
    linarith only [this]
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = Real.exp (-(3 * g * L)) := ⟨_, rfl⟩
  have he₂0 : 0 < e₂ := by rw [he₂]; exact Real.exp_pos _
  have he₂g : e₂ ≤ Real.exp (-(g * L)) := by
    rw [he₂]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ g * L := mul_nonneg (by linarith only [hg9]) hL0.le
    linarith only [this]
  have hgs : ∀ c : ℝ, 0 ≤ c → c ≤ 2 * C + 1 → Real.exp (c * L) * Real.exp (-(g * L)) ≤ 1 / 10000 := by
    intro c _ hc
    rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.2 ?_) s10
    have h1 : c + 5 ≤ g := by linarith only [hc, hg, hC]
    have := mul_le_mul_of_nonneg_right h1 hL0.le
    linarith only [this]
  have hJN : (J : ℝ) ≤ n / 10000 := by
    have h1 := hgs 0 le_rfl (by linarith only [hC])
    rw [zero_mul, Real.exp_zero, one_mul] at h1
    have := mul_le_mul_of_nonneg_right h1 hn0.le
    linarith only [this, hJu]
  have hN4 : (10000 : ℝ) ≤ n := by
    refine e10.trans (le_trans (Real.exp_le_exp.2 ?_) hN1)
    have := mul_le_mul (show (5 : ℝ) ≤ 2 * g + 5 by linarith only [hg9]) hL (by norm_num) (by linarith only [hg9])
    linarith only [this]
  -- small components
  have hz' : 2 * ((q : ℝ) ^ (2 * k) * √(2 * x)) ≤ z := by
    have h1 : √(2 * x) ≤ Real.exp (-((a - 1) * L / 2)) := by
      refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
      rw [← Real.exp_nat_mul]
      have h2 : (2 : ℝ) ≤ Real.exp L := by linarith only [hL, le_exp_self L]
      calc 2 * x ≤ Real.exp L * x := mul_le_mul_of_nonneg_right h2 hx0.le
        _ = _ := by rw [hx, ← Real.exp_add]; congr 1; push_cast; ring
    have h2 : (2 : ℝ) ≤ Real.exp (L / 2) := by
      refine le_trans ?_ (Real.exp_le_exp.2 (show 1 ≤ L / 2 by linarith only [hL]))
      linarith only [e1]
    have h3 : (q : ℝ) ^ (2 * k) ≤ Real.exp (2 * L * Real.log q) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have := mul_le_mul_of_nonneg_right hkL hlq
      linarith only [this]
    have h4 : z = Real.exp (-Real.log (1 / z)) := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log G.z_pos]
    calc 2 * ((q : ℝ) ^ (2 * k) * √(2 * x)) ≤
        Real.exp (L / 2) * (Real.exp (2 * L * Real.log q) * Real.exp (-((a - 1) * L / 2))) :=
          mul_le_mul h2 (mul_le_mul h3 h1 (Real.sqrt_nonneg _) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (L / 2 + (2 * L * Real.log q + -((a - 1) * L / 2))) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-Real.log (1 / z)) := by
          refine Real.exp_le_exp.2 ?_
          have h5 := mul_le_mul_of_nonneg_right G.a_ge hL0.le
          have h6 : Real.log (1 / z) ≤ Real.log (1 / z) * L := le_mul_of_one_le_right hlz (by linarith only [hL])
          linarith only [h5, h6, hL0]
      _ = z := h4.symm
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈2 * (e₂ * n + J * (a * L)) / x⌉₊ := ⟨_, rfl⟩
  have haL : 0 ≤ a * L := mul_nonneg (by linarith only [ha3]) hL0.le
  have hMpos : 0 < 2 * (e₂ * n + J * (a * L)) / x := by
    have h1 : 0 < e₂ * n := mul_pos he₂0 hn0
    have h2 : 0 ≤ (J : ℝ) * (a * L) := mul_nonneg (Nat.cast_nonneg J) haL
    exact div_pos (by linarith only [h1, h2]) hx0
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.ceil_pos.2 hMpos
  have hMl : 2 * (e₂ * n + J * (a * L)) / x ≤ M := by rw [hM]; exact Nat.le_ceil _
  have hMu : (M : ℝ) ≤ 2 * (e₂ * n + J * (a * L)) / x + 1 := by rw [hM]; exact (Nat.ceil_lt_add_one hMpos.le).le
  have hbM : (b : ℝ) * M ≤ n / 4 := by
    have h1 : e₂ * n + J * (a * L) ≤ Real.exp (-(g * L)) * n * Real.exp (a * L) := by
      have h2 := mul_le_mul_of_nonneg_right he₂g hn0.le
      have h3 := mul_le_mul_of_nonneg_right hJu haL
      have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * L)) (show 0 ≤ Real.exp (-(g * L)) * n by positivity)
      linarith only [h2, h3, h4]
    have h2 : 2 * (e₂ * n + J * (a * L)) / x ≤ 2 * (Real.exp (-(g * L)) * n * Real.exp (a * L)) * Real.exp (a * L) := by
      rw [div_eq_mul_inv, hx, ← Real.exp_neg, neg_neg]
      exact mul_le_mul_of_nonneg_right (by linarith only [h1]) (Real.exp_pos _).le
    have h3 : Real.exp (C * L) * (Real.exp (-(g * L)) * Real.exp (a * L) * Real.exp (a * L)) ≤ Real.exp (-(5 * L)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 : C + 2 * a + 5 ≤ g := by linarith only [G.a_le, hg]
      have := mul_le_mul_of_nonneg_right h4 hL0.le
      linarith only [this]
    have h4 : Real.exp (C * L) ≤ Real.exp (-(5 * L)) * n := exN C 5 (by linarith only [hgC, hg9])
    have h5 := mul_le_mul_of_nonneg_right s10 hn0.le
    have h6 := mul_le_mul hb (hMu.trans (add_le_add h2 le_rfl)) (Nat.cast_nonneg M) (Real.exp_pos _).le
    have h7 := mul_le_mul_of_nonneg_right h3 hn0.le
    linarith only [h4, h5, h6, h7]
  have hbJ : (b : ℝ) * J ≤ n / 10000 := by
    have h1 := mul_le_mul hb hJu (Nat.cast_nonneg J) (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_right (hgs C hC0.le (by linarith only [hC])) hn0.le
    linarith only [h1, h2]
  have hlogΛ : Real.log (Real.exp (e₂ * n)) = e₂ * n := Real.log_exp _
  have hΛ1 : 1 ≤ Real.exp (e₂ * n) := Real.one_le_exp (mul_nonneg he₂0.le hn0.le)
  have hsmall : ∀ p p' : ℕ, p + p' ≤ k → 𝒞.SmallComps q p p' s J z (Real.exp (e₂ * n)) := by
    intro p p' hp
    obtain ⟨κ, hκ, hκx, hlaw⟩ := hcone J (hJu.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hgC hL0.le))) hn0.le)) p p' hp
    refine Circuit.smallComps_of_cones (M := M) (by omega) hκ hx0 (by linarith only [hxs]) hκx hlaw hΛ1 hM1 ?_ ?_ ?_
      G.z_lt_one.le ?_
    · rw [hlogΛ, hlx, div_le_iff₀ (Nat.cast_pos.2 hM1)]
      have h1 := (div_le_iff₀ hx0).1 hMl
      linarith only [h1]
    · have h1 : (b : ℝ) * M + J + b * J ≤ n := by linarith only [hbM, hJN, hbJ, hn0]
      exact_mod_cast h1
    · refine le_trans ?_ hz'
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) two_pos.le
      exact pow_le_pow_right₀ (by linarith only [hq2]) (by omega)
    · -- no Bell pairs in a smooth operator
      have hJn : J ≤ n := by exact_mod_cast (show (J : ℝ) ≤ n by linarith only [hJN, hn0])
      have h1 : ((q : ℝ) ^ (n - J))⁻¹ = Real.exp (-((n - J) * Real.log q)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, ← Real.exp_neg, Nat.cast_sub hJn, mul_comm]
      have h2 : z ^ (2 * J) = Real.exp (-(2 * J * Real.log (1 / z))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos G.z_pos, one_div, Real.log_inv]
        congr 1
        push_cast
        ring
      have h3 : (4 : ℝ) ≤ Real.exp 4 := le_exp_self 4
      have h4 : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos hq2
      have h5 : (0.69 : ℝ) ≤ Real.log q := by linarith only [h4, Real.log_two_gt_d9]
      have h6 : e₂ * n ≤ n / 10000 := by
        have h7 := hgs 0 le_rfl (by linarith only [hC])
        rw [zero_mul, Real.exp_zero, one_mul] at h7
        have := mul_le_mul_of_nonneg_right (he₂g.trans h7) hn0.le
        linarith only [this]
      have h8 : 2 * J * Real.log (1 / z) ≤ n / 10000 := by
        have h9 : 2 * Real.log (1 / z) ≤ Real.exp (C * L) := hlzC.trans (hCL.trans (le_exp_self _))
        have h10 := mul_le_mul hJu h9 (by linarith only [hlz]) (by positivity)
        have h11 := mul_le_mul_of_nonneg_right (hgs C hC0.le (by linarith only [hC])) hn0.le
        linarith only [h10, h11]
      have h12 : 0.69 * ((n : ℝ) - J) ≤ (n - J) * Real.log q := by
        have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (n : ℝ) - J by linarith only [hJN, hn0])
        linarith only [this]
      rw [h1, h2]
      calc 4 * Real.exp (e₂ * n) ^ 2 * Real.exp (-((n - J) * Real.log q)) ≤
          Real.exp 4 * Real.exp (e₂ * n) ^ 2 * Real.exp (-((n - J) * Real.log q)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) (Real.exp_pos _).le
        _ = Real.exp (4 + 2 * (e₂ * n) + -((n - J) * Real.log q)) := by
            rw [Real.exp_add, Real.exp_add, ← Real.exp_nat_mul]
            norm_num
        _ ≤ _ := Real.exp_le_exp.2 (by linarith only [h6, h8, h12, hJN, hN4])
  -- decay of the components
  have hcomp : ∀ t : ℕ, 𝒞.CompDecays q t J J' z C ⌈t₂⌉₊ := by
    refine G.comp J J' hJ1 hJJ (hJu.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) hn0.le)) ?_
    · have := mul_le_mul_of_nonneg_right hgC hL0.le
      linarith only [this, hCL]
    · have hJ'0 : (0 : ℝ) < J' := by exact_mod_cast hJ'1
      have hgL : 0 ≤ g * L := mul_nonneg (by linarith only [hg9]) hL0.le
      have h1 : 3 * n / (J' : ℝ) ≤ Real.exp (2 + 2 * g * L) := by
        rw [div_le_iff₀ hJ'0]
        have h2 : (6 : ℝ) ≤ Real.exp 2 := by
          have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h3]
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e1 2)
        have h3 := mul_le_mul_of_nonneg_left hJ'l (Real.exp_pos (2 + 2 * g * L)).le
        have h4 : Real.exp (2 + 2 * g * L) * (Real.exp (-(2 * g * L)) * n / 2) = Real.exp 2 * n / 2 := by
          rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
          congr 3
          ring
        have h5 := mul_le_mul_of_nonneg_right h2 hn0.le
        linarith only [h3, h4, h5]
      have h2 : Real.log (3 * n / J') ≤ 2 + 2 * g * L := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact h1
      have h3 : 2 + 2 * g * L ≤ 4 * Real.exp (g * L / 2) := by
        have := Real.add_one_le_exp (g * L / 2)
        linarith only [this]
      have h4 := mul_le_mul hJ'u (h2.trans h3) (Real.log_nonneg (by
        rw [le_div_iff₀ hJ'0]
        have : (J' : ℝ) ≤ J := by exact_mod_cast hJJ
        linarith only [this, hJN, hn0])) (by positivity)
      have h5 := mul_le_mul hJl G.le_log_z (by positivity) (Nat.cast_nonneg J)
      refine h4.trans (le_trans ?_ h5)
      have h6 : 8 * C ≤ Real.exp (g * L / 2) := by
        have h7 := mul_le_mul_of_nonneg_left hL (show 0 ≤ g / 2 by linarith only [hg9])
        refine le_trans ?_ (Real.exp_le_exp.2 (show 6 + 3 * C ≤ g * L / 2 by linarith only [h7, hg]))
        rw [Real.exp_add]
        have h8 := mul_le_mul e6 (Real.add_one_le_exp (3 * C)) (by linarith only [hC]) (Real.exp_pos 6).le
        linarith only [h8, hC]
      have h7 : Real.exp (-(2 * g * L)) * n * (4 * Real.exp (g * L / 2)) =
          4 * (Real.exp (-(g * L)) * n) * Real.exp (-(g * L / 2)) := by
        have h8 : Real.exp (-(2 * g * L)) * Real.exp (g * L / 2) = Real.exp (-(g * L)) * Real.exp (-(g * L / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linear_combination 4 * n * h8
      rw [h7, Real.exp_neg (g * L / 2)]
      have h8 : (Real.exp (g * L / 2))⁻¹ ≤ (8 * C)⁻¹ := inv_anti₀ (by positivity) h6
      have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 4 * (Real.exp (-(g * L)) * n) by positivity)
      refine h9.trans (le_of_eq ?_)
      field_simp
      ring
  -- the round of merging
  have hi' : ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ i : ℕ, 2 * (2 * g + 5) * L / μ ≤ i → (1 - μ / 2) ^ i ≤ (J' / n : ℝ) / 2400 := by
    intro μ hμ0 hμ1 i hil
    have h1 : (1 - μ / 2) ^ i ≤ Real.exp (-(2 * g * L + 5 * L)) := by
      have h2 : 1 - μ / 2 ≤ Real.exp (-(μ / 2)) := by linarith only [Real.add_one_le_exp (-(μ / 2))]
      refine (pow_le_pow_left₀ (by linarith only [hμ1]) h2 i).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h3 := (div_le_iff₀ hμ0).1 hil
      linarith only [h3]
    refine h1.trans ?_
    rw [neg_add, Real.exp_add]
    have h2 := mul_le_mul_of_nonneg_left s10 (Real.exp_pos (-(2 * g * L))).le
    have h3 : Real.exp (-(2 * g * L)) / 2 ≤ J' / n := by
      rw [le_div_iff₀ hn0]
      linarith only [hJ'l]
    have h4 := Real.exp_pos (-(2 * g * L))
    linarith only [h2, h3, h4]
  have hΛJ : Real.log (Real.exp (e₂ * n)) + 1 ≤ (J' : ℝ) / 800 := by
    rw [hlogΛ]
    have h1 : e₂ ≤ Real.exp (-(2 * g * L)) * (1 / 10000) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left s10 (Real.exp_pos _).le)
      rw [he₂, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ g by linarith only [hg9]) hL0.le
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right h1 hn0.le
    have h3 : 10000 ≤ Real.exp (-(2 * g * L)) * n := by
      refine le_trans (e10.trans (Real.exp_le_exp.2 ?_)) (exN 5 (2 * g) (by linarith only))
      linarith only [hL]
    linarith only [h2, h3, hJ'l]
  have hKn : ∀ t : ℕ, t ≤ k → J' + 2 * t ^ 2 ≤ n := by
    intro t ht
    have hK : t * t ≤ k * k := Nat.mul_le_mul ht ht
    have h1 : (k : ℝ) ≤ Real.exp (L * 1) := by rw [mul_one]; exact hkL.trans (le_exp_self L)
    have h2 : (k : ℝ) * k ≤ Real.exp (2 * L) := by
      refine (mul_le_mul h1 h1 (Nat.cast_nonneg k) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 := exN 2 5 (by linarith only [hg9])
    have h4 := mul_le_mul_of_nonneg_right s10 hn0.le
    have h5 : (t : ℝ) * (t : ℝ) ≤ k * k := by exact_mod_cast hK
    have h6 : (J' : ℝ) ≤ J := by exact_mod_cast hJJ
    have h7 : (J' : ℝ) + 2 * (t : ℝ) ^ 2 ≤ n := by
      rw [pow_two]
      linarith only [h2, h3, h4, h5, h6, hJN, hn0]
    exact_mod_cast h7
  rw [← he₂]
  exact ⟨s, J, J', hs, hsmall, hcomp, hJ'1, hKn, hi', hΛJ⟩

/-- **Smooth operators converge**, with an error `exp (-L)`, for `n ≥ exp (A L)`. -/
theorem Circuit.Good.smoothMixes {q : ℕ} (hq : 2 ≤ q) {C : ℝ} (hC : 1 ≤ C) : ∃ A h : ℝ, 1 ≤ A ∧ 1 ≤ h ∧
    ∀ (n : ℕ) (𝒞 : Circuit n) (u t₁ t₂ β z a : ℝ), 𝒞.Good q u t₁ t₂ C β z a → ∀ (k : ℕ) (L : ℝ), 2 ≤ k → (k : ℝ) ≤ L →
      Real.exp (A * L) ≤ n → ∃ T : ℕ, (T : ℝ) ≤ t₂ + A * u * (k * Real.log (2 * k) * L) ∧ ∀ p p' : ℕ, p + p' ≤ k →
        𝒞.SmoothMixes q p p' T (Real.exp (Real.exp (-(h * L)) * n)) (Real.exp (-L)) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 3 * C + 6 := ⟨_, rfl⟩
  refine ⟨C + 1 + (2 * (2 * g + 5) * C + 1) + (C * (2 * C + 15) + 1) + 2 * g + 5, 3 * g, ?_, by linarith only [hg, hC], ?_⟩
  · have h1 : 0 ≤ (2 * g + 5) * C := mul_nonneg (by linarith only [hg, hC]) (by linarith only [hC])
    have h2 : 0 ≤ C * (2 * C + 15) := mul_nonneg (by linarith only [hC]) (by linarith only [hC])
    linarith only [h1, h2, hg, hC]
  intro n 𝒞 u t₁ t₂ β z a G k L hk hkL hn
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 2 ≤ L := hk2.trans hkL
  have hL0 : 0 < L := by linarith only [hL]
  have hC0 : 0 < C := by linarith only [hC]
  have hu0 : 0 < u := by linarith only [G.one_le_u]
  have hg9 : 9 ≤ g := by linarith only [hg, hC]
  -- large `n`
  have hN1 : Real.exp ((2 * g + 5) * L) ≤ n := by
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hL0.le)) hn
    have h1 : 0 ≤ (2 * g + 5) * C := mul_nonneg (by linarith only [hg9]) hC0.le
    have h2 : 0 ≤ C * (2 * C + 15) := mul_nonneg hC0.le (by linarith only [hC])
    linarith only [h1, h2, hC]
  obtain ⟨s, J, J', hs, hsmall, hcomp, hJ'1, hKn, hi', hΛJ⟩ := G.smooth_params hq hC hg hk hkL hN1
  obtain ⟨μ, hμ0, hμ1, hμC, hmer⟩ := G.merges
  have hΛ1 : 1 ≤ Real.exp (Real.exp (-(3 * g * L)) * n) :=
    Real.one_le_exp (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg n))
  -- the times
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌈2 * (2 * g + 5) * L / μ⌉₊ := ⟨_, rfl⟩
  have h2g : 0 ≤ 2 * (2 * g + 5) * L := mul_nonneg (by linarith only [hg9]) hL0.le
  have hil : 2 * (2 * g + 5) * L / μ ≤ i := by rw [hi]; exact Nat.le_ceil _
  have hiu : (i : ℝ) ≤ 2 * (2 * g + 5) * L * (C * u) + 1 := by
    rw [hi]
    refine (Nat.ceil_lt_add_one (div_nonneg h2g hμ0.le)).le.trans (add_le_add ?_ le_rfl)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hμC h2g
  obtain ⟨R, hR⟩ : ∃ R, R = k * Real.log (2 * k) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact one_le_mul_log_two_mul hk
  have hCu : 1 ≤ C * u := one_le_mul_of_one_le_of_one_le hC G.one_le_u
  have hCu0 : 0 < C * u := by linarith only [hCu]
  obtain ⟨T₃, hT₃⟩ : ∃ T₃ : ℕ, T₃ = ⌈C * u * (R + 2 * L + (2 * C + 12))⌉₊ := ⟨_, rfl⟩
  have hT₃l : C * u * (R + 2 * L + (2 * C + 12)) ≤ T₃ := by rw [hT₃]; exact Nat.le_ceil _
  have hT₃u : (T₃ : ℝ) ≤ C * u * (R + 2 * L + (2 * C + 12)) + 1 := by
    rw [hT₃]
    exact (Nat.ceil_lt_add_one (mul_nonneg hCu0.le (by linarith only [hR1, hL, hC]))).le
  have hgg : 0 ≤ 1 - 1 / (C * u) := by
    have : 1 / (C * u) ≤ 1 := (div_le_one hCu0).2 hCu
    linarith only [this]
  refine ⟨s + ⌈t₂⌉₊ + i + T₃, ?_, fun p p' hp α _ _ Gm Y hGm hY => ?_⟩
  · have h1 : ((⌈t₂⌉₊ : ℕ) : ℝ) ≤ t₂ + 1 := (Nat.ceil_lt_add_one G.t₂_nonneg).le
    have hRL : L ≤ R * L := le_mul_of_one_le_left hL0.le hR1
    have hRR : R ≤ R * L := le_mul_of_one_le_right (by linarith only [hR1]) (by linarith only [hL])
    have h1L : 1 ≤ R * L := hR1.trans hRR
    have hu1 : R * L ≤ u * (R * L) := le_mul_of_one_le_left (by linarith only [h1L]) G.one_le_u
    have h2 := mul_le_mul_of_nonneg_left hRL (show 0 ≤ C * u by linarith only [hCu])
    have h3 := mul_le_mul_of_nonneg_left hRL (show 0 ≤ 2 * (2 * g + 5) * (C * u) from
      mul_nonneg (by linarith only [hg9]) hCu0.le)
    have h4 : R + 2 * L + (2 * C + 12) ≤ (2 * C + 15) * (R * L) := by
      have := mul_le_mul_of_nonneg_left h1L (show 0 ≤ 2 * C + 12 by linarith only [hC])
      linarith only [this, hRL, hRR]
    have h5 := mul_le_mul_of_nonneg_left h4 hCu0.le
    have h6 : 0 ≤ (2 * g + 5) * (u * (R * L)) := mul_nonneg (by linarith only [hg9]) (by linarith only [hu1, h1L])
    rw [← hR]
    push_cast
    linarith only [hs, h1, hiu, hT₃u, h2, h3, h5, h6, hu1, h1L]
  · have h1 := Circuit.traceNorm_smooth_le hq (hsmall p p' hp) hΛ1 hC0.le (hcomp (p + p')) (hmer (p + p')) hμ0.le hμ1
      (G.gap (p + p')) hgg hJ'1 (hKn (p + p') hp) (hi' μ hμ0 hμ1 i hil) hΛJ (T₃ := T₃) hGm hY
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (re_trace_nonneg_of_posSemidef' hGm.posSemidef))
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    have h2 : (1 - 1 / (C * u)) ^ T₃ ≤ Real.exp (-(R + 2 * L + (2 * C + 12))) := gap_pow_le_exp hCu hT₃l
    have h3 : (2 * ((p + p').factorial : ℝ) * (C + 5) + 2) ≤ Real.exp R * Real.exp (2 * C + 12) := by
      rw [hR]
      exact prefactor_le_exp hk hp hC
    calc (2 * ((p + p').factorial : ℝ) * (C + 5) + 2) * (1 - 1 / (C * u)) ^ T₃ ≤
        Real.exp R * Real.exp (2 * C + 12) * Real.exp (-(R + 2 * L + (2 * C + 12))) :=
          mul_le_mul h3 h2 (pow_nonneg hgg _) (by positivity)
      _ = Real.exp (-L) ^ 2 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring

end StrongKDesign.UnifAdd

end
