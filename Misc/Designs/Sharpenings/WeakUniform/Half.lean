import Misc.Designs.Sharpenings.StrongAdditiveUniform.Half
import Misc.Designs.Sharpenings.WeakUniform.BurnIn
import Misc.Designs.Sharpenings.WeakUniform.PositiveSmooth
import Misc.Designs.Sharpenings.WeakUniform.SmoothDecay

/-!
# One half of the circuit, for weak designs

For a circuit with the properties `Circuit.Good` and `n ≥ exp (A k)` sites, `t₂ + A u (k² log(2k) + m)` steps bring the squared
norm of every positive operator within the factor `1 + exp (-m)` of its Haar average. The leading term `t₂` does not depend on
`k`.

The steps are: burn-in (`Circuit.MergesFree.hsN_run_le_exp`), positive operators become smooth (`Circuit.smooth_of_hsN`), and the
decay of smooth operators (`Circuit.hsN_run_sub_haarCE_le_of_smooth`).

## Main result

* `Circuit.Good.hsN_run_le`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux

/-- The average over the circuit is self-adjoint in the Hilbert-Schmidt product, for copies of `U`. -/
def Circuit.SelfAdj {n : ℕ} (𝒞 : Circuit n) (q : ℕ) : Prop :=
  ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (T : ℕ) (X Y : SecOp n q t 0 α),
    Rqc.hsRe X (𝒞.run q t 0 α T Y) = Rqc.hsRe (𝒞.run q t 0 α T X) Y

theorem selfAdj_pairCircuit {n : ℕ} (hn : 2 ≤ n) (q : ℕ) : (pairCircuit hn).SelfAdj q := by
  intro t α _ _ T X Y
  rw [run_pairCircuit, run_pairCircuit]
  exact hsRe_annChanW t 0 α _ T X Y

/-! ## The sizes of the parameters -/

/-- A power of `1 - y` is at most an exponential. -/
theorem one_sub_pow_le_exp_neg {y ℓ : ℝ} (hy : y ≤ 1) {T : ℕ} (h : ℓ ≤ y * T) : (1 - y) ^ T ≤ Real.exp (-ℓ) := by
  have h1 : 1 - y ≤ Real.exp (-y) := by linarith only [Real.add_one_le_exp (-y)]
  refine (pow_le_pow_left₀ (by linarith only [hy]) h1 T).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by linarith only [h])

/-- A numerical value. -/
theorem twentyFour_le_exp_four : (24 : ℝ) ≤ Real.exp 4 := by
  have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
    (show (2.7 : ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 4)

/-- `k log (2 k)` is at most `2 exp (2 k)`. -/
theorem mul_log_two_mul_le_exp {k : ℕ} (hk : 2 ≤ k) : k * Real.log (2 * k) ≤ 2 * Real.exp (2 * k) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k by linarith only [hk2])
  have h2 := mul_le_mul_of_nonneg_left (show Real.log (2 * k) ≤ 2 * k by linarith only [h1]) (Nat.cast_nonneg k (α := ℝ))
  have h3 := le_exp_self (k : ℝ)
  have h4 := mul_le_mul h3 h3 (Nat.cast_nonneg k) (Real.exp_pos _).le
  have h5 : Real.exp (2 * (k : ℝ)) = Real.exp (k : ℝ) * Real.exp (k : ℝ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h5]
  linarith only [h2, h4]

/-- A real number and a bound for it, rounded up. -/
theorem exists_nat_ge_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ∃ T : ℕ, x ≤ T ∧ (T : ℝ) ≤ y + 1 :=
  ⟨⌈x⌉₊, Nat.le_ceil x, (Nat.ceil_lt_add_one hx).le.trans (by linarith only [hxy])⟩

/-- The start value `B` of the burn-in is compensated by `(c + 6 + 3 g) k` units of decay. -/
theorem exp_mul_burn_le {k : ℕ} (hk : 2 ≤ k) {c g B : ℝ} (hc : 1 ≤ c) (hB : B ≤ c * (k * Real.log (2 * k))) :
    Real.exp (-((c + 6 + 3 * g) * k)) * B ≤ Real.exp (-(3 * g * k)) / 8 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc0 : 0 ≤ c := by linarith only [hc]
  have h1 : 8 * B ≤ Real.exp (c + 4 + 2 * k) := by
    have h2 := mul_le_mul_of_nonneg_left (mul_log_two_mul_le_exp hk) hc0
    have h3 := mul_le_mul (le_exp_self c) twentyFour_le_exp_four (by norm_num) (Real.exp_pos c).le
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2 * (k : ℝ))).le
    have h5 : 0 ≤ c * Real.exp (2 * (k : ℝ)) := mul_nonneg hc0 (Real.exp_pos _).le
    rw [Real.exp_add, Real.exp_add]
    linarith only [hB, h2, h4, h5]
  have h6 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-((c + 6 + 3 * g) * k))).le
  rw [← Real.exp_add] at h6
  have h7 : Real.exp (-((c + 6 + 3 * g) * k) + (c + 4 + 2 * k)) ≤ Real.exp (-(3 * g * k)) := by
    refine Real.exp_le_exp.2 ?_
    have h8 : c + 4 ≤ (c + 4) * k := le_mul_of_one_le_right (by linarith only [hc0]) (by linarith only [hk2])
    linarith only [h8]
  linarith only [h6, h7]

/-- **The exponent after the burn-in**, with `ν = 1 / μ`. -/
theorem burn_exponent_le {k T₁ i₁ : ℕ} (hk : 2 ≤ k) {B μ ν c g y : ℝ} (hc : 1 ≤ c) (hB1 : 1 ≤ B)
    (hB : B ≤ c * (k * Real.log (2 * k))) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμν : μ * ν = 1)
    (hT₁ : 4 * (B * ν) * ((c + 6 + 3 * g) * k) ≤ T₁) (hi₁ : 2 * ν * ((3 * g + 4) * k) ≤ i₁) (hy : 0 ≤ y) :
    (1 - μ / (4 * B)) ^ T₁ * (B * y) + 1 + (1 - μ / 2) ^ i₁ * (3 * y) ≤ Real.exp (-(3 * g * k)) / 4 * y + 1 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 ≤ B := by linarith only [hB1]
  have h4B : 0 < 4 * B := by linarith only [hB1]
  have h1 : (1 - μ / (4 * B)) ^ T₁ ≤ Real.exp (-((c + 6 + 3 * g) * k)) := by
    refine one_sub_pow_le_exp_neg ((div_le_one h4B).2 (by linarith only [hB1, hμ1])) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ h4B]
    have h := mul_le_mul_of_nonneg_left hT₁ hμ0.le
    have e : μ * (4 * (B * ν) * ((c + 6 + 3 * g) * k)) = (c + 6 + 3 * g) * k * (4 * B) := by
      linear_combination 4 * B * ((c + 6 + 3 * g) * k) * hμν
    rwa [e] at h
  have h2 := (mul_le_mul_of_nonneg_right h1 hB0).trans (exp_mul_burn_le hk hc hB)
  have h3 : (1 - μ / 2) ^ i₁ ≤ Real.exp (-((3 * g + 4) * k)) := by
    refine one_sub_pow_le_exp_neg (by linarith only [hμ1]) ?_
    have h := mul_le_mul_of_nonneg_left hi₁ hμ0.le
    have e : μ * (2 * ν * ((3 * g + 4) * k)) = 2 * ((3 * g + 4) * k) := by
      linear_combination 2 * ((3 * g + 4) * k) * hμν
    rw [e] at h
    linarith only [h]
  have h4 : Real.exp (-((3 * g + 4) * k)) * 24 ≤ Real.exp (-(3 * g * k)) := by
    refine (mul_le_mul_of_nonneg_left twentyFour_le_exp_four (Real.exp_pos (-((3 * g + 4) * k))).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hk2])
  have h5 := mul_le_mul_of_nonneg_right h2 hy
  have h6 := mul_le_mul_of_nonneg_right h3 hy
  have h7 := mul_le_mul_of_nonneg_right h4 hy
  linarith only [h5, h6, h7]

/-- **The constant of the smooth operators**: for `n ≥ exp ((3 g + 6) k)` the factor `2 t!` is negligible. -/
theorem smooth_const_le {k t : ℕ} (hk : 2 ≤ k) (ht : t ≤ k) {g y : ℝ} (hy : Real.exp ((3 * g + 6) * k) ≤ y) :
    Real.exp (Real.exp (-(3 * g * k)) / 4 * y + 1) * (2 * t.factorial) ≤ Real.exp (Real.exp (-(3 * g * k)) * y) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := factorial_le_exp (show 1 ≤ k by omega) ht
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have h3 := mul_le_mul h2 h1 (Nat.cast_nonneg _) (Real.exp_pos 1).le
  have h4 : 9 * Real.exp (2 * (k : ℝ)) ≤ Real.exp (-(3 * g * k)) * y := by
    have h5 := mul_le_mul_of_nonneg_left hy (Real.exp_pos (-(3 * g * k))).le
    have h6 : Real.exp (-(3 * g * k)) * Real.exp ((3 * g + 6) * k) = Real.exp (4 * (k : ℝ)) * Real.exp (2 * (k : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h7 : (9 : ℝ) ≤ Real.exp (4 * (k : ℝ)) := by linarith only [Real.add_one_le_exp (4 * (k : ℝ)), hk2]
    have h8 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (2 * (k : ℝ))).le
    linarith only [h5, h6, h8]
  have h9 : 1 ≤ Real.exp (2 * (k : ℝ)) := Real.one_le_exp (by linarith only [hk2])
  refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith only [h4, h9, mul_log_two_mul_le_exp hk]

/-- **The last steps** remove the prefactor and give the error `exp (-m)`. -/
theorem gap_mul_prefactor_le {k t T₃ : ℕ} (hk : 2 ≤ k) (ht : t ≤ k) {C u m : ℝ} (hC : 1 ≤ C) (hCu : 1 ≤ C * u)
    (hT₃ : C * u * (k * Real.log (2 * k) + m + (2 * C + 12)) ≤ T₃) :
    (1 - 1 / (C * u)) ^ T₃ * (2 * t.factorial * (C + 5) + 1) ≤ Real.exp (-m) := by
  have hC0 : 0 < C := by linarith only [hC]
  have h1 := gap_pow_le_exp hCu hT₃
  have h2 := prefactor_le_exp hk ht hC
  have h3 : 0 ≤ 2 * (t.factorial : ℝ) * (C + 5) + 1 := by positivity
  calc (1 - 1 / (C * u)) ^ T₃ * (2 * t.factorial * (C + 5) + 1) ≤
      Real.exp (-(k * Real.log (2 * k) + m + (2 * C + 12))) * (Real.exp (k * Real.log (2 * k)) * Real.exp (2 * C + 12)) :=
        mul_le_mul h1 (by linarith only [h2]) h3 (Real.exp_pos _).le
    _ = Real.exp (-m) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- **The times**: `T ≥ t₂ + A u (k² log(2k) + m)` steps are enough for two burn-ins (`T₁ + i₁` steps each), the `s + ⌈t₂⌉₊` steps
for the small components, one round of merging (`i` steps) and the last `T₃` steps. -/
theorem half_times {k s T : ℕ} (hk : 2 ≤ k) {C u t₂ m g c A B ν : ℝ} (hC : 1 ≤ C) (hu : 1 ≤ u) (ht₂ : 0 ≤ t₂) (hm : 0 ≤ m)
    (hg : 0 ≤ g) (hc : 1 ≤ c) (hB1 : 1 ≤ B) (hB : B ≤ c * (k * Real.log (2 * k))) (hν0 : 0 ≤ ν) (hν : ν ≤ C * u)
    (hs : (s : ℝ) ≤ C * u * k)
    (hA : A = 8 * (c * C * (c + 6 + 3 * g)) + 4 * (C * (3 * g + 4)) + 2 * (C * (2 * g + 5)) + C * (2 * C + 14) + 6 +
      (3 * g + 6))
    (hT : t₂ + A * u * (k ^ 2 * Real.log (2 * k) + m) ≤ T) :
    ∃ T₁ i₁ i T₃ : ℕ, 4 * (B * ν) * ((c + 6 + 3 * g) * k) ≤ T₁ ∧ 2 * ν * ((3 * g + 4) * k) ≤ i₁ ∧
      2 * (2 * g + 5) * k * ν ≤ i ∧ C * u * (k * Real.log (2 * k) + m + (2 * C + 12)) ≤ T₃ ∧
      T = (T₁ + i₁) + (T₁ + i₁) + (s + ⌈t₂⌉₊ + i + T₃) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hc0 : 0 ≤ c := by linarith only [hc]
  have hu0 : 0 ≤ u := by linarith only [hu]
  have hB0 : 0 ≤ B := by linarith only [hB1]
  obtain ⟨R, hR⟩ : ∃ R, R = k * Real.log (2 * k) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact one_le_mul_log_two_mul hk
  have hR0 : 0 ≤ R := by linarith only [hR1]
  rw [← hR] at hB ⊢
  obtain ⟨P, hP⟩ : ∃ P, P = u * (R * k) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = ⌈t₂⌉₊ := ⟨_, rfl⟩
  have hwt : (w : ℝ) ≤ t₂ + 1 := by
    rw [hw]
    exact (Nat.ceil_lt_add_one ht₂).le
  rw [← hw]
  -- all sizes are at most multiples of `P`
  have hRk : (k : ℝ) ≤ R * k := le_mul_of_one_le_left hk0 hR1
  have hRR : R ≤ R * k := le_mul_of_one_le_right hR0 (by linarith only [hk2])
  have h1k : 1 ≤ R * k := hR1.trans hRR
  have huk : u * k ≤ P := by
    rw [hP]
    exact mul_le_mul_of_nonneg_left hRk hu0
  have huR : u * R ≤ P := by
    rw [hP]
    exact mul_le_mul_of_nonneg_left hRR hu0
  have huP : u ≤ P := by
    rw [hP]
    exact le_mul_of_one_le_right hu0 h1k
  have hP1 : 1 ≤ P := hu.trans huP
  have hP0 : 0 ≤ P := by linarith only [hP1]
  have hd : 0 ≤ (c + 6 + 3 * g) * k := mul_nonneg (by linarith only [hc0, hg]) hk0
  have hd3 : 0 ≤ (3 * g + 4) * k := mul_nonneg (by linarith only [hg]) hk0
  have hd2 : 0 ≤ (2 * g + 5) * k := mul_nonneg (by linarith only [hg]) hk0
  have a1 : 0 ≤ c * C * (c + 6 + 3 * g) := mul_nonneg (mul_nonneg hc0 hC0) (by linarith only [hc0, hg])
  have a2 : 0 ≤ C * (3 * g + 4) := mul_nonneg hC0 (by linarith only [hg])
  have a3 : 0 ≤ C * (2 * g + 5) := mul_nonneg hC0 (by linarith only [hg])
  have a4 : 0 ≤ C * (2 * C + 12) := mul_nonneg hC0 (by linarith only [hC0])
  obtain ⟨T₁, hT₁, hT₁'⟩ : ∃ T₁ : ℕ, 4 * (B * ν) * ((c + 6 + 3 * g) * k) ≤ T₁ ∧
      (T₁ : ℝ) ≤ 4 * (c * C * (c + 6 + 3 * g) * P) + 1 := by
    refine exists_nat_ge_le (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hB0 hν0)) hd) ?_
    have h := mul_le_mul_of_nonneg_right (mul_le_mul hB hν hν0 (mul_nonneg hc0 hR0)) hd
    have e : c * C * (c + 6 + 3 * g) * P = c * R * (C * u) * ((c + 6 + 3 * g) * k) := by
      rw [hP]
      ring
    rw [e]
    linarith only [h]
  obtain ⟨i₁, hi₁, hi₁'⟩ : ∃ i₁ : ℕ, 2 * ν * ((3 * g + 4) * k) ≤ i₁ ∧ (i₁ : ℝ) ≤ 2 * (C * (3 * g + 4) * P) + 1 := by
    refine exists_nat_ge_le (mul_nonneg (mul_nonneg (by norm_num) hν0) hd3) ?_
    have h := mul_le_mul_of_nonneg_right hν hd3
    have h' := mul_le_mul_of_nonneg_left huk a2
    linarith only [h, h']
  obtain ⟨i, hi, hi'⟩ : ∃ i : ℕ, 2 * (2 * g + 5) * k * ν ≤ i ∧ (i : ℝ) ≤ 2 * (C * (2 * g + 5) * P) + 1 := by
    refine exists_nat_ge_le (mul_nonneg (by linarith only [hd2]) hν0) ?_
    have h := mul_le_mul_of_nonneg_right hν hd2
    have h' := mul_le_mul_of_nonneg_left huk a3
    linarith only [h, h']
  have hs' : (s : ℝ) ≤ C * P := by
    have h := mul_le_mul_of_nonneg_left huk hC0
    linarith only [hs, h]
  have hlast : C * u * (R + m + (2 * C + 12)) ≤ C * P + C * (u * m) + C * (2 * C + 12) * P := by
    have h := mul_le_mul_of_nonneg_left huR hC0
    have h' := mul_le_mul_of_nonneg_left huP a4
    linarith only [h, h']
  have hpos : 0 ≤ C * u * (R + m + (2 * C + 12)) :=
    mul_nonneg (mul_nonneg hC0 hu0) (by linarith only [hR0, hm, hC0])
  -- the budget
  have e1 : A * u * (k ^ 2 * Real.log (2 * k) + m) = A * P + A * (u * m) := by
    rw [hP, hR]
    ring
  rw [e1] at hT
  have e2 : A * P = 8 * (c * C * (c + 6 + 3 * g) * P) + 4 * (C * (3 * g + 4) * P) + 2 * (C * (2 * g + 5) * P) +
      (2 * (C * P) + C * (2 * C + 12) * P) + 6 * P + (3 * g + 6) * P := by
    rw [hA]
    ring
  have h1 : 0 ≤ (3 * g + 6) * P := mul_nonneg (by linarith only [hg]) hP0
  have hCA : C ≤ A := by linarith only [hA, a1, a2, a3, a4, hg, hC0]
  have h2 := mul_le_mul_of_nonneg_right hCA (mul_nonneg hu0 hm)
  have hkey : (T₁ : ℝ) + i₁ + (T₁ + i₁) + (s + w + i) + C * u * (R + m + (2 * C + 12)) ≤ T := by
    linarith only [hT, e2, h1, h2, hT₁', hi₁', hi', hs', hlast, hwt, hP1]
  have hle : T₁ + i₁ + (T₁ + i₁) + (s + w + i) ≤ T := by
    exact_mod_cast (show (T₁ : ℝ) + i₁ + (T₁ + i₁) + (s + w + i) ≤ T by linarith only [hkey, hpos])
  obtain ⟨T₃, hT₃⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨T₁, i₁, i, T₃, hT₁, hi₁, hi, ?_, by omega⟩
  have e3 : (T : ℝ) = (T₁ : ℝ) + i₁ + (T₁ + i₁) + (s + w + i) + T₃ := by exact_mod_cast hT₃
  linarith only [hkey, e3]

/-- **One half of the circuit.** -/
theorem Circuit.Good.hsN_run_le {q : ℕ} (hq : 2 ≤ q) {C : ℝ} (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (n : ℕ) (𝒞 : Circuit n) (u t₁ t₂ β z a μ : ℝ), 𝒞.Good q u t₁ t₂ C β z a → 𝒞.SelfAdj q → 0 < μ → μ ≤ 1 → 1 / μ ≤ C * u →
      (∀ t, 𝒞.MergesFree q t μ) → ∀ k : ℕ, 2 ≤ k → Real.exp (A * k) ≤ n → ∀ (m : ℝ) (T : ℕ), 0 ≤ m →
        t₂ + A * u * (k ^ 2 * Real.log (2 * k) + m) ≤ T → ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α]
          (Y : SecOp n q t 0 α), Y.PosSemidef →
            hsN (𝒞.run q t 0 α T Y) ≤ (1 + Real.exp (-m)) * hsN (haarCE t 0 α Y) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 3 * C + 6 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 34 + 8 * (Real.log q / Real.log 2) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 8 * (c * C * (c + 6 + 3 * g)) + 4 * (C * (3 * g + 4)) + 2 * (C * (2 * g + 5)) +
    C * (2 * C + 14) + 6 + (3 * g + 6) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hg0 : 0 ≤ g := by linarith only [hg, hC]
  have hc1 : 1 ≤ c := by
    have h : 0 ≤ Real.log q / Real.log 2 := div_nonneg (Real.log_nonneg hq1R) (Real.log_nonneg one_le_two)
    linarith only [hc, h]
  have hAg : 3 * g + 6 ≤ A := by
    have a1 : 0 ≤ c * C * (c + 6 + 3 * g) := mul_nonneg (mul_nonneg (by linarith only [hc1]) hC0) (by linarith only [hc1, hg0])
    have a2 : 0 ≤ C * (3 * g + 4) := mul_nonneg hC0 (by linarith only [hg0])
    have a3 : 0 ≤ C * (2 * g + 5) := mul_nonneg hC0 (by linarith only [hg0])
    have a4 : 0 ≤ C * (2 * C + 14) := mul_nonneg hC0 (by linarith only [hC0])
    linarith only [hA, a1, a2, a3, a4]
  refine ⟨A, by linarith only [hAg, hg0], ?_⟩
  intro n 𝒞 u t₁ t₂ β z a μ G hadj hμ0 hμ1 hμC hM k hk hn m T hm hT t ht α _ _ Y hY
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN1 : Real.exp ((3 * g + 6) * k) ≤ n := (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hAg hk0)).trans hn
  have hN2 : Real.exp ((2 * g + 5) * k) ≤ n :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hg0]) hk0)).trans hN1
  -- the parameters
  obtain ⟨s, J, J', hs, hsmall, hcomp, hJ'1, hKn, hround, hΛJ⟩ := G.smooth_params hq hC hg hk (le_refl (k : ℝ)) hN2
  have hJn2 : J' + 2 ≤ n := le_trans (Nat.add_le_add_left (by norm_num : 2 ≤ 2 * 2 ^ 2) J') (hKn 2 hk)
  have hn2 : 2 ≤ n := le_trans (Nat.le_add_left 2 J') hJn2
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = 1 / μ := ⟨_, rfl⟩
  have hμν : μ * ν = 1 := by
    rw [hν]
    exact mul_one_div_cancel hμ0.ne'
  have hν0 : 0 ≤ ν := by
    rw [hν]
    exact one_div_nonneg.2 hμ0.le
  rw [← hν] at hμC
  have hB := burnA_le hq (show 1 ≤ k by omega)
  rw [← hc] at hB
  have hB1 := one_le_burnA hq1 k
  obtain ⟨T₁, i₁, i, T₃, hT₁, hi₁, hi, hT₃, hTe⟩ :=
    half_times hk hC G.one_le_u G.t₂_nonneg hm hg0 hc1 hB1 hB hν0 hμC hs hA hT
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = T₁ + i₁ := ⟨_, rfl⟩
  rw [← hb] at hTe
  have hCu : 1 ≤ C * u := one_le_mul_of_one_le_of_one_le hC G.one_le_u
  have hgg : 0 ≤ 1 - 1 / (C * u) := by
    have : 1 / (C * u) ≤ 1 := (div_le_one (by linarith only [hCu])).2 hCu
    linarith only [this]
  have hexp := burn_exponent_le hk hc1 hB1 hB hμ0 hμ1 hμν hT₁ hi₁ (Nat.cast_nonneg n (α := ℝ))
  have hconst := smooth_const_le hk ht hN1
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (-(3 * g * k)) := ⟨_, rfl⟩
  rw [← he] at hsmall hΛJ hexp hconst
  have hΛ1 : 1 ≤ Real.exp (e * n) := by
    refine Real.one_le_exp (mul_nonneg ?_ (Nat.cast_nonneg n))
    rw [he]
    exact (Real.exp_pos _).le
  -- the burn-in: every positive operator has a small norm after `b` steps
  have hburn : ∀ X : SecOp n q t 0 α, X.PosSemidef →
      hsN (𝒞.run q t 0 α b X) ≤ Real.exp (e * n) * hsN (mixRef n q t 0 (traceOut X)) := by
    intro X hX
    have h1 := Circuit.MergesFree.hsN_run_le_exp hμ0 hμ1 (hM t) hq hn2 ht α hX T₁ i₁
    have h2 := hsN_haarCE_le_hsN_mixRef hq (le_trans (Nat.le_add_left _ _) (hKn t ht)) α hX
    rw [← hb] at h1
    calc hsN (𝒞.run q t 0 α b X) ≤ Real.exp (e / 4 * n + 1) * hsN (haarCE t 0 α X) :=
          h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp) (hsN_nonneg _))
      _ ≤ Real.exp (e / 4 * n + 1) * (2 * t.factorial * hsN (mixRef n q t 0 (traceOut X))) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (e / 4 * n + 1) * (2 * t.factorial) * hsN (mixRef n q t 0 (traceOut X)) := (mul_assoc _ _ _).symm
      _ ≤ Real.exp (e * n) * hsN (mixRef n q t 0 (traceOut X)) := mul_le_mul_of_nonneg_right hconst (hsN_nonneg _)
  -- after `2 b` steps the operator is smooth
  have hsm := Circuit.smooth_of_hsN (𝒞 := 𝒞) hq1 hΛ1 α (hadj t α b) hburn hY
  obtain ⟨W, hW⟩ : ∃ W : SecOp n q t 0 α, W = 𝒞.run q t 0 α (b + b) Y := ⟨_, rfl⟩
  rw [← hW] at hsm
  have hWE : haarCE t 0 α W = haarCE t 0 α Y := by
    rw [hW]
    exact SiteLaw.haarCE_ch _ Y
  have hdecay := Circuit.hsN_run_sub_haarCE_le_of_smooth (T₃ := T₃) hq (hsmall t 0 (by omega)) hΛ1 hC0 (hcomp t) (hM t)
    hμ0.le hμ1 (G.gap t) hgg hJ'1 (hKn t ht) hJn2
    (hround μ hμ0 hμ1 i (by
      rw [div_eq_mul_one_div, ← hν]
      exact hi)) hΛJ α hsm
  have hrun : 𝒞.run q t 0 α T Y = 𝒞.run q t 0 α (s + ⌈t₂⌉₊ + i + T₃) W := by
    have h := Circuit.run_add (𝒞 := 𝒞) (b + b) (s + ⌈t₂⌉₊ + i + T₃) Y
    rw [hTe, h, ← hW]
  obtain ⟨V, hV⟩ : ∃ V : SecOp n q t 0 α, V = 𝒞.run q t 0 α (s + ⌈t₂⌉₊ + i + T₃) W := ⟨_, rfl⟩
  have hVE : haarCE t 0 α V = haarCE t 0 α Y := by
    rw [hV, ← hWE]
    exact SiteLaw.haarCE_ch _ W
  have hpyth := hsN_pythagoras (isCondExp_haarCE (n := n) (q := q) t 0 α) V
  rw [hVE] at hpyth
  rw [← hV, hWE] at hdecay
  have hlast := mul_le_mul (gap_mul_prefactor_le hk ht hC hCu hT₃) (hsN_mixRef_le_hsN_haarCE hq1 α Y) (hsN_nonneg _)
    (Real.exp_pos (-m)).le
  rw [mul_assoc] at hlast
  have hdist := hdecay.trans hlast
  rw [hrun, ← hV, hpyth]
  linarith only [hdist]

end StrongKDesign.UnifAdd

end
