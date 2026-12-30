import Designs.Graphs.GridDAdj
import Designs.Operational.Strong
import Designs.Strong.Relative.FromTwoDesigns.StrongProof
import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.Weak.Relative.HigherMoments.Steps.Laws
import Misc.Designs.Sharpenings.GridStrongBounds.Asymptotics
import Misc.Designs.Sharpenings.GridStrongBounds.Proof
import Misc.Designs.Sharpenings.GridStrongRel.Proof

/-!
# Brickwork on a grid, strong relative error, three and more copies

Brickwork on the open grid of side `L` in `D` dimensions, `n = L ^ D` sites. By `GridStrongRelSharp` the sharp depth of
strong 2-designs with fixed relative error is `c n` to leading order, with `c = 4 D log q / log (1/lam)`. Here `lam` is
the rate `IsSiteRate`, whose value is not computed in Lean.

## Main results

* **`gridStrongRelMultiple : GridStrongRelMultiple`**: `((4.8 k + 1)/2) c n` layers form a strong `k`-design with fixed
  relative error, for all `q ≥ 2`, `D ≥ 2` and `k ≥ 1`. For `k = 3` the factor is `7.7`.
* **`gridStrongRelThird : GridStrongRelThird`**: qubits, `D = 2`, `k = 3`. If `lam ≤ 0.081`, then `17 n` layers are
  enough. This bound on `lam` is a hypothesis, it is not proved in Lean. Numerically `lam` is `0.0793` for even and
  `0.0804` for odd `L`, if the two layers of each direction follow each other. This gives `c = 2.19` and `c = 2.20`.
* **`gridStrongRelThirdExplicit : GridStrongRelThirdExplicit`**: qubits, every `D ≥ 1`, `k = 3`, without a hypothesis
  on `lam`: `47.9 n` layers are enough. The constant comes from `GridStrongRelBounds`, which has `6.22 n` in place of
  `c n`.

## Proof

The whole circuit is one strong 2-design with a very small relative error `a`. `StrongRelOfStrongTwoDesignsGeneral`, for
a list that consists of this one circuit, gives a strong `k`-design if `log (1/a)` is at least `(4.8 k - 1) n log q`
plus terms of lower order (`exists_twoDesignError`). The depth for relative error `a` is proportional to
`2 n log q + log (1/a) = (4.8 k + 1) n log q`, and for fixed error to `2 n log q`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign circuitLaw scheduleLaw)

/-! ## Statements -/

/-- **Strong `k`-designs from grid brickwork, in terms of the sharp depth for `k = 2`.** Side `L`, `D ≥ 2` dimensions,
any periodic order `σ` of the `2 D` layers. `lam` is the rate of `GridStrongRelSharp`, one number for each parity `b` of
the side, and `2 D (2 n log q) / log (1/lam)`, `n = L ^ D`, is the sharp depth of strong 2-designs with fixed relative
error, to leading order. For fixed `k`, `ε` and `δ > 0`, once `L` is large, `(1 + δ) (4.8 k + 1)/2` times this depth
gives a strong `k`-design with relative error `ε`. -/
def GridStrongRelMultiple : Prop :=
  ∀ (q D k b : ℕ) (σ : ℕ → Fin D × Fin 2), 2 ≤ q → 2 ≤ D → 1 ≤ k → b < 2 → IsBrickOrder D σ →
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsSiteRate q D σ b lam ∧
      ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε ≤ 1 → ∃ L₀ : ℕ, ∀ L T : ℕ, L₀ ≤ L → L % 2 = b →
        (1 + δ) * ((4.8 * k + 1) / 2 * (2 * D * (2 * (L : ℝ) ^ D * Real.log q) / Real.log (1 / lam))) ≤ T →
          IsStrongRelativeDesign (circuitLaw q (brickwork L D T σ).get) k ε

/-- **Three copies of qubits on the square grid, `17 n` layers**, under a hypothesis on the rate. Let `lam` be the rate
`IsSiteRate` for the order `σ` and the parity `b` of the side, and suppose that `lam ≤ 0.081`. Then for fixed `ε`, on
large grids whose side has this parity, `17 n` layers of brickwork form a strong 3-design with relative error `ε`,
`n = L ^ 2`. By `lam ≤ 0.081` the constant `8 log 2 / log (1/lam)` of `GridStrongRelSharp` is at most `2.21`. This
agrees with numerical work, but it is not proved in Lean. -/
def GridStrongRelThird : Prop :=
  ∀ (b : ℕ) (σ : ℕ → Fin 2 × Fin 2) (lam ε : ℝ), b < 2 → IsBrickOrder 2 σ → IsSiteRate 2 2 σ b lam → lam ≤ 0.081 →
    0 < ε → ε ≤ 1 → ∃ L₀ : ℕ, ∀ L T : ℕ, L₀ ≤ L → L % 2 = b → 17 * (L : ℝ) ^ 2 ≤ T →
      IsStrongRelativeDesign (circuitLaw 2 (brickwork L 2 T σ).get) 3 ε

/-- **Three copies of qubits on a grid, `47.9 n` layers**, for every dimension `D ≥ 1` and every periodic order of the
layers, `n = L ^ D`. For fixed `ε` and large `L`, `47.9 n` layers form a strong 3-design with relative error `ε`. -/
def GridStrongRelThirdExplicit : Prop :=
  ∀ (D : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 1 ≤ D → IsBrickOrder D σ → 0 < ε → ε ≤ 1 →
    ∃ L₀ : ℕ, ∀ L T : ℕ, L₀ ≤ L → 47.9 * (L : ℝ) ^ D ≤ T →
      IsStrongRelativeDesign (circuitLaw 2 (brickwork L D T σ).get) 3 ε

variable {n q : ℕ}

/-! ## One circuit with a very small error -/

private theorem two_mul_le_pow (hq : 2 ≤ q) (hn : 1 ≤ n) : 2 * n ≤ q ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : m < 2 ^ m := Nat.lt_pow_self (by norm_num)
  calc 2 * (m + 1) ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 h1
    _ = 2 ^ (m + 1) := by ring
    _ ≤ q ^ (m + 1) := Nat.pow_le_pow_left hq _

/-- The list that consists of one fixed circuit has the law of this circuit. -/
private theorem scheduleLaw_concat_fixed (l : List (Edge n)) :
    scheduleLaw q (RandomSchedule.concat [RandomSchedule.fixed l]) = circuitLaw q l.get := by
  rw [← ApproxDesign.scheduleLaw_fixed_list]
  refine scheduleLaw_congr fun f => ?_
  rw [RandomSchedule.mean_concat_cons, RandomSchedule.mean_fixed, RandomSchedule.mean_concat_nil,
    RandomSchedule.mean_fixed, List.append_nil]

/-- **A strong 2-design with a very small error is a strong `k`-design.** There is an error `a` with
`log (1/a) ≤ (4.8 k - 1) n log q + log (2n) + 2.4 log (1/ε)` such that every fixed circuit that is a strong 2-design
with relative error `a` is a strong `k`-design with relative error `ε`. -/
theorem exists_twoDesignError (hq : 2 ≤ q) (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      Real.log (1 / a) ≤ (4.8 * k - 1) * (n * Real.log q) + (Real.log (2 * n) + 2.4 * Real.log (1 / ε)) ∧
      ∀ l : List (Edge n), IsStrongRelativeDesign (circuitLaw q l.get) 2 a →
        IsStrongRelativeDesign (circuitLaw q l.get) k ε := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = n * Real.log q := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact mul_pos hn0 (Real.log_pos hq1)
  -- the numerator `d = q^n + 1 - n` lies between `q^n / 2` and `q^n`
  have hP0 : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (by linarith only [hq1]) n
  have hP : Real.log ((q : ℝ) ^ n) = u := by rw [Real.log_pow, hu]
  have hP2 : 2 * (n : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast two_mul_le_pow hq (by omega : 1 ≤ n)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (q : ℝ) ^ n + 1 - n := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_pow_add_one_sub hq n
  have hdu : Real.log d ≤ u := by
    rw [← hP]
    exact Real.log_le_log hd0 (by linarith only [hd, hn1])
  have hud : u ≤ Real.log 2 + Real.log d := by
    rw [← hP, ← Real.log_mul two_ne_zero hd0.ne']
    exact Real.log_le_log hP0 (by linarith only [hd, hP2])
  -- the exponent
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 2.4 * (2 * (n * k * Real.log q) + Real.log (1 / ε)) := ⟨_, rfl⟩
  have hY' : Y = 4.8 * (k * u) + 2.4 * Real.log (1 / ε) := by
    rw [hY, hu]
    ring
  have hku : u ≤ k * u := le_mul_of_one_le_left hu0.le hk1
  have hYu : u ≤ Y := by linarith only [hY', hku, hE, hu0]
  have hY0 : 0 < Y := hu0.trans_le hYu
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = d / n * Real.exp (-Y) := ⟨_, rfl⟩
  have hdn : 0 < d / n := div_pos hd0 hn0
  have ha0 : 0 < a := by
    rw [ha]
    exact mul_pos hdn (Real.exp_pos _)
  have hna0 : 0 < n * a := mul_pos hn0 ha0
  have hloga : Real.log a = Real.log d - Real.log n + -Y := by
    rw [ha, Real.log_mul hdn.ne' (Real.exp_pos _).ne', Real.log_div hd0.ne' hn0.ne', Real.log_exp]
  have hratio : d / (n * a) = Real.exp Y := by
    rw [div_eq_iff hna0.ne', ha]
    have e1 : Real.exp Y * Real.exp (-Y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e2 : d / n * n = d := div_mul_cancel₀ _ hn0.ne'
    calc d = d / n * n * (Real.exp Y * Real.exp (-Y)) := by rw [e1, e2, mul_one]
      _ = Real.exp Y * (n * (d / n * Real.exp (-Y))) := by ring
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn1
  refine ⟨a, ha0, ?_, ?_, fun l hl => ?_⟩
  · refine not_lt.1 fun h => ?_
    have h1 := Real.log_pos h
    linarith only [h1, hloga, hdu, hln, hYu]
  · rw [one_div, Real.log_inv, hloga, Real.log_mul two_ne_zero hn0.ne', ← hu]
    linarith only [hud, hY']
  · rw [← scheduleLaw_concat_fixed]
    refine strongRelOfStrongTwoDesignsGeneral q n k [RandomSchedule.fixed l] a ε hq hn hk ha0 ?_ hε hε1
      (fun B hB => ?_) ?_
    · rw [← hd]
      refine (one_lt_div hna0).1 ?_
      rw [hratio]
      exact Real.one_lt_exp_iff.2 hY0
    · rw [List.mem_singleton.1 hB, ApproxDesign.scheduleLaw_fixed_list]
      exact hl
    · rw [← hd, hratio, Real.log_exp, ← hY, div_self hY0.ne']
      exact (Nat.cast_one (R := ℝ)).symm.le

/-! ## Lower-order terms -/

/-- `log (2 x)` plus a constant is at most any given positive multiple of `x`, for large `x`. -/
private theorem exists_log_two_mul_le (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℝ, ∀ x : ℝ, 0 < x → N ≤ x → Real.log (2 * x) + c ≤ η * x := by
  refine ⟨2 * (Real.log (4 / η) + c) / η, fun x hx hN => ?_⟩
  have h1 : 0 < 4 / η := div_pos (by norm_num) hη
  have h2 : 0 < η * x / 2 := half_pos (mul_pos hη hx)
  have e : 4 / η * (η * x / 2) = 2 * x := by
    have h3 : 4 / η * η = 4 := div_mul_cancel₀ _ hη.ne'
    calc 4 / η * (η * x / 2) = 4 / η * η * (x / 2) := by ring
      _ = 2 * x := by
        rw [h3]
        ring
  have h4 : Real.log (2 * x) = Real.log (4 / η) + Real.log (η * x / 2) := by
    rw [← Real.log_mul h1.ne' h2.ne', e]
  have h5 := Real.log_le_sub_one_of_pos h2
  rw [div_le_iff₀ hη] at hN
  linarith only [h4, h5, hN]

/-! ## In terms of the sharp depth of strong 2-designs -/

/-- The depth for the error `a` is at most `(1 + δ) (4.8 k + 1)/2` times the leading term for a fixed error. -/
private theorem depth_le {δ η k x l A s d Λ : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k) (hx : 0 ≤ x) (hl : 0 ≤ l) (hd : 0 ≤ d)
    (hΛ : 0 < Λ) (hη : (2 + δ) * η = δ * l) (hs : s ≤ η * x) (hA : A ≤ (4.8 * k - 1) * (x * l) + s) :
    (1 + δ / 2) * (2 * d * (2 * x * l + A) / Λ) ≤ (1 + δ) * ((4.8 * k + 1) / 2 * (2 * d * (2 * x * l) / Λ)) := by
  have h1 : (2 + δ) * η * x = δ * l * x := by rw [hη]
  have h2 : (2 + δ) * A ≤ (2 + δ) * ((4.8 * k - 1) * (x * l) + η * x) :=
    mul_le_mul_of_nonneg_left (hA.trans (by linarith only [hs])) (by linarith only [hδ])
  have h3 : 0 ≤ δ * (k * (x * l)) := mul_nonneg hδ.le (mul_nonneg hk (mul_nonneg hx hl))
  have key : (1 + δ / 2) * (2 * x * l + A) ≤ (1 + δ) * ((4.8 * k + 1) * (x * l)) := by
    linear_combination 1 / 2 * h2 + 1 / 2 * h1 + 2.4 * h3
  have h4 : 0 ≤ 2 * d / Λ := div_nonneg (mul_nonneg zero_le_two hd) hΛ.le
  calc (1 + δ / 2) * (2 * d * (2 * x * l + A) / Λ) = 2 * d / Λ * ((1 + δ / 2) * (2 * x * l + A)) := by ring
    _ ≤ 2 * d / Λ * ((1 + δ) * ((4.8 * k + 1) * (x * l))) := mul_le_mul_of_nonneg_left key h4
    _ = (1 + δ) * ((4.8 * k + 1) / 2 * (2 * d * (2 * x * l) / Λ)) := by ring

/-- **`GridStrongRelMultiple` holds.** -/
theorem gridStrongRelMultiple : GridStrongRelMultiple := by
  intro q D k b σ hq hD hk hb hσ
  obtain ⟨lam, h0, h1, hrate, h⟩ := StrongDesign.GridSharp.gridStrongRelSharp q D b σ hq hD hb hσ
  refine ⟨lam, h0, h1, hrate, fun δ ε hδ hε hε1 => ?_⟩
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hΛ : 0 < Real.log (1 / lam) := Real.log_pos ((one_lt_div h0).2 h1)
  have h2δ : 0 < 2 + δ := by linarith only [hδ]
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ (2 + δ) * η = δ * Real.log q :=
    ⟨δ * Real.log q / (2 + δ), div_pos (mul_pos hδ hlq) h2δ, mul_div_cancel₀ _ h2δ.ne'⟩
  obtain ⟨L₁, hL₁⟩ := h (δ / 2) 1 (half_pos hδ) one_pos
  obtain ⟨N, hN⟩ := exists_log_two_mul_le (2.4 * Real.log (1 / ε)) hη0
  obtain ⟨L₂, hL₂⟩ := gridBounds_exists_size (D := D) (by omega) N
  refine ⟨max L₁ L₂, fun L T hL hLb hT => ?_⟩
  obtain ⟨hL2, -, hx1, hNx⟩ := hL₂ L ((le_max_right _ _).trans hL)
  have hx0 : 0 < (L : ℝ) ^ D := by linarith only [hx1]
  have hn : 2 ≤ L ^ D := StrongDesign.GridD.two_le_pow (by omega) hL2
  obtain ⟨a, ha, ha1, hla, hfin⟩ := exists_twoDesignError hq hn hk hε hε1
  rw [Nat.cast_pow] at hla
  exact hfin _ ((hL₁ L T ((le_max_left _ _).trans hL) hLb).1 a ha ha1
    ((depth_le hδ (Nat.cast_nonneg k) hx0.le hlq.le (Nat.cast_nonneg D) hΛ hη (hN _ hx0 hNx) hla).trans hT))

/-! ## Three copies of qubits on the square grid -/

/-- If `lam ≤ 0.081`, then `log (1/lam) ≥ (591/163) log 2`. -/
private theorem log_rate_ge {lam : ℝ} (h0 : 0 < lam) (h : lam ≤ 0.081) :
    591 / 163 * Real.log 2 ≤ Real.log (1 / lam) := by
  have h1 : ((2 : ℝ) ^ 3) ^ 197 ≤ (1000 / 81) ^ 163 := by norm_num
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at h2
  have h3 : (1000 / 81 : ℝ) ≤ 1 / lam := by
    rw [le_div_iff₀ h0]
    linear_combination 1000 / 81 * h
  have h4 := Real.log_le_log (by norm_num) h3
  linear_combination 1 / 163 * h2 + h4

/-- `7.7 · 8 · 163/591 < 17`. -/
private theorem third_depth_le {x Z : ℝ} (hx : 0 ≤ x) (hZ : Z ≤ 1304 / 591 * x) :
    (1 + 1 / 2000) * ((4.8 * ((3 : ℕ) : ℝ) + 1) / 2 * Z) ≤ 17 * x := by
  rw [Nat.cast_ofNat]
  calc (1 + 1 / 2000) * ((4.8 * 3 + 1) / 2 * Z) = (1 + 1 / 2000) * ((4.8 * 3 + 1) / 2) * Z := by ring
    _ ≤ (1 + 1 / 2000) * ((4.8 * 3 + 1) / 2) * (1304 / 591 * x) := mul_le_mul_of_nonneg_left hZ (by norm_num)
    _ = (1 + 1 / 2000) * ((4.8 * 3 + 1) / 2) * (1304 / 591) * x := by ring
    _ ≤ 17 * x := mul_le_mul_of_nonneg_right (by norm_num) hx

/-- **`GridStrongRelThird` holds.** -/
theorem gridStrongRelThird : GridStrongRelThird := by
  intro b σ lam ε hb hσ hrate hlam hε hε1
  obtain ⟨lam', h0, -, hrate', h⟩ := gridStrongRelMultiple 2 2 3 b σ le_rfl le_rfl (by norm_num) hb hσ
  have e : lam' = lam := by
    unfold IsSiteRate at hrate hrate'
    exact tendsto_nhds_unique hrate' hrate
  rw [e] at h0 h
  obtain ⟨L₀, hL₀⟩ := h (1 / 2000) ε (by norm_num) hε hε1
  refine ⟨L₀, fun L T hL hLb hT => ?_⟩
  have hx : 0 ≤ (L : ℝ) ^ 2 := pow_nonneg (Nat.cast_nonneg L) 2
  have h1 := log_rate_ge h0 hlam
  have hΛ : 0 < Real.log (1 / lam) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos one_lt_two)) h1
  have h2 : 2 * ((2 : ℕ) : ℝ) * (2 * (L : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ)) / Real.log (1 / lam) ≤
      1304 / 591 * (L : ℝ) ^ 2 := by
    rw [Nat.cast_ofNat, div_le_iff₀ hΛ]
    have h3 := mul_le_mul_of_nonneg_left h1 hx
    linear_combination 1304 / 591 * h3
  exact hL₀ L T hL hLb ((third_depth_le hx h2).trans hT)

/-! ## Three copies of qubits, an explicit constant -/

/-- **`GridStrongRelThirdExplicit` holds.** -/
theorem gridStrongRelThirdExplicit : GridStrongRelThirdExplicit := by
  intro D σ ε hD hσ hε hε1
  have hc : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_log_two_mul_le (2.4 * Real.log (1 / ε) + Real.log 2)
    (show 0 < Real.log (5 / 4) / 200 from div_pos hc (by norm_num))
  obtain ⟨L₀, hL₀⟩ := gridBounds_exists_size hD (max N (600 * (D : ℝ)))
  refine ⟨L₀, fun L T hL hT => ?_⟩
  obtain ⟨hL2, hL3, hx1, hMx⟩ := hL₀ L hL
  have hx0 : 0 < (L : ℝ) ^ D := by linarith only [hx1]
  have hNx := hN _ hx0 ((le_max_left _ _).trans hMx)
  have hDx := (le_max_right N (600 * (D : ℝ))).trans hMx
  have hn : 2 ≤ L ^ D := StrongDesign.GridD.two_le_pow hD hL2
  obtain ⟨a, ha, ha1, hla, hfin⟩ := exists_twoDesignError (q := 2) (k := 3) le_rfl hn (by norm_num) hε hε1
  refine hfin _ ((StrongDesign.GridBounds.gridStrongRelBounds 2 D L σ le_rfl hD hL2 hσ).2 hL3 T a ha ha1
    (le_trans ?_ hT))
  have h2a : Real.log (2 / a) = Real.log 2 + Real.log (1 / a) := by
    rw [← Real.log_mul two_ne_zero (one_div_pos.2 ha).ne', mul_one_div]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hla
  rw [Nat.cast_ofNat, show ((2 : ℝ) ^ 2 + 1) / (2 * 2) = 5 / 4 by norm_num]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.log (2 * (L : ℝ) ^ D) + (2.4 * Real.log (1 / ε) + Real.log 2) := ⟨_, rfl⟩
  rw [← hA] at hNx
  have h1 : A / Real.log (5 / 4) + 3 * (D : ℝ) ≤ 1 / 100 * (L : ℝ) ^ D := by
    have h2 : A / Real.log (5 / 4) ≤ (L : ℝ) ^ D / 200 := by
      rw [div_le_iff₀ hc]
      exact hNx.trans_eq (by ring)
    linear_combination h2 + 1 / 200 * hDx
  have h3 : 15.4 * Real.log 2 ≤ 47.884375 * Real.log (5 / 4) := by
    linear_combination 7.7 * gridBounds_log_two_le
  have h4 := gridBounds_upper_le hc hx0.le h3 h1
  have h5 : 2 * (L : ℝ) ^ D * Real.log 2 + Real.log (2 / a) ≤ (L : ℝ) ^ D * (15.4 * Real.log 2) + A := by
    rw [h2a, hA]
    linear_combination hla
  have h6 := div_le_div_of_nonneg_right h5 hc.le
  linear_combination h4 + h6 + 0.005625 * hx0

end StrongKDesign

end
