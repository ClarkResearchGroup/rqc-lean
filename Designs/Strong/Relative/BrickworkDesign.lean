import Designs.Graphs.Staircase
import Designs.Strong.Relative.BrickworkNorm
import Designs.Strong.Relative.BurnIn
import Designs.Weak.Relative.HigherMoments.Criteria.Proof

/-!
# Strong relative-error `k`-designs from one-dimensional brickwork

`T` alternating layers of brickwork on an open chain of `n ≥ 2` sites, with independent Haar gates on `U(q²)` and
`q ≥ 2`, form a strong `k`-design with two-sided relative error `ε ≤ 1` if
`T ≥ (n k log q + log (1/ε)) / brickRate q + 5 · 10⁶ log(q) relCount k n 1`. The matching lower bound is in
`Results/Strong/Relative.lean`.

## Proof

By `hsN_chainBrickwork_sub_haarCE_le` the averaged channel of the circuit differs from the global twirl by at most
`exp (− brickRate q (T − 1))` in Hilbert–Schmidt operator norm, in every sector and for every reference. Two consecutive
layers contain every edge of the chain, so they are a window. Hence `2 K` layers contain `K` windows, and with
`K ≥ 2 · 10⁶ log(q) relCount k n 1` they are a weak `k`-design with relative error `1` (`relKDesign`). With these layers
as a burn-in, `isStrongRelativeDesign_of_burnIn_count` gives the count.

For all `k` and all `ε > 0` the criterion `strongRelLe_of_chanList_contraction`, without a burn-in, has the factor
`q^(2nk)`.

## Main results

* `measChoi_circuitLaw`: the Choi matrix of a fixed circuit as the value of its averaged channel;
* `hasWindowsL_chainBrickwork`: `2 K` layers contain `K` windows;
* **`brickworkRelDesign : BrickworkRelDesign`**: the strong `k`-design with relative error `ε`;
* **`brickworkRelDesign_all : BrickworkRelDesignAll`**: a larger number of layers, for all `k` and all `ε > 0`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-! ## The rate of a layer -/

/-- The rate `log ((q² + 1) / (2 q))` of one brickwork layer. -/
def brickRate (q : ℕ) : ℝ := Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))

/-- The rate of a brickwork layer is positive for `q ≥ 2`. -/
theorem brickRate_pos {q : ℕ} (hq : 2 ≤ q) : 0 < brickRate q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine Real.log_pos ?_
  rw [one_lt_div (by linarith)]
  nlinarith only [hq']

/-- The rate is at least `1/5`. -/
theorem one_le_five_mul_brickRate {q : ℕ} (hq : 2 ≤ q) : 1 ≤ 5 * brickRate q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((q : ℝ) ^ 2 + 1) / (2 * q) by positivity)
  have h1 : (((q : ℝ) ^ 2 + 1) / (2 * q))⁻¹ ≤ 4 / 5 := by
    rw [inv_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hq']
  rw [brickRate]
  linarith only [h, h1]

/-- The contraction factor of a brickwork layer is `2 q / (q² + 1) = exp (− brickRate q)`. -/
theorem exp_neg_brickRate {q : ℕ} (hq : 2 ≤ q) :
    Real.exp (-brickRate q) = 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [brickRate, Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- For `T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q` one has `(2 q / (q² + 1))^(T − 1) q^(2nk) ≤ ε`. -/
theorem brickFactor_pow_mul_le {q k n T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hε : 0 < ε)
    (hT : 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / brickRate q ≤ T) :
    (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (T - 1) * ((q : ℝ) ^ (k * n) * (q : ℝ) ^ (k * n)) ≤ ε := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hT1 : (T : ℝ) ≤ ((T - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : T ≤ T - 1 + 1)
  have h : (2 * n * k * Real.log q + Real.log (1 / ε)) / brickRate q ≤ ((T - 1 : ℕ) : ℝ) := by linarith
  rw [div_le_iff₀ (brickRate_pos hq), one_div, Real.log_inv] at h
  have hp : (q : ℝ) ^ (k * n) = Real.exp (((k * n : ℕ) : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq']
  rw [← exp_neg_brickRate hq, ← Real.exp_nat_mul, hp, ← Real.exp_add, ← Real.exp_add]
  refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log hε).le
  push_cast
  linarith

/-! ## The windows of brickwork -/

/-- Brickwork with `T + 1` layers is one layer followed by brickwork with `T` layers. -/
theorem chainBrickwork_succ' (n s T : ℕ) :
    chainBrickwork n s (T + 1) = chainLayer n (s % 2) ++ chainBrickwork n (s + 1) T := by
  have e : (fun t => chainLayer n ((s + (t + 1)) % 2)) = fun t => chainLayer n ((s + 1 + t) % 2) :=
    funext fun t => by rw [show s + (t + 1) = s + 1 + t by omega]
  unfold chainBrickwork
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  exact congrArg (fun f => chainLayer n (s % 2) ++ (List.range T).flatMap f) e

/-- `2 K` layers of brickwork contain `K` windows. -/
theorem hasWindowsL_chainBrickwork {n : ℕ} (hn : 2 ≤ n) (K : ℕ) :
    ∀ s : ℕ, HasWindowsL (chainBrickwork n s (2 * K)) K IsWindow := by
  induction K with
  | zero => exact fun s => hasWindowsL_zero _ _
  | succ K ih =>
    intro s
    refine hasWindowsL_succ.2 ⟨[], chainLayer n (s % 2) ++ chainLayer n ((s + 1) % 2), _,
      SimpleGraph.Connected.mono (SimpleGraph.fromEdgeSet_mono ?_) (stair_isWindow hn), ih (s + 2), ?_⟩
    · rintro z ⟨e, he, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
      have hm : ∀ r, i.1 % 2 = r → stairGate n i ∈ chainLayer n r := fun r h =>
        List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simpa using h⟩, rfl⟩
      exact ⟨_, List.mem_append.2 ((by omega : i.1 % 2 = s % 2 ∨ i.1 % 2 = (s + 1) % 2).imp (hm _) (hm _)), rfl⟩
    · rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, chainBrickwork_succ', chainBrickwork_succ', List.nil_append,
        List.append_assoc]

/-! ## The strong design -/

/-- The Choi matrix of the circuit with gate list `l` is the image of the entangled state under its averaged channel. -/
theorem measChoi_circuitLaw {n q : ℕ} (p p' : ℕ) (l : List (Edge n)) :
    measChoi p p' (circuitLaw q l.get) = chanList p p' (PReg n q p p') l (bellOmega (PReg n q p p')) := by
  rw [← (isLawOf_circuitLaw l.get).secChoi_eq p p', secChoi_lawAvg]
  exact secChoi_circuitAvgC q p p' l

/-- **Strong relative-error `k`-designs from one-dimensional brickwork**, with the first layers as a burn-in. -/
theorem brickworkRelDesign : BrickworkRelDesign := by
  intro q k n s ε hq hk hn hε hε1 T hT
  have hρ := brickRate_pos hq
  have hW := one_le_log_mul_relCount hq hk (by omega : 1 ≤ n)
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hQ : 0 ≤ n * k * Real.log q :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  change (n * k * Real.log q + Real.log (1 / ε)) / brickRate q + _ ≤ (T : ℝ) at hT
  rw [mul_assoc (5 * 10 ^ 6 : ℝ)] at hT
  set K := ⌈2 * 10 ^ 6 * Real.log q * relCount k n 1⌉₊ with hK
  rw [mul_assoc] at hK
  set W := Real.log q * relCount k n 1 with hWdef
  have hK1 : (K : ℝ) < 2 * 10 ^ 6 * W + 1 := hK ▸ Nat.ceil_lt_add_one (by linarith only [hW])
  have hmain : (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / brickRate q + (2 * K + 1) ≤ T := by
    have h1 : 6 * W / brickRate q ≤ 30 * W := by
      rw [div_le_iff₀ hρ]
      have := mul_le_mul_of_nonneg_left (one_le_five_mul_brickRate hq) (by linarith only [hW] : 0 ≤ 6 * W)
      linarith only [this]
    rw [add_div]
    linarith only [hK1, hW, h1, hT]
  have h0 : 0 ≤ (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / brickRate q :=
    div_nonneg (by linarith only [hQ, hE, hW]) hρ.le
  obtain ⟨T₁, rfl⟩ : ∃ T₁, T = 2 * K + (T₁ + 1) := by
    have h1 : 2 * K + 1 ≤ T := by
      have : ((2 * K + 1 : ℕ) : ℝ) ≤ T := by push_cast; linarith only [hmain, h0]
      exact_mod_cast this
    exact ⟨T - (2 * K + 1), by omega⟩
  have hburn : IsRelativeDesign (circuitLaw q (chainBrickwork n s (2 * K)).get) k 1 :=
    relKDesign q k n _ K _ 1 hq hk hn one_pos le_rfl ((hasWindows_get_iff _ _ _).2 (hasWindowsL_chainBrickwork hn K s))
      (Nat.le_ceil _)
  have := nonempty_reg (n := n) (show 1 ≤ q by omega)
  refine isStrongRelativeDesign_of_burnIn_count (D := T₁ * brickRate q) hq hk hε (fun p p' hp V =>
    (formAvg_sectorVec_le hburn hp V).trans (by linarith only [(Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)]))
    (fun p p' _ => ?_) ?_
  · have h := hsN_chainBrickwork_sub_haarCE_le p p' (PReg n q p p') hq hn (s + 2 * K) (T₁ + 1)
      (measChoi p p' (circuitLaw q (chainBrickwork n s (2 * K)).get))
    rw [← exp_neg_brickRate hq, ← Real.exp_nat_mul, Nat.add_sub_cancel, mul_neg, measChoi_circuitLaw, ← chanList_append,
      ← chainBrickwork_add, haarCE_chanList, ← measChoi_haar] at h
    rwa [measChoi_circuitLaw, measChoi_circuitLaw]
  · rw [← div_le_iff₀ hρ]
    push_cast at hmain
    linarith only [hmain]

/-- **Strong relative-error `k`-designs from one-dimensional brickwork, for every `k` and every `ε > 0`**, in depth
`1 + (2 n k log q + log (1/ε)) / log ((q² + 1) / (2 q))`. `BrickworkRelDesign` (`Results/Strong/Relative.lean`) has
half of the main term, and a burn-in. -/
def BrickworkRelDesignAll : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε →
    ∀ T : ℕ, 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ T →
      ApproxDesign.IsStrongRelativeDesign (ApproxDesign.circuitLaw q (chainBrickwork n s T).get) k ε

theorem brickworkRelDesign_all : BrickworkRelDesignAll := by
  intro q k n s ε hq hn hε T hT
  exact (isStrongRelativeDesign_circuitLaw_iff (by omega) _ k ε).2
    (strongRelLe_of_chanList_contraction (by omega) (by positivity) (chainBrickwork n s T)
      (fun p p' _ X => hsN_chainBrickwork_sub_haarCE_le p p' _ hq hn s T X) (brickFactor_pow_mul_le hq hε hT))

end StrongKDesign

end
