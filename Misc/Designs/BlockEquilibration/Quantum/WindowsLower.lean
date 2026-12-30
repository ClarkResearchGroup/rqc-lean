import Designs.LowerBounds.MirroredBrickwork.Law
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Strong.Relative.BrickworkDesign
import Misc.Designs.BlockEquilibration.BrickworkLower.Layer
import Misc.Designs.BlockEquilibration.Quantum.BrickworkLower
import Misc.Designs.BlockEquilibration.WindowsLowerStatement

/-!
# The number of connected blocks that mirrored brickwork needs, with the error: proof

Proof of `Misc/Designs/BlockEquilibration/WindowsLowerStatement.lean`. Mirrored brickwork with `R ≥ 1` connected
blocks has the law of `R + 1` layers of brickwork (`circuitLaw_mirroredBrickwork`). The lower bound
`BrickworkDepthLower` for the depth of brickwork is about brickwork whose last layer has the edges `(i, i + 1)` with
even `i`. If the last layer is the other one, we append one more layer; the circuit is still a design with the same
error. So the depth is at most `R + 2`.

## Main results

* `momentBetween_brickwork`: weak 2-designs from `chainBrickwork` in terms of `BlockEquilibration.brickwork`.
* `mirroredBrickworkRelativeLowerAll : MirroredBrickworkRelativeLowerAll`.
* `mirroredBrickworkRelativeLowerSharp : MirroredBrickworkRelativeLowerSharp`.
-/

open private brickwork_covers from Misc.Designs.BlockEquilibration.Quantum.BrickworkLower

noncomputable section

namespace StrongDesign

open ApproxDesign (IsRelativeDesign circuitLaw)
open BlockEquilibration StrongKDesign

variable {n : ℕ}

/-! ## Brickwork as a list of gates -/

/-- The gate `(i, i + 1)` of the layer of parity `par`, if `i` has this parity and `i + 1` is a site. -/
private def nextGate (n par : ℕ) (i : Fin n) : Option (Gate n) :=
  if h : i.val % 2 = par % 2 ∧ i.val + 1 < n then
    some ⟨i, ⟨i.val + 1, h.2⟩, fun hc => by simpa using congrArg Fin.val hc⟩
  else none

/-- The two definitions of a brickwork layer give the same list of gates. -/
theorem map_toGate_chainLayer (n par : ℕ) :
    (chainLayer n (par % 2)).map toGate = BlockEquilibration.brickLayer n par := by
  rcases n with _ | m
  · rfl
  have key : ∀ I : List (Fin m), ((I.filter fun i => i.1 % 2 = par % 2).map (pathEdge (m + 1))).map toGate =
      I.filterMap (nextGate (m + 1) par ∘ Fin.castSucc) := by
    intro I
    induction I with
    | nil => rfl
    | cons i I ih =>
      have hi : i.1 + 1 < m + 1 := by omega
      by_cases h : i.1 % 2 = par % 2
      · have h1 : (nextGate (m + 1) par ∘ Fin.castSucc) i = some (toGate (pathEdge (m + 1) i)) :=
          dite_eq_left (⟨h, hi⟩ : i.castSucc.val % 2 = par % 2 ∧ i.castSucc.val + 1 < m + 1)
        rw [List.filterMap_cons_some h1, ← ih, List.filter_cons_of_pos (by simpa using h), List.map_cons,
          List.map_cons]
      · have h1 : (nextGate (m + 1) par ∘ Fin.castSucc) i = none := dite_eq_right fun h' => h h'.1
        rw [List.filterMap_cons_none h1, ← ih, List.filter_cons_of_neg (by simpa using h)]
  have hlast : nextGate (m + 1) par (Fin.last m) = none := dite_eq_right fun h => lt_irrefl _ h.2
  refine (key (List.finRange m)).trans ?_
  change _ = (List.finRange (m + 1)).filterMap (nextGate (m + 1) par)
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map, List.filterMap_cons_none hlast,
    List.filterMap_nil, List.append_nil]

/-- If the last layer of `chainBrickwork n s T` has the edges `(i, i + 1)` with even `i`, then it acts on two copies as
`BlockEquilibration.brickwork n T`. -/
private theorem schedKernel_chainBrickwork {q : ℝ} (hq : 1 < q) : ∀ T s : ℕ, (s + T) % 2 = 1 →
    schedKernel q (toGateList (chainBrickwork n s T).get) = schedKernel q (BlockEquilibration.brickwork n T)
  | 0, _, _ => by
    rw [toGateList_get]
    rfl
  | T + 1, s, h => by
    rw [toGateList_get, chainBrickwork_succ', List.map_append, List.reverse_append, (by omega : s % 2 = T % 2),
      map_toGate_chainLayer, wc_schedKernel_append, schedKernel_brickLayer_reverse hq, ← toGateList_get,
      schedKernel_chainBrickwork hq T (s + 1) (by omega), brickwork_succ, wc_schedKernel_append]

private theorem chainBrickwork_covers (hev : Even n) {s T : ℕ} (hs : (s + (T + 1)) % 2 = 1) (k : Fin n) :
    ∃ e ∈ toGateList (chainBrickwork n s (T + 1)).get, k = e.fst ∨ k = e.snd := by
  obtain ⟨g, hg, h⟩ := brickwork_covers hev le_rfl k
  have hg' : g ∈ BlockEquilibration.brickLayer n 0 := by simpa [BlockEquilibration.brickwork] using hg
  rw [← map_toGate_chainLayer] at hg'
  refine ⟨g, ?_, h⟩
  rw [toGateList_get, List.mem_reverse, chainBrickwork_succ, List.map_append, (by omega : (s + T) % 2 = 0 % 2)]
  exact List.mem_append_right _ hg'

/-- **The two definitions of brickwork.** If `T ≥ 1` layers of `chainBrickwork` are a weak 2-design with relative error
`ε` and the last layer has the edges `(i, i + 1)` with even `i`, then the second moment of
`BlockEquilibration.brickwork n T` is between `1 - ε` and `1 + ε` times the Haar second moment. -/
theorem momentBetween_brickwork {q s T : ℕ} {ε : ℝ} (hev : Even n) (hq : 2 ≤ q) (hs : (s + T) % 2 = 1) (hT : 1 ≤ T)
    (h : IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) 2 ε) :
    MomentBetween (q := q) (BlockEquilibration.brickwork n T) (1 - ε) (1 + ε) := by
  obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have h1 := (momentBetween_iff_weakRelLe (q := q) (by omega) (chainBrickwork n s (T + 1)).get ε).2
    ((isRelativeDesign_circuitLaw_iff (q := q) (by omega) (chainBrickwork n s (T + 1)).get 2 ε).1 h)
  intro X _ _ ρ hρ
  have h2 := h1 X ρ hρ
  rw [circuitMoment_eq hq (chainBrickwork_covers hev hs), schedKernel_chainBrickwork (by exact_mod_cast hq) _ _ hs]
    at h2
  rwa [circuitMoment_eq hq (brickwork_covers hev hT)]

/-- One more layer keeps the relative error. -/
private theorem isRelativeDesign_layer {q s T : ℕ} {ε : ℝ} (hq : 2 ≤ q)
    (h : IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) 2 ε) :
    IsRelativeDesign (circuitLaw q (chainBrickwork n s (T + 1)).get) 2 ε := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  rw [chainBrickwork_succ, circuitLaw_get_append]
  exact h.mconv_left _

/-- If mirrored brickwork with `R` connected blocks is a weak 2-design, then so is brickwork of some depth at most
`R + 2`. -/
private theorem exists_brickwork {q s R : ℕ} {ε : ℝ} (hev : Even n) (hq : 2 ≤ q)
    (h : IsRelativeDesign (circuitLaw q (mirroredBrickwork n s R).get) 2 ε) :
    ∃ T, 1 ≤ T ∧ T ≤ R + 2 ∧ MomentBetween (q := q) (BlockEquilibration.brickwork n T) (1 - ε) (1 + ε) := by
  have h1 : IsRelativeDesign (circuitLaw q (chainBrickwork n s (R + 1)).get) 2 ε := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · exact isRelativeDesign_layer (T := 0) hq h
    · rwa [circuitLaw_mirroredBrickwork (by omega) s hR] at h
  rcases Nat.mod_two_eq_zero_or_one (s + (R + 1)) with hs | hs
  · exact ⟨R + 2, by omega, le_rfl,
      momentBetween_brickwork hev hq (by omega) (by omega) (isRelativeDesign_layer hq h1)⟩
  · exact ⟨R + 1, by omega, by omega, momentBetween_brickwork hev hq hs (by omega) h1⟩

/-! ## The number of connected blocks -/

/-- For `n ≥ 4` the angle `π/n` is between `0` and `0.7875`, and `cos(π/n) ≥ 1 - 4.97/n² ≥ 0.68`. -/
private theorem angle_bounds (hn : 4 ≤ n) :
    0 < Real.pi / n ∧ Real.pi / n * n ≤ 3.15 ∧ 1 - 4.97 / (n : ℝ) ^ 2 ≤ Real.cos (Real.pi / n) ∧
      0.68 ≤ Real.cos (Real.pi / n) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have h1 : Real.pi / n * n = Real.pi := div_mul_cancel₀ _ hn0.ne'
  have hsq : Real.pi ^ 2 ≤ 9.94 := by nlinarith only [hpi, hpi2]
  have h2 : 1 - 4.97 / (n : ℝ) ^ 2 ≤ Real.cos (Real.pi / n) := by
    refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
    have h3 : (Real.pi / n) ^ 2 / 2 ≤ 4.97 / (n : ℝ) ^ 2 := by
      rw [div_pow, div_div, mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right (by linarith only [hsq]) (by positivity)
    linarith only [h3]
  refine ⟨by positivity, by rw [h1]; linarith only [hpi2], h2, le_trans ?_ h2⟩
  have h4 : 4.97 / (n : ℝ) ^ 2 ≤ 4.97 / 4 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hn4 2)
  linarith only [h4]

/-- The amplitude in `BrickworkDepthLower` is at least `n/10`. -/
private theorem amplitude_ge {q : ℕ} {ε : ℝ} (hn : 4 ≤ n) (hq : 2 ≤ q) (hε : 0 < ε) :
    (n : ℝ) / (10 * ε) ≤ 4 * ((q : ℝ) ^ 2 - 1) * (Real.cos (Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 /
      (((q : ℝ) ^ 2 + 1) * n * ε) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨h0, h1, -, h3⟩ := angle_bounds hn
  have hs : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi h0
    (div_lt_self Real.pi_pos (by linarith only [hn4]))
  have hcot : 0.21 * (n : ℝ) ≤ Real.cos (Real.pi / n) / Real.sin (Real.pi / n) := by
    rw [le_div_iff₀ hs]
    have h4 := mul_le_mul_of_nonneg_left (Real.sin_le h0.le) (by positivity : 0 ≤ 0.21 * (n : ℝ))
    linarith only [h1, h3, h4]
  have hcot2 : (0.21 * (n : ℝ)) ^ 2 ≤ (Real.cos (Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcot 2
  have hq4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (q : ℝ) ^ 2 + 1 ≤ 5 / 3 * ((q : ℝ) ^ 2 - 1) := by linarith only [hq4]
  have h6 : 0 ≤ (q : ℝ) ^ 2 - 1 := by linarith only [hq4]
  calc (n : ℝ) * (((q : ℝ) ^ 2 + 1) * n * ε) = ((q : ℝ) ^ 2 + 1) * ((n : ℝ) ^ 2 * ε) := by ring
    _ ≤ 5 / 3 * ((q : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 * ε) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ ≤ 4 * ((q : ℝ) ^ 2 - 1) * (0.21 * (n : ℝ)) ^ 2 * (10 * ε) := by
        have h7 : 0 ≤ ((q : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 * ε) := mul_nonneg h6 (by positivity)
        have h8 : 4 * ((q : ℝ) ^ 2 - 1) * (0.21 * (n : ℝ)) ^ 2 * (10 * ε) =
          1.764 * (((q : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 * ε)) := by ring
        rw [h8]
        linarith only [h7]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcot2 (by linarith only [h6])) (by positivity)

private theorem one_lt_rate {q : ℕ} (hq : 2 ≤ q) : 5 / 4 ≤ ((q : ℝ) ^ 2 + 1) / (2 * q) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hq2]

/-- `log ((q² + 1)/(2q)) ≥ log (5/4) ≥ 0.223`. -/
private theorem log_rate_ge {q : ℕ} (hq : 2 ≤ q) : 0.223 ≤ Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
  refine le_trans ?_ (Real.log_le_log (by norm_num) (one_lt_rate hq))
  have h1 : Real.log ((5 / 4 : ℝ) ^ 3) = 3 * Real.log (5 / 4) := by
    rw [Real.log_pow]
    norm_num
  have h2 : Real.log ((5 / 4 : ℝ) ^ 3) = Real.log 2 + Real.log (125 / 128) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 125 / 128)
  have h4 : (1 : ℝ) - (125 / 128)⁻¹ = -0.024 := by norm_num
  rw [h4] at h3
  linarith only [h1, h2, h3, Real.log_two_gt_d9]

private theorem log_ten_le : Real.log 10 ≤ 2.32 := by
  have h1 : Real.log ((10 : ℝ) ^ 3) ≤ Real.log ((2 : ℝ) ^ 10) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith only [h1, Real.log_two_lt_d9]

/-- **The lower bound for every `ε > 0`.** -/
theorem mirroredBrickworkRelativeLowerAll : MirroredBrickworkRelativeLowerAll := by
  intro n q s R ε hev hn hq hε h
  obtain ⟨T, hT, hTR, hmom⟩ := exists_brickwork hev hq h
  have h1 := brickworkDepthLower n q T ε hev hn hq hT hε hmom
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨-, -, -, hc⟩ := angle_bounds hn
  have hc0 : 0 < Real.cos (Real.pi / n) := lt_of_lt_of_le (by norm_num) hc
  have hrate : 1 / wallRate n 1 q = ((q : ℝ) ^ 2 + 1) / (2 * q * Real.cos (Real.pi / n)) := by
    rw [wallRate, beta, Nat.cast_one, one_mul]
    field_simp
  have hlog : 0 < Real.log (((q : ℝ) ^ 2 + 1) / (2 * q * Real.cos (Real.pi / n))) := by
    refine Real.log_pos (lt_of_lt_of_le (by linarith only [one_lt_rate hq] : 1 < ((q : ℝ) ^ 2 + 1) / (2 * q)) ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))
  have h2 := Real.log_le_log (by positivity) (amplitude_ge hn hq hε)
  rw [hrate] at h1
  have h3 := (div_le_div_of_nonneg_right h2 hlog.le).trans h1
  have h4 : (T : ℝ) ≤ R + 2 := by exact_mod_cast hTR
  linarith only [h3, h4]

/-- **The lower bound with the coefficient `1/log ((q² + 1)/(2q))`.** -/
theorem mirroredBrickworkRelativeLowerSharp : MirroredBrickworkRelativeLowerSharp := by
  intro n q s R ε hev hn hq hε h
  have hε0 : 0 < ε := (Real.exp_pos _).trans_le hε
  have hR := mirroredBrickworkRelativeLowerAll n q s R ε hev hn hq hε0 h
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨-, -, hc1, hc⟩ := angle_bounds hn
  have hc0 : 0 < Real.cos (Real.pi / n) := lt_of_lt_of_le (by norm_num) hc
  have hr0 : 0 < ((q : ℝ) ^ 2 + 1) / (2 * q) := by positivity
  -- the two rates `l` and `l + d`
  have hl := log_rate_ge hq
  obtain ⟨d, hd⟩ : ∃ d, d = -Real.log (Real.cos (Real.pi / n)) := ⟨_, rfl⟩
  have hsum : Real.log (((q : ℝ) ^ 2 + 1) / (2 * q * Real.cos (Real.pi / n))) =
      Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) + d := by
    rw [← div_div, Real.log_div hr0.ne' hc0.ne', hd]
    ring
  rw [hsum] at hR
  generalize Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) = l at hl hR ⊢
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact neg_nonneg.2 (Real.log_nonpos hc0.le (Real.cos_le_one _))
  have hdn : d * (n : ℝ) ^ 2 ≤ 7.31 := by
    have h1 := Real.one_sub_inv_le_log_of_pos hc0
    have h2 : d * Real.cos (Real.pi / n) ≤ 1 - Real.cos (Real.pi / n) := by
      have h3 := mul_le_mul_of_nonneg_right h1 hc0.le
      rw [sub_mul, one_mul, inv_mul_cancel₀ hc0.ne'] at h3
      rw [hd]
      linarith only [h3]
    have h4 : d * 0.68 ≤ 4.97 / (n : ℝ) ^ 2 := by
      linarith only [h2, mul_le_mul_of_nonneg_left hc hd0, hc1]
    rw [le_div_iff₀ (by positivity)] at h4
    linarith only [h4]
  -- the logarithm `Z = log (n/ε)`
  have hZ10 : Real.log (n / (10 * ε)) = Real.log (n / ε) - Real.log 10 := by
    rw [mul_comm, ← div_div, Real.log_div (by positivity) (by norm_num)]
  have hZn : Real.log (n / ε) ≤ 1.5 * n := by
    have h1 := (Real.le_log_iff_exp_le hε0).2 hε
    have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n / 2)
    rw [Real.log_div hn0.ne' two_ne_zero] at h2
    rw [Real.log_div hn0.ne' hε0.ne']
    linarith only [h1, h2, Real.log_two_lt_d9]
  rw [hZ10] at hR
  generalize Real.log (n / ε) = Z at hZn hR ⊢
  have hl0 : 0 < l := by linarith only [hl]
  -- it is enough that `Z / l - 28 ≤ (Z - log 10) / (l + d)`
  refine le_trans ?_ hR
  suffices hmain : Z / l - 28 ≤ (Z - Real.log 10) / (l + d) by linarith only [hmain]
  rw [le_div_iff₀ (by linarith only [hl0, hd0])]
  have h1 : Z / l * l = Z := div_mul_cancel₀ _ hl0.ne'
  have h2 : Z / l * d ≤ 6.73 * n * d := by
    refine mul_le_mul_of_nonneg_right ?_ hd0
    rw [div_le_iff₀ hl0]
    linarith only [hZn, hn0, mul_le_mul_of_nonneg_left hl hn0.le]
  have h3 : d * (6.73 * n - 28) ≤ d * (0.53 * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg ((n : ℝ) - 6.35), hn0]) hd0
  linarith only [h1, h2, h3, hdn, hl, log_ten_le]

end StrongDesign
