import Designs.Weak.Relative.HigherMoments.Brickwork.Statement
import Designs.Weak.Relative.HigherMoments.Brickwork.Periods
import Designs.Weak.Relative.HigherMoments.Brickwork.Layers
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Strong.Relative.DegreeDecay.Theorem19
import Results.Weak.Relative.HigherMomentsBrickwork

/-!
# Weak relative-error `k`-designs from one-dimensional brickwork in depth `k + log (n/ε)`: proofs

## Main results

* **`hsN_brickwork_le`**: `C' (k + log n + log (1/ε))` layers of brickwork bring the squared norm of every `Y ⪰ 0` on at
  most `k` copies within the factor `1 + ε` of its Haar value;
* **`relBrickworkOfDegreeDecay`**: weak relative-error `k`-designs for every `q ≥ 2` with `BrickworkDegreeDecay q C c`;
* **`relBrickworkLinear`**: weak relative-error `k`-designs from brickwork, for every `q ≥ 2`, without a hypothesis.

## Proof idea

`exists_periods` gives the bound `exp (2 u |Ac| + 2 v |Af|)` after a number of periods of order `k`, and
`pairNorm_halving` halves the exponent every 48 periods. For the full sets of groups the exponent is at most `12 k n` at
the start, so a number of periods of order `log (k n / ε)` makes it at most `ε / 2`. The first part of the circuit and
the reversed second part are brickwork circuits, so `relDesignLe_of_hsN` applies.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign ChainCuts
open ApproxDesign (IsRelativeDesign circuitLaw)

/-! ## Operators with Haar average zero -/

/-- A positive semidefinite operator whose Haar average has norm `0` is `0`. -/
theorem eq_zero_of_hsN_haarCE {n q t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef)
    (h : hsN (haarCE t 0 α Y) = 0) : Y = 0 := by
  set Z := haarCE t 0 α Y with hZ
  have h1 := Matrix.posSemidef_conjTranspose_mul_self Z
  have him : (Zᴴ * Z).trace.im = 0 := ((Complex.le_def.mp h1.trace_nonneg).2).symm
  have h2 : Zᴴ * Z = 0 := h1.trace_eq_zero_iff.1 (Complex.ext h him)
  have h3 : Z = 0 := Matrix.conjTranspose_mul_self_eq_zero.1 h2
  refine hY.trace_eq_zero_iff.1 ?_
  rw [← (isCondExp_haarCE t 0 α).trace, ← hZ, h3, Matrix.trace_zero]

theorem hsN_zero {m : Type*} [Fintype m] : hsN (0 : Matrix m m ℂ) = 0 := by
  simp [hsN]

/-! ## The full sets of groups -/

/-- All groups that start at a cut `< n`. -/
def allGroups (n : ℕ) : Finset ℕ := (Finset.range n).filter fun g => 194 * g < n

theorem mem_allGroups {n g : ℕ} : g ∈ allGroups n ↔ 194 * g < n := by
  rw [allGroups, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem card_allGroups_le (n : ℕ) : (allGroups n).card ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem cut_mem_zone_allGroups {n p : ℕ} : ∀ c ∈ cellCuts p, c < n → c ∈ zone 194 0 (allGroups n) ∩ cellCuts p :=
  fun c hc hcn => ⟨⟨c / 194, mem_allGroups.2 (by omega), by omega, by omega⟩, hc⟩

/-- The number of halvings. -/
theorem exists_halvings {n k : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ w : ℕ, (w : ℝ) ≤ 50 * (k + Real.log n + Real.log (1 / ε)) ∧ (1 / 2 : ℝ) ^ w * (12 * k * n) ≤ ε / 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by linarith only [hn'])
  have hle : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  set x := 24 * (k : ℝ) * n * (1 / ε)
  have hx : 0 < x := by positivity
  have hlx : Real.log x ≤ 23 * k + Real.log n + Real.log (1 / ε) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by linarith only [hk'])
    linarith only [h1, h2, hk']
  have hlx0 : 0 ≤ Real.log x := by
    refine Real.log_nonneg ?_
    have h1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).2 hε1
    have h2 : (1 : ℝ) ≤ k * n := one_le_mul_of_one_le_of_one_le hk' (by linarith only [hn'])
    have h3 := one_le_mul_of_one_le_of_one_le h2 h1
    change (1 : ℝ) ≤ 24 * k * n * (1 / ε)
    linarith only [h3]
  refine ⟨⌈2 * Real.log x⌉₊, ?_, ?_⟩
  · have h1 := (Nat.ceil_lt_add_one (mul_nonneg zero_le_two hlx0)).le
    linarith only [h1, hlx, hln, hle, hk']
  · have h1 := one_sub_pow_le_one_div (δ := 1 / 2) (N := ⌈2 * Real.log x⌉₊) (by norm_num) hx (by
      linarith only [Nat.le_ceil (2 * Real.log x)])
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
    change 1 / (24 * (k : ℝ) * n * (1 / ε)) * (12 * k * n) = ε / 2
    have hk0 : (k : ℝ) ≠ 0 := by linarith only [hk']
    have hn0 : (n : ℝ) ≠ 0 := by linarith only [hn']
    field_simp
    norm_num

/-! ## The norm bound -/

/-- `exp y ≤ 1 + ε` for `y ≤ ε / 2`, `ε ≤ 1`. -/
theorem exp_le_one_add {ε y : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hy : y ≤ ε / 2) : Real.exp y ≤ 1 + ε := by
  have h0 : 0 < 1 + ε := by linarith only [hε]
  rw [← Real.le_log_iff_exp_le h0]
  refine hy.trans (le_trans ?_ (Real.one_sub_inv_le_log_of_pos h0))
  have h1 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
    field_simp
    ring
  rw [h1]
  exact div_le_div_of_nonneg_left hε.le h0 (by linarith only [hε1])

/-- **The norm bound for brickwork**, in terms of the number of layers. -/
theorem hsN_brickwork_le {q : ℕ} {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 < c) (h : BrickworkDegreeDecay q C c) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {n k r T d : ℕ} {ε : ℝ}, 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 → d ≤ k →
      C' * (k + Real.log n + Real.log (1 / ε)) ≤ T → ∀ (α : Type) [Fintype α] [DecidableEq α]
        (Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ), Y.PosSemidef →
          hsN (chanList d 0 α (chainBrickwork n r T) Y) ≤ (1 + ε) * hsN (haarCE d 0 α Y) := by
  obtain ⟨K, hK⟩ := exists_periods hq hC hc h
  refine ⟨96 * K + 4802, by positivity, fun {n k r T d ε} hn hk hε hε1 hd hT α _ _ Y hY => ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨s, T₀, u, v, hu, hv, hvu, huk, hT₀, hdu, hdv, hper⟩ := hK hk
  obtain ⟨w, hw, hwε⟩ := exists_halvings (ε := ε) hn hk hε hε1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hle : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  -- the number of layers
  set j := 48 * w + 48 * T₀ with hj
  obtain ⟨b, hb⟩ : ∃ b, T = 2 * j + 2 + b := by
    refine ⟨T - (2 * j + 2), ?_⟩
    have h1 : ((2 * j + 2 : ℕ) : ℝ) ≤ T := by
      refine le_trans ?_ hT
      have h2 : (T₀ : ℝ) ≤ K * k := by exact_mod_cast hT₀
      have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (add_nonneg hln hle)
      rw [hj]
      push_cast
      linarith only [h2, h3, hw, hk', hln, hle]
    have h2 : 2 * j + 2 ≤ T := by exact_mod_cast h1
    omega
  rw [hb, chainBrickwork_add, chanList_append]
  refine (hsN_chanList_le_hsN α _ _).trans ?_
  set N := hsN (haarCE d 0 α Y) with hN
  rcases (hsN_nonneg (haarCE d 0 α Y)).eq_or_lt with h0 | h0
  · rw [eq_zero_of_hsN_haarCE hY h0.symm, map_zero, hsN_zero]
    exact mul_nonneg (by linarith only [hε]) (hsN_nonneg _)
  -- the normalised operator after the first layer
  set a : ℝ := (Real.sqrt N)⁻¹
  have ha : a ^ 2 * N = 1 := by rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  set Y₁ := (a : ℂ) • chanList d 0 α (chainLayer n (r % 2)) Y
  have ha0 : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast inv_nonneg.2 (Real.sqrt_nonneg N)
  have hY₁ : Y₁.PosSemidef := (posSemidef_chanList d 0 α _ hY).smul ha0
  have hY₁1 : hsN (haarCE d 0 α Y₁) = 1 := by rw [map_smul, hsN_csmul, haarCE_chanList, ← hN, ha]
  have hpp : (r + 1) % 2 + r % 2 = 1 := by omega
  have hall : ∀ g ∈ allGroups n, 194 * g < n := fun g hg => mem_allGroups.1 hg
  have h1 := pairNorm_halving (W := (twoLayers n q d α ((r + 1) % 2) (r % 2))^[48 * T₀] Y₁) hq hC hc.le h hpp hn1
    (mul_nonneg zero_le_two hu) (mul_nonneg zero_le_two hv) (by linarith only [hvu]) hdu hdv
    (hper hpp hn1 hd α Y₁ hY₁ hY₁1) w (allGroups n) (allGroups n) (Finset.Subset.refl _) hall
  rw [← Function.iterate_add_apply, ← hj] at h1
  have h2 : hsN (layerCE n q d α ((r + 1) % 2) ((twoLayers n q d α ((r + 1) % 2) (r % 2))^[j] Y₁)) ≤ 1 + ε := by
    refine (hsN_cutProj_le_of_subset hq1 cut_mem_zone_allGroups _).trans
      ((hsN_cutProj_le_pairNorm (s := s) hq1 (Finset.Subset.refl _) _).trans (h1.trans (exp_le_one_add hε hε1 ?_)))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hwε
    have h3 : ((allGroups n).card : ℝ) ≤ n := by exact_mod_cast card_allGroups_le n
    have h4 : 2 * u + 2 * v ≤ 12 * k := by linarith only [huk, hvu, hv]
    have h5 := mul_le_mul h4 h3 (Nat.cast_nonneg _) (by positivity)
    linarith only [h5]
  rw [iterate_twoLayers_smul, map_smul, hsN_csmul, ← hsN_chainBrickwork_eq hq1 hn] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 h0.le
  refine le_trans (le_of_eq ?_) h3
  linear_combination (-hsN (chanList d 0 α (chainBrickwork n r (2 * j + 2)) Y)) * ha

/-! ## The designs -/

/-- **Weak relative-error `k`-designs from one-dimensional brickwork in depth `k + log (n/ε)`**: the proof of
`RelBrickworkOfDegreeDecay`. -/
theorem relBrickworkOfDegreeDecay : RelBrickworkOfDegreeDecay := by
  intro q C c hq hC hc h
  obtain ⟨C', hC', hbound⟩ := hsN_brickwork_le hq hC hc h
  refine ⟨2 * C' + 1, by positivity, fun n k r T ε hn hk hε hε1 hT => ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hle : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : ℕ, T = a + b ∧ T ≤ 2 * a + 1 ∧ T ≤ 2 * b + 1 :=
    ⟨T / 2, T - T / 2, by omega, by omega, by omega⟩
  have hhalf : ∀ {x : ℕ}, T ≤ 2 * x + 1 → C' * (k + Real.log n + Real.log (1 / ε)) ≤ x := fun {x} hx => by
    have h1 : (T : ℝ) ≤ 2 * x + 1 := by exact_mod_cast hx
    linarith only [h1, hT, hk', hln, hle]
  refine (isRelativeDesign_circuitLaw_iff (by omega) _ k ε).2
    ((forall_relDesignLe_iff_weakRelLe _ k ε).1 fun d hd => ?_)
  refine relDesignLe_of_hsN (l₁ := chainBrickwork n r a) (l₂ := chainBrickwork n (r + a) b) (by
    rw [List.ofFn_get, hab, chainBrickwork_add]) hε.le fun l hl Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact hbound hn hk hε hε1 hd (hhalf ha) _ Y hY
  · rw [chanList_chainBrickwork_reverse]
    exact hbound hn hk hε hε1 hd (hhalf hb) _ Y hY

/-- **Weak relative-error `k`-designs from brickwork in depth of order `k + log n + log (1/ε)`**: the proof of
`RelBrickworkLinear`. -/
theorem relBrickworkLinear : RelBrickworkLinear := by
  intro q hq
  obtain ⟨C, c, hC, hc, h⟩ := theorem19 q hq
  exact relBrickworkOfDegreeDecay q C c hq hC hc h

end StrongKDesign

end
