import Designs.CutBounds.ManyCuts
import Designs.LowerBounds.RelativeInK.Proof
import Designs.LowerBounds.StrongRelativeOrder.CutProof

/-!
# Relative error from random gates: the size of the set counts, proof

The statement `RelRandomEdgeBoundaryLower` is in `Results/LowerBounds/RelativeError.lean`.

## Proof

By symmetry `|A| ≤ |Aᶜ|`. Put `a = q^|A|` and `b = q^|Aᶜ|`; then `b ≥ k`, because `k² ≤ q^n = ab`. By `relIidCutBound`
the probability `(1 − p)^T` that no gate crosses `A` is at most `(1 + ε) cutAccept k a b`, a product of `k` factors.
Each factor is at most `1`, and the factors with `j ≥ k/2` are at most `4/min(a, k/4)`. If `a ≥ 2^10`, the product is
therefore at most `exp(−c k min(|A|, log (2k)))`. If `a < 2^10`, then `|A| < 10` and the bound `(15/16)^(k−1)` of
`cutAccept_le` suffices. Finally `(1 − p)^T ≥ exp(−2 p T)` for `p ≤ 1/2`.

## Main results

* `cutAccept_le_pow`: `cutAccept k a b ≤ (4/s)^(k−m)` for `m ≤ k ≤ b` and `s ≤ min(a, m)`.
* `cutAccept_le_exp_mul`: `cutAccept k q^r q^r' ≤ exp(−k L / 160)` for `k ≤ q^r'` and `L ≤ min(r, log (2k))`.
* **`relRandomEdgeBoundaryLower : RelRandomEdgeBoundaryLower`**, with the constants `c = 1/640` and `k₀ = 2^12`.
-/

noncomputable section

namespace StrongKDesign.RelativeOrder

open StrongDesign

variable {n q k : ℕ}

/-! ## The factors of `cutAccept` -/

/-- Every factor of `cutAccept` is at most `1`. -/
theorem factor_le_one {a b j : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hj : 0 ≤ j) :
    ((a + j) * (b + j)) / ((1 + j) * (a * b + j)) ≤ 1 := by
  have ha0 : 0 < a := by linarith only [ha]
  have hb0 : 0 < b := by linarith only [hb]
  rw [div_le_one (by positivity)]
  linear_combination mul_nonneg hj (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb))

/-- A factor of `cutAccept` with `s ≤ j ≤ b` and `s ≤ a` is at most `4/s`. -/
theorem factor_le_four_div {a b s j : ℝ} (hs : 0 < s) (hsa : s ≤ a) (hsj : s ≤ j) (hjb : j ≤ b) :
    ((a + j) * (b + j)) / ((1 + j) * (a * b + j)) ≤ 4 / s := by
  have ha : 0 < a := hs.trans_le hsa
  have hj : 0 < j := hs.trans_le hsj
  have hb : 0 < b := hj.trans_le hjb
  rw [div_le_div_iff₀ (by positivity) hs]
  have h1 : (a + j) * s ≤ 2 * (a * j) := by
    linear_combination mul_le_mul_of_nonneg_left hsj ha.le + mul_le_mul_of_nonneg_left hsa hj.le
  calc (a + j) * (b + j) * s = (a + j) * s * (b + j) := by ring
    _ ≤ 2 * (a * j) * (2 * b) :=
        mul_le_mul h1 (by linarith only [hjb]) (by positivity) (by positivity)
    _ ≤ 4 * ((1 + j) * (a * b + j)) := by
        have : 0 ≤ a * b + j + j * j := by positivity
        linear_combination 4 * this

/-- The factors of `cutAccept` with `j ≥ m` are at most `4/s`, the others at most `1`. -/
theorem cutAccept_le_pow {a b m : ℕ} {s : ℝ} (hs : 0 < s) (hsa : s ≤ a) (hsm : s ≤ m) (hmk : m ≤ k) (hkb : k ≤ b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : cutAccept k a b ≤ (4 / s) ^ (k - m) := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [cutAccept, ← Finset.prod_range_mul_prod_Ico _ hmk, ← one_mul ((4 / s) ^ (k - m))]
  refine mul_le_mul (Finset.prod_le_one₀ (fun j _ => by positivity) fun j _ => factor_le_one haR hbR j.cast_nonneg) ?_
    (Finset.prod_nonneg fun j _ => by positivity) zero_le_one
  refine (Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_).trans_eq
    (by rw [Finset.prod_const, Nat.card_Ico])
  rw [Finset.mem_Ico] at hj
  exact factor_le_four_div hs hsa (hsm.trans (by exact_mod_cast hj.1)) (by exact_mod_cast hj.2.le.trans hkb)

/-! ## The acceptance probability and the size of the set -/

/-- The logarithmic form of the bound for a large side, `2^10 ≤ a = q^r`: `log (4/s) ≤ −(2/5) L` with
`s = min(a, k/4)` and any `L ≤ min(r, log (2k))`. -/
theorem log_four_div_le {r : ℕ} {L : ℝ} (hq : 2 ≤ q) (hk : 2 ^ 12 ≤ k) (ha : 2 ^ 10 ≤ q ^ r) (hLr : L ≤ r)
    (hLk : L ≤ Real.log (2 * k)) :
    Real.log (4 / min ((q ^ r : ℕ) : ℝ) ((k : ℝ) / 4)) ≤ -(2 / 5 * L) := by
  set s : ℝ := min ((q ^ r : ℕ) : ℝ) ((k : ℝ) / 4) with hs
  have hkR : (2 : ℝ) ^ 12 ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith only [hkR]
  have hs10 : (2 : ℝ) ^ 10 ≤ s := le_min (by exact_mod_cast ha) (by linarith only [hkR])
  have hs0 : 0 < s := by linarith only [hs10]
  have hl2 := Real.log_two_gt_d9
  have h10 : 10 * Real.log 2 ≤ Real.log s := by
    have h := Real.log_le_log (by positivity) hs10
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have h12 : 12 * Real.log 2 ≤ Real.log k := by
    have h := Real.log_le_log (by positivity) hkR
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hL : L / 2 ≤ Real.log s := by
    rcases min_choice ((q ^ r : ℕ) : ℝ) ((k : ℝ) / 4) with h | h
    · rw [hs, h, Nat.cast_pow, Real.log_pow]
      have h2q : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
      have h3 : (r : ℝ) * (1 / 2) ≤ r * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith only [hl2, h2q]) r.cast_nonneg
      linarith only [h3, hLr]
    · rw [hs, h, Real.log_div hk0.ne' four_ne_zero, h4]
      rw [Real.log_mul two_ne_zero hk0.ne'] at hLk
      linarith only [hLk, h12, hl2]
  rw [Real.log_div four_ne_zero hs0.ne', h4]
  linarith only [h10, hL]

/-- **The acceptance probability of the smaller side**: `cutAccept k q^r q^r' ≤ exp(−k L / 160)` for `1 ≤ r`,
`k ≤ q^r'`, `L ≤ min(r, log (2k))` and `k ≥ 2^12`. -/
theorem cutAccept_le_exp_mul {r r' : ℕ} {L : ℝ} (hq : 2 ≤ q) (hk : 2 ^ 12 ≤ k) (hr : 1 ≤ r) (hkb : k ≤ q ^ r')
    (hL0 : 0 ≤ L) (hLr : L ≤ r) (hLk : L ≤ Real.log (2 * k)) :
    cutAccept k (q ^ r) (q ^ r') ≤ Real.exp (-(k * L / 160)) := by
  have hkR : (2 : ℝ) ^ 12 ≤ k := by exact_mod_cast hk
  have ha : 2 ≤ q ^ r := hq.trans (Nat.le_self_pow (by omega) q)
  have hb : 2 ≤ q ^ r' := le_trans (by omega) hkb
  rcases lt_or_ge (q ^ r) (2 ^ 10) with hlt | hge
  · -- the small side has fewer than ten sites
    have hr10 : r < 10 :=
      (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left hq r).trans_lt hlt)
    have hL9 : L ≤ 9 := hLr.trans (by exact_mod_cast Nat.le_of_lt_succ hr10)
    have hkab : k ≤ q ^ r * q ^ r' := hkb.trans (Nat.le_mul_of_pos_left _ (by omega))
    refine (cutAccept_le ha hb (by omega) hkab).trans ?_
    have h1 : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16)) :=
      le_trans (by norm_num) (Real.one_sub_le_exp_neg (1 / 16))
    refine (pow_le_pow_left₀ (by norm_num) h1 _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (k : ℝ) * L ≤ k * 9 := mul_le_mul_of_nonneg_left hL9 k.cast_nonneg
    linarith only [h2, hkR]
  · set s : ℝ := min ((q ^ r : ℕ) : ℝ) ((k : ℝ) / 4) with hs
    have hs0 : 0 < s := lt_min (by exact_mod_cast (by omega : 0 < q ^ r)) (by linarith only [hkR])
    have hhalf : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 4 * (k / 2))
      linarith only [this]
    have hcount : (k : ℝ) / 2 ≤ ((k - k / 2 : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - k / 2))
      linarith only [this]
    refine (cutAccept_le_pow hs0 (min_le_left _ _) ((min_le_right _ _).trans hhalf) (Nat.div_le_self k 2) hkb
      (by omega) (by omega)).trans ?_
    have hlog := log_four_div_le hq hk hge hLr hLk
    rw [← hs] at hlog
    rw [← Real.exp_log (div_pos four_pos hs0), ← Real.exp_nat_mul, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (k - k / 2))
    have h2 := mul_le_mul_of_nonneg_right hcount hL0
    have h3 : 0 ≤ (k : ℝ) * L := mul_nonneg k.cast_nonneg hL0
    linarith only [h1, h2, h3]

/-! ## The theorem -/

theorem cutCap_compl (k : ℕ) (A : Finset (Fin n)) : cutCap k Aᶜ = cutCap k A := by
  rw [cutCap, cutCap, compl_compl, min_comm (Aᶜ.card : ℝ)]

/-- **The bound for the smaller side of a cut**: `k cutCap k A / 640 ≤ p T` if `|A| ≤ |Aᶜ|` and `p = cutW w A ≤ 1/2`. -/
theorem mul_cutCap_le_of_card_le {T : ℕ} {w : Edge n → ℝ} {A : Finset (Fin n)} {C : ℝ} (hq : 2 ≤ q) (hk : 2 ^ 12 ≤ k)
    (hkn : k ^ 2 ≤ q ^ n) (hw0 : ∀ e, 0 ≤ w e) (hw : ∑ e, w e = 1) (hp : cutW w A ≤ 1 / 2) (hC : C ≤ 2)
    (hD : SecRelUpper (iidLawW n q w T) k 0 C) (hle : A.card ≤ Aᶜ.card) :
    1 / 640 * (k * cutCap k A) ≤ cutW w A * T := by
  have hp0 : 0 ≤ cutW w A := Finset.sum_nonneg fun e _ => hw0 e
  have hkR : (2 : ℝ) ^ 12 ≤ k := by exact_mod_cast hk
  have hLA : cutCap k A ≤ A.card := (min_le_left _ _).trans (min_le_left _ _)
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0, Nat.cast_zero] at hLA
    refine le_trans ?_ (mul_nonneg hp0 T.cast_nonneg)
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg hLA)
  have hLk : cutCap k A ≤ Real.log (2 * k) := min_le_right _ _
  have hL1 : 1 ≤ cutCap k A := by
    refine le_min (le_min (by exact_mod_cast hpos) (by exact_mod_cast hpos.trans_le hle)) ?_
    rw [Real.le_log_iff_exp_le (by linarith only [hkR])]
    linarith only [Real.exp_one_lt_d9, hkR]
  have hcard : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hAn : A.card ≤ n := by simpa using A.card_le_univ
  have hkb : k ≤ q ^ (n - A.card) := by
    rw [← hcard]
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 (hkn.trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 := relIidCutBound n q k T w A C (by omega) hw0 hw hD
  have hacc := cutAccept_le_exp_mul hq hk hpos hkb (zero_le_one.trans hL1) hLA hLk
  have hacc0 : 0 ≤ cutAccept k (q ^ A.card) (q ^ (n - A.card)) := Finset.prod_nonneg fun j _ => by positivity
  have h2 : Real.exp (T * -(2 * cutW w A)) ≤ Real.exp (1 + -(k * cutCap k A / 160)) := by
    rw [Real.exp_nat_mul, Real.exp_add]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le hp0 hp) T).trans (h1.trans ?_)
    refine mul_le_mul (hC.trans ?_) hacc hacc0 (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_le_exp] at h2
  have h3 : (2 : ℝ) ^ 12 * 1 ≤ k * cutCap k A := mul_le_mul hkR hL1 zero_le_one k.cast_nonneg
  linarith only [h2, h3]

/-- **The size of the set counts**: the proof of `RelRandomEdgeBoundaryLower`. -/
theorem relRandomEdgeBoundaryLower : RelRandomEdgeBoundaryLower := by
  refine ⟨1 / 640, by norm_num, 2 ^ 12, fun n q k T w A ε hq hk hkn hw0 hw hp _ hε hD => ?_⟩
  have hU := ((isRelativeDesign_randomEdgeLaw_iff (by omega) hw0 hw T k ε).1 hD k le_rfl).2
  have hC : 1 + ε ≤ 2 := by linarith only [hε]
  rcases le_total A.card Aᶜ.card with hle | hle
  · exact mul_cutCap_le_of_card_le hq hk hkn hw0 hw hp hC hU hle
  · have hc := StrongRelativeOrder.cutW_compl_eq w A
    have h := mul_cutCap_le_of_card_le (A := Aᶜ) hq hk hkn hw0 hw (hc.le.trans hp) hC hU (by rwa [compl_compl])
    rwa [hc, cutCap_compl] at h

end StrongKDesign.RelativeOrder

end
