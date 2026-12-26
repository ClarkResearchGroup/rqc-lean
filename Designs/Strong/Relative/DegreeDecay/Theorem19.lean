import Designs.Strong.Relative.DegreeDecay.BlockBound
import Designs.Strong.Relative.DegreeDecay.Proof
import Designs.Strong.Relative.DegreeDecay.ShortChain
import RqcLean.Analysis.BlockPartition

/-!
# Two brickwork layers on traceless operators, and strong designs in depth `n k / log k`

## Main results

* `hsRe_chainLayerTwirl_le_long`: the bound for chains whose length is at least about `(1 + δ) log₂ j + 24`;
* `brickworkDegreeDecay_of_intervalDecay`: the bound for eigenvectors of the Casimir operator of an interval implies
  `BrickworkDegreeDecay 2 C' c`;
* **`theorem19`**: for qubits, two brickwork layers have norm at most `C (1 + j)^(-c)` on traceless operators on `j`
  copies (Theorem 19 of Li, arXiv 2612.28380);
* **`strongRelBrickworkQubits`**: qubit brickwork of depth `C (n k / log (1 + k) + log (1/ε))` is a strong `k`-design
  with relative error `ε`.

## Proof

Put `δ = (b - a) / (2 a)`, so `a (1 + δ) = (a + b) / 2 < b`, and choose an even `L ≥ 24` for which `2^L / j^(1 + δ)`
lies between `2^24` and `2^26`. For chains of `n < L` sites the bound for the whole chain as one interval suffices.
Longer chains are cut into blocks of at least `6` sites such that the union of two neighbouring blocks has between `L`
and `L + 12` sites; the bounds for these unions are combined by `hsRe_chainLayerTwirl_le_of_blocks`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open Rqc

/-! ## Inequalities between real numbers -/

/-- For `y ≥ 1` there is an even `L ≥ 24` with `2^24 y ≤ 2^L ≤ 2^26 y`. -/
theorem exists_even_length {y : ℝ} (hy : 1 ≤ y) :
    ∃ L : ℕ, Even L ∧ 24 ≤ L ∧ 2 ^ 24 * y ≤ (2 : ℝ) ^ L ∧ (2 : ℝ) ^ L ≤ 2 ^ 26 * y := by
  obtain ⟨r, h1, h2⟩ := exists_nat_pow_near hy (by norm_num : (1 : ℝ) < 4)
  have h4 : ∀ i : ℕ, (2 : ℝ) ^ (2 * i) = 4 ^ i := fun i => by
    rw [pow_mul]
    norm_num
  refine ⟨24 + 2 * (r + 1), ⟨12 + (r + 1), by ring⟩, by omega, ?_, ?_⟩
  · rw [pow_add, h4]
    exact mul_le_mul_of_nonneg_left h2.le (by positivity)
  · rw [pow_add, h4, pow_succ (4 : ℝ) r]
    linarith only [h1]

/-- If `N ≤ K x^(1 + δ)` with `K ≥ 1`, then `N^a ≤ K x^(a (1 + δ))` for `0 ≤ a ≤ 1`. -/
theorem rpow_dim_le {a δ x K N : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 ≤ x) (hK : 1 ≤ K) (hN0 : 0 ≤ N)
    (hN : N ≤ K * x ^ (1 + δ)) : N ^ a ≤ K * x ^ (a * (1 + δ)) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine (Real.rpow_le_rpow hN0 hN ha).trans ?_
  rw [Real.mul_rpow hK0 (Real.rpow_nonneg hx _), ← Real.rpow_mul hx, mul_comm (1 + δ) a]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx _)
  exact (Real.rpow_le_rpow_of_exponent_le hK ha1).trans_eq (Real.rpow_one K)

/-- `M (1 + x)^(-2c) ≤ (M' (1 + x)^(-c))²` for `M ≤ M'` and `M' ≥ 1`. -/
theorem mul_rpow_le_sq {M M' x c : ℝ} (hx : 0 ≤ x) (hM : M ≤ M') (hM' : 1 ≤ M') :
    M * (1 + x) ^ (-(2 * c)) ≤ (M' * (1 + x) ^ (-c)) ^ 2 := by
  have h : (1 + x) ^ (-(2 * c)) = ((1 + x) ^ (-c)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hx])]
    congr 1
    push_cast
    ring
  rw [h, mul_pow]
  refine mul_le_mul_of_nonneg_right (hM.trans ?_) (sq_nonneg _)
  exact le_self_pow₀ hM' two_ne_zero

/-- The constant for short chains, with `N = 2^n ≤ 2^26 x^(1 + δ)` and `a (1 + δ) = b - 2 c`. -/
theorem short_const_le {C a b c δ x N : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (hc : a * (1 + δ) = b - 2 * c) (hN0 : 0 ≤ N) (hN : N ≤ 2 ^ 26 * x ^ (1 + δ)) :
    C * N ^ a * (1 + x) ^ (-b) ≤ 2 ^ 26 * C * (1 + x) ^ (-(2 * c)) := by
  have hx1 : 0 < 1 + x := by linarith only [hx]
  have h1 : N ^ a ≤ 2 ^ 26 * (1 + x) ^ (a * (1 + δ)) :=
    (rpow_dim_le ha ha1 hx (by norm_num) hN0 hN).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx (by linarith only) (by positivity)) (by norm_num))
  have h2 : (1 + x) ^ (-(2 * c)) = (1 + x) ^ (a * (1 + δ)) * (1 + x) ^ (-b) := by
    rw [← Real.rpow_add hx1, hc]
    congr 1
    ring
  calc C * N ^ a * (1 + x) ^ (-b) ≤ C * (2 ^ 26 * (1 + x) ^ (a * (1 + δ))) * (1 + x) ^ (-b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (Real.rpow_nonneg hx1.le _)
    _ = 2 ^ 26 * C * (1 + x) ^ (-(2 * c)) := by
        rw [h2]
        ring

/-- The constant for one interval in a long chain, with `2^24 x^(1 + δ) ≤ N ≤ 2^38 x^(1 + δ)`. -/
theorem interval_const_le {C a b c δ x N : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hx : 1 ≤ x) (hcδ : 2 * c ≤ δ) (hc : a * (1 + δ) = b - 2 * c)
    (hN1 : 2 ^ 24 * x ^ (1 + δ) ≤ N) (hN2 : N ≤ 2 ^ 38 * x ^ (1 + δ)) :
    C * N ^ a * (1 + 3 * x) ^ (1 - b) + 2 * x ^ 2 / N ≤ (2 ^ 40 * C + 1) * (x * x ^ (-(2 * c))) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy : 0 < x ^ (1 + δ) := Real.rpow_pos_of_pos hx0 _
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN1
  have h1 := rpow_dim_le ha ha1 hx0.le (by norm_num) hN0.le hN2
  have h2 : (1 + 3 * x) ^ (1 - b) ≤ 4 * x ^ (1 - b) := by
    refine (Real.rpow_le_rpow (by linarith only [hx]) (by linarith only [hx] : 1 + 3 * x ≤ 4 * x)
      (sub_nonneg.2 hb1)).trans ?_
    rw [Real.mul_rpow (by norm_num) hx0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hb])).trans_eq (Real.rpow_one 4)
  have h3 : x ^ (a * (1 + δ)) * x ^ (1 - b) = x * x ^ (-(2 * c)) := by
    have h : x * x ^ (-(2 * c)) = x ^ (1 + -(2 * c)) := by rw [Real.rpow_add hx0, Real.rpow_one]
    rw [h, ← Real.rpow_add hx0, hc]
    congr 1
    ring
  have h4 : 2 * x ^ 2 / N ≤ x * x ^ (-(2 * c)) := by
    rw [div_le_iff₀ hN0]
    have h5 : x ≤ x ^ (-(2 * c)) * x ^ (1 + δ) := by
      rw [← Real.rpow_add hx0]
      exact (Real.rpow_one x).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hcδ]))
    have h6 : 0 ≤ x * x ^ (-(2 * c)) := by positivity
    calc 2 * x ^ 2 = 2 * (x * x) := by ring
      _ ≤ 2 ^ 24 * (x * (x ^ (-(2 * c)) * x ^ (1 + δ))) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left h5 hx0.le) (by positivity) (by norm_num)
      _ = x * x ^ (-(2 * c)) * (2 ^ 24 * x ^ (1 + δ)) := by ring
      _ ≤ x * x ^ (-(2 * c)) * N := mul_le_mul_of_nonneg_left hN1 h6
  calc C * N ^ a * (1 + 3 * x) ^ (1 - b) + 2 * x ^ 2 / N
      ≤ C * (2 ^ 38 * x ^ (a * (1 + δ))) * (4 * x ^ (1 - b)) + x * x ^ (-(2 * c)) := by gcongr
    _ = 2 ^ 40 * C * (x ^ (a * (1 + δ)) * x ^ (1 - b)) + x * x ^ (-(2 * c)) := by ring
    _ = (2 ^ 40 * C + 1) * (x * x ^ (-(2 * c))) := by
        rw [h3]
        ring

/-- The constant for a long chain that results from the constant of `interval_const_le`. -/
theorem long_const_le {C c x : ℝ} (hC : 1 ≤ C) (hc : 0 ≤ c) (hc1 : 2 * c ≤ 1) (hx : 1 ≤ x) :
    4 * ((2 ^ 40 * C + 1) * (x * x ^ (-(2 * c)))) / (x * (1 - (2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2 + 1)) ^ 2)) ≤
      2 ^ 45 * C * (1 + x) ^ (-(2 * c)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 : x ^ (-(2 * c)) ≤ 2 * (1 + x) ^ (-(2 * c)) := by
    have h2 : ((1 + x) / 2) ^ (-(2 * c)) = 2 ^ (2 * c) * (1 + x) ^ (-(2 * c)) := by
      rw [Real.div_rpow (by linarith only [hx]) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    refine (Real.rpow_le_rpow_of_nonpos (by linarith only [hx]) (by linarith only [hx] : (1 + x) / 2 ≤ x)
      (by linarith only [hc])).trans ?_
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith only [hx]) _)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1).trans_eq (Real.rpow_one 2)
  have h3 : 0 ≤ x ^ (-(2 * c)) := Real.rpow_nonneg hx0.le _
  have h4 : 4 * ((2 ^ 40 * C + 1) * (x * x ^ (-(2 * c)))) /
      (x * (1 - (2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2 + 1)) ^ 2)) =
        100 / 9 * (2 ^ 40 * C + 1) * x ^ (-(2 * c)) := by
    push_cast
    field_simp
    norm_num
  rw [h4]
  calc 100 / 9 * (2 ^ 40 * C + 1) * x ^ (-(2 * c)) ≤ 2 ^ 44 * C * x ^ (-(2 * c)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC]) h3
    _ ≤ 2 ^ 44 * C * (2 * (1 + x) ^ (-(2 * c))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ 45 * C * (1 + x) ^ (-(2 * c)) := by ring

/-! ## Long chains -/

/-- **Long chains.** If `2^24 j^(1 + δ) ≤ 2^L ≤ 2^26 j^(1 + δ)` for an even `L ≥ 24`, then on a chain of `n ≥ L` qubits
two brickwork layers multiply the squared norm of a traceless operator on `j` copies by at most
`2^45 C (1 + j)^(-2c)`. -/
theorem hsRe_chainLayerTwirl_le_long {C a b c δ : ℝ} (hC : 1 ≤ C) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : 2 * c ≤ 1) (hcδ : 2 * c ≤ δ) (hc : a * (1 + δ) = b - 2 * c)
    (hdec : IntervalDecay C a b) {n j L : ℕ} (hj : 1 ≤ j) (hL : Even L) (hL24 : 24 ≤ L)
    (hL1 : 2 ^ 24 * (j : ℝ) ^ (1 + δ) ≤ 2 ^ L) (hL2 : (2 : ℝ) ^ L ≤ 2 ^ 26 * (j : ℝ) ^ (1 + δ)) (hLn : L ≤ n)
    {X : PathGap.Op n 2 j} (hX : IsTracelessR X) :
    hsRe (chainLayerTwirl 2 j n 0 (chainLayerTwirl 2 j n 1 X)) (chainLayerTwirl 2 j n 0 (chainLayerTwirl 2 j n 1 X)) ≤
      2 ^ 45 * C * (1 + (j : ℝ)) ^ (-(2 * c)) * hsRe X X := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨m, start, hm, hst, h0, hend, heven, hlen, hpair⟩ :=
    exists_blockPartition (k₀ := 6) ⟨3, rfl⟩ (by norm_num) hL (by omega) hLn
  have hen : ∀ i ≤ m, start i ≤ n := fun i hi => (hst.monotone hi).trans_eq hend
  have hNj : 32 * j ≤ 2 ^ L := by
    have h1 : (j : ℝ) ≤ (j : ℝ) ^ (1 + δ) := (Real.rpow_one (j : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hj1 (by linarith only [hc0, hcδ]))
    have h2 : 32 * (j : ℝ) ≤ 2 ^ L := by linarith only [h1, hL1, hj1]
    exact_mod_cast h2
  have hB : ∀ i < m, 32 ≤ 2 ^ (start (i + 1) - start i) := fun i hi => by
    have h1 := hlen i hi
    calc 32 ≤ 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (start (i + 1) - start i) := Nat.pow_le_pow_right two_pos (by omega)
  have hI : ∀ i, i + 1 < m → 32 * j ≤ 2 ^ (start (i + 2) - start i) := fun i hi => by
    have h1 := (hpair i hi).1
    exact hNj.trans (Nat.pow_le_pow_right two_pos (by omega))
  have ha₀ : 0 ≤ (2 ^ 40 * C + 1) * ((j : ℝ) * (j : ℝ) ^ (-(2 * c))) := by positivity
  refine (hsRe_chainLayerTwirl_le_of_blocks le_rfl hj hst hend heven
    (D := fun i => blockForm 2 j n (start i.1) (start (i.1 + 2))) (fun i => trace_blockForm 2 j n _ _)
    (fun i => hsRe_blockForm_nonneg 2 j n _ _)
    (fun i e he Y => blockForm_edgeTwirlL_comm (hen _ (by omega)) he Y) ha₀ (fun i Y => ?_)
    (fun Y hY => half_mul_hsRe_le_sum_blockForm hst h0 hend hm hB hI hY) hX).trans
    (mul_le_mul_of_nonneg_right (long_const_le hC hc0 hc1 hj1) (hsRe_self_nonneg X))
  obtain ⟨h1, h2⟩ := hpair i.1 (by omega)
  have h3 := hen (i.1 + 2) (by omega)
  have h4 := hI i.1 (by omega)
  obtain ⟨w, hw⟩ : ∃ w, start (i.1 + 2) = start i.1 + w := ⟨start (i.1 + 2) - start i.1, by omega⟩
  rw [hw] at h1 h2 h3 h4
  rw [Nat.add_sub_cancel_left] at h4
  rw [hw]
  refine (hsRe_blockForm_sandwich_le hC0 hb0 hb1 hdec (heven i.1 (by omega)) (by omega) h3 hj h4 Y).trans
    (mul_le_mul_of_nonneg_right ?_ ?_)
  · refine interval_const_le hC0 ha ha1 hb0 hb1 hj1 hcδ hc
      (hL1.trans (pow_le_pow_right₀ one_le_two (by omega))) ?_
    calc (2 : ℝ) ^ w ≤ 2 ^ (L + 12) := pow_le_pow_right₀ one_le_two (by omega)
      _ = 2 ^ 12 * 2 ^ L := by ring
      _ ≤ 2 ^ 12 * (2 ^ 26 * (j : ℝ) ^ (1 + δ)) := mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = 2 ^ 38 * (j : ℝ) ^ (1 + δ) := by ring
  · rw [hsRe_sub_proj (PathGap.isHSProjection_regionTwirl 2 j _)]
    exact hsRe_self_nonneg _

/-- **From intervals to the whole chain.** The bound `IntervalDecay C a b` with `0 < a < b ≤ 1` implies that two
brickwork layers on qubits have norm at most `C' (1 + j)^(-c)` on traceless operators on `j` copies. The proof gives
`C' = 2^45 C` and `c = (b - a) / 4`. -/
theorem brickworkDegreeDecay_of_intervalDecay {C a b : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hdec : IntervalDecay C a b) : ∃ C' c : ℝ, 1 ≤ C' ∧ 0 < c ∧ BrickworkDegreeDecay 2 C' c := by
  have hC' : 1 ≤ 2 ^ 45 * C := by linarith only [hC]
  refine ⟨2 ^ 45 * C, (b - a) / 4, hC', by linarith only [hab], fun n j hn hj X hX => ?_⟩
  change hsRe _ _ ≤ _ * hsRe X X
  obtain ⟨c, hcdef⟩ : ∃ c, c = (b - a) / 4 := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = (b - a) / (2 * a) := ⟨_, rfl⟩
  rw [← hcdef]
  have hc : a * (1 + δ) = b - 2 * c := by
    rw [hδdef, hcdef]
    field_simp
    ring
  have hcδ : 2 * c ≤ δ := by
    rw [hδdef, hcdef, le_div_iff₀ (by linarith only [ha])]
    nlinarith only [mul_nonneg (sub_nonneg.2 hab.le) (sub_nonneg.2 (hab.le.trans hb))]
  have hc0 : 0 ≤ c := by linarith only [hcdef, hab]
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hδ : 0 ≤ δ := by linarith only [hc0, hcδ]
  obtain ⟨L, hL, hL24, hL1, hL2⟩ := exists_even_length (Real.one_le_rpow hj1 (by linarith only [hδ] : 0 ≤ 1 + δ))
  have hX0 := hsRe_self_nonneg X
  rcases Nat.lt_or_ge n L with hnL | hLn
  · refine (hsRe_chainLayerTwirl_le_short (zero_le_one.trans hC) (ha.trans hab).le hdec hn hj hX).trans
      (mul_le_mul_of_nonneg_right ?_ hX0)
    refine (short_const_le (zero_le_one.trans hC) ha.le (hab.le.trans hb) (Nat.cast_nonneg j) hδ hc (by positivity)
      ((pow_le_pow_right₀ one_le_two hnL.le).trans hL2)).trans ?_
    exact mul_rpow_le_sq (Nat.cast_nonneg j) (by linarith only [hC]) hC'
  · refine (hsRe_chainLayerTwirl_le_long hC ha.le (hab.le.trans hb) (ha.trans hab).le hb hc0
      (by linarith only [hcdef, ha, hb]) hcδ hc hdec hj hL hL24 hL1 hL2 hLn hX).trans
      (mul_le_mul_of_nonneg_right ?_ hX0)
    exact mul_rpow_le_sq (Nat.cast_nonneg j) le_rfl hC'

/-! ## The two theorems -/

/-- **Theorem 19 of Li (arXiv 2612.28380).** -/
theorem theorem19 : Theorem19 := by
  obtain ⟨C, a, b, hC, ha, hab, hb, hdec⟩ := exists_intervalDecay
  exact brickworkDegreeDecay_of_intervalDecay hC ha hab hb hdec

/-- **Strong relative-error `k`-designs from qubit brickwork in depth of order `n k / log (1 + k) + log (1/ε)`.** -/
theorem strongRelBrickworkQubits : StrongRelBrickworkQubits := theorem19_imp theorem19

end StrongKDesign

end
