import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsRatePotential

/-!
# The rate for a rough law of the pairs

`roughMean q ε` is the mean after a gate that acts on a uniformly random pair with probability `1 - ε`, and on the worst
pair with probability `ε`. For small `ε` the sharp rate of the uniform law survives.

## Main results

* `roughMean_iterate_le`: if the uniform law lowers a family `F 0, F 1, …` of potentials by one step per gate, and no
  gate raises any of them, then `i` rough gates bring `F 0` to `F j`, up to the factor `((1 + ε)/2)^i 2^j` of `F 0`.
* `exists_phase`: order `n` rough gates lower the base of `powParts`.
* `roughRate`: the statement `RoughRate`.

## Proof of `roughRate`

The last `2 C₂ N` of the `2 T` gates turn the base 16 into 2, and the first `2 Cₐ N` control the exponential moment of
the number of parts. In between the potential `cutPot` decreases at the rate `κ`, slightly below the sharp one.
-/

open Finset

noncomputable section

namespace StrongDesign.WeakPairs

open BlockEquilibration StrongKDesign

variable {n : ℕ} {q ε : ℝ}

/-! ## The rough mean -/

private theorem nonempty_edge (hn : 2 ≤ n) : Nonempty (Edge n) :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩

/-- The rough mean preserves the weight `h`. -/
theorem roughMean_h (hn : 2 ≤ n) (hq : 2 ≤ q) (ε : ℝ) : roughMean q ε (SLab.h q : SLab n → ℝ) = SLab.h q := by
  funext X
  obtain ⟨e₀⟩ := nonempty_edge hn
  have h1 : (⨆ e : Edge n, gateMean q (SLab.h q) e X) = X.h q := by
    refine le_antisymm (iSup_gateMean_le hn fun e => (gateMean_h hq e X).le) ?_
    exact (gateMean_h hq e₀ X).ge.trans (gateMean_le_iSup q (SLab.h q) e₀ X)
  have h2 : pairMean q (SLab.h q) X = X.h q := congrFun (pairMean_h hn hq) X
  unfold roughMean
  rw [h1, h2]
  ring

theorem roughMean_iterate_h (hn : 2 ≤ n) (hq : 2 ≤ q) (ε : ℝ) (k : ℕ) (X : SLab n) :
    (roughMean q ε)^[k] (SLab.h q) X = X.h q :=
  congrFun (Function.iterate_fixed (roughMean_h hn hq ε) k) X

/-- The rough mean is sublinear. -/
theorem roughMean_add_mul_le (hn : 2 ≤ n) (hε0 : 0 ≤ ε) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (G G' : SLab n → ℝ)
    (X : SLab n) :
    roughMean q ε (fun Y => c * G Y + d * G' Y) X ≤ c * roughMean q ε G X + d * roughMean q ε G' X := by
  have h1 : (⨆ e : Edge n, gateMean q (fun Y => c * G Y + d * G' Y) e X) ≤
      c * (⨆ e : Edge n, gateMean q G e X) + d * (⨆ e : Edge n, gateMean q G' e X) := by
    refine iSup_gateMean_le hn fun e => ?_
    rw [gateMean_add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (gateMean_le_iSup q G e X) hc)
      (mul_le_mul_of_nonneg_left (gateMean_le_iSup q G' e X) hd)
  have h2 : pairMean q (fun Y => c * G Y + d * G' Y) X = c * pairMean q G X + d * pairMean q G' X :=
    congrFun (pairMean_add_mul q c d G G') X
  have h3 := mul_le_mul_of_nonneg_left h1 hε0
  unfold roughMean
  rw [h2]
  linarith only [h3]

theorem roughMean_iterate_add_mul_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {c d : ℝ} (hc : 0 ≤ c)
    (hd : 0 ≤ d) (G G' : SLab n → ℝ) (k : ℕ) (X : SLab n) :
    (roughMean q ε)^[k] (fun Y => c * G Y + d * G' Y) X ≤
      c * (roughMean q ε)^[k] G X + d * (roughMean q ε)^[k] G' X := by
  induction k generalizing X with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (roughMean_mono hn hq hε0 hε1 ih X).trans (roughMean_add_mul_le hn hε0 hc hd _ _ X)

/-- If no gate raises `G`, then the mean over the uniform law does not raise it. -/
theorem pairMean_le_of_gate (hn : 2 ≤ n) {G : SLab n → ℝ} {X : SLab n} (h : ∀ e, gateMean q G e X ≤ G X) :
    pairMean q G X ≤ G X := by
  have h1 : pairMean q G X ≤ ∑ e : Edge n, unifW n e * G X :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (unifW_nonneg' e)
  rwa [← sum_mul, sum_unifW hn, one_mul] at h1

/-- If no gate raises `G`, then the rough mean does not raise it. -/
theorem roughMean_le_of_gate (hn : 2 ≤ n) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {G : SLab n → ℝ} {X : SLab n}
    (h : ∀ e, gateMean q G e X ≤ G X) : roughMean q ε G X ≤ G X := by
  have h1 := mul_le_mul_of_nonneg_left (pairMean_le_of_gate hn h) (sub_nonneg.2 hε1)
  have h2 := mul_le_mul_of_nonneg_left (iSup_gateMean_le hn h) hε0
  unfold roughMean
  linarith only [h1, h2]

theorem roughMean_iterate_le_self (hn : 2 ≤ n) (hq : 2 ≤ q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {G : SLab n → ℝ}
    (h : ∀ e X, gateMean q G e X ≤ G X) (k : ℕ) (X : SLab n) : (roughMean q ε)^[k] G X ≤ G X := by
  induction k generalizing X with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (roughMean_mono hn hq hε0 hε1 ih X).trans (roughMean_le_of_gate hn hε0 hε1 fun e => h e X)

/-- One step of `roughMean_iterate_le` for a fixed pair. -/
private theorem gate_step (hq : 2 ≤ q) {G H F₀ : SLab n → ℝ} {c : ℝ} (hc : 0 ≤ c) (hG : ∀ Y, G Y ≤ H Y + c * F₀ Y)
    (hH : ∀ e X, gateMean q H e X ≤ H X) (hF : ∀ e X, gateMean q F₀ e X ≤ F₀ X) (e : Edge n) (X : SLab n) :
    gateMean q G e X ≤ H X + c * F₀ X := by
  have h0 : ∀ Y, G Y ≤ 1 * H Y + c * F₀ Y := fun Y => by
    rw [one_mul]
    exact hG Y
  have h1 : gateMean q G e X ≤ gateMean q (fun Y => 1 * H Y + c * F₀ Y) e X := gateMean_mono hq h0 e X
  rw [gateMean_add_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (hF e X) hc
  linarith only [h1, h2, hH e X]

/-- One step of `roughMean_iterate_le` for the uniform law. -/
private theorem pair_step (hn : 2 ≤ n) (hq : 2 ≤ q) {G H H' F₀ : SLab n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ Y, G Y ≤ H Y + c * F₀ Y) (hH : ∀ X, pairMean q H X ≤ H' X) (hF : ∀ e X, gateMean q F₀ e X ≤ F₀ X)
    (X : SLab n) : pairMean q G X ≤ H' X + c * F₀ X := by
  have h3 : ∀ Y, G Y ≤ 1 * H Y + c * F₀ Y := fun Y => by
    rw [one_mul]
    exact hG Y
  have h1 : pairMean q G X ≤ pairMean q (fun Y => 1 * H Y + c * F₀ Y) X := pairMean_monotone hq h3 X
  have h0 : pairMean q (fun Y => 1 * H Y + c * F₀ Y) X = 1 * pairMean q H X + c * pairMean q F₀ X :=
    congrFun (pairMean_add_mul q 1 c H F₀) X
  rw [h0] at h1
  have h2 := mul_le_mul_of_nonneg_left (pairMean_le_of_gate hn fun e => hF e X) hc
  linarith only [h1, h2, hH X]

/-- **Rough gates on a decreasing family of potentials.** The uniform law brings `F j` to `F (j + 1)`, and no gate
raises `F j`. -/
theorem roughMean_iterate_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (F : ℕ → SLab n → ℝ)
    (h0 : ∀ j X, 0 ≤ F j X) (hM : ∀ j X, pairMean q (F j) X ≤ F (j + 1) X)
    (hg : ∀ j e X, gateMean q (F j) e X ≤ F j X) (i j : ℕ) (X : SLab n) :
    (roughMean q ε)^[i] (F 0) X ≤ F j X + ((1 + ε) / 2) ^ i * 2 ^ j * F 0 X := by
  induction i generalizing j X with
  | zero =>
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (h0 0 X)
    change F 0 X ≤ _
    rw [pow_zero, one_mul]
    linarith only [h2, h0 j X]
  | succ i ih =>
    have hρ : 0 ≤ ((1 + ε) / 2) ^ i := pow_nonneg (by linarith only [hε0]) i
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h1 := roughMean_iterate_le_self hn hq hε0 hε1 (hg 0) (i + 1) X
      have h2 : 0 ≤ ((1 + ε) / 2) ^ (i + 1) * 2 ^ 0 * F 0 X :=
        mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hε0]) _) (by norm_num)) (h0 0 X)
      linarith only [h1, h2]
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hc : 0 ≤ ((1 + ε) / 2) ^ i * 2 ^ j := mul_nonneg hρ (by positivity)
    have hc' : 0 ≤ ((1 + ε) / 2) ^ i * 2 ^ (j + 1) := mul_nonneg hρ (by positivity)
    have h1 := pair_step hn hq hc (ih j) (hM j) (hg 0) X
    have h2 : (⨆ e : Edge n, gateMean q ((roughMean q ε)^[i] (F 0)) e X) ≤
        F (j + 1) X + ((1 + ε) / 2) ^ i * 2 ^ (j + 1) * F 0 X :=
      iSup_gateMean_le hn fun e => gate_step hq hc' (ih (j + 1)) (hg (j + 1)) (hg 0) e X
    have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hε1)
    have h4 := mul_le_mul_of_nonneg_left h2 hε0
    have e1 : ((1 + ε) / 2) ^ (i + 1) * 2 ^ (j + 1) * F 0 X =
        (1 + ε) * (((1 + ε) / 2) ^ i * 2 ^ j * F 0 X) := by
      rw [pow_succ, pow_succ]
      ring
    have e2 : ((1 + ε) / 2) ^ i * 2 ^ (j + 1) * F 0 X = 2 * (((1 + ε) / 2) ^ i * 2 ^ j * F 0 X) := by
      rw [pow_succ]
      ring
    rw [e2] at h4
    rw [Function.iterate_succ_apply', e1]
    change (1 - ε) * pairMean q ((roughMean q ε)^[i] (F 0)) X +
      ε * (⨆ e : Edge n, gateMean q ((roughMean q ε)^[i] (F 0)) e X) ≤ _
    linarith only [h3, h4]

/-! ## Order `n` gates lower the base of `powParts` -/

/-- `2 j` rough gates lower `a` to `a (1 - γ/n)^j`, up to the factor `(18/25)^j`. -/
theorem roughMean_powParts_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {a : ℝ} (ha : 0 ≤ a) (j : ℕ)
    (X : SLab n) : (roughMean q ε)^[2 * j] (powParts q a) X ≤
      powParts q (a * (1 - pPrime q / n) ^ j) X + (18 / 25) ^ j * powParts q a X := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ 1 - pPrime q / n := by
    rw [sub_nonneg, div_le_one (by linarith only [hn'])]
    linarith only [pPrime_le_one (show 1 < q by linarith only [hq]), hn']
  have ha' : ∀ j : ℕ, 0 ≤ a * (1 - pPrime q / n) ^ j := fun j => mul_nonneg ha (pow_nonneg hr j)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → SLab n → ℝ, ∀ j, F j = powParts q (a * (1 - pPrime q / n) ^ j) := ⟨_, fun _ => rfl⟩
  have hF0 : F 0 = powParts q a := by rw [hF, pow_zero, mul_one]
  have h := roughMean_iterate_le hn hq hε0 (hε1.trans (by norm_num)) F
    (fun j X => by
      rw [hF]
      exact powParts_nonneg hq (ha' j) X)
    (fun j X => by
      rw [hF, hF, pow_succ, ← mul_assoc]
      exact pairMean_powParts_le hn hq (ha' j) X)
    (fun j e X => by
      rw [hF]
      exact gateMean_powParts_le (by omega) hq (ha' j) e X) (2 * j) j X
  rw [hF0, hF] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (powParts_nonneg hq ha X)))
  rw [pow_mul, ← mul_pow]
  have h1 : 0 ≤ (1 + ε) / 2 := by linarith only [hε0]
  have h2 : (1 + ε) / 2 ≤ 3 / 5 := by linarith only [hε1]
  have h3 : ((1 + ε) / 2) ^ 2 ≤ (3 / 5) ^ 2 := pow_le_pow_left₀ h1 h2 2
  refine pow_le_pow_left₀ (mul_nonneg (pow_nonneg h1 2) zero_le_two) ?_ j
  have h4 : ((3 : ℝ) / 5) ^ 2 = 9 / 25 := by norm_num
  rw [h4] at h3
  linarith only [h3]

/-- **Order `n` rough gates lower the base of `powParts`** from `1 + a` to `1 + s`, for any `s > 0`. -/
theorem exists_phase (hq : 2 ≤ q) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    ∃ C : ℕ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ n : ℕ, 2 ≤ n → ∀ X : SLab n,
      (roughMean q ε)^[2 * (C * n)] (powParts q a) X ≤ powParts q s X + Real.exp (-(n : ℝ)) * X.h q := by
  have hγ : 0 < pPrime q := pow_pos (div_pos (by linarith only [hq]) (by linarith only [hq])) 2
  have e1 : ∀ᶠ C : ℕ in Filter.atTop, a * Real.exp (-(pPrime q * C)) ≤ s := by
    have h1 : Filter.Tendsto (fun C : ℕ => a * Real.exp (-(pPrime q * C))) Filter.atTop (nhds (a * 0)) := by
      refine Filter.Tendsto.const_mul a (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact Filter.Tendsto.const_mul_atTop hγ tendsto_natCast_atTop_atTop
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds hs)
  have e2 : ∀ᶠ C : ℕ in Filter.atTop, (1 + a) * (18 / 25 : ℝ) ^ C ≤ Real.exp (-1) := by
    have h1 : Filter.Tendsto (fun C : ℕ => (1 + a) * (18 / 25 : ℝ) ^ C) Filter.atTop (nhds ((1 + a) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 + a)
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (Real.exp_pos (-1)))
  obtain ⟨C, hC1, hC2⟩ := (e1.and e2).exists
  refine ⟨C, fun ε hε0 hε1 n hn X => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hX := X.h_nonneg (q := q) (by linarith only [hq])
  have hr : 0 ≤ 1 - pPrime q / n := by
    rw [sub_nonneg, div_le_one hn0]
    linarith only [pPrime_le_one (show 1 < q by linarith only [hq]), hn']
  refine (roughMean_powParts_le hn hq hε0 hε1 ha (C * n) X).trans (add_le_add ?_ ?_)
  · refine powParts_mono_left hq (mul_nonneg ha (pow_nonneg hr _)) (le_trans ?_ hC1) X
    refine mul_le_mul_of_nonneg_left ?_ ha
    calc (1 - pPrime q / n) ^ (C * n) ≤ Real.exp (-(pPrime q / n)) ^ (C * n) :=
          pow_le_pow_left₀ hr (by linarith only [Real.add_one_le_exp (-(pPrime q / n))]) _
      _ = Real.exp (-(pPrime q * C)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
  · have h1 := mul_le_mul_of_nonneg_left (powParts_le_pow hq ha X) (by positivity : (0 : ℝ) ≤ (18 / 25) ^ (C * n))
    refine h1.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hX
    have h2 : (18 / 25 : ℝ) ^ (C * n) * (1 + a) ^ n = ((1 + a) * (18 / 25 : ℝ) ^ C) ^ n := by
      rw [pow_mul, mul_pow]
      ring
    have h3 : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h2, h3]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith only [ha]) (by positivity)) hC2 n

/-! ## The three phases -/

/-- **The three phases of the circuit**, for given constants. The hypothesis `hstep` is the conclusion of
`exists_pairMean_fac_le`; `hA` and `hD` come from `exists_phase`; `hρ` says that the `m` gates of the middle phase are
enough for `j` steps of the potential. -/
theorem roughMean_phases {κ κ' η₁ : ℝ} (hn : 2 ≤ n) (hq : 2 ≤ q) (P : PartWeight q κ') (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (hη₁ : 0 ≤ η₁)
    (hstep : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ X : SLab n, (X.parts : ℝ) ≤ η₁ * n →
      pairMean q (partProd (P.fac θ)) X / (1 + θ) ≤
        partProd (P.fac (θ * (1 - κ / n))) X / (1 + θ * (1 - κ / n)))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {A D m j : ℕ}
    (hA : ∀ X : SLab n, (roughMean q ε)^[A] (powParts q (Real.exp 1 * (1 + 2 * P.B) - 1)) X ≤
      powParts q (η₁ / 2) X + Real.exp (-(n : ℝ)) * X.h q)
    (hD : ∀ X : SLab n, (roughMean q ε)^[D] (powParts q 15) X ≤ powParts q 1 X + Real.exp (-(n : ℝ)) * X.h q)
    (hρ : ((1 + ε) / 2) ^ m * 2 ^ j * (1 + 2 * P.B) ^ n ≤ Real.exp (-(n : ℝ))) (X : SLab n) :
    (roughMean q ε)^[A + (m + D)] (powParts q 15) X ≤
      (Real.exp (2 * P.B * (1 - κ / n) ^ j * n) + 2 * Real.exp (-(n : ℝ)) +
        Real.exp 1 * (1 + 2 * P.B) * Real.exp (-(η₁ * n)) * (Real.exp (η₁ / 2 * n) + 1)) * X.h q := by
  have hq1 : 1 < q := by linarith only [hq]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hr0 : 0 ≤ 1 - κ / n := by
    rw [sub_nonneg, div_le_one hn0]
    linarith only [hκ2, hn']
  have hr1 : 1 - κ / n ≤ 1 := sub_le_self _ (div_nonneg hκ0 hn0.le)
  have hΛ := one_le_cutBase P
  have hθ0 : ∀ i : ℕ, 0 ≤ (1 - κ / n) ^ i := fun i => pow_nonneg hr0 i
  have hθ1 : ∀ i : ℕ, (1 - κ / n) ^ i ≤ 1 := fun i => pow_le_one₀ hr0 hr1
  have hmono : Monotone (roughMean q ε : (SLab n → ℝ) → SLab n → ℝ) := roughMean_mono hn hq hε0 hε1
  -- the middle phase
  obtain ⟨F, hF⟩ : ∃ F : ℕ → SLab n → ℝ, ∀ i, F i = cutPot P η₁ ((1 - κ / n) ^ i) := ⟨_, fun _ => rfl⟩
  have hF0 : F 0 = cutPot P η₁ 1 := by rw [hF, pow_zero]
  have h7 : ∀ Y : SLab n, (roughMean q ε)^[m] (cutPot P η₁ 1) Y ≤
      cutPot P η₁ ((1 - κ / n) ^ j) Y + ((1 + ε) / 2) ^ m * 2 ^ j * cutPot P η₁ 1 Y := by
    intro Y
    have h := roughMean_iterate_le hn hq hε0 hε1 F
      (fun i Z => by
        rw [hF]
        exact cutPot_nonneg hq P (hθ0 i) Z)
      (fun i Z => by
        rw [hF, hF, pow_succ]
        exact pairMean_cutPot_le hn hq P hstep (hθ0 i) (hθ1 i) Z)
      (fun i e Z => by
        rw [hF]
        exact gateMean_cutPot_le hq P (hθ0 i) (hθ1 i) e Z) m j Y
    rwa [hF0, hF] at h
  -- the constants
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp (-(n : ℝ)) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    exact (Real.exp_pos _).le
  have hδ1 : δ ≤ 1 := by
    rw [hδ]
    exact Real.exp_le_one_iff.2 (by linarith only [hn0])
  rw [← hδ] at hA hD hρ ⊢
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 * P.B * (1 - κ / n) ^ j * n) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact (Real.exp_pos _).le
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp 1 * (1 + 2 * P.B) * Real.exp (-(η₁ * n)) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans hΛ)) (Real.exp_pos _).le
  rw [← hE, ← hZ]
  -- the end of the circuit
  have s1 : ∀ Y : SLab n, (roughMean q ε)^[D] (powParts q 15) Y ≤ 1 * cutPot P η₁ 1 Y + δ * Y.h q := by
    intro Y
    have h1 := hD Y
    have h2 := powParts_one_le_cutPot (by omega) hq P η₁ Y
    linarith only [h1, h2]
  have s2 : ∀ Y : SLab n, (roughMean q ε)^[m] ((roughMean q ε)^[D] (powParts q 15)) Y ≤
      (E + 2 * δ) * Y.h q + Z * powParts q (Real.exp 1 * (1 + 2 * P.B) - 1) Y := by
    intro Y
    have hY := Y.h_nonneg hq1
    have h1 : (roughMean q ε)^[m] ((roughMean q ε)^[D] (powParts q 15)) Y ≤
        (roughMean q ε)^[m] (fun W : SLab n => 1 * cutPot P η₁ 1 W + δ * SLab.h q W) Y :=
      hmono.iterate m s1 Y
    have h2 := roughMean_iterate_add_mul_le hn hq hε0 hε1 zero_le_one hδ0 (cutPot P η₁ 1) (SLab.h q) m Y
    rw [roughMean_iterate_h hn hq] at h2
    have h3 := h7 Y
    have h4 := cutPot_le_exp (by omega) hq P η₁ (hθ0 j) Y
    rw [← hE, ← hZ] at h4
    have h5 : cutPot P η₁ 1 Y ≤ (1 + 2 * P.B) ^ n * Y.h q :=
      (cutPot_le hq P η₁ zero_le_one le_rfl Y).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ (parts_le_sites Y)) hY)
    have h6 : 0 ≤ ((1 + ε) / 2) ^ m * 2 ^ j :=
      mul_nonneg (pow_nonneg (by linarith only [hε0]) _) (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h5 h6
    have h9 := mul_le_mul_of_nonneg_right hρ hY
    linarith only [h1, h2, h3, h4, h8, h9]
  -- the beginning of the circuit
  have hX := X.h_nonneg hq1
  have t1 : (roughMean q ε)^[A] ((roughMean q ε)^[m] ((roughMean q ε)^[D] (powParts q 15))) X ≤
      (roughMean q ε)^[A] (fun W : SLab n => (E + 2 * δ) * SLab.h q W +
        Z * powParts q (Real.exp 1 * (1 + 2 * P.B) - 1) W) X :=
    hmono.iterate A s2 X
  have t2 := roughMean_iterate_add_mul_le hn hq hε0 hε1 (by linarith only [hE0, hδ0] : 0 ≤ E + 2 * δ) hZ0 (SLab.h q)
    (powParts q (Real.exp 1 * (1 + 2 * P.B) - 1)) A X
  rw [roughMean_iterate_h hn hq] at t2
  have t3 : powParts q (η₁ / 2) X ≤ Real.exp (η₁ / 2 * n) * X.h q := by
    refine (powParts_le_pow hq (by linarith only [hη₁]) X).trans (mul_le_mul_of_nonneg_right ?_ hX)
    calc (1 + η₁ / 2) ^ n ≤ Real.exp (η₁ / 2) ^ n :=
          pow_le_pow_left₀ (by linarith only [hη₁]) (by linarith only [Real.add_one_le_exp (η₁ / 2)]) n
      _ = Real.exp (η₁ / 2 * n) := by rw [← Real.exp_nat_mul, mul_comm]
  have t4 : δ * X.h q ≤ 1 * X.h q := mul_le_mul_of_nonneg_right hδ1 hX
  have t5 := mul_le_mul_of_nonneg_left (hA X) hZ0
  have t6 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) hZ0
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  linarith only [t1, t2, t5, t6]

/-! ## The constants -/

/-- The error of the middle phase. -/
private theorem rho_pow_le {d Λ : ℝ} (hε0 : 0 ≤ ε) (hεd : ε ≤ d * Real.log 2 / 2) (hΛ : 1 ≤ Λ) {m j n : ℕ}
    (hj : (j : ℝ) ≤ (1 - d) * m) (hm : (1 + Real.log Λ) * n ≤ d * Real.log 2 / 2 * m) :
    ((1 + ε) / 2) ^ m * 2 ^ j * Λ ^ n ≤ Real.exp (-(n : ℝ)) := by
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : ((1 + ε) / 2) ^ m ≤ Real.exp (m * (ε - Real.log 2)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by linarith only [hε0]) ?_ m
    rw [Real.exp_sub, Real.exp_log two_pos]
    linarith only [Real.add_one_le_exp ε]
  have e2 : (2 : ℝ) ^ j = Real.exp (j * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have e3 : Λ ^ n = Real.exp (n * Real.log Λ) := by rw [Real.exp_nat_mul, Real.exp_log hΛ0]
  rw [e2, e3]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1 (Real.exp_pos (j * Real.log 2)).le)
    (Real.exp_pos (n * Real.log Λ)).le
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h2 := mul_le_mul_of_nonneg_right hj hL.le
  have h3 := mul_le_mul_of_nonneg_left hεd (Nat.cast_nonneg (α := ℝ) m)
  linarith only [h2, h3, hm]

/-- The number of steps of the potential, in terms of the logarithm of the number of sites: `L = log n`, and `m` is the
number of gates of the middle phase. -/
private theorem steps_ge {η d κs κ B₀ L N m j : ℝ} (hη : 0 ≤ η) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hdη : d * (8 * (1 + η)) = η) (hκ : κ = (1 - d) * κs) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) (hκs0 : 0 ≤ κs) (hB₀ : 0 ≤ B₀)
    (hL : 0 ≤ L) (hN : 1 ≤ N) (hm : (1 + η) * (N * L) - κs * (B₀ * N) ≤ κs * m) (hj : (1 - d) * m ≤ j + 1) :
    ((1 + η / 2) * L - (κs * B₀ + 2)) * N ≤ κ * j := by
  have hN0 : 0 ≤ N := by linarith only [hN]
  have hNL : 0 ≤ N * L := mul_nonneg hN0 hL
  have k1 := mul_le_mul_of_nonneg_left hj hκ0
  have k2 : κ * ((1 - d) * m) = (1 - d) ^ 2 * (κs * m) := by
    rw [hκ]
    ring
  have k4 := mul_le_mul_of_nonneg_left hm (sq_nonneg (1 - d))
  have k5 : 1 + η / 2 ≤ (1 - d) ^ 2 * (1 + η) := by
    have h1 : 0 ≤ d ^ 2 * (1 + η) := mul_nonneg (sq_nonneg d) (by linarith only [hη])
    have h2 : (1 - d) ^ 2 * (1 + η) = 1 + η - 1 / 4 * (d * (8 * (1 + η))) + d ^ 2 * (1 + η) := by ring
    rw [h2, hdη]
    linarith only [h1, hη]
  have k6 := mul_le_mul_of_nonneg_right k5 hNL
  have k7 : (1 - d) ^ 2 * (κs * (B₀ * N)) ≤ 1 * (κs * (B₀ * N)) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hκs0 (mul_nonneg hB₀ hN0))
    exact pow_le_one₀ (by linarith only [hd1]) (by linarith only [hd0])
  have k8 : κ ≤ 2 * N := by linarith only [hκ2, hN]
  rw [k2] at k1
  generalize (1 - d) ^ 2 = u at k1 k4 k6 k7
  linarith only [k1, k4, k6, k7, k8]

/-- **The rate survives a rough law of the pairs.** -/
theorem roughRate : RoughRate := by
  intro q η δ hq hη hδ
  have hA : 0 < q ^ 2 - 1 := by nlinarith only [hq]
  have hB : 0 < q ^ 2 + 1 := by positivity
  -- the sharp rate, and a slightly smaller one
  obtain ⟨κs, hκs⟩ : ∃ κs, κs = 2 * (q ^ 2 - 1) / (q ^ 2 + 1) := ⟨_, rfl⟩
  have hκsB : κs * (q ^ 2 + 1) = 2 * (q ^ 2 - 1) := by
    rw [hκs]
    exact div_mul_cancel₀ _ hB.ne'
  have hκs0 : 0 < κs := by
    rw [hκs]
    exact div_pos (mul_pos two_pos hA) hB
  have hκs2 : κs ≤ 2 := by
    rw [hκs, div_le_iff₀ hB]
    linarith only
  obtain ⟨d, hd⟩ : ∃ d, d = η / (8 * (1 + η)) := ⟨_, rfl⟩
  have h8 : 0 < 8 * (1 + η) := by linarith only [hη]
  have hd0 : 0 < d := by
    rw [hd]
    exact div_pos hη h8
  have hdη : d * (8 * (1 + η)) = η := by
    rw [hd]
    exact div_mul_cancel₀ _ h8.ne'
  have hd1 : d ≤ 1 / 8 := by
    rw [hd, div_le_iff₀ h8]
    linarith only [hη]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - d) * κs := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact mul_pos (by linarith only [hd1]) hκs0
  have hκlt : κ < κs := by
    have h := mul_pos hd0 hκs0
    rw [hκ]
    linarith only [h]
  have hκ2 : κ ≤ 2 := hκlt.le.trans hκs2
  obtain ⟨κ', hκκ', hκ'⟩ := exists_between hκlt
  obtain ⟨P⟩ := exists_partWeight hq (hκ0.trans hκκ') (hκ'.trans_eq hκs)
  obtain ⟨η₁, hη₁, hstep⟩ := exists_pairMean_fac_le hq P hκ0.le hκκ' hκ2
  have hPB := P.one_le_B
  have hΛ := one_le_cutBase P
  have hz1 : 1 ≤ Real.exp 1 * (1 + 2 * P.B) := one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hΛ
  have hlogΛ : 0 ≤ Real.log (1 + 2 * P.B) := Real.log_nonneg hΛ
  -- the short phases
  obtain ⟨C₂, hC₂⟩ := exists_phase hq (by norm_num : (0 : ℝ) ≤ 15) one_pos
  obtain ⟨Cₐ, hCₐ⟩ := exists_phase hq (sub_nonneg.2 hz1) (half_pos hη₁)
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 2 * ((Cₐ : ℝ) + C₂) := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by
    rw [hB₀]
    positivity
  -- the roughness
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = d * Real.log 2 / 2 := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hc₀]
    positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 5) c₀ := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by norm_num) hc₀0
  have hε5 : ε ≤ 1 / 5 := by
    rw [hε]
    exact min_le_left _ _
  have hεc : ε ≤ d * Real.log 2 / 2 := by
    rw [hε, ← hc₀]
    exact min_le_right _ _
  refine ⟨ε, hε0, hε5, ?_⟩
  -- the conditions on the number of sites
  obtain ⟨G, hG⟩ : ∃ G, G = κs * (1 + Real.log (1 + 2 * P.B)) / c₀ := ⟨_, rfl⟩
  have hGc : G * c₀ = κs * (1 + Real.log (1 + 2 * P.B)) := by
    rw [hG]
    exact div_mul_cancel₀ _ hc₀0.ne'
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact div_nonneg (mul_nonneg hκs0.le (by linarith only [hlogΛ])) hc₀0.le
  have hδ2 : 0 < Real.log (1 + δ / 2) := Real.log_pos (by linarith only [hδ])
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e1 : ∀ᶠ N : ℕ in Filter.atTop, G + κs * B₀ ≤ Real.log (N : ℝ) := hlog.eventually_ge_atTop _
  have e2 : ∀ᶠ N : ℕ in Filter.atTop, 2 * P.B * Real.exp (κs * B₀ + 2) * Real.exp (-(η / 2 * Real.log (N : ℝ))) ≤
      Real.log (1 + δ / 2) := by
    have h1 : Filter.Tendsto
        (fun N : ℕ => 2 * P.B * Real.exp (κs * B₀ + 2) * Real.exp (-(η / 2 * Real.log (N : ℝ)))) Filter.atTop
        (nhds (2 * P.B * Real.exp (κs * B₀ + 2) * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hlog.const_mul_atTop (half_pos hη))).const_mul _
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds hδ2)
  have hexp : ∀ c s : ℝ, 0 < s → ∀ᶠ N : ℕ in Filter.atTop, c * Real.exp (-(s * (N : ℝ))) ≤ δ / 4 := by
    intro c s hs
    have h1 : Filter.Tendsto (fun N : ℕ => c * Real.exp (-(s * (N : ℝ)))) Filter.atTop (nhds (c * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop hs tendsto_natCast_atTop_atTop)).const_mul c
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (by linarith only [hδ] : (0 : ℝ) < δ / 4))
  have e3 := hexp (2 * (Real.exp 1 * (1 + 2 * P.B))) (η₁ / 2) (half_pos hη₁)
  have e4 := hexp 2 1 one_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((e1.and e2).and ((e3.and e4).and (Filter.eventually_ge_atTop 2)))
  refine ⟨N₀, fun N T hN hT X => ?_⟩
  obtain ⟨⟨f1, f2⟩, ⟨f3, f4⟩, hN2⟩ := hN₀ N hN
  rw [one_mul] at f4
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith only [hN']
  have hX := X.h_nonneg (q := q) (by linarith only [hq])
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (N : ℝ) := ⟨_, rfl⟩
  have hexpL : Real.exp L = N := by
    rw [hL]
    exact Real.exp_log hNpos
  rw [← hL] at f1 f2
  have hL0 : 0 ≤ L := by
    have := mul_nonneg hκs0.le hB₀0
    linarith only [this, f1, hG0]
  -- the number of gates
  have hT2 : (1 + η) * (N * L) ≤ κs * (2 * T) := by
    unfold pairCount at hT
    rw [← hL] at hT
    obtain ⟨u, hu⟩ : ∃ u, u = (q ^ 2 + 1) / (4 * (q ^ 2 - 1)) := ⟨_, rfl⟩
    have hu1 : u * (4 * (q ^ 2 - 1)) = q ^ 2 + 1 := by
      rw [hu]
      exact div_mul_cancel₀ _ (by linarith only [hA] : (0 : ℝ) < 4 * (q ^ 2 - 1)).ne'
    rw [← hu] at hT
    have hone : 2 * κs * u = 1 := by
      refine mul_right_cancel₀ (by linarith only [hA] : (0 : ℝ) < 2 * (q ^ 2 - 1)).ne' ?_
      linear_combination κs * hu1 + hκsB
    have h1 := mul_le_mul_of_nonneg_left hT (by linarith only [hκs0] : 0 ≤ 2 * κs)
    have h2 : 2 * κs * ((1 + η) * (u * N * L)) = (1 + η) * (N * L) := by
      linear_combination (1 + η) * N * L * hone
    rw [h2] at h1
    linarith only [h1]
  have hNG : N * (G + κs * B₀) ≤ N * L := mul_le_mul_of_nonneg_left f1 hNpos.le
  have hηNL : 0 ≤ η * (N * L) := mul_nonneg hη.le (mul_nonneg hNpos.le hL0)
  have hNG0 : 0 ≤ N * G := mul_nonneg hNpos.le hG0
  have hle : 2 * (Cₐ * N) + 2 * (C₂ * N) ≤ 2 * T := by
    have h1 : B₀ * N ≤ 2 * (T : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hκs0
      linarith only [hT2, hNG, hηNL, hNG0]
    rw [hB₀] at h1
    have h2 : 2 * ((Cₐ : ℝ) * N) + 2 * ((C₂ : ℝ) * N) ≤ 2 * (T : ℝ) := by linarith only [h1]
    exact_mod_cast h2
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  have hmR : 2 * (T : ℝ) = B₀ * N + m := by
    have h1 : 2 * (T : ℝ) = 2 * ((Cₐ : ℝ) * N) + 2 * ((C₂ : ℝ) * N) + m := by exact_mod_cast hm
    rw [h1, hB₀]
    ring
  have hκm : (1 + η) * (N * L) - κs * (B₀ * N) ≤ κs * m := by
    rw [hmR] at hT2
    linarith only [hT2]
  -- the number of steps
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊(1 - d) * m⌋₊ := ⟨_, rfl⟩
  have hdm : 0 ≤ (1 - d) * (m : ℝ) := mul_nonneg (by linarith only [hd1]) (Nat.cast_nonneg m)
  have hj1 : (j : ℝ) ≤ (1 - d) * m := by
    rw [hj]
    exact Nat.floor_le hdm
  have hj2 : (1 - d) * m ≤ (j : ℝ) + 1 := by
    rw [hj]
    exact (Nat.lt_floor_add_one _).le
  have hρ : ((1 + ε) / 2) ^ m * 2 ^ j * (1 + 2 * P.B) ^ N ≤ Real.exp (-(N : ℝ)) := by
    refine rho_pow_le hε0.le hεc hΛ hj1 ?_
    rw [← hc₀]
    refine le_of_mul_le_mul_left ?_ hκs0
    have h1 : N * G ≤ κs * m := by linarith only [hκm, hNG, hηNL]
    have h2 := mul_le_mul_of_nonneg_left h1 hc₀0.le
    have h3 : G * c₀ * N = κs * (1 + Real.log (1 + 2 * P.B)) * N := by rw [hGc]
    linarith only [h2, h3]
  have hsteps := steps_ge hη.le hd0.le (hd1.trans (by norm_num)) hdη hκ hκ0.le hκ2 hκs0.le hB₀0 hL0
    (by linarith only [hN'] : (1 : ℝ) ≤ N) hκm hj2
  -- the main term
  have hr0 : 0 ≤ 1 - κ / N := by
    rw [sub_nonneg, div_le_one hNpos]
    linarith only [hκ2, hN']
  have hθ : (1 - κ / N) ^ j * N ≤ Real.exp (κs * B₀ + 2) * Real.exp (-(η / 2 * L)) := by
    have h1 : (1 - κ / N) ^ j ≤ Real.exp (-((1 + η / 2) * L - (κs * B₀ + 2))) := by
      calc (1 - κ / N) ^ j ≤ Real.exp (-(κ / N)) ^ j :=
            pow_le_pow_left₀ hr0 (by linarith only [Real.add_one_le_exp (-(κ / N))]) _
        _ = Real.exp (-(κ * j / N)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ Real.exp (-((1 + η / 2) * L - (κs * B₀ + 2))) := by
            refine Real.exp_le_exp.2 (neg_le_neg ?_)
            rw [le_div_iff₀ hNpos]
            exact hsteps
    have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
    refine h2.trans (le_of_eq ?_)
    rw [← hexpL, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hE : Real.exp (2 * P.B * (1 - κ / N) ^ j * N) ≤ 1 + δ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hθ (by linarith only [hPB] : 0 ≤ 2 * P.B)
    have h2 : 2 * P.B * (1 - κ / N) ^ j * N ≤ Real.log (1 + δ / 2) := by linarith only [h1, f2]
    calc Real.exp (2 * P.B * (1 - κ / N) ^ j * N) ≤ Real.exp (Real.log (1 + δ / 2)) := Real.exp_le_exp.2 h2
      _ = 1 + δ / 2 := Real.exp_log (by linarith only [hδ])
  -- the exponentially small terms
  have hz0 : 0 ≤ Real.exp 1 * (1 + 2 * P.B) := zero_le_one.trans hz1
  have hZ : Real.exp 1 * (1 + 2 * P.B) * Real.exp (-(η₁ * N)) * (Real.exp (η₁ / 2 * N) + 1) ≤ δ / 4 := by
    have h1 : Real.exp (-(η₁ * N)) * Real.exp (η₁ / 2 * N) = Real.exp (-(η₁ / 2 * N)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-(η₁ * N)) ≤ Real.exp (-(η₁ / 2 * N)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_pos hη₁ hNpos
      linarith only [this]
    have h3 : Real.exp (-(η₁ * N)) * (Real.exp (η₁ / 2 * N) + 1) ≤ 2 * Real.exp (-(η₁ / 2 * N)) := by
      rw [mul_add, h1, mul_one]
      linarith only [h2]
    have h4 := mul_le_mul_of_nonneg_left h3 hz0
    linarith only [h4, f3]
  have hmain := roughMean_phases hN2 hq P hκ0.le hκ2 hη₁.le (hstep N hN2) hε0.le (hε5.trans (by norm_num))
    (hCₐ ε hε0.le hε5 N hN2) (hC₂ ε hε0.le hε5 N hN2) hρ X
  have hcount : 2 * T = 2 * (Cₐ * N) + (m + 2 * (C₂ * N)) := hm.trans (by ring)
  rw [hcount]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hX)
  linarith only [hE, hZ, f4]

end StrongDesign.WeakPairs

end
