import Designs.Weak.Relative.HigherMoments.Merging.CappedRecursion

/-!
# The recursion in the number of copies, for gains that depend on the partition

Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of copies. Suppose that a step lowers an
exponential bound on the squared norms after the twirls of the blocks of a partition `P` by the factor
`exp (-g e · 2^e)`, whenever `2^e ≤ restCap m B P` for a largest block `B`. The gains `g 0 ≤ g 1 ≤ …` may grow with
`e`. This file bounds the number of steps after which the squared norms are at most `exp (100 log(q) k + ψ P)` times
the squared norm after the global twirl.

## Main definitions

* `LevelGain m g ψ ψ' Ψ Ψ'`: the gain of the step from `Ψ`, with the potential `ψ`, to `Ψ'`, with the potential `ψ'`.

## Main results

* `hsN_partCE_le_of_levels`: for `d` copies and `l` steps the bound is
  `exp (100 log(q) d + H(L + J 0 · d - l) + ψ l P)`, where `H = levelExcess` is the allowed excess.
* **`start_of_levelGain`**: `500 log(q) (k / g 0 + S)` steps are enough, where `S` bounds the sum of `1 / g e` over the
  `e` with `2^e` below `n / 4`.
* **`start_of_capGain`**: for a single gain `g`, `1000 log(q) (k + log n) / g` steps are enough.

**Proof idea.** Induction over the number of copies and, for each number, over the steps. While `s` steps remain, an
excess `H(s)` in the exponent is allowed, and a threshold `2^e` depends on `s` (`levelAt`). If `restCap m B P ≥ 2^e`,
the last step lowers the exponent by `g e · 2^e = H(s + 1) - H(s)`. Otherwise a largest block has so many sites that
`h ≈ k / 2^e` copies can be removed at the cost `100 log(q) 2^e h` 
(`hsN_partCE_le_dropCopies`). In exchange `J 0 · h` more steps are counted for the
remaining copies, and with `J e ≈ 200 log(q) / g e` the decrease of `H` over these steps pays for this cost. For the
threshold `2^(e+1)` this takes `J e · (k / 2^(e+1) + 1)` steps. The sum over `e` is at most
`J 0 · k + J 0 + J 1 + …`, so `k` is not multiplied by the number of thresholds.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The step from `Ψ` to `Ψ'` has the gains `g e` for the potentials `ψ` and `ψ'`: if the squared norms after `Ψ` and
the twirls of the blocks are at most `exp (b + ψ P) N` for all partitions `P`, then after `Ψ'` they are at most
`exp (b + ψ' P - g e · 2^e) N` for every `e` with `2^e ≤ restCap m B P`, where `B` is a largest block of `P`. -/
def LevelGain (m : ℕ) (g : ℕ → ℝ) (ψ ψ' : List (Finset (Fin n)) → ℝ) (Ψ Ψ' : CopyMaps n q) : Prop :=
  ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → ∀ b N : ℝ, 0 < N → (∀ P, ValidP P → hsN (partCE t α P (Ψ t α Y)) ≤ Real.exp (b + ψ P) * N) →
    ∀ P, ValidP P → ∀ B ∈ P, (∀ A ∈ P, A.card ≤ B.card) → ∀ e : ℕ, 2 ^ e ≤ restCap m B P →
      hsN (partCE t α P (Ψ' t α Y)) ≤ Real.exp (b + ψ' P - g e * 2 ^ e) * N

/-- A gain `g` for all partitions is the gain `g` for every `e`. -/
theorem CapGain.levelGain {m : ℕ} {g : ℝ} (hg : 0 ≤ g) {ψ ψ' : List (Finset (Fin n)) → ℝ} {Ψ Ψ' : CopyMaps n q}
    (h : CapGain m g ψ ψ' Ψ Ψ') : LevelGain m (fun _ => g) ψ ψ' Ψ Ψ' := by
  intro t α _ _ Y hY b N hN hb P hP B hB hmax e he
  refine (h t α Y hY b N hN hb P hP B hB hmax).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
  have h1 : (2 : ℝ) ^ e ≤ restCap m B P := by exact_mod_cast he
  linarith only [mul_le_mul_of_nonneg_left h1 hg]

/-! ## The thresholds and the allowed excess -/

/-- The first number of remaining steps with the threshold `2^e`, if a removed copy costs `J i` steps at the threshold
`2^(i+1)`. -/
def levelSteps (J : ℕ → ℕ) (k e : ℕ) : ℕ := ∑ i ∈ range e, J i * (k / 2 ^ (i + 1) + 1)

/-- The exponent of the threshold when `s` steps remain, at most `E`. -/
def levelAt (J : ℕ → ℕ) (k E s : ℕ) : ℕ := Nat.findGreatest (fun e => levelSteps J k e ≤ s) E

/-- The excess in the exponent that is allowed when `s` steps remain, for the gains `g`. -/
def levelExcess (g : ℕ → ℝ) (J : ℕ → ℕ) (k E s : ℕ) : ℝ := ∑ i ∈ range s, g (levelAt J k E i) * 2 ^ levelAt J k E i

theorem levelAt_le (J : ℕ → ℕ) (k E s : ℕ) : levelAt J k E s ≤ E := Nat.findGreatest_le E

theorem le_levelAt {J : ℕ → ℕ} {k E s e : ℕ} (he : e ≤ E) (h : levelSteps J k e ≤ s) : e ≤ levelAt J k E s :=
  Nat.le_findGreatest he h

theorem levelSteps_levelAt_le (J : ℕ → ℕ) (k E s : ℕ) : levelSteps J k (levelAt J k E s) ≤ s := by
  have h0 : levelSteps J k 0 ≤ s := by
    unfold levelSteps
    rw [range_zero, sum_empty]
    exact Nat.zero_le _
  exact Nat.findGreatest_spec (P := fun e => levelSteps J k e ≤ s) (Nat.zero_le E) h0

section Excess

variable {g : ℕ → ℝ} {J : ℕ → ℕ} {k E : ℕ}

theorem levelExcess_zero (g : ℕ → ℝ) (J : ℕ → ℕ) (k E : ℕ) : levelExcess g J k E 0 = 0 := by
  unfold levelExcess
  rw [range_zero, sum_empty]

theorem levelExcess_succ (g : ℕ → ℝ) (J : ℕ → ℕ) (k E s : ℕ) :
    levelExcess g J k E (s + 1) = levelExcess g J k E s + g (levelAt J k E s) * 2 ^ levelAt J k E s := by
  unfold levelExcess
  rw [sum_range_succ]

theorem levelExcess_mono (hg : ∀ e, 0 < g e) {s s' : ℕ} (h : s ≤ s') :
    levelExcess g J k E s ≤ levelExcess g J k E s' := by
  unfold levelExcess
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => mul_nonneg (hg _).le (by positivity)

theorem levelExcess_nonneg (hg : ∀ e, 0 < g e) (s : ℕ) : 0 ≤ levelExcess g J k E s :=
  sum_nonneg fun i _ => mul_nonneg (hg _).le (by positivity)

/-- If all thresholds from `x` on are at least `2^e`, then `m` further steps raise the excess by at least
`g e · m · 2^e`. -/
theorem levelExcess_add_ge (hg : ∀ e, 0 < g e) (hmono : Monotone g) {x e : ℕ}
    (h : ∀ i, x ≤ i → e ≤ levelAt J k E i) (m : ℕ) :
    levelExcess g J k E x + g e * m * 2 ^ e ≤ levelExcess g J k E (x + m) := by
  induction m with
  | zero => rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, add_zero]
  | succ m ih =>
    have h0 := h _ (Nat.le_add_right x m)
    have h2 : g e * 2 ^ e ≤ g (levelAt J k E (x + m)) * 2 ^ levelAt J k E (x + m) :=
      mul_le_mul (hmono h0) (pow_le_pow_right₀ one_le_two h0) (by positivity) (hg _).le
    rw [← add_assoc, levelExcess_succ]
    push_cast
    linarith only [ih, h2]

/-- **The excess pays for the removal of copies.** With the threshold `2^e` for `s` remaining steps, `h ≤ k / 2^e + 1`
and `2 C ≤ g i · J i` for all `i`, the excess after `J 0 · h` steps less is smaller by at least `C 2^e h - C h`. -/
theorem levelExcess_removal (hg : ∀ e, 0 < g e) (hmono : Monotone g) {s h : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ e, 2 * C ≤ g e * J e) (hJ0 : ∀ e, J e ≤ J 0) (hh : h ≤ k / 2 ^ levelAt J k E s + 1) :
    levelExcess g J k E (s - J 0 * h) + C * 2 ^ levelAt J k E s * h ≤ levelExcess g J k E s + C * h := by
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hS := levelSteps_levelAt_le J k E s
  have hE := levelAt_le J k E s
  obtain ⟨e, he⟩ : ∃ e, e = levelAt J k E s := ⟨_, rfl⟩
  rw [← he] at hh hS hE ⊢
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · have h1 := levelExcess_mono (J := J) (k := k) (E := E) hg (Nat.sub_le s (J 0 * h))
    rw [h0, pow_zero, mul_one]
    linarith only [h1]
  · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hpos
    have hSf : levelSteps J k (f + 1) = levelSteps J k f + J f * (k / 2 ^ (f + 1) + 1) := by
      unfold levelSteps
      rw [sum_range_succ]
    have hJh : J f * h ≤ J f * (k / 2 ^ (f + 1) + 1) := Nat.mul_le_mul_left _ hh
    have hsum : levelSteps J k f + J f * h ≤ s := (Nat.add_le_add_left hJh _).trans (hSf.symm.le.trans hS)
    have h1 := levelExcess_add_ge hg hmono (J := J) (k := k) (E := E) (x := s - J f * h) (e := f)
      (fun i hi => le_levelAt (Nat.le_of_succ_le hE) ((Nat.le_sub_of_add_le hsum).trans hi)) (J f * h)
    rw [Nat.sub_add_cancel ((Nat.le_add_left _ _).trans hsum)] at h1
    have h2 := mul_le_mul_of_nonneg_right (hJ f) (mul_nonneg hh0 (by positivity : (0 : ℝ) ≤ 2 ^ f))
    have h3 := mul_nonneg hC hh0
    have h4 := levelExcess_mono (J := J) (k := k) (E := E) hg
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right h (hJ0 f)) s)
    push_cast at h1
    rw [pow_succ]
    linarith only [h1, h2, h3, h4]

/-- The thresholds below `2^e` last at most `J 0 · k + J 0 + … + J (e - 1)` steps. -/
theorem levelSteps_le (hJ0 : ∀ e, J e ≤ J 0) (e : ℕ) : levelSteps J k e ≤ J 0 * k + ∑ i ∈ range e, J i := by
  have h : ∀ e, ∑ i ∈ range e, k / 2 ^ (i + 1) + k / 2 ^ e ≤ k := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      have h1 : k / 2 ^ (e + 1) = k / 2 ^ e / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [sum_range_succ, h1]
      omega
  have h2 : ∑ i ∈ range e, J i * (k / 2 ^ (i + 1)) ≤ J 0 * k := by
    refine (sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hJ0 i)).trans ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans (h e))
  unfold levelSteps
  simp only [mul_add, mul_one, sum_add_distrib]
  exact Nat.add_le_add_right h2 _

end Excess

/-! ## The recursion -/

/-- **The recursion in the number of copies.** Let `k⁸ ≤ qⁿ`, `2 k² ≤ q^m`, `2^E ≤ n / 4`,
`200 log q ≤ g e · J e` for all `e`, and let the excess for `L` remaining steps be at least `2 n k log q`. Then for
every `d ≤ k`, every number `l ≤ N` of steps and every partition the squared norm after the twirls of the blocks is at
most `exp (100 log(q) d + H(L + J 0 · d - l) + ψ l P)` times the squared norm after the global twirl, where `H` is
`levelExcess`. -/
theorem hsN_partCE_le_of_levels {k m N E L : ℕ} {g : ℕ → ℝ} {J : ℕ → ℕ} {ψ : ℕ → List (Finset (Fin n)) → ℝ}
    {Ψ : ℕ → CopyMaps n q} (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : k ^ 8 ≤ q ^ n) (hm : 2 * k ^ 2 ≤ q ^ m)
    (hg : ∀ e, 0 < g e) (hmono : Monotone g) (hψ : ∀ j P, ValidP P → 0 ≤ ψ j P) (hΨ : ∀ j, DropChan (Ψ j))
    (hgain : ∀ j < N, LevelGain m g (ψ j) (ψ (j + 1)) (Ψ j) (Ψ (j + 1))) (hE : 4 * 2 ^ E ≤ n)
    (hJ : ∀ e, 2 * (100 * Real.log q) ≤ g e * J e) (hJ0 : ∀ e, J e ≤ J 0)
    (hL : 2 * n * k * Real.log q ≤ levelExcess g J k E L) :
    ∀ d ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ),
      Y.PosSemidef → ∀ l ≤ N, ∀ P : List (Finset (Fin n)), ValidP P →
      hsN (partCE d α P (Ψ l d α Y)) ≤
        Real.exp (100 * Real.log q * d + levelExcess g J k E (L + J 0 * d - l) + ψ l P) * hsN (haarCE d 0 α Y) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hC : 0 ≤ 100 * Real.log q := by linarith only [log_natCast_ge hq]
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro hd α _ _ Y hY
    have hH0 := hsN_nonneg (haarCE d 0 α Y)
    have hCd : 0 ≤ 100 * Real.log q * d := mul_nonneg hC (Nat.cast_nonneg d)
    have hstart : ∀ (l : ℕ) (P : List (Finset (Fin n))), ValidP P →
        hsN (partCE d α P (Ψ l d α Y)) ≤ (q : ℝ) ^ (2 * n * d) * hsN (haarCE d 0 α Y) := by
      intro l P hP
      have h := hsN_partCE_le_pow α (by omega : 1 ≤ q) (le_refl d) hP ((hΨ l).pos d α Y hY)
      rwa [(hΨ l).haar] at h
    -- no copies
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · intro l _ P hP
      have h := hstart l P hP
      have e : (q : ℝ) ^ (2 * n * d) = 1 := by rw [hd0, mul_zero, pow_zero]
      rw [e] at h
      refine h.trans (mul_le_mul_of_nonneg_right (Real.one_le_exp ?_) hH0)
      linarith only [hCd, levelExcess_nonneg (J := J) (k := k) (E := E) hg (L + J 0 * d - l), hψ l P hP]
    -- a vanishing norm
    rcases hH0.eq_or_lt with hN | hN
    · intro l _ P hP
      have h := hstart l P hP
      rw [← hN, mul_zero] at h ⊢
      exact h
    intro l
    induction l with
    | zero =>
      intro _ P hP
      refine (hstart 0 P hP).trans (mul_le_mul_of_nonneg_right ?_ hH0)
      rw [← Real.exp_log (pow_pos hq0 (2 * n * d)), Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      have h2 := levelExcess_mono (J := J) (k := k) (E := E) hg (show L ≤ L + J 0 * d - 0 by omega)
      have h3 : 2 * (n : ℝ) * d * Real.log q ≤ 2 * n * k * Real.log q := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg q)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)
      push_cast
      linarith only [hCd, h2, h3, hL, hψ 0 P hP]
    | succ l ih =>
      intro hlN P hP
      obtain ⟨s, hs⟩ : ∃ s, s = L + J 0 * d - (l + 1) := ⟨_, rfl⟩
      rw [← hs]
      obtain ⟨B, hB, hmax⟩ := hP.exists_largest (by omega)
      by_cases hρ : 2 ^ levelAt J k E s ≤ restCap m B P
      · -- the last step has a gain
        have h1 := hgain l (Nat.lt_of_succ_le hlN) d α Y hY
          (100 * Real.log q * d + levelExcess g J k E (L + J 0 * d - l)) _ hN
          (ih (Nat.le_of_succ_le hlN)) P hP B hB hmax _ hρ
        refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH0)
        have h2 := levelExcess_mono (J := J) (k := k) (E := E) hg (show L + J 0 * d - l ≤ s + 1 by omega)
        rw [levelExcess_succ] at h2
        linarith only [h2]
      · -- remove copies
        have hρ' := (not_le.1 hρ).le
        have hBn : 4 * restCap m B P ≤ n := by
          have h2 : 2 ^ levelAt J k E s ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (levelAt_le J k E s)
          omega
        have hBq := two_mul_sq_le_pow_card_of_restCap hq hn hk hm hP hmax hBn
        obtain ⟨h, t, hdt, hh1, hhk, hdh⟩ := exists_removal hd1 hd (Nat.one_le_two_pow (n := levelAt J k E s))
        subst hdt
        have h1 := hsN_partCE_le_dropCopies hq (τ := 2 ^ levelAt J k E s) α hd hh1 hm (one_le_pow₀ one_le_two)
          (by exact_mod_cast hdh) hP hB hBq (by exact_mod_cast hρ') ((hΨ (l + 1)).pos (h + t) α Y hY)
        rw [(hΨ (l + 1)).drop] at h1
        have h2 := IH t (by omega) (by omega) ((Fin h → Reg n q) × α) (dropCopies h t α Y)
          (posSemidef_dropCopies h t α hY) (l + 1) hlN P hP
        have h3 := hsN_haarCE_dropCopies_le h t α Y
        have h5 := levelExcess_removal hg hmono hC hJ hJ0 hhk
        have e1 : L + J 0 * t - (l + 1) = s - J 0 * h := by
          rw [hs, Nat.mul_add]
          omega
        rw [e1] at h2
        have h6 := h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
        refine h1.trans ((mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans ?_)
        rw [← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH0
        push_cast
        linarith only [h5]

/-- **The recursion in the number of copies, with gains `g 0 ≤ g 1 ≤ …`.** Let `k⁸ ≤ qⁿ` and `2 k² ≤ q^m`, and let `S`
bound the sums of `1 / g e` over `e < E` for all `E` with `4 · 2^E ≤ n`. Then `N ≥ 500 log(q) (k / g 0 + S)` steps
bring the squared norm after the twirls of the blocks of any partition `P` to at most `exp (100 log(q) k + ψ N P)` times
the squared norm after the global twirl, for every number `t ≤ k` of copies. -/
theorem start_of_levelGain (hq : 2 ≤ q) {k m N : ℕ} {g : ℕ → ℝ} {S : ℝ} {ψ : ℕ → List (Finset (Fin n)) → ℝ}
    {Ψ : ℕ → CopyMaps n q} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k ^ 8 ≤ q ^ n) (hm : 2 * k ^ 2 ≤ q ^ m) (hg0 : 0 < g 0)
    (hg : Monotone g) (hg1 : ∀ e, g e ≤ 1) (hS0 : 0 ≤ S)
    (hS : ∀ E : ℕ, 4 * 2 ^ E ≤ n → ∑ e ∈ range E, 1 / g e ≤ S) (hψ : ∀ j P, ValidP P → 0 ≤ ψ j P)
    (hΨ : ∀ j, DropChan (Ψ j)) (hgain : ∀ j < N, LevelGain m g (ψ j) (ψ (j + 1)) (Ψ j) (Ψ (j + 1)))
    (hN : 500 * Real.log q * (k / g 0 + S) ≤ N) {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) {P : List (Finset (Fin n))}
    (hP : ValidP P) :
    hsN (partCE t α P (Ψ N t α Y)) ≤ Real.exp (100 * Real.log q * k + ψ N P) * hsN (haarCE t 0 α Y) := by
  have hlq := log_natCast_ge hq
  have hlq0 : 0 ≤ Real.log q := by linarith only [hlq]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hgp : ∀ e, 0 < g e := fun e => hg0.trans_le (hg (Nat.zero_le e))
  -- the number of steps per removed copy
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℕ, J = fun e => ⌈2 * (100 * Real.log q) / g e⌉₊ := ⟨_, rfl⟩
  have hJ1 : ∀ e, 2 * (100 * Real.log q) ≤ g e * J e := by
    intro e
    have h : 2 * (100 * Real.log q) / g e ≤ J e := by
      rw [hJ]
      exact Nat.le_ceil _
    rw [div_le_iff₀ (hgp e)] at h
    linarith only [h]
  have hJ2 : ∀ e, (J e : ℝ) ≤ 202 * Real.log q * (1 / g e) := by
    intro e
    have h : (J e : ℝ) < 2 * (100 * Real.log q) / g e + 1 := by
      rw [hJ]
      exact Nat.ceil_lt_add_one (div_nonneg (by linarith only [hlq]) (hgp e).le)
    have h1 : 1 ≤ 1 / g e := (one_le_div (hgp e)).2 (hg1 e)
    have h2 := mul_le_mul_of_nonneg_right hlq (zero_le_one.trans h1)
    rw [div_eq_mul_one_div] at h
    linarith only [h, h1, h2]
  have hJ0 : ∀ e, J e ≤ J 0 := by
    intro e
    rw [hJ]
    exact Nat.ceil_mono (div_le_div_of_nonneg_left (by linarith only [hlq]) hg0 (hg (Nat.zero_le e)))
  -- the largest threshold
  obtain ⟨E, hEe⟩ : ∃ E, E = Nat.log 2 (n / 4) := ⟨_, rfl⟩
  have hE1 : 2 ^ E ≤ n / 4 := by
    rw [hEe]
    exact Nat.pow_log_le_self 2 (by omega)
  have hE2 : n / 4 < 2 ^ (E + 1) := by
    rw [hEe]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hE : 4 * 2 ^ E ≤ n := by omega
  have hn8 : (n : ℝ) ≤ 8 * 2 ^ E := by
    have h : n ≤ 8 * 2 ^ E := by
      rw [pow_succ] at hE2
      omega
    exact_mod_cast h
  -- the steps with this threshold
  have hu : 0 ≤ 16 * (k : ℝ) * Real.log q := mul_nonneg (by positivity) hlq0
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈16 * k * Real.log q / g E⌉₊ := ⟨_, rfl⟩
  have hM1 : 16 * k * Real.log q ≤ g E * M := by
    have h : 16 * k * Real.log q / g E ≤ M := by
      rw [hM]
      exact Nat.le_ceil _
    rw [div_le_iff₀ (hgp E)] at h
    linarith only [h]
  have hM2 : (M : ℝ) ≤ 16 * k * Real.log q / g 0 + 1 := by
    have h : (M : ℝ) < 16 * k * Real.log q / g E + 1 := by
      rw [hM]
      exact Nat.ceil_lt_add_one (div_nonneg hu (hgp E).le)
    linarith only [h, div_le_div_of_nonneg_left hu hg0 (hg (Nat.zero_le E))]
  have hL : 2 * n * k * Real.log q ≤ levelExcess g J k E (levelSteps J k E + M) := by
    have h1 := levelExcess_add_ge hgp hg (J := J) (k := k) (E := E) (x := levelSteps J k E) (e := E)
      (fun i hi => le_levelAt le_rfl hi) M
    have h2 := levelExcess_nonneg (J := J) (k := k) (E := E) hgp (levelSteps J k E)
    have h3 := mul_le_mul_of_nonneg_right hM1 (by positivity : (0 : ℝ) ≤ 2 ^ E)
    have h4 := mul_le_mul_of_nonneg_right hn8 (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg k)) hlq0)
    linarith only [h1, h2, h3, h4]
  -- the count
  have hcount : levelSteps J k E + M + J 0 * k ≤ N := by
    have h1 : ((levelSteps J k E : ℕ) : ℝ) ≤ J 0 * k + ∑ i ∈ range E, (J i : ℝ) := by
      exact_mod_cast levelSteps_le (k := k) hJ0 E
    have h2 : ∑ i ∈ range E, (J i : ℝ) ≤ 202 * Real.log q * S := by
      refine (sum_le_sum fun i _ => hJ2 i).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hS E hE) (by linarith only [hlq0])
    have h3 := mul_le_mul_of_nonneg_right (hJ2 0) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have h4 : 1 ≤ k / g 0 := (one_le_div hg0).2 ((hg1 0).trans hk1)
    have h5 := mul_le_mul_of_nonneg_right hlq (zero_le_one.trans h4)
    have h6 := mul_nonneg hlq0 (zero_le_one.trans h4)
    have h7 := mul_nonneg hlq0 hS0
    have e1 : 202 * Real.log q * (1 / g 0) * k = 202 * (Real.log q * (k / g 0)) := by ring
    have e2 : 16 * k * Real.log q / g 0 = 16 * (Real.log q * (k / g 0)) := by ring
    rw [e1] at h3
    rw [e2] at hM2
    have h8 : ((levelSteps J k E + M + J 0 * k : ℕ) : ℝ) ≤ N := by
      push_cast
      linarith only [h1, h2, h3, h4, h5, h6, h7, hM2, hN]
    exact_mod_cast h8
  have h := hsN_partCE_le_of_levels hq (by omega) hkn hm hgp hg hψ hΨ hgain hE hJ1 hJ0 hL t ht α Y hY N le_rfl P hP
  have e : levelSteps J k E + M + J 0 * t - N = 0 := by
    have h1 := Nat.mul_le_mul_left (J 0) ht
    omega
  rw [e, levelExcess_zero, add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hsN_nonneg _))
  have h1 : 100 * Real.log q * t ≤ 100 * Real.log q * k :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by linarith only [hlq0])
  linarith only [h1]

/-- **The recursion in the number of copies, with a single gain `g`.** For `k⁸ ≤ qⁿ` and `2 k² ≤ q^m`,
`N ≥ 1000 log(q) (k + log n) / g` steps bring the squared norm after the twirls of the blocks of any partition `P` to at
most `exp (100 log(q) k + ψ N P)` times the squared norm after the global twirl, for every number `t ≤ k` of copies. -/
theorem start_of_capGain (hq : 2 ≤ q) {k m N : ℕ} {g : ℝ} {ψ : ℕ → List (Finset (Fin n)) → ℝ} {Ψ : ℕ → CopyMaps n q}
    (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k ^ 8 ≤ q ^ n) (hm : 2 * k ^ 2 ≤ q ^ m) (hg : 0 < g) (hg1 : g ≤ 1)
    (hψ : ∀ j P, ValidP P → 0 ≤ ψ j P) (hΨ : ∀ j, DropChan (Ψ j))
    (hgain : ∀ j < N, CapGain m g (ψ j) (ψ (j + 1)) (Ψ j) (Ψ (j + 1)))
    (hN : 1000 * Real.log q * ((k + Real.log n) / g) ≤ N) {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) {P : List (Finset (Fin n))}
    (hP : ValidP P) :
    hsN (partCE t α P (Ψ N t α Y)) ≤ Real.exp (100 * Real.log q * k + ψ N P) * hsN (haarCE t 0 α Y) := by
  have hlq := log_natCast_ge hq
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  refine start_of_levelGain (g := fun _ => g) (S := 2 * Real.log n / g) hq hn hk hkn hm hg monotone_const
    (fun _ => hg1) (by positivity) (fun E hE => ?_) hψ hΨ (fun j hj => (hgain j hj).levelGain hg.le) ?_ ht α hY hP
  · have h2 : ((2 : ℝ) ^ E) ≤ n := by
      have h : 2 ^ E ≤ n := by omega
      exact_mod_cast h
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 := mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2)
      (Nat.cast_nonneg E : (0 : ℝ) ≤ E)
    rw [sum_const, card_range, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith only [h3, h4]) hg.le
  · refine le_trans ?_ hN
    have h1 : 0 ≤ Real.log q * (k / g) := mul_nonneg (by linarith only [hlq]) (by positivity)
    have e1 : 500 * Real.log q * (k / g + 2 * Real.log n / g) =
        500 * (Real.log q * (k / g)) + 1000 * (Real.log q * (Real.log n / g)) := by ring
    have e2 : 1000 * Real.log q * ((k + Real.log n) / g) =
        1000 * (Real.log q * (k / g)) + 1000 * (Real.log q * (Real.log n / g)) := by ring
    rw [e1, e2]
    linarith only [h1]

end StrongKDesign

end
