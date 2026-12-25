import RqcLean.Pauli.AnticommutationGraph

/-!
# Four qubits: weights of the entries

An integer function `m` on the 16 basis states of four qubits has the 16 Fourier coefficients
`freq m p = ∑ x, m x (-1) ^ (p · x)`. For the weight `m` of an entry of an operator on `t` copies, `freq m p` is the
eigenvalue of the infinitesimal action of the string `Z ^ p` on this entry.

* `quadrant_le`: for distinct nonzero `P, Q`, eight times `max |a_P| |a_Q| + max |a_P| |a_{P+Q}| + max |a_Q| |a_{P+Q}|`
  is at most `∑ a, ∑ b, |m a - m b|`;
* `parseval_freq`, `sixteen_mul_abs_freq_le`, `freq_sq_le`: the sum of squares and the bounds from one coefficient;
* `ZPattern C z`: the properties of the numbers `z p = |freq m p| / 8` for an entry of a vector that is fixed by the
  Clifford group and has the Casimir eigenvalue `4 C` (`zPattern_of_weight`);
* `ZPattern.admType`: the possible values of `k = #{p | z p ≠ 0}`, `u = ∑ z p ^ 2`, `v₄ = ∑ z p ^ 4` for small `C`.
-/

open Rqc.PauliLabel Finset

noncomputable section

namespace PathGap.Qubit

/-- The group `(ℤ/2)⁴`, for the basis states of four qubits and for the strings `Z ^ p`. -/
abbrev Bits := Fin 4 → ZMod 2

/-- The character `(-1) ^ (p · x)`. -/
def chi (p x : Bits) : ℝ := sgn (∑ i, p i * x i)

theorem chi_comm (p x : Bits) : chi p x = chi x p := by simp only [chi, mul_comm]

theorem chi_add_right (p x y : Bits) : chi p (x + y) = chi p x * chi p y := by
  simp only [chi, ← sgn_add, ← sum_add_distrib, Pi.add_apply, mul_add]

theorem chi_add_left (p q x : Bits) : chi (p + q) x = chi p x * chi q x := by
  rw [chi_comm, chi_add_right, chi_comm x, chi_comm x]

@[simp] theorem chi_zero_left (x : Bits) : chi 0 x = 1 := by simp [chi]

theorem chi_cases (p x : Bits) : chi p x = 1 ∨ chi p x = -1 := by
  unfold chi sgn; split_ifs <;> simp

theorem abs_chi (p x : Bits) : |chi p x| = 1 := by rcases chi_cases p x with h | h <;> simp [h]

theorem exists_chi_eq_neg {p : Bits} (hp : p ≠ 0) : ∃ h, chi p h = -1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
  refine ⟨Pi.single i 1, ?_⟩
  have h1 : p i = 1 := (zmod_two_cases (p i)).resolve_left hi
  simp [chi, Pi.single_apply, h1, sgn]

theorem sum_chi {p : Bits} (hp : p ≠ 0) : ∑ x, chi p x = 0 := by
  obtain ⟨h, hh⟩ := exists_chi_eq_neg hp
  have h1 := Equiv.sum_comp (Equiv.addRight h) (chi p)
  simp only [Equiv.coe_addRight, chi_add_right, hh, mul_neg, mul_one, sum_neg_distrib] at h1
  linarith

theorem bits_add_self (x : Bits) : x + x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero _

theorem card_bits : Fintype.card Bits = 16 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num

theorem sum_chi_add (x y : Bits) : ∑ p, chi p x * chi p y = if x = y then 16 else 0 := by
  simp only [← chi_add_right, chi_comm _ (x + y)]
  split_ifs with h
  · subst h; simp [bits_add_self]
  · refine sum_chi fun h0 => h ?_
    have : x + y + y = y := by rw [h0, zero_add]
    rwa [add_assoc, bits_add_self, add_zero] at this

/-- The Fourier coefficient `∑ x, m x (-1) ^ (p · x)`. -/
def freq (m : Bits → ℤ) (p : Bits) : ℝ := ∑ x, (m x : ℝ) * chi p x

theorem parseval_freq (m : Bits → ℤ) : ∑ p, freq m p ^ 2 = 16 * ∑ x, (m x : ℝ) ^ 2 := by
  have h1 : ∀ p, freq m p ^ 2 = ∑ x, ∑ y, (m x : ℝ) * m y * (chi p x * chi p y) := fun p => by
    rw [freq, sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [h1]
  rw [sum_comm]
  simp only [sum_comm (s := (univ : Finset Bits)) (t := univ) (f := fun p y => _ * _ * (chi p _ * chi p y)),
    ← mul_sum, sum_chi_add, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem sum_freq (m : Bits → ℤ) : ∑ p, freq m p = 16 * m 0 := by
  simp only [freq]
  rw [sum_comm]
  have h1 : ∀ x : Bits, ∑ p, chi p x = if x = 0 then 16 else 0 := fun x => by
    have := sum_chi_add x 0
    simpa [chi_comm _ (0 : Bits)] using this
  simp only [← mul_sum, h1, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

theorem freq_sq_le (m : Bits → ℤ) (p : Bits) : freq m p ^ 2 ≤ 16 * ∑ x, (m x : ℝ) ^ 2 := by
  rw [← parseval_freq]
  exact single_le_sum (f := fun p => freq m p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p)

theorem sum_abs_sub_eq (m : Bits → ℤ) :
    ∑ a, ∑ b, |(m a : ℝ) - m b| = ∑ h, ∑ a, |(m a : ℝ) - m (a + h)| := by
  rw [sum_comm (s := (univ : Finset Bits)) (t := univ) (f := fun h a => |(m a : ℝ) - m (a + h)|)]
  exact sum_congr rfl fun a _ => (Equiv.sum_comp (Equiv.addLeft a) fun b => |(m a : ℝ) - m b|).symm

theorem two_mul_abs_freq_le (m : Bits → ℤ) {p h : Bits} (hh : chi p h = -1) :
    2 * |freq m p| ≤ ∑ a, |(m a : ℝ) - m (a + h)| := by
  have h1 : ∑ a, chi p a * (m (a + h) : ℝ) = -freq m p := by
    have := Equiv.sum_comp (Equiv.addRight h) fun a => chi p (a + h) * (m a : ℝ)
    simp only [Equiv.coe_addRight, add_assoc, bits_add_self, add_zero] at this
    rw [this, freq, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by rw [chi_add_right, hh]; ring
  have h2 : ∑ a, chi p a * ((m a : ℝ) - m (a + h)) = 2 * freq m p := by
    simp only [mul_sub, sum_sub_distrib, h1]
    rw [sub_neg_eq_add, two_mul, freq]
    congr 1
    exact sum_congr rfl fun a _ => mul_comm _ _
  calc 2 * |freq m p| = |∑ a, chi p a * ((m a : ℝ) - m (a + h))| := by rw [h2, abs_mul, abs_two]
    _ ≤ ∑ a, |chi p a * ((m a : ℝ) - m (a + h))| := abs_sum_le_sum_abs _ _
    _ = _ := sum_congr rfl fun a _ => by rw [abs_mul, abs_chi, one_mul]

theorem sixteen_mul_abs_freq_le (m : Bits → ℤ) {p : Bits} (hp : p ≠ 0) :
    16 * |freq m p| ≤ ∑ a, ∑ b, |(m a : ℝ) - m b| := by
  rw [sum_abs_sub_eq]
  have h1 : ∀ h, (1 - chi p h) * |freq m p| ≤ ∑ a, |(m a : ℝ) - m (a + h)| := fun h => by
    rcases chi_cases p h with hh | hh
    · rw [hh, sub_self, zero_mul]; exact sum_nonneg fun _ _ => abs_nonneg _
    · have := two_mul_abs_freq_le m hh
      rw [hh]; linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum fun h _ => h1 h)
  rw [← sum_mul, sum_sub_distrib, sum_chi hp]
  simp

/-- For distinct nonzero `P, Q`, the spread of `m` bounds the three pairwise maxima of `|a_P|, |a_Q|, |a_{P+Q}|`. -/
theorem quadrant_le (m : Bits → ℤ) {P Q : Bits} (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P ≠ Q) :
    8 * (max |freq m P| |freq m Q| + max |freq m P| |freq m (P + Q)| + max |freq m Q| |freq m (P + Q)|) ≤
      ∑ a, ∑ b, |(m a : ℝ) - m b| := by
  rw [sum_abs_sub_eq]
  set M₁ := max |freq m P| |freq m Q|
  set M₂ := max |freq m P| |freq m (P + Q)|
  set M₃ := max |freq m Q| |freq m (P + Q)|
  have h0 : P + Q ≠ 0 := fun h0 => hPQ (by
    have : P + Q + Q = Q := by rw [h0, zero_add]
    rwa [add_assoc, bits_add_self, add_zero] at this)
  have hmax : ∀ {p q h : Bits}, chi p h = -1 → chi q h = -1 →
      2 * max |freq m p| |freq m q| ≤ ∑ a, |(m a : ℝ) - m (a + h)| := fun hp hq => by
    rcases max_choice |freq m _| |freq m _| with h | h <;> rw [h]
    · exact two_mul_abs_freq_le m hp
    · exact two_mul_abs_freq_le m hq
  have h1 : ∀ h, (1 - chi P h - chi Q h + chi (P + Q) h) / 2 * M₁ + (1 - chi P h + chi Q h - chi (P + Q) h) / 2 * M₂ +
      (1 + chi P h - chi Q h - chi (P + Q) h) / 2 * M₃ ≤ ∑ a, |(m a : ℝ) - m (a + h)| := fun h => by
    have e := chi_add_left P Q h
    rcases chi_cases P h with hp | hp <;> rcases chi_cases Q h with hq | hq <;> rw [hp, hq] at e
    · rw [hp, hq, e]
      refine le_trans (le_of_eq (by ring)) (sum_nonneg fun _ _ => abs_nonneg _ : (0 : ℝ) ≤ _)
    · refine le_trans (le_of_eq ?_) (hmax hq (e.trans (by norm_num)))
      rw [hp, hq, e]; ring
    · refine le_trans (le_of_eq ?_) (hmax hp (e.trans (by norm_num)))
      rw [hp, hq, e]; ring
    · refine le_trans (le_of_eq ?_) (hmax hp hq)
      rw [hp, hq, e]; ring
  refine le_trans (le_of_eq ?_) (sum_le_sum fun h _ => h1 h)
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, sum_chi hP, sum_chi hQ, sum_chi h0]
  simp
  ring

/-! ## The numbers `z p = |freq m p| / 8` -/

/-- The properties of the numbers `z p = |a_p| / 8` of an entry of a Clifford-fixed vector with Casimir eigenvalue
`4 C`. -/
structure ZPattern (C : ℝ) (z : Bits → ℕ) : Prop where
  zero : z 0 = 0
  even : Even (∑ p, z p)
  quad : ∀ P Q, P ≠ 0 → Q ≠ 0 → P ≠ Q →
    ((∑ p, z p ^ 2 : ℕ) : ℝ) + 8 * ((max (z P) (z Q) + max (z P) (z (P + Q)) + max (z Q) (z (P + Q)) : ℕ) : ℝ) ≤ C

theorem zPattern_of_weight {C : ℝ} {m : Bits → ℤ} (hm : ∑ x, m x = 0)
    (hC : ∑ a, (m a : ℝ) ^ 2 + (∑ a, ∑ b, |(m a : ℝ) - m b|) / 2 ≤ 4 * C) {w : Bits → ℤ}
    (hw : ∀ p, freq m p = 8 * w p) : ZPattern C fun p => (w p).natAbs := by
  have habs : ∀ p, |freq m p| = 8 * ((w p).natAbs : ℝ) := fun p => by
    rw [hw, abs_mul, Nat.cast_natAbs, Int.cast_abs]; norm_num
  have h0 : w 0 = 0 := by
    have h1 : freq m 0 = 0 := by
      simp only [freq, chi_zero_left, mul_one]; exact_mod_cast hm
    rw [hw] at h1
    have : (w 0 : ℝ) = 0 := by linarith
    exact_mod_cast this
  have hsum : ∑ p, w p = 2 * m 0 := by
    have h1 := sum_freq m
    simp only [hw, ← mul_sum] at h1
    have h2 : (∑ p, (w p : ℝ)) = 2 * m 0 := by linarith
    exact_mod_cast h2
  refine ⟨by simp [h0], ?_, fun P Q hP hQ hPQ => ?_⟩
  · have h1 : ∀ p, ((w p).natAbs : ZMod 2) = (w p : ZMod 2) := fun p => by
      rcases Int.natAbs_eq (w p) with h | h
      · conv_rhs => rw [h]
        simp
      · conv_rhs => rw [h]
        simp
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum, sum_congr rfl fun p _ => h1 p, ← Int.cast_sum, hsum]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · have h1 := quadrant_le m hP hQ hPQ
    have h2 := parseval_freq m
    have h3 : ∀ p, freq m p ^ 2 = 64 * ((w p).natAbs : ℝ) ^ 2 := fun p => by rw [← sq_abs, habs]; ring
    simp only [h3, ← mul_sum] at h2
    simp only [habs, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)] at h1
    push_cast
    linarith

/-- The values of `(k, u, v₄)` for `C ≤ 45`. -/
def IsLowType (k u v₄ : ℕ) : Prop := (k = 1 ∧ u = 4 ∧ v₄ = 16) ∨ (Even k ∧ k ≤ 14 ∧ u = k ∧ v₄ = k)

/-- The additional values of `(k, u, v₄)` for `C ≤ 50`. -/
def IsMidType (k u v₄ : ℕ) : Prop :=
  (k = 2 ∧ u = 8 ∧ v₄ = 32) ∨ (k = 3 ∧ u = 6 ∧ v₄ = 18) ∨ (k = 4 ∧ u = 10 ∧ v₄ = 34) ∨ (k = 5 ∧ u = 8 ∧ v₄ = 20) ∨
    (k = 7 ∧ u = 10 ∧ v₄ = 22)

/-- The restrictions on the numbers `k = #{p | z p ≠ 0}`, `u = ∑ z p ^ 2`, `v₄ = ∑ z p ^ 4`. -/
structure AdmType (C : ℝ) (k u v₄ : ℕ) : Prop where
  zero : k = 0 → u = 0
  le : k ≤ u
  low : u ≠ 0 → 26 ≤ C
  lt_28 : C < 28 → (k = 0 ∨ k = 2) ∧ u = k
  lt_36 : C < 36 → Even k ∧ u = k
  lt_80 : C < 80 → k = 1 → u = 4
  le_45 : C ≤ 45 → IsLowType k u v₄
  le_50 : C ≤ 50 → IsLowType k u v₄ ∨ IsMidType k u v₄

namespace ZPattern

variable {C : ℝ} {z : Bits → ℕ}

theorem quad' (h : ZPattern C z) {P Q : Bits} (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P ≠ Q) {a b : ℕ} (ha : a ≤ z P)
    (hb : b ≤ z Q) : ((∑ p, z p ^ 2 : ℕ) : ℝ) + 8 * (2 * a + b) ≤ C := by
  refine le_trans ?_ (h.quad P Q hP hQ hPQ)
  have h1 : 2 * a + b ≤ max (z P) (z Q) + max (z P) (z (P + Q)) + max (z Q) (z (P + Q)) := by
    have := le_max_left (z P) (z Q)
    have := le_max_left (z P) (z (P + Q))
    have := le_max_left (z Q) (z (P + Q))
    omega
  have h2 : ((2 * a + b : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h1
  push_cast at h2 ⊢
  linarith

theorem ne_zero (h : ZPattern C z) {P : Bits} (hP : z P ≠ 0) : P ≠ 0 := fun h0 => hP (h0 ▸ h.zero)

theorem exists_other {P : Bits} : ∃ Q : Bits, Q ≠ 0 ∧ P ≠ Q := by
  revert P; decide

theorem add_sq_le {P Q : Bits} (hPQ : P ≠ Q) : z P ^ 2 + z Q ^ 2 ≤ ∑ p, z p ^ 2 := by
  rw [← sum_pair hPQ (f := fun p => z p ^ 2)]
  exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- If all `z p ≤ 2`, the sums are determined by the numbers of ones and of twos. -/
theorem exists_counts (hz : ∀ p, z p ≤ 2) : ∃ N₁ N₂ : ℕ, (univ.filter fun p => z p ≠ 0).card = N₁ + N₂ ∧
    ∑ p, z p = N₁ + 2 * N₂ ∧ ∑ p, z p ^ 2 = N₁ + 4 * N₂ ∧ ∑ p, z p ^ 4 = N₁ + 16 * N₂ ∧ ∀ P, z P = 2 → 1 ≤ N₂ := by
  have key : ∀ x : ℕ, x ≤ 2 → (if x ≠ 0 then 1 else 0) = (if x = 1 then 1 else 0) + (if x = 2 then 1 else 0) ∧
      x = (if x = 1 then 1 else 0) + 2 * (if x = 2 then 1 else 0) ∧
      x ^ 2 = (if x = 1 then 1 else 0) + 4 * (if x = 2 then 1 else 0) ∧
      x ^ 4 = (if x = 1 then 1 else 0) + 16 * (if x = 2 then 1 else 0) := by
    intro x hx; interval_cases x <;> decide
  refine ⟨∑ p, if z p = 1 then 1 else 0, ∑ p, if z p = 2 then 1 else 0, ?_, ?_, ?_, ?_, fun P hP => ?_⟩
  · rw [card_filter, ← sum_add_distrib]; exact sum_congr rfl fun p _ => (key _ (hz p)).1
  · rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun p _ => (key _ (hz p)).2.1
  · rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun p _ => (key _ (hz p)).2.2.1
  · rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun p _ => (key _ (hz p)).2.2.2
  · have h3 := single_le_sum (f := fun p => if z p = 2 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ P)
    simpa [hP] using h3

/-- The possible values of `(k, u, v₄)`. -/
theorem admType (h : ZPattern C z) :
    AdmType C (univ.filter fun p => z p ≠ 0).card (∑ p, z p ^ 2) (∑ p, z p ^ 4) := by
  set S := univ.filter fun p => z p ≠ 0 with hS
  have hk : S.card = ∑ p, if z p ≠ 0 then 1 else 0 := by rw [hS, card_filter]
  have hz : S.card = 0 → ∑ p, z p ^ 2 = 0 := fun h0 => by
    rw [card_eq_zero, hS, filter_eq_empty_iff] at h0
    exact sum_eq_zero fun p _ => by simpa using h0 (mem_univ p)
  have hle : S.card ≤ ∑ p, z p ^ 2 := by
    rw [hk]; refine sum_le_sum fun p _ => ?_
    split_ifs with h1
    · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ h1)
    · exact Nat.zero_le _
  have hcard : S.card ≤ 15 := by
    have h1 : S ⊆ univ.erase 0 := fun p hp => mem_erase.mpr ⟨h.ne_zero (mem_filter.mp hp).2, mem_univ _⟩
    have h2 := card_le_card h1
    rwa [card_erase_of_mem (mem_univ _), card_univ, card_bits] at h2
  have two : 2 ≤ S.card → ∀ P, ∃ Q, z Q ≠ 0 ∧ P ≠ Q := fun h2 P => by
    obtain ⟨Q, hQ, hne⟩ := exists_mem_ne (by omega : 1 < S.card) P
    exact ⟨Q, (mem_filter.mp hQ).2, hne.symm⟩
  by_cases hone : ∀ p, z p ≤ 1
  · have e1 : ∀ p, z p = if z p ≠ 0 then 1 else 0 := fun p => by have := hone p; split_ifs <;> omega
    have e2 : ∑ p, z p ^ 2 = S.card := by
      rw [hk]; refine sum_congr rfl fun p _ => ?_
      have := hone p; interval_cases z p <;> rfl
    have e4 : ∑ p, z p ^ 4 = S.card := by
      rw [hk]; refine sum_congr rfl fun p _ => ?_
      have := hone p; interval_cases z p <;> rfl
    have hev : Even S.card := by rw [hk, ← sum_congr rfl fun p _ => e1 p]; exact h.even
    have hC : S.card ≠ 0 → (S.card : ℝ) + 24 ≤ C := fun h0 => by
      have h2 : 2 ≤ S.card := by obtain ⟨r, hr⟩ := hev; omega
      obtain ⟨P, hP⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      have hP := (mem_filter.mp hP).2
      obtain ⟨Q, hQ, hne⟩ := two h2 P
      have := h.quad' (h.ne_zero hP) (h.ne_zero hQ) hne (a := 1) (b := 1) (Nat.one_le_iff_ne_zero.mpr hP)
        (Nat.one_le_iff_ne_zero.mpr hQ)
      rw [e2] at this; push_cast at this; linarith
    have hlow : IsLowType S.card S.card S.card := Or.inr ⟨hev, by obtain ⟨r, hr⟩ := hev; omega, rfl, rfl⟩
    rw [e2, e4]
    refine ⟨id, le_rfl, fun h0 => ?_, fun hlt => ⟨?_, rfl⟩, fun _ => ⟨hev, rfl⟩, fun _ h1 => ?_, fun _ => hlow,
      fun _ => Or.inl hlow⟩
    · have h1 := hC h0
      have h2 : (2 : ℝ) ≤ S.card := by
        have : 2 ≤ S.card := by obtain ⟨r, hr⟩ := hev; omega
        exact_mod_cast this
      linarith
    · by_contra hne
      have h1 := hC (fun h0 => hne (Or.inl h0))
      have h2 : (4 : ℝ) ≤ S.card := by
        have : 4 ≤ S.card := by obtain ⟨r, hr⟩ := hev; omega
        exact_mod_cast this
      linarith
    · rw [h1] at hev; exact absurd hev (by decide)
  · push Not at hone
    obtain ⟨P, hP⟩ := hone
    have hP0 : P ≠ 0 := h.ne_zero (by omega)
    obtain ⟨Q₀, hQ₀, hne₀⟩ := exists_other (P := P)
    have hbig : ∀ a, a ≤ z P → ((a ^ 2 : ℕ) : ℝ) + 16 * a ≤ C := fun a ha => by
      have h1 := h.quad' hP0 hQ₀ hne₀ ha (Nat.zero_le _)
      have h2 : a ^ 2 ≤ ∑ p, z p ^ 2 := by
        have := add_sq_le (z := z) hne₀
        have := Nat.pow_le_pow_left ha 2
        omega
      have h3 : ((a ^ 2 : ℕ) : ℝ) ≤ ((∑ p, z p ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h2
      push_cast at h1 h3 ⊢; linarith
    have h36 : 36 ≤ C := by have := hbig 2 (by omega); norm_num at this; exact this
    have hSpos : 1 ≤ S.card := card_pos.mpr ⟨P, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    -- one nonzero value
    have hk1 : C < 80 → S.card = 1 → ∑ p, z p ^ 2 = 4 ∧ ∑ p, z p ^ 4 = 16 := fun hC h1 => by
      obtain ⟨P', hP'⟩ := card_eq_one.mp h1
      have hz0 : ∀ p, p ≠ P → z p = 0 := fun p hp => by
        by_contra hne
        have h2 : p ∈ S := mem_filter.mpr ⟨mem_univ _, hne⟩
        have h3 : P ∈ S := mem_filter.mpr ⟨mem_univ _, by omega⟩
        rw [hP', mem_singleton] at h2 h3
        exact hp (h2.trans h3.symm)
      have hev := h.even
      rw [sum_eq_single P (fun p _ hp => hz0 p hp) (by simp)] at hev
      have h4 : z P < 4 := by
        by_contra hge
        have := hbig 4 (by omega); norm_num at this; linarith
      have h2 : z P = 2 := by obtain ⟨r, hr⟩ := hev; omega
      rw [sum_eq_single P (fun p _ hp => by rw [hz0 p hp]; rfl) (by simp),
        sum_eq_single P (fun p _ hp => by rw [hz0 p hp]; rfl) (by simp), h2]
      exact ⟨rfl, rfl⟩
    -- all values are at most two
    have hk2 : C ≤ 50 → 2 ≤ S.card → IsMidType S.card (∑ p, z p ^ 2) (∑ p, z p ^ 4) ∧
        ¬ C ≤ 45 := fun hC h2 => by
      have hle2 : ∀ p, z p ≤ 2 := fun p => by
        by_contra hge
        obtain ⟨Q, hQ, hne⟩ := exists_other (P := p)
        have h1 := h.quad' (h.ne_zero (by omega : z p ≠ 0)) hQ hne (a := 3) (by omega) (Nat.zero_le _)
        have h3 : 9 ≤ ∑ p, z p ^ 2 := by
          have := add_sq_le (z := z) hne
          have := Nat.pow_le_pow_left (by omega : 3 ≤ z p) 2
          omega
        have h4 : ((9 : ℕ) : ℝ) ≤ ((∑ p, z p ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h3
        push_cast at h1 h4; linarith
      obtain ⟨Q, hQ, hne⟩ := two h2 P
      have hu := h.quad' hP0 (h.ne_zero hQ) hne (a := 2) (b := 1) (by omega) (Nat.one_le_iff_ne_zero.mpr hQ)
      obtain ⟨N₁, N₂, a0, a1, a2, a4, hN₂⟩ := exists_counts hle2
      have hN₂pos : 1 ≤ N₂ := hN₂ P (le_antisymm (hle2 P) hP)
      have hev := h.even
      rw [a1] at hev
      rw [a2] at hu
      rw [a0, a2, a4]
      rw [a0] at h2
      have hu' : ∀ n : ℕ, C ≤ 40 + n → N₁ + 4 * N₂ ≤ n := fun n hn => by
        have : ((N₁ + 4 * N₂ : ℕ) : ℝ) ≤ n := by push_cast at hu ⊢; linarith
        exact_mod_cast this
      obtain ⟨r, hr⟩ := hev
      refine ⟨?_, fun h45 => ?_⟩
      · have := hu' 10 (by norm_num; linarith)
        have hcases : (N₁ = 0 ∧ N₂ = 2) ∨ (N₁ = 2 ∧ N₂ = 1) ∨ (N₁ = 2 ∧ N₂ = 2) ∨ (N₁ = 4 ∧ N₂ = 1) ∨
            (N₁ = 6 ∧ N₂ = 1) := by omega
        unfold IsMidType
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · have := hu' 5 (by norm_num; linarith)
        omega
    refine ⟨hz, hle, fun _ => by linarith, fun h1 => absurd h1 (by linarith), fun h1 => absurd h1 (by linarith),
      fun hC h1 => (hk1 hC h1).1, fun hC => ?_, fun hC => ?_⟩
    · rcases hSpos.eq_or_lt with h1 | h1
      · exact Or.inl ⟨h1.symm, hk1 (by linarith) h1.symm⟩
      · exact absurd hC (hk2 (by linarith) h1).2
    · rcases hSpos.eq_or_lt with h1 | h1
      · exact Or.inl (Or.inl ⟨h1.symm, hk1 (by linarith) h1.symm⟩)
      · exact Or.inr (hk2 hC h1).1

end ZPattern

end PathGap.Qubit

end
