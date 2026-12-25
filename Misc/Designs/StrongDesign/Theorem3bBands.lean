import Designs.Model.TwoQueries.WindowStatement
import Misc.Designs.StrongDesign.DepthStatement

/-!
# Band counting for Theorem 3b (Steps 3 and 4 of note §4)

Note `Designs/TwoCopies/note/depth_proofs.md`, Section 4. Pure arithmetic about two sequences: `s k` (the size of the
set at the start of window `k`) and `C k` (the number of conflicts before window `k`). The hypotheses are what the event
`Good` (slope `θ`, slack `b`) and Lemma 3 give along a run in which all `R` windows start at a non-absorbed set.

## Main results (namespace `StrongDesign.Thm3b`)

* `band_card_le` (Step 3): windows whose starting size lies in `[lo, hi]` and which use at least `P` conflicts each are
  at most `1 + (hi − lo + b)/(θ P)` in number.
* `sum_U_div_f_le`: `∑_h U_h / f(U_h) ≤ 2 Σ_f` with `U_h = 2^{h−1} b`.
* `windows_le` (Step 4): `R ≤ 2 + 4b/θ + 2 H(b) + (16/θ) Σ_f`.
-/

open Finset

noncomputable section

namespace StrongDesign.Thm3b

/-- Step 3 (band count). -/
theorem band_card_le {R : ℕ} {s C : ℕ → ℕ} {θ b : ℝ} (hθ : 0 < θ)
    (hmono : ∀ k < R, C k ≤ C (k + 1))
    (hS : ∀ k l, k ≤ l → l ≤ R → θ * ((C l : ℝ) - C k) - b ≤ (s l : ℝ) - s k)
    (I : Finset ℕ) (hI : I ⊆ range R) {lo hi P : ℝ} (hP : 0 < P)
    (hband : ∀ k ∈ I, lo ≤ s k ∧ (s k : ℝ) ≤ hi) (hgap : ∀ k ∈ I, P ≤ (C (k + 1) : ℝ) - C k)
    (hw : 0 ≤ hi - lo + b) :
    (I.card : ℝ) ≤ 1 + (hi - lo + b) / (θ * P) := by
  have hθP : 0 < θ * P := mul_pos hθ hP
  by_cases hI1 : I.card ≤ 1
  · have : (I.card : ℝ) ≤ 1 := by exact_mod_cast hI1
    have : 0 ≤ (hi - lo + b) / (θ * P) := div_nonneg hw hθP.le
    linarith
  have hne : I.Nonempty := Finset.card_pos.1 (by omega)
  set k1 := I.min' hne
  set kw := I.max' hne
  have hk1 : k1 ∈ I := Finset.min'_mem I hne
  have hkw : kw ∈ I := Finset.max'_mem I hne
  have hlt : k1 < kw := Finset.min'_lt_max'_of_card I (by omega)
  have hkwR : kw < R := Finset.mem_range.1 (hI hkw)
  -- telescoping
  have htel : (C kw : ℝ) - C k1 = ∑ k ∈ Ico k1 kw, ((C (k + 1) : ℝ) - C k) := by
    have e1 := Finset.sum_range_sub (fun k => (C k : ℝ)) kw
    have e2 := Finset.sum_range_sub (fun k => (C k : ℝ)) k1
    rw [Finset.sum_Ico_eq_sub _ hlt.le, e1, e2]; ring
  have hsub : I.erase kw ⊆ Ico k1 kw := by
    intro k hk
    rw [Finset.mem_erase] at hk
    rw [Finset.mem_Ico]
    exact ⟨Finset.min'_le I k hk.2, lt_of_le_of_ne (Finset.le_max' I k hk.2) hk.1⟩
  have hsum1 : ∑ k ∈ I.erase kw, ((C (k + 1) : ℝ) - C k) ≤ ∑ k ∈ Ico k1 kw, ((C (k + 1) : ℝ) - C k) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
    have hk' := (Finset.mem_Ico.1 hk).2
    have := hmono k (by omega)
    have : (C k : ℝ) ≤ C (k + 1) := by exact_mod_cast this
    linarith
  have hsum2 : ((I.erase kw).card : ℝ) * P ≤ ∑ k ∈ I.erase kw, ((C (k + 1) : ℝ) - C k) := by
    have := Finset.card_nsmul_le_sum (I.erase kw) (fun k => ((C (k + 1) : ℝ) - C k)) P
      fun k hk => hgap k (Finset.mem_of_mem_erase hk)
    simpa [nsmul_eq_mul] using this
  have hcard : ((I.erase kw).card : ℝ) = I.card - 1 := by
    rw [Finset.card_erase_of_mem hkw]
    have : 1 ≤ I.card := by omega
    push_cast [this]; ring
  have hs := hS k1 kw hlt.le hkwR.le
  have hb1 := (hband k1 hk1).1
  have hb2 := (hband kw hkw).2
  have key : θ * ((I.card - 1) * P) ≤ hi - lo + b := by
    have h1 : (I.card - 1) * P ≤ (C kw : ℝ) - C k1 := by rw [← hcard]; linarith
    nlinarith
  have : ((I.card : ℝ) - 1) ≤ (hi - lo + b) / (θ * P) := by
    rw [le_div_iff₀ hθP]; linarith
  linarith

/-- Every `t ≥ b` lies in a dyadic band `[2^{h−1} b, 2^h b)` with `h ≥ 1`. -/
theorem exists_band {t b : ℕ} (hb : 1 ≤ b) (ht : b ≤ t) :
    ∃ h, 1 ≤ h ∧ 2 ^ (h - 1) * b ≤ t ∧ t < 2 * (2 ^ (h - 1) * b) := by
  have hq : t / b ≠ 0 := (Nat.div_pos ht (by omega)).ne'
  refine ⟨Nat.log 2 (t / b) + 1, by omega, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel]
    calc 2 ^ Nat.log 2 (t / b) * b ≤ t / b * b := Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hq)
      _ ≤ t := Nat.div_mul_le_self t b
  · simp only [Nat.add_sub_cancel]
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t / b)
    rw [pow_succ] at h1
    have h2 : t < (t / b + 1) * b := by
      have := Nat.div_add_mod t b
      have := Nat.mod_lt t (show b > 0 by omega)
      nlinarith
    calc t < (t / b + 1) * b := h2
      _ ≤ 2 ^ Nat.log 2 (t / b) * 2 * b := Nat.mul_le_mul_right _ h1
      _ = 2 * (2 ^ Nat.log 2 (t / b) * b) := by ring

/-- The index set of the dyadic bands: `#Hset = H(b)`. -/
def hset (n b : ℕ) : Finset ℕ := (Icc 1 n).filter fun h => 2 ^ (h - 1) * b ≤ n / 2

theorem card_hset (n b : ℕ) : (hset n b).card = bandCount n b := rfl

theorem sigmaF_nonneg {n : ℕ} {f : ℕ → ℝ} (hf : AdmissibleF n f) : 0 ≤ sigmaF n f := by
  unfold sigmaF
  refine Finset.sum_nonneg fun s hs => ?_
  rw [Finset.mem_Icc] at hs
  have := hf.1 s hs.1 hs.2
  exact div_nonneg zero_le_one (by linarith)

theorem two_pow_le_of_lt {h h' : ℕ} (hh : 1 ≤ h) (hlt : h < h') : 2 * 2 ^ (h - 1) ≤ 2 ^ (h' - 1) := by
  have : 2 * 2 ^ (h - 1) = 2 ^ h := by rw [← pow_succ']; congr 1; omega
  rw [this]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `∑_h U_h / f(U_h) ≤ 2 Σ_f`. -/
theorem sum_U_div_f_le {n b : ℕ} {f : ℕ → ℝ} (hf : AdmissibleF n f) (hb : 1 ≤ b) :
    ∑ h ∈ hset n b, ((2 ^ (h - 1) * b : ℕ) : ℝ) / f (2 ^ (h - 1) * b) ≤ 2 * sigmaF n f := by
  set U : ℕ → ℕ := fun h => 2 ^ (h - 1) * b with hU
  have hU1 : ∀ h, 1 ≤ U h := fun h => Nat.one_le_iff_ne_zero.2 (by positivity)
  have hmemH : ∀ h ∈ hset n b, U h ≤ n / 2 := fun h hh => (Finset.mem_filter.1 hh).2
  -- each term
  have hterm : ∀ h ∈ hset n b, (U h : ℝ) / f (U h) ≤ 2 * ∑ s ∈ Ioc (U h / 2) (U h), 1 / f s := by
    intro h hh
    have hfU : 1 ≤ f (U h) := hf.1 _ (hU1 h) (hmemH h hh)
    have hle : ∀ s ∈ Ioc (U h / 2) (U h), 1 / f (U h) ≤ 1 / f s := by
      intro s hs
      rw [Finset.mem_Ioc] at hs
      have h1 : 1 ≤ s := by omega
      have hfs : 1 ≤ f s := hf.1 s h1 (le_trans hs.2 (hmemH h hh))
      exact one_div_le_one_div_of_le (by linarith) (hf.2 s (U h) h1 hs.2 (hmemH h hh))
    have hc := Finset.card_nsmul_le_sum _ _ _ hle
    rw [nsmul_eq_mul, Nat.card_Ioc] at hc
    have hcard : (U h : ℝ) ≤ 2 * ((U h - U h / 2 : ℕ) : ℝ) := by
      have : U h ≤ 2 * (U h - U h / 2) := by omega
      exact_mod_cast this
    have hpos : 0 < f (U h) := by linarith
    calc (U h : ℝ) / f (U h) = (U h : ℝ) * (1 / f (U h)) := by ring
      _ ≤ 2 * ((U h - U h / 2 : ℕ) : ℝ) * (1 / f (U h)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 2 * ∑ s ∈ Ioc (U h / 2) (U h), 1 / f s := by rw [mul_assoc]; linarith
  have hdisj : (↑(hset n b) : Set ℕ).PairwiseDisjoint fun h => Ioc (U h / 2) (U h) := by
    intro h hh h' hh' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_Ioc] at hs hs'
    have h1 : 1 ≤ h := (Finset.mem_Icc.1 (Finset.mem_filter.1 hh).1).1
    have h1' : 1 ≤ h' := (Finset.mem_Icc.1 (Finset.mem_filter.1 hh').1).1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.mul_le_mul_right b (two_pow_le_of_lt h1 hlt)
      simp only [hU] at hs hs'
      have : 2 * (2 ^ (h - 1) * b) ≤ 2 ^ (h' - 1) * b := by linarith
      omega
    · have := Nat.mul_le_mul_right b (two_pow_le_of_lt h1' hlt)
      simp only [hU] at hs hs'
      have : 2 * (2 ^ (h' - 1) * b) ≤ 2 ^ (h - 1) * b := by linarith
      omega
  have hsubset : (hset n b).biUnion (fun h => Ioc (U h / 2) (U h)) ⊆ Icc 1 (n / 2) := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨h, hh, hs⟩ := hs
    rw [Finset.mem_Ioc] at hs
    rw [Finset.mem_Icc]
    exact ⟨by omega, le_trans hs.2 (hmemH h hh)⟩
  calc ∑ h ∈ hset n b, ((2 ^ (h - 1) * b : ℕ) : ℝ) / f (2 ^ (h - 1) * b)
      = ∑ h ∈ hset n b, (U h : ℝ) / f (U h) := rfl
    _ ≤ ∑ h ∈ hset n b, 2 * ∑ s ∈ Ioc (U h / 2) (U h), 1 / f s := Finset.sum_le_sum hterm
    _ = 2 * ∑ s ∈ (hset n b).biUnion (fun h => Ioc (U h / 2) (U h)), 1 / f s := by
        rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    _ ≤ 2 * sigmaF n f := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubset fun s hs _ => ?_)
          (by norm_num)
        rw [Finset.mem_Icc] at hs
        have := hf.1 s hs.1 hs.2
        exact div_nonneg zero_le_one (by linarith)

/-- Step 4: if all `R` windows start at a non-absorbed set, then `R ≤ 2 + 4b/θ + 2 H(b) + (16/θ) Σ_f`. -/
theorem windows_le {n R b : ℕ} {f : ℕ → ℝ} (hf : AdmissibleF n f) {s C : ℕ → ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hb : 1 ≤ b)
    (halive : ∀ k < R, 1 ≤ s k ∧ s k + 1 ≤ n)
    (hmono : ∀ k < R, C k ≤ C (k + 1))
    (hgap1 : ∀ k < R, (1 : ℝ) ≤ (C (k + 1) : ℝ) - C k)
    (hgapf : ∀ k < R, f (min (s k) (n - s k)) / 2 ≤ (C (k + 1) : ℝ) - C k)
    (hS : ∀ k l, k ≤ l → l ≤ R → θ * ((C l : ℝ) - C k) - b ≤ (s l : ℝ) - s k) :
    (R : ℝ) ≤ 2 + 4 * b / θ + 2 * bandCount n b + 16 / θ * sigmaF n f := by
  set U : ℕ → ℕ := fun h => 2 ^ (h - 1) * b with hU
  set A := (range R).filter fun k => s k < b
  set A' := (range R).filter fun k => n < s k + b
  set Bd : ℕ → Finset ℕ := fun h => (range R).filter fun k => U h ≤ s k ∧ s k < 2 * U h ∧ s k ≤ n / 2
  set Bm : ℕ → Finset ℕ := fun h =>
    (range R).filter fun k => U h ≤ n - s k ∧ n - s k < 2 * U h ∧ n - s k ≤ n / 2
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  -- cover
  have hcover : range R ⊆ A ∪ A' ∪ (hset n b).biUnion fun h => Bd h ∪ Bm h := by
    intro k hk
    have hkR := Finset.mem_range.1 hk
    obtain ⟨hs1, hs2⟩ := halive k hkR
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, A, A', Bd, Bm]
    by_cases h1 : s k < b
    · exact Or.inl (Or.inl ⟨hk, h1⟩)
    by_cases h2 : n < s k + b
    · exact Or.inl (Or.inr ⟨hk, h2⟩)
    right
    by_cases h3 : s k ≤ n / 2
    · obtain ⟨h, hh1, hh2, hh3⟩ := exists_band hb (show b ≤ s k by omega)
      have hlt := @Nat.lt_two_pow_self (h - 1)
      have hp : 2 ^ (h - 1) ≤ 2 ^ (h - 1) * b := Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨h, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hh1, by omega⟩, by omega⟩, Or.inl ⟨hk, hh2, hh3, h3⟩⟩
    · obtain ⟨h, hh1, hh2, hh3⟩ := exists_band hb (show b ≤ n - s k by omega)
      have hlt := @Nat.lt_two_pow_self (h - 1)
      have hp : 2 ^ (h - 1) ≤ 2 ^ (h - 1) * b := Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨h, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hh1, by omega⟩, by omega⟩,
        Or.inr ⟨hk, hh2, hh3, by omega⟩⟩
  have hcardR : (R : ℝ) ≤ A.card + A'.card + ∑ h ∈ hset n b, ((Bd h).card + (Bm h).card : ℝ) := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (A ∪ A') ((hset n b).biUnion fun h => Bd h ∪ Bm h)
    have h3 := Finset.card_union_le A A'
    have h4 := Finset.card_biUnion_le (s := hset n b) (t := fun h => Bd h ∪ Bm h)
    have h5 : ∑ h ∈ hset n b, (Bd h ∪ Bm h).card ≤ ∑ h ∈ hset n b, ((Bd h).card + (Bm h).card) :=
      Finset.sum_le_sum fun h _ => Finset.card_union_le _ _
    rw [Finset.card_range] at h1
    have : R ≤ A.card + A'.card + ∑ h ∈ hset n b, ((Bd h).card + (Bm h).card) := by omega
    exact_mod_cast this
  -- the first kind
  have hA : (A.card : ℝ) ≤ 1 + 2 * b / θ := by
    have := band_card_le hθ hmono hS A (Finset.filter_subset _ _) (lo := 1) (hi := b - 1) one_pos
      (fun k hk => by
        rw [Finset.mem_filter, Finset.mem_range] at hk
        have h1 := (halive k hk.1).1
        have h2 : s k + 1 ≤ b := hk.2
        constructor
        · exact_mod_cast h1
        · have : ((s k + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast h2
          push_cast at this; linarith)
      (fun k hk => by rw [Finset.mem_filter, Finset.mem_range] at hk; simpa using hgap1 k hk.1)
      (by linarith)
    have h2 : (b - 1 - 1 + b : ℝ) / (θ * 1) ≤ 2 * b / θ := by
      rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith) hθ.le
    linarith
  have hA' : (A'.card : ℝ) ≤ 1 + 2 * b / θ := by
    have := band_card_le hθ hmono hS A' (Finset.filter_subset _ _) (lo := n - b + 1) (hi := n - 1) one_pos
      (fun k hk => by
        rw [Finset.mem_filter, Finset.mem_range] at hk
        have h1 := (halive k hk.1).2
        have h2 : n + 1 ≤ s k + b := hk.2
        constructor
        · have : ((n + 1 : ℕ) : ℝ) ≤ ((s k + b : ℕ) : ℝ) := by exact_mod_cast h2
          push_cast at this; linarith
        · have : ((s k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
          push_cast at this; linarith)
      (fun k hk => by rw [Finset.mem_filter, Finset.mem_range] at hk; simpa using hgap1 k hk.1)
      (by linarith)
    have h2 : ((n : ℝ) - 1 - (n - b + 1) + b) / (θ * 1) ≤ 2 * b / θ := by
      rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith) hθ.le
    linarith
  -- the second kind
  have hUb : ∀ h, b ≤ U h := fun h => Nat.le_mul_of_pos_left _ (by positivity)
  have hsecond : ∀ h ∈ hset n b, ((Bd h).card : ℝ) ≤ 1 + 4 * (U h : ℝ) / (θ * f (U h)) ∧
      ((Bm h).card : ℝ) ≤ 1 + 4 * (U h : ℝ) / (θ * f (U h)) := by
    intro h hh
    have hUn : U h ≤ n / 2 := (Finset.mem_filter.1 hh).2
    have hU1 : 1 ≤ U h := le_trans hb (hUb h)
    have hfU : 1 ≤ f (U h) := hf.1 _ hU1 hUn
    have hP : 0 < f (U h) / 2 := by linarith
    have hUbR : (b : ℝ) ≤ U h := by exact_mod_cast hUb h
    have hfin : ((2 * U h - 1 : ℝ) - U h + b) / (θ * (f (U h) / 2)) ≤ 4 * (U h : ℝ) / (θ * f (U h)) := by
      have he : θ * (f (U h) / 2) = (θ * f (U h)) / 2 := by ring
      rw [he, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    constructor
    · have := band_card_le hθ hmono hS (Bd h) (Finset.filter_subset _ _) (lo := U h) (hi := 2 * U h - 1) hP
        (fun k hk => by
          rw [Finset.mem_filter] at hk
          obtain ⟨-, h1, h2, -⟩ := hk
          constructor
          · exact_mod_cast h1
          · have : ((s k + 1 : ℕ) : ℝ) ≤ ((2 * U h : ℕ) : ℝ) := by exact_mod_cast h2
            push_cast at this; linarith)
        (fun k hk => by
          rw [Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨hkR, h1, -, h3⟩ := hk
          have hmin : min (s k) (n - s k) = s k := min_eq_left (by omega)
          have := hgapf k hkR
          rw [hmin] at this
          have hmon := hf.2 (U h) (s k) hU1 h1 h3
          linarith)
        (by linarith)
      linarith
    · have := band_card_le hθ hmono hS (Bm h) (Finset.filter_subset _ _) (lo := n - (2 * U h - 1))
        (hi := n - U h) hP
        (fun k hk => by
          rw [Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨hkR, h1, h2, -⟩ := hk
          have hsn := (halive k hkR).2
          have hc : ((n - s k : ℕ) : ℝ) = n - s k := by rw [Nat.cast_sub (by omega)]
          have h1' : ((U h : ℕ) : ℝ) ≤ ((n - s k : ℕ) : ℝ) := by exact_mod_cast h1
          have h2' : ((n - s k + 1 : ℕ) : ℝ) ≤ ((2 * U h : ℕ) : ℝ) := by exact_mod_cast h2
          push_cast at h2'
          rw [hc] at h1' h2'
          constructor <;> linarith)
        (fun k hk => by
          rw [Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨hkR, h1, -, h3⟩ := hk
          have hmin : min (s k) (n - s k) = n - s k := min_eq_right (by omega)
          have := hgapf k hkR
          rw [hmin] at this
          have hmon := hf.2 (U h) (n - s k) hU1 h1 h3
          linarith)
        (by linarith)
      have he : (n : ℝ) - U h - (n - (2 * U h - 1)) + b = 2 * U h - 1 - U h + b := by ring
      rw [he] at this
      linarith
  have hsum := sum_U_div_f_le hf hb
  have hsumB : ∑ h ∈ hset n b, ((Bd h).card + (Bm h).card : ℝ) ≤
      ∑ h ∈ hset n b, (2 + 8 / θ * ((U h : ℝ) / f (U h))) := by
    refine Finset.sum_le_sum fun h hh => ?_
    obtain ⟨h1, h2⟩ := hsecond h hh
    have : 4 * (U h : ℝ) / (θ * f (U h)) = 4 / θ * ((U h : ℝ) / f (U h)) := by
      field_simp
    have h8 : 8 / θ * ((U h : ℝ) / f (U h)) = 2 * (4 / θ * ((U h : ℝ) / f (U h))) := by ring
    linarith
  have heq : ∑ h ∈ hset n b, (2 + 8 / θ * ((U h : ℝ) / f (U h))) =
      2 * bandCount n b + 8 / θ * ∑ h ∈ hset n b, ((U h : ℝ) / f (U h)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, card_hset, nsmul_eq_mul]; ring
  rw [heq] at hsumB
  have hfin : 8 / θ * ∑ h ∈ hset n b, ((U h : ℝ) / f (U h)) ≤ 16 / θ * sigmaF n f := by
    have : 8 / θ * ∑ h ∈ hset n b, ((U h : ℝ) / f (U h)) ≤ 8 / θ * (2 * sigmaF n f) :=
      mul_le_mul_of_nonneg_left (by simpa [hU] using hsum) (by positivity)
    have h16 : 8 / θ * (2 * sigmaF n f) = 16 / θ * sigmaF n f := by ring
    linarith
  have h4b : 2 * (1 + 2 * (b : ℝ) / θ) = 2 + 4 * b / θ := by ring
  linarith

end StrongDesign.Thm3b
