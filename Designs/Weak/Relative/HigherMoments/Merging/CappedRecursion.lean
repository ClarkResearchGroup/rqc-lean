import Designs.Weak.Relative.HigherMoments.Merging.CappedCopies
import Designs.Weak.Relative.HigherMoments.Merging.CopyChannels
import Designs.Weak.Relative.HigherMoments.Merging.LowerCopies

/-!
# The recursion in the number of copies, for any sequence of channels with a gain

Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of copies (`j` random gates, `j` random
matchings, `j` windows of a fixed circuit). Suppose that every step lowers an exponential bound on the squared norms
after the twirls of the blocks of a partition `P` by the factor `exp (-g · restCap m B P)`, where `B` is a largest
block. This file proves that `O((k + log n) / g)` steps bring the squared norms to at most `exp (C k + ψ P)` times the
squared norm after the global twirl, where `ψ` is the potential in the exponential bounds. The factor `log (2k)` of the
general theorem `hsN_partCE_singlesP_le` does not occur.

## Main results

* `DropChan Ψ`: the channel is positive, is absorbed by the global twirl, and commutes with `dropCopies`.
* `CapGain m g ψ Ψ Ψ'`: the gain of the step from `Ψ` to `Ψ'`.
* `two_mul_sq_le_pow_card_of_restCap`: a largest block `B` with `4 restCap m B P ≤ n` has `2 k² ≤ q^|B|`.
* `profH`: the excess `H(s)` in the exponent that is allowed when `s` steps remain, for the gain `g`.
* `dropCopies_chanList`: removing copies commutes with the gates of a circuit.
* `hsN_partCE_le_of_profile`: for `d` copies and `l` steps the bound is `exp (C d + H(L + J d - l) + ψ P)`.
* **`exists_start_of_gain`**: the bound `exp (C k + ψ P)` after `C (k + log n) / g` steps.
* **`hsN_partCE_singlesP_le_of_start`**: from the bound `exp (B + potPhi P / 200000)` to the factor `1 + ε` at the
  partition into single sites, in `1100000 (B + 1 + log n + log (1/ε)) / r` steps with the rate `r`.

**Proof idea.** Strong induction on the number `d` of copies, then induction on the number of steps. Let `τ = 2^e` be
the threshold for the remaining number of steps. If `τ ≤ restCap m B P`, then the last step lowers the exponent by `g
τ`, and `H` decreases by the same amount. Otherwise `h = min(d, k/τ + 1)` copies are removed at once. This costs `C τ h`
in the exponent (`exists_removal_const`). The bound for `d - h` copies is ahead by `J h` steps, and this pays for the
cost, because the threshold stays at least `τ / 2` during these steps. The thresholds `2^e` last `J (k / 2^e + 1)` steps
each, so the total number of steps is of order `(k + log n) / g`.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The maps `Ψ` are positive, are absorbed by the global Haar twirl and commute with the removal of any number of
copies. -/
structure DropChan (Ψ : CopyMaps n q) : Prop where
  pos : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → (Ψ t α Y).PosSemidef
  haar : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    haarCE t 0 α (Ψ t α Y) = haarCE t 0 α Y
  drop : ∀ (h t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ),
    dropCopies h t α (Ψ (h + t) α Y) = Ψ t ((Fin h → Reg n q) × α) (dropCopies h t α Y)

/-- The step from `Ψ` to `Ψ'` has the gain `g`: every bound `exp (b + ψ P) N` on the squared norms after the twirls of
the blocks of all partitions `P` improves by the factor `exp (-g · restCap m B P)`, where `B` is a largest block of `P`.
-/
def CapGain (m : ℕ) (g : ℝ) (ψ : List (Finset (Fin n)) → ℝ) (Ψ Ψ' : CopyMaps n q) : Prop :=
  ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → ∀ b N : ℝ, 0 < N → (∀ P, ValidP P → hsN (partCE t α P (Ψ t α Y)) ≤ Real.exp (b + ψ P) * N) →
    ∀ P, ValidP P → ∀ B ∈ P, (∀ A ∈ P, A.card ≤ B.card) →
      hsN (partCE t α P (Ψ' t α Y)) ≤ Real.exp (b + ψ P - g * restCap m B P) * N

/-! ## Large blocks -/

/-- A block with at least three quarters of the sites is large enough for the removal of copies. -/
theorem two_mul_sq_le_pow_card {k d : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : k ^ 8 ≤ q ^ n) (hd : d ≤ k)
    {B : Finset (Fin n)} (hB : 4 * (Bᶜ).card ≤ n) : 2 * d ^ 2 ≤ q ^ B.card := by
  have hcard : B.card + (Bᶜ).card = n := by
    rw [card_add_card_compl, Fintype.card_fin]
  by_contra hlt
  have h1 : (q ^ B.card) ^ 4 < (2 * d ^ 2) ^ 4 := Nat.pow_lt_pow_left (not_le.1 hlt) (by norm_num)
  have h2 : (2 * d ^ 2) ^ 4 ≤ q ^ 4 * q ^ n := by
    calc (2 * d ^ 2) ^ 4 = 2 ^ 4 * d ^ 8 := by ring
      _ ≤ q ^ 4 * q ^ n := Nat.mul_le_mul (Nat.pow_le_pow_left hq 4) ((Nat.pow_le_pow_left hd 8).trans hk)
  have h3 : q ^ 4 * q ^ n ≤ (q ^ B.card) ^ 4 := by
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact absurd (h1.trans_le (h2.trans h3)) (lt_irrefl _)

/-- A set that is covered by the blocks of `L` has at most as many sites as the blocks together. -/
theorem card_le_sum_of_cover (L : List (Finset (Fin n))) :
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∃ A ∈ L, x ∈ A) → S.card ≤ (L.map Finset.card).sum := by
  induction L with
  | nil =>
    intro S hS
    refine le_of_eq (card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => ?_))
    obtain ⟨A, hA, -⟩ := hS x hx
    exact List.not_mem_nil hA
  | cons A L ih =>
    intro S hS
    have h1 := ih (S \ A) fun x hx => by
      obtain ⟨hxS, hxA⟩ := mem_sdiff.1 hx
      obtain ⟨C, hC, hxC⟩ := hS x hxS
      rcases List.mem_cons.1 hC with rfl | hC'
      · exact absurd hxC hxA
      · exact ⟨C, hC', hxC⟩
    have h2 := card_le_card_sdiff_add_card (s := S) (t := A)
    rw [List.map_cons, List.sum_cons]
    omega

/-- If no block other than `B` has more than `m` sites, then `restCap m B P` is at least the number of sites outside of
`B`. -/
theorem card_compl_le_restCap {m : ℕ} {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)}
    (hm : ∀ A ∈ P, A.card ≤ m) : (Bᶜ).card ≤ restCap m B P := by
  have h1 : (P.erase B).map (fun A => min A.card m) = (P.erase B).map Finset.card :=
    List.map_congr_left fun A hA => min_eq_left (hm A (List.mem_of_mem_erase hA))
  unfold restCap
  rw [h1]
  refine card_le_sum_of_cover _ _ fun x hx => ?_
  obtain ⟨A, hA, hxA⟩ := hP.2 x
  refine ⟨A, (List.mem_erase_of_ne ?_).2 hA, hxA⟩
  rintro rfl
  exact mem_compl.1 hx hxA

/-- **A largest block is large enough for the removal of copies**, if `restCap m B P ≤ n / 4`. -/
theorem two_mul_sq_le_pow_card_of_restCap {k m : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : k ^ 8 ≤ q ^ n)
    (hm : 2 * k ^ 2 ≤ q ^ m) {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)}
    (hmax : ∀ A ∈ P, A.card ≤ B.card) (hr : 4 * restCap m B P ≤ n) : 2 * k ^ 2 ≤ q ^ B.card := by
  rcases Nat.le_total m B.card with h | h
  · exact hm.trans (Nat.pow_le_pow_right (by omega) h)
  · have h1 := card_compl_le_restCap (B := B) hP fun A hA => (hmax A hA).trans h
    exact two_mul_sq_le_pow_card hq hn hk le_rfl (by omega)

/-- A partition of at least one site has a largest block. -/
theorem ValidP.exists_largest {P : List (Finset (Fin n))} (hP : ValidP P) (hn : 1 ≤ n) :
    ∃ B ∈ P, ∀ A ∈ P, A.card ≤ B.card := by
  obtain ⟨A₀, hA₀, -⟩ := hP.2 ⟨0, hn⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image P.toFinset Finset.card ⟨A₀, List.mem_toFinset.2 hA₀⟩
  exact ⟨B, List.mem_toFinset.1 hB, fun A hA => hmax A (List.mem_toFinset.2 hA)⟩

/-! ## The thresholds and the allowed excess -/

/-- The first number of remaining steps with the threshold `2^e`. -/
def profS (k J e : ℕ) : ℕ := J * ∑ i ∈ range e, (k / 2 ^ (i + 1) + 1)

/-- The exponent of the threshold when `s` steps remain, at most `E`. -/
def profLev (k J E s : ℕ) : ℕ := Nat.findGreatest (fun e => profS k J e ≤ s) E

/-- The excess in the exponent that is allowed when `s` steps remain, for the gain `g`. -/
def profH (g : ℝ) (k J E s : ℕ) : ℝ := ∑ i ∈ range s, g * 2 ^ profLev k J E i

theorem profLev_le (k J E s : ℕ) : profLev k J E s ≤ E := Nat.findGreatest_le E

theorem le_profLev {k J E s e : ℕ} (he : e ≤ E) (h : profS k J e ≤ s) : e ≤ profLev k J E s :=
  Nat.le_findGreatest he h

theorem profS_profLev_le (k J E s : ℕ) : profS k J (profLev k J E s) ≤ s := by
  have h0 : profS k J 0 ≤ s := by
    unfold profS
    rw [range_zero, sum_empty, mul_zero]
    exact Nat.zero_le _
  exact Nat.findGreatest_spec (P := fun e => profS k J e ≤ s) (Nat.zero_le E) h0

theorem profH_term_nonneg {g : ℝ} (hg : 0 < g) (k J E i : ℕ) : 0 ≤ g * 2 ^ profLev k J E i :=
  mul_nonneg hg.le (by positivity)

theorem profH_zero (g : ℝ) (k J E : ℕ) : profH g k J E 0 = 0 := by
  unfold profH
  rw [range_zero, sum_empty]

theorem profH_succ (g : ℝ) (k J E s : ℕ) : profH g k J E (s + 1) = profH g k J E s + g * 2 ^ profLev k J E s := by
  unfold profH
  rw [sum_range_succ]

theorem profH_mono {g : ℝ} (hg : 0 < g) (k J E : ℕ) {s s' : ℕ} (h : s ≤ s') : profH g k J E s ≤ profH g k J E s' := by
  unfold profH
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => profH_term_nonneg hg k J E i

theorem profH_nonneg {g : ℝ} (hg : 0 < g) (k J E s : ℕ) : 0 ≤ profH g k J E s :=
  sum_nonneg fun i _ => profH_term_nonneg hg k J E i

/-- If all thresholds from `x` on are at least `2^e`, then `m` further steps raise the excess by at least `g m 2^e`. -/
theorem profH_add_ge {g : ℝ} (hg : 0 < g) {k J E x e : ℕ} (h : ∀ i, x ≤ i → e ≤ profLev k J E i) (m : ℕ) :
    profH g k J E x + g * m * 2 ^ e ≤ profH g k J E (x + m) := by
  induction m with
  | zero => rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, add_zero]
  | succ m ih =>
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ profLev k J E (x + m) := pow_le_pow_right₀ one_le_two (h _ (Nat.le_add_right x m))
    have h2 := mul_le_mul_of_nonneg_left h1 hg.le
    rw [← add_assoc, profH_succ]
    push_cast
    linarith only [ih, h2]

/-- **The excess pays for the removal of copies.** With the threshold `2^e` for `s` remaining steps, `h ≤ k / 2^e + 1`
and `2 C ≤ g J`, the excess after `J h` steps less is smaller by at least `C 2^e h - C h`. -/
theorem profH_removal {g : ℝ} (hg : 0 < g) {k J E s h : ℕ} {C : ℝ} (hC : 0 ≤ C) (hJ : 2 * C ≤ g * J)
    (hh : h ≤ k / 2 ^ profLev k J E s + 1) :
    profH g k J E (s - J * h) + C * 2 ^ profLev k J E s * h ≤ profH g k J E s + C * h := by
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hS := profS_profLev_le k J E s
  have hE := profLev_le k J E s
  obtain ⟨e, he⟩ : ∃ e, e = profLev k J E s := ⟨_, rfl⟩
  rw [← he] at hh hS hE ⊢
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · have h1 := profH_mono hg k J E (Nat.sub_le s (J * h))
    rw [h0, pow_zero, mul_one]
    linarith only [h1]
  · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hpos
    have hSf : profS k J (f + 1) = profS k J f + J * (k / 2 ^ (f + 1) + 1) := by
      unfold profS
      rw [sum_range_succ, mul_add]
    have hJh : J * h ≤ J * (k / 2 ^ (f + 1) + 1) := Nat.mul_le_mul_left J hh
    have hsum : profS k J f + J * h ≤ s := (Nat.add_le_add_left hJh _).trans (hSf.symm.le.trans hS)
    have h1 := profH_add_ge hg (k := k) (J := J) (E := E) (x := s - J * h) (e := f)
      (fun i hi => le_profLev (Nat.le_of_succ_le hE) ((Nat.le_sub_of_add_le hsum).trans hi)) (J * h)
    rw [Nat.sub_add_cancel ((Nat.le_add_left _ _).trans hsum)] at h1
    have h2 := mul_le_mul_of_nonneg_right hJ (mul_nonneg hh0 (by positivity : (0 : ℝ) ≤ 2 ^ f))
    have h3 := mul_nonneg hC hh0
    push_cast at h1
    rw [pow_succ]
    linarith only [h1, h2, h3]

/-- The thresholds below `2^E` last at most `J (k + E)` steps. -/
theorem profS_le (k J e : ℕ) : profS k J e ≤ J * (k + e) := by
  unfold profS
  refine Nat.mul_le_mul_left J ?_
  have h : ∀ e, ∑ i ∈ range e, (k / 2 ^ (i + 1) + 1) + k / 2 ^ e ≤ k + e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      have h1 : k / 2 ^ (e + 1) = k / 2 ^ e / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [sum_range_succ, h1]
      omega
  exact (Nat.le_add_right _ _).trans (h e)

/-! ## The recursion -/

theorem dropCopies_chanList (h t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (l : List (Edge n))
    (Y : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ) :
    dropCopies h t α (chanList (h + t) 0 α l Y) =
      chanList t 0 ((Fin h → Reg n q) × α) l (dropCopies h t α Y) := by
  induction l generalizing Y with
  | nil => rw [chanList_nil, chanList_nil]
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, dropCopies_gateCE]

/-- The number of copies that are removed for the threshold `T`. -/
theorem exists_removal {k d T : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (hT : 1 ≤ T) :
    ∃ h t, d = h + t ∧ 1 ≤ h ∧ h ≤ k / T + 1 ∧ d ≤ T * h := by
  have h1 : k < T * (k / T + 1) := Nat.lt_mul_div_succ k hT
  rcases Nat.le_total d (k / T + 1) with h | h
  · exact ⟨d, 0, rfl, hd, h, Nat.le_mul_of_pos_left d hT⟩
  · exact ⟨k / T + 1, d - (k / T + 1), by omega, Nat.le_add_left 1 _, le_rfl, by omega⟩

/-- **The recursion in the number of copies.** Suppose that the removal of `h` of `h + t ≤ k` copies costs at most
`exp (C τ h)` (`exists_removal_const`). Let `k^8 ≤ q^n`, `2 k² ≤ q^m`, `2^E ≤ n / 4`, `2 C ≤ g J` and let the excess for
`L` remaining steps be at least `2 n k log q`. Then for every `d ≤ k`, every number `l ≤ N` of steps and every partition
the squared norm after the twirls of the blocks is at most `exp (C d + H(L + J d - l) + ψ P)` times the squared norm
after the global twirl. -/
theorem hsN_partCE_le_of_profile {k m N J E L : ℕ} {g C : ℝ} {ψ : List (Finset (Fin n)) → ℝ} {Ψ : ℕ → CopyMaps n q}
    (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : k ^ 8 ≤ q ^ n) (hm : 2 * k ^ 2 ≤ q ^ m) (hg : 0 < g) (hψ : ∀ P, ValidP P → 0 ≤ ψ P)
    (hΨ : ∀ j, DropChan (Ψ j)) (hgain : ∀ j < N, CapGain m g ψ (Ψ j) (Ψ (j + 1))) (hC : 0 < C)
    (hrem : ∀ (h t : ℕ) (τ : ℝ) (α : Type) [Fintype α] [DecidableEq α] (P : List (Finset (Fin n)))
      (B : Finset (Fin n)) (Z : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ),
      h + t ≤ k → 1 ≤ h → 1 ≤ τ → ((h + t : ℕ) : ℝ) ≤ τ * h → ValidP P → B ∈ P → 2 * k ^ 2 ≤ q ^ B.card →
      (restCap m B P : ℝ) ≤ τ → Z.PosSemidef → hsN (partCE (h + t) α P Z) ≤ Real.exp (C * τ * h) *
        hsN (partCE t ((Fin h → Reg n q) × α) P (dropCopies h t α Z)))
    (hE : 4 * 2 ^ E ≤ n) (hJ : 2 * C ≤ g * J) (hL : 2 * n * k * Real.log q ≤ profH g k J E L) :
    ∀ d ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ),
      Y.PosSemidef → ∀ l ≤ N, ∀ P : List (Finset (Fin n)), ValidP P →
      hsN (partCE d α P (Ψ l d α Y)) ≤
        Real.exp (C * d + profH g k J E (L + J * d - l) + ψ P) * hsN (haarCE d 0 α Y) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro hd α _ _ Y hY
    have hH0 := hsN_nonneg (haarCE d 0 α Y)
    have hCd : 0 ≤ C * d := mul_nonneg hC.le (Nat.cast_nonneg d)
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
      linarith only [hCd, profH_nonneg hg k J E (L + J * d - l), hψ P hP]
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
      have h2 := profH_mono hg k J E (show L ≤ L + J * d - 0 by omega)
      have h3 : 2 * (n : ℝ) * d * Real.log q ≤ 2 * n * k * Real.log q := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg q)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)
      push_cast
      linarith only [hCd, h2, h3, hL, hψ P hP]
    | succ l ih =>
      intro hlN P hP
      obtain ⟨s, hs⟩ : ∃ s, s = L + J * d - (l + 1) := ⟨_, rfl⟩
      rw [← hs]
      obtain ⟨B, hB, hmax⟩ := hP.exists_largest (by omega)
      by_cases hρ : (2 : ℝ) ^ profLev k J E s ≤ restCap m B P
      · -- the last step has a gain
        have h1 := hgain l (Nat.lt_of_succ_le hlN) d α Y hY (C * d + profH g k J E (L + J * d - l)) _ hN
          (ih (Nat.le_of_succ_le hlN)) P hP B hB hmax
        refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH0)
        have h2 := profH_mono hg k J E (show L + J * d - l ≤ s + 1 by omega)
        rw [profH_succ] at h2
        have h3 := mul_le_mul_of_nonneg_left hρ hg.le
        linarith only [h2, h3]
      · -- remove copies
        have hρ' := (not_le.1 hρ).le
        have hBn : 4 * restCap m B P ≤ n := by
          have h1 : restCap m B P ≤ 2 ^ profLev k J E s := by exact_mod_cast hρ'
          have h2 : 2 ^ profLev k J E s ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (profLev_le k J E s)
          omega
        have hBq := two_mul_sq_le_pow_card_of_restCap hq hn hk hm hP hmax hBn
        obtain ⟨h, t, hdt, hh1, hhk, hdh⟩ := exists_removal hd1 hd (Nat.one_le_two_pow (n := profLev k J E s))
        subst hdt
        have h1 := hrem h t (2 ^ profLev k J E s) α P B (Ψ (l + 1) (h + t) α Y) hd hh1 (one_le_pow₀ one_le_two)
          (by exact_mod_cast hdh) hP hB hBq hρ' ((hΨ (l + 1)).pos (h + t) α Y hY)
        rw [(hΨ (l + 1)).drop] at h1
        have h2 := IH t (by omega) (by omega) ((Fin h → Reg n q) × α) (dropCopies h t α Y)
          (posSemidef_dropCopies h t α hY) (l + 1) hlN P hP
        have h3 := hsN_haarCE_dropCopies_le h t α Y
        have h5 := profH_removal hg hC.le hJ hhk
        have e1 : L + J * t - (l + 1) = s - J * h := by
          rw [hs, Nat.mul_add]
          omega
        rw [e1] at h2
        have h6 := h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
        refine h1.trans ((mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans ?_)
        rw [← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH0
        push_cast
        linarith only [h5]

/-- **A start of the recursion.** There are `E` and `L ≤ J (k + 2 log n) + 16 k log q / g + 1` that satisfy the
hypotheses of `hsN_partCE_le_of_profile`. -/
theorem exists_linProfile {g : ℝ} (hg : 0 < g) (q k J : ℕ) (hn : 4 ≤ n) :
    ∃ E L : ℕ, 4 * 2 ^ E ≤ n ∧ 2 * n * k * Real.log q ≤ profH g k J E L ∧
      (L : ℝ) ≤ J * (k + 2 * Real.log n) + 16 * k * Real.log q / g + 1 := by
  obtain ⟨E, hE⟩ : ∃ E, E = Nat.log 2 (n / 4) := ⟨_, rfl⟩
  have hE1 : 2 ^ E ≤ n / 4 := by
    rw [hE]
    exact Nat.pow_log_le_self 2 (by omega)
  have hE2 : n / 4 < 2 ^ (E + 1) := by
    rw [hE]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hn8 : (n : ℝ) ≤ 8 * 2 ^ E := by
    have h : n ≤ 8 * 2 ^ E := by
      rw [pow_succ] at hE2
      omega
    exact_mod_cast h
  have hu : 0 ≤ 16 * (k : ℝ) * Real.log q := mul_nonneg (by positivity) (Real.log_natCast_nonneg q)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * k * Real.log q / g⌉₊ := ⟨_, rfl⟩
  have hm1 : 16 * k * Real.log q / g ≤ m := by
    rw [hm]
    exact Nat.le_ceil _
  have hm2 : (m : ℝ) < 16 * k * Real.log q / g + 1 := by
    rw [hm]
    exact Nat.ceil_lt_add_one (div_nonneg hu hg.le)
  refine ⟨E, J * (k + E) + m, by omega, ?_, ?_⟩
  · have h1 := profH_add_ge hg (k := k) (J := J) (E := E) (x := J * (k + E)) (e := E)
      (fun i hi => le_profLev le_rfl ((profS_le k J E).trans hi)) m
    have h2 := profH_nonneg hg k J E (J * (k + E))
    rw [div_le_iff₀ hg] at hm1
    have h3 := mul_le_mul_of_nonneg_right hm1 (by positivity : (0 : ℝ) ≤ 2 ^ E)
    have h4 := mul_le_mul_of_nonneg_right hn8
      (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg k)) (Real.log_natCast_nonneg q))
    linarith only [h1, h2, h3, h4]
  · have h1 : (E : ℝ) ≤ 2 * Real.log n := by
      have h2 : ((2 : ℝ) ^ E) ≤ n := by
        have h : 2 ^ E ≤ n := by omega
        exact_mod_cast h
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at h3
      have h4 := mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2)
        (Nat.cast_nonneg E : (0 : ℝ) ≤ E)
      linarith only [h3, h4]
    have h5 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    push_cast
    linarith only [h5, hm2]

/-- **The recursion in the number of copies.** There is a constant `C > 0`, which depends on `q` only, such that for
`k⁸ ≤ qⁿ` and `2 k² ≤ q^m`, any `N ≥ C (k + log n) / g` steps with the gain `g ≤ 1` bring the squared norm after the
twirls of the blocks of any partition `P` to at most `exp (C k + ψ P)` times the squared norm after the global twirl,
for every number `t ≤ k` of copies. -/
theorem exists_start_of_gain (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ (n k m N : ℕ) (g : ℝ)
    (ψ : List (Finset (Fin n)) → ℝ) (Ψ : ℕ → CopyMaps n q),
    4 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 2 * k ^ 2 ≤ q ^ m → 0 < g → g ≤ 1 → (∀ P, ValidP P → 0 ≤ ψ P) →
    (∀ j, DropChan (Ψ j)) → (∀ j < N, CapGain m g ψ (Ψ j) (Ψ (j + 1))) → C * ((k + Real.log n) / g) ≤ N →
    ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      Y.PosSemidef → ∀ P, ValidP P →
      hsN (partCE t α P (Ψ N t α Y)) ≤ Real.exp (C * k + ψ P) * hsN (haarCE t 0 α Y) := by
  obtain ⟨D, hD, hrem⟩ := exists_removal_const hq
  have hlq := Real.log_natCast_nonneg q
  refine ⟨4 * D + 3 + 16 * Real.log q, by linarith only [hD, hlq], ?_⟩
  intro n k m N g ψ Ψ hn hk hkn hm hg hg1 hψ hΨ hgain hN t ht α _ _ Y hY P hP
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by linarith only [hk1]
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈2 * D / g⌉₊ := ⟨_, rfl⟩
  have hJ1 : 2 * D ≤ g * J := by
    have h : 2 * D / g ≤ J := by
      rw [hJ]
      exact Nat.le_ceil _
    rw [div_le_iff₀ hg] at h
    linarith only [h]
  have hJ2 : g * J ≤ 2 * D + 1 := by
    have h : (J : ℝ) < 2 * D / g + 1 := by
      rw [hJ]
      exact Nat.ceil_lt_add_one (div_nonneg (by linarith only [hD]) hg.le)
    have h1 := mul_le_mul_of_nonneg_left h.le hg.le
    have e : g * (2 * D / g + 1) = 2 * D + g := by field_simp
    linarith only [h1, e, hg1]
  obtain ⟨E, L, hE, hL, hLle⟩ := exists_linProfile hg q k J hn
  have hcount : L + J * k ≤ N := by
    have h1 : g * L ≤ g * J * (k + 2 * Real.log n) + 16 * k * Real.log q + g := by
      have h := mul_le_mul_of_nonneg_left hLle hg.le
      have e : g * (J * (k + 2 * Real.log n) + 16 * k * Real.log q / g + 1) =
          g * J * (k + 2 * Real.log n) + 16 * k * Real.log q + g := by field_simp
      linarith only [h, e]
    have h2 := mul_le_mul_of_nonneg_right hJ2 (by linarith only [hk0, hln] : 0 ≤ 2 * (k + Real.log n))
    have h3 : (4 * D + 3 + 16 * Real.log q) * (k + Real.log n) ≤ g * N := by
      have h := mul_le_mul_of_nonneg_left hN hg.le
      have e : g * ((4 * D + 3 + 16 * Real.log q) * ((k + Real.log n) / g)) =
          (4 * D + 3 + 16 * Real.log q) * (k + Real.log n) := by field_simp
      linarith only [h, e]
    have h4 := mul_nonneg hlq hln
    have h5 : g * ((L + J * k : ℕ) : ℝ) ≤ g * N := by
      push_cast
      linarith only [h1, h2, h3, h4, hg1, hk1, hln]
    exact_mod_cast le_of_mul_le_mul_left h5 hg
  have h := hsN_partCE_le_of_profile hq (by omega) hkn hm hg hψ hΨ hgain hD
    (fun h t τ α _ _ P B Z hht hh hτ hd hP hB hBq hr hZ => hrem n k m h t τ α P B Z hht hh hm hτ hd hP hB hBq hr hZ)
    hE hJ1 hL t ht α Y hY N le_rfl P hP
  have e : L + J * t - N = 0 := by
    have h1 := Nat.mul_le_mul_left J ht
    omega
  rw [e, profH_zero, add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hsN_nonneg _))
  have h1 : D * t ≤ D * k := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hD.le
  have h2 := mul_nonneg hD.le hk0
  have h3 := mul_nonneg hlq hk0
  linarith only [h1, h2, h3, hk0]

/-! ## From the bound at the start to single sites -/

/-- **From the bound at the start to the partition into single sites.** Let `X 0, …, X N` be positive semidefinite
matrices with the same global twirl as `Y`. If the squared norms of `X 0` after the twirls of the blocks of `P` are at
most `exp (B + potPhi P / 200000)` times that of the global twirl, and every step improves exponential bounds at the
rate `r`, then `N ≥ 1100000 (B + 1 + log n + log (1/ε)) / r` steps give the factor `1 + ε` at the partition into single
sites. -/
theorem hsN_partCE_singlesP_le_of_start {t N : ℕ} {α : Type} [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 1 ≤ n)
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    {X : ℕ → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : ∀ j, (X j).PosSemidef)
    (hhaar : ∀ j, haarCE t 0 α (X j) = haarCE t 0 α Y) {B r ε : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : ∀ P, ValidP P →
      hsN (partCE t α P (X 0)) ≤ Real.exp (B + 1 / 200000 * potPhi P) * hsN (haarCE t 0 α Y))
    (hstep : ∀ j < N, StepGain r 2 (fun P => hsN (partCE t α P (X j))) fun P => hsN (partCE t α P (X (j + 1))))
    (hN : 1100000 * ((B + 1 + Real.log n + Real.log (1 / ε)) / r) ≤ N) :
    hsN (partCE t α (singlesP n) (X N)) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  have hH0 := hsN_nonneg (haarCE t 0 α Y)
  rcases hH0.eq_or_lt with h00 | h00
  · have h := hsN_partCE_le_pow α (by omega : 1 ≤ q) (le_refl t) (validP_singlesP n) (hX N)
    rw [hhaar, ← h00, mul_zero] at h
    rw [← h00, mul_zero]
    exact h
  have hR : RateScales n 0 (fun l => if l = 0 then 1 else n) (fun _ => r) ((1 + Real.log n) / r) :=
    RateScales.single hn hr hr1
  have hbound : 1100000 * (B / r + (((0 : ℕ) : ℝ) + 1) * ((1 + Real.log n) / r) + Real.log (1 / ε) / r) ≤
      (N : ℝ) := by
    refine le_of_eq_of_le ?_ hN
    rw [Nat.cast_zero]
    ring
  obtain ⟨F, hF⟩ : ∃ F : ℕ → List (Finset (Fin n)) → ℝ, F = fun j P =>
      (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (X j)) + 0 := ⟨_, rfl⟩
  -- partitions with one block
  have hF1 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1 := by
    intro j P hP hP1
    have h2 := hsN_partCE_le α hq (le_refl t) hP (hX j)
    rw [hP1, Nat.sub_self, pow_zero, one_mul, hhaar] at h2
    rw [hF]
    show (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (X j)) + 0 ≤ 1
    rw [add_zero, inv_mul_le_iff₀ h00, mul_one]
    exact h2
  -- the start
  have hF0 : ∀ P, ValidP P → F 0 P ≤ Real.exp (B + 1 / 200000 * potPhi P) := by
    intro P hP
    rw [hF]
    show (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (X 0)) + 0 ≤ _
    rw [add_zero, inv_mul_le_iff₀ h00, mul_comm (hsN (haarCE t 0 α Y))]
    exact h0 P hP
  -- the gain of a step
  have hFs : ∀ j < N, ∀ l ≤ 0, StepGain r (2 * if l = 0 then 1 else n) (F j) (F (j + 1)) := by
    intro j hj l hl
    obtain rfl : l = 0 := by omega
    rw [ite_eq_left rfl, mul_one, hF]
    exact (hstep j hj).affine (inv_pos.2 h00).le 0
  have h := singlesP_le_of_start (J := 0) (N := N) hn hR hF1 hB hF0 hFs hε hε1 hbound
  rw [hF] at h
  have h' : (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α (singlesP n) (X N)) ≤ 1 + ε :=
    le_of_eq_of_le (add_zero _).symm h
  rwa [inv_mul_le_iff₀ h00, mul_comm (hsN (haarCE t 0 α Y))] at h'

end StrongKDesign

end
