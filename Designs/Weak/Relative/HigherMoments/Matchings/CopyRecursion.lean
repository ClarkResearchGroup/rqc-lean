import Designs.Strong.Relative.MatchingDesign
import Designs.Weak.Relative.HigherMoments.Matchings.CrossingGain
import Designs.Weak.Relative.HigherMoments.Merging.LowerCopies

/-!
# The recursion in the number of copies for random matchings

Let `F_d(s, P)` be the largest squared norm of `E_P Y_s` relative to the squared norm of `Y` after the global twirl, where
`Y_s` is the output of `s` random matchings and `Y ⪰ 0` is a matrix on `d` copies. This file proves
`F_k(s, P) ≤ exp (C k + a crossPot P)` for all partitions `P` after `s = O(k + log n)` layers, with `C` and the implicit
constant depending on `q` only.

## Main results

* `ValidP.exists_large_block`: a partition has a block that contains all but `sepRho P` sites.
* `removal_cost_le`: the factor that the removal of `h` of `d` copies costs (`hsN_partCE_add_le`).
* `profH`: the excess `H(s)` in the exponent that is allowed when `s` layers remain.
* **`hsN_partCE_matchOut_le_of_profile`**: `F_d(l, P) ≤ exp (C₁ d + H(L + J d - l) + a crossPot P)`.

**Proof idea.** Strong induction on `d`, then induction on the number `l` of layers. Let `τ = 2^e` be the threshold for the
remaining number of layers. If at least `τ` sites lie outside of the block of an average site (`τ ≤ sepRho P`), then the
last layer lowers the exponent by `κ τ` (`hsN_partCE_matchOut_succ_le`), and `H` decreases by the same amount. Otherwise a
block of `P` contains all but `τ` sites. Then `h = min(d, k/τ + 1)` copies are removed at once. This costs `C₁ τ h` in the
exponent: the binomial coefficient is at most `exp (τ h)`, because `d ≤ τ h`. The bound for `d - h` copies is ahead by
`J h` layers, and this pays for the cost, because the threshold stays at least `τ / 2` during these layers. The thresholds
`2^e` last `J (k / 2^e + 1)` layers each, so the total number of layers is of order `k + log n`.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## A partition with few separated pairs has a large block -/

/-- The number of sites in disjoint blocks inside `S`. -/
theorem sum_card_le_of_disjoint {L : List (Finset (Fin n))} (hL : L.Pairwise Disjoint) :
    ∀ S : Finset (Fin n), (∀ A ∈ L, A ⊆ S) → (L.map fun A => (A.card : ℝ)).sum ≤ S.card := by
  induction L with
  | nil =>
    intro S _
    rw [List.map_nil, List.sum_nil]
    exact Nat.cast_nonneg _
  | cons A L ih =>
    intro S hS
    obtain ⟨hA, hL'⟩ := List.pairwise_cons.1 hL
    have h1 := ih hL' (S \ A) fun B hB =>
      subset_sdiff.2 ⟨hS B (List.mem_cons_of_mem _ hB), (hA B hB).symm⟩
    have h2 : ((S \ A).card : ℝ) + A.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (hS A List.mem_cons_self)
    rw [List.map_cons, List.sum_cons]
    linarith only [h1, h2]

/-- The contribution of a block to the potential is at most its size. -/
theorem potPsi_le_card (a : ℕ) : potPsi a ≤ a := by
  unfold potPsi
  calc ∑ j ∈ range a, (19 / 20 : ℝ) ^ j ≤ ∑ _j ∈ range a, (1 : ℝ) :=
        sum_le_sum fun j _ => pow_le_one₀ (by norm_num) (by norm_num)
    _ = a := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]

/-- If a block contains all but `r` sites, then the potential is at most `20 + r`. -/
theorem potPhi_le_of_block {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)} (hB : B ∈ P) :
    potPhi P ≤ 20 + (Bᶜ).card := by
  have hperm : P.Perm (B :: P.erase B) := List.perm_cons_erase hB
  obtain ⟨hdis, hL⟩ := List.pairwise_cons.1 (hP.perm hperm).1
  have h1 := sum_card_le_of_disjoint hL Bᶜ fun A hA => subset_compl_iff_disjoint_right.2 (hdis A hA).symm
  have h2 : potPhi (P.erase B) ≤ ((P.erase B).map fun A => (A.card : ℝ)).sum :=
    List.sum_le_sum fun A _ => potPsi_le_card A.card
  have h3 : potPhi (B :: P.erase B) = potPsi B.card + potPhi (P.erase B) := by simp [potPhi]
  rw [iter_potPhi_perm hperm, h3]
  linarith only [h1, h2, potPsi_le B.card]

/-- **A large block.** Some block contains all but `sepRho P` sites. -/
theorem ValidP.exists_large_block {P : List (Finset (Fin n))} (hP : ValidP P) (hn : 1 ≤ n) :
    ∃ B ∈ P, ((Bᶜ).card : ℝ) ≤ sepRho P := by
  obtain ⟨A₀, hA₀, -⟩ := hP.2 ⟨0, hn⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image P.toFinset Finset.card ⟨A₀, List.mem_toFinset.2 hA₀⟩
  refine ⟨B, List.mem_toFinset.1 hB, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sepRho
  rw [le_div_iff₀ hn0]
  have hrow : ∀ x : Fin n, ((Bᶜ).card : ℝ) ≤ ∑ y, sepInd P x y := by
    intro x
    obtain ⟨A, hA, hx⟩ := hP.2 x
    have h1 : (Bᶜ).card ≤ (Aᶜ).card := by
      rw [card_compl, card_compl]
      exact Nat.sub_le_sub_left (hmax A (List.mem_toFinset.2 hA)) _
    have h2 : ∀ y ∈ Aᶜ, (1 : ℝ) ≤ sepInd P x y := by
      intro y hy
      refine le_of_eq (sepInd_eq_one ?_).symm
      rintro ⟨C, hC, hxC, hyC⟩
      exact mem_compl.1 hy (iter_eq_of_mem hP hA hC hx hxC ▸ hyC)
    calc ((Bᶜ).card : ℝ) ≤ (Aᶜ).card := by exact_mod_cast h1
      _ = ∑ _y ∈ Aᶜ, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ y ∈ Aᶜ, sepInd P x y := sum_le_sum h2
      _ ≤ ∑ y, sepInd P x y :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => sepInd_nonneg P x y
  calc ((Bᶜ).card : ℝ) * n = ∑ _x : Fin n, ((Bᶜ).card : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ sepSum P (fun x : Fin n => x) := sum_le_sum fun x _ => hrow x

theorem sepRho_le (P : List (Finset (Fin n))) : sepRho P ≤ n := by
  unfold sepRho
  refine div_le_of_le_mul₀ (Nat.cast_nonneg n) (Nat.cast_nonneg n) ?_
  calc sepSum P (fun x : Fin n => x) ≤ ∑ _x : Fin n, ∑ _y : Fin n, (1 : ℝ) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => sepInd_le_one P x y
    _ = n * n := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem crossPot_nonneg (P : List (Finset (Fin n))) : 0 ≤ crossPot P := by
  unfold crossPot
  linarith only [iter_potPhi_nonneg P, sepRho_nonneg P]

/-- The potential is at most `20 + 2 sepRho P`. -/
theorem crossPot_le {P : List (Finset (Fin n))} (hP : ValidP P) (hn : 1 ≤ n) : crossPot P ≤ 20 + 2 * sepRho P := by
  obtain ⟨B, hB, h⟩ := hP.exists_large_block hn
  unfold crossPot
  linarith only [potPhi_le_of_block hP hB, h, sepRho_nonneg P]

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

/-! ## The cost of the removal of copies -/

/-- The constant `C₁ = 3 + 2 log q` in the cost of the removal of copies. -/
def dropC (q : ℕ) : ℝ := 3 + 2 * Real.log q

theorem dropC_pos (q : ℕ) : 0 < dropC q := by
  unfold dropC
  linarith only [Real.log_natCast_nonneg q]

/-- **The cost of the removal of `h` of `h + t` copies**, if `h + t ≤ τ h` and all but `r ≤ τ` sites lie in one block: at
most `exp (C₁ τ h)`. -/
theorem removal_cost_le (hq : 1 ≤ q) {h t r : ℕ} (hh : 1 ≤ h) {τ : ℝ} (hτ : 1 ≤ τ) (hd : ((h + t : ℕ) : ℝ) ≤ τ * h)
    (hr : (r : ℝ) ≤ τ) :
    6 * ((h + t).choose h : ℝ) * ((q : ℝ) ^ r) ^ (2 * h) ≤ Real.exp (dropC q * τ * h) := by
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) ≤ h := by linarith only [hh1]
  have hτ0 : 0 ≤ τ := by linarith only [hτ]
  have hτh : 1 ≤ τ * h := one_le_mul_of_one_le_of_one_le hτ hh1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlq := Real.log_natCast_nonneg q
  have h6 : (6 : ℝ) ≤ Real.exp (2 * (τ * h)) := by
    have e1 := Real.exp_one_gt_d9
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have e3 : Real.exp 2 ≤ Real.exp (2 * (τ * h)) := Real.exp_le_exp.2 (by linarith only [hτh])
    nlinarith only [e1, e2, e3]
  have hfac : (0 : ℝ) < h.factorial := by exact_mod_cast h.factorial_pos
  have hbin : ((h + t).choose h : ℝ) ≤ Real.exp (τ * h) := by
    have e1 : ((h + t).choose h : ℝ) ≤ ((h + t : ℕ) : ℝ) ^ h / h.factorial := Nat.choose_le_pow_div h (h + t)
    have e2 : ((h + t : ℕ) : ℝ) ^ h / h.factorial ≤ (τ * h) ^ h / h.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hd h) hfac.le
    have e3 : (h : ℝ) ^ h / h.factorial ≤ Real.exp h := Real.pow_div_factorial_le_exp (x := (h : ℝ)) hh0 h
    have e4 : τ ^ h ≤ Real.exp (h * (τ - 1)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ hτ0 (by linarith only [Real.add_one_le_exp (τ - 1)]) h
    calc ((h + t).choose h : ℝ) ≤ (τ * h) ^ h / h.factorial := e1.trans e2
      _ = τ ^ h * ((h : ℝ) ^ h / h.factorial) := by rw [mul_pow, mul_div_assoc]
      _ ≤ Real.exp (h * (τ - 1)) * Real.exp h := mul_le_mul e4 e3 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (τ * h) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hpow : ((q : ℝ) ^ r) ^ (2 * h) ≤ Real.exp (2 * Real.log q * (τ * h)) := by
    rw [← pow_mul, ← Real.exp_log (pow_pos hq0 (r * (2 * h))), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have e := mul_le_mul_of_nonneg_right hr (mul_nonneg hh0 hlq)
    push_cast
    linarith only [e]
  calc 6 * ((h + t).choose h : ℝ) * ((q : ℝ) ^ r) ^ (2 * h)
      ≤ Real.exp (2 * (τ * h)) * Real.exp (τ * h) * Real.exp (2 * Real.log q * (τ * h)) :=
        mul_le_mul (mul_le_mul h6 hbin (Nat.cast_nonneg _) (Real.exp_pos _).le) hpow (by positivity) (by positivity)
    _ = Real.exp (dropC q * τ * h) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold dropC
        ring

/-! ## The thresholds and the allowed excess -/

/-- The first number of remaining layers with the threshold `2^e`. -/
def profS (k J e : ℕ) : ℕ := J * ∑ i ∈ range e, (k / 2 ^ (i + 1) + 1)

/-- The exponent of the threshold when `s` layers remain, at most `E`. -/
def profLev (k J E s : ℕ) : ℕ := Nat.findGreatest (fun e => profS k J e ≤ s) E

/-- The gain in the exponent for one layer and one separated site, `1 / (200000 · 20000)`. -/
def gainK : ℝ := 1 / 4000000000

/-- The excess in the exponent that is allowed when `s` layers remain. -/
def profH (k J E s : ℕ) : ℝ := ∑ i ∈ range s, gainK * 2 ^ profLev k J E i

theorem gainK_pos : 0 < gainK := by
  unfold gainK
  norm_num

theorem profLev_le (k J E s : ℕ) : profLev k J E s ≤ E := Nat.findGreatest_le E

theorem le_profLev {k J E s e : ℕ} (he : e ≤ E) (h : profS k J e ≤ s) : e ≤ profLev k J E s :=
  Nat.le_findGreatest he h

theorem profS_profLev_le (k J E s : ℕ) : profS k J (profLev k J E s) ≤ s := by
  have h0 : profS k J 0 ≤ s := by
    unfold profS
    rw [range_zero, sum_empty, mul_zero]
    exact Nat.zero_le _
  exact Nat.findGreatest_spec (P := fun e => profS k J e ≤ s) (Nat.zero_le E) h0

theorem profH_term_nonneg (k J E i : ℕ) : 0 ≤ gainK * 2 ^ profLev k J E i :=
  mul_nonneg gainK_pos.le (by positivity)

theorem profH_zero (k J E : ℕ) : profH k J E 0 = 0 := by
  unfold profH
  rw [range_zero, sum_empty]

theorem profH_succ (k J E s : ℕ) : profH k J E (s + 1) = profH k J E s + gainK * 2 ^ profLev k J E s := by
  unfold profH
  rw [sum_range_succ]

theorem profH_mono (k J E : ℕ) {s s' : ℕ} (h : s ≤ s') : profH k J E s ≤ profH k J E s' := by
  unfold profH
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => profH_term_nonneg k J E i

theorem profH_nonneg (k J E s : ℕ) : 0 ≤ profH k J E s := sum_nonneg fun i _ => profH_term_nonneg k J E i

/-- If all thresholds from `x` on are at least `2^e`, then `m` further layers raise the excess by at least `κ m 2^e`. -/
theorem profH_add_ge {k J E x e : ℕ} (h : ∀ i, x ≤ i → e ≤ profLev k J E i) (m : ℕ) :
    profH k J E x + gainK * m * 2 ^ e ≤ profH k J E (x + m) := by
  induction m with
  | zero => rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, add_zero]
  | succ m ih =>
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ profLev k J E (x + m) := pow_le_pow_right₀ one_le_two (h _ (Nat.le_add_right x m))
    have h2 := mul_le_mul_of_nonneg_left h1 gainK_pos.le
    rw [← add_assoc, profH_succ]
    push_cast
    linarith only [ih, h2]

/-- **The excess pays for the removal of copies.** With the threshold `2^e` for `s` remaining layers, `h ≤ k / 2^e + 1` and
`2 C₁ ≤ κ J`, the excess after `J h` layers less is smaller by at least `C₁ 2^e h - C₁ h`. -/
theorem profH_removal {k J E s h : ℕ} {C : ℝ} (hC : 0 ≤ C) (hJ : 2 * C ≤ gainK * J)
    (hh : h ≤ k / 2 ^ profLev k J E s + 1) :
    profH k J E (s - J * h) + C * 2 ^ profLev k J E s * h ≤ profH k J E s + C * h := by
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hS := profS_profLev_le k J E s
  have hE := profLev_le k J E s
  obtain ⟨e, he⟩ : ∃ e, e = profLev k J E s := ⟨_, rfl⟩
  rw [← he] at hh hS hE ⊢
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · have h1 := profH_mono k J E (Nat.sub_le s (J * h))
    rw [h0, pow_zero, mul_one]
    linarith only [h1]
  · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hpos
    have hSf : profS k J (f + 1) = profS k J f + J * (k / 2 ^ (f + 1) + 1) := by
      unfold profS
      rw [sum_range_succ, mul_add]
    have hJh : J * h ≤ J * (k / 2 ^ (f + 1) + 1) := Nat.mul_le_mul_left J hh
    have hsum : profS k J f + J * h ≤ s := (Nat.add_le_add_left hJh _).trans (hSf.symm.le.trans hS)
    have h1 := profH_add_ge (k := k) (J := J) (E := E) (x := s - J * h) (e := f)
      (fun i hi => le_profLev (Nat.le_of_succ_le hE) ((Nat.le_sub_of_add_le hsum).trans hi)) (J * h)
    rw [Nat.sub_add_cancel ((Nat.le_add_left _ _).trans hsum)] at h1
    have h2 := mul_le_mul_of_nonneg_right hJ (mul_nonneg hh0 (by positivity : (0 : ℝ) ≤ 2 ^ f))
    have h3 := mul_nonneg hC hh0
    push_cast at h1
    rw [pow_succ]
    linarith only [h1, h2, h3]

/-- The thresholds below `2^E` last at most `J (k + E)` layers. -/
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

/-- Removing `h` copies commutes with the average over `s` random matchings. -/
theorem dropCopies_matchOut (h t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (s : ℕ)
    (Y : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ) :
    dropCopies h t α (matchOut (h + t) 0 α n s Y) =
      matchOut t 0 ((Fin h → Reg n q) × α) n s (dropCopies h t α Y) := by
  rw [matchOut_apply, matchOut_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.map_smul_of_tower, dropCopies_chanList]

/-- The number of copies that are removed for the threshold `T`. -/
theorem exists_removal {k d T : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (hT : 1 ≤ T) :
    ∃ h t, d = h + t ∧ 1 ≤ h ∧ h ≤ k / T + 1 ∧ d ≤ T * h := by
  have h1 : k < T * (k / T + 1) := Nat.lt_mul_div_succ k hT
  rcases Nat.le_total d (k / T + 1) with h | h
  · exact ⟨d, 0, rfl, hd, h, Nat.le_mul_of_pos_left d hT⟩
  · exact ⟨k / T + 1, d - (k / T + 1), by omega, Nat.le_add_left 1 _, le_rfl, by omega⟩

/-- **The recursion in the number of copies.** Let `k^8 ≤ q^n`, `2^E ≤ n / 4`, `2 C₁ ≤ κ J` and let the excess for `L`
remaining layers be at least `2 n k log q`. Then for every `d ≤ k`, every number `l` of random matchings and every
partition the squared norm after the twirls of the blocks is at most
`exp (C₁ d + H(L + J d - l) + crossPot P / 200000)` times the squared norm after the global twirl. -/
theorem hsN_partCE_matchOut_le_of_profile {k J E L : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : k ^ 8 ≤ q ^ n)
    (hE : 4 * 2 ^ E ≤ n) (hJ : 2 * dropC q ≤ gainK * J) (hL : 2 * n * k * Real.log q ≤ profH k J E L) :
    ∀ d ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ),
      Y.PosSemidef → ∀ (l : ℕ) (P : List (Finset (Fin n))), ValidP P →
      hsN (partCE d α P (matchOut d 0 α n l Y)) ≤
        Real.exp (dropC q * d + profH k J E (L + J * d - l) + 1 / 200000 * crossPot P) *
          hsN (haarCE d 0 α Y) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hC := dropC_pos q
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro hd α _ _ Y hY
    have hH0 := hsN_nonneg (haarCE d 0 α Y)
    have hstart : ∀ (l : ℕ) (P : List (Finset (Fin n))), ValidP P →
        hsN (partCE d α P (matchOut d 0 α n l Y)) ≤ (q : ℝ) ^ (2 * n * d) * hsN (haarCE d 0 α Y) := by
      intro l P hP
      have h := hsN_partCE_le_pow α (by omega : 1 ≤ q) (le_refl d) hP (posSemidef_matchOut d 0 α l hY)
      rwa [haarCE_matchOut] at h
    have hexp : ∀ (l : ℕ) (P : List (Finset (Fin n))),
        0 ≤ dropC q * d + profH k J E (L + J * d - l) + 1 / 200000 * crossPot P := by
      intro l P
      have h1 : 0 ≤ dropC q * d := mul_nonneg hC.le (Nat.cast_nonneg d)
      linarith only [h1, profH_nonneg k J E (L + J * d - l), crossPot_nonneg P]
    -- no copies
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · intro l P hP
      have h := hstart l P hP
      have e : (q : ℝ) ^ (2 * n * d) = 1 := by rw [hd0, mul_zero, pow_zero]
      rw [e] at h
      exact h.trans (mul_le_mul_of_nonneg_right (Real.one_le_exp (hexp l P)) hH0)
    -- a vanishing norm
    rcases hH0.eq_or_lt with hN | hN
    · intro l P hP
      have h := hstart l P hP
      rw [← hN, mul_zero] at h ⊢
      exact h
    intro l
    induction l with
    | zero =>
      intro P hP
      refine (hstart 0 P hP).trans (mul_le_mul_of_nonneg_right ?_ hH0)
      rw [← Real.exp_log (pow_pos hq0 (2 * n * d)), Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      have h1 : 0 ≤ dropC q * d := mul_nonneg hC.le (Nat.cast_nonneg d)
      have h2 := profH_mono k J E (show L ≤ L + J * d - 0 by omega)
      have h3 : 2 * (n : ℝ) * d * Real.log q ≤ 2 * n * k * Real.log q := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg q)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)
      push_cast
      linarith only [h1, h2, h3, hL, crossPot_nonneg P]
    | succ l ih =>
      intro P hP
      obtain ⟨s, hs⟩ : ∃ s, s = L + J * d - (l + 1) := ⟨_, rfl⟩
      rw [← hs]
      by_cases hρ : (2 : ℝ) ^ profLev k J E s ≤ sepRho P
      · -- the last layer has a gain
        have h1 := hsN_partCE_matchOut_succ_le d α hq (by omega) Y l (a := 1 / 200000)
          (b := dropC q * d + profH k J E (L + J * d - l)) (by norm_num) le_rfl hN ih hP
        refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH0)
        have h2 := profH_mono k J E (show L + J * d - l ≤ s + 1 by omega)
        rw [profH_succ] at h2
        have h3 := mul_le_mul_of_nonneg_left hρ gainK_pos.le
        have h4 : (1 / 200000 / 20000 : ℝ) = gainK := by
          unfold gainK
          norm_num
        rw [h4]
        linarith only [h2, h3]
      · -- a large block: remove copies
        have hρ' := (not_le.1 hρ).le
        obtain ⟨B, hB, hBρ⟩ := hP.exists_large_block (by omega)
        have hBτ : ((Bᶜ).card : ℝ) ≤ 2 ^ profLev k J E s := hBρ.trans hρ'
        have hBn : 4 * (Bᶜ).card ≤ n := by
          have h1 : (Bᶜ).card ≤ 2 ^ profLev k J E s := by exact_mod_cast hBτ
          have h2 : 2 ^ profLev k J E s ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (profLev_le k J E s)
          omega
        have hBq := two_mul_sq_le_pow_card hq hn hk hd hBn
        obtain ⟨h, t, hdt, hh1, hhk, hdh⟩ := exists_removal hd1 hd (Nat.one_le_two_pow (n := profLev k J E s))
        subst hdt
        have h1 := hsN_partCE_add_le h t α (by omega : 1 ≤ q) hP hB hBq (posSemidef_matchOut (h + t) 0 α (l + 1) hY)
        rw [dropCopies_matchOut] at h1
        have h2 := IH t (by omega) (by omega) ((Fin h → Reg n q) × α) (dropCopies h t α Y)
          (posSemidef_dropCopies h t α hY) (l + 1) P hP
        have h3 := hsN_haarCE_dropCopies_le h t α Y
        have h4 := removal_cost_le (q := q) (h := h) (t := t) (by omega) hh1 (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ profLev k J E s)
          (by exact_mod_cast hdh) hBτ
        have h5 := profH_removal hC.le hJ hhk
        have e1 : L + J * t - (l + 1) = s - J * h := by
          rw [hs, Nat.mul_add]
          omega
        rw [e1] at h2
        have h6 := h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
        refine h1.trans ((mul_le_mul h4 h6 (hsN_nonneg _) (Real.exp_pos _).le).trans ?_)
        rw [← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hH0
        push_cast
        linarith only [h5]

end StrongKDesign

end
