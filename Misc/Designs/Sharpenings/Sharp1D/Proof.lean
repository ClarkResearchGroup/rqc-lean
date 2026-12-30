import Designs.Strong.Relative.BrickworkDesign
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Misc.Designs.Sharpenings.Merge.InitialCost
import Misc.Designs.Sharpenings.Sharp1D.Iterate
import Misc.Designs.Sharpenings.Sharp1D.Statement

/-!
# One-dimensional brickwork, weak relative error, every `k`: proof

## Main results

* `hsN_chainBrickwork_eq_wallCE`: the squared norm after `T + 2` layers is the one after `T + 1` layers and the twirl of
  the intervals between the walls that the last layer does not cross.
* `hsN_chainBrickwork_half`: `T ≥ log (n/ε) / (2 log (1/r)) + …` layers bring the squared norm of every positive
  semidefinite matrix within the factor `1 + ε` of its value after the global Haar twirl, `r = 2 q / (q² + 1)`.
* **`brickworkWeakRelSharp`**: the proof of `BrickworkWeakRelSharp`.

## Proof

A circuit whose first half and reversed second half satisfy the norm bound has relative error `ε`
(`relDesignLe_of_hsN`). For one half, follow the partition of the chain into intervals from the last layer to the first
one. A layer removes a wall between two intervals with probability at least `11/20` and otherwise replaces it by its two
neighbours (`hsN_layer_le`). This alone gives a rate per layer that depends on the merging bound. It is
used only in two stretches of order `log log (n/ε)` layers, and in the first layers, whose number depends on `k` and
`q`.

* After the last stretch the walls are rare, so that they form short runs at large distance.
* In between, `j` layers remove a run of walls with probability `1 - r ^ (2 j)`, where `r` is the exact norm of two
  layers on any interval (`hsN_cluster_le`). There are at most `n` runs, so `n r ^ (2 j) ≤ ε` is enough.
* If the `j` layers fail at a run, they leave about `j` walls for each of its walls. After the first stretch this costs
  a bounded factor only.

The sum over the positions of the walls is `runSum`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.BrickWalls

open StrongDesign

section Brick

variable {n q : ℕ} (t : ℕ)

/-- One layer of brickwork in the recursion for the walls. -/
theorem hsN_brickwork_rec (α : Type) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (s : ℕ)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (T : ℕ) (S : Finset ℤ) (hS : Par (s + T + 1) S) :
    hsN (wallCE t α S (chanList t 0 α (chainBrickwork n s (T + 1)) Y)) ≤
      coinAvg (9 / 20) S fun A => hsN (wallCE t α (dil A) (chanList t 0 α (chainBrickwork n s T) Y)) := by
  rw [wallCE_chainBrickwork t α (j := 1) hS Y]
  have h := hsN_layer_le t α hq S ∅ hS (disjoint_empty_left S) (chanList t 0 α (chainBrickwork n s T) Y)
  simp only [empty_union] at h
  exact h

variable (α : Type*) [Fintype α] [DecidableEq α]

theorem mem_chainLayer {r : ℕ} {e : Edge n} :
    e ∈ chainLayer n r ↔ ∃ i : Fin (n - 1), (i : ℕ) % 2 = r ∧ pathEdge n i = e := by
  simp [chainLayer]

/-- The last layer crosses only walls of one parity. The walls of the other parity divide the chain into the pairs of
sites of its gates and at most two single sites at the ends. The output of `T + 2` layers is fixed by the twirl of these
intervals, and this twirl absorbs the last layer. -/
theorem hsN_chainBrickwork_eq_wallCE (hn : 2 ≤ n) (s T : ℕ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (chanList t 0 α (chainBrickwork n s (T + 2)) Y) =
      hsN (wallCE t α ((Ico (0 : ℤ) n).filter fun c => (c + (s + (T + 1) : ℕ)) % 2 = 1)
        (chanList t 0 α (chainBrickwork n s (T + 1)) Y)) := by
  set S : Finset ℤ := (Ico (0 : ℤ) n).filter fun c => (c + (s + (T + 1) : ℕ)) % 2 = 1 with hS
  have mS : ∀ c : ℤ, 0 ≤ c → c < n → (c + (s + (T + 1) : ℕ)) % 2 = 1 → c ∈ S := fun c h1 h2 h3 =>
    mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, h3⟩
  have hsucc : chanList t 0 α (chainBrickwork n s (T + 2)) Y =
      chanList t 0 α (chainLayer n ((s + (T + 1)) % 2)) (chanList t 0 α (chainBrickwork n s (T + 1)) Y) := by
    rw [chainBrickwork_succ n s (T + 1), chanList_append]
  have habs : wallCE t α S (chanList t 0 α (chainBrickwork n s (T + 2)) Y) =
      wallCE t α S (chanList t 0 α (chainBrickwork n s (T + 1)) Y) := by
    rw [hsucc]
    refine wallCE_chanList_of_avoid t α (fun e he => ?_) _
    obtain ⟨i, hi, rfl⟩ := mem_chainLayer.1 he
    refine ⟨i, fun h => ?_, rfl⟩
    have := (mem_filter.1 h).2
    push_cast at this
    omega
  rw [← habs]
  refine congrArg hsN (partCE_eq_self t α fun B hB => ?_).symm
  rcases B.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [regionCE_empty]; rfl
  by_cases hgate : ∃ i : Fin (n - 1), (i : ℕ) % 2 = (s + (T + 1)) % 2 ∧ ((x : ℕ) = i ∨ (x : ℕ) = i + 1)
  · obtain ⟨i, hi, hxi⟩ := hgate
    have hBe : B ⊆ {(pathEdge n i).1.1, (pathEdge n i).1.2} := fun z hz => by
      have hz2 := z.2
      simp only [mem_insert, mem_singleton, Fin.ext_iff, coe_pathEdge_fst, coe_pathEdge_snd]
      by_contra hne
      rcases lt_or_ge (z : ℕ) i with h | h
      · have := le_of_mem_blocks hB hz hx (mS ((i : ℕ) - 1) (by omega) (by omega) (by push_cast; omega)) (by omega)
        omega
      · have := le_of_mem_blocks hB hx hz (mS ((i : ℕ) + 1) (by omega) (by omega) (by push_cast; omega)) (by omega)
        omega
    rw [hsucc, ← gateCE_chanList_of_mem (pairwise_chainLayer n _) (mem_chainLayer.2 ⟨i, hi, rfl⟩),
      gateCE_eq_regionCE_pair, siteTw_regionCE_subset_fix α t 0 hBe]
  · push Not at hgate
    have hx2 := x.2
    have hBx : B ⊆ {x} := fun z hz => by
      have hz2 := z.2
      rw [mem_singleton, Fin.ext_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : ((x : ℕ) - 1) % 2 ≠ (s + (T + 1)) % 2 := fun h' =>
          (hgate ⟨(x : ℕ) - 1, by omega⟩ h').2 (by simp only; omega)
        have := le_of_mem_blocks hB hz hx (mS ((x : ℕ) - 1) (by omega) (by omega) (by push_cast; omega)) (by omega)
        omega
      · have h1 : (x : ℕ) % 2 ≠ (s + (T + 1)) % 2 := fun h' => (hgate ⟨(x : ℕ), by omega⟩ h').1 rfl
        have := le_of_mem_blocks hB hx hz (mS (x : ℕ) (by omega) (by omega) (by push_cast; omega)) le_rfl
        omega
    have htouch : ∃ e ∈ chainBrickwork n s (T + 2), e.1.1 = x ∨ e.1.2 = x := by
      have hmem : ∀ i : Fin (n - 1), (i : ℕ) % 2 ≠ (s + (T + 1)) % 2 → pathEdge n i ∈ chainBrickwork n s (T + 2) :=
        fun i hi => List.mem_flatMap.2 ⟨T, List.mem_range.2 (by omega), mem_chainLayer.2 ⟨i, by omega, rfl⟩⟩
      rcases Nat.lt_or_ge ((x : ℕ) + 1) n with h | h
      · exact ⟨_, hmem ⟨x, by omega⟩ fun h' => (hgate ⟨(x : ℕ), by omega⟩ h').1 rfl, Or.inl (Fin.ext rfl)⟩
      · refine ⟨_, hmem ⟨x - 1, by omega⟩ fun h' => (hgate ⟨(x : ℕ) - 1, by omega⟩ h').2 (by simp only; omega),
          Or.inr (Fin.ext ?_)⟩
        show (x : ℕ) - 1 + 1 = x
        omega
    rw [← siteTw_regionCE_singleton_chanList t α _ htouch Y, siteTw_regionCE_subset_fix α t 0 hBx]

/-- Brickwork in the reverse order is brickwork. -/
theorem chanList_chainBrickwork_reverse (s T : ℕ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    chanList t 0 α (chainBrickwork n s T).reverse Y = chanList t 0 α (chainBrickwork n (s + T + 1) T) Y := by
  induction T generalizing Y with
  | zero => rfl
  | succ T ih =>
    have e1 : (s + (T + 1) + 1) % 2 = (s + T) % 2 := by omega
    have e2 : chainBrickwork n (s + (T + 1) + 1 + 1) T = chainBrickwork n (s + T + 1) T := by
      unfold chainBrickwork
      congr 1
      funext i
      rw [show (s + (T + 1) + 1 + 1 + i) % 2 = (s + T + 1 + i) % 2 by omega]
    rw [chainBrickwork_succ, List.reverse_append, chanList_append, chanList_reverse_apply (pairwise_chainLayer n _), ih,
      chainBrickwork_succ', chanList_append, e1, e2]

end Brick

/-! ## The number of layers -/

/-- `(19/20) ^ i ≤ exp (−i / 20)`. -/
theorem pow_le_exp_neg (i : ℕ) : (19 / 20 : ℝ) ^ i ≤ Real.exp (-(i / 20)) := by
  have h : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20)) := by
    have := Real.add_one_le_exp (-(1 / 20) : ℝ); linarith
  refine (pow_le_pow_left₀ (by norm_num) h i).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The choice of the two short stretches: `(19/20) ^ i (76 j + 4 i) ≤ 9`. -/
theorem stretch_le {i j : ℕ} (h : 40 * Real.log ((76 * j + 160) / 9) ≤ i) :
    (19 / 20 : ℝ) ^ i * (76 * j + 4 * i) ≤ 9 := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨w, hw⟩ : ∃ w, w = Real.exp (-(i / 40 : ℝ)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact Real.exp_pos _
  have hw1 : w ≤ 1 := by rw [hw]; exact Real.exp_le_one_iff.2 (by linarith)
  have h1 : (19 / 20 : ℝ) ^ i ≤ w * w := by
    refine (pow_le_exp_neg i).trans (le_of_eq ?_)
    rw [hw, ← Real.exp_add]
    congr 1
    ring
  have h2 : w * i ≤ 40 := by
    have h3 := Real.add_one_le_exp (i / 40 : ℝ)
    have h4 : w * Real.exp (i / 40 : ℝ) = 1 := by rw [hw, ← Real.exp_add]; simp
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (i : ℝ) / 40 ≤ Real.exp (i / 40 : ℝ)) hw0.le
    rw [h4] at h5
    linarith
  have h3 : w * (76 * j + 160) ≤ 9 := by
    have h4 : Real.log ((76 * j + 160) / 9) ≤ i / 40 := by linarith
    have h5 := (Real.log_le_iff_le_exp (by positivity)).1 h4
    have h6 : w * Real.exp (i / 40 : ℝ) = 1 := by rw [hw, ← Real.exp_add]; simp
    have h7 := mul_le_mul_of_nonneg_left h5 hw0.le
    rw [h6] at h7
    linarith
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  have h4 : w * (76 * j) ≤ 76 * j := mul_le_of_le_one_left (by positivity) hw1
  have h5 : w * (w * (76 * j + 4 * i)) ≤ w * (76 * j + 160) :=
    mul_le_mul_of_nonneg_left (by linarith) hw0.le
  linarith

/-- The number of the first layers: `10 ^ 5 (1 + log κ) ^ 2` layers are enough in `start_le`. -/
theorem start_count {κ : ℝ} (hκ : 1 ≤ κ) {T : ℕ} (hT : 10 ^ 5 * (1 + Real.log κ) ^ 2 ≤ T) :
    (1 - 1 / (200 * (1 + Real.log κ))) ^ T * ((T + 1) * Real.log κ) ≤ 1 / 101 := by
  obtain ⟨l, hl⟩ : ∃ l, l = 1 + Real.log κ := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by rw [hl]; linarith [Real.log_nonneg hκ]
  rw [← hl] at hT ⊢
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl1
  have hT1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = T / (200 * l) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have h1 : (1 - 1 / (200 * l)) ^ T ≤ Real.exp (-w) := by
    have h2 : 1 - 1 / (200 * l) ≤ Real.exp (-(1 / (200 * l))) := by
      have := Real.add_one_le_exp (-(1 / (200 * l))); linarith
    have h3 : 0 ≤ 1 - 1 / (200 * l) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    refine (pow_le_pow_left₀ h3 h2 T).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, hw]
    congr 1
    ring
  have h2 : 101 * ((T + 1) * l) ≤ Real.exp w := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp w hw0 3)
    have h3 : w ^ 3 / (Nat.factorial 3 : ℝ) = T * (T ^ 2 / (48000000 * l ^ 3)) := by
      rw [hw]
      norm_num [Nat.factorial]
      field_simp
      norm_num
    have h4 : 202 * l ≤ (T : ℝ) ^ 2 / (48000000 * l ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have h5 := pow_le_pow_left₀ (by positivity) hT 2
      have h6 : 0 ≤ l ^ 4 := by positivity
      linarith only [h5, h6]
    rw [h3]
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ T)
    have h6 := mul_le_mul_of_nonneg_right hT1 (by linarith : 0 ≤ l)
    linarith only [h5, h6]
  have h3 : (T + 1) * Real.log κ ≤ (T + 1) * l := mul_le_mul_of_nonneg_left (by rw [hl]; linarith) (by positivity)
  refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg ?_ T)).trans ?_
  · rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos w)]
  linarith

/-- `10 ^ 5 (1 + log κ) ^ 2` for the constant `κ = relKappa q k`. -/
theorem start_count_relKappa {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    10 ^ 5 * (1 + Real.log (relKappa q k)) ^ 2 ≤ 303000000 * (k * Real.log (2 * k) * Real.log q) ^ 2 := by
  have hlog2 := Real.log_two_gt_d9
  have h2q : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 ≤ k * Real.log (2 * k) := mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have h0 := Real.log_nonneg (one_le_relKappa (q := q) (k := k) (by omega))
  have h1 : 34 + 4 * (Real.log q / Real.log 2) ≤ 55 * Real.log q := by
    have h2 : Real.log q / Real.log 2 ≤ 13 / 9 * Real.log q := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [hlog2, h2q]
    linarith
  have h3 : 1 + Real.log (relKappa q k) ≤ 55 * (k * Real.log (2 * k) * Real.log q) := by
    refine (relKappa_log_le hq hk).trans ((mul_le_mul_of_nonneg_right h1 hP).trans (le_of_eq (by ring)))
  have h4 := pow_le_pow_left₀ (by linarith) h3 2
  have h5 := sq_nonneg (k * Real.log (2 * k) * Real.log q)
  linarith only [h4, h5]

/-! ## One half of the circuit -/

/-- The rate of a brickwork layer is at least `1/5`. -/
theorem fifth_le_brickRate {q : ℕ} (hq : 2 ≤ q) : 1 / 5 ≤ brickRate q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (5 / 4 : ℝ) ≤ ((q : ℝ) ^ 2 + 1) / (2 * q) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hq']
  refine le_trans ?_ (Real.log_le_log (by norm_num) h1)
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  norm_num at this ⊢
  exact this

/-- **One half of the circuit.** After `T` layers the squared norm of a positive semidefinite matrix is at most `1 + ε`
times its value after the global Haar twirl. -/
theorem hsN_chainBrickwork_half {n q k : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s T : ℕ} (hT : Real.log (n / ε) / (2 * brickRate q) + 80 * Real.log (1 + Real.log (n / ε)) + 420 +
      303000000 * (k * Real.log (2 * k) * Real.log q) ^ 2 ≤ T) {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α]
    [DecidableEq α] {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) :
    hsN (chanList t 0 α (chainBrickwork n s T) Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : 1 ≤ n / ε := by rw [le_div_iff₀ hε]; linarith
  have hℓ := Real.log_nonneg hnε
  have hrate := fifth_le_brickRate hq
  set ℓ := Real.log (n / ε) with hℓdef
  set r := brickRate q with hr
  set P := 303000000 * (k * Real.log (2 * k) * Real.log q) ^ 2 with hP
  -- the lengths of the four parts
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈ℓ / (2 * r)⌉₊ + 8 := ⟨_, rfl⟩
  have hj1 : ℓ / (2 * r) + 8 ≤ j := by rw [hj]; push_cast; linarith [Nat.le_ceil (ℓ / (2 * r))]
  have hj2 : (j : ℝ) ≤ ℓ / (2 * r) + 9 := by
    rw [hj]; push_cast; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ℓ / (2 * r))]
  have hj3 : (j : ℝ) ≤ 5 / 2 * ℓ + 9 := by
    refine hj2.trans (add_le_add_left ?_ 9)
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hrate, hℓ]
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌈40 * Real.log ((76 * j + 160) / 9)⌉₊ := ⟨_, rfl⟩
  have hj7 : (7 : ℝ) ≤ j := by rw [hj]; push_cast; linarith [(Nat.cast_nonneg ⌈ℓ / (2 * r)⌉₊ : (0 : ℝ) ≤ _)]
  have hi1 := stretch_le (i := i) (j := j) (by rw [hi]; exact Nat.le_ceil _)
  have hi2 : (i : ℝ) ≤ 40 * Real.log (1 + ℓ) + 201 := by
    have h1 : 0 ≤ Real.log ((76 * j + 160) / 9) := Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have h2 : (i : ℝ) ≤ 40 * Real.log ((76 * j + 160) / 9) + 1 := by
      rw [hi]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : Real.log ((76 * j + 160) / 9) ≤ Real.log (Real.exp 5 * (1 + ℓ)) := by
      refine Real.log_le_log (by positivity) ?_
      have h4 : (100 : ℝ) ≤ Real.exp 5 := by
        have h6 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h6]
        exact le_trans (by norm_num)
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9]) 5)
      have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 1 + ℓ)
      rw [div_le_iff₀ (by norm_num)]
      linarith only [h5, hj3, hℓ]
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h3
    linarith only [h2, h3]
  have hκ1 : 1 ≤ relKappa q k := one_le_relKappa (by omega)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈10 ^ 5 * (1 + Real.log (relKappa q k)) ^ 2⌉₊ := ⟨_, rfl⟩
  have ha1 := start_count hκ1 (T := a) (by rw [ha]; exact Nat.le_ceil _)
  have ha2 : (a : ℝ) ≤ P + 1 := by
    rw [ha]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add_left (start_count_relKappa hq hk) 1)
  obtain ⟨i', hi', rfl⟩ : ∃ i', i ≤ i' ∧ T = a + i' + j + i + 1 := by
    have h1 : a + i + j + i + 1 ≤ T := by
      have : ((a + i + j + i + 1 : ℕ) : ℝ) ≤ T := by
        push_cast
        linarith only [hT, ha2, hi2, hj2]
      exact_mod_cast this
    exact ⟨T - (a + j + i + 1), by omega, by omega⟩
  -- the recursion
  set K : ℕ → Finset ℤ → ℝ := fun T S => hsN (wallCE t α S (chanList t 0 α (chainBrickwork n s T) Y)) with hK
  set H := hsN (haarCE t 0 α Y) with hH
  have hH0 : 0 ≤ H := hsN_nonneg _
  have hrec : ∀ T S, Par (s + T + 1) S → K (T + 1) S ≤ coinAvg (9 / 20) S fun A => K T (dil A) :=
    fun T S hS => hsN_brickwork_rec t α hq s Y T S hS
  have hκ : ∀ T S, K T S ≤ H * relKappa q k ^ #S := fun T S => by
    have h := hsN_wallCE_le α hq ht S (posSemidef_chanList t 0 α (chainBrickwork n s T) hY)
    rw [haarCE_chanList] at h
    exact h.trans_eq (mul_comm _ _)
  have s1 : ∀ S, Par (s + a) S → K a S ≤ H * (10 / 9) ^ #S := fun S hS => start_le hrec hH0 hκ1 hκ ha1 hS
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (19 / 20) ^ i' / 9 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have s2 : ∀ S, Par (s + (a + i')) S → K (a + i') S ≤ H * (1 + x) ^ #S := fun S hS => by
    rw [hx]
    exact decay_le hrec hH0 s1 i' (by rwa [add_assoc])
  -- the jump
  have hpow : ((19 / 20 : ℝ)) ^ i' ≤ (19 / 20) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi'
  have hw0 : (0 : ℝ) ≤ (19 / 20) ^ i := by positivity
  have hwi : (0 : ℝ) ≤ (19 / 20) ^ i * i := by positivity
  have hxb : (1 + x) ^ (j + 1) ≤ 1 + 1 / 9 / 2 := by
    have h1 : (1 + x) ^ (j + 1) ≤ Real.exp (((j + 1 : ℕ) : ℝ) * x) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _
    have h2 : ((j + 1 : ℕ) : ℝ) * x ≤ 1 / 19 := by
      have h3 := mul_le_mul_of_nonneg_left hj7 hw0
      have h4 := mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ j + 1)
      push_cast
      rw [hx]
      linarith only [h3, h4, hi1, hwi]
    have h3 : Real.exp (1 / 19) ≤ 19 / 18 := by
      have h4 := Real.add_one_le_exp (-(1 / 19) : ℝ)
      rw [Real.exp_neg] at h4
      have h5 := Real.exp_pos (1 / 19)
      have h6 := mul_le_mul_of_nonneg_right h4 h5.le
      rw [inv_mul_cancel₀ h5.ne'] at h6
      linarith
    exact (h1.trans (Real.exp_le_exp.2 h2)).trans (h3.trans (by norm_num))
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ((2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) ^ j := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ = Real.exp (-(2 * j * r)) := by
    rw [hρ, ← exp_neg_brickRate hq, ← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hρn : 18 * (n * ρ) ≤ ε := by
    have h1 : Real.exp (-(2 * j * r)) ≤ Real.exp (-ℓ) * Real.exp (-3) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 := mul_le_mul_of_nonneg_right hj1 (by positivity : 0 ≤ 2 * r)
      rw [add_mul, div_mul_cancel₀ _ (by positivity)] at h2
      linarith only [h2, hrate]
    have h2 : Real.exp (-ℓ) = ε / n := by
      rw [Real.exp_neg, hℓdef, Real.exp_log (by positivity), inv_div]
    have h3 : 18 * Real.exp (-3) ≤ 1 := by
      have h4 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h5 : 18 ≤ Real.exp 3 := by
        rw [h4]
        exact le_trans (by norm_num)
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9]) 3)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h5
    rw [h2] at h1
    rw [hρ1]
    calc 18 * (n * Real.exp (-(2 * j * r))) ≤ 18 * (n * (ε / n * Real.exp (-3))) := by gcongr
      _ = ε * (18 * Real.exp (-3)) := by field_simp
      _ ≤ ε := mul_le_of_le_one_right hε.le h3
  have hρ18 : 18 * ρ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ n) hρ0
    linarith
  have s3 : ∀ S p, Par (s + (a + i' + j)) S → (∀ c ∈ S, p + (38 * j : ℕ) < c) →
      K (a + i' + j) S ≤ H * runSum (1 / 9) (18 * ρ) (38 * j) p S := fun S p hS hp => by
    have h := hsN_jump_le t α hq (j := j) (m := s + (a + i')) (by omega) hH0 hx0 s2 (by norm_num : (0 : ℝ) < 1 / 9)
      (by norm_num) hxb hρ18 (by rw [← hρ]; linarith only [hρ0]) (G := 38 * j) (by push_cast; linarith only [hj7]) p S ∅
      (by rwa [add_assoc]) (fun c hc => absurd hc (notMem_empty c)) (fun d hd => absurd hd (notMem_empty d)) hp
    rw [card_empty, pow_zero, mul_one, empty_union] at h
    have e : K (a + i' + j) S = hsN (wallCE t α S (chanList t 0 α (coneWord n j S)
        (chanList t 0 α (chainBrickwork n s (a + i')) Y))) :=
      congrArg hsN (wallCE_chainBrickwork t α (by rwa [add_assoc]) Y)
    rw [e]
    exact h
  -- the last layers, and the sum over the walls
  set S₀ : Finset ℤ := (Ico (0 : ℤ) n).filter fun c => (c + (s + (a + i' + j + i) : ℕ)) % 2 = 1 with hS₀
  have hS₀n : (#S₀ : ℝ) ≤ n := by
    have h1 : #S₀ ≤ n := (card_filter_le _ _).trans (by simp)
    exact_mod_cast h1
  have hpar : Par (s + (a + i' + j) + i) S₀ := fun c hc => by
    have := (mem_filter.1 hc).2
    rwa [show s + (a + i' + j + i) = s + (a + i' + j) + i by ring] at this
  have hfar : ∀ c ∈ S₀, (-(38 * j + 2 * i : ℕ) - 1 : ℤ) + (38 * j + 2 * i : ℕ) < c := fun c hc => by
    have := (mem_Ico.1 (mem_filter.1 hc).1).1
    omega
  have s4 := top_le hrec hH0 (by positivity : 0 ≤ 18 * ρ) hρ18 s3 i hpar hfar
  have s5 := runSum_le (b := (19 / 20 : ℝ) ^ i / 9) (η := 18 * ρ) (G := 38 * j + 2 * i) (by positivity) (by positivity)
    (by push_cast; linarith only [hi1]) hfar
  obtain ⟨T', hT'⟩ : ∃ T', a + i' + j + i = T' + 1 := ⟨a + i' + j + i - 1, by omega⟩
  have htop := hsN_chainBrickwork_eq_wallCE t α hn s T' Y
  rw [show T' + 2 = a + i' + j + i + 1 by omega, ← hT', ← hS₀] at htop
  rw [htop]
  refine s4.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (s5.trans ?_) hH0
  -- `(1 + 2 b η) ^ n ≤ 1 + ε`
  obtain ⟨z, hz⟩ : ∃ z, z = 2 * ((19 / 20 : ℝ) ^ i / 9) * (18 * ρ) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hz1 : z ≤ 4 * ρ := by
    have h1 : (19 / 20 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 hρ0
    rw [hz]
    linarith only [this]
  rw [← hz]
  have h1 : (1 + z) ^ #S₀ ≤ Real.exp (#S₀ * z) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp z]) _
  have h2 : #S₀ * z ≤ ε / 2 := by
    have h3 := mul_le_mul_of_nonneg_right hS₀n hz0
    have h4 := mul_le_mul_of_nonneg_left hz1 (by linarith : (0 : ℝ) ≤ n)
    linarith only [h3, h4, hρn, hε]
  have h3 : Real.exp (ε / 2) ≤ 1 + ε := by
    have h4 := Real.add_one_le_exp (-(ε / 2))
    rw [Real.exp_neg] at h4
    have h5 := Real.exp_pos (ε / 2)
    have h6 := mul_le_mul_of_nonneg_right h4 h5.le
    rw [inv_mul_cancel₀ h5.ne'] at h6
    nlinarith only [h6, hε, hε1, h5]
  exact (h1.trans (Real.exp_le_exp.2 h2)).trans h3

end BrickWalls

open StrongDesign BrickWalls
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Weak relative-error `k`-designs from one-dimensional brickwork, with the sharp rate**: the proof of
`BrickworkWeakRelSharp`. -/
theorem brickworkWeakRelSharp : BrickworkWeakRelSharp := by
  intro n q k s T ε hq hn hk hε hε1 hT
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hrate := fifth_le_brickRate hq
  change Real.log (n / ε) / brickRate q + _ + _ ≤ _ at hT
  -- the two halves
  have hhalf : ∀ T' : ℕ, T ≤ 2 * T' + 1 → Real.log (n / ε) / (2 * brickRate q) + 80 * Real.log (1 + Real.log (n / ε)) +
      420 + 303000000 * (k * Real.log (2 * k) * Real.log q) ^ 2 ≤ T' := fun T' hT' => by
    have hT'' : (T : ℝ) ≤ 2 * T' + 1 := by exact_mod_cast hT'
    have hP : 9 / 100 ≤ (k * Real.log (2 * k) * Real.log q) ^ 2 := by
      have hlog2 := Real.log_two_gt_d9
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
      have h2 : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log two_pos (by linarith)
      have h3 : 6 / 10 ≤ k * Real.log (2 * k) := by nlinarith only [hk1, h2, hlog2]
      have h4 : 3 / 10 ≤ k * Real.log (2 * k) * Real.log q := by nlinarith only [h3, h1, hlog2]
      have := pow_le_pow_left₀ (by norm_num) h4 2
      norm_num at this ⊢
      exact this
    have e : Real.log (n / ε) / (2 * brickRate q) = Real.log (n / ε) / brickRate q / 2 := by
      rw [div_div, mul_comm (brickRate q)]
    rw [e]
    linarith only [hT, hT'', hP]
  obtain ⟨T₁, T₂, rfl, h1, h2⟩ : ∃ T₁ T₂, T = T₁ + T₂ ∧ T ≤ 2 * T₁ + 1 ∧ T ≤ 2 * T₂ + 1 :=
    ⟨T / 2, T - T / 2, by omega, by omega, by omega⟩
  refine (isRelativeDesign_circuitLaw_iff (by omega) _ k ε).2
    ((forall_relDesignLe_iff_weakRelLe (q := q) _ k ε).1 fun t ht => ?_)
  refine relDesignLe_of_hsN (l₁ := chainBrickwork n s T₁) (l₂ := chainBrickwork n (s + T₁) T₂)
    ((List.ofFn_get _).trans ?_) hε.le fun l hmem Y hY => ?_
  · unfold chainBrickwork
    rw [List.range_add, List.flatMap_append, List.flatMap_map]
    simp only [add_assoc]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact hsN_chainBrickwork_half hq hn hk hε hε1 (hhalf T₁ h1) ht _ hY
    · rw [chanList_chainBrickwork_reverse]
      exact hsN_chainBrickwork_half hq hn hk hε hε1 (hhalf T₂ h2) ht _ hY

end StrongKDesign

end
