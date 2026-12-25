import Misc.Designs.Sharpenings.Merge.BrickworkStatement
import Misc.Designs.Sharpenings.Merge.EveryCircuit
import Misc.Designs.Sharpenings.Merge.Walls

/-!
# Weak relative-error `k`-designs from one-dimensional brickwork: proof

## Main results

* `MergeRecC.brick_start`: a number of layers that depends only on the start cost `Λ` gives `K ≤ exp (w / 10)` for the
  partitions whose `w` walls are at the gates of the last layer.
* `MergeRecC.brick_decay`: from then on `K ≤ (1 + x) ^ w`, and a layer changes `x` into `(1 - c) (2 x + x²)`.
* **`relKDesignBrickwork`**: the proof of `RelKDesignBrickwork`.

## Proof

The potential is the number `w` of walls (`Walls.lean`). In the first phase the bound is `exp (β + w / 20)`, where
`β = Λ (2 τ + 1) w₀` for `τ` layers and a final partition with `w₀` walls: the walls that `τ` layers can produce are
within the distance `τ` of these. One layer changes `β` into `(1 - 1 / (800 Λ)) β`. After `τ = 800 Λ (24 + 4 log Λ)`
layers `β ≤ w₀ / 20`. This number does not depend on `n`, since `w₀` is a factor of both sides.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} {c : ℝ}

/-- The number of edges within the distance `d` of a set `S` is at most `(2 d + 1) |S|`. -/
theorem card_near_le {m d : ℕ} {S X : Finset (Fin m)} (h : ∀ i ∈ X, ∃ s ∈ S, s.1 ≤ i.1 + d ∧ i.1 ≤ s.1 + d) :
    X.card ≤ (2 * d + 1) * S.card := by
  refine (Finset.card_le_card (t := S.biUnion fun s => Finset.univ.filter fun i => s.1 ≤ i.1 + d ∧ i.1 ≤ s.1 + d)
    fun i hi => ?_).trans ((Finset.card_biUnion_le_card_mul _ _ (2 * d + 1) fun s _ => ?_).trans_eq (mul_comm _ _))
  · obtain ⟨s, hs, h⟩ := h i hi
    exact Finset.mem_biUnion.2 ⟨s, hs, by simpa using h⟩
  · refine (Finset.card_le_card_of_injOn (t := Finset.Icc (s.1 - d) (s.1 + d)) (fun i => i.1) (fun i hi => ?_)
      fun _ _ _ _ h => Fin.ext h).trans (by rw [Nat.card_Icc]; omega)
    have hi : s.1 ≤ i.1 + d ∧ i.1 ≤ s.1 + d := by simpa using hi
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega

/-- **First phase.** After `τ` layers `K ≤ exp ((1 - 1 / (800 Λ)) ^ τ (2 τ + 1) Λ w + w / 20)` for every partition whose
`w` walls are at the gates of the last layer. -/
theorem MergeRecC.brick_start (hK : MergeRecC c K) (hc : 11 / 20 ≤ c) (hc1 : c ≤ 1) (hn : 1 ≤ n) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hidx : ∀ l P, ValidP P → K l P ≤ Real.exp (Λ * (nBlocks P - 1))) {τ r : ℕ} {l : List (Edge n)}
    (hl : BrickWord n τ r l) {P : List (Finset (Fin n))} (hP : ValidP P) (hr : ∀ i ∈ walls P, i.1 % 2 = r % 2) :
    K l P ≤ Real.exp ((1 - 1 / (800 * Λ)) ^ τ * (Λ * ((2 * τ + 1) * (walls P).card)) + 1 / 20 * (walls P).card) := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / (800 * Λ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsΛ : s * Λ = 1 / 800 := by rw [hs]; field_simp
  have hs1 : s ≤ 1 / 800 := by rw [← hsΛ]; exact le_mul_of_one_le_right hs0.le hΛ
  have hidx' : ∀ l P, ValidP P → K l P ≤ Real.exp (Λ * (walls P).card) := fun l P hP =>
    (hidx l P hP).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by
      have : (nBlocks P : ℝ) ≤ (walls P).card + 1 := by exact_mod_cast nBlocks_le_card_walls hP hn
      linarith only [this]) hΛ0.le))
  rw [← hs]
  -- the same for all partitions with walls near those of `P`
  have key : ∀ t d r l, t + d ≤ τ → BrickWord n t r l → ∀ P', ValidP P' →
      (∀ i ∈ walls P', i.1 % 2 = r % 2 ∧ ∃ s ∈ walls P, s.1 ≤ i.1 + d ∧ i.1 ≤ s.1 + d) →
      K l P' ≤ Real.exp ((1 - s) ^ t * (Λ * ((2 * τ + 1) * (walls P).card)) + 1 / 20 * (walls P').card) := by
    intro t
    induction t with
    | zero =>
      intro d r l hd _ P' hP' h
      refine (hidx' l P' hP').trans (Real.exp_le_exp.2 ?_)
      have h1 : ((walls P').card : ℝ) ≤ (2 * τ + 1) * (walls P).card := by
        have h2 : (walls P').card ≤ (2 * τ + 1) * (walls P).card :=
          (card_near_le fun i hi => (h i hi).2).trans (Nat.mul_le_mul_right _ (by omega))
        exact_mod_cast h2
      rw [pow_zero, one_mul]
      exact (mul_le_mul_of_nonneg_left h1 hΛ0.le).trans (le_add_of_nonneg_right (by positivity))
    | succ t ih =>
      intro d r l hd hl P' hP' h
      obtain ⟨l', I, rfl, hl', hnd, hI⟩ := hl
      have hx : 0 ≤ (1 - s) ^ t * (Λ * ((2 * τ + 1) * (walls P).card)) :=
        mul_nonneg (pow_nonneg (by linarith only [hs1]) _) (by positivity)
      have ih := ih (d + 1) (r + 1) l' (by omega) hl'
      rw [pow_succ', mul_assoc]
      generalize (1 - s) ^ t * (Λ * ((2 * τ + 1) * (walls P).card)) = x at *
      by_cases h3 : x ≤ 2 * Λ * (walls P').card
      · have h1 := hK.layer (by linarith only [hc]) hc1 (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 20))
          (Real.exp_pos x).le (l := l')
          (D := fun i => i.1 % 2 = (r + 1) % 2 ∧ ∃ s ∈ walls P, s.1 ≤ i.1 + (d + 1) ∧ i.1 ≤ s.1 + (d + 1))
          (fun P' hP' h => (ih P' hP' h).trans_eq (by rw [Real.exp_add, ← Real.exp_nat_mul, mul_comm (1 / 20 : ℝ)]))
          (r := r % 2) I hnd (fun i hi => (hI i).1 hi) P' hP' fun i hi =>
          ⟨fun hiI => absurd ((hI i).2 (h i hi).1) hiI, fun _ j hj => by
            obtain ⟨h1, s, hs, h2⟩ := h i hi
            exact ⟨by omega, s, hs, by omega⟩⟩
        refine h1.trans ?_
        rw [Finset.prod_congr rfl fun i hi => ite_eq_left ((hI i).2 (h i hi).1), Finset.prod_const]
        have h4 : c + (1 - c) * Real.exp (1 / 20) ^ 2 ≤ Real.exp (1 / 20 - 1 / 400) := by
          have h5 := mul_le_mul_of_nonneg_left (merge_exp_avg_le hc (by norm_num : (0 : ℝ) ≤ 1 / 20) le_rfl)
            (Real.exp_pos (1 / 20)).le
          rw [← Real.exp_add] at h5
          have h6 : Real.exp (1 / 20) * Real.exp (-(1 / 20)) = 1 := by rw [← Real.exp_add]; norm_num
          refine (le_of_eq ?_).trans (h5.trans_eq (by norm_num))
          linear_combination (-c) * h6
        calc _ ≤ Real.exp x * Real.exp (1 / 20 - 1 / 400) ^ (walls P').card :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (by linarith only [hc])
                (mul_nonneg (by linarith only [hc1]) (sq_nonneg _))) h4 _) (Real.exp_pos x).le
          _ ≤ _ := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]
              refine Real.exp_le_exp.2 ?_
              have h7 := mul_le_mul_of_nonneg_left h3 hs0.le
              have h8 : s * (2 * Λ * (walls P').card) = (walls P').card / 400 := by
                linear_combination 2 * ((walls P').card : ℝ) * hsΛ
              linarith only [h7, h8]
      · refine (hidx' _ P' hP').trans (Real.exp_le_exp.2 ?_)
        have h4 := mul_le_mul_of_nonneg_right hs1 hx
        linarith only [h3, h4, hx, Nat.cast_nonneg (α := ℝ) (walls P').card]
  exact key τ 0 r l (by omega) hl P hP fun i hi => ⟨hr i hi, i, hi, by omega, by omega⟩

/-- `800 Λ (24 + 4 log Λ)` layers are enough for the first phase. -/
theorem brick_start_count {Λ : ℝ} (hΛ : 1 ≤ Λ) {τ : ℕ} (hτ : 800 * Λ * (24 + 4 * Real.log Λ) ≤ τ) :
    (1 - 1 / (800 * Λ)) ^ τ * (Λ * (2 * τ + 1)) ≤ 1 / 20 := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hlog := Real.log_nonneg hΛ
  obtain ⟨u, hu⟩ : ∃ u, u = τ / (800 * Λ) := ⟨_, rfl⟩
  have hτu : (τ : ℝ) = 800 * Λ * u := by rw [hu]; field_simp
  have hu1 : 24 + 4 * Real.log Λ ≤ u := by
    rw [hτu] at hτ
    exact le_of_mul_le_mul_left hτ (by positivity)
  have h1 := iter_pow_le (c := 1 / (800 * Λ)) (N := τ) (L := u) (by positivity)
    ((div_le_one (by positivity)).2 (by linarith only [hΛ])) (by rw [div_div_eq_mul_div, div_one, hτu, mul_comm])
  -- `exp (- u)` is at most `exp (- u / 2) / (96000 Λ²)`
  have h2 : 96000 * Λ ^ 2 ≤ Real.exp (u / 2) := by
    have h3 : (96000 : ℝ) ≤ Real.exp 12 := by
      have h4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 12
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4 ⊢
      linarith only [h4]
    calc 96000 * Λ ^ 2 ≤ Real.exp 12 * Λ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = Real.exp (12 + 2 * Real.log Λ) := by
          rw [Real.exp_add, mul_comm 2, ← Real.rpow_natCast, Real.rpow_def_of_pos hΛ0]
          norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith only [hu1])
  have h3 := Real.add_one_le_exp (u / 2)
  have h4 : Real.exp (-u) * (Real.exp (u / 2) * Real.exp (u / 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  have h5 : 2 * (τ : ℝ) + 1 ≤ 2400 * Λ * (2 * Real.exp (u / 2)) := by
    have h6 := mul_le_mul_of_nonneg_left (by linarith only [h3] : u ≤ 2 * Real.exp (u / 2)) hΛ0.le
    have h7 := one_le_mul_of_one_le_of_one_le hΛ (by linarith only [hu1, hlog] : 1 ≤ u)
    rw [hτu]
    linarith only [h6, h7]
  calc _ ≤ Real.exp (-u) * (Λ * (2400 * Λ * (2 * Real.exp (u / 2)))) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h5 hΛ0.le) (by positivity) (Real.exp_pos _).le
    _ = 96000 * Λ ^ 2 * (Real.exp (-u) * Real.exp (u / 2)) / 20 := by ring
    _ ≤ Real.exp (u / 2) * (Real.exp (-u) * Real.exp (u / 2)) / 20 := by
        have := mul_le_mul_of_nonneg_right h2 (mul_pos (Real.exp_pos (-u)) (Real.exp_pos (u / 2))).le
        linarith only [this]
    _ = 1 / 20 := by linear_combination h4 / 20

/-- **Second phase.** After `t` further layers `K ≤ (1 + x) ^ w` with `x ≤ (2 f) ^ t / 2`, where `f = 1 - c` is the
weight of a failed merge. -/
theorem MergeRecC.brick_decay (hK : MergeRecC c K) (hc : 11 / 20 ≤ c) (hc1 : c ≤ 1) (hn : 1 ≤ n) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hidx : ∀ l P, ValidP P → K l P ≤ Real.exp (Λ * (nBlocks P - 1))) {τ : ℕ}
    (hτ : 800 * Λ * (24 + 4 * Real.log Λ) ≤ τ) (t : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ 5 * x < 1 ∧ x ≤ (2 * (1 - c)) ^ t / 2 * (1 - 5 * x) ∧ ∀ r l, BrickWord n (τ + t) r l →
      ∀ P, ValidP P → (∀ i ∈ walls P, i.1 % 2 = r % 2) → K l P ≤ (1 + x) ^ (walls P).card := by
  induction t with
  | zero =>
    have h1 := Real.add_one_le_exp (1 / 10 : ℝ)
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := (1 / 10 : ℝ)) (by norm_num [abs_le]))).2
    refine ⟨Real.exp (1 / 10) - 1, by linarith only [h1], by linarith only [h2], by
      rw [pow_zero]; linarith only [h2], fun r l hl P hP hr => ?_⟩
    rw [Nat.add_zero] at hl
    refine (hK.brick_start hc hc1 hn hΛ hidx hl hP hr).trans ?_
    rw [add_sub_cancel, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_right (brick_start_count hΛ hτ) (Nat.cast_nonneg (α := ℝ) (walls P).card)
    generalize (1 - 1 / (800 * Λ)) ^ τ = p at *
    linarith only [h3]
  | succ t ih =>
    obtain ⟨x, hx0, hx1, hx, ih⟩ := ih
    have hf0 : 0 ≤ 1 - c := by linarith only [hc1]
    have hx2 := mul_nonneg hx0 hx0
    have h1 : (1 - c) * (2 * x + x ^ 2) ≤ x := by
      have h2 := mul_le_mul_of_nonneg_right (by linarith only [hc] : 1 - c ≤ 9 / 20)
        (by positivity : 0 ≤ 2 * x + x ^ 2)
      have h3 := mul_le_mul_of_nonneg_left hx1.le hx0
      linarith only [h2, h3, hx0]
    refine ⟨(1 - c) * (2 * x + x ^ 2), by positivity, by linarith only [h1, hx1], ?_, ?_⟩
    · generalize hx' : (1 - c) * (2 * x + x ^ 2) = x' at *
      have h5 : 0 < 1 - 5 * x := by linarith only [hx1]
      refine le_of_mul_le_mul_right ?_ h5
      have h6 := mul_le_mul_of_nonneg_left hx (mul_nonneg hf0 (by linarith only [h1, hx1] : 0 ≤ 1 - 5 * x'))
      have h7 : x' * (1 - 5 * x) ≤ 2 * ((1 - c) * (1 - 5 * x') * x) := by
        have h8 : 0 ≤ (1 - c) * (x * (x * (9 - 20 * (1 - c))) + x * (x * (x * (5 - 10 * (1 - c))))) := by
          have h9 : 0 ≤ 9 - 20 * (1 - c) := by linarith only [hc]
          have h10 : 0 ≤ 5 - 10 * (1 - c) := by linarith only [hc]
          positivity
        rw [← hx']
        linarith only [h8]
      rw [pow_succ]
      linarith only [h6, h7]
    · intro r l hl P hP hr
      obtain ⟨l', I, rfl, hl', hnd, hI⟩ := hl
      have h2 := hK.layer (by linarith only [hc]) hc1 (by linarith only [hx0] : 1 ≤ 1 + x) zero_le_one (l := l')
        (D := fun i => i.1 % 2 = (r + 1) % 2) (fun P hP h => (ih (r + 1) l' hl' P hP h).trans_eq (one_mul _).symm)
        (r := r % 2) I hnd (fun i hi => (hI i).1 hi) P hP fun i hi =>
        ⟨fun hiI => absurd ((hI i).2 (hr i hi)) hiI, fun _ j hj => by have := hr i hi; omega⟩
      rw [Finset.prod_congr rfl fun i hi => ite_eq_left ((hI i).2 (hr i hi)), Finset.prod_const, one_mul] at h2
      refine h2.trans_eq ?_
      congr 1
      ring

/-- After the two phases and one more layer `K` is at most `1 + ε` at the partition into single sites. -/
theorem MergeRecC.brick_le (hK : MergeRecC c K) (hc : 11 / 20 ≤ c) (hc1 : c ≤ 1) (hn : 1 ≤ n) {Λ ε : ℝ} (hΛ : 1 ≤ Λ)
    (hidx : ∀ l P, ValidP P → K l P ≤ Real.exp (Λ * (nBlocks P - 1))) (hε : 0 < ε) (hε1 : ε ≤ 1) {τ t r : ℕ}
    (hτ : 800 * Λ * (24 + 4 * Real.log Λ) ≤ τ) (ht : (2 * (1 - c)) ^ t ≤ ε / n) {l : List (Edge n)}
    (hl : BrickWord n (τ + t + 1) r l) : K l (singlesP n) ≤ 1 + ε := by
  obtain ⟨x, hx0, hx1, hx, H⟩ := hK.brick_decay hc hc1 hn hΛ hidx hτ t
  obtain ⟨l', I, rfl, hl', hnd, hI⟩ := hl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := hK.layer (by linarith only [hc]) hc1 (by linarith only [hx0] : 1 ≤ 1 + x) zero_le_one (l := l')
    (D := fun i => i.1 % 2 = (r + 1) % 2) (fun P hP h => (H (r + 1) l' hl' P hP h).trans_eq (one_mul _).symm)
    (r := r % 2) I hnd (fun i hi => (hI i).1 hi) _ (validP_singlesP n) fun i _ =>
    ⟨fun hiI => by rw [hI] at hiI; omega, fun hiI j hj => by rw [hI] at hiI; omega⟩
  rw [one_mul] at h2
  have h3 : c + (1 - c) * (1 + x) ^ 2 ≤ 1 + x := by
    have h4 := mul_le_mul_of_nonneg_right (by linarith only [hc] : 1 - c ≤ 9 / 20) (by positivity : 0 ≤ 2 * x + x ^ 2)
    have h5 := mul_le_mul_of_nonneg_left hx1.le hx0
    linarith only [h4, h5, hx0]
  have h6 : ∏ i ∈ walls (singlesP n), (if i ∈ I then c + (1 - c) * (1 + x) ^ 2 else 1 + x) ≤ (1 + x) ^ n := by
    refine (Finset.prod_le_prod₀ (g := fun _ => 1 + x) (fun i _ => ?_) fun i _ => ?_).trans
      ((Finset.prod_const _).trans_le (pow_le_pow_right₀ (by linarith only [hx0]) ?_))
    · split_ifs
      exacts [add_nonneg (by linarith only [hc]) (mul_nonneg (by linarith only [hc1]) (sq_nonneg _)),
        by linarith only [hx0]]
    · split_ifs
      exacts [h3, le_rfl]
    · exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; omega)
  have h7 : n * x ≤ ε / 2 := by
    have h8 : x ≤ ε / n / 2 := by
      have h9 : 0 ≤ (2 * (1 - c)) ^ t := pow_nonneg (by linarith only [hc1]) _
      have h10 := mul_nonneg h9 hx0
      linarith only [hx, ht, h10]
    calc n * x ≤ n * (ε / n / 2) := mul_le_mul_of_nonneg_left h8 hn0.le
      _ = ε / 2 := by field_simp
  have h11 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ε / 2) (by
    rw [abs_of_nonneg (by positivity)]; linarith only [hε1]))).2
  have h12 := mul_le_mul_of_nonneg_left hε1 hε.le
  calc _ ≤ (1 + x) ^ n := h2.trans h6
    _ ≤ Real.exp x ^ n := pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp x]) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul x n).symm
    _ ≤ Real.exp (ε / 2) := Real.exp_le_exp.2 h7
    _ ≤ 1 + ε := by linarith only [h11, h12, hε]

/-! ## The design theorem -/

/-- The rate per layer is positive, and `exp (- brickworkRate q)` is twice the weight of a failed merge. -/
theorem brickworkRate_spec {q : ℕ} (hq : 2 ≤ q) :
    0 < brickworkRate q ∧ 2 * (1 - (1 - mergeLoss q)) = Real.exp (-brickworkRate q) := by
  unfold brickworkRate mergeLoss
  split_ifs with h
  · refine ⟨Real.log_pos (by norm_num), ?_⟩
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  · have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    refine ⟨Real.log_pos (by nlinarith only [h3]), ?_⟩
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
    ring

/-- **Norm bound after layers of brickwork.** For every `t ≤ k` and every PSD matrix the squared norm after the gate
twirls is at most `1 + ε` times the squared norm after the global Haar twirl. -/
theorem hsN_chanList_brick_le {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {τ s r : ℕ} (hτ : 800 * brickworkStart q k * (24 + 4 * Real.log (brickworkStart q k)) ≤ τ)
    (hs : (Real.log n + Real.log (1 / ε)) / brickworkRate q ≤ s) {l : List (Edge n)} (hl : BrickWord n (τ + s + 1) r l)
    {t : ℕ} (ht : t ≤ k)
    {Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ} (hY : Y.PosSemidef) :
    hsN (chanList t 0 _ l Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hΛ : 1 ≤ brickworkStart q k := by
    have h1 := relKappa_log_le hq hk
    rw [brickworkStart, Real.logb]
    linarith only [h1, Real.log_nonneg (one_le_relKappa (k := k) (by omega : 1 ≤ q))]
  have hidx := fun l P (hP : ValidP P) => procK_le_exp hq hk (by omega) ht hY l hP
  rw [← Real.logb, ← brickworkStart] at hidx
  generalize brickworkStart q k = Λ at *
  have hτ1 : 1 ≤ τ := by
    have h1 := Real.log_nonneg hΛ
    have h2 : (1 : ℝ) ≤ τ := le_trans (by
      have := one_le_mul_of_one_le_of_one_le hΛ (by linarith only [h1] : 1 ≤ 24 + 4 * Real.log Λ)
      linarith only [this]) hτ
    exact_mod_cast h2
  have hfin : procK t (Fin t → Reg n q) Y l (singlesP n) = hsN (chanList t 0 _ l Y) := by
    unfold procK
    rw [partCE_chanList_singlesP t _ (BrickWord.touch hn (T := τ + s - 1)
      (by rwa [show τ + s - 1 + 2 = τ + s + 1 by omega]))]
  rcases (hsN_nonneg (haarCE t 0 (Fin t → Reg n q) Y)).eq_or_lt with h0 | h0
  · have h := hidx l _ (validP_singlesP n)
    rw [hfin, ← h0, mul_zero] at h
    rw [← h0, mul_zero]
    exact h
  · obtain ⟨hr, hrate⟩ := brickworkRate_spec hq
    have hf := mergeLoss_le hq
    have hdecay : (2 * (1 - (1 - mergeLoss q))) ^ s ≤ ε / n := by
      rw [hrate, ← Real.exp_nat_mul, ← Real.exp_log (div_pos hε hn0)]
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ hr] at hs
      rw [Real.log_div hε.ne' hn0.ne']
      rw [one_div, Real.log_inv] at hs
      linarith only [hs]
    have h := ((mergeRecursionBound n q t (Fin t → Reg n q) Y hq).const_mul (inv_nonneg.2 h0.le)).brick_le
      (by linarith only [hf]) (by linarith only [mergeLoss_nonneg q]) (by omega) hΛ
      (fun l P hP => by rw [inv_mul_le_iff₀ h0, mul_comm]; exact hidx l P hP) hε hε1 hτ hdecay hl
    rwa [inv_mul_le_iff₀ h0, hfin, mul_comm] at h

/-- **Weak relative-error `k`-designs from one-dimensional brickwork**: the proof of `RelKDesignBrickwork`. -/
theorem relKDesignBrickwork : RelKDesignBrickwork := by
  intro n q k s T ε hq hk hn hε hε1 hT
  refine (isRelativeDesign_circuitLaw_iff (by omega) _ k ε).2
    ((forall_relDesignLe_iff_weakRelLe (q := q) _ k ε).1 fun t ht => ?_)
  have hΛ : 1 ≤ brickworkStart q k := by
    have h1 := relKappa_log_le hq hk
    rw [brickworkStart, Real.logb]
    linarith only [h1, Real.log_nonneg (one_le_relKappa (k := k) (by omega : 1 ≤ q))]
  have hlogΛ := Real.log_nonneg hΛ
  have hr := (brickworkRate_spec hq).1
  have hA : 0 ≤ 800 * brickworkStart q k * (24 + 4 * Real.log (brickworkStart q k)) := by positivity
  have hB : 0 ≤ (Real.log n + Real.log (1 / ε)) / brickworkRate q :=
    div_nonneg (add_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by rwa [one_le_div hε]))) hr.le
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ, τ = ⌈800 * brickworkStart q k * (24 + 4 * Real.log (brickworkStart q k))⌉₊ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈(Real.log n + Real.log (1 / ε)) / brickworkRate q⌉₊ := ⟨_, rfl⟩
  have hτ1 : _ ≤ (τ : ℝ) := hτ ▸ Nat.le_ceil _
  have ha1 : _ ≤ (a : ℝ) := ha ▸ Nat.le_ceil _
  have hle : (τ + a + 1) + (τ + a + 1) ≤ T := by
    have h1 : (τ : ℝ) ≤ _ := hτ ▸ (Nat.ceil_lt_add_one hA).le
    have h2 : (a : ℝ) ≤ _ := ha ▸ (Nat.ceil_lt_add_one hB).le
    have h3 : (((τ + a + 1) + (τ + a + 1) : ℕ) : ℝ) ≤ T := by
      push_cast
      rw [mul_div_assoc] at hT
      linarith only [h1, h2, hT, hΛ, mul_nonneg (zero_le_one.trans hΛ) hlogΛ]
    exact_mod_cast h3
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine relDesignLe_of_hsN (l₁ := chainBrickwork n s (τ + a + 1))
    (l₂ := chainBrickwork n (s + (τ + a + 1)) (τ + (a + b) + 1))
    ((List.ofFn_get _).trans (by rw [← chainBrickwork_add]; congr 1; omega)) hε.le fun l hmem Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact hsN_chanList_brick_le hq hk hn hε hε1 hτ1 ha1 (brickWord_chainBrickwork n s _ _ rfl) ht hY
  · exact hsN_chanList_brick_le hq hk hn hε hε1 hτ1
      (ha1.trans (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) b]))
      (brickWord_reverse n _ _ _ rfl) ht hY

end StrongKDesign

end
