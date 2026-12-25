import Misc.Designs.Sharpenings.Sharp1D.Jump

/-!
# From the layers to a bound for all walls

Fix a matrix `Y` and let `K T S` be the squared norm after `T` layers of brickwork and the twirl of the intervals between
the walls `S`, and `H` the squared norm after the global Haar twirl. The number of layers is divided into four parts, from
the first layer to the last one.

## Main results

* `start_le`: from `K T S ≤ H κ ^ |S|` to `K T S ≤ H (10/9) ^ |S|`, in a number of layers that depends on `κ` only.
* `decay_le`: then `K (T + i) S ≤ H (1 + x) ^ |S|` with `x = (19/20) ^ i / 9`.
* **`hsN_jump_le`**, `jump_le`: `j` layers whose rate is the exact one. Every run of walls disappears with weight `1 - r ^ (2 j)`,
  so `K` is bounded by `runSum`, with a factor of order `r ^ (2 j)` for every run.
* `top_le`: in the last layers the weight of a wall in `runSum` decays by `19/20` per layer.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.BrickWalls

open StrongDesign

/-! ## The real recursion of one layer -/

section Real

variable {K : ℕ → Finset ℤ → ℝ} {s : ℕ} {H : ℝ}

/-- **The first layers.** Let `y = 1 / (200 (1 + log κ))`. As soon as `(1 - y) ^ T (T + 1) log κ ≤ 1/101`, the bound `κ`
per wall has improved to `10/9`. -/
theorem start_le (hrec : ∀ T S, Par (s + T + 1) S → K (T + 1) S ≤ coinAvg (9 / 20) S fun A => K T (dil A))
    (hH : 0 ≤ H) {κ : ℝ} (hκ : 1 ≤ κ) (hK : ∀ T S, K T S ≤ H * κ ^ #S) {T : ℕ}
    (hT : (1 - 1 / (200 * (1 + Real.log κ))) ^ T * ((T + 1) * Real.log κ) ≤ 1 / 101) {S : Finset ℤ}
    (hS : Par (s + T) S) : K T S ≤ H * (10 / 9) ^ #S := by
  have hl := Real.log_nonneg hκ
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / (200 * (1 + Real.log κ)) := ⟨_, rfl⟩
  have hyl : y * (1 + Real.log κ) = 1 / 200 := by rw [hy]; field_simp
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 / 200 := by nlinarith only [hyl, mul_nonneg hy0.le hl]
  have key : ∀ (T : ℕ) (M : ℝ) (S : Finset ℤ), Par (s + T) S → (#(dil^[T] S) : ℝ) ≤ M →
      K T S ≤ H * (Real.exp ((1 - y) ^ T * (M * Real.log κ)) * (11 / 10) ^ #S) := by
    have hpow : ∀ S : Finset ℤ, κ ^ #S = Real.exp (#S * Real.log κ) := fun S => by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    have h1 : ∀ S : Finset ℤ, (1 : ℝ) ≤ (11 / 10) ^ #S := fun S => one_le_pow₀ (by norm_num)
    intro T M
    induction T with
    | zero =>
      intro S _ hM
      refine (hK 0 S).trans (mul_le_mul_of_nonneg_left ?_ hH)
      rw [hpow, pow_zero, one_mul]
      exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hM hl)).trans
        (le_mul_of_one_le_right (Real.exp_pos _).le (h1 S))
    | succ T ih =>
      intro S hS hM
      set B := (1 - y) ^ T * (M * Real.log κ) with hB
      have eB : (1 - y) ^ (T + 1) * (M * Real.log κ) = (1 - y) * B := by rw [hB, pow_succ]; ring
      rw [eB]
      by_cases hc : #S * Real.log κ ≤ (1 - y) * B
      · refine (hK _ S).trans (mul_le_mul_of_nonneg_left ?_ hH)
        rw [hpow]
        exact (Real.exp_le_exp.2 hc).trans (le_mul_of_one_le_right (Real.exp_pos _).le (h1 S))
      · have hstep : ∀ A ⊆ S, K T (dil A) ≤ H * Real.exp B * (121 / 100) ^ #A := by
          intro A hA
          have hiter : dil^[T] (dil A) ⊆ dil^[T + 1] S := by
            rw [Function.iterate_succ_apply]
            exact (show Monotone dil from fun _ _ h => dil_mono h).iterate T (dil_mono hA)
          refine (ih (dil A) (Par.dil (hS.mono hA))
            ((Nat.cast_le.2 (card_le_card hiter)).trans hM)).trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hH
          refine (pow_le_pow_right₀ (by norm_num) (card_dil_le A)).trans (le_of_eq ?_)
          rw [pow_mul]
          norm_num
        have h2 := (hrec T S hS).trans (coinAvg_mono (by norm_num) (by norm_num) hstep)
        have e1 : (coinAvg (9 / 20) S fun A => H * Real.exp B * (121 / 100) ^ #A) =
            H * Real.exp B * (2189 / 2000) ^ #S := by
          have h3 := coinAvg_add_mul (9 / 20) (H * Real.exp B) S (fun _ => 0) fun A => (121 / 100 : ℝ) ^ #A
          have h4 : coinAvg (9 / 20) S (fun _ => 0) = 0 := by simp [coinAvg]
          rw [h4, coinAvg_pow] at h3
          simp only [zero_add] at h3
          rw [h3]
          norm_num
        rw [e1, mul_assoc] at h2
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ hH)
        have h5 : (2189 / 2000 : ℝ) ^ #S ≤ Real.exp (-(#S / 200)) * (11 / 10) ^ #S := by
          have h6 : (199 / 200 : ℝ) ≤ Real.exp (-(1 / 200)) := by
            have := Real.add_one_le_exp (-(1 / 200) : ℝ); linarith
          have h7 : Real.exp (-(#S / 200 : ℝ)) = Real.exp (-(1 / 200)) ^ #S := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [h7, ← mul_pow]
          refine pow_le_pow_left₀ (by norm_num) ?_ _
          linarith
        have h8 : y * B ≤ #S / 200 := by
          have h9 : B ≤ #S * (1 + Real.log κ) := by
            by_contra h10
            have h11 : (1 - y) * (#S * (1 + Real.log κ)) ≤ (1 - y) * B :=
              mul_le_mul_of_nonneg_left (not_le.1 h10).le (by linarith)
            have h12 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
            have h13 : (1 - y) * (#S * (1 + Real.log κ)) = #S * Real.log κ + #S * (199 / 200) := by
              linear_combination (-(#S : ℝ)) * hyl
            linarith only [h11, h12, h13, hc]
          have := mul_le_mul_of_nonneg_left h9 hy0.le
          have h14 : y * (#S * (1 + Real.log κ)) = #S / 200 := by linear_combination (#S : ℝ) * hyl
          linarith only [this, h14]
        refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans ?_
        rw [← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
        linarith only [h8]
  refine (key T _ S hS (Nat.cast_le.2 (card_iterate_dil_le S T))).trans (mul_le_mul_of_nonneg_left ?_ hH)
  have e : (1 - y) ^ T * (((T + 1) * #S : ℕ) * Real.log κ) = #S * ((1 - y) ^ T * ((T + 1) * Real.log κ)) := by
    push_cast; ring
  rw [e, Real.exp_nat_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← hy] at hT
  have h1 := Real.exp_le_exp.2 hT
  have h2 : Real.exp (1 / 101) ≤ 101 / 100 := by
    have h3 := Real.add_one_le_exp (-(1 / 101) : ℝ)
    rw [Real.exp_neg] at h3
    have h4 := Real.exp_pos (1 / 101)
    have h5 := mul_le_mul_of_nonneg_right h3 h4.le
    rw [inv_mul_cancel₀ h4.ne'] at h5
    linarith
  linarith

/-- **The middle layers before the jump**: the excess over `1` of the factor per wall decays by `19/20` per layer. -/
theorem decay_le (hrec : ∀ T S, Par (s + T + 1) S → K (T + 1) S ≤ coinAvg (9 / 20) S fun A => K T (dil A))
    (hH : 0 ≤ H) {T : ℕ} (hT : ∀ S, Par (s + T) S → K T S ≤ H * (10 / 9) ^ #S) (i : ℕ) {S : Finset ℤ}
    (hS : Par (s + T + i) S) : K (T + i) S ≤ H * (1 + (19 / 20) ^ i / 9) ^ #S := by
  induction i generalizing S with
  | zero => exact (hT S hS).trans_eq (by norm_num)
  | succ i ih =>
    have hS' : Par (s + (T + i) + 1) S := by rwa [← add_assoc s T i]
    set x : ℝ := (19 / 20) ^ i / 9 with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 9 := by
      have : (19 / 20 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h1 : ∀ A ⊆ S, K (T + i) (dil A) ≤ 0 + H * ((1 + x) ^ 2) ^ #A := fun A hA => by
      rw [zero_add, ← pow_mul]
      exact (ih (by rw [add_assoc]; exact Par.dil (hS'.mono hA))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (card_dil_le A)) hH)
    have h2 := (hrec (T + i) S hS').trans (coinAvg_mono (by norm_num) (by norm_num) h1)
    have h4 : coinAvg (9 / 20) S (fun _ => 0) = 0 := by simp [coinAvg]
    rw [coinAvg_add_mul (9 / 20) H S (fun _ => 0), h4, coinAvg_pow, zero_add] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hH)
    have e : (19 / 20 : ℝ) ^ (i + 1) / 9 = 19 / 20 * x := by rw [hx, pow_succ]; ring
    rw [e]
    nlinarith only [hx0, hx1]

/-- `runSum` is monotone in the weight of an element. -/
theorem runSum_mono_weight {b b' η : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') (hη : 0 ≤ η) (G : ℕ) (p : ℤ) (S : Finset ℤ) :
    runSum b η G p S ≤ runSum b' η G p S :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbb _) (pow_nonneg hη _)

/-- **The last layers**: the weight of a wall decays by `19/20` per layer. -/
theorem top_le (hrec : ∀ T S, Par (s + T + 1) S → K (T + 1) S ≤ coinAvg (9 / 20) S fun A => K T (dil A))
    (hH : 0 ≤ H) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) {T G : ℕ}
    (hT : ∀ S p, Par (s + T) S → (∀ c ∈ S, p + G < c) → K T S ≤ H * runSum (1 / 9) η G p S) (i : ℕ) {S : Finset ℤ}
    {p : ℤ} (hS : Par (s + T + i) S) (hp : ∀ c ∈ S, p + (G + 2 * i : ℕ) < c) :
    K (T + i) S ≤ H * runSum ((19 / 20) ^ i / 9) η (G + 2 * i) p S := by
  induction i generalizing S p with
  | zero => exact (hT S p hS hp).trans_eq (by norm_num)
  | succ i ih =>
    have hS' : Par (s + (T + i) + 1) S := by rwa [← add_assoc s T i]
    set b : ℝ := (19 / 20) ^ i / 9 with hb
    have hb0 : 0 ≤ b := by positivity
    have hb1 : b ≤ 1 / 9 := by
      have : (19 / 20 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    push_cast at hp
    have h1 : ∀ A ⊆ S, K (T + i) (dil A) ≤ 0 + H * runSum b η (G + 2 * i) (p + 1) (dil A) := fun A hA => by
      rw [zero_add]
      refine ih (by rw [add_assoc]; exact Par.dil (hS'.mono hA)) fun c hc => ?_
      push_cast
      rcases mem_dil.1 hc with hc | hc <;> have := hp _ (hA hc) <;> omega
    have h2 := (hrec (T + i) S hS').trans (coinAvg_mono (by norm_num) (by norm_num) h1)
    have h4 : coinAvg (9 / 20) S (fun _ => 0) = 0 := by simp [coinAvg]
    rw [coinAvg_add_mul (9 / 20) H S (fun _ => 0), h4, zero_add] at h2
    have h3 := coinAvg_runSum_dil_le hb0 hη hη1 (by norm_num : (0 : ℝ) ≤ 9 / 20) (by norm_num) (G + 2 * i)
      (S := S) (p := p) (fun c hc d hd hcd => by have := hS c hc; have := hS d hd; omega)
      (fun c hc => by have := hp c hc; omega)
    refine h2.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) hH)
    refine runSum_mono_weight (by positivity) ?_ hη _ p S
    have e : (19 / 20 : ℝ) ^ (i + 1) / 9 = 19 / 20 * b := by rw [hb, pow_succ]; ring
    rw [e]
    nlinarith only [hb0, hb1]

end Real

/-! ## The jump -/

section Jump

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-- **The jump over `j` layers.** Suppose that before the jump every wall costs at most a factor `1 + x`, with `x` so small
that the `j + 1` descendants of a wall cost at most `1 + b / 2`. Then after the jump the bound is `runSum`, with a factor
`η` of order `r ^ (2 j)` for every run of walls. The runs are treated one after the other, from left to right, and `D` is
the set of the descendants of the runs that are done. -/
theorem hsN_jump_le (hq : 2 ≤ q) {j m : ℕ} (hj : 1 ≤ j) {Z : MatA} {H x b η : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x)
    (hZ : ∀ X, Par m X → hsN (wallCE t α X Z) ≤ H * (1 + x) ^ #X) (hb : 0 < b) (hb2 : b ≤ 2)
    (hxb : (1 + x) ^ (j + 1) ≤ 1 + b / 2) (hη1 : η ≤ 1)
    (hη : 2 * ((2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) ^ j ≤ b * η) {G : ℕ}
    (hG : ((2 * j : ℕ) : ℝ) * (2 / b + 1) ≤ G) (p : ℤ) :
    ∀ S D : Finset ℤ, Par (m + j) S → Par m D → (∀ d ∈ D, ∀ c ∈ S, d + j ≤ c) → (∀ c ∈ S, p + G < c) →
      hsN (wallCE t α (D ∪ S) (chanList t 0 α (coneWord n j S) Z)) ≤ H * (1 + x) ^ #D * runSum b η G p S := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ((2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) ^ j := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    have : b * η ≤ 2 := (mul_le_of_le_one_right hb.le hη1).trans hb2
    rw [← hρ] at hη
    linarith
  have hη0 : 0 ≤ η := by
    rw [← hρ] at hη
    exact nonneg_of_mul_nonneg_right (by linarith) hb
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro D hS hD hDS hp
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have e : coneWord n j ∅ = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by
        obtain ⟨i, ⟨c, hc, -⟩, -⟩ := mem_coneWord he
        exact absurd hc (notMem_empty c)
      rw [e, union_empty, runSum_empty, mul_one]
      exact hZ D hD
    -- the first run `insert a Γ` and the other walls `S'`
    obtain ⟨a, S₀, haS, hlt, rfl⟩ : ∃ a S₀, a ∉ S₀ ∧ (∀ c ∈ S₀, a < c) ∧ insert a S₀ = S :=
      ⟨S.min' hne, S.erase (S.min' hne), notMem_erase _ _, fun c hc => S.min'_lt_of_mem_erase_min' hne hc,
        insert_erase (S.min'_mem hne)⟩
    obtain ⟨Γ, S', rfl, hΓ, hsep⟩ := exists_chain (2 * j) S₀ a hlt
    push_cast at hsep
    have haΓ : a ∉ Γ := fun h => haS (mem_union_left _ h)
    have hsub : S' ⊆ insert a (Γ ∪ S') := subset_union_right.trans (subset_insert _ _)
    have hsubΓ : insert a Γ ⊆ insert a (Γ ∪ S') := insert_subset_insert _ subset_union_left
    have hss : S' ⊂ insert a (Γ ∪ S') := ⟨hsub, fun h => by
      have h1 := hsep a (mem_insert_self _ _) a (h (mem_insert_self _ _))
      omega⟩
    have hPΓ := hS.mono hsubΓ
    have hPS' := hS.mono hsub
    set F := dil^[j] (insert a Γ) with hF
    have hFS : ∀ d ∈ F, ∀ c ∈ S', d + j ≤ c := fun d hd c hc => by
      obtain ⟨c', hc', h1, h2⟩ := mem_iterate_dil j hd
      have := hsep c' hc' c hc
      omega
    have i1 := ih S' hss D hPS' hD (fun d hd c hc => hDS d hd c (hsub hc)) fun c hc => hp c (hsub hc)
    have i2 := ih S' hss (D ∪ F) hPS' (hD.union (hPΓ.iterate_dil j))
      (fun d hd c hc => (mem_union.1 hd).elim (fun hd => hDS d hd c (hsub hc)) fun hd => hFS d hd c hc)
      fun c hc => hp c (hsub hc)
    have h1 := hsN_cluster_le t α hq (D := D ∪ S') hPΓ (fun d hd => ?_) (chanList t 0 α (coneWord n j S') Z)
    swap
    · rcases mem_union.1 hd with hd | hd
      · exact Or.inl fun c hc => hDS d hd c (hsubΓ hc)
      · exact Or.inr fun c hc => by have := hsep c hc d hd; omega
    rw [← hρ, ← chanList_coneWord_union t α j hPΓ hPS' fun c hc c' hc' => (hsep c hc c' hc').le, insert_union,
      union_assoc, union_comm S', insert_union, ← hF, union_right_comm] at h1
    -- the comparison of the two sides
    obtain ⟨β, hβ⟩ : ∃ β, β = (1 + x) ^ (j + 1) - 1 := ⟨_, rfl⟩
    have hβ0 : 0 ≤ β := by rw [hβ]; linarith [one_le_pow₀ (n := j + 1) (by linarith : 1 ≤ 1 + x)]
    have hR := runSum_nonneg hb.le hη0 G p S'
    set R := runSum b η G p S'
    set w := (1 + x) ^ #D with hw
    have hw0 : 0 ≤ w := by positivity
    have hHw : 0 ≤ H * w := mul_nonneg hH hw0
    have h2 : (1 + x) ^ #(D ∪ F) ≤ w * ((1 + β) * (1 + β) ^ #Γ) := by
      have h3 : #(D ∪ F) ≤ #D + (j + 1) * (#Γ + 1) := by
        have h4 := card_iterate_dil_le (insert a Γ) j
        rw [card_insert_of_notMem haΓ] at h4
        exact (card_union_le _ _).trans (Nat.add_le_add_left h4 _)
      refine (pow_le_pow_right₀ (by linarith) h3).trans (le_of_eq ?_)
      rw [pow_add, pow_mul, hw, show (1 + x) ^ (j + 1) = 1 + β by rw [hβ]; ring, pow_succ']
    have h5 := chain_runSum_le (by omega : 0 < 2 * j) hb hη0 hη1 hβ0 (by linarith) hG hΓ
      (S := S') (fun c hc c' hc' => by have := hsep c hc c' hc'; omega) (p₀ := p) (p := a)
      (by have := hp a (mem_insert_self _ _); omega) le_rfl
    rw [sub_self, Int.cast_zero, zero_mul, sub_zero, one_mul] at h5
    have h6 : runSum b η G p (insert a (Γ ∪ S')) = runSum b η G p (Γ ∪ S') + b * η * runSum b η G a (Γ ∪ S') := by
      have := hp a (mem_insert_self _ _)
      rw [runSum_insert G (by omega) hlt, ite_eq_left this]
    have h7 : R ≤ runSum b η G p (Γ ∪ S') := runSum_mono_set hb.le hη0 G p subset_union_right
    set U := (1 + β) ^ #Γ * R with hU
    have hU0 : 0 ≤ U := mul_nonneg (by positivity) hR
    have h8 : ρ * (1 + β) ≤ b * η := by
      have h9 : ρ * (1 + β) ≤ ρ * 2 := mul_le_mul_of_nonneg_left (by linarith) hρ0
      rw [← hρ] at hη
      linarith
    have h10 : (1 - ρ) * R + ρ * ((1 + β) * U) ≤ runSum b η G p (insert a (Γ ∪ S')) := by
      have h11 := mul_le_mul_of_nonneg_right h8 hU0
      have h12 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hb.le hη0)
      have h13 := mul_nonneg hρ0 hR
      rw [h6]
      linarith only [h7, h11, h12, h13]
    have i2' : hsN (wallCE t α (D ∪ F ∪ S') (chanList t 0 α (coneWord n j S') Z)) ≤ H * w * ((1 + β) * U) := by
      refine i2.trans ?_
      have h14 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hH) hR
      refine h14.trans (le_of_eq ?_)
      rw [hU]
      ring
    refine h1.trans ?_
    have h15 := mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 hρ1)
    have h16 := mul_le_mul_of_nonneg_left i2' hρ0
    have h17 := mul_le_mul_of_nonneg_left h10 hHw
    linarith only [h15, h16, h17]

end Jump

end StrongKDesign.BrickWalls

end
