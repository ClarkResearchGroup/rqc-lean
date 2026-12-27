import Misc.Designs.Sharpenings.GridStrongAdd.Deviations

/-!
# The support chain on the grid hits any target after `L / speed` layers

The chain runs in three stages. First one particle moves away from the sides (`near_target`). Then `L / (s n)` legs of
`n` layers follow, `s` slightly below the speed: in each leg some site advances by `s n` towards the target in all
directions at once, up to an error that is exponentially small in `n`. At the end one particle, which is now within
`5 n + 2` of the target, moves to it (`near_target` again). Here `n` is a small multiple of `L`.

## Main results

* `near_target`: one particle that starts within `d` of a target is at the target after `2 D (2 d + 2)` layers.
* `miss_target_le`: after `(1 / speed + η) L` layers the chain from any site has a site near any target.
-/

open Finset

noncomputable section

namespace StrongDesign.GridFront

open GridSpeed (dig cnt miss siteLag_le_of_tiles)
open GridWeak (slab box)
open GridSpeed (IsBrick gap farProb farProb_le_two miss_le_sum_farProb two_mul_le_cnt exists_next dig_lt miss_append
  miss_antitone suppEx_mono)
open Graphical (Meets)

variable {n q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## One particle -/

/-- One particle that starts near a bond in every direction is near these bonds after enough layers. -/
theorem near_target (hq : 2 ≤ q) (hσ : IsBrickOrder D σ) {h : ℕ} {c : Fin D → ℕ} (hc : ∀ i, c i + 1 < L)
    {Q : Finset (Fin (L ^ D))} (hQ : ∀ x, (∀ i, c i ≤ dig x i + h ∧ dig x i ≤ c i + h + 1) → x ∈ Q) {d a m : ℕ}
    (hm : 2 * D * (2 * d + 2) ≤ m) (u : Fin (L ^ D)) (hu : ∀ i, dig u i ≤ c i + d ∧ c i ≤ dig u i + d) :
    miss q (slab L D σ a m) {u} Q ≤ D * (7 / 2 ^ (h + 1)) := by
  have hG : ∀ t, IsBrick (σ t) (brickLayer L D (σ t).1 (σ t).2) := fun t =>
    ⟨GridDBrick.brickLayer_pairwise _ _, fun _ => Iff.rfl⟩
  choose P hP using fun i => exists_next hσ (a + m) i
  have hone : ∀ p : Fin 2, 1 - (1 - p) = p := by decide
  have hgap : ∀ (i : Fin D) (p : Fin 2), gap (c i) p (dig u i) ≤ d + 1 := fun i p => by
    have h1 := hu i
    unfold GridSpeed.gap
    split_ifs <;> omega
  have key : ∀ m' g : ℕ, 2 * (2 * d + 2) ≤ m' → g ≤ d + 1 → farProb q h m' g ≤ 7 / 2 ^ (h + 1) := by
    intro m' g hm' hg
    refine (farProb_le_two hq m' g).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have h0 : (0 : ℝ) < (4 / 5) ^ m' := by positivity
    have h1 : (4 / 5 : ℝ) ^ m' ≤ (4 / 5) ^ (4 * (d + 1)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ g ≤ 2 ^ (d + 1) := pow_le_pow_right₀ one_le_two hg
    have h3 : (4 / 5 : ℝ) ^ m' * 2 ^ g ≤ 1 := by
      calc (4 / 5 : ℝ) ^ m' * 2 ^ g ≤ (4 / 5) ^ (4 * (d + 1)) * 2 ^ (d + 1) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((4 / 5) ^ 4 * 2) ^ (d + 1) := by rw [mul_pow, pow_mul]
        _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith only [h0, h3]
  unfold slab
  refine (miss_le_sum_farProb (h := h) (by omega) hσ hG hc hQ a m u (fun i => 1 - P i) fun i => by
    rw [hone]; exact hP i).trans ?_
  calc _ ≤ ∑ _i : Fin D, (7 : ℝ) / 2 ^ (h + 1) := by
        refine sum_le_sum fun i _ => ?_
        exact key _ _ (two_mul_le_cnt hσ i a hm) (hgap i _)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Composition of stages -/

private theorem miss_le_one (hq : 1 ≤ q) (S : List (Edge n)) (T V : Finset (Fin n)) : miss q S T V ≤ 1 := by
  rw [← suppEx_const q S 1]
  exact suppEx_mono hq S fun φ => by split_ifs <;> norm_num

/-- `S₁` acts first: it reaches `Q`, or not; from every site of `Q` the gates `S₂` reach `V` up to `δ`. -/
private theorem miss_split (hq : 1 ≤ q) (S₂ S₁ : List (Edge n)) (u : Fin n) {Q V : Finset (Fin n)} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ x ∈ Q, miss q S₂ {x} V ≤ δ) : miss q (S₂ ++ S₁) {u} V ≤ miss q S₁ {u} Q + δ := by
  classical
  have h1 : suppEx q S₁ (fun φ => miss q S₂ (φ {u}) V) ≤
      suppEx q S₁ (fun φ => (if Meets (φ {u}) Q then (0 : ℝ) else 1) + δ) := by
    refine suppEx_mono hq S₁ fun φ => ?_
    by_cases h2 : Meets (φ {u}) Q
    · rw [ite_eq_left h2, zero_add]
      obtain ⟨x, hx, hxQ⟩ := h2
      have h3 : miss q S₂ (φ {u}) V ≤ miss q S₂ {x} V := miss_antitone hq S₂ V (singleton_subset_iff.2 hx)
      exact h3.trans (h x hxQ)
    · rw [ite_eq_right h2]
      have h3 := miss_le_one hq S₂ (φ {u}) V
      linarith only [h3, hδ]
  have h2 := suppEx_add q S₁ (fun φ => if Meets (φ {u}) Q then (0 : ℝ) else 1) fun _ => δ
  rw [suppEx_const q S₁ δ] at h2
  rw [miss_append]
  exact h1.trans_eq h2

private theorem exists_set (p : Fin n → Prop) : ∃ A : Finset (Fin n), ∀ y, y ∈ A ↔ p y := by
  classical
  exact ⟨univ.filter p, fun y => mem_filter.trans (and_iff_right (mem_univ y))⟩

/-! ## The legs -/

/-- One leg: some site advances by `r ≤ s n` in all the directions with signs `ε`, and by at most `n`. -/
private theorem leg_miss (hq : 2 ≤ q) (hD : 1 ≤ D) {s e : ℝ} {n r a : ℕ} {ε : Fin D → ℤˣ} {x : Fin (L ^ D)}
    (hr : (r : ℝ) ≤ s * n)
    (hslow : suppEx q (slab L D σ a n) (fun φ => if reach ε x (φ {x}) < s * n then (1 : ℝ) else 0) ≤ e)
    {Q : Finset (Fin (L ^ D))}
    (hQ : ∀ y, (∀ i, (r : ℤ) ≤ ((ε i : ℤˣ) : ℤ) * ((dig y i : ℤ) - (dig x i : ℤ)) ∧ dig y i ≤ dig x i + n ∧
      dig x i ≤ dig y i + n) → y ∈ Q) : miss q (slab L D σ a n) {x} Q ≤ e := by
  classical
  refine le_trans ?_ hslow
  unfold miss
  refine suppEx_mono_cone (by omega) σ a n fun φ _ hne hcone => ?_
  by_cases h1 : reach ε x (φ {x}) < s * n
  · rw [ite_eq_left h1]
    split_ifs <;> norm_num
  · obtain ⟨y, hy, hy'⟩ := (le_reach_iff hD (hne {x} (singleton_nonempty x))).1 (not_lt.1 h1)
    have hyQ : y ∈ Q := by
      refine hQ y fun i => ?_
      obtain ⟨z, hz, hz'⟩ := hcone {x} y hy
      have hzx : z = x := mem_singleton.1 hz
      rw [hzx] at hz'
      have h2 : cnt σ a n i ≤ n := cnt_le σ a n i
      have h3 := hz' i
      have h4 : ((r : ℤ) : ℝ) ≤ ((((ε i : ℤˣ) : ℤ) * ((dig y i : ℤ) - (dig x i : ℤ)) : ℤ) : ℝ) := by
        push_cast
        exact hr.trans (hy' i)
      exact ⟨(Int.cast_le (R := ℝ)).1 h4, by omega, by omega⟩
    have hM : Meets (φ {x}) Q := ⟨y, hy, hyQ⟩
    exact le_of_eq ((ite_eq_left hM).trans (ite_eq_right h1).symm)

/-- `J` legs of `n` layers towards the target `c`, which is far from the sides. -/
private theorem legs_miss (hq : 2 ≤ q) (hD : 1 ≤ D) {s e : ℝ} (he : 0 ≤ e) {n r : ℕ} (hr : (r : ℝ) ≤ s * n)
    (hslow : ∀ (ε : Fin D → ℤˣ) (a : ℕ) (x : Fin (L ^ D)), Deep n x →
      suppEx q (slab L D σ a n) (fun φ => if reach ε x (φ {x}) < s * n then (1 : ℝ) else 0) ≤ e)
    {c : Fin D → ℕ} (hc : ∀ i, 4 * n ≤ c i ∧ c i + 4 * n + 2 ≤ L) {Q : Finset (Fin (L ^ D))}
    (hQ : ∀ y, (∀ i, dig y i ≤ c i + n ∧ c i ≤ dig y i + n) → y ∈ Q) (a J : ℕ) :
    ∀ x : Fin (L ^ D), (∀ i, 3 * n ≤ dig x i ∧ dig x i + 3 * n + 1 ≤ L ∧ dig x i ≤ c i + (r * J + n) ∧
      c i ≤ dig x i + (r * J + n)) → miss q (slab L D σ a (J * n)) {x} Q ≤ J * e := by
  classical
  induction J with
  | zero =>
    intro x hx
    have hxQ : x ∈ Q := hQ x fun i => by
      have h1 := hx i
      rw [mul_zero, zero_add] at h1
      exact h1.2.2
    have h0 : slab L D σ a (0 * n) = [] := by rw [zero_mul, slab, List.range'_zero, List.flatMap_nil]
    have hM : Meets (id ({x} : Finset (Fin (L ^ D)))) Q := ⟨x, mem_singleton_self x, hxQ⟩
    rw [h0, Nat.cast_zero, zero_mul]
    unfold miss
    rw [suppEx_nil]
    exact le_of_eq (ite_eq_left hM)
  | succ J ih =>
    intro x hx
    obtain ⟨R, hR⟩ : ∃ R, R = r * J := ⟨_, rfl⟩
    have hR' : r * (J + 1) = R + r := by rw [hR, mul_add, mul_one]
    rw [← hR] at ih
    rw [hR'] at hx
    obtain ⟨ε, hε⟩ : ∃ ε : Fin D → ℤˣ, ∀ i, (dig x i ≤ c i ∧ ε i = 1) ∨ (c i < dig x i ∧ ε i = -1) := by
      refine ⟨fun i => if dig x i ≤ c i then 1 else -1, fun i => ?_⟩
      by_cases h : dig x i ≤ c i
      · exact Or.inl ⟨h, ite_eq_left h⟩
      · exact Or.inr ⟨not_le.1 h, ite_eq_right h⟩
    obtain ⟨A, hA⟩ := exists_set fun y : Fin (L ^ D) => ∀ i, 3 * n ≤ dig y i ∧ dig y i + 3 * n + 1 ≤ L ∧
      dig y i ≤ c i + (R + n) ∧ c i ≤ dig y i + (R + n)
    have h1 : miss q (slab L D σ (a + J * n) n) {x} A ≤ e := by
      have hdeep : Deep n x := fun i => by
        have h2 := hx i
        exact ⟨by omega, by omega⟩
      refine leg_miss hq hD hr (hslow ε _ x hdeep) fun y hy => (hA y).2 fun i => ?_
      have h2 := hx i
      have h3 := hc i
      obtain ⟨h4, h5, h6⟩ := hy i
      rcases hε i with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · have h9 : ((ε i : ℤˣ) : ℤ) = 1 := congrArg (fun z : ℤˣ => (z : ℤ)) h8
        rw [h9] at h4
        exact ⟨by omega, by omega, by omega, by omega⟩
      · have h9 : ((ε i : ℤˣ) : ℤ) = -1 := congrArg (fun z : ℤˣ => (z : ℤ)) h8
        rw [h9] at h4
        exact ⟨by omega, by omega, by omega, by omega⟩
    have h2 : slab L D σ a ((J + 1) * n) = slab L D σ a (J * n) ++ slab L D σ (a + J * n) n := by
      rw [add_mul, one_mul, slab_add]
    have h3 : ((J + 1 : ℕ) : ℝ) * e = J * e + e := by
      push_cast
      ring
    rw [h2, h3]
    have h4 := miss_split (show 1 ≤ q by omega) (slab L D σ a (J * n)) (slab L D σ (a + J * n) n) x (Q := A) (V := Q)
      (mul_nonneg (Nat.cast_nonneg J) he) fun y hy => ih y ((hA y).1 hy)
    linarith only [h1, h4]

/-! ## The three stages -/

/-- The start and the target may be anywhere; `J` legs of length `r` cross the grid. The last stage may be longer. -/
private theorem stages_miss (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) {s e : ℝ} (he : 0 ≤ e) {n r J : ℕ}
    (hr : (r : ℝ) ≤ s * n)
    (hslow : ∀ (ε : Fin D → ℤˣ) (a : ℕ) (x : Fin (L ^ D)), Deep n x →
      suppEx q (slab L D σ a n) (fun φ => if reach ε x (φ {x}) < s * n then (1 : ℝ) else 0) ≤ e)
    (hL : 8 * n + 4 ≤ L) (hJ : L ≤ r * J) {t a h : ℕ} (ht : 2 * D * (2 * (5 * n + 2) + 2) ≤ t) (u : Fin (L ^ D))
    {b : Fin D → ℕ} (hb : ∀ i, b i + 1 < L) {Q : Finset (Fin (L ^ D))}
    (hQ : ∀ x, (∀ i, b i ≤ dig x i + h ∧ dig x i ≤ b i + h + 1) → x ∈ Q) :
    miss q (slab L D σ a (t + (J * n + 2 * D * (2 * (4 * n + 2) + 2)))) {u} Q ≤
      D * (7 / 2 ^ (n + 1)) + J * e + D * (7 / 2 ^ (h + 1)) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨R, hR⟩ : ∃ R, R = r * J := ⟨_, rfl⟩
  rw [← hR] at hJ
  have clip : ∀ X : ℕ, X < L → ∃ Y, 4 * n ≤ Y ∧ Y + 4 * n + 2 ≤ L ∧ X ≤ Y + (4 * n + 2) ∧ Y ≤ X + (4 * n + 2) :=
    fun X hX => ⟨max (4 * n) (min X (L - (4 * n + 2))), by omega, by omega, by omega, by omega⟩
  choose u' hu' using fun i => clip (dig u i) (dig_lt u i)
  choose c hc using fun i => clip (b i) (Nat.lt_of_succ_lt (hb i))
  obtain ⟨A₁, hA₁⟩ := exists_set fun y : Fin (L ^ D) => ∀ i, u' i ≤ dig y i + n ∧ dig y i ≤ u' i + n + 1
  obtain ⟨A₂, hA₂⟩ := exists_set fun y : Fin (L ^ D) => ∀ i, dig y i ≤ c i + n ∧ c i ≤ dig y i + n
  have h1 : miss q (slab L D σ (a + t + J * n) (2 * D * (2 * (4 * n + 2) + 2))) {u} A₁ ≤ D * (7 / 2 ^ (n + 1)) := by
    refine near_target hq hσ (h := n) (c := u') (fun i => ?_) (fun y hy => (hA₁ y).2 hy) (d := 4 * n + 2) le_rfl u
      fun i => ?_
    · have h2 := hu' i
      omega
    · have h2 := hu' i
      exact ⟨h2.2.2.1, h2.2.2.2⟩
  have h2 : ∀ x ∈ A₁, miss q (slab L D σ (a + t) (J * n)) {x} A₂ ≤ J * e := fun x hx => by
    refine legs_miss hq hD he hr hslow (c := c) (fun i => ⟨(hc i).1, (hc i).2.1⟩) (fun y hy => (hA₂ y).2 hy) (a + t) J x
      fun i => ?_
    rw [← hR]
    have h3 := (hA₁ x).1 hx i
    have h4 := hu' i
    have h5 := hc i
    exact ⟨by omega, by omega, by omega, by omega⟩
  have h3 : ∀ y ∈ A₂, miss q (slab L D σ a t) {y} Q ≤ D * (7 / 2 ^ (h + 1)) := fun y hy => by
    refine near_target hq hσ hb hQ (d := 5 * n + 2) ht y fun i => ?_
    have h4 := (hA₂ y).1 hy i
    have h5 := hc i
    exact ⟨by omega, by omega⟩
  have h4 := miss_split hq1 (slab L D σ (a + t) (J * n)) (slab L D σ (a + t + J * n) (2 * D * (2 * (4 * n + 2) + 2))) u
    (Q := A₁) (V := A₂) (mul_nonneg (Nat.cast_nonneg J) he) h2
  have h5 := miss_split hq1 (slab L D σ a t) (slab L D σ (a + t) (J * n) ++
    slab L D σ (a + t + J * n) (2 * D * (2 * (4 * n + 2) + 2))) u (Q := A₂) (V := Q)
    (show (0 : ℝ) ≤ D * (7 / 2 ^ (h + 1)) by positivity) h3
  rw [slab_add L σ a t, slab_add L σ (a + t) (J * n)]
  linarith only [h1, h4, h5]

/-! ## The choice of the parameters -/

private theorem exists_large {x : ℝ} (hx : 0 < x) (K : ℝ) : ∃ N : ℕ, ∀ L : ℕ, N ≤ L → K ≤ x * L := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K / x)
  refine ⟨N, fun L hL => ?_⟩
  have h1 : K / x ≤ L := hN.trans (Nat.cast_le.2 hL)
  rw [div_le_iff₀ hx] at h1
  linarith only [h1]

/-- The failures of the first two stages, with `n + 1 > ρ L` and at most `L + 1` legs. -/
private theorem exists_rate (D : ℕ) {c₀ ρ : ℝ} (hc₀ : 0 < c₀) (hρ : 0 < ρ) : ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ,
    ∀ L n K : ℕ, L₀ ≤ L → K ≤ L → ρ * L < n + 1 →
      D * (7 / 2 ^ (n + 1)) + ((K + 1 : ℕ) : ℝ) * Real.exp (-(c₀ * n)) ≤ Real.exp (-(c * L)) := by
  obtain ⟨c₁, hc1, hc2, hc3⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ ∧ Real.exp c₁ ≤ 2 := by
    refine ⟨min c₀ (Real.log 2), lt_min hc₀ (Real.log_pos (by norm_num)), min_le_left _ _, ?_⟩
    calc Real.exp (min c₀ (Real.log 2)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (min_le_right _ _)
      _ = 2 := Real.exp_log (by norm_num)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c₁ * ρ / 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  obtain ⟨N, hN⟩ := exists_large (pow_pos hκ0 2) 8
  refine ⟨κ, hκ0, N + (4 * D + 1), fun L n K hL hK hn => ?_⟩
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hLD : 4 * (D : ℝ) + 1 ≤ L := by exact_mod_cast (show 4 * D + 1 ≤ L by omega)
  have hKL : ((K + 1 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (show K + 1 ≤ L + 1 by omega)
  have h8 := hN L (by omega)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(c₁ * n)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Real.exp (-(κ * L)) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hF0 : 0 < F := hF ▸ Real.exp_pos _
  have h1 : Real.exp (-(c₀ * n)) ≤ E := by
    rw [hE]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc2 hn0))
  have h2 : (7 : ℝ) / 2 ^ (n + 1) ≤ 4 * E := by
    have h3 : Real.exp (c₁ * n) ≤ 2 ^ n := by
      rw [mul_comm, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hc3 n
    have h4 : 1 ≤ 2 ^ n * E := by
      calc (1 : ℝ) = Real.exp (c₁ * n) * E := by rw [hE, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ 2 ^ n * E := mul_le_mul_of_nonneg_right h3 hE0.le
    rw [div_le_iff₀ (by positivity), pow_succ]
    linarith only [h4]
  have h5 : 4 * (L : ℝ) ≤ Real.exp (κ * L) := by
    have h3 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hκ0.le hL0)
    have h4 := mul_le_mul_of_nonneg_right h8 hL0
    have h6 := mul_nonneg hκ0.le hL0
    linarith only [h3, h4, h6]
  have h6 : 4 * (L : ℝ) * F ≤ 1 := by
    calc 4 * (L : ℝ) * F ≤ Real.exp (κ * L) * F := mul_le_mul_of_nonneg_right h5 hF0.le
      _ = 1 := by rw [hF, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h7 : E ≤ 2 * (F * F) := by
    have h3 : -(c₁ * n) ≤ c₁ + (-(κ * L) + -(κ * L)) := by
      have h4 := mul_le_mul_of_nonneg_left hn.le hc1.le
      rw [hκ]
      linarith only [h4]
    calc E ≤ Real.exp (c₁ + (-(κ * L) + -(κ * L))) := by
          rw [hE]
          exact Real.exp_le_exp.2 h3
      _ = Real.exp c₁ * (F * F) := by rw [Real.exp_add, Real.exp_add, hF]
      _ ≤ 2 * (F * F) := mul_le_mul_of_nonneg_right hc3 (mul_nonneg hF0.le hF0.le)
  rw [← hF]
  have a1 := mul_le_mul_of_nonneg_left h2 hD0
  have a2 : ((K + 1 : ℕ) : ℝ) * Real.exp (-(c₀ * n)) ≤ (L + 1) * E :=
    mul_le_mul hKL h1 (Real.exp_pos _).le (by linarith only [hL0])
  have a3 : (4 * (D : ℝ) + 1 + L) * E ≤ (L + L) * E :=
    mul_le_mul_of_nonneg_right (by linarith only [hLD]) hE0.le
  have a4 : (L + L : ℝ) * E ≤ (L + L) * (2 * (F * F)) := mul_le_mul_of_nonneg_left h7 (by linarith only [hL0])
  have a5 : 4 * (L : ℝ) * F * F ≤ 1 * F := mul_le_mul_of_nonneg_right h6 hF0.le
  linarith only [a1, a2, a3, a4, a5]

/-- After `(1 / speed + η) L` layers the support chain from any site has a site near any target. -/
theorem miss_target_le (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) (hv : 0 < speed q D σ) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ a T h : ℕ, (1 / speed q D σ + η) * L ≤ T →
      ∀ (u : Fin (L ^ D)) (b : Fin D → ℕ), (∀ i, b i + 1 < L) → ∀ Q : Finset (Fin (L ^ D)),
        (∀ x, (∀ i, b i ≤ dig x i + h ∧ dig x i ≤ b i + h + 1) → x ∈ Q) →
        miss q (slab L D σ a T) {u} Q ≤ D * (7 / 2 ^ (h + 1)) + Real.exp (-(c * L)) := by
  -- a speed `s` below the true one, with `1 / s < β = 1 / speed + η / 2`
  obtain ⟨β, hβ⟩ : ∃ β, β = 1 / speed q D σ + η / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    rw [hβ]
    exact add_pos (one_div_pos.2 hv) (half_pos hη)
  have hβv : 1 / β < speed q D σ := by
    rw [div_lt_iff₀ hβ0, hβ, mul_add, mul_one_div_cancel hv.ne']
    linarith only [mul_pos hv hη]
  obtain ⟨s, hs1, hs2⟩ := exists_between hβv
  have hs0 : 0 < s := (one_div_pos.2 hβ0).trans hs1
  have hβs : 0 < β * s - 1 := by
    rw [div_lt_iff₀ hβ0] at hs1
    linarith only [hs1]
  obtain ⟨c₀, hc₀, n₀, hslow⟩ := slow_le hq hD hs2
  -- legs of `n ≤ ρ L` layers
  have hD1 : (0 : ℝ) < 4 * (1 + 36 * D) := by positivity
  obtain ⟨ρ, hρ0, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 16 ∧ ρ * (4 * (1 + 36 * D)) ≤ η :=
    ⟨min (1 / 16) (η / (4 * (1 + 36 * D))), lt_min (by norm_num) (div_pos hη hD1), min_le_left _ _,
      (le_div_iff₀ hD1).1 (min_le_right _ _)⟩
  obtain ⟨N₁, hN₁⟩ := exists_large hβs β
  obtain ⟨N₂, hN₂⟩ := exists_large hρ0 ((n₀ + N₁ + 1 : ℕ) : ℝ)
  obtain ⟨N₃, hN₃⟩ := exists_large hη (96 * D)
  obtain ⟨c, hc, N₄, hrate⟩ := exists_rate D hc₀ hρ0
  refine ⟨c, hc, N₂ + N₃ + N₄ + 8, fun L hL a T h hT u b hb Q hQ => ?_⟩
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊ρ * L⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ ρ * L := by
    rw [hn]
    exact Nat.floor_le (mul_nonneg hρ0.le hL0)
  have hn2 : ρ * L < n + 1 := by
    rw [hn]
    exact Nat.lt_floor_add_one _
  have hn3 : n₀ + N₁ + 1 ≤ n := by
    rw [hn]
    exact Nat.le_floor (hN₂ L (by omega))
  have hn8 : 8 * n + 4 ≤ L := by
    have h1 : ((16 * n : ℕ) : ℝ) ≤ L := by
      push_cast
      have h2 := mul_le_mul_of_nonneg_right hρ1 hL0
      linarith only [h2, hn1]
    have h2 : 16 * n ≤ L := by exact_mod_cast h1
    omega
  -- the advance `r` of a leg
  obtain ⟨r, hr⟩ : ∃ r, r = ⌊s * n⌋₊ := ⟨_, rfl⟩
  have hr1 : (r : ℝ) ≤ s * n := by
    rw [hr]
    exact Nat.floor_le (mul_nonneg hs0.le (Nat.cast_nonneg n))
  have hr2 : s * n < r + 1 := by
    rw [hr]
    exact Nat.lt_floor_add_one _
  have hr3 : (n : ℝ) ≤ β * r := by
    have h1 := hN₁ n (by omega)
    have h2 := mul_le_mul_of_nonneg_left hr2.le hβ0.le
    linarith only [h1, h2]
  have hr4 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero, mul_zero] at hr3
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith only [h1, hr3]
    · exact h0
  -- `K + 1` legs
  obtain ⟨K, hK⟩ : ∃ K, K = L / r := ⟨_, rfl⟩
  have hK1 : L ≤ r * (K + 1) := by
    calc L ≤ L / r * r + r := (Nat.lt_div_mul_add (a := L) hr4).le
      _ = r * (K + 1) := by rw [hK, mul_add, mul_one, mul_comm r]
  have hK2 : (K : ℝ) * r ≤ L := by
    have h1 : K * r ≤ L := by
      rw [hK]
      exact Nat.div_mul_le_self L r
    exact_mod_cast h1
  have hK3 : (K : ℝ) * n ≤ β * L := by
    calc (K : ℝ) * n ≤ K * (β * r) := mul_le_mul_of_nonneg_left hr3 (Nat.cast_nonneg K)
      _ = β * (K * r) := by ring
      _ ≤ β * L := mul_le_mul_of_nonneg_left hK2 hβ0.le
  have hKL : K ≤ L := by
    rw [hK]
    exact Nat.div_le_self L r
  -- the time
  obtain ⟨A, hA⟩ : ∃ A, A = (K + 1) * n + 2 * D * (2 * (4 * n + 2) + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * D * (2 * (5 * n + 2) + 2) := ⟨_, rfl⟩
  have hAB : ((A + B : ℕ) : ℝ) ≤ T := by
    have h1 : β * L + η / 2 * L ≤ T := by
      rw [hβ]
      linarith only [hT]
    have h2 := mul_le_mul_of_nonneg_left hn1 hD1.le
    have h3 := mul_le_mul_of_nonneg_right hρ2 hL0
    have h4 := hN₃ L (by omega)
    rw [hA, hB]
    push_cast
    linarith only [h1, h2, h3, h4, hK3]
  have hAB' : A + B ≤ T := by exact_mod_cast hAB
  obtain ⟨t, ht⟩ : ∃ t, T = t + A := ⟨T - A, by omega⟩
  have hBt : 2 * D * (2 * (5 * n + 2) + 2) ≤ t := by
    rw [← hB]
    omega
  have h1 := stages_miss hq hD hσ (Real.exp_pos (-(c₀ * n))).le hr1
    (fun ε a x hx => hslow n (by omega) L ε a x hx) hn8 hK1 (a := a) hBt u hb hQ
  have h2 := hrate L n K (by omega) hKL hn2
  rw [ht, hA]
  linarith only [h1, h2]

end StrongDesign.GridFront

end
