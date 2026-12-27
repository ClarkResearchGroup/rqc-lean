import Misc.Designs.Sharpenings.GridStrongAdd.Deviations

/-!
# Grid brickwork below the depth `L / speed` is not a strong 2-design

The support chain from one corner of the grid has to meet a fixed set of sites close to the opposite corner. Unfolded
at the corner (`exists_unfold`), the grid has no sides, and the support would have to reach the distance `L` along one
of the `2^D` diagonals. This is unlikely in fewer than `L / speed` layers (`fast_le`).

## Main results

* `corner_miss`: in `τ L` layers, `speed * τ < 1`, the support chain from a corner rarely gets within the distance `J`
  of the opposite corner.
* `sum_hit_ge_of_isStrongDesign`: in a strong design the support chain from any site meets every set of targets, in
  both directions of time. This is the influence criterion `influenceLowerSet`.
* `not_isStrongDesign_of_lt`: at depth `τ L` with `min v w * τ < 1`, where `v` and `w` are the speeds of the two
  directions of time, brickwork is not a strong `k`-design with error `1 - δ`, for any `k ≥ 2`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridFront

open GridSpeed (dig cnt miss siteLag_le_of_tiles)
open GridWeak (slab box)

variable {n q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

private theorem indicator_le {p r : Prop} [Decidable p] [Decidable r] (h : p → r) :
    (if p then (1 : ℝ) else 0) ≤ if r then (1 : ℝ) else 0 := by
  by_cases h1 : p
  · exact le_of_eq ((ite_eq_left h1).trans (ite_eq_left (h h1)).symm)
  · rw [ite_eq_right h1]
    split_ifs <;> norm_num

/-- A positive number above `v` whose product with `τ` is still below `1`. -/
private theorem exists_between_speed {v τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : v * τ < 1) : ∃ s : ℝ, 0 < s ∧ v < s ∧ s * τ < 1 := by
  obtain ⟨w, hvw, hw0, hw⟩ : ∃ w : ℝ, v ≤ w ∧ 0 ≤ w ∧ w * τ < 1 := by
    rcases le_total v 0 with h | h
    · refine ⟨0, h, le_rfl, ?_⟩
      rw [zero_mul]
      exact one_pos
    · exact ⟨v, le_rfl, h, hτ⟩
  have h1 : 0 < 2 * (τ + 1) := by linarith only [hτ0]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (1 - w * τ) / (2 * (τ + 1)) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact div_pos (by linarith only [hw]) h1
  have h2 : d * (2 * (τ + 1)) = 1 - w * τ := by
    rw [hd]
    exact div_mul_cancel₀ _ h1.ne'
  have h3 : 0 ≤ d * τ := mul_nonneg hd0.le hτ0
  refine ⟨w + d, by linarith only [hw0, hd0], by linarith only [hvw, hd0], ?_⟩
  linarith only [h2, h3, hd0]

theorem corner_miss (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : speed q D σ * τ < 1)
    (J : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ a T : ℕ, (T : ℝ) ≤ τ * L → ∀ u : Fin (L ^ D),
      (∀ i, dig u i = 0) →
        suppEx q (slab L D σ a T) (fun φ => if ∃ x ∈ φ {u}, ∀ i, L ≤ dig x i + J then (1 : ℝ) else 0) ≤ δ := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨s, hs0, hs, hsτ⟩ := exists_between_speed hτ0 hτ
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  obtain ⟨m₀, hfast⟩ := fast_le hq hD hσ hs (div_pos hδ h2D)
  have hgap : 0 < 1 - s * τ := by linarith only [hsτ]
  obtain ⟨L₁, hL₁⟩ := exists_nat_ge ((J : ℝ) / (1 - s * τ))
  refine ⟨max L₁ (m₀ + J + 1), fun L hL a T hT u hu => ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL2 : m₀ + J + 1 ≤ L := (le_max_right _ _).trans hL
  by_cases hTm : m₀ ≤ T
  · -- the front would have to be faster than `s`
    have hsT : s * T ≤ (L : ℝ) - J := by
      have h1 : s * T ≤ s * (τ * L) := mul_le_mul_of_nonneg_left hT hs0.le
      have h2 : (J : ℝ) / (1 - s * τ) ≤ L := hL₁.trans (by exact_mod_cast hL1)
      rw [div_le_iff₀ hgap] at h2
      linarith only [h1, h2]
    obtain ⟨N, x₀, hdeep, hle⟩ := exists_unfold hq1 hD (by omega : 1 ≤ L) σ hu a T J
    refine hle.trans ?_
    have hterm : ∀ ε ∈ (univ : Finset (Fin D → ℤˣ)), suppEx q (slab N D σ a T)
        (fun φ => if (L : ℝ) - J ≤ reach ε x₀ (φ {x₀}) then (1 : ℝ) else 0) ≤ δ / 2 ^ D := fun ε _ => by
      refine le_trans ?_ (hfast T hTm N ε a x₀ hdeep)
      refine GridSpeed.suppEx_mono hq1 _ fun φ => ?_
      exact indicator_le fun h => hsT.trans h
    refine (sum_le_card_nsmul _ _ _ hterm).trans_eq ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_div_cancel₀ _ h2D.ne'
  · -- the light cone does not get that far
    have h0 : suppEx q (slab L D σ a T) (fun φ => if ∃ x ∈ φ {u}, ∀ i, L ≤ dig x i + J then (1 : ℝ) else 0) ≤
        suppEx q (slab L D σ a T) fun _ => (0 : ℝ) := by
      refine suppEx_mono_cone hq1 σ a T fun φ _ _ hc => ?_
      refine le_of_eq (ite_eq_right ?_)
      rintro ⟨x, hx, hxL⟩
      obtain ⟨i⟩ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
      obtain ⟨y, hy, hxy⟩ := hc {u} x hx
      have h1 := (hxy i).1
      have h2 := hxL i
      have h3 := cnt_le σ a T i
      rw [mem_singleton.1 hy, hu i] at h1
      omega
    exact h0.trans ((suppEx_const q _ 0).trans_le hδ.le)

/-- In a strong design the support chain from `u` meets every set `V` of targets. -/
theorem sum_hit_ge_of_isStrongDesign (hq : 2 ≤ q) (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) {S : List (Edge n)} {ε : ℝ}
    (hdes : ApproxDesign.IsStrongDesign (ApproxDesign.circuitLaw q S.get) k ε) (u : Fin n) (V : Finset (Fin n))
    {S' : List (Edge n)} (hS' : S' = S ∨ S' = S.reverse) :
    1 - 1 / (q : ℝ) ^ (2 * V.card) - ε ≤ ∑ v ∈ V, suppEx q S' fun φ => if v ∈ φ {u} then (1 : ℝ) else 0 := by
  have : NeZero q := ⟨by omega⟩
  have hlaw : ApproxDesign.IsStrongDesign (ApproxDesign.scheduleLaw q (RandomSchedule.fixed S)) k ε := by
    rw [ApproxDesign.scheduleLaw_fixed_list]
    exact hdes
  have hS : StrongKDesign.SErrLe (StrongKDesign.randLaw q (RandomSchedule.fixed S)) k ε :=
    (ApproxDesign.isStrongDesign_scheduleLaw_iff _ k ε).1 hlaw
  have hS2 : StrongKDesign.SErrLe (StrongKDesign.randLaw q (RandomSchedule.fixed S)) 2 ε :=
    fun r hr w => hS r (hr.trans hk) w
  obtain ⟨a, ha⟩ := exists_notScalar hq
  -- the last query decides the direction of time
  obtain ⟨Q₁, Q₂, hQ, hor⟩ : ∃ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward ∧
      ∀ f : List (Edge n) → ℝ, ((RandomSchedule.fixed S).orient Q₂).mean f = f S' := by
    rcases hS' with h | h
    · refine ⟨Query.fwd, Query.adj, by decide, fun f => ?_⟩
      rw [h]
      exact RandomSchedule.mean_fixed S f
    · refine ⟨Query.adj, Query.fwd, by decide, fun f => ?_⟩
      rw [h]
      exact (RandomSchedule.mean_rev (RandomSchedule.fixed S) f).trans
        (RandomSchedule.mean_fixed S fun T => f T.reverse)
  obtain ⟨x, hx⟩ := influenceLowerSet n q hq hn (RandomSchedule.fixed S) a ha Q₁ Q₂ hQ u V
  have h1 := hx.trans (StrongKDesign.sErrLe_randLaw_two_iff.1 hS2 Q₁ Q₂ _ x)
  have h2 : ∀ v ∈ V, (RandomSchedule.fixed S).influenceFor Q₂ a u v =
      suppEx q S' fun φ => if v ∈ φ {u} then (1 : ℝ) else 0 := fun v _ =>
    ((RandomSchedule.influenceFor_eq hq (RandomSchedule.fixed S) ha Q₂ u v).trans
      (hor fun T => Coins.ex q T {v} fun W => if u ∈ W then (1 : ℝ) else 0)).trans (ex_eq_suppEx q S' u v)
  rw [sum_congr rfl h2] at h1
  linarith only [h1]

/-- `corner_miss` for the slower one of the two directions of time. -/
private theorem exists_slow_direction (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : min (speed q D σ) (speed q D (backOrder D σ)) * τ < 1) (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℕ, (T : ℝ) ≤ τ * L → ∀ u : Fin (L ^ D), (∀ i, dig u i = 0) →
      ∃ S' : List (Edge (L ^ D)), (S' = brickwork L D T σ ∨ S' = (brickwork L D T σ).reverse) ∧
        suppEx q S' (fun φ => if ∃ x ∈ φ {u}, ∀ i, L ≤ dig x i + J then (1 : ℝ) else 0) ≤ δ := by
  rcases le_total (speed q D σ) (speed q D (backOrder D σ)) with h | h
  · rw [min_eq_left h] at hτ
    obtain ⟨L₀, h1⟩ := corner_miss hq hD hσ hτ0 hτ J hδ
    refine ⟨L₀, fun L hL T hT u hu => ⟨brickwork L D T σ, Or.inl rfl, ?_⟩⟩
    rw [brickwork_eq_slab]
    exact h1 L hL 0 T hT u hu
  · rw [min_eq_right h] at hτ
    obtain ⟨L₀, h1⟩ := corner_miss hq hD (isBrickOrder_back hσ) hτ0 hτ J hδ
    refine ⟨L₀, fun L hL T hT u hu => ⟨(brickwork L D T σ).reverse, Or.inr rfl, ?_⟩⟩
    rw [suppEx_reverse q L hD hσ T]
    exact h1 L hL _ T hT u hu

theorem not_isStrongDesign_of_lt (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) {τ δ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : min (speed q D σ) (speed q D (backOrder D σ)) * τ < 1) (hδ : 0 < δ) : ∃ L₀ : ℕ, ∀ L T k : ℕ, L₀ ≤ L →
    2 ≤ k → (T : ℝ) ≤ τ * L →
      ¬ ApproxDesign.IsStrongDesign (ApproxDesign.circuitLaw q (brickwork L D T σ).get) k (1 - δ) := by
  have hq1 : 1 ≤ q := by omega
  -- `J` targets, so many that a Haar random unitary rarely misses all of them
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by linarith only [hδ])
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hJ' : 1 / (q : ℝ) ^ (2 * J) < δ / 4 := by
    refine lt_of_le_of_lt ?_ hJ
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (2 : ℝ) ^ J ≤ (q : ℝ) ^ (2 * J) :=
      (pow_le_pow_left₀ (by norm_num) hq' J).trans
        (pow_le_pow_right₀ (by linarith only [hq']) (by omega))
    rw [_root_.one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) h1
  have h4J : 0 < 4 * ((J : ℝ) + 1) := by positivity
  obtain ⟨L₁, hL₁⟩ := exists_slow_direction hq hD hσ hτ0 hτ J (div_pos hδ h4J)
  refine ⟨max L₁ (J + 2), fun L T k hL hk hT hdes => ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL2 : J + 2 ≤ L := (le_max_right _ _).trans hL
  have hn : 2 ≤ L ^ D := (by omega : 2 ≤ L).trans (Nat.le_self_pow (by omega) L)
  obtain ⟨i₀⟩ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin (L ^ D), ∀ i, dig u i = 0 := by
    refine ⟨finFunctionFinEquiv fun _ : Fin D => (⟨0, by omega⟩ : Fin L), fun i => ?_⟩
    exact GridWeak.dg_equiv (fun _ : Fin D => (⟨0, by omega⟩ : Fin L)) i
  -- the targets, on the diagonal next to the opposite corner
  obtain ⟨p, hp⟩ : ∃ p : Fin J → Fin (L ^ D), ∀ j i, dig (p j) i = L - 1 - j.1 := by
    refine ⟨fun j => finFunctionFinEquiv fun _ : Fin D => (⟨L - 1 - j.1, by omega⟩ : Fin L), fun j i => ?_⟩
    exact GridWeak.dg_equiv (fun _ : Fin D => (⟨L - 1 - j.1, by omega⟩ : Fin L)) i
  have hinj : Function.Injective p := fun j j' h => by
    have h1 := hp j i₀
    have h2 := hp j' i₀
    have h3 := j.2
    have h4 := j'.2
    rw [h, h2] at h1
    exact Fin.ext (by omega)
  have hcard : (univ.image p).card = J := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  obtain ⟨S', hS', hle⟩ := hL₁ L hL1 T hT u hu
  have h1 := sum_hit_ge_of_isStrongDesign hq hn hk hdes u (univ.image p) hS'
  have h2 : ∀ v ∈ univ.image p, suppEx q S' (fun φ => if v ∈ φ {u} then (1 : ℝ) else 0) ≤
      δ / (4 * ((J : ℝ) + 1)) := fun v hv => by
    obtain ⟨j, -, hj⟩ := mem_image.1 hv
    refine le_trans ?_ hle
    refine GridSpeed.suppEx_mono hq1 S' fun φ => ?_
    refine indicator_le fun h => ⟨v, h, fun i => ?_⟩
    have h3 := hp j i
    have h4 := j.2
    rw [hj] at h3
    omega
  have h3 := h1.trans (sum_le_card_nsmul _ _ _ h2)
  rw [hcard, nsmul_eq_mul] at h3
  have h4 : (J : ℝ) * (δ / (4 * ((J : ℝ) + 1))) ≤ δ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ h4J (by norm_num)]
    linarith only [hδ]
  linarith only [h3, h4, hJ', hδ]

end StrongDesign.GridFront

end
