import Misc.Designs.Sharpenings.GridWeakAdditive.FaceUniform
import Misc.Designs.Sharpenings.GridWeakAdditive.Grow
import Misc.Designs.Sharpenings.TorusWeakRel.Rate

/-!
# The decay rate from a single site

* **`tendsto_one_site`**: the decay rate of the infinite grid is the limit of the `T`-th root of the weight that a
  single site keeps over `T` layers. So the supremum over all finite sets in the definition is not needed.
-/

open Finset Filter Topology

noncomputable section

namespace StrongDesign.GridAdditive

open TorusWeak (run ne hop Paired dirs vals decayRate supWeight)
open StrongKDesign (setWeight brickPartner)

open private card_le_of_vals from Misc.Designs.Sharpenings.GridWeakAdditive.FaceUniform

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- The map of the sites that keeps every layer and sends `x` to `0`: a shift in the even coordinates of `x`, a
reflection in the odd ones. -/
private def toZero (x y : Fin D → ℤ) : Fin D → ℤ := fun i => if x i % 2 = 0 then y i - x i else x i - y i

private theorem toZero_self (x : Fin D → ℤ) : toZero x x = fun _ => 0 := by
  funext i
  unfold toZero
  split <;> exact sub_self _

private theorem toZero_partner (x y : Fin D → ℤ) (i : Fin D) (p : Fin 2) :
    toZero x (brickPartner i p y) = brickPartner i p (toZero x y) := by
  funext j
  by_cases h : j = i
  · subst h
    have hp : p.1 < 2 := p.2
    rw [TorusWeak.partner_self]
    unfold toZero
    rw [TorusWeak.partner_self]
    split_ifs <;> omega
  · rw [TorusWeak.partner_of_ne i p _ h]
    unfold toZero
    rw [TorusWeak.partner_of_ne i p _ h]

private theorem forall_dirs (Φ : (Fin D → ℤ) → Fin D → ℤ)
    (hΦ : ∀ y i p, Φ (brickPartner i p y) = brickPartner i p (Φ y)) (T : ℕ) :
    List.Forall₂ (fun p p' => Function.Involutive p ∧ Function.Involutive p' ∧ ∀ y, Φ (p y) = p' (Φ y))
      (dirs σ 0 T) (dirs σ 0 T) := by
  refine List.forall₂_same.2 fun p hp => ?_
  have h := (TorusWeak.pairing_dirs σ 0 T p hp).1
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  exact ⟨h, h, fun y => hΦ y _ _⟩

/-- The last of `T ≥ 1` layers. -/
private theorem dirs_last (T : ℕ) : ∃ (qs : List ((Fin D → ℤ) → Fin D → ℤ)) (p' : (Fin D → ℤ) → Fin D → ℤ),
    dirs σ 0 (T + 1) = qs ++ [p'] ∧ ∀ y, p' y ≠ y := by
  refine ⟨dirs σ 0 T, brickPartner (σ T).1 (σ T).2, ?_, fun y => ?_⟩
  · rw [TorusWeak.dirs_add σ 0 T 1, Nat.zero_add]
    rfl
  · exact (TorusWeak.pairing_brickPartner (σ T).1 (σ T).2).2 y

/-- The weight of any set is at most a constant, depending on its size, times the weight of the site `0`. -/
private theorem run_le_zero (hq : 2 ≤ q) (T : ℕ) {A : Finset (Fin D → ℤ)} (hA : A.Nonempty) :
    run (hop q) (dirs σ 0 (T + 1)) ne A ≤
      4 * (q : ℝ) ^ (A.card + 1) * run (hop q) (dirs σ 0 (T + 1)) ne {fun _ => 0} := by
  obtain ⟨qs, p', e, hp⟩ := dirs_last (σ := σ) T
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : ∀ x : Fin D → ℤ, run (hop q) (dirs σ 0 (T + 1)) ne {x} ≤
      2 * (q : ℝ) * run (hop q) (dirs σ 0 (T + 1)) ne {fun _ => 0} := fun x => by
    have h := Side.weight_le_image hq (toZero x) (forall_dirs (σ := σ) _ (toZero_partner x) (T + 1))
      (rs := []) e hp (singleton_nonempty x)
      (θ := run (hop q) (dirs σ 0 (T + 1)) ne {fun _ => 0}) fun y hy => by
        rw [mem_singleton.1 hy, toZero_self, ← e]
    rwa [card_singleton, pow_one] at h
  have h := Side.weight_le_image hq id (forall_dirs (σ := σ) id (fun _ _ _ => rfl) (T + 1))
    (rs := []) e hp hA (θ := 2 * (q : ℝ) * run (hop q) (dirs σ 0 (T + 1)) ne {fun _ => 0})
    fun x _ => by
      rw [← e]
      exact h1 x
  exact h.trans_eq (by ring)

/-- The weight of the site `0` does not increase with the number of layers. -/
private theorem zero_anti (hq : 2 ≤ q) {T N : ℕ} (h : T ≤ N) :
    setWeight q σ N {fun _ => 0} ≤ setWeight q σ T {fun _ : Fin D => 0} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have h2 : 2 * hop q ≤ 1 := (TorusWeak.two_hop_le hq).trans (by norm_num)
  rw [TorusWeak.setWeight_eq, TorusWeak.setWeight_eq, TorusWeak.dirs_add]
  exact TorusWeak.run_ne_append_le (TorusWeak.hop_pos hq).le h2 _ _ _

private theorem zero_zero : setWeight q σ 0 {fun _ : Fin D => 0} = 1 := by
  rw [TorusWeak.setWeight_eq]
  change ne {fun _ : Fin D => (0 : ℤ)} = 1
  exact ite_eq_right (singleton_ne_empty _)

private theorem zero_nonneg (hq : 2 ≤ q) (T : ℕ) : 0 ≤ setWeight q σ T {fun _ : Fin D => 0} := by
  rw [TorusWeak.setWeight_eq]
  exact TorusWeak.run_nonneg (TorusWeak.hop_pos hq).le _ TorusWeak.ne_nonneg _

/-- One period: either the set is small, or the period costs the factor `γ`. -/
private theorem sup_step (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {V : ℕ} {γ : ℝ}
    (hV : (2 * hop q) ^ V ≤ γ) (P : ℕ) :
    supWeight q σ (2 * D * (P + 1)) ≤
      max (4 * (q : ℝ) ^ (V ^ D + 1) * setWeight q σ (2 * D * (P + 1)) {fun _ => 0})
        (γ * supWeight q σ (2 * D * P)) := by
  have hc : 0 ≤ hop q := (TorusWeak.hop_pos hq).le
  have h0 : 0 ≤ 2 * hop q := by linarith only [hc]
  have h2 : 2 * hop q ≤ 1 := (TorusWeak.two_hop_le hq).trans (by norm_num)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  refine ciSup_le fun A => ?_
  have hS : ∀ B, run (hop q) (dirs σ 0 (2 * D * P)) ne B ≤ supWeight q σ (2 * D * P) := fun B =>
    (congrFun (TorusWeak.setWeight_eq q σ _) B).symm.trans_le (TorusWeak.setWeight_le_sup hq σ _ B)
  have hS0 : 0 ≤ supWeight q σ (2 * D * P) :=
    (TorusWeak.run_nonneg hc _ TorusWeak.ne_nonneg ∅).trans (hS ∅)
  by_cases hv : ∀ i, vals i A ≤ V
  · refine le_trans ?_ (le_max_left _ _)
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [TorusWeak.setWeight_eq q σ _, TorusWeak.run_empty]
      exact (ite_eq_left rfl).trans_le (mul_nonneg (by positivity)
        (TorusWeak.run_nonneg hc _ TorusWeak.ne_nonneg _))
    · obtain ⟨T, hT⟩ : ∃ T, 2 * D * (P + 1) = T + 1 :=
        ⟨2 * D * (P + 1) - 1, (Nat.sub_add_cancel (Nat.mul_pos (by omega) (Nat.succ_pos P))).symm⟩
      rw [TorusWeak.setWeight_eq, hT]
      refine (run_le_zero hq T hA).trans (mul_le_mul_of_nonneg_right ?_
        (TorusWeak.run_nonneg hc _ TorusWeak.ne_nonneg _))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (Nat.add_le_add_right (card_le_of_vals hv) 1))
        (by norm_num)
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨i, hi⟩ := not_forall.1 hv
    have e : dirs σ 0 (2 * D * (P + 1)) = dirs σ 0 (2 * D) ++ dirs σ 0 (2 * D * P) := by
      have h1 := TorusWeak.dirs_period hσ 1 (2 * D * P)
      rw [mul_one] at h1
      rw [show 2 * D * (P + 1) = 2 * D + 2 * D * P by ring, TorusWeak.dirs_add, Nat.zero_add, h1]
    rw [TorusWeak.setWeight_eq, e]
    refine (TorusWeak.run_ne_mul_le hc _ _ hS A).trans ?_
    rw [mul_comm γ]
    refine mul_le_mul_of_nonneg_left ?_ hS0
    refine (TorusWeak.run_mono hc _ (g := fun _ => 1) (fun B => TorusWeak.ne_le_one B) A).trans ?_
    exact (TorusWeak.mass_le hq hD hσ (by omega) i A).trans
      ((pow_le_pow_of_le_one h0 h2 (Nat.le_of_not_le hi)).trans hV)

/-- The largest weight over `P` periods, with `t` periods that cost `γ` each. -/
private theorem sup_le_zero (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {V : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hV : (2 * hop q) ^ V ≤ γ) (P : ℕ) : ∃ t ≤ P,
    supWeight q σ (2 * D * P) ≤
      γ ^ t * (4 * (q : ℝ) ^ (V ^ D + 1) * setWeight q σ (2 * D * (P - t)) {fun _ => 0}) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  induction P with
  | zero =>
    refine ⟨0, le_rfl, ciSup_le fun A => ?_⟩
    have h1 : setWeight q σ 0 A ≤ 1 := by
      rw [TorusWeak.setWeight_eq]
      exact TorusWeak.ne_le_one A
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ (V ^ D + 1) := one_le_pow₀ hq1
    rw [pow_zero, one_mul, Nat.sub_zero, mul_zero, zero_zero, mul_one]
    linarith only [h1, h2]
  | succ P ih =>
    obtain ⟨t, ht, h⟩ := ih
    rcases le_max_iff.1 (sup_step hq hD hσ hV P) with h1 | h1
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rwa [pow_zero, one_mul, Nat.sub_zero]
    · refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
      rw [Nat.succ_sub_succ, pow_succ', mul_assoc γ]
      exact h1.trans (mul_le_mul_of_nonneg_left h hγ)

/-- The weight of the site `0` is at least `c ν ^ T` for every `ν` below the decay rate. -/
private theorem pow_le_zero (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {ν : ℝ} (hν0 : 0 < ν)
    (hν : ν < decayRate q σ) : ∃ c : ℝ, 0 < c ∧ ∀ T, c * ν ^ T ≤ setWeight q σ T {fun _ => 0} := by
  obtain ⟨b, hb⟩ : ∃ b, b = decayRate q σ := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ TorusWeak.decayRate_pos hq hD hσ
  have hb1 : b < 1 := hb ▸ TorusWeak.decayRate_lt_one hq hD hσ
  rw [← hb] at hν
  -- `M` with `ν ^ M < b ^ (M + 1)`
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hb0 ((div_lt_one hb0).2 hν)
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h => by
    rw [h, pow_zero] at hM
    exact absurd hM (not_lt.2 hb1.le)
  have hνM : ν ^ M ≤ b ^ (M + 1) := by
    rw [div_pow, div_lt_iff₀ (pow_pos hb0 M), ← pow_succ'] at hM
    exact hM.le
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = b ^ (2 * D * (M + 1)) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := hγ ▸ pow_pos hb0 _
  have hγ1 : γ ≤ 1 := hγ ▸ pow_le_one₀ hb0.le hb1.le
  have hr : 2 * hop q < 1 := (TorusWeak.two_hop_le hq).trans_lt (by norm_num)
  obtain ⟨V, hV⟩ := exists_pow_lt_of_lt_one hγ0 hr
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 4 * (q : ℝ) ^ (V ^ D + 1) := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hC0 : 0 < C := hC ▸ mul_pos (by norm_num) (pow_pos hq0 _)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC0)
    (pow_lt_one₀ hb0.le hb1 (by omega : 2 * D ≠ 0))
  have hCK : C * b ^ (2 * D * K) < 1 := by
    rw [pow_mul]
    exact (mul_lt_mul_of_pos_left hK hC0).trans_eq (mul_inv_cancel₀ hC0.ne')
  refine ⟨b ^ (2 * D * (K + 4)) / C, div_pos (pow_pos hb0 _) hC0, fun T => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = T / (2 * D) + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (m + K) / M + 1 := ⟨_, rfl⟩
  have hTm : T ≤ 2 * D * m := hm ▸ (Nat.lt_mul_div_succ T (by omega : 0 < 2 * D)).le
  have hmT : 2 * D * m ≤ T + 2 * D := by
    rw [hm, Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le T (2 * D)) _
  obtain ⟨t, -, ht⟩ := sup_le_zero hq hD hσ hγ0.le hV.le (m + s)
  rw [← hC] at ht
  have hlow : b ^ (2 * D * (m + s + 1)) ≤ supWeight q σ (2 * D * (m + s)) := by
    rw [Nat.mul_succ, hb]
    exact TorusWeak.rate_pow_le_sup hq hD hσ _
  have hw1 : setWeight q σ (2 * D * (m + s - t)) {fun _ : Fin D => 0} ≤ 1 :=
    (zero_anti hq (Nat.zero_le _)).trans_eq zero_zero
  -- the number of periods that cost `γ` is small
  have hts : t < s := by
    have h1 : (M + 1) * t < m + s + 1 + K := by
      by_contra h
      have h3 : γ ^ t ≤ b ^ (2 * D * (m + s + 1)) * b ^ (2 * D * K) := by
        rw [hγ, ← pow_mul, ← pow_add, mul_assoc, ← Nat.mul_add]
        exact pow_le_pow_of_le_one hb0.le hb1.le (Nat.mul_le_mul_left _ (not_lt.1 h))
      have h4 : b ^ (2 * D * (m + s + 1)) ≤ b ^ (2 * D * (m + s + 1)) * (C * b ^ (2 * D * K)) := by
        refine (hlow.trans ht).trans ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC0.le hw1) (pow_nonneg hγ0.le _)).trans ?_
        exact (mul_le_mul_of_nonneg_right h3 hC0.le).trans_eq (by ring)
      exact absurd h4 (not_le.2 (mul_lt_of_lt_one_right (pow_pos hb0 _) hCK))
    have h2 : m + K < M * s := hs ▸ Nat.lt_mul_div_succ (m + K) hM0
    refine Nat.lt_of_mul_lt_mul_left (a := M + 1) ?_
    rw [Nat.succ_mul M s]
    omega
  have hw : b ^ (2 * D * (m + s + 1)) ≤ C * setWeight q σ T {fun _ => 0} := by
    refine (hlow.trans ht).trans ?_
    refine (mul_le_of_le_one_left (mul_nonneg hC0.le (zero_nonneg hq _)) (pow_le_one₀ hγ0.le hγ1)).trans ?_
    exact mul_le_mul_of_nonneg_left (zero_anti hq (hTm.trans (Nat.mul_le_mul_left _ (by omega)))) hC0.le
  -- the exponent
  have hE : M * (2 * D * (m + s + 1)) ≤ (M + 1) * T + M * (2 * D * (K + 4)) := by
    have h1 : M * ((m + K) / M) ≤ m + K := Nat.mul_div_le _ _
    have h2 : 2 * D * (M * ((m + K) / M)) ≤ 2 * D * (m + K) := Nat.mul_le_mul_left _ h1
    have h3 : M * (2 * D * m) ≤ M * (T + 2 * D) := Nat.mul_le_mul_left _ hmT
    have h4 : 2 * D * (1 + K) ≤ M * (2 * D * (1 + K)) := Nat.le_mul_of_pos_left _ hM0
    rw [hs]
    nlinarith only [h2, h3, h4, hmT]
  have hbE : b ^ (2 * D * (K + 4)) * ν ^ T ≤ b ^ (2 * D * (m + s + 1)) := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg hb0.le _) (pow_nonneg hν0.le _))
      (pow_nonneg hb0.le _) hM0.ne').1 ?_
    calc (b ^ (2 * D * (K + 4)) * ν ^ T) ^ M = b ^ (M * (2 * D * (K + 4))) * (ν ^ M) ^ T := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm _ M, Nat.mul_comm T M]
      _ ≤ b ^ (M * (2 * D * (K + 4))) * (b ^ (M + 1)) ^ T :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hν0.le _) hνM _) (pow_nonneg hb0.le _)
      _ = b ^ ((M + 1) * T + M * (2 * D * (K + 4))) := by rw [← pow_mul, ← pow_add, Nat.add_comm]
      _ ≤ b ^ (M * (2 * D * (m + s + 1))) := pow_le_pow_of_le_one hb0.le hb1.le hE
      _ = (b ^ (2 * D * (m + s + 1))) ^ M := by rw [← pow_mul, Nat.mul_comm]
  rw [div_mul_eq_mul_div, div_le_iff₀ hC0, mul_comm (setWeight q σ T _)]
  exact hbE.trans hw

theorem tendsto_one_site (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) :
    Tendsto (fun T : ℕ => setWeight q σ T {fun _ => 0} ^ (1 / (T : ℝ))) atTop (𝓝 (decayRate q σ)) := by
  have hb0 := TorusWeak.decayRate_pos hq hD hσ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨ν, h1, h2⟩ := exists_between (max_lt ha hb0)
    have hν0 : 0 < ν := (le_max_right a 0).trans_lt h1
    obtain ⟨μ, h3, h4⟩ := exists_between h2
    have hμ0 : 0 < μ := hν0.trans h3
    obtain ⟨c, hc0, hc⟩ := pow_le_zero hq hD hσ hμ0 h4
    obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt c⁻¹ ((one_lt_div hν0).2 h3)
    filter_upwards [eventually_ge_atTop (max T 1)] with t ht
    have ht1 : t ≠ 0 := by omega
    have h5 : c⁻¹ ≤ (μ / ν) ^ t :=
      hT.le.trans (pow_le_pow_right₀ ((one_le_div hν0).2 h3.le) ((le_max_left T 1).trans ht))
    have h6 : ν ^ t ≤ c * μ ^ t := by
      rw [div_pow, le_div_iff₀ (pow_pos hν0 t), inv_mul_le_iff₀ hc0] at h5
      exact h5
    have h7 : ν ≤ setWeight q σ t {fun _ => 0} ^ (1 / (t : ℝ)) := by
      rw [one_div]
      exact (Real.pow_rpow_inv_natCast hν0.le ht1).symm.trans_le
        (Real.rpow_le_rpow (pow_nonneg hν0.le t) (h6.trans (hc t)) (inv_nonneg.2 (Nat.cast_nonneg t)))
    exact ((le_max_left a 0).trans_lt h1).trans_le h7
  · have h : Tendsto (fun T : ℕ => supWeight q σ T ^ (1 / (T : ℝ))) atTop (𝓝 (decayRate q σ)) :=
      TorusWeak.isDecayRate_decayRate hq hD hσ
    filter_upwards [h.eventually_lt_const ha] with t ht
    refine lt_of_le_of_lt (Real.rpow_le_rpow (zero_nonneg hq t) (TorusWeak.setWeight_le_sup hq σ t _) ?_) ht
    exact one_div_nonneg.2 (Nat.cast_nonneg t)

end StrongDesign.GridAdditive

end
