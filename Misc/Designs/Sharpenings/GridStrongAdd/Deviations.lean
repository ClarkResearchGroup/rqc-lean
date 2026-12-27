import Misc.Designs.Sharpenings.GridStrongAdd.Speed

/-!
# Large deviations of the front of the support chain on a grid

* `slow_le`: the probability that the support, started far from the sides of the grid, has reached less than `s m` after
  `m` layers is at most `exp (-c m)` for every `s` below the speed. The mean of `exp (-θ reach)` is submultiplicative
  in the number of layers (`reach_comp`), and over one long period of `p` layers it is at most `exp (-θ lo + θ² p²)`.
* `fast_le`: the probability that it has reached `s m` tends to `0` for every `s` above the speed, because the mean
  reach is at most `hi m` and the reach is rarely far below the speed.
-/

open Finset

noncomputable section

namespace StrongDesign.GridFront

open GridSpeed (dig cnt miss siteLag_le_of_tiles)
open GridWeak (slab box)

variable {n q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## Preparations -/

private theorem suppEx_affine (q : ℕ) (S : List (Edge n)) (b c : ℝ)
    (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q S (fun φ => b + c * F φ) = b + c * suppEx q S F := by
  rw [suppEx_add, suppEx_const, suppEx_const_mul]

private theorem suppEx_affine₂ (q : ℕ) (S : List (Edge n)) (b c d : ℝ)
    (F G : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q S (fun φ => b + (c * F φ + d * G φ)) = b + (c * suppEx q S F + d * suppEx q S G) := by
  rw [suppEx_add, suppEx_add, suppEx_const, suppEx_const_mul, suppEx_const_mul]

private theorem near_of_cone {a m : ℕ} {φ : Finset (Fin (L ^ D)) → Finset (Fin (L ^ D))} (hc : InCone σ a m φ)
    {u x : Fin (L ^ D)} (hx : x ∈ φ {u}) (i : Fin D) : dig x i ≤ dig u i + m ∧ dig u i ≤ dig x i + m := by
  obtain ⟨y, hy, h⟩ := hc {u} x hx
  rw [mem_singleton.1 hy] at h
  have h1 := cnt_le σ a m i
  have h2 := h i
  omega

private theorem abs_reach_cone (hD : 1 ≤ D) (ε : Fin D → ℤˣ) {a m : ℕ}
    {φ : Finset (Fin (L ^ D)) → Finset (Fin (L ^ D))} (hc : InCone σ a m φ) {u : Fin (L ^ D)}
    (hne : (φ {u}).Nonempty) : |reach ε u (φ {u})| ≤ m :=
  abs_reach_le hD ε hne fun _ hx i => near_of_cone hc hx i

private theorem deep_mono {k m : ℕ} (h : k ≤ m) {u : Fin (L ^ D)} (hu : Deep m u) : Deep k u := fun i => by
  have h1 := hu i
  omega

/-! ## The exponential moment of the reach -/

/-- The mean of `exp (-θ reach)` for the support chain of the layers `a, …, a + m - 1` from the site `u`. -/
private def expMean (q : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : Fin D → ℤˣ) (θ : ℝ) (a m : ℕ) (u : Fin (L ^ D)) : ℝ :=
  suppEx q (slab L D σ a m) fun φ => Real.exp (-(θ * reach ε u (φ {u})))

private theorem expMean_le_exp (hq : 1 ≤ q) (hD : 1 ≤ D) {ε : Fin D → ℤˣ} {θ : ℝ} (hθ : 0 ≤ θ) {a m : ℕ}
    {u : Fin (L ^ D)} : expMean q σ ε θ a m u ≤ Real.exp (θ * m) := by
  unfold expMean
  refine le_trans (suppEx_mono_cone hq σ a m (G := fun _ => Real.exp (θ * m)) fun φ _ hne hc => ?_)
    (suppEx_const q (slab L D σ a m) (Real.exp (θ * m))).le
  refine Real.exp_le_exp.2 ?_
  have h1 := (abs_le.1 (abs_reach_cone hD ε hc (hne _ (singleton_nonempty u)))).1
  have h2 := mul_le_mul_of_nonneg_left h1 hθ
  linarith only [h2]

/-- One period: `exp (-y) ≤ 1 - y + y²` for `|y| ≤ 1`. -/
private theorem expMean_le (hq : 1 ≤ q) (hD : 1 ≤ D) {ε : Fin D → ℤˣ} {θ r : ℝ} (hθ : 0 ≤ θ) {a m : ℕ}
    (hm : θ * m ≤ 1) (hr : r ≤ lo q D σ m) {u : Fin (L ^ D)} (hu : Deep m u) :
    expMean q σ ε θ a m u ≤ Real.exp (-(θ * r) + (θ * m) ^ 2) := by
  have h1 : expMean q σ ε θ a m u ≤
      suppEx q (slab L D σ a m) fun φ => (1 + (θ * m) ^ 2) + -θ * reach ε u (φ {u}) := by
    unfold expMean
    refine suppEx_mono_cone hq σ a m fun φ _ hne hc => ?_
    have h2 := abs_reach_cone hD ε hc (hne _ (singleton_nonempty u))
    obtain ⟨y, hy⟩ : ∃ y, y = θ * reach ε u (φ {u}) := ⟨_, rfl⟩
    have h3 : |-y| ≤ θ * m := by
      rw [abs_neg, hy, abs_mul, abs_of_nonneg hθ]
      exact mul_le_mul_of_nonneg_left h2 hθ
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (h3.trans hm))).2
    have h5 : (-y) ^ 2 ≤ (θ * m) ^ 2 := (sq_abs (-y)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h3 2)
    have h6 : -θ * reach ε u (φ {u}) = -y := by rw [hy, neg_mul]
    rw [h6, ← hy]
    linarith only [h4, h5]
  refine (h1.trans_eq (suppEx_affine _ _ _ _ _)).trans ?_
  have h7 : r ≤ suppEx q (slab L D σ a m) fun φ => reach ε u (φ {u}) :=
    hr.trans (lo_le (σ := σ) (a := a) (ε := ε) hq hD hu)
  have h8 := mul_le_mul_of_nonneg_left h7 hθ
  have h9 := Real.add_one_le_exp (-(θ * r) + (θ * m) ^ 2)
  linarith only [h8, h9]

/-- The layers `a + m, …, a + m + k - 1` act first; then the chain restarts from the site that has reached farthest. -/
private theorem expMean_add_le (hq : 1 ≤ q) (hD : 1 ≤ D) {ε : Fin D → ℤˣ} {θ B : ℝ} (hθ : 0 ≤ θ) {a m k : ℕ}
    {u : Fin (L ^ D)} (hu : Deep (m + k) u) (hB : ∀ x : Fin (L ^ D), Deep m x → expMean q σ ε θ a m x ≤ B) :
    expMean q σ ε θ a (m + k) u ≤ B * expMean q σ ε θ (a + m) k u := by
  unfold expMean at hB ⊢
  rw [slab_add L σ a m k, suppEx_append, ← suppEx_const_mul]
  refine suppEx_mono_cone hq σ (a + m) k fun φ' _ hne hc => ?_
  have hA : (φ' {u}).Nonempty := hne _ (singleton_nonempty u)
  obtain ⟨x, hx, hr⟩ := (le_reach_iff hD hA).1 (le_refl (reach ε u (φ' {u})))
  have hxd : Deep m x := fun i => by
    have h1 := near_of_cone hc hx i
    have h2 := hu i
    omega
  have h1 : suppEx q (slab L D σ a m) (fun φ => Real.exp (-(θ * reach ε u (φ (φ' {u}))))) ≤
      Real.exp (-(θ * reach ε u (φ' {u}))) *
        suppEx q (slab L D σ a m) fun φ => Real.exp (-(θ * reach ε x (φ {x}))) := by
    rw [← suppEx_const_mul]
    refine suppEx_mono_nested hq _ fun φ hφ hφne => ?_
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_add _ _)
    have h2 := mul_le_mul_of_nonneg_left (reach_comp hD hφ hx hr (hφne _ (singleton_nonempty x))) hθ
    rw [mul_add] at h2
    linarith only [h2]
  exact h1.trans ((mul_le_mul_of_nonneg_left (hB x hxd) (Real.exp_pos _).le).trans_eq (mul_comm _ _))

private theorem expMean_mul_le (hq : 1 ≤ q) (hD : 1 ≤ D) {ε : Fin D → ℤˣ} {θ B : ℝ} (hθ : 0 ≤ θ) (hB0 : 0 ≤ B)
    {m k : ℕ} {u : Fin (L ^ D)}
    (hB : ∀ (a : ℕ) (x : Fin (L ^ D)), Deep m x → expMean q σ ε θ a m x ≤ B) (K : ℕ) :
    ∀ a : ℕ, Deep (K * m + k) u → expMean q σ ε θ a (K * m + k) u ≤ B ^ K * Real.exp (θ * k) := by
  induction K with
  | zero =>
    intro a _
    rw [pow_zero, one_mul, Nat.zero_mul, Nat.zero_add]
    exact expMean_le_exp hq hD hθ
  | succ K ih =>
    intro a hu
    have e : (K + 1) * m + k = m + (K * m + k) := by ring
    rw [e] at hu ⊢
    have h1 := ih (a + m) (deep_mono (Nat.le_add_left _ _) hu)
    calc expMean q σ ε θ a (m + (K * m + k)) u ≤ B * expMean q σ ε θ (a + m) (K * m + k) u :=
          expMean_add_le hq hD hθ hu (hB a)
      _ ≤ B * (B ^ K * Real.exp (θ * k)) := mul_le_mul_of_nonneg_left h1 hB0
      _ = B ^ (K + 1) * Real.exp (θ * k) := by ring

/-! ## The two bounds -/

/-- Falling behind the speed is exponentially unlikely. -/
theorem slow_le (hq : 2 ≤ q) (hD : 1 ≤ D) {s : ℝ} (hs : s < speed q D σ) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (L : ℕ) (ε : Fin D → ℤˣ) (a : ℕ) (u : Fin (L ^ D)), Deep m u →
      suppEx q (slab L D σ a m) (fun φ => if reach ε u (φ {u}) < s * m then (1 : ℝ) else 0) ≤
        Real.exp (-(c * m)) := by
  have hq1 : 1 ≤ q := by omega
  -- a period `p` whose mean reach is at least `t p`, with `t` between `s` and the speed
  obtain ⟨t, ht⟩ : ∃ t, t = (s + speed q D σ) / 2 := ⟨_, rfl⟩
  have ht1 : t < speed q D σ := by linarith only [hs, ht]
  have hd : 0 < t - s := by linarith only [hs, ht]
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.1 ((tendsto_lo hq1 hD σ).eventually (eventually_gt_nhds ht1))
  obtain ⟨p, hp⟩ : ∃ p, p = max p₀ 1 := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have hlo : t < lo q D σ p / p := hp₀ p (by omega)
  rw [lt_div_iff₀ hp0] at hlo
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min ((t - s) / (2 * (p : ℝ))) (1 / (p : ℝ)) := ⟨_, rfl⟩
  have h2p : 0 < 2 * (p : ℝ) := by linarith only [hp0]
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min (div_pos hd h2p) (div_pos one_pos hp0)
  have hθ1 : θ * p ≤ 1 := by
    have h := min_le_right ((t - s) / (2 * (p : ℝ))) (1 / (p : ℝ))
    rw [← hθ, le_div_iff₀ hp0] at h
    exact h
  have hθ2 : θ * p ≤ (t - s) / 2 := by
    have h := min_le_left ((t - s) / (2 * (p : ℝ))) (1 / (p : ℝ))
    rw [← hθ, le_div_iff₀ h2p] at h
    linarith only [h]
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (4 * ((|t| + 1) * p) / (t - s))
  refine ⟨θ * (t - s) / 4, div_pos (mul_pos hθ0 hd) (by norm_num), m₁, fun m hm L ε a u hu => ?_⟩
  have hmr : 4 * ((|t| + 1) * p) ≤ (m : ℝ) * (t - s) := by
    have h : 4 * ((|t| + 1) * p) / (t - s) ≤ (m : ℝ) := hm₁.trans (by exact_mod_cast hm)
    rwa [div_le_iff₀ hd] at h
  -- `m = K p + k` layers
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (-(θ * (t * p)) + (θ * p) ^ 2) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = m / p := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = m % p := ⟨_, rfl⟩
  have hkp : k < p := by
    rw [hk]
    exact Nat.mod_lt _ hp1
  have hKm : K * p + k = m := by
    rw [hK, hk]
    exact Nat.div_add_mod' m p
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact (Real.exp_pos _).le
  have hBx : ∀ (b : ℕ) (x : Fin (L ^ D)), Deep p x → expMean q σ ε θ b p x ≤ B := fun b x hx => by
    rw [hB]
    exact expMean_le hq1 hD hθ0.le hθ1 hlo.le hx
  rw [← hKm] at hu
  have h2 : expMean q σ ε θ a (K * p + k) u ≤ B ^ K * Real.exp (θ * k) :=
    expMean_mul_le hq1 hD hθ0.le hB0 hBx K a hu
  rw [hKm] at h2
  -- Markov's inequality
  have h3 : suppEx q (slab L D σ a m) (fun φ => if reach ε u (φ {u}) < s * m then (1 : ℝ) else 0) ≤
      Real.exp (θ * (s * m)) * expMean q σ ε θ a m u := by
    unfold expMean
    rw [← suppEx_const_mul]
    refine suppEx_mono_nested hq1 _ fun φ _ _ => ?_
    split_ifs with h
    · refine (Real.one_le_exp ?_).trans_eq (Real.exp_add _ _)
      have h5 := mul_le_mul_of_nonneg_left h.le hθ0.le
      linarith only [h5]
    · exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  refine h3.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_)
  rw [hB, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hKr : (K : ℝ) * p + k = m := by exact_mod_cast hKm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkr : (k : ℝ) ≤ p := by exact_mod_cast hkp.le
  have h5 : (K : ℝ) * p ≤ m := by linarith only [hKr, hk0]
  have h6 : (K : ℝ) * p * (θ * p) ≤ m * ((t - s) / 2) :=
    mul_le_mul h5 hθ2 (mul_nonneg hθ0.le hp0.le) (Nat.cast_nonneg m)
  have h7 : t * k ≤ |t| * p := mul_le_mul (le_abs_self t) hkr hk0 (abs_nonneg t)
  have h8 : t * ((K : ℝ) * p) = t * m - t * k := by
    rw [← hKr]
    ring
  have h9 : s * m + (-(t * ((K : ℝ) * p)) + (K : ℝ) * p * (θ * p)) + k ≤ -((t - s) / 4 * m) := by
    linarith only [h6, h7, h8, hkr, hmr]
  calc θ * (s * m) + ((K : ℝ) * (-(θ * (t * p)) + (θ * p) ^ 2) + θ * k)
      = θ * (s * m + (-(t * ((K : ℝ) * p)) + (K : ℝ) * p * (θ * p)) + k) := by ring
    _ ≤ θ * -((t - s) / 4 * m) := mul_le_mul_of_nonneg_left h9 hθ0.le
    _ = -(θ * (t - s) / 4 * m) := by ring

/-- Being ahead of the speed is unlikely. -/
theorem fast_le (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) {s : ℝ} (hs : speed q D σ < s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (L : ℕ) (ε : Fin D → ℤˣ) (a : ℕ) (u : Fin (L ^ D)), Deep m u →
      suppEx q (slab L D σ a m) (fun φ => if s * m ≤ reach ε u (φ {u}) then (1 : ℝ) else 0) ≤ δ := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨v, hv⟩ : ∃ v, v = speed q D σ := ⟨_, rfl⟩
  have hd : 0 < s - v := by linarith only [hs, hv]
  have hC : 0 < 3 + |v| := by linarith only [abs_nonneg v]
  obtain ⟨e, he⟩ : ∃ e, e = δ * (s - v) / (3 + |v|) := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]
    exact div_pos (mul_pos hδ hd) hC
  have he1 : e * (3 + |v|) = δ * (s - v) := by
    rw [he]
    exact div_mul_cancel₀ _ hC.ne'
  have hlow : v - e < speed q D σ := by linarith only [hv, he0]
  have hhigh : speed q D σ < v + e := by linarith only [hv, he0]
  obtain ⟨c, hc, m₁, h1⟩ := slow_le hq hD hlow
  obtain ⟨m₂, h2⟩ := Filter.eventually_atTop.1 ((tendsto_hi hq hD hσ).eventually_lt_const hhigh)
  obtain ⟨m₃, h3⟩ := exists_nat_ge (-Real.log e / c)
  refine ⟨max (max m₁ m₂) (max m₃ 1), fun m hm L ε a u hu => ?_⟩
  have hm1 : m₁ ≤ m := by omega
  have hm2 : m₂ ≤ m := by omega
  have hm3 : m₃ ≤ m := by omega
  have hm4 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm4
  have h5 : Real.exp (-(c * m)) ≤ e := by
    have h6 : -Real.log e / c ≤ (m : ℝ) := h3.trans (by exact_mod_cast hm3)
    rw [div_le_iff₀ hc] at h6
    have h7 : -(c * m) ≤ Real.log e := by linarith only [h6]
    exact (Real.exp_le_exp.2 h7).trans_eq (Real.exp_log he0)
  have h7 : EM q σ ε a m u ≤ (v + e) * m := by
    have h : hi q D σ m / m < v + e := h2 m hm2
    rw [div_lt_iff₀ hm0] at h
    exact (le_hi hq1 hD hu).trans h.le
  -- the reach is at least `(v - e) m`, up to the gain in the fast event and the loss in the slow event
  have h8 : suppEx q (slab L D σ a m) (fun φ => (v - e) * m +
      ((s - v) * m * (if s * m ≤ reach ε u (φ {u}) then (1 : ℝ) else 0) +
        -((1 + |v|) * m) * (if reach ε u (φ {u}) < (v - e) * m then (1 : ℝ) else 0))) ≤ EM q σ ε a m u := by
    unfold EM
    refine suppEx_mono_cone hq1 σ a m fun φ _ hne hc' => ?_
    have h10 := (abs_le.1 (abs_reach_cone hD ε hc' (hne _ (singleton_nonempty u)))).1
    obtain ⟨R, hR⟩ : ∃ R, R = reach ε u (φ {u}) := ⟨_, rfl⟩
    rw [← hR] at h10 ⊢
    have h11 : v * m ≤ |v| * m := mul_le_mul_of_nonneg_right (le_abs_self v) hm0.le
    have h12 : 0 < e * m := mul_pos he0 hm0
    have h13 : 0 < (s - v) * m := mul_pos hd hm0
    by_cases hf : s * m ≤ R
    · have hg : ¬ R < (v - e) * m := by
        rw [not_lt]
        linarith only [hf, h12, h13]
      rw [ite_eq_left hf, ite_eq_right hg]
      linarith only [hf, h12]
    · rw [ite_eq_right hf]
      by_cases hg : R < (v - e) * m
      · rw [ite_eq_left hg]
        linarith only [h10, h11, h12]
      · rw [ite_eq_right hg]
        linarith only [not_lt.1 hg]
  have key : ∀ P Q : ℝ, (v - e) * m + ((s - v) * m * P + -((1 + |v|) * m) * Q) ≤ (v + e) * m → Q ≤ e → P ≤ δ := by
    intro P Q hP hQ
    have h10 : (1 + |v|) * m * Q ≤ (1 + |v|) * m * e :=
      mul_le_mul_of_nonneg_left hQ (mul_nonneg (by linarith only [abs_nonneg v]) hm0.le)
    have h11 : e * (3 + |v|) * m = δ * (s - v) * m := by rw [he1]
    have h12 : (s - v) * m * P ≤ (s - v) * m * δ := by linarith only [hP, h10, h11]
    exact le_of_mul_le_mul_left h12 (mul_pos hd hm0)
  rw [suppEx_affine₂] at h8
  exact key _ _ (h8.trans h7) ((h1 m hm1 L ε a u hu).trans h5)

end StrongDesign.GridFront

end
