import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.SameDirection

/-!
# Random perfect matchings: two queries in the same direction, sharper rate

The argument of `Designs/Strong/Additive/SecondMoments/Matchings/Sharp/` with two changes. The one-layer inequality for
the potential `1 + (S/N)²` holds with the rate `11/20 + 3u/8`, `u = 2/(q² + 1)`, and the constant in front of the rate does
not grow with `n`, because a difference at two sites with unequal labels loses a factor `1/2` in every layer.

## Main results

* `meanPot_le_sharp`: the one-layer inequality.
* `matchingSameDirection_sharp`: the advantage is at most `11 n ρ^T` with `ρ = sameRate q`.
-/

open Matrix

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign

variable {n q : ℕ}

/-! ## The one-layer inequality -/

/-- The numerator of the difference of the two sides of `meanPot_le_sharp`, homogeneous of degree 4 in `(u, h)` and of
degree 3 in `(Y, Z)`. -/
def samePot (N u h Y Z : ℝ) : ℝ :=
  ((2 * h ^ 4 + 5 * h ^ 3 * u + 5 * h ^ 2 * u ^ 2) * N ^ 6 +
    (-16 * h ^ 4 + 10 * h ^ 3 * u - 45 * h ^ 2 * u ^ 2 - 20 * h * u ^ 3 + 5 * u ^ 4) * N ^ 5 +
    (48 * h ^ 4 - 270 * h ^ 3 * u - 160 * h ^ 2 * u ^ 2 + 400 * h * u ^ 3 - 100 * u ^ 4) * N ^ 4 +
    (-144 * h ^ 4 - 120 * h ^ 3 * u + 3160 * h ^ 2 * u ^ 2 - 3040 * h * u ^ 3 + 760 * u ^ 4) * N ^ 3 +
    (270 * h ^ 4 + 3935 * h ^ 3 * u - 11520 * h ^ 2 * u ^ 2 + 9440 * h * u ^ 3 - 2360 * u ^ 4) * N ^ 2 +
    (-4800 * h ^ 3 * u + 12000 * h ^ 2 * u ^ 2 - 9600 * h * u ^ 3 + 2400 * u ^ 4) * N) * Z ^ 3 +
  ((22 * h ^ 4 - 45 * h ^ 3 * u + 10 * h ^ 2 * u ^ 2 + 20 * h * u ^ 3 - 5 * u ^ 4) * N ^ 4 +
    (-196 * h ^ 4 + 340 * h ^ 3 * u + 290 * h ^ 2 * u ^ 2 - 520 * h * u ^ 3 + 130 * u ^ 4) * N ^ 3 +
    (468 * h ^ 4 + 210 * h ^ 3 * u - 4800 * h ^ 2 * u ^ 2 + 4800 * h * u ^ 3 - 1200 * u ^ 4) * N ^ 2 +
    (-124 * h ^ 4 - 5000 * h ^ 3 * u + 17520 * h ^ 2 * u ^ 2 - 14960 * h * u ^ 3 + 3740 * u ^ 4) * N +
    (-330 * h ^ 4 + 5375 * h ^ 3 * u - 15280 * h ^ 2 * u ^ 2 + 12480 * h * u ^ 3 - 3120 * u ^ 4)) * Y * Z ^ 2 +
  ((-10 * h ^ 3 * u - 35 * h ^ 2 * u ^ 2 + 40 * h * u ^ 3 - 10 * u ^ 4) * N ^ 2 +
    (-30 * h ^ 3 * u + 675 * h ^ 2 * u ^ 2 - 660 * h * u ^ 3 + 165 * u ^ 4) * N +
    (400 * h ^ 3 * u - 1800 * h ^ 2 * u ^ 2 + 1600 * h * u ^ 3 - 400 * u ^ 4)) * Y ^ 2 * Z +
  (-20 * h ^ 2 * u ^ 2 + 20 * h * u ^ 3 - 5 * u ^ 4) * Y ^ 3

/-- In the variables `N - 8`, `5u/2`, `1 - 5u/2`, `Y/N²`, `1 - Y/N²` all coefficients are positive. -/
theorem samePot_nonneg {m a b c d : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ samePot (8 + m) (2 / 5 * a) (a + b) ((8 + m) ^ 2 * c) (c + d) := by
  unfold samePot
  ring_nf
  positivity

theorem meanPot_eq_sharp {N u Y : ℝ} (hN : 8 ≤ N) :
    (11 / 20 + 3 * u / 8) * (1 + Y / N ^ 2) -
        N / (N + 1) * meanPot (2 * u - u ^ 2) N (labM2 N Y) (labM4 N Y) (labM6 N Y) =
      samePot N u 1 Y 1 / (40 * N ^ 2 * (N - 5) * (N - 3) * (N - 1) * (N + 1)) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by intro h; linarith
  have h2 : N - 2 ≠ 0 := by intro h; linarith
  have h3 : N - 3 ≠ 0 := by intro h; linarith
  have h4 : N - 4 ≠ 0 := by intro h; linarith
  have h5 : N - 5 ≠ 0 := by intro h; linarith
  have h6 : N + 1 ≠ 0 := by intro h; linarith
  simp only [meanPot, labM2, labM4, labM6, samePot]
  field_simp
  ring

/-- **One layer reduces the potential by the factor `11/20 + 3u/8`.** -/
theorem meanPot_le_sharp {N u Y : ℝ} (hN : 8 ≤ N) (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) (hY0 : 0 ≤ Y) (hY1 : Y ≤ N ^ 2) :
    N / (N + 1) * meanPot (2 * u - u ^ 2) N (labM2 N Y) (labM4 N Y) (labM6 N Y) ≤
      (11 / 20 + 3 * u / 8) * (1 + Y / N ^ 2) := by
  have hN0 : 0 < N ^ 2 := by positivity
  have h2 := samePot_nonneg (m := N - 8) (a := 5 / 2 * u) (b := 1 - 5 / 2 * u) (c := Y / N ^ 2) (d := 1 - Y / N ^ 2)
    (by linarith) (by linarith) (by linarith) (by positivity) (sub_nonneg.2 ((div_le_one hN0).2 hY1))
  rw [show 8 + (N - 8) = N by ring, show 2 / 5 * (5 / 2 * u) = u by ring, add_sub_cancel, add_sub_cancel,
    mul_div_cancel₀ _ hN0.ne'] at h2
  rw [← sub_nonneg, meanPot_eq_sharp hN]
  have h3 : 0 < N - 5 := by linarith
  have h4 : 0 < N - 3 := by linarith
  have h5 : 0 < N - 1 := by linarith
  positivity

/-! ## One layer -/

/-- The rate `11/20 + 3u/8` with `u = 2/(q² + 1)`. -/
def sameRate (q : ℕ) : ℝ := 11 / 20 + 3 * (2 / ((q : ℝ) ^ 2 + 1)) / 8

variable {p s : ℝ} {g : Config n → ℝ}

/-- One layer, a difference of type P. The proof is that of `layerMean_typeP`, with `meanPot_le_sharp`. -/
theorem layerMean_typeP_sharp (hq : 2 ≤ q) (hn : Even n) (hn10 : 10 ≤ n) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hg : ∀ (e : Gate n) (z : Config n), |g z - g (e.flip z)| ≤ edgeBound p s ((n : ℝ) - 2) z e.fst e.snd)
    (e : Gate n) (x : Config n) (hx : x e.fst = x e.snd) :
    |layerMean (q : ℝ) g x - layerMean (q : ℝ) g (e.flip x)| ≤ (sameRate q * p + s / 2) *
      (1 + (spinSum x - spin (x e.fst) - spin (x e.snd)) ^ 2 / ((n : ℝ) - 2) ^ 2) := by
  have hr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold sameRate
  generalize (q : ℝ) = r at hr ⊢
  have hr1 : 1 < r := by linarith
  obtain ⟨a, b, hab⟩ := e
  simp only at hx ⊢
  set S := spinSum x - spin (x a) - spin (x b) with hS
  set N : ℝ := (n : ℝ) - 2 with hN
  set u : ℝ := 2 / (r ^ 2 + 1) with hu
  have hN8 : 8 ≤ N := by
    have : (10 : ℝ) ≤ n := by exact_mod_cast hn10
    linarith
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hYN : S ^ 2 ≤ N ^ 2 := abs_spinSum_sub_le x hab
  set M2 := labelMoment N S 2 with hM2
  set B := p * meanPot (eta r ^ 2) N M2 (labelMoment N S 4) (labelMoment N S 6) +
    s * ((1 - eta r ^ 2 * M2) / 2) with hB
  have key : (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      |(schedKernel r ((matchLayer σ).map toGate) *ᵥ g) x -
        (schedKernel r ((matchLayer σ).map toGate) *ᵥ g) (Gate.flip ⟨a, b, hab⟩ x)| ≤ ((n : ℝ) - 2) / (n - 1) * B := by
    refine sum_perm_le hn (by omega) hab _ (fun σ k k' ha hb h => ?_) fun k k' h => ?_
    · have hk : k ≠ k' := fun e => hab (by rw [← ha, ← hb, e])
      subst ha hb
      rw [layer_matched hr1 hn σ h hk, sched_cons_mulVec, gate_mulVec_flip hr1, sub_self, abs_zero]
    · refine (fibSum_mono (G := fun σ =>
        p * potP (eta r) N (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k')))) (eqOn (restGates σ k k') x) +
          (s / 2 * 1 + -(s * eta r ^ 2 / 2) * (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k')))))) ?_).trans
        (le_of_eq ?_)
      · intro σ ha hb
        subst ha hb
        rw [layer_split hr1 hn σ h]
        refine (layer_typeP hr1 hg (four_sites hn σ h) (restOf_restGates hn σ h) x hx).trans (le_of_eq ?_)
        ring
      · rw [fibSum_add, fibSum_add, fibSum_const_mul, fibSum_const_mul, fibSum_const_mul, fibSum_one,
          fibSum_potP hn h x hS.symm, fibSum_mates hn h x hS.symm]
        ring
  have hfrac : ((n : ℝ) - 2) / (n - 1) = N / (N + 1) := by
    rw [hN]
    congr 1
    ring
  have h1 := meanPot_le_sharp hN8 hu0 hu1 (sq_nonneg S) hYN
  have h2 := flipProb_le hN8 hu0 hu1 (sq_nonneg S)
  rw [← eta_sq, ← labelMoment_two hN8] at h1 h2
  rw [← labelMoment_four hN8, ← labelMoment_six hN8] at h1
  have h3 : 0 ≤ S ^ 2 / N ^ 2 := by positivity
  rw [layerMean_sub]
  refine (abs_inv_factorial_mul_sum_le _).trans (key.trans ?_)
  rw [hfrac, hB]
  have h4 := mul_le_mul_of_nonneg_left h1 hp
  have h5 := mul_le_mul_of_nonneg_left h2 (div_nonneg hs zero_le_two)
  have h6 := mul_nonneg (div_nonneg hs zero_le_two) h3
  linarith only [h4, h5, h6]

/-! ## `T` layers -/

theorem sameRate_ge (q : ℕ) : 11 / 20 ≤ sameRate q := by
  unfold sameRate
  linarith only [show 0 ≤ 3 * (2 / ((q : ℝ) ^ 2 + 1)) / 8 by positivity]

/-- **One step after `T` layers.** -/
theorem edge_after_layers_sharp (hq : 2 ≤ q) (hn : Even n) (hn10 : 10 ≤ n) {f : Config n → ℝ}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (T : ℕ) (e : Gate n) (z : Config n) :
    |((labelKernel q (matchingBlock n) ^ T) *ᵥ f) z - ((labelKernel q (matchingBlock n) ^ T) *ᵥ f) (e.flip z)| ≤
      edgeBound (11 * sameRate q ^ T - 10 * (1 / 2) ^ T) ((1 / 2) ^ T) ((n : ℝ) - 2) z e.fst e.snd := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have hρ := sameRate_ge q
  induction T generalizing e z with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, pow_zero, pow_zero]
    obtain ⟨h1, h2⟩ := hf z
    obtain ⟨h3, h4⟩ := hf (e.flip z)
    have h5 : |f z - f (e.flip z)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    unfold edgeBound
    split_ifs
    · have : 0 ≤ (spinSum z - spin (z e.fst) - spin (z e.snd)) ^ 2 / ((n : ℝ) - 2) ^ 2 := by positivity
      linarith
    · exact h5
  | succ T ih =>
    have hsT : (0 : ℝ) ≤ (1 / 2) ^ T := by positivity
    have hle : (1 / 2 : ℝ) ^ T ≤ sameRate q ^ T := pow_le_pow_left₀ (by norm_num) (by linarith only [hρ]) T
    have hp : 0 ≤ 11 * sameRate q ^ T - 10 * (1 / 2) ^ T := by linarith only [hsT, hle]
    rw [pow_succ', ← Matrix.mulVec_mulVec, labelKernel_matchingBlock]
    unfold edgeBound
    split_ifs with hx
    · refine (layerMean_typeP_sharp hq hn hn10 hp hsT ih e z hx).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h1 := mul_le_mul_of_nonneg_right hρ hsT
      rw [pow_succ, pow_succ]
      linarith only [h1]
    · refine (layerMean_typeS hq' hn (by omega) hsT ih e z hx).trans ?_
      rw [pow_succ]
      have h1 : ((n : ℝ) - 2) / (n - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hsT zero_le_two)
      linarith only [h2]

/-- The distance of the rows of the averaged label chain from the sector projection. -/
theorem sum_pos_sector_sub_matching_le_sharp (hq : 2 ≤ q) (hn : Even n) (hn10 : 10 ≤ n) (T : ℕ) (σ : Config n) :
    ∑ τ, max (sectorKernel (q : ℝ) σ τ - (labelKernel q (matchingBlock n) ^ T) σ τ) 0 ≤ 11 * n * sameRate q ^ T := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have hρ := sameRate_ge q
  have hρT : 0 ≤ sameRate q ^ T := pow_nonneg (by linarith only [hρ]) T
  refine sum_pos_sector_sub_le_of_osc hq1 _ ?_ ?_ (fun f hf x y hxy => ?_) σ
  · rw [← labelKernel_matchingSchedule]
    exact labelKernel_stationary hq _
  · rw [← labelKernel_matchingSchedule]
    exact fun _ _ => labelKernel_parity hq _
  have hedge : ∀ (e : Gate n) (z : Config n), |((labelKernel q (matchingBlock n) ^ T) *ᵥ f) z -
      ((labelKernel q (matchingBlock n) ^ T) *ᵥ f) (e.flip z)| ≤ 22 * sameRate q ^ T := by
    intro e z
    refine (edge_after_layers_sharp hq hn hn10 hf T e z).trans ?_
    have hsT : (0 : ℝ) ≤ (1 / 2) ^ T := by positivity
    have hle : (1 / 2 : ℝ) ^ T ≤ sameRate q ^ T := pow_le_pow_left₀ (by norm_num) (by linarith only [hρ]) T
    unfold edgeBound
    split_ifs
    · have h2 : (spinSum z - spin (z e.fst) - spin (z e.snd)) ^ 2 / ((n : ℝ) - 2) ^ 2 ≤ 1 :=
        (div_le_one (by nlinarith only [hn'])).2 (abs_spinSum_sub_le z e.ne)
      have h3 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ 11 * sameRate q ^ T - 10 * (1 / 2) ^ T by linarith only [hsT, hle])
      linarith only [h3, hsT]
    · linarith only [hle, hρT]
  have h := abs_sub_le_of_parity (by positivity) hedge y x hxy.symm
  refine (le_abs_self _).trans (h.trans_eq ?_)
  ring

/-- **Two queries in the same direction.** -/
theorem matchingSameDirection_sharp [NeZero q] (hq : 2 ≤ q) (hn : Even n) (hn10 : 10 ≤ n) {T : ℕ} (hT : 1 ≤ T)
    {Q₁ Q₂ : Query} (hQ : Q₁.forward = Q₂.forward) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (matchingSchedule n T).advantage Q₁ Q₂ x ≤ 11 * n * sameRate q ^ T := by
  classical
  have h := advantage_same_le_labelKernel hq (by omega) (matchingSchedule n T) Q₁ Q₂ hQ x
    (δ := 11 * n * sameRate q ^ T)
    (by rw [labelKernel_matchingSchedule]; exact sum_pos_sector_sub_matching_le_sharp hq hn hn10 T)
    (by rw [labelKernel_matchingSchedule_rev hq]; exact sum_pos_sector_sub_matching_le_sharp hq hn hn10 T)
  refine h.trans (le_of_eq ?_)
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun σ _ => ?_
  exact mul_eq_zero_of_right _ (ite_eq_left (everyTouched_matchSched hn hT σ))

end StrongDesign

end
