import Misc.Designs.Sharpenings.MatchingsHoles.Tail

/-!
# The scalar recursion for the components

Let `u = 2/(q² + 1)` and `a = (q² + 1)^(-1/2)`, so `2 a² = u`. If the components on `w` sites are at most `y^w`, one random
perfect matching gives at most the average of `s(y)^(w - 2 I) d(y)^I`, where `I` is the number of pairs inside the set,
`s(y) = u y + a y²` and `d(y) = 2 a y + y²`. For many sites `d(y) > s(y)²`, so pairs inside the set are noise. The noise is of
order `√(w/n)` per site.

## Main result

* **`exists_scalar_bound`**: from a small start `z₀^w` the bound `(z₀ r^T + √(w/n)/5)^w`, plus an exponentially small term, is
  preserved for every `r > u`. As soon as `n r^(2T) ≤ 1`, the squares of the bounds have a bounded sum over all subsets of a
  set of at most `η n` sites.

## Proof idea

* `permAvg_weight_le`: the average of `A^(w - 2 I) D^I` is at most `(A exp (t w/(2n)))^w` with `t = max 1 (D/A²)`, by the
  exponential moments of the number `I` of pairs inside the set.
* `rate_step`: for small `y` and `w/n` this is at most `(u + g) y` per site, for a given `g > 0`. The bound for sets of at most
  `2w` sites has `y = z + √(2w/n)/5`, and `(u + g) √2 ≤ 1` leaves room for the second term.
* `scalar_induct`: the induction over the layers. Sets of more than `η n/2` sites are covered by the start bound.
* `sum_sq_bound_le`: the sum over the subsets, with `binom(n, w) ≤ n^w/w!` and `w^w/w! ≤ e^w`.
-/

open Finset

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

/-- `(q² + 1)^(-1/2)` -/
def rateA (q : ℕ) : ℝ := (Real.sqrt ((q : ℝ) ^ 2 + 1))⁻¹

/-- `2/(q² + 1)` -/
def rateU (q : ℕ) : ℝ := 2 / ((q : ℝ) ^ 2 + 1)

/-- The factor of a site whose partner is not in the set. -/
def oneW (q : ℕ) (y : ℝ) : ℝ := rateU q * y + rateA q * y ^ 2

/-- The factor of a pair inside the set. -/
def twoW (q : ℕ) (y : ℝ) : ℝ := 2 * rateA q * y + y ^ 2

theorem two_mul_rateA_sq (q : ℕ) : 2 * rateA q ^ 2 = rateU q := by
  unfold rateA rateU
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  ring

theorem rateU_pos (q : ℕ) : 0 < rateU q := by
  unfold rateU
  positivity

theorem rateA_pos (q : ℕ) : 0 < rateA q := by
  unfold rateA
  exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem rateU_le {q : ℕ} (hq : 2 ≤ q) : rateU q ≤ 2 / 5 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h : (5 : ℝ) ≤ (q : ℝ) ^ 2 + 1 := by nlinarith only [hq']
  unfold rateU
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h

theorem rateA_le {q : ℕ} (hq : 2 ≤ q) : rateA q ≤ 9 / 20 := by
  have h1 := two_mul_rateA_sq q
  have h2 := rateU_le hq
  by_contra h
  have h3 : 9 / 20 < rateA q := not_le.1 h
  nlinarith only [h1, h2, h3]

theorem rateU_add_rateA_le {q : ℕ} (hq : 2 ≤ q) : rateU q + rateA q ≤ 17 / 20 := by
  linarith only [rateU_le hq, rateA_le hq]

theorem insideCount_two_mul_le {n : ℕ} (B : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : 2 * insideCount B σ ≤ B.card := by
  unfold insideCount
  set F : Finset (Fin (n / 2)) := univ.filter fun i : Fin (n / 2) => ptA σ i ∈ B ∧ ptB σ i ∈ B with hF
  have hA : Function.Injective (ptA σ) := by
    intro i j h
    have h1 := congrArg Fin.val (σ.injective h)
    change 2 * i.val = 2 * j.val at h1
    exact Fin.ext (by omega)
  have hB : Function.Injective (ptB σ) := by
    intro i j h
    have h1 := congrArg Fin.val (σ.injective h)
    change 2 * i.val + 1 = 2 * j.val + 1 at h1
    exact Fin.ext (by omega)
  have h3 : Disjoint (F.image (ptA σ)) (F.image (ptB σ)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, hi⟩ := mem_image.1 hx
    obtain ⟨j, _, hj⟩ := mem_image.1 hy
    have h1 := congrArg Fin.val (σ.injective (hi.trans hj.symm))
    change 2 * i.val = 2 * j.val + 1 at h1
    omega
  have h4 : F.image (ptA σ) ∪ F.image (ptB σ) ⊆ B := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      rw [hF] at hi
      exact (mem_filter.1 hi).2.1
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      rw [hF] at hi
      exact (mem_filter.1 hi).2.2
  have h5 := card_le_card h4
  rw [card_union_of_disjoint h3, card_image_of_injective _ hA, card_image_of_injective _ hB] at h5
  omega

/-- `c T B` obeys the recursion of the components: a bound `y^w + ρ` for all sets of at most `2 |B|` sites gives the averaged
bound for `B` after one more layer. -/
def CompRecursion (q n : ℕ) (c : ℕ → Finset (Fin n) → ℝ) : Prop :=
  ∀ (T : ℕ) (B : Finset (Fin n)) (y ρ : ℝ), 0 ≤ y → 0 ≤ ρ →
    (∀ B' : Finset (Fin n), B'.card ≤ 2 * B.card → c T B' ≤ y ^ B'.card + ρ) →
      c (T + 1) B ≤ StrongKDesign.permAvg n fun σ =>
        oneW q y ^ (B.card - 2 * insideCount B σ) * twoW q y ^ insideCount B σ +
          ρ * ((rateU q + rateA q) ^ (B.card - 2 * insideCount B σ) * (1 + 2 * rateA q) ^ insideCount B σ)

/-! ## One layer -/

/-- The average of a product over the sites and the pairs inside `B`. -/
theorem permAvg_weight_le {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) (B : Finset (Fin n)) {A D : ℝ} (hA : 0 < A) (hD : 0 ≤ D) :
    permAvg n (fun σ => A ^ (B.card - 2 * insideCount B σ) * D ^ insideCount B σ) ≤
      (A * Real.exp (max 1 (D / A ^ 2) * ((B.card : ℝ) / n / 2))) ^ B.card := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = max 1 (D / A ^ 2) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans_eq ht.symm
  have ht2 : D / A ^ 2 ≤ t := (le_max_right _ _).trans_eq ht.symm
  have hD' : D ≤ A ^ 2 * t := by
    rw [div_le_iff₀ (by positivity)] at ht2
    linarith only [ht2]
  have hpt : ∀ σ : Equiv.Perm (Fin n), A ^ (B.card - 2 * insideCount B σ) * D ^ insideCount B σ ≤
      A ^ B.card * t ^ insideCount B σ := by
    intro σ
    have e : A ^ B.card = A ^ (B.card - 2 * insideCount B σ) * (A ^ 2) ^ insideCount B σ := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (insideCount_two_mul_le B σ)]
    calc A ^ (B.card - 2 * insideCount B σ) * D ^ insideCount B σ
        ≤ A ^ (B.card - 2 * insideCount B σ) * (A ^ 2 * t) ^ insideCount B σ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hD' _) (by positivity)
      _ = A ^ B.card * t ^ insideCount B σ := by rw [e, mul_pow, mul_assoc]
  rw [← ht]
  refine (permAvg_mono hpt).trans ?_
  rw [permAvg_const_mul, mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left ((permAvg_pow_insideCount_le hn h2 B ht1).trans (Real.exp_le_exp.2 ?_))
    (by positivity)
  have e : (B.card : ℝ) * (t * ((B.card : ℝ) / n / 2)) = t * ((B.card : ℝ) ^ 2 / (2 * n)) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith only) (by positivity)

theorem exp_le_one_add_two_mul {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : Real.exp s ≤ 1 + 2 * s := by
  have h2 := Real.add_one_le_exp (-s)
  have h3 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos s).le
  rw [h3] at h4
  have h5 : 0 ≤ s * (1 - 2 * s) := mul_nonneg h0 (by linarith only [h1])
  have h6 : 0 < 1 - s := by linarith only [h1]
  refine le_of_mul_le_mul_right ?_ h6
  linarith only [h4, h5]

/-- **The rate of one layer.** The error in `y = z + d/5` comes from pairs inside the set; `d² = 2 x` and `x = w/n`. -/
theorem rate_step {u a g z d x : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 2 / 5) (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) (hg0 : 0 < g)
    (hg1 : u + g ≤ 7 / 10) (hz0 : 0 ≤ z) (hz : z ≤ g / 8) (hd0 : 0 < d) (hd : d ≤ g * u ^ 2 / 10)
    (hx : d ^ 2 = 2 * x) :
    (u * (z + d / 5) + a * (z + d / 5) ^ 2) *
        Real.exp (max 1 ((2 * a * (z + d / 5) + (z + d / 5) ^ 2) / (u * (z + d / 5) + a * (z + d / 5) ^ 2) ^ 2) *
          (x / 2)) ≤ (u + g) * (z + d / 5) := by
  have hg2 : g ≤ 7 / 10 := by linarith only [hg1, hu0]
  have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu0, hu1]
  have hgu : g * u ^ 2 ≤ g := by
    have := mul_le_mul_of_nonneg_left hu2 hg0.le
    linarith only [this]
  have hyd : d / 5 ≤ z + d / 5 := by linarith only [hz0]
  have hyg : z + d / 5 ≤ g / 4 := by linarith only [hz, hd, hgu, hg0]
  have hy0 : 0 < z + d / 5 := by linarith only [hz0, hd0]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = z + d / 5 := ⟨_, rfl⟩
  rw [← hy] at hyd hyg hy0 ⊢
  have hy1 : y ≤ 1 := by linarith only [hyg, hg2]
  have hx0 : 0 < x := by
    have := pow_pos hd0 2
    linarith only [this, hx]
  have hA : 0 < u * y + a * y ^ 2 := by positivity
  have ht : max 1 ((2 * a * y + y ^ 2) / (u * y + a * y ^ 2) ^ 2) ≤ 2 / (u ^ 2 * y) := by
    refine max_le ?_ ?_
    · rw [le_div_iff₀ (by positivity), one_mul]
      have := mul_le_mul hu2 hy1 hy0.le zero_le_one
      linarith only [this]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : (2 * a * y + y ^ 2) * (u ^ 2 * y) = (u * y) ^ 2 * (2 * a + y) := by ring
      have e2 : (u * y) ^ 2 ≤ (u * y + a * y ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2
      have e3 : (u * y) ^ 2 * (2 * a + y) ≤ (u * y) ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [ha1, hy1]) (sq_nonneg _)
      rw [e1]
      linarith only [e2, e3]
  have hs : max 1 ((2 * a * y + y ^ 2) / (u * y + a * y ^ 2) ^ 2) * (x / 2) ≤ g / 4 := by
    calc max 1 ((2 * a * y + y ^ 2) / (u * y + a * y ^ 2) ^ 2) * (x / 2) ≤ 2 / (u ^ 2 * y) * (x / 2) :=
          mul_le_mul_of_nonneg_right ht (by positivity)
      _ = x / (u ^ 2 * y) := by ring
      _ ≤ g / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have k1 := mul_le_mul_of_nonneg_left hd hd0.le
        have k2 := mul_le_mul_of_nonneg_right hyd (show 0 ≤ g * u ^ 2 / 4 by positivity)
        nlinarith only [k1, k2, hx]
  have hs0 : 0 ≤ max 1 ((2 * a * y + y ^ 2) / (u * y + a * y ^ 2) ^ 2) * (x / 2) :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have he := exp_le_one_add_two_mul hs0 (by linarith only [hs, hg2])
  have he' : Real.exp (max 1 ((2 * a * y + y ^ 2) / (u * y + a * y ^ 2) ^ 2) * (x / 2)) ≤ 1 + g / 2 := by
    linarith only [he, hs]
  have k1 : u + a * y ≤ u + g / 8 := by
    have := mul_le_mul ha1 hyg hy0.le (by norm_num)
    linarith only [this]
  have k2 : (u + g / 8) * (1 + g / 2) ≤ u + g := by
    have m1 := mul_le_mul_of_nonneg_right hu1 hg0.le
    have m2 := mul_le_mul_of_nonneg_right hg2 hg0.le
    nlinarith only [m1, m2, hg0]
  calc (u * y + a * y ^ 2) * Real.exp (max 1 ((2 * a * y + y ^ 2) / (u * y + a * y ^ 2) ^ 2) * (x / 2))
      ≤ (u * y + a * y ^ 2) * (1 + g / 2) := mul_le_mul_of_nonneg_left he' hA.le
    _ = y * ((u + a * y) * (1 + g / 2)) := by ring
    _ ≤ y * ((u + g / 8) * (1 + g / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k1 (by linarith only [hg0])) hy0.le
    _ ≤ y * (u + g) := mul_le_mul_of_nonneg_left k2 hy0.le
    _ = (u + g) * y := mul_comm _ _

/-- The factor of the constant term is at most `1`. -/
theorem rest_step {u a g d x : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 2 / 5) (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    (hua : u + a ≤ 17 / 20) (_hg0 : 0 < g) (hg1 : g ≤ 7 / 10) (hd0 : 0 < d) (hd : d ≤ g * u ^ 2 / 10)
    (hx : d ^ 2 = 2 * x) :
    (u + a) * Real.exp (max 1 ((1 + 2 * a) / (u + a) ^ 2) * (x / 2)) ≤ 1 := by
  have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu0, hu1]
  have hx0 : 0 < x := by
    have := pow_pos hd0 2
    linarith only [this, hx]
  have ht : max 1 ((1 + 2 * a) / (u + a) ^ 2) ≤ 2 / u ^ 2 := by
    refine max_le ?_ ?_
    · rw [le_div_iff₀ (by positivity), one_mul]
      linarith only [hu2]
    · have e1 : u ^ 2 ≤ (u + a) ^ 2 := pow_le_pow_left₀ hu0.le (le_add_of_nonneg_right ha0.le) 2
      exact div_le_div₀ (by norm_num) (by linarith only [ha1]) (by positivity) e1
  have hs : max 1 ((1 + 2 * a) / (u + a) ^ 2) * (x / 2) ≤ 1 / 16 := by
    calc max 1 ((1 + 2 * a) / (u + a) ^ 2) * (x / 2) ≤ 2 / u ^ 2 * (x / 2) :=
          mul_le_mul_of_nonneg_right ht (by positivity)
      _ = x / u ^ 2 := by ring
      _ ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have k1 : d ≤ u ^ 2 / 10 := by
          have := mul_le_mul_of_nonneg_right hg1 (sq_nonneg u)
          linarith only [this, hd, sq_nonneg u]
        have k2 : d ≤ 1 / 10 := by linarith only [k1, hu2]
        have k3 : d * d ≤ u ^ 2 / 10 * (1 / 10) := mul_le_mul k1 k2 hd0.le (by positivity)
        nlinarith only [k3, hx, sq_nonneg u]
  have hs0 : 0 ≤ max 1 ((1 + 2 * a) / (u + a) ^ 2) * (x / 2) :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have he := exp_le_one_add_two_mul hs0 (by linarith only [hs])
  have he' : Real.exp (max 1 ((1 + 2 * a) / (u + a) ^ 2) * (x / 2)) ≤ 9 / 8 := by linarith only [he, hs]
  calc (u + a) * Real.exp (max 1 ((1 + 2 * a) / (u + a) ^ 2) * (x / 2)) ≤ 17 / 20 * (9 / 8) :=
        mul_le_mul hua he' (Real.exp_pos _).le (by norm_num)
    _ ≤ 1 := by norm_num

/-! ## The induction over the layers -/

/-- One layer for a nonempty set of at most `η n / 2` sites. -/
theorem scalar_step {q n : ℕ} (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {B : Finset (Fin n)} (hB : 1 ≤ B.card)
    {r g z ρ : ℝ} (hg0 : 0 < g) (hg1 : rateU q + g ≤ 7 / 10) (hgr : rateU q + g ≤ r) (hz0 : 0 ≤ z) (hz : z ≤ g / 8)
    (hρ0 : 0 ≤ ρ) (hη : 2 * ((B.card : ℝ) / n) ≤ (g * rateU q ^ 2 / 10) ^ 2) :
    StrongKDesign.permAvg n (fun σ =>
        oneW q (z + Real.sqrt (2 * ((B.card : ℝ) / n)) / 5) ^ (B.card - 2 * insideCount B σ) *
            twoW q (z + Real.sqrt (2 * ((B.card : ℝ) / n)) / 5) ^ insideCount B σ +
          ρ * ((rateU q + rateA q) ^ (B.card - 2 * insideCount B σ) * (1 + 2 * rateA q) ^ insideCount B σ)) ≤
      (z * r + 1 / 5 * Real.sqrt ((B.card : ℝ) / n)) ^ B.card + ρ := by
  have hu0 := rateU_pos q
  have hu1 := rateU_le hq
  have ha0 := rateA_pos q
  have ha1 : rateA q ≤ 1 / 2 := (rateA_le hq).trans (by norm_num)
  have hua := rateU_add_rateA_le hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw : (0 : ℝ) < B.card := by exact_mod_cast hB
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (B.card : ℝ) / n := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  rw [← hx] at hη ⊢
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Real.sqrt (2 * x) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact Real.sqrt_pos.2 (by positivity)
  have hdsq : d ^ 2 = 2 * x := by
    rw [hd]
    exact Real.sq_sqrt (by positivity)
  have hdle : d ≤ g * rateU q ^ 2 / 10 := by
    rw [hd]
    exact Real.sqrt_le_iff.2 ⟨by positivity, hη⟩
  rw [← hd]
  have hy0 : 0 < z + d / 5 := by positivity
  have hA : 0 < oneW q (z + d / 5) := by
    unfold oneW
    positivity
  have hD : 0 ≤ twoW q (z + d / 5) := by
    unfold twoW
    positivity
  rw [permAvg_add, permAvg_const_mul]
  refine add_le_add ?_ ?_
  · refine (permAvg_weight_le hn h2 B hA hD).trans ?_
    rw [← hx]
    refine pow_le_pow_left₀ (mul_pos hA (Real.exp_pos _)).le ?_ _
    have k1 : oneW q (z + d / 5) * Real.exp (max 1 (twoW q (z + d / 5) / oneW q (z + d / 5) ^ 2) * (x / 2)) ≤
        (rateU q + g) * (z + d / 5) :=
      rate_step hu0 hu1 ha0 ha1 hg0 hg1 hz0 hz hd0 hdle hdsq
    have k2 : (rateU q + g) * d ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le ?_
      have m1 : (rateU q + g) ^ 2 ≤ (7 / 10) ^ 2 := pow_le_pow_left₀ (by positivity) hg1 2
      have m2 := mul_le_mul_of_nonneg_right m1 (sq_nonneg d)
      rw [mul_pow]
      linarith only [m2, hdsq, hx0]
    have k3 := mul_le_mul_of_nonneg_left hgr hz0
    linarith only [k1, k2, k3]
  · refine mul_le_of_le_one_right hρ0 ?_
    refine (permAvg_weight_le hn h2 B (by positivity) (by positivity)).trans ?_
    rw [← hx]
    exact pow_le_one₀ (by positivity)
      (rest_step hu0 hu1 ha0 ha1 hua hg0 (by linarith only [hg1, hu0]) hd0 hdle hdsq)

/-- **The bound after `T` layers.** -/
theorem scalar_induct {q n : ℕ} (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {c : ℕ → Finset (Fin n) → ℝ}
    (hrec : CompRecursion q n c) {r g η z₀ ρ : ℝ} (hg0 : 0 < g) (hg1 : rateU q + g ≤ 7 / 10) (hgr : rateU q + g ≤ r)
    (hr1 : r < 1) (hη : η ≤ (g * rateU q ^ 2 / 10) ^ 2) (hz0 : 0 ≤ z₀) (hz : z₀ ≤ g / 8) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ w : ℕ, η * n / 2 < w → z₀ ^ w ≤ ρ)
    (hstart : ∀ T B, (B.card : ℝ) ≤ η * n → c T B ≤ z₀ ^ B.card) :
    ∀ (T : ℕ) (B : Finset (Fin n)), (B.card : ℝ) ≤ η * n →
      c T B ≤ (z₀ * r ^ T + 1 / 5 * Real.sqrt ((B.card : ℝ) / n)) ^ B.card + ρ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr0 : 0 < r := by linarith only [rateU_pos q, hg0, hgr]
  intro T
  induction T with
  | zero =>
    intro B hB
    refine (hstart 0 B hB).trans (le_add_of_le_of_nonneg (pow_le_pow_left₀ hz0 ?_ _) hρ0)
    rw [pow_zero, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ T ih =>
    intro B hB
    rcases lt_or_ge (η * n / 2) (B.card : ℝ) with h | h
    · exact (hstart (T + 1) B hB).trans ((hρ _ h).trans (le_add_of_nonneg_left (by positivity)))
    rcases Nat.eq_zero_or_pos B.card with h0 | h0
    · refine (hstart (T + 1) B hB).trans ?_
      rw [h0, pow_zero, pow_zero]
      exact le_add_of_nonneg_right hρ0
    have hz' : z₀ * r ^ T ≤ g / 8 := (mul_le_of_le_one_right hz0 (pow_le_one₀ hr0.le hr1.le)).trans hz
    have hx : 2 * ((B.card : ℝ) / n) ≤ (g * rateU q ^ 2 / 10) ^ 2 := by
      refine le_trans ?_ hη
      rw [← mul_div_assoc, div_le_iff₀ hn0]
      linarith only [h]
    have h1 := hrec T B (z₀ * r ^ T + Real.sqrt (2 * ((B.card : ℝ) / n)) / 5) ρ (by positivity) hρ0 fun B' hB' => by
      have m1 : (B'.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hB'
      refine (ih B' (by linarith only [m1, h])).trans (add_le_add (pow_le_pow_left₀ (by positivity) ?_ _) le_rfl)
      have m2 : Real.sqrt ((B'.card : ℝ) / n) ≤ Real.sqrt (2 * ((B.card : ℝ) / n)) := by
        refine Real.sqrt_le_sqrt ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right m1 hn0.le
      linarith only [m2]
    refine h1.trans ((scalar_step hq hn h2 h0 hg0 hg1 hgr (by positivity) hz' hρ0 hx).trans (le_of_eq ?_))
    rw [pow_succ, mul_assoc]

/-! ## The sum over the subsets -/

theorem sum_powerset_card {ι : Type*} (S : Finset ι) (f : ℕ → ℝ) :
    ∑ B ∈ S.powerset, f B.card = ∑ m ∈ range (S.card + 1), (S.card.choose m : ℝ) * f m := by
  have hm : ∀ B ∈ S.powerset, B.card ∈ range (S.card + 1) := fun B hB =>
    mem_range.2 (Nat.lt_succ_of_le (card_le_card (mem_powerset.1 hB)))
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun m _ => ?_
  have h : ∀ B ∈ S.powerset.filter (fun B => B.card = m), f B.card = f m := fun B hB => by
    rw [(mem_filter.1 hB).2]
  rw [sum_congr rfl h, sum_const, ← powersetCard_eq_filter, card_powersetCard, nsmul_eq_mul]

theorem add_sq_le_two (p r : ℝ) : (p + r) ^ 2 ≤ 2 * p ^ 2 + 2 * r ^ 2 := by
  nlinarith only [sq_nonneg (p - r)]

/-- `binom(s, m) (m/(10 n))^m ≤ 2^(-m)` for `s ≤ n`. -/
theorem choose_mul_pow_le {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) (m : ℕ) :
    (s.choose m : ℝ) * ((m : ℝ) / (10 * n)) ^ m ≤ (1 / 2) ^ m := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
  have h0 : (s.choose m : ℝ) ≤ (s : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m s
  have h1 : (s.choose m : ℝ) ≤ (n : ℝ) ^ m / m.factorial :=
    h0.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs' m) (Nat.cast_nonneg _))
  have h2 := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have h3 : Real.exp (m : ℝ) ≤ 5 ^ m := by
    have e : Real.exp (m : ℝ) = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) m
  have key : ∀ N I M F Z : ℝ, N * I = 1 → N / F * (M * Z * I) = M / F * Z := fun N I M F Z h => by
    linear_combination (M * Z / F) * h
  have e1 : (n : ℝ) ^ m * ((n : ℝ)⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hn0, one_pow]
  have e2 : ((m : ℝ) / (10 * n)) ^ m = (m : ℝ) ^ m * (1 / 10) ^ m * ((n : ℝ)⁻¹) ^ m := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  calc (s.choose m : ℝ) * ((m : ℝ) / (10 * n)) ^ m ≤ (n : ℝ) ^ m / m.factorial * ((m : ℝ) / (10 * n)) ^ m :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (m : ℝ) ^ m / m.factorial * (1 / 10) ^ m := by
        rw [e2]
        exact key _ _ _ _ _ e1
    _ ≤ 5 ^ m * (1 / 10) ^ m := mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
    _ = (1 / 2) ^ m := by rw [← mul_pow, show (5 : ℝ) * (1 / 10) = 1 / 2 by norm_num]

/-- The square of the bound for one nonempty set. -/
theorem sq_bound_le {n w : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : (n : ℝ) * z ^ 2 ≤ 1 / 100) :
    ((z + 1 / 5 * Real.sqrt ((w : ℝ) / n)) ^ w) ^ 2 ≤ ((w : ℝ) / (10 * n)) ^ w := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← pow_mul, mul_comm w 2, pow_mul]
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h
    simp
  have hw : (1 : ℝ) ≤ w := by exact_mod_cast h
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt ((w : ℝ) / n) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = (w : ℝ) / n := by
    rw [hs]
    exact Real.sq_sqrt (by positivity)
  have h5 : (n : ℝ) * s ^ 2 = w := by
    have hn' : (n : ℝ) ≠ 0 := hn0.ne'
    rw [hs2]
    field_simp
  rw [← hs, le_div_iff₀ (by positivity)]
  have h3 : (z + 1 / 5 * s) ^ 2 ≤ 2 * z ^ 2 + 2 / 25 * s ^ 2 := by nlinarith only [sq_nonneg (z - 1 / 5 * s)]
  have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 10 * n by positivity)
  nlinarith only [h4, h5, hz, hw]

/-- **The sum over the subsets of `S`.** -/
theorem sum_sq_bound_le {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) {z ρ : ℝ} (hz : (n : ℝ) * z ^ 2 ≤ 1 / 100)
    (hρ : (2 : ℝ) ^ S.card * ρ ^ 2 ≤ 1) {f : Finset (Fin n) → ℝ} (hf0 : ∀ B, 0 ≤ f B)
    (hf : ∀ B ⊆ S, f B ≤ (z + 1 / 5 * Real.sqrt ((B.card : ℝ) / n)) ^ B.card + ρ) :
    ∑ B ∈ S.powerset, f B ^ 2 ≤ 6 := by
  have hs : S.card ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
  have h1 : ∀ B ∈ S.powerset, f B ^ 2 ≤ 2 * ((B.card : ℝ) / (10 * n)) ^ B.card + 2 * ρ ^ 2 := by
    intro B hB
    have k1 := pow_le_pow_left₀ (hf0 B) (hf B (mem_powerset.1 hB)) 2
    have k2 := add_sq_le_two ((z + 1 / 5 * Real.sqrt ((B.card : ℝ) / n)) ^ B.card) ρ
    have k3 := sq_bound_le (w := B.card) hn hz
    exact k1.trans (k2.trans (add_le_add (mul_le_mul_of_nonneg_left k3 (by norm_num)) le_rfl))
  have h2 : ∑ B ∈ S.powerset, ((B.card : ℝ) / (10 * n)) ^ B.card ≤ 2 := by
    refine (sum_powerset_card S fun m : ℕ => ((m : ℝ) / (10 * n)) ^ m).trans_le ?_
    exact (sum_le_sum fun m _ => choose_mul_pow_le hn hs m).trans (sum_geometric_two_le _)
  have h3 : ∑ B ∈ S.powerset, (2 * ((B.card : ℝ) / (10 * n)) ^ B.card + 2 * ρ ^ 2) =
      2 * ∑ B ∈ S.powerset, ((B.card : ℝ) / (10 * n)) ^ B.card + (2 : ℝ) ^ S.card * (2 * ρ ^ 2) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine (sum_le_sum h1).trans ?_
  rw [h3]
  linarith only [h2, hρ]

/-! ## The theorem -/

theorem two_pow_eq_exp (m : ℕ) : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

/-- **The scalar recursion.** `z₀` depends on `q` and `r`; `η` also on `η₀`. -/
theorem exists_scalar_bound {q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 2 / ((q : ℝ) ^ 2 + 1) < r) (hr1 : r < 1) :
    ∃ z₀ : ℝ, 0 < z₀ ∧ ∀ η₀ : ℝ, 0 < η₀ → ∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C ∧
      ∀ (n : ℕ) (c : ℕ → Finset (Fin n) → ℝ), 2 ≤ n → Even n → (∀ T B, 0 ≤ c T B) → CompRecursion q n c →
        (∀ T B, (B.card : ℝ) ≤ η₀ * n → c T B ≤ z₀ ^ B.card) →
        ∀ (T : ℕ) (S : Finset (Fin n)), (n : ℝ) * r ^ (2 * T) ≤ 1 → (S.card : ℝ) ≤ η * n →
          ∑ B ∈ S.powerset, c T B ^ 2 ≤ C := by
  have hu0 := rateU_pos q
  have hu1 := rateU_le hq
  have hur : rateU q < r := hr
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = min r (7 / 10) - rateU q := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    exact sub_pos.2 (lt_min hur (by linarith only [hu1]))
  have hgr : rateU q + g ≤ r := by
    have := min_le_left r (7 / 10)
    linarith only [this, hg]
  have hg1 : rateU q + g ≤ 7 / 10 := by
    have := min_le_right r (7 / 10)
    linarith only [this, hg]
  have hg2 : g ≤ 7 / 10 := by linarith only [hg1, hu0]
  refine ⟨g / 8, by positivity, fun η₀ hη₀ => ?_⟩
  have hb0 : 0 < (g * rateU q ^ 2 / 10) ^ 2 := by positivity
  have hb1 : (g * rateU q ^ 2 / 10) ^ 2 ≤ 1 / 2 := by
    have m1 : rateU q ^ 2 ≤ 1 := by nlinarith only [hu0, hu1]
    have m2 : g * rateU q ^ 2 ≤ 1 * 1 := mul_le_mul (by linarith only [hg2]) m1 (sq_nonneg _) zero_le_one
    have m3 : (g * rateU q ^ 2 / 10) ^ 2 ≤ (1 / 10) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [m2]) 2
    exact m3.trans (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min η₀ ((g * rateU q ^ 2 / 10) ^ 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min hη₀ hb0
  have hη1 : η ≤ η₀ := by
    rw [hη]
    exact min_le_left _ _
  have hη2 : η ≤ (g * rateU q ^ 2 / 10) ^ 2 := by
    rw [hη]
    exact min_le_right _ _
  refine ⟨η, 6, hη0, hη2.trans hb1, by norm_num, ?_⟩
  intro n c h2 hn hc0 hrec hstart T S hT hS
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.exp (-(η * n / 2 * Real.log 2)) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact (Real.exp_pos _).le
  have hρ1 : ∀ w : ℕ, η * n / 2 < w → (g / 8) ^ w ≤ ρ := by
    intro w hw
    have m1 : (g / 8) ^ w ≤ (1 / 2 : ℝ) ^ w := pow_le_pow_left₀ (by positivity) (by linarith only [hg2]) w
    have m2 : (1 / 2 : ℝ) ^ w = Real.exp (-(w * Real.log 2)) := by
      rw [one_div, inv_pow, two_pow_eq_exp, Real.exp_neg]
    rw [m2] at m1
    refine m1.trans ?_
    rw [hρ]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right hw.le hl.le
  have hρ2 : (2 : ℝ) ^ S.card * ρ ^ 2 ≤ 1 := by
    rw [two_pow_eq_exp, sq, hρ, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    have m1 := mul_le_mul_of_nonneg_right hS hl.le
    linarith only [m1]
  have hmain := scalar_induct hq hn h2 hrec hg0 hg1 hgr hr1 hη2 (by positivity) le_rfl hρ0 hρ1 fun T B hB =>
    hstart T B (hB.trans (mul_le_mul_of_nonneg_right hη1 hn0.le))
  refine sum_sq_bound_le hn1 S (z := g / 8 * r ^ T) (ρ := ρ) ?_ hρ2 (hc0 T) fun B hB => ?_
  · have e : (n : ℝ) * (g / 8 * r ^ T) ^ 2 = (g / 8) ^ 2 * ((n : ℝ) * r ^ (2 * T)) := by
      rw [mul_comm 2 T, pow_mul]
      ring
    rw [e]
    have m1 : (g / 8) ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hg2]) 2
    refine (mul_le_of_le_one_right (sq_nonneg _) hT).trans (m1.trans (by norm_num))
  · have m1 : (B.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hB
    exact hmain T B (m1.trans hS)

end StrongKDesign.MatchWeak

end
