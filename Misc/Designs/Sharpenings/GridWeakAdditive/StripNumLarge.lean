import Misc.Designs.Sharpenings.GridWeakAdditive.StripNumbers

/-!
# Numbers for one period on the strip: local dimension at least three

`c = Q/(Q² + 1)` is the hopping weight and `u = 2/(Q² + 1)` the rate, for a real number `Q ≥ 3`. The proofs use
`v = 1/(Q² + 1)`, so that `u = 2 v`, `c² = v (1 - v)` and `c Q = 1 - v`.

* `seq_bounds_large`: the weights after at least one block are close to their limits `1/Q` and `1/Q²`.
* `site_diff_large`: the difference of the total and the empty weight of a gate of the first layer falls by `u²` per
  block, with the constant `8/5`.
* `twin_diff_large`: the same for a gate in both columns, with the constant `3/5`.
* **`numbers_large`**: all inequalities, with `d = 3/5`, `w = 12/5`, `g = 3/5`.
-/

noncomputable section

namespace StrongDesign.GridAdditive.Strip

variable {Q : ℝ}

/-! ## The parameters -/

/-- The relations between `Q`, the hopping weight `c` and `v = 1/(Q² + 1)`. -/
private structure Par (Q c v : ℝ) : Prop where
  Q0 : 0 < Q
  c0 : 0 < c
  c1 : c ≤ 3 / 10
  v0 : 0 < v
  v1 : v ≤ 1 / 10
  cc : c ^ 2 = v * (1 - v)
  cQ : c * Q = 1 - v
  QQ : Q ^ 2 * v = 1 - v

private theorem par (hQ : 3 ≤ Q) {c : ℝ} (hc : c = Q / (Q ^ 2 + 1)) : Par Q c (1 / (Q ^ 2 + 1)) := by
  have h0 : 0 < Q := by linarith only [hQ]
  have h1 : 0 < Q ^ 2 + 1 := by positivity
  subst hc
  refine ⟨h0, by positivity, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ h1]
    nlinarith only [hQ]
  · rw [div_le_iff₀ h1]
    nlinarith only [hQ]
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

section
variable {c v : ℝ}

private theorem Par.c2 (P : Par Q c v) : c ^ 2 ≤ v := by
  rw [P.cc]
  nlinarith only [P.v0]

private theorem Par.c2' (P : Par Q c v) : c ^ 2 ≤ 9 / 100 :=
  (pow_le_pow_left₀ P.c0.le P.c1 2).trans (by norm_num)

private theorem Par.c4 (P : Par Q c v) : c ^ 4 ≤ v ^ 2 := by
  have h := pow_le_pow_left₀ (sq_nonneg c) P.c2 2
  rwa [← pow_mul] at h

private theorem Par.c4' (P : Par Q c v) : c ^ 4 ≤ 81 / 10000 :=
  (pow_le_pow_left₀ P.c0.le P.c1 4).trans (by norm_num)

/-- `1/Q` in terms of `c`. -/
private theorem Par.inv (P : Par Q c v) : 1 / Q * (1 - v) = c := by
  have h := P.Q0.ne'
  rw [← P.cQ]
  field_simp

private theorem Par.inv_pos (P : Par Q c v) : 0 < 1 / Q := one_div_pos.2 P.Q0

private theorem Par.le_inv (P : Par Q c v) : c ≤ 1 / Q := by
  have h := mul_pos P.inv_pos P.v0
  linarith only [P.inv, h]

private theorem Par.inv_le (P : Par Q c v) : 1 / Q ≤ 10 / 9 * c := by
  have h := mul_le_mul_of_nonneg_left P.v1 P.inv_pos.le
  linarith only [P.inv, h]

private theorem Par.inv_sq (P : Par Q c v) : (1 / Q) ^ 2 * (1 - v) = v := by
  have h := P.Q0.ne'
  rw [← P.QQ]
  field_simp

private theorem Par.inv_sq_le (P : Par Q c v) : (1 / Q) ^ 2 ≤ 5 / 4 * c ^ 2 := by
  have h := pow_le_pow_left₀ P.inv_pos.le P.inv_le 2
  linarith only [h, sq_nonneg c]

/-! ## Bounds on the weights -/

private theorem one_mono {a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (h : a ≤ b) : oneStep c a ≤ oneStep c b := by
  unfold oneStep
  gcongr

private theorem two_mono {a b A B : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (hA : 0 ≤ A) (h' : A ≤ B) :
    twoStep c a A ≤ twoStep c b B := by
  unfold twoStep
  gcongr

/-- An upper bound for one layer. -/
private theorem one_le {a m : ℝ} (hc : 0 ≤ c) (h : a ^ 2 ≤ m) : oneStep c a ≤ (1 + m) * c := by
  unfold oneStep
  linarith only [mul_le_mul_of_nonneg_left h hc]

private theorem two_le {a A m n : ℝ} (h : a ^ 2 ≤ m) (h' : A ^ 2 ≤ n) : twoStep c a A ≤ (1 + 2 * m + n) * c ^ 2 := by
  unfold twoStep
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg c), mul_le_mul_of_nonneg_left h' (sq_nonneg c)]

/-- `1/Q` is a fixed point. -/
private theorem Par.one_fix (P : Par Q c v) : oneStep c (1 / Q) = 1 / Q := by
  have h0 : (1 - v) ≠ 0 := by
    have h := P.v1
    intro h'
    linarith only [h, h']
  refine mul_left_cancel₀ h0 ?_
  unfold oneStep
  linear_combination c * P.inv_sq - P.inv

private theorem Par.two_fix (P : Par Q c v) : twoStep c (1 / Q) ((1 / Q) ^ 2) = (1 / Q) ^ 2 := by
  have h : twoStep c (1 / Q) ((1 / Q) ^ 2) = oneStep c (1 / Q) ^ 2 := by
    unfold twoStep oneStep
    ring
  rw [h, P.one_fix]

/-- One block, total weight. -/
private theorem up_step (P : Par Q c v) {a A : ℝ} (h1 : 1 / Q ≤ a) (h2 : a ≤ 2 * c) (h3 : (1 / Q) ^ 2 ≤ A)
    (h4 : A ≤ 1) : 1 / Q ≤ oneStep c (oneStep c a) ∧ oneStep c (oneStep c a) ≤ 7 / 6 * c ∧
      (1 / Q) ^ 2 ≤ twoStep c (oneStep c a) (twoStep c a A) ∧
      twoStep c (oneStep c a) (twoStep c a A) ≤ 7 / 5 * c ^ 2 := by
  have q0 := P.inv_pos
  have a0 : 0 ≤ a := q0.le.trans h1
  have A0 : 0 ≤ A := (sq_nonneg _).trans h3
  have k1 : 1 / Q ≤ oneStep c a := P.one_fix.symm.le.trans (one_mono P.c0.le q0.le h1)
  have k3 : (1 / Q) ^ 2 ≤ twoStep c a A := P.two_fix.symm.le.trans (two_mono q0.le h1 (sq_nonneg _) h3)
  have a2 : a ^ 2 ≤ 9 / 25 := by
    have h := pow_le_pow_left₀ a0 h2 2
    linarith only [h, P.c2']
  have T1 : oneStep c a ≤ 408 / 1000 := (one_le P.c0.le a2).trans (by linarith only [P.c1])
  have E1 : twoStep c a A ≤ 2448 / 10000 :=
    (two_le a2 (pow_le_one₀ A0 h4)).trans (by linarith only [P.c2'])
  have T2 := pow_le_pow_left₀ (q0.le.trans k1) T1 2
  have E2 := pow_le_pow_left₀ ((sq_nonneg _).trans k3) E1 2
  refine ⟨P.one_fix.symm.le.trans (one_mono P.c0.le q0.le k1), (one_le P.c0.le T2).trans ?_,
    P.two_fix.symm.le.trans (two_mono q0.le k1 (sq_nonneg _) k3), (two_le T2 E2).trans ?_⟩
  · linarith only [P.c0]
  · linarith only [sq_nonneg c]

/-- One layer, empty weight. -/
private theorem low_half (P : Par Q c v) {z B : ℝ} (h1 : c ≤ z) (h2 : z ≤ 1 / Q) (h3 : 0 ≤ B) (h4 : B ≤ (1 / Q) ^ 2) :
    c ≤ oneStep c z ∧ oneStep c z ≤ 1 / Q ∧ 0 ≤ twoStep c z B ∧ twoStep c z B ≤ (1 / Q) ^ 2 := by
  have z0 : 0 ≤ z := P.c0.le.trans h1
  refine ⟨?_, (one_mono P.c0.le z0 h2).trans P.one_fix.le, by unfold twoStep; positivity,
    (two_mono z0 h2 h3 h4).trans P.two_fix.le⟩
  unfold oneStep
  linarith only [mul_nonneg P.c0.le (sq_nonneg z)]

/-- The weights after any number of blocks. -/
private theorem seq_bounds (P : Par Q c v) (j : ℕ) :
    (1 / Q ≤ siteSeq c (2 * c) j ∧ siteSeq c (2 * c) j ≤ 2 * c ∧ (1 / Q) ^ 2 ≤ twinSeq c (2 * c) 1 j ∧
      twinSeq c (2 * c) 1 j ≤ 1) ∧
    c ≤ siteSeq c c j ∧ siteSeq c c j ≤ 1 / Q ∧ 0 ≤ twinSeq c c 0 j ∧ twinSeq c c 0 j ≤ (1 / Q) ^ 2 := by
  induction j with
  | zero =>
    refine ⟨⟨?_, le_rfl, ?_, le_rfl⟩, le_rfl, P.le_inv, le_rfl, sq_nonneg _⟩
    · change 1 / Q ≤ 2 * c
      linarith only [P.inv_le, P.c0]
    · change (1 / Q) ^ 2 ≤ 1
      linarith only [P.inv_sq_le, P.c2']
  | succ j ih =>
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := ih
    obtain ⟨k1, k2, k3, k4⟩ := up_step P h1 h2 h3 h4
    obtain ⟨l1, l2, l3, l4⟩ := low_half P h5 h6 h7 h8
    exact ⟨⟨k1, k2.trans (by linarith only [P.c0]), k3, k4.trans (by linarith only [P.c2'])⟩, low_half P l1 l2 l3 l4⟩

/-- The total weights after at least one block. -/
private theorem seq_bounds' (P : Par Q c v) (k : ℕ) :
    siteSeq c (2 * c) (k + 1) ≤ 7 / 6 * c ∧ twinSeq c (2 * c) 1 (k + 1) ≤ 7 / 5 * c ^ 2 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := seq_bounds P k
  obtain ⟨-, k2, -, k4⟩ := up_step P h1 h2 h3 h4
  exact ⟨k2, k4⟩

end

/-- The weights after at least one block. -/
theorem seq_bounds_large (hQ : 3 ≤ Q) {c : ℝ} (hc : c = Q / (Q ^ 2 + 1)) {j : ℕ} (hj : 1 ≤ j) :
    1 / Q ≤ siteSeq c (2 * c) j ∧ siteSeq c (2 * c) j ≤ 7 / 6 * c ∧ c ≤ siteSeq c c j ∧ siteSeq c c j ≤ 1 / Q ∧
      1 / Q ^ 2 ≤ twinSeq c (2 * c) 1 j ∧ twinSeq c (2 * c) 1 j ≤ 7 / 5 * c ^ 2 ∧ 0 ≤ twinSeq c c 0 j ∧
        twinSeq c c 0 j ≤ 1 / Q ^ 2 := by
  have P := par hQ hc
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  obtain ⟨⟨h1, -, h3, -⟩, h5, h6, h7, h8⟩ := seq_bounds P (k + 1)
  obtain ⟨h2, h4⟩ := seq_bounds' P k
  rw [← one_div_pow]
  exact ⟨h1, h2, h5, h6, h3, h4, h7, h8⟩

section
variable {c v : ℝ}

/-! ## The difference for one site -/

/-- One layer in the variable `b = Q a`. -/
private theorem Par.norm (P : Par Q c v) (a : ℝ) : Q * oneStep c a = 1 - v + v * (Q * a) ^ 2 := by
  unfold oneStep
  linear_combination (1 + a ^ 2) * P.cQ - a ^ 2 * P.QQ

/-- The factor for one block with the change of the correction, in the variable `s = Q a - 1`. -/
private theorem factor_poly {v s : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1 / 10) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 6) :
    (1 + s + 1) * (2 - v + v * (1 + s) ^ 2) *
      (1 + 7 / 10 * (1 - v + v * (1 - v + v * (1 + s) ^ 2) ^ 2 - 1)) ≤ 4 * (1 + 7 / 10 * s) := by
  obtain ⟨e, he⟩ : ∃ e, e = v * (2 * s + s ^ 2) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; positivity
  have s2 : s ^ 2 ≤ 1 / 6 * s := by nlinarith only [s0, s1]
  have e1 : e ≤ 13 / 60 * s := by
    have h : v * (2 * s + s ^ 2) ≤ 1 / 10 * (13 / 6 * s) :=
      mul_le_mul v1 (by linarith only [s2]) (by positivity) (by norm_num)
    linarith only [he, h]
  have x1 : v * (2 * e + e ^ 2) ≤ 442 / 10000 * s := by
    have h2 : e ^ 2 ≤ 1 / 25 * e := by nlinarith only [e0, e1, s1]
    have h : v * (2 * e + e ^ 2) ≤ 1 / 10 * (51 / 25 * (13 / 60 * s)) :=
      mul_le_mul v1 (by linarith only [h2, e1]) (by positivity) (by norm_num)
    linarith only [h, s0]
  have r : (1 + s + 1) * (2 - v + v * (1 + s) ^ 2) *
      (1 + 7 / 10 * (1 - v + v * (1 - v + v * (1 + s) ^ 2) ^ 2 - 1)) =
      (2 + s) * (2 + e) * (1 + 7 / 10 * (v * (2 * e + e ^ 2))) := by
    rw [he]
    ring
  rw [r]
  have h : (2 + s) * (2 + e) * (1 + 7 / 10 * (v * (2 * e + e ^ 2))) ≤
      (2 + s) * (2 + 13 / 60 * s) * (1 + 31 / 1000 * s) := by
    have y0 : 0 ≤ v * (2 * e + e ^ 2) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [e1]) (by linarith only [s0]))
      (by linarith only [x1, s0]) (by linarith only [y0]) (by positivity)
  refine h.trans ?_
  have s3 : s ^ 3 ≤ 1 / 36 * s := by nlinarith only [s0, s1, s2]
  nlinarith only [s0, s2, s3]

/-- The factor for one block, with the change of the correction. -/
private theorem site_factor (P : Par Q c v) {a z : ℝ} (h1 : 1 / Q ≤ a) (h2 : a ≤ 7 / 6 * c) (h3 : 0 ≤ z)
    (h4 : z ≤ 1 / Q) :
    c ^ 3 * ((a + z) * (2 + a ^ 2 + z ^ 2)) * (1 + 7 / 10 * (Q * oneStep c (oneStep c a) - 1)) ≤
      4 * v ^ 2 * (1 + 7 / 10 * (Q * a - 1)) := by
  have q0 := P.inv_pos
  have hQ := P.Q0
  have a0 : 0 ≤ a := q0.le.trans h1
  obtain ⟨s, hs⟩ : ∃ s, Q * a = 1 + s := ⟨Q * a - 1, by ring⟩
  have s0 : 0 ≤ s := by
    have h := mul_le_mul_of_nonneg_left h1 hQ.le
    rw [mul_one_div_cancel hQ.ne'] at h
    linarith only [h, hs]
  have s1 : s ≤ 1 / 6 := by
    have h := mul_le_mul_of_nonneg_left h2 hQ.le
    linarith only [h, hs, P.cQ, P.v0]
  have ea : a = (1 + s) * (1 / Q) := by
    rw [← hs]
    field_simp
  have e1 : c * (1 / Q) = v := by linear_combination P.inv_sq - (1 / Q) * P.inv
  have e2 : c ^ 3 * ((a + 1 / Q) * (2 + a ^ 2 + (1 / Q) ^ 2)) =
      v ^ 2 * ((1 + s + 1) * (2 - v + v * (1 + s) ^ 2)) := by
    have h : c ^ 3 * ((a + 1 / Q) * (2 + a ^ 2 + (1 / Q) ^ 2)) =
        c ^ 2 * (c * (1 / Q)) * ((1 + s + 1) * (2 + ((1 + s) ^ 2 + 1) * (1 / Q) ^ 2)) := by
      rw [ea]
      ring
    rw [h, e1, P.cc]
    linear_combination v ^ 2 * (1 + s + 1) * ((1 + s) ^ 2 + 1) * P.inv_sq
  have e3 : Q * oneStep c (oneStep c a) = 1 - v + v * (1 - v + v * (1 + s) ^ 2) ^ 2 := by
    rw [P.norm, P.norm, hs]
  have e4 : 0 ≤ 1 + 7 / 10 * (Q * oneStep c (oneStep c a) - 1) := by
    have h : 0 ≤ v * (1 - v + v * (1 + s) ^ 2) ^ 2 := mul_nonneg P.v0.le (sq_nonneg _)
    linarith only [e3, h, P.v1]
  have e5 : c ^ 3 * ((a + z) * (2 + a ^ 2 + z ^ 2)) ≤ c ^ 3 * ((a + 1 / Q) * (2 + a ^ 2 + (1 / Q) ^ 2)) := by
    have hc := P.c0
    gcongr
  refine (mul_le_mul_of_nonneg_right e5 e4).trans ?_
  rw [e2, e3, hs]
  have h := mul_le_mul_of_nonneg_left (factor_poly P.v0.le P.v1 s0 s1) (sq_nonneg v)
  linarith only [h]

/-- The difference after one more block. -/
private theorem site_diff_succ (c a z : ℝ) : oneStep c (oneStep c (oneStep c a)) ^ 2 -
    oneStep c (oneStep c (oneStep c z)) ^ 2 = (oneStep c a ^ 2 - oneStep c z ^ 2) *
      (c ^ 3 * ((oneStep c (oneStep c a) + oneStep c (oneStep c z)) *
        (2 + oneStep c (oneStep c a) ^ 2 + oneStep c (oneStep c z) ^ 2))) := by
  unfold oneStep
  ring

private theorem site_diff_nonneg {a z : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ z) (h : z ≤ a) :
    0 ≤ oneStep c a ^ 2 - oneStep c z ^ 2 := by
  have h1 := one_mono hc h0 h
  have h2 : 0 ≤ oneStep c z := by unfold oneStep; positivity
  exact sub_nonneg.2 (pow_le_pow_left₀ h2 h1 2)

/-- The first block, in the variable `v`. -/
private theorem start_poly {v : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1 / 10) : 3 * (1 - v) ^ 2 * (2 + 5 * (v * (1 - v))) *
    (1 + 7 / 10 * (1 - v + v * (1 - v + v * (2 * (1 - v)) ^ 2) ^ 2 - 1)) ≤ 32 / 5 := by
  have v2 : v ^ 2 ≤ 1 / 10 * v := by nlinarith only [v0, v1]
  obtain ⟨e, he⟩ : ∃ e, e = v * ((2 * (1 - v)) ^ 2 - 1) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by
    rw [he]
    exact mul_nonneg v0 (by nlinarith only [v0, v1])
  have e1 : e ≤ 3 / 10 := by
    have h : v * ((2 * (1 - v)) ^ 2 - 1) ≤ v * 3 := mul_le_mul_of_nonneg_left (by nlinarith only [v0, v1]) v0
    linarith only [he, h, v1]
  have x0 : 0 ≤ v * (2 * e + e ^ 2) := by positivity
  have x1 : v * (2 * e + e ^ 2) ≤ 1 / 10 * (69 / 100) :=
    mul_le_mul v1 (by nlinarith only [e0, e1]) (by positivity) (by norm_num)
  have m : (1 - v) ^ 2 * (2 + 5 * (v * (1 - v))) ≤ 2 + 1 / 40 := by
    have v3 : v ^ 3 ≤ 1 / 10 * v ^ 2 := by nlinarith only [v2, v0, v1, sq_nonneg v]
    have v4 : 0 ≤ v ^ 4 := by positivity
    nlinarith only [v3, v4, sq_nonneg (v - 1 / 23)]
  have r : 3 * (1 - v) ^ 2 * (2 + 5 * (v * (1 - v))) *
      (1 + 7 / 10 * (1 - v + v * (1 - v + v * (2 * (1 - v)) ^ 2) ^ 2 - 1)) =
      3 * ((1 - v) ^ 2 * (2 + 5 * (v * (1 - v))) * (1 + 7 / 10 * (v * (2 * e + e ^ 2)))) := by
    rw [he]
    ring
  rw [r]
  have h : (1 - v) ^ 2 * (2 + 5 * (v * (1 - v))) * (1 + 7 / 10 * (v * (2 * e + e ^ 2))) ≤
      (2 + 1 / 40) * (1 + 7 / 10 * (1 / 10 * (69 / 100))) :=
    mul_le_mul m (by linarith only [x1]) (by linarith only [x0]) (by norm_num)
  linarith only [h]

/-- The bound with the correction `1 + 7/10 (Q a - 1)`, where `a` is the total weight after the next block. -/
private theorem site_diff_aux (P : Par Q c v) (k : ℕ) :
    (oneStep c (siteSeq c (2 * c) k) ^ 2 - oneStep c (siteSeq c c k) ^ 2) *
      (1 + 7 / 10 * (Q * siteSeq c (2 * c) (k + 1) - 1)) ≤ 8 / 5 * (2 * v) ^ (2 * (k + 1)) := by
  induction k with
  | zero =>
    change (oneStep c (2 * c) ^ 2 - oneStep c c ^ 2) * (1 + 7 / 10 * (Q * oneStep c (oneStep c (2 * c)) - 1)) ≤ _
    have e1 : oneStep c (2 * c) ^ 2 - oneStep c c ^ 2 = v ^ 2 * (3 * (1 - v) ^ 2 * (2 + 5 * (v * (1 - v)))) := by
      have h : oneStep c (2 * c) ^ 2 - oneStep c c ^ 2 = 3 * (c ^ 2) ^ 2 * (2 + 5 * c ^ 2) := by
        unfold oneStep
        ring
      rw [h, P.cc]
      ring
    have e2 : Q * (2 * c) = 2 * (1 - v) := by linear_combination 2 * P.cQ
    rw [P.norm, P.norm, e2, e1]
    have h := mul_le_mul_of_nonneg_left (start_poly P.v0.le P.v1) (sq_nonneg v)
    have e3 : (2 * v) ^ (2 * (0 + 1)) = 4 * v ^ 2 := by ring
    rw [e3]
    linarith only [h]
  | succ k ih =>
    obtain ⟨⟨h1, -, -⟩, h3, h4, -⟩ := seq_bounds P k
    obtain ⟨⟨k1, -, -⟩, k3, k4, -⟩ := seq_bounds P (k + 1)
    have hD := site_diff_nonneg P.c0.le (P.c0.le.trans h3) (h4.trans h1)
    have hf := site_factor P k1 (seq_bounds' P k).1 (P.c0.le.trans k3) k4
    have e := site_diff_succ c (siteSeq c (2 * c) k) (siteSeq c c k)
    change (oneStep c (oneStep c (oneStep c (siteSeq c (2 * c) k))) ^ 2 -
      oneStep c (oneStep c (oneStep c (siteSeq c c k))) ^ 2) *
      (1 + 7 / 10 * (Q * oneStep c (oneStep c (siteSeq c (2 * c) (k + 1))) - 1)) ≤ _
    rw [e]
    change _ * (c ^ 3 * ((siteSeq c (2 * c) (k + 1) + siteSeq c c (k + 1)) *
      (2 + siteSeq c (2 * c) (k + 1) ^ 2 + siteSeq c c (k + 1) ^ 2))) * _ ≤ _
    have e2 : (2 * v) ^ (2 * (k + 1 + 1)) = 4 * v ^ 2 * (2 * v) ^ (2 * (k + 1)) := by ring
    rw [e2]
    have h5 := mul_le_mul_of_nonneg_left hf hD
    have h6 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 4 * v ^ 2)
    linarith only [h5, h6]

private theorem site_diff (P : Par Q c v) (j : ℕ) :
    oneStep c (siteSeq c (2 * c) j) ^ 2 - oneStep c (siteSeq c c j) ^ 2 ≤ 8 / 5 * (2 * v) ^ (2 * (j + 1)) := by
  obtain ⟨⟨h1, -, -⟩, h3, h4, -⟩ := seq_bounds P j
  obtain ⟨⟨k1, -, -⟩, -⟩ := seq_bounds P (j + 1)
  have hD := site_diff_nonneg P.c0.le (P.c0.le.trans h3) (h4.trans h1)
  have h : 1 ≤ Q * siteSeq c (2 * c) (j + 1) := by
    have h' := mul_le_mul_of_nonneg_left k1 P.Q0.le
    rwa [mul_one_div_cancel P.Q0.ne'] at h'
  have h5 := mul_nonneg hD (sub_nonneg.2 h)
  linarith only [h5, site_diff_aux P j]

/-- The difference of the weights of a site after a block. -/
private theorem site_sub (c : ℝ) (k : ℕ) : siteSeq c (2 * c) (k + 1) - siteSeq c c (k + 1) =
    c * (oneStep c (siteSeq c (2 * c) k) ^ 2 - oneStep c (siteSeq c c k) ^ 2) := by
  simp only [siteSeq]
  unfold oneStep
  ring

/-! ## The difference for a gate in both columns -/

/-- `a`, `z`, `A`, `B` are the weights before the last block, and `D`, `F` the two differences one block earlier. -/
private theorem twin_step (P : Par Q c v) {a z A B D F U : ℝ} (hU : 0 ≤ U) (h1 : 0 ≤ a) (h2 : a ≤ 7 / 6 * c)
    (h3 : 0 ≤ z) (h4 : z ≤ 10 / 9 * c) (h5 : 0 ≤ A) (h6 : A ≤ 7 / 5 * c ^ 2) (h7 : 0 ≤ B) (h8 : B ≤ 5 / 4 * c ^ 2)
    (ha : a - z = c * D) (hA : A - B = c ^ 2 * (2 * D + F)) (hD : D ≤ 8 / 5 * U) (hF : F ≤ 2 * U) :
    twoStep c a A ^ 2 - twoStep c z B ^ 2 ≤ 3 / 5 * (4 * v ^ 2 * U) := by
  have c0 := P.c0
  have c2 := P.c2'
  have e1 : (a - z) * (a + z) ≤ c * (8 / 5 * U) * (41 / 18 * c) :=
    mul_le_mul (by rw [ha]; exact mul_le_mul_of_nonneg_left hD c0.le) (by linarith only [h2, h4])
      (by linarith only [h1, h3]) (by positivity)
  have e1' : c * (8 / 5 * U) * (41 / 18 * c) ≤ 33 / 100 * U := by
    linarith only [mul_le_mul_of_nonneg_right c2 hU, hU]
  have e2 : (A - B) * (A + B) ≤ c ^ 2 * (26 / 5 * U) * (53 / 20 * c ^ 2) :=
    mul_le_mul (by rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith only [hD, hF]) (sq_nonneg c))
      (by linarith only [h6, h8]) (by linarith only [h5, h7]) (by positivity)
  have e2' : c ^ 2 * (26 / 5 * U) * (53 / 20 * c ^ 2) ≤ 12 / 100 * U := by
    linarith only [mul_le_mul_of_nonneg_right P.c4' hU, hU]
  have a2 : a ^ 2 ≤ (7 / 20) ^ 2 := pow_le_pow_left₀ h1 (by linarith only [h2, P.c1]) 2
  have z2 : z ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ h3 (by linarith only [h4, P.c1]) 2
  have A2 : A ^ 2 ≤ (126 / 1000) ^ 2 := pow_le_pow_left₀ h5 (by linarith only [h6, c2]) 2
  have B2 : B ^ 2 ≤ (9 / 80) ^ 2 := pow_le_pow_left₀ h7 (by linarith only [h8, c2]) 2
  have e3 : twoStep c a A + twoStep c z B ≤ 253 / 100 * c ^ 2 := by
    linarith only [two_le (c := c) a2 A2, two_le (c := c) z2 B2, sq_nonneg c]
  have e5 : 0 ≤ twoStep c a A + twoStep c z B := by unfold twoStep; positivity
  have e6 : twoStep c a A - twoStep c z B = c ^ 2 * (2 * ((a - z) * (a + z)) + (A - B) * (A + B)) := by
    unfold twoStep
    ring
  have e7 : (twoStep c a A - twoStep c z B) * (twoStep c a A + twoStep c z B) ≤
      c ^ 2 * (78 / 100 * U) * (253 / 100 * c ^ 2) :=
    mul_le_mul (by rw [e6]; exact mul_le_mul_of_nonneg_left (by linarith only [e1, e1', e2, e2']) (sq_nonneg c)) e3 e5
      (by positivity)
  linarith only [e7, mul_le_mul_of_nonneg_right P.c4 hU, mul_nonneg (sq_nonneg v) hU]

/-- The difference of the weights of a gate across the strip after a block. -/
private theorem twin_sub (c : ℝ) (k : ℕ) : twinSeq c (2 * c) 1 (k + 1) - twinSeq c c 0 (k + 1) =
    c ^ 2 * (2 * (oneStep c (siteSeq c (2 * c) k) ^ 2 - oneStep c (siteSeq c c k) ^ 2) +
      (twoStep c (siteSeq c (2 * c) k) (twinSeq c (2 * c) 1 k) ^ 2 -
        twoStep c (siteSeq c c k) (twinSeq c c 0 k) ^ 2)) := by
  simp only [twinSeq]
  unfold twoStep
  ring

/-- If the bound holds with the constant `2`, it holds with `3/5` after one more block. -/
private theorem twin_diff_succ (P : Par Q c v) (k : ℕ)
    (h : twoStep c (siteSeq c (2 * c) k) (twinSeq c (2 * c) 1 k) ^ 2 -
      twoStep c (siteSeq c c k) (twinSeq c c 0 k) ^ 2 ≤ 2 * (2 * v) ^ (2 * (k + 1))) :
    twoStep c (siteSeq c (2 * c) (k + 1)) (twinSeq c (2 * c) 1 (k + 1)) ^ 2 -
      twoStep c (siteSeq c c (k + 1)) (twinSeq c c 0 (k + 1)) ^ 2 ≤ 3 / 5 * (2 * v) ^ (2 * (k + 1 + 1)) := by
  obtain ⟨⟨h1, -, h5, -⟩, h3, h4, h7, h8⟩ := seq_bounds P (k + 1)
  obtain ⟨h2, h6⟩ := seq_bounds' P k
  have e2 : (2 * v) ^ (2 * (k + 1 + 1)) = 4 * v ^ 2 * (2 * v) ^ (2 * (k + 1)) := by ring
  have hU : 0 ≤ (2 * v) ^ (2 * (k + 1)) := pow_nonneg (by linarith only [P.v0]) _
  rw [e2]
  exact twin_step P hU (P.inv_pos.le.trans h1) h2 (P.c0.le.trans h3) (h4.trans P.inv_le) ((sq_nonneg _).trans h5) h6 h7
    (h8.trans P.inv_sq_le) (site_sub c k) (twin_sub c k) (site_diff P k) h

private theorem twin_diff_start (P : Par Q c v) :
    twoStep c (2 * c) 1 ^ 2 - twoStep c c 0 ^ 2 ≤ 2 * (2 * v) ^ (2 * (0 + 1)) := by
  have h : twoStep c (2 * c) 1 ^ 2 - twoStep c c 0 ^ 2 = c ^ 4 * (3 + 28 * c ^ 2 + 60 * c ^ 4) := by
    unfold twoStep
    ring
  have h1 : c ^ 4 * (3 + 28 * c ^ 2 + 60 * c ^ 4) ≤ v ^ 2 * 8 :=
    mul_le_mul P.c4 (by linarith only [P.c2', P.c4']) (by positivity) (sq_nonneg v)
  have e : (2 * v) ^ (2 * (0 + 1)) = 4 * v ^ 2 := by ring
  rw [h, e]
  linarith only [h1]

private theorem twin_diff (P : Par Q c v) (k : ℕ) :
    twoStep c (siteSeq c (2 * c) (k + 1)) (twinSeq c (2 * c) 1 (k + 1)) ^ 2 -
      twoStep c (siteSeq c c (k + 1)) (twinSeq c c 0 (k + 1)) ^ 2 ≤ 3 / 5 * (2 * v) ^ (2 * (k + 1 + 1)) := by
  induction k with
  | zero => exact twin_diff_succ P 0 (twin_diff_start P)
  | succ k ih =>
    have hU : 0 ≤ (2 * v) ^ (2 * (k + 1 + 1)) := pow_nonneg (by linarith only [P.v0]) _
    exact twin_diff_succ P (k + 1) (ih.trans (by linarith only [hU]))

/-! ## All inequalities -/

private theorem base_large (P : Par Q c v) : BaseNum c (3 / 5 * (2 * v) ^ 2) := by
  have c0 := P.c0
  have c2 := P.c2'
  have c4 := P.c4
  have V0 := sq_nonneg v
  have hD := site_diff P 0
  have e : (2 * v) ^ (2 * (0 + 1)) = 4 * v ^ 2 := by ring
  rw [e] at hD
  change oneStep c (2 * c) ^ 2 - oneStep c c ^ 2 ≤ _ at hD
  have t0 : 0 ≤ oneStep c (2 * c) := by unfold oneStep; positivity
  have z0 : 0 ≤ oneStep c c := by unfold oneStep; positivity
  have t1 : oneStep c (2 * c) ≤ 34 / 25 * c :=
    (one_le (m := 9 / 25) c0.le (by linarith only [c2])).trans (by linarith only [c0])
  have z1 : oneStep c c ≤ 109 / 100 * c := (one_le c0.le c2).trans (by linarith only [c0])
  have t2 := pow_le_pow_left₀ t0 t1 2
  have z2 := pow_le_pow_left₀ z0 z1 2
  have t4 := pow_le_pow_left₀ t0 t1 4
  have t6 := pow_le_pow_left₀ t0 t1 6
  have c6 : c ^ 2 * c ^ 4 ≤ 9 / 100 * v ^ 2 := mul_le_mul c2 c4 (by positivity) (by norm_num)
  have c8 : c ^ 4 * c ^ 4 ≤ 81 / 10000 * v ^ 2 := mul_le_mul P.c4' c4 (by positivity) (by norm_num)
  refine ⟨c0, P.c1.trans (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (oneStep c (2 * c) ^ 2 - oneStep c c ^ 2) * (oneStep c (2 * c) ^ 2 + oneStep c c ^ 2) ≤
        8 / 5 * (4 * v ^ 2) * (28 / 100) :=
      mul_le_mul hD (by linarith only [t2, z2, c2]) (by positivity) (by positivity)
    linarith only [h, V0]
  · obtain ⟨⟨h1, -, -⟩, h3, h4, -⟩ := seq_bounds P 1
    have h : (siteSeq c (2 * c) 1 - siteSeq c c 1) * (siteSeq c (2 * c) 1 + siteSeq c c 1) ≤
        c * (8 / 5 * (4 * v ^ 2)) * (41 / 18 * c) :=
      mul_le_mul (by rw [site_sub c 0]; exact mul_le_mul_of_nonneg_left hD c0.le)
        (by linarith only [(seq_bounds' P 0).1, h4, P.inv_le])
        (by linarith only [h1, h3, P.inv_pos, c0]) (by positivity)
    linarith only [h, mul_le_mul_of_nonneg_right c2 V0, V0]
  · linarith only [t6, c6, V0]
  · have h : ((1 + (2 * c) ^ 2) / 2) ^ 2 ≤ (68 / 100) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [c2]) 2
    have h' := mul_le_mul c8 h (by positivity) (by positivity)
    linarith only [h', V0]
  · have h := mul_le_mul_of_nonneg_left t4 (sq_nonneg c)
    linarith only [h, c6, V0]
  · have h : (1 + 3 * oneStep c (2 * c) ^ 2) ^ 2 ≤ (3 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [t2, c2]) 2
    have h' := mul_le_mul c4 h (by positivity) V0
    linarith only [h', V0]

/-- The inequalities for a further block, in real variables. -/
private theorem step_large (P : Par Q c v) {a z U : ℝ} (hU : 0 ≤ U) (h1 : 0 ≤ z) (h2 : z ≤ a) (h3 : a ≤ 7 / 6 * c)
    (h4 : z ≤ 10 / 9 * c) (hd : a - z ≤ c * (8 / 5 * U))
    (hD : oneStep c a ^ 2 - oneStep c z ^ 2 ≤ 8 / 5 * (4 * v ^ 2 * U)) :
    StepNum c a z (3 / 5 * U) (3 / 5 * (4 * v ^ 2 * U)) (12 / 5 * (4 * v ^ 2 * U)) := by
  have c0 := P.c0
  have c1 := P.c1
  have c2 := P.c2'
  have c4 := P.c4'
  have a0 : 0 ≤ a := h1.trans h2
  have t0 : 0 ≤ oneStep c a := by unfold oneStep; positivity
  have z0 : 0 ≤ oneStep c z := by unfold oneStep; positivity
  have a2 : a ^ 2 ≤ 49 / 400 := (pow_le_pow_left₀ a0 (by linarith only [h3, c1]) 2).trans
    (by norm_num : (7 / 20 : ℝ) ^ 2 ≤ 49 / 400)
  have z2 : z ^ 2 ≤ 1 / 9 := (pow_le_pow_left₀ h1 (by linarith only [h4, c1]) 2).trans
    (by norm_num : (1 / 3 : ℝ) ^ 2 ≤ 1 / 9)
  have t1 : oneStep c a ≤ 9 / 8 * c := (one_le c0.le a2).trans (by linarith only [c0])
  have z1 : oneStep c z ≤ 10 / 9 * c := (one_le c0.le z2).trans (by linarith only [c0])
  have T2 := pow_le_pow_left₀ t0 t1 2
  have Z2 := pow_le_pow_left₀ z0 z1 2
  have T2' : oneStep c a ^ 2 ≤ 114 / 1000 := by linarith only [T2, c2]
  have T3 : oneStep c a ^ 3 ≤ (27 / 80) ^ 3 := pow_le_pow_left₀ t0 (by linarith only [t1, c1]) 3
  have hD0 := site_diff_nonneg c0.le h1 h2
  have hW : 0 ≤ 4 * v ^ 2 * U := by positivity
  have c4U := mul_le_mul_of_nonneg_right P.c4 hU
  have k : c ^ 4 * (4 * v ^ 2 * U) ≤ 81 / 10000 * (4 * v ^ 2 * U) := mul_le_mul_of_nonneg_right c4 hW
  refine ⟨c0, c1.trans (by norm_num), h1, h2, by linarith only [a2], ?_, by nlinarith only [T2, c0, c1, c2],
    by positivity, by linarith only [hD, hW], ?_, by linarith only [c4U], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : a ^ 2 ≤ c := by nlinarith only [a0, h3, c0, c1]
    unfold oneStep
    linarith only [h, mul_nonneg c0.le (sq_nonneg a)]
  · have e1 : (oneStep c a ^ 2 - oneStep c z ^ 2) * oneStep c a ≤ 8 / 5 * (4 * v ^ 2 * U) * (27 / 80) :=
      mul_le_mul hD (by linarith only [t1, c1]) t0 (by positivity)
    have e2 : (a - z) * (a + z) ≤ c * (8 / 5 * U) * (41 / 18 * c) :=
      mul_le_mul hd (by linarith only [h3, h4]) (by linarith only [a0, h1]) (by positivity)
    have e3 : oneStep c z ^ 2 * (a ^ 2 - z ^ 2) ≤ (10 / 9 * c) ^ 2 * (c * (8 / 5 * U) * (41 / 18 * c)) :=
      mul_le_mul Z2 (by linarith only [e2]) (sub_nonneg.2 (pow_le_pow_left₀ h1 h2 2)) (sq_nonneg _)
    linarith only [e1, e3, c4U, hW]
  · have s1 : oneStep c (oneStep c a) ≤ 9 / 8 * c :=
      (one_le c0.le (T2'.trans (by norm_num : (114 / 1000 : ℝ) ≤ 1 / 8))).trans (by linarith only [c0])
    have s2 : oneStep c (oneStep c z) ≤ 9 / 8 * c :=
      (one_le (m := 1 / 8) c0.le (by linarith only [Z2, c2])).trans (by linarith only [c0])
    have e0 : oneStep c (oneStep c a) - oneStep c (oneStep c z) = c * (oneStep c a ^ 2 - oneStep c z ^ 2) := by
      unfold oneStep
      ring
    have e1 : (oneStep c (oneStep c a) - oneStep c (oneStep c z)) *
        (oneStep c (oneStep c a) + oneStep c (oneStep c z)) ≤ c * (8 / 5 * (4 * v ^ 2 * U)) * (9 / 4 * c) :=
      mul_le_mul (by rw [e0]; exact mul_le_mul_of_nonneg_left hD c0.le) (by linarith only [s1, s2])
        (by unfold oneStep; positivity) (by positivity)
    linarith only [e1, mul_le_mul_of_nonneg_right c2 hW, hW]
  · have e1 : (oneStep c a ^ 2 - oneStep c z ^ 2) * (oneStep c a ^ 2 + oneStep c z ^ 2) ≤
        8 / 5 * (4 * v ^ 2 * U) * (1 / 4) :=
      mul_le_mul hD (by linarith only [T2, Z2, c2]) (by positivity) (by positivity)
    linarith only [e1, hW]
  · linarith only [mul_le_mul_of_nonneg_right T3 hW, hW]
  · have e : c ^ 4 * (1 + 15 * a ^ 2) ≤ 81 / 10000 * 3 :=
      mul_le_mul c4 (by linarith only [a2]) (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right e hW, hW]
  · have e : c ^ 2 * oneStep c a ^ 2 ≤ 9 / 100 * (114 / 1000) := mul_le_mul c2 T2' (sq_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right e hW, hW]
  · have e : c ^ 4 * (2 + 6 * oneStep c a ^ 2) ≤ 81 / 10000 * 3 :=
      mul_le_mul c4 (by linarith only [T2']) (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right e hW, hW]

/-- The inequalities for the last block, in real variables. -/
private theorem period_large (P : Par Q c v) {a z A B U : ℝ} (hU : 0 ≤ U) (h1 : 0 ≤ z) (h2 : z ≤ 10 / 9 * c)
    (h0 : 0 ≤ a) (h3 : a ≤ 7 / 6 * c) (h7 : 0 ≤ B) (h8 : B ≤ 5 / 4 * c ^ 2) (h9 : B ≤ A)
    (hD : oneStep c a ^ 2 - oneStep c z ^ 2 ≤ 8 / 5 * (4 * v ^ 2 * U))
    (hE : twoStep c a A ^ 2 - twoStep c z B ^ 2 ≤ 3 / 5 * (4 * v ^ 2 * U)) :
    PeriodNum c a z A B (3 / 5 * U) (12 / 5 * (4 * v ^ 2 * U)) (4 * v ^ 2 * U) (3 / 5 * (4 * v ^ 2 * U)) := by
  have c0 := P.c0
  have c1 := P.c1
  have c2 := P.c2'
  have c4 := P.c4'
  have V0 := sq_nonneg v
  have hW : 0 ≤ 4 * v ^ 2 * U := by positivity
  have c4U := mul_le_mul_of_nonneg_right P.c4 hU
  have k2 : c ^ 2 * (4 * v ^ 2 * U) ≤ 9 / 100 * (4 * v ^ 2 * U) := mul_le_mul_of_nonneg_right c2 hW
  have k4 : c ^ 4 * (4 * v ^ 2 * U) ≤ 81 / 10000 * (4 * v ^ 2 * U) := mul_le_mul_of_nonneg_right c4 hW
  have k6 : c ^ 2 * (c ^ 4 * U) ≤ 9 / 100 * (v ^ 2 * U) := mul_le_mul c2 c4U (by positivity) (by norm_num)
  have k8 : c ^ 4 * (c ^ 4 * U) ≤ 81 / 10000 * (v ^ 2 * U) := mul_le_mul c4 c4U (by positivity) (by norm_num)
  refine ⟨h7, h9, by linarith only [hW], hE, ?_, by linarith only [k8, hW], by linarith only [k4, hW], ?_,
    by linarith only [k2, k6, hW], by linarith only [k2, k8, hW]⟩
  · have a2 : a ^ 2 ≤ (7 / 20) ^ 2 := pow_le_pow_left₀ h0 (by linarith only [h3, c1]) 2
    have z2 : z ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ h1 (by linarith only [h2, c1]) 2
    have B2 : B ^ 2 ≤ (9 / 80) ^ 2 := pow_le_pow_left₀ h7 (by linarith only [h8, c2]) 2
    have g0 : 0 ≤ twoStep c z B := by unfold twoStep; positivity
    have g1 : twoStep c z B ≤ 5 / 4 * c ^ 2 := (two_le z2 B2).trans (by linarith only [sq_nonneg c])
    have G2 := pow_le_pow_left₀ g0 g1 2
    have e1 : max (a ^ 2) (c ^ 2 * (1 + 3 * a ^ 2)) ≤ 1 / 8 := by
      refine max_le (by linarith only [a2]) ?_
      have h : c ^ 2 * (1 + 3 * a ^ 2) ≤ 9 / 100 * (1 + 3 * (7 / 20) ^ 2) :=
        mul_le_mul c2 (by linarith only [a2]) (by positivity) (by norm_num)
      linarith only [h]
    have e2 : (twoStep c a A ^ 2 - twoStep c z B ^ 2) * max (a ^ 2) (c ^ 2 * (1 + 3 * a ^ 2)) ≤
        3 / 5 * (4 * v ^ 2 * U) * (1 / 8) :=
      mul_le_mul hE e1 (le_max_of_le_left (sq_nonneg a)) (by positivity)
    have e3 := mul_le_mul_of_nonneg_right G2 (by positivity : 0 ≤ 3 / 5 * U)
    linarith only [e2, e3, c4U, hW]
  · have h : c ^ 2 * (2 * (oneStep c a ^ 2 - oneStep c z ^ 2) + (twoStep c a A ^ 2 - twoStep c z B ^ 2)) ≤
        c ^ 2 * (19 / 5 * (4 * v ^ 2 * U)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hD, hE]) (sq_nonneg c)
    linarith only [h, k2, hW]

private theorem numbers_par (P : Par Q c v) : Numbers c (2 * v) (3 / 5) (12 / 5) (3 / 5) := by
  have e : ∀ j : ℕ, (2 * v) ^ (2 * (j + 1)) = 4 * v ^ 2 * (2 * v) ^ (2 * j) := fun j => by ring
  have hU : ∀ n : ℕ, 0 ≤ (2 * v) ^ n := pow_nonneg (by linarith only [P.v0])
  refine ⟨base_large P, fun j hj => ?_, fun j hj => ?_⟩ <;>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩ <;>
    obtain ⟨⟨h1, -, h5, -⟩, h3, h4, h7, h8⟩ := seq_bounds P (k + 1) <;>
    have hD := site_diff P (k + 1)
  · rw [e (k + 1)] at hD ⊢
    refine step_large P (hU _) (P.c0.le.trans h3) (h4.trans h1) (seq_bounds' P k).1 (h4.trans P.inv_le) ?_ hD
    rw [site_sub]
    exact mul_le_mul_of_nonneg_left (site_diff P k) P.c0.le
  · have hE := twin_diff P k
    rw [e (k + 1)] at hD hE ⊢
    exact period_large P (hU _) (P.c0.le.trans h3) (h4.trans P.inv_le) (P.inv_pos.le.trans h1) (seq_bounds' P k).1 h7
      (h8.trans P.inv_sq_le) (h8.trans h5) hD hE

end

/-! ## The statements in terms of `Q` -/

private theorem rate_eq (Q : ℝ) : 2 / (Q ^ 2 + 1) = 2 * (1 / (Q ^ 2 + 1)) := by ring

/-- **One gate of the first layer.** -/
theorem site_diff_large (hQ : 3 ≤ Q) {c u : ℝ} (hc : c = Q / (Q ^ 2 + 1)) (hu : u = 2 / (Q ^ 2 + 1)) (j : ℕ) :
    oneStep c (siteSeq c (2 * c) j) ^ 2 - oneStep c (siteSeq c c j) ^ 2 ≤ 8 / 5 * u ^ (2 * (j + 1)) := by
  rw [hu, rate_eq]
  exact site_diff (par hQ hc) j

/-- **One gate of the first layer in both columns.** -/
theorem twin_diff_large (hQ : 3 ≤ Q) {c u : ℝ} (hc : c = Q / (Q ^ 2 + 1)) (hu : u = 2 / (Q ^ 2 + 1)) {j : ℕ}
    (hj : 1 ≤ j) : twoStep c (siteSeq c (2 * c) j) (twinSeq c (2 * c) 1 j) ^ 2 -
      twoStep c (siteSeq c c j) (twinSeq c c 0 j) ^ 2 ≤ 3 / 5 * u ^ (2 * (j + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  rw [hu, rate_eq]
  exact twin_diff (par hQ hc) k

/-- **All inequalities for local dimension at least three.** -/
theorem numbers_large (hQ : 3 ≤ Q) :
    Numbers (Q / (Q ^ 2 + 1)) (2 / (Q ^ 2 + 1)) (3 / 5) (12 / 5) (3 / 5) := by
  rw [rate_eq]
  exact numbers_par (par hQ rfl)

end StrongDesign.GridAdditive.Strip

end
