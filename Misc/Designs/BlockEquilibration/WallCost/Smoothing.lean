import Misc.Designs.BlockEquilibration.WallCostStatement
import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters

/-!
# Wall cost: the smoothing factorization (Theorem 6, first part)

Proves `smoothing : Smoothing`: for `S = S₁ S₂ S₃` with `‖P_{S₂} - Π‖ ≤ C` in `L²(π)`,
`|P_S(σ,τ)/π_s(τ) - 1| ≤ √a(σ) · C · √b(τ)`, `a`, `b` the diagonal excesses of `S₁ S₁^rev` and
`S₃^rev S₃` (note, section 7).

Proof (elementary, finite sums). With `u(x) = P_{S₁}(σ,x)/π(x) - 1_s(x)/Z` and
`v(x) = P_{S₃}(x,τ)/π(τ) - 1_s(x)/Z` (`Z = π(Ω_s)`), one has `Π v = 0` and
`P_S(σ,τ)/π(τ) - 1/Z = ⟨u, P_{S₂} v⟩_π`; Cauchy–Schwarz and detailed balance
(`π(x) P_S(x,y) = π(y) P_{S^rev}(y,x)`) give `Z ‖u‖² = a(σ)`, `Z ‖v‖² = b(τ)`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

private lemma sk_append (q : ℝ) (S T : List (Gate n)) :
    schedKernel q (S ++ T) = schedKernel q S * schedKernel q T := by
  simp [schedKernel, List.map_append, List.prod_append]

private lemma sk_cons (q : ℝ) (e : Gate n) (S : List (Gate n)) :
    schedKernel q (e :: S) = gateKernel q e * schedKernel q S := by
  simp [schedKernel]

private lemma gate_db {q : ℝ} (hq : 1 < q) (e : Gate n) (x y : Config n) :
    piWeight q x * gateKernel q e x y = piWeight q y * gateKernel q e y x := by
  have hx := piWeight_pos hq x
  have hx' := piWeight_pos hq (e.flip x)
  by_cases h1 : y = x
  · subst h1; rfl
  by_cases h2 : y = e.flip x
  · subst h2
    have hx'' : piWeight q x + piWeight q (e.flip x) ≠ 0 := by positivity
    have hy'' : piWeight q (e.flip x) + piWeight q x ≠ 0 := by positivity
    have hf : e.flip x ≠ x := h1
    simp only [gateKernel, flip_flip, hf, hf.symm, ite_true, ite_false]
    simp
    field_simp
    ring
  · have h3 : x ≠ e.flip y := fun h => h2 (by rw [h, flip_flip])
    have h4 : x ≠ y := fun h => h1 h.symm
    simp [gateKernel, h1, h2, h3, h4]

private lemma sk_db {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (x y : Config n) :
    piWeight q x * schedKernel q S x y = piWeight q y * schedKernel q S.reverse y x := by
  induction S generalizing x y with
  | nil =>
    by_cases h : x = y
    · subst h; simp [schedKernel]
    · simp [schedKernel, h, Ne.symm h]
  | cons e S ih =>
    have hr : schedKernel q (e :: S).reverse = schedKernel q S.reverse * gateKernel q e := by
      rw [List.reverse_cons, sk_append]
      congr 1
      simp [schedKernel]
    rw [sk_cons, hr, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    calc piWeight q x * (gateKernel q e x z * schedKernel q S z y)
        = (piWeight q x * gateKernel q e x z) * schedKernel q S z y := by ring
      _ = (piWeight q z * gateKernel q e z x) * schedKernel q S z y := by rw [gate_db hq e x z]
      _ = gateKernel q e z x * (piWeight q z * schedKernel q S z y) := by ring
      _ = gateKernel q e z x * (piWeight q y * schedKernel q S.reverse y z) := by rw [ih z y]
      _ = piWeight q y * (schedKernel q S.reverse y z * gateKernel q e z x) := by ring

private lemma gate_rowsum {q : ℝ} (hq : 1 < q) (e : Gate n) (x : Config n) :
    ∑ y, gateKernel q e x y = 1 := by
  have hden : piWeight q x + piWeight q (e.flip x) ≠ 0 :=
    (add_pos (piWeight_pos hq _) (piWeight_pos hq _)).ne'
  simp only [gateKernel, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

private lemma sk_rowsum {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (x : Config n) :
    ∑ y, schedKernel q S x y = 1 := by
  induction S generalizing x with
  | nil => simp [schedKernel, Matrix.one_apply]
  | cons e S ih =>
    rw [sk_cons]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, mul_one]
    exact gate_rowsum hq e x

/-- Indicator of the sector of `σ`. -/
private def ind (σ x : Config n) : ℝ := if parity x = parity σ then 1 else 0

/-- Total `π`-weight of the sector of `σ`. -/
private def Zs (q : ℝ) (σ : Config n) : ℝ := ∑ y, piWeight q y * ind σ y

private lemma ind_self (σ : Config n) : ind σ σ = 1 := by simp [ind]

private lemma ind_mul_self (σ x : Config n) : ind σ x * ind σ x = ind σ x := by
  unfold ind; split_ifs <;> simp

private lemma Zs_pos {q : ℝ} (hq : 1 < q) (σ : Config n) : 0 < Zs q σ := by
  have h : piWeight q σ * ind σ σ ≤ Zs q σ :=
    Finset.single_le_sum (f := fun y => piWeight q y * ind σ y)
      (fun y _ => mul_nonneg (piWeight_pos hq y).le (by unfold ind; split_ifs <;> norm_num))
      (Finset.mem_univ σ)
  rw [ind_self, mul_one] at h
  exact lt_of_lt_of_le (piWeight_pos hq σ) h

private lemma sectorWeight_eq (q : ℝ) {σ τ : Config n} (h : parity σ = parity τ) :
    sectorWeight q τ = piWeight q τ / Zs q σ := by
  unfold sectorWeight Zs ind
  rw [Finset.sum_filter]
  simp [h, mul_ite]

private lemma sk_sec_row {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (σ x : Config n) :
    ∑ y, schedKernel q S x y * ind σ y = ind σ x := by
  by_cases hx : parity x = parity σ
  · rw [show ind σ x = 1 by simp [ind, hx], ← sk_rowsum hq S x]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : parity y = parity σ
    · simp [ind, hy]
    · rw [sched_parity hq S (by rw [hx]; exact fun h => hy h.symm)]; simp
  · rw [show ind σ x = 0 by simp [ind, hx]]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : parity y = parity σ
    · rw [sched_parity hq S (by rw [hy]; exact hx)]; simp
    · simp [ind, hy]

private lemma sk_sec_stat {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (σ y : Config n) :
    ∑ x, piWeight q x * schedKernel q S x y * ind σ x = piWeight q y * ind σ y := by
  by_cases hy : parity y = parity σ
  · rw [show ind σ y = 1 by simp [ind, hy], mul_one, ← sched_stationary hq S y]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : parity x = parity σ
    · simp [ind, hx]
    · rw [sched_parity hq S (by rw [hy]; exact hx)]; simp
  · rw [show ind σ y = 0 by simp [ind, hy], mul_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : parity x = parity σ
    · rw [sched_parity hq S (by rw [hx]; exact fun h => hy h.symm)]; simp
    · simp [ind, hx]

private lemma ip_expand (p a b w : Config n → ℝ) :
    ∑ x, p x * (a x - w x) * (b x - w x) =
      ∑ x, p x * a x * b x - ∑ x, p x * a x * w x - ∑ x, p x * w x * b x
        + ∑ x, p x * w x * w x := by
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma sum_u0_w {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (σ : Config n) :
    ∑ x, piWeight q x * (schedKernel q S σ x / piWeight q x) * (ind σ x / Zs q σ)
      = 1 / Zs q σ := by
  have hZ := (Zs_pos hq σ).ne'
  have : ∀ x, piWeight q x * (schedKernel q S σ x / piWeight q x) * (ind σ x / Zs q σ)
      = (schedKernel q S σ x * ind σ x) / Zs q σ := fun x => by
    have := (piWeight_pos hq x).ne'
    field_simp
  simp only [this, ← Finset.sum_div, sk_sec_row hq, ind_self]

private lemma sum_w_w {q : ℝ} (hq : 1 < q) (σ : Config n) :
    ∑ x, piWeight q x * (ind σ x / Zs q σ) * (ind σ x / Zs q σ) = 1 / Zs q σ := by
  have hZ := (Zs_pos hq σ).ne'
  have : ∀ x, piWeight q x * (ind σ x / Zs q σ) * (ind σ x / Zs q σ)
      = (piWeight q x * ind σ x) * (ind σ x) / Zs q σ ^ 2 := fun x => by ring
  simp only [this]
  have h2 : ∀ x, piWeight q x * ind σ x * ind σ x = piWeight q x * ind σ x := fun x => by
    rw [mul_assoc, ind_mul_self]
  simp only [h2, ← Finset.sum_div]
  change Zs q σ / Zs q σ ^ 2 = _
  field_simp

private lemma sum_u0_sq {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (σ : Config n) :
    ∑ x, piWeight q x * (schedKernel q S σ x / piWeight q x) * (schedKernel q S σ x / piWeight q x)
      = schedKernel q (S ++ S.reverse) σ σ / piWeight q σ := by
  have hσ := (piWeight_pos hq σ).ne'
  rw [sk_append, Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := (piWeight_pos hq x).ne'
  have hdb := sk_db hq S σ x
  have : schedKernel q S σ x / piWeight q x = schedKernel q S.reverse x σ / piWeight q σ := by
    field_simp; linarith
  rw [show piWeight q x * (schedKernel q S σ x / piWeight q x) * (schedKernel q S σ x / piWeight q x)
    = schedKernel q S σ x * (schedKernel q S σ x / piWeight q x) by field_simp, this]
  ring

private lemma l2sq_dev {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (ρ : Config n) :
    Zs q ρ * l2sq q (fun x => schedKernel q S ρ x / piWeight q x - ind ρ x / Zs q ρ)
      = diagExcess q (S ++ S.reverse) ρ := by
  have hZ := (Zs_pos hq ρ).ne'
  have hρ := (piWeight_pos hq ρ).ne'
  have h : l2sq q (fun x => schedKernel q S ρ x / piWeight q x - ind ρ x / Zs q ρ) =
      ∑ x, piWeight q x * (schedKernel q S ρ x / piWeight q x - ind ρ x / Zs q ρ) *
        (schedKernel q S ρ x / piWeight q x - ind ρ x / Zs q ρ) := by
    unfold l2sq
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h, ip_expand, sum_u0_sq hq, sum_u0_w hq, sum_w_w hq]
  have h3 : ∑ x, piWeight q x * (ind ρ x / Zs q ρ) * (schedKernel q S ρ x / piWeight q x)
      = 1 / Zs q ρ := by
    rw [← sum_u0_w hq S ρ]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h3]
  unfold diagExcess
  rw [sectorWeight_eq q rfl]
  field_simp
  ring

private lemma ip_cs (q : ℝ) (f g : Config n → ℝ) (hq : 1 < q) :
    |∑ x, piWeight q x * f x * g x| ≤ Real.sqrt (l2sq q f) * Real.sqrt (l2sq q g) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Config n))
    (fun x => Real.sqrt (piWeight q x) * f x) (fun x => Real.sqrt (piWeight q x) * g x)
  have e1 : ∀ x, Real.sqrt (piWeight q x) * f x * (Real.sqrt (piWeight q x) * g x)
      = piWeight q x * f x * g x := fun x => by
    have := Real.mul_self_sqrt (piWeight_pos hq x).le
    calc _ = (Real.sqrt (piWeight q x) * Real.sqrt (piWeight q x)) * f x * g x := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (h : Config n → ℝ) x, (Real.sqrt (piWeight q x) * h x) ^ 2
      = piWeight q x * h x ^ 2 := fun h x => by
    rw [mul_pow, Real.sq_sqrt (piWeight_pos hq x).le]
  simp only [e1, e2] at hcs
  have h0f : 0 ≤ l2sq q f := Finset.sum_nonneg fun x _ =>
    mul_nonneg (piWeight_pos hq x).le (sq_nonneg _)
  have h0g : 0 ≤ l2sq q g := Finset.sum_nonneg fun x _ =>
    mul_nonneg (piWeight_pos hq x).le (sq_nonneg _)
  rw [← Real.sqrt_mul h0f]
  apply Real.abs_le_sqrt
  exact hcs

theorem smoothing : Smoothing := by
  intro n q S₁ S₂ S₃ C hq hC hB σ τ hστ
  have hZ := Zs_pos hq σ
  set Z := Zs q σ with hZdef
  have hind : ∀ x, ind τ x = ind σ x := fun x => by simp [ind, hστ]
  have hZτ : Zs q τ = Z := by simp only [hZdef, Zs, hind]
  -- the two norms
  have ha := l2sq_dev hq S₁ σ
  have hb := l2sq_dev hq S₃.reverse τ
  rw [List.reverse_reverse, hZτ] at hb
  have hv : (fun x => schedKernel q S₃.reverse τ x / piWeight q x - ind τ x / Z)
      = fun x => schedKernel q S₃ x τ / piWeight q τ - ind σ x / Z := by
    funext x
    have := sk_db hq S₃ x τ
    have hx := (piWeight_pos hq x).ne'
    have hτ := (piWeight_pos hq τ).ne'
    rw [hind]
    congr 1
    field_simp
    linarith
  rw [hv] at hb
  set u : Config n → ℝ := fun x => schedKernel q S₁ σ x / piWeight q x - ind σ x / Z with hu
  set v : Config n → ℝ := fun x => schedKernel q S₃ x τ / piWeight q τ - ind σ x / Z with hvdef
  have hl2u : 0 ≤ l2sq q u := Finset.sum_nonneg fun x _ =>
    mul_nonneg (piWeight_pos hq x).le (sq_nonneg _)
  have hl2v : 0 ≤ l2sq q v := Finset.sum_nonneg fun x _ =>
    mul_nonneg (piWeight_pos hq x).le (sq_nonneg _)
  have hAnn : 0 ≤ diagExcess q (S₁ ++ S₁.reverse) σ := by rw [← ha]; positivity
  have hBnn : 0 ≤ diagExcess q (S₃.reverse ++ S₃) τ := by rw [← hb]; positivity
  refine ⟨hAnn, hBnn, ?_⟩
  -- v vanishes off the sector, and is orthogonal to the sector
  have hvoff : ∀ y, parity y ≠ parity σ → v y = 0 := fun y hy => by
    simp only [hvdef, ind, hy, ite_false, sched_parity hq S₃ (show parity y ≠ parity τ by rwa [← hστ]),
      zero_div, sub_zero]
  have hτσ : (piWeight q τ) ≠ 0 := (piWeight_pos hq τ).ne'
  have hv0 : ∀ x, piWeight q x * (ind σ x / Z) * (schedKernel q S₃ x τ / piWeight q τ) =
      piWeight q x * schedKernel q S₃ x τ * ind σ x / (Z * piWeight q τ) := fun x => by
    field_simp
  have hiτ : ind σ τ = 1 := by rw [← hind τ]; exact ind_self τ
  have hwv0 : ∑ x, piWeight q x * (ind σ x / Z) * (schedKernel q S₃ x τ / piWeight q τ)
      = 1 / Z := by
    simp only [hv0, ← Finset.sum_div, sk_sec_stat hq S₃ σ τ, hiτ]
    field_simp
  have hww : ∑ x, piWeight q x * (ind σ x / Z) * (ind σ x / Z) = 1 / Z := sum_w_w hq σ
  have hwv : ∑ y, piWeight q y * (ind σ y / Z) * v y = 0 := by
    simp only [hvdef, mul_sub, Finset.sum_sub_distrib, hwv0, hww, sub_self]
  have hPi : ∀ x, (projPi q).mulVec v x = 0 := by
    intro x
    simp only [Matrix.mulVec, dotProduct, projPi]
    by_cases hx : parity x = parity σ
    · have : ∀ y, (if parity x = parity y then sectorWeight q y else 0) * v y
          = piWeight q y * (ind σ y / Z) * v y := by
        intro y
        by_cases hy : parity y = parity σ
        · have hc : parity x = parity y := by rw [hx, hy]
          simp only [hc, ite_true]
          rw [ sectorWeight_eq q (σ := σ) (τ := y) (by rw [hy]),
            show ind σ y = 1 by simp [ind, hy]]
          ring
        · rw [hvoff y hy]; simp
      simp only [this]
      exact hwv
    · refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : parity x = parity y
      · rw [hvoff y (by rw [← hxy]; exact hx)]; simp
      · simp [hxy]
  -- the identity
  have hBv : ∀ x, (schedKernel q S₂).mulVec v x =
      ∑ y, schedKernel q S₂ x y * (schedKernel q S₃ y τ / piWeight q τ) - ind σ x / Z := by
    intro x
    simp only [Matrix.mulVec, dotProduct, hvdef, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [mul_div_assoc', ← Finset.sum_div]
    rw [sk_sec_row hq S₂ σ x]
  have T1 : ∑ x, piWeight q x * (schedKernel q S₁ σ x / piWeight q x) *
      (∑ y, schedKernel q S₂ x y * (schedKernel q S₃ y τ / piWeight q τ))
      = schedKernel q (S₁ ++ S₂ ++ S₃) σ τ / piWeight q τ := by
    rw [sk_append, sk_append, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := (piWeight_pos hq x).ne'
    have : ∑ y, schedKernel q S₂ x y * (schedKernel q S₃ y τ / piWeight q τ)
        = (∑ y, schedKernel q S₂ x y * schedKernel q S₃ y τ) / piWeight q τ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, Matrix.mul_apply]
    field_simp
  have T3 : ∑ x, piWeight q x * (ind σ x / Z) *
      (∑ y, schedKernel q S₂ x y * (schedKernel q S₃ y τ / piWeight q τ)) = 1 / Z := by
    have h1 : ∀ x, piWeight q x * (ind σ x / Z) *
        (∑ y, schedKernel q S₂ x y * (schedKernel q S₃ y τ / piWeight q τ))
        = ∑ y, (piWeight q x * schedKernel q S₂ x y * ind σ x) * schedKernel q S₃ y τ
            / (Z * piWeight q τ) := fun x => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by field_simp
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ y, ∑ x, (piWeight q x * schedKernel q S₂ x y * ind σ x) * schedKernel q S₃ y τ
        / (Z * piWeight q τ) = (piWeight q y * ind σ y) * schedKernel q S₃ y τ
        / (Z * piWeight q τ) := fun y => by
      rw [← Finset.sum_div, ← Finset.sum_mul, sk_sec_stat hq S₂ σ y]
    simp only [h2, ← Finset.sum_div]
    have h3 := sk_sec_stat hq S₃ σ τ
    rw [hiτ, mul_one] at h3
    have h4 : ∑ y, piWeight q y * ind σ y * schedKernel q S₃ y τ = piWeight q τ := by
      rw [← h3]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h4]
    field_simp
  have hid : schedKernel q (S₁ ++ S₂ ++ S₃) σ τ / piWeight q τ - 1 / Z =
      ∑ x, piWeight q x * u x * ((schedKernel q S₂).mulVec v x) := by
    have : ∀ x, piWeight q x * u x * ((schedKernel q S₂).mulVec v x) =
        piWeight q x * (schedKernel q S₁ σ x / piWeight q x - ind σ x / Z) *
        (∑ y, schedKernel q S₂ x y * (schedKernel q S₃ y τ / piWeight q τ) - ind σ x / Z) :=
      fun x => by rw [hBv x]
    simp only [this]
    rw [ip_expand, T1, sum_u0_w hq, T3, hww]
    ring
  have hPiB : (schedKernel q S₂ - projPi q).mulVec v = (schedKernel q S₂).mulVec v := by
    funext x
    rw [Matrix.sub_mulVec, Pi.sub_apply, hPi x, sub_zero]
  have hnorm : l2sq q ((schedKernel q S₂).mulVec v) ≤ C ^ 2 * l2sq q v := by
    rw [← hPiB]; exact hB v
  have hcs := ip_cs q u ((schedKernel q S₂).mulVec v) hq
  have hsq : Real.sqrt (l2sq q ((schedKernel q S₂).mulVec v)) ≤ C * Real.sqrt (l2sq q v) := by
    calc _ ≤ Real.sqrt (C ^ 2 * l2sq q v) := Real.sqrt_le_sqrt hnorm
      _ = C * Real.sqrt (l2sq q v) := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  have hrat : schedKernel q (S₁ ++ S₂ ++ S₃) σ τ / sectorWeight q τ - 1 =
      Z * ∑ x, piWeight q x * u x * ((schedKernel q S₂).mulVec v x) := by
    have hsw : sectorWeight q τ = piWeight q τ / Z := sectorWeight_eq q hστ
    rw [← hid, hsw]
    have := (piWeight_pos hq τ).ne'
    field_simp
  rw [hrat, abs_mul, abs_of_pos hZ]
  have hsa : Real.sqrt (diagExcess q (S₁ ++ S₁.reverse) σ) = Real.sqrt Z * Real.sqrt (l2sq q u) := by
    rw [← ha, Real.sqrt_mul hZ.le]
  have hsb : Real.sqrt (diagExcess q (S₃.reverse ++ S₃) τ) = Real.sqrt Z * Real.sqrt (l2sq q v) := by
    rw [← hb, Real.sqrt_mul hZ.le]
  rw [hsa, hsb]
  have hzz : Z = Real.sqrt Z * Real.sqrt Z := (Real.mul_self_sqrt hZ.le).symm
  calc Z * |∑ x, piWeight q x * u x * (schedKernel q S₂).mulVec v x|
      ≤ Z * (Real.sqrt (l2sq q u) * (C * Real.sqrt (l2sq q v))) := by
        apply mul_le_mul_of_nonneg_left _ hZ.le
        exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
    _ = _ := by
        linear_combination (-(Real.sqrt (l2sq q u) * C * Real.sqrt (l2sq q v))) * hzz.symm

end BlockEquilibration
