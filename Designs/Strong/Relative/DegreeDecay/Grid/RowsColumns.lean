import Designs.Strong.Relative.DegreeDecay.Grid.Products

/-!
# Rows and columns of a rectangle

Let the sites `(a, b)` of a rectangle with `M` rows and `ℓ ≤ M` columns carry contractions `ω a b s`, `s : Fin j`, that
commute at different sites, with `‖ω a b s * ω a b s'‖ ≤ 1 / 2` for `s ≠ s'`. Suppose that the elements `Rw a` of the
rows, `K b` of the columns, and `S` of the rectangle are close to the sums over `s` of the products of the `ω a b s` over
the row, over the column, and over the rectangle. In the application these are the projections `rowProj` of sets of
sites.

## Main result

* **`norm_rows_mul_columns_sub_le`**: `(∏ Rw a) (∏ K b)` is within `5 ℓ j² (9/10)^ℓ` of `S`, if `5 j ≤ (6/5)^ℓ`.

## Proof

Replace each `K b` by its sum and expand the product over `b`. The terms are labelled by `w : Fin ℓ → Fin j`. The product
of the rows fixes the terms with constant `w`, and these add up to the sum that is close to `S`. If `w` is not constant,
let `c` be its most frequent value and `y ≥ 1` the number of `b` with `w b ≠ c`. In every row the product of `Rw a` with
the term has norm at most `(9/10)^y` (`norm_row_mul_le`), so all rows together give `(9/10)^(M y)`. The sum of these
bounds over `w` is at most `j ((1 + j (9/10)^ℓ)^ℓ - 1)`.
-/

noncomputable section

namespace StrongKDesign.GridDecay

variable {R : Type*} [NormedRing R] {ℓ j : ℕ}

/-! ## Labellings -/

/-- The number of places at which `w` does not have the value `c`. -/
def mis (w : Fin ℓ → Fin j) (c : Fin j) : ℕ := (Finset.univ.filter fun b => w b ≠ c).card

theorem prod_ite_eq_pow_mis (w : Fin ℓ → Fin j) (c : Fin j) (x : ℝ) :
    ∏ b, (if w b = c then 1 else x) = x ^ mis w c := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rfl

theorem card_eq_add_mis (w : Fin ℓ → Fin j) (c : Fin j) :
    (Finset.univ.filter fun b => w b = c).card + mis w c = ℓ := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ))) (fun b => w b = c)
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- The most frequent value `c` of a labelling that is not constant: it is missed at least once, and every other value
is missed at least `ℓ / 2` times. -/
theorem exists_mode (hℓ : 1 ≤ ℓ) {w : Fin ℓ → Fin j} (hw : ¬ ∃ s, w = fun _ => s) :
    ∃ c, 1 ≤ mis w c ∧ ∀ v, v ≠ c → ℓ ≤ 2 * mis w v := by
  have : Nonempty (Fin j) := ⟨w ⟨0, hℓ⟩⟩
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin j))
    (fun v => (Finset.univ.filter fun b => w b = v).card) Finset.univ_nonempty
  refine ⟨c, ?_, fun v hv => ?_⟩
  · by_contra h
    have h0 : mis w c = 0 := by omega
    rw [mis, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact hw ⟨c, funext fun b => not_not.1 (h0 (Finset.mem_univ b))⟩
  · have h1 := hc v (Finset.mem_univ v)
    have h2 : (Finset.univ.filter fun b => w b = v).card + (Finset.univ.filter fun b => w b = c).card ≤ ℓ := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun b _ hb hb' => hv (hb.symm.trans hb'))]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin ℓ)
    have h3 := card_eq_add_mis w v
    omega

/-- `∑_w ∏_b (1 if w b = c, else x) ≤ (1 + j x)^ℓ`. -/
theorem sum_pow_mis_le {x : ℝ} (hx : 0 ≤ x) (c : Fin j) :
    ∑ w : Fin ℓ → Fin j, x ^ mis w c ≤ (1 + j * x) ^ ℓ := by
  have h1 : ∑ w : Fin ℓ → Fin j, x ^ mis w c = ∏ _b : Fin ℓ, ∑ s : Fin j, (if s = c then 1 else x) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun w _ => (prod_ite_eq_pow_mis w c x).symm
  have h2 : ∑ s : Fin j, (if s = c then 1 else x) ≤ 1 + j * x := by
    calc ∑ s : Fin j, (if s = c then 1 else x) ≤ ∑ s : Fin j, ((if s = c then 1 else 0) + x) :=
          Finset.sum_le_sum fun s _ => by
            split_ifs
            · linarith only [hx]
            · linarith only
      _ = 1 + j * x := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          simp only [Finset.mem_univ, ite_true]
  rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun s _ => by split_ifs <;> linarith only [hx]) h2 ℓ

/-! ## One row -/

/-- `(1/2)^y + 2 j (3/4)^ℓ ≤ (9/10)^y` for `1 ≤ y ≤ ℓ`, if `5 j ≤ (6/5)^ℓ`. -/
theorem half_pow_add_le {y : ℕ} (hy : 1 ≤ y) (hyℓ : y ≤ ℓ) (hj : 5 * (j : ℝ) ≤ (6 / 5) ^ ℓ) :
    (1 / 2 : ℝ) ^ y + 2 * (j * (3 / 4) ^ ℓ) ≤ (9 / 10) ^ y := by
  have h1 : 5 * (j : ℝ) * (3 / 4) ^ ℓ ≤ (9 / 10) ^ ℓ := by
    calc 5 * (j : ℝ) * (3 / 4) ^ ℓ ≤ (6 / 5) ^ ℓ * (3 / 4) ^ ℓ := mul_le_mul_of_nonneg_right hj (by positivity)
      _ = (9 / 10) ^ ℓ := by rw [← mul_pow]; norm_num
  have h2 : (9 / 10 : ℝ) ^ ℓ ≤ (9 / 10) ^ y := pow_le_pow_of_le_one (by norm_num) (by norm_num) hyℓ
  have h3 : (1 / 2 : ℝ) ^ y ≤ 5 / 9 * (9 / 10) ^ y := by
    calc (1 / 2 : ℝ) ^ y = (5 / 9) ^ y * (9 / 10) ^ y := by rw [← mul_pow]; norm_num
      _ ≤ 5 / 9 * (9 / 10) ^ y := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hy).trans_eq (pow_one _)
  have h4 : (0 : ℝ) ≤ (9 / 10) ^ y := by positivity
  linarith only [h1, h2, h3, h4]

/-- **One row.** Let `r` be a contraction within `e` of `∑_v ∏_b ω b v`. If `c` is the most frequent value of the
labelling `w`, then `‖r ∏_b ω b (w b)‖ ≤ (9/10)^(mis w c)`. -/
theorem norm_row_mul_le (h1 : ‖(1 : R)‖ ≤ 1) {ω : Fin ℓ → Fin j → R} {r : R} {e : ℝ} (hω : ∀ b s, ‖ω b s‖ ≤ 1)
    (hcomm : ∀ b b' s s', b ≠ b' → Commute (ω b s) (ω b' s'))
    (hhalf : ∀ b s s', s ≠ s' → ‖ω b s * ω b s'‖ ≤ 1 / 2)
    (hr : ‖∑ s, finProd (fun b => ω b s) - r‖ ≤ e) (he : e ≤ j * (3 / 4) ^ ℓ) (hj : 5 * (j : ℝ) ≤ (6 / 5) ^ ℓ)
    {w : Fin ℓ → Fin j} {c : Fin j} (hc : 1 ≤ mis w c) (hv : ∀ v, v ≠ c → ℓ ≤ 2 * mis w v) :
    ‖r * finProd fun b => ω b (w b)‖ ≤ (9 / 10) ^ mis w c := by
  set P := finProd fun b => ω b (w b) with hP
  have hP1 : ‖P‖ ≤ 1 := norm_finProd_le_one h1 fun b => hω b _
  have hQ : ∀ v, ‖finProd (fun b => ω b v) * P‖ ≤ (1 / 2) ^ mis w v := fun v => by
    rw [hP, ← finProd_mul (f := fun b => ω b v) (g := fun b => ω b (w b)) fun b b' hb => hcomm b b' _ _ hb,
      ← prod_ite_eq_pow_mis]
    refine norm_finProd_le h1 fun b => ?_
    split_ifs with h
    · exact (norm_mul_le _ _).trans
        ((mul_le_mul (hω b v) (hω b _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    · exact hhalf b v (w b) (Ne.symm h)
  have hterm : ∀ v, (1 / 2 : ℝ) ^ mis w v ≤ (if v = c then (1 / 2) ^ mis w c else 0) + (3 / 4) ^ ℓ := fun v => by
    split_ifs with h
    · rw [h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add]
      calc (1 / 2 : ℝ) ^ mis w v ≤ ((3 / 4) ^ 2) ^ mis w v := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (3 / 4) ^ (2 * mis w v) := by rw [pow_mul]
        _ ≤ (3 / 4) ^ ℓ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hv v h)
  have hsum : ‖(∑ v, finProd fun b => ω b v) * P‖ ≤ (1 / 2) ^ mis w c + j * (3 / 4) ^ ℓ := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ v : Fin j, ((if v = c then (1 / 2 : ℝ) ^ mis w c else 0) + (3 / 4) ^ ℓ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => (hQ v).trans (hterm v))
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          simp only [Finset.mem_univ, ite_true]
  have e1 : r * P = (∑ v, finProd fun b => ω b v) * P - (∑ v, finProd (fun b => ω b v) - r) * P := by
    rw [sub_mul]
    abel
  have h2 : ‖(∑ v, finProd (fun b => ω b v) - r) * P‖ ≤ e := (norm_mul_le _ _).trans
    ((mul_le_mul hr hP1 (norm_nonneg _) ((norm_nonneg _).trans hr)).trans_eq (mul_one e))
  have hle : mis w c ≤ ℓ := by have := card_eq_add_mis w c; omega
  rw [e1]
  refine (norm_sub_le _ _).trans (le_trans ?_ (half_pow_add_le hc hle hj))
  linarith only [hsum, h2, he]

/-! ## All rows and columns -/

/-- **Rows and columns.** Under the hypotheses of the module docstring, `(∏ Rw a) (∏ K b)` is within `5 ℓ j² (9/10)^ℓ` of
`S`. -/
theorem norm_rows_mul_columns_sub_le (h1 : ‖(1 : R)‖ ≤ 1) {M : ℕ} {ω : Fin M → Fin ℓ → Fin j → R} {Rw : Fin M → R}
    {K : Fin ℓ → R} {S : R} {e : ℝ} (hω : ∀ a b s, ‖ω a b s‖ ≤ 1)
    (hcomm : ∀ a a' b b' s s', a ≠ a' ∨ b ≠ b' → Commute (ω a b s) (ω a' b' s'))
    (hhalf : ∀ a b s s', s ≠ s' → ‖ω a b s * ω a b s'‖ ≤ 1 / 2)
    (hR : ∀ a, ‖Rw a‖ ≤ 1) (hRe : ∀ a, ‖∑ s, finProd (fun b => ω a b s) - Rw a‖ ≤ e)
    (hRω : ∀ a s, Rw a * finProd (fun b => ω a b s) = finProd fun b => ω a b s)
    (hRcomm : ∀ a a' b s, a ≠ a' → Commute (Rw a) (ω a' b s))
    (hK : ∀ b, ‖K b‖ ≤ 1) (hKe : ∀ b, ‖∑ s, finProd (fun a => ω a b s) - K b‖ ≤ e)
    (hS : ‖∑ s, finProd (fun a => finProd fun b => ω a b s) - S‖ ≤ e)
    (he : e ≤ j * (3 / 4) ^ ℓ) (hℓ : 1 ≤ ℓ) (hℓM : ℓ ≤ M) (hj1 : 1 ≤ j) (hj : 5 * (j : ℝ) ≤ (6 / 5) ^ ℓ)
    (hsmall : (ℓ : ℝ) * (j * (9 / 10) ^ ℓ) ≤ 1) :
    ‖finProd Rw * finProd K - S‖ ≤ 5 * (ℓ * j ^ 2 * (9 / 10) ^ ℓ) := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans hS
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (9 / 10) ^ ℓ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hex : e ≤ j * x := he.trans (mul_le_mul_of_nonneg_left
    (by rw [hx]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ) (Nat.cast_nonneg j))
  rw [← hx] at hsmall ⊢
  -- the terms of the expansion
  let P : (Fin ℓ → Fin j) → Fin M → R := fun w a => finProd fun b => ω a b (w b)
  let Ω : (Fin ℓ → Fin j) → R := fun w => finProd (P w)
  have hRW1 : ‖finProd Rw‖ ≤ 1 := norm_finProd_le_one h1 hR
  have hexp : finProd (fun b => ∑ s, finProd fun a => ω a b s) = ∑ w, Ω w := by
    rw [finProd_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact (finProd_comm (x := fun a b => ω a b (w b)) fun a a' b b' ha _ => hcomm a a' b b' _ _ (Or.inl ha)).symm
  have hterm : ∀ w, finProd Rw * Ω w = finProd fun a => Rw a * P w a := fun w =>
    (finProd_mul (f := Rw) (g := P w) fun a a' ha => (commute_finProd fun b => hRcomm a' a b _ ha.symm).symm).symm
  have hconst : ∀ s, finProd Rw * Ω (fun _ => s) = Ω fun _ => s := fun s => by
    rw [hterm]
    exact congrArg finProd (funext fun a => hRω a s)
  -- the terms with a labelling that is not constant
  have hnon : ∀ w, (¬ ∃ s, w = fun _ => s) → ∃ c, ‖finProd Rw * Ω w‖ ≤ x ^ mis w c := fun w hw => by
    obtain ⟨c, hc, hv⟩ := exists_mode hℓ hw
    refine ⟨c, ?_⟩
    rw [hterm]
    refine (norm_finProd_le h1 fun a => norm_row_mul_le h1 (hω a) (fun b b' s s' hb => hcomm a a b b' s s' (Or.inr hb))
      (hhalf a) (hRe a) he hj hc hv).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hx, ← pow_mul, ← pow_mul]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    rw [Nat.mul_comm ℓ]
    exact Nat.mul_le_mul_left _ hℓM
  classical
  let N : Finset (Fin ℓ → Fin j) := Finset.univ.filter fun w => ¬ ∃ s, w = fun _ => s
  have hN : ‖∑ w ∈ N, finProd Rw * Ω w‖ ≤ j * ((1 + j * x) ^ ℓ - 1) := by
    have h2 : ∀ w ∈ N, ‖finProd Rw * Ω w‖ ≤ ∑ c, x ^ mis w c := fun w hw => by
      obtain ⟨c, hc⟩ := hnon w (Finset.mem_filter.1 hw).2
      exact hc.trans (Finset.single_le_sum (f := fun c => x ^ mis w c) (fun c _ => pow_nonneg hx0 _) (Finset.mem_univ c))
    have h3 : ∀ c, ∑ w ∈ N, x ^ mis w c ≤ (1 + j * x) ^ ℓ - 1 := fun c => by
      have h4 : (fun _ => c) ∉ N := fun h => (Finset.mem_filter.1 h).2 ⟨c, rfl⟩
      have h5 : mis (fun _ : Fin ℓ => c) c = 0 := by
        rw [mis, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun _ _ h => h rfl
      have h6 : ∑ w ∈ insert (fun _ => c) N, x ^ mis w c ≤ (1 + j * x) ^ ℓ :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ => pow_nonneg hx0 _).trans
          (sum_pow_mis_le hx0 c)
      rw [Finset.sum_insert h4, h5, pow_zero] at h6
      linarith only [h6]
    calc _ ≤ ∑ w ∈ N, ∑ c, x ^ mis w c := (norm_sum_le _ _).trans (Finset.sum_le_sum h2)
      _ = ∑ c, ∑ w ∈ N, x ^ mis w c := Finset.sum_comm
      _ ≤ ∑ _c : Fin j, ((1 + j * x) ^ ℓ - 1) := Finset.sum_le_sum fun c _ => h3 c
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the constant labellings
  have hC : ∑ w ∈ Finset.univ.filter (fun w : Fin ℓ → Fin j => ∃ s, w = fun _ => s), finProd Rw * Ω w =
      ∑ s, Ω fun _ => s := by
    have h2 : Finset.univ.filter (fun w : Fin ℓ → Fin j => ∃ s, w = fun _ => s) =
        Finset.univ.image fun s : Fin j => fun _ : Fin ℓ => s := by
      ext w
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨_, s, hs⟩ => ⟨s, Finset.mem_univ s, hs.symm⟩, fun ⟨s, _, hs⟩ => ⟨Finset.mem_univ w, s, hs.symm⟩⟩
    rw [h2, Finset.sum_image fun s _ s' _ h => congrFun h ⟨0, hℓ⟩]
    exact Finset.sum_congr rfl fun s _ => hconst s
  have hsplit : finProd Rw * finProd (fun b => ∑ s, finProd fun a => ω a b s) =
      ∑ s, Ω (fun _ => s) + ∑ w ∈ N, finProd Rw * Ω w := by
    rw [hexp, Finset.mul_sum, ← hC]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hKprod : ‖finProd (fun b => ∑ s, finProd fun a => ω a b s) - finProd K‖ ≤ (1 + e) ^ ℓ - 1 :=
    norm_finProd_sub_le h1 he0 hK hKe
  have e1 : finProd Rw * finProd K - S = (∑ s, Ω (fun _ => s) - S) + ∑ w ∈ N, finProd Rw * Ω w -
      finProd Rw * (finProd (fun b => ∑ s, finProd fun a => ω a b s) - finProd K) := by
    rw [mul_sub, hsplit]
    abel
  have h2 : (1 + e) ^ ℓ - 1 ≤ 2 * (ℓ * (j * x)) := by
    refine le_trans (sub_le_sub_right (pow_le_pow_left₀ (by linarith only [he0])
      (show 1 + e ≤ 1 + (j : ℝ) * x by linarith only [hex]) ℓ) 1) ?_
    exact one_add_pow_sub_one_le (by positivity) hsmall
  have h3 : (1 + j * x) ^ ℓ - 1 ≤ 2 * (ℓ * (j * x)) := one_add_pow_sub_one_le (by positivity) hsmall
  have h4 : ‖finProd Rw * (finProd (fun b => ∑ s, finProd fun a => ω a b s) - finProd K)‖ ≤ 2 * (ℓ * (j * x)) :=
    (norm_mul_le _ _).trans ((mul_le_mul hRW1 (hKprod.trans h2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h5 : ‖∑ w ∈ N, finProd Rw * Ω w‖ ≤ j * (2 * (ℓ * (j * x))) :=
    hN.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg j))
  rw [e1]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (hS.trans hex) h5)) h4).trans ?_)
  -- `j x + 2 ℓ j² x + 2 ℓ j x ≤ 5 ℓ j² x`
  have h6 : 0 ≤ (j : ℝ) * x := by positivity
  have h7 : (j : ℝ) * x ≤ ℓ * (j * x) := le_mul_of_one_le_left h6 hℓ'
  have h8 : (ℓ : ℝ) * (j * x) ≤ j * (ℓ * (j * x)) := le_mul_of_one_le_left (by positivity) hj1'
  calc _ ≤ 5 * (j * (ℓ * (j * x))) := by linarith only [h7, h8]
    _ = _ := by ring

end StrongKDesign.GridDecay

end
