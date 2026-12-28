import Designs.TwoCopies.VoterReduction.ConnectedBlocksWindows
import Misc.Designs.Sharpenings.PairsRelative.Step

/-!
# Many gates on random pairs

`(pairMean q)^[T] G X` is the mean of `G` after `T` gates on independent uniformly random pairs of sites, for the
process on signed partitions started from `X`, multiplied by the weight `h` of `X`. The function of interest is
`powParts q a X = (1 + a)^(parts - 1) h`, whose mean is `h` for one part.

## Main results

* `iterate_powParts_le`: `T` gates lower `a` to `a (1 - γ/n)^T`, `γ = ((q-1)/(q+1))²`. The rate is not the best one, but
  there is no condition.
* `cutPot P η θ`: the potential of `exists_pairMean_fac_le` for at most `η n` parts, and a crude bound for more parts.
  `pairMean_cutPot_le`: one gate lowers `θ` to `θ (1 - κ/n)`.
* `exists_iterate_le`: the mean of `powParts q a` after `T + C₁ n` gates is at most
  `exp (C n (1 - κ/n)^T) + C exp (-η n)`, for every `κ < 2 (q² - 1)/(q² + 1)`.

## Proof of the second result

The first `C₀ n` gates leave at most `η n` parts, up to an exponentially small probability. From then on the potential
of `exists_pairMean_fac_le` applies. The last gates turn a large `a` into `a ≤ 1`.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign Finset

variable {n : ℕ} {q : ℝ}

/-! ## The mean after one gate is monotone and linear -/

theorem unifW_nonneg' (e : Edge n) : 0 ≤ unifW n e := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Fin.pos e.1.1)
  exact one_div_nonneg.2 (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hn))

private theorem parts_move_le (X : SLab n) (i j : Fin n) : (X.move i (X.l j)).parts ≤ X.parts := by
  refine card_le_card fun k hk => ?_
  obtain ⟨s, -, rfl⟩ := mem_image.1 hk
  by_cases h : s = i
  · simp [SLab.move, h]
  · simp [SLab.move, h]

/-- After one gate, only partitions with at most as many parts matter. -/
theorem gateMean_mono_parts (hq : 2 ≤ q) {G G' : SLab n → ℝ} {X : SLab n}
    (h : ∀ Y : SLab n, Y.parts ≤ X.parts → G Y ≤ G' Y) (e : Edge n) : gateMean q G e X ≤ gateMean q G' e X := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hq
  unfold gateMean
  split_ifs with hab
  · exact h X le_rfl
  · have h0 := SLab.parts_merge X (toGate e) hab
    simp only [toGate] at h0
    have h1 := h (X.merge (X.l e.1.1) (X.l e.1.2)) (by omega)
    have h2 := h _ (parts_move_le X e.1.1 e.1.2)
    have h3 := h _ (parts_move_le X e.1.2 e.1.1)
    have h4 : 0 ≤ (1 - eta q) / 2 := by linarith only [hη1]
    gcongr

/-- Only partitions with at most as many parts matter. -/
theorem pairMean_mono_parts (hq : 2 ≤ q) {G G' : SLab n → ℝ} {X : SLab n}
    (h : ∀ Y : SLab n, Y.parts ≤ X.parts → G Y ≤ G' Y) : pairMean q G X ≤ pairMean q G' X :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gateMean_mono_parts hq h e) (unifW_nonneg' e)

theorem pairMean_monotone (hq : 2 ≤ q) : Monotone (pairMean q : (SLab n → ℝ) → SLab n → ℝ) :=
  fun _ _ h _ => pairMean_mono_parts hq fun Y _ => h Y

theorem pairMean_add_mul (q c d : ℝ) (G G' : SLab n → ℝ) :
    pairMean q (fun Y => c * G Y + d * G' Y) = fun X => c * pairMean q G X + d * pairMean q G' X := by
  funext X
  simp only [pairMean, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold gateMean
  split_ifs <;> ring

theorem iterate_add_mul (q c d : ℝ) (G G' : SLab n → ℝ) (T : ℕ) :
    (pairMean q)^[T] (fun Y => c * G Y + d * G' Y) =
      fun X => c * (pairMean q)^[T] G X + d * (pairMean q)^[T] G' X := by
  induction T generalizing G G' with
  | zero => rfl
  | succ T ih => rw [Function.iterate_succ_apply, pairMean_add_mul, ih]; rfl

/-- Each gate preserves the weight `h`. -/
theorem gateMean_h (hq : 2 ≤ q) (e : Edge n) (X : SLab n) : gateMean q (SLab.h q) e X = X.h q := by
  unfold gateMean
  split_ifs with hab
  · rfl
  · exact SLab.h_split (by linarith only [hq]) X (toGate e) hab

theorem pairMean_h (hn : 2 ≤ n) (hq : 2 ≤ q) : pairMean q (SLab.h q : SLab n → ℝ) = SLab.h q := by
  funext X
  simp only [pairMean, gateMean_h hq, ← sum_mul, sum_unifW hn, one_mul]

theorem iterate_h (hn : 2 ≤ n) (hq : 2 ≤ q) (T : ℕ) : (pairMean q)^[T] (SLab.h q : SLab n → ℝ) = SLab.h q :=
  Function.iterate_fixed (pairMean_h hn hq) T

/-! ## The number of parts -/

/-- `(1 + a)^(parts - 1) h`. -/
def powParts (q a : ℝ) (X : SLab n) : ℝ := (1 + a) ^ (X.parts - 1) * X.h q

/-- Two random sites are in different parts with probability at least `(parts - 1)/n`. -/
private theorem crossing_ge (hn : 2 ≤ n) (X : SLab n) :
    ((X.parts : ℝ) - 1) / n ≤ ∑ e : Edge n, unifW n e * if X.l e.1.1 = X.l e.1.2 then 0 else 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hD : (0 : ℝ) < n * (n - 1) := mul_pos hn0 (by linarith only [hn'])
  have h1 : ∀ i, (X.parts : ℝ) - 1 ≤ ∑ j, if X.l i = X.l j then (0 : ℝ) else 1 := by
    intro i
    have h : (univ.image X.l).erase (X.l i) ⊆ (univ.filter fun j => ¬ X.l i = X.l j).image X.l := by
      intro k hk
      obtain ⟨h1, h2⟩ := mem_erase.1 hk
      obtain ⟨j, -, rfl⟩ := mem_image.1 h2
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, Ne.symm h1⟩)
    have h2 := (card_le_card h).trans card_image_le
    have h3 := card_erase_add_one (mem_image_of_mem X.l (mem_univ i))
    have h4 : (∑ j, if X.l i = X.l j then (0 : ℝ) else 1) = (#{j | ¬ X.l i = X.l j} : ℝ) := by
      rw [card_filter]
      push_cast
      exact sum_congr rfl fun j _ => by by_cases h : X.l i = X.l j <;> simp [h]
    rw [h4, sub_le_iff_le_add]
    unfold SLab.parts
    exact_mod_cast (by omega)
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => h1 i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  simp only [unifW, ← mul_sum]
  rw [sum_edge (fun i j => if X.l i = X.l j then (0 : ℝ) else 1) (by simp), one_div, ← div_eq_inv_mul,
    div_le_div_iff₀ hn0 hD]
  have h3 : 0 ≤ (X.parts : ℝ) - 1 := by
    have : (1 : ℝ) ≤ X.parts := by exact_mod_cast X.one_le_parts (by omega)
    linarith only [this]
  have h4 := mul_le_mul_of_nonneg_right h2 hn0.le
  have h5 := mul_nonneg hn0.le h3
  linarith only [h4, h5]

/-- One gate multiplies `(1 + a)^(parts - 1) h` by at most `1 - γ a/(1 + a)`, if it joins different parts. -/
theorem gateMean_powParts_le_sub (hn : 1 ≤ n) (hq : 2 ≤ q) {a : ℝ} (ha : 0 ≤ a) (X : SLab n) (e : Edge n) :
    gateMean q (powParts q a) e X ≤
      (1 + a) ^ (X.parts - 1) * X.h q * (1 - pPrime q * a / (1 + a) * if X.l e.1.1 = X.l e.1.2 then 0 else 1) := by
  have hq1 : 1 < q := by linarith only [hq]
  obtain ⟨hη0, hη1⟩ := eta_bounds hq
  have h1a : 0 < 1 + a := by linarith only [ha]
  set m := X.parts - 1 with hm
  have hparts := X.one_le_parts hn
  set y := pPrime q * a / (1 + a) with hy
  unfold gateMean
  split_ifs with hab
  · rw [mul_zero, sub_zero, mul_one]
    exact le_rfl
  · have p1 := SLab.parts_merge X (toGate e) hab
    have p2 := parts_move_le X e.1.1 e.1.2
    have p3 := parts_move_le X e.1.2 e.1.1
    have s1 := SLab.h_split hq1 X (toGate e) hab
    have s2 := SLab.h_merge_ge hq1 X (toGate e) hab
    simp only [toGate] at p1 s1 s2
    have hm1 := (X.merge (X.l e.1.1) (X.l e.1.2)).one_le_parts hn
    obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hw : ∀ Y : SLab n, Y.parts ≤ X.parts → powParts q a Y ≤ (1 + a) ^ (j + 1) * Y.h q := fun Y hY =>
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [ha]) (by omega)) (Y.h_nonneg hq1)
    have w1 : powParts q a (X.merge (X.l e.1.1) (X.l e.1.2)) =
        (1 + a) ^ j * (X.merge (X.l e.1.1) (X.l e.1.2)).h q := by
      unfold powParts
      rw [show (X.merge (X.l e.1.1) (X.l e.1.2)).parts - 1 = j by omega]
    have w2 := mul_le_mul_of_nonneg_left (hw _ p2) (half_pos hη0).le
    have w3 := mul_le_mul_of_nonneg_left (hw _ p3) (half_pos hη0).le
    have w4 := mul_le_mul_of_nonneg_left s2 (mul_nonneg ha (pow_nonneg h1a.le j))
    have w5 := congrArg (fun z => (1 + a) ^ (j + 1) * z) s1
    have e1 : (1 + a) ^ (j + 1) * X.h q * (1 - y * 1) = (1 + a) ^ (j + 1) * X.h q -
        a * (1 + a) ^ j * (pPrime q * X.h q) := by
      rw [hy, pow_succ]
      field_simp
    rw [w1, hj, e1]
    simp only [pow_succ] at w2 w3 w5 ⊢
    linarith only [w2, w3, w4, w5]

/-- One gate on a random pair lowers `a` to `a (1 - γ/n)`. -/
theorem pairMean_powParts_le (hn : 2 ≤ n) (hq : 2 ≤ q) {a : ℝ} (ha : 0 ≤ a) (X : SLab n) :
    pairMean q (powParts q a) X ≤ powParts q (a * (1 - pPrime q / n)) X := by
  have hq1 : 1 < q := by linarith only [hq]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hγ0 : 0 ≤ pPrime q := by unfold pPrime; positivity
  have hγ1 := pPrime_le_one hq1
  have h1a : 0 < 1 + a := by linarith only [ha]
  have hh := X.h_nonneg hq1
  set m := X.parts - 1 with hm
  have hparts := X.one_le_parts (show 1 ≤ n by omega)
  set y := pPrime q * a / (1 + a) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one h1a]
    have := mul_le_of_le_one_left ha hγ1
    linarith only [this]
  have hgate : ∀ e : Edge n, gateMean q (powParts q a) e X ≤
      (1 + a) ^ m * X.h q * (1 - y * if X.l e.1.1 = X.l e.1.2 then 0 else 1) :=
    gateMean_powParts_le_sub (by omega) hq ha X
  have hc := crossing_ge hn X
  have hmR : (X.parts : ℝ) - 1 = m := by
    rw [hm, Nat.cast_sub hparts, Nat.cast_one]
  rw [hmR] at hc
  have hpow : 0 ≤ (1 + a) ^ m * X.h q := by positivity
  have h1 : pairMean q (powParts q a) X ≤ (1 + a) ^ m * X.h q * (1 - y * (m / n)) := by
    refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hgate e) (unifW_nonneg' e)).trans ?_
    have e1 : ∀ e : Edge n, unifW n e * ((1 + a) ^ m * X.h q * (1 - y * if X.l e.1.1 = X.l e.1.2 then 0 else 1)) =
        (1 + a) ^ m * X.h q * unifW n e -
          (1 + a) ^ m * X.h q * y * (unifW n e * if X.l e.1.1 = X.l e.1.2 then 0 else 1) := fun e => by ring
    simp only [e1, sum_sub_distrib, ← mul_sum]
    rw [sum_unifW hn]
    have := mul_le_mul_of_nonneg_left hc (mul_nonneg hpow hy0)
    linarith only [this]
  refine h1.trans ?_
  have hyn : y / n ≤ 1 := by rw [div_le_one hn0]; linarith only [hy1, hn']
  have h2 := one_add_mul_le_pow (show -2 ≤ -(y / n) by linarith only [hyn]) m
  have e2 : (1 + a) * (1 + -(y / n)) = 1 + a * (1 - pPrime q / n) := by
    rw [hy]
    field_simp
    ring
  unfold powParts
  rw [← hm, ← e2, mul_pow]
  have h3 := mul_le_mul_of_nonneg_left h2 hpow
  have e3 : (1 + a) ^ m * X.h q * (1 + (m : ℝ) * -(y / n)) = (1 + a) ^ m * X.h q * (1 - y * (m / n)) := by ring
  rw [e3] at h3
  linarith only [h3]

/-- `T` gates on random pairs lower `a` to `a (1 - γ/n)^T`. -/
theorem iterate_powParts_le (hn : 2 ≤ n) (hq : 2 ≤ q) {a : ℝ} (ha : 0 ≤ a) (T : ℕ) (X : SLab n) :
    (pairMean q)^[T] (powParts q a) X ≤ powParts q (a * (1 - pPrime q / n) ^ T) X := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ 1 - pPrime q / n := by
    rw [sub_nonneg, div_le_one (by linarith only [hn'])]
    linarith only [pPrime_le_one (show 1 < q by linarith only [hq]), hn']
  induction T generalizing a X with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply]
    refine ((pairMean_monotone hq).iterate T (fun Y => pairMean_powParts_le hn hq ha Y) X).trans ?_
    refine (ih (mul_nonneg ha hr) X).trans (le_of_eq ?_)
    rw [pow_succ']
    ring_nf

/-- The bound for `C n` gates. -/
theorem iterate_powParts_le_exp (hn : 2 ≤ n) (hq : 2 ≤ q) {a : ℝ} (ha : 0 ≤ a) (C : ℕ) (X : SLab n) :
    (pairMean q)^[C * n] (powParts q a) X ≤ powParts q (a * Real.exp (-(pPrime q * C))) X := by
  have hq1 : 1 < q := by linarith only [hq]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hr : 0 ≤ 1 - pPrime q / n := by
    rw [sub_nonneg, div_le_one hn0]
    linarith only [pPrime_le_one hq1, hn']
  refine (iterate_powParts_le hn hq ha _ X).trans (mul_le_mul_of_nonneg_right ?_ (X.h_nonneg hq1))
  have h1 : (1 - pPrime q / n) ^ (C * n) ≤ Real.exp (-(pPrime q * C)) := by
    calc (1 - pPrime q / n) ^ (C * n) ≤ Real.exp (-(pPrime q / n)) ^ (C * n) :=
          pow_le_pow_left₀ hr (by linarith only [Real.add_one_le_exp (-(pPrime q / n))]) _
      _ = Real.exp (-(pPrime q * C)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
  have h2 : 0 ≤ a * (1 - pPrime q / n) ^ (C * n) := by positivity
  gcongr

/-! ## The sharp rate -/

private theorem parts_le (X : SLab n) : X.parts ≤ n := by
  simpa [SLab.parts] using card_image_le (s := (univ : Finset (Fin n))) (f := X.l)

/-- `(1 + θ)^parts h ≤ ∏ (h + θ ψ) ≤ (1 + 2 B θ)^parts h`. -/
private theorem partProd_fac_bounds {κ : ℝ} (hq : 2 ≤ q) (P : PartWeight q κ) {θ : ℝ} (hθ : 0 ≤ θ) (X : SLab n) :
    (1 + θ) ^ X.parts * X.h q ≤ partProd (P.fac θ) X ∧
      partProd (P.fac θ) X ≤ (1 + 2 * P.B * θ) ^ X.parts * X.h q := by
  have hB := P.one_le_B
  have e : ∀ c : ℝ, c ^ X.parts * X.h q =
      ∏ k, (if 1 ≤ (X.fib k).card then c else 1) * partH q (X.fib k).card (X.t k) := fun c => by
    rw [prod_mul_distrib, ← prod_filter, prod_const, card_nonempty_fib]
    rfl
  rw [e, e]
  refine ⟨prod_le_prod₀ (fun k _ => ?_) fun k _ => ?_, prod_le_prod₀ (fun k _ => ?_) fun k _ => ?_⟩
  · have := partH_nonneg hq (X.fib k).card (X.t k)
    split_ifs <;> positivity
  · split_ifs with h
    · have := mul_le_mul_of_nonneg_left (P.h_le _ (X.t k) h) hθ
      unfold PartWeight.fac
      linarith only [this]
    · rw [one_mul]
      exact P.partH_le_fac hq hθ _ _
  · exact (partH_nonneg hq _ _).trans (P.partH_le_fac hq hθ _ _)
  · unfold PartWeight.fac
    split_ifs with h
    · have h1 := mul_le_mul_of_nonneg_left (P.ψ_le (X.fib k).card (X.t k)) hθ
      have h2 := mul_le_mul_of_nonneg_left (half_le_partH hq h (X.t k)) (by positivity : 0 ≤ 2 * P.B * θ)
      linarith only [h1, h2]
    · rw [show (X.fib k).card = 0 by omega, P.ψ_zero]
      simp

/-! ### The potential with a cut-off -/

section CutPot

variable {κ κ' η₁ θ : ℝ}

/-- The potential of `exists_pairMean_fac_le` for at most `η₁ n` parts, and a crude bound for more parts. -/
def cutPot (P : PartWeight q κ') (η₁ θ : ℝ) (Y : SLab n) : ℝ :=
  if (Y.parts : ℝ) ≤ η₁ * n then partProd (P.fac θ) Y / (1 + θ) else (1 + 2 * P.B) ^ Y.parts * Y.h q

theorem cutPot_of_le (P : PartWeight q κ') {Y : SLab n} (hY : (Y.parts : ℝ) ≤ η₁ * n) :
    cutPot P η₁ θ Y = partProd (P.fac θ) Y / (1 + θ) := by
  simp only [cutPot, hY, ite_true]

theorem cutPot_of_not_le (P : PartWeight q κ') {Y : SLab n} (hY : ¬ (Y.parts : ℝ) ≤ η₁ * n) :
    cutPot P η₁ θ Y = (1 + 2 * P.B) ^ Y.parts * Y.h q := by
  simp only [cutPot, hY, ite_false]

theorem one_le_cutBase (P : PartWeight q κ') : 1 ≤ 1 + 2 * P.B := by linarith only [P.one_le_B]

theorem cutPot_nonneg (hq : 2 ≤ q) (P : PartWeight q κ') (hθ : 0 ≤ θ) (Y : SLab n) : 0 ≤ cutPot P η₁ θ Y := by
  have hY := Y.h_nonneg (q := q) (by linarith only [hq])
  by_cases h : (Y.parts : ℝ) ≤ η₁ * n
  · rw [cutPot_of_le P h]
    have h1 : 0 ≤ 1 + θ := by linarith only [hθ]
    exact div_nonneg ((mul_nonneg (pow_nonneg h1 _) hY).trans (partProd_fac_bounds hq P hθ Y).1) h1
  · rw [cutPot_of_not_le P h]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_cutBase P)) _) hY

theorem cutPot_le (hq : 2 ≤ q) (P : PartWeight q κ') (η₁ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (Y : SLab n) :
    cutPot P η₁ θ Y ≤ (1 + 2 * P.B) ^ Y.parts * Y.h q := by
  have hB := P.one_le_B
  have hY := Y.h_nonneg (q := q) (by linarith only [hq])
  by_cases h : (Y.parts : ℝ) ≤ η₁ * n
  · rw [cutPot_of_le P h]
    have h2 := (partProd_fac_bounds hq P h0 Y).2
    have h3 : 1 + 2 * P.B * θ ≤ 1 + 2 * P.B := by
      have := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * P.B) h1
      linarith only [this]
    have h4 : 0 ≤ 1 + 2 * P.B * θ := by positivity
    refine (div_le_self ((mul_nonneg (by positivity) hY).trans (partProd_fac_bounds hq P h0 Y).1)
      (by linarith only [h0])).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h4 h3 _) hY
  · exact (cutPot_of_not_le P h).le

/-- One gate on a random pair lowers `θ` to `θ (1 - κ/n)`, for any number of parts. The hypothesis `hstep` is the
conclusion of `exists_pairMean_fac_le`. -/
theorem pairMean_cutPot_le (hn : 2 ≤ n) (hq : 2 ≤ q) (P : PartWeight q κ')
    (hstep : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ X : SLab n, (X.parts : ℝ) ≤ η₁ * n →
      pairMean q (partProd (P.fac θ)) X / (1 + θ) ≤
        partProd (P.fac (θ * (1 - κ / n))) X / (1 + θ * (1 - κ / n)))
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (Y : SLab n) :
    pairMean q (cutPot P η₁ θ) Y ≤ cutPot P η₁ (θ * (1 - κ / n)) Y := by
  have hq1 : 1 < q := by linarith only [hq]
  by_cases hY : (Y.parts : ℝ) ≤ η₁ * n
  · have h2 : pairMean q (cutPot P η₁ θ) Y ≤
        pairMean q (fun Z => (1 / (1 + θ)) * partProd (P.fac θ) Z + 0 * Z.h q) Y := by
      refine pairMean_mono_parts hq fun Z hZ => ?_
      change cutPot P η₁ θ Z ≤ 1 / (1 + θ) * partProd (P.fac θ) Z + 0 * Z.h q
      have hZ' : (Z.parts : ℝ) ≤ η₁ * n := (Nat.cast_le.2 hZ).trans hY
      rw [cutPot_of_le P hZ']
      exact le_of_eq (by ring)
    rw [pairMean_add_mul] at h2
    refine h2.trans ?_
    change 1 / (1 + θ) * pairMean q (partProd (P.fac θ)) Y + 0 * pairMean q (SLab.h q) Y ≤ _
    have h3 := hstep θ h0 h1 Y hY
    rw [cutPot_of_le P hY]
    refine le_trans (le_of_eq ?_) h3
    ring
  · have h2 : pairMean q (cutPot P η₁ θ) Y ≤
        pairMean q (fun Z => (1 + 2 * P.B) ^ Y.parts * Z.h q + 0 * Z.h q) Y := by
      refine pairMean_mono_parts hq fun Z hZ => (cutPot_le hq P η₁ h0 h1 Z).trans ?_
      change (1 + 2 * P.B) ^ Z.parts * Z.h q ≤ (1 + 2 * P.B) ^ Y.parts * Z.h q + 0 * Z.h q
      have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_cutBase P) hZ) (Z.h_nonneg hq1)
      linarith only [h3]
    rw [pairMean_add_mul, pairMean_h hn hq] at h2
    rw [cutPot_of_not_le P hY]
    linarith only [h2]

/-- The end of the circuit: `2^(parts - 1) h` is below the potential at `θ = 1`. -/
theorem powParts_one_le_cutPot (hn : 1 ≤ n) (hq : 2 ≤ q) (P : PartWeight q κ') (η₁ : ℝ) (Y : SLab n) :
    powParts q 1 Y ≤ cutPot P η₁ 1 Y := by
  have hB := P.one_le_B
  have hY := Y.h_nonneg (q := q) (by linarith only [hq])
  have e : powParts q 1 Y = 2 ^ (Y.parts - 1) * Y.h q := by
    unfold powParts
    norm_num
  rw [e]
  by_cases h : (Y.parts : ℝ) ≤ η₁ * n
  · rw [cutPot_of_le P h]
    have h3 := (partProd_fac_bounds hq P zero_le_one Y).1
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) h3
    obtain ⟨j, hj⟩ : ∃ j, Y.parts = j + 1 := ⟨Y.parts - 1, by have := Y.one_le_parts hn; omega⟩
    rw [hj, Nat.add_sub_cancel, pow_succ]
    norm_num
    ring
  · rw [cutPot_of_not_le P h]
    refine mul_le_mul_of_nonneg_right ?_ hY
    calc (2 : ℝ) ^ (Y.parts - 1) ≤ (1 + 2 * P.B) ^ (Y.parts - 1) :=
          pow_le_pow_left₀ zero_le_two (by linarith only [hB]) _
      _ ≤ (1 + 2 * P.B) ^ Y.parts := pow_le_pow_right₀ (one_le_cutBase P) (Nat.sub_le _ _)

/-- The beginning of the circuit: the potential, with an exponential moment of the number of parts. -/
theorem cutPot_le_exp (hn : 1 ≤ n) (hq : 2 ≤ q) (P : PartWeight q κ') (η₁ : ℝ) (hθ0 : 0 ≤ θ) (Y : SLab n) :
    cutPot P η₁ θ Y ≤ Real.exp (2 * P.B * θ * n) * Y.h q + Real.exp 1 * (1 + 2 * P.B) * Real.exp (-(η₁ * n)) *
      powParts q (Real.exp 1 * (1 + 2 * P.B) - 1) Y := by
  have hB := P.one_le_B
  have hY := Y.h_nonneg (q := q) (by linarith only [hq])
  have hΛ1 := one_le_cutBase P
  set Λ := 1 + 2 * P.B with hΛ
  set z := Real.exp 1 * Λ with hz
  have hz1 : 1 ≤ z := one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hΛ1
  have hp : 0 ≤ powParts q (z - 1) Y := mul_nonneg (pow_nonneg (by linarith only [hz1]) _) hY
  by_cases h : (Y.parts : ℝ) ≤ η₁ * n
  · rw [cutPot_of_le P h]
    have h1 : partProd (P.fac θ) Y / (1 + θ) ≤ Real.exp (2 * P.B * θ * n) * Y.h q := by
      refine (div_le_self ((mul_nonneg (by positivity) hY).trans (partProd_fac_bounds hq P hθ0 Y).1)
        (by linarith only [hθ0])).trans ((partProd_fac_bounds hq P hθ0 Y).2.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ hY
      have h2 : 0 ≤ 2 * P.B * θ := by positivity
      calc (1 + 2 * P.B * θ) ^ Y.parts ≤ (1 + 2 * P.B * θ) ^ n :=
            pow_le_pow_right₀ (by linarith only [h2]) (parts_le Y)
        _ ≤ Real.exp (2 * P.B * θ) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (2 * P.B * θ)]) n
        _ = Real.exp (2 * P.B * θ * n) := by rw [← Real.exp_nat_mul, mul_comm]
    have h2 : 0 ≤ z * Real.exp (-(η₁ * n)) * powParts q (z - 1) Y := mul_nonneg (by positivity) hp
    linarith only [h1, h2]
  · rw [cutPot_of_not_le P h, ← hΛ]
    obtain ⟨j, hj⟩ : ∃ j, Y.parts = j + 1 := ⟨Y.parts - 1, by have := Y.one_le_parts hn; omega⟩
    have h1 : 1 ≤ Real.exp (-(η₁ * n)) * Real.exp 1 ^ Y.parts := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.one_le_exp (by linarith only [not_le.1 h])
    have h2 : z * Real.exp (-(η₁ * n)) * powParts q (z - 1) Y =
        Real.exp (-(η₁ * n)) * Real.exp 1 ^ Y.parts * (Λ ^ Y.parts * Y.h q) := by
      have : z * (1 + (z - 1)) ^ j = Real.exp 1 ^ Y.parts * Λ ^ Y.parts := by
        rw [add_sub_cancel, ← mul_pow, ← hz, hj, pow_succ']
      unfold powParts
      rw [hj, Nat.add_sub_cancel, ← hj]
      linear_combination Real.exp (-(η₁ * n)) * Y.h q * this
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg (by linarith only [hΛ1]) Y.parts) hY :
      0 ≤ Λ ^ Y.parts * Y.h q)
    have h4 : 0 ≤ Real.exp (2 * P.B * θ * n) * Y.h q := by positivity
    rw [h2]
    linarith only [h3, h4]

end CutPot

/-- **The mean number of parts at the sharp rate.** -/
theorem exists_iterate_le (hq : 2 ≤ q) {κ a : ℝ} (hκ0 : 0 < κ) (hκ : κ < 2 * (q ^ 2 - 1) / (q ^ 2 + 1)) (ha : 0 ≤ a) :
    ∃ (C η : ℝ) (C₁ : ℕ), 0 ≤ C ∧ 0 < η ∧ ∀ n : ℕ, 2 ≤ n → ∀ (T : ℕ) (X : SLab n),
      (pairMean q)^[C₁ * n + T] (powParts q a) X ≤
        (Real.exp (C * n * (1 - κ / n) ^ T) + C * Real.exp (-(η * n))) * X.h q := by
  have hq1 : 1 < q := by linarith only [hq]
  have hγ : 0 < pPrime q := pow_pos (div_pos (by linarith only [hq]) (by linarith only [hq])) 2
  obtain ⟨κ', hκκ', hκ'⟩ := exists_between hκ
  obtain ⟨P⟩ := exists_partWeight hq (hκ0.trans hκκ') hκ'
  have hκ2 : κ ≤ 2 := hκ.le.trans (by
    rw [div_le_iff₀ (by positivity)]
    linarith only)
  obtain ⟨η, hη, hstep⟩ := exists_pairMean_fac_le hq P hκ0.le hκκ' hκ2
  have hB := P.one_le_B
  -- the bad event: more than `η n` parts
  set Λ := 1 + 2 * P.B with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith only [hB]
  set z := Real.exp 1 * Λ with hz
  have hz1 : 1 ≤ z := one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hΛ1
  have hexp : ∀ y s : ℝ, 0 < s → ∃ C : ℕ, y * Real.exp (-(pPrime q * C)) ≤ s := by
    intro y s hs
    have h1 : Filter.Tendsto (fun C : ℕ => y * Real.exp (-(pPrime q * C))) Filter.atTop (nhds (y * 0)) := by
      refine Filter.Tendsto.const_mul y (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact Filter.Tendsto.const_mul_atTop hγ tendsto_natCast_atTop_atTop
    rw [mul_zero] at h1
    exact (h1.eventually (ge_mem_nhds hs)).exists
  obtain ⟨Cₐ, hCₐ⟩ := hexp (z - 1) (η / 2) (half_pos hη)
  obtain ⟨C₂, hC₂⟩ := hexp a 1 one_pos
  refine ⟨max (2 * P.B) z, η / 2, Cₐ + C₂, by positivity, half_pos hη, fun n hn T X => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hr0 : 0 ≤ 1 - κ / n := by
    rw [sub_nonneg, div_le_one hn0]
    linarith only [hκ2, hn']
  have hr1 : 1 - κ / n ≤ 1 := sub_le_self _ (by positivity)
  -- the potential, with a crude bound for more than `η n` parts
  have hJ1 : ∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ Y : SLab n,
      pairMean q (cutPot P η θ) Y ≤ cutPot P η (θ * (1 - κ / n)) Y := fun θ h0 h1 Y =>
    pairMean_cutPot_le hn hq P (hstep n hn) h0 h1 Y
  have hJT : ∀ (T : ℕ) θ, 0 ≤ θ → θ ≤ 1 → ∀ Y : SLab n,
      (pairMean q)^[T] (cutPot P η θ) Y ≤ cutPot P η (θ * (1 - κ / n) ^ T) Y := by
    intro T
    induction T with
    | zero => intro θ _ _ Y; simp
    | succ T ih =>
      intro θ h0 h1 Y
      rw [Function.iterate_succ_apply]
      refine ((pairMean_monotone hq).iterate T (hJ1 θ h0 h1) Y).trans ?_
      refine (ih _ (mul_nonneg h0 hr0) ((mul_le_of_le_one_left hr0 h1).trans hr1) Y).trans (le_of_eq ?_)
      rw [pow_succ', mul_assoc]
  -- the end of the circuit
  have hend : ∀ Y : SLab n, (pairMean q)^[C₂ * n] (powParts q a) Y ≤ cutPot P η 1 Y := by
    intro Y
    have h1 : 0 ≤ a * Real.exp (-(pPrime q * C₂)) := by positivity
    refine ((iterate_powParts_le_exp hn hq ha C₂ Y).trans ?_).trans (powParts_one_le_cutPot (by omega) hq P η Y)
    refine mul_le_mul_of_nonneg_right ?_ (Y.h_nonneg hq1)
    exact pow_le_pow_left₀ (by linarith only [h1]) (by linarith only [hC₂]) _
  -- the beginning of the circuit
  set θ := (1 - κ / n) ^ T with hθ
  have hθ0 : 0 ≤ θ := pow_nonneg hr0 T
  have hbegin : ∀ Y : SLab n, cutPot P η θ Y ≤
      Real.exp (2 * P.B * θ * n) * Y.h q + z * Real.exp (-(η * n)) * powParts q (z - 1) Y :=
    cutPot_le_exp (by omega) hq P η hθ0
  -- everything together
  have hX := X.h_nonneg hq1
  rw [show (Cₐ + C₂) * n + T = Cₐ * n + (T + C₂ * n) by ring, Function.iterate_add_apply, Function.iterate_add_apply]
  have s1 : ∀ Y : SLab n, (pairMean q)^[T] ((pairMean q)^[C₂ * n] (powParts q a)) Y ≤
      Real.exp (2 * P.B * θ * n) * Y.h q + z * Real.exp (-(η * n)) * powParts q (z - 1) Y := fun Y => by
    refine ((pairMean_monotone hq).iterate T hend Y).trans ((hJT T 1 zero_le_one le_rfl Y).trans ?_)
    rw [one_mul]
    exact hbegin Y
  refine ((pairMean_monotone hq).iterate (Cₐ * n) s1 X).trans ?_
  rw [iterate_add_mul, iterate_h hn hq]
  have s2 : (pairMean q)^[Cₐ * n] (powParts q (z - 1)) X ≤ Real.exp (η / 2 * n) * X.h q := by
    refine (iterate_powParts_le_exp hn hq (by linarith only [hz1]) Cₐ X).trans (mul_le_mul_of_nonneg_right ?_ hX)
    have h1 : 0 ≤ (z - 1) * Real.exp (-(pPrime q * Cₐ)) := mul_nonneg (by linarith only [hz1]) (Real.exp_pos _).le
    calc (1 + (z - 1) * Real.exp (-(pPrime q * Cₐ))) ^ (X.parts - 1)
        ≤ (1 + (z - 1) * Real.exp (-(pPrime q * Cₐ))) ^ n :=
          pow_le_pow_right₀ (by linarith only [h1]) ((Nat.sub_le _ _).trans (parts_le X))
      _ ≤ Real.exp (η / 2) ^ n :=
          pow_le_pow_left₀ (by linarith only [h1]) (by linarith only [Real.add_one_le_exp (η / 2), hCₐ]) n
      _ = Real.exp (η / 2 * n) := by rw [← Real.exp_nat_mul, mul_comm]
  have s3 : z * Real.exp (-(η * n)) * (Real.exp (η / 2 * n) * X.h q) = z * Real.exp (-(η / 2 * n)) * X.h q := by
    have : Real.exp (-(η * n)) * Real.exp (η / 2 * n) = Real.exp (-(η / 2 * n)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination z * X.h q * this
  have s4 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ z * Real.exp (-(η * n)))
  rw [s3] at s4
  have s5 : Real.exp (2 * P.B * θ * n) ≤ Real.exp (max (2 * P.B) z * n * θ) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (le_max_left (2 * P.B) z) (mul_nonneg hθ0 hn0.le)
    linarith only [this]
  have s6 := mul_le_mul_of_nonneg_right (le_max_right (2 * P.B) z) (Real.exp_pos (-(η / 2 * n))).le
  have s7 := mul_le_mul_of_nonneg_right (add_le_add s5 s6) hX
  linarith only [s4, s7]

end StrongDesign

end
