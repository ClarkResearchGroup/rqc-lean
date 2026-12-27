import Misc.Designs.Sharpenings.BrickworkSpeedStatement
import Misc.Designs.Sharpenings.SlowestGraph.WordPath

/-!
# Two estimates for the voter chain

Both hold for all pairs of times at once, except with exponentially small probability.

* `growth_event`: the number of active sites grows by at least `(wallSpeed q - r)` times the accumulated weight of the
  boundary, minus `X`.
* `loss_event`: a set `D` of active sites is not lost completely in a time short compared with `|D| / cutW w D`.

Each follows from `wordProb_ratio_le` and a bound on the mean of a potential after one gate (`growth_step`,
`loss_step`).
-/

open Finset Rqc

noncomputable section

namespace StrongDesign.SlowestGraph

variable {n q : ℕ} {w : Edge n → ℝ}

/-! ## One gate at a conflict edge -/

/-- At a conflict edge one end `z` is outside `A` and the other end `y` is in `A`; the gate adds `z` or removes `y`. A
set `D` that has no conflict on this edge contains both ends or neither. -/
private theorem conflict_ends {A : Finset (Fin n)} {e : Edge n} (h : IsConflict A e) :
    ∃ z y : Fin n, z ∉ A ∧ y ∈ A ∧ Coins.step A e true = insert z A ∧ Coins.step A e false = A.erase y ∧
      ∀ D : Finset (Fin n), ¬ IsConflict D e → (z ∈ D ↔ y ∈ D) := by
  have hD' : ∀ D : Finset (Fin n), ¬ IsConflict D e → (e.1.1 ∈ D ↔ e.1.2 ∈ D) := by
    intro D hD
    constructor
    · intro h1
      by_contra h2
      exact hD (Or.inl ⟨h1, h2⟩)
    · intro h2
      by_contra h1
      exact hD (Or.inr ⟨h1, h2⟩)
  have ht := Coins.step_true h
  have hf := Coins.step_false h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨e.1.2, e.1.1, hb, ha, ?_, ?_, fun D hD => (hD' D hD).symm⟩
    · rw [ht, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)]
    · rw [hf, Finset.erase_eq_of_notMem (fun h => hb (Finset.mem_of_mem_erase h))]
  · refine ⟨e.1.1, e.1.2, ha, hb, ?_, ?_, hD'⟩
    · rw [ht, Finset.insert_eq_of_mem hb]
    · rw [hf, Finset.erase_eq_of_notMem ha]

/-- The weight of the conflict edges as a sum over all edges. -/
private theorem cutW_eq_sum (w : Edge n → ℝ) (A : Finset (Fin n)) :
    cutW w A = ∑ e, if IsConflict A e then w e else 0 := by
  have h1 : ∑ e ∈ univ.filter (fun e => IsConflict A e), (if IsConflict A e then w e else 0) =
      ∑ e, if IsConflict A e then w e else 0 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
    have h : ¬ IsConflict A e := fun h => he (Finset.mem_filter.2 ⟨Finset.mem_univ e, h⟩)
    simp only [h, ↓reduceIte]
  rw [← h1]
  unfold cutW
  -- the two sums may use different decidability instances
  refine Finset.sum_congr (Finset.ext fun e => ?_) fun e he => ?_
  · exact ⟨fun h => Finset.mem_filter.2 (Finset.mem_filter.1 h), fun h => Finset.mem_filter.2 (Finset.mem_filter.1 h)⟩
  · have h : IsConflict A e := (Finset.mem_filter.1 he).2
    simp only [h, ↓reduceIte]

/-- The probability of an event is monotone in the event. -/
private theorem wordProb_le_of_subset {α : Type*} [Fintype α] {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ}
    {S S' : Set (Fin T → α)} (h : S ⊆ S') : wordProb π T S ≤ wordProb π T S' :=
  wordEx_mono hπ0 fun ω => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) ω

/-! ## Growth -/

private theorem wallSpeed_eq_coefP (q : ℕ) : wallSpeed q = 2 * coefP q - 1 := by
  have hne : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h : (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * ((q : ℝ) ^ 2 + 1) = (q : ℝ) ^ 2 := div_mul_cancel₀ _ hne
  unfold wallSpeed coefP
  rw [div_eq_iff hne]
  linear_combination (-2) * h

/-- One conflict edge multiplies the mean of `exp (- r |A|)` by at most `1 - r (wallSpeed q - r)`. -/
private theorem growth_factor (q : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    coefP q * Real.exp (-r) + (1 - coefP q) * Real.exp r ≤ 1 - r * (wallSpeed q - r) := by
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := r) (by rw [abs_of_nonneg hr0]; exact hr1))).2
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -r)
    (by rw [abs_neg, abs_of_nonneg hr0]; exact hr1))).2
  have h1' : Real.exp r ≤ 1 + r + r ^ 2 := by linarith only [h1]
  have h2' : Real.exp (-r) ≤ 1 - r + r ^ 2 := by
    have h3 : (-r) ^ 2 = r ^ 2 := by ring
    rw [h3] at h2
    linarith only [h2]
  calc coefP q * Real.exp (-r) + (1 - coefP q) * Real.exp r
      ≤ coefP q * (1 - r + r ^ 2) + (1 - coefP q) * (1 + r + r ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h2' (Coins.coefP_nonneg q))
          (mul_le_mul_of_nonneg_left h1' (Coins.one_sub_coefP_nonneg q))
    _ = 1 - r * (wallSpeed q - r) := by rw [wallSpeed_eq_coefP]; ring

/-- The mean of `exp (- r |A|)` after a gate at a conflict edge. -/
private theorem growth_conflict (q : ℕ) {r : ℝ} {A : Finset (Fin n)} {e : Edge n} (h : IsConflict A e) :
    coefP q * Real.exp (-(r * ((Coins.step A e true).card : ℝ))) +
        (1 - coefP q) * Real.exp (-(r * ((Coins.step A e false).card : ℝ))) =
      Real.exp (-(r * (A.card : ℝ))) * (coefP q * Real.exp (-r) + (1 - coefP q) * Real.exp r) := by
  obtain ⟨z, y, hz, hy, ht, hf, -⟩ := conflict_ends h
  have c1 : ((insert z A).card : ℝ) = (A.card : ℝ) + 1 := by
    rw [Finset.card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one]
  have c2 : ((A.erase y).card : ℝ) = (A.card : ℝ) - 1 := by
    have h1 : (A.erase y).card + 1 = A.card := Finset.card_erase_add_one hy
    have h2 : ((A.erase y).card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have e1 : Real.exp (-(r * ((A.card : ℝ) + 1))) = Real.exp (-(r * (A.card : ℝ))) * Real.exp (-r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-(r * ((A.card : ℝ) - 1))) = Real.exp (-(r * (A.card : ℝ))) * Real.exp r := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [ht, hf, c1, c2, e1, e2]
  ring

/-- The potential `exp (- r |A|)` with the multiplier `exp (r (wallSpeed q - r) cutW w A)`. -/
theorem growth_step (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (A : Finset (Fin n)) :
    Real.exp (r * (wallSpeed q - r) * cutW w A) * ∑ x, letterLaw q w x * Real.exp (-(r * (gateStep A x).card)) ≤
      Real.exp (-(r * A.card)) := by
  have _ := hq
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = r * (wallSpeed q - r) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(r * (A.card : ℝ))) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hsum : ∑ x, letterLaw q w x * Real.exp (-(r * ((gateStep A x).card : ℝ))) =
      ∑ e, w e * (coefP q * Real.exp (-(r * ((Coins.step A e true).card : ℝ))) +
        (1 - coefP q) * Real.exp (-(r * ((Coins.step A e false).card : ℝ)))) :=
    sum_letterLaw_mul q w A (fun B => Real.exp (-(r * (B.card : ℝ))))
  have hedge : ∀ e : Edge n, w e * (coefP q * Real.exp (-(r * ((Coins.step A e true).card : ℝ))) +
      (1 - coefP q) * Real.exp (-(r * ((Coins.step A e false).card : ℝ)))) ≤
      E * (w e - y * (if IsConflict A e then w e else 0)) := by
    intro e
    by_cases h : IsConflict A e
    · have hfac : coefP q * Real.exp (-r) + (1 - coefP q) * Real.exp r ≤ 1 - y := by
        rw [hy]
        exact growth_factor q hr0 hr1
      rw [growth_conflict q h, ← hE]
      simp only [h, ↓reduceIte]
      calc w e * (E * (coefP q * Real.exp (-r) + (1 - coefP q) * Real.exp r))
          ≤ w e * (E * (1 - y)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac hE0.le) (h0 e)
        _ = E * (w e - y * w e) := by ring
    · rw [Coins.step_of_not_conflict h, Coins.step_of_not_conflict h, ← hE]
      simp only [h, ↓reduceIte]
      apply le_of_eq
      ring
  have htot : ∑ x, letterLaw q w x * Real.exp (-(r * ((gateStep A x).card : ℝ))) ≤ E * (1 - y * cutW w A) := by
    rw [hsum]
    refine (Finset.sum_le_sum fun e _ => hedge e).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ← cutW_eq_sum w A]
  have hexp : 1 - y * cutW w A ≤ Real.exp (-(y * cutW w A)) := Real.one_sub_le_exp_neg _
  rw [← hy, ← hE]
  calc Real.exp (y * cutW w A) * ∑ x, letterLaw q w x * Real.exp (-(r * ((gateStep A x).card : ℝ)))
      ≤ Real.exp (y * cutW w A) * (E * Real.exp (-(y * cutW w A))) :=
        mul_le_mul_of_nonneg_left (htot.trans (mul_le_mul_of_nonneg_left hexp hE0.le)) (Real.exp_pos _).le
    _ = E * (Real.exp (y * cutW w A) * Real.exp (-(y * cutW w A))) := by ring
    _ = E := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem growth_event (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (X : ℝ) (T : ℕ) (A : Finset (Fin n)) :
    wordProb (letterLaw q w) T {ω | ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧
      ((path gateStep A ω b).card : ℝ) + X ≤ (wallSpeed q - r) * ∑ i ∈ Ico a b, cutW w (path gateStep A ω i) +
        (path gateStep A ω a).card} ≤ (T + 1) * Real.exp (-(r * X)) := by
  have key := wordProb_ratio_le gateStep (letterLaw_nonneg q h0) (sum_letterLaw q h1)
    (f := fun B : Finset (Fin n) => Real.exp (-(r * (B.card : ℝ))))
    (g := fun B : Finset (Fin n) => Real.exp (r * (wallSpeed q - r) * cutW w B))
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) (fun B => growth_step hq h0 h1 hr0.le hr1 B)
    (Real.exp_pos (r * X)) T A
  have hM : ((T : ℝ) + 1) * Real.exp (-(r * X)) = ((T : ℝ) + 1) / Real.exp (r * X) := by
    rw [Real.exp_neg, div_eq_mul_inv]
  rw [hM]
  refine le_trans (wordProb_le_of_subset (letterLaw_nonneg q h0) ?_) key
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨a, b, hab, hbT, h⟩ := hω
  refine ⟨a, b, hab, hbT, ?_⟩
  change Real.exp (r * X) * Real.exp (-(r * ((path gateStep A ω a).card : ℝ))) ≤
    (∏ i ∈ Ico a b, Real.exp (r * (wallSpeed q - r) * cutW w (path gateStep A ω i))) *
      Real.exp (-(r * ((path gateStep A ω b).card : ℝ)))
  rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 := mul_le_mul_of_nonneg_left h hr0.le
  linarith only [h2]

/-! ## Loss -/

/-- The mean of `s ^ |A ∩ D|` after a gate at a conflict edge of `A`, if `p s = 1 - p`: it at most doubles, and it does
not increase if the edge has both ends in `D` or none. -/
private theorem loss_conflict {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 < s) (hps : p * s = 1 - p)
    {A : Finset (Fin n)} {e : Edge n} (h : IsConflict A e) (D : Finset (Fin n)) :
    p * s ^ (Coins.step A e true ∩ D).card + (1 - p) * s ^ (Coins.step A e false ∩ D).card ≤
        2 * s ^ (A ∩ D).card ∧
      (¬ IsConflict D e → p * s ^ (Coins.step A e true ∩ D).card + (1 - p) * s ^ (Coins.step A e false ∩ D).card ≤
        s ^ (A ∩ D).card) := by
  obtain ⟨z, y, hz, hy, ht, hf, hzy⟩ := conflict_ends h
  have ht0 : 0 < s ^ (A ∩ D).card := pow_pos hs0 _
  have hpt : 0 ≤ p * s ^ (A ∩ D).card := mul_nonneg hp0 ht0.le
  have hqt : 0 ≤ (1 - p) * s ^ (A ∩ D).card := mul_nonneg (sub_nonneg.2 hp1) ht0.le
  -- the outcome in which `z` joins
  have T1 : z ∈ D → p * s ^ (insert z A ∩ D).card = (1 - p) * s ^ (A ∩ D).card := by
    intro hzD
    have hc : (insert z A ∩ D).card = (A ∩ D).card + 1 := by
      rw [Finset.insert_inter_of_mem hzD,
        Finset.card_insert_of_notMem fun h' => hz (Finset.mem_inter.1 h').1]
    rw [hc, pow_succ, ← hps]
    ring
  have T2 : z ∉ D → p * s ^ (insert z A ∩ D).card = p * s ^ (A ∩ D).card := by
    intro hzD
    rw [Finset.insert_inter_of_notMem hzD]
  -- the outcome in which `y` leaves
  have F1 : y ∈ D → (1 - p) * s ^ (A.erase y ∩ D).card = p * s ^ (A ∩ D).card := by
    intro hyD
    have hc : (A.erase y ∩ D).card + 1 = (A ∩ D).card := by
      rw [Finset.erase_inter]
      exact Finset.card_erase_add_one (Finset.mem_inter.2 ⟨hy, hyD⟩)
    rw [← hc, pow_succ, ← hps]
    ring
  have F2 : y ∉ D → (1 - p) * s ^ (A.erase y ∩ D).card = (1 - p) * s ^ (A ∩ D).card := by
    intro hyD
    rw [Finset.erase_inter, Finset.erase_eq_of_notMem fun h' => hyD (Finset.mem_inter.1 h').2]
  rw [ht, hf]
  by_cases hzD : z ∈ D
  · by_cases hyD : y ∈ D
    · rw [T1 hzD, F1 hyD]
      exact ⟨by linarith only [ht0], fun _ => by linarith only⟩
    · rw [T1 hzD, F2 hyD]
      exact ⟨by linarith only [hpt], fun hD => absurd ((hzy D hD).1 hzD) hyD⟩
  · by_cases hyD : y ∈ D
    · rw [T2 hzD, F1 hyD]
      exact ⟨by linarith only [hqt], fun hD => absurd ((hzy D hD).2 hyD) hzD⟩
    · rw [T2 hzD, F2 hyD]
      exact ⟨by linarith only [ht0], fun _ => by linarith only⟩

private theorem coefP_mul_inv_sq (hq : 2 ≤ q) : coefP q * (1 / (q : ℝ) ^ 2) = 1 - coefP q := by
  have hq0 : (0 : ℝ) < q := by
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith only [h2]
  have hQ : (q : ℝ) ^ 2 ≠ 0 := (pow_pos hq0 2).ne'
  have hne : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  unfold coefP
  rw [one_sub_div hne, add_sub_cancel_left, div_mul_div_comm, mul_one, mul_comm ((q : ℝ) ^ 2 + 1) ((q : ℝ) ^ 2),
    ← div_div, div_self hQ]

/-- The potential `q ^ (-2 |A ∩ D|)` with the multiplier `exp (- cutW w D)`. -/
theorem loss_step (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (D A : Finset (Fin n)) :
    Real.exp (-cutW w D) * ∑ x, letterLaw q w x * (1 / (q : ℝ) ^ 2) ^ (gateStep A x ∩ D).card ≤
      (1 / (q : ℝ) ^ 2) ^ (A ∩ D).card := by
  have hq0 : (0 : ℝ) < q := by
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith only [h2]
  have hps := coefP_mul_inv_sq hq
  have hs0 : 0 < 1 / (q : ℝ) ^ 2 := one_div_pos.2 (pow_pos hq0 2)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (q : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hs] at hps hs0 ⊢
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = s ^ (A ∩ D).card := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact pow_pos hs0 _
  have hsum : ∑ x, letterLaw q w x * s ^ (gateStep A x ∩ D).card =
      ∑ e, w e * (coefP q * s ^ (Coins.step A e true ∩ D).card +
        (1 - coefP q) * s ^ (Coins.step A e false ∩ D).card) :=
    sum_letterLaw_mul q w A (fun B => s ^ (B ∩ D).card)
  have hedge : ∀ e : Edge n, w e * (coefP q * s ^ (Coins.step A e true ∩ D).card +
      (1 - coefP q) * s ^ (Coins.step A e false ∩ D).card) ≤
      E * (w e + if IsConflict D e then w e else 0) := by
    intro e
    have hval : coefP q * s ^ (Coins.step A e true ∩ D).card + (1 - coefP q) * s ^ (Coins.step A e false ∩ D).card ≤
          2 * E ∧
        (¬ IsConflict D e → coefP q * s ^ (Coins.step A e true ∩ D).card +
          (1 - coefP q) * s ^ (Coins.step A e false ∩ D).card ≤ E) := by
      by_cases h : IsConflict A e
      · rw [hE]
        exact loss_conflict (Coins.coefP_nonneg q) (Coins.coefP_le_one q) hs0 hps h D
      · rw [Coins.step_of_not_conflict h, Coins.step_of_not_conflict h, ← hE]
        exact ⟨by linarith only [hE0], fun _ => by linarith only⟩
    by_cases hD : IsConflict D e
    · simp only [hD, ↓reduceIte]
      calc w e * (coefP q * s ^ (Coins.step A e true ∩ D).card +
            (1 - coefP q) * s ^ (Coins.step A e false ∩ D).card)
          ≤ w e * (2 * E) := mul_le_mul_of_nonneg_left hval.1 (h0 e)
        _ = E * (w e + w e) := by ring
    · simp only [hD, ↓reduceIte]
      calc w e * (coefP q * s ^ (Coins.step A e true ∩ D).card +
            (1 - coefP q) * s ^ (Coins.step A e false ∩ D).card)
          ≤ w e * E := mul_le_mul_of_nonneg_left (hval.2 hD) (h0 e)
        _ = E * (w e + 0) := by ring
  have htot : ∑ x, letterLaw q w x * s ^ (gateStep A x ∩ D).card ≤ E * (1 + cutW w D) := by
    rw [hsum]
    refine (Finset.sum_le_sum fun e _ => hedge e).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, h1, ← cutW_eq_sum w D]
  have hexp : 1 + cutW w D ≤ Real.exp (cutW w D) := by
    have h2 := Real.add_one_le_exp (cutW w D)
    linarith only [h2]
  rw [← hE]
  calc Real.exp (-cutW w D) * ∑ x, letterLaw q w x * s ^ (gateStep A x ∩ D).card
      ≤ Real.exp (-cutW w D) * (E * Real.exp (cutW w D)) :=
        mul_le_mul_of_nonneg_left (htot.trans (mul_le_mul_of_nonneg_left hexp hE0.le)) (Real.exp_pos _).le
    _ = E * (Real.exp (-cutW w D) * Real.exp (cutW w D)) := by ring
    _ = E := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- `q ^ (-2 m) ≤ exp (-m)`. -/
private theorem inv_sq_pow_le_exp (hq : 2 ≤ q) (m : ℕ) : (1 / (q : ℝ) ^ 2) ^ m ≤ Real.exp (-(m : ℝ)) := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [h2]
  have he : Real.exp 1 ≤ (q : ℝ) ^ 2 := by linarith only [Real.exp_one_lt_d9, h4]
  have h5 : 1 / (q : ℝ) ^ 2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) he
  have h6 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 := by positivity
  calc (1 / (q : ℝ) ^ 2) ^ m ≤ Real.exp (-1) ^ m := pow_le_pow_left₀ h6 h5 m
    _ = Real.exp (-(m : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

theorem loss_event (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (D : Finset (Fin n)) (X : ℝ) (T : ℕ)
    (A : Finset (Fin n)) :
    wordProb (letterLaw q w) T {ω | ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧ D ⊆ path gateStep A ω a ∧
      Disjoint D (path gateStep A ω b) ∧ X ≤ D.card - cutW w D * ((b : ℝ) - a)} ≤ (T + 1) * Real.exp (-X) := by
  have hq0 : (0 : ℝ) < q := by
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith only [h2]
  have hs0 : 0 < 1 / (q : ℝ) ^ 2 := one_div_pos.2 (pow_pos hq0 2)
  have key := wordProb_ratio_le gateStep (letterLaw_nonneg q h0) (sum_letterLaw q h1)
    (f := fun B : Finset (Fin n) => (1 / (q : ℝ) ^ 2) ^ (B ∩ D).card)
    (g := fun _ : Finset (Fin n) => Real.exp (-cutW w D))
    (fun _ => pow_pos hs0 _) (fun _ => Real.exp_pos _) (fun B => loss_step hq h0 h1 D B)
    (Real.exp_pos X) T A
  have hM : ((T : ℝ) + 1) * Real.exp (-X) = ((T : ℝ) + 1) / Real.exp X := by
    rw [Real.exp_neg, div_eq_mul_inv]
  rw [hM]
  refine le_trans (wordProb_le_of_subset (letterLaw_nonneg q h0) ?_) key
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨a, b, hab, hbT, hDa, hDb, h⟩ := hω
  refine ⟨a, b, hab, hbT, ?_⟩
  change Real.exp X * (1 / (q : ℝ) ^ 2) ^ (path gateStep A ω a ∩ D).card ≤
    (∏ _i ∈ Ico a b, Real.exp (-cutW w D)) * (1 / (q : ℝ) ^ 2) ^ (path gateStep A ω b ∩ D).card
  have ha : path gateStep A ω a ∩ D = D := Finset.inter_eq_right.2 hDa
  have hb : path gateStep A ω b ∩ D = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hDb.symm
  have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := Nat.cast_sub hab
  rw [ha, hb, Finset.card_empty, pow_zero, mul_one, Finset.prod_const, Nat.card_Ico, ← Real.exp_nat_mul, hba]
  calc Real.exp X * (1 / (q : ℝ) ^ 2) ^ D.card ≤ Real.exp X * Real.exp (-(D.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_sq_pow_le_exp hq D.card) (Real.exp_pos X).le
    _ = Real.exp (X + -(D.card : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (((b : ℝ) - a) * -cutW w D) := by
        refine Real.exp_le_exp.2 ?_
        linarith only [h]

end StrongDesign.SlowestGraph

end
