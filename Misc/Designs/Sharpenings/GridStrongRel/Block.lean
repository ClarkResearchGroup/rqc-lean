import Designs.Graphs.GridDBrick
import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.MatchingIsoperimetry
import Designs.TwoCopies.ConflictCounts.Conflicts
import Misc.Designs.Sharpenings.GridStrongRel.OneSite

/-!
# One block of periods of the grid brickwork: small sets carry the weight

The row sums of the two-copy process over `s` periods are bounded by the one-site probability `siteProb` of the same
`s` periods. A set of more than `β` sites whose complement also has more than `β` sites has many disjoint boundary gates
in every period, so each period in such a set costs the factor `eta q ^ m` with `m` as large as we like. Apart from the
first and the last `a` periods the weight therefore runs from a small set to a small set, up to complements, and there
`schedAct_small_le` applies.

## Main results

* `schedAct_period_le_of_large`: the factor `eta q ^ m` of one period at a large set.
* `rowLe_period`: every period has row sums at most `eta q`.
* `exists_fD_ge`: in dimension `D ≥ 2` the number `m` can be chosen as large as we like.
* `rowLe_block`: the row sums of `s` periods in terms of `siteProb q D σ L s`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridSharp

open BlockEquilibration
open WeakRelativeLower (gateAct schedAct schedAct_cons)
open StrongKDesign (siteProb)

variable {n L D : ℕ}

/-! ## Preliminaries -/

private theorem one_lt_cast_aux {q : ℕ} (hq : 2 ≤ q) : (1 : ℝ) < q := by
  exact_mod_cast (show 1 < q by omega)

private theorem nontriv_nonneg_aux (A : Finset (Fin n)) : 0 ≤ nontriv A := by
  unfold nontriv
  split_ifs
  · exact le_rfl
  · exact zero_le_one

private theorem nontriv_le_one_aux (A : Finset (Fin n)) : nontriv A ≤ 1 := by
  unfold nontriv
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem schedAct_nontriv_le_one_aux {q : ℝ} (hq : 1 < q) (S : List (Edge n)) (A : Finset (Fin n)) :
    schedAct q S nontriv A ≤ 1 := by
  have h := schedAct_le_minConf (F := nontriv) (c := 1) hq S zero_le_one nontriv_le_one_aux A
  rw [mul_one] at h
  exact h.trans (pow_le_one₀ (zero_lt_eta hq).le (eta_lt_one' hq).le)

private theorem schedAct_nontriv_trivial_aux (q : ℝ) (S : List (Edge n)) {A : Finset (Fin n)}
    (h : A = ∅ ∨ A = univ) : schedAct q S nontriv A = 0 := by
  rcases h with rfl | rfl
  · rw [schedAct_empty]
    simp [nontriv]
  · rw [schedAct_univ]
    simp [nontriv]

private theorem schedAct_comb_aux (q c : ℝ) (S : List (Edge n)) (F G : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    schedAct q S (fun B => F B + c * G B) A = schedAct q S F A + c * schedAct q S G A := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    simp only [schedAct_cons, gateAct, ih]
    ring

/-- A set is trivial, or it or its complement is small, or both are large. -/
private theorem trichotomy_aux (β : ℕ) (A : Finset (Fin n)) :
    (A = ∅ ∨ A = univ) ∨ ((A.Nonempty ∧ A.card ≤ β) ∨ (Aᶜ.Nonempty ∧ Aᶜ.card ≤ β)) ∨
      (¬ (A = ∅ ∨ A = univ) ∧ β < A.card ∧ β < n - A.card) := by
  by_cases h0 : A = ∅ ∨ A = univ
  · exact Or.inl h0
  · refine Or.inr ?_
    have h1 : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => h0 (Or.inl h)
    have h2 : Aᶜ.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => h0 (Or.inr ((Finset.compl_eq_empty_iff _).1 h))
    have hc : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
    by_cases h3 : A.card ≤ β
    · exact Or.inl (Or.inl ⟨h1, h3⟩)
    · by_cases h4 : Aᶜ.card ≤ β
      · exact Or.inl (Or.inr ⟨h2, h4⟩)
      · exact Or.inr ⟨h0, by omega, by omega⟩

/-! ## One period -/

private theorem periods_one_aux (σ : ℕ → Fin D × Fin 2) : periods L D σ 1 = GridDBrick.period L D σ 0 := by
  show brickwork L D (2 * D * 1) σ = GridDBrick.period L D σ 0
  rw [brickwork, GridDBrick.period, Nat.mul_one, Nat.mul_zero, List.range_eq_range']

private theorem le_minConf_aux (hD : 1 ≤ D) (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {β m : ℕ}
    (hm : (m : ℝ) ≤ GridD.fD D (β + 1)) {A : Finset (Fin (L ^ D))} (hA : β < A.card) (hA' : β < L ^ D - A.card) :
    m ≤ minConf (periods L D σ 1) A := by
  have hA0 : ¬ Absorbed A := by
    rintro (h | h)
    · rw [h, Finset.card_empty] at hA
      omega
    · rw [h, Finset.card_univ, Fintype.card_fin] at hA'
      omega
  obtain ⟨Mt, m1, m2, m3, m4⟩ :=
    GridD.matchingBound_gridD hD hL (GridDBrick.period L D σ 0) (GridDBrick.isGridDWindow_period hσ 0) A hA0
  have h1 := matching_le_wallCost (GridDBrick.period L D σ 0) A Mt m1 m2 m3
  have h2 : GridD.fD D (β + 1) ≤ GridD.fD D (min A.card (L ^ D - A.card)) :=
    (GridD.admissible_fD (L ^ D) hD).2 (β + 1) (min A.card (L ^ D - A.card)) (by omega) (by omega) (by omega)
  have h3 : (m : ℝ) ≤ (Mt.card : ℝ) := hm.trans (h2.trans m4)
  have h4 : m ≤ Mt.card := by exact_mod_cast h3
  unfold wallCost at h1
  rw [periods_one_aux]
  exact h4.trans (h1.trans (min_le_left _ _))

/-- One period at a set that is large and has a large complement: the factor `eta q ^ m`. -/
theorem schedAct_period_le_of_large {q : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) {β m : ℕ} (hm : (m : ℝ) ≤ GridD.fD D (β + 1)) {A : Finset (Fin (L ^ D))} (hA : β < A.card)
    (hA' : β < L ^ D - A.card) {F : Finset (Fin (L ^ D)) → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ B, F B ≤ c) :
    schedAct (q : ℝ) (periods L D σ 1) F A ≤ eta q ^ m * c := by
  have hq1 := one_lt_cast_aux hq
  refine (schedAct_le_minConf hq1 (periods L D σ 1) hc hF A).trans (mul_le_mul_of_nonneg_right ?_ hc)
  exact pow_le_pow_of_le_one (zero_lt_eta hq1).le (eta_lt_one' hq1).le (le_minConf_aux hD hL hσ hm hA hA')

/-- Every period has row sums at most `eta q`. -/
theorem rowLe_period {q : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) :
    RowLe (q : ℝ) (periods L D σ 1) (eta q) := by
  intro A
  have hm : ((1 : ℕ) : ℝ) ≤ GridD.fD D (0 + 1) := by
    unfold GridD.fD
    rw [Nat.cast_one]
    exact le_max_left _ _
  rcases trichotomy_aux 0 A with h | h | h
  · rw [schedAct_nontriv_trivial_aux _ _ h]
    exact (zero_lt_eta (one_lt_cast_aux hq)).le
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := Finset.card_pos.2 h1
      omega
    · have := Finset.card_pos.2 h1
      omega
  · have h3 := schedAct_period_le_of_large (F := nontriv) (c := 1) hq hD hL hσ hm h.2.1 h.2.2 zero_le_one
      nontriv_le_one_aux
    rwa [pow_one, mul_one] at h3

/-- In dimension at least two the boundary of large sets is large. -/
theorem exists_fD_ge (hD : 2 ≤ D) (m : ℕ) : ∃ β : ℕ, (m : ℝ) ≤ GridD.fD D (β + 1) := by
  have hc : 0 < 1 - (GridD.rD D)⁻¹ := GridD.one_sub_rD_inv_pos (by omega)
  obtain ⟨N, hN⟩ := exists_nat_ge ((m : ℝ) / (1 - (GridD.rD D)⁻¹))
  rw [div_le_iff₀ hc] at hN
  have h1 : ((N + 1 : ℕ) : ℝ) ≤ (((N + 1) ^ D + 1 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹) := by
    calc ((N + 1 : ℕ) : ℝ) = (((N + 1 : ℕ) : ℝ) ^ D) ^ ((D : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)).symm
      _ ≤ (((N + 1) ^ D + 1 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) (by push_cast; linarith) (by positivity)
  have h2 : (N : ℝ) + 1 ≤ (((N + 1) ^ D + 1 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹) :=
    (Nat.cast_succ N).symm.trans_le h1
  have h3 : (1 : ℝ) ≤ (((N + 1) ^ D + 1 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹) := by
    linarith only [h2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h4 : (((N + 1) ^ D + 1 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹) ≤
      ((((N + 1) ^ D + 1 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) := le_self_pow₀ h3 (by omega)
  have h5 : (N : ℝ) ≤ ((((N + 1) ^ D + 1 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) := by linarith only [h2, h4]
  refine ⟨(N + 1) ^ D, ?_⟩
  unfold GridD.fD
  refine le_trans ?_ (le_max_right _ _)
  rw [mul_comm (N : ℝ)] at hN
  exact hN.trans (mul_le_mul_of_nonneg_left h5 hc.le)

/-! ## Small sets and complements of small sets -/

/-- The indicator of the nonempty sets of at most `β` sites and of their complements. -/
private def smallWeight (β : ℕ) (A : Finset (Fin n)) : ℝ :=
  if (A.Nonempty ∧ A.card ≤ β) ∨ (Aᶜ.Nonempty ∧ Aᶜ.card ≤ β) then 1 else 0

private theorem smallWeight_nonneg (β : ℕ) (A : Finset (Fin n)) : 0 ≤ smallWeight β A := by
  unfold smallWeight
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem smallWeight_compl (β : ℕ) (A : Finset (Fin n)) : smallWeight β Aᶜ = smallWeight β A := by
  unfold smallWeight
  by_cases h : (A.Nonempty ∧ A.card ≤ β) ∨ (Aᶜ.Nonempty ∧ Aᶜ.card ≤ β)
  · have h' : (Aᶜ.Nonempty ∧ Aᶜ.card ≤ β) ∨ (Aᶜᶜ.Nonempty ∧ Aᶜᶜ.card ≤ β) := by
      rw [compl_compl]
      exact h.symm
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ ((Aᶜ.Nonempty ∧ Aᶜ.card ≤ β) ∨ (Aᶜᶜ.Nonempty ∧ Aᶜᶜ.card ≤ β)) := by
      rw [compl_compl]
      exact fun h2 => h h2.symm
    rw [ite_eq_right h, ite_eq_right h']

private theorem smallWeight_le {q : ℕ} (hq : 2 ≤ q) (β : ℕ) (E : Finset (Fin n)) :
    smallWeight β E ≤ (if E.Nonempty ∧ E.card ≤ β then (1 : ℝ) else 0) +
      (q : ℝ) ^ β / (q : ℝ) ^ n * (q : ℝ) ^ E.card := by
  have hq1 := one_lt_cast_aux hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  have hc : 0 ≤ (q : ℝ) ^ β / (q : ℝ) ^ n * (q : ℝ) ^ E.card :=
    mul_nonneg (div_nonneg (pow_pos hq0 _).le (pow_pos hq0 _).le) (pow_pos hq0 _).le
  unfold smallWeight
  by_cases h1 : E.Nonempty ∧ E.card ≤ β
  · have h2 : (E.Nonempty ∧ E.card ≤ β) ∨ (Eᶜ.Nonempty ∧ Eᶜ.card ≤ β) := Or.inl h1
    rw [ite_eq_left h1, ite_eq_left h2]
    linarith only [hc]
  · rw [ite_eq_right h1, zero_add]
    by_cases h2 : Eᶜ.Nonempty ∧ Eᶜ.card ≤ β
    · have hn : n ≤ β + E.card := by
        have h3 := h2.2
        rw [Finset.card_compl, Fintype.card_fin] at h3
        omega
      have h4 : (E.Nonempty ∧ E.card ≤ β) ∨ (Eᶜ.Nonempty ∧ Eᶜ.card ≤ β) := Or.inr h2
      rw [ite_eq_left h4, div_mul_eq_mul_div, ← pow_add, le_div_iff₀ (pow_pos hq0 n), one_mul]
      exact pow_le_pow_right₀ hq1.le hn
    · have h3 : ¬ ((E.Nonempty ∧ E.card ≤ β) ∨ (Eᶜ.Nonempty ∧ Eᶜ.card ≤ β)) := not_or.2 ⟨h1, h2⟩
      rw [ite_eq_right h3]
      exact hc

/-- From a small set, or the complement of one, to such sets: every circuit. -/
private theorem schedAct_smallWeight_le {q : ℕ} (hq : 2 ≤ q) (S : List (Edge n)) {m : ℝ}
    (hm : ∀ x, siteRow q S x ≤ m) {β : ℕ} {B : Finset (Fin n)}
    (hB : (B.Nonempty ∧ B.card ≤ β) ∨ (Bᶜ.Nonempty ∧ Bᶜ.card ≤ β)) :
    schedAct (q : ℝ) S (smallWeight β) B ≤
      2 ^ β * (q : ℝ) ^ (3 * β) * m + (q : ℝ) ^ (2 * β) / (q : ℝ) ^ n := by
  have hq1 := one_lt_cast_aux hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  have hn : 1 ≤ n := by
    rcases hB with ⟨⟨x, _⟩, _⟩ | ⟨⟨x, _⟩, _⟩ <;> exact (Nat.zero_le _).trans_lt x.2
  have key : ∀ C : Finset (Fin n), C.card ≤ β → schedAct (q : ℝ) S (smallWeight β) C ≤
      2 ^ β * (q : ℝ) ^ (3 * β) * m + (q : ℝ) ^ (2 * β) / (q : ℝ) ^ n := by
    intro C hC
    have h2 := (schedAct_mono hq1 S (smallWeight_le hq β) C).trans_eq
      (schedAct_comb_aux (q : ℝ) ((q : ℝ) ^ β / (q : ℝ) ^ n) S
        (fun E => if E.Nonempty ∧ E.card ≤ β then (1 : ℝ) else 0) (fun E => (q : ℝ) ^ E.card) C)
    rw [schedAct_pow_card hq1] at h2
    have h3 := schedAct_small_le hq hn S hm β hC
    have h4 : (q : ℝ) ^ β / (q : ℝ) ^ n * (q : ℝ) ^ C.card ≤ (q : ℝ) ^ (2 * β) / (q : ℝ) ^ n := by
      rw [div_mul_eq_mul_div, two_mul, pow_add]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1.le hC) (pow_pos hq0 _).le) (pow_pos hq0 _).le
    exact h2.trans (add_le_add h3 h4)
  rcases hB with hB | hB
  · exact key B hB.2
  · rw [← schedAct_compl_of (F := smallWeight β) (q : ℝ) S (smallWeight_compl β) B]
    exact key Bᶜ hB.2

/-! ## The one-site probability -/

private theorem suppKernel_nonneg_aux {q M : ℕ} (hq : 1 ≤ q) (S : Fin M → Edge n) (T T' : Finset (Fin n)) :
    0 ≤ suppKernel q S T T' := by
  have h := Graphical.markEx_mono (L := M) (F := fun _ => 0)
    (G := fun m => if Graphical.suppMap S m T = T' then (1 : ℝ) else 0) hq fun m => by
      show (0 : ℝ) ≤ if Graphical.suppMap S m T = T' then (1 : ℝ) else 0
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  rwa [Graphical.markEx_const, ← Graphical.suppKernel_apply] at h

private theorem siteProb_nonneg_aux {q : ℕ} (hq : 1 ≤ q) (σ : ℕ → Fin D × Fin 2) (t : ℕ) :
    0 ≤ siteProb q D σ L t := by
  unfold StrongKDesign.siteProb
  exact Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => suppKernel_nonneg_aux hq _ _ _

private theorem siteRow_le_siteProb_aux (q : ℕ) (σ : ℕ → Fin D × Fin 2) (t : ℕ) (x : Fin (L ^ D)) :
    siteRow q (periods L D σ t) x ≤ siteProb q D σ L t := by
  show siteRow q (periods L D σ t) x ≤ ⨆ x, siteRow q (periods L D σ t) x
  exact le_ciSup (f := fun x => siteRow q (periods L D σ t) x) (Finite.bddAbove_range _) x

/-! ## The two ends of the block -/

/-- One period, from any set: the weight passes through a small set or loses the factor `θ`. -/
private theorem schedAct_period_nontriv_le {q : ℝ} (hq : 1 < q) {σ : ℕ → Fin D × Fin 2} {β : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hbad : ∀ A : Finset (Fin (L ^ D)), β < A.card → β < L ^ D - A.card →
      ∀ (F : Finset (Fin (L ^ D)) → ℝ) (c : ℝ), 0 ≤ c → (∀ B, F B ≤ c) → schedAct q (periods L D σ 1) F A ≤ θ * c)
    (A : Finset (Fin (L ^ D))) :
    schedAct q (periods L D σ 1) nontriv A ≤ smallWeight β A + θ * nontriv A := by
  rcases trichotomy_aux β A with h | h | h
  · rw [schedAct_nontriv_trivial_aux _ _ h]
    exact add_nonneg (smallWeight_nonneg β A) (mul_nonneg hθ0 (nontriv_nonneg_aux A))
  · have h1 : smallWeight β A = 1 := by
      unfold smallWeight
      exact ite_eq_left h
    rw [h1]
    exact (schedAct_nontriv_le_one_aux hq _ A).trans
      (le_add_of_nonneg_right (mul_nonneg hθ0 (nontriv_nonneg_aux A)))
  · have h1 : nontriv A = 1 := by
      unfold nontriv
      exact ite_eq_right h.1
    rw [h1]
    exact (hbad A h.2.1 h.2.2 nontriv 1 zero_le_one nontriv_le_one_aux).trans
      (le_add_of_nonneg_left (smallWeight_nonneg β A))

/-- The end of the block: `r` further periods after `u` periods. -/
private theorem schedAct_nontriv_end {q : ℝ} (hq : 1 < q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {β : ℕ}
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hone : ∀ A : Finset (Fin (L ^ D)),
      schedAct q (periods L D σ 1) nontriv A ≤ smallWeight β A + θ * nontriv A)
    {X : ℝ} (hX : 0 ≤ X) (u : ℕ) (B : Finset (Fin (L ^ D))) (r : ℕ)
    (h : ∀ j, j < r → schedAct q (periods L D σ (u + j)) (smallWeight β) B ≤ X) :
    schedAct q (periods L D σ (u + r)) nontriv B ≤ r * X + θ ^ r := by
  induction r with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_add, pow_zero]
    exact schedAct_nontriv_le_one_aux hq _ B
  | succ r ih =>
    have h1 := ih fun j hj => h j (by omega)
    have h2 := h r (by omega)
    have h3 := (schedAct_mono hq (periods L D σ (u + r)) hone B).trans_eq
      (schedAct_comb_aux q θ (periods L D σ (u + r)) (smallWeight β) nontriv B)
    rw [show u + (r + 1) = u + r + 1 by omega, periods_add hσ, schedAct_append]
    refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_left h1 hθ0
    have h5 : θ * ((r : ℝ) * X) ≤ (r : ℝ) * X :=
      mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg r) hX) hθ1
    have h6 : θ * ((r : ℝ) * X + θ ^ r) = θ * ((r : ℝ) * X) + θ ^ (r + 1) := by ring
    have h7 : ((r + 1 : ℕ) : ℝ) * X = (r : ℝ) * X + X := by
      push_cast
      ring
    rw [h6] at h4
    rw [h7]
    linarith only [h2, h4, h5]

/-- The start of the block: from any set the weight reaches a small set within `r` periods or loses the factor `θ` in
each of them. -/
private theorem schedAct_nontriv_start {q : ℝ} (hq : 1 < q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {β : ℕ}
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hbad : ∀ A : Finset (Fin (L ^ D)), β < A.card → β < L ^ D - A.card →
      ∀ (F : Finset (Fin (L ^ D)) → ℝ) (c : ℝ), 0 ≤ c → (∀ B, F B ≤ c) → schedAct q (periods L D σ 1) F A ≤ θ * c)
    {K : ℝ} (hK : 0 ≤ K) (v r : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ r → ∀ B : Finset (Fin (L ^ D)),
      ((B.Nonempty ∧ B.card ≤ β) ∨ (Bᶜ.Nonempty ∧ Bᶜ.card ≤ β)) →
        schedAct q (periods L D σ (v + i)) nontriv B ≤ K) (A : Finset (Fin (L ^ D))) :
    schedAct q (periods L D σ (v + r)) nontriv A ≤ θ ^ r + K := by
  induction r generalizing A with
  | zero =>
    rw [pow_zero]
    exact (schedAct_nontriv_le_one_aux hq _ A).trans (le_add_of_nonneg_right hK)
  | succ r ih =>
    rcases trichotomy_aux β A with hA | hA | hA
    · rw [schedAct_nontriv_trivial_aux _ _ hA]
      exact add_nonneg (pow_nonneg hθ0 _) hK
    · exact (h (r + 1) (by omega) le_rfl A hA).trans (le_add_of_nonneg_left (pow_nonneg hθ0 _))
    · have h1 : ∀ B, schedAct q (periods L D σ (v + r)) nontriv B ≤ θ ^ r + K :=
        fun B => ih (fun i h1 h2 => h i h1 (by omega)) B
      rw [show v + (r + 1) = 1 + (v + r) by omega, periods_add hσ, schedAct_append]
      refine (hbad A hA.2.1 hA.2.2 _ _ (add_nonneg (pow_nonneg hθ0 r) hK) h1).trans ?_
      rw [pow_succ', mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_left hK hθ1)

/-! ## The block -/

/-- **The row sums of `s` periods.** Up to a factor exponential in the short time `a`, and up to the weight
`eta q ^ (m a)` of the paths that stay at large sets for `a` periods, they are at most the one-site probability of the
same `s` periods. -/
theorem rowLe_block {q : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {β m a s : ℕ} (hm : (m : ℝ) ≤ GridD.fD D (β + 1)) (_ha : 1 ≤ a) (has : 2 * a ≤ s) (_hβ : 2 * β < L ^ D) :
    RowLe (q : ℝ) (periods L D σ s) (2 * eta q ^ (m * a) + (a + 1) *
      (2 ^ β * (q : ℝ) ^ (3 * β) * ((q : ℝ) ^ 2 + 1) ^ (4 * D * a) * siteProb q D σ L s +
        (q : ℝ) ^ (2 * β) / (q : ℝ) ^ (L ^ D))) := by
  have hq1 := one_lt_cast_aux hq
  have hD1 : 1 ≤ D := by omega
  have hθ0 : 0 ≤ eta (q : ℝ) ^ m := pow_nonneg (zero_lt_eta hq1).le _
  have hθ1 : eta (q : ℝ) ^ m ≤ 1 := pow_le_one₀ (zero_lt_eta hq1).le (eta_lt_one' hq1).le
  have hbad : ∀ A : Finset (Fin (L ^ D)), β < A.card → β < L ^ D - A.card →
      ∀ (F : Finset (Fin (L ^ D)) → ℝ) (c : ℝ), 0 ≤ c → (∀ B, F B ≤ c) →
        schedAct (q : ℝ) (periods L D σ 1) F A ≤ eta (q : ℝ) ^ m * c :=
    fun A h1 h2 F c hc hF => schedAct_period_le_of_large hq hD1 hL hσ hm h1 h2 hc hF
  have hP : 0 ≤ siteProb q D σ L s := siteProb_nonneg_aux (by omega) σ s
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 ^ β * (q : ℝ) ^ (3 * β) * ((q : ℝ) ^ 2 + 1) ^ (4 * D * a) * siteProb q D σ L s +
      (q : ℝ) ^ (2 * β) / (q : ℝ) ^ (L ^ D) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact add_nonneg (mul_nonneg (by positivity) hP) (by positivity)
  have hgood : ∀ u, u ≤ s → s ≤ u + 2 * a → ∀ B : Finset (Fin (L ^ D)),
      ((B.Nonempty ∧ B.card ≤ β) ∨ (Bᶜ.Nonempty ∧ Bᶜ.card ≤ β)) →
        schedAct (q : ℝ) (periods L D σ u) (smallWeight β) B ≤ X := by
    intro u hu1 hu2 B hB
    refine (schedAct_smallWeight_le hq (periods L D σ u) (siteRow_le_siteProb_aux q σ u) hB).trans ?_
    rw [hX, mul_assoc (2 ^ β * (q : ℝ) ^ (3 * β))]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    have h2 := siteProb_le_mul hq (show 1 ≤ L by omega) hσ u (s - u)
    rw [show u + (s - u) = s by omega] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hP)
    refine pow_le_pow_right₀ (le_add_of_nonneg_left (sq_nonneg _)) ?_
    calc 2 * D * (s - u) ≤ 2 * D * (2 * a) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * D * a := by ring
  have hK : ∀ i, 1 ≤ i → i ≤ a → ∀ B : Finset (Fin (L ^ D)),
      ((B.Nonempty ∧ B.card ≤ β) ∨ (Bᶜ.Nonempty ∧ Bᶜ.card ≤ β)) →
        schedAct (q : ℝ) (periods L D σ (s - a + i)) nontriv B ≤ a * X + (eta (q : ℝ) ^ m) ^ a := by
    intro i h1 h2 B hB
    have h := schedAct_nontriv_end hq1 hσ hθ0 hθ1 (schedAct_period_nontriv_le hq1 hθ0 hbad) hX0 (s - 2 * a + i) B a
      fun j hj => hgood (s - 2 * a + i + j) (by omega) (by omega) B hB
    rwa [show s - 2 * a + i + a = s - a + i by omega] at h
  intro A
  have h := schedAct_nontriv_start hq1 hσ hθ0 hθ1 hbad
    (add_nonneg (mul_nonneg (Nat.cast_nonneg a) hX0) (pow_nonneg hθ0 a)) (s - a) a hK A
  rw [show s - a + a = s by omega] at h
  rw [← hX, pow_mul (eta (q : ℝ)) m a]
  linarith only [h, hX0]

end StrongDesign.GridSharp

end
