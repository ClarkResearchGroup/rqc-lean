import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Main
import Misc.Designs.Sharpenings.AnticoncentrationGeneral.GraphOrders
import Misc.Designs.Sharpenings.AnticoncentrationGeneral.LooseMinCut

/-!
# A constant times `E/c` random edges are a slice

`exists_sliceBound_edgeStep`: for a connected graph with `E` edges and at least `c` edges in every cut, `C E/c` random
edges satisfy the bound `SliceBound ζ δ ℒ`, with `ℒ` the random order of `exists_graph_orders`.

Let `g h B` be the mean of `exp (h cuts F B)`. One random edge multiplies `ζ^|A Δ B| g h B` by at most
`1 - a |∂B|/E`, `a = 1 - 2 u ζ exp (2h)` (`edgeStep_weight_le`). By convexity, `g h B ≤ exp (2 ε (exp 4 - 1) |∂B|/c)
g (h - ε) B` (`mean_exp_cuts_le`). For `ε` equal to a small constant times `c/E` the first factor pays for the second,
so that each edge lowers `h` by `ε` (`edgeStep_chargedWeight_le`). After `δ/ε` edges `h = 0`
(`iterate_chargedWeight_le`).
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

open StrongDesign StrongKDesign

variable {n : ℕ} {q : ℝ}

/-- An edge that separates `B` moves it to one of two sets, each of which differs from `B` at one site only. -/
private theorem exists_changed_sites (B : Finset (Fin n)) (e : Gate n) (he : ¬(e.fst ∈ B ↔ e.snd ∈ B)) :
    ∃ i i', (∀ j, j ≠ i → (j ∈ insert e.fst (insert e.snd B) ↔ j ∈ B)) ∧
      ∀ j, j ≠ i' → (j ∈ (B.erase e.fst).erase e.snd ↔ j ∈ B) := by
  by_cases h1 : e.fst ∈ B
  · have h2 : e.snd ∉ B := fun h2 => he (iff_of_true h1 h2)
    refine ⟨e.snd, e.fst, fun j hj => ?_, fun j hj => ?_⟩
    · simp only [mem_insert]
      constructor
      · rintro (h | h | h)
        · rw [h]
          exact h1
        · exact absurd h hj
        · exact h
      · exact fun h => Or.inr (Or.inr h)
    · simp only [mem_erase]
      constructor
      · exact fun h => h.2.2
      · exact fun h => ⟨fun h' => h2 (h' ▸ h), hj, h⟩
  · have h2 : e.snd ∈ B := by
      by_contra h2
      exact he (iff_of_false h1 h2)
    refine ⟨e.fst, e.snd, fun j hj => ?_, fun j hj => ?_⟩
    · simp only [mem_insert]
      constructor
      · rintro (h | h | h)
        · exact absurd h hj
        · rw [h]
          exact h2
        · exact h
      · exact fun h => Or.inr (Or.inr h)
    · simp only [mem_erase]
      constructor
      · exact fun h => h.2.2
      · exact fun h => ⟨hj, fun h' => h1 (h' ▸ h), h⟩

/-- An edge that separates `B` gives the factor `2 u ζ r`, if the weight `g` changes by at most the factor `r` when one
site changes. -/
private theorem setStep_weight_le (hq : 1 < q) {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {g : Finset (Fin n) → ℝ}
    (hg0 : ∀ D, 0 ≤ g D) (A B : Finset (Fin n))
    (hg : ∀ (D : Finset (Fin n)) (i : Fin n), (∀ j, j ≠ i → (j ∈ D ↔ j ∈ B)) → g D ≤ r * g B) (e : Gate n)
    (he : ¬(e.fst ∈ B ↔ e.snd ∈ B)) :
    setStep q e (fun D => if Transient D then ζ ^ (symmDiff A D).card * g D else 0) B ≤
      2 * moveRate q * ζ * r * (ζ ^ (symmDiff A B).card * g B) := by
  have hζ0 : 0 ≤ ζ := zero_le_one.trans hζ
  have hval : ∀ (D : Finset (Fin n)) (i : Fin n), (∀ j, j ≠ i → (j ∈ D ↔ j ∈ B)) →
      (if Transient D then ζ ^ (symmDiff A D).card * g D else 0) ≤ ζ * r * (ζ ^ (symmDiff A B).card * g B) := by
    intro D i hD
    have h1 : ζ ^ (symmDiff A D).card ≤ ζ * ζ ^ (symmDiff A B).card := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hζ (card_symmDiff_le_add_one A i hD)
    have h2 : 0 ≤ ζ * ζ ^ (symmDiff A B).card := mul_nonneg hζ0 (pow_nonneg hζ0 _)
    have h3 : ζ ^ (symmDiff A D).card * g D ≤ ζ * ζ ^ (symmDiff A B).card * (r * g B) :=
      mul_le_mul h1 (hg D i hD) (hg0 D) h2
    have h4 : ζ * ζ ^ (symmDiff A B).card * (r * g B) = ζ * r * (ζ ^ (symmDiff A B).card * g B) := by ring
    rw [h4] at h3
    by_cases hT : Transient D
    · rw [ite_eq_left hT]
      exact h3
    · rw [ite_eq_right hT]
      exact mul_nonneg (mul_nonneg hζ0 hr) (mul_nonneg (pow_nonneg hζ0 _) (hg0 B))
  obtain ⟨i, i', hi, hi'⟩ := exists_changed_sites B e he
  have h := mul_le_mul_of_nonneg_left (add_le_add (hval _ i hi) (hval _ i' hi')) (moveRate_pos hq).le
  unfold setStep
  rw [ite_eq_right he]
  refine h.trans (le_of_eq ?_)
  ring

/-- The mean of `exp (h cuts)` changes by at most the factor `exp (2h)` when one site changes. -/
private theorem mean_exp_cuts_change_le {h : ℝ} (hh : 0 ≤ h) {ℒ : ListLaw (Fin n)} (hℒ : ∀ l, IsOrder (ℒ.list l))
    {B D : Finset (Fin n)} (i : Fin n) (hD : ∀ j, j ≠ i → (j ∈ D ↔ j ∈ B)) :
    ℒ.mean (fun F => Real.exp (h * (cuts F D : ℝ))) ≤
      Real.exp (2 * h) * ℒ.mean fun F => Real.exp (h * (cuts F B : ℝ)) := by
  have hcard : (symmDiff B D).card ≤ 1 := by
    have h1 := card_symmDiff_le_add_one B i hD
    rw [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty] at h1
    exact h1
  have hpt : ∀ l, Real.exp (h * (cuts (ℒ.list l) D : ℝ)) ≤
      Real.exp (2 * h) * Real.exp (h * (cuts (ℒ.list l) B : ℝ)) := by
    intro l
    have h1 : cuts (ℒ.list l) D ≤ cuts (ℒ.list l) B + 2 := by
      have h2 := cuts_le_add_symmDiff (hℒ l).1 B D
      omega
    have h3 : (cuts (ℒ.list l) D : ℝ) ≤ (cuts (ℒ.list l) B : ℝ) + 2 := by exact_mod_cast h1
    have h4 := mul_le_mul_of_nonneg_left h3 hh
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 (h4.trans (le_of_eq ?_))
    ring
  have h1 : ∑ l, ℒ.p l * Real.exp (h * (cuts (ℒ.list l) D : ℝ)) ≤
      ∑ l, ℒ.p l * (Real.exp (2 * h) * Real.exp (h * (cuts (ℒ.list l) B : ℝ))) :=
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hpt l) (ℒ.nonneg l)
  have h2 : ∑ l, ℒ.p l * (Real.exp (2 * h) * Real.exp (h * (cuts (ℒ.list l) B : ℝ))) =
      Real.exp (2 * h) * ∑ l, ℒ.p l * Real.exp (h * (cuts (ℒ.list l) B : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  exact h1.trans (le_of_eq h2)

/-- **One random edge.** -/
theorem edgeStep_weight_le (hq : 1 < q) {ζ h : ℝ} (hζ : 1 ≤ ζ) (hh : 0 ≤ h)
    (ha : 2 * moveRate q * ζ * Real.exp (2 * h) ≤ 1) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G)
    {ℒ : ListLaw (Fin n)} (hℒ : ∀ l, IsOrder (ℒ.list l)) (A B : Finset (Fin n)) (hB : Transient B) :
    edgeStep q (reW G) (fun D => if Transient D then
        ζ ^ (symmDiff A D).card * ℒ.mean (fun F => Real.exp (h * (cuts F D : ℝ))) else 0) B ≤
      Real.exp (-((1 - 2 * moveRate q * ζ * Real.exp (2 * h)) * ((SetChain.bd G B).card : ℝ) / reE G)) *
        (ζ ^ (symmDiff A B).card * ℒ.mean fun F => Real.exp (h * (cuts F B : ℝ))) := by
  have _ := ha
  obtain ⟨g, hg⟩ : ∃ g : Finset (Fin n) → ℝ, g = fun D => ℒ.mean fun F => Real.exp (h * (cuts F D : ℝ)) := ⟨_, rfl⟩
  have hgD : ∀ D, ℒ.mean (fun F => Real.exp (h * (cuts F D : ℝ))) = g D := fun D => (congrFun hg D).symm
  have hg0 : ∀ D, 0 ≤ g D := by
    intro D
    rw [← hgD D]
    exact ℒ.mean_nonneg fun _ => (Real.exp_pos _).le
  have hgr : ∀ (D : Finset (Fin n)) (i : Fin n), (∀ j, j ≠ i → (j ∈ D ↔ j ∈ B)) →
      g D ≤ Real.exp (2 * h) * g B := by
    intro D i hD
    rw [← hgD D, ← hgD B]
    exact mean_exp_cuts_change_le hh hℒ i hD
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ζ ^ (symmDiff A B).card * g B := ⟨_, rfl⟩
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : ℝ, ϖ = 2 * moveRate q * ζ * Real.exp (2 * h) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hζ) _) (hg0 B)
  have hstart : (fun D => if Transient D then ζ ^ (symmDiff A D).card * g D else 0) B ≤ Y := by
    rw [hY]
    exact le_of_eq (ite_eq_left hB)
  have hsep : ∀ e : Gate n, ¬(e.fst ∈ B ↔ e.snd ∈ B) →
      setStep q e (fun D => if Transient D then ζ ^ (symmDiff A D).card * g D else 0) B ≤ ϖ * Y := by
    intro e he
    rw [hY, hϖ]
    exact setStep_weight_le hq hζ (Real.exp_pos _).le hg0 A B hgr e he
  have h1 := edgeStep_le_sub_cut (f := fun D => if Transient D then ζ ^ (symmDiff A D).card * g D else 0) (A := B)
    (reW_nonneg G) (sum_reW hE) hstart hsep
  have h2 : cutW (reW G) B = ((SetChain.bd G B).card : ℝ) / (reE G : ℝ) := cutW_reW G B
  rw [h2] at h1
  have main : edgeStep q (reW G) (fun D => if Transient D then ζ ^ (symmDiff A D).card * g D else 0) B ≤
      Real.exp (-((1 - ϖ) * ((SetChain.bd G B).card : ℝ) / reE G)) * Y := by
    calc edgeStep q (reW G) (fun D => if Transient D then ζ ^ (symmDiff A D).card * g D else 0) B
        ≤ Y - ((SetChain.bd G B).card : ℝ) / (reE G : ℝ) * ((1 - ϖ) * Y) := h1
      _ = (-((1 - ϖ) * ((SetChain.bd G B).card : ℝ) / reE G) + 1) * Y := by ring
      _ ≤ Real.exp (-((1 - ϖ) * ((SetChain.bd G B).card : ℝ) / reE G)) * Y :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hY0
  rw [hϖ, hY, hg] at main
  exact main

/-- The exponential function is convex: the chord from `0` to `y`. -/
private theorem exp_mul_le_chord {ε y : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Real.exp (ε * y) ≤ (1 - ε) + ε * Real.exp y := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (ε * y) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact (Real.exp_pos _).le
  have e1 : X * Real.exp (y - ε * y) = Real.exp y := by
    rw [hX, ← Real.exp_add]
    congr 1
    ring
  have e2 : X * Real.exp (-(ε * y)) = 1 := by
    rw [hX, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have a1 : X * (y - ε * y + 1) ≤ Real.exp y :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - ε * y)) hX0).trans (le_of_eq e1)
  have a2 : X * (-(ε * y) + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(ε * y))) hX0).trans (le_of_eq e2)
  rw [← hX]
  calc X = (1 - ε) * (X * (-(ε * y) + 1)) + ε * (X * (y - ε * y + 1)) := by ring
    _ ≤ (1 - ε) * 1 + ε * Real.exp y :=
      add_le_add (mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 h1)) (mul_le_mul_of_nonneg_left a1 h0)
    _ = (1 - ε) + ε * Real.exp y := by rw [mul_one]

/-- The chord bound for `exp (h x)`, normalized at `exp m`. -/
private theorem exp_mul_le_mix {h ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (m x : ℝ) :
    Real.exp (h * x) ≤ Real.exp (ε * m) *
      ((1 - ε) * Real.exp ((h - ε) * x) + ε * Real.exp (-m) * Real.exp ((h - ε + 1) * x)) := by
  have e1 : Real.exp (h * x) = Real.exp (ε * m) * Real.exp ((h - ε) * x) * Real.exp (ε * (x - m)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-m) * Real.exp ((h - ε + 1) * x) = Real.exp ((h - ε) * x) * Real.exp (x - m) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 : 0 ≤ Real.exp (ε * m) * Real.exp ((h - ε) * x) := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have h3 := mul_le_mul_of_nonneg_left (exp_mul_le_chord (y := x - m) h0 h1) h2
  rw [e1]
  refine h3.trans (le_of_eq ?_)
  calc Real.exp (ε * m) * Real.exp ((h - ε) * x) * ((1 - ε) + ε * Real.exp (x - m))
      = Real.exp (ε * m) * ((1 - ε) * Real.exp ((h - ε) * x) +
          ε * (Real.exp ((h - ε) * x) * Real.exp (x - m))) := by ring
    _ = Real.exp (ε * m) * ((1 - ε) * Real.exp ((h - ε) * x) +
          ε * (Real.exp (-m) * Real.exp ((h - ε + 1) * x))) := by rw [e2]
    _ = Real.exp (ε * m) * ((1 - ε) * Real.exp ((h - ε) * x) +
          ε * Real.exp (-m) * Real.exp ((h - ε + 1) * x)) := by rw [mul_assoc ε]

/-- The mean of a linear combination. -/
private theorem mean_mix (ℒ : ListLaw (Fin n)) (a b c : ℝ) (f g : List (Fin n) → ℝ) :
    ℒ.mean (fun F => a * (b * f F + c * g F)) = a * (b * ℒ.mean f + c * ℒ.mean g) := by
  show ∑ l, ℒ.p l * (a * (b * f (ℒ.list l) + c * g (ℒ.list l))) =
    a * (b * ∑ l, ℒ.p l * f (ℒ.list l) + c * ∑ l, ℒ.p l * g (ℒ.list l))
  have h1 : b * ∑ l, ℒ.p l * f (ℒ.list l) = ∑ l, b * (ℒ.p l * f (ℒ.list l)) := Finset.mul_sum _ _ _
  have h2 : c * ∑ l, ℒ.p l * g (ℒ.list l) = ∑ l, c * (ℒ.p l * g (ℒ.list l)) := Finset.mul_sum _ _ _
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Lowering the exponent.** `D` stands for `|∂B|/c`. -/
theorem mean_exp_cuts_le {ℒ : ListLaw (Fin n)} {B : Finset (Fin n)} {D : ℝ} (hD : 0 ≤ D)
    (hℒ : ∀ h : ℝ, 0 ≤ h → ℒ.mean (fun F => Real.exp (h * (cuts F B : ℝ))) ≤
      Real.exp ((Real.exp (2 * h) - 1) * (2 * D))) {h ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεh : ε ≤ h) (hh : h ≤ 1) :
    ℒ.mean (fun F => Real.exp (h * (cuts F B : ℝ))) ≤
      Real.exp (2 * ε * (Real.exp 4 - 1) * D) * ℒ.mean fun F => Real.exp ((h - ε) * (cuts F B : ℝ)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (Real.exp 4 - 1) * (2 * D) := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℝ, g₀ = ℒ.mean fun F => Real.exp ((h - ε) * (cuts F B : ℝ)) := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ℝ, g₁ = ℒ.mean fun F => Real.exp ((h - ε + 1) * (cuts F B : ℝ)) := ⟨_, rfl⟩
  have hεm : 2 * ε * (Real.exp 4 - 1) * D = ε * m := by
    rw [hm]
    ring
  -- the mean at the smaller exponent is at least one
  have h1 : 1 ≤ g₀ := by
    have h2 : ℒ.mean (fun _ => (1 : ℝ)) ≤ ℒ.mean fun F => Real.exp ((h - ε) * (cuts F B : ℝ)) :=
      ℒ.mean_mono fun l => Real.one_le_exp (mul_nonneg (sub_nonneg.2 hεh) (Nat.cast_nonneg _))
    rw [ℒ.mean_const, ← hg₀] at h2
    exact h2
  -- the mean at the larger exponent is at most `exp m`
  have h3 : g₁ ≤ Real.exp m := by
    have h4 : 0 ≤ h - ε + 1 := by linarith only [hεh]
    have h5 : 2 * (h - ε + 1) ≤ 4 := by linarith only [hh, hε0]
    have h6 : Real.exp (2 * (h - ε + 1)) - 1 ≤ Real.exp 4 - 1 := sub_le_sub_right (Real.exp_le_exp.2 h5) 1
    have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg zero_le_two hD)
    rw [hg₁, hm]
    exact (hℒ (h - ε + 1) h4).trans (Real.exp_le_exp.2 h7)
  have h4 : Real.exp (-m) * g₁ ≤ 1 := by
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-m)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h5
    exact h5
  -- the chord bound, averaged
  have h5 : ℒ.mean (fun F => Real.exp (h * (cuts F B : ℝ))) ≤
      Real.exp (ε * m) * ((1 - ε) * g₀ + ε * Real.exp (-m) * g₁) := by
    have h6 : ℒ.mean (fun F => Real.exp (h * (cuts F B : ℝ))) ≤ ℒ.mean fun F => Real.exp (ε * m) *
        ((1 - ε) * Real.exp ((h - ε) * (cuts F B : ℝ)) +
          ε * Real.exp (-m) * Real.exp ((h - ε + 1) * (cuts F B : ℝ))) :=
      ℒ.mean_mono fun l => exp_mul_le_mix hε0 hε1 m (cuts (ℒ.list l) B : ℝ)
    have h7 := mean_mix ℒ (Real.exp (ε * m)) (1 - ε) (ε * Real.exp (-m))
      (fun F => Real.exp ((h - ε) * (cuts F B : ℝ))) fun F => Real.exp ((h - ε + 1) * (cuts F B : ℝ))
    rw [hg₀, hg₁]
    exact h6.trans (le_of_eq h7)
  have h8 : (1 - ε) * g₀ + ε * Real.exp (-m) * g₁ ≤ g₀ := by
    have h9 : ε * (Real.exp (-m) * g₁) ≤ ε * g₀ := mul_le_mul_of_nonneg_left (h4.trans h1) hε0
    have h10 : (1 - ε) * g₀ + ε * Real.exp (-m) * g₁ = g₀ - ε * g₀ + ε * (Real.exp (-m) * g₁) := by ring
    rw [h10]
    linarith only [h9]
  rw [hεm, ← hg₀]
  exact h5.trans (mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le)

/-- The mean of `exp (h cuts)` at `B`, with a charge `ζ` for every site at which `B` differs from `A`, on transient
sets. -/
private def chargedWeight (ζ h : ℝ) (ℒ : ListLaw (Fin n)) (A B : Finset (Fin n)) : ℝ :=
  if Transient B then ζ ^ (symmDiff A B).card * ℒ.mean (fun F => Real.exp (h * (cuts F B : ℝ))) else 0

private theorem chargedWeight_of {ζ h : ℝ} {ℒ : ListLaw (Fin n)} {A B : Finset (Fin n)} (hB : Transient B) :
    chargedWeight ζ h ℒ A B = ζ ^ (symmDiff A B).card * ℒ.mean fun F => Real.exp (h * (cuts F B : ℝ)) :=
  ite_eq_left hB

private theorem chargedWeight_of_not {ζ h : ℝ} {ℒ : ListLaw (Fin n)} {A B : Finset (Fin n)} (hB : ¬Transient B) :
    chargedWeight ζ h ℒ A B = 0 := ite_eq_right hB

/-- **One random edge lowers the exponent by `ε`**, if `ε` is at most a constant times `c/E`. -/
private theorem edgeStep_chargedWeight_le (hq : 1 < q) {ζ h ε a c : ℝ} (hζ : 1 ≤ ζ)
    (ha : a ≤ 1 - 2 * moveRate q * ζ * Real.exp (2 * h)) (ha0 : 0 ≤ a) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : 0 < reE G) {ℒ : ListLaw (Fin n)} (hℒ : ∀ l, IsOrder (ℒ.list l)) (hc : 0 ≤ c)
    (hmean : ∀ (B : Finset (Fin n)) (h : ℝ), 0 ≤ h → ℒ.mean (fun F => Real.exp (h * (cuts F B : ℝ))) ≤
      Real.exp ((Real.exp (2 * h) - 1) * (2 * (((SetChain.bd G B).card : ℝ) / c))))
    (hε0 : 0 ≤ ε) (hεh : ε ≤ h) (hh : h ≤ 1)
    (hε : ∀ d : ℝ, 0 ≤ d → 2 * ε * (Real.exp 4 - 1) * (d / c) ≤ a * d / reE G) (A B : Finset (Fin n)) :
    edgeStep q (reW G) (chargedWeight ζ h ℒ A) B ≤ chargedWeight ζ (h - ε) ℒ A B := by
  by_cases hB : Transient B
  · obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((SetChain.bd G B).card : ℝ) := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := by
      rw [hd]
      exact Nat.cast_nonneg _
    have hh0 : 0 ≤ h := hε0.trans hεh
    have h1 : edgeStep q (reW G) (chargedWeight ζ h ℒ A) B ≤
        Real.exp (-((1 - 2 * moveRate q * ζ * Real.exp (2 * h)) * ((SetChain.bd G B).card : ℝ) / reE G)) *
          (ζ ^ (symmDiff A B).card * ℒ.mean fun F => Real.exp (h * (cuts F B : ℝ))) :=
      edgeStep_weight_le hq hζ hh0 (by linarith only [ha, ha0]) G hE hℒ A B hB
    have h2 := mean_exp_cuts_le (div_nonneg (Nat.cast_nonneg (SetChain.bd G B).card) hc) (hmean B) hε0
      (hεh.trans hh) hεh hh
    rw [← hd] at h1 h2
    rw [chargedWeight_of hB]
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ζ ^ (symmDiff A B).card := ⟨_, rfl⟩
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℝ, g₀ = ℒ.mean fun F => Real.exp ((h - ε) * (cuts F B : ℝ)) := ⟨_, rfl⟩
    have hZ0 : 0 ≤ Z := by
      rw [hZ]
      exact pow_nonneg (zero_le_one.trans hζ) _
    have hg₀0 : 0 ≤ g₀ := by
      rw [hg₀]
      exact ℒ.mean_nonneg fun _ => (Real.exp_pos _).le
    rw [← hg₀] at h2 ⊢
    rw [← hZ] at h1 ⊢
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 - 2 * moveRate q * ζ * Real.exp (2 * h)) * d / reE G := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * ε * (Real.exp 4 - 1) * (d / c) := ⟨_, rfl⟩
    have hyx : y ≤ x := by
      rw [hy, hx]
      exact (hε d hd0).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hd0) (Nat.cast_nonneg _))
    rw [← hx] at h1
    rw [← hy] at h2
    have h3 : Real.exp (-x) * Real.exp y ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by linarith only [hyx])
    refine h1.trans ?_
    calc Real.exp (-x) * (Z * ℒ.mean fun F => Real.exp (h * (cuts F B : ℝ)))
        ≤ Real.exp (-x) * (Z * (Real.exp y * g₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hZ0) (Real.exp_pos _).le
      _ = Real.exp (-x) * Real.exp y * (Z * g₀) := by ring
      _ ≤ 1 * (Z * g₀) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hZ0 hg₀0)
      _ = Z * g₀ := one_mul _
  · have h1 : edgeStep q (reW G) (chargedWeight ζ h ℒ A) B = chargedWeight ζ h ℒ A B :=
      RandomEdges.MainProof.edgeStep_of_not_transient (sum_reW hE) _ hB
    exact le_of_eq (h1.trans ((chargedWeight_of_not hB).trans (chargedWeight_of_not hB).symm))

/-- After `t` steps, each of which can lower the exponent by any amount up to `ε`, an exponent `h ≤ t ε` is gone. -/
private theorem iterate_chargedWeight_le {ζ δ ε : ℝ} (hε : 0 ≤ ε) {ℒ : ListLaw (Fin n)} {A : Finset (Fin n)}
    {T : CoeffMap n} (hT : Monotone T)
    (hstep : ∀ h ε' : ℝ, 0 ≤ ε' → ε' ≤ ε → ε' ≤ h → h ≤ δ →
      ∀ B, T (chargedWeight ζ h ℒ A) B ≤ chargedWeight ζ (h - ε') ℒ A B) (t : ℕ) :
    ∀ h : ℝ, 0 ≤ h → h ≤ δ → h ≤ t * ε → ∀ B, T^[t] (chargedWeight ζ h ℒ A) B ≤ chargedWeight ζ 0 ℒ A B := by
  induction t with
  | zero =>
    intro h h0 _ h1 B
    rw [Nat.cast_zero, zero_mul] at h1
    have h2 : h = 0 := le_antisymm h1 h0
    rw [h2]
    exact le_of_eq rfl
  | succ t ih =>
    intro h h0 hδ h1 B
    have e1 : ((t + 1 : ℕ) : ℝ) * ε = t * ε + ε := by
      push_cast
      ring
    rw [e1] at h1
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε h := ⟨_, rfl⟩
    have h2 : 0 ≤ ε' := by
      rw [hε']
      exact le_min hε h0
    have h3 : ε' ≤ ε := by
      rw [hε']
      exact min_le_left _ _
    have h4 : ε' ≤ h := by
      rw [hε']
      exact min_le_right _ _
    have h5 : h - ε' ≤ t * ε := by
      rcases le_total ε h with h6 | h6
      · have h7 : ε' = ε := hε'.trans (min_eq_left h6)
        rw [h7]
        linarith only [h1]
      · have h7 : ε' = h := hε'.trans (min_eq_right h6)
        rw [h7, sub_self]
        exact mul_nonneg (Nat.cast_nonneg t) hε
    have h7 : T (chargedWeight ζ h ℒ A) ≤ chargedWeight ζ (h - ε') ℒ A := fun D => hstep h ε' h2 h3 h4 hδ D
    have h8 : T^[t] (T (chargedWeight ζ h ℒ A)) B ≤ T^[t] (chargedWeight ζ (h - ε') ℒ A) B := hT.iterate t h7 B
    have h9 := ih (h - ε') (sub_nonneg.2 h4) (by linarith only [h2, hδ]) h5 B
    have e2 : T^[t + 1] (chargedWeight ζ h ℒ A) B = T^[t] (T (chargedWeight ζ h ℒ A)) B := rfl
    rw [e2]
    exact h8.trans h9

/-- Random edges act linearly on coefficients. -/
private theorem iterate_edgeStep_smul (w : Edge n → ℝ) (t : ℕ) :
    ∀ (r : ℝ) (f : Finset (Fin n) → ℝ), (edgeStep q w)^[t] (r • f) = r • (edgeStep q w)^[t] f := by
  induction t with
  | zero => exact fun _ _ => rfl
  | succ t ih =>
    intro r f
    have e1 : (edgeStep q w)^[t + 1] (r • f) = (edgeStep q w)^[t] (edgeStep q w (r • f)) := rfl
    have e2 : (edgeStep q w)^[t + 1] f = (edgeStep q w)^[t] (edgeStep q w f) := rfl
    rw [e1, e2, RandomEdges.MainProof.edgeStep_smul, ih]

/-- **`C E/c` random edges are a slice.** -/
theorem exists_sliceBound_edgeStep (hq : 1 < q) {ζ δ : ℝ} (hζ : 1 ≤ ζ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : 2 * moveRate q * ζ * Real.exp (4 * δ) < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n c : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → G.Connected → 1 ≤ c →
      G.IsEdgeConnected c → ∃ ℒ : ListLaw (Fin n), ∀ t : ℕ, C * ((reE G : ℝ) / c) ≤ t →
        SliceBound ζ δ ℒ ((edgeStep q (reW G))^[t]) := by
  have hu : 0 ≤ 2 * moveRate q * ζ :=
    mul_nonneg (mul_nonneg zero_le_two (moveRate_pos hq).le) (zero_le_one.trans hζ)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - 2 * moveRate q * ζ * Real.exp (4 * δ) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact sub_pos.2 h
  have ha1 : a ≤ 1 := by
    rw [ha]
    exact sub_le_self 1 (mul_nonneg hu (Real.exp_pos _).le)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * (Real.exp 4 - 1) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    have h1 := Real.add_one_le_exp (4 : ℝ)
    rw [hκ]
    linarith only [h1]
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  refine ⟨κ / a, (one_le_div ha0).2 (ha1.trans hκ1), ?_⟩
  intro n c G _ hn hG hc1 hc
  have hE : 0 < reE G := reE_pos hn hG
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  obtain ⟨ℒ, hℒ, hmean⟩ := exists_graph_orders hn hG hc1 hc
  refine ⟨ℒ, fun t ht => ?_⟩
  have hw1 : ∑ e, reW G e = 1 := sum_reW hE
  -- one edge can lower the exponent by any amount up to `ε`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = a * c * κ⁻¹ * (reE G : ℝ)⁻¹ := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hε]
    exact mul_nonneg (mul_nonneg (mul_nonneg ha0.le hc0.le) (inv_nonneg.2 hκ0.le)) (inv_nonneg.2 hE0.le)
  have hpay : ∀ d : ℝ, κ * ε * (d / c) = a * d / reE G := by
    intro d
    calc κ * ε * (d / c) = (κ * κ⁻¹) * ((c : ℝ) * (c : ℝ)⁻¹) * (a * d / reE G) := by
          rw [hε]
          ring
      _ = a * d / reE G := by rw [mul_inv_cancel₀ hκ0.ne', mul_inv_cancel₀ hc0.ne', one_mul, one_mul]
  have htε : δ ≤ t * ε := by
    have h1 := mul_le_mul_of_nonneg_right ht hε0
    have h2 : κ / a * ((reE G : ℝ) / c) * ε = 1 := by
      calc κ / a * ((reE G : ℝ) / c) * ε =
          (κ * κ⁻¹) * (a * a⁻¹) * ((c : ℝ) * (c : ℝ)⁻¹) * ((reE G : ℝ) * (reE G : ℝ)⁻¹) := by
            rw [hε]
            ring
        _ = 1 := by
            rw [mul_inv_cancel₀ hκ0.ne', mul_inv_cancel₀ ha0.ne', mul_inv_cancel₀ hc0.ne', mul_inv_cancel₀ hE0.ne',
              one_mul, one_mul, one_mul]
    rw [h2] at h1
    exact hδ1.trans h1
  have hmean' : ∀ (B : Finset (Fin n)) (h : ℝ), 0 ≤ h → ℒ.mean (fun F => Real.exp (h * (cuts F B : ℝ))) ≤
      Real.exp ((Real.exp (2 * h) - 1) * (2 * (((SetChain.bd G B).card : ℝ) / c))) := by
    intro B h' h0
    have h1 := hmean B h' h0
    rw [mul_div_assoc] at h1
    exact h1
  have hstep : ∀ (A : Finset (Fin n)) (h ε' : ℝ), 0 ≤ ε' → ε' ≤ ε → ε' ≤ h → h ≤ δ →
      ∀ B, edgeStep q (reW G) (chargedWeight ζ h ℒ A) B ≤ chargedWeight ζ (h - ε') ℒ A B := by
    intro A h' ε' h0 h1 h2 h3 B
    refine edgeStep_chargedWeight_le hq hζ ?_ ha0.le G hE hℒ hc0.le hmean' h0 h2 (h3.trans hδ1) (fun d hd => ?_) A B
    · have h4 : Real.exp (2 * h') ≤ Real.exp (4 * δ) := Real.exp_le_exp.2 (by linarith only [h3, hδ])
      rw [ha]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left h4 hu) 1
    · have h4 : 0 ≤ κ * (d / c) := mul_nonneg hκ0.le (div_nonneg hd hc0.le)
      calc 2 * ε' * (Real.exp 4 - 1) * (d / c) = ε' * (κ * (d / c)) := by
            rw [hκ]
            ring
        _ ≤ ε * (κ * (d / c)) := mul_le_mul_of_nonneg_right h1 h4
        _ = κ * ε * (d / c) := by ring
        _ = a * d / reE G := hpay d
  refine ⟨hℒ, (edgeStep_mono hq (reW_nonneg G)).iterate t, iterate_edgeStep_smul (reW G) t,
    fun f A hA => RandomEdges.MainProof.iterate_of_not_transient hw1 f hA t, fun A hA => ?_⟩
  have h1 : (edgeStep q (reW G))^[t] (chargedWeight ζ δ ℒ A) A ≤ chargedWeight ζ 0 ℒ A A :=
    iterate_chargedWeight_le hε0 (edgeStep_mono hq (reW_nonneg G)) (hstep A) t δ hδ.le le_rfl htε A
  have h2 : chargedWeight ζ 0 ℒ A A = 1 := by
    have h3 : (fun F : List (Fin n) => Real.exp (0 * (cuts F A : ℝ))) = fun _ => (1 : ℝ) := by
      funext F
      rw [zero_mul, Real.exp_zero]
    rw [chargedWeight_of hA, h3, ℒ.mean_const, mul_one, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, pow_zero]
  rw [h2] at h1
  exact h1

end BlockEquilibration.Collision

end
