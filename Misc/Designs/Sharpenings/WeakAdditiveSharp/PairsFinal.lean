import Designs.Model.RandomEdgeUniform
import Misc.Designs.Sharpenings.WeakAdditiveSharp.Matchings
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsCover
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsCoverRestrict
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsFinalHiding
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsFinalRestrict
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsRate
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsRateMoments

/-!
# Uniformly random pairs of sites, `k = 2`, weak additive error, at the sharp gate count

## Main result

* **`weakDesignPairsSharp : WeakDesignPairsSharp`**: `(1 + η) (q² + 1)/(4 (q² - 1)) n log n` gates on uniformly random pairs
  form a weak 2-design with additive error `ε`, for all large `n`.

## Proof

`U` is the set of the sites without a gate, and a set is small if it has at most `n/4` sites. The difference of the acceptance
probabilities of the circuit and of a Haar unitary is split into three parts (`mean_split`).

* `U` is not small: Markov's inequality (`abs_largePart_le`).
* `U = Z` for a small set `Z`: the gates are a list of random pairs of the sites outside `Z`, conditioned to touch every one
  of them, and the circuit is close to a Haar unitary on these sites (`abs_exactPart_le`, from `coverTV`).
* The identity on `U` and Haar on the other sites, against Haar on all sites (`abs_hiddenPart_le`, from `identityHiding`).

`abs_mean_circAcc_sub_haarAcc_le` is the bound for fixed `n`, and `exists_large` takes the limit `n → ∞`.
-/

open MeasureTheory Finset

noncomputable section

namespace StrongDesign.WeakPairs

open BlockEquilibration StrongKDesign

variable {n q : ℕ}

section Split

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ## Acceptance probabilities lie in `[0, 1]` -/

private theorem circAcc_mem (x : Experiment n q α) (S : List (Edge n)) : 0 ≤ circAcc x S ∧ circAcc x S ≤ 1 :=
  integral_accept_circuit_mem Query.fwd Query.fwd x S.get

private theorem haarAcc_mem (x : Experiment n q α) : 0 ≤ haarAcc x ∧ haarAcc x ≤ 1 :=
  integral_accept_haar_mem Query.fwd Query.fwd x

private theorem offAcc_mem (x : Experiment n q α) (Z : Finset (Fin n)) : 0 ≤ offAcc x Z ∧ offAcc x Z ≤ 1 :=
  ⟨embAcc_nonneg x (siteOf Z), embAcc_le_one x (siteOf Z)⟩

private theorem abs_sub_le_one {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |a - b| ≤ 1 := by
  rw [abs_le]
  constructor
  · linarith only [ha.1, hb.2]
  · linarith only [ha.2, hb.1]

/-! ## Means over a random schedule -/

private theorem abs_mean_le (X : RandomSchedule n) {f g : List (Edge n) → ℝ} (h : ∀ S, |f S| ≤ g S) :
    |X.mean f| ≤ X.mean g := by
  have h1 := X.mean_mono fun S => (abs_le.1 (h S)).2
  have h2 := X.mean_mono fun S => (abs_le.1 (h S)).1
  have h3 : X.mean (fun S => -g S) = -X.mean g := by
    have h4 := X.mean_const_mul (-1) g
    have h5 : (fun S => -1 * g S) = fun S => -g S := funext fun S => by ring
    rw [h5] at h4
    rw [h4]
    ring
  rw [h3] at h2
  exact abs_le.2 ⟨h2, h1⟩

private theorem sum_ite_single (A : Finset (Finset (Fin n))) (U : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    ∑ Z ∈ A, (if U = Z then f Z else 0) = if U ∈ A then f U else 0 := by
  by_cases h : U ∈ A
  · rw [ite_eq_left h]
    refine (Finset.sum_eq_single_of_mem U h fun Z _ hZ => ite_eq_right fun e : U = Z => hZ e.symm).trans ?_
    exact ite_eq_left (rfl : U = U)
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun Z hZ => ite_eq_right fun e : U = Z => h ?_
    rw [e]
    exact hZ

/-- The small sets: at most `n/4` sites. -/
private def smallSets (n : ℕ) : Finset (Finset (Fin n)) := univ.filter fun Z => 4 * Z.card ≤ n

private theorem mem_smallSets {Z : Finset (Fin n)} : Z ∈ smallSets n ↔ 4 * Z.card ≤ n := by
  simp [smallSets]

/-! ## The three parts -/

/-- **The split** by the set of the untouched sites. -/
private theorem mean_split (X : RandomSchedule n) (x : Experiment n q α) :
    X.mean (circAcc x) - haarAcc x =
      X.mean (fun S => if untouched S ∈ smallSets n then 0 else circAcc x S - haarAcc x) +
        ∑ Z ∈ smallSets n, X.mean (fun S => if untouched S = Z then circAcc x S - offAcc x Z else 0) +
        X.mean (fun S => if untouched S ∈ smallSets n then offAcc x (untouched S) - haarAcc x else 0) := by
  have h1 : X.mean (fun S => circAcc x S - haarAcc x) = X.mean (circAcc x) - haarAcc x :=
    (X.mean_sub (circAcc x) fun _ => haarAcc x).trans
      (congrArg (fun z => X.mean (circAcc x) - z) (X.mean_const (haarAcc x)))
  have h2 := X.mean_sum (smallSets n) fun Z S => if untouched S = Z then circAcc x S - offAcc x Z else 0
  rw [← h1, ← h2, ← X.mean_add, ← X.mean_add]
  refine congrArg X.mean (funext fun S => ?_)
  have h3 : ∑ Z ∈ smallSets n, (if untouched S = Z then circAcc x S - offAcc x Z else 0) =
      if untouched S ∈ smallSets n then circAcc x S - offAcc x (untouched S) else 0 :=
    sum_ite_single (smallSets n) (untouched S) fun Z => circAcc x S - offAcc x Z
  change circAcc x S - haarAcc x = (if untouched S ∈ smallSets n then 0 else circAcc x S - haarAcc x) +
    ∑ Z ∈ smallSets n, (if untouched S = Z then circAcc x S - offAcc x Z else 0) +
    (if untouched S ∈ smallSets n then offAcc x (untouched S) - haarAcc x else 0)
  rw [h3]
  split_ifs <;> ring

/-- **Many untouched sites** are unlikely. -/
private theorem abs_largePart_le (hn : 0 < n) (X : RandomSchedule n) (x : Experiment n q α) :
    |X.mean (fun S => if untouched S ∈ smallSets n then 0 else circAcc x S - haarAcc x)| ≤
      4 / (n : ℝ) * X.mean fun S => ((untouched S).card : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [← X.mean_const_mul]
  refine abs_mean_le X fun S => ?_
  by_cases h : untouched S ∈ smallSets n
  · rw [ite_eq_left h, abs_zero]
    positivity
  · rw [ite_eq_right h]
    refine (abs_sub_le_one (circAcc_mem x S) (haarAcc_mem x)).trans ?_
    have h1 : n ≤ 4 * (untouched S).card := le_of_lt (not_le.1 fun h' => h (mem_smallSets.2 h'))
    have h2 : (n : ℝ) ≤ 4 * ((untouched S).card : ℝ) := by exact_mod_cast h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hn', one_mul]
    exact h2

private theorem compl_map_siteOf (Z : Finset (Fin n)) : (univ.map (siteOf Z))ᶜ = Z := by
  ext k
  have h : k ∈ univ.map (siteOf Z) ↔ k ∉ Z := by
    rw [← exists_siteOf]
    simp
  rw [Finset.mem_compl, h, not_not]

/-- **The untouched sites are exactly `Z`.** -/
private theorem abs_exactPart_le (hq : 2 ≤ q) {T : ℕ} (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) {δ : ℝ}
    {Z : Finset (Fin n)} (hN : 2 ≤ Zᶜ.card)
    (hC : ∀ (h0' : ∀ e, 0 ≤ unifW (Zᶜ.card) e) (h1' : ∑ e, unifW (Zᶜ.card) e = 1)
      (hc : 0 < coverMass (randomEdges (unifW (Zᶜ.card)) h0' h1' T)) (σ : Config (Zᶜ.card)),
      ∑ τ, max (sectorKernel (q : ℝ) σ τ -
        labelKernel q (condCover (randomEdges (unifW (Zᶜ.card)) h0' h1' T) hc) σ τ) 0 ≤ δ ∧
      ∑ τ, max (sectorKernel (q : ℝ) σ τ -
        labelKernel q (condCover (randomEdges (unifW (Zᶜ.card)) h0' h1' T) hc).rev σ τ) 0 ≤ δ)
    (x : Experiment n q α) :
    |(randomEdges (unifW n) h0 h1 T).mean (fun S => if untouched S = Z then circAcc x S - offAcc x Z else 0)| ≤
      δ * (randomEdges (unifW n) h0 h1 T).mean fun S => if untouched S = Z then 1 else 0 := by
  have h0' : ∀ e, 0 ≤ unifW (Zᶜ.card) e := fun e => unifW_nonneg' e
  have h1' : ∑ e, unifW (Zᶜ.card) e = 1 := sum_unifW hN
  have r1 := listRestriction n (Zᶜ.card) T (siteOf Z) h0 h1 h0' h1' hN fun S => circAcc x S - offAcc x Z
  have r2 := listRestriction n (Zᶜ.card) T (siteOf Z) h0 h1 h0' h1' hN fun _ => 1
  rw [compl_map_siteOf] at r1 r2
  rw [r1, r2]
  have hc0 : 0 ≤ (((Zᶜ.card : ℕ) : ℝ) * (((Zᶜ.card : ℕ) : ℝ) - 1) / ((n : ℝ) * (n - 1))) ^ T := by
    have a1 : (2 : ℝ) ≤ ((Zᶜ.card : ℕ) : ℝ) := by exact_mod_cast hN
    have a2 : Zᶜ.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have a3 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN.trans a2
    refine pow_nonneg (div_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_)) T
    · linarith only [a1]
    · linarith only [a1]
    · linarith only [a3]
    · linarith only [a3]
  have hM : |(randomEdges (unifW (Zᶜ.card)) h0' h1' T).mean (fun S =>
      if untouched S = ∅ then circAcc x (S.map (mapEdge (siteOf Z))) - offAcc x Z else 0)| ≤
      δ * coverMass (randomEdges (unifW (Zᶜ.card)) h0' h1' T) := by
    have hC' := hC h0' h1'
    generalize randomEdges (unifW (Zᶜ.card)) h0' h1' T = Y at hC' ⊢
    have hm : 0 ≤ coverMass Y := Y.mean_nonneg fun S => by split_ifs <;> norm_num
    rcases hm.eq_or_lt with h | h
    · rw [← h, mul_zero]
      have h5 : ∀ S : List (Edge (Zᶜ.card)),
          |(if untouched S = ∅ then circAcc x (S.map (mapEdge (siteOf Z))) - offAcc x Z else 0)| ≤
            if untouched S = ∅ then 1 else 0 := by
        intro S
        by_cases hS : untouched S = ∅
        · rw [ite_eq_left hS, ite_eq_left hS]
          exact abs_sub_le_one (circAcc_mem x _) (offAcc_mem x Z)
        · rw [ite_eq_right hS, ite_eq_right hS, abs_zero]
      exact (abs_mean_le Y h5).trans h.symm.le
    · have b1 : (condCover Y h).mean (fun S => if untouched S = ∅ then 0 else 1) = 0 := by
        rw [mean_condCover]
        have b2 : (fun S : List (Edge (Zᶜ.card)) =>
            if untouched S = ∅ then (if untouched S = ∅ then (0 : ℝ) else 1) else 0) = fun _ => 0 :=
          funext fun S => by split_ifs <;> rfl
        rw [b2, Y.mean_const, zero_div]
      have b3 := restrictedAdvantage n q (Zᶜ.card) (siteOf Z) hq hN (condCover Y h) δ b1 (fun σ => (hC' h σ).1)
        (fun σ => (hC' h σ).2) α x
      have b4 : (condCover Y h).mean (fun S => circAcc x (S.map (mapEdge (siteOf Z))) - offAcc x Z) =
          (condCover Y h).mean (fun S => circAcc x (S.map (mapEdge (siteOf Z)))) - embAcc x (siteOf Z) :=
        ((condCover Y h).mean_sub (fun S => circAcc x (S.map (mapEdge (siteOf Z)))) fun _ => offAcc x Z).trans
          (congrArg (fun z => (condCover Y h).mean (fun S => circAcc x (S.map (mapEdge (siteOf Z)))) - z)
            ((condCover Y h).mean_const (offAcc x Z)))
      rw [← b4, mean_condCover, abs_div, abs_of_pos h, div_le_iff₀ h] at b3
      exact b3
  rw [abs_mul, abs_of_nonneg hc0]
  refine (mul_le_mul_of_nonneg_left hM hc0).trans (le_of_eq ?_)
  change _ = δ * (_ * coverMass (randomEdges (unifW (Zᶜ.card)) h0' h1' T))
  ring

/-- **The untouched sites are hidden.** -/
private theorem abs_hiddenPart_le (hq : 2 ≤ q) (hn : 4 ≤ n) (X : RandomSchedule n) {V : ℝ}
    (hV : (X.mean fun S => X.mean fun S' => ((q : ℝ) ^ 4) ^ (untouched S ∩ untouched S').card) - 1 ≤ V)
    (x : Experiment n q α) :
    |X.mean (fun S => if untouched S ∈ smallSets n then offAcc x (untouched S) - haarAcc x else 0)| ≤
      2 * ((q : ℝ)⁻¹) ^ (n / 2) + Real.sqrt (2 * V + (2 * V + 8) * ((q : ℝ)⁻¹) ^ (n / 2)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  let p : X.Ω → ℝ := fun ω => if untouched (X.sched ω) ∈ smallSets n then X.prob ω else 0
  let Z : X.Ω → Finset (Fin n) := fun ω => if untouched (X.sched ω) ∈ smallSets n then untouched (X.sched ω) else ∅
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω => by
    change 0 ≤ if untouched (X.sched ω) ∈ smallSets n then X.prob ω else 0
    split_ifs
    · exact X.prob_nonneg ω
    · exact le_refl 0
  have hple : ∀ ω, p ω ≤ X.prob ω := fun ω => by
    change (if untouched (X.sched ω) ∈ smallSets n then X.prob ω else 0) ≤ X.prob ω
    split_ifs
    · exact le_refl _
    · exact X.prob_nonneg ω
  have hp1 : ∑ ω, p ω ≤ 1 := (Finset.sum_le_sum fun ω _ => hple ω).trans_eq X.sum_prob
  have hZ : ∀ ω, 4 * (Z ω).card ≤ n := fun ω => by
    change 4 * (if untouched (X.sched ω) ∈ smallSets n then untouched (X.sched ω) else ∅ : Finset (Fin n)).card ≤ n
    by_cases h : untouched (X.sched ω) ∈ smallSets n
    · rw [ite_eq_left h]
      exact mem_smallSets.1 h
    · rw [ite_eq_right h, Finset.card_empty]
      omega
  have hpZ : ∀ ω, p ω = 0 ∨ Z ω = untouched (X.sched ω) := fun ω => by
    by_cases h : untouched (X.sched ω) ∈ smallSets n
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  let F : List (Edge n) → List (Edge n) → ℝ := fun S S' => ((q : ℝ) ^ 4) ^ (untouched S ∩ untouched S').card
  have hF : ∀ S S', 0 ≤ F S S' - 1 := fun S S' => sub_nonneg.2 (one_le_pow₀ hq1)
  have hVV : ∑ i, ∑ j, p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1) ≤ V := by
    have e1 : X.mean (fun S => X.mean fun S' => F S S' - 1) = X.mean (fun S => X.mean (F S)) - 1 := by
      have e2 : (fun S => X.mean fun S' => F S S' - 1) = fun S => X.mean (F S) - 1 := funext fun S =>
        (X.mean_sub (F S) fun _ => 1).trans (congrArg (fun z => X.mean (F S) - z) (X.mean_const 1))
      rw [e2]
      exact (X.mean_sub (fun S => X.mean (F S)) fun _ => 1).trans
        (congrArg (fun z => X.mean (fun S => X.mean (F S)) - z) (X.mean_const 1))
    refine le_trans ?_ (e1.trans_le hV)
    change _ ≤ ∑ i, X.prob i * ∑ j, X.prob j * (F (X.sched i) (X.sched j) - 1)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hr : 0 ≤ X.prob i * (X.prob j * (F (X.sched i) (X.sched j) - 1)) :=
      mul_nonneg (X.prob_nonneg i) (mul_nonneg (X.prob_nonneg j) (hF _ _))
    rcases hpZ i with hi | hi
    · rw [hi, zero_mul, zero_mul]
      exact hr
    · rcases hpZ j with hj | hj
      · rw [hj, mul_zero, zero_mul]
        exact hr
      · rw [hi, hj, pow_mul, mul_assoc]
        exact mul_le_mul (hple i) (mul_le_mul_of_nonneg_right (hple j) (hF (X.sched i) (X.sched j)))
          (mul_nonneg (hp0 j) (hF (X.sched i) (X.sched j))) (X.prob_nonneg i)
  have h := identityHiding n q hq hn X.Ω p Z hp0 hp1 hZ V hVV α x
  have e : X.mean (fun S => if untouched S ∈ smallSets n then offAcc x (untouched S) - haarAcc x else 0) =
      ∑ i, p i * (offAcc x (Z i) - haarAcc x) := by
    change ∑ i, X.prob i * (if untouched (X.sched i) ∈ smallSets n then
      offAcc x (untouched (X.sched i)) - haarAcc x else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : untouched (X.sched i) ∈ smallSets n
    · have a1 : p i = X.prob i := ite_eq_left hi
      have a2 : Z i = untouched (X.sched i) := ite_eq_left hi
      rw [ite_eq_left hi, a1, a2]
    · have a1 : p i = 0 := ite_eq_right hi
      rw [ite_eq_right hi, a1, mul_zero, zero_mul]
  rw [e]
  exact h

/-! ## The bound for fixed `n` -/

/-- **The bound for fixed `n`**, from the total variation distance `δ` of the label chain on at least `3n/4` sites. -/
private theorem abs_mean_circAcc_sub_haarAcc_le (hq : 2 ≤ q) (hn : 4 ≤ n) {T : ℕ} (h0 : ∀ e, 0 ≤ unifW n e)
    (h1 : ∑ e, unifW n e = 1) {δ V : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ N : ℕ, 3 * n ≤ 4 * N → N ≤ n → ∀ (h0' : ∀ e, 0 ≤ unifW N e) (h1' : ∑ e, unifW N e = 1)
      (hc : 0 < coverMass (randomEdges (unifW N) h0' h1' T)) (σ : Config N),
      ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (condCover (randomEdges (unifW N) h0' h1' T) hc) σ τ) 0 ≤ δ ∧
      ∑ τ, max (sectorKernel (q : ℝ) σ τ -
        labelKernel q (condCover (randomEdges (unifW N) h0' h1' T) hc).rev σ τ) 0 ≤ δ)
    (hV : Real.exp (((q : ℝ) ^ 4 - 1) * (n * Real.exp (-(4 * T / n)))) - 1 ≤ V) (x : Experiment n q α) :
    |(randomEdges (unifW n) h0 h1 T).mean (circAcc x) - haarAcc x| ≤ 4 * Real.exp (-(2 * T / n)) + δ +
      (2 * ((q : ℝ)⁻¹) ^ (n / 2) + Real.sqrt (2 * V + (2 * V + 8) * ((q : ℝ)⁻¹) ^ (n / 2))) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨m1, m2⟩ := untouchedMoments n T h0 h1 (by omega)
  have p2 : ∀ Z ∈ smallSets n,
      |(randomEdges (unifW n) h0 h1 T).mean (fun S => if untouched S = Z then circAcc x S - offAcc x Z else 0)| ≤
      δ * (randomEdges (unifW n) h0 h1 T).mean fun S => if untouched S = Z then 1 else 0 := by
    intro Z hZ
    have c1 : 4 * Z.card ≤ n := mem_smallSets.1 hZ
    have c2 : Z.card + Zᶜ.card = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    exact abs_exactPart_le hq h0 h1 (by omega) (hC (Zᶜ.card) (by omega) (by omega)) x
  have p3 := abs_hiddenPart_le hq hn (randomEdges (unifW n) h0 h1 T)
    ((sub_le_sub_right (m2 ((q : ℝ) ^ 4) hq1) 1).trans hV) x
  have p1 := (abs_largePart_le (by omega) (randomEdges (unifW n) h0 h1 T) x).trans
    (mul_le_mul_of_nonneg_left m1 (div_nonneg (by norm_num) (Nat.cast_nonneg n)))
  have e1 : 4 / (n : ℝ) * (n * Real.exp (-(2 * T / n))) = 4 * Real.exp (-(2 * T / n)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hn0]
  rw [e1] at p1
  rw [mean_split]
  generalize randomEdges (unifW n) h0 h1 T = X at p1 p2 p3 ⊢
  have p4 : |∑ Z ∈ smallSets n, X.mean (fun S => if untouched S = Z then circAcc x S - offAcc x Z else 0)| ≤ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum p2).trans ?_)
    rw [← Finset.mul_sum, ← X.mean_sum (smallSets n) fun Z S => if untouched S = Z then 1 else 0]
    have h2 : X.mean (fun S => ∑ Z ∈ smallSets n, if untouched S = Z then (1 : ℝ) else 0) ≤ 1 := by
      refine (X.mean_mono (g := fun _ => 1) fun S => ?_).trans_eq (X.mean_const 1)
      refine (sum_ite_single (smallSets n) (untouched S) fun _ => 1).le.trans ?_
      split_ifs <;> norm_num
    exact mul_le_of_le_one_right hδ h2
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p1 p4)) p3)

end Split

/-! ## The limit `n → ∞` -/

/-- The error for `n` sites, except for the total variation distance of the label chain. -/
private def errBound (q : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  4 * Real.exp (-(1 / 2 * Real.log n)) + (2 * ((q : ℝ)⁻¹) ^ (n / 2) +
    Real.sqrt (2 * (Real.exp (((q : ℝ) ^ 4 - 1) * Real.exp (-(η * Real.log n))) - 1) +
      (2 * (Real.exp (((q : ℝ) ^ 4 - 1) * Real.exp (-(η * Real.log n))) - 1) + 8) * ((q : ℝ)⁻¹) ^ (n / 2)))

private theorem tendsto_exp_log {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => Real.exp (-(c * Real.log (n : ℝ)))) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hlog.const_mul_atTop hc)

private theorem tendsto_pow_half (hq : 2 ≤ q) :
    Filter.Tendsto (fun n : ℕ => ((q : ℝ)⁻¹) ^ (n / 2)) Filter.atTop (nhds 0) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (zero_le_one.trans hq'.le)) (inv_lt_one_of_one_lt₀ hq')
  have h2 : Filter.Tendsto (fun n : ℕ => n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun b => Filter.eventually_atTop.2 ⟨2 * b, fun n hn => by
      change b ≤ n / 2
      omega⟩
  exact h1.comp h2

private theorem tendsto_errBound (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) :
    Filter.Tendsto (errBound q η) Filter.atTop (nhds 0) := by
  have hr := tendsto_pow_half hq
  have ha := (tendsto_exp_log (c := 1 / 2) (by norm_num)).const_mul 4
  have hV : Filter.Tendsto (fun n : ℕ => Real.exp (((q : ℝ) ^ 4 - 1) * Real.exp (-(η * Real.log (n : ℝ)))) - 1)
      Filter.atTop (nhds 0) := by
    have h1 := (Real.continuous_exp.tendsto (((q : ℝ) ^ 4 - 1) * 0)).comp
      ((tendsto_exp_log hη).const_mul ((q : ℝ) ^ 4 - 1))
    have h2 := h1.sub_const 1
    rw [mul_zero, Real.exp_zero, sub_self] at h2
    exact h2
  have hs := ((hV.const_mul 2).add (((hV.const_mul 2).add_const 8).mul hr)).sqrt
  have h := ha.add ((hr.const_mul 2).add hs)
  have e : (4 : ℝ) * 0 + (2 * 0 + Real.sqrt (2 * 0 + (2 * 0 + 8) * 0)) = 0 := by simp
  rw [e] at h
  exact h

/-- The gate count grows with the number of sites. -/
private theorem pairCount_mono {Q η : ℝ} (hQ : 2 ≤ Q) (hη : 0 < η) {N n : ℕ} (hN : 1 ≤ N) (h : N ≤ n) :
    pairCount Q η N ≤ pairCount Q η n := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h' : (N : ℝ) ≤ n := by exact_mod_cast h
  have hQ2 : (4 : ℝ) ≤ Q ^ 2 := by nlinarith only [hQ]
  have hc : 0 ≤ (Q ^ 2 + 1) / (4 * (Q ^ 2 - 1)) :=
    div_nonneg (by linarith only [hQ2]) (by linarith only [hQ2])
  have h1 : (N : ℝ) * Real.log N ≤ n * Real.log n :=
    mul_le_mul h' (Real.log_le_log (by linarith only [hN']) h') (Real.log_nonneg hN') (Nat.cast_nonneg n)
  unfold pairCount
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hη])
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hc

/-- The number of gates per site, for the untouched sites. -/
private theorem log_le_of_pairCount_le {Q η : ℝ} (hQ : 2 ≤ Q) (hη : 0 < η) {n T : ℕ} (hn : 1 ≤ n)
    (hT : pairCount Q η n ≤ T) : (1 + η) * Real.log n ≤ 4 * T / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hQ2 : (4 : ℝ) ≤ Q ^ 2 := by nlinarith only [hQ]
  have hc : 1 / 4 ≤ (Q ^ 2 + 1) / (4 * (Q ^ 2 - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [hQ2])]
    linarith only [hQ2]
  have h1 : 0 ≤ (1 + η) * (n * Real.log n) :=
    mul_nonneg (by linarith only [hη]) (mul_nonneg hn0.le (Real.log_nonneg hn'))
  have h2 := mul_le_mul_of_nonneg_right hc h1
  have h3 : (Q ^ 2 + 1) / (4 * (Q ^ 2 - 1)) * ((1 + η) * (n * Real.log n)) = pairCount Q η n := by
    unfold pairCount
    ring
  rw [h3] at h2
  rw [le_div_iff₀ hn0]
  have h4 : (1 + η) * Real.log n * n = (1 + η) * (n * Real.log n) := by ring
  rw [h4]
  linarith only [h2, hT]

/-! ## The theorem -/

/-- **Uniformly random pairs of sites, `k = 2`, weak additive error, at the sharp gate count.** -/
theorem weakDesignPairsSharp_aux : WeakDesignPairsSharp := by
  intro q η ε hq hη hε
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4 : (0 : ℝ) ≤ (q : ℝ) ^ 4 - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith only [hq']))
  obtain ⟨N₀, hN₀⟩ := coverTV roughRate q η (ε / 2) hq hη (half_pos hε)
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1
    ((tendsto_errBound hq hη).eventually (ge_mem_nhds (half_pos hε)))
  refine ⟨max n₁ (max 4 (2 * N₀)), fun n T h0 h1 hn hT => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn4 : 4 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : 2 * N₀ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hT' : pairCount q η n ≤ T := hT
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hL := log_le_of_pairCount_le hq' hη (by omega) hT'
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have a1 : Real.exp (-(2 * T / n)) ≤ Real.exp (-(1 / 2 * Real.log n)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have e : 4 * (T : ℝ) / n = 2 * (2 * T / n) := by ring
    rw [e] at hL
    have h2 := mul_nonneg hη.le hlog
    linarith only [hL, h2]
  have a2 : (n : ℝ) * Real.exp (-(4 * T / n)) ≤ Real.exp (-(η * Real.log n)) := by
    have e : (n : ℝ) * Real.exp (-(4 * T / n)) = Real.exp (Real.log n + -(4 * T / n)) := by
      rw [Real.exp_add, Real.exp_log hn0]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    linarith only [hL]
  have a3 : Real.exp (((q : ℝ) ^ 4 - 1) * (n * Real.exp (-(4 * T / n)))) - 1 ≤
      Real.exp (((q : ℝ) ^ 4 - 1) * Real.exp (-(η * Real.log n))) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left a2 hq4)) 1
  have hE : errBound q η n ≤ ε / 2 := hn₁ n hn1
  refine (ApproxDesign.isWeakDesign_scheduleLaw_iff (randomEdges (unifW n) h0 h1 T) 2 ε).2 ?_
  refine wordErrLe_two_of_advantage (fun _ : Fin 2 => Query.fwd) fun α _ _ x => ?_
  have h2 := abs_mean_circAcc_sub_haarAcc_le hq hn4 (T := T) h0 h1 (half_pos hε).le
    (fun N hN hNn h0' h1' hc σ => hN₀ N T h0' h1' (by omega)
      ((pairCount_mono hq' hη (by omega) hNn).trans hT') hc σ) a3 x
  have h3 : (randomEdges (unifW n) h0 h1 T).advantage Query.fwd Query.fwd x =
      |(randomEdges (unifW n) h0 h1 T).mean (circAcc x) - haarAcc x| := rfl
  change (randomEdges (unifW n) h0 h1 T).advantage Query.fwd Query.fwd x ≤ ε
  rw [h3]
  refine h2.trans ?_
  unfold errBound at hE
  linarith only [hE, a1]

end StrongDesign.WeakPairs

namespace StrongDesign

/-- **Uniformly random pairs of sites, `k = 2`, weak additive error, at the sharp gate count**
`(1 + η) (q² + 1)/(4 (q² - 1)) n log n`. -/
theorem weakDesignPairsSharp : WeakDesignPairsSharp := WeakPairs.weakDesignPairsSharp_aux

end StrongDesign

end
