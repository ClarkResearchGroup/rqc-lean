import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.ForgetMean

/-!
# Tracked sets grow: random edges

The edges are independent with a law `w`, and every set of sites that is neither empty nor full is left by a random edge
with probability at least `lam`. The statements on one gate are those of `SmallBlocks/Tracked.lean`; here they are
averaged over the edge.

* `sum_cutInd_ge`: a random edge leaves some set of a disjoint family with probability at least `lam/2` times the number
  of sets.
* `posLaw w c z t`: a weight on tuples of sites. In one step the tuple stays or has the two sites of the edge exchanged,
  each with probability `1/2`, and the weight of the unmoved tuple is lowered by `c`. The total weight is `(1 - c) ^ t`
  (`sum_posLaw`).
* `growth_mean` (Steps 2 and 3 of `r4_labels.md` for random edges): the mean weight of the surviving families, for start
  labels that are almost forgotten, is at most the total weight of the start under `posLaw`, where
  `c = (1 - κ) lam m/4` for `m` tracked sets and a factor `κ < 1` for each edge that leaves a tracked set.
* `tracked_mean`: the probability that `m` given sites lie in different small blocks after `t` random edges is at most
  `K θ ^ (- C m) (1 - c) ^ t`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision.LooseMean

open StrongDesign StrongKDesign

variable {n : ℕ} {q : ℝ} {w : Edge n → ℝ}

/-! ## Families without a count -/

/-- `1` if the gate splits some set of the family and `0` otherwise. -/
def hitInd {ι : Type*} (e : Gate n) (D : ι → Finset (Fin n)) : ℝ := indic (∃ a, Splits e (D a))

theorem hitInd_nonneg {ι : Type*} (e : Gate n) (D : ι → Finset (Fin n)) : 0 ≤ hitInd e D := indic_nonneg _

theorem hitInd_le_one {ι : Type*} (e : Gate n) (D : ι → Finset (Fin n)) : hitInd e D ≤ 1 := indic_le_one _

/-- A surviving family is disjoint, and none of its sets is empty or full. -/
theorem survives_good {ι : Type*} {z : ι → Fin n} {C : ℕ} {W : List (Gate n)} {ω : Outs W} {D : ι → Finset (Fin n)}
    (h : Survives z C W ω D) : FamDisjoint D ∧ ∀ l, D l ≠ ∅ ∧ D l ≠ univ := by
  refine ⟨survives_disjoint h, fun l => ?_⟩
  obtain ⟨h1, -, h3⟩ := survives_end W ω D h l
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩
  · rw [h4, track_empty] at h1
    exact absurd h1 (Finset.notMem_empty _)
  · rw [h4, track_univ] at h3
    exact h3 rfl

section Families

variable {ι : Type*} [Fintype ι]

/-! ## How many sets of a family an edge leaves -/

theorem hitCount_eq (e : Gate n) (D : ι → Finset (Fin n)) : hitCount e D = ∑ l, cutInd e (D l) := rfl

/-- A site lies in at most one set of a disjoint family. -/
theorem sum_memInd_le_one {D : ι → Finset (Fin n)} (hD : FamDisjoint D) (i : Fin n) : ∑ l, memInd i (D l) ≤ 1 := by
  by_cases h : ∃ a, i ∈ D a
  · obtain ⟨a, ha⟩ := h
    have h1 : ∑ l, memInd i (D l) = memInd i (D a) := by
      refine Finset.sum_eq_single a (fun l _ hl => ?_) fun h2 => absurd (Finset.mem_univ a) h2
      exact memInd_of_not (Finset.disjoint_left.1 (hD a l hl.symm) ha)
    rw [h1]
    exact le_of_eq (memInd_of ha)
  · have h1 : ∑ l, memInd i (D l) = 0 := Finset.sum_eq_zero fun l _ => memInd_of_not fun h2 => h ⟨l, h2⟩
    rw [h1]
    exact Nat.zero_le 1

/-- A gate splits at most two sets of a disjoint family. -/
theorem hitCount_le_two (e : Gate n) {D : ι → Finset (Fin n)} (hD : FamDisjoint D) : hitCount e D ≤ 2 := by
  have h1 : hitCount e D ≤ ∑ l, (memInd e.fst (D l) + memInd e.snd (D l)) := by
    rw [hitCount_eq]
    exact Finset.sum_le_sum fun l _ => cutInd_le e (D l)
  have h2 : ∑ l, (memInd e.fst (D l) + memInd e.snd (D l)) = ∑ l, memInd e.fst (D l) + ∑ l, memInd e.snd (D l) :=
    Finset.sum_add_distrib
  have h3 := sum_memInd_le_one hD e.fst
  have h4 := sum_memInd_le_one hD e.snd
  omega

theorem one_le_hitCount {e : Gate n} {D : ι → Finset (Fin n)} {a : ι} (ha : Splits e (D a)) : 1 ≤ hitCount e D := by
  have h1 : cutInd e (D a) ≤ ∑ l, cutInd e (D l) :=
    Finset.single_le_sum (f := fun l => cutInd e (D l)) (fun l _ => Nat.zero_le _) (Finset.mem_univ a)
  rw [cutInd_of ha] at h1
  rw [hitCount_eq]
  exact h1

theorem hitCount_zero {e : Gate n} {D : ι → Finset (Fin n)} (h : ∀ l, ¬Splits e (D l)) : hitCount e D = 0 := by
  rw [hitCount_eq]
  exact Finset.sum_eq_zero fun l _ => cutInd_of_not (h l)

theorem hitCount_le_hitInd (e : Gate n) {D : ι → Finset (Fin n)} (hD : FamDisjoint D) :
    (hitCount e D : ℝ) ≤ 2 * hitInd e D := by
  unfold hitInd
  by_cases h : ∃ a, Splits e (D a)
  · have h1 : ((hitCount e D : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) := Nat.cast_le.2 (hitCount_le_two e hD)
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [indic_of h]
    linarith
  · have h1 : hitCount e D = 0 := hitCount_zero fun l hl => h ⟨l, hl⟩
    have h2 : (hitCount e D : ℝ) = 2 * indic (∃ a, Splits e (D a)) := by
      rw [indic_of_not h, h1, Nat.cast_zero, mul_zero]
    exact le_of_eq h2

/-- **The probability that a random edge leaves some set** of a disjoint family. -/
theorem sum_cutInd_ge (hw0 : ∀ e, 0 ≤ w e) {lam : ℝ}
    (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW w A) {D : ι → Finset (Fin n)} (hD : FamDisjoint D)
    (hD' : ∀ l, D l ≠ ∅ ∧ D l ≠ univ) :
    lam * (Fintype.card ι : ℝ) / 2 ≤ ∑ e, w e * hitInd (toGate e) D := by
  have h1 : lam * (Fintype.card ι : ℝ) ≤ ∑ l, cutW w (D l) := by
    calc lam * (Fintype.card ι : ℝ) = ∑ _l : ι, lam := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ l, cutW w (D l) := Finset.sum_le_sum fun l _ => hcut (D l) (hD' l).1 (hD' l).2
  have h2 : ∑ l, cutW w (D l) = ∑ e, w e * (hitCount (toGate e) D : ℝ) := by
    have h3 : ∀ e : Edge n, w e * (hitCount (toGate e) D : ℝ) = ∑ l, w e * (cutInd (toGate e) (D l) : ℝ) := by
      intro e
      rw [hitCount_eq, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => cutW_eq w (D l)
  have h4 : ∑ e, w e * (hitCount (toGate e) D : ℝ) ≤ ∑ e, 2 * (w e * hitInd (toGate e) D) := by
    refine Finset.sum_le_sum fun e _ => ?_
    refine (mul_le_mul_of_nonneg_left (hitCount_le_hitInd (toGate e) hD) (hw0 e)).trans (le_of_eq ?_)
    ring
  rw [← Finset.mul_sum] at h4
  linarith

/-- The number of different sites is at most `2/lam`. -/
theorem lam_card_le (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hn : 2 ≤ n) {lam : ℝ}
    (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW w A) {z : ι → Fin n} (hz : Function.Injective z) :
    lam * (Fintype.card ι : ℝ) ≤ 2 := by
  have hD : FamDisjoint fun l => ({z l} : Finset (Fin n)) := fun l l' h =>
    Finset.disjoint_singleton_left.2 fun h1 => h (hz (Finset.mem_singleton.1 h1))
  have hD' : ∀ l, ({z l} : Finset (Fin n)) ≠ ∅ ∧ ({z l} : Finset (Fin n)) ≠ univ := by
    intro l
    refine ⟨Finset.singleton_ne_empty (z l), fun h => ?_⟩
    have h1 : ({z l} : Finset (Fin n)).card = n := by rw [h, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_singleton] at h1
    omega
  have h1 := sum_cutInd_ge hw0 hcut hD hD'
  have h2 : ∑ e, w e * hitInd (toGate e) (fun l => ({z l} : Finset (Fin n))) ≤ ∑ e, w e :=
    Finset.sum_le_sum fun e _ => mul_le_of_le_one_right (hw0 e) (hitInd_le_one _ _)
  rw [hw1] at h2
  linarith

/-! ## The first gate of a word -/

/-- The mean weight of the surviving families, for one word. -/
def famSum (q : ℝ) (z : ι → Fin n) (C : ℕ) (Λ : (Config n → ℝ) →ₗ[ℝ] ℝ) (D : ι → Finset (Fin n)) (W : List (Gate n)) :
    ℝ := ∑ ω : Outs W, score 1 (shrink q) z C W ω D * Λ (chance q W ω)

theorem famSum_eq_zero (q : ℝ) (z : ι → Fin n) (C : ℕ) (Λ : (Config n → ℝ) →ₗ[ℝ] ℝ) {D : ι → Finset (Fin n)}
    (h : ¬(FamDisjoint D ∧ ∀ l, D l ≠ ∅ ∧ D l ≠ univ)) (W : List (Gate n)) : famSum q z C Λ D W = 0 := by
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [score_of_not fun hs => h (survives_good hs), zero_mul]

theorem famSum_cons (q : ℝ) (z : ι → Fin n) (C : ℕ) (Λ : (Config n → ℝ) →ₗ[ℝ] ℝ) {D : ι → Finset (Fin n)}
    (hD : FamDisjoint D) (e : Gate n) (W : List (Gate n)) :
    famSum q z C Λ D (e :: W) =
      ∑ o : Outcome, famSum q z C (Λ ∘ₗ rateMul q e o ∘ₗ gateAvg q e) (stepAll e o D) W := by
  refine (sum_outs_cons e W fun ω => score 1 (shrink q) z C (e :: W) ω D * Λ (chance q (e :: W) ω)).trans ?_
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun ω _ => ?_
  show score 1 (shrink q) z C (e :: W) (Outs.cons e o ω) D * Λ (chance q (e :: W) (Outs.cons e o ω)) =
    score 1 (shrink q) z C W ω (stepAll e o D) * Λ (rateMul q e o (gateAvg q e (chance q W ω)))
  rw [score_cons 1 (shrink q) z C e W o ω hD, chance_cons, one_pow, one_mul]

theorem famSum_cons_free (q : ℝ) (z : ι → Fin n) (C : ℕ) (Λ : (Config n → ℝ) →ₗ[ℝ] ℝ) {D : ι → Finset (Fin n)}
    (hD : FamDisjoint D) {e : Gate n} (hs : ∀ l, ¬Splits e (D l)) (W : List (Gate n)) :
    famSum q z C Λ D (e :: W) = famSum q z C (Λ ∘ₗ gateAvg q e) D W := by
  have h1 : ∀ o, stepAll e o D = D := fun o => funext fun l => trackStep_eq_self (not_not.1 (hs l)) o
  have h2 : ∀ o : Outcome, famSum q z C (Λ ∘ₗ rateMul q e o ∘ₗ gateAvg q e) (stepAll e o D) W =
      ∑ ω : Outs W, score 1 (shrink q) z C W ω D * Λ (rateMul q e o (gateAvg q e (chance q W ω))) := by
    intro o
    rw [h1 o]
    rfl
  have h3 : ∀ ω : Outs W, ∑ o : Outcome, score 1 (shrink q) z C W ω D * Λ (rateMul q e o (gateAvg q e (chance q W ω))) =
      score 1 (shrink q) z C W ω D * Λ (gateAvg q e (chance q W ω)) := by
    intro ω
    rw [← Finset.mul_sum, ← map_sum, sum_rateMul]
  rw [famSum_cons q z C Λ hD e W, Finset.sum_congr rfl fun o _ => h2 o, Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ => h3 ω

/-- The weight of a surviving family. -/
theorem le_score_one {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ι → Fin n} {C : ℕ} {W : List (Gate n)} {ω : Outs W}
    {D : ι → Finset (Fin n)} (h : Survives z C W ω D) : (θ ^ C) ^ Fintype.card ι ≤ score 1 θ z C W ω D := by
  have hend := survives_end W ω D h
  have h2 : ∑ l, (track W ω (D l)).card ≤ C * Fintype.card ι := by
    calc ∑ l, (track W ω (D l)).card ≤ ∑ _l : ι, C := Finset.sum_le_sum fun l _ => (hend l).2.1.le
      _ = C * Fintype.card ι := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
  unfold score
  rw [indic_of h, one_mul, one_pow, one_mul, ← pow_mul]
  exact pow_le_pow_of_le_one hθ hθ1 h2

/-! ## The weight on tuples of sites -/

variable [DecidableEq ι]

/-- The tuple of sites after the exchange of the two sites of the gate. -/
def exchAll (e : Gate n) (x : ι → Fin n) (l : ι) : Fin n := exch e (x l)

/-- The weight of the start `x` of tuples that are at `z` at the end. At each step the two sites of a random edge are
exchanged with probability `1/2`, and the weight of the unmoved tuple is lowered by `c`. -/
def posLaw (w : Edge n → ℝ) (c : ℝ) (z : ι → Fin n) : ℕ → (ι → Fin n) → ℝ
  | 0, x => if x = z then 1 else 0
  | t + 1, x => (1 / 2 - c) * posLaw w c z t x + 1 / 2 * ∑ e, w e * posLaw w c z t (exchAll (toGate e) x)

omit [DecidableEq ι] in
theorem posLaw_zero (w : Edge n → ℝ) (c : ℝ) (z x : ι → Fin n) : posLaw w c z 0 x = law z [] x := rfl

omit [DecidableEq ι] in
theorem posLaw_succ (w : Edge n → ℝ) (c : ℝ) (z : ι → Fin n) (t : ℕ) (x : ι → Fin n) :
    posLaw w c z (t + 1) x =
      (1 / 2 - c) * posLaw w c z t x + 1 / 2 * ∑ e, w e * posLaw w c z t (exchAll (toGate e) x) := rfl

omit [DecidableEq ι] in
theorem posLaw_nonneg (hw0 : ∀ e, 0 ≤ w e) {c : ℝ} (hc : c ≤ 1 / 2) (z : ι → Fin n) (t : ℕ) :
    ∀ x : ι → Fin n, 0 ≤ posLaw w c z t x := by
  induction t with
  | zero =>
    intro x
    rw [posLaw_zero]
    exact law_nonneg z [] x
  | succ t ih =>
    intro x
    rw [posLaw_succ]
    exact add_nonneg (mul_nonneg (by linarith) (ih x))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) (ih _)))

theorem sum_exchAll (e : Gate n) (P F : (ι → Fin n) → ℝ) :
    ∑ x, P (exchAll e x) * F x = ∑ x, P x * F (exchAll e x) := by
  have hinv : Function.Involutive (exchAll (ι := ι) e) := fun x => funext fun l => exch_exch e (x l)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (ι → Fin n), ∀ x, σ x = exchAll e x :=
    ⟨Function.Involutive.toPerm _ hinv, fun _ => rfl⟩
  have h1 : ∑ x, P (exchAll e (σ x)) * F (σ x) = ∑ x, P (exchAll e x) * F x :=
    Equiv.sum_comp σ fun x => P (exchAll e x) * F x
  rw [← h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : exchAll e (σ x) = x := by
    rw [hσ x]
    exact hinv x
  rw [h2, hσ x]

/-- The mean of a function under `posLaw`, one step earlier. -/
theorem sum_posLaw_mul (w : Edge n → ℝ) (c : ℝ) (z : ι → Fin n) (t : ℕ) (F : (ι → Fin n) → ℝ) :
    ∑ x, posLaw w c z (t + 1) x * F x = (1 / 2 - c) * ∑ x, posLaw w c z t x * F x +
      1 / 2 * ∑ e, w e * ∑ x, posLaw w c z t x * F (exchAll (toGate e) x) := by
  have h1 : ∀ x, posLaw w c z (t + 1) x * F x = (1 / 2 - c) * (posLaw w c z t x * F x) +
      1 / 2 * ∑ e, w e * (posLaw w c z t (exchAll (toGate e) x) * F x) := by
    intro x
    have h2 : (∑ e, w e * posLaw w c z t (exchAll (toGate e) x)) * F x =
        ∑ e, w e * (posLaw w c z t (exchAll (toGate e) x) * F x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => mul_assoc _ _ _
    rw [posLaw_succ, ← h2]
    ring
  have h3 : ∑ x, ∑ e, w e * (posLaw w c z t (exchAll (toGate e) x) * F x) =
      ∑ e, w e * ∑ x, posLaw w c z t x * F (exchAll (toGate e) x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg (fun r : ℝ => w e * r) (sum_exchAll (toGate e) (posLaw w c z t) F)
  calc ∑ x, posLaw w c z (t + 1) x * F x
      = ∑ x, ((1 / 2 - c) * (posLaw w c z t x * F x) +
          1 / 2 * ∑ e, w e * (posLaw w c z t (exchAll (toGate e) x) * F x)) := Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ x, (1 / 2 - c) * (posLaw w c z t x * F x) +
          ∑ x, 1 / 2 * ∑ e, w e * (posLaw w c z t (exchAll (toGate e) x) * F x) := Finset.sum_add_distrib
    _ = (1 / 2 - c) * ∑ x, posLaw w c z t x * F x +
          1 / 2 * ∑ e, w e * ∑ x, posLaw w c z t x * F (exchAll (toGate e) x) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, h3]

/-- The total weight. -/
theorem sum_posLaw (hw1 : ∑ e, w e = 1) (c : ℝ) (z : ι → Fin n) (t : ℕ) : ∑ x, posLaw w c z t x = (1 - c) ^ t := by
  induction t with
  | zero =>
    rw [pow_zero, Finset.sum_congr rfl fun x _ => posLaw_zero w c z x]
    exact sum_law z []
  | succ t ih =>
    have h1 := sum_posLaw_mul w c z t fun _ => 1
    have h2 : ∀ x, posLaw w c z (t + 1) x * 1 = posLaw w c z (t + 1) x := fun x => mul_one _
    have h3 : ∀ x, posLaw w c z t x * 1 = posLaw w c z t x := fun x => mul_one _
    have h4 : ∑ e, w e * ∑ x, posLaw w c z t x * 1 = (1 - c) ^ t := by
      rw [Finset.sum_congr rfl fun x _ => h3 x, ih, ← Finset.sum_mul, hw1, one_mul]
    have h5 : ∑ x, posLaw w c z t x * 1 = (1 - c) ^ t := by rw [Finset.sum_congr rfl fun x _ => h3 x, ih]
    have h6 : ∑ x, posLaw w c z (t + 1) x * 1 = ∑ x, posLaw w c z (t + 1) x := Finset.sum_congr rfl fun x _ => h2 x
    have h7 : ∑ x, posLaw w c z (t + 1) x * 1 = (1 / 2 - c) * (1 - c) ^ t + 1 / 2 * (1 - c) ^ t := by
      refine h1.trans ?_
      show (1 / 2 - c) * ∑ x, posLaw w c z t x * 1 + 1 / 2 * ∑ e, w e * ∑ x, posLaw w c z t x * 1 =
        (1 / 2 - c) * (1 - c) ^ t + 1 / 2 * (1 - c) ^ t
      rw [h4, h5]
    rw [← h6, h7, pow_succ]
    ring

/-! ## One gate that leaves a set -/

/-- The mean over the outcomes of a gate that leaves a set of the family: a factor `κ`. -/
theorem hit_sum (hq : 1 < q) {ε κ : ℝ} (hκ : growRate q * (1 + ε) ^ 2 ≤ κ) {e : Gate n} {D : ι → Finset (Fin n)}
    (hD : FamDisjoint D) {a : ι} (ha : Splits e (D a)) {P : (ι → Fin n) → ℝ} (hP : ∀ x, 0 ≤ P x) :
    ∑ o : Outcome, freeRate q o * (1 + ε) ^ 2 * ∑ x, P x * gated (shrink q) (stepAll e o D) x ≤
      κ * ((∑ x, P x * fam (shrink q) D x + ∑ x, P x * fam (shrink q) D (exchAll e x)) / 2) := by
  have hθ := (shrink_pos hq).le
  obtain ⟨S, hS⟩ : ∃ S, S = (∑ x, P x * fam (shrink q) D x + ∑ x, P x * fam (shrink q) D (exchAll e x)) / 2 :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact div_nonneg (add_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (fam_nonneg hθ D x))
      (Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (fam_nonneg hθ D _))) zero_le_two
  have h1 : ∑ o : Outcome, freeRate q o * (1 + ε) ^ 2 * ∑ x, P x * gated (shrink q) (stepAll e o D) x =
      (1 + ε) ^ 2 * ∑ x, P x * ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x := by
    have k1 : ∀ x, P x * ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x =
        ∑ o : Outcome, freeRate q o * (P x * gated (shrink q) (stepAll e o D) x) := by
      intro x
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => mul_left_comm _ _ _
    have k2 : ∑ x, P x * ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x =
        ∑ o : Outcome, freeRate q o * ∑ x, P x * gated (shrink q) (stepAll e o D) x := by
      rw [Finset.sum_congr rfl fun x _ => k1 x, Finset.sum_comm]
      exact Finset.sum_congr rfl fun o _ => (Finset.mul_sum _ _ _).symm
    rw [k2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    ring
  have h2 : ∑ x, P x * ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x ≤
      growRate q ^ hitCount e D * S := by
    have k1 : ∀ x, P x * ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x ≤
        growRate q ^ hitCount e D *
          (1 / 2 * (P x * fam (shrink q) D x) + 1 / 2 * (P x * fam (shrink q) D (exchAll e x))) := by
      intro x
      refine (mul_le_mul_of_nonneg_left (one_gate hq hD ha x) (hP x)).trans (le_of_eq ?_)
      show P x * (growRate q ^ hitCount e D * ((fam (shrink q) D x + fam (shrink q) D (exchAll e x)) / 2)) =
        growRate q ^ hitCount e D *
          (1 / 2 * (P x * fam (shrink q) D x) + 1 / 2 * (P x * fam (shrink q) D (exchAll e x)))
      ring
    refine (Finset.sum_le_sum fun x _ => k1 x).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS]
    ring
  have h3 : growRate q ^ hitCount e D ≤ growRate q := by
    calc growRate q ^ hitCount e D ≤ growRate q ^ 1 :=
          pow_le_pow_of_le_one (growRate_pos hq).le (growRate_lt_one hq).le (one_le_hitCount ha)
      _ = growRate q := pow_one _
  have h4 : 0 ≤ (1 + ε) ^ 2 := sq_nonneg (1 + ε)
  rw [h1, ← hS]
  calc (1 + ε) ^ 2 * ∑ x, P x * ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x
      ≤ (1 + ε) ^ 2 * (growRate q ^ hitCount e D * S) := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ (1 + ε) ^ 2 * (growRate q * S) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hS0) h4
    _ = growRate q * (1 + ε) ^ 2 * S := by ring
    _ ≤ κ * S := mul_le_mul_of_nonneg_right hκ hS0

/-! ## Growth -/

/-- The average over the edge of the bounds for the two kinds of edges. -/
theorem average_bound (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {κ c A s : ℝ} (hκ1 : κ ≤ 1) (hA : 0 ≤ A)
    {B h : Edge n → ℝ} (hB : ∀ e, 0 ≤ B e) (hh : ∀ e, 0 ≤ h e) (hs : s ≤ ∑ e, w e * h e) (hc : c = (1 - κ) * s / 2) :
    ∑ e, w e * ((1 - (1 - κ) * h e) * ((A + B e) / 2)) ≤ (1 / 2 - c) * A + 1 / 2 * ∑ e, w e * B e := by
  have h1 : ∀ e, w e * ((1 - (1 - κ) * h e) * ((A + B e) / 2)) ≤
      A / 2 * w e + 1 / 2 * (w e * B e) - (1 - κ) * A / 2 * (w e * h e) := by
    intro e
    have k : 0 ≤ w e * ((1 - κ) * h e * B e) :=
      mul_nonneg (hw0 e) (mul_nonneg (mul_nonneg (by linarith) (hh e)) (hB e))
    have k2 : A / 2 * w e + 1 / 2 * (w e * B e) - (1 - κ) * A / 2 * (w e * h e) -
        w e * ((1 - (1 - κ) * h e) * ((A + B e) / 2)) = w e * ((1 - κ) * h e * B e) / 2 := by ring
    linarith
  have h2 : ∑ e, (A / 2 * w e + 1 / 2 * (w e * B e) - (1 - κ) * A / 2 * (w e * h e)) =
      A / 2 + 1 / 2 * ∑ e, w e * B e - (1 - κ) * A / 2 * ∑ e, w e * h e := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw1,
      mul_one]
  have h3 : 0 ≤ (1 - κ) * A / 2 := div_nonneg (mul_nonneg (by linarith) hA) zero_le_two
  have h4 : (1 - κ) * A / 2 * s ≤ (1 - κ) * A / 2 * ∑ e, w e * h e := mul_le_mul_of_nonneg_left hs h3
  have h5 : (1 / 2 - c) * A = A / 2 - (1 - κ) * A / 2 * s := by
    rw [hc]
    ring
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [h2, h5]
  linarith

/-- The induction step of `growth_mean`, for one given first edge. -/
theorem growth_edge (hq : 1 < q) {ε κ : ℝ} (hε : 0 ≤ ε) (hκ : growRate q * (1 + ε) ^ 2 ≤ κ) (z : ι → Fin n) (C : ℕ)
    {t : ℕ} {P : (ι → Fin n) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (ih : ∀ (Λ : (Config n → ℝ) →ₗ[ℝ] ℝ) (K : ℝ), 0 ≤ K → Good q ε K Λ → ∀ D : ι → Finset (Fin n),
      schedSum w t (famSum q z C Λ D) ≤ K * ∑ x, P x * gated (shrink q) D x)
    {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K) (hΛ : Good q ε K Λ) {D : ι → Finset (Fin n)} (hD : FamDisjoint D)
    (e : Gate n) :
    schedSum w t (fun W => famSum q z C Λ D (e :: W)) ≤
      K * ((1 - (1 - κ) * hitInd e D) *
        ((∑ x, P x * fam (shrink q) D x + ∑ x, P x * fam (shrink q) D (exchAll e x)) / 2)) := by
  by_cases hex : ∃ a, Splits e (D a)
  · have hh : hitInd e D = 1 := indic_of hex
    obtain ⟨a, ha⟩ := hex
    have h1 : schedSum w t (fun W => famSum q z C Λ D (e :: W)) =
        ∑ o : Outcome, schedSum w t (famSum q z C (Λ ∘ₗ rateMul q e o ∘ₗ gateAvg q e) (stepAll e o D)) :=
      (schedSum_congr w t fun W => famSum_cons q z C Λ hD e W).trans
        (schedSum_sum w t fun (o : Outcome) W => famSum q z C (Λ ∘ₗ rateMul q e o ∘ₗ gateAvg q e) (stepAll e o D) W)
    have h2 : ∀ o : Outcome,
        schedSum w t (famSum q z C (Λ ∘ₗ rateMul q e o ∘ₗ gateAvg q e) (stepAll e o D)) ≤
          K * (freeRate q o * (1 + ε) ^ 2 * ∑ x, P x * gated (shrink q) (stepAll e o D) x) := by
      intro o
      refine (ih (Λ ∘ₗ rateMul q e o ∘ₗ gateAvg q e) (K * (freeRate q o * (1 + ε) ^ 2))
        (mul_nonneg hK (mul_nonneg (freeRate_nonneg hq o) (sq_nonneg (1 + ε)))) (Good.hit hq hΛ hK hε e o)
        (stepAll e o D)).trans (le_of_eq ?_)
      exact mul_assoc _ _ _
    have h3 := mul_le_mul_of_nonneg_left (hit_sum hq hκ hD ha hP) hK
    have h4 : 1 - (1 - κ) * hitInd e D = κ := by
      rw [hh]
      ring
    rw [h1, h4]
    refine (Finset.sum_le_sum fun o _ => h2 o).trans ?_
    rw [← Finset.mul_sum]
    exact h3
  · have hh : hitInd e D = 0 := indic_of_not hex
    have hns : ∀ l, ¬Splits e (D l) := fun l hl => hex ⟨l, hl⟩
    have h1 : schedSum w t (fun W => famSum q z C Λ D (e :: W)) = schedSum w t (famSum q z C (Λ ∘ₗ gateAvg q e) D) :=
      schedSum_congr w t fun W => famSum_cons_free q z C Λ hD hns W
    have h2 := ih (Λ ∘ₗ gateAvg q e) K hK (Good.gate hq hΛ hK hε e) D
    have h3 : ∀ x, fam (shrink q) D (exchAll e x) = fam (shrink q) D x := fun x =>
      (rest_eq (S := univ) (fun l _ => hns l) (shrink q) x).2
    have h4 : ∑ x, P x * fam (shrink q) D (exchAll e x) = ∑ x, P x * fam (shrink q) D x :=
      Finset.sum_congr rfl fun x _ => congrArg (fun r : ℝ => P x * r) (h3 x)
    have h5 : ∑ x, P x * gated (shrink q) D x = ∑ x, P x * fam (shrink q) D x :=
      Finset.sum_congr rfl fun x _ => congrArg (fun r : ℝ => P x * r) (gated_of hD (shrink q) x)
    rw [h5] at h2
    rw [h1, hh, h4]
    refine h2.trans (le_of_eq ?_)
    ring

/-- **Tracked sets grow** (Steps 2 and 3 of `r4_labels.md`, random edges). -/
theorem growth_mean (hq : 1 < q) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {lam : ℝ}
    (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW w A) {ε κ c : ℝ} (hε : 0 ≤ ε)
    (hκ : growRate q * (1 + ε) ^ 2 ≤ κ) (hκ1 : κ ≤ 1) (hc : c = (1 - κ) * (lam * (Fintype.card ι : ℝ) / 2) / 2)
    (hc1 : c ≤ 1 / 2) (z : ι → Fin n) (C : ℕ) (t : ℕ) :
    ∀ (Λ : (Config n → ℝ) →ₗ[ℝ] ℝ) (K : ℝ), 0 ≤ K → Good q ε K Λ → ∀ D : ι → Finset (Fin n),
      schedSum w t (famSum q z C Λ D) ≤ K * ∑ x, posLaw w c z t x * gated (shrink q) D x := by
  have hθ := (shrink_pos hq).le
  induction t with
  | zero =>
    intro Λ K hK hΛ D
    have h1 : schedSum w 0 (famSum q z C Λ D) = famSum q z C Λ D [] := schedSum_zero w _
    have h2 : famSum q z C Λ D [] = score 1 (shrink q) z C [] () D * Λ (fun _ => 1) :=
      sum_outs_nil fun ω => score 1 (shrink q) z C [] ω D * Λ (chance q [] ω)
    have h3 : ∑ x, posLaw w c z 0 x * gated (shrink q) D x = ∑ x, law z [] x * gated (shrink q) D x :=
      Finset.sum_congr rfl fun x _ => congrArg (fun r : ℝ => r * gated (shrink q) D x) (posLaw_zero w c z x)
    rw [h1, h2, h3]
    exact growth_nil hθ hK hΛ z C () D
  | succ t ih =>
    intro Λ K hK hΛ D
    have hP := posLaw_nonneg hw0 hc1 z t
    by_cases hgood : FamDisjoint D ∧ ∀ l, D l ≠ ∅ ∧ D l ≠ univ
    · obtain ⟨hD, hD'⟩ := hgood
      obtain ⟨A, hA⟩ : ∃ A, A = ∑ x, posLaw w c z t x * fam (shrink q) D x := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B : Edge n → ℝ, ∀ e, B e = ∑ x, posLaw w c z t x * fam (shrink q) D (exchAll (toGate e) x) :=
        ⟨_, fun _ => rfl⟩
      have hA0 : 0 ≤ A := by
        rw [hA]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (fam_nonneg hθ D x)
      have hB0 : ∀ e, 0 ≤ B e := by
        intro e
        rw [hB e]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (fam_nonneg hθ D _)
      have h1 : ∀ e : Edge n, w e * schedSum w t (fun W => famSum q z C Λ D (toGate e :: W)) ≤
          K * (w e * ((1 - (1 - κ) * hitInd (toGate e) D) * ((A + B e) / 2))) := by
        intro e
        have k := growth_edge hq hε hκ z C hP ih hK hΛ hD (toGate e)
        rw [← hA, ← hB e] at k
        refine (mul_le_mul_of_nonneg_left k (hw0 e)).trans (le_of_eq ?_)
        exact mul_left_comm _ _ _
      have h2 := average_bound hw0 hw1 (κ := κ) (c := c) hκ1 hA0 hB0 (fun e => hitInd_nonneg (toGate e) D)
        (sum_cutInd_ge hw0 hcut hD hD') hc
      have h3 : ∑ x, posLaw w c z (t + 1) x * gated (shrink q) D x = (1 / 2 - c) * A + 1 / 2 * ∑ e, w e * B e := by
        have k1 : ∑ x, posLaw w c z (t + 1) x * gated (shrink q) D x =
            ∑ x, posLaw w c z (t + 1) x * fam (shrink q) D x :=
          Finset.sum_congr rfl fun x _ => congrArg (fun r : ℝ => posLaw w c z (t + 1) x * r) (gated_of hD (shrink q) x)
        have k2 : ∑ e, w e * B e =
            ∑ e, w e * ∑ x, posLaw w c z t x * fam (shrink q) D (exchAll (toGate e) x) :=
          Finset.sum_congr rfl fun e _ => congrArg (fun r : ℝ => w e * r) (hB e)
        rw [k1, sum_posLaw_mul, k2, hA]
      rw [schedSum_succ, h3]
      refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h2 hK
    · rw [schedSum_eq_zero w (t + 1) fun W => famSum_eq_zero q z C Λ hgood W]
      exact mul_nonneg hK (Finset.sum_nonneg fun x _ =>
        mul_nonneg (posLaw_nonneg hw0 hc1 z (t + 1) x) (gated_nonneg hθ D x))

/-! ## The probability of small blocks -/

/-- The start with single sites: only the tuple `y` itself has a weight, which is at most one. -/
theorem sum_start_le {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {P : (ι → Fin n) → ℝ} (hP : ∀ x, 0 ≤ P x) (y : ι → Fin n) :
    ∑ x, P x * gated θ (fun l => {y l}) x ≤ P y := by
  have h1 : ∀ x ∈ (univ : Finset (ι → Fin n)), x ≠ y → P x * gated θ (fun l => {y l}) x = 0 := by
    intro x _ hx
    obtain ⟨l, hl⟩ : ∃ l, x l ≠ y l := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have h2 : fam θ (fun l => {y l}) x = 0 := by
      have h3 : x l ∉ ({y l} : Finset (Fin n)) := fun h4 => hl (Finset.mem_singleton.1 h4)
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      show θ ^ ({y l} : Finset (Fin n)).card * mark {y l} (x l) = 0
      rw [mark_of_notMem h3, mul_zero]
    unfold gated
    rw [h2, mul_zero, mul_zero]
  rw [Finset.sum_eq_single y h1 fun h => absurd (Finset.mem_univ y) h]
  have h3 : fam θ (fun l => {y l}) y ≤ 1 := by
    refine Finset.prod_le_one₀ (fun l _ => wt_nonneg hθ _ _) fun l _ => ?_
    show θ ^ ({y l} : Finset (Fin n)).card * mark {y l} (y l) ≤ 1
    rw [mark_of_mem (Finset.mem_singleton_self (y l)), Finset.card_singleton, pow_one, mul_one]
    exact hθ1
  calc P y * gated θ (fun l => {y l}) y ≤ P y * 1 := mul_le_mul_of_nonneg_left ((gated_le hθ _ y).trans h3) (hP y)
    _ = P y := mul_one _

/-- For one word: sites in different small blocks come from a surviving family that starts with single sites. -/
theorem small_le_famSum (hq : 1 < q) {ε K : ℝ} {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} (hΛ : Good q ε K Λ) (z : ι → Fin n)
    (C : ℕ) (W : List (Gate n)) :
    (shrink q ^ C) ^ Fintype.card ι *
        ∑ ω : Outs W, indic (SmallApart C (endLabels W ω id) z) * Λ (chance q W ω) ≤
      ∑ y : ι → Fin n, famSum q z C Λ (fun a => {y a}) W := by
  have hθ := (shrink_pos hq).le
  have hθ1 := (shrink_lt_one hq).le
  have hpos : ∀ ω : Outs W, 0 ≤ Λ (chance q W ω) := fun ω => hΛ.nonneg (chance q W ω) (chance_nonneg hq W ω)
  have h1 : ∀ ω : Outs W, (shrink q ^ C) ^ Fintype.card ι *
      (indic (SmallApart C (endLabels W ω id) z) * Λ (chance q W ω)) ≤
      ∑ y : ι → Fin n, score 1 (shrink q) z C W ω (fun a => {y a}) * Λ (chance q W ω) := by
    intro ω
    have hnn : ∀ y ∈ (univ : Finset (ι → Fin n)),
        0 ≤ score 1 (shrink q) z C W ω (fun a => {y a}) * Λ (chance q W ω) := fun y _ =>
      mul_nonneg (score_nonneg zero_le_one hθ z C W ω _) (hpos ω)
    by_cases hs : SmallApart C (endLabels W ω id) z
    · obtain ⟨y, hy⟩ := exists_survives W ω hs
      rw [indic_of hs, one_mul]
      refine (mul_le_mul_of_nonneg_right (le_score_one hθ hθ1 hy) (hpos ω)).trans ?_
      exact Finset.single_le_sum
        (f := fun y : ι → Fin n => score 1 (shrink q) z C W ω (fun a => {y a}) * Λ (chance q W ω)) hnn
        (Finset.mem_univ y)
    · rw [indic_of_not hs, zero_mul, mul_zero]
      exact Finset.sum_nonneg hnn
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun ω _ => h1 ω).trans (le_of_eq Finset.sum_comm)

/-- **The probability that different sites `z` lie in different small blocks** after `t` random edges, for start labels
that are almost forgotten. -/
theorem tracked_mean (hq : 1 < q) (hn : 2 ≤ n) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {lam : ℝ}
    (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW w A) {ε κ K : ℝ} (hε : 0 ≤ ε)
    (hκ : growRate q * (1 + ε) ^ 2 ≤ κ) (hκ1 : κ ≤ 1) (hK : 0 ≤ K) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} (hΛ : Good q ε K Λ)
    {z : ι → Fin n} (hz : Function.Injective z) (C t : ℕ) :
    (shrink q ^ C) ^ Fintype.card ι * schedSum w t (fun W =>
        ∑ ω : Outs W, indic (SmallApart C (endLabels W ω id) z) * Λ (chance q W ω)) ≤
      K * (1 - (1 - κ) * (lam * (Fintype.card ι : ℝ) / 2) / 2) ^ t := by
  have hθ := (shrink_pos hq).le
  have hθ1 := (shrink_lt_one hq).le
  have hκ0 : 0 ≤ κ := (mul_nonneg (growRate_pos hq).le (sq_nonneg (1 + ε))).trans hκ
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - κ) * (lam * (Fintype.card ι : ℝ) / 2) / 2 := ⟨_, rfl⟩
  have hc1 : c ≤ 1 / 2 := by
    have k1 := lam_card_le hw0 hw1 hn hcut hz
    have k2 : (1 - κ) * (lam * (Fintype.card ι : ℝ) / 2) ≤ (1 - κ) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hc]
    linarith
  have h1 : ∀ y : ι → Fin n, schedSum w t (famSum q z C Λ fun a => {y a}) ≤ K * posLaw w c z t y := fun y =>
    (growth_mean hq hw0 hw1 hcut hε hκ hκ1 hc hc1 z C t Λ K hK hΛ fun a => {y a}).trans
      (mul_le_mul_of_nonneg_left (sum_start_le hθ hθ1 (posLaw_nonneg hw0 hc1 z t) y) hK)
  rw [← hc, ← schedSum_const_mul]
  refine (schedSum_mono hw0 t fun W => small_le_famSum hq hΛ z C W).trans ?_
  rw [schedSum_sum w t fun (y : ι → Fin n) W => famSum q z C Λ (fun a => {y a}) W]
  refine (Finset.sum_le_sum fun y _ => h1 y).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, sum_posLaw hw1]

end Families

end BlockEquilibration.Collision.LooseMean

end
