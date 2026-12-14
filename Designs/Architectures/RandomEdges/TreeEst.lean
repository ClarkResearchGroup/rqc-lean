import Architectures.RandomEdges.TreeStar

/-!
# Established sites stay weakly good; a filled star switches its centre on

Setting of `Architectures/RandomEdges/TreeStar.lean`: `T : IsDaryTree d H root par ht`, `2 ≤ n`, `2 ≤ q`,
`p = coefP q ≥ 4/5`. The chain of a site `z` runs along i.i.d. words `γ` of own gates of `z` (law
`ownW q root par z`); `pathOf root par z γ D₀ s` is its configuration after the first `min s L` gates of `γ`.
A star is a site of height `1`; `starsOf par ht z` is the set of stars in the subtree of `z`.

## Main definitions (namespace `StrongDesign`)

* `wkAt root par d a b j x D`: `x` (of height `j`) is weakly good at `D` with star threshold `a / b`: a star has at
  most `(a / b) d` inactive leaves, a site of height `≥ 2` has at least `(11/20) d` weakly good children.
* `estBy root par d j x P s`: `x` is established by step `s` along the path `P`: a star has had at most `(9/20) d`
  inactive leaves at some step `≤ s`, a site of height `≥ 2` has at least `(11/20) d` established children.
* `pathOf`, `starsOf`; the events `persistEv` (some star is good at a step and has more than `d / 2` inactive leaves
  at a later step) and `riseEv d a b a' b'` (some star with `b · inact ≤ a d` at the start later has
  `b' · inact > a' d`).

## Main results

* `estBy_mono` (in the step), `wkAt_mono` (in the configuration), `wkAt_of_le` (in the threshold).
* `IsDaryTree.persistEv_le`: the probability of `persistEv` is at most
  `#stars · (1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ (d / 2 + 1)))`.
* `IsDaryTree.riseEv_half_le`, `IsDaryTree.riseEv_mid_le`: the probabilities of `riseEv d 1 2 11 20` and
  `riseEv d 11 20 3 5` are at most `#stars · (1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ M))` with
  `M = 11 d / 20 + 1`, resp. `M = 3 d / 5 + 1`.
* `IsDaryTree.wkAt_of_estBy`: outside `persistEv`, `estBy j x path s → wkAt 1 2 j x (path s'')` for `s ≤ s'' ≤ L`.
  `IsDaryTree.wkAt_of_not_riseEv`: outside `riseEv d a b a' b'`, `wkAt a b j x D₀ → wkAt a' b' j x (path s'')`.
* `IsDaryTree.star_off_le` (activity of a star): in the chain of a star `y`, for `100 ≤ d`, the probability that
  `y` is inactive after `m` own gates is at most
  `7/25 + (3/5) ^ m + (2 ^ (starInact y D₀ + 1) / 2 ^ (3 d / 5 + 1) + 2 (1 - p) m / (#(ownEdges y) 2 ^ (3 d / 5 + 1)))`;
  `IsDaryTree.star_off_take_le`: the same for the first `m ≤ L` gates of a word of length `L`, with `L` in the
  last term.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Definitions -/

open Classical in
/-- Weakly good at a configuration, with star threshold `a / b`: a star has at most `(a / b) d` inactive leaves;
a site of height `≥ 2` has at least `(11/20) d` weakly good children. The first argument is the height. -/
def wkAt (root : Fin n) (par : Fin n → Fin n) (d a b : ℕ) : ℕ → Fin n → Finset (Fin n) → Prop
  | 0, _, _ => True
  | 1, y, D => b * starInact root par y D ≤ a * d
  | (j + 2), z, D =>
    11 * d ≤ 20 * ((daryChildren root par z).filter fun c => wkAt root par d a b (j + 1) c D).card

open Classical in
/-- Established by step `s` along a path `P` of configurations: a star has had at most `(9/20) d` inactive
leaves at some step `≤ s`; a site of height `≥ 2` has at least `(11/20) d` children established by step `s`. -/
def estBy (root : Fin n) (par : Fin n → Fin n) (d : ℕ) : ℕ → Fin n → (ℕ → Finset (Fin n)) → ℕ → Prop
  | 0, _, _, _ => True
  | 1, y, P, s => ∃ s' ≤ s, 20 * starInact root par y (P s') ≤ 9 * d
  | (j + 2), z, P, s =>
    11 * d ≤ 20 * ((daryChildren root par z).filter fun c => estBy root par d (j + 1) c P s).card

/-- The path of the chain of `z` along `γ` from `D₀`: the configuration after the first `min s L` gates. -/
def pathOf (root : Fin n) (par : Fin n → Fin n) (z : Fin n) {L : ℕ} (γ : Fin L → OwnGate root par z)
    (D₀ : Finset (Fin n)) (s : ℕ) : Finset (Fin n) :=
  localRun root par z (wordTake γ (min s L) (min_le_right s L)) D₀

/-- The stars (sites of height `1`) in the subtree of `z`. -/
def starsOf (par : Fin n → Fin n) (ht : Fin n → ℕ) (z : Fin n) : Finset (Fin n) :=
  (darySub par z).filter fun y => ht y = 1

/-- Some star of the subtree of `z` has at most `9 d / 20` inactive leaves at a step `s'` and more than `d / 2` at a
step `s''` with `s' ≤ s'' ≤ L`. -/
def persistEv (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (d : ℕ) (z : Fin n) (D₀ : Finset (Fin n))
    (L : ℕ) : Set (Fin L → OwnGate root par z) :=
  {γ | ∃ y ∈ starsOf par ht z, ∃ s' s'', s' ≤ s'' ∧ s'' ≤ L ∧
    20 * starInact root par y (pathOf root par z γ D₀ s') ≤ 9 * d ∧
    d < 2 * starInact root par y (pathOf root par z γ D₀ s'')}

/-- Some star of the subtree of `z` with `b · inact ≤ a d` at the start has `a' d < b' · inact` at some step `≤ L`. -/
def riseEv (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (d a b a' b' : ℕ) (z : Fin n)
    (D₀ : Finset (Fin n)) (L : ℕ) : Set (Fin L → OwnGate root par z) :=
  {γ | ∃ y ∈ starsOf par ht z, b * starInact root par y D₀ ≤ a * d ∧
    ∃ s ≤ L, a' * d < b' * starInact root par y (pathOf root par z γ D₀ s)}

theorem mem_starsOf {z y : Fin n} : y ∈ starsOf par ht z ↔ y ∈ darySub par z ∧ ht y = 1 := by
  unfold starsOf
  rw [mem_filter]

theorem localRun_wordTake_congr {z : Fin n} {L : ℕ} (γ : Fin L → OwnGate root par z) (D : Finset (Fin n))
    {k k' : ℕ} (h : k = k') (hk : k ≤ L) (hk' : k' ≤ L) :
    localRun root par z (wordTake γ k hk) D = localRun root par z (wordTake γ k' hk') D := by
  subst h
  rfl

theorem pathOf_eq {z : Fin n} {L : ℕ} (γ : Fin L → OwnGate root par z) (D₀ : Finset (Fin n)) {s : ℕ}
    (hs : s ≤ L) : pathOf root par z γ D₀ s = localRun root par z (wordTake γ s hs) D₀ :=
  localRun_wordTake_congr γ D₀ (min_eq_left hs) _ _

/-! ## Monotonicity -/

theorem card_filter_le_of_imp {s : Finset (Fin n)} {p p' : Fin n → Prop} [DecidablePred p] [DecidablePred p']
    (h : ∀ c ∈ s, p c → p' c) : #(s.filter p) ≤ #(s.filter p') :=
  card_le_card fun c hc => by
    rw [mem_filter] at hc ⊢
    exact ⟨hc.1, h c hc.1 hc.2⟩

theorem starInact_anti {y : Fin n} {D D' : Finset (Fin n)} (h : D ⊆ D') :
    starInact root par y D' ≤ starInact root par y D :=
  card_filter_le_of_imp fun _ _ hc hcD => hc (h hcD)

open Classical in
/-- `estBy` is monotone in the step. -/
theorem estBy_mono (root : Fin n) (par : Fin n → Fin n) (d : ℕ) (P : ℕ → Finset (Fin n)) {s t : ℕ}
    (hst : s ≤ t) : ∀ (j : ℕ) (x : Fin n), estBy root par d j x P s → estBy root par d j x P t
  | 0, _, _ => trivial
  | 1, x, h => by
    simp only [estBy] at h ⊢
    obtain ⟨s', hs', h⟩ := h
    exact ⟨s', hs'.trans hst, h⟩
  | j + 2, x, h => by
    simp only [estBy] at h ⊢
    exact h.trans (Nat.mul_le_mul_left 20
      (card_filter_le_of_imp fun c _ hc => estBy_mono root par d P hst (j + 1) c hc))

open Classical in
/-- `wkAt` is monotone in the configuration. -/
theorem wkAt_mono (root : Fin n) (par : Fin n → Fin n) (d a b : ℕ) {D D' : Finset (Fin n)} (hD : D ⊆ D') :
    ∀ (j : ℕ) (x : Fin n), wkAt root par d a b j x D → wkAt root par d a b j x D'
  | 0, _, _ => trivial
  | 1, x, h => by
    simp only [wkAt] at h ⊢
    exact (Nat.mul_le_mul_left b (starInact_anti hD)).trans h
  | j + 2, x, h => by
    simp only [wkAt] at h ⊢
    exact h.trans (Nat.mul_le_mul_left 20
      (card_filter_le_of_imp fun c _ hc => wkAt_mono root par d a b hD (j + 1) c hc))

open Classical in
/-- `wkAt` is monotone in the threshold: `a / b ≤ a' / b'`. -/
theorem wkAt_of_le (root : Fin n) (par : Fin n → Fin n) (d : ℕ) {a b a' b' : ℕ} (hb : 0 < b)
    (hab : a * b' ≤ a' * b) (D : Finset (Fin n)) :
    ∀ (j : ℕ) (x : Fin n), wkAt root par d a b j x D → wkAt root par d a' b' j x D
  | 0, _, _ => trivial
  | 1, x, h => by
    simp only [wkAt] at h ⊢
    refine Nat.le_of_mul_le_mul_left ?_ hb
    calc b * (b' * starInact root par x D) = b' * (b * starInact root par x D) := by ring
      _ ≤ b' * (a * d) := Nat.mul_le_mul_left b' h
      _ = (a * b') * d := by ring
      _ ≤ (a' * b) * d := Nat.mul_le_mul_right d hab
      _ = b * (a' * d) := by ring
  | j + 2, x, h => by
    simp only [wkAt] at h ⊢
    exact h.trans (Nat.mul_le_mul_left 20
      (card_filter_le_of_imp fun c _ hc => wkAt_of_le root par d hb hab D (j + 1) c hc))

theorem wkAt_half_mid (D : Finset (Fin n)) (j : ℕ) (x : Fin n) (h : wkAt root par d 1 2 j x D) :
    wkAt root par d 11 20 j x D :=
  wkAt_of_le root par d (by norm_num) (by norm_num) D j x h

theorem wkAt_mid_wide (D : Finset (Fin n)) (j : ℕ) (x : Fin n) (h : wkAt root par d 11 20 j x D) :
    wkAt root par d 3 5 j x D :=
  wkAt_of_le root par d (by norm_num) (by norm_num) D j x h

/-! ## Generic facts on chains driven by words -/

section Generic

variable {S α : Type*}

/-- The chain `step` with a flag that records whether the predicate `P` has held (after a step). -/
def flagStep (step : S → α → S) (P : S → Prop) [DecidablePred P] (s : S × Bool) (x : α) : S × Bool :=
  (step s.1 x, s.2 || decide (P (step s.1 x)))

theorem wordRun_flagStep_fst (step : S → α → S) (P : S → Prop) [DecidablePred P] {T : ℕ} (s : S × Bool)
    (ω : Fin T → α) : (Rqc.wordRun (flagStep step P) s ω).1 = Rqc.wordRun step s.1 ω := by
  induction T generalizing s with
  | zero => rfl
  | succ T ih =>
    rw [Rqc.wordRun_succ (flagStep step P), Rqc.wordRun_succ step, ih]
    rfl

/-- If `P` held after a prefix of length `j ≤ k`, the flag is set after the prefix of length `k`. -/
theorem flag_of_prefix (step : S → α → S) (P : S → Prop) [DecidablePred P] :
    ∀ {T : ℕ} (s : S) (b : Bool) (ω : Fin T → α) (k : ℕ) (hk : k ≤ T),
      (b = true ∨ ∃ (j : ℕ) (hj : j ≤ k),
        P (Rqc.wordRun step s (fun i : Fin j => ω (Fin.castLE (hj.trans hk) i)))) →
      (Rqc.wordRun (flagStep step P) (s, b || decide (P s)) (fun i : Fin k => ω (Fin.castLE hk i))).2 = true := by
  intro T
  induction T with
  | zero =>
    intro s b ω k hk h
    obtain rfl : k = 0 := by omega
    rw [Rqc.wordRun_zero]
    rcases h with h | ⟨j, hj, h⟩
    · simp [h]
    · obtain rfl : j = 0 := by omega
      rw [Rqc.wordRun_zero] at h
      simp [h]
  | succ T ih =>
    intro s b ω k hk h
    cases k with
    | zero =>
      rw [Rqc.wordRun_zero]
      rcases h with h | ⟨j, hj, h⟩
      · simp [h]
      · obtain rfl : j = 0 := by omega
        rw [Rqc.wordRun_zero] at h
        simp [h]
    | succ k =>
      rw [Rqc.prefix_succ_eq_cons ω (by omega : k ≤ T) hk, Rqc.wordRun_cons]
      have hst : flagStep step P (s, b || decide (P s)) (ω 0) =
          (step s (ω 0), (b || decide (P s)) || decide (P (step s (ω 0)))) := rfl
      rw [hst]
      refine ih (step s (ω 0)) (b || decide (P s)) (Fin.tail ω) k (by omega) ?_
      rcases h with h | ⟨j, hj, h⟩
      · left
        simp [h]
      · cases j with
        | zero =>
          left
          rw [Rqc.wordRun_zero] at h
          simp [h]
        | succ j =>
          right
          refine ⟨j, by omega, ?_⟩
          rw [Rqc.prefix_succ_eq_cons ω (by omega : j ≤ T), Rqc.wordRun_cons] at h
          exact h

/-- Without a visit to `Tg`, the stopped chain is the chain, and it ends outside `Tg`. -/
theorem wordRun_stopStep_of_not_visits (step : S → α → S) (Tg : Set S) {T : ℕ} (s : S) (ω : Fin T → α)
    (h : ¬ Rqc.wordVisits step Tg s ω) :
    Rqc.wordRun (stopStep step Tg) s ω = Rqc.wordRun step s ω ∧ Rqc.wordRun step s ω ∉ Tg := by
  induction T generalizing s with
  | zero => exact ⟨rfl, h⟩
  | succ T ih =>
    rw [Rqc.wordVisits_succ, not_or] at h
    rw [Rqc.wordRun_succ (stopStep step Tg), Rqc.wordRun_succ step, stopStep_of_not_mem step h.1]
    exact ih _ _ h.2

/-- A union bound over a finite family, with a common bound. -/
theorem wordProb_exists_le [Fintype α] {ι : Type*} {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x) {L : ℕ} (s : Finset ι)
    (Q : ι → (Fin L → α) → Prop) {B : ℝ} (hB : ∀ i ∈ s, Rqc.wordProb π L {ω | Q i ω} ≤ B) :
    Rqc.wordProb π L {ω | ∃ i ∈ s, Q i ω} ≤ #s * B := by
  have hset : {ω | ∃ i ∈ s, Q i ω} = ⋃ i ∈ s, {ω | Q i ω} := by
    ext ω
    simp
  rw [hset]
  refine (Rqc.wordProb_biUnion_le hπ0 s _).trans ?_
  refine (sum_le_card_nsmul s _ B hB).trans ?_
  rw [nsmul_eq_mul]

end Generic

/-! ## The drift of `lyapA` under one own gate -/

theorem lyapA_le (y : Fin n) (M : ℕ) (D : Finset (Fin n)) :
    lyapA root par y M D ≤ 2 ^ (starInact root par y D + 1) / 2 ^ M := by
  unfold lyapA
  have hpow : (2 : ℝ) ^ (starInact root par y D + 1) / 2 ^ M = 2 * (2 ^ starInact root par y D / 2 ^ M) := by
    rw [pow_succ]
    ring
  rw [hpow]
  have : (0 : ℝ) ≤ 2 ^ starInact root par y D / 2 ^ M := by positivity
  split_ifs <;> linarith

theorem pow_div_le_pow_div {i i' M : ℕ} (h : i ≤ i') : (2 : ℝ) ^ (i + 1) / 2 ^ M ≤ 2 ^ (i' + 1) / 2 ^ M :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

/-- The one-step drift bound in the proof of `star_stays_good`. -/
theorem IsDaryTree.lyapA_drift (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {y z : Fin n} (hy : ht y = 1) (hyz : y ∈ darySub par z) (M : ℕ) (D : Finset (Fin n)) :
    ∑ g, ownW q root par z g * lyapA root par y M (ownStep root par z D g) ≤
      lyapA root par y M D + 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) := by
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  have hE : (0 : ℝ) < #(ownEdges root par z) := by exact_mod_cast (T.ownEdges_nonempty hn z).card_pos
  have hS := star_subset_darySub (root := root) hyz
  rw [T.sum_ownW_ownStep hn q z D]
  have hsum := T.sum_gateDrift_le hy hyz q D (lyapA_local y M)
    (By := if y ∈ D then (1 - coefP q) * (2 ^ starInact root par y D / 2 ^ M) * (2 - 1) else 0)
    (fun c => if y ∈ D ∧ c ∉ D then lyapA root par y M D * (1 - 3 / 2 * coefP q) else 0)
    (by split_ifs
        · exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
        · exact le_rfl)
    (fun e he => T.parent_gateDrift_le hy hS he q (F := lyapA root par y M) (G₁ := fun _ => 0)
      (G₂ := fun D => 2 ^ starInact root par y D / 2 ^ M) (a := 1) (b := 2) (fun D => by simp [lyapA])
      (fun _ _ _ => rfl) (fun D D' h => by simp only [starInact_congr h])
      (by positivity : (0 : ℝ) ≤ 2 ^ starInact root par y D / 2 ^ M) (by norm_num))
    (fun c hc e he => T.child_gateDrift_lyapA hc he hS hq M)
  have key : 2 * (if y ∈ D then (1 - coefP q) * (2 ^ starInact root par y D / 2 ^ M) * (2 - 1) else 0) +
      2 * ∑ c ∈ daryChildren root par y,
        (if y ∈ D ∧ c ∉ D then lyapA root par y M D * (1 - 3 / 2 * coefP q) else 0) ≤
      2 * (1 - coefP q) / 2 ^ M := by
    by_cases hyD : y ∈ D
    · simp only [hyD, true_and, ite_true]
      rw [sum_ite_not_mem_children]
      have hA : lyapA root par y M D = 2 ^ starInact root par y D / 2 ^ M := by simp [lyapA, hyD]
      rw [hA]
      rcases Nat.eq_zero_or_pos (starInact root par y D) with h0 | hpos
      · rw [h0]
        simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
        apply le_of_eq
        ring
      · have hA0 : (0 : ℝ) ≤ 2 ^ starInact root par y D / 2 ^ M := by positivity
        have hi : (1 : ℝ) ≤ starInact root par y D := by exact_mod_cast hpos
        have hR : (0 : ℝ) ≤ 2 * (1 - coefP q) / 2 ^ M := div_nonneg (by linarith) (by positivity)
        nlinarith [mul_nonneg (mul_nonneg hA0 (sub_nonneg.2 hi)) (by linarith : (0 : ℝ) ≤ 3 / 2 * coefP q - 1),
          mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ 5 * coefP q - 4)]
    · simp only [hyD, false_and, ite_false, sum_const_zero, mul_zero, add_zero]
      exact div_nonneg (by linarith) (by positivity)
  have h2 : (∑ e ∈ ownEdges root par z, gateDrift q (darySub par z) D (lyapA root par y M) e) /
      #(ownEdges root par z) ≤ 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) := by
    rw [div_le_iff₀ hE]
    calc _ ≤ _ := hsum.trans key
      _ = 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) * #(ownEdges root par z) := by
        field_simp
  linarith

/-! ## Stars persist after their first good time -/

/-- The potential of the flagged chain: `lyapA` once the flag is set, the constant `C` before. -/
def flagLyap (root : Fin n) (par : Fin n → Fin n) (y : Fin n) (M : ℕ) (C : ℝ) (s : Finset (Fin n) × Bool) : ℝ :=
  if s.2 = true then lyapA root par y M s.1 else C

/-- **A star persists after its first good time.** In the chain of `z` from any `D₀`, the probability that a star
`y` of the subtree of `z` has `20 · inact ≤ 9 d` at a step `s'` and `d < 2 · inact` at a step `s''` with
`s' ≤ s'' ≤ L` is at most `1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ (d / 2 + 1))`. -/
theorem IsDaryTree.star_persists (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {y z : Fin n} (hy : ht y = 1) (hyz : y ∈ darySub par z) (L : ℕ) (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par z) L
        {γ | ∃ s' s'', s' ≤ s'' ∧ s'' ≤ L ∧ 20 * starInact root par y (pathOf root par z γ D₀ s') ≤ 9 * d ∧
          d < 2 * starInact root par y (pathOf root par z γ D₀ s'')} ≤
      1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ (d / 2 + 1)) := by
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  have hE : (0 : ℝ) < #(ownEdges root par z) := by exact_mod_cast (T.ownEdges_nonempty hn z).card_pos
  set M := d / 2 + 1 with hM
  set C : ℝ := 2 ^ (9 * d / 20 + 1) / 2 ^ M with hC
  let P : Finset (Fin n) → Prop := fun D => 20 * starInact root par y D ≤ 9 * d
  let Bad : Set (Finset (Fin n) × Bool) := {s | s.2 = true ∧ M ≤ starInact root par y s.1}
  have hC0 : 0 ≤ C := by positivity
  have hPC : ∀ D, P D → lyapA root par y M D ≤ C := by
    intro D hD
    refine (lyapA_le y M D).trans (pow_div_le_pow_div ?_)
    have hD' : 20 * starInact root par y D ≤ 9 * d := hD
    omega
  have hc0 : (0 : ℝ) ≤ 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) :=
    div_nonneg (by linarith) (by positivity)
  -- the event is a visit of the flagged chain to `Bad`
  have hsub : {γ : Fin L → OwnGate root par z | ∃ s' s'', s' ≤ s'' ∧ s'' ≤ L ∧
      20 * starInact root par y (pathOf root par z γ D₀ s') ≤ 9 * d ∧
        d < 2 * starInact root par y (pathOf root par z γ D₀ s'')} ⊆
      {γ | Rqc.wordVisits (flagStep (ownStep root par z) P) Bad (D₀, false || decide (P D₀)) γ} := by
    rintro γ ⟨s', s'', hs, hs'', hP, hB⟩
    show Rqc.wordVisits (flagStep (ownStep root par z) P) Bad (D₀, false || decide (P D₀)) γ
    rw [Rqc.wordVisits_iff]
    refine ⟨s'', hs'', ?_, ?_⟩
    · refine flag_of_prefix (ownStep root par z) P D₀ false γ s'' hs'' (Or.inr ⟨s', hs, ?_⟩)
      rw [wordRun_ownStep]
      rw [pathOf_eq γ D₀ (hs.trans hs'')] at hP
      exact hP
    · rw [wordRun_flagStep_fst, wordRun_ownStep]
      rw [pathOf_eq γ D₀ hs''] at hB
      show M ≤ starInact root par y (localRun root par z (wordTake γ s'' hs'') D₀)
      omega
  refine (wordProb_mono_set (ownW_nonneg q root par z) hsub).trans ?_
  have hf0 : ∀ s, 0 ≤ flagLyap root par y M C s := by
    intro s
    unfold flagLyap
    split_ifs
    · exact lyapA_nonneg y M _
    · exact hC0
  have hfB : ∀ s ∈ Bad, 1 ≤ flagLyap root par y M C s := by
    rintro ⟨D, b⟩ ⟨hb, hD⟩
    simp only at hb hD
    subst hb
    simp only [flagLyap, ite_true]
    unfold lyapA
    have h1 : (1 : ℝ) ≤ 2 ^ starInact root par y D / 2 ^ M := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hD
    split_ifs <;> nlinarith
  have hf : ∀ s ∉ Bad, ∑ g, ownW q root par z g * flagLyap root par y M C (flagStep (ownStep root par z) P s g) ≤
      flagLyap root par y M C s + 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) := by
    rintro ⟨D, b⟩ _
    cases b with
    | true =>
      have h1 : ∀ g, flagLyap root par y M C (flagStep (ownStep root par z) P (D, true) g) =
          lyapA root par y M (ownStep root par z D g) := fun g => by simp [flagLyap, flagStep]
      simp only [h1]
      have h2 : flagLyap root par y M C (D, true) = lyapA root par y M D := by simp [flagLyap]
      rw [h2]
      exact T.lyapA_drift hn hq hy hyz M D
    | false =>
      have hle : ∀ g, flagLyap root par y M C (flagStep (ownStep root par z) P (D, false) g) ≤ C := by
        intro g
        by_cases hg : P (ownStep root par z D g)
        · have : flagLyap root par y M C (flagStep (ownStep root par z) P (D, false) g) =
              lyapA root par y M (ownStep root par z D g) := by simp [flagLyap, flagStep, hg]
          rw [this]
          exact hPC _ hg
        · have : flagLyap root par y M C (flagStep (ownStep root par z) P (D, false) g) = C := by
            simp [flagLyap, flagStep, hg]
          rw [this]
      have h2 : flagLyap root par y M C (D, false) = C := by simp [flagLyap]
      rw [h2]
      calc ∑ g, ownW q root par z g * flagLyap root par y M C (flagStep (ownStep root par z) P (D, false) g)
          ≤ ∑ g, ownW q root par z g * C :=
            sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hle g) (ownW_nonneg q root par z g)
        _ = C := by rw [← sum_mul, T.sum_ownW hn q z, one_mul]
        _ ≤ C + 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) := le_add_of_nonneg_right hc0
  refine (Rqc.wordProb_wordVisits_le_leak (flagStep (ownStep root par z) P) (ownW_nonneg q root par z)
    (T.sum_ownW hn q z) Bad (flagLyap root par y M C) hc0 hf0 hfB hf L _).trans ?_
  have hstart : flagLyap root par y M C (D₀, false || decide (P D₀)) ≤ C := by
    by_cases h : P D₀
    · have : flagLyap root par y M C (D₀, false || decide (P D₀)) = lyapA root par y M D₀ := by
        simp [flagLyap, h]
      rw [this]
      exact hPC _ h
    · have : flagLyap root par y M C (D₀, false || decide (P D₀)) = C := by simp [flagLyap, h]
      rw [this]
  have hCle : C ≤ 1 / 2 ^ (d / 20) := by
    rw [hC, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hcL : 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) * L =
      2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ M) := by ring
  linarith

/-- **Stars persist (all stars of the subtree).** The probability of `persistEv` is at most
`#(starsOf z) · (1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ (d / 2 + 1)))`. -/
theorem IsDaryTree.persistEv_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (z : Fin n) (L : ℕ) (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par z) L (persistEv root par ht d z D₀ L) ≤
      #(starsOf par ht z) *
        (1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ (d / 2 + 1))) := by
  unfold persistEv
  refine wordProb_exists_le (ownW_nonneg q root par z) (starsOf par ht z)
    (fun y γ => ∃ s' s'', s' ≤ s'' ∧ s'' ≤ L ∧ 20 * starInact root par y (pathOf root par z γ D₀ s') ≤ 9 * d ∧
      d < 2 * starInact root par y (pathOf root par z γ D₀ s'')) ?_
  intro y hy
  obtain ⟨hyz, hy1⟩ := mem_starsOf.1 hy
  exact T.star_persists hn hq hy1 hyz L D₀

/-! ## Stars from a fixed start -/

/-- **A star from a fixed start, generic thresholds.** Let `M ≤ i` whenever `a' d < b' i`, and
`2 ^ (i + 1) / 2 ^ M ≤ B` whenever `b i ≤ a d`. The probability of `riseEv d a b a' b'` is at most
`#(starsOf z) · (B + 2 (1 - p) L / (#(ownEdges z) 2 ^ M))`. -/
theorem IsDaryTree.riseEv_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (z : Fin n) (L : ℕ) (D₀ : Finset (Fin n)) {a b a' b' M : ℕ} {B : ℝ}
    (hM : ∀ i : ℕ, a' * d < b' * i → M ≤ i) (hB : ∀ i : ℕ, b * i ≤ a * d → (2 : ℝ) ^ (i + 1) / 2 ^ M ≤ B)
    (hB0 : 0 ≤ B) :
    Rqc.wordProb (ownW q root par z) L (riseEv root par ht d a b a' b' z D₀ L) ≤
      #(starsOf par ht z) * (B + 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ M)) := by
  have hp1 := Coins.coefP_le_one q
  unfold riseEv
  refine wordProb_exists_le (ownW_nonneg q root par z) (starsOf par ht z)
    (fun y γ => b * starInact root par y D₀ ≤ a * d ∧
      ∃ s ≤ L, a' * d < b' * starInact root par y (pathOf root par z γ D₀ s)) ?_
  intro y hy
  obtain ⟨hyz, hy1⟩ := mem_starsOf.1 hy
  by_cases h0 : b * starInact root par y D₀ ≤ a * d
  · have hsub : {γ : Fin L → OwnGate root par z | b * starInact root par y D₀ ≤ a * d ∧
        ∃ s ≤ L, a' * d < b' * starInact root par y (pathOf root par z γ D₀ s)} ⊆
        {γ | ∃ (k : ℕ) (hk : k ≤ L), M ≤ starInact root par y (localRun root par z (wordTake γ k hk) D₀)} := by
      rintro γ ⟨-, s, hs, h⟩
      rw [pathOf_eq γ D₀ hs] at h
      exact ⟨s, hs, hM _ h⟩
    refine (wordProb_mono_set (ownW_nonneg q root par z) hsub).trans
      ((T.star_stays_good hn hq hy1 hyz M L D₀).trans ?_)
    linarith [hB _ h0]
  · have hemp : {γ : Fin L → OwnGate root par z | b * starInact root par y D₀ ≤ a * d ∧
        ∃ s ≤ L, a' * d < b' * starInact root par y (pathOf root par z γ D₀ s)} = ∅ := by
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h => absurd h h0
    rw [hemp, Rqc.wordProb_empty]
    have hE : (0 : ℝ) < #(ownEdges root par z) := by
      rcases Nat.eq_zero_or_pos #(ownEdges root par z) with h | h
      · exact absurd h (T.ownEdges_nonempty hn z).card_pos.ne'
      · exact_mod_cast h
    have : (0 : ℝ) ≤ 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ M) :=
      div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)
    linarith

/-- **From half good to `11/20`.** The probability that a star of the subtree of `z` with `2 · inact ≤ d` at `D₀`
has `11 d < 20 · inact` at some step `≤ L` is at most
`#(starsOf z) · (1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ (11 d / 20 + 1)))`. -/
theorem IsDaryTree.riseEv_half_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (z : Fin n) (L : ℕ) (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par z) L (riseEv root par ht d 1 2 11 20 z D₀ L) ≤
      #(starsOf par ht z) *
        (1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ (11 * d / 20 + 1))) := by
  refine T.riseEv_le hn hq z L D₀ (fun i h => by omega) (fun i h => ?_) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **From `11/20` to `3/5`.** The probability that a star of the subtree of `z` with `20 · inact ≤ 11 d` at `D₀`
has `3 d < 5 · inact` at some step `≤ L` is at most
`#(starsOf z) · (1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ (3 d / 5 + 1)))`. -/
theorem IsDaryTree.riseEv_mid_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (z : Fin n) (L : ℕ) (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par z) L (riseEv root par ht d 11 20 3 5 z D₀ L) ≤
      #(starsOf par ht z) *
        (1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ (3 * d / 5 + 1))) := by
  refine T.riseEv_le hn hq z L D₀ (fun i h => by omega) (fun i h => ?_) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-! ## Deterministic consequences -/

theorem child_mem_darySub {z x c : Fin n} (hx : x ∈ darySub par z) (hc : c ∈ daryChildren root par x) :
    c ∈ darySub par z :=
  mem_darySub_of_par_mem (by rw [(mem_daryChildren.1 hc).2]; exact hx)

open Classical in
/-- **Established sites stay weakly good.** Outside `persistEv`, for every `x` of height `j` in the subtree of `z`
and all `s ≤ s'' ≤ L`: established by step `s` implies weakly good (threshold `1/2`) at step `s''`. -/
theorem IsDaryTree.wkAt_of_estBy (T : IsDaryTree d H root par ht) {z : Fin n} {L : ℕ}
    {γ : Fin L → OwnGate root par z} {D₀ : Finset (Fin n)} (hγ : γ ∉ persistEv root par ht d z D₀ L)
    {s s'' : ℕ} (hs : s ≤ s'') (hs'' : s'' ≤ L) :
    ∀ (j : ℕ) (x : Fin n), x ∈ darySub par z → ht x = j → estBy root par d j x (pathOf root par z γ D₀) s →
      wkAt root par d 1 2 j x (pathOf root par z γ D₀ s'')
  | 0, _, _, _, _ => trivial
  | 1, x, hx, hhx, h => by
    simp only [estBy] at h
    simp only [wkAt]
    obtain ⟨s', hs', h⟩ := h
    by_contra hcon
    unfold persistEv at hγ
    exact hγ ⟨x, mem_starsOf.2 ⟨hx, hhx⟩, s', s'', hs'.trans hs, hs'', h, by omega⟩
  | j + 2, x, hx, hhx, h => by
    simp only [estBy] at h
    simp only [wkAt]
    have hle := card_filter_le_of_imp (s := daryChildren root par x)
      (p := fun c => estBy root par d (j + 1) c (pathOf root par z γ D₀) s)
      (p' := fun c => wkAt root par d 1 2 (j + 1) c (pathOf root par z γ D₀ s''))
      (fun c hc hce => IsDaryTree.wkAt_of_estBy T hγ hs hs'' (j + 1) c (child_mem_darySub hx hc)
        (by have := T.ht_child hc; omega) hce)
    omega

open Classical in
/-- **Weakly good sites stay weakly good with a relaxed threshold.** Outside `riseEv d a b a' b'`, for every `x` of
height `j` in the subtree of `z` and every `s'' ≤ L`: weakly good at `D₀` with threshold `a / b` implies weakly good
at step `s''` with threshold `a' / b'`. -/
theorem IsDaryTree.wkAt_of_not_riseEv (T : IsDaryTree d H root par ht) {a b a' b' : ℕ} {z : Fin n} {L : ℕ}
    {γ : Fin L → OwnGate root par z} {D₀ : Finset (Fin n)} (hγ : γ ∉ riseEv root par ht d a b a' b' z D₀ L)
    {s'' : ℕ} (hs'' : s'' ≤ L) :
    ∀ (j : ℕ) (x : Fin n), x ∈ darySub par z → ht x = j → wkAt root par d a b j x D₀ →
      wkAt root par d a' b' j x (pathOf root par z γ D₀ s'')
  | 0, _, _, _, _ => trivial
  | 1, x, hx, hhx, h => by
    simp only [wkAt] at h ⊢
    by_contra hcon
    unfold riseEv at hγ
    exact hγ ⟨x, mem_starsOf.2 ⟨hx, hhx⟩, h, s'', hs'', by omega⟩
  | j + 2, x, hx, hhx, h => by
    simp only [wkAt] at h ⊢
    have hle := card_filter_le_of_imp (s := daryChildren root par x)
      (p := fun c => wkAt root par d a b (j + 1) c D₀)
      (p' := fun c => wkAt root par d a' b' (j + 1) c (pathOf root par z γ D₀ s''))
      (fun c hc hce => IsDaryTree.wkAt_of_not_riseEv T hγ hs'' (j + 1) c (child_mem_darySub hx hc)
        (by have := T.ht_child hc; omega) hce)
    omega

/-! ## Activity of a star -/

/-- `1` if `y` is inactive and fewer than `M` children of `y` are inactive, else `0`. -/
def actF (root : Fin n) (par : Fin n → Fin n) (y : Fin n) (M : ℕ) (D : Finset (Fin n)) : ℝ :=
  if M ≤ starInact root par y D then 0 else if y ∈ D then 0 else 1

theorem actF_local (y : Fin n) (M : ℕ) : StarLocal root par y (actF root par y M) := by
  intro D D' hy hc
  unfold actF
  rw [starInact_congr hc]
  simp only [hy]

theorem actF_nonneg (y : Fin n) (M : ℕ) (D : Finset (Fin n)) : 0 ≤ actF root par y M D := by
  unfold actF
  split_ifs <;> norm_num

theorem actF_le_one (y : Fin n) (M : ℕ) (D : Finset (Fin n)) : actF root par y M D ≤ 1 := by
  unfold actF
  split_ifs <;> norm_num

theorem IsDaryTree.child_gateDrift_actF (T : IsDaryTree d H root par ht) {S D : Finset (Fin n)} {y c : Fin n}
    (hc : c ∈ daryChildren root par y) {e : Edge n} (he : e ∈ treeEdgesIn root par {c})
    (hS : insert y (daryChildren root par y) ⊆ S) (q M : ℕ) (hD : starInact root par y D < M) :
    gateDrift q S D (actF root par y M) e ≤
      if y ∈ D then (if c ∉ D then 1 - coefP q else 0) else (if c ∈ D then -coefP q else 0) := by
  have hp1 := Coins.coefP_le_one q
  obtain ⟨h0, h1, h2⟩ := T.child_gate_cases (D := D) hc he hS
  by_cases hcf : (c ∈ D ↔ y ∈ D)
  · rw [gateDrift_eq_zero (actF_local y M) (h0 hcf)]
    split_ifs <;> first | exact le_rfl | (exfalso; tauto)
  · by_cases hyD : y ∈ D
    · have hcD : c ∉ D := fun h => hcf ⟨fun _ => hyD, fun _ => h⟩
      obtain ⟨yt, -, -, -, -, -⟩ := h1 hyD hcD
      rw [ite_eq_left hyD, ite_eq_left hcD]
      have ht0 : actF root par y M (stepIn S D e true) = 0 := by
        unfold actF
        split_ifs <;> rfl
      have hD0 : actF root par y M D = 0 := by
        unfold actF
        split_ifs <;> rfl
      unfold gateDrift
      rw [ht0, hD0]
      have := actF_le_one (root := root) (par := par) y M (stepIn S D e false)
      nlinarith
    · have hcD : c ∈ D := by tauto
      obtain ⟨yt, -, -, -, -, -⟩ := h2 hyD hcD
      rw [ite_eq_right hyD, ite_eq_left hcD]
      have ht0 : actF root par y M (stepIn S D e true) = 0 := by
        unfold actF
        split_ifs <;> rfl
      have hD1 : actF root par y M D = 1 := by
        unfold actF
        rw [ite_eq_right (by omega), ite_eq_right hyD]
      unfold gateDrift
      rw [ht0, hD1]
      have := actF_le_one (root := root) (par := par) y M (stepIn S D e false)
      nlinarith

theorem IsDaryTree.two_mul_le_card_ownEdges (T : IsDaryTree d H root par ht) {y : Fin n} (hy : ht y = 1) :
    2 * d ≤ #(ownEdges root par y) := by
  show 2 * d ≤ #(treeEdgesIn root par (darySub par y))
  rw [T.card_treeEdgesIn]
  have hsub : daryChildren root par y ⊆ (darySub par y).erase root := by
    intro c hc
    rw [mem_erase]
    exact ⟨(mem_daryChildren.1 hc).1, child_mem_darySub (mem_darySub_self y) hc⟩
  have := card_le_card hsub
  rw [T.card_daryChildren (by omega)] at this
  omega

/-- The one-step bound for `actF` in the chain of the star `y` stopped at `M ≤ inact`, `M = 3 d / 5 + 1`:
`E actF(next) ≤ (1403/2500) actF + 61/500`. -/
theorem IsDaryTree.actF_drift (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {y : Fin n}
    (hy : ht y = 1) (hd : 100 ≤ d) (D : Finset (Fin n)) :
    ∑ g, ownW q root par y g * actF root par y (3 * d / 5 + 1)
        (stopStep (ownStep root par y) {D | 3 * d / 5 + 1 ≤ starInact root par y D} D g) ≤
      1403 / 2500 * actF root par y (3 * d / 5 + 1) D + 61 / 500 := by
  set M := 3 * d / 5 + 1 with hM
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  have hS := star_subset_darySub (root := root) (mem_darySub_self (par := par) y)
  have hE : (0 : ℝ) < #(ownEdges root par y) := by exact_mod_cast (T.ownEdges_nonempty hn y).card_pos
  have hEle : (#(ownEdges root par y) : ℝ) ≤ 2 * ((d : ℝ) + 1) := by exact_mod_cast T.card_ownEdges_le hy
  have hEge : 2 * (d : ℝ) ≤ #(ownEdges root par y) := by exact_mod_cast T.two_mul_le_card_ownEdges hy
  have hdR : (100 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hB : D ∈ {D | M ≤ starInact root par y D}
  · simp only [stopStep_of_mem _ hB]
    rw [← sum_mul, T.sum_ownW hn q y, one_mul]
    have hB' : M ≤ starInact root par y D := hB
    have : actF root par y M D = 0 := by simp [actF, hB']
    rw [this]
    norm_num
  · simp only [stopStep_of_not_mem _ hB]
    have hB' : ¬ M ≤ starInact root par y D := hB
    rw [T.sum_ownW_ownStep hn q y D]
    have hsum := T.sum_gateDrift_le hy (mem_darySub_self y) q D (actF_local y M)
      (By := if y ∈ D then (1 - coefP q) * (if M ≤ starInact root par y D then 0 else 1) * (1 - 0) else 0)
      (fun c => if y ∈ D then (if c ∉ D then 1 - coefP q else 0) else (if c ∈ D then -coefP q else 0))
      (by split_ifs <;> nlinarith)
      (fun e he => T.parent_gateDrift_le hy hS he q (F := actF root par y M) (G₁ := fun _ => 0)
        (G₂ := fun D => if M ≤ starInact root par y D then 0 else 1) (a := 0) (b := 1)
        (fun D => by unfold actF; split_ifs <;> norm_num)
        (fun _ _ _ => rfl) (fun D D' h => by simp only [starInact_congr h])
        (by simp [hB']) (by norm_num))
      (fun c hc e he => T.child_gateDrift_actF hc he hS q M (by omega))
    have hsum' := starAct_add_starInact (root := root) (par := par) y D
    rw [T.card_daryChildren (by omega)] at hsum'
    have hi5 : 5 * (starInact root par y D : ℝ) ≤ 3 * d := by
      have : 5 * starInact root par y D ≤ 3 * d := by omega
      exact_mod_cast this
    have hia : (starAct root par y D : ℝ) + starInact root par y D = d := by exact_mod_cast hsum'
    by_cases hyD : y ∈ D
    · simp only [hyD, ite_true, hB', ite_false] at hsum
      rw [sum_ite_not_mem_children] at hsum
      have hD0 : actF root par y M D = 0 := by simp [actF, hyD]
      rw [hD0]
      have hX : (∑ e ∈ ownEdges root par y, gateDrift q (darySub par y) D (actF root par y M) e) ≤
          61 / 500 * #(ownEdges root par y) := by
        have h15 : 2 * (1 - coefP q) * (1 + (starInact root par y D : ℝ)) ≤
            2 * (1 / 5) * (1 + (starInact root par y D : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith
      have : (∑ e ∈ ownEdges root par y, gateDrift q (darySub par y) D (actF root par y M) e) /
          #(ownEdges root par y) ≤ 61 / 500 := by
        rw [div_le_iff₀ hE]
        exact hX
      linarith
    · simp only [hyD, ite_false] at hsum
      rw [sum_ite_mem_children] at hsum
      have hD1 : actF root par y M D = 1 := by simp [actF, hyD, hB']
      rw [hD1]
      have hpa : 4 / 5 * (2 / 5 * (d : ℝ)) ≤ coefP q * starAct root par y D :=
        mul_le_mul hp (by linarith) (by positivity) (by linarith)
      have hX : (∑ e ∈ ownEdges root par y, gateDrift q (darySub par y) D (actF root par y M) e) ≤
          -(198 / 625) * #(ownEdges root par y) := by
        nlinarith
      have : (∑ e ∈ ownEdges root par y, gateDrift q (darySub par y) D (actF root par y M) e) /
          #(ownEdges root par y) ≤ -(198 / 625) := by
        rw [div_le_iff₀ hE]
        exact hX
      linarith

/-- **Activity of a star.** In the chain of a star `y` (own gates of `y`), for `100 ≤ d`, from any `D₀`, the
probability that `y` is inactive after `m` gates is at most
`7/25 + (3/5) ^ m + (2 ^ (starInact y D₀ + 1) / 2 ^ (3 d / 5 + 1) + 2 (1 - p) m / (#(ownEdges y) 2 ^ (3 d / 5 + 1)))`. -/
theorem IsDaryTree.star_off_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {y : Fin n}
    (hy : ht y = 1) (hd : 100 ≤ d) (m : ℕ) (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par y) m {γ | y ∉ localRun root par y γ D₀} ≤
      7 / 25 + (3 / 5) ^ m + (2 ^ (starInact root par y D₀ + 1) / 2 ^ (3 * d / 5 + 1) +
        2 * (1 - coefP q) * m / (#(ownEdges root par y) * 2 ^ (3 * d / 5 + 1))) := by
  set M := 3 * d / 5 + 1 with hM
  set Bad : Set (Finset (Fin n)) := {D | M ≤ starInact root par y D} with hBad
  have hπ0 := ownW_nonneg q root par y
  have hπ1 := T.sum_ownW hn q y
  -- pointwise: inactive ≤ visit + actF of the stopped run
  have hpt : ∀ γ : Fin m → OwnGate root par y,
      ({γ | y ∉ localRun root par y γ D₀} : Set _).indicator (fun _ => (1 : ℝ)) γ ≤
        ({γ | Rqc.wordVisits (ownStep root par y) Bad D₀ γ} : Set _).indicator (fun _ => (1 : ℝ)) γ +
          actF root par y M (Rqc.wordRun (stopStep (ownStep root par y) Bad) D₀ γ) := by
    intro γ
    have hf0 := actF_nonneg (root := root) (par := par) y M
      (Rqc.wordRun (stopStep (ownStep root par y) Bad) D₀ γ)
    by_cases hv : Rqc.wordVisits (ownStep root par y) Bad D₀ γ
    · rw [Set.indicator_of_mem (show γ ∈ {γ | Rqc.wordVisits (ownStep root par y) Bad D₀ γ} from hv)]
      have : ({γ | y ∉ localRun root par y γ D₀} : Set _).indicator (fun _ => (1 : ℝ)) γ ≤ 1 :=
        Set.indicator_le_self' (fun _ _ => zero_le_one) γ
      linarith
    · rw [Set.indicator_of_notMem (show γ ∉ {γ | Rqc.wordVisits (ownStep root par y) Bad D₀ γ} from hv),
        zero_add]
      obtain ⟨h1, h2⟩ := wordRun_stopStep_of_not_visits _ _ _ _ hv
      rw [h1, wordRun_ownStep]
      rw [wordRun_ownStep] at h2
      have h2' : ¬ M ≤ starInact root par y (localRun root par y γ D₀) := h2
      by_cases hy' : y ∈ localRun root par y γ D₀
      · rw [Set.indicator_of_notMem (show γ ∉ {γ | y ∉ localRun root par y γ D₀} from fun h => h hy')]
        exact actF_nonneg y M _
      · rw [Set.indicator_of_mem (show γ ∈ {γ | y ∉ localRun root par y γ D₀} from hy')]
        simp [actF, h2', hy']
  have hsplit : Rqc.wordProb (ownW q root par y) m {γ | y ∉ localRun root par y γ D₀} ≤
      Rqc.wordProb (ownW q root par y) m {γ | Rqc.wordVisits (ownStep root par y) Bad D₀ γ} +
        Rqc.wordEx (ownW q root par y) m
          (fun γ => actF root par y M (Rqc.wordRun (stopStep (ownStep root par y) Bad) D₀ γ)) := by
    unfold Rqc.wordProb
    rw [← Rqc.wordEx_add]
    exact Rqc.wordEx_mono hπ0 hpt
  -- the visit term
  have hvis : Rqc.wordProb (ownW q root par y) m {γ | Rqc.wordVisits (ownStep root par y) Bad D₀ γ} ≤
      2 ^ (starInact root par y D₀ + 1) / 2 ^ M +
        2 * (1 - coefP q) * m / (#(ownEdges root par y) * 2 ^ M) := by
    have hset : {γ : Fin m → OwnGate root par y | Rqc.wordVisits (ownStep root par y) Bad D₀ γ} =
        {γ | ∃ (k : ℕ) (hk : k ≤ m), M ≤ starInact root par y (localRun root par y (wordTake γ k hk) D₀)} := by
      ext γ
      simp only [Set.mem_ofPred_eq, wordVisits_ownStep_iff, hBad]
    rw [hset]
    exact T.star_stays_good hn hq hy (mem_darySub_self y) M m D₀
  -- the drift term
  have hdr := Rqc.wordEx_wordRun_drift (stopStep (ownStep root par y) Bad) hπ0 hπ1 (actF root par y M)
    (r := 1403 / 2500) (c := 61 / 500) (by norm_num) (fun D => T.actF_drift hn hq hy hd D) m D₀
  have hgs := geom_sum_mul (1403 / 2500 : ℝ) m
  have hS0 : (0 : ℝ) ≤ ∑ i ∈ range m, (1403 / 2500 : ℝ) ^ i := sum_nonneg fun i _ => by positivity
  have hrm0 : (0 : ℝ) ≤ (1403 / 2500 : ℝ) ^ m := by positivity
  have hrm : (1403 / 2500 : ℝ) ^ m ≤ (3 / 5) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hf1 := actF_le_one (root := root) (par := par) y M D₀
  have hf0 := actF_nonneg (root := root) (par := par) y M D₀
  have hmul : (1403 / 2500 : ℝ) ^ m * actF root par y M D₀ ≤ (1403 / 2500 : ℝ) ^ m :=
    mul_le_of_le_one_right hrm0 hf1
  linarith

/-- **Activity of a star, the first `m` gates of a word of length `L ≥ m`.** -/
theorem IsDaryTree.star_off_take_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {y : Fin n} (hy : ht y = 1) (hd : 100 ≤ d) {m L : ℕ} (hm : m ≤ L) (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par y) L {γ | y ∉ localRun root par y (wordTake γ m hm) D₀} ≤
      7 / 25 + (3 / 5) ^ m + (2 ^ (starInact root par y D₀ + 1) / 2 ^ (3 * d / 5 + 1) +
        2 * (1 - coefP q) * L / (#(ownEdges root par y) * 2 ^ (3 * d / 5 + 1))) := by
  have hp1 := Coins.coefP_le_one q
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hinit : Rqc.wordProb (ownW q root par y) (m + k) {γ | y ∉ localRun root par y (wordTake γ m hm) D₀} =
      Rqc.wordProb (ownW q root par y) m {γ | y ∉ localRun root par y γ D₀} := by
    unfold Rqc.wordProb
    rw [← Rqc.wordEx_init (T.sum_ownW hn q y) m k]
    rfl
  rw [hinit]
  refine (T.star_off_le hn hq hy hd m D₀).trans ?_
  have hE : (0 : ℝ) < #(ownEdges root par y) := by exact_mod_cast (T.ownEdges_nonempty hn y).card_pos
  have : 2 * (1 - coefP q) * (m : ℝ) / (#(ownEdges root par y) * 2 ^ (3 * d / 5 + 1)) ≤
      2 * (1 - coefP q) * ((m + k : ℕ) : ℝ) / (#(ownEdges root par y) * 2 ^ (3 * d / 5 + 1)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact_mod_cast Nat.le_add_right m k
  linarith

end StrongDesign
