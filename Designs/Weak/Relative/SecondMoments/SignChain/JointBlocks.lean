import Designs.TwoCopies.ConnectedBlocks.CircuitDesign
import Designs.Weak.Relative.SecondMoments.SignChain.GateSplit
import Designs.Weak.Relative.SecondMoments.SignChain.Labels
import Designs.TwoCopies.VoterReduction.ConnectedBlocksWindows
import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.Weak.Relative.SecondMoments.Merges

/-!
# The sign chain of a random circuit whose blocks cross jointly

For a list `S` of gates, the column `τ` of the kernel of the sign chain is an average over a process on signed
partitions: it starts from the singletons with signs `τ`, a gate inside a part does nothing, and a gate joining two
parts merges them with probability at least `γ = ((q-1)/(q+1))²` and otherwise moves one of its sites to the part of the
other. The process is implemented as a recursive value function (`tilt`), not as a probability space.

**Order of the gates.** The process reads `S` from its head, which is the order in which `StrongDesign.circuit` fires
the gates. The head of a list in `BlockEquilibration.schedKernel` is the leftmost factor, so the kernel of the circuit
`S` is that of `(S.map toGate).reverse`.

## Main definitions

* `onePartProb q S τ`: the probability that the process started from the signs `τ` ends with one part.
* `chainDev n q κ R = (5/8) (2q/(q+1))² (exp δ - 1 - δ)`, `δ = n ((q+1)/(q-1)) (1 - κ γ/2)^R`.

## Main results

* `onePartProb_nonneg`, `onePartProb_eq_zero` (some site is touched by no gate);
* `onePartProb_mul_le`: `onePartProb q S τ * sectorWeight q τ ≤ schedKernel q (gates of S) σ τ`;
* `one_sub_chainDev_le`: `1 - chainDev n q κ R ≤ E onePartProb q S τ` if `R` blocks satisfy `CrossesJointly κ`;
* `mean_schedKernel_le`: `E schedKernel q (gates of S) σ τ ≤ (1 + chainDev n q κ R) * sectorWeight q τ`.

The last two assume the one-block estimate `BlockRate n q κ`, the bound on the mean of `pairPotential`.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration

variable {n : ℕ}

/-! ## Counting merges -/

/-- `l'` is constant on the parts of `l`. -/
private def Coarser (l l' : Fin n → Fin n) : Prop := ∀ i j, l i = l j → l' i = l' j

/-- The parts of `l'` are parts of `l`, except that the parts `a` and `b` of `l` may be joined. -/
private def Near (a b : Fin n) (l l' : Fin n → Fin n) : Prop :=
  ∀ i j, l' i = l' j → l i = l j ∨ (l i = a ∧ l j = b) ∨ (l i = b ∧ l j = a)

private lemma numLabels_le_of_coarser {l l' : Fin n → Fin n} (h : Coarser l l') : numLabels l' ≤ numLabels l := by
  classical
  unfold numLabels
  refine Finset.card_le_card_of_surjOn (fun c => if hc : ∃ i, l i = c then l' hc.choose else c) ?_
  intro c hc
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
  refine ⟨l i, by simp, ?_⟩
  have hi : ∃ j, l j = l i := ⟨i, rfl⟩
  simp only [hi, dite_true]
  exact h _ _ hi.choose_spec

private lemma numLabels_le_of_near {a b : Fin n} {l l' : Fin n → Fin n} (h : Near a b l l') :
    numLabels l ≤ numLabels l' + 1 := by
  classical
  have h1 : ((Finset.univ.image l).erase a).card ≤ (Finset.univ.image l').card := by
    refine Finset.card_le_card_of_injOn (fun c => if hc : ∃ i, l i = c then l' hc.choose else c) ?_ ?_
    · intro c hc
      obtain ⟨-, hc⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hc)
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hc
      have hi : ∃ i, l i = c := ⟨i, hi⟩
      simp [hi]
    · intro c hc d hd hcd
      obtain ⟨hca, hc⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hc)
      obtain ⟨hda, hd⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hd)
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hc
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hd
      have hi : ∃ i, l i = c := ⟨i, hi⟩
      have hj : ∃ i, l i = d := ⟨j, hj⟩
      simp only [hi, hj, dite_true] at hcd
      have := h _ _ hcd
      rw [hi.choose_spec, hj.choose_spec] at this
      rcases this with h | h | h
      · exact h
      · exact absurd h.1 hca
      · exact absurd h.2 hda
  have h2 := Finset.pred_card_le_card_erase (s := Finset.univ.image l) (a := a)
  unfold numLabels
  omega

private lemma coarser_step {l l' : Fin n → Fin n} (h : Coarser l l') (u v : Fin n) :
    Coarser (fun i => if l i = l u then l v else l i) (fun i => if l' i = l' u then l' v else l' i) := by
  intro i j hij
  have h1 := h i j
  have h2 := h i u
  have h3 := h j u
  have h4 := h i v
  have h5 := h v j
  dsimp only at hij ⊢
  grind

private lemma near_step {a b : Fin n} {l l' : Fin n → Fin n} (h : Near a b l l') (u v : Fin n) :
    Near (if a = l u then l v else a) (if b = l u then l v else b)
      (fun i => if l i = l u then l v else l i) (fun i => if l' i = l' u then l' v else l' i) := by
  intro i j hij
  have h1 := h i j
  have h2 := h i u
  have h3 := h j u
  have h4 := h i v
  have h5 := h v j
  dsimp only at hij ⊢
  grind

private lemma mergeList_coarser (S : List (Edge n)) : ∀ {l l' : Fin n → Fin n}, Coarser l l' →
    numLabels (mergeList S l') ≤ numLabels (mergeList S l) := by
  induction S with
  | nil => exact fun h => numLabels_le_of_coarser h
  | cons e S ih => exact fun h => ih (coarser_step h e.1.1 e.1.2)

private lemma mergeList_near (S : List (Edge n)) : ∀ {a b : Fin n} {l l' : Fin n → Fin n}, Near a b l l' →
    numLabels (mergeList S l) ≤ numLabels (mergeList S l') + 1 := by
  induction S with
  | nil => exact fun h => numLabels_le_of_near h
  | cons e S ih => exact fun h => ih (near_step h e.1.1 e.1.2)

private lemma one_le_numLabels (hn : 1 ≤ n) (l : Fin n → Fin n) : 1 ≤ numLabels l :=
  Finset.card_pos.2 ⟨l ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private lemma mergeList_le (S : List (Edge n)) : ∀ l : Fin n → Fin n, numLabels (mergeList S l) ≤ numLabels l := by
  induction S with
  | nil => exact fun l => le_rfl
  | cons e S ih =>
    refine fun l => (ih _).trans (numLabels_le_of_coarser fun i j h => ?_)
    simp only [h]

/-- The labelling after the site `i` moved to the part of `j`: either the number of parts is unchanged and at most one
merge is lost, or it dropped by one and none is lost. `l'` is the labelling with the two parts joined. -/
private lemma move_cases (S : List (Edge n)) {l l' : Fin n → Fin n} {i j : Fin n} (hij : l i ≠ l j)
    (hl' : ∀ s t, l' s = l' t ↔ l s = l t ∨ (l s = l i ∧ l t = l j) ∨ (l s = l j ∧ l t = l i)) :
    (numLabels (Function.update l i (l j)) = numLabels l ∧
      numLabels (mergeList S (Function.update l i (l j))) ≤ numLabels (mergeList S l') + 1) ∨
    (numLabels (Function.update l i (l j)) + 1 = numLabels l ∧
      numLabels (mergeList S (Function.update l i (l j))) ≤ numLabels (mergeList S l')) := by
  classical
  have hji : j ≠ i := fun h => hij (by rw [h])
  by_cases hs : ∃ s, s ≠ i ∧ l s = l i
  · left
    constructor
    · unfold numLabels
      congr 1
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, rfl⟩
        by_cases h : s = i
        · exact ⟨j, by simp [h]⟩
        · exact ⟨s, by simp [h]⟩
      · rintro ⟨s, rfl⟩
        by_cases h : s = i
        · obtain ⟨t, ht, hti⟩ := hs
          exact ⟨t, by simp [ht, h, hti]⟩
        · exact ⟨s, by simp [h]⟩
    · refine mergeList_near S (a := l i) (b := l j) fun s t h => ?_
      have := (hl' s t).1 h
      by_cases h1 : s = i <;> by_cases h2 : t = i <;> simp only [Function.update_apply, h1, h2] <;> grind
  · right
    push Not at hs
    constructor
    · unfold numLabels
      have : Finset.univ.image (Function.update l i (l j)) = (Finset.univ.image l).erase (l i) := by
        ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨s, rfl⟩
          by_cases h : s = i
          · subst h; simpa using fun h => hij h.symm
          · simpa [h] using hs s h
        · rintro ⟨hc, s, rfl⟩
          have h : s ≠ i := fun h => hc (by rw [h])
          exact ⟨s, by simp [h]⟩
      rw [this]
      exact Finset.card_erase_add_one (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · refine mergeList_coarser S fun s t h => ?_
      have := (hl' s t).1 h
      have h3 := hs s
      have h4 := hs t
      by_cases h1 : s = i <;> by_cases h2 : t = i <;> simp only [Function.update_apply, h1, h2] <;> grind

/-! ## The potential -/

/-- `(1 + a)^m - 1 - a m`. -/
private def pot (a : ℝ) (m : ℕ) : ℝ := (1 + a) ^ m - 1 - a * m

private lemma pairPotential_zero (γ a : ℝ) (m : ℕ) : pairPotential γ a m 0 = pot a m := by
  simp [pairPotential, pot]

private lemma one_le_pow_mul_pow {γ a : ℝ} (hγ1 : γ ≤ 1) (ha : 0 ≤ a) {m d : ℕ} (hd : d ≤ m) :
    1 ≤ (1 + a) ^ m * (1 - γ * a / (1 + a)) ^ d := by
  have h1 : (0 : ℝ) < 1 + a := by linarith
  have h2 : (1 + a) * (1 - γ * a / (1 + a)) = 1 + (1 - γ) * a := by field_simp; ring
  have h3 : 0 ≤ 1 - γ * a / (1 + a) := by
    rw [sub_nonneg, div_le_one h1]
    nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [pow_add, mul_right_comm, ← mul_pow, h2]
  have h4 : (0 : ℝ) ≤ (1 - γ) * a := mul_nonneg (by linarith) ha
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))

/-- `pairPotential` decreases with the number of merges. -/
private lemma pairPotential_succ_le {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : 0 ≤ a) {m d : ℕ} (hd : d ≤ m) :
    pairPotential γ a (m + 1) (d + 1) ≤ pairPotential γ a (m + 1) d := by
  have h1 : (0 : ℝ) < 1 + a := by linarith
  have h := one_le_pow_mul_pow hγ1 ha hd
  have h2 : pairPotential γ a (m + 1) d - pairPotential γ a (m + 1) (d + 1) =
      γ * a * ((1 + a) ^ m * (1 - γ * a / (1 + a)) ^ d - 1) := by
    simp only [pairPotential, pow_succ]
    push_cast
    generalize (1 - γ * a / (1 + a)) ^ d = z
    field_simp
    ring
  have h3 := mul_nonneg (mul_nonneg hγ0 ha) (sub_nonneg.2 h)
  linarith

private lemma pairPotential_anti {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : 0 ≤ a) {m d d' : ℕ} (hdd : d ≤ d')
    (hd : d' ≤ m + 1) : pairPotential γ a (m + 1) d' ≤ pairPotential γ a (m + 1) d := by
  induction d', hdd using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (pairPotential_succ_le hγ0 hγ1 ha (by omega)).trans (ih (by omega))

private lemma pairPotential_mono_left {γ a : ℝ} (hγ1 : γ ≤ 1) (ha : 0 ≤ a) {m d : ℕ} (hd : d ≤ m) :
    pairPotential γ a m d ≤ pairPotential γ a (m + 1) d := by
  have h := one_le_pow_mul_pow hγ1 ha hd
  have h2 : pairPotential γ a (m + 1) d - pairPotential γ a m d =
      a * ((1 + a) ^ m * (1 - γ * a / (1 + a)) ^ d - 1) := by
    simp only [pairPotential, pow_succ]
    push_cast
    ring
  have h3 := mul_nonneg ha (sub_nonneg.2 h)
  linarith

private lemma pairPotential_split {γ a : ℝ} (ha : 0 ≤ a) (m d : ℕ) :
    pairPotential γ a (m + 1) (d + 1) =
      γ * pairPotential γ a m d + (1 - γ) * pairPotential γ a (m + 1) d := by
  have h1 : (1 : ℝ) + a ≠ 0 := by linarith
  simp only [pairPotential, pow_succ]
  push_cast
  generalize (1 - γ * a / (1 + a)) ^ d = z
  field_simp
  ring

/-! ## The process -/

/-- The expectation, multiplied by the weight `h` of the current state, of a function `G/h` of the final state of the
process on signed partitions run through the gates of the list, head first. -/
private def tilt (q : ℝ) (G : SLab n → ℝ) : List (Edge n) → SLab n → ℝ
  | [], X => G X
  | e :: S, X =>
    if X.l e.1.1 = X.l e.1.2 then tilt q G S X
    else (1 - eta q) / 2 * tilt q G S (X.merge (X.l e.1.1) (X.l e.1.2)) +
      eta q / 2 * tilt q G S (X.move e.1.1 (X.l e.1.2)) + eta q / 2 * tilt q G S (X.move e.1.2 (X.l e.1.1))

private lemma tilt_append (q : ℝ) (G : SLab n → ℝ) (S T : List (Edge n)) :
    ∀ X, tilt q G (S ++ T) X = tilt q (tilt q G T) S X := by
  induction S with
  | nil => exact fun X => rfl
  | cons e S ih => intro X; simp only [List.cons_append, tilt, ih]

private lemma tilt_mono {q : ℝ} (hq : 1 < q) {G G' : SLab n → ℝ} (S : List (Edge n)) :
    ∀ X : SLab n, (∀ Y : SLab n, Y.sgn = X.sgn → G Y ≤ G' Y) → tilt q G S X ≤ tilt q G' S X := by
  have hη0 := (zero_lt_eta hq).le
  have hη1 := (eta_lt_one' hq).le
  induction S with
  | nil => exact fun X h => h X rfl
  | cons e S ih =>
    intro X h
    simp only [tilt]
    split_ifs with hab
    · exact ih X h
    · have h1 := ih (X.merge (X.l e.1.1) (X.l e.1.2)) (by rw [SLab.sgn_merge X hab]; exact h)
      have h2 := ih (X.move e.1.1 (X.l e.1.2)) h
      have h3 := ih (X.move e.1.2 (X.l e.1.1)) h
      gcongr

private lemma tilt_const_mul (q c : ℝ) (G : SLab n → ℝ) (S : List (Edge n)) :
    ∀ X, tilt q (fun Y => c * G Y) S X = c * tilt q G S X := by
  induction S with
  | nil => exact fun X => rfl
  | cons e S ih => intro X; simp only [tilt, ih]; split_ifs <;> ring

private lemma tilt_add (q : ℝ) (G G' : SLab n → ℝ) (S : List (Edge n)) :
    ∀ X, tilt q (fun Y => G Y + G' Y) S X = tilt q G S X + tilt q G' S X := by
  induction S with
  | nil => exact fun X => rfl
  | cons e S ih => intro X; simp only [tilt, ih]; split_ifs <;> ring

private lemma tilt_h {q : ℝ} (hq : 1 < q) (S : List (Edge n)) : ∀ X : SLab n, tilt q (SLab.h q) S X = X.h q := by
  induction S with
  | nil => exact fun X => rfl
  | cons e S ih =>
    intro X
    simp only [tilt, ih]
    split_ifs with hab
    · rfl
    · exact SLab.h_split hq X (toGate e) hab

private lemma mean_tilt (B : RandomSchedule n) (q : ℝ) (G : List (Edge n) → SLab n → ℝ) (S : List (Edge n)) :
    ∀ X, B.mean (fun T => tilt q (G T) S X) = tilt q (fun Y => B.mean fun T => G T Y) S X := by
  induction S with
  | nil => exact fun X => rfl
  | cons e S ih =>
    intro X
    simp only [tilt]
    split_ifs with hab
    · exact ih X
    · simp only [RandomSchedule.mean_add, RandomSchedule.mean_const_mul, ih]

/-- The kernel of the circuit as an average over the process. -/
private lemma schedKernel_mulVec {q : ℝ} (hq : 1 < q) (σ : Config n) (S : List (Edge n)) : ∀ X : SLab n,
    (schedKernel q (S.map toGate).reverse).mulVec X.g σ = tilt q (fun Y => Y.g σ) S X := by
  induction S with
  | nil => intro X; simp [schedKernel, tilt, Matrix.one_mulVec]
  | cons e S ih =>
    intro X
    have h1 : schedKernel q ((e :: S).map toGate).reverse =
        schedKernel q (S.map toGate).reverse * BlockEquilibration.gateKernel q (toGate e) := by
      simp [schedKernel]
    rw [h1, ← Matrix.mulVec_mulVec]
    simp only [tilt]
    split_ifs with hab
    · rw [SLab.gate_same hq X (toGate e) hab]
      exact ih X
    · have hfun : (BlockEquilibration.gateKernel q (toGate e)).mulVec X.g =
          ((1 - eta q) / 2) • (X.merge (X.l e.1.1) (X.l e.1.2)).g +
            (eta q / 2) • (X.move e.1.1 (X.l e.1.2)).g + (eta q / 2) • (X.move e.1.2 (X.l e.1.1)).g := by
        rw [SLab.gate_split hq X (toGate e) hab]
        funext x
        simp [toGate]
      rw [hfun, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]

/-! ## One fixed block -/

private lemma pPrime_nonneg (q : ℝ) : 0 ≤ pPrime q := by unfold pPrime; positivity

/-- **One fixed block.** The process started from `m` parts with `d` merges available has
`E ((1+a)^K - 1 - a K) ≤ pairPotential γ a m d`, `K` the final number of parts. -/
private lemma tilt_pot_le {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) (S : List (Edge n)) : ∀ X : SLab n,
    tilt q (fun Y => pot a Y.parts * Y.h q) S X ≤
      pairPotential (pPrime q) a (numLabels X.l) (merges X.l S) * X.h q := by
  have hγ0 := pPrime_nonneg q
  have hγ1 := pPrime_le_one hq
  have hη0 := (zero_lt_eta hq).le
  have hη1 := (eta_lt_one' hq).le
  induction S with
  | nil =>
    intro X
    simp only [tilt, merges, mergeList, Nat.sub_self, pairPotential_zero]
    exact le_rfl
  | cons e S ih =>
    intro X
    by_cases hab : X.l e.1.1 = X.l e.1.2
    · have h1 : (fun i => if X.l i = X.l e.1.1 then X.l e.1.2 else X.l i) = X.l := by
        funext i
        split_ifs with h
        · rw [h, hab]
        · rfl
      have h2 : merges X.l (e :: S) = merges X.l S := by simp only [merges, mergeList, h1]
      rw [h2]
      simp only [tilt, hab, ite_true]
      exact ih X
    simp only [tilt, hab, ite_false]
    have hM := ih (X.merge (X.l e.1.1) (X.l e.1.2))
    have hI := ih (X.move e.1.1 (X.l e.1.2))
    have hJ := ih (X.move e.1.2 (X.l e.1.1))
    have hsplit := SLab.h_split hq X (toGate e) hab
    have hmerge := SLab.h_merge_ge hq X (toGate e) hab
    have hpm := SLab.parts_merge X (toGate e) hab
    have hhI := (X.move e.1.1 (X.l e.1.2)).h_nonneg hq
    have hhJ := (X.move e.1.2 (X.l e.1.1)).h_nonneg hq
    simp only [toGate] at hsplit hmerge hpm
    set l' : Fin n → Fin n := fun i => if X.l i = X.l e.1.1 then X.l e.1.2 else X.l i with hl'
    have hMl : (X.merge (X.l e.1.1) (X.l e.1.2)).l = l' := rfl
    have hm : numLabels l' + 1 = numLabels X.l := by
      have h0 : (X.merge (X.l e.1.1) (X.l e.1.2)).parts = numLabels l' := rfl
      have h0' : X.parts = numLabels X.l := rfl
      omega
    have hN := mergeList_le S l'
    have hN1 := one_le_numLabels hn (mergeList S l')
    obtain ⟨m, hm0⟩ : ∃ m, numLabels l' = m := ⟨_, rfl⟩
    have hmX : numLabels X.l = m + 1 := by omega
    obtain ⟨d, hd⟩ : ∃ d, merges l' S = d := ⟨_, rfl⟩
    have hdm : d + 1 ≤ m := by simp only [merges] at hd; omega
    have hdX : merges X.l (e :: S) = d + 1 := by
      change numLabels X.l - numLabels (mergeList S l') = _
      simp only [merges] at hd
      omega
    have key : ∀ i j : Fin n, X.l i ≠ X.l j →
        (∀ s t, l' s = l' t ↔ X.l s = X.l t ∨ (X.l s = X.l i ∧ X.l t = X.l j) ∨ (X.l s = X.l j ∧ X.l t = X.l i)) →
        pairPotential (pPrime q) a (numLabels (X.move i (X.l j)).l) (merges (X.move i (X.l j)).l S) ≤
          pairPotential (pPrime q) a (m + 1) d := by
      intro i j hij hs
      have hN' := one_le_numLabels hn (mergeList S (X.move i (X.l j)).l)
      have hN'' := mergeList_le S (X.move i (X.l j)).l
      simp only [merges] at hd ⊢
      rcases move_cases S hij hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change numLabels (X.move i (X.l j)).l = _ at h1
        change numLabels (mergeList S (X.move i (X.l j)).l) ≤ _ at h2
        rw [h1, hmX]
        exact pairPotential_anti hγ0 hγ1 ha (by omega) (by omega)
      · change numLabels (X.move i (X.l j)).l + 1 = _ at h1
        change numLabels (mergeList S (X.move i (X.l j)).l) ≤ _ at h2
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have h3 : numLabels (X.move i (X.l j)).l = m' + 1 := by omega
        rw [h3]
        exact (pairPotential_anti hγ0 hγ1 ha (by omega) (by omega)).trans
          (pairPotential_mono_left hγ1 ha (by omega))
    have hkI := key e.1.1 e.1.2 hab (by intro s t; simp only [hl']; grind)
    have hkJ := key e.1.2 e.1.1 (Ne.symm hab) (by intro s t; simp only [hl']; grind)
    have hF := pairPotential_mono_left hγ1 ha (show d ≤ m by omega)
    rw [hMl, hm0, hd] at hM
    rw [hmX, hdX, pairPotential_split ha]
    replace hI := hI.trans (mul_le_mul_of_nonneg_right hkI hhI)
    replace hJ := hJ.trans (mul_le_mul_of_nonneg_right hkJ hhJ)
    have e1 := mul_le_mul_of_nonneg_left hM (show 0 ≤ (1 - eta q) / 2 by linarith)
    have e2 := mul_le_mul_of_nonneg_left hI (show 0 ≤ eta q / 2 by linarith)
    have e3 := mul_le_mul_of_nonneg_left hJ (show 0 ≤ eta q / 2 by linarith)
    have e4 := mul_le_mul_of_nonneg_right hmerge (sub_nonneg.2 hF)
    have e5 := congrArg (fun z => pairPotential (pPrime q) a (m + 1) d * z) hsplit
    linarith

/-! ## Several blocks -/

/-- The one-block estimate: for every block with `CrossesJointly κ`, every `a ≥ 0` and every partition into `m` parts,
`E pairPotential γ a m d ≤ (1 + r a)^m - 1 - r a m`, where `d` is the number of merges the block causes,
`r = 1 - κ γ/2` and `γ = ((q-1)/(q+1))²`. -/
def BlockRate (n : ℕ) (q κ : ℝ) : Prop :=
  ∀ B : RandomSchedule n, B.CrossesJointly κ → ∀ a ≥ (0 : ℝ), ∀ l : Fin n → Fin n, 1 ≤ numLabels l →
    B.mean (fun S => pairPotential (pPrime q) a (numLabels l) (merges l S)) ≤
      (1 + (1 - κ * pPrime q / 2) * a) ^ numLabels l - 1 - (1 - κ * pPrime q / 2) * a * numLabels l

private lemma mean_mul_const (B : RandomSchedule n) (f : List (Edge n) → ℝ) (c : ℝ) :
    B.mean (fun S => f S * c) = B.mean f * c := by
  simp only [mul_comm _ c, RandomSchedule.mean_const_mul]

open Classical in
private lemma mean_tilt_pot_le {q κ : ℝ} (hq : 1 < q) (hn : 1 ≤ n) (hκ : κ ≤ 1) (H : BlockRate n q κ) {a : ℝ}
    (ha : 0 ≤ a) : ∀ (Bs : List (RandomSchedule n)) (R : ℕ),
    R ≤ countBlocks (fun B => B.CrossesJointly κ) Bs → ∀ X : SLab n,
    (RandomSchedule.concat Bs).mean (fun S => tilt q (fun Y => pot a Y.parts * Y.h q) S X) ≤
      pot (a * (1 - κ * pPrime q / 2) ^ R) X.parts * X.h q := by
  have hγ0 := pPrime_nonneg q
  have hγ1 := pPrime_le_one hq
  have hr : 0 ≤ 1 - κ * pPrime q / 2 := by nlinarith
  intro Bs
  induction Bs with
  | nil =>
    intro R hR X
    have hR0 : R = 0 := by simpa [countBlocks] using hR
    rw [RandomSchedule.mean_concat_nil, hR0]
    simp [tilt]
  | cons B Bs ih =>
    -- one block, with a bound for the later ones
    have hone : ∀ (R : ℕ), R ≤ countBlocks (fun B => B.CrossesJointly κ) Bs → ∀ X : SLab n,
        (RandomSchedule.concat (B :: Bs)).mean (fun S => tilt q (fun Y => pot a Y.parts * Y.h q) S X) ≤
          B.mean (fun S => pairPotential (pPrime q) (a * (1 - κ * pPrime q / 2) ^ R) (numLabels X.l) (merges X.l S)) *
            X.h q := by
      intro R hR X
      rw [RandomSchedule.mean_concat_cons, ← mean_mul_const]
      refine RandomSchedule.mean_mono _ fun S => ?_
      simp only [tilt_append]
      rw [mean_tilt]
      exact (tilt_mono hq S X fun Y _ => ih R hR Y).trans
        (tilt_pot_le hq hn (mul_nonneg ha (pow_nonneg hr R)) S X)
    -- a block of any kind does not increase the potential
    have hany : ∀ (R : ℕ), R ≤ countBlocks (fun B => B.CrossesJointly κ) Bs → ∀ X : SLab n,
        (RandomSchedule.concat (B :: Bs)).mean (fun S => tilt q (fun Y => pot a Y.parts * Y.h q) S X) ≤
          pot (a * (1 - κ * pPrime q / 2) ^ R) X.parts * X.h q := by
      intro R hR X
      refine (hone R hR X).trans (mul_le_mul_of_nonneg_right ?_ (X.h_nonneg hq))
      rw [← B.mean_const (pot _ _)]
      refine RandomSchedule.mean_mono _ fun S => ?_
      rw [← pairPotential_zero (pPrime q)]
      have h1 := one_le_numLabels hn X.l
      change _ ≤ pairPotential (pPrime q) _ (numLabels X.l) 0
      obtain ⟨m, hm⟩ : ∃ m, numLabels X.l = m + 1 := ⟨numLabels X.l - 1, by omega⟩
      have h2 : merges X.l S ≤ m + 1 := by unfold merges; omega
      rw [hm]
      exact pairPotential_anti hγ0 hγ1 (mul_nonneg ha (pow_nonneg hr R)) (Nat.zero_le _) h2
    intro R hR X
    by_cases hB : B.CrossesJointly κ
    · have hc : countBlocks (fun B => B.CrossesJointly κ) (B :: Bs) =
          countBlocks (fun B => B.CrossesJointly κ) Bs + 1 := by simp [countBlocks, hB]
      rcases R with _ | R
      · exact hany 0 (Nat.zero_le _) X
      · refine (hone R (by omega) X).trans (mul_le_mul_of_nonneg_right ?_ (X.h_nonneg hq))
        have h := H B hB _ (mul_nonneg ha (pow_nonneg hr R)) X.l (one_le_numLabels hn X.l)
        refine h.trans (le_of_eq ?_)
        have h1 : (1 - κ * pPrime q / 2) * (a * (1 - κ * pPrime q / 2) ^ R) =
            a * (1 - κ * pPrime q / 2) ^ (R + 1) := by ring
        rw [h1]
        rfl
    · have hc : countBlocks (fun B => B.CrossesJointly κ) (B :: Bs) =
          countBlocks (fun B => B.CrossesJointly κ) Bs := by simp [countBlocks, hB]
      exact hany R (by omega) X

/-! ## The end of the process -/

/-- The constant `(5/8) (2q/(q+1))²`. -/
private def cst (q : ℝ) : ℝ := 5 / 8 * (2 * q / (q + 1)) ^ 2

/-- `(5/8) (2q/(q-1))^K ≤ (5/8) (2q/(q+1))² ((1+a)^K - 1 - a K)` for `K ≥ 2` and `a = (q+1)/(q-1)`. -/
private lemma pow_le_cst_mul_pot {q : ℝ} (hq : 1 < q) {K : ℕ} (hK : 2 ≤ K) :
    5 / 8 * (2 * q / (q - 1)) ^ K ≤ cst q * pot ((q + 1) / (q - 1)) K := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
  have h1 : 0 < q - 1 := by linarith
  have h2 : 0 < q + 1 := by linarith
  set a : ℝ := (q + 1) / (q - 1) with ha
  have ha0 : 0 < a := div_pos h2 h1
  have hC : 2 * q / (q - 1) = 1 + a := by rw [ha]; field_simp; ring
  have hc : cst q = 5 / 8 * ((1 + a) / a) ^ 2 := by
    unfold cst
    congr 2
    rw [ha]; field_simp; ring
  have hb : 1 + j * a ≤ (1 + a) ^ j := one_add_mul_le_pow (by linarith) j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hmain : a ^ 2 * (1 + a) ^ j ≤ (1 + a) ^ (2 + j) - 1 - a * ((2 + j : ℕ) : ℝ) := by
    rw [pow_add]
    push_cast
    have h3 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 + 2 * a by linarith)
    have h4 : 0 ≤ j * a * a := by positivity
    nlinarith only [h3, h4]
  rw [hC, hc]
  unfold pot
  calc 5 / 8 * (1 + a) ^ (2 + j) = 5 / 8 * ((1 + a) / a) ^ 2 * (a ^ 2 * (1 + a) ^ j) := by
        rw [pow_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity)

private lemma pot_one (a : ℝ) : pot a 1 = 0 := by simp [pot]

private lemma final_upper {q : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n) (σ : Config n) (Y : SLab n) (hY : parity σ = Y.sgn) :
    sectorMass n q Y.sgn * Y.g σ ≤ Y.h q + cst q * (pot ((q + 1) / (q - 1)) Y.parts * Y.h q) := by
  have hq1 : 1 < q := by linarith
  have h1 := Y.one_le_parts (by omega)
  have hh := Y.h_nonneg hq1
  rcases Nat.lt_or_ge Y.parts 2 with h2 | h2
  · have hp : Y.parts = 1 := by omega
    rw [SLab.base_one hq1 Y hp σ hY, hp, pot_one]
    simp
  have hS : sectorMass n q Y.sgn ≤ 5 / 8 := by
    rw [SLab.sectorMass_eq hq1 Y.sgn_cases]
    have h3 : q⁻¹ ^ n ≤ 1 / 4 := by
      have hi : q⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hi0 : 0 ≤ q⁻¹ := by positivity
      calc q⁻¹ ^ n ≤ q⁻¹ ^ 2 := pow_le_pow_of_le_one hi0 (by linarith) hn
        _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hi0 hi 2
        _ = 1 / 4 := by norm_num
    have h4 : 0 ≤ q⁻¹ ^ n := by positivity
    rcases Y.sgn_cases with h | h <;> rw [h] <;> linarith
  calc sectorMass n q Y.sgn * Y.g σ ≤ 5 / 8 * ((2 * q / (q - 1)) ^ Y.parts * Y.h q) :=
        mul_le_mul hS (Y.g_le_pow_mul_h hq1 σ) (Y.g_nonneg σ) (by norm_num)
    _ = 5 / 8 * (2 * q / (q - 1)) ^ Y.parts * Y.h q := by ring
    _ ≤ cst q * pot ((q + 1) / (q - 1)) Y.parts * Y.h q :=
        mul_le_mul_of_nonneg_right (pow_le_cst_mul_pot hq1 h2) hh
    _ ≤ _ := by linarith

/-- `h` on the signed partitions with one part, `0` elsewhere. -/
private def oneG (q : ℝ) (Y : SLab n) : ℝ := if Y.parts = 1 then Y.h q else 0

private lemma final_lower {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) (Y : SLab n) :
    Y.h q ≤ oneG q Y + cst q * (pot ((q + 1) / (q - 1)) Y.parts * Y.h q) := by
  have h1 := Y.one_le_parts hn
  have hh := Y.h_nonneg hq
  unfold oneG
  split_ifs with hp
  · rw [hp, pot_one]; simp
  have h2 : 2 ≤ Y.parts := by omega
  have h3 := pow_le_cst_mul_pot hq h2
  have h4 : (2 : ℝ) ≤ 2 * q / (q - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h5 : (2 : ℝ) ^ 2 ≤ (2 * q / (q - 1)) ^ Y.parts :=
    (pow_le_pow_left₀ (by norm_num) h4 2).trans (pow_le_pow_right₀ (by linarith) h2)
  have h6 : 1 ≤ cst q * pot ((q + 1) / (q - 1)) Y.parts := by linarith
  have := mul_le_mul_of_nonneg_right h6 hh
  linarith

private lemma oneG_le {q : ℝ} (hq : 1 < q) (σ : Config n) (Y : SLab n) (hY : parity σ = Y.sgn) :
    oneG q Y ≤ sectorMass n q Y.sgn * Y.g σ := by
  unfold oneG
  split_ifs with hp
  · exact (SLab.base_one hq Y hp σ hY).ge
  · exact mul_nonneg (Finset.sum_nonneg fun y _ => (piWeight_pos hq y).le) (Y.g_nonneg σ)

/-! ## Results for a fixed list -/

/-- The probability that the process on signed partitions, started from the singletons with signs `τ` and run through
the gates of `S` from the head, ends with one part. -/
def onePartProb (q : ℝ) (S : List (Edge n)) (τ : Config n) : ℝ :=
  tilt q (oneG q) S (SLab.init τ) / (2 ^ n * piWeight q τ)

private lemma den_pos {q : ℝ} (hq : 1 < q) (τ : Config n) : 0 < 2 ^ n * piWeight q τ :=
  mul_pos (by positivity) (piWeight_pos hq τ)

/-- `onePartProb` is nonnegative. -/
theorem onePartProb_nonneg {q : ℝ} (hq : 1 < q) (S : List (Edge n)) (τ : Config n) : 0 ≤ onePartProb q S τ := by
  refine div_nonneg ?_ (den_pos hq τ).le
  have h0 := tilt_const_mul q 0 (oneG q) S (SLab.init τ)
  rw [zero_mul] at h0
  rw [← h0]
  refine tilt_mono hq S _ fun Y _ => ?_
  rw [zero_mul]
  unfold oneG
  split_ifs
  · exact Y.h_nonneg hq
  · exact le_rfl

private lemma tilt_oneG_eq_zero (q : ℝ) (hn : 2 ≤ n) {k : Fin n} (S : List (Edge n)) :
    (∀ e ∈ S, k ≠ e.1.1 ∧ k ≠ e.1.2) → ∀ X : SLab n, (∀ s, X.l s = X.l k → s = k) → tilt q (oneG q) S X = 0 := by
  induction S with
  | nil =>
    intro _ X hX
    simp only [tilt, oneG]
    rw [ite_eq_right]
    intro hp
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨s, hs⟩ := exists_ne k
    exact hs (hX s (Finset.card_le_one.1 hp.le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  | cons e S ih =>
    intro hS X hX
    obtain ⟨h1, h2⟩ := hS e (by simp)
    have ih' := ih fun e' he' => hS e' (by simp [he'])
    have h3 : X.l k ≠ X.l e.1.1 := fun h => h1 (hX _ h.symm).symm
    have h4 : X.l k ≠ X.l e.1.2 := fun h => h2 (hX _ h.symm).symm
    simp only [tilt]
    split_ifs with hab
    · exact ih' X hX
    · rw [ih' _ ?_, ih' _ ?_, ih' _ ?_]
      · ring
      · intro s hs
        by_cases h : s = e.1.2
        · subst h
          simp only [SLab.move, Function.update_self, Function.update_of_ne h2] at hs
          exact absurd hs.symm h3
        · simp only [SLab.move, Function.update_of_ne h, Function.update_of_ne h2] at hs
          exact hX s hs
      · intro s hs
        by_cases h : s = e.1.1
        · subst h
          simp only [SLab.move, Function.update_self, Function.update_of_ne h1] at hs
          exact absurd hs.symm h4
        · simp only [SLab.move, Function.update_of_ne h, Function.update_of_ne h1] at hs
          exact hX s hs
      · intro s hs
        simp only [SLab.merge, h3, ite_false] at hs
        split_ifs at hs with h
        · exact absurd hs.symm h4
        · exact hX s hs

/-- If some site is touched by no gate of `S`, the process cannot end with one part. -/
theorem onePartProb_eq_zero (q : ℝ) (hn : 2 ≤ n) {S : List (Edge n)} {k : Fin n}
    (hk : ∀ e ∈ S, k ≠ e.1.1 ∧ k ≠ e.1.2) (τ : Config n) : onePartProb q S τ = 0 := by
  unfold onePartProb
  rw [tilt_oneG_eq_zero q hn S hk (SLab.init τ) fun s hs => hs, zero_div]

/-- The entry of the kernel in terms of the process. -/
private lemma kernel_eq {q : ℝ} (hq : 1 < q) (S : List (Edge n)) (σ τ : Config n) :
    tilt q (fun Y => sectorMass n q (parity τ) * Y.g σ) S (SLab.init τ) =
      schedKernel q (S.map toGate).reverse σ τ / sectorWeight q τ * (2 ^ n * piWeight q τ) := by
  have hmv : (schedKernel q (S.map toGate).reverse).mulVec (SLab.init τ).g σ =
      2 ^ n * schedKernel q (S.map toGate).reverse σ τ := by
    simp only [Matrix.mulVec, dotProduct, SLab.init_g]
    rw [Finset.sum_eq_single τ (fun y _ hy => by simp [hy]) (by simp)]
    simp only [ite_true]
    ring
  have hS : 0 < sectorMass n q (parity τ) :=
    Finset.sum_pos (fun y _ => piWeight_pos hq y) ⟨τ, by simp⟩
  have hπ := piWeight_pos hq τ
  rw [tilt_const_mul, ← schedKernel_mulVec hq, hmv, sectorWeight_eq]
  field_simp

/-- **Lower side for a fixed circuit**: for signs of equal parity the kernel of the circuit `S` is at least the
probability of ending with one part times the stationary weight of the sector. -/
theorem onePartProb_mul_le {q : ℝ} (hq : 1 < q) (S : List (Edge n)) {σ τ : Config n} (h : parity σ = parity τ) :
    onePartProb q S τ * sectorWeight q τ ≤ schedKernel q (S.map toGate).reverse σ τ := by
  have h1 : tilt q (oneG q) S (SLab.init τ) ≤
      tilt q (fun Y => sectorMass n q (parity τ) * Y.g σ) S (SLab.init τ) := by
    refine tilt_mono hq S _ fun Y hY => ?_
    rw [SLab.init_sgn] at hY
    rw [← hY]
    exact oneG_le hq σ Y (h.trans hY.symm)
  rw [kernel_eq hq, ← div_le_iff₀ (den_pos hq τ)] at h1
  exact (le_div_iff₀ (sectorWeight_pos hq τ)).1 h1

/-! ## Results for a random circuit -/

/-- The deviation `(5/8) (2q/(q+1))² (exp δ - 1 - δ)`, `δ = n ((q+1)/(q-1)) (1 - κ γ/2)^R`, `γ = ((q-1)/(q+1))²`. -/
def chainDev (n : ℕ) (q κ : ℝ) (R : ℕ) : ℝ :=
  5 / 8 * (2 * q / (q + 1)) ^ 2 *
    (Real.exp (n * ((q + 1) / (q - 1)) * (1 - κ * pPrime q / 2) ^ R) - 1 -
      n * ((q + 1) / (q - 1)) * (1 - κ * pPrime q / 2) ^ R)

open Classical in
private lemma mean_potential_le {q κ : ℝ} (hq : 1 < q) (hn : 1 ≤ n) (hκ : κ ≤ 1) (H : BlockRate n q κ)
    {Bs : List (RandomSchedule n)} {R : ℕ} (hR : R ≤ countBlocks (fun B => B.CrossesJointly κ) Bs) (τ : Config n) :
    cst q * (RandomSchedule.concat Bs).mean
        (fun S => tilt q (fun Y => pot ((q + 1) / (q - 1)) Y.parts * Y.h q) S (SLab.init τ)) ≤
      chainDev n q κ R * (2 ^ n * piWeight q τ) := by
  have ha : 0 ≤ (q + 1) / (q - 1) := div_nonneg (by linarith) (by linarith)
  have h := mean_tilt_pot_le hq hn hκ H ha Bs R hR (SLab.init τ)
  rw [SLab.init_parts, SLab.init_h] at h
  have hr : 0 ≤ 1 - κ * pPrime q / 2 := by nlinarith [pPrime_nonneg q, pPrime_le_one hq]
  have hb : pot ((q + 1) / (q - 1) * (1 - κ * pPrime q / 2) ^ R) n ≤
      Real.exp (n * ((q + 1) / (q - 1)) * (1 - κ * pPrime q / 2) ^ R) - 1 -
        n * ((q + 1) / (q - 1)) * (1 - κ * pPrime q / 2) ^ R := by
    have hb0 := mul_nonneg ha (pow_nonneg hr R)
    rw [mul_assoc]
    generalize (q + 1) / (q - 1) * (1 - κ * pPrime q / 2) ^ R = b at hb0 ⊢
    have h1 : (1 + b) ^ n ≤ Real.exp (n * b) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp b]) n
    unfold pot
    linarith
  have hc : 0 ≤ cst q := by unfold cst; positivity
  calc _ ≤ cst q * (pot ((q + 1) / (q - 1) * (1 - κ * pPrime q / 2) ^ R) n * (2 ^ n * piWeight q τ)) :=
        mul_le_mul_of_nonneg_left h hc
    _ ≤ cst q * (_ * (2 ^ n * piWeight q τ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (den_pos hq τ).le) hc
    _ = _ := by unfold chainDev cst; ring

open Classical in
/-- **Lower side for a random circuit**: if `R` of the independent blocks satisfy `CrossesJointly κ`, the process ends
with one part with probability at least `1 - chainDev n q κ R`. -/
theorem one_sub_chainDev_le {q κ : ℝ} (hq : 1 < q) (hn : 1 ≤ n) (hκ : κ ≤ 1) (H : BlockRate n q κ)
    {Bs : List (RandomSchedule n)} {R : ℕ} (hR : R ≤ countBlocks (fun B => B.CrossesJointly κ) Bs) (τ : Config n) :
    1 - chainDev n q κ R ≤ (RandomSchedule.concat Bs).mean fun S => onePartProb q S τ := by
  have hD := den_pos hq τ
  have h1 : ∀ S : List (Edge n), 2 ^ n * piWeight q τ ≤ tilt q (oneG q) S (SLab.init τ) +
      cst q * tilt q (fun Y => pot ((q + 1) / (q - 1)) Y.parts * Y.h q) S (SLab.init τ) := by
    intro S
    rw [← SLab.init_h, ← tilt_h hq S, ← tilt_const_mul, ← tilt_add]
    exact tilt_mono hq S _ fun Y _ => final_lower hq hn Y
  have h2 := (RandomSchedule.concat Bs).mean_mono h1
  rw [RandomSchedule.mean_const, RandomSchedule.mean_add, RandomSchedule.mean_const_mul] at h2
  have h3 := mean_potential_le hq hn hκ H hR τ
  have h4 : (RandomSchedule.concat Bs).mean (fun S => onePartProb q S τ) =
      (RandomSchedule.concat Bs).mean (fun S => tilt q (oneG q) S (SLab.init τ)) / (2 ^ n * piWeight q τ) := by
    simp only [onePartProb, div_eq_mul_inv, mean_mul_const]
  rw [h4, le_div_iff₀ hD]
  linarith

open Classical in
/-- **Upper side for a random circuit**: if `R` of the independent blocks satisfy `CrossesJointly κ`, then for signs of
equal parity the averaged kernel of the circuit is at most `1 + chainDev n q κ R` times the stationary weight. -/
theorem mean_schedKernel_le {q κ : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hκ : κ ≤ 1) (H : BlockRate n q κ)
    {Bs : List (RandomSchedule n)} {R : ℕ} (hR : R ≤ countBlocks (fun B => B.CrossesJointly κ) Bs) {σ τ : Config n}
    (h : parity σ = parity τ) :
    (RandomSchedule.concat Bs).mean (fun S => schedKernel q (S.map toGate).reverse σ τ) ≤
      (1 + chainDev n q κ R) * sectorWeight q τ := by
  have hq1 : 1 < q := by linarith
  have hD := den_pos hq1 τ
  have hs := sectorWeight_pos hq1 τ
  have h1 : ∀ S : List (Edge n),
      schedKernel q (S.map toGate).reverse σ τ / sectorWeight q τ * (2 ^ n * piWeight q τ) ≤ 2 ^ n * piWeight q τ +
        cst q * tilt q (fun Y => pot ((q + 1) / (q - 1)) Y.parts * Y.h q) S (SLab.init τ) := by
    intro S
    rw [← kernel_eq hq1, ← SLab.init_h, ← tilt_h hq1 S, ← tilt_const_mul, ← tilt_add]
    refine tilt_mono hq1 S _ fun Y hY => ?_
    rw [SLab.init_sgn] at hY
    rw [← hY]
    exact final_upper hq hn σ Y (h.trans hY.symm)
  have h2 := (RandomSchedule.concat Bs).mean_mono h1
  rw [RandomSchedule.mean_add, RandomSchedule.mean_const, RandomSchedule.mean_const_mul, mean_mul_const] at h2
  have h3 := mean_potential_le hq1 (by omega) hκ H hR τ
  have h4 := h2.trans (add_le_add_right h3 _)
  have h5 : (RandomSchedule.concat Bs).mean (fun S => schedKernel q (S.map toGate).reverse σ τ / sectorWeight q τ) ≤
      1 + chainDev n q κ R := by
    refine le_of_mul_le_mul_right ?_ hD
    linarith
  simp only [div_eq_mul_inv, mean_mul_const] at h5
  rwa [← div_eq_mul_inv, div_le_iff₀ hs] at h5

end StrongDesign
