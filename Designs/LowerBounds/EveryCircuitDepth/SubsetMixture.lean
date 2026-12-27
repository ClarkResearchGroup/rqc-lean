import Designs.TwoCopies.SupportCoupling.Coupling
import Designs.TwoCopies.VoterReduction.Coins

/-!
# The support chain as a random subset of the voter set

Take a uniformly random Pauli string on the sites of a set `D`: every site of `D` is in its support with probability
`1 - 1/q²`, independently of the other sites. A gate maps this mixture to the mixture for the random set that `D` becomes
under one gate of the biased voter model. So the support chain, started from a random subset of `D`, is at the end a random
subset of the voter set started from `D`.

## Main definitions

* `mixEx b D F`: the mean of `F` over a random subset of `D` that leaves out every site with probability `b`.
* `suppStep q e F W`: the mean of `F` after one gate of the support chain from `W`.

## Main results

* `mixEx_card_sq`: the second moment of the size of the random subset.
* `mixEx_suppStep`: one gate.
* `mixEx_suppEx`: any gate list. The support chain reads the list from the end, so the voter model runs through the reversed
  list.
-/

open Finset

noncomputable section

namespace StrongDesign.LayerHoles

open Graphical

variable {n : ℕ}

/-! ## A random subset -/

/-- The mean of `F` over a random subset of `D` that leaves out every site of `D` with probability `b`, independently. -/
def mixEx (b : ℝ) (D : Finset (Fin n)) (F : Finset (Fin n) → ℝ) : ℝ :=
  ∑ T ∈ D.powerset, (1 - b) ^ T.card * b ^ (D.card - T.card) * F T

theorem mixEx_congr (b : ℝ) {D : Finset (Fin n)} {F G : Finset (Fin n) → ℝ} (h : ∀ T, T ⊆ D → F T = G T) :
    mixEx b D F = mixEx b D G := by
  unfold mixEx
  exact sum_congr rfl fun T hT => by rw [h T (mem_powerset.1 hT)]

theorem mixEx_const_mul (b : ℝ) (D : Finset (Fin n)) (c : ℝ) (F : Finset (Fin n) → ℝ) :
    mixEx b D (fun T => c * F T) = c * mixEx b D F := by
  unfold mixEx
  rw [mul_sum]
  exact sum_congr rfl fun T _ => by ring

theorem mixEx_add (b : ℝ) (D : Finset (Fin n)) (F G : Finset (Fin n) → ℝ) :
    mixEx b D (fun T => F T + G T) = mixEx b D F + mixEx b D G := by
  unfold mixEx
  rw [← sum_add_distrib]
  exact sum_congr rfl fun T _ => by ring

theorem mixEx_one (b : ℝ) (D : Finset (Fin n)) : mixEx b D (fun _ => 1) = 1 := by
  unfold mixEx
  simp only [mul_one]
  rw [sum_pow_mul_eq_add_pow, sub_add_cancel, one_pow]

theorem mixEx_mono {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (D : Finset (Fin n)) {F G : Finset (Fin n) → ℝ}
    (h : ∀ T, F T ≤ G T) : mixEx b D F ≤ mixEx b D G := by
  unfold mixEx
  exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (h T)
    (mul_nonneg (pow_nonneg (sub_nonneg.2 hb1) _) (pow_nonneg hb0 _))

theorem mixEx_empty (b : ℝ) (F : Finset (Fin n) → ℝ) : mixEx b ∅ F = F ∅ := by
  unfold mixEx
  rw [powerset_empty, sum_singleton, card_empty, Nat.sub_self, pow_zero, pow_zero]
  simp only [one_mul]

/-- One more site. -/
theorem mixEx_insert (b : ℝ) {i : Fin n} {D : Finset (Fin n)} (hi : i ∉ D) (F : Finset (Fin n) → ℝ) :
    mixEx b (insert i D) F = b * mixEx b D F + (1 - b) * mixEx b D (fun T => F (insert i T)) := by
  unfold mixEx
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun T hT => ?_) (sum_congr rfl fun T hT => ?_)
  · have h1 : T.card ≤ D.card := card_le_card (mem_powerset.1 hT)
    have h2 : (insert i D).card - T.card = (D.card - T.card) + 1 := by
      have h3 := card_insert_of_notMem hi
      omega
    rw [h2, pow_succ]
    ring
  · have hiT : i ∉ T := fun h => hi (mem_powerset.1 hT h)
    have h2 : (insert i D).card - (insert i T).card = D.card - T.card := by
      have h3 := card_insert_of_notMem hi
      have h4 := card_insert_of_notMem hiT
      omega
    have h3 : (insert i T).card = T.card + 1 := card_insert_of_notMem hiT
    rw [h2, h3, pow_succ]
    ring

theorem mixEx_singleton (b : ℝ) (x : Fin n) (F : Finset (Fin n) → ℝ) :
    mixEx b {x} F = b * F ∅ + (1 - b) * F {x} := by
  have h := mixEx_insert b (notMem_empty x) F
  have e : insert x (∅ : Finset (Fin n)) = {x} := by
    ext y
    simp
  rw [mixEx_empty, mixEx_empty, e] at h
  exact h

/-- Two more sites. -/
theorem mixEx_insert_insert (b : ℝ) {i j : Fin n} (hij : i ≠ j) {R : Finset (Fin n)} (hi : i ∉ R) (hj : j ∉ R)
    (F : Finset (Fin n) → ℝ) :
    mixEx b (insert i (insert j R)) F =
      b * (b * mixEx b R F + (1 - b) * mixEx b R (fun T => F (insert j T))) +
        (1 - b) * (b * mixEx b R (fun T => F (insert i T)) +
          (1 - b) * mixEx b R (fun T => F (insert i (insert j T)))) := by
  have hi' : i ∉ insert j R := by
    rw [mem_insert]
    rintro (h | h)
    · exact hij h
    · exact hi h
  have h1 := mixEx_insert b hi' F
  have h2 := mixEx_insert b hj F
  have h3 : mixEx b (insert j R) (fun T => F (insert i T)) =
      b * mixEx b R (fun T => F (insert i T)) + (1 - b) * mixEx b R (fun T => F (insert i (insert j T))) :=
    mixEx_insert b hj fun T => F (insert i T)
  rw [h1, h2, h3]

/-- The mean square distance of the size of the random subset from any number `y`. -/
theorem mixEx_card_sq (b : ℝ) (D : Finset (Fin n)) : ∀ y : ℝ,
    mixEx b D (fun T => ((T.card : ℝ) - y) ^ 2) = ((1 - b) * D.card - y) ^ 2 + b * (1 - b) * D.card := by
  induction D using Finset.induction_on with
  | empty =>
    intro y
    rw [mixEx_empty, card_empty, Nat.cast_zero]
    ring
  | insert i D hi ih =>
    intro y
    have h1 : mixEx b (insert i D) (fun T => ((T.card : ℝ) - y) ^ 2) =
        b * mixEx b D (fun T => ((T.card : ℝ) - y) ^ 2) +
          (1 - b) * mixEx b D (fun T => (((insert i T).card : ℝ) - y) ^ 2) := mixEx_insert b hi _
    have h2 : mixEx b D (fun T => (((insert i T).card : ℝ) - y) ^ 2) =
        mixEx b D (fun T => ((T.card : ℝ) - (y - 1)) ^ 2) := by
      refine mixEx_congr b fun T hT => ?_
      have h3 : ((insert i T).card : ℝ) = T.card + 1 := by
        rw [card_insert_of_notMem (fun h => hi (hT h)), Nat.cast_add, Nat.cast_one]
      rw [h3]
      ring
    have h4 : ((insert i D).card : ℝ) = D.card + 1 := by
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [h1, h2, ih y, ih (y - 1), h4]
    ring

/-! ## One gate of the support chain -/

/-- The mean of `F` after one gate of the support chain from `W`. -/
def suppStep (q : ℕ) (e : Edge n) (F : Finset (Fin n) → ℝ) (W : Finset (Fin n)) : ℝ :=
  ∑ mk, wt q mk * F (gateS e mk W)

theorem suppStep_inactive (q : ℕ) (e : Edge n) (F : Finset (Fin n) → ℝ) {W : Finset (Fin n)} (h1 : e.1.1 ∉ W)
    (h2 : e.1.2 ∉ W) : suppStep q e F W = F W := by
  have hb : bits e W = (false, false) := by
    simp [bits, h1, h2]
  have hs : ∀ mk : Mark, suppOut mk (false, false) = (false, false) := by
    intro mk
    fin_cases mk <;> rfl
  have g : ∀ mk : Mark, gateS e mk W = W := by
    intro mk
    rw [gateS, hb, hs, setPair_eq_iff]
    exact ⟨rfl, iff_of_false h1 Bool.false_ne_true, iff_of_false h2 Bool.false_ne_true⟩
  unfold suppStep
  simp only [g]
  rw [← sum_mul, sum_wt, one_mul]

theorem setPair_tt (e : Edge n) (W : Finset (Fin n)) :
    setPair e true true W = insert e.1.1 (insert e.1.2 (rest e W)) := by
  rw [setPair_eq_iff]
  refine ⟨?_, by simp, by simp⟩
  ext x
  simp only [rest, mem_filter, mem_insert]
  tauto

theorem setPair_tf (e : Edge n) (W : Finset (Fin n)) : setPair e true false W = insert e.1.1 (rest e W) := by
  rw [setPair_eq_iff]
  refine ⟨?_, by simp, by simp [rest, Ne.symm e.2]⟩
  ext x
  simp only [rest, mem_filter, mem_insert]
  tauto

theorem setPair_ft (e : Edge n) (W : Finset (Fin n)) : setPair e false true W = insert e.1.2 (rest e W) := by
  rw [setPair_eq_iff]
  refine ⟨?_, by simp [rest, e.2], by simp⟩
  ext x
  simp only [rest, mem_filter, mem_insert]
  tauto

theorem suppStep_active (q : ℕ) (e : Edge n) (F : Finset (Fin n) → ℝ) {W : Finset (Fin n)}
    (h : e.1.1 ∈ W ∨ e.1.2 ∈ W) : suppStep q e F W =
      coefA q * F (insert e.1.1 (insert e.1.2 (rest e W))) + coefB q * F (insert e.1.1 (rest e W)) +
        coefB q * F (insert e.1.2 (rest e W)) := by
  have hb : ((bits e W).1 || (bits e W).2) = true := by
    simpa [bits] using h
  have g0 : gateS e 0 W = insert e.1.1 (insert e.1.2 (rest e W)) := by
    have h0 : gateS e 0 W =
        setPair e ((bits e W).1 || (bits e W).2) ((bits e W).1 || (bits e W).2) W := rfl
    rw [h0, hb, setPair_tt]
  have g1 : gateS e 1 W = insert e.1.1 (rest e W) := by
    have h0 : gateS e 1 W = setPair e ((bits e W).1 || (bits e W).2) false W := rfl
    rw [h0, hb, setPair_tf]
  have g2 : gateS e 2 W = insert e.1.2 (rest e W) := by
    have h0 : gateS e 2 W = setPair e false ((bits e W).1 || (bits e W).2) W := rfl
    rw [h0, hb, setPair_ft]
  have h3 : suppStep q e F W =
      wt q 0 * F (gateS e 0 W) + wt q 1 * F (gateS e 1 W) + wt q 2 * F (gateS e 2 W) :=
    Fin.sum_univ_three fun mk => wt q mk * F (gateS e mk W)
  have w0 : wt q 0 = coefA q := rfl
  have w1 : wt q 1 = coefB q := rfl
  have w2 : wt q 2 = coefB q := rfl
  rw [h3, g0, g1, g2, w0, w1, w2]

/-- A set is determined by its two sites on the gate and the rest. -/
theorem exists_rest (e : Edge n) (D : Finset (Fin n)) : ∃ R : Finset (Fin n), e.1.1 ∉ R ∧ e.1.2 ∉ R ∧
    (D = R ∨ D = insert e.1.1 R ∨ D = insert e.1.2 R ∨ D = insert e.1.1 (insert e.1.2 R)) := by
  have hij : e.1.1 ≠ e.1.2 := e.2
  refine ⟨(D.erase e.1.1).erase e.1.2, ?_, ?_, ?_⟩
  · intro h
    exact notMem_erase _ _ (mem_of_mem_erase h)
  · exact notMem_erase _ _
  · by_cases h1 : e.1.1 ∈ D <;> by_cases h2 : e.1.2 ∈ D
    · right
      right
      right
      rw [insert_erase (mem_erase.2 ⟨hij.symm, h2⟩), insert_erase h1]
    · right
      left
      have h3 : e.1.2 ∉ D.erase e.1.1 := fun h' => h2 (mem_of_mem_erase h')
      rw [erase_eq_of_notMem h3, insert_erase h1]
    · right
      right
      left
      rw [erase_eq_of_notMem h1, insert_erase h2]
    · left
      rw [erase_eq_of_notMem h1, erase_eq_of_notMem h2]

theorem rest_eq (e : Edge n) {T W : Finset (Fin n)} (h1 : e.1.1 ∉ T) (h2 : e.1.2 ∉ T)
    (hW : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ W ↔ x ∈ T)) : rest e W = T := by
  ext x
  simp only [rest, mem_filter]
  constructor
  · rintro ⟨h, hi, hj⟩
    exact (hW x hi hj).1 h
  · intro h
    have hi : x ≠ e.1.1 := by
      intro hh
      rw [hh] at h
      exact h1 h
    have hj : x ≠ e.1.2 := by
      intro hh
      rw [hh] at h
      exact h2 h
    exact ⟨(hW x hi hj).2 h, hi, hj⟩

/-- One gate that acts, averaged over the rest of the set. -/
theorem mixEx_suppStep_active (b : ℝ) (q : ℕ) (e : Edge n) (F : Finset (Fin n) → ℝ) {R : Finset (Fin n)}
    (w : Finset (Fin n) → Finset (Fin n))
    (hw : ∀ T, T ⊆ R → (e.1.1 ∈ w T ∨ e.1.2 ∈ w T) ∧ rest e (w T) = T) :
    mixEx b R (fun T => suppStep q e F (w T)) =
      coefA q * mixEx b R (fun T => F (insert e.1.1 (insert e.1.2 T))) +
        coefB q * mixEx b R (fun T => F (insert e.1.1 T)) + coefB q * mixEx b R (fun T => F (insert e.1.2 T)) := by
  have h1 : mixEx b R (fun T => suppStep q e F (w T)) =
      mixEx b R (fun T => (coefA q * F (insert e.1.1 (insert e.1.2 T)) + coefB q * F (insert e.1.1 T)) +
        coefB q * F (insert e.1.2 T)) := by
    refine mixEx_congr b fun T hT => ?_
    have h2 := suppStep_active q e F (hw T hT).1
    rw [(hw T hT).2] at h2
    exact h2
  have h2 := mixEx_add b R (fun T => coefA q * F (insert e.1.1 (insert e.1.2 T)) + coefB q * F (insert e.1.1 T))
    (fun T => coefB q * F (insert e.1.2 T))
  have h3 := mixEx_add b R (fun T => coefA q * F (insert e.1.1 (insert e.1.2 T)))
    (fun T => coefB q * F (insert e.1.1 T))
  have h4 := mixEx_const_mul b R (coefA q) (fun T => F (insert e.1.1 (insert e.1.2 T)))
  have h5 := mixEx_const_mul b R (coefB q) (fun T => F (insert e.1.1 T))
  have h6 := mixEx_const_mul b R (coefB q) (fun T => F (insert e.1.2 T))
  exact h1.trans (h2.trans (congrArg₂ (· + ·) (h3.trans (congrArg₂ (· + ·) h4 h5)) h6))

/-! ## One gate of the voter model -/

/-- The identities between the probabilities of the two chains, with `b = 1/q²`. -/
theorem coef_identities {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : b = 1 / (q : ℝ) ^ 2) :
    (1 - b ^ 2) * coefA q = (1 - b) ^ 2 ∧ (1 - b ^ 2) * coefB q = b * (1 - b) ∧
      (1 - b) * coefA q = coefP q * (1 - b) ^ 2 ∧ (1 - b) * coefB q = coefP q * (b * (1 - b)) ∧
      b = coefP q * b ^ 2 + (1 - coefP q) := by
  have hq0 : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (q : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = coefB q := ⟨_, rfl⟩
  have hby : b * y = 1 := by
    rw [hb, hy]
    exact div_mul_cancel₀ _ hq0.ne'
  have hky : k * (y + 1) = 1 := by
    rw [hk, hy, coefB]
    exact div_mul_cancel₀ _ (add_pos hq0 one_pos).ne'
  have hA : coefA q = (y - 1) * k := by
    rw [hk, hy]
    exact coefA_eq_mul q
  have hP : coefP q = y * k := by
    have h1 := one_sub_coefP q
    rw [← hk] at h1
    linear_combination -h1 - hky
  have h2 : (1 - b ^ 2) * k = b * (1 - b) := by
    linear_combination (1 - b) * b * hky - (1 - b) * k * hby
  rw [← hk, hA, hP]
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · linear_combination (y - 1) * h2 + (1 - b) * hby
  · linear_combination (1 - b) * k * hby
  · linear_combination -(1 - b) * k * hby
  · linear_combination (1 - b) * hky + (k - k * b) * hby

/-- **One gate.** A random subset of `D` after one gate of the support chain has the law of a random subset of the set that
`D` becomes under one gate of the voter model. -/
theorem mixEx_suppStep {q : ℕ} (hq : 1 ≤ q) (e : Edge n) (F : Finset (Fin n) → ℝ) (D : Finset (Fin n)) :
    mixEx (1 / (q : ℝ) ^ 2) D (suppStep q e F) =
      coefP q * mixEx (1 / (q : ℝ) ^ 2) (Coins.step D e true) F +
        (1 - coefP q) * mixEx (1 / (q : ℝ) ^ 2) (Coins.step D e false) F := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / (q : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hb]
  obtain ⟨e1, e2, e3, e4, e5⟩ := coef_identities hq hb
  have hij : e.1.1 ≠ e.1.2 := e.2
  obtain ⟨R, hi, hj, hD⟩ := exists_rest e D
  have hiT : ∀ T, T ⊆ R → e.1.1 ∉ T := fun T hT h => hi (hT h)
  have hjT : ∀ T, T ⊆ R → e.1.2 ∉ T := fun T hT h => hj (hT h)
  -- the four values of the mean of one step
  have m0 : mixEx b R (suppStep q e F) = mixEx b R F :=
    mixEx_congr b fun T hT => suppStep_inactive q e F (hiT T hT) (hjT T hT)
  have mi : mixEx b R (fun T => suppStep q e F (insert e.1.1 T)) =
      coefA q * mixEx b R (fun T => F (insert e.1.1 (insert e.1.2 T))) +
        coefB q * mixEx b R (fun T => F (insert e.1.1 T)) + coefB q * mixEx b R (fun T => F (insert e.1.2 T)) :=
    mixEx_suppStep_active b q e F (R := R) (fun T => insert e.1.1 T) fun T hT =>
    ⟨Or.inl (mem_insert_self _ _), rest_eq e (hiT T hT) (hjT T hT) fun x hx _ => by simp [hx]⟩
  have mj : mixEx b R (fun T => suppStep q e F (insert e.1.2 T)) =
      coefA q * mixEx b R (fun T => F (insert e.1.1 (insert e.1.2 T))) +
        coefB q * mixEx b R (fun T => F (insert e.1.1 T)) + coefB q * mixEx b R (fun T => F (insert e.1.2 T)) :=
    mixEx_suppStep_active b q e F (R := R) (fun T => insert e.1.2 T) fun T hT =>
    ⟨Or.inr (mem_insert_self _ _), rest_eq e (hiT T hT) (hjT T hT) fun x _ hx => by simp [hx]⟩
  have mij : mixEx b R (fun T => suppStep q e F (insert e.1.1 (insert e.1.2 T))) =
      coefA q * mixEx b R (fun T => F (insert e.1.1 (insert e.1.2 T))) +
        coefB q * mixEx b R (fun T => F (insert e.1.1 T)) + coefB q * mixEx b R (fun T => F (insert e.1.2 T)) :=
    mixEx_suppStep_active b q e F (R := R) (fun T => insert e.1.1 (insert e.1.2 T)) fun T hT =>
    ⟨Or.inl (mem_insert_self _ _), rest_eq e (hiT T hT) (hjT T hT) fun x hx hx' => by simp [hx, hx']⟩
  have f2 := mixEx_insert_insert b hij hi hj F
  rcases hD with hD | hD | hD | hD
  · -- no site of the gate is in the set
    have hc : ¬ IsConflict D e := by
      rw [hD]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hi h
      · exact hj h
    rw [Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc, hD, m0]
    ring
  · -- the first site is in the set
    have hj' : e.1.2 ∉ insert e.1.1 R := by
      rw [mem_insert]
      rintro (h | h)
      · exact hij h.symm
      · exact hj h
    have hc : IsConflict D e := by
      rw [hD]
      exact Or.inl ⟨mem_insert_self _ _, hj'⟩
    have s1 : insert e.1.1 (insert e.1.2 D) = insert e.1.1 (insert e.1.2 R) := by
      rw [hD]
      ext x
      simp only [mem_insert]
      tauto
    have s2 : (D.erase e.1.1).erase e.1.2 = R := by
      rw [hD, erase_insert hi, erase_eq_of_notMem hj]
    have g : mixEx b (insert e.1.1 R) (suppStep q e F) = b * mixEx b R (suppStep q e F) +
        (1 - b) * mixEx b R (fun T => suppStep q e F (insert e.1.1 T)) := mixEx_insert b hi (suppStep q e F)
    rw [Coins.step_true hc, Coins.step_false hc, s1, s2, f2, hD, g, m0, mi]
    linear_combination mixEx b R F * e5 + mixEx b R (fun T => F (insert e.1.1 (insert e.1.2 T))) * e3 +
      (mixEx b R (fun T => F (insert e.1.1 T)) + mixEx b R (fun T => F (insert e.1.2 T))) * e4
  · -- the second site is in the set
    have hi' : e.1.1 ∉ insert e.1.2 R := by
      rw [mem_insert]
      rintro (h | h)
      · exact hij h
      · exact hi h
    have hc : IsConflict D e := by
      rw [hD]
      exact Or.inr ⟨hi', mem_insert_self _ _⟩
    have s1 : insert e.1.1 (insert e.1.2 D) = insert e.1.1 (insert e.1.2 R) := by
      rw [hD]
      ext x
      simp only [mem_insert]
      tauto
    have s2 : (D.erase e.1.1).erase e.1.2 = R := by
      rw [hD, erase_eq_of_notMem hi', erase_insert hj]
    have g : mixEx b (insert e.1.2 R) (suppStep q e F) = b * mixEx b R (suppStep q e F) +
        (1 - b) * mixEx b R (fun T => suppStep q e F (insert e.1.2 T)) := mixEx_insert b hj (suppStep q e F)
    rw [Coins.step_true hc, Coins.step_false hc, s1, s2, f2, hD, g, m0, mj]
    linear_combination mixEx b R F * e5 + mixEx b R (fun T => F (insert e.1.1 (insert e.1.2 T))) * e3 +
      (mixEx b R (fun T => F (insert e.1.1 T)) + mixEx b R (fun T => F (insert e.1.2 T))) * e4
  · -- both sites are in the set
    have hc : ¬ IsConflict D e := by
      rw [hD]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h (mem_insert_of_mem (mem_insert_self _ _))
      · exact h (mem_insert_self _ _)
    have g := mixEx_insert_insert b hij hi hj (suppStep q e F)
    rw [Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc, hD, g, m0, mi, mj, mij, f2]
    linear_combination mixEx b R (fun T => F (insert e.1.1 (insert e.1.2 T))) * e1 +
      (mixEx b R (fun T => F (insert e.1.1 T)) + mixEx b R (fun T => F (insert e.1.2 T))) * e2

/-! ## Any gate list -/

/-- **The support chain from the voter model.** The support chain of the list `S`, started from a random subset of `D`, ends
in a random subset of the voter set that starts from `D` and runs through the reversed list. -/
theorem mixEx_suppEx {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) : ∀ (F : Finset (Fin n) → ℝ) (D : Finset (Fin n)),
    mixEx (1 / (q : ℝ) ^ 2) D (fun V => suppEx q S fun φ => F (φ V)) =
      Coins.ex q S.reverse D (fun D' => mixEx (1 / (q : ℝ) ^ 2) D' F) := by
  induction S with
  | nil =>
    intro F D
    have h : (fun V => suppEx q ([] : List (Edge n)) fun φ => F (φ V)) = F :=
      funext fun V => suppEx_nil q fun φ => F (φ V)
    rw [List.reverse_nil, Coins.ex_nil]
    exact congrArg (mixEx (1 / (q : ℝ) ^ 2) D) h
  | cons e S ih =>
    intro F D
    have h : (fun V => suppEx q (e :: S) fun φ => F (φ V)) =
        fun V => suppEx q S fun φ => suppStep q e F (φ V) := by
      funext V
      rw [suppEx_cons]
      exact (markEx_sum_comm q S.length fun mk m => F (gateS e mk (suppMap S.get m V))).symm
    rw [h, ih (suppStep q e F) D, List.reverse_cons, Coins.ex_append]
    refine Coins.ex_congr q _ D fun D' => ?_
    rw [Coins.ex_cons, Coins.ex_nil, Coins.ex_nil]
    exact mixEx_suppStep hq e F D'

end StrongDesign.LayerHoles

end
