import Designs.Weak.Relative.SecondMoments.Collision.Main
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Circuit
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Loose
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Statement
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Step

/-!
# Collision probability and relative error, random edges: the proof

`collisionRelativeRandomEdges`: if at least `C E` independent uniformly random edges of a connected graph with `E` edges
act before a fixed circuit `S`, the averaged label chain is close to Haar in relative error, by at most
`C exp (- T/(C E))` times the deviation of `S` alone at the labels that are all `+`.
`anticoncentrationRelativeRandomEdges` is the consequence for circuits.

The proof follows `collisionRelative`. The random edges are split into three parts.

* The first `t ≤ (C₁ + 1) E` edges turn the point mass into a mixture of unit states with rare single sites
  (`looseRare_randomEdges`), so that its deviation from Haar is bounded by coefficients on sets of sites.
* On average, one random edge acts on these coefficients as `edgeStep` (`mean_setAct`). The next `k ≤ (K₁ + 1) E` edges
  remove the cost of the cuts (`iterate_le`, `rate_power`). Both parts together are `exists_burn_in`.
* Every further edge gives a factor `exp (- (1 - 2u)/(2E))` (`iterate_transient_le`), because every transient set has at
  least one cut along the order of the sites.

`abs_mean_relDev_le_of` puts the parts together, and `rate_split` replaces the number of edges in the third part by the
total number.
-/

noncomputable section

namespace BlockEquilibration.Collision.RandomEdges.MainProof

open StrongDesign StrongKDesign BlockEquilibration.Collision.MainSteps

variable {n : ℕ} {q : ℝ}

/-! ## One random edge on coefficients -/

section OneEdge

variable {w : Edge n → ℝ}

theorem edgeStep_add (f g : Finset (Fin n) → ℝ) : edgeStep q w (f + g) = edgeStep q w f + edgeStep q w g := by
  funext A
  change ∑ e, w e * setStep q (toGate e) (f + g) A =
    ∑ e, w e * setStep q (toGate e) f A + ∑ e, w e * setStep q (toGate e) g A
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : setStep q (toGate e) (f + g) A = setStep q (toGate e) f A + setStep q (toGate e) g A :=
    congrFun (setStep_add (toGate e) f g) A
  rw [h, mul_add]

theorem edgeStep_smul (c : ℝ) (f : Finset (Fin n) → ℝ) : edgeStep q w (c • f) = c • edgeStep q w f := by
  funext A
  change ∑ e, w e * setStep q (toGate e) (c • f) A = c * ∑ e, w e * setStep q (toGate e) f A
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : setStep q (toGate e) (c • f) A = c * setStep q (toGate e) f A :=
    congrFun (setStep_smul (toGate e) c f) A
  rw [h]
  ring

/-- The empty set and the set of all sites do not move. -/
theorem edgeStep_fixed (h1 : ∑ e, w e = 1) {A : Finset (Fin n)} (hA : ∀ i j : Fin n, i ∈ A ↔ j ∈ A)
    (c : Finset (Fin n) → ℝ) : edgeStep q w c A = c A := by
  have h : ∀ e : Edge n, setStep q (toGate e) c A = c A := fun e => ite_eq_left (hA (toGate e).fst (toGate e).snd)
  calc edgeStep q w c A = ∑ e, w e * c A := Finset.sum_congr rfl fun e _ => by rw [h e]
    _ = c A := by rw [← Finset.sum_mul, h1, one_mul]

theorem edgeStep_of_not_transient (h1 : ∑ e, w e = 1) (c : Finset (Fin n) → ℝ) {A : Finset (Fin n)}
    (hA : ¬Transient A) : edgeStep q w c A = c A := by
  refine edgeStep_fixed h1 (fun i j => ?_) c
  rcases Walks.eq_of_not_transient hA with h | h
  · rw [h]
    exact iff_of_false (Finset.notMem_empty i) (Finset.notMem_empty j)
  · rw [h]
    exact iff_of_true (Finset.mem_univ i) (Finset.mem_univ j)

theorem iterate_of_not_transient (h1 : ∑ e, w e = 1) (c : Finset (Fin n) → ℝ) {A : Finset (Fin n)}
    (hA : ¬Transient A) (k : ℕ) : (edgeStep q w)^[k] c A = c A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (edgeStep q w)^[k + 1] c A = edgeStep q w ((edgeStep q w)^[k] c) A :=
      congrFun (Function.iterate_succ_apply' (edgeStep q w) k c) A
    exact h.trans ((edgeStep_of_not_transient h1 _ hA).trans ih)

end OneEdge

/-- A step with `StepBound` that fixes the values at the empty set and the set of all sites gives a factor `κ 1`,
because every transient set has a cut. -/
theorem iterate_transient_le {F : List (Fin n)} (hF : IsOrder F) {κ : ℕ → ℝ} (hκ : 0 ≤ κ 1)
    {T : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ} (hT1 : StepBound F 1 κ T)
    (hsmul : ∀ (c : ℝ) f, T (c • f) = c • T f)
    (hfix : ∀ (f : Finset (Fin n) → ℝ) (A : Finset (Fin n)), ¬Transient A → T f A = f A) (m : ℕ) :
    ∀ (c : Finset (Fin n) → ℝ) (M : ℝ), 0 ≤ M → (∀ A, c A ≤ if Transient A then M else 0) →
      ∀ A, T^[m] c A ≤ if Transient A then κ 1 ^ m * M else 0 := by
  induction m with
  | zero =>
    intro c M _ hc A
    have h : T^[0] c A = c A := rfl
    rw [h, pow_zero, one_mul]
    exact hc A
  | succ m ih =>
    intro c M hM hc A
    have h1 : ∀ B, T c B ≤ if Transient B then κ 1 * M else 0 := by
      intro B
      by_cases hB : Transient B
      · have h2 : ∀ B', c B' ≤ if Transient B' then M * (1 : ℝ) ^ (symmDiff B B').card else 0 := by
          intro B'
          have h := hc B'
          rw [one_pow, mul_one]
          exact h
        have h3 : T c B ≤ M * (κ 1 * (1 : ℝ) ^ (symmDiff B B).card) :=
          Walks.step_le hT1 hsmul hM le_rfl hB (Walks.one_le_cuts hF hB) h2
        rw [one_pow, mul_one] at h3
        rw [ite_eq_left hB]
        exact h3.trans (le_of_eq (mul_comm _ _))
      · have h := hc B
        rw [ite_eq_right hB] at h ⊢
        rw [hfix c B hB]
        exact h
    have h2 := ih (T c) (κ 1 * M) (mul_nonneg hκ hM) h1 A
    have h3 : κ 1 ^ m * (κ 1 * M) = κ 1 ^ (m + 1) * M := by ring
    have h4 : T^[m + 1] c A = T^[m] (T c) A := rfl
    rw [h3] at h2
    rw [h4]
    exact h2

/-! ## Averages over the schedule -/

theorem abs_mean_le (X : RandomSchedule n) {f g : List (Edge n) → ℝ} (h : ∀ L, |f L| ≤ g L) :
    |X.mean f| ≤ X.mean g := by
  have h1 : X.mean (fun L => -1 * g L) ≤ X.mean f := X.mean_mono fun L => by
    change -1 * g L ≤ f L
    have h2 := (abs_le.1 (h L)).1
    linarith only [h2]
  have h3 : X.mean (fun L => -1 * g L) = -1 * X.mean g := X.mean_const_mul (-1) g
  rw [h3] at h1
  exact abs_le.2 ⟨by linarith only [h1], X.mean_mono fun L => (abs_le.1 (h L)).2⟩

/-- A gate acts linearly on coefficients, so it commutes with averages. -/
theorem mean_setStep (X : RandomSchedule n) (e : Gate n) (h : List (Edge n) → Finset (Fin n) → ℝ)
    (A : Finset (Fin n)) :
    X.mean (fun L => setStep q e (h L) A) = setStep q e (fun B => X.mean fun L => h L B) A := by
  by_cases hc : e.fst ∈ A ↔ e.snd ∈ A
  · have e1 : ∀ c : Finset (Fin n) → ℝ, setStep q e c A = c A := fun c => ite_eq_left hc
    have e2 : (fun L => setStep q e (h L) A) = fun L => h L A := funext fun L => e1 (h L)
    exact (congrArg X.mean e2).trans (e1 fun B => X.mean fun L => h L B).symm
  · obtain ⟨I, hI⟩ : ∃ I : Finset (Fin n), I = insert e.fst (insert e.snd A) := ⟨_, rfl⟩
    obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin n), J = (A.erase e.fst).erase e.snd := ⟨_, rfl⟩
    have e1 : ∀ c : Finset (Fin n) → ℝ, setStep q e c A = moveRate q * (c I + c J) := by
      intro c
      rw [hI, hJ]
      exact ite_eq_right hc
    have e2 : (fun L => setStep q e (h L) A) = fun L => moveRate q * (h L I + h L J) := funext fun L => e1 (h L)
    have e3 : X.mean (fun L => moveRate q * (h L I + h L J)) = moveRate q * X.mean (fun L => h L I + h L J) :=
      X.mean_const_mul (moveRate q) fun L => h L I + h L J
    have e4 : X.mean (fun L => h L I + h L J) = X.mean (fun L => h L I) + X.mean (fun L => h L J) :=
      X.mean_add (fun L => h L I) fun L => h L J
    have e5 : moveRate q * X.mean (fun L => h L I + h L J) =
        moveRate q * (X.mean (fun L => h L I) + X.mean (fun L => h L J)) := congrArg (fun z : ℝ => moveRate q * z) e4
    exact (congrArg X.mean e2).trans (e3.trans (e5.trans (e1 fun B => X.mean fun L => h L B).symm))

section Means

variable {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)

/-- **The average of independent edges on coefficients is `edgeStep` iterated.** -/
theorem mean_setAct (s : ℕ) (c : Finset (Fin n) → ℝ) :
    ∀ A, (iidSchedule w h0 h1 s).mean (fun L => setAct q (L.map toGate) c A) = (edgeStep q w)^[s] c A := by
  induction s with
  | zero =>
    intro A
    exact (mean_iid_zero h0 h1 fun L => setAct q (L.map toGate) c A).trans rfl
  | succ s ih =>
    intro A
    have e1 : (iidSchedule w h0 h1 (s + 1)).mean (fun L => setAct q (L.map toGate) c A) =
        (iidSchedule w h0 h1 s).mean fun L => (iidSchedule w h0 h1 1).mean fun B =>
          setAct q ((L ++ B).map toGate) c A := mean_iid_add h0 h1 s 1 fun L => setAct q (L.map toGate) c A
    have e2 : ∀ L : List (Edge n), (iidSchedule w h0 h1 1).mean (fun B => setAct q ((L ++ B).map toGate) c A) =
        ∑ e, w e * setStep q (toGate e) (setAct q (L.map toGate) c) A := by
      intro L
      refine (mean_iid_succ h0 h1 0 fun B => setAct q ((L ++ B).map toGate) c A).trans ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      have e3 : (L ++ [e]).map toGate = L.map toGate ++ [toGate e] := List.map_append
      have e4 : setAct q ((L ++ [e]).map toGate) c A = setStep q (toGate e) (setAct q (L.map toGate) c) A :=
        (congrArg (fun M => setAct q M c A) e3).trans (congrFun (setAct_append (L.map toGate) [toGate e] c) A)
      have e5 : (iidSchedule w h0 h1 0).mean (fun G => setAct q ((L ++ e :: G).map toGate) c A) =
          setAct q ((L ++ [e]).map toGate) c A :=
        mean_iid_zero h0 h1 fun G => setAct q ((L ++ e :: G).map toGate) c A
      exact congrArg (fun z : ℝ => w e * z) (e5.trans e4)
    have e3 : (iidSchedule w h0 h1 s).mean (fun L =>
          ∑ e, w e * setStep q (toGate e) (setAct q (L.map toGate) c) A) =
        ∑ e, w e * setStep q (toGate e) ((edgeStep q w)^[s] c) A := by
      refine ((iidSchedule w h0 h1 s).mean_sum (Finset.univ : Finset (Edge n)) fun e L =>
        w e * setStep q (toGate e) (setAct q (L.map toGate) c) A).trans ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      refine ((iidSchedule w h0 h1 s).mean_const_mul (w e) fun L =>
        setStep q (toGate e) (setAct q (L.map toGate) c) A).trans ?_
      have e6 : (iidSchedule w h0 h1 s).mean (fun L => setStep q (toGate e) (setAct q (L.map toGate) c) A) =
          setStep q (toGate e) ((edgeStep q w)^[s] c) A :=
        (mean_setStep (iidSchedule w h0 h1 s) (toGate e) (fun L => setAct q (L.map toGate) c) A).trans
          (congrArg (fun g => setStep q (toGate e) g A) (funext ih))
      exact congrArg (fun z : ℝ => w e * z) e6
    have e4 : (edgeStep q w)^[s + 1] c A = edgeStep q w ((edgeStep q w)^[s] c) A :=
      congrFun (Function.iterate_succ_apply' (edgeStep q w) s c) A
    exact e1.trans ((congrArg (iidSchedule w h0 h1 s).mean (funext e2)).trans (e3.trans e4.symm))

/-- The random edges move the coefficients, the fixed circuit acts on the basis functions. -/
theorem mean_plusValue (hq : 1 < q) (s : ℕ) (c : Finset (Fin n) → ℝ) (S : List (Gate n)) :
    (iidSchedule w h0 h1 s).mean (fun L => ∑ B, c B * plusValue q (L.map toGate ++ S) B) =
      ∑ B, (edgeStep q w)^[s] c B * plusValue q S B := by
  have e1 : ∀ L : List (Edge n), ∑ B, c B * plusValue q (L.map toGate ++ S) B =
      ∑ B, plusValue q S B * setAct q (L.map toGate) c B := fun L =>
    (sum_setAct_mul hq (L.map toGate) S c).trans (Finset.sum_congr rfl fun B _ => mul_comm _ _)
  refine (congrArg (iidSchedule w h0 h1 s).mean (funext e1)).trans ?_
  refine ((iidSchedule w h0 h1 s).mean_sum (Finset.univ : Finset (Finset (Fin n))) fun B L =>
    plusValue q S B * setAct q (L.map toGate) c B).trans ?_
  refine Finset.sum_congr rfl fun B _ => ?_
  refine ((iidSchedule w h0 h1 s).mean_const_mul (plusValue q S B) fun L =>
    setAct q (L.map toGate) c B).trans ?_
  exact (congrArg (fun z : ℝ => plusValue q S B * z) (mean_setAct h0 h1 s c B)).trans (mul_comm _ _)

/-- A schedule applied to an averaged density. -/
theorem act_meanAct (t : ℕ) (R : List (Gate n)) (f : Config n → ℝ) (x : Config n) :
    act q R (meanAct q w t f) x = (iidSchedule w h0 h1 t).mean fun A => act q (A.map toGate ++ R) f x := by
  have e1 : act q R (meanAct q w t f) x =
      ∑ γ : Fin t → Edge n, schedWeight w γ * act q R (act q ((List.ofFn γ).map toGate) f) x :=
    act_sum_apply R (Finset.univ : Finset (Fin t → Edge n)) (fun γ => schedWeight w γ)
      (fun γ => act q ((List.ofFn γ).map toGate) f) x
  have e2 : ∑ γ : Fin t → Edge n, schedWeight w γ * act q R (act q ((List.ofFn γ).map toGate) f) x =
      ∑ γ : Fin t → Edge n, schedWeight w γ * act q ((List.ofFn γ).map toGate ++ R) f x :=
    Finset.sum_congr rfl fun γ _ => congrArg (fun z : ℝ => schedWeight w γ * z)
      (congrFun (act_append ((List.ofFn γ).map toGate) R f) x).symm
  exact e1.trans e2

/-- The first `t` edges as an averaged density, the next `s` edges still as a schedule. -/
theorem mean_act_add (t s : ℕ) (S : List (Gate n)) (f : Config n → ℝ) (x : Config n) :
    (iidSchedule w h0 h1 (t + s)).mean (fun L => act q (L.map toGate ++ S) f x) =
      (iidSchedule w h0 h1 s).mean fun B => act q (B.map toGate ++ S) (meanAct q w t f) x := by
  have e1 : (iidSchedule w h0 h1 (t + s)).mean (fun L => act q (L.map toGate ++ S) f x) =
      (iidSchedule w h0 h1 t).mean fun A => (iidSchedule w h0 h1 s).mean fun B =>
        act q ((A ++ B).map toGate ++ S) f x := mean_iid_add h0 h1 t s fun L => act q (L.map toGate ++ S) f x
  have e2 := RandomSchedule.mean_comm (iidSchedule w h0 h1 t) (iidSchedule w h0 h1 s) fun A B =>
    act q ((A ++ B).map toGate ++ S) f x
  have e3 : ∀ B : List (Edge n), (iidSchedule w h0 h1 t).mean (fun A => act q ((A ++ B).map toGate ++ S) f x) =
      act q (B.map toGate ++ S) (meanAct q w t f) x := by
    intro B
    have e4 : ∀ A : List (Edge n), act q ((A ++ B).map toGate ++ S) f x =
        act q (A.map toGate ++ (B.map toGate ++ S)) f x := by
      intro A
      have e5 : (A ++ B).map toGate ++ S = A.map toGate ++ (B.map toGate ++ S) := by
        rw [List.map_append, List.append_assoc]
      exact congrArg (fun M => act q M f x) e5
    exact (congrArg (iidSchedule w h0 h1 t).mean (funext e4)).trans
      (act_meanAct h0 h1 t (B.map toGate ++ S) f x).symm
  exact e1.trans (e2.trans (congrArg (iidSchedule w h0 h1 s).mean (funext e3)))

/-- The deviation in `CollisionRelativeRandomEdges` is the mean of the relative deviations. -/
theorem sum_div_sub_one_eq (T : ℕ) (S : List (Gate n)) (a b : Config n) :
    (∑ γ : Fin T → Edge n, schedWeight w γ *
        schedKernel q (((List.ofFn γ).map fun e => (⟨e.1.1, e.1.2, e.2⟩ : Gate n)) ++ S) a b) / sectorWeight q b - 1 =
      (iidSchedule w h0 h1 T).mean fun L => relDev q (L.map toGate ++ S) a b := by
  have e : ∀ L : List (Edge n), relDev q (L.map toGate ++ S) a b =
      -1 + (sectorWeight q b)⁻¹ * schedKernel q (L.map toGate ++ S) a b := by
    intro L
    unfold relDev
    rw [div_eq_mul_inv]
    ring
  have e1 : (iidSchedule w h0 h1 T).mean (fun L => relDev q (L.map toGate ++ S) a b) =
      -1 + (sectorWeight q b)⁻¹ * (iidSchedule w h0 h1 T).mean fun L => schedKernel q (L.map toGate ++ S) a b :=
    (congrArg (iidSchedule w h0 h1 T).mean (funext e)).trans
      (mean_affine (iidSchedule w h0 h1 T) (-1) (sectorWeight q b)⁻¹ fun L =>
        schedKernel q (L.map toGate ++ S) a b)
  rw [e1]
  change (iidSchedule w h0 h1 T).mean (fun L => schedKernel q (L.map toGate ++ S) a b) / sectorWeight q b - 1 = _
  rw [div_eq_mul_inv]
  ring

end Means

/-! ## The relative deviation -/

private theorem ratio_eq' {s p M : ℝ} (hp : p ≠ 0) (hM : M ≠ 0) :
    s / (p / M) - 1 = -(p / M / p * M) + M * (s / p) := by
  have h1 : s / (p / M) = M * (s / p) := by rw [div_div_eq_mul_div, mul_comm s M, mul_div_assoc]
  have h2 : p / M / p * M = 1 := by
    rw [div_div, mul_comm M p, ← div_div, div_self hp, one_div, inv_mul_cancel₀ hM]
  rw [h1, h2]
  ring

/-- The relative deviation is affine in the density of the point mass after the schedule. -/
theorem relDev_eq (hq : 1 < q) (S : List (Gate n)) {a b : Config n} (hab : parity a = parity b) :
    relDev q S a b = -(haarDensity q a b * sectorMass n q (parity b)) +
      sectorMass n q (parity b) * act q S (pointDensity q a) b := by
  have hp : piWeight q b ≠ 0 := (piWeight_pos hq b).ne'
  have hM : 0 < sectorMass n q (parity b) := sectorMass_pos hq b
  have h1 : sectorWeight q b = piWeight q b / sectorMass n q (parity b) := sectorWeight_eq q b
  rw [act_pointDensity hq, haarDensity_of_parity hab]
  unfold relDev
  rw [h1]
  exact ratio_eq' hp hM.ne'

/-- The averaged relative deviation is at most the deviation of the averaged density from the Haar density. -/
theorem abs_mean_relDev_le (hq : 1 < q) (X : RandomSchedule n) (S : List (Gate n)) {a b : Config n}
    (hab : parity a = parity b) :
    |X.mean fun L => relDev q (L.map toGate ++ S) a b| ≤
      |X.mean (fun L => act q (L.map toGate ++ S) (pointDensity q a) b) - haarDensity q a b| := by
  have hM : 0 < sectorMass n q (parity b) := sectorMass_pos hq b
  have h1 : X.mean (fun L => relDev q (L.map toGate ++ S) a b) =
      -(haarDensity q a b * sectorMass n q (parity b)) + sectorMass n q (parity b) *
        X.mean (fun L => act q (L.map toGate ++ S) (pointDensity q a) b) :=
    (congrArg X.mean (funext fun L => relDev_eq hq (L.map toGate ++ S) hab)).trans
      (mean_affine X (-(haarDensity q a b * sectorMass n q (parity b))) (sectorMass n q (parity b)) fun L =>
        act q (L.map toGate ++ S) (pointDensity q a) b)
  have h2 : X.mean (fun L => relDev q (L.map toGate ++ S) a b) =
      (X.mean (fun L => act q (L.map toGate ++ S) (pointDensity q a) b) - haarDensity q a b) *
        sectorMass n q (parity b) := by
    rw [h1]
    ring
  rw [h2, abs_mul, abs_of_pos hM]
  exact mul_le_of_le_one_right (abs_nonneg _) (sectorMass_le_one hq _)

/-! ## Constants -/

theorem two_moveRate_lt_one (hq : 1 < q) : 2 * moveRate q < 1 := by
  have h1 : 0 < q ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg q) one_pos
  have h2 : 0 < (q - 1) ^ 2 := pow_pos (sub_pos.2 hq) 2
  have h3 : (q - 1) ^ 2 = q ^ 2 + 1 - 2 * q := by ring
  unfold moveRate
  rw [← mul_div_assoc, div_lt_one h1]
  linarith only [h2, h3]

theorem moveRate_nonneg' (hq : 1 < q) : 0 ≤ 2 * moveRate q := by
  have hq0 : 0 ≤ q := by linarith only [hq]
  unfold moveRate
  exact mul_nonneg zero_le_two (div_nonneg hq0 (add_nonneg (sq_nonneg q) zero_le_one))

/-- A number `k ≥ 2 log (2R) E/δ` of edges beats `R` at every number of cuts. -/
theorem rate_power {R δ E : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hE : 0 < E) {k : ℕ}
    (hk : 2 * Real.log (2 * R) / δ * E ≤ k) (m : ℕ) :
    R ^ m * Real.exp (-(δ * m / (2 * E))) ^ k ≤ (1 / 2) ^ m := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have h2R : 0 < 2 * R := mul_pos two_pos hR0
  have h1 : Real.exp (-(δ * m / (2 * E))) ^ k = Real.exp (-(δ * k / (2 * E))) ^ m := by
    have e : (k : ℝ) * -(δ * m / (2 * E)) = (m : ℝ) * -(δ * k / (2 * E)) := by ring
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, e]
  have h2 : Real.log (2 * R) ≤ δ * k / (2 * E) := by
    rw [le_div_iff₀ (mul_pos two_pos hE)]
    have h3 := mul_le_mul_of_nonneg_left hk hδ.le
    have h5 : δ * (2 * Real.log (2 * R) / δ) = 2 * Real.log (2 * R) := mul_div_cancel₀ _ hδ.ne'
    have h4 : δ * (2 * Real.log (2 * R) / δ * E) = Real.log (2 * R) * (2 * E) := by
      calc δ * (2 * Real.log (2 * R) / δ * E) = δ * (2 * Real.log (2 * R) / δ) * E := (mul_assoc _ _ _).symm
        _ = 2 * Real.log (2 * R) * E := by rw [h5]
        _ = Real.log (2 * R) * (2 * E) := by ring
    rw [h4] at h3
    exact h3
  have h7 : Real.exp (-(δ * k / (2 * E))) ≤ (2 * R)⁻¹ := by
    calc Real.exp (-(δ * k / (2 * E))) ≤ Real.exp (-Real.log (2 * R)) := Real.exp_le_exp.2 (neg_le_neg h2)
      _ = (2 * R)⁻¹ := by rw [Real.exp_neg, Real.exp_log h2R]
  have h8 : R * (2 * R)⁻¹ = 1 / 2 := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hR0.ne', mul_one, one_div]
  have h6 : R * Real.exp (-(δ * k / (2 * E))) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h7 hR0.le).trans (le_of_eq h8)
  calc R ^ m * Real.exp (-(δ * m / (2 * E))) ^ k = (R * Real.exp (-(δ * k / (2 * E)))) ^ m := by rw [h1, ← mul_pow]
    _ ≤ (1 / 2) ^ m := pow_le_pow_left₀ (mul_nonneg hR0.le (Real.exp_pos _).le) h6 m

/-- The decay in the number `m` of late edges as a decay in the total number `T ≤ m + B E`. -/
theorem rate_split {θ B C E T m : ℝ} (hθ : 0 < θ) (hE : 0 < E) (hT : 0 ≤ T) (hC : 0 < C) (hCθ : 1 ≤ C * θ)
    (hm : T ≤ m + B * E) : Real.exp (-(θ * m / E)) ≤ Real.exp (θ * B) * Real.exp (-(T / (C * E))) := by
  have h1 : T / (C * E) ≤ θ * T / E := by
    rw [div_le_div_iff₀ (mul_pos hC hE) hE]
    have h := mul_le_mul_of_nonneg_right hCθ (mul_nonneg hT hE.le)
    have e : C * θ * (T * E) = θ * T * (C * E) := by ring
    rw [one_mul, e] at h
    exact h
  have h2 : θ * T / E ≤ θ * (m + B * E) / E := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hθ.le) hE.le
  have h3 : θ * (m + B * E) / E = θ * m / E + θ * B := by
    have e : θ * (m + B * E) = θ * m + θ * B * E := by ring
    rw [e, add_div, mul_div_cancel_right₀ _ hE.ne']
  rw [h3] at h2
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith only [h1, h2]

/-! ## The first two parts -/

/-- After `t` random edges the averaged point mass is a mixture of unit states whose weights `H` satisfy the bound of
`exists_average_bound`, and after `k` more random edges the weights are at most `runCost q`. Both numbers are at most a
constant times the number of edges of the graph. -/
theorem exists_burn_in (hq : 2 ≤ q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → G.Connected →
      ∃ t k : ℕ, ((t + k : ℕ) : ℝ) ≤ B * reE G ∧ ∀ a : Config n, ∃ H : Finset (Fin n) → ℝ,
        (∀ A, (edgeStep q (reW G))^[k] H A ≤ if Transient A then runCost q else 0) ∧
        ∀ (S : List (Gate n)) (b : Config n),
          |act q S (meanAct q (reW G) t (pointDensity q a)) b - act q S (haarDensity q a) b| ≤
            ∑ B, 2 * kappaPow n q * H B * plusValue q S B := by
  have hq1 : 1 < q := by linarith only [hq]
  have hK1 : 1 ≤ runCost q := one_le_runCost hq1
  have hK0 : 0 ≤ runCost q := zero_le_one.trans hK1
  have hu : 0 ≤ 2 * moveRate q := moveRate_nonneg' hq1
  obtain ⟨c, η, y, R, _, hη, hy, hϖ, hR, havg⟩ := exists_average_bound hq hK1
  obtain ⟨C₁, hC₁, hlooseAll⟩ := looseRare_randomEdges hq c hη
  have hδ : 0 < 1 - 2 * moveRate q * y := sub_pos.2 hϖ
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 2 * Real.log (2 * R) / (1 - 2 * moveRate q * y) := ⟨_, rfl⟩
  have hlog : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith only [hR])
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    exact div_nonneg (mul_nonneg zero_le_two hlog) hδ.le
  have hC₁0 : 0 ≤ C₁ := by linarith only [hC₁]
  refine ⟨C₁ + K₁ + 2, by linarith only [hC₁0, hK₁0], ?_⟩
  intro n G _ hn hG
  have hE : 0 < reE G := reE_pos hn hG
  have hE1 : (1 : ℝ) ≤ reE G := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < reE G := by linarith only [hE1]
  have hw : ∑ e, reW G e = 1 := sum_reW hE
  obtain ⟨F, hF, hcuts⟩ := exists_order_graph G hG
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈C₁ * (reE G : ℝ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈K₁ * (reE G : ℝ)⌉₊ := ⟨_, rfl⟩
  have ht1 : C₁ * (reE G : ℝ) ≤ t := by
    rw [ht]
    exact Nat.le_ceil _
  have ht2 : (t : ℝ) ≤ C₁ * (reE G : ℝ) + 1 := by
    rw [ht]
    exact (Nat.ceil_lt_add_one (mul_nonneg hC₁0 hE0.le)).le
  have hk1 : K₁ * (reE G : ℝ) ≤ k := by
    rw [hk]
    exact Nat.le_ceil _
  have hk2 : (k : ℝ) ≤ K₁ * (reE G : ℝ) + 1 := by
    rw [hk]
    exact (Nat.ceil_lt_add_one (mul_nonneg hK₁0 hE0.le)).le
  refine ⟨t, k, ?_, fun a => ?_⟩
  · have e : (C₁ + K₁ + 2) * (reE G : ℝ) = C₁ * (reE G : ℝ) + K₁ * (reE G : ℝ) + 2 * (reE G : ℝ) := by ring
    rw [Nat.cast_add, e]
    linarith only [ht2, hk2, hE1]
  have hloose : LooseRare q c η (meanAct q (reW G) t (pointDensity q a)) := hlooseAll n t G hn hG ht1 a
  obtain ⟨Ω, hΩ, w, P, ζ, hw0, hw1, hf, hparts, hrare⟩ := hloose
  refine ⟨fun B => ∑ ω, w ω * colourWeight q (runCost q) F (P ω) B, ?_, ?_⟩
  · -- the random edges act on the weights of the colourings
    have hG0 : ∀ B, 0 ≤ ∑ ω, w ω * colourWeight q (runCost q) F (P ω) B := fun B =>
      Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (colourWeight_nonneg hq1 hK0 F (P ω) B)
    have hGe : ∑ ω, w ω * colourWeight q (runCost q) F (P ω) ∅ = 0 :=
      Finset.sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (colourWeight_empty q (runCost q) F (P ω))
    have hGu : ∑ ω, w ω * colourWeight q (runCost q) F (P ω) Finset.univ = 0 :=
      Finset.sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (colourWeight_univ q (runCost q) F (P ω))
    have hGR : ∀ E B : Finset (Fin n), Transient B → ∑ ω, w ω * colourWeight q (runCost q) F (P ω) B ≤
        runCost q * R ^ cuts F E * y ^ (symmDiff E B).card := havg n F hn hF Ω hΩ w P hw0 hw1 hparts hrare
    have h2u : 2 * moveRate q * 1 ≤ 2 * moveRate q * y := mul_le_mul_of_nonneg_left hy hu
    have h2E : 0 ≤ 2 * (reE G : ℝ) := mul_nonneg zero_le_two hE0.le
    have hT : StepBound F y (fun m => Real.exp (-((1 - 2 * moveRate q * y) * m / (2 * reE G))))
        (edgeStep q (reW G)) := stepBound_edgeStep hq1 hy hϖ.le G hE hcuts
    have hT' : StepBound F 1 (fun m => Real.exp (-((1 - 2 * moveRate q * 1) * m / (2 * reE G))))
        (edgeStep q (reW G)) := stepBound_edgeStep hq1 le_rfl (h2u.trans hϖ.le) G hE hcuts
    have hκκ : ∀ m : ℕ, Real.exp (-((1 - 2 * moveRate q * 1) * m / (2 * reE G))) ≤
        Real.exp (-((1 - 2 * moveRate q * y) * m / (2 * reE G))) := fun m =>
      Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_sub_left h2u 1) (Nat.cast_nonneg m)) h2E))
    have hT1 : StepBound F 1 (fun m => Real.exp (-((1 - 2 * moveRate q * y) * m / (2 * reE G))))
        (edgeStep q (reW G)) := stepBound_mono hT' zero_le_one hκκ
    have hκ1 : ∀ m : ℕ, Real.exp (-((1 - 2 * moveRate q * y) * m / (2 * reE G))) ≤ 1 := fun m =>
      Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg m)) h2E))
    have habs : ∀ f : Finset (Fin n) → ℝ, f ∅ = 0 → f Finset.univ = 0 →
        edgeStep q (reW G) f ∅ = 0 ∧ edgeStep q (reW G) f Finset.univ = 0 := fun f h1 h2 =>
      ⟨(edgeStep_of_not_transient hw f Walks.not_transient_empty).trans h1,
        (edgeStep_of_not_transient hw f Walks.not_transient_univ).trans h2⟩
    have hk' : 2 * Real.log (2 * R) / (1 - 2 * moveRate q * y) * (reE G : ℝ) ≤ k := by
      rw [← hK₁]
      exact hk1
    have hpow : ∀ m : ℕ, 1 ≤ m →
        R ^ m * Real.exp (-((1 - 2 * moveRate q * y) * m / (2 * reE G))) ^ k ≤ (1 / 2) ^ m := fun m _ =>
      rate_power hR hδ hE0 hk' m
    have hit : ∀ A, (edgeStep q (reW G))^[k] (fun B => ∑ ω, w ω * colourWeight q (runCost q) F (P ω) B) A ≤
        runCost q := fun A =>
      iterate_le (κ := fun m => Real.exp (-((1 - 2 * moveRate q * y) * m / (2 * reE G)))) (T := edgeStep q (reW G))
        (f := fun B => ∑ ω, w ω * colourWeight q (runCost q) F (P ω) B) F hF hy hK0 hR
        (fun m => (Real.exp_pos _).le) hκ1 edgeStep_add edgeStep_smul hT hT1 habs hG0 hGe hGu hGR hpow A
    intro A
    by_cases hA : Transient A
    · rw [ite_eq_left hA]
      exact hit A
    · rw [ite_eq_right hA]
      refine (le_of_eq (iterate_of_not_transient hw _ hA k)).trans ?_
      rcases Walks.eq_of_not_transient hA with h | h
      · rw [h]
        exact le_of_eq hGe
      · rw [h]
        exact le_of_eq hGu
  · -- the averaged point mass is a mixture of unit states
    intro S b
    have hsupp : ∀ x, parity a ≠ parity x → meanAct q (reW G) t (pointDensity q a) x = 0 := by
      intro x hx
      change ∑ γ : Fin t → Edge n,
        schedWeight (reW G) γ * act q ((List.ofFn γ).map toGate) (pointDensity q a) x = 0
      refine Finset.sum_eq_zero fun γ _ => mul_eq_zero_of_right _ ?_
      rw [act_pointDensity hq1, sched_parity hq1 _ hx, zero_div]
    exact abs_act_mixture_sub_le hq S hF hw0 hw1 hf hsupp b

/-! ## The third part -/

/-- `m` further random edges on coefficients bounded by `M` on transient sets. -/
theorem iterate_edgeStep_le (hq : 1 < q) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (m : ℕ) {c : Finset (Fin n) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ A, c A ≤ if Transient A then M else 0) (A : Finset (Fin n)) :
    (edgeStep q (reW G))^[m] c A ≤
      if Transient A then Real.exp (-((1 - 2 * moveRate q) / 2 * m / reE G)) * M else 0 := by
  have hE : 0 < reE G := reE_pos hn hG
  obtain ⟨F, hF, hcuts⟩ := exists_order_graph G hG
  have hu1 : 2 * moveRate q * 1 ≤ 1 := by
    rw [mul_one]
    exact (two_moveRate_lt_one hq).le
  have hT1 : StepBound F 1 (fun m => Real.exp (-((1 - 2 * moveRate q * 1) * m / (2 * reE G))))
      (edgeStep q (reW G)) := stepBound_edgeStep hq le_rfl hu1 G hE hcuts
  have h : (edgeStep q (reW G))^[m] c A ≤ if Transient A then
      Real.exp (-((1 - 2 * moveRate q * 1) * ((1 : ℕ) : ℝ) / (2 * reE G))) ^ m * M else 0 :=
    iterate_transient_le (κ := fun m => Real.exp (-((1 - 2 * moveRate q * 1) * m / (2 * reE G)))) hF
      (Real.exp_pos _).le hT1 edgeStep_smul (fun f B hB => edgeStep_of_not_transient (sum_reW hE) f hB) m c M hM hc A
  have e : Real.exp (-((1 - 2 * moveRate q * 1) * ((1 : ℕ) : ℝ) / (2 * reE G))) ^ m =
      Real.exp (-((1 - 2 * moveRate q) / 2 * m / reE G)) := by
    have e1 : (m : ℝ) * -((1 - 2 * moveRate q * 1) * ((1 : ℕ) : ℝ) / (2 * reE G)) =
        -((1 - 2 * moveRate q) / 2 * m / reE G) := by
      rw [Nat.cast_one]
      ring
    rw [← Real.exp_nat_mul, e1]
  rw [e] at h
  exact h

/-- **The three parts together.** -/
theorem abs_mean_relDev_le_of (hq : 2 ≤ q) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1) {t k : ℕ} {a b : Config n}
    (hab : parity a = parity b) {H : Finset (Fin n) → ℝ}
    (hH : ∀ A, (edgeStep q (reW G))^[k] H A ≤ if Transient A then runCost q else 0)
    (hdev : ∀ (S : List (Gate n)) (b : Config n),
      |act q S (meanAct q (reW G) t (pointDensity q a)) b - act q S (haarDensity q a) b| ≤
        ∑ B, 2 * kappaPow n q * H B * plusValue q S B) (m : ℕ) (S : List (Gate n)) :
    |(iidSchedule (reW G) h0 h1 (t + (m + k))).mean fun L => relDev q (L.map toGate ++ S) a b| ≤
      16 * runCost q * Real.exp (-((1 - 2 * moveRate q) / 2 * m / reE G)) * relDev q S plus plus := by
  have hq1 : 1 < q := by linarith only [hq]
  have hK0 : 0 ≤ runCost q := zero_le_one.trans (one_le_runCost hq1)
  have hκ : 0 ≤ kappaPow n q := kappaPow_nonneg n hq1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.exp (-((1 - 2 * moveRate q) / 2 * m / reE G)) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact (Real.exp_pos _).le
  rw [← hρ]
  -- the first part as a density
  have e1 := mean_act_add (q := q) h0 h1 t (m + k) S (pointDensity q a) b
  have e2 : (iidSchedule (reW G) h0 h1 (m + k)).mean (fun B =>
        act q (B.map toGate ++ S) (meanAct q (reW G) t (pointDensity q a)) b - haarDensity q a b) =
      (iidSchedule (reW G) h0 h1 (m + k)).mean (fun B =>
        act q (B.map toGate ++ S) (meanAct q (reW G) t (pointDensity q a)) b) - haarDensity q a b := by
    have e3 := (iidSchedule (reW G) h0 h1 (m + k)).mean_sub
      (fun B => act q (B.map toGate ++ S) (meanAct q (reW G) t (pointDensity q a)) b) fun _ => haarDensity q a b
    have e4 : (iidSchedule (reW G) h0 h1 (m + k)).mean (fun _ => haarDensity q a b) = haarDensity q a b :=
      (iidSchedule (reW G) h0 h1 (m + k)).mean_const _
    rw [e4] at e3
    exact e3
  have h2 : |(iidSchedule (reW G) h0 h1 (t + (m + k))).mean fun L => relDev q (L.map toGate ++ S) a b| ≤
      (iidSchedule (reW G) h0 h1 (m + k)).mean fun B =>
        2 * kappaPow n q * ∑ D, H D * plusValue q (B.map toGate ++ S) D := by
    refine (abs_mean_relDev_le hq1 _ S hab).trans ?_
    rw [e1, ← e2]
    refine abs_mean_le _ fun B => ?_
    have h3 := hdev (B.map toGate ++ S) b
    rw [act_haarDensity hq1] at h3
    have e5 : ∑ D, 2 * kappaPow n q * H D * plusValue q (B.map toGate ++ S) D =
        2 * kappaPow n q * ∑ D, H D * plusValue q (B.map toGate ++ S) D := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun D _ => mul_assoc _ _ _
    exact h3.trans (le_of_eq e5)
  -- the random edges act on the coefficients
  have h3 : (iidSchedule (reW G) h0 h1 (m + k)).mean (fun B =>
        2 * kappaPow n q * ∑ D, H D * plusValue q (B.map toGate ++ S) D) =
      2 * kappaPow n q * ∑ D, (edgeStep q (reW G))^[m + k] H D * plusValue q S D :=
    ((iidSchedule (reW G) h0 h1 (m + k)).mean_const_mul (2 * kappaPow n q) fun B =>
      ∑ D, H D * plusValue q (B.map toGate ++ S) D).trans
        (congrArg (fun z : ℝ => 2 * kappaPow n q * z) (mean_plusValue h0 h1 hq1 (m + k) H S))
  have h4 : ∀ D, (edgeStep q (reW G))^[m + k] H D ≤ if Transient D then ρ * runCost q else 0 := by
    intro D
    have e3 : (edgeStep q (reW G))^[m + k] H D = (edgeStep q (reW G))^[m] ((edgeStep q (reW G))^[k] H) D :=
      congrFun (Function.iterate_add_apply (edgeStep q (reW G)) m k H) D
    rw [e3, hρ]
    exact iterate_edgeStep_le hq1 hn G hG m hK0 hH D
  have h5 : ∑ D, (edgeStep q (reW G))^[m + k] H D * plusValue q S D ≤
      ρ * runCost q * ∑ D with Transient D, plusValue q S D := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun D _ => ?_
    have h6 := mul_le_mul_of_nonneg_right (h4 D) (plusValue_nonneg hq1 S D)
    by_cases hD : Transient D
    · rw [ite_eq_left hD] at h6 ⊢
      exact h6
    · rw [ite_eq_right hD] at h6 ⊢
      rw [zero_mul] at h6
      exact h6
  have h6 := transient_sum_le_relDev hq hn S
  have h7 : 0 ≤ 2 * (ρ * runCost q) := mul_nonneg zero_le_two (mul_nonneg hρ0 hK0)
  calc |(iidSchedule (reW G) h0 h1 (t + (m + k))).mean fun L => relDev q (L.map toGate ++ S) a b|
      ≤ 2 * kappaPow n q * ∑ D, (edgeStep q (reW G))^[m + k] H D * plusValue q S D := h2.trans (le_of_eq h3)
    _ ≤ 2 * kappaPow n q * (ρ * runCost q * ∑ D with Transient D, plusValue q S D) :=
      mul_le_mul_of_nonneg_left h5 (mul_nonneg zero_le_two hκ)
    _ = 2 * (ρ * runCost q) * (kappaPow n q * ∑ D with Transient D, plusValue q S D) := by ring
    _ ≤ 2 * (ρ * runCost q) * (8 * relDev q S plus plus) := mul_le_mul_of_nonneg_left h6 h7
    _ = 16 * runCost q * ρ * relDev q S plus plus := by ring

/-- The deviation at the labels that are all `plus` is not negative. -/
theorem relDev_plus_nonneg (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Gate n)) :
    0 ≤ relDev q S (plus : Config n) plus := by
  have hq1 : 1 < q := by linarith only [hq]
  have h1 : 0 ≤ kappaPow n q * ∑ B with Transient B, plusValue q S B :=
    mul_nonneg (kappaPow_nonneg n hq1) (Finset.sum_nonneg fun B _ => plusValue_nonneg hq1 S B)
  have h2 := transient_sum_le_relDev hq hn S
  linarith only [h1, h2]

end BlockEquilibration.Collision.RandomEdges.MainProof

namespace BlockEquilibration.Collision

open StrongDesign StrongKDesign MainSteps RandomEdges.MainProof

/-- **Anticoncentration controls the relative error**, random edges, label chain. -/
theorem collisionRelativeRandomEdges : CollisionRelativeRandomEdges := by
  intro q hq
  have hq1 : 1 < q := by linarith only [hq]
  have hK0 : 0 ≤ runCost q := zero_le_one.trans (one_le_runCost hq1)
  obtain ⟨B, hB0, hB⟩ := exists_burn_in hq
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 - 2 * moveRate q) / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact div_pos (sub_pos.2 (two_moveRate_lt_one hq1)) two_pos
  have hθi : 0 < θ⁻¹ := inv_pos.2 hθ0
  have hD0 : 0 ≤ 16 * runCost q * Real.exp (θ * B) :=
    mul_nonneg (mul_nonneg (by norm_num) hK0) (Real.exp_pos _).le
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + B + 16 * runCost q * Real.exp (θ * B) + θ⁻¹ := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by linarith only [hC, hB0, hD0, hθi]
  have hCB : B ≤ C := by linarith only [hC, hD0, hθi]
  have hCD : 16 * runCost q * Real.exp (θ * B) ≤ C := by linarith only [hC, hB0, hθi]
  have hCθ' : θ⁻¹ ≤ C := by linarith only [hC, hB0, hD0]
  have hCθ : 1 ≤ C * θ := by
    have h := mul_le_mul_of_nonneg_right hCθ' hθ0.le
    rw [inv_mul_cancel₀ hθ0.ne'] at h
    exact h
  have hC0 : 0 < C := by linarith only [hC1]
  refine ⟨C, hC1, ?_⟩
  intro n T G _ S hn hG hT a b hab
  have hE : 0 < reE G := reE_pos hn hG
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have h0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have h1 : ∑ e, reW G e = 1 := sum_reW hE
  obtain ⟨t, k, htk, hrest⟩ := hB n G hn hG
  obtain ⟨H, hH, hdev⟩ := hrest a
  have hle : t + k ≤ T := by
    have h2 : B * (reE G : ℝ) ≤ C * reE G := mul_le_mul_of_nonneg_right hCB hE0.le
    have h3 : ((t + k : ℕ) : ℝ) ≤ (T : ℝ) := htk.trans (h2.trans hT)
    exact_mod_cast h3
  obtain ⟨m, hm⟩ : ∃ m : ℕ, T = t + (m + k) := ⟨T - (t + k), by omega⟩
  have hTm : (T : ℝ) ≤ m + B * reE G := by
    have e : (T : ℝ) = m + ((t + k : ℕ) : ℝ) := by
      rw [hm]
      push_cast
      ring
    rw [e]
    linarith only [htk]
  have hd : 0 ≤ relDev q S (plus : Config n) plus := relDev_plus_nonneg hq hn S
  have hmain : |(iidSchedule (reW G) h0 h1 T).mean fun L => relDev q (L.map toGate ++ S) a b| ≤
      16 * runCost q * Real.exp (-(θ * m / reE G)) * relDev q S plus plus := by
    rw [hm, hθ]
    exact abs_mean_relDev_le_of hq hn G hG h0 h1 hab hH hdev m S
  have hrate : Real.exp (-(θ * m / reE G)) ≤ Real.exp (θ * B) * Real.exp (-((T : ℝ) / (C * reE G))) :=
    rate_split hθ0 hE0 (Nat.cast_nonneg T) hC0 hCθ hTm
  have hconst : 16 * runCost q * Real.exp (-(θ * m / reE G)) ≤ C * Real.exp (-((T : ℝ) / (C * reE G))) := by
    calc 16 * runCost q * Real.exp (-(θ * m / reE G))
        ≤ 16 * runCost q * (Real.exp (θ * B) * Real.exp (-((T : ℝ) / (C * reE G)))) :=
          mul_le_mul_of_nonneg_left hrate (mul_nonneg (by norm_num) hK0)
      _ = 16 * runCost q * Real.exp (θ * B) * Real.exp (-((T : ℝ) / (C * reE G))) := (mul_assoc _ _ _).symm
      _ ≤ C * Real.exp (-((T : ℝ) / (C * reE G))) := mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le
  have hsum := sum_div_sub_one_eq (q := q) h0 h1 T S a b
  refine (le_of_eq (congrArg (fun z : ℝ => |z|) hsum)).trans ?_
  exact hmain.trans (mul_le_mul_of_nonneg_right hconst hd)

/-- **Anticoncentration controls the relative error, random edges of a connected graph.** -/
theorem anticoncentrationRelativeRandomEdges : ApproxDesign.AnticoncentrationRelativeRandomEdges :=
  anticoncentrationRelativeRandomEdges_of collisionRelativeRandomEdges

end BlockEquilibration.Collision

end
