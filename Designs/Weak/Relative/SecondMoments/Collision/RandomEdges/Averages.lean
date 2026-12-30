import Designs.Weak.Relative.SecondMoments.Collision.Main
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Circuit
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.CutProbability
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Loose
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Step

/-!
# Averages over random edges on coefficients, and the assembly of the parts

* `mean_setAct`, `mean_plusValue`: on average, independent random edges act on the coefficients of sets of sites as
  `edgeStep` iterated.
* `abs_mean_relDev_le`: the averaged relative deviation is at most the deviation of the averaged density of the point mass
  from the Haar density.
* `rate_split`: the decay in the number of the late edges as a decay in the number of all edges.
* `edgeStep_le_sub_cut`: one random edge lowers a coefficient at `A` in proportion to the probability that the edge
  separates `A`.
* `iterate_edgeStep_le`: for a graph with `E` edges and at least `c` edges in every cut, every random edge lowers
  coefficients that vanish off the transient sets by a factor `exp (- (1 - 2u) c/E)`.
* `abs_mean_relDev_le_of`: the bound for three groups of random edges. The first group gives a mixture with coefficients
  `H`, the second brings the coefficients below `runCost q`, and each edge of the third lowers them by a given factor.
-/

noncomputable section

namespace BlockEquilibration.Collision.RandomEdges.MainProof

open StrongDesign StrongKDesign BlockEquilibration.Collision.MainSteps

variable {n : ℕ} {q : ℝ}

/-! ## One random edge on coefficients -/

section OneEdge

variable {w : Edge n → ℝ}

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

/-! ## Averages over the schedule -/

theorem abs_mean_le (X : RandomSchedule n) {f g : List (Edge n) → ℝ} (h : ∀ L, |f L| ≤ g L) :
    |X.mean f| ≤ X.mean g := by
  have h1 : X.mean (fun L => -1 * g L) ≤ X.mean f := X.mean_mono fun L => by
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

open Finset StrongDesign StrongKDesign MainSteps

variable {n : ℕ} {q : ℝ}

/-! ## The factor of one random edge, and the three parts together -/

/-- **One random edge at a set `A`.** The coefficient at `A` is at most `Y`, and every edge that separates `A` replaces it
by at most `ϖ Y`. -/
theorem edgeStep_le_sub_cut {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {f : Finset (Fin n) → ℝ} {Y ϖ : ℝ}
    {A : Finset (Fin n)} (hY : f A ≤ Y)
    (hsep : ∀ e : Gate n, ¬(e.fst ∈ A ↔ e.snd ∈ A) → setStep q e f A ≤ ϖ * Y) :
    edgeStep q w f A ≤ Y - cutW w A * ((1 - ϖ) * Y) := by
  have hterm : ∀ e : Edge n, w e * setStep q (toGate e) f A ≤
      w e * Y - (if IsConflict A e then w e else 0) * ((1 - ϖ) * Y) := by
    intro e
    by_cases hc : IsConflict A e
    · have hs : ¬((toGate e).fst ∈ A ↔ (toGate e).snd ∈ A) := by
        show ¬(e.1.1 ∈ A ↔ e.1.2 ∈ A)
        rcases hc with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact fun h => h3 (h.1 h2)
        · exact fun h => h2 (h.2 h3)
      rw [ite_eq_left hc]
      calc w e * setStep q (toGate e) f A ≤ w e * (ϖ * Y) := mul_le_mul_of_nonneg_left (hsep (toGate e) hs) (h0 e)
        _ = w e * Y - w e * ((1 - ϖ) * Y) := by ring
    · have hs : (toGate e).fst ∈ A ↔ (toGate e).snd ∈ A := by
        show e.1.1 ∈ A ↔ e.1.2 ∈ A
        constructor
        · intro h2
          by_contra h3
          exact hc (Or.inl ⟨h2, h3⟩)
        · intro h3
          by_contra h2
          exact hc (Or.inr ⟨h2, h3⟩)
      have hval : setStep q (toGate e) f A = f A := by
        unfold setStep
        exact ite_eq_left hs
      rw [ite_eq_right hc, hval, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left hY (h0 e)
  have hsum : edgeStep q w f A ≤ ∑ e, (w e * Y - (if IsConflict A e then w e else 0) * ((1 - ϖ) * Y)) :=
    sum_le_sum fun e _ => hterm e
  refine hsum.trans (le_of_eq ?_)
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, h1, one_mul, cutW, sum_filter]

/-- One random edge on coefficients bounded by `M` on transient sets, `N = E/c`. -/
theorem edgeStep_transient_le (hq : 1 < q) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    {N : ℝ} (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → N⁻¹ ≤ cutW (reW G) A) {f : Finset (Fin n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ A, f A ≤ if Transient A then M else 0) (A : Finset (Fin n)) :
    edgeStep q (reW G) f A ≤ if Transient A then Real.exp (-((1 - 2 * moveRate q) / N)) * M else 0 := by
  have hE : 0 < reE G := reE_pos hn hG
  have hu1 : 0 ≤ 1 - 2 * moveRate q := sub_nonneg.2 (two_mul_moveRate_lt hq).le
  have hfA := hf A
  by_cases hA : Transient A
  · rw [ite_eq_left hA] at hfA ⊢
    have hfM : ∀ B, f B ≤ M := by
      intro B
      have h := hf B
      by_cases hB : Transient B
      · rw [ite_eq_left hB] at h
        exact h
      · rw [ite_eq_right hB] at h
        exact h.trans hM
    have hsep : ∀ e : Gate n, ¬(e.fst ∈ A ↔ e.snd ∈ A) → setStep q e f A ≤ 2 * moveRate q * M := by
      intro e he
      have h := mul_le_mul_of_nonneg_left
        (add_le_add (hfM (insert e.fst (insert e.snd A))) (hfM ((A.erase e.fst).erase e.snd))) (moveRate_pos hq).le
      unfold setStep
      rw [ite_eq_right he]
      refine h.trans (le_of_eq ?_)
      ring
    have h1 := edgeStep_le_sub_cut (reW_nonneg G) (sum_reW hE) hfA hsep
    have h2 := mul_le_mul_of_nonneg_right (hcut A hA.1 hA.2) (mul_nonneg hu1 hM)
    calc edgeStep q (reW G) f A ≤ M - cutW (reW G) A * ((1 - 2 * moveRate q) * M) := h1
      _ ≤ M - N⁻¹ * ((1 - 2 * moveRate q) * M) := sub_le_sub_left h2 M
      _ = (-((1 - 2 * moveRate q) / N) + 1) * M := by ring
      _ ≤ Real.exp (-((1 - 2 * moveRate q) / N)) * M := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hM
  · rw [ite_eq_right hA] at hfA ⊢
    rw [RandomEdges.MainProof.edgeStep_of_not_transient (sum_reW hE) f hA]
    exact hfA

/-- `m` further random edges on coefficients bounded by `M` on transient sets. -/
theorem iterate_edgeStep_le (hq : 1 < q) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) {c : ℕ} (hc1 : 1 ≤ c) (hc : G.IsEdgeConnected c) (m : ℕ) {f : Finset (Fin n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ A, f A ≤ if Transient A then M else 0) (A : Finset (Fin n)) :
    (edgeStep q (reW G))^[m] f A ≤
      if Transient A then Real.exp (-((1 - 2 * moveRate q) * m / ((reE G : ℝ) / c))) * M else 0 := by
  have _ := hc1
  have hcut := inv_edges_div_cut_le_cutW hn G hG hc
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (reE G : ℝ) / c := ⟨_, rfl⟩
  rw [← hN] at hcut ⊢
  have key : ∀ (m : ℕ) (f : Finset (Fin n) → ℝ) (M : ℝ), 0 ≤ M → (∀ A, f A ≤ if Transient A then M else 0) →
      ∀ A, (edgeStep q (reW G))^[m] f A ≤
        if Transient A then Real.exp (-((1 - 2 * moveRate q) / N)) ^ m * M else 0 := by
    intro m
    induction m with
    | zero =>
      intro f M _ hf A
      have h : (edgeStep q (reW G))^[0] f A = f A := rfl
      rw [h, pow_zero, one_mul]
      exact hf A
    | succ m ih =>
      intro f M hM hf A
      have h1 := ih (edgeStep q (reW G) f) (Real.exp (-((1 - 2 * moveRate q) / N)) * M)
        (mul_nonneg (Real.exp_pos _).le hM) (edgeStep_transient_le hq hn G hG hcut hM hf) A
      have h2 : Real.exp (-((1 - 2 * moveRate q) / N)) ^ m * (Real.exp (-((1 - 2 * moveRate q) / N)) * M) =
          Real.exp (-((1 - 2 * moveRate q) / N)) ^ (m + 1) * M := by ring
      have h3 : (edgeStep q (reW G))^[m + 1] f A = (edgeStep q (reW G))^[m] (edgeStep q (reW G) f) A := rfl
      rw [h2] at h1
      rw [h3]
      exact h1
  have h := key m f M hM hf A
  have e : Real.exp (-((1 - 2 * moveRate q) / N)) ^ m = Real.exp (-((1 - 2 * moveRate q) * m / N)) := by
    have e1 : (m : ℝ) * -((1 - 2 * moveRate q) / N) = -((1 - 2 * moveRate q) * m / N) := by ring
    rw [← Real.exp_nat_mul, e1]
  rw [e] at h
  exact h

/-- **The three parts together**, with the factor `ρ` of the last part as a hypothesis. -/
theorem abs_mean_relDev_le_of (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) {t k m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrate : ∀ (f : Finset (Fin n) → ℝ) (M : ℝ), 0 ≤ M → (∀ A, f A ≤ if Transient A then M else 0) →
      ∀ A, (edgeStep q w)^[m] f A ≤ if Transient A then ρ * M else 0)
    {a b : Config n} (hab : parity a = parity b) {H : Finset (Fin n) → ℝ}
    (hH : ∀ A, (edgeStep q w)^[k] H A ≤ if Transient A then runCost q else 0)
    (hdev : ∀ (S : List (Gate n)) (b : Config n),
      |act q S (meanAct q w t (pointDensity q a)) b - act q S (haarDensity q a) b| ≤
        ∑ B, 2 * kappaPow n q * H B * plusValue q S B) (S : List (Gate n)) :
    |(iidSchedule w h0 h1 (t + (m + k))).mean fun L => relDev q (L.map toGate ++ S) a b| ≤
      16 * runCost q * ρ * relDev q S plus plus := by
  have hq1 : 1 < q := by linarith only [hq]
  have hK0 : 0 ≤ runCost q := zero_le_one.trans (one_le_runCost hq1)
  have hκ : 0 ≤ kappaPow n q := kappaPow_nonneg n hq1
  -- the first part as a density
  have e1 := RandomEdges.MainProof.mean_act_add (q := q) h0 h1 t (m + k) S (pointDensity q a) b
  have e2 : (iidSchedule w h0 h1 (m + k)).mean (fun B =>
        act q (B.map toGate ++ S) (meanAct q w t (pointDensity q a)) b - haarDensity q a b) =
      (iidSchedule w h0 h1 (m + k)).mean (fun B =>
        act q (B.map toGate ++ S) (meanAct q w t (pointDensity q a)) b) - haarDensity q a b := by
    have e3 := (iidSchedule w h0 h1 (m + k)).mean_sub
      (fun B => act q (B.map toGate ++ S) (meanAct q w t (pointDensity q a)) b) fun _ => haarDensity q a b
    have e4 : (iidSchedule w h0 h1 (m + k)).mean (fun _ => haarDensity q a b) = haarDensity q a b :=
      (iidSchedule w h0 h1 (m + k)).mean_const _
    rw [e4] at e3
    exact e3
  have h2 : |(iidSchedule w h0 h1 (t + (m + k))).mean fun L => relDev q (L.map toGate ++ S) a b| ≤
      (iidSchedule w h0 h1 (m + k)).mean fun B =>
        2 * kappaPow n q * ∑ D, H D * plusValue q (B.map toGate ++ S) D := by
    refine (RandomEdges.MainProof.abs_mean_relDev_le hq1 _ S hab).trans ?_
    rw [e1, ← e2]
    refine RandomEdges.MainProof.abs_mean_le _ fun B => ?_
    have h3 := hdev (B.map toGate ++ S) b
    rw [act_haarDensity hq1] at h3
    have e5 : ∑ D, 2 * kappaPow n q * H D * plusValue q (B.map toGate ++ S) D =
        2 * kappaPow n q * ∑ D, H D * plusValue q (B.map toGate ++ S) D := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun D _ => mul_assoc _ _ _
    exact h3.trans (le_of_eq e5)
  -- the random edges act on the coefficients
  have h3 : (iidSchedule w h0 h1 (m + k)).mean (fun B =>
        2 * kappaPow n q * ∑ D, H D * plusValue q (B.map toGate ++ S) D) =
      2 * kappaPow n q * ∑ D, (edgeStep q w)^[m + k] H D * plusValue q S D :=
    ((iidSchedule w h0 h1 (m + k)).mean_const_mul (2 * kappaPow n q) fun B =>
      ∑ D, H D * plusValue q (B.map toGate ++ S) D).trans
        (congrArg (fun z : ℝ => 2 * kappaPow n q * z) (RandomEdges.MainProof.mean_plusValue h0 h1 hq1 (m + k) H S))
  have h4 : ∀ D, (edgeStep q w)^[m + k] H D ≤ if Transient D then ρ * runCost q else 0 := by
    intro D
    have e3 : (edgeStep q w)^[m + k] H D = (edgeStep q w)^[m] ((edgeStep q w)^[k] H) D :=
      congrFun (Function.iterate_add_apply (edgeStep q w) m k H) D
    rw [e3]
    exact hrate _ (runCost q) hK0 hH D
  have h5 : ∑ D, (edgeStep q w)^[m + k] H D * plusValue q S D ≤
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
  have h7 : 0 ≤ 2 * (ρ * runCost q) := mul_nonneg zero_le_two (mul_nonneg hρ hK0)
  calc |(iidSchedule w h0 h1 (t + (m + k))).mean fun L => relDev q (L.map toGate ++ S) a b|
      ≤ 2 * kappaPow n q * ∑ D, (edgeStep q w)^[m + k] H D * plusValue q S D := h2.trans (le_of_eq h3)
    _ ≤ 2 * kappaPow n q * (ρ * runCost q * ∑ D with Transient D, plusValue q S D) :=
      mul_le_mul_of_nonneg_left h5 (mul_nonneg zero_le_two hκ)
    _ = 2 * (ρ * runCost q) * (kappaPow n q * ∑ D with Transient D, plusValue q S D) := by ring
    _ ≤ 2 * (ρ * runCost q) * (8 * relDev q S plus plus) := mul_le_mul_of_nonneg_left h6 h7
    _ = 16 * runCost q * ρ * relDev q S plus plus := by ring

end BlockEquilibration.Collision

end
