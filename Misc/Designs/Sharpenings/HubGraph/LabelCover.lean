import Misc.Designs.Sharpenings.HubGraph.PolicyTools
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsCover

/-!
# The same direction: covering lists

**`labelCover : CoverPolicy → LabelRough → LabelCover`**: the proof of `coverTV` for the laws of `GoodWeight`.

## Proof

Along the lists of a policy close to `w` the process on signed partitions is bounded by the steps of `roughW`
(`polMean_tilt_le`). Two halves of `T` gates make `2 T` steps, which bounds the probability to return (`return_leW`). By
`CoverPolicy` almost all covering lists come from the policy, and `tv_of_halves` gives the total variation distance.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

open private tilt tilt_append tilt_mono tilt_const_mul mean_tilt den_pos from
  Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

/-! ## The process along the lists of a policy -/

/-- The first gate of the process, for the mean over the later gates. -/
private theorem polMean_gate (v : Policy N) (s k : ℕ) (U : Finset (Fin N)) (Q : ℝ) (G : SLab N → ℝ) (e : Edge N)
    (X : SLab N) : polMean v s k U (fun S => tilt Q G (e :: S) X) =
      gateMean Q (fun Y => polMean v s k U fun S => tilt Q G S Y) e X := by
  by_cases h : X.l e.1.1 = X.l e.1.2
  · have h1 : (fun S => tilt Q G (e :: S) X) = fun S => tilt Q G S X := funext fun S =>
      (tilt_cons Q G e S X).trans (ite_eq_left h)
    have h2 : gateMean Q (fun Y => polMean v s k U fun S => tilt Q G S Y) e X =
        polMean v s k U fun S => tilt Q G S X := ite_eq_left h
    exact (congrArg (polMean v s k U) h1).trans h2.symm
  · have h1 : (fun S => tilt Q G (e :: S) X) = fun S =>
        (1 - eta Q) / 2 * tilt Q G S (X.merge (X.l e.1.1) (X.l e.1.2)) +
          eta Q / 2 * tilt Q G S (X.move e.1.1 (X.l e.1.2)) +
          eta Q / 2 * tilt Q G S (X.move e.1.2 (X.l e.1.1)) := funext fun S =>
      (tilt_cons Q G e S X).trans (ite_eq_right h)
    have h2 : gateMean Q (fun Y => polMean v s k U fun S => tilt Q G S Y) e X =
        (1 - eta Q) / 2 * polMean v s k U (fun S => tilt Q G S (X.merge (X.l e.1.1) (X.l e.1.2))) +
          eta Q / 2 * polMean v s k U (fun S => tilt Q G S (X.move e.1.1 (X.l e.1.2))) +
          eta Q / 2 * polMean v s k U (fun S => tilt Q G S (X.move e.1.2 (X.l e.1.1))) := ite_eq_right h
    refine (congrArg (polMean v s k U) h1).trans (Eq.trans ?_ h2.symm)
    refine (polMean_add v s k U
      (fun S => (1 - eta Q) / 2 * tilt Q G S (X.merge (X.l e.1.1) (X.l e.1.2)) +
        eta Q / 2 * tilt Q G S (X.move e.1.1 (X.l e.1.2)))
      (fun S => eta Q / 2 * tilt Q G S (X.move e.1.2 (X.l e.1.1)))).trans ?_
    refine congrArg₂ (fun x y : ℝ => x + y) ?_ (polMean_const_mul v s k U _ _)
    exact (polMean_add v s k U (fun S => (1 - eta Q) / 2 * tilt Q G S (X.merge (X.l e.1.1) (X.l e.1.2)))
      (fun S => eta Q / 2 * tilt Q G S (X.move e.1.1 (X.l e.1.2)))).trans
        (congrArg₂ (fun x y : ℝ => x + y) (polMean_const_mul v s k U _ _) (polMean_const_mul v s k U _ _))

private theorem roughW_nonneg {Q ε : ℝ} (hQ : 2 ≤ Q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {w : Edge N → ℝ} (hw : ∀ e, 0 ≤ w e)
    {G : SLab N → ℝ} (h : ∀ Y, 0 ≤ G Y) (X : SLab N) : 0 ≤ roughW w Q ε G X := by
  have h1 : 0 ≤ wMean w Q G X := sum_nonneg fun e _ => mul_nonneg (hw e) (gateMean_nonneg hQ h e X)
  have h2 : 0 ≤ ⨆ e : Edge N, gateMean Q G e X := Real.iSup_nonneg fun e => gateMean_nonneg hQ h e X
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hε1) h1) (mul_nonneg hε0 h2)

private theorem iterate_roughW_nonneg {Q ε : ℝ} (hQ : 2 ≤ Q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {w : Edge N → ℝ}
    (hw : ∀ e, 0 ≤ w e) {G : SLab N → ℝ} (h : ∀ Y, 0 ≤ G Y) (k : ℕ) : ∀ X, 0 ≤ (roughW w Q ε)^[k] G X := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro X
    rw [Function.iterate_succ_apply']
    exact roughW_nonneg hQ hε0 hε1 hw ih X

/-- The mean of a function of the label chain over the lists of a policy: `mean_good_tilt_le` for policies. -/
theorem polMean_tilt_le (_hN : 2 ≤ N) {Q ε : ℝ} (hQ : 2 ≤ Q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {w : Edge N → ℝ} {v : Policy N}
    (h : IsPolicy ε w v) (h1 : ∑ e, w e = 1) {G : SLab N → ℝ} (hG : ∀ Y, 0 ≤ G Y) (s k : ℕ) (U : Finset (Fin N))
    (X : SLab N) : polMean v s k U (fun S => tilt Q G S X) ≤ (roughW w Q ε)^[k] G X := by
  have hw : ∀ e, 0 ≤ w e := fun e =>
    (h.nonneg 0 ∅ e).trans (h.upper_zero 0 ∅ e (by simp) (by simp))
  induction k generalizing U X with
  | zero => exact le_rfl
  | succ k ih =>
    have hB := iterate_roughW_nonneg hQ hε0 hε1 hw hG k
    have hiter : (roughW w Q ε)^[k + 1] G X = roughW w Q ε ((roughW w Q ε)^[k] G) X := by
      rw [Function.iterate_succ_apply']
    rw [hiter]
    generalize (roughW w Q ε)^[k] G = B at hB ih ⊢
    have e0 : polMean v s (k + 1) U (fun S => tilt Q G S X) =
        ∑ e, v (s + k) U e * gateMean Q (fun Y => polMean v s k (del U e) fun S => tilt Q G S Y) e X := by
      have e1 : polMean v s (k + 1) U (fun S => tilt Q G S X) =
          ∑ e, v (s + k) U e * polMean v s k (del U e) fun S => tilt Q G (e :: S) X := rfl
      rw [e1]
      exact sum_congr rfl fun e _ => by rw [polMean_gate v s k (del U e) Q G e X]
    rw [e0]
    by_cases hU : (U.card : ℝ) ≤ ε * (((s + k : ℕ) : ℝ) + 1)
    · obtain ⟨r, hr⟩ : ∃ r, r = ⨆ e : Edge N, gateMean Q B e X := ⟨_, rfl⟩
      have hr0 : 0 ≤ r := by
        rw [hr]
        exact Real.iSup_nonneg fun e => gateMean_nonneg hQ hB e X
      have key : ∀ e, v (s + k) U e * gateMean Q (fun Y => polMean v s k (del U e) fun S => tilt Q G S Y) e X ≤
          (1 - ε) * (w e * gateMean Q B e X) + (r * v (s + k) U e - (1 - ε) * r * w e) := by
        intro e
        have k1 : gateMean Q (fun Y => polMean v s k (del U e) fun S => tilt Q G S Y) e X ≤ gateMean Q B e X :=
          gateMean_mono hQ (fun Y => ih (del U e) Y) e X
        have k2 := mul_le_mul_of_nonneg_left k1 (h.nonneg (s + k) U e)
        have k3 := h.lower (s + k) U e hU
        have k4 : gateMean Q B e X ≤ r := by
          rw [hr]
          exact gateMean_le_iSup Q B e X
        have k5 := mul_le_mul_of_nonneg_left k4 (sub_nonneg.2 k3)
        linarith only [k2, k5]
      refine (sum_le_sum fun e _ => key e).trans ?_
      have e1 : ∑ e, ((1 - ε) * (w e * gateMean Q B e X) + (r * v (s + k) U e - (1 - ε) * r * w e)) =
          (1 - ε) * wMean w Q B X + (r * ∑ e, v (s + k) U e - (1 - ε) * r) := by
        unfold wMean
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h1, mul_one]
      have e2 : roughW w Q ε B X = (1 - ε) * wMean w Q B X + ε * r := by
        rw [hr]
        rfl
      rw [e1, e2]
      have k6 := mul_le_mul_of_nonneg_left (h.sum_le (s + k) U) hr0
      linarith only [k6]
    · have e1 : ∑ e, v (s + k) U e *
          gateMean Q (fun Y => polMean v s k (del U e) fun S => tilt Q G S Y) e X = 0 :=
        sum_eq_zero fun e _ => by rw [h.stop (s + k) U e (not_le.1 hU), zero_mul]
      rw [e1]
      exact roughW_nonneg hQ hε0 hε1 hw hB X

/-! ## The return probability -/

private theorem covW_nn {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (t : ℕ) : ∀ U : Finset (Fin N), 0 ≤ covW w t U := by
  induction t with
  | zero => exact covInd_nonneg
  | succ t ih => exact fun U => sum_nonneg fun e _ => mul_nonneg (h0 e) (ih (del U e))

/-- **Two halves**: two independent good covering lists, one after the other. `C` is the covering probability. -/
private theorem two_halves_leW (Y : RandomSchedule n) {Q ε : ℝ} (hQ1 : 1 < Q) {G B : SLab n → ℝ} {C b : ℝ} (hp : 0 ≤ C)
    (h5 : ∀ X, Y.mean (fun S => good ε univ S * tilt Q G S X) ≤ C * B X) (X : SLab n)
    (h6 : Y.mean (fun S => good ε univ S * tilt Q B S X) ≤ C * b) :
    Y.mean (fun S' => Y.mean fun S => good ε univ S' * good ε univ S * tilt Q G (S' ++ S) X) ≤ C ^ 2 * b := by
  -- the second list
  have e1 : ∀ S' : List (Edge n), Y.mean
      (fun S => good ε univ S' * good ε univ S * tilt Q G (S' ++ S) X) ≤
        C * (good ε univ S' * tilt Q B S' X) := by
    intro S'
    have s1 : Y.mean
        (fun S => good ε univ S' * good ε univ S * tilt Q G (S' ++ S) X) =
          Y.mean
            fun S => good ε univ S' * tilt Q (fun Z => good ε univ S * tilt Q G S Z) S' X := by
      refine congrArg Y.mean (funext fun S => ?_)
      have t1 : tilt Q (fun Z => good ε univ S * tilt Q G S Z) S' X = good ε univ S * tilt Q (tilt Q G S) S' X :=
        tilt_const_mul Q (good ε univ S) (tilt Q G S) S' X
      have t2 : tilt Q G (S' ++ S) X = tilt Q (tilt Q G S) S' X := tilt_append Q G S' S X
      rw [t1, t2, mul_assoc]
    have s2 : Y.mean
        (fun S => good ε univ S' * tilt Q (fun Z => good ε univ S * tilt Q G S Z) S' X) =
          good ε univ S' * Y.mean
            fun S => tilt Q (fun Z => good ε univ S * tilt Q G S Z) S' X := RandomSchedule.mean_const_mul _ _ _
    have s3 : Y.mean
        (fun S => tilt Q (fun Z => good ε univ S * tilt Q G S Z) S' X) =
          tilt Q (fun Z => Y.mean fun S => good ε univ S * tilt Q G S Z) S' X :=
      mean_tilt Y Q (fun S Z => good ε univ S * tilt Q G S Z) S' X
    have s4 : tilt Q (fun Z => Y.mean fun S => good ε univ S * tilt Q G S Z) S' X ≤
        tilt Q (fun Z => C * B Z) S' X := tilt_mono hQ1 S' X fun Z _ => h5 Z
    have s5 : tilt Q (fun Z => C * B Z) S' X = C * tilt Q B S' X :=
      tilt_const_mul Q (C) B S' X
    rw [s1, s2, s3]
    have s6 := mul_le_mul_of_nonneg_left (s4.trans_eq s5) (good_nonneg ε S' univ)
    refine s6.trans (le_of_eq ?_)
    ring
  refine (RandomSchedule.mean_mono _ e1).trans ?_
  rw [RandomSchedule.mean_const_mul]
  refine (mul_le_mul_of_nonneg_left h6 hp).trans (le_of_eq ?_)
  ring

/-- The return probability after two good lists, from the bound for the process along both lists. -/
private theorem return_of_halves (Y : RandomSchedule n) {Q : ℝ} (hQ : 2 ≤ Q) (hn : 2 ≤ n) {ε δ₁ C b : ℝ} (σ : Config n)
    (h2 : Y.mean (fun S' => Y.mean fun S => good ε univ S' * good ε univ S *
      tilt Q (powParts Q 15) (S' ++ S) (SLab.init σ)) ≤ C ^ 2 * b)
    (hR : b ≤ (1 + δ₁) * (SLab.init σ).h Q) :
    ∑ τ, Y.mean (fun S => good ε univ S * schedKernel Q (S.reverse.map toGate) σ τ) *
        Y.mean (fun S => good ε univ S * schedKernel Q (S.reverse.map toGate) τ σ) ≤
      C ^ 2 * (1 + δ₁) * sectorWeight Q σ := by
  have hQ1 : 1 < Q := by linarith only [hQ]
  have hs := sectorWeight_pos hQ1 σ
  have hD := den_pos hQ1 σ
  rw [SLab.init_h] at hR
  rw [sum_mean_mul_mean]
  have hkey := fun L => kernel_self_le hQ hn L σ
  generalize (2 : ℝ) ^ n * piWeight Q σ = D at hD hR hkey
  refine le_of_mul_le_mul_left ?_ hD
  have e1 : D * Y.mean (fun S' => Y.mean fun S => good ε univ S' * good ε univ S *
      schedKernel Q ((S' ++ S).map toGate).reverse σ σ) = Y.mean fun S' => Y.mean fun S =>
        D * (good ε univ S' * good ε univ S * schedKernel Q ((S' ++ S).map toGate).reverse σ σ) :=
    (RandomSchedule.mean_const_mul Y _ _).symm.trans
      (congrArg Y.mean (funext fun S' => (RandomSchedule.mean_const_mul Y _ _).symm))
  have e2 : sectorWeight Q σ * Y.mean (fun S' => Y.mean fun S => good ε univ S' * good ε univ S *
      tilt Q (powParts Q 15) (S' ++ S) (SLab.init σ)) = Y.mean fun S' => Y.mean fun S =>
        sectorWeight Q σ * (good ε univ S' * good ε univ S * tilt Q (powParts Q 15) (S' ++ S) (SLab.init σ)) :=
    (RandomSchedule.mean_const_mul Y _ _).symm.trans
      (congrArg Y.mean (funext fun S' => (RandomSchedule.mean_const_mul Y _ _).symm))
  have h3 : Y.mean (fun S' => Y.mean fun S =>
      D * (good ε univ S' * good ε univ S * schedKernel Q ((S' ++ S).map toGate).reverse σ σ)) ≤
        Y.mean fun S' => Y.mean fun S =>
          sectorWeight Q σ * (good ε univ S' * good ε univ S * tilt Q (powParts Q 15) (S' ++ S) (SLab.init σ)) := by
    refine RandomSchedule.mean_mono _ fun S' => RandomSchedule.mean_mono _ fun S => ?_
    have h4 := mul_le_mul_of_nonneg_left (hkey (S' ++ S))
      (mul_nonneg (good_nonneg ε S' (univ : Finset (Fin n))) (good_nonneg ε S (univ : Finset (Fin n))))
    linarith only [h4]
  rw [e1]
  refine h3.trans ?_
  rw [← e2]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hR (sq_nonneg _))) hs.le
  refine h4.trans (le_of_eq ?_)
  ring

/-- The probability to return after two good lists: `return_le` for `w`. -/
theorem return_leW {Q : ℝ} (hQ : 2 ≤ Q) (hN : 2 ≤ N) {ε δ₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {w : Edge N → ℝ}
    (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) (h : IsPolicy ε w (tiltPolicy ε w))
    (hf : ∀ f : List (Edge N) → ℝ, (randomEdges w h0 h1 T).mean (fun S => good ε univ S * f S) =
      covW w T univ * polMean (tiltPolicy ε w) 0 T univ f) (σ : Config N)
    (hR : (roughW w Q ε)^[2 * T] (powParts Q 15) (SLab.init σ) ≤ (1 + δ₁) * (SLab.init σ).h Q) :
    ∑ τ, (randomEdges w h0 h1 T).mean (fun S => good ε univ S * schedKernel Q (S.reverse.map toGate) σ τ) *
        (randomEdges w h0 h1 T).mean (fun S => good ε univ S * schedKernel Q (S.reverse.map toGate) τ σ) ≤
      covW w T univ ^ 2 * (1 + δ₁) * sectorWeight Q σ := by
  have hQ1 : 1 < Q := by linarith only [hQ]
  have hε1' : ε ≤ 1 := hε1.trans (by norm_num)
  have hG : ∀ Y : SLab N, 0 ≤ powParts Q 15 Y := fun Y =>
    mul_nonneg (pow_nonneg (by norm_num) _) (Y.h_nonneg hQ1)
  have hB := iterate_roughW_nonneg hQ hε0.le hε1' h0 hG T
  have hp : 0 ≤ covW w T univ := covW_nn h0 T univ
  have h5 : ∀ X : SLab N, (randomEdges w h0 h1 T).mean (fun S => good ε univ S * tilt Q (powParts Q 15) S X) ≤
      covW w T univ * (roughW w Q ε)^[T] (powParts Q 15) X := fun X =>
    (hf fun S => tilt Q (powParts Q 15) S X).trans_le
      (mul_le_mul_of_nonneg_left (polMean_tilt_le hN hQ hε0.le hε1' h h1 hG 0 T univ X) hp)
  have h6 : (randomEdges w h0 h1 T).mean
      (fun S => good ε univ S * tilt Q ((roughW w Q ε)^[T] (powParts Q 15)) S (SLab.init σ)) ≤
        covW w T univ * (roughW w Q ε)^[T] ((roughW w Q ε)^[T] (powParts Q 15)) (SLab.init σ) :=
    (hf fun S => tilt Q ((roughW w Q ε)^[T] (powParts Q 15)) S (SLab.init σ)).trans_le
      (mul_le_mul_of_nonneg_left (polMean_tilt_le hN hQ hε0.le hε1' h h1 hB 0 T univ (SLab.init σ)) hp)
  have hiter : (roughW w Q ε)^[2 * T] (powParts Q 15) (SLab.init σ) =
      (roughW w Q ε)^[T] ((roughW w Q ε)^[T] (powParts Q 15)) (SLab.init σ) := by
    rw [two_mul, Function.iterate_add_apply]
  rw [hiter] at hR
  exact return_of_halves _ hQ hN σ (two_halves_leW _ hQ1 hp h5 (SLab.init σ) h6) hR

/-! ## The total variation distance -/

/-- Reversal of the lists on the event that all sites are touched. -/
private theorem mean_cover_rev {Y : RandomSchedule n}
    (hrev : ∀ f : List (Edge n) → ℝ, Y.mean (fun S => f S.reverse) = Y.mean f)
    (f : List (Edge n) → ℝ) :
    Y.mean (fun S => if untouched S = ∅ then f S.reverse else 0) =
      Y.mean fun S => if untouched S = ∅ then f S else 0 := by
  refine Eq.trans ?_ (hrev fun S => if untouched S = ∅ then f S else 0)
  refine congrArg Y.mean (funext fun S => ?_)
  rw [untouched_reverse]

/-- The conditioned random list has the same label chain in the opposite order. -/
private theorem labelKernel_rev {Y : RandomSchedule n}
    (hrev : ∀ f : List (Edge n) → ℝ, Y.mean (fun S => f S.reverse) = Y.mean f)
    (hc : 0 < coverMass Y) (q : ℕ) : labelKernel q (condCover Y hc).rev = labelKernel q (condCover Y hc) := by
  ext x y
  rw [labelKernel_apply, labelKernel_apply]
  have e1 : (condCover Y hc).rev.mean (fun S => schedKernel (q : ℝ) (S.map toGate) x y) =
      (condCover Y hc).mean fun S => schedKernel (q : ℝ) (S.reverse.map toGate) x y := rfl
  rw [e1, mean_condCover, mean_condCover]
  exact congrArg (fun z => z / coverMass Y) (mean_cover_rev hrev fun S => schedKernel (q : ℝ) (S.map toGate) x y)

/-- **The label chain of a covering list**, from the return probability and the mass of the good lists. `C` is the covering
probability. -/
private theorem tv_of_good {q : ℕ} (hq : 2 ≤ q) {Y : RandomSchedule n}
    (hrev : ∀ f : List (Edge n) → ℝ, Y.mean (fun S => f S.reverse) = Y.mean f) (hc : 0 < coverMass Y) {ε δ δ₁ ξ C : ℝ}
    (hcov : coverMass Y = C) (hc' : 0 < C) (hδ : 0 < δ) (hgood : (1 - ξ) * C ≤ Y.mean (good ε univ)) (σ : Config n)
    (hret : ∑ τ, Y.mean (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) σ τ) *
        Y.mean (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) τ σ) ≤
      C ^ 2 * (1 + δ₁) * sectorWeight (q : ℝ) σ)
    (h : δ₁ + 4 * ξ ≤ δ ^ 2) :
    ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (condCover Y hc) σ τ) 0 ≤ δ := by
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) < q := by linarith only [hQ]
  have hs := sectorWeight_pos hQ1 σ
  have hform : ∀ τ, labelKernel q (condCover Y hc) σ τ =
      Y.mean
        (fun S => if untouched S = ∅ then schedKernel (q : ℝ) (S.map toGate) σ τ else 0) /
          coverMass Y := fun τ =>
    mean_condCover Y hc fun S => schedKernel (q : ℝ) (S.map toGate) σ τ
  have hKn : ∀ (R : List (Gate n)) (x y : Config n), 0 ≤ schedKernel (q : ℝ) R x y := schedKernel_nonneg hQ1
  have hmass : 1 - ξ ≤ Y.mean (good ε univ) / C := by
    rw [le_div_iff₀ hc']
    exact hgood
  -- the reversed good lists
  have pA : ∀ τ, Y.mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) σ τ) / C ≤
        labelKernel q (condCover Y hc) σ τ := by
    intro τ
    rw [hform τ, hcov, ← mean_cover_rev hrev fun S => schedKernel (q : ℝ) (S.map toGate) σ τ]
    refine div_le_div_of_nonneg_right ?_ hc'.le
    exact RandomSchedule.mean_mono _ fun S => good_mul_le ε S (hKn _ _ _)
  have pB : ∀ τ, Y.mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.map toGate) σ τ) / C ≤
        labelKernel q (condCover Y hc) σ τ := by
    intro τ
    rw [hform τ, hcov]
    refine div_le_div_of_nonneg_right ?_ hc'.le
    exact RandomSchedule.mean_mono _ fun S => good_mul_le ε S (hKn _ _ _)
  -- detailed balance
  have pD : ∀ τ, parity σ = parity τ → Y.mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.map toGate) σ τ) / C =
        sectorWeight (q : ℝ) τ * (Y.mean
          (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) τ σ) /
            (C * sectorWeight (q : ℝ) σ)) := by
    intro τ hp
    have e1 : sectorWeight (q : ℝ) σ * Y.mean
        (fun S => good ε univ S * schedKernel (q : ℝ) (S.map toGate) σ τ) =
          sectorWeight (q : ℝ) τ * Y.mean
            fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) τ σ := by
      refine (RandomSchedule.mean_const_mul _ _ _).symm.trans
        (Eq.trans ?_ (RandomSchedule.mean_const_mul _ _ _))
      refine congrArg Y.mean (funext fun S => ?_)
      linear_combination good ε univ S * sectorWeight_balance (q : ℝ) S hp
    rw [mul_div_assoc', div_eq_div_iff hc'.ne' (mul_pos hc' hs).ne', ← e1]
    ring
  -- the masses
  have mA : 1 - ξ ≤ ∑ τ, Y.mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) σ τ) / C := by
    rw [← sum_div, sum_mean_good _ hQ1 (good ε univ) (fun S => S.reverse.map toGate) σ]
    exact hmass
  have mB : 1 - ξ ≤ ∑ τ, Y.mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.map toGate) σ τ) / C := by
    rw [← sum_div, sum_mean_good _ hQ1 (good ε univ) (fun S => S.map toGate) σ]
    exact hmass
  -- the return probability
  have mAB : ∑ τ, Y.mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) σ τ) / C *
        (Y.mean
          (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) τ σ) /
            (C * sectorWeight (q : ℝ) σ)) ≤ 1 + δ₁ := by
    simp only [div_mul_div_comm]
    rw [← sum_div, div_le_iff₀ (mul_pos hc' (mul_pos hc' hs))]
    refine hret.trans (le_of_eq ?_)
    ring
  exact tv_of_halves hQ1 σ (fun τ => labelKernel q (condCover Y hc) σ τ)
    (fun τ => Y.mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) σ τ) / C)
    (fun τ => Y.mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.map toGate) σ τ) / C)
    (fun τ => Y.mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) τ σ) /
        (C * sectorWeight (q : ℝ) σ))
    hδ (fun τ hp => labelKernel_parity hq _ hp) (sum_labelKernel hq _ σ)
    (fun τ => div_nonneg (RandomSchedule.mean_nonneg _ fun S => mul_nonneg (good_nonneg ε S univ) (hKn _ _ _)) hc'.le)
    pA
    (fun τ => div_nonneg (RandomSchedule.mean_nonneg _ fun S => mul_nonneg (good_nonneg ε S univ) (hKn _ _ _)) hc'.le)
    pB pD mA mB mAB h

/-- **The same direction, on a covering list.** -/
theorem labelCover (hP : CoverPolicy) (hR : LabelRough) : LabelCover := by
  intro q η δ hq hη hδ
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hδ2 : 0 < δ ^ 2 / 2 := by positivity
  have hδ8 : 0 < δ ^ 2 / 8 := by positivity
  obtain ⟨ε₀, hε₀0, hε₀1, hrough⟩ := hR q η (δ ^ 2 / 2) hQ hη hδ2
  refine ⟨ε₀, hε₀0, hε₀1, fun m c C hc => ?_⟩
  obtain ⟨ε, hε0, hε5, N₁, hN₁⟩ := hrough m c C hc
  have hε4 : ε ≤ 1 / 4 := hε5.trans (by norm_num)
  obtain ⟨N₂, hN₂⟩ := hP ε (δ ^ 2 / 8) hε0 hε4 hδ8
  refine ⟨max 2 (max N₁ N₂), fun N T blk w h0 h1 hN hw hT hc σ => ?_⟩
  have hNN := (le_max_right 2 (max N₁ N₂)).trans hN
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith only [hN']
  have hrate : ∀ x, 1 / (N : ℝ) ≤ siteRate w x := by
    intro x
    refine le_trans ?_ (hw.rate_ge x)
    have hi : (0 : ℝ) < 1 / N := one_div_pos.2 hNpos
    have e1 : (1 - ε₀) * (2 / (N : ℝ)) = 2 * (1 / N) - 2 * (ε₀ * (1 / N)) := by ring
    have h2 := mul_le_mul_of_nonneg_right hε₀1 hi.le
    rw [e1]
    linarith only [h2, hi]
  have hT' : 1 / 4 * ((N : ℝ) * Real.log N) ≤ T := by
    refine le_trans ?_ hT
    unfold pairCount
    have hA : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith only [hQ]
    obtain ⟨u, hu⟩ : ∃ u, u = ((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) := ⟨_, rfl⟩
    have hu4 : 1 / 4 ≤ u := by
      rw [hu, le_div_iff₀ (by linarith only [hA])]
      linarith only
    have hNL : 0 ≤ (N : ℝ) * Real.log N :=
      mul_nonneg hNpos.le (Real.log_nonneg (by linarith only [hN']))
    have h2 := mul_le_mul_of_nonneg_right hu4 hNL
    have h3 : 0 ≤ η * (u * (N * Real.log N)) :=
      mul_nonneg hη.le (mul_nonneg (by linarith only [hu4]) hNL)
    rw [← hu]
    linarith only [h2, h3]
  obtain ⟨hpol, hmass, hpos, hmean, hone⟩ := hN₂ N T w h0 h1 ((le_max_right _ _).trans hNN) hrate hT'
  have hret := return_leW hQ hN2 hε0 hε4 h0 h1 T hpol hmean σ
    (hN₁ N T blk w ((le_max_left _ _).trans hNN) hw hT (SLab.init σ))
  have hrev : ∀ f : List (Edge N) → ℝ,
      (randomEdges w h0 h1 T).mean (fun S => f S.reverse) = (randomEdges w h0 h1 T).mean f :=
    mean_randomEdges_rev w h0 h1 T
  have hgood : (1 - δ ^ 2 / 8) * covW w T univ ≤ (randomEdges w h0 h1 T).mean (good ε univ) := by
    have h2 := hmean fun _ => 1
    simp only [mul_one] at h2
    have h3 := mul_le_mul_of_nonneg_left hone hpos.le
    have h4 : (randomEdges w h0 h1 T).mean (good ε univ) =
        covW w T univ * polMean (tiltPolicy ε w) 0 T univ fun _ => 1 := h2
    rw [h4]
    linarith only [h3]
  have main := tv_of_good hq hrev hc hmass hpos hδ hgood σ hret
    (le_of_eq (by ring) : δ ^ 2 / 2 + 4 * (δ ^ 2 / 8) ≤ δ ^ 2)
  refine ⟨main, ?_⟩
  rw [labelKernel_rev hrev hc q]
  exact main

end StrongDesign.HubGraph

end
