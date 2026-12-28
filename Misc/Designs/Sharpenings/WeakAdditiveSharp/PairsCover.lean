import Misc.Designs.Sharpenings.PairsRelative.Proof
import Misc.Designs.Sharpenings.PairsStrong.SameDirection
import Misc.Designs.Sharpenings.WeakAdditiveSharp.MatchingsReturn
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsCoverCount

/-!
# Random pairs without one-site gates: the label chain of a covering list

`T` random pairs, conditioned to touch every site, bring the label chain close to its limit in total variation, at the gate
count `pairCount q η n`. The input is `RoughRate`: the rate of the process on signed partitions survives if each pair is the
worst pair with a small probability `ε`.

## Main results

* `mean_good_tilt_le`: along the good covering lists of `k` pairs, the process on signed partitions is bounded by `k` steps
  of `roughMean q ε`, times the covering probability.
* `return_le`: the probability to return after a good list and a second good list in the opposite order.
* `tv_of_halves`: total variation from the product of two kernels that are smaller than the given one.
* **`StrongDesign.WeakPairs.coverTV`**: `RoughRate` implies `CoverTV`.

## Proof

Conditioned on covering, the law of the first pair of a good list is at least `1 - ε` times the uniform law (`covP_ratio'`).
Induction gives `mean_good_tilt_le`. The kernel of a list followed by a reversed list returns to its start with a probability
that is a mean over the process along both lists, so two halves of `T` pairs make `2 T` steps of `roughMean`. The lists that
are not good have small total mass (`exists_good_mass`), and Cauchy-Schwarz gives the total variation distance.
-/

open Finset

noncomputable section

namespace StrongDesign.WeakPairs.Cover

open BlockEquilibration StrongKDesign

open private tilt tilt_append tilt_mono tilt_const_mul mean_tilt den_pos kernel_eq from
  Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
open private final_le from Misc.Designs.Sharpenings.PairsRelative.Proof

variable {n : ℕ}

/-! ## The rough mean -/

theorem gateMean_nonneg {Q : ℝ} (hQ : 2 ≤ Q) {G : SLab n → ℝ} (h : ∀ Y, 0 ≤ G Y) (e : Edge n) (X : SLab n) :
    0 ≤ gateMean Q G e X := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hQ
  have h1 : 0 ≤ (1 - eta Q) / 2 := by linarith only [hη1]
  have h2 : 0 ≤ eta Q / 2 := by linarith only [hη0]
  unfold gateMean
  split_ifs
  · exact h X
  · exact add_nonneg (add_nonneg (mul_nonneg h1 (h _)) (mul_nonneg h2 (h _))) (mul_nonneg h2 (h _))

theorem gateMean_const_mul (Q c : ℝ) (G : SLab n → ℝ) (e : Edge n) (X : SLab n) :
    gateMean Q (fun Y => c * G Y) e X = c * gateMean Q G e X := by
  unfold gateMean
  split_ifs <;> ring

theorem roughMean_nonneg {Q ε : ℝ} (hQ : 2 ≤ Q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {G : SLab n → ℝ} (h : ∀ Y, 0 ≤ G Y)
    (X : SLab n) : 0 ≤ roughMean Q ε G X := by
  have h1 : 0 ≤ pairMean Q G X := sum_nonneg fun e _ => mul_nonneg (unifW_nonneg' e) (gateMean_nonneg hQ h e X)
  have h2 : 0 ≤ ⨆ e : Edge n, gateMean Q G e X := Real.iSup_nonneg fun e => gateMean_nonneg hQ h e X
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hε1) h1) (mul_nonneg hε0 h2)

theorem iterate_roughMean_nonneg {Q ε : ℝ} (hQ : 2 ≤ Q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {G : SLab n → ℝ}
    (h : ∀ Y, 0 ≤ G Y) (k : ℕ) : ∀ X, 0 ≤ (roughMean Q ε)^[k] G X := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro X
    rw [Function.iterate_succ_apply']
    exact roughMean_nonneg hQ hε0 hε1 ih X

/-! ## The process along good lists -/

/-- The first gate of the process. -/
theorem tilt_cons (Q : ℝ) (G : SLab n → ℝ) (e : Edge n) (S : List (Edge n)) (X : SLab n) :
    tilt Q G (e :: S) X = if X.l e.1.1 = X.l e.1.2 then tilt Q G S X
      else (1 - eta Q) / 2 * tilt Q G S (X.merge (X.l e.1.1) (X.l e.1.2)) +
        eta Q / 2 * tilt Q G S (X.move e.1.1 (X.l e.1.2)) + eta Q / 2 * tilt Q G S (X.move e.1.2 (X.l e.1.1)) := rfl

/-- The first gate of the process, for a weighted mean over the later gates. -/
theorem mean_gate (B : RandomSchedule n) (Q : ℝ) (G : SLab n → ℝ) (c : List (Edge n) → ℝ) (e : Edge n) (X : SLab n) :
    B.mean (fun S => c S * tilt Q G (e :: S) X) = gateMean Q (fun Y => B.mean fun S => c S * tilt Q G S Y) e X := by
  by_cases h : X.l e.1.1 = X.l e.1.2
  · have h1 : ∀ S, tilt Q G (e :: S) X = tilt Q G S X := fun S =>
      (tilt_cons Q G e S X).trans (ite_eq_left h)
    have h2 : gateMean Q (fun Y => B.mean fun S => c S * tilt Q G S Y) e X = B.mean fun S => c S * tilt Q G S X :=
      ite_eq_left h
    exact (congrArg B.mean (funext fun S => congrArg (fun x => c S * x) (h1 S))).trans h2.symm
  · have h1 : ∀ S, c S * tilt Q G (e :: S) X =
        (1 - eta Q) / 2 * (c S * tilt Q G S (X.merge (X.l e.1.1) (X.l e.1.2))) +
          eta Q / 2 * (c S * tilt Q G S (X.move e.1.1 (X.l e.1.2))) +
          eta Q / 2 * (c S * tilt Q G S (X.move e.1.2 (X.l e.1.1))) := fun S => by
      have h3 : tilt Q G (e :: S) X = (1 - eta Q) / 2 * tilt Q G S (X.merge (X.l e.1.1) (X.l e.1.2)) +
          eta Q / 2 * tilt Q G S (X.move e.1.1 (X.l e.1.2)) +
          eta Q / 2 * tilt Q G S (X.move e.1.2 (X.l e.1.1)) :=
        (tilt_cons Q G e S X).trans (ite_eq_right h)
      rw [h3]
      ring
    have h2 : gateMean Q (fun Y => B.mean fun S => c S * tilt Q G S Y) e X =
        (1 - eta Q) / 2 * B.mean (fun S => c S * tilt Q G S (X.merge (X.l e.1.1) (X.l e.1.2))) +
          eta Q / 2 * B.mean (fun S => c S * tilt Q G S (X.move e.1.1 (X.l e.1.2))) +
          eta Q / 2 * B.mean (fun S => c S * tilt Q G S (X.move e.1.2 (X.l e.1.1))) := ite_eq_right h
    refine (congrArg B.mean (funext h1)).trans (Eq.trans ?_ h2.symm)
    simp only [RandomSchedule.mean_add, RandomSchedule.mean_const_mul]

/-- **The process along the good covering lists** of `k` random pairs: the covering probability times `k` rough steps. -/
theorem mean_good_tilt_le (hn : 2 ≤ n) {Q ε : ℝ} (hQ : 2 ≤ Q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {G : SLab n → ℝ}
    (hG : ∀ Y, 0 ≤ G Y) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) (k : ℕ) :
    ∀ (U : Finset (Fin n)) (X : SLab n),
      (randomEdges (unifW n) h0 h1 k).mean (fun S => good ε U S * tilt Q G S X) ≤
        covP k U * (roughMean Q ε)^[k] G X := by
  induction k with
  | zero =>
    intro U X
    rw [mean_pairs_zero]
    exact le_rfl
  | succ k ih =>
    intro U X
    have hB := iterate_roughMean_nonneg hQ hε0 hε1 hG k
    have hiter : (roughMean Q ε)^[k + 1] G X = roughMean Q ε ((roughMean Q ε)^[k] G) X := by
      rw [Function.iterate_succ_apply']
    rw [hiter, mean_pairs_succ]
    generalize (roughMean Q ε)^[k] G = B at hB ih ⊢
    by_cases hU : (U.card : ℝ) ≤ ε * ((k : ℝ) + 1)
    · -- the mean over the later pairs
      have step : ∀ e : Edge n, (randomEdges (unifW n) h0 h1 k).mean
          (fun S => good ε U (e :: S) * tilt Q G (e :: S) X) ≤ covP k (del U e) * gateMean Q B e X := by
        intro e
        have s1 : (randomEdges (unifW n) h0 h1 k).mean (fun S => good ε U (e :: S) * tilt Q G (e :: S) X) ≤
            (randomEdges (unifW n) h0 h1 k).mean fun S => good ε (del U e) S * tilt Q G (e :: S) X := by
          refine mean_pairs_mono h0 h1 k fun S hS => ?_
          exact le_of_eq (by rw [good_cons, hS, ite_eq_left hU])
        have s2 : gateMean Q (fun Y => (randomEdges (unifW n) h0 h1 k).mean
            fun S => good ε (del U e) S * tilt Q G S Y) e X ≤ gateMean Q (fun Y => covP k (del U e) * B Y) e X :=
          gateMean_mono hQ (fun Y => ih (del U e) Y) e X
        have s3 := mean_gate (randomEdges (unifW n) h0 h1 k) Q G (good ε (del U e)) e X
        exact s1.trans (s3.trans_le (s2.trans_eq (gateMean_const_mul Q (covP k (del U e)) B e X)))
      refine (pairAvg_mono step).trans ?_
      -- the law of the first pair
      have m1 := covP_ratio' hn hU
      obtain ⟨m, hm⟩ : ∃ m, (1 - ε) * covP (k + 1) U = m := ⟨_, rfl⟩
      obtain ⟨s, hs⟩ : ∃ s, (⨆ e : Edge n, gateMean Q B e X) = s := ⟨_, rfl⟩
      have hR : roughMean Q ε B X =
          (1 - ε) * pairAvg (fun e => gateMean Q B e X) + ε * ⨆ e : Edge n, gateMean Q B e X := rfl
      rw [hm] at m1
      rw [hs] at hR
      have key : ∀ e : Edge n, covP k (del U e) * gateMean Q B e X ≤
          m * gateMean Q B e X + (s * covP k (del U e) - m * s) := by
        intro e
        have k1 : m ≤ covP k (del U e) := m1.trans (covP_antitone k (del_subset U e))
        have k2 : gateMean Q B e X ≤ s := (gateMean_le_iSup Q B e X).trans_eq hs
        have k3 := mul_le_mul_of_nonneg_left k2 (sub_nonneg.2 k1)
        linarith only [k3]
      have e1 : pairAvg (fun e => m * gateMean Q B e X + (s * covP k (del U e) - m * s)) =
          m * pairAvg (fun e => gateMean Q B e X) + (s * covP (k + 1) U - m * s) := by
        rw [pairAvg_add, pairAvg_const_mul m fun e => gateMean Q B e X, pairAvg_sub,
          pairAvg_const_mul s fun e => covP k (del U e), pairAvg_const hn (m * s), ← covP_succ]
      refine ((pairAvg_mono key).trans_eq e1).trans (le_of_eq ?_)
      rw [hR, ← hm]
      ring
    · -- the list is not good
      have s0 : ∀ e : Edge n, (randomEdges (unifW n) h0 h1 k).mean
          (fun S => good ε U (e :: S) * tilt Q G (e :: S) X) ≤ 0 := by
        intro e
        have s1 : (randomEdges (unifW n) h0 h1 k).mean (fun S => good ε U (e :: S) * tilt Q G (e :: S) X) ≤
            (randomEdges (unifW n) h0 h1 k).mean fun _ => (0 : ℝ) := by
          refine mean_pairs_mono h0 h1 k fun S hS => ?_
          exact le_of_eq (by rw [good_cons, hS, ite_eq_right hU, zero_mul])
        exact s1.trans_eq (RandomSchedule.mean_const _ 0)
      refine ((pairAvg_mono s0).trans_eq pairAvg_zero).trans ?_
      exact mul_nonneg (covP_nonneg (k + 1) U) (roughMean_nonneg hQ hε0 hε1 hB X)

/-- **Two halves**: two independent good covering lists, one after the other. -/
theorem two_halves_le (hn : 2 ≤ n) {Q ε : ℝ} (hQ : 2 ≤ Q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {G : SLab n → ℝ}
    (hG : ∀ Y, 0 ≤ G Y) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) (T : ℕ) (X : SLab n) :
    (randomEdges (unifW n) h0 h1 T).mean (fun S' => (randomEdges (unifW n) h0 h1 T).mean fun S =>
      good ε univ S' * good ε univ S * tilt Q G (S' ++ S) X) ≤
        covP (n := n) T univ ^ 2 * (roughMean Q ε)^[2 * T] G X := by
  have hQ1 : 1 < Q := by linarith only [hQ]
  have hB := iterate_roughMean_nonneg hQ hε0 hε1 hG T
  have hp := covP_nonneg T (univ : Finset (Fin n))
  have hiter : (roughMean Q ε)^[2 * T] G X = (roughMean Q ε)^[T] ((roughMean Q ε)^[T] G) X := by
    rw [two_mul, Function.iterate_add_apply]
  have h5 := mean_good_tilt_le hn hQ hε0 hε1 hG h0 h1 T univ
  have h6 := mean_good_tilt_le hn hQ hε0 hε1 hB h0 h1 T univ X
  rw [hiter]
  generalize (roughMean Q ε)^[T] G = B at hB h5 h6 ⊢
  -- the second list
  have e1 : ∀ S' : List (Edge n), (randomEdges (unifW n) h0 h1 T).mean
      (fun S => good ε univ S' * good ε univ S * tilt Q G (S' ++ S) X) ≤
        covP (n := n) T univ * (good ε univ S' * tilt Q B S' X) := by
    intro S'
    have s1 : (randomEdges (unifW n) h0 h1 T).mean
        (fun S => good ε univ S' * good ε univ S * tilt Q G (S' ++ S) X) =
          (randomEdges (unifW n) h0 h1 T).mean
            fun S => good ε univ S' * tilt Q (fun Y => good ε univ S * tilt Q G S Y) S' X := by
      refine congrArg (randomEdges (unifW n) h0 h1 T).mean (funext fun S => ?_)
      have t1 : tilt Q (fun Y => good ε univ S * tilt Q G S Y) S' X = good ε univ S * tilt Q (tilt Q G S) S' X :=
        tilt_const_mul Q (good ε univ S) (tilt Q G S) S' X
      have t2 : tilt Q G (S' ++ S) X = tilt Q (tilt Q G S) S' X := tilt_append Q G S' S X
      rw [t1, t2, mul_assoc]
    have s2 : (randomEdges (unifW n) h0 h1 T).mean
        (fun S => good ε univ S' * tilt Q (fun Y => good ε univ S * tilt Q G S Y) S' X) =
          good ε univ S' * (randomEdges (unifW n) h0 h1 T).mean
            fun S => tilt Q (fun Y => good ε univ S * tilt Q G S Y) S' X := RandomSchedule.mean_const_mul _ _ _
    have s3 : (randomEdges (unifW n) h0 h1 T).mean
        (fun S => tilt Q (fun Y => good ε univ S * tilt Q G S Y) S' X) =
          tilt Q (fun Y => (randomEdges (unifW n) h0 h1 T).mean fun S => good ε univ S * tilt Q G S Y) S' X :=
      mean_tilt (randomEdges (unifW n) h0 h1 T) Q (fun S Y => good ε univ S * tilt Q G S Y) S' X
    have s4 : tilt Q (fun Y => (randomEdges (unifW n) h0 h1 T).mean fun S => good ε univ S * tilt Q G S Y) S' X ≤
        tilt Q (fun Y => covP (n := n) T univ * B Y) S' X := tilt_mono hQ1 S' X fun Y _ => h5 Y
    have s5 : tilt Q (fun Y => covP (n := n) T univ * B Y) S' X = covP (n := n) T univ * tilt Q B S' X :=
      tilt_const_mul Q (covP (n := n) T univ) B S' X
    rw [s1, s2, s3]
    have s6 := mul_le_mul_of_nonneg_left (s4.trans_eq s5) (good_nonneg ε S' univ)
    refine s6.trans (le_of_eq ?_)
    ring
  refine (RandomSchedule.mean_mono _ e1).trans ?_
  rw [RandomSchedule.mean_const_mul]
  refine (mul_le_mul_of_nonneg_left h6 hp).trans (le_of_eq ?_)
  ring

/-! ## The return probability -/

/-- The kernel of a list and of a reversed list, multiplied. -/
theorem sum_kernel_reverse (r : ℝ) (S S' : List (Edge n)) (σ : Config n) :
    ∑ τ, schedKernel r (S.reverse.map toGate) σ τ * schedKernel r (S'.reverse.map toGate) τ σ =
      schedKernel r ((S' ++ S).map toGate).reverse σ σ := by
  have h1 : ((S' ++ S).map toGate).reverse = S.reverse.map toGate ++ S'.reverse.map toGate := by simp
  have h2 : ∀ A B : List (Gate n), schedKernel r (A ++ B) = schedKernel r A * schedKernel r B := fun A B => by
    simp [schedKernel]
  rw [h1, h2, Matrix.mul_apply]

theorem sum_mean_mul_mean (X : RandomSchedule n) (g : List (Edge n) → ℝ) (r : ℝ) (σ : Config n) :
    ∑ τ, X.mean (fun S => g S * schedKernel r (S.reverse.map toGate) σ τ) *
        X.mean (fun S => g S * schedKernel r (S.reverse.map toGate) τ σ) =
      X.mean fun S' => X.mean fun S => g S' * g S * schedKernel r ((S' ++ S).map toGate).reverse σ σ := by
  have e1 : ∀ τ : Config n, X.mean (fun S => g S * schedKernel r (S.reverse.map toGate) σ τ) *
      X.mean (fun S => g S * schedKernel r (S.reverse.map toGate) τ σ) =
        X.mean fun S' => X.mean fun S => g S' * g S *
          (schedKernel r (S.reverse.map toGate) σ τ * schedKernel r (S'.reverse.map toGate) τ σ) := by
    intro τ
    refine (RandomSchedule.mean_const_mul X _ _).symm.trans (congrArg X.mean (funext fun S' => ?_))
    refine (mul_comm _ _).trans ((RandomSchedule.mean_const_mul X _ _).symm.trans
      (congrArg X.mean (funext fun S => ?_)))
    ring
  have e2 : ∀ S' : List (Edge n), ∑ τ, X.mean (fun S => g S' * g S *
      (schedKernel r (S.reverse.map toGate) σ τ * schedKernel r (S'.reverse.map toGate) τ σ)) =
        X.mean fun S => g S' * g S * schedKernel r ((S' ++ S).map toGate).reverse σ σ := by
    intro S'
    refine (RandomSchedule.mean_sum X univ fun τ S => g S' * g S *
      (schedKernel r (S.reverse.map toGate) σ τ * schedKernel r (S'.reverse.map toGate) τ σ)).symm.trans ?_
    refine congrArg X.mean (funext fun S => ?_)
    rw [← mul_sum, sum_kernel_reverse]
  calc ∑ τ, X.mean (fun S => g S * schedKernel r (S.reverse.map toGate) σ τ) *
        X.mean (fun S => g S * schedKernel r (S.reverse.map toGate) τ σ)
      = ∑ τ, X.mean fun S' => X.mean fun S => g S' * g S *
          (schedKernel r (S.reverse.map toGate) σ τ * schedKernel r (S'.reverse.map toGate) τ σ) :=
        sum_congr rfl fun τ _ => e1 τ
    _ = X.mean fun S' => ∑ τ, X.mean fun S => g S' * g S *
          (schedKernel r (S.reverse.map toGate) σ τ * schedKernel r (S'.reverse.map toGate) τ σ) :=
        (RandomSchedule.mean_sum X univ fun τ S' => X.mean fun S => g S' * g S *
          (schedKernel r (S.reverse.map toGate) σ τ * schedKernel r (S'.reverse.map toGate) τ σ)).symm
    _ = X.mean fun S' => X.mean fun S => g S' * g S * schedKernel r ((S' ++ S).map toGate).reverse σ σ :=
        congrArg X.mean (funext e2)

/-- The return probability of a list, bounded by the process on signed partitions. -/
theorem kernel_self_le {Q : ℝ} (hQ : 2 ≤ Q) (hn : 2 ≤ n) (L : List (Edge n)) (σ : Config n) :
    schedKernel Q (L.map toGate).reverse σ σ * (2 ^ n * piWeight Q σ) ≤
      sectorWeight Q σ * tilt Q (powParts Q 15) L (SLab.init σ) := by
  have hQ1 : 1 < Q := by linarith only [hQ]
  have hs := sectorWeight_pos hQ1 σ
  have h1 : tilt Q (fun Y => sectorMass n Q (parity σ) * Y.g σ) L (SLab.init σ) ≤
      tilt Q (powParts Q 15) L (SLab.init σ) := by
    refine tilt_mono hQ1 L (SLab.init σ) fun Y hY => ?_
    have hY' : Y.sgn = parity σ := hY.trans (SLab.init_sgn σ)
    have h2 := final_le hQ (le_refl (1 : ℝ)) hn σ ∅ Y hY'.symm fun k hk => absurd hk (by simp)
    have h3 : (16 * (1 : ℝ) ^ 2 - 1) = 15 := by norm_num
    rw [h3, one_pow, one_mul, hY'] at h2
    exact h2
  rw [kernel_eq hQ1 L σ σ] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  have h3 : ∀ a b : ℝ, sectorWeight Q σ * (a / sectorWeight Q σ * b) = a * b := fun a b => by
    rw [← mul_assoc, mul_comm (sectorWeight Q σ), div_mul_cancel₀ _ hs.ne']
  rw [h3] at h2
  exact h2

/-- **The return probability** along two independent good covering lists. -/
theorem return_le {Q : ℝ} (hQ : 2 ≤ Q) (hn : 2 ≤ n) {ε δ₁ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) (T : ℕ) (σ : Config n)
    (hR : (roughMean Q ε)^[2 * T] (powParts Q 15) (SLab.init σ) ≤ (1 + δ₁) * (SLab.init σ).h Q) :
    ∑ τ, (randomEdges (unifW n) h0 h1 T).mean
          (fun S => good ε univ S * schedKernel Q (S.reverse.map toGate) σ τ) *
        (randomEdges (unifW n) h0 h1 T).mean
          (fun S => good ε univ S * schedKernel Q (S.reverse.map toGate) τ σ) ≤
      covP (n := n) T univ ^ 2 * (1 + δ₁) * sectorWeight Q σ := by
  have hQ1 : 1 < Q := by linarith only [hQ]
  have hs := sectorWeight_pos hQ1 σ
  have hD := den_pos hQ1 σ
  have hG : ∀ Y : SLab n, 0 ≤ powParts Q 15 Y := fun Y =>
    mul_nonneg (pow_nonneg (by norm_num) _) (Y.h_nonneg hQ1)
  have h2 := two_halves_le hn hQ hε0 hε1 hG h0 h1 T (SLab.init σ)
  rw [SLab.init_h] at hR
  rw [sum_mean_mul_mean]
  generalize randomEdges (unifW n) h0 h1 T = X at h2 ⊢
  have hkey := fun L => kernel_self_le hQ hn L σ
  generalize (2 : ℝ) ^ n * piWeight Q σ = D at hD hR hkey
  refine le_of_mul_le_mul_left ?_ hD
  have e1 : D * X.mean (fun S' => X.mean fun S => good ε univ S' * good ε univ S *
      schedKernel Q ((S' ++ S).map toGate).reverse σ σ) = X.mean fun S' => X.mean fun S =>
        D * (good ε univ S' * good ε univ S * schedKernel Q ((S' ++ S).map toGate).reverse σ σ) :=
    (RandomSchedule.mean_const_mul X _ _).symm.trans
      (congrArg X.mean (funext fun S' => (RandomSchedule.mean_const_mul X _ _).symm))
  have e2 : sectorWeight Q σ * X.mean (fun S' => X.mean fun S => good ε univ S' * good ε univ S *
      tilt Q (powParts Q 15) (S' ++ S) (SLab.init σ)) = X.mean fun S' => X.mean fun S =>
        sectorWeight Q σ * (good ε univ S' * good ε univ S * tilt Q (powParts Q 15) (S' ++ S) (SLab.init σ)) :=
    (RandomSchedule.mean_const_mul X _ _).symm.trans
      (congrArg X.mean (funext fun S' => (RandomSchedule.mean_const_mul X _ _).symm))
  have h3 : X.mean (fun S' => X.mean fun S =>
      D * (good ε univ S' * good ε univ S * schedKernel Q ((S' ++ S).map toGate).reverse σ σ)) ≤
        X.mean fun S' => X.mean fun S =>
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

/-! ## Total variation from two smaller kernels -/

/-- The inequality for one entry. -/
private theorem tv_entry {δ w L a b b' : ℝ} (hδ : 0 < δ) (hw : 0 < w) (ha0 : 0 ≤ a) (haL : a ≤ L) (hb0 : 0 ≤ b)
    (hbL : b ≤ L) (hb : b = w * b') :
    2 * δ * max (w - L) 0 ≤ δ ^ 2 * w + w + 2 * L - 2 * a - 2 * b + a * b' := by
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k, k ≤ L ∧ a + b - L ≤ k ∧ k * k ≤ a * b := by
    rcases le_total a b with h | h
    · exact ⟨a, haL, by linarith only [hbL], mul_le_mul_of_nonneg_left h ha0⟩
    · exact ⟨b, hbL, by linarith only [haL], mul_le_mul_of_nonneg_right h hb0⟩
  have h1 : a * b = w * (a * b') := by
    rw [hb]
    ring
  have h3 := mul_le_mul_of_nonneg_left hk2 hw.le
  rw [mul_max_of_nonneg _ _ (mul_pos two_pos hδ).le, mul_zero]
  refine max_le ?_ ?_
  · refine le_of_mul_le_mul_left ?_ hw
    have h4 := sq_nonneg (δ * w - (w - k))
    have h5 := mul_le_mul_of_nonneg_left hk1 (mul_pos hδ hw).le
    linarith only [h1, hk3, h3, h4, h5]
  · refine le_of_mul_le_mul_left ?_ hw
    have h4 := sq_nonneg (w - k)
    have h5 := sq_nonneg (δ * w)
    linarith only [h1, hk3, h3, h4, h5]

/-- **Total variation from two smaller kernels.** `a` and `b` are rows below the row `L`, each of mass at least `1 - ξ`, and
`b = b' π` on the sector of `σ`. If `∑ a b' ≤ 1 + δ₁`, the row `L` is within `δ` of the sector projection, `δ² = δ₁ + 4 ξ`. -/
theorem tv_of_halves {r : ℝ} (hr : 1 < r) (σ : Config n) (L a b b' : Config n → ℝ) {δ δ₁ ξ : ℝ} (hδ : 0 < δ)
    (hLp : ∀ τ, parity σ ≠ parity τ → L τ = 0) (hL : ∑ τ, L τ = 1) (ha0 : ∀ τ, 0 ≤ a τ) (haL : ∀ τ, a τ ≤ L τ)
    (hb0 : ∀ τ, 0 ≤ b τ) (hbL : ∀ τ, b τ ≤ L τ) (hb : ∀ τ, parity σ = parity τ → b τ = sectorWeight r τ * b' τ)
    (hA : 1 - ξ ≤ ∑ τ, a τ) (hB : 1 - ξ ≤ ∑ τ, b τ) (hab : ∑ τ, a τ * b' τ ≤ 1 + δ₁) (h : δ₁ + 4 * ξ ≤ δ ^ 2) :
    ∑ τ, max (sectorKernel r σ τ - L τ) 0 ≤ δ := by
  have key : ∀ τ, 2 * δ * max (sectorKernel r σ τ - L τ) 0 ≤
      δ ^ 2 * sectorKernel r σ τ + sectorKernel r σ τ + 2 * L τ - 2 * a τ - 2 * b τ + a τ * b' τ := by
    intro τ
    by_cases hp : parity σ = parity τ
    · have h1 : sectorKernel r σ τ = sectorWeight r τ := ite_eq_left hp
      rw [h1]
      exact tv_entry hδ (sectorWeight_pos hr τ) (ha0 τ) (haL τ) (hb0 τ) (hbL τ) (hb τ hp)
    · have h1 : sectorKernel r σ τ = 0 := ite_eq_right hp
      have h2 := hLp τ hp
      have h3 : a τ = 0 := le_antisymm ((haL τ).trans_eq h2) (ha0 τ)
      have h4 : b τ = 0 := le_antisymm ((hbL τ).trans_eq h2) (hb0 τ)
      rw [h1, h2, h3, h4]
      simp
  have h1 : 2 * δ * ∑ τ, max (sectorKernel r σ τ - L τ) 0 ≤ δ ^ 2 * ∑ τ, sectorKernel r σ τ +
      ∑ τ, sectorKernel r σ τ + 2 * ∑ τ, L τ - 2 * ∑ τ, a τ - 2 * ∑ τ, b τ + ∑ τ, a τ * b' τ :=
    calc 2 * δ * ∑ τ, max (sectorKernel r σ τ - L τ) 0
        = ∑ τ, 2 * δ * max (sectorKernel r σ τ - L τ) 0 := mul_sum _ _ _
      _ ≤ ∑ τ, (δ ^ 2 * sectorKernel r σ τ + sectorKernel r σ τ + 2 * L τ - 2 * a τ - 2 * b τ + a τ * b' τ) :=
          sum_le_sum fun τ _ => key τ
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_sectorKernel hr, hL] at h1
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hδ)
  linarith only [h1, hA, hB, hab, h]

/-! ## The order of the pairs -/

section Conditioned

variable (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) (T : ℕ)

theorem mean_reverse (f : List (Edge n) → ℝ) :
    (randomEdges (unifW n) h0 h1 T).mean (fun S => f S.reverse) = (randomEdges (unifW n) h0 h1 T).mean f :=
  mean_randomEdges_rev (unifW n) h0 h1 T f

theorem untouched_reverse (S : List (Edge n)) : untouched S.reverse = untouched S := by
  ext k
  rw [mem_unt, mem_unt]
  exact ⟨fun h e he => h e (List.mem_reverse.2 he), fun h e he => h e (List.mem_reverse.1 he)⟩

/-- Reversal of the lists on the event that all sites are touched. -/
theorem mean_cover_reverse (f : List (Edge n) → ℝ) :
    (randomEdges (unifW n) h0 h1 T).mean (fun S => if untouched S = ∅ then f S.reverse else 0) =
      (randomEdges (unifW n) h0 h1 T).mean fun S => if untouched S = ∅ then f S else 0 := by
  refine Eq.trans ?_ (mean_reverse h0 h1 T fun S => if untouched S = ∅ then f S else 0)
  refine congrArg (randomEdges (unifW n) h0 h1 T).mean (funext fun S => ?_)
  change (if untouched S = ∅ then f S.reverse else 0) = if untouched S.reverse = ∅ then f S.reverse else 0
  rw [untouched_reverse]

variable (hc : 0 < coverMass (randomEdges (unifW n) h0 h1 T))

/-- The conditioned random list has the same law in the opposite order. -/
theorem mean_condCover_rev (f : List (Edge n) → ℝ) :
    (condCover (randomEdges (unifW n) h0 h1 T) hc).rev.mean f =
      (condCover (randomEdges (unifW n) h0 h1 T) hc).mean f := by
  have e1 : (condCover (randomEdges (unifW n) h0 h1 T) hc).rev.mean f =
      (condCover (randomEdges (unifW n) h0 h1 T) hc).mean fun S => f S.reverse := rfl
  rw [e1, mean_condCover, mean_condCover]
  exact congrArg (fun x => x / coverMass (randomEdges (unifW n) h0 h1 T)) (mean_cover_reverse h0 h1 T f)

theorem labelKernel_condCover_rev (q : ℕ) :
    labelKernel q (condCover (randomEdges (unifW n) h0 h1 T) hc).rev =
      labelKernel q (condCover (randomEdges (unifW n) h0 h1 T) hc) := by
  ext x y
  rw [labelKernel_apply, labelKernel_apply]
  exact mean_condCover_rev h0 h1 T hc _

/-! ## The total variation distance -/

/-- A good list touches every site. -/
theorem good_mul_le (ε : ℝ) (S : List (Edge n)) {x : ℝ} (hx : 0 ≤ x) :
    good ε univ S * x ≤ if untouched S = ∅ then x else 0 := by
  have h := good_le ε S univ
  rw [rest_univ] at h
  by_cases hS : untouched S = ∅
  · rw [ite_eq_left hS]
    exact mul_le_of_le_one_left hx (h.trans (covInd_le_one _))
  · rw [ite_eq_right hS]
    have h2 : covInd (untouched S) = 0 := ite_eq_right hS
    exact mul_nonpos_of_nonpos_of_nonneg (h.trans_eq h2) hx

/-- Detailed balance on one sector. -/
theorem sectorWeight_balance (r : ℝ) (S : List (Edge n)) {σ τ : Config n} (hp : parity σ = parity τ) :
    sectorWeight r σ * schedKernel r (S.map toGate) σ τ =
      sectorWeight r τ * schedKernel r (S.reverse.map toGate) τ σ := by
  have h := sched_balance (r := r) (S.map toGate) σ τ
  rw [← List.map_reverse] at h
  unfold sectorWeight
  rw [hp, div_mul_eq_mul_div, div_mul_eq_mul_div, h]

/-- The mass of a kernel weighted by the good lists. -/
theorem sum_mean_good (X : RandomSchedule n) {r : ℝ} (hr : 1 < r) (g : List (Edge n) → ℝ)
    (R : List (Edge n) → List (Gate n)) (σ : Config n) :
    ∑ τ, X.mean (fun S => g S * schedKernel r (R S) σ τ) = X.mean g := by
  refine (RandomSchedule.mean_sum X univ fun τ S => g S * schedKernel r (R S) σ τ).symm.trans ?_
  refine congrArg X.mean (funext fun S => ?_)
  rw [← mul_sum, sum_schedKernel hr, mul_one]

/-- **The label chain of a covering list of random pairs**, from the rough rate and the mass of the good lists. -/
theorem rough_tv_le {q : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) {ε δ δ₁ ξ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hgood : (1 - ξ) * covP (n := n) T univ ≤ (randomEdges (unifW n) h0 h1 T).mean (good ε univ))
    (hR : ∀ X : SLab n, (roughMean (q : ℝ) ε)^[2 * T] (powParts (q : ℝ) 15) X ≤ (1 + δ₁) * X.h q)
    (h : δ₁ + 4 * ξ ≤ δ ^ 2) (σ : Config n) :
    ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (condCover (randomEdges (unifW n) h0 h1 T) hc) σ τ) 0 ≤ δ := by
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) < q := by linarith only [hQ]
  have hs := sectorWeight_pos hQ1 σ
  have hret := return_le hQ hn hε0 hε1 h0 h1 T σ (hR (SLab.init σ))
  have hform : ∀ τ, labelKernel q (condCover (randomEdges (unifW n) h0 h1 T) hc) σ τ =
      (randomEdges (unifW n) h0 h1 T).mean
        (fun S => if untouched S = ∅ then schedKernel (q : ℝ) (S.map toGate) σ τ else 0) /
          coverMass (randomEdges (unifW n) h0 h1 T) := fun τ =>
    mean_condCover (randomEdges (unifW n) h0 h1 T) hc fun S => schedKernel (q : ℝ) (S.map toGate) σ τ
  have hcov := coverMass_eq h0 h1 T
  have hc' := hc
  rw [hcov] at hc'
  have hKn : ∀ (R : List (Gate n)) (x y : Config n), 0 ≤ schedKernel (q : ℝ) R x y := schedKernel_nonneg hQ1
  have hmass : 1 - ξ ≤ (randomEdges (unifW n) h0 h1 T).mean (good ε univ) / covP (n := n) T univ := by
    rw [le_div_iff₀ hc']
    exact hgood
  -- the reversed good lists
  have pA : ∀ τ, (randomEdges (unifW n) h0 h1 T).mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) σ τ) / covP (n := n) T univ ≤
        labelKernel q (condCover (randomEdges (unifW n) h0 h1 T) hc) σ τ := by
    intro τ
    rw [hform τ, hcov, ← mean_cover_reverse h0 h1 T fun S => schedKernel (q : ℝ) (S.map toGate) σ τ]
    refine div_le_div_of_nonneg_right ?_ hc'.le
    exact RandomSchedule.mean_mono _ fun S => good_mul_le ε S (hKn _ _ _)
  have pB : ∀ τ, (randomEdges (unifW n) h0 h1 T).mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.map toGate) σ τ) / covP (n := n) T univ ≤
        labelKernel q (condCover (randomEdges (unifW n) h0 h1 T) hc) σ τ := by
    intro τ
    rw [hform τ, hcov]
    refine div_le_div_of_nonneg_right ?_ hc'.le
    exact RandomSchedule.mean_mono _ fun S => good_mul_le ε S (hKn _ _ _)
  -- detailed balance
  have pD : ∀ τ, parity σ = parity τ → (randomEdges (unifW n) h0 h1 T).mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.map toGate) σ τ) / covP (n := n) T univ =
        sectorWeight (q : ℝ) τ * ((randomEdges (unifW n) h0 h1 T).mean
          (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) τ σ) /
            (covP (n := n) T univ * sectorWeight (q : ℝ) σ)) := by
    intro τ hp
    have e1 : sectorWeight (q : ℝ) σ * (randomEdges (unifW n) h0 h1 T).mean
        (fun S => good ε univ S * schedKernel (q : ℝ) (S.map toGate) σ τ) =
          sectorWeight (q : ℝ) τ * (randomEdges (unifW n) h0 h1 T).mean
            fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) τ σ := by
      refine (RandomSchedule.mean_const_mul _ _ _).symm.trans
        (Eq.trans ?_ (RandomSchedule.mean_const_mul _ _ _))
      refine congrArg (randomEdges (unifW n) h0 h1 T).mean (funext fun S => ?_)
      linear_combination good ε univ S * sectorWeight_balance (q : ℝ) S hp
    rw [mul_div_assoc', div_eq_div_iff hc'.ne' (mul_pos hc' hs).ne', ← e1]
    ring
  -- the masses
  have mA : 1 - ξ ≤ ∑ τ, (randomEdges (unifW n) h0 h1 T).mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) σ τ) / covP (n := n) T univ := by
    rw [← sum_div, sum_mean_good _ hQ1 (good ε univ) (fun S => S.reverse.map toGate) σ]
    exact hmass
  have mB : 1 - ξ ≤ ∑ τ, (randomEdges (unifW n) h0 h1 T).mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.map toGate) σ τ) / covP (n := n) T univ := by
    rw [← sum_div, sum_mean_good _ hQ1 (good ε univ) (fun S => S.map toGate) σ]
    exact hmass
  -- the return probability
  have mAB : ∑ τ, (randomEdges (unifW n) h0 h1 T).mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) σ τ) / covP (n := n) T univ *
        ((randomEdges (unifW n) h0 h1 T).mean
          (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) τ σ) /
            (covP (n := n) T univ * sectorWeight (q : ℝ) σ)) ≤ 1 + δ₁ := by
    simp only [div_mul_div_comm]
    rw [← sum_div, div_le_iff₀ (mul_pos hc' (mul_pos hc' hs))]
    refine hret.trans (le_of_eq ?_)
    ring
  exact tv_of_halves hQ1 σ (fun τ => labelKernel q (condCover (randomEdges (unifW n) h0 h1 T) hc) σ τ)
    (fun τ => (randomEdges (unifW n) h0 h1 T).mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) σ τ) / covP (n := n) T univ)
    (fun τ => (randomEdges (unifW n) h0 h1 T).mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.map toGate) σ τ) / covP (n := n) T univ)
    (fun τ => (randomEdges (unifW n) h0 h1 T).mean
      (fun S => good ε univ S * schedKernel (q : ℝ) (S.reverse.map toGate) τ σ) /
        (covP (n := n) T univ * sectorWeight (q : ℝ) σ))
    hδ (fun τ hp => labelKernel_parity hq _ hp) (sum_labelKernel hq _ σ)
    (fun τ => div_nonneg (RandomSchedule.mean_nonneg _ fun S => mul_nonneg (good_nonneg ε S univ) (hKn _ _ _)) hc'.le)
    pA
    (fun τ => div_nonneg (RandomSchedule.mean_nonneg _ fun S => mul_nonneg (good_nonneg ε S univ) (hKn _ _ _)) hc'.le)
    pB pD mA mB mAB h

end Conditioned

end StrongDesign.WeakPairs.Cover

namespace StrongDesign.WeakPairs

open BlockEquilibration StrongKDesign

/-- **The label chain of a covering list**: at the gate count `pairCount q η n`, `T` random pairs conditioned to touch every
site bring the label chain within total variation distance `δ` of its limit, if the rate of the process on signed partitions
survives a rough law of the pairs. -/
theorem coverTV (h : RoughRate) : CoverTV := by
  intro q η δ hq hη hδ
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hδ2 : 0 < δ ^ 2 / 2 := by positivity
  have hδ8 : 0 < δ ^ 2 / 8 := by positivity
  obtain ⟨ε, hε0, hε5, N₁, hN₁⟩ := h q η (δ ^ 2 / 2) hQ hη hδ2
  obtain ⟨N₂, hN₂⟩ := Cover.exists_good_mass hQ hη hε0 hδ8
  refine ⟨max N₁ N₂, fun N T h0 h1 hN hT hc σ => ?_⟩
  obtain ⟨hn, hgood⟩ := hN₂ N T h0 h1 ((le_max_right _ _).trans hN) hT
  have main := Cover.rough_tv_le h0 h1 T hc hq hn hε0.le (hε5.trans (by norm_num)) hδ hgood
    (hN₁ N T ((le_max_left _ _).trans hN) hT) (le_of_eq (by ring) : δ ^ 2 / 2 + 4 * (δ ^ 2 / 8) ≤ δ ^ 2) σ
  refine ⟨main, ?_⟩
  rw [Cover.labelKernel_condCover_rev h0 h1 T hc q]
  exact main

end StrongDesign.WeakPairs

end
