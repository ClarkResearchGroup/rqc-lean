import Misc.PcgLean.ThmDefs
import Misc.PcgLean.RingSetup
open Real
noncomputable section
namespace PCG

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Generic

variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]

/-- `condE P W h ω` as a ratio of pushforwards. -/
lemma condE_eq (P : Ω → ℝ) (W : Ω → X) (h : Ω → ℝ) (ω : Ω) :
    condE P W h ω = push W (fun y => P y * h y) (W ω) / push W P (W ω) := rfl

/-- `condE P W h` is a function of `W ω`. -/
lemma condE_eq_comp (P : Ω → ℝ) (W : Ω → X) (h : Ω → ℝ) :
    ∃ G : X → ℝ, ∀ ω, condE P W h ω = G (W ω) :=
  ⟨fun y => push W (fun y => P y * h y) y / push W P y, fun ω => rfl⟩

/-- (G1) Idempotence of conditional expectation. -/
theorem condE_idem (P : Ω → ℝ) (W : Ω → X) (hP : ∀ ω, 0 < P ω) (h : Ω → ℝ) :
    condE P W (condE P W h) = condE P W h := by
  obtain ⟨G, hG⟩ := condE_eq_comp P W h
  funext ω
  have hpos : 0 < push W P (W ω) :=
    lt_of_lt_of_le (hP ω) (le_push_apply W (fun y => (hP y).le) ω)
  have key : push W (fun y => P y * condE P W h y) (W ω) = G (W ω) * push W P (W ω) := by
    unfold push
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs with hy
    · show P y * condE P W h y = _
      rw [hG y, hy]; ring
    · simp
  rw [condE_eq, key, hG ω]
  field_simp

/-- (G2) `L²(P)` contraction of conditional expectation. -/
theorem condE_l2 (P : Ω → ℝ) (W : Ω → X) (hP : ∀ ω, 0 ≤ P ω) (h : Ω → ℝ) :
    lpN P 2 (condE P W h) ≤ lpN P 2 h := by
  have e1 : ∀ g : Ω → ℝ, ∑ ω, P ω * |g ω| ^ (2:ℝ) = ∑ ω, P ω * g ω ^ 2 := by
    intro g
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Real.rpow_two, sq_abs]
  unfold lpN
  rw [e1, e1]
  apply Real.rpow_le_rpow
  · exact Finset.sum_nonneg (fun ω _ => mul_nonneg (hP ω) (sq_nonneg _))
  · set S := push W (fun y => P y * h y) with hS
    set ρ := push W P with hρ
    set G : X → ℝ := fun y => S y / ρ y with hGdef
    have hc : ∀ ω, condE P W h ω = G (W ω) := fun ω => rfl
    have o1 : ∑ ω, P ω * h ω * G (W ω) = ∑ y, S y * G y :=
      (sum_push_mul W (fun ω => P ω * h ω) G).symm
    have o2 : ∑ ω, P ω * G (W ω) ^ 2 = ∑ y, ρ y * G y ^ 2 :=
      (sum_push_mul W P (fun y => G y ^ 2)).symm
    have o3 : ∀ y, ρ y * G y ^ 2 = S y * G y := by
      intro y
      rw [hGdef]
      simp only
      rcases eq_or_ne (ρ y) 0 with h0 | h0
      · rw [h0]; simp
      · field_simp
    have o4 : ∑ ω, P ω * G (W ω) ^ 2 = ∑ ω, P ω * h ω * G (W ω) := by
      rw [o2, o1]
      exact Finset.sum_congr rfl (fun y _ => o3 y)
    have hnn : 0 ≤ ∑ ω, P ω * (h ω - G (W ω)) ^ 2 :=
      Finset.sum_nonneg (fun ω _ => mul_nonneg (hP ω) (sq_nonneg _))
    have ex : ∑ ω, P ω * (h ω - G (W ω)) ^ 2
        = ∑ ω, P ω * h ω ^ 2 - 2 * ∑ ω, P ω * h ω * G (W ω) + ∑ ω, P ω * G (W ω) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun ω _ => by ring)
    simp only [hc]
    linarith
  · norm_num

end Generic

section Compare

/-- (G3) Norm comparison on a finite space with all atoms `≥ m`. -/
theorem lpN_two_le {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsLaw μ) {m : ℝ} (hm : 0 < m)
    (hmu : ∀ x, m ≤ μ x) {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (h : α → ℝ) :
    lpN μ 2 h ≤ m ^ (-(2 - p) / (2 * p)) * lpN μ p h := by
  set S := ∑ x, μ x * |h x| ^ p with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (Real.rpow_nonneg (abs_nonneg _) _))
  set a : ℝ := (2 - p) / p with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hp0.le
  have hpa : p * a = 2 - p := by rw [ha]; field_simp
  have hbound : ∀ x, |h x| ^ p ≤ S / m := by
    intro x
    rw [le_div_iff₀ hm]
    calc |h x| ^ p * m ≤ |h x| ^ p * μ x :=
          mul_le_mul_of_nonneg_left (hmu x) (Real.rpow_nonneg (abs_nonneg _) _)
      _ = μ x * |h x| ^ p := mul_comm _ _
      _ ≤ S := Finset.single_le_sum (f := fun x => μ x * |h x| ^ p)
            (fun x _ => mul_nonneg (hμ.1 x) (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ x)
  have hpt : ∀ x, |h x| ^ (2:ℝ) ≤ (S / m) ^ a * |h x| ^ p := by
    intro x
    rcases (abs_nonneg (h x)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num)]
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg hS0 hm.le) _) (Real.rpow_nonneg le_rfl _)
    · have e : |h x| ^ (2:ℝ) = |h x| ^ (p * a) * |h x| ^ p := by
        rw [← Real.rpow_add h0, hpa]; congr 1; ring
      rw [e, Real.rpow_mul h0.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (hbound x) ha0)
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hT : ∑ x, μ x * |h x| ^ (2:ℝ) ≤ (S / m) ^ a * S := by
    calc ∑ x, μ x * |h x| ^ (2:ℝ) ≤ ∑ x, (S / m) ^ a * (μ x * |h x| ^ p) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          calc μ x * |h x| ^ (2:ℝ) ≤ μ x * ((S / m) ^ a * |h x| ^ p) :=
                mul_le_mul_of_nonneg_left (hpt x) (hμ.1 x)
            _ = _ := by ring
      _ = (S / m) ^ a * S := by rw [← Finset.mul_sum]
  unfold lpN
  rw [← hS]
  have hT0 : 0 ≤ ∑ x, μ x * |h x| ^ (2:ℝ) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (Real.rpow_nonneg (abs_nonneg _) _))
  calc (∑ x, μ x * |h x| ^ (2:ℝ)) ^ (1 / (2:ℝ)) ≤ ((S / m) ^ a * S) ^ (1 / (2:ℝ)) :=
        Real.rpow_le_rpow hT0 hT (by norm_num)
    _ = m ^ (-(2 - p) / (2 * p)) * S ^ (1 / p) := by
        have hSm : 0 ≤ S / m := div_nonneg hS0 hm.le
        rw [Real.mul_rpow (Real.rpow_nonneg hSm _) hS0, ← Real.rpow_mul hSm,
          Real.div_rpow hS0 hm.le]
        have e1 : a * (1 / 2) = (2 - p) / (2 * p) := by rw [ha]; field_simp
        have e2 : -(2 - p) / (2 * p) = -((2 - p) / (2 * p)) := by ring
        rw [e1, e2, Real.rpow_neg hm.le]
        have e3 : (2 - p) / (2 * p) + 1 / 2 = 1 / p := by field_simp; ring
        have : S ^ (1 / p) = S ^ ((2 - p) / (2 * p)) * S ^ (1 / (2:ℝ)) := by
          rw [← Real.rpow_add' hS0 (by rw [e3]; positivity), e3]
        rw [this]
        field_simp

end Compare

section Ring1

lemma bern_ge {q : ℝ} (b : Bool) : min (xs q) (1 - xs q) ≤ bern (xs q) b := by
  cases b
  · simp [bern]
  · simp [bern]

lemma piRing_ge {q : ℝ} (hq : 2 ≤ q) (x : Cfg 1) :
    min (xs q) (1 - xs q) ^ 2 ≤ piRing q 1 x := by
  have h0 : 0 < min (xs q) (1 - xs q) :=
    lt_min (xs_pos hq) (by linarith [xs_lt_one hq])
  unfold piRing
  rw [Fin.prod_univ_two]
  rw [sq]
  exact mul_le_mul (bern_ge _) (bern_ge _) h0.le (bern_nonneg (xs_pos hq).le (xs_lt_one hq).le _)

lemma wallW'_eq_wallW (x : Cfg 1) : wallW' x = wallW x := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp only [wallW, wallW']
  rw [Bool.xor_comm]
  rfl

/-- Base case `k = 1`. -/
theorem base_case {q : ℝ} (hq : 2 ≤ q) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (h : Cfg 1 → ℝ) :
    lpN (piRing q 1) 2 (Aop q 1 h)
      ≤ min (xs q) (1 - xs q) ^ (-(2 - p) / p) * lpN (piRing q 1) p h := by
  have hS := ring_setup' hq (k := 1)
  have hw : (wallW' : Cfg 1 → Fin 1 → Bool) = wallW := funext wallW'_eq_wallW
  have hA : Aop q 1 h = condE (piRing q 1) wallW h := by
    unfold Aop
    rw [hw]
    exact condE_idem _ _ hS.pos h
  rw [hA]
  have hm : 0 < min (xs q) (1 - xs q) :=
    lt_min (xs_pos hq) (by linarith [xs_lt_one hq])
  have hm2 : 0 < min (xs q) (1 - xs q) ^ 2 := by positivity
  have hG3 := lpN_two_le hS.law hm2 (piRing_ge hq) (by linarith : 0 < p) hp2 h
  have e : (min (xs q) (1 - xs q) ^ 2) ^ (-(2 - p) / (2 * p))
      = min (xs q) (1 - xs q) ^ (-(2 - p) / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    congr 1
    push_cast
    field_simp
  rw [e] at hG3
  exact le_trans (condE_l2 _ _ (fun x => (hS.pos x).le) h) hG3

end Ring1

end PCG
