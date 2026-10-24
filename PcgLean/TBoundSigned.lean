import PcgLean.ThmDefs
open Real
noncomputable section
namespace PCG

set_option linter.unusedSectionVars false

variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]

/-- Weights can be absorbed: `lpN ρ p h = (Σ |ρ^{1/p} h|^p)^{1/p}` for `ρ > 0`, `p > 0`. -/
lemma lpN_eq_abs {ρ : X → ℝ} (hρ : ∀ x, 0 < ρ x) {p : ℝ} (hp : 0 < p) (h : X → ℝ) :
    lpN ρ p h = (∑ x, |ρ x ^ (1 / p) * h x| ^ p) ^ (1 / p) := by
  unfold lpN
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos (Real.rpow_pos_of_pos (hρ x) _),
    ← Real.rpow_mul (hρ x).le, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Minkowski for `lpN`. -/
lemma lpN_add_le {ρ : X → ℝ} (hρ : ∀ x, 0 < ρ x) {p : ℝ} (hp : 1 ≤ p) (f g : X → ℝ) :
    lpN ρ p (fun x => f x + g x) ≤ lpN ρ p f + lpN ρ p g := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  rw [lpN_eq_abs hρ hp0, lpN_eq_abs hρ hp0 f, lpN_eq_abs hρ hp0 g]
  have := Real.Lp_add_le Finset.univ (fun x => ρ x ^ (1 / p) * f x) (fun x => ρ x ^ (1 / p) * g x) hp
  simpa only [mul_add] using this

/-- `lpN` of a nonnegative constant. -/
lemma lpN_const {ρ : X → ℝ} (hρ : IsLaw ρ) {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) :
    lpN ρ p (fun _ => c) = c := by
  unfold lpN
  rw [← Finset.sum_mul, hρ.2, one_mul, abs_of_nonneg hc, ← Real.rpow_mul hc, mul_one_div_cancel hp.ne',
    Real.rpow_one]

/-- Monotonicity of `lpN` in `|·|`. -/
lemma lpN_mono {ρ : X → ℝ} (hρ : ∀ x, 0 < ρ x) {p : ℝ} (hp : 0 < p) {u v : X → ℝ}
    (h : ∀ x, |u x| ≤ |v x|) : lpN ρ p u ≤ lpN ρ p v := by
  unfold lpN
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => mul_nonneg (hρ x).le
    (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (h x) hp.le) (hρ x).le

/-- `lpN = lpNorm` for positive functions. -/
lemma lpN_eq_lpNorm {ρ : X → ℝ} {p : ℝ} {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    lpN ρ p f = lpNorm ρ p f := by
  unfold lpN lpNorm
  simp only [abs_of_pos (hf _)]

/-- `lpNorm` of the constant `1`. -/
lemma lpNorm_one {ρ : X → ℝ} (hρ : IsLaw ρ) (p : ℝ) : lpNorm ρ p (fun _ => 1) = 1 := by
  unfold lpNorm
  simp [hρ.2]

/-- Pointwise triangle inequality for `Top`. -/
lemma abs_Top_le {P : Ω → ℝ} {ρ : X → ℝ} {W W' : Ω → X} (hS : WallSetup P ρ W W')
    (g : X → ℝ) (x : X) : |Top P ρ W W' g x| ≤ Top P ρ W W' (fun y => |g y|) x := by
  unfold Top
  have hρx := hS.ρpos x
  rw [abs_div, abs_of_pos hρx]
  refine div_le_div_of_nonneg_right ?_ hρx.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  split_ifs
  · rw [abs_mul, abs_of_pos (hS.pos ω)]
  · simp

/-- `Top (g + ε) = Top g + ε`. -/
lemma Top_add_const {P : Ω → ℝ} {ρ : X → ℝ} {W W' : Ω → X} (hS : WallSetup P ρ W W')
    (g : X → ℝ) (ε : ℝ) (x : X) :
    Top P ρ W W' (fun y => g y + ε) x = Top P ρ W W' g x + ε := by
  unfold Top
  have hρx := hS.ρpos x
  have h1 : (∑ ω, if W ω = x then P ω * ε else 0) = ρ x * ε := by
    have := congrFun hS.pushW x
    unfold push at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  have h2 : (∑ ω, if W ω = x then P ω * (g (W' ω) + ε) else 0)
      = (∑ ω, if W ω = x then P ω * g (W' ω) else 0) + ∑ ω, if W ω = x then P ω * ε else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp [mul_add]
  rw [h2, h1]
  field_simp

theorem T_bound_all {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
    {P : Ω → ℝ} {ρ : X → ℝ} {W W' : Ω → X} (hS : WallSetup P ρ W W')
    {p K : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (h2f : ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
      ∑ ω, P ω * f (W ω) * g (W' ω) ≤ K * lpNorm ρ p f * lpNorm ρ p g)
    (g : X → ℝ) :
    lpN ρ 2 (Top P ρ W W' g) ≤ K * lpN ρ p g := by
  have hρlaw : IsLaw ρ := hS.pushW ▸ isLaw_push W hS.law
  have hp0 : 0 < p := lt_trans one_pos hp1
  -- K ≥ 1
  have hK : 1 ≤ K := by
    have := h2f (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
    rw [lpNorm_one hρlaw, mul_one, mul_one] at this
    simpa [hS.law.2] using this
  have hK0 : 0 ≤ K := by linarith
  -- main estimate with ε
  have key : ∀ ε : ℝ, 0 < ε → lpN ρ 2 (Top P ρ W W' g) ≤ K * lpN ρ p g + K * ε := by
    intro ε hε
    set G : X → ℝ := fun y => |g y| + ε with hG
    have hGpos : ∀ y, 0 < G y := fun y => by simp only [hG]; positivity
    have h1 := T_bound hS hp1 hp2 h2f G hGpos
    rw [← lpN_eq_lpNorm hGpos, ← lpN_eq_lpNorm (f := Top P ρ W W' G)] at h1
    swap
    · intro x
      rw [Top_add_const hS (fun y => |g y|) ε x]
      have := abs_Top_le hS g x
      have := abs_nonneg (Top P ρ W W' g x)
      linarith
    have h2 : lpN ρ 2 (Top P ρ W W' g) ≤ lpN ρ 2 (Top P ρ W W' G) := by
      refine lpN_mono hS.ρpos (by norm_num) fun x => ?_
      have e := Top_add_const hS (fun y => |g y|) ε x
      have a1 := abs_Top_le hS g x
      have a2 := abs_nonneg (Top P ρ W W' g x)
      have : Top P ρ W W' G x = Top P ρ W W' (fun y => |g y|) x + ε := e
      rw [abs_of_pos (by linarith : 0 < Top P ρ W W' G x)]
      linarith
    have h3 : lpN ρ p G ≤ lpN ρ p g + ε := by
      have := lpN_add_le hS.ρpos hp1.le (fun y => |g y|) (fun _ => ε)
      rw [lpN_const hρlaw hp0 hε.le] at this
      have e : lpN ρ p (fun y => |g y|) = lpN ρ p g := by
        unfold lpN; simp only [abs_abs]
      rw [e] at this
      exact this
    calc lpN ρ 2 (Top P ρ W W' g) ≤ K * lpN ρ p G := h2.trans h1
      _ ≤ K * (lpN ρ p g + ε) := mul_le_mul_of_nonneg_left h3 hK0
      _ = _ := by ring
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hK1 : 0 < K + 1 := by linarith
  have := key (δ / (K + 1)) (by positivity)
  refine this.trans ?_
  have : K * (δ / (K + 1)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hK1]; nlinarith
  linarith

end PCG
