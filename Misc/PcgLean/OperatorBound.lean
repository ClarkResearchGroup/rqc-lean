import Misc.PcgLean.ThmDefs
open Real
noncomputable section
namespace PCG

variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]

/-- Jensen for the absolute value: `|Σ w a|^p ≤ Σ w |a|^p` for a probability vector `w`, `p ≥ 1`. -/
lemma abs_sum_rpow_le {α : Type*} [Fintype α] {p : ℝ} (hp : 1 ≤ p) (w a : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    |∑ i, w i * a i| ^ p ≤ ∑ i, w i * |a i| ^ p := by
  have h1 : |∑ i, w i * a i| ≤ ∑ i, w i * |a i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [abs_mul, abs_of_nonneg (hw i)]
  have h2 := (convexOn_rpow hp).map_sum_le (t := Finset.univ) (w := w) (p := fun i => |a i|)
    (fun i _ => hw i) hw1 (fun i _ => Set.mem_Ici.mpr (abs_nonneg _))
  simp only [smul_eq_mul] at h2
  exact (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans h2

/-- `L^r` norm of a function pulled back along a wall map. -/
lemma lpN_comp {P : Ω → ℝ} {ρ : X → ℝ} {W : Ω → X} (hW : push W P = ρ) (r : ℝ) (f : X → ℝ) :
    lpN P r (fun ω => f (W ω)) = lpN ρ r f := by
  unfold lpN
  have := sum_push_mul W P (fun x => |f x| ^ r)
  rw [hW] at this
  rw [this]

/-- Conditional Jensen on the wall fibres: `‖E[h | W']‖_{L^p(ρ)} ≤ ‖h‖_{L^p(P)}`. -/
lemma lpN_cond_le {P : Ω → ℝ} {ρ : X → ℝ} {W' : Ω → X} (hPpos : ∀ ω, 0 < P ω)
    (hρ : ∀ x, 0 < ρ x) (hW' : push W' P = ρ) {p : ℝ} (hp : 1 ≤ p) (h : Ω → ℝ) :
    lpN ρ p (fun w => (∑ y, if W' y = w then P y * h y else 0) / ρ w) ≤ lpN P p h := by
  unfold lpN
  have hp0 : 0 ≤ 1 / p := by positivity
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun w _ =>
    mul_nonneg (hρ w).le (Real.rpow_nonneg (abs_nonneg _) _)) ?_ hp0
  -- pointwise Jensen
  have hpt : ∀ w, ρ w * |(∑ y, if W' y = w then P y * h y else 0) / ρ w| ^ p
      ≤ ∑ y, if W' y = w then P y * |h y| ^ p else 0 := by
    intro w
    have hρw := hρ w
    set lam : Ω → ℝ := fun y => (if W' y = w then P y else 0) / ρ w with hlam
    have hlam0 : ∀ y, 0 ≤ lam y := fun y => by
      simp only [hlam]; split_ifs
      · exact div_nonneg (hPpos y).le hρw.le
      · simp
    have hlam1 : ∑ y, lam y = 1 := by
      simp only [hlam]
      rw [← Finset.sum_div]
      have : ∑ y, (if W' y = w then P y else 0) = ρ w := by
        rw [← hW']; rfl
      rw [this, div_self hρw.ne']
    have hJ := abs_sum_rpow_le hp lam h hlam0 hlam1
    have e1 : (∑ y, if W' y = w then P y * h y else 0) / ρ w = ∑ y, lam y * h y := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hlam]; split_ifs <;> simp [div_mul_eq_mul_div]
    have e2 : ρ w * ∑ y, lam y * |h y| ^ p = ∑ y, if W' y = w then P y * |h y| ^ p else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hlam]; split_ifs
      · field_simp
      · simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left hJ hρw.le
  calc ∑ w, ρ w * |(∑ y, if W' y = w then P y * h y else 0) / ρ w| ^ p
      ≤ ∑ w, ∑ y, if W' y = w then P y * |h y| ^ p else 0 :=
        Finset.sum_le_sum fun w _ => hpt w
    _ = ∑ y, P y * |h y| ^ p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp

theorem bT {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
    {P : Ω → ℝ} {ρ : X → ℝ} {W W' : Ω → X} (hS : WallSetup P ρ W W')
    {p K : ℝ} (hp : 1 ≤ p)
    (hT : ∀ g : X → ℝ, lpN ρ 2 (Top P ρ W W' g) ≤ K * lpN ρ p g)
    (h : Ω → ℝ) :
    lpN P 2 (condE P W (condE P W' h)) ≤ K * lpN P p h := by
  -- K ≥ 0
  have hK : 0 ≤ K := by
    have h1 := hT (fun _ => 1)
    have e : Top P ρ W W' (fun _ => 1) = fun _ => 1 := by
      funext x
      unfold Top
      have : (∑ ω, if W ω = x then P ω * (1:ℝ) else 0) = ρ x := by
        rw [← hS.pushW]; unfold push; simp
      rw [this, div_self (hS.ρpos x).ne']
    have hρl : IsLaw ρ := hS.pushW ▸ isLaw_push W hS.law
    have e1 : ∀ r : ℝ, lpN ρ r (fun _ : X => (1:ℝ)) = 1 := by
      intro r; unfold lpN; simp [hρl.2]
    rw [e, e1, e1] at h1
    linarith
  set g : X → ℝ := fun w => (∑ y, if W' y = w then P y * h y else 0) / ρ w with hg
  have s1 : condE P W' h = fun ω => g (W' ω) := by
    funext ω
    unfold condE
    rw [hS.pushW']
  have s2 : condE P W (fun ω => g (W' ω)) = fun ω => Top P ρ W W' g (W ω) := by
    funext ω
    unfold condE Top
    rw [hS.pushW]
  rw [s1, s2, lpN_comp hS.pushW]
  calc lpN ρ 2 (Top P ρ W W' g) ≤ K * lpN ρ p g := hT g
    _ ≤ K * lpN P p h := mul_le_mul_of_nonneg_left
        (lpN_cond_le hS.pos hS.ρpos hS.pushW' hp h) hK

end PCG
