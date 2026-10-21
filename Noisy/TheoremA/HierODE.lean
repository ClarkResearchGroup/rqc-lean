import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Noisy.TheoremA.Statement

/-!
# Noisy/TheoremA/HierODE: the continuous-time hierarchy (`moment_theorem.tex`, Lemma 9(1)–(3))

The hierarchy `ṁ_n = v 𝖠_n(m) + γ 𝖡_n(m)`, `m_0 = m_1 ≡ 1`, `m_n(0) = 1`, in the form `IsHier v γ m` of
`Noisy/TheoremA/Statement.lean` (`HasDerivWithinAt` on `Ici 0`). Every statement about a solution is for an arbitrary
`m` with `IsHier v γ m`; existence is proved separately.

* `hierSol v γ`: explicit solution by strong recursion on `n` and variation of constants
  `m_n(s) = e^{-γ n s} (1 + ∫_0^s e^{γ n r} F_n(r) dr)`, `F_n = γ n m_{n-1} + v 𝖠_n(m_{<n})`;
  `hasDerivAt_hierSol` (it solves the ODE on all of `ℝ`), `isHier_hierSol`, **`hierExists : HierExists`**;
* `IsHier.unique`, `IsHier.eq_hierSol`: two solutions with the same `(v, γ)` agree on `[0, ∞)`;
* `IsHier.scale`, `IsHier.eq_scale`, `hier_family_eq`: time scaling, `m_k(v t, γ t) = m^{(v,γ)}_k(t)`;
* **Lemma 9(1)** `IsHier.one_le`, `IsHier.le_succ` (`v, γ ≥ 0`): `1 ≤ m_n`, `m_n ≤ m_{n+1}` on `[0, ∞)`;
* `IsHier.le_of_super`: comparison with a supersolution `S` (`S'_n ≥ -γ n S_n + γ n S_{n-1} + v 𝖠_n(S)`);
* **Lemma 9(2)** `IsHier.le_exp`, `IsHier.le_four_exp`: `m_n(s) ≤ Cat_{n-1} e^{n v s} ≤ 4^{n-1} e^{n T}` (`v s ≤ T`);
* **Lemma 9(3)** `IsHier.le_stat`: `m_n(s) ≤ (1 + 1/θ₀)^{n-1} Cat_{n-1}` for all `s ≥ 0` when `θ₀ v ≤ 2γ`
  (`statSup` of `Hierarchy.lean`).
-/

open Finset Set

noncomputable section

namespace NoisyA

/-! ## Elementary calculus lemmas -/

/-- if `u' ≥ -a u` on `[0, ∞)` (right derivative at `0`) and `u 0 ≥ 0`, then `u ≥ 0` on `[0, ∞)` -/
theorem nonneg_of_linear_ineq {u u' : ℝ → ℝ} (a : ℝ)
    (hu : ∀ s, 0 ≤ s → HasDerivWithinAt u (u' s) (Ici 0) s)
    (hineq : ∀ s, 0 ≤ s → -a * u s ≤ u' s) (h0 : 0 ≤ u 0) : ∀ s, 0 ≤ s → 0 ≤ u s := by
  have hexp : ∀ s : ℝ, HasDerivAt (fun x => Real.exp (a * x)) (Real.exp (a * s) * a) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul a).exp
  have he : ∀ s, 0 ≤ s → HasDerivWithinAt (fun x => Real.exp (a * x) * u x)
      (Real.exp (a * s) * a * u s + Real.exp (a * s) * u' s) (Ici 0) s := fun s hs =>
    ((hexp s).hasDerivWithinAt).mul (hu s hs)
  have hcont : ContinuousOn (fun x => Real.exp (a * x) * u x) (Ici 0) := fun s hs =>
    (he s hs).continuousWithinAt
  have hmono : MonotoneOn (fun x => Real.exp (a * x) * u x) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
      (f' := fun s => Real.exp (a * s) * a * u s + Real.exp (a * s) * u' s) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs ⊢
      exact ((he s (le_of_lt hs)).hasDerivAt (Ici_mem_nhds hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have := hineq s (le_of_lt hs)
      have hpos := Real.exp_pos (a * s)
      nlinarith
  intro s hs
  have h1 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
  simp only [mul_zero, Real.exp_zero, one_mul] at h1
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 (le_trans h0 h1)

/-- derivative of the variation-of-constants formula -/
theorem hasDerivAt_varConst (c : ℝ) {F : ℝ → ℝ} (hF : Continuous F) (s : ℝ) :
    HasDerivAt (fun x => Real.exp (-c * x) * (1 + ∫ r in (0 : ℝ)..x, Real.exp (c * r) * F r))
      (-c * (Real.exp (-c * s) * (1 + ∫ r in (0 : ℝ)..s, Real.exp (c * r) * F r)) + F s) s := by
  have hf : Continuous fun r => Real.exp (c * r) * F r := by fun_prop
  have h1 : HasDerivAt (fun x => Real.exp (-c * x)) (Real.exp (-c * s) * (-c)) s := by
    simpa using ((hasDerivAt_id s).const_mul (-c)).exp
  have h2 : HasDerivAt (fun x => 1 + ∫ r in (0 : ℝ)..x, Real.exp (c * r) * F r)
      (Real.exp (c * s) * F s) s :=
    ((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt)).const_add 1
  convert h1.mul h2 using 1
  have : Real.exp (-c * s) * (Real.exp (c * s) * F s) = F s := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [this]; ring

/-! ## `𝖠_n` depends only on `m_1, …, m_{n-1}` -/

theorem hA_congr {m m' : ℕ → ℝ} {n : ℕ} (h : ∀ j, 1 ≤ j → j < n → m j = m' j) : hA m n = hA m' n := by
  unfold hA
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h (i + 1) (by omega) (by omega), h (n - 1 - i) (by omega) (by omega)]

theorem continuous_hA {X : Type*} [TopologicalSpace X] {g : ℕ → X → ℝ} (hg : ∀ j, Continuous (g j))
    (n : ℕ) : Continuous (fun x => hA (fun j => g j x) n) := by
  unfold hA
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hg _).mul (hg _))

theorem hB_succ (m : ℕ → ℝ) (n : ℕ) : hB m (n + 1) = -((n : ℝ) + 1) * (m (n + 1) - m n) := by
  simp [hB]

/-! ## Existence: variation of constants, strong recursion on `n` -/

/-- the vector field `F_n(m) = γ n m_{n-1} + v 𝖠_n(m)` of the triangular system
`ṁ_n = -γ n m_n + F_n(m_{<n})` -/
def hierF (v γ : ℝ) (n : ℕ) (m : ℕ → ℝ) : ℝ := γ * n * m (n - 1) + v * hA m n

/-- the explicit solution of the hierarchy with rates `(v, γ)` (defined on all of `ℝ`) -/
def hierSol (v γ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun _ => 1
  | (n + 2) => fun s => Real.exp (-(γ * ((n + 2 : ℕ) : ℝ)) * s) *
      (1 + ∫ r in (0 : ℝ)..s, Real.exp (γ * ((n + 2 : ℕ) : ℝ) * r) *
        hierF v γ (n + 2) (fun j => if _h : j < n + 2 then hierSol v γ j r else 0))
termination_by n => n

theorem hierSol_zero (v γ : ℝ) (s : ℝ) : hierSol v γ 0 s = 1 := by rw [hierSol]
theorem hierSol_one (v γ : ℝ) (s : ℝ) : hierSol v γ 1 s = 1 := by rw [hierSol]
theorem hierSol_add_two (v γ : ℝ) (n : ℕ) (s : ℝ) : hierSol v γ (n + 2) s =
    Real.exp (-(γ * ((n + 2 : ℕ) : ℝ)) * s) *
      (1 + ∫ r in (0 : ℝ)..s, Real.exp (γ * ((n + 2 : ℕ) : ℝ) * r) *
        hierF v γ (n + 2) (fun j => if _h : j < n + 2 then hierSol v γ j r else 0)) := by
  rw [hierSol]

/-- the cutoff family `j ↦ if j < n then sol j r else 0` gives the same vector field -/
theorem hierSol_cutoff_eq (v γ : ℝ) (n : ℕ) (r : ℝ) :
    hierF v γ (n + 2) (fun j => if _h : j < n + 2 then hierSol v γ j r else 0)
      = hierF v γ (n + 2) (fun j => hierSol v γ j r) := by
  unfold hierF
  have h1 : (if _h : n + 2 - 1 < n + 2 then hierSol v γ (n + 2 - 1) r else 0)
      = hierSol v γ (n + 2 - 1) r := by simp
  have h2 : hA (fun j => if _h : j < n + 2 then hierSol v γ j r else 0) (n + 2)
      = hA (fun j => hierSol v γ j r) (n + 2) :=
    hA_congr fun j hj1 hj2 => by simp [hj2]
  simp only []
  rw [h1, h2]

/-- **The explicit solution solves the ODE on all of `ℝ`.** -/
theorem hasDerivAt_hierSol (v γ : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (hierSol v γ n)
      (v * hA (fun j => hierSol v γ j s) n + γ * hB (fun j => hierSol v γ j s) n) s := by
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    match n with
    | 0 =>
      have : hierSol v γ 0 = fun _ => 1 := funext (hierSol_zero v γ)
      rw [this]
      simpa [hA_zero, hB_zero] using hasDerivAt_const s (1 : ℝ)
    | 1 =>
      have : hierSol v γ 1 = fun _ => 1 := funext (hierSol_one v γ)
      rw [this]
      simpa [hA_one, hB, hierSol_one, hierSol_zero] using hasDerivAt_const s (1 : ℝ)
    | n + 2 =>
      have hcont : ∀ j, j < n + 2 → Continuous (hierSol v γ j) := fun j hj =>
        continuous_iff_continuousAt.2 fun s => (ih j hj s).continuousAt
      set g : ℕ → ℝ → ℝ := fun j r => if _h : j < n + 2 then hierSol v γ j r else 0 with hg
      have hgc : ∀ j, Continuous (g j) := fun j => by
        by_cases hj : j < n + 2
        · simp only [hg, hj, dite_true]; exact hcont j hj
        · simp only [hg, hj, dite_false]; exact continuous_const
      have hFc : Continuous fun r => hierF v γ (n + 2) (fun j => g j r) := by
        unfold hierF
        exact (continuous_const.mul (hgc _)).add (continuous_const.mul (continuous_hA hgc _))
      have key := hasDerivAt_varConst (γ * ((n + 2 : ℕ) : ℝ)) hFc s
      have heq : hierSol v γ (n + 2) = fun x => Real.exp (-(γ * ((n + 2 : ℕ) : ℝ)) * x) *
          (1 + ∫ r in (0 : ℝ)..x, Real.exp (γ * ((n + 2 : ℕ) : ℝ) * r) *
            hierF v γ (n + 2) (fun j => g j r)) := funext fun x => hierSol_add_two v γ n x
      rw [heq]
      convert key using 1
      have e1 : hierSol v γ (n + 2) s = Real.exp (-(γ * ((n + 2 : ℕ) : ℝ)) * s) *
          (1 + ∫ r in (0 : ℝ)..s, Real.exp (γ * ((n + 2 : ℕ) : ℝ) * r) *
            hierF v γ (n + 2) (fun j => g j r)) := hierSol_add_two v γ n s
      have e2 : hierF v γ (n + 2) (fun j => g j s) = hierF v γ (n + 2) (fun j => hierSol v γ j s) :=
        hierSol_cutoff_eq v γ n s
      rw [hB_succ, ← e1, e2]
      have h3 : n + 2 - 1 = n + 1 := rfl
      have h4 : n + 1 + 1 = n + 2 := rfl
      simp only [hierF, h3, h4]
      push_cast
      ring

/-- the explicit solution is a solution -/
theorem isHier_hierSol (v γ : ℝ) : IsHier v γ (hierSol v γ) := by
  refine ⟨?_, fun s => hierSol_zero v γ s, fun s => hierSol_one v γ s,
    fun n s _ => (hasDerivAt_hierSol v γ n s).hasDerivWithinAt⟩
  intro n
  match n with
  | 0 => exact hierSol_zero v γ 0
  | 1 => exact hierSol_one v γ 0
  | n + 2 => simp [hierSol_add_two]

/-- **Existence** (`HierExists` of `Statement.lean`, exactly as stated there). -/
theorem hierExists : HierExists := ⟨fun τ l => hierSol τ l, fun τ l _ _ => isHier_hierSol τ l⟩

/-! ## Uniqueness and scaling -/

section IsHierLemmas

variable {v γ : ℝ} {m m' : ℕ → ℝ → ℝ}

/-- **Uniqueness**: two solutions with the same rates agree on `[0, ∞)`. -/
theorem IsHier.unique (hm : IsHier v γ m) (hm' : IsHier v γ m') :
    ∀ n s, 0 ≤ s → m n s = m' n s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro s _; rw [hm.2.1, hm'.2.1]
    | 1 => intro s _; rw [hm.2.2.1, hm'.2.2.1]
    | k + 2 =>
      intro s hs
      set c : ℝ := γ * ((k + 2 : ℕ) : ℝ) with hc
      set d : ℝ → ℝ := fun x => Real.exp (c * x) * (m (k + 2) x - m' (k + 2) x) with hd
      have hder : ∀ x ∈ Ico (0 : ℝ) s, HasDerivWithinAt d 0 (Ici x) x := by
        intro x hx
        have hx0 : 0 ≤ x := hx.1
        have h1 := (hm.2.2.2 (k + 2) x hx0).mono (Set.Ici_subset_Ici.2 hx0)
        have h2 := (hm'.2.2.2 (k + 2) x hx0).mono (Set.Ici_subset_Ici.2 hx0)
        have hexp : HasDerivAt (fun y => Real.exp (c * y)) (Real.exp (c * x) * c) x := by
          simpa using ((hasDerivAt_id x).const_mul c).exp
        have h3 := (hexp.hasDerivWithinAt (s := Ici x)).mul (h1.sub h2)
        refine (h3 : HasDerivWithinAt d _ (Ici x) x).congr_deriv ?_
        have hA' : hA (fun j => m j x) (k + 2) = hA (fun j => m' j x) (k + 2) :=
          hA_congr fun j _ hj => ih j hj x hx0
        have hlow : m (k + 1) x = m' (k + 1) x := ih (k + 1) (by omega) x hx0
        have hB1 : hB (fun j => m j x) (k + 2) = -((k : ℝ) + 2) * (m (k + 2) x - m (k + 1) x) := by
          rw [hB_succ]; push_cast; ring
        have hB2 : hB (fun j => m' j x) (k + 2) = -((k : ℝ) + 2) * (m' (k + 2) x - m' (k + 1) x) := by
          rw [hB_succ]; push_cast; ring
        simp only [Pi.sub_apply]
        rw [hB1, hB2, hA', hlow, hc]
        push_cast
        ring
      have hcont : ContinuousOn d (Icc 0 s) := by
        intro x hx
        have hexp : ContinuousAt (fun y => Real.exp (c * y)) x := by fun_prop
        exact ((hexp.continuousWithinAt).mul
          ((((hm.2.2.2 (k + 2) x hx.1).continuousWithinAt).mono (Set.Icc_subset_Ici_self)).sub
            (((hm'.2.2.2 (k + 2) x hx.1).continuousWithinAt).mono (Set.Icc_subset_Ici_self))))
      have := constant_of_has_deriv_right_zero hcont hder s ⟨hs, le_rfl⟩
      simp only [hd, mul_zero, Real.exp_zero, hm.1, hm'.1, sub_self, mul_zero] at this
      have h0 := Real.exp_pos (c * s)
      have : m (k + 2) s - m' (k + 2) s = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h h0.ne'
        · exact h
      linarith

/-- scaling of time: if `m` solves the hierarchy with rates `(v, γ)` and `c ≥ 0`, then `s ↦ m n (c s)`
solves it with rates `(c v, c γ)` -/
theorem IsHier.scale (hm : IsHier v γ m) {c : ℝ} (hc : 0 ≤ c) :
    IsHier (c * v) (c * γ) (fun n s => m n (c * s)) := by
  refine ⟨fun n => by simp [hm.1 n], fun s => hm.2.1 _, fun s => hm.2.2.1 _, fun n s hs => ?_⟩
  have h1 : HasDerivWithinAt (fun x : ℝ => c * x) c (Ici 0) s := by
    simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt
  have hmaps : MapsTo (fun x : ℝ => c * x) (Ici 0) (Ici 0) := fun x hx =>
    Set.mem_Ici.2 (mul_nonneg hc hx)
  have h2 := (hm.2.2.2 n (c * s) (mul_nonneg hc hs)).scomp s h1 hmaps
  refine (h2 : HasDerivWithinAt (fun x => m n (c * x)) _ (Ici 0) s).congr_deriv ?_
  simp only [smul_eq_mul]
  ring

/-- time-scaling identity: `m'_n(1) = m_n(c)` when `m'` solves the hierarchy with rates `(c v, c γ)`
and `m` with rates `(v, γ)` (`c ≥ 0`); i.e. `m_n(c v, c γ) = m_n(c; v, γ)` -/
theorem IsHier.eq_scale (hm : IsHier v γ m) {c : ℝ} (hc : 0 ≤ c) (hm' : IsHier (c * v) (c * γ) m')
    (n : ℕ) : m' n 1 = m n c := by
  have := (hm.scale hc).unique hm' n 1 zero_le_one
  simpa using this.symm

/-! ## Lemma 9(1): positivity and monotonicity in `n` -/

/-- **Lemma 9(1), positivity.** For `v, γ ≥ 0`, every solution satisfies `1 ≤ m_n(s)` for `s ≥ 0`. -/
theorem IsHier.one_le (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hm : IsHier v γ m) :
    ∀ n s, 0 ≤ s → 1 ≤ m n s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro s _; rw [hm.2.1]
    | 1 => intro s _; rw [hm.2.2.1]
    | k + 2 =>
      have hu : ∀ s, 0 ≤ s → HasDerivWithinAt (fun x => m (k + 2) x - 1)
          (v * hA (fun j => m j s) (k + 2) + γ * hB (fun j => m j s) (k + 2)) (Ici 0) s :=
        fun s hs => (hm.2.2.2 (k + 2) s hs).sub_const 1
      have := nonneg_of_linear_ineq (γ * ((k : ℝ) + 2)) hu ?_ (by simp [hm.1]) 
      · intro s hs; linarith [this s hs]
      · intro s hs
        have hA0 : 0 ≤ hA (fun j => m j s) (k + 2) :=
          hA_nonneg fun j hj1 hj2 => by linarith [ih j hj2 s hs]
        have hlow := ih (k + 1) (by omega) s hs
        have hB1 : hB (fun j => m j s) (k + 2) = -((k : ℝ) + 2) * (m (k + 2) s - m (k + 1) s) := by
          rw [hB_succ]; push_cast; ring
        rw [hB1]
        have h1 : 0 ≤ v * hA (fun j => m j s) (k + 2) := mul_nonneg hv hA0
        have h2 : 0 ≤ γ * ((k : ℝ) + 2) * (m (k + 1) s - 1) :=
          mul_nonneg (mul_nonneg hγ (by positivity)) (by linarith)
        nlinarith

/-- **Lemma 9(1), monotonicity.** For `v, γ ≥ 0`: `m_n(s) ≤ m_{n+1}(s)` for `s ≥ 0` (all `n`). -/
theorem IsHier.le_succ (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hm : IsHier v γ m) :
    ∀ n s, 0 ≤ s → m n s ≤ m (n + 1) s := by
  have h1 := hm.one_le hv hγ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro s _; rw [hm.2.1, hm.2.2.1]
    | k + 1 =>
      have hu : ∀ s, 0 ≤ s → HasDerivWithinAt (fun x => m (k + 1 + 1) x - m (k + 1) x)
          ((v * hA (fun j => m j s) (k + 1 + 1) + γ * hB (fun j => m j s) (k + 1 + 1))
            - (v * hA (fun j => m j s) (k + 1) + γ * hB (fun j => m j s) (k + 1))) (Ici 0) s :=
        fun s hs => (hm.2.2.2 (k + 1 + 1) s hs).sub (hm.2.2.2 (k + 1) s hs)
      have := nonneg_of_linear_ineq (γ * ((k : ℝ) + 2)) hu ?_ (by simp [hm.1]) 
      · intro s hs; linarith [this s hs]
      · intro s hs
        have hAle : hA (fun j => m j s) (k + 1) ≤ hA (fun j => m j s) (k + 1 + 1) :=
          hA_le_succ (fun j hj1 hj2 => by linarith [h1 j s hs]) (fun j hj1 hj2 => ih j (by omega) s hs)
        have hlow := ih k (by omega) s hs
        have hB1 : hB (fun j => m j s) (k + 1 + 1) = -((k : ℝ) + 2) * (m (k + 1 + 1) s - m (k + 1) s) := by
          rw [hB_succ]; push_cast; ring
        have hB2 : hB (fun j => m j s) (k + 1) = -((k : ℝ) + 1) * (m (k + 1) s - m k s) := by
          rw [hB_succ]
        rw [hB1, hB2]
        have h2 : 0 ≤ v * (hA (fun j => m j s) (k + 1 + 1) - hA (fun j => m j s) (k + 1)) :=
          mul_nonneg hv (by linarith)
        have h3 : 0 ≤ γ * ((k : ℝ) + 1) * (m (k + 1) s - m k s) :=
          mul_nonneg (mul_nonneg hγ (by positivity)) (by linarith)
        nlinarith

/-! ## Comparison with supersolutions -/

/-- **Comparison.** Let `S` be a family with `S_n ≥ 1` and right derivatives `S'_n` on `[0, ∞)` such that
`S'_n ≥ -γ n S_n + γ n S_{n-1} + v 𝖠_n(S)` (supersolution of `ṁ_n = -γ n m_n + F_n(m_{<n})`, with `F_n`
monotone). Then every solution satisfies `m_n ≤ S_n` on `[0, ∞)`. -/
theorem IsHier.le_of_super (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hm : IsHier v γ m) {S S' : ℕ → ℝ → ℝ}
    (hS : ∀ n s, 0 ≤ s → HasDerivWithinAt (S n) (S' n s) (Ici 0) s)
    (hS1 : ∀ n s, 0 ≤ s → 1 ≤ S n s)
    (hsup : ∀ n s, 0 ≤ s → -(γ * n) * S n s + γ * n * S (n - 1) s + v * hA (fun j => S j s) n
      ≤ S' n s) :
    ∀ n s, 0 ≤ s → m n s ≤ S n s := by
  have h1 := hm.one_le hv hγ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro s hs; rw [hm.2.1]; exact hS1 0 s hs
    | 1 => intro s hs; rw [hm.2.2.1]; exact hS1 1 s hs
    | k + 2 =>
      have hu : ∀ s, 0 ≤ s → HasDerivWithinAt (fun x => S (k + 2) x - m (k + 2) x)
          (S' (k + 2) s - (v * hA (fun j => m j s) (k + 2) + γ * hB (fun j => m j s) (k + 2)))
          (Ici 0) s := fun s hs => (hS (k + 2) s hs).sub (hm.2.2.2 (k + 2) s hs)
      have := nonneg_of_linear_ineq (γ * ((k : ℝ) + 2)) hu ?_
        (by simp only [hm.1]; linarith [hS1 (k + 2) 0 le_rfl])
      · intro s hs; linarith [this s hs]
      · intro s hs
        have hAle : hA (fun j => m j s) (k + 2) ≤ hA (fun j => S j s) (k + 2) :=
          hA_mono (fun j hj1 hj2 => by linarith [h1 j s hs]) (fun j hj1 hj2 => ih j hj2 s hs)
        have hlow := ih (k + 1) (by omega) s hs
        have hB1 : hB (fun j => m j s) (k + 2) = -((k : ℝ) + 2) * (m (k + 2) s - m (k + 1) s) := by
          rw [hB_succ]; push_cast; ring
        have hsp := hsup (k + 2) s hs
        have e : k + 2 - 1 = k + 1 := rfl
        rw [e] at hsp
        push_cast at hsp
        rw [hB1]
        have h2 : 0 ≤ v * (hA (fun j => S j s) (k + 2) - hA (fun j => m j s) (k + 2)) :=
          mul_nonneg hv (by linarith)
        have h3 : 0 ≤ γ * ((k : ℝ) + 2) * (S (k + 1) s - m (k + 1) s) :=
          mul_nonneg (mul_nonneg hγ (by positivity)) (by linarith)
        nlinarith

/-! ## Lemma 9(3): stationary comparison -/

/-- **Lemma 9(3).** If `v, γ ≥ 0`, `θ₀ > 0` and `θ₀ v ≤ 2γ` (i.e. `θ ≥ θ₀`), every solution satisfies
`m_n(s) ≤ (1 + 1/θ₀)^{n-1} Cat_{n-1}` for all `s ≥ 0`. -/
theorem IsHier.le_stat (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hm : IsHier v γ m) {θ₀ : ℝ} (hθ : 0 < θ₀)
    (hvγ : θ₀ * v ≤ 2 * γ) : ∀ n s, 0 ≤ s → m n s ≤ statSup (1 + 1 / θ₀) n := by
  have hρ1 : 1 ≤ 1 + 1 / θ₀ := by have : 0 < 1 / θ₀ := by positivity
                                  linarith
  refine hm.le_of_super hv hγ (S := fun n _ => statSup (1 + 1 / θ₀) n) (S' := fun _ _ => 0)
    (fun n s _ => hasDerivWithinAt_const s _ _) (fun n _ _ => one_le_statSup hρ1 n) ?_
  intro n s _
  have := statSup_super hv hγ hθ hvγ n
  nlinarith

/-! ## Lemma 9(2): noiseless comparison -/

/-- the noiseless supersolution `Cat_{n-1} e^{n v s}` -/
def expSup (v : ℝ) (n : ℕ) (s : ℝ) : ℝ := catalan (n - 1) * Real.exp (n * v * s)

theorem hasDerivAt_expSup (v : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (expSup v n) (n * v * expSup v n s) s := by
  unfold expSup
  have : HasDerivAt (fun x => Real.exp (n * v * x)) (Real.exp (n * v * s) * (n * v)) s := by
    simpa using ((hasDerivAt_id s).const_mul ((n : ℝ) * v)).exp
  convert this.const_mul (catalan (n - 1) : ℝ) using 1
  ring

theorem hA_expSup (v s : ℝ) (k : ℕ) :
    hA (fun j => expSup v j s) (k + 2) =
      ((k : ℝ) + 2) / 2 * (catalan (k + 1) * Real.exp (((k : ℝ) + 2) * v * s)) := by
  unfold hA expSup
  push_cast
  congr 1
  have key := sum_catalan_pow 1 k
  simp only [one_pow, one_mul] at key
  rw [show catalan (k + 1) * Real.exp (((k : ℝ) + 2) * v * s) =
      ((catalan (k + 1) : ℕ) : ℝ) * Real.exp (((k : ℝ) + 2) * v * s) by norm_cast, ← key]
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hi' : i ≤ k := by omega
  rw [show k + 1 - i - 1 = k - i by omega]
  have hc : ((k + 1 - i : ℕ) : ℝ) = (k : ℝ) + 1 - i := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hexp : Real.exp (((i + 1 : ℕ) : ℝ) * v * s) * Real.exp (((k + 1 - i : ℕ) : ℝ) * v * s)
      = Real.exp (((k : ℝ) + 2) * v * s) := by
    rw [← Real.exp_add]; congr 1; rw [hc]; push_cast; ring
  push_cast at hexp
  rw [← hexp]
  ring

theorem one_le_expSup {v : ℝ} (hv : 0 ≤ v) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ expSup v n s := by
  unfold expSup
  have h1 : (1 : ℝ) ≤ catalan (n - 1) := by exact_mod_cast one_le_catalan _
  have h2 : (1 : ℝ) ≤ Real.exp (n * v * s) := Real.one_le_exp (by positivity)
  nlinarith

theorem expSup_le_succ {v : ℝ} (hv : 0 ≤ v) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    expSup v n s ≤ expSup v (n + 1) s := by
  unfold expSup
  have h1 : (catalan (n - 1) : ℝ) ≤ catalan n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact_mod_cast catalan_le_succ k
  have h2 : Real.exp (n * v * s) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * v * s) :=
    Real.exp_le_exp.2 (by push_cast; nlinarith [mul_nonneg hv hs])
  have h3 : (0 : ℝ) ≤ catalan (n - 1) := Nat.cast_nonneg _
  rw [show n + 1 - 1 = n from rfl]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem expSup_super {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    -(γ * n) * expSup v n s + γ * n * expSup v (n - 1) s + v * hA (fun j => expSup v j s) n
      ≤ n * v * expSup v n s := by
  have hS0 : ∀ j, 0 ≤ expSup v j s := fun j => (zero_le_one.trans (one_le_expSup hv j hs))
  match n with
  | 0 => simp [hA_zero]
  | 1 =>
    have h := expSup_le_succ hv 0 hs
    have h1 := hS0 1
    simp only [hA_one, mul_zero, add_zero, Nat.sub_self]
    push_cast
    nlinarith [mul_nonneg hγ (sub_nonneg.2 h), mul_nonneg hv h1]
  | k + 2 =>
    have h := expSup_le_succ hv (k + 1) hs
    have h1 := hS0 (k + 2)
    have hA' : hA (fun j => expSup v j s) (k + 2) = ((k : ℝ) + 2) / 2 * expSup v (k + 2) s := by
      rw [hA_expSup]; unfold expSup; push_cast; ring_nf
    have e : k + 2 - 1 = k + 1 := rfl
    rw [e, hA']
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
    have h2 : 0 ≤ γ * ((k : ℝ) + 2) * (expSup v (k + 1 + 1) s - expSup v (k + 1) s) :=
      mul_nonneg (mul_nonneg hγ hk) (sub_nonneg.2 h)
    have h3 : 0 ≤ v * expSup v (k + 2) s := mul_nonneg hv h1
    have h4 : (k + 1 + 1 : ℕ) = k + 2 := rfl
    simp only [h4] at h2
    nlinarith [mul_nonneg hk h3]

/-- **Lemma 9(2).** For `v, γ ≥ 0`, `m_n(s) ≤ Cat_{n-1} e^{n v s}` for `s ≥ 0`. -/
theorem IsHier.le_exp (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hm : IsHier v γ m) :
    ∀ n s, 0 ≤ s → m n s ≤ expSup v n s :=
  hm.le_of_super hv hγ (S := expSup v) (S' := fun n s => n * v * expSup v n s)
    (fun n s _ => (hasDerivAt_expSup v n s).hasDerivWithinAt) (fun n _ hs => one_le_expSup hv n hs)
    (fun n _ hs => expSup_super hv hγ n hs)

theorem catalan_le_four_pow' (n : ℕ) : (catalan n : ℝ) ≤ 4 ^ n := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  have h2 := Nat.centralBinom_le_four_pow n
  have : catalan n ≤ 4 ^ n := by nlinarith
  exact_mod_cast this

/-- **Lemma 9(2), exponential form.** `m_n(s) ≤ 4^{n-1} e^{n T}` whenever `0 ≤ s` and `v s ≤ T`
(`v, γ ≥ 0`). -/
theorem IsHier.le_four_exp (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hm : IsHier v γ m) {T s : ℝ} (hs : 0 ≤ s)
    (hT : v * s ≤ T) (n : ℕ) : m n s ≤ 4 ^ (n - 1) * Real.exp (n * T) := by
  refine (hm.le_exp hv hγ n s hs).trans ?_
  unfold expSup
  refine mul_le_mul (catalan_le_four_pow' _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- every solution agrees with the explicit one on `[0, ∞)` -/
theorem IsHier.eq_hierSol (hm : IsHier v γ m) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : m n s = hierSol v γ n s :=
  hm.unique (isHier_hierSol v γ) n s hs

/-- **Scaling for a family of solutions**: if `m τ l` solves the hierarchy with rates `(τ, l)` for all
`τ, l ≥ 0` (as in `HierExists`), then `m_k(v t, γ t) = m^{(v,γ)}_k(t)` (`t ≥ 0`), the time-`t` value of the
solution with rates `(v, γ)`; this is the form in which the Euler scheme `eul v γ t k` is compared. -/
theorem hier_family_eq {m : ℝ → ℝ → ℕ → ℝ → ℝ} (hmf : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l))
    {v γ t : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) (ht : 0 ≤ t) (k : ℕ) :
    m (v * t) (γ * t) k 1 = hierSol v γ k t := by
  have h' : IsHier (t * v) (t * γ) (m (v * t) (γ * t)) := by
    rw [mul_comm t v, mul_comm t γ]; exact hmf _ _ (mul_nonneg hv ht) (mul_nonneg hγ ht)
  exact (isHier_hierSol v γ).eq_scale ht h' k

end IsHierLemmas

end NoisyA

#print axioms NoisyA.hierExists
#print axioms NoisyA.IsHier.unique
#print axioms NoisyA.IsHier.scale
#print axioms NoisyA.hier_family_eq
#print axioms NoisyA.IsHier.one_le
#print axioms NoisyA.IsHier.le_succ
#print axioms NoisyA.IsHier.le_stat
#print axioms NoisyA.IsHier.le_exp
#print axioms NoisyA.IsHier.le_four_exp
