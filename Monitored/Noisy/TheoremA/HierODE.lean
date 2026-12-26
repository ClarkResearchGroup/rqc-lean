import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Noisy.TheoremA.Statement
import RqcLean.Analysis.Monotone
import RqcLean.Analysis.Gronwall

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
* **`IsHier.le_catalan`** (contains Lemma 9(2) and 9(3)): `m_n(s) ≤ Cat_{n-1} m_2(s)^{n-1}` for all `s ≥ 0`;
* `IsHier.two_le`: `m_2(t) ≤ 1 + v S_t` at integer times `t`, `S_t = ∑_{s<t} (1 − γ)^s` (`Rqc.geoSum γ t`).

**Budget.** The system and the time `t` have budget `H` when `(v + γ) S_t ≤ H`. This covers both cases of Theorem A:
`budget_a` (`(v + γ) t ≤ T`, budget `T + 1`) and `budget_b` (`θ₀ v ≤ 2γ`, all `t`, budget `1 + 2/θ₀`). Under budget `H`:
* `IsHier.le_of_budget`: `m_j(s) ≤ Cat_{n-1} (1 + H)^{n-1}` for `j ≤ n`, `0 ≤ s ≤ t`; `hier_family_le` for a family;
* `IsHier.abs_step_sub_le`: `m_n(r+1) - m_n(r)` is the right-hand side of the equation at `r` up to `O((v + γ)²)`, for a
  solution bounded on `[r, r+1]`.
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
  have hmono : MonotoneOn (fun x => Real.exp (a * x) * u x) (Ici 0) :=
    Rqc.monotoneOn_Ici_of_hasDerivWithinAt_nonneg he fun s hs => by
      have := hineq s hs.le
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

/-- `𝖠_n` is Lipschitz on bounded sequences: `|𝖠_n(p) − 𝖠_n(q)| ≤ n² M D` if `|p_j|, |q_j| ≤ M` and `|p_j − q_j| ≤ D` -/
theorem abs_hA_sub_le {p q : ℕ → ℝ} {n : ℕ} {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ j, 1 ≤ j → j < n → |p j| ≤ M ∧ |q j| ≤ M ∧ |p j - q j| ≤ D) :
    |hA p n - hA q n| ≤ (n : ℝ) ^ 2 * M * D := by
  have hterm : ∀ i ∈ Finset.range (n - 1),
      |p (i + 1) * p (n - 1 - i) - q (i + 1) * q (n - 1 - i)| ≤ 2 * M * D := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨-, h2, h3⟩ := h (i + 1) (by omega) (by omega)
    obtain ⟨h4, -, h6⟩ := h (n - 1 - i) (by omega) (by omega)
    have e : p (i + 1) * p (n - 1 - i) - q (i + 1) * q (n - 1 - i)
        = (p (i + 1) - q (i + 1)) * p (n - 1 - i) + q (i + 1) * (p (n - 1 - i) - q (n - 1 - i)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h7 := mul_le_mul h3 h4 (abs_nonneg _) hD
    have h8 := mul_le_mul h2 h6 (abs_nonneg _) hM
    linarith
  have hs : |∑ i ∈ Finset.range (n - 1), (p (i + 1) * p (n - 1 - i) - q (i + 1) * q (n - 1 - i))|
      ≤ ((n - 1 : ℕ) : ℝ) * (2 * M * D) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e : hA p n - hA q n = (n : ℝ) / 2
      * ∑ i ∈ Finset.range (n - 1), (p (i + 1) * p (n - 1 - i) - q (i + 1) * q (n - 1 - i)) := by
    unfold hA
    rw [Finset.sum_sub_distrib]
    ring
  have hn : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hn2 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have hMD : 0 ≤ 2 * M * D := by positivity
  rw [e, abs_mul, abs_of_nonneg hn2]
  calc _ ≤ (n : ℝ) / 2 * (n * (2 * M * D)) :=
        mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hn hMD)) hn2
    _ = (n : ℝ) ^ 2 * M * D := by ring

/-- the right-hand side of the hierarchy is Lipschitz on bounded sequences -/
theorem abs_rhs_sub_le {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {p q : ℕ → ℝ} {n : ℕ} {M D : ℝ} (hM : 1 ≤ M)
    (hD : 0 ≤ D) (h : ∀ j ≤ n, |p j| ≤ M ∧ |q j| ≤ M ∧ |p j - q j| ≤ D) :
    |(v * hA p n + γ * hB p n) - (v * hA q n + γ * hB q n)| ≤ (v + γ) * (3 * (n : ℝ) ^ 2 * M) * D := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have h1 := abs_hA_sub_le hM0 hD fun j _ hj => h j hj.le
  have h2 : |hB p n - hB q n| ≤ 2 * n * D := by
    have e : hB p n - hB q n = -(n : ℝ) * ((p n - q n) - (p (n - 1) - q (n - 1))) := by
      unfold hB; ring
    rw [e, abs_mul, abs_neg, Nat.abs_cast]
    have h3 := (h n le_rfl).2.2
    have h4 := (h (n - 1) (Nat.sub_le n 1)).2.2
    have h5 : |(p n - q n) - (p (n - 1) - q (n - 1))| ≤ 2 * D := (abs_sub _ _).trans (by linarith)
    calc (n : ℝ) * |(p n - q n) - (p (n - 1) - q (n - 1))| ≤ n * (2 * D) :=
          mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n)
      _ = 2 * n * D := by ring
  have e : (v * hA p n + γ * hB p n) - (v * hA q n + γ * hB q n)
      = v * (hA p n - hA q n) + γ * (hB p n - hB q n) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg hγ]
  have h6 := mul_le_mul_of_nonneg_left h1 hv
  have h7 := mul_le_mul_of_nonneg_left h2 hγ
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.le_mul_self n
  have h8 : (n : ℝ) ≤ (n : ℝ) ^ 2 * M := hn.trans (le_mul_of_one_le_right (sq_nonneg _) hM)
  have h9 : γ * D * n ≤ γ * D * ((n : ℝ) ^ 2 * M) := mul_le_mul_of_nonneg_left h8 (mul_nonneg hγ hD)
  have h10 : 0 ≤ v * ((n : ℝ) ^ 2 * M * D) := by positivity
  have h11 : 0 ≤ γ * D * ((n : ℝ) ^ 2 * M) := by positivity
  calc v * |hA p n - hA q n| + γ * |hB p n - hB q n|
      ≤ v * ((n : ℝ) ^ 2 * M * D) + 2 * (γ * D * n) := by linarith
    _ ≤ 3 * (v * ((n : ℝ) ^ 2 * M * D)) + 3 * (γ * D * ((n : ℝ) ^ 2 * M)) := by linarith
    _ = (v + γ) * (3 * (n : ℝ) ^ 2 * M) * D := by ring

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
        have h3 : 0 ≤ γ * ((k : ℝ) + 1) * (m (k + 1) s - m k s) :=
          mul_nonneg (mul_nonneg hγ (by positivity)) (by linarith)
        nlinarith

/-- monotonicity in `n`, iterated -/
theorem IsHier.mono (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hm : IsHier v γ m) {j n : ℕ} (hj : j ≤ n) {s : ℝ}
    (hs : 0 ≤ s) : m j s ≤ m n s := by
  induction n, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (hm.le_succ hv hγ n s hs)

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
        have h3 : 0 ≤ γ * ((k : ℝ) + 2) * (S (k + 1) s - m (k + 1) s) :=
          mul_nonneg (mul_nonneg hγ (by positivity)) (by linarith)
        nlinarith

/-! ## The second moment -/

/-- the equation for `m_2`: `ṁ_2 = v − 2γ (m_2 − 1)` -/
theorem IsHier.hasDeriv_two (hm : IsHier v γ m) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (m 2) (v - 2 * γ * (m 2 s - 1)) (Ici 0) s := by
  have hA2 : hA (fun j => m j s) 2 = 1 := by simp [hA, hm.2.2.1 s]
  have hB2 : hB (fun j => m j s) 2 = -2 * (m 2 s - 1) := by simp [hB, hm.2.2.1 s]
  refine (hm.2.2.2 2 s hs).congr_deriv ?_
  rw [hA2, hB2]
  ring

/-- `ṁ_2 ≥ 0` -/
theorem IsHier.two_deriv_nonneg (hv : 0 ≤ v) (hm : IsHier v γ m) :
    ∀ s, 0 ≤ s → 0 ≤ v - 2 * γ * (m 2 s - 1) := by
  refine nonneg_of_linear_ineq (u := fun s => v - 2 * γ * (m 2 s - 1))
    (u' := fun s => -(2 * γ * (v - 2 * γ * (m 2 s - 1)))) (2 * γ) (fun s hs => ?_) (fun s _ => ?_) ?_
  · exact (((hm.hasDeriv_two hs).sub_const 1).const_mul (2 * γ)).const_sub v
  · show -(2 * γ) * (v - 2 * γ * (m 2 s - 1)) ≤ -(2 * γ * (v - 2 * γ * (m 2 s - 1)))
    exact le_of_eq (by ring)
  · show 0 ≤ v - 2 * γ * (m 2 0 - 1)
    rw [hm.1 2, sub_self, mul_zero, sub_zero]
    exact hv

theorem IsHier.two_monotoneOn (hv : 0 ≤ v) (hm : IsHier v γ m) : MonotoneOn (m 2) (Ici 0) :=
  Rqc.monotoneOn_Ici_of_hasDerivWithinAt_nonneg (f' := fun s => v - 2 * γ * (m 2 s - 1))
    (fun _ hs => hm.hasDeriv_two hs) (fun s hs => hm.two_deriv_nonneg hv s hs.le)

/-- one unit time step of `m_2`: `m_2(r+1) − 1 ≤ (1 − γ)(m_2(r) − 1) + v` -/
theorem IsHier.two_succ_le (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hm : IsHier v γ m) {r : ℝ} (hr : 0 ≤ r) :
    m 2 (r + 1) - 1 ≤ (1 - γ) * (m 2 r - 1) + v := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = v - 2 * γ * (m 2 r - 1) := ⟨_, rfl⟩
  have hmono : MonotoneOn (fun x => x * w - m 2 x) (Ici r) := by
    refine Rqc.monotoneOn_Ici_of_hasDerivWithinAt_nonneg
      (f' := fun x => 1 * w - (v - 2 * γ * (m 2 x - 1))) (fun x hx => ?_) (fun x hx => ?_)
    · have h1 : HasDerivWithinAt (fun y : ℝ => y * w) (1 * w) (Ici r) x :=
        ((hasDerivAt_id x).mul_const w).hasDerivWithinAt
      exact h1.sub ((hm.hasDeriv_two (hr.trans hx)).mono (Set.Ici_subset_Ici.2 hr))
    · have h1 : m 2 r ≤ m 2 x :=
        hm.two_monotoneOn hv (Set.mem_Ici.2 hr) (Set.mem_Ici.2 (hr.trans hx.le)) hx.le
      have h2 := mul_nonneg hγ (sub_nonneg.2 h1)
      show 0 ≤ 1 * w - (v - 2 * γ * (m 2 x - 1))
      rw [hw]
      linarith
  have h : r * w - m 2 r ≤ (r + 1) * w - m 2 (r + 1) :=
    hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith)) (by linarith)
  have h1 := mul_nonneg hγ (sub_nonneg.2 (hm.one_le hv hγ 2 r hr))
  have h2 : m 2 (r + 1) ≤ w + m 2 r := by linarith
  rw [hw] at h2
  linarith

/-- `m_2(t) ≤ 1 + v S_t` for `t ∈ ℕ`, `S_t = ∑_{s<t} (1 − γ)^s` -/
theorem IsHier.two_le (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hm : IsHier v γ m) (t : ℕ) :
    m 2 t ≤ 1 + v * Rqc.geoSum γ t := by
  induction t with
  | zero => simp [hm.1 2, Rqc.geoSum_zero]
  | succ t ih =>
    have h := hm.two_succ_le hv hγ (Nat.cast_nonneg t)
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hγ1)
    rw [Rqc.geoSum_succ]
    push_cast
    linarith

/-! ## The bound `m_n ≤ Cat_{n-1} m_2^{n-1}` -/

/-- `statSup y n = Cat_{n-1} y^{n-1}` with `y = m_2` is a supersolution: the inequality for its derivative
`(n−1) y^{n-2} ẏ Cat_{n-1}`, `ẏ = v − 2γ (y − 1) ≥ 0` -/
theorem statSup_le_deriv {v γ y : ℝ} (hγ : 0 ≤ γ) (hy : 1 ≤ y) (hw : 0 ≤ v - 2 * γ * (y - 1)) (n : ℕ) :
    -(γ * n) * statSup y n + γ * n * statSup y (n - 1) + v * hA (statSup y) n
      ≤ ((n - 1 : ℕ) : ℝ) * y ^ (n - 1 - 1) * (v - 2 * γ * (y - 1)) * catalan (n - 1) := by
  match n with
  | 0 => simp [hA_zero]
  | 1 => simp [hA_one, statSup]
  | k + 2 =>
    have hc : (catalan k : ℝ) ≤ catalan (k + 1) := by exact_mod_cast catalan_le_succ k
    have e1 : statSup y (k + 2) = y ^ k * y * catalan (k + 1) := by
      unfold statSup
      rw [show k + 2 - 1 = k + 1 by omega, pow_succ]
    have e2 : statSup y (k + 1) = y ^ k * catalan k := by
      unfold statSup
      rw [show k + 1 - 1 = k by omega]
    rw [hA_statSup, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, e1, e2]
    push_cast
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = catalan (k + 1) := ⟨_, rfl⟩
    rw [← hC] at hc ⊢
    have hP : 0 ≤ y ^ k := pow_nonneg (zero_le_one.trans hy) k
    have hC0 : 0 ≤ C := by rw [hC]; exact Nat.cast_nonneg _
    have h1 : 0 ≤ (k : ℝ) / 2 * (y ^ k * C) * (v - 2 * γ * (y - 1)) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hP hC0)) hw
    have h2 : 0 ≤ γ * ((k : ℝ) + 2) * (y ^ k * (C - catalan k)) :=
      mul_nonneg (mul_nonneg hγ (by positivity)) (mul_nonneg hP (sub_nonneg.2 hc))
    have e : ((k : ℝ) + 1) * y ^ k * (v - 2 * γ * (y - 1)) * C
        - (-(γ * ((k : ℝ) + 2)) * (y ^ k * y * C) + γ * ((k : ℝ) + 2) * (y ^ k * catalan k)
          + v * (((k : ℝ) + 2) / 2 * (y ^ k * C)))
        = (k : ℝ) / 2 * (y ^ k * C) * (v - 2 * γ * (y - 1))
          + γ * ((k : ℝ) + 2) * (y ^ k * (C - catalan k)) := by ring
    linarith

/-- **Lemma 9(2) and (3) in one bound.** For `v, γ ≥ 0`, `m_n(s) ≤ Cat_{n-1} m_2(s)^{n-1}` for `s ≥ 0`. -/
theorem IsHier.le_catalan (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hm : IsHier v γ m) :
    ∀ n s, 0 ≤ s → m n s ≤ statSup (m 2 s) n := by
  refine hm.le_of_super hv hγ (S := fun n s => statSup (m 2 s) n)
    (S' := fun n s => ((n - 1 : ℕ) : ℝ) * m 2 s ^ (n - 1 - 1) * (v - 2 * γ * (m 2 s - 1)) * catalan (n - 1))
    (fun n s hs => ?_) (fun n s hs => one_le_statSup (hm.one_le hv hγ 2 s hs) n)
    (fun n s hs => statSup_le_deriv hγ (hm.one_le hv hγ 2 s hs) (hm.two_deriv_nonneg hv s hs) n)
  have h : HasDerivWithinAt (fun x => m 2 x ^ (n - 1))
      (((n - 1 : ℕ) : ℝ) * m 2 s ^ (n - 1 - 1) * (v - 2 * γ * (m 2 s - 1))) (Ici 0) s :=
    (hm.hasDeriv_two hs).pow (n - 1)
  exact h.mul_const (catalan (n - 1) : ℝ)

theorem catalan_le_four_pow' (n : ℕ) : (catalan n : ℝ) ≤ 4 ^ n := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  have h2 := Nat.centralBinom_le_four_pow n
  have : catalan n ≤ 4 ^ n := by nlinarith
  exact_mod_cast this

/-- `Cat_{k-1} ρ^{k-1} ≤ (4ρ)^k` -/
theorem statSup_le_pow {ρ : ℝ} (hρ : 1 ≤ ρ) (k : ℕ) : statSup ρ k ≤ (4 * ρ) ^ k := by
  unfold statSup
  calc ρ ^ (k - 1) * (catalan (k - 1) : ℝ) ≤ ρ ^ (k - 1) * 4 ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (catalan_le_four_pow' _) (pow_nonneg (zero_le_one.trans hρ) _)
    _ = (4 * ρ) ^ (k - 1) := by rw [mul_pow]; ring
    _ ≤ (4 * ρ) ^ k := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)

/-! ## Budget -/

/-- **Case (a)**: `(v + γ) t ≤ T` gives budget `T + 1`. -/
theorem budget_a (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) {T : ℝ} {t : ℕ} (ht : (v + γ) * t ≤ T) :
    (v + γ) * Rqc.geoSum γ t ≤ T + 1 := by
  have := mul_le_mul_of_nonneg_left (Rqc.geoSum_le hγ hγ1 t) (add_nonneg hv hγ)
  linarith

/-- **Case (b)**: `θ₀ v ≤ 2γ` gives budget `1 + 2/θ₀` at every time. -/
theorem budget_b (hγ1 : γ ≤ 1) {θ₀ : ℝ} (hθ : 0 < θ₀) (hvγ : θ₀ * v ≤ 2 * γ) (t : ℕ) :
    (v + γ) * Rqc.geoSum γ t ≤ 1 + 2 / θ₀ := by
  have h1 := Rqc.mul_geoSum_le hγ1 t
  have hv' : v ≤ 2 / θ₀ * γ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    linarith
  have h2 := mul_le_mul_of_nonneg_right hv' (Rqc.geoSum_nonneg hγ1 t)
  have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two hθ.le)
  calc (v + γ) * Rqc.geoSum γ t = v * Rqc.geoSum γ t + γ * Rqc.geoSum γ t := by ring
    _ ≤ 2 / θ₀ * (γ * Rqc.geoSum γ t) + 1 := by linarith
    _ ≤ 1 + 2 / θ₀ := by linarith

/-- under budget `H` at time `t`: `m_j(s) ≤ Cat_{n-1} (1 + H)^{n-1}` for `j ≤ n` and `0 ≤ s ≤ t` -/
theorem IsHier.le_of_budget (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hm : IsHier v γ m) {H : ℝ} {t : ℕ}
    (ht : (v + γ) * Rqc.geoSum γ t ≤ H) {j n : ℕ} (hj : j ≤ n) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    m j s ≤ statSup (1 + H) n := by
  have h1 : m 2 s ≤ 1 + H := by
    have h2 : m 2 s ≤ m 2 t :=
      hm.two_monotoneOn hv (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (hs.trans hst)) hst
    have h3 := hm.two_le hv hγ hγ1 t
    have h4 := mul_nonneg hγ (Rqc.geoSum_nonneg hγ1 t)
    linarith
  have h0 : 0 ≤ m 2 s := zero_le_one.trans (hm.one_le hv hγ 2 s hs)
  refine (hm.mono hv hγ hj hs).trans ((hm.le_catalan hv hγ n s hs).trans ?_)
  unfold statSup
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 _) (Nat.cast_nonneg _)

/-! ## One unit time step -/

/-- **One unit time step.** If `m_j ≤ R` on `[r, r+1]` for `j ≤ n`, then `m_n(r+1) − m_n(r)` equals the right-hand side of
the equation at time `r` up to `(v + γ)² (3 n² R)² R`. -/
theorem IsHier.abs_step_sub_le (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hm : IsHier v γ m) {n : ℕ} {R r : ℝ} (hr : 0 ≤ r)
    (hR1 : 1 ≤ R) (hR : ∀ j ≤ n, ∀ x ∈ Set.Icc r (r + 1), m j x ≤ R) :
    |m n (r + 1) - m n r - (v * hA (fun j => m j r) n + γ * hB (fun j => m j r) n)|
      ≤ (v + γ) ^ 2 * ((3 * (n : ℝ) ^ 2 * R) ^ 2 * R) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have ha : 0 ≤ v + γ := add_nonneg hv hγ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 3 * (n : ℝ) ^ 2 * R := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hrr : r ∈ Set.Icc r (r + 1) := ⟨le_rfl, by linarith⟩
  have hx0 : ∀ x ∈ Set.Icc r (r + 1), 0 ≤ x := fun x hx => hr.trans hx.1
  have habs : ∀ j ≤ n, ∀ x ∈ Set.Icc r (r + 1), |m j x| ≤ R := fun j hj x hx => by
    rw [abs_of_nonneg (zero_le_one.trans (hm.one_le hv hγ j x (hx0 x hx)))]
    exact hR j hj x hx
  -- the right-hand sides are bounded on `[r, r+1]`
  have hF : ∀ j ≤ n, ∀ x ∈ Set.Icc r (r + 1),
      |v * hA (fun i => m i x) j + γ * hB (fun i => m i x) j| ≤ (v + γ) * Q * R := by
    intro j hj x hx
    have h := abs_rhs_sub_le (p := fun i => m i x) (q := fun _ => 0) (n := j) hv hγ hR1 hR0
      (fun i hi => ⟨habs i (hi.trans hj) x hx, by simpa using hR0,
        by simpa using habs i (hi.trans hj) x hx⟩)
    have e : v * hA (fun _ => (0 : ℝ)) j + γ * hB (fun _ => (0 : ℝ)) j = 0 := by simp [hA, hB]
    rw [e, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ha) hR0)
    rw [hQ]
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h2 : (j : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) h1 2
    exact mul_le_mul_of_nonneg_right (by linarith) hR0
  have hC0 : 0 ≤ (v + γ) * Q * R := mul_nonneg (mul_nonneg ha hQ0) hR0
  -- so the solution moves by `O(v + γ)`
  have hlip : ∀ j ≤ n, ∀ x ∈ Set.Icc r (r + 1), |m j x - m j r| ≤ (v + γ) * Q * R := by
    intro j hj x hx
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := m j)
      (f' := fun y => v * hA (fun i => m i y) j + γ * hB (fun i => m i y) j) (a := r) (b := r + 1)
      (C := (v + γ) * Q * R)
      (fun y hy => (hm.2.2.2 j y (hx0 y hy)).mono fun z hz => Set.mem_Ici.2 (hx0 z hz))
      (fun y hy => by rw [Real.norm_eq_abs]; exact hF j hj y (Set.Ico_subset_Icc_self hy)) x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right hC0 (by linarith [hx.2]))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = v * hA (fun j => m j r) n + γ * hB (fun j => m j r) n := ⟨_, rfl⟩
  -- `m_n(x) − x c` has derivative `O((v + γ)²)`
  have hg := norm_image_sub_le_of_norm_deriv_le_segment' (a := r) (b := r + 1) (f := fun x => m n x - x * c)
    (f' := fun x => v * hA (fun i => m i x) n + γ * hB (fun i => m i x) n - c)
    (C := (v + γ) * Q * ((v + γ) * Q * R))
    (fun x hx => by
      have h1 : HasDerivWithinAt (fun y : ℝ => y * c) (1 * c) (Set.Icc r (r + 1)) x :=
        ((hasDerivAt_id x).mul_const c).hasDerivWithinAt
      rw [one_mul] at h1
      exact ((hm.2.2.2 n x (hx0 x hx)).mono fun z hz => Set.mem_Ici.2 (hx0 z hz)).sub h1)
    (fun x hx => by
      have hx' := Set.Ico_subset_Icc_self hx
      have h := abs_rhs_sub_le (p := fun i => m i x) (q := fun i => m i r) (n := n) hv hγ hR1 hC0
        (fun j hj => ⟨habs j hj x hx', habs j hj r hrr, hlip j hj x hx'⟩)
      rw [← hQ, ← hc] at h
      rw [Real.norm_eq_abs]
      exact h)
    (r + 1) ⟨by linarith, le_rfl⟩
  have hg' : |m n (r + 1) - (r + 1) * c - (m n r - r * c)| ≤ (v + γ) * Q * ((v + γ) * Q * R) * (r + 1 - r) :=
    hg
  have e : m n (r + 1) - (r + 1) * c - (m n r - r * c) = m n (r + 1) - m n r - c := by ring
  rw [e] at hg'
  rw [← hc, ← hQ]
  exact hg'.trans (le_of_eq (by ring))

/-- every solution agrees with the explicit one on `[0, ∞)` -/
theorem IsHier.eq_hierSol (hm : IsHier v γ m) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : m n s = hierSol v γ n s :=
  hm.unique (isHier_hierSol v γ) n s hs

/-- **Scaling for a family of solutions**: if `m τ l` solves the hierarchy with rates `(τ, l)` for all
`τ, l ≥ 0` (as in `HierExists`), then `m_k(v t, γ t) = m^{(v,γ)}_k(t)` (`t ≥ 0`), the time-`t` value of the
solution with rates `(v, γ)`. -/
theorem hier_family_eq {m : ℝ → ℝ → ℕ → ℝ → ℝ} (hmf : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l))
    {v γ t : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) (ht : 0 ≤ t) (k : ℕ) :
    m (v * t) (γ * t) k 1 = hierSol v γ k t := by
  have h' : IsHier (t * v) (t * γ) (m (v * t) (γ * t)) := by
    rw [mul_comm t v, mul_comm t γ]; exact hmf _ _ (mul_nonneg hv ht) (mul_nonneg hγ ht)
  exact (isHier_hierSol v γ).eq_scale ht h' k

/-- under budget `H` at time `t`: `m_k(v t, γ t) ≤ Cat_{k-1} (1 + H)^{k-1}` for a family of solutions -/
theorem hier_family_le {m : ℝ → ℝ → ℕ → ℝ → ℝ} (hmf : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l))
    {v γ H : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) {t : ℕ} (ht : (v + γ) * Rqc.geoSum γ t ≤ H) (k : ℕ) :
    m (v * t) (γ * t) k 1 ≤ statSup (1 + H) k := by
  rw [hier_family_eq hmf hv hγ (Nat.cast_nonneg t) k]
  exact (isHier_hierSol v γ).le_of_budget hv hγ hγ1 ht le_rfl (Nat.cast_nonneg t) le_rfl

end IsHierLemmas

end NoisyA
