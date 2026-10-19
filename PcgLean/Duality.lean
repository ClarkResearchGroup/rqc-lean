import PcgLean.Basic

/-!
# Prop 4.3 → Prop 5.1 → operator bound (`pcg_conjA_proof` §4–5), abstract finite form

Setting: finite sample space `Ω` with a strictly positive law `π`, two maps
`W W' : Ω → X` ("walls") whose `π`-pushforwards are both the strictly positive law `ρ`
(for the ring: `Ω = {0,1}^{2k}`, `X = {0,1}^k`, `ρ = Bern(β)^{⊗k}`).
For a law `μ` on `Ω`: `D = KL(μ‖π)`, `D_W = KL(μ_W‖ρ)`, `H_W = D - D_W`, same for `W'`.

* `approx_tensor` (Prop 4.3): the two joint-SDPI inequalities of Prop 4.2, assumed for every
  `μ`, give `D ≤ C (H_W + H_{W'}) + Δ'` with `C = 1 + C_b/(1-η)`, `Δ' = 2L/(1-η)`.
* `two_function` (Prop 5.1): from that, `E_π[f(W) g(W')] ≤ e^Δ ‖f‖_p ‖g‖_p` for `f, g > 0`,
  `p = 2 - 1/C`, `Δ = Δ'/(2C-1)`.
* `T_bound`: two-function inequality ⇒ `‖T g‖_{L²(ρ)} ≤ K ‖g‖_{L^p(ρ)}` for `g > 0`, where
  `(T g)(x) = E_π[g(W') | W = x]`.
* `conjA_abstract`: the composition.
-/

open Real

noncomputable section

namespace PCG

variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]

/-- Relative entropy `KL(μ‖ν) = Σ μ log(μ/ν)` (natural log, `0 log 0 = 0`). -/
def KL {α : Type*} [Fintype α] (μ ν : α → ℝ) : ℝ := ∑ x, μ x * log (μ x / ν x)

/-- `μ` is a probability law. -/
def IsLaw {α : Type*} [Fintype α] (μ : α → ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Pushforward of `μ` along `W`. -/
def push (W : Ω → X) (μ : Ω → ℝ) (y : X) : ℝ := ∑ ω, if W ω = y then μ ω else 0

/-- `‖f‖_{L^p(ρ)} = (Σ ρ f^p)^{1/p}` (used for `f > 0`). -/
def lpNorm (ρ : X → ℝ) (p : ℝ) (f : X → ℝ) : ℝ := (∑ x, ρ x * f x ^ p) ^ (1 / p)

/-- `(T g)(x) = E_P[g(W') | W = x]`. -/
def Top (P : Ω → ℝ) (ρ : X → ℝ) (W W' : Ω → X) (g : X → ℝ) (x : X) : ℝ :=
  (∑ ω, if W ω = x then P ω * g (W' ω) else 0) / ρ x

/-- Standing assumptions on `(P, ρ, W, W')`. -/
structure WallSetup (P : Ω → ℝ) (ρ : X → ℝ) (W W' : Ω → X) : Prop where
  law : IsLaw P
  pos : ∀ ω, 0 < P ω
  ρpos : ∀ x, 0 < ρ x
  pushW : push W P = ρ
  pushW' : push W' P = ρ

/-! ### Finite KL helpers -/

/-- Pointwise Gibbs inequality: `a - b ≤ a (log a - log b)` for `a ≥ 0`, `b > 0`. -/
lemma gibbs_pt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : a - b ≤ a * (log a - log b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    have e : a * (b / a - 1) = b - a := by field_simp
    have := mul_le_mul_of_nonneg_left h ha.le
    rw [e] at this
    linarith

/-- `a log(a/b) = a (log a - log b)` when `b ≠ 0`. -/
lemma mul_log_div_eq {a b : ℝ} (hb : b ≠ 0) : a * log (a / b) = a * (log a - log b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [Real.log_div ha hb]

/-- Summing a function of `x` against a pushforward = summing its pullback. -/
lemma sum_push_mul (W : Ω → X) (μ : Ω → ℝ) (h : X → ℝ) :
    ∑ x, push W μ x * h x = ∑ ω, μ ω * h (W ω) := by
  unfold push
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp

/-- Total mass is preserved by pushforward. -/
lemma sum_push (W : Ω → X) (μ : Ω → ℝ) : ∑ x, push W μ x = ∑ ω, μ ω := by
  simpa using sum_push_mul W μ (fun _ => 1)

/-- Pushforward of a law is a law. -/
lemma isLaw_push (W : Ω → X) {μ : Ω → ℝ} (hμ : IsLaw μ) : IsLaw (push W μ) := by
  refine ⟨fun x => Finset.sum_nonneg fun ω _ => ?_, by rw [sum_push, hμ.2]⟩
  split_ifs
  · exact hμ.1 ω
  · exact le_rfl

omit [Fintype X] in
/-- `μ ω ≤ (push W μ) (W ω)` for nonnegative `μ`. -/
lemma le_push_apply (W : Ω → X) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (ω : Ω) :
    μ ω ≤ push W μ (W ω) := by
  unfold push
  have := Finset.single_le_sum (f := fun ω' => if W ω' = W ω then μ ω' else 0)
    (fun i _ => by split_ifs <;> [exact hμ i; exact le_rfl]) (Finset.mem_univ ω)
  simpa using this

/-- Against a strictly positive law, a law gives a positive average of a positive function. -/
lemma sum_mul_pos_of_law {α : Type*} [Fintype α] {w a : α → ℝ} (hw : IsLaw w)
    (hwpos : ∀ x, 0 < w x) (ha : ∀ x, 0 < a x) : 0 < ∑ x, w x * a x := by
  obtain ⟨x, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.2 ▸ one_ne_zero)
  exact Finset.sum_pos (fun y _ => mul_pos (hwpos y) (ha y)) ⟨x, Finset.mem_univ x⟩

/-- Gibbs: `KL μ ν ≥ 0` for laws `μ, ν` with `ν > 0`. -/
lemma kl_nonneg {α : Type*} [Fintype α] {μ ν : α → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (hνpos : ∀ x, 0 < ν x) : 0 ≤ KL μ ν := by
  unfold KL
  have h : ∑ x, (μ x - ν x) ≤ ∑ x, μ x * log (μ x / ν x) := Finset.sum_le_sum fun x _ => by
    rw [mul_log_div_eq (hνpos x).ne']; exact gibbs_pt (hμ.1 x) (hνpos x)
  rw [Finset.sum_sub_distrib, hμ.2, hν.2] at h
  linarith

/-- Data processing: `KL (push W μ) ρ ≤ KL μ P` when `push W P = ρ`. -/
lemma kl_push_le {P : Ω → ℝ} {ρ : X → ℝ} {W : Ω → X} (hPpos : ∀ ω, 0 < P ω)
    (hρ : ∀ x, 0 < ρ x) (hpush : push W P = ρ) {μ : Ω → ℝ} (hμ : IsLaw μ) :
    KL (push W μ) ρ ≤ KL μ P := by
  set m := push W μ with hm
  unfold KL
  rw [sum_push_mul W μ (fun x => log (m x / ρ x))]
  set y : Ω → ℝ := fun ω => P ω * m (W ω) / ρ (W ω) with hy_def
  have hy : ∑ ω, y ω = 1 := by
    have h1 := sum_push_mul W P (fun x => m x / ρ x)
    rw [hpush] at h1
    have h2 : ∑ x, ρ x * (m x / ρ x) = ∑ x, m x :=
      Finset.sum_congr rfl fun x _ => by field_simp [(hρ x).ne']
    rw [h2, hm, sum_push, hμ.2] at h1
    rw [hy_def]; simp only [mul_div_assoc]; exact h1.symm
  have key : ∀ ω, μ ω - y ω ≤ μ ω * log (μ ω / P ω) - μ ω * log (m (W ω) / ρ (W ω)) := by
    intro ω
    rcases (hμ.1 ω).eq_or_lt with h0 | hpos
    · rw [← h0]
      have : 0 ≤ y ω := div_nonneg (mul_nonneg (hPpos ω).le ((isLaw_push W hμ).1 _))
        (hρ _).le
      simp; linarith
    · have hmpos : 0 < m (W ω) := lt_of_lt_of_le hpos (le_push_apply W hμ.1 ω)
      have hypos : 0 < y ω := div_pos (mul_pos (hPpos ω) hmpos) (hρ _)
      have hly : log (y ω) = log (P ω) + log (m (W ω)) - log (ρ (W ω)) := by
        simp only [hy_def]
        rw [Real.log_div (mul_pos (hPpos ω) hmpos).ne' (hρ _).ne',
          Real.log_mul (hPpos ω).ne' hmpos.ne']
      rw [mul_log_div_eq (hPpos ω).ne', Real.log_div hmpos.ne' (hρ _).ne']
      calc μ ω - y ω ≤ μ ω * (log (μ ω) - log (y ω)) := gibbs_pt hpos.le hypos
        _ = _ := by rw [hly]; ring
  have := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => key ω
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμ.2, hy] at this
  linarith

/-- Donsker–Varadhan (finite form): `Σ ν log h ≤ KL ν ρ + log Σ ρ h`. -/
lemma dv_ineq {α : Type*} [Fintype α] {ν ρ h : α → ℝ} (hν : IsLaw ν) (hρ : ∀ x, 0 < ρ x)
    (hh : ∀ x, 0 < h x) :
    ∑ x, ν x * log (h x) ≤ KL ν ρ + log (∑ x, ρ x * h x) := by
  set Z := ∑ x, ρ x * h x with hZ_def
  have hZ : 0 < Z := by
    obtain ⟨x, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hν.2 ▸ one_ne_zero)
    exact Finset.sum_pos (fun y _ => mul_pos (hρ y) (hh y)) ⟨x, Finset.mem_univ x⟩
  have key : ∀ x, ν x - ρ x * h x / Z ≤
      ν x * log (ν x / ρ x) - ν x * log (h x) + ν x * log Z := by
    intro x
    have hq : 0 < ρ x * h x / Z := div_pos (mul_pos (hρ x) (hh x)) hZ
    have hl : log (ρ x * h x / Z) = log (ρ x) + log (h x) - log Z := by
      rw [Real.log_div (mul_pos (hρ x) (hh x)).ne' hZ.ne', Real.log_mul (hρ x).ne' (hh x).ne']
    rw [mul_log_div_eq (hρ x).ne']
    calc ν x - ρ x * h x / Z ≤ ν x * (log (ν x) - log (ρ x * h x / Z)) := gibbs_pt (hν.1 x) hq
      _ = _ := by rw [hl]; ring
  have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => key x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, hν.2, div_self hZ.ne'] at this
  unfold KL
  linarith

omit [DecidableEq X] in
/-- DV applied to `f^p`: `p Σ ν log f ≤ KL ν ρ + p log ‖f‖_p`. -/
lemma dv_lp {ν ρ f : X → ℝ} (hν : IsLaw ν) (hρ : ∀ x, 0 < ρ x) (hf : ∀ x, 0 < f x)
    {p : ℝ} (hp : 0 < p) :
    p * ∑ x, ν x * log (f x) ≤ KL ν ρ + p * log (lpNorm ρ p f) := by
  have hS : 0 < ∑ x, ρ x * f x ^ p := by
    obtain ⟨x, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hν.2 ▸ one_ne_zero)
    exact Finset.sum_pos (fun y _ => mul_pos (hρ y) (Real.rpow_pos_of_pos (hf y) p))
      ⟨x, Finset.mem_univ x⟩
  have h := dv_ineq hν hρ (h := fun x => f x ^ p) (fun x => Real.rpow_pos_of_pos (hf x) p)
  simp only [Real.log_rpow (hf _)] at h
  have e1 : ∑ x, ν x * (p * log (f x)) = p * ∑ x, ν x * log (f x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : p * log (lpNorm ρ p f) = log (∑ x, ρ x * f x ^ p) := by
    unfold lpNorm
    rw [Real.log_rpow hS]; field_simp
  rw [e1] at h; rw [e2]; exact h

/-- Prop 4.3 (approximate tensorisation) from the two inequalities of Prop 4.2. -/
theorem approx_tensor {P : Ω → ℝ} {ρ : X → ℝ} {W W' : Ω → X} (hS : WallSetup P ρ W W')
    {L η Cb : ℝ} (hη : η < 1) (hCb : 0 ≤ Cb)
    (h₁ : ∀ μ, IsLaw μ →
      KL (push W' μ) ρ ≤ L + η * KL (push W μ) ρ + Cb * (KL μ P - KL (push W μ) ρ))
    (h₂ : ∀ μ, IsLaw μ →
      KL (push W μ) ρ ≤ L + η * KL (push W' μ) ρ + Cb * (KL μ P - KL (push W' μ) ρ)) :
    ∀ μ, IsLaw μ →
      KL μ P ≤ (1 + Cb / (1 - η)) *
          ((KL μ P - KL (push W μ) ρ) + (KL μ P - KL (push W' μ) ρ)) + 2 * L / (1 - η) := by
  intro μ hμ
  have hρlaw : IsLaw ρ := hS.pushW ▸ isLaw_push W hS.law
  have hDW' : 0 ≤ KL (push W' μ) ρ := kl_nonneg (isLaw_push W' hμ) hρlaw hS.ρpos
  have hHW' : KL (push W' μ) ρ ≤ KL μ P := kl_push_le hS.pos hS.ρpos hS.pushW' hμ
  have a := h₁ μ hμ
  have b := h₂ μ hμ
  set D := KL μ P
  set DW := KL (push W μ) ρ
  set DW' := KL (push W' μ) ρ
  have hε : 0 < 1 - η := by linarith
  -- (1-η)(DW + DW') ≤ 2L + Cb (H + H')
  have hsum : (1 - η) * (DW + DW') ≤ 2 * L + Cb * ((D - DW) + (D - DW')) := by nlinarith
  have hsum' : DW + DW' ≤ (2 * L + Cb * ((D - DW) + (D - DW'))) / (1 - η) := by
    rw [le_div_iff₀ hε]; linarith
  have e : (1 + Cb / (1 - η)) * ((D - DW) + (D - DW')) + 2 * L / (1 - η)
      = (2 * L + Cb * ((D - DW) + (D - DW'))) / (1 - η) + ((D - DW) + (D - DW')) := by
    field_simp; ring
  rw [e]
  linarith

/-- Prop 5.1 (two-function inequality) from Prop 4.3. -/
theorem two_function {P : Ω → ℝ} {ρ : X → ℝ} {W W' : Ω → X} (hS : WallSetup P ρ W W')
    {C Δ' : ℝ} (hC : 1 ≤ C)
    (hAT : ∀ μ, IsLaw μ →
      KL μ P ≤ C * ((KL μ P - KL (push W μ) ρ) + (KL μ P - KL (push W' μ) ρ)) + Δ')
    (f g : X → ℝ) (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    ∑ ω, P ω * f (W ω) * g (W' ω)
      ≤ exp (Δ' / (2 * C - 1)) * lpNorm ρ (2 - 1 / C) f * lpNorm ρ (2 - 1 / C) g := by
  set p := 2 - 1 / C with hp_def
  have hC0 : 0 < C := by linarith
  have hinv : 1 / C ≤ 1 := by rw [div_le_one hC0]; exact hC
  have hp0 : 0 < p := by linarith
  have hpC : p * C = 2 * C - 1 := by rw [hp_def]; field_simp
  have h2C : 0 < 2 * C - 1 := by linarith
  set F : Ω → ℝ := fun ω => f (W ω) * g (W' ω) with hF_def
  have hF : ∀ ω, 0 < F ω := fun ω => mul_pos (hf _) (hg _)
  set Z := ∑ ω, P ω * F ω with hZ_def
  have hZ : 0 < Z := sum_mul_pos_of_law hS.law hS.pos hF
  set μ : Ω → ℝ := fun ω => P ω * F ω / Z with hμ_def
  have hμ : IsLaw μ := by
    refine ⟨fun ω => div_nonneg (mul_pos (hS.pos ω) (hF ω)).le hZ.le, ?_⟩
    rw [hμ_def]; simp only; rw [← Finset.sum_div, div_self hZ.ne']
  -- Gibbs equality case
  have hKL : KL μ P = ∑ ω, μ ω * log (F ω) - log Z := by
    unfold KL
    have : ∀ ω, μ ω * log (μ ω / P ω) = μ ω * log (F ω) - μ ω * log Z := by
      intro ω
      have e : μ ω / P ω = F ω / Z := by
        rw [hμ_def]; field_simp [(hS.pos ω).ne']
      rw [e, Real.log_div (hF ω).ne' hZ.ne']; ring
    rw [Finset.sum_congr rfl fun ω _ => this ω, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hμ.2, one_mul]
  have hsplit : ∑ ω, μ ω * log (F ω)
      = ∑ x, push W μ x * log (f x) + ∑ x, push W' μ x * log (g x) := by
    rw [sum_push_mul, sum_push_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hF_def]; simp only; rw [Real.log_mul (hf _).ne' (hg _).ne']; ring
  have hf' := dv_lp (isLaw_push W hμ) hS.ρpos hf hp0
  have hg' := dv_lp (isLaw_push W' hμ) hS.ρpos hg hp0
  have hA := hAT μ hμ
  set A := ∑ x, push W μ x * log (f x)
  set B := ∑ x, push W' μ x * log (g x)
  set D := KL μ P
  set DW := KL (push W μ) ρ
  set DW' := KL (push W' μ) ρ
  set lf := log (lpNorm ρ p f)
  set lg := log (lpNorm ρ p g)
  -- log Z = A + B - D
  have hlogZ : log Z = A + B - D := by linarith
  have h1 : C * (p * A) ≤ C * (DW + p * lf) := mul_le_mul_of_nonneg_left hf' hC0.le
  have h2 : C * (p * B) ≤ C * (DW' + p * lg) := mul_le_mul_of_nonneg_left hg' hC0.le
  have h3 : (2 * C - 1) * (A + B - D) ≤ Δ' + (2 * C - 1) * (lf + lg) := by
    have e1 : C * (p * A) = (2 * C - 1) * A := by rw [← hpC]; ring
    have e2 : C * (p * B) = (2 * C - 1) * B := by rw [← hpC]; ring
    have e3 : C * (DW + p * lf) = C * DW + (2 * C - 1) * lf := by rw [← hpC]; ring
    have e4 : C * (DW' + p * lg) = C * DW' + (2 * C - 1) * lg := by rw [← hpC]; ring
    rw [e1, e3] at h1; rw [e2, e4] at h2
    linarith
  have h4 : log Z ≤ Δ' / (2 * C - 1) + lf + lg := by
    rw [hlogZ]
    have : A + B - D ≤ (Δ' + (2 * C - 1) * (lf + lg)) / (2 * C - 1) := by
      rw [le_div_iff₀ h2C]; linarith
    have e : (Δ' + (2 * C - 1) * (lf + lg)) / (2 * C - 1) = Δ' / (2 * C - 1) + lf + lg := by
      field_simp; ring
    linarith
  have hNf : 0 < lpNorm ρ p f := by
    unfold lpNorm
    exact Real.rpow_pos_of_pos (sum_mul_pos_of_law (hS.pushW ▸ isLaw_push W hS.law) hS.ρpos
      fun x => Real.rpow_pos_of_pos (hf x) p) _
  have hNg : 0 < lpNorm ρ p g := by
    unfold lpNorm
    exact Real.rpow_pos_of_pos (sum_mul_pos_of_law (hS.pushW ▸ isLaw_push W hS.law) hS.ρpos
      fun x => Real.rpow_pos_of_pos (hg x) p) _
  have eZ : ∑ ω, P ω * f (W ω) * g (W' ω) = Z := by
    rw [hZ_def]; exact Finset.sum_congr rfl fun ω _ => by rw [hF_def]; simp only; ring
  rw [eZ, ← Real.exp_log hZ]
  calc exp (log Z) ≤ exp (Δ' / (2 * C - 1) + lf + lg) := Real.exp_le_exp.mpr h4
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hNf, Real.exp_log hNg]

/-- Duality step: a two-function inequality with exponent `p ∈ (1,2]` bounds
`T : L^p(ρ) → L^2(ρ)` on positive functions. -/
theorem T_bound {P : Ω → ℝ} {ρ : X → ℝ} {W W' : Ω → X} (hS : WallSetup P ρ W W')
    {p K : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (h2f : ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
      ∑ ω, P ω * f (W ω) * g (W' ω) ≤ K * lpNorm ρ p f * lpNorm ρ p g)
    (g : X → ℝ) (hg : ∀ x, 0 < g x) :
    lpNorm ρ 2 (Top P ρ W W' g) ≤ K * lpNorm ρ p g := by
  have hρlaw : IsLaw ρ := hS.pushW ▸ isLaw_push W hS.law
  set h := Top P ρ W W' g with hh_def
  -- the numerator of `Top` is the pushforward of `P g(W')`
  have hnum : ∀ x, push W (fun ω => P ω * g (W' ω)) x = ρ x * h x := by
    intro x
    rw [hh_def]; unfold Top push
    field_simp [(hS.ρpos x).ne']
  have hh : ∀ x, 0 < h x := by
    intro x
    have hx := hS.ρpos x
    rw [← hS.pushW] at hx
    unfold push at hx
    obtain ⟨ω, -, hω⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx.ne'
    have hWω : W ω = x := by by_contra hc; simp [hc] at hω
    have hpos : 0 < push W (fun ω => P ω * g (W' ω)) x := by
      unfold push
      refine Finset.sum_pos' (fun i _ => ?_) ⟨ω, Finset.mem_univ ω, ?_⟩
      · split_ifs
        · exact (mul_pos (hS.pos i) (hg _)).le
        · exact le_rfl
      · simp only [hWω, ite_true]; exact mul_pos (hS.pos ω) (hg _)
    rw [hnum] at hpos
    exact pos_of_mul_pos_right hpos (hS.ρpos x).le
  have hid : ∀ f : X → ℝ, ∑ ω, P ω * f (W ω) * g (W' ω) = ∑ x, ρ x * h x * f x := by
    intro f
    have := sum_push_mul W (fun ω => P ω * g (W' ω)) f
    simp only [hnum] at this
    rw [this]; exact Finset.sum_congr rfl fun ω _ => by ring
  set q := p / (p - 1) with hq_def
  have hp1' : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq2 : 2 ≤ q := by rw [hq_def, le_div_iff₀ hp1']; linarith
  have hq0 : 0 < q := by linarith
  set S := ∑ x, ρ x * h x ^ q with hS_def
  have hSpos : 0 < S := sum_mul_pos_of_law hρlaw hS.ρpos fun x => Real.rpow_pos_of_pos (hh x) q
  have hmain : ∑ x, ρ x * h x * h x ^ (q - 1)
      ≤ K * lpNorm ρ p (fun x => h x ^ (q - 1)) * lpNorm ρ p g :=
    (hid _).symm.le.trans (h2f _ g (fun x => Real.rpow_pos_of_pos (hh x) _) hg)
  have e1 : ∑ x, ρ x * h x * h x ^ (q - 1) = S := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have : h x ^ q = h x ^ (q - 1) * h x := by
      rw [← Real.rpow_add_one (hh x).ne']; ring_nf
    rw [this]; ring
  have e2 : lpNorm ρ p (fun x => h x ^ (q - 1)) = S ^ (1 / p) := by
    unfold lpNorm
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.rpow_mul (hh x).le]
    congr 2
    rw [hq_def]; field_simp; ring
  rw [e1, e2] at hmain
  have hSp : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hSpos _
  -- `S^(1/q) ≤ K ‖g‖_p`
  have hstep : S ^ (1 / q) ≤ K * lpNorm ρ p g := by
    have e3 : S ^ (1 / q) = S / S ^ (1 / p) := by
      have : 1 / q = 1 - 1 / p := by rw [hq_def]; field_simp
      rw [this, Real.rpow_sub hSpos, Real.rpow_one]
    have e4 : K * S ^ (1 / p) * lpNorm ρ p g = (K * lpNorm ρ p g) * S ^ (1 / p) := by ring
    rw [e3, div_le_iff₀ hSp, ← e4]
    exact hmain
  -- Jensen: `‖h‖_2 ≤ ‖h‖_q` on the probability space `ρ`
  set T := ∑ x, ρ x * h x ^ (2:ℝ) with hT_def
  have hT : 0 ≤ T := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hS.ρpos x).le (Real.rpow_nonneg (hh x).le _)
  have hq2' : 1 ≤ q / 2 := by linarith
  have hJ := (convexOn_rpow hq2').map_sum_le (t := Finset.univ) (w := ρ)
    (p := fun x => h x ^ (2:ℝ)) (fun i _ => (hS.ρpos i).le) hρlaw.2
    (fun i _ => Set.mem_Ici.mpr (Real.rpow_nonneg (hh i).le _))
  simp only [smul_eq_mul] at hJ
  have e5 : ∑ x, ρ x * (h x ^ (2:ℝ)) ^ (q / 2) = S := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.rpow_mul (hh x).le]; congr 2; ring
  rw [e5] at hJ
  have e6 : lpNorm ρ 2 h = (T ^ (q / 2)) ^ (1 / q) := by
    unfold lpNorm
    rw [← Real.rpow_mul hT]; congr 1; field_simp
  rw [e6]
  exact (Real.rpow_le_rpow (Real.rpow_nonneg hT _) hJ (by positivity)).trans hstep

/-- Composition: Prop 4.2's two inequalities ⇒ `‖T g‖₂ ≤ e^Δ ‖g‖_p` for `g > 0`,
with the constants of Thm 1.1. -/
theorem conjA_abstract {P : Ω → ℝ} {ρ : X → ℝ} {W W' : Ω → X} (hS : WallSetup P ρ W W')
    {L η Cb : ℝ} (hη : η < 1) (hCb : 0 < Cb) (hL : 0 ≤ L)
    (h₁ : ∀ μ, IsLaw μ →
      KL (push W' μ) ρ ≤ L + η * KL (push W μ) ρ + Cb * (KL μ P - KL (push W μ) ρ))
    (h₂ : ∀ μ, IsLaw μ →
      KL (push W μ) ρ ≤ L + η * KL (push W' μ) ρ + Cb * (KL μ P - KL (push W' μ) ρ))
    (g : X → ℝ) (hg : ∀ x, 0 < g x) :
    let C := 1 + Cb / (1 - η)
    let Δ := (2 * L / (1 - η)) / (2 * C - 1)
    lpNorm ρ 2 (Top P ρ W W' g) ≤ exp Δ * lpNorm ρ (2 - 1 / C) g := by
  intro C Δ
  have hε : 0 < 1 - η := by linarith
  have hC1 : 1 < C := by
    have : 0 < Cb / (1 - η) := div_pos hCb hε
    show 1 < 1 + Cb / (1 - η); linarith
  have hC0 : 0 < C := by linarith
  have hAT := approx_tensor hS hη hCb.le h₁ h₂
  have h2f := two_function hS hC1.le hAT
  have hp1 : 1 < 2 - 1 / C := by
    have : 1 / C < 1 := by rw [div_lt_one hC0]; exact hC1
    linarith
  have hp2 : 2 - 1 / C ≤ 2 := by
    have : 0 < 1 / C := by positivity
    linarith
  exact T_bound hS hp1 hp2 h2f g hg

end PCG
