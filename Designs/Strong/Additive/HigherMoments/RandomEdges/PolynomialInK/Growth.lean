import Designs.Graphs.GraphPacking
import Designs.KCopies.Averages.RandomEdge
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.EdgeSums
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step4PairsAreRare.Growth
import Designs.Strong.Additive.HigherMoments.Sweeps.SeedFilter

/-!
# Bell weights under random edges: from `D₀ α^|A|` to twice the random value

A traceless state `σ` whose Bell weights are at most `D₀ α^|A|`, `α = colourAlpha q k`, is subjected to `s` uniformly
random edges of a connected, `c`-edge-connected graph with `E` edges. After `s ≥ (25 k/9) (E/rcSigma c) (log D₀ + 2 L log q)`
gates every Bell weight on at most `L` sites is at most twice its value `u_S = q^(−2|S|)` in a random state.

As in `Sweeps/ColouringBurnIn.lean`, the function `q^(−|A|) + D₀ μ^t (q α)^|A|` (the second term `0` on `∅` and on all
sites) dominates `q^|A| tr(Ω_A Φ^t σ)`. A random edge crosses a nontrivial set with probability at least
`rcSigma c / E`, so one gate multiplies the second term by at most `1 − (9/(25 k)) rcSigma c / E`.

## Main results

* **`latPair_annChanW_le_two_bellU`**: the bound `2 u_S` for one label `(i, j)`;
* **`bellK_annChanW_mixId_le`**: the bound `3 u_S` for the average over the labels, when the start state is mixed with
  a weight `δ ≤ 1` of the maximally mixed state.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour

variable {n q r r' k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-! ## One random edge -/

/-- Arithmetic of the average over the edges. -/
theorem growthPk_avg_arith {E b ρ X Z : ℝ} (hE : E ≠ 0) (h : ρ * E = b) :
    1 / (2 * E) * (2 * E * X + 2 * (b * Z)) = X + ρ * Z := by
  subst h
  have h1 : 1 / (2 * E) * (2 * E) = 1 := by
    rw [one_div, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hE)]
  linear_combination (X + ρ * Z) * h1

/-- **Average over a random edge.** If `f e ≤ X` on the edges that do not cross the boundary of `A` and `f e ≤ Y` on
the edges that do, the average of `f` over the edges of `G` is at most `X + (|∂A| / E) (Y − X)`. -/
theorem sum_reW_mul_le_of_crosses (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G) (f : Edge n → ℝ)
    (A : Finset (Fin n)) {X Y : ℝ} (hX : ∀ e, ¬ SweepColour.Crosses e A → f e ≤ X)
    (hY : ∀ e, SweepColour.Crosses e A → f e ≤ Y) :
    ∑ e, reW G e * f e ≤ X + ((SetChain.bd G A).card : ℝ) / (reE G : ℝ) * (Y - X) := by
  have hE' : (reE G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hE.ne'
  have hw : (0 : ℝ) ≤ 1 / (2 * (reE G : ℝ)) := by positivity
  have hedge : ∀ e : Edge n, reW G e * f e ≤
      1 / (2 * (reE G : ℝ)) * ((if G.Adj e.1.1 e.1.2 then X else 0) +
        (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then Y - X else 0) +
        (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then Y - X else 0)) := by
    intro e
    by_cases hadj : G.Adj e.1.1 e.1.2
    swap
    · simp [reW, hadj]
    have h0 : reW G e = 1 / (2 * (reE G : ℝ)) := by simp [reW, hadj]
    rw [h0]
    refine mul_le_mul_of_nonneg_left ?_ hw
    by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A
    · have h := hX e (fun hc => hc (iff_of_true h1 h2))
      simpa [hadj, h1, h2] using h
    · have h := hY e (fun hc => h2 (hc.1 h1))
      simpa [hadj, h1, h2] using h
    · have h := hY e (fun hc => h1 (hc.2 h2))
      simpa [hadj, h1, h2] using h
    · have h := hX e (fun hc => hc (iff_of_false h1 h2))
      simpa [hadj, h1, h2] using h
  refine (Finset.sum_le_sum fun e _ => hedge e).trans (le_of_eq ?_)
  rw [sum_edge_bound G A X (fun _ => Y), Finset.sum_const, nsmul_eq_mul]
  exact growthPk_avg_arith hE' (div_mul_cancel₀ _ hE')

/-- The scaled Bell weight after one random edge is the average over the edges. -/
theorem walkH_avgGateCEw (w : Edge n → ℝ) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) (A : Finset (Fin n)) :
    walkH i j (avgGateCEw (r + 1) (r' + 1) α w σ) A =
      ∑ e, w e * walkH i j (gateCE (r + 1) (r' + 1) α e σ) A := by
  unfold walkH
  rw [re_trace_mul_avgGateCEw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _

/-- One fixed gate keeps the barrier, and improves its second term by the factor `burnMu` on the sets it crosses. -/
theorem barrier_gateCE (hq : 2 ≤ q) (hk : 2 ≤ k) (i : Fin (r + 1)) (j : Fin (r' + 1))
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} {D : ℝ} (hD : 0 ≤ D)
    (h : Barrier k i j σ D) (e : Edge n) :
    Barrier k i j (gateCE (r + 1) (r' + 1) α e σ) D ∧
      ∀ A : Finset (Fin n), SweepColour.Crosses e A →
        walkH i j (gateCE (r + 1) (r' + 1) α e σ) A ≤ ((q : ℝ) ^ A.card)⁻¹ + D * burnMu q k * burnG q k A := by
  have hl := walk_list (α := α) hq hk i j hD h [e]
  have he : chanList (r + 1) (r' + 1) α [e] σ = gateCE (r + 1) (r' + 1) α e σ := by
    rw [chanList_cons, chanList_nil]
  rw [he] at hl
  refine ⟨hl.1, fun A hA => hl.2 A ?_ ?_ ⟨e, by simp, hA⟩⟩
  · rintro rfl
    exact hA (by simp)
  · rintro rfl
    exact hA (by simp)

/-- Arithmetic of one step: a set crossed with probability at least `ρ`, gain `μ ≤ 1 − γ` at a crossing. -/
theorem growthPk_step_arith {u D g μ γ ρ ρA : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g) (hγ : 0 ≤ γ) (hμ : μ ≤ 1 - γ)
    (hρ : 0 ≤ ρ) (hρA : ρ ≤ ρA) :
    u + D * g + ρA * (u + D * μ * g - (u + D * g)) ≤ u + D * (1 - γ * ρ) * g := by
  have h1 : ρ * γ ≤ ρA * (1 - μ) := mul_le_mul hρA (by linarith) hγ (hρ.trans hρA)
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hD hg)
  have e1 : u + D * g + ρA * (u + D * μ * g - (u + D * g)) = u + D * g - D * g * (ρA * (1 - μ)) := by ring
  have e2 : u + D * (1 - γ * ρ) * g = u + D * g - D * g * (ρ * γ) := by ring
  rw [e1, e2]
  exact sub_le_sub_left h2 _

/-- **The barrier under one random edge**: the factor of the second term is multiplied by
`1 − (9/(25 k)) rcSigma c / E`. -/
theorem barrier_avgGateCEw (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) (i : Fin (r + 1)) (j : Fin (r' + 1))
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} {D : ℝ} (hD : 0 ≤ D)
    (h : Barrier k i j σ D) :
    Barrier k i j (avgGateCEw (r + 1) (r' + 1) α (reW G) σ)
      (D * (1 - 9 / (25 * (k : ℝ)) * (rcSigma c / (reE G : ℝ)))) := by
  have hE : 0 < reE G := reE_pos hn hconn
  have hEpos : (0 : ℝ) < reE G := by exact_mod_cast hE
  intro A
  rw [walkH_avgGateCEw]
  by_cases hA : A = ∅ ∨ A = Finset.univ
  · have hz : burnG q k A = 0 := ite_eq_left hA
    have hb : ∀ e : Edge n, walkH i j (gateCE (r + 1) (r' + 1) α e σ) A ≤ ((q : ℝ) ^ A.card)⁻¹ := fun e => by
      have h1 := (barrier_gateCE hq hk i j hD h e).1 A
      rw [hz, mul_zero, add_zero] at h1
      exact h1
    rw [hz, mul_zero, add_zero]
    calc ∑ e, reW G e * walkH i j (gateCE (r + 1) (r' + 1) α e σ) A
        ≤ ∑ e, reW G e * ((q : ℝ) ^ A.card)⁻¹ :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hb e) (reW_nonneg G e)
      _ = ((q : ℝ) ^ A.card)⁻¹ := by rw [← Finset.sum_mul, sum_reW hE, one_mul]
  · rw [not_or] at hA
    have hcard : A.card < n := by
      have := (Finset.card_lt_iff_ne_univ A).2 hA.2
      simpa using this
    have hbd := div_le_div_of_nonneg_right
      (rcSigma_le_card_bd hconn hc A (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA.1)) hcard) hEpos.le
    have hρ0 : 0 ≤ rcSigma c / (reE G : ℝ) := div_nonneg (rcSigma_pos c).le hEpos.le
    have h1 := sum_reW_mul_le_of_crosses G hE (fun e => walkH i j (gateCE (r + 1) (r' + 1) α e σ) A) A
      (X := ((q : ℝ) ^ A.card)⁻¹ + D * burnG q k A)
      (Y := ((q : ℝ) ^ A.card)⁻¹ + D * burnMu q k * burnG q k A)
      (fun e _ => (barrier_gateCE hq hk i j hD h e).1 A)
      (fun e he => (barrier_gateCE hq hk i j hD h e).2 A he)
    exact h1.trans (growthPk_step_arith hD (burnG_nonneg (by omega) (by omega) A) (by positivity)
      (burnMu_le hq hk) hρ0 hbd)

/-! ## Many random edges -/

/-- The factor `1 − (9/(25 k)) ρ` is nonnegative for `ρ ≤ 1`. -/
theorem growthPk_factor_nonneg (hk : 2 ≤ k) {ρ : ℝ} (hρ1 : ρ ≤ 1) : 0 ≤ 1 - 9 / (25 * (k : ℝ)) * ρ := by
  have h0 := burnMu_nonneg (q := 2) (d := k) (by norm_num) (by omega)
  have h1 := burnMu_le (q := 2) (d := k) le_rfl hk
  have h2 : 9 / (25 * (k : ℝ)) * ρ ≤ 9 / (25 * (k : ℝ)) := mul_le_of_le_one_right (by positivity) hρ1
  linarith

/-- **The barrier under `T` random edges.** -/
theorem barrier_annChanW (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) (i : Fin (r + 1)) (j : Fin (r' + 1))
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} {D : ℝ} (hD : 0 ≤ D)
    (h : Barrier k i j σ D) (T : ℕ) :
    Barrier k i j (annChanW (r + 1) (r' + 1) α (reW G) T σ)
      (D * (1 - 9 / (25 * (k : ℝ)) * (rcSigma c / (reE G : ℝ))) ^ T) := by
  have hν := growthPk_factor_nonneg hk (rcSigma_div_reE_le_one hn hconn hc)
  induction T with
  | zero =>
    rw [annChanW_zero, pow_zero, mul_one]
    exact h
  | succ T ih =>
    rw [annChanW_succ, pow_succ, ← mul_assoc]
    exact barrier_avgGateCEw hq hk hn hconn hc i j (mul_nonneg hD (pow_nonneg hν T)) ih

/-- The barrier holds at the start with the factor `D₀`: on all sites the weight of a traceless state is `0`. -/
theorem barrier_of_capH (hq : 2 ≤ q)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hh : harmProj n q (r + 1) (r' + 1) α * σ = σ) {D₀ : ℝ}
    (hcap : CapH n q (fun A => D₀ * colourAlpha q k ^ A.card) (r + 1) (r' + 1) α σ) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : Barrier k i j σ D₀ := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hQ : (1 - pairProj (n := n) (q := q) r r' α) * σ = σ := hh
  have hbell : ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α A i j * σ).trace.re ≤ D₀ * colourAlpha q k ^ A.card := hcap
  intro A
  unfold walkH burnG
  split_ifs with h
  · rcases h with rfl | rfl
    · rw [latPair_empty hq1, Matrix.one_mul, hσ.2]
      simp
    · rw [latPair_univ, globalPair_weight_eq_zero hσ.1 hQ, mul_zero, mul_zero, add_zero]
      positivity
  · have h1 := mul_le_mul_of_nonneg_left (hbell A i j) (pow_nonneg hq0.le A.card)
    have e : (q : ℝ) ^ A.card * (D₀ * colourAlpha q k ^ A.card) = D₀ * ((q : ℝ) * colourAlpha q k) ^ A.card := by
      rw [mul_pow]; ring
    have h2 : (0 : ℝ) ≤ ((q : ℝ) ^ A.card)⁻¹ := by positivity
    linarith

/-! ## The number of gates -/

/-- The number of gates cancels the rate: `(9/(25 K)) ρ · ((25 K/9) (1/ρ) X) = X`. -/
theorem growthPk_rate_cancel {K ρ X : ℝ} (hK : 0 < K) (hρ : 0 < ρ) :
    9 / (25 * K) * ρ * (25 * K / 9 * (1 / ρ) * X) = X := by
  have hK' : 25 * K ≠ 0 := by positivity
  have e1 : 9 / (25 * K) * (25 * K / 9) = 1 := by
    rw [div_mul_div_comm, mul_comm (9 : ℝ) (25 * K), div_self (mul_ne_zero hK' (by norm_num))]
  have e2 : ρ * (1 / ρ) = 1 := mul_one_div_cancel hρ.ne'
  calc 9 / (25 * K) * ρ * (25 * K / 9 * (1 / ρ) * X)
      = 9 / (25 * K) * (25 * K / 9) * (ρ * (1 / ρ)) * X := by ring
    _ = X := by rw [e1, e2, one_mul, one_mul]

/-- After `s ≥ (25 k/9) (1/ρ) (log D₀ + 2 L log q)` steps, `D₀ (1 − (9/(25 k)) ρ)^s ≤ q^(−2L)`. -/
theorem growthPk_transient_le (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ ρ : ℝ} (hD : 1 ≤ D₀) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {L s : ℕ} (hs : 25 * (k : ℝ) / 9 * (1 / ρ) * (Real.log D₀ + 2 * (L : ℝ) * Real.log q) ≤ s) :
    D₀ * (1 - 9 / (25 * (k : ℝ)) * ρ) ^ s ≤ (((q : ℝ) ^ L) ^ 2)⁻¹ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hD0 : 0 < D₀ := by linarith
  have h1 : Real.log D₀ + 2 * (L : ℝ) * Real.log q ≤ 9 / (25 * (k : ℝ)) * ρ * s := by
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 9 / (25 * (k : ℝ)) * ρ by positivity)
    rwa [growthPk_rate_cancel hkR hρ0] at h
  have h2 : (1 - 9 / (25 * (k : ℝ)) * ρ) ^ s ≤ Real.exp (-(Real.log D₀ + 2 * (L : ℝ) * Real.log q)) := by
    refine (pow_le_pow_left₀ (growthPk_factor_nonneg hk hρ1) (Real.one_sub_le_exp_neg _) s).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have e : (s : ℝ) * -(9 / (25 * (k : ℝ)) * ρ) = -(9 / (25 * (k : ℝ)) * ρ * s) := by ring
    rw [e]
    exact neg_le_neg h1
  refine (mul_le_mul_of_nonneg_left h2 hD0.le).trans (le_of_eq ?_)
  have e : Real.exp (2 * (L : ℝ) * Real.log q) = ((q : ℝ) ^ L) ^ 2 := by
    rw [← pow_mul, ← Real.exp_log (pow_pos hq0 (L * 2)), Real.log_pow]
    congr 1; push_cast; ring
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hD0, e, ← mul_assoc,
    mul_inv_cancel₀ hD0.ne', one_mul]

/-- A barrier with a factor at most `q^(−2L)` bounds the Bell weights on at most `L` sites by `2 u_S`. -/
theorem latPair_le_two_bellU_of_barrier (hq : 2 ≤ q) (hk : 2 ≤ k) {i : Fin (r + 1)} {j : Fin (r' + 1)}
    {τ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} {D : ℝ} (hD : 0 ≤ D)
    (h : Barrier k i j τ D) {L : ℕ} (hsmall : D ≤ (((q : ℝ) ^ L) ^ 2)⁻¹) (S : Finset (Fin n)) (hS : S.card ≤ L) :
    (latPair α S i j * τ).trace.re ≤ 2 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  have hk1 : 1 ≤ k := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hα0 := colourAlpha_pos (d := k) hq1 hk1
  have hα1 := colourAlpha_le_one (d := k) hq1
  have hu : bellU q S = (((q : ℝ) ^ S.card) ^ 2)⁻¹ := rfl
  have hLS : (((q : ℝ) ^ L) ^ 2)⁻¹ ≤ bellU q S := by
    rw [hu]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hqR hS) 2)
  have hG' : burnG q k S * ((q : ℝ) ^ S.card)⁻¹ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (burnG_le hq1 hk1 S) (by positivity)).trans ?_
    rw [mul_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]
    exact pow_le_one₀ hα0.le hα1
  have h6 := mul_le_mul_of_nonneg_right (h S) (show (0 : ℝ) ≤ ((q : ℝ) ^ S.card)⁻¹ by positivity)
  unfold walkH at h6
  rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul] at h6
  have e : (((q : ℝ) ^ S.card)⁻¹ + D * burnG q k S) * ((q : ℝ) ^ S.card)⁻¹ =
      bellU q S + D * (burnG q k S * ((q : ℝ) ^ S.card)⁻¹) := by
    rw [hu, ← inv_pow, ← inv_pow]; ring
  have h7 : D * (burnG q k S * ((q : ℝ) ^ S.card)⁻¹) ≤ D := mul_le_of_le_one_right hD hG'
  linarith

/-! ## The bounds on the Bell weights -/

/-- **Bell weights after `s` random edges**: at most `2 u_S` for `|S| ≤ L`. -/
theorem latPair_annChanW_le_two_bellU (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hh : harmProj n q (r + 1) (r' + 1) α * σ = σ) {D₀ : ℝ} (hD : 1 ≤ D₀)
    (hcap : CapH n q (fun A => D₀ * colourAlpha q k ^ A.card) (r + 1) (r' + 1) α σ) {L s : ℕ}
    (hs : 25 * (k : ℝ) / 9 * ((reE G : ℝ) / rcSigma c) * (Real.log D₀ + 2 * (L : ℝ) * Real.log q) ≤ s)
    (S : Finset (Fin n)) (hS : S.card ≤ L) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair α S i j * annChanW (r + 1) (r' + 1) α (reW G) s σ).trace.re ≤ 2 * bellU q S := by
  have hEpos : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  have hρ0 : 0 < rcSigma c / (reE G : ℝ) := div_pos (rcSigma_pos c) hEpos
  have hρ1 := rcSigma_div_reE_le_one hn hconn hc
  have hD0 : 0 ≤ D₀ := by linarith
  have h1 := barrier_annChanW hq hk hn hconn hc i j hD0 (barrier_of_capH hq hσ hh hcap i j) s
  have h2 := growthPk_transient_le hq hk hD hρ0 hρ1 (L := L) (s := s) (by rwa [one_div_div])
  exact latPair_le_two_bellU_of_barrier hq hk
    (mul_nonneg hD0 (pow_nonneg (growthPk_factor_nonneg hk hρ1) s)) h1 h2 S hS

/-- **Averaged Bell weights after `s` random edges, regularised start state**: at most `3 u_S` for `|S| ≤ L`. -/
theorem bellK_annChanW_mixId_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hh : harmProj n q (r + 1) (r' + 1) α * σ = σ) {D₀ : ℝ} (hD : 1 ≤ D₀)
    (hcap : CapH n q (fun A => D₀ * colourAlpha q k ^ A.card) (r + 1) (r' + 1) α σ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) {L s : ℕ}
    (hs : 25 * (k : ℝ) / 9 * ((reE G : ℝ) / rcSigma c) * (Real.log D₀ + 2 * (L : ℝ) * Real.log q) ≤ s)
    (S : Finset (Fin n)) (hS : S.card ≤ L) :
    (bellK α S * annChanW (r + 1) (r' + 1) α (reW G) s (Rqc.mixId δ σ)).trace.re ≤ 3 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn hconn)
  have hne : Nonempty (PReg n q r r' × α) := by
    rcases isEmpty_or_nonempty (PReg n q (r + 1) (r' + 1) × α) with h | h
    · have := hσ.2
      simp [Matrix.trace] at this
    · obtain ⟨w⟩ := h
      exact ⟨(pairSplit α 0 0 w).2⟩
  refine re_trace_bellK_le_of_latPair fun i j => ?_
  have h1 := latPair_annChanW_le_two_bellU hq hk hn hconn hc hσ hh hD hcap hs S hS i j
  have hu : 0 ≤ bellU q S := bellU_nonneg S
  have e : (δ / (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℝ)) * (latPair (q := q) α S i j).trace.re =
      δ * bellU q S := by
    rw [← re_trace_latPair_div (α := α) hq1 S i j]; ring
  have hmix : (latPair α S i j * annChanW (r + 1) (r' + 1) α (reW G) s (Rqc.mixId δ σ)).trace.re =
      (1 - δ) * (latPair α S i j * annChanW (r + 1) (r' + 1) α (reW G) s σ).trace.re + δ * bellU q S := by
    rw [Rqc.mixId, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
      annChanW_one (r + 1) (r' + 1) α (reW G) hw1 s, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
      smul_eq_mul, smul_eq_mul, e]
  rw [hmix]
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - δ by linarith)
  have h3 : (1 - δ) * (2 * bellU q S) ≤ 2 * bellU q S := mul_le_of_le_one_left (by linarith) (by linarith)
  have h4 : δ * bellU q S ≤ bellU q S := mul_le_of_le_one_left hu hδ1
  linarith

end StrongKDesign

end
