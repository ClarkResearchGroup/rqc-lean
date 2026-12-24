import StrongDesign.Core.CutBoundary
import StrongDesign.Core.InfluenceDecay

/-!
# Random edges with a hitting bound

`T` independent random edges with law `w`. If `τ` gates make every site active from every other site with
probability at least `c`, then blocks of `τ` gates have all pair influences at least `c`, so the influence deficit
decays geometrically in the number of blocks (`influence_deficit_concat_le`). The influence criterion `influenceUpper`
then bounds one forward and one backward query. Two queries in the same direction follow from the connectivity criterion
`connectivityTheorem` and a lower bound on the cut weights.

## Main results (namespace `StrongDesign`)

* `voterInfluence_iid`: the pair influence of `T` random edges is the probability `∑_{D ∋ x} P^T({y}, D)` of the
  annealed voter chain.
* `advantage_iid_blocks`: `T = k τ + r` gates are `k` independent blocks of `τ` gates and one block of `r` gates.
* **`annAdvantage_le_of_hit`**: advantage at most `ε` after `T ≥ τ (4/(3c) log (2n²/ε) + 1)` gates, if also
  `T ≥ (18/m) log (n/ε)` with `m` a lower bound on every cut weight.
-/

open Finset

noncomputable section

namespace StrongDesign

open RandomSchedule

variable {n q : ℕ} {w : Edge n → ℝ}

/-- The pair influence of `T` i.i.d. gates is a hitting probability of the annealed voter chain. -/
theorem voterInfluence_iid (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) (x y : Fin n) :
    (concat (List.replicate T (edgeBlock w h0 h1))).voterInfluence q x y =
      ∑ D, (annVoter q w ^ T) {y} D * if x ∈ D then 1 else 0 := by
  unfold RandomSchedule.voterInfluence
  rw [Boundary.mean_concat_edgeBlock, ← sum_schedWeight_voterKernel q w T]
  simp only [Coins.ex_ofFn_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  by_cases hx : x ∈ D
  · simp [hx, Matrix.sum_apply]
  · simp [hx]

/-- Independent blocks of `τ` equal parts, `k` times, are `k τ` parts. -/
theorem mean_concat_replicate_blocks (E : RandomSchedule n) (τ k : ℕ) (f : List (Edge n) → ℝ) :
    (concat (List.replicate k (concat (List.replicate τ E)))).mean f =
      (concat (List.replicate (k * τ) E)).mean f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, mean_concat_cons, show (k + 1) * τ = τ + k * τ by ring, List.replicate_add,
      mean_concat_append]
    simp only [ih]

/-- A concatenation of one block. -/
theorem mean_concat_singleton (B : RandomSchedule n) (f : List (Edge n) → ℝ) : (concat [B]).mean f = B.mean f := by
  simp only [mean_concat_cons, mean_concat_nil, List.append_nil]

/-- `k τ + r` gates as `k` blocks of `τ` gates and a remainder. -/
theorem advantage_iid_blocks [NeZero q] (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (τ k r : ℕ) (Q₁ Q₂ : Query)
    {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    annAdvantage (q := q) w (k * τ + r) Q₁ Q₂ x =
      (concat (List.replicate k (concat (List.replicate τ (edgeBlock w h0 h1))) ++
        [concat (List.replicate r (edgeBlock w h0 h1))])).advantage Q₁ Q₂ x := by
  rw [Boundary.annAdvantage_eq_concat w h0 h1]
  unfold RandomSchedule.advantage
  congr 2
  rw [List.replicate_add, mean_concat_append, mean_concat_append, mean_concat_replicate_blocks]
  simp only [mean_concat_singleton]

/-- **Strong 2-design from a hitting bound**, through the influence and connectivity criteria. -/
theorem annAdvantage_le_of_hit [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    {τ : ℕ} {c m ε : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (hhit : ∀ x y : Fin n, x ≠ y → c ≤ ∑ D, (annVoter q w ^ τ) {y} D * if x ∈ D then 1 else 0)
    (hm : 0 < m) (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → m ≤ cutW w A) (hε : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ}
    (hT : τ * (4 / (3 * c) * Real.log (2 * (n : ℝ) ^ 2 / ε) + 1) ≤ T) (hTm : 18 / m * Real.log (n / ε) ≤ T)
    (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  classical
  by_cases hQ : Q₁.forward = Q₂.forward
  · exact Boundary.same_le hq hn w h0 h1 hm hcut hε hε1 T hTm Q₁ Q₂ hQ x
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin q) (Fin q) ℂ, NotScalar a := by
    refine ⟨Matrix.single (⟨0, by omega⟩ : Fin q) ⟨0, by omega⟩ (1 : ℂ), fun z hz => ?_⟩
    have e0 := congrFun (congrFun hz ⟨0, by omega⟩) ⟨0, by omega⟩
    have e1 := congrFun (congrFun hz ⟨1, by omega⟩) ⟨1, by omega⟩
    simp [Fin.ext_iff] at e0 e1
    exact one_ne_zero (e0.trans e1.symm)
  set B := concat (List.replicate τ (edgeBlock w h0 h1)) with hB
  have hinf : B.Influences c a := by
    intro s t hst
    rw [B.influence_eq_voterInfluence hq ha, hB, voterInfluence_iid]
    exact hhit s t hst
  have hc1 : c ≤ 1 := le_one_of_crossesCuts hn (crossesCuts_of_voterInfluence (q := q) B fun s t hst => by
    rw [← B.influence_eq_voterInfluence hq ha]
    exact hinf s t hst)
  set k := T / τ with hk
  have hdecomp : T = k * τ + T % τ := (Nat.div_add_mod' T τ).symm
  have hcount : k ≤ countBlocks (RandomSchedule.Influences c a)
      (List.replicate k B ++ [concat (List.replicate (T % τ) (edgeBlock w h0 h1))]) := by
    unfold countBlocks
    rw [List.countP_append, List.countP_replicate, ite_eq_left (by simpa using hinf)]
    exact Nat.le_add_right _ _
  have hadv : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) *
      (n * (((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ k)) := by
    have h := advantage_mixed_le_of_influences hq hn _ k hc.le ha hcount Q₁ Q₂ hQ x
    rwa [hB, ← advantage_iid_blocks h0 h1 τ k (T % τ) Q₁ Q₂ x, ← hdecomp] at h
  refine hadv.trans ?_
  have hsq : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [hq']
  have hsq0 : 0 < 1 / (q : ℝ) ^ 2 := by positivity
  have hr0 : 0 ≤ 1 - c * (1 - 1 / (q : ℝ) ^ 2) := by nlinarith only [mul_pos hc hsq0, hc1]
  have hr1 : 1 - c * (1 - 1 / (q : ℝ) ^ 2) ≤ Real.exp (-(3 / 4 * c)) := by
    refine le_trans ?_ (Real.one_sub_le_exp_neg _)
    nlinarith only [mul_le_mul_of_nonneg_left hsq hc.le]
  have hkT : (T : ℝ) < τ * (k + 1) := by
    have h := Nat.lt_mul_div_succ T hτ
    exact_mod_cast h
  have hk1 : 4 / (3 * c) * Real.log (2 * (n : ℝ) ^ 2 / ε) ≤ k := by
    have h := lt_of_mul_lt_mul_left (hT.trans_lt hkT) hτ'.le
    linarith only [h]
  have hk2 : Real.log (2 * (n : ℝ) ^ 2 / ε) ≤ 3 / 4 * c * k := by
    have h := mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ 3 / 4 * c)
    have e : 3 / 4 * c * (4 / (3 * c) * Real.log (2 * (n : ℝ) ^ 2 / ε)) = Real.log (2 * (n : ℝ) ^ 2 / ε) := by
      field_simp
    linarith only [h, e]
  have hpow : (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ k ≤ ε / (2 * (n : ℝ) ^ 2) := by
    refine (pow_le_pow_left₀ hr0 hr1 k).trans ?_
    rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by positivity)]
    have e : Real.log (ε / (2 * (n : ℝ) ^ 2)) = -Real.log (2 * (n : ℝ) ^ 2 / ε) := by rw [← Real.log_inv, inv_div]
    rw [e]
    linarith only [hk2]
  have hfac : ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) ≤ 2 := by
    rw [div_le_iff₀ (by nlinarith only [hq'])]
    nlinarith only [hq']
  have hpow0 := pow_nonneg hr0 k
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith only [this]
  calc ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) * (n * (((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ k))
      ≤ 2 * (n * (n * (ε / (2 * (n : ℝ) ^ 2)))) := by
        refine mul_le_mul hfac (mul_le_mul_of_nonneg_left ?_ hn0.le) (by positivity) two_pos.le
        exact mul_le_mul (by linarith only) hpow hpow0 hn0.le
    _ = ε := by field_simp

end StrongDesign

end
