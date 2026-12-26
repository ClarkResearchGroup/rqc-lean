import Designs.TwoCopies.WeightFunction.WeightWindows
import Designs.TwoCopies.Criteria.RandomEdgeLyapunov
import Designs.TwoCopies.Criteria.RandomEdgeReduction

/-!
# Independently sampled edges: decay of the number of inactive sites

The potential is the one of Theorem W (`WProof.siteF`): the smallest relative weight of the inactive sites, over all
centres. One gate on a random edge multiplies it by at most `1 - w_min (q² - λ)/((q² + λ) Ω)` in expectation
(`Moving.edge_le`), where `w_min` is a lower bound for the probability of each edge. The rate used below,
`cU · kappaB`, is smaller.

## Main results

* `edgeRate_le_one`: `cU · kappaB ≤ 1`.
* `randomEdge_inactive`: after `T` gates, `5/3` times the expected number of inactive sites is at most
  `Ω² λ^{diam} (1 - cU · kappaB)^T`. This is the quantity in the influence criterion; used by
  `Designs/Strong/Additive/SecondMoments/RandomEdges/Volume.lean`.
* `tail_le`: the number of gates that makes `n` times this bound at most `ε`.

Theorem U for a general isoperimetric constant is in `Misc/Designs/StrongDesign/Potential/RandomEdges.lean`.
-/

open Real

noncomputable section

namespace StrongDesign

section Decay

open Coins Moving WProof

variable {n q : ℕ} {G : SimpleGraph (Fin n)} {w : Edge n → ℝ} {lam Ω wmin : ℝ}

/-- One step of the annealed voter model as an average over the first gate. -/
theorem annVoter_sum_ex (q : ℕ) (w : Edge n → ℝ) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ D, annVoter q w V D * F D = ∑ e, w e * ex q [e] V F := by
  rw [annVoter_apply_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : IsConflict V e
  · simp only [h, ↓reduceIte, ex_cons, ex_nil, step_true h, step_false h]
  · simp only [h, ↓reduceIte, ex_cons, ex_nil, step_of_not_conflict h]
    ring

/-- The two orientations of an edge of `G` have total probability at least `w_min`. -/
theorem wmin_le_sum (hw : ∀ e, 0 ≤ w e) (hwe : ∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e))
    {x y : Fin n} (h : G.Adj x y) : wmin ≤ ∑ e : Edge n, if edgeSym e = s(x, y) then w e else 0 := by
  let e : Edge n := ⟨(x, y), h.ne⟩
  have hne : e ≠ edgeSwap e := fun h' => h.ne (congrArg (fun f : Edge n => f.1.1) h')
  rw [← Finset.sum_filter]
  calc wmin ≤ w e + w (edgeSwap e) := hwe e h
    _ = ∑ f ∈ ({e, edgeSwap e} : Finset (Edge n)), w f := (Finset.sum_pair hne).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) fun f _ _ => hw f
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.1 hf]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Sym2.eq_swap⟩

/-- `cU · kappaB` is at most `w_min` times the rate of one window. -/
theorem edgeRate_le (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (hΩ1 : 1 ≤ Ω) (hwmin : 0 ≤ wmin) :
    cU q lam * kappaB q lam wmin Ω ≤ wmin * (((q : ℝ) ^ 2 - lam) / (((q : ℝ) ^ 2 + lam) * Ω)) := by
  have hc := cU_pos q lam hlq
  have hΩ0 : 0 < Ω := by linarith only [hΩ1]
  have h1 : kappaB q lam wmin Ω ≤ wmin / Ω :=
    mul_le_of_le_one_right (div_nonneg hwmin hΩ0.le) (min_le_left _ _)
  calc cU q lam * kappaB q lam wmin Ω ≤ cU q lam * (wmin / Ω) := mul_le_mul_of_nonneg_left h1 hc.le
    _ ≤ (((q : ℝ) ^ 2 - lam) / ((q : ℝ) ^ 2 + lam)) * (wmin / Ω) :=
        mul_le_mul_of_nonneg_right (cU_le_rate q lam hl hlq) (div_nonneg hwmin hΩ0.le)
    _ = _ := by rw [← div_div]; ring

theorem edgeRate_le_one (hn : 2 ≤ n) (hG : G.Connected) (hs : IsSampling G w) (hl : 1 ≤ lam)
    (hlq : lam < (q : ℝ) ^ 2) (hΩ1 : 1 ≤ Ω) (hwmin : 0 ≤ wmin)
    (hwe : ∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) :
    cU q lam * kappaB q lam wmin Ω ≤ 1 := by
  obtain ⟨y, hy⟩ := exists_adj hn hG ⟨0, by omega⟩
  have h1 : wmin ≤ 1 := by
    refine (wmin_le_sum hs.1 hwe hy).trans ?_
    rw [← hs.2.1]
    exact Finset.sum_le_sum fun e _ => by split_ifs <;> [exact le_rfl; exact hs.1 e]
  have hΩ0 : 0 < Ω := by linarith only [hΩ1]
  have h2 : ((q : ℝ) ^ 2 - lam) / (((q : ℝ) ^ 2 + lam) * Ω) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (q : ℝ) ^ 2 + lam ≤ ((q : ℝ) ^ 2 + lam) * Ω := le_mul_of_one_le_right (by positivity) hΩ1
    linarith only [this, hl]
  have h3 : 0 ≤ ((q : ℝ) ^ 2 - lam) / (((q : ℝ) ^ 2 + lam) * Ω) :=
    div_nonneg (by linarith only [hlq]) (by positivity)
  exact (edgeRate_le hl hlq hΩ1 hwmin).trans ((mul_le_of_le_one_left h3 h1).trans h2)

/-- **Decay of the expected number of inactive sites** for gates on independent random edges. -/
theorem randomEdge_inactive (hn : 2 ≤ n) (hG : G.Connected) (hs : IsSampling G w) (hl : 1 ≤ lam)
    (hlq : lam < (q : ℝ) ^ 2) (hΩ : ∀ o, volW G lam o ≤ Ω) (hwmin : 0 < wmin)
    (hwe : ∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) (T : ℕ) (V : Finset (Fin n)) :
    5 / 3 * ∑ D, (annVoter q w ^ T) V D * inactive D ≤
      Ω ^ 2 * lam ^ G.diam * (1 - cU q lam * kappaB q lam wmin Ω) ^ T := by
  have hl0 : 0 < lam := by linarith only [hl]
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hΩ1 : 1 ≤ Ω := (one_le_volW G hl0 ⟨0, by omega⟩).trans (hΩ _)
  have hr := sub_nonneg.2 (edgeRate_le_one (q := q) hn hG hs hl hlq hΩ1 hwmin.le hwe)
  set r := 1 - cU q lam * kappaB q lam wmin Ω with hrdef
  obtain ⟨h1, h2, h3, h4⟩ := rate_le hl hlq.le hΩ hΩ1
  have hstep : ∀ V, ¬ Absorbed V → ∑ D, annVoter q w V D * siteF G lam D ≤ r * siteF G lam V := by
    intro V hA
    have hV : V ≠ ∅ := fun h => hA (Or.inl h)
    obtain ⟨o, ho, he⟩ := exists_isMin G lam V
    have hv : 0 ≤ (volW G lam o)⁻¹ := inv_nonneg.2 (zero_le_one.trans (one_le_volW G hl0 o))
    have h5 := edge_le (q := q) (o := o) hG hl h1 h2 h3 h4 hs.1 hs.2.1 hs.2.2 hwmin
      (fun c hc => wmin_le_sum hs.1 hwe (bfsPar_adj hG hc)) (Finset.nonempty_iff_ne_empty.2 hV) ho
    have h6 : (1 - wmin * (((q : ℝ) ^ 2 - lam) / (((q : ℝ) ^ 2 + lam) * Ω))) * defW G lam o V ≤
        r * defW G lam o V :=
      mul_le_mul_of_nonneg_right (by linarith only [hrdef, edgeRate_le (q := q) hl hlq hΩ1 hwmin.le])
        (defW_nonneg G hl0 o V)
    rw [annVoter_sum_ex, siteF, pot_of_ne hV, he]
    calc ∑ e, w e * ex q [e] V (pot G lam fun D => D)
        ≤ ∑ e, w e * ((volW G lam o)⁻¹ * ex q [e] V (defW G lam o)) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
            ((ex_mono q [e] V fun D => pot_le hl0 o D).trans_eq (ex_smul q [e] V _ _)) (hs.1 e)
      _ = (volW G lam o)⁻¹ * ∑ e, w e * ex q [e] V (defW G lam o) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ (volW G lam o)⁻¹ * (r * defW G lam o V) := mul_le_mul_of_nonneg_left (h5.trans h6) hv
      _ = r * (defW G lam o V / volW G lam o) := by rw [div_eq_mul_inv]; ring
  have hzero : ∀ V : Finset (Fin n), Absorbed V → siteF G lam V = 0 := by
    rintro V (rfl | rfl)
    · exact pot_empty
    · by_cases h : (Finset.univ : Finset (Fin n)) = ∅
      · rw [h]; exact pot_empty
      · rw [siteF, pot_of_ne h, relW_univ]
  have hdec := (annVoter_pow_lyap hr hs.1 hs.2.1 hzero hstep T V).trans
    (mul_le_mul_of_nonneg_left (siteF_le hl0 hΩ1 hΩ V) (pow_nonneg hr T))
  have h7 : ∑ D, (annVoter q w ^ T) V D * inactive D ≤
      Ω * lam ^ G.diam * ∑ D, (annVoter q w ^ T) V D * siteF G lam D := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ => ?_
    have := mul_le_mul_of_nonneg_left (inactive_le_siteF hG hl hΩ1 hΩ D) (annVoter_pow_nonneg (q := q) hs.1 T V D)
    linarith only [this]
  refine (mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left hdec (by positivity))) (by norm_num)).trans ?_
  exact five_thirds_le hl hΩ1 (pow_nonneg hr T) G.diam

end Decay

/-- `n · Ω² λ^d (1 − x)^T ≤ ε` once `T x ≥ d log λ + 2 log Ω + log(n/ε)`. -/
theorem tail_le {n : ℕ} (hn : 0 < (n : ℝ)) {Ω lam : ℝ} (hΩ : 0 < Ω) (hlam : 0 < lam) (d : ℕ) {x ε : ℝ}
    (_hx : 0 < x) (hx1 : x ≤ 1) (hε : 0 < ε) (T : ℕ)
    (hT : d * Real.log lam + 2 * Real.log Ω + Real.log (n / ε) ≤ x * T) :
    (n : ℝ) * (Ω ^ 2 * lam ^ d * (1 - x) ^ T) ≤ ε := by
  have h1 : (1 - x) ^ T ≤ Real.exp (-(x * T)) := by
    calc (1 - x) ^ T ≤ (Real.exp (-x)) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) T
      _ = Real.exp (-(x * T)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (n : ℝ) * (Ω ^ 2 * lam ^ d * (1 - x) ^ T) ≤ n * (Ω ^ 2 * lam ^ d * Real.exp (-(x * T))) := by
    gcongr
  refine h2.trans ?_
  have hpos : 0 < (n : ℝ) * (Ω ^ 2 * lam ^ d * Real.exp (-(x * T))) := by positivity
  refine (Real.log_le_log_iff hpos hε).1 ?_
  rw [Real.log_mul hn.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  have hdiv : Real.log (n / ε) = Real.log n - Real.log ε := Real.log_div hn.ne' hε.ne'
  rw [hdiv] at hT
  push_cast
  linarith

end StrongDesign
