import Designs.Graphs.GridDBrick
import Designs.Model.TwoQueries.WindowLists
import Designs.TwoCopies.ConflictCounts.WindowTools
import Misc.Designs.Sharpenings.GridStrongRel.Sector
import Misc.Designs.Sharpenings.GridStrongRel.SmallError

/-!
# Grid brickwork, strong relative error at `k = 2`: the sharp depth

`gridStrongRelSharp` proves `GridStrongRelSharp`. The rate `lam` comes from `exists_rate`. Upper bound
(`design_of_depth`): for every `μ > lam` the row sums of brickwork of depth `T` are at most `μ ^ (T / (2 D) - 1 - s)`
(`rowLe_brickwork`), and row sums `w` give a strong 2-design with relative error `2 q^(2n) w`
(`isStrongRelativeDesign_of_rowLe`). Lower bound: `depth_ge_of_design`.
-/

noncomputable section

namespace StrongDesign.GridSharp

open StrongDesign (brickwork IsBrickOrder)

variable {L D : ℕ}

private theorem brickwork_everyTouched (hL : 2 ≤ L) (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {T : ℕ} (hT : 2 * D ≤ T) : EveryTouched (brickwork L D T σ).get := by
  refine Grid.everyTouched_of (R := T / (2 * D)) (GridD.two_le_pow hD hL) _ ?_
    (hasWindows_mono (fun B hB => GridD.isWindow_of_gridD (by omega) hB)
      (GridDBrick.hasWindows_brickwork hσ (List.ofFn_get _)))
  rw [Nat.le_div_iff_mul_le (by omega), one_mul]
  exact hT

/-- The exponent at depth `t` periods, if `t` is at least `(1 + δ) Y / ℓ`. -/
private theorem exponent_ge {ℓ η δ Y t : ℝ} (hℓ : 0 < ℓ) (hη : 2 * (1 + δ) * η ≤ δ * ℓ) (hηℓ : η < ℓ) (hY : 0 ≤ Y)
    (ht : (1 + δ) * Y ≤ t * ℓ) : (1 + δ / 2) * Y ≤ (ℓ - η) * t := by
  have h1 : (1 + δ / 2) * ℓ ≤ (ℓ - η) * (1 + δ) := by linarith only [hη]
  refine le_of_mul_le_mul_right ?_ hℓ
  calc (1 + δ / 2) * Y * ℓ = (1 + δ / 2) * ℓ * Y := by ring
    _ ≤ (ℓ - η) * (1 + δ) * Y := mul_le_mul_of_nonneg_right h1 hY
    _ = (ℓ - η) * ((1 + δ) * Y) := by ring
    _ ≤ (ℓ - η) * (t * ℓ) := mul_le_mul_of_nonneg_left ht (by linarith only [hηℓ])
    _ = (ℓ - η) * t * ℓ := by ring

/-- **The upper bound on the depth.** On large grids, depth `(1 + δ) 2 D (2 n log q + log (1/ε)) / log (1/lam)` gives a
strong 2-design with relative error `ε`, for all `0 < ε ≤ 1`. The last hypothesis is the property of `lam` in
`exists_rate`. -/
theorem design_of_depth {q b : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hrow : ∀ μ : ℝ, lam < μ → μ < 1 →
      ∃ s L₁ : ℕ, 1 ≤ s ∧ ∀ L, L₁ ≤ L → L % 2 = b → RowLe (q : ℝ) (periods L D σ s) (μ ^ s))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → L % 2 = b → 0 < ε → ε ≤ 1 →
      (1 + δ) * (2 * D * (2 * (L : ℝ) ^ D * Real.log q + Real.log (1 / ε)) / Real.log (1 / lam)) ≤ T →
        ApproxDesign.IsStrongRelativeDesign (ApproxDesign.circuitLaw q (brickwork L D T σ).get) 2 ε := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have h2D : (0 : ℝ) < 2 * D := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith only [this]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log q := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    exact Real.log_pos hq1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (1 / lam) := ⟨_, rfl⟩
  have hℓ' : ℓ = -Real.log lam := by rw [hℓ, one_div, Real.log_inv]
  have hℓ0 : 0 < ℓ := by
    rw [hℓ']
    exact neg_pos.2 (Real.log_neg hlam0 hlam1)
  have hlam : lam = Real.exp (-ℓ) := by rw [hℓ', neg_neg, Real.exp_log hlam0]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = δ * ℓ / (2 * (1 + δ)) := ⟨_, rfl⟩
  have hδ2 : 0 < 2 * (1 + δ) := by linarith only [hδ]
  have hη0 : 0 < η := by
    rw [hη]
    exact div_pos (mul_pos hδ hℓ0) hδ2
  have hηδ : 2 * (1 + δ) * η = δ * ℓ := by rw [hη, mul_div_cancel₀ _ hδ2.ne']
  have hηℓ : η < ℓ := by nlinarith only [hηδ, mul_pos hδ hη0, mul_pos hδ hℓ0, hη0, hℓ0, hδ]
  obtain ⟨s, L₁, hs, hrow₁⟩ := hrow (Real.exp (-(ℓ - η)))
    (by rw [hlam]; exact Real.exp_lt_exp.2 (by linarith only [hη0]))
    (Real.exp_lt_one_iff.2 (by linarith only [hηℓ]))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log 2 + (1 + s) * ℓ := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L₂ : ℕ, L₂ = ⌈c / (δ * x)⌉₊ := ⟨_, rfl⟩
  obtain ⟨L₃, hL₃⟩ : ∃ L₃ : ℕ, L₃ = ⌈ℓ / x⌉₊ := ⟨_, rfl⟩
  refine ⟨L₁ + L₂ + L₃ + 2, fun L T ε hL hLb hε hε1 hT => ?_⟩
  rw [← hx, ← hℓ] at hT
  -- the number of sites
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = L ^ D := ⟨_, rfl⟩
  have hLn : L ≤ n := by
    rw [hn]
    exact Nat.le_self_pow (by omega) L
  have hnr : (L : ℝ) ^ D = n := by rw [hn, Nat.cast_pow]
  rw [hnr] at hT
  have hc_le : c ≤ δ * (x * n) := by
    have h1 : c / (δ * x) ≤ n := by
      refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
      rw [← hL₂]
      omega
    rw [div_le_iff₀ (mul_pos hδ hx0)] at h1
    linarith only [h1]
  have hℓ_le : ℓ ≤ x * n := by
    have h1 : ℓ / x ≤ n := by
      refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
      rw [← hL₃]
      omega
    rw [div_le_iff₀ hx0] at h1
    linarith only [h1]
  have hxn : 0 ≤ x * n := mul_nonneg hx0.le (Nat.cast_nonneg n)
  -- the error
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.log (1 / ε) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact Real.log_nonneg (one_le_one_div hε hε1)
  have hεv : Real.exp (-v) = ε := by rw [hv, one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  rw [← hv] at hT
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 2 * n * x + v := ⟨_, rfl⟩
  rw [← hY] at hT
  have hY2 : 2 * (x * n) ≤ Y := by linarith only [hY, hv0]
  have hY0 : 0 ≤ Y := by linarith only [hY2, hxn]
  -- the depth in periods
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (T : ℝ) / (2 * D) := ⟨_, rfl⟩
  have htY : (1 + δ) * Y ≤ t * ℓ := by
    rw [ht, div_mul_eq_mul_div, le_div_iff₀ h2D]
    have h1 := mul_le_mul_of_nonneg_right hT hℓ0.le
    have h2 : (1 + δ) * (2 * D * Y / ℓ) * ℓ = (1 + δ) * Y * (2 * D) := by
      rw [mul_assoc, div_mul_cancel₀ _ hℓ0.ne']
      ring
    exact h2.symm.trans_le h1
  have hTD : 2 * D ≤ T := by
    have h1 : 1 * ℓ ≤ t * ℓ := by
      have h2 := mul_nonneg hδ.le hY0
      linarith only [h2, htY, hY2, hℓ_le, hxn]
    have h3 := le_of_mul_le_mul_right h1 hℓ0
    rw [ht, le_div_iff₀ h2D, one_mul] at h3
    exact_mod_cast h3
  have hexp := exponent_ge hℓ0 hηδ.le hηℓ hY0 htY
  -- the row sums
  have hw := rowLe_brickwork hq (by omega : 1 ≤ D) hσ (Real.exp_pos (-(ℓ - η)))
    (Real.exp_lt_one_iff.2 (by linarith only [hηℓ])) hs (hrow₁ L (by omega) hLb) T
  rw [← ht, ← Real.exp_mul] at hw
  refine isStrongRelativeDesign_of_rowLe hq (Nat.one_le_pow _ _ (by omega))
    (brickwork_everyTouched (by omega) (by omega) hσ hTD) hw ?_
  have h1 : (q : ℝ) ^ (2 * L ^ D) = Real.exp (2 * n * x) := by
    have h := Real.exp_nat_mul x (2 * n)
    rw [hx, Real.exp_log (one_pos.trans hq1), ← hx] at h
    rw [← hn, ← h, Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
  calc 2 * (q : ℝ) ^ (2 * L ^ D) * Real.exp (-(ℓ - η) * (t - 1 - s))
      = Real.exp (Real.log 2 + 2 * n * x + -(ℓ - η) * (t - 1 - s)) := by
        rw [Real.exp_add, Real.exp_add, ← h2, h1]
    _ ≤ Real.exp (-v) := by
        refine Real.exp_le_exp.2 ?_
        have h3 := mul_le_mul_of_nonneg_left hY2 hδ.le
        have h4 : 0 ≤ η * (1 + s) := by positivity
        linarith only [hexp, h3, h4, hc_le, hc, hY]
    _ = ε := hεv

/-- Proof of `GridStrongRelSharp`: the sharp depth of strong relative-error 2-designs from grid brickwork. -/
theorem gridStrongRelSharp : StrongKDesign.GridStrongRelSharp := by
  intro q D b σ hq hD hb hσ
  obtain ⟨lam, hlam0, hlam1, hrate, hrow⟩ := exists_rate hq hD hb hσ
  refine ⟨lam, hlam0, hlam1, hrate, fun δ K hδ hK => ?_⟩
  obtain ⟨L₁, h₁⟩ := design_of_depth hq hD hσ hlam0 hlam1 hrow hδ
  obtain ⟨L₂, h₂⟩ := depth_ge_of_design hq hD hb hσ hlam0 hlam1 hrate hrow hδ hK
  exact ⟨max L₁ L₂, fun L T hL hLb =>
    ⟨fun ε hε hε1 hT => h₁ L T ε ((le_max_left L₁ L₂).trans hL) hLb hε hε1 hT,
      fun k ε hk hε hε1 hdes => h₂ L T k ε ((le_max_right L₁ L₂).trans hL) hLb hk hε hε1 hdes⟩⟩

end StrongDesign.GridSharp

end
