import Designs.LowerBounds.WeakRelative.Proof
import Misc.Designs.Sharpenings.TorusWeakRel.Upper

/-!
# The decay rate is at least `2/(q² + 1)`

`two_div_le_decayRate`: by `torus_upper`, brickwork on the periodic grid is a weak 2-design with relative error `1` at
the depth `(1 + η) log n / log (1/b)`. No circuit of disjoint layers is one below the depth
`(log n - O(1)) / log ((q² + 1)/2)` (`relativeDepthLowerCircuit`). For large `n` this gives `b ≥ 2/(q² + 1)`.
-/

noncomputable section

namespace StrongDesign.TorusWeak

open StrongKDesign (torusLayer torusBrickwork)

variable {q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

private theorem torusBrickwork_layered [NeZero L] (hL : Even L) (T : ℕ) :
    IsLayered (torusBrickwork L D T σ).get T := by
  refine ⟨(List.range T).map fun t => torusLayer L D (σ t).1 (σ t).2, by simp, ?_, ?_⟩
  · intro M hM
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hM
    exact torusLayer_pairwise hL _ _
  · rw [List.ofFn_get, torusBrickwork, List.flatMap_def]

private theorem torusBrickwork_touched [NeZero L] (hL : Even L) {T : ℕ} (hT : 0 < T) :
    EveryTouched (torusBrickwork L D T σ).get := by
  intro x
  obtain ⟨e, he, hx⟩ := (torusLayer_partner hL (σ 0).1 (σ 0).2).2 x
  have hmem : e ∈ torusBrickwork L D T σ := by
    unfold torusBrickwork
    exact List.mem_flatMap.2 ⟨0, List.mem_range.2 hT, he⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
  subst hi
  exact ⟨i, hx.imp Eq.symm Eq.symm⟩

/-- The rate is at least the one of the lower bound for every circuit. -/
theorem two_div_le_decayRate (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) : 2 / ((q : ℝ) ^ 2 + 1) ≤ decayRate q σ := by
  have hb0 := decayRate_pos hq hD hσ
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hX : 2 < (q : ℝ) ^ 2 + 1 := by nlinarith only [hq2]
  have hX0 : 0 < ((q : ℝ) ^ 2 + 1) / 2 := by linarith only [hX]
  -- compare the logarithms
  suffices h : Real.log (1 / decayRate q σ) ≤ Real.log (((q : ℝ) ^ 2 + 1) / 2) by
    have h1 := (Real.log_le_log_iff (one_div_pos.2 hb0) hX0).1 h
    rw [div_le_div_iff₀ hb0 two_pos] at h1
    rw [div_le_iff₀ (by linarith only [hX])]
    linarith only [h1]
  by_contra hlt
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (1 / decayRate q σ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log (((q : ℝ) ^ 2 + 1) / 2) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.log (3 * ((q : ℝ) + 1) / ((q : ℝ) - 1)) := ⟨_, rfl⟩
  rw [← hℓ, ← hu, not_le] at hlt
  have hu0 : 0 < u := by
    rw [hu]
    exact Real.log_pos (by linarith only [hX])
  have hℓ0 : 0 < ℓ := hu0.trans hlt
  have hd : 0 < ℓ - u := sub_pos.2 hlt
  obtain ⟨η, hη⟩ : ∃ η, η = (ℓ - u) / (2 * u) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact div_pos hd (by linarith only [hu0])
  have hηu : η * (2 * u) = ℓ - u := by
    rw [hη]
    exact div_mul_cancel₀ _ (by linarith only [hu0] : 0 < 2 * u).ne'
  -- a large side, and the error `1`
  obtain ⟨L₁, h₁⟩ := torus_upper hq hD hσ hη0
  obtain ⟨L₂, h₂⟩ := exists_side (by omega : 1 ≤ D) 0 (max ((2 * (c + u) + 1) / (ℓ - u) * ℓ) 1)
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (L₁ + L₂ + 1) := ⟨_, rfl⟩
  have hLe : Even L := ⟨L₁ + L₂ + 1, by omega⟩
  haveI : NeZero L := ⟨by omega⟩
  have hlog : Real.log (1 / 1) ^ 3 ≤ (L : ℝ) := by
    rw [div_one, Real.log_one, zero_pow (by norm_num : (3 : ℕ) ≠ 0)]
    exact Nat.cast_nonneg _
  have hΛ := (h₂ L (by omega) 1 one_pos le_rfl hlog).1
  obtain ⟨Λ, hΛe⟩ : ∃ Λ, Λ = Real.log ((L : ℝ) ^ D / 1) := ⟨_, rfl⟩
  rw [← hΛe] at hΛ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hΛ)
  obtain ⟨y, hy⟩ : ∃ y, y = Λ / ℓ := ⟨_, rfl⟩
  have hyℓ : y * ℓ = Λ := by
    rw [hy]
    exact div_mul_cancel₀ _ hℓ0.ne'
  have hy0 : 0 < (1 + η) * y := by
    rw [hy]
    positivity
  obtain ⟨T, hT, hT1⟩ : ∃ T : ℕ, (1 + η) * y ≤ T ∧ (T : ℝ) ≤ (1 + η) * y + 1 :=
    ⟨⌈(1 + η) * y⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one hy0.le).le⟩
  have hT0 : 0 < T := Nat.cast_pos.1 (hy0.trans_le hT)
  have h3 := h₁ L T 1 (by omega) hLe one_pos le_rfl hlog (by rw [← hℓ, ← hΛe, ← hy]; exact hT)
  -- the lower bound for every circuit
  obtain ⟨hρ0, hρ1, -⟩ := WeakRelativeLower.rho_spec (by linarith only [hq2] : (1 : ℝ) < q)
  have h4 := StrongKDesign.relativeDepthLowerCircuit (L ^ D) q 2 _ T (torusBrickwork L D T σ).get 1 hq
    (Nat.one_le_pow _ _ (by omega)) le_rfl (torusBrickwork_touched hLe hT0) (torusBrickwork_layered hLe T) le_rfl
    (pow_le_one₀ hρ0.le hρ1) h3
  rw [Nat.cast_pow, ← hΛe, ← hc, ← hu, div_le_iff₀ hu0] at h4
  have h5 := mul_le_mul_of_nonneg_right hT1 hu0.le
  have h6 : η * (2 * u) * y = (ℓ - u) * y := by rw [hηu]
  have h7 : 2 * (c + u) + 1 ≤ y * (ℓ - u) := by
    have h8 := (le_max_left _ _).trans hΛ
    rw [← hyℓ] at h8
    exact (div_le_iff₀ hd).1 (le_of_mul_le_mul_right h8 hℓ0)
  linarith only [h4, h5, h6, h7, hyℓ]

end StrongDesign.TorusWeak

end
