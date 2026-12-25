import Misc.Designs.BlockEquilibration.WallCostCexStatement

/-!
# The counterexample refutes wall bounds with exponent `c > c₀`

Conclusion (i) of Proposition 8 (note, section 9): from `m*(S_M) = M` (`CexMstar`) and
`δ(S_M) ≥ (1 - ρ_r)^M` (`CexBadOrder`), with `n = (r+2)M + 2` growing linearly in `M`, no bound
`δ(S) ≤ C n^a θ^{c m*(S)}` holds once `θ^c < 1 - ρ_r`, i.e. `c > c₀ = log(1/(1-ρ_r))/log(1/θ)`
(`cexRefutes_of`).
-/

open Filter Topology

noncomputable section

namespace BlockEquilibration

private theorem cr_theta_pos {q : ℝ} (hq : 1 < q) : 0 < theta q := by
  unfold theta; have : 0 < q := by linarith
  positivity

private theorem cr_theta_lt_one {q : ℝ} (hq : 1 < q) : theta q < 1 := by
  unfold theta
  rw [div_lt_one (by positivity)]
  nlinarith

private theorem cr_rho_pos {q : ℝ} (hq : 1 < q) (r : ℕ) : 0 < rhoCex q r := by
  unfold rhoCex
  refine Finset.prod_pos fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have : theta q ^ m < 1 := pow_lt_one₀ (cr_theta_pos hq).le (cr_theta_lt_one hq) (by omega)
  linarith

private theorem cr_rho_lt_one {q : ℝ} (hq : 1 < q) (r : ℕ) : rhoCex q r < 1 := by
  unfold rhoCex
  have h1 : (1 : ℝ) - theta q ^ (r + 1) < 1 := by
    have := pow_pos (cr_theta_pos hq) (r + 1); linarith
  have h0 : ∀ m ∈ Finset.Icc 1 (r + 1), 0 ≤ 1 - theta q ^ m ∧ 1 - theta q ^ m ≤ 1 := fun m hm => by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have := pow_lt_one₀ (cr_theta_pos hq).le (cr_theta_lt_one hq) (by omega : m ≠ 0)
    have := pow_pos (cr_theta_pos hq) m
    constructor <;> linarith
  calc ∏ m ∈ Finset.Icc 1 (r + 1), (1 - theta q ^ m)
      ≤ 1 - theta q ^ (r + 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
        have hp : ∏ m ∈ (Finset.Icc 1 (r + 1)).erase (r + 1), (1 - theta q ^ m) ≤ 1 :=
          Finset.prod_le_one₀ (fun m hm => (h0 m (Finset.mem_of_mem_erase hm)).1)
            fun m hm => (h0 m (Finset.mem_of_mem_erase hm)).2
        have hp0 : 0 ≤ 1 - theta q ^ (r + 1) := (h0 (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
        nlinarith
    _ < 1 := h1

/-- Polynomial against exponential: `C (A M)^k < κ^M` for large `M` when `κ > 1`. -/
private theorem cr_eventually {C A κ : ℝ} (k : ℕ) (hκ : 1 < κ) :
    ∀ᶠ M : ℕ in atTop, C * (A * M) ^ k < κ ^ M := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k hκ
  have hc : Tendsto (fun M : ℕ => |C| * |A| ^ k * ((M : ℝ) ^ k / κ ^ M)) atTop (𝓝 0) := by
    simpa using ht.const_mul (|C| * |A| ^ k)
  filter_upwards [(hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with M hM
  have hκM : 0 < κ ^ M := pow_pos (by linarith) M
  have h1 : C * (A * M) ^ k ≤ |C| * |A| ^ k * (M : ℝ) ^ k := by
    calc C * (A * M) ^ k ≤ |C * (A * M) ^ k| := le_abs_self _
      _ = |C| * |A| ^ k * (M : ℝ) ^ k := by
        rw [abs_mul, abs_pow, abs_mul, mul_pow, Nat.abs_cast]; ring
  have h2 : |C| * |A| ^ k * (M : ℝ) ^ k < κ ^ M := by
    rw [← div_lt_one hκM]
    calc |C| * |A| ^ k * (M : ℝ) ^ k / κ ^ M = |C| * |A| ^ k * ((M : ℝ) ^ k / κ ^ M) := by ring
      _ < 1 := hM
  linarith

/-- **Proposition 8, conclusion (i)**, from parts (a) and (b). -/
theorem cexRefutes_of (hA : CexMstar) (hB : CexBadOrder) : CexRefutes := by
  intro q r C a c hq hr hc
  have hθ0 := cr_theta_pos hq
  have hθ1 := cr_theta_lt_one hq
  set γ := 1 - rhoCex q r with hγ
  have hγ0 : 0 < γ := by have := cr_rho_lt_one hq r; linarith
  have hγ1 : γ < 1 := by have := cr_rho_pos hq r; linarith
  -- `θ^c < γ`
  have hlogθ : 0 < Real.log (1 / theta q) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hθ0 |>.mpr hθ1)
  have hθc : theta q ^ c < γ := by
    have h1 : Real.log (1 / γ) < c * Real.log (1 / theta q) := (div_lt_iff₀ hlogθ).mp hc
    rw [one_div, Real.log_inv, one_div, Real.log_inv] at h1
    have h2 : Real.log γ > c * Real.log (theta q) := by linarith
    rw [← Real.log_rpow hθ0] at h2
    exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hθ0 c) hγ0).mp h2
  have hθc0 : 0 < theta q ^ c := Real.rpow_pos_of_pos hθ0 c
  have hκ : 1 < γ / theta q ^ c := (one_lt_div hθc0).mpr hθc
  -- a natural exponent `k ≥ a`
  obtain ⟨k, hk⟩ := exists_nat_ge a
  obtain ⟨M, hM⟩ := ((cr_eventually (C := max C 1) (A := (r + 4 : ℝ)) k hκ).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨hMlt, hM1⟩ := hM
  obtain ⟨hm, hmr⟩ := hA M r M hM1 hr le_rfl
  obtain ⟨hor, hfix⟩ := hB M r M q hM1 hr hM1 hq
  refine ⟨cexSites M r, (cexList M r M).reverse, cexDirs M r M, M, ?_, by simpa using hor, hmr, ?_⟩
  · unfold cexSites; nlinarith
  rw [hfix]
  -- `C n^a θ^{cM} ≤ max C 1 · ((r+4) M)^k · (θ^c)^M < γ^M`
  have hn1 : (1 : ℝ) ≤ (cexSites M r : ℝ) := by unfold cexSites; push_cast; nlinarith
  have hnle : (cexSites M r : ℝ) ≤ (r + 4) * M := by
    unfold cexSites; push_cast
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    nlinarith
  have hpow : (cexSites M r : ℝ) ^ a ≤ ((r + 4 : ℝ) * M) ^ k := by
    calc (cexSites M r : ℝ) ^ a ≤ (cexSites M r : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hk
      _ = (cexSites M r : ℝ) ^ k := Real.rpow_natCast _ k
      _ ≤ ((r + 4 : ℝ) * M) ^ k := pow_le_pow_left₀ (by linarith) hnle k
  have hθM : theta q ^ (c * M) = (theta q ^ c) ^ M := by
    rw [Real.rpow_mul hθ0.le, Real.rpow_natCast]
  rw [hθM]
  have hθMpos : 0 < (theta q ^ c) ^ M := pow_pos hθc0 M
  have hnpos : 0 ≤ (cexSites M r : ℝ) ^ a := Real.rpow_nonneg (by linarith) a
  calc C * (cexSites M r : ℝ) ^ a * (theta q ^ c) ^ M
      ≤ max C 1 * ((r + 4 : ℝ) * M) ^ k * (theta q ^ c) ^ M := by
        gcongr
        nlinarith [le_max_left C 1, le_max_right C 1, hpow, hnpos]
    _ < (γ / theta q ^ c) ^ M * (theta q ^ c) ^ M := by gcongr
    _ = γ ^ M := by rw [div_pow, div_mul_cancel₀ _ hθMpos.ne']

end BlockEquilibration
