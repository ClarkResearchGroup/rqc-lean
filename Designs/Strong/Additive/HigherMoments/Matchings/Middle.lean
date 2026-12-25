import Designs.Strong.Additive.HigherMoments.Matchings.Decay
import Designs.Strong.Additive.HigherMoments.Matchings.Ordinary
import Designs.Strong.Additive.HigherMoments.Matchings.SmallSystems
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Additive.HigherMoments.Sweeps.FromHarmonic

/-!
# The middle theorem for independent random matchings

The assembly of `MiddleMatching`. On a small system, `n ≤ C_b log (2nk/θ)`, one uses Hilbert–Schmidt contraction alone.
On a large one the layers are split in two blocks. After the seed and the first block every harmonic sector of the
averaged state is within relative entropy `θ²/4` of Haar (the ordinary sectors by `matchAvg_Drel_ordinary`, the `Q`
sectors by `matchAvg_qsec`), and the second block of `O(log (k/θ))` layers finishes through `harmonicReassembly`.

## Main results

* **`middleMatching : MiddleMatching`**.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q p p' : ℕ}

/-! ## The averaged channel as a mixture -/

section

variable (p p') (α : Type*) [Fintype α] [DecidableEq α]

theorem matchOut_add (a b : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    matchOut p p' α n (a + b) X = matchOut p p' α n b (matchOut p p' α n a X) := by
  induction b with
  | zero => rw [matchOut_zero, add_zero]
  | succ b ih => rw [← add_assoc, matchOut_succ, ih, ← matchOut_succ]

theorem mixChan_matchOut (T : ℕ) :
    mixChan p p' α (fun _ : Fin T → Equiv.Perm (Fin n) =>
      (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹) matchSched = matchOut (q := q) p p' α n T := by
  refine LinearMap.ext fun X => ?_
  simp only [mixChan, matchOut_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun σ _ => Complex.coe_smul _ _

end

theorem isMixWeight_match (n T : ℕ) :
    IsMixWeight fun _ : Fin T → Equiv.Perm (Fin n) => (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ :=
  ⟨fun _ => (inv_pos.2 card_matchIdx_pos).le, sum_matchWeight T⟩

/-- A bound on `D(Φ_T σ‖EΦ_T σ)` for all regularised states `σ = mixId δ ρ`, `δ` small, holds at `ρ`. -/
theorem Drel_matchOut_le_of_mixId {α : Type} [Fintype α] [DecidableEq α] (T : ℕ) {t δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α))
    (h : ∀ δ, 0 < δ → δ ≤ 1 → δ ≤ δ₀ →
      matchAvg n T (fun l => Rqc.Drel (chanList p p' α l (Rqc.mixId δ ρ)) (haarCE p p' α (Rqc.mixId δ ρ))) ≤ t) :
    Rqc.Drel (matchOut p p' α n T ρ) (haarCE p p' α (matchOut p p' α n T ρ)) ≤ t := by
  have hcont : ContinuousWithinAt (fun σ => Rqc.Drel (matchOut p p' α n T σ)
      (haarCE p p' α (matchOut p p' α n T σ))) (Rqc.stateSet (PReg n q p p' × α)) ρ := by
    have h1 := continuousWithinAt_Drel_chanList (p := p) (p' := p') ([] : List (Edge n)) α
      (matchOut_mem_stateSet p p' α T hρ)
    have h2 := (matchOut (q := q) p p' α n T).continuous_of_finiteDimensional
    have h3 := h1.comp h2.continuousWithinAt fun σ hσ => matchOut_mem_stateSet p p' α T hσ
    simpa only [Function.comp_def, chanList_nil, LinearMap.id_apply] using h3
  have hmin : (0 : ℝ) < min 1 δ₀ := lt_min one_pos hδ₀
  refine le_of_tendsto (hcont.tendsto.comp (Rqc.tendsto_mixId hρ)) ?_
  filter_upwards [Ioo_mem_nhdsGT hmin] with δ hδ
  have hδ1 : δ ≤ 1 := hδ.2.le.trans (min_le_left _ _)
  have hpd : (Rqc.mixId δ ρ).PosDef := Rqc.posDef_mixId hρ.1 hρ.2 hδ.1 hδ1
  show Rqc.Drel (matchOut p p' α n T (Rqc.mixId δ ρ)) (haarCE p p' α (matchOut p p' α n T (Rqc.mixId δ ρ))) ≤ t
  rw [haarCE_matchOut]
  exact (Drel_matchOut_le p p' α T hpd).trans (h δ hδ.1 hδ1 (hδ.2.le.trans (min_le_right _ _)))

/-- **The forward errors from the harmonic sectors.** `A` layers bring every harmonic sector `(p − j, p' − j)` within
relative entropy `θ²/4`, and `T₂` further layers contract by `κ^{2 T₂}` with `κ^{2 T₂} k ≤ θ²`. -/
theorem parErrLe_matchLaw_of_harm {k A T₂ : ℕ} {γ θ : ℝ} (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ)
    (hn : 2 ≤ n) (hθ : 0 < θ) (hr : 1 ≤ p + p') (hpk : p + p' ≤ k)
    (hc : ((162 / (162 + γ)) ^ T₂) ^ 2 * k ≤ θ ^ 2)
    (hharm : ∀ j a b : ℕ, a + j = p → b + j = p' →
      HarmLe n q a b (fun _ : Fin A → Equiv.Perm (Fin n) => (Fintype.card (Fin A → Equiv.Perm (Fin n)) : ℝ)⁻¹)
        matchSched (θ ^ 2 / 4)) :
    ParErrLe (matchLaw n q (A + T₂)) p p' θ := by
  refine parErrLe_matchLaw_of_matchOut p p' fun α Ω _ _ _ M hM hsum ρ hρ => ?_
  set c : ℝ := ((162 / (162 + γ)) ^ T₂) ^ 2 with hcdef
  have hc0 : 0 ≤ c := sq_nonneg _
  have hcontr : HsContr n q p p' (fun _ : Fin T₂ → Equiv.Perm (Fin n) =>
      (Fintype.card (Fin T₂ → Equiv.Perm (Fin n)) : ℝ)⁻¹) matchSched c := by
    intro β _ _ X hX
    rw [mixChan_matchOut]
    have h := hsN_matchOut_sub_haarCE_le p p' β hγ hgap hr hpk hn T₂ X
    rwa [hX, sub_zero] at h
  have h := harmonicReassembly n q p p' hq (Fin A → Equiv.Perm (Fin n)) (Fin T₂ → Equiv.Perm (Fin n)) _ _ _ _
    (θ ^ 2 / 4) c (isMixWeight_match n A) (isMixWeight_match n T₂) (by positivity) hc0 hharm hcontr
    α Ω ρ M hρ hM hsum
  rw [mixChan_matchOut, mixChan_matchOut, ← matchOut_add] at h
  have h1 : Real.sqrt (θ ^ 2 / 4) = θ / 2 := by
    rw [show θ ^ 2 / 4 = (θ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt (c * (min p p' : ℕ)) ≤ θ := by
    have hm : c * (min p p' : ℕ) ≤ c * k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : min p p' ≤ k)) hc0
    exact (Real.sqrt_le_sqrt (hm.trans hc)).trans_eq (Real.sqrt_sq hθ.le)
  rw [h1] at h
  linarith

/-! ## The contracting block -/

/-- The number of layers of the contracting block. -/
def mmN2 (k : ℕ) (γ θ : ℝ) : ℕ := ⌈Real.log (k / θ ^ 2) / Real.log (1 + γ / 162)⌉₊

theorem mmN2_contr {k T : ℕ} {γ θ : ℝ} (hγ : 0 < γ) (hk : 1 ≤ k) (hθ : 0 < θ) (hT : mmN2 k γ θ ≤ T) :
    ((162 / (162 + γ)) ^ T) ^ 2 * k ≤ θ ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set r : ℝ := Real.log (1 + γ / 162) with hr
  have hx : 0 < γ / 162 := by positivity
  have hr0 : 0 < r := Real.log_pos (by linarith)
  have h1 : Real.log (k / θ ^ 2) ≤ T * r := by
    rw [← div_le_iff₀ hr0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hT)
  have h2 : (k : ℝ) / θ ^ 2 ≤ (1 + γ / 162) ^ T := by
    have h := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by positivity), Real.exp_nat_mul, hr, Real.exp_log (by linarith)] at h
  have e : (162 : ℝ) / (162 + γ) = (1 + γ / 162)⁻¹ := by
    have : (162 : ℝ) + γ ≠ 0 := by positivity
    field_simp
  have hκ0 : (0 : ℝ) ≤ 162 / (162 + γ) := by positivity
  have hκ1 : (162 : ℝ) / (162 + γ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h3 : ((162 / (162 + γ)) ^ T) ^ 2 ≤ (162 / (162 + γ)) ^ T := by
    have h0 := pow_nonneg hκ0 T
    have h1' := pow_le_one₀ (n := T) hκ0 hκ1
    nlinarith
  refine (mul_le_mul_of_nonneg_right h3 hk0.le).trans ?_
  rw [e, inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

theorem mmN2_le {k : ℕ} {γ θ : ℝ} (hγ : 0 < γ) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    (mmN2 k γ θ : ℝ) ≤ (2 / Real.log (1 + γ / 162) + 1) * Real.log (2 * n * k / θ) := by
  obtain ⟨hΛ1, -, -, -⟩ := mw_logs hk hn hθ hθ2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set r : ℝ := Real.log (1 + γ / 162) with hr
  have hx : 0 < γ / 162 := by positivity
  have hr0 : 0 < r := Real.log_pos (by linarith)
  set Λ := Real.log (2 * n * k / θ) with hΛ
  have h1 : Real.log (k / θ ^ 2) ≤ 2 * Λ := by
    have h : (k : ℝ) / θ ^ 2 ≤ (2 * n * k / θ) ^ 2 := by
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (k : ℝ) ≤ 2 * n * k := by nlinarith
      nlinarith
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Nat.cast_ofNat] at h'
  have h2 : (mmN2 k γ θ : ℝ) ≤ 2 * Λ / r + 1 := by
    refine (Nat.cast_le.2 (Nat.ceil_mono (div_le_div_of_nonneg_right h1 hr0.le))).trans ?_
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have e : (2 / r + 1) * Λ = 2 * Λ / r + Λ := by ring
  linarith

/-! ## Assembly -/

/-- **The middle theorem for random matchings, cost `k log(2k) log(2nk/θ)`.** -/
theorem middleMatching : MiddleMatching := by
  intro q hq
  obtain ⟨γ, hγ, hgap⟩ := exists_pathGapGe hq
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
  obtain ⟨C₁, hC₁, H₁⟩ := matchAvg_Drel_ordinary q γ hq hγ
  have H₂ := fun (k n : ℕ) (t : ℝ) (hk : 2 ≤ k) (hn : 1 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1) =>
    mq_bounds γ hq hk hn ht ht1
  have hC₂ := mqCL_pos hq γ
  have hC₂' := mqCN_pos hq γ
  set C₂ := mqCL q γ
  set C₂' := mqCN q γ
  set Cb : ℝ := C₁ + 7 * C₂ with hCbd
  have hCb0 : 0 ≤ Cb := by positivity
  obtain ⟨Cs, hCs, Hs⟩ := aFwdLe_matchLaw_small q γ hq hγ
  set C₃ : ℝ := 2 / Real.log (1 + γ / 162) + 1 with hC₃
  have hC₃0 : 0 ≤ C₃ := by
    have hx : 0 ≤ γ / 162 := by positivity
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + γ / 162 by linarith)
    positivity
  set C : ℝ := Cs * (Cb + 1) + (1 + 2 * C₁ + 2 * C₂' + C₃) + 4 * C₂ * Real.log q with hC
  have hC4 : 0 ≤ 4 * C₂ * Real.log q := by positivity
  have hCs' : 0 ≤ Cs * (Cb + 1) := by positivity
  have hCsC : Cs * (Cb + 1) ≤ C := by rw [hC]; linarith
  have hClarge : 1 + 2 * C₁ + 2 * C₂' + C₃ ≤ C := by rw [hC]; linarith
  have hCeta : 4 * C₂ * Real.log q ≤ C := by rw [hC]; linarith
  have hCpos : 0 < C := lt_of_lt_of_le (by linarith : (0 : ℝ) < 1 + 2 * C₁ + 2 * C₂' + C₃) hClarge
  refine ⟨C, hCpos, fun k n θ hk hn hθ hθ2 => ?_⟩
  replace hgap := hgap k
  obtain ⟨hΛ1, hL1, hLΛ, hΛt⟩ := mw_logs hk hn hθ hθ2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set Λ := Real.log (2 * n * k / θ) with hΛ
  set L := Real.log (2 * k) with hL
  have hP0 : (0 : ℝ) ≤ k * L * Λ := by
    have : 0 ≤ L := by linarith
    have : 0 ≤ Λ := by linarith
    positivity
  rcases le_or_gt (n : ℝ) (Cb * Λ) with hsmall | hlarge
  · -- small systems
    obtain ⟨N₀, hN₀, h⟩ := Hs k n θ hk hn hθ (by linarith) hgap
    refine ⟨N₀, 1, hN₀.trans ?_, one_pos, ?_, fun a T _ hT => h (a + T) (by omega)⟩
    · have h1 : Real.log (1 / θ) ≤ Λ := by
        refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hθ.le)
        nlinarith
      have h2 : (k : ℝ) * n + Real.log (1 / θ) ≤ (Cb + 1) * (k * L * Λ) := by
        have h3 : (k : ℝ) * n ≤ k * (Cb * Λ) := mul_le_mul_of_nonneg_left hsmall (by positivity)
        have h4 : k * Λ ≤ k * L * Λ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL1) (by linarith)
        have h5 : Λ ≤ k * Λ := le_mul_of_one_le_left (by linarith) (by linarith)
        have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ Cb + 1 by linarith)
        nlinarith only [h1, h3, h5, h6]
      have h7 := mul_le_mul_of_nonneg_left h2 hCs.le
      have h8 := mul_le_mul_of_nonneg_right hCsC hP0
      have e : C * k * L * Λ = C * (k * L * Λ) := by ring
      rw [e]
      linarith
    · rw [div_one, Real.log_one]
      exact mul_nonneg hCpos.le (by linarith)
  · -- large systems
    have ht : 0 < θ ^ 2 / 4 := by positivity
    have ht1 : θ ^ 2 / 4 ≤ 1 := by nlinarith
    set t : ℝ := θ ^ 2 / 4 with htdef
    set Λt := Real.log (2 * n * k / t) with hΛtdef
    obtain ⟨hB, hLc, hNq⟩ := H₂ k n t hk (by omega) ht ht1
    rw [← hL] at hB hNq
    rw [← hΛtdef] at hLc hNq
    have hΛ0 : 0 ≤ Λ := by linarith
    have hC1Λ : 0 ≤ C₁ * Λ := mul_nonneg hC₁.le hΛ0
    have hC2Λ : 0 ≤ C₂ * Λ := mul_nonneg hC₂.le hΛ0
    have hbig : (C₁ + 7 * C₂) * Λ ≤ n := hlarge.le
    have hn1 : C₁ * L ≤ n := by
      have h1 := mul_le_mul_of_nonneg_left hLΛ hC₁.le
      linarith
    have hB3 : 3 * mqB q k γ ≤ n := by
      have h1 := mul_le_mul_of_nonneg_left hLΛ hC₂.le
      have h2 : (3 : ℝ) * mqB q k γ ≤ n := by linarith
      exact_mod_cast h2
    have hLc2 : (mqL n q k γ t : ℝ) ≤ 2 * C₂ * Λ := by
      have := mul_le_mul_of_nonneg_left hΛt hC₂.le
      linarith
    have hLn : mqL n q k γ t ≤ n := by
      have h : (mqL n q k γ t : ℝ) ≤ n := by linarith
      exact_mod_cast h
    obtain ⟨N₀, hN₀, hord⟩ := H₁ k n t hk hn ht ht1 hgap hn1
    set N₁ := max N₀ (mqN n q k γ t) with hN₁
    have hηpos : (0 : ℝ) < 1 / (q : ℝ) ^ (2 * mqL n q k γ t) := by positivity
    refine ⟨N₁ + mmN2 k γ θ, 1 / (q : ℝ) ^ (2 * mqL n q k γ t), ?_, hηpos, ?_, fun a T hW hT => ?_⟩
    · have h1 : (N₁ : ℝ) ≤ N₀ + mqN n q k γ t := by
        have : N₁ ≤ N₀ + mqN n q k γ t := by omega
        exact_mod_cast this
      have hbound : ∀ c : ℝ, 0 ≤ c → c * k * L * Λt ≤ 2 * c * (k * L * Λ) := by
        intro c hc
        have h0 : 0 ≤ c * k * L := mul_nonneg (mul_nonneg hc (by positivity)) (by linarith)
        have := mul_le_mul_of_nonneg_left hΛt h0
        linarith
      have h2 := hN₀.trans (hbound C₁ hC₁.le)
      have h3 := hNq.trans (hbound C₂' hC₂'.le)
      have hkL : (1 : ℝ) ≤ k * L := one_le_mul_of_one_le_of_one_le (by linarith) hL1
      have hP1 : (1 : ℝ) ≤ k * L * Λ := one_le_mul_of_one_le_of_one_le hkL hΛ1
      have h4 : (mmN2 k γ θ : ℝ) ≤ C₃ * (k * L * Λ) :=
        (mmN2_le hγ hk hn hθ hθ2).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hΛ0 hkL) hC₃0)
      have h5 := mul_le_mul_of_nonneg_right hClarge hP0
      have e : C * k * L * Λ = C * (k * L * Λ) := by ring
      rw [e]
      push_cast
      linarith
    · rw [one_div_one_div, Real.log_pow]
      have h2 := mul_le_mul_of_nonneg_right hCeta hΛ0
      have h3 := mul_le_mul_of_nonneg_right hLc2 hlq
      push_cast
      linarith
    · obtain ⟨T₂, rfl⟩ : ∃ T₂, T = N₁ + T₂ := ⟨T - N₁, by omega⟩
      have hT₂ : mmN2 k γ θ ≤ T₂ := by omega
      intro p p' hpk
      rcases Nat.eq_zero_or_pos (p + p') with h0 | hr
      · obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := by omega
        refine parErrLe_matchLaw_of_Drel 0 0 hθ.le fun α _ _ ρ hρ hpd => ?_
        refine (matchAvg_mono (G := fun _ => 2 * θ ^ 2) fun σ => ?_).trans (le_of_eq (matchAvg_const _))
        have h := secLe_zero_zero (n := n) (q := q) hq1 (matchSched σ) (t := 2 * θ ^ 2) (by positivity) α ρ hρ hpd
        rwa [haarCE_chanList] at h
      · rw [← add_assoc]
        refine parErrLe_matchLaw_of_harm hq1 hγ hgap hn hθ hr hpk (mmN2_contr hγ (by omega) hθ hT₂)
          fun j x y hx hy => ?_
        rw [← htdef]
        intro α _ _ ρ hρ hharm
        rw [mixChan_matchOut]
        have hxy : x + y ≤ k := by omega
        by_cases h : x = 0 ∨ y = 0
        · refine Drel_matchOut_le_of_mixId _ one_pos hρ fun δ hδ0 hδ1 _ => ?_
          have hpd : (Rqc.mixId δ ρ).PosDef := Rqc.posDef_mixId hρ.1 hρ.2 hδ0 hδ1
          have hst : Rqc.mixId δ ρ ∈ Rqc.stateSet (PReg n q x y × α) :=
            ⟨hpd.posSemidef, Rqc.re_trace_mixId hρ.2 δ⟩
          rcases Nat.eq_zero_or_pos (x + y) with h0 | hr'
          · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
            refine (matchAvg_mono (G := fun _ => t) fun σ => ?_).trans (le_of_eq (matchAvg_const _))
            have h := secLe_zero_zero (n := n) (q := q) hq1 (matchSched σ) ht.le α _ hst hpd
            rwa [haarCE_chanList] at h
          · exact hord (a + N₁) (by omega) x y h hr' hxy α _ hst hpd
        · obtain ⟨r, rfl⟩ : ∃ r, x = r + 1 := ⟨x - 1, by omega⟩
          obtain ⟨r', rfl⟩ : ∃ r', y = r' + 1 := ⟨y - 1, by omega⟩
          have hη : (0 : ℝ) < 1 / (q : ℝ) ^ (2 * mqL n q k γ t) := hηpos
          refine Drel_matchOut_le_of_mixId _ hη hρ fun δ hδ0 hδ1 hδ => ?_
          exact matchAvg_qsec hq hk hγ hgap hxy ht hB3 hLn hW hρ hharm hδ0 hδ1 hδ (le_max_right _ _)

end StrongKDesign

end
