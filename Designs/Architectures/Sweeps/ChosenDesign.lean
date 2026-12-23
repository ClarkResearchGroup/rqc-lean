import Architectures.Sweeps.ChosenDesignHalf
import StrongKDesign.Cascade.Proof
import StrongKDesign.Chosen.HeadlineStatement
import StrongKDesign.Middle.PathGapPos

/-!
# Strong `k`-designs from a designed schedule on any bounded-degree graph

The half schedule of `exists_half` at parallel error `θ = ε² / (72 k²)`, followed by its reverse with fresh gates, has
strong `k`-error at most `ε` by the two-block lift.

## Main results

* **`chosenDesign`**: `ChosenDesign`;
* **`chosenDesignGap`**: `ChosenDesignGap`.
-/

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign

/-- **Strong `k`-designs from a designed schedule**, depth `C (diam G + k log (2 n k / ε))`. -/
theorem chosenDesign : ChosenDesign := by
  intro q Δ γ hq hγ
  obtain ⟨C, hC, H⟩ := exists_half q Δ γ hq hγ
  refine ⟨12 * C, by positivity, fun k n G _ hk hn hgap hconn hΔ ε hε hε1 => ?_⟩
  classical
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by linarith
  set θ : ℝ := ε ^ 2 / (72 * (k : ℝ) ^ 2) with hθdef
  have hθ : 0 < θ := by positivity
  have hεsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hθ2 : θ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    rw [hθdef, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨layers, hpw, hadj, hlen, herr⟩ := H k n G hk hn hgap hconn hΔ θ hθ hθ2
  set l := layers.flatten with hl
  set layers' := layers ++ (layers.map List.reverse).reverse with hlayers'
  have hfl : layers'.flatten = l ++ l.reverse := by
    rw [hlayers', List.flatten_append, hl, List.reverse_flatten]
  set Λ := Real.log (2 * n * k / ε) with hΛ
  have hX8 : 8 ≤ 2 * n * k / ε := by
    rw [le_div_iff₀ hε]
    nlinarith only [hn', hk', hε1]
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 * n * k / θ) ≤ 6 * Λ := by
    have h : (2 * n * k / θ : ℝ) ≤ (2 * n * k / ε) ^ 6 := by
      have e : (2 * n * k / θ : ℝ) = 144 * n * (k : ℝ) ^ 3 / ε ^ 2 := by
        rw [hθdef]; field_simp; ring
      have h3 : 144 * n * (k : ℝ) ^ 3 / ε ^ 2 ≤ (2 * n * k / ε) ^ 3 * (2 * n * k / ε) ^ 3 := by
        have h1 : (2 * n * k / ε : ℝ) ^ 3 = 8 * (n : ℝ) ^ 3 * (k : ℝ) ^ 3 / ε ^ 3 := by ring
        have h2 : 144 * n * (k : ℝ) ^ 3 / ε ^ 2 ≤ (2 * n * k / ε) ^ 3 * 512 := by
          rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : (144 : ℝ) * n ≤ 4096 * (n : ℝ) ^ 3 := by
            have : (n : ℝ) * 1 ≤ (n : ℝ) ^ 3 := by
              rw [mul_one]; exact le_self_pow₀ (by linarith) three_ne_zero.symm.symm
            nlinarith only [this, hn']
          have h5 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
          have h6 := mul_le_mul h4 h5 (by positivity) (by positivity)
          have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (k : ℝ) ^ 3 by positivity)
          linarith
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have := pow_le_pow_left₀ (by norm_num) hX8 3
        linarith
      rw [e]
      exact h3.trans_eq (by ring)
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Nat.cast_ofNat] at h'
  refine ⟨layers'.flatten.length, layers'.length, layers'.flatten.get, ⟨layers', rfl, ?_, List.ofFn_get _⟩, ?_, ?_, ?_⟩
  · intro M hM
    rcases List.mem_append.1 hM with h | h
    · exact hpw M h
    · rw [List.mem_reverse, List.mem_map] at h
      obtain ⟨N, hN, rfl⟩ := h
      rw [List.pairwise_reverse]
      exact (hpw N hN).imp fun h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
  · intro i
    have h := List.get_mem layers'.flatten i
    have hmem : ∀ e ∈ l ++ l.reverse, G.Adj e.1.1 e.1.2 := fun e he => by
      rcases List.mem_append.1 he with h | h
      exacts [hadj e h, hadj e (List.mem_reverse.1 h)]
    exact hmem _ (hfl ▸ h)
  · have e : (layers'.length : ℝ) = 2 * layers.length := by
      rw [hlayers']
      simp only [List.length_append, List.length_reverse, List.length_map]
      push_cast
      ring
    have hdiam : (0 : ℝ) ≤ (G.diam : ℝ) := Nat.cast_nonneg _
    have h1 : (G.diam : ℝ) + k * Real.log (2 * n * k / θ) ≤ 6 * ((G.diam : ℝ) + k * Λ) := by
      have h2 := mul_le_mul_of_nonneg_left hlog hk0.le
      linarith
    have h3 := hlen.trans (mul_le_mul_of_nonneg_left h1 hC.le)
    rw [e]
    linarith
  · have hrev : AFwdLe (lawInvAvg (q := q) l.reverse.get) k θ := by
      have e : lawInvAvg (q := q) l.reverse.get = lawAvg l.get := by
        rw [lawInvAvg_eq_lawAvg_rev]
        refine lawAvg_eq_of_ofFn_eq ?_
        rw [show List.ofFn (rev l.reverse.get) = (List.ofFn l.reverse.get).reverse from ofFn_comp_rev' _,
          List.ofFn_get, List.ofFn_get, List.reverse_reverse]
      rw [e]
      exact herr
    have h := cascadeLift n q k _ _ l.get l.reverse.get θ θ herr hrev
    have e : lawAvg (q := q) (cat l.get l.reverse.get) = lawAvg layers'.flatten.get := by
      refine lawAvg_eq_of_ofFn_eq ?_
      rw [show List.ofFn (cat l.get l.reverse.get) = List.ofFn l.get ++ List.ofFn l.reverse.get from
        List.ofFn_fin_append _ _, List.ofFn_get, List.ofFn_get, List.ofFn_get, hfl]
    rw [e] at h
    refine sErrLe_mono h ?_
    have hs : Real.sqrt (2 * θ) = ε / (6 * k) := by
      rw [show 2 * θ = (ε / (6 * k)) ^ 2 by rw [hθdef]; ring, Real.sqrt_sq (by positivity)]
    rw [hs]
    have e2 : (2 * (k : ℝ) + 1) * (ε / (6 * k) + ε / (6 * k)) = (2 * k + 1) * ε / (3 * k) := by
      field_simp
      ring
    rw [e2, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 2 * (k : ℝ) + 1 ≤ 3 * k by linarith) hε.le
    linarith

/-- **The same without a gap hypothesis**, with a constant that depends on `k`. -/
theorem chosenDesignGap : ChosenDesignGap := by
  intro q k Δ hq hk
  obtain ⟨C, hC, H⟩ := chosenDesign q Δ (pathGap q k) hq (pathGap_pos hq (by omega))
  exact ⟨C, hC, fun n G _ hn hconn hΔ ε hε hε1 => H k n G hk hn (pathGapGe_pathGap q k) hconn hΔ ε hε hε1⟩

end Chosen

end StrongKDesign

end
