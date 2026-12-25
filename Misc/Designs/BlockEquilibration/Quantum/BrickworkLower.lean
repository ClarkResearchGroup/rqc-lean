import Misc.Designs.BlockEquilibration.BrickworkLower.Main
import Designs.TwoCopies.ConnectedBlocks.CircuitDesign

/-!
# The brickwork lower bound for the circuit

* `le_of_momentBetween`: if the second moment of a circuit that touches every site is at most `c` times the Haar
  second moment in the completely positive order, then `P_S(σ, τ) ≤ c π_s(τ)` for labels of equal parity. The test
  operator is `Q_τ`, with a trivial ancilla.
* `brickworkCircuitLower : BrickworkCircuitLower` and `brickworkDepthLower : BrickworkDepthLower`.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace BlockEquilibration

variable {n q : ℕ}

private theorem Qop_psd (x : Config n) : (Qop (q := q) x).PosSemidef := by
  have h : (Qop (q := q) x)ᴴ * Qop x = Qop x := by
    rw [(Qop_isHermitian x).eq, Qop_mul]; simp
  rw [← h]
  exact posSemidef_conjTranspose_mul_self _

/-- `Q_τ` as a two-copy operator with a one-dimensional ancilla. -/
private def testOp (τ : Config n) :
    Matrix ((Basis n q × Basis n q) × Unit) ((Basis n q × Basis n q) × Unit) ℂ :=
  (Qop (q := q) τ).submatrix (fun a => dblEquiv a.1) (fun a => dblEquiv a.1)

private theorem mp_testOp (hq : 2 ≤ q) (τ : Config n) (w : Config n → Config n → ℝ) :
    (mp (testOp (q := q) τ) w).submatrix (fun f => (dblEquiv.symm f, ())) (fun f => (dblEquiv.symm f, ())) =
      ∑ σ, (w σ τ : ℂ) • Qop (q := q) σ := by
  have hblock : block (testOp (q := q) τ) () () = Qop (q := q) τ := by
    ext f g; simp [block, testOp]
  have hco : ∀ τ' : Config n, qCoeff τ' (Qop (q := q) τ) = if τ' = τ then 1 else 0 := by
    intro τ'
    rw [qCoeff, Qop_mul]
    split_ifs with h
    · exact div_self (Qop_trace_ne hq τ')
    · simp
  ext f g
  simp only [Matrix.submatrix_apply, mp, Matrix.of_apply, hblock, hco, Equiv.apply_symm_apply,
    Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_eq_single τ]
  · simp
  · intro τ' _ h; simp [h]
  · intro h; exact absurd (mem_univ τ) h

private theorem nonneg_of_mp_psd (hq : 2 ≤ q) (τ σ : Config n) (w : Config n → Config n → ℝ)
    (h : (mp (testOp (q := q) τ) w).PosSemidef) : 0 ≤ w σ τ := by
  have h1 := h.submatrix (fun f : W n q => (dblEquiv.symm f, ()))
  rw [mp_testOp hq] at h1
  have h2 := (h1.conjTranspose_mul_mul_same (Qop (q := q) σ)).trace_nonneg
  have h3 : (Qop (q := q) σ)ᴴ * (∑ ρ, (w ρ τ : ℂ) • Qop (q := q) ρ) * Qop σ = (w σ τ : ℂ) • Qop σ := by
    rw [(Qop_isHermitian σ).eq, Matrix.mul_sum, Finset.sum_eq_single σ]
    · rw [Matrix.mul_smul, Matrix.smul_mul, Qop_mul, ite_eq_left rfl, Qop_mul, ite_eq_left rfl]
    · intro ρ _ hρ
      rw [Matrix.mul_smul, Qop_mul, ite_eq_right (Ne.symm hρ), smul_zero]
    · intro h; exact absurd (mem_univ σ) h
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < (q : ℝ) ^ (2 * n) * piWeight q σ :=
    mul_pos (pow_pos (by linarith) _) (piWeight_pos hq' σ)
  rw [h3, Matrix.trace_smul, Qop_trace, smul_eq_mul] at h2
  have h4 : 0 ≤ w σ τ * ((q : ℝ) ^ (2 * n) * piWeight q σ) := by exact_mod_cast h2
  exact nonneg_of_mul_nonneg_left h4 hpos

/-- The completely positive upper bound implies the entrywise bound on the label chain. -/
theorem le_of_momentBetween (hn : 1 ≤ n) (hq : 2 ≤ q) {S : List (Gate n)}
    (hcov : ∀ k, ∃ e ∈ S, k = e.fst ∨ k = e.snd) {a c : ℝ} (h : MomentBetween (q := q) S a c)
    {σ τ : Config n} (hστ : parity σ = parity τ) :
    schedKernel (q : ℝ) S σ τ ≤ c * sectorWeight (q : ℝ) τ := by
  have hX : (testOp (q := q) τ).PosSemidef := (Qop_psd τ).submatrix _
  have h1 := (h Unit (testOp τ) hX).2
  rw [circuitMoment_eq hq hcov, haarMoment_eq hn hq] at h1
  have e := mp_lin (testOp (q := q) τ) c 1 (sectorKernel (q : ℝ)) (schedKernel (q : ℝ) S)
  rw [Complex.ofReal_one, one_smul] at e
  rw [e] at h1
  have h2 := nonneg_of_mp_psd hq τ σ _ h1
  rw [sectorKernel, ite_eq_left hστ] at h2
  linarith

private theorem brickwork_covers {T : ℕ} (hev : Even n) (hT : 1 ≤ T) (k : Fin n) :
    ∃ e ∈ brickwork n T, k = e.fst ∨ k = e.snd := by
  have hk := k.isLt
  obtain ⟨m, hm⟩ := hev
  obtain ⟨e, he, h1, h2⟩ := brickLayer_exists (n := n) (par := 0) (i := 2 * (k.val / 2)) (by omega) (by omega)
  refine ⟨e, ?_, ?_⟩
  · unfold brickwork
    exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨0, List.mem_range.2 hT, rfl⟩, he⟩
  · rw [Fin.ext_iff, Fin.ext_iff]; omega

theorem brickworkCircuitLower : BrickworkCircuitLower := by
  intro n q T a c hev hn hq hT h
  exact one_add_wallSum_le_of_le hev hn (by exact_mod_cast hq) fun τ hτ =>
    le_of_momentBetween (by omega) hq (brickwork_covers hev hT) h hτ

/-! ## Depth -/

private theorem wallAmp_nonneg (j : ℕ) {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) : 0 ≤ wallAmp n j q := by
  have h1 := wallDen_pos hq (2 * (j * Real.pi / n))
  have h2 : 0 < q ^ 4 - 1 := sub_pos.2 (one_lt_pow₀ hq (by norm_num))
  have h3 : 0 < q ^ n - 1 := sub_pos.2 (one_lt_pow₀ hq (by omega))
  unfold wallAmp
  positivity

private theorem wallAmp_one_ge {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) :
    4 * (q ^ 2 - 1) * (Real.cos (Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 / ((q ^ 2 + 1) * n) ≤
      wallAmp n 1 q := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold wallAmp
  rw [Nat.cast_one, one_mul]
  have hD := wallDen_pos hq (2 * (Real.pi / n))
  have hc := Real.cos_le_one (2 * (Real.pi / n))
  generalize Real.cos (2 * (Real.pi / n)) = c at hD hc ⊢
  have ht := sq_nonneg (Real.cos (Real.pi / n) / Real.sin (Real.pi / n))
  generalize (Real.cos (Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 = t at ht ⊢
  have hq2 : 0 < q ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hq (by norm_num))
  have hq4 : 0 < q ^ 4 - 1 := sub_pos.2 (one_lt_pow₀ hq (by norm_num))
  have hp : 0 < q ^ n - 1 := sub_pos.2 (one_lt_pow₀ hq (by omega))
  have hratio : 1 ≤ (q ^ n + 1) / (q ^ n - 1) := by rw [le_div_iff₀ hp]; linarith
  have hQc : 0 ≤ q ^ 2 * (1 - c) := mul_nonneg (sq_nonneg q) (by linarith)
  have hmid : (q ^ 2 - 1) / (q ^ 2 + 1) ≤
      ((q ^ 2 + 1) ^ 2 - 4 * q ^ 2 * c) ^ 2 / ((q ^ 4 - 1) * (q ^ 4 - 2 * q ^ 2 * c + 1)) := by
    have h1 : q ^ 4 - 2 * q ^ 2 * c + 1 ≤ (q ^ 2 + 1) ^ 2 - 4 * q ^ 2 * c := by nlinarith only [hQc]
    have h2 : (q ^ 2 - 1) ^ 2 ≤ (q ^ 2 + 1) ^ 2 - 4 * q ^ 2 * c := by nlinarith only [hQc]
    have h3 : (q ^ 2 - 1) ^ 2 * (q ^ 4 - 2 * q ^ 2 * c + 1) ≤ ((q ^ 2 + 1) ^ 2 - 4 * q ^ 2 * c) ^ 2 := by
      rw [sq ((q ^ 2 + 1) ^ 2 - 4 * q ^ 2 * c)]
      exact mul_le_mul h2 h1 hD.le ((sq_nonneg _).trans h2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (q ^ 2 - 1) * ((q ^ 4 - 1) * (q ^ 4 - 2 * q ^ 2 * c + 1))
        = (q ^ 2 - 1) ^ 2 * (q ^ 4 - 2 * q ^ 2 * c + 1) * (q ^ 2 + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hfront : 0 ≤ 4 / (n : ℝ) * t := by positivity
  calc 4 * (q ^ 2 - 1) * t / ((q ^ 2 + 1) * n) = 4 / n * t * ((q ^ 2 - 1) / (q ^ 2 + 1)) * 1 := by
        field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hmid hfront) hratio zero_le_one
        (mul_nonneg hfront ((div_nonneg hq2.le (by positivity)).trans hmid))

theorem brickworkDepthLower : BrickworkDepthLower := by
  intro n q T ε hev hn hq hT hε h
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hcirc := brickworkCircuitLower n q T _ _ hev hn hq hT h
  have hpi := Real.pi_pos
  have ht0 : 0 < Real.pi / n := by positivity
  have ht1 : Real.pi / n < Real.pi / 2 := div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
  have hcos : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht1⟩
  have hsin : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hb0 : 0 < beta (q : ℝ) := div_pos (by linarith) (by positivity)
  have hrate : wallRate n 1 q = 2 * beta (q : ℝ) * Real.cos (Real.pi / n) := by
    rw [wallRate, Nat.cast_one, one_mul]
  have hmu0 : 0 < wallRate n 1 q := by rw [hrate]; positivity
  have hmu1 : wallRate n 1 q < 1 := by
    have h2 : 2 * beta (q : ℝ) < 1 := by
      rw [beta, ← mul_div_assoc, div_lt_one (by positivity)]
      nlinarith [sq_pos_of_pos (sub_pos.2 hq')]
    rw [hrate]
    nlinarith [Real.cos_le_one (Real.pi / n)]
  set L : ℝ := 4 * ((q : ℝ) ^ 2 - 1) * (Real.cos (Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 /
    (((q : ℝ) ^ 2 + 1) * n) with hL
  have hq2 : 0 < (q : ℝ) ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hq' (by norm_num))
  have hL0 : 0 < L := by positivity
  have hterm : wallAmp n 1 q * wallRate n 1 q ^ (2 * (T / 2)) ≤ wallSum n q (2 * (T / 2)) := by
    unfold wallSum
    refine Finset.single_le_sum (f := fun j => wallAmp n j q * wallRate n j q ^ (2 * (T / 2)))
      (fun j _ => mul_nonneg (wallAmp_nonneg j hq' (by omega)) ?_) ?_
    · rw [pow_mul]; positivity
    · rw [mem_filter, mem_range]; exact ⟨by omega, odd_one⟩
  have hmain : L * wallRate n 1 q ^ T ≤ ε := by
    calc L * wallRate n 1 q ^ T ≤ wallAmp n 1 q * wallRate n 1 q ^ (2 * (T / 2)) :=
          mul_le_mul (wallAmp_one_ge hq' (by omega))
            (pow_le_pow_of_le_one hmu0.le hmu1.le (by omega)) (by positivity)
            (wallAmp_nonneg 1 hq' (by omega))
      _ ≤ ε := by linarith
  have hlog := Real.log_le_log (by positivity) hmain
  rw [Real.log_mul hL0.ne' (by positivity), Real.log_pow] at hlog
  have harg : 4 * ((q : ℝ) ^ 2 - 1) * (Real.cos (Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 /
      (((q : ℝ) ^ 2 + 1) * n * ε) = L / ε := by rw [hL, div_div]
  have hlogmu : Real.log (1 / wallRate n 1 q) = -Real.log (wallRate n 1 q) := by
    rw [one_div, Real.log_inv]
  rw [harg, hlogmu, Real.log_div hL0.ne' hε.ne', div_le_iff₀ (by linarith [Real.log_neg hmu0 hmu1])]
  linarith

end BlockEquilibration
