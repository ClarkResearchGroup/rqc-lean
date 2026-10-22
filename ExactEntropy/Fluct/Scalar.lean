import RqcLean.Spectral.PowerSums
import RqcLean.Analysis.LogTaylor
import ExactEntropy.Tools.DetFloor
import ExactEntropy.VarZBound
import ExactEntropy.FluctSimple
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Vandermonde -- W4a: keeps the import closure of the old chain

/-!
# Scalar glue for the fluctuation channel (blueprint §6)

Pure real-variable lemmas used by `Fluct/Process.lean` (names and namespaces: `Core`, `FluctGlue`,
`CChannel.Em2Sq`):

* `Core.geom_le_arith` — AM–GM `(∏ y_i)^{1/d} ≤ (Σ y_i)/d` (determinant floor `lem:det-floor`);
* `FluctGlue.Λ0_le` — `-(t/d) Σ log(1+c_i) ≤ 0.511 τ` for `Σ c = 0`, `ε ≤ 1/33`;
* `FluctGlue.V_le_Vb` — the closed form of `Var Z` is at most `FluctSimple.Vb d τ`;
* `CChannel.zeta_nonneg_of_close` — `ζ ≥ 0` whenever `|ζ − ζ̂| ≤ 13κε/d²` (Lemma m2, Step 1).
-/

open Real Finset

namespace Core


/-- AM–GM for positive vectors: `(∏ y_i)^{1/d} ≤ (Σ y_i)/d`. -/
theorem geom_le_arith {d : ℕ} (hd : 0 < d) (y : Fin d → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (∏ i, y i) ^ (1 / (d : ℝ)) ≤ (∑ i, y i) / d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin d)) (fun _ => 1 / (d : ℝ)) y
    (fun _ _ => by positivity) (by simp [Finset.sum_const, Finset.card_fin]; field_simp) (fun i _ => hy i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hy i)] at h
  calc (∏ i, y i) ^ (1 / (d : ℝ)) ≤ ∑ i, 1 / (d : ℝ) * y i := h
    _ = (∑ i, y i) / d := by rw [← Finset.mul_sum]; ring


end Core

namespace FluctGlue

open Rqc.PowerSums

/-! ## Target 2: the determinant-floor bound `Λ0 ≤ 0.511 τ`, at the `c`-level. -/

theorem Λ0_le {d : ℕ} (hd2 : 2 ≤ d) (c : Fin d → ℝ) (hc0 : ∑ i, c i = 0)
    (hεle : ε c ≤ 1/33) (t : ℕ) :
    (t:ℝ) / (d:ℝ) * (-∑ i, Real.log (1 + c i))
      ≤ 0.511 * ((d:ℝ) * (∑ i, c i ^ 2) / ((d:ℝ)^2 - 1) * (t:ℝ)) := by
  have hεlt1 : ε c < 1 := lt_of_le_of_lt hεle (by norm_num)
  have hcabs : ∀ i, |c i| ≤ ε c := fun i => abs_le_eps c i
  have hbound := DetFloor.neg_log_det_le c (ε c) hεlt1 hcabs hc0
  have hε0nn : 0 ≤ ε c := norm_nonneg _
  have hp2nn : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1meps : 0 < 1 - ε c := by linarith
  have hbracket : (∑ i, c i ^ 2) / 2 + ε c * (∑ i, c i ^ 2) / (3 * (1 - ε c))
      ≤ (∑ i, c i ^ 2) * (49/96) := by
    have hfactor : (∑ i, c i ^ 2) / 2 + ε c * (∑ i, c i ^ 2) / (3 * (1 - ε c))
        = (∑ i, c i ^ 2) * (1/2 + ε c / (3 * (1 - ε c))) := by field_simp
    rw [hfactor]
    have hstep : ε c / (3 * (1 - ε c)) ≤ 1/96 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have h49 : (1/2 + ε c / (3 * (1 - ε c)) : ℝ) ≤ 49/96 := by linarith
    exact mul_le_mul_of_nonneg_left h49 hp2nn
  have hstep2 : -∑ i, Real.log (1 + c i) ≤ (∑ i, c i ^ 2) * (49/96) := le_trans hbound hbracket
  have htd0 : (0:ℝ) ≤ (t:ℝ)/(d:ℝ) := by positivity
  have hstep3 : (t:ℝ)/(d:ℝ) * (-∑ i, Real.log (1 + c i)) ≤ (t:ℝ)/(d:ℝ) * ((∑ i, c i ^ 2) * (49/96)) :=
    mul_le_mul_of_nonneg_left hstep2 htd0
  refine hstep3.trans ?_
  have hd0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2R : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd2
  have hd2m1 : (0:ℝ) < (d:ℝ)^2 - 1 := by nlinarith
  have ht0 : (0:ℝ) ≤ (t:ℝ) := Nat.cast_nonneg t
  have key : (49:ℝ)/96 * ((d:ℝ)^2 - 1) ≤ 0.511 * (d:ℝ)^2 := by nlinarith [sq_nonneg (d:ℝ)]
  have hkey2 := mul_le_mul_of_nonneg_left key (mul_nonneg ht0 hp2nn)
  have heq1 : (t:ℝ)/(d:ℝ) * ((∑ i, c i ^ 2) * (49/96))
      = ((t:ℝ) * (∑ i, c i ^ 2)) * (49/96) / (d:ℝ) := by ring
  have heq2 : 0.511 * ((d:ℝ) * (∑ i, c i ^ 2) / ((d:ℝ)^2 - 1) * (t:ℝ))
      = ((t:ℝ) * (∑ i, c i ^ 2)) * (0.511 * (d:ℝ)^2) / ((d:ℝ) * ((d:ℝ)^2 - 1)) := by
    field_simp
  rw [heq1, heq2]
  rw [div_le_div_iff₀ hd0 (by positivity)]
  nlinarith [hkey2]

/-! ## Target 1: `Core.core`'s `V` (in `S, Q` form, `S = d`, `Q = d + p₂`) is at most `Vb d τ`. -/

theorem V_le_Vb (d : ℝ) (hd2 : 2 ≤ d) (p2 : ℝ) (hp0 : 0 ≤ p2) (hp2d : p2 ≤ d * (d - 1)) (t : ℕ) :
    let τ := (t:ℝ) * d * p2 / (d^2 - 1)
    (d + 1) / (2*d) * ((d^2 + (d + p2)) / (d * (d+1)))^t
      + (d - 1) / (2*d) * ((d^2 - (d + p2)) / (d * (d-1)))^t - 1
    ≤ FluctSimple.Vb d τ := by
  intro τ
  have h := VarZBound.varZ_bound d hd2 p2 hp0 hp2d t
  simp only at h
  have hd0 : d ≠ 0 := by linarith
  have hd1 : d + 1 ≠ 0 := by linarith
  have hd1' : d - 1 ≠ 0 := by linarith
  have heq1 : (d^2 + (d + p2)) / (d * (d+1)) = 1 + p2 / (d * (d+1)) := by field_simp; ring
  have heq2 : (d^2 - (d + p2)) / (d * (d-1)) = 1 - p2 / (d * (d-1)) := by field_simp; ring
  rw [heq1, heq2]
  exact h


end FluctGlue

namespace CChannel

/-! ## Positivity of `ζ_μ` from Step 1 -/

/-- `ζ ≥ 0` whenever `|ζ − ζ̂| ≤ 13κε/d²`, `ζ̂ = 1 + (κ/d)(c_μ − 6/d)`, `|c_μ| ≤ 6`, `κ ≤ 1`,
`ε ≤ 1/33`, `d ≥ 9` (indeed `ζ ≥ 1 − 20/27 − 1/100`). -/
theorem zeta_nonneg_of_close (d κ ε ζ cμ : ℝ) (hd : 9 ≤ d) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hcμ : |cμ| ≤ 6)
    (h : |ζ - (1 + κ / d * (cμ - 6 / d))| ≤ 13 * κ * ε / d ^ 2) : 0 ≤ ζ := by
  have hd0 : 0 < d := by linarith
  have hu : κ / d ≤ 1 / 9 := by rw [div_le_iff₀ hd0]; linarith
  have hu0 : 0 ≤ κ / d := by positivity
  have hv : 6 / d ≤ 2 / 3 := by rw [div_le_iff₀ hd0]; linarith
  have hv0 : 0 ≤ 6 / d := by positivity
  have hw : 13 * κ * ε / d ^ 2 ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : κ * ε ≤ 1 * (1 / 33) := mul_le_mul hκ1 hε hε0 zero_le_one
    have h2 : 9 * 9 ≤ d * d := mul_le_mul hd hd (by norm_num) hd0.le
    nlinarith
  have hc := abs_le.mp hcμ
  have h' := (abs_le.mp h).1
  have huv : κ / d * (6 / d) ≤ 1 / 9 * (2 / 3) := mul_le_mul hu hv hv0 (by norm_num)
  have hucμ : -(6 * (1 / 9)) ≤ κ / d * cμ := by nlinarith
  nlinarith


end CChannel

#print axioms Core.geom_le_arith
#print axioms FluctGlue.Λ0_le
#print axioms FluctGlue.V_le_Vb
#print axioms CChannel.zeta_nonneg_of_close
