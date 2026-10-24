import RqcLean.Haar.DiagMoments

/-!
# Closed forms of the degree-two and degree-three diagonal moments

The moments of `C̃ = U diag(c) U†` in `Rqc.DiagMoments` are stated with the named constants `g3`, `k3`, `l3` and
`κ`.  The rate-note computations of `Covariance/PivotMoments` use the same moments with the values written out in
`p₂ = Rqc.PowerSums.p c 2` and `p₃ = Rqc.PowerSums.p c 3`; this file derives those forms.  All declarations are in
the namespace `DiagMomentClosedForms`.
-/

open MeasureTheory Rqc Rqc.DiagMoments

noncomputable section

namespace DiagMomentClosedForms

variable {d : ℕ} {c : Fin d → ℝ}

/-- `E[C̃_aa C̃_bb] = −p₂/(d(d²−1))` for `a ≠ b` (`= −κ/d²`) -/
theorem E_diag_mul_diag (hc0 : ∑ i, c i = 0) (hd : 2 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re ∂haarU
      = -(Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) := by
  rw [E_uw hc0 hd hab]
  unfold Rqc.PowerSums.κ
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd1 : (d : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
  field_simp

/-- `E[C̃_aa C̃_bb²] = −2p₃/(d(d+1)(d+2)(d−1))` for `a ≠ b` -/
theorem E_k3_closed (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re ^ 2 ∂haarU
      = -(2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) - 1))) := by
  have h := E_k3 hc0 hd hab.symm
  have hpt : ∀ U : UG d, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re ^ 2
      = (Rqc.Cubic.Ct c U b b).re ^ 2 * (Rqc.Cubic.Ct c U a a).re := fun U => by ring
  simp only [hpt]
  rw [h]
  have hD3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by intro h; linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by intro h; linarith
  have hd1' : (d : ℝ) + 1 ≠ 0 := by intro h; linarith
  have hd2 : (d : ℝ) + 2 ≠ 0 := by intro h; linarith
  unfold k3 h3
  field_simp

/-- `E[C̃_aa |C̃_ab|²] = p₃/((d²−1)(d+2))` for `a ≠ b` -/
theorem E_g3_closed (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re * ‖Rqc.Cubic.Ct c U a b‖ ^ 2 ∂haarU
      = Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)) :=
  E_g3 hc0 hd hab

/-- `E[u |b|²] = g₃ + (k−1) l₃` for the column `b = (C̃_ik)_{i<k}` above the diagonal and `u = C̃₀₀`
(`1 ≤ k < d`), with `g₃, l₃` written out -/
theorem E_u_colAbove (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) :
    ∫ U, (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re
        * ∑ i : Fin k, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2 ∂haarU
      = Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))
        - ((k : ℝ) - 1) * (2 * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))) := by
  rw [E_diag_colAbove hc0 hd k hk 0 (by omega)]
  simp only [l3, g3]
  have hD3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by intro h; linarith
  have hd2' : (d : ℝ) + 2 ≠ 0 := by intro h; linarith
  have hdsq : (d : ℝ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  field_simp
  ring

/-- `|g₃| ≤ qκ/(d(d+2))` with `g₃` written out (`q = |p₃|/p₂`) -/
theorem abs_g3_closed_le (hd : 3 ≤ d) (hp2 : 0 < Rqc.PowerSums.p c 2) :
    |Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))|
      ≤ |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2)) :=
  (abs_deg3_le hd hp2).1

end DiagMomentClosedForms
