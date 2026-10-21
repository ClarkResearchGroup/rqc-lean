import ExactEntropy.Fluct.Process
import ExactEntropy.Rate2.OneStep3
import ExactEntropy.Variance.MomentsScalar
import RqcLean.Matrix.SpecSum
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.Labels
import RqcLean.Spectral.PowerSums
import RqcLean.Spectral.Psi
import RqcLean.Haar.DiagMoments

/-!
# Exact process moments `E m̂₂`, `E m̂₃` and their scalar bounds (variance plan, Tier 2, "Moments")

For `B` invertible, `A = Bᴴ B` (`Setting.stepMat`), `tr A = d`, `c = spec A − 1`, `p_j = Σ cᵢʲ`,
`ε = ‖c‖∞`, `κ = d p₂/(d²−1)`, `τ = κ t`:

* `Em2_exact`: `E m̂₂ = ((d+1)/2) ζ₂^t − ((d−1)/2) ζ₁₁^t`;
  `Em2_value` (with `ζ₂ = 1 + p₂/(d(d+1))`, `ζ₁₁ = 1 − p₂/(d(d−1))`), `Em2_le`: `E m̂₂ ≤ (1+τ) e^{τ/d}`;
* `trace_cube_eq_psi` (pointwise, `d = k+3`): `tr X³ = n₃ ψ_{(3)}(X) − n₂₁ ψ_{(2,1)}(X) + n₁₁₁ ψ_{(1³)}(X)`;
* `Em3_exact`: `E m̂₃ = (1/d)(n₃ ζ₃^t − n₂₁ ζ₂₁^t + n₁₁₁ ζ₁₁₁^t)`;
  `Em3_value`: `E m̂₃ = Em3scalar d p₂ p₃ t`; `Em3_le`: `E m̂₃ ≤ 1.83 (1+τ)² e^{3τ/d}`.

`m̂₃ = tr X_t³ / d` (`Variance.m3`), with `X_t = W_t† W_t` the repo's process (`Walk.X`).
The degree-three identity is obtained from the master formula `Walk.E_trace_rpow` at `n = 3`: the node
shifts `δ + 3eₘ` vanish for `m ≥ 3` (repeated entry), and for `m = 0, 1, 2` they are permutations of the
partition labels `(3)`, `(2,1)`, `(1³)` (`psi_perm_matrix`), with coefficients `n₃`, `−n₂₁`, `n₁₁₁`.
-/

open MeasureTheory Matrix Finset Real
open Rqc.Spherical (staircase shift vand)
open Setting
open scoped ComplexOrder

noncomputable section

namespace Variance

/-! ## Label symmetry of the matrix `ψ` (under Harish-Chandra) -/

/-- `ψ_{α∘σ}(X) = ψ_α(X)` for `X ≻ 0` and an injective label. -/
theorem psi_perm_matrix {d : ℕ} (H : Rqc.Spectral.HarishChandra d) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (α : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) (hinj : Function.Injective (α ∘ σ)) :
    Rqc.Spectral.psi (α ∘ σ) X = Rqc.Spectral.psi α X := by
  have hα : Function.Injective α := by
    intro a b h
    apply σ.symm.injective; apply hinj; simpa using h
  obtain ⟨y, hy, -, hpsi⟩ := Rqc.Spectral.exists_diag hX
  rw [hpsi, hpsi]
  exact Rqc.Spectral.eq_of_simple (f := fun y => Rqc.Spectral.psi (α ∘ σ) (diagonal fun i => (y i : ℂ)))
    (g := fun y => Rqc.Spectral.psi α (diagonal fun i => (y i : ℂ)))
    (Rqc.Spectral.continuousOn_psi_diag _) (Rqc.Spectral.continuousOn_psi_diag _)
    (fun y hy hy' => by
      rw [← H.formula y hy hy' _ hinj, ← H.formula y hy hy' _ hα, Rqc.Spherical.psi_perm]) hy

/-! ## Node-shift coefficients at `n = 3` -/

/-- `∏_{j<k} (j+a+3)/(j+a) = (k+a)(k+a+1)(k+a+2)/(a(a+1)(a+2))` -/
lemma prod_telescope3 (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∏ j ∈ range k, (((j : ℝ) + a + 3) / ((j : ℝ) + a))
      = ((k : ℝ) + a) * ((k : ℝ) + a + 1) * ((k : ℝ) + a + 2) / (a * (a + 1) * (a + 2)) := by
  induction k with
  | zero =>
    rw [prod_range_zero]; push_cast
    have : a * (a + 1) * (a + 2) ≠ 0 := by positivity
    field_simp; ring
  | succ k ih =>
    rw [prod_range_succ, ih]
    push_cast
    have : (k : ℝ) + a ≠ 0 := by positivity
    field_simp
    ring

variable {k : ℕ}

lemma staircase3_val (j : Fin (k + 3)) : staircase (k + 3) j = (k : ℝ) + 2 - j := by
  simp [staircase]; ring

lemma cm3_factor (m j : Fin (k + 3)) :
    (staircase (k + 3) m + 3 - staircase (k + 3) j) / (staircase (k + 3) m - staircase (k + 3) j)
      = ((j : ℝ) - m + 3) / ((j : ℝ) - m) := by
  rw [staircase3_val, staircase3_val]; congr 1 <;> ring

lemma cm3_eq (m : Fin (k + 3)) :
    Rqc.Spherical.cm (k + 3) m 3
      = ∏ j : Fin (k + 3), (if j = m then 1 else ((j : ℝ) - m + 3) / ((j : ℝ) - m)) := by
  unfold Rqc.Spherical.cm
  rw [Rqc.Spherical.vand_shift_div _ Rqc.Spherical.staircase_injective,
    Rqc.Spherical.prod_erase_eq_prod_ite (k := k + 1)]
  simp_rw [cm3_factor]

lemma cm3_tail (m : Fin (k + 3)) (hm : (m : ℕ) ≤ 2) :
    ∏ j : Fin k, (if (j.succ.succ.succ : Fin (k + 3)) = m then 1 else
        (((j.succ.succ.succ : Fin (k + 3)) : ℝ) - (m : ℝ) + 3)
          / (((j.succ.succ.succ : Fin (k + 3)) : ℝ) - (m : ℝ)))
      = ((k : ℝ) + 3 - m) * ((k : ℝ) + 4 - m) * ((k : ℝ) + 5 - m)
          / ((3 - m) * (4 - m) * (5 - m)) := by
  have e : ∀ j : Fin k, (if (j.succ.succ.succ : Fin (k + 3)) = m then 1 else
        (((j.succ.succ.succ : Fin (k + 3)) : ℝ) - (m : ℝ) + 3)
          / (((j.succ.succ.succ : Fin (k + 3)) : ℝ) - (m : ℝ)))
      = ((j : ℝ) + (3 - m) + 3) / ((j : ℝ) + (3 - m)) := by
    intro j
    rw [ite_eq_right_iff.mpr (fun h => by have := congrArg Fin.val h; simp [Fin.val_succ] at this; omega)]
    simp only [Fin.val_succ]; push_cast; congr 1 <;> ring
  simp_rw [e]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => ((j : ℝ) + (3 - m) + 3) / ((j : ℝ) + (3 - m))) k]
  have hm' : ((m : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hm
  rw [prod_telescope3 _ (by linarith)]
  congr 1 <;> ring

theorem cm3_zero : Rqc.Spherical.cm (k + 3) ⟨0, by omega⟩ 3 = Variance.n3 ((k : ℝ) + 3) := by
  rw [cm3_eq, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, cm3_tail _ (by simp)]
  have h2' : 2 % (k + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [Fin.ext_iff, n3, h2']
  field_simp; ring

theorem cm3_one : Rqc.Spherical.cm (k + 3) ⟨1, by omega⟩ 3 = -Variance.n21 ((k : ℝ) + 3) := by
  rw [cm3_eq, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, cm3_tail _ (by simp)]
  have h2' : 2 % (k + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [Fin.ext_iff, n21, h2']
  field_simp; ring

theorem cm3_two : Rqc.Spherical.cm (k + 3) ⟨2, by omega⟩ 3 = Variance.n111 ((k : ℝ) + 3) := by
  rw [cm3_eq, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, cm3_tail _ (by simp)]
  have h2' : 2 % (k + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [Fin.ext_iff, n111, h2']
  field_simp; ring

/-! ## The three surviving labels -/

lemma shift3_zero : shift (staircase (k + 3)) 3 ⟨0, by omega⟩ = Rqc.partLabel (k + 3) [3] := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | j <;> simp [shift, Rqc.partLabel, Fin.ext_iff]

lemma shift3_one : shift (staircase (k + 3)) 3 ⟨1, by omega⟩
    = Rqc.partLabel (k + 3) [2, 1] ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | j <;>
    simp [shift, Rqc.partLabel, Fin.ext_iff, Equiv.swap_apply_def, staircase]
  ring

lemma shift3_two : shift (staircase (k + 3)) 3 ⟨2, by omega⟩
    = Rqc.partLabel (k + 3) [1, 1, 1]
      ∘ ((Equiv.swap (⟨0, by omega⟩ : Fin (k + 3)) ⟨1, by omega⟩
        * Equiv.swap (⟨1, by omega⟩ : Fin (k + 3)) ⟨2, by omega⟩ : Equiv.Perm (Fin (k + 3)))) := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp [shift, Rqc.partLabel, Fin.ext_iff, Equiv.swap_apply_def, staircase] <;> ring

lemma vand_shift3_tail (i : Fin k) :
    vand (shift (staircase (k + 3)) 3 i.succ.succ.succ) = 0 := by
  apply Rqc.Spherical.vand_shift_eq_zero _ _ _ i.castSucc.castSucc.castSucc
  · intro h; have := congrArg Fin.val h; simp [Fin.val_succ] at this; omega
  · simp [staircase, Fin.val_succ]; ring

/-! ## `tr X³` through spherical functions -/

lemma vand_ne_of_cm {d : ℕ} {m : Fin d} {c : ℝ} (h : Rqc.Spherical.cm d m 3 = c) (hc : c ≠ 0) :
    Function.Injective (shift (staircase d) 3 m) := by
  apply det_vandermonde_ne_zero_iff.1
  intro h0
  unfold Rqc.Spherical.cm at h
  rw [show vand (shift (staircase d) 3 m) = 0 from h0, zero_div] at h
  exact hc h.symm

/-- **`tr X³` through spherical functions** (`d = k + 3`):
`tr X³ = n₃ ψ_{δ+(3)}(X) − n₂₁ ψ_{δ+(2,1)}(X) + n₁₁₁ ψ_{δ+(1³)}(X)`. -/
theorem trace_cube_eq_psi (H : Rqc.Spectral.HarishChandra (k + 3))
    {X : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ} (hX : X.PosDef) :
    Rqc.specSum (fun x => x ^ 3) X
      = n3 ((k : ℝ) + 3) * Rqc.Spectral.psi (Rqc.partLabel (k + 3) [3]) X
        - n21 ((k : ℝ) + 3) * Rqc.Spectral.psi (Rqc.partLabel (k + 3) [2, 1]) X
        + n111 ((k : ℝ) + 3) * Rqc.Spectral.psi (Rqc.partLabel (k + 3) [1, 1, 1]) X := by
  have e : (fun x : ℝ => x ^ 3) = fun x => x ^ (3 : ℝ) := by
    funext x; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e, Rqc.Spectral.master H hX 3, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∀ i : Fin k, Rqc.Spherical.cm (k + 3) i.succ.succ.succ 3 = 0 := fun i => by
    unfold Rqc.Spherical.cm; rw [vand_shift3_tail, zero_div]
  simp only [htail, zero_mul, Finset.sum_const_zero, add_zero]
  have c0 : Rqc.Spherical.cm (k + 3) 0 3 = n3 ((k : ℝ) + 3) := cm3_zero
  have c1 : Rqc.Spherical.cm (k + 3) (0 : Fin (k + 2)).succ 3 = -n21 ((k : ℝ) + 3) := cm3_one
  have c2 : Rqc.Spherical.cm (k + 3) (0 : Fin (k + 1)).succ.succ 3 = n111 ((k : ℝ) + 3) := cm3_two
  have l0 : shift (staircase (k + 3)) 3 0 = Rqc.partLabel (k + 3) [3] := shift3_zero
  have hn21 : n21 ((k : ℝ) + 3) ≠ 0 := by
    unfold n21; have : (0 : ℝ) < ((k : ℝ) + 3) ^ 2 - 1 := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg; nlinarith
    positivity
  have hn111 : n111 ((k : ℝ) + 3) ≠ 0 := by
    unfold n111; have : (0 : ℝ) < (k : ℝ) + 3 - 2 := by linarith
    have : (0 : ℝ) < (k : ℝ) + 3 - 1 := by linarith
    positivity
  have l1 : Rqc.Spectral.psi (shift (staircase (k + 3)) 3 (0 : Fin (k + 2)).succ) X
      = Rqc.Spectral.psi (Rqc.partLabel (k + 3) [2, 1]) X := by
    have hinj := vand_ne_of_cm c1 (neg_ne_zero.2 hn21)
    have l := shift3_one (k := k)
    change shift (staircase (k + 3)) 3 ⟨1, by omega⟩ = _ at l
    change Function.Injective (shift (staircase (k + 3)) 3 ⟨1, by omega⟩) at hinj
    change Rqc.Spectral.psi (shift (staircase (k + 3)) 3 ⟨1, by omega⟩) X = _
    rw [l] at hinj ⊢
    exact psi_perm_matrix H hX _ _ hinj
  have l2 : Rqc.Spectral.psi (shift (staircase (k + 3)) 3 (0 : Fin (k + 1)).succ.succ) X
      = Rqc.Spectral.psi (Rqc.partLabel (k + 3) [1, 1, 1]) X := by
    have hinj := vand_ne_of_cm c2 hn111
    have l := shift3_two (k := k)
    change shift (staircase (k + 3)) 3 ⟨2, by omega⟩ = _ at l
    change Function.Injective (shift (staircase (k + 3)) 3 ⟨2, by omega⟩) at hinj
    change Rqc.Spectral.psi (shift (staircase (k + 3)) 3 ⟨2, by omega⟩) X = _
    rw [l] at hinj ⊢
    exact psi_perm_matrix H hX _ _ hinj
  rw [c0, c1, c2, l0, l1, l2]
  ring

/-! ## The process moments -/

section Process

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `m̂₃ = tr X_t³ / d` -/
def m3 (t : ℕ) (U : Fin t → Rqc.UG d) : ℝ :=
  Rqc.specSum (fun x => x ^ 3) (Walk.X B t U) / d

/-- **Exact `E m̂₂`**: `E m̂₂ = ((d+1)/2) ζ₍₂₎^t − ((d−1)/2) ζ₍₁,₁₎^t`. -/
theorem Em2_exact (H : Rqc.Spectral.HarishChandra d) (hd : 2 ≤ d) (hB : IsUnit B.det) (t : ℕ) :
    ∫ U, Walk.m2 B t U ∂Walk.P t
      = ((d : ℝ) + 1) / 2 * Rqc.Spectral.psi (Rqc.partLabel d [2]) (stepMat B) ^ t
        - ((d : ℝ) - 1) / 2 * Rqc.Spectral.psi (Rqc.partLabel d [1, 1]) (stepMat B) ^ t := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hc : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hpt : ∀ U, Walk.m2 B t U = ∑ i : Fin 2, ![((k : ℝ) + 3) / 2, -(((k : ℝ) + 1) / 2)] i
      * Rqc.Spectral.psi (![Rqc.partLabel (k + 2) [2], Rqc.partLabel (k + 2) [1, 1]] i)
          (Walk.X B t U) := fun U => by
    rw [Walk.m2, Rqc.Spectral.specSum_sq_eq_psi H (Walk.X_posDef B hB t U), hc]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [hpt]
  rw [Walk.E_sum_psi B hB t]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc]
  ring

/-- `E m̂₂` in terms of `p₂`: `((d+1)/2)(1 + p₂/(d(d+1)))^t − ((d−1)/2)(1 − p₂/(d(d−1)))^t`. -/
theorem Em2_value (H : Rqc.Spectral.HarishChandra d) (hd : 2 ≤ d) (hB : IsUnit B.det)
    (htr : (stepMat B).trace.re = d) (t : ℕ) :
    ∫ U, Walk.m2 B t U ∂Walk.P t
      = ((d : ℝ) + 1) / 2 * (1 + Rqc.PowerSums.p (stepC B) 2 / (d * (d + 1))) ^ t
        - ((d : ℝ) - 1) / 2 * (1 - Rqc.PowerSums.p (stepC B) 2 / (d * (d - 1))) ^ t := by
  rw [Em2_exact B H hd hB t, Fluct.zeta2_stepMat B H hd hB htr, Fluct.zeta11_stepMat B H hd hB htr]

/-- **`E m̂₂ ≤ (1+τ) e^{τ/d}`**, `τ = κ t`. -/
theorem Em2_le (H : Rqc.Spectral.HarishChandra d) (hd : 2 ≤ d) (hB : IsUnit B.det)
    (htr : (stepMat B).trace.re = d) (hε : Rqc.PowerSums.ε (stepC B) < 1) (t : ℕ) :
    ∫ U, Walk.m2 B t U ∂Walk.P t
      ≤ (1 + Rqc.PowerSums.κ d (stepC B) * t) * exp (Rqc.PowerSums.κ d (stepC B) * t / d) := by
  rw [Em2_value B H hd hB htr t]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 : 0 ≤ Rqc.PowerSums.ε (stepC B) := norm_nonneg _
  have hp0 := Rqc.PowerSums.p2_nonneg (stepC B)
  have hp1 : Rqc.PowerSums.p (stepC B) 2 ≤ d * Rqc.PowerSums.ε (stepC B) ^ 2 := Rqc.PowerSums.p2_le _
  have hε2 : Rqc.PowerSums.ε (stepC B) ^ 2 < 1 := by nlinarith
  have hp : Rqc.PowerSums.p (stepC B) 2 < d * (d - 1) := by nlinarith
  exact Em2_scalar_le d _ t (by linarith) hp0 hp

theorem continuous_m3 (hB : IsUnit B.det) (t : ℕ) : Continuous (m3 B t) :=
  (Walk.continuous_specSum_X B hB t (continuous_pow 3).continuousOn).div_const _

theorem integrable_m3 (hB : IsUnit B.det) (t : ℕ) : Integrable (m3 B t) (Walk.P t) :=
  Walk.integrable_of_continuous_path (continuous_m3 B hB t)

/-- **Exact `E m̂₃`**: `E m̂₃ = (1/d)(n₃ ζ₍₃₎^t − n₂₁ ζ₍₂,₁₎^t + n₁₁₁ ζ₍₁³₎^t)`. -/
theorem Em3_exact (H : Rqc.Spectral.HarishChandra d) (hd : 3 ≤ d) (hB : IsUnit B.det) (t : ℕ) :
    ∫ U, m3 B t U ∂Walk.P t
      = (1 / d) * (n3 d * Rate2.zeta3 B ^ t - n21 d * Rate2.zeta21 B ^ t
          + n111 d * Rate2.zeta111 B ^ t) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have hc : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
  have hpt : ∀ U, m3 B t U = ∑ i : Fin 3,
      ![1 / ((k : ℝ) + 3) * n3 ((k : ℝ) + 3), -(1 / ((k : ℝ) + 3) * n21 ((k : ℝ) + 3)),
        1 / ((k : ℝ) + 3) * n111 ((k : ℝ) + 3)] i
      * Rqc.Spectral.psi (![Rqc.partLabel (k + 3) [3], Rqc.partLabel (k + 3) [2, 1],
          Rqc.partLabel (k + 3) [1, 1, 1]] i) (Walk.X B t U) := fun U => by
    rw [m3, trace_cube_eq_psi H (Walk.X_posDef B hB t U), hc]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  simp_rw [hpt]
  rw [Walk.E_sum_psi B hB t]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hc, Rate2.zeta3, Rate2.zeta21, Rate2.zeta111]
  ring

/-- `E m̂₃ = Em3scalar d p₂ p₃ t` (Rate2 Lemma 5.1 values `ζ_μ = 1 + a_μ`). -/
theorem Em3_value (H : Rqc.Spectral.HarishChandra d) (hd : 3 ≤ d) (hB : IsUnit B.det)
    (htr : (stepMat B).trace.re = d) (hε : Rqc.PowerSums.ε (stepC B) < 1) (t : ℕ) :
    ∫ U, m3 B t U ∂Walk.P t
      = Em3scalar d (Rqc.PowerSums.p (stepC B) 2) (Rqc.PowerSums.p (stepC B) 3) t := by
  have hD : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : (d : ℝ) - 1 ≠ 0 := by intro h; linarith
  have h1' : (d : ℝ) + 1 ≠ 0 := by intro h; linarith
  have h2 : (d : ℝ) - 2 ≠ 0 := by intro h; linarith
  have h2' : (d : ℝ) + 2 ≠ 0 := by intro h; linarith
  have hsq : (d : ℝ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have z3 : Rate2.zeta3 B = 1 + a3 d (Rqc.PowerSums.p (stepC B) 2) (Rqc.PowerSums.p (stepC B) 3) := by
    rw [Rate2.zeta3_val B htr hd]; simp only [Rqc.DiagMoments.yP, Rqc.DiagMoments.h3, a3]; ring
  have z21 : Rate2.zeta21 B = 1 + a21 d (Rqc.PowerSums.p (stepC B) 2) (Rqc.PowerSums.p (stepC B) 3) := by
    rw [Rate2.zeta21_val B htr hd hε]; simp only [Rqc.PowerSums.κ, a21]; field_simp; ring
  have z111 : Rate2.zeta111 B = 1 + a111 d (Rqc.PowerSums.p (stepC B) 2) (Rqc.PowerSums.p (stepC B) 3) := by
    rw [Rate2.zeta111_val B htr hd hε]; simp only [Rqc.PowerSums.κ, a111]; field_simp; ring
  rw [Em3_exact B H hd hB t, z3, z21, z111, Em3scalar]

/-- **`E m̂₃ ≤ 1.83 (1+τ)² e^{3τ/d}`**, `τ = κ t`, for `d ≥ 16`, `tr A = d`, `ε ≤ 1/33`. -/
theorem Em3_le (H : Rqc.Spectral.HarishChandra d) (hd : 16 ≤ d) (hB : IsUnit B.det)
    (htr : (stepMat B).trace.re = d) (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (t : ℕ) :
    ∫ U, m3 B t U ∂Walk.P t
      ≤ 183 / 100 * (1 + Rqc.PowerSums.κ d (stepC B) * t) ^ 2
          * exp (3 * (Rqc.PowerSums.κ d (stepC B) * t) / d) := by
  rw [Em3_value B H (by omega) hB htr (by linarith) t]
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have h := Em3_scalar_le_simple (d : ℝ) (Rqc.PowerSums.p (stepC B) 2) (Rqc.PowerSums.p (stepC B) 3)
    (Rqc.PowerSums.ε (stepC B)) t hdR (norm_nonneg _) hε (Rqc.PowerSums.abs_p3_le _)
    (Rqc.PowerSums.p2_nonneg _) (Rqc.PowerSums.p2_le _)
  have hτ : tau (d : ℝ) (Rqc.PowerSums.p (stepC B) 2) t = Rqc.PowerSums.κ d (stepC B) * t := rfl
  rwa [hτ] at h

end Process

end Variance

