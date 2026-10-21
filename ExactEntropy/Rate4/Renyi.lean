import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Deriv
import ExactEntropy.Rate2.Cubic
import ExactEntropy.Final.EntropyBounds
import RqcLean.Spectral.HarishChandra.Assembly
import RqcLean.Spectral.PowerSums

/-!
# Rate note 4, §3: entropy sandwich, `E m̂₂` and the concave majorant (Lemma 3.4, l. 253–268; Prop. 3.5 (iii),
l. 290–291)

* `logd_sub_S_le` (**Lemma 3.4(a)**, Rényi-2 bound): `log d − S_t ≤ log(m̂₂/Z²)` surely (finite Jensen on the
  eigenvalues, or `Rate2.G_upper` + `Fluct.entropy_identity`); with `Final.S_le_log`, `0 ≤ log d − S_t`;
* `G_sandwich`: the form used downstream, `log Z ≤ G ≤ log m̂₂ − log Z`, `G = D̂/Z`;
* `concaveOn_logpow4`: `u ↦ log(u + e³)⁴` is concave on `[0, ∞)` (`h'' = 4L²(3 − L)/(u+e³)² ≤ 0`, `L = log(u+e³) ≥ 3`);
* `jensen_logpow4` (Lemma 3.4(b), Lean form): `E log(m̂₂ + e³)⁴ ≤ log(E m̂₂ + e³)⁴` (`ConcaveOn.le_map_integral`);
  replaces the note's least concave majorant `ψ` (deviation, see the plan §2);
* `Em2_le_sqrt`: `E m̂₂ ≤ √ℳ` (Cauchy–Schwarz / Jensen from `Fluct.Em2sq_le_process`).
-/

open MeasureTheory Real Setting ProbabilityTheory

noncomputable section

namespace Rate4

section process

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

private theorem rn_Z_pos (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    0 < Walk.Z B t U := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Fluct.Z_eq]
  exact div_pos (Finset.sum_pos (fun i _ => Fluct.eig_pos B hB t U i) Finset.univ_nonempty)
    (by exact_mod_cast hd)

private theorem rn_m2_pos (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    0 < Walk.m2 B t U := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Fluct.m2_eq]
  exact div_pos
    (Finset.sum_pos (fun i _ => pow_pos (Fluct.eig_pos B hB t U i) 2) Finset.univ_nonempty)
    (by exact_mod_cast hd)

/-- **Lemma 3.4(a)**: `log d − S_t ≤ log(m̂₂/Z²)` -/
theorem logd_sub_S_le (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    Real.log d - Fluct.S B t U ≤ Real.log (Walk.m2 B t U / Walk.Z B t U ^ 2) := by
  have hZpos := rn_Z_pos B hd hB t U
  have hm2pos := rn_m2_pos B hd hB t U
  have hGupper := Rate2.G_upper B hd hB t U
  have hei := Fluct.entropy_identity B hd hB t U
  have hlogdiv : Real.log (Walk.m2 B t U / Walk.Z B t U)
      = Real.log (Walk.m2 B t U) - Real.log (Walk.Z B t U) :=
    Real.log_div hm2pos.ne' hZpos.ne'
  have hlogsq : Real.log (Walk.m2 B t U / Walk.Z B t U ^ 2)
      = Real.log (Walk.m2 B t U) - 2 * Real.log (Walk.Z B t U) := by
    rw [Real.log_div hm2pos.ne' (pow_ne_zero 2 hZpos.ne'), Real.log_pow]
    push_cast; ring
  rw [hlogdiv] at hGupper
  rw [hlogsq]
  linarith [hei, hGupper]

/-- `log Z ≤ G ≤ log m̂₂ − log Z` with `G = D̂/Z` (Lemma 3.4(a) via the entropy identity) -/
theorem G_sandwich (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    Real.log (Walk.Z B t U) ≤ Walk.Dhat B t U / Walk.Z B t U
      ∧ Walk.Dhat B t U / Walk.Z B t U ≤ Real.log (Walk.m2 B t U) - Real.log (Walk.Z B t U) := by
  have hZpos := rn_Z_pos B hd hB t U
  have hm2pos := rn_m2_pos B hd hB t U
  have hSle := Final.S_le_log B t U
  have hei := Fluct.entropy_identity B hd hB t U
  have hGupper := Rate2.G_upper B hd hB t U
  have hlogdiv : Real.log (Walk.m2 B t U / Walk.Z B t U)
      = Real.log (Walk.m2 B t U) - Real.log (Walk.Z B t U) :=
    Real.log_div hm2pos.ne' hZpos.ne'
  rw [hlogdiv] at hGupper
  exact ⟨by linarith [hei, hSle], hGupper⟩

/-- `E m̂₂ ≤ √ℳ` (l. 290) -/
theorem Em2_le_sqrt (hd : 9 ≤ d) (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (t : ℕ) :
    ∫ U, Walk.m2 B t U ∂Walk.P t
      ≤ √(FluctSimple.Mb d (Rqc.PowerSums.κ d (stepC B) * t) (Rqc.PowerSums.ε (stepC B))) := by
  have hM := Fluct.Em2sq_le_process B (Rqc.HC.harishChandra d) (CChannel.zeta4Facts d) hd hB htr hε t
  have hmc := Walk.continuous_m2 B hB t
  have hi2 : Integrable (fun U => Walk.m2 B t U ^ 2) (Walk.P t) :=
    Walk.integrable_of_continuous_path (hmc.pow 2)
  have hmL2 : MemLp (Walk.m2 B t) 2 (Walk.P t) :=
    (memLp_two_iff_integrable_sq hmc.aestronglyMeasurable).2 hi2
  have hvar := variance_nonneg (Walk.m2 B t) (Walk.P t)
  rw [variance_eq_sub hmL2] at hvar
  have hvareq : (Walk.P t)[Walk.m2 B t ^ 2] = ∫ U, Walk.m2 B t U ^ 2 ∂Walk.P t := rfl
  have hmeaneq : (Walk.P t)[Walk.m2 B t] = ∫ U, Walk.m2 B t U ∂Walk.P t := rfl
  rw [hvareq, hmeaneq] at hvar
  have hsq : (∫ U, Walk.m2 B t U ∂Walk.P t) ^ 2 ≤ ∫ U, Walk.m2 B t U ^ 2 ∂Walk.P t := by linarith
  have hsq' : (∫ U, Walk.m2 B t U ∂Walk.P t) ^ 2
      ≤ FluctSimple.Mb d (Rqc.PowerSums.κ d (stepC B) * t) (Rqc.PowerSums.ε (stepC B)) := hsq.trans hM
  have hnn : 0 ≤ ∫ U, Walk.m2 B t U ∂Walk.P t := by
    apply integral_nonneg
    intro U
    rw [Fluct.m2_eq]
    exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg d)
  have hMnn : 0 ≤ FluctSimple.Mb d (Rqc.PowerSums.κ d (stepC B) * t) (Rqc.PowerSums.ε (stepC B)) :=
    le_trans (sq_nonneg _) hsq'
  exact (Real.le_sqrt hnn hMnn).2 hsq'

end process

/-- `u ↦ log(u + e³)⁴` is concave on `[0, ∞)` -/
theorem concaveOn_logpow4 : ConcaveOn ℝ (Set.Ici 0) (fun u : ℝ => Real.log (u + exp 3) ^ 4) := by
  have hcont : ContinuousOn (fun u : ℝ => Real.log (u + exp 3)) (Set.Ici (0 : ℝ)) := by
    have hcadd : Continuous fun u : ℝ => u + exp 3 := by fun_prop
    apply ContinuousOn.log hcadd.continuousOn
    intro x hx
    have hex : (0 : ℝ) < exp 3 := Real.exp_pos 3
    have hx0 : (0 : ℝ) ≤ x := hx
    linarith
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici (0:ℝ))
    (f := fun u => Real.log (u + exp 3) ^ 4)
    (f' := fun u => 4 * Real.log (u + exp 3) ^ 3 / (u + exp 3))
    (f'' := fun u => 4 * Real.log (u + exp 3) ^ 2 * (3 - Real.log (u + exp 3)) / (u + exp 3) ^ 2)
    (hcont.pow 4) ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx ⊢
    have hxpos : (0 : ℝ) < x := hx
    have hpos : (0 : ℝ) < x + exp 3 := by have := Real.exp_pos (3:ℝ); linarith
    have hL : HasDerivAt (fun u : ℝ => u + exp 3) 1 x := (hasDerivAt_id x).add_const _
    have hlog : HasDerivAt (fun u : ℝ => Real.log (u + exp 3)) (1 / (x + exp 3)) x :=
      hL.log hpos.ne'
    have hraw := hlog.fun_pow 4
    have := hraw.hasDerivWithinAt (s := Set.Ioi (0:ℝ))
    convert this using 1
    push_cast; ring
  · intro x hx
    rw [interior_Ici] at hx ⊢
    have hxpos : (0 : ℝ) < x := hx
    have hpos : (0 : ℝ) < x + exp 3 := by have := Real.exp_pos (3:ℝ); linarith
    have hne : x + exp 3 ≠ 0 := hpos.ne'
    have hL : HasDerivAt (fun u : ℝ => u + exp 3) 1 x := (hasDerivAt_id x).add_const _
    have hlog : HasDerivAt (fun u : ℝ => Real.log (u + exp 3)) (1 / (x + exp 3)) x :=
      hL.log hpos.ne'
    have hnum : HasDerivAt (fun u : ℝ => 4 * Real.log (u + exp 3) ^ 3)
        (4 * ((3 : ℕ) * Real.log (x + exp 3) ^ (3 - 1) * (1 / (x + exp 3)))) x :=
      (hlog.fun_pow 3).const_mul 4
    have hraw := (hnum.div hL hne).hasDerivWithinAt (s := Set.Ioi (0:ℝ))
    convert hraw using 1
    push_cast; field_simp
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : (0 : ℝ) < x := hx
    have hpos : (0 : ℝ) < x + exp 3 := by have := Real.exp_pos (3:ℝ); linarith
    have hL3 : (3 : ℝ) ≤ Real.log (x + exp 3) := by
      have h1 : Real.log (exp 3) ≤ Real.log (x + exp 3) :=
        Real.log_le_log (Real.exp_pos 3) (by linarith)
      rwa [Real.log_exp] at h1
    have hden : (0 : ℝ) < (x + exp 3) ^ 2 := by positivity
    have hsq : (0:ℝ) ≤ Real.log (x + exp 3) ^ 2 := sq_nonneg _
    rw [div_nonpos_iff]
    right
    constructor
    · nlinarith [hsq, hL3]
    · linarith [hden]

/-- Jensen for the concave majorant: `E log(m + e³)⁴ ≤ log(E m + e³)⁴` for `m ≥ 0` -/
theorem jensen_logpow4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m2 : Ω → ℝ) (hm2 : ∀ ω, 0 ≤ m2 ω) (hi : Integrable m2 μ)
    (hi4 : Integrable (fun ω => Real.log (m2 ω + exp 3) ^ 4) μ) :
    ∫ ω, Real.log (m2 ω + exp 3) ^ 4 ∂μ ≤ Real.log (∫ ω, m2 ω ∂μ + exp 3) ^ 4 := by
  have hcont : ContinuousOn (fun u : ℝ => Real.log (u + exp 3)) (Set.Ici (0 : ℝ)) := by
    have hcadd : Continuous fun u : ℝ => u + exp 3 := by fun_prop
    apply ContinuousOn.log hcadd.continuousOn
    intro x hx
    have hex : (0 : ℝ) < exp 3 := Real.exp_pos 3
    have hx0 : (0 : ℝ) ≤ x := hx
    linarith
  have hfs : ∀ᵐ ω ∂μ, m2 ω ∈ Set.Ici (0 : ℝ) := Filter.Eventually.of_forall hm2
  have hgi : Integrable ((fun u : ℝ => Real.log (u + exp 3) ^ 4) ∘ m2) μ := hi4
  have := concaveOn_logpow4.le_map_integral (hcont.pow 4) isClosed_Ici hfs hi hgi
  exact this

end Rate4
