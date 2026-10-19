import ExactEntropy.Rate.Master1
import ExactEntropy.Rate2.Defs

/-!
# Rate note 2, §3: the master formula with base `p₁²` (`lem:master2`, l. 204–216)

Notation (0-indexed; the note's `m` is Lean's `m + 1`):
* `lab2 d = δ + (2)`, `lab11 d = δ + (1,1)` (`CChannel.partLabel`);
* `labM2 d m n = δ + (2) + n e_m`, `labM11 d m n = δ + (1,1) + n e_m` (`Spherical.shift`);
* `c2 d m n = Δ(δ+(2)+ne_m)/Δ(δ)`, `c11 d m n = Δ(δ+(1,1)+ne_m)/Δ(δ)` (the note's `c^μ_m(n)`).

Main statements:
* `sum_sq_mul_alternant_staircase` (Pieri, `p₁² a_δ = a_{δ+(2)} + a_{δ+(1,1)}`, l. 212) and
  `master2_pointwise` (both node shifts);
* `master2` (`lem:master2`): `(tr X)² tr Xⁿ = Σ_m c2 ψ_{labM2} + Σ_m c11 ψ_{labM11}` for `X ≻ 0`;
* `E_master2`, `hasDerivAt_E_master2`: on the process (multiplicativity, dominated differentiation);
* `Dhat_mul_Zsq`: `d³ D̂ Z² = (tr X)² tr X log X`;
* label identities `labM2_zero_one = δ+(3)`, `labM2_one_one = labM11_zero_one = δ+(2,1)`,
  `labM11_two_one = δ+(1³)`;
* `hasDerivAt_psi_shift_gen`: `n ↦ ψ_{α + n e_m}(X)` is differentiable everywhere (any base label `α`,
  any `m`), with derivative the pivot transform times `log π_m` (generalises `Walk.hasDerivAt_psi_shift`,
  which is the case `α = δ`, `n₀ = 1`);
* pivot forms of the new labels (`psi_labM2_eq`, …).

Templates: `Rate.Master1` (the base-`p₁` version: `sum_mul_alternant_staircase`, `master1_pointwise`,
`master1_simple`, `master1`, `E_master1`, `hasDerivAt_E_master1`, `psi_labL_eq`, `hasDerivAt_psi_labL`).
-/

open MeasureTheory Matrix Filter Topology
open Spherical (staircase shift vand alternant)
open scoped ComplexOrder

noncomputable section

namespace Rate2

variable {d : ℕ}

/-! ## Labels and weights -/

/-- `δ + (2)` -/
def lab2 (d : ℕ) : Fin d → ℝ := CChannel.partLabel d [2]

/-- `δ + (1,1)` -/
def lab11 (d : ℕ) : Fin d → ℝ := CChannel.partLabel d [1, 1]

/-- `δ + (2) + n e_m` (`m` 0-indexed) -/
def labM2 (d : ℕ) (m : Fin d) (n : ℝ) : Fin d → ℝ := shift (lab2 d) n m

/-- `δ + (1,1) + n e_m` (`m` 0-indexed) -/
def labM11 (d : ℕ) (m : Fin d) (n : ℝ) : Fin d → ℝ := shift (lab11 d) n m

/-- `c^{(2)}_m(n) = Δ(δ+(2)+ne_m)/Δ(δ)` -/
def c2 (d : ℕ) (m : Fin d) (n : ℝ) : ℝ := vand (labM2 d m n) / vand (staircase d)

/-- `c^{(1,1)}_m(n) = Δ(δ+(1,1)+ne_m)/Δ(δ)` -/
def c11 (d : ℕ) (m : Fin d) (n : ℝ) : ℝ := vand (labM11 d m n) / vand (staircase d)

/-! ## Private helpers -/

private theorem m2_getD_two (j : ℕ) :
    ((([2] : List ℕ).getD j 0 : ℕ) : ℝ) = if j = 0 then 2 else 0 := by
  rcases j with _ | j <;> simp

private theorem m2_getD_11 (j : ℕ) :
    ((([1, 1] : List ℕ).getD j 0 : ℕ) : ℝ) = if j = 0 ∨ j = 1 then 1 else 0 := by
  rcases j with _ | _ | j <;> simp

private theorem m2_prod_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (p e : ι → ℝ)
    (S : Finset ι) (he : ∀ i ∉ S, e i = 0) :
    ∏ i, p i ^ e i = ∏ i ∈ S, p i ^ e i :=
  (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => by rw [he i hi, Real.rpow_zero]).symm

/-! ## The master formula (`lem:master2`) -/

/-- Pieri (l. 212; v2 Prop. 18): `p₁² a_δ = a_{δ+(2)} + a_{δ+(1,1)}`. Two node shifts with `n = 1`
(`Rate.sum_mul_alternant_staircase`, then `Spherical.node_shift` at `lab1`: the labels `δ + e₁ + e_m`,
`m ≥ 3`, repeat an entry). `2 ≤ d` is needed (at `d = 1` the right side is `y² + y`). -/
theorem sum_sq_mul_alternant_staircase (hd : 2 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i) :
    (∑ i, y i) ^ 2 * alternant y (staircase d) = alternant y (lab2 d) + alternant y (lab11 d) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h1 := Rate.sum_mul_alternant_staircase (by omega : 0 < k + 2) y hy
  have h2 := Spherical.node_shift y (Rate.lab1 (k + 2)) 1 hy
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h2
  have e0 : shift (Rate.lab1 (k + 2)) 1 0 = lab2 (k + 2) := by
    funext j; obtain ⟨j, hj⟩ := j
    rcases j with _ | j <;>
      simp (disch := omega) [Nat.mod_eq_of_lt, shift, Rate.lab1, lab2, CChannel.partLabel,
        Fin.ext_iff]
    all_goals (try simp only [List.getElem?_cons_zero, Option.getD_some])
    all_goals (try push_cast)
    all_goals ring
  have e1 : shift (Rate.lab1 (k + 2)) 1 (0 : Fin (k + 1)).succ = lab11 (k + 2) := by
    funext j; obtain ⟨j, hj⟩ := j
    rcases j with _ | _ | j <;>
      simp (disch := omega) [Nat.mod_eq_of_lt, shift, Rate.lab1, lab11, CChannel.partLabel,
        Fin.ext_iff]
    all_goals (try simp only [List.getElem?_cons_zero, Option.getD_some])
    all_goals (try push_cast)
    all_goals ring
  have hz : ∀ m : Fin k, alternant y (shift (Rate.lab1 (k + 2)) 1 m.succ.succ) = 0 := by
    intro m
    refine Spherical.alternant_eq_zero_of_vand_eq_zero _ _
      (Spherical.vand_shift_eq_zero _ _ _ m.succ.castSucc ?_ ?_)
    · intro h
      have := congrArg Fin.val h
      simp at this
    · simp [Rate.lab1, staircase]
      ring
  simp only [hz, Finset.sum_const_zero, add_zero, e0, e1] at h2
  have hpow : Spherical.powerSum y 1 = ∑ i, y i := by
    simp [Spherical.powerSum, Real.rpow_one]
  rw [hpow, ← h1] at h2
  rw [← h2]
  ring

/-- both node shifts: `p₁² pₙ a_δ = Σ_m a_{δ+(2)+ne_m} + Σ_m a_{δ+(1,1)+ne_m}` -/
theorem master2_pointwise (hd : 2 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i) (n : ℝ) :
    (∑ i, y i) ^ 2 * Spherical.powerSum y n * alternant y (staircase d)
      = ∑ m, alternant y (labM2 d m n) + ∑ m, alternant y (labM11 d m n) := by
  have h1 := sum_sq_mul_alternant_staircase hd y hy
  have h2 := Spherical.node_shift y (lab2 d) n hy
  have h3 := Spherical.node_shift y (lab11 d) n hy
  calc (∑ i, y i) ^ 2 * Spherical.powerSum y n * alternant y (staircase d)
      = Spherical.powerSum y n * ((∑ i, y i) ^ 2 * alternant y (staircase d)) := by ring
    _ = Spherical.powerSum y n * alternant y (lab2 d)
        + Spherical.powerSum y n * alternant y (lab11 d) := by rw [h1]; ring
    _ = ∑ m, alternant y (labM2 d m n) + ∑ m, alternant y (labM11 d m n) := by
        rw [h2, h3]; rfl

/-- at simple spectrum (HC's formula `Spectral.alt_ratio_eq_psi`; labels with a repeated entry have
`a_L = 0 = Δ(L)`) -/
theorem master2_simple (H : Spectral.HarishChandra d) (hd : 2 ≤ d) {y : Fin d → ℝ}
    (hy : ∀ i, 0 < y i) (hinj : Function.Injective y) (n : ℝ) :
    (∑ i, y i) ^ 2 * ∑ i, y i ^ n
      = ∑ m, c2 d m n * Spectral.psi (labM2 d m n) (diagonal fun i => (y i : ℂ))
        + ∑ m, c11 d m n * Spectral.psi (labM11 d m n) (diagonal fun i => (y i : ℂ)) := by
  have hδ := Spectral.alternant_staircase_ne_zero (d := d) hinj
  have h := master2_pointwise hd y hy n
  have hpow : Spherical.powerSum y n = ∑ i, y i ^ n := rfl
  rw [hpow] at h
  have hterm2 : ∀ m, c2 d m n * Spectral.psi (labM2 d m n) (diagonal fun i => (y i : ℂ))
      = alternant y (labM2 d m n) / alternant y (staircase d) := by
    intro m
    by_cases hv : vand (labM2 d m n) = 0
    · rw [Spherical.alternant_eq_zero_of_vand_eq_zero y _ hv]
      simp [c2, hv]
    · rw [c2, Spectral.alt_ratio_eq_psi H hy hinj hv]
  have hterm11 : ∀ m, c11 d m n * Spectral.psi (labM11 d m n) (diagonal fun i => (y i : ℂ))
      = alternant y (labM11 d m n) / alternant y (staircase d) := by
    intro m
    by_cases hv : vand (labM11 d m n) = 0
    · rw [Spherical.alternant_eq_zero_of_vand_eq_zero y _ hv]
      simp [c11, hv]
    · rw [c11, Spectral.alt_ratio_eq_psi H hy hinj hv]
  simp_rw [hterm2, hterm11]
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, ← h, mul_div_cancel_right₀ _ hδ]

/-- **Lemma master2** (l. 204–216): `(tr X)² tr Xⁿ = Σ_{μ,m} c^μ_m(n) ψ_{δ+μ+ne_m}(X)`, `X ≻ 0`, `n ∈ ℝ`
(density + continuity, `Spectral.eq_of_simple`, as `Rate.master1`) -/
theorem master2 (H : Spectral.HarishChandra d) (hd : 2 ≤ d) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (n : ℝ) :
    Spectral.specSum id X ^ 2 * Spectral.specSum (fun x => x ^ n) X
      = ∑ m, c2 d m n * Spectral.psi (labM2 d m n) X
        + ∑ m, c11 d m n * Spectral.psi (labM11 d m n) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := Spectral.exists_diag hX
  have e1 : Spectral.specSum id X = ∑ i, y i := by rw [hspec]; simp
  have e2 : Spectral.specSum (fun x => x ^ n) X = ∑ i, y i ^ n := hspec _
  rw [e1, e2]
  simp_rw [hpsi]
  refine Spectral.eq_of_simple
    (f := fun y : Fin d → ℝ => (∑ i, y i) ^ 2 * ∑ i, y i ^ n)
    (g := fun y : Fin d → ℝ =>
      ∑ m, c2 d m n * Spectral.psi (labM2 d m n) (diagonal fun i => (y i : ℂ))
        + ∑ m, c11 d m n * Spectral.psi (labM11 d m n) (diagonal fun i => (y i : ℂ)))
    ?_ ?_ (fun y hy hinj => master2_simple H hd hy hinj n) hy
  · exact ((continuousOn_finsetSum _ fun i _ => (continuous_apply i).continuousOn).pow 2).mul
      (Spectral.continuousOn_sum_rpow n)
  · exact (continuousOn_finsetSum _ fun m _ =>
      continuousOn_const.mul (Spectral.continuousOn_psi_diag (labM2 d m n))).add
      (continuousOn_finsetSum _ fun m _ =>
        continuousOn_const.mul (Spectral.continuousOn_psi_diag (labM11 d m n)))

section process

variable (B : Matrix (Fin d) (Fin d) ℂ)

/-- `E[(tr X_t)² tr X_tⁿ] = Σ_{μ,m} c^μ_m(n) ψ_{δ+μ+ne_m}(A)^t` (`Walk.E_sum_psi`) -/
theorem E_master2 (H : Spectral.HarishChandra d) (hd : 2 ≤ d) (hB : IsUnit B.det) (t : ℕ) (n : ℝ) :
    ∫ U, Spectral.specSum id (Walk.X B t U) ^ 2 * Spectral.specSum (fun x => x ^ n) (Walk.X B t U)
        ∂Walk.P t
      = ∑ m, c2 d m n * Spectral.psi (labM2 d m n) (Bᴴ * B) ^ t
        + ∑ m, c11 d m n * Spectral.psi (labM11 d m n) (Bᴴ * B) ^ t := by
  have h : (fun U => Spectral.specSum id (Walk.X B t U) ^ 2
        * Spectral.specSum (fun x => x ^ n) (Walk.X B t U))
      = fun U => ∑ i : Fin d ⊕ Fin d,
          Sum.elim (fun m => c2 d m n) (fun m => c11 d m n) i
            * Spectral.psi (Sum.elim (fun m => labM2 d m n) (fun m => labM11 d m n) i)
              (Walk.X B t U) := by
    funext U
    rw [master2 H hd (Walk.X_posDef B hB t U) n, Fintype.sum_sum_type]
    rfl
  rw [h, Walk.E_sum_psi B hB t, Fintype.sum_sum_type]
  rfl

/-- `∂_n E[(tr X_t)² tr X_tⁿ]|_{n=1} = E[(tr X_t)² tr X_t log X_t]` (template
`Rate.hasDerivAt_E_master1`; the factor `(tr X)² ≤ (d·winHi)²` is bounded) -/
theorem hasDerivAt_E_master2 (hB : IsUnit B.det) (t : ℕ) :
    HasDerivAt
      (fun n : ℝ => ∫ U, Spectral.specSum id (Walk.X B t U) ^ 2
          * Spectral.specSum (fun x => x ^ n) (Walk.X B t U) ∂Walk.P t)
      (∫ U, Spectral.specSum id (Walk.X B t U) ^ 2
          * Spectral.specSum (fun x => x * Real.log x) (Walk.X B t U) ∂Walk.P t) 1 := by
  set R := Walk.winHi B t with hR_def
  have hR0 : 0 ≤ R := by rw [hR_def]; exact pow_nonneg (Walk.frobSq_nonneg B) t
  set s : Set ℝ := Set.Ioo (1 / 2 : ℝ) (3 / 2) with hs_def
  have hs : s ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hW := Walk.X_mem_specIn B hB t
  have hsum : ∀ (U : Fin t → HaarTwirl.UG d) (f : ℝ → ℝ),
      Spectral.specSum f (Walk.X B t U) = ∑ i, f ((hW U).1.eigenvalues i) :=
    fun U f => Spectral.specSum_of_isHermitian (hW U).1
  have hpos : ∀ U i, 0 < (hW U).1.eigenvalues i := fun U i =>
    (Walk.X_posDef B hB t U).eigenvalues_pos i
  have hle : ∀ U i, (hW U).1.eigenvalues i ≤ R := fun U i => (Spectral.eigenvalues_mem (hW U) i).2
  have hidsum : ∀ U : Fin t → HaarTwirl.UG d,
      Spectral.specSum id (Walk.X B t U) = ∑ i, (hW U).1.eigenvalues i := fun U =>
    (hsum U id).trans (by simp)
  have hidbound : ∀ U, |Spectral.specSum id (Walk.X B t U)| ≤ (d : ℝ) * R := by
    intro U
    rw [hidsum U, abs_of_nonneg (Finset.sum_nonneg fun i _ => (hpos U i).le)]
    calc ∑ i, (hW U).1.eigenvalues i ≤ ∑ _i : Fin d, R := Finset.sum_le_sum fun i _ => hle U i
      _ = (d : ℝ) * R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hidsq : ∀ U, |Spectral.specSum id (Walk.X B t U) ^ 2| ≤ ((d : ℝ) * R) ^ 2 := by
    intro U
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hidbound U) 2
  have hid2c : Continuous fun U => Spectral.specSum id (Walk.X B t U) ^ 2 :=
    (Walk.continuous_specSum_X B hB t continuousOn_id).pow 2
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Walk.P t)
    (F := fun n U => Spectral.specSum id (Walk.X B t U) ^ 2
        * Spectral.specSum (fun x => x ^ n) (Walk.X B t U))
    (x₀ := 1)
    (bound := fun _ => ((d : ℝ) * R) ^ 2 * (∑ _i : Fin d, (2 + R ^ (2 : ℝ) * R))) hs
    (Eventually.of_forall fun n =>
      (hid2c.mul (Walk.continuous_specSum_X B hB t (Walk.Moments_cont_rpow n))).aestronglyMeasurable)
    (Walk.integrable_of_continuous_path
      (hid2c.mul (Walk.continuous_specSum_X B hB t (Walk.Moments_cont_rpow 1))))
    (F' := fun n U => Spectral.specSum id (Walk.X B t U) ^ 2
        * Spectral.specSum (fun x => x ^ n * Real.log x) (Walk.X B t U))
    (hid2c.mul (Walk.continuous_specSum_X B hB t (Walk.Moments_cont_rpow_log 1))).aestronglyMeasurable
    (Eventually.of_forall fun U x hx => by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hidsq U) ?_ (abs_nonneg _) (by positivity)
      rw [hsum U]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => HFDischarge.hfd_bound_deriv (hpos U i) (hle U i) hx))
    (integrable_const _)
    (Eventually.of_forall fun U x _ => by
      have hderiv : HasDerivAt (fun n => Spectral.specSum (fun y => y ^ n) (Walk.X B t U))
          (Spectral.specSum (fun y => y ^ x * Real.log y) (Walk.X B t U)) x := by
        simp only [hsum]
        exact HasDerivAt.fun_sum fun i _ =>
          (Real.hasStrictDerivAt_const_rpow (hpos U i) x).hasDerivAt
      simpa using hderiv.const_mul (Spectral.specSum id (Walk.X B t U) ^ 2))
  obtain ⟨-, hderiv⟩ := hmain
  simpa only [Real.rpow_one] using hderiv

/-- `d³ D̂ Z² = (tr X)² · tr X log X` (definitions of `Walk.Dhat`, `Walk.Z`; template `Rate.Dhat_mul_Z`) -/
theorem Dhat_mul_Zsq (t : ℕ) (U : Fin t → HaarTwirl.UG d) :
    (d : ℝ) ^ 3 * (Walk.Dhat B t U * Walk.Z B t U ^ 2)
      = Spectral.specSum id (Walk.X B t U) ^ 2
        * Spectral.specSum (fun x => x * Real.log x) (Walk.X B t U) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    simp [Walk.Dhat, Walk.Z, Spectral.specSum]
  · have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    unfold Walk.Dhat Walk.Z
    field_simp

end process

/-! ## Label identities -/

section labels

variable {k : ℕ}

/-- `δ + (2) + e₁ = δ + (3)` -/
theorem labM2_zero_one : labM2 (k + 1) 0 1 = CChannel.partLabel (k + 1) [3] := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, labM2, lab2, shift,
      CChannel.partLabel, Fin.ext_iff]
  all_goals (try simp only [List.getElem?_cons_zero, Option.getD_some])
  all_goals (try push_cast)
  all_goals ring

/-- `δ + (2) + e₂ = δ + (2,1)` -/
theorem labM2_one_one : labM2 (k + 2) 1 1 = CChannel.partLabel (k + 2) [2, 1] := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, labM2, lab2, shift,
      CChannel.partLabel, Fin.ext_iff]
  all_goals (try simp only [List.getElem?_cons_zero, Option.getD_some])
  all_goals (try push_cast)
  all_goals ring

/-- `δ + (1,1) + e₁ = δ + (2,1)` -/
theorem labM11_zero_one : labM11 (k + 2) 0 1 = CChannel.partLabel (k + 2) [2, 1] := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, labM11, lab11, shift,
      CChannel.partLabel, Fin.ext_iff]
  all_goals (try simp only [List.getElem?_cons_zero, Option.getD_some])
  all_goals (try push_cast)
  all_goals ring

/-- `δ + (1,1) + e₃ = δ + (1³)` -/
theorem labM11_two_one : labM11 (k + 3) 2 1 = CChannel.partLabel (k + 3) [1, 1, 1] := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, labM11, lab11, shift,
      CChannel.partLabel, Fin.ext_iff]
  all_goals (try simp only [List.getElem?_cons_zero, Option.getD_some])
  all_goals (try push_cast)
  all_goals ring

end labels

/-! ## Pivot forms and `n`-derivatives -/

/-- generic `n`-derivative of `ψ_{α + n e_m}(X)` at any `n₀` (dominated differentiation as in
`Walk.hasDerivAt_psi_shift`; all pivots of `V X V†` lie in a compact subset of `(0, ∞)`) -/
theorem hasDerivAt_psi_shift_gen {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (α : Fin d → ℝ)
    (m : Fin d) (n₀ : ℝ) :
    HasDerivAt (fun n => Spectral.psi (shift α n m) X)
      (∫ V, (∏ i, Walk.pivots (HaarTwirl.cj V X) i ^ (shift α n₀ m i - staircase d i))
          * Real.log (Walk.pivots (HaarTwirl.cj V X) m) ∂HaarTwirl.haarU) n₀ := by
  set pp : Fin d → HaarTwirl.UG d → ℝ := fun i V => Walk.pivots (HaarTwirl.cj V X) i with hpp
  have hpc : ∀ i, Continuous (pp i) := fun i => Walk.Moments_continuous_pivot hX i
  have hpos : ∀ i V, 0 < pp i V := fun i V => Walk.pivots_pos (Spectral.psi_cj_posDef hX V) i
  set G : HaarTwirl.UG d → ℝ := fun V => ∏ i, pp i V ^ (α i - staircase d i) with hG
  have hGc : Continuous G := continuous_finsetProd _ fun i _ =>
    (hpc i).rpow_const fun V => Or.inl (hpos i V).ne'
  have hsplit : ∀ (n : ℝ) V,
      ∏ i, pp i V ^ (shift α n m i - staircase d i) = G V * pp m V ^ n := by
    intro n V
    have h : ∀ i, pp i V ^ (shift α n m i - staircase d i)
        = pp i V ^ (α i - staircase d i) * pp i V ^ (if i = m then n else 0) := by
      intro i
      rw [← Real.rpow_add (hpos i V)]
      congr 1
      simp only [shift]
      ring
    rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single m (fun i _ hi => by rw [ite_eq_right hi, Real.rpow_zero]) (by simp),
      ite_eq_left rfl]
  obtain ⟨Vmax, -, hVmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hpc m).continuousOn
  obtain ⟨Vmin, -, hVmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hpc m).continuousOn
  obtain ⟨CG, hCG⟩ := isCompact_univ.exists_bound_of_continuousOn hGc.continuousOn
  set L := |Real.log (pp m Vmin)| + |Real.log (pp m Vmax)| with hL
  have hL0 : 0 ≤ L := by positivity
  have hlog : ∀ V, |Real.log (pp m V)| ≤ L := by
    intro V
    have h1 : Real.log (pp m Vmin) ≤ Real.log (pp m V) :=
      Real.log_le_log (hpos m Vmin) (hVmin (Set.mem_univ V))
    have h2 : Real.log (pp m V) ≤ Real.log (pp m Vmax) :=
      Real.log_le_log (hpos m V) (hVmax (Set.mem_univ V))
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (pp m Vmin)), abs_nonneg (Real.log (pp m Vmax))]
    · linarith [le_abs_self (Real.log (pp m Vmax)), abs_nonneg (Real.log (pp m Vmin))]
  have hCG0 : 0 ≤ CG := (norm_nonneg _).trans (hCG Vmax (Set.mem_univ _))
  set s : Set ℝ := Set.Ioo (n₀ - 1) (n₀ + 1) with hs_def
  have hs : s ∈ 𝓝 n₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hpow : ∀ V, ∀ x ∈ s, pp m V ^ x ≤ Real.exp (L * (|n₀| + 1)) := by
    intro V x hx
    rw [Real.rpow_def_of_pos (hpos m V)]
    apply Real.exp_le_exp.mpr
    have hx' : |x| ≤ |n₀| + 1 := by
      rw [abs_le]
      constructor
      · linarith [hx.1, neg_abs_le n₀]
      · linarith [hx.2, le_abs_self n₀]
    calc Real.log (pp m V) * x ≤ |Real.log (pp m V) * x| := le_abs_self _
      _ = |Real.log (pp m V)| * |x| := abs_mul _ _
      _ ≤ L * (|n₀| + 1) := mul_le_mul (hlog V) hx' (abs_nonneg _) hL0
  have hFc : ∀ n : ℝ, Continuous fun V => G V * pp m V ^ n := fun n =>
    hGc.mul ((hpc m).rpow_const fun V => Or.inl (hpos m V).ne')
  have hF'c : ∀ n : ℝ, Continuous fun V => G V * (pp m V ^ n * Real.log (pp m V)) := fun n =>
    hGc.mul (((hpc m).rpow_const fun V => Or.inl (hpos m V).ne').mul
      ((hpc m).log fun V => (hpos m V).ne'))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := HaarTwirl.haarU)
    (F := fun n V => G V * pp m V ^ n) (x₀ := n₀)
    (bound := fun _ => CG * (Real.exp (L * (|n₀| + 1)) * L)) hs
    (Eventually.of_forall fun n => (hFc n).aestronglyMeasurable)
    (Walk.gs_integrable_of_continuous _ (hFc n₀))
    (F' := fun n V => G V * (pp m V ^ n * Real.log (pp m V))) (hF'c n₀).aestronglyMeasurable
    (Eventually.of_forall fun V x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hpos m V) x)]
      have hGV : |G V| ≤ CG := by simpa [Real.norm_eq_abs] using hCG V (Set.mem_univ V)
      exact mul_le_mul hGV (mul_le_mul (hpow V x hx) (hlog V) (abs_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (Real.rpow_pos_of_pos (hpos m V) x).le (abs_nonneg _)) hCG0)
    (integrable_const _)
    (Eventually.of_forall fun V x _ =>
      (Real.hasStrictDerivAt_const_rpow (hpos m V) x).hasDerivAt.const_mul (G V))
  obtain ⟨-, hderiv⟩ := hmain
  have e : (fun n => Spectral.psi (shift α n m) X)
      = fun n => ∫ V, G V * pp m V ^ n ∂HaarTwirl.haarU := by
    funext n
    rw [Spectral.psi_def]
    exact integral_congr_ae (Eventually.of_forall fun V => hsplit n V)
  rw [e]
  convert hderiv using 1
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show (∏ i, pp i V ^ (shift α n₀ m i - staircase d i)) * Real.log (pp m V) = _
  rw [hsplit]
  ring

section pivot

variable {k : ℕ}

/-- `ψ_{δ+(2)+ne_m}(X) = E_V π₀² π_mⁿ` for `m ≠ 0` -/
theorem psi_labM2_eq (X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (m : Fin (k + 1)) (hm : m ≠ 0)
    (n : ℝ) :
    Spectral.psi (labM2 (k + 1) m n) X
      = ∫ V, Walk.pivots (HaarTwirl.cj V X) 0 ^ 2 * Walk.pivots (HaarTwirl.cj V X) m ^ n
          ∂HaarTwirl.haarU := by
  rw [Spectral.psi_def]
  congr 1
  funext V
  set p : Fin (k + 1) → ℝ := fun i => Walk.pivots (HaarTwirl.cj V X) i with hpdef
  have he : ∀ i, labM2 (k + 1) m n i - staircase (k + 1) i
      = (if (i : ℕ) = 0 then 2 else 0) + (if i = m then n else 0) := by
    intro i
    simp only [labM2, lab2, shift, CChannel.partLabel, m2_getD_two]
    ring
  show ∏ i, p i ^ (labM2 (k + 1) m n i - staircase (k + 1) i) = p 0 ^ 2 * p m ^ n
  rw [m2_prod_subset p _ {0, m} (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hi0 : (i : ℕ) ≠ 0 := fun h => hi.1 (Fin.ext h)
      rw [he, ite_eq_right hi0, ite_eq_right hi.2, add_zero]),
    Finset.prod_pair (Ne.symm hm), he, he]
  simp [Ne.symm hm, hm]

/-- `ψ_{δ+(n+2)e₁}(X) = E_V π₀^{n+2}` -/
theorem psi_labM2_zero_eq (X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (n : ℝ) :
    Spectral.psi (labM2 (k + 1) 0 n) X
      = ∫ V, Walk.pivots (HaarTwirl.cj V X) 0 ^ (n + 2) ∂HaarTwirl.haarU := by
  rw [Spectral.psi_def]
  congr 1
  funext V
  rw [Finset.prod_eq_single (0 : Fin (k + 1))]
  · congr 1
    simp only [labM2, lab2, shift, CChannel.partLabel, m2_getD_two, Fin.val_zero]
    norm_num
    ring
  · intro i _ hi
    have hin : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have he : labM2 (k + 1) 0 n i - staircase (k + 1) i = 0 := by
      simp only [labM2, lab2, shift, CChannel.partLabel, m2_getD_two, ite_eq_right hi, ite_eq_right hin]
      ring
    rw [he, Real.rpow_zero]
  · simp

/-- `ψ_{δ+(1,1)+ne_m}(X) = E_V π₀ π₁ π_mⁿ` for `m ≥ 2` (0-indexed) -/
theorem psi_labM11_eq (X : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (m : Fin (k + 2))
    (hm : 2 ≤ (m : ℕ)) (n : ℝ) :
    Spectral.psi (labM11 (k + 2) m n) X
      = ∫ V, Walk.pivots (HaarTwirl.cj V X) 0 * Walk.pivots (HaarTwirl.cj V X) 1
          * Walk.pivots (HaarTwirl.cj V X) m ^ n ∂HaarTwirl.haarU := by
  rw [Spectral.psi_def]
  congr 1
  funext V
  set p : Fin (k + 2) → ℝ := fun i => Walk.pivots (HaarTwirl.cj V X) i with hpdef
  have hm0 : m ≠ 0 := fun h => by rw [h] at hm; simp at hm
  have hm1 : m ≠ 1 := fun h => by rw [h] at hm; simp at hm
  have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
  have he : ∀ i, labM11 (k + 2) m n i - staircase (k + 2) i
      = (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then 1 else 0) + (if i = m then n else 0) := by
    intro i
    simp only [labM11, lab11, shift, CChannel.partLabel, m2_getD_11]
    ring
  show ∏ i, p i ^ (labM11 (k + 2) m n i - staircase (k + 2) i) = p 0 * p 1 * p m ^ n
  rw [m2_prod_subset p _ {0, 1, m} (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hi0 : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = 1) := by
        rintro (h | h)
        · exact hi.1 (Fin.ext h)
        · exact hi.2.1 (Fin.ext (by simp [h]))
      rw [he, ite_eq_right hi0, ite_eq_right hi.2.2, add_zero])]
  rw [Finset.prod_insert (by simp [h01, Ne.symm hm0]), Finset.prod_pair (Ne.symm hm1), he, he, he]
  have hm0' : (m : ℕ) ≠ 0 := by omega
  have hm1' : (m : ℕ) ≠ 1 := by omega
  simp [Ne.symm hm0, Ne.symm hm1, hm0', hm1']
  ring

/-- `ψ_{δ+(n+1)e₁+e₂}(X) = E_V π₀^{n+1} π₁` -/
theorem psi_labM11_zero_eq (X : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (n : ℝ) :
    Spectral.psi (labM11 (k + 2) 0 n) X
      = ∫ V, Walk.pivots (HaarTwirl.cj V X) 0 ^ (n + 1) * Walk.pivots (HaarTwirl.cj V X) 1
          ∂HaarTwirl.haarU := by
  rw [Spectral.psi_def]
  congr 1
  funext V
  set p : Fin (k + 2) → ℝ := fun i => Walk.pivots (HaarTwirl.cj V X) i with hpdef
  have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
  have he : ∀ i, labM11 (k + 2) 0 n i - staircase (k + 2) i
      = (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then 1 else 0) + (if i = 0 then n else 0) := by
    intro i
    simp only [labM11, lab11, shift, CChannel.partLabel, m2_getD_11]
    ring
  show ∏ i, p i ^ (labM11 (k + 2) 0 n i - staircase (k + 2) i) = p 0 ^ (n + 1) * p 1
  rw [m2_prod_subset p _ {0, 1} (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hi0 : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = 1) := by
        rintro (h | h)
        · exact hi.1 (Fin.ext h)
        · exact hi.2 (Fin.ext (by simp [h]))
      rw [he, ite_eq_right hi0, ite_eq_right hi.1, add_zero]),
    Finset.prod_pair h01, he, he]
  simp [Ne.symm h01]
  exact Or.inl (by rw [add_comm (1 : ℝ) n])

/-- `ψ_{δ+e₁+(n+1)e₂}(X) = E_V π₀ π₁^{n+1}` -/
theorem psi_labM11_one_eq (X : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (n : ℝ) :
    Spectral.psi (labM11 (k + 2) 1 n) X
      = ∫ V, Walk.pivots (HaarTwirl.cj V X) 0 * Walk.pivots (HaarTwirl.cj V X) 1 ^ (n + 1)
          ∂HaarTwirl.haarU := by
  rw [Spectral.psi_def]
  congr 1
  funext V
  set p : Fin (k + 2) → ℝ := fun i => Walk.pivots (HaarTwirl.cj V X) i with hpdef
  have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
  have he : ∀ i, labM11 (k + 2) 1 n i - staircase (k + 2) i
      = (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then 1 else 0) + (if i = 1 then n else 0) := by
    intro i
    simp only [labM11, lab11, shift, CChannel.partLabel, m2_getD_11]
    ring
  show ∏ i, p i ^ (labM11 (k + 2) 1 n i - staircase (k + 2) i) = p 0 * p 1 ^ (n + 1)
  rw [m2_prod_subset p _ {0, 1} (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hi0 : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = 1) := by
        rintro (h | h)
        · exact hi.1 (Fin.ext h)
        · exact hi.2 (Fin.ext (by simp [h]))
      rw [he, ite_eq_right hi0, ite_eq_right hi.2, add_zero]),
    Finset.prod_pair h01, he, he]
  simp [h01]
  exact Or.inl (by rw [add_comm (1 : ℝ) n])

end pivot

end Rate2
