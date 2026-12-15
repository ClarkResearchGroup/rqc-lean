import StrongKDesign.Tools.BellDefect.Optimizer
import StrongKDesign.Tools.BellDefect.HellDefect

/-!
# Convexity of the Bell-weighted defects over finite weighted sums

Sector `(r + 1, r' + 1)`, a set `A`, `h_A = bellH α R A`, `g_A = bellG α A`. For weights `c_i ≥ 0` with
`Σ c_i = 1` (zero weights allowed) and positive definite `ρ_i`:

## Main results

* `posDef_sum_smul_one`: `Σ c_i ρ_i ≻ 0`;
* `bellH_sum_smul_le`: `h_A(Σ c_i ρ_i) ≤ Σ c_i h_A(ρ_i)` (`1 ≤ q`, `0 ≤ R`);
* `bellG_sum_smul_le`: `g_A(Σ c_i ρ_i) ≤ Σ c_i g_A(ρ_i)` (`1 ≤ q`);
* `bellHG_sum_smul_le`: the same for `𝔥_A = h_A + b g_A` (`bellHG`) with `b ≥ 0`.

The proof for `h_A` tests the infimum with `Σ c_i ω_i`, `ω_i = bellOm α R A ρ_i` the optimizer of `h_A(ρ_i)`
(`bellH_eq_bellV_bellOm`), and uses joint convexity of the weighted divergence (`wdiv_sum_smul_le`). The proof
for `g_A` uses linearity of `F_A` and joint convexity of the weighted Hellinger distance (`whell_sum_smul_le`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

/-- A finite convex combination of positive definite matrices (zero weights allowed) is positive definite. -/
theorem posDef_sum_smul_one {ι : Type*} [Fintype ι] {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    (xs : κ → Matrix ι ι ℂ) (hc : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1)
    (hx : ∀ i ∈ s, (xs i).PosDef) : (∑ i ∈ s, c i • xs i).PosDef := by
  classical
  obtain ⟨i0, hi0, hci0⟩ : ∃ i ∈ s, c i ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hc1
    exact zero_ne_one hc1
  have hpos : 0 < c i0 := lt_of_le_of_ne (hc i0 hi0) (Ne.symm hci0)
  rw [← Finset.add_sum_erase s _ hi0]
  exact ((hx i0 hi0).smul hpos).add_posSemidef
    (posSemidef_sum_smul _ _ _ (fun i hi => hc i (Finset.mem_of_mem_erase hi))
      (fun i hi => (hx i (Finset.mem_of_mem_erase hi)).posSemidef))

section Convex

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

variable (α) in
/-- `𝔥_A(ρ) = h_A(ρ) + b g_A(ρ)`. -/
def bellHG (R b : ℝ) (A : Finset (Fin n)) (ρ : LatM) : ℝ :=
  bellH α R A ρ + b * bellG α A ρ

/-- **(a) Convexity of `h_A`** over a finite weighted sum. -/
theorem bellH_sum_smul_le (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {κ : Type*}
    (s : Finset κ) (c : κ → ℝ) (ρs : κ → LatM) (hc : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1)
    (hρ : ∀ i ∈ s, (ρs i).PosDef) :
    bellH α R A (∑ i ∈ s, c i • ρs i) ≤ ∑ i ∈ s, c i * bellH α R A (ρs i) := by
  have hadm : (∑ i ∈ s, c i • bellOm α R A (ρs i)) ∈ bellAdm α A := by
    refine ⟨posDef_sum_smul_one s c _ hc hc1 fun i hi => posDef_bellOm hq hR A (hρ i hi), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smul_of_tower, latIndepCE_bellOm]
  calc bellH α R A (∑ i ∈ s, c i • ρs i)
      ≤ bellV α R A (∑ i ∈ s, c i • ρs i) (∑ i ∈ s, c i • bellOm α R A (ρs i)) :=
        bellH_le hq hR (posDef_sum_smul_one s c ρs hc hc1 hρ) hadm
    _ ≤ ∑ i ∈ s, c i * bellV α R A (ρs i) (bellOm α R A (ρs i)) :=
        wdiv_sum_smul_le s c ρs (fun i => bellOm α R A (ρs i)) (posSemidef_bellW hq hR A) hc hc1 hρ
          (fun i hi => posDef_bellOm hq hR A (hρ i hi))
          (fun i hi => commute_bellW_of_mem_bellAdm hq R (mem_bellAdm_bellOm hq hR A (hρ i hi)))
    _ = ∑ i ∈ s, c i * bellH α R A (ρs i) :=
        Finset.sum_congr rfl fun i hi => by rw [bellH_eq_bellV_bellOm hq hR A (hρ i hi)]

/-- **(a) Convexity of `g_A`** over a finite weighted sum. -/
theorem bellG_sum_smul_le (hq : 1 ≤ q) (A : Finset (Fin n)) {κ : Type*}
    (s : Finset κ) (c : κ → ℝ) (ρs : κ → LatM) (hc : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1)
    (hρ : ∀ i ∈ s, (ρs i).PosDef) :
    bellG α A (∑ i ∈ s, c i • ρs i) ≤ ∑ i ∈ s, c i * bellG α A (ρs i) := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have e : latIndepCE (r + 1) (r' + 1) α A (∑ i ∈ s, c i • ρs i) =
      ∑ i ∈ s, c i • latIndepCE (r + 1) (r' + 1) α A (ρs i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.map_smul_of_tower _ _ _
  unfold bellG
  rw [e]
  exact whell_sum_smul_le s c ρs _ (posSemidef_bellK hq A) hc hc1 hρ (fun i hi => hF.posDef (hρ i hi))
    (fun i _ => commute_bellK_of_latIndepCE α hq (hF.idem _))

/-- **(a) Convexity of `𝔥_A = h_A + b g_A`** over a finite weighted sum, `b ≥ 0`. -/
theorem bellHG_sum_smul_le (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {b : ℝ} (hb : 0 ≤ b)
    {κ : Type*} (s : Finset κ) (c : κ → ℝ) (ρs : κ → LatM) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hc1 : ∑ i ∈ s, c i = 1) (hρ : ∀ i ∈ s, (ρs i).PosDef) :
    bellHG α R b A (∑ i ∈ s, c i • ρs i) ≤ ∑ i ∈ s, c i * bellHG α R b A (ρs i) := by
  have h1 := bellH_sum_smul_le hq hR A s c ρs hc hc1 hρ
  have h2 := mul_le_mul_of_nonneg_left (bellG_sum_smul_le hq A s c ρs hc hc1 hρ) hb
  unfold bellHG
  calc bellH α R A (∑ i ∈ s, c i • ρs i) + b * bellG α A (∑ i ∈ s, c i • ρs i)
      ≤ ∑ i ∈ s, c i * bellH α R A (ρs i) + b * ∑ i ∈ s, c i * bellG α A (ρs i) := add_le_add h1 h2
    _ = ∑ i ∈ s, c i * (bellH α R A (ρs i) + b * bellG α A (ρs i)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

end Convex

end StrongKDesign

end
