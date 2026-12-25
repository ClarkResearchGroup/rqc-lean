import StrongKDesign.Tools.BellDefect.LocalCompare

/-!
# The independent twirl on a connected set of edges

`Γ` is a connected set of edges with vertex set `U` (`ConnOn Γ U`), and `F_S = latIndepCE S` for `S ⊆ U`. The sites of
`U` are listed so that consecutive sites are joined by short paths in `Γ` (`SubVPath`,
`StrongKDesign/Tools/BellDefect/SubListing.lean`). The intervals of the listing are
glued by the averaged bisection `Drel_latIndepCE_prefix_le_pf`, so the constant does not depend on `|U|`.

## Main results

* `Drel_latIndepCE_le_connOn`: for `p, p' ≥ 1`, `D(ρ‖F_S ρ) ≤ lcF q k Δ · Σ_{z ∈ Γ} edgeDF z`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ}

section LC

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

variable {Γ : Finset (Sym2 (Fin n))} {U : Finset (Fin n)}

/-- **Local comparison, independent twirl, with a constant independent of the size of `U`.** For a nonempty
connected edge set `Γ` with vertex set `U`, `S ⊆ U`, `p, p' ≥ 1`, `p + p' ≤ k` and `PathGapGe q k Δ`:
`D(ρ‖F_S ρ) ≤ lcF q k Δ · Σ_{z ∈ Γ} D(ρ‖F_z ρ)`. -/
theorem Drel_latIndepCE_le_connOn (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hp : 1 ≤ p)
    (hp' : 1 ≤ p') (hpk : p + p' ≤ k) (hU : ConnOn Γ U) (hΓ : Γ.Nonempty) {S : Finset (Fin n)} (hS : S ⊆ U)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α S ρ) ≤ lcF q k Δ * ∑ z ∈ Γ, edgeDF p p' α ρ z := by
  have h2 := connOn_two_le_card hU hΓ
  obtain ⟨P⟩ := subVPath_exists hU h2
  have hq1 : 1 ≤ q := by omega
  refine (Drel_latIndepCE_mono p p' α hq1 hS hρ htr).trans ?_
  rw [← P.sites]
  have hd := segSum_nonneg P (edgeDF_nonneg p p' α hρ htr)
  have hpf := Drel_latIndepCE_prefix_le_pf p p' α hq hpk P.v h2 (card_le_of_finset U)
    (lcE_nonneg hq1 k hΔ (32 * pfW q k)) hd hρ htr
    (fun a c hac hc hM => Drel_latIndepCE_pathSitesV_le p p' α hq1 hΔ hgap hp hp' hpk P hac hc hM hρ htr)
  rw [← Finset.range_eq_Ico] at hpf
  have hsum := sum_segSum_le P (edgeDF_nonneg p p' α hρ htr)
  have hK : 0 ≤ lcE q k Δ (32 * pfW q k) * pfGamma :=
    mul_nonneg (lcE_nonneg hq1 k hΔ _) (Real.exp_pos _).le
  calc _ ≤ _ := hpf
    _ ≤ lcE q k Δ (32 * pfW q k) * pfGamma * (2 * ∑ z ∈ Γ, edgeDF p p' α ρ z) :=
        mul_le_mul_of_nonneg_left hsum hK
    _ = lcF q k Δ * ∑ z ∈ Γ, edgeDF p p' α ρ z := by unfold lcF; ring

end LC

end StrongKDesign

end
