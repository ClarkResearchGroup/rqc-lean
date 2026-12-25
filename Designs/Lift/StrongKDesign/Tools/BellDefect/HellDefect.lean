import StrongKDesign.Tools.BellDefect.CrossTransfer
import RqcLean.Matrix.Factorization
import RqcLean.Entropy.Weighted.Hellinger

/-!
# The Hellinger defect `g_A`

`U_W(x, y) = re tr(W (√x − √y)²)` is `whell` (`RqcLean/Entropy/Weighted/Hellinger.lean`, with the triangle inequality
`whell_triangle` and the comparison `whell_le_wdiv`). In the sector `(r + 1, r' + 1)` the **Hellinger defect** is
`g_A(ρ) = U_{K_A}(ρ, F_A ρ)` (`bellG`), `F_A = latIndepCE A`. For `ρ ≻ 0`:

* **`bellG_nonneg`**: `0 ≤ g_A(ρ)`;
* **`bellG_gateCE_le`**: `g_A(E_e ρ) ≤ g_A(ρ)` for an edge with both endpoints in `A` or both outside `A`
  (`2 ≤ q`);
* **`bellG_regionCE_le`**: `g_A(E_A ρ) ≤ g_A(ρ)`;
* **`bellG_empty`**: `g_∅ = 0`;
* **`whell_bellK_of_fixed`**: `U_{K_A}(X, Y) = u_A U_1(X, Y)` for `X, Y` fixed by `F_A`.

On the way: `bellG_groupTwirl_le` (a group twirl that fixes `K_A` and commutes with `F_A` does not increase `g_A`).
-/

noncomputable section

/-! ## The Hellinger defect -/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q : ℕ}

section HellDefect

variable {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **The Hellinger defect** `g_A(ρ) = re tr(K_A (√ρ − √(F_A ρ))²)`. -/
def bellG (A : Finset (Fin n)) (ρ : LatM) : ℝ :=
  whell (bellK α A) ρ (latIndepCE (r + 1) (r' + 1) α A ρ)

variable {α}

/-- `0 ≤ g_A(ρ)`. -/
theorem bellG_nonneg (hq : 1 ≤ q) (A : Finset (Fin n)) (ρ : LatM) : 0 ≤ bellG α A ρ :=
  whell_nonneg (posSemidef_bellK hq A) _ _

/-- **A group twirl that fixes `K_A` and commutes with `F_A` does not increase `g_A`.** -/
theorem bellG_groupTwirl_le {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (π : G →ₜ* unitaryGroup (PReg n q (r + 1) (r' + 1) × α) ℂ) (hq : 1 ≤ q) {A : Finset (Fin n)}
    (hK : groupTwirl μ π (bellK α A) = bellK α A)
    (hF : ∀ X : LatM, latIndepCE (r + 1) (r' + 1) α A (groupTwirl μ π X) =
      groupTwirl μ π (latIndepCE (r + 1) (r' + 1) α A X))
    {ρ : LatM} (hρ : ρ.PosDef) : bellG α A (groupTwirl μ π ρ) ≤ bellG α A ρ := by
  have hKπ : ∀ g, Commute (bellK α A) (π g : LatM) := fun g => by
    have h := inRepCommutant_groupTwirl μ π (bellK α A) g
    rw [hK] at h
    exact h.symm
  have hE := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  unfold bellG
  rw [hF]
  exact whell_groupTwirl_le μ π (posSemidef_bellK hq A) hKπ hρ (hE.posDef hρ)
    (commute_bellK_of_latIndepCE α hq (hE.idem ρ))

/-- **`g_A(E_e ρ) ≤ g_A(ρ)`** for an edge `e` with both endpoints in `A` or both outside `A`. -/
theorem bellG_gateCE_le (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)}
    (he : (e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∉ A)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellG α A (gateCE (r + 1) (r' + 1) α e ρ) ≤ bellG α A ρ := by
  have hq1 : 1 ≤ q := by omega
  have hK : gateCE (q := q) (r + 1) (r' + 1) α e (bellK α A) = bellK α A := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact gateCE_bellK_of_mem α hq e h1 h2
    · exact gateCE_bellK_of_not_mem α hq1 e h1 h2
  have hF : ∀ X : LatM, latIndepCE (r + 1) (r' + 1) α A (gateCE (r + 1) (r' + 1) α e X) =
      gateCE (r + 1) (r' + 1) α e (latIndepCE (r + 1) (r' + 1) α A X) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfix : ∀ X : LatM, gateCE (r + 1) (r' + 1) α e (latIndepCE (r + 1) (r' + 1) α A X) =
          latIndepCE (r + 1) (r' + 1) α A X := fun X => by
        rw [← regionCE_latIndepCE (q := q) (r + 1) (r' + 1) α A X]
        exact gateCE_regionCE _ _ α e h1 h2 _
      intro X
      rw [hfix, (isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e).comp_eq_of_comp_eq
        (isCondExp_latIndepCE (r + 1) (r' + 1) α A) hfix X]
    · have hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) A := by
        rw [Finset.disjoint_left]
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact h1
        · exact h2
      intro X
      exact (gateCE_latIndepCE_comm _ _ α e hd X).symm
  exact bellG_groupTwirl_le _ _ hq1 hK hF hρ

/-- **`g_A(E_A ρ) ≤ g_A(ρ)`** for the region twirl `E_A = regionCE A`. -/
theorem bellG_regionCE_le (hq : 1 ≤ q) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellG α A (regionCE (r + 1) (r' + 1) α A ρ) ≤ bellG α A ρ := by
  have hfix : ∀ X : LatM, regionCE (r + 1) (r' + 1) α A (latIndepCE (r + 1) (r' + 1) α A X) =
      latIndepCE (r + 1) (r' + 1) α A X := regionCE_latIndepCE (r + 1) (r' + 1) α A
  have hF : ∀ X : LatM, latIndepCE (r + 1) (r' + 1) α A (regionCE (r + 1) (r' + 1) α A X) =
      regionCE (r + 1) (r' + 1) α A (latIndepCE (r + 1) (r' + 1) α A X) := fun X => by
    rw [hfix, (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α A).comp_eq_of_comp_eq
      (isCondExp_latIndepCE (r + 1) (r' + 1) α A) hfix X]
  exact bellG_groupTwirl_le _ _ hq (regionCE_bellK α hq A) hF hρ

/-- **`g_∅ = 0`.** -/
theorem bellG_empty (ρ : LatM) : bellG α (∅ : Finset (Fin n)) ρ = 0 := by
  unfold bellG
  rw [latIndepCE_empty]
  simp [whell]

/-- For `X, Y` fixed by `F_A`: `U_{K_A}(X, Y) = u_A U_1(X, Y)`. -/
theorem whell_bellK_of_fixed (hq : 1 ≤ q) {A : Finset (Fin n)} {X Y : LatM}
    (hX : latIndepCE (r + 1) (r' + 1) α A X = X) (hY : latIndepCE (r + 1) (r' + 1) α A Y = Y) :
    whell (bellK α A) X Y = bellU q A * whell 1 X Y := by
  have hE := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  set D := msqrt X - msqrt Y with hDdef
  have hD : latIndepCE (r + 1) (r' + 1) α A D = D := by
    rw [hDdef, map_sub]
    exact congrArg₂ (· - ·) (hE.cfc_mem_fixed hX Real.sqrt) (hE.cfc_mem_fixed hY Real.sqrt)
  have hD2 : latIndepCE (r + 1) (r' + 1) α A (D ^ 2) = D ^ 2 := by
    have h := hE.mul_left D D
    rw [hD] at h
    rw [sq]
    exact h
  have e : (bellK α A * D ^ 2).trace = (bellU q A : ℂ) * (1 * D ^ 2).trace := by
    conv_lhs => rw [← hD2]
    rw [← hE.trace_mul, latIndepCE_bellK α hq A, smul_mul_assoc, trace_smul, smul_eq_mul]
  unfold whell
  rw [e, Complex.re_ofReal_mul]

end HellDefect

end StrongKDesign

end
