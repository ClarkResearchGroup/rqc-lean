import Misc.Designs.Sharpenings.MatchingStrongAdditive.Rounds
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Merging

/-!
# Independent one-site twirls

`siteTwAll` applies an independent Haar average on every site. It commutes with the average over every circuit, the Haar average
over the whole register absorbs it, and the partial transpose carries it to the one-site twirls of `partCE`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux

variable {n q : ℕ} (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α]

/-- The twirl of a region, entry by entry. -/
theorem regionCE_entry (B : Finset (Fin n)) (Z : SecOp n q p p' α) (x y : PReg n q p p' × α) :
    regionCE p p' α B Z x y = ∫ u : UG (↥B → Fin q),
      ((parRep p p' (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ)) * Z *
        (parRep p p' (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ))ᴴ) x y
          ∂haar (↥B → Fin q) := rfl

theorem pT_regionCE (B : Finset (Fin n)) (X : SecOp n q p p' α) :
    pT (regionCE p p' α B X) = regionCE (p + p') 0 α B (pT X) := by
  ext x y
  rw [pT_apply, regionCE_entry, regionCE_entry]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact congrFun (congrFun (pT_conj (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) X) x) y

/-- **Independent one-site twirls** on all sites. -/
def siteTwAll : SecOp n q p p' α →ₗ[ℂ] SecOp n q p p' α := ceComp (regionCE p p' α) (singlesP n)

variable {p p' α}

theorem pT_ceComp (P : List (Finset (Fin n))) (X : SecOp n q p p' α) :
    pT (ceComp (regionCE p p' α) P X) = partCE (p + p') α P (pT X) := by
  induction P generalizing X with
  | nil => rfl
  | cons A P ih =>
    show pT (ceComp (regionCE p p' α) P (regionCE p p' α A X)) = partCE (p + p') α P (regionCE (p + p') 0 α A (pT X))
    rw [ih, pT_regionCE]

theorem pT_siteTwAll (X : SecOp n q p p' α) : pT (siteTwAll p p' α X) = partCE (p + p') α (singlesP n) (pT X) :=
  pT_ceComp _ X

theorem pT_inj {X Y : SecOp n q p p' α} (h : pT X = pT Y) : X = Y := by
  have h1 : hsN (X - Y) = 0 := by
    rw [← hsN_pT, map_sub, h, sub_self]
    simp [hsN]
  have h2 := h1
  rw [hsN_eq_sum] at h2
  refine sub_eq_zero.1 (Matrix.ext fun a b => ?_)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 h2 b
    (Finset.mem_univ b)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h3 a (Finset.mem_univ a)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

/-- The one-site twirls commute with the average over a circuit. -/
theorem siteTwAll_run (𝒞 : Circuit n) (T : ℕ) (X : SecOp n q p p' α) :
    siteTwAll p p' α (𝒞.run q p p' α T X) = 𝒞.run q p p' α T (siteTwAll p p' α X) := by
  refine pT_inj ?_
  unfold Circuit.run
  rw [pT_siteTwAll, SiteLaw.pT_ch, SiteLaw.pT_ch, pT_siteTwAll]
  exact 𝒞.partCE_singlesP_run (p + p') α T (pT X)

theorem siteTwAll_haarCE (X : SecOp n q p p' α) : siteTwAll p p' α (haarCE p p' α X) = haarCE p p' α X := by
  have h : ∀ P : List (Finset (Fin n)), ceComp (regionCE p p' α) P (haarCE p p' α X) = haarCE p p' α X := by
    intro P
    induction P with
    | nil => rfl
    | cons A P ih =>
      show ceComp (regionCE p p' α) P (regionCE p p' α A (haarCE p p' α X)) = _
      rw [regionCE_haarCE, ih]
  exact h _

theorem haarCE_siteTwAll (X : SecOp n q p p' α) : haarCE p p' α (siteTwAll p p' α X) = haarCE p p' α X := by
  have h : ∀ (P : List (Finset (Fin n))) (Y : SecOp n q p p' α),
      haarCE p p' α (ceComp (regionCE p p' α) P Y) = haarCE p p' α Y := by
    intro P
    induction P with
    | nil => exact fun _ => rfl
    | cons A P ih =>
      intro Y
      show haarCE p p' α (ceComp (regionCE p p' α) P (regionCE p p' α A Y)) = _
      rw [ih, haarCE_regionCE]
  exact h _ X

theorem posSemidef_siteTwAll {X : SecOp n q p p' α} (hX : X.PosSemidef) : (siteTwAll p p' α X).PosSemidef := by
  have h : ∀ (P : List (Finset (Fin n))) (Y : SecOp n q p p' α), Y.PosSemidef →
      (ceComp (regionCE p p' α) P Y).PosSemidef := by
    intro P
    induction P with
    | nil => exact fun _ h => h
    | cons A P ih => exact fun Y hY => ih _ ((isCondExp_regionCE p p' α A).posSemidef _ hY)
  exact h _ X hX

theorem trace_siteTwAll (X : SecOp n q p p' α) : (siteTwAll p p' α X).trace = X.trace := by
  have h : ∀ (P : List (Finset (Fin n))) (Y : SecOp n q p p' α), (ceComp (regionCE p p' α) P Y).trace = Y.trace := by
    intro P
    induction P with
    | nil => exact fun _ => rfl
    | cons A P ih => exact fun Y => (ih _).trans ((isCondExp_regionCE p p' α A).trace Y)
  exact h _ X

theorem traceNorm_siteTwAll_le {X : SecOp n q p p' α} (hX : X.IsHermitian) :
    ApproxDesign.traceNorm (siteTwAll p p' α X) ≤ ApproxDesign.traceNorm X :=
  traceNorm_map_le (siteTwAll p p' α) (fun _ hY => posSemidef_siteTwAll hY)
    (fun Y => congrArg Complex.re (trace_siteTwAll Y)) hX

theorem conjTranspose_siteTwAll (X : SecOp n q p p' α) : (siteTwAll p p' α X)ᴴ = siteTwAll p p' α Xᴴ := by
  have h : ∀ (P : List (Finset (Fin n))) (Y : SecOp n q p p' α),
      (ceComp (regionCE p p' α) P Y)ᴴ = ceComp (regionCE p p' α) P Yᴴ := by
    intro P
    induction P with
    | nil => exact fun _ => rfl
    | cons A P ih =>
      intro Y
      show (ceComp (regionCE p p' α) P (regionCE p p' α A Y))ᴴ = ceComp (regionCE p p' α) P (regionCE p p' α A Yᴴ)
      rw [ih, (isCondExp_regionCE p p' α A).map_conjTranspose]
  exact h _ X

/-- Operators on the reference pass through the one-site twirls. -/
theorem siteTwAll_ref (g g' : Matrix α α ℂ) (X : SecOp n q p p' α) :
    siteTwAll p p' α (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * X *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g')) =
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * siteTwAll p p' α X *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g') := by
  have hfix : ∀ (A : Finset (Fin n)) (g : Matrix α α ℂ), regionCE p p' α A
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) = (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g := by
    intro A g
    have h := regionCE_haarCE p p' α A ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g)
    rwa [haarCE_ref] at h
  have h : ∀ (P : List (Finset (Fin n))) (Y : SecOp n q p p' α), ceComp (regionCE p p' α) P
      (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * Y *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g')) =
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * ceComp (regionCE p p' α) P Y *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g') := by
    intro P
    induction P with
    | nil => exact fun _ => rfl
    | cons A P ih =>
      intro Y
      show ceComp (regionCE p p' α) P (regionCE p p' α A _) = _ * ceComp (regionCE p p' α) P (regionCE p p' α A Y) * _
      rw [(isCondExp_regionCE p p' α A).map_mul_mul_of_fixed (hfix A g) (hfix A g'), ih]
  exact h _ X

/-- **The circuit touches every site**: the one-site twirls change the output by at most `ε` in trace norm. -/
def Circuit.Covers (𝒞 : Circuit n) (q T : ℕ) (ε : ℝ) : Prop :=
  ∀ (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (X : SecOp n q p p' α), X.PosSemidef →
    ApproxDesign.traceNorm (𝒞.run q p p' α T X - siteTwAll p p' α (𝒞.run q p p' α T X)) ≤ ε * X.trace.re

end StrongKDesign.UnifAdd

end
