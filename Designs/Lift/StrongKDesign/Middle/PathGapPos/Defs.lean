import StrongKDesign.Middle.PathGapSanity
import StrongKDesign.Middle.LawCERegion

/-!
# Region twirls on `r` copies of the path register

Shared definitions for the proof that `pathGap q k > 0` (plan: `Notes/plans/PATHGAP_POS_INTERFACE.md`). All
operators act on `r` copies of the register of `n` sites, `Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ`.

* `regTwirlR q r S`: the twirl over `u^{⊗r}`, `u` a Haar unitary on the sites of `S` (identity elsewhere). It is a
  conditional expectation (`isCondExp_regTwirlR`).
* `edgeTwirlR_eq_regTwirlR`, `globalTwirlR_eq_regTwirlR_univ`: the two twirls of `PathGapGe` are region twirls.
* `pathIco n a c`: the sites `a ≤ i < c` of the path on `n` sites.
* `PathGapAt q r b Δ`: the inequality of `PathGapGe` for one order `r` and one length `b`;
  `pathGapGe_iff_pathGapAt`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsRe)

variable {n : ℕ}

/-- The twirl `X ↦ ∫ u_S^{⊗r} X (u_S^{⊗r})† du` over a Haar unitary `u` on the sites of `S`. -/
def regTwirlR (q r : ℕ) (S : Finset (Fin n)) : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ →ₗ[ℂ]
    Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ :=
  Rqc.groupTwirl (haar (↥S → Fin q)) ((rCopyRep r (Reg n q)).comp (regionRep S))

theorem isCondExp_regTwirlR (q r : ℕ) (S : Finset (Fin n)) : Rqc.IsCondExp (regTwirlR q r S) :=
  Rqc.isCondExp_groupTwirl _ _

/-- The representation of `regTwirlR` is `u ↦ (embedRegion S u)^{⊗r}`. -/
theorem coe_rCopyRep_comp_regionRep {q : ℕ} (r : ℕ) (S : Finset (Fin n)) (u : UG (↥S → Fin q)) :
    ((rCopyRep r (Reg n q)).comp (regionRep S) u : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) =
      rCopy r (embedRegion S (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)) := rfl

/-- A gate on `e ⊆ B`, on `r` copies, as a value of the representation behind `regTwirlR q r B`. -/
theorem rCopyRep_gateRep_eq {q : ℕ} (r : ℕ) {B : Finset (Fin n)} (e : Edge n) (h₁ : e.1.1 ∈ B) (h₂ : e.1.2 ∈ B)
    (u : UG (Fin q × Fin q)) : (rCopyRep r (Reg n q)).comp (gateRep e) u =
      (rCopyRep r (Reg n q)).comp (regionRep B) (gateLocalU e h₁ h₂ u) :=
  congrArg (rCopyRep r (Reg n q)) (regionRep_gateLocalU e h₁ h₂ u).symm

/-- A pair of values as a configuration of the two endpoints of `e`. -/
def edgeConf (q : ℕ) (e : Edge n) : (Fin q × Fin q) ≃ (↥({e.1.1, e.1.2} : Finset (Fin n)) → Fin q) where
  toFun p i := if i.1 = e.1.1 then p.1 else p.2
  invFun x := (x ⟨e.1.1, by simp⟩, x ⟨e.1.2, by simp⟩)
  left_inv p := by simp [e.2.symm]
  right_inv x := by
    funext ⟨i, hi⟩
    rcases Finset.mem_insert.1 hi with h | h
    · subst h; simp
    · have h' := Finset.mem_singleton.1 h
      subst h'; simp [e.2.symm]

/-- Every operator on the two endpoints of `e` is a gate on `e`. -/
theorem gateLocal_edgeConf {q : ℕ} (e : Edge n) (h₁ : e.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin n)))
    (h₂ : e.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin n)))
    (v : Matrix (↥({e.1.1, e.1.2} : Finset (Fin n)) → Fin q) (↥({e.1.1, e.1.2} : Finset (Fin n)) → Fin q) ℂ) :
    gateLocal e h₁ h₂ (Matrix.reindex (edgeConf q e).symm (edgeConf q e).symm v) = v := by
  ext a b
  have hab : ∀ k : ↥({e.1.1, e.1.2} : Finset (Fin n)), (k : Fin n) ≠ e.1.1 → (k : Fin n) ≠ e.1.2 →
      a k = b k := fun k h h' => by
    have := k.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  refine (ite_eq_left hab).trans ?_
  exact congrArg₂ v ((edgeConf q e).apply_symm_apply a) ((edgeConf q e).apply_symm_apply b)

/-- The edge twirl is the region twirl of the two endpoints. -/
theorem edgeTwirlR_eq_regTwirlR (q r : ℕ) (e : Edge n) (X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) :
    edgeTwirlR q r e X = regTwirlR q r {e.1.1, e.1.2} X := by
  have h₁ : e.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := by simp
  have h₂ : e.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := by simp
  rw [edgeTwirlR_eq_groupTwirl]
  refine Rqc.groupTwirl_eq_of_range (haar (Fin q × Fin q)) (haar _) (fun u => ?_) (fun v => ?_) X
  · exact ⟨gateLocalU e h₁ h₂ u, congrArg Subtype.val (rCopyRep_gateRep_eq r e h₁ h₂ u)⟩
  · have hw : ∃ w : UG (Fin q × Fin q), gateLocalU e h₁ h₂ w = v := by
      refine ⟨⟨_, Rqc.reindex_mem_unitary (edgeConf q e).symm v.2⟩, Subtype.ext ?_⟩
      exact gateLocal_edgeConf e h₁ h₂ _
    obtain ⟨w, hw⟩ := hw
    exact ⟨w, by rw [rCopyRep_gateRep_eq r e h₁ h₂ w, hw]⟩

/-- The global twirl is the region twirl of all sites. -/
theorem globalTwirlR_eq_regTwirlR_univ (q r : ℕ) (X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) :
    globalTwirlR q r n X = regTwirlR q r Finset.univ X := by
  let ψ : Reg n q ≃ (↥(Finset.univ : Finset (Fin n)) → Fin q) :=
    { toFun := restrictB Finset.univ
      invFun := fun a k => a ⟨k, Finset.mem_univ k⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [globalTwirlR_eq_groupTwirl]
  refine Rqc.groupTwirl_eq_of_range (haar (Reg n q)) (haar _) (fun U => ?_) (fun u => ⟨regionRep Finset.univ u, rfl⟩) X
  refine ⟨⟨Matrix.reindex ψ ψ (U : Matrix (Reg n q) (Reg n q) ℂ), Rqc.reindex_mem_unitary ψ U.2⟩, ?_⟩
  rw [coe_rCopyRep_comp_regionRep]
  refine congrArg (rCopy r) ?_
  ext x y
  have h : AgreeOff Finset.univ x y := fun k hk => absurd (Finset.mem_univ k) hk
  simp only [embedRegion, Matrix.of_apply]
  rw [ite_eq_left h]
  rfl

/-- The sites `a ≤ i < c` of the path on `n` sites. -/
def pathIco (n a c : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => a ≤ i.1 ∧ i.1 < c

@[simp] theorem mem_pathIco {a c : ℕ} {i : Fin n} : i ∈ pathIco n a c ↔ a ≤ i.1 ∧ i.1 < c := by
  simp [pathIco]

/-- The path inequality `Δ (id − E_{[b]}) ≤ ∑_i (id − E_{i,i+1})` for one order `r` and one length `b`. -/
def PathGapAt (q r b : ℕ) (Δ : ℝ) : Prop :=
  ∀ X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ,
    Δ * hsRe X (X - globalTwirlR q r b X) ≤ ∑ i : Fin (b - 1), hsRe X (X - edgeTwirlR q r (pathEdge b i) X)

theorem pathGapGe_iff_pathGapAt (q k : ℕ) (Δ : ℝ) :
    PathGapGe q k Δ ↔ ∀ r, 1 ≤ r → r ≤ k → ∀ b, 2 ≤ b → PathGapAt q r b Δ := Iff.rfl

end StrongKDesign

end
