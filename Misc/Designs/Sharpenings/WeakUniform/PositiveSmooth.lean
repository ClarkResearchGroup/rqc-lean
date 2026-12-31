import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Decay
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SmoothState
import RqcLean.Channel.HSToRelativeError

/-!
# Positive operators become smooth

If `a` steps bring the squared norm of every positive operator `Y` below `Λ` times that of `1 ⊗ Y_R / D`, where `Y_R` is the
reduced operator on the reference, then after `2 a` steps `Y ≤ Λ (1 ⊗ Y_R) / D` in the order of positive matrices. This is
`relSandwich_of_hsN` with the full depolarization in the place of the Haar average.

## Main results

* `depol_univ_eq_mixRef`: the full depolarization of `Y` is `1 ⊗ Y_R / D`;
* `hsN_mixRef_le_hsN_haarCE`, `hsN_haarCE_le_hsN_mixRef`: the Haar average of a positive operator and `1 ⊗ Y_R / D`;
* `Circuit.smooth_of_hsN`: positive operators become smooth.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux MatchAdd.RelaxAux

variable {n q : ℕ}

/-- The number of configurations of the copies. -/
theorem card_PReg_zero (n q t : ℕ) : (Fintype.card (PReg n q t 0) : ℂ) = (q : ℂ) ^ (n * t) := by
  have h := natCast_card_PReg n q t 0
  have h1 : Fintype.card (PReg n q t 0) = q ^ ((t + 0) * n) := by exact_mod_cast h
  rw [h1, Nat.cast_pow, Nat.add_zero, Nat.mul_comm t n]

/-- **The full depolarization** of `Y` is `1 ⊗ Y_R / D`. -/
theorem depol_univ_eq_mixRef {t : ℕ} {α : Type} (Y : SecOp n q t 0 α) :
    depol Finset.univ Y = mixRef n q t 0 (traceOut Y) := by
  have hcell : ∀ (c : Fin t) (i : Fin n), (c, i) ∈ (Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin n)) :=
    fun c i => mem_rows.2 (Finset.mem_univ i)
  have hput : ∀ (z : Fin t → Reg n q) (x : PReg n q t 0 × α),
      putCells ((Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin n))) z x = ((z, x.1.2), x.2) := fun z x =>
    cfg_ext (fun c i => putCells_mem z x (hcell c i)) rfl
  have hsum : ∀ (a b : α) (u v : Fin 0 → Reg n q),
      ∑ z : Fin t → Reg n q, Y ((z, u), a) ((z, v), b) = traceOut Y a b := by
    intro a b u v
    have huv : v = u := Subsingleton.elim v u
    show ∑ z : Fin t → Reg n q, Y ((z, u), a) ((z, v), b) = ∑ p : PReg n q t 0, Y (p, a) (p, b)
    rw [huv, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun z _ =>
      (Fintype.sum_subsingleton (fun w : Fin 0 → Reg n q => Y ((z, w), a) ((z, w), b)) u).symm
  ext x y
  obtain ⟨⟨x1, x0⟩, a⟩ := x
  obtain ⟨⟨y1, y0⟩, b⟩ := y
  have hR : mixRef n q t 0 (traceOut Y) ((x1, x0), a) ((y1, y0), b) = (Fintype.card (PReg n q t 0) : ℂ)⁻¹ *
      ((1 : Matrix (PReg n q t 0) (PReg n q t 0) ℂ) (x1, x0) (y1, y0) * traceOut Y a b) := rfl
  show depolC ((Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin n))) Y ((x1, x0), a) ((y1, y0), b) = _
  rw [hR, card_PReg_zero]
  by_cases h : AgreeCells ((Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin n))) ((x1, x0), a) ((y1, y0), b)
  · have e1 : x1 = y1 := funext fun c => funext fun i => agreeCells_iff.1 h c i (hcell c i)
    have e0 : x0 = y0 := Subsingleton.elim x0 y0
    have hone : (1 : Matrix (PReg n q t 0) (PReg n q t 0) ℂ) (x1, x0) (y1, y0) = 1 := by
      rw [e1, e0, Matrix.one_apply_eq]
    rw [depolC_of_agree Y h, hone, one_mul]
    refine congrArg (fun s : ℂ => ((q : ℂ) ^ (n * t))⁻¹ * s) (Eq.trans ?_ (hsum a b x0 y0))
    exact Finset.sum_congr rfl fun z _ =>
      congrArg₂ (fun u v => Y u v) (hput z ((x1, x0), a)) (hput z ((y1, y0), b))
  · have hzero : (1 : Matrix (PReg n q t 0) (PReg n q t 0) ℂ) (x1, x0) (y1, y0) = 0 := by
      refine Matrix.one_apply_ne fun e => h (agreeCells_iff.2 fun c i _ => ?_)
      exact congrFun (congrFun (congrArg Prod.fst e) c) i
    rw [depolC_of_not Y h, hzero, zero_mul, mul_zero]

/-- The Haar average of a positive operator, if every permutation of the copies is through. -/
theorem hsN_haarCE_le_of_through (hq : 2 ≤ q) {p p' : ℕ} (hn : 2 * (p + p') ^ 2 ≤ n) {α : Type} [Fintype α]
    [DecidableEq α] (hthr : ∀ π : Equiv.Perm (Fin (p + p')), IsThrough p p' π) {Y : SecOp n q p p' α}
    (hY : Y.PosSemidef) :
    hsN (haarCE p p' α Y) ≤ 2 * (p + p').factorial * refNorm (pT Y) ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have hcomp : ∀ π : Equiv.Perm (Fin (p + p')), compNorm π ∅ (pT Y) ^ 2 ≤ refNorm (pT Y) ^ 2 := fun π =>
    pow_le_pow_left₀ (compNorm_nonneg π ∅ _) (compNorm_pT_le_refNorm hq1 (hthr π) hY) 2
  have hreg := hsN_regionCE_le (n := n) hq (p + p') (α := α) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hn) (pT Y)
  rw [← haarCE_eq_regionCE_univ, ← pT_haarCE, hsN_pT, Finset.compl_univ, Finset.powerset_empty] at hreg
  refine hreg.trans ?_
  simp only [Finset.sum_singleton]
  have hs := Finset.sum_le_sum fun π (_ : π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p + p'))))) => hcomp π
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

/-- The squared norm of `1 ⊗ Y_R / D` is at most that of the Haar average. -/
theorem hsN_mixRef_le_hsN_haarCE (hq : 1 ≤ q) {t : ℕ} (α : Type) [Fintype α] [DecidableEq α] (Y : SecOp n q t 0 α) :
    hsN (mixRef n q t 0 (traceOut Y)) ≤ hsN (haarCE t 0 α Y) := by
  rw [← depol_univ_eq_mixRef Y]
  exact hsN_depol_univ_le hq Y

/-- For a positive operator and `n ≥ 2 t²` the squared norm of the Haar average is at most `2 t!` times that of
`1 ⊗ Y_R / D`. -/
theorem hsN_haarCE_le_hsN_mixRef (hq : 2 ≤ q) {t : ℕ} (hn : 2 * t ^ 2 ≤ n) (α : Type) [Fintype α] [DecidableEq α]
    {Y : SecOp n q t 0 α} (hY : Y.PosSemidef) :
    hsN (haarCE t 0 α Y) ≤ 2 * t.factorial * hsN (mixRef n q t 0 (traceOut Y)) := by
  have hq1 : 1 ≤ q := by omega
  have hn' : 2 * (t + 0) ^ 2 ≤ n := by
    rw [Nat.add_zero]
    exact hn
  have hthr : ∀ π : Equiv.Perm (Fin (t + 0)), IsThrough t 0 π := fun π c => (π (Fin.castAdd 0 c)).isLt
  have h := hsN_haarCE_le_of_through (p := t) (p' := 0) hq hn' hthr hY
  have hQ : (q : ℝ) ^ (t * n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  -- both forms of the reduced operator have the same norm
  have h1 := hsN_traceOut_eq_refNorm (p := t) (p' := 0) hq1 Y
  have h2 := MatchWeak.hsN_traceOut_eq hq1 Y
  have h3 : (q : ℝ) ^ (t * n) * refNorm Y ^ 2 = (q : ℝ) ^ (t * n) * refNorm (pT Y) ^ 2 := h2.symm.trans h1
  have h4 : refNorm Y ^ 2 = refNorm (pT Y) ^ 2 := mul_left_cancel₀ hQ h3
  have h5 : hsN (mixRef n q t 0 (traceOut Y)) = refNorm Y ^ 2 := by
    rw [← depol_univ_eq_mixRef Y]
    exact (hsNorm_sq (depol Finset.univ Y)).symm
  rw [h5, h4]
  exact h

/-- **Positive operators become smooth.** -/
theorem Circuit.smooth_of_hsN {𝒞 : Circuit n} (hq : 1 ≤ q) {t a : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) (α : Type) [Fintype α]
    [DecidableEq α] (hadj : ∀ X Y : SecOp n q t 0 α, Rqc.hsRe X (𝒞.run q t 0 α a Y) = Rqc.hsRe (𝒞.run q t 0 α a X) Y)
    (h : ∀ Y : SecOp n q t 0 α, Y.PosSemidef → hsN (𝒞.run q t 0 α a Y) ≤ Λ * hsN (mixRef n q t 0 (traceOut Y)))
    {Y : SecOp n q t 0 α} (hY : Y.PosSemidef) :
    Smooth (Λ / Fintype.card (PReg n q t 0 × Unit)) (traceOut Y) (𝒞.run q t 0 α (a + a) Y) := by
  have hF : Rqc.IsCondExp (depol (q := q) (t := t) (α := α) (Finset.univ : Finset (Fin n))) :=
    isCondExp_depol hq Finset.univ
  have hM : ∀ X : SecOp n q t 0 α,
      (𝒞.many (a + a)).ch q t 0 α X = (𝒞.many a).ch q t 0 α ((𝒞.many a).ch q t 0 α X) := fun X =>
    Circuit.run_add (𝒞 := 𝒞) a a X
  have hadj' : ∀ X Z : SecOp n q t 0 α,
      Rqc.hsRe X ((𝒞.many a).ch q t 0 α Z) = Rqc.hsRe ((𝒞.many a).ch q t 0 α X) Z := fun X Z => hadj X Z
  have hpos : ∀ X : SecOp n q t 0 α, X.PosSemidef → ((𝒞.many (a + a)).ch q t 0 α X).PosSemidef := fun _ hX =>
    (𝒞.many (a + a)).posSemidef_ch hX
  have hMF : ∀ X : SecOp n q t 0 α, (𝒞.many (a + a)).ch q t 0 α (depol Finset.univ X) = depol Finset.univ X := fun X =>
    (𝒞.many (a + a)).ch_of_fixed fun e => gateCE_depol_of_mem hq (Finset.mem_univ e.1.1) (Finset.mem_univ e.1.2) X
  have hFM : ∀ X : SecOp n q t 0 α, depol Finset.univ ((𝒞.many a).ch q t 0 α X) = depol Finset.univ X := fun X => by
    rw [depol_univ_eq_mixRef X, depol_univ_eq_mixRef ((𝒞.many a).ch q t 0 α X), traceOut_ch]
  -- the fixed operators of the depolarization act on the reference only
  have href : ∀ A : SecOp n q t 0 α, depol Finset.univ A = A →
      ∃ g : Matrix α α ℂ, A = (1 : Matrix (PReg n q t 0) (PReg n q t 0) ℂ) ⊗ₖ g := by
    intro A hA
    refine ⟨((Fintype.card (PReg n q t 0) : ℂ)⁻¹) • traceOut A, ?_⟩
    rw [Matrix.kronecker_smul]
    exact hA.symm.trans (depol_univ_eq_mixRef A)
  have hbi : ∀ A B X : SecOp n q t 0 α, depol Finset.univ A = A → depol Finset.univ B = B →
      (𝒞.many (a + a)).ch q t 0 α (A * X * B) = A * (𝒞.many (a + a)).ch q t 0 α X * B := by
    intro A B X hA hB
    obtain ⟨g, hg⟩ := href A hA
    obtain ⟨g', hg'⟩ := href B hB
    rw [hg, hg']
    exact run_ref 𝒞 (a + a) g g' X
  have hb : ∀ X : SecOp n q t 0 α, X.PosSemidef →
      hsN ((𝒞.many a).ch q t 0 α X) ≤ (1 + (Λ - 1)) * hsN (depol Finset.univ X) := by
    intro X hX
    rw [depol_univ_eq_mixRef X, add_sub_cancel]
    exact h X hX
  have hs := (relSandwich_of_hsN (M := (𝒞.many (a + a)).ch q t 0 α) (M₁ := (𝒞.many a).ch q t 0 α)
    (M₂ := (𝒞.many a).ch q t 0 α) (N₂ := (𝒞.many a).ch q t 0 α) hF hM hadj' hpos hMF hFM hFM hbi
    (sub_nonneg.2 hΛ) hb hb hY).2
  have e : ((1 + (Λ - 1) : ℝ) : ℂ) • depol Finset.univ Y =
      (Λ / Fintype.card (PReg n q t 0 × Unit)) • oneRef n q t 0 (traceOut Y) := by
    have hz : ((Λ / Fintype.card (PReg n q t 0 × Unit) : ℝ) : ℂ) = (Λ : ℂ) * (Fintype.card (PReg n q t 0) : ℂ)⁻¹ := by
      rw [Fintype.card_prod, Fintype.card_unit, mul_one, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]
    rw [depol_univ_eq_mixRef Y, add_sub_cancel, ← ofReal_smul_matrix, hz]
    exact smul_smul (Λ : ℂ) ((Fintype.card (PReg n q t 0) : ℂ)⁻¹) (oneRef n q t 0 (traceOut Y))
  refine ⟨(𝒞.many (a + a)).posSemidef_ch hY, posSemidef_traceOut hY, ?_, ?_⟩
  · rw [e] at hs
    exact hs
  · have e2 : traceOut (𝒞.run q t 0 α (a + a) Y) = traceOut Y := traceOut_ch (𝒞.many (a + a)) Y
    rw [e2, sub_self]
    exact PosSemidef.zero

end StrongKDesign.UnifAdd

end
