import RqcLean.Entropy.PatternCE
import RqcLean.Entropy.TwoPoint
import StrongKDesign.Graph.Cells.Defs
import StrongKDesign.Graph.Cells.CellTwirl
import Misc.StrongKDesign.Graph.Cells.CellTwirl
import Misc.StrongKDesign.Graph.Cells.Defs
import Misc.StrongKDesign.Witness.K1

/-!
# The pattern conditional expectation of a leaf

For the single-log strong `k`-design theorem on bounded-degree expanders. Fix the sector `(r + 1, r' + 1)`, write
`P_r = (r + 1)(r' + 1)`, and let `L = leafSites v m j` be the sites of the leaf of the virtual edge `j` (one or two
cells of `m` or `m + 1` sites). `F_L = latIndepCE L` is the independent twirl of the leaf, and the cells of the leaf
give the family `leafQ v m j` of projectors `Q_c = latQ (cell c)`, indexed by `Fin (leafCells n m j).card` through
`Finset.equivFin`. The pattern conditional expectation of the leaf is
`leafPatCE v m j = patCE F_L (leafQ v m j)`, `X ↦ Σ_λ P_λ F_L(P_λ)⁻¹ F_L(P_λ X P_λ)` (M6).

The prior bounds (M3(c)) are proved for any family `cellFam B` of projectors of pairwise disjoint regions `B c ⊆ L`
with `m ≤ |B c| ≤ m + 1`: if pattern `s` has `s b = false` and `R = P_s + P_{s[b ↦ true]}` (the pattern projector
with the member `b` released), then `P_s = z_b R`, `R` is fixed by `F_{B b}`, and the conditional bounds of
`CellTwirl.lean` give `t F_L(R) ≤ F_L(P_s) ≤ x F_L(R)` with `t = q^{−2(m+1)}`, `x = 2 P_r / q^{2m}`.

## Main definitions

* `cellFam`: the projectors `latQ (B c)` of a family of regions.
* `leafQ`, `leafPatCE`: the cell projectors of a leaf and its pattern conditional expectation.

## Main results

* `patProj_update_add`: `P_{s[b ↦ true]} + P_{s[b ↦ false]}` is the pattern projector of the family with the member
  `b` replaced by `1`.
* `priorBounds_cellFam`, **`priorBounds_leaf`**: the prior bounds `PriorBounds F_L (leafQ v m j) x t`
  with `x = 2 P_r / q^{2m}` and `t = q^{−2(m+1)}`; `patData_leaf`.
* **`leafPatCE_famPinch`**: the pattern conditional expectation of a leaf commutes with the pinching by all cells.
* **`posSemidef_smul_leafPatCE_sub`**: the index bound `X ≤ q^{4k(m+1)} F^pat_L X` for `X ⪰ 0` diagonal in the
  patterns of all cells (`(r + 1) + (r' + 1) ≤ k`).
* **`Drel_leaf_eq`**: the chain rule `D(σ‖F_L σ) = D(σ‖F^pat_L σ) + D(F^pat_L σ‖F_L F^pat_L σ)`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Pattern projectors: releasing a member, pinchings by a member -/

section Patterns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Releasing a member.** `P_{s[b ↦ true]} + P_{s[b ↦ false]}` is the pattern projector of the family with the
member `b` replaced by `1`. -/
theorem patProj_update_add : ∀ {M : ℕ} (Q : Fin M → Matrix ι ι ℂ) (s : Fin M → Bool) (b : Fin M),
    patProj Q (Function.update s b true) + patProj Q (Function.update s b false) =
      patProj (Function.update Q b 1) (Function.update s b true) := by
  intro M
  induction M with
  | zero =>
    intro Q s b
    exact b.elim0
  | succ M ih =>
    intro Q s b
    refine Fin.lastCases ?_ (fun j => ?_) b
    · have h1 : ∀ t : Bool, (fun i : Fin M => Function.update s (Fin.last M) t i.castSucc) =
          fun i => s i.castSucc :=
        fun t => funext fun i => Function.update_of_ne (Fin.castSucc_ne_last i) _ _
      have h2 : (fun i : Fin M => Function.update Q (Fin.last M) 1 i.castSucc) = fun i => Q i.castSucc :=
        funext fun i => Function.update_of_ne (Fin.castSucc_ne_last i) _ _
      rw [patProj_succ Q, patProj_succ Q, patProj_succ (Function.update Q (Fin.last M) 1), h1, h1, h2,
        Function.update_self, Function.update_self, Function.update_self, ← Matrix.mul_add,
        projSel_true_add_false, projSel_true]
    · have h1 : ∀ t : Bool, (fun i : Fin M => Function.update s j.castSucc t i.castSucc) =
          Function.update (fun i => s i.castSucc) j t := fun t => by
        funext i
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hij,
            Function.update_of_ne (fun h => hij (Fin.castSucc_injective M h))]
      have h2 : (fun i : Fin M => Function.update Q j.castSucc 1 i.castSucc) =
          Function.update (fun i => Q i.castSucc) j 1 := by
        funext i
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hij,
            Function.update_of_ne (fun h => hij (Fin.castSucc_injective M h))]
      have hl : ∀ t : Bool, Function.update s j.castSucc t (Fin.last M) = s (Fin.last M) :=
        fun t => Function.update_of_ne (Fin.castSucc_ne_last j).symm _ _
      have hlQ : Function.update Q j.castSucc 1 (Fin.last M) = Q (Fin.last M) :=
        Function.update_of_ne (Fin.castSucc_ne_last j).symm _ _
      rw [patProj_succ Q, patProj_succ Q, patProj_succ (Function.update Q j.castSucc 1), h1, h1, h2, hl, hl,
        hlQ, ← Matrix.add_mul, ih]

/-- `Π_s (1 − Q b) = Π_s` if `s b = false`, and `0` otherwise. -/
theorem patProj_mul_compl {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) (b : Fin M)
    (s : Fin M → Bool) : patProj Q s * (1 - Q b) = if s b = false then patProj Q s else 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hQ.patProj_mul b s]
  cases s b <;> simp

/-- The pinching by a member fixes the pattern blocks. -/
theorem pinch_patProj_block {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) (b : Fin M)
    (s : Fin M → Bool) (Z : Matrix ι ι ℂ) :
    pinch (Q b) (patProj Q s * Z * patProj Q s) = patProj Q s * Z * patProj Q s := by
  have e1 : Q b * (patProj Q s * Z * patProj Q s) * Q b = Q b * patProj Q s * Z * (patProj Q s * Q b) := by
    simp only [Matrix.mul_assoc]
  have e2 : (1 - Q b) * (patProj Q s * Z * patProj Q s) * (1 - Q b) =
      (1 - Q b) * patProj Q s * Z * (patProj Q s * (1 - Q b)) := by
    simp only [Matrix.mul_assoc]
  rw [pinch_apply, e1, e2, hQ.mul_patProj, hQ.patProj_mul, hQ.compl_mul_patProj, patProj_mul_compl hQ]
  cases s b <;> simp

/-- The pattern blocks of `pinch (Q b) X` are those of `X`. -/
theorem patProj_mul_pinch_mul {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) (b : Fin M)
    (s : Fin M → Bool) (X : Matrix ι ι ℂ) :
    patProj Q s * pinch (Q b) X * patProj Q s = patProj Q s * X * patProj Q s := by
  have e : patProj Q s * pinch (Q b) X * patProj Q s =
      patProj Q s * Q b * X * (Q b * patProj Q s) +
        patProj Q s * (1 - Q b) * X * ((1 - Q b) * patProj Q s) := by
    rw [pinch_apply, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  rw [e, hQ.mul_patProj, hQ.patProj_mul, hQ.compl_mul_patProj, patProj_mul_compl hQ]
  cases s b <;> simp

/-- Every member commutes with the pinching by the family. -/
theorem mul_famPinch_comm {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) (b : Fin M)
    (X : Matrix ι ι ℂ) : Q b * famPinch Q X = famPinch Q X * Q b := by
  rw [famPinch_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := hQ.mul_patProj b s
  have h2 := hQ.patProj_mul b s
  have e : Q b * (patProj Q s * X * patProj Q s) = Q b * patProj Q s * X * patProj Q s := by
    simp only [Matrix.mul_assoc]
  rw [e, h1, Matrix.mul_assoc (patProj Q s * X), h2]
  cases s b <;> simp

/-- A matrix that commutes with every member is fixed by the pinching by the family. -/
theorem famPinch_eq_self_of_commute {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q)
    {X : Matrix ι ι ℂ} (hX : ∀ b, Commute X (Q b)) : famPinch Q X = X := by
  rw [famPinch_apply]
  calc ∑ s, patProj Q s * X * patProj Q s = ∑ s, X * patProj Q s :=
        Finset.sum_congr rfl fun s _ => by
          rw [← (commute_patProj hX s).eq, Matrix.mul_assoc, hQ.patProj_mul_self]
    _ = X := by rw [← Matrix.mul_sum, sum_patProj, Matrix.mul_one]

/-- `patCE` does not see the pinching by a member. -/
theorem patCE_pinch_of_mem {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {M : ℕ} {Q : Fin M → Matrix ι ι ℂ}
    (h : PatData E Q) (b : Fin M) (X : Matrix ι ι ℂ) : patCE E Q (pinch (Q b) X) = patCE E Q X := by
  simp only [patCE_apply, patCoeff, patProj_mul_pinch_mul h.fam b]

/-- The pinching by a member fixes the range of `patCE`. -/
theorem pinch_patCE_of_mem {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {M : ℕ} {Q : Fin M → Matrix ι ι ℂ}
    (h : PatData E Q) (b : Fin M) (X : Matrix ι ι ℂ) : pinch (Q b) (patCE E Q X) = patCE E Q X := by
  rw [h.patCE_apply_sandwich, map_sum]
  exact Finset.sum_congr rfl fun s _ => pinch_patProj_block h.fam b s _

/-- `patCE` commutes with the pinching by a fixed point of `E` that commutes with the family. -/
theorem pinch_patCE_of_fixed {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {M : ℕ} {Q : Fin M → Matrix ι ι ℂ}
    (h : PatData E Q) {R : Matrix ι ι ℂ} (hR : E R = R) (hRs : ∀ b, Commute R (Q b)) (X : Matrix ι ι ℂ) :
    pinch R (patCE E Q X) = patCE E Q (pinch R X) := by
  have hR' : E (1 - R) = 1 - R := by rw [map_sub, h.ce.map_one, hR]
  have hRs' : ∀ b, Commute (1 - R) (Q b) := fun b => (Commute.one_left _).sub_left (hRs b)
  rw [pinch_apply, pinch_apply, map_add, h.patCE_mul_fixed_proj hR hRs, h.patCE_mul_fixed_proj hR' hRs']

omit [Fintype ι] [DecidableEq ι] in
/-- `A − c B ⪰ 0` (`c = c'` real), `B ⪰ 0` and `t ≤ c'` give `A − t B ⪰ 0`. -/
theorem posSemidef_sub_smul_of_eq_le {A B : Matrix ι ι ℂ} {c : ℂ} {c' t : ℝ} (h : (A - c • B).PosSemidef)
    (hc : c = (c' : ℂ)) (hB : B.PosSemidef) (ht : t ≤ c') : (A - (t : ℂ) • B).PosSemidef := by
  subst hc
  exact posSemidef_sub_smul_of_le h hB ht

omit [Fintype ι] [DecidableEq ι] in
/-- `c B − A ⪰ 0` (`c = c'` real), `B ⪰ 0` and `c' ≤ x` give `x B − A ⪰ 0`. -/
theorem posSemidef_smul_sub_of_eq_le {A B : Matrix ι ι ℂ} {c : ℂ} {c' x : ℝ} (h : (c • B - A).PosSemidef)
    (hc : c = (c' : ℂ)) (hB : B.PosSemidef) (hx : c' ≤ x) : ((x : ℂ) • B - A).PosSemidef := by
  subst hc
  have e : (x : ℂ) • B - A = ((c' : ℂ) • B - A) + ((x - c' : ℝ) : ℂ) • B := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  rw [e]
  exact h.add (posSemidef_ofReal_smul hB (sub_nonneg.2 hx))

omit [Fintype ι] in
theorem posDef_of_sub_ofReal_smul_one {X : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (h : (X - (c : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) : X.PosDef := by
  rw [Complex.coe_smul] at h
  have e : X = (X - c • (1 : Matrix ι ι ℂ)) + c • (1 : Matrix ι ι ℂ) := (sub_add_cancel _ _).symm
  rw [e]
  exact Matrix.PosDef.posSemidef_add h (Matrix.PosDef.one.smul hc)

end Patterns

/-! ## The projectors of a family of regions -/

section CellFam

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The projectors `Q_{B c} = latQ (B c)` of a family of regions. -/
def cellFam {M : ℕ} (B : Fin M → Finset (Fin n)) :
    Fin M → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  fun c => latQ (q := q) p p' α (B c)

theorem cellFam_apply {M : ℕ} (B : Fin M → Finset (Fin n)) (c : Fin M) :
    cellFam (q := q) p p' α B c = latQ p p' α (B c) :=
  rfl

/-- The projectors of pairwise disjoint regions form a family of commuting projections. -/
theorem isProjFamily_cellFam {M : ℕ} (B : Fin M → Finset (Fin n))
    (hd : ∀ b c, b ≠ c → Disjoint (B b) (B c)) : IsProjFamily (cellFam (q := q) p p' α B) where
  herm c := conjTranspose_latQ p p' α (B c)
  idem c := latQ_mul_self p p' α (B c)
  comm b c := by
    show Commute (latQ (q := q) p p' α (B b)) (latQ p p' α (B c))
    by_cases hbc : b = c
    · subst hbc
      exact Commute.refl _
    · exact commute_latQ_of_disjoint (hd b c hbc) (actsOn_latQ p p' α (B b))

/-- The twirl of the region `B b` fixes the pattern projectors of the family with the member `b` released. -/
theorem latIndepCE_patProj_update_cellFam {M : ℕ} (B : Fin M → Finset (Fin n))
    (hd : ∀ b c, b ≠ c → Disjoint (B b) (B c)) (b : Fin M) (s : Fin M → Bool) :
    latIndepCE p p' α (B b) (patProj (Function.update (cellFam (q := q) p p' α B) b 1) s) =
      patProj (Function.update (cellFam (q := q) p p' α B) b 1) s := by
  have hF := isCondExp_latIndepCE (q := q) p p' α (B b)
  refine hF.map_patProj (fun c => ?_) s
  by_cases hcb : c = b
  · rw [hcb, Function.update_self]
    exact hF.map_one
  · rw [Function.update_of_ne hcb, cellFam_apply]
    exact latIndepCE_latQ_of_disjoint p p' α (hd b c (Ne.symm hcb))

/-- **Releasing a member.** For `s b = false` and `R = P_s + P_{s[b ↦ true]}`: `R` is fixed by the twirl of
`B b`, `z_{B b} R = P_s` and `R ⪰ 0`. -/
theorem cellFam_release {M : ℕ} (B : Fin M → Finset (Fin n)) (hd : ∀ b c, b ≠ c → Disjoint (B b) (B c))
    (b : Fin M) {s : Fin M → Bool} (hsb : s b = false) :
    latIndepCE p p' α (B b) (patProj (cellFam (q := q) p p' α B) s +
        patProj (cellFam p p' α B) (Function.update s b true)) =
      patProj (cellFam (q := q) p p' α B) s + patProj (cellFam p p' α B) (Function.update s b true) ∧
    localPairProj (B b) p p' α * (patProj (cellFam (q := q) p p' α B) s +
        patProj (cellFam p p' α B) (Function.update s b true)) = patProj (cellFam p p' α B) s ∧
    (patProj (cellFam (q := q) p p' α B) s + patProj (cellFam p p' α B) (Function.update s b true)).PosSemidef := by
  have hQ := isProjFamily_cellFam (q := q) p p' α B hd
  have hsf : Function.update s b false = s := by
    rw [← hsb]
    exact Function.update_eq_self b s
  have hR : patProj (cellFam (q := q) p p' α B) s + patProj (cellFam p p' α B) (Function.update s b true) =
      patProj (Function.update (cellFam (q := q) p p' α B) b 1) (Function.update s b true) := by
    rw [← patProj_update_add (cellFam (q := q) p p' α B) s b, hsf, add_comm]
  refine ⟨?_, ?_, (hQ.posSemidef_patProj s).add (hQ.posSemidef_patProj _)⟩
  · rw [hR]
    exact latIndepCE_patProj_update_cellFam p p' α B hd b _
  · have hc1 := hQ.compl_mul_patProj b s
    have hc2 := hQ.compl_mul_patProj b (Function.update s b true)
    have hne : ¬Function.update s b true b = false := by simp
    rw [ite_eq_left hsb] at hc1
    rw [ite_eq_right hne] at hc2
    show (1 - cellFam (q := q) p p' α B b) * _ = _
    rw [Matrix.mul_add, hc1, hc2, add_zero]

end CellFam

/-! ## The prior bounds of a family of cells -/

section Prior

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}

/-- The constants: `0 < t ≤ x ≤ 1/2` for `t = q^{−2(m+1)}`, `x = 2 P_r / q^{2m}`. -/
theorem leafConst_bounds (hq : 2 ≤ q) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) :
    0 < ((q : ℝ) ^ (2 * (m + 1)))⁻¹ ∧
      ((q : ℝ) ^ (2 * (m + 1)))⁻¹ ≤ 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) ∧
      2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) ≤ 1 / 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hP1n : 1 ≤ (r + 1) * (r' + 1) := Nat.mul_pos (by omega) (by omega)
  have hP1 : (1 : ℝ) ≤ (((r + 1) * (r' + 1) : ℕ) : ℝ) := by exact_mod_cast hP1n
  have hab : (r + 1) * (r' + 1) ≤ ((r + 1) + (r' + 1)) * ((r + 1) + (r' + 1)) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have h4 : 4 * ((r + 1) * (r' + 1)) ≤ q ^ m * q ^ m :=
    calc 4 * ((r + 1) * (r' + 1)) ≤ (2 * ((r + 1) + (r' + 1))) * (2 * ((r + 1) + (r' + 1))) := by
          nlinarith [hab]
      _ ≤ q ^ m * q ^ m := Nat.mul_le_mul hα hα
  have h4R : 4 * (((r + 1) * (r' + 1) : ℕ) : ℝ) ≤ (q : ℝ) ^ (2 * m) := by
    rw [two_mul, pow_add]
    exact_mod_cast h4
  have hpos : (0 : ℝ) < (q : ℝ) ^ (2 * m) := pow_pos hq0 _
  refine ⟨inv_pos.2 (pow_pos hq0 _), ?_, ?_⟩
  · calc ((q : ℝ) ^ (2 * (m + 1)))⁻¹ ≤ ((q : ℝ) ^ (2 * m))⁻¹ :=
          inv_anti₀ hpos (pow_le_pow_right₀ hq1 (by omega))
      _ = 1 / (q : ℝ) ^ (2 * m) := (one_div _).symm
      _ ≤ 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) := by
          gcongr
          linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- **Cell lower bound.** For a cell `B ⊆ L` with `|B| ≤ m + 1` and `X ⪰ 0` fixed by `F_B`:
`F_L(z_B X) ⪰ q^{−2(m+1)} F_L(X)`. -/
theorem latIndepCE_localPairProj_mul_ge_cell (hq : 2 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (hB : B.card ≤ m + 1) {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hX : X.PosSemidef) (hXB : latIndepCE (r + 1) (r' + 1) α B X = X) :
    (latIndepCE (r + 1) (r' + 1) α L (localPairProj B (r + 1) (r' + 1) α * X) -
      ((((q : ℝ) ^ (2 * (m + 1)))⁻¹ : ℝ) : ℂ) • latIndepCE (r + 1) (r' + 1) α L X).PosSemidef := by
  have hq1 : 1 ≤ q := by omega
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 := latIndepCE_localPairProj_mul_ge hq1 h hX hXB
  have hFX := (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α L).posSemidef _ hX
  refine posSemidef_sub_smul_of_eq_le h1 (c' := (((q : ℝ) ^ B.card) ^ 2)⁻¹)
    (by first | (push_cast; done) | (push_cast; ring)) hFX ?_
  rw [← pow_mul]
  exact inv_anti₀ (pow_pos hq0 _) (pow_le_pow_right₀ hq1R (by omega))

/-- **Cell upper bound.** For a cell `B ⊆ L` with `m ≤ |B|`, `2(r + r' + 2) ≤ q^m` and `X ⪰ 0` fixed by `F_B`:
`F_L(z_B X) ⪯ (2 P_r / q^{2m}) F_L(X)`. -/
theorem latIndepCE_localPairProj_mul_le_cell (hq : 2 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (hB : m ≤ B.card) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m)
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hX : X.PosSemidef) (hXB : latIndepCE (r + 1) (r' + 1) α B X = X) :
    (((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) : ℝ) : ℂ) •
        latIndepCE (r + 1) (r' + 1) α L X -
      latIndepCE (r + 1) (r' + 1) α L (localPairProj B (r + 1) (r' + 1) α * X)).PosSemidef := by
  have hq1 : 1 ≤ q := by omega
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hαB : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card := hα.trans (Nat.pow_le_pow_right (by omega) hB)
  have h1 := latIndepCE_localPairProj_mul_le hq1 h hαB hX hXB
  have hFX := (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α L).posSemidef _ hX
  refine posSemidef_smul_sub_of_eq_le h1 (c' := 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ B.card) ^ 2)
    (by first | (push_cast; done) | (push_cast; ring)) hFX ?_
  rw [← pow_mul]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hq0 _) (pow_le_pow_right₀ hq1R (by omega))

/-- **One member.** For a cell `B ⊆ L` with `m ≤ |B| ≤ m + 1`, `X ⪰ 0` fixed by `F_B` and either factor
`projSel (Q_B) t₀`: `F_L(projSel (Q_B) t₀ · X) ⪰ q^{−2(m+1)} F_L(X)`. -/
theorem latIndepCE_projSel_mul_ge_cell (hq : 2 ≤ q) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m)
    {B L : Finset (Fin n)} (h : B ⊆ L) (hB : m ≤ B.card ∧ B.card ≤ m + 1)
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hX : X.PosSemidef) (hXB : latIndepCE (r + 1) (r' + 1) α B X = X) (t₀ : Bool) :
    (latIndepCE (r + 1) (r' + 1) α L (projSel (latQ (r + 1) (r' + 1) α B) t₀ * X) -
      ((((q : ℝ) ^ (2 * (m + 1)))⁻¹ : ℝ) : ℂ) • latIndepCE (r + 1) (r' + 1) α L X).PosSemidef := by
  obtain ⟨ht0, htx, hx2⟩ := leafConst_bounds (r := r) (r' := r') hq hα
  cases t₀
  · exact latIndepCE_localPairProj_mul_ge_cell hq h hB.2 hX hXB
  · have h2 := latIndepCE_localPairProj_mul_le_cell hq h hB.1 hα hX hXB
    have hFX := (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α L).posSemidef _ hX
    have hz : localPairProj B (r + 1) (r' + 1) α * X = X - latQ (r + 1) (r' + 1) α B * X := by
      show (1 - latQ (q := q) (r + 1) (r' + 1) α B) * X = _
      rw [Matrix.sub_mul, Matrix.one_mul]
    have e : latIndepCE (r + 1) (r' + 1) α L (projSel (latQ (r + 1) (r' + 1) α B) true * X) -
        ((((q : ℝ) ^ (2 * (m + 1)))⁻¹ : ℝ) : ℂ) • latIndepCE (r + 1) (r' + 1) α L X =
        (((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) : ℝ) : ℂ) •
            latIndepCE (r + 1) (r' + 1) α L X -
          latIndepCE (r + 1) (r' + 1) α L (localPairProj B (r + 1) (r' + 1) α * X)) +
        ((1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) - ((q : ℝ) ^ (2 * (m + 1)))⁻¹ : ℝ) : ℂ) •
          latIndepCE (r + 1) (r' + 1) α L X := by
      rw [projSel_true, hz, map_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul,
        sub_smul, one_smul]
      abel
    rw [e]
    exact h2.add (posSemidef_ofReal_smul hFX (by linarith))

/-- The weights `F_L(P_s) ⪰ t^M · 1` of a family of `M` cells. -/
theorem latIndepCE_patProj_cellFam_ge (hq : 2 ≤ q) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m)
    {L : Finset (Fin n)} : ∀ {M : ℕ} (B : Fin M → Finset (Fin n)), (∀ b c, b ≠ c → Disjoint (B b) (B c)) →
      (∀ b, B b ⊆ L) → (∀ b, m ≤ (B b).card ∧ (B b).card ≤ m + 1) → ∀ s : Fin M → Bool,
      (latIndepCE (q := q) (r + 1) (r' + 1) α L (patProj (cellFam (r + 1) (r' + 1) α B) s) -
        (((((q : ℝ) ^ (2 * (m + 1)))⁻¹) ^ M : ℝ) : ℂ) • 1).PosSemidef := by
  intro M
  induction M with
  | zero =>
    intro B _ _ _ s
    rw [patProj_zero, (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α L).map_one, pow_zero,
      Complex.ofReal_one, one_smul, sub_self]
    exact PosSemidef.zero
  | succ M ih =>
    intro B hd hL hc s
    have hQ := isProjFamily_cellFam (q := q) (r + 1) (r' + 1) α B hd
    have hdi : ∀ b c : Fin M, b ≠ c → Disjoint (B b.castSucc) (B c.castSucc) := fun b c hbc =>
      hd _ _ fun h => hbc (Fin.castSucc_injective M h)
    have hX := ih (fun i => B i.castSucc) hdi (fun b => hL _) (fun b => hc _) (fun i => s i.castSucc)
    have hXpsd : (patProj (cellFam (q := q) (r + 1) (r' + 1) α fun i => B i.castSucc)
        (fun i => s i.castSucc)).PosSemidef :=
      (isProjFamily_cellFam (q := q) (r + 1) (r' + 1) α _ hdi).posSemidef_patProj _
    have hXB : latIndepCE (r + 1) (r' + 1) α (B (Fin.last M))
        (patProj (cellFam (q := q) (r + 1) (r' + 1) α fun i => B i.castSucc) (fun i => s i.castSucc)) =
        patProj (cellFam (q := q) (r + 1) (r' + 1) α fun i => B i.castSucc) (fun i => s i.castSucc) :=
      (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (B (Fin.last M))).map_patProj
        (Q := cellFam (q := q) (r + 1) (r' + 1) α fun i => B i.castSucc)
        (fun c => latIndepCE_latQ_of_disjoint (r + 1) (r' + 1) α (hd _ _ (Fin.castSucc_ne_last c).symm)) _
    have hP : patProj (cellFam (q := q) (r + 1) (r' + 1) α B) s =
        projSel (latQ (q := q) (r + 1) (r' + 1) α (B (Fin.last M))) (s (Fin.last M)) *
          patProj (cellFam (q := q) (r + 1) (r' + 1) α fun i => B i.castSucc) (fun i => s i.castSucc) := by
      rw [patProj_succ]
      exact (hQ.commute_last (s (Fin.last M)) fun i => s i.castSucc).eq.symm
    have hstep := latIndepCE_projSel_mul_ge_cell hq hα (hL (Fin.last M)) (hc (Fin.last M)) hXpsd hXB
      (s (Fin.last M))
    obtain ⟨ht0, -, -⟩ := leafConst_bounds (r := r) (r' := r') hq hα
    rw [hP]
    have e : latIndepCE (r + 1) (r' + 1) α L
          (projSel (latQ (q := q) (r + 1) (r' + 1) α (B (Fin.last M))) (s (Fin.last M)) *
            patProj (cellFam (q := q) (r + 1) (r' + 1) α fun i => B i.castSucc) (fun i => s i.castSucc)) -
        (((((q : ℝ) ^ (2 * (m + 1)))⁻¹) ^ (M + 1) : ℝ) : ℂ) • 1 =
        (latIndepCE (r + 1) (r' + 1) α L
          (projSel (latQ (q := q) (r + 1) (r' + 1) α (B (Fin.last M))) (s (Fin.last M)) *
            patProj (cellFam (q := q) (r + 1) (r' + 1) α fun i => B i.castSucc) (fun i => s i.castSucc)) -
          ((((q : ℝ) ^ (2 * (m + 1)))⁻¹ : ℝ) : ℂ) • latIndepCE (r + 1) (r' + 1) α L
            (patProj (cellFam (q := q) (r + 1) (r' + 1) α fun i => B i.castSucc) (fun i => s i.castSucc))) +
        ((((q : ℝ) ^ (2 * (m + 1)))⁻¹ : ℝ) : ℂ) • (latIndepCE (r + 1) (r' + 1) α L
            (patProj (cellFam (q := q) (r + 1) (r' + 1) α fun i => B i.castSucc) (fun i => s i.castSucc)) -
          (((((q : ℝ) ^ (2 * (m + 1)))⁻¹) ^ M : ℝ) : ℂ) • 1) := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← pow_succ']
      abel
    rw [e]
    exact hstep.add (posSemidef_ofReal_smul hX ht0.le)

/-- **Prior bounds of a family of cells.** For pairwise disjoint regions `B c ⊆ L` with `m ≤ |B c| ≤ m + 1` and
`2(r + r' + 2) ≤ q^m`: `PriorBounds F_L (cellFam B) (2 P_r / q^{2m}) q^{−2(m+1)}`. -/
theorem priorBounds_cellFam (hq : 2 ≤ q) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {L : Finset (Fin n)}
    {M : ℕ} (B : Fin M → Finset (Fin n)) (hd : ∀ b c, b ≠ c → Disjoint (B b) (B c)) (hL : ∀ b, B b ⊆ L)
    (hc : ∀ b, m ≤ (B b).card ∧ (B b).card ≤ m + 1) :
    Rqc.PriorBounds (latIndepCE (q := q) (r + 1) (r' + 1) α L) (cellFam (r + 1) (r' + 1) α B)
      (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) ((q : ℝ) ^ (2 * (m + 1)))⁻¹ := by
  obtain ⟨ht0, htx, hx2⟩ := leafConst_bounds (r := r) (r' := r') hq hα
  have hq1 : 1 ≤ q := by omega
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α L
  refine
    { pat :=
        { ce := hF
          fam := isProjFamily_cellFam (r + 1) (r' + 1) α B hd
          comm := fun b X => latIndepCE_latQ_mul_comm (r + 1) (r' + 1) α hq1 (hL b) X
          pd := fun s => posDef_of_sub_ofReal_smul_one (pow_pos ht0 M)
            (latIndepCE_patProj_cellFam_ge hq hα B hd hL hc s) }
      lo := fun s b hsb => ?_
      hi := fun s b hsb => ?_
      hiQ := fun s b hsb => ?_
      t_pos := ht0
      t_le := htx
      x_le := hx2 }
  · obtain ⟨hRfix, hzR, hRpsd⟩ := cellFam_release (q := q) (r + 1) (r' + 1) α B hd b hsb
    have h1 := latIndepCE_localPairProj_mul_ge_cell hq (hL b) (hc b).2 hRpsd hRfix
    rwa [hzR] at h1
  · obtain ⟨hRfix, hzR, hRpsd⟩ := cellFam_release (q := q) (r + 1) (r' + 1) α B hd b hsb
    have h2 := latIndepCE_localPairProj_mul_le_cell hq (hL b) (hc b).1 hα hRpsd hRfix
    rwa [hzR] at h2
  · obtain ⟨hRfix, hzR, hRpsd⟩ := cellFam_release (q := q) (r + 1) (r' + 1) α B hd b hsb
    have h2 := latIndepCE_localPairProj_mul_le_cell hq (hL b) (hc b).1 hα hRpsd hRfix
    rw [hzR] at h2
    have e : latIndepCE (r + 1) (r' + 1) α L (patProj (cellFam (q := q) (r + 1) (r' + 1) α B) (Function.update s b true)) -
        ((1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) : ℝ) : ℂ) •
          latIndepCE (r + 1) (r' + 1) α L (patProj (cellFam (q := q) (r + 1) (r' + 1) α B) s +
            patProj (cellFam (q := q) (r + 1) (r' + 1) α B) (Function.update s b true)) =
        ((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) : ℝ) : ℂ) •
          latIndepCE (r + 1) (r' + 1) α L (patProj (cellFam (q := q) (r + 1) (r' + 1) α B) s +
            patProj (cellFam (q := q) (r + 1) (r' + 1) α B) (Function.update s b true)) -
          latIndepCE (r + 1) (r' + 1) α L (patProj (cellFam (q := q) (r + 1) (r' + 1) α B) s) := by
      rw [map_add, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      abel
    rw [← e] at h2
    exact h2

end Prior

/-! ## The leaf -/

section Leaf

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}

/-- The cell projectors of a leaf as a family `Fin (leafCells n m j).card → Mat` (via `Finset.equivFin`). -/
def leafQ (v : Fin n ≃ Fin n) (m j : ℕ) :
    Fin (leafCells n m j).card → Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  fun b => cellQ (q := q) (r + 1) (r' + 1) α v m ((leafCells n m j).equivFin.symm b).1

/-- The pattern conditional expectation of a leaf: `patCE` of `F_L = latIndepCE (leafSites v m j)` and the cells of
the leaf. -/
def leafPatCE (v : Fin n ≃ Fin n) (m j : ℕ) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  Rqc.patCE (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)) (leafQ v m j)

theorem leafPatCE_def (v : Fin n ≃ Fin n) (m j : ℕ) :
    leafPatCE (q := q) (r := r) (r' := r') (α := α) v m j =
      Rqc.patCE (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)) (leafQ v m j) :=
  rfl

theorem leafQ_eq_cellFam (v : Fin n ≃ Fin n) (m j : ℕ) :
    leafQ (q := q) (r := r) (r' := r') (α := α) v m j =
      cellFam (r + 1) (r' + 1) α (fun b => cellSites v m ((leafCells n m j).equivFin.symm b).1) :=
  rfl

/-- The cells of a leaf lie in the leaf. -/
theorem cellSites_subset_leafSites (v : Fin n ≃ Fin n) (m j : ℕ) {c : Fin (n / m)}
    (hc : c ∈ leafCells n m j) : cellSites v m c ⊆ leafSites v m j :=
  Finset.subset_biUnion_of_mem (fun i : Fin (n / m) => cellSites v m i) hc

/-- A cell outside a leaf is disjoint from the leaf. -/
theorem disjoint_leafSites_cellSites (v : Fin n ≃ Fin n) (m j : ℕ) {c : Fin (n / m)}
    (hc : c ∉ leafCells n m j) : Disjoint (leafSites v m j) (cellSites v m c) := by
  unfold leafSites
  rw [Finset.disjoint_biUnion_left]
  intro i hi
  exact disjoint_cellSites v fun h => hc (Fin.ext h ▸ hi)

theorem leafCells_disjoint (v : Fin n ≃ Fin n) (m j : ℕ) (b c : Fin (leafCells n m j).card) (hbc : b ≠ c) :
    Disjoint (cellSites v m ((leafCells n m j).equivFin.symm b).1)
      (cellSites v m ((leafCells n m j).equivFin.symm c).1) :=
  disjoint_cellSites v fun h => hbc ((leafCells n m j).equivFin.symm.injective (Subtype.ext (Fin.ext h)))

/-- **Prior bounds of a leaf** (M3(c)): `PriorBounds F_L (leafQ v m j) (2 P_r / q^{2m}) q^{−2(m+1)}`. -/
theorem priorBounds_leaf (hq : 2 ≤ q) (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) (_hj : j + 1 < n) :
    Rqc.PriorBounds (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)) (leafQ v m j)
      (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) ((q : ℝ) ^ (2 * (m + 1)))⁻¹ := by
  rw [leafQ_eq_cellFam]
  exact priorBounds_cellFam hq hα _ (leafCells_disjoint v m j)
    (fun b => cellSites_subset_leafSites v m j ((leafCells n m j).equivFin.symm b).2)
    (fun b => card_cellSites hm hr v ((leafCells n m j).equivFin.symm b).1.isLt)

/-- The `PatData` of a leaf. -/
theorem patData_leaf (hq : 2 ≤ q) (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) :
    Rqc.PatData (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)) (leafQ v m j) := by
  rw [leafQ_eq_cellFam]
  exact (priorBounds_cellFam hq hα _ (leafCells_disjoint v m j)
    (fun b => cellSites_subset_leafSites v m j ((leafCells n m j).equivFin.symm b).2)
    (fun b => card_cellSites hm hr v ((leafCells n m j).equivFin.symm b).1.isLt)).pat

/-- The pattern conditional expectation of a leaf is a conditional expectation. -/
theorem isCondExp_leafPatCE (hq : 2 ≤ q) (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) :
    IsCondExp (leafPatCE (q := q) (r := r) (r' := r') (α := α) v m j) :=
  (patData_leaf hq v hm hr hα j).isCondExp_patCE

/-- `F_L ∘ F^pat_L = F_L`. -/
theorem latIndepCE_leafPatCE (hq : 2 ≤ q) (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ)
    (X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) :
    latIndepCE (r + 1) (r' + 1) α (leafSites v m j) (leafPatCE v m j X) =
      latIndepCE (r + 1) (r' + 1) α (leafSites v m j) X :=
  (patData_leaf hq v hm hr hα j).E_patCE X

/-- `F^pat_L ∘ F_L = F_L`. -/
theorem leafPatCE_latIndepCE (hq : 2 ≤ q) (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ)
    (X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) :
    leafPatCE v m j (latIndepCE (r + 1) (r' + 1) α (leafSites v m j) X) =
      latIndepCE (r + 1) (r' + 1) α (leafSites v m j) X :=
  (patData_leaf hq v hm hr hα j).patCE_E X

/-- **The pattern conditional expectation of a leaf commutes with the pinching by all cells**: the leaf's own cells
are absorbed on both sides, the other cells are fixed by `F_L` and commute with the leaf's cells. -/
theorem leafPatCE_famPinch (hq : 2 ≤ q) (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ)
    (X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) :
    leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) X) =
      famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafPatCE v m j X) := by
  have h := patData_leaf (α := α) hq v hm hr hα j
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  refine (hQ.famPinch_comm (E := leafPatCE v m j) (fun c Y => ?_) X).symm
  rw [leafPatCE_def]
  by_cases hc : c ∈ leafCells n m j
  · have hcQ : cellQ (q := q) (r + 1) (r' + 1) α v m c =
        leafQ v m j ((leafCells n m j).equivFin ⟨c, hc⟩) := by
      simp only [leafQ, Equiv.symm_apply_apply]
    rw [hcQ, pinch_patCE_of_mem h, patCE_pinch_of_mem h]
  · exact pinch_patCE_of_fixed h
      (latIndepCE_latQ_of_disjoint (r + 1) (r' + 1) α (disjoint_leafSites_cellSites v m j hc))
      (fun b => hQ.comm c _) Y

/-- **Index bound of a leaf.** For `(r + 1) + (r' + 1) ≤ k` and `X ⪰ 0` diagonal in the patterns of all cells:
`X ⪯ q^{4k(m+1)} F^pat_L X`. -/
theorem posSemidef_smul_leafPatCE_sub (hq : 2 ≤ q) (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {k : ℕ} (hpk : (r + 1) + (r' + 1) ≤ k) (j : ℕ)
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hX : X.PosSemidef)
    (hXs : famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) X = X) :
    (((q : ℂ) ^ (4 * k * (m + 1))) • leafPatCE v m j X - X).PosSemidef := by
  have h := patData_leaf (α := α) hq v hm hr hα j
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hcomm : ∀ c, Commute X (cellQ (q := q) (r + 1) (r' + 1) α v m c) := fun c => by
    have h1 := mul_famPinch_comm hQ c X
    rw [hXs] at h1
    exact h1.symm
  have hXs' : famPinch (leafQ v m j) X = X := famPinch_eq_self_of_commute h.fam fun b => hcomm _
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hLc := card_leafSites_le v hm hr j
  have hc : ∀ Y : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ, Y.PosSemidef →
      ((((q : ℝ) ^ (4 * k * (m + 1)) : ℝ) : ℂ) • latIndepCE (r + 1) (r' + 1) α (leafSites v m j) Y -
        Y).PosSemidef := fun Y hY => by
    have h0 := posSemidef_smul_latIndepCE_sub (leafSites v m j) hY
    rw [← Complex.coe_smul] at h0
    refine posSemidef_smul_sub_of_eq_le h0 rfl
      ((isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)).posSemidef _ hY) ?_
    rw [Nat.cast_pow, ← pow_mul]
    refine pow_le_pow_right₀ hq1R ?_
    calc (leafSites v m j).card * (2 * (r + 1 + (r' + 1))) ≤ (2 * (m + 1)) * (2 * k) :=
          Nat.mul_le_mul hLc (by omega)
      _ = 4 * k * (m + 1) := by ring
  have h1 := h.posSemidef_smul_patCE_sub hc hX hXs'
  have e : ((((q : ℝ) ^ (4 * k * (m + 1)) : ℝ) : ℂ)) = (q : ℂ) ^ (4 * k * (m + 1)) := by
    rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [e] at h1
  rw [leafPatCE_def]
  exact h1

/-- **Chain rule of a leaf**: `D(σ‖F_L σ) = D(σ‖F^pat_L σ) + D(F^pat_L σ‖F_L F^pat_L σ)`. -/
theorem Drel_leaf_eq (hq : 2 ≤ q) (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (_hσ : σ.PosDef) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (leafSites v m j) σ) =
      Rqc.Drel σ (leafPatCE v m j σ) +
        Rqc.Drel (leafPatCE v m j σ) (latIndepCE (r + 1) (r' + 1) α (leafSites v m j) (leafPatCE v m j σ)) := by
  have h := patData_leaf (α := α) hq v hm hr hα j
  have hc := h.isCondExp_patCE.Drel_chain' σ (latIndepCE (r + 1) (r' + 1) α (leafSites v m j) σ)
  rw [h.patCE_E] at hc
  rw [leafPatCE_def, hc, h.E_patCE]

end Leaf

end StrongKDesign

end
