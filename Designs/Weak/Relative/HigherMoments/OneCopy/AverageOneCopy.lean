import Designs.Weak.Relative.HigherMoments.Merging.InitialCost
import Designs.Weak.Relative.HigherMoments.OneCopy.SmoothOverlap
import RqcLean.Matrix.Projections.CommutingProducts

/-!
# The price of averaging one copy over all groups

Let `X ⪰ 0` be an operator on `t` copies. If one copy overlaps well with all copies on every group of a list, then the
average of this copy over the groups keeps a large part of the squared norm of `X`. The number of groups enters with a
factor `log t` and the total defect of the overlaps with a factor `log t`, but the number of blocks does not enter.

## Main results

* **`hsN_le_hsN_listComp_pairOv`**: if the defects of the overlaps `rowOv t α g r` with weights `b g` have the sum
  `η`, then `‖X‖² ≤ exp (4 (G log 4 + (8/3) η log t)) (t² + 1)^(2 G) ‖A X‖²`, where `G` is the number of groups and `A`
  the product of the maps `pairOv t α g r + t^(-2 b g)`;
* **`posSemidef_listComp_pairOv_sub`**: for an operator fixed by the averages over the blocks, the product `A` over the
  large groups is at most `(2 t)^(4 G)` times the average of the first copy over all groups;
* `pullMap_haarCE_eq_listComp`: the latter is the average of the first copy over the whole register.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsRe)

variable {n q : ℕ}

/-! ## Two facts on numbers -/

/-- The bound for one group: a value `x` below `1/4` has a defect of at least `3/4`. -/
theorem exp_neg_defect_le {L r c x : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hc : 1 ≤ c) (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    Real.exp (-(Real.log 4 + 8 / 3 * L * r * (c - x))) ≤ x + Real.exp (-(2 * L * r)) := by
  have hw : 0 ≤ L * r := mul_nonneg hL hr
  have h4 : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have he := Real.exp_pos (-(2 * L * r))
  rw [neg_add, Real.exp_add, h4]
  rcases le_or_gt (1 / 4) x with h | h
  · have h1 : Real.exp (-(8 / 3 * L * r * (c - x))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h2 := mul_nonneg hw (sub_nonneg.2 hxc)
      linarith only [h2]
    linarith only [h, h1, he]
  · have h1 : Real.exp (-(8 / 3 * L * r * (c - x))) ≤ Real.exp (-(2 * L * r)) := by
      rw [Real.exp_le_exp]
      have h2 := mul_le_mul_of_nonneg_left (by linarith only [hc, h] : 3 / 4 ≤ c - x) hw
      linarith only [h2]
    linarith only [hx0, h1, he]

/-- Two uses of the Cauchy–Schwarz inequality. -/
theorem le_exp_mul_of_sq_le {x p z A B K h : ℝ} (hx : 0 ≤ x) (_hz : 0 ≤ z) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (h1 : Real.exp (-h) * x ≤ p) (h2 : p ^ 2 ≤ x * z) (h3 : z ^ 2 ≤ A * B) (h4 : B ≤ K * x) :
    x ≤ Real.exp (4 * h) * (K * A) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-h) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  rw [← he] at h1
  have h5 : e ^ 2 * x ≤ z := by
    have h6 : (e * x) ^ 2 ≤ x * z := (pow_le_pow_left₀ (by positivity) h1 2).trans h2
    have h7 : x * (e ^ 2 * x) ≤ x * z := by
      calc x * (e ^ 2 * x) = (e * x) ^ 2 := by ring
        _ ≤ x * z := h6
    exact le_of_mul_le_mul_left h7 h0
  have h6 : e ^ 4 * x ≤ K * A := by
    have h7 : (e ^ 2 * x) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    have h8 : x * (e ^ 4 * x) ≤ x * (K * A) := by
      calc x * (e ^ 4 * x) = (e ^ 2 * x) ^ 2 := by ring
        _ ≤ A * B := h7.trans h3
        _ ≤ A * (K * x) := mul_le_mul_of_nonneg_left h4 hA
        _ = x * (K * A) := by ring
    exact le_of_mul_le_mul_left h8 h0
  have h7 : Real.exp (4 * h) * e ^ 4 = 1 := by
    rw [he, ← Real.exp_nat_mul, ← Real.exp_add]
    have h8 : 4 * h + ((4 : ℕ) : ℝ) * -h = 0 := by
      push_cast
      ring
    rw [h8, Real.exp_zero]
  calc x = Real.exp (4 * h) * e ^ 4 * x := by rw [h7, one_mul]
    _ = Real.exp (4 * h) * (e ^ 4 * x) := by ring
    _ ≤ Real.exp (4 * h) * (K * A) := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le

/-! ## Small defects -/

/-- **If one copy overlaps well with all copies on every group, then its average over the groups costs little.** -/
theorem hsN_le_hsN_listComp_pairOv {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : X.PosSemidef) (r : Fin t) {l : List (Finset (Fin n))}
    (hl : l.Pairwise Disjoint) (hN : ∀ g ∈ l, 0 < Fintype.card (↥g → Fin q)) {b : Finset (Fin n) → ℝ}
    (hb : ∀ g, 0 ≤ b g) {η : ℝ}
    (h : (l.map fun g => b g * ((1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q)) * hsRe X X -
      hsRe X (rowOv t α g r X))).sum ≤ η * hsRe X X) :
    hsN X ≤ Real.exp (4 * (l.length * Real.log 4 + 8 / 3 * Real.log t * η)) * ((((t : ℝ) ^ 2 + 1) ^ 2) ^ l.length *
      hsN (Rqc.listComp (fun g => pairOv t α g r +
        ((Real.exp (-(2 * Real.log t * b g)) : ℝ) : ℂ) • LinearMap.id) l X)) := by
  have ht : 1 ≤ t := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) r.2)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hL : 0 ≤ Real.log t := Real.log_nonneg ht1
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log t := ⟨_, rfl⟩
  rw [← hLdef] at hL ⊢
  obtain ⟨ε, hε⟩ : ∃ ε : Finset (Fin n) → ℝ, ε = fun g => Real.exp (-(2 * L * b g)) := ⟨_, rfl⟩
  have hε0 : ∀ g, 0 ≤ ε g := fun g => by rw [hε]; exact (Real.exp_pos _).le
  have hε1 : ∀ g, ε g ≤ 1 := fun g => by
    rw [hε]
    refine Real.exp_le_one_iff.2 ?_
    have h1 := mul_nonneg hL (hb g)
    linarith only [h1]
  have hεg : ∀ g, Real.exp (-(2 * L * b g)) = ε g := fun g => by rw [hε]
  simp only [hεg]
  have hgram := gramTriple_listComp hX r hε0 l
  have hsum : ∀ l' : List (Finset (Fin n)),
      (l'.map fun g => (Real.log 4 + 8 / 3 * L * b g * (1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q))) * hsRe X X -
        8 / 3 * L * b g * hsRe X (rowOv t α g r X)).sum = l'.length * Real.log 4 * hsRe X X +
      8 / 3 * L * (l'.map fun g => b g * ((1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q)) * hsRe X X -
        hsRe X (rowOv t α g r X))).sum := by
    intro l'
    induction l' with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    | cons g l' ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring
  have h8 : 0 ≤ 8 / 3 * L := by positivity
  have hJ := Rqc.exp_mul_le_hsRe_listComp (R := fun g => rowOv t α g r) (l := l) (a := fun _ => Real.log 4)
    (w := fun g => 8 / 3 * L * b g) (c := fun g => 1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q)) (ε := ε)
    (h := l.length * Real.log 4 + 8 / 3 * L * η) (X := X)
    (fun g _ Y Z => trace_rowOv g r Y Z)
    (fun g hg g' hg' Y => by
      rcases eq_or_disjoint_of_mem hl hg hg' with h' | h'
      · subst h'
        rfl
      · exact rowOv_comm h' r r Y)
    (fun g _ Y => hsRe_rowOv_nonneg g r Y) (fun g hg Y => hsRe_rowOv_le (hN g hg) r Y)
    (fun g _ x hx0 hxc => by
      have h1 : (1 : ℝ) ≤ 1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q) :=
        le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 ht1) (Nat.cast_nonneg _))
      rw [← hεg]
      exact exp_neg_defect_le hL (hb g) h1 hx0 hxc)
    ((le_of_eq (hsum l)).trans (by
      have h1 := mul_le_mul_of_nonneg_left h h8
      rw [add_mul]
      linarith only [h1]))
  exact le_exp_mul_of_sq_le (Rqc.hsRe_self_nonneg X) (Rqc.hsRe_self_nonneg _) (Rqc.hsRe_self_nonneg _)
    (by positivity) hJ (Rqc.sq_hsRe_le_mul _ _) hgram.sq_hsRe_le (hsN_listComp_allOv_le hε0 hε1 l X)

/-! ## The averages of the first copy -/

section FirstCopy

variable {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

local notation "MatI" => Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ
local notation "RefF" => ((Fin t → Reg n q) × α)

/-- The contraction of the first row copy with the first column copy is a conditional expectation. -/
theorem isCondExp_pairOv_zero (g : Finset (Fin n)) : Rqc.IsCondExp (pairOv (q := q) (t + 1) α g 0) := by
  rw [← pullMap_firstCopy_eq_pairOv]
  exact (isCondExp_regionCE (q := q) 1 0 RefF g).pullMap (firstCopyEquiv t α)

/-- The averages of the first copy over disjoint regions commute. -/
theorem pairOv_zero_comm {A g : Finset (Fin n)} (h : Disjoint A g) (X : MatI) :
    pairOv (t + 1) α A 0 (pairOv (t + 1) α g 0 X) = pairOv (t + 1) α g 0 (pairOv (t + 1) α A 0 X) := by
  have h1 : pairOv (q := q) (t + 1) α A 0 ∘ₗ pairOv (t + 1) α g 0 =
      pairOv (t + 1) α g 0 ∘ₗ pairOv (t + 1) α A 0 := by
    rw [← pullMap_firstCopy_eq_pairOv, ← pullMap_firstCopy_eq_pairOv, ← Rqc.pullMap_comp, ← Rqc.pullMap_comp,
      regionCE_comm_of_disjoint 1 0 RefF h]
  exact LinearMap.congr_fun h1 X

/-- The averages of the first copy over the blocks of a list. -/
theorem pullMap_partCE_eq_listComp {L : List (Finset (Fin n))} (hL : L.Pairwise Disjoint) (X : MatI) :
    Rqc.pullMap (firstCopyEquiv t α) (partCE 1 RefF L) X =
      Rqc.listComp (fun g => pairOv (t + 1) α g 0) L X := by
  induction L generalizing X with
  | nil => exact Rqc.submatrix_symm_submatrix (firstCopyEquiv t α) X
  | cons A L ih =>
    obtain ⟨hA, hL⟩ := List.pairwise_cons.1 hL
    have h1 : Rqc.pullMap (firstCopyEquiv t α) (partCE 1 RefF (A :: L)) X =
        Rqc.pullMap (firstCopyEquiv t α) (partCE 1 RefF L) (pairOv (t + 1) α A 0 X) := by
      rw [← pullMap_firstCopy_eq_pairOv]
      exact LinearMap.congr_fun (Rqc.pullMap_comp (firstCopyEquiv t α) (partCE 1 RefF L) (regionCE 1 0 RefF A)) X
    rw [h1, ih hL, Rqc.listComp_cons]
    exact (Rqc.comm_listComp (fun g hg Y => pairOv_zero_comm (hA g hg) Y) X).symm

/-- **The average of the first copy over the register** is the product of the averages over the groups. -/
theorem pullMap_haarCE_eq_listComp {P : List (Finset (Fin n))} (hP : ValidP P) (X : MatI) :
    Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 RefF) X = Rqc.listComp (fun g => pairOv (t + 1) α g 0) P X := by
  rw [← pullMap_partCE_eq_listComp hP.1, Rqc.pullMap_apply, Rqc.pullMap_apply, partCE_one_copy RefF hP]

/-- Averages of the first copy away from `A` keep an operator fixed that is fixed by the average over `A`. -/
theorem regionCE_listComp_pairOv {A : Finset (Fin n)} {l : List (Finset (Fin n))} (h : ∀ g ∈ l, Disjoint g A) {X : MatI}
    (hX : regionCE (t + 1) 0 α A X = X) :
    regionCE (t + 1) 0 α A (Rqc.listComp (fun g => pairOv (t + 1) α g 0) l X) =
      Rqc.listComp (fun g => pairOv (t + 1) α g 0) l X := by
  induction l with
  | nil => exact hX
  | cons g l ih =>
    rw [Rqc.listComp_cons, ← pullMap_firstCopy_eq_pairOv]
    exact regionCE_firstCopy_region_fix t α (h g List.mem_cons_self)
      (ih fun g' hg' => h g' (List.mem_cons_of_mem g hg'))

/-- The blocks inside a group cover the group. -/
theorem GroupState.blockCover (S : GroupState n) {g : Finset (Fin n)} (hg : g ∈ S.groups) :
    BlockCover g (S.blocks.filter fun A => decide (A ⊆ g)) where
  disjoint := S.validP_blocks.1.sublist List.filter_sublist
  mem_iff x := by
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := S.validP_blocks.2 x
      refine ⟨A, List.mem_filter.2 ⟨hA, decide_eq_true ?_⟩, hxA⟩
      rcases S.subset_or_disjoint hA hg with h | h
      · exact h
      · exact absurd hx (Finset.disjoint_left.1 h hxA)
    · rintro ⟨A, hA, hxA⟩
      exact of_decide_eq_true (List.mem_filter.1 hA).2 hxA

/-- For an operator fixed by the averages over the blocks inside `g`, the average of the first copy over `g` is at least
`(t + 1)^(-2 r)` times the operator, where `r` is the number of these blocks. -/
theorem posSemidef_pairOv_sub_smul (S : GroupState n) {g : Finset (Fin n)} (hg : g ∈ S.groups) {V : MatI}
    (hV : V.PosSemidef) (hfix : ∀ A ∈ S.blocks, A ⊆ g → regionCE (t + 1) 0 α A V = V) :
    (pairOv (t + 1) α g 0 V -
      ((Real.exp (-(2 * Real.log ((t + 1 : ℕ) : ℝ) * blockCount S g)) : ℝ) : ℂ) • V).PosSemidef := by
  have hcov := S.blockCover hg
  have h1 := posSemidef_firstCopy_part_sub t α hcov.disjoint hV fun A hA =>
    hfix A (List.mem_filter.1 hA).1 (hcov.subset hA)
  have h2 : Rqc.pullMap (firstCopyEquiv t α) (partCE 1 RefF (S.blocks.filter fun A => decide (A ⊆ g))) V =
      pairOv (t + 1) α g 0 V := by
    rw [← pullMap_firstCopy_eq_pairOv, Rqc.pullMap_apply, Rqc.pullMap_apply, partCE_one_copy_region hcov]
  have h3 : nBlocks (S.blocks.filter fun A => decide (A ⊆ g)) = blockCount S g := rfl
  rw [h2, h3, Rqc.real_smul_eq] at h1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-(2 * Real.log ((t + 1 : ℕ) : ℝ) * blockCount S g)) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; exact (Real.exp_pos _).le
  have hd : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos t)
  have h4 : ε * (((t + 1 : ℕ) : ℝ) ^ 2) ^ blockCount S g = 1 := by
    have h5 : (((t + 1 : ℕ) : ℝ) ^ 2) ^ blockCount S g =
        Real.exp (2 * Real.log ((t + 1 : ℕ) : ℝ) * blockCount S g) := by
      have h6 : 2 * Real.log ((t + 1 : ℕ) : ℝ) * blockCount S g =
          ((2 * blockCount S g : ℕ) : ℝ) * Real.log ((t + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [h6, Real.exp_nat_mul, Real.exp_log hd, pow_mul]
    rw [h5, hε, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h6 := h1.smul (Complex.zero_le_real.2 hε0)
  rw [smul_sub, smul_smul, ← Complex.ofReal_mul, h4, Complex.ofReal_one, one_smul] at h6
  rw [← hε]
  exact h6

/-- The average of the first copy over a region of dimension `N` is at least `N⁻²` times the identity. -/
theorem posSemidef_smul_pairOv_sub (hq : 1 ≤ q) (g : Finset (Fin n)) {V : MatI} (hV : V.PosSemidef) :
    ((((q : ℝ) ^ (2 * g.card * 1) : ℝ) : ℂ) • pairOv (t + 1) α g 0 V - V).PosSemidef := by
  have h1 := Rqc.cpLe_pullMap (firstCopyEquiv t α)
    (relIdx_id_cpLe (q := q) (t := 1) (k := 1) RefF hq le_rfl (W := g) (b := g.card) le_rfl)
  rw [Rqc.pullMap_id, Rqc.pullMap_smul, pullMap_firstCopy_eq_pairOv] at h1
  exact h1.posSemidef_sub_apply hV

/-- **The averages over the large groups and over all groups.** -/
theorem posSemidef_listComp_pairOv_sub (hq : 1 ≤ q) (S : GroupState n) {X : MatI} (hX : X.PosSemidef)
    (hfix : ∀ A ∈ S.blocks, regionCE (t + 1) 0 α A X = X) {ε : Finset (Fin n) → ℝ}
    (hε : ∀ g, ε g = Real.exp (-(2 * Real.log ((t + 1 : ℕ) : ℝ) * blockCount S g))) {l : List (Finset (Fin n))}
    (hl : l.Sublist S.groups) :
    (Rqc.listComp (fun g => pairOv (t + 1) α g 0 + (ε g : ℂ) • LinearMap.id)
        (l.filter fun g : Finset (Fin n) => decide (4 * (t + 1) ^ 2 ≤ Fintype.card (↥g → Fin q))) X).PosSemidef ∧
      (Rqc.listComp (fun g => pairOv (t + 1) α g 0) l X).PosSemidef ∧
      (((((2 * ((t + 1 : ℕ) : ℝ)) ^ 4) ^ nBlocks l : ℝ) : ℂ) • Rqc.listComp (fun g => pairOv (t + 1) α g 0) l X -
        Rqc.listComp (fun g => pairOv (t + 1) α g 0 + (ε g : ℂ) • LinearMap.id)
          (l.filter fun g : Finset (Fin n) => decide (4 * (t + 1) ^ 2 ≤ Fintype.card (↥g → Fin q))) X).PosSemidef := by
  induction l with
  | nil =>
    refine ⟨hX, hX, ?_⟩
    have h1 : nBlocks ([] : List (Finset (Fin n))) = 0 := rfl
    rw [h1, pow_zero, Complex.ofReal_one, one_smul]
    change (X - X).PosSemidef
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  | cons g l ih =>
    have hg : g ∈ S.groups := hl.subset List.mem_cons_self
    have hdisj : ∀ g' ∈ l, Disjoint g g' := (List.pairwise_cons.1 (S.validP_groups.1.sublist hl)).1
    obtain ⟨hU, hV, hUV⟩ := ih ((List.sublist_cons_self g l).trans hl)
    obtain ⟨V, hVdef⟩ : ∃ V : MatI, V = Rqc.listComp (fun g => pairOv (t + 1) α g 0) l X := ⟨_, rfl⟩
    obtain ⟨U, hUdef⟩ : ∃ U : MatI, U = Rqc.listComp (fun g => pairOv (t + 1) α g 0 + (ε g : ℂ) • LinearMap.id)
      (l.filter fun g : Finset (Fin n) => decide (4 * (t + 1) ^ 2 ≤ Fintype.card (↥g → Fin q))) X := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((2 * ((t + 1 : ℕ) : ℝ)) ^ 4) ^ nBlocks l := ⟨_, rfl⟩
    have hVfix : ∀ A ∈ S.blocks, A ⊆ g → regionCE (t + 1) 0 α A V = V := fun A hA hAg => by
      rw [hVdef]
      exact regionCE_listComp_pairOv (fun g' hg' => (Finset.disjoint_of_subset_left hAg (hdisj g' hg')).symm)
        (hfix A hA)
    rw [← hUdef] at hU
    rw [← hVdef] at hV
    rw [← hUdef, ← hVdef, ← hC] at hUV
    have hd : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.succ_pos t)
    have hC0 : 0 ≤ C := by rw [hC]; positivity
    have hE := isCondExp_pairOv_zero (q := q) (t := t) (α := α) g
    have hEV : (pairOv (t + 1) α g 0 V).PosSemidef := hE.posSemidef V hV
    have hEU : (pairOv (t + 1) α g 0 U).PosSemidef := hE.posSemidef U hU
    have hcard : Fintype.card (↥g → Fin q) = q ^ g.card := by simp
    rw [Rqc.listComp_cons, ← hVdef, nBlocks_cons, pow_add, ← hC]
    by_cases hlarge : 4 * (t + 1) ^ 2 ≤ Fintype.card (↥g → Fin q)
    · -- a large group
      have hg0 : g ≠ ∅ := by
        rintro rfl
        rw [hcard, Finset.card_empty, pow_zero] at hlarge
        have h1 : 1 ≤ (t + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
        linarith only [h1, hlarge]
      have hfil : (g :: l).filter (fun g : Finset (Fin n) => decide (4 * (t + 1) ^ 2 ≤ Fintype.card (↥g → Fin q))) =
          g :: l.filter fun g : Finset (Fin n) => decide (4 * (t + 1) ^ 2 ≤ Fintype.card (↥g → Fin q)) :=
        List.filter_cons_of_pos (decide_eq_true hlarge)
      rw [hfil, Rqc.listComp_cons, ← hUdef, ite_eq_right hg0, pow_one]
      have hε0 : 0 ≤ ε g := by rw [hε]; exact (Real.exp_pos _).le
      have h3 := posSemidef_pairOv_sub_smul S hg hV hVfix
      rw [← hε] at h3
      have hK : 2 ≤ (2 * ((t + 1 : ℕ) : ℝ)) ^ 4 := by
        have h4 : (2 : ℝ) ≤ 2 * ((t + 1 : ℕ) : ℝ) := by linarith only [hd]
        exact h4.trans (le_self_pow₀ (one_le_two.trans h4) (by norm_num))
      obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (2 * ((t + 1 : ℕ) : ℝ)) ^ 4 := ⟨_, rfl⟩
      rw [← hKdef] at hK ⊢
      have hCK : 0 ≤ C * K - 2 * C := by
        have h4 := mul_le_mul_of_nonneg_left hK hC0
        linarith only [h4]
      have hstep : (pairOv (t + 1) α g 0 + (ε g : ℂ) • LinearMap.id : MatI →ₗ[ℂ] MatI) U =
          pairOv (t + 1) α g 0 U + (ε g : ℂ) • U := rfl
      rw [hstep]
      refine ⟨hEU.add (hU.smul (Complex.zero_le_real.2 hε0)), hEV, ?_⟩
      have h1 := hE.posSemidef _ hUV
      rw [map_sub, map_smul] at h1
      have h5 := ((h1.add (hUV.smul (Complex.zero_le_real.2 hε0))).add (h3.smul (Complex.zero_le_real.2 hC0))).add
        (hEV.smul (Complex.zero_le_real.2 hCK))
      obtain ⟨V', hV'⟩ : ∃ V' : MatI, V' = pairOv (t + 1) α g 0 V := ⟨_, rfl⟩
      obtain ⟨U', hU'⟩ : ∃ U' : MatI, U' = pairOv (t + 1) α g 0 U := ⟨_, rfl⟩
      rw [← hV', ← hU'] at h5 ⊢
      have h6 : ((C * K : ℝ) : ℂ) • V' - (U' + (ε g : ℂ) • U) = (C : ℂ) • V' - U' + (ε g : ℂ) • ((C : ℂ) • V - U) +
          (C : ℂ) • (V' - (ε g : ℂ) • V) + ((C * K - 2 * C : ℝ) : ℂ) • V' := by
        push_cast
        module
      rw [h6]
      exact h5
    · -- a small group
      have hfil : (g :: l).filter (fun g : Finset (Fin n) => decide (4 * (t + 1) ^ 2 ≤ Fintype.card (↥g → Fin q))) =
          l.filter fun g : Finset (Fin n) => decide (4 * (t + 1) ^ 2 ≤ Fintype.card (↥g → Fin q)) :=
        List.filter_cons_of_neg fun h => hlarge (of_decide_eq_true h)
      rw [hfil, ← hUdef]
      refine ⟨hU, hEV, ?_⟩
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (q : ℝ) ^ (2 * g.card * 1) := ⟨_, rfl⟩
      obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((2 * ((t + 1 : ℕ) : ℝ)) ^ 4) ^ (if g = ∅ then 0 else 1) := ⟨_, rfl⟩
      have hMK : M ≤ K := by
        rw [hM, hK]
        by_cases hg0 : g = ∅
        · rw [ite_eq_left hg0, hg0, Finset.card_empty, Nat.mul_zero, Nat.zero_mul, pow_zero, pow_zero]
        · rw [ite_eq_right hg0, pow_one]
          have h1 : (q : ℝ) ^ g.card ≤ 4 * ((t + 1 : ℕ) : ℝ) ^ 2 := by
            rw [hcard] at hlarge
            exact_mod_cast (not_le.1 hlarge).le
          calc (q : ℝ) ^ (2 * g.card * 1) = ((q : ℝ) ^ g.card) ^ 2 := by ring
            _ ≤ (4 * ((t + 1 : ℕ) : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = (2 * ((t + 1 : ℕ) : ℝ)) ^ 4 := by ring
      have h1 := posSemidef_smul_pairOv_sub hq g hV
      rw [← hM] at h1
      rw [← hK]
      have hCK : 0 ≤ C * K - C * M := sub_nonneg.2 (mul_le_mul_of_nonneg_left hMK hC0)
      have h5 := (hUV.add (h1.smul (Complex.zero_le_real.2 hC0))).add (hEV.smul (Complex.zero_le_real.2 hCK))
      obtain ⟨V', hV'⟩ : ∃ V' : MatI, V' = pairOv (t + 1) α g 0 V := ⟨_, rfl⟩
      rw [← hV'] at h5 ⊢
      have h6 : ((C * K : ℝ) : ℂ) • V' - U = (C : ℂ) • V - U + (C : ℂ) • ((M : ℂ) • V' - V) +
          ((C * K - C * M : ℝ) : ℂ) • V' := by
        push_cast
        module
      rw [h6]
      exact h5

/-- The squared norm of the product over the large groups, compared with the average of the first copy over the
register. -/
theorem hsN_listComp_largeGroups_le (hq : 1 ≤ q) (S : GroupState n) {X : MatI} (hX : X.PosSemidef)
    (hfix : ∀ A ∈ S.blocks, regionCE (t + 1) 0 α A X = X) :
    hsN (Rqc.listComp (fun g => pairOv (t + 1) α g 0 +
        ((Real.exp (-(2 * Real.log ((t + 1 : ℕ) : ℝ) * blockCount S g)) : ℝ) : ℂ) • LinearMap.id)
          (largeGroups q (t + 1) S) X) ≤
      (((2 * ((t + 1 : ℕ) : ℝ)) ^ 4) ^ nBlocks S.groups) ^ 2 *
        hsN (Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 RefF) X) := by
  obtain ⟨h1, h2, h3⟩ := posSemidef_listComp_pairOv_sub hq S hX hfix
    (ε := fun g => Real.exp (-(2 * Real.log ((t + 1 : ℕ) : ℝ) * blockCount S g))) (fun _ => rfl)
    (List.Sublist.refl S.groups)
  have h4 : ∀ (c : ℝ) (Z : MatI), hsN ((c : ℂ) • Z) = c ^ 2 * hsN Z := fun c Z => by
    change hsRe _ _ = _ * hsRe _ _
    rw [Rqc.hsRe_smul_left, Rqc.hsRe_smul_right]
    ring
  rw [pullMap_haarCE_eq_listComp S.validP_groups, ← h4]
  exact hsN_le_of_sub h1 (h2.smul (Complex.zero_le_real.2 (by positivity))) h3

end FirstCopy

end StrongKDesign

end
