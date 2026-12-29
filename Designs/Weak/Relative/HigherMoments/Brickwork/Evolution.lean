import Designs.Weak.Relative.HigherMoments.Brickwork.IntervalGap
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Two brickwork layers remove a constant fraction of the cuts

The state of the argument is a pair `Ac ⊆ Af` of finite sets of groups of `ℓ` consecutive cuts. `pairNorm Ac Af W` is
the squared norm of `W` after the Haar averages over the blocks between the cuts of `Af` and the projections to degree
at most `s` over the blocks between the cuts of `Ac`. This file bounds `pairNorm` after two more layers (`twoLayers`) by
its values for smaller sets.

## Main results

* **`hsN_layerCE_le_exp`** (one round): if `‖Q_s(A') W‖² ≤ exp (b + x |A'|)` for all `A' ⊆ A`, then one more layer after
  `Q_s(A) W` gives at most `exp (b + β x |A|)`, `β = (1 + ρ)/2`, if `b_{s+1}² exp x ≤ ρ`;
* `pairNorm_coarse`, `pairNorm_fine`: the round for the sets `Ac` and `Af`;
* **`pairNorm_step`**: `2 r` periods turn the bound `exp (b + u |Ac| + v |Af|)` into
  `exp (b + 3 (u β^r + v r) |Ac| + 3 v β^r |Af|)`.

## Proof idea for one round

Choose at least half of the groups of `A` such that any two chosen groups are separated by a group that was not chosen.
By `hsN_innerCE_le`, the layer inside the interval around a chosen group gives a convex combination: with weight
`1 - b_{s+1}²` the group is deleted, with weight `b_{s+1}²` it stays. The intervals of different chosen groups are
disjoint, so these steps can be carried out one after another.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign ChainCuts

variable {n q s t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## One round -/

section Round

variable {ℓ i p p' : ℕ} {A T : Finset ℕ}

/-- `(1 - d) exp (-x) + d ≤ exp (-(1 - ρ) x)`, if `d exp x ≤ ρ`. -/
theorem convex_exp_le {d x ρ : ℝ} (hx : 0 ≤ x) (hd0 : 0 ≤ d) (hd : d * Real.exp x ≤ ρ) :
    (1 - d) * Real.exp (-x) + d ≤ Real.exp (-((1 - ρ) * x)) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith only [this]
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : ρ * x + 1 ≤ Real.exp (ρ * x) := Real.add_one_le_exp _
  have h4 : Real.exp (-((1 - ρ) * x)) = Real.exp (-x) * Real.exp (ρ * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 : (1 - d) * Real.exp (-x) + d = Real.exp (-x) * (1 + d * (Real.exp x - 1)) := by
    have : Real.exp (-x) * (1 + d * (Real.exp x - 1)) =
        Real.exp (-x) + d * (Real.exp (-x) * Real.exp x) - d * Real.exp (-x) := by ring
    rw [this, h2]
    ring
  have h6 : Real.exp x - 1 ≤ x * Real.exp x := by
    have h7 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rw [h2] at h7
    linarith only [h7]
  have h8 : d * (Real.exp x - 1) ≤ ρ * x := by
    calc d * (Real.exp x - 1) ≤ d * (x * Real.exp x) := mul_le_mul_of_nonneg_left h6 hd0
      _ = d * Real.exp x * x := by ring
      _ ≤ ρ * x := mul_le_mul_of_nonneg_right hd hx
  rw [h4, h5]
  exact mul_le_mul_of_nonneg_left (by linarith only [h3, h8]) (Real.exp_pos _).le

/-- The interval around the group `g`: its block for the cuts of the groups in `R`. -/
def trialBlock (n ℓ i p : ℕ) (hn : 1 ≤ n) (R : Finset ℕ) (g : ℕ) : Finset (Fin n) :=
  blockAt (zone ℓ i R ∩ cellCuts p) (trialSite n ℓ (2 * i) hn g)

variable (s t α) in
/-- The projections to degree at most `s` in the intervals around the groups in `L`. -/
def lowTrial (p i ℓ : ℕ) (hn : 1 ≤ n) (R : Finset ℕ) (L : List ℕ) : MatA →ₗ[ℂ] MatA :=
  Rqc.listComp (fun g => regionLow s t (trialBlock n ℓ i p hn R g) α) L

variable (q t α) in
/-- The averages over the cells of layer `p'` inside the intervals around the groups in `L`. -/
def innerTrial (p p' i ℓ : ℕ) (hn : 1 ≤ n) (R : Finset ℕ) (L : List ℕ) : MatA →ₗ[ℂ] MatA :=
  Rqc.listComp (fun g => innerCE q t α p' (trialBlock n ℓ i p hn R g)) L

theorem trialBlock_eq_or_disjoint (hn : 1 ≤ n) (R : Finset ℕ) (g h : ℕ) :
    trialBlock n ℓ i p hn R g = trialBlock n ℓ i p hn R h ∨
      Disjoint (trialBlock n ℓ i p hn R g) (trialBlock n ℓ i p hn R h) := blockAt_eq_or_disjoint _ _ _

theorem trialBlock_nested (hn : 1 ≤ n) (R : Finset ℕ) (g h : ℕ) :
    trialBlock n ℓ i p hn R g ⊆ trialBlock n ℓ i p hn R h ∨
      Disjoint (trialBlock n ℓ i p hn R g) (trialBlock n ℓ i p hn R h) :=
  (trialBlock_eq_or_disjoint hn R g h).imp_left fun h => h.subset

theorem lowTrial_comm (hn : 1 ≤ n) (R : Finset ℕ) (L : List ℕ) : ∀ g ∈ L, ∀ h ∈ L, ∀ X : MatA,
    regionLow s t (trialBlock n ℓ i p hn R g) α (regionLow s t (trialBlock n ℓ i p hn R h) α X) =
      regionLow s t (trialBlock n ℓ i p hn R h) α (regionLow s t (trialBlock n ℓ i p hn R g) α X) :=
  fun g _ h _ => regionLow_regionLow_comm (trialBlock_nested hn R h g)

/-- After the deletion of the groups `D` the operator is fixed by the projections for the remaining groups. -/
theorem hsN_lowTrial_le (hq : 1 ≤ q) (hn : 1 ≤ n) (hℓ : 4 * i + 1 ≤ ℓ) {R : Finset ℕ} {D : List ℕ}
    (hR : R ⊆ A \ D.toFinset) (W : MatA) :
    hsN (lowTrial s t α p i ℓ hn R D (cutProj s t α (zone ℓ i A ∩ cellCuts p) W)) ≤
      hsN (cutProj s t α (zone ℓ i (A \ D.toFinset) ∩ cellCuts p) W) := by
  have hQ := isHSProjection_cutProj (n := n) (q := q) (s := s) (t := t) (α := α) (zone ℓ i A ∩ cellCuts p)
  have hG : Rqc.IsHSProjection (lowTrial (q := q) s t α p i ℓ hn R D) :=
    Rqc.isHSProjection_listComp (fun _ _ => isHSProjection_regionLow) (lowTrial_comm hn R D)
  have hRA : ∀ c ∈ zone ℓ i R ∩ cellCuts p, c < n → c ∈ zone ℓ i A ∩ cellCuts p := fun c hc _ =>
    ⟨zone_mono (hR.trans Finset.sdiff_subset) hc.1, hc.2⟩
  have hcomm : ∀ X : MatA, lowTrial s t α p i ℓ hn R D (cutProj s t α (zone ℓ i A ∩ cellCuts p) X) =
      cutProj s t α (zone ℓ i A ∩ cellCuts p) (lowTrial s t α p i ℓ hn R D X) := fun X =>
    (Rqc.comm_listComp (F := cutProj s t α (zone ℓ i A ∩ cellCuts p)) (fun g _ Y =>
      (regionLow_cutProj_comm (fun x => blockAt_subset_or_disjoint hRA x _) Y).symm) X).symm
  refine (Rqc.isHSProjection_comp_of_comm hG hQ hcomm).hsN_le_of_range (isHSProjection_cutProj _) (fun X => ?_) W
  rw [LinearMap.comp_apply]
  refine cutProj_eq_self_iff.2 fun x => ?_
  rcases blockAt_zone_sdiff (ℓ := ℓ) (i := i) (p := p) hn (le_refl (2 * i)) (by omega) hR x with h | ⟨g, hg, h⟩
  · refine regionLow_eq_self_of_subset hq h (cutProj_eq_self_iff.1 ?_ x)
    rw [← hcomm, hQ.idem]
  · refine regionLow_eq_self_of_subset hq h ?_
    exact (Rqc.listComp_eq_self_iff (fun _ _ => isHSProjection_regionLow) (lowTrial_comm hn R D) _).1
      (hG.idem _) g (List.mem_toFinset.1 (Finset.mem_inter.1 hg).1)

/-- The intervals of the chosen groups are treated one after another. -/
theorem hsN_innerTrial_le {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c) (h : BrickworkDegreeDecay q C c)
    (hpp : p + p' = 1) (hn : 1 ≤ n) (hℓ : 4 * i + 2 ≤ ℓ) (hTA : T ⊆ A) (hAn : ∀ g ∈ A, ℓ * g < n)
    (hsep : ∀ g₁ ∈ T, ∀ g₂ ∈ T, g₁ < g₂ → ∃ h ∈ A \ T, g₁ < h ∧ h < g₂) {W : MatA} {b x : ℝ}
    (hV : layerCE n q t α p (cutProj s t α (zone ℓ i A ∩ cellCuts p) W) =
      cutProj s t α (zone ℓ i A ∩ cellCuts p) W)
    (hb : ∀ A' ⊆ A, hsN (cutProj s t α (zone ℓ i A' ∩ cellCuts p) W) ≤ Real.exp (b + x * A'.card)) :
    ∀ L D : List ℕ, (L ++ D).Nodup → (∀ g ∈ L ++ D, g ∈ T) →
      hsN (innerTrial q t α p p' i ℓ hn (A \ T) L (lowTrial s t α p i ℓ hn (A \ T) D
        (cutProj s t α (zone ℓ i A ∩ cellCuts p) W))) ≤
      Real.exp (b + x * (A.card - D.length)) *
        ((1 - degreeNorm q C c (s + 1) ^ 2) * Real.exp (-x) + degreeNorm q C c (s + 1) ^ 2) ^ L.length := by
  set d := degreeNorm q C c (s + 1) ^ 2
  have hd0 : 0 ≤ d := sq_nonneg _
  have hd1 : d ≤ 1 := by
    have h1 : degreeNorm q C c (s + 1) ≤ 1 :=
      (min_le_left _ _).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (brickRate_pos hq).le))
    exact pow_le_one₀ (degreeNorm_nonneg hC _) h1
  set V := cutProj s t α (zone ℓ i A ∩ cellCuts p) W
  have hdisj : ∀ g₁ ∈ T, ∀ g₂ ∈ T, g₁ ≠ g₂ →
      Disjoint (trialBlock n ℓ i p hn (A \ T) g₁) (trialBlock n ℓ i p hn (A \ T) g₂) := by
    intro g₁ h₁ g₂ h₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨g, hg, h1, h2⟩ := hsep g₁ h₁ g₂ h₂ hlt
      exact disjoint_trialBlock hn (by omega) (by omega) (hAn g₂ (hTA h₂)) hg h1 h2
    · obtain ⟨g, hg, h1, h2⟩ := hsep g₂ h₂ g₁ h₁ hlt
      exact (disjoint_trialBlock hn (by omega) (by omega) (hAn g₁ (hTA h₁)) hg h1 h2).symm
  intro L
  induction L with
  | nil =>
    intro D hnd hD
    replace hnd : D.Nodup := hnd
    have hDT : D.toFinset ⊆ T := fun g hg => hD g (List.mem_toFinset.1 hg)
    have h1 := (hsN_lowTrial_le (s := s) (p := p) (by omega) hn (by omega) (Finset.sdiff_subset_sdiff
      (Finset.Subset.refl A) hDT) W).trans (hb _ Finset.sdiff_subset)
    have h2 : ((A \ D.toFinset).card : ℝ) = A.card - D.length := by
      rw [Finset.card_sdiff_of_subset (hDT.trans hTA), List.toFinset_card_of_nodup hnd,
        Nat.cast_sub ((List.toFinset_card_of_nodup hnd) ▸ Finset.card_le_card (hDT.trans hTA))]
    rw [h2] at h1
    rw [List.length_nil, pow_zero, mul_one]
    exact h1
  | cons g L ih =>
    intro D hnd hD
    have hgT : g ∈ T := hD g (by simp)
    have hnd' : (L ++ g :: D).Nodup := (List.perm_middle.nodup_iff).2 hnd
    have hD' : ∀ h ∈ L ++ g :: D, h ∈ T := fun h hh => hD h (List.perm_middle.mem_iff.1 hh)
    have hgL : ∀ h ∈ L, Disjoint (trialBlock n ℓ i p hn (A \ T) g) (trialBlock n ℓ i p hn (A \ T) h) := fun h hh =>
      hdisj g hgT h (hD h (by simp [hh])) (by
        rintro rfl
        exact (List.nodup_cons.1 hnd).1 (List.mem_append_left _ hh))
    have h1 := ih D (List.nodup_cons.1 hnd).2 fun h hh => hD h (List.mem_cons_of_mem g hh)
    have h2 := ih (g :: D) hnd' hD'
    -- the operator before the interval of `g` is treated
    set Y := innerTrial q t α p p' i ℓ hn (A \ T) L (lowTrial s t α p i ℓ hn (A \ T) D V)
    have hfix : innerCE q t α p (trialBlock n ℓ i p hn (A \ T) g) Y = Y := by
      have e1 : ∀ X : MatA, innerCE q t α p (trialBlock n ℓ i p hn (A \ T) g)
          (innerTrial q t α p p' i ℓ hn (A \ T) L X) =
          innerTrial q t α p p' i ℓ hn (A \ T) L (innerCE q t α p (trialBlock n ℓ i p hn (A \ T) g) X) :=
        fun X => Rqc.comm_listComp (F := innerCE q t α p (trialBlock n ℓ i p hn (A \ T) g))
          (fun h hh Z => innerCE_comm (hgL h hh) Z) X
      have e2 : ∀ X : MatA, innerCE q t α p (trialBlock n ℓ i p hn (A \ T) g)
          (lowTrial s t α p i ℓ hn (A \ T) D X) =
          lowTrial s t α p i ℓ hn (A \ T) D (innerCE q t α p (trialBlock n ℓ i p hn (A \ T) g) X) :=
        fun X => Rqc.comm_listComp (F := innerCE q t α p (trialBlock n ℓ i p hn (A \ T) g))
          (fun h _ Z => (regionLow_innerCE_comm (trialBlock_nested hn (A \ T) g h) Z).symm) X
      rw [e1, e2, ← hV, innerCE_layerCE, hV]
    have hlow : regionLow s t (trialBlock n ℓ i p hn (A \ T) g) α Y =
        innerTrial q t α p p' i ℓ hn (A \ T) L (lowTrial s t α p i ℓ hn (A \ T) (g :: D) V) :=
      Rqc.comm_listComp (F := regionLow s t (trialBlock n ℓ i p hn (A \ T) g) α)
        (fun h hh Z => regionLow_innerCE_comm (Or.inr (hgL h hh).symm) Z) _
    have h3 := hsN_innerCE_le (s := s) hq hC hc h hpp (trialSite n ℓ (2 * i) hn g) hfix
    change hsN (innerCE q t α p' (trialBlock n ℓ i p hn (A \ T) g) Y) ≤ _
    refine h3.trans ?_
    change (1 - d) * hsN (regionLow s t (trialBlock n ℓ i p hn (A \ T) g) α Y) + d * hsN Y ≤ _
    rw [hlow]
    refine (add_le_add (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hd1)) (mul_le_mul_of_nonneg_left h1 hd0)).trans
      (le_of_eq ?_)
    have h4 : Real.exp (b + x * (A.card - (g :: D).length)) =
        Real.exp (b + x * (A.card - D.length)) * Real.exp (-x) := by
      rw [← Real.exp_add, List.length_cons]
      congr 1
      push_cast
      ring
    rw [h4, List.length_cons, pow_succ]
    ring

/-- **One round.** If `‖Q_s(A') W‖² ≤ exp (b + x |A'|)` for all `A' ⊆ A`, then one more layer after `Q_s(A) W` gives at
most `exp (b + (1 + ρ)/2 · x |A|)`. -/
theorem hsN_layerCE_le_exp {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c) (h : BrickworkDegreeDecay q C c)
    (hpp : p + p' = 1) (hn : 1 ≤ n) (hℓ : 4 * i + 2 ≤ ℓ) (hAn : ∀ g ∈ A, ℓ * g < n) {W : MatA} {b x ρ : ℝ}
    (hx : 0 ≤ x) (hρ : ρ ≤ 1) (hd : degreeNorm q C c (s + 1) ^ 2 * Real.exp x ≤ ρ)
    (hV : layerCE n q t α p (cutProj s t α (zone ℓ i A ∩ cellCuts p) W) =
      cutProj s t α (zone ℓ i A ∩ cellCuts p) W)
    (hb : ∀ A' ⊆ A, hsN (cutProj s t α (zone ℓ i A' ∩ cellCuts p) W) ≤ Real.exp (b + x * A'.card)) :
    hsN (layerCE n q t α p' (cutProj s t α (zone ℓ i A ∩ cellCuts p) W)) ≤
      Real.exp (b + (1 + ρ) / 2 * x * A.card) := by
  obtain ⟨T, hTA, hcard, hsep⟩ := exists_alternating A
  set V := cutProj s t α (zone ℓ i A ∩ cellCuts p) W
  have h1 := hsN_innerTrial_le hq hC hc h hpp hn hℓ hTA hAn hsep hV hb T.toList [] (by simp [Finset.nodup_toList])
    (by simp)
  have hF : Rqc.IsHSProjection (innerTrial q t α p p' i ℓ hn (A \ T) T.toList) :=
    Rqc.isHSProjection_listComp (fun _ _ => isHSProjection_innerCE _ _) fun g _ h _ X => by
      rcases trialBlock_eq_or_disjoint (ℓ := ℓ) (i := i) (p := p) hn (A \ T) g h with e | e
      · rw [e]
      · exact innerCE_comm e X
  have h2 : hsN (layerCE n q t α p' V) ≤ hsN (innerTrial q t α p p' i ℓ hn (A \ T) T.toList V) :=
    (isHSProjection_cutProj (cellCuts p')).hsN_le_of_range hF (fun X =>
      (Rqc.listComp_eq_self_iff (fun _ _ => isHSProjection_innerCE _ _) (fun g _ h _ X => by
        rcases trialBlock_eq_or_disjoint (ℓ := ℓ) (i := i) (p := p) hn (A \ T) g h with e | e
        · rw [e]
        · exact innerCE_comm e X) _).2 fun g _ => innerCE_layerCE X) V
  refine h2.trans (h1.trans ?_)
  set z := (1 - degreeNorm q C c (s + 1) ^ 2) * Real.exp (-x) + degreeNorm q C c (s + 1) ^ 2
  have hd1 : degreeNorm q C c (s + 1) ^ 2 ≤ 1 := by
    have h3 : degreeNorm q C c (s + 1) ≤ 1 :=
      (min_le_left _ _).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (brickRate_pos hq).le))
    exact pow_le_one₀ (degreeNorm_nonneg hC _) h3
  have hz0 : 0 ≤ z := add_nonneg (mul_nonneg (sub_nonneg.2 hd1) (Real.exp_pos _).le) (sq_nonneg _)
  have hz : z ≤ Real.exp (-((1 - ρ) * x)) := convex_exp_le hx (sq_nonneg _) hd
  rw [Finset.length_toList, List.length_nil, Nat.cast_zero, sub_zero]
  calc Real.exp (b + x * A.card) * z ^ T.card
      ≤ Real.exp (b + x * A.card) * Real.exp (-((1 - ρ) * x)) ^ T.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz _) (Real.exp_pos _).le
    _ = Real.exp (b + x * A.card + T.card * -((1 - ρ) * x)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by
        have h4 : (A.card : ℝ) ≤ 2 * T.card := by exact_mod_cast hcard
        have h5 : 0 ≤ (1 - ρ) * x := mul_nonneg (sub_nonneg.2 hρ) hx
        have h6 := mul_le_mul_of_nonneg_left h4 h5
        linarith only [h6])

end Round

/-! ## Pairs of cut sets -/

section Pair

variable (n q t α) in
/-- One period: first layer `p`, then the other layer `p'`. -/
def twoLayers (p p' : ℕ) (W : MatA) : MatA := layerCE n q t α p' (layerCE n q t α p W)

variable (s) in
/-- The squared norm of `W` after the Haar averages between the cuts of the groups `Af` and the projections to degree at
most `s` between the cuts of the groups `Ac`. The cuts are widened by `2 i`. -/
def pairNorm (p ℓ i : ℕ) (Ac Af : Finset ℕ) (W : MatA) : ℝ :=
  hsN (cutProj 0 t α (zone ℓ i Af ∩ cellCuts p) (cutProj s t α (zone ℓ i Ac ∩ cellCuts p) W))

variable {ℓ i p p' : ℕ} {A Ac Af : Finset ℕ}

theorem zone_cuts_subset {i j : ℕ} {A D : Finset ℕ} (h : A ⊆ D) (hij : i ≤ j) :
    ∀ c ∈ zone ℓ i A ∩ cellCuts p, c < n → c ∈ zone ℓ j D ∩ cellCuts p := by
  rintro c ⟨⟨g, hg, h1, h2⟩, hc⟩ _
  exact ⟨⟨g, h hg, by omega, by omega⟩, hc⟩

theorem spread_cuts_subset : ∀ c ∈ spread (zone ℓ i A) ∩ cellCuts p, c < n → c ∈ zone ℓ (i + 1) A ∩ cellCuts p :=
  fun _ hc _ => ⟨spread_zone_subset ℓ i A hc.1, hc.2⟩

theorem pairNorm_comm {W : MatA} (h : Ac ⊆ Af) : pairNorm s p ℓ i Ac Af W =
    hsN (cutProj s t α (zone ℓ i Ac ∩ cellCuts p) (cutProj 0 t α (zone ℓ i Af ∩ cellCuts p) W)) := by
  rw [pairNorm, ← cutProj_comm (zone_cuts_subset h le_rfl)]

/-- Larger cut sets give a larger norm. -/
theorem pairNorm_mono {W : MatA} (hq : 1 ≤ q) {i j : ℕ} {Bc Bf : Finset ℕ} (hA : Ac ⊆ Af)
    (hc : ∀ c ∈ zone ℓ i Ac ∩ cellCuts p, c < n → c ∈ zone ℓ j Bc ∩ cellCuts p)
    (hf : ∀ c ∈ zone ℓ i Af ∩ cellCuts p, c < n → c ∈ zone ℓ j Bf ∩ cellCuts p) (hB : Bc ⊆ Bf) :
    pairNorm s p ℓ i Ac Af W ≤ pairNorm s p ℓ j Bc Bf W := by
  refine (hsN_cutProj_le_of_subset hq hf _).trans ?_
  rw [← cutProj_comm (s := s) (s' := 0) (fun c hc' hcn => hf c (zone_cuts_subset hA le_rfl c hc' hcn) hcn),
    pairNorm_comm hB]
  exact hsN_cutProj_le_of_subset hq hc _

/-- Before a period only the part of `W` for the widened cuts matters. -/
theorem pairNorm_twoLayers_le {W : MatA} (hq : 1 ≤ q) (hpp : p + p' = 1) (hA : Ac ⊆ Af) :
    pairNorm s p ℓ i Ac Af (twoLayers n q t α p p' W) ≤
      hsN (layerCE n q t α p' (cutProj 0 t α (zone ℓ (i + 1) Af ∩ cellCuts p)
        (cutProj s t α (zone ℓ (i + 1) Ac ∩ cellCuts p) W))) := by
  have h1 : layerCE n q t α p (cutProj 0 t α (zone ℓ (i + 1) Af ∩ cellCuts p)
      (cutProj s t α (zone ℓ (i + 1) Ac ∩ cellCuts p) W)) =
      cutProj 0 t α (zone ℓ (i + 1) Af ∩ cellCuts p) (cutProj s t α (zone ℓ (i + 1) Ac ∩ cellCuts p) W) :=
    cutProj_eq_self_of_subset hq (fun c hc _ => hc.2) ((isHSProjection_cutProj _).idem _)
  have h2 : cutProj 0 t α (zone ℓ i Af ∩ cellCuts p) (cutProj s t α (zone ℓ i Ac ∩ cellCuts p)
      (twoLayers n q t α p p' W)) = cutProj s t α (zone ℓ i Ac ∩ cellCuts p) (cutProj 0 t α (zone ℓ i Af ∩ cellCuts p)
        (layerCE n q t α p' (cutProj 0 t α (zone ℓ (i + 1) Af ∩ cellCuts p)
          (cutProj s t α (zone ℓ (i + 1) Ac ∩ cellCuts p) W)))) := by
    rw [twoLayers, ← cutProj_layers hq hpp spread_cuts_subset W, ← cutProj_comm (zone_cuts_subset hA le_rfl),
      ← cutProj_layers hq hpp spread_cuts_subset (cutProj s t α (zone ℓ (i + 1) Ac ∩ cellCuts p) W), h1]
  rw [pairNorm, h2]
  exact ((isHSProjection_cutProj _).hsN_le_self _).trans ((isHSProjection_cutProj _).hsN_le_self _)

variable {C c : ℝ} {b u v ρ : ℝ}

/-- **One round for the set `Ac`.** -/
theorem pairNorm_coarse {W : MatA} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c)
    (h : BrickworkDegreeDecay q C c) (hpp : p + p' = 1) (hn : 1 ≤ n) (hℓ : 4 * (i + 1) + 2 ≤ ℓ)
    (hAn : ∀ g ∈ Af, ℓ * g < n) (hA : Ac ⊆ Af)
    (hu : 0 ≤ u) (hρ : ρ ≤ 1) (hd : degreeNorm q C c (s + 1) ^ 2 * Real.exp u ≤ ρ)
    (hb : ∀ A' ⊆ Ac, pairNorm s p ℓ (i + 1) A' Af W ≤ Real.exp (b + u * A'.card)) :
    pairNorm s p ℓ i Ac Af (twoLayers n q t α p p' W) ≤ Real.exp (b + (1 + ρ) / 2 * u * Ac.card) := by
  refine (pairNorm_twoLayers_le (by omega) hpp hA).trans ?_
  have e := cutProj_comm (s := s) (s' := 0) (t := t) (α := α) (q := q) (n := n)
    (zone_cuts_subset (ℓ := ℓ) (p := p) hA (le_refl (i + 1))) W
  rw [← e]
  refine hsN_layerCE_le_exp hq hC hc h hpp hn hℓ (fun g hg => hAn g (hA hg)) hu hρ hd ?_ fun A' hA' => ?_
  · rw [e]
    exact cutProj_eq_self_of_subset (by omega) (fun c hc _ => hc.2) ((isHSProjection_cutProj _).idem _)
  · have h1 := hb A' hA'
    rwa [pairNorm_comm (hA'.trans hA)] at h1

/-- **One round for the set `Af`.** -/
theorem pairNorm_fine {W : MatA} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c)
    (h : BrickworkDegreeDecay q C c) (hpp : p + p' = 1) (hn : 1 ≤ n) (hℓ : 4 * (i + 1) + 2 ≤ ℓ)
    (hAn : ∀ g ∈ Af, ℓ * g < n) (hA : Ac ⊆ Af)
    (hv : 0 ≤ v) (hρ : ρ ≤ 1) (hd : degreeNorm q C c 1 ^ 2 * Real.exp v ≤ ρ)
    (hb : ∀ A', Ac ⊆ A' → A' ⊆ Af → pairNorm s p ℓ (i + 1) Ac A' W ≤ Real.exp (b + v * A'.card)) :
    pairNorm s p ℓ i Ac Af (twoLayers n q t α p p' W) ≤ Real.exp (b + v * Ac.card + (1 + ρ) / 2 * v * Af.card) := by
  refine (pairNorm_twoLayers_le (by omega) hpp hA).trans ?_
  refine hsN_layerCE_le_exp (s := 0) hq hC hc h hpp hn hℓ hAn hv hρ hd ?_ fun A' hA' => ?_
  · exact cutProj_eq_self_of_subset (by omega) (fun c hc _ => hc.2) ((isHSProjection_cutProj _).idem _)
  · have h1 := hb (A' ∪ Ac) Finset.subset_union_right (Finset.union_subset hA' hA)
    refine (hsN_cutProj_le_of_subset (by omega) (zone_cuts_subset Finset.subset_union_left le_rfl) _).trans
      (h1.trans ?_)
    refine Real.exp_le_exp.2 ?_
    have h2 : ((A' ∪ Ac).card : ℝ) ≤ A'.card + Ac.card := by exact_mod_cast Finset.card_union_le A' Ac
    have h3 := mul_le_mul_of_nonneg_left h2 hv
    linarith only [h3]

/-! ## Many rounds -/

theorem half_add_nonneg (hρ0 : 0 ≤ ρ) : 0 ≤ (1 + ρ) / 2 := by linarith only [hρ0]

/-- `r` rounds for the set `Ac`. -/
theorem pairNorm_coarse_iterate {W : MatA} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c)
    (h : BrickworkDegreeDecay q C c) (hpp : p + p' = 1) (hn : 1 ≤ n) (hAn : ∀ g ∈ Af, ℓ * g < n)
    (hu : 0 ≤ u) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hd : degreeNorm q C c (s + 1) ^ 2 * Real.exp u ≤ ρ) (r : ℕ) :
    ∀ i, 4 * (i + r) + 2 ≤ ℓ → ∀ Ac ⊆ Af,
      (∀ A' ⊆ Ac, pairNorm s p ℓ (i + r) A' Af W ≤ Real.exp (b + u * A'.card)) →
      pairNorm s p ℓ i Ac Af ((twoLayers n q t α p p')^[r] W) ≤ Real.exp (b + ((1 + ρ) / 2) ^ r * u * Ac.card) := by
  have hβ0 := half_add_nonneg hρ0
  have hβ1 : (1 + ρ) / 2 ≤ 1 := by linarith only [hρ]
  induction r with
  | zero =>
    intro i _ Ac _ hb
    rw [pow_zero, one_mul]
    exact hb Ac (Finset.Subset.refl _)
  | succ r ih =>
    intro i hℓ Ac hA hb
    rw [Function.iterate_succ_apply', pow_succ']
    have h1 : ((1 + ρ) / 2) ^ r * u ≤ u := mul_le_of_le_one_left hu (pow_le_one₀ hβ0 hβ1)
    have h2 := pairNorm_coarse (i := i) hq hC hc h hpp hn (by omega) hAn hA (mul_nonneg (pow_nonneg hβ0 r) hu) hρ
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (sq_nonneg _)).trans hd) fun A' hA' =>
        ih (i + 1) (by omega) A' (hA'.trans hA) fun A'' hA'' => by
          rw [show i + 1 + r = i + (r + 1) by omega]
          exact hb A'' (hA''.trans hA')
    rwa [← mul_assoc] at h2

/-- `r` rounds for the set `Af`. -/
theorem pairNorm_fine_iterate {W : MatA} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c)
    (h : BrickworkDegreeDecay q C c) (hpp : p + p' = 1) (hn : 1 ≤ n) (hv : 0 ≤ v) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1)
    (hd : degreeNorm q C c 1 ^ 2 * Real.exp v ≤ ρ) (r : ℕ) :
    ∀ i, 4 * (i + r) + 2 ≤ ℓ → ∀ Af, Ac ⊆ Af → (∀ g ∈ Af, ℓ * g < n) →
      (∀ A', Ac ⊆ A' → A' ⊆ Af → pairNorm s p ℓ (i + r) Ac A' W ≤ Real.exp (b + v * A'.card)) →
      pairNorm s p ℓ i Ac Af ((twoLayers n q t α p p')^[r] W) ≤
        Real.exp (b + r * v * Ac.card + ((1 + ρ) / 2) ^ r * v * Af.card) := by
  have hβ0 := half_add_nonneg hρ0
  have hβ1 : (1 + ρ) / 2 ≤ 1 := by linarith only [hρ]
  induction r with
  | zero =>
    intro i _ Af hA _ hb
    rw [Nat.cast_zero, zero_mul, zero_mul, add_zero, pow_zero, one_mul]
    exact hb Af hA (Finset.Subset.refl _)
  | succ r ih =>
    intro i hℓ Af hA hAn hb
    rw [Function.iterate_succ_apply', pow_succ']
    have h1 : ((1 + ρ) / 2) ^ r * v ≤ v := mul_le_of_le_one_left hv (pow_le_one₀ hβ0 hβ1)
    have h2 := pairNorm_fine (i := i) (Ac := Ac) (b := b + r * v * Ac.card) hq hC hc h hpp hn (by omega) hAn hA
      (mul_nonneg (pow_nonneg hβ0 r) hv) hρ
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (sq_nonneg _)).trans hd) fun A' hcA' hA' =>
        ih (i + 1) (by omega) A' hcA' (fun g hg => hAn g (hA' hg)) fun A'' hc'' hA'' => by
          rw [show i + 1 + r = i + (r + 1) by omega]
          exact hb A'' hc'' (hA''.trans hA')
    refine h2.trans (Real.exp_le_exp.2 ?_)
    have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) Ac.card)
    push_cast
    linarith only [h3]

/-- **`2 r` periods.** The bound `exp (b + u |Ac| + v |Af|)` for the neighbouring sets gives the bound
`exp (b + 3 (u β^r + r v) |Ac| + 3 v β^r |Af|)`, `β = (1 + ρ)/2`. -/
theorem pairNorm_step {W : MatA} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c)
    (h : BrickworkDegreeDecay q C c) (hpp : p + p' = 1) (hn : 1 ≤ n) {r : ℕ} (hℓ : 8 * r + 2 ≤ ℓ)
    (hA : Ac ⊆ Af) (hAn : ∀ g ∈ Af, ℓ * g < n)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1)
    (hdu : degreeNorm q C c (s + 1) ^ 2 * Real.exp (3 * u) ≤ ρ)
    (hdv : degreeNorm q C c 1 ^ 2 * Real.exp (3 * v) ≤ ρ)
    (hb : ∀ Bc Bf, Bc ⊆ Bf → Bf ⊆ neighbours n ℓ Af →
      pairNorm s p ℓ 0 Bc Bf W ≤ Real.exp (b + (u * Bc.card + v * Bf.card))) :
    pairNorm s p ℓ 0 Ac Af ((twoLayers n q t α p p')^[r + r] W) ≤
      Real.exp (b + (3 * (((1 + ρ) / 2) ^ r * u + r * v) * Ac.card + 3 * (((1 + ρ) / 2) ^ r * v) * Af.card)) := by
  have hwide : ∀ A₁ A₂, A₁ ⊆ A₂ → A₂ ⊆ Af → pairNorm s p ℓ (0 + r + r) A₁ A₂ W ≤
      Real.exp (b + 3 * v * A₂.card + 3 * u * A₁.card) := by
    intro A₁ A₂ h12 h2
    have h3 : ∀ A : Finset ℕ, ∀ c ∈ zone ℓ (0 + r + r) A ∩ cellCuts p, c < n →
        c ∈ zone ℓ 0 (neighbours n ℓ A) ∩ cellCuts p := fun A c hc hcn =>
      ⟨zone_subset_zone_neighbours (by omega) A c hc.1 hcn, hc.2⟩
    refine (pairNorm_mono (by omega) h12 (h3 A₁) (h3 A₂) (neighbours_mono h12)).trans
      ((hb _ _ (neighbours_mono h12) (neighbours_mono h2)).trans (Real.exp_le_exp.2 ?_))
    have h4 : ((neighbours n ℓ A₁).card : ℝ) ≤ 3 * A₁.card := by exact_mod_cast card_neighbours_le n ℓ A₁
    have h5 : ((neighbours n ℓ A₂).card : ℝ) ≤ 3 * A₂.card := by exact_mod_cast card_neighbours_le n ℓ A₂
    have h6 := mul_le_mul_of_nonneg_left h4 hu
    have h7 := mul_le_mul_of_nonneg_left h5 hv
    linarith only [h6, h7]
  rw [Function.iterate_add_apply]
  refine (pairNorm_fine_iterate (b := b + ((1 + ρ) / 2) ^ r * (3 * u) * Ac.card) (v := 3 * v) hq hC hc h hpp hn
    (by positivity) hρ0 hρ hdv r 0 (by omega) Af hA hAn fun A' hcA' hA' => ?_).trans (le_of_eq (congrArg Real.exp ?_))
  · refine (pairNorm_coarse_iterate (b := b + 3 * v * A'.card) (u := 3 * u) hq hC hc h hpp hn
      (fun g hg => hAn g (hA' hg)) (by positivity) hρ0 hρ hdu r (0 + r) (by omega) Ac hcA' fun A'' hA'' =>
        hwide A'' A' (hA''.trans hcA') hA').trans (le_of_eq (congrArg Real.exp ?_))
    ring
  · ring

end Pair

end StrongKDesign

end
