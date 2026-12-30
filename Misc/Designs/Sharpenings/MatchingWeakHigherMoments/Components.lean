import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.Depolarize
import RqcLean.Entropy.Factorization.GapFactor

/-!
# The components of an operator

An operator on `t` copies of `n` sites and a reference is the sum of its components `siteComp B X`, over all sets `B` of sites.

## Main definitions

* `siteComp B X`: the component of `X` that is traceless on every site of `B` and the identity on the sites off `B`.
* `compNorm π B Z = ‖siteComp B (π Z)‖` for a permutation `π` of the copies, and `refNorm Y = ‖depol univ Y‖`.

## Main result

* `hsN_depol_eq_sum_siteComp`: the components are an orthogonal decomposition.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

variable {n q t : ℕ} {α : Type*}

/-- The component of `X` that is traceless on every site of `B` and the identity off `B`. -/
def siteComp (B : Finset (Fin n)) :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  ∑ S ∈ B.powerset, ((-1 : ℂ) ^ S.card) • depol (Bᶜ ∪ S)

/-! ## Alternating sums over subsets -/

/-- An alternating sum over the subsets of `B` vanishes if the terms do not depend on one element of `B`. -/
theorem sum_powerset_alternating {V : Type*} [AddCommGroup V] [Module ℂ V] {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B)
    (g : Finset (Fin n) → V) (hg : ∀ S, g (insert i S) = g S) :
    ∑ S ∈ B.powerset, ((-1 : ℂ) ^ S.card) • g S = 0 := by
  have hB : B = insert i (B.erase i) := (Finset.insert_erase hi).symm
  rw [hB, Finset.sum_powerset_insert (Finset.notMem_erase i B), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hS' : i ∉ S := fun h => Finset.notMem_erase i B (Finset.mem_powerset.1 hS h)
  rw [hg, Finset.card_insert_of_notMem hS', pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

/-- Möbius inversion on the subsets of `W`. -/
theorem sum_powerset_moebius {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Finset (Fin n)) (g : Finset (Fin n) → V) :
    ∑ B ∈ W.powerset, ∑ S ∈ B.powerset, ((-1 : ℂ) ^ S.card) • g (B \ S) = g W := by
  induction W using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      pow_zero, one_smul, Finset.sdiff_self]
  | insert a W ha ih =>
    have h := ih fun T => g (insert a T)
    refine Eq.trans ?_ h
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B hB => ?_
    have haB : a ∉ B := fun h => ha (Finset.mem_powerset.1 hB h)
    rw [Finset.sum_powerset_insert haB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => haB (Finset.mem_powerset.1 hS h)
    have e1 : insert a B \ S = insert a (B \ S) := Finset.insert_sdiff_of_notMem _ haS
    have e2 : insert a B \ insert a S = B \ S := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1.resolve_left fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, fun h => h.elim (fun h => haB (by rw [← h]; exact h1)) h2⟩
    show _ = ((-1 : ℂ) ^ S.card) • g (insert a (B \ S))
    rw [e1, e2, Finset.card_insert_of_notMem haS, pow_succ, mul_neg_one, neg_smul]
    abel

/-! ## Rules for `siteComp` and `depol` -/

theorem siteComp_apply (B : Finset (Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    siteComp B X = ∑ S ∈ B.powerset, ((-1 : ℂ) ^ S.card) • depol (Bᶜ ∪ S) X := by
  simp only [siteComp, LinearMap.sum_apply, LinearMap.smul_apply]

theorem depol_siteComp (hq : 1 ≤ q) (V B : Finset (Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    depol V (siteComp B X) = ∑ S ∈ B.powerset, ((-1 : ℂ) ^ S.card) • depol (V ∪ (Bᶜ ∪ S)) X := by
  rw [siteComp_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, depol_depol hq]

/-- An operator that vanishes when the site `i` is depolarized vanishes when a set of sites with `i` is depolarized. -/
theorem depol_eq_zero_of_site (hq : 1 ≤ q) {W : Finset (Fin n)} {i : Fin n} (hi : i ∈ W)
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : depol {i} Y = 0) : depol W Y = 0 := by
  have e : W ∪ {i} = W := Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hi)
  have h := depol_depol hq W {i} Y
  rw [e, hY, map_zero] at h
  exact h.symm

/-- The component on `B` of an operator that is the identity on a site of `B` is zero. -/
theorem siteComp_depol_eq_zero (hq : 1 ≤ q) {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : siteComp B (depol {i} X) = 0 := by
  have h1 : siteComp B (depol {i} X) = ∑ S ∈ B.powerset, ((-1 : ℂ) ^ S.card) • depol ((Bᶜ ∪ S) ∪ {i}) X := by
    rw [siteComp_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [depol_depol hq]
  rw [h1]
  refine sum_powerset_alternating hi (fun S => depol ((Bᶜ ∪ S) ∪ {i}) X) fun S => ?_
  have e : (Bᶜ ∪ insert i S) ∪ {i} = (Bᶜ ∪ S) ∪ {i} := by
    ext k
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  show depol ((Bᶜ ∪ insert i S) ∪ {i}) X = depol ((Bᶜ ∪ S) ∪ {i}) X
  rw [e]

/-- An operator with the sites of `V` depolarized is the sum of its components off `V`. -/
theorem depol_eq_sum_siteComp (V : Finset (Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    depol V X = ∑ B ∈ Vᶜ.powerset, siteComp B X := by
  have h : ∑ B ∈ Vᶜ.powerset, ∑ S ∈ B.powerset, ((-1 : ℂ) ^ S.card) • depol (B \ S)ᶜ X = depol Vᶜᶜ X :=
    sum_powerset_moebius Vᶜ fun T => depol Tᶜ X
  rw [compl_compl] at h
  rw [← h]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [siteComp_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e : (B \ S)ᶜ = Bᶜ ∪ S := by
    ext k
    simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [e]

variable [Fintype α] [DecidableEq α]

/-- The norm of the component of `π Z` on the sites `B`. -/
def compNorm (π : Equiv.Perm (Fin t)) (B : Finset (Fin n)) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : ℝ :=
  hsNorm (siteComp B (permR n q α π * Z))

/-- The norm of `Y` after all sites are depolarized; it measures the reduced state on the reference. -/
def refNorm (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : ℝ := hsNorm (depol Finset.univ Y)

local notation "MatR" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## Sums of orthogonal operators -/

theorem hsRe_finsetSum_right {I ι : Type*} [Fintype I] (s : Finset ι) (X : Matrix I I ℂ) (f : ι → Matrix I I ℂ) :
    Rqc.hsRe X (∑ a ∈ s, f a) = ∑ a ∈ s, Rqc.hsRe X (f a) := by
  rw [Rqc.hsRe, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rfl

theorem hsRe_finsetSum_left {I ι : Type*} [Fintype I] (s : Finset ι) (f : ι → Matrix I I ℂ) (Y : Matrix I I ℂ) :
    Rqc.hsRe (∑ a ∈ s, f a) Y = ∑ a ∈ s, Rqc.hsRe (f a) Y := by
  rw [Rqc.hsRe_symm, hsRe_finsetSum_right]
  exact Finset.sum_congr rfl fun a _ => Rqc.hsRe_symm _ _

/-- The squared norm of a sum of orthogonal operators. -/
theorem hsN_sum_of_orthogonal {I ι : Type*} [Fintype I] [DecidableEq ι] (s : Finset ι) (f : ι → Matrix I I ℂ)
    (h : ∀ a b, a ≠ b → Rqc.hsRe (f a) (f b) = 0) : hsN (∑ a ∈ s, f a) = ∑ a ∈ s, hsN (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [hsN]
  | insert a s ha ih =>
    have h0 : ((f a)ᴴ * ∑ b ∈ s, f b).trace.re = 0 := by
      have h1 : Rqc.hsRe (f a) (∑ b ∈ s, f b) = 0 := by
        rw [hsRe_finsetSum_right]
        exact Finset.sum_eq_zero fun b hb => h a b fun e => ha (by rw [e]; exact hb)
      exact h1
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hsN_add, ih, h0, mul_zero, add_zero]

/-! ## The components -/

omit [Fintype α] [DecidableEq α] in
theorem depol_siteComp_of_disjoint (hq : 1 ≤ q) {B V : Finset (Fin n)} (h : Disjoint B V) (X : MatR) :
    depol V (siteComp B X) = siteComp B X := by
  rw [depol_siteComp hq, siteComp_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e : V ∪ (Bᶜ ∪ S) = Bᶜ ∪ S := Finset.union_eq_right.2 fun k hk =>
    Finset.mem_union_left S (Finset.mem_compl.2 fun hB => Finset.disjoint_left.1 h hB hk)
  rw [e]

omit [Fintype α] [DecidableEq α] in
theorem depol_siteComp_eq_zero (hq : 1 ≤ q) {B : Finset (Fin n)} {i : Fin n} (h : i ∈ B) (X : MatR) :
    depol {i} (siteComp B X) = 0 := by
  rw [depol_siteComp hq]
  refine sum_powerset_alternating h (fun S => depol ({i} ∪ (Bᶜ ∪ S)) X) fun S => ?_
  have e : ({i} : Finset (Fin n)) ∪ (Bᶜ ∪ insert i S) = {i} ∪ (Bᶜ ∪ S) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  show depol ({i} ∪ (Bᶜ ∪ insert i S)) X = depol ({i} ∪ (Bᶜ ∪ S)) X
  rw [e]

omit [Fintype α] [DecidableEq α] in
theorem siteComp_siteComp (hq : 1 ≤ q) (B B' : Finset (Fin n)) (X : MatR) :
    siteComp B (siteComp B' X) = if B = B' then siteComp B X else 0 := by
  by_cases h : B = B'
  · rw [ite_eq_left h, ← h, siteComp_apply B (siteComp B X), Finset.sum_eq_single ∅]
    · rw [Finset.card_empty, pow_zero, one_smul, Finset.union_empty]
      exact depol_siteComp_of_disjoint hq disjoint_compl_right X
    · intro S hS hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
      rw [depol_eq_zero_of_site hq (Finset.mem_union_right Bᶜ hi)
        (depol_siteComp_eq_zero hq (Finset.mem_powerset.1 hS hi) X), smul_zero]
    · exact fun h' => absurd (Finset.empty_mem_powerset B) h'
  · rw [ite_eq_right h]
    by_cases hs : B' ⊆ B
    · have hn : ¬ B ⊆ B' := fun h' => h (Finset.Subset.antisymm h' hs)
      obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 hn
      have hd : Disjoint B' {i} := Finset.disjoint_singleton_right.2 hi'
      have h1 := siteComp_depol_eq_zero hq hi (siteComp B' X)
      rwa [depol_siteComp_of_disjoint hq hd] at h1
    · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 hs
      rw [siteComp_apply]
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [depol_eq_zero_of_site hq (Finset.mem_union_left S (Finset.mem_compl.2 hi'))
        (depol_siteComp_eq_zero hq hi X), smul_zero]

/-- `siteComp` is symmetric for the Hilbert–Schmidt pairing. -/
theorem hsRe_siteComp (hq : 1 ≤ q) (B : Finset (Fin n)) (X Y : MatR) :
    Rqc.hsRe (siteComp B X) Y = Rqc.hsRe X (siteComp B Y) := by
  rw [siteComp_apply B X, siteComp_apply B Y, hsRe_finsetSum_left, hsRe_finsetSum_right]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hc : ((-1 : ℂ) ^ S.card) = (((-1 : ℝ) ^ S.card : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  rw [hc, Rqc.hsRe_smul_left, Rqc.hsRe_smul_right, Rqc.hsRe_condExp (isCondExp_depol hq (Bᶜ ∪ S))]

/-- **Orthogonal decomposition.** -/
theorem hsN_depol_eq_sum_siteComp (hq : 1 ≤ q) (V : Finset (Fin n)) (X : MatR) :
    hsN (depol V X) = ∑ B ∈ Vᶜ.powerset, hsN (siteComp B X) := by
  rw [depol_eq_sum_siteComp V X]
  refine hsN_sum_of_orthogonal _ (fun B => siteComp B X) fun B B' h => ?_
  have h0 : Rqc.hsRe X (0 : MatR) = 0 := by simp [Rqc.hsRe]
  show Rqc.hsRe (siteComp B X) (siteComp B' X) = 0
  rw [hsRe_siteComp hq, siteComp_siteComp hq, ite_eq_right h, h0]

theorem refNorm_chanList (hq : 1 ≤ q) (l : List (Edge n)) (Y : MatR) :
    refNorm (chanList t 0 α l Y) = refNorm Y := by
  induction l generalizing Y with
  | nil => rw [chanList_nil]
  | cons e l ih =>
    rw [chanList_cons, ih]
    show hsNorm (depol Finset.univ (gateCE t 0 α e Y)) = hsNorm (depol Finset.univ Y)
    rw [depol_gateCE_of_mem hq (Finset.mem_univ _) (Finset.mem_univ _)]

end StrongKDesign.MatchWeak

end
