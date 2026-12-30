import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.Depolarize
import Designs.Weak.Relative.HigherMoments.Merging.LowerCopies
import RqcLean.Haar.Weingarten.SplitCopies

/-!
# One site of a twirled region is almost maximally mixed

After the twirl of a region `U` of `m + 1` sites, for `m` large, the reduced operator on one site of `U` and on everything off
`U` is at most `1 + κ` times the product with the maximally mixed state of the site, in the order of positive semidefinite
matrices. `κ` does not depend on the number of sites `n` or on the reference.

## Proof

The twirl of `U` is at most `(1 - γ)⁻¹` times the approximate twirl, a sum over the permutations `σ` of the copies
(`Rqc.Weingarten.regionTwirl_cpLe_approxMap`). After all sites of `U` but `i` are depolarized, the term of `σ` is
`fixFrac σ • twistM σ`, where `fixFrac σ` is the fraction of the configurations of the other sites that `σ` fixes
(`depol_approxMap_eq`). It is at most `q^(-m)` for `σ ≠ 1` (`fixFrac_le`), and the Hermitian part of `twistM σ` is at most
`depol U Z` (`posSemidef_twist`).

## Main results

* `RegionMarginal`, `exists_regionMarginal`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

/-- For regions of `m + 1` sites: all sites but `i` are depolarized after the twirl of the region. -/
def RegionMarginal (q t m : ℕ) (κ : ℝ) : Prop :=
  ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α] (U : Finset (Fin n)) (i : Fin n), i ∈ U → U.card = m + 1 →
    ∀ Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, Z.PosSemidef →
      ((1 + κ) • depol U Z - depol (U.erase i) (regionCE t 0 α U Z)).PosSemidef

section Entries

/-! ## The approximate twirl, entry by entry -/

/-- A sum over `I ≃ K × S` of a function that vanishes unless the second part is `s₀`. -/
theorem sum_eq_sum_fiber {K S I : Type*} [Fintype K] [Fintype S] [Fintype I] (e : I ≃ K × S) (s₀ : S) (F : I → ℂ)
    (h : ∀ i, (e i).2 ≠ s₀ → F i = 0) : ∑ i, F i = ∑ u, F (e.symm (u, s₀)) := by
  have h1 : ∑ p : K × S, F (e.symm p) = ∑ i, F i := Equiv.sum_comp e.symm F
  have h2 : ∑ p : K × S, F (e.symm p) = ∑ u, ∑ s, F (e.symm (u, s)) := Fintype.sum_prod_type _
  rw [← h1, h2]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_eq_single s₀ (fun s _ hs => h _ ?_) fun h' => absurd (Finset.mem_univ _) h'
  rw [e.apply_symm_apply]
  exact hs

/-- The entries of the approximate twirl. -/
theorem approxMap_apply_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ (Fin k → κ) × S) (Z : Matrix I I ℂ) (a b : I) :
    Rqc.Weingarten.approxMap κ k e Z a b = ((Fintype.card κ : ℂ) ^ k)⁻¹ * ∑ σ : Equiv.Perm (Fin k),
      if (e b).1 = (e a).1 ∘ σ then ∑ u, Z (e.symm (u, (e a).2)) (e.symm (u ∘ σ, (e b).2)) else 0 := by
  let c : ℂ := ((Fintype.card κ : ℂ) ^ k)⁻¹
  let G : Equiv.Perm (Fin k) → I → I → ℂ := fun σ i j =>
    if (e a).2 = (e i).2 ∧ (e b).2 = (e j).2 ∧ (e j).1 = (e i).1 ∘ σ ∧ (e b).1 = (e a).1 ∘ σ then Z i j else 0
  have hG1 : ∀ (σ : Equiv.Perm (Fin k)) i j,
      (e a).2 = (e i).2 ∧ (e b).2 = (e j).2 ∧ (e j).1 = (e i).1 ∘ σ ∧ (e b).1 = (e a).1 ∘ σ →
      G σ i j = Z i j := fun σ i j h => ite_eq_left h
  have hG0 : ∀ (σ : Equiv.Perm (Fin k)) i j,
      ¬ ((e a).2 = (e i).2 ∧ (e b).2 = (e j).2 ∧ (e j).1 = (e i).1 ∘ σ ∧ (e b).1 = (e a).1 ∘ σ) →
      G σ i j = 0 := fun σ i j h => ite_eq_right h
  have h0 : Rqc.Weingarten.approxMap κ k e Z a b = ∑ i, ∑ j, Z i j *
      ((if (e a).2 = (e i).2 then (1 : ℂ) else 0) * (if (e b).2 = (e j).2 then (1 : ℂ) else 0) *
        (c * ∑ σ : Equiv.Perm (Fin k),
          if ((e j).1, (e b).1) = Rqc.Weingarten.pairAct κ σ ((e i).1, (e a).1) then (1 : ℂ) else 0)) := rfl
  have h1 : ∀ i j, Z i j *
      ((if (e a).2 = (e i).2 then (1 : ℂ) else 0) * (if (e b).2 = (e j).2 then (1 : ℂ) else 0) *
        (c * ∑ σ : Equiv.Perm (Fin k),
          if ((e j).1, (e b).1) = Rqc.Weingarten.pairAct κ σ ((e i).1, (e a).1) then (1 : ℂ) else 0)) =
      c * ∑ σ, G σ i j := by
    intro i j
    have hr : ∀ z x y s : ℂ, z * (x * y * (c * s)) = c * (x * y * z * s) := fun z x y s => by ring
    rw [hr, Finset.mul_sum]
    refine congrArg (fun s => c * s) (Finset.sum_congr rfl fun σ _ => ?_)
    by_cases c1 : (e a).2 = (e i).2
    · by_cases c2 : (e b).2 = (e j).2
      · by_cases c3 : ((e j).1, (e b).1) = Rqc.Weingarten.pairAct κ σ ((e i).1, (e a).1)
        · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3,
            hG1 σ i j ⟨c1, c2, congrArg Prod.fst c3, congrArg Prod.snd c3⟩]
          ring
        · rw [ite_eq_right c3, mul_zero, hG0 σ i j fun h => c3 (Prod.ext h.2.2.1 h.2.2.2)]
      · rw [ite_eq_right c2, mul_zero, zero_mul, zero_mul, hG0 σ i j fun h => c2 h.2.1]
    · rw [ite_eq_right c1, zero_mul, zero_mul, zero_mul, hG0 σ i j fun h => c1 h.1]
  have h2 : ∀ σ : Equiv.Perm (Fin k), ∑ i, ∑ j, G σ i j =
      if (e b).1 = (e a).1 ∘ σ then ∑ u, Z (e.symm (u, (e a).2)) (e.symm (u ∘ σ, (e b).2)) else 0 := by
    intro σ
    by_cases hc : (e b).1 = (e a).1 ∘ σ
    · rw [ite_eq_left hc]
      refine (sum_eq_sum_fiber e (e a).2 (fun i => ∑ j, G σ i j) fun i hi =>
        Finset.sum_eq_zero fun j _ => hG0 σ i j fun h => hi h.1.symm).trans ?_
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu : e (e.symm (u, (e a).2)) = (u, (e a).2) := e.apply_symm_apply _
      have hv : e (e.symm (u ∘ σ, (e b).2)) = (u ∘ σ, (e b).2) := e.apply_symm_apply _
      show ∑ j, G σ (e.symm (u, (e a).2)) j = Z (e.symm (u, (e a).2)) (e.symm (u ∘ σ, (e b).2))
      rw [Finset.sum_eq_single (e.symm (u ∘ σ, (e b).2))]
      · refine hG1 _ _ _ ⟨?_, ?_, ?_, hc⟩
        · rw [hu]
        · rw [hv]
        · rw [hu, hv]
      · intro j _ hj
        refine hG0 _ _ _ fun h => hj ?_
        have h3 : (e j).1 = u ∘ σ := by
          have h4 := h.2.2.1
          rwa [hu] at h4
        have h5 : e j = (u ∘ σ, (e b).2) := Prod.ext h3 h.2.1.symm
        rw [← h5, e.symm_apply_apply]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hG0 σ i j fun h => hc h.2.2.2
  have h3 : ∑ i, ∑ j, c * ∑ σ, G σ i j = c * ∑ σ, ∑ i, ∑ j, G σ i j := by
    have h4 : ∀ i, ∑ j, c * ∑ σ, G σ i j = c * ∑ σ, ∑ j, G σ i j := fun i => by
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.mul_sum, Finset.sum_comm]
  have h5 : ∑ i, ∑ j, Z i j *
      ((if (e a).2 = (e i).2 then (1 : ℂ) else 0) * (if (e b).2 = (e j).2 then (1 : ℂ) else 0) *
        (c * ∑ σ : Equiv.Perm (Fin k),
          if ((e j).1, (e b).1) = Rqc.Weingarten.pairAct κ σ ((e i).1, (e a).1) then (1 : ℂ) else 0)) =
      ∑ i, ∑ j, c * ∑ σ, G σ i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
  rw [h0, h5, h3]
  exact congrArg (fun s => c * s) (Finset.sum_congr rfl fun σ _ => h2 σ)

variable {n q t : ℕ} {α : Type*}

/-- The cells of the sites `U` in all copies. -/
def rows (t : ℕ) (U : Finset (Fin n)) : Finset (Fin t × Fin n) := Finset.univ ×ˢ U

theorem mem_rows' {U : Finset (Fin n)} {c : Fin t} {k : Fin n} : (c, k) ∈ rows t U ↔ k ∈ U := mem_rows

/-- The term of the permutation `σ` in the approximate twirl of `Z`. -/
def twistSum (U : Finset (Fin n)) (σ : Equiv.Perm (Fin t)) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    (x y : PReg n q t 0 × α) : ℂ :=
  ∑ z : Fin t → Reg n q, Z (putCells (rows t U) z x) (putCells (rows t U) (fun c => z (σ c)) y)

/-- The splitting of the cells of `U` recovers `putCells`. -/
theorem regionCopiesEquiv_symm_put (U : Finset (Fin n)) (z : Fin t → Reg n q) (x : PReg n q t 0 × α) :
    (regionCopiesEquiv α t U).symm (fun c => restrictB U (z c), (regionCopiesEquiv α t U x).2) =
      putCells (rows t U) z x := by
  rw [Equiv.symm_apply_eq]
  refine Prod.ext ?_ ?_
  · funext c k
    exact (putCells_mem (C := rows t U) z x (mem_rows'.2 k.2)).symm
  · refine Prod.ext ?_ rfl
    funext c k
    exact (putCells_notMem (C := rows t U) z x fun h => Finset.mem_compl.1 k.2 (mem_rows'.1 h)).symm

/-- The entries of the approximate twirl of the region `U`. -/
theorem approx_region_apply [Fintype α] [DecidableEq α] (hq : 1 ≤ q) (U : Finset (Fin n))
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (a b : PReg n q t 0 × α) :
    Rqc.Weingarten.approxMap (↥U → Fin q) t (regionCopiesEquiv α t U) Z a b = ((q : ℂ) ^ (n * t))⁻¹ *
      ∑ σ : Equiv.Perm (Fin t), if ∀ c, ∀ k ∈ U, b.1.1 c k = a.1.1 (σ c) k then twistSum U σ Z a b else 0 := by
  rw [approxMap_apply_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hcond : (regionCopiesEquiv α t U b).1 = (regionCopiesEquiv α t U a).1 ∘ σ ↔
      ∀ c, ∀ k ∈ U, b.1.1 c k = a.1.1 (σ c) k :=
    ⟨fun h c k hk => congrFun (congrFun h c) ⟨k, hk⟩, fun h => funext fun c => funext fun k => h c k.1 k.2⟩
  by_cases h : ∀ c, ∀ k ∈ U, b.1.1 c k = a.1.1 (σ c) k
  · rw [ite_eq_left (hcond.2 h), ite_eq_left h]
    let F : (Fin t → ↥U → Fin q) → ℂ := fun u =>
      Z ((regionCopiesEquiv α t U).symm (u, (regionCopiesEquiv α t U a).2))
        ((regionCopiesEquiv α t U).symm (u ∘ σ, (regionCopiesEquiv α t U b).2))
    have hs : (Fintype.card (Fin t → ↥U → Fin q) : ℂ) * ∑ z : Fin t → Reg n q, F (fun c => restrictB U (z c)) =
        (Fintype.card (Fin t → Reg n q) : ℂ) * ∑ u, F u :=
      card_mul_sum_res (fun (z : Fin t → Reg n q) c => restrictB U (z c)) (fun u z c => extendB U (z c) (u c))
        (fun u z => funext fun c => restrictB_extendB U (z c) (u c))
        (fun u z => funext fun c => extendB_restrictB U (agreeOff_extendB U (z c) (u c)).symm) F
    have hF : ∑ z : Fin t → Reg n q, F (fun c => restrictB U (z c)) = twistSum U σ Z a b := by
      refine Finset.sum_congr rfl fun z _ => ?_
      exact congrArg₂ Z (regionCopiesEquiv_symm_put U z a) (regionCopiesEquiv_symm_put U (fun c => z (σ c)) b)
    have hcU : (Fintype.card (Fin t → ↥U → Fin q) : ℂ) = (Fintype.card (↥U → Fin q) : ℂ) ^ t := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hcR : (Fintype.card (Fin t → Reg n q) : ℂ) = (q : ℂ) ^ (n * t) := by rw [card_cells, Nat.cast_pow]
    have hU0 : (Fintype.card (↥U → Fin q) : ℂ) ^ t ≠ 0 := by
      have h1 : 0 < Fintype.card (↥U → Fin q) := Fintype.card_pos_iff.2 ⟨fun _ => ⟨0, hq⟩⟩
      exact pow_ne_zero _ (Nat.cast_ne_zero.2 h1.ne')
    rw [hF, hcU, hcR] at hs
    exact (inv_mul_eq_inv_mul_of hU0 (cells_ne_zero_of_le hq n t) hs).symm
  · rw [ite_eq_right fun h' => h (hcond.1 h'), ite_eq_right h, mul_zero, mul_zero]

/-! ## All sites of the region but one are depolarized -/

/-- The family `w` does not change on the sites of `V` when the copies are permuted by `σ`. -/
def FixedOn (V : Finset (Fin n)) (σ : Equiv.Perm (Fin t)) (w : Fin t → Reg n q) : Prop :=
  ∀ c, ∀ k ∈ V, w c k = w (σ c) k

instance (V : Finset (Fin n)) (σ : Equiv.Perm (Fin t)) (w : Fin t → Reg n q) : Decidable (FixedOn V σ w) := by
  unfold FixedOn
  infer_instance

/-- The fraction of the families that `σ` fixes on `V`. -/
def fixFrac (q : ℕ) (V : Finset (Fin n)) (σ : Equiv.Perm (Fin t)) : ℝ :=
  ((q : ℝ) ^ (n * t))⁻¹ * ((Finset.univ.filter fun w : Fin t → Reg n q => FixedOn V σ w).card : ℝ)

/-- The values of `x` on the cells of `U`, with the copies permuted by `σ⁻¹` on the site `i`. -/
def twistKey (U : Finset (Fin n)) (i : Fin n) (σ : Equiv.Perm (Fin t)) (x : PReg n q t 0 × α) : ↥(rows t U) → Fin q :=
  fun p => if p.1.2 = i then x.1.1 (σ.symm p.1.1) p.1.2 else x.1.1 p.1.1 p.1.2

/-- The term of `σ` after all sites of `U` but `i` are depolarized. -/
def twistM (U : Finset (Fin n)) (i : Fin n) (σ : Equiv.Perm (Fin t))
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  Matrix.of fun x y => ((q : ℂ) ^ (n * t))⁻¹ *
    if cellKey (rows t U) x = twistKey U i σ y then twistSum U σ Z x y else 0

theorem cellKey_eq_twistKey_iff {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) (σ : Equiv.Perm (Fin t))
    (x y : PReg n q t 0 × α) : cellKey (rows t U) x = twistKey U i σ y ↔
      AgreeCells (rows t (U.erase i)) x y ∧ ∀ c, y.1.1 c i = x.1.1 (σ c) i := by
  constructor
  · intro h
    have h0 : ∀ c k (hk : k ∈ U), x.1.1 c k = if k = i then y.1.1 (σ.symm c) k else y.1.1 c k := fun c k hk =>
      congrFun h ⟨(c, k), mem_rows'.2 hk⟩
    constructor
    · refine agreeCells_iff.2 fun c k hk => ?_
      have hk' := Finset.mem_erase.1 (mem_rows'.1 hk)
      have h1 := h0 c k hk'.2
      rwa [ite_eq_right hk'.1] at h1
    · intro c
      have h1 := h0 (σ c) i hi
      rw [ite_eq_left rfl, σ.symm_apply_apply] at h1
      exact h1.symm
  · rintro ⟨h1, h2⟩
    funext p
    show x.1.1 p.1.1 p.1.2 = if p.1.2 = i then y.1.1 (σ.symm p.1.1) p.1.2 else y.1.1 p.1.1 p.1.2
    by_cases hp : p.1.2 = i
    · rw [ite_eq_left hp, hp]
      have h3 := h2 (σ.symm p.1.1)
      rw [σ.apply_symm_apply] at h3
      exact h3.symm
    · rw [ite_eq_right hp]
      have hU : p.1.2 ∈ U := mem_rows'.1 (show (p.1.1, p.1.2) ∈ rows t U from p.2)
      exact agreeCells_iff.1 h1 p.1.1 p.1.2 (mem_rows'.2 (Finset.mem_erase.2 ⟨hp, hU⟩))

theorem twistKey_eq_twistKey_iff (U : Finset (Fin n)) (i : Fin n) (σ : Equiv.Perm (Fin t)) (x y : PReg n q t 0 × α) :
    twistKey U i σ x = twistKey U i σ y ↔ cellKey (rows t U) x = cellKey (rows t U) y := by
  have hx : ∀ (w : PReg n q t 0 × α) c k (hk : k ∈ U), twistKey U i σ w ⟨(c, k), mem_rows'.2 hk⟩ =
      if k = i then w.1.1 (σ.symm c) k else w.1.1 c k := fun w c k hk => rfl
  constructor
  · intro h
    refine cellKey_eq_iff.2 (agreeCells_iff.2 fun c k hk => ?_)
    have hk' := mem_rows'.1 hk
    by_cases hki : k = i
    · have h1 := congrFun h ⟨(σ c, k), mem_rows'.2 hk'⟩
      rwa [hx x _ _ hk', hx y _ _ hk', ite_eq_left hki, ite_eq_left hki, σ.symm_apply_apply] at h1
    · have h1 := congrFun h ⟨(c, k), mem_rows'.2 hk'⟩
      rwa [hx x _ _ hk', hx y _ _ hk', ite_eq_right hki, ite_eq_right hki] at h1
  · intro h
    have h0 := agreeCells_iff.1 (cellKey_eq_iff.1 h)
    funext p
    have hU : p.1.2 ∈ U := mem_rows'.1 (show (p.1.1, p.1.2) ∈ rows t U from p.2)
    show (if p.1.2 = i then x.1.1 (σ.symm p.1.1) p.1.2 else x.1.1 p.1.1 p.1.2) =
      if p.1.2 = i then y.1.1 (σ.symm p.1.1) p.1.2 else y.1.1 p.1.1 p.1.2
    rw [h0 (σ.symm p.1.1) p.1.2 (mem_rows'.2 hU), h0 p.1.1 p.1.2 (mem_rows'.2 hU)]

/-- A sum of a term over the families with a property. -/
theorem sum_ite_and {W : Type*} [Fintype W] (F : W → Prop) [DecidablePred F] (Q : Prop) [Decidable Q] (s : ℂ) :
    (∑ w, if F w ∧ Q then s else 0) = ((Finset.univ.filter F).card : ℂ) * if Q then s else 0 := by
  by_cases hQ : Q
  · have h : ∀ w, (if F w ∧ Q then s else 0) = if F w then s else 0 := fun w =>
      if_congr ⟨fun h => h.1, fun h => ⟨h, hQ⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl fun w _ => h w, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ite_eq_left hQ]
  · have h : ∀ w, (if F w ∧ Q then s else 0) = 0 := fun w => ite_eq_right fun h => hQ h.2
    rw [Finset.sum_congr rfl fun w _ => h w, Finset.sum_const_zero, ite_eq_right hQ, mul_zero]

/-- The approximate twirl after all sites of `U` but `i` are depolarized. -/
theorem depol_approxMap_eq [Fintype α] [DecidableEq α] (hq : 1 ≤ q) {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U)
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    depol (U.erase i) (Rqc.Weingarten.approxMap (↥U → Fin q) t (regionCopiesEquiv α t U) Z) =
      ∑ σ : Equiv.Perm (Fin t), fixFrac q (U.erase i) σ • twistM U i σ Z := by
  set A := Rqc.Weingarten.approxMap (↥U → Fin q) t (regionCopiesEquiv α t U) Z with hA
  ext x y
  have hR : (∑ σ : Equiv.Perm (Fin t), fixFrac q (U.erase i) σ • twistM U i σ Z) x y =
      ∑ σ : Equiv.Perm (Fin t), (fixFrac q (U.erase i) σ : ℂ) * (((q : ℂ) ^ (n * t))⁻¹ *
        if cellKey (rows t U) x = twistKey U i σ y then twistSum U σ Z x y else 0) := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.smul_apply, Complex.real_smul]
    rfl
  rw [hR]
  by_cases hE : AgreeCells (rows t (U.erase i)) x y
  · -- the values of `w` on the sites of `U` but `i` are overwritten
    have hput : ∀ (w z : Fin t → Reg n q) (v : PReg n q t 0 × α),
        putCells (rows t U) z (putCells (rows t (U.erase i)) w v) = putCells (rows t U) z v := by
      intro w z v
      refine cfg_ext (fun c k => ?_) rfl
      by_cases hk : (c, k) ∈ rows t U
      · rw [putCells_mem _ _ hk, putCells_mem _ _ hk]
      · have hk' : (c, k) ∉ rows t (U.erase i) := fun h =>
          hk (mem_rows'.2 (Finset.mem_of_mem_erase (mem_rows'.1 h)))
        rw [putCells_notMem _ _ hk, putCells_notMem _ _ hk, putCells_notMem _ _ hk']
    have hS : ∀ (w : Fin t → Reg n q) (σ : Equiv.Perm (Fin t)), twistSum U σ Z (putCells (rows t (U.erase i)) w x)
        (putCells (rows t (U.erase i)) w y) = twistSum U σ Z x y := by
      intro w σ
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hput w z x, hput w (fun c => z (σ c)) y]
    have hcond : ∀ (w : Fin t → Reg n q) (σ : Equiv.Perm (Fin t)),
        (∀ c, ∀ k ∈ U, (putCells (rows t (U.erase i)) w y).1.1 c k = (putCells (rows t (U.erase i)) w x).1.1 (σ c) k) ↔
          FixedOn (U.erase i) σ w ∧ ∀ c, y.1.1 c i = x.1.1 (σ c) i := by
      intro w σ
      have hi' : ∀ c : Fin t, (c, i) ∉ rows t (U.erase i) := fun c h => Finset.notMem_erase i U (mem_rows'.1 h)
      constructor
      · intro h
        constructor
        · intro c k hk
          have h1 := h c k (Finset.mem_of_mem_erase hk)
          rwa [putCells_mem _ _ (mem_rows'.2 hk), putCells_mem _ _ (mem_rows'.2 hk)] at h1
        · intro c
          have h1 := h c i hi
          rwa [putCells_notMem _ _ (hi' c), putCells_notMem _ _ (hi' (σ c))] at h1
      · rintro ⟨h1, h2⟩ c k hk
        by_cases hki : k = i
        · rw [hki, putCells_notMem _ _ (hi' c), putCells_notMem _ _ (hi' (σ c))]
          exact h2 c
        · have hk' : k ∈ U.erase i := Finset.mem_erase.2 ⟨hki, hk⟩
          rw [putCells_mem _ _ (mem_rows'.2 hk'), putCells_mem _ _ (mem_rows'.2 hk')]
          exact h1 c k hk'
    have hw : ∀ w : Fin t → Reg n q,
        A (putCells (rows t (U.erase i)) w x) (putCells (rows t (U.erase i)) w y) = ((q : ℂ) ^ (n * t))⁻¹ *
          ∑ σ : Equiv.Perm (Fin t),
            if FixedOn (U.erase i) σ w ∧ ∀ c, y.1.1 c i = x.1.1 (σ c) i then twistSum U σ Z x y else 0 := by
      intro w
      rw [hA, approx_region_apply hq]
      refine congrArg (fun s => ((q : ℂ) ^ (n * t))⁻¹ * s) (Finset.sum_congr rfl fun σ _ => ?_)
      exact if_congr (hcond w σ) (hS w σ) rfl
    have hL : depol (U.erase i) A x y = ((q : ℂ) ^ (n * t))⁻¹ *
        ∑ w : Fin t → Reg n q, A (putCells (rows t (U.erase i)) w x) (putCells (rows t (U.erase i)) w y) :=
      depolC_of_agree A hE
    rw [hL, Finset.sum_congr rfl fun w _ => hw w, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hf : ((fixFrac q (U.erase i) σ : ℝ) : ℂ) = ((q : ℂ) ^ (n * t))⁻¹ *
        ((Finset.univ.filter fun w : Fin t → Reg n q => FixedOn (U.erase i) σ w).card : ℂ) := by
      rw [fixFrac, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
        Complex.ofReal_natCast]
    have hk : (if cellKey (rows t U) x = twistKey U i σ y then twistSum U σ Z x y else 0) =
        if ∀ c, y.1.1 c i = x.1.1 (σ c) i then twistSum U σ Z x y else 0 :=
      if_congr ⟨fun h => ((cellKey_eq_twistKey_iff hi σ x y).1 h).2,
        fun h => (cellKey_eq_twistKey_iff hi σ x y).2 ⟨hE, h⟩⟩ rfl rfl
    have hc : (∑ w : Fin t → Reg n q,
        if FixedOn (U.erase i) σ w ∧ ∀ c, y.1.1 c i = x.1.1 (σ c) i then twistSum U σ Z x y else 0) =
        ((Finset.univ.filter fun w : Fin t → Reg n q => FixedOn (U.erase i) σ w).card : ℂ) *
          if ∀ c, y.1.1 c i = x.1.1 (σ c) i then twistSum U σ Z x y else 0 :=
      sum_ite_and (fun w : Fin t → Reg n q => FixedOn (U.erase i) σ w) _ _
    rw [hc, hf, hk]
    ring
  · have hL : depol (U.erase i) A x y = 0 := depolC_of_not A hE
    rw [hL]
    refine (Finset.sum_eq_zero fun σ _ => ?_).symm
    rw [ite_eq_right fun h => hE ((cellKey_eq_twistKey_iff hi σ x y).1 h).1, mul_zero, mul_zero]

/-! ## The term of one permutation -/

/-- The families, with the copies permuted. -/
def permFam (σ : Equiv.Perm (Fin t)) : (Fin t → Reg n q) ≃ (Fin t → Reg n q) where
  toFun z c := z (σ c)
  invFun z c := z (σ.symm c)
  left_inv z := funext fun c => congrArg z (σ.apply_symm_apply c)
  right_inv z := funext fun c => congrArg z (σ.symm_apply_apply c)

theorem sum_ite_prop {W : Type*} [Fintype W] (Q : Prop) [Decidable Q] (F : W → ℂ) :
    (∑ w, if Q then F w else 0) = if Q then ∑ w, F w else 0 := by
  by_cases hQ : Q
  · rw [ite_eq_left hQ]
    exact Finset.sum_congr rfl fun w _ => ite_eq_left hQ
  · rw [ite_eq_right hQ]
    exact Finset.sum_eq_zero fun w _ => ite_eq_right hQ

/-- The Hermitian part of `twistM U i σ Z` is at most `depol U Z`. -/
theorem posSemidef_twist [Fintype α] [DecidableEq α] (U : Finset (Fin n)) (i : Fin n)
    (σ : Equiv.Perm (Fin t)) {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hZ : Z.PosSemidef) :
    ((2 : ℝ) • depol U Z - twistM U i σ Z - (twistM U i σ Z)ᴴ).PosSemidef := by
  let f : (Fin t → Reg n q) → PReg n q t 0 × α → PReg n q t 0 × α := fun z => putCells (rows t U) z
  let g : (Fin t → Reg n q) → PReg n q t 0 × α → PReg n q t 0 × α := fun z => putCells (rows t U) fun c => z (σ c)
  let a : (↥(rows t U) → Fin q) → PReg n q t 0 × α → ℂ := fun v x => if cellKey (rows t U) x = v then 1 else 0
  let b : (↥(rows t U) → Fin q) → PReg n q t 0 × α → ℂ := fun v x => if twistKey U i σ x = v then 1 else 0
  let P : (Fin t → Reg n q) → (↥(rows t U) → Fin q) → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ := fun z v =>
    Matrix.of fun x y => star (a v x) * Z (f z x) (f z y) * a v y - star (a v x) * Z (f z x) (g z y) * b v y -
      star (b v x) * Z (g z x) (f z y) * a v y + star (b v x) * Z (g z x) (g z y) * b v y
  have hP : (∑ z, ∑ v, P z v).PosSemidef :=
    Matrix.posSemidef_sum _ fun z _ => Matrix.posSemidef_sum _ fun v _ => posSemidef_pull_sub hZ (a v) (b v) (f z) (g z)
  have h := hP.smul (show (0 : ℝ) ≤ ((q : ℝ) ^ (n * t))⁻¹ from inv_nonneg.2 (by positivity))
  have e : (2 : ℝ) • depol U Z - twistM U i σ Z - (twistM U i σ Z)ᴴ = ((q : ℝ) ^ (n * t))⁻¹ • ∑ z, ∑ v, P z v := by
    ext x y
    have h1 : ∀ z, (∑ v, P z v) x y =
        (if cellKey (rows t U) x = cellKey (rows t U) y then Z (f z x) (f z y) else 0) -
        (if cellKey (rows t U) x = twistKey U i σ y then Z (f z x) (g z y) else 0) -
        (if twistKey U i σ x = cellKey (rows t U) y then Z (g z x) (f z y) else 0) +
        (if twistKey U i σ x = twistKey U i σ y then Z (g z x) (g z y) else 0) := by
      intro z
      have s1 : ∑ v, star (a v x) * Z (f z x) (f z y) * a v y =
          if cellKey (rows t U) x = cellKey (rows t U) y then Z (f z x) (f z y) else 0 := sum_indicator _ _ _
      have s2 : ∑ v, star (a v x) * Z (f z x) (g z y) * b v y =
          if cellKey (rows t U) x = twistKey U i σ y then Z (f z x) (g z y) else 0 := sum_indicator _ _ _
      have s3 : ∑ v, star (b v x) * Z (g z x) (f z y) * a v y =
          if twistKey U i σ x = cellKey (rows t U) y then Z (g z x) (f z y) else 0 := sum_indicator _ _ _
      have s4 : ∑ v, star (b v x) * Z (g z x) (g z y) * b v y =
          if twistKey U i σ x = twistKey U i σ y then Z (g z x) (g z y) else 0 := sum_indicator _ _ _
      rw [← s1, ← s2, ← s3, ← s4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Matrix.sum_apply]
      rfl
    have h2 : (∑ z, ∑ v, P z v) x y =
        (if cellKey (rows t U) x = cellKey (rows t U) y then ∑ z, Z (f z x) (f z y) else 0) -
        (if cellKey (rows t U) x = twistKey U i σ y then ∑ z, Z (f z x) (g z y) else 0) -
        (if twistKey U i σ x = cellKey (rows t U) y then ∑ z, Z (g z x) (f z y) else 0) +
        (if twistKey U i σ x = twistKey U i σ y then ∑ z, Z (g z x) (g z y) else 0) := by
      rw [Matrix.sum_apply, Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, sum_ite_prop, sum_ite_prop, sum_ite_prop, sum_ite_prop]
    have h3 : ∑ z, Z (g z x) (g z y) = ∑ z, Z (f z x) (f z y) := Equiv.sum_comp (permFam σ) fun z => Z (f z x) (f z y)
    have h4 : (if twistKey U i σ x = twistKey U i σ y then ∑ z, Z (g z x) (g z y) else 0) =
        if cellKey (rows t U) x = cellKey (rows t U) y then ∑ z, Z (f z x) (f z y) else 0 :=
      if_congr (twistKey_eq_twistKey_iff U i σ x y) h3 rfl
    have hB : depol U Z x y = ((q : ℂ) ^ (n * t))⁻¹ *
        if cellKey (rows t U) x = cellKey (rows t U) y then ∑ z, Z (f z x) (f z y) else 0 := by
      by_cases hxy : AgreeCells (rows t U) x y
      · rw [ite_eq_left (cellKey_eq_iff.2 hxy)]
        exact depolC_of_agree Z hxy
      · rw [ite_eq_right fun h' => hxy (cellKey_eq_iff.1 h'), mul_zero]
        exact depolC_of_not Z hxy
    have hM : twistM U i σ Z x y = ((q : ℂ) ^ (n * t))⁻¹ *
        if cellKey (rows t U) x = twistKey U i σ y then ∑ z, Z (f z x) (g z y) else 0 := rfl
    have hM' : (twistM U i σ Z)ᴴ x y = ((q : ℂ) ^ (n * t))⁻¹ *
        if twistKey U i σ x = cellKey (rows t U) y then ∑ z, Z (g z x) (f z y) else 0 := by
      have h5 : (twistM U i σ Z)ᴴ x y = star (((q : ℂ) ^ (n * t))⁻¹ *
          if cellKey (rows t U) y = twistKey U i σ x then ∑ z, Z (f z y) (g z x) else 0) := rfl
      have h6 : star ((q : ℂ) ^ (n * t))⁻¹ = ((q : ℂ) ^ (n * t))⁻¹ := by simp
      have h7 : star (∑ z, Z (f z y) (g z x)) = ∑ z, Z (g z x) (f z y) := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun z _ => hZ.1.apply (g z x) (f z y)
      rw [h5, star_mul', h6]
      refine congrArg (fun s => ((q : ℂ) ^ (n * t))⁻¹ * s) ?_
      by_cases hk : cellKey (rows t U) y = twistKey U i σ x
      · rw [ite_eq_left hk, ite_eq_left hk.symm, h7]
      · rw [ite_eq_right hk, ite_eq_right fun h' => hk (Eq.symm h'), star_zero]
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, h2, h4, hB, hM, hM', Complex.real_smul,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    ring
  rw [e]
  exact h

/-! ## The fraction of the fixed families -/

theorem fixFrac_nonneg (q : ℕ) (V : Finset (Fin n)) (σ : Equiv.Perm (Fin t)) : 0 ≤ fixFrac q V σ :=
  mul_nonneg (inv_nonneg.2 (by positivity)) (Nat.cast_nonneg _)

theorem fixFrac_le_one (hq : 1 ≤ q) (V : Finset (Fin n)) (σ : Equiv.Perm (Fin t)) : fixFrac q V σ ≤ 1 := by
  have hN : (0 : ℝ) < (q : ℝ) ^ (n * t) := pow_pos (Nat.cast_pos.2 hq) _
  have h1 : (Finset.univ.filter fun w : Fin t → Reg n q => FixedOn V σ w).card ≤ q ^ (n * t) := by
    have h2 := Finset.card_le_univ (Finset.univ.filter fun w : Fin t → Reg n q => FixedOn V σ w)
    rwa [card_cells] at h2
  have h3 : ((Finset.univ.filter fun w : Fin t → Reg n q => FixedOn V σ w).card : ℝ) ≤ (q : ℝ) ^ (n * t) := by
    exact_mod_cast h1
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hN.le)
  rw [inv_mul_cancel₀ hN.ne'] at h4
  exact h4

/-- If `σ ≠ 1`, one row of a fixed family is determined by the others on `V`. -/
theorem card_fixed_mul_le {V : Finset (Fin n)} {σ : Equiv.Perm (Fin t)} (hσ : σ ≠ 1) :
    (Finset.univ.filter fun w : Fin t → Reg n q => FixedOn V σ w).card * q ^ V.card ≤ q ^ (n * t) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, σ c ≠ c := by
    by_contra h
    refine hσ (Equiv.ext fun c => ?_)
    by_contra hc
    exact h ⟨c, hc⟩
  let Φ : {w : Fin t → Reg n q // FixedOn V σ w} × (↥V → Fin q) → Fin t → Reg n q := fun p c k =>
    if h : c = c₀ ∧ k ∈ V then p.2 ⟨k, h.2⟩ else p.1.1 c k
  have h1 : ∀ p c k (h : c = c₀ ∧ k ∈ V), Φ p c k = p.2 ⟨k, h.2⟩ := fun p c k h => dite_eq_left h
  have h2 : ∀ p c k, ¬ (c = c₀ ∧ k ∈ V) → Φ p c k = p.1.1 c k := fun p c k h => dite_eq_right h
  have hΦ : Function.Injective Φ := by
    intro p p' h
    have h0 : ∀ c k, Φ p c k = Φ p' c k := fun c k => congrFun (congrFun h c) k
    refine Prod.ext (Subtype.ext (funext fun c => funext fun k => ?_)) (funext fun k => ?_)
    · by_cases hc : c = c₀ ∧ k ∈ V
      · have h3 : ¬ (σ c = c₀ ∧ k ∈ V) := fun h' => hc₀ (by rw [← hc.1, h'.1, hc.1])
        have h4 := h0 (σ c) k
        rw [h2 p _ _ h3, h2 p' _ _ h3] at h4
        exact (p.1.2 c k hc.2).trans (h4.trans (p'.1.2 c k hc.2).symm)
      · have h4 := h0 c k
        rwa [h2 p _ _ hc, h2 p' _ _ hc] at h4
    · have h4 := h0 c₀ k.1
      rw [h1 p _ _ ⟨rfl, k.2⟩, h1 p' _ _ ⟨rfl, k.2⟩] at h4
      exact h4
  have h := Fintype.card_le_of_injective Φ hΦ
  rwa [Fintype.card_prod, Fintype.card_subtype, card_cells, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h

theorem fixFrac_le (hq : 1 ≤ q) {V : Finset (Fin n)} {σ : Equiv.Perm (Fin t)} (hσ : σ ≠ 1) :
    fixFrac q V σ ≤ ((q : ℝ) ^ V.card)⁻¹ := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hN : (0 : ℝ) < (q : ℝ) ^ (n * t) := pow_pos hq0 _
  have hV : (0 : ℝ) < (q : ℝ) ^ V.card := pow_pos hq0 _
  have h1 : ((Finset.univ.filter fun w : Fin t → Reg n q => FixedOn V σ w).card : ℝ) * (q : ℝ) ^ V.card ≤
      (q : ℝ) ^ (n * t) := by
    exact_mod_cast card_fixed_mul_le (q := q) (V := V) hσ
  rw [fixFrac, inv_mul_le_iff₀ hN, ← div_eq_mul_inv, le_div_iff₀ hV]
  exact h1

theorem sum_fixFrac_le (hq : 1 ≤ q) (V : Finset (Fin n)) :
    ∑ σ : Equiv.Perm (Fin t), fixFrac q V σ ≤ 1 + (t.factorial : ℝ) * ((q : ℝ) ^ V.card)⁻¹ := by
  have h0 : (0 : ℝ) ≤ ((q : ℝ) ^ V.card)⁻¹ := inv_nonneg.2 (by positivity)
  have h1 : ∀ σ : Equiv.Perm (Fin t), fixFrac q V σ ≤ (if σ = 1 then (1 : ℝ) else 0) + ((q : ℝ) ^ V.card)⁻¹ := by
    intro σ
    by_cases hσ : σ = 1
    · rw [ite_eq_left hσ]
      linarith only [fixFrac_le_one hq V σ, h0]
    · rw [ite_eq_right hσ, zero_add]
      exact fixFrac_le hq hσ
  have h2 : ∑ σ : Equiv.Perm (Fin t), (if σ = 1 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single 1]
    · rw [ite_eq_left rfl]
    · intro σ _ hσ
      rw [ite_eq_right hσ]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h3 := Finset.sum_le_sum fun (σ : Equiv.Perm (Fin t)) (_ : σ ∈ Finset.univ) => h1 σ
  rwa [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at h3

end Entries

/-! ## The bound -/

/-- The bound with explicit constants: `t ≤ q^(m+1)`, `γ` is the error of the approximate twirl, and
`(1 - γ)⁻¹ (1 + t! q^(-m)) ≤ 1 + κ`. -/
theorem regionMarginal_of_le {q t m : ℕ} {κ : ℝ} (hq : 1 ≤ q) (ht : t ≤ q ^ (m + 1))
    (hγ : Rqc.Weingarten.glueGamma (q ^ (m + 1)) t < 1)
    (h : (1 - Rqc.Weingarten.glueGamma (q ^ (m + 1)) t)⁻¹ * (1 + (t.factorial : ℝ) * ((q : ℝ) ^ m)⁻¹) ≤ 1 + κ) :
    RegionMarginal q t m κ := by
  intro n α _ _ U i hi hU Z hZ
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hcard : Fintype.card (↥U → Fin q) = q ^ (m + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hU]
  have hV : (U.erase i).card = m := by rw [Finset.card_erase_of_mem hi, hU, Nat.add_sub_cancel]
  set γ : ℝ := (1 - Rqc.Weingarten.glueGamma (q ^ (m + 1)) t)⁻¹ with hγd
  have hγ0 : 0 ≤ γ := inv_nonneg.2 (by linarith only [hγ])
  set A := Rqc.Weingarten.approxMap (↥U → Fin q) t (regionCopiesEquiv α t U) Z with hA
  set B := depol U Z with hB
  set T := depol (U.erase i) A with hTd
  set X := depol (U.erase i) (regionCE t 0 α U Z) with hX
  have hCE := isCondExp_depol (t := t) (α := α) hq (U.erase i)
  have hBp : B.PosSemidef := (isCondExp_depol hq U).posSemidef Z hZ
  -- the region twirl is at most `γ` times the approximate twirl
  have h1 : ((γ : ℂ) • T - X).PosSemidef := by
    have hk : t ≤ Fintype.card (↥U → Fin q) := by rw [hcard]; exact ht
    have hg : Rqc.Weingarten.glueGamma (Fintype.card (↥U → Fin q)) t < 1 := by rw [hcard]; exact hγ
    have h2 := Rqc.Weingarten.regionTwirl_cpLe_approxMap hk hg (regionCopiesEquiv α t U)
    rw [← regionCE_eq_regionTwirl, hcard] at h2
    have h3 : ((γ : ℂ) • A - regionCE t 0 α U Z).PosSemidef := Rqc.IsCP.posSemidef_apply h2 hZ
    have h4 := hCE.posSemidef _ h3
    rwa [map_sub, map_smul] at h4
  -- the approximate twirl
  have hAp : A.PosSemidef := by
    have hk : t ≤ Fintype.card (↥U → Fin q) := by rw [hcard]; exact ht
    exact Rqc.IsCP.posSemidef_apply (Rqc.Weingarten.isCP_approxMap hk (regionCopiesEquiv α t U)) hZ
  have hTH : Tᴴ = T := (hCE.posSemidef A hAp).1
  have hT : T = ∑ σ : Equiv.Perm (Fin t), fixFrac q (U.erase i) σ • twistM U i σ Z := depol_approxMap_eq hq hi Z
  have hT' : T = ∑ σ : Equiv.Perm (Fin t), fixFrac q (U.erase i) σ • (twistM U i σ Z)ᴴ := by
    have h2 : (∑ σ : Equiv.Perm (Fin t), fixFrac q (U.erase i) σ • twistM U i σ Z)ᴴ =
        ∑ σ : Equiv.Perm (Fin t), fixFrac q (U.erase i) σ • (twistM U i σ Z)ᴴ := by
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Matrix.conjTranspose_smul, star_trivial]
    rw [← h2, ← hT, hTH]
  set s : ℝ := ∑ σ : Equiv.Perm (Fin t), fixFrac q (U.erase i) σ with hs
  have hs1 : s ≤ 1 + (t.factorial : ℝ) * ((q : ℝ) ^ m)⁻¹ := by
    have h2 := sum_fixFrac_le (t := t) hq (U.erase i)
    rwa [hV] at h2
  have h2 : (∑ σ : Equiv.Perm (Fin t), fixFrac q (U.erase i) σ •
      ((2 : ℝ) • B - twistM U i σ Z - (twistM U i σ Z)ᴴ)).PosSemidef :=
    Matrix.posSemidef_sum _ fun σ _ => (posSemidef_twist U i σ hZ).smul (fixFrac_nonneg q (U.erase i) σ)
  have h3 : ∑ σ : Equiv.Perm (Fin t), fixFrac q (U.erase i) σ •
      ((2 : ℝ) • B - twistM U i σ Z - (twistM U i σ Z)ᴴ) = (s * 2) • B - T - T := by
    have h4 : ∀ σ : Equiv.Perm (Fin t), fixFrac q (U.erase i) σ •
        ((2 : ℝ) • B - twistM U i σ Z - (twistM U i σ Z)ᴴ) = (fixFrac q (U.erase i) σ * 2) • B -
          fixFrac q (U.erase i) σ • twistM U i σ Z - fixFrac q (U.erase i) σ • (twistM U i σ Z)ᴴ := fun σ => by
      rw [smul_sub, smul_sub, smul_smul]
    rw [Finset.sum_congr rfl fun σ _ => h4 σ, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ← Finset.sum_mul, ← hT, ← hT', hs]
  rw [h3] at h2
  have hr : 0 ≤ 1 + κ - γ * s := by
    have h5 := mul_le_mul_of_nonneg_left hs1 hγ0
    linarith only [h, h5]
  have h6 := ((hBp.smul hr).add (h2.smul (show (0 : ℝ) ≤ γ / 2 by linarith only [hγ0]))).add h1
  have e : (1 + κ) • B - X = (1 + κ - γ * s) • B + (γ / 2) • ((s * 2) • B - T - T) + ((γ : ℂ) • T - X) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  rw [e]
  exact h6

/-- **One site of a large twirled region is almost maximally mixed.** -/
theorem exists_regionMarginal {q : ℕ} (hq : 2 ≤ q) (t : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ m : ℕ, 1 ≤ m ∧ RegionMarginal q t m κ := by
  set δ : ℝ := min κ 1 / 4 with hδ
  have hδ0 : 0 < δ := by
    have h : 0 < min κ 1 := lt_min hκ one_pos
    linarith only [h, hδ]
  have hδκ : 4 * δ ≤ κ := by linarith only [min_le_left κ 1, hδ]
  have hδ1 : 4 * δ ≤ 1 := by linarith only [min_le_right κ 1, hδ]
  obtain ⟨m, hm⟩ := exists_nat_gt (((t : ℝ) ^ 2 + (t.factorial : ℝ)) / δ)
  have hf : (0 : ℝ) ≤ (t.factorial : ℝ) := Nat.cast_nonneg _
  have ht2 : (0 : ℝ) ≤ (t : ℝ) ^ 2 := by positivity
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg (add_nonneg ht2 hf) hδ0.le) hm
  have hm1 : 1 ≤ m := Nat.cast_pos.1 hm0
  have hm2 : (t : ℝ) ^ 2 + (t.factorial : ℝ) < δ * m := by
    have h := (div_lt_iff₀ hδ0).1 hm
    linarith only [h]
  have hqm : (m : ℝ) ≤ (q : ℝ) ^ m := by
    have h : m < q ^ m := Nat.lt_pow_self (by omega : 1 < q)
    exact_mod_cast h.le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqm0 : (0 : ℝ) < (q : ℝ) ^ m := lt_of_lt_of_le hm0 hqm
  have hqm1 : (q : ℝ) ^ m ≤ (q : ℝ) ^ (m + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ m)
  have hD0 : (0 : ℝ) < (q : ℝ) ^ (m + 1) := lt_of_lt_of_le hqm0 hqm1
  have hD : 0 < q ^ (m + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hδm : δ * m ≤ δ * (q : ℝ) ^ m := mul_le_mul_of_nonneg_left hqm hδ0.le
  have hδm1 : δ * (q : ℝ) ^ m ≤ δ * (q : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left hqm1 hδ0.le
  -- the error of the approximate twirl
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (t : ℝ) ^ 2 / (q : ℝ) ^ (m + 1) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact div_nonneg ht2 hD0.le
  have hr1 : r ≤ δ := by
    rw [hr, div_le_iff₀ hD0]
    linarith only [hm2, hf, hδm, hδm1]
  have hr2 : 0 ≤ r / 2 := by linarith only [hr0]
  have hy : (t : ℝ) ^ 2 / (2 * ((q ^ (m + 1) : ℕ) : ℝ)) = r / 2 := by
    rw [hr, Nat.cast_pow, mul_comm (2 : ℝ), ← div_div]
  have hγδ : Rqc.Weingarten.glueGamma (q ^ (m + 1)) t ≤ δ := by
    have h1 := Rqc.Weingarten.one_add_glueGamma_le_exp_of_le (D := q ^ (m + 1)) (k := t) hD le_rfl
    have hx : |r / 2| ≤ 1 := by
      rw [abs_of_nonneg hr2]
      linarith only [hr1, hδ1, hδ0]
    have h2 := (le_abs_self _).trans (Real.abs_exp_sub_one_le hx)
    rw [abs_of_nonneg hr2] at h2
    rw [hy] at h1
    linarith only [h1, h2, hr1]
  have hγ1 : Rqc.Weingarten.glueGamma (q ^ (m + 1)) t < 1 := by linarith only [hγδ, hδ1, hδ0]
  -- the other permutations
  have hφ : (t.factorial : ℝ) * ((q : ℝ) ^ m)⁻¹ ≤ δ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hqm0]
    linarith only [hm2, ht2, hδm]
  have ht : t ≤ q ^ (m + 1) := by
    have h1 : ((t ^ 2 : ℕ) : ℝ) ≤ ((q ^ (m + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow]
      have h2 : δ * (q : ℝ) ^ (m + 1) ≤ 1 * (q : ℝ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ1, hδ0]) hD0.le
      linarith only [h2, hm2, hf, hδm, hδm1]
    have h3 : t ^ 2 ≤ q ^ (m + 1) := by exact_mod_cast h1
    have h4 : t ≤ t ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_self t
    exact h4.trans h3
  refine ⟨m, hm1, regionMarginal_of_le (by omega) ht hγ1 ?_⟩
  have hpos : 0 < 1 - Rqc.Weingarten.glueGamma (q ^ (m + 1)) t := by linarith only [hγ1]
  rw [inv_mul_le_iff₀ hpos]
  have h1 : (1 - δ) * (1 + 4 * δ) ≤ (1 - Rqc.Weingarten.glueGamma (q ^ (m + 1)) t) * (1 + κ) :=
    mul_le_mul (by linarith only [hγδ]) (by linarith only [hδκ]) (by linarith only [hδ0]) hpos.le
  have h2 : 1 + δ ≤ (1 - δ) * (1 + 4 * δ) := by nlinarith only [hδ0, hδ1]
  linarith only [h1, h2, hφ]

end StrongKDesign.MatchWeak

end
