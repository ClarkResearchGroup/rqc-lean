import Designs.Weak.Relative.HigherMoments.Matchings.CopyRecursion
import Designs.Weak.Relative.HigherMoments.Matchings.CrossingGain
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeLayer
import Misc.Designs.Sharpenings.MatchingStrongRelative.NearPermutations

/-!
# One layer far from the permutations of the copies

An operator that is orthogonal to `nearPerm n q j J` is mapped to zero by the block twirls of every partition whose largest
block misses at most `J` sites. The merge recursion for random matchings (`hsN_partCE_matchOut_succ_le`) then shows that
one layer contracts it, by a constant factor as soon as `J` is a large multiple of `log n`.

## Main results

* `toSector`: operators on `j` copies as operators on the sector `(j, 0)` with a trivial reference;
  `matchOut_toSector`: it carries `matchMean` to `matchOut`.
* `exists_regionCE_eq`: the twirl of a region that misses at most `J` sites maps into `nearPerm n q j J`.
* **`hsN_matchMean_le_of_orthogonal`**: `‖M X‖² ≤ exp (-(J/400 - 2) / (4000 log (2 n + 1) + 1)) ‖X‖²` for such operators.

## Proof

Let `Y_s` be the output of `s` layers. If a largest block of `P` misses at most `J` sites, `E_P X = 0`. Otherwise
`crossPot P ≥ J / 400` by `card_compl_le_sepRho`. So `‖E_P X‖² ≤ exp (-J/400 + crossPot P) ‖X‖²` for all `P`. By
`hsN_partCE_matchOut_succ_le` and `sepRho P ≥ (crossPot P - 1) / 2` (`crossPot_le`), a bound with the exponent
`b + a crossPot P` for `Y_s` gives one with `b + a / 4000 + a (1 - 1/4000) crossPot P` for `Y_{s+1}`. The added constants sum
to at most `1`. For `P = singlesP n` and even `n` the twirls do not change `Y_s`, `s ≥ 1`, and `crossPot P ≤ 1 + 2 n`. So
`‖Y_s‖² ≤ exp (-J/400 + 2) ‖X‖²` for `s = ⌈4000 log (2 n + 1)⌉`. The averaged layer is self-adjoint and nonnegative, hence
`‖M X‖^s ≤ ‖M^s X‖ ‖X‖^(s - 1)`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment
open PermSpaces (layT matchMean)
open Rqc (hsRe)
open Rqc.Weingarten (permOpι)

variable {n q j : ℕ}

/-- The index of the sector `(j, 0)` with a trivial reference. -/
def sectorEquiv (n q j : ℕ) : PReg n q j 0 × Unit ≃ (Fin j → Reg n q) :=
  (Equiv.prodPUnit _).trans (Equiv.prodUnique _ _)

/-- Operators on `j` copies as operators on the sector `(j, 0)`. -/
def toSector (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    Matrix (PReg n q j 0 × Unit) (PReg n q j 0 × Unit) ℂ := X.submatrix (sectorEquiv n q j) (sectorEquiv n q j)

theorem toSector_mul (X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : toSector (X * Y) = toSector X * toSector Y :=
  (Matrix.submatrix_mul_equiv X Y _ (sectorEquiv n q j) _).symm

theorem conjTranspose_toSector (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    (toSector X)ᴴ = toSector Xᴴ := Matrix.conjTranspose_submatrix _ _ _

theorem toSector_zero : toSector (0 : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) = 0 := rfl

theorem trace_toSector (X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    ((toSector X)ᴴ * toSector Y).trace = (Xᴴ * Y).trace := by
  rw [conjTranspose_toSector, ← toSector_mul]
  exact Equiv.sum_comp (sectorEquiv n q j) fun I => (Xᴴ * Y) I I

theorem hsN_toSector (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : hsN (toSector X) = hsN X := by
  exact congrArg Complex.re (trace_toSector X X)

theorem parRep_kron_one_eq (A : Matrix (Reg n q) (Reg n q) ℂ) :
    parRep j 0 A ⊗ₖ (1 : Matrix Unit Unit ℂ) = toSector (rCopy j A) := by
  ext x y
  have h1 : (1 : Matrix Unit Unit ℂ) x.2 y.2 = 1 := by rw [Subsingleton.elim x.2 y.2, Matrix.one_apply_eq]
  have h2 : (∏ i : Fin 0, star (A (x.1.2 i) (y.1.2 i))) = 1 := Fin.prod_univ_zero _
  show ((∏ i, A (x.1.1 i) (y.1.1 i)) * ∏ i : Fin 0, star (A (x.1.2 i) (y.1.2 i))) * (1 : Matrix Unit Unit ℂ) x.2 y.2 =
    ∏ i, A (x.1.1 i) (y.1.1 i)
  rw [h1, h2, mul_one, mul_one]

/-- The averages over representations that correspond to each other correspond to each other. -/
theorem groupTwirl_toSector {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (π : G →ₜ* Matrix.unitaryGroup (Fin j → Reg n q) ℂ) (π' : G →ₜ* Matrix.unitaryGroup (PReg n q j 0 × Unit) ℂ)
    (h : ∀ g, (π' g : Matrix (PReg n q j 0 × Unit) (PReg n q j 0 × Unit) ℂ) =
      toSector (π g : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ))
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    Rqc.groupTwirl μ π' (toSector X) = toSector (Rqc.groupTwirl μ π X) := by
  ext x y
  have h1 : ∀ g, ((π' g : Matrix (PReg n q j 0 × Unit) (PReg n q j 0 × Unit) ℂ) * toSector X *
      (π' g : Matrix (PReg n q j 0 × Unit) (PReg n q j 0 × Unit) ℂ)ᴴ) x y =
      ((π g : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) * X *
        (π g : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ)ᴴ) (sectorEquiv n q j x) (sectorEquiv n q j y) := fun g => by
    rw [h g, conjTranspose_toSector, ← toSector_mul, ← toSector_mul]
    rfl
  exact congrArg (fun f : G → ℂ => ∫ g, f g ∂μ) (funext h1)

theorem gateCE_toSector (e : Edge n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    gateCE j 0 Unit e (toSector X) = toSector (edgeTwirlR q j e X) :=
  groupTwirl_toSector (haar (Fin q × Fin q)) ((rCopyRep j (Reg n q)).comp (gateRep e))
    ((parRepA j 0 Unit).comp (gateRep e))
    (fun u => parRep_kron_one_eq (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))) X

theorem chanList_toSector (l : List (Edge n)) : ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
    chanList j 0 Unit l (toSector X) = toSector (l.foldl (fun Y e => edgeTwirlR q j e Y) X) := by
  induction l with
  | nil => exact fun X => rfl
  | cons e l ih =>
    intro X
    rw [chanList_cons, gateCE_toSector, ih, List.foldl_cons]

theorem layerAvg_toSector (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    layerAvg j 0 Unit (toSector X) = toSector (matchMean q j n X) := by
  have h1 : ∀ σ : Equiv.Perm (Fin n), chanList j 0 Unit (matchLayer σ) (toSector X) = toSector (layT q j σ X) :=
    fun σ => by rw [chanList_toSector, PermSpaces.foldl_matchLayer]
  rw [layerAvg, Finset.sum_congr rfl fun σ _ => h1 σ, matchMean, LinearMap.smul_apply, PermSpaces.matchSum_apply,
    Fintype.card_perm, Fintype.card_fin]
  ext x y
  simp only [toSector, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem matchOut_toSector (s : ℕ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    matchOut j 0 Unit n s (toSector X) = toSector ((matchMean q j n ^ s) X) := by
  induction s with
  | zero =>
    rw [matchOut_zero]
    exact (congrArg toSector (LinearMap.congr_fun (pow_zero (matchMean q j n)) X)).symm
  | succ s ih => rw [matchOut_succ, ih, layerAvg_toSector, matchMean_pow_apply]

/-! ## Operators that commute with the unitaries on a region -/

/-- The commutant of the tensor powers `U ⊗ ⋯ ⊗ U` over any index type is spanned by the permutations. -/
theorem exists_eq_sum_permOpι {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Matrix (Fin j → ι) (Fin j → ι) ℂ}
    (hZ : ∀ U : Matrix.unitaryGroup ι ℂ, Rqc.tpowι j (U : Matrix ι ι ℂ) * Z = Z * Rqc.tpowι j (U : Matrix ι ι ℂ)) :
    ∃ c : Equiv.Perm (Fin j) → ℂ, Z = ∑ π, c π • permOpι ι π := by
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  obtain ⟨E, hE⟩ : ∃ E : (Fin j → ι) ≃ (Fin j → Fin (Fintype.card ι)), ∀ x m, E x m = e (x m) :=
    ⟨Equiv.arrowCongr (Equiv.refl _) e, fun _ _ => rfl⟩
  have hE' : ∀ y m, E.symm y m = e.symm (y m) := fun y m =>
    e.injective (by rw [← hE (E.symm y) m, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hU : ∀ U : Rqc.UG (Fintype.card ι),
      Rqc.Weingarten.tpow j (U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) =
        (Rqc.tpowι j ((Rqc.reindexUG e.symm U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)).submatrix E.symm E.symm := by
    intro U
    ext a b
    show (∏ m, (U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) (a m) (b m)) =
      ∏ m, (U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) (e (E.symm a m)) (e (E.symm b m))
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [hE' a m, hE' b m, Equiv.apply_symm_apply e (a m), Equiv.apply_symm_apply e (b m)]
  have hZ' : Rqc.Weingarten.InCommutant (Fintype.card ι) j (Z.submatrix E.symm E.symm) := fun U => by
    rw [hU U, submatrix_mul_equiv, submatrix_mul_equiv, hZ]
  obtain ⟨c, hc⟩ := Rqc.Weingarten.exists_eq_sum_permOp hZ'
  refine ⟨c, ?_⟩
  ext x y
  have h := congrFun (congrFun hc (E x)) (E y)
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.sum_apply] at h
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hiff : E y = E x ∘ π ↔ y = x ∘ π := by
    simp only [funext_iff, Function.comp_apply, hE, EmbeddingLike.apply_eq_iff_eq]
  rw [Matrix.smul_apply, Matrix.smul_apply, Rqc.Weingarten.permOp_apply, Rqc.Weingarten.permOpι_apply]
  exact congrArg (fun z : ℂ => c π • z) (if_congr hiff rfl rfl)

/-- The index with the values `a` at the sites of `B` and the values of `I` elsewhere. -/
def blk (B : Finset (Fin n)) (I : Fin j → Reg n q) (a : Fin j → ↥B → Fin q) : Fin j → Reg n q :=
  fun c => extendB B (I c) (a c)

theorem blk_injective (B : Finset (Fin n)) (I : Fin j → Reg n q) : Function.Injective (blk B I) := fun a b h =>
  funext fun c => (restrictB_extendB B (I c) (a c)).symm.trans
    ((congrArg (restrictB B) (congrFun h c)).trans (restrictB_extendB B (I c) (b c)))

theorem agreeOff_of_embedRegion_ne_zero {B : Finset (Fin n)} {u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ} {x y : Reg n q}
    (h : embedRegion B u x y ≠ 0) : AgreeOff B x y := by
  by_contra h1
  exact h (ite_eq_right h1)

theorem agreeOff_of_rCopy_ne_zero {B : Finset (Fin n)} {u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ}
    {I J : Fin j → Reg n q} (h : rCopy j (embedRegion B u) I J ≠ 0) (c : Fin j) : AgreeOff B (I c) (J c) := by
  have h1 : (∏ c, embedRegion B u (I c) (J c)) ≠ 0 := h
  exact agreeOff_of_embedRegion_ne_zero (Finset.prod_ne_zero_iff.1 h1 c (Finset.mem_univ c))

theorem rCopy_blk {B : Finset (Fin n)} (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) (I : Fin j → Reg n q)
    (a b : Fin j → ↥B → Fin q) : rCopy j (embedRegion B u) (blk B I a) (blk B I b) = Rqc.tpowι j u a b := by
  change ∏ c, embedRegion B u (extendB B (I c) (a c)) (extendB B (I c) (b c)) = ∏ c, u (a c) (b c)
  exact Finset.prod_congr rfl fun c _ => embedRegion_apply_extendB B u (I c) (a c) (b c)

theorem exists_blk_eq {B : Finset (Fin n)} {I K : Fin j → Reg n q} (h : ∀ c, AgreeOff B (I c) (K c)) :
    ∃ a, blk B I a = K :=
  ⟨fun c => restrictB B (K c), funext fun c => extendB_restrictB B (h c)⟩

theorem sum_eq_sum_comp {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {g : Y → X}
    (hg : Function.Injective g) {f : X → ℂ} (hf : ∀ x, f x ≠ 0 → ∃ y, g y = x) : ∑ x, f x = ∑ y, f (g y) := by
  have h1 : ∑ x ∈ Finset.univ.map ⟨g, hg⟩, f x = ∑ y, f (g y) := Finset.sum_map Finset.univ ⟨g, hg⟩ f
  rw [← h1]
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
  by_contra h
  obtain ⟨y, hy⟩ := hf x h
  exact hx (Finset.mem_map.2 ⟨y, Finset.mem_univ y, hy⟩)

/-- The blocks of an operator that commutes with the unitaries on the sites of `B` commute with the tensor powers. -/
theorem tpowι_mul_block {B : Finset (Fin n)} {T : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hT : ∀ u : UG (↥B → Fin q), rCopy j (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) * T =
      T * rCopy j (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)))
    (I J : Fin j → Reg n q) (u : UG (↥B → Fin q)) :
    Rqc.tpowι j (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) * (Matrix.of fun a b => T (blk B I a) (blk B J b)) =
      (Matrix.of fun a b => T (blk B I a) (blk B J b)) * Rqc.tpowι j (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (↥B → Fin q) (↥B → Fin q) ℂ, A = (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) := ⟨_, rfl⟩
  have hTu := hT u
  rw [← hA] at hTu ⊢
  ext a b
  have h := congrFun (congrFun hTu (blk B I a)) (blk B J b)
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  have hl0 : ∀ K, rCopy j (embedRegion B A) (blk B I a) K * T K (blk B J b) ≠ 0 → ∃ a', blk B I a' = K := fun K hK =>
    exists_blk_eq fun c =>
      (agreeOff_extendB B (I c) (a c)).trans (agreeOff_of_rCopy_ne_zero (left_ne_zero_of_mul hK) c)
  have hr0 : ∀ K, T (blk B I a) K * rCopy j (embedRegion B A) K (blk B J b) ≠ 0 → ∃ b', blk B J b' = K := fun K hK =>
    exists_blk_eq fun c =>
      (agreeOff_extendB B (J c) (b c)).trans (agreeOff_of_rCopy_ne_zero (right_ne_zero_of_mul hK) c).symm
  have hl : ∑ K, rCopy j (embedRegion B A) (blk B I a) K * T K (blk B J b) =
      ∑ a', Rqc.tpowι j A a a' * T (blk B I a') (blk B J b) := by
    rw [sum_eq_sum_comp (blk_injective B I) hl0]
    exact Finset.sum_congr rfl fun a' _ => by rw [rCopy_blk]
  have hr : ∑ K, T (blk B I a) K * rCopy j (embedRegion B A) K (blk B J b) =
      ∑ b', T (blk B I a) (blk B J b') * Rqc.tpowι j A b' b := by
    rw [sum_eq_sum_comp (blk_injective B J) hr0]
    exact Finset.sum_congr rfl fun b' _ => by rw [rCopy_blk]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact hl.symm.trans (h.trans hr)

/-- The index with the values of `I` outside of `B` and zero at the sites of `B`. -/
def zeroOn [NeZero q] (B : Finset (Fin n)) (I : Fin j → Reg n q) : Fin j → Reg n q :=
  fun c => extendB B (I c) fun _ => 0

theorem blk_zeroOn [NeZero q] (B : Finset (Fin n)) (I : Fin j → Reg n q) :
    blk B (zeroOn B I) (fun c => restrictB B (I c)) = I := by
  funext c x
  by_cases hx : x ∈ B
  · simp [blk, extendB, restrictB, hx]
  · simp [blk, zeroOn, extendB, hx]

theorem zeroOn_add [NeZero q] {B : Finset (Fin n)} {v : Fin j → Reg n q} (hv : ∀ c, ∀ x, x ∉ B → v c x = 0)
    (I : Fin j → Reg n q) : zeroOn B (I + v) = zeroOn B I := by
  funext c x
  by_cases hx : x ∈ B
  · simp [zeroOn, extendB, hx]
  · simp [zeroOn, extendB, hx, hv c x hx]

/-- An operator that commutes with the unitaries on all but `J` sites is near the permutations. -/
theorem mem_nearPerm_of_commute [NeZero q] {J : ℕ} {B : Finset (Fin n)} (hB : (Bᶜ).card ≤ J)
    {T : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hT : ∀ u : UG (↥B → Fin q), rCopy j (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) * T =
      T * rCopy j (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ))) : T ∈ nearPerm n q j J := by
  classical
  have h0 : ∀ I K : Fin j → Reg n q, ∃ c : Equiv.Perm (Fin j) → ℂ,
      (Matrix.of fun a b => T (blk B I a) (blk B K b)) = ∑ π, c π • permOpι (↥B → Fin q) π := fun I K =>
    exists_eq_sum_permOpι fun u => tpowι_mul_block hT I K u
  choose C hC using h0
  have key : ∀ I K : Fin j → Reg n q, T I K =
      ∑ π : Equiv.Perm (Fin j), if ∀ c, ∀ x ∈ B, I (π c) x = K c x then C (zeroOn B I) (zeroOn B K) π else 0 := by
    intro I K
    have h1 : T (blk B (zeroOn B I) fun c => restrictB B (I c)) (blk B (zeroOn B K) fun c => restrictB B (K c)) =
        (∑ π, C (zeroOn B I) (zeroOn B K) π • permOpι (↥B → Fin q) π) (fun c => restrictB B (I c))
          (fun c => restrictB B (K c)) :=
      congrFun (congrFun (hC (zeroOn B I) (zeroOn B K)) fun c => restrictB B (I c)) fun c => restrictB B (K c)
    rw [blk_zeroOn B I, blk_zeroOn B K, Matrix.sum_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hiff : ((fun c => restrictB B (K c)) = (fun c => restrictB B (I c)) ∘ π) ↔
        ∀ c, ∀ x ∈ B, I (π c) x = K c x := by
      constructor
      · intro h c x hx
        exact (congrFun (congrFun h c) ⟨x, hx⟩).symm
      · intro h
        exact funext fun c => funext fun x => (h c x.1 x.2).symm
    rw [Matrix.smul_apply, Rqc.Weingarten.permOpι_apply, smul_eq_mul]
    by_cases h : ∀ c, ∀ x ∈ B, I (π c) x = K c x
    · rw [ite_eq_left h, ite_eq_left (hiff.2 h), mul_one]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.1 h'), mul_zero]
  obtain ⟨W, hW⟩ : ∃ W : Equiv.Perm (Fin j) → Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, ∀ π I K, W π I K =
      if ∀ c, ∀ x ∈ B, I c x = K c x then C (zeroOn B (I ∘ π.symm)) (zeroOn B K) π else 0 :=
    ⟨fun π => Matrix.of fun I K =>
      if ∀ c, ∀ x ∈ B, I c x = K c x then C (zeroOn B (I ∘ π.symm)) (zeroOn B K) π else 0, fun _ _ _ => rfl⟩
  have hW1 : ∀ π, ∀ I K, W π I K ≠ 0 → ∀ c, ∀ x ∈ B, I c x = K c x := by
    intro π I K h
    by_contra h1
    exact h ((hW π I K).trans (ite_eq_right h1))
  have hW2 : ∀ π, ∀ v : Fin j → Reg n q, (∀ c, ∀ x, x ∉ B → v c x = 0) → ∀ I K, W π (I + v) (K + v) = W π I K := by
    intro π v hv I K
    have h1 : (I + v) ∘ π.symm = I ∘ π.symm + v ∘ π.symm := rfl
    have h2 : zeroOn B (I ∘ π.symm + v ∘ π.symm) = zeroOn B (I ∘ π.symm) :=
      zeroOn_add (fun c x hx => hv (π.symm c) x hx) _
    rw [hW, hW, h1, h2, zeroOn_add hv K]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h c x hx
      have h3 : I c x + v c x = K c x + v c x := h c x hx
      exact add_right_cancel h3
    · intro h c x hx
      show I c x + v c x = K c x + v c x
      rw [h c x hx]
  refine mem_nearPerm.2 ⟨W, fun π => mem_lowOps_of_identityOn hB (And.intro (hW1 π) (hW2 π)), ?_⟩
  · ext I K
    rw [Matrix.sum_apply, key I K]
    refine Finset.sum_congr rfl fun π _ => ?_
    have h1 : (I ∘ π) ∘ π.symm = I := (copyPerm n q π).left_inv I
    have h2 : W π (I ∘ π) K =
        if ∀ c, ∀ x ∈ B, I (π c) x = K c x then C (zeroOn B ((I ∘ π) ∘ π.symm)) (zeroOn B K) π else 0 := hW π (I ∘ π) K
    rw [Rqc.Weingarten.permOpι_mul_apply, h2, h1]

/-- **The range of the twirl of a large region.** -/
theorem exists_regionCE_eq [NeZero q] {J : ℕ} {B : Finset (Fin n)} (hB : (Bᶜ).card ≤ J)
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    ∃ Z ∈ nearPerm n q j J, regionCE j 0 Unit B (toSector X) = toSector Z := by
  refine ⟨Rqc.groupTwirl (haar (↥B → Fin q)) ((rCopyRep j (Reg n q)).comp (regionRep B)) X, ?_, ?_⟩
  · exact mem_nearPerm_of_commute hB fun u =>
      Rqc.inRepCommutant_groupTwirl (haar (↥B → Fin q)) ((rCopyRep j (Reg n q)).comp (regionRep B)) X u
  · exact groupTwirl_toSector (haar (↥B → Fin q)) ((rCopyRep j (Reg n q)).comp (regionRep B))
      ((parRepA j 0 Unit).comp (regionRep B))
      (fun u => parRep_kron_one_eq (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ))) X

theorem eq_zero_of_hsN_eq_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} (h : hsN A = 0) : A = 0 := by
  by_contra h1
  have h2 : 0 < hsN A := Rqc.hsRe_self_pos h1
  exact h2.ne' h

theorem partCE_eq_zero_of_orthogonal [NeZero q] {J : ℕ} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : ∀ Z ∈ nearPerm n q j J, (Zᴴ * X).trace = 0) {P : List (Finset (Fin n))} (hP : ValidP P)
    {B : Finset (Fin n)} (hB : B ∈ P) (hBJ : (Bᶜ).card ≤ J) : partCE j Unit P (toSector X) = 0 := by
  obtain ⟨Z, hZ, hZ'⟩ := exists_regionCE_eq hBJ X
  have hE := isCondExp_regionCE (q := q) j 0 Unit B
  have h0 : regionCE j 0 Unit B (toSector X) = 0 := by
    refine eq_zero_of_hsN_eq_zero ?_
    calc hsN (regionCE j 0 Unit B (toSector X)) = ((regionCE j 0 Unit B (toSector X))ᴴ * toSector X).trace.re :=
          (congrArg Complex.re (re_trace_map_conjTranspose_mul hE (toSector X))).symm
      _ = (Zᴴ * X).trace.re := by rw [hZ', trace_toSector]
      _ = 0 := by rw [hX Z hZ, Complex.zero_re]
  rw [← partCE_regionCE j Unit hP.1 hB (Finset.Subset.refl B) (toSector X), h0, map_zero]

/-- The bound after `s` layers, for every partition. -/
theorem hsN_partCE_matchOut_le_of_orthogonal [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {J : ℕ}
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : ∀ Z ∈ nearPerm n q j J, (Zᴴ * X).trace = 0) (s : ℕ)
    {P : List (Finset (Fin n))} (hP : ValidP P) :
    hsN (partCE j Unit P (matchOut j 0 Unit n s (toSector X))) ≤
      Real.exp (-(J / 400) + 1 + (1 - 1 / 4000) ^ s * crossPot P) * hsN X := by
  have hr0 : (0 : ℝ) ≤ 1 - 1 / 4000 := by norm_num
  have hr1 : (1 - 1 / 4000 : ℝ) ≤ 1 := by norm_num
  rcases (hsN_nonneg X).eq_or_lt with h0 | h0
  · have hX0 : X = 0 := eq_zero_of_hsN_eq_zero h0.symm
    have h1 : partCE j Unit P (matchOut j 0 Unit n s (toSector X)) = 0 := by
      rw [hX0, toSector_zero, map_zero, map_zero]
    rw [h1, hsN_zero_eq]
    exact mul_nonneg (Real.exp_pos _).le (hsN_nonneg X)
  · have claim : ∀ s : ℕ, ∀ P : List (Finset (Fin n)), ValidP P →
        hsN (partCE j Unit P (matchOut j 0 Unit n s (toSector X))) ≤
          Real.exp (-((J : ℝ) / 400) + (1 - (1 - 1 / 4000 : ℝ) ^ s) + (1 - 1 / 4000 : ℝ) ^ s * crossPot P) *
            hsN X := by
      intro s
      induction s with
      | zero =>
        intro P hP
        rw [matchOut_zero]
        obtain ⟨B, hB, hmax⟩ := hP.exists_largest hn
        by_cases hBJ : (Bᶜ).card ≤ J
        · rw [partCE_eq_zero_of_orthogonal hX hP hB hBJ, hsN_zero_eq]
          exact mul_nonneg (Real.exp_pos _).le h0.le
        · have h1 : (J : ℝ) ≤ (Bᶜ).card := by exact_mod_cast (not_le.1 hBJ).le
          have h2 := card_compl_le_sepRho hP hn hmax
          have h3 : sepRho P / 400 ≤ crossPot P := by
            unfold crossPot
            linarith only [potPhi_nonneg P]
          have h4 : hsN (partCE j Unit P (toSector X)) ≤ hsN X :=
            (hsN_map_le (isCondExp_partCE (q := q) j Unit hP.1) (toSector X)).trans_eq (hsN_toSector X)
          refine h4.trans (le_mul_of_one_le_left h0.le (Real.one_le_exp ?_))
          rw [pow_zero, one_mul]
          linarith only [h1, h2, h3]
      | succ s ih =>
        intro P hP
        have ha : (0 : ℝ) ≤ (1 - 1 / 4000 : ℝ) ^ s := pow_nonneg hr0 s
        have ha' : (1 - 1 / 4000 : ℝ) ^ s ≤ 1 := pow_le_one₀ hr0 hr1
        refine (hsN_partCE_matchOut_succ_le j Unit hq hn (toSector X) s ha ha' h0 ih hP).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h0.le)
        rw [pow_succ]
        obtain ⟨a, haa⟩ : ∃ a, a = (1 - 1 / 4000 : ℝ) ^ s := ⟨_, rfl⟩
        rw [← haa] at ha ⊢
        have h1 := mul_nonneg ha (sub_nonneg.2 (crossPot_le hP hn))
        have h2 : a * (1 + 2 * sepRho P - crossPot P) = a + 2 * (a * sepRho P) - a * crossPot P := by ring
        have h3 : -((J : ℝ) / 400) + (1 - a) + a * crossPot P - a / 2000 * sepRho P =
            -((J : ℝ) / 400) + (1 - a) + a * crossPot P - (a * sepRho P) / 2000 := by ring
        have h4 : -((J : ℝ) / 400) + (1 - a * (1 - 1 / 4000)) + a * (1 - 1 / 4000) * crossPot P =
            -((J : ℝ) / 400) + (1 - a) + a / 4000 + a * crossPot P - (a * crossPot P) / 4000 := by ring
        rw [h2] at h1
        rw [h3, h4]
        linarith only [h1]
    refine (claim s P hP).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h0.le)
    linarith only [pow_nonneg hr0 s]

/-! ## One layer -/

theorem partCE_singlesP_matchOut_succ (hn : Even n) (s : ℕ)
    (Y : Matrix (PReg n q j 0 × Unit) (PReg n q j 0 × Unit) ℂ) :
    partCE j Unit (singlesP n) (matchOut j 0 Unit n (s + 1) Y) = matchOut j 0 Unit n (s + 1) Y := by
  have h : ∀ σ : Equiv.Perm (Fin n),
      partCE j Unit (singlesP n) (chanList j 0 Unit (matchLayer σ) (matchOut j 0 Unit n s Y)) =
        chanList j 0 Unit (matchLayer σ) (matchOut j 0 Unit n s Y) := fun σ =>
    partCE_chanList_singlesP j Unit (fun x => exists_mem_matchLayer hn σ x) _
  rw [matchOut_succ, layerAvg, map_smul, map_sum, Finset.sum_congr rfl fun σ _ => h σ]

/-- The squared norms after `t` layers are log-convex, so that the decay of one layer is the fastest. -/
theorem pow_mul_hsN_le_hsN_pow {c : ℝ} (hc : 0 ≤ c) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (h : c * hsN X = hsN (matchMean q j n X)) (s : ℕ) :
    c ^ s * hsN X ≤ hsN ((matchMean q j n ^ s) X) := by
  have e0 : (matchMean q j n ^ 0) X = X := LinearMap.congr_fun (pow_zero (matchMean q j n)) X
  have hstep : ∀ t : ℕ, c * hsN ((matchMean q j n ^ t) X) ≤ hsN ((matchMean q j n ^ (t + 1)) X) := by
    intro t
    induction t with
    | zero =>
      rw [← matchMean_pow_apply 0 X, e0]
      exact h.le
    | succ t ih =>
      obtain ⟨Y, hY⟩ : ∃ Y, Y = (matchMean q j n ^ t) X := ⟨_, rfl⟩
      rw [← matchMean_pow_apply (t + 1) X]
      rw [← matchMean_pow_apply t X, ← hY] at ih ⊢
      have h1 : hsN (matchMean q j n Y) ^ 2 ≤ hsN Y * hsN (matchMean q j n (matchMean q j n Y)) := by
        have h2 : hsRe Y (matchMean q j n (matchMean q j n Y)) = hsN (matchMean q j n Y) :=
          hsRe_matchMean_symm Y (matchMean q j n Y)
        rw [← h2]
        exact Rqc.sq_hsRe_le_mul _ _
      have h3 := hsN_nonneg (matchMean q j n (matchMean q j n Y))
      rcases (hsN_nonneg (matchMean q j n Y)).eq_or_lt with h4 | h4
      · rw [← h4, mul_zero]
        exact h3
      · refine le_of_mul_le_mul_right ?_ h4
        calc c * hsN (matchMean q j n Y) * hsN (matchMean q j n Y) = c * hsN (matchMean q j n Y) ^ 2 := by ring
          _ ≤ c * (hsN Y * hsN (matchMean q j n (matchMean q j n Y))) := mul_le_mul_of_nonneg_left h1 hc
          _ = c * hsN Y * hsN (matchMean q j n (matchMean q j n Y)) := by ring
          _ ≤ hsN (matchMean q j n Y) * hsN (matchMean q j n (matchMean q j n Y)) := mul_le_mul_of_nonneg_right ih h3
          _ = hsN (matchMean q j n (matchMean q j n Y)) * hsN (matchMean q j n Y) := mul_comm _ _
  induction s with
  | zero => rw [e0, pow_zero, one_mul]
  | succ s ih =>
    calc c ^ (s + 1) * hsN X = c * (c ^ s * hsN X) := by ring
      _ ≤ c * hsN ((matchMean q j n ^ s) X) := mul_le_mul_of_nonneg_left ih hc
      _ ≤ _ := hstep s

/-- **One layer far from the permutations of the copies.** -/
theorem hsN_matchMean_le_of_orthogonal [NeZero q] (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) {J : ℕ} (hJ : 800 ≤ J)
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : ∀ Z ∈ nearPerm n q j J, (Zᴴ * X).trace = 0) :
    hsN (matchMean q j n X) ≤
      Real.exp (-(((J : ℝ) / 400 - 2) / (4000 * Real.log (2 * n + 1) + 1))) * hsN X := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hJr : (800 : ℝ) ≤ J := by exact_mod_cast hJ
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (2 * (n : ℝ) + 1) := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hL]
    exact Real.log_pos (by linarith only [hnr])
  obtain ⟨D, hD⟩ : ∃ D, D = (J : ℝ) / 400 - 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by linarith only [hD, hJr]
  rw [← hL, ← hD]
  rcases (hsN_nonneg X).eq_or_lt with h0 | h0
  · have h1 := hsN_matchMean_le_hsN X
    rw [← h0] at h1 ⊢
    rw [mul_zero]
    exact h1
  -- the number of layers
  obtain ⟨s, hs⟩ : ∃ s, s = ⌈4000 * L⌉₊ := ⟨_, rfl⟩
  have hs1 : 4000 * L ≤ s := by
    rw [hs]
    exact Nat.le_ceil _
  have hs2 : (s : ℝ) ≤ 4000 * L + 1 := by
    rw [hs]
    exact (Nat.ceil_lt_add_one (by linarith only [hL0])).le
  have hs0 : (0 : ℝ) < s := by linarith only [hs1, hL0]
  have hs3 : s ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hs0
    exact lt_irrefl _ hs0
  -- the output of `s` layers
  have h1 : hsN ((matchMean q j n ^ s) X) ≤ Real.exp (-D) * hsN X := by
    have e1 := hsN_partCE_matchOut_le_of_orthogonal hq hn1 hX s (validP_singlesP n)
    obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs3
    have e2 : partCE j Unit (singlesP n) (matchOut j 0 Unit n s (toSector X)) =
        matchOut j 0 Unit n s (toSector X) := by
      rw [hs']
      exact partCE_singlesP_matchOut_succ hn s' _
    rw [e2, matchOut_toSector, hsN_toSector] at e1
    refine e1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h0.le)
    have e3 : crossPot (singlesP n) ≤ 2 * (n : ℝ) + 1 := by
      linarith only [crossPot_le (validP_singlesP n) hn1, sepRho_le (singlesP n)]
    have e4 : (1 - 1 / 4000 : ℝ) ^ s ≤ (2 * (n : ℝ) + 1)⁻¹ := by
      calc (1 - 1 / 4000 : ℝ) ^ s ≤ Real.exp (-(1 / 4000)) ^ s :=
            pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) s
        _ = Real.exp (s * -(1 / 4000)) := (Real.exp_nat_mul _ s).symm
        _ ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith only [hs1])
        _ = (2 * (n : ℝ) + 1)⁻¹ := by rw [Real.exp_neg, hL, Real.exp_log (by linarith only [hnr])]
    have e5 : (1 - 1 / 4000 : ℝ) ^ s * crossPot (singlesP n) ≤ 1 := by
      calc (1 - 1 / 4000 : ℝ) ^ s * crossPot (singlesP n) ≤ (2 * (n : ℝ) + 1)⁻¹ * (2 * (n : ℝ) + 1) :=
            mul_le_mul e4 e3 (crossPot_nonneg _) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    linarith only [e5, hD]
  -- one layer
  obtain ⟨c, hc⟩ : ∃ c, c = hsN (matchMean q j n X) / hsN X := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact div_nonneg (hsN_nonneg _) h0.le
  have hcX : c * hsN X = hsN (matchMean q j n X) := by
    rw [hc]
    exact div_mul_cancel₀ _ h0.ne'
  have h2 : c ^ s ≤ Real.exp (-D) :=
    le_of_mul_le_mul_right ((pow_mul_hsN_le_hsN_pow hc0 hcX s).trans h1) h0
  have h3 : Real.exp (-(D / s)) ^ s = Real.exp (-D) := by
    rw [← Real.exp_nat_mul]
    refine congrArg Real.exp ?_
    rw [mul_neg, mul_comm, div_mul_cancel₀ _ hs0.ne']
  have h4 : c ≤ Real.exp (-(D / s)) := by
    refine le_of_pow_le_pow_left₀ hs3 (Real.exp_pos _).le ?_
    rw [h3]
    exact h2
  have h5 : D / (4000 * L + 1) ≤ D / s := div_le_div_of_nonneg_left hD0 hs0 hs2
  rw [← hcX]
  exact mul_le_mul_of_nonneg_right (h4.trans (Real.exp_le_exp.2 (neg_le_neg h5))) h0.le

end StrongKDesign.MatchingStrongRelative

end
