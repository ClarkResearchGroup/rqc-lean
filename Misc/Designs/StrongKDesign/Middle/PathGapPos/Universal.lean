import RqcLean.Haar.Weingarten.LieIndex
import RqcLean.Haar.Weingarten.LieOverlap
import Misc.Designs.StrongKDesign.Middle.PathGapPos.Defs

/-!
# Overlapping regions are universal

If an operator on `r` copies of the register is fixed by the twirls over two regions `S` and `T` with a common site,
then it is fixed by the twirl over `S ∪ T` (part C of `Notes/plans/PATHGAP_POS_INTERFACE.md`).

Proof: `X` commutes with `u^{⊗r}` for `u` on `S`, hence with the infinitesimal action `Σ_m 1 ⊗ ⋯ ⊗ M ⊗ ⋯ ⊗ 1` of every
matrix `M` on `S` (`Rqc.Weingarten.lieActι_comm_of_unitary`), and the same for `T`. The matrices on `S ∪ T` whose
infinitesimal action commutes with `X` form a complex Lie algebra. It contains all matrices on `S` and on `T`, so it
contains all matrices on `S ∪ T` (`Rqc.Weingarten.mem_of_lie_overlap`). By Newton's identities `X` commutes with
`A^{⊗r}` for every `A` on `S ∪ T`.

## Main results

* `embedRegionHom S`: `embedRegion S` as an algebra homomorphism;
* `regTwirlR_eq_self_iff`: `X` is fixed by the twirl over `S` iff it commutes with all `(embedRegion S u)^{⊗r}`;
* `regionTripEquiv S T`: a configuration of `S ∪ T` is one of `S \ T`, one of `S ∩ T` and one of `T \ S`;
* **`regTwirlR_union_fixed`**.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (tpowι)
open Rqc.Weingarten (lieActι lieCommutant mem_lieCommutant)

variable {n q : ℕ}

/-- `embedRegion S` as an algebra homomorphism. -/
def embedRegionHom (S : Finset (Fin n)) :
    Matrix (↥S → Fin q) (↥S → Fin q) ℂ →ₐ[ℂ] Matrix (Reg n q) (Reg n q) ℂ :=
  AlgHom.ofLinearMap
    { toFun := embedRegion S
      map_add' := fun u v => by
        ext x y
        by_cases h : AgreeOff S x y <;> simp [embedRegion, h]
      map_smul' := fun c u => by
        ext x y
        by_cases h : AgreeOff S x y <;> simp [embedRegion, h] }
    (embedRegion_one S) fun u v => (embedRegion_mul S u v).symm

theorem embedRegionHom_apply (S : Finset (Fin n)) (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) :
    embedRegionHom S u = embedRegion S u := rfl

/-- `X` is fixed by the twirl over `S` iff it commutes with `(embedRegion S u)^{⊗r}` for all unitaries `u`. -/
theorem regTwirlR_eq_self_iff {r : ℕ} {S : Finset (Fin n)} {X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ} :
    regTwirlR q r S X = X ↔ ∀ u : UG (↥S → Fin q),
      tpowι r (embedRegionHom S (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)) * X =
        X * tpowι r (embedRegionHom S (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)) := by
  constructor
  · intro h u
    have hc := Rqc.inRepCommutant_groupTwirl (haar (↥S → Fin q)) ((rCopyRep r (Reg n q)).comp (regionRep S)) X u
    change _ * regTwirlR q r S X = regTwirlR q r S X * _ at hc
    rw [h] at hc
    exact hc
  · exact fun h => Rqc.groupTwirl_of_inRepCommutant _ h

/-- An operator fixed by the twirl over `S` commutes with the infinitesimal action of every matrix on `S`. -/
theorem lieActι_comm_of_fixed {r : ℕ} {S : Finset (Fin n)} {X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ}
    (hS : regTwirlR q r S X = X) (M : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) :
    embedRegionHom S M ∈ lieCommutant r X :=
  Rqc.Weingarten.lieActι_comm_of_unitary (embedRegionHom S) (regTwirlR_eq_self_iff.1 hS) M

/-- A configuration of `S ∪ T` is a configuration of `S \ T`, one of `S ∩ T` and one of `T \ S`. -/
def regionTripEquiv (S T : Finset (Fin n)) :
    (↥(S ∪ T) → Fin q) ≃ (↥(S \ T) → Fin q) × (↥(S ∩ T) → Fin q) × (↥(T \ S) → Fin q) where
  toFun w := (fun i => w ⟨i.1, Finset.mem_union_left T (Finset.mem_sdiff.1 i.2).1⟩,
    fun i => w ⟨i.1, Finset.mem_union_left T (Finset.mem_inter.1 i.2).1⟩,
    fun i => w ⟨i.1, Finset.mem_union_right S (Finset.mem_sdiff.1 i.2).1⟩)
  invFun t := fun i => if h : i.1 ∈ S then
      if h' : i.1 ∈ T then t.2.1 ⟨i.1, Finset.mem_inter.2 ⟨h, h'⟩⟩ else t.1 ⟨i.1, Finset.mem_sdiff.2 ⟨h, h'⟩⟩
    else t.2.2 ⟨i.1, Finset.mem_sdiff.2 ⟨(Finset.mem_union.1 i.2).resolve_left h, h⟩⟩
  left_inv w := by
    funext i
    by_cases h : i.1 ∈ S <;> by_cases h' : i.1 ∈ T <;> simp [h, h']
  right_inv t := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · have hi := Finset.mem_sdiff.1 i.2
      simp [hi.1, hi.2]
    · have hi := Finset.mem_inter.1 i.2
      simp [hi.1, hi.2]
    · have hi := Finset.mem_sdiff.1 i.2
      simp [hi.2]

/-- **Overlapping regions are universal**: an operator fixed by the twirls over `S` and over `T` is fixed by the twirl
over `S ∪ T`, if `S` and `T` have a common site and `q ≥ 2`. -/
theorem regTwirlR_union_fixed (hq : 2 ≤ q) {r : ℕ} {S T : Finset (Fin n)} (hST : (S ∩ T).Nonempty)
    {X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ} (hS : regTwirlR q r S X = X)
    (hT : regTwirlR q r T X = X) : regTwirlR q r (S ∪ T) X = X := by
  -- the matrices on `S ∪ T`, in the coordinates of `regionTripEquiv`, whose action commutes with `X`
  let f := regionTripEquiv (q := q) S T
  let φ := (embedRegionHom (q := q) (S ∪ T)).comp (Matrix.reindexAlgEquiv ℂ ℂ f.symm).toAlgHom
  have hφ : ∀ M x y, φ M x y =
      if AgreeOff (S ∪ T) x y then M (f (restrictB (S ∪ T) x)) (f (restrictB (S ∪ T) y)) else 0 :=
    fun M x y => rfl
  have hβ : 1 < Fintype.card (↥(S ∩ T) → Fin q) := by
    obtain ⟨s, hs⟩ := hST
    have : Nonempty ↥(S ∩ T) := ⟨⟨s, hs⟩⟩
    have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.2 hq
    exact Fintype.one_lt_card
  have hall : ∀ M, M ∈ (lieCommutant r X).comap φ.toLinearMap := by
    refine Rqc.Weingarten.mem_of_lie_overlap hβ _ (fun M hM N hN => ?_) (fun M => ?_) (fun M => ?_)
    · change φ (M * N - N * M) ∈ lieCommutant r X
      rw [map_sub, map_mul, map_mul]
      exact Rqc.Weingarten.lieCommutant_commutator hM hN
    · -- a matrix on `(S \ T) × (S ∩ T)` acts on `S`
      let g : (↥S → Fin q) → (↥(S \ T) → Fin q) × (↥(S ∩ T) → Fin q) := fun w =>
        (fun i => w ⟨i.1, (Finset.mem_sdiff.1 i.2).1⟩, fun i => w ⟨i.1, (Finset.mem_inter.1 i.2).1⟩)
      change φ _ ∈ lieCommutant r X
      refine Eq.subst (motive := (· ∈ lieCommutant r X)) ?_ (lieActι_comm_of_fixed hS (M.submatrix g g))
      symm
      ext x y
      rw [hφ, embedRegionHom_apply]
      have hiff : AgreeOff S x y ↔ AgreeOff (S ∪ T) x y ∧
          (f (restrictB (S ∪ T) x)).2.2 = (f (restrictB (S ∪ T) y)).2.2 := by
        constructor
        · intro h
          exact ⟨fun s hs => h s fun h' => hs (Finset.mem_union_left T h'),
            funext fun i => h i.1 (Finset.mem_sdiff.1 i.2).2⟩
        · rintro ⟨h1, h2⟩ s hs
          by_cases hsT : s ∈ T
          · exact congrFun h2 ⟨s, Finset.mem_sdiff.2 ⟨hsT, hs⟩⟩
          · exact h1 s (by simp [hs, hsT])
      simp only [embedRegion, Matrix.of_apply, hiff, ite_and, mul_ite, mul_one, mul_zero]
      rfl
    · -- a matrix on `(S ∩ T) × (T \ S)` acts on `T`
      let g : (↥T → Fin q) → (↥(S ∩ T) → Fin q) × (↥(T \ S) → Fin q) := fun w =>
        (fun i => w ⟨i.1, (Finset.mem_inter.1 i.2).2⟩, fun i => w ⟨i.1, (Finset.mem_sdiff.1 i.2).1⟩)
      change φ _ ∈ lieCommutant r X
      refine Eq.subst (motive := (· ∈ lieCommutant r X)) ?_ (lieActι_comm_of_fixed hT (M.submatrix g g))
      symm
      ext x y
      rw [hφ, embedRegionHom_apply]
      have hiff : AgreeOff T x y ↔ AgreeOff (S ∪ T) x y ∧
          (f (restrictB (S ∪ T) x)).1 = (f (restrictB (S ∪ T) y)).1 := by
        constructor
        · intro h
          exact ⟨fun s hs => h s fun h' => hs (Finset.mem_union_right S h'),
            funext fun i => h i.1 (Finset.mem_sdiff.1 i.2).2⟩
        · rintro ⟨h1, h2⟩ s hs
          by_cases hsS : s ∈ S
          · exact congrFun h2 ⟨s, Finset.mem_sdiff.2 ⟨hsS, hs⟩⟩
          · exact h1 s (by simp [hs, hsS])
      simp only [embedRegion, Matrix.of_apply, hiff, ite_and, mul_ite, mul_one, mul_zero]
      rfl
  refine regTwirlR_eq_self_iff.2 fun u => ?_
  refine Rqc.Weingarten.commute_tpowι_of_commute_lieActι_pow _ fun j _ => ?_
  have h := hall (Matrix.reindexAlgEquiv ℂ ℂ f ((u : Matrix (↥(S ∪ T) → Fin q) (↥(S ∪ T) → Fin q) ℂ) ^ j))
  have hu : φ (Matrix.reindexAlgEquiv ℂ ℂ f ((u : Matrix (↥(S ∪ T) → Fin q) (↥(S ∪ T) → Fin q) ℂ) ^ j)) =
      embedRegionHom (S ∪ T) (u : Matrix (↥(S ∪ T) → Fin q) (↥(S ∪ T) → Fin q) ℂ) ^ j := by
    rw [← map_pow]
    change embedRegionHom (S ∪ T) _ = _
    congr 1
    ext x y
    simp
  change φ _ ∈ lieCommutant r X at h
  rw [hu] at h
  exact h

end StrongKDesign
