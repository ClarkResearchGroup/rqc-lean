import PathGap.Twirl
import RqcLean.Circuit.Local
import RqcLean.Haar.Weingarten.LieIndex
import RqcLean.Haar.Weingarten.LieOverlap

/-!
# Twirls over a set of sites

For a set `S` of sites, `regionTwirl q t S` is the twirl `X ↦ ∫ u^{⊗t} X (u^{⊗t})ᴴ du` over a Haar unitary `u` on the
sites of `S`. The edge twirl is the case `S = {i, i + 1}`, the global twirl the case of all sites. The operator `u` on
the sites of `S`, extended by the identity on the other sites, is `Rqc.embedGate S u`.

## Main results

* `regionRep S`, `embedGateHom S`: `embedGate S` as a continuous homomorphism of unitary groups and as an algebra
  homomorphism;
* `edgeTwirlL_eq_regionTwirl`, `globalTwirlL_eq_regionTwirl`;
* **`regionTwirl_union_fixed`**: an operator fixed by the twirls over `S` and over `T` is fixed by the twirl over
  `S ∪ T`, if `S` and `T` have a common site and `q ≥ 2`;
* **`globalTwirlL_of_edge_fixed`**: an operator fixed by every edge twirl is fixed by the global twirl;
* `regionTwirl_comm`, `edgeTwirlL_comm`: twirls over disjoint sets of sites commute.

For the union, `X` commutes with `u^{⊗t}` for the unitaries `u` on `S`, hence with the infinitesimal action
`∑_c 1 ⊗ ⋯ ⊗ M ⊗ ⋯ ⊗ 1` of every matrix `M` on `S`, and the same holds for `T`. The matrices whose infinitesimal action
commutes with `X` form a complex Lie algebra. It contains all matrices on `S` and on `T`, hence all matrices on `S ∪ T`
(`Rqc.Weingarten.mem_of_lie_overlap`), and by Newton's identities `X` commutes with `A^{⊗t}` for every `A` on `S ∪ T`.
-/

open Matrix MeasureTheory Rqc
open Rqc.Weingarten (lieActι lieCommutant mem_lieCommutant)

noncomputable section

namespace PathGap

variable {n q : ℕ}

/-! ## Operators on a set of sites -/

section Embed

variable (S : Finset (Fin n))

theorem continuous_embedGate :
    Continuous fun u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ => embedGate S u := by
  refine continuous_matrix fun x y => ?_
  simp only [embedGate_apply]
  exact (continuous_id.matrix_elem _ _).mul continuous_const

/-- `u ↦ embedGate S u` as a continuous homomorphism of unitary groups. -/
def regionRep : UG (↥S → Fin q) →ₜ* UG (Reg n q) where
  toMonoidHom := embedUG S
  continuous_toFun := ((continuous_embedGate S).comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_regionRep (u : UG (↥S → Fin q)) :
    (regionRep S u : Matrix (Reg n q) (Reg n q) ℂ) = embedGate S (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) := rfl

/-- `embedGate S` as an algebra homomorphism. -/
def embedGateHom : Matrix (↥S → Fin q) (↥S → Fin q) ℂ →ₐ[ℂ] Matrix (Reg n q) (Reg n q) ℂ :=
  AlgHom.ofLinearMap { toFun := embedGate S, map_add' := embedGate_add S, map_smul' := embedGate_smul S }
    (embedGate_one S) fun u v => (embedGate_mul S u v).symm

theorem embedGateHom_apply (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) : embedGateHom S u = embedGate S u := rfl

end Embed

/-! ## The twirl over a set of sites -/

/-- The twirl `X ↦ ∫ u^{⊗t} X (u^{⊗t})ᴴ du` over a Haar unitary `u` on the sites of `S`. -/
def regionTwirl (q t : ℕ) (S : Finset (Fin n)) : Op n q t →ₗ[ℂ] Op n q t :=
  groupTwirl (haarι (↥S → Fin q)) ((tpowRepι t (Reg n q)).comp (regionRep S))

theorem isHSProjection_regionTwirl (q t : ℕ) (S : Finset (Fin n)) : IsHSProjection (regionTwirl q t S) :=
  isHSProjection_groupTwirl _ _

/-- `X` is fixed by the twirl over `S` iff it commutes with `u^{⊗t}` for every unitary `u` on `S`. -/
theorem regionTwirl_eq_self_iff {t : ℕ} {S : Finset (Fin n)} {X : Op n q t} :
    regionTwirl q t S X = X ↔ ∀ u : UGι (↥S → Fin q),
      tpowι t (embedGateHom S (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)) * X =
        X * tpowι t (embedGateHom S (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)) :=
  groupTwirl_eq_self_iff (haarι (↥S → Fin q))

/-! ### Edges and the whole path -/

/-- The two sites of the edge `(i, i + 1)`. -/
def edgeSites (i : Fin (n - 1)) : Finset (Fin n) := {siteL i, siteR i}

/-- A configuration of the two sites of an edge as a pair of values. -/
def edgeConf (q : ℕ) (i : Fin (n - 1)) : (↥(edgeSites i) → Fin q) ≃ Fin q × Fin q where
  toFun x := (x ⟨siteL i, by simp [edgeSites]⟩, x ⟨siteR i, by simp [edgeSites]⟩)
  invFun p k := if k.1 = siteL i then p.1 else p.2
  left_inv x := by
    funext ⟨k, hk⟩
    rcases Finset.mem_insert.1 hk with h | h
    · subst h; simp
    · have h' := Finset.mem_singleton.1 h
      subst h'; simp [(siteL_ne_siteR i).symm]
  right_inv p := by simp [(siteL_ne_siteR i).symm]

theorem embedGate_edgeSites (i : Fin (n - 1)) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate (edgeSites i) (Matrix.reindex (edgeConf q i).symm (edgeConf q i).symm u) = gateAt i u := by
  ext x y
  rw [embedGate_apply']
  simp only [edgeSites, Finset.mem_insert, Finset.mem_singleton, not_or, and_imp, mul_ite, mul_one, mul_zero]
  rfl

/-- The edge twirl is the twirl over the two sites of the edge. -/
theorem edgeTwirlL_eq_regionTwirl (q t : ℕ) (i : Fin (n - 1)) : edgeTwirlL q t i = regionTwirl q t (edgeSites i) := by
  refine LinearMap.ext fun X => groupTwirl_eq_of_range (haarι (Fin q × Fin q)) (haarι _) (fun u => ?_) (fun v => ?_) X
  · refine ⟨⟨_, reindex_mem_unitary (edgeConf q i).symm u.2⟩, ?_⟩
    exact congrArg (tpowι t) (embedGate_edgeSites i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)).symm
  · refine ⟨⟨_, reindex_mem_unitary (edgeConf q i) v.2⟩, ?_⟩
    refine congrArg (tpowι t) (Eq.trans ?_ (embedGate_edgeSites i _))
    refine congrArg (embedGate (edgeSites i)) ?_
    ext a b
    simp

/-- The global twirl is the twirl over all sites. -/
theorem globalTwirlL_eq_regionTwirl (q t n : ℕ) : globalTwirlL q t n = regionTwirl q t Finset.univ := by
  let ψ : Reg n q ≃ (↥(Finset.univ : Finset (Fin n)) → Fin q) :=
    { toFun := fun x k => x k
      invFun := fun a k => a ⟨k, Finset.mem_univ k⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine LinearMap.ext fun X => groupTwirl_eq_of_range (haarι (Reg n q)) (haarι _) (fun U => ?_)
    (fun u => ⟨regionRep Finset.univ u, rfl⟩) X
  refine ⟨⟨Matrix.reindex ψ ψ (U : Matrix (Reg n q) (Reg n q) ℂ), reindex_mem_unitary ψ U.2⟩, ?_⟩
  refine congrArg (tpowι t) ?_
  ext x y
  refine ((embedGate_apply' Finset.univ _ x y).trans ?_).symm
  simp [ψ]

/-! ## Two sets with a common site -/

/-- An operator fixed by the twirl over `S` commutes with the infinitesimal action of every matrix on `S`. -/
theorem embedGateHom_mem_lieCommutant {t : ℕ} {S : Finset (Fin n)} {X : Op n q t} (hS : regionTwirl q t S X = X)
    (M : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) : embedGateHom S M ∈ lieCommutant t X :=
  Rqc.Weingarten.lieActι_comm_of_unitary (embedGateHom S) (regionTwirl_eq_self_iff.1 hS) M

/-- A configuration of `S ∪ T` is a configuration of `S \ T`, one of `S ∩ T` and one of `T \ S`. -/
def unionConf (q : ℕ) (S T : Finset (Fin n)) :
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

/-- **Twirls over two sets with a common site.** An operator fixed by the twirls over `S` and over `T` is fixed by the
twirl over `S ∪ T`, if `S ∩ T` is nonempty and `q ≥ 2`. -/
theorem regionTwirl_union_fixed (hq : 2 ≤ q) {t : ℕ} {S T : Finset (Fin n)} (hST : (S ∩ T).Nonempty) {X : Op n q t}
    (hS : regionTwirl q t S X = X) (hT : regionTwirl q t T X = X) : regionTwirl q t (S ∪ T) X = X := by
  -- the matrices on `S ∪ T`, in the coordinates of `unionConf`, whose infinitesimal action commutes with `X`
  let f := unionConf q S T
  let φ := (embedGateHom (q := q) (S ∪ T)).comp (Matrix.reindexAlgEquiv ℂ ℂ f.symm).toAlgHom
  have hφ : ∀ M x y, φ M x y =
      M (f fun i => x i) (f fun i => y i) * if ∀ i, i ∉ S ∪ T → x i = y i then 1 else 0 :=
    fun M x y => embedGate_apply' (S ∪ T) _ x y
  have hβ : 1 < Fintype.card (↥(S ∩ T) → Fin q) := by
    obtain ⟨s, hs⟩ := hST
    have : Nonempty ↥(S ∩ T) := ⟨⟨s, hs⟩⟩
    have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.2 hq
    exact Fintype.one_lt_card
  have hall : ∀ M, M ∈ (lieCommutant t X).comap φ.toLinearMap := by
    refine Rqc.Weingarten.mem_of_lie_overlap hβ _ (fun M hM N hN => ?_) (fun M => ?_) (fun M => ?_)
    · change φ (M * N - N * M) ∈ lieCommutant t X
      rw [map_sub, map_mul, map_mul]
      exact Rqc.Weingarten.lieCommutant_commutator hM hN
    · -- a matrix on `(S \ T) × (S ∩ T)` acts on `S`
      let g : (↥S → Fin q) → (↥(S \ T) → Fin q) × (↥(S ∩ T) → Fin q) := fun w =>
        (fun i => w ⟨i.1, (Finset.mem_sdiff.1 i.2).1⟩, fun i => w ⟨i.1, (Finset.mem_inter.1 i.2).1⟩)
      change φ _ ∈ lieCommutant t X
      refine Eq.subst (motive := (· ∈ lieCommutant t X)) ?_ (embedGateHom_mem_lieCommutant hS (M.submatrix g g))
      symm
      ext x y
      rw [hφ, embedGateHom_apply, embedGate_apply']
      have hiff : (∀ i, i ∉ S → x i = y i) ↔ (∀ i, i ∉ S ∪ T → x i = y i) ∧
          (f fun i => x i).2.2 = (f fun i => y i).2.2 := by
        constructor
        · intro h
          exact ⟨fun s hs => h s fun h' => hs (Finset.mem_union_left T h'),
            funext fun i => h i.1 (Finset.mem_sdiff.1 i.2).2⟩
        · rintro ⟨h1, h2⟩ s hs
          by_cases hsT : s ∈ T
          · exact congrFun h2 ⟨s, Finset.mem_sdiff.2 ⟨hsT, hs⟩⟩
          · exact h1 s (by simp [hs, hsT])
      simp only [Matrix.of_apply, hiff, ite_and, mul_ite, mul_one, mul_zero]
      rfl
    · -- a matrix on `(S ∩ T) × (T \ S)` acts on `T`
      let g : (↥T → Fin q) → (↥(S ∩ T) → Fin q) × (↥(T \ S) → Fin q) := fun w =>
        (fun i => w ⟨i.1, (Finset.mem_inter.1 i.2).2⟩, fun i => w ⟨i.1, (Finset.mem_sdiff.1 i.2).1⟩)
      change φ _ ∈ lieCommutant t X
      refine Eq.subst (motive := (· ∈ lieCommutant t X)) ?_ (embedGateHom_mem_lieCommutant hT (M.submatrix g g))
      symm
      ext x y
      rw [hφ, embedGateHom_apply, embedGate_apply']
      have hiff : (∀ i, i ∉ T → x i = y i) ↔ (∀ i, i ∉ S ∪ T → x i = y i) ∧
          (f fun i => x i).1 = (f fun i => y i).1 := by
        constructor
        · intro h
          exact ⟨fun s hs => h s fun h' => hs (Finset.mem_union_right S h'),
            funext fun i => h i.1 (Finset.mem_sdiff.1 i.2).2⟩
        · rintro ⟨h1, h2⟩ s hs
          by_cases hsS : s ∈ S
          · exact congrFun h2 ⟨s, Finset.mem_sdiff.2 ⟨hsS, hs⟩⟩
          · exact h1 s (by simp [hs, hsS])
      simp only [Matrix.of_apply, hiff, ite_and, mul_ite, mul_one, mul_zero]
      rfl
  refine regionTwirl_eq_self_iff.2 fun u => ?_
  refine Rqc.Weingarten.commute_tpowι_of_commute_lieActι_pow _ fun j _ => ?_
  have h := hall (Matrix.reindexAlgEquiv ℂ ℂ f ((u : Matrix (↥(S ∪ T) → Fin q) (↥(S ∪ T) → Fin q) ℂ) ^ j))
  have hu : φ (Matrix.reindexAlgEquiv ℂ ℂ f ((u : Matrix (↥(S ∪ T) → Fin q) (↥(S ∪ T) → Fin q) ℂ) ^ j)) =
      embedGateHom (S ∪ T) (u : Matrix (↥(S ∪ T) → Fin q) (↥(S ∪ T) → Fin q) ℂ) ^ j := by
    rw [← map_pow]
    change embedGateHom (S ∪ T) _ = _
    congr 1
    ext x y
    simp
  change φ _ ∈ lieCommutant t X at h
  rw [hu] at h
  exact h

/-! ## Common fixed points of the edge twirls -/

/-- **An operator fixed by every edge twirl is fixed by the global twirl.** -/
theorem globalTwirlL_of_edge_fixed (hq : 2 ≤ q) {t : ℕ} (hn : 2 ≤ n) {X : Op n q t}
    (h : ∀ i : Fin (n - 1), edgeTwirlL q t i X = X) : globalTwirlL q t n X = X := by
  -- the first `c` sites, for `c = 2, …, n`
  let first : ℕ → Finset (Fin n) := fun c => Finset.univ.filter fun j => j.1 < c
  have hfirst : ∀ c (j : Fin n), j ∈ first c ↔ j.1 < c := fun c j => by simp [first]
  have hedge : ∀ i (j : Fin n), j ∈ edgeSites i ↔ j.1 = i.1 ∨ j.1 = i.1 + 1 := fun i j => by
    simp [edgeSites, siteL, siteR, Fin.ext_iff]
  have hfix : ∀ i, regionTwirl q t (edgeSites i) X = X := fun i => by
    rw [← edgeTwirlL_eq_regionTwirl]
    exact h i
  have hind : ∀ c, 2 ≤ c → c ≤ n → regionTwirl q t (first c) X = X := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base =>
      intro _
      have h0 : first 2 = edgeSites ⟨0, by omega⟩ := by
        ext j
        rw [hfirst, hedge]
        change j.1 < 2 ↔ j.1 = 0 ∨ j.1 = 0 + 1
        omega
      rw [h0]
      exact hfix _
    | succ c hc ih =>
      intro hcn
      have hU : first (c + 1) = first c ∪ edgeSites ⟨c - 1, by omega⟩ := by
        ext j
        rw [Finset.mem_union, hfirst, hfirst, hedge]
        change j.1 < c + 1 ↔ j.1 < c ∨ j.1 = c - 1 ∨ j.1 = c - 1 + 1
        omega
      rw [hU]
      refine regionTwirl_union_fixed hq ⟨⟨c - 1, by omega⟩, ?_⟩ (ih (by omega)) (hfix _)
      rw [Finset.mem_inter, hfirst, hedge]
      exact ⟨by change c - 1 < c; omega, Or.inl rfl⟩
  have huniv : first n = Finset.univ := by
    ext j
    simp [hfirst]
  rw [globalTwirlL_eq_regionTwirl, ← huniv]
  exact hind n hn le_rfl

/-! ## Disjoint sets of sites -/

/-- Twirls over disjoint sets of sites commute. -/
theorem regionTwirl_comm (q t : ℕ) {S T : Finset (Fin n)} (hST : Disjoint S T) (X : Op n q t) :
    regionTwirl q t S (regionTwirl q t T X) = regionTwirl q t T (regionTwirl q t S X) := by
  refine groupTwirl_comm_of_commute _ _ (fun u v => ?_) X
  change tpowι t (embedGate S _) * tpowι t (embedGate T _) = tpowι t (embedGate T _) * tpowι t (embedGate S _)
  rw [← tpowι_mul, ← tpowι_mul, embedGate_comm_of_disjoint hST]

/-- The twirls over two edges without a common site commute. -/
theorem edgeTwirlL_comm (q t : ℕ) {i j : Fin (n - 1)} (hij : i.1 + 1 < j.1) (X : Op n q t) :
    edgeTwirlL q t i (edgeTwirlL q t j X) = edgeTwirlL q t j (edgeTwirlL q t i X) := by
  rw [edgeTwirlL_eq_regionTwirl, edgeTwirlL_eq_regionTwirl]
  refine regionTwirl_comm q t (Finset.disjoint_left.2 fun k hk hk' => ?_) X
  simp only [edgeSites, siteL, siteR, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk hk'
  omega

end PathGap

end
