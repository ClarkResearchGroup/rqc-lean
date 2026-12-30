import PathGap.Brickwork
import PathGap.Main
import PathGap.Qubit.ThreeSite
import PathGap.Qubit.FourSite.Main
import Designs.KCopies.Averages.DisjointGates
import Designs.KCopies.Averages.Region
import Designs.KCopies.Step2GatesToRegion.PathBlockRegister

/-!
# Region twirls on a few sites: facts from the library `PathGap`

Let `s` list some sites of the register. The slices of an operator on the `(p, p')` register along `s` are operators on
`p + p'` copies of the sites of `s`, and they turn the twirl over the sites `s(S)` into `PathGap.regionTwirl` over `S`
(`sliceMap_regionCE`). So facts of the library `PathGap` about twirls on a short register hold for the twirls `regionCE`
over any sites, in every sector `(p, p')` and with a reference system.

## Main results

* `sliceMap_regionCE`, `hsN_regionCE_le_of_regionTwirl`: the slices, and the transfer of a norm bound;
* **`regionCE_union_fixed`**: an operator fixed by the twirls over `S` and `T` is fixed by the twirl over `S ∪ T`, if `S`
  and `T` have a common site and `q ≥ 2`;
* **`hsN_regionCE_three_le`**: `‖E_{a,b} E_{b,c} − E_{a,b,c}‖² ≤ (q / (q² + 1))²` for `q ≥ 3`;
  `hsN_regionCE_three_le_of_threeSiteBound`: the same from `PathGap.ThreeSiteBound`;
* **`hsN_regionCE_three_le_qubit`**: `‖E_{a,b} E_{b,c} − E_{a,b,c}‖² ≤ 1/4` for `q = 2`;
* **`hsN_regionCE_four_le_qubit`**: `‖E_{a,b} E_{b,c,d} − E_{a,b,c,d}‖² ≤ 4/21` for `q = 2`.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n b q : ℕ}

section Slices

variable (s : Fin b ↪ Fin n) (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The sites of `S` as the sites of `s(S)`. -/
def mapSiteEquiv (S : Finset (Fin b)) : ↥S ≃ ↥(S.map s) :=
  Equiv.ofBijective (fun j => ⟨s j, mem_map_of_mem s j.2⟩)
    ⟨fun _ _ h => Subtype.ext (s.injective (congrArg Subtype.val h)), fun k => by
      obtain ⟨j, hj, hk⟩ := mem_map.1 k.2
      exact ⟨⟨j, hj⟩, Subtype.ext hk⟩⟩

/-- Configurations of the sites `s(S)` as configurations of `S`. -/
def mapConfEquiv (q : ℕ) (S : Finset (Fin b)) : (↥(S.map s) → Fin q) ≃ (↥S → Fin q) :=
  Equiv.arrowCongr (mapSiteEquiv s S).symm (Equiv.refl _)

theorem mapConfEquiv_apply (S : Finset (Fin b)) (z : ↥(S.map s) → Fin q) (j : ↥S) :
    mapConfEquiv s q S z j = z ⟨s j, mem_map_of_mem s j.2⟩ := rfl

/-- The unitary `u` on the sites `s(S)` as a unitary on `S`. -/
def mapUnitary (q : ℕ) (S : Finset (Fin b)) (u : UG (↥(S.map s) → Fin q)) : Matrix (↥S → Fin q) (↥S → Fin q) ℂ :=
  (reindexUG (mapConfEquiv s q S) u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)

theorem mapUnitary_apply (S : Finset (Fin b)) (u : UG (↥(S.map s) → Fin q)) (x y : StrongDesign.Reg n q) :
    mapUnitary s q S u (fun i => x (s i)) (fun i => y (s i)) =
      (u : Matrix (↥(S.map s) → Fin q) (↥(S.map s) → Fin q) ℂ) (restrictB (S.map s) x) (restrictB (S.map s) y) := by
  have e : ∀ x : StrongDesign.Reg n q, (mapConfEquiv s q S).symm (fun i : ↥S => x (s i)) = restrictB (S.map s) x :=
    fun x => by
      rw [Equiv.symm_apply_eq]
      rfl
  show (u : Matrix (↥(S.map s) → Fin q) (↥(S.map s) → Fin q) ℂ) ((mapConfEquiv s q S).symm _)
    ((mapConfEquiv s q S).symm _) = _
  rw [e, e]

/-- A gate on the sites `s(S)` as a gate on the sites `S` of the slice. -/
theorem embedRegion_map_apply (S : Finset (Fin b)) (u : UG (↥(S.map s) → Fin q)) (x y : StrongDesign.Reg n q) :
    embedRegion (S.map s) (u : Matrix (↥(S.map s) → Fin q) (↥(S.map s) → Fin q) ℂ) x y =
      Rqc.embedGate S (mapUnitary s q S u) (fun j => x (s j)) (fun j => y (s j)) *
        (if ∀ o : OutSite s, x o.1 = y o.1 then 1 else 0) := by
  rw [Rqc.embedGate_apply', mul_assoc, mapUnitary_apply]
  show (if AgreeOff (S.map s) x y then _ else _) = _
  by_cases h : AgreeOff (S.map s) x y
  · have h1 : ∀ i, i ∉ S → x (s i) = y (s i) := fun i hi => h _ (by simpa using hi)
    have h3 : ∀ o : OutSite s, x o.1 = y o.1 := fun o => h _ fun ho => by
      obtain ⟨j, _, hj⟩ := mem_map.1 ho
      exact o.2 j hj
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h3, mul_one, mul_one]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ i, i ∉ S → x (s i) = y (s i)
    · have h3 : ¬ ∀ o : OutSite s, x o.1 = y o.1 := fun h3 => h fun k hk => by
        by_cases hj : ∃ j, s j = k
        · obtain ⟨j, rfl⟩ := hj
          exact h1 j (by simpa using hk)
        · push Not at hj
          exact h3 ⟨k, hj⟩
      rw [ite_eq_right h3, mul_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul, mul_zero]

/-- The conjugation by a gate on the sites `s(S)` in the slices. -/
theorem sliceMap_conj_regionRep (w : RestReg s p p' α q × RestReg s p p' α q) (S : Finset (Fin b))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (u : UG (↥(S.map s) → Fin q)) :
    sliceMap (sliceEquiv s p p' α q) w
      ((((parRepA p p' α).comp (regionRep (S.map s))) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) * X *
        (((parRepA p p' α).comp (regionRep (S.map s))) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)ᴴ) =
      rCopy (p + p') (Rqc.embedGate S (mapUnitary s q S u)) * sliceMap (sliceEquiv s p p' α q) w X *
        (rCopy (p + p') (Rqc.embedGate S (mapUnitary s q S u)))ᴴ := by
  rw [coe_parRepA_comp_regionRep]
  exact sliceMap_sliceEquiv_conj s p p' α w _ _ (embedRegion_map_apply s S u) X

/-- **The slices along `s` turn the twirl over the sites `s(S)` into the twirl over `S`** on `p + p'` copies of the
sites of `s`. -/
theorem sliceMap_regionCE (w : RestReg s p p' α q × RestReg s p p' α q) (S : Finset (Fin b))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sliceMap (sliceEquiv s p p' α q) w (regionCE p p' α (S.map s) X) =
      PathGap.regionTwirl q (p + p') S (sliceMap (sliceEquiv s p p' α q) w X) := by
  rw [regionCE, groupTwirl_apply, sliceMap_mint]
  simp only [sliceMap_conj_regionRep]
  generalize sliceMap (sliceEquiv s p p' α q) w X = Z
  ext x y
  exact integral_reindexUG (mapConfEquiv s q S) fun v : UGι (↥S → Fin q) =>
    (rCopy (p + p') (Rqc.embedGate S (v : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)) * Z *
      (rCopy (p + p') (Rqc.embedGate S (v : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)))ᴴ) x y

omit [DecidableEq α] in
/-- The squared norm of an operator is the sum of the squared norms of its slices. -/
theorem sum_hsRe_sliceMap (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ∑ w, hsRe (sliceMap (sliceEquiv s p p' α q) w X) (sliceMap (sliceEquiv s p p' α q) w X) = hsRe X X := by
  show ∑ w, ((sliceMap (sliceEquiv s p p' α q) w X)ᴴ * sliceMap (sliceEquiv s p p' α q) w X).trace.re =
    (Xᴴ * X).trace.re
  rw [← sum_trace_sliceMap (sliceEquiv s p p' α q) X X, Complex.re_sum]

/-- **Transfer of a norm bound** for the product of two twirls from the sites of `s` alone to the register. -/
theorem hsN_regionCE_le_of_regionTwirl {S T : Finset (Fin b)} {c : ℝ}
    (h : ∀ Y : PathGap.Op b q (p + p'),
      hsRe (PathGap.regionTwirl q (p + p') S (PathGap.regionTwirl q (p + p') T Y) -
          PathGap.regionTwirl q (p + p') univ Y)
        (PathGap.regionTwirl q (p + p') S (PathGap.regionTwirl q (p + p') T Y) -
          PathGap.regionTwirl q (p + p') univ Y) ≤ c * hsRe Y Y)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsRe (regionCE p p' α (S.map s) (regionCE p p' α (T.map s) X) - regionCE p p' α (univ.map s) X)
        (regionCE p p' α (S.map s) (regionCE p p' α (T.map s) X) - regionCE p p' α (univ.map s) X) ≤
      c * hsRe X X := by
  rw [← sum_hsRe_sliceMap s p p' α, ← sum_hsRe_sliceMap s p p' α X, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [map_sub, sliceMap_regionCE, sliceMap_regionCE, sliceMap_regionCE]
  exact h _

end Slices

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-! ## The union of two sets -/

/-- **An operator fixed by the twirls over `S` and `T` is fixed by the twirl over `S ∪ T`**, if `S` and `T` have a common
site and `q ≥ 2`. -/
theorem regionCE_union_fixed (hq : 2 ≤ q) {S T : Finset (Fin n)} (hST : (S ∩ T).Nonempty)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hS : regionCE p p' α S X = X) (hT : regionCE p p' α T X = X) :
    regionCE p p' α (S ∪ T) X = X := by
  let s : Fin n ↪ Fin n := Function.Embedding.refl _
  have hmap : ∀ R : Finset (Fin n), R.map s = R := fun R => map_refl
  have key : ∀ w R, sliceMap (sliceEquiv s p p' α q) w (regionCE p p' α R X) =
      PathGap.regionTwirl q (p + p') R (sliceMap (sliceEquiv s p p' α q) w X) := fun w R => by
    have h := sliceMap_regionCE s p p' α w R X
    rwa [hmap] at h
  ext x y
  obtain ⟨⟨w, k, l⟩, hw⟩ := (sliceEquiv s p p' α q).surjective (x, y)
  have h := PathGap.regionTwirl_union_fixed hq hST (X := sliceMap (sliceEquiv s p p' α q) w X)
    (by rw [← key, hS]) (by rw [← key, hT])
  rw [← key] at h
  have h1 := congrFun (congrFun h k) l
  rwa [sliceMap_apply, sliceMap_apply, hw] at h1

/-! ## Three and four sites -/

/-- Three distinct sites in a row. -/
def threeEmb {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin n :=
  ⟨![a, b, c], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- Four distinct sites in a row. -/
def fourEmb {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Fin 4 ↪ Fin n :=
  ⟨![a, b, c, d], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- **Three sites, from the three-site bound of the library `PathGap`**:
`‖E_{a,b} E_{b,c} − E_{a,b,c}‖² ≤ (q / (q² + 1))²`. -/
theorem hsN_regionCE_three_le_of_threeSiteBound (h3 : PathGap.ThreeSiteBound q (p + p')) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsRe (regionCE p p' α {a, b} (regionCE p p' α {b, c} X) - regionCE p p' α {a, b, c} X)
        (regionCE p p' α {a, b} (regionCE p p' α {b, c} X) - regionCE p p' α {a, b, c} X) ≤
      PathGap.overlap q ^ 2 * hsRe X X := by
  let s := threeEmb hbc.symm hac.symm hab.symm
  have h1 : ({1, 2} : Finset (Fin 3)).map s = {a, b} := by
    rw [map_insert, map_singleton]; exact pair_comm b a
  have h2 : ({0, 1} : Finset (Fin 3)).map s = {b, c} := by
    rw [map_insert, map_singleton]; exact pair_comm c b
  have hu : (univ : Finset (Fin 3)).map s = {a, b, c} := by
    have : (univ : Finset (Fin 3)) = {2, 1, 0} := by decide
    rw [this, map_insert, map_insert, map_singleton]; rfl
  have key := hsN_regionCE_le_of_regionTwirl s p p' α (S := {1, 2}) (T := {0, 1}) (c := PathGap.overlap q ^ 2)
    (fun Y => ?_) X
  · rwa [h1, h2, hu] at key
  · have h := h3 Y
    have e0 : PathGap.edgeSites (n := 3) 0 = {0, 1} := by decide
    have e1 : PathGap.edgeSites (n := 3) 1 = {1, 2} := by decide
    rw [← PathGap.edgeTwirlL_apply, ← PathGap.edgeTwirlL_apply, ← PathGap.globalTwirlL_apply,
      PathGap.edgeTwirlL_eq_regionTwirl, PathGap.edgeTwirlL_eq_regionTwirl, PathGap.globalTwirlL_eq_regionTwirl,
      e0, e1] at h
    exact h

/-- **Three sites, `q ≥ 3`**: `‖E_{a,b} E_{b,c} − E_{a,b,c}‖² ≤ (q / (q² + 1))²`. -/
theorem hsN_regionCE_three_le (hq : 3 ≤ q) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsRe (regionCE p p' α {a, b} (regionCE p p' α {b, c} X) - regionCE p p' α {a, b, c} X)
        (regionCE p p' α {a, b} (regionCE p p' α {b, c} X) - regionCE p p' α {a, b, c} X) ≤
      PathGap.overlap q ^ 2 * hsRe X X :=
  hsN_regionCE_three_le_of_threeSiteBound p p' α (PathGap.threeSiteTheorem q (p + p') hq) hab hac hbc X

/-- **Three qubits**: `‖E_{a,b} E_{b,c} − E_{a,b,c}‖² ≤ (1/2)²`. -/
theorem hsN_regionCE_three_le_qubit {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (X : Matrix (PReg n 2 p p' × α) (PReg n 2 p p' × α) ℂ) :
    hsRe (regionCE p p' α {a, b} (regionCE p p' α {b, c} X) - regionCE p p' α {a, b, c} X)
        (regionCE p p' α {a, b} (regionCE p p' α {b, c} X) - regionCE p p' α {a, b, c} X) ≤
      (1 / 2) ^ 2 * hsRe X X := by
  let s := threeEmb hab hac hbc
  have h1 : ({0, 1} : Finset (Fin 3)).map s = {a, b} := by
    rw [map_insert, map_singleton]; rfl
  have h2 : ({1, 2} : Finset (Fin 3)).map s = {b, c} := by
    rw [map_insert, map_singleton]; rfl
  have h3 : (univ : Finset (Fin 3)).map s = {a, b, c} := by
    have : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [this, map_insert, map_insert, map_singleton]; rfl
  have key := hsN_regionCE_le_of_regionTwirl s p p' α (S := {0, 1}) (T := {1, 2}) (c := (1 / 2) ^ 2)
    (fun Y => ?_) X
  · rwa [h1, h2, h3] at key
  · have h := PathGap.Qubit.brickworkBound_three_half (p + p') Y
    have e0 : PathGap.edgeSites (n := 3) 0 = {0, 1} := by decide
    have e1 : PathGap.edgeSites (n := 3) 1 = {1, 2} := by decide
    have l0 : ∀ Z : PathGap.Op 3 2 (p + p'), PathGap.layerTwirl 2 (p + p') 3 0 Z = PathGap.edgeTwirl 2 (p + p') 0 Z :=
      fun Z => by
        have : ((List.finRange (3 - 1)).filter fun i => i.1 % 2 = 0) = [0] := by decide
        unfold PathGap.layerTwirl
        rw [this]
        rfl
    have l1 : ∀ Z : PathGap.Op 3 2 (p + p'), PathGap.layerTwirl 2 (p + p') 3 1 Z = PathGap.edgeTwirl 2 (p + p') 1 Z :=
      fun Z => by
        have : ((List.finRange (3 - 1)).filter fun i => i.1 % 2 = 1) = [1] := by decide
        unfold PathGap.layerTwirl
        rw [this]
        rfl
    rw [l0, l1, ← PathGap.edgeTwirlL_apply, ← PathGap.edgeTwirlL_apply, ← PathGap.globalTwirlL_apply,
      PathGap.edgeTwirlL_eq_regionTwirl, PathGap.edgeTwirlL_eq_regionTwirl, PathGap.globalTwirlL_eq_regionTwirl,
      e0, e1] at h
    exact h

/-- **Four qubits**: `‖E_{a,b} E_{b,c,d} − E_{a,b,c,d}‖² ≤ 4/21`. -/
theorem hsN_regionCE_four_le_qubit {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (X : Matrix (PReg n 2 p p' × α) (PReg n 2 p p' × α) ℂ) :
    hsRe (regionCE p p' α {a, b} (regionCE p p' α {b, c, d} X) - regionCE p p' α {a, b, c, d} X)
        (regionCE p p' α {a, b} (regionCE p p' α {b, c, d} X) - regionCE p p' α {a, b, c, d} X) ≤
      4 / 21 * hsRe X X := by
  let s := fourEmb hab hac had hbc hbd hcd
  have h1 : ({0, 1} : Finset (Fin 4)).map s = {a, b} := by
    rw [map_insert, map_singleton]; rfl
  have h2 : ({1, 2, 3} : Finset (Fin 4)).map s = {b, c, d} := by
    rw [map_insert, map_insert, map_singleton]; rfl
  have h3 : (univ : Finset (Fin 4)).map s = {a, b, c, d} := by
    have : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [this, map_insert, map_insert, map_insert, map_singleton]; rfl
  have key := hsN_regionCE_le_of_regionTwirl s p p' α (S := {0, 1}) (T := {1, 2, 3}) (c := 4 / 21) (fun Y => ?_) X
  · rwa [h1, h2, h3] at key
  · have h := (PathGap.fourSiteBound_iff (p + p')).1 (PathGap.fourSiteTheorem _) Y
    rwa [norm_sq_vecE, norm_sq_vecE] at h

end StrongKDesign

end
