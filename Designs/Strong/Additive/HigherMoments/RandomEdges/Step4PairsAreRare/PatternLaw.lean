import RqcLean.Entropy.Pinching.Family
import Designs.KCopies.Averages.RandomEdge
import Designs.Strong.Additive.HigherMoments.Criteria.WitnessWeight
import Designs.KCopies.Step4PairsAreRare.TwoDesign

/-!
# The law of the Bell pattern of the seeded state

Sector `(r + 1, r' + 1)`, label `(i, j)` (a forward and a conjugate copy). The projectors `Ω_x = latPair α {x} i j` of
the sites `x` commute, so they define for every pattern `S : Fin n → Bool` a projector `Π_S = latPat α i j S` (`Ω_x` for
`S x = true`, `1 - Ω_x` otherwise). The numbers `re tr(Π_S σ)` are the law of the set of sites on which the label is in
the Bell state.

## Main results

* `latPat_isProjFamily`: the `Ω_x` of one label are a family of commuting projections;
* `latPair_sandwich`, `latPair_singleton_sandwich`: `Ω Ω' Ω = q^{-2|B|} Ω` on one region for two labels sharing exactly
  one copy; `latPair_comm_of_disjoint_label`: labels sharing no copy commute; `latPair_comm_of_disjoint`: so do any two
  labels on disjoint regions;
* `latPair_insert`, `latPair_eq_of_insert`, `latPair_eq_noncommProd`: `latPair α A i j` is the product of the `Ω_x`,
  `x ∈ A`; `latPair_mul_latPat`, `latPair_eq_sum_latPat`: it is the sum of the `Π_S` with `S = true` on `A`;
* **`re_trace_pairEffect_annChanW_le`**: for an effect `M` on the two copies `i`, `j` and a state `ρ` without global Bell
  pairs, `re tr((M ⊗ 1) Φ^T ρ) ≤ tr M / (q^{2n} - 1) + η`, if `T` gates have `(1,1)` parallel error at most `η`;
* `trace_patProj_regionEpr`: `tr Π_S = q^{2n} ν₀(S)` on the two copies, `ν₀` the product law with weight `q⁻²` for `true`;
* **`patClose_annChanW`**: the seeded state `Φ^T ρ` satisfies `PatClose q η`: for every label the pattern law exceeds
  `(4/3) ν₀` by at most `η` in total.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## The site projectors of one label and of two labels -/

section Labels

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Any two labels commute on disjoint regions. -/
theorem latPair_comm_of_disjoint (hq : 1 ≤ q) {B B' : Finset (Fin n)} (hd : Disjoint B B') (i i' : Fin (r + 1))
    (j j' : Fin (r' + 1)) : Commute (latPair (q := q) α B i j) (latPair α B' i' j') :=
  (actsOn_latPair hq B i j).commute_of_disjoint hd (actsOn_latPair hq B' i' j')

/-- The site projectors of one label are commuting projections. -/
theorem latPat_isProjFamily (hq : 1 ≤ q) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    Rqc.IsProjFamily fun x : Fin n => latPair (q := q) α {x} i j where
  herm x := conjTranspose_latPair α {x} i j
  idem x := latPair_mul_self α hq {x} i j
  comm x y := by
    by_cases h : x = y
    · subst h; exact Commute.refl _
    · exact latPair_comm_of_disjoint hq (Finset.disjoint_singleton.2 h) i i j j

/-- Two labels that share exactly one copy, on one region: `Ω Ω' Ω = q^{-2|B|} Ω`. -/
theorem latPair_sandwich (hq : 1 ≤ q) (B : Finset (Fin n)) {i i' : Fin (r + 1)} {j j' : Fin (r' + 1)}
    (h : (i = i' ∧ j ≠ j') ∨ (i ≠ i' ∧ j = j')) :
    latPair (q := q) α B i j * latPair α B i' j' * latPair α B i j =
      (((q : ℂ) ^ B.card) ^ 2)⁻¹ • latPair α B i j := by
  have hE : Rqc.Weingarten.pairOp (q ^ B.card) i j * Rqc.Weingarten.pairOp (q ^ B.card) i' j' *
      Rqc.Weingarten.pairOp (q ^ B.card) i j = Rqc.Weingarten.pairOp (q ^ B.card) i j := by
    rcases h with ⟨rfl, hj⟩ | ⟨hi, rfl⟩
    · exact pairOp_mul_pairOp_mul_pairOp_of_ne_right i hj
    · exact pairOp_mul_pairOp_mul_pairOp_of_ne_left hi j
  rw [latPair_eq_locOp hq B i j, latPair_eq_locOp hq B i' j']
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← locOp_mul, ← locOp_mul, hE]
  congr 1
  push_cast
  ring

/-- Two labels that share exactly one copy, on one site: `Ω_x Ω'_x Ω_x = q⁻² Ω_x`. -/
theorem latPair_singleton_sandwich (hq : 1 ≤ q) (x : Fin n) {i i' : Fin (r + 1)} {j j' : Fin (r' + 1)}
    (h : (i = i' ∧ j ≠ j') ∨ (i ≠ i' ∧ j = j')) :
    latPair (q := q) α {x} i j * latPair α {x} i' j' * latPair α {x} i j =
      ((((q : ℝ)⁻¹ ^ 2 : ℝ)) : ℂ) • latPair α {x} i j := by
  rw [latPair_sandwich hq {x} h, Finset.card_singleton, pow_one]
  push_cast
  rw [inv_pow]

/-- Adding a site: `Ω_{A ∪ x} = Ω_x Ω_A`. -/
theorem latPair_insert (hq : 1 ≤ q) {x : Fin n} {A : Finset (Fin n)} (hx : x ∉ A) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : latPair (q := q) α (insert x A) i j = latPair α {x} i j * latPair α A i j := by
  rw [latPair_mul_of_disjoint hq (Finset.disjoint_singleton_left.2 hx), Finset.insert_eq]

/-- **Bridge to products over sites.** Every function of finite sets that is `1` on `∅` and gains the factor `Ω_x` when
the site `x` is added is `A ↦ latPair α A i j`. -/
theorem latPair_eq_of_insert (hq : 1 ≤ q) (i : Fin (r + 1)) (j : Fin (r' + 1))
    {F : Finset (Fin n) → Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (h0 : F ∅ = 1)
    (h1 : ∀ x A, x ∉ A → F (insert x A) = latPair α {x} i j * F A) (A : Finset (Fin n)) :
    F A = latPair α A i j := by
  induction A using Finset.induction_on with
  | empty => rw [h0, latPair_empty hq]
  | insert x A hx ih => rw [h1 x A hx, ih, latPair_insert hq hx]

/-- `latPair α A i j` as the (order-independent) product of the site projectors. -/
theorem latPair_eq_noncommProd (hq : 1 ≤ q) (i : Fin (r + 1)) (j : Fin (r' + 1)) (A : Finset (Fin n)) :
    A.noncommProd (fun x => latPair (q := q) α {x} i j)
      (fun x _ y _ _ => (latPat_isProjFamily hq i j).comm x y) = latPair α A i j :=
  latPair_eq_of_insert hq i j
    (F := fun A => A.noncommProd (fun x => latPair (q := q) α {x} i j)
      (fun x _ y _ _ => (latPat_isProjFamily hq i j).comm x y))
    (Finset.noncommProd_empty _ _) (fun _ _ hx => Finset.noncommProd_insert_of_notMem _ _ _ _ hx) A

/-- Labels that share no copy commute, on any two regions. -/
theorem latPair_comm_of_disjoint_label (hq : 1 ≤ q) {i i' : Fin (r + 1)} {j j' : Fin (r' + 1)} (hi : i ≠ i')
    (hj : j ≠ j') (B B' : Finset (Fin n)) : Commute (latPair (q := q) α B i j) (latPair α B' i' j') := by
  have hsite : ∀ x y : Fin n, Commute (latPair (q := q) α {x} i j) (latPair α {y} i' j') := by
    intro x y
    by_cases h : x = y
    · subst h
      rw [latPair_eq_locOp hq _ i j, latPair_eq_locOp hq _ i' j']
      refine (Commute.smul_right ?_ _).smul_left _
      show _ * _ = _ * _
      rw [← locOp_mul, ← locOp_mul, (pairOp_commute_of_ne hi hj).eq]
    · exact latPair_comm_of_disjoint hq (Finset.disjoint_singleton.2 h) i i' j j'
  have hone : ∀ (x : Fin n) (B' : Finset (Fin n)),
      Commute (latPair (q := q) α {x} i j) (latPair α B' i' j') := by
    intro x B'
    induction B' using Finset.induction_on with
    | empty => rw [latPair_empty hq]; exact Commute.one_right _
    | insert y A hy ih => rw [latPair_insert hq hy]; exact (hsite x y).mul_right ih
  induction B using Finset.induction_on with
  | empty => rw [latPair_empty hq]; exact Commute.one_left _
  | insert x A hx ih => rw [latPair_insert hq hx]; exact (hone x B').mul_left ih

end Labels

/-! ## The pattern projectors of one label -/

section Pattern

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

/-- The projector `Π_S` of the pattern `S` for the label `(i, j)`. -/
def latPat (i : Fin (r + 1)) (j : Fin (r' + 1)) (S : Fin n → Bool) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  Rqc.patProj (fun x : Fin n => latPair (q := q) α {x} i j) S

/-- `Ω_A Π_S = Π_S` if `S = true` on `A`, and `0` otherwise. -/
theorem latPair_mul_latPat (hq : 1 ≤ q) (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (S : Fin n → Bool) :
    latPair (q := q) α A i j * latPat α i j S = if ∀ x ∈ A, S x = true then latPat α i j S else 0 := by
  induction A using Finset.induction_on with
  | empty => simp [latPair_empty hq]
  | insert x A hx ih =>
    have h1 : latPair (q := q) α {x} i j * latPat α i j S = if S x then latPat α i j S else 0 :=
      (latPat_isProjFamily hq i j).mul_patProj x S
    rw [latPair_insert hq hx, Matrix.mul_assoc, ih]
    simp only [Finset.forall_mem_insert]
    by_cases hA : ∀ y ∈ A, S y = true <;> by_cases hS : S x = true <;> simp [hA, hS, h1]

/-- `Ω_A` is the sum of the `Π_S` with `S = true` on `A`. -/
theorem latPair_eq_sum_latPat (hq : 1 ≤ q) (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (q := q) α A i j = ∑ S : Fin n → Bool, if ∀ x ∈ A, S x = true then latPat α i j S else 0 := by
  have h : ∑ S : Fin n → Bool, latPat (q := q) α i j S = 1 := Rqc.sum_patProj _
  calc latPair (q := q) α A i j = latPair α A i j * ∑ S : Fin n → Bool, latPat α i j S := by
        rw [h, Matrix.mul_one]
    _ = _ := by
        rw [Matrix.mul_sum]
        exact Finset.sum_congr rfl fun S _ => latPair_mul_latPat α hq A i j S

/-- The operator `M ⊗ 1` for `M` acting on the forward copy `i` and the conjugate copy `j`. -/
def pairEffect (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  (M ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)).submatrix (pairSplit α i j) (pairSplit α i j)

omit [Fintype α] in
theorem pairEffect_regionEpr (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    pairEffect α (regionEpr (q := q) B) i j = latPair α B i j := rfl

omit [Fintype α] in
theorem pairEffect_one (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    pairEffect (n := n) (q := q) α 1 i j = 1 := by
  let _ : DecidableEq ((Reg n q × Reg n q) × (PReg n q r r' × α)) :=
    @instDecidableEqProd _ _ inferInstance inferInstance
  rw [pairEffect, one_kronecker_one]
  exact submatrix_one_equiv (pairSplit α i j)

omit [Fintype α] in
theorem pairEffect_zero (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    pairEffect (n := n) (q := q) α 0 i j = 0 := by
  rw [pairEffect, zero_kronecker]; rfl

omit [Fintype α] in
theorem pairEffect_add (M N : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : pairEffect α (M + N) i j = pairEffect α M i j + pairEffect α N i j := by
  rw [pairEffect, add_kronecker]; rfl

omit [Fintype α] in
theorem pairEffect_sub (M N : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : pairEffect α (M - N) i j = pairEffect α M i j - pairEffect α N i j := by
  rw [eq_sub_iff_add_eq, ← pairEffect_add, sub_add_cancel]

omit [Fintype α] in
theorem pairEffect_sum {κ : Type*} (s : Finset κ) (M : κ → Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    pairEffect α (∑ a ∈ s, M a) i j = ∑ a ∈ s, pairEffect α (M a) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pairEffect_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairEffect_add, ih]

theorem pairEffect_mul (M N : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : pairEffect α (M * N) i j = pairEffect α M i j * pairEffect α N i j := by
  rw [pairEffect, pairEffect, pairEffect, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

/-- `M ↦ M ⊗ 1` maps pattern projectors to pattern projectors. -/
theorem patProj_pairEffect (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    ∀ {m : ℕ} (P : Fin m → Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) (S : Fin m → Bool),
      Rqc.patProj (fun x => pairEffect α (P x) i j) S = pairEffect α (Rqc.patProj P S) i j := by
  intro m
  induction m with
  | zero => intro P S; rw [Rqc.patProj_zero, Rqc.patProj_zero, pairEffect_one]
  | succ m ih =>
    intro P S
    rw [Rqc.patProj_succ, Rqc.patProj_succ, ih (fun x => P x.castSucc), pairEffect_mul]
    congr 1
    cases S (Fin.last m)
    · rw [Rqc.projSel_false, Rqc.projSel_false, pairEffect_sub, pairEffect_one]
    · rfl

/-- `Π_S` acts on the two copies of the label only. -/
theorem latPat_eq_pairEffect (i : Fin (r + 1)) (j : Fin (r' + 1)) (S : Fin n → Bool) :
    latPat (q := q) α i j S = pairEffect α (Rqc.patProj (fun x : Fin n => regionEpr (q := q) {x}) S) i j :=
  patProj_pairEffect α i j (fun x : Fin n => regionEpr (q := q) {x}) S

end Pattern

/-! ## The trace of a pattern projector on the two copies -/

section Trace

variable {n q : ℕ}

/-- Product of the Bell projectors of disjoint regions, on the two copies alone. -/
theorem regionEpr_mul_of_disjoint (hq : 1 ≤ q) {B B' : Finset (Fin n)} (hd : Disjoint B B') :
    regionEpr (q := q) B * regionEpr B' = regionEpr (B ∪ B') := by
  have h := latPair_mul_of_disjoint (q := q) (r := 0) (r' := 0) (α := Unit) hq hd 0 0
  rw [← pairEffect_regionEpr, ← pairEffect_regionEpr, ← pairEffect_regionEpr, ← pairEffect_mul] at h
  let c : PReg n q 0 0 × Unit := ((fun k => k.elim0, fun k => k.elim0), ())
  ext a b
  have h' := congrFun (congrFun h ((pairSplit Unit 0 0).symm (a, c))) ((pairSplit Unit 0 0).symm (b, c))
  simpa only [pairEffect, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, one_apply_eq, mul_one] using h'

theorem regionEpr_empty (hq : 1 ≤ q) : regionEpr (n := n) (q := q) ∅ = 1 := by
  have h := latPair_empty (n := n) (q := q) (r := 0) (r' := 0) (α := Unit) hq 0 0
  rw [← pairEffect_regionEpr, ← pairEffect_one Unit 0 0] at h
  let c : PReg n q 0 0 × Unit := ((fun k => k.elim0, fun k => k.elim0), ())
  ext a b
  have h' := congrFun (congrFun h ((pairSplit Unit 0 0).symm (a, c))) ((pairSplit Unit 0 0).symm (b, c))
  simpa only [pairEffect, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, one_apply_eq, mul_one] using h'

/-- `tr Ω_B = q^{2n} q^{-2|B|}` on the two copies. -/
theorem trace_regionEpr (hq : 1 ≤ q) (B : Finset (Fin n)) :
    (regionEpr (q := q) B).trace = (q : ℂ) ^ (2 * n) * (((q : ℂ) ^ 2)⁻¹) ^ B.card := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hc : (Fintype.card ({s // s ∈ B} → Fin q) : ℂ) * (Fintype.card ({s // s ∉ B} → Fin q) : ℂ) = (q : ℂ) ^ n := by
    have h := Fintype.card_congr (pairRegionSplit (q := q) B)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    exact_mod_cast h.symm
  have hB : (Fintype.card ({s // s ∈ B} → Fin q) : ℂ) = (q : ℂ) ^ B.card := by
    rw [card_region]; push_cast; rfl
  have hB0 : (q : ℂ) ^ B.card ≠ 0 := pow_ne_zero _ hq0
  rw [regionEpr, trace_smul, Rqc.trace_splitEprOp, smul_eq_mul]
  rw [hB] at hc ⊢
  rw [mul_comm 2 n, pow_mul, ← hc, inv_pow, ← pow_mul, mul_comm 2 B.card, pow_mul]
  field_simp

/-- Traces of pattern projectors from the traces of the products: if `F` is multiplicative over the family `Q` and
`tr(F A · R) = C a^{|A|}` for all `A`, then `tr(Π_s R) = C ∏_b (a or 1 - a)`. -/
theorem trace_patProj_mul_of_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℂ) :
    ∀ {m : ℕ} {Q : Fin m → Matrix ι ι ℂ} {F : Finset (Fin m) → Matrix ι ι ℂ} {R : Matrix ι ι ℂ} {C : ℂ}, F ∅ = 1 →
      (∀ b A, b ∉ A → F (insert b A) = F A * Q b) → (∀ A, (F A * R).trace = C * a ^ A.card) → ∀ s : Fin m → Bool,
      (Rqc.patProj Q s * R).trace = C * ∏ b, if s b then a else 1 - a := by
  intro m
  induction m with
  | zero =>
    intro Q F R C h0 _ hR s
    have h := hR ∅
    rw [h0, Finset.card_empty, pow_zero] at h
    rw [Rqc.patProj_zero, h, Fin.prod_univ_zero]
  | succ m ih =>
    intro Q F R C h0 h1 hR s
    have hlast : ∀ A : Finset (Fin m), Fin.last m ∉ A.map Fin.castSuccEmb := fun A hA => by
      obtain ⟨x, -, hx⟩ := Finset.mem_map.1 hA
      exact (Fin.castSucc_lt_last x).ne hx
    have hT : ∀ A : Finset (Fin m), (F (A.map Fin.castSuccEmb) * (Q (Fin.last m) * R)).trace =
        C * a ^ A.card * a := fun A => by
      rw [← Matrix.mul_assoc, ← h1 _ _ (hlast A), hR, Finset.card_insert_of_notMem (hlast A), Finset.card_map,
        pow_succ, mul_assoc]
    have hT1 : ∀ A : Finset (Fin m), (F (A.map Fin.castSuccEmb) * R).trace = C * a ^ A.card := fun A => by
      rw [hR, Finset.card_map]
    have key := ih (Q := fun x => Q x.castSucc) (F := fun A => F (A.map Fin.castSuccEmb))
      (R := Rqc.projSel (Q (Fin.last m)) (s (Fin.last m)) * R) (C := C * if s (Fin.last m) then a else 1 - a)
      (by rw [Finset.map_empty, h0])
      (fun b A hb => by
        rw [Finset.map_insert]
        exact h1 _ _ fun h => hb ((Finset.mem_map' _).1 h))
      (fun A => by
        cases s (Fin.last m)
        · rw [Rqc.projSel_false, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, trace_sub, hT, hT1]
          simp only [Bool.false_eq_true, ite_false]
          ring
        · rw [Rqc.projSel_true, hT]
          simp only [ite_true]
          ring)
      (fun x => s x.castSucc)
    rw [Rqc.patProj_succ, Matrix.mul_assoc, key, Fin.prod_univ_castSucc]
    ring

/-- `tr Π_S = q^{2n} ν₀(S)` on the two copies, `ν₀` the product law with weight `q⁻²` for `true`. -/
theorem trace_patProj_regionEpr (hq : 1 ≤ q) (S : Fin n → Bool) :
    (Rqc.patProj (fun x : Fin n => regionEpr (q := q) {x}) S).trace.re =
      (q : ℝ) ^ (2 * n) * ∏ x, if S x then ((q : ℝ) ^ 2)⁻¹ else 1 - ((q : ℝ) ^ 2)⁻¹ := by
  have h := trace_patProj_mul_of_prod (((q : ℂ) ^ 2)⁻¹) (Q := fun x : Fin n => regionEpr (q := q) {x})
    (F := regionEpr (q := q)) (R := 1) (C := (q : ℂ) ^ (2 * n)) (regionEpr_empty hq)
    (fun b A hb => by
      rw [regionEpr_mul_of_disjoint hq (Finset.disjoint_singleton_right.2 hb), Finset.union_comm, Finset.insert_eq])
    (fun A => by rw [Matrix.mul_one, trace_regionEpr hq]) S
  rw [Matrix.mul_one] at h
  have h2 : (q : ℂ) ^ (2 * n) * (∏ x, if S x then ((q : ℂ) ^ 2)⁻¹ else 1 - ((q : ℂ) ^ 2)⁻¹) =
      (((q : ℝ) ^ (2 * n) * ∏ x, if S x then ((q : ℝ) ^ 2)⁻¹ else 1 - ((q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    split_ifs <;> push_cast <;> rfl
  rw [h, h2, Complex.ofReal_re]

/-- The site projectors on the two copies are commuting projections. -/
theorem regionEpr_isProjFamily (hq : 1 ≤ q) : Rqc.IsProjFamily fun x : Fin n => regionEpr (q := q) {x} where
  herm x := conjTranspose_regionEpr {x}
  idem x := regionEpr_mul_self hq {x}
  comm x y := by
    by_cases h : x = y
    · subst h; exact Commute.refl _
    · show _ * _ = _ * _
      rw [regionEpr_mul_of_disjoint hq (Finset.disjoint_singleton.2 h),
        regionEpr_mul_of_disjoint hq (Finset.disjoint_singleton.2 (Ne.symm h)), Finset.union_comm]

end Trace

/-! ## The weight of an effect on two copies after the seed -/

section Haar

open Rqc (UGι haarι eprOp)

/-- **The Haar weight of an effect on `U ⊗ Ū`, for a state without global Bell pair.** For `M ⪰ 0`, a state `σ` with
`tr((eprOp ⊗ 1) σ) = 0` and `D = card ι ≥ 2`, `∫ re tr((M ⊗ 1)((U ⊗ Ū) ⊗ 1) σ (…)†) dU ≤ tr M / (D² - 1)`. -/
theorem integral_re_trace_mixed11_le_of_epr_zero {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (hd : 2 ≤ Fintype.card ι) {M : Matrix (ι × ι) (ι × ι) ℂ} (hM : M.PosSemidef)
    {σ : Matrix ((ι × ι) × β) ((ι × ι) × β) ℂ} (hσ : σ.trace = 1)
    (hE : ((eprOp ι ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace = 0) :
    ∫ U : UGι ι, ((M ⊗ₖ (1 : Matrix β β ℂ)) *
        ((((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ)) * σ *
        (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ))ᴴ)).trace.re ∂haarι ι ≤
      M.trace.re / ((Fintype.card ι : ℝ) ^ 2 - 1) := by
  have hcont : Continuous fun U : UGι ι => ((M ⊗ₖ (1 : Matrix β β ℂ)) *
      ((((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ)) * σ *
      (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ))ᴴ)).trace := by
    have hk : Continuous fun U : UGι ι =>
        ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ) := by
      refine continuous_matrix fun p q => ?_
      simp only [kroneckerMap_apply, map_apply]
      exact ((continuous_subtype_val.matrix_elem _ _).mul
        ((continuous_subtype_val.matrix_elem _ _).star)).mul continuous_const
    exact (continuous_const.matrix_mul ((hk.matrix_mul continuous_const).matrix_mul
      hk.matrix_conjTranspose)).matrix_trace
  have hre := integral_re (𝕜 := ℂ) (μ := haarι ι) (Rqc.integrable_of_cont hcont)
  simp only [RCLike.re_to_complex] at hre
  rw [hre, Rqc.integral_trace_mixed11_kron hd, hσ, hE]
  have hD : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hD1 : 0 < (Fintype.card ι : ℝ) ^ 2 - 1 := by nlinarith
  have hnn : 0 ≤ (M * eprOp ι).trace.re := Rqc.re_trace_mul_nonneg hM Rqc.posSemidef_eprOp
  have e : ((1 - 0 / (Fintype.card ι : ℂ)) * M.trace + (0 - 1 / (Fintype.card ι : ℂ)) * (M * eprOp ι).trace) /
      ((Fintype.card ι : ℂ) ^ 2 - 1) = (((Fintype.card ι : ℝ) ^ 2 - 1)⁻¹ : ℝ) *
        (M.trace - (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) * (M * eprOp ι).trace) := by
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hD1.le)
  have : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * (M * eprOp ι).trace.re := mul_nonneg (by positivity) hnn
  linarith

end Haar

section Seed

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **Any effect on two copies after the seed.** If `T` gates drawn from `w` have `(1,1)` parallel error at most `η` and
the state `ρ` is supported on `Q = 1 - pairProj` (no global Bell pair), then for every effect `0 ⪯ M ⪯ 1` on the copies
`i`, `j`: `re tr((M ⊗ 1) Φ^T ρ) ≤ tr M / (q^{2n} - 1) + η`. -/
theorem re_trace_pairEffect_annChanW_le (hq : 2 ≤ q) {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) {T : ℕ} {η : ℝ}
    (hS : ParErrLe (iidLawW n q w T) 1 1 η)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ)
    {M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (pairEffect α M i j * annChanW (r + 1) (r' + 1) α w T ρ).trace.re ≤
      M.trace.re / ((q : ℝ) ^ (2 * n) - 1) + η := by
  set ps := pairSplit (n := n) (q := q) (r := r) (r' := r') α i j with hps
  set ρ' := ρ.submatrix ps.symm ps.symm with hρ'def
  have hρ' : ρ' ∈ Rqc.stateSet ((Reg n q × Reg n q) × (PReg n q r r' × α)) :=
    ⟨hρ.1.submatrix _, by rw [hρ'def, Rqc.trace_submatrix_equiv]; exact hρ.2⟩
  set t := pairTest M hM hM1 ρ' hρ' with htdef
  -- the weight at a fixed unitary is the outcome probability of the `(1,1)` test
  have hpt : ∀ U : Matrix (Reg n q) (Reg n q) ℂ, U ∈ unitaryGroup (Reg n q) ℂ →
      (pairEffect α M i j * ((parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re = parProb t U true := by
    intro U hU
    rw [htdef, parProb_pairTest_true]
    congr 1
    have hR : parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ) =
        ((U ⊗ₖ U.map star) ⊗ₖ (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))).submatrix ps ps := by
      rw [← parRep_kron_one_submatrix_pairSplit, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    have hρs : ρ = ρ'.submatrix ps ps := by
      rw [hρ'def, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    have hRu : (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ)) = 1 :=
      Rqc.mem_unitaryGroup_iff_conjTranspose_mul.1 (parRep_kron_one_mem r r' α hU)
    rw [pairEffect, hR, hρs, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_mul_equiv, Rqc.trace_submatrix_equiv]
    exact trace_kron_conj_eq M (U ⊗ₖ U.map star) hRu ρ'
  -- the circuit side, schedule by schedule
  have hcirc : ∀ S : Fin T → Edge n,
      (pairEffect α M i j * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re =
        lawAvg S (fun U => parProb t U true) := by
    intro S
    rw [← circChan_eq_chanList, circChan, ← integral_re_trace_mul (gateMeasure q T) (pairEffect α M i j)
      (fun g => (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ)
      (fun i j => integrable_gate_of_continuous
        ((continuous_circConj (r + 1) (r' + 1) α S ρ).matrix_elem i j))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => hpt _ (circuit_mem_unitary S g))
  have hann : (pairEffect α M i j * annChanW (r + 1) (r' + 1) α w T ρ).trace.re =
      iidLawW n q w T (fun U => parProb t U true) := by
    rw [annChanW_eq_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
    unfold iidLawW
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hcirc]
  -- the test bound, applied to the law
  have htest : iidLawW n q w T (fun U => parProb t U true) ≤ haarLaw (fun U => parProb t U true) + η := by
    let _ : DecidableEq (PReg n q 1 1 × (PReg n q r r' × α)) :=
      @instDecidableEqProd _ _ inferInstance inferInstance
    have h := hS _ Bool t
    unfold parErr tv at h
    rw [Fintype.sum_bool] at h
    have hsum : ∀ X, X.trace.re = 1 → (t.M true * X).trace.re + (t.M false * X).trace.re = 1 := fun X hX => by
      rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul]
      have hs := t.M_sum
      rw [Fintype.sum_bool] at hs
      rw [hs, Matrix.one_mul, hX]
    have hl := hsum (annChanW 1 1 _ w T t.ρ) (by
      rw [trace_annChanW 1 1 _ w hw1, t.ρ_trace, Complex.one_re])
    have hh := hsum (haarCE 1 1 _ t.ρ) (by
      rw [(isCondExp_haarCE 1 1 _).trace, t.ρ_trace, Complex.one_re])
    rw [← iidLawW_parProb, ← iidLawW_parProb] at hl
    rw [← haarLaw_parProb, ← haarLaw_parProb] at hh
    have e : |iidLawW n q w T (fun U => parProb t U false) - haarLaw (fun U => parProb t U false)| =
        |iidLawW n q w T (fun U => parProb t U true) - haarLaw (fun U => parProb t U true)| := by
      rw [← abs_neg]; congr 1; linarith
    rw [e] at h
    have := le_abs_self (iidLawW n q w T (fun U => parProb t U true) - haarLaw (fun U => parProb t U true))
    linarith
  -- the Haar side (`n ≠ 0`: there are no edges on `Fin 0`, so `∑ w = 1` is impossible)
  have hn : n ≠ 0 := by
    obtain ⟨e, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w)
      (by rw [hw1]; exact one_ne_zero)
    rintro rfl
    exact e.1.1.elim0
  have hcard : Fintype.card (Reg n q) = q ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hd : 2 ≤ Fintype.card (Reg n q) := by
    rw [hcard]
    calc 2 ≤ q := hq
      _ ≤ q ^ n := Nat.le_self_pow hn q
  -- no weight on the global Bell pair
  have hE : ((Rqc.eprOp (Reg n q) ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ').trace = 0 := by
    have hPE : (Rqc.eprOp (Reg n q) ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)).PosSemidef :=
      Rqc.posSemidef_eprOp.kronecker PosSemidef.one
    have hglob : (globalPair α i j * ρ).trace = (((Fintype.card (Reg n q) : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Rqc.eprOp (Reg n q) ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ').trace := by
      rw [← Rqc.trace_submatrix_equiv _ ps.symm, ← submatrix_mul_equiv _ _ _ ps.symm, globalPair, ← hps,
        submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, smul_kronecker, Matrix.smul_mul, trace_smul,
        smul_eq_mul]
      push_cast
      rfl
    have hre := globalPair_weight_eq_zero hρ.1 hQ i j
    rw [hglob, Complex.re_ofReal_mul] at hre
    have hc0 : (Fintype.card (Reg n q) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega))
    refine Complex.ext ((mul_eq_zero.1 hre).resolve_left hc0) ?_
    have hstar : star ((Rqc.eprOp (Reg n q) ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ').trace =
        ((Rqc.eprOp (Reg n q) ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ').trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hPE.isHermitian.eq, hρ'.1.isHermitian.eq, Matrix.trace_mul_comm]
    exact Complex.conj_eq_iff_im.1 hstar
  have hhaar : haarLaw (fun U => parProb t U true) ≤ M.trace.re / ((q : ℝ) ^ (2 * n) - 1) := by
    have hpt' : ∀ U : StrongDesign.UG (Reg n q), parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) true =
        ((M ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) *
          ((((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ' *
          (((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ))ᴴ)).trace.re := fun U => by
      rw [htdef, parProb_pairTest_true]
    unfold haarLaw
    simp_rw [hpt']
    refine (integral_re_trace_mixed11_le_of_epr_zero (ι := Reg n q) hd hM (trace_eq_one_of_mem_stateSet hρ')
      hE).trans (le_of_eq ?_)
    rw [hcard]
    push_cast
    rw [← pow_mul, mul_comm n 2]
  rw [hann]
  linarith

/-! ## The pattern law of the seeded state -/

variable (q) in
/-- The pattern law of `σ` is close to the product law, one-sidedly and for every label: with `ν₀` the product law on
`Fin n → Bool` that gives `true` the weight `q⁻²`, `Σ_S (re tr(Π_S σ) - (4/3) ν₀(S))₊ ≤ η`. -/
def PatClose (η : ℝ) (σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) : Prop :=
  ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)),
    ∑ S : Fin n → Bool, max ((latPat α i j S * σ).trace.re -
      4 / 3 * ∏ x, (if S x then ((q : ℝ) ^ 2)⁻¹ else 1 - ((q : ℝ) ^ 2)⁻¹)) 0 ≤ η

theorem PatClose.mono {η η' : ℝ}
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (h : PatClose q η σ)
    (hη : η ≤ η') : PatClose q η' σ := fun i j => (h i j).trans hη

/-- **The seeded state has a pattern law close to the product law, with the error `η` of the seed, for every label.** -/
theorem patClose_annChanW (hq : 2 ≤ q) {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) {T : ℕ} {η : ℝ}
    (hS : ParErrLe (iidLawW n q w T) 1 1 η)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    PatClose q η (annChanW (r + 1) (r' + 1) α w T ρ) := by
  classical
  intro i j
  have hq1 : 1 ≤ q := by omega
  have hn : n ≠ 0 := by
    obtain ⟨e, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w)
      (by rw [hw1]; exact one_ne_zero)
    rintro rfl
    exact e.1.1.elim0
  set σ := annChanW (r + 1) (r' + 1) α w T ρ with hσ
  set ν : (Fin n → Bool) → ℝ := fun S => ∏ x, (if S x then ((q : ℝ) ^ 2)⁻¹ else 1 - ((q : ℝ) ^ 2)⁻¹) with hν
  set Pi : (Fin n → Bool) → Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ := fun S =>
    Rqc.patProj (fun x : Fin n => regionEpr (q := q) {x}) S with hPi
  set s : Finset (Fin n → Bool) := Finset.univ.filter fun S => 4 / 3 * ν S < (latPat α i j S * σ).trace.re with hs
  have hfam := regionEpr_isProjFamily (n := n) hq1
  have hM : (∑ S ∈ s, Pi S).PosSemidef := posSemidef_sum _ fun S _ => hfam.posSemidef_patProj S
  have hM1 : (1 - ∑ S ∈ s, Pi S).PosSemidef := by
    have h1 : ∑ S, Pi S = 1 := Rqc.sum_patProj _
    rw [← h1, ← Finset.sum_add_sum_compl s, add_sub_cancel_left]
    exact posSemidef_sum _ fun S _ => hfam.posSemidef_patProj S
  have hmain := re_trace_pairEffect_annChanW_le hq hw1 hS hρ hQ hM hM1 i j
  have hleft : (pairEffect α (∑ S ∈ s, Pi S) i j * σ).trace.re = ∑ S ∈ s, (latPat α i j S * σ).trace.re := by
    rw [pairEffect_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [latPat_eq_pairEffect]
  have htr : (∑ S ∈ s, Pi S).trace.re = (q : ℝ) ^ (2 * n) * ∑ S ∈ s, ν S := by
    rw [trace_sum, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => trace_patProj_regionEpr hq1 S
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hinv : ((q : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hν0 : 0 ≤ ∑ S ∈ s, ν S := Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun x _ => by
    split_ifs
    · positivity
    · linarith
  have hD : (4 : ℝ) ≤ (q : ℝ) ^ (2 * n) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hq2 2
      _ ≤ (q : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by linarith) (by omega)
  have hfrac : (q : ℝ) ^ (2 * n) * (∑ S ∈ s, ν S) / ((q : ℝ) ^ (2 * n) - 1) ≤ 4 / 3 * ∑ S ∈ s, ν S := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hD, hν0, mul_nonneg hν0 (sub_nonneg.2 hD)]
  rw [hleft, htr] at hmain
  calc ∑ S : Fin n → Bool, max ((latPat α i j S * σ).trace.re - 4 / 3 * ν S) 0
      = ∑ S ∈ s, ((latPat α i j S * σ).trace.re - 4 / 3 * ν S) := by
        rw [hs, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs with h
        · exact max_eq_left (by linarith)
        · exact max_eq_right (by linarith)
    _ = ∑ S ∈ s, (latPat α i j S * σ).trace.re - 4 / 3 * ∑ S ∈ s, ν S := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ η := by linarith

end Seed

end StrongKDesign

end
