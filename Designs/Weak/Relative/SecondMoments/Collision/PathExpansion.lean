import Designs.Weak.Relative.SecondMoments.Collision.Defs
import Designs.Weak.Relative.SecondMoments.Collision.PathStates
import Designs.Weak.Relative.SecondMoments.SignChain.Labels

/-!
# Expansion of a unit state along a path

The units of a partition are listed in some order. A colouring of the units has maximal runs of equal colour, `runs`.
`exists_path_expansion`: a unit state minus the Haar density is a combination of the products `blockProd (runs ..)` over
the colourings that are not constant, and a colouring with `k` runs has a coefficient of size at most `2 K^(k-1)`,
`K = (1 + q⁻²)/(1 - q⁻¹)²`.

The unit state depends on the label only through the characters `t` of the units. The identity between functions of `t`
is `PathExp.sum_colourings` and the bound on the coefficients is `PathExp.signTerms_bound`, both in `PathStates.lean`.
This file translates them: `runs_spec` for the runs, `colSum_eq` for the sum over colourings, `haarDensity_eq` for the
Haar density. The two constant colourings add up to the Haar density.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

/-- The maximal runs of equal colour, each run with the union of its blocks. -/
def runs : List (Bool × Finset (Fin n)) → List (Bool × Finset (Fin n))
  | [] => []
  | p :: L => match runs L with
    | [] => [p]
    | p' :: L' => if p.1 = p'.1 then (p.1, p.2 ∪ p'.2) :: L' else p :: p' :: L'

/-- The units of the list `U` with the colours `A`. -/
def coloured (U : List (Finset (Fin n))) (A : Fin U.length → Bool) : List (Bool × Finset (Fin n)) :=
  List.ofFn fun i => (A i, U.get i)

/-- The cost per cut in the expansion. -/
def cutCost (q : ℝ) : ℝ := (1 + q⁻¹ ^ 2) / (1 - q⁻¹) ^ 2

namespace PathExp

/-! ## Parameters of the units -/

/-- The character of a unit. -/
def unitT (x : Config n) (R : Finset (Fin n)) : ℝ := charF R x

/-- The weight `q^{-|R|}` of a unit. -/
def unitQ (q : ℝ) (R : Finset (Fin n)) : ℝ := q⁻¹ ^ R.card

/-- The sign of a unit. -/
def unitZ (ζ : Finset (Fin n) → Bool) (R : Finset (Fin n)) : ℝ := spin (ζ R)

theorem unitZ_sq (ζ : Finset (Fin n) → Bool) (R : Finset (Fin n)) : unitZ ζ R * unitZ ζ R = 1 := by
  unfold unitZ
  rcases spin_cases (ζ R) with h | h <;> rw [h] <;> norm_num

theorem abs_unitZ (ζ : Finset (Fin n) → Bool) (R : Finset (Fin n)) : |unitZ ζ R| = 1 := by
  unfold unitZ
  rcases spin_cases (ζ R) with h | h <;> rw [h] <;> norm_num

theorem unitZ_mul_unitT (ζ : Finset (Fin n) → Bool) (x : Config n) (R : Finset (Fin n)) :
    unitZ ζ R * unitT x R = 1 ∨ unitZ ζ R * unitT x R = -1 := by
  unfold unitZ unitT
  rcases spin_cases (ζ R) with h | h <;> rcases charF_cases R x with h' | h' <;> rw [h, h'] <;> norm_num

theorem inv_le_half (hq : 2 ≤ q) : q⁻¹ ≤ 1 / 2 := by
  have h : q⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos hq
  linarith only [h, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]

theorem unitOk_of_nonempty (hq : 2 ≤ q) (ζ : Finset (Fin n) → Bool) (S : Finset (Fin n)) (hS : S.Nonempty) :
    UnitOk (unitQ q) (unitZ ζ) (1 - q⁻¹)⁻¹ (q⁻¹ * (1 - q⁻¹)⁻¹) S := by
  have hi0 : 0 < q⁻¹ := inv_pos.2 (by linarith only [hq])
  have hi := inv_le_half hq
  have hQ0 : 0 ≤ unitQ q S := pow_nonneg hi0.le _
  have hQ1 : unitQ q S ≤ q⁻¹ := pow_le_of_le_one hi0.le (by linarith only [hi]) (Finset.card_pos.2 hS).ne'
  have hs : |unitZ ζ S * unitQ q S| ≤ q⁻¹ := by
    rw [abs_mul, abs_unitZ, one_mul, abs_of_nonneg hQ0]
    exact hQ1
  have h0 := (abs_le.1 hs).1
  have h1 : 1 - q⁻¹ ≤ 1 + unitZ ζ S * unitQ q S := by linarith only [h0]
  have h2 : 0 < 1 - q⁻¹ := by linarith only [hi]
  have h3 : 0 < 1 + unitZ ζ S * unitQ q S := h2.trans_le h1
  have h4 : |(1 + unitZ ζ S * unitQ q S)⁻¹| ≤ (1 - q⁻¹)⁻¹ := by
    rw [abs_of_pos (inv_pos.2 h3)]
    exact inv_anti₀ h2 h1
  have h5 : |unitZ ζ S * unitQ q S * (1 + unitZ ζ S * unitQ q S)⁻¹| ≤ q⁻¹ * (1 - q⁻¹)⁻¹ := by
    rw [abs_mul (unitZ ζ S * unitQ q S)]
    exact mul_le_mul hs h4 (abs_nonneg _) hi0.le
  exact ⟨h3.ne', h4, h5⟩

theorem cutCost_nonneg (q : ℝ) : 0 ≤ cutCost q :=
  div_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg _)

theorem cutCost_eq (q : ℝ) : ((1 - q⁻¹)⁻¹) ^ 2 + (q⁻¹ * (1 - q⁻¹)⁻¹) ^ 2 = cutCost q := by
  have h : ∀ i d : ℝ, d ^ 2 + (i * d) ^ 2 = (1 + i ^ 2) * d ^ 2 := fun i d => by ring
  unfold cutCost
  rw [div_eq_mul_inv, ← inv_pow]
  exact h _ _

/-! ## Runs -/

theorem blockProd_nil (q : ℝ) (x : Config n) : blockProd q [] x = 1 := by
  unfold blockProd
  rw [List.map_nil, List.prod_nil]

theorem blockProd_cons (q : ℝ) (x : Config n) (p : Bool × Finset (Fin n)) (T : List (Bool × Finset (Fin n))) :
    blockProd q (p :: T) x = factor q p.1 p.2 x * blockProd q T x := by
  unfold blockProd
  rw [List.map_cons, List.prod_cons]

theorem factor_eq (q : ℝ) (x : Config n) (c : Bool) (S : Finset (Fin n)) :
    factor q c S x = mainT (unitT x) c S - otherT (unitT x) (unitQ q) c S := by
  cases c
  · rw [mainT_false, otherT_false]
    rfl
  · rw [mainT_true, otherT_true]
    rfl

theorem unitT_union (x : Config n) {A B : Finset (Fin n)} (h : Disjoint A B) :
    unitT x (A ∪ B) = unitT x A * unitT x B := Finset.prod_union h

theorem unitQ_union (q : ℝ) {A B : Finset (Fin n)} (h : Disjoint A B) :
    unitQ q (A ∪ B) = unitQ q A * unitQ q B := by
  unfold unitQ
  rw [Finset.card_union_of_disjoint h, pow_add]

theorem mainT_union (x : Config n) (c : Bool) {A B : Finset (Fin n)} (h : Disjoint A B) :
    mainT (unitT x) c (A ∪ B) = mainT (unitT x) c A * mainT (unitT x) c B := by
  cases c
  · rw [mainT_false (unitT x) (A ∪ B), mainT_false (unitT x) A, mainT_false (unitT x) B, one_mul]
  · rw [mainT_true (unitT x) (A ∪ B), mainT_true (unitT x) A, mainT_true (unitT x) B]
    exact unitT_union x h

theorem otherT_union (q : ℝ) (x : Config n) (c : Bool) {A B : Finset (Fin n)} (h : Disjoint A B) :
    otherT (unitT x) (unitQ q) c (A ∪ B) = otherT (unitT x) (unitQ q) c A * otherT (unitT x) (unitQ q) c B := by
  cases c
  · rw [otherT_false (unitT x) (unitQ q) (A ∪ B), otherT_false (unitT x) (unitQ q) A,
      otherT_false (unitT x) (unitQ q) B, unitT_union x h, unitQ_union q h]
    ring
  · rw [otherT_true (unitT x) (unitQ q) (A ∪ B), otherT_true (unitT x) (unitQ q) A,
      otherT_true (unitT x) (unitQ q) B]
    exact unitQ_union q h

theorem runs_cons_of (p : Bool × Finset (Fin n)) (M : List (Bool × Finset (Fin n))) (p' : Bool × Finset (Fin n))
    (L' : List (Bool × Finset (Fin n))) (h : runs M = p' :: L') :
    runs (p :: M) = if p.1 = p'.1 then (p.1, p.2 ∪ p'.2) :: L' else p :: p' :: L' := by
  first
    | (simp only [runs, h]; done)
    | (rw [runs, h]; done)
    | (simp [runs, h]; done)

/-- The runs of a nonempty coloured list of disjoint blocks: the first run has the colour of the first block, the number
of later runs is the number of colour changes, and `runTerms` gives the two terms of the first run times the factors of
the later ones. -/
theorem runs_spec (q : ℝ) (x : Config n) (L : List (Bool × Finset (Fin n))) :
    ∀ p : Bool × Finset (Fin n), (p :: L).Pairwise (fun p p' => Disjoint p.2 p'.2) →
      ∃ (S : Finset (Fin n)) (T : List (Bool × Finset (Fin n))), runs (p :: L) = (p.1, S) :: T ∧
        T.length = numCuts (p :: L) ∧
        (∀ R : Finset (Fin n), (∀ r ∈ p :: L, Disjoint R r.2) → Disjoint R S) ∧
        (runTerms (unitT x) (unitQ q) (p :: L)).1 = mainT (unitT x) p.1 S * blockProd q T x ∧
        (runTerms (unitT x) (unitQ q) (p :: L)).2 = otherT (unitT x) (unitQ q) p.1 S * blockProd q T x := by
  induction L with
  | nil =>
    intro p _
    have h0 : ∀ b : ℝ, b = b * blockProd q [] x := fun b => by rw [blockProd_nil, mul_one]
    exact ⟨p.2, [], rfl, rfl, fun R hR => hR p (List.mem_cons.2 (Or.inl rfl)),
      h0 (mainT (unitT x) p.1 p.2), h0 (otherT (unitT x) (unitQ q) p.1 p.2)⟩
  | cons p' L ih =>
    intro p hp
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    obtain ⟨S, T, hr, hl, hd, h1, h2⟩ := ih p' hp2
    have hdis : Disjoint p.2 S := hd p.2 hp1
    by_cases hc : p.1 = p'.1
    · refine ⟨p.2 ∪ S, T, ?_, ?_, ?_, ?_, ?_⟩
      · rw [runs_cons_of p (p' :: L) (p'.1, S) T hr]
        exact if_pos hc
      · rw [numCuts_same p p' L hc]
        exact hl
      · intro R hR
        exact Finset.disjoint_union_right.2
          ⟨hR p (List.mem_cons.2 (Or.inl rfl)), hd R fun r hr' => hR r (List.mem_cons.2 (Or.inr hr'))⟩
      · rw [runTerms_same (unitT x) (unitQ q) p p' L hc]
        show mainT (unitT x) p.1 p.2 * (runTerms (unitT x) (unitQ q) (p' :: L)).1 = _
        rw [h1, mainT_union x p.1 hdis, hc]
        ring
      · rw [runTerms_same (unitT x) (unitQ q) p p' L hc]
        show otherT (unitT x) (unitQ q) p.1 p.2 * (runTerms (unitT x) (unitQ q) (p' :: L)).2 = _
        rw [h2, otherT_union q x p.1 hdis, hc]
        ring
    · have hb : blockProd q ((p'.1, S) :: T) x =
          (mainT (unitT x) p'.1 S - otherT (unitT x) (unitQ q) p'.1 S) * blockProd q T x := by
        rw [← factor_eq q x p'.1 S]
        exact blockProd_cons q x (p'.1, S) T
      refine ⟨p.2, (p'.1, S) :: T, ?_, ?_, ?_, ?_, ?_⟩
      · rw [runs_cons_of p (p' :: L) (p'.1, S) T hr]
        exact if_neg hc
      · rw [numCuts_ne p p' L hc, List.length_cons, hl, Nat.add_comm]
      · intro R hR
        exact hR p (List.mem_cons.2 (Or.inl rfl))
      · rw [runTerms_ne (unitT x) (unitQ q) p p' L hc]
        show mainT (unitT x) p.1 p.2 *
          ((runTerms (unitT x) (unitQ q) (p' :: L)).1 - (runTerms (unitT x) (unitQ q) (p' :: L)).2) = _
        rw [h1, h2, hb]
        ring
      · rw [runTerms_ne (unitT x) (unitQ q) p p' L hc]
        show otherT (unitT x) (unitQ q) p.1 p.2 *
          ((runTerms (unitT x) (unitQ q) (p' :: L)).1 - (runTerms (unitT x) (unitQ q) (p' :: L)).2) = _
        rw [h1, h2, hb]
        ring

/-! ## Colourings as functions on the positions -/

theorem coloured_nil (A : Fin ([] : List (Finset (Fin n))).length → Bool) :
    coloured ([] : List (Finset (Fin n))) A = [] := by
  unfold coloured
  exact List.ofFn_zero

theorem coloured_succ (R : Finset (Fin n)) (U : List (Finset (Fin n))) (A : Fin (U.length + 1) → Bool) :
    coloured (R :: U) A = (A 0, R) :: coloured U (fun i => A i.succ) := by
  unfold coloured
  first
    | exact List.ofFn_succ (f := fun i : Fin (U.length + 1) => (A i, (R :: U).get i))
    | (simp [List.ofFn_succ]; done)

theorem coloured_mem (U : List (Finset (Fin n))) :
    ∀ (A : Fin U.length → Bool), ∀ p ∈ coloured U A, p.2 ∈ U := by
  induction U with
  | nil =>
    intro A p hp
    rw [coloured_nil A] at hp
    exact absurd hp List.not_mem_nil
  | cons R U ih =>
    intro A p hp
    have e := coloured_succ R U A
    rw [e] at hp
    rcases List.mem_cons.1 hp with h | h
    · rw [h]
      exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inr (ih _ p h))

theorem coloured_pairwise (U : List (Finset (Fin n))) :
    U.Pairwise (fun S S' => Disjoint S S') → ∀ A : Fin U.length → Bool,
      (coloured U A).Pairwise fun p p' => Disjoint p.2 p'.2 := by
  induction U with
  | nil =>
    intro _ A
    rw [coloured_nil A]
    exact List.Pairwise.nil
  | cons R U ih =>
    intro h A
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have e := coloured_succ R U A
    rw [e]
    exact List.pairwise_cons.2 ⟨fun p hp => h1 p.2 (coloured_mem U _ p hp), ih h2 _⟩

theorem coloured_const (c : Bool) (U : List (Finset (Fin n))) :
    coloured U (fun _ => c) = U.map fun S => (c, S) := by
  induction U with
  | nil => exact coloured_nil _
  | cons R U ih =>
    have e : coloured (R :: U) (fun _ => c) = (c, R) :: coloured U (fun _ => c) :=
      coloured_succ R U (fun _ => c)
    rw [e, ih, List.map_cons]

/-- The recursive sum over colourings is the sum over functions on the positions. -/
theorem colSum_eq (U : List (Finset (Fin n))) (F : List (Bool × Finset (Fin n)) → ℝ) :
    ∑ A : Fin U.length → Bool, F (coloured U A) = colSum U F := by
  induction U generalizing F with
  | nil =>
    calc ∑ A : Fin ([] : List (Finset (Fin n))).length → Bool, F (coloured [] A)
        = ∑ _A : Fin ([] : List (Finset (Fin n))).length → Bool, F [] :=
          Finset.sum_congr rfl fun A _ => congrArg F (coloured_nil A)
      _ = F [] := by
          show ∑ _A : Fin 0 → Bool, F [] = F []
          simp
      _ = colSum [] F := (colSum_nil F).symm
  | cons R U ih =>
    show ∑ A : Fin (U.length + 1) → Bool, F (coloured (R :: U) A) = colSum (R :: U) F
    rw [← (Fin.consEquiv (fun _ : Fin (U.length + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have key : ∀ b : Bool, ∑ A : Fin U.length → Bool,
        F (coloured (R :: U) ((Fin.consEquiv (fun _ : Fin (U.length + 1) => Bool)) (b, A))) =
        colSum U (fun L => F ((b, R) :: L)) := by
      intro b
      refine Eq.trans (Finset.sum_congr rfl fun A _ => ?_) (ih fun L => F ((b, R) :: L))
      have hc : (Fin.consEquiv (fun _ : Fin (U.length + 1) => Bool)) (b, A) = Fin.cons b A := rfl
      have e : coloured (R :: U) ((Fin.consEquiv (fun _ : Fin (U.length + 1) => Bool)) (b, A)) =
          (b, R) :: coloured U A := by
        rw [hc]
        have e' := coloured_succ R U (Fin.cons b A : Fin (U.length + 1) → Bool)
        simp only [Fin.cons_zero, Fin.cons_succ] at e'
        exact e'
      exact congrArg F e
    rw [key, key, colSum_cons]

theorem sum_single_ite {α : Type*} [Fintype α] [DecidableEq α] (a : α) (G : α → ℝ) :
    ∑ b, (if b = a then G b else 0) = G a := by
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The sum over the colourings that are not constant. -/
theorem sum_nonconst {N : ℕ} (i₀ : Fin N) (G : (Fin N → Bool) → ℝ) :
    ∑ A : Fin N → Bool with ∃ i j, A i ≠ A j, G A =
      ∑ A, G A - G (fun _ => true) - G (fun _ => false) := by
  have h : ∀ A : Fin N → Bool, (if ∃ i j, A i ≠ A j then G A else 0) =
      G A - (if A = (fun _ => true) then G A else 0) - (if A = (fun _ => false) then G A else 0) := by
    intro A
    by_cases hT : A = fun _ => true
    · have hF : A ≠ fun _ => false := fun hF => by
        have h0 : true = false := congrFun (hT.symm.trans hF) i₀
        exact Bool.noConfusion h0
      have hE : ¬ ∃ i j, A i ≠ A j := by
        rintro ⟨i, j, hij⟩
        rw [hT] at hij
        exact hij rfl
      rw [if_neg hE, if_pos hT, if_neg hF]
      ring
    · by_cases hF : A = fun _ => false
      · have hE : ¬ ∃ i j, A i ≠ A j := by
          rintro ⟨i, j, hij⟩
          rw [hF] at hij
          exact hij rfl
        rw [if_neg hE, if_neg hT, if_pos hF]
        ring
      · have hE : ∃ i j, A i ≠ A j := by
          refine Classical.byContradiction fun hne => ?_
          have hc : ∀ i, A i = A i₀ := fun i => Classical.byContradiction fun hi => hne ⟨i, i₀, hi⟩
          cases hA : A i₀ with
          | false => exact hF (funext fun i => (hc i).trans hA)
          | true => exact hT (funext fun i => (hc i).trans hA)
        rw [if_pos hE, if_neg hT, if_neg hF]
        ring
  have h1 := sum_single_ite (fun _ : Fin N => true) G
  have h2 := sum_single_ite (fun _ : Fin N => false) G
  rw [Finset.sum_filter]
  calc ∑ A : Fin N → Bool, (if ∃ i j, A i ≠ A j then G A else 0)
      = ∑ A : Fin N → Bool, (G A - (if A = (fun _ => true) then G A else 0) -
          (if A = (fun _ => false) then G A else 0)) := Finset.sum_congr rfl fun A _ => h A
    _ = ∑ A, G A - G (fun _ => true) - G (fun _ => false) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        exact congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl h1) h2

/-! ## Coefficients and values -/

theorem abs_coeff_le (hq : 2 ≤ q) (ζ : Finset (Fin n) → Bool) (R : Finset (Fin n)) (U : List (Finset (Fin n)))
    (hne : ∀ S ∈ R :: U, S.Nonempty) (hpd : (R :: U).Pairwise fun S S' => Disjoint S S')
    (A : Fin (R :: U).length → Bool) :
    |(signTerms (unitQ q) (unitZ ζ) (coloured (R :: U) A)).1 +
        (signTerms (unitQ q) (unitZ ζ) (coloured (R :: U) A)).2| ≤
      cutCost q ^ ((runs (coloured (R :: U) A)).length - 1) := by
  have hi0 : 0 < q⁻¹ := inv_pos.2 (by linarith only [hq])
  have hi := inv_le_half hq
  have h2 : 0 < 1 - q⁻¹ := by linarith only [hi]
  have hD : 1 ≤ (1 - q⁻¹)⁻¹ := (one_le_inv₀ h2).2 (by linarith only [hi0])
  have hD0 : 0 ≤ (1 - q⁻¹)⁻¹ := zero_le_one.trans hD
  have hE : 0 ≤ q⁻¹ * (1 - q⁻¹)⁻¹ := mul_nonneg hi0.le hD0
  have hED : q⁻¹ * (1 - q⁻¹)⁻¹ ≤ (1 - q⁻¹)⁻¹ := mul_le_of_le_one_left hD0 (by linarith only [hi])
  have hpw := coloured_pairwise (R :: U) hpd A
  have hmem := coloured_mem (R :: U) A
  have eA := coloured_succ R U A
  rw [eA] at hpw hmem ⊢
  obtain ⟨S, T, hr, hl, -, -, -⟩ := runs_spec q (fun _ => true) _ _ hpw
  have hb := (signTerms_bound (abs_unitZ ζ) hD hE hED (cutCost_eq q) _ _ fun r hr' =>
    unitOk_of_nonempty hq ζ r.2 (hne r.2 (hmem r hr'))).1
  rw [hr, List.length_cons, Nat.add_sub_cancel, hl]
  exact hb

theorem blockProd_runs (q : ℝ) (x : Config n) (R : Finset (Fin n)) (U : List (Finset (Fin n)))
    (hpd : (R :: U).Pairwise fun S S' => Disjoint S S') (A : Fin (R :: U).length → Bool) :
    blockProd q (runs (coloured (R :: U) A)) x =
      (runTerms (unitT x) (unitQ q) (coloured (R :: U) A)).1 -
        (runTerms (unitT x) (unitQ q) (coloured (R :: U) A)).2 := by
  have hpw := coloured_pairwise (R :: U) hpd A
  have eA := coloured_succ R U A
  rw [eA] at hpw ⊢
  obtain ⟨S, T, hr, -, -, h1, h2⟩ := runs_spec q x _ _ hpw
  rw [hr, h1, h2]
  refine (blockProd_cons q x _ T).trans ?_
  refine (congrArg (· * blockProd q T x) (factor_eq q x _ S)).trans ?_
  exact sub_mul _ _ _

/-- Coefficient times value of a colouring. -/
def colVal (q : ℝ) (ζ : Finset (Fin n) → Bool) (x : Config n) (L : List (Bool × Finset (Fin n))) : ℝ :=
  ((signTerms (unitQ q) (unitZ ζ) L).1 + (signTerms (unitQ q) (unitZ ζ) L).2) *
    ((runTerms (unitT x) (unitQ q) L).1 - (runTerms (unitT x) (unitQ q) L).2)

theorem colVal_const (hq : 2 ≤ q) (ζ : Finset (Fin n) → Bool) (x : Config n) (c : Bool) (R : Finset (Fin n))
    (U : List (Finset (Fin n))) (hne : ∀ S ∈ R :: U, S.Nonempty) :
    colVal q ζ x (coloured (R :: U) fun _ => c) =
      ((R :: U).map (colSign (unitZ ζ) c)).prod *
        (((R :: U).map (mainT (unitT x) c)).prod - ((R :: U).map (otherT (unitT x) (unitQ q) c)).prod) := by
  obtain ⟨h1, h2⟩ := run_const (unitT x) (unitQ q) c U R
  have h3 := sign_const (unitQ q) (unitZ ζ) c U R fun S hS => (unitOk_of_nonempty hq ζ S (hne S hS)).1
  rw [coloured_const c (R :: U)]
  show ((signTerms (unitQ q) (unitZ ζ) ((c, R) :: U.map fun S => (c, S))).1 +
      (signTerms (unitQ q) (unitZ ζ) ((c, R) :: U.map fun S => (c, S))).2) *
    ((runTerms (unitT x) (unitQ q) ((c, R) :: U.map fun S => (c, S))).1 -
      (runTerms (unitT x) (unitQ q) ((c, R) :: U.map fun S => (c, S))).2) = _
  rw [h3, h1, h2]

/-! ## Products over the parts of a partition -/

theorem prod_toFinset_eq (f : Finset (Fin n) → ℝ) :
    ∀ l : List (Finset (Fin n)), l.Nodup → ∏ S ∈ l.toFinset, f S = (l.map f).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [List.toFinset_nil, Finset.prod_empty, List.map_nil, List.prod_nil]
  | cons a l ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have h3 : a ∉ l.toFinset := fun h' => h1 (List.mem_toFinset.1 h')
    rw [List.toFinset_cons, Finset.prod_insert h3, ih h2, List.map_cons, List.prod_cons]

theorem prod_univ_eq (P : Finpartition (univ : Finset (Fin n))) (f : Fin n → ℝ) :
    ∏ i, f i = ∏ S ∈ P.parts, ∏ i ∈ S, f i := by
  have h1 : P.parts.biUnion id = (univ : Finset (Fin n)) := P.biUnion_parts
  calc ∏ i, f i = ∏ i ∈ P.parts.biUnion id, f i := by rw [h1]
    _ = ∏ S ∈ P.parts, ∏ i ∈ id S, f i := Finset.prod_biUnion P.disjoint
    _ = ∏ S ∈ P.parts, ∏ i ∈ S, f i := rfl

theorem prod_unitT (P : Finpartition (univ : Finset (Fin n))) (x : Config n) :
    ∏ S ∈ P.parts, unitT x S = parity x :=
  (prod_univ_eq P fun i => spin (x i)).symm

theorem prod_unitQ (P : Finpartition (univ : Finset (Fin n))) (q : ℝ) :
    ∏ S ∈ P.parts, unitQ q S = q⁻¹ ^ n := by
  have h := prod_univ_eq P fun _ => q⁻¹
  have h1 : ∏ _i : Fin n, q⁻¹ = q⁻¹ ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∏ S ∈ P.parts, ∏ _i ∈ S, q⁻¹ = ∏ S ∈ P.parts, unitQ q S :=
    Finset.prod_congr rfl fun S _ => Finset.prod_const q⁻¹
  exact (h2.symm.trans h.symm).trans h1

/-! ## The Haar density -/

theorem parity_cases (x : Config n) : parity x = 1 ∨ parity x = -1 :=
  prod_pm univ (fun i => spin (x i)) fun _ => spin_cases _

/-- The Haar density is `(1 + χ(a) χ(x))/(1 + χ(a) q^{-n})`. -/
theorem haarDensity_eq (hq : 1 < q) (a x : Config n) :
    haarDensity q a x = (1 + parity a * parity x) / (1 + parity a * q⁻¹ ^ n) := by
  have hπ : piWeight q x ≠ 0 := (piWeight_pos hq x).ne'
  unfold haarDensity sectorKernel
  by_cases h : parity a = parity x
  · have h1 : parity x * parity x = 1 := by
      rcases parity_cases x with h' | h' <;> rw [h'] <;> norm_num
    have h2 : ∀ p s : ℝ, p ≠ 0 → p / (s / 2) / p = (1 + 1) / s := by
      intro p s hp
      rw [div_eq_iff hp, div_div_eq_mul_div]
      ring
    rw [if_pos h, sectorWeight_eq, sectorMass_eq hq (parity_cases x), h, h1]
    exact h2 _ _ hπ
  · have h1 : parity a * parity x = -1 := by
      rcases parity_cases a with ha | ha <;> rcases parity_cases x with hx | hx
      · exact absurd (ha.trans hx.symm) h
      · rw [ha, hx, one_mul]
      · rw [ha, hx, mul_one]
      · exact absurd (ha.trans hx.symm) h
    rw [if_neg h, h1, zero_div, add_neg_cancel, zero_div]

/-- The two constant colourings add up to the Haar density. -/
theorem constants_eq_haar {Z T ρ : ℝ} (u : ℝ) (hZ : Z * Z = 1) (h1 : 1 - ρ ^ 2 ≠ 0) (h2 : 1 + Z * ρ ≠ 0) :
    u - (1 + Z * T) / (1 + Z * ρ) = (1 - ρ ^ 2)⁻¹ * ((1 - ρ ^ 2) * u - Z * (T - ρ) - 1 * (1 - ρ * T)) := by
  have hi : (1 - ρ ^ 2) * (1 - ρ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ h1
  have h3 : (1 + Z * T) / (1 + Z * ρ) = (1 + Z * T) * (1 - Z * ρ) * (1 - ρ ^ 2)⁻¹ := by
    rw [div_eq_iff h2]
    linear_combination (-(1 + Z * T)) * hi + ((1 + Z * T) * (1 - ρ ^ 2)⁻¹ * ρ ^ 2) * hZ
  rw [h3]
  linear_combination (-u) * hi + ((1 - ρ ^ 2)⁻¹ * ρ * T) * hZ

end PathExp

/-! ## The expansion -/

open PathExp

theorem exists_path_expansion (hq : 2 ≤ q) (P : Finpartition (univ : Finset (Fin n))) (ζ : Finset (Fin n) → Bool)
    (U : List (Finset (Fin n))) (hU : U.Nodup) (hP : ∀ R, R ∈ U ↔ R ∈ P.parts) (a : Config n)
    (ha : parity a = ∏ R ∈ P.parts, spin (ζ R)) :
    ∃ h : (Fin U.length → Bool) → ℝ, (∀ A, |h A| ≤ 2 * cutCost q ^ ((runs (coloured U A)).length - 1)) ∧
      ∀ x, unitState q P ζ x - haarDensity q a x =
        ∑ A with ∃ i j, A i ≠ A j, h A * blockProd q (runs (coloured U A)) x := by
  have hq1 : 1 < q := by linarith only [hq]
  have hprodZ : ∏ S ∈ P.parts, unitZ ζ S = parity a := ha.symm
  have hprodT : ∀ x : Config n, ∏ S ∈ P.parts, unitT x S = parity x := prod_unitT P
  have hprodQ : ∏ S ∈ P.parts, unitQ q S = q⁻¹ ^ n := prod_unitQ P q
  cases U with
  | nil =>
    have hparts : P.parts = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun R hR => ?_
      exact absurd ((hP R).2 hR) List.not_mem_nil
    refine ⟨fun _ => 0, fun A => ?_, fun x => ?_⟩
    · show |(0 : ℝ)| ≤ _
      rw [abs_zero]
      exact mul_nonneg zero_le_two (pow_nonneg (cutCost_nonneg q) _)
    · refine Eq.trans ?_ (Finset.sum_eq_zero fun A _ => zero_mul _).symm
      have h1 : unitState q P ζ x = 1 := by
        unfold unitState
        rw [hparts, Finset.prod_empty]
      have h2 : parity x = 1 := by rw [← hprodT x, hparts, Finset.prod_empty]
      have h3 : parity a = 1 := by rw [← hprodZ, hparts, Finset.prod_empty]
      have h4 : q⁻¹ ^ n = 1 := by rw [← hprodQ, hparts, Finset.prod_empty]
      rw [haarDensity_eq hq1 a x, h1, h2, h3, h4]
      norm_num
  | cons R U =>
    -- The list and the partition.
    have hpar : (R :: U).toFinset = P.parts := by
      ext S
      rw [List.mem_toFinset]
      exact hP S
    have hlist : ∀ f : Finset (Fin n) → ℝ, ((R :: U).map f).prod = ∏ S ∈ P.parts, f S := by
      intro f
      rw [← hpar]
      exact (prod_toFinset_eq f (R :: U) hU).symm
    have hne : ∀ S ∈ R :: U, S.Nonempty := fun S hS =>
      Finset.nonempty_iff_ne_empty.2 (P.ne_bot ((hP S).1 hS))
    have hpd : (R :: U).Pairwise fun S S' => Disjoint S S' := by
      refine List.Pairwise.imp_of_mem ?_ hU
      intro S S' hS hS' hSS
      exact P.disjoint (Finset.mem_coe.2 ((hP S).1 hS)) (Finset.mem_coe.2 ((hP S').1 hS')) hSS
    -- The number `q⁻¹ ^ n`.
    have hi0 : 0 < q⁻¹ := inv_pos.2 (by linarith only [hq])
    have hi := inv_le_half hq
    have hn : n ≠ 0 := by
      obtain ⟨i, _⟩ := hne R (List.mem_cons.2 (Or.inl rfl))
      have := i.2
      omega
    have hρ0 : 0 ≤ q⁻¹ ^ n := pow_nonneg hi0.le n
    have hρ1 : q⁻¹ ^ n ≤ 1 / 2 := (pow_le_of_le_one hi0.le (by linarith only [hi]) hn).trans hi
    have hρ2 : (q⁻¹ ^ n) ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hρ0 hρ1 2).trans (by norm_num)
    have hpos : 0 < 1 - (q⁻¹ ^ n) ^ 2 := by linarith only [hρ2]
    have hinv : |(1 - (q⁻¹ ^ n) ^ 2)⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.2 hpos)]
      have h : (1 - (q⁻¹ ^ n) ^ 2)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hρ2])
      exact h.trans (by norm_num)
    refine ⟨fun A => ((signTerms (unitQ q) (unitZ ζ) (coloured (R :: U) A)).1 +
      (signTerms (unitQ q) (unitZ ζ) (coloured (R :: U) A)).2) * (1 - (q⁻¹ ^ n) ^ 2)⁻¹, fun A => ?_, fun x => ?_⟩
    · show |((signTerms (unitQ q) (unitZ ζ) (coloured (R :: U) A)).1 +
        (signTerms (unitQ q) (unitZ ζ) (coloured (R :: U) A)).2) * (1 - (q⁻¹ ^ n) ^ 2)⁻¹| ≤ _
      rw [abs_mul, mul_comm (2 : ℝ)]
      exact mul_le_mul (abs_coeff_le hq ζ R U hne hpd A) hinv (abs_nonneg _) (pow_nonneg (cutCost_nonneg q) _)
    · -- The sum over all colourings.
      have hy : yProd (unitQ q) (unitZ ζ) (R :: U) = parity a * q⁻¹ ^ n := by
        unfold yProd
        rw [hlist, Finset.prod_mul_distrib, hprodZ, hprodQ]
      have hp : pProd (unitT x) (unitQ q) (unitZ ζ) (R :: U) = unitState q P ζ x := by
        unfold pProd unitState
        rw [hlist]
        exact Finset.prod_congr rfl fun S _ => (div_eq_mul_inv _ _).symm
      have hZ : parity a * parity a = 1 := by
        rcases parity_cases a with h | h <;> rw [h] <;> norm_num
      have hy2 : (parity a * q⁻¹ ^ n) ^ 2 = (q⁻¹ ^ n) ^ 2 := by
        linear_combination ((q⁻¹ ^ n) ^ 2) * hZ
      have hall : ∑ A : Fin (R :: U).length → Bool, colVal q ζ x (coloured (R :: U) A) =
          (1 - (q⁻¹ ^ n) ^ 2) * unitState q P ζ x := by
        have h1 := sum_colourings (unitT x) (unitQ q) (unitZ ζ) (unitZ_sq ζ) (unitZ_mul_unitT ζ x) R U
        rw [hy, hp, hy2] at h1
        exact (colSum_eq (R :: U) (colVal q ζ x)).trans h1
      -- The two constant colourings.
      have hct : colVal q ζ x (coloured (R :: U) fun _ => true) = parity a * (parity x - q⁻¹ ^ n) := by
        have g1 : ∏ S ∈ P.parts, colSign (unitZ ζ) true S = parity a :=
          (Finset.prod_congr rfl fun S _ => colSign_true (unitZ ζ) S).trans hprodZ
        have g2 : ∏ S ∈ P.parts, mainT (unitT x) true S = parity x :=
          (Finset.prod_congr rfl fun S _ => mainT_true (unitT x) S).trans (hprodT x)
        have g3 : ∏ S ∈ P.parts, otherT (unitT x) (unitQ q) true S = q⁻¹ ^ n :=
          (Finset.prod_congr rfl fun S _ => otherT_true (unitT x) (unitQ q) S).trans hprodQ
        rw [colVal_const hq ζ x true R U hne, hlist (colSign (unitZ ζ) true), hlist (mainT (unitT x) true),
          hlist (otherT (unitT x) (unitQ q) true), g1, g2, g3]
      have hcf : colVal q ζ x (coloured (R :: U) fun _ => false) = 1 * (1 - q⁻¹ ^ n * parity x) := by
        have g1 : ∏ S ∈ P.parts, colSign (unitZ ζ) false S = 1 :=
          Finset.prod_eq_one fun S _ => colSign_false (unitZ ζ) S
        have g2 : ∏ S ∈ P.parts, mainT (unitT x) false S = 1 :=
          Finset.prod_eq_one fun S _ => mainT_false (unitT x) S
        have g3 : ∏ S ∈ P.parts, otherT (unitT x) (unitQ q) false S = q⁻¹ ^ n * parity x := by
          rw [← hprodQ, ← hprodT x, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun S _ => otherT_false (unitT x) (unitQ q) S
        rw [colVal_const hq ζ x false R U hne, hlist (colSign (unitZ ζ) false), hlist (mainT (unitT x) false),
          hlist (otherT (unitT x) (unitQ q) false), g1, g2, g3]
      -- The other colourings.
      have hsum : ∑ A : Fin (R :: U).length → Bool with ∃ i j, A i ≠ A j, colVal q ζ x (coloured (R :: U) A) =
          (1 - (q⁻¹ ^ n) ^ 2) * unitState q P ζ x - parity a * (parity x - q⁻¹ ^ n) -
            1 * (1 - q⁻¹ ^ n * parity x) := by
        have h := sum_nonconst (⟨0, Nat.succ_pos _⟩ : Fin (R :: U).length)
          (fun A => colVal q ζ x (coloured (R :: U) A))
        refine h.trans ?_
        show ∑ A : Fin (R :: U).length → Bool, colVal q ζ x (coloured (R :: U) A) -
          colVal q ζ x (coloured (R :: U) fun _ => true) - colVal q ζ x (coloured (R :: U) fun _ => false) = _
        rw [hall, hct, hcf]
      have hden : 0 < 1 + parity a * q⁻¹ ^ n := by
        rcases parity_cases a with h | h <;> rw [h] <;> linarith only [hρ0, hρ1]
      rw [haarDensity_eq hq1 a x, constants_eq_haar (unitState q P ζ x) hZ hpos.ne' hden.ne', ← hsum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      show (1 - (q⁻¹ ^ n) ^ 2)⁻¹ * colVal q ζ x (coloured (R :: U) A) =
        ((signTerms (unitQ q) (unitZ ζ) (coloured (R :: U) A)).1 +
          (signTerms (unitQ q) (unitZ ζ) (coloured (R :: U) A)).2) * (1 - (q⁻¹ ^ n) ^ 2)⁻¹ *
          blockProd q (runs (coloured (R :: U) A)) x
      rw [blockProd_runs q x R U hpd A]
      unfold colVal
      ring

end BlockEquilibration.Collision

end
