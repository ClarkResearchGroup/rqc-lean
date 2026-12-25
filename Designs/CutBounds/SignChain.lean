import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.OneStep

/-!
# The sign chain on a graph: many disjoint sets at once

Classical half of `manyCuts_lower` (`Designs/CutBounds/ManyCuts.lean`). A state is the set `D` of sites with sign `−1`;
one step picks a uniformly random edge `xy` of `G` and flips both of its signs with probability
`(1 − λ (s_x + s_y)/2)/2`. The product `chiB B D` of the signs over a set `B` is mapped by one step to
`Qe G λ E (chiB · D) B`: the sign chain is dual to the averaged one-step operator `Qe` on functions of sets.

## Main results

* `Qe_sum_le`: `Qe` maps the additive function `A ↦ ∑_{x ∈ A} a x`, `a ≥ 0`, to at most the additive function of
  `lazy a`, one step of the lazy walk.
* `sum_iterate_Qe_le`: for disjoint `B i`, `∑ᵢ Qe^u (A ↦ ∑_{x ∈ A} a x) (B i) ≤ ∑ₓ a x`.
* `sum_split_le`: `∑_{u < T} ∑ᵢ Qe^u (A ↦ |∂A|/E) (B i) ≤ r / (1 − λ)` for `r` sets.
* `signOp_chiB`, `iterate_signOp_chiB`: the duality.
* `signOp_variance_le`: for `r` disjoint sets, the variance of `∑ᵢ chiB (B i)` after `T` steps from the state with
  all signs `+` is at most `8 r / (1 − λ)`, for every `T`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Sums over ordered pairs of adjacent sites -/

/-- A symmetric function of adjacent pairs that vanishes on the pairs not split by `A`. -/
theorem sum_nbr_eq_two_mul_bd (A : Finset V) {F : V → V → ℝ} (hs : ∀ x y, F x y = F y x)
    (h0 : ∀ x y, (x ∈ A ↔ y ∈ A) → F x y = 0) :
    ∑ x, ∑ y ∈ nbr G x, F x y = 2 * ∑ p ∈ bd G A, F p.1 p.2 := by
  have h1 : ∀ x ∈ A, ∑ y ∈ nbr G x, F x y = ∑ y ∈ Aᶜ, if G.Adj x y then F x y else 0 := by
    intro x hx
    rw [nbr, sum_filter, ← sum_add_sum_compl A]
    refine add_eq_right.2 (sum_eq_zero fun y hy => ?_)
    rw [h0 x y (by simp [hx, hy]), ite_self]
  have h2 : ∀ x ∈ Aᶜ, ∑ y ∈ nbr G x, F x y = ∑ y ∈ A, if G.Adj y x then F y x else 0 := by
    intro x hx
    rw [nbr, sum_filter, ← sum_add_sum_compl A]
    rw [add_eq_left.2 (sum_eq_zero fun y hy => ?_)]
    · exact sum_congr rfl fun y _ => by rw [ite_adj_comm (G := G) x y, hs x y]
    · rw [h0 x y (by simp [mem_compl.1 hx, mem_compl.1 hy]), ite_self]
  rw [← sum_add_sum_compl A, sum_congr rfl h1, sum_congr rfl h2, sum_comm (s := Aᶜ), ← sum_bd G A F]
  ring

theorem deg_le_card_edgeFinset (x : V) : deg G x ≤ G.edgeFinset.card := by
  refine le_trans ?_ (card_bd_le G {x})
  refine card_le_card_of_injOn (fun y => (x, y)) (fun y hy => ?_) fun y _ y' _ h => (Prod.ext_iff.1 h).2
  have hy' := mem_nbr.1 (mem_coe.1 hy)
  exact mem_bd.2 ⟨mem_singleton_self x, by simpa using hy'.ne', hy'⟩

omit [DecidableEq V] in
theorem sum_deg_eq [DecidableEq V] : ∑ x, (deg G x : ℝ) = 2 * G.edgeFinset.card := by
  have h : ∀ x, deg G x = G.degree x := fun x => by
    rw [deg, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [mem_nbr]
  simp only [h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-! ## `Qe` on additive functions -/

/-- One step of the lazy walk on the sites. -/
def lazy (E : ℝ) (a : V → ℝ) (x : V) : ℝ := a x + 1 / (2 * E) * ∑ y ∈ nbr G x, (a y - a x)

/-- `Qe` as a linear map. -/
def QeL (lam E : ℝ) : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun := Qe G lam E
  map_add' f g := by
    funext A
    simp only [Qe, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' c f := by
    funext A
    simp only [Qe, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_add, ← mul_sum]
    ring

theorem QeL_pow_apply (lam E : ℝ) (u : ℕ) (f : Finset V → ℝ) :
    (QeL G lam E ^ u) f = (Qe G lam E)^[u] f := by
  rw [Module.End.pow_apply]
  rfl

variable {G}

theorem monotone_Qe {lam E : ℝ} (hlam0 : 0 ≤ lam) (hE : 0 < E) (hEG : (G.edgeFinset.card : ℝ) = E) :
    Monotone (Qe G lam E) := by
  intro f g hfg A
  have hB : ((bd G A).card : ℝ) / E ≤ 1 := by
    rw [div_le_one hE, ← hEG]
    exact_mod_cast card_bd_le G A
  exact add_le_add (mul_le_mul_of_nonneg_left (hfg A) (sub_nonneg.2 hB))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => add_le_add (hfg _) (hfg _)) (by positivity))

theorem iterate_Qe_mono {lam E : ℝ} (hlam0 : 0 ≤ lam) (hE : 0 < E) (hEG : (G.edgeFinset.card : ℝ) = E) (u : ℕ)
    {f g : Finset V → ℝ} (hfg : ∀ A, f A ≤ g A) (A : Finset V) :
    (Qe G lam E)^[u] f A ≤ (Qe G lam E)^[u] g A :=
  (monotone_Qe hlam0 hE hEG).iterate u hfg A

theorem iterate_Qe_nonneg {lam E : ℝ} (hlam0 : 0 ≤ lam) (hE : 0 < E) (hEG : (G.edgeFinset.card : ℝ) = E) (u : ℕ)
    {f : Finset V → ℝ} (hf : ∀ A, 0 ≤ f A) (A : Finset V) : 0 ≤ (Qe G lam E)^[u] f A := by
  have h := iterate_Qe_mono (f := (0 : Finset V → ℝ)) hlam0 hE hEG u hf A
  rwa [← QeL_pow_apply, map_zero] at h

theorem Qe_sum_le {lam E : ℝ} (hlam1 : lam ≤ 1) (hE : 0 < E) {a : V → ℝ} (ha : ∀ x, 0 ≤ a x)
    (A : Finset V) : Qe G lam E (fun B => ∑ x ∈ B, a x) A ≤ ∑ x ∈ A, lazy G E a x := by
  have h1 : ∀ p ∈ bd G A, ∑ x ∈ A.erase p.1, a x + ∑ x ∈ insert p.2 A, a x =
      2 * ∑ x ∈ A, a x + (a p.2 - a p.1) := by
    intro p hp
    have hp' := mem_bd.1 hp
    rw [sum_erase_eq_sub hp'.1, sum_insert hp'.2.1]
    ring
  have h2 : 0 ≤ ∑ p ∈ bd G A, (∑ x ∈ A, a x + (a p.2 - a p.1) / 2) := by
    refine sum_nonneg fun p hp => ?_
    have h3 := single_le_sum (fun x _ => ha x) (mem_bd.1 hp).1
    have h4 := ha p.2
    have h5 := ha p.1
    linarith
  rw [Qe, sum_congr rfl h1]
  simp only [lazy, sum_add_distrib, ← mul_sum, sum_nbr_sub_eq_bd]
  simp only [sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul] at h2 ⊢
  have h6 : 0 ≤ (1 - lam) / E * (((bd G A).card : ℝ) * ∑ x ∈ A, a x + (∑ p ∈ bd G A, (a p.2 - a p.1)) / 2) :=
    mul_nonneg (div_nonneg (by linarith) hE.le) h2
  have h7 : ∑ x ∈ A, a x + 1 / (2 * E) * ∑ p ∈ bd G A, (a p.2 - a p.1) -
      ((1 - ((bd G A).card : ℝ) / E) * ∑ x ∈ A, a x +
        lam / (2 * E) * (((bd G A).card : ℝ) * (2 * ∑ x ∈ A, a x) + ∑ p ∈ bd G A, (a p.2 - a p.1))) =
      (1 - lam) / E * (((bd G A).card : ℝ) * ∑ x ∈ A, a x + (∑ p ∈ bd G A, (a p.2 - a p.1)) / 2) := by
    field_simp
    ring
  linarith

theorem lazy_nonneg {E : ℝ} (hE : 0 < E) (hEG : (G.edgeFinset.card : ℝ) = E) {a : V → ℝ} (ha : ∀ x, 0 ≤ a x)
    (x : V) : 0 ≤ lazy G E a x := by
  have h1 : (deg G x : ℝ) ≤ E := by rw [← hEG]; exact_mod_cast deg_le_card_edgeFinset G x
  have h2 : lazy G E a x = a x * (1 - deg G x / (2 * E)) + 1 / (2 * E) * ∑ y ∈ nbr G x, a y := by
    rw [lazy, sum_sub_distrib, sum_const, nsmul_eq_mul, deg]
    ring
  have h3 : (deg G x : ℝ) / (2 * E) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rw [h2]
  exact add_nonneg (mul_nonneg (ha x) (sub_nonneg.2 h3))
    (mul_nonneg (by positivity) (sum_nonneg fun y _ => ha y))

theorem sum_lazy (E : ℝ) (a : V → ℝ) : ∑ x, lazy G E a x = ∑ x, a x := by
  simp only [lazy, sum_add_distrib, ← mul_sum, sum_nbr_sub_eq_bd]
  simp [bd]

/-- For disjoint sets `B i`, `Qe^u` applied to an additive function and summed over the `B i` is at most its total. -/
theorem sum_iterate_Qe_le {ι : Type*} [Fintype ι] {lam E : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hE : 0 < E)
    (hEG : (G.edgeFinset.card : ℝ) = E) {B : ι → Finset V} (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {a : V → ℝ} (ha : ∀ x, 0 ≤ a x) (u : ℕ) :
    ∑ i, ((Qe G lam E)^[u] fun A => ∑ x ∈ A, a x) (B i) ≤ ∑ x, a x := by
  induction u generalizing a with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [← sum_biUnion fun i _ j _ hij => hB i j hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => ha x
  | succ u ih =>
    refine le_trans (sum_le_sum fun i _ => ?_) ((ih (lazy_nonneg hE hEG ha)).trans (sum_lazy E a).le)
    rw [Function.iterate_succ_apply]
    exact iterate_Qe_mono hlam0 hE hEG u (Qe_sum_le hlam1 hE ha) (B i)

theorem Qe_one (lam E : ℝ) (A : Finset V) :
    Qe G lam E (fun _ => 1) A = 1 - (1 - lam) * (((bd G A).card : ℝ) / E) := by
  simp only [Qe, sum_const, nsmul_eq_mul]
  ring

/-- The total mass drops by `(1 − λ)` times the mean of `|∂A|/E`. -/
theorem iterate_Qe_one_succ (lam E : ℝ) (u : ℕ) (A : Finset V) :
    ((Qe G lam E)^[u + 1] fun _ => 1) A = ((Qe G lam E)^[u] fun _ => 1) A -
      (1 - lam) * ((Qe G lam E)^[u] fun A => ((bd G A).card : ℝ) / E) A := by
  have h : Qe G lam E (fun _ => 1) =
      (fun _ => 1) - (1 - lam) • fun A : Finset V => ((bd G A).card : ℝ) / E := by
    funext A
    rw [Qe_one]
    rfl
  rw [Function.iterate_succ_apply, h, ← QeL_pow_apply, map_sub, map_smul, QeL_pow_apply, QeL_pow_apply]
  rfl

/-- The mean boundary size, summed over all steps and over `r` sets, is at most `r / (1 − λ)`. -/
theorem sum_split_le {ι : Type*} [Fintype ι] {lam E : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hE : 0 < E)
    (hEG : (G.edgeFinset.card : ℝ) = E) (B : ι → Finset V) (T : ℕ) :
    ∑ u ∈ range T, ∑ i, ((Qe G lam E)^[u] fun A => ((bd G A).card : ℝ) / E) (B i) ≤
      Fintype.card ι / (1 - lam) := by
  have h1 : ∀ i, (1 - lam) * ∑ u ∈ range T, ((Qe G lam E)^[u] fun A => ((bd G A).card : ℝ) / E) (B i) ≤ 1 := by
    intro i
    have h2 : ∀ T : ℕ, (1 - lam) * ∑ u ∈ range T, ((Qe G lam E)^[u] fun A => ((bd G A).card : ℝ) / E) (B i) =
        1 - ((Qe G lam E)^[T] fun _ => 1) (B i) := by
      intro T
      induction T with
      | zero => simp
      | succ T ih => rw [sum_range_succ, mul_add, ih, iterate_Qe_one_succ]; ring
    rw [h2 T]
    linarith [iterate_Qe_nonneg hlam0 hE hEG T (f := fun _ => 1) (fun _ => zero_le_one) (B i)]
  rw [sum_comm, le_div_iff₀ (by linarith), mul_comm, mul_sum]
  refine (sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  simp

/-! ## The sign chain -/

omit [Fintype V] in
/-- The sign at `x`; `D` is the set of sites with outcome `−1`. -/
def sgn (D : Finset V) (x : V) : ℝ := if x ∈ D then -1 else 1

omit [Fintype V] in
/-- The product of the signs over `B`. -/
def chiB (B D : Finset V) : ℝ := ∏ x ∈ B, sgn D x

variable (G) in
/-- One step of the outcome chain: an edge `xy` flips both signs with probability `(1 − λ(s_x + s_y)/2)/2`. -/
def signOp (lam E : ℝ) (f : Finset V → ℝ) (D : Finset V) : ℝ :=
  f D + 1 / (2 * E) * ∑ x, ∑ y ∈ nbr G x,
    (1 - lam * (sgn D x + sgn D y) / 2) / 2 * (f (symmDiff D {x, y}) - f D)

omit [Fintype V] in
theorem sgn_mul_self (D : Finset V) (x : V) : sgn D x * sgn D x = 1 := by
  unfold sgn; split_ifs <;> norm_num

omit [Fintype V] in
theorem abs_sgn (D : Finset V) (x : V) : |sgn D x| = 1 := by
  unfold sgn; split_ifs <;> norm_num

omit [Fintype V] in
theorem abs_chiB (B D : Finset V) : |chiB B D| = 1 := by
  rw [chiB, abs_prod]
  exact prod_eq_one fun x _ => abs_sgn D x

omit [Fintype V] in
theorem chiB_empty_right (B : Finset V) : chiB B ∅ = 1 := by simp [chiB, sgn]

omit [Fintype V] in
theorem chiB_insert {B : Finset V} {y : V} (hy : y ∉ B) (D : Finset V) :
    chiB (insert y B) D = sgn D y * chiB B D := prod_insert hy

omit [Fintype V] in
theorem chiB_erase {B : Finset V} {x : V} (hx : x ∈ B) (D : Finset V) :
    chiB (B.erase x) D = sgn D x * chiB B D := by
  rw [chiB, chiB, ← mul_prod_erase B _ hx, ← mul_assoc, sgn_mul_self, one_mul]

omit [Fintype V] in
theorem sgn_symmDiff (D : Finset V) {x y : V} (hxy : x ≠ y) (z : V) :
    sgn (symmDiff D {x, y}) z = (if z = x then -1 else 1) * (if z = y then -1 else 1) * sgn D z := by
  unfold sgn
  by_cases h1 : z = x
  · subst h1
    by_cases h : z ∈ D <;> simp [mem_symmDiff, h, hxy]
  · by_cases h2 : z = y
    · subst h2
      by_cases h : z ∈ D <;> simp [mem_symmDiff, h, h1]
    · by_cases h : z ∈ D <;> simp [mem_symmDiff, h, h1, h2]

omit [Fintype V] in
/-- Flipping both signs on `xy` changes the sign of `chiB B` exactly if `B` splits `x` and `y`. -/
theorem chiB_symmDiff (B D : Finset V) {x y : V} (hxy : x ≠ y) :
    chiB B (symmDiff D {x, y}) = (if (x ∈ B ↔ y ∈ B) then 1 else -1) * chiB B D := by
  simp only [chiB, sgn_symmDiff D hxy, prod_mul_distrib, prod_ite_eq']
  by_cases h1 : x ∈ B <;> by_cases h2 : y ∈ B <;> simp [h1, h2]

theorem signOp_chiB (lam E : ℝ) (B D : Finset V) :
    signOp G lam E (chiB B) D = Qe G lam E (fun A => chiB A D) B := by
  have h1 : ∑ x, ∑ y ∈ nbr G x, (1 - lam * (sgn D x + sgn D y) / 2) / 2 *
        (chiB B (symmDiff D {x, y}) - chiB B D) =
      ∑ x, ∑ y ∈ nbr G x, (if (x ∈ B ↔ y ∈ B) then 0 else
        -((1 - lam * (sgn D x + sgn D y) / 2) * chiB B D)) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
    rw [chiB_symmDiff B D (mem_nbr.1 hy).ne]
    split_ifs <;> ring
  have h2 : ∀ p ∈ bd G B, (if (p.1 ∈ B ↔ p.2 ∈ B) then 0 else
      -((1 - lam * (sgn D p.1 + sgn D p.2) / 2) * chiB B D)) =
      -chiB B D + lam / 2 * (chiB (B.erase p.1) D + chiB (insert p.2 B) D) := by
    intro p hp
    have hp' := mem_bd.1 hp
    rw [ite_eq_right (by simp [hp'.1, hp'.2.1]), chiB_erase hp'.1, chiB_insert hp'.2.1]
    ring
  rw [signOp, h1, sum_nbr_eq_two_mul_bd G B
    (F := fun x y => if (x ∈ B ↔ y ∈ B) then 0 else -((1 - lam * (sgn D x + sgn D y) / 2) * chiB B D))
    (fun x y => by rw [add_comm (sgn D x)]; exact if_congr ⟨Iff.symm, Iff.symm⟩ rfl rfl)
    (fun x y h => ite_eq_left h), sum_congr rfl h2, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Qe]
  ring

/-- `signOp` commutes with linear functionals of a parameter. -/
theorem signOp_functional (lam E : ℝ) (l : (Finset V → ℝ) →ₗ[ℝ] ℝ) (c : Finset V → Finset V → ℝ) (D : Finset V) :
    signOp G lam E (fun D => l (c D)) D = l fun A => signOp G lam E (fun D => c D A) D := by
  have h : (fun A => signOp G lam E (fun D => c D A) D) = c D + (1 / (2 * E)) • ∑ x, ∑ y ∈ nbr G x,
      ((1 - lam * (sgn D x + sgn D y) / 2) / 2) • (c (symmDiff D {x, y}) - c D) := by
    funext A
    simp [signOp, Finset.sum_apply]
  rw [h]
  simp only [map_add, map_smul, map_sum, map_sub, smul_eq_mul, signOp]

/-- Duality for `u` steps. -/
theorem iterate_signOp_chiB (lam E : ℝ) (u : ℕ) (B D : Finset V) :
    (signOp G lam E)^[u] (chiB B) D = ((Qe G lam E)^[u] fun A => chiB A D) B := by
  induction u generalizing D with
  | zero => rfl
  | succ u ih =>
    have h1 : (signOp G lam E)^[u] (chiB B) =
        fun D => ((LinearMap.proj B).comp (QeL G lam E ^ u)) fun A => chiB A D := by
      funext D
      rw [ih D, ← QeL_pow_apply]
      rfl
    rw [Function.iterate_succ_apply', h1, signOp_functional]
    simp only [signOp_chiB]
    rw [Function.iterate_succ_apply, ← QeL_pow_apply]
    rfl

/-- Duality for a sum of characters. -/
theorem iterate_signOp_sum_chiB {ι : Type*} [Fintype ι] (lam E : ℝ) (u : ℕ) (B : ι → Finset V) (D : Finset V) :
    ((signOp G lam E)^[u] fun D => ∑ i, chiB (B i) D) D =
      ∑ i, ((Qe G lam E)^[u] fun A => chiB A D) (B i) := by
  induction u generalizing D with
  | zero => rfl
  | succ u ih =>
    have h1 : ((signOp G lam E)^[u] fun D => ∑ i, chiB (B i) D) =
        fun D => ((∑ i, LinearMap.proj (B i) : (Finset V → ℝ) →ₗ[ℝ] ℝ).comp (QeL G lam E ^ u))
          fun A => chiB A D := by
      funext D
      rw [ih D, LinearMap.comp_apply, LinearMap.sum_apply, QeL_pow_apply]
      rfl
    rw [Function.iterate_succ_apply', h1, signOp_functional]
    simp only [signOp_chiB]
    rw [LinearMap.comp_apply, LinearMap.sum_apply, QeL_pow_apply]
    simp only [Function.iterate_succ_apply]
    rfl

/-! ## The variance -/

omit [Fintype V] in
/-- The flip probabilities lie in `[0, 1]`. -/
theorem rate_mem {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (D : Finset V) (x y : V) :
    0 ≤ (1 - lam * (sgn D x + sgn D y) / 2) / 2 ∧ (1 - lam * (sgn D x + sgn D y) / 2) / 2 ≤ 1 := by
  unfold sgn
  split_ifs <;> constructor <;> linarith

theorem signOp_mono {lam E : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hE : 0 < E)
    (hEG : (G.edgeFinset.card : ℝ) = E) : Monotone (signOp G lam E) := by
  intro f g hfg D
  set r : V → V → ℝ := fun x y => (1 - lam * (sgn D x + sgn D y) / 2) / 2 with hr
  have hr1 : ∀ x y, 0 ≤ r x y ∧ r x y ≤ 1 := rate_mem hlam0 hlam1 D
  have hs : 1 / (2 * E) * ∑ x, ∑ y ∈ nbr G x, r x y ≤ 1 := by
    have h : ∑ x, ∑ y ∈ nbr G x, r x y ≤ 2 * E := by
      rw [← hEG, ← sum_deg_eq G]
      refine sum_le_sum fun x _ => (sum_le_sum fun y _ => (hr1 x y).2).trans (le_of_eq ?_)
      simp [deg]
    rw [one_div, inv_mul_le_iff₀ (by linarith)]
    linarith
  have hexp : ∀ f : Finset V → ℝ, signOp G lam E f D = (1 - 1 / (2 * E) * ∑ x, ∑ y ∈ nbr G x, r x y) * f D +
      1 / (2 * E) * ∑ x, ∑ y ∈ nbr G x, r x y * f (symmDiff D {x, y}) := by
    intro f
    have : ∑ x, ∑ y ∈ nbr G x, r x y * (f (symmDiff D {x, y}) - f D) =
        ∑ x, ∑ y ∈ nbr G x, r x y * f (symmDiff D {x, y}) - (∑ x, ∑ y ∈ nbr G x, r x y) * f D := by
      simp only [mul_sub, sum_sub_distrib, sum_mul]
    rw [signOp, this]
    ring
  rw [hexp f, hexp g]
  exact add_le_add (mul_le_mul_of_nonneg_left (hfg D) (sub_nonneg.2 hs))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hfg _) (hr1 x y).1) (by positivity))

theorem signOp_add_const (lam E : ℝ) (f : Finset V → ℝ) (c : ℝ) (D : Finset V) :
    signOp G lam E (fun D => f D + c) D = signOp G lam E f D + c := by
  simp only [signOp, add_sub_add_right_eq_sub]
  ring

/-- The one-step variance is at most the mean squared change over the edges. -/
theorem signOp_sq_sub_le {lam E : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hE : 0 < E) (g : Finset V → ℝ)
    (D : Finset V) : signOp G lam E (fun D => g D ^ 2) D - signOp G lam E g D ^ 2 ≤
      1 / (2 * E) * ∑ x, ∑ y ∈ nbr G x, (g (symmDiff D {x, y}) - g D) ^ 2 := by
  have h1 : ∑ x, ∑ y ∈ nbr G x, (1 - lam * (sgn D x + sgn D y) / 2) / 2 * (g (symmDiff D {x, y}) ^ 2 - g D ^ 2) =
      2 * g D * ∑ x, ∑ y ∈ nbr G x, (1 - lam * (sgn D x + sgn D y) / 2) / 2 * (g (symmDiff D {x, y}) - g D) +
      ∑ x, ∑ y ∈ nbr G x, (1 - lam * (sgn D x + sgn D y) / 2) / 2 * (g (symmDiff D {x, y}) - g D) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ∑ y ∈ nbr G x, (1 - lam * (sgn D x + sgn D y) / 2) / 2 * (g (symmDiff D {x, y}) - g D) ^ 2 ≤
      ∑ x, ∑ y ∈ nbr G x, (g (symmDiff D {x, y}) - g D) ^ 2 :=
    sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_of_le_one_left (sq_nonneg _) (rate_mem hlam0 hlam1 D x y).2
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (2 * E) by positivity)
  simp only [signOp]
  rw [h1]
  set S := ∑ x, ∑ y ∈ nbr G x, (1 - lam * (sgn D x + sgn D y) / 2) / 2 * (g (symmDiff D {x, y}) - g D)
  have h4 := sq_nonneg (1 / (2 * E) * S)
  linarith

/-- The variances of the single steps add up. -/
theorem iterate_signOp_variance_le {lam E : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hE : 0 < E)
    (hEG : (G.edgeFinset.card : ℝ) = E) (F : Finset V → ℝ) (c : ℕ → ℝ)
    (hc : ∀ u D, 1 / (2 * E) * ∑ x, ∑ y ∈ nbr G x,
      ((signOp G lam E)^[u] F (symmDiff D {x, y}) - (signOp G lam E)^[u] F D) ^ 2 ≤ c u) (T : ℕ) (D : Finset V) :
    ((signOp G lam E)^[T] fun D => F D ^ 2) D - ((signOp G lam E)^[T] F D) ^ 2 ≤ ∑ u ∈ range T, c u := by
  induction T generalizing D with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sum_range_succ]
    have h1 := signOp_mono hlam0 hlam1 hE hEG
      (show ((signOp G lam E)^[T] fun D => F D ^ 2) ≤
        fun D => (signOp G lam E)^[T] F D ^ 2 + ∑ u ∈ range T, c u from fun D => by linarith [ih D]) D
    rw [signOp_add_const] at h1
    linarith [signOp_sq_sub_le (G := G) hlam0 hlam1 hE ((signOp G lam E)^[T] F) D, hc T D]

omit [Fintype V] in
/-- The indicator that `A` splits the pair `x, y`. -/
def splitI (x y : V) (A : Finset V) : ℝ := if (x ∈ A ↔ y ∈ A) then 0 else 1

omit [Fintype V] in
theorem splitI_nonneg (x y : V) (A : Finset V) : 0 ≤ splitI x y A := by
  unfold splitI; split_ifs <;> norm_num

/-- The total weight of the sets that split a pair is at most `2`. -/
theorem sum_iterate_splitI_le {ι : Type*} [Fintype ι] {lam E : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hE : 0 < E)
    (hEG : (G.edgeFinset.card : ℝ) = E) {B : ι → Finset V} (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (u : ℕ)
    (x y : V) : ∑ i, (Qe G lam E)^[u] (splitI x y) (B i) ≤ 2 := by
  set a : V → ℝ := fun z => (if z = x then 1 else 0) + if z = y then 1 else 0 with ha
  have ha0 : ∀ z, 0 ≤ a z := fun z => by simp only [ha]; split_ifs <;> norm_num
  have h1 : ∀ A, splitI x y A ≤ ∑ z ∈ A, a z := by
    intro A
    simp only [ha, sum_add_distrib, sum_ite_eq', splitI]
    by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ A <;> simp [h1, h2]
  refine (sum_le_sum fun i _ => iterate_Qe_mono hlam0 hE hEG u h1 (B i)).trans
    ((sum_iterate_Qe_le hlam0 hlam1 hE hEG hB ha0 u).trans (le_of_eq ?_))
  simp only [ha, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  norm_num

/-- Flipping both signs on `xy` changes `∑ᵢ Qe^u chi (B i)` by at most twice the weight of the sets that split
`x, y`. -/
theorem abs_sum_iterate_chiB_sub_le {ι : Type*} [Fintype ι] {lam E : ℝ} (hlam0 : 0 ≤ lam) (hE : 0 < E)
    (hEG : (G.edgeFinset.card : ℝ) = E) (B : ι → Finset V) (u : ℕ) (D : Finset V) {x y : V} (hxy : x ≠ y) :
    |∑ i, ((Qe G lam E)^[u] fun A => chiB A (symmDiff D {x, y})) (B i) -
      ∑ i, ((Qe G lam E)^[u] fun A => chiB A D) (B i)| ≤ 2 * ∑ i, (Qe G lam E)^[u] (splitI x y) (B i) := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have h1 : ∀ A, |chiB A (symmDiff D {x, y}) - chiB A D| ≤ 2 * splitI x y A := by
    intro A
    rw [chiB_symmDiff A D hxy, splitI]
    split_ifs
    · simp
    · rw [show -1 * chiB A D - chiB A D = -(2 * chiB A D) by ring, abs_neg, abs_mul, abs_chiB]
      norm_num
  have h2 : ∀ (s : ℝ), s * (Qe G lam E)^[u] (splitI x y) (B i) =
      ((Qe G lam E)^[u] fun A => s * splitI x y A) (B i) := fun s => by
    rw [← QeL_pow_apply, ← QeL_pow_apply]
    exact (congrFun (map_smul (QeL G lam E ^ u) s (splitI x y)) (B i)).symm
  have h3 : ((Qe G lam E)^[u] fun A => chiB A (symmDiff D {x, y})) (B i) -
      ((Qe G lam E)^[u] fun A => chiB A D) (B i) =
      ((Qe G lam E)^[u] fun A => chiB A (symmDiff D {x, y}) - chiB A D) (B i) := by
    simp only [← QeL_pow_apply]
    exact (congrFun (map_sub (QeL G lam E ^ u) _ _) (B i)).symm
  rw [h3, abs_le]
  constructor
  · rw [show -(2 * (Qe G lam E)^[u] (splitI x y) (B i)) = (-2) * (Qe G lam E)^[u] (splitI x y) (B i) by ring, h2]
    exact iterate_Qe_mono hlam0 hE hEG u (fun A => by linarith [(abs_le.1 (h1 A)).1]) (B i)
  · rw [h2]
    exact iterate_Qe_mono hlam0 hE hEG u (fun A => (abs_le.1 (h1 A)).2) (B i)

/-- Summed over the ordered pairs of adjacent sites, the weight of the sets that split the pair is twice the mean
number of boundary edges. -/
theorem sum_nbr_iterate_splitI (lam : ℝ) {E : ℝ} (hE : 0 < E) (u : ℕ) (A : Finset V) :
    1 / (2 * E) * ∑ x, ∑ y ∈ nbr G x, (Qe G lam E)^[u] (splitI x y) A =
      ((Qe G lam E)^[u] fun A => ((bd G A).card : ℝ) / E) A := by
  have h1 : (fun A => ((bd G A).card : ℝ) / E) = (1 / (2 * E)) • ∑ x, ∑ y ∈ nbr G x, splitI x y := by
    funext A
    have h2 : ∀ p ∈ bd G A, splitI p.1 p.2 A = 1 := fun p hp => by
      have hp' := mem_bd.1 hp
      simp [splitI, hp'.1, hp'.2.1]
    have h3 := sum_nbr_eq_two_mul_bd G A (F := fun x y => splitI x y A)
      (fun x y => if_congr ⟨Iff.symm, Iff.symm⟩ rfl rfl) (fun x y h => ite_eq_left h)
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_one] at h3
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [h3]
    field_simp
  rw [h1, ← QeL_pow_apply, map_smul]
  simp only [map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, QeL_pow_apply]

/-- For disjoint sets, the variance of `∑ᵢ chiB (B i)` for the chain started with all signs `+` is at most
`8 r / (1 − λ)`, for `r` sets and every number of steps. -/
theorem signOp_variance_le {ι : Type*} [Fintype ι] {lam E : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hE : 0 < E)
    (hEG : (G.edgeFinset.card : ℝ) = E) {B : ι → Finset V} (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (T : ℕ) :
    ((signOp G lam E)^[T] fun D => (∑ i, chiB (B i) D) ^ 2) ∅ -
      (((signOp G lam E)^[T] fun D => ∑ i, chiB (B i) D) ∅) ^ 2 ≤ 8 * Fintype.card ι / (1 - lam) := by
  have h := iterate_signOp_variance_le hlam0 hlam1.le hE hEG (fun D => ∑ i, chiB (B i) D)
    (fun u => 8 * ∑ i, ((Qe G lam E)^[u] fun A => ((bd G A).card : ℝ) / E) (B i)) (fun u D => ?_) T ∅
  · refine h.trans ?_
    rw [← mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sum_split_le hlam0 hlam1 hE hEG B T) (by norm_num)
  · simp only [iterate_signOp_sum_chiB]
    have h1 : ∀ x, ∀ y ∈ nbr G x, (∑ i, ((Qe G lam E)^[u] fun A => chiB A (symmDiff D {x, y})) (B i) -
        ∑ i, ((Qe G lam E)^[u] fun A => chiB A D) (B i)) ^ 2 ≤
        8 * ∑ i, (Qe G lam E)^[u] (splitI x y) (B i) := by
      intro x y hy
      have h2 := abs_sum_iterate_chiB_sub_le hlam0 hE hEG B u D (mem_nbr.1 hy).ne
      have h3 := sum_iterate_splitI_le hlam0 hlam1.le hE hEG hB u x y
      have h4 : 0 ≤ ∑ i, (Qe G lam E)^[u] (splitI x y) (B i) :=
        sum_nonneg fun i _ => iterate_Qe_nonneg hlam0 hE hEG u (splitI_nonneg x y) (B i)
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans ?_
      nlinarith only [h3, h4]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum (h1 x))
      (show 0 ≤ 1 / (2 * E) by positivity)).trans (le_of_eq ?_)
    simp only [← sum_nbr_iterate_splitI lam hE, ← mul_sum]
    rw [mul_left_comm]
    congr 2
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm

end StrongKDesign.ScaleChain
