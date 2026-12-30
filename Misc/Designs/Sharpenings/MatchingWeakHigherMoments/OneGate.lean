import Misc.Designs.StrongKDesign.IntervalProj.Operator
import Misc.Designs.StrongKDesign.RelDesign.OneGate
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.Components
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.ScalarRecursion

/-!
# The action of a layer on the components

## Main results

* **`hsN_gateCE_le_of_oneSite`**: an operator that is traceless on one site of a gate and the identity on the other site loses the
  factor `1/(q² + 1)` of its squared norm under the gate. This holds for every number `t` of copies.
* `hsNorm_siteComp_gateCE_le_of_one`, `..._of_two`, `..._of_disjoint`: the components after one gate, in terms of the
  components before it;
* `compNorm_matchLayer_le`: domination of the components by products over the pairs of a matching;
* **`compNorm_layerAvg_le`**: the same for the average over the matchings. This is the hypothesis `CompRecursion` of the scalar
  recursion.

## Proof idea

The first bound is the Haar average over a gate on one copy (`hsN_cdep_copy_le`) and an induction over the copies
(`hsN_cdep_univ_le`), because `depolC` is the map `cdep` of `Misc/Designs/StrongKDesign/RelDesign/CellDep.lean`.

For the components, fix a set `C` that contains neither site of the gate on `i` and `j`. The part of `X` that is traceless on the
sites of `C` and the identity on the sites off `C`, `i`, `j` is the sum of the components on `C`, `C ∪ {i}`, `C ∪ {j}` and
`C ∪ {i, j}` (`oneGate_split_le`). The gate fixes the first one. An operator on one site loses the factor `(q² + 1)^(-1/2)` of its
norm when it enters the gate, and again when the output is projected to operators on one site (`oneGate_norm_le`).

The gates of a matching act on different pairs, so the bounds are multiplied, by induction over the list of gates
(`hsNorm_siteComp_chanList_le`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

variable {n q t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

local notation "MatR" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## Depolarized cells -/

omit [Fintype α] [DecidableEq α] in
/-- `depolC` is the conditional expectation `cdep`. -/
theorem oneGate_cdep_eq (C : Finset (Fin t × Fin n)) (X : MatR) : cdep t α C X = depolC C X := by
  have hcard : (Fintype.card (Fin t × Fin n → Fin q) : ℂ) = (q : ℂ) ^ (n * t) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      mul_comm t n]
  have hput : ∀ (c : Fin t × Fin n → Fin q) (x : PReg n q t 0 × α),
      (cellE t α).symm (C.piecewise c (cellE t α x).1, (cellE t α x).2) = putCells C (fun m i => c (m, i)) x := by
    intro c x
    refine Prod.ext (Prod.ext (funext fun m => funext fun i => ?_) rfl) rfl
    change C.piecewise c (fun z : Fin t × Fin n => x.1.1 z.1 z.2) (m, i) = if (m, i) ∈ C then c (m, i) else x.1.1 m i
    by_cases h : (m, i) ∈ C
    · rw [Finset.piecewise_eq_of_mem _ _ _ h, ite_eq_left h]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ h, ite_eq_right h]
  ext x y
  rw [cellAvg_cdep_apply, hcard]
  change _ = if AgreeCells C x y then
    ((q : ℂ) ^ (n * t))⁻¹ * ∑ z : Fin t → Reg n q, X (putCells C z x) (putCells C z y) else 0
  refine if_congr Iff.rfl (congrArg (fun s : ℂ => ((q : ℂ) ^ (n * t))⁻¹ * s) ?_) rfl
  refine Fintype.sum_equiv (Equiv.curry (Fin t) (Fin n) (Fin q)) _ _ fun c => ?_
  exact congrArg₂ (fun a b => X a b) (hput c x) (hput c y)

theorem oneGate_product_pair (c : Fin t) (i j : Fin n) :
    ({c} : Finset (Fin t)) ×ˢ ({i, j} : Finset (Fin n)) = {(c, i), (c, j)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_insert, Prod.mk.injEq]
  tauto

theorem oneGate_product_single (c : Fin t) (j : Fin n) :
    ({c} : Finset (Fin t)) ×ˢ ({j} : Finset (Fin n)) = {(c, j)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]

/-- The factor of `hsN_cdep_copy_le` for one site of a pair. -/
theorem oneGate_factor (hq : 2 ≤ q) :
    ((q : ℝ) ^ (2 * (2 - 1)) - 1) / ((q : ℝ) ^ (2 * 2) - 1) = 1 / ((q : ℝ) ^ 2 + 1) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2]
  have h2 : (q : ℝ) ^ (2 * 2) = (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
  have h5 : (0 : ℝ) < (q : ℝ) ^ 2 * (q : ℝ) ^ 2 - 1 := by
    have h6 := mul_le_mul h4 h4 (by norm_num) (by positivity)
    linarith only [h6]
  have h7 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  rw [h2, show 2 * (2 - 1) = 2 from rfl, div_eq_div_iff h5.ne' h7.ne']
  ring

/-- **One gate and one copy.** Let `W` be fixed by the gate on `e` and traceless on the pair in the copy `c`. The part of `W` that
is, in the copy `c`, the identity on the second site has at most the share `1/(q² + 1)` of the squared norm. -/
theorem hsN_depolC_one_copy_le (hq : 2 ≤ q) (e : Edge n) (c : Fin t) {W : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hW : gateCE t 0 α e W = W) (h0 : depolC {(c, e.1.1), (c, e.1.2)} W = 0) :
    hsN (depolC {(c, e.1.2)} W) ≤ 1 / ((q : ℝ) ^ 2 + 1) * hsN W := by
  have h1 : cdep t α (({c} : Finset (Fin t)) ×ˢ ({e.1.1, e.1.2} : Finset (Fin n))) W = 0 := by
    rw [oneGate_product_pair, oneGate_cdep_eq]
    exact h0
  have h2 : regionCE t 0 α {e.1.1, e.1.2} W = W := by
    rw [← IntervalProj.gateCE_eq_regionCE_pair α t 0 e]
    exact hW
  have h3 := hsN_cdep_copy_le t α (n := n) hq (R := {e.1.1, e.1.2}) (R₀ := {e.1.2}) (by simp)
    (Finset.singleton_nonempty _) c h2 h1
  rw [Finset.card_pair e.2, Finset.card_singleton, oneGate_factor hq, oneGate_product_single, oneGate_cdep_eq] at h3
  exact h3

/-- **One gate on an operator on one site.** `i` is one of the two sites of `e` and `j` the other one. -/
theorem hsN_gateCE_le_of_oneSite (hq : 2 ≤ q) {e : Edge n} {i j : Fin n} (he : e.1 = (i, j) ∨ e.1 = (j, i))
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hi : depol {i} X = 0) (hj : depol {j} X = X) :
    hsN (gateCE t 0 α e X) ≤ 1 / ((q : ℝ) ^ 2 + 1) * hsN X := by
  have hq1 : 1 ≤ q := by omega
  have hij : i ≠ j := by
    have h : e.1.1 ≠ e.1.2 := e.2
    rcases he with he | he
    · rw [he] at h
      exact h
    · rw [he] at h
      exact h.symm
  have hG : gateCE (q := q) t 0 α e = regionCE t 0 α {i, j} := by
    have hpair : ({e.1.1, e.1.2} : Finset (Fin n)) = {i, j} := by
      have h1 : ∀ p : Fin n × Fin n, p = (i, j) ∨ p = (j, i) → ({p.1, p.2} : Finset (Fin n)) = {i, j} := by
        rintro p (h | h)
        · subst h
          rfl
        · subst h
          exact Finset.pair_comm _ _
      exact h1 e.1 he
    rw [IntervalProj.gateCE_eq_regionCE_pair α t 0 e, hpair]
  have hl : cdep t α (Finset.univ ×ˢ {j}) X = X := (oneGate_cdep_eq _ X).trans hj
  have hi' : cdep t α (Finset.univ ×ˢ {i}) X = 0 := (oneGate_cdep_eq _ X).trans hi
  have h0 : cdep t α (Finset.univ ×ˢ {i, j}) X = 0 := by
    have e1 : (Finset.univ : Finset (Fin t)) ×ˢ ({i, j} : Finset (Fin n)) =
        (Finset.univ : Finset (Fin t)) ×ˢ ({i} : Finset (Fin n)) ∪
          (Finset.univ : Finset (Fin t)) ×ˢ ({j} : Finset (Fin n)) := by
      rw [Finset.insert_eq, Finset.product_union]
    rw [e1, ← cdep_cdep t α hq1, hl, hi']
  have hR := isCondExp_regionCE (q := q) t 0 α ({i, j} : Finset (Fin n))
  have hL := isCondExp_cdep (q := q) t α hq1 ((Finset.univ : Finset (Fin t)) ×ˢ ({j} : Finset (Fin n)))
  have hw0 : cdep t α (Finset.univ ×ˢ {i, j}) (regionCE t 0 α {i, j} X) = 0 := by
    rw [cdep_univ_regionCE_of_subset t α hq1 (Finset.Subset.refl _), h0]
  have b := hsN_cdep_univ_le t α (n := n) hq (R := {i, j}) (R₀ := {j}) (by simp) (Finset.singleton_nonempty j) (hR.idem X) hw0
  rw [Finset.card_pair hij, Finset.card_singleton, oneGate_factor hq] at b
  rw [hG]
  exact oneGate_hsN_le_of_fixed hR hL (by positivity) hl b

/-! ## Norms -/

section Norms

variable {ι κ : Type*} [Fintype ι]

theorem oneGate_hsRe_zero (Z : Matrix ι ι ℂ) : Rqc.hsRe 0 Z = 0 := by
  simp [Rqc.hsRe]

theorem oneGate_hsNorm_zero : hsNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [hsNorm, hsN]

theorem oneGate_hsNorm_smul {c : ℝ} (hc : 0 ≤ c) (X : Matrix ι ι ℂ) : hsNorm ((c : ℂ) • X) = c * hsNorm X := by
  have h : hsN ((c : ℂ) • X) = c ^ 2 * hsN X := by
    show Rqc.hsRe ((c : ℂ) • X) ((c : ℂ) • X) = c ^ 2 * Rqc.hsRe X X
    rw [Rqc.hsRe_smul_left, Rqc.hsRe_smul_right]
    ring
  rw [hsNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, hsNorm]

theorem oneGate_hsNorm_sum_le (s : Finset κ) (Z : κ → Matrix ι ι ℂ) :
    hsNorm (∑ i ∈ s, Z i) ≤ ∑ i ∈ s, hsNorm (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, oneGate_hsNorm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hsNorm_add_le _ _).trans (add_le_add le_rfl ih)

variable [DecidableEq ι]

/-- A conditional expectation is symmetric for the real pairing. -/
theorem oneGate_hsRe_condExp {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : Rqc.IsCondExp E) (V Z : Matrix ι ι ℂ) :
    Rqc.hsRe V (E Z) = Rqc.hsRe (E V) Z := by
  have h : (Vᴴ * E Z).trace = ((E V)ᴴ * Z).trace := by rw [← hE.map_conjTranspose, hE.trace_mul]
  exact congrArg Complex.re h

/-- Let `V` be the image of `P W` under an orthogonal projection. If `P` reduces the norm of `V` by the factor `b` and the norm of
`W` by the factor `c`, then `‖V‖ ≤ b c ‖W‖`. -/
theorem oneGate_norm_le {P : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hP : Rqc.IsCondExp P) {V W : Matrix ι ι ℂ} {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : hsN V = Rqc.hsRe V (P W)) (h1 : hsNorm (P V) ≤ b * hsNorm V)
    (h2 : hsNorm (P W) ≤ c * hsNorm W) : hsNorm V ≤ b * c * hsNorm W := by
  have e1 : ((P V)ᴴ * P W).trace = (Vᴴ * P W).trace := by
    rw [← hP.map_conjTranspose, hP.trace_mul, hP.idem]
  have e : hsN V = ((P V)ᴴ * P W).trace.re := h.trans (congrArg Complex.re e1.symm)
  have cs : hsN V ≤ hsNorm (P V) * hsNorm (P W) := e.le.trans ((le_abs_self _).trans (abs_re_trace_le _ _))
  have h4 := mul_le_mul h1 h2 (hsNorm_nonneg _) (mul_nonneg hb (hsNorm_nonneg V))
  have h5 := hsNorm_sq V
  have h3 : hsNorm V * hsNorm V ≤ hsNorm V * (b * c * hsNorm W) := by
    calc hsNorm V * hsNorm V = hsN V := by rw [← h5, sq]
      _ ≤ b * hsNorm V * (c * hsNorm W) := cs.trans h4
      _ = hsNorm V * (b * c * hsNorm W) := by ring
  rcases (hsNorm_nonneg V).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (mul_nonneg hb hc) (hsNorm_nonneg W)
  · exact le_of_mul_le_mul_left h3 h0

end Norms

theorem rateA_sq (q : ℕ) : rateA q ^ 2 = 1 / ((q : ℝ) ^ 2 + 1) := by
  unfold rateA
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

theorem oneGate_hsNorm_le_of_oneSite (hq : 2 ≤ q) {e : Edge n} {i j : Fin n} (he : e.1 = (i, j) ∨ e.1 = (j, i))
    {X : MatR} (hi : depol {i} X = 0) (hj : depol {j} X = X) :
    hsNorm (gateCE t 0 α e X) ≤ rateA q * hsNorm X := by
  have h := hsN_gateCE_le_of_oneSite hq he hi hj
  rw [← rateA_sq] at h
  show Real.sqrt (hsN (gateCE t 0 α e X)) ≤ rateA q * hsNorm X
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (rateA_pos q).le (hsNorm_nonneg X), ?_⟩
  rw [mul_pow, hsNorm_sq]
  exact h

/-! ## The four parts at a pair of sites -/

/-- The part that is traceless on `i` and the identity on `j`. -/
def oneGatePartOne (i j : Fin n) : MatR →ₗ[ℂ] MatR :=
  (depol {j} : MatR →ₗ[ℂ] MatR) - (depol {i} : MatR →ₗ[ℂ] MatR) ∘ₗ (depol {j} : MatR →ₗ[ℂ] MatR)

/-- The part that is traceless on `i` and on `j`. -/
def oneGatePartTwo (i j : Fin n) : MatR →ₗ[ℂ] MatR :=
  (LinearMap.id : MatR →ₗ[ℂ] MatR) - (depol {j} : MatR →ₗ[ℂ] MatR) -
    ((depol {i} : MatR →ₗ[ℂ] MatR) - (depol {j} : MatR →ₗ[ℂ] MatR) ∘ₗ (depol {i} : MatR →ₗ[ℂ] MatR))

omit [Fintype α] [DecidableEq α] in
theorem oneGatePartOne_apply (i j : Fin n) (Z : MatR) :
    oneGatePartOne i j Z = depol {j} Z - depol {i} (depol {j} Z) := rfl

omit [Fintype α] [DecidableEq α] in
theorem oneGatePartTwo_apply (i j : Fin n) (Z : MatR) :
    oneGatePartTwo i j Z = Z - depol {j} Z - (depol {i} Z - depol {j} (depol {i} Z)) := rfl

omit [Fintype α] [DecidableEq α] in
theorem oneGate_depol_comm (hq : 1 ≤ q) (V W : Finset (Fin n)) (X : MatR) :
    depol V (depol W X) = depol W (depol V X) := by
  rw [depol_depol hq V W X, depol_depol hq W V X, Finset.union_comm]

theorem oneGatePartOne_fst (hq : 1 ≤ q) (i j : Fin n) (Z : MatR) : depol {i} (oneGatePartOne i j Z) = 0 := by
  have hi := isCondExp_depol (q := q) (t := t) (α := α) hq ({i} : Finset (Fin n))
  rw [oneGatePartOne_apply, map_sub, hi.idem, sub_self]

theorem oneGatePartOne_snd (hq : 1 ≤ q) (i j : Fin n) (Z : MatR) :
    depol {j} (oneGatePartOne i j Z) = oneGatePartOne i j Z := by
  have hj := isCondExp_depol (q := q) (t := t) (α := α) hq ({j} : Finset (Fin n))
  have h : depol {j} (depol {i} (depol {j} Z)) = depol {i} (depol {j} Z) := by
    rw [oneGate_depol_comm hq {j} {i} (depol {j} Z), hj.idem]
  rw [oneGatePartOne_apply, map_sub, h, hj.idem]

theorem oneGatePartTwo_fst (hq : 1 ≤ q) (i j : Fin n) (Z : MatR) : depol {i} (oneGatePartTwo i j Z) = 0 := by
  have hi := isCondExp_depol (q := q) (t := t) (α := α) hq ({i} : Finset (Fin n))
  rw [oneGatePartTwo_apply, oneGate_depol_comm hq {j} {i} Z]
  simp only [map_sub, hi.idem, sub_self]

theorem oneGatePartTwo_snd (hq : 1 ≤ q) (i j : Fin n) (Z : MatR) : depol {j} (oneGatePartTwo i j Z) = 0 := by
  have hj := isCondExp_depol (q := q) (t := t) (α := α) hq ({j} : Finset (Fin n))
  rw [oneGatePartTwo_apply]
  simp only [map_sub, hj.idem, sub_self]

theorem oneGatePartOne_zero (hq : 1 ≤ q) (i j : Fin n) (Z : MatR) :
    oneGatePartOne i j (depol {i} (depol {j} Z)) = 0 := by
  have hi := isCondExp_depol (q := q) (t := t) (α := α) hq ({i} : Finset (Fin n))
  have hj := isCondExp_depol (q := q) (t := t) (α := α) hq ({j} : Finset (Fin n))
  have h : depol {j} (depol {i} (depol {j} Z)) = depol {i} (depol {j} Z) := by
    rw [oneGate_depol_comm hq {j} {i} (depol {j} Z), hj.idem]
  rw [oneGatePartOne_apply, h, hi.idem, sub_self]

theorem oneGatePartTwo_zero (hq : 1 ≤ q) (i j : Fin n) (Z : MatR) :
    oneGatePartTwo i j (depol {i} (depol {j} Z)) = 0 := by
  have hi := isCondExp_depol (q := q) (t := t) (α := α) hq ({i} : Finset (Fin n))
  have hj := isCondExp_depol (q := q) (t := t) (α := α) hq ({j} : Finset (Fin n))
  have h : depol {j} (depol {i} (depol {j} Z)) = depol {i} (depol {j} Z) := by
    rw [oneGate_depol_comm hq {j} {i} (depol {j} Z), hj.idem]
  rw [oneGatePartTwo_apply, hi.idem, h]
  simp only [sub_self]

/-- `oneGatePartOne` is an orthogonal projection. -/
theorem oneGatePartOne_pairing (hq : 1 ≤ q) (i j : Fin n) (Z : MatR) :
    hsN (oneGatePartOne i j Z) = Rqc.hsRe (oneGatePartOne i j Z) Z := by
  have hi := isCondExp_depol (q := q) (t := t) (α := α) hq ({i} : Finset (Fin n))
  have hj := isCondExp_depol (q := q) (t := t) (α := α) hq ({j} : Finset (Fin n))
  have key : ∀ V : MatR, depol {i} V = 0 → depol {j} V = V →
      Rqc.hsRe V (oneGatePartOne i j Z) = Rqc.hsRe V Z := by
    intro V hVi hVj
    rw [oneGatePartOne_apply, Rqc.hsRe_sub_right, oneGate_hsRe_condExp hj V Z,
      oneGate_hsRe_condExp hi V (depol {j} Z), hVi, hVj, oneGate_hsRe_zero, sub_zero]
  exact key _ (oneGatePartOne_fst hq i j Z) (oneGatePartOne_snd hq i j Z)

/-- `oneGatePartTwo` is an orthogonal projection. -/
theorem oneGatePartTwo_pairing (hq : 1 ≤ q) (i j : Fin n) (Z : MatR) :
    hsN (oneGatePartTwo i j Z) = Rqc.hsRe (oneGatePartTwo i j Z) Z := by
  have hi := isCondExp_depol (q := q) (t := t) (α := α) hq ({i} : Finset (Fin n))
  have hj := isCondExp_depol (q := q) (t := t) (α := α) hq ({j} : Finset (Fin n))
  have key : ∀ V : MatR, depol {i} V = 0 → depol {j} V = 0 →
      Rqc.hsRe V (oneGatePartTwo i j Z) = Rqc.hsRe V Z := by
    intro V hVi hVj
    rw [oneGatePartTwo_apply, Rqc.hsRe_sub_right, Rqc.hsRe_sub_right, Rqc.hsRe_sub_right, oneGate_hsRe_condExp hj V Z,
      oneGate_hsRe_condExp hi V Z, oneGate_hsRe_condExp hj V (depol {i} Z), hVi, hVj]
    simp only [oneGate_hsRe_zero, sub_zero]
  exact key _ (oneGatePartTwo_fst hq i j Z) (oneGatePartTwo_snd hq i j Z)

/-- The gate and then the projection to the operators on the site `i`. -/
theorem oneGatePartOne_gateCE_le (hq : 2 ≤ q) {e : Edge n} {i j : Fin n} (he : e.1 = (i, j) ∨ e.1 = (j, i)) {W : MatR}
    {c : ℝ} (hc : 0 ≤ c) (h : hsNorm (gateCE t 0 α e W) ≤ c * hsNorm W) :
    hsNorm (oneGatePartOne i j (gateCE t 0 α e W)) ≤ rateA q * c * hsNorm W := by
  have hq1 : 1 ≤ q := by omega
  exact oneGate_norm_le (isCondExp_gateCE (q := q) t 0 α e) (rateA_pos q).le hc (oneGatePartOne_pairing hq1 i j _)
    (oneGate_hsNorm_le_of_oneSite hq he (oneGatePartOne_fst hq1 i j _) (oneGatePartOne_snd hq1 i j _)) h

theorem oneGate_hsNorm_gateCE_le (e : Edge n) (W : MatR) : hsNorm (gateCE t 0 α e W) ≤ 1 * hsNorm W := by
  rw [one_mul]
  exact hsNorm_le_of_hsN_le (hsN_map_le (isCondExp_gateCE (q := q) t 0 α e) W)

/-- The gate and then the projection to the operators on both sites. -/
theorem oneGatePartTwo_gateCE_le (hq : 1 ≤ q) {e : Edge n} (i j : Fin n) {W : MatR} {c : ℝ} (hc : 0 ≤ c)
    (h : hsNorm (gateCE t 0 α e W) ≤ c * hsNorm W) :
    hsNorm (oneGatePartTwo i j (gateCE t 0 α e W)) ≤ c * hsNorm W := by
  have h1 := oneGate_norm_le (isCondExp_gateCE (q := q) t 0 α e) zero_le_one hc (oneGatePartTwo_pairing hq i j _)
    (oneGate_hsNorm_gateCE_le e _) h
  rwa [one_mul] at h1

/-- **The four parts of the input.** The part that is the identity on both sites is fixed by the gate, and `E` vanishes on it. -/
theorem oneGate_split_le (hq : 1 ≤ q) {e : Edge n} {i j : Fin n} (he : e.1 = (i, j) ∨ e.1 = (j, i)) (E : MatR →ₗ[ℂ] MatR)
    (hE : ∀ Z, E (depol {i} (depol {j} Z)) = 0) (Y : MatR) :
    hsNorm (E (gateCE t 0 α e Y)) ≤ hsNorm (E (gateCE t 0 α e (oneGatePartOne i j Y))) +
      hsNorm (E (gateCE t 0 α e (oneGatePartOne j i Y))) + hsNorm (E (gateCE t 0 α e (oneGatePartTwo i j Y))) := by
  have m1 : e.1.1 ∈ ({i} ∪ {j} : Finset (Fin n)) := by
    rcases he with he | he <;> simp [he]
  have m2 : e.1.2 ∈ ({i} ∪ {j} : Finset (Fin n)) := by
    rcases he with he | he <;> simp [he]
  have hz : gateCE t 0 α e (depol {i} (depol {j} Y)) = depol {i} (depol {j} Y) := by
    rw [depol_depol hq {i} {j} Y]
    exact gateCE_depol_of_mem hq m1 m2 Y
  have hY : depol {i} (depol {j} Y) + oneGatePartOne i j Y + oneGatePartOne j i Y + oneGatePartTwo i j Y = Y := by
    rw [oneGatePartOne_apply, oneGatePartOne_apply, oneGatePartTwo_apply]
    abel
  have e1 : E (gateCE t 0 α e Y) = E (gateCE t 0 α e (oneGatePartOne i j Y)) +
      E (gateCE t 0 α e (oneGatePartOne j i Y)) + E (gateCE t 0 α e (oneGatePartTwo i j Y)) := by
    have h := congrArg (fun U => E (gateCE t 0 α e U)) hY
    simp only [map_add] at h
    rw [hz, hE, zero_add] at h
    exact h.symm
  rw [e1]
  exact (hsNorm_add_le _ _).trans (add_le_add (hsNorm_add_le _ _) le_rfl)

/-! ## Components on the sites away from the gate -/

/-- The part that is traceless on the sites of `C` and the identity on the sites of `F`. -/
def oneGateComp (C F : Finset (Fin n)) : MatR →ₗ[ℂ] MatR :=
  ∑ S ∈ C.powerset, ((-1 : ℂ) ^ S.card) • depol (F ∪ S)

omit [Fintype α] [DecidableEq α] in
theorem oneGateComp_apply (C F : Finset (Fin n)) (X : MatR) :
    oneGateComp C F X = ∑ S ∈ C.powerset, ((-1 : ℂ) ^ S.card) • depol (F ∪ S) X := by
  simp only [oneGateComp, LinearMap.sum_apply, LinearMap.smul_apply]

omit [Fintype α] [DecidableEq α] in
theorem oneGate_siteComp_eq (B : Finset (Fin n)) (X : MatR) : siteComp B X = oneGateComp B Bᶜ X := rfl

omit [Fintype α] [DecidableEq α] in
theorem oneGateComp_insert {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (F : Finset (Fin n)) (X : MatR) :
    oneGateComp (insert i C) F X = oneGateComp C F X - oneGateComp C (insert i F) X := by
  rw [oneGateComp_apply (insert i C) F X, oneGateComp_apply C F X, oneGateComp_apply C (insert i F) X,
    Finset.sum_powerset_insert hi, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun S hS => ?_)
  have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
  rw [Finset.card_insert_of_notMem hiS, pow_succ, mul_neg_one, neg_smul, Finset.union_insert, Finset.insert_union]

omit [Fintype α] [DecidableEq α] in
theorem oneGate_depol_comp (hq : 1 ≤ q) (i : Fin n) (C F : Finset (Fin n)) (X : MatR) :
    depol {i} (oneGateComp C F X) = oneGateComp C (insert i F) X := by
  rw [oneGateComp_apply C F X, oneGateComp_apply C (insert i F) X, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : ({i} : Finset (Fin n)) ∪ (F ∪ S) = insert i F ∪ S := by
    rw [Finset.insert_eq, Finset.union_assoc]
  rw [map_smul, depol_depol hq, h]

theorem oneGateComp_gateCE {e : Edge n} {i j : Fin n} (he : e.1 = (i, j) ∨ e.1 = (j, i)) {C F : Finset (Fin n)}
    (hiC : i ∉ C) (hjC : j ∉ C) (hiF : i ∉ F) (hjF : j ∉ F) (X : MatR) :
    oneGateComp C F (gateCE t 0 α e X) = gateCE t 0 α e (oneGateComp C F X) := by
  rw [oneGateComp_apply C F (gateCE t 0 α e X), oneGateComp_apply C F X, map_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := Finset.mem_powerset.1 hS
  have gi : i ∉ F ∪ S := fun h => (Finset.mem_union.1 h).elim hiF fun h => hiC (hS' h)
  have gj : j ∉ F ∪ S := fun h => (Finset.mem_union.1 h).elim hjF fun h => hjC (hS' h)
  have g : e.1.1 ∉ F ∪ S ∧ e.1.2 ∉ F ∪ S := by
    rcases he with he | he
    · rw [he]
      exact ⟨gi, gj⟩
    · rw [he]
      exact ⟨gj, gi⟩
  rw [map_smul, depol_gateCE_of_disjoint g.1 g.2 X]

omit [Fintype α] [DecidableEq α] in
/-- The component on `C ∪ {i}`. -/
theorem oneGate_siteComp_one (hq : 1 ≤ q) {i j : Fin n} (hij : i ≠ j) {C F B : Finset (Fin n)} (hiC : i ∉ C) (hjC : j ∉ C)
    (hF : ∀ x, x ∈ F ↔ x ≠ i ∧ x ≠ j ∧ x ∉ C) (hB : B = insert i C) (X : MatR) :
    siteComp B X = oneGatePartOne i j (oneGateComp C F X) := by
  have e1 : (insert i C)ᶜ = insert j F := by
    ext x
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_insert, hF x, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : x = j
      · exact Or.inl h
      · exact Or.inr ⟨h1, h, h2⟩
    · rintro (h | h)
      · rw [h]
        exact ⟨hij.symm, hjC⟩
      · exact ⟨h.1, h.2.2⟩
  rw [oneGate_siteComp_eq, hB, e1, oneGateComp_insert hiC, oneGatePartOne_apply, oneGate_depol_comp hq j C F X,
    oneGate_depol_comp hq i C (insert j F) X]

omit [Fintype α] [DecidableEq α] in
/-- The component on `C ∪ {i, j}`. -/
theorem oneGate_siteComp_two (hq : 1 ≤ q) {i j : Fin n} (hij : i ≠ j) {C F B : Finset (Fin n)} (hiC : i ∉ C) (hjC : j ∉ C)
    (hF : ∀ x, x ∈ F ↔ x ≠ i ∧ x ≠ j ∧ x ∉ C) (hB : ∀ x, x ∈ B ↔ x = i ∨ x = j ∨ x ∈ C) (X : MatR) :
    siteComp B X = oneGatePartTwo i j (oneGateComp C F X) := by
  have e0 : B = insert i (insert j C) := by
    ext x
    rw [hB x, Finset.mem_insert, Finset.mem_insert]
  have e1 : (insert i (insert j C))ᶜ = F := by
    ext x
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_insert, hF x, not_or, not_or]
  have hi' : i ∉ insert j C := fun h => (Finset.mem_insert.1 h).elim hij hiC
  rw [oneGate_siteComp_eq, e0, e1, oneGateComp_insert hi' F X, oneGateComp_insert hjC F X,
    oneGateComp_insert hjC (insert i F) X, oneGatePartTwo_apply, oneGate_depol_comp hq j C F X,
    oneGate_depol_comp hq i C F X, oneGate_depol_comp hq j C (insert i F) X]

/-- **One gate, one of its sites in `B`.** -/
theorem hsNorm_siteComp_gateCE_le_of_one (hq : 2 ≤ q) {e : Edge n} {i j : Fin n} (he : e.1 = (i, j) ∨ e.1 = (j, i))
    {B : Finset (Fin n)} (hi : i ∈ B) (hj : j ∉ B) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsNorm (siteComp B (gateCE t 0 α e X)) ≤
      rateA q ^ 2 * (hsNorm (siteComp B X) + hsNorm (siteComp (insert j (B.erase i)) X)) +
        rateA q * hsNorm (siteComp (insert j B) X) := by
  have hq1 : 1 ≤ q := by omega
  have ha := (rateA_pos q).le
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n), C = B.erase i := ⟨_, rfl⟩
  have hiC : i ∉ C := by
    rw [hC]
    exact fun h => (Finset.mem_erase.1 h).1 rfl
  have hjC : j ∉ C := by
    rw [hC]
    exact fun h => hj (Finset.mem_of_mem_erase h)
  have hB : B = insert i C := by
    rw [hC, Finset.insert_erase hi]
  obtain ⟨F, hFdef⟩ : ∃ F : Finset (Fin n), F = (insert i (insert j C))ᶜ := ⟨_, rfl⟩
  have hF : ∀ x, x ∈ F ↔ x ≠ i ∧ x ≠ j ∧ x ∉ C := by
    intro x
    rw [hFdef, Finset.mem_compl, Finset.mem_insert, Finset.mem_insert, not_or, not_or]
  have hF' : ∀ x, x ∈ F ↔ x ≠ j ∧ x ≠ i ∧ x ∉ C := fun x => (hF x).trans
    ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  have hBj : ∀ x, x ∈ insert j B ↔ x = i ∨ x = j ∨ x ∈ C := by
    intro x
    rw [hB, Finset.mem_insert, Finset.mem_insert]
    exact or_left_comm
  have hcomm := oneGateComp_gateCE (q := q) (t := t) (α := α) he hiC hjC (fun h => ((hF i).1 h).1 rfl)
    (fun h => ((hF j).1 h).2.1 rfl) X
  obtain ⟨Y, hY⟩ : ∃ Y : MatR, Y = oneGateComp C F X := ⟨_, rfl⟩
  have e0 : siteComp B (gateCE t 0 α e X) = oneGatePartOne i j (gateCE t 0 α e Y) := by
    rw [oneGate_siteComp_one hq1 hij hiC hjC hF hB, hcomm, hY]
  have e1 : siteComp B X = oneGatePartOne i j Y := by
    rw [oneGate_siteComp_one hq1 hij hiC hjC hF hB, hY]
  have e2 : siteComp (insert j C) X = oneGatePartOne j i Y := by
    rw [oneGate_siteComp_one hq1 hij.symm hjC hiC hF' rfl, hY]
  have e3 : siteComp (insert j B) X = oneGatePartTwo i j Y := by
    rw [oneGate_siteComp_two hq1 hij hiC hjC hF hBj, hY]
  rw [← hC, e0, e1, e2, e3]
  have b0 := oneGate_split_le hq1 he (oneGatePartOne i j) (oneGatePartOne_zero hq1 i j) Y
  have b1 := oneGatePartOne_gateCE_le hq he ha (oneGate_hsNorm_le_of_oneSite hq he (oneGatePartOne_fst hq1 i j Y)
    (oneGatePartOne_snd hq1 i j Y))
  have b2 := oneGatePartOne_gateCE_le hq he ha (oneGate_hsNorm_le_of_oneSite hq he.symm (oneGatePartOne_fst hq1 j i Y)
    (oneGatePartOne_snd hq1 j i Y))
  have b3 := oneGatePartOne_gateCE_le hq he zero_le_one (oneGate_hsNorm_gateCE_le e (oneGatePartTwo i j Y))
  rw [mul_one] at b3
  rw [← sq] at b1 b2
  linarith only [b0, b1, b2, b3]

/-- **One gate, both of its sites in `B`.** -/
theorem hsNorm_siteComp_gateCE_le_of_two (hq : 2 ≤ q) {e : Edge n} {i j : Fin n} (he : e.1 = (i, j) ∨ e.1 = (j, i))
    {B : Finset (Fin n)} (hi : i ∈ B) (hj : j ∈ B) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsNorm (siteComp B (gateCE t 0 α e X)) ≤
      rateA q * (hsNorm (siteComp (B.erase i) X) + hsNorm (siteComp (B.erase j) X)) + hsNorm (siteComp B X) := by
  have hq1 : 1 ≤ q := by omega
  have ha := (rateA_pos q).le
  have hij : i ≠ j := by
    have h : e.1.1 ≠ e.1.2 := e.2
    rcases he with he | he
    · rw [he] at h
      exact h
    · rw [he] at h
      exact h.symm
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n), C = (B.erase i).erase j := ⟨_, rfl⟩
  have hCm : ∀ x, x ∈ C ↔ x ≠ j ∧ x ≠ i ∧ x ∈ B := by
    intro x
    rw [hC, Finset.mem_erase, Finset.mem_erase]
  have hiC : i ∉ C := fun h => ((hCm i).1 h).2.1 rfl
  have hjC : j ∉ C := fun h => ((hCm j).1 h).1 rfl
  have hB : ∀ x, x ∈ B ↔ x = i ∨ x = j ∨ x ∈ C := by
    intro x
    rw [hCm x]
    constructor
    · intro h
      by_cases h1 : x = i
      · exact Or.inl h1
      by_cases h2 : x = j
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨h2, h1, h⟩)
    · rintro (h | h | h)
      · rw [h]
        exact hi
      · rw [h]
        exact hj
      · exact h.2.2
  have hBi : B.erase i = insert j C := by
    ext x
    rw [Finset.mem_erase, Finset.mem_insert, hCm x]
    constructor
    · intro h
      by_cases h2 : x = j
      · exact Or.inl h2
      · exact Or.inr ⟨h2, h.1, h.2⟩
    · rintro (h | h)
      · rw [h]
        exact ⟨hij.symm, hj⟩
      · exact h.2
  have hBj : B.erase j = insert i C := by
    ext x
    rw [Finset.mem_erase, Finset.mem_insert, hCm x]
    constructor
    · intro h
      by_cases h1 : x = i
      · exact Or.inl h1
      · exact Or.inr ⟨h.1, h1, h.2⟩
    · rintro (h | h)
      · rw [h]
        exact ⟨hij, hi⟩
      · exact ⟨h.1, h.2.2⟩
  obtain ⟨F, hFdef⟩ : ∃ F : Finset (Fin n), F = (insert i (insert j C))ᶜ := ⟨_, rfl⟩
  have hF : ∀ x, x ∈ F ↔ x ≠ i ∧ x ≠ j ∧ x ∉ C := by
    intro x
    rw [hFdef, Finset.mem_compl, Finset.mem_insert, Finset.mem_insert, not_or, not_or]
  have hF' : ∀ x, x ∈ F ↔ x ≠ j ∧ x ≠ i ∧ x ∉ C := fun x => (hF x).trans
    ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  have hcomm := oneGateComp_gateCE (q := q) (t := t) (α := α) he hiC hjC (fun h => ((hF i).1 h).1 rfl)
    (fun h => ((hF j).1 h).2.1 rfl) X
  obtain ⟨Y, hY⟩ : ∃ Y : MatR, Y = oneGateComp C F X := ⟨_, rfl⟩
  have e0 : siteComp B (gateCE t 0 α e X) = oneGatePartTwo i j (gateCE t 0 α e Y) := by
    rw [oneGate_siteComp_two hq1 hij hiC hjC hF hB, hcomm, hY]
  have e1 : siteComp (B.erase i) X = oneGatePartOne j i Y := by
    rw [oneGate_siteComp_one hq1 hij.symm hjC hiC hF' hBi, hY]
  have e2 : siteComp (B.erase j) X = oneGatePartOne i j Y := by
    rw [oneGate_siteComp_one hq1 hij hiC hjC hF hBj, hY]
  have e3 : siteComp B X = oneGatePartTwo i j Y := by
    rw [oneGate_siteComp_two hq1 hij hiC hjC hF hB, hY]
  rw [e0, e1, e2, e3]
  have b0 := oneGate_split_le hq1 he (oneGatePartTwo i j) (oneGatePartTwo_zero hq1 i j) Y
  have b1 := oneGatePartTwo_gateCE_le hq1 i j ha (oneGate_hsNorm_le_of_oneSite hq he (oneGatePartOne_fst hq1 i j Y)
    (oneGatePartOne_snd hq1 i j Y))
  have b2 := oneGatePartTwo_gateCE_le hq1 i j ha (oneGate_hsNorm_le_of_oneSite hq he.symm (oneGatePartOne_fst hq1 j i Y)
    (oneGatePartOne_snd hq1 j i Y))
  have b3 := oneGatePartTwo_gateCE_le hq1 i j zero_le_one (oneGate_hsNorm_gateCE_le e (oneGatePartTwo i j Y))
  rw [one_mul] at b3
  linarith only [b0, b1, b2, b3]

/-- **One gate away from `B`.** -/
theorem hsNorm_siteComp_gateCE_le_of_disjoint (hq : 1 ≤ q) {e : Edge n} {B : Finset (Fin n)} (h₁ : e.1.1 ∉ B)
    (h₂ : e.1.2 ∉ B) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsNorm (siteComp B (gateCE t 0 α e X)) ≤ hsNorm (siteComp B X) := by
  have h : siteComp B (gateCE t 0 α e X) = siteComp B X := by
    rw [oneGate_siteComp_eq B (gateCE t 0 α e X), oneGate_siteComp_eq B X, oneGateComp_apply B Bᶜ (gateCE t 0 α e X),
      oneGateComp_apply B Bᶜ X]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [depol_gateCE_of_mem hq (Finset.mem_union_left S (Finset.mem_compl.2 h₁))
      (Finset.mem_union_left S (Finset.mem_compl.2 h₂)) X]
  exact (congrArg hsNorm h).le

/-! ## The gates of a matching -/

section Count

open Finset

/-- The number of gates of `l` with exactly one site in `B`. -/
def oneCount (B : Finset (Fin n)) (l : List (Edge n)) : ℕ :=
  l.countP fun e => decide ((e.1.1 ∈ B ∧ e.1.2 ∉ B) ∨ (e.1.2 ∈ B ∧ e.1.1 ∉ B))

/-- The number of gates of `l` with both sites in `B`. -/
def twoCount (B : Finset (Fin n)) (l : List (Edge n)) : ℕ :=
  l.countP fun e => decide (e.1.1 ∈ B ∧ e.1.2 ∈ B)

theorem oneCount_cons_of_pos {B : Finset (Fin n)} {e : Edge n} (l : List (Edge n))
    (h : (e.1.1 ∈ B ∧ e.1.2 ∉ B) ∨ (e.1.2 ∈ B ∧ e.1.1 ∉ B)) : oneCount B (e :: l) = oneCount B l + 1 := by
  unfold oneCount
  exact List.countP_cons_of_pos (decide_eq_true h)

theorem oneCount_cons_of_neg {B : Finset (Fin n)} {e : Edge n} (l : List (Edge n))
    (h : ¬ ((e.1.1 ∈ B ∧ e.1.2 ∉ B) ∨ (e.1.2 ∈ B ∧ e.1.1 ∉ B))) : oneCount B (e :: l) = oneCount B l := by
  unfold oneCount
  exact List.countP_cons_of_neg fun h' => h (of_decide_eq_true h')

theorem twoCount_cons_of_pos {B : Finset (Fin n)} {e : Edge n} (l : List (Edge n)) (h : e.1.1 ∈ B ∧ e.1.2 ∈ B) :
    twoCount B (e :: l) = twoCount B l + 1 := by
  unfold twoCount
  exact List.countP_cons_of_pos (decide_eq_true h)

theorem twoCount_cons_of_neg {B : Finset (Fin n)} {e : Edge n} (l : List (Edge n)) (h : ¬ (e.1.1 ∈ B ∧ e.1.2 ∈ B)) :
    twoCount B (e :: l) = twoCount B l := by
  unfold twoCount
  exact List.countP_cons_of_neg fun h' => h (of_decide_eq_true h')

/-- The gates of `l` do not see a change of `B` on the sites of a gate that shares no site with them. -/
theorem oneCount_congr {e : Edge n} {l : List (Edge n)} (hl : ∀ f ∈ l, ¬ Touches e f) {B B' : Finset (Fin n)}
    (h : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ B' ↔ x ∈ B)) : oneCount B' l = oneCount B l := by
  unfold oneCount
  refine List.countP_congr fun f hf => ?_
  have h1 := h f.1.1 (fun k => hl f hf (Or.inl k.symm)) (fun k => hl f hf (Or.inr (Or.inr (Or.inl k.symm))))
  have h2 := h f.1.2 (fun k => hl f hf (Or.inr (Or.inl k.symm))) (fun k => hl f hf (Or.inr (Or.inr (Or.inr k.symm))))
  simp only [decide_eq_true_eq, h1, h2]

theorem twoCount_congr {e : Edge n} {l : List (Edge n)} (hl : ∀ f ∈ l, ¬ Touches e f) {B B' : Finset (Fin n)}
    (h : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ B' ↔ x ∈ B)) : twoCount B' l = twoCount B l := by
  unfold twoCount
  refine List.countP_congr fun f hf => ?_
  have h1 := h f.1.1 (fun k => hl f hf (Or.inl k.symm)) (fun k => hl f hf (Or.inr (Or.inr (Or.inl k.symm))))
  have h2 := h f.1.2 (fun k => hl f hf (Or.inr (Or.inl k.symm))) (fun k => hl f hf (Or.inr (Or.inr (Or.inr k.symm))))
  simp only [decide_eq_true_eq, h1, h2]

theorem countP_matchLayer (σ : Equiv.Perm (Fin n)) (p : Fin n → Fin n → Prop) [∀ a b, Decidable (p a b)] :
    (matchLayer σ).countP (fun e => decide (p e.1.1 e.1.2)) =
      (univ.filter fun i : Fin (n / 2) => p (ptA σ i) (ptB σ i)).card := by
  unfold matchLayer
  rw [countP_eq_sum_ite, card_filter, Fin.sum_univ_def, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, decide_eq_true_eq]
  rfl

theorem twoCount_matchLayer (B : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    twoCount B (matchLayer σ) = insideCount B σ :=
  countP_matchLayer σ fun a b => a ∈ B ∧ b ∈ B

/-- Every site of `B` lies in exactly one pair. -/
theorem oneCount_add_insideCount (hn : Even n) (B : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    oneCount B (matchLayer σ) + 2 * insideCount B σ = B.card := by
  have h1 : oneCount B (matchLayer σ) = (univ.filter fun i : Fin (n / 2) =>
      (ptA σ i ∈ B ∧ ptB σ i ∉ B) ∨ (ptB σ i ∈ B ∧ ptA σ i ∉ B)).card :=
    countP_matchLayer σ fun a b => (a ∈ B ∧ b ∉ B) ∨ (b ∈ B ∧ a ∉ B)
  have h2 : (oneCount B (matchLayer σ) : ℝ) + 2 * (insideCount B σ : ℝ) = B.card := by
    rw [card_eq_sum_pairs hn B σ, h1]
    unfold insideCount
    rw [← Finset.sum_boole, ← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases ha : ptA σ i ∈ B <;> by_cases hb : ptB σ i ∈ B <;> (simp [ha, hb]; try norm_num)
  exact_mod_cast h2

end Count

/-- Algebra for a gate with one site in `B`. -/
theorem oneGate_alg_one (a o p v w y ρ θ : ℝ) (s k m : ℕ) (ho : o = 2 * a ^ 2 * y + a * y ^ 2)
    (hv : v = 2 * a ^ 2 + a) :
    a ^ 2 * ((o ^ s * p ^ k * y ^ (m + 1) + ρ * (v ^ s * w ^ k)) * θ +
        (o ^ s * p ^ k * y ^ (m + 1) + ρ * (v ^ s * w ^ k)) * θ) +
      a * ((o ^ s * p ^ k * y ^ (m + 2) + ρ * (v ^ s * w ^ k)) * θ) =
      (o ^ (s + 1) * p ^ k * y ^ m + ρ * (v ^ (s + 1) * w ^ k)) * θ := by
  linear_combination (-(o ^ s * p ^ k * y ^ m * θ)) * ho - (ρ * v ^ s * w ^ k * θ) * hv

/-- Algebra for a gate with both sites in `B`. -/
theorem oneGate_alg_two (a o p v w y ρ θ : ℝ) (s k m : ℕ) (hp : p = 2 * a * y + y ^ 2) (hw : w = 1 + 2 * a) :
    a * ((o ^ s * p ^ k * y ^ (m + 1) + ρ * (v ^ s * w ^ k)) * θ +
        (o ^ s * p ^ k * y ^ (m + 1) + ρ * (v ^ s * w ^ k)) * θ) +
      (o ^ s * p ^ k * y ^ (m + 2) + ρ * (v ^ s * w ^ k)) * θ =
      (o ^ s * p ^ (k + 1) * y ^ m + ρ * (v ^ s * w ^ (k + 1))) * θ := by
  linear_combination (-(o ^ s * p ^ k * y ^ m * θ)) * hp - (ρ * v ^ s * w ^ k * θ) * hw

/-- **A list of gates on different sites.** `m` is the number of sites of `B` that no gate touches. -/
theorem hsNorm_siteComp_chanList_le (hq : 2 ≤ q) (X : MatR) {y ρ θ : ℝ} (l : List (Edge n)) :
    (l.Pairwise fun e f => ¬ Touches e f) → ∀ (B : Finset (Fin n)) (m : ℕ),
      B.card = m + oneCount B l + 2 * twoCount B l →
      (∀ B' : Finset (Fin n), B'.card ≤ B.card + oneCount B l → hsNorm (siteComp B' X) ≤ (y ^ B'.card + ρ) * θ) →
      hsNorm (siteComp B (chanList t 0 α l X)) ≤
        (oneW q y ^ oneCount B l * twoW q y ^ twoCount B l * y ^ m +
          ρ * ((rateU q + rateA q) ^ oneCount B l * (1 + 2 * rateA q) ^ twoCount B l)) * θ := by
  induction l with
  | nil =>
    intro _ B m hm h
    have h1 : oneCount B ([] : List (Edge n)) = 0 := rfl
    have h2 : twoCount B ([] : List (Edge n)) = 0 := rfl
    have h3 := h B (Nat.le_add_right _ _)
    rw [h1, h2] at hm
    have hm' : B.card = m := by omega
    rw [h1, h2, chanList_nil]
    simp only [pow_zero, one_mul, mul_one]
    rw [← hm']
    exact h3
  | cons e l ih =>
    intro hl B m hm h
    rw [List.pairwise_cons] at hl
    have hP : chanList t 0 α (e :: l) X = gateCE t 0 α e (chanList t 0 α l X) :=
      (chanList_cons t 0 α e l X).trans (gateCE_comm_chanList t 0 α hl.1 X)
    rw [hP]
    have ha := (rateA_pos q).le
    -- the bound for the sets that agree with `B` away from the gate
    have key : ∀ (B'' : Finset (Fin n)) (m' : ℕ), (∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ B'' ↔ x ∈ B)) →
        B''.card = m' + oneCount B l + 2 * twoCount B l →
        B''.card + oneCount B l ≤ B.card + oneCount B (e :: l) →
        hsNorm (siteComp B'' (chanList t 0 α l X)) ≤
          (oneW q y ^ oneCount B l * twoW q y ^ twoCount B l * y ^ m' +
            ρ * ((rateU q + rateA q) ^ oneCount B l * (1 + 2 * rateA q) ^ twoCount B l)) * θ := by
      intro B'' m' hag hc hle
      have c1 := oneCount_congr hl.1 hag
      have c2 := twoCount_congr hl.1 hag
      have k := ih hl.2 B'' m' (by rw [c1, c2]; exact hc) (fun B' hB' => h B' (by rw [c1] at hB'; exact hB'.trans hle))
      rw [c1, c2] at k
      exact k
    have one : ∀ i j : Fin n, (e.1 = (i, j) ∨ e.1 = (j, i)) → i ∈ B → j ∉ B →
        (∀ x, x ≠ e.1.1 → x ≠ e.1.2 → x ≠ i ∧ x ≠ j) → oneCount B (e :: l) = oneCount B l + 1 →
        twoCount B (e :: l) = twoCount B l →
        hsNorm (siteComp B (gateCE t 0 α e (chanList t 0 α l X))) ≤
          (oneW q y ^ oneCount B (e :: l) * twoW q y ^ twoCount B (e :: l) * y ^ m +
            ρ * ((rateU q + rateA q) ^ oneCount B (e :: l) * (1 + 2 * rateA q) ^ twoCount B (e :: l))) * θ := by
      intro i j he hi hj hx d1 d2
      have hj' : j ∉ B.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have n1 := Finset.card_erase_add_one hi
      have n2 := Finset.card_insert_of_notMem hj'
      have n3 := Finset.card_insert_of_notMem hj
      have k1 := key B (m + 1) (fun x _ _ => Iff.rfl) (by omega) (by omega)
      have k2 := key (insert j (B.erase i)) (m + 1) (fun x h1 h2 => by
        have h3 := hx x h1 h2
        rw [Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun h => (h.resolve_left h3.2).2, fun h => Or.inr ⟨h3.1, h⟩⟩) (by omega) (by omega)
      have k3 := key (insert j B) (m + 2) (fun x h1 h2 => by
        have h3 := hx x h1 h2
        rw [Finset.mem_insert]
        exact ⟨fun h => h.resolve_left h3.2, Or.inr⟩) (by omega) (by omega)
      have g := hsNorm_siteComp_gateCE_le_of_one hq he hi hj (chanList t 0 α l X)
      refine g.trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add k1 k2) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left k3 ha)).trans_eq ?_)
      rw [d1, d2]
      refine oneGate_alg_one (rateA q) (oneW q y) (twoW q y) (rateU q + rateA q) (1 + 2 * rateA q) y ρ θ _ _ m ?_ ?_
      · show rateU q * y + rateA q * y ^ 2 = 2 * rateA q ^ 2 * y + rateA q * y ^ 2
        rw [two_mul_rateA_sq]
      · rw [two_mul_rateA_sq]
    by_cases h1 : e.1.1 ∈ B <;> by_cases h2 : e.1.2 ∈ B
    · have d1 : oneCount B (e :: l) = oneCount B l := oneCount_cons_of_neg l fun h =>
        h.elim (fun h => h.2 h2) fun h => h.2 h1
      have d2 : twoCount B (e :: l) = twoCount B l + 1 := twoCount_cons_of_pos l ⟨h1, h2⟩
      have n1 := Finset.card_erase_add_one h1
      have n2 := Finset.card_erase_add_one h2
      have k1 := key (B.erase e.1.1) (m + 1) (fun x h3 _ => by
        rw [Finset.mem_erase]
        exact ⟨fun h => h.2, fun h => ⟨h3, h⟩⟩) (by omega) (by omega)
      have k2 := key (B.erase e.1.2) (m + 1) (fun x _ h3 => by
        rw [Finset.mem_erase]
        exact ⟨fun h => h.2, fun h => ⟨h3, h⟩⟩) (by omega) (by omega)
      have k3 := key B (m + 2) (fun x _ _ => Iff.rfl) (by omega) (by omega)
      have g := hsNorm_siteComp_gateCE_le_of_two hq (e := e) (i := e.1.1) (j := e.1.2) (Or.inl rfl) h1 h2 (chanList t 0 α l X)
      refine g.trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add k1 k2) ha) k3).trans_eq ?_)
      rw [d1, d2]
      exact oneGate_alg_two (rateA q) (oneW q y) (twoW q y) (rateU q + rateA q) (1 + 2 * rateA q) y ρ θ _ _ m rfl rfl
    · exact one e.1.1 e.1.2 (Or.inl rfl) h1 h2 (fun x h3 h4 => ⟨h3, h4⟩)
        (oneCount_cons_of_pos l (Or.inl ⟨h1, h2⟩))
        (twoCount_cons_of_neg l fun h => h2 h.2)
    · exact one e.1.2 e.1.1 (Or.inr rfl) h2 h1 (fun x h3 h4 => ⟨h4, h3⟩)
        (oneCount_cons_of_pos l (Or.inr ⟨h2, h1⟩))
        (twoCount_cons_of_neg l fun h => h1 h.1)
    · have d1 : oneCount B (e :: l) = oneCount B l := oneCount_cons_of_neg l fun h =>
        h.elim (fun h => h1 h.1) fun h => h2 h.1
      have d2 : twoCount B (e :: l) = twoCount B l := twoCount_cons_of_neg l fun h => h1 h.1
      have k := key B m (fun x _ _ => Iff.rfl) (by omega) (by omega)
      rw [d1, d2]
      exact (hsNorm_siteComp_gateCE_le_of_disjoint (by omega) h1 h2 _).trans k

/-- **One matching.** -/
theorem compNorm_matchLayer_le (hq : 2 ≤ q) (hn : Even n) (π : Equiv.Perm (Fin t)) (σ : Equiv.Perm (Fin n))
    (B : Finset (Fin n)) {y ρ θ : ℝ} (_hy : 0 ≤ y) (_hρ : 0 ≤ ρ) (_hθ : 0 ≤ θ)
    {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (h : ∀ B' : Finset (Fin n), B'.card ≤ 2 * B.card → compNorm π B' Z ≤ (y ^ B'.card + ρ) * θ) :
    compNorm π B (chanList t 0 α (matchLayer σ) Z) ≤
      (oneW q y ^ (B.card - 2 * insideCount B σ) * twoW q y ^ insideCount B σ +
        ρ * ((rateU q + rateA q) ^ (B.card - 2 * insideCount B σ) * (1 + 2 * rateA q) ^ insideCount B σ)) * θ := by
  have hc := oneCount_add_insideCount hn B σ
  have hc1 : oneCount B (matchLayer σ) = B.card - 2 * insideCount B σ := by omega
  have k := hsNorm_siteComp_chanList_le hq (permR n q α π * Z) (y := y) (ρ := ρ) (θ := θ) (matchLayer σ)
    (pairwise_matchLayer σ) B 0 (by rw [twoCount_matchLayer]; omega) (fun B' hB' => h B' (by omega))
  rw [twoCount_matchLayer, hc1, pow_zero, mul_one, chanList_permR_mul] at k
  exact k

/-- **The averaged layer.** -/
theorem compNorm_layerAvg_le (hq : 2 ≤ q) (hn : Even n) (π : Equiv.Perm (Fin t)) (B : Finset (Fin n)) {y ρ θ : ℝ}
    (hy : 0 ≤ y) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (h : ∀ B' : Finset (Fin n), B'.card ≤ 2 * B.card → compNorm π B' Z ≤ (y ^ B'.card + ρ) * θ) :
    compNorm π B (layerAvg t 0 α Z) ≤
      StrongKDesign.permAvg n (fun σ => oneW q y ^ (B.card - 2 * insideCount B σ) * twoW q y ^ insideCount B σ +
        ρ * ((rateU q + rateA q) ^ (B.card - 2 * insideCount B σ) * (1 + 2 * rateA q) ^ insideCount B σ)) * θ := by
  have hf : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have e0 : ((n.factorial : ℂ))⁻¹ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  have e1 : siteComp B (permR n q α π * layerAvg t 0 α Z) = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ σ : Equiv.Perm (Fin n), siteComp B (permR n q α π * chanList t 0 α (matchLayer σ) Z) := by
    unfold layerAvg
    rw [e0, Matrix.mul_smul, Matrix.mul_sum, map_smul, map_sum]
  have e2 : compNorm π B (layerAvg t 0 α Z) = (n.factorial : ℝ)⁻¹ *
      hsNorm (∑ σ : Equiv.Perm (Fin n), siteComp B (permR n q α π * chanList t 0 α (matchLayer σ) Z)) :=
    (congrArg hsNorm e1).trans (oneGate_hsNorm_smul hf _)
  rw [e2]
  unfold StrongKDesign.permAvg
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((oneGate_hsNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)) hf
  exact compNorm_matchLayer_le hq hn π σ B hy hρ hθ h

end StrongKDesign.MatchWeak

end
