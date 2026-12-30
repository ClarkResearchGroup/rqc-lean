import Designs.Weak.Relative.HigherMoments.ChainGap.WindowBound
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.QubitTwirls
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.QubitWeight
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.Schedules

/-!
# Two copies control `k` copies, for every random circuit

Proofs of `GapOfTwoCopies` and `GapOfTwoCopiesQubit` (`Statement.lean`). Let `Φ` be the average over a random circuit on
`k` copies, or on two copies, and let `E` be the global twirl. If `‖Φ Z‖ ≤ δ ‖Z‖` for all `Z` on two copies with
`E Z = 0`, then `‖Φ X‖² ≤ δ^θ ‖X‖²` for all `X` on `k` copies with `E X = 0`. Here `θ = 1` for `q ≥ 3` and for `k ≤ 3`,
and `θ = 21/25` for qubits and every `k`, so `‖Φ X‖ ≤ δ^0.42 ‖X‖`.

## Proof

Let `η = q/(q² + 1)`. For a set `A` of sites let `K(A) = ‖E_A X‖²`, where `E_A` is the twirl over `A`, and let `u(A)`
be the pairing of `Z` with the swap of the two copies outside `A`.

1. *One gate, two copies.* A gate `{x, y}` with `x ∈ A` and `y ∉ A` replaces `u(A)` by
   `η (u(A ∪ {y}) + u(A \ {x}))`. This is an equality.
2. *One gate, `k` copies.* The same gate replaces `K(A)` by at most `(1 - b) K(A ∪ {y}) + b K(A \ {x})`, where `b` is a
   bound for `‖P_{x,y} E_A - E_(A ∪ {y})‖²` (`RegionProj.norm_sq_gate_le`). For `q ≥ 3` and for `k ≤ 3` one can take
   `b = [1][a - 1] / ([2][a])` with `a = |A|` and `[a] = q^a - q^(-a)`. Then `1 - b = [1][a + 1] / ([2][a])`, and
   `[1]/[2] = η`. So `[|A|] K(A)` follows the rule of step 1 with `≤` in place of `=`.
3. *The invariant* (`DominatedBy`). It has three bounds.
   * `K(A) ≤ c φ(|A|) u(A)^θ` for every nonempty `A`. In the case of step 2, `φ(a) = 1/[a]` and `θ = 1`.
   * `‖E_{x,z} E_{x,y} X‖² ≤ c φ(2) (η (u({x, y, z}) + u({z})))^θ` for all different `x, y, z`. The left side is
     `K({x, z})` after the gate `{x, y}`, and the bracket is `u({x, z})` after this gate.
   * `‖X - E_x X‖² ≤ c u({x})^θ` for every site `x`. A gate at `x` makes the left side zero, and any other gate does not
     change the right side.

   A gate keeps the first two bounds if `φ` is a weight in the sense of `PurityWeight` (`Weight.lean`). The left sides
   are convex in `X`, and the right sides are concave and increasing functions of numbers that are linear in `Z`. So an
   average over random lists of gates keeps the bounds too.
4. *The start.* For `Z` take the state `|0…0⟩⟨0…0|` on both copies minus its Haar average. Then `u(A) > 0` unless `A` is
   empty or contains all sites, so the bounds hold for every `X` with `E X = 0` and some `c`.
5. *The end.* `‖X‖² = K({x}) + ‖X - E_x X‖²` for any site `x`. So the pairing `u({x})` bounds the norm. After `m` uses
   of `Ψ = Φ† Φ` on both sides it is at most `C δ^(2m)`. Hence `‖Ψ^m X‖² ≤ C' δ^(2mθ)`, and the constant disappears
   (`hsN_schedCE_le_of_pow`): `‖Φ X‖² ≤ δ^θ ‖X‖²`.

Why the bound for two gates is part of the invariant: for `q ≥ 3` and for `k ≤ 3` it follows from the first bound. For
qubits and `k ≥ 4` the number `b` for a set of two sites is `1/4`, larger than the value `4/25` for two copies. So one
gate at a set of two sites can increase `K` more than on two copies, and the first bound for these sets does not follow
from the one before the gate, unless `θ` is small (`θ = 2/3`). One gate later the difference is small: brickwork on four
qubits satisfies `‖E_{x,z} E_{x,y} E_{z,w} - E_{x,y,z,w}‖² ≤ 8/25` for every number of copies
(`norm_sq_regionOp_brickwork_le`). The bound for two gates uses this, and it gives the exponent `θ = 21/25`
(`purityWeight_qubit`).

## Main results

* `DominatedBy`: the invariant. `DominatedBy.gate`, `DominatedBy.schedCE`: step 3. `exists_dominatedBy`: step 4.
* **`hsN_schedCE_le_of_purityWeight`**: step 5, for `t` copies of the unitary and `t'` copies of its conjugate.
* `purityWeight_regionOp_qubit`: the weight for qubits holds for the twirls.
* **`gapOfTwoCopies : GapOfTwoCopies`**, **`gapOfTwoCopiesQubit : GapOfTwoCopiesQubit`**.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The invariant -/

section Channel

variable {n q : ℕ} {t t' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **`Z` on two copies bounds `X` on `k` copies.** Let `u(A)` be the pairing of `Z` with the swap of the two copies
outside `A`. Then `u(A) ≥ 0`, `‖E_A X‖² ≤ c φ(|A|) u(A)^θ` for every nonempty set `A` of sites,
`‖E_{x,z} E_{x,y} X‖² ≤ c φ(2) (η (u({x, y, z}) + u({z})))^θ` with `η = q/(q² + 1)` for all different sites `x, y, z`,
and `‖X - E_x X‖² ≤ c u({x})^θ` for every site `x`. -/
structure DominatedBy (φ : ℕ → ℝ) (θ c : ℝ) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ)
    (Z : TwoMat n q) : Prop where
  nonneg : ∀ A, 0 ≤ (wallPair Z A).re
  block : ∀ A : Finset (Fin n), A.Nonempty → hsN (regionCE t t' α A X) ≤ c * (φ A.card * (wallPair Z A).re ^ θ)
  pair : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z → hsN (regionCE t t' α {x, z} (regionCE t t' α {x, y} X)) ≤
    c * (φ 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1) * ((wallPair Z {x, y, z}).re + (wallPair Z {z}).re)) ^ θ)
  site : ∀ x, hsN (X - regionCE t t' α {x} X) ≤ c * (wallPair Z {x}).re ^ θ

variable {φ : ℕ → ℝ} {θ c : ℝ}

/-- For a gate with exactly one site in `A`, the sets `A ∪ e` and `A \ e`. -/
theorem union_sdiff_of_isConflict {A : Finset (Fin n)} {e : Edge n} (he : IsConflict A e) :
    ∃ x y, x ∈ A ∧ y ∉ A ∧ ({e.1.1, e.1.2} : Finset (Fin n)) = {x, y} ∧ A ∪ {e.1.1, e.1.2} = insert y A ∧
      A \ {e.1.1, e.1.2} = A.erase x := by
  have key : ∀ x y, x ∈ A → y ∉ A → A ∪ {x, y} = insert y A ∧ A \ {x, y} = A.erase x := fun x y hx hy => by
    constructor
    · rw [Finset.union_comm, Finset.insert_union, Finset.singleton_union,
        Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hx)]
    · rw [Finset.sdiff_insert, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hy]
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, _, h1, h2, rfl, key _ _ h1 h2⟩
  · refine ⟨_, _, h2, h1, Finset.pair_comm _ _, ?_⟩
    rw [Finset.pair_comm]
    exact key _ _ h2 h1

/-- The pairings after a gate, as the function `gateValue` of those before it. -/
theorem re_wallPair_gateCE (hq : 2 ≤ q) (Z : TwoMat n q) (e : Edge n) (A : Finset (Fin n)) :
    (wallPair (gateCE 2 0 Unit e Z) A).re =
      gateValue ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) e.1.1 e.1.2 (fun B => (wallPair Z B).re) A := by
  unfold gateValue
  split_ifs with h
  · rw [wallPair_gateCE_of_isConflict hq h, Complex.re_ofReal_mul, Complex.add_re]
  · rw [wallPair_gateCE_of_not_isConflict h]

theorem norm_sq_regionOp_regionOp (A B : Finset (Fin n)) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    ‖regionOp t t' α A (regionOp t t' α B (Rqc.vecE X))‖ ^ 2 = hsN (regionCE t t' α A (regionCE t t' α B X)) := by
  rw [regionOp_vecE, norm_sq_regionOp]

theorem DominatedBy.blockValueBound {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} {Z : TwoMat n q}
    (h : DominatedBy φ θ c X Z) :
    BlockValueBound (regionOp t t' α) θ φ c (Rqc.vecE X) fun A => (wallPair Z A).re := fun A hA => by
  rw [norm_sq_regionOp]
  exact h.block A hA

theorem DominatedBy.pairBound {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} {Z : TwoMat n q}
    (h : DominatedBy φ θ c X Z) :
    PairBound (regionOp t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ c (Rqc.vecE X) fun A => (wallPair Z A).re :=
  fun x y z hxy hxz hyz => by
    rw [norm_sq_regionOp_regionOp]
    exact h.pair x y z hxy hxz hyz

/-- **A gate keeps the bound.** -/
theorem DominatedBy.gate (hq : 2 ≤ q) (hc : 0 ≤ c)
    (w : PurityWeight (regionOp (n := n) (q := q) t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} {Z : TwoMat n q} (h : DominatedBy φ θ c X Z) (e : Edge n) :
    DominatedBy φ θ c (gateCE t t' α e X) (gateCE 2 0 Unit e Z) := by
  have hre : ∀ {A : Finset (Fin n)}, IsConflict A e → (wallPair (gateCE 2 0 Unit e Z) A).re =
      (q : ℝ) / ((q : ℝ) ^ 2 + 1) *
        ((wallPair Z (A ∪ {e.1.1, e.1.2})).re + (wallPair Z (A \ {e.1.1, e.1.2})).re) := fun he => by
    rw [wallPair_gateCE_of_isConflict hq he, Complex.re_ofReal_mul, Complex.add_re]
  refine ⟨re_wallPair_gateCE_nonneg hq h.nonneg e, fun A hA => ?_, fun x y z hxy hxz hyz => ?_, fun x => ?_⟩
  · by_cases he : IsConflict A e
    · obtain ⟨x, y, hx, hy, e1, e2, e3⟩ := union_sdiff_of_isConflict he
      rw [hre he, e2, e3, gateCE_eq_regionCE_pair, e1, ← norm_sq_regionOp, ← regionOp_vecE]
      exact w.norm_sq_gate_le (regionProj_regionOp (n := n) (q := q) t t' α hq) hc h.nonneg h.blockValueBound
        h.pairBound hx hy
    · rw [wallPair_gateCE_of_not_isConflict he]
      exact (hsN_regionCE_gateCE_le he X).trans (h.block A hA)
  · have h1 := w.pair c (Rqc.vecE X) _ hc h.nonneg h.blockValueBound h.pairBound _ _ e.2 x y z hxy hxz hyz
    rwa [regionOp_vecE, norm_sq_regionOp_regionOp, ← gateCE_eq_regionCE_pair, ← re_wallPair_gateCE hq,
      ← re_wallPair_gateCE hq] at h1
  · by_cases hx : x ∈ ({e.1.1, e.1.2} : Finset (Fin n))
    · rw [gateCE_eq_regionCE_pair, siteTw_regionCE_subset_fix α t t' (Finset.singleton_subset_iff.2 hx), sub_self]
      exact (le_of_eq (by simp [hsN])).trans
        (mul_nonneg hc (Real.rpow_nonneg (re_wallPair_gateCE_nonneg hq h.nonneg e _) θ))
    · have he : ¬ IsConflict {x} e := by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rintro (⟨h1, -⟩ | ⟨-, h1⟩)
        · exact hx.1 (Finset.mem_singleton.1 h1).symm
        · exact hx.2 (Finset.mem_singleton.1 h1).symm
      have hd : Disjoint ({x} : Finset (Fin n)) {e.1.1, e.1.2} := Finset.disjoint_singleton_left.2 hx
      have hcomm := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) t t' α hd) X
      simp only [LinearMap.comp_apply] at hcomm
      rw [wallPair_gateCE_of_not_isConflict he, gateCE_eq_regionCE_pair, hcomm, ← map_sub]
      exact (hsN_map_le (isCondExp_regionCE t t' α _) _).trans (h.site x)

/-- A list of gates keeps the bound. -/
theorem DominatedBy.chanList (hq : 2 ≤ q) (hc : 0 ≤ c)
    (w : PurityWeight (regionOp (n := n) (q := q) t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ) (l : List (Edge n))
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} {Z : TwoMat n q} (h : DominatedBy φ θ c X Z) :
    DominatedBy φ θ c (StrongKDesign.chanList t t' α l X) (StrongKDesign.chanList 2 0 Unit l Z) := by
  induction l generalizing X Z with
  | nil => exact h
  | cons e l ih => exact ih (h.gate hq hc w e)

/-- A bound of a squared norm by a concave power passes to the average over a random list. -/
theorem hsN_map_schedCE_le {S : RandomSchedule n} (L : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {K : ℝ} (hK : 0 ≤ K) {u : S.Ω → ℝ}
    (hu : ∀ ω, 0 ≤ u ω) {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ}
    (h : ∀ ω, hsN (L (chanList t t' α (S.sched ω) X)) ≤ K * u ω ^ θ) :
    hsN (L (schedCE t t' α S X)) ≤ K * (∑ ω, S.prob ω * u ω) ^ θ := by
  have h1 : ∑ ω, S.prob ω * u ω ^ θ ≤ (∑ ω, S.prob ω * u ω) ^ θ := by
    have h2 := (Real.concaveOn_rpow hθ0 hθ1).le_map_sum (t := Finset.univ) (w := S.prob) (p := u)
      (fun ω _ => S.prob_nonneg ω) S.sum_prob (fun ω _ => Set.mem_Ici.2 (hu ω))
    simpa only [smul_eq_mul] using h2
  rw [schedCE_apply, map_sum]
  simp only [map_smul]
  refine (hsN_sum_smul_le S.prob_nonneg S.sum_prob _).trans ?_
  calc ∑ ω, S.prob ω * hsN (L (chanList t t' α (S.sched ω) X))
      ≤ ∑ ω, S.prob ω * (K * u ω ^ θ) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (S.prob_nonneg ω)
    _ = K * ∑ ω, S.prob ω * u ω ^ θ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK

/-- **The average over a random list of gates keeps the bound.** -/
theorem DominatedBy.schedCE (hq : 2 ≤ q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 0 ≤ c)
    (w : PurityWeight (regionOp (n := n) (q := q) t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ) (S : RandomSchedule n)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} {Z : TwoMat n q} (h : DominatedBy φ θ c X Z) :
    DominatedBy φ θ c (StrongKDesign.schedCE t t' α S X) (StrongKDesign.schedCE 2 0 Unit S Z) := by
  have hl := fun ω => h.chanList hq hc w (S.sched ω)
  refine ⟨re_wallPair_schedCE_nonneg hq S h.nonneg, fun A hA => ?_, fun x y z hxy hxz hyz => ?_, fun x => ?_⟩
  · rw [re_wallPair_schedCE, ← mul_assoc]
    refine hsN_map_schedCE_le (regionCE t t' α A) hθ0 hθ1 (mul_nonneg hc (w.pos _ (Finset.card_pos.2 hA)).le)
      (fun ω => (hl ω).nonneg A) fun ω => ?_
    rw [mul_assoc]
    exact (hl ω).block A hA
  · have hη : 0 ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
    have h1 := hsN_map_schedCE_le (regionCE t t' α {x, z} ∘ₗ regionCE t t' α {x, y}) hθ0 hθ1
      (mul_nonneg hc (w.pos 2 one_le_two).le) (X := X)
      (fun ω => mul_nonneg hη (add_nonneg ((hl ω).nonneg {x, y, z}) ((hl ω).nonneg {z}))) fun ω => by
        rw [LinearMap.comp_apply, mul_assoc]
        exact (hl ω).pair x y z hxy hxz hyz
    rw [LinearMap.comp_apply, mul_assoc] at h1
    refine h1.trans_eq ?_
    rw [re_wallPair_schedCE, re_wallPair_schedCE, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg (fun u : ℝ => c * (φ 2 * u ^ θ)) (Finset.sum_congr rfl fun ω _ => ?_)
    ring
  · rw [re_wallPair_schedCE]
    have h1 := hsN_map_schedCE_le (LinearMap.id - regionCE t t' α {x}) hθ0 hθ1 hc (fun ω => (hl ω).nonneg {x})
      (X := X) fun ω => by
        rw [LinearMap.sub_apply, LinearMap.id_apply]
        exact (hl ω).site x
    rwa [LinearMap.sub_apply, LinearMap.id_apply] at h1

/-- `Ψ^m` on both sides keeps the bound. -/
theorem DominatedBy.schedSq_pow (hq : 2 ≤ q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 0 ≤ c)
    (w : PurityWeight (regionOp (n := n) (q := q) t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ) (S : RandomSchedule n)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} {Z : TwoMat n q} (h : DominatedBy φ θ c X Z) (m : ℕ) :
    DominatedBy φ θ c ((schedSq t t' α S ^ m) X) ((schedSq 2 0 Unit S ^ m) Z) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [schedSq_pow_succ, schedSq_pow_succ]
    exact (ih.schedCE hq hθ0 hθ1 hc w S).schedCE hq hθ0 hθ1 hc w (reversedSchedule S)

/-- **The start.** A matrix on two copies whose pairings are positive, except those with the identity and the global
swap, bounds every `X` with `E X = 0`. -/
theorem exists_dominatedBy (hq : 2 ≤ q) (hn : 2 ≤ n) (hφ : ∀ a, 1 ≤ a → 0 < φ a) {Z : TwoMat n q}
    (h0 : ∀ A, 0 ≤ (wallPair Z A).re) (h1 : ∀ A, ¬ Absorbed A → 0 < (wallPair Z A).re)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    ∃ c, 0 ≤ c ∧ DominatedBy φ θ c X Z := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsing : ∀ x : Fin n, 0 < (wallPair Z {x}).re := fun x => h1 {x} (by
    rintro (h | h)
    · exact Finset.singleton_ne_empty x h
    · have h2 := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
      omega)
  obtain ⟨c₁, h₁⟩ := (Set.finite_range fun A : Finset (Fin n) =>
    hsN X / (φ A.card * (wallPair Z A).re ^ θ)).bddAbove
  obtain ⟨c₂, h₂⟩ := (Set.finite_range fun x : Fin n => hsN X / (wallPair Z {x}).re ^ θ).bddAbove
  obtain ⟨c₃, h₃⟩ := (Set.finite_range fun p : Fin n × Fin n × Fin n => hsN X / (φ 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1) *
    ((wallPair Z {p.1, p.2.1, p.2.2}).re + (wallPair Z {p.2.2}).re)) ^ θ)).bddAbove
  have hc : 0 ≤ max 0 (max c₁ (max c₂ c₃)) := le_max_left _ _
  have hc1 : c₁ ≤ max 0 (max c₁ (max c₂ c₃)) := (le_max_left _ _).trans (le_max_right _ _)
  have hc2 : c₂ ≤ max 0 (max c₁ (max c₂ c₃)) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc3 : c₃ ≤ max 0 (max c₁ (max c₂ c₃)) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max 0 (max c₁ (max c₂ c₃)), hc, h0, fun A hA => ?_, fun x y z _ _ _ => ?_, fun x => ?_⟩
  · by_cases hu : A = Finset.univ
    · rw [hu, ← haarCE_eq_regionCE_univ, hX]
      refine (le_of_eq (by simp [hsN])).trans (mul_nonneg hc (mul_nonneg (hφ _ ?_).le (Real.rpow_nonneg (h0 _) _)))
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    · have hpos := mul_pos (hφ _ (Finset.card_pos.2 hA)) (Real.rpow_pos_of_pos (h1 A (by
          rintro (h | h)
          · exact hA.ne_empty h
          · exact hu h)) θ)
      refine (hsN_map_le (isCondExp_regionCE t t' α A) X).trans ((div_le_iff₀ hpos).1 ?_)
      exact (h₁ ⟨A, rfl⟩).trans hc1
  · have hpos : 0 < φ 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1) * ((wallPair Z {x, y, z}).re + (wallPair Z {z}).re)) ^ θ :=
      mul_pos (hφ 2 one_le_two) (Real.rpow_pos_of_pos
        (mul_pos (by positivity) (add_pos_of_nonneg_of_pos (h0 _) (hsing z))) θ)
    refine ((hsN_map_le (isCondExp_regionCE t t' α {x, z}) _).trans
      (hsN_map_le (isCondExp_regionCE t t' α {x, y}) X)).trans ((div_le_iff₀ hpos).1 ?_)
    exact (h₃ ⟨(x, y, z), rfl⟩).trans hc3
  · refine (hsN_sub_map_le (isCondExp_regionCE t t' α {x}) X).trans
      ((div_le_iff₀ (Real.rpow_pos_of_pos (hsing x) θ)).1 ?_)
    exact (h₂ ⟨x, rfl⟩).trans hc2

/-! ## The comparison -/

/-- **The purities decay with the rate `δ`.** There is a matrix `Z` on two copies whose pairings are positive, except
those with the identity and the global swap, and the pairings of `(Φ†Φ)^m Z` with the swaps outside one site are of
order `δ^(2m)`. -/
def PurityDecay (q : ℕ) (S : RandomSchedule n) (δ : ℝ) : Prop :=
  ∃ Z : TwoMat n q, (∀ A, 0 ≤ (wallPair Z A).re) ∧ (∀ A, ¬ Absorbed A → 0 < (wallPair Z A).re) ∧
    ∃ C, 0 ≤ C ∧ ∀ (m : ℕ) (x : Fin n), (wallPair ((schedSq 2 0 Unit S ^ m) Z) {x}).re ≤ C * δ ^ (2 * m)

/-- A bound for `Φ` on two copies is a rate of decay of the purities: start with the state `|0…0⟩⟨0…0|` on both copies
minus its Haar average. -/
theorem purityDecay_of_hsN (hq : 2 ≤ q) {S : RandomSchedule n} {δ : ℝ} (hδ : 0 ≤ δ)
    (h2 : ∀ Z : TwoMat n q, haarCE 2 0 Unit Z = 0 → hsN (schedCE 2 0 Unit S Z) ≤ δ ^ 2 * hsN Z) :
    PurityDecay q S δ := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, hC, hZ⟩ := exists_wallPair_schedSq_pow_le hδ h2 (haarCE_purityExcess (n := n) (q := q))
  exact ⟨purityExcess n q, wallPair_purityExcess_nonneg hq, fun _ hA => wallPair_purityExcess_pos hq hA, C, hC,
    fun m x => hZ m {x}⟩

/-- **Two copies control every sector.** Let `Φ` be the average over a random circuit, with any distribution of the list
of gates. If the purities decay with the rate `δ`, then `‖Φ X‖² ≤ δ^θ ‖X‖²` for all `X` with `E X = 0`, on
`t` copies of the unitary and `t'` copies of its conjugate, whenever there is a weight with the exponent `θ`. -/
theorem hsN_schedCE_le_of_purityWeight (hq : 2 ≤ q) (hn : 2 ≤ n) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (w : PurityWeight (regionOp (n := n) (q := q) t t' α) ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) θ φ) {S : RandomSchedule n}
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : PurityDecay q S δ)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    hsN (schedCE t t' α S X) ≤ δ ^ θ * hsN X := by
  obtain ⟨Z, hZ0, hZ1, C, hC, hZ⟩ := hd
  obtain ⟨c, hc, hD⟩ := exists_dominatedBy (θ := θ) hq hn w.pos hZ0 hZ1 hX
  let x : Fin n := ⟨0, by omega⟩
  refine hsN_schedCE_le_of_pow t t' α (C := c * (φ 1 + 1) * C ^ θ) (Real.rpow_nonneg hδ θ) S X fun m => ?_
  have hm := hD.schedSq_pow hq hθ0.le hθ1 hc w S m
  have h3 := hm.block {x} (Finset.singleton_nonempty x)
  have h4 := hm.site x
  rw [Finset.card_singleton] at h3
  have h5 : (wallPair ((schedSq 2 0 Unit S ^ m) Z) {x}).re ^ θ ≤ C ^ θ * (δ ^ θ) ^ (2 * m) := by
    refine (Real.rpow_le_rpow (hm.nonneg _) (hZ m x) hθ0.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow hC (pow_nonneg hδ _), ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hδ,
      ← Real.rpow_mul hδ, mul_comm θ]
  have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hc (add_nonneg (w.pos 1 le_rfl).le zero_le_one))
  rw [hsN_pythagoras (isCondExp_regionCE t t' α {x})]
  linarith only [h3, h4, h7]

variable (t t' α)

/-- The value of two copies for the block norm `N(1 | 1 | l)²`, from the three-site bound. -/
theorem blockSq_regionOp_of_threeSiteBound (hq : 2 ≤ q) (h3 : PathGap.ThreeSiteBound q (t + t')) {l : ℕ} (hl : 1 ≤ l) :
    BlockSq (regionOp (n := n) (q := q) t t' α) 1 1 l (cornerSq ((q : ℝ) ^ 2) l) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have ha : (1 : ℝ) < (q : ℝ) ^ 2 := by nlinarith only [hq2]
  have key : BlockSq (regionOp (n := n) (q := q) t t' α) 1 1 1 (PathGap.overlap q ^ 2) :=
    blockSq_one_one_one fun a b d hab had hbd => prodSqLe_regionOp t t' α
      (hsN_regionCE_three_le_of_threeSiteBound t t' α h3 hab had hbd)
  have eo : PathGap.overlap q ^ 2 = (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) ^ 2 := div_pow _ _ _
  have ec : cornerSq ((q : ℝ) ^ 2) 1 = PathGap.overlap q ^ 2 := by rw [eo, cornerSq_one ha]
  have em : middleSq ((q : ℝ) ^ 2) 1 = PathGap.overlap q ^ 2 := by rw [eo, middleSq_one ha]
  exact (blockSq_of_start (regionProj_regionOp t t' α hq) ha le_rfl (ec ▸ key) (em ▸ key) hl).1

variable {t t' α}

/-- **The purities control every sector in which the three-site bound holds**: `‖Φ X‖² ≤ δ ‖X‖²`. -/
theorem hsN_schedCE_le_of_decay (hq : 2 ≤ q) (hn : 2 ≤ n) (h3 : PathGap.ThreeSiteBound q (t + t'))
    {S : RandomSchedule n} {δ : ℝ} (hδ : 0 ≤ δ) (hd : PurityDecay q S δ)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    hsN (schedCE t t' α S X) ≤ δ * hsN X := by
  have h := hsN_schedCE_le_of_purityWeight hq hn one_pos le_rfl
    (purityWeight_of_corner (regionProj_regionOp t t' α hq) hq fun l hl =>
      blockSq_regionOp_of_threeSiteBound (n := n) t t' α hq h3 hl) hδ hd hX
  rwa [Real.rpow_one] at h

variable (t t' α)

/-- For qubits the block norm `N(1 | 1 | 2)²` is at most `4/21`, for every number of copies. -/
theorem blockSq_regionOp_qubit_two : BlockSq (regionOp (n := n) (q := 2) t t' α) 1 1 2 (4 / 21) := by
  intro A B C hAB hAC hBC hA hB hC
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hB
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.1 hC
  simp only [Finset.disjoint_singleton_left, Finset.mem_singleton, Finset.mem_insert, not_or] at hAB hAC hBC
  rw [Finset.union_assoc]
  exact prodSqLe_regionOp t t' α (hsN_regionCE_four_le_qubit t t' α hAB hAC.1 hAC.2 hBC.1 hBC.2 hcd)

/-- **The weight for qubits**: the assumptions of `purityWeight_qubit` hold for the twirls on every number of copies. -/
theorem purityWeight_regionOp_qubit :
    PurityWeight (regionOp (n := n) (q := 2) t t' α) (2 / 5) (21 / 25) qubitWeight :=
  have hB := blockBounds_regionOp_qubit (n := n) t t' α
  purityWeight_qubit (regionProj_regionOp t t' α le_rfl) (hB.corner_half 1 le_rfl) (blockSq_regionOp_qubit_two t t' α)
    (fun l hl => (hB.corner l hl).mono (by norm_num))
    (fun _ _ _ _ hxy hxz hyz hxw hyw hzw => norm_sq_regionOp_brickwork_le t t' α hxy hxz hyz hxw hyw hzw)
    fun _ _ _ hxy hxz hyz => norm_regionOp_exchange t t' α hxy hxz hyz

variable {t t' α}

/-- **The purities control every sector, for qubits**: `‖Φ X‖² ≤ δ^(21/25) ‖X‖²`. -/
theorem hsN_schedCE_le_of_decay_qubit (hn : 2 ≤ n) {S : RandomSchedule n} {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : PurityDecay 2 S δ) {X : Matrix (PReg n 2 t t' × α) (PReg n 2 t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    hsN (schedCE t t' α S X) ≤ δ ^ (21 / 25 : ℝ) * hsN X := by
  refine hsN_schedCE_le_of_purityWeight (φ := qubitWeight) le_rfl hn (by norm_num) (by norm_num) ?_ hδ hd hX
  rw [show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2 + 1) = 2 / 5 by norm_num]
  exact purityWeight_regionOp_qubit t t' α

end Channel

/-! ## The theorems -/

/-- **Two copies control `k` copies, for every random circuit on every graph**: the proof of `GapOfTwoCopies`. -/
theorem gapOfTwoCopies : GapOfTwoCopies := fun q n k _ _ hqk hn hδ h2 _ _ _ X =>
  sqNorm_le_of_hsN_schedCE_le hδ (fun _ hY => hsN_schedCE_le_of_decay (by omega) hn
    (threeSiteBound_of (k := k + 0) hqk) hδ (purityDecay_of_hsN (by omega) hδ (hsN_schedCE_le_of_sqNorm h2)) hY) X

/-- **Two copies control `k` copies, for qubits and every `k`**: the proof of `GapOfTwoCopiesQubit`. -/
theorem gapOfTwoCopiesQubit : GapOfTwoCopiesQubit := fun _ _ _ _ hn hδ h2 _ _ _ X =>
  sqNorm_le_of_hsN_schedCE_le (Real.rpow_nonneg hδ _) (fun _ hY =>
    hsN_schedCE_le_of_decay_qubit hn hδ (purityDecay_of_hsN le_rfl hδ (hsN_schedCE_le_of_sqNorm h2)) hY) X

end StrongKDesign

end
