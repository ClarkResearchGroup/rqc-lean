import Designs.Weak.Relative.HigherMoments.ChainGap.WindowBound
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.FewerCopies
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.Schedules

/-!
# On an open chain `k` copies and two copies have the same norm

Proof of `ChainGapEqTwoCopies` (`Statement.lean`). Let `Φ` be the average over a random circuit whose gates all act on
neighbouring sites of an open chain of `n` sites. If `‖Φ Z‖ ≤ δ ‖Z‖` for all `Z` on two copies with `E Z = 0`, then
`‖Φ X‖ ≤ δ ‖X‖` for all `X` on `k` copies with `E X = 0`.

## Proof

Let `P_i` be the average over a gate on the pair `(i, i + 1)` and `η = q/(q² + 1)`. For `X` on `k` copies let
`d_i(X) = ‖X - P_i X‖`. For `Z` on two copies let `u_i(Z)` be the pairing of `Z` with the swap of the two copies of the
sites to the right of the bond `(i, i + 1)`.

1. *One gate, `k` copies.* `d_j(P_j X) = 0`, `d_i(P_j X) ≤ d_i(X) + η d_j(X)` if `i` and `j` are neighbours, by the
   three-site bound, and `d_i(P_j X) ≤ d_i(X)` for the other `i`.
2. *One gate, two copies.* `P_j` replaces `u_j` by `η (u_{j+1} + u_{j-1})` and changes no other `u_i`. This is the
   transpose of the rule in step 1.
3. *The pairing.* So `Σ_i u_i(Z) d_i(P_j X) ≤ Σ_i u_i(P_j Z) d_i(X)` if all `u_i ≥ 0` (`chainPair_gateCE_le`). It follows
   for a random list of gates, with the reversed lists on the right side (`chainPair_schedCE_le`): the left side is convex
   in `X`, and the right side is linear in `Z`. Hence `Σ_i u_i(Z) d_i(Ψ^m X) ≤ Σ_i u_i(Ψ^m Z) d_i(X)` for `Ψ = Φ† Φ`.
4. *The end.* Take the state `|0…0⟩⟨0…0|` on both copies minus its Haar average for `Z`. Then `u_i(Z) > 0`, and
   `u_i(Ψ^m Z) ≤ C δ^(2m)`. The defects `d_i` vanish together only at the fixed points of `E`, so their sum bounds the
   norm of every `Y` with `E Y = 0` (`exists_norm_le_sum_chainDefect`). Hence `‖Ψ^m X‖ ≤ C' δ^(2m)`, and the constant
   disappears (`hsN_schedCE_le_of_pow`): `‖Φ X‖² ≤ δ² ‖X‖²`.

The converse holds for every random circuit, because a bound for `k` copies is one for fewer copies
(`FewerCopies.lean`).

## Main results

* **`hsN_schedCE_le_of_onChain`**: the comparison, for `t` copies of the unitary and `t'` copies of its conjugate, from
  the three-site bound.
* **`chainGapEqTwoCopies : ChainGapEqTwoCopies`**.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (vecE hsOp hsOp_vecE)

variable {n q : ℕ}

/-! ## Two copies: the pairings along the chain -/

/-- The first `m` sites of the chain. -/
def firstSites (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun j => j.1 < m

theorem mem_firstSites {m : ℕ} {j : Fin n} : j ∈ firstSites n m ↔ j.1 < m := by simp [firstSites]

theorem firstSites_not_absorbed (i : Fin (n - 1)) : ¬ Absorbed (firstSites n (i.1 + 1)) := by
  have hi := i.2
  rintro (h | h)
  · exact absurd (mem_firstSites.2 (Nat.lt_succ_self i.1) : (⟨i.1, by omega⟩ : Fin n) ∈ _)
      (h ▸ Finset.notMem_empty _)
  · exact absurd (mem_firstSites.1 (h ▸ Finset.mem_univ (⟨i.1 + 1, by omega⟩ : Fin n))) (Nat.lt_irrefl _)

/-- The pairing of `Z` with the swap of the two copies of all sites except the first `m`. -/
def leftPair (Z : TwoMat n q) (m : ℕ) : ℝ := (wallPair Z (firstSites n m)).re

/-- A gate on another pair does not change the pairing. -/
theorem leftPair_gateCE_of_ne {i j : Fin (n - 1)} (h : i ≠ j) (Z : TwoMat n q) :
    leftPair (gateCE 2 0 Unit (pathEdge n j) Z) (i.1 + 1) = leftPair Z (i.1 + 1) := by
  unfold leftPair
  rw [wallPair_gateCE_of_not_isConflict]
  have h' : i.1 ≠ j.1 := fun h1 => h (Fin.ext h1)
  rw [IsConflict, mem_firstSites, mem_firstSites]
  simp only [pathEdge]
  omega

/-- A gate on the pair `(j, j + 1)` replaces the pairing at this pair by `η` times the sum of its two neighbours. -/
theorem leftPair_gateCE_self (hq : 2 ≤ q) (j : Fin (n - 1)) (Z : TwoMat n q) :
    leftPair (gateCE 2 0 Unit (pathEdge n j) Z) (j.1 + 1) =
      PathGap.overlap q * (leftPair Z (j.1 + 2) + leftPair Z j.1) := by
  have hc : IsConflict (firstSites n (j.1 + 1)) (pathEdge n j) := by
    rw [IsConflict, mem_firstSites, mem_firstSites]
    simp only [pathEdge]
    omega
  have e1 : firstSites n (j.1 + 1) ∪ {(pathEdge n j).1.1, (pathEdge n j).1.2} = firstSites n (j.1 + 2) := by
    ext x
    rw [Finset.mem_union, mem_firstSites, mem_firstSites, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.ext_iff]
    simp only [pathEdge]
    omega
  have e2 : firstSites n (j.1 + 1) \ {(pathEdge n j).1.1, (pathEdge n j).1.2} = firstSites n j.1 := by
    ext x
    rw [Finset.mem_sdiff, mem_firstSites, mem_firstSites, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.ext_iff]
    simp only [pathEdge]
    omega
  unfold leftPair PathGap.overlap
  rw [wallPair_gateCE_of_isConflict hq hc, Complex.re_ofReal_mul, Complex.add_re, e1, e2]

/-! ## `k` copies: the defects along the chain -/

section Defects

variable (t t' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `d_i(X) = ‖X - P_i X‖`, where `P_i` is the average over a gate on the pair `(i, i + 1)`. -/
def chainDefect (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) (i : Fin (n - 1)) : ℝ :=
  ‖vecE (X - gateCE t t' α (pathEdge n i) X)‖

variable {t t' α}

theorem chainDefect_nonneg (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) (i : Fin (n - 1)) :
    0 ≤ chainDefect t t' α X i := norm_nonneg _

theorem isSymmetricProjection_gateCE (e : Edge n) : (hsOp (gateCE (q := q) t t' α e)).IsSymmetricProjection :=
  (Rqc.isHSProjection_groupTwirl _ _).isSymmetricProjection_hsOp

/-- **The rule for the defects.** A gate on the pair `j` makes `d_j` zero, adds at most `η d_j` to the neighbours, and
does not increase the others. -/
theorem chainDefect_gateCE_le (h3 : PathGap.ThreeSiteBound q (t + t')) (i j : Fin (n - 1))
    (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    chainDefect t t' α (gateCE t t' α (pathEdge n j) X) i ≤ (if i = j then 0 else chainDefect t t' α X i) +
      if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then PathGap.overlap q * chainDefect t t' α X j else 0 := by
  have hη := PathGap.overlap_nonneg q
  -- the bound for the averages over neighbouring pairs, as operators
  have key : ∀ a b : Fin (n - 1), a.1 + 1 = b.1 → ∃ G : EuclideanSpace ℂ ((PReg n q t t' × α) × (PReg n q t t' × α)) →ₗ[ℂ]
      EuclideanSpace ℂ ((PReg n q t t' × α) × (PReg n q t t' × α)), G.IsSymmetricProjection ∧
      (∀ x, hsOp (gateCE t t' α (pathEdge n a)) (G x) = G x) ∧
      (∀ x, hsOp (gateCE t t' α (pathEdge n b)) (G x) = G x) ∧
      ∀ x, ‖hsOp (gateCE t t' α (pathEdge n b)) (hsOp (gateCE t t' α (pathEdge n a)) x) - G x‖ ≤
        PathGap.overlap q * ‖x‖ := by
    intro a b hab
    obtain ⟨G, hG, h1, h2, h4⟩ := exists_regionCE_of_neighbours t t' α h3 a b hab
    refine ⟨hsOp G, hG.isSymmetricProjection_hsOp, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
      obtain ⟨Y, rfl⟩ := vecE.surjective x
    · simp only [hsOp_vecE, h1]
    · simp only [hsOp_vecE, h2]
    · rw [hsOp_vecE, hsOp_vecE, hsOp_vecE, ← map_sub]
      exact (Rqc.norm_vecE_le_iff hη _ _).2 (h4 Y)
  have e : ∀ (a : Fin (n - 1)) (Y : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ),
      chainDefect t t' α Y a = ‖vecE Y - hsOp (gateCE t t' α (pathEdge n a)) (vecE Y)‖ := fun a Y => by
    rw [hsOp_vecE, ← map_sub]
    rfl
  by_cases hij : i = j
  · subst hij
    have h0 : chainDefect t t' α (gateCE t t' α (pathEdge n i) X) i = 0 := by
      rw [chainDefect, (isCondExp_gateCE (q := q) t t' α (pathEdge n i)).idem, sub_self, map_zero, norm_zero]
    rw [h0, ite_eq_left rfl, zero_add]
    split_ifs
    · exact mul_nonneg hη (chainDefect_nonneg X i)
    · exact le_rfl
  rw [ite_eq_right hij, e, e, e, ← hsOp_vecE]
  by_cases h1 : i.1 + 1 = j.1
  · obtain ⟨G, hG, g1, g2, g3⟩ := key i j h1
    rw [ite_eq_left (Or.inl h1)]
    exact Rqc.symProj_norm_sub_apply_le (isSymmetricProjection_gateCE _) (isSymmetricProjection_gateCE _) hG g2 g1 hη
      (Rqc.symProj_norm_swap_sub_le (isSymmetricProjection_gateCE _) (isSymmetricProjection_gateCE _) hG g3) _
  by_cases h2 : j.1 + 1 = i.1
  · obtain ⟨G, hG, g1, g2, g3⟩ := key j i h2
    rw [ite_eq_left (Or.inr h2)]
    exact Rqc.symProj_norm_sub_apply_le (isSymmetricProjection_gateCE _) (isSymmetricProjection_gateCE _) hG g1 g2 hη g3 _
  rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), add_zero]
  refine Rqc.symProj_norm_sub_apply_le_of_comm (isSymmetricProjection_gateCE _)
    (Rqc.hsOp_comm fun Y => gateCE_comm t t' α (fun ht => ?_) Y) _
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  simp only [Touches, pathEdge, Fin.ext_iff] at ht
  omega

/-- The defects of an average are at most the means of the defects. -/
theorem chainDefect_schedCE_le (S : RandomSchedule n) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ)
    (i : Fin (n - 1)) : chainDefect t t' α (schedCE t t' α S X) i ≤
      ∑ ω, S.prob ω * chainDefect t t' α (chanList t t' α (S.sched ω) X) i := by
  have e : schedCE t t' α S X - gateCE t t' α (pathEdge n i) (schedCE t t' α S X) =
      ∑ ω, ((S.prob ω : ℝ) : ℂ) • (chanList t t' α (S.sched ω) X -
        gateCE t t' α (pathEdge n i) (chanList t t' α (S.sched ω) X)) := by
    rw [schedCE_apply, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by rw [map_smul, smul_sub]
  rw [chainDefect, e, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.prob_nonneg ω)]
  exact le_rfl

/-- In finite dimension, linear maps without a common zero in the kernel of `F` bound the norm there, up to a
constant. -/
theorem exists_norm_le_sum_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {N : ℕ} (g : Fin N → V →ₗ[ℂ] V) (F : V →ₗ[ℂ] V) (h : ∀ x, (∀ i, g i x = 0) → F x = 0 → x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, F x = 0 → ‖x‖ ≤ K * ∑ i, ‖g i x‖ := by
  have hker : LinearMap.ker ((LinearMap.pi g).prod F) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact h x (fun i => congrFun (congrArg Prod.fst hx) i) (congrArg Prod.snd hx)
  obtain ⟨K, -, hK⟩ := ((LinearMap.pi g).prod F).exists_antilipschitzWith hker
  refine ⟨K, K.2, fun x hx => ?_⟩
  have h1 := hK.le_mul_dist x 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  have h0 : 0 ≤ ∑ i, ‖g i x‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun i => ?_) ?_
  · exact Finset.single_le_sum (f := fun i => ‖g i x‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  · show ‖F x‖ ≤ _
    rw [hx, norm_zero]
    exact h0

/-- The defects bound the norm of every `Y` with `E Y = 0`, up to a constant. -/
theorem exists_norm_le_sum_chainDefect (hq : 2 ≤ q) (hn : 2 ≤ n) (t t' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ, haarCE t t' α Y = 0 →
      ‖vecE Y‖ ≤ K * ∑ i, chainDefect t t' α Y i := by
  have hg : ∀ (i : Fin (n - 1)) (Y : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ),
      (LinearMap.id - hsOp (gateCE t t' α (pathEdge n i)) : EuclideanSpace ℂ ((PReg n q t t' × α) × (PReg n q t t' × α))
        →ₗ[ℂ] EuclideanSpace ℂ ((PReg n q t t' × α) × (PReg n q t t' × α))) (vecE Y) =
          vecE (Y - gateCE t t' α (pathEdge n i) Y) :=
    fun i Y => by rw [LinearMap.sub_apply, LinearMap.id_apply, hsOp_vecE, map_sub]
  obtain ⟨K, hK, h⟩ := exists_norm_le_sum_of_injective
    (fun i : Fin (n - 1) => LinearMap.id - hsOp (gateCE (q := q) t t' α (pathEdge n i))) (hsOp (haarCE t t' α))
    (fun x hx hx' => by
      obtain ⟨Y, rfl⟩ := vecE.surjective x
      have h1 : ∀ i, gateCE t t' α (pathEdge n i) Y = Y := fun i => by
        have h2 := hx i
        rw [hg] at h2
        exact (sub_eq_zero.1 ((map_eq_zero_iff _ vecE.injective).1 h2)).symm
      rw [hsOp_vecE] at hx'
      have h3 : haarCE t t' α Y = 0 := (map_eq_zero_iff _ vecE.injective).1 hx'
      rw [← (haarCE_eq_self_iff_pathEdge t t' α hq hn Y).2 h1, h3, map_zero])
  refine ⟨K, hK, fun Y hY => ?_⟩
  have h1 := h (vecE Y) (by rw [hsOp_vecE, hY, map_zero])
  simp only [hg] at h1
  exact h1

/-! ## The pairing of the two sides -/

/-- `Σ_i u_i(Z) d_i(X)`. -/
def chainPair (Z : TwoMat n q) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) : ℝ :=
  ∑ i : Fin (n - 1), leftPair Z (i.1 + 1) * chainDefect t t' α X i

/-- A sum with at most one nonzero term. -/
theorem sum_ite_le_of_unique {N : ℕ} {p : Fin N → Prop} [DecidablePred p] (hp : ∀ i j, p i → p j → i = j) {V : ℝ}
    (hV : 0 ≤ V) : ∑ i, (if p i then V else 0) ≤ V := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left hV ?_
  exact_mod_cast Finset.card_le_one.2 fun a ha b hb => hp a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2

/-- **One gate goes from the side of `k` copies to the side of two copies.** -/
theorem chainPair_gateCE_le (hq : 2 ≤ q) (h3 : PathGap.ThreeSiteBound q (t + t')) {Z : TwoMat n q}
    (hZ : ∀ m, 0 ≤ leftPair Z m) (j : Fin (n - 1)) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    chainPair Z (gateCE t t' α (pathEdge n j) X) ≤ chainPair (gateCE 2 0 Unit (pathEdge n j) Z) X := by
  obtain ⟨d, hd⟩ : ∃ d, d = PathGap.overlap q * chainDefect t t' α X j := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact mul_nonneg (PathGap.overlap_nonneg q) (chainDefect_nonneg X j)
  have h1 : ∀ i : Fin (n - 1), leftPair Z (i.1 + 1) * chainDefect t t' α (gateCE t t' α (pathEdge n j) X) i ≤
      (if i = j then 0 else leftPair Z (i.1 + 1) * chainDefect t t' α X i) +
        ((if i.1 + 1 = j.1 then leftPair Z j.1 * d else 0) +
          if j.1 + 1 = i.1 then leftPair Z (j.1 + 2) * d else 0) := fun i => by
    refine (mul_le_mul_of_nonneg_left (chainDefect_gateCE_le h3 i j X) (hZ _)).trans (le_of_eq ?_)
    rw [← hd, mul_add, mul_ite, mul_ite, mul_zero]
    congr 1
    by_cases a : i.1 + 1 = j.1
    · have b : ¬ j.1 + 1 = i.1 := by omega
      rw [ite_eq_left (Or.inl a), ite_eq_left a, ite_eq_right b, add_zero, a]
    · by_cases b : j.1 + 1 = i.1
      · rw [ite_eq_left (Or.inr b), ite_eq_right a, ite_eq_left b, zero_add, ← b]
      · rw [ite_eq_right (not_or.2 ⟨a, b⟩), ite_eq_right a, ite_eq_right b, add_zero]
  have h2 : ∀ i : Fin (n - 1), leftPair (gateCE 2 0 Unit (pathEdge n j) Z) (i.1 + 1) * chainDefect t t' α X i =
      (if i = j then 0 else leftPair Z (i.1 + 1) * chainDefect t t' α X i) +
        if i = j then (leftPair Z (j.1 + 2) + leftPair Z j.1) * d else 0 := fun i => by
    by_cases a : i = j
    · subst a
      rw [ite_eq_left rfl, ite_eq_left rfl, leftPair_gateCE_self hq, hd]
      ring
    · rw [ite_eq_right a, ite_eq_right a, leftPair_gateCE_of_ne a, add_zero]
  unfold chainPair
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h4 := sum_ite_le_of_unique (N := n - 1) (p := fun i => i.1 + 1 = j.1) (fun a b ha hb => Fin.ext (by omega))
    (mul_nonneg (hZ j.1) hd0)
  have h5 := sum_ite_le_of_unique (N := n - 1) (p := fun i => j.1 + 1 = i.1) (fun a b ha hb => Fin.ext (by omega))
    (mul_nonneg (hZ (j.1 + 2)) hd0)
  linarith only [h4, h5]

/-- A list of gates on the chain goes to the other side as the reversed list. -/
theorem chainPair_chanList_le (hq : 2 ≤ q) (h3 : PathGap.ThreeSiteBound q (t + t')) {Z : TwoMat n q}
    (hZ : ∀ A, 0 ≤ (wallPair Z A).re) {l : List (Edge n)} (hl : OnChain l)
    (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    chainPair Z (chanList t t' α l X) ≤ chainPair (chanList 2 0 Unit l.reverse Z) X := by
  induction l generalizing X with
  | nil => exact le_rfl
  | cons e l ih =>
    obtain ⟨j, hj⟩ := exists_pathEdge_of_onChain (hl e List.mem_cons_self)
    rw [chanList_cons, List.reverse_cons, chanList_append, chanList_cons, chanList_nil,
      gateCE_eq_of_edgeSym_eq t t' α hj, gateCE_eq_of_edgeSym_eq 2 0 Unit hj]
    exact (ih (fun f hf => hl f (List.mem_cons_of_mem e hf)) _).trans
      (chainPair_gateCE_le hq h3 (fun m => re_wallPair_chanList_nonneg hq _ hZ _) j X)

/-- **The average over a random list of gates goes to the other side as its adjoint.** -/
theorem chainPair_schedCE_le (hq : 2 ≤ q) (h3 : PathGap.ThreeSiteBound q (t + t')) {Z : TwoMat n q}
    (hZ : ∀ A, 0 ≤ (wallPair Z A).re) {S : RandomSchedule n} (hS : ∀ ω, OnChain (S.sched ω))
    (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    chainPair Z (schedCE t t' α S X) ≤ chainPair (schedCE 2 0 Unit (reversedSchedule S) Z) X := by
  calc chainPair Z (schedCE t t' α S X)
      ≤ ∑ i : Fin (n - 1), leftPair Z (i.1 + 1) *
          ∑ ω, S.prob ω * chainDefect t t' α (chanList t t' α (S.sched ω) X) i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (chainDefect_schedCE_le S X i) (hZ _)
    _ = ∑ ω, S.prob ω * chainPair Z (chanList t t' α (S.sched ω) X) := by
        simp only [chainPair, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ ω, S.prob ω * chainPair (chanList 2 0 Unit (S.sched ω).reverse Z) X :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (chainPair_chanList_le hq h3 hZ (hS ω) X)
          (S.prob_nonneg ω)
    _ = chainPair (schedCE 2 0 Unit (reversedSchedule S) Z) X := by
        have h : ∀ i : Fin (n - 1), leftPair (schedCE 2 0 Unit (reversedSchedule S) Z) (i.1 + 1) =
            ∑ ω, S.prob ω * leftPair (chanList 2 0 Unit (S.sched ω).reverse Z) (i.1 + 1) := fun i =>
          re_wallPair_schedCE (reversedSchedule S) Z _
        simp only [chainPair, h, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by ring

/-- `Ψ^m` goes to the other side. -/
theorem chainPair_schedSq_pow_le (hq : 2 ≤ q) (h3 : PathGap.ThreeSiteBound q (t + t')) {S : RandomSchedule n}
    (hS : ∀ ω, OnChain (S.sched ω)) (m : ℕ) {Z : TwoMat n q} (hZ : ∀ A, 0 ≤ (wallPair Z A).re)
    (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    chainPair Z ((schedSq t t' α S ^ m) X) ≤ chainPair ((schedSq 2 0 Unit S ^ m) Z) X := by
  have hS' : ∀ ω, OnChain ((reversedSchedule S).sched ω) := fun ω e he => hS ω e (List.mem_reverse.1 he)
  induction m generalizing Z with
  | zero => exact le_rfl
  | succ m ih =>
    have h1 := chainPair_schedCE_le hq h3 hZ hS' (schedCE t t' α S ((schedSq t t' α S ^ m) X))
    rw [reversedSchedule_reversedSchedule] at h1
    have h2 := chainPair_schedCE_le hq h3 (re_wallPair_schedCE_nonneg hq S hZ) hS ((schedSq t t' α S ^ m) X)
    have h4 := ih (re_wallPair_schedCE_nonneg hq (reversedSchedule S) (re_wallPair_schedCE_nonneg hq S hZ))
    rw [schedSq_pow_succ, pow_succ (schedSq 2 0 Unit S), Module.End.mul_apply, schedSq_apply]
    exact h1.trans (h2.trans h4)

/-! ## The comparison -/

/-- **On an open chain two copies control every sector in which the three-site bound holds, without a loss.** Let all
gates of a random circuit act on neighbouring sites. If `‖Φ Z‖ ≤ δ ‖Z‖` for all `Z` on two copies with `E Z = 0`, then
`‖Φ X‖ ≤ δ ‖X‖` for all `X` with `E X = 0`, on `t` copies of the unitary and `t'` copies of its conjugate. -/
theorem hsN_schedCE_le_of_onChain (hq : 2 ≤ q) (hn : 2 ≤ n) (h3 : PathGap.ThreeSiteBound q (t + t'))
    {S : RandomSchedule n} (hS : ∀ ω, OnChain (S.sched ω)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h2 : ∀ Z : TwoMat n q, haarCE 2 0 Unit Z = 0 → hsN (schedCE 2 0 Unit S Z) ≤ δ ^ 2 * hsN Z)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    hsN (schedCE t t' α S X) ≤ δ ^ 2 * hsN X := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, hC, hZ⟩ := exists_wallPair_schedSq_pow_le hδ h2 (haarCE_purityExcess (n := n) (q := q))
  obtain ⟨K, hK, hK'⟩ := exists_norm_le_sum_chainDefect (n := n) hq hn t t' α
  have hu : ∀ i : Fin (n - 1), 0 < leftPair (purityExcess n q) (i.1 + 1) := fun i =>
    wallPair_purityExcess_pos hq (firstSites_not_absorbed i)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ i : Fin (n - 1), 1 / leftPair (purityExcess n q) (i.1 + 1) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg fun i _ => (one_div_pos.2 (hu i)).le
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ i, chainDefect t t' α X i := ⟨_, rfl⟩
  -- the defects are bounded by the pairing with `Z₀`
  have h4 : ∀ Y : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ,
      ∑ i, chainDefect t t' α Y i ≤ B * chainPair (purityExcess n q) Y := fun Y => by
    rw [hB, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (hu i), mul_comm]
    exact Finset.single_le_sum (f := fun i : Fin (n - 1) => leftPair (purityExcess n q) (i.1 + 1) * chainDefect t t' α Y i)
      (fun i _ => mul_nonneg (hu i).le (chainDefect_nonneg Y i)) (Finset.mem_univ i)
  have h5 : ∀ m : ℕ, ‖vecE ((schedSq t t' α S ^ m) X)‖ ≤ K * (B * (C * D)) * δ ^ (2 * m) := fun m => by
    have h6 : chainPair ((schedSq 2 0 Unit S ^ m) (purityExcess n q)) X ≤ C * δ ^ (2 * m) * D := by
      rw [hD, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hZ m _) (chainDefect_nonneg X i)
    calc ‖vecE ((schedSq t t' α S ^ m) X)‖
        ≤ K * ∑ i, chainDefect t t' α ((schedSq t t' α S ^ m) X) i := hK' _ ((haarCE_schedSq_pow t t' α S m X).trans hX)
      _ ≤ K * (B * (C * δ ^ (2 * m) * D)) := mul_le_mul_of_nonneg_left ((h4 _).trans (mul_le_mul_of_nonneg_left
          ((chainPair_schedSq_pow_le hq h3 hS m (wallPair_purityExcess_nonneg hq) X).trans h6) hB0)) hK
      _ = _ := by ring
  refine hsN_schedCE_le_of_pow t t' α (C := (K * (B * (C * D))) ^ 2) (sq_nonneg δ) S X fun m => ?_
  have h7 := pow_le_pow_left₀ (norm_nonneg _) (h5 m) 2
  rw [Rqc.norm_sq_vecE, mul_pow, ← pow_mul, mul_comm (2 * m) 2, pow_mul δ 2 (2 * m)] at h7
  exact h7

end Defects

/-! ## The theorem -/

/-- **On an open chain `k` copies and two copies have the same norm**: the proof of `ChainGapEqTwoCopies`. -/
theorem chainGapEqTwoCopies : ChainGapEqTwoCopies := by
  intro q n k S δ hqk hk hn hδ hS
  have hq : 2 ≤ q := by omega
  constructor
  · intro h2 R _ _ X
    exact sqNorm_le_of_hsN_schedCE_le (sq_nonneg δ) (fun _ hY =>
      hsN_schedCE_le_of_onChain hq hn (threeSiteBound_of (k := k + 0) hqk) hS hδ (hsN_schedCE_le_of_sqNorm h2) hY) X
  · intro h
    have : NeZero q := ⟨by omega⟩
    exact sqNorm_moment_sub_le_of_le hk (h Unit)

end StrongKDesign

end
