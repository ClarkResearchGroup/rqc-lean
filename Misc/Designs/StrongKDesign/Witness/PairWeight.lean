import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Weight
import Misc.RqcLean.Entropy.FamilyPinch
import Designs.Strong.Additive.HigherMoments.Criteria.WitnessWeight

/-!
# Lemma W: the bad witness patterns have small weight

This file holds the part of `Designs/Strong/Additive/HigherMoments/Criteria/WitnessWeight.lean` that only superseded
results use.

For the single-log strong `k`-design theorem with random all-to-all gates (section 4 of the plan). Sector
`(r + 1, r' + 1)`, `P = (r + 1)(r' + 1)` pairs `x = (i, j)` of a forward and a conjugate copy. `J b`, `b < M`, are
pairwise disjoint blocks of `m1` sites, `Q_b = latQ (J b)` is the projector onto "no pair on the block `b`" and
`Ω^x_B = latPair B i j` the pair projector of the region `B`. A pattern is bad when fewer than half of the blocks
are pair-free; `badProj` is the sum of the projectors of the bad patterns. Lemma W bounds the weight of the bad
patterns in the state `σ = Φ^T ρ` after `T` i.i.d. uniformly random gates, for an input `ρ` supported on the global
`Q = 1 − pairProj`, by `2^{-M} + (4 P)^M η`, where `η` is the `(1,1)` error of the i.i.d. law.

Proof. (a) `1 − Q_b ≤ 2 Σ_x Ω^x_{J b}` (Lemma 5.1, `pairDominated_localPairProj`, for `2(p + p') ≤ q^{m1}`).
(b) `tr(σ Ω^x_B) ≤ q^{-2|B|} + η` for every region `B` (Lemma 5.2, `w_latPair_weight_le`).
(c) `Ω^x_{B₁} Ω^x_{B₂} = Ω^x_{B₁ ∪ B₂}` for disjoint regions (`latPair_mul_of_disjoint`).
(d) Blocks are assigned pairs one at a time. The product `A` of the pair projectors of the assigned blocks is
recorded by the certificate `PairAsg J m1 U R A`: `U` is the set of assigned blocks, `R x` the union of the blocks
that carry the pair `x`, and `A ≤ Ω^x_{R x}` for every `x`. By the pigeonhole principle some `x` has
`P |R x| ≥ m1 |U|`, so `tr(σ A) ≤ (32 P)^{-|U|} + η` (`PairAsg.re_trace_le`), using `(32 P)^P ≤ q^{2 m1}`.
For a set `S` of unassigned blocks, by induction on `S` with (a),
`tr(σ A Π_{b ∈ S} (1 − Q_b)) ≤ (2 P)^{|S|} ((32 P)^{-(|U| + |S|)} + η)` (`PairAsg.re_trace_mul_cylProj_le`).
(e) A bad pattern has at least `t = ⌊M/2⌋ + 1` blocks with a pair, and there are at most `2^M` sets of `t` blocks
(`IsProjFamily.re_trace_badProj_mul_le`); `2^M (2 P)^t ((32 P)^{-t} + η) ≤ 2^{-M} + (4 P)^M η`.

## Main results

* `PairAsg.re_trace_le`, `re_trace_compl_latQ_le`, `PairAsg.re_trace_mul_cylProj_le`: step (d).
* `PairAsg.re_trace_le_of_caps`, `PairAsg.re_trace_mul_cylProj_le_of_caps`: step (d) for any state `σ ⪰ 0` whose
  pair weights are capped, `tr(Ω^x_B σ) ≤ q^{-2|B|} + η` for all `B`, `x`; `latPair_annChan_cap`: `Φ^T ρ` has
  capped pair weights.
* `BadWeightLeI`: the conclusion of Lemma W as a proposition, in the style of `PairWeightLeI`.
* **`badWeightLeI_of_parErrLe`**: Lemma W.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Arithmetic -/

section Arith

/-- One set of `t` blocks, `M < 2 t ≤ 2 M`. -/
private theorem w_final_arith {P η : ℝ} (hP : 1 ≤ P) (hη : 0 ≤ η) {t M : ℕ} (h1 : M < 2 * t) (h2 : t ≤ M) :
    (2 * P) ^ t * ((1 / (32 * P)) ^ t + η) ≤ (1 / 4 : ℝ) ^ M + (2 * P) ^ M * η := by
  have hP0 : P ≠ 0 := by linarith
  have e0 : 2 * P * (1 / (32 * P)) = 1 / 16 := by
    rw [mul_one_div, mul_div_mul_right _ _ hP0]
    norm_num
  have e : (2 * P) ^ t * (1 / (32 * P)) ^ t = (1 / 16 : ℝ) ^ t := by rw [← mul_pow, e0]
  have h16 : (1 / 16 : ℝ) ^ t ≤ (1 / 4 : ℝ) ^ M := by
    calc (1 / 16 : ℝ) ^ t = (1 / 4 : ℝ) ^ (2 * t) := by
          rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, ← pow_mul]
      _ ≤ (1 / 4 : ℝ) ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) h1.le
  have hpow : (2 * P) ^ t ≤ (2 * P) ^ M := pow_le_pow_right₀ (by linarith) h2
  calc (2 * P) ^ t * ((1 / (32 * P)) ^ t + η) = (1 / 16 : ℝ) ^ t + (2 * P) ^ t * η := by rw [mul_add, e]
    _ ≤ (1 / 4 : ℝ) ^ M + (2 * P) ^ M * η := add_le_add h16 (mul_le_mul_of_nonneg_right hpow hη)

/-- At most `2^M` sets of blocks. -/
private theorem w_count_arith (P η : ℝ) (M : ℕ) :
    (2 : ℝ) ^ M * ((1 / 4 : ℝ) ^ M + (2 * P) ^ M * η) = (1 / 2 : ℝ) ^ M + (4 * P) ^ M * η := by
  have e1 : (2 : ℝ) ^ M * (1 / 4 : ℝ) ^ M = (1 / 2 : ℝ) ^ M := by
    rw [← mul_pow, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
  have e2 : (2 : ℝ) ^ M * (2 * P) ^ M = (4 * P) ^ M := by
    rw [← mul_pow]
    congr 1
    ring
  rw [mul_add, ← mul_assoc, e1, e2]

end Arith

/-! ## Pair projectors and pair-free projectors of blocks -/

section Lattice

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The pair-free projectors of pairwise disjoint blocks are a family of commuting projections. -/
private theorem w_isProjFamily_latQ {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) :
    IsProjFamily fun b => latQ (q := q) (r + 1) (r' + 1) α (J b) where
  herm b := conjTranspose_latQ (r + 1) (r' + 1) α (J b)
  idem b := latQ_mul_self (r + 1) (r' + 1) α (J b)
  comm b c := by
    by_cases h : b = c
    · subst h
      exact Commute.refl _
    · exact commute_latQ_of_disjoint (hJd b c h) (actsOn_latQ (r + 1) (r' + 1) α (J b))

/-! ## Partial assignments of pairs to blocks -/

/-- The pair weights of `Φ^T ρ`, for an input `ρ` supported on the global `Q = 1 − pairProj`, are capped:
`tr(Ω^x_B Φ^T ρ) ≤ q^{-2|B|} + η` (Lemma 5.2 with the global pair weight `0`). -/
theorem latPair_annChan_cap (hq : 2 ≤ q) (hn : 2 ≤ n) {T : ℕ} {η : ℝ}
    (hS : ParErrLe (iidLaw n q T) 1 1 η) {ρ : LatW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (B : Finset (Fin n)) (i : Fin (r + 1))
    (j : Fin (r' + 1)) :
    (latPair α B i j * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + η := by
  have h2 := w_latPair_weight_le hq hn B i j hS hρ
  rwa [globalPair_weight_eq_zero hρ.1 hQ i j, add_zero] at h2

/-- **Base case of the union bound.** With all blocks of the assignment assigned, some pair `x` carries at least
`|U|/P` blocks (pigeonhole), `A ≤ Ω^x_{R x}`, and Lemma 5.2 bounds the weight of `Ω^x_{R x}` by
`q^{-2|R x|} + η ≤ (32 P)^{-|U|} + η`. -/
theorem PairAsg.re_trace_le (hq : 2 ≤ q) (hn : 2 ≤ n) {M : ℕ} {J : Fin M → Finset (Fin n)} {m1 : ℕ}
    {U : Finset (Fin M)} {R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)} {A : LatW} (h : PairAsg J m1 U R A)
    (hm1 : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m1)) {T : ℕ} {η : ℝ}
    (hS : ParErrLe (iidLaw n q T) 1 1 η) {ρ : LatW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    (A * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤
      (1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ U.card + η :=
  h.re_trace_le_of_caps (by omega) hm1 (posSemidef_annChan (n := n) (q := q) (r + 1) (r' + 1) α T hρ.1)
    (latPair_annChan_cap hq hn hS hρ hQ)

/-- **The union bound over assignments.** For an assignment with certificate `PairAsg J m1 U R A` and a set `S` of
unassigned blocks,
`tr(A Π_{b ∈ S} (1 − Q_b) Φ^T ρ) ≤ (2 P)^{|S|} ((32 P)^{-(|U| + |S|)} + η)`, `P = (r + 1)(r' + 1)`. -/
theorem PairAsg.re_trace_mul_cylProj_le (hq : 2 ≤ q) (hn : 2 ≤ n) {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) {m1 : ℕ} (hJc : ∀ b, (J b).card = m1)
    (hm1 : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m1))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m1) {T : ℕ} {η : ℝ} (hS : ParErrLe (iidLaw n q T) 1 1 η)
    {ρ : LatW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (S : Finset (Fin M)) :
    ∀ (U : Finset (Fin M)) (R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)) (A : LatW),
      PairAsg J m1 U R A → (∀ b ∈ S, b ∉ U) →
      (A * cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤
        (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ S.card *
          ((1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ (U.card + S.card) + η) :=
  PairAsg.re_trace_mul_cylProj_le_of_caps (by omega) hJd hJc hm1 hα
    (posSemidef_annChan (n := n) (q := q) (r + 1) (r' + 1) α T hρ.1) (latPair_annChan_cap hq hn hS hρ hQ) S

end Lattice

/-! ## Lemma W -/

/-- **The conclusion of Lemma W**, in the style of `PairWeightLeI`: after `T` i.i.d. uniformly random gates, the
weight of the bad patterns of the blocks `J b` (fewer than half of the blocks pair-free) is at most `τ`, for every
input state supported on the global `Q = 1 − pairProj`. -/
def BadWeightLeI (n q r r' : ℕ) {M : ℕ} (J : Fin M → Finset (Fin n)) (T : ℕ) (τ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      (Rqc.badProj (fun b => latQ (r + 1) (r' + 1) α (J b)) * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤ τ

section LemmaW

variable {r r' : ℕ}

/-- **Lemma W.** Let `J b`, `b < M`, be pairwise disjoint blocks of `m1` sites with
`(32 P)^P ≤ q^{2 m1}`, `P = (r + 1)(r' + 1)`, and `2(p + p') ≤ q^{m1}`. If the law of `T` i.i.d. uniformly random
gates has `(1,1)` parallel error at most `η`, then for every input supported on the global `Q` the weight of the
patterns with fewer than half of the blocks pair-free is at most `2^{-M} + (4 P)^M η`. -/
theorem badWeightLeI_of_parErrLe (hq : 2 ≤ q) (hn : 2 ≤ n) {M m1 : ℕ} (J : Fin M → Finset (Fin n))
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) (hJc : ∀ b, (J b).card = m1)
    (hm1 : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m1))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m1) {T : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hS : ParErrLe (iidLaw n q T) 1 1 η) :
    BadWeightLeI n q r r' J T ((1 / 2 : ℝ) ^ M + (4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1))) ^ M * η) := by
  intro α _ _ ρ hρ hQ
  have hq1 : 1 ≤ q := by omega
  have hfam : IsProjFamily fun b => latQ (q := q) (r + 1) (r' + 1) α (J b) := w_isProjFamily_latQ hJd
  have hσ := posSemidef_annChan (n := n) (q := q) (r + 1) (r' + 1) α T hρ.1
  have hP1 : (1 : ℝ) ≤ (((r + 1) * (r' + 1) : ℕ) : ℝ) :=
    Nat.one_le_cast.2 (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r'))
  have hPeq : (((r + 1) * (r' + 1) : ℕ) : ℝ) = ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by
    rw [Nat.cast_mul, Nat.cast_add_one, Nat.cast_add_one]
  have hterm : ∀ S ∈ Finset.powersetCard (M / 2 + 1) (Finset.univ : Finset (Fin M)),
      (cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤
        (1 / 4 : ℝ) ^ M + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ M * η := by
    intro S hSmem
    have hcard : S.card = M / 2 + 1 := (Finset.mem_powersetCard.1 hSmem).2
    have hle : S.card ≤ M := (Finset.card_le_univ S).trans_eq (Fintype.card_fin M)
    have h := PairAsg.re_trace_mul_cylProj_le hq hn hJd hJc hm1 hα hS hρ hQ S ∅ (fun _ => ∅) 1
      (PairAsg.init hq1 J m1) (fun b _ => Finset.notMem_empty b)
    rw [Matrix.one_mul, Finset.card_empty, zero_add] at h
    exact h.trans (w_final_arith hP1 hη (by omega) hle)
  have hB : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ M + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ M * η :=
    add_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith) _) hη)
  have hch : ((M.choose (M / 2 + 1) : ℕ) : ℝ) ≤ 2 ^ M := by
    exact_mod_cast Nat.choose_le_two_pow M (M / 2 + 1)
  refine (hfam.re_trace_badProj_mul_le hσ).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hPeq,
    ← w_count_arith (((r + 1) * (r' + 1) : ℕ) : ℝ) η M]
  exact mul_le_mul_of_nonneg_right hch hB

end LemmaW

end StrongKDesign

end
