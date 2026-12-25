import Misc.RqcLean.Entropy.FamilyPinch
import Misc.Designs.StrongKDesign.RandomEdge.Exp.WeightW

/-!
# Lemma W for random gates drawn from `w`

The `w`-copy of Lemma W (`Witness/PairWeight.lean`). Notation of `Misc/Designs/StrongKDesign/RandomEdge/Exp/Base.lean`:
`w : Edge n → ℝ` a probability vector, `Φ^T = annChanW p p' α w T`. The proof of Lemma W only uses two facts about
the state `σ = Φ^T ρ`: `σ ⪰ 0` and its pair weights are capped, `tr(Ω^x_B σ) ≤ q^{-2|B|} + η`. Both hold for gates
drawn from `w` (`posSemidef_annChanW`, `latPair_annChanW_cap`), so the union bound
`PairAsg.re_trace_mul_cylProj_le_of_caps` and the counting of bad patterns apply unchanged.

## Main results

* `PairAsg.re_trace_mul_cylProj_le_W`: the union bound over assignments for `Φ^T ρ`, gates drawn from `w`.
* `BadWeightLeW`: the conclusion of Lemma W for gates drawn from `w`.
* **`badWeightLeW_of_parErrLe`**: Lemma W for gates drawn from `w`: the bad weight is at most
  `2^{-M} + (4 P)^M η` if `iidLawW n q w T` has `(1,1)` parallel error at most `η`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Arithmetic -/

/-- One set of `t` blocks, `M < 2 t ≤ 2 M` (copy of the private `w_final_arith`). -/
private theorem ww_final_arith {P η : ℝ} (hP : 1 ≤ P) (hη : 0 ≤ η) {t M : ℕ} (h1 : M < 2 * t) (h2 : t ≤ M) :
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

/-- At most `2^M` sets of blocks (copy of the private `w_count_arith`). -/
private theorem ww_count_arith (P η : ℝ) (M : ℕ) :
    (2 : ℝ) ^ M * ((1 / 4 : ℝ) ^ M + (2 * P) ^ M * η) = (1 / 2 : ℝ) ^ M + (4 * P) ^ M * η := by
  have e1 : (2 : ℝ) ^ M * (1 / 4 : ℝ) ^ M = (1 / 2 : ℝ) ^ M := by
    rw [← mul_pow, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
  have e2 : (2 : ℝ) ^ M * (2 * P) ^ M = (4 * P) ^ M := by
    rw [← mul_pow]
    congr 1
    ring
  rw [mul_add, ← mul_assoc, e1, e2]

section Lattice

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The pair-free projectors of pairwise disjoint blocks are a family of commuting projections (copy of the
private `w_isProjFamily_latQ`). -/
private theorem ww_isProjFamily_latQ {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) :
    IsProjFamily fun b => latQ (q := q) (r + 1) (r' + 1) α (J b) where
  herm b := conjTranspose_latQ (r + 1) (r' + 1) α (J b)
  idem b := latQ_mul_self (r + 1) (r' + 1) α (J b)
  comm b c := by
    by_cases h : b = c
    · subst h
      exact Commute.refl _
    · exact commute_latQ_of_disjoint (hJd b c h) (actsOn_latQ (r + 1) (r' + 1) α (J b))

/-- **The union bound over assignments, gates drawn from `w`.** For an assignment with certificate
`PairAsg J m1 U R A` and a set `S` of unassigned blocks,
`tr(A Π_{b ∈ S} (1 − Q_b) Φ^T ρ) ≤ (2 P)^{|S|} ((32 P)^{-(|U| + |S|)} + η)`, `P = (r + 1)(r' + 1)`. -/
theorem PairAsg.re_trace_mul_cylProj_le_W (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {M : ℕ} {J : Fin M → Finset (Fin n)}
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) {m1 : ℕ} (hJc : ∀ b, (J b).card = m1)
    (hm1 : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m1))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m1) {T : ℕ} {η : ℝ} (hS : ParErrLe (iidLawW n q w T) 1 1 η)
    {ρ : LatW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (S : Finset (Fin M)) :
    ∀ (U : Finset (Fin M)) (R : Fin (r + 1) × Fin (r' + 1) → Finset (Fin n)) (A : LatW),
      PairAsg J m1 U R A → (∀ b ∈ S, b ∉ U) →
      (A * cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S * annChanW (r + 1) (r' + 1) α w T ρ).trace.re ≤
        (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ S.card *
          ((1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) ^ (U.card + S.card) + η) :=
  PairAsg.re_trace_mul_cylProj_le_of_caps (by omega) hJd hJc hm1 hα
    (posSemidef_annChanW (n := n) (q := q) (r + 1) (r' + 1) α w hw0 T hρ.1)
    (latPair_annChanW_cap hq hw1 hS hρ hQ) S

end Lattice

/-! ## Lemma W -/

/-- **The conclusion of Lemma W for gates drawn from `w`**: after `T` i.i.d. gates on edges drawn from `w`, the
weight of the bad patterns of the blocks `J b` (fewer than half of the blocks pair-free) is at most `τ`, for every
input state supported on the global `Q = 1 − pairProj`. -/
def BadWeightLeW (n q : ℕ) (w : Edge n → ℝ) (r r' : ℕ) {M : ℕ} (J : Fin M → Finset (Fin n)) (T : ℕ) (τ : ℝ) :
    Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      (Rqc.badProj (fun b => latQ (r + 1) (r' + 1) α (J b)) * annChanW (r + 1) (r' + 1) α w T ρ).trace.re ≤ τ

section LemmaW

variable {r r' : ℕ}

/-- **Lemma W, gates drawn from `w`.** Let `J b`, `b < M`, be pairwise disjoint blocks of `m1` sites with
`(32 P)^P ≤ q^{2 m1}`, `P = (r + 1)(r' + 1)`, and `2(p + p') ≤ q^{m1}`. If the law of `T` i.i.d. gates drawn from
`w` has `(1,1)` parallel error at most `η`, then for every input supported on the global `Q` the weight of the
patterns with fewer than half of the blocks pair-free is at most `2^{-M} + (4 P)^M η`. -/
theorem badWeightLeW_of_parErrLe (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {M m1 : ℕ} (J : Fin M → Finset (Fin n))
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) (hJc : ∀ b, (J b).card = m1)
    (hm1 : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m1))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m1) {T : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hS : ParErrLe (iidLawW n q w T) 1 1 η) :
    BadWeightLeW n q w r r' J T ((1 / 2 : ℝ) ^ M + (4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1))) ^ M * η) := by
  intro α _ _ ρ hρ hQ
  have hq1 : 1 ≤ q := by omega
  have hfam : IsProjFamily fun b => latQ (q := q) (r + 1) (r' + 1) α (J b) := ww_isProjFamily_latQ hJd
  have hσ := posSemidef_annChanW (n := n) (q := q) (r + 1) (r' + 1) α w hw0 T hρ.1
  have hP1 : (1 : ℝ) ≤ (((r + 1) * (r' + 1) : ℕ) : ℝ) :=
    Nat.one_le_cast.2 (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r'))
  have hPeq : (((r + 1) * (r' + 1) : ℕ) : ℝ) = ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by
    rw [Nat.cast_mul, Nat.cast_add_one, Nat.cast_add_one]
  have hterm : ∀ S ∈ Finset.powersetCard (M / 2 + 1) (Finset.univ : Finset (Fin M)),
      (cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) S * annChanW (r + 1) (r' + 1) α w T ρ).trace.re ≤
        (1 / 4 : ℝ) ^ M + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ M * η := by
    intro S hSmem
    have hcard : S.card = M / 2 + 1 := (Finset.mem_powersetCard.1 hSmem).2
    have hle : S.card ≤ M := (Finset.card_le_univ S).trans_eq (Fintype.card_fin M)
    have h := PairAsg.re_trace_mul_cylProj_le_W hq hw0 hw1 hJd hJc hm1 hα hS hρ hQ S ∅ (fun _ => ∅) 1
      (PairAsg.init hq1 J m1) (fun b _ => Finset.notMem_empty b)
    rw [Matrix.one_mul, Finset.card_empty, zero_add] at h
    exact h.trans (ww_final_arith hP1 hη (by omega) hle)
  have hB : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ M + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ M * η :=
    add_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith) _) hη)
  have hch : ((M.choose (M / 2 + 1) : ℕ) : ℝ) ≤ 2 ^ M := by
    exact_mod_cast Nat.choose_le_two_pow M (M / 2 + 1)
  refine (hfam.re_trace_badProj_mul_le hσ).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hPeq,
    ← ww_count_arith (((r + 1) * (r' + 1) : ℕ) : ℝ) η M]
  exact mul_le_mul_of_nonneg_right hch hB

end LemmaW

end StrongKDesign

end
