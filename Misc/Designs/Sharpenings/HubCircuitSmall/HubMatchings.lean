import Designs.Strong.Additive.HigherMoments.Matchings.Law
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.Strong.Additive.SecondMoments.Matchings.TwoQuery
import Misc.Designs.Sharpenings.HubCircuit.ActiveChain
import Misc.Designs.Sharpenings.HubCircuit.LabelChain
import Misc.Designs.Sharpenings.HubCircuitSmall.Statement

/-!
# The hub circuit: random perfect matchings scramble the hub

On `2^d` sites, of order `d` layers of independent random perfect matchings bring both chains (the active sites and the labels)
within `z` of forgetting the start, in both orders of the gates, for all but a fraction `t` of the choices of the matchings.

## Main results

* `HubGood`: the four mixing conditions for a list of gates.
* `card_bad_le`: Markov's inequality for the matchings.
* `exists_matchings`: all but a fraction `t` of the choices are good.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuitSmall

open HubCircuit (MixesActive MixesParity activeChain labelChain pairs)
open StrongKDesign (matchSched matchAvg)

/-- Both chains forget the start up to `z`, in both orders of the gates. -/
def HubGood (q : ℕ) (hq : 2 ≤ q) {n : ℕ} (z : ℝ) (L : List (Edge n)) : Prop :=
  (MixesActive (activeChain q hq) (pairs L) z ∧ MixesActive (activeChain q hq) (pairs L.reverse) z) ∧
    MixesParity (labelChain q hq) (pairs L) z ∧ MixesParity (labelChain q hq) (pairs L.reverse) z

theorem HubAvg.mixesParity_mono {V : Type} [DecidableEq V] [Fintype V] {C : HubCircuit.PairChain} {S : List (V × V)} {z z' : ℝ}
    (h : MixesParity C S z) (hz : z ≤ z') : MixesParity C S z' :=
  fun f hf x y hxy => (h f hf x y hxy).trans hz

/-- The bounds on the voter part and the class part give the four conditions. -/
theorem hubGood_of_parts {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 2 ≤ n) (L : List (Edge n)) {z : ℝ}
    (h : 4 * voterPart q L + 4 * voterPart q L.reverse + 2 * classPart q L + 2 * classPart q L.reverse ≤ z) :
    HubGood q hq z L := by
  have hn1 : 1 ≤ n := by omega
  have v1 := voterPart_nonneg (q := q) L
  have v2 := voterPart_nonneg (q := q) L.reverse
  have c1 := classPart_nonneg hq hn L
  have c2 := classPart_nonneg hq hn L.reverse
  have a1 := HubCircuit.Active.mixes_of_voterPart hq hn1 L.reverse
  rw [List.reverse_reverse] at a1
  have a2 := HubCircuit.Active.mixes_of_voterPart hq hn1 L
  have b1 := HubCircuit.Label.mixes_of_classPart hq hn L (le_refl (classPart q L.reverse))
  have h4 : classPart q L.reverse.reverse ≤ classPart q L := (congrArg (classPart q) (List.reverse_reverse L)).le
  have b2 := HubCircuit.Label.mixes_of_classPart hq hn L.reverse h4
  exact ⟨⟨HubCircuit.Active.mixes_mono a1 (by linarith only [h, v1, c1, c2]),
    HubCircuit.Active.mixes_mono a2 (by linarith only [h, v2, c1, c2])⟩,
    HubAvg.mixesParity_mono b1 (by linarith only [h, v1, v2, c1]), HubAvg.mixesParity_mono b2 (by linarith only [h, v1, v2, c2])⟩

/-- Markov's inequality for the average over the matchings. -/
theorem card_bad_le {n R : ℕ} (F : List (Edge n) → ℝ) (hF : ∀ L, 0 ≤ F L) {z t : ℝ} (hz : 0 < z)
    (h : matchAvg n R F ≤ z * t) :
    ∃ B : Finset (Fin R → Equiv.Perm (Fin n)), (B.card : ℝ) ≤ t * Fintype.card (Fin R → Equiv.Perm (Fin n)) ∧
      ∀ σ, σ ∉ B → F (matchSched σ) ≤ z := by
  classical
  have hN : (0 : ℝ) < Fintype.card (Fin R → Equiv.Perm (Fin n)) := StrongKDesign.card_matchIdx_pos
  have h1 : matchAvg n R F = (Fintype.card (Fin R → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ∑ σ : Fin R → Equiv.Perm (Fin n), F (matchSched σ) := by
    unfold matchAvg
    rw [Finset.mul_sum]
  have h2 : ∑ σ : Fin R → Equiv.Perm (Fin n), F (matchSched σ) =
      Fintype.card (Fin R → Equiv.Perm (Fin n)) * matchAvg n R F := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  have h3 := mul_le_mul_of_nonneg_left h hN.le
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin R → Equiv.Perm (Fin n)), ∀ σ, σ ∈ B ↔ z < F (matchSched σ) :=
    ⟨Finset.univ.filter fun σ => z < F (matchSched σ), fun σ =>
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ σ))⟩
  refine ⟨B, ?_, fun σ hσ => not_lt.1 fun hc => hσ ((hB σ).2 hc)⟩
  have h4 : (B.card : ℝ) * z ≤ ∑ σ ∈ B, F (matchSched σ) := by
    have h5 := Finset.card_nsmul_le_sum B (fun σ => F (matchSched σ)) z fun σ hσ => ((hB σ).1 hσ).le
    rw [nsmul_eq_mul] at h5
    exact h5
  have h6 : ∑ σ ∈ B, F (matchSched σ) ≤ ∑ σ : Fin R → Equiv.Perm (Fin n), F (matchSched σ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun σ _ _ => hF _
  have h7 : (B.card : ℝ) * z ≤ t * Fintype.card (Fin R → Equiv.Perm (Fin n)) * z := by
    refine (h4.trans (h6.trans (h2.trans_le h3))).trans_eq ?_
    ring
  exact le_of_mul_le_mul_right h7 hz

/-- The mean of the four terms: a list of gates and its reverse have the same law. -/
theorem HubAvg.matchAvg_four {n R : ℕ} (V C : List (Edge n) → ℝ) :
    matchAvg n R (fun L => 4 * V L + 4 * V L.reverse + 2 * C L + 2 * C L.reverse) =
      8 * matchAvg n R V + 4 * matchAvg n R C := by
  have a1 : matchAvg n R (fun L => 4 * V L + 4 * V L.reverse + 2 * C L + 2 * C L.reverse) =
      matchAvg n R (fun L => 4 * V L + 4 * V L.reverse + 2 * C L) + matchAvg n R (fun L => 2 * C L.reverse) :=
    StrongKDesign.matchAvg_add (fun L => 4 * V L + 4 * V L.reverse + 2 * C L) (fun L => 2 * C L.reverse)
  have a2 : matchAvg n R (fun L => 4 * V L + 4 * V L.reverse + 2 * C L) =
      matchAvg n R (fun L => 4 * V L + 4 * V L.reverse) + matchAvg n R (fun L => 2 * C L) :=
    StrongKDesign.matchAvg_add (fun L => 4 * V L + 4 * V L.reverse) (fun L => 2 * C L)
  have a3 : matchAvg n R (fun L => 4 * V L + 4 * V L.reverse) =
      matchAvg n R (fun L => 4 * V L) + matchAvg n R (fun L => 4 * V L.reverse) :=
    StrongKDesign.matchAvg_add (fun L => 4 * V L) (fun L => 4 * V L.reverse)
  have b1 : matchAvg n R (fun L => 4 * V L) = 4 * matchAvg n R V := StrongKDesign.matchAvg_const_mul 4 V
  have b2 : matchAvg n R (fun L => 4 * V L.reverse) = 4 * matchAvg n R (fun L => V L.reverse) :=
    StrongKDesign.matchAvg_const_mul 4 (fun L => V L.reverse)
  have b3 : matchAvg n R (fun L => 2 * C L) = 2 * matchAvg n R C := StrongKDesign.matchAvg_const_mul 2 C
  have b4 : matchAvg n R (fun L => 2 * C L.reverse) = 2 * matchAvg n R (fun L => C L.reverse) :=
    StrongKDesign.matchAvg_const_mul 2 (fun L => C L.reverse)
  have r1 : matchAvg n R (fun L => V L.reverse) = matchAvg n R V := StrongKDesign.matchAvg_reverse V
  have r2 : matchAvg n R (fun L => C L.reverse) = matchAvg n R C := StrongKDesign.matchAvg_reverse C
  rw [a1, a2, a3, b1, b2, b3, b4, r1, r2]
  ring

/-- The two parts after `R` random perfect matchings, from the criterion for independent random blocks. -/
theorem HubAvg.matchAvg_parts_le_exp {q : ℕ} (hq : 2 ≤ q) {n R : ℕ} (hn : 2 ≤ n) {ℓ : ℝ}
    (h : 16 * (1 + Real.log ((n : ℝ) / 2)) + 18 * ℓ ≤ 1 / 4 * R) :
    matchAvg n R (voterPart q) ≤ n * Real.exp (-ℓ) ^ 2 ∧ matchAvg n R (classPart q) ≤ 2 * n * Real.exp (-ℓ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hβ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hcount : R ≤ countBlocks (RandomSchedule.Charges (fun k => ((min k (n - k) : ℕ) : ℝ)) (1 / 4))
      (List.replicate R (matchingBlock n)) := by
    classical
    unfold countBlocks
    rw [List.countP_replicate, ite_eq_left (by simpa using TwoDesign.matchingBlock_charges hn)]
  have hcost : R ≤ countBlocks (fun B : RandomSchedule n => ∀ A : Finset (Fin n), ¬ Absorbed A →
      1 / 4 ≤ B.mean (fun S => min 1 (minCharge (fun k => ((min k (n - k) : ℕ) : ℝ)) S A)))
      (List.replicate R (matchingBlock n)) :=
    hcount.trans (countBlocks_mono (fun B hB A hA => (hB A hA).1) _)
  have hcut : R ≤ countBlocks (RandomSchedule.CrossesCuts (1 / 4)) (List.replicate R (matchingBlock n)) :=
    hcount.trans (countBlocks_mono (fun B hB => crossesCuts_of_charges hB) _)
  have hg : ∀ k, 1 ≤ k → k < n → (1 : ℝ) ≤ ((min k (n - k) : ℕ) : ℝ) := by
    intro k h1 h2
    have h3 : 1 ≤ min k (n - k) := by omega
    exact Nat.one_le_cast.2 h3
  have hsum : ∑ k ∈ Finset.Ico 1 n, 1 / ((min k (n - k) : ℕ) : ℝ) ≤ 2 * (1 + Real.log ((n : ℝ) / 2)) := by
    simp only [one_div]
    exact Boundary.sum_inv_min_le hn
  have hlog : 0 ≤ Real.log ((n : ℝ) / 2) := Real.log_nonneg (by linarith only [hn'])
  have h1 : 8 * ∑ k ∈ Finset.Ico 1 n, 1 / ((min k (n - k) : ℕ) : ℝ) + 18 * ℓ ≤ 1 / 4 * R := by
    linarith only [hsum, h]
  have h2 : 18 * ℓ ≤ 1 / 4 * R := by linarith only [hlog, h]
  have v := mean_voterPart_le (g := fun k => ((min k (n - k) : ℕ) : ℝ)) (β := 1 / 4) (L := ℓ) hq hn hg hβ hcost h1
  have c := mean_classPart_le (β := 1 / 4) (L := ℓ) hq hn hβ hcut h2
  rw [StrongKDesign.mean_concat_matchingBlock] at v c
  exact ⟨v, c⟩

theorem HubAvg.mul_inv_div_mul (w : ℝ) {P : ℝ} (hP : 0 < P) : P * (16 / w * P)⁻¹ = w / 16 := by
  rw [mul_inv, inv_div]
  linear_combination (w / 16) * mul_inv_cancel₀ hP.ne'

/-- The mean of the four parts after `R` random perfect matchings. -/
theorem matchAvg_parts_le {q : ℕ} (hq : 2 ≤ q) {y : ℝ} (hy : 0 < y) :
    ∃ c₀ : ℕ, ∀ d R : ℕ, 1 ≤ d → c₀ * d ≤ R →
      matchAvg (2 ^ d) R (fun L => 4 * voterPart q L + 4 * voterPart q L.reverse + 2 * classPart q L +
        2 * classPart q L.reverse) ≤ y := by
  obtain ⟨w, hwd⟩ : ∃ w : ℝ, w = min y 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [hwd]
    exact lt_min hy one_pos
  have hwy : w ≤ y := by
    rw [hwd]
    exact min_le_left _ _
  have hw1 : w ≤ 1 := by
    rw [hwd]
    exact min_le_right _ _
  have h16 : 0 < 16 / w := div_pos (by norm_num) hw
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = Real.log (16 / w) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by
    rw [hKd]
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hw]
    linarith only [hw1]
  refine ⟨⌈4 * (34 + 18 * K)⌉₊, fun d R hd hR => ?_⟩
  have hn : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
  have e : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hs1 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (16 / w * 2 ^ d) := ⟨_, rfl⟩
  have hℓ1 : ℓ = K + d * Real.log 2 := by
    rw [hℓ, Real.log_mul h16.ne' h2d.ne', Real.log_pow, hKd]
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ1]
    exact add_nonneg hK (mul_nonneg (Nat.cast_nonneg d) hs0)
  have hhalf : Real.log (((2 ^ d : ℕ) : ℝ) / 2) = d * Real.log 2 - Real.log 2 := by
    rw [e, Real.log_div h2d.ne' two_ne_zero, Real.log_pow]
  have hR1 : 4 * (34 + 18 * K) * d ≤ R := by
    refine (mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * (34 + 18 * K))) (Nat.cast_nonneg d)).trans ?_
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 hR
  have hcond : 16 * (1 + Real.log (((2 ^ d : ℕ) : ℝ) / 2)) + 18 * ℓ ≤ 1 / 4 * R := by
    have p1 : (d : ℝ) * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg d)
    have p2 : ((d : ℝ) - 1) * Real.log 2 ≤ ((d : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left hs1 (sub_nonneg.2 hd1)
    have p3 : K * 1 ≤ K * d := mul_le_mul_of_nonneg_left hd1 hK
    have p4 : 4 * (34 + 18 * K) * (d : ℝ) = 136 * d + 72 * (K * d) := by ring
    have p5 : ((d : ℝ) - 1) * Real.log 2 = d * Real.log 2 - Real.log 2 := by ring
    rw [p4] at hR1
    rw [p5] at p2
    rw [hhalf, hℓ1]
    linarith only [p1, p2, p3, hR1]
  obtain ⟨v, c⟩ := HubAvg.matchAvg_parts_le_exp hq hn hcond
  have hE : ((2 ^ d : ℕ) : ℝ) * Real.exp (-ℓ) = w / 16 := by
    rw [e, Real.exp_neg, hℓ, Real.exp_log (mul_pos h16 h2d)]
    exact HubAvg.mul_inv_div_mul w h2d
  have hx1 : Real.exp (-ℓ) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hℓ0)
  have v1 : ((2 ^ d : ℕ) : ℝ) * Real.exp (-ℓ) ^ 2 ≤ w / 16 := by
    have e1 : ((2 ^ d : ℕ) : ℝ) * Real.exp (-ℓ) ^ 2 = ((2 ^ d : ℕ) : ℝ) * Real.exp (-ℓ) * Real.exp (-ℓ) := by ring
    rw [e1, hE]
    exact mul_le_of_le_one_right (by linarith only [hw]) hx1
  have c1 : 2 * ((2 ^ d : ℕ) : ℝ) * Real.exp (-ℓ) = w / 8 := by
    rw [mul_assoc, hE]
    ring
  rw [c1] at c
  refine (HubAvg.matchAvg_four (voterPart q) (classPart q)).trans_le ?_
  linarith only [v, v1, c, hwy]

/-- **Most choices of the matchings scramble the hub.** -/
theorem exists_matchings (q : ℕ) (hq : 2 ≤ q) {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ∃ c₀ : ℕ, ∀ d R : ℕ, 1 ≤ d → c₀ * d ≤ R →
      ∃ B : Finset (Fin R → Equiv.Perm (Fin (2 ^ d))),
        (B.card : ℝ) ≤ t * Fintype.card (Fin R → Equiv.Perm (Fin (2 ^ d))) ∧
          ∀ σ, σ ∉ B → HubGood q hq z (matchSched σ) := by
  obtain ⟨c₀, h⟩ := matchAvg_parts_le hq (mul_pos hz ht)
  refine ⟨c₀, fun d R hd hR => ?_⟩
  have hn : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
  have h0 : ∀ L : List (Edge (2 ^ d)),
      0 ≤ 4 * voterPart q L + 4 * voterPart q L.reverse + 2 * classPart q L + 2 * classPart q L.reverse := by
    intro L
    have h1 := voterPart_nonneg (q := q) L
    have h2 := voterPart_nonneg (q := q) L.reverse
    have h3 := classPart_nonneg hq hn L
    have h4 := classPart_nonneg hq hn L.reverse
    linarith only [h1, h2, h3, h4]
  obtain ⟨B, hB, hg⟩ := card_bad_le (fun L => 4 * voterPart q L + 4 * voterPart q L.reverse + 2 * classPart q L +
    2 * classPart q L.reverse) h0 hz (h d R hd hR)
  exact ⟨B, hB, fun σ hσ => hubGood_of_parts hq hn _ (hg σ hσ)⟩

end HubCircuitSmall

end StrongDesign

end
