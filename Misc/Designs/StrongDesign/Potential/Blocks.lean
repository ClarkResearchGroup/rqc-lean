import Designs.TwoCopies.VoterReduction.ReductionProof
import Misc.Designs.StrongDesign.Potential.BlockStep

/-!
# Theorem V: blocks in general

Note: `Designs/TwoCopies/note/theorem_v.md`, Section 4c.

The Lyapunov function `F = min_o P_o` (`Defs.lean`) is multiplied by at most `1 − ρ` in
expectation by
one random block (`sum_ex_FW_block`, `BlockStep.lean`; the expectation over the block index is taken before
the bound on `F`). Chaining `R` independent blocks (`sum_ex_iid`), with `F ≤ 1` and `Ω² λ^{diam} F` at least `5/3` times
the number of inactive sites, bounds the expected number of inactive sites and `E alpha(S, V)` by
`Ω² λ^{diam} (1 − ρ)^R`.

## Main results

* `theoremVAvg_inactive`: the bound for `5/3` times the expected number of inactive sites, the quantity in the influence
  criterion.
* `theoremVAvg : TheoremVAvg`. The version for fixed blocks (`theoremV`) is in `Misc/Designs/StrongDesign/TheoremV.lean`.
-/

open Finset

noncomputable section

namespace StrongDesign.VProof

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof

variable {n : ℕ}

/-- `ex` commutes with finite sums. -/
theorem ex_sum (q : ℕ) {κ : Type} (s : Finset κ) (F : κ → Finset (Fin n) → ℝ) :
    ∀ (B : List (Edge n)) (V : Finset (Fin n)), ex q B V (fun D => ∑ j ∈ s, F j D) = ∑ j ∈ s, ex q B V (F j)
  | [], _ => rfl
  | e :: B, V => by
    simp only [ex_cons, ex_sum q s F B, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Chaining i.i.d. random blocks. -/
theorem sum_ex_iid {q : ℕ} {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (Bs : ι → List (Edge n))
    {g : Finset (Fin n) → ℝ} {η : ℝ} (hη : 0 ≤ η) (hblock : ∀ V, ∑ i, p i * ex q (Bs i) V g ≤ η * g V) :
    ∀ (R : ℕ) (V : Finset (Fin n)),
      ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (List.ofFn fun k => Bs (f k)).flatten V g ≤ η ^ R * g V
  | 0, V => by simp
  | R + 1, V => by
    have ih := sum_ex_iid p hp Bs hη hblock R
    set rest : (Fin R → ι) → List (Edge n) := fun f => (List.ofFn fun k => Bs (f k)).flatten with hrest
    have hterm : ∀ (i : ι) (f' : Fin R → ι),
        (∏ k, p ((Fin.consEquiv fun _ : Fin (R + 1) => ι) (i, f') k)) *
          ex q (List.ofFn fun k => Bs ((Fin.consEquiv fun _ : Fin (R + 1) => ι) (i, f') k)).flatten V g =
        p i * ((∏ k, p (f' k)) * ex q (Bs i) V (fun V' => ex q (rest f') V' g)) := by
      intro i f'
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
        List.flatten_cons, ex_append, hrest]
      ring
    have hsum : ∀ i, ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (Bs i) V (fun V' => ex q (rest f) V' g) =
        ex q (Bs i) V (fun V' => ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (rest f) V' g) := by
      intro i
      rw [ex_sum q Finset.univ (fun f V' => (∏ k, p (f k)) * ex q (rest f) V' g)]
      exact Finset.sum_congr rfl fun f _ => (ex_smul q _ _ _ _).symm
    rw [← (Fin.consEquiv fun _ : Fin (R + 1) => ι).sum_comp, Fintype.sum_prod_type,
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f' _ => hterm i f']
    simp only [← Finset.mul_sum, hsum]
    have hP : 0 ≤ η ^ R := pow_nonneg hη R
    calc ∑ i, p i * ex q (Bs i) V (fun V' => ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (rest f) V' g)
        ≤ ∑ i, p i * ex q (Bs i) V (fun V' => η ^ R * g V') :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ex_mono q _ _ fun V' => ih V') (hp i)
      _ = η ^ R * ∑ i, p i * ex q (Bs i) V g := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [ex_smul]; ring
      _ ≤ η ^ R * (η * g V) := mul_le_mul_of_nonneg_left (hblock V) hP
      _ = η ^ (R + 1) * g V := by ring

theorem ofFn_listSched (l : List (Edge n)) : List.ofFn (listSched l) = l := List.ofFn_get l

theorem alphaFrom_listSched (q : ℕ) (l : List (Edge n)) (V : Finset (Fin n)) :
    alphaFrom q (listSched l) V = ex q l V notAbs := by
  rw [alphaFrom_eq_ex, ofFn_listSched]

end StrongDesign.VProof

namespace StrongDesign

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof StrongDesign.VProof

/-- Theorem V, averaged form, for the expected number of inactive sites. -/
theorem theoremVAvg_inactive (n q : ℕ) (G : SimpleGraph (Fin n)) (lam Ω ρ : ℝ) (ι : Type) [Fintype ι] (p : ι → ℝ)
    (B : ι → List (Edge n)) (R : ℕ) (V : Finset (Fin n)) (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam)
    (hlq : lam < (q : ℝ) ^ 2) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hadj : 1 < lam → ∀ i, ∀ e ∈ B i, G.Adj e.1.1 e.1.2) (hΩ : ∀ o, volW G lam o ≤ Ω)
    (hρ : ∀ (o : Fin n) (A : Finset (Fin n)), ¬ Absorbed A → 1 ≤ massW G lam o A →
      ρ ≤ ratioV q G lam o A (∑ i, p i * min (wallWt G lam o (B i) A) (m0U q lam + massW G lam o A))) :
    5 / 3 * ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (List.ofFn fun k => B (f k)).flatten V inactive ≤
      Ω ^ 2 * lam ^ G.diam * (1 - ρ) ^ R := by
  have hl0 : 0 < lam := by linarith
  have hB : ∀ i, ∀ e ∈ B i, G.Adj e.1.1 e.1.2 ∨ lam = 1 := fun i e he => by
    rcases hl.lt_or_eq with h | h
    · exact Or.inl (hadj h i e he)
    · exact Or.inr h.symm
  have hρ1 := rho_le_one_avg p hp hp1 B hq hn hG hl hlq hB hρ
  have hη : 0 ≤ 1 - ρ := by linarith
  have hiid := sum_ex_iid (q := q) p hp B hη (fun V' => sum_ex_FW_block p hp hp1 B hq hn hG hl hlq hB hρ V') R V
  have hK : 0 ≤ Ω ^ 2 * lam ^ G.diam := by positivity
  calc 5 / 3 * ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (List.ofFn fun k => B (f k)).flatten V inactive
      = ∑ f : Fin R → ι, (∏ k, p (f k)) * (5 / 3 * ex q (List.ofFn fun k => B (f k)).flatten V inactive) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_; ring
    _ ≤ ∑ f : Fin R → ι, (∏ k, p (f k)) *
          (Ω ^ 2 * lam ^ G.diam * ex q (List.ofFn fun k => B (f k)).flatten V (FW q G lam)) :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (by
          rw [← ex_smul, ← ex_smul]; exact ex_mono q _ V fun D => inactive_le_FW hn hG hl hlq hΩ D)
          (Finset.prod_nonneg fun k _ => hp (f k))
    _ = Ω ^ 2 * lam ^ G.diam *
          ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (List.ofFn fun k => B (f k)).flatten V (FW q G lam) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_; ring
    _ ≤ Ω ^ 2 * lam ^ G.diam * ((1 - ρ) ^ R * FW q G lam V) := mul_le_mul_of_nonneg_left hiid hK
    _ ≤ Ω ^ 2 * lam ^ G.diam * ((1 - ρ) ^ R * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (FW_le_one hn hl hlq V) (pow_nonneg hη R)) hK
    _ = Ω ^ 2 * lam ^ G.diam * (1 - ρ) ^ R := by ring

/-- Theorem V, averaged form: `E alpha(S, V) ≤ Ω² λ^{diam} (1 − ρ)^R`. -/
theorem theoremVAvg : TheoremVAvg := by
  intro n q G lam Ω ρ ι _ p B R V hq hn hG hl hlq hp hp1 hadj hΩ hρ
  refine le_trans ?_ (theoremVAvg_inactive n q G lam Ω ρ ι p B R V hq hn hG hl hlq hp hp1 hadj hΩ hρ)
  simp only [alphaFrom_listSched]
  have hP : ∀ f : Fin R → ι, 0 ≤ ∏ k, p (f k) := fun f => Finset.prod_nonneg fun k _ => hp (f k)
  have h1 : ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (List.ofFn fun k => B (f k)).flatten V notAbs ≤
      ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (List.ofFn fun k => B (f k)).flatten V inactive :=
    Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (ex_mono q _ V notAbs_le_inactive) (hP f)
  have h0 : 0 ≤ ∑ f : Fin R → ι, (∏ k, p (f k)) * ex q (List.ofFn fun k => B (f k)).flatten V inactive :=
    Finset.sum_nonneg fun f _ => mul_nonneg (hP f) (ex_nonneg q _ V inactive_nonneg)
  linarith only [h0, h1]

end StrongDesign
