import RqcLean.Entropy.Pinching.Coherence
import Designs.Strong.Additive.HigherMoments.Criteria.Levels
import Designs.Strong.Additive.HigherMoments.Criteria.CellCost
import Designs.Strong.Additive.HigherMoments.Criteria.Constants
import Designs.Strong.Additive.HigherMoments.Criteria.WitnessWeight

/-!
# The coherence step by pinching over disjoint cells

Proposition C of the levels note. Sector `(r + 1, r' + 1)`, `P = pairProj r r' α`, `Z = pinch P`. For an order `v`
of the sites, the cells `witBlock v 0 m b`, `b < s`, `s m ≤ n`, are disjoint sets of `m` sites; `Q_b = latQ (cell b)`
is the projector "no pair on cell `b`", `𝒫 = famPinch Q` the pinching by the family and
`R = cylProj Q univ = Π_b (1 − Q_b)` the projector "every cell carries a pair". Since `P Q_b = 0`, the chain rule
for the two pinchings gives

  `D(ρ'‖Zρ') ≤ Σ_b D(ρ'‖pinch Q_b ρ') + h(τ)`,  `τ ≥ tr(𝒫ρ' (R − P))`.

The sum is bounded by the routed virtual pairs of the window (`WinCell`, Lemma 9.2); the weight `τ` by the product
form of Lemma 5.2: after a seed `W` with `m(ν_W) ≤ η`, `tr(R Φρ_Q) ≤ 16^{-s} + (2 P_s)^s η` for every
`Q`-supported input (Lemma 9.1).

## Main results

* `pairProj_mul_latQ`: `P · Q_B = 0`;
* `cells_weight_le_of_Q`: weight of "every cell carries a pair" for a `Q`-supported input, `16^{-M} + (2 P_s)^M η`;
* `cells_coh_weight_le` (Lemma 9.1): `tr(𝒫ρ' (R − P)) ≤ τ` after a seed;
* `cohStep_of_winCell`: `CohStep` from `WinCell` and the weight bound (Proposition C);
* **`cohStep_cells`**: `CohStep n q r r' (lvlAc q k g Δ) (List.ofFn W ++ l) B (midTmin k θ)` for every `g`-sweep
  `B`, if `lvlS k θ · lvlM q k ≤ n` and `m(ν_W) ≤ etaLvl k θ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q k g : ℕ} {Δ θ : ℝ} {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- `P · Q_B = 0`: the paired sector has a pair on every region. -/
theorem pairProj_mul_latQ (hq : 0 < q) (B : Finset (Fin n)) :
    pairProj (n := n) (q := q) r r' α * latQ (r + 1) (r' + 1) α B = 0 := by
  have h := pairProj_mul_localPairProj (n := n) (q := q) (r := r) (r' := r') B α hq
  rw [localPairProj, Matrix.mul_sub, Matrix.mul_one, sub_eq_self] at h
  exact h

/-- **Product form of Lemma 5.2** (Lemma 4.2 with all cells): weight of "every cell carries a pair" for a
`Q`-supported input, `tr(Π_b (1 − Q_{J b}) Φ_S ρ) ≤ 16^{-M} + (2 P_s)^M η`. -/
theorem cells_weight_le_of_Q (hq : 2 ≤ q) (hn : 1 ≤ n) {M m : ℕ} (J : Fin M → Finset (Fin n))
    (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) (hJc : ∀ b, (J b).card = m)
    (hm : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {a : ℕ} (S : Fin a → Edge n) {η : ℝ}
    (hS : ParErrLe (lawAvg (q := q) S) 1 1 η)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    (Rqc.cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) Finset.univ *
        chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re ≤
      (1 / 16 : ℝ) ^ M + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ M * η := by
  have hP : (0 : ℝ) < (((r + 1) * (r' + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r'))
  have h := PairAsg.re_trace_mul_cylProj_le_of_caps (by omega) hJd hJc hm hα
    (posSemidef_chanList (r + 1) (r' + 1) α (List.ofFn S) hρ.1)
    (fun B i j => latPair_weight_le_of_Q hq hn B i j S hS hρ hQ) Finset.univ ∅ (fun _ => ∅) 1
    (PairAsg.init (by omega) J m) (fun b _ => Finset.notMem_empty b)
  rw [one_mul, Finset.card_empty, zero_add, Finset.card_univ, Fintype.card_fin] at h
  refine h.trans (le_of_eq ?_)
  have e0 : 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) * (1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) = 1 / 16 := by
    rw [mul_one_div, mul_div_mul_right _ _ hP.ne']
    norm_num
  rw [mul_add, ← mul_pow, e0]

/-- **Lemma 9.1**: the weight after the cell pinching, for a list that starts with a seed `W`,
`tr(𝒫Φρ₀ (R − P)) ≤ τ` whenever `16^{-s} + (2 P_s)^s η ≤ τ`. -/
theorem cells_coh_weight_le (hq : 2 ≤ q) (hn : 1 ≤ n) (v : Fin n ≃ Fin n) {m s : ℕ} (hsm : s * m ≤ n)
    (hm : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {b : ℕ} (W : Fin b → Edge n) {η τ : ℝ}
    (hW : MErrLe (q := q) W η) (hτ0 : 0 ≤ τ)
    (hτ : (1 / 16 : ℝ) ^ s + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ s * η ≤ τ) (l : List (Edge n))
    {ρ0 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ0 : ρ0 ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (Rqc.famPinch (witQ (r + 1) (r' + 1) α v 0 m s) (chanList (r + 1) (r' + 1) α (List.ofFn W ++ l) ρ0) *
      (Rqc.cylProj (witQ (r + 1) (r' + 1) α v 0 m s) Finset.univ - pairProj r r' α)).trace.re ≤ τ := by
  have hq0 : 0 < q := by omega
  have e : List.ofFn W ++ l = List.ofFn (cat W l.get) := by
    rw [List.ofFn_fin_append, List.ofFn_get]
  have hS := (mErrLe_cat_right W l.get hW).1
  have hdisj : ∀ i j : Fin s, i ≠ j → Disjoint (witBlock v 0 m i) (witBlock v 0 m j) :=
    fun i j hij => disjoint_witBlock v 0 m fun h => hij (Fin.ext h)
  have hcard : ∀ i : Fin s, (witBlock v 0 m i).card = m := fun i => by
    have hsucc : ((i : ℕ) + 1) * m = (i : ℕ) * m + m := Nat.succ_mul i m
    have hle : ((i : ℕ) + 1) * m ≤ s * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)
    unfold witBlock
    rw [card_pathSitesV v (show 0 + ((i : ℕ) + 1) * m ≤ n by omega)]
    omega
  rw [e]
  exact (isProjFamily_witQ (r + 1) (r' + 1) α v 0 m s).weight_famPinch_le (conjTranspose_pairProj α)
    (pairProj_mul_self α) (fun i => pairProj_mul_latQ hq0 (witBlock v 0 m i))
    (fun Y => rangeProj_mul_chanList (isSectorIntertwiner_eprIso r r' α) (List.ofFn (cat W l.get)) Y)
    (fun Y => chanList_mul_rangeProj (isSectorIntertwiner_eprIso r r' α) (List.ofFn (cat W l.get)) Y) hτ0
    (fun ρ₀ h₀ hQ₀ => (cells_weight_le_of_Q hq hn (fun i : Fin s => witBlock v 0 m i) hdisj hcard hm hα
      (cat W l.get) hS h₀ hQ₀).trans hτ) hρ0

/-- **`CohStep` by cell pinching (Proposition C with Lemmas 9.1, 9.2).** If the cell pinchings of every `g`-sweep
cost at most `a` times the entropy increase (`WinCell`), and the weight budget `16^{-s} + (2 P_s)^s η ≤ τ ≤ 1/2`
holds with `h(τ) ≤ t`, then the coherence step holds after every list that starts with a seed `W`,
`m(ν_W) ≤ η`. -/
theorem cohStep_of_winCell {m s : ℕ} {a η τ t : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hsm : s * m ≤ n)
    (hm : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (hcell : WinCell n q g (r + 1) (r' + 1) m s a) {b : ℕ}
    (W : Fin b → Edge n) (hW : MErrLe (q := q) W η) (hτ0 : 0 ≤ τ)
    (hτ : (1 / 16 : ℝ) ^ s + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ s * η ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hτt : Real.binEntropy τ ≤ t) (l : List (Edge n)) {B : List (Edge n)} (hB : IsGSweep g B) :
    CohStep n q r r' a (List.ofFn W ++ l) B t := by
  intro β _ _ ρ0 hρ0 hpd0
  obtain ⟨v, hv⟩ := hcell B hB
  have hq0 : 0 < q := by omega
  have hρ := posDef_chanList (r + 1) (r' + 1) β (List.ofFn W ++ l ++ B) hpd0
  have htr : (chanList (r + 1) (r' + 1) β (List.ofFn W ++ l ++ B) ρ0).trace.re = 1 := by
    rw [trace_chanList]; exact hρ0.2
  have hw := cells_coh_weight_le hq hn v hsm hm hα W hW hτ0 hτ (l ++ B) hρ0
  rw [← List.append_assoc] at hw
  have h1 := (isProjFamily_witQ (r + 1) (r' + 1) β v 0 m s).Drel_pinch_le_sum_add_binEntropy
    (conjTranspose_pairProj β) (pairProj_mul_self β) (fun i => pairProj_mul_latQ hq0 (witBlock v 0 m i)) hρ htr
    hw hτ2
  have hpd1 := posDef_chanList (r + 1) (r' + 1) β (List.ofFn W ++ l) hpd0
  have htr1 : (chanList (r + 1) (r' + 1) β (List.ofFn W ++ l) ρ0).trace.re = 1 := by
    rw [trace_chanList]; exact hρ0.2
  have h2 := hv β _ hpd1 htr1
  rw [← chanList_append] at h2
  linarith

/-- **The cell step with the constants of `Designs/Model/MiddleWinStatement.lean`.** If `lvlS k θ` cells of `lvlM q k`
sites fit (`lvlS k θ · lvlM q k ≤ n`), then after a seed `W` with `m(ν_W) ≤ etaLvl k θ` and any list `l`, every
`g`-sweep `B` satisfies the coherence step with rate `lvlAc q k g Δ` and slack `midTmin k θ`. -/
theorem cohStep_cells (hq : 2 ≤ q) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hsm : lvlS k θ * lvlM q k ≤ n) (hrk : r + r' + 2 ≤ k) {b : ℕ}
    (W : Fin b → Edge n) (hW : MErrLe (q := q) W (etaLvl k θ)) (l : List (Edge n)) {B : List (Edge n)}
    (hB : IsGSweep g B) :
    CohStep n q r r' (lvlAc q k g Δ) (List.ofFn W ++ l) B (midTmin k θ) := by
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  have ht0 := (midTmin_pos (k := k) hθ).le
  have ht1 := midTmin_le_half (k := k) hθ hθ2
  have hcell : WinCell n q g (r + 1) (r' + 1) (lvlM q k) (lvlS k θ) (lvlAc q k g Δ) :=
    winCell_route (fun _ hB' => vPath_exists hn hB') (by omega) hΔ hgap (by omega) hpk two_le_lvlM hsm
  have hτ1 : midTmin k θ ^ 2 / 4 ≤ 1 / 2 := by nlinarith
  have hτt : Real.binEntropy (midTmin k θ ^ 2 / 4) ≤ midTmin k θ := by
    refine (binEntropy_le_two_sqrt (by positivity) (by linarith)).trans (le_of_eq ?_)
    rw [show midTmin k θ ^ 2 / 4 = (midTmin k θ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    ring
  exact cohStep_of_winCell hq (by omega) hsm (lvlM_spec_pairs hq hpk) (two_mul_pairs_le_pow_lvlM hq hpk) hcell
    W hW (by positivity) (lvl_weight_le hθ hpk) hτ1 hτt l hB

end StrongKDesign

end
