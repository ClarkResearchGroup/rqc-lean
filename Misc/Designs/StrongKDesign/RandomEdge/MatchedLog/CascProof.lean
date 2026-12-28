import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.RandomEdges.Cascade
import Designs.Strong.Additive.HigherMoments.RandomEdges.Design
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountTools
import Misc.Designs.Architectures.RandomEdges.Depth
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.MiddleAt
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Random edges of a graph with the constant `middleC q k`

`middleC q k` grows doubly exponentially in `k`. The main line has the same theorems with constants polynomial in `k`:
`randomEdgeMatchedLogPoly`, `randomEdgeMatchedDegAnyPoly`
(`Designs/Strong/Additive/HigherMoments/RandomEdges/PolynomialInK/Design.lean`) and `randomEdgeExpansionConstCasc`
(`Designs/Strong/Additive/HigherMoments/RandomEdges/GateCount.lean`).

## Main results

* **`randomEdgeMatchedLogConstCasc`**: `50 middleC q k (T₂ + (E/c) log n)` gates form a strong `θ`-approximate
  `k`-design, if `T₂` gates form a strong `θ`-approximate 2-design, `θ ≤ 1/4`.
* `randomEdgeMatchedDegAnyConstCasc`: `50 (16 D + 226) middleC q k T₂` gates at maximum degree at most `D`.
* `matchedLog_of_aFwdLe`, `matchedDegAny_of_aFwdLe`: the same from the parallel 2-error in every sector.
* `depthCasc_core`: the gate count from a seed in the sector `(1,1)`.
* `randomEdgeExpansion_middleC`, `randomEdgeExpansionDeg_middleC`: graphs with edge expansion at least `h`.

## Proof

The middle `matchedLog_middleK` at accuracy `β = θ² / (2 (4k + 2)²)` and `K = maKCasc k` gives forward `k`-error `β`
in every sector. The cascade lift `randomEdgeStrongOfParallel` with `j = 1` turns two halves of it into strong error
`(4k + 2) √(2β) = θ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-! ## The constant and the statements -/

/-- The constant `C(q, k)` of the theorems of this file. In the proofs the circuit is cut into
halves. If `T₂` gates form a strong 2-design with error `ε ≤ 1/4`, then
`middleC q k · (T₂ + (E/c)(log n + log (1/ε)))` gates are enough for one half; `E` is the number of edges and `c` the
edge connectivity. The number `(q − 1)² / (q² + 1)` is the infimum, over all lengths, of the spectral gap of the path
Hamiltonian `∑ᵢ (1 − Pᵢ)`, where `Pᵢ` averages `k` copies over a Haar gate on the sites `i, i + 1`. The constant is
explicit but very large, and it grows very fast with `k`: for `q = 2` it is about `5.5 · 10²¹` at `k = 2` and
`6.5 · 10¹⁰¹` at `k = 5`. -/
def middleC (q k : ℕ) : ℝ := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k) + 1

/-- **From a 2-design to a `k`-design, with an additional term `(E/c) log n`.** Let `c` be the edge connectivity of
the connected graph `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` form a strong `θ`-approximate 2-design,
then every `T ≥ 50 · middleC q k · (T₂ + (E/c) log n)` of them form a strong `θ`-approximate `k`-design. -/
def RandomEdgeMatchedLogConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ →
      50 * middleC q k * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k θ

/-- **From a 2-design to a `k`-design at bounded degree.** For maximum degree at most `D` and `θ ≤ 1/4`: if
`T₂` uniformly random edges of `G` form a strong `θ`-approximate 2-design, then every
`T ≥ 50 · (16 D + 226) · middleC q k · T₂` of them form a strong `θ`-approximate `k`-design. -/
def RandomEdgeMatchedDegAnyConstCasc : Prop :=
  ∀ (q k D : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → MaxDegLe G D →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ → 50 * (16 * (D : ℝ) + 226) * middleC q k * (T₂ : ℝ) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k θ

/-! ## The matched theorems -/

theorem middleC_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < middleC q k := by
  have h := (matchedLog_middleK hq hk (pathGapGe_value_pos hq) (pathGapGe_value hq k)
    (maKCasc_nonneg k)).1
  unfold middleC
  linarith

/-- **Matched reduction from the parallel 2-error, additive `log n`.** If `T₂` random edges have parallel error at most
`θ ≤ 1/4` in every sector `p + p' ≤ 2`, then `T ≥ 50 · middleC q k · (T₂ + (E/c) log n)` have strong `k`-error at
most `θ`. -/
theorem matchedLog_of_aFwdLe (q k : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (T₂ T : ℕ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hconn : G.Connected)
    (hc : IsMinCut G c) (hA2 : AFwdLe (iidLawW n q (reW G) T₂) 2 θ)
    (hT : 50 * middleC q k * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T) :
    SErrLe (iidLawW n q (reW G) T) k θ := by
  obtain ⟨hC, hmid⟩ := matchedLog_middleK hq hk (pathGapGe_value_pos hq) (pathGapGe_value hq k)
    (maKCasc_nonneg k)
  unfold middleC at hT
  set C := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k)
  obtain ⟨hc1, hcE, -⟩ := hc.bounds hconn
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hX : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (reE G : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have hWΛ : 0 ≤ (reE G : ℝ) / c * Real.log n := mul_nonneg (by linarith) (ma_log_n_nonneg n)
  rcases hn.eq_or_lt with h2 | h3
  · -- two sites: one gate is Haar
    subst h2
    have hT2 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl hw0 hw1 (by linarith) (hA2 2 0 (by omega))
    have h5 : ((1 : ℕ) : ℝ) ≤ T := by
      refine le_trans ?_ hT
      rw [Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    exact ApproxDesign.sErrLe_iidLawW_of_isStrongDesign hw0
      (mc_two_sites hw0 hw1 hθ.le (by exact_mod_cast h5)).isStrongDesign
  · have hlow : 1 / 24 * ((reE G : ℝ) / c) * Real.log (1 / θ) ≤ T₂ := by
      obtain ⟨-, A, hA, hA', hcard⟩ := hc
      exact graph_log_lower_of_parErrLe hq h3 hA hA' hcard hθ4 (hA2 2 0 (by omega))
    obtain ⟨hβ0, hβθ, hβlog, hβ⟩ := casc_beta_facts hθ hθ4 k
    set β : ℝ := θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)
    set W : ℝ := (reE G : ℝ) / c with hWdef
    set S : ℝ := (T₂ : ℝ) + W * (Real.log n + Real.log (1 / θ)) with hSdef
    have hWX : 1 ≤ W * Real.log (1 / θ) := one_le_mul_of_one_le_of_one_le hW hX
    have hT₂0 : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
    have hSe : S = T₂ + W * Real.log n + W * Real.log (1 / θ) := by rw [hSdef]; ring
    have hS1 : 1 ≤ S := by linarith
    have hS25 : S ≤ 25 * (T₂ + W * Real.log n) := by linarith
    have hM : AFwdLe (iidLawW n q (reW G) ⌈C * S⌉₊) k β :=
      hmid n c θ β G T₂ _ hn hθ hθ4 hβ0 hβθ hβlog hconn hc.1 hc1 hcE (hA2 1 1 (by omega)) (Nat.le_ceil _)
    have h2M : 2 * (1 * ⌈C * S⌉₊) ≤ T := by
      have h1 := ma_ceil_le (le_refl (C * S)) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hS25 (by linarith : 0 ≤ C + 1)
      have h4 : ((2 * (1 * ⌈C * S⌉₊) : ℕ) : ℝ) ≤ T := by
        refine le_trans ?_ hT
        push_cast
        linarith
      exact_mod_cast h4
    have h1T : 1 ≤ T := by
      have h5 := one_le_of_parErrLe hq hn hw0 hw1 (by linarith only [hβθ, hθ4]) (hM 2 0 (by omega))
      omega
    have h := randomEdgeStrongOfParallel n q k (reW G) hw0 hw1 _ 1 T β le_rfl h1T hM h2M
    rw [hβ] at h
    exact ApproxDesign.sErrLe_iidLawW_of_isStrongDesign hw0 h.isStrongDesign

/-- **Matched reduction from the parallel 2-error at any bounded degree.** -/
theorem matchedDegAny_of_aFwdLe (q k D : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (T₂ T : ℕ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hconn : G.Connected)
    (hD : MaxDegLe G D) (hA : AFwdLe (iidLawW n q (reW G) T₂) 2 θ)
    (hT : 50 * (16 * (D : ℝ) + 226) * middleC q k * (T₂ : ℝ) ≤ T) : SErrLe (iidLawW n q (reW G) T) k θ := by
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  refine matchedLog_of_aFwdLe q k hq hk n c θ G T₂ T hn hθ hθ4 hconn hc hA (le_trans ?_ hT)
  have h := mul_le_mul_of_nonneg_left (ml_div_mul_log_le_of_aFwdLe hq hn hconn hc hD hθ hθ4 hA) (middleC_pos hq hk).le
  linarith only [h]

/-- **Matched reduction through the cascade, additive `log n`.** -/
theorem randomEdgeMatchedLogConstCasc : RandomEdgeMatchedLogConstCasc := by
  intro q k hq hk n c θ G _ T₂ T hn hθ hθ4 hconn hc hS hT
  exact (ApproxDesign.isStrongDesign_reW_iff hn hconn T k _).2
    (matchedLog_of_aFwdLe q k hq hk n c θ G T₂ T hn hθ hθ4 hconn hc
      (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS) hT)

/-- **Matched reduction through the cascade at any bounded degree.** -/
theorem randomEdgeMatchedDegAnyConstCasc : RandomEdgeMatchedDegAnyConstCasc := by
  intro q k D hq hk n θ G _ T₂ T hn hθ hθ4 hconn hD hS hT
  exact (ApproxDesign.isStrongDesign_reW_iff hn hconn T k _).2
    (matchedDegAny_of_aFwdLe q k D hq hk n θ G T₂ T hn hθ hθ4 hconn hD
      (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS) hT)

/-! ## The gate counts -/

variable {n q k : ℕ}

/-- **Strong `k`-error `θ` from a `(1,1)`-sector seed at accuracy `θ`.** With `C = mlMidCK q k ((q − 1)² / (q² + 1))
(maKCasc k)`, `T ≥ 2 (C + 1) (T₂ + (E/c) (log n + log (1/θ)))` gates have strong `k`-error at most `θ`. -/
theorem depthCasc_core (hq : 2 ≤ q) (hk : 2 ≤ k) :
    0 < mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k) ∧
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      ParErrLe (iidLawW n q (reW G) T₂) 1 1 θ →
      2 * (mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k) + 1) *
          ((T₂ : ℝ) + (reE G : ℝ) / c * (Real.log n + Real.log (1 / θ))) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ := by
  obtain ⟨hC, hmid⟩ := matchedLog_middleK hq hk (pathGapGe_value_pos hq) (pathGapGe_value hq k)
    (maKCasc_nonneg k)
  refine ⟨hC, ?_⟩
  intro n c θ G _ T₂ T hn hθ hθ4 hconn hc hseed hT
  obtain ⟨hβ0, hβθ, hβK, hβe⟩ := casc_beta_facts hθ hθ4 k
  obtain ⟨hc1, hcE, -⟩ := hc.bounds hconn
  have hE := reE_pos hn hconn
  have hw0 := reW_nonneg G
  have hw1 := sum_reW hE
  have hΛ := ma_log_n_nonneg n
  have hL := ma_log_four_le hθ hθ4
  obtain ⟨l1, -⟩ := ma_log_four
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW1 : 1 ≤ (reE G : ℝ) / c := by
    rw [one_le_div hc0]
    exact_mod_cast hcE
  have hT₂ : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have hS1 : 1 ≤ (T₂ : ℝ) + (reE G : ℝ) / c * (Real.log n + Real.log (1 / θ)) := by
    have h1 : 1 ≤ (reE G : ℝ) / c * (Real.log n + Real.log (1 / θ)) :=
      one_le_mul_of_one_le_of_one_le hW1 (by linarith only [hΛ, hL, l1])
    linarith only [h1, hT₂]
  set C := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k)
  set S : ℝ := (T₂ : ℝ) + (reE G : ℝ) / c * (Real.log n + Real.log (1 / θ)) with hS
  set β : ℝ := θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)
  have hF := hmid n c θ β G T₂ ⌈C * S⌉₊ hn hθ hθ4 hβ0 hβθ hβK hconn hc.1 hc1 hcE hseed (Nat.le_ceil _)
  have hCS : 0 ≤ C * S := (mul_pos hC (by linarith only [hS1])).le
  have h1 : (⌈C * S⌉₊ : ℝ) ≤ C * S + 1 := (Nat.ceil_lt_add_one hCS).le
  have h2 : ((2 * (1 * ⌈C * S⌉₊) : ℕ) : ℝ) ≤ T := by
    push_cast
    linarith only [h1, hS1, hT]
  have h2' : 2 * (1 * ⌈C * S⌉₊) ≤ T := by exact_mod_cast h2
  have h1T : 1 ≤ T := by
    have h5 := one_le_of_parErrLe hq hn hw0 hw1 (by linarith only [hβθ, hθ4]) (hF 2 0 (by omega))
    omega
  have h := randomEdgeStrongOfParallel n q k (reW G) hw0 hw1 ⌈C * S⌉₊ 1 T β le_rfl h1T hF h2'
  rw [hβe] at h
  exact ApproxDesign.sErrLe_iidLawW_of_isStrongDesign hw0 h.isStrongDesign

/-- **Strong `k`-designs from random edges of a graph with edge expansion at least `h`**:
`350 middleC q k (E/h) log (n/ε)` gates. -/
theorem randomEdgeExpansion_middleC (hq : 2 ≤ q) (hk : 2 ≤ k) :
    ∀ (n : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      350 * middleC q k * ((reE G : ℝ) / h * Real.log (n / ε)) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k ε := by
  intro n h ε G _ T hn hh hexp hε hε1 hT
  obtain ⟨hC, hcore⟩ := depthCasc_core hq hk
  have hs := one_le_exSeedC q
  unfold middleC at hT
  set C := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k)
  have hconn := me_connected hn hh hexp
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  obtain ⟨-, hhE, hW⟩ := ex_cut_bounds hn hh hexp hc
  have hE := reE_pos hn hconn
  have hΛ := ma_log_n_nonneg n
  have hθ0 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hθ1 : min ε (1 / 4) ≤ 1 := (min_le_left _ _).trans hε1
  have hθ4 : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hS := (k2_iidLawW_reW hq hn hh hconn hexp hθ0 hθ1 (le_refl (reT2 n q (reE G) h (min ε (1 / 4))))).2
  refine (ApproxDesign.isStrongDesign_reW_iff hn hconn T k ε).2
    (sErrLe_mono (hcore n c _ G _ T hn hθ0 hθ4 hconn hc hS (le_trans ?_ hT)) (min_le_left _ _))
  have b1 := ex_reT2_le (q := q) hn hE hh hhE hθ0 hθ1
  have b2 := ex_log_le hn hε hε1
  have hW0 : 0 ≤ (reE G : ℝ) / h := by positivity
  have b3 := b1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 hW0)
    (by linarith only [hs] : 0 ≤ exSeedC q))
  have hX : 0 ≤ Real.log (1 / min ε (1 / 4)) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le.trans (ma_log_four_le hθ0 hθ4)
  have b4 : (reE G : ℝ) / c * (Real.log n + Real.log (1 / min ε (1 / 4))) ≤
      reE G / h * (5 * Real.log (n / ε)) :=
    mul_le_mul hW (by linarith only [b2]) (by linarith only [hΛ, hX]) hW0
  have hsum : (reT2 n q (reE G) h (min ε (1 / 4)) : ℝ) +
      (reE G : ℝ) / c * (Real.log n + Real.log (1 / min ε (1 / 4))) ≤
      5 * (exSeedC q + 1) * ((reE G : ℝ) / h * Real.log (n / ε)) := by
    linarith only [b3, b4]
  have h34 : exSeedC q = 34 := rfl
  have := mul_le_mul_of_nonneg_left hsum (by linarith only [hC] : (0 : ℝ) ≤ 2 * (C + 1))
  rw [h34] at this
  linarith only [this]

/-- **Bounded degree and edge expansion**: `350 middleC q k (d/h) n log (n/ε)` gates. -/
theorem randomEdgeExpansionDeg_middleC (hq : 2 ≤ q) (hk : 2 ≤ k) :
    ∀ (n d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      350 * middleC q k * ((d : ℝ) / h * (n * Real.log (n / ε))) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k ε := by
  intro n d h ε G _ T hn hh hdeg hexp hε hε1 hT
  have hC : 0 < 350 * middleC q k := mul_pos (by norm_num) (middleC_pos hq hk)
  have H := randomEdgeExpansion_middleC hq hk
  refine H n h ε G T hn hh hexp hε hε1 (le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hT)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h1 : (reE G : ℝ) ≤ d * n := by
    have h2 : reE G ≤ d * n := by
      have := two_mul_reE_le hdeg
      rw [mul_comm d n]
      omega
    exact_mod_cast h2
  calc (reE G : ℝ) / h * Real.log (n / ε) ≤ d * n / h * Real.log (n / ε) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hh.le) hL
    _ = d / h * (n * Real.log (n / ε)) := by ring

end StrongKDesign

end
