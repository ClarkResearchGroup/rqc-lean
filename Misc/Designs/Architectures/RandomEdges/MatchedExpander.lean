import Misc.Designs.Architectures.RandomEdges.MatchedConstArith
import Misc.Designs.Architectures.RandomEdges.MatchedExpanderStatement
import Misc.Designs.Architectures.RandomEdges.MatchedFree
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongDesign.RandomEdge.StrongStatement
import Misc.Designs.StrongKDesign.RandomEdge.Exp.IidK2W
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountTools
import Misc.Designs.Architectures.RandomEdges.Depth
import Misc.Designs.Architectures.RandomEdges.DepthStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Misc.Designs.StrongKDesign.RandomEdge.Matched.Convert
import Misc.Designs.StrongKDesign.Recursion
import Misc.Designs.StrongKDesign.RandomEdge.Exp.SandwichW
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.Counts
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.SeedLower
import Misc.Designs.StrongKDesign.RandomEdge.Exp.IntervalW
import Misc.Designs.Architectures.RandomEdges.MatchedExpanderLower

/-!
# Matched strong additive reduction on expanders and the complete graph: proofs

Proofs of the propositions of `Misc/Designs/Architectures/RandomEdges/MatchedExpanderStatement.lean`. `E` is the number of
edges, `h` the edge expansion, `d` the maximum degree, `d ≤ A h`.

* **Edge connectivity.** A set of sites or its complement has at most `n/2` sites, so every cut has at least `h`
  edges (`me_le_cut`), and the edge connectivity `c` is at least `h`. In particular `G` is connected.
* **Upper bound at accuracy `1/4`** (`me_mid`): the sparsest-cut 2-design seed (`me_sparsestT2_le`) at accuracy
  polynomial in `1/n`, then the middle theorem on a `c`-edge-connected graph, take at most `meMid (E/h) (log n + 1)`
  gates.
* **Lower bound** (`me_lower`, `Misc/Designs/Architectures/RandomEdges/MatchedExpanderLower.lean`): the bound
  `(E/(4d)) (log n − 9) ≤ T₂` from sites of low degree and `E (diam G + log 4) ≤ 36 d T₂` give
  `(E/d) (log n + 1) ≤ 202 T₂` for `n ≥ 3`. On two sites one gate is Haar.
* **Smaller `θ`**: repetition of the forward error (`mc_amplify`) for the middle blocks and of the parallel 2-error
  for the 2-design blocks, then `sErrLe_iidLawW_of_blocks`.

## Main results

* `randomEdgeMatchedExpander`, `randomEdgeMatchedExpanderConst`, `randomEdgeMatchedExpanderSame`;
* `randomEdgeMatchedComplete`, `randomEdgeMatchedCompleteConst`;
* `randomEdgeMatchedExpanderExConst`, `randomEdgeMatchedAllToAllExConst`: the reduction from accuracy `1/4` with the
  explicit constant `matchedExpanderC q k A`, from the forward `k`-error `1/4` of `forward_quarter`;
* `randomEdgeMatchedExpanderEx`, `randomEdgeMatchedAllToAllEx`: the same with existential constants.
-/

noncomputable section

namespace StrongKDesign

section

open StrongDesign

variable {n q k d : ℕ} {Δ θ h A : ℝ}

/-! ## Assembly -/

theorem me_maEps1_reps (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hk : 3 ≤ k) :
    (maReps (1 / 4) (maEps1 θ k) : ℝ) ≤ 15 * 2 ^ (k - 1) * Real.log (1 / θ) := by
  obtain ⟨l1, -⟩ := ma_log_four
  have hL := ma_log_four_le hθ hθ4
  have hb := log_maEps1_le hθ hθ4 hk
  have h2 : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  have h3 : 1 ≤ 2 ^ (k - 1) * Real.log (1 / θ) := one_le_mul_of_one_le_of_one_le h2 (by linarith)
  have h := maReps_le (θ := 1 / 4) (by norm_num) le_rfl (by linarith) hb
  rw [me_log_quarter] at h
  have h4 : 2 * (5 * 2 ^ (k - 1) * Real.log (1 / θ)) / Real.log 4 ≤ 2 * (5 * 2 ^ (k - 1) * Real.log (1 / θ)) :=
    div_le_self (by linarith) (by linarith)
  linarith

/-- The assembly from a forward `k`-error `1/4` after `T₁ ≤ M T₂` gates and a strong 2-error `1/4` after `T₂`. -/
theorem me_assemble {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hk : 3 ≤ k) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) {T₁ T₂ T : ℕ} {M : ℝ} (hA : AFwdLe (iidLawW n q w T₁) k (1 / 4))
    (hA2 : AFwdLe (iidLawW n q w T₂) 2 (1 / 4)) (hM : (T₁ : ℝ) ≤ M * T₂)
    (hT : (((k : ℝ) - 1) * (15 * 2 ^ k) + ((k : ℝ) - 2) * (3 * maK k * M)) * Real.log (1 / θ) * T₂ ≤ T) :
    SErrLe (iidLawW n q w T) k θ := by
  have hk0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have hk1 : kTheta 136 θ k ≤ 1 / 4 := (kTheta_le_self hθ hθ4 k).trans hθ4
  obtain ⟨TM, hTM, hAM⟩ := mc_amplify hw0 hw1 (by norm_num) le_rfl hk0 hk1 hA
  have he0 := maEps1_pos hθ hθ4 k
  have he1 : maEps1 θ k < 1 := maEps1_lt_one hθ hθ4 k
  have h2 : AFwdLe (iidLawW n q w (maReps (1 / 4) (maEps1 θ k) * T₂)) 2 (maEps1 θ k) := fun p p' hp =>
    parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 (hA2 p p' hp)
      (one_le_maReps (by norm_num) le_rfl he0 he1) le_rfl) (maReps_spec (by norm_num) le_rfl he0 le_rfl)
  obtain ⟨l1, -⟩ := ma_log_four
  have hL := ma_log_four_le hθ hθ4
  have hL0 : 0 < Real.log (1 / θ) := by linarith
  have hT0 : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hθ (by linarith)
    (TL := 2 * (maReps (1 / 4) (maEps1 θ k) * T₂)) (TM := TM) (fun m hm => ?_) (fun m hm => ?_) ?_
  · exact sErrLe_mono (sErrLe_two_iidLawW_of_aFwdLe_at hw0 hw1 (aFwdLe_mono_k h2 (by omega)) h2 (by omega))
      (maEps1_level hθ hθ4 k)
  · exact aFwdLe_iidLawW_of_le hw0 hw1 hAM (by omega)
  · have c1 : ((2 * (maReps (1 / 4) (maEps1 θ k) * T₂) : ℕ) : ℝ) ≤ 15 * 2 ^ k * (Real.log (1 / θ) * T₂) := by
      have e2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have := mul_le_mul_of_nonneg_right (me_maEps1_reps hθ hθ4 hk) hT0
      rw [e2]
      push_cast
      linarith
    have c2 : (TM : ℝ) ≤ 3 * maK k * M * (Real.log (1 / θ) * T₂) := by
      have hK := maK_ge_one k
      have a1 : Real.log (1 / kTheta 136 θ k) / Real.log (1 / (1 / 4 : ℝ)) ≤ maK k * Real.log (1 / θ) := by
        rw [me_log_quarter]
        refine (div_le_self ?_ (by linarith)).trans (log_kTheta_le hθ hθ4 k)
        linarith [le_log_kTheta hθ hθ4 k]
      calc (TM : ℝ) ≤ _ := hTM
        _ ≤ 3 * (maK k * Real.log (1 / θ)) * T₁ :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ ≤ 3 * (maK k * Real.log (1 / θ)) * (M * T₂) := mul_le_mul_of_nonneg_left hM (by positivity)
        _ = _ := by ring
    have c3 := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ (k : ℝ) - 1)
    have c4 := mul_le_mul_of_nonneg_left c2 (by linarith : 0 ≤ (k : ℝ) - 2)
    have c5 : (((k - 1) * (2 * (maReps (1 / 4) (maEps1 θ k) * T₂)) + (k - 2) * TM : ℕ) : ℝ) ≤ T := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul (k - 2), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      refine le_trans ?_ hT
      push_cast at c3 ⊢
      linarith
    exact_mod_cast c5

end

open StrongDesign

variable {n q k d : ℕ} {Δ θ h A : ℝ}

/-! ## The middle at accuracy `1/4` -/

theorem meSeed_ge_one (hq : 2 ≤ q) : 1 ≤ meSeed q k Δ := by
  have := maCeta_ge (k := k) (Δ := Δ) hq
  have h1 : 0 ≤ (((3 * (q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) ^ 2 + 4 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2) *
      (5 + 2 * maCeta q k Δ) := by positivity
  unfold meSeed
  linarith

theorem meMid_ge_one (hq : 2 ≤ q) (hΔ : 0 < Δ) : 1 ≤ meMid q k Δ := by
  have h1 := meSeed_ge_one (k := k) (Δ := Δ) hq
  have h2 := maB_ge_one (k := k) hq hΔ
  unfold meMid
  linarith

/-- The sparsest-cut threshold at accuracy `η` with `log (1/η) ≤ 2 C (log n + 1)`, in units of
`(E/h) (log n + 1)`. -/
theorem me_sparsestT2_le (hn : 2 ≤ n) {E : ℕ} (hE : 0 < E) (hh : 0 < h) (hhE : h ≤ E) {η C : ℝ} (hη : 0 < η)
    (hC : 0 ≤ C) (hl : Real.log (1 / η) ≤ 2 * C * (Real.log n + 1)) :
    (⌈max (randMixedTime n q (reChat n E h) η) (randSameTime n q (reChat n E h) η)⌉₊ : ℝ) ≤
      ((((3 * (q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) ^ 2 + 4 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2) *
        (5 + 2 * C) + 1) * ((E : ℝ) / h * (Real.log n + 1)) := by
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hΛ := ma_log_n_nonneg n
  have hW : 1 ≤ (E : ℝ) / h := by rwa [one_le_div hh]
  set P : ℝ := ((3 * (q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) ^ 2 with hP
  set R : ℝ := (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 with hR
  have hP0 : 0 ≤ P := sq_nonneg _
  have hR0 : 0 ≤ R := sq_nonneg _
  set S : ℝ := Real.log n + 1 with hS
  have hS1 : 1 ≤ S := by linarith
  set W : ℝ := (E : ℝ) / h with hWd
  have hCS : 0 ≤ C * S := mul_nonneg hC (by linarith)
  have hWS : 1 ≤ W * S := one_le_mul_of_one_le_of_one_le hW hS1
  have hX : 0 ≤ W * ((5 + 2 * C) * S) := by positivity
  have h1 : randMixedTime n q (reChat n E h) η ≤ P * (W * ((5 + 2 * C) * S)) := by
    have e : randMixedTime n q (reChat n E h) η = P * (W * (3 * Real.log n + Real.log (1 / η))) := by
      unfold randMixedTime reChat
      rw [← hP, hWd]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) hP0
    linarith
  have h2 : randSameTime n q (reChat n E h) η ≤ 4 * R * (W * ((5 + 2 * C) * S)) := by
    have hlog : Real.log (35 * n / η) ≤ (5 + 2 * C) * S := by
      rw [show 35 * (n : ℝ) / η = 35 * n * (1 / η) by ring, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hn0.ne']
      linarith [me_log_35]
    have hc : 1 / (reChat n E h * ((n : ℝ) - 1)) ≤ 2 * W := by
      have hn1 : 0 < (n : ℝ) - 1 := by linarith
      have e : 1 / (reChat n E h * ((n : ℝ) - 1)) = n / (n - 1) * W := by
        unfold reChat
        rw [hWd]
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [div_le_iff₀ hn1]
      linarith
    have hpos : 0 ≤ 1 / (reChat n E h * ((n : ℝ) - 1)) := by
      have := reChat_pos (n := n) hh (by omega) hE
      have hn1 : 0 < (n : ℝ) - 1 := by linarith
      positivity
    have hY : 0 ≤ (5 + 2 * C) * S := by positivity
    calc randSameTime n q (reChat n E h) η
        = 2 * R * (Real.log (35 * n / η) * (1 / (reChat n E h * ((n : ℝ) - 1)))) := by
          unfold randSameTime
          rw [← hR]
          ring
      _ ≤ 2 * R * ((5 + 2 * C) * S * (2 * W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hlog hc hpos hY) (by linarith)
      _ = _ := by ring
  have m1 := mul_nonneg hP0 hX
  have m2 := mul_nonneg hR0 hX
  refine (ma_ceil_le (max_le (h1.trans (by linarith)) (h2.trans (by linarith)) :
    _ ≤ (P + 4 * R) * (W * ((5 + 2 * C) * S))) (by positivity)).trans ?_
  linarith

/-- **Forward error `1/4` on an expander**: `meMid (E/h) (log n + 1)` gates. -/
theorem me_mid {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hΔ : 0 < pathGap q k) (hh : 0 < h) (hexp : EdgeExpansionGe G h) :
    ∃ T₁ : ℕ, (T₁ : ℝ) ≤ meMid q k (pathGap q k) * ((reE G : ℝ) / h * (Real.log n + 1)) ∧
      AFwdLe (iidLawW n q (reW G) T₁) k (1 / 4) := by
  have hconn := me_connected hn hh hexp
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  obtain ⟨hc1, hcE, hcn⟩ := hc.bounds hconn
  have hhc : h ≤ c := by
    obtain ⟨-, S, hS, hS', hcard⟩ := hc
    rw [← hcard]
    exact me_le_cut hh.le hexp hS hS'
  have hE := reE_pos hn hconn
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hhE : h ≤ reE G := hhc.trans (by exact_mod_cast hcE)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hΛ := ma_log_n_nonneg n
  obtain ⟨l1, l2⟩ := ma_log_four
  have hx : 1 ≤ Real.log (1 / (1 / 4 : ℝ)) := by rw [me_log_quarter]; linarith
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  set Δ := pathGap q k with hΔd
  have hC := maCeta_ge (k := k) (Δ := Δ) hq
  have hη := rsEtaMid_pos (n := n) hq hk hn hΔ h4 hx
  have hη1 := rsEtaMid_lt_one (n := n) (Δ := Δ) hq hk hn h4 le_rfl
  have hlη : Real.log (1 / rsEtaMid n q k Δ (1 / 4)) ≤ 2 * maCeta q k Δ * (Real.log n + 1) := by
    have h1 := (Real.le_log_iff_exp_le hη).mpr (rsEtaMid_ge_exp hq hk hn hΔ h4 hx)
    rw [me_log_quarter] at h1
    rw [one_div, Real.log_inv]
    have h2 : maCeta q k Δ * (Real.log n + Real.log 4) ≤ maCeta q k Δ * (2 * (Real.log n + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  set T₀ : ℕ := ⌈max (randMixedTime n q (reChat n (reE G) h) (rsEtaMid n q k Δ (1 / 4)))
    (randSameTime n q (reChat n (reE G) h) (rsEtaMid n q k Δ (1 / 4)))⌉₊ with hT₀
  have hseed := (k2_iidLawW hq hn (reW_nonneg G) (sum_reW hE) (reChat_pos hh (by omega) hE) (reChat_cut_le hexp)
    hη hη1.le (le_refl T₀)).2
  refine ⟨T₀ + rcNmid n q k (reE G) c Δ (1 / 4), ?_,
    randomEdgeCutMiddleAll n q k c _ G _ _ hn hq hk h4 (by norm_num) hconn hc.1 hseed le_rfl⟩
  have b1 := me_sparsestT2_le (q := q) hn hE hh hhE hη (by linarith : 0 ≤ maCeta q k Δ) hlη
  rw [← hT₀] at b1
  have hA := maA_ge (q := q) (k := k) (Δ := Δ)
  have b2 := rcNmid_le (k := k) hq hk hn hΔ hc1 hcE hcn h4 hx (by
    rw [me_log_quarter]
    have : 0 ≤ (n : ℝ) / (2 * maA q k Δ) := by positivity
    linarith)
  rw [me_log_quarter] at b2
  have hB := maB_ge_one (k := k) hq hΔ
  have w1 : (reE G : ℝ) / c ≤ reE G / h := div_le_div_of_nonneg_left hE0.le hh hhc
  have w2 : (reE G : ℝ) / n ≤ reE G / h :=
    (div_le_div_of_nonneg_left hE0.le hc0 (by exact_mod_cast hcn)).trans w1
  have hW0 : 0 ≤ (reE G : ℝ) / h := by positivity
  have b3 : (reE G : ℝ) / c * (Real.log n + Real.log 4) + (reE G : ℝ) * Real.log 4 ^ 2 / n ≤
      4 * ((reE G : ℝ) / h * (Real.log n + 1)) := by
    have e1 : (reE G : ℝ) / c * (Real.log n + Real.log 4) ≤ reE G / h * (Real.log n + 14 / 10) :=
      mul_le_mul w1 (by linarith) (by linarith) hW0
    have e2 : (reE G : ℝ) * Real.log 4 ^ 2 / n ≤ reE G / h * 2 := by
      rw [mul_div_right_comm]
      exact mul_le_mul w2 (by nlinarith) (by positivity) hW0
    have e3 := mul_nonneg hW0 hΛ
    linarith
  have b4 := b2.trans (mul_le_mul_of_nonneg_left b3 (by linarith : 0 ≤ maB q k Δ))
  unfold meMid meSeed
  push_cast
  linarith

/-! ## Assembly -/

/-- The reduction with half of the constant `meF`. -/
theorem me_half {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {T₂ T : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k)
    (hΔ : 0 < pathGap q k) (hh : 0 < h) (hdeg : MaxDegLe G d) (hexp : EdgeExpansionGe G h) (hdA : (d : ℝ) ≤ A * h)
    (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hS : SErrLe (iidLawW n q (reW G) T₂) 2 (1 / 4))
    (hT : meF q k (pathGap q k) A / 2 * Real.log (1 / θ) * T₂ ≤ T) : SErrLe (iidLawW n q (reW G) T) k θ := by
  have hconn := me_connected hn hh hexp
  have hE := reE_pos hn hconn
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hw0 := reW_nonneg G
  have hw1 := sum_reW hE
  have hA2 : AFwdLe (iidLawW n q (reW G) T₂) 2 (1 / 4) := aFwdLe_iidLawW_of_sErrLe (by omega) hS
  have hd : 0 < d := by
    have hx : ({⟨0, by omega⟩} : Finset (Fin n)).card = 1 := Finset.card_singleton _
    have h1 := hexp {⟨0, by omega⟩} (by omega) (by omega)
    rw [hx, Nat.cast_one, mul_one] at h1
    have h2 : 0 < (SetChain.bd G {⟨0, by omega⟩}).card := by exact_mod_cast hh.trans_le h1
    obtain ⟨p, hp⟩ := Finset.card_pos.1 h2
    refine lt_of_lt_of_le (Finset.card_pos.2 ⟨p.2, ?_⟩) (hdeg p.1)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (SetChain.mem_bd.1 hp).2.2⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hA0 : 0 < A := pos_of_mul_pos_left (hd0.trans_le hdA) hh.le
  have hMid := meMid_ge_one (k := k) hq hΔ
  have hK := maK_ge_one k
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have hF : meF q k (pathGap q k) A / 2 =
      ((k : ℝ) - 1) * (15 * 2 ^ k) + ((k : ℝ) - 2) * (3 * maK k * (202 * A * meMid q k (pathGap q k))) := by
    unfold meF
    ring
  rw [hF] at hT
  rcases hn.eq_or_lt with rfl | hn3
  · have h1 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl hw0 hw1 (by norm_num) (hA2 2 0 (by omega))
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h3 : 1 ≤ ((k : ℝ) - 1) * (15 * 2 ^ k) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have h4 : 0 ≤ ((k : ℝ) - 2) * (3 * maK k * (202 * A * meMid q k (pathGap q k))) := by
      have : 0 ≤ (k : ℝ) - 2 := by linarith
      positivity
    have h5 := (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hL) h1).trans hT
    exact ApproxDesign.sErrLe_iidLawW_of_isStrongDesign hw0
      (mc_two_sites hw0 hw1 hθ.le (by exact_mod_cast h5)).isStrongDesign
  · obtain ⟨T₁, hT1, hA⟩ := me_mid hq (by omega) hn hΔ hh hexp
    refine me_assemble hw0 hw1 hk hθ hθ4 hA hA2 (hT1.trans ?_) hT
    have hlow := me_lower hq hn3 hconn hd hdeg hA2
    have hΛ := ma_log_n_nonneg n
    have h1 : (reE G : ℝ) / h ≤ A * (reE G / d) := by
      rw [mul_div_assoc', div_le_div_iff₀ hh hd0]
      have := mul_le_mul_of_nonneg_left hdA hE0.le
      linarith
    have h2 : (reE G : ℝ) / h * (Real.log n + 1) ≤ A * (202 * T₂) := by
      refine (mul_le_mul_of_nonneg_right h1 (by linarith)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlow hA0.le
    calc _ ≤ meMid q k (pathGap q k) * (A * (202 * T₂)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring

theorem meF_nonneg (hq : 2 ≤ q) (hk : 3 ≤ k) (hΔ : 0 < Δ) (hA : 0 ≤ A) : 0 ≤ meF q k Δ A := by
  have hMid := meMid_ge_one (k := k) hq hΔ
  have hK := maK_ge_one k
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 ≤ (k : ℝ) - 1 := by linarith
  have h2 : 0 ≤ (k : ℝ) - 2 := by linarith
  unfold meF
  positivity

theorem me_A_nonneg (hh : 0 < h) (hdA : (d : ℝ) ≤ A * h) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg d).trans hdA) hh

/-- **Matched strong additive reduction on expanders, every accuracy `θ ≤ 1/4`.** -/
theorem randomEdgeMatchedExpander : RandomEdgeMatchedExpander := by
  intro n q k d h A θ G _ T₂ T hn hq hk hh hdeg hexp hdA hθ hθ4 hS hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine me_half hn hq hk hΔ hh hdeg hexp hdA hθ hθ4 hS (le_trans ?_ hT)
  have hL : 0 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have hF := meF_nonneg hq hk hΔ (me_A_nonneg hh hdA)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hL) (Nat.cast_nonneg _)

/-- **Matched strong additive reduction on expanders, constant accuracy.** -/
theorem randomEdgeMatchedExpanderConst : RandomEdgeMatchedExpanderConst := by
  intro n q k d h A G _ T₂ T hn hq hk hh hdeg hexp hdA hS hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine me_half hn hq hk hΔ hh hdeg hexp hdA (by norm_num) le_rfl hS (le_trans ?_ hT)
  have hF := meF_nonneg hq hk hΔ (me_A_nonneg hh hdA)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [me_log_quarter]
  have := mul_le_mul_of_nonneg_left (by linarith [ma_log_four.2] : Real.log 4 ≤ 2)
    (by linarith : 0 ≤ meF q k (pathGap q k) A / 2)
  linarith

/-- **Matched strong additive reduction on expanders, the same accuracy on both sides.** -/
theorem randomEdgeMatchedExpanderSame : RandomEdgeMatchedExpanderSame := by
  intro n q k d h A θ G _ T₂ T hn hq hk hh hdeg hexp hdA hθ hθ4 hS hT
  exact randomEdgeMatchedExpander n q k d h A θ G T₂ T hn hq hk hh hdeg hexp hdA hθ hθ4 (sErrLe_mono hS hθ4) hT

/-! ## The complete graph -/

/-- **Matched reduction on the complete graph, every accuracy `θ ≤ 1/4`.** -/
theorem randomEdgeMatchedComplete : RandomEdgeMatchedComplete := by
  intro n q k θ T₂ T hn hq hk hθ hθ4 hS hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact randomEdgeMatchedExpander n q k (n - 1) (n / 2) 2 θ ⊤ T₂ T hn hq hk (by positivity) (me_maxDeg_top n)
    (me_expansion_top n) (me_top_ratio hn) hθ hθ4 hS hT

/-- **Matched reduction on the complete graph, constant accuracy.** -/
theorem randomEdgeMatchedCompleteConst : RandomEdgeMatchedCompleteConst := by
  intro n q k T₂ T hn hq hk hS hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact randomEdgeMatchedExpanderConst n q k (n - 1) (n / 2) 2 ⊤ T₂ T hn hq hk (by positivity) (me_maxDeg_top n)
    (me_expansion_top n) (me_top_ratio hn) hS hT

open StrongDesign

variable {n q k d : ℕ} {Δ θ h A : ℝ}

/-! ## The reduction from accuracy `1/4` -/

theorem one_le_matchedExpanderC (hq : 2 ≤ q) (hk : 3 ≤ k) {A : ℝ} (hA0 : 0 < A) : 1 ≤ matchedExpanderC q k A := by
  have hK1 := (forward_quarter hq (by omega : 2 ≤ k)).1
  unfold matchedExpanderC
  set K := forwardQuarterC q k
  have hK := maK_ge_one k
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hF1 : 1 ≤ ((k : ℝ) - 1) * (15 * 2 ^ k) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hF2 : 0 ≤ ((k : ℝ) - 2) * (3 * maK k * (202 * A * K)) := by
    have : 0 ≤ (k : ℝ) - 2 := by linarith
    positivity
  linarith

/-- **Matched reduction from accuracy `1/4` on expanders, explicit constant.** -/
theorem randomEdgeMatchedExpanderExConst : RandomEdgeMatchedExpanderExConst := by
  intro q k A hq hk hA0 n d h θ G _ T₂ T hn hh hdeg hexp hdA hθ hθ4 hS hT
  have hC1 := one_le_matchedExpanderC hq hk hA0
  obtain ⟨hK1, hmid⟩ := forward_quarter hq (by omega : 2 ≤ k)
  unfold matchedExpanderC at hC1 hT
  set K := forwardQuarterC q k
  have hconn := me_connected hn hh hexp
  have hE := reE_pos hn hconn
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hw0 := reW_nonneg G
  have hw1 := sum_reW hE
  have hA2 : AFwdLe (iidLawW n q (reW G) T₂) 2 (1 / 4) := aFwdLe_iidLawW_of_sErrLe (by omega) hS
  have hd : 0 < d := by
    have hx : ({⟨0, by omega⟩} : Finset (Fin n)).card = 1 := Finset.card_singleton _
    have h1 := hexp {⟨0, by omega⟩} (by omega) (by omega)
    rw [hx, Nat.cast_one, mul_one] at h1
    have h2 : 0 < (SetChain.bd G {⟨0, by omega⟩}).card := by exact_mod_cast hh.trans_le h1
    obtain ⟨p, hp⟩ := Finset.card_pos.1 h2
    refine lt_of_lt_of_le (Finset.card_pos.2 ⟨p.2, ?_⟩) (hdeg p.1)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (SetChain.mem_bd.1 hp).2.2⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  rcases hn.eq_or_lt with rfl | hn3
  · have h1 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl hw0 hw1 (by norm_num) (hA2 2 0 (by omega))
    have h5 := (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 hL) h1).trans hT
    exact ApproxDesign.sErrLe_iidLawW_of_isStrongDesign hw0
      (mc_two_sites hw0 hw1 hθ.le (by exact_mod_cast h5)).isStrongDesign
  · obtain ⟨T₁, hT1, hF⟩ := hmid n h G hn hh hexp
    refine me_assemble hw0 hw1 hk hθ hθ4 hF hA2 (hT1.trans ?_) hT
    have hlow := me_lower hq hn3 hconn hd hdeg hA2
    have hΛ := ma_log_n_nonneg n
    have h1 : (reE G : ℝ) / h ≤ A * (reE G / d) := by
      rw [mul_div_assoc', div_le_div_iff₀ hh hd0]
      have := mul_le_mul_of_nonneg_left hdA hE0.le
      linarith
    have h2 : (reE G : ℝ) / h * (Real.log n + 1) ≤ A * (202 * T₂) := by
      refine (mul_le_mul_of_nonneg_right h1 (by linarith)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlow hA0.le
    calc _ ≤ K * (A * (202 * T₂)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring

/-- **Matched reduction from accuracy `1/4` on expanders.** -/
theorem randomEdgeMatchedExpanderEx : RandomEdgeMatchedExpanderEx := fun q k A hq hk hA0 =>
  ⟨matchedExpanderC q k A, one_pos.trans_le (one_le_matchedExpanderC hq hk hA0),
    randomEdgeMatchedExpanderExConst q k A hq hk hA0⟩

/-- **Matched reduction from accuracy `1/4` for all-to-all random circuits, explicit constant.** -/
theorem randomEdgeMatchedAllToAllExConst : RandomEdgeMatchedAllToAllExConst := by
  intro q k hq hk n θ T₂ T hn hθ hθ4 hS hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← iidLawW_reW_top hn] at hS ⊢
  exact randomEdgeMatchedExpanderExConst q k 2 hq hk two_pos n (n - 1) (n / 2) θ ⊤ T₂ T hn (by positivity)
    (me_maxDeg_top n) (me_expansion_top n) (me_top_ratio hn) hθ hθ4 hS hT

/-- **Matched reduction from accuracy `1/4` for all-to-all random circuits.** -/
theorem randomEdgeMatchedAllToAllEx : RandomEdgeMatchedAllToAllEx := fun q k hq hk =>
  ⟨matchedExpanderC q k 2, one_pos.trans_le (one_le_matchedExpanderC hq hk two_pos),
    randomEdgeMatchedAllToAllExConst q k hq hk⟩

end StrongKDesign

end
