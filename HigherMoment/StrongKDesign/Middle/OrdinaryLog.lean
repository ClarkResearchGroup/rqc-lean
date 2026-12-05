import StrongKDesign.Middle.ArbOrdinary
import StrongKDesign.RandomEdge.PathFactor

/-!
# Ordinary sectors without an additive gluing term: one logarithm

In the ordinary sectors `p = 0 ∨ p' = 0`, `p + p' ≤ k`, the multiplicative factorization of
`StrongKDesign/RandomEdge/PathFactor.lean` bounds `x(ρ) = D(ρ‖Eρ)` by a constant, independent of the number of
sites, times the sum of the relative entropies to the gate twirls of a path (`Drel_haarCE_le_pfCpath_vEdgeSum`) or of
a window (`Drel_haarCE_le_tree`). With the entropy produced by a sweep (Eisert Lemma 4.2,
`sum_Drel_gateSweep_le_vnEntropy`, `edgeSum_le_midPsweep_mul`) this is a relaxation step
`x_{s+1} ≤ c (x_s − x_{s+1})` with no additive term and no tile length, so `x_N ≤ τ` after
`N ≥ (1 + c) log(2 k n log q / τ)` sweeps (`Rqc.relax_rec_le_target`): one logarithm of `n/τ`, where the additive
gluing of `Middle/ArbStatic.lean` and `Middle/Cor45.lean` has rate `c` of order `log(n/τ)` and gives two.

The rates are `c = 3 arbK4 q k Δ · pfCpath q k Δ · arbPsweep q k g` for `g`-sweeps and
`c = pfCpath q k Δ · midPsweep D q k` for `D`-dimensional brickwork, with `PathGapGe q k Δ`, `Δ > 0`, `q ≥ 2`.

## Main results

* `winBound_tree`: `WinBound n q g p p' (3 arbK4 · pfCpath · arbPsweep) 0` in the ordinary sectors;
* `secLe_ordinary_arb_log`: after any prefix and `N ≥ (1 + 3 arbK4 · pfCpath · arbPsweep) log(2 k n log q / τ)`
  windows of a `SweepSeq`, `D(Φρ‖EΦρ) ≤ τ`;
* `vEdgeSum_snake`, `Drel_haarCE_le_pfCpath_edgeSum`: `D(ρ‖Eρ) ≤ pfCpath · Σ_j D(ρ‖E_{snake edge j} ρ)` on the box;
* `Drel_brickState_le_log`, `secLe_ordinary_log`: after `N ≥ (1 + pfCpath · midPsweep) log(2 k L^D log q / τ)`
  brickwork sweeps, `D(ρ_N‖Eρ_N) ≤ τ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem pfCpath_nonneg {q k : ℕ} {Δ : ℝ} (hq : 1 ≤ q) (hΔ : 0 < Δ) : 0 ≤ pfCpath q k Δ :=
  mul_nonneg (le_trans (by norm_num) (pfKleaf_ge_four hq hΔ)) (by unfold pfGamma; positivity)

/-! ## `g`-sweeps -/

section Window

variable {n q k g : ℕ} {Δ : ℝ}

/-- **Per-window bound with no additive term, ordinary sectors.** After every `g`-sweep `B` of `n ≥ 2` sites,
`D(ρ'‖Eρ') ≤ 3 arbK4 · pfCpath · arbPsweep · (S(ρ') − S(ρ))`, `ρ' = chanList B ρ`: the tree factorization
`Drel_haarCE_le_tree` at `ρ'`, then Lemma 4.2 for the gates of `B`. -/
theorem winBound_tree (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n) {p p' : ℕ}
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) :
    WinBound n q g p p' (3 * arbK4 q k Δ * pfCpath q k Δ * arbPsweep q k g) 0 := fun B hB α _ _ ρ hρ htr => by
  have hρ' := posDef_chanList p p' α B hρ
  have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have h1 := Drel_haarCE_le_tree p p' α hq hΔ hgap hs hpk hn hB.1 hρ' htr'
  have h2 := sum_Drel_gateSweep_le_vnEntropy p p' α (show 1 ≤ q by omega) hpk hB hρ htr
  have hP : sweepConstJSLog g ((q : ℝ) ^ (4 * k)) = arbPsweep q k g := sweepConstJSLog_pow g q k
  have hsum : ∑ i ∈ Finset.range B.length,
        Rqc.Drel (chanList p p' α B ρ) (gateSeq p p' α B i (chanList p p' α B ρ)) =
      ∑ i : Fin B.length, Rqc.Drel (chanList p p' α B ρ) (gateCE p p' α B[i] (chanList p p' α B ρ)) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [gateSeq_of_lt p p' α i.2]; rfl
  rw [hsum, hP] at h2
  have hC : 0 ≤ 3 * arbK4 q k Δ * pfCpath q k Δ :=
    mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) (arbK4_ge_four (by omega) hΔ)))
      (pfCpath_nonneg (by omega) hΔ)
  rw [add_zero]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hC).trans (le_of_eq ?_))
  ring

/-- **Ordinary sector for `g`-sweeps, one logarithm.** Given `PathGapGe q k Δ`, `Δ > 0`, in the sectors
`p = 0 ∨ p' = 0`, `p + p' ≤ k`, for every `τ > 0`: after any prefix `l` and
`N ≥ (1 + 3 arbK4 · pfCpath · arbPsweep) log(2 k n log q / τ)` windows of a `SweepSeq`, `D(Φρ‖E Φρ) ≤ τ`. -/
theorem secLe_ordinary_arb_log (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {p p' : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {τ : ℝ} (hτ : 0 < τ) (l : List (Edge n))
    (S : SweepSeq n g) {N : ℕ}
    (hN : (1 + 3 * arbK4 q k Δ * pfCpath q k Δ * arbPsweep q k g) *
      Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / τ) ≤ N) :
    SecLe n q p p' (l ++ S.list N) τ := by
  have hc : 0 ≤ 3 * arbK4 q k Δ * pfCpath q k Δ * arbPsweep q k g :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) (arbK4_ge_four (by omega) hΔ)))
      (pfCpath_nonneg (by omega) hΔ)) arbPsweep_nonneg
  exact (secLe_of_winBound_log hq hk hn hpk hc le_rfl hτ (winBound_tree hq hΔ hgap hn hs hpk) l S hN).mono
    (add_zero τ).le

end Window

/-! ## Brickwork -/

section Brickwork

variable {L D q k : ℕ} {Δ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The sum over the virtual pairs of the snake order is the sum over the snake edges. -/
theorem vEdgeSum_snake (ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ) :
    vEdgeSum p p' α (snake L D) ρ = edgeSum p p' α ρ := rfl

/-- **Uniform factorization along the snake.** On the box `{0, …, L − 1}^D`, in the ordinary sectors with
`p + p' ≤ k`, given `PathGapGe q k Δ`, `Δ > 0`, `q ≥ 2`: `D(ρ‖Eρ) ≤ pfCpath q k Δ · Σ_j D(ρ‖E_{snake edge j} ρ)`. -/
theorem Drel_haarCE_le_pfCpath_edgeSum (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hs : p = 0 ∨ p' = 0)
    (hpk : p + p' ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ pfCpath q k Δ * edgeSum p p' α ρ := by
  rw [← vEdgeSum_snake]
  exact Drel_haarCE_le_pfCpath_vEdgeSum p p' α hq hΔ hgap hs hpk (hL.trans (Nat.le_self_pow (by omega) L))
    (snake L D) hρ htr

/-- **Brickwork, ordinary sector, one logarithm.** Given `PathGapGe q k Δ`, `Δ > 0`, in the sectors
`p = 0 ∨ p' = 0`, `p + p' ≤ k`, for a brick order `σ` and every `τ > 0`: after
`N ≥ (1 + pfCpath · midPsweep) log(2 k L^D log q / τ)` sweeps, every `ρ ≻ 0` of trace one satisfies
`D(ρ_N‖E ρ_N) ≤ τ`, `ρ_N` the state after the brickwork of depth `2DN`. Each sweep gives
`x_{s+1} ≤ pfCpath · midPsweep · (x_s − x_{s+1})` (`Drel_haarCE_le_pfCpath_edgeSum`, `edgeSum_le_midPsweep_mul`). -/
theorem Drel_brickState_le_log (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (hN : (1 + pfCpath q k Δ * midPsweep D q k) *
      Real.log (2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q / τ) ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ τ := by
  set x : ℕ → ℝ := fun s => Rqc.Drel (brickState p p' α σ ρ s) (haarCE p p' α (brickState p p' α σ ρ s))
  have hpd := posDef_brickState p p' α σ hρ
  have htrs : ∀ s, (brickState p p' α σ ρ s).trace.re = 1 := fun s => by rw [trace_brickState]; exact htr
  have hC : 0 ≤ pfCpath q k Δ := pfCpath_nonneg (by omega) hΔ
  have hstep : ∀ s < N, x (s + 1) ≤ pfCpath q k Δ * midPsweep D q k * (x s - x (s + 1)) + 0 := fun s _ => by
    have h1 := Drel_haarCE_le_pfCpath_edgeSum p p' α hq hΔ hgap hs hpk hL hD (hpd (s + 1)) (htrs (s + 1))
    have h2 := edgeSum_le_midPsweep_mul p p' α hL (by omega) hpk hσ hρ htr s
    rw [add_zero]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC).trans (le_of_eq (mul_assoc _ _ _).symm))
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd 0).posSemidef ((isCondExp_haarCE p p' α).posDef (hpd 0)) (htrs 0)
    (by rw [(isCondExp_haarCE p p' α).trace]; exact htrs 0)
  have hlog := log_q_pos hq
  have hxI : x 0 ≤ 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q := by
    have h := Drel_haarCE_le_index p p' α (by omega : 1 ≤ q) (hpd 0) (htrs 0)
    have hm : ((L ^ D * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (L : ℝ) ^ D := by
      have : L ^ D * (p + p') ≤ k * L ^ D := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hpk
      exact_mod_cast this
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hm hlog.le]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hX : 0 < 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q :=
    mul_pos (mul_pos (mul_pos two_pos hk0) (pow_pos hL0 D)) hlog
  have h := Rqc.relax_rec_le_target (mul_nonneg hC midPsweep_nonneg) le_rfl hX hτ hx0 hxI hN hstep
  rwa [add_zero] at h

end Brickwork

section BrickworkSecLe

variable {L D q k : ℕ} {Δ : ℝ}

/-- The bound `Drel_brickState_le_log` in `SecLe` form, after any prefix `l` and `N` brickwork sweeps. -/
theorem secLe_ordinary_log (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {p p' : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) {τ : ℝ} (hτ : 0 < τ) (l : List (Edge (L ^ D))) {N : ℕ}
    (hN : (1 + pfCpath q k Δ * midPsweep D q k) *
      Real.log (2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q / τ) ≤ N) :
    SecLe (L ^ D) q p p' (l ++ brickwork L D (2 * D * N) σ) τ := by
  intro α _ _ ρ hρ hpd
  rw [chanList_append]
  exact Drel_brickState_le_log p p' α hq hk hL hD hΔ hgap hs hpk hσ hτ hN (posDef_chanList p p' α l hpd)
    (by rw [trace_chanList]; exact hρ.2)

end BrickworkSecLe

end StrongKDesign
