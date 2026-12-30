import Designs.Model.Windows
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.Weak.Relative.SecondMoments.SharpWindows.LaterWindows
import Designs.Weak.Relative.SecondMoments.SharpWindows.Numbers
import Designs.Weak.Relative.SecondMoments.SharpWindows.Statement

/-!
# The sharp number of connected windows for a weak 2-design: proof

Proof of `Statement.lean`. The windows are used in three groups. After the first
`(log n + log (1 + log n)) / log ((q² + 1)/(2q))` windows the mean of `exp (θ (N - 1))` is at most `e`, `N` the number
of parts and `θ` a small constant (`Supermartingale.lean`). The next 90 windows turn this into a bound for `32^(N - 1)`
(`tilt_pow_parts_le`). Each of the remaining windows lowers the mean of `4^N (N - 1)` by the factor `η = 2q/(q² + 1)`
(`tilt_partCost_le`). This mean bounds the distance between the kernel of the circuit and its stationary value from both
sides (`kernel_bounds`), and the bounds for the kernel give the design (`momentBetween_of_kernel`).

## Main results

* `tilt_partCost_three_le`: the three groups together.
* `relativeDesignSharpWindows : RelativeDesignSharpWindows`.
-/

open private tilt tilt_append tilt_mono tilt_const_mul tilt_add tilt_h kernel_eq oneG den_pos from
  Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

open Finset
open scoped ComplexOrder

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign

variable {n : ℕ}

namespace SharpWindows

/-! ## The three groups of windows -/

/-- **The three groups.** `T + 1` windows `U`, `r` windows `V`, then the windows `W`. -/
theorem tilt_partCost_three_le {q θ : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hθ : SmallWeight q θ) {r : ℕ}
    (hr : (1 - pPrime q) ^ r * 31 ≤ θ) {U V W : List (List (Edge n))} (hU : ∀ B ∈ U, IsWindow B)
    (hV : ∀ B ∈ V, IsWindow B) (hW : ∀ B ∈ W, IsWindow B) {T m : ℕ} (hUl : U.length = T + 1) (hVl : V.length = r)
    {X : SLab n} (hX : X.parts = m + 1) :
    tilt q partCost (U.flatten ++ (V.flatten ++ W.flatten)) X ≤
      16 * Real.exp (m * (wgt q θ (T + 1) + corrLip q θ T)) * eta q ^ W.length * X.h q := by
  have hq1 : 1 < q := by linarith
  have h0 := (zero_lt_eta hq1).le
  have hγ1 := pPrime_le_one hq1
  have hp : 0 ≤ eta q ^ W.length := pow_nonneg h0 _
  -- the last windows
  have s1 : ∀ Y : SLab n, tilt q partCost W.flatten Y ≤ eta q ^ W.length * 16 * ((1 + 31) ^ (Y.parts - 1) * Y.h q) :=
    fun Y => by
      have h1 := mul_le_mul_of_nonneg_left (partCost_le hq hn Y) hp
      have h2 := tilt_partCost_le hq1 hn hW Y
      linarith
  -- the 90 windows
  have s2 : ∀ Y : SLab n, tilt q (tilt q partCost W.flatten) V.flatten Y ≤
      eta q ^ W.length * 16 * (Real.exp (θ * ((Y.parts : ℝ) - 1)) * Y.h q) := fun Y => by
    refine (tilt_mono hq1 _ Y fun Z _ => s1 Z).trans ?_
    rw [tilt_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (tilt_pow_parts_le hq1 hn (by norm_num : (0 : ℝ) ≤ 31) hV Y).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Y.h_nonneg hq1)
    rw [hVl]
    have hY := Y.one_le_parts hn
    obtain ⟨k, hk⟩ : ∃ k, Y.parts = k + 1 := ⟨Y.parts - 1, by omega⟩
    have e1 : θ * (((k + 1 : ℕ) : ℝ) - 1) = k * θ := by
      push_cast
      ring
    rw [hk, e1, Real.exp_nat_mul, Nat.add_sub_cancel]
    have h1 := Real.add_one_le_exp θ
    have h2 : 0 ≤ (1 - pPrime q) ^ r := pow_nonneg (by linarith) r
    exact pow_le_pow_left₀ (by linarith) (by linarith) k
  -- the first windows
  rw [tilt_append]
  have e : tilt q partCost (V.flatten ++ W.flatten) = tilt q (tilt q partCost W.flatten) V.flatten :=
    funext fun Y => tilt_append q partCost V.flatten W.flatten Y
  rw [e]
  refine (tilt_mono hq1 _ X fun Z _ => s2 Z).trans ?_
  rw [tilt_const_mul]
  have h1 := mul_le_mul_of_nonneg_left (tilt_exp_parts_start_le hq hn hθ hU hUl hX)
    (show 0 ≤ eta q ^ W.length * 16 by positivity)
  linarith

/-! ## The kernel of the circuit -/

private theorem partCost_nonneg (hn : 1 ≤ n) (Y : SLab n) : 0 ≤ partCost Y := by
  have h1 : (1 : ℝ) ≤ Y.parts := by exact_mod_cast Y.one_le_parts hn
  exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (fibW_nonneg Y)

/-- `4^N fibW` is at most `4^N (N - 1) fibW` if there are two parts. -/
private theorem pow_mul_fibW_le {Y : SLab n} (hY : 2 ≤ Y.parts) : 4 ^ Y.parts * fibW Y ≤ partCost Y := by
  have h1 : (2 : ℝ) ≤ Y.parts := by exact_mod_cast hY
  have h2 : 0 ≤ 4 ^ Y.parts * fibW Y := mul_nonneg (by positivity) (fibW_nonneg Y)
  have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (Y.parts : ℝ) - 1 by linarith) h2
  unfold partCost
  linarith

private theorem final_le {q : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (σ : Config n) (Y : SLab n) (hY : parity σ = Y.sgn) :
    sectorMass n q Y.sgn * Y.g σ ≤ Y.h q + partCost Y := by
  have hq1 : 1 < q := by linarith
  have h1 := Y.one_le_parts hn
  have hh := Y.h_nonneg hq1
  rcases Nat.lt_or_ge Y.parts 2 with h2 | h2
  · rw [SLab.base_one hq1 Y (by omega) σ hY]
    linarith [partCost_nonneg hn Y]
  have hS : sectorMass n q Y.sgn ≤ 1 := by
    rw [SLab.sectorMass_eq hq1 Y.sgn_cases]
    have h3 : q⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le)
    have h4 : 0 ≤ q⁻¹ ^ n := by positivity
    rcases Y.sgn_cases with h | h <;> rw [h] <;> linarith
  have hC : (2 * q / (q - 1)) ^ Y.parts ≤ 4 ^ Y.parts := by
    refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ _
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h5 := (Y.g_le_pow_mul_h hq1 σ).trans
    (mul_le_mul hC (h_le_fibW hq1 Y) hh (by positivity))
  have h6 := mul_le_of_le_one_left (Y.g_nonneg σ) hS
  linarith [pow_mul_fibW_le h2]

private theorem h_le_oneG_add {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) (Y : SLab n) : Y.h q ≤ oneG q Y + partCost Y := by
  have h1 := Y.one_le_parts hn
  unfold oneG
  split_ifs with hp
  · linarith [partCost_nonneg hn Y]
  · have h2 : (1 : ℝ) ≤ 4 ^ Y.parts := one_le_pow₀ (by norm_num)
    have h3 := le_mul_of_one_le_left (fibW_nonneg Y) h2
    linarith [h_le_fibW hq Y, pow_mul_fibW_le (Y := Y) (by omega)]

/-- **Bounds for the kernel.** If the mean of `partCost` at the end is at most `ε` times the weight of the initial
state, the entries of the kernel are between `1 - ε` and `1 + ε` times their stationary values. -/
theorem kernel_bounds {q ε : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) {L : List (Edge n)} {σ τ : Config n}
    (h : parity σ = parity τ) (hL : tilt q partCost L (SLab.init τ) ≤ ε * (SLab.init τ).h q) :
    (1 - ε) * sectorWeight q τ ≤ schedKernel q (L.map toGate).reverse σ τ ∧
      schedKernel q (L.map toGate).reverse σ τ ≤ (1 + ε) * sectorWeight q τ := by
  have hq1 : 1 < q := by linarith
  have hs := BlockEquilibration.sectorWeight_pos hq1 τ
  have hD := den_pos hq1 τ
  rw [SLab.init_h] at hL
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hs.le) (onePartProb_mul_le hq1 L h)
    rw [onePartProb, le_div_iff₀ hD]
    have h1 : 2 ^ n * piWeight q τ ≤ tilt q (oneG q) L (SLab.init τ) + tilt q partCost L (SLab.init τ) := by
      rw [← SLab.init_h, ← tilt_h hq1 L, ← tilt_add]
      exact tilt_mono hq1 L _ fun Y _ => h_le_oneG_add hq1 hn Y
    linarith
  · have h1 : schedKernel q (L.map toGate).reverse σ τ / sectorWeight q τ * (2 ^ n * piWeight q τ) ≤
        2 ^ n * piWeight q τ + tilt q partCost L (SLab.init τ) := by
      rw [← kernel_eq hq1, ← SLab.init_h, ← tilt_h hq1 L, ← tilt_add]
      refine tilt_mono hq1 L _ fun Y hY => ?_
      rw [SLab.init_sgn] at hY
      rw [← hY]
      exact final_le hq hn σ Y (h.trans hY.symm)
    have h2 : schedKernel q (L.map toGate).reverse σ τ / sectorWeight q τ ≤ 1 + ε := by
      refine le_of_mul_le_mul_right ?_ hD
      linarith
    rwa [div_le_iff₀ hs] at h2

/-- Bounds for the kernel on each parity sector give bounds for the second moment of the circuit in the completely
positive order. -/
theorem momentBetween_of_kernel {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) {S : List (Gate n)}
    (hcov : ∀ k, ∃ e ∈ S, k = e.fst ∨ k = e.snd) {a b : ℝ}
    (h : ∀ σ τ : Config n, parity σ = parity τ → a * sectorWeight (q : ℝ) τ ≤ schedKernel (q : ℝ) S σ τ ∧
      schedKernel (q : ℝ) S σ τ ≤ b * sectorWeight (q : ℝ) τ) : MomentBetween (q := q) S a b := by
  intro R _ _ X hX
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [circuitMoment_eq hq hcov, haarMoment_eq hn hq]
  have hlo : ∀ σ τ, 0 ≤ schedKernel (q : ℝ) S σ τ - a * sectorKernel (q : ℝ) σ τ := by
    intro σ τ
    unfold sectorKernel
    split_ifs with hp
    · linarith [(h σ τ hp).1]
    · rw [sched_parity hq' S hp]
      simp
  have hup : ∀ σ τ, 0 ≤ b * sectorKernel (q : ℝ) σ τ - schedKernel (q : ℝ) S σ τ := by
    intro σ τ
    unfold sectorKernel
    split_ifs with hp
    · linarith [(h σ τ hp).2]
    · rw [sched_parity hq' S hp]
      simp
  constructor
  · have e := mp_lin X 1 a (schedKernel (q : ℝ) S) (sectorKernel (q : ℝ))
    rw [Complex.ofReal_one, one_smul] at e
    rw [e]
    exact posSemidef_measurePrepare hq _ (fun σ τ => by simpa using hlo σ τ) hX
  · have e := mp_lin X b 1 (sectorKernel (q : ℝ)) (schedKernel (q : ℝ) S)
    rw [Complex.ofReal_one, one_smul] at e
    rw [e]
    exact posSemidef_measurePrepare hq _ (fun σ τ => by simpa using hup σ τ) hX

/-! ## Windows as a list of lists -/

/-- A list with `R + 1` disjoint windows is the concatenation of `R + 1` windows: the gates between the windows are
added to them. -/
theorem exists_flatten : ∀ (R : ℕ) (l : List (Edge n)), HasWindowsL l (R + 1) IsWindow →
    ∃ Ws : List (List (Edge n)), Ws.length = R + 1 ∧ (∀ W ∈ Ws, IsWindow W) ∧ Ws.flatten = l := by
  have hadd : ∀ {B : List (Edge n)}, IsWindow B → ∀ x y : List (Edge n), IsWindow (x ++ (B ++ y)) := by
    intro B hB x y
    refine SimpleGraph.Connected.mono (SimpleGraph.fromEdgeSet_mono ?_) hB
    rintro z ⟨e, he, rfl⟩
    exact ⟨e, List.mem_append_right _ (List.mem_append_left _ he), rfl⟩
  intro R
  induction R with
  | zero =>
    intro l h
    obtain ⟨x, B, y, hB, -, rfl⟩ := hasWindowsL_succ.1 h
    exact ⟨[x ++ (B ++ y)], rfl, by simpa using hadd hB x y, by simp⟩
  | succ R ih =>
    intro l h
    obtain ⟨x, B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 h
    obtain ⟨Ws, h1, h2, rfl⟩ := ih y hy
    refine ⟨(x ++ (B ++ [])) :: Ws, by rw [List.length_cons, h1], ?_, by simp⟩
    intro W hW
    rcases List.mem_cons.1 hW with rfl | hW
    · exact hadd hB x []
    · exact h2 W hW

end SharpWindows

/-! ## The theorem -/

open SharpWindows in
/-- **Every fixed circuit with `(log (n/ε) + log (1 + log n)) / log ((q² + 1)/(2q)) + 110` connected windows is a weak
2-design with relative error `ε`.** -/
theorem relativeDesignSharpWindows : RelativeDesignSharpWindows := by
  intro n q L R S ε hq hn hε hε1 hW hR
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  obtain ⟨θ, hθ, hθ1, hθ2⟩ := exists_smallWeight hq
  obtain ⟨T, t, rfl, hT, ht⟩ := exists_counts hn hq2 hε hε1 hR
  have hcov := covers_of_hasDisjointWindows hn (by omega) (hasDisjointWindows_of_hasWindows hn hW)
  obtain ⟨l₁, l₂₃, hl, h₁, h₂₃⟩ := hasWindowsL_split (T + 1) (90 + (t + 1)) _ ((hasWindows_iff S _ _).1 hW)
  obtain ⟨l₂, l₃, rfl, h₂, h₃⟩ := hasWindowsL_split 90 (t + 1) _ h₂₃
  obtain ⟨U, hUl, hU, rfl⟩ := exists_flatten T l₁ h₁
  obtain ⟨V, hVl, hV, rfl⟩ := exists_flatten 89 l₂ h₂
  obtain ⟨W, hWl, hW', rfl⟩ := exists_flatten t l₃ h₃
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hker : ∀ σ τ : Config n, parity σ = parity τ →
      (1 - ε) * sectorWeight (q : ℝ) τ ≤ schedKernel (q : ℝ) (toGateList S) σ τ ∧
        schedKernel (q : ℝ) (toGateList S) σ τ ≤ (1 + ε) * sectorWeight (q : ℝ) τ := by
    intro σ τ hστ
    have hS : toGateList S = ((List.ofFn S).map toGate).reverse := by
      rw [List.map_ofFn]
      rfl
    rw [hS, hl]
    refine kernel_bounds hq2 (by omega) hστ ?_
    have h1 := tilt_partCost_three_le hq2 (by omega) hθ hθ2 hU hV hW' hUl hVl (X := SLab.init τ)
      ((SLab.init_parts τ).trans hm)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ ((SLab.init τ).h_nonneg hq1))
    have h2 := start_exponent_le hq2 hθ.1 hθ1 (n := n) (m := m) (T := T) (by omega) hT
    rw [hWl]
    refine le_trans ?_ ht
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by norm_num))
      (pow_nonneg (zero_lt_eta hq1).le _)
  have hbetween := momentBetween_of_kernel hq (by omega) hcov hker
  exact (isRelativeDesign_circuitLaw_iff (by omega) S 2 ε).2
    ((relErr_iff_weakRelLe (q := q) (by omega) S ε).1 (relErr_of_momentBetween hbetween))

end StrongDesign
