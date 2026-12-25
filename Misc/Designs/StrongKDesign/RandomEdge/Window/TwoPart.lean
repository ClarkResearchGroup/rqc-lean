import Designs.KCopies.Step2GatesToRegion.PathGapBasic
import Misc.Designs.StrongKDesign.RandomEdge.Window.Quiet
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.SectorReduction
import Misc.Designs.StrongKDesign.RandomEdge.Window.Defs
import Misc.Designs.StrongKDesign.RandomEdge.Window.GateMix
import Misc.Designs.StrongKDesign.RandomEdge.Window.MapErr
import Misc.Designs.StrongKDesign.RandomEdge.Window.Mix
import Misc.Designs.StrongKDesign.RandomEdge.Window.Sector
import Misc.Designs.StrongKDesign.RandomEdge.Window.Static
import Misc.Designs.StrongKDesign.Middle.PathGapSanity

/-!
# The two-part theorem (row K3)

Notation of `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/Mixtures.lean`. For a weight `w` on the
edges and a set `A` of sites with crossing weight `b = cutW w A ∈ (0, 2/3]`, let `M` be a number of gates after which
both parts are mixed. If `0 < pathGap q k`, then `C e^{C b M} (M + 1/b)` gates drawn from `w` have forward `k`-error at
most `1/4`
(**`win_twoPart`**, statement `WinTwoPart`); `C` and the minimal size of the parts depend on `q, k` only.
No `k = 2` input is used.

## Proof

`Φ = winAvg w = (1 − b) Ψ + b U`. The circuit is `(Φ^H Φ^N)^R F^J`, `F = (Φ^N Φ^H)^j Φ^N`, `H = ⌈1/b⌉`,
`N` proportional to `M`.
* A round `F` contains, with mass `p = (s c)^j s`, `s = (1 − b)^N`, `c = winOneC b H`, the part "quiet runs of length
  `N`, separated by blocks with exactly one crossing gate"; it is close to `p` times the seed `(P U)^j P`
  (`win_seed_eq`, `win_quiet`).
* After a good round, the remaining gates followed by the `R` decay blocks give error at most a small constant
  (`win_sector` with `win_decay`); `J ≥ 3/p` rounds make a failure of all rounds unlikely (`win_retry`).
  This is `win_err_core`.
* `win_mass_lower`, `win_rounds`, `win_count_final`, `win_count`: the number of gates.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## Error for given block lengths -/

theorem win_oneC_nonneg {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (H : ℕ) : 0 ≤ winOneC b H := by
  unfold winOneC
  have : 0 ≤ 1 - b := by linarith
  positivity

/-- Composition of the rows for given block lengths. -/
theorem win_err_core (hq : 2 ≤ q) {w v u : Edge n → ℝ} {A : Finset (Fin n)} {b C ε : ℝ} (h : WinSplit w A b v u)
    (hst : WinStatic q k A C ε) (hC : 1 ≤ C) (hε : 0 < ε) {H N R J j m : ℕ} (hH : 1 ≤ b * H)
    (hR : 2 * C * Real.log ((4 * k * Real.log q * C + ε) / ε) ≤ (1 - b) ^ N * R)
    (hm : 1 ≤ m) (hA : m ≤ A.card) (hA' : m ≤ Aᶜ.card) (hqm : 2 * k ≤ q ^ m) {η : ℝ}
    (hη : (2 / 5) ^ j + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 ≤ η) (hη1 : (k : ℝ) ^ 2 * η ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e)
    (hN : WinErr q k (winAvg v ^ N) (winP A) e) :
    WinErr q k (winAvg w ^ ((H + N) * R + ((N + H) * j + N) * J)) winE
      (√ε + 4 * (k : ℝ) ^ 2 * η + k * √(√((k : ℝ) ^ 2 * η)) + (R * (1 - b) ^ N + (j + 1)) * e +
        (1 - ((1 - b) ^ N * winOneC b H) ^ j * (1 - b) ^ N) ^ J) := by
  have hb0 := h.b_pos
  have hb1 : b ≤ 1 := h.b_le.trans (by norm_num)
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  set s := (1 - b) ^ N with hsdef
  have hs0 : 0 ≤ s := pow_nonneg (by linarith) _
  set c := winOneC b H with hcdef
  have hc0 : 0 ≤ c := win_oneC_nonneg hb0.le hb1 H
  set Φ := winAvg w with hΦ
  set Ψ := winAvg v with hΨ
  set P := winP A with hP
  set O := winOne b v u H with hO
  have mΦ : GateMix 1 Φ := h.isProbW.gateMix
  have mΨ : GateMix 1 Ψ := h.inner.gateMix
  have mP : GateMix 1 P := gateMix_winP A
  have mU : GateMix 1 (winAvg u) := h.cross.gateMix
  obtain ⟨-, S, hS, hSeq⟩ := win_quiet_split h N
  have qN := win_quiet_split h N
  have qH := win_oneCross_split h H
  -- the block and its ideal version
  set Θ := Φ ^ H * (s • P + S) with hΘ
  have mQ : GateMix 1 (s • P + S) := ((mP.smul hs0).add hS).congr (by ring)
  have mΘ : GateMix 1 Θ := (mΦ.pow_one H).mul_one' mQ
  have hTh : WinErr q k (Φ ^ H * Φ ^ N) Θ (1 * (s * e)) := by
    refine WinErr.mul_left (mΦ.pow_one H) ?_
    rw [hSeq]
    have := (hN.smul hs0).add (WinEq.refl (q := q) S).winErr (k := k)
    simpa using this
  have hTR : WinErr q k ((Φ ^ H * Φ ^ N) ^ R) (Θ ^ R) (R * (s * e)) := by
    have := WinErr.pow zero_le_one ((mΦ.pow_one H).mul_one' (mΦ.pow_one N)) mΘ hTh R
    simpa using this
  have mT : GateMix 1 ((Φ ^ H * Φ ^ N) ^ R) := ((mΦ.pow_one H).mul_one' (mΦ.pow_one N)).pow_one R
  -- the seed block
  set F := (Φ ^ N * Φ ^ H) ^ j * Φ ^ N with hF
  set G := (s • Ψ ^ N * O) ^ j * (s • Ψ ^ N) with hG
  have hsplit : WinSplits F ((s * c) ^ j * s) G := ((qN.mul qH).pow j).mul qN
  have mF : GateMix 1 F := (((mΦ.pow_one N).mul_one' (mΦ.pow_one H)).pow_one j).mul_one' (mΦ.pow_one N)
  set p := (s * c) ^ j * s with hp
  have hp1 : p ≤ 1 := by
    obtain ⟨-, r, hr, -⟩ := hsplit
    linarith [hr.nonneg]
  have hp0 : 0 ≤ p := hsplit.1.nonneg
  set G0 := (P * winAvg u) ^ j * P with hG0
  have mG0 : GateMix 1 G0 := ((mP.mul_one' mU).pow_one j).mul_one' mP
  have mO : GateMix c O := qH.1
  have hGG : WinErr q k G (p • G0) (p * ((j + 1) * e)) := by
    have e1 : WinErr q k (s • Ψ ^ N) (s • P) (s * e) := hN.smul hs0
    have m1 : GateMix s (s • Ψ ^ N) := qN.1
    have m2 : GateMix s (s • P) := (mP.smul hs0).congr (mul_one _)
    have e2 : WinErr q k (s • Ψ ^ N * O) (s • P * O) ((s * c) * e) :=
      (e1.mul_right mO).mono (le_of_eq (by ring))
    have e3 := WinErr.pow (mul_nonneg hs0 hc0) (m1.mul mO) (m2.mul mO) e2 j
    have e4 := (e3.mul_right m1).trans (e1.mul_left ((m2.mul mO).pow j))
    have e5 : WinEq q ((s • P * O) ^ j * (s • P)) (p • G0) := by
      have h1 : (s • P * O) ^ j * (s • P) = (s ^ j * s) • ((P * O) ^ j * P) := by
        rw [smul_mul_assoc, smul_pow, smul_mul_smul_comm]
      have h2 : p • G0 = (s ^ j * s) • (c ^ j • G0) := by
        rw [smul_smul, hp, mul_pow]
        congr 1
        ring
      rw [h1, h2]
      exact (win_seed_eq h H j).smul _
    refine (e4.trans (e5.winErr)).mono (le_of_eq ?_)
    rw [hp]
    ring
  -- one good round
  have hgood : ∀ i : ℕ, WinErr q k ((Φ ^ H * Φ ^ N) ^ R * F ^ i * G) (p • winE)
      (p * (√ε + 4 * (k : ℝ) ^ 2 * η + k * √(√((k : ℝ) ^ 2 * η)) + (R * s + (j + 1)) * e)) := by
    intro i
    have mi := mF.pow_one i
    have t1 : WinErr q k ((Φ ^ H * Φ ^ N) ^ R * F ^ i * G) (Θ ^ R * F ^ i * G) (p * (1 * (R * (s * e)))) :=
      (hTR.mul_right mi).mul_right hsplit.1
    have t2 : WinErr q k (Θ ^ R * F ^ i * G) (Θ ^ R * F ^ i * (p • G0)) (1 * (p * ((j + 1) * e))) :=
      hGG.mul_left ((mΘ.pow_one R).mul_one' mi)
    have t3 := (win_sector (k := k) hq h.cross h.cross_supp ((mΘ.pow_one R).mul_one' mi) (by positivity : 0 ≤ 2 * ε)
      (win_decay hq h hst hC hε hH hS mi hR) hm hA hA' hqm hη hη1).smul hp0
    rw [← mul_smul_comm] at t3
    refine ((t1.trans t2).trans t3).mono (le_of_eq ?_)
    rw [mul_div_cancel_left₀ ε two_ne_zero]
    ring
  have hfin := win_retry mT hsplit hp1 (by positivity) hgood J
  have hpow : Φ ^ ((H + N) * R + ((N + H) * j + N) * J) = (Φ ^ H * Φ ^ N) ^ R * F ^ J := by
    rw [hF, ← pow_add, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  rw [hpow]
  exact hfin

/-! ## Gate count -/

/-- `e^{−3b} ≤ 1 − b` on `(0, 2/3]`. -/
theorem win_one_sub_ge {b : ℝ} (hb0 : 0 < b) (hb : b ≤ 2 / 3) : Real.exp (-(3 * b)) ≤ 1 - b := by
  -- `e^x ≥ 1 + x + x²/2 + x³/6` at `x = 3b`
  have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ 3 * b by positivity) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  rw [Real.exp_neg]
  refine inv_le_of_inv_le₀ (by linarith) ?_
  refine le_trans ?_ h1
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [mul_nonneg hb0.le (by linarith : 0 ≤ 2 / 3 - b), mul_nonneg (mul_nonneg hb0.le hb0.le)
    (by linarith : 0 ≤ 2 / 3 - b), pow_pos hb0 3, pow_pos hb0 2]

/-- Lower bounds for the masses of the good events. -/
theorem win_mass_lower {b M ℓ : ℝ} {N H : ℕ} (hb0 : 0 < b) (hb : b ≤ 2 / 3) (hN : (N : ℝ) ≤ (2 * ℓ + 1) * M)
    (hH1 : (H : ℝ) ≤ 1 / b + 1) (hH2 : 1 / b ≤ H) (hHn : 1 ≤ H) :
    Real.exp (-(3 * ((2 * ℓ + 1) * (b * M)))) ≤ (1 - b) ^ N ∧ Real.exp (-3) ≤ winOneC b H := by
  have hs1 := win_one_sub_ge hb0 hb
  have h1b : 0 < 1 - b := by linarith
  constructor
  · calc Real.exp (-(3 * ((2 * ℓ + 1) * (b * M)))) ≤ Real.exp (N * (-(3 * b))) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hN hb0.le
          linarith
      _ = Real.exp (-(3 * b)) ^ N := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hs1 _
  · have e1 : Real.exp (-3) ≤ (1 - b) ^ (H - 1) := by
      calc Real.exp (-3) ≤ Real.exp (((H - 1 : ℕ) : ℝ) * (-(3 * b))) := by
            refine Real.exp_le_exp.2 ?_
            rw [Nat.cast_sub hHn, Nat.cast_one]
            have : ((H : ℝ) - 1) * b ≤ 1 / b * b := mul_le_mul_of_nonneg_right (by linarith) hb0.le
            rw [one_div_mul_cancel hb0.ne'] at this
            linarith
        _ = Real.exp (-(3 * b)) ^ (H - 1) := Real.exp_nat_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hs1 _
    have e2 : 1 ≤ (H : ℝ) * b := by
      have := mul_le_mul_of_nonneg_right hH2 hb0.le
      rwa [one_div_mul_cancel hb0.ne'] at this
    unfold winOneC
    exact e1.trans (le_mul_of_one_le_left (pow_nonneg h1b.le _) e2)

/-- The numbers of rounds. -/
theorem win_rounds {x s c K : ℝ} {j R J : ℕ} (hx : 0 ≤ x) (hK : 0 ≤ K) (hs : Real.exp (-(3 * x)) ≤ s)
    (hc : Real.exp (-3) ≤ c) (hR : R = ⌈K / s⌉₊) (hJ : J = ⌈3 / ((s * c) ^ j * s)⌉₊) :
    0 < (s * c) ^ j * s ∧ (R : ℝ) ≤ (K + 1) * Real.exp (3 * (j + 1) * x) ∧
      (J : ℝ) ≤ 4 * Real.exp (3 * j) * Real.exp (3 * (j + 1) * x) := by
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs
  have hc0 : 0 < c := (Real.exp_pos _).trans_le hc
  have hp0 : 0 < (s * c) ^ j * s := by positivity
  have hpx : Real.exp (-(3 * (j + 1) * x + 3 * j)) ≤ (s * c) ^ j * s := by
    have : Real.exp (-(3 * (j + 1) * x + 3 * j)) =
        (Real.exp (-(3 * x)) * Real.exp (-3)) ^ j * Real.exp (-(3 * x)) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [this]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul hs hc (Real.exp_pos _).le hs0.le) _) hs
      (Real.exp_pos _).le (by positivity)
  set p := (s * c) ^ j * s
  have hjx : 0 ≤ (j : ℝ) * x := by positivity
  have hE1 : 1 ≤ Real.exp (3 * (j + 1) * x) := Real.one_le_exp (by positivity)
  refine ⟨hp0, ?_, ?_⟩
  · have h1 := (Nat.ceil_lt_add_one (show 0 ≤ K / s by positivity)).le
    rw [← hR] at h1
    have h2 : 1 / s ≤ Real.exp (3 * (j + 1) * x) := by
      rw [div_le_iff₀ hs0]
      calc (1 : ℝ) = Real.exp (3 * x) * Real.exp (-(3 * x)) := by rw [← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul (Real.exp_le_exp.2 (by linarith)) hs (Real.exp_pos _).le (Real.exp_pos _).le
    have h3 : K / s = K * (1 / s) := by ring
    rw [h3] at h1
    have h4 := mul_le_mul_of_nonneg_left h2 hK
    linarith
  · have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 3 / p by positivity)).le
    rw [← hJ] at h1
    have h2 : 1 / p ≤ Real.exp (3 * j) * Real.exp (3 * (j + 1) * x) := by
      rw [div_le_iff₀ hp0]
      calc (1 : ℝ) = Real.exp (3 * j) * Real.exp (3 * (j + 1) * x) * Real.exp (-(3 * (j + 1) * x + 3 * j)) := by
            rw [← Real.exp_add, ← Real.exp_add,
              show 3 * (j : ℝ) + 3 * (j + 1) * x + -(3 * (j + 1) * x + 3 * j) = 0 by ring, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left hpx (by positivity)
    have h3 : 1 ≤ Real.exp (3 * j) * Real.exp (3 * (j + 1) * x) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hE1
    have h4 : 3 / p = 3 * (1 / p) := by ring
    rw [h4] at h1
    linarith

/-- Final algebra of the count. -/
theorem win_count_final {c1 Z K F E N H R J j : ℝ} (hc1 : 0 ≤ c1) (hZ : 0 ≤ Z) (_hE : 0 ≤ E) (_hF : 0 ≤ F)
    (_hK : 0 ≤ K) (_hN : 0 ≤ N) (hH : 0 ≤ H) (hj : 0 ≤ j) (hR0 : 0 ≤ R) (hJ0 : 0 ≤ J) (hNH : N + H ≤ c1 * Z)
    (hR : R ≤ (K + 1) * E) (hJ : J ≤ 4 * F * E) :
    (H + N) * R + ((N + H) * j + N) * J ≤ c1 * ((K + 1) + 4 * (j + 1) * F) * E * Z := by
  have a1 : (H + N) * R ≤ (c1 * Z) * ((K + 1) * E) := mul_le_mul (by linarith) hR hR0 (by positivity)
  have a2 : ((N + H) * j + N) * J ≤ (c1 * Z * (j + 1)) * (4 * F * E) := by
    refine mul_le_mul ?_ hJ hJ0 (by positivity)
    have := mul_le_mul_of_nonneg_right hNH hj
    linarith
  linarith

/-- The gate count. -/
theorem win_count {ℓ K : ℝ} (hℓ : 0 ≤ ℓ) (hK : 0 ≤ K) (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (b M : ℝ) (N H R J : ℕ),
    0 < b → b ≤ 2 / 3 → 1 ≤ M → N = ⌈2 * M * ℓ⌉₊ → H = ⌈1 / b⌉₊ → R = ⌈K / (1 - b) ^ N⌉₊ →
    J = ⌈3 / (((1 - b) ^ N * winOneC b H) ^ j * (1 - b) ^ N)⌉₊ →
    0 < ((1 - b) ^ N * winOneC b H) ^ j * (1 - b) ^ N ∧
    (((H + N) * R + ((N + H) * j + N) * J : ℕ) : ℝ) ≤ C * Real.exp (C * (b * M)) * (M + 1 / b) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (2 * ℓ + 3) * ((K + 1) + 4 * (j + 1) * Real.exp (3 * j)) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    have h0 : 0 ≤ 4 * ((j : ℝ) + 1) * Real.exp (3 * j) := by positivity
    rw [hD]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 3 * (j + 1) * (2 * ℓ + 1) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  refine ⟨D + g, by linarith, ?_⟩
  intro b M N H R J hb0 hb hM hN hH hR hJ
  have hbi : 1 ≤ 1 / b := by rw [le_div_iff₀ hb0]; linarith
  have hN' : (N : ℝ) ≤ (2 * ℓ + 1) * M := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * M * ℓ by positivity)).le
    rw [← hN] at this
    linarith
  have hH1 : (H : ℝ) ≤ 1 / b + 1 := by
    rw [hH]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hH2 : 1 / b ≤ H := by rw [hH]; exact Nat.le_ceil _
  have hHn : 1 ≤ H := by exact_mod_cast hbi.trans hH2
  obtain ⟨m1, m2⟩ := win_mass_lower hb0 hb hN' hH1 hH2 hHn
  have hbM : 0 ≤ b * M := by positivity
  obtain ⟨hp0, hRb, hJb⟩ := win_rounds (j := j) (by positivity) hK m1 m2 hR hJ
  refine ⟨hp0, ?_⟩
  have hNH : (N : ℝ) + H ≤ (2 * ℓ + 3) * (M + 1 / b) := by
    have : 0 ≤ (2 * ℓ + 1) * (1 / b) := by positivity
    linarith
  have hZ : 0 ≤ M + 1 / b := by positivity
  have hfin := win_count_final (by linarith) hZ (Real.exp_pos _).le (Real.exp_pos (3 * (j : ℝ))).le hK
    (Nat.cast_nonneg N) (Nat.cast_nonneg H) (Nat.cast_nonneg j) (Nat.cast_nonneg R) (Nat.cast_nonneg J) hNH hRb hJb
  rw [← hD] at hfin
  push_cast
  refine hfin.trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (by linarith)) hZ)
  have h1 : 0 ≤ D * (b * M) := by positivity
  have h2 : 3 * ((j : ℝ) + 1) * ((2 * ℓ + 1) * (b * M)) = g * (b * M) := by rw [hg]; ring
  rw [h2, add_mul]
  linarith

/-! ## The theorem -/

/-- **Two-part theorem** (statement). Let `w` be a probability vector on the edges, `A` a set of sites with crossing
weight `b = cutW w A ∈ (0, 2/3]`. Inside the parts `w` is `(1 − b)` times the mixture, with weights `c₁, c₂`, of the
images of a weight `w₁` on `a₁ = |A|` sites and a weight `w₂` on `a₂ = |Aᶜ|` sites; `τᵢ` gates drawn from `wᵢ` have
forward `k`-error at most `1/4` on part `i`, and `τᵢ ≤ cᵢ M`. Then `T₁ ≤ C e^{C b M} (M + 1/b)` gates drawn from `w`
have forward `k`-error at most `1/4`. `C` and the minimal size `m₀` of the parts depend on `q` and `k` only. -/
def WinTwoPart (q k : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ m₀ : ℕ, ∀ (n : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (a₁ a₂ : ℕ) (s₁ : Fin a₁ ↪ Fin n)
    (s₂ : Fin a₂ ↪ Fin n) (w₁ : Edge a₁ → ℝ) (w₂ : Edge a₂ → ℝ) (b c₁ c₂ M : ℝ) (τ₁ τ₂ : ℕ),
    m₀ ≤ a₁ → m₀ ≤ a₂ → (∀ x, x ∈ A ↔ ∃ j, s₁ j = x) → (∀ x, x ∈ Aᶜ ↔ ∃ j, s₂ j = x) →
    IsProbW w → IsProbW w₁ → IsProbW w₂ → 0 ≤ c₁ → 0 ≤ c₂ → c₁ + c₂ = 1 → cutW w A = b → 0 < b → b ≤ 2 / 3 →
    (∀ e, ¬ IsConflict A e → w e = (1 - b) * (c₁ * pushW s₁ w₁ e + c₂ * pushW s₂ w₂ e)) →
    1 ≤ τ₁ → 1 ≤ τ₂ → (τ₁ : ℝ) ≤ c₁ * M → (τ₂ : ℝ) ≤ c₂ * M →
    AFwdLe (iidLawW a₁ q w₁ τ₁) k (1 / 4) → AFwdLe (iidLawW a₂ q w₂ τ₂) k (1 / 4) →
    ∃ T₁ : ℕ, (T₁ : ℝ) ≤ C * Real.exp (C * (b * M)) * (M + 1 / b) ∧ AFwdLe (iidLawW n q w T₁) k (1 / 4)

/-- **K3, the two-part theorem**, from `0 < pathGap q k`. -/
theorem win_twoPart (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < pathGap q k) : WinTwoPart q k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  -- accuracies
  set ε : ℝ := 1 / 1600 with hεd
  have hε : 0 < ε := by norm_num [hεd]
  obtain ⟨C, hC, m₁, hst⟩ := win_static hq hΔ (pathGapGe_pathGap q k) hε
  set t : ℝ := 1 / (80 * k) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 80 := by
    rw [ht]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set η : ℝ := t ^ 4 / (k : ℝ) ^ 2 with hηd
  have hη0 : 0 < η := by positivity
  have hkη : (k : ℝ) ^ 2 * η = t ^ 4 := by rw [hηd]; field_simp
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hη0) (by norm_num : (2 / 5 : ℝ) < 1)
  obtain ⟨X, hX⟩ := exists_nat_ge (2 * (q : ℝ) ^ 2 / η)
  set m₂ : ℕ := X + 2 * k with hm₂
  have hqm₂ : m₂ ≤ q ^ m₂ := (Nat.lt_pow_self (by omega)).le
  have hqm : 2 * k ≤ q ^ m₂ := le_trans (by omega) hqm₂
  have hqη : (q : ℝ) ^ 2 / ((q : ℝ) ^ m₂) ^ 2 ≤ η / 2 := by
    have h1 : (X : ℝ) ≤ (q : ℝ) ^ m₂ := by
      have : X ≤ q ^ m₂ := le_trans (by omega) hqm₂
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ m₂ := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
    have h3 : 2 * (q : ℝ) ^ 2 / η ≤ ((q : ℝ) ^ m₂) ^ 2 := by nlinarith
    rw [div_le_iff₀ hη0] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- repetitions
  set K : ℝ := 2 * C * Real.log ((4 * k * Real.log q * C + ε) / ε) with hK
  have hK0 : 0 ≤ K := by
    have hl : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have : 0 ≤ 4 * (k : ℝ) * Real.log q * C := by positivity
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε]
    linarith
  set e : ℝ := 1 / (20 * (K + 1 + (j + 1))) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  set ℓ : ℝ := Real.log (4 / e) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)
  obtain ⟨C', hC', hcount⟩ := win_count hℓ0 hK0 j
  refine ⟨C', hC', max m₁ m₂, ?_⟩
  intro n w A a₁ a₂ s₁ s₂ w₁ w₂ b c₁ c₂ M τ₁ τ₂ ha₁ ha₂ hs₁ hs₂ hw hw₁ hw₂ hc₁ hc₂ hc hcut hb0 hb hin hτ₁ hτ₂ hM₁
    hM₂ h₁ h₂
  have hcard : ∀ {a : ℕ} (s : Fin a ↪ Fin n) (B : Finset (Fin n)), (∀ x, x ∈ B ↔ ∃ j, s j = x) → B.card = a := by
    intro a s B hB
    have : B = Finset.univ.map s := by
      ext x
      simp [hB]
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hA := hcard s₁ A hs₁
  have hA' := hcard s₂ Aᶜ hs₂
  set v : Edge n → ℝ := fun e => c₁ * pushW s₁ w₁ e + c₂ * pushW s₂ w₂ e with hv
  set u : Edge n → ℝ := fun e => if IsConflict A e then w e / b else 0 with hu
  have hp1 := hw₁.pushW s₁
  have hp2 := hw₂.pushW s₂
  have hv0 : ∀ e, IsConflict A e → v e = 0 := by
    have key : ∀ {a : ℕ} (s : Fin a ↪ Fin n) (w' : Edge a → ℝ) (B : Finset (Fin n)), (∀ x, x ∈ B ↔ ∃ j, s j = x) →
        ∀ e : Edge n, (e.1.1 ∉ B ∨ e.1.2 ∉ B) → pushW s w' e = 0 := by
      intro a s w' B hB e he
      refine Finset.sum_eq_zero fun e' _ => ite_eq_right ?_
      rintro rfl
      rcases he with he | he
      · exact he ((hB _).2 ⟨_, rfl⟩)
      · exact he ((hB _).2 ⟨_, rfl⟩)
    intro e he
    have h1 : pushW s₁ w₁ e = 0 := key s₁ w₁ A hs₁ e (he.elim (fun h => Or.inr h.2) fun h => Or.inl h.1)
    have h2 : pushW s₂ w₂ e = 0 := key s₂ w₂ Aᶜ hs₂ e (he.elim (fun h => Or.inl (by simpa using h.1))
      fun h => Or.inr (by simpa using h.2))
    simp [hv, h1, h2]
  have hsplit : WinSplit w A b v u := by
    refine ⟨hb0, hb, ⟨fun e => ?_, ?_⟩, ⟨fun e => ?_, ?_⟩, hv0, fun e he => ite_eq_right he, fun e => ?_⟩
    · exact add_nonneg (mul_nonneg hc₁ (hp1.1 e)) (mul_nonneg hc₂ (hp2.1 e))
    · simp only [hv, Finset.sum_add_distrib, ← Finset.mul_sum, hp1.2, hp2.2]
      linarith
    · simp only [hu]
      split_ifs
      exacts [div_nonneg (hw.1 e) hb0.le, le_rfl]
    · simp only [hu]
      rw [← Finset.sum_filter, ← Finset.sum_div, div_eq_one_iff_eq hb0.ne', ← hcut]
      rfl
    · by_cases he : IsConflict A e
      · simp only [hu, ite_eq_left he, hv0 e he]
        field_simp
        ring
      · simp only [hu, ite_eq_right he, hin e he, hv]
        ring
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ τ₁ := by exact_mod_cast hτ₁
    nlinarith
  have hM0 : 0 < M := by linarith
  set N := ⌈2 * M * ℓ⌉₊ with hN
  set H := ⌈1 / b⌉₊ with hH
  set s := (1 - b) ^ N with hs
  have hs0 : 0 < s := pow_pos (by linarith) _
  have hs1 : s ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  set R := ⌈K / s⌉₊ with hR
  set p := (s * winOneC b H) ^ j * s with hp
  set J := ⌈3 / p⌉₊ with hJ
  obtain ⟨hp0, hT⟩ := hcount b M N H R J hb0 hb hM1 hN hH hR hJ
  refine ⟨_, hT, aFwdLe_of_winErr hw ?_⟩
  have hquiet : WinErr q k (winAvg v ^ N) (winP A) e := by
    refine (win_quiet (by omega) hs₁ hs₂ hw₁ hw₂ hc₁ hc₂ hc hτ₁ hτ₂ hM₁ hM₂ h₁ h₂ N).mono ?_
    have h1 : ℓ ≤ N / (2 * M) := by
      rw [le_div_iff₀ (by positivity)]
      have := Nat.le_ceil (2 * M * ℓ)
      rw [← hN] at this
      linarith
    calc 4 * Real.exp (-(N / (2 * M))) ≤ 4 * Real.exp (-ℓ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
      _ = e := by rw [Real.exp_neg, hℓ, Real.exp_log (by positivity)]; field_simp
  have hRs : K ≤ s * R := by
    have := Nat.le_ceil (K / s)
    rw [← hR, div_le_iff₀ hs0] at this
    linarith
  have hcore := win_err_core (J := J) hq hsplit (hst n A (by rw [hA]; exact le_trans (le_max_left _ _) ha₁)
    (by rw [hA']; exact le_trans (le_max_left _ _) ha₂)) hC hε (H := H) (N := N) (R := R) (j := j) (m := m₂)
    (by
      have := Nat.le_ceil (1 / b)
      rw [← hH, div_le_iff₀ hb0] at this
      linarith) hRs (by omega) (by rw [hA]; exact le_trans (le_max_right _ _) ha₁)
    (by rw [hA']; exact le_trans (le_max_right _ _) ha₂) hqm (η := η) (by linarith)
    (by
      rw [hkη]
      have : t ^ 4 ≤ 1 ^ 4 / 2 := by
        have := pow_le_pow_left₀ ht0.le ht1 4
        norm_num at this ⊢
        linarith
      linarith) he0.le hquiet
  refine hcore.mono ?_
  have b1 : √ε ≤ 1 / 40 := by
    rw [hεd, show (1 / 1600 : ℝ) = (1 / 40) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have b2 : 4 * (k : ℝ) ^ 2 * η ≤ 1 / 40 := by
    rw [mul_assoc, hkη]
    have := pow_le_pow_left₀ ht0.le ht1 4
    norm_num at this ⊢
    linarith
  have b3 : k * √(√((k : ℝ) ^ 2 * η)) ≤ 1 / 80 := by
    rw [hkη, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq ht0.le, ht]
    apply le_of_eq
    field_simp
  have b4 : (R * s + (j + 1)) * e ≤ 1 / 20 := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ K / s by positivity)).le
    rw [← hR] at h1
    have h2 : R * s ≤ K + 1 := by
      have := mul_le_mul_of_nonneg_right h1 hs0.le
      rw [add_mul, div_mul_cancel₀ _ hs0.ne'] at this
      linarith
    have h3 : (R * s + (j + 1)) * e ≤ (K + 1 + (j + 1)) * e := mul_le_mul_of_nonneg_right (by linarith) he0.le
    refine h3.trans (le_of_eq ?_)
    rw [he]
    have : (K + 1 + (j + 1)) ≠ 0 := by positivity
    field_simp
  have b5 : (1 - p) ^ J ≤ 1 / 10 := by
    have hp1 : p ≤ 1 := by
      obtain ⟨-, r, hr, -⟩ := (((win_quiet_split hsplit N).mul (win_oneCross_split hsplit H)).pow j).mul
        (win_quiet_split hsplit N)
      linarith [hr.nonneg]
    have h1 : 3 ≤ J * p := by
      have := Nat.le_ceil (3 / p)
      rwa [← hJ, div_le_iff₀ hp0] at this
    calc (1 - p) ^ J ≤ Real.exp (-p) ^ J := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = Real.exp (J * -p) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 10 := by
        rw [Real.exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have h2 := Real.exp_one_gt_d9
        have h3 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        norm_num at h3 ⊢
        linarith
  linarith

end StrongKDesign

end
