import Misc.Designs.StrongDesign.Theorem3bPath
import Misc.Designs.StrongDesign.Coins
import Misc.Designs.StrongDesign.DepthStatement
import Misc.Designs.StrongDesign.Theorem3bBands
import Misc.Designs.StrongDesign.Theorem3bRun
import Misc.Designs.StrongDesign.Theorem3bTail

/-!
# Theorems 3b and 3b': absorption from boundary matchings

Note `Designs/TwoCopies/note/depth_proofs.md`, Section 4. The proof runs the voter model with conflict-indexed coins
(Lemma I, `Theorem3bRun`), shows that on the event `Good` every run is absorbed (`Theorem3bPath`, with the band count of
`Theorem3bBands`) and bounds `Pr[not Good]` by the union bound and the exponential Markov inequality
(`Theorem3bTail`).

* Theorem 3b: slope `0.3` and Markov parameter `λ = 0.3`, `M = 4 (n + b)`; each window pair contributes
  `e^{−0.3 b} r^{k+1}` with `r = e^{0.09}(p e^{−0.3} + (1 − p) e^{0.3}) ≤ 0.95`, so
  `Pr[not Good] ≤ 76 (n + b) e^{−0.3 b} ≤ 191 n e^{−0.15 b}`.
* Theorem 3b': slope `1/7` and `λ = log q`, `M = 7 (n + b)`; `Pr[not Good] ≤ 7 M q^{−b} = 49 (n + b) q^{−b}`.

## Main results

* `theorem3b : Theorem3b`, `corollary3b : Corollary3b`, `theorem3b' : Theorem3b'`.
-/

open Finset StrongDesign.Coins StrongDesign.Thm3b

noncomputable section

namespace StrongDesign

namespace Thm3b

theorem bandCount_le_log (n b : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (bandCount n b : ℝ) ≤ Real.log n / Real.log 2 := by
  have hsub : hset n b ⊆ Icc 1 (Nat.log 2 n) := by
    intro h hh
    rw [hset, Finset.mem_filter, Finset.mem_Icc] at hh
    rw [Finset.mem_Icc]
    refine ⟨hh.1.1, Nat.le_log_of_pow_le (by norm_num) ?_⟩
    have h1 : 2 ^ (h - 1) ≤ 2 ^ (h - 1) * b := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h1 : bandCount n b ≤ Nat.log 2 n := by
    have := Finset.card_le_card hsub
    rwa [Nat.card_Icc, Nat.add_sub_cancel, card_hset] at this
  have h2 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h3 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have : (bandCount n b : ℝ) ≤ Nat.log 2 n := by exact_mod_cast h1
  nlinarith

theorem mul_exp_le (b : ℝ) (hb : 0 ≤ b) : b * Real.exp (-0.15 * b) ≤ 2.8 := by
  have hE := Real.quadratic_le_exp_of_nonneg (x := 0.15 * b) (by positivity)
  have hy := Real.exp_pos (-0.15 * b)
  have h1 : Real.exp (-0.15 * b) * Real.exp (0.15 * b) = 1 := by rw [← Real.exp_add]; norm_num
  have hpoly : b ≤ 2.8 * (1 + 0.15 * b + (0.15 * b) ^ 2 / 2) := by nlinarith [sq_nonneg (b - 9.2)]
  calc b * Real.exp (-0.15 * b) ≤ 2.8 * (1 + 0.15 * b + (0.15 * b) ^ 2 / 2) * Real.exp (-0.15 * b) :=
        mul_le_mul_of_nonneg_right hpoly hy.le
    _ ≤ 2.8 * Real.exp (0.15 * b) * Real.exp (-0.15 * b) := by gcongr
    _ = 2.8 := by rw [mul_assoc, mul_comm (Real.exp _), h1, mul_one]

theorem final3b (n b : ℕ) (hn : 2 ≤ n) :
    ((4 * (n + b) : ℕ) : ℝ) * (Real.exp (-0.3 * b) * 19) ≤ 191 * n * Real.exp (-0.15 * b) := by
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set y := Real.exp (-0.15 * b) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsq : Real.exp (-0.3 * b) = y * y := by rw [hy, ← Real.exp_add]; congr 1; ring
  have hby := mul_exp_le b hb0
  rw [hsq]
  push_cast
  have h1 : (n : ℝ) * y ≤ n := by nlinarith
  have h2 : 76 * ((n : ℝ) * y + b * y) ≤ 191 * n := by nlinarith
  nlinarith

theorem log_191_le : Real.log 191 ≤ 5.28 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : Real.exp 5.28 = Real.exp 1 ^ 5 * Real.exp 0.28 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 0.28) (by norm_num)
  have h3 : (2.718 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  rw [he]
  calc (191 : ℝ) ≤ 2.718 ^ 5 * (1 + 0.28 + 0.28 ^ 2 / 2) := by norm_num
    _ ≤ Real.exp 1 ^ 5 * Real.exp 0.28 := mul_le_mul h3 h2 (by norm_num) (by positivity)

end Thm3b

/-- Theorem 3b. -/
theorem theorem3b : Theorem3b := by
  intro n q L R b S V f hq hn hf hS hb hR
  have hpos : 0 ≤ 191 * (n : ℝ) * Real.exp (-0.15 * b) := by positivity
  by_cases hV : Absorbed V
  · rw [alphaFrom_of_absorbed q S hV]; exact hpos
  set M := 4 * (n + b) with hMdef
  set N := L + 2 * M with hNdef
  set r := Real.exp (0.3 * 0.3) * (coefP q * Real.exp (-0.3) + (1 - coefP q) * Real.exp 0.3) with hr
  have hSig := sigmaF_nonneg hf
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hR' : 2 + 4 * b / (0.3 : ℝ) + 2 * bandCount n b + 16 / (0.3 : ℝ) * sigmaF n f < R := by
    have e1 : 4 * (b : ℝ) / 0.3 = 40 / 3 * b := by norm_num; ring
    have e2 : 16 / (0.3 : ℝ) = 160 / 3 := by norm_num
    rw [e1, e2]; linarith
  have hM : (n : ℝ) + b ≤ 0.3 * (M : ℝ) := by
    rw [hMdef]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have key := alpha_le_markov q S V (θ := 0.3) (b := b) (M := M)
    (fun a k ξ => Real.exp (0.3 * (0.3 * ((k : ℝ) + 1) - b - csum ξ a (a + k + 1))))
    (fun _ _ _ => (Real.exp_pos _).le)
    (fun a k ξ h => Real.one_le_exp (by linarith))
    (fun ξ hg => absorbed_of_good hf hS (by norm_num) hb hM hR' hV hg) N (by omega)
  refine le_trans key ?_
  have hr0 : 0 ≤ r := rate3b_nonneg q
  have hr1 : r ≤ 0.95 := rate3b_le q hq
  have hE : ∀ a ∈ range M, ∀ k ∈ range M, ∑ ω : Fin N → Bool, wt q ω *
      Real.exp (0.3 * (0.3 * ((k : ℝ) + 1) - b - csum (extC ω) a (a + k + 1))) =
      Real.exp (-0.3 * b) * r ^ (k + 1) := by
    intro a ha k hk
    have ha' := Finset.mem_range.1 ha
    have hk' := Finset.mem_range.1 hk
    have h := sum_wt_exp_csum q N a (k + 1) (by omega) 0.3 (0.3 * ((k : ℝ) + 1) - b)
    simp only [← Nat.add_assoc] at h
    rw [h, hr, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring
  have hgeo : ∑ k ∈ range M, r ^ (k + 1) ≤ 19 := by
    have hg := geom_range_le hr0 (by linarith) M
    have : ∑ k ∈ range M, r ^ (k + 1) = r * ∑ k ∈ range M, r ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => pow_succ' r k
    rw [this]
    have h1 : r * (1 / (1 - r)) ≤ 19 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    calc r * ∑ k ∈ range M, r ^ k ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hg hr0
      _ ≤ 19 := h1
  calc ∑ a ∈ range M, ∑ k ∈ range M, ∑ ω : Fin N → Bool, wt q ω *
        Real.exp (0.3 * (0.3 * ((k : ℝ) + 1) - b - csum (extC ω) a (a + k + 1)))
      = ∑ a ∈ range M, ∑ k ∈ range M, Real.exp (-0.3 * b) * r ^ (k + 1) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun k hk => hE a ha k hk
    _ = (M : ℝ) * (Real.exp (-0.3 * b) * ∑ k ∈ range M, r ^ (k + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (M : ℝ) * (Real.exp (-0.3 * b) * 19) := by
        gcongr
    _ ≤ 191 * n * Real.exp (-0.15 * b) := final3b n b hn

/-- Corollary 3b. -/
theorem corollary3b : Corollary3b := by
  intro n q L R S V f tol hq hn hf hS htol htol1 hR
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set Lt := Real.log (n / tol) with hLt
  set Lg := Real.log (191 * n / tol) with hLg
  have hsplit : Lg = Real.log 191 + Lt := by
    rw [hLg, hLt, mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have hnt : (n : ℝ) ≤ n / tol := by rw [le_div_iff₀ htol]; nlinarith
  have hLtn : Real.log n ≤ Lt := Real.log_le_log hnpos hnt
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have h191 : 0 < Real.log 191 := Real.log_pos (by norm_num)
  have hLg0 : 0 < Lg := by rw [hsplit]; linarith
  set b := ⌈20 / 3 * Lg⌉₊ with hbdef
  have hb1 : 1 ≤ b := Nat.ceil_pos.2 (by positivity)
  have hbup : (b : ℝ) < 20 / 3 * Lg + 1 := Nat.ceil_lt_add_one (by positivity)
  have hblo : 20 / 3 * Lg ≤ b := Nat.le_ceil _
  have hH := Thm3b.bandCount_le_log n b (by omega) hb1
  have hl2 := Real.log_two_gt_d9
  have hH' : 2 * (bandCount n b : ℝ) ≤ 2.886 * Lt := by
    have h1 : Real.log n / Real.log 2 ≤ Real.log n / 0.6931 :=
      div_le_div_of_nonneg_left hlogn.le (by norm_num) (by linarith)
    have h2 : Real.log n / 0.6931 ≤ Lt / 0.6931 := div_le_div_of_nonneg_right hLtn (by norm_num)
    have h3 : 2 * (Lt / 0.6931) ≤ 2.886 * Lt := by
      rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; nlinarith [hLtn, hlogn]
    linarith
  have h191' := Thm3b.log_191_le
  have hR' : 54 * sigmaF n f + 14 * b + 2 * bandCount n b + 3 ≤ R := by
    rw [hsplit] at hbup
    nlinarith
  refine le_trans (theorem3b n q L R b S V f hq hn hf hS hb1 hR') ?_
  have hexp : Real.exp (-0.15 * b) ≤ tol / (191 * n) := by
    have h1 : Real.exp (-0.15 * b) ≤ Real.exp (-Lg) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-Lg) = tol / (191 * n) := by
      rw [Real.exp_neg, hLg, Real.exp_log (by positivity)]; field_simp
    linarith
  calc 191 * (n : ℝ) * Real.exp (-0.15 * b) ≤ 191 * n * (tol / (191 * n)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = tol := by field_simp

/-- Theorem 3b'. -/
theorem theorem3b' : Theorem3b' := by
  intro n q L R b S V f hq hn hf hS hb hR
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hpos : 0 ≤ 49 * ((n : ℝ) + b) / (q : ℝ) ^ b := by positivity
  by_cases hV : Absorbed V
  · rw [alphaFrom_of_absorbed q S hV]; exact hpos
  set M := 7 * (n + b) with hMdef
  set N := L + 2 * M with hNdef
  have hSig := sigmaF_nonneg hf
  have hR' : 2 + 4 * b / (1 / 7 : ℝ) + 2 * bandCount n b + 16 / (1 / 7 : ℝ) * sigmaF n f < R := by
    have e1 : 4 * (b : ℝ) / (1 / 7) = 28 * b := by ring
    have e2 : 16 / (1 / 7 : ℝ) = 112 := by norm_num
    rw [e1, e2]; linarith
  have hM : (n : ℝ) + b ≤ 1 / 7 * (M : ℝ) := by rw [hMdef]; push_cast; linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have key := alpha_le_markov q S V (θ := 1 / 7) (b := b) (M := M)
    (fun a k ξ => Real.exp (Real.log q * (((k / 7 : ℕ) : ℝ) - b - csum ξ a (a + k + 1))))
    (fun _ _ _ => (Real.exp_pos _).le)
    (fun a k ξ h => by
      refine Real.one_le_exp (mul_nonneg hlq ?_)
      have h7 : ((7 * (csum ξ a (a + k + 1) + b) : ℤ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have h7' : 7 * (csum ξ a (a + k + 1) + b) < ((k + 1 : ℕ) : ℤ) := by exact_mod_cast h7
      have h8 : csum ξ a (a + k + 1) + b ≤ ((k / 7 : ℕ) : ℤ) := by omega
      have h8' : ((csum ξ a (a + k + 1) : ℤ) : ℝ) + (b : ℝ) ≤ ((k / 7 : ℕ) : ℝ) := by
        have := (Int.cast_le (R := ℝ)).2 h8
        rwa [Int.cast_add, Int.cast_natCast, Int.cast_natCast] at this
      linarith)
    (fun ξ hg => absorbed_of_good hf hS (by norm_num) hb hM hR' hV hg) N (by omega)
  refine le_trans key ?_
  have hmean : coefP q * Real.exp (-Real.log q) + (1 - coefP q) * Real.exp (Real.log q) = coefEta q := by
    rw [Real.exp_neg, Real.exp_log hq0]
    unfold coefP coefEta
    field_simp
    ring
  have hE : ∀ a ∈ range M, ∀ k ∈ range M, ∑ ω : Fin N → Bool, wt q ω *
      Real.exp (Real.log q * (((k / 7 : ℕ) : ℝ) - b - csum (extC ω) a (a + k + 1))) =
      (q : ℝ) ^ (k / 7) * coefEta q ^ (k + 1) / (q : ℝ) ^ b := by
    intro a ha k hk
    have ha' := Finset.mem_range.1 ha
    have hk' := Finset.mem_range.1 hk
    have h := sum_wt_exp_csum q N a (k + 1) (by omega) (Real.log q) (((k / 7 : ℕ) : ℝ) - b)
    simp only [← Nat.add_assoc] at h
    rw [h, hmean]
    have he : Real.exp (Real.log q * (((k / 7 : ℕ) : ℝ) - b)) = (q : ℝ) ^ (k / 7) / (q : ℝ) ^ b := by
      rw [show Real.log q * (((k / 7 : ℕ) : ℝ) - b) = ((k / 7 : ℕ) : ℝ) * Real.log q - (b : ℝ) * Real.log q by
        ring, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hq0]
    rw [he]; ring
  have hsum := sum_pow_div_seven_le q hq (n + b)
  calc ∑ a ∈ range M, ∑ k ∈ range M, ∑ ω : Fin N → Bool, wt q ω *
        Real.exp (Real.log q * (((k / 7 : ℕ) : ℝ) - b - csum (extC ω) a (a + k + 1)))
      = ∑ a ∈ range M, ∑ k ∈ range M, (q : ℝ) ^ (k / 7) * coefEta q ^ (k + 1) / (q : ℝ) ^ b :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun k hk => hE a ha k hk
    _ = (M : ℝ) * ((∑ k ∈ range M, (q : ℝ) ^ (k / 7) * coefEta q ^ (k + 1)) / (q : ℝ) ^ b) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_div]
    _ ≤ (M : ℝ) * (7 / (q : ℝ) ^ b) := by
        gcongr
    _ = 49 * ((n : ℝ) + b) / (q : ℝ) ^ b := by
        rw [hMdef]; push_cast; ring

end StrongDesign
