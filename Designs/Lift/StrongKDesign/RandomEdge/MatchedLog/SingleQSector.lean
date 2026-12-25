import StrongKDesign.Graph.Cells.GraphWindow
import StrongKDesign.RandomEdge.Exp.Base
import StrongKDesign.Tools.BellDefect.BlockFamily
import StrongKDesign.Tools.BellDefect.SingleConst
import StrongKDesign.Tools.BellDefect.SingleDecay

/-!
# The two remainder terms of the `Q`-sector decay for random edges

The abstract decay theorem of `StrongKDesign/Tools/BellDefect/SingleDecay.lean` is applied to a block family on a graph
`G` with block length `M = rsM q k Δ`; its bound has two terms.

* `rs_first_le`, `rs_second_le`: the two terms, bounded by closed-form constants.
* `add_card_edgeFinset_le_sq`: `n + |E(G)| ≤ n²`.
* `nonempty_of_connOn`: a set of sites connected by edges is nonempty.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- `n + |E(G)| ≤ n²`. -/
theorem add_card_edgeFinset_le_sq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    n + G.edgeFinset.card ≤ n ^ 2 := by
  have h1 := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin, Nat.choose_two_right] at h1
  rcases n with _ | m
  · simp only [zero_mul, Nat.zero_div, nonpos_iff_eq_zero] at h1
    simp [h1]
  · have h2 : (m + 1) * (m + 1 - 1) / 2 ≤ (m + 1) * (m + 1 - 1) := Nat.div_le_self _ _
    have e : (m + 1) * (m + 1 - 1) + (m + 1) = (m + 1) ^ 2 := by
      rw [Nat.add_sub_cancel]; ring
    omega

/-- A connected edge set on a nonempty vertex set is nonempty. -/
theorem nonempty_of_connOn {V : Type*} {Γ : Finset (Sym2 V)} {U : Finset V} (h : ConnOn Γ U)
    (hU : U.Nonempty) : Γ.Nonempty := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨z, hz, _⟩ := (h.2.1 x).1 hx
  exact ⟨z, hz⟩

/-- The first term of `qsec_decay_of_family` (`Misc/Designs/StrongKDesign/Tools/BellDefect/SingleDecay.lean`), before the
division by `(1 + μ/E)^T`. -/
theorem rs_first_le {C0 aS E x0 c7 c7k qf W b bk D nn kk lq : ℝ} (hC0 : 0 ≤ C0) (haS : 0 ≤ aS) (hE0 : 0 ≤ E)
    (hEn : E ≤ nn ^ 2) (hn1 : 1 ≤ nn) (hk0 : 0 ≤ kk) (hl0 : 0 ≤ lq) (hx : x0 ≤ 2 * nn * kk * lq)
    (hc70 : 0 ≤ c7) (hc7 : c7 ≤ c7k) (hq0 : 0 ≤ qf) (hq1 : qf ≤ 1) (hW0 : 0 ≤ W) (hW : W ≤ nn ^ 2)
    (hb0 : 0 ≤ b) (hb : b ≤ bk) (hD : 0 < D) (hD14 : 1 / D ≤ 14) :
    2 * C0 * (aS * E * x0 + c7 * (qf * (W * (b * E / D)))) ≤
      2 * C0 * nn ^ 4 * (2 * aS * kk * lq + 14 * c7k * bk) := by
  have hn0 : 0 ≤ nn := by linarith
  have hX0 : 0 ≤ 2 * nn * kk * lq := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn0) hk0) hl0
  have hn2 : 0 ≤ nn ^ 2 := by positivity
  have h1 : aS * E * x0 ≤ aS * nn ^ 2 * (2 * nn * kk * lq) :=
    (mul_le_mul_of_nonneg_left hx (mul_nonneg haS hE0)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEn haS) hX0)
  have h3 : nn ^ 3 ≤ nn ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have h1' : aS * nn ^ 2 * (2 * nn * kk * lq) ≤ nn ^ 4 * (2 * aS * kk * lq) := by
    have e : aS * nn ^ 2 * (2 * nn * kk * lq) = nn ^ 3 * (2 * aS * kk * lq) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) haS) hk0) hl0)
  have hbE0 : 0 ≤ b * E / D := div_nonneg (mul_nonneg hb0 hE0) hD.le
  have hbE : b * E / D ≤ bk * nn ^ 2 * 14 := by
    rw [div_eq_mul_one_div]
    calc b * E * (1 / D) ≤ b * E * 14 := mul_le_mul_of_nonneg_left hD14 (mul_nonneg hb0 hE0)
      _ ≤ bk * nn ^ 2 * 14 := mul_le_mul_of_nonneg_right (mul_le_mul hb hEn hE0 (hb0.trans hb)) (by norm_num)
  have hbk0 : 0 ≤ bk * nn ^ 2 * 14 := hbE0.trans hbE
  have h2 : c7 * (qf * (W * (b * E / D))) ≤ c7k * (1 * (nn ^ 2 * (bk * nn ^ 2 * 14))) := by
    refine mul_le_mul hc7 ?_ (mul_nonneg hq0 (mul_nonneg hW0 hbE0)) (hc70.trans hc7)
    refine mul_le_mul hq1 ?_ (mul_nonneg hW0 hbE0) (by norm_num)
    exact mul_le_mul hW hbE hbE0 hn2
  have hsum := add_le_add (h1.trans h1') h2
  calc 2 * C0 * (aS * E * x0 + c7 * (qf * (W * (b * E / D))))
      ≤ 2 * C0 * (nn ^ 4 * (2 * aS * kk * lq) + c7k * (1 * (nn ^ 2 * (bk * nn ^ 2 * 14)))) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hC0)
    _ = 2 * C0 * nn ^ 4 * (2 * aS * kk * lq + 14 * c7k * bk) := by ring

/-- The second term of `qsec_decay_of_family`, with `μ = 1/μ⁻¹`. -/
theorem rs_second_le {C0 c7 c7k qf W lam bL bLk E muI nn : ℝ} (hC0 : 0 ≤ C0) (hc70 : 0 ≤ c7) (hc7 : c7 ≤ c7k)
    (hq0 : 0 ≤ qf) (hq1 : qf ≤ 1) (hW0 : 0 ≤ W) (hW : W ≤ nn ^ 2) (hlam0 : 0 < lam) (hlam : lam ≤ 9 / 10)
    (hbL0 : 0 ≤ bL) (hbL : bL ≤ bLk) (hE1 : 1 ≤ E) (hEn : E ≤ nn ^ 2) (hmuI : 1 ≤ muI) :
    2 * C0 * c7 * (qf * (W * (lam * bL / (2 * (1 - lam))))) * (1 + 1 / muI / E) * E / (1 / muI) ≤
      20 * C0 * c7k * nn ^ 4 * muI * bLk := by
  have hE0 : 0 < E := by linarith
  have hmu0 : 0 < muI := by linarith
  have hn2 : 0 ≤ nn ^ 2 := by positivity
  have hd : 0 < 2 * (1 - lam) := by linarith
  have hX0 : 0 ≤ lam * bL / (2 * (1 - lam)) := div_nonneg (mul_nonneg hlam0.le hbL0) hd.le
  have hX : lam * bL / (2 * (1 - lam)) ≤ 5 * bLk := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg hbL0 (show 0 ≤ 10 * (1 - lam) - lam by linarith),
      mul_le_mul_of_nonneg_right hbL (show 0 ≤ 1 - lam by linarith)]
  have hA0 : 0 ≤ qf * (W * (lam * bL / (2 * (1 - lam)))) := mul_nonneg hq0 (mul_nonneg hW0 hX0)
  have hA : qf * (W * (lam * bL / (2 * (1 - lam)))) ≤ nn ^ 2 * (5 * bLk) := by
    calc qf * (W * (lam * bL / (2 * (1 - lam)))) ≤ 1 * (W * (lam * bL / (2 * (1 - lam)))) :=
          mul_le_mul_of_nonneg_right hq1 (mul_nonneg hW0 hX0)
      _ = W * (lam * bL / (2 * (1 - lam))) := one_mul _
      _ ≤ nn ^ 2 * (5 * bLk) := mul_le_mul hW hX hX0 hn2
  have hm0 : 0 ≤ 1 / muI / E := by positivity
  have hm : 1 + 1 / muI / E ≤ 2 := by
    have : 1 / muI / E ≤ 1 := by
      rw [div_le_one hE0]
      have : 1 / muI ≤ 1 := by rw [div_le_one hmu0]; exact hmuI
      linarith
    linarith
  have hEm : E / (1 / muI) ≤ nn ^ 2 * muI := by
    rw [one_div, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right hEn hmu0.le
  have hc0 : 0 ≤ 2 * C0 * c7 := mul_nonneg (mul_nonneg (by norm_num) hC0) hc70
  have hck0 : 0 ≤ 2 * C0 * c7k := mul_nonneg (mul_nonneg (by norm_num) hC0) (hc70.trans hc7)
  calc 2 * C0 * c7 * (qf * (W * (lam * bL / (2 * (1 - lam))))) * (1 + 1 / muI / E) * E / (1 / muI)
      = 2 * C0 * c7 * (qf * (W * (lam * bL / (2 * (1 - lam))))) * (1 + 1 / muI / E) * (E / (1 / muI)) := by
        ring
    _ ≤ 2 * C0 * c7k * (nn ^ 2 * (5 * bLk)) * 2 * (nn ^ 2 * muI) := by
        refine mul_le_mul ?_ hEm (div_nonneg hE0.le (by positivity)) ?_
        · refine mul_le_mul ?_ hm (by linarith) ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hc7 (mul_nonneg (by norm_num) hC0)) hA hA0 hck0
          · exact mul_nonneg hck0 (hA0.trans hA)
        · exact mul_nonneg (mul_nonneg hck0 (hA0.trans hA)) (by norm_num)
    _ = 20 * C0 * c7k * nn ^ 4 * muI * bLk := by ring

end StrongKDesign

end
