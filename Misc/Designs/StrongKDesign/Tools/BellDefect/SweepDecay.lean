import Designs.KCopies.Step7CloseRecursion.DefectSum
import Designs.KCopies.Step7CloseRecursion.OneGate
import Designs.Graphs.SweepIndex
import Designs.KCopies.Step7CloseRecursion.Close
import Misc.Designs.StrongKDesign.Tools.BellDefect.SweepWindow
import Designs.Constants.PairDefectArith

/-!
# Decay of the `Q`-sector entropy along consecutive graph sweeps: superseded part

The part of `Designs/KCopies/Step7CloseRecursion/DefectSum.lean` that the main line does not use.

## Main declarations

* `qsec_decay_of_family_sweep`: decay of the entropy from a cap on the Bell weights.
-/

noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n g : ℕ}

/-! ## The edge terms of one window -/

section Decay

variable {q r r' k : ℕ} {Δ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Bs : ℕ → List (Edge n)}

/-! ## Decay -/

/-- The static coefficient. -/
def swA (q k g : ℕ) (Δ : ℝ) (ell0 : ℝ) (amax : ℕ) : ℝ := ell0 * lcE q k Δ amax * arbPsweep q k g

/-- **Decay of the `Q`-sector entropy along consecutive graph sweeps**, from a cap on the Bell weights at every time.
The family `(w, A, Γ)` contains the edge blocks (weight `ω`) and the interval blocks of a mixture of orders. -/
theorem qsec_decay_of_family_sweep (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hconn : G.Connected) (hn2 : 2 ≤ n) (hrk : (r + 1) + (r' + 1) ≤ k) (hB : ∀ t, GraphSweep G g (Bs t))
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (Γ : ι → Finset (Sym2 (Fin n)))
    (hw : ∀ i, 0 ≤ w i) (hconnB : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ}
    (hmin : ∀ i, amin ≤ (A i).card) (hmax : ∀ i, (A i).card ≤ amax)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ} (hell0 : 0 ≤ ell0)
    (hmult : ∀ z, ∑ i, (if z ∈ Γ i then w i else 0) ≤ ell0)
    (φ : {z // z ∈ G.edgeFinset} → ι) (hφ : Function.Injective φ) {ω : ℝ} (hω : 0 < ω)
    (hwφ : ∀ z, w (φ z) = ω) (hmem : ∀ z x, x ∈ z.1 → x ∈ A (φ z))
    {P : Type*} [Fintype P] (π : P → ℝ) (hπ0 : ∀ p, 0 ≤ π p) (hπ1 : ∑ p, π p = 1)
    (v : P → (Fin n ≃ Fin n)) {M : ℕ} (hM : 32 * pfW q k ≤ M) (hnM : 2 * M ≤ n)
    (ψ : P × Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ p s, w (ψ (p, s)) = π p)
    (hsubψ : ∀ p (s : Fin (ivN n M)), pathSitesV (v p) (ivLo M s) (ivHi n M s) ⊆ A (ψ (p, s)))
    {L : ℕ} (haL : amax ≤ L) (hL : 1 ≤ L) (hLn : L ≤ n)
    {ρ₀ : LatM} (hρ₀ : ρ₀.PosDef) (htr : ρ₀.trace.re = 1)
    (hcap : ∀ t, ∀ i ≤ (Bs t).length, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ L →
      (bellK α S * gst (r + 1) (r' + 1) α Bs ρ₀ t i).trace.re ≤ 3 * bellU q S)
    {mu : ℝ} (hmu0 : 0 < mu) (hlo : (1 + mu) * stepLam q (1 / 8) < 1)
    (hsmall1 : lem7C q r r' amax * ((1 + mu) / (1 - (1 + mu) * stepLam q (1 / 8)) ^ 2) *
      (swW q k r r' g Δ ell0 amin * (1 / ω)) ≤ 1 / 4)
    (hsmall2 : (swA q k g Δ ell0 amax * (1 + mu) + lem7C q r r' amax *
      ((1 + mu) / (1 - (1 + mu) * stepLam q (1 / 8)) ^ 2) *
        (swW q k r r' g Δ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2))) * (pfGamma * (3 * M)) * mu ≤ 1 / 4)
    {T : ℕ} (hT : 1 ≤ T) :
    swX (r + 1) (r' + 1) α Bs ρ₀ T ≤
      2 * (pfGamma * (3 * M)) * ((swA q k g Δ ell0 amax * (1 + mu) + lem7C q r r' amax *
        ((1 + mu) / (1 - (1 + mu) * stepLam q (1 / 8)) ^ 2) *
          (swW q k r r' g Δ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2))) * swX (r + 1) (r' + 1) α Bs ρ₀ 0 +
        lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) * sdB q k r r') /
          (1 - (1 + mu) * stepLam q (1 / 8))) +
        (∑ i, w i * Rqc.Drel ρ₀ (latIndepCE (r + 1) (r' + 1) α (A i) ρ₀)) / 4) / (1 + mu) ^ T
      + 2 * (pfGamma * (3 * M)) * lem7C q r r' amax * (1 / (q : ℝ) ^ amin *
          (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L * ∑ i, w i)) * (1 + mu) / mu := by
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hβ : ∀ m, 0 ≤ stepBeta (sdB0 q k) 36 m := stepBeta_nonneg (sdB0_nonneg hq k) (by norm_num)
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hpd := fun t => posDef_winState (r + 1) (r' + 1) α Bs hρ₀ t
  have htrt : ∀ t, (winState (r + 1) (r' + 1) α Bs ρ₀ t).trace.re = 1 := fun t => by
    rw [trace_winState]; exact htr
  have hpq : (0 : ℝ) ≤ 1 / (q : ℝ) ^ amin := by positivity
  have hW0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hb := sdB_nonneg hq k r r'
  have hmc : 0 ≤ sdCS q k r r' * lcF q k Δ / (1 - stepLam q (1 / 8)) :=
    div_nonneg (mul_nonneg (sdCS_nonneg hq k r r') (lcF_nonneg hq1 k hΔ)) (by linarith)
  have hWm : 0 ≤ swW q k r r' g Δ ell0 amin :=
    mul_nonneg (mul_nonneg (mul_nonneg hpq hmc) (by positivity)) (swK_nonneg hq1 k)
  have hPs : 0 ≤ arbPsweep q k g := by
    unfold arbPsweep
    have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq1)
    positivity
  have hprod : ∀ t, 0 ≤ swX (r + 1) (r' + 1) α Bs ρ₀ t - swX (r + 1) (r' + 1) α Bs ρ₀ (t + 1) := fun t => by
    rw [← sum_Drel_gst _ _ α Bs hρ₀ htr t]
    exact Finset.sum_nonneg fun j hj => Drel_gate_nonneg hρ₀ t (Finset.mem_range.1 hj).le
  set y : ℕ → ℝ := fun t => ∑ i, w i * Rqc.Drel (winState (r + 1) (r' + 1) α Bs ρ₀ t)
    (latIndepCE (r + 1) (r' + 1) α (A i) (winState (r + 1) (r' + 1) α Bs ρ₀ t)) with hy
  have hy0 : ∀ t, 0 ≤ y t := fun t =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Drel_latIndepCE_nonneg _ (hpd t))
  have hJ := sum_edgeJ_le (k := k) hq1 hB hρ₀ htr (y := y) (ω := ω)
    fun t => sum_edgeDF_le_blocks w A G hq1 φ hφ hω hwφ hmem hw (hpd t) (htrt t)
  refine sweep_close (x := swX (r + 1) (r' + 1) α Bs ρ₀) (y := y)
    (Z := fun t => ∑ i, w i * bellH α sdR (A i) (winState (r + 1) (r' + 1) α Bs ρ₀ t))
    (a := swA q k g Δ ell0 amax) (β := lem7C q r r' amax) (C0 := pfGamma * (3 * M))
    (A1 := swW q k r r' g Δ ell0 amin * (1 / ω))
    (A2 := swW q k r r' g Δ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2))
    (F0 := 1 / (q : ℝ) ^ amin * ((∑ i, w i) * sdB q k r r'))
    (F1 := 1 / (q : ℝ) ^ amin * (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L * ∑ i, w i))
    (lam := stepLam q (1 / 8)) (mu := mu)
    (mul_nonneg (mul_nonneg hell0 (lcE_nonneg hq1 k hΔ amax)) hPs) (lem7C_nonneg hq1 r r' amax)
    (mul_nonneg (Real.exp_pos _).le (by positivity)) (mul_nonneg hWm (by positivity))
    (mul_nonneg hWm (by positivity)) (mul_nonneg hpq (mul_nonneg hW0 hb))
    (mul_nonneg hpq (mul_nonneg (div_nonneg (mul_nonneg hb (by positivity)) (by positivity)) hW0))
    hlam0.le hmu0 hlo
    (fun t => (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hpd t)) hy0
    (fun t => by linarith [hprod t])
    (fun t => haarCE_le_family_mix w A hq hrk π hπ0 hπ1 v hM hnM ψ hψ hwψ hsubψ hw (hpd t) (htrt t))
    (fun t => ?_) (fun s => ?_) hsmall1 hsmall2 hT
  · -- the static bound at the end of window `t`
    have h1 := static_blocks w A Γ G hq hΔ hgap hrk one_le_sdR hw hconnB hne hsub hmin hmax hd hmult
      (hpd (t + 1)) (htrt (t + 1))
    rw [← sum_edgeFinset_edgeDE] at h1
    have h2 := sum_edgeDE_le_production hq1 hrk (hB t).1 (hpd t) (htrt t)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hell0 (lcE_nonneg hq1 k hΔ amax))
    have h4 := vnEntropy_winState_sub (r + 1) (r' + 1) α Bs hρ₀ htr t
    have h5 : winState (r + 1) (r' + 1) α Bs ρ₀ (t + 1) =
      chanList (r + 1) (r' + 1) α (Bs t) (winState (r + 1) (r' + 1) α Bs ρ₀ t) := rfl
    rw [← h5, h4, ← mul_assoc] at h3
    show y (t + 1) ≤ _
    unfold swA
    linarith
  · -- the memory bound
    have h1 := sum_bellH_le_bellHq (α := α) w A hw hmin hβ hq1 hR (hpd (s + 1))
    have h2 := sweep_bellHq_sum_le hq hΔ hgap hconn hn2 hrk hB w A Γ hw hconnB hne hsub hell0 hmult
      (fun i => (hmax i).trans haL) hLn hL hρ₀ htr hcap (s + 1)
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 hpq)).trans ?_
    have h3 : ∑ t ∈ Finset.range (s + 1), stepLam q (1 / 8) ^ t *
        (ell0 + 2 * (((g : ℝ) + 1) * ell0) * ((g : ℝ) + 1) * ((t : ℝ) + 1)) *
          ∑ z, edgeJ G g k Bs ρ₀ (s + 1 - 1 - t) z ≤
        ∑ t ∈ Finset.range (s + 1), (ell0 * (1 + 2 * ((g : ℝ) + 1) ^ 2) * swK q k) *
          (((t : ℝ) + 1) * stepLam q (1 / 8) ^ t * (1 / ω * y (s - t) + 16 * ((g : ℝ) + 1) ^ 2 *
            (swX (r + 1) (r' + 1) α Bs ρ₀ (s - t) - swX (r + 1) (r' + 1) α Bs ρ₀ (s - t + 1)))) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hl : ell0 + 2 * (((g : ℝ) + 1) * ell0) * ((g : ℝ) + 1) * ((t : ℝ) + 1) ≤
          ell0 * (1 + 2 * ((g : ℝ) + 1) ^ 2) * ((t : ℝ) + 1) := by nlinarith [mul_nonneg hell0 ht0]
      have hpw : 0 ≤ stepLam q (1 / 8) ^ t := pow_nonneg hlam0.le t
      have hj := hJ (s - t)
      have hj0 : 0 ≤ ∑ z, edgeJ G g k Bs ρ₀ (s - t) z :=
        Finset.sum_nonneg fun z _ => edgeJ_nonneg hq1 hρ₀ htr _ z
      rw [Nat.add_sub_cancel]
      calc _ ≤ stepLam q (1 / 8) ^ t * (ell0 * (1 + 2 * ((g : ℝ) + 1) ^ 2) * ((t : ℝ) + 1)) *
            ∑ z, edgeJ G g k Bs ρ₀ (s - t) z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hpw) hj0
        _ ≤ stepLam q (1 / 8) ^ t * (ell0 * (1 + 2 * ((g : ℝ) + 1) ^ 2) * ((t : ℝ) + 1)) * _ :=
            mul_le_mul_of_nonneg_left hj (by positivity)
        _ = _ := by ring
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hmc) hpq
    rw [← Finset.mul_sum] at h4
    have h5 : ∑ t ∈ Finset.range (s + 1), ((t : ℝ) + 1) * stepLam q (1 / 8) ^ t *
        (swW q k r r' g Δ ell0 amin * (1 / ω) * y (s - t) +
          swW q k r r' g Δ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2) *
            (swX (r + 1) (r' + 1) α Bs ρ₀ (s - t) - swX (r + 1) (r' + 1) α Bs ρ₀ (s - t + 1))) =
        swW q k r r' g Δ ell0 amin * ∑ t ∈ Finset.range (s + 1), ((t : ℝ) + 1) * stepLam q (1 / 8) ^ t *
          (1 / ω * y (s - t) + 16 * ((g : ℝ) + 1) ^ 2 *
            (swX (r + 1) (r' + 1) α Bs ρ₀ (s - t) - swX (r + 1) (r' + 1) α Bs ρ₀ (s - t + 1))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h5]
    unfold swW
    rw [mul_add, mul_add]
    refine add_le_add (add_le_add (le_of_eq (by ring)) le_rfl) (h4.trans (le_of_eq (by ring)))

end Decay

end StrongKDesign

end
