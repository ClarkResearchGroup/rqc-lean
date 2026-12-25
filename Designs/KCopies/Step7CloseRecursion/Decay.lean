import Designs.KCopies.Step7CloseRecursion.Constants
import Designs.KCopies.Step3RegionsToAll.WeightedFamily
import Designs.KCopies.Step2GatesToRegion.OneSweep
import Designs.KCopies.Step4PairsAreRare.AfterLaterGates
import Designs.KCopies.Step5OneUnitaryOrTwo.Detect

/-!
# The `Q` sectors along consecutive sweeps, with cost `k log(2k)`

`G` is a connected graph, the windows are consecutive graph sweeps, `t` is any entropy target. The number of sweeps is
`qsN = O(k log(2k) log(2nk/t))` and the Bell weights are needed on at most `qsL = O(log(2nk/t))` sites.

The static bound compares a block twirl with single gates once, through `qjs` (`Drel_regionCE_le_sum_qjs`, coefficient
linear in `k`), and the blocks are glued with the constant `2` (`haarCE_le_family_mix_sharp`).

## Main results

* `qsec_decay_of_family_static`: the closing recursion with an abstract static bound and an abstract gluing constant;
* `sum_block_Drel_latIndepCE_le_production`: the static bound of a weighted family of blocks after one sweep;
* **`qsec_sweep_sharp_of_cap`**: entropy at most `t` after `qsN` sweeps, from a cap on the Bell weights;
* **`qsecLe_sweep_sharp`**: `QSecLe` at `t` after a seed with `(1,1)` error `q^{−2 qsL}` and `qsN` sweeps;
* **`qsec_sweep_sharp`**: both, with `qsL ≤ C log(2nk/t)` and `qsN ≤ C k log(2k) log(2nk/t)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q k g r r' : ℕ} {γ t : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-! ## The closing recursion -/

/-- **Decay of the `Q`-sector entropy along consecutive graph sweeps**, with the static bound `hstatic` (coefficient `a`
of the production) and the gluing `hglue` (constant `C0`) as hypotheses. The memory term is that of
`qsec_decay_of_family_sweep` (`Misc/Designs/StrongKDesign/Tools/BellDefect/SweepDecay.lean`). -/
theorem qsec_decay_of_family_static (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) (hn2 : 2 ≤ n)
    (hrk : (r + 1) + (r' + 1) ≤ k) {Bs : ℕ → List (Edge n)} (hB : ∀ t, GraphSweep G g (Bs t))
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (Γ : ι → Finset (Sym2 (Fin n)))
    (hw : ∀ i, 0 ≤ w i) (hconnB : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ}
    (hmin : ∀ i, amin ≤ (A i).card) (hmax : ∀ i, (A i).card ≤ amax)
    {ell0 : ℝ} (hell0 : 0 ≤ ell0) (hmult : ∀ z, ∑ i, (if z ∈ Γ i then w i else 0) ≤ ell0)
    (φ : {z // z ∈ G.edgeFinset} → ι) (hφ : Function.Injective φ) {ω : ℝ} (hω : 0 < ω)
    (hwφ : ∀ z, w (φ z) = ω) (hmem : ∀ z x, x ∈ z.1 → x ∈ A (φ z))
    {L : ℕ} (haL : amax ≤ L) (hL : 1 ≤ L) (hLn : L ≤ n)
    {ρ₀ : LatM} (hρ₀ : ρ₀.PosDef) (htr : ρ₀.trace.re = 1)
    (hcap : ∀ t, ∀ i ≤ (Bs t).length, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ L →
      (bellK α S * gst (r + 1) (r' + 1) α Bs ρ₀ t i).trace.re ≤ 3 * bellU q S)
    {a C0 : ℝ} (ha : 0 ≤ a) (hC0 : 0 ≤ C0)
    (hglue : ∀ t, swX (r + 1) (r' + 1) α Bs ρ₀ t ≤
      C0 * ∑ i, w i * Rqc.Drel (winState (r + 1) (r' + 1) α Bs ρ₀ t)
        (latIndepCE (r + 1) (r' + 1) α (A i) (winState (r + 1) (r' + 1) α Bs ρ₀ t)))
    (hstatic : ∀ t, ∑ i, w i * Rqc.Drel (winState (r + 1) (r' + 1) α Bs ρ₀ (t + 1))
        (latIndepCE (r + 1) (r' + 1) α (A i) (winState (r + 1) (r' + 1) α Bs ρ₀ (t + 1))) ≤
      a * (swX (r + 1) (r' + 1) α Bs ρ₀ t - swX (r + 1) (r' + 1) α Bs ρ₀ (t + 1)) +
        lem7C q r r' amax * ∑ i, w i * bellH α sdR (A i) (winState (r + 1) (r' + 1) α Bs ρ₀ (t + 1)))
    {mu : ℝ} (hmu0 : 0 < mu) (hlo : (1 + mu) * stepLam q (1 / 8) < 1)
    (hsmall1 : lem7C q r r' amax * ((1 + mu) / (1 - (1 + mu) * stepLam q (1 / 8)) ^ 2) *
      (swW q k r r' g γ ell0 amin * (1 / ω)) ≤ 1 / 4)
    (hsmall2 : (a * (1 + mu) + lem7C q r r' amax * ((1 + mu) / (1 - (1 + mu) * stepLam q (1 / 8)) ^ 2) *
        (swW q k r r' g γ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2))) * C0 * mu ≤ 1 / 4)
    {T : ℕ} (hT : 1 ≤ T) :
    swX (r + 1) (r' + 1) α Bs ρ₀ T ≤
      2 * C0 * ((a * (1 + mu) + lem7C q r r' amax *
        ((1 + mu) / (1 - (1 + mu) * stepLam q (1 / 8)) ^ 2) *
          (swW q k r r' g γ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2))) * swX (r + 1) (r' + 1) α Bs ρ₀ 0 +
        lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) * sdB q k r r') /
          (1 - (1 + mu) * stepLam q (1 / 8))) +
        (∑ i, w i * Rqc.Drel ρ₀ (latIndepCE (r + 1) (r' + 1) α (A i) ρ₀)) / 4) / (1 + mu) ^ T
      + 2 * C0 * lem7C q r r' amax * (1 / (q : ℝ) ^ amin *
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
  have hmc : 0 ≤ sdCS q k r r' * lcF q k γ / (1 - stepLam q (1 / 8)) :=
    div_nonneg (mul_nonneg (sdCS_nonneg hq k r r') (lcF_nonneg hq1 k hγ)) (by linarith)
  have hWm : 0 ≤ swW q k r r' g γ ell0 amin :=
    mul_nonneg (mul_nonneg (mul_nonneg hpq hmc) (by positivity)) (swK_nonneg hq1 k)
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
    (a := a) (β := lem7C q r r' amax) (C0 := C0)
    (A1 := swW q k r r' g γ ell0 amin * (1 / ω))
    (A2 := swW q k r r' g γ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2))
    (F0 := 1 / (q : ℝ) ^ amin * ((∑ i, w i) * sdB q k r r'))
    (F1 := 1 / (q : ℝ) ^ amin * (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L * ∑ i, w i))
    (lam := stepLam q (1 / 8)) (mu := mu)
    ha (lem7C_nonneg hq1 r r' amax) hC0 (mul_nonneg hWm (by positivity))
    (mul_nonneg hWm (by positivity)) (mul_nonneg hpq (mul_nonneg hW0 hb))
    (mul_nonneg hpq (mul_nonneg (div_nonneg (mul_nonneg hb (by positivity)) (by positivity)) hW0))
    hlam0.le hmu0 hlo
    (fun t => (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hpd t)) hy0
    (fun t => by linarith [hprod t]) hglue hstatic (fun s => ?_) hsmall1 hsmall2 hT
  -- the memory bound
  have h1 := sum_bellH_le_bellHq (α := α) w A hw hmin hβ hq1 hR (hpd (s + 1))
  have h2 := sweep_bellHq_sum_le hq hγ hgap hconn hn2 hrk hB w A Γ hw hconnB hne hsub hell0 hmult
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
      (swW q k r r' g γ ell0 amin * (1 / ω) * y (s - t) +
        swW q k r r' g γ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2) *
          (swX (r + 1) (r' + 1) α Bs ρ₀ (s - t) - swX (r + 1) (r' + 1) α Bs ρ₀ (s - t + 1))) =
      swW q k r r' g γ ell0 amin * ∑ t ∈ Finset.range (s + 1), ((t : ℝ) + 1) * stepLam q (1 / 8) ^ t *
        (1 / ω * y (s - t) + 16 * ((g : ℝ) + 1) ^ 2 *
          (swX (r + 1) (r' + 1) α Bs ρ₀ (s - t) - swX (r + 1) (r' + 1) α Bs ρ₀ (s - t + 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h5]
  unfold swW
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add (le_of_eq (by ring)) le_rfl) (h4.trans (le_of_eq (by ring)))

/-! ## The static bound -/

/-- **The static bound after one sweep.** Each block is compared with its own gates through `qjs` (coefficient linear
in `k`), the `qjs` terms are summed with the weighted multiplicity `ell0` of the edges and bounded by the entropy
produced in the sweep, and the passage from the shared to the independent twirl costs the Bell defect. -/
theorem sum_block_Drel_latIndepCE_le_production (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ)
    (hrk : (r + 1) + (r' + 1) ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)}
    (hB : GraphWin G g B) {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n))
    (Γ : ι → Finset (Sym2 (Fin n))) (hw : ∀ i, 0 ≤ w i) (hconn : ∀ i, ConnOn (Γ i) (A i))
    (hne : ∀ i, (Γ i).Nonempty) (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ}
    (hmin : ∀ i, amin ≤ (A i).card) (hmax : ∀ i, (A i).card ≤ amax)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ} (hell0 : 0 ≤ ell0)
    (hmult : ∀ z, ∑ i, (if z ∈ Γ i then w i else 0) ≤ ell0) {ρ : LatM} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ i, w i * Rqc.Drel (chanList (r + 1) (r' + 1) α B ρ)
        (latIndepCE (r + 1) (r' + 1) α (A i) (chanList (r + 1) (r' + 1) α B ρ)) ≤
      locC q γ * k * amax * ell0 * (2 * (g : ℝ) ^ 2 *
          (Rqc.vnEntropy (chanList (r + 1) (r' + 1) α B ρ) - Rqc.vnEntropy ρ)) +
        lem7C q r r' amax * ∑ i, w i * bellH α sdR (A i) (chanList (r + 1) (r' + 1) α B ρ) := by
  classical
  have hpd := posDef_chanList (r + 1) (r' + 1) α B hρ
  have htrσ : (chanList (r + 1) (r' + 1) α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have hprod := sum_edgeQJS_le_production (p := r + 1) (p' := r' + 1) (α := α) hB hρ htr
  set σ := chanList (r + 1) (r' + 1) α B ρ
  have hnn := edgeQJS_nonneg (r + 1) (r' + 1) α hpd
  have hK : 0 ≤ locC q γ * k * amax := by
    have := locC_nonneg hq γ
    positivity
  have hsubE : ∀ i, Γ i ⊆ G.edgeFinset := fun i z hz => by
    simpa using hsub i (Finset.mem_coe.2 hz)
  have h1 : ∀ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) ≤
      locC q γ * k * amax * ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeQJS (r + 1) (r' + 1) α σ z +
        lem7C q r r' amax * (w i * bellH α sdR (A i) σ) := by
    intro i
    have hdA : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (A i).card :=
      hd.trans (Nat.pow_le_pow_right (by omega) (hmin i))
    have h7 := Drel_latIndepCE_le_regionCE_add_bellH hq hdA one_le_sdR hpd htrσ
    have hc : 24 * (r + 1) * (r' + 1) *
        (10 + 52 / 5 * Real.log (((q : ℝ) ^ (A i).card) ^ (2 * ((r + 1) + (r' + 1))))) =
        lem7C q r r' (A i).card := by
      unfold lem7C bellK0
      rw [← pow_mul, Real.log_pow]
      push_cast
      ring
    have hH : 0 ≤ bellH α sdR (A i) σ := bellH_nonneg hq (by linarith [one_le_sdR]) (A i) hpd
    have hB7 : 24 * (r + 1) * (r' + 1) *
        (10 + 52 / 5 * Real.log (((q : ℝ) ^ (A i).card) ^ (2 * ((r + 1) + (r' + 1))))) * bellH α sdR (A i) σ ≤
        lem7C q r r' amax * bellH α sdR (A i) σ := by
      rw [hc]
      exact mul_le_mul_of_nonneg_right (lem7C_mono hq r r' (hmax i)) hH
    have hE := Drel_regionCE_le_sum_qjs (r + 1) (r' + 1) α hq hγ hgap (by omega) hrk (hconn i) (hne i) hpd
    have hE' : Rqc.Drel σ (regionCE (r + 1) (r' + 1) α (A i) σ) ≤
        locC q γ * k * amax * ∑ z ∈ Γ i, edgeQJS (r + 1) (r' + 1) α σ z := by
      refine hE.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun z _ => hnn z))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax i) (by have := locC_nonneg hq γ; positivity)
    have hfil : G.edgeFinset.filter (fun z => z ∈ Γ i) = Γ i := by
      ext z
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsubE i h, h⟩⟩
    have hΓ : ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeQJS (r + 1) (r' + 1) α σ z =
        w i * ∑ z ∈ Γ i, edgeQJS (r + 1) (r' + 1) α σ z := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter, hfil, Finset.mul_sum]
    rw [hΓ]
    calc _ ≤ w i * (locC q γ * k * amax * ∑ z ∈ Γ i, edgeQJS (r + 1) (r' + 1) α σ z +
          lem7C q r r' amax * bellH α sdR (A i) σ) :=
          mul_le_mul_of_nonneg_left (h7.trans (add_le_add hE' hB7)) (hw i)
      _ = _ := by ring
  have hx : ∑ i, ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeQJS (r + 1) (r' + 1) α σ z =
      ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ Γ i then w i else 0)) * edgeQJS (r + 1) (r' + 1) α σ z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
  have hm : ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ Γ i then w i else 0)) * edgeQJS (r + 1) (r' + 1) α σ z ≤
      ell0 * (2 * (g : ℝ) ^ 2 * (Rqc.vnEntropy σ - Rqc.vnEntropy ρ)) := by
    refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hmult z) (hnn z)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hprod hell0
  calc _ ≤ ∑ i, (locC q γ * k * amax *
          ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeQJS (r + 1) (r' + 1) α σ z +
        lem7C q r r' amax * (w i * bellH α sdR (A i) σ)) := Finset.sum_le_sum fun i _ => h1 i
    _ = locC q γ * k * amax *
          ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ Γ i then w i else 0)) * edgeQJS (r + 1) (r' + 1) α σ z +
        lem7C q r r' amax * ∑ i, w i * bellH α sdR (A i) σ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx]
    _ ≤ _ := by
      refine add_le_add ((mul_le_mul_of_nonneg_left hm hK).trans (le_of_eq (by ring))) le_rfl

/-! ## The decay bound with explicit constants -/

/-- **The `Q`-sector bound from a cap on the Bell weights, with cost `k log(2k)`.** Along consecutive graph sweeps of a
connected graph, if `qsL ≤ n` and the weights of `K_S`, `1 ≤ |S| ≤ qsL`, are at most `3 u_S` at every time, then after
`qsN` or more windows the relative entropy to the global twirl is at most `t`. -/
theorem qsec_sweep_sharp_of_cap (hq : 2 ≤ q) (hk : 2 ≤ k) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (ht : 0 < t)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {r r' : ℕ}
    (hpk : (r + 1) + (r' + 1) ≤ k) (hL : qsL n q k g γ t ≤ n) {Bs : ℕ → List (Edge n)}
    (hB : ∀ t, GraphSweep G g (Bs t)) {α : Type} [Fintype α] [DecidableEq α]
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀.PosDef) (htr : ρ₀.trace.re = 1)
    (hcap : ∀ s, ∀ i ≤ (Bs s).length, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ qsL n q k g γ t →
      (bellK α S * gst (r + 1) (r' + 1) α Bs ρ₀ s i).trace.re ≤ 3 * bellU q S)
    {T : ℕ} (hT : qsN n q k g γ t ≤ T) (hT1 : 1 ≤ T) :
    swX (r + 1) (r' + 1) α Bs ρ₀ T ≤ t := by
  have hM16 := sixteen_le_gsM q k g γ
  have hLM := amax_lt_qsL n q k g γ t
  have hnM : 2 * gsM q k g γ ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hM1 : 1 ≤ gsM q k g γ := by omega
  have hq1' : 1 ≤ q := by omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1'
  have hlog := rs_log_q_nonneg hq
  -- one edge list, the edges of `G`
  obtain ⟨VP0⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  set Tr : Fin 1 → List (Edge n) := fun _ => (gEdges G).toList with hTr
  set VP : ∀ i, VPath (Tr i) := fun _ => VP0
  set π : Fin 1 → ℝ := fun _ => 1 with hπ
  have hπ0 : ∀ i, 0 ≤ π i := fun _ => zero_le_one
  have hπ1 : ∑ i, π i = 1 := by simp [hπ]
  have hnd : ∀ i, (Tr i).Nodup := fun _ => Finset.nodup_toList _
  have hTG : ∀ i, ∀ e ∈ Tr i, G.Adj e.1.1 e.1.2 := fun _ e he => (mem_gEdges.1 (Finset.mem_toList.1 he)).2
  have hcount : ∀ e : Edge n, ∑ i, π i * (((Tr i).count e + (Tr i).count (edgeSwap e) : ℕ) : ℝ) ≤ 1 / 1 := by
    intro e
    have h1 : (gEdges G).toList.count e + (gEdges G).toList.count (edgeSwap e) ≤ 1 := by
      have ha := List.nodup_iff_count_le_one.1 (Finset.nodup_toList (gEdges G)) e
      have hb := List.nodup_iff_count_le_one.1 (Finset.nodup_toList (gEdges G)) (edgeSwap e)
      by_cases he : e ∈ gEdges G
      · have : edgeSwap e ∉ (gEdges G).toList := fun h => by
          have h2 := (mem_gEdges.1 (Finset.mem_toList.1 h)).1
          have h3 := (mem_gEdges.1 he).1
          exact lt_asymm h2 h3
        rw [List.count_eq_zero_of_not_mem this]
        omega
      · have : e ∉ (gEdges G).toList := fun h => he (Finset.mem_toList.1 h)
        rw [List.count_eq_zero_of_not_mem this]
        omega
    simpa [hπ, hTr] using (by exact_mod_cast h1 :
      (((gEdges G).toList.count e + (gEdges G).toList.count (edgeSwap e) : ℕ) : ℝ) ≤ 1)
  have hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (2 * gsM q k g γ) := by
    have h1 := le_pow_pfW hq k
    have h2 : q ^ pfW q k ≤ q ^ (2 * gsM q k g γ) :=
      Nat.pow_le_pow_right (by omega) (by have := gsM_ge q k g γ; omega)
    have h3 : 2 * ((r + 1) + (r' + 1)) ≤ 896 * k ^ 2 := by nlinarith
    exact h3.trans (h1.trans h2)
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hmuI := qsMuInv_pos (k := k) (g := g) (γ := γ) hq1'
  have hmu40 := forty_le_qsMuInv (k := k) (g := g) (γ := γ) hq1'
  have hmu0 : 0 < 1 / qsMuInv q k g γ := one_div_pos.2 hmuI
  have hmu : 1 / qsMuInv q k g γ ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) hmu40
  have hdisc := gs_disc hmu hlam0 hlam9
  obtain ⟨hR0, hR⟩ := gs_disc_ratio hmu0 hmu hlam0 hlam9
  have hcoef := qs_coef_le (g := g) hq hk hγ hpk hR0 hR hmu
  have hw0 := fun i => pW_nonneg (G := G) (M := gsM q k g γ) hπ0 (zero_le_one (α := ℝ)) i
  have hmult := pblk_mult_le (G := G) (VP := VP) (VP0 := VP0) hM1 hnM hπ0 hnd (le_refl (1 : ℝ)) hcount
  rw [div_one] at hmult
  have hω : (0 : ℝ) < 1 / (1 * (25 * ((gsM q k g γ : ℕ) : ℝ) ^ 2)) := by
    have : (0 : ℝ) < ((gsM q k g γ : ℕ) : ℝ) := gsM_pos q k g γ
    positivity
  have hpd := fun s => posDef_winState (r + 1) (r' + 1) α Bs hρ₀ s
  have htrt : ∀ s, (winState (r + 1) (r' + 1) α Bs ρ₀ s).trace.re = 1 := fun s => by
    rw [trace_winState]; exact htr
  have key := qsec_decay_of_family_static hq hγ hgap hconn hn2 hpk hB
    (pW (G := G) (M := gsM q k g γ) π 1) (pA VP VP0 (M := gsM q k g γ)) (pE VP VP0 (M := gsM q k g γ))
    hw0 (connOn_pblk hM1 hnM)
    (fun i => nonempty_of_connOn (connOn_pblk hM1 hnM i)
      (Finset.card_pos.mp (by have := two_mul_le_card_pA (VP := VP) (VP0 := VP0) hM1 hnM i; omega)))
    (pE_subset hTG) (amin := 2 * gsM q k g γ) (amax := 9 * gsM q k g γ + 1) (two_mul_le_card_pA hM1 hnM)
    (card_pA_le hM1 hnM) (ell0 := 6) (by norm_num) hmult
    Sum.inr Sum.inr_injective hω (fun z => rfl) (fun z x hx => mem_pA_of_mem_edge z hx)
    hLM.le (by omega) hL hρ₀ htr hcap (a := qsA q k g γ) (C0 := 2) (qsA_nonneg hq1') zero_le_two
    (fun s => haarCE_le_family_mix_sharp _ _ hq hpk π hπ0 hπ1 (fun i => (VP i).v)
      (le_trans (by omega) (gsM_ge q k g γ)) hnM Sum.inl Sum.inl_injective (fun i s => rfl)
      (fun i s => pathSitesV_subset_pA hM1 hnM i s) hw0 (hpd s) (htrt s))
    (fun s => by
      have h := sum_block_Drel_latIndepCE_le_production (α := α) hq1' hγ hgap hpk (hB s).1
        (pW (G := G) (M := gsM q k g γ) π 1) (pA VP VP0 (M := gsM q k g γ)) (pE VP VP0 (M := gsM q k g γ))
        hw0 (connOn_pblk hM1 hnM)
        (fun i => nonempty_of_connOn (connOn_pblk hM1 hnM i)
          (Finset.card_pos.mp (by have := two_mul_le_card_pA (VP := VP) (VP0 := VP0) hM1 hnM i; omega)))
        (pE_subset hTG) (amin := 2 * gsM q k g γ) (amax := 9 * gsM q k g γ + 1) (two_mul_le_card_pA hM1 hnM)
        (card_pA_le hM1 hnM) hd (ell0 := 6) (by norm_num) hmult (hpd s) (htrt s)
      have h4 := vnEntropy_winState_sub (r + 1) (r' + 1) α Bs hρ₀ htr s
      have h5 : winState (r + 1) (r' + 1) α Bs ρ₀ (s + 1) =
        chanList (r + 1) (r' + 1) α (Bs s) (winState (r + 1) (r' + 1) α Bs ρ₀ s) := rfl
      rw [← h5, h4] at h
      refine h.trans (add_le_add (le_of_eq ?_) le_rfl)
      unfold qsA
      ring)
    (mu := 1 / qsMuInv q k g γ) hmu0 (by linarith)
    (by
      have h := gs_small1 (g := g) hq hk hγ hpk hR0 hR
      rwa [one_div_one_div, one_mul])
    (qs_small2 hq1' hcoef) hT1
  -- the quantities in the bound
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hWn : ∑ i, pW (G := G) (M := gsM q k g γ) π 1 i ≤ (n : ℝ) ^ 2 :=
    (sum_pW_le hM1 hπ1 le_rfl).trans (by exact_mod_cast add_card_edgeFinset_le_sq G)
  have hW0 : 0 ≤ ∑ i, pW (G := G) (M := gsM q k g γ) π 1 i := Finset.sum_nonneg fun i _ => hw0 i
  have hqf0 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ (2 * gsM q k g γ) := by positivity
  have hqf1 : 1 / (q : ℝ) ^ (2 * gsM q k g γ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hq1
  have hc7 := lem7C_le_rsC7k hq hpk (gsM q k g γ)
  have hc70 := lem7C_nonneg hq1' r r' (9 * gsM q k g γ + 1)
  have hb : sdB q k r r' ≤ rsBk q k := seed_le_rsBk hq hpk
  have hb0 := sdB_nonneg hq k r r'
  have hkr : ((r + 1 + (r' + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
  have hx' : swX (r + 1) (r' + 1) α Bs ρ₀ 0 ≤ 2 * (n : ℝ) * (k : ℝ) * Real.log q := by
    have h1 : ((n * ((r + 1) + (r' + 1)) : ℕ) : ℝ) ≤ (n : ℝ) * k := by
      exact_mod_cast Nat.mul_le_mul_left n hpk
    calc _ ≤ 2 * ((n * ((r + 1) + (r' + 1)) : ℕ) : ℝ) * Real.log q :=
          Drel_haarCE_le_index_n (r + 1) (r' + 1) α hq1' (hpd 0) (htrt 0)
      _ ≤ 2 * ((n : ℝ) * k) * Real.log q := mul_le_mul_of_nonneg_right (by linarith) hlog
      _ = _ := by ring
  have hx0 : 0 ≤ swX (r + 1) (r' + 1) α Bs ρ₀ 0 :=
    (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hpd 0)
  have hy : ∑ i, pW (G := G) (M := gsM q k g γ) π 1 i *
      Rqc.Drel ρ₀ (latIndepCE (r + 1) (r' + 1) α (pA VP VP0 (M := gsM q k g γ) i) ρ₀) ≤
      (n : ℝ) ^ 2 * (2 * (k : ℝ) * ((9 * gsM q k g γ + 1 : ℕ) : ℝ) * Real.log q) := by
    have hs0 : 0 ≤ 2 * (k : ℝ) * ((9 * gsM q k g γ + 1 : ℕ) : ℝ) * Real.log q := by positivity
    refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i))
      ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hWn hs0))
    refine (Drel_latIndepCE_le_index hq1' _ hρ₀ htr).trans (mul_le_mul_of_nonneg_right ?_ hlog)
    have hcard : ((pA VP VP0 (M := gsM q k g γ) i).card : ℝ) ≤ ((9 * gsM q k g γ + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_pA_le hM1 hnM i
    exact mul_le_mul (by linarith) hcard (Nat.cast_nonneg _) (by positivity)
  -- the first term
  have hT1' := div_le_div_of_nonneg_right (gs_first_le (C0 := 2) zero_le_two (qsB_pos (γ := γ) hq1').le hcoef hn1
    (Nat.cast_nonneg k) hlog (Nat.cast_nonneg (9 * gsM q k g γ + 1)) hx0 hx' hc70 hc7 hqf0 hqf1 hW0 hWn hb0 hb
    hdisc hy) (show 0 ≤ (1 + 1 / qsMuInv q k g γ) ^ T by positivity)
  have hZ := qs_term1 (g := g) (γ := γ) (by omega : 1 ≤ n) hq hk ht hT
  have e0 : 2 * 2 * (n : ℝ) ^ 4 * (2 * qsB q k g γ * k * Real.log q +
      14 * rsC7k q k (gsM q k g γ) * rsBk q k + k * ((9 * gsM q k g γ + 1 : ℕ) : ℝ) * Real.log q) =
      qsZ0 n q k g γ := by
    unfold qsZ0 qsF
    ring
  rw [e0] at hT1'
  -- the second term
  have hbL0 : 0 ≤ sdB q k r r' * ((qsL n q k g γ t : ℝ) + 1) / (q : ℝ) ^ qsL n q k g γ t := by positivity
  have hbL : sdB q k r r' * ((qsL n q k g γ t : ℝ) + 1) / (q : ℝ) ^ qsL n q k g γ t ≤
      rsBk q k * ((qsL n q k g γ t : ℝ) + 1) / (q : ℝ) ^ qsL n q k g γ t :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
  have hT2 := gs_second_le (C0 := 2) zero_le_two hc70 hc7 hqf0 hqf1 hW0 hWn hn1 hbL0 hbL
    (by linarith : (1 : ℝ) ≤ qsMuInv q k g γ)
  have hY := qs_term2 (g := g) (γ := γ) (by omega : 1 ≤ n) hq hk ht
  have e1 : ∀ a b D : ℝ, a * b / D = a * (b / D) := fun a b D => mul_div_assoc a b D
  rw [e1 (1 / (q : ℝ) ^ (2 * gsM q k g γ)) ((∑ i, pW (G := G) (M := gsM q k g γ) π 1 i) * sdB q k r r')] at key
  linarith

/-- **The `Q` sectors along consecutive sweeps, with cost `k log(2k)`.** On a connected graph with `qsL ≤ n`, after a
seed with `(1,1)` error at most `q^{−2 qsL}` and `N ≥ qsN` consecutive graph sweeps, a `Q`-supported state is within
`t` of its global twirl. -/
theorem qsecLe_sweep_sharp (hq : 2 ≤ q) (hk : 2 ≤ k) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (ht : 0 < t)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {r r' : ℕ} (hrk : r + r' + 2 ≤ k)
    (hL : qsL n q k g γ t ≤ n) {b : ℕ} (W : Fin b → Edge n)
    (hW : MErrLe (q := q) W (1 / (q : ℝ) ^ (2 * qsL n q k g γ t)))
    {Bs : ℕ → List (Edge n)} (hB : ∀ t, GraphSweep G g (Bs t)) {N : ℕ} (hN : qsN n q k g γ t ≤ N) :
    QSecLe n q r r' (List.ofFn W ++ winList Bs N) t := by
  intro α _ _ ρ₀ hρ₀ hQ
  have hN1 : 1 ≤ N := (one_le_qsN n q k g γ t).trans hN
  have hn1 : 1 ≤ n := by have := amax_lt_qsL n q k g γ t; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hδ₀ : (0 : ℝ) < min 1 (1 / (q : ℝ) ^ (2 * qsL n q k g γ t)) := lt_min one_pos (by positivity)
  refine le_of_tendsto ((continuousWithinAt_Drel_chanList _ α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 := hδ.2.le.trans (min_le_left _ _)
  set ρ := chanList (r + 1) (r' + 1) α (List.ofFn W) (Rqc.mixId δ ρ₀) with hρdef
  have hpd : ρ.PosDef := posDef_chanList _ _ α _ (Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 hδ1)
  have htr : ρ.trace.re = 1 := by rw [hρdef, trace_chanList]; exact Rqc.re_trace_mixId hρ₀.2 δ
  have key := qsec_sweep_sharp_of_cap (g := g) hq hk hγ hgap ht hconn (by omega) hL hB hpd htr
    (fun s i hi S _ hS => by
      have h := bellK_cap_of_seed hq hn1 W hW (winList Bs s ++ (Bs s).take i) hρ₀ hQ hδ.1 hδ1
        (hδ.2.le.trans (min_le_right _ _)) S hS
      rw [chanList_append, chanList_append, ← hρdef, ← winState_eq_chanList, ← sweepState_gateSeq_take _ _ hi] at h
      exact h) hN hN1
  unfold swX at key
  rw [winState_eq_chanList, hρdef, ← chanList_append] at key
  exact key

/-- **The `Q` sectors with cost `k log(2k) log(2nk/t)`.** `C` depends only on `q`, `g` and the lower bound `γ` on the
path gap. There are a cutoff `L ≤ min(n, C log(2nk/t))` and a number of sweeps `N ≤ C k log(2k) log(2nk/t)` such that
(a) a cap on the Bell weights on at most `L` sites at all times gives entropy at most `t` after `N` or more sweeps, and
(b) so does a seed with `(1,1)` error `q^{−2L}`. -/
theorem qsec_sweep_sharp (q g : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (t : ℝ) (G : SimpleGraph (Fin n)), 2 ≤ k → 0 < t → t ≤ 1 → G.Connected →
      PathGapGe q k γ → C * Real.log (2 * n * k / t) ≤ n →
      ∃ L N : ℕ, L ≤ n ∧ (L : ℝ) ≤ C * Real.log (2 * n * k / t) ∧
        (N : ℝ) ≤ C * k * Real.log (2 * k) * Real.log (2 * n * k / t) ∧
        (∀ (r r' : ℕ), r + r' + 2 ≤ k → ∀ Bs : ℕ → List (Edge n), (∀ s, GraphSweep G g (Bs s)) →
          ∀ (α : Type) [Fintype α] [DecidableEq α]
            (ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
            ρ₀.PosDef → ρ₀.trace.re = 1 →
            (∀ s, ∀ i ≤ (Bs s).length, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ L →
              (bellK α S * gst (r + 1) (r' + 1) α Bs ρ₀ s i).trace.re ≤ 3 * bellU q S) →
            ∀ T : ℕ, N ≤ T → 1 ≤ T → swX (r + 1) (r' + 1) α Bs ρ₀ T ≤ t) ∧
        (∀ (r r' : ℕ), r + r' + 2 ≤ k → ∀ (b : ℕ) (W : Fin b → Edge n),
          MErrLe (q := q) W (1 / (q : ℝ) ^ (2 * L)) → ∀ Bs : ℕ → List (Edge n), (∀ s, GraphSweep G g (Bs s)) →
          ∀ T : ℕ, N ≤ T → QSecLe n q r r' (List.ofFn W ++ winList Bs T) t) := by
  obtain ⟨C, hC, H⟩ := qs_bounds q g γ hq hγ
  refine ⟨C, hC, fun k n t G hk ht ht1 hconn hgap hCn => ?_⟩
  classical
  have hn : 1 ≤ n := by
    have := hconn.nonempty
    obtain ⟨v⟩ := this
    exact Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact v.elim0
  obtain ⟨hLb, hNb⟩ := H k n t hk hn ht ht1
  have hLn : qsL n q k g γ t ≤ n := by exact_mod_cast hLb.trans hCn
  refine ⟨qsL n q k g γ t, qsN n q k g γ t, hLn, hLb, hNb, ?_, ?_⟩
  · intro r r' hrk Bs hB α _ _ ρ₀ hρ₀ htr hcap T hT hT1
    exact qsec_sweep_sharp_of_cap hq hk hγ hgap ht hconn (by omega) hLn hB hρ₀ htr hcap hT hT1
  · intro r r' hrk b W hW Bs hB T hT
    exact qsecLe_sweep_sharp hq hk hγ hgap ht hconn hrk hLn W hW hB hT

end StrongKDesign

end
