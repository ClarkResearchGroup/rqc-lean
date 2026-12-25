import Misc.Designs.StrongKDesign.RandomEdge.Exp.Const
import Misc.Designs.StrongKDesign.RandomEdge.Exp.Static
import Misc.Designs.StrongKDesign.RandomEdge.Exp.WeightW
import Misc.Designs.StrongKDesign.Witness.QSector
import Designs.Strong.Additive.HigherMoments.Criteria.CellCoherence
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# Lemma C: pair-removal levels by cell pinching averaged over disjoint families

Notation of `Misc/Designs/StrongKDesign/RandomEdge/Exp/Base.lean`: `w : Edge n → ℝ` a probability vector,
`Φ^T = annChanW p p' α w T`, `E = haarCE`, `g_w(σ) = gAvgW p p' α w σ`. Mixed sector `(r + 1, r' + 1)`,
`P = pairProj r r' α`, `Z = pinch P`. For an order `v` of the sites, family `l` consists of the `s` cells
`witBlock v (l s m) m i`, `i < s`, of `m` sites each; `L` families fit when `L s m ≤ n`, and together they are the
first `L s` cells `witBlock v 0 m b` of the order.

For a state `σ = Φ^T ρ₀` whose seed has `(1,1)` error `η`, the cell pinching of one family costs
`D(σ‖Zσ) ≤ Σ_i D(σ‖pinch Q_{l,i} σ) + h(τ)` once the family weight `16^{-s} + (2 P_s)^s η` is at most `τ ≤ 1/2`
(the `w`-copies of `cells_weight_le_of_Q`, `cells_coh_weight_le`). Averaging over the `L` families and bounding
the sum over all `L s` cells by the routed virtual pairs of `v` (`sum_Drel_pinch_cells_le`), then by the averaged
gate deficit (`vEdgeSum_le_reW`), gives the level step at rate `reAlvl = 33 κ_J lvlK E / L`.

## Main results

* `cells_weight_le_annW`: weight of "every cell carries a pair" after `Φ^T`, for a `Q`-supported input;
* `cells_coh_weight_le_annW`: `tr(𝒫 Φ^T ρ₀ (R − P)) ≤ τ` for the family at offset `N`;
* `witBlock_offset`, `sum_witBlock_families`: the cells of the `L` families are the first `L s` cells;
* `Drel_pinch_le_avg_cells_annW`: `D(σ‖Zσ) ≤ (1/L) Σ_{b < L s} D(σ‖pinch Q_b σ) + h(τ)`;
* **`lvlStepW_cells`** (Lemma C): `LvlStepW n q (reW G) r r' (reAlvl n q k (reE G) Δ θ) (a + s) (midTmin k θ)`
  when `lvlS k θ · lvlM q k ≤ n` and the seed of `a` gates has `(1,1)` error `etaLvl k θ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## The cells of the families -/

/-- Cell `i` of the family at offset `l s m` is cell `l s + i` of the family at offset `0`. -/
theorem witBlock_offset (v : Fin n ≃ Fin n) (l s m i : ℕ) :
    witBlock v (l * s * m) m i = witBlock v 0 m (l * s + i) := by
  have h1 : l * s * m + i * m = 0 + (l * s + i) * m := by ring
  have h2 : l * s * m + (i + 1) * m = 0 + (l * s + i + 1) * m := by ring
  rw [witBlock, witBlock, h1, h2]

/-- The cells of the `L` families at offsets `l s m`, `l < L`, are the first `L s` cells of the order. -/
theorem sum_witBlock_families (v : Fin n ≃ Fin n) (L s m : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ l : Fin L, ∑ i : Fin s, f (witBlock v ((l : ℕ) * s * m) m (i : ℕ)) =
      ∑ b : Fin (L * s), f (witBlock v 0 m (b : ℕ)) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun x => ?_
  have hx : ((finProdFinEquiv x : Fin (L * s)) : ℕ) = (x.2 : ℕ) + s * (x.1 : ℕ) := rfl
  rw [witBlock_offset, hx, show (x.1 : ℕ) * s + (x.2 : ℕ) = (x.2 : ℕ) + s * (x.1 : ℕ) by ring]

section Lattice

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-! ## The weight of the families -/

/-- **Product form of Lemma 5.2 for gates drawn from `w`**: for a `Q`-supported input,
`tr(Π_b (1 − Q_{J b}) Φ^T ρ) ≤ 16^{-M} + (2 P_s)^M η`. -/
theorem cells_weight_le_annW (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {M m : ℕ}
    (J : Fin M → Finset (Fin n)) (hJd : ∀ b c, b ≠ c → Disjoint (J b) (J c)) (hJc : ∀ b, (J b).card = m)
    (hm : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {T : ℕ} {η : ℝ} (hS : ParErrLe (iidLawW n q w T) 1 1 η)
    {ρ : LatW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    (Rqc.cylProj (fun b => latQ (r + 1) (r' + 1) α (J b)) Finset.univ *
        annChanW (r + 1) (r' + 1) α w T ρ).trace.re ≤
      (1 / 16 : ℝ) ^ M + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ M * η := by
  have hP : (0 : ℝ) < (((r + 1) * (r' + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r'))
  have h := PairAsg.re_trace_mul_cylProj_le_of_caps (by omega) hJd hJc hm hα
    (posSemidef_annChanW (r + 1) (r' + 1) α w hw0 T hρ.1)
    (fun B i j => latPair_annChanW_cap hq hw1 hS hρ hQ B i j) Finset.univ ∅ (fun _ => ∅) 1
    (PairAsg.init (by omega) J m) (fun b _ => Finset.notMem_empty b)
  rw [one_mul, Finset.card_empty, zero_add, Finset.card_univ, Fintype.card_fin] at h
  refine h.trans (le_of_eq ?_)
  have e0 : 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) * (1 / (32 * (((r + 1) * (r' + 1) : ℕ) : ℝ))) = 1 / 16 := by
    rw [mul_one_div, mul_div_mul_right _ _ hP.ne']
    norm_num
  rw [mul_add, ← mul_pow, e0]

/-- **Lemma 9.1 for gates drawn from `w`, family at offset `N`**: `tr(𝒫 Φ^T ρ₀ (R − P)) ≤ τ` whenever
`16^{-s} + (2 P_s)^s η ≤ τ` and the `s` cells of `m` sites behind position `N` lie in the system. -/
theorem cells_coh_weight_le_annW (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    (v : Fin n ≃ Fin n) {N m s : ℕ} (hsm : N + s * m ≤ n)
    (hm : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {T : ℕ} {η τ : ℝ} (hS : ParErrLe (iidLawW n q w T) 1 1 η)
    (hτ0 : 0 ≤ τ) (hτ : (1 / 16 : ℝ) ^ s + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ s * η ≤ τ)
    {ρ0 : LatW} (hρ0 : ρ0 ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (Rqc.famPinch (witQ (r + 1) (r' + 1) α v N m s) (annChanW (r + 1) (r' + 1) α w T ρ0) *
      (Rqc.cylProj (witQ (r + 1) (r' + 1) α v N m s) Finset.univ - pairProj r r' α)).trace.re ≤ τ := by
  have hq0 : 0 < q := by omega
  have hdisj : ∀ i j : Fin s, i ≠ j → Disjoint (witBlock v N m i) (witBlock v N m j) :=
    fun i j hij => disjoint_witBlock v N m fun h => hij (Fin.ext h)
  have hcard : ∀ i : Fin s, (witBlock v N m i).card = m := fun i => card_witBlock v hsm i.2
  exact (isProjFamily_witQ (r + 1) (r' + 1) α v N m s).weight_famPinch_le (conjTranspose_pairProj α)
    (pairProj_mul_self α) (fun i => pairProj_mul_latQ hq0 (witBlock v N m i))
    (fun Y => rangeProj_mul_annChanW (isSectorIntertwiner_eprIso r r' α) w T Y)
    (fun Y => annChanW_mul_rangeProj (isSectorIntertwiner_eprIso r r' α) w T Y) hτ0
    (fun ρ₀ h₀ hQ₀ => (cells_weight_le_annW hq hw0 hw1 (fun i : Fin s => witBlock v N m i) hdisj hcard hm hα
      hS h₀ hQ₀).trans hτ) hρ0

/-! ## Averaging over the families -/

/-- **Steps 1–3 of Lemma C**: averaging the family bound over `L` disjoint families,
`D(σ‖Zσ) ≤ (1/L) Σ_{b < L s} D(σ‖pinch Q_b σ) + h(τ)` for `σ = Φ^T ρ₀`. -/
theorem Drel_pinch_le_avg_cells_annW (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    (v : Fin n ≃ Fin n) {L m s : ℕ} (hL : 1 ≤ L) (hLsm : L * s * m ≤ n)
    (hm : (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * m))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {T : ℕ} {η τ : ℝ} (hS : ParErrLe (iidLawW n q w T) 1 1 η)
    (hτ0 : 0 ≤ τ) (hτ : (1 / 16 : ℝ) ^ s + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ s * η ≤ τ) (hτ2 : τ ≤ 1 / 2)
    {ρ0 : LatW} (hρ0 : ρ0 ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) (hpd0 : ρ0.PosDef) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α w T ρ0)
        (Rqc.pinch (pairProj r r' α) (annChanW (r + 1) (r' + 1) α w T ρ0)) ≤
      (1 / (L : ℝ)) * ∑ b : Fin (L * s), Rqc.Drel (annChanW (r + 1) (r' + 1) α w T ρ0)
        (Rqc.pinch (witQ (r + 1) (r' + 1) α v 0 m (L * s) b) (annChanW (r + 1) (r' + 1) α w T ρ0)) +
        Real.binEntropy τ := by
  have hq0 : 0 < q := by omega
  set σ := annChanW (r + 1) (r' + 1) α w T ρ0 with hσdef
  have hσ : σ.PosDef := posDef_annChanW _ _ α w hw0 hw1 T hpd0
  have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_annChanW _ _ α w hw1]; exact hρ0.2
  have hfam : ∀ l : Fin L, Rqc.Drel σ (Rqc.pinch (pairProj r r' α) σ) ≤
      ∑ i : Fin s, Rqc.Drel σ (Rqc.pinch (witQ (r + 1) (r' + 1) α v ((l : ℕ) * s * m) m s i) σ) +
        Real.binEntropy τ := by
    intro l
    have hl : (l : ℕ) * s * m + s * m ≤ n :=
      calc (l : ℕ) * s * m + s * m = ((l : ℕ) + 1) * (s * m) := by ring
        _ ≤ L * (s * m) := Nat.mul_le_mul_right _ l.2
        _ = L * s * m := by ring
        _ ≤ n := hLsm
    exact (isProjFamily_witQ (r + 1) (r' + 1) α v ((l : ℕ) * s * m) m s).Drel_pinch_le_sum_add_binEntropy
      (conjTranspose_pairProj α) (pairProj_mul_self α)
      (fun i => pairProj_mul_latQ hq0 (witBlock v ((l : ℕ) * s * m) m i)) hσ hσtr
      (cells_coh_weight_le_annW hq hw0 hw1 v hl hm hα hS hτ0 hτ hρ0) hτ2
  have hre : ∑ l : Fin L, ∑ i : Fin s,
      Rqc.Drel σ (Rqc.pinch (witQ (r + 1) (r' + 1) α v ((l : ℕ) * s * m) m s i) σ) =
      ∑ b : Fin (L * s), Rqc.Drel σ (Rqc.pinch (witQ (r + 1) (r' + 1) α v 0 m (L * s) b) σ) :=
    sum_witBlock_families v L s m (fun B => Rqc.Drel σ (Rqc.pinch (latQ (r + 1) (r' + 1) α B) σ))
  have hsum := Finset.sum_le_sum fun (l : Fin L) (_ : l ∈ Finset.univ) => hfam l
  rw [Finset.sum_add_distrib, hre, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  calc Rqc.Drel σ (Rqc.pinch (pairProj r r' α) σ)
      = (1 / (L : ℝ)) * ((L : ℝ) * Rqc.Drel σ (Rqc.pinch (pairProj r r' α) σ)) := by
        rw [← mul_assoc, one_div_mul_cancel hL0.ne', one_mul]
    _ ≤ (1 / (L : ℝ)) * (∑ b : Fin (L * s),
          Rqc.Drel σ (Rqc.pinch (witQ (r + 1) (r' + 1) α v 0 m (L * s) b) σ) +
          (L : ℝ) * Real.binEntropy τ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [mul_add, ← mul_assoc, one_div_mul_cancel hL0.ne', one_mul]

/-! ## Lemma C -/

/-- **Lemma C** (pair-removal level by cell pinching averaged over `reL` families). If `lvlS k θ` cells of
`lvlM q k` sites fit (`lvlS k θ · lvlM q k ≤ n`) and the first `a` gates drawn from `reW G` have `(1,1)` error
`etaLvl k θ`, then the level step holds after `a + s` gates at rate `reAlvl n q k (reE G) Δ θ` with slack
`midTmin k θ`. -/
theorem lvlStepW_cells (hq : 2 ≤ q) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hsm : lvlS k θ * lvlM q k ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hrk : r + r' + 2 ≤ k) {a : ℕ}
    (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (etaLvl k θ)) (s : ℕ) :
    LvlStepW n q (reW G) r r' (reAlvl n q k (reE G) Δ θ) (a + s) (midTmin k θ) := by
  intro β _ _ ρ0 hρ0 hpd0
  obtain ⟨VP⟩ := vPath_exists hn (isWindow_gEdges hconn)
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (reE_pos hn hconn)
  have hL := one_le_reL (q := q) (k := k) hθ hθ2 hsm
  have hLsm := reL_mul_le (n := n) (q := q) (k := k) (θ := θ)
  have hS := parErrLe11_iidLawW_add (b := s) hw0 hw1 hW
  have ht0 := (midTmin_pos (k := k) hθ).le
  have ht1 := midTmin_le_half (k := k) hθ hθ2
  have hτ1 : midTmin k θ ^ 2 / 4 ≤ 1 / 2 := by nlinarith
  have hτt : Real.binEntropy (midTmin k θ ^ 2 / 4) ≤ midTmin k θ := by
    refine (binEntropy_le_two_sqrt (by positivity) (by linarith)).trans (le_of_eq ?_)
    rw [show midTmin k θ ^ 2 / 4 = (midTmin k θ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    ring
  set σ := annChanW (r + 1) (r' + 1) β (reW G) (a + s) ρ0 with hσdef
  have hσ : σ.PosDef := posDef_annChanW _ _ β _ hw0 hw1 _ hpd0
  have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_annChanW _ _ β _ hw1]; exact hρ0.2
  -- Steps 1–3: averaging over the families
  have h1 : Rqc.Drel σ (Rqc.pinch (pairProj r r' β) σ) ≤
      (1 / (reL n q k θ : ℝ)) * ∑ b : Fin (reL n q k θ * lvlS k θ),
        Rqc.Drel σ (Rqc.pinch (witQ (r + 1) (r' + 1) β VP.v 0 (lvlM q k) (reL n q k θ * lvlS k θ) b) σ) +
        Real.binEntropy (midTmin k θ ^ 2 / 4) :=
    Drel_pinch_le_avg_cells_annW hq hw0 hw1 VP.v hL hLsm (lvlM_spec_pairs hq hpk)
    (two_mul_pairs_le_pow_lvlM hq hpk) hS (by positivity) (lvl_weight_le hθ hpk) hτ1 hρ0 hpd0
  -- Step 4: the cells against the routed virtual pairs
  have h4 : ∑ b : Fin (reL n q k θ * lvlS k θ),
      Rqc.Drel σ (Rqc.pinch (witQ (r + 1) (r' + 1) β VP.v 0 (lvlM q k) (reL n q k θ * lvlS k θ) b) σ) ≤
      lvlK q k Δ * vEdgeSum (r + 1) (r' + 1) β VP.v σ :=
    sum_Drel_pinch_cells_le (r + 1) (r' + 1) β (by omega) hΔ hgap (by omega) hpk VP.v two_le_lvlM hLsm hσ hσtr
  -- Step 5: virtual order to gates
  have h5 := vEdgeSum_le_reW (by omega) hpk VP β hσ
  have hK := lvlK_nonneg (q := q) (k := k) hΔ
  have hL0 : (0 : ℝ) < (reL n q k θ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h45 : (1 / (reL n q k θ : ℝ)) * ∑ b : Fin (reL n q k θ * lvlS k θ),
      Rqc.Drel σ (Rqc.pinch (witQ (r + 1) (r' + 1) β VP.v 0 (lvlM q k) (reL n q k θ * lvlS k θ) b) σ) ≤
      reAlvl n q k (reE G) Δ θ * gAvgW (r + 1) (r' + 1) β (reW G) σ := by
    calc _ ≤ (1 / (reL n q k θ : ℝ)) *
          (lvlK q k Δ * (33 * sleKJ q k * (reE G : ℝ) * gAvgW (r + 1) (r' + 1) β (reW G) σ)) :=
          mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hK)) (by positivity)
      _ = _ := by unfold reAlvl; ring
  -- the chain rule `x = D(σ‖Zσ) + D(Zσ‖E Zσ)`
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) β
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') β
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') β
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') β
  have hZ := Rqc.isCondExp_pinch hPh hPP
  have hEZ : ∀ X, haarCE (r + 1) (r' + 1) β (Rqc.pinch (pairProj r r' β) X) = haarCE (r + 1) (r' + 1) β X :=
    fun X => haarCE_pinch hPP hPc (pairCentral n q r r' β) X
  have hdec := Rqc.Drel_eq_add_pinch_of_absorb hE hZ hEZ hσ.posSemidef hσtr
  linarith only [h1, h45, hτt, hdec]

end Lattice

end StrongKDesign

end
