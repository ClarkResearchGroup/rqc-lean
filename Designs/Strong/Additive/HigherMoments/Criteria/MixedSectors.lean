import Designs.Graphs.VirtualPath
import Designs.Strong.Additive.HigherMoments.Criteria.StartValues
import Designs.Strong.Additive.HigherMoments.Criteria.Definitions
import Designs.KCopies.Step4PairsAreRare.TwoDesign
import Designs.Strong.Additive.HigherMoments.Criteria.LargeRegions
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.Constants.PairRecursion

/-!
# Eisert's Proposition 5.4 along a sequence of `g`-sweeps

Brief `Notes/plans/ARB_BRIEF.md`, track T4. Eisert's Proposition 5.4, with the gluing discharged, and the density step,
for a sequence of `g`-sweeps `S` with arbitrary extra gates after each window. The versions for brickwork are in
`LargeRegions.lean`, `Designs/KCopies/Averages/IndependentSplit.lean` and `StartValues.lean` in
`Misc/Designs/StrongKDesign/Middle/`. Each window `B = S.win s` brings its own virtual order `v_s` (from the per-window
hypothesis `WinBlk`), and the static inequality (5.17) is applied at the state after that window with the blocks
`blockSitesV v_s ℓ i`, `ℓ = arbEll n q k θ`.

Write `x_s = D(ρ_s‖E ρ_s)` for the state after `s` windows and `x'_s` for the state after window `s` but before its
extra gates. Per window, (5.17) and `WinBlk` give `x'_s ≤ 2 a0 (x_s − x'_s) + β_tot` (`a0 = arbA0`), and extra
gates only decrease `x`, so `x_{s+1} ≤ 2 a0 (x_s − x_{s+1}) + β_tot`; the relaxation recursion `midRec_le_half` at
`L := n, D := 1` with rate `arbA = 2 a0` gives `x_N ≤ midTmin k θ` for `N ≥ arbNord`.

## Main definitions

* `IndepTwirlDataV`, `IndepGlueV`: the static data and the gluing hypothesis of (5.17) for the blocks of `v`.

## Main results

* `Drel_haarCE_le_of_indepV`: (5.17) for one state;
* `indepTwirlDataV_regions`: the static data from the region bridges (`c = 6 k ℓ log q`, `δ = 4 k²/q^{4ℓ}`);
* `pairWeightLe_arb`: Lemma 5.2 for every region `B` with `2ℓ ≤ |B|` after every list `List.ofFn W ++ l`;
* `Drel_sweepSeq_le_qsector`: Prop 5.4 along a `SweepSeq` for positive definite inputs;
* **`qsecLe_arbG`** (rate `a0 ≥ 0`) and `qsecLe_arb` (`a0 = arbA0`): Prop 5.4 for `Q`-supported inputs after the prefix `W`
  and `s ≥ arbNord` windows.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

/-! ## The static inequality (5.17) over the blocks of a virtual order -/

section Static

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Static data of Eisert (5.17)** for the blocks `blockSitesV v ℓ i` of a virtual order `v`: a CE `F` with
`E F = F`, CEs `F_i` with `E_i F_i = F_i` (`E_i = regionCE (blockSitesV v ℓ i)`), and the Lemma 5.3 bound
`D(E_i ρ‖F_i ρ) ≤ c · re tr(P_i ρ) + δ` for every positive definite state `ρ`. -/
structure IndepTwirlDataV (v : Fin n ≃ Fin n) (ℓ : ℕ)
    (F : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (Fb : Fin (n / ℓ - 1) → (Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ))
    (P : Fin (n / ℓ - 1) → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (c δ : ℝ) : Prop where
  isCondExp : IsCondExp F
  haarCE_comp : ∀ X, haarCE p p' α (F X) = F X
  isCondExp_blk : ∀ i, IsCondExp (Fb i)
  regionCE_comp : ∀ (i : Fin (n / ℓ - 1)) X, regionCE p p' α (blockSitesV v ℓ i) (Fb i X) = Fb i X
  defect : ∀ (i : Fin (n / ℓ - 1)) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    ρ.PosDef → ρ.trace.re = 1 →
    Rqc.Drel (regionCE p p' α (blockSitesV v ℓ i) ρ) (Fb i ρ) ≤ c * (P i * ρ).trace.re + δ

/-- **Gluing of the independent twirl** over `n / ℓ − 1` blocks: `D(ρ‖Fρ) ≤ Σ_i D(ρ‖F_i ρ) + β` for every
positive definite state `ρ`. -/
def IndepGlueV (ℓ : ℕ)
    (F : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (Fb : Fin (n / ℓ - 1) → (Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)) (β : ℝ) : Prop :=
  ∀ ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, ρ.PosDef → ρ.trace.re = 1 →
    Rqc.Drel ρ (F ρ) ≤ ∑ i : Fin (n / ℓ - 1), Rqc.Drel ρ (Fb i ρ) + β

variable {p p' α}

/-- **Eisert (5.17) for one state**, blocks of a virtual order `v`: given the static data and the gluing
hypothesis, a positive definite state `ρ` of trace one with `re tr(P_i ρ) ≤ w` obeys
`D(ρ‖Eρ) ≤ Σ_i D(ρ‖E_i ρ) + (m (c w + δ) + β)`, `m = n/ℓ − 1`. -/
theorem Drel_haarCE_le_of_indepV {v : Fin n ≃ Fin n} {ℓ : ℕ}
    {F : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    {Fb : Fin (n / ℓ - 1) → (Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)}
    {P : Fin (n / ℓ - 1) → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} {c δ β w : ℝ}
    (hdat : IndepTwirlDataV p p' α v ℓ F Fb P c δ) (hglue : IndepGlueV p p' α ℓ F Fb β) (hc : 0 ≤ c)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hw : ∀ i, (P i * ρ).trace.re ≤ w) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      ∑ i : Fin (n / ℓ - 1), Rqc.Drel ρ (regionCE p p' α (blockSitesV v ℓ i) ρ) +
        (((n / ℓ - 1 : ℕ) : ℝ) * (c * w + δ) + β) := by
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hFρ : (F ρ).PosDef := hdat.isCondExp.posDef hρ
  have hFtr : (F ρ).trace.re = 1 := by rw [hdat.isCondExp.trace]; exact htr
  have hEρ : (haarCE p p' α ρ).PosDef := hE.posDef hρ
  have hEtr : (haarCE p p' α ρ).trace.re = 1 := by rw [hE.trace]; exact htr
  have h1 : Rqc.Drel ρ (F ρ) = Rqc.Drel ρ (haarCE p p' α ρ) + Rqc.Drel (haarCE p p' α ρ) (F ρ) := by
    have := hE.Drel_chain' ρ (F ρ)
    rwa [hdat.haarCE_comp] at this
  have h2 := Rqc.Drel_nonneg hEρ.posSemidef hFρ hEtr hFtr
  have hblk : ∀ i, Rqc.Drel ρ (Fb i ρ) ≤
      Rqc.Drel ρ (regionCE p p' α (blockSitesV v ℓ i) ρ) + (c * w + δ) := by
    intro i
    have hEi := isCondExp_regionCE (n := n) (q := q) p p' α (blockSitesV v ℓ i)
    have hch := hEi.Drel_chain' ρ (Fb i ρ)
    rw [hdat.regionCE_comp] at hch
    rw [hch]
    have hd := hdat.defect i ρ hρ htr
    have := mul_le_mul_of_nonneg_left (hw i) hc
    linarith
  have hsum : ∑ i : Fin (n / ℓ - 1), Rqc.Drel ρ (Fb i ρ) ≤
      ∑ i : Fin (n / ℓ - 1), Rqc.Drel ρ (regionCE p p' α (blockSitesV v ℓ i) ρ) +
        ((n / ℓ - 1 : ℕ) : ℝ) * (c * w + δ) := by
    refine (Finset.sum_le_sum fun i _ => hblk i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hg := hglue ρ hρ htr
  linarith

variable {k : ℕ} {θ : ℝ}

/-- **The static data from the region bridges** for the blocks of a virtual order `v` (Eisert Lemma 5.3 on every
block, `2ℓ ≤ |B_i| < 3ℓ`): `c = 6 k ℓ log q`, `δ = 4 k²/q^{4ℓ}`, `ℓ = arbEll n q k θ`. -/
theorem indepTwirlDataV_regions [Nonempty α] (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) :
    IndepTwirlDataV p p' α v (arbEll n q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) p p' α))
      (fun i => regionIndepCE (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) p p' α))
      (fun i => 1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) p p' α))
      (6 * k * arbEll n q k θ * Real.log q) (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * arbEll n q k θ)) where
  isCondExp := (isCondExp_indepCE _ p p' _).pullMap _
  haarCE_comp X := by
    have hb : regionCE p p' α Finset.univ =
        pullMap (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) p p' α)
          (mixedCE (q ^ (Finset.univ : Finset (Fin n)).card) p p' _) := regionMixedBridge _ p p' α
    rw [haarCE_eq_regionCE_univ, hb]
    exact pullMap_mixedCE_regionIndepCE _ X
  isCondExp_blk i := (isCondExp_indepCE _ p p' _).pullMap _
  regionCE_comp i X := by
    have hb : regionCE p p' α (blockSitesV v (arbEll n q k θ) i) =
        pullMap (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) p p' α)
          (mixedCE (q ^ (blockSitesV v (arbEll n q k θ) i).card) p p' _) := regionMixedBridge _ p p' α
    rw [hb]
    exact pullMap_mixedCE_regionIndepCE _ X
  defect i ρ hρ htr := by
    have : NeZero q := ⟨by omega⟩
    have hℓ : 1 ≤ arbEll n q k θ := one_le_arbEll hq hk hn2 hθ hθ2
    have hi : (i : ℕ) + 1 < n / arbEll n q k θ := by have := i.2; omega
    have hcard := card_blockSitesV v hℓ hi
    exact Drel_regionCE_le_explicit hq hk hp hp' hpk (two_mul_sq_le_pow_arbEll hq hk hn2 hθ hθ2)
      hcard.1 hcard.2.le (regionMixedBridge _ p p' α) hρ htr

end Static

/-! ## Lemma 5.2 for every large region after every list -/

section Weight

variable {n q k : ℕ} {θ : ℝ}

/-- **Lemma 5.2 for a large region.** If `m(ν_W) ≤ η`, `η ≥ 0`, `(r + 1) + (r' + 1) ≤ k` and `B` has at least
`2ℓ` sites (`ℓ = arbEll n q k θ`), then after the prefix `W` and any further list `l` the pairing weight of
`Q`-supported states on `B` is at most `(k²/2)(q^{-4ℓ} + η)`. -/
theorem pairWeightLe_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {r r' : ℕ}
    (hpk : r + 1 + (r' + 1) ≤ k) {a : ℕ} (W : Fin a → Edge n) {η : ℝ} (hη0 : 0 ≤ η)
    (hW : MErrLe (q := q) W η) (l : List (Edge n)) {B : Finset (Fin n)} (hB : 2 * arbEll n q k θ ≤ B.card) :
    PairWeightLe n q r r' B (List.ofFn W ++ l) ((k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ arbEll n q k θ) ^ 4 + η)) := by
  set ℓ := arbEll n q k θ with hℓdef
  have h2k : 2 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ ℓ := two_mul_sq_le_pow_arbEll hq hk hn2 hθ hθ2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hpow : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ B.card := pow_le_pow_right₀ hq1 (by omega)
  have hhb : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card := by
    have hk2 : (2 * ((r + 1) + (r' + 1)) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
      have : ((r + 1 + (r' + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
      have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      push_cast at this
      linarith
    exact_mod_cast hk2.trans (h2k.trans hpow)
  have hαh := pairAlpha_ge_half hhb
  have hα0 : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1) := by linarith
  have hinv : (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hα0 (by norm_num)]; linarith
  have hS : ParErrLe (lawAvg (q := q) (cat W l.get)) 1 1 η := (mErrLe_cat_right W _ hW).1
  have hw := pairWeightLe_of_parErrLe (r := r) (r' := r') hq (by omega) B (cat W l.get) hS hα0
  have hl : List.ofFn (cat W l.get) = List.ofFn W ++ l := by rw [List.ofFn_fin_append, List.ofFn_get]
  rw [hl] at hw
  refine hw.mono ?_
  have hpowB : ((q : ℝ) ^ ℓ) ^ 4 ≤ ((q : ℝ) ^ B.card) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hq1 (by omega)
  have hinvB : 1 / ((q : ℝ) ^ B.card) ^ 2 ≤ 1 / ((q : ℝ) ^ ℓ) ^ 4 :=
    one_div_le_one_div_of_le (by positivity) hpowB
  have hpairs := two_mul_pairs_le (k := k) hpk
  have hnn : 0 ≤ 1 / ((q : ℝ) ^ ℓ) ^ 4 + η := by positivity
  have hnn' : 0 ≤ ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η) := by positivity
  calc (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ *
        (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η))
      ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) :=
        mul_le_mul_of_nonneg_right hinv hnn'
    _ ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ ℓ) ^ 4 + η)) := by
        have : (0 : ℝ) ≤ ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add_right hinvB η) this]
    _ = 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (1 / ((q : ℝ) ^ ℓ) ^ 4 + η) := by ring
    _ ≤ (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ ℓ) ^ 4 + η) := mul_le_mul_of_nonneg_right hpairs hnn

end Weight

/-! ## Proposition 5.4 along a sequence of `g`-sweeps -/

section Dynamic

variable {n q k g : ℕ} {Δ θ : ℝ} {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The constants of (5.17): with `96 k n log q · w ≤ midTmin` and `ℓ = arbEll`, the total error
`m (6 k ℓ log q · w + 4 k²/q^{4ℓ}) + midTmin/8` lies in `[0, midTmin/2]`. -/
private theorem betaTot_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) {w : ℝ} (hw0 : 0 ≤ w)
    (hwt : 96 * (k : ℝ) * (n : ℝ) * Real.log q * w ≤ midTmin k θ) :
    0 ≤ ((n / arbEll n q k θ - 1 : ℕ) : ℝ) * (6 * k * arbEll n q k θ * Real.log q * w +
        4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * arbEll n q k θ)) + midTmin k θ / 8 ∧
      ((n / arbEll n q k θ - 1 : ℕ) : ℝ) * (6 * k * arbEll n q k θ * Real.log q * w +
        4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * arbEll n q k θ)) + midTmin k θ / 8 ≤ midTmin k θ / 2 := by
  set ℓ := arbEll n q k θ with hℓdef
  have htm := midTmin_pos (k := k) hθ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hk0 : (0 : ℝ) ≤ k := by positivity
  set m : ℕ := n / ℓ - 1 with hm
  have hmℓ : (m : ℝ) * ℓ ≤ (n : ℝ) := by
    have : m * ℓ ≤ n := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _)
    exact_mod_cast this
  have hmn : (m : ℝ) ≤ (n : ℝ) := by
    have : m ≤ n := le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
    exact_mod_cast this
  have hT1 : (m : ℝ) * (6 * k * ℓ * Real.log q * w) ≤ midTmin k θ / 8 := by
    have h1 : (m : ℝ) * (6 * k * ℓ * Real.log q * w) = 6 * ((m : ℝ) * ℓ) * ((k : ℝ) * Real.log q * w) := by
      ring
    have h2 : 0 ≤ (k : ℝ) * Real.log q * w := mul_nonneg (mul_nonneg hk0 hlogq) hw0
    have h3 := mul_le_mul_of_nonneg_left hmℓ h2
    rw [h1]
    nlinarith
  have hT2 : (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) ≤ midTmin k θ / 8 := by
    have hQ := mul_le_midTmin_mul_pow_midEll (D := 1) (L := n) hq hk hn2 hθ
    rw [← arbEll_eq, pow_one] at hQ
    have hQℓ : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos hq0 _
    have hpowℓ : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ (4 * ℓ) := pow_le_pow_right₀ hq1 (by omega)
    have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    have h1 : (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) ≤
        (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hQℓ hpowℓ) (by positivity)
    have h2 : (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ) ≤ midTmin k θ / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ hQℓ (by norm_num)]
      have h5 := mul_le_mul_of_nonneg_left hmn hk2
      have h6 : 0 ≤ (k : ℝ) ^ 2 * (n : ℝ) := by positivity
      have : (m : ℝ) * (4 * (k : ℝ) ^ 2) * 8 ≤ 64 * (k : ℝ) ^ 2 * (n : ℝ) := by linarith
      linarith
    exact h1.trans h2
  have hdel0 : (0 : ℝ) ≤ 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ) := by positivity
  have hc0 : (0 : ℝ) ≤ 6 * k * ℓ * Real.log q := by positivity
  have hsplit : (m : ℝ) * (6 * k * ℓ * Real.log q * w + 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) =
      (m : ℝ) * (6 * k * ℓ * Real.log q * w) + (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) := by
    ring
  have h0 : 0 ≤ (m : ℝ) * (6 * k * ℓ * Real.log q * w + 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) := by
    have : 0 ≤ 6 * k * ℓ * Real.log q * w := mul_nonneg hc0 hw0
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    exact mul_nonneg hm0 (add_nonneg this hdel0)
  constructor
  · linarith
  · rw [hsplit]; linarith

/-- **Eisert Prop 5.4 along a sequence of `g`-sweeps, positive definite inputs.** Sector `(p, p')`, `p, p' ≥ 1`,
`p + p' ≤ k`, `ℓ = arbEll n q k θ`. Assume the per-window block bound `WinBlk` with rate `2 a0`, the gluing of the
independent twirls over the blocks of every virtual order (error `midTmin/8`), and the pairing weights
`re tr((1 − Q_{B_i}) ρ'_s) ≤ w` after every window `s < N` for the blocks of every virtual order, with `w ≥ 0`,
`96 k n log q · w ≤ midTmin`. Then `D(ρ_N‖E ρ_N) ≤ midTmin k θ` for `N ≥ arbNord`. -/
theorem Drel_sweepSeq_le_qsectorG {a0 : ℝ} (ha0 : 0 ≤ a0)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k) [Nonempty α]
    (hblk : WinBlk n q g p p' (arbEll n q k θ) (2 * a0))
    (hglue : ∀ v : Fin n ≃ Fin n, IndepGlueV p p' α (arbEll n q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) p p' α))
      (fun i => regionIndepCE (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) p p' α))
      (midTmin k θ / 8))
    {w : ℝ} (hw0 : 0 ≤ w) (hwt : 96 * (k : ℝ) * (n : ℝ) * Real.log q * w ≤ midTmin k θ)
    (S : SweepSeq n g) {N : ℕ} (hN : arbNordG a0 n q k θ ≤ N)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hw : ∀ s < N, ∀ (v : Fin n ≃ Fin n) (i : Fin (n / arbEll n q k θ - 1)),
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) p p' α)) *
        chanList p p' α (S.win s) (chanList p p' α (S.list s) ρ)).trace.re ≤ w) :
    Rqc.Drel (chanList p p' α (S.list N) ρ) (haarCE p p' α (chanList p p' α (S.list N) ρ)) ≤ midTmin k θ := by
  set ℓ := arbEll n q k θ with hℓdef
  set βt := ((n / ℓ - 1 : ℕ) : ℝ) * (6 * k * ℓ * Real.log q * w +
    4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) + midTmin k θ / 8 with hβt
  obtain ⟨hβt0, hβt1⟩ := betaTot_le (n := n) hq hk hn2 hθ hw0 hwt
  have ha00 : 0 ≤ a0 := ha0
  have hc0 : (0 : ℝ) ≤ 6 * k * ℓ * Real.log q :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  set ρs : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ := fun s => chanList p p' α (S.list s) ρ
    with hρs
  set x : ℕ → ℝ := fun s => Rqc.Drel (ρs s) (haarCE p p' α (ρs s)) with hx
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hpd : ∀ s, (ρs s).PosDef := fun s => posDef_chanList p p' α _ hρ
  have htrs : ∀ s, (ρs s).trace.re = 1 := fun s => by rw [hρs]; dsimp only; rw [trace_chanList]; exact htr
  have hstep : ∀ s < N, x (s + 1) ≤ 2 * a0 * (x s - x (s + 1)) + βt := by
    intro s hs
    set ρ' := chanList p p' α (S.win s) (ρs s) with hρ'
    have hρ'pd : ρ'.PosDef := posDef_chanList p p' α _ (hpd s)
    have hρ'tr : ρ'.trace.re = 1 := by rw [hρ', trace_chanList]; exact htrs s
    have hnext : ρs (s + 1) = chanList p p' α (S.gap s) ρ' := by
      simp only [hρs, hρ', SweepSeq.list_succ, chanList_append]
    -- the entropy identity `S(ρ') − S(ρ_s) = x_s − x'_s`
    have hxs := Drel_haarCE_eq_vnEntropy_sub p p' α (hpd s).posSemidef (htrs s)
    have hxs' := Drel_haarCE_eq_vnEntropy_sub p p' α hρ'pd.posSemidef hρ'tr
    have hEρ' : haarCE p p' α ρ' = haarCE p p' α (ρs s) := haarCE_chanList p p' α _ _
    rw [hEρ'] at hxs'
    have hSmono := vnEntropy_le_chanList p p' α (S.win s) (hpd s).posSemidef (htrs s)
    -- extra gates only decrease `x`
    have hgap : x (s + 1) ≤ Rqc.Drel ρ' (haarCE p p' α ρ') := by
      show Rqc.Drel (ρs (s + 1)) (haarCE p p' α (ρs (s + 1))) ≤ _
      rw [hnext]
      exact Drel_haarCE_chanList_le p p' α _ hρ'pd.posSemidef hρ'tr
    -- the blocks of the window's virtual order
    obtain ⟨v, hv⟩ := hblk (S.win s) (S.isGSweep s)
    have hb := hv α (ρs s) (hpd s) (htrs s)
    have hst := Drel_haarCE_le_of_indepV (indepTwirlDataV_regions hq hk hn2 hθ hθ2 hp hp' hpk v) (hglue v) hc0
      hρ'pd hρ'tr (hw s hs v)
    have hx' : Rqc.Drel ρ' (haarCE p p' α ρ') ≤ 2 * a0 * (x s - Rqc.Drel ρ' (haarCE p p' α ρ')) + βt := by
      rw [hEρ'] at hst ⊢
      have hxs0 : x s = Rqc.Drel (ρs s) (haarCE p p' α (ρs s)) := rfl
      rw [hxs0, hxs, hxs']
      rw [hxs'] at hst
      linarith
    have hdiff : x s - Rqc.Drel ρ' (haarCE p p' α ρ') ≤ x s - x (s + 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hdiff (by linarith : (0 : ℝ) ≤ 2 * a0)]
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd 0).posSemidef (hE.posDef (hpd 0)) (htrs 0)
    (by rw [hE.trace]; exact htrs 0)
  have hxI : x 0 ≤ 2 * (k : ℝ) * (n : ℝ) ^ 1 * Real.log q := by
    have h := Drel_haarCE_le_index_n p p' α (by omega : 1 ≤ q) (hpd 0) (htrs 0)
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hm : ((n * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      have : n * (p + p') ≤ k * n := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hpk
      exact_mod_cast this
    rw [pow_one]
    refine h.trans ?_
    nlinarith
  have hN' : (1 + 2 * a0) * midLam n 1 q k θ ≤ N := by
    rw [← arbLam_eq]; exact le_trans le_arbNordG (by exact_mod_cast hN)
  have := midRec_le_half (L := n) (D := 1) hq hk hn2 le_rfl hθ hθ2 (by linarith : (0 : ℝ) ≤ 2 * a0)
    le_rfl hβt0 hx0 hxI hN' hstep
  show x N ≤ _
  linarith

/-- **Eisert Prop 5.4 along a sequence of `g`-sweeps, positive definite inputs.** Sector `(p, p')`, `p, p' ≥ 1`,
`p + p' ≤ k`, `ℓ = arbEll n q k θ`. Assume the per-window block bound `WinBlk` with rate `2 a0`, the gluing of the
independent twirls over the blocks of every virtual order (error `midTmin/8`), and the pairing weights
`re tr((1 − Q_{B_i}) ρ'_s) ≤ w` after every window `s < N` for the blocks of every virtual order, with `w ≥ 0`,
`96 k n log q · w ≤ midTmin`. Then `D(ρ_N‖E ρ_N) ≤ midTmin k θ` for `N ≥ arbNord`. -/
theorem Drel_sweepSeq_le_qsector (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k) [Nonempty α]
    (hblk : WinBlk n q g p p' (arbEll n q k θ) (2 * arbA0 n q k g Δ θ))
    (hglue : ∀ v : Fin n ≃ Fin n, IndepGlueV p p' α (arbEll n q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) p p' α))
      (fun i => regionIndepCE (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) p p' α))
      (midTmin k θ / 8))
    {w : ℝ} (hw0 : 0 ≤ w) (hwt : 96 * (k : ℝ) * (n : ℝ) * Real.log q * w ≤ midTmin k θ)
    (S : SweepSeq n g) {N : ℕ} (hN : arbNord n q k g Δ θ ≤ N)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hw : ∀ s < N, ∀ (v : Fin n ≃ Fin n) (i : Fin (n / arbEll n q k θ - 1)),
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) p p' α)) *
        chanList p p' α (S.win s) (chanList p p' α (S.list s) ρ)).trace.re ≤ w) :
    Rqc.Drel (chanList p p' α (S.list N) ρ) (haarCE p p' α (chanList p p' α (S.list N) ρ)) ≤ midTmin k θ :=
  Drel_sweepSeq_le_qsectorG (arbA0_nonneg hq hΔ) hq hk hn2 hθ hθ2 hp hp' hpk hblk hglue hw0 hwt S hN hρ htr hw

end Dynamic

/-! ## The density step: `Q`-supported inputs -/

section QSector

variable {n q k g : ℕ} {Δ θ : ℝ}

/-- **Eisert Prop 5.4 for `Q`-supported inputs along a sequence of `g`-sweeps.** On a large system
(`2 arbEll ≤ n`), after a prefix `W` with `m(ν_W) ≤ etaArb n q k θ` and `s ≥ arbNord` windows of `S`, every state of
the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies `D(Φρ‖EΦρ) ≤ midTmin k θ`,
given the per-window block bound `hblk` and the gluing of the independent twirl `hglueI` over the blocks of every
virtual order. Proof: `Drel_sweepSeq_le_qsector` for `(1 − δ) ρ + δ 1/N` with the weight bound of Lemma 5.2
(`pairWeightLe_arb`) plus `δ`, and continuity as `δ → 0⁺`. -/
theorem qsecLe_arbG {a0 : ℝ} (ha0 : 0 ≤ a0)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hn : 2 * arbEll n q k θ ≤ n) {r r' : ℕ} (hrk : r + r' + 2 ≤ k)
    (hblk : WinBlk n q g (r + 1) (r' + 1) (arbEll n q k θ) (2 * a0))
    (hglueI : ∀ (v : Fin n ≃ Fin n) (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α Finset.univ ρ) ≤
        ∑ i : Fin (n / arbEll n q k θ - 1),
          Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 8)
    {a : ℕ} (W : Fin a → Edge n) (hW : MErrLe (q := q) W (etaArb n q k θ)) (S : SweepSeq n g)
    {s : ℕ} (hs : arbNordG a0 n q k θ ≤ s) :
    QSecLe n q r r' (List.ofFn W ++ S.list s) (midTmin k θ) := by
  -- `2ℓ ≤ n` is not needed in the proof (it is part of the statement of the brief)
  have _hn : 2 * arbEll n q k θ ≤ n := hn
  intro α _ _ ρ₀ hρ₀ hQ
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  set η := etaArb n q k θ with hηdef
  have hη : 0 < η := etaArb_pos hq hk hn2 hθ
  set X := (q : ℝ) ^ arbEll n q k θ with hXdef
  set w₀ := (k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + η) with hw₀def
  have hX : 0 < X := by positivity
  have hw₀ : 0 ≤ w₀ := by positivity
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  set δ₀ := min (1 / 2) ((k : ℝ) ^ 2 * η / 2) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have : Nonempty α := nonempty_of_trace_re_eq_one hρ₀.2
  have : NeZero q := ⟨by omega⟩
  have hN : (0 : ℝ) < Fintype.card (PReg n q (r + 1) (r' + 1) × α) := by
    exact_mod_cast Fintype.card_pos
  refine le_of_tendsto ((continuousWithinAt_Drel_chanList _ α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδη : δ ≤ (k : ℝ) ^ 2 * η / 2 := hδ.2.le.trans (min_le_right _ _)
  -- the positive definite input after the prefix
  set ρ := chanList (r + 1) (r' + 1) α (List.ofFn W) (Rqc.mixId δ ρ₀) with hρdef
  have hpd : ρ.PosDef := posDef_chanList _ _ α _ (Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith))
  have htr : ρ.trace.re = 1 := by rw [hρdef, trace_chanList]; exact Rqc.re_trace_mixId hρ₀.2 δ
  -- the weight bound for the mixture
  have hwt : 96 * (k : ℝ) * (n : ℝ) * Real.log q * (w₀ + δ) ≤ midTmin k θ := by
    have hη2 : η + 2 * δ / (k : ℝ) ^ 2 ≤ eta2 n 1 q k θ := by
      have h1 : 2 * δ / (k : ℝ) ^ 2 ≤ η := by
        rw [div_le_iff₀ hk0]; linarith
      have h2 := two_mul_etaMid_le_eta2 (L := n) (D := 1) hq hk hn2 hθ hθ2
      rw [← etaArb_eq] at h2
      linarith
    have e : w₀ + δ = (k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + (η + 2 * δ / (k : ℝ) ^ 2)) := by
      rw [hw₀def]; field_simp; ring
    rw [e]
    have h := weight_const_le_midTmin (L := n) (D := 1) hq hk hn2 le_rfl hθ hθ2 hη2
    rw [← arbEll_eq, pow_one] at h
    exact h
  have hw : ∀ t < s, ∀ (v : Fin n ≃ Fin n) (i : Fin (n / arbEll n q k θ - 1)),
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) (r + 1) (r' + 1) α)) *
        chanList (r + 1) (r' + 1) α (S.win t) (chanList (r + 1) (r' + 1) α (S.list t) ρ)).trace.re ≤ w₀ + δ := by
    intro t _ v i
    have hℓ : 1 ≤ arbEll n q k θ := one_le_arbEll hq hk hn2 hθ hθ2
    have hi : (i : ℕ) + 1 < n / arbEll n q k θ := by have := i.2; omega
    have hcard := (card_blockSitesV v hℓ hi).1
    set P := 1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) (r + 1) (r' + 1) α)
    set Ψ := chanList (q := q) (r + 1) (r' + 1) α (List.ofFn W ++ (S.list t ++ S.win t)) with hΨ
    have hst : ∀ Y, chanList (r + 1) (r' + 1) α (S.win t)
        (chanList (r + 1) (r' + 1) α (S.list t) (chanList (r + 1) (r' + 1) α (List.ofFn W) Y)) = Ψ Y :=
      fun Y => by rw [hΨ, chanList_append, chanList_append]
    have hsplit : Ψ (Rqc.mixId δ ρ₀) = (1 - δ) • Ψ ρ₀ +
        (δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α)) • Ψ 1 := by
      rw [Rqc.mixId, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    have hA : (P * Ψ ρ₀).trace.re ≤ w₀ :=
      pairWeightLe_arb hq hk hn2 hθ hθ2 hpk W hη.le hW (S.list t ++ S.win t) hcard α ρ₀ hρ₀ hQ
    have hB : (P * Ψ 1).trace.re ≤ Fintype.card (PReg n q (r + 1) (r' + 1) × α) := by
      refine (re_trace_one_sub_regionPairKerProj_mul_le _ (posSemidef_chanList _ _ α _ PosSemidef.one)).trans ?_
      rw [trace_chanList, trace_one, Complex.natCast_re]
    rw [hρdef, hst, hsplit, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    have h1 : (1 - δ) * (P * Ψ ρ₀).trace.re ≤ (1 - δ) * w₀ := mul_le_mul_of_nonneg_left hA (by linarith)
    have h2 : δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α) * (P * Ψ 1).trace.re ≤ δ := by
      calc δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α) * (P * Ψ 1).trace.re
          ≤ δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α) *
            Fintype.card (PReg n q (r + 1) (r' + 1) × α) :=
            mul_le_mul_of_nonneg_left hB (div_nonneg hδ.1.le hN.le)
        _ = δ := div_mul_cancel₀ _ hN.ne'
    nlinarith [mul_nonneg hδ.1.le hw₀]
  have hglue : ∀ v : Fin n ≃ Fin n, IndepGlueV (r + 1) (r' + 1) α (arbEll n q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α))
      (fun i => regionIndepCE (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) (r + 1) (r' + 1) α))
      (midTmin k θ / 8) := by
    intro v σ hσ hσtr
    have hb₀ := indepBridge_regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α
    rw [IndepBridge] at hb₀
    have hb : ∀ i : Fin (n / arbEll n q k θ - 1),
        regionIndepCE (regionMixedEquiv (q := q) (blockSitesV v (arbEll n q k θ) i) (r + 1) (r' + 1) α) =
          latIndepCE (r + 1) (r' + 1) α (blockSitesV v (arbEll n q k θ) i) := fun i =>
      indepBridge_regionMixedEquiv (q := q) _ (r + 1) (r' + 1) α
    simp only [hb₀, hb]
    exact hglueI v α σ hσ hσtr
  have key := Drel_sweepSeq_le_qsectorG (α := α) ha0 hq hk hn2 hθ hθ2 (by omega) (by omega) hpk hblk hglue
    (by linarith [hδ.1]) hwt S hs hpd htr hw
  show Rqc.Drel (chanList (r + 1) (r' + 1) α (List.ofFn W ++ S.list s) (Rqc.mixId δ ρ₀))
    (haarCE (r + 1) (r' + 1) α (chanList (r + 1) (r' + 1) α (List.ofFn W ++ S.list s) (Rqc.mixId δ ρ₀))) ≤ _
  rw [chanList_append]
  exact key

/-- **Eisert Prop 5.4 for `Q`-supported inputs along a sequence of `g`-sweeps.** On a large system
(`2 arbEll ≤ n`), after a prefix `W` with `m(ν_W) ≤ etaArb n q k θ` and `s ≥ arbNord` windows of `S`, every state of
the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies `D(Φρ‖EΦρ) ≤ midTmin k θ`,
given the per-window block bound `hblk` and the gluing of the independent twirl `hglueI` over the blocks of every
virtual order. Proof: `Drel_sweepSeq_le_qsector` for `(1 − δ) ρ + δ 1/N` with the weight bound of Lemma 5.2
(`pairWeightLe_arb`) plus `δ`, and continuity as `δ → 0⁺`. -/
theorem qsecLe_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hn : 2 * arbEll n q k θ ≤ n) {r r' : ℕ} (hrk : r + r' + 2 ≤ k)
    (hblk : WinBlk n q g (r + 1) (r' + 1) (arbEll n q k θ) (2 * arbA0 n q k g Δ θ))
    (hglueI : ∀ (v : Fin n ≃ Fin n) (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α Finset.univ ρ) ≤
        ∑ i : Fin (n / arbEll n q k θ - 1),
          Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 8)
    {a : ℕ} (W : Fin a → Edge n) (hW : MErrLe (q := q) W (etaArb n q k θ)) (S : SweepSeq n g)
    {s : ℕ} (hs : arbNord n q k g Δ θ ≤ s) :
    QSecLe n q r r' (List.ofFn W ++ S.list s) (midTmin k θ) :=
  qsecLe_arbG (arbA0_nonneg hq hΔ) hq hk hn2 hθ hθ2 hn hrk hblk hglueI W hW S hs

end QSector

end StrongKDesign

end
