import Designs.Strong.Additive.HigherMoments.Criteria.MixedSectors
import Designs.Constants.PairRecursion
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Misc.Designs.StrongKDesign.PairLevels.SectorLemmas
import Misc.Designs.StrongKDesign.PairLevels.Coherence

/-!
# The induction on `min(p, p')` along a sequence of `g`-sweeps

Brief `Notes/plans/ARB_BRIEF.md`, track T4. The `g`-sweep version of the induction of
`Misc/Designs/StrongKDesign/Middle/SectorInduction.lean` (Eisert §6). Notation: `ℓ = arbEll n q k θ`, `a0 = arbA0`,
`ρ_s` the state after the prefix `l` and the first `s` windows of `S` (with their extra gates), `ρ'_s` the state
after window `s` but before its extra gates, `x_s = D(ρ_s‖E ρ_s)`, `x'_s = D(ρ'_s‖E ρ'_s)`.

For a mixed sector `(r + 1, r' + 1)`, window `s` brings a virtual order `v_s` (per-window hypothesis `WinCoh`), and
`F_s` is the region twirl of the first `2ℓ` sites of `v_s`. As in `secLe_step`,
`x'_s ≤ D(ρ'_s‖F_s ρ'_s) + D(F_s ρ'_s‖Z F_s ρ'_s) + D(Z ρ'_s‖E Z ρ'_s) ≤ a0 (x_s − x'_s) + t/4 + t/4`
(`WinCoh`, Lemma 6.2 for the region `pathSitesV v_s 0 (2ℓ)` (`CohLeR`), and Step 1 with the lower and `Q` bounds
moved past the window by `SecLe.append`, `QSecLe.append`), and extra gates only decrease `x`.

## Main results

* `secLe_step_arbG`: one level of the induction (`arbNqG a0` further windows), for any rate `a0 ≥ 0`;
* `secLe_level_arbG`: level `m = min(p, p')` reaches `4^m · midTmin` after `arbNordG a0 + m · arbNqG a0` windows;
* **`entropyLe_mixed_arbG`**: every mixed sector satisfies `EntropyLe … θ` after `NarbG a0` windows;
* `secLe_step_arb`, `secLe_level_arb`, `entropyLe_mixed_arb`: the case `a0 = arbA0 n q k g Δ θ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

section Step

variable {n q k g : ℕ} {Δ θ : ℝ}

theorem CohLeR.mono {r r' : ℕ} {B : Finset (Fin n)} {l : List (Edge n)} {t t' : ℝ} (h : CohLeR n q r r' B l t)
    (ht : t ≤ t') : CohLeR n q r r' B l t' :=
  fun α _ _ ρ hρ hpd => (h α ρ hρ hpd).trans ht

/-- **One level of Eisert's induction along a sequence of `g`-sweeps** (Steps 2–3 of the proof of Theorem 2.2).
Sector `(r + 1, r' + 1)`, `r + r' + 2 ≤ k`, large system (`2ℓ ≤ n`), target `t ≥ midTmin`. Suppose that from
window `N₁` on the lower sector `(r, r')` and the `Q` sector are within `t/4` and the coherence after the region
twirl of any `2ℓ` sites (after the window) is at most `t/4`. With the per-window bound `WinCoh` (rate `a0`), the
sector is within `t` after `N ≥ N₁ + arbNq` windows. -/
theorem secLe_step_arbG {a0 : ℝ} (ha0 : 0 ≤ a0)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hn : 2 * arbEll n q k θ ≤ n) {r r' : ℕ} (hpk : r + r' + 2 ≤ k)
    (hcohw : WinCoh n q g (r + 1) (r' + 1) (2 * arbEll n q k θ) (a0))
    (l : List (Edge n)) (S : SweepSeq n g) {t : ℝ} (ht : midTmin k θ ≤ t) {N₁ : ℕ}
    (hlow : ∀ s, N₁ ≤ s → SecLe n q r r' (l ++ S.list s) (t / 4))
    (hQ : ∀ s, N₁ ≤ s → QSecLe n q r r' (l ++ S.list s) (t / 4))
    (hcoh : ∀ s, N₁ ≤ s → ∀ B : Finset (Fin n), B.card = 2 * arbEll n q k θ →
      CohLeR n q r r' B (l ++ S.list s ++ S.win s) (t / 4))
    {N : ℕ} (hN : N₁ + arbNqG a0 n q k θ ≤ N) :
    SecLe n q (r + 1) (r' + 1) (l ++ S.list N) t := by
  intro α _ _ ρ0 hρ0 hpd0
  have htm := midTmin_pos (k := k) hθ
  have ht0 : 0 < t := lt_of_lt_of_le htm ht
  have hpk' : r + 1 + (r' + 1) ≤ k := by omega
  set ℓ := arbEll n q k θ with hℓ
  have ha00 : 0 ≤ a0 := ha0
  set ρ := chanList (r + 1) (r' + 1) α l ρ0 with hρdef
  have hρpd : ρ.PosDef := posDef_chanList _ _ α l hpd0
  have hρtr : ρ.trace.re = 1 := by rw [hρdef, trace_chanList]; exact hρ0.2
  set ρs : ℕ → Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
    fun s => chanList (r + 1) (r' + 1) α (S.list s) ρ with hρs
  have hpd : ∀ s, (ρs s).PosDef := fun s => posDef_chanList _ _ α _ hρpd
  have htrs : ∀ s, (ρs s).trace.re = 1 := fun s => by
    rw [hρs]; dsimp only; rw [trace_chanList]; exact hρtr
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hZ := Rqc.isCondExp_pinch hPh hPP
  have hEZ : ∀ X, haarCE (r + 1) (r' + 1) α (Rqc.pinch (pairProj r r' α) X) = haarCE (r + 1) (r' + 1) α X :=
    fun X => haarCE_pinch hPP hPc (pairCentral n q r r' α) X
  set x : ℕ → ℝ := fun j => Rqc.Drel (ρs (N₁ + j)) (haarCE (r + 1) (r' + 1) α (ρs (N₁ + j))) with hxdef
  have hstep : ∀ j < N - N₁, x (j + 1) ≤ a0 * (x j - x (j + 1)) + t / 2 := by
    intro j _
    set s := N₁ + j with hs
    set ρ' := chanList (r + 1) (r' + 1) α (S.win s) (ρs s) with hρ'
    have hρ'pd : ρ'.PosDef := posDef_chanList _ _ α _ (hpd s)
    have hρ'tr : ρ'.trace.re = 1 := by rw [hρ', trace_chanList]; exact htrs s
    have hρ'0 : chanList (r + 1) (r' + 1) α (l ++ S.list s ++ S.win s) ρ0 = ρ' := by
      rw [chanList_append, chanList_append]
    have hnext : ρs (s + 1) = chanList (r + 1) (r' + 1) α (S.gap s) ρ' := by
      simp only [hρs, hρ', SweepSeq.list_succ, chanList_append]
    have hxj : x j = Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s)) := rfl
    have hxj1 : x (j + 1) = Rqc.Drel (ρs (s + 1)) (haarCE (r + 1) (r' + 1) α (ρs (s + 1))) := rfl
    -- entropy bookkeeping
    have hxs := Drel_haarCE_eq_vnEntropy_sub (r + 1) (r' + 1) α (hpd s).posSemidef (htrs s)
    have hxs' := Drel_haarCE_eq_vnEntropy_sub (r + 1) (r' + 1) α hρ'pd.posSemidef hρ'tr
    have hEρ' : haarCE (r + 1) (r' + 1) α ρ' = haarCE (r + 1) (r' + 1) α (ρs s) := haarCE_chanList _ _ α _ _
    have hSE : Rqc.vnEntropy (haarCE (r + 1) (r' + 1) α ρ') = Rqc.vnEntropy (haarCE (r + 1) (r' + 1) α (ρs s)) := by
      rw [hEρ']
    have hgap : x (j + 1) ≤ Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') := by
      rw [hxj1, hnext]
      exact Drel_haarCE_chanList_le _ _ α _ hρ'pd.posSemidef hρ'tr
    -- the window's virtual order and the region twirl of its first `2ℓ` sites
    obtain ⟨v, hv⟩ := hcohw (S.win s) (S.isGSweep s)
    set F := regionCE (q := q) (r + 1) (r' + 1) α (pathSitesV v 0 (2 * ℓ)) with hFdef
    have hblock : Rqc.Drel ρ' (F ρ') ≤ a0 * (Rqc.vnEntropy ρ' - Rqc.vnEntropy (ρs s)) :=
      hv α (ρs s) (hpd s) (htrs s)
    have hF : Rqc.IsCondExp F := isCondExp_regionCE (r + 1) (r' + 1) α _
    have hFP : F (pairProj r r' α) = pairProj r r' α := regionCE_pairProj α _
    have hFZ : ∀ X, Rqc.pinch (pairProj r r' α) (F X) = F (Rqc.pinch (pairProj r r' α) X) := fun X =>
      Rqc.pinch_map_of_fixed hF hFP X
    have hdec := Rqc.Drel_le_add_pinch hE hF hZ hFZ hEZ hρ'pd hρ'tr
    -- Lemma 6.2 for the region `pathSitesV v 0 (2ℓ)`
    have hcard : (pathSitesV v 0 (2 * ℓ)).card = 2 * ℓ := by rw [card_pathSitesV v hn]; omega
    have hc := hcoh s (by omega) _ hcard α ρ0 hρ0 hpd0
    rw [hρ'0] at hc
    -- the pinched state (Step 1)
    have hz := Drel_pinch_chanList_le (l ++ S.list s ++ S.win s) (by linarith) ((hlow s (by omega)).append _)
      ((hQ s (by omega)).append _) α hρ0
    rw [hρ'0] at hz
    rw [hxj]
    have hx' : Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') ≤
        a0 * (Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s)) - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ')) +
          t / 2 := by
      have e : Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s)) - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') =
          Rqc.vnEntropy ρ' - Rqc.vnEntropy (ρs s) := by
        rw [hxs, hxs', hSE]; ring
      rw [e]
      linarith
    have hdiff : Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s)) - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') ≤
        Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s)) - x (j + 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hdiff ha00]
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd _).posSemidef (hE.posDef (hpd _)) (htrs _)
    (by rw [hE.trace]; exact htrs _)
  have hxI : x 0 ≤ 2 * (k : ℝ) * (n : ℝ) ^ 1 * Real.log q := by
    have h := Drel_haarCE_le_index_n (r + 1) (r' + 1) α (by omega : 1 ≤ q) (hpd (N₁ + 0)) (htrs _)
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hm : ((n * (r + 1 + (r' + 1)) : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      have : n * (r + 1 + (r' + 1)) ≤ k * n := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hpk'
      exact_mod_cast this
    rw [pow_one]
    refine h.trans ?_
    nlinarith
  have hNq : (1 + a0) * midLam n 1 q k θ ≤ (N - N₁ : ℕ) := by
    rw [← arbLam_eq]
    exact le_trans le_arbNqG (by exact_mod_cast (by omega : arbNqG a0 n q k θ ≤ N - N₁))
  have hrec := midRec_le_half (L := n) (D := 1) hq hk hn2 le_rfl hθ hθ2 ha00 le_rfl (by linarith) hx0 hxI hNq
    hstep
  have hNN : N₁ + (N - N₁) = N := by omega
  have hxN : x (N - N₁) = Rqc.Drel (ρs N) (haarCE (r + 1) (r' + 1) α (ρs N)) := by
    simp only [hxdef, hNN]
  show Rqc.Drel (chanList (r + 1) (r' + 1) α (l ++ S.list N) ρ0)
    (haarCE (r + 1) (r' + 1) α (chanList (r + 1) (r' + 1) α (l ++ S.list N) ρ0)) ≤ t
  rw [chanList_append]
  change Rqc.Drel (ρs N) (haarCE (r + 1) (r' + 1) α (ρs N)) ≤ t
  rw [← hxN]
  linarith

/-- **One level of Eisert's induction along a sequence of `g`-sweeps** (Steps 2–3 of the proof of Theorem 2.2).
Sector `(r + 1, r' + 1)`, `r + r' + 2 ≤ k`, large system (`2ℓ ≤ n`), target `t ≥ midTmin`. Suppose that from
window `N₁` on the lower sector `(r, r')` and the `Q` sector are within `t/4` and the coherence after the region
twirl of any `2ℓ` sites (after the window) is at most `t/4`. With the per-window bound `WinCoh` (rate `a0`), the
sector is within `t` after `N ≥ N₁ + arbNq` windows. -/
theorem secLe_step_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hn : 2 * arbEll n q k θ ≤ n) {r r' : ℕ} (hpk : r + r' + 2 ≤ k)
    (hcohw : WinCoh n q g (r + 1) (r' + 1) (2 * arbEll n q k θ) (arbA0 n q k g Δ θ))
    (l : List (Edge n)) (S : SweepSeq n g) {t : ℝ} (ht : midTmin k θ ≤ t) {N₁ : ℕ}
    (hlow : ∀ s, N₁ ≤ s → SecLe n q r r' (l ++ S.list s) (t / 4))
    (hQ : ∀ s, N₁ ≤ s → QSecLe n q r r' (l ++ S.list s) (t / 4))
    (hcoh : ∀ s, N₁ ≤ s → ∀ B : Finset (Fin n), B.card = 2 * arbEll n q k θ →
      CohLeR n q r r' B (l ++ S.list s ++ S.win s) (t / 4))
    {N : ℕ} (hN : N₁ + arbNq n q k g Δ θ ≤ N) :
    SecLe n q (r + 1) (r' + 1) (l ++ S.list N) t :=
  secLe_step_arbG (arbA0_nonneg hq hΔ) hq hk hn2 hθ hθ2 hn hpk hcohw l S ht hlow hQ hcoh hN

end Step

/-! ## The induction on `min(p, p')` -/

section Induction

variable {n q k g : ℕ} {Δ θ : ℝ}

/-- **Eisert's induction on `min(p, p')` along a sequence of `g`-sweeps**, large system (`2ℓ ≤ n`). Given the
ordinary sectors after `arbNord` windows (`hord`), the per-window coherence bound `WinCoh` in every sector, and for
every mixed sector `(r + 1, r' + 1)` the `Q`-sector bound and the coherence bound for every region of `2ℓ` sites
(target `midTmin`, from `arbNord` windows on, after the prefix `l`): every sector with `min(p, p') = m`,
`p + p' ≤ k` is within `4^m · midTmin k θ` after `arbNord + m · arbNq` windows. -/
theorem secLe_level_arbG {a0 : ℝ} (ha0 : 0 ≤ a0)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hn : 2 * arbEll n q k θ ≤ n) (l : List (Edge n)) (S : SweepSeq n g)
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, arbNordG a0 n q k θ ≤ s →
      SecLe n q p p' (l ++ S.list s) (midTmin k θ))
    (hcohw : ∀ p p', p + p' ≤ k → WinCoh n q g p p' (2 * arbEll n q k θ) (a0))
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, arbNordG a0 n q k θ ≤ s →
      QSecLe n q r r' (l ++ S.list s) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, arbNordG a0 n q k θ ≤ s → ∀ B : Finset (Fin n),
      B.card = 2 * arbEll n q k θ → CohLeR n q r r' B (l ++ S.list s ++ S.win s) (midTmin k θ)) :
    ∀ m p p', min p p' = m → p + p' ≤ k → ∀ s, arbNordG a0 n q k θ + m * arbNqG a0 n q k θ ≤ s →
      SecLe n q p p' (l ++ S.list s) (4 ^ m * midTmin k θ) := by
  intro m
  induction m with
  | zero =>
    intro p p' hm hpk s hs
    rw [pow_zero, one_mul]
    exact hord p p' (by omega) hpk s (by simpa using hs)
  | succ m ih =>
    intro p p' hm hpk s hs
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', p' = r' + 1 := ⟨p' - 1, by omega⟩
    have hmin : min r r' = m := by omega
    have htm := midTmin_pos (k := k) hθ
    have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have ht4 : 4 ^ (m + 1) * midTmin k θ / 4 = 4 ^ m * midTmin k θ := by rw [pow_succ]; ring
    have hle : midTmin k θ ≤ 4 ^ m * midTmin k θ := le_mul_of_one_le_left htm.le h4
    have hle' : midTmin k θ ≤ 4 ^ (m + 1) * midTmin k θ :=
      le_mul_of_one_le_left htm.le (one_le_pow₀ (by norm_num))
    have hs' : arbNordG a0 n q k θ + m * arbNqG a0 n q k θ + arbNqG a0 n q k θ ≤ s := by
      rw [add_mul, one_mul] at hs
      omega
    refine secLe_step_arbG ha0 hq hk hn2 hθ hθ2 hn (by omega) (hcohw _ _ hpk) l S hle'
      (N₁ := arbNordG a0 n q k θ + m * arbNqG a0 n q k θ) ?_ ?_ ?_ hs'
    · intro s' hs'
      rw [ht4]
      exact ih r r' hmin (by omega) s' hs'
    · intro s' hs'
      rw [ht4]
      exact (hQ r r' (by omega) s' (by omega)).mono hle
    · intro s' hs' B hB
      rw [ht4]
      exact (hcoh r r' (by omega) s' (by omega) B hB).mono hle

/-- **Eisert's induction on `min(p, p')` along a sequence of `g`-sweeps**, large system (`2ℓ ≤ n`). Given the
ordinary sectors after `arbNord` windows (`hord`), the per-window coherence bound `WinCoh` in every sector, and for
every mixed sector `(r + 1, r' + 1)` the `Q`-sector bound and the coherence bound for every region of `2ℓ` sites
(target `midTmin`, from `arbNord` windows on, after the prefix `l`): every sector with `min(p, p') = m`,
`p + p' ≤ k` is within `4^m · midTmin k θ` after `arbNord + m · arbNq` windows. -/
theorem secLe_level_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hn : 2 * arbEll n q k θ ≤ n) (l : List (Edge n)) (S : SweepSeq n g)
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, arbNord n q k g Δ θ ≤ s →
      SecLe n q p p' (l ++ S.list s) (midTmin k θ))
    (hcohw : ∀ p p', p + p' ≤ k → WinCoh n q g p p' (2 * arbEll n q k θ) (arbA0 n q k g Δ θ))
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, arbNord n q k g Δ θ ≤ s →
      QSecLe n q r r' (l ++ S.list s) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, arbNord n q k g Δ θ ≤ s → ∀ B : Finset (Fin n),
      B.card = 2 * arbEll n q k θ → CohLeR n q r r' B (l ++ S.list s ++ S.win s) (midTmin k θ)) :
    ∀ m p p', min p p' = m → p + p' ≤ k → ∀ s, arbNord n q k g Δ θ + m * arbNq n q k g Δ θ ≤ s →
      SecLe n q p p' (l ++ S.list s) (4 ^ m * midTmin k θ) :=
  secLe_level_arbG (arbA0_nonneg hq hΔ) hq hk hn2 hθ hθ2 hn l S hord hcohw hQ hcoh

/-- **The mixed sectors along a sequence of `g`-sweeps** (`p, p' ≥ 1`, `p + p' ≤ k`) on a large system
(`2 arbEll ≤ n`), after the prefix `W` (`m(ν_W) ≤ etaArb`) and `s ≥ Narb` windows of `S`:
`EntropyLe n q p p' (List.ofFn W ++ S.list s) θ`. Inputs: the ordinary sectors after `arbNord` windows (`hord`),
the per-window bounds `WinBlk` (blocks, rate `2 a0`) and `WinCoh` (first `2ℓ` sites, rate `a0`), the gluing of the
independent twirl over the blocks of every virtual order (`hglueI`), and Lemma 6.2 for every region of `2ℓ` sites
after every list that starts with `W` (`hcoh`). `PairCentral` is `pairCentral`. -/
theorem entropyLe_mixed_arbG {a0 : ℝ} (ha0 : 0 ≤ a0)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hn : 2 * arbEll n q k θ ≤ n)
    {a : ℕ} (W : Fin a → Edge n) (hW : MErrLe (q := q) W (etaArb n q k θ))
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ (S : SweepSeq n g) (s : ℕ),
      arbNordG a0 n q k θ ≤ s → SecLe n q p p' (List.ofFn W ++ S.list s) (midTmin k θ))
    (hblk : ∀ p p', p + p' ≤ k → WinBlk n q g p p' (arbEll n q k θ) (2 * a0))
    (hcohw : ∀ p p', p + p' ≤ k → WinCoh n q g p p' (2 * arbEll n q k θ) (a0))
    (hglueI : ∀ p p', p + p' ≤ k → ∀ (v : Fin n ≃ Fin n) (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel ρ (latIndepCE p p' α Finset.univ ρ) ≤
        ∑ i : Fin (n / arbEll n q k θ - 1),
          Rqc.Drel ρ (latIndepCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 8)
    (hcoh : ∀ B : Finset (Fin n), B.card = 2 * arbEll n q k θ → ∀ (l : List (Edge n)) (r r' : ℕ),
      r + r' + 2 ≤ k → CohLeR n q r r' B (List.ofFn W ++ l) (midTmin k θ))
    (S : SweepSeq n g) {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k)
    {s : ℕ} (hs : NarbG a0 n q k θ ≤ s) :
    EntropyLe n q p p' (List.ofFn W ++ S.list s) θ := by
  have hmJ : min p p' ≤ midJ k := by unfold midJ; omega
  have _hpp : 1 ≤ min p p' := le_min hp hp'
  have hNs : arbNordG a0 n q k θ + min p p' * arbNqG a0 n q k θ ≤ s := by
    have := Nat.mul_le_mul_right (arbNqG a0 n q k θ) hmJ
    unfold NarbG at hs
    omega
  have hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, arbNordG a0 n q k θ ≤ s →
      QSecLe n q r r' (List.ofFn W ++ S.list s) (midTmin k θ) := fun r r' hrk s hs =>
    qsecLe_arbG ha0 hq hk hn2 hθ hθ2 hn hrk (hblk _ _ (by omega)) (hglueI _ _ (by omega)) W hW S hs
  have hcoh' : ∀ r r', r + r' + 2 ≤ k → ∀ s, arbNordG a0 n q k θ ≤ s → ∀ B : Finset (Fin n),
      B.card = 2 * arbEll n q k θ → CohLeR n q r r' B (List.ofFn W ++ S.list s ++ S.win s) (midTmin k θ) := by
    intro r r' hrk s _ B hB
    rw [List.append_assoc]
    exact hcoh B hB _ r r' hrk
  have h := secLe_level_arbG ha0 hq hk hn2 hθ hθ2 hn (List.ofFn W) S
    (fun p p' hs0 hpk s hs => hord p p' hs0 hpk S s hs) hcohw hQ hcoh' (min p p') p p' rfl hpk s hNs
  refine h.mono ?_
  have h4 : (4 : ℝ) ^ min p p' ≤ 4 ^ midJ k := pow_le_pow_right₀ (by norm_num) hmJ
  have htm := midTmin_pos (k := k) hθ
  have e : (4 : ℝ) ^ midJ k * midTmin k θ = 2 * θ ^ 2 := by
    unfold midTmin midT
    field_simp
  calc (4 : ℝ) ^ min p p' * midTmin k θ ≤ 4 ^ midJ k * midTmin k θ := mul_le_mul_of_nonneg_right h4 htm.le
    _ = 2 * θ ^ 2 := e

/-- **The mixed sectors along a sequence of `g`-sweeps** (`p, p' ≥ 1`, `p + p' ≤ k`) on a large system
(`2 arbEll ≤ n`), after the prefix `W` (`m(ν_W) ≤ etaArb`) and `s ≥ Narb` windows of `S`:
`EntropyLe n q p p' (List.ofFn W ++ S.list s) θ`. Inputs: the ordinary sectors after `arbNord` windows (`hord`),
the per-window bounds `WinBlk` (blocks, rate `2 a0`) and `WinCoh` (first `2ℓ` sites, rate `a0`), the gluing of the
independent twirl over the blocks of every virtual order (`hglueI`), and Lemma 6.2 for every region of `2ℓ` sites
after every list that starts with `W` (`hcoh`). `PairCentral` is `pairCentral`. -/
theorem entropyLe_mixed_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hn : 2 * arbEll n q k θ ≤ n)
    {a : ℕ} (W : Fin a → Edge n) (hW : MErrLe (q := q) W (etaArb n q k θ))
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ (S : SweepSeq n g) (s : ℕ),
      arbNord n q k g Δ θ ≤ s → SecLe n q p p' (List.ofFn W ++ S.list s) (midTmin k θ))
    (hblk : ∀ p p', p + p' ≤ k → WinBlk n q g p p' (arbEll n q k θ) (2 * arbA0 n q k g Δ θ))
    (hcohw : ∀ p p', p + p' ≤ k → WinCoh n q g p p' (2 * arbEll n q k θ) (arbA0 n q k g Δ θ))
    (hglueI : ∀ p p', p + p' ≤ k → ∀ (v : Fin n ≃ Fin n) (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel ρ (latIndepCE p p' α Finset.univ ρ) ≤
        ∑ i : Fin (n / arbEll n q k θ - 1),
          Rqc.Drel ρ (latIndepCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 8)
    (hcoh : ∀ B : Finset (Fin n), B.card = 2 * arbEll n q k θ → ∀ (l : List (Edge n)) (r r' : ℕ),
      r + r' + 2 ≤ k → CohLeR n q r r' B (List.ofFn W ++ l) (midTmin k θ))
    (S : SweepSeq n g) {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k)
    {s : ℕ} (hs : Narb n q k g Δ θ ≤ s) :
    EntropyLe n q p p' (List.ofFn W ++ S.list s) θ :=
  entropyLe_mixed_arbG (arbA0_nonneg hq hΔ) hq hk hn2 hθ hθ2 hn W hW hord hblk hcohw hglueI hcoh S hp hp' hpk hs

end Induction

end StrongKDesign

end
