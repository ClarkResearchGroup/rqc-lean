import Designs.Strong.Additive.HigherMoments.Criteria.MixedSectors
import Designs.Model.MiddleWinStatement
import RqcLean.Entropy.Pinching.Coherence
import RqcLean.Analysis.RelaxRec

/-!
# Pair-removal levels with an abstract coherence step and start value `log 2 + t/4`

The induction on `min(p, p')` (Eisert §6) along a sequence of `g`-sweeps, with an abstract level step and with the
count `N₀` of the ordinary and `Q` sectors as a parameter. Notation: sector `(r + 1, r' + 1)`,
`E = haarCE`, `P = pairProj r r' α`, `Z = pinch P`, `Φ_l = chanList (r + 1) (r' + 1) α l`, `x(ρ) = D(ρ‖Eρ)`.

The coherence step of a window `B` after the gate list `l` is the inequality (`CohStep`)

  `D(ρ'‖Zρ') ≤ a (S(ρ') − S(ρ)) + t`,  `ρ = Φ_l ρ₀`, `ρ' = Φ_B ρ`,

for every positive definite input `ρ₀`. With the chain rule `x(ρ') = D(ρ'‖Zρ') + D(Zρ'‖E Zρ')` (`E Z = E`) and
Step 1 for the pinched state, it gives `x_{s+1} ≤ a (x_s − x_{s+1}) + t/2`. The start value of a level is
`x ≤ log 2 + t/4` (`D(ρ‖Zρ) ≤ log 2`), so a level costs `lvlN a k θ = ⌈(1 + a) log (2 / tmin)⌉₊` windows, without
a `log n`.

## Main results

* `CohStep`, `CohStep.mono`: the abstract coherence step;
* `cohStep_of_condExp`: the step from a conditional expectation `F` with `Z F = F Z`;
* `cohStep_of_winCoh`: the step from the region twirl of the first `b` sites of a window (`WinCoh`, `CohLeR`);
* `lvlRec_le`: relaxation of one level in `lvlN a k θ` rounds;
* `secLe_step_of_cohStep`: one level;
* `secLe_level_of_cohStep`: level `m = min(p, p')` is within `4^m · midTmin` after `N₀ + m · lvlN a k θ` windows;
* **`entropyLe_mixed_of_cohStep`**: every mixed sector satisfies `EntropyLe … θ` after
  `N₀ + midJ k · lvlN a k θ` windows.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

section Step

/-- **Coherence step** for the window `B` after the gate list `l`, sector `(r + 1, r' + 1)`: for every positive
definite input, with `ρ = Φ_l ρ₀` and `ρ' = Φ_B ρ`: `D(ρ'‖Zρ') ≤ a (S(ρ') − S(ρ)) + t`. -/
def CohStep (n q r r' : ℕ) (a : ℝ) (l B : List (Edge n)) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ0 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ0 ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → ρ0.PosDef →
      Rqc.Drel (chanList (r + 1) (r' + 1) α (l ++ B) ρ0)
          (Rqc.pinch (pairProj r r' α) (chanList (r + 1) (r' + 1) α (l ++ B) ρ0)) ≤
        a * (Rqc.vnEntropy (chanList (r + 1) (r' + 1) α (l ++ B) ρ0) -
          Rqc.vnEntropy (chanList (r + 1) (r' + 1) α l ρ0)) + t

variable {n q k g : ℕ} {θ : ℝ}

theorem CohStep.mono {r r' : ℕ} {a t t' : ℝ} {l B : List (Edge n)} (h : CohStep n q r r' a l B t)
    (ht : t ≤ t') : CohStep n q r r' a l B t' :=
  fun α _ _ ρ0 hρ0 hpd0 => (h α ρ0 hρ0 hpd0).trans (by linarith)

/-- `CohStep` from a conditional expectation that commutes with the pinching. -/
theorem cohStep_of_condExp {r r' : ℕ} {a t : ℝ} {l B : List (Edge n)}
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ0 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
      ρ0 ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → ρ0.PosDef →
      ∃ F : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ →ₗ[ℂ]
          Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
        Rqc.IsCondExp F ∧ (∀ X, Rqc.pinch (pairProj r r' α) (F X) = F (Rqc.pinch (pairProj r r' α) X)) ∧
        Rqc.Drel (chanList (r + 1) (r' + 1) α (l ++ B) ρ0) (F (chanList (r + 1) (r' + 1) α (l ++ B) ρ0)) ≤
          a * (Rqc.vnEntropy (chanList (r + 1) (r' + 1) α (l ++ B) ρ0) -
            Rqc.vnEntropy (chanList (r + 1) (r' + 1) α l ρ0)) ∧
        Rqc.Drel (F (chanList (r + 1) (r' + 1) α (l ++ B) ρ0))
          (Rqc.pinch (pairProj r r' α) (F (chanList (r + 1) (r' + 1) α (l ++ B) ρ0))) ≤ t) :
    CohStep n q r r' a l B t := by
  intro α _ _ ρ0 hρ0 hpd0
  obtain ⟨F, hF, hFZ, hcost, hcoh⟩ := h α ρ0 hρ0 hpd0
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hZ := Rqc.isCondExp_pinch hPh hPP
  have hpd : (chanList (r + 1) (r' + 1) α (l ++ B) ρ0).PosDef := posDef_chanList _ _ α _ hpd0
  have htr : (chanList (r + 1) (r' + 1) α (l ++ B) ρ0).trace.re = 1 := by
    rw [trace_chanList]; exact hρ0.2
  have h1 := Rqc.Drel_pinch_le_add_pinch hF hZ hFZ hpd htr
  linarith

/-- The region-twirl step (M7): `WinCoh` (cost) and `CohLeR` (coherence) for regions of `b` sites. -/
theorem cohStep_of_winCoh {r r' b : ℕ} {a t : ℝ} (hbn : b ≤ n)
    (hcohw : WinCoh n q g (r + 1) (r' + 1) b a) {l B : List (Edge n)} (hB : IsGSweep g B)
    (hcoh : ∀ R : Finset (Fin n), R.card = b → CohLeR n q r r' R (l ++ B) t) :
    CohStep n q r r' a l B t := by
  obtain ⟨v, hv⟩ := hcohw B hB
  refine cohStep_of_condExp fun α _ _ ρ0 hρ0 hpd0 => ?_
  have hF : Rqc.IsCondExp (regionCE (q := q) (r + 1) (r' + 1) α (pathSitesV v 0 b)) :=
    isCondExp_regionCE (r + 1) (r' + 1) α _
  refine ⟨regionCE (q := q) (r + 1) (r' + 1) α (pathSitesV v 0 b), hF,
    fun X => Rqc.pinch_map_of_fixed hF (regionCE_pairProj α _) X, ?_, ?_⟩
  · rw [chanList_append]
    exact hv α _ (posDef_chanList _ _ α l hpd0) (by rw [trace_chanList]; exact hρ0.2)
  · exact hcoh _ (by rw [card_pathSitesV v hbn]; omega) α ρ0 hρ0 hpd0

/-- Relaxation of one level: start value `≤ log 2 + t/4`, target `t ≥ tmin`, `lvlN a k θ` rounds. -/
theorem lvlRec_le {x : ℕ → ℝ} {a t : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) (ht : midTmin k θ ≤ t) (ht1 : t ≤ 1)
    (hx0 : 0 ≤ x 0) (hxI : x 0 ≤ Real.log 2 + t / 4) {N : ℕ} (hN : lvlN a k θ ≤ N)
    (h : ∀ s < N, x (s + 1) ≤ a * (x s - x (s + 1)) + t / 2) : x N ≤ t := by
  have htm := midTmin_pos (k := k) hθ
  have ht0 : 0 < t := htm.trans_le ht
  have hl2 : Real.log 2 < 3 / 4 := Real.log_two_lt_d9.trans (by norm_num)
  have hX : x 0 ≤ 1 := by linarith
  have hlog : Real.log (1 / (t / 2)) ≤ Real.log (2 / midTmin k θ) := by
    apply Real.log_le_log (one_div_pos.2 (by linarith))
    rw [one_div_div, div_le_div_iff₀ ht0 htm]
    linarith
  have hNr : (1 + a) * Real.log (1 / (t / 2)) ≤ N := by
    calc (1 + a) * Real.log (1 / (t / 2)) ≤ (1 + a) * Real.log (2 / midTmin k θ) :=
          mul_le_mul_of_nonneg_left hlog (by linarith)
      _ ≤ (lvlN a k θ : ℝ) := by unfold lvlN; exact Nat.le_ceil _
      _ ≤ N := by exact_mod_cast hN
  have h2 := Rqc.relax_rec_le_target ha (by linarith : (0 : ℝ) ≤ t / 2) one_pos
    (by linarith : (0 : ℝ) < t / 2) hx0 hX hNr h
  linarith

/-- **One level, abstract step, start value `log 2 + t/4`.** Sector `(r + 1, r' + 1)`, target
`midTmin k θ ≤ t ≤ 1`. Suppose that from window `N₁` on the lower sector `(r, r')` and the `Q` sector are within
`t/4` and every window satisfies the coherence step `CohStep` with rate `a` and error `t/4`. Then the sector is
within `t` after `N ≥ N₁ + lvlN a k θ` windows. -/
theorem secLe_step_of_cohStep {a : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) {r r' : ℕ} (l : List (Edge n))
    (S : SweepSeq n g) {t : ℝ} (ht : midTmin k θ ≤ t) (ht1 : t ≤ 1) {N₁ : ℕ}
    (hlow : ∀ s, N₁ ≤ s → SecLe n q r r' (l ++ S.list s) (t / 4))
    (hQ : ∀ s, N₁ ≤ s → QSecLe n q r r' (l ++ S.list s) (t / 4))
    (hcoh : ∀ s, N₁ ≤ s → CohStep n q r r' a (l ++ S.list s) (S.win s) (t / 4))
    {N : ℕ} (hN : N₁ + lvlN a k θ ≤ N) : SecLe n q (r + 1) (r' + 1) (l ++ S.list N) t := by
  intro α _ _ ρ0 hρ0 hpd0
  have htm := midTmin_pos (k := k) hθ
  have ht0 : 0 < t := lt_of_lt_of_le htm ht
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
  have hstep : ∀ j < N - N₁, x (j + 1) ≤ a * (x j - x (j + 1)) + t / 2 := by
    intro j _
    set s := N₁ + j with hs
    set ρ' := chanList (r + 1) (r' + 1) α (S.win s) (ρs s) with hρ'
    have hρ'pd : ρ'.PosDef := posDef_chanList _ _ α _ (hpd s)
    have hρ'tr : ρ'.trace.re = 1 := by rw [hρ', trace_chanList]; exact htrs s
    have hρ'0 : chanList (r + 1) (r' + 1) α (l ++ S.list s ++ S.win s) ρ0 = ρ' := by
      rw [chanList_append, chanList_append]
    have hρs0 : chanList (r + 1) (r' + 1) α (l ++ S.list s) ρ0 = ρs s := by
      rw [chanList_append]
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
    -- the coherence step of window `s`
    have hcs := hcoh s (by omega) α ρ0 hρ0 hpd0
    rw [hρ'0, hρs0] at hcs
    have hdec := Rqc.Drel_eq_add_pinch_of_absorb hE hZ hEZ hρ'pd.posSemidef hρ'tr
    -- the pinched state (Step 1)
    have hz := Drel_pinch_chanList_le (l ++ S.list s ++ S.win s) (by linarith) ((hlow s (by omega)).append _)
      ((hQ s (by omega)).append _) α hρ0
    rw [hρ'0] at hz
    rw [hxj]
    have hx' : Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') ≤
        a * (Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s)) - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ')) +
          t / 2 := by
      have e : Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s)) - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') =
          Rqc.vnEntropy ρ' - Rqc.vnEntropy (ρs s) := by
        rw [hxs, hxs', hSE]; ring
      rw [e]
      linarith
    have hdiff : Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s)) - Rqc.Drel ρ' (haarCE (r + 1) (r' + 1) α ρ') ≤
        Rqc.Drel (ρs s) (haarCE (r + 1) (r' + 1) α (ρs s)) - x (j + 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hdiff ha]
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd _).posSemidef (hE.posDef (hpd _)) (htrs _)
    (by rw [hE.trace]; exact htrs _)
  have hxI : x 0 ≤ Real.log 2 + t / 4 := by
    have h1 := Rqc.Drel_le_log_two_add_pinch hE hPh hPP hEZ (hpd N₁) (htrs N₁)
    have h2 := Drel_pinch_chanList_le (l ++ S.list N₁) (by linarith) (hlow N₁ le_rfl) (hQ N₁ le_rfl) α hρ0
    have hρN : chanList (r + 1) (r' + 1) α (l ++ S.list N₁) ρ0 = ρs N₁ := by
      rw [chanList_append]
    rw [hρN] at h2
    show Rqc.Drel (ρs N₁) (haarCE (r + 1) (r' + 1) α (ρs N₁)) ≤ Real.log 2 + t / 4
    linarith
  have hrec := lvlRec_le (k := k) ha hθ ht ht1 hx0 hxI (N := N - N₁) (by omega) hstep
  have hNN : N₁ + (N - N₁) = N := by omega
  have hxN : x (N - N₁) = Rqc.Drel (ρs N) (haarCE (r + 1) (r' + 1) α (ρs N)) := by
    simp only [hxdef, hNN]
  show Rqc.Drel (chanList (r + 1) (r' + 1) α (l ++ S.list N) ρ0)
    (haarCE (r + 1) (r' + 1) α (chanList (r + 1) (r' + 1) α (l ++ S.list N) ρ0)) ≤ t
  rw [chanList_append]
  change Rqc.Drel (ρs N) (haarCE (r + 1) (r' + 1) α (ρs N)) ≤ t
  rw [← hxN]
  exact hrec

end Step

/-! ## The induction on `min(p, p')` -/

section Induction

variable {n q k g : ℕ} {θ : ℝ}

/-- **The induction on `min(p, p')`** from a count `N₀` of the ordinary and `Q` part. Given the ordinary sectors
(`hord`) and the `Q` sectors (`hQ`) within `midTmin` from window `N₀` on, and the coherence step with rate `a` and
error `midTmin` for every mixed sector and every window from `N₀` on (`hcoh`): every sector with `min(p, p') = m`,
`p + p' ≤ k` is within `4^m · midTmin k θ` after `N₀ + m · lvlN a k θ` windows. -/
theorem secLe_level_of_cohStep {a : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (l : List (Edge n))
    (S : SweepSeq n g) {N₀ : ℕ}
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, N₀ ≤ s →
      SecLe n q p p' (l ++ S.list s) (midTmin k θ))
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s → QSecLe n q r r' (l ++ S.list s) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s →
      CohStep n q r r' a (l ++ S.list s) (S.win s) (midTmin k θ)) :
    ∀ m p p', min p p' = m → p + p' ≤ k → ∀ s, N₀ + m * lvlN a k θ ≤ s →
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
    have hmJ : m + 1 ≤ midJ k := by unfold midJ; omega
    have h1 : 4 ^ (m + 1) * midTmin k θ ≤ 1 := by
      have h4J : (4 : ℝ) ^ (m + 1) ≤ 4 ^ midJ k := pow_le_pow_right₀ (by norm_num) hmJ
      have e : (4 : ℝ) ^ midJ k * midTmin k θ = 2 * θ ^ 2 := by
        unfold midTmin midT
        field_simp
      have hT := midT_le_half hθ hθ2
      unfold midT at hT
      calc (4 : ℝ) ^ (m + 1) * midTmin k θ ≤ 4 ^ midJ k * midTmin k θ :=
            mul_le_mul_of_nonneg_right h4J htm.le
        _ = 2 * θ ^ 2 := e
        _ ≤ 1 := by linarith
    have hs' : N₀ + m * lvlN a k θ + lvlN a k θ ≤ s := by
      rw [add_mul, one_mul] at hs
      omega
    refine secLe_step_of_cohStep ha hθ l S hle' h1 (N₁ := N₀ + m * lvlN a k θ) ?_ ?_ ?_ hs'
    · intro s' hs'
      rw [ht4]
      exact ih r r' hmin (by omega) s' hs'
    · intro s' hs'
      rw [ht4]
      exact (hQ r r' (by omega) s' (by omega)).mono hle
    · intro s' hs'
      rw [ht4]
      exact (hcoh r r' (by omega) s' (by omega)).mono hle

/-- **The mixed sectors** after `N₀ + ⌊k/2⌋ · lvlN a k θ` windows. Inputs as in `secLe_level_of_cohStep`; for
`p, p' ≥ 1`, `p + p' ≤ k`, the sector `(p, p')` satisfies `EntropyLe … θ` after the prefix `l` and `s` windows. -/
theorem entropyLe_mixed_of_cohStep {a : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (l : List (Edge n))
    (S : SweepSeq n g) {N₀ : ℕ}
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, N₀ ≤ s →
      SecLe n q p p' (l ++ S.list s) (midTmin k θ))
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s → QSecLe n q r r' (l ++ S.list s) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s →
      CohStep n q r r' a (l ++ S.list s) (S.win s) (midTmin k θ))
    {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k) {s : ℕ}
    (hs : N₀ + midJ k * lvlN a k θ ≤ s) :
    EntropyLe n q p p' (l ++ S.list s) θ := by
  have hmJ : min p p' ≤ midJ k := by unfold midJ; omega
  have _hpp : 1 ≤ min p p' := le_min hp hp'
  have hNs : N₀ + min p p' * lvlN a k θ ≤ s := by
    have := Nat.mul_le_mul_right (lvlN a k θ) hmJ
    omega
  have h := secLe_level_of_cohStep ha hθ hθ2 l S hord hQ hcoh (min p p') p p' rfl hpk s hNs
  refine h.mono ?_
  have h4 : (4 : ℝ) ^ min p p' ≤ 4 ^ midJ k := pow_le_pow_right₀ (by norm_num) hmJ
  have htm := midTmin_pos (k := k) hθ
  have e : (4 : ℝ) ^ midJ k * midTmin k θ = 2 * θ ^ 2 := by
    unfold midTmin midT
    field_simp
  calc (4 : ℝ) ^ min p p' * midTmin k θ ≤ 4 ^ midJ k * midTmin k θ := mul_le_mul_of_nonneg_right h4 htm.le
    _ = 2 * θ ^ 2 := e

end Induction

end StrongKDesign

end
