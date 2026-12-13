import StrongKDesign.Middle.ArbReverse

/-!
# The ordinary-sector recursion for arbitrary `g`-sweeps and the assembly skeleton

Brief `Notes/plans/ARB_BRIEF.md`, track T3. A schedule with `R ≥ 1` windows that are `g`-sweeps is a prefix followed
by a `SweepSeq` (`exists_sweepSeq`). Along a `SweepSeq`, a per-window bound `WinBound` (after every `g`-sweep,
`D(ρ'‖Eρ') ≤ c (S(ρ') − S(ρ)) + β`) gives the relaxation step `x_{s+1} ≤ c (x_s − x_{s+1}) + β` for
`x_s = D(ρ_s‖Eρ_s)` (the extra gates after a window only decrease `x`), and the relaxation recursion
(`RqcLean/Analysis/RelaxRec.lean`) gives `x_N ≤ τ + β` after `N ≥ (1 + c) log(2 k n log q / τ)` windows
(`secLe_of_winBound_log`; `secLe_of_winBound` is the case `τ = tmin/2`). The assembly `middleGSweep_of_parts` takes
the per-window bounds of the ordinary sectors (large and small systems) and the mixed-sector bound as hypotheses.

## Main results

* `exists_sweepSeq`: a list with `R ≥ 1` windows is `x ++ S.list R`;
* `secLe_of_winBound_log`, `secLe_of_winBound`, `secLe_ordinary_arbG`, `secLe_small_arbG` (generic rate `a0`) and
  their instances `secLe_ordinary_arb`, `secLe_small_arb`, `secLe_zero_zero`;
* `middleGSweep_of_partsG` (generic rate `A θ`) and `middleGSweep_of_parts`: `MiddleGSweep n q k g (Narb n q k g Δ) (etaArb n q k)` from the per-window bounds and
  the mixed-sector bound.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ : ℝ}

/-! ## Sweep sequences from windows -/

/-- A gate list with `R ≥ 1` windows that are `g`-sweeps is a prefix followed by the first `R` windows (with their
trailing gates) of a `SweepSeq`. Beyond `R` the sequence repeats window `R − 1` with no extra gates. -/
theorem exists_sweepSeq {R : ℕ} (hR : 1 ≤ R) {l : List (Edge n)} (h : HasWindowsL l R (IsGSweep g)) :
    ∃ (x : List (Edge n)) (S : SweepSeq n g), l = x ++ S.list R := by
  obtain ⟨W, Bw, hB, rfl⟩ := h
  let Bn : ℕ → List (Edge n) := fun s => Bw ⟨min s (R - 1), by omega⟩
  let Wn : ℕ → List (Edge n) := fun s => if hs : s < R then W ⟨s + 1, by omega⟩ else []
  let S : SweepSeq n g := ⟨Bn, Wn, fun s => hB _⟩
  have key : ∀ m, S.list m = (List.ofFn fun k : Fin m => Bn k ++ Wn k).flatten := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [SweepSeq.list_succ, ih, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
      simp only [Fin.val_castSucc, Fin.val_last, List.flatten_cons, List.flatten_nil, List.append_nil]
      rfl
  refine ⟨W 0, S, ?_⟩
  rw [key R]
  congr 3
  funext j
  have hj := j.2
  have e1 : Bn j = Bw j := by
    simp only [Bn]
    congr 1
    exact Fin.ext (by simp only; omega)
  have e2 : Wn j = W j.succ := by
    simp only [Wn, hj, dite_true]
    rfl
  rw [e1, e2]

/-! ## The ordinary recursion -/

/-- **The recursion along a `SweepSeq` with an explicit target.** If every `g`-sweep satisfies
`D(ρ'‖Eρ') ≤ c (S(ρ') − S(ρ)) + β` (`WinBound`) with `c ≥ 0` and `β ≥ 0`, then for every `τ > 0`, after any prefix
`l` and `N ≥ (1 + c) log(2 k n log q / τ)` windows of `S`, `D(Φρ‖E Φρ) ≤ τ + β`. The index bound
`D(ρ‖Eρ) ≤ 2 k n log q` (`Drel_haarCE_le_index_n`) is the starting value. -/
theorem secLe_of_winBound_log (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) {p p' : ℕ} (hpk : p + p' ≤ k)
    {c β τ : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hτ : 0 < τ) (hwin : WinBound n q g p p' c β)
    (l : List (Edge n)) (S : SweepSeq n g) {N : ℕ}
    (hN : (1 + c) * Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / τ) ≤ N) :
    SecLe n q p p' (l ++ S.list N) (τ + β) := by
  intro α _ _ ρ0 hρ0 hpd0
  set ρ : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
    fun s => chanList p p' α (S.list s) (chanList p p' α l ρ0) with hρdef
  set x : ℕ → ℝ := fun s => Rqc.Drel (ρ s) (haarCE p p' α (ρ s)) with hxdef
  have hρpd : ∀ s, (ρ s).PosDef := fun s => posDef_chanList p p' α _ (posDef_chanList p p' α l hpd0)
  have hρtr : ∀ s, (ρ s).trace.re = 1 := fun s => by
    simp only [hρdef, trace_chanList]
    exact hρ0.2
  have hgoal : chanList p p' α (l ++ S.list N) ρ0 = ρ N := by rw [chanList_append]
  rw [hgoal]
  show x N ≤ _
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hx0 : 0 ≤ x 0 :=
    Rqc.Drel_nonneg (hρpd 0).posSemidef (hE.posDef (hρpd 0)) (hρtr 0) (by rw [hE.trace]; exact hρtr 0)
  have hlog := log_q_pos hq
  have hxI : x 0 ≤ 2 * (k : ℝ) * (n : ℝ) * Real.log q := by
    refine (Drel_haarCE_le_index_n p p' α (by omega) (hρpd 0) (hρtr 0)).trans ?_
    have hpk' : ((n * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      rw [mul_comm (k : ℝ)]
      exact_mod_cast Nat.mul_le_mul_left n hpk
    nlinarith [mul_le_mul_of_nonneg_right hpk' hlog.le]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hX : 0 < 2 * (k : ℝ) * (n : ℝ) * Real.log q := mul_pos (mul_pos (mul_pos two_pos hk0) hn0) hlog
  have hstep : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + β := by
    intro s _
    set ρ' := chanList p p' α (S.win s) (ρ s) with hρ'def
    have hρ'pd : ρ'.PosDef := posDef_chanList p p' α _ (hρpd s)
    have hρ'tr : ρ'.trace.re = 1 := by rw [hρ'def, trace_chanList]; exact hρtr s
    have hsucc : ρ (s + 1) = chanList p p' α (S.gap s) ρ' := by
      simp only [hρdef, hρ'def, SweepSeq.list_succ, chanList_append]
    have hw := hwin (S.win s) (S.isGSweep s) α (ρ s) (hρpd s) (hρtr s)
    have hx' : Rqc.Drel ρ' (haarCE p p' α ρ') = Rqc.vnEntropy (haarCE p p' α (ρ s)) - Rqc.vnEntropy ρ' := by
      rw [Drel_haarCE_eq_vnEntropy_sub p p' α hρ'pd.posSemidef hρ'tr, hρ'def, haarCE_chanList]
    have hxs : x s = Rqc.vnEntropy (haarCE p p' α (ρ s)) - Rqc.vnEntropy (ρ s) :=
      Drel_haarCE_eq_vnEntropy_sub p p' α (hρpd s).posSemidef (hρtr s)
    have hmono : x (s + 1) ≤ Rqc.Drel ρ' (haarCE p p' α ρ') := by
      show Rqc.Drel (ρ (s + 1)) (haarCE p p' α (ρ (s + 1))) ≤ _
      rw [hsucc]
      exact Drel_haarCE_chanList_le p p' α (S.gap s) hρ'pd.posSemidef hρ'tr
    have hw' : Rqc.Drel ρ' (haarCE p p' α ρ') ≤ c * (x s - Rqc.Drel ρ' (haarCE p p' α ρ')) + β := by
      have hw0 : Rqc.Drel ρ' (haarCE p p' α ρ') ≤ c * (Rqc.vnEntropy ρ' - Rqc.vnEntropy (ρ s)) + β := hw
      refine hw0.trans (le_of_eq ?_)
      rw [hxs, hx']
      ring
    have hcm : c * (x s - Rqc.Drel ρ' (haarCE p p' α ρ')) ≤ c * (x s - x (s + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    linarith
  exact Rqc.relax_rec_le_target hc hβ hX hτ hx0 hxI hN hstep

/-- **The recursion along a `SweepSeq`.** If every `g`-sweep satisfies `D(ρ'‖Eρ') ≤ c (S(ρ') − S(ρ)) + β`
(`WinBound`) with `0 ≤ c ≤ A`, then after any prefix `l` and `N ≥ (1 + A) Λ` windows of `S`,
`D(Φρ‖E Φρ) ≤ tmin/2 + β`. -/
theorem secLe_of_winBound (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {p p' : ℕ} (hpk : p + p' ≤ k) {c A β : ℝ} (hc : 0 ≤ c) (hcA : c ≤ A) (hβ : 0 ≤ β)
    (hwin : WinBound n q g p p' c β) (l : List (Edge n)) (S : SweepSeq n g) {N : ℕ}
    (hN : (1 + A) * arbLam n q k θ ≤ N) :
    SecLe n q p p' (l ++ S.list N) (midTmin k θ / 2 + β) := by
  have ht := midTmin_pos (k := k) hθ
  have hΛ : 0 < Real.log (4 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ) := arbLam_pos hq hk hn2 hθ hθ2
  refine secLe_of_winBound_log hq hk hn2 hpk hc hβ (half_pos ht) hwin l S ?_
  have e : 2 * (k : ℝ) * (n : ℝ) * Real.log q / (midTmin k θ / 2) =
      4 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ := by
    rw [div_div_eq_mul_div]
    congr 1
    ring
  rw [e]
  exact (mul_le_mul_of_nonneg_right (by linarith) hΛ.le).trans hN

/-- **Ordinary sector, large system, generic rate.** With the per-window bound of rate `2 a0` (`a0 ≥ 0`) and gluing
error `tmin/16`, after `s ≥ arbNordG a0` windows: `D(Φρ‖E Φρ) ≤ tmin`. -/
theorem secLe_ordinary_arbG {a0 : ℝ} (ha0 : 0 ≤ a0) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) {p p' : ℕ} (hpk : p + p' ≤ k) (hwin : WinBound n q g p p' (2 * a0) (midTmin k θ / 16))
    (l : List (Edge n)) (S : SweepSeq n g) {s : ℕ} (hs : arbNordG a0 n q k θ ≤ s) :
    SecLe n q p p' (l ++ S.list s) (midTmin k θ) := by
  have ht := midTmin_pos (k := k) hθ
  have hN : (1 + 2 * a0) * arbLam n q k θ ≤ s :=
    le_arbNordG.trans (by exact_mod_cast hs)
  refine (secLe_of_winBound hq hk hn2 hθ hθ2 hpk (mul_nonneg zero_le_two ha0) le_rfl (by positivity)
    hwin l S hN).mono ?_
  linarith

/-- **Ordinary sector, large system.** With the per-window bound of rate `2 a0` and gluing error `tmin/16`, after
`s ≥ arbNord` windows: `D(Φρ‖E Φρ) ≤ tmin`. -/
theorem secLe_ordinary_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    {p p' : ℕ} (hpk : p + p' ≤ k) (hwin : WinBound n q g p p' (2 * arbA0 n q k g Δ θ) (midTmin k θ / 16))
    (l : List (Edge n)) (S : SweepSeq n g) {s : ℕ} (hs : arbNord n q k g Δ θ ≤ s) :
    SecLe n q p p' (l ++ S.list s) (midTmin k θ) :=
  secLe_ordinary_arbG (arbA0_nonneg hq hΔ) hq hk hn2 hθ hθ2 hpk hwin l S hs

/-- **Small system** (any sector), generic rate. With the per-window bound of rate `a0` (`a0 ≥ 0`) and no gluing
error, after `s ≥ arbNordG a0` windows: `D(Φρ‖E Φρ) ≤ tmin / 2`. -/
theorem secLe_small_arbG {a0 : ℝ} (ha0 : 0 ≤ a0) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) {p p' : ℕ} (hpk : p + p' ≤ k) (hwin : WinBound n q g p p' a0 0)
    (l : List (Edge n)) (S : SweepSeq n g) {s : ℕ} (hs : arbNordG a0 n q k θ ≤ s) :
    SecLe n q p p' (l ++ S.list s) (midTmin k θ / 2) := by
  have hN : (1 + 2 * a0) * arbLam n q k θ ≤ s :=
    le_arbNordG.trans (by exact_mod_cast hs)
  refine (secLe_of_winBound hq hk hn2 hθ hθ2 hpk ha0 (by linarith) le_rfl hwin l S hN).mono ?_
  rw [add_zero]

/-- **Small system** (any sector). With the per-window bound of rate `a0` and no gluing error, after
`s ≥ arbNord` windows: `D(Φρ‖E Φρ) ≤ tmin / 2`. -/
theorem secLe_small_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    {p p' : ℕ} (hpk : p + p' ≤ k) (hwin : WinBound n q g p p' (arbA0 n q k g Δ θ) 0)
    (l : List (Edge n)) (S : SweepSeq n g) {s : ℕ} (hs : arbNord n q k g Δ θ ≤ s) :
    SecLe n q p p' (l ++ S.list s) (midTmin k θ / 2) :=
  secLe_small_arbG (arbA0_nonneg hq hΔ) hq hk hn2 hθ hθ2 hpk hwin l S hs

/-- The sector `(0, 0)` is trivial: the global twirl acts as the identity, and `D(ρ‖Eρ) = 0`. -/
theorem secLe_zero_zero (hq : 1 ≤ q) (l : List (Edge n)) {t : ℝ} (ht : 0 ≤ t) : SecLe n q 0 0 l t := by
  intro α _ _ ρ hρ hpd
  refine (Drel_haarCE_le_index_n 0 0 α hq (posDef_chanList 0 0 α l hpd)
    (by rw [trace_chanList]; exact hρ.2)).trans ?_
  simp [ht]

/-! ## Assembly -/

/-- **`MiddleGSweep` from its parts, generic rate.** For a rate `A θ` (depending on `θ`, nonnegative when `2 ≤ q`): the per-window bounds
of the ordinary sectors on a large system (`hlarge`: rate `2 A θ`, gluing error `tmin/16`), of all sectors on a
small system (`hsmall`: rate `A θ`), and the entropy bound of the mixed sectors after `NarbG (A θ)` windows
(`hmixed`) give `MiddleGSweep n q k g (fun θ => NarbG (A θ) n q k θ) (etaArb n q k)`. -/
theorem middleGSweep_of_partsG (A : ℝ → ℝ) (hA : 2 ≤ q → ∀ θ, 0 ≤ A θ)
    (hlarge : 2 ≤ n → 2 ≤ q → 1 ≤ k → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * arbEll n q k θ ≤ n →
      ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k →
      WinBound n q g p p' (2 * A θ) (midTmin k θ / 16))
    (hsmall : 2 ≤ n → 2 ≤ q → 1 ≤ k → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → n < 2 * arbEll n q k θ →
      ∀ p p', p + p' ≤ k → WinBound n q g p p' (A θ) 0)
    (hmixed : 2 ≤ n → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * arbEll n q k θ ≤ n →
      ∀ (a : ℕ) (W : Fin a → Edge n), MErrLe (q := q) W (etaArb n q k θ) →
      ∀ (S : SweepSeq n g) (s : ℕ), NarbG (A θ) n q k θ ≤ s →
      ∀ p p', 1 ≤ p → 1 ≤ p' → p + p' ≤ k → EntropyLe n q p p' (List.ofFn W ++ S.list s) θ) :
    MiddleGSweep n q k g (fun θ => NarbG (A θ) n q k θ) (etaArb n q k) := by
  refine middleGSweep_of_entropy _ _ fun hn hq _ θ hθ hθ2 l hl a W hW p p' hpk => ?_
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := by omega
    exact secLe_zero_zero (by omega) _ (by positivity)
  have hR : 1 ≤ NarbG (A θ) n q k θ :=
    (one_le_arbNordG (hA hq θ) hq hk hn hθ hθ2).trans arbNordG_le_NarbG
  obtain ⟨x, S, rfl⟩ := exists_sweepSeq hR hl
  have hl' : List.ofFn W ++ (x ++ S.list (NarbG (A θ) n q k θ)) =
      List.ofFn (cat W x.get) ++ S.list (NarbG (A θ) n q k θ) := by
    rw [show List.ofFn (cat W x.get) = List.ofFn W ++ List.ofFn x.get from List.ofFn_fin_append W x.get,
      List.ofFn_get, List.append_assoc]
  rw [hl']
  have hW' : MErrLe (q := q) (cat W x.get) (etaArb n q k θ) := mErrLe_cat_right W x.get hW
  have hT : midTmin k θ ≤ 2 * θ ^ 2 := midTmin_le_midT hθ
  have ht := midTmin_pos (k := k) hθ
  by_cases hn' : 2 * arbEll n q k θ ≤ n
  · by_cases hs : p = 0 ∨ p' = 0
    · exact (secLe_ordinary_arbG (hA hq θ) hq hk hn hθ hθ2 hpk (hlarge hn hq hk θ hθ hθ2 hn' p p' hs hpk)
        _ S arbNordG_le_NarbG).mono hT
    · exact hmixed hn hq θ hθ hθ2 hn' _ (cat W x.get) hW' S _ le_rfl p p' (by omega) (by omega) hpk
  · exact (secLe_small_arbG (hA hq θ) hq hk hn hθ hθ2 hpk (hsmall hn hq hk θ hθ hθ2 (by omega) p p' hpk)
      _ S arbNordG_le_NarbG).mono (by linarith)

/-- **`MiddleGSweep` from its parts.** The per-window bounds of the ordinary sectors on a large system
(`hlarge`: rate `2 a0`, gluing error `tmin/16`), of all sectors on a small system (`hsmall`: rate `a0`), and the
entropy bound of the mixed sectors after `Narb` windows (`hmixed`) give
`MiddleGSweep n q k g (Narb n q k g Δ) (etaArb n q k)`. -/
theorem middleGSweep_of_parts (hΔ : 0 < Δ)
    (hlarge : 2 ≤ n → 2 ≤ q → 1 ≤ k → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * arbEll n q k θ ≤ n →
      ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k →
      WinBound n q g p p' (2 * arbA0 n q k g Δ θ) (midTmin k θ / 16))
    (hsmall : 2 ≤ n → 2 ≤ q → 1 ≤ k → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → n < 2 * arbEll n q k θ →
      ∀ p p', p + p' ≤ k → WinBound n q g p p' (arbA0 n q k g Δ θ) 0)
    (hmixed : 2 ≤ n → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * arbEll n q k θ ≤ n →
      ∀ (a : ℕ) (W : Fin a → Edge n), MErrLe (q := q) W (etaArb n q k θ) →
      ∀ (S : SweepSeq n g) (s : ℕ), Narb n q k g Δ θ ≤ s →
      ∀ p p', 1 ≤ p → 1 ≤ p' → p + p' ≤ k → EntropyLe n q p p' (List.ofFn W ++ S.list s) θ) :
    MiddleGSweep n q k g (Narb n q k g Δ) (etaArb n q k) :=
  middleGSweep_of_partsG (fun θ => arbA0 n q k g Δ θ)
    (fun hq _ => arbA0_nonneg hq hΔ)
    hlarge hsmall hmixed

end StrongKDesign
