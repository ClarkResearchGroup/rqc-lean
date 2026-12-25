import Architectures.Brickwork.BrickworkRelDesign
import Architectures.Matchings.Complete.MatchingRelDesign
import LowerBounds.RelativeDepth.Statement
import LowerBounds.RelativeMixed.Proof

/-!
# The order of the strong relative-error depth of random matchings and of brickwork: proofs

The statements are in `LowerBounds/RelativeDepth/Statement.lean`.

The upper half of strong relative error `ε` in the sector `p = p' = 1` is the hypothesis `MixedRelLe` with constant
`1 + ε` (`mixedRelLe_of_strongRelLe`). By `mixedFixedBound` and `mixedRandomBound` every site then carries at least
`mixedGateBound n q (1 + ε)` gates, on average over the schedule. A circuit of `T` layers of disjoint gates has at most
`T` gates at a site (`siteGates_le_of_isLayered`). The upper bounds are `matchingRelDesign` and `brickworkRelDesign`.

## Main results

* **`matchingRelOrder : MatchingRelOrder`**: both bounds for independent random matchings.
* **`brickworkRelOrder : BrickworkRelOrder`**: both bounds for one-dimensional brickwork.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Gates at a site of a layered circuit -/

/-- A layer of disjoint gates has at most one gate at each site. -/
theorem siteGates_le_one (v : Fin n) {M : List (Edge n)} (hM : M.Pairwise GateDisjoint) : siteGates v M ≤ 1 := by
  induction M with
  | nil => exact Nat.zero_le 1
  | cons e M ih =>
    rw [List.pairwise_cons] at hM
    by_cases he : e.1.1 = v ∨ e.1.2 = v
    · have h0 : siteGates v M = 0 := by
        refine List.countP_eq_zero.2 fun f hf => ?_
        obtain ⟨h1, h2, h3, h4⟩ := hM.1 f hf
        rw [decide_eq_true_eq]
        rintro (hf' | hf') <;> rcases he with he | he
        · exact h1 (he.trans hf'.symm)
        · exact h3 (he.trans hf'.symm)
        · exact h2 (he.trans hf'.symm)
        · exact h4 (he.trans hf'.symm)
      have h1 : siteGates v (e :: M) = siteGates v M + 1 := List.countP_cons_of_pos (decide_eq_true he)
      rw [h1, h0]
    · have h1 : siteGates v (e :: M) = siteGates v M :=
        List.countP_cons_of_neg (by rw [decide_eq_true_eq]; exact he)
      rw [h1]
      exact ih hM.2

/-- A circuit of `T` layers of disjoint gates has at most `T` gates at each site. -/
theorem siteGates_le_of_isLayered (v : Fin n) {S : List (Edge n)} {T : ℕ} (hS : IsLayered S.get T) :
    siteGates v S ≤ T := by
  obtain ⟨layers, rfl, hdis, hflat⟩ := hS
  rw [List.ofFn_get] at hflat
  subst hflat
  induction layers with
  | nil => exact Nat.zero_le _
  | cons M layers ih =>
    have h : siteGates v (M :: layers).flatten = siteGates v M + siteGates v layers.flatten := by
      rw [List.flatten_cons]
      exact List.countP_append
    have h1 := siteGates_le_one v (hdis M List.mem_cons_self)
    have h2 := ih fun M' hM' => hdis M' (List.mem_cons_of_mem M hM')
    rw [h, List.length_cons]
    omega

/-- Every gate list of `T` independent random matchings consists of `T` layers of disjoint gates. -/
theorem isLayered_matchSched {T : ℕ} (σ : Fin T → Equiv.Perm (Fin n)) : IsLayered (matchSched σ).get T := by
  refine ⟨List.ofFn fun t => matchLayer (σ t), List.length_ofFn, fun M hM => ?_, List.ofFn_get _⟩
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hM
  exact (pairwise_matchLayer (σ t)).imp fun h =>
    ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)), fun e => h (Or.inr (Or.inr (Or.inl e))),
      fun e => h (Or.inr (Or.inr (Or.inr e)))⟩

/-! ## Strong relative error in the sector of one `U` and one `Ū` -/

/-- **The mixed sector of strong relative error.** Let `avg` and `μ` be the complex and the real expectation of one
ensemble, so that their Choi matrices in the sector `p = p' = 1` agree. Strong relative error `ε` at order `k ≥ 2` gives
`MixedRelLe μ (1 + ε)`. -/
theorem mixedRelLe_of_strongRelLe {avg : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ} {μ : Avg n q} {k : ℕ} {ε : ℝ}
    (h : StrongRelLe avg k ε) (hk : 2 ≤ k) (hμ : secChoi 1 1 avg = mixedChoi μ) : MixedRelLe μ (1 + ε) := by
  have hH : secChoi 1 1 (haarAvgC n q) = mixedChoi (haarLaw : Avg n q) := by
    ext s s'
    exact (RelativeMixed.mixedChoi_haar s s').symm
  have h2 := (h 1 1 hk).2
  rw [hμ, hH] at h2
  exact h2

/-- The Choi matrix of a fixed circuit in the sector `p = p' = 1`. -/
theorem secChoi_circuitAvgC_one_one (l : List (Edge n)) :
    secChoi 1 1 (circuitAvgC q l) = mixedChoi (lawAvg (q := q) l.get) := by
  ext s s'
  exact (RelativeMixed.mk_integral (RelativeMixed.integrable_entry l.get s s')).symm

/-- The Choi matrix of independent random matchings in the sector `p = p' = 1`. -/
theorem secChoi_matchAvgC_one_one (n q T : ℕ) : secChoi 1 1 (matchAvgC n q T) = mixedChoi (matchLaw n q T) := by
  ext s s'
  have h := RelativeMixed.mixedChoi_rand (q := q) (matchingSchedule n T) s s'
  rw [randLaw_matchingSchedule] at h
  rw [h]
  show ∑ σ : Fin T → Equiv.Perm (Fin n), (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℂ)⁻¹ *
      ∫ g, RelativeMixed.entryFun s s' (circuit (matchSched σ).get g) ∂gateMeasure q (matchSched σ).length =
    ∑ σ : Fin T → Equiv.Perm (Fin n), (((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ g, RelativeMixed.entryFun s s' (circuit (matchSched σ).get g) ∂gateMeasure q (matchSched σ).length
  rw [Complex.ofReal_inv, Complex.ofReal_natCast]

/-! ## The depth from both sides -/

/-- **Linear depth from both sides, random matchings**: strong relative error `ε` at order `k ≥ 2` needs
`T ≥ ((n − 1) log q² − log (1 + ε)) / log (q² + 1)` layers, and `T ≥ (2 n k log q + log (1/ε)) / matchRate q` layers
suffice. -/
theorem matchingRelOrder : MatchingRelOrder := by
  intro q k n ε hq hk hn hε
  refine ⟨fun T h => ?_, matchingRelDesign q k n ε hq hn hε⟩
  have hrel : MixedRelLe (randLaw q (matchingSchedule n T)) (1 + ε) :=
    mixedRelLe_of_strongRelLe h hk (secChoi_matchAvgC_one_one n q T)
  let v : Fin n := ⟨0, by omega⟩
  refine ((mixedRandomBound n q hq hn (matchingSchedule n T) (1 + ε) hrel).1 v).trans ?_
  calc (matchingSchedule n T).mean (fun S => (siteGates v S : ℝ))
      = ∑ ω, (matchingSchedule n T).prob ω * (siteGates v ((matchingSchedule n T).sched ω) : ℝ) := rfl
    _ ≤ ∑ ω, (matchingSchedule n T).prob ω * (T : ℝ) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (Nat.cast_le.2 (siteGates_le_of_isLayered v (isLayered_matchSched ω))) ((matchingSchedule n T).prob_nonneg ω)
    _ = T := by rw [← Finset.sum_mul, (matchingSchedule n T).sum_prob, one_mul]

/-- **Linear depth from both sides, one-dimensional brickwork**: strong relative error `ε` at order `k ≥ 2` needs
`T ≥ ((n − 1) log q² − log (1 + ε)) / log (q² + 1)` layers, and `T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q` layers
suffice. -/
theorem brickworkRelOrder : BrickworkRelOrder := by
  intro q k n s ε hq hk hn hε
  refine ⟨fun T h => ?_, brickworkRelDesign q k n s ε hq hn hε⟩
  have hrel := mixedRelLe_of_strongRelLe h hk (secChoi_circuitAvgC_one_one (chainBrickwork n s T))
  let v : Fin n := ⟨0, by omega⟩
  have hv := (mixedFixedBound n q _ hq hn (chainBrickwork n s T).get (1 + ε) hrel).1 v
  rw [List.ofFn_get] at hv
  exact hv.trans (Nat.cast_le.2 (siteGates_le_of_isLayered v (isLayered_chainBrickwork n s T)))

end StrongKDesign

end
