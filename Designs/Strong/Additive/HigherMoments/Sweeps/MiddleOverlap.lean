import Designs.KCopies.Averages.OverlapError
import Designs.Strong.Additive.HigherMoments.Sweeps.MiddleSeed

/-!
# Consecutive sweeps after a seed: the overlap error is linear in the seed error

The middle theorem `middleSweepSeed` ends in trace distance `θ` and needs a seed with `(1,1)` error of order `θ²/k²`. In overlap
the error is linear in that of the seed: a seed of error `η / (16 k²)` gives overlap error `η`.

**Proof of one mixed sector.** The seed filter replaces the state after the seed by one with small Bell weights, at overlap error
`4 p r z ≤ k² z`. The sweeps bring the filtered state within trace distance `η/4` of Haar, hence within overlap error `η/4`. This
costs only a constant factor in the number of sweeps, because that number depends on the target through a logarithm. The triangle
inequality for `√η` gives `(2 √(k² z) + √(η/4))² ≤ η`.

## Main results

* `ovlClose_of_filtered`: one mixed sector;
* `middleOvlAt_of_blockDecay`: the middle conclusion in overlap from the decay of the harmonic blocks;
* **`middleSweepOverlap`**: `MiddleSweepOverlap`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour

variable {n q k g : ℕ}

/-- The middle conclusion in overlap: `MiddleWinAt` with `AOvlLe` in place of `AFwdLe`. -/
def MiddleOvlAt (n q k : ℕ) (Pw : List (Edge n) → Prop) (η : ℝ) (N : ℕ) (z : ℝ) : Prop :=
  ∀ (a b : ℕ) (W : Fin a → Edge n) (T : Fin b → Edge n), MErrLe (q := q) W z → HasWindows T N Pw →
    AOvlLe (lawAvg (q := q) (cat W T)) k η ∧ AOvlLe (lawInvAvg (q := q) (cat T W)) k η

/-- **Middle theorem for consecutive sweeps, in overlap**, after a seed of error `η / (16 k²)`. The number of sweeps is that of
`MiddleSweepSeed` at the target `η / 4`. -/
def MiddleSweepOverlap : Prop :=
  ∀ (q g : ℕ), 2 ≤ q → 1 ≤ g →
    ∀ (k n : ℕ) (η : ℝ) (G : SimpleGraph (Fin n)), 2 ≤ k → 2 ≤ n → 0 < η → η ≤ 1 / 2 → G.Connected →
      ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ sweepC q g / 40 * rowA k n (η / 4) ∧
        MiddleOvlAt n q k (Tiled N (GraphSweep G g)) η 1 (η / (16 * (k : ℝ) ^ 2))

/-! ## One mixed sector -/

/-- The gate twirls of a representation do not increase the overlap error. -/
theorem OvlClose.repChan {m : Type*} [Fintype m] [DecidableEq m] (π : UG (Reg n q) →ₜ* unitaryGroup m ℂ)
    (l : List (Edge n)) {X Y : Matrix m m ℂ} {η : ℝ} (h : OvlClose X Y η) :
    OvlClose (StrongKDesign.repChan π l X) (StrongKDesign.repChan π l Y) η := by
  induction l generalizing X Y with
  | nil => exact h
  | cons e l ih => exact ih (OvlClose.groupTwirl h (haar (Fin q × Fin q)) (π.comp (gateRep e)))

/-- The adjoint of an isometry is a contraction. -/
theorem posSemidef_one_sub_of_isometry {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    {J : Matrix m' m ℂ} (hJ : Jᴴ * J = 1) : (1 - (Jᴴ)ᴴ * Jᴴ).PosSemidef := by
  have hh : (1 - J * Jᴴ)ᴴ = 1 - J * Jᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hi : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have e : 1 - J * Jᴴ = (1 - J * Jᴴ)ᴴ * (1 - J * Jᴴ) := by
    rw [hh, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
  rw [conjTranspose_conjTranspose, e]
  exact posSemidef_conjTranspose_mul_self _

/-- **One mixed sector, in overlap.** A seed with `(1,1)` error `z`, then `B₁`, which brings every harmonic block with Bell
weights `max 4 z⁻¹ · α^|A|` within relative entropy `t`, then `B₂`, which contracts by `c`. The seed enters with overlap error
`4 p r z`, and the filtered state is within effect distance `√t + √(c min p r)/2` of its Haar average. -/
theorem ovlClose_of_filtered (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n) {p r : ℕ} (hpr : p + r ≤ k) {a : ℕ}
    (W : Fin a → Edge n) {z : ℝ} (hz : 0 < z) (hz1 : 8 * ((p : ℝ) * r) * z ≤ 1)
    (hW : ParErrLe (lawAvg (q := q) W) 1 1 z) (B₁ B₂ : List (Edge n)) {t c : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c)
    (hdecay : ∀ (P R : ℕ), P + R ≤ k → ∀ (β : Type) [Fintype β] [DecidableEq β]
      (σ : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ), σ ∈ Rqc.stateSet (PReg n q P R × β) →
      harmProj n q P R β * σ = σ → CapH n q (fun A => max 4 z⁻¹ * colourAlpha q k ^ A.card) P R β σ →
      Rqc.Drel (chanList P R β B₁ σ) (haarCE P R β (chanList P R β B₁ σ)) ≤ t)
    (hc : HsContr n q p r (fun _ : Unit => 1) (fun _ => B₂) c)
    {α : Type} [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p r × α)) :
    OvlClose (chanList p r α B₂ (chanList p r α B₁ (chanList p r α (List.ofFn W) ρ))) (haarCE p r α ρ)
      ((2 * √(4 * ((p : ℝ) * r) * z) + √(√t + √(c * (min p r : ℕ)) / 2)) ^ 2) := by
  classical
  obtain ⟨D, X', hX'psd, -, -, hovl, hfilt⟩ := exists_filtered_state hq hk hn hpr W hz hz1 hW B₁ B₂ ht hc0 hdecay hc hρ
  set ρW := chanList p r α (List.ofFn W) ρ with hρW
  set X := D.lift * ρW * D.liftᴴ with hX
  have hE : Rqc.IsCondExp (repHaar (D.rep n q)) := Rqc.isCondExp_groupTwirl _ _
  -- the circuit on the state after the seed and on the filtered state
  have h1 : OvlClose (repChan (D.rep n q) B₂ (repChan (D.rep n q) B₁ X))
      (repChan (D.rep n q) B₂ (repChan (D.rep n q) B₁ X')) (4 * ((p : ℝ) * r) * z) :=
    OvlClose.repChan _ B₂ (OvlClose.repChan _ B₁ hovl)
  -- the filtered state and its Haar average
  have htr : (repChan (D.rep n q) B₂ (repChan (D.rep n q) B₁ X')).trace = (repHaar (D.rep n q) X').trace := by
    rw [trace_repChan, trace_repChan, hE.trace]
  have h2 : OvlClose (repChan (D.rep n q) B₂ (repChan (D.rep n q) B₁ X')) (repHaar (D.rep n q) X')
      (√t + √(c * (min p r : ℕ)) / 2) := by
    refine OvlClose.of_effClose (posSemidef_repChan _ (posSemidef_repChan _ hX'psd)) (hE.posSemidef _ hX'psd) ?_
    intro M hM hM1
    have h := abs_effect_le_of_povm htr (fun M' hM' hs' => hfilt Bool M' hM' hs') hM hM1
    linarith only [h]
  -- the two Haar averages
  have h3 : OvlClose (repHaar (D.rep n q) X') (repHaar (D.rep n q) X) (4 * ((p : ℝ) * r) * z) :=
    (OvlClose.groupTwirl hovl (haar (Reg n q)) (D.rep n q)).symm
  have h4 := (h1.trans h2).trans h3
  rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h4
  -- back to the sector
  have e1 : D.lift * chanList p r α B₂ (chanList p r α B₁ ρW) * D.liftᴴ =
      repChan (D.rep n q) B₂ (repChan (D.rep n q) B₁ X) := by
    rw [chanList_eq_repChan, chanList_eq_repChan, conj_repChan D.rep_mul_lift, conj_repChan D.rep_mul_lift, ← hX]
  have e2 : D.lift * haarCE p r α ρ * D.liftᴴ = repHaar (D.rep n q) X := by
    rw [← haarCE_chanList p r α (List.ofFn W) ρ, ← hρW, D.lift_haarCE, ← hX]
  have back : ∀ Y : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ,
      D.liftᴴ * (D.lift * Y * D.liftᴴ) * (D.liftᴴ)ᴴ = Y := fun Y => by
    rw [conjTranspose_conjTranspose]
    calc D.liftᴴ * (D.lift * Y * D.liftᴴ) * D.lift = (D.liftᴴ * D.lift) * Y * (D.liftᴴ * D.lift) := by
          simp only [Matrix.mul_assoc]
      _ = Y := by rw [D.lift_isometry, Matrix.one_mul, Matrix.mul_one]
  have h5 := h4.conj (V := D.liftᴴ) (posSemidef_one_sub_of_isometry D.lift_isometry)
  rw [← e1, ← e2, back, back] at h5
  refine h5.mono (le_of_eq ?_)
  ring

/-! ## Both orders -/

/-- **Both orders from the forward one, in overlap.** If the window class is closed under reversal, `MiddleOvlAt` follows
from the forward overlap errors of every list `W x B y`, with `W` a seed of `(1,1)` error `z` and `B` in the class. -/
theorem middleOvlAt_of_forward {Pw : List (Edge n) → Prop} {η z : ℝ} (hrev : ∀ B, Pw B → Pw B.reverse)
    (h : ∀ (a : ℕ) (W : Fin a → Edge n), MErrLe (q := q) W z → ∀ x B y : List (Edge n), Pw B →
      AOvlLe (lawAvg (q := q) (List.ofFn W ++ (x ++ (B ++ y))).get) k η) :
    MiddleOvlAt n q k Pw η 1 z := by
  intro a b W T hW hT
  obtain ⟨x, B, y, hB, -, hl⟩ := hasWindowsL_succ.1 ((hasWindows_iff T 1 _).1 hT)
  constructor
  · have e : lawAvg (q := q) (cat W T) = lawAvg (List.ofFn W ++ (x ++ (B ++ y))).get := by
      refine lawAvg_eq_of_ofFn_eq ?_
      rw [List.ofFn_get, ← hl]
      exact List.ofFn_fin_append W T
    rw [e]
    exact h a W hW x B y hB
  · have hrevW : MErrLe (q := q) (rev W) z := by
      refine ⟨?_, ?_⟩
      · rw [← lawInvAvg_eq_lawAvg_rev]
        exact hW.2
      · have e : rev (rev W) = W := funext fun i => congrArg W (Fin.rev_rev i)
        rw [lawInvAvg_eq_lawAvg_rev, e]
        exact hW.1
    have e : lawInvAvg (q := q) (cat T W) =
        lawAvg (List.ofFn (rev W) ++ (y.reverse ++ (B.reverse ++ x.reverse))).get := by
      rw [lawInvAvg_eq_lawAvg_rev]
      refine lawAvg_eq_of_ofFn_eq ?_
      have h1 : ∀ {m : ℕ} (V : Fin m → Edge n), List.ofFn (rev V) = (List.ofFn V).reverse :=
        fun V => ofFn_comp_rev' V
      rw [List.ofFn_get, h1, h1, show List.ofFn (cat T W) = List.ofFn T ++ List.ofFn W from
        List.ofFn_fin_append T W, hl]
      simp only [List.reverse_append, List.append_assoc]
    rw [e]
    exact h a (rev W) hrevW _ _ _ (hrev B hB)

/-- One sector: the trace-distance error bounds the overlap error, for the law of a schedule. -/
theorem parOvlLe_lawAvg_of_parErrLe {a : ℕ} (S : Fin a → Edge n) {p p' : ℕ} {η : ℝ}
    (h : ParErrLe (lawAvg (q := q) S) p p' η) : ParOvlLe (lawAvg (q := q) S) p p' η := by
  intro α _ _ ρ hρ htr
  have hX := isAvgState_lawAvg S hρ
  have hY := isAvgState_haarCE hρ
  have ht : (chanList p p' α (List.ofFn S) ρ).trace = (haarCE p p' α ρ).trace := by
    rw [trace_chanList, (isCondExp_haarCE p p' α).trace]
  exact ⟨chanList p p' α (List.ofFn S) ρ, haarCE p p' α ρ, hX, hY,
    OvlClose.of_effClose hX.1 hY.1 (effClose_of_isAvgState h hρ htr hX hY ht)⟩

/-- The middle conclusion in trace distance `θ ≤ η` gives the one in overlap. -/
theorem middleOvlAt_of_middleWinAt {Pw : List (Edge n) → Prop} {θ η z : ℝ} {N : ℕ} (hθη : θ ≤ η)
    (h : MiddleWinAt n q k Pw θ N z) : MiddleOvlAt n q k Pw η N z := by
  intro a b W T hW hT
  obtain ⟨h1, h2⟩ := h a b W T hW hT
  rw [lawInvAvg_eq_lawAvg_rev] at h2 ⊢
  exact ⟨fun p p' hp => parOvlLe_lawAvg_of_parErrLe _ (parErrLe_mono (h1 p p' hp) hθη),
    fun p p' hp => parOvlLe_lawAvg_of_parErrLe _ (parErrLe_mono (h2 p p' hp) hθη)⟩

/-! ## The middle conclusion -/

/-- **The middle conclusion in overlap from the block decay**: with `θ = η/4`, the sweeps bring the filtered state within
`3θ/4` of its Haar average, and the seed error `z = η / (16 k²)` enters with overlap error `4 p r z ≤ η/16`. -/
theorem middleOvlAt_of_blockDecay (hq : 2 ≤ q) (hg : 1 ≤ g) {γ θ η : ℝ} (hγ : 0 < γ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hθ : θ = η / 4) {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hgap : PathGapGe q k γ) {t z : ℝ} (ht : t = θ ^ 2 / 16) (hz : z = η / (16 * (k : ℝ) ^ 2))
    {L No T₁ E : ℕ} (hS : SweepCount q k g t (max 4 z⁻¹) G L No T₁ E) :
    MiddleOvlAt n q k (Tiled (T₁ + E + mwN2 k g γ θ) (GraphSweep G g)) η 1 z := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  have hz0 : 0 < z := by rw [hz]; positivity
  refine middleOvlAt_of_forward
    (fun B hB => tiled_reverse (Pw := GraphSweep G g) (fun _ h => graphSweep_reverse h) hB) ?_
  intro a W hW x B y hB
  obtain ⟨B₁, B₂, rfl, hsecB, hdecay, hcontr⟩ := exists_split_sweeps hq hg hγ hk hn hconn hgap ht0.le
    (le_trans (by norm_num) (le_max_left _ _)) hS hB
  obtain ⟨b, W', hW', hlW'⟩ := exists_seed_append W hW x
  have hc0 : 0 ≤ sweepRate g γ ^ mwN2 k g γ θ := pow_nonneg (sweepRate_nonneg g γ) _
  have hsqt : √t = θ / 4 := by
    rw [ht, show θ ^ 2 / 16 = (θ / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have e : lawAvg (q := q) (List.ofFn W' ++ (B₁ ++ (B₂ ++ y))).get =
      lawAvg (List.ofFn W ++ (x ++ (B₁ ++ B₂ ++ y))).get := by
    refine lawAvg_eq_of_ofFn_eq ?_
    rw [List.ofFn_get, List.ofFn_get, hlW']
    simp only [List.append_assoc]
  rw [← e]
  intro p r hpr
  have hsqc := sqrt_sweepRate_pow_le hg hγ hk hθ0 hpr
  by_cases h0 : p = 0 ∨ r = 0
  · have h := parErrLe_ordinary_split (θ := θ) hq1 ht0.le hc0 hθ0.le h0 (fun h => hsecB (List.ofFn W') p r h0 h hpr)
      (fun h => hcontr y p r h hpr) (by rw [hsqt]; linarith only [hsqc, hθ0])
    exact parOvlLe_lawAvg_of_parErrLe _ (parErrLe_mono h (by linarith only [hθ, hη]))
  · have hr : 1 ≤ p + r := by omega
    have h4prz : 4 * ((p : ℝ) * r) * z ≤ η / 16 := by
      refine (mul_le_mul_of_nonneg_right (four_mul_le_sq_of_add_le hpr) hz0.le).trans_eq ?_
      rw [hz, ← div_div η 16 ((k : ℝ) ^ 2)]
      exact mul_div_cancel₀ _ (pow_ne_zero 2 hk0.ne')
    have hz1 : 8 * ((p : ℝ) * r) * z ≤ 1 := by linarith only [h4prz, hη2]
    have hsη : √η ^ 2 = η := Real.sq_sqrt hη.le
    have hs4 : (√η / 4) ^ 2 = η / 16 := by
      rw [div_pow, hsη, show (4 : ℝ) ^ 2 = 16 by norm_num]
    have hs2 : (√η / 2) ^ 2 = η / 4 := by
      rw [div_pow, hsη, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have h1 : √(4 * ((p : ℝ) * r) * z) ≤ √η / 4 :=
      Real.sqrt_le_iff.2 ⟨by positivity, h4prz.trans_eq hs4.symm⟩
    have h2 : √(√t + √(sweepRate g γ ^ mwN2 k g γ θ * (min p r : ℕ)) / 2) ≤ √η / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [hs2, hsqt]
      linarith only [hsqc, hθ, hη]
    refine parOvlLe_lawAvg_of_chan _ fun α _ _ ρ hρ => ?_
    rw [chanList_append, chanList_append]
    refine (ovlClose_of_filtered hq hk (by omega) hpr W' hz0 hz1 hW' B₁ (B₂ ++ y) ht0.le hc0 hdecay
      (hcontr y p r hr hpr) hρ).mono ?_
    have h3 : 2 * √(4 * ((p : ℝ) * r) * z) + √(√t + √(sweepRate g γ ^ mwN2 k g γ θ * (min p r : ℕ)) / 2) ≤ √η := by
      linarith only [h1, h2]
    exact (pow_le_pow_left₀ (by positivity) h3 2).trans_eq hsη

theorem middleSweepOverlap : MiddleSweepOverlap := by
  intro q g hq hg k n η G hk hn hη hη2 hconn
  obtain ⟨θ, hθ⟩ : ∃ v, v = η / 4 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ v, v = θ ^ 2 / 16 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by linarith only [hθ, hη]
  have hθ2 : θ ≤ 1 / 2 := by linarith only [hθ, hη2, hη]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  -- the seed error is larger than the one of `middleSweepSeed` at `θ`
  have hζ : 1 / 64 * θ ^ 2 / (k : ℝ) ^ 2 ≤ η / (16 * (k : ℝ) ^ 2) := by
    have h1 : 1 / 64 * θ ^ 2 ≤ η / 16 := by nlinarith only [hθ, hθ0, mul_nonneg hθ0.le (sub_nonneg.2 hθ2)]
    calc 1 / 64 * θ ^ 2 / (k : ℝ) ^ 2 ≤ η / 16 / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = η / (16 * (k : ℝ) ^ 2) := div_div _ _ _
  rw [← hθ]
  rcases exists_sweepCount hq hg hk hn hθ0 hθ2 hconn ht hζ with
    ⟨N, hN1, hN, h⟩ | ⟨γ, L, No, T₁, E, hγ, hgap, hS, hN⟩
  · exact ⟨N, hN1, hN, middleOvlAt_of_middleWinAt (by linarith only [hθ, hη]) (h _)⟩
  · have hE := hS.one_le
    exact ⟨T₁ + E + mwN2 k g γ θ, by omega, hN,
      middleOvlAt_of_blockDecay hq hg hγ hk hn hη hη2 hθ hconn hgap ht rfl hS⟩

end StrongKDesign

end
