import Designs.Graphs.MinCuts
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Circuit
import Misc.Designs.Sharpenings.AnticoncentrationGeneral.LooseMinCut
import Misc.Designs.Sharpenings.AnticoncentrationGeneral.Statement

/-!
# Random edges of a graph with large cuts: from the label chain to circuits

`anticoncentrationRelativeMinCut_of` derives `ApproxDesign.AnticoncentrationRelativeMinCut` from
`CollisionRelativeMinCut`. The proof is that of `anticoncentrationRelativeRandomEdges_of`, with the real number
`E' = E/c ≥ 1` in place of `E`: a gate on a random edge touches a given site with probability at least `1/E'`.
-/

noncomputable section

namespace BlockEquilibration.Collision

open StrongDesign StrongKDesign RandomEdges

variable {n q : ℕ}

/-- The label-chain theorem, with the gates of the first block and the averaged gates in one list, for any
law `w` of the random edge and any real number `E`. -/
theorem abs_mean_kernel_le_law {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {C E : ℝ} {s : ℕ}
    (S : List (Edge n))
    (h : ∀ a b : Config n, parity a = parity b →
      |(∑ γ : Fin s → Edge n, schedWeight w γ * schedKernel (q : ℝ)
          (((List.ofFn γ).map fun e => (⟨e.1.1, e.1.2, e.2⟩ : Gate n)) ++ gateList S) a b) /
          sectorWeight (q : ℝ) b - 1| ≤
        C * Real.exp (-(s / (C * E))) * (schedKernel (q : ℝ) (gateList S) (fun _ => true) (fun _ => true) /
          sectorWeight (q : ℝ) (fun _ : Fin n => true) - 1))
    (a b : Config n) (hab : parity a = parity b) :
    |(iidSchedule w h0 h1 s).mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) a b) /
        sectorWeight (q : ℝ) b - 1| ≤
      C * Real.exp (-(s / (C * E))) * relDev (q : ℝ) (gateList S) plus plus := by
  have e1 : (iidSchedule w h0 h1 s).mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) a b) =
      (iidSchedule w h0 h1 s).mean fun G₁ => schedKernel (q : ℝ) (G₁.map toGate ++ gateList S) a b := by
    have e2 : ∀ G₁ : List (Edge n), gateList (S ++ G₁) = G₁.reverse.map toGate ++ gateList S := fun G₁ => by
      simp only [gateList, List.map_append, List.reverse_append, List.map_reverse]
    simp only [e2]
    exact mean_iid_reverse h0 h1 s fun G₁ => schedKernel (q : ℝ) (G₁.map toGate ++ gateList S) a b
  rw [e1]
  exact h a b hab

/-- **The three blocks of gates**, for any law `w` of the random edge that gives every cut weight at least `1/E`. The
proof is that of `RandomEdges.relativeDesign_of_lengths`. -/
theorem relativeDesign_of_lengths_real (hn : 2 ≤ n) (hq : 2 ≤ q) {w : Edge n → ℝ} {E : ℝ} (hE : 1 ≤ E)
    (hcut : IsCutBoundE w (1 / E)) {C A M ε : ℝ} (hC : 1 ≤ C) (hA : ((q : ℝ) - 1) / 2 * A = twirlConst q - 1)
    (hM : 0 ≤ M) (hε : 0 < ε) (x : Reg n q) (T s j : ℕ)
    (h : ∀ (t : ℕ) (R : List (Gate n)), C * E ≤ t → ∀ a b : Config n, parity a = parity b →
      |(∑ γ : Fin t → Edge n, schedWeight w γ * schedKernel (q : ℝ)
          (((List.ofFn γ).map fun e => (⟨e.1.1, e.1.2, e.2⟩ : Gate n)) ++ R) a b) /
          sectorWeight (q : ℝ) b - 1| ≤
        C * Real.exp (-(t / (C * E))) * (schedKernel (q : ℝ) R (fun _ => true) (fun _ => true) /
          sectorWeight (q : ℝ) (fun _ : Fin n => true) - 1))
    (hcoll : ApproxDesign.meanCollision (ApproxDesign.randomEdgeLaw q w T) x ≤
      (1 + M) * (2 / ((q : ℝ) ^ n + 1)))
    (hs : C * E * (1 + C + Real.posLog (M / ε)) ≤ s) (hj : 2 * E * (A + Real.posLog (M / ε)) ≤ j) :
    ApproxDesign.IsRelativeDesign (ApproxDesign.randomEdgeLaw q w (T + (s + j))) 2 ε := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (1 : ℝ) < q := by linarith only [hq2]
  have h0 : ∀ e, 0 ≤ w e := hcut.1
  have h1 : ∑ e, w e = 1 := hcut.2.1
  have hC0 : 0 < C := by linarith only [hC]
  have hCE : 0 < C * E := mul_pos hC0 (by linarith only [hE])
  have hL : 0 ≤ Real.posLog (M / ε) := Real.posLog_nonneg
  -- the deviations of the first block are nonnegative
  have hd : ∀ S : List (Edge n), 0 ≤ relDev (q : ℝ) (gateList S) (plus : Config n) plus := by
    intro S
    have h2 := (abs_nonneg _).trans (h ⌈C * E⌉₊ (gateList S) (Nat.le_ceil _) plus plus rfl)
    refine le_of_mul_le_mul_left ?_ (mul_pos hC0 (Real.exp_pos (-((⌈C * E⌉₊ : ℝ) / (C * E)))))
    rw [mul_zero]
    exact h2
  -- the rates
  set r : ℝ := Real.exp (-Real.posLog (M / ε))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hL)
  have hrM : r * M ≤ ε := exp_neg_posLog_mul_le hM hε
  have hδ₀ : 0 ≤ ((q : ℝ) - 1) / 2 := by linarith only [hq2]
  have hs' : C * E ≤ s := by
    refine le_trans ?_ hs
    exact le_mul_of_one_le_right hCE.le (by linarith only [hC0, hL])
  have hθ : C * Real.exp (-(s / (C * E))) ≤ r := middle_rate hC hE hs
  have hθ0 : 0 ≤ C * Real.exp (-((s : ℝ) / (C * E))) := mul_nonneg hC0.le (Real.exp_pos _).le
  have hδ : (twirlConst q - 1) * (1 - 1 / E / 2) ^ j ≤ r * (((q : ℝ) - 1) / 2) := by
    rw [← hA]
    exact last_rate hE hδ₀ hj
  have hl := two_le_twirlConst hq
  have h1E : 1 / E ≤ 1 := (div_le_one (by linarith only [hE])).2 hE
  have h1E0 : 0 ≤ 1 / E := div_nonneg zero_le_one (by linarith only [hE])
  have hδ1 : 0 ≤ (twirlConst q - 1) * (1 - 1 / E / 2) ^ j :=
    mul_nonneg (by linarith only [hl]) (pow_nonneg (by linarith only [h1E]) j)
  -- the last block
  have hY : ∀ S : List (Edge n), (iidSchedule w h0 h1 j).mean
      (fun G₀ => twirlConst q ^ (untouched S ∩ untouched G₀).card) ≤
        (1 + (twirlConst q - 1) * (1 - 1 / E / 2) ^ j) ^ (untouched S).card := by
    intro S
    have h2 := mean_pow_untouched_iid_le h0 h1 h1E0 h1E (by linarith only [hl] : 0 ≤ twirlConst q - 1)
      (hcut.le_site hn) j (untouched S)
    rw [add_sub_cancel] at h2
    exact h2
  -- the weight of the first block
  set W : List (Edge n) → ℝ := fun S => (((q : ℝ) + 1) / 2) ^ (untouched S).card *
    (1 + relDev (q : ℝ) (gateList S) plus plus)
  have hWmean : (iidSchedule w h0 h1 T).mean W ≤ 1 + M := by
    have hh : (0 : ℝ) < 2 / ((q : ℝ) ^ n + 1) :=
      div_pos two_pos (add_pos (pow_pos (by linarith only [hq2]) n) one_pos)
    refine le_of_mul_le_mul_right ?_ hh
    have h2 := meanCollision_randomEdgeLaw hq h0 T x
    rw [h2] at hcoll
    exact hcoll
  have hweight : ∀ S : List (Edge n),
      (1 + (twirlConst q - 1) * (1 - 1 / E / 2) ^ j) ^ (untouched S).card *
        (1 + C * Real.exp (-((s : ℝ) / (C * E))) * relDev (q : ℝ) (gateList S) plus plus) ≤
      1 + r * (W S - 1) := by
    intro S
    have h2 := weight_le hr0 hr1 hδ1 hδ₀ hδ (hd S) hθ0 hθ (untouched S).card
    have e : 1 + ((q : ℝ) - 1) / 2 = ((q : ℝ) + 1) / 2 := by ring
    rw [e] at h2
    exact h2
  have hK : ∀ (S : List (Edge n)) (a b : Config n), parity a = parity b →
      |(iidSchedule w h0 h1 s).mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) a b) /
          sectorWeight (q : ℝ) b - 1| ≤
        C * Real.exp (-((s : ℝ) / (C * E))) * relDev (q : ℝ) (gateList S) plus plus :=
    fun S => abs_mean_kernel_le_law h0 h1 S (h s (gateList S) hs')
  have hη : ∀ S : List (Edge n),
      0 ≤ C * Real.exp (-((s : ℝ) / (C * E))) * relDev (q : ℝ) (gateList S) plus plus :=
    fun S => mul_nonneg hθ0 (hd S)
  have hWM : (iidSchedule w h0 h1 T).mean W - 1 ≤ M := by linarith only [hWmean]
  have hrW : r * ((iidSchedule w h0 h1 T).mean W - 1) ≤ ε :=
    (mul_le_mul_of_nonneg_left hWM hr0).trans hrM
  -- the upper bound
  have hup : (iidSchedule w h0 h1 (T + (s + j))).MomentLe q (1 + ε) := by
    refine momentLe_of_untouched (by omega) hq _ fun a b hab => ?_
    have hw := (sectorWeight_pos hq' b).le
    rw [mean_iid_add h0 h1 T (s + j)]
    have h2 : ∀ S : List (Edge n), (iidSchedule w h0 h1 (s + j)).mean (fun B =>
          twirlConst q ^ (untouched (S ++ B)).card * schedKernel (q : ℝ) (gateList (S ++ B)) a b) ≤
        sectorWeight (q : ℝ) b * (1 - r) + sectorWeight (q : ℝ) b * r * W S := by
      intro S
      rw [mean_iid_add h0 h1 s j]
      refine (upper_block hq _ _ S (hη S) (hK S) (hY S) hab).trans ?_
      refine (mul_le_mul_of_nonneg_left (hweight S) hw).trans_eq ?_
      ring
    refine ((iidSchedule w h0 h1 T).mean_mono h2).trans ?_
    rw [mean_affine (iidSchedule w h0 h1 T) (sectorWeight (q : ℝ) b * (1 - r)) (sectorWeight (q : ℝ) b * r) W]
    have h3 := mul_le_mul_of_nonneg_left hrW hw
    have e : sectorWeight (q : ℝ) b * (1 - r) + sectorWeight (q : ℝ) b * r *
          (iidSchedule w h0 h1 T).mean W =
        sectorWeight (q : ℝ) b + sectorWeight (q : ℝ) b *
          (r * ((iidSchedule w h0 h1 T).mean W - 1)) := by ring
    rw [e]
    linarith only [h3]
  -- the lower bound
  have hlo : (iidSchedule w h0 h1 (T + (s + j))).MomentGe q (1 - ε) := by
    refine momentGe_of_untouched (by omega) hq _ fun a b hab => ?_
    have hw := (sectorWeight_pos hq' b).le
    rw [mean_iid_add h0 h1 T (s + j)]
    have h2 : ∀ S : List (Edge n), sectorWeight (q : ℝ) b * (1 + r) + -(sectorWeight (q : ℝ) b * r) * W S ≤
        (iidSchedule w h0 h1 (s + j)).mean (fun B =>
          (2 - twirlConst q ^ (untouched (S ++ B)).card) * schedKernel (q : ℝ) (gateList (S ++ B)) a b) := by
      intro S
      rw [mean_iid_add h0 h1 s j]
      refine le_trans ?_ (lower_block hq _ _ S (hη S) (hK S) (hY S) hab)
      have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_left (hweight S) 2) hw
      refine le_trans (le_of_eq ?_) h3
      ring
    refine le_trans ?_ ((iidSchedule w h0 h1 T).mean_mono h2)
    rw [mean_affine (iidSchedule w h0 h1 T) (sectorWeight (q : ℝ) b * (1 + r))
      (-(sectorWeight (q : ℝ) b * r)) W]
    have h3 := mul_le_mul_of_nonneg_left hrW hw
    have e : sectorWeight (q : ℝ) b * (1 + r) + -(sectorWeight (q : ℝ) b * r) *
          (iidSchedule w h0 h1 T).mean W =
        sectorWeight (q : ℝ) b - sectorWeight (q : ℝ) b *
          (r * ((iidSchedule w h0 h1 T).mean W - 1)) := by ring
    rw [e]
    linarith only [h3]
  have hrel := (moment_iff_weakRelLe (by omega) _ ε).1 ⟨hlo, hup⟩
  rw [randLaw_iidSchedule] at hrel
  exact (isRelativeDesign_randomEdgeLaw_iff (by omega) h0 h1 (T + (s + j)) 2 ε).2 hrel

/-- **From the label chain to circuits**, random edges of a graph with large cuts. -/
theorem anticoncentrationRelativeMinCut_of (h : CollisionRelativeMinCut) :
    ApproxDesign.AnticoncentrationRelativeMinCut := by
  intro q hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨C, hC, hmain⟩ := h (q : ℝ) hq2
  have hδ₀ : 0 < ((q : ℝ) - 1) / 2 := by linarith only [hq2]
  have hl := two_le_twirlConst hq
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ((q : ℝ) - 1) / 2 * A = twirlConst q - 1 :=
    ⟨(twirlConst q - 1) / (((q : ℝ) - 1) / 2), div_nonneg (by linarith only [hl]) hδ₀.le,
      mul_div_cancel₀ _ hδ₀.ne'⟩
  have hB : 0 < 2 * C * (1 + C) + 4 * A + 5 := by
    have h1 : 0 ≤ 2 * C * (1 + C) := mul_nonneg (by linarith only [hC]) (by linarith only [hC])
    linarith only [h1, hA0]
  refine ⟨2 * C * (1 + C) + 4 * A + 5, hB, ?_⟩
  intro n G _ c x T T' M ε hn hG hcut hM hε hcoll hT
  have hc1 : 1 ≤ c := (IsMinCut.bounds hG hcut).1
  have hc : G.IsEdgeConnected c := hcut.1
  have hE : (1 : ℝ) ≤ (reE G : ℝ) / c := one_le_edges_div_cut hn G hG hc1 hc
  have hcutE : IsCutBoundE (reW G) (1 / ((reE G : ℝ) / c)) := by
    rw [one_div_div]
    exact isCutBoundE_reW hn hG hc
  have hL : 0 ≤ Real.posLog (M / ε) := Real.posLog_nonneg
  have hpos : 0 ≤ (2 * C * (1 + C) + 4 * A + 5) * ((reE G : ℝ) / c) * (1 + Real.posLog (M / ε)) :=
    mul_nonneg (mul_nonneg hB.le (by linarith only [hE])) (by linarith only [hL])
  have hTT : T ≤ T' := by
    have h1 : (T : ℝ) ≤ T' := by linarith only [hT, hpos]
    exact_mod_cast h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hTT
  obtain ⟨s, j, rfl, hs, hj⟩ := exists_split k
  have hs' : ((s + j : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hs
  have hj' : ((s + j : ℕ) : ℝ) ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast hj
  have hk : (2 * C * (1 + C) + 4 * A + 5) * ((reE G : ℝ) / c) * (1 + Real.posLog (M / ε)) ≤ ((s + j : ℕ) : ℝ) := by
    rw [Nat.cast_add T (s + j)] at hT
    linarith only [hT]
  obtain ⟨h1, h2⟩ := lengths hA0 hC hE hL hk hs' hj'
  exact relativeDesign_of_lengths_real hn hq hE hcutE hC hA hM hε x T s j
    (fun t R ht a b hab => hmain n t c G R hn hG hc1 hc ht a b hab) hcoll h1 h2

end BlockEquilibration.Collision

end
