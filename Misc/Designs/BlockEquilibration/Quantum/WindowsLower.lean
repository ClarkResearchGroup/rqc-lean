import Designs.Graphs.Staircase
import Designs.Model.Windows
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Misc.Designs.BlockEquilibration.BrickworkLower.Layer
import Misc.Designs.BlockEquilibration.Quantum.BrickworkLower
import Misc.Designs.BlockEquilibration.WindowsLowerStatement

/-!
# The number of connected windows for a weak 2-design cannot be lowered: proof

Proof of `Misc/Designs/BlockEquilibration/WindowsLowerStatement.lean`. The schedule `zigzag n R` has the brickwork
layers `R, R-1 | R-1, R-2 | ... | 1, 0 | 0` in firing order, so it has `R` windows. The channel of a layer on two copies
is a projection, so a layer that is applied twice in a row counts once, and the channel of `zigzag n R` on two copies is
that of `R + 1` layers of brickwork (`schedKernel_zigzag`). The lower bound `BrickworkDepthLower` for the depth of
brickwork applies.

## Main results

* `hasWindowsL_zigzag`, `schedKernel_zigzag`: the windows and the kernel of the schedule.
* `relativeDesignWindowsLowerAll : RelativeDesignWindowsLowerAll`.
* `relativeDesignWindowsLower : RelativeDesignWindowsLower`.
-/

open private brickwork_covers from Misc.Designs.BlockEquilibration.Quantum.BrickworkLower

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign

variable {n : ℕ}

/-! ## The schedule -/

/-- A gate as an edge. -/
private def ofGate (g : Gate n) : Edge n := ⟨(g.fst, g.snd), g.ne⟩

/-- A brickwork layer as a list of edges. -/
private def edgeLayer (n par : ℕ) : List (Edge n) := (BlockEquilibration.brickLayer n par).map ofGate

/-- The brickwork layers `R, R-1 | R-1, R-2 | ... | 1, 0 | 0`, in firing order. -/
def zigzag (n : ℕ) : ℕ → List (Edge n)
  | 0 => edgeLayer n 0
  | R + 1 => (edgeLayer n (R + 1) ++ edgeLayer n R) ++ zigzag n R

private theorem map_toGate_edgeLayer (par : ℕ) :
    (edgeLayer n par).map toGate = BlockEquilibration.brickLayer n par := by
  rw [edgeLayer, List.map_map]
  exact List.map_id _

/-- Two consecutive layers connect all sites. -/
private theorem isWindow_layers (hn : 2 ≤ n) (R : ℕ) : IsWindow (edgeLayer n (R + 1) ++ edgeLayer n R) := by
  refine SimpleGraph.Connected.mono (SimpleGraph.fromEdgeSet_mono ?_) (stair_isWindow hn)
  rintro z ⟨e, he, rfl⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
  have hi := i.2
  have key : ∀ par, i.1 % 2 = par % 2 → ∃ e' ∈ edgeLayer n par, edgeSym (stairGate n i) = edgeSym e' := by
    intro par hp
    obtain ⟨g, hg, h1, h2⟩ := brickLayer_exists (n := n) (par := par) (i := i.1) (by omega) hp
    refine ⟨ofGate g, List.mem_map.2 ⟨g, hg, rfl⟩, ?_⟩
    have e1 : (stairGate n i).1.1 = g.fst := Fin.ext h1.symm
    have e2 : (stairGate n i).1.2 = g.snd := Fin.ext h2.symm
    unfold edgeSym
    rw [e1, e2]
    rfl
  rcases (by omega : i.1 % 2 = (R + 1) % 2 ∨ i.1 % 2 = R % 2) with h | h
  · obtain ⟨e', he', h'⟩ := key _ h
    exact ⟨e', List.mem_append_left _ he', h'⟩
  · obtain ⟨e', he', h'⟩ := key _ h
    exact ⟨e', List.mem_append_right _ he', h'⟩

/-- `zigzag n R` has `R` disjoint windows. -/
theorem hasWindowsL_zigzag (hn : 2 ≤ n) : ∀ R : ℕ, HasWindowsL (zigzag n R) R IsWindow
  | 0 => hasWindowsL_zero _ _
  | R + 1 => hasWindowsL_succ.2 ⟨[], _, _, isWindow_layers hn R, hasWindowsL_zigzag hn R, rfl⟩

/-! ## The kernel -/

private theorem toGateList_zigzag_succ (R : ℕ) :
    toGateList (zigzag n (R + 1)).get =
      toGateList (zigzag n R).get ++
        ((BlockEquilibration.brickLayer n R).reverse ++ (BlockEquilibration.brickLayer n (R + 1)).reverse) := by
  rw [toGateList_get, toGateList_get, zigzag, List.map_append, List.map_append, List.reverse_append,
    List.reverse_append, map_toGate_edgeLayer, map_toGate_edgeLayer]

/-- **A layer that is applied twice counts once**: on two copies, `zigzag n R` acts as `R + 1` layers of brickwork. -/
theorem schedKernel_zigzag {q : ℝ} (hq : 1 < q) (R : ℕ) :
    schedKernel q (toGateList (zigzag n R).get) = schedKernel q (BlockEquilibration.brickwork n (R + 1)) := by
  induction R with
  | zero =>
    have h : BlockEquilibration.brickwork n (0 + 1) = BlockEquilibration.brickLayer n 0 := by
      simp [BlockEquilibration.brickwork]
    rw [toGateList_get, zigzag, map_toGate_edgeLayer, schedKernel_brickLayer_reverse hq, h]
  | succ R ih =>
    rw [toGateList_zigzag_succ, wc_schedKernel_append, wc_schedKernel_append, ih, schedKernel_brickLayer_reverse hq,
      schedKernel_brickLayer_reverse hq, brickwork_succ (R + 1), wc_schedKernel_append, brickwork_succ R,
      wc_schedKernel_append, ← mul_assoc, mul_assoc (schedKernel q (BlockEquilibration.brickwork n R)),
      schedKernel_brickLayer_mul_self hq]

private theorem mem_zigzag {e : Edge n} (he : e ∈ edgeLayer n 0) : ∀ R, e ∈ zigzag n R
  | 0 => he
  | R + 1 => List.mem_append_right _ (mem_zigzag he R)

private theorem zigzag_covers (hev : Even n) (R : ℕ) (k : Fin n) :
    ∃ e ∈ toGateList (zigzag n R).get, k = e.fst ∨ k = e.snd := by
  obtain ⟨g, hg, h⟩ := brickwork_covers hev le_rfl k
  have hg' : g ∈ BlockEquilibration.brickLayer n 0 := by simpa [BlockEquilibration.brickwork] using hg
  refine ⟨g, ?_, h⟩
  rw [toGateList_get, List.mem_reverse, List.mem_map]
  exact ⟨ofGate g, mem_zigzag (List.mem_map.2 ⟨g, hg', rfl⟩) R, rfl⟩

/-- If `zigzag n R` is a weak 2-design, then so are `R + 1` layers of brickwork. -/
private theorem momentBetween_brickwork {q R : ℕ} {ε : ℝ} (hev : Even n) (hq : 2 ≤ q)
    (h : ApproxDesign.IsRelativeDesign (ApproxDesign.circuitLaw q (zigzag n R).get) 2 ε) :
    MomentBetween (q := q) (BlockEquilibration.brickwork n (R + 1)) (1 - ε) (1 + ε) := by
  have h1 := (momentBetween_iff_weakRelLe (q := q) (by omega) (zigzag n R).get ε).2
    ((isRelativeDesign_circuitLaw_iff (q := q) (by omega) (zigzag n R).get 2 ε).1 h)
  intro X _ _ ρ hρ
  have h2 := h1 X ρ hρ
  rw [circuitMoment_eq hq (zigzag_covers hev R), schedKernel_zigzag (by exact_mod_cast hq)] at h2
  rwa [circuitMoment_eq hq (brickwork_covers hev (Nat.le_add_left 1 R))]

/-! ## The number of windows -/

/-- For `n ≥ 4` the angle `π/n` is between `0` and `0.7875`, and `cos(π/n) ≥ 1 - 4.97/n² ≥ 0.68`. -/
private theorem angle_bounds (hn : 4 ≤ n) :
    0 < Real.pi / n ∧ Real.pi / n * n ≤ 3.15 ∧ 1 - 4.97 / (n : ℝ) ^ 2 ≤ Real.cos (Real.pi / n) ∧
      0.68 ≤ Real.cos (Real.pi / n) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have h1 : Real.pi / n * n = Real.pi := div_mul_cancel₀ _ hn0.ne'
  have hsq : Real.pi ^ 2 ≤ 9.94 := by nlinarith only [hpi, hpi2]
  have h2 : 1 - 4.97 / (n : ℝ) ^ 2 ≤ Real.cos (Real.pi / n) := by
    refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
    have h3 : (Real.pi / n) ^ 2 / 2 ≤ 4.97 / (n : ℝ) ^ 2 := by
      rw [div_pow, div_div, mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right (by linarith only [hsq]) (by positivity)
    linarith only [h3]
  refine ⟨by positivity, by rw [h1]; linarith only [hpi2], h2, le_trans ?_ h2⟩
  have h4 : 4.97 / (n : ℝ) ^ 2 ≤ 4.97 / 4 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hn4 2)
  linarith only [h4]

/-- The amplitude in `BrickworkDepthLower` is at least `n/10`. -/
private theorem amplitude_ge {q : ℕ} {ε : ℝ} (hn : 4 ≤ n) (hq : 2 ≤ q) (hε : 0 < ε) :
    (n : ℝ) / (10 * ε) ≤ 4 * ((q : ℝ) ^ 2 - 1) * (Real.cos (Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 /
      (((q : ℝ) ^ 2 + 1) * n * ε) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨h0, h1, -, h3⟩ := angle_bounds hn
  have hs : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi h0
    (div_lt_self Real.pi_pos (by linarith only [hn4]))
  have hcot : 0.21 * (n : ℝ) ≤ Real.cos (Real.pi / n) / Real.sin (Real.pi / n) := by
    rw [le_div_iff₀ hs]
    have h4 := mul_le_mul_of_nonneg_left (Real.sin_le h0.le) (by positivity : 0 ≤ 0.21 * (n : ℝ))
    linarith only [h1, h3, h4]
  have hcot2 : (0.21 * (n : ℝ)) ^ 2 ≤ (Real.cos (Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcot 2
  have hq4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (q : ℝ) ^ 2 + 1 ≤ 5 / 3 * ((q : ℝ) ^ 2 - 1) := by linarith only [hq4]
  have h6 : 0 ≤ (q : ℝ) ^ 2 - 1 := by linarith only [hq4]
  calc (n : ℝ) * (((q : ℝ) ^ 2 + 1) * n * ε) = ((q : ℝ) ^ 2 + 1) * ((n : ℝ) ^ 2 * ε) := by ring
    _ ≤ 5 / 3 * ((q : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 * ε) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ ≤ 4 * ((q : ℝ) ^ 2 - 1) * (0.21 * (n : ℝ)) ^ 2 * (10 * ε) := by
        have h7 : 0 ≤ ((q : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 * ε) := mul_nonneg h6 (by positivity)
        have h8 : 4 * ((q : ℝ) ^ 2 - 1) * (0.21 * (n : ℝ)) ^ 2 * (10 * ε) =
          1.764 * (((q : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 * ε)) := by ring
        rw [h8]
        linarith only [h7]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcot2 (by linarith only [h6])) (by positivity)

private theorem one_lt_rate {q : ℕ} (hq : 2 ≤ q) : 5 / 4 ≤ ((q : ℝ) ^ 2 + 1) / (2 * q) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hq2]

/-- **The lower bound for every `ε > 0`.** -/
theorem relativeDesignWindowsLowerAll : RelativeDesignWindowsLowerAll := by
  intro n q R ε hev hn hq hε hR
  refine ⟨_, (zigzag n R).get, (hasWindows_get_iff _ _ _).2 (hasWindowsL_zigzag (by omega) R), fun h => ?_⟩
  have h1 := brickworkDepthLower n q (R + 1) ε hev hn hq (Nat.le_add_left 1 R) hε (momentBetween_brickwork hev hq h)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨-, -, -, hc⟩ := angle_bounds hn
  have hc0 : 0 < Real.cos (Real.pi / n) := lt_of_lt_of_le (by norm_num) hc
  have hrate : 1 / wallRate n 1 q = ((q : ℝ) ^ 2 + 1) / (2 * q * Real.cos (Real.pi / n)) := by
    rw [wallRate, beta, Nat.cast_one, one_mul]
    field_simp
  have hlog : 0 < Real.log (((q : ℝ) ^ 2 + 1) / (2 * q * Real.cos (Real.pi / n))) := by
    refine Real.log_pos (lt_of_lt_of_le (by linarith only [one_lt_rate hq] : 1 < ((q : ℝ) ^ 2 + 1) / (2 * q)) ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))
  have h2 := Real.log_le_log (by positivity) (amplitude_ge hn hq hε)
  rw [hrate] at h1
  have h3 := (div_le_div_of_nonneg_right h2 hlog.le).trans h1
  push_cast at h3
  linarith only [h3, hR]

/-- **The coefficient `1/log ((q² + 1)/(2q))` cannot be lowered.** -/
theorem relativeDesignWindowsLower : RelativeDesignWindowsLower := by
  intro n q R ε hev hn hq hε hR
  have hε0 : 0 < ε := (Real.exp_pos _).trans_le hε
  refine relativeDesignWindowsLowerAll n q R ε hev hn hq hε0 ?_
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨-, -, hc1, hc⟩ := angle_bounds hn
  have hc0 : 0 < Real.cos (Real.pi / n) := lt_of_lt_of_le (by norm_num) hc
  have hrate := one_lt_rate hq
  have hr0 : 0 < ((q : ℝ) ^ 2 + 1) / (2 * q) := by positivity
  -- the two rates
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = -Real.log (Real.cos (Real.pi / n)) := ⟨_, rfl⟩
  have hsum : Real.log (((q : ℝ) ^ 2 + 1) / (2 * q * Real.cos (Real.pi / n))) = l + d := by
    rw [← div_div, Real.log_div hr0.ne' hc0.ne', hl, hd]
    ring
  have hl5 : 1 / 5 ≤ l := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr0
    have h2 : (((q : ℝ) ^ 2 + 1) / (2 * q))⁻¹ ≤ 4 / 5 :=
      (inv_anti₀ (by norm_num) hrate).trans_eq (by norm_num)
    rw [hl]
    linarith only [h1, h2]
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact neg_nonneg.2 (Real.log_nonpos hc0.le (Real.cos_le_one _))
  have hdn : d * (n : ℝ) ^ 2 ≤ 7.31 := by
    have h1 := Real.one_sub_inv_le_log_of_pos hc0
    have h2 : d * Real.cos (Real.pi / n) ≤ 1 - Real.cos (Real.pi / n) := by
      have h3 := mul_le_mul_of_nonneg_right h1 hc0.le
      rw [sub_mul, one_mul, inv_mul_cancel₀ hc0.ne'] at h3
      rw [hd]
      linarith only [h3]
    have h4 : d * 0.68 ≤ 4.97 / (n : ℝ) ^ 2 := by
      linarith only [h2, mul_le_mul_of_nonneg_left hc hd0, hc1]
    rw [le_div_iff₀ (by positivity)] at h4
    linarith only [h4]
  -- the logarithms
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.log (n / ε) := ⟨_, rfl⟩
  have hlogn : Real.log n ≤ (n : ℝ) ^ 2 / 8 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n / 2)
    rw [Real.log_div hn0.ne' two_ne_zero] at h1
    have h2 := Real.log_two_lt_d9
    nlinarith only [h1, h2, hn4]
  have hZn : Z ≤ 9 / 8 * (n : ℝ) ^ 2 := by
    have h1 := (Real.le_log_iff_exp_le hε0).2 hε
    rw [hZ, Real.log_div hn0.ne' hε0.ne']
    linarith only [h1, hlogn]
  have hZ10 : Real.log (n / (10 * ε)) = Z - Real.log 10 := by
    rw [hZ, mul_comm, ← div_div, Real.log_div (by positivity) (by norm_num)]
  have h10 : Real.log 10 ≤ 2.4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (2.7 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 12
    have h2 : Real.exp 1 ^ 12 = Real.exp 2.4 ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    refine le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (Real.exp_pos _).le (le_trans ?_ (h2 ▸ h1))
    norm_num
  rw [hsum, hZ10, lt_div_iff₀ (by linarith only [hl5, hd0])]
  rw [← hl, ← hZ] at hR
  have hl0 : 0 < l := by linarith only [hl5]
  -- `Z d ≤ 8.23`, so `(Z / l) d ≤ 41.15`
  have hZ0 : 0 ≤ Z / l := by
    linarith only [hR, (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hZd : Z * d ≤ 8.23 := by
    have h1 := mul_le_mul_of_nonneg_right hZn hd0
    linarith only [h1, hdn]
  have hZd' : Z / l * d ≤ 41.15 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl0]
    linarith only [hZd, hl5]
  have h1 : ((R : ℝ) + 1) * (l + d) ≤ (Z / l - 219) * (l + d) :=
    mul_le_mul_of_nonneg_right (by linarith only [hR]) (by linarith only [hl0, hd0])
  have h2 : Z / l * l = Z := div_mul_cancel₀ _ hl0.ne'
  have h3 : (Z / l - 219) * (l + d) = Z / l * l + Z / l * d - 219 * l - 219 * d := by ring
  rw [h3, h2] at h1
  linarith only [h1, hZd', h10, hl5, hd0]

end StrongDesign
