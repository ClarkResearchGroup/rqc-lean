import StrongKDesign.ArbProof
import StrongKDesign.ArbStatement
import StrongKDesign.Operational.Strong
import StrongKDesign.RandomSchedule.TwoQuery
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.Interval
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Hyp

/-!
# Strong `k`-designs on arbitrary architectures: proofs

The part of `Designs/Lift/StrongKDesign/ArbProof.lean` that the main line does not use.

Proofs of `ArbBlocksK` and `ArbWindowsK` (`Misc/Designs/StrongKDesign/ArbStatement.lean`) with the hypothesis
`OneSidedSandwich`; `Misc/Designs/StrongKDesign/NoOS.lean` discharges it and proves the Statement Props (`arbBlocksK`,
`arbWindowsK`). The per-block form is `interval_gSweep` (`Misc/Designs/StrongKDesign/Interval.lean`) for blocks given as gate
lists, with the extra gates before and after the blocks absorbed by monotonicity (`sErrLe_cat_sandwich`). For the
window form, the windows of the schedule are dealt out in order: the first `s_L = ⌈R₂ ε_L⌉₊` windows (with the gates
before and between them) form `L₀`, the next `N θ` windows form `M₁`, and so on (`exists_blocks`); the gates after the
last block fire afterwards.

## Main definitions

* `listSeg l`: a gate list as a segment.

## Main results

* `exists_blocks`: the cut into blocks with prescribed window counts.
* `arb_blocks`, `arbBlocksK_ofOS`: the per-block form.
* `arbWindowsK_ofOS`: the window form.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Cutting a schedule into blocks -/

/-- The window count of the first `j` blocks of the interval layout, with `s_L` windows per `L` block (even index)
and `s_M` per `M` block (odd index). -/
theorem blockCount_succ (sL sM j : ℕ) :
    (j + 1 + 1) / 2 * sL + (j + 1) / 2 * sM =
      ((j + 1) / 2 * sL + j / 2 * sM) + (if j % 2 = 0 then sL else sM) := by
  split_ifs with hj
  · rw [show (j + 1 + 1) / 2 = (j + 1) / 2 + 1 by omega, show (j + 1) / 2 = j / 2 by omega]; ring
  · rw [show (j + 1 + 1) / 2 = (j + 1) / 2 by omega, show (j + 1) / 2 = j / 2 + 1 by omega]; ring

/-- A gate list with `⌈j/2⌉ s_L + ⌊j/2⌋ s_M` windows is `B 0 ++ ⋯ ++ B (j − 1) ++ rest`, where `B i` has `s_L`
windows for even `i` and `s_M` windows for odd `i`. -/
theorem exists_blocks (P : List (Edge n) → Prop) (sL sM : ℕ) :
    ∀ (j : ℕ) (l : List (Edge n)), HasWindowsL l ((j + 1) / 2 * sL + j / 2 * sM) P →
      ∃ (B : ℕ → List (Edge n)) (rest : List (Edge n)),
        l = (List.ofFn fun i : Fin j => B i).flatten ++ rest ∧
          ∀ i, i < j → HasWindowsL (B i) (if i % 2 = 0 then sL else sM) P := by
  intro j
  induction j with
  | zero =>
    intro l _
    exact ⟨fun _ => [], l, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro l h
    rw [blockCount_succ] at h
    obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := hasWindowsL_split _ _ l h
    obtain ⟨B, rest, rfl, hB⟩ := ih l₁ h₁
    refine ⟨fun i => if i < j then B i else rest ++ l₂, [], ?_, fun i hi => ?_⟩
    · rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    · by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        exact hB i hij
      · have : i = j := by omega
        subst this
        simp only [lt_self_iff_false, ↓reduceIte]
        exact hasWindowsL_prepend _ h₂

/-! ## The per-block theorem -/

/-- A gate list as a segment. -/
def listSeg (l : List (Edge n)) : Seg n := ⟨l.length, l.get⟩

theorem ofFn_listSeg (l : List (Edge n)) : List.ofFn (listSeg l).2 = l := List.ofFn_get l

theorem ofFn_run_listSeg (B : ℕ → List (Edge n)) (j : ℕ) :
    List.ofFn (run (fun i => listSeg (B i)) 0 j).2 = (List.ofFn fun i : Fin j => B i).flatten := by
  induction j with
  | zero => simp [run, Seg.nil]
  | succ j ih =>
    rw [run, ofFn_seg_cat, ih, ofFn_listSeg, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp

/-- TEX Theorem 9 in interval form, per-block inputs (the proof of `ArbBlocksK`). -/
theorem arb_blocks {k g : ℕ} {κ ε : ℝ} {N : ℝ → ℕ} {η : ℝ → ℝ} (B : ℕ → List (Edge n)) (X Y : List (Edge n))
    {M : ℕ} (S : Fin M → Edge n)
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hg : 1 ≤ g) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich n q j) (hMid : MiddleGSweep n q k g N η)
    (hL : ∀ i, i < k - 1 → SErrLe (lawAvg (q := q) (B (2 * i)).get) 2 (kEpsTwo κ ε k) ∧
      MErrLe (q := q) (B (2 * i)).get (η (kTheta κ ε k)))
    (hM : ∀ i, i < k - 2 → HasWindows (B (2 * i + 1)).get (N (kTheta κ ε k)) (IsGSweep g))
    (hS : List.ofFn S = X ++ (List.ofFn fun i : Fin (2 * k - 3) => B i).flatten ++ Y) :
    SErrLe (lawAvg (q := q) S) k ε := by
  have hκ0 : κ ≠ 0 := by intro h; rw [h] at hκ; norm_num at hκ
  rw [kEpsTwo_eq hκ0, kTheta_eq hκ0] at hL
  rw [kTheta_eq hκ0] at hM
  have hrun : SErrLe (lawAvg (q := q) (run (fun i => listSeg (B i)) 0 (2 * k - 3)).2) k ε :=
    interval_gSweep (by omega) hn hq hg hκ hε0 hε1 hMid _ hOS (fun i hi => (hL i (by omega)).1)
      (fun i hi => (hL i (by omega)).2) (fun i hi => hM i (by omega))
  have hsplit : (⟨M, S⟩ : Seg n) = ((listSeg X).cat (run (fun i => listSeg (B i)) 0 (2 * k - 3))).cat (listSeg Y) := by
    rw [seg_eq_iff, ofFn_seg_cat, ofFn_seg_cat, ofFn_listSeg, ofFn_listSeg, ofFn_run_listSeg]
    exact hS
  show SErrLe (lawAvg (q := q) (⟨M, S⟩ : Seg n).2) k ε
  rw [hsplit]
  exact sErrLe_cat_sandwich _ _ _ hrun

/-- `ArbBlocksK` with the hypothesis `OneSidedSandwich` (discharged in `arbBlocksK`, `StrongKDesign/NoOS.lean`). -/
theorem arbBlocksK_ofOS (n q k g : ℕ) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ) (B : ℕ → List (Edge n))
    (X Y : List (Edge n)) (M : ℕ) (S : Fin M → Edge n)
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hg : 1 ≤ g) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich n q j) (hMid : MiddleGSweep n q k g N η)
    (hL : ∀ i, i < k - 1 → SErrLe (lawAvg (q := q) (B (2 * i)).get) 2 (kEpsTwo κ ε k) ∧
      MErrLe (q := q) (B (2 * i)).get (η (kTheta κ ε k)))
    (hM : ∀ i, i < k - 2 → HasWindows (B (2 * i + 1)).get (N (kTheta κ ε k)) (IsGSweep g))
    (hS : List.ofFn S = X ++ (List.ofFn fun i : Fin (2 * k - 3) => B i).flatten ++ Y) :
    SErrLe (lawAvg (q := q) S) k ε :=
  arb_blocks B X Y S hn hq hg hk hκ hε0 hε1 hOS hMid hL hM hS

/-! ## The window form -/

/-- The block count: with `s_L = ⌈x⌉₊` (`x ≥ 0`) and `k ≥ 3`,
`(k − 1) s_L + (k − 2) s_M ≤ (k − 1)(x + 1) + (k − 2) s_M`. -/
theorem blocks_count_le_ceil {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : 0 ≤ x) (sM : ℕ) :
    (((k - 1) * ⌈x⌉₊ + (k - 2) * sM : ℕ) : ℝ) ≤ ((k : ℝ) - 1) * (x + 1) + ((k : ℝ) - 2) * sM := by
  have hc : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have h1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h2 : (((k - 2 : ℕ) : ℝ)) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by rw [← h1]; positivity
  push_cast [h1, h2]
  nlinarith only [hc, hk1]

/-- `ArbWindowsK` with the hypothesis `OneSidedSandwich` (discharged in `arbWindowsK`, `StrongKDesign/NoOS.lean`). -/
theorem arbWindowsK_ofOS (n q k g : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (κ ε : ℝ) (N : ℝ → ℕ)
    (η : ℝ → ℝ) (R M : ℕ) (S : Fin M → Edge n)
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hg : 1 ≤ g) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich n q j) (hMid : MiddleGSweep n q k g N η)
    (hK2 : K2Windows n q P R₂) (hPg : ∀ B, P B → IsGSweep g B)
    (hη : 0 < η (kTheta κ ε k)) (hR₂ : 0 ≤ R₂ (kEpsL κ ε k η)) (hS : HasWindows S R P)
    (hR : ((k : ℝ) - 1) * (R₂ (kEpsL κ ε k η) + 1) + ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ R) :
    SErrLe (lawAvg (q := q) S) k ε := by
  obtain ⟨hE0, hE1⟩ := kEpsL_mem hκ hε0 hε1 hη
  set sL := ⌈R₂ (kEpsL κ ε k η)⌉₊
  set sM := N (kTheta κ ε k)
  have hcount : (k - 1) * sL + (k - 2) * sM ≤ R := by
    have := (blocks_count_le_ceil hk hR₂ sM).trans hR
    exact_mod_cast this
  have hc : (2 * k - 3 + 1) / 2 * sL + (2 * k - 3) / 2 * sM = (k - 1) * sL + (k - 2) * sM := by
    rw [show (2 * k - 3 + 1) / 2 = k - 1 by omega, show (2 * k - 3) / 2 = k - 2 by omega]
  have hS' : HasWindowsL (List.ofFn S) (((k - 1) * sL + (k - 2) * sM) + (R - ((k - 1) * sL + (k - 2) * sM))) P := by
    rw [Nat.add_sub_cancel' hcount]; exact hS
  obtain ⟨l₁, l₂, hl, h₁, -⟩ := hasWindowsL_split _ _ _ hS'
  rw [← hc] at h₁
  obtain ⟨B, rest, rfl, hB⟩ := exists_blocks P sL sM (2 * k - 3) l₁ h₁
  refine arb_blocks B [] (rest ++ l₂) S hn hq hg hk hκ hε0 hε1 hOS hMid (fun i hi => ?_) (fun i hi => ?_) ?_
  · have hw := hB (2 * i) (by omega)
    simp only [show 2 * i % 2 = 0 by omega, ↓reduceIte] at hw
    have h2 := (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe (B (2 * i)).get 2 _).1
      (hK2 _ hE0 hE1 _ _ (B (2 * i)).get ((hasWindows_get_iff _ _ _).2 hw) (Nat.le_ceil _))
    exact ⟨sErrLe_mono h2 (min_le_left _ _), mErrLe_mono (mErrLe_of_sErrLe_two h2) (min_le_right _ _)⟩
  · have hw := hB (2 * i + 1) (by omega)
    simp only [show (2 * i + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte] at hw
    exact (hasWindows_get_iff _ _ _).2 (hasWindowsL_mono hw hPg)
  · rw [hl]; simp only [List.nil_append, List.append_assoc]

end StrongKDesign
