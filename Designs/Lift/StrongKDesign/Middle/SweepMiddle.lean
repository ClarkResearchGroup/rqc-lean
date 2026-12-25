import StrongKDesign.Middle.MiddleWin
import StrongKDesign.Bridge2
import StrongKDesign.Hyp
import RqcLean.Channel.StrategyDuality
import RqcLean.Channel.TesterPerturb
import RqcLean.Channel.LinkAvg
import RqcLean.Channel.Index
import RqcLean.Channel.CoStrategyConj
import StrongKDesign.Mono
import RqcLean.Channel.Link
import StrongKDesign.Defs
import RqcLean.Channel.EffectFactor
import RqcLean.Channel.TesterRealize
import StrongKDesign.LargeQAdaptive
import RqcLean.Channel.TesterRepresent
import StrongKDesign.ArbProof
import StrongKDesign.Middle.CellCoherence
import StrongKDesign.Middle.PathGapPos
import StrongKDesign.Middle.SweepQSector
import StrongKDesign.MiddleArbRoute
import StrongKDesign.Middle.ArbOrdinary
import StrongKDesign.Middle.PathFactor
import StrongKDesign.Middle.ArbRoute

/-!
# Tilings of a gate list by consecutive windows

`Tiled N Pw B` (`StrongKDesign/SweepStatement.lean`) says that `B` is the concatenation of `N` lists of the class `Pw`.
A block of `N` consecutive sweeps is one window of the class `Tiled N Pw`. The lemmas here are used for strong
`k`-designs from consecutive sweeps of a connected graph (`StrongKDesign/SweepSharp/`).

## Main results

* `tiled_iff`, `tiled_const_iff`, `tiled_split`, `tiled_reverse`, `Tiled.mono`: tilings of a gate list;
* `hasWindowsL_of_tiled`, `hasWindowsL_one_tiled`: tiles as windows, and a tiled block as one window;
* `K2Windows.tiled`: the `k = 2` input for windows with gaps gives the one for consecutive windows;
* `MiddleWinAt.anti`: a middle bound for a class of windows holds for every subclass;
* `winList_eq`, `graphSweep_reverse`: the list of consecutive windows, and the reverse of a graph sweep.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ : ℝ} {Pw : List (Edge n) → Prop}

/-! ## Tilings -/

theorem tiled_iff {N : ℕ} {B : List (Edge n)} :
    Tiled N Pw B ↔ ∃ L : List (List (Edge n)), L.length = N ∧ (∀ b ∈ L, Pw b) ∧ B = L.flatten := by
  constructor
  · rintro ⟨Bw, hB, rfl⟩
    refine ⟨List.ofFn Bw, List.length_ofFn, fun b hb => ?_, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    exact hB i
  · rintro ⟨L, rfl, hL, rfl⟩
    exact ⟨L.get, fun i => hL _ (List.get_mem L i), by rw [List.ofFn_get]⟩

theorem tiled_reverse (hrev : ∀ B, Pw B → Pw B.reverse) {N : ℕ} {B : List (Edge n)} (h : Tiled N Pw B) :
    Tiled N Pw B.reverse := by
  obtain ⟨L, rfl, hL, rfl⟩ := tiled_iff.1 h
  refine tiled_iff.2 ⟨(L.map List.reverse).reverse, by simp, fun b hb => ?_, List.reverse_flatten⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hb)
  exact hrev _ (hL c hc)

theorem Tiled.mono {Pw' : List (Edge n) → Prop} {N : ℕ} {B : List (Edge n)} (h : Tiled N Pw B)
    (hP : ∀ B, Pw B → Pw' B) : Tiled N Pw' B := by
  obtain ⟨Bw, hB, rfl⟩ := h
  exact ⟨Bw, fun i => hP _ (hB i), rfl⟩

/-- Tiles that are all equal to `B₀`. -/
theorem tiled_const_iff {N : ℕ} {B₀ B : List (Edge n)} :
    Tiled N (fun C => C = B₀) B ↔ B = (List.replicate N B₀).flatten := by
  rw [tiled_iff]
  constructor
  · rintro ⟨L, hl, hL, rfl⟩
    rw [List.eq_replicate_iff.2 ⟨hl, hL⟩]
  · rintro rfl
    exact ⟨_, List.length_replicate, fun b hb => List.eq_of_mem_replicate hb, rfl⟩

theorem tiled_split {a b : ℕ} {B : List (Edge n)} (h : Tiled (a + b) Pw B) :
    ∃ B₁ B₂, B = B₁ ++ B₂ ∧ Tiled a Pw B₁ ∧ Tiled b Pw B₂ := by
  obtain ⟨L, hl, hL, rfl⟩ := tiled_iff.1 h
  refine ⟨(L.take a).flatten, (L.drop a).flatten, by rw [← List.flatten_append, List.take_append_drop],
    tiled_iff.2 ⟨_, by rw [List.length_take]; omega, fun b hb => hL b (List.mem_of_mem_take hb), rfl⟩,
    tiled_iff.2 ⟨_, by rw [List.length_drop]; omega, fun b hb => hL b (List.mem_of_mem_drop hb), rfl⟩⟩

/-- `N` tiles are `N` windows. -/
theorem hasWindowsL_of_tiled {N : ℕ} {B : List (Edge n)} (h : Tiled N Pw B) : HasWindowsL B N Pw := by
  obtain ⟨Bw, hB, rfl⟩ := h
  exact ⟨fun _ => [], Bw, hB, by simp⟩

/-- A tiled block inside a list is one window of the class `Tiled N Pw`. -/
theorem hasWindowsL_one_tiled {N : ℕ} {l : List (Edge n)} :
    HasWindowsL l 1 (Tiled N Pw) ↔ ∃ x B y, Tiled N Pw B ∧ l = x ++ (B ++ y) := by
  refine hasWindowsL_succ.trans ⟨?_, ?_⟩
  · rintro ⟨x, B, y, hB, -, h⟩
    exact ⟨x, B, y, hB, h⟩
  · rintro ⟨x, B, y, hB, h⟩
    exact ⟨x, B, y, hB, hasWindowsL_zero _ _, h⟩

/-- The `k = 2` input for windows with gaps gives the one for consecutive windows. -/
theorem K2Windows.tiled {R₂ : ℝ → ℝ} (h : K2Windows n q Pw R₂) : K2Tiled n q Pw R₂ :=
  fun ε' h0 h1 R M S hS hR => h ε' h0 h1 R M S ((hasWindows_iff S R Pw).2 (hasWindowsL_of_tiled hS)) hR

/-- A middle bound for a class of windows holds for every subclass. -/
theorem MiddleWinAt.anti {Pw' : List (Edge n) → Prop} {N : ℕ} {η : ℝ} (h : MiddleWinAt n q k Pw θ N η)
    (hP : ∀ B, Pw' B → Pw B) : MiddleWinAt n q k Pw' θ N η :=
  fun a b W T hW hT => h a b W T hW (hasWindows_mono hT hP)

theorem winList_eq (Bs : ℕ → List (Edge n)) (N : ℕ) :
    winList Bs N = (List.ofFn fun i : Fin N => Bs i).flatten := by
  induction N with
  | zero => simp [winList]
  | succ N ih =>
    rw [winList, ih, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp

theorem graphSweep_reverse {G : SimpleGraph (Fin n)} {B : List (Edge n)} (h : GraphSweep G g B) :
    GraphSweep G g B.reverse :=
  ⟨h.1.reverse, fun e he => h.2 e (List.mem_reverse.1 he)⟩

end StrongKDesign

end
