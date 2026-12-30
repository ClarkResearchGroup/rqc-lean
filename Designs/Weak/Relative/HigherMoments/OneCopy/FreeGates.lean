import Designs.Model.Windows
import Designs.Operational.Strong
import Designs.TwoCopies.VoterReduction.Coins
import Designs.Weak.Relative.HigherMoments.OneCopy.ConnectedWindows
import Designs.Weak.Relative.HigherMoments.OneCopy.Criterion

/-!
# The criterion with arbitrary gates between the windows

The criterion for windows (`OneCopy/Criterion.lean`) for circuits that contain sufficiently many windows of a class `W`
and otherwise arbitrary gates: before the first window, between the windows and after the last one.

## Main results

* **`isRelativeDesign_of_windowLaw_free`**: let `W` satisfy `WindowLaw`, and let small weights also decay if every
  window has arbitrary gates before and after it. Then a circuit `E₀ B₁ E₁ ⋯ B_T E_T` with windows `Bᵢ` in `W`,
  arbitrary gate lists `Eᵢ` and `T ≥ C (k + log n + log (1/ε))` is a weak `k`-design with relative error `ε`.
* **`isRelativeDesign_of_hasWindows`**: the same for a schedule `S` with `HasWindows S T W`, as in `RelKDesign`.
* **`exists_isRelativeDesign_of_makesGroups`**: if all windows of the class connect all sites and partitions are
  measured by the number of blocks minus one, then the decay of small weights is automatic
  (`exists_fineDecay_of_isWindow`), and the only assumption on the class is that one window without other gates makes
  groups.

**Proof idea.** The first window of every step makes the groups. All later gates of the step are read by the averages
over blocks alone. A window with other gates around it still connects all sites, so small weights decay as before. In
the reversed second half of the circuit the gates between two windows stand behind the other window, so every step
begins with a window there too (`exists_reverse_pairs`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-! ## Lists of gates with windows -/

/-- A list with `R` windows of type `P` consists of arbitrary gates `E₀` followed by `R` pairs of a window and the gates
behind it. -/
theorem exists_pairs_of_hasWindowsL {n : ℕ} {P : List (Edge n) → Prop} : ∀ (R : ℕ) (l : List (Edge n)),
    HasWindowsL l R P → ∃ (E₀ : List (Edge n)) (Ps : List (List (Edge n) × List (Edge n))), (∀ p ∈ Ps, P p.1) ∧
      Ps.length = R ∧ l = E₀ ++ (Ps.map fun p => p.1 ++ p.2).flatten := by
  intro R
  induction R with
  | zero => exact fun l _ => ⟨l, [], fun p hp => absurd hp List.not_mem_nil, rfl, (List.append_nil l).symm⟩
  | succ R ih =>
    intro l h
    obtain ⟨x, B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 h
    obtain ⟨E, Ps, h1, h2, rfl⟩ := ih y hy
    refine ⟨x, (B, E) :: Ps, fun p hp => ?_, by rw [List.length_cons, h2], ?_⟩
    · rcases List.mem_cons.1 hp with h | h
      · rw [h]
        exact hB
      · exact h1 p h
    · rw [List.map_cons, List.flatten_cons, List.append_assoc]

/-- A gate list that connects all of at least two sites touches every site. -/
theorem exists_gate_at_of_isWindow {n : ℕ} (hn : 2 ≤ n) {B : List (Edge n)} (hB : IsWindow B) (x : Fin n) :
    ∃ e ∈ B, e.1.1 = x ∨ e.1.2 = x := by
  have hx : ¬ Absorbed ({x} : Finset (Fin n)) := by
    rintro (h | h)
    · exact Finset.singleton_ne_empty x h
    · have h1 := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
      omega
  obtain ⟨e, he, h | h⟩ := Coins.exists_conflict_of_isWindow hB hx
  · exact ⟨e, he, Or.inl (Finset.mem_singleton.1 h.1)⟩
  · exact ⟨e, he, Or.inr (Finset.mem_singleton.1 h.2)⟩

/-- A window with other gates before and after it still connects all sites. -/
theorem isWindow_append_append {n : ℕ} {B : List (Edge n)} (hB : IsWindow B) (E E' : List (Edge n)) :
    IsWindow (E ++ (B ++ E')) := by
  refine SimpleGraph.Connected.mono (SimpleGraph.fromEdgeSet_mono ?_) hB
  rintro z ⟨e, he, rfl⟩
  exact ⟨e, List.mem_append_right _ (List.mem_append_left _ he), rfl⟩

/-! ## The criterion -/

/-- If small weights decay for windows with arbitrary gates before and after them, then the class of all gate lists is
admissible between the windows. -/
theorem WindowLaw.padded_free {n q : ℕ} {W : List (Edge n) → Prop} {f : List (Finset (Fin n)) → ℝ} {a₀ K ζ v c : ℝ}
    {s₀ : ℕ} (hW : WindowLaw q W f a₀ K ζ v c s₀) (hdecay : ∀ Ws : List (List (Edge n)),
      (∀ M ∈ Ws, ∃ E B E' : List (Edge n), W B ∧ M = E ++ (B ++ E')) → FineDecay q f a₀ K ζ Ws) :
    PaddedWindowLaw q (fun _ => True) W f a₀ K ζ v c s₀ where
  nil_pad := trivial
  reverse_pad _ _ := trivial
  reverse := hW.reverse
  touches := hW.touches
  makesGroups := hW.makesGroups
  fineDecay Ws hWs := hdecay Ws fun M hM => by
    obtain ⟨E, B, E', -, hB, -, h⟩ := hWs M hM
    exact ⟨E, B, E', hB, h⟩

/-- **The criterion with arbitrary gates between the windows.** Let `W` be a class of windows with `WindowLaw`, and
let small weights decay exponentially in the number of windows also if every window has arbitrary gates before and
after it. The circuit consists of arbitrary gates `E₀` followed by `T` pairs of a window of the class `W` and
arbitrary gates. If `T ≥ C (k + log n + log (1/ε))`, it is a weak `k`-design with relative error `ε`. `C` depends on
`q` and on the constants of the law, but not on the gates between the windows. -/
theorem isRelativeDesign_of_windowLaw_free {q : ℕ} (hq : 2 ≤ q) {a₀ K ζ v c : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1)
    (hK : 1 ≤ K) (hζ : 0 ≤ ζ) (hζ1 : ζ < 1) (hv : 0 < v) (hva : v ≤ a₀) (hc : 0 < c) (s₀ : ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ {n k : ℕ} {W : List (Edge n) → Prop} {f : List (Finset (Fin n)) → ℝ} {E₀ : List (Edge n)}
      {Ps : List (List (Edge n) × List (Edge n))} {ε : ℝ}, 2 ≤ n → 1 ≤ k → IsSize f →
      WindowLaw q W f a₀ K ζ v c s₀ → (∀ Ws : List (List (Edge n)),
        (∀ M ∈ Ws, ∃ E B E' : List (Edge n), W B ∧ M = E ++ (B ++ E')) → FineDecay q f a₀ K ζ Ws) →
      (∀ p ∈ Ps, W p.1) → 0 < ε → ε ≤ 1 → C * (k + Real.log n + Real.log (1 / ε)) ≤ Ps.length →
      IsRelativeDesign (circuitLaw q (E₀ ++ (Ps.map fun p => p.1 ++ p.2).flatten).get) k ε := by
  obtain ⟨C, hC, h⟩ := isRelativeDesign_of_paddedLaw hq ha₀ ha₁ hK hζ hζ1 hv hva hc s₀
  exact ⟨C, hC, fun {n k W f E₀ Ps ε} hn hk hf hW hdecay hPs hε hε1 hlen =>
    h hn hk hf (hW.padded_free hdecay) (fun p hp => ⟨hPs p hp, trivial⟩) hε hε1 hlen⟩

/-- **The criterion for a schedule that contains enough windows.** As `isRelativeDesign_of_windowLaw_free`, for a
schedule `S` that contains `T ≥ C (k + log n + log (1/ε))` disjoint windows of the class `W`. All other gates are
arbitrary. -/
theorem isRelativeDesign_of_hasWindows {q : ℕ} (hq : 2 ≤ q) {a₀ K ζ v c : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1)
    (hK : 1 ≤ K) (hζ : 0 ≤ ζ) (hζ1 : ζ < 1) (hv : 0 < v) (hva : v ≤ a₀) (hc : 0 < c) (s₀ : ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ {n k L T : ℕ} {W : List (Edge n) → Prop} {f : List (Finset (Fin n)) → ℝ} {S : Fin L → Edge n} {ε : ℝ}, 2 ≤ n →
      1 ≤ k → IsSize f → WindowLaw q W f a₀ K ζ v c s₀ → (∀ Ws : List (List (Edge n)),
        (∀ M ∈ Ws, ∃ E B E' : List (Edge n), W B ∧ M = E ++ (B ++ E')) → FineDecay q f a₀ K ζ Ws) →
      HasWindows S T W → 0 < ε → ε ≤ 1 → C * (k + Real.log n + Real.log (1 / ε)) ≤ T →
      IsRelativeDesign (circuitLaw q S) k ε := by
  obtain ⟨C, hC, h⟩ := isRelativeDesign_of_windowLaw_free hq ha₀ ha₁ hK hζ hζ1 hv hva hc s₀
  refine ⟨C, hC, fun {n k L T W f S ε} hn hk hf hW hdecay hS hε hε1 hlen => ?_⟩
  obtain ⟨E₀, Ps, hPs, hPl, e⟩ := exists_pairs_of_hasWindowsL T _ ((hasWindows_iff S T W).1 hS)
  rw [← ApproxDesign.circuitLaw_get_ofFn S, e]
  exact h hn hk hf hW hdecay hPs hε hε1 (by rw [hPl]; exact hlen)

/-- **The criterion for windows that connect all sites.** There is `a₀ > 0` with the following property. Let `W` be a
class of windows that contains with every window the reversed window. Let every window connect all sites, and let one
window make groups for every threshold `s ≥ s₀`, where a group costs `c log (1 + s)` before the window and a block
costs `v` before and `a₀` after it. Then every schedule with `T ≥ C (k + log n + log (1/ε))` disjoint windows of this
class and otherwise arbitrary gates is a weak `k`-design with relative error `ε`. `C` depends on `q`, `v`, `c` and
`s₀` only. -/
theorem exists_isRelativeDesign_of_makesGroups {q : ℕ} (hq : 2 ≤ q) : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧
    ∀ {v c : ℝ} (s₀ : ℕ), 0 < v → v ≤ a₀ → 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ {n k L T : ℕ} {W : List (Edge n) → Prop}
      {S : Fin L → Edge n} {ε : ℝ}, 2 ≤ n → 1 ≤ k → (∀ B, W B → W B.reverse) → (∀ B, W B → IsWindow B) →
      (∀ B, W B → ∀ s : ℕ, s₀ ≤ s → MakesGroups q extraBlocks s (c * Real.log (1 + s)) v a₀ B) →
      HasWindows S T W → 0 < ε → ε ≤ 1 → C * (k + Real.log n + Real.log (1 / ε)) ≤ T →
      IsRelativeDesign (circuitLaw q S) k ε := by
  obtain ⟨a₀, K, ζ, ha₀, ha₁, hK, hζ, hζ1, hdecay⟩ := exists_fineDecay_of_isWindow
  refine ⟨a₀, ha₀, ha₁, fun {v c} s₀ hv hva hc => ?_⟩
  obtain ⟨C, hC, h⟩ := isRelativeDesign_of_hasWindows hq ha₀ ha₁ hK hζ hζ1 hv hva hc s₀
  refine ⟨C, hC, fun {n k L T W S ε} hn hk hrev hcon hgroups hS hε hε1 hlen => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hW : WindowLaw q W extraBlocks a₀ K ζ v c s₀ :=
    { reverse := hrev
      touches := fun B hB => exists_gate_at_of_isWindow hn (hcon B hB)
      makesGroups := hgroups
      fineDecay := fun Ws hWs => hdecay hq hn1 fun B hB => hcon B (hWs B hB) }
  refine h hn hk (isSize_extraBlocks hn1) hW (fun Ws hWs => hdecay hq hn1 fun M hM => ?_) hS hε hε1 hlen
  obtain ⟨E, B, E', hB, rfl⟩ := hWs M hM
  exact isWindow_append_append (hcon B hB) E E'

end StrongKDesign

end
