import Designs.TwoCopies.ConnectedBlocks.EquilibrationStatement
import Designs.Model.TwoQueries.WindowStatement

/-!
# Bridge to `BlockEquilibration`: windows

A schedule `S : Fin L → Edge n` of `StrongDesign` corresponds to the gate list `toGateList S` of
`BlockEquilibration`, the gates of `S` in reversed order (the head of a `BlockEquilibration` list is the
leftmost factor of the circuit, while `S 0` fires first).

## Main results

* `blocks_prefix`: in `W₀ ++ (B₁ ++ W₁) ++ ⋯ ++ (B_R ++ W_R)` the blocks `B_k` start at increasing positions
  `w k` with `w k + |B k| ≤ w l` for `k < l`;
* `hasDisjointWindows_of_hasWindows`: for `n ≥ 2`, `HasWindows S R IsWindow` gives `R` disjoint windows of
  `toGateList S`;
* `le_windowNumber_of_hasWindows`: hence `R ≤ windowNumber (toGateList S)`.
-/

namespace StrongDesign

open BlockEquilibration (Gate HasDisjointWindows windowNumber)

variable {n : ℕ}

/-- An edge of `StrongDesign` as a gate of `BlockEquilibration`. -/
def toGate (e : Edge n) : Gate n := ⟨e.1.1, e.1.2, e.2⟩

/-- The gate list of `BlockEquilibration` of a schedule: its gates in reversed order. -/
def toGateList {L : ℕ} (S : Fin L → Edge n) : List (Gate n) := (List.ofFn fun k => toGate (S k)).reverse

theorem length_toGateList {L : ℕ} (S : Fin L → Edge n) : (toGateList S).length = L := by
  simp [toGateList]

theorem getElem_toGateList {L : ℕ} (S : Fin L → Edge n) (j : ℕ) (hj : j < (toGateList S).length) :
    (toGateList S)[j] = toGate (S ⟨L - 1 - j, by rw [length_toGateList] at hj; omega⟩) := by
  simp [toGateList, List.getElem_reverse]

/-- The blocks of `W₀ ++ (B₁ ++ W₁) ++ ⋯ ++ (B_R ++ W_R)` sit at increasing positions. -/
theorem blocks_prefix {α : Type*} : ∀ (R : ℕ) (W : Fin (R + 1) → List α) (B : Fin R → List α),
    ∃ w : Fin R → ℕ,
      (∀ k, B k <+: (W 0 ++ (List.ofFn fun k => B k ++ W k.succ).flatten).drop (w k)) ∧
      ∀ k l : Fin R, k < l → w k + (B k).length ≤ w l
  | 0, _, _ => ⟨Fin.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | R + 1, W, B => by
    obtain ⟨w', hw', hord'⟩ := blocks_prefix R (fun k => W k.succ) (fun k => B k.succ)
    set T' := W (Fin.succ 0) ++ (List.ofFn fun k : Fin R => B k.succ ++ W k.succ.succ).flatten with hT'
    have hT : W 0 ++ (List.ofFn fun k : Fin (R + 1) => B k ++ W k.succ).flatten = (W 0 ++ B 0) ++ T' := by
      rw [List.ofFn_succ, List.flatten_cons, hT']
      simp
    refine ⟨Fin.cases (W 0).length fun j => (W 0).length + (B 0).length + w' j, ?_, ?_⟩
    · intro k
      rw [hT]
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [Fin.cases_zero, List.append_assoc]
        rw [List.drop_left]
        exact List.prefix_append _ _
      · simp only [Fin.cases_succ]
        have := hw' j
        rw [show (W 0).length + (B 0).length + w' j = (W 0 ++ B 0).length + w' j by simp,
          ← List.drop_drop, List.drop_left]
        exact this
    · intro k l hkl
      induction k using Fin.cases with
      | zero =>
        induction l using Fin.cases with
        | zero => exact absurd hkl (lt_irrefl _)
        | succ j => simp
      | succ i =>
        induction l using Fin.cases with
        | zero => exact absurd hkl (Fin.not_lt_zero _)
        | succ j =>
          simp only [Fin.cases_succ]
          have := hord' i j (Fin.succ_lt_succ_iff.mp hkl)
          omega

/-- A gate list with a connected graph on `n ≥ 2` sites is not empty. -/
theorem ne_nil_of_isWindow (hn : 2 ≤ n) {B : List (Edge n)} (hB : IsWindow B) : B ≠ [] := by
  rintro rfl
  have hbot : gateGraph ([] : List (Edge n)) = ⊥ := by
    ext x y; simp [gateGraph]
  have h := hB.preconnected (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
  rw [hbot, SimpleGraph.reachable_bot] at h
  simp [Fin.ext_iff] at h

/-- `R` windows of `S` give `R` disjoint windows of the reversed gate list. -/
theorem hasDisjointWindows_of_hasWindows (hn : 2 ≤ n) {L R : ℕ} {S : Fin L → Edge n}
    (h : HasWindows S R IsWindow) : HasDisjointWindows (toGateList S) R := by
  obtain ⟨W, Bw, hB, hS⟩ := h
  obtain ⟨w, hpre, hord⟩ := blocks_prefix R W Bw
  rw [← hS] at hpre
  have hlen : ∀ k, w k + (Bw k).length ≤ L := by
    intro k
    have := (hpre k).length_le
    simp only [List.length_drop, List.length_ofFn] at this
    have h0 : (Bw k).length ≠ 0 := by simpa using ne_nil_of_isWindow hn (hB k)
    omega
  have hpos : ∀ k, 0 < (Bw k).length := fun k => List.length_pos_iff.mpr (ne_nil_of_isWindow hn (hB k))
  refine ⟨fun k => (L - (w k + (Bw k).length), L - 1 - w k), fun k => ?_, ?_⟩
  · have hk := hlen k
    have hk' := hpos k
    show _ ≤ _ ∧ _ < _ ∧ _
    dsimp only
    refine ⟨by omega, by rw [length_toGateList]; omega, ?_⟩
    refine (hB k).mono (SimpleGraph.fromEdgeSet_mono ?_)
    rintro z ⟨e, he, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
    refine ⟨toGate (Bw k)[t], ?_, rfl⟩
    -- the position of `(Bw k)[t]` in `S` is `w k + t`
    have hSt : S ⟨w k + t, by omega⟩ = (Bw k)[t] := by
      have h1 := (hpre k).getElem (by simpa using ht)
      simp only [List.getElem_drop, List.getElem_ofFn] at h1
      exact h1.symm
    rw [List.mem_iff_getElem]
    refine ⟨(L - 1 - (w k + t)) - (L - (w k + (Bw k).length)), ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, length_toGateList]
      omega
    · rw [List.getElem_take, List.getElem_drop, getElem_toGateList, ← hSt]
      congr 2
      ext
      simp only
      omega
  · intro k l hkl
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Icc] at hx hx'
    have hk := hlen k
    have hl := hlen l
    have hk' := hpos k
    have hl' := hpos l
    rcases lt_or_gt_of_ne hkl with h | h
    · have := hord k l h
      omega
    · have := hord l k h
      omega

theorem windows_le_length {S : List (Gate n)} {K : ℕ} (h : HasDisjointWindows S K) : K ≤ S.length := by
  obtain ⟨w, hw, hd⟩ := h
  have hlt : ∀ k, (w k).1 < S.length := fun k => lt_of_le_of_lt (hw k).1 (hw k).2.1
  let f : Fin K → Fin S.length := fun k => ⟨(w k).1, hlt k⟩
  have hf : Function.Injective f := by
    intro k l hkl
    by_contra hne
    have he : (w k).1 = (w l).1 := congrArg Fin.val hkl
    exact Finset.disjoint_left.mp (hd k l hne) (Finset.mem_Icc.2 ⟨le_rfl, (hw k).1⟩)
      (Finset.mem_Icc.2 ⟨he.ge, he.le.trans (hw l).1⟩)
  simpa using Fintype.card_le_of_injective f hf

theorem le_windowNumber {S : List (Gate n)} {K : ℕ} (h : HasDisjointWindows S K) : K ≤ windowNumber S :=
  le_csSup ⟨S.length, fun _ hK => windows_le_length hK⟩ h

/-- `R` windows of `S` give `R ≤ windowNumber (toGateList S)`. -/
theorem le_windowNumber_of_hasWindows (hn : 2 ≤ n) {L R : ℕ} {S : Fin L → Edge n}
    (h : HasWindows S R IsWindow) : R ≤ windowNumber (toGateList S) :=
  le_windowNumber (hasDisjointWindows_of_hasWindows hn h)

end StrongDesign
