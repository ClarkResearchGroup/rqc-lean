import Designs.Model.TwoQueries.WindowStatement
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Reorder

/-!
# Test of the definitions: two blocks and a path

The conclusion of `exists_links` (`Links.lean`) is proved directly for two blocks and a window that has a gate `{x, y}`
between them, after which no gate acts on `x`. This contains the path of `m + 1` sites whose gates act one after the
other, cut into two blocks at any place. Nothing else uses this file.

## Main results

* **`exists_links_two_blocks`**: one link, one class, two events, for any number of gates before and after the gate.
* `isWindow_pathWindow`, **`exists_links_path`**: the path.

**Proof idea.** The thread of the link `{x, y}` is `[x, y]`. The gates after `{x, y}` may act on `y`, but not on `x`. So
`y` moves while they are read, without any event. Then `y` comes to rest, and the gate joins `x` and `y`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The run for one link at a gate that no later gate touches at its first site. -/
theorem run_one_link (W₁ W₂ : List (Edge n)) (e : Edge n) (h : ∀ g ∈ W₂, ¬ OnGate g e.1.1) :
    ∃ f, Run ⟨[⟨0, [e.1.1, e.1.2]⟩], none, none⟩ (W₁ ++ e :: W₂) 2 ⟨[], none, f⟩ := by
  have h1 : Instr (n := n) ⟨[⟨0, [e.1.1, e.1.2]⟩], none, none⟩ [] 0 ⟨[⟨0, [e.1.1, e.1.2]⟩], some e.1.2, none⟩ :=
    Instr.pick (by simp [threadSites])
  obtain ⟨f, h2⟩ := Run.pass_moving (T := [⟨0, [e.1.1, e.1.2]⟩]) (W := W₂) (m := some e.1.2) (fun x hx hW => by
    simp only [threadSites, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨g, hg, hx⟩ := hW
      exact (h g hg hx).elim
    · rfl) none
  have h3 : Instr (n := n) ⟨[⟨0, [e.1.1, e.1.2]⟩], some e.1.2, f⟩ [] 1 ⟨[⟨0, [e.1.1, e.1.2]⟩], none, none⟩ := Instr.rest
  have h4 : Instr (n := n) ⟨[⟨0, [e.1.1, e.1.2]⟩], none, none⟩ [e] 1 ⟨[⟨1, []⟩], none, some e⟩ :=
    Instr.meet (T₁ := []) (T₂ := []) (l := 0) (u := []) (v := []) (Or.inl ⟨rfl, rfl⟩) Even.zero (by norm_num)
  have h5 : Instr (n := n) ⟨[⟨1, []⟩], none, some e⟩ [] 0 ⟨[], none, some e⟩ := Instr.drop (T₁ := []) (T₂ := [])
  obtain ⟨f', h6⟩ := Run.pass_all (T := []) (W := W₁) (by simp [threadSites]) none (some e)
  refine ⟨f', ?_⟩
  have h7 := h1.run.trans (h2.trans (h3.run.trans (h4.run.trans (h5.run.trans h6))))
  simpa using h7

/-- **Two blocks.** The window has a gate `e` between the two blocks after which no gate acts on the first site of `e`.
-/
theorem exists_links_two_blocks {A B : Finset (Fin n)} (hAB : Disjoint A B) (W₁ W₂ : List (Edge n)) (e : Edge n)
    (hA : e.1.1 ∈ A) (hB : e.1.2 ∈ B) (h : ∀ g ∈ W₂, ¬ OnGate g e.1.1) :
    ∃ Λ : List (List (Edge n)), Λ.length ≤ 5 ∧ LinkFamily [A, B] Λ ∧ ∀ c ∈ Λ, ∃ W' T k f,
      Reorder (W₁ ++ e :: W₂) W' ∧ IsStart [A, B] c T ∧ Run ⟨T, none, none⟩ W' k ⟨[], none, f⟩ ∧
        k + (threadSites T).length ≤ 24 * nBlocks [A, B] := by
  have hA2 : e.1.2 ∉ A := fun h' => Finset.disjoint_left.1 hAB h' hB
  have hB1 : e.1.1 ∉ B := fun h' => Finset.disjoint_left.1 hAB hA h'
  refine ⟨[[e]], by simp, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c hc l hl D hD ⟨h1, h2⟩
    obtain rfl := List.mem_singleton.1 hc
    obtain rfl := List.mem_singleton.1 hl
    rcases List.mem_cons.1 hD with rfl | hD
    · exact hA2 h2
    · obtain rfl := List.mem_singleton.1 hD
      exact hB1 h1
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    exact List.pairwise_singleton _ _
  · have s1 : e ∈ [e] := List.mem_singleton_self e
    have s2 : [e] ∈ [[e]] := List.mem_singleton_self [e]
    intro C hC D hD _ _
    have mA : A ∈ [A, B] := by simp
    have mB : B ∈ [A, B] := by simp
    have hC' : C = A ∨ C = B := by simpa using hC
    have hD' : D = A ∨ D = B := by simpa using hD
    rcases hC' with rfl | rfl <;> rcases hD' with rfl | rfl
    · exact .refl
    · exact .single ⟨mA, mB, [e], s2, e, s1, Or.inl ⟨hA, hB⟩⟩
    · exact .single ⟨mB, mA, [e], s2, e, s1, Or.inr ⟨hB, hA⟩⟩
    · exact .refl
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    obtain ⟨f, hf⟩ := run_one_link W₁ W₂ e h
    refine ⟨_, [⟨0, [e.1.1, e.1.2]⟩], 2, f, .refl _, ⟨.cons ⟨rfl, [], .nil, rfl⟩ .nil, ?_⟩, hf, ?_⟩
    · simpa [threadSites] using e.2
    · have h1 : nBlocks [A, B] = 2 := by
        simp [nBlocks, Finset.ne_empty_of_mem hA, Finset.ne_empty_of_mem hB]
      simp [threadSites, h1]

/-! ## The path -/

/-- The gate between the sites `i` and `i + 1` of a path. -/
def pathGate {m : ℕ} (i : Fin m) : Edge (m + 1) := ⟨(i.castSucc, i.succ), (Fin.castSucc_lt_succ).ne⟩

/-- The gates of a path of `m + 1` sites, one after the other. -/
def pathWindow (m : ℕ) : List (Edge (m + 1)) := (List.finRange m).map pathGate

/-- The path is a window. -/
theorem isWindow_pathWindow (m : ℕ) : IsWindow (pathWindow m) := by
  have h : ∀ i : Fin (m + 1), (gateGraph (pathWindow m)).Reachable 0 i := fun i => by
    induction i using Fin.induction with
    | zero => exact .refl _
    | succ i ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      refine (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨pathGate i, ?_, rfl⟩, (Fin.castSucc_lt_succ).ne⟩
      exact List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

/-- **The path, cut into two blocks between the sites `j` and `j + 1`.** -/
theorem exists_links_path {m : ℕ} (j : Fin m) :
    ∃ Λ : List (List (Edge (m + 1))), Λ.length ≤ 5 ∧
      LinkFamily [Finset.univ.filter (· ≤ j.castSucc), Finset.univ.filter (j.castSucc < ·)] Λ ∧
      ∀ c ∈ Λ, ∃ W' T k f, Reorder (pathWindow m) W' ∧
        IsStart [Finset.univ.filter (· ≤ j.castSucc), Finset.univ.filter (j.castSucc < ·)] c T ∧
        Run ⟨T, none, none⟩ W' k ⟨[], none, f⟩ ∧ k + (threadSites T).length ≤
          24 * nBlocks [Finset.univ.filter (· ≤ j.castSucc), Finset.univ.filter (j.castSucc < ·)] := by
  obtain ⟨U, V, hUV⟩ := List.append_of_mem (List.mem_finRange j)
  have hW : pathWindow m = U.map pathGate ++ pathGate j :: V.map pathGate := by
    rw [pathWindow, hUV, List.map_append, List.map_cons]
  rw [hW]
  refine exists_links_two_blocks ?_ _ _ _ (by simp [pathGate]) (by simp [pathGate]) ?_
  · exact Finset.disjoint_filter.2 fun x _ h1 h2 => (h1.trans_lt h2).false
  · intro g hg h1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    have h2 : (List.finRange m).Pairwise (· < ·) := List.pairwise_lt_finRange m
    rw [hUV, List.pairwise_append] at h2
    have h3 : j < i := (List.pairwise_cons.1 h2.2.1).1 i hi
    rcases h1 with h1 | h1
    · exact h3.ne (Fin.castSucc_injective _ h1)
    · have h4 := congrArg Fin.val h1
      have h5 : (j : ℕ) < i := h3
      simp only [pathGate, Fin.val_castSucc, Fin.val_succ] at h4
      omega

end StrongKDesign

end
