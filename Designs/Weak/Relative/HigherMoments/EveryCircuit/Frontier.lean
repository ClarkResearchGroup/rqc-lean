import Designs.Model.TwoQueries.WindowStatement
import Designs.Weak.Relative.HigherMoments.EveryCircuit.ReadingOrder

/-!
# The links in the rest of a window

The links of a window are found step by step. After some blocks have been joined, a part of the window has been read,
and threads wait at the sites `Z` of the joined blocks for the rest of the window. This file states what the rest
provides: links between the other blocks, and readings that finish their threads together with those that wait. No
operator occurs.

## Main definitions and results

* `Waiting`: threads that wait at sites of the part already read for the rest of the window.
* `Frontier`: what the rest of the window provides.
* `exists_crossing_gate`: some gate leads out of the joined blocks. `exists_classes_between`: classes for the links at
  several sites of one block.
* **`exists_frontier`**: the statement for the rest of the window, after some blocks have been joined.

**Proof of `exists_frontier`**, by induction on the number of new blocks. Let `O` be the union of the old blocks. If
there is no new block, `Z = []`. Otherwise some gate `{u, v}` has `u ∈ O` and `v ∉ O`, since all sites are connected
to `O`. Take `p` and `r` from `exists_stage` for `W` and `u`. As `r` has no gate on `u`, this gate is in `p`, so `p`
touches the old site `u` and the block of `v`. Let `O'` be `O` and all blocks that `p` touches. The statement for `r`
and `O'` gives sites `Z'`. They are of three kinds: sites touched by `p` (*exits* of this stage), untouched sites of
new blocks touched by `p` (*side sites* of these blocks), and untouched sites in `O`. Let `Z` be `u` and the sites of
the third kind.

*Classes.* Given the two classes of `u`, the other three are used for the links of this stage. Apply `exists_stage` with
one touched site `a` of each new block as entries (with `a = v` for the block of `v`), and with the exits. A block
with side sites `z₁, ..., z_m` is replaced in the tour by the block and `z₁, ..., z_m`. All these links are inside the
block at the start: the threads are `[z₁, b₁]`, `[b₁, z₁, z₂, b₂]`, ..., and the link to the right neighbour has the
piece `r a = [b_m, z_m]`. Now both classes at each site of `Z'` are known, and the statement for `r` gives the ends
`b`. Set `b u = v`.

*Classes at the side sites.* Let `γ ≠ δ` be the classes of the links to the left and to the right neighbour of a block
with `m ≥ 1` side sites. The links between the block and `z₁`, between `z₁` and `z₂`, and so on need `m` classes
`c₁, ..., c_m` such that neighbours in `γ, c₁, ..., c_m, δ` are different; with three classes this is possible for every
`m ≥ 1`. The first or last station of the tour can be an exit. Then one of its two classes has no thread. For this
reason `Frontier.run` allows any part `D` of `Z`.

*Runs.* For a class of this stage: `exists_stage`, after which the threads are those of `Waiting` for `r`. For a class
`c` of `u`: if the thread of `u` is there, `exists_stage` with the two entries `u` and `v`, no exit, for the one class
in which the tour of two stations has its link; the sites `u` and `v = b u` disappear from the thread. If it is not
there, `Run.pass_all`.

*Count.* Let the stage have `m` new blocks, `j` exits and `i` side sites. Then `|Z| = |Z'| - j - i + 1`. For one class
the stage costs at most `4 (m + j)` or 8 events, so the number of events plus `4 |Z|` grows by at most `4 m + 8`, which
is at most `16 m`. For the sites of the threads: in one class each station has a link to one side at most, so an entry
has at most 3 sites, an exit 1 and a side site 2. So the number of sites plus `2 |Z|` grows by at most `3 m + 2`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The threads of the class `c` that wait for the rest of the window at the sites `D` of the part already read. The two
classes at the site `z` are `pr z`, and `b z` is the site in the rest that will be joined with `z`. A thread waits at
one or at two sites. The level leaves room for the meetings that are still to come. -/
inductive Waiting (pr : Fin n → Fin 5 × Fin 5) (b : Fin n → Fin n) (c : Fin 5) : List (Fin n) → List (Thread n) → Prop
  | nil : Waiting pr b c [] []
  | one {D : List (Fin n)} {T : List (Thread n)} {z : Fin n} {i : ℕ} (hi : i ≤ 2) (hz : c = (pr z).1 ∨ c = (pr z).2)
      (h : Waiting pr b c D T) : Waiting pr b c (z :: D) (⟨i, [z, b z]⟩ :: T)
  | two {D : List (Fin n)} {T : List (Thread n)} {z z' : Fin n} {i : ℕ} (hi : i ≤ 1) (hz : c = (pr z).1 ∨ c = (pr z).2)
      (hz' : c = (pr z').1 ∨ c = (pr z').2) (h : Waiting pr b c D T) :
      Waiting pr b c (z :: z' :: D) (⟨i, [b z, z, z', b z']⟩ :: T)

/-- The number of blocks that are not contained in `O`. -/
def newBlocks (P : List (Finset (Fin n))) (O : Finset (Fin n)) : ℕ := P.countP fun B => decide (¬ B ⊆ O)

/-- One step in the graph of the gates and the blocks. -/
def Adjacent (P : List (Finset (Fin n))) (W : List (Edge n)) (x y : Fin n) : Prop :=
  SameBlock P x y ∨ ∃ e ∈ W, IsGate e x y

/-- One step in the graph of the links and the blocks. -/
def Linked (P : List (Finset (Fin n))) (Λ : Fin 5 → List (Edge n)) (x y : Fin n) : Prop :=
  SameBlock P x y ∨ ∃ c, ∃ l ∈ Λ c, IsGate l x y

/-- What the rest of the window provides, for given pairs `pr` of classes at the sites `Z`: the partners `b` of these
sites, links `Λ` between the new blocks, their threads `T`, and the runs. -/
structure Frontier (P : List (Finset (Fin n))) (O : Finset (Fin n)) (W' : List (Edge n)) (Z : List (Fin n))
    (pr : Fin n → Fin 5 × Fin 5) (b : Fin n → Fin n) (Λ : Fin 5 → List (Edge n)) (T : Fin 5 → List (Thread n)) :
    Prop where
  /-- the partners are in new blocks -/
  partner : ∀ z ∈ Z, b z ∉ O
  /-- the threads start at the links -/
  start : ∀ c, IsStart P (Λ c) (T c)
  /-- all their sites are in new blocks -/
  new : ∀ c, ∀ x ∈ threadSites (T c), x ∉ O
  /-- a partner of the class `c` is not on a thread of the class `c` -/
  fresh : ∀ c, ∀ z ∈ Z, c = (pr z).1 ∨ c = (pr z).2 → b z ∉ threadSites (T c)
  /-- the threads of a class have a bounded number of sites for each new block -/
  size : ∀ c, (threadSites (T c)).length + 2 * Z.length ≤ 5 * newBlocks P O
  /-- the ends of the links of one class and the partners of this class are in different blocks -/
  separated : ∀ c, (((Λ c).flatMap fun l => [l.1.1, l.1.2]) ++
    (Z.filter fun z => decide (c = (pr z).1 ∨ c = (pr z).2)).map b).Pairwise fun x y => ¬ SameBlock P x y
  /-- every new site is connected with a partner -/
  connected : ∀ x, x ∉ O → ∃ z ∈ Z, Relation.ReflTransGen (Linked P Λ) x (b z)
  /-- all threads of a class can be finished, together with those that wait at any part of `Z` -/
  run : ∀ (c : Fin 5) (D : List (Fin n)) (Q : List (Thread n)), D.Nodup → (∀ z ∈ D, z ∈ Z) → Waiting pr b c D Q →
    ∀ f, ∃ k f', k + 4 * Z.length ≤ 16 * newBlocks P O ∧ Run ⟨T c ++ Q, none, f⟩ W' k ⟨[], none, f'⟩

/-! ## Two facts for the induction -/

/-- A gate between a union `O` of blocks and the rest. -/
theorem exists_crossing_gate {P : List (Finset (Fin n))} {W : List (Edge n)} {O : Finset (Fin n)}
    (hO : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O) {x o : Fin n} (h : Relation.ReflTransGen (Adjacent P W) x o) (hx : x ∉ O)
    (ho : o ∈ O) : ∃ e ∈ W, ∃ u v, IsGate e u v ∧ u ∈ O ∧ v ∉ O := by
  induction h with
  | refl => exact (hx ho).elim
  | @tail y z _ hyz ih =>
    by_cases hy : y ∈ O
    · exact ih hy
    · rcases hyz with ⟨B, hB, hyB, hzB⟩ | ⟨e, he, hyz⟩
      · rcases hO B hB with h1 | h1
        · exact (hy (h1 hyB)).elim
        · exact (Finset.disjoint_left.1 h1 hzB ho).elim
      · exact ⟨e, he, z, y, hyz.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩, ho, hy⟩

/-- A list of at least one class between two classes, such that neighbours are different. -/
theorem exists_classes_succ (m : ℕ) : ∀ γ δ : Fin 3, ∃ w : List (Fin 3), w.length = m + 1 ∧
    (γ :: (w ++ [δ])).IsChain (· ≠ ·) := by
  induction m with
  | zero =>
    intro γ δ
    obtain ⟨c, h1, h2⟩ : ∃ c : Fin 3, γ ≠ c ∧ c ≠ δ := by
      revert γ δ
      decide
    exact ⟨[c], rfl, by simp [h1, h2]⟩
  | succ m ih =>
    intro γ δ
    obtain ⟨c, h1⟩ : ∃ c : Fin 3, γ ≠ c := by
      revert γ
      decide
    obtain ⟨w, hw, h2⟩ := ih c δ
    exact ⟨c :: w, by simp [hw], List.isChain_cons_cons.2 ⟨h1, h2⟩⟩

/-- **The classes at the side sites of a block.** -/
theorem exists_classes_between (m : ℕ) {γ δ : Fin 3} (h : γ ≠ δ) : ∃ w : List (Fin 3), w.length = m ∧
    (γ :: (w ++ [δ])).IsChain (· ≠ ·) := by
  rcases m with _ | m
  · exact ⟨[], rfl, by simp [h]⟩
  · exact exists_classes_succ m γ δ

/-! ## The statement -/

-- WORK IN PROGRESS (remove before the merge). The statement was tested on 55,000 small cases without a counterexample. An
-- easier construction for the side sites (a path that hangs on the block, in the third class, so that
-- `exists_classes_between` is not needed) is described in `Notes/wip/one_copy/FRONTIER_TEST.md` of the main checkout.
/-- **The rest of a window.** Let `O` be a union of blocks to which all sites are connected. There are an order of
reading and sites `Z` of `O`, on which the order still acts, with the following property. If two different classes are
given at each site of `Z`, there are links between the new blocks, in five classes, that connect every new block with
the partner of a site in `Z`, and the threads of these links can be finished together with threads that wait at the
sites `Z`. -/
theorem exists_frontier (P : List (Finset (Fin n))) (hP : ValidP P) (W : List (Edge n)) (O : Finset (Fin n))
    (hO : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O) (hW : ∀ x, ∃ o ∈ O, Relation.ReflTransGen (Adjacent P W) x o) :
    ∃ W' Z, Reorder W W' ∧ Z.Nodup ∧ (∀ z ∈ Z, z ∈ O ∧ Touched W' z) ∧
      ∀ pr : Fin n → Fin 5 × Fin 5, (∀ z, (pr z).1 ≠ (pr z).2) → ∃ b Λ T, Frontier P O W' Z pr b Λ T := by
  sorry

end StrongKDesign

end
