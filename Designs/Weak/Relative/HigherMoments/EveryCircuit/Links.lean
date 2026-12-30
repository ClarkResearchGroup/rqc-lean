import Designs.Model.TwoQueries.WindowStatement
import Designs.Weak.Relative.HigherMoments.EveryCircuit.ReadingOrder

/-!
# The links of a window

For every window `W` and every partition `P` of the sites into blocks this file finds links that connect all blocks, in
at most five classes, and for each class a reading of the window that finishes all threads with a bounded number of
events for each block. No operator occurs.

## Main definitions and results

* `Waiting`: threads that wait at sites of the part already read for the rest of the window.
* **`exists_frontier`**: the statement for the rest of the window, after some blocks have been joined.
* **`exists_links`**: the statement for a window. All constants are explicit: 5 classes, 20 events and sites for each
  block.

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

*Runs.* For a class of this stage: `exists_stage`, after which the threads are those of `Waiting` for `r`. For a class
`c` of `u`: if the thread of `u` is there, `exists_stage` with the two entries `u` and `v`, no exit, for the one class
in which the tour of two stations has its link; the sites `u` and `v = b u` disappear from the thread. If it is not
there, `Run.pass_all`.

*Count.* A stage with `m` new blocks and `j` exits costs at most `4 (m + j) + 8`, and `Z'` has at least `j` sites more
than `Z` without `u`. So the number of events plus `4 |Z|` is at most 16 for each new block.

**Proof of `exists_links`.** Take `O` as one block. The sites `Z` that `exists_frontier` gives are side sites of this
block.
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
  /-- the ends of the links of one class and the partners of this class are in different blocks -/
  separated : ∀ c, (((Λ c).flatMap fun l => [l.1.1, l.1.2]) ++
    (Z.filter fun z => decide (c = (pr z).1 ∨ c = (pr z).2)).map b).Pairwise fun x y => ¬ SameBlock P x y
  /-- every new site is connected with a partner -/
  connected : ∀ x, x ∉ O → ∃ z ∈ Z, Relation.ReflTransGen (Linked P Λ) x (b z)
  /-- all threads of a class can be finished, together with those that wait at any part of `Z` -/
  run : ∀ (c : Fin 5) (D : List (Fin n)) (Q : List (Thread n)), D.Nodup → (∀ z ∈ D, z ∈ Z) → Waiting pr b c D Q →
    ∀ f, ∃ k f', k + 4 * Z.length ≤ 16 * newBlocks P O ∧ Run ⟨T c ++ Q, none, f⟩ W' k ⟨[], none, f'⟩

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

/-- **The links of a window.** For every window and every partition there are links in at most five classes that connect
all blocks. For each class the window can be reordered and read such that all threads of the class are finished, and the
number of events and the number of sites of the threads are together at most 20 for each block. -/
theorem exists_links {W : List (Edge n)} (hW : IsWindow W) {P : List (Finset (Fin n))} (hP : ValidP P) :
    ∃ Λ : List (List (Edge n)), Λ.length ≤ 5 ∧ LinkFamily P Λ ∧ ∀ c ∈ Λ, ∃ W' T k f, Reorder W W' ∧ IsStart P c T ∧
      Run ⟨T, none, none⟩ W' k ⟨[], none, f⟩ ∧ k + (threadSites T).length ≤ 20 * nBlocks P := by
  sorry

end StrongKDesign

end
