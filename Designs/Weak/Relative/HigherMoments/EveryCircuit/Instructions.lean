import Designs.Weak.Relative.HigherMoments.Merging.Partitions

/-!
# Reading a window: the instructions

In the proof for every fixed circuit, comparisons of pairs of sites are carried through a window. The gates are read
one after the other, the gate that fires last first. This file defines what is carried and which steps are allowed.
There is no operator and no random partition in it, only sites and gates, so that the choice of the comparisons for a
given window is a statement about finite lists.

**Threads.** A link `{x, y}` is a comparison of two sites after the window. It is followed along a path in the window
from `x` to `y`. The gates read so far cut the path in an even number of sites `s₀, s₁, ..., s₍₂ᵣ₊₁₎`, in the order of
the path. This list is a `Thread`. The part of the path before `s₀` and after the last site is read, and so is the
part between `s₁` and `s₂`, that between `s₃` and `s₄`, and so on. The thread stands for the product of `(L + V)^τ`
for the pair of the first and the last site, which has to be bounded, and of `(L + V)^(-σ)` for the pairs `{s₁, s₂}`,
`{s₃, s₄}`, ..., which are known to be small. Three operations change the list:

* a site moves along a gate;
* two neighbours `s₍₂ᵢ₎, s₍₂ᵢ₊₁₎` disappear at a gate that joins them (`meet`), because the path between them is read;
* two neighbours are inserted between `s₍₂ᵢ₎` and `s₍₂ᵢ₊₁₎` just after a gate (`turn`), where the path has a lowest
  point.

A thread is finished when it is empty. The `level` of a thread counts its meetings; the exponent `σ` depends on it.

**One moving site.** At any time at most one site moves. In the state of the circuit all other sites of the threads are
averaged blocks of their own. The moving site is in a block of any size, and so a gate may meet that block without any
cost. To bring the moving site to rest, to join two sites, and to insert two sites costs a constant. These are the
*events*, and they are counted. Nothing else costs anything: not a gate that touches no resting site, and not the change
to another moving site when the present one rests.

The random partition into averaged blocks does not appear, because the rules only need that resting sites are blocks of
their own and that the two sites of the last gate are in one block (`joined`).

## Main definitions and results

* `Thread`, `Reading`, `Instr`: threads, the state of a reading, one instruction.
* **`Run s W k s'`**: the gates `W` can be read from the state `s` with `k` events, and the state is `s'` then.
  `Run.trans`: runs can be put together. `Run.pass_moving`: gates that touch no resting site are free.
* `LinkFamily P Λ`: the classes `Λ` of links connect the nonempty blocks of `P`, and are disjoint within a class.
* `IsStart P c T`: `T` is the list of threads for the class `c` of links before anything is read.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Gates and sites -/

/-- The site `x` is one of the two sites of the gate `e`. -/
def OnGate (e : Edge n) (x : Fin n) : Prop := x = e.1.1 ∨ x = e.1.2

/-- `x` and `y` are the two sites of the gate `e`, in one of the two orders. -/
def IsGate (e : Edge n) (x y : Fin n) : Prop := x = e.1.1 ∧ y = e.1.2 ∨ x = e.1.2 ∧ y = e.1.1

/-- Some gate of the list `W` acts on the site `x`. -/
def Touched (W : List (Edge n)) (x : Fin n) : Prop := ∃ e ∈ W, OnGate e x

/-! ## Threads and instructions -/

/-- The sites in which the gates read so far cut the path of a link, in the order of the path, and the number of
meetings. -/
@[ext] structure Thread (n : ℕ) where
  /-- a bound for the number of meetings so far -/
  level : ℕ
  /-- the sites, an even number -/
  sites : List (Fin n)

/-- All sites of a list of threads. -/
def threadSites (T : List (Thread n)) : List (Fin n) := T.flatMap Thread.sites

/-- The state of a reading: the threads, the moving site, and the last gate. -/
structure Reading (n : ℕ) where
  /-- the threads of the links of one class -/
  threads : List (Thread n)
  /-- the site that moves; all other sites of the threads rest -/
  moving : Option (Fin n)
  /-- the last gate, as long as its two sites are in one averaged block for sure -/
  joined : Option (Edge n)

/-- One instruction: state before, the gate that is read (or none), number of events, state after. A thread has at most
three meetings. -/
inductive Instr : Reading n → List (Edge n) → ℕ → Reading n → Prop
  /-- A gate that touches no resting site. The moving site, if the gate touches it, may change to the other site of the
  gate afterwards (`slide`). -/
  | pass {T : List (Thread n)} {m : Option (Fin n)} {f : Option (Edge n)} {e : Edge n}
      (h : ∀ x, OnGate e x → x ∈ threadSites T → m = some x) : Instr ⟨T, m, f⟩ [e] 0 ⟨T, m, some e⟩
  /-- The moving site changes to the other site of the last gate. -/
  | slide {T₁ T₂ : List (Thread n)} {l : ℕ} {u v : List (Fin n)} {e : Edge n} {x y : Fin n} (he : IsGate e x y)
      (hy : y ∉ threadSites (T₁ ++ ⟨l, u ++ x :: v⟩ :: T₂)) :
      Instr ⟨T₁ ++ ⟨l, u ++ x :: v⟩ :: T₂, some x, some e⟩ [] 0 ⟨T₁ ++ ⟨l, u ++ y :: v⟩ :: T₂, some y, some e⟩
  /-- A gate joins two neighbours at rest, the first of which has an even position. -/
  | meet {T₁ T₂ : List (Thread n)} {l : ℕ} {u v : List (Fin n)} {f : Option (Edge n)} {e : Edge n} {x y : Fin n}
      (he : IsGate e x y) (hu : Even u.length) (hl : l < 3) :
      Instr ⟨T₁ ++ ⟨l, u ++ x :: y :: v⟩ :: T₂, none, f⟩ [e] 1 ⟨T₁ ++ ⟨l + 1, u ++ v⟩ :: T₂, none, some e⟩
  /-- The two sites of the last gate are inserted, the first of them at an odd position. -/
  | turn {T₁ T₂ : List (Thread n)} {l : ℕ} {u v : List (Fin n)} {e : Edge n} {x y : Fin n} (he : IsGate e x y)
      (hu : Odd u.length) (hx : x ∉ threadSites (T₁ ++ ⟨l, u ++ v⟩ :: T₂))
      (hy : y ∉ threadSites (T₁ ++ ⟨l, u ++ v⟩ :: T₂)) :
      Instr ⟨T₁ ++ ⟨l, u ++ v⟩ :: T₂, none, some e⟩ [] 1 ⟨T₁ ++ ⟨l, u ++ x :: y :: v⟩ :: T₂, none, none⟩
  /-- The moving site comes to rest. -/
  | rest {T : List (Thread n)} {x : Fin n} {f : Option (Edge n)} : Instr ⟨T, some x, f⟩ [] 1 ⟨T, none, none⟩
  /-- A site starts to move. -/
  | pick {T : List (Thread n)} {x : Fin n} {f : Option (Edge n)} (hx : x ∈ threadSites T) :
      Instr ⟨T, none, f⟩ [] 0 ⟨T, some x, f⟩
  /-- The level is only an upper bound. -/
  | lift {T₁ T₂ : List (Thread n)} {l l' : ℕ} {u : List (Fin n)} {m : Option (Fin n)} {f : Option (Edge n)}
      (h : l ≤ l') (h' : l' ≤ 3) : Instr ⟨T₁ ++ ⟨l, u⟩ :: T₂, m, f⟩ [] 0 ⟨T₁ ++ ⟨l', u⟩ :: T₂, m, f⟩
  /-- A path may be followed in the other direction. -/
  | flip {T₁ T₂ : List (Thread n)} {l : ℕ} {u : List (Fin n)} {m : Option (Fin n)} {f : Option (Edge n)} :
      Instr ⟨T₁ ++ ⟨l, u⟩ :: T₂, m, f⟩ [] 0 ⟨T₁ ++ ⟨l, u.reverse⟩ :: T₂, m, f⟩
  /-- An empty thread is finished. -/
  | drop {T₁ T₂ : List (Thread n)} {l : ℕ} {m : Option (Fin n)} {f : Option (Edge n)} :
      Instr ⟨T₁ ++ ⟨l, []⟩ :: T₂, m, f⟩ [] 0 ⟨T₁ ++ T₂, m, f⟩
  /-- The order of the threads does not matter. -/
  | perm {T T' : List (Thread n)} {m : Option (Fin n)} {f : Option (Edge n)} (h : T.Perm T') :
      Instr ⟨T, m, f⟩ [] 0 ⟨T', m, f⟩

/-- **Reading a list of gates.** `Run s W k s'`: from the state `s` all gates of `W` can be read, the last one first,
with `k` events, and the state is `s'` afterwards. -/
inductive Run : Reading n → List (Edge n) → ℕ → Reading n → Prop
  | refl (s : Reading n) : Run s [] 0 s
  | head {s s' s'' : Reading n} {W g : List (Edge n)} {k c : ℕ} (h : Instr s g c s') (h' : Run s' W k s'') :
      Run s (W ++ g) (k + c) s''

/-- One instruction is a run. -/
theorem Instr.run {s s' : Reading n} {g : List (Edge n)} {c : ℕ} (h : Instr s g c s') : Run s g c s' := by
  simpa using Run.head h (Run.refl s')

/-- Runs can be put together. The gates of the second run fire before those of the first. -/
theorem Run.trans {s s' s'' : Reading n} {W W' : List (Edge n)} {k k' : ℕ} (h : Run s W k s') (h' : Run s' W' k' s'') :
    Run s (W' ++ W) (k' + k) s'' := by
  induction h with
  | refl s => simpa using h'
  | head hi _ ih =>
    rw [← List.append_assoc, ← Nat.add_assoc]
    exact Run.head hi (ih h')

/-- Gates that touch no resting site are read without any event, whatever they do at the moving site. -/
theorem Run.pass_moving {T : List (Thread n)} {W : List (Edge n)} {m : Option (Fin n)}
    (h : ∀ x ∈ threadSites T, Touched W x → m = some x) (f : Option (Edge n)) :
    ∃ f', Run ⟨T, m, f⟩ W 0 ⟨T, m, f'⟩ := by
  induction W using List.reverseRecOn generalizing f with
  | nil => exact ⟨f, Run.refl _⟩
  | append_singleton W e ih =>
    obtain ⟨f', hf⟩ := ih (fun x hx ⟨g, hg, hgx⟩ => h x hx ⟨g, List.mem_append_left _ hg, hgx⟩) (some e)
    exact ⟨f', Run.head (Instr.pass fun x hx hxT => h x hxT ⟨e, by simp, hx⟩) hf⟩

/-- Gates that touch no thread are read without any event. -/
theorem Run.pass_all {T : List (Thread n)} {W : List (Edge n)} (h : ∀ x ∈ threadSites T, ¬ Touched W x)
    (m : Option (Fin n)) (f : Option (Edge n)) : ∃ f', Run ⟨T, m, f⟩ W 0 ⟨T, m, f'⟩ :=
  Run.pass_moving (fun x hx hW => (h x hx hW).elim) f

/-! ## Links -/

/-- **Links.** `Λ` is a list of classes, each of which is a list of pairs of sites. The two sites of a link are in
different blocks of `P`, links of one class have no common block, and all links together connect the nonempty blocks. -/
structure LinkFamily (P : List (Finset (Fin n))) (Λ : List (List (Edge n))) : Prop where
  separated : ∀ c ∈ Λ, ∀ l ∈ c, ∀ B ∈ P, ¬(l.1.1 ∈ B ∧ l.1.2 ∈ B)
  disjoint : ∀ c ∈ Λ, c.Pairwise fun l l' => ∀ B ∈ P, ¬((l.1.1 ∈ B ∨ l.1.2 ∈ B) ∧ (l'.1.1 ∈ B ∨ l'.1.2 ∈ B))
  connected : ∀ A ∈ P, ∀ B ∈ P, A.Nonempty → B.Nonempty →
    Relation.ReflTransGen (fun A' B' => A' ∈ P ∧ B' ∈ P ∧
      ∃ c ∈ Λ, ∃ l ∈ c, l.1.1 ∈ A' ∧ l.1.2 ∈ B' ∨ l.1.2 ∈ A' ∧ l.1.1 ∈ B') A B

/-- Two sites are in one block of `P`. -/
def SameBlock (P : List (Finset (Fin n))) (x y : Fin n) : Prop := ∃ B ∈ P, x ∈ B ∧ y ∈ B

/-- The list consists of consecutive pairs, each of which is in one block of `P`. -/
inductive PairsInBlocks (P : List (Finset (Fin n))) : List (Fin n) → Prop
  | nil : PairsInBlocks P []
  | cons {x y : Fin n} {w : List (Fin n)} (h : SameBlock P x y) (hw : PairsInBlocks P w) : PairsInBlocks P (x :: y :: w)

/-- `θ` is a thread for the link `l` before any gate is read: it leads from one site of the link to the other, and the
sites between them come in pairs, where the path passes through a block. -/
def StartsAs (P : List (Finset (Fin n))) (l : Edge n) (θ : Thread n) : Prop :=
  θ.level = 0 ∧ ∃ w, PairsInBlocks P w ∧ θ.sites = l.1.1 :: (w ++ [l.1.2])

/-- `T` is a list of threads for the links of the class `c` before any gate is read. All its sites are different. -/
def IsStart (P : List (Finset (Fin n))) (c : List (Edge n)) (T : List (Thread n)) : Prop :=
  List.Forall₂ (StartsAs P) c T ∧ (threadSites T).Nodup

end StrongKDesign

end
