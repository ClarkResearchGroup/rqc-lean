import Designs.Weak.Relative.HigherMoments.EveryCircuit.Reorder

/-!
# The order of reading: one site at a time

Let `W` be a list of gates and `u` a site. The gates of `W` that can influence the site `u` after `W` are read first,
the others later. Among the former some sites `A` carry threads into the reading, and other threads leave the reading
at some sites `Z`. This file finds an order of reading and a sequence of all sites in `A` and `Z`, a *tour*, such that
all neighbours in the tour can be joined with a bounded number of events for each site. Neighbours are divided into
three classes, and the threads of one class are joined together.

## Main definitions and results

* `Station`, `tourIn`, `tourOut`: the threads between the neighbours of a tour, before and after the reading.
* **`exists_stage`**: the order, the tour and the runs.

**Order.** Let `W = g :: U`, so that `g` fires first and is read last. If `u` is not on `g`, read as for `U`; the gate
`g` is not used. If `g = {u, v}`, read for `U` and `u`, then for the rest of `U` and `v`, then `g`. This is a
depth-first search. The rest never contains a gate on `u`, so it can be exchanged with what is read
(`Reorder.append_comm`).

**Tour and classes**, by induction along the same recursion (on the length of the list, for all `u`). The statement for
the induction has two open ends: in addition a thread `K ++ (leftIn of the first station)` of the class `α`, and a
thread `(rightIn of the last station) ++ K'` of the class `β`. They become `K ++ [u] ++ leftOut` and `rightOut ++ [u]
++ K'`, with `u` as the moving site and with `joined` equal to the last gate. Each of the two can also be absent. Let
`g = {u, v}`, let `J₁` be the stations that belong to the first reading, `J₂` those of the second (a site in `A`
belongs to the first reading that touches it, a site in `Z` to the last), and let `v` be possibly in `Z` itself.

* `J₁`, `J₂` not empty: the tour is that of `J₁` with the classes `(α, δ)`, then that of `J₂` with `(δ, β)`, where `δ`
  is the third class. In the class `δ` both open ends come to rest at `u` and `v` and meet at `g`: three events. In the
  class `α` the moving site rests at `u` while the second reading is done.
* One of them empty: the other tour; the moving site slides from `v` to `u` if necessary. There is no event, because no
  other site has to move. This is why long lists cost nothing.
* `v ∈ Z`: the station `exit v` is put at the end of the tour after `g`. Its left neighbour, in the third class `ε`,
  slides to `v` and rests there; its open right end, in the class `β`, is a turn at `g`. If `J₁` and `J₂` are empty, it
  is the only station, and both open ends are turns at `g`.

The number of events is at most `4 |J| - 3` for each class.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Tours -/

/-- A station of a tour: the pieces of threads that end there, for the link to the left neighbour and for that to the
right neighbour, before and after the reading. The thread of a link consists of the right piece of a station and the
left piece of the next one. -/
structure Station (n : ℕ) where
  /-- left piece before the reading -/
  leftIn : List (Fin n)
  /-- left piece after the reading -/
  leftOut : List (Fin n)
  /-- right piece before the reading -/
  rightIn : List (Fin n)
  /-- right piece after the reading -/
  rightOut : List (Fin n)

/-- A thread comes in at the site `a`. The rest of the thread is `l` for the link to the left and `r` for that to the
right; both have an even number of sites, and the reading does not change them. -/
def Station.entry (a : Fin n) (l r : List (Fin n)) : Station n := ⟨a :: l, l, r ++ [a], r⟩

/-- A thread goes out at the site `z`. Its end is the site `b`, which rests during the reading. After the last gate on
`z` the sites `z` and the other site of this gate are inserted next to `b`. -/
def Station.exit (z b : Fin n) : Station n := ⟨[b], [z, b], [b], [b, z]⟩

/-- The stations of a stage: `Sum.inl a` is an entry at `a`, and `Sum.inr z` an exit at `z`. -/
def station (l r : Fin n → List (Fin n)) (b : Fin n → Fin n) : Fin n ⊕ Fin n → Station n
  | .inl a => .entry a (l a) (r a)
  | .inr z => .exit z (b z)

/-- The threads of the class `c` between neighbours of the tour, before the reading. A tour is a list of stations, each
with the class of the link to its left neighbour. -/
def tourIn {κ ι : Type*} [DecidableEq κ] (st : ι → Station n) (c : κ) : List (κ × ι) → List (List (Fin n))
  | [] => []
  | [_] => []
  | i :: j :: w => (if j.1 = c then [(st i.2).rightIn ++ (st j.2).leftIn] else []) ++ tourIn st c (j :: w)

/-- The threads of the class `c` between neighbours of the tour, after the reading. -/
def tourOut {κ ι : Type*} [DecidableEq κ] (st : ι → Station n) (c : κ) : List (κ × ι) → List (List (Fin n))
  | [] => []
  | [_] => []
  | i :: j :: w => (if j.1 = c then [(st i.2).rightOut ++ (st j.2).leftOut] else []) ++ tourOut st c (j :: w)

/-- The list of sites as threads of the level `l`. -/
def atLevel (l : ℕ) (T : List (List (Fin n))) : List (Thread n) := T.map fun s => ⟨l, s⟩

/-- **One stage of the reading.** The gates `p`, which contain all gates of `W` on the site `u`, are read before the
others. For all sites `A` where threads come in and all sites `Z` where threads go out there is a tour through all of
them, with three classes, such that the threads of each class can be read through `p` with at most four events for each
station. The classes before the first station and after the last one can be prescribed. The classes do not depend on
what is attached at the stations (`l`, `r`, `b`), nor on the other threads `F`, which rest. -/
theorem exists_stage (W : List (Edge n)) (u : Fin n) : ∃ p r : List (Edge n), Reorder W (r ++ p) ∧
    (∀ e ∈ r, ¬ OnGate e u) ∧ ∀ A Z : List (Fin n), A.Nodup → Z.Nodup → (∀ a ∈ A, a = u ∨ Touched p a) →
      (∀ z ∈ Z, z ≠ u ∧ Touched p z) → A ++ Z ≠ [] → ∀ α β : Fin 3, α ≠ β →
        ∃ w : List (Fin 3 × (Fin n ⊕ Fin n)), (w.map Prod.snd).Perm (A.map Sum.inl ++ Z.map Sum.inr) ∧
          (w.map Prod.fst).head? = some α ∧ (w.map Prod.fst ++ [β]).IsChain (· ≠ ·) ∧
          ∀ (l r : Fin n → List (Fin n)) (b : Fin n → Fin n), (∀ a ∈ A, Even (l a).length ∧ Even (r a).length ∧
              ∀ x ∈ l a ++ r a, x ≠ u ∧ ¬ Touched p x) → (∀ z ∈ Z, b z ≠ u ∧ ¬ Touched p (b z)) →
            ∀ (c : Fin 3) (F : List (Thread n)) (i : ℕ), i < 3 → (∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) →
              ∀ f, ∃ k f', k ≤ 4 * (A.length + Z.length) ∧
                Run ⟨atLevel i (tourIn (station l r b) c w) ++ F, none, f⟩ p k
                  ⟨atLevel (i + 1) (tourOut (station l r b) c w) ++ F, none, f'⟩ := by
  sorry

end StrongKDesign

end
