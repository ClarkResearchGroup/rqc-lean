import Mathlib

/-!
# Permutation conventions of the note (`note/main.tex`, "Conventions")

Imports only Mathlib; part of the trust base of every `BrauerLevels` Statement file.

The note's `[t]` is `Fin t`, and its `S_{t-1} ⊂ S_t` (stabiliser of the last point `t`) is
`incl : Perm (Fin t) → Perm (Fin (t+1))`, which fixes `Fin.last t`. Indices are shifted by one
throughout: the note's level `t-1 → t` is `t → t+1` here, which avoids `t - 1` on `ℕ`.

* `incl g` acts as `g` on `Fin.castSucc` and fixes `Fin.last t`.
* `del σ` is the deletion `σ̄`: the last point is removed from its cycle. It is
  `Equiv.removeNone`, which sends `i` to `σ i` if `σ i ≠ last`, and to `σ last` otherwise.
* `cyc σ` is the number of cycles of `σ`, fixed points included.
-/

open Equiv

namespace BrauerLevels

/-- The inclusion `S_t ⊂ S_{t+1}` as the stabiliser of `Fin.last t`. -/
def incl {t : ℕ} (g : Perm (Fin t)) : Perm (Fin (t + 1)) :=
  finSuccEquivLast.symm.permCongr (Equiv.optionCongr g)

/-- The deletion `σ̄ ∈ S_t` of `σ ∈ S_{t+1}`: the last point is deleted from its cycle. -/
def del {t : ℕ} (σ : Perm (Fin (t + 1))) : Perm (Fin t) :=
  Equiv.removeNone (finSuccEquivLast.permCongr σ)

/-- Number of cycles, fixed points included. -/
def cyc {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) : ℕ :=
  σ.partition.parts.card

end BrauerLevels
