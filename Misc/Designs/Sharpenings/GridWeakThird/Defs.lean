import Misc.Designs.Sharpenings.GridWeak.Conflicts
import Misc.Designs.Sharpenings.Merge.EveryCircuit
import Misc.Designs.Sharpenings.Sharp1D.Jump

/-!
# Grid brickwork, `k` copies, weak error: definitions

The proof follows the partition of the sites of `procK` from the middle of the circuit outwards, that is from the last gate
of a word to its first gate.

* `coneIn c U`, `coneOut c U`: the gates of `c` that touch the growing cone of `U`, and the other gates.
* `Together P x y`, `FlatOff P J`: `x` and `y` are in one block; every edge of the grid that is not inside `J` is in one block.
* `isoP P S`, `glueP P S`: the partition after the sites of `S` are taken out of their blocks, as single sites or as one
  block. `joinP P S`: all blocks that meet `S` become one block.
* `looseSet W P`: the sites whose cone along the word `W` is not inside a block of `P`. `Erodes W P P'`: a set whose cone
  along `W` is inside a block of `P` is inside a block of `P'`.
* `Reads l P P'`: `P'` is a possible partition after the gates of `l`, read from the last one to the first one.
* `ann`, `Tame`, `wild`: a site of `J` is tame if one of `m` rings of width `w` around it contains no site of `J`.
* `siteLoss`, `restLoss`: the two error terms.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (box dg cone cuts slab wt)

variable {n L D : ℕ}

/-! ## Words -/

/-- The gates of `c`, head first, that touch the cone of `U`. The cone grows by the two sites of each such gate, and it
ends as `cone c U`. -/
def coneIn : List (Edge n) → Finset (Fin n) → List (Edge n)
  | [], _ => []
  | e :: c, U => if e.1.1 ∈ U ∨ e.1.2 ∈ U then e :: coneIn c (lcStep e U) else coneIn c U

/-- The gates of `c`, head first, that do not touch the cone of `U`. -/
def coneOut : List (Edge n) → Finset (Fin n) → List (Edge n)
  | [], _ => []
  | e :: c, U => if e.1.1 ∈ U ∨ e.1.2 ∈ U then coneOut c (lcStep e U) else e :: coneOut c U

/-- A part of a layer: disjoint gates on edges of the grid. -/
def IsLayer (c : List (Edge (L ^ D))) : Prop :=
  c.Pairwise GateDisjoint ∧ ∀ e ∈ c, gridDAdj L D e.1.1 e.1.2

/-- The order of the layers read backwards from the end of a period. -/
def revOrder (D : ℕ) (σ : ℕ → Fin D × Fin 2) (t : ℕ) : Fin D × Fin 2 := σ (2 * D - 1 - t % (2 * D))

/-- The sites at distance at most `ρ` from `S`. -/
def thick (S : Finset (Fin (L ^ D))) (ρ : ℕ) : Finset (Fin (L ^ D)) := S.biUnion fun z => box z ρ

/-! ## Partitions -/

/-- `x` and `y` are in one block of `P`. -/
def Together (P : List (Finset (Fin n))) (x y : Fin n) : Prop := ∃ A ∈ P, x ∈ A ∧ y ∈ A

/-- Every edge of the grid that is not inside `J` has both ends in one block of `P`. -/
def FlatOff (P : List (Finset (Fin (L ^ D)))) (J : Finset (Fin (L ^ D))) : Prop :=
  ∀ x y, gridDAdj L D x y → Together P x y ∨ (x ∈ J ∧ y ∈ J)

/-- The sites of `S` as single blocks. -/
def singlesOn (S : Finset (Fin n)) : List (Finset (Fin n)) := ((List.finRange n).filter (· ∈ S)).map fun x => {x}

/-- `P` with the sites of `S` taken out of their blocks as single sites. -/
def isoP (P : List (Finset (Fin n))) (S : Finset (Fin n)) : List (Finset (Fin n)) :=
  singlesOn S ++ P.map (· \ S)

/-- `P` with the sites of `S` taken out of their blocks and joined to one block. -/
def glueP (P : List (Finset (Fin n))) (S : Finset (Fin n)) : List (Finset (Fin n)) := S :: P.map (· \ S)

/-- `P` with all blocks that meet `S` joined to one block. -/
def joinP (P : List (Finset (Fin n))) (S : Finset (Fin n)) : List (Finset (Fin n)) :=
  (univ.filter fun x => ∃ A ∈ P, x ∈ A ∧ ¬ Disjoint A S) :: P.filter fun A => Disjoint A S

/-- The sites whose cone along `W` is not inside a block of `P`. -/
def looseSet (W : List (Edge n)) (P : List (Finset (Fin n))) : Finset (Fin n) :=
  univ.filter fun x => ∀ A ∈ P, ¬ cone W {x} ⊆ A

/-- What is left of the blocks of `P` in `P'` after the gates of `W` are read: a set whose cone along `W` is inside a block
of `P` is inside a block of `P'`. -/
def Erodes (W : List (Edge n)) (P P' : List (Finset (Fin n))) : Prop :=
  ∀ Q : Finset (Fin n), (∃ A ∈ P, cone W Q ⊆ A) → ∃ A' ∈ P', Q ⊆ A'

/-- `P₁` is a possible partition after the gate `e` is read: `P` itself if `e` is inside a block, and otherwise the
partition after a merge or after a failed merge. -/
def ReadStep (e : Edge n) (P P₁ : List (Finset (Fin n))) : Prop :=
  (P₁ = P ∧ ∃ A ∈ P, e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨
    ∃ A B R, P.Perm (A :: B :: R) ∧ e.1.1 ∈ A ∧ e.1.2 ∈ B ∧ (P₁ = (A ∪ B) :: R ∨ P₁ = keepGateP e A B R)

/-- The possible partitions after the gates of `r`, head first. -/
def ReadsFrom : List (Edge n) → List (Finset (Fin n)) → List (Finset (Fin n)) → Prop
  | [], P, P' => P' = P
  | e :: r, P, P' => ∃ P₁, ReadStep e P P₁ ∧ ReadsFrom r P₁ P'

/-- The possible partitions after the gates of `l`, the last gate first. -/
def Reads (l : List (Edge n)) (P P' : List (Finset (Fin n))) : Prop := ReadsFrom l.reverse P P'

/-! ## Connected sets -/

/-- Every proper nonempty part of `U` has an edge of the grid to the rest of `U`. -/
def Conn (U : Finset (Fin (L ^ D))) : Prop :=
  ∀ A ⊆ U, A.Nonempty → A ≠ U → ∃ x ∈ A, ∃ y ∈ U, y ∉ A ∧ gridDAdj L D x y

/-! ## Rings around the bad sites -/

/-- The `i`-th ring around `x`, of width `w`. -/
def ann (x : Fin (L ^ D)) (w i : ℕ) : Finset (Fin (L ^ D)) := box x ((i + 1) * w) \ box x (i * w)

/-- One of the first `m` rings around `x` contains no site of `J`. -/
def Tame (J : Finset (Fin (L ^ D))) (m w : ℕ) (x : Fin (L ^ D)) : Prop := ∃ i < m, Disjoint (ann x w i) J

open Classical in
/-- The sites of `J` that are not tame. -/
def wild (J : Finset (Fin (L ^ D))) (m w : ℕ) : Finset (Fin (L ^ D)) := J.filter fun x => ¬ Tame J m w x

/-- The centres of the cells of side `ℓ`: all coordinates are divisible by `ℓ`. -/
def centres (L D ℓ : ℕ) : Finset (Fin (L ^ D)) := univ.filter fun x => ∀ i, dg x i % ℓ = 0

/-! ## Error terms -/

/-- The squared norm that `P + 1` periods leave on a bad set in the box of radius `R` around `x`. -/
def siteLoss (q D P R : ℕ) (x : Fin (L ^ D)) : ℝ :=
  eta q ^ (if (cuts x R).card = D then D * P else 4 * (D - (cuts x R).card) * P)

/-- The exponent per bad site after `2 N` periods, if `s` further layers are read before them. -/
def restLoss (D : ℕ) (Λ : ℝ) (N s : ℕ) : ℝ := (1 + Λ) * (1 - 1 / (1600 * Λ)) ^ N * (2 * (4 * D * N + s) + 1) ^ D

/-- The weight of a set `B` of bad cells when every cell of `Z` is bad with probability `p`, independently. -/
def cellWeight {ι : Type*} [DecidableEq ι] (p : ℝ) (Z B : Finset ι) : ℝ := p ^ B.card * (1 - p) ^ (Z \ B).card

end StrongKDesign.GridK

end
