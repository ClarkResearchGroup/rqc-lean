import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters
import Designs.Weak.Relative.SecondMoments.SignChain.Statement

/-!
# Signed labellings

The signed partitions of `Designs/TwoCopies/ConnectedBlocks/note/weak_random_edges.md`, Step 1, encoded by labels: site
`i` carries the label `l i`, the part of label `k` is the fibre `l⁻¹(k)` and carries the sign `t k`. Labels with an
empty fibre contribute the constant factor `1 + t k` to both `g` and `h` (`2` or `0`), which is how the
note's "emptied part" convention appears here.

* `SLab.g X x = ∏_k (1 + t_k χ_{F_k}(x))`, `SLab.h q X = ∏_k (1 + t_k q^{−|F_k|})`.
* `SLab.merge X a b`: the fibre of `a` joins that of `b`, sign `t_a t_b`; label `a` becomes empty
  with sign `+` (an extra factor `2` in `g` and `h`).
* `SLab.move X i b`: site `i` moves into the fibre of label `b`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- A signed labelling of the sites. -/
structure SLab (n : ℕ) where
  /-- The label of each site. -/
  l : Fin n → Fin n
  /-- The sign of each label (`true` for `+1`). -/
  t : Fin n → Bool

namespace SLab

/-- The fibre of label `k`. -/
def fib (X : SLab n) (k : Fin n) : Finset (Fin n) := univ.filter (fun i => X.l i = k)

/-- `g_X(x) = ∏_k (1 + t_k χ_{F_k}(x))`. -/
def g (X : SLab n) (x : Config n) : ℝ := ∏ k, (1 + spin (X.t k) * charF (X.fib k) x)

/-- `h(X) = ∏_k (1 + t_k q^{−|F_k|})`. -/
def h (q : ℝ) (X : SLab n) : ℝ := ∏ k, (1 + spin (X.t k) * q⁻¹ ^ (X.fib k).card)

/-- The number of parts (labels with a nonempty fibre). -/
def parts (X : SLab n) : ℕ := (univ.image X.l).card

/-- The sector `∏_k t_k`. -/
def sgn (X : SLab n) : ℝ := ∏ k, spin (X.t k)

/-- Merge the fibre of `a` into that of `b`. -/
def merge (X : SLab n) (a b : Fin n) : SLab n :=
  ⟨fun s => if X.l s = a then b else X.l s,
    Function.update (Function.update X.t b (X.t a == X.t b)) a true⟩

/-- Move site `i` to label `b`. -/
def move (X : SLab n) (i b : Fin n) : SLab n := ⟨Function.update X.l i b, X.t⟩

/-- The singleton partition with signs `τ`. -/
def init (τ : Config n) : SLab n := ⟨id, τ⟩

end SLab

/-- `π(Ω_s) = ∑_{χ(y) = s} π(y)`. -/
def sectorMass (n : ℕ) (q : ℝ) (s : ℝ) : ℝ := ∑ y : Config n with parity y = s, piWeight q y

theorem sectorWeight_eq (q : ℝ) (τ : Config n) :
    sectorWeight q τ = piWeight q τ / sectorMass n q (parity τ) := rfl

end BlockEquilibration
