import Mathlib

/-!
# Labels of qubit Pauli strings

A Pauli string on `n` qubits is given up to phase by a label in `(𝔽₂ × 𝔽₂)ⁿ`: the site `i` carries
`X^{(p i).1} Z^{(p i).2}`.

* `PauliLabel n`: the labels, a vector space over `𝔽₂`;
* `PauliLabel.sympl p r`: the symplectic form; two strings anticommute if and only if it is `1`;
* `PauliLabel.transvection v`: the map `x ↦ x + sympl x v • v`.
-/

namespace Rqc

/-- Labels of Pauli strings on `n` qubits. -/
abbrev PauliLabel (n : ℕ) := Fin n → ZMod 2 × ZMod 2

namespace PauliLabel

variable {n : ℕ}

/-- The symplectic form `∑ i, x_i z'_i + z_i x'_i` on labels. -/
def sympl (p r : PauliLabel n) : ZMod 2 := ∑ i, ((p i).1 * (r i).2 + (p i).2 * (r i).1)

/-- The transvection `x ↦ x + sympl x v • v`. -/
def transvection (v x : PauliLabel n) : PauliLabel n := x + sympl x v • v

end PauliLabel

end Rqc
