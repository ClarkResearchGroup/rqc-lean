import PathGap.Statement

/-!
# Four qubits: the norm of the product of the twirls over the sites `{0, 1}` and `{1, 2, 3}`: statement

This file imports only Mathlib (through `PathGap/Statement.lean`) and is part of the audit surface.

`setTwirl q t S` is the twirl over a Haar unitary on the sites of `S`, on operators on `t` copies of the register:
`X ↦ ∫ (u^{⊗t}) X (u^{⊗t})ᴴ du`. For `S = {i, i + 1}` it is `edgeTwirl q t i`, for the set of all sites it is
`globalTwirl`; as a linear map it is `regionTwirl q t S` (`PathGap/Region.lean`). These equalities are in
`PathGap/Qubit/FourSite/Bridge.lean`.

* `FourSiteBound t`: on four qubits, `‖E₀₁ E₁₂₃ − G‖² ≤ 4/21` in Hilbert–Schmidt norm on operators on `t` copies;
* `FourSiteTheorem`: this holds at every order `t`.

The number `4/21` is the value for `t = 2`. The analogue for three qubits is `ThreeSiteBound 2 t`, which fails for
`t ≥ 4`.
-/

open Matrix MeasureTheory

noncomputable section

namespace PathGap

/-- The operator `u` on the sites of `S`, acting on the register as the identity on the other sites. -/
def setGate {n q : ℕ} (S : Finset (Fin n)) (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) :
    Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y => if ∀ k, k ∉ S → x k = y k then u (fun k => x k) (fun k => y k) else 0

/-- The twirl over a Haar unitary on the sites of `S`: `X ↦ ∫ u^{⊗t} X (u^{⊗t})ᴴ du`, entrywise. -/
def setTwirl (q t : ℕ) {n : ℕ} (S : Finset (Fin n)) (X : Op n q t) : Op n q t :=
  Matrix.of fun x y => ∫ u : UG (↥S → Fin q),
    (copies t (setGate S (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)) * X *
      (copies t (setGate S (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)))ᴴ) x y ∂haar (↥S → Fin q)

/-- **The four-qubit bound** at order `t`: `‖(E₀₁ E₁₂₃ − G) X‖² ≤ (4/21) ‖X‖²` in Hilbert–Schmidt norm, where `E₀₁` and
`E₁₂₃` are the twirls over the sites `{0, 1}` and `{1, 2, 3}` of four qubits and `G` is the global twirl. -/
def FourSiteBound (t : ℕ) : Prop :=
  ∀ X : Op 4 2 t,
    ((setTwirl 2 t {0, 1} (setTwirl 2 t {1, 2, 3} X) - globalTwirl 2 t 4 X)ᴴ *
      (setTwirl 2 t {0, 1} (setTwirl 2 t {1, 2, 3} X) - globalTwirl 2 t 4 X)).trace.re ≤
    4 / 21 * (Xᴴ * X).trace.re

/-- **The four-qubit bound at every order.** -/
def FourSiteTheorem : Prop := ∀ t : ℕ, FourSiteBound t

end PathGap

end
