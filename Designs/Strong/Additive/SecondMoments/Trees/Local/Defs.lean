import Designs.Strong.Additive.SecondMoments.Trees.FirstMoment

/-!
# The voter process in continuous time, restricted to a region

Every ordered edge `e` carries an independent Poisson clock of rate `r e`; when it rings, the voter gate acts on
`e`. For a region `A` the restricted process sees only `V ∩ A`, and treats every edge that leaves `A` as if its
outer endpoint were always inactive: such a gate switches the inner endpoint off with probability `1 − p`. On
monotone functions the restricted process is a lower bound for the full one, and the processes of disjoint
regions are independent.

* `gateOp q e`, `killOp q u`: one gate, one killing gate, acting on functions of the active set.
* `gen q r A`: the generator of the process restricted to `A`; `semi q r A t = exp(t gen)`: its semigroup, so
  `semi q r A t f V = E[f(D_t) | D_0 = V]`.
* `ind u V = 1` if `u ∈ V`, else `0`; `DepOn A f`: `f V` depends only on `V ∩ A`.
* `siteRate r u`: total rate of the edges at `u`.
-/

open Finset

noncomputable section

namespace StrongDesign.Local

variable {n : ℕ}

/-- Functions of the active set. -/
abbrev Fn (n : ℕ) := Finset (Fin n) → ℝ

/-- Expectation after one voter gate on `e`. -/
def gateOp (q : ℕ) (e : Edge n) : Fn n →ₗ[ℝ] Fn n where
  toFun f V := coefP q * f (Coins.step V e true) + (1 - coefP q) * f (Coins.step V e false)
  map_add' f g := by funext V; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext V; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Expectation after a gate between `u` and a site that is always inactive. -/
def killOp (q : ℕ) (u : Fin n) : Fn n →ₗ[ℝ] Fn n where
  toFun f V := coefP q * f V + (1 - coefP q) * f (V.erase u)
  map_add' f g := by funext V; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext V; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The contribution of the edge `e` to the generator of the region `A`, at rate `1`. -/
def edgeGen (q : ℕ) (A : Finset (Fin n)) (e : Edge n) : Fn n →ₗ[ℝ] Fn n :=
  if e.1.1 ∈ A ∧ e.1.2 ∈ A then gateOp q e - LinearMap.id
  else if e.1.1 ∈ A then killOp q e.1.1 - LinearMap.id
  else if e.1.2 ∈ A then killOp q e.1.2 - LinearMap.id
  else 0

/-- The generator of the voter process restricted to `A`. -/
def gen (q : ℕ) (r : Edge n → ℝ) (A : Finset (Fin n)) : Fn n →L[ℝ] Fn n :=
  LinearMap.toContinuousLinearMap (∑ e, r e • edgeGen q A e)

/-- The semigroup of the voter process restricted to `A`. -/
def semi (q : ℕ) (r : Edge n → ℝ) (A : Finset (Fin n)) (t : ℝ) : Fn n →L[ℝ] Fn n :=
  NormedSpace.exp (t • gen q r A)

/-- `1` if `u` is active. -/
def ind (u : Fin n) : Fn n := fun V => if u ∈ V then 1 else 0

/-- `f V` depends only on `V ∩ A`. -/
def DepOn (A : Finset (Fin n)) (f : Fn n) : Prop := ∀ V V', V ∩ A = V' ∩ A → f V = f V'

/-- Total rate of the edges at `u`. -/
def siteRate (r : Edge n → ℝ) (u : Fin n) : ℝ := ∑ e, if e.1.1 = u ∨ e.1.2 = u then r e else 0

theorem gen_apply (q : ℕ) (r : Edge n → ℝ) (A : Finset (Fin n)) (f : Fn n) (V : Finset (Fin n)) :
    gen q r A f V = ∑ e, r e * edgeGen q A e f V := by
  simp [gen, Finset.sum_apply]

end StrongDesign.Local

end
