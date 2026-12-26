import Designs.Graphs.GridDBrick
import Designs.TwoCopies.FlipRatio.CircuitBound
import Designs.TwoCopies.FlipRatio.OneGate
import Designs.TwoCopies.LabelChain.GateLists
import Designs.TwoCopies.LabelChain.TotalVariation
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.Weak.Relative.SecondMoments.CrossingRate
import Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

/-!
# Grid brickwork, two copies, weak relative error: definitions
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

/-- `(M_R g_X)(σ)`, where `M_R` applies the gates of `R`, head first. -/
def val (q : ℝ) (σ : Config n) (R : List (Edge n)) (X : SLab n) : ℝ :=
  (schedKernel q (R.map toGate).reverse).mulVec X.g σ

/-- The number of labels on the set `Q`. -/
def cnt (Q : Finset (Fin n)) (X : SLab n) : ℕ := (Q.image X.l).card

/-- The sites that the gates of a list connect to `A`, read from the head. -/
def cone : Finset (Fin n) → List (Edge n) → Finset (Fin n)
  | A, [] => A
  | A, e :: W => if e.1.1 ∈ A ∨ e.1.2 ∈ A then cone (insert e.1.1 (insert e.1.2 A)) W else cone A W

/-- The weight of a set under the gates, read from the head: a factor `r` for each conflict, `0` for the empty set. -/
def wt (r : ℝ) : List (Edge n) → Finset (Fin n) → ℝ
  | [], A => if A = ∅ then 0 else 1
  | e :: W, A => if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then wt r W A
      else r / 2 * (wt r W ((A.erase e.1.1).erase e.1.2) + wt r W (insert e.1.1 (insert e.1.2 A)))

/-- `h` depends only on the labels in `I`. -/
def DepOn (h : Config n → ℝ) (I : Finset (Fin n)) : Prop := ∀ x y : Config n, (∀ i ∈ I, x i = y i) → h x = h y

/-- The mean of `h` in the sector of `σ`. -/
def avg (q : ℝ) (σ : Config n) (h : Config n → ℝ) : ℝ :=
  ∑ y : Config n with parity y = parity σ, sectorWeight q y * h y

/-- The gates of `R`, head first, applied to `h`. -/
def app (q : ℝ) (R : List (Edge n)) (h : Config n → ℝ) : Config n → ℝ :=
  (schedKernel q (R.map toGate).reverse).mulVec h

/-- `X` with the signs of the labels `d.fst`, `d.snd` reversed. -/
def neg (d : Gate n) (X : SLab n) : SLab n := ⟨X.l, d.flip X.t⟩

/-- The sites of `d` are parts of their own, with their own labels. -/
def Single (d : Gate n) (X : SLab n) : Prop :=
  (∀ x, X.l x = d.fst ↔ x = d.fst) ∧ ∀ x, X.l x = d.snd ↔ x = d.snd

/-- The stationary weight of the signs of the two sites of `d`. -/
def pairW (q : ℝ) (d : Gate n) (X : SLab n) : ℝ := siteW q (X.t d.fst) * siteW q (X.t d.snd)

/-- The normalized values at `X` and at `neg d X` differ at most by the fraction `lam` of their sum. -/
def Near (q : ℝ) (σ : Config n) (d : Gate n) (lam : ℝ) (R : List (Edge n)) (X : SLab n) : Prop :=
  |val q σ R X / pairW q d X - val q σ R (neg d X) / pairW q d (neg d X)| ≤
    lam * (val q σ R X / pairW q d X + val q σ R (neg d X) / pairW q d (neg d X))

/-- The `i`-th coordinate. -/
def dg (x : Fin (L ^ D)) (i : Fin D) : ℕ := x.1 / L ^ i.1 % L

/-- The box of radius `ρ` around `z`. -/
def box (z : Fin (L ^ D)) (ρ : ℕ) : Finset (Fin (L ^ D)) :=
  univ.filter fun x => ∀ i, dg x i ≤ dg z i + ρ ∧ dg z i ≤ dg x i + ρ

/-- The layers `a, …, a + s - 1`. -/
def slab (L D : ℕ) (σ : ℕ → Fin D × Fin 2) (a s : ℕ) : List (Edge (L ^ D)) :=
  (List.range' a s).flatMap fun t => brickLayer L D (σ t).1 (σ t).2

/-- The directions in which the box of radius `ρ` around `z` comes within one step of a side. -/
def cuts (z : Fin (L ^ D)) (ρ : ℕ) : Finset (Fin D) := univ.filter fun i => dg z i ≤ ρ ∨ L ≤ dg z i + ρ + 1

/-- The number of gates of `G` with one end in `A`. -/
def conf (G : List (Edge n)) (A : Finset (Fin n)) : ℕ := G.countP fun e => ¬(e.1.1 ∈ A ↔ e.1.2 ∈ A)

/-- `A'` is a possible set after the disjoint gates `G`: at each gate both ends or none are in `A'`, and `A'`
agrees with `A` at the gates without conflict and at the sites that no gate touches. -/
def Succ (G : List (Edge n)) (A A' : Finset (Fin n)) : Prop :=
  (∀ e ∈ G, (e.1.1 ∈ A' ↔ e.1.2 ∈ A')) ∧
    (∀ e ∈ G, (e.1.1 ∈ A ↔ e.1.2 ∈ A) → (e.1.1 ∈ A' ↔ e.1.1 ∈ A)) ∧
    ∀ x, (∀ e ∈ G, x ≠ e.1.1 ∧ x ≠ e.1.2) → (x ∈ A' ↔ x ∈ A)

open Classical in
/-- `|A|` if no gate of the layer `(j, p)` touches a site of `A`, and `0` otherwise. -/
def idle (j : Fin D) (p : Fin 2) (A : Finset (Fin (L ^ D))) : ℕ :=
  if ∀ x ∈ A, ∀ e ∈ brickLayer L D j p, x ≠ e.1.1 ∧ x ≠ e.1.2 then A.card else 0

/-- The radius of all boxes used at one site. -/
def rad (m T₀ : ℕ) : ℕ := 1 + m * (2 * T₀ + 2) + T₀

end StrongDesign.GridWeak

end
