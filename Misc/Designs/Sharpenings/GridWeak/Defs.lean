import Designs.Graphs.GridDBrick
import Designs.LowerBounds.WeakRelative.Characters
import Designs.TwoCopies.FlipRatio.CircuitBound
import Designs.TwoCopies.FlipRatio.OneGate
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.TwoCopies.VoterReduction.LightConeProof
import Designs.Weak.Relative.SecondMoments.CrossingRate
import Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
import Misc.Designs.Sharpenings.LabelChain.GateLists
import Misc.Designs.Sharpenings.LabelChain.TotalVariation

/-!
# Grid brickwork, two copies, weak relative error: definitions

The definitions, and the elementary facts on the action of a gate list (`app`), on cones and on weights that several
files use.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open StrongDesign.WeakRelativeLower (gateAct schedAct)

variable {n L D : ℕ}

/-- The cone of `A` along `c`, head first: `lcStep` over the gates of `c` in order. -/
def cone (c : List (Edge n)) (A : Finset (Fin n)) : Finset (Fin n) := c.foldl (fun T e => lcStep e T) A

theorem cone_cons (e : Edge n) (c : List (Edge n)) (A : Finset (Fin n)) : cone (e :: c) A = cone c (lcStep e A) := rfl

theorem subset_cone : ∀ (c : List (Edge n)) (A : Finset (Fin n)), A ⊆ cone c A
  | [], _ => subset_rfl
  | e :: c, A => Finset.Subset.trans (fun _ h => mem_lcStep.mpr (Or.inl h)) (subset_cone c _)

/-- `(M_R g_X)(σ)`, where `M_R` applies the gates of `R`, head first. -/
def val (q : ℝ) (σ : Config n) (R : List (Edge n)) (X : SLab n) : ℝ :=
  (schedKernel q (R.map toGate).reverse).mulVec X.g σ

/-- The number of labels on the set `Q`. -/
def cnt (Q : Finset (Fin n)) (X : SLab n) : ℕ := (Q.image X.l).card

/-- The weight of a set under the gates, read from the head: a factor `eta q` for each conflict, `0` for the empty
set. -/
def wt (q : ℝ) (W : List (Edge n)) : Finset (Fin n) → ℝ := schedAct q W fun A => if A = ∅ then 0 else 1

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

/-! ## The action of a gate list -/

theorem app_cons (q : ℝ) (e : Edge n) (R : List (Edge n)) (h : Config n → ℝ) :
    app q (e :: R) h = app q R (BlockEquilibration.gateKernel q (toGate e) *ᵥ h) := by
  simp [app, schedKernel, Matrix.mulVec_mulVec]

theorem app_nil (q : ℝ) (h : Config n → ℝ) : app q [] h = h := by simp [app, schedKernel]

theorem app_append (q : ℝ) (R E : List (Edge n)) (h : Config n → ℝ) :
    app q (R ++ E) h = app q E (app q R h) := by
  simp [app, schedKernel, Matrix.mulVec_mulVec]

theorem app_apply (q : ℝ) (R : List (Edge n)) (h : Config n → ℝ) (σ : Config n) :
    app q R h σ = ∑ τ, schedKernel q (R.map toGate).reverse σ τ * h τ := rfl

theorem app_nonneg {q : ℝ} (hq : 1 < q) (R : List (Edge n)) {h : Config n → ℝ} (h0 : ∀ y, 0 ≤ h y)
    (σ : Config n) : 0 ≤ app q R h σ :=
  sum_nonneg fun τ _ => mul_nonneg (schedKernel_nonneg hq _ σ τ) (h0 τ)

theorem app_sum (q : ℝ) (R : List (Edge n)) {ι : Type*} (J : Finset ι) (h : ι → Config n → ℝ) (σ : Config n) :
    app q R (fun y => ∑ i ∈ J, h i y) σ = ∑ i ∈ J, app q R (h i) σ := by
  simp only [app_apply, mul_sum]
  exact sum_comm

/-- Only the sector of `σ` matters. -/
theorem app_congr {q : ℝ} (hq : 1 < q) (R : List (Edge n)) {f g : Config n → ℝ} {σ : Config n}
    (h : ∀ y, parity y = parity σ → f y = g y) : app q R f σ = app q R g σ := by
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : parity y = parity σ
  · rw [h y hy]
  · simp only [sched_parity hq _ (Ne.symm hy), zero_mul]

theorem val_nonneg {q : ℝ} (hq : 1 < q) (σ : Config n) (R : List (Edge n)) (X : SLab n) : 0 ≤ val q σ R X :=
  app_nonneg hq R X.g_nonneg σ

theorem avg_eq_div (q : ℝ) (σ : Config n) (f : Config n → ℝ) :
    avg q σ f = (∑ y : Config n with parity y = parity σ, piWeight q y * f y) / sectorMass n q (parity σ) := by
  rw [avg, sum_div]
  exact sum_congr rfl fun y hy => by rw [sectorWeight_eq, (mem_filter.1 hy).2]; ring

/-- The gates preserve the mean over a sector. -/
theorem avg_app {q : ℝ} (hq : 1 < q) (R : List (Edge n)) (h : Config n → ℝ) (σ : Config n) :
    avg q σ (app q R h) = avg q σ h := by
  have key : ∀ τ, (∑ y : Config n with parity y = parity σ, piWeight q y * schedKernel q (R.map toGate).reverse y τ) =
      if parity τ = parity σ then piWeight q τ else 0 := by
    intro τ
    split_ifs with hτ
    · rw [← sched_stationary hq (R.map toGate).reverse τ, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      split_ifs with hy
      · rfl
      · rw [sched_parity hq _ fun h => hy (h.trans hτ), mul_zero]
    · refine sum_eq_zero fun y hy => ?_
      rw [sched_parity hq _ fun h => hτ (h.symm.trans (mem_filter.1 hy).2), mul_zero]
  rw [avg_eq_div, avg_eq_div]
  congr 1
  simp only [app_apply, mul_sum]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun τ _ => ?_
  simp only [← mul_assoc, ← sum_mul, key]
  split_ifs <;> simp

/-! ## Cones and weights -/

theorem cone_append (V W : List (Edge n)) (A : Finset (Fin n)) : cone (V ++ W) A = cone W (cone V A) :=
  List.foldl_append

theorem wt_cons (q : ℝ) (e : Edge n) (W : List (Edge n)) : wt q (e :: W) = gateAct q e (wt q W) := rfl

theorem wt_empty (q : ℝ) : ∀ W : List (Edge n), wt q W ∅ = 0
  | [] => by simp [wt, schedAct]
  | e :: W => by simp [wt_cons, gateAct, pullback, wt_empty q W]

end StrongDesign.GridWeak

end
