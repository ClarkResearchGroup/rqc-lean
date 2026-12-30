import Designs.Weak.Relative.HigherMoments.Brickwork.LowPart
import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls

/-!
# Partitions into averaged blocks and groups of low degree: definitions

The proof of `RelStarSweeps` and `RelGraphWindows` (`Results/Weak/Relative/HigherMomentsWindows.lean`) follows the
squared norm of an operator on `t` copies after two kinds of projections. A partition of the sites into *blocks* is
averaged: the Haar twirl of every block is applied. A coarser partition into *groups* carries less information: on
every group the operator is projected to low degree. The logarithm of the squared norm is compared with a weight
`u (number of groups - 1) + v f(blocks)`, where `f` measures the size of a partition. For the star `f` is the number of
blocks minus one, for a graph the number of edges between different blocks. The groups are always counted by their
number, also for a graph: one group costs of order `log k`, and two groups can have many edges between them.

This file contains the definitions that all parts of the proof share, and the two conditions on the windows of a
circuit.

## Main definitions

* `GroupState n`: a partition into blocks and a coarser partition into groups; `groupCE s t α S`: the averages over
  the blocks followed by the projection to degree at most `s` on every group.
* `GroupBound f s t u v b Y`, `FineBound f t v b Y`: the squared norm of `Y` is at most `exp (b + weight)` for every
  state, or for every partition into blocks.
* `StepHalves q f u v D k M`: the gate list `M` halves the weights. This is the condition of the criterion
  `isRelativeDesign_of_stepHalves`.
* `WindowLaw q W f a₀ K ζ v c s₀`: the two facts that have to be proved for a class `W` of windows, `MakesGroups` and
  `FineDecay`. They imply `StepHalves` for a bounded number of consecutive windows.
* `HasExcess q f u v D t X B`: after the gates `X` the logarithm of the squared norm is at most `B` plus the weight.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## States -/

/-- A partition of the sites into blocks and a coarser partition into groups: every block is contained in a group. -/
structure GroupState (n : ℕ) where
  /-- the blocks, on which one averages -/
  blocks : List (Finset (Fin n))
  /-- the groups, on which the degree is small -/
  groups : List (Finset (Fin n))
  validP_blocks : ValidP blocks
  validP_groups : ValidP groups
  subset_group : ∀ A ∈ blocks, ∃ g ∈ groups, A ⊆ g

/-- The state in which every block is a group of its own. -/
def GroupState.ofBlocks {P : List (Finset (Fin n))} (hP : ValidP P) : GroupState n :=
  ⟨P, P, hP, hP, fun A hA => ⟨A, hA, Finset.Subset.refl A⟩⟩

/-- The averages over the blocks of the state `S`, followed by the projections to degree at most `s` on its groups. -/
def groupCE (s t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (S : GroupState n) :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  Rqc.listComp (fun g => regionLow s t g α) S.groups ∘ₗ partCE t α S.blocks

/-- A size of partitions: it is nonnegative, at least the number of blocks minus one, and at most `n²`. -/
structure IsSize (f : List (Finset (Fin n)) → ℝ) : Prop where
  nonneg : ∀ P, ValidP P → 0 ≤ f P
  nBlocks_le : ∀ P, ValidP P → (nBlocks P : ℝ) ≤ f P + 1
  le_sq : ∀ P, ValidP P → f P ≤ (n : ℝ) ^ 2

/-- The number of blocks minus one. -/
def extraBlocks (P : List (Finset (Fin n))) : ℝ := (nBlocks P : ℝ) - 1

theorem extraBlocks_nonneg (hn : 1 ≤ n) {P : List (Finset (Fin n))} (hP : ValidP P) : 0 ≤ extraBlocks P := by
  have h : (1 : ℝ) ≤ nBlocks P := by exact_mod_cast hP.one_le_nBlocks hn
  unfold extraBlocks
  linarith only [h]

theorem isSize_extraBlocks (hn : 1 ≤ n) : IsSize (extraBlocks (n := n)) where
  nonneg _ hP := extraBlocks_nonneg hn hP
  nBlocks_le P _ := by
    unfold extraBlocks
    linarith only
  le_sq P hP := by
    have h : (nBlocks P : ℝ) ≤ n := by exact_mod_cast hP.nBlocks_le
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := mul_nonneg (zero_le_one.trans h1) (sub_nonneg.2 h1)
    unfold extraBlocks
    linarith only [h, h2, sq (n : ℝ), mul_sub (n : ℝ) n 1, mul_one (n : ℝ)]

/-! ## Bounds for all states -/

section Bounds

variable {t : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- For every state the squared norm of `Y` is at most `exp (b + u (number of groups - 1) + v f(blocks))`. -/
def GroupBound (f : List (Finset (Fin n)) → ℝ) (s t : ℕ) (u v b : ℝ)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : Prop :=
  ∀ S : GroupState n, hsN (groupCE s t α S Y) ≤ Real.exp (b + (u * extraBlocks S.groups + v * f S.blocks))

/-- For every partition `P` into blocks the squared norm of `Y` after the averages is at most `exp (b + v f(P))`. -/
def FineBound (f : List (Finset (Fin n)) → ℝ) (t : ℕ) (v b : ℝ)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : Prop :=
  ∀ P, ValidP P → hsN (partCE t α P Y) ≤ Real.exp (b + v * f P)

variable (t α) in
/-- `Y` is fixed by the average over every single site. -/
def SiteInvariant (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : Prop :=
  ∀ x : Fin n, regionCE t 0 α {x} Y = Y

end Bounds

/-- The degree up to which groups are kept for `t` copies: the integer part of `t^(1/4)`. -/
def copyThreshold (t : ℕ) : ℕ := Nat.sqrt (Nat.sqrt t)

/-! ## The conditions on the circuit -/

/-- **One step halves the weights.** `M` is a list of gates that touches every site. For at least `e^D` copies, a
bound with the weight `u (number of groups - 1) + v f(blocks)` for all states improves to half the weight (`halve`),
and to the weight `v f(blocks)` for the averages alone (`regroup`). For any number of copies up to `k`, a bound with
the weight `w f(blocks)`, `w ≤ v`, improves to half of it (`halveFine`). -/
structure StepHalves (q : ℕ) (f : List (Finset (Fin n)) → ℝ) (u : ℕ → ℝ) (v D : ℝ) (k : ℕ) (M : List (Edge n)) :
    Prop where
  touches : ∀ x, ∃ e ∈ M, e.1.1 = x ∨ e.1.2 = x
  halve : ∀ t ≤ k, Real.exp D ≤ t → ∀ (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), Y.PosSemidef → SiteInvariant t α Y → ∀ b : ℝ,
      GroupBound f (copyThreshold t) t (u t) v b Y →
      GroupBound f (copyThreshold t) t (u t / 2) (v / 2) b (chanList t 0 α M Y)
  regroup : ∀ t ≤ k, Real.exp D ≤ t → ∀ (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), Y.PosSemidef → SiteInvariant t α Y → ∀ b : ℝ,
      GroupBound f (copyThreshold t) t (u t) v b Y → FineBound f t v b (chanList t 0 α M Y)
  halveFine : ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), Y.PosSemidef → SiteInvariant t α Y → ∀ b w : ℝ,
      0 < w → w ≤ v → FineBound f t w b Y → FineBound f t (w / 2) b (chanList t 0 α M Y)

/-- **One window makes groups.** If the squared norm of `Y ⪰ 0`, fixed by the averages over single sites, is at most
`exp (b + u (number of groups - 1) + v f(blocks))` for all states with groups of degree at most `s`, then after the
window `B` it is at most `exp (b + a f(P))` for the averages over any partition `P`. The states before the window have
groups and those after the window do not. -/
def MakesGroups (q : ℕ) (f : List (Finset (Fin n)) → ℝ) (s : ℕ) (u v a : ℝ) (B : List (Edge n)) : Prop :=
  ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → SiteInvariant t α Y → ∀ b : ℝ, GroupBound f s t u v b Y →
      FineBound f t a b (chanList t 0 α B Y)

/-- **Small weights decay exponentially.** After the consecutive windows `Ws` a weight `w f(P)`, `0 ≤ w ≤ a₀`, of the
averages over blocks is at most `K ζ^r` times as large, where `r` is the number of windows. -/
def FineDecay (q : ℕ) (f : List (Finset (Fin n)) → ℝ) (a₀ K ζ : ℝ) (Ws : List (List (Edge n))) : Prop :=
  ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (b w : ℝ),
    0 ≤ w → w ≤ a₀ → FineBound f t w b Y → FineBound f t (K * ζ ^ Ws.length * w) b (chanList t 0 α Ws.flatten Y)

/-- **What has to be proved for a class `W` of windows.** The class contains with every window the reversed window,
every window touches every site, one window makes groups for every threshold `s ≥ s₀`, where a group costs
`c log (1 + s)`, and small weights decay exponentially. -/
structure WindowLaw (q : ℕ) (W : List (Edge n) → Prop) (f : List (Finset (Fin n)) → ℝ) (a₀ K ζ v c : ℝ) (s₀ : ℕ) :
    Prop where
  reverse : ∀ B, W B → W B.reverse
  touches : ∀ B, W B → ∀ x, ∃ e ∈ B, e.1.1 = x ∨ e.1.2 = x
  makesGroups : ∀ B, W B → ∀ s : ℕ, s₀ ≤ s → MakesGroups q f s (c * Real.log (1 + s)) v a₀ B
  fineDecay : ∀ Ws : List (List (Edge n)), (∀ B ∈ Ws, W B) → FineDecay q f a₀ K ζ Ws

/-! ## The quantity of the recursion -/

/-- **Excess.** After the gates `X`, the squared norm of every `Y ⪰ 0` on `t` copies is at most `exp (B + weight)`
times the squared norm of its Haar average. For at least `e^D` copies this is asked for all states, with the weight
`u (number of groups - 1) + v f(blocks)`, for fewer copies only for the averages over blocks. The operators `Y` are
fixed by the averages over single sites; this holds after the first step of a circuit. -/
def HasExcess (q : ℕ) (f : List (Finset (Fin n)) → ℝ) (u : ℕ → ℝ) (v D : ℝ) (t : ℕ) (X : List (Edge n)) (B : ℝ) :
    Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → SiteInvariant t α Y → ∀ b : ℝ, hsN (haarCE t 0 α Y) ≤ Real.exp b →
      (Real.exp D ≤ t → GroupBound f (copyThreshold t) t (u t) v (b + B) (chanList t 0 α X Y)) ∧
      ((t : ℝ) < Real.exp D → FineBound f t v (b + B) (chanList t 0 α X Y))

/-! ## Elementary facts -/

section Facts

variable {f : List (Finset (Fin n)) → ℝ} {t : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The groups can be forgotten: a bound for the averages alone gives a bound for all states. -/
theorem hsN_groupCE_le (s : ℕ) (S : GroupState n) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (groupCE s t α S Y) ≤ hsN (partCE t α S.blocks Y) := by
  have key : ∀ (l : List (Finset (Fin n))) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      hsN (Rqc.listComp (fun g => regionLow s t g α) l Z) ≤ hsN Z := by
    intro l Z
    induction l with
    | nil => exact le_rfl
    | cons g l ih =>
      rw [Rqc.listComp_cons]
      exact (isHSProjection_regionLow.hsN_le_self _).trans ih
  exact key S.groups _

/-- The state in which every block is a group gives the average over the blocks. -/
theorem groupCE_ofBlocks (hq : 1 ≤ q) (s : ℕ) {P : List (Finset (Fin n))} (hP : ValidP P)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    groupCE s t α (GroupState.ofBlocks hP) Y = partCE t α P Y := by
  have key : ∀ l : List (Finset (Fin n)), (∀ g ∈ l, g ∈ P) →
      Rqc.listComp (fun g => regionLow s t g α) l (partCE t α P Y) = partCE t α P Y := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons g l ih =>
      intro h
      rw [Rqc.listComp_cons, ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg'),
        ← regionCE_partCE t α hP.1 (h g List.mem_cons_self) (Finset.Subset.refl g) Y]
      exact regionLow_regionCE hq _
  exact key P fun _ hg => hg

theorem FineBound.mono_weight (hf : IsSize f) {v v' b : ℝ} (h : v ≤ v')
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : FineBound f t v b Y) : FineBound f t v' b Y :=
  fun P hP => (hY P hP).trans
    (Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (hf.nonneg P hP))))

/-- A bound for the averages alone gives a bound for all states, with any `u ≥ 0`. -/
theorem FineBound.groupBound (hn : 1 ≤ n) (s : ℕ) {u v b : ℝ} (hu : 0 ≤ u)
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : FineBound f t v b Y) : GroupBound f s t u v b Y :=
  fun S => ((hsN_groupCE_le s S Y).trans (hY S.blocks S.validP_blocks)).trans (Real.exp_le_exp.2 (by
    have h := mul_nonneg hu (extraBlocks_nonneg hn S.validP_groups)
    linarith only [h]))

/-- The average over a site commutes with the gates, so site invariance is preserved. -/
theorem SiteInvariant.map_chanList {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (h : SiteInvariant t α Y)
    (l : List (Edge n)) : SiteInvariant t α (chanList t 0 α l Y) := by
  induction l generalizing Y with
  | nil => exact h
  | cons e l ih =>
    rw [chanList_cons]
    refine ih fun x => ?_
    rw [gateCE_eq_regionCE_pair]
    by_cases hx : e.1.1 = x ∨ e.1.2 = x
    · refine siteTw_regionCE_subset_fix α t 0 (Finset.singleton_subset_iff.2 ?_) _
      rcases hx with h | h <;> simp [h]
    · have hd : Disjoint ({x} : Finset (Fin n)) {e.1.1, e.1.2} := by
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact fun h => hx (h.imp Eq.symm Eq.symm)
      have hc := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) t 0 α hd) Y
      simp only [LinearMap.comp_apply] at hc
      rw [hc, h x]

/-- After gates that touch every site the operator is fixed by the averages over single sites. -/
theorem siteInvariant_chanList {l : List (Edge n)} (hl : ∀ x, ∃ e ∈ l, e.1.1 = x ∨ e.1.2 = x)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : SiteInvariant t α (chanList t 0 α l Y) :=
  fun x => siteTw_regionCE_singleton_chanList t α l (hl x) Y

end Facts

end StrongKDesign

end
