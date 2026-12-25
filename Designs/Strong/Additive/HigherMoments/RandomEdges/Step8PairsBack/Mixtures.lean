import Designs.KCopies.Step3RegionsToAll.TwoRegions
import Designs.KCopies.Step2GatesToRegion.PathBlockRegister
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.Submultiplicative
import Designs.KCopies.Step6DefectShrinks.NonCrossing

/-!
# Mixtures of circuits as elements of a free algebra

A mixture of circuits acts in every sector `(p, p')` and with every reference `α`. It is represented by an element of
the free real algebra `WinAlg n` on the generators "gate on the edge `e`" and "Haar twirl of the region `S`". The
product `a * b` means `b` first, then `a`. `winEv q p p' α : WinAlg n →ₐ[ℝ] Module.End ℂ (Matrix ..)` evaluates it as
a linear map on the sector. Identities such as `Φ = (1 − b) Ψ + b X` hold in `WinAlg n`, for all sectors at once.
The theorem on two cliques joined by few edges, for which these tools were written, is in
`Misc/Designs/StrongKDesign/RandomEdge/Window/`.

## Main definitions

* `GateMix c a`: `a` is a nonnegative combination, of total mass `c`, of products of gates and region twirls;
* `winAvg w = Σ_e w_e · gate e` (`winEv_winAvg`: it evaluates to `avgGateCEw`), `winE` (global twirl; `winEv_winE`: it
  evaluates to `haarCE`);
* `MapErr Λ Λ' δ`: `|tr M Λρ − tr M Λ'ρ| ≤ δ` for all states `ρ` and effects `0 ≤ M ≤ 1`;
  `WinErr q k a a' δ`: the same for `a, a'` in all sectors `p + p' ≤ k` with all references;
* `IsProbW w`: probability vector.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## Mixtures of circuits -/

/-- Generators: a Haar gate on an edge, and the Haar twirl of a region. -/
inductive WinGen (n : ℕ)
  | gate (e : Edge n) : WinGen n
  | region (S : Finset (Fin n)) : WinGen n

/-- Formal real combinations of products of gates and region twirls; in `a * b` the factor `b` acts first. -/
abbrev WinAlg (n : ℕ) := FreeAlgebra ℝ (WinGen n)

/-- One Haar gate on the edge `e`. -/
def winG (e : Edge n) : WinAlg n := FreeAlgebra.ι ℝ (WinGen.gate e)

/-- The Haar twirl of the region `S`. -/
def winR (S : Finset (Fin n)) : WinAlg n := FreeAlgebra.ι ℝ (WinGen.region S)

/-- One gate on an edge drawn with weight `w` (not normalized). -/
def winAvg (w : Edge n → ℝ) : WinAlg n := ∑ e, w e • winG e

/-- The global Haar twirl. -/
def winE : WinAlg n := winR Finset.univ

/-- The linear map of a generator in the sector `(p, p')` with reference `α`. -/
def winGenEv (q p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    WinGen n → Module.End ℂ (Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
  | .gate e => gateCE p p' α e
  | .region S => regionCE p p' α S

/-- Evaluation in the sector `(p, p')` with reference `α`. -/
def winEv (q p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    WinAlg n →ₐ[ℝ] Module.End ℂ (Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :=
  FreeAlgebra.lift ℝ (winGenEv q p p' α)

section Ev

variable (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α]

@[simp] theorem winEv_winG (e : Edge n) : winEv q p p' α (winG e) = gateCE p p' α e := by
  simp [winEv, winG, winGenEv]

@[simp] theorem winEv_winR (S : Finset (Fin n)) : winEv q p p' α (winR S) = regionCE p p' α S := by
  simp [winEv, winR, winGenEv]

theorem winEv_mul_apply (a a' : WinAlg n) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    winEv q p p' α (a * a') X = winEv q p p' α a (winEv q p p' α a' X) := by
  rw [map_mul, Module.End.mul_apply]

theorem winEv_add_apply (a a' : WinAlg n) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    winEv q p p' α (a + a') X = winEv q p p' α a X + winEv q p p' α a' X := by
  rw [map_add, LinearMap.add_apply]

theorem winEv_smul_apply (c : ℝ) (a : WinAlg n) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    winEv q p p' α (c • a) X = c • winEv q p p' α a X := by
  rw [map_smul, LinearMap.smul_apply]

theorem winEv_winE : winEv q p p' α (winE : WinAlg n) = haarCE p p' α := by
  rw [winE, winEv_winR, haarCE_eq_regionCE_univ]

theorem winEv_winAvg (w : Edge n → ℝ) : winEv q p p' α (winAvg w) = avgGateCEw p p' α w := by
  refine LinearMap.ext fun X => ?_
  rw [avgGateCEw_apply, winAvg, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [winEv_smul_apply, winEv_winG, Complex.coe_smul]

theorem winEv_winAvg_pow (w : Edge n → ℝ) (T : ℕ) :
    winEv q p p' α (winAvg w ^ T) = annChanW p p' α w T := by
  rw [map_pow, winEv_winAvg, annChanW]

end Ev

/-! ## Nonnegative mixtures -/

/-- `a` is a nonnegative combination, of total mass `c`, of products of gates and region twirls. -/
inductive GateMix : ℝ → WinAlg n → Prop
  | zero : GateMix 0 0
  | one : GateMix 1 1
  | gate (e : Edge n) : GateMix 1 (winG e)
  | region (S : Finset (Fin n)) : GateMix 1 (winR S)
  | smul {t c : ℝ} {a : WinAlg n} : 0 ≤ t → GateMix c a → GateMix (t * c) (t • a)
  | add {c c' : ℝ} {a a' : WinAlg n} : GateMix c a → GateMix c' a' → GateMix (c + c') (a + a')
  | mul {c c' : ℝ} {a a' : WinAlg n} : GateMix c a → GateMix c' a' → GateMix (c * c') (a * a')

theorem GateMix.congr {c c' : ℝ} {a : WinAlg n} (h : GateMix c a) (hc : c = c') : GateMix c' a := hc ▸ h

theorem GateMix.pow {c : ℝ} {a : WinAlg n} (h : GateMix c a) (m : ℕ) : GateMix (c ^ m) (a ^ m) := by
  induction m with
  | zero => simpa using GateMix.one
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- Powers of a mixture of mass one have mass one. -/
theorem GateMix.pow_one {a : WinAlg n} (h : GateMix 1 a) (m : ℕ) : GateMix 1 (a ^ m) :=
  (h.pow m).congr (_root_.one_pow m)

theorem gateMix_sum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {a : ι → WinAlg n} (h : ∀ i ∈ s, GateMix (c i) (a i)) :
    GateMix (∑ i ∈ s, c i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GateMix.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem gateMix_winAvg {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) : GateMix (∑ e, w e) (winAvg w) :=
  gateMix_sum _ fun e _ => ((GateMix.gate e).smul (hw e)).congr (mul_one _)

theorem gateMix_winE : GateMix 1 (winE : WinAlg n) := GateMix.region _

/-! ## Distance in all sectors -/

/-- Two linear maps differ by at most `δ` on every state and every effect. -/
def MapErr {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ Λ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (δ : ℝ) : Prop :=
  ∀ ρ ∈ Rqc.stateSet ι, ∀ M : Matrix ι ι ℂ, M.PosSemidef → (1 - M).PosSemidef →
    |(M * Λ ρ).trace.re - (M * Λ' ρ).trace.re| ≤ δ

/-- `a` and `a'` differ by at most `δ` in every sector `p + p' ≤ k`, with every reference. -/
def WinErr (q k : ℕ) (a a' : WinAlg n) (δ : ℝ) : Prop :=
  ∀ p p' : ℕ, p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
    MapErr (winEv q p p' α a) (winEv q p p' α a') δ

theorem MapErr.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ Λ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {δ δ' : ℝ}
    (h : MapErr Λ Λ' δ) (hδ : δ ≤ δ') : MapErr Λ Λ' δ' := fun ρ hρ M hM hM1 => (h ρ hρ M hM hM1).trans hδ

/-! ## Weights -/

/-- `w` is a probability vector. -/
def IsProbW (w : Edge n → ℝ) : Prop := (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1

theorem IsProbW.gateMix {w : Edge n → ℝ} (h : IsProbW w) : GateMix 1 (winAvg w) := (gateMix_winAvg h.1).congr h.2

end StrongKDesign

end
