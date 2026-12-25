import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.Mixtures
import Designs.KCopies.Step3RegionsToAll.TwoRegions
import Designs.KCopies.Step2GatesToRegion.PathBlockRegister
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.Submultiplicative
import Designs.KCopies.Step6DefectShrinks.NonCrossing

/-!
# Two parts joined by few edges: definitions shared by the files of `RandomEdge/Window/` (part not on the main line)

Split off from `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/Mixtures.lean`, which keeps what the
main line uses.

The sites are split into `A` and `Aᶜ`; a gate crosses between the parts with probability `b`.

## Main results

* `WinSplits a c g`: `a = g + r` with `GateMix c g` and `GateMix (1 − c) r`; closed under products
  (`WinSplits.mul`, `WinSplits.pow`);
* `WinEq q a a'`: equal evaluation in all sectors.
* `Coarse A σ`: `σ` is invariant under the twirls of both parts;
* `BellCap σ`: `tr (latPair S i j · σ) ≤ q^(−2|S|)` for all site sets `S` and pairs `(i, j)` (no condition when `p = 0`
  or `p' = 0`);
* `WinStaticAt`, `WinStatic`: the static inequality `D(σ‖Eσ) ≤ C D(σ‖E_e σ) + ε`; `WinTail`: `a` maps coarse states
  with `BellCap` to states with `D(·‖E·) ≤ ε`.
* `winP A`: the twirl of both parts;
* `pushW s w'`: image of a weight on `a` sites under `s : Fin a ↪ Fin n`;
* `WinSplit w A b v u`: `w = (1 − b) v + b u`, `v` on edges inside the parts, `u` on crossing edges;
* `winOne b v u H` (mass `winOneC b H`): the part of `H` gates with exactly one crossing gate.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## Mixtures of circuits -/

/-- The twirl of both parts, `P = E_A E_{Aᶜ}`. -/
def winP (A : Finset (Fin n)) : WinAlg n := winR A * winR Aᶜ

section Ev

variable (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α]

theorem winEv_one_apply (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    winEv q p p' α (1 : WinAlg n) X = X := by
  rw [map_one, Module.End.one_apply]

theorem winEv_winP_apply (A : Finset (Fin n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    winEv q p p' α (winP A) X = regionCE p p' α A (regionCE p p' α Aᶜ X) := by
  rw [winP, winEv_mul_apply, winEv_winR, winEv_winR]

end Ev

/-- `winAvg` is additive and homogeneous in the weight. -/
theorem winAvg_combo (s t : ℝ) (v u : Edge n → ℝ) :
    winAvg (fun e => s * v e + t * u e) = s • winAvg v + t • winAvg u := by
  simp only [winAvg, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

/-! ## Nonnegative mixtures -/

theorem GateMix.nonneg {c : ℝ} {a : WinAlg n} (h : GateMix c a) : 0 ≤ c := by
  induction h with
  | zero => exact le_rfl
  | one | gate | region => exact zero_le_one
  | smul ht _ ih => exact mul_nonneg ht ih
  | add _ _ h1 h2 => exact add_nonneg h1 h2
  | mul _ _ h1 h2 => exact mul_nonneg h1 h2

theorem GateMix.mul_one' {a a' : WinAlg n} (h : GateMix 1 a) (h' : GateMix 1 a') : GateMix 1 (a * a') :=
  (h.mul h').congr (_root_.one_mul 1)

theorem gateMix_winP (A : Finset (Fin n)) : GateMix 1 (winP A) := (GateMix.region A).mul_one' (GateMix.region Aᶜ)

/-- `a = g + r`, where `g` has mass `c` and the rest `r` has mass `1 − c`. -/
def WinSplits (a : WinAlg n) (c : ℝ) (g : WinAlg n) : Prop :=
  GateMix c g ∧ ∃ r, GateMix (1 - c) r ∧ a = g + r

theorem WinSplits.one : WinSplits (1 : WinAlg n) 1 1 :=
  ⟨GateMix.one, 0, GateMix.zero.congr (by ring), (add_zero 1).symm⟩

theorem WinSplits.mul {a a' g g' : WinAlg n} {c c' : ℝ} (h : WinSplits a c g) (h' : WinSplits a' c' g') :
    WinSplits (a * a') (c * c') (g * g') := by
  obtain ⟨hg, r, hr, rfl⟩ := h
  obtain ⟨hg', r', hr', rfl⟩ := h'
  refine ⟨hg.mul hg', g * r' + r * (g' + r'), ?_, by noncomm_ring⟩
  exact ((hg.mul hr').add (hr.mul (hg'.add hr'))).congr (by ring)

theorem WinSplits.pow {a g : WinAlg n} {c : ℝ} (h : WinSplits a c g) (m : ℕ) : WinSplits (a ^ m) (c ^ m) (g ^ m) := by
  induction m with
  | zero => simpa using WinSplits.one
  | succ m ih => rw [pow_succ, pow_succ, pow_succ]; exact ih.mul h

/-! ## Equality and distance in all sectors -/

/-- `a` and `a'` act in the same way in every sector and with every reference. -/
def WinEq (q : ℕ) (a a' : WinAlg n) : Prop :=
  ∀ (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α], winEv q p p' α a = winEv q p p' α a'

theorem WinEq.refl (a : WinAlg n) : WinEq q a a := fun _ _ _ _ _ => rfl

theorem WinEq.symm {a a' : WinAlg n} (h : WinEq q a a') : WinEq q a' a := fun p p' α _ _ => (h p p' α).symm

theorem WinEq.trans {a a' a'' : WinAlg n} (h : WinEq q a a') (h' : WinEq q a' a'') : WinEq q a a'' :=
  fun p p' α _ _ => (h p p' α).trans (h' p p' α)

theorem WinEq.mul {a a' c c' : WinAlg n} (h : WinEq q a a') (h' : WinEq q c c') : WinEq q (a * c) (a' * c') := by
  intro p p' α _ _
  rw [map_mul, map_mul, h p p' α, h' p p' α]

theorem WinEq.add {a a' c c' : WinAlg n} (h : WinEq q a a') (h' : WinEq q c c') : WinEq q (a + c) (a' + c') := by
  intro p p' α _ _
  rw [map_add, map_add, h p p' α, h' p p' α]

theorem WinEq.smul {a a' : WinAlg n} (h : WinEq q a a') (t : ℝ) : WinEq q (t • a) (t • a') := by
  intro p p' α _ _
  rw [map_smul, map_smul, h p p' α]

theorem WinErr.mono {a a' : WinAlg n} {δ δ' : ℝ} (h : WinErr q k a a' δ) (hδ : δ ≤ δ') : WinErr q k a a' δ' :=
  fun p p' hp α _ _ => (h p p' hp α).mono hδ

theorem WinEq.winErr {a a' : WinAlg n} (h : WinEq q a a') : WinErr q k a a' 0 := by
  intro p p' _ α _ _ ρ _ M _ _
  rw [h p p' α, sub_self, abs_zero]

theorem WinErr.symm {a a' : WinAlg n} {δ : ℝ} (h : WinErr q k a a' δ) : WinErr q k a' a δ := by
  intro p p' hp α _ _ ρ hρ M hM hM1
  rw [abs_sub_comm]
  exact h p p' hp α ρ hρ M hM hM1

theorem WinErr.trans {a a' a'' : WinAlg n} {δ δ' : ℝ} (h : WinErr q k a a' δ) (h' : WinErr q k a' a'' δ') :
    WinErr q k a a'' (δ + δ') := fun p p' hp α _ _ ρ hρ M hM hM1 =>
  (abs_sub_le _ _ _).trans (add_le_add (h p p' hp α ρ hρ M hM hM1) (h' p p' hp α ρ hρ M hM hM1))

section States

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- `σ` is invariant under the Haar twirls of `A` and of `Aᶜ`. -/
def Coarse (A : Finset (Fin n)) (σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : Prop :=
  regionCE p p' α A σ = σ ∧ regionCE p p' α Aᶜ σ = σ

/-- The weight of every partial Bell pair is at most its value in the maximally mixed state:
`tr (latPair S i j · σ) ≤ q^(−2|S|)`. No condition if `p = 0` or `p' = 0`. -/
def BellCap : ∀ {p p' : ℕ}, Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ → Prop
  | 0, _, _ => True
  | _ + 1, 0, _ => True
  | r + 1, r' + 1, σ => ∀ (S : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair (q := q) α S i j * σ).trace.re ≤ bellU q S

theorem bellCap_succ_iff {r r' : ℕ} {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} :
    BellCap σ ↔ ∀ (S : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair (q := q) α S i j * σ).trace.re ≤ bellU q S := Iff.rfl

theorem bellCap_of_ordinary (h : p = 0 ∨ p' = 0) (σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    BellCap σ := by
  rcases h with rfl | rfl
  · trivial
  · cases p <;> trivial

end States

/-- The static inequality in the sector `(p, p')`: for a coarse positive definite state with `BellCap` and any
crossing edge `e`, `D(σ‖Eσ) ≤ C · D(σ‖E_e σ) + ε`. -/
def WinStaticAt (q p p' : ℕ) (A : Finset (Fin n)) (C ε : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (e : Edge n), IsConflict A e →
    ∀ σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, σ.PosDef → σ.trace.re = 1 → Coarse A σ → BellCap σ →
      Rqc.Drel σ (haarCE p p' α σ) ≤ C * Rqc.Drel σ (gateCE p p' α e σ) + ε

/-- The static inequality in every sector `p + p' ≤ k`. -/
def WinStatic (q k : ℕ) (A : Finset (Fin n)) (C ε : ℝ) : Prop :=
  ∀ p p' : ℕ, p + p' ≤ k → WinStaticAt q p p' A C ε

/-- `a` maps every coarse positive definite state with `BellCap` to a state with `D(·‖E·) ≤ ε`, in every sector
`p + p' ≤ k`. -/
def WinTail (q k : ℕ) (A : Finset (Fin n)) (a : WinAlg n) (ε : ℝ) : Prop :=
  ∀ p p' : ℕ, p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
    (σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), σ.PosDef → σ.trace.re = 1 → Coarse A σ → BellCap σ →
      Rqc.Drel (winEv q p p' α a σ) (haarCE p p' α (winEv q p p' α a σ)) ≤ ε

/-! ## Weights -/

/-- The image on `n` sites of a weight on `a` sites. -/
def pushW {a : ℕ} (s : Fin a ↪ Fin n) (w' : Edge a → ℝ) : Edge n → ℝ :=
  fun e => ∑ e' : Edge a, if mapEdge s e' = e then w' e' else 0

theorem winAvg_pushW {a : ℕ} (s : Fin a ↪ Fin n) (w' : Edge a → ℝ) :
    winAvg (pushW s w') = ∑ e' : Edge a, w' e' • winG (mapEdge s e') := by
  simp only [winAvg, pushW, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp [ite_smul]

theorem IsProbW.pushW {a : ℕ} (s : Fin a ↪ Fin n) {w' : Edge a → ℝ} (h : IsProbW w') : IsProbW (pushW s w') := by
  refine ⟨fun e => Finset.sum_nonneg fun e' _ => ?_, ?_⟩
  · split_ifs
    exacts [h.1 e', le_rfl]
  · unfold StrongKDesign.pushW
    rw [Finset.sum_comm, ← h.2]
    exact Finset.sum_congr rfl fun e' _ => by simp

/-- `w = (1 − b) v + b u`, with `v` a probability vector on the edges inside `A` or inside `Aᶜ`, and `u` a probability
vector on the crossing edges. -/
structure WinSplit (w : Edge n → ℝ) (A : Finset (Fin n)) (b : ℝ) (v u : Edge n → ℝ) : Prop where
  b_pos : 0 < b
  b_le : b ≤ 2 / 3
  inner : IsProbW v
  cross : IsProbW u
  inner_supp : ∀ e, IsConflict A e → v e = 0
  cross_supp : ∀ e, ¬ IsConflict A e → u e = 0
  eq : ∀ e, w e = (1 - b) * v e + b * u e

theorem WinSplit.winAvg_eq {w v u : Edge n → ℝ} {A : Finset (Fin n)} {b : ℝ} (h : WinSplit w A b v u) :
    winAvg w = (1 - b) • winAvg v + b • winAvg u := by
  rw [← winAvg_combo]
  exact congrArg winAvg (funext h.eq)

theorem WinSplit.isProbW {w v u : Edge n → ℝ} {A : Finset (Fin n)} {b : ℝ} (h : WinSplit w A b v u) : IsProbW w := by
  have hb := h.b_pos
  have hb' := h.b_le
  refine ⟨fun e => ?_, ?_⟩
  · rw [h.eq]
    exact add_nonneg (mul_nonneg (by linarith) (h.inner.1 e)) (mul_nonneg hb.le (h.cross.1 e))
  · simp only [h.eq, Finset.sum_add_distrib, ← Finset.mul_sum, h.inner.2, h.cross.2]
    ring

/-- The part of `(winAvg w) ^ H`, `w = (1 − b) v + b u`, with exactly one crossing gate:
`Σ_{i<H} b (1 − b)^(H−1) Ψ^(H−1−i) U Ψ^i`, `Ψ = winAvg v`, `U = winAvg u`. -/
def winOne (b : ℝ) (v u : Edge n → ℝ) (H : ℕ) : WinAlg n :=
  (b * (1 - b) ^ (H - 1)) • ∑ i ∈ Finset.range H, winAvg v ^ (H - 1 - i) * winAvg u * winAvg v ^ i

/-- The mass of `winOne`. -/
def winOneC (b : ℝ) (H : ℕ) : ℝ := H * b * (1 - b) ^ (H - 1)

end StrongKDesign

end
