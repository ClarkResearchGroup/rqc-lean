import RqcLean.Channel.Kraus
import RqcLean.Circuit.Chain

/-!
# The Kraus effect chain: restart and almost-sure invariance

The effect chain of a Kraus family `K` is `Rqc.Chain.chain φ` for the one-step map
`φ u X = Φ*(u† X u) = krausAdj K (uᴴ * X * u)` (`Rqc.krausAdj`, `Rqc.Continuous.krausAdj_conj`,
`Rqc.posSemidef_krausAdj_conj` in `RqcLean.Channel.Kraus`).  This file adds two facts about
`Rqc.Chain.chain` for an arbitrary step map `φ : G → S → S` that the effect chain needs and that
`RqcLean.Circuit.Chain` does not contain:

* `Rqc.Chain.chain_cast`, `Rqc.Chain.chain_split` (**restart**): the chain of length `m + k` is the chain
  of length `k` started from the state after `m` steps, driven by `V ∘ natAdd` (the matching split of
  the path measure is `Rqc.measurePreserving_splitPath`);
* `Rqc.Chain.ae_pi_snoc`, `Rqc.Chain.ae_chain_mem` (**almost-sure invariance**): if from every state of
  an invariant set `P` that lies in a measurable set `A` one step stays in `A` almost surely, then the
  chain started in `P ∩ A` stays in `A` almost surely at every time.  (For the effect chain,
  `A = {X ≠ 0}`, `P` the positive semidefinite cone: a nonzero positive semidefinite matrix is not
  annihilated by a Haar-random effect step.)
-/

open MeasureTheory

noncomputable section

namespace Rqc

namespace Chain

variable {G S : Type*}

/-! ## Restart -/

/-- reindexing the path along an equality of lengths does not change the chain -/
theorem chain_cast (φ : G → S → S) {t t' : ℕ} (h : t = t') (x : S) (V : Fin t' → G) :
    chain φ x t (fun i => V (Fin.cast h i)) = chain φ x t' V := by
  subst h; rfl

/-- **Restart.**  `chain φ x (m + k) V = chain φ (chain φ x m V₁) k V₂` with `V₁ = V ∘ castAdd`,
`V₂ = V ∘ natAdd`. -/
theorem chain_split (φ : G → S → S) (k : ℕ) :
    ∀ (m : ℕ) (x : S) (V : Fin (m + k) → G),
      chain φ x (m + k) V
        = chain φ (chain φ x m (fun i => V (Fin.castAdd k i))) k (fun j => V (Fin.natAdd m j))
  | 0, x, V => by
    rw [← chain_cast φ (Nat.zero_add k).symm x V]
    show chain φ x k _ = chain φ x k _
    congr 1
    funext j
    congr 1
    ext; simp
  | m + 1, x, V => by
    have h : m + k + 1 = m + 1 + k := by omega
    rw [← chain_cast φ h x V, chain_succ, chain_split φ k m, chain_succ]
    have e3 : (fun j : Fin k => Fin.tail (fun i => V (Fin.cast h i)) (Fin.natAdd m j))
        = fun j => V (Fin.natAdd (m + 1) j) := funext fun j => congrArg V (Fin.ext (by simp; omega))
    congr 1

/-! ## Almost-sure invariance -/

section AE

variable [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- an event of the path measure of length `t + 1` that holds, for almost every first `t` gates, for
almost every last gate (`Fin.snoc`), holds almost surely -/
theorem ae_pi_snoc (t : ℕ) {P : (Fin (t + 1) → G) → Prop} (hP : MeasurableSet {V | P V})
    (h : ∀ᵐ V ∂(Measure.pi fun _ : Fin t => μ), ∀ᵐ u ∂μ, P (Fin.snoc V u)) :
    ∀ᵐ V ∂(Measure.pi fun _ : Fin (t + 1) => μ), P V := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => G) (Fin.last t)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (t + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin t => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last t)
  have hsnoc : Measurable fun p : G × (Fin t → G) => (Fin.snoc p.2 p.1 : Fin (t + 1) → G) := by
    refine measurable_pi_iff.mpr (Fin.lastCases ?_ fun j => ?_)
    · simpa only [Fin.snoc_last] using measurable_fst
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_snd
  have hQ : MeasurableSet {p : G × (Fin t → G) | P (Fin.snoc p.2 p.1)} := hsnoc hP
  have h1 : ∀ᵐ p ∂(μ.prod (Measure.pi fun _ : Fin t => μ)), P (Fin.snoc p.2 p.1) := by
    have h2 : ∀ᵐ p ∂(μ.prod (Measure.pi fun _ : Fin t => μ)), p ∈ {p : G × (Fin t → G) |
        P (Fin.snoc p.2 p.1)} := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem hQ]
      exact (Measure.ae_ae_comm (p := fun u V => P (Fin.snoc V u)) hQ).mpr h
    exact h2
  filter_upwards [hmp.quasiMeasurePreserving.ae h1] with V hV
  have h1 : (e V).1 = V (Fin.last t) := rfl
  have h2 : (e V).2 = Fin.init V := by
    funext j
    show V ((Fin.last t).succAbove j) = V (Fin.castSucc j)
    rw [Fin.succAbove_last]
  simpa only [h1, h2, Fin.snoc_init_self] using hV

variable [MeasurableSpace S] {μ}

/-- **The chain stays in a measurable set almost surely.**  `P` is invariant under every gate; from a
state of `P ∩ A` one step stays in `A` almost surely; then so does the whole chain started in
`P ∩ A`. -/
theorem ae_chain_mem {φ : G → S → S} (hφ : Measurable fun p : G × S => φ p.1 p.2) {P A : Set S}
    (hP : ∀ g y, y ∈ P → φ g y ∈ P) (hA : MeasurableSet A)
    (hstep : ∀ y ∈ P, y ∈ A → ∀ᵐ g ∂μ, φ g y ∈ A) {x : S} (hxP : x ∈ P) (hxA : x ∈ A) (t : ℕ) :
    ∀ᵐ V ∂(Measure.pi fun _ : Fin t => μ), chain φ x t V ∈ A := by
  induction t with
  | zero => exact ae_of_all _ fun _ => hxA
  | succ t ih =>
    refine ae_pi_snoc μ t (P := fun V => chain φ x (t + 1) V ∈ A) (measurable_chain hφ x (t + 1) hA) ?_
    filter_upwards [ih] with V hV
    have := hstep _ (chain_mem hP hxP t V) hV
    simpa only [chain_snoc] using this

end AE

end Chain

end Rqc
