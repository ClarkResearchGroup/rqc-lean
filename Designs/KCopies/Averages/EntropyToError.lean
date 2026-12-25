import RqcLean.Entropy.Pinsker
import Designs.Model.TwoCopies
import Designs.KCopies.Averages.Circuit
import Designs.KCopies.Averages.Region

/-!
# Reduction of the parallel error to an entropy bound

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P1; Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`)
§4.1 and §6. Notation of `Circuit.lean`: `E = haarCE p p' α` is the global twirl of the sector
`(p, p')` with reference `α`, and `chanList p p' α l` is the composition of the gate twirls along the edge list `l`
(head first).

The parallel error of a test `(ρ, M)` against Haar is `½ Σ_o |tr M_o (Φρ − Eρ)|`, with `Φ = chanList (List.ofFn S)`
for the law of `S` (`lawAvg_parProb`, `haarLaw_parProb`), and `E(Φρ) = Eρ` (`haarCE_chanList`). Quantum Pinsker
(`Rqc.tv_povm_le_of_Drel_le`) bounds it by `θ` once `δ_E(Φρ) = D(Φρ‖E Φρ) ≤ 2θ²` and `E Φρ` is positive definite.
Positive definiteness holds for positive definite `ρ`, since the gate twirls and `E` are conditional expectations;
the parallel error is continuous in `ρ`, so the density device `Rqc.le_of_le_on_posDef` extends the bound to every
input state. Hence the entropy bound is only needed for **positive definite** input states.

## Main results

* `vnEntropy_le_chanList`, `Drel_haarCE_eq_vnEntropy_sub`, `Drel_haarCE_chanList_le`: gate twirls only increase the
  entropy and only decrease `D(ρ‖Eρ)`; `Drel_regionCE_mono_sharp`: `D(ρ‖E_B ρ)` is monotone in the region `B`;
* `continuousWithinAt_Drel_chanList`: continuity of `ρ ↦ D(Φρ‖EΦρ)` on states;
* `EntropyLe n q p p' l θ`: the entropy hypothesis `D(Φρ ‖ E Φρ) ≤ 2θ²` for `Φ = chanList l`, every finite reference
  `α : Type` and every positive definite state `ρ`; `entropyLe_append_iff` unfolds it for `l ++ l'`.
* `tv_chanList_le_of_Drel`: the Pinsker-plus-density step for one reference and one POVM.
* `parErrLe_lawAvg_of_Drel`, `aFwdLe_lawAvg_of_Drel`: `ParErrLe (lawAvg S) p p' θ` and `AFwdLe (lawAvg S) k θ`
  from `D(Φρ ‖ E Φρ) ≤ 2θ²` for positive definite states `ρ` (every finite reference `α : Type`),
  `Φ = chanList (List.ofFn S)`.
* `parErrLe_lawInvAvg_of_Drel`, `aFwdLe_lawInvAvg_of_Drel`: the same for the inverse law, with the reversed edge
  list `(List.ofFn S).reverse` (`lawInvAvg S = lawAvg (rev S)`, `lawInvAvg_eq_lawAvg_rev`).
* `middle_of_Drel`: the conclusion of `MiddleBrickwork` / `MiddleGSweep` (`Designs/Model/MiddleStatement.lean`),
  `AFwdLe (lawAvg (cat W T)) k θ ∧ AFwdLe (lawInvAvg (cat T W)) k θ`, from entropy bounds for the two channels
  "the gates of `W`, then those of `T`" and "the gates of `W` in reverse order, then those of `T` in reverse
  order". In both cases the gates of `W` act first; the mirror case only reverses the two edge lists.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The entropy hypothesis of the sector `(p, p')` for the edge list `l`: for every finite reference `α` and every
positive definite state `ρ` on `PReg × α`, `D(Φρ ‖ E Φρ) ≤ 2θ²` with `Φ = chanList l` and `E = haarCE`. -/
def EntropyLe (n q : ℕ) (p p' : ℕ) (l : List (Edge n)) (θ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q p p' × α) → ρ.PosDef →
      Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α (chanList p p' α l ρ)) ≤ 2 * θ ^ 2

/-- **Pinsker plus density for an edge list**: if `D(Φσ ‖ E Φσ) ≤ 2θ²` for every positive definite state `σ`,
`Φ = chanList l`, then every POVM distinguishes `Φρ` from `Eρ` with total-variation distance at most `θ`, for every
state `ρ`. -/
theorem tv_chanList_le_of_Drel (l : List (Edge n)) {p p' : ℕ} {α Ω : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ω] (M : Ω → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ σ ∈ Rqc.stateSet (PReg n q p p' × α), σ.PosDef →
      Rqc.Drel (chanList p p' α l σ) (haarCE p p' α (chanList p p' α l σ)) ≤ 2 * θ ^ 2)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    (1 / 2 : ℝ) * ∑ o, |(M o * chanList p p' α l ρ).trace.re - (M o * haarCE p p' α ρ).trace.re| ≤ θ := by
  have hΦc := (chanList (q := q) p p' α l).continuous_of_finiteDimensional
  have hEc := (haarCE (n := n) (q := q) p p' α).continuous_of_finiteDimensional
  have hc : Continuous fun σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ =>
      (1 / 2 : ℝ) * ∑ o, |(M o * chanList p p' α l σ).trace.re - (M o * haarCE p p' α σ).trace.re| :=
    continuous_const.mul (continuous_finsetSum _ fun o _ =>
      ((Complex.continuous_re.comp (continuous_const.matrix_mul hΦc).matrix_trace).sub
        (Complex.continuous_re.comp (continuous_const.matrix_mul hEc).matrix_trace)).abs)
  refine Rqc.le_of_le_on_posDef (g := fun _ => θ) hρ hc.continuousWithinAt continuousWithinAt_const ?_
  intro σ hσ hσpd
  have hΦ := mem_stateSet_chanList p p' α l hσ
  have hE : (haarCE p p' α (chanList p p' α l σ)).PosDef :=
    (isCondExp_haarCE p p' α).posDef (posDef_chanList p p' α l hσpd)
  have hE1 : (haarCE p p' α (chanList p p' α l σ)).trace.re = 1 := by
    rw [(isCondExp_haarCE p p' α).trace]; exact hΦ.2
  have key := Rqc.tv_povm_le_of_Drel_le M hM hsum hΦ hE hE1 hθ (h σ hσ hσpd)
  rw [haarCE_chanList] at key
  exact key

/-- **Reduction of the parallel error to an entropy bound** (Pinsker plus density): if
`D(Φρ ‖ E Φρ) ≤ 2θ²` for every positive definite state `ρ`, with `Φ = chanList (List.ofFn S)`, then the parallel
error of the law of `S` in the sector `(p, p')` is at most `θ`. -/
theorem parErrLe_lawAvg_of_Drel {L : ℕ} (S : Fin L → Edge n) (p p' : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : EntropyLe n q p p' (List.ofFn S) θ) : ParErrLe (lawAvg (q := q) S) p p' θ := by
  intro α Ω _ _ _ t
  have hρ : t.ρ ∈ Rqc.stateSet (PReg n q p p' × α) := ⟨t.ρ_psd, by rw [t.ρ_trace, Complex.one_re]⟩
  have hmain := tv_chanList_le_of_Drel (List.ofFn S) t.M t.M_psd t.M_sum hθ (fun σ hσ hσpd => h α σ hσ hσpd) hρ
  have e1 : ∀ o, lawAvg S (fun U => parProb t U o) = (t.M o * chanList p p' α (List.ofFn S) t.ρ).trace.re :=
    fun o => by rw [lawAvg_parProb, circChan_eq_chanList]
  have e2 : ∀ o, haarLaw (fun U => parProb t U o) = (t.M o * haarCE p p' α t.ρ).trace.re :=
    fun o => haarLaw_parProb p p' t o
  show (1 / 2 : ℝ) * ∑ o, |lawAvg S (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| ≤ θ
  simp only [e1, e2]
  exact hmain

/-- `a→_k(ν_S) ≤ θ` from the entropy bound in every sector `p + p' ≤ k`. -/
theorem aFwdLe_lawAvg_of_Drel {L : ℕ} (S : Fin L → Edge n) (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ p p', p + p' ≤ k → EntropyLe n q p p' (List.ofFn S) θ) : AFwdLe (lawAvg (q := q) S) k θ :=
  fun p p' hpp => parErrLe_lawAvg_of_Drel S p p' hθ (h p p' hpp)

/-- **Mirror case**: the parallel error of the inverse law of `S` from the entropy bound for the reversed edge
list. -/
theorem parErrLe_lawInvAvg_of_Drel {L : ℕ} (S : Fin L → Edge n) (p p' : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : EntropyLe n q p p' (List.ofFn S).reverse θ) : ParErrLe (lawInvAvg (q := q) S) p p' θ := by
  rw [lawInvAvg_eq_lawAvg_rev]
  refine parErrLe_lawAvg_of_Drel (rev S) p p' hθ ?_
  intro α _ _ ρ hρ hρpd
  rw [chanList_ofFn_rev]
  exact h α ρ hρ hρpd

/-- `a→_k(ν_S†) ≤ θ` from the entropy bound for the reversed edge list in every sector `p + p' ≤ k`. -/
theorem aFwdLe_lawInvAvg_of_Drel {L : ℕ} (S : Fin L → Edge n) (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ p p', p + p' ≤ k → EntropyLe n q p p' (List.ofFn S).reverse θ) :
    AFwdLe (lawInvAvg (q := q) S) k θ :=
  fun p p' hpp => parErrLe_lawInvAvg_of_Drel S p p' hθ (h p p' hpp)

/-- **The reduction in the form of `MiddleBrickwork`** (`Designs/Model/MiddleStatement.lean`). Let `0 ≤ θ`. Suppose
that, in every sector `p + p' ≤ k`, for every finite reference `α` and every positive definite state `ρ`:
* (forward) `σ = Φ_T(Φ_W ρ)` satisfies `D(σ ‖ E σ) ≤ 2θ²`, where `Φ_W = chanList (List.ofFn W)` and
  `Φ_T = chanList (List.ofFn T)`;
* (mirror) `σ = Φ_T^rev(Φ_W^rev ρ)` satisfies `D(σ ‖ E σ) ≤ 2θ²`, where `Φ_W^rev = chanList (List.ofFn W).reverse`
  and `Φ_T^rev = chanList (List.ofFn T).reverse`.
Then `a→_k(ν_{cat W T}) ≤ θ` and `a→_k(ν_{cat T W}†) ≤ θ`. -/
theorem middle_of_Drel {a b : ℕ} (W : Fin a → Edge n) (T : Fin b → Edge n) (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hF : ∀ p p', p + p' ≤ k → EntropyLe n q p p' (List.ofFn W ++ List.ofFn T) θ)
    (hB : ∀ p p', p + p' ≤ k → EntropyLe n q p p' ((List.ofFn W).reverse ++ (List.ofFn T).reverse) θ) :
    AFwdLe (lawAvg (q := q) (cat W T)) k θ ∧ AFwdLe (lawInvAvg (q := q) (cat T W)) k θ := by
  refine ⟨aFwdLe_lawAvg_of_Drel _ k hθ fun p p' hpp => ?_, aFwdLe_lawInvAvg_of_Drel _ k hθ fun p p' hpp => ?_⟩
  · have e : List.ofFn (cat W T) = List.ofFn W ++ List.ofFn T := List.ofFn_fin_append W T
    rw [e]; exact hF p p' hpp
  · have e : (List.ofFn (cat T W)).reverse = (List.ofFn W).reverse ++ (List.ofFn T).reverse := by
      rw [show List.ofFn (cat T W) = List.ofFn T ++ List.ofFn W from List.ofFn_fin_append T W,
        List.reverse_append]
    rw [e]; exact hB p p' hpp

/-- Unfolding `EntropyLe` for a concatenated list: the state is `Φ_{l'}(Φ_l ρ)`. -/
theorem entropyLe_append_iff {p p' : ℕ} (l l' : List (Edge n)) (θ : ℝ) :
    EntropyLe n q p p' (l ++ l') θ ↔
      ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
        ρ ∈ Rqc.stateSet (PReg n q p p' × α) → ρ.PosDef →
          Rqc.Drel (chanList p p' α l' (chanList p p' α l ρ))
            (haarCE p p' α (chanList p p' α l' (chanList p p' α l ρ))) ≤ 2 * θ ^ 2 := by
  unfold EntropyLe
  simp only [chanList_append]

/-! ## Entropy under gate twirls -/

section GateMono

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- Gate twirls do not decrease the von Neumann entropy. -/
theorem vnEntropy_le_chanList (l : List (Edge n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) : Rqc.vnEntropy ρ ≤ Rqc.vnEntropy (chanList p p' α l ρ) := by
  induction l generalizing ρ with
  | nil => exact le_rfl
  | cons e l ih =>
    have hE := isCondExp_gateCE (q := q) p p' α e
    rw [chanList_cons]
    refine (Rqc.vnEntropy_le_map _ hE.posSemidef hE.map_one hE.trace hρ htr).trans (ih (hE.posSemidef _ hρ) ?_)
    rw [hE.trace]
    exact htr

theorem Drel_haarCE_eq_vnEntropy_sub {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) = Rqc.vnEntropy (haarCE p p' α ρ) - Rqc.vnEntropy ρ :=
  (isCondExp_haarCE p p' α).Drel_eq_vnEntropy_sub' hρ htr

/-- `D(Φρ‖E Φρ) ≤ D(ρ‖Eρ)` for every composition `Φ` of gate twirls. -/
theorem Drel_haarCE_chanList_le (l : List (Edge n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α (chanList p p' α l ρ)) ≤ Rqc.Drel ρ (haarCE p p' α ρ) := by
  have hΦ := posSemidef_chanList p p' α l hρ
  have hΦt : (chanList p p' α l ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  rw [Drel_haarCE_eq_vnEntropy_sub p p' α hΦ hΦt, Drel_haarCE_eq_vnEntropy_sub p p' α hρ htr,
    haarCE_chanList]
  linarith [vnEntropy_le_chanList p p' α l hρ htr]

end GateMono

/-! ## Relative entropy to region twirls -/

section RegionMono

variable {p p' : ℕ}

/-- `D(σ‖E_S σ) ≤ D(σ‖E_T σ)` for `S ⊆ T`. -/
theorem Drel_regionCE_mono_sharp (hq : 1 ≤ q) {α : Type*} [Fintype α] [DecidableEq α] {S T : Finset (Fin n)}
    (hST : S ⊆ T) {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (regionCE p p' α S σ) ≤ Rqc.Drel σ (regionCE p p' α T σ) := by
  have hS := isCondExp_regionCE (n := n) (q := q) p p' α S
  have hT := isCondExp_regionCE (n := n) (q := q) p p' α T
  have h := hS.Drel_chain' σ (regionCE p p' α T σ)
  rw [regionCE_regionCE_of_subset p p' α hq hST] at h
  have h0 := Rqc.Drel_nonneg (hS.posDef hσ).posSemidef (hT.posDef hσ) (by rw [hS.trace]; exact htr)
    (by rw [hT.trace]; exact htr)
  linarith

end RegionMono

/-! ## Continuity of the relative entropy to the global twirl -/

section Cont

variable {p p' : ℕ}

/-- `ρ ↦ D(Φρ‖EΦρ)` is continuous on states (`D(Φρ‖EΦρ) = S(EΦρ) − S(Φρ)`), `Φ = chanList l`. -/
theorem continuousWithinAt_Drel_chanList (l : List (Edge n)) (α : Type) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    ContinuousWithinAt (fun σ => Rqc.Drel (chanList p p' α l σ) (haarCE p p' α (chanList p p' α l σ)))
      (Rqc.stateSet (PReg n q p p' × α)) ρ := by
  set Φ := chanList (q := q) p p' α l
  set E := haarCE (n := n) (q := q) p p' α
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hΦc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hEc : Continuous E := LinearMap.continuous_of_finiteDimensional E
  have hΦs : Set.MapsTo Φ (Rqc.stateSet _) (Rqc.stateSet _) := fun σ hσ => mem_stateSet_chanList p p' α l hσ
  have hEs : Set.MapsTo E (Rqc.stateSet _) (Rqc.stateSet _) := fun σ hσ =>
    ⟨hE.posSemidef σ hσ.1, by rw [hE.trace]; exact hσ.2⟩
  have hF : ContinuousOn (fun σ => Rqc.vnEntropy (E (Φ σ)) - Rqc.vnEntropy (Φ σ)) (Rqc.stateSet _) :=
    (Rqc.continuousOn_vnEntropy_stateSet.comp (hEc.comp hΦc).continuousOn (hEs.comp hΦs)).sub
      (Rqc.continuousOn_vnEntropy_stateSet.comp hΦc.continuousOn hΦs)
  have heq : ∀ σ ∈ Rqc.stateSet (PReg n q p p' × α),
      Rqc.Drel (Φ σ) (E (Φ σ)) = Rqc.vnEntropy (E (Φ σ)) - Rqc.vnEntropy (Φ σ) := fun σ hσ =>
    hE.Drel_eq_vnEntropy_sub' (hΦs hσ).1 (hΦs hσ).2
  exact (hF ρ hρ).congr heq (heq ρ hρ)

end Cont

end StrongKDesign
