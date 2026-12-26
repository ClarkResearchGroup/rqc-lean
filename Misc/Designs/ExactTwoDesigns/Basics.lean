import Designs.CutBounds.OneCutNorm
import Designs.TwoCopies.VoterReduction.MixedUnitary
import Misc.Designs.ExactTwoDesigns.Statement

/-!
# Exact strong 2-designs in one dimension: definitions and first facts

Definitions shared by the proofs of the theorems in `Statement.lean`, and the basic properties of the brickwork circuit
and its law.

* `braidLayer`, `braidAlt`: alternating layers of a word `T 0, T 1, …` in a monoid.
* `cutAvg`: the kernel of a Haar gate on a bond, acting on functions of a set of sites. `gateKer`: the kernel
  `1 - (q² + 1) b + (q² + 1) b · cutAvg` of a dressed gate. `layerKer`, `exactKer`: the products of these kernels over
  one layer and over the circuit `exactGates`.
* `lawTw`, `gateConj`: two copies of a random gate and of a fixed gate, acting on operators by conjugation.
* `chainCircuit_mem_unitary`, `continuous_chainCircuit`: the brickwork circuit is unitary and continuous in its gates.
* `chainLaw_eq_map`, `isProbabilityMeasure_chainLaw`: its law is the image of the law of the gates, and a probability
  measure.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Alternating words in a monoid -/

/-- The product of the `T i` with `i < m` and `i % 2 = r % 2`, in increasing order of `i`. -/
def braidLayer {M : Type*} [Monoid M] (T : ℕ → M) (m r : ℕ) : M :=
  (((List.range m).filter fun i => i % 2 = r % 2).map T).prod

/-- The product of the `k` layers `r, r + 1, …, r + k - 1`. -/
def braidAlt {M : Type*} [Monoid M] (T : ℕ → M) (m r k : ℕ) : M :=
  ((List.range k).map fun j => braidLayer T m (r + j)).prod

/-! ## Kernels on functions of a set of sites -/

/-- The kernel of a Haar gate on `e`, on functions of a set of sites. -/
def cutAvg (q : ℕ) (e : Edge n) : Module.End ℝ (Finset (Fin n) → ℂ) where
  toFun h S := if IsConflict S e then
    ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) • (h (S ∪ {e.1.1, e.1.2}) + h (S \ {e.1.1, e.1.2})) else h S
  map_add' h h' := by
    ext S
    simp only [Pi.add_apply]
    split_ifs
    · rw [← smul_add]; congr 1; ring
    · rfl
  map_smul' c h := by
    ext S
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [← smul_add, smul_comm]
    · rfl

/-- The kernel of a dressed gate on `e` with swap probability `b`. -/
def gateKer (q : ℕ) (b : ℝ) (e : Edge n) : Module.End ℝ (Finset (Fin n) → ℂ) :=
  (1 - ((q : ℝ) ^ 2 + 1) * b) • 1 + (((q : ℝ) ^ 2 + 1) * b) • cutAvg q e

/-- The kernel of layer `t` of `exactGates`, on the bonds `i % 2 = r`. -/
def layerKer (n q t r : ℕ) : Module.End ℝ (Finset (Fin n) → ℂ) :=
  (List.ofFn fun i : Fin (n - 1) => if i.1 % 2 = r then
    gateKer q (swapWeight q (crossGap n t i.1)) (pathEdge n i) else 1).prod

/-- The kernel of the circuit with the gates `exactGates`. The leftmost factor is layer `0`. -/
def exactKer (n q s : ℕ) : Module.End ℝ (Finset (Fin n) → ℂ) :=
  (List.ofFn fun t : Fin n => layerKer n q t.1 ((s + t.1) % 2)).prod

/-! ## Gates on two copies of the register -/

/-- Operators on two copies of the register. -/
abbrev TwoMat (n q : ℕ) := Matrix (Two n q) (Two n q) ℂ

/-- The average of `X ↦ R(g) X R(g)ᴴ` over the gate law `ν` on the edge `e`, in the sector `(2, 0)`. -/
def lawTw (ν : Measure (UG (Fin q × Fin q))) [IsProbabilityMeasure ν] (e : Edge n) : Module.End ℂ (TwoMat n q) :=
  Rqc.groupTwirl ν ((parRepA 2 0 Unit).comp (gateRep e))

/-- Conjugation with two copies of the gate `g` on `e`. -/
def gateConj (e : Edge n) (g : UG (Fin q × Fin q)) (X : TwoMat n q) : TwoMat n q :=
  (parRepA 2 0 Unit (gateRep e g) : TwoMat n q) * X * (parRepA 2 0 Unit (gateRep e g) : TwoMat n q)ᴴ

/-! ## The brickwork circuit is unitary and continuous -/

theorem chainGates_mem_unitary (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)) :
    chainGates r h ∈ unitaryGroup (Reg n q) ℂ := by
  unfold chainGates
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  by_cases hi : i.1 % 2 = r
  · simp only [ite_eq_left hi]
    exact Mixed.embedGate_mem_unitary (h i).2
  · simp only [ite_eq_right hi]
    exact one_mem _

theorem chainCircuit_mem_unitary {T : ℕ} (s : ℕ) (g : GateArray n q T) :
    chainCircuit s g ∈ unitaryGroup (Reg n q) ℂ := by
  unfold chainCircuit
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨t, rfl⟩ := hx
  exact chainGates_mem_unitary _ (g t)

theorem continuous_chainGates (r : ℕ) : Continuous (chainGates (n := n) (q := q) r) := by
  have h1 : ∀ h : Fin (n - 1) → UG (Fin q × Fin q), chainGates r h =
      ((List.finRange (n - 1)).map fun i => if i.1 % 2 = r then
        embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) else 1).prod := by
    intro h
    unfold chainGates
    rw [List.ofFn_eq_map]
  rw [show chainGates (n := n) (q := q) r = _ from funext h1]
  refine continuous_list_prod _ fun i _ => ?_
  show Continuous fun h : Fin (n - 1) → UG (Fin q × Fin q) => if i.1 % 2 = r then
    embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) else 1
  exact Continuous.if_const _
    ((continuous_embedGate (pathEdge n i)).comp (continuous_subtype_val.comp (continuous_apply i))) continuous_const

theorem continuous_chainCircuit {T : ℕ} (s : ℕ) : Continuous (chainCircuit (n := n) (q := q) (T := T) s) := by
  have h1 : ∀ g : GateArray n q T, chainCircuit s g =
      ((List.finRange T).reverse.map fun t => chainGates ((s + t.1) % 2) (g t)).prod := by
    intro g
    unfold chainCircuit
    rw [List.ofFn_eq_map, List.map_reverse]
  rw [show chainCircuit (n := n) (q := q) (T := T) s = _ from funext h1]
  refine continuous_list_prod _ fun t _ => ?_
  exact (continuous_chainGates ((s + t.1) % 2)).comp (continuous_apply t)

/-! ## The law of the circuit -/

/-- The circuit as an element of the unitary group depends continuously on the gates. -/
theorem continuous_chainCircuit_ug {T : ℕ} (s : ℕ) :
    Continuous fun g : GateArray n q T => (⟨chainCircuit s g, chainCircuit_mem_unitary s g⟩ : UG (Reg n q)) :=
  (continuous_chainCircuit s).subtype_mk _

theorem chainLaw_eq_map {T : ℕ} (s : ℕ) (P : Measure (GateArray n q T)) :
    chainLaw s P = P.map fun g => ⟨chainCircuit s g, chainCircuit_mem_unitary s g⟩ := by
  have he : MeasurableEmbedding (Subtype.val : UG (Reg n q) → Matrix (Reg n q) (Reg n q) ℂ) :=
    MeasurableEmbedding.subtype_coe (isClosed_unitary (R := Matrix (Reg n q) (Reg n q) ℂ)).measurableSet
  have h : P.map (chainCircuit s) =
      (P.map fun g => (⟨chainCircuit s g, chainCircuit_mem_unitary s g⟩ : UG (Reg n q))).map Subtype.val := by
    refine Eq.trans ?_ (Measure.map_map measurable_subtype_coe (continuous_chainCircuit_ug s).measurable).symm
    rfl
  rw [chainLaw, h, he.comap_map]

theorem isProbabilityMeasure_chainLaw {T : ℕ} (s : ℕ) (P : Measure (GateArray n q T)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (chainLaw s P) := by
  rw [chainLaw_eq_map]
  constructor
  rw [Measure.map_apply (continuous_chainCircuit_ug s).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]

end StrongKDesign
