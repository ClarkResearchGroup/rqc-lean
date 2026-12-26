import Designs.CutBounds.OneCutNorm
import Designs.KCopies.Averages.DisjointGates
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
* `map_ofFn_prod`, `continuous_ofFn_prod`, …: products of lists of the form `List.ofFn f`, in both orders.
* `layerGate`: one factor of a layer `chainGates`. The factors of a layer commute (`commute_layerGate`), so their order
  does not matter (`chainGates_eq_reverse`).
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

/-! ## Products of lists -/

section Lists

variable {M N : Type*} [Monoid M] [Monoid N] {m : ℕ}

theorem ofFn_reverse_prod_succ (f : Fin (m + 1) → M) :
    (List.ofFn f).reverse.prod = (List.ofFn fun i : Fin m => f i.succ).reverse.prod * f 0 := by
  rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]

theorem map_ofFn_prod (φ : M →* N) (g : Fin m → M) :
    φ (List.ofFn g).prod = (List.ofFn fun i => φ (g i)).prod := by
  rw [map_list_prod, List.map_ofFn]
  rfl

theorem map_ofFn_reverse_prod (φ : M →* N) (g : Fin m → M) :
    φ (List.ofFn g).reverse.prod = (List.ofFn fun i => φ (g i)).reverse.prod := by
  rw [map_list_prod, List.map_reverse, List.map_ofFn]
  rfl

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace M] [ContinuousMul M] {F : Fin m → X → M}

theorem continuous_ofFn_prod (hF : ∀ i, Continuous (F i)) : Continuous fun x => (List.ofFn fun i => F i x).prod := by
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod _ fun i _ => hF i

theorem continuous_ofFn_reverse_prod (hF : ∀ i, Continuous (F i)) :
    Continuous fun x => (List.ofFn fun i => F i x).reverse.prod := by
  simp only [List.ofFn_eq_map, ← List.map_reverse]
  exact continuous_list_prod _ fun i _ => hF i

end Lists

/-! ## Alternating words in a monoid -/

/-- The product of the `T i` with `i < m` and `i % 2 = r % 2`, in increasing order of `i`. -/
def braidLayer {M : Type*} [Monoid M] (T : ℕ → M) (m r : ℕ) : M :=
  (((List.range m).filter fun i => i % 2 = r % 2).map T).prod

/-- The product of the `k` layers `r, r + 1, …, r + k - 1`. -/
def braidAlt {M : Type*} [Monoid M] (T : ℕ → M) (m r k : ℕ) : M :=
  ((List.range k).map fun j => braidLayer T m (r + j)).prod

/-! ## Kernels on functions of a set of sites -/

theorem not_isConflict_union_ends (S : Finset (Fin n)) (e : Edge n) : ¬ IsConflict (S ∪ {e.1.1, e.1.2}) e := by
  simp [IsConflict]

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

/-! ## One layer -/

/-- The gate `u` on the bond `i` if this bond belongs to the layer `r`, otherwise the identity. -/
def layerGate (r : ℕ) (i : Fin (n - 1)) (u : UG (Fin q × Fin q)) : Matrix (Reg n q) (Reg n q) ℂ :=
  if i.1 % 2 = r then embedGate (pathEdge n i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) else 1

theorem chainGates_eq (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)) :
    chainGates r h = (List.ofFn fun i => layerGate r i (h i)).prod := rfl

theorem continuous_layerGate (r : ℕ) (i : Fin (n - 1)) : Continuous (layerGate (q := q) r i) :=
  Continuous.if_const _ ((continuous_embedGate (pathEdge n i)).comp continuous_subtype_val) continuous_const

theorem not_touches_pathEdge {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    ¬ Touches (pathEdge n i) (pathEdge n j) := by
  simp only [not_touches_iff, pathEdge, ne_eq, Fin.mk.injEq]
  omega

/-- The gates of one layer commute. -/
theorem commute_layerGate {r : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) (u v : UG (Fin q × Fin q)) :
    Commute (layerGate r i u) (layerGate r j v) := by
  have h := Fin.val_ne_of_ne hij
  unfold layerGate
  split_ifs
  · exact embedGate_comm (not_touches_pathEdge (by omega)) _ _
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

/-- The gates of a layer may be multiplied in the opposite order. -/
theorem chainGates_eq_reverse (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)) :
    chainGates r h = (List.ofFn fun i => layerGate r i (h i)).reverse.prod :=
  (List.reverse_perm _).symm.prod_eq' (List.pairwise_ofFn.2 fun _ _ hij => commute_layerGate hij.ne _ _)

/-! ## The brickwork circuit is unitary and continuous -/

theorem chainGates_mem_unitary (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)) :
    chainGates r h ∈ unitaryGroup (Reg n q) ℂ := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  split_ifs
  · exact Mixed.embedGate_mem_unitary (h i).2
  · exact one_mem _

theorem chainCircuit_mem_unitary {T : ℕ} (s : ℕ) (g : GateArray n q T) :
    chainCircuit s g ∈ unitaryGroup (Reg n q) ℂ := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx)
  exact chainGates_mem_unitary _ (g t)

theorem continuous_chainGates (r : ℕ) : Continuous (chainGates (n := n) (q := q) r) :=
  continuous_ofFn_prod fun i => (continuous_layerGate r i).comp (continuous_apply i)

theorem continuous_chainCircuit {T : ℕ} (s : ℕ) : Continuous (chainCircuit (n := n) (q := q) (T := T) s) :=
  continuous_ofFn_reverse_prod fun t => (continuous_chainGates ((s + t.1) % 2)).comp (continuous_apply t)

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
  infer_instance

end StrongKDesign
