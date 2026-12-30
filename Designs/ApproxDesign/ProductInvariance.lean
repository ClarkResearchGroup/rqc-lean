import Designs.Model.TwoQueries.CircuitTwirl
import Designs.Operational.Strong
import Results.Definitions.AdditiveError

/-!
# Random circuits are invariant under products of single-site unitaries

* `productInvariant_haar`, `productInvariant_circuitLaw`: Haar measure is invariant under products of
  single-site unitaries (`ProductInvariant`), and so is the law of a
  circuit of Haar-random gates in which every site is touched.
* `exists_local_oneDesign`: products of single-site unitaries contain a unitary 1-design, the Pauli strings.

For circuits, the factor `v i ⊗ v j` of a product `⨂ᵢ vᵢ` is absorbed in the last gate (on the left) or in the first
gate (on the right), which acts on the sites `i, j`. The remaining factors commute with that gate and are absorbed in
the other gates (`exists_siteProduct_mul_circuit`, `exists_circuit_mul_siteProduct`). So the product multiplies every
gate by a fixed unitary, which does not change Haar measure.

`LocallyInvariant` (`Designs/Operational/Coherent/LocalInvariance.lean`) is the same property for a unitary on one site.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar Reg Edge EveryTouched PString circuit circuit_cons circuit_snoc embedGate embedGate_apply
  embedGate_mul gateMeasure prod_split sum_agree_off sum_agree_off' upd upd_fst upd_off upd_snd)

variable {n q : ℕ}

/-- Haar measure is invariant under all unitaries, in particular under products of single-site ones. -/
theorem productInvariant_haar : ProductInvariant (haar (Reg n q)) := fun _ V _ =>
  ⟨map_mul_left_eq_self (Rqc.haarι (Reg n q)) V, map_mul_right_eq_self (Rqc.haarι (Reg n q)) V⟩

/-! ## A product of single-site operators and one gate -/

/-- The factors of a product of single-site unitaries off the edge `e`. -/
def offEdge (e : Edge n) (v : Fin n → UG (Fin q)) : Fin n → UG (Fin q) :=
  fun k => if k = e.1.1 ∨ k = e.1.2 then 1 else v k

/-- The factors of a product of single-site unitaries on the edge `e`, as a gate. -/
def onEdge (e : Edge n) (v : Fin n → UG (Fin q)) : UG (Fin q × Fin q) :=
  ⟨(v e.1.1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (v e.1.2 : Matrix (Fin q) (Fin q) ℂ),
    kronecker_mem_unitary (v e.1.1).2 (v e.1.2).2⟩

/-- The tensor product `⨂ᵢ vᵢ` as a matrix on the register. -/
abbrev siteProduct (v : Fin n → UG (Fin q)) : Matrix (Reg n q) (Reg n q) ℂ :=
  Rqc.regKron fun i => (v i : Matrix (Fin q) (Fin q) ℂ)

/-- The entries of a product off the edge `e`: the identity on `e`, and the factors `v k` elsewhere. -/
theorem siteProduct_offEdge_apply (e : Edge n) (v : Fin n → UG (Fin q)) (x y : Reg n q) :
    siteProduct (offEdge e v) x y = if (x e.1.1, x e.1.2) = (y e.1.1, y e.1.2) then
      ∏ k, (if k = e.1.1 ∨ k = e.1.2 then 1 else (v k : Matrix (Fin q) (Fin q) ℂ) (x k) (y k)) else 0 := by
  have h : ∏ k, (if k = e.1.1 ∨ k = e.1.2 then 1 else (offEdge e v k : Matrix (Fin q) (Fin q) ℂ) (x k) (y k)) =
      ∏ k, (if k = e.1.1 ∨ k = e.1.2 then 1 else (v k : Matrix (Fin q) (Fin q) ℂ) (x k) (y k)) :=
    Finset.prod_congr rfl fun k _ => by by_cases hk : k = e.1.1 ∨ k = e.1.2 <;> simp [offEdge, hk]
  simp only [siteProduct, Rqc.regKron, of_apply]
  rw [prod_split (e := e), h]
  by_cases h1 : x e.1.1 = y e.1.1 <;> by_cases h2 : x e.1.2 = y e.1.2 <;> simp [offEdge, one_apply, h1, h2]

/-- The factors off the edge `e` do not see the row values on `e`. -/
theorem prod_off_upd_left (e : Edge n) (v : Fin n → UG (Fin q)) (x y : Reg n q) (a : Fin q × Fin q) :
    ∏ k, (if k = e.1.1 ∨ k = e.1.2 then 1 else (v k : Matrix (Fin q) (Fin q) ℂ) (upd e x a k) (y k)) =
    ∏ k, (if k = e.1.1 ∨ k = e.1.2 then 1 else (v k : Matrix (Fin q) (Fin q) ℂ) (x k) (y k)) := by
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · rw [upd_off x a (fun h => hk (.inl h)) fun h => hk (.inr h)]

/-- The factors off the edge `e` do not see the column values on `e`. -/
theorem prod_off_upd_right (e : Edge n) (v : Fin n → UG (Fin q)) (x y : Reg n q) (a : Fin q × Fin q) :
    ∏ k, (if k = e.1.1 ∨ k = e.1.2 then 1 else (v k : Matrix (Fin q) (Fin q) ℂ) (x k) (upd e y a k)) =
    ∏ k, (if k = e.1.1 ∨ k = e.1.2 then 1 else (v k : Matrix (Fin q) (Fin q) ℂ) (x k) (y k)) := by
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · rw [upd_off y a (fun h => hk (.inl h)) fun h => hk (.inr h)]

/-- The entries of a gate on `e` times a product off `e`. -/
theorem embedGate_mul_siteProduct_apply (e : Edge n) (v : Fin n → UG (Fin q))
    (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg n q) :
    (embedGate e A * siteProduct (offEdge e v)) x y = A (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) *
      ∏ k, (if k = e.1.1 ∨ k = e.1.2 then 1 else (v k : Matrix (Fin q) (Fin q) ℂ) (x k) (y k)) := by
  rw [mul_apply]
  simp only [embedGate_apply, ite_mul, zero_mul]
  rw [sum_agree_off x]
  simp only [siteProduct_offEdge_apply, prod_off_upd_left, upd_fst, upd_snd, mul_ite, mul_zero, Prod.mk.eta,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Single-site unitaries off the edge `e` commute with every gate on `e`. -/
theorem siteProduct_mul_embedGate (e : Edge n) (v : Fin n → UG (Fin q))
    (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    siteProduct (offEdge e v) * embedGate e A = embedGate e A * siteProduct (offEdge e v) := by
  ext x y
  rw [embedGate_mul_siteProduct_apply, mul_apply]
  simp only [embedGate_apply, mul_ite, mul_zero]
  rw [sum_agree_off' y]
  simp only [siteProduct_offEdge_apply, prod_off_upd_right, upd_fst, upd_snd, ite_mul, zero_mul, Prod.mk.eta,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact mul_comm _ _

/-- `⨂ᵢ vᵢ` is a gate on the edge `e` times a product off `e`. -/
theorem siteProduct_eq_embedGate_mul (e : Edge n) (v : Fin n → UG (Fin q)) :
    siteProduct v = embedGate e (onEdge e v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) *
      siteProduct (offEdge e v) := by
  ext x y
  rw [embedGate_mul_siteProduct_apply]
  simp only [siteProduct, Rqc.regKron, of_apply, onEdge, kroneckerMap_apply]
  exact prod_split _

/-! ## Circuits absorb products of single-site unitaries -/

theorem siteProduct_eq_one {v : Fin n → UG (Fin q)} (hv : ∀ k, v k = 1) : siteProduct v = 1 := by
  simp only [siteProduct, hv, OneMemClass.coe_one]
  exact Rqc.regKron_one

/-- A product of single-site unitaries on touched sites, applied after the circuit, multiplies every gate on the left
by a fixed unitary. -/
theorem exists_siteProduct_mul_circuit {L : ℕ} (S : Fin L → Edge n) (v : Fin n → UG (Fin q))
    (hv : ∀ k, (∀ i, ¬((S i).1.1 = k ∨ (S i).1.2 = k)) → v k = 1) :
    ∃ c : Fin L → UG (Fin q × Fin q), ∀ g, siteProduct v * circuit S g = circuit S (c * g) := by
  induction L generalizing v with
  | zero => exact ⟨1, fun g => by rw [siteProduct_eq_one fun k => hv k fun i => i.elim0, Matrix.one_mul, one_mul]⟩
  | succ L ih =>
    set e := S (Fin.last L) with he
    obtain ⟨c, hc⟩ := ih (fun k => S k.castSucc) (offEdge e v) fun k hk => by
      by_cases h : k = e.1.1 ∨ k = e.1.2
      · simp [offEdge, h]
      · rw [offEdge, ite_eq_right h]
        exact hv k (Fin.lastCases (fun h' => h (h'.imp Eq.symm Eq.symm)) hk)
    refine ⟨Fin.snoc c (onEdge e v), fun g => ?_⟩
    have hg : (Fin.snoc c (onEdge e v) : Fin (L + 1) → UG (Fin q × Fin q)) * g =
        Fin.snoc (c * Fin.init g) (onEdge e v * g (Fin.last L)) := by
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [Fin.init]
    rw [hg, circuit_snoc, ← hc, ← Fin.snoc_init_self g, circuit_snoc, ← he,
      siteProduct_eq_embedGate_mul e v, Matrix.mul_assoc, ← Matrix.mul_assoc (siteProduct _),
      siteProduct_mul_embedGate, Fin.snoc_last, Fin.init_snoc, Submonoid.coe_mul, ← embedGate_mul]
    simp only [Matrix.mul_assoc]

/-- A product of single-site unitaries on touched sites, applied before the circuit, multiplies every gate on the right
by a fixed unitary. -/
theorem exists_circuit_mul_siteProduct {L : ℕ} (S : Fin L → Edge n) (v : Fin n → UG (Fin q))
    (hv : ∀ k, (∀ i, ¬((S i).1.1 = k ∨ (S i).1.2 = k)) → v k = 1) :
    ∃ c : Fin L → UG (Fin q × Fin q), ∀ g, circuit S g * siteProduct v = circuit S (g * c) := by
  induction L generalizing v with
  | zero => exact ⟨1, fun g => by rw [siteProduct_eq_one fun k => hv k fun i => i.elim0, Matrix.mul_one, mul_one]⟩
  | succ L ih =>
    set e := S 0 with he
    obtain ⟨c, hc⟩ := ih (fun k => S k.succ) (offEdge e v) fun k hk => by
      by_cases h : k = e.1.1 ∨ k = e.1.2
      · simp [offEdge, h]
      · rw [offEdge, ite_eq_right h]
        exact hv k (Fin.cases (fun h' => h (h'.imp Eq.symm Eq.symm)) hk)
    refine ⟨Fin.cons (onEdge e v) c, fun g => ?_⟩
    have hg : g * (Fin.cons (onEdge e v) c : Fin (L + 1) → UG (Fin q × Fin q)) =
        Fin.cons (g 0 * onEdge e v) (Fin.tail g * c) := by
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp [Fin.tail]
    rw [hg, circuit_cons, ← hc, ← Fin.cons_self_tail g, circuit_cons, ← he,
      siteProduct_eq_embedGate_mul e v, Matrix.mul_assoc, ← Matrix.mul_assoc (embedGate _ _),
      embedGate_mul, ← siteProduct_mul_embedGate, Fin.cons_zero, Fin.tail_cons, Submonoid.coe_mul]
    simp only [Matrix.mul_assoc]

/-- If a map of the unitary group acts on circuits as a measure-preserving map of the gates, it preserves the law of the
circuit. -/
private theorem map_circuitLaw_eq' {L : ℕ} {S : Fin L → Edge n} {F : UG (Reg n q) → UG (Reg n q)} (hF : Measurable F)
    {φ : (Fin L → UG (Fin q × Fin q)) → Fin L → UG (Fin q × Fin q)} (hφ : Measurable φ)
    (hμ : (gateMeasure q L).map φ = gateMeasure q L)
    (h : ∀ g, F (circuitUnitary S g) = circuitUnitary S (φ g)) : (circuitLaw q S).map F = circuitLaw q S := by
  have hS := (continuous_circuitUnitary (q := q) S).measurable
  have hc : F ∘ circuitUnitary S = circuitUnitary S ∘ φ := funext h
  rw [circuitLaw_eq_map, Measure.map_map hF hS, hc, ← Measure.map_map hS hφ, hμ]

/-- A circuit of Haar-random gates in which every site is touched is invariant under single-site unitaries. -/
theorem productInvariant_circuitLaw {L : ℕ} {S : Fin L → Edge n} (hS : EveryTouched S) :
    ProductInvariant (circuitLaw q S) := by
  intro v V hV
  have hv : ∀ k, (∀ i, ¬((S i).1.1 = k ∨ (S i).1.2 = k)) → v k = 1 := fun k hk =>
    ((hS k).elim fun i hi => hk i hi).elim
  obtain ⟨c, hc⟩ := exists_siteProduct_mul_circuit S v hv
  obtain ⟨c', hc'⟩ := exists_circuit_mul_siteProduct S v hv
  have hl : ∀ a : UG (Fin q × Fin q), (haar (Fin q × Fin q)).map (a * ·) = haar (Fin q × Fin q) :=
    map_mul_left_eq_self (Rqc.haarι (Fin q × Fin q))
  have hr : ∀ a : UG (Fin q × Fin q), (haar (Fin q × Fin q)).map (· * a) = haar (Fin q × Fin q) :=
    map_mul_right_eq_self (Rqc.haarι (Fin q × Fin q))
  constructor
  · refine map_circuitLaw_eq' (φ := (c * ·)) (continuous_const_mul V).measurable (continuous_const_mul c).measurable ?_
      fun g => Subtype.ext ?_
    · exact (measurePreserving_pi _ _ fun i => ⟨(continuous_const_mul (c i)).measurable, hl (c i)⟩).map_eq
    · exact (congrArg (· * circuit S g) hV).trans (hc g)
  · refine map_circuitLaw_eq' (φ := (· * c')) (continuous_mul_const V).measurable (continuous_mul_const c').measurable ?_
      fun g => Subtype.ext ?_
    · exact (measurePreserving_pi _ _ fun i => ⟨(continuous_mul_const (c' i)).measurable, hr (c' i)⟩).map_eq
    · exact (congrArg (circuit S g * ·) hV).trans (hc' g)

/-! ## The Pauli strings -/

/-- The Pauli strings are products of single-site unitaries, and averaging over them replaces `A` by its trace. -/
theorem exists_local_oneDesign (hq : 1 ≤ q) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (v : κ → Fin n → UG (Fin q)) (V : κ → UG (Reg n q)),
      (∀ j, (V j : Matrix (Reg n q) (Reg n q) ℂ) =
        Matrix.of fun x y => ∏ i, (v j i : Matrix (Fin q) (Fin q) ℂ) (x i) (y i)) ∧
      ∀ A : Matrix (Reg n q) (Reg n q) ℂ,
        ∑ j, (V j : Matrix (Reg n q) (Reg n q) ℂ) * A * (V j : Matrix (Reg n q) (Reg n q) ℂ)ᴴ =
          ((Fintype.card κ : ℂ) / Fintype.card (Reg n q) * A.trace) • (1 : Matrix (Reg n q) (Reg n q) ℂ) := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨PString n q, inferInstance, inferInstance, fun s i => ⟨_, Rqc.weyl_mem_unitary (s i)⟩,
    fun s => ⟨_, Rqc.pauliStr_mem_unitary s⟩, fun s => rfl, fun A => ?_⟩
  have hq0 : (q : ℂ) ≠ 0 := NeZero.ne _
  have hcard : (Fintype.card (PString n q) : ℂ) / Fintype.card (Reg n q) = (q : ℂ) ^ n := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, mul_pow]
    exact mul_div_cancel_right₀ _ (pow_ne_zero n hq0)
  rw [hcard]
  exact Rqc.sum_pauliStr_mul_mul_conjTranspose A

end ApproxDesign
