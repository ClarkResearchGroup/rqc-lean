import Designs.CutBounds.LightCone
import Designs.Model.RandomEdgeErrors
import Designs.Operational.Strong
import Misc.Designs.ExactTwoDesigns.Basics

/-!
# One-dimensional brickwork: `n - 2` layers are never a strong 2-design

An operator that acts only on the first site has spread to at most `T + 1` sites after `T` layers of brickwork. If
`T ≤ n - 2`, it is still trivial at the last site, for every choice of the gates. The test `ConeLower.coneTest` detects
this with probability `1`, and accepts a Haar random unitary with probability at most `1/q`.

* `isTriv_chainGates`, `isTriv_chainCircuit`: one layer, and `T` layers, spread an operator by one site, and by `T`
  sites.
* `exactBrickworkLower`: the error is at least `1 - 1/q`, for every joint law of the gates.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The light cone -/

/-- Conjugation by the product of the matrices `f 0, f 1, …`, where `f i` is a unitary on the sites `b + i` and
`b + i + 1`. If `A` is trivial beyond the site `c`, the result is `A` itself if `c < b`, and it is always trivial beyond
`c + 1`. -/
private theorem conj_ofFn_prod {c : ℕ} {A : Matrix (Reg n q) (Reg n q) ℂ}
    (hA : ∀ z : Fin n, c < z.1 → ConeLower.IsTriv z A) :
    ∀ (m b : ℕ) (f : Fin m → Matrix (Reg n q) (Reg n q) ℂ),
      (∀ (i : Fin m) (z : Fin n), z.1 ≠ b + i.1 → z.1 ≠ b + i.1 + 1 →
        ConeLower.IsTriv z (f i) ∧ ConeLower.IsTriv z (f i)ᴴ) →
      (∀ (i : Fin m) (B : Matrix (Reg n q) (Reg n q) ℂ), (∀ z : Fin n, b + i.1 ≤ z.1 → ConeLower.IsTriv z B) →
        f i * B * (f i)ᴴ = B) →
      (c < b → (List.ofFn f).prod * A * ((List.ofFn f).prod)ᴴ = A) ∧
        ∀ z : Fin n, c + 1 < z.1 → ConeLower.IsTriv z ((List.ofFn f).prod * A * ((List.ofFn f).prod)ᴴ) := by
  intro m
  induction m with
  | zero =>
    intro b f _ _
    have h1 : (List.ofFn f).prod * A * ((List.ofFn f).prod)ᴴ = A := by
      rw [List.ofFn_zero, List.prod_nil, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [h1]
    exact ⟨fun _ => rfl, fun z hz => hA z (by omega)⟩
  | succ m ih =>
    intro b f hf1 hf2
    have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
    have hs : ∀ i : Fin m, (i.succ : ℕ) = i.1 + 1 := fun _ => rfl
    obtain ⟨ih1, ih2⟩ := ih (b + 1) (fun i => f i.succ)
      (fun i z hz hz' => hf1 i.succ z (by have := hs i; omega) (by have := hs i; omega))
      (fun i B hB => hf2 i.succ B fun z hz => hB z (by have := hs i; omega))
    have hassoc : (List.ofFn f).prod * A * ((List.ofFn f).prod)ᴴ =
        f 0 * ((List.ofFn fun i : Fin m => f i.succ).prod * A * ((List.ofFn fun i : Fin m => f i.succ).prod)ᴴ) *
          (f 0)ᴴ := by
      rw [List.ofFn_succ, List.prod_cons, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    have hfst : c < b → f 0 * ((List.ofFn fun i : Fin m => f i.succ).prod * A *
        ((List.ofFn fun i : Fin m => f i.succ).prod)ᴴ) * (f 0)ᴴ = A := by
      intro hc
      rw [ih1 (by omega)]
      exact hf2 0 A fun z hz => hA z (by omega)
    refine ⟨hfst, fun z hz => ?_⟩
    by_cases hc : c < b
    · rw [hfst hc]
      exact hA z (by omega)
    · obtain ⟨t1, t2⟩ := hf1 0 z (by omega) (by omega)
      exact (t1.mul (ih2 z hz)).mul t2

/-- One layer of brickwork spreads an operator by at most one site. -/
theorem isTriv_chainGates (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)) {A : Matrix (Reg n q) (Reg n q) ℂ} {c : ℕ}
    (hA : ∀ z : Fin n, c < z.1 → ConeLower.IsTriv z A) (z : Fin n) (hz : c + 1 < z.1) :
    ConeLower.IsTriv z (chainGates r h * A * (chainGates r h)ᴴ) := by
  have hv1 : ∀ i : Fin (n - 1), (pathEdge n i).1.1.1 = i.1 := fun _ => rfl
  have hv2 : ∀ i : Fin (n - 1), (pathEdge n i).1.2.1 = i.1 + 1 := fun _ => rfl
  unfold chainGates
  refine (conj_ofFn_prod hA (n - 1) 0 (fun i : Fin (n - 1) => if i.1 % 2 = r then
    embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) else 1) ?_ ?_).2 z hz
  · intro i w hw hw'
    by_cases hi : i.1 % 2 = r
    · have e1 : w ≠ (pathEdge n i).1.1 := fun e => by
        have e' := congrArg Fin.val e
        have := hv1 i
        omega
      have e2 : w ≠ (pathEdge n i).1.2 := fun e => by
        have e' := congrArg Fin.val e
        have := hv2 i
        omega
      simp only [ite_eq_left hi]
      refine ⟨ConeLower.isTriv_embedGate e1 e2 _, ?_⟩
      rw [conjTranspose_embedGate]
      exact ConeLower.isTriv_embedGate e1 e2 _
    · simp only [ite_eq_right hi, Matrix.conjTranspose_one]
      exact ⟨fun _ => Commute.one_right _, fun _ => Commute.one_right _⟩
  · intro i B hB
    by_cases hi : i.1 % 2 = r
    · simp only [ite_eq_left hi]
      have t1 : ConeLower.IsTriv (pathEdge n i).1.1 B := hB _ (by have := hv1 i; omega)
      have t2 : ConeLower.IsTriv (pathEdge n i).1.2 B := hB _ (by have := hv2 i; omega)
      have hc : embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * B =
          B * embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :=
        (ConeLower.commute_embedGate t1 t2 _).eq
      have hu : embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) *
          (embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))ᴴ = 1 :=
        (Unitary.mem_iff.1 (Mixed.embedGate_mem_unitary (h i).2)).2
      rw [hc, Matrix.mul_assoc, hu, Matrix.mul_one]
    · simp only [ite_eq_right hi]
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The first layer of a brickwork circuit, split off. -/
private theorem chainCircuit_split {T : ℕ} (s : ℕ) (g : GateArray n q (T + 1)) :
    chainCircuit s g = chainCircuit (s + 1) (fun t : Fin T => g t.succ) * chainGates (s % 2) (g 0) := by
  have h1 : chainCircuit s g =
      (List.ofFn fun t : Fin (T + 1) => chainGates ((s + t.1) % 2) (g t)).reverse.prod := rfl
  have h2 : (fun t : Fin T => chainGates ((s + t.succ.1) % 2) (g t.succ)) =
      fun t : Fin T => chainGates ((s + 1 + t.1) % 2) (g t.succ) := by
    funext t
    have h : (s + t.succ.1) % 2 = (s + 1 + t.1) % 2 := by
      have ht : t.succ.1 = t.1 + 1 := rfl
      omega
    rw [h]
  have h3 : chainGates ((s + ((0 : Fin (T + 1)) : ℕ)) % 2) (g 0) = chainGates (s % 2) (g 0) := by
    have h : (s + ((0 : Fin (T + 1)) : ℕ)) % 2 = s % 2 := by
      have h0 : ((0 : Fin (T + 1)) : ℕ) = 0 := rfl
      omega
    rw [h]
  rw [h1, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
  refine (congrArg₂ (fun (F : Fin T → Matrix (Reg n q) (Reg n q) ℂ) (M : Matrix (Reg n q) (Reg n q) ℂ) =>
    (List.ofFn F).reverse.prod * M) h2 h3).trans ?_
  rfl

private theorem isTriv_chainCircuit_aux : ∀ (T s c : ℕ) (g : GateArray n q T) (A : Matrix (Reg n q) (Reg n q) ℂ),
    (∀ z : Fin n, c < z.1 → ConeLower.IsTriv z A) → ∀ z : Fin n, c + T < z.1 →
      ConeLower.IsTriv z (chainCircuit s g * A * (chainCircuit s g)ᴴ) := by
  intro T
  induction T with
  | zero =>
    intro s c g A hA z hz
    have h1 : chainCircuit s g = 1 := by
      unfold chainCircuit
      rw [List.ofFn_zero, List.reverse_nil, List.prod_nil]
    rw [h1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact hA z (by omega)
  | succ T ih =>
    intro s c g A hA z hz
    have h1 : chainCircuit s g * A * (chainCircuit s g)ᴴ =
        chainCircuit (s + 1) (fun t : Fin T => g t.succ) *
          (chainGates (s % 2) (g 0) * A * (chainGates (s % 2) (g 0))ᴴ) *
          (chainCircuit (s + 1) (fun t : Fin T => g t.succ))ᴴ := by
      rw [chainCircuit_split, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1]
    exact ih (s + 1) (c + 1) (fun t : Fin T => g t.succ) _
      (fun w hw => isTriv_chainGates (s % 2) (g 0) hA w hw) z (by omega)

/-- `T` layers of brickwork spread an operator by at most `T` sites. -/
theorem isTriv_chainCircuit {T : ℕ} (s : ℕ) (g : GateArray n q T) {A : Matrix (Reg n q) (Reg n q) ℂ} {c : ℕ}
    (hA : ∀ z : Fin n, c < z.1 → ConeLower.IsTriv z A) (z : Fin n) (hz : c + T < z.1) :
    ConeLower.IsTriv z (chainCircuit s g * A * (chainCircuit s g)ᴴ) :=
  isTriv_chainCircuit_aux T s c g A hA z hz

/-! ## The error -/

/-- An average over the law of the circuit is an average over the gates. -/
private theorem measureLaw_chainLaw {T : ℕ} (s : ℕ) (P : Measure (GateArray n q T))
    {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    ApproxDesign.measureLaw (chainLaw s P) f = ∫ g, f (chainCircuit s g) ∂P := by
  show ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂chainLaw s P = _
  rw [chainLaw_eq_map]
  exact integral_map (continuous_chainCircuit_ug s).measurable.aemeasurable
    (hf.comp continuous_subtype_val).aestronglyMeasurable

/-- **Brickwork with at most `n - 2` layers has strong 2-design error at least `1 - 1/q`**, for every joint law of the
gates. -/
theorem exactBrickworkLower : ExactBrickworkLower := by
  intro n q s T P ε hq hT hP hdes
  have : NeZero q := ⟨by omega⟩
  have hν : IsProbabilityMeasure (chainLaw s P) := isProbabilityMeasure_chainLaw s P
  have hne : Nonempty (Reg n q) := nonempty_reg (by omega)
  have herr : ParErrLe (ApproxDesign.measureLaw (chainLaw s P)) 1 1 ε :=
    aFwdLe_of_sErrLe ((ApproxDesign.isStrongDesign_iff_sErrLe (chainLaw s P) 2 ε).1 hdes) 1 1 (by norm_num)
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨n - 1, by omega⟩
  have hx : x.1 = 0 := rfl
  have hy : y.1 = n - 1 := rfl
  have hP1 : pauli (ConeLower.zAt hq x) * (pauli (ConeLower.zAt hq x))ᴴ = 1 := Rqc.pauliStr_mul_conjTranspose_self _
  set t := ConeLower.coneTest (pauli (ConeLower.zAt hq x)) hP1 y
  -- the circuit passes the test for every choice of the gates
  have hA : ∀ z : Fin n, 0 < z.1 → ConeLower.IsTriv z (pauli (ConeLower.zAt hq x)) := by
    intro z hz
    refine ConeLower.isTriv_zAt hq x z fun h => ?_
    have h' := congrArg Fin.val (Finset.mem_singleton.1 h)
    omega
  have hg1 : ∀ g : GateArray n q T, parProb t (chainCircuit s g) true = 1 := fun g =>
    ConeLower.parProb_coneTest_of_isTriv hP1 (chainCircuit_mem_unitary s g)
      (isTriv_chainCircuit s g hA y (by omega))
  have hg0 : ∀ g : GateArray n q T, parProb t (chainCircuit s g) false = 0 := fun g => by
    have h1 : parProb t (chainCircuit s g) true + parProb t (chainCircuit s g) false = 1 :=
      ConeLower.sum_parProb_coneTest hP1 y (chainCircuit_mem_unitary s g)
    have h2 := hg1 g
    linarith
  have hlaw : ∀ (o : Bool) (v : ℝ), (∀ g : GateArray n q T, parProb t (chainCircuit s g) o = v) →
      ApproxDesign.measureLaw (chainLaw s P) (fun U => parProb t U o) = v := by
    intro o v hv
    have hc : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => parProb t U o :=
      continuous_parProb t (Ψ := fun U : Matrix (Reg n q) (Reg n q) ℂ => U) continuous_id o
    rw [measureLaw_chainLaw s P hc]
    simp only [hv]
    simp
  have hc1 := hlaw true 1 hg1
  have hc0 := hlaw false 0 hg0
  -- a Haar random unitary passes with probability at most `1/q`
  have hhaar : haarLaw (fun U => parProb t U true) + haarLaw (fun U => parProb t U false) = 1 := by
    have hU : ∀ U : UG (Reg n q), parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) true +
        parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) false = 1 := fun U =>
      ConeLower.sum_parProb_coneTest hP1 y (SetLike.coe_mem U)
    unfold haarLaw
    rw [← integral_add (integrable_haar_of_continuous (continuous_parProb t continuous_subtype_val true))
      (integrable_haar_of_continuous (continuous_parProb t continuous_subtype_val false))]
    simp only [hU]
    simp
  have hH : haarLaw (fun U => parProb t U true) ≤ 1 / q :=
    ConeLower.haarLaw_coneTest_le hq (ConeLower.zAt_ne_zero hq x) hP1 y
  have htv := Graphical.sub_le_tv (fun o => ApproxDesign.measureLaw (chainLaw s P) fun U => parProb t U o)
    (fun o => haarLaw fun U => parProb t U o)
    (by simp only [Fintype.sum_bool]; rw [hc1, hc0, hhaar, add_zero]) (fun o => o = true)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_zero] at htv
  have herr' : tv (fun o => ApproxDesign.measureLaw (chainLaw s P) fun U => parProb t U o)
      (fun o => haarLaw fun U => parProb t U o) ≤ ε := herr Unit Bool t
  rw [hc1] at htv
  linarith

end StrongKDesign
