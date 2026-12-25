import Designs.KCopies.Averages.DisjointGates
import Designs.KCopies.HilbertSchmidt.BlockSweeps
import Designs.Strong.Relative.Matchings.GateMoment
import Designs.Strong.Relative.Matchings.InvariantNorm

/-!
# One layer of disjoint gates and the global twirl on positive matrices

Let `P` be the twirl over `L` disjoint Haar gates on `n` sites, and `E` the global twirl, in the sector `(p, p')` with
`K = p + p'` copies. For positive semidefinite `Y`

`‖P Y‖² ≤ q^(nK) · q^((n − 2L) K) · m_K^L · ‖E Y‖²`, where `m_K = ∫ |tr u|^K du` over `U(q²)`,

for every reference system.

## Proof

The gates of the layer form a compact group (`layerRep`), and `P` is the twirl over it. So `P Y` commutes with this group, and
`hsN_le_of_inRepCommutant` gives `‖P Y‖² ≤ M ‖tr P Y‖²`, where `tr` is the partial trace over the register and `M` the
average of `|tr V|^K` over the unitaries `V` of the layer. The trace of a product of disjoint gates is the product of the
traces times `q` for each idle site, so `M = q^((n − 2L) K) m_K^L`. Finally `tr P Y = tr E Y`, and `‖tr E Y‖² ≤ q^(nK) ‖E Y‖²`.

## Main results

* `trace_embedGate_mul_of_comm`, **`norm_trace_circuit`**: the trace of a product of disjoint gates;
* `integral_norm_trace_layer`: the average over the layer;
* **`hsN_chanList_ofFn_le_haarCE`**: the bound above.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (cjι continuous_cjι twirlι twirlι_eq mint mint_mul_right trace_mint conjTranspose_mul_self_of_mem_unitaryGroup
  integrable_of_cont ptraceLeft ptraceLeft_kronecker_one_conj continuous_conj_rep groupTwirl InRepCommutant
  inRepCommutant_groupTwirl)

variable {n q : ℕ}

/-! ## The trace of a product of disjoint gates -/

/-- `tr (E_e(u) A) = (tr u / q²) tr A`, if `A` commutes with all gates on the edge `e`. -/
theorem trace_embedGate_mul_of_comm (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    {A : Matrix (Reg n q) (Reg n q) ℂ}
    (hA : ∀ v : UG (Fin q × Fin q), A * embedGate e (v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) =
      embedGate e (v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * A) :
    (embedGate e u * A).trace = u.trace / (Fintype.card (Fin q × Fin q) : ℂ) * A.trace := by
  have hc : Continuous fun v : UG (Fin q × Fin q) => embedGate (n := n) e (cjι v u) :=
    (continuous_embedGate e).comp (continuous_cjι u)
  have h1 : embedGate e (twirlι (Fin q × Fin q) u) =
      mint (haar (Fin q × Fin q)) fun v => embedGate (n := n) e (cjι v u) := by
    ext x y
    simp only [mint, embedGate, Matrix.of_apply]
    split_ifs
    · rfl
    · simp
  have h2 : ∀ v : UG (Fin q × Fin q), (embedGate e (cjι v u) * A).trace = (embedGate e u * A).trace := fun v => by
    have hv : embedGate (n := n) e (v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)ᴴ *
        embedGate e (v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) = 1 := by
      rw [Mixed.embedGate_mul, conjTranspose_mul_self_of_mem_unitaryGroup v.2, Mixed.embedGate_one]
    show (embedGate e ((v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * u *
      (v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)ᴴ) * A).trace = _
    rw [← Mixed.embedGate_mul, ← Mixed.embedGate_mul]
    obtain ⟨V, hV⟩ : ∃ V, V = embedGate (n := n) e (v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := ⟨_, rfl⟩
    obtain ⟨V', hV'⟩ : ∃ V', V' = embedGate (n := n) e (v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)ᴴ := ⟨_, rfl⟩
    have hAv := hA v
    rw [← hV] at hv hAv ⊢
    rw [← hV'] at hv ⊢
    calc (V * embedGate e u * V' * A).trace = (embedGate e u * V' * A * V).trace := by
          rw [Matrix.mul_assoc V, Matrix.mul_assoc V, Matrix.trace_mul_comm V]
      _ = (embedGate e u * (V' * V) * A).trace := by rw [Matrix.mul_assoc _ A V, hAv]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hv, Matrix.mul_one]
  have h3 : (embedGate e (twirlι (Fin q × Fin q) u) * A).trace = (embedGate e u * A).trace := by
    rw [h1, mint_mul_right A hc, trace_mint (hc.matrix_mul continuous_const)]
    simp only [h2]
    simp
  have h4 : ∀ c : ℂ, embedGate (n := n) e (c • (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) = c • 1 := fun c => by
    rw [← Mixed.embedGate_one (e := e)]
    ext x y
    simp only [embedGate, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [← h3, twirlι_eq, h4, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

theorem circuit_succ_eq {L : ℕ} (S : Fin (L + 1) → Edge n) (g : Fin (L + 1) → UG (Fin q × Fin q)) :
    circuit S g = circuit (fun k => S k.succ) (fun k => g k.succ) *
      embedGate (S 0) (g 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := by
  have h := circuit_cons S (fun k => g k.succ) (g 0)
  rwa [show (Fin.cons (g 0) fun k => g k.succ : Fin (L + 1) → UG (Fin q × Fin q)) = g from Fin.cons_self_tail g] at h

/-- A gate commutes with a circuit of gates that do not touch it. -/
theorem circuit_mul_embedGate_comm : ∀ {L : ℕ} (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q)) (e : Edge n)
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ), (∀ i, ¬ Touches e (S i)) →
      circuit S g * embedGate e u = embedGate e u * circuit S g
  | 0, S, g, e, u, _ => by rw [circuit_zero, Matrix.one_mul, Matrix.mul_one]
  | L + 1, S, g, e, u, h => by
    have ih := circuit_mul_embedGate_comm (fun k => S k.succ) (fun k => g k.succ) e u fun i => h i.succ
    rw [circuit_succ_eq, Matrix.mul_assoc, ← embedGate_comm (h 0), ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- **The trace of a product of `L` disjoint gates**: `q^(2L) |tr V| = q^n ∏ |tr g_i|`. -/
theorem norm_trace_circuit (hq : 1 ≤ q) : ∀ {L : ℕ} (S : Fin L → Edge n), (∀ i j, i ≠ j → ¬ Touches (S i) (S j)) →
    ∀ g : Fin L → UG (Fin q × Fin q), ((q : ℝ) ^ 2) ^ L * ‖(circuit S g).trace‖ =
      (q : ℝ) ^ n * ∏ i, ‖(g i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖
  | 0, S, _, g => by
    rw [circuit_zero, Matrix.trace_one]
    simp
  | L + 1, S, hS, g => by
    have ih := norm_trace_circuit hq (fun k => S k.succ) (fun i j hij => hS _ _ (by simpa using hij)) fun k => g k.succ
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [circuit_succ_eq, Matrix.trace_mul_comm, trace_embedGate_mul_of_comm (S 0) _ fun v =>
      circuit_mul_embedGate_comm _ _ _ _ fun i => hS 0 i.succ (Fin.succ_ne_zero i).symm, norm_mul, norm_div,
      Complex.norm_natCast, Fintype.card_prod, Fintype.card_fin, Fin.prod_univ_succ, pow_succ]
    push_cast
    have e : (q : ℝ) ^ n * (‖(g 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ *
        ∏ i : Fin L, ‖(g i.succ : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖) =
        ‖(g 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ * (((q : ℝ) ^ 2) ^ L *
          ‖(circuit (fun k => S k.succ) fun k => g k.succ).trace‖) := by rw [ih]; ring
    rw [e]
    field_simp

/-! ## The group of a layer -/

/-- The products of disjoint gates multiply gate by gate. -/
theorem circuit_mul_circuit : ∀ {L : ℕ} (S : Fin L → Edge n), (∀ i j, i ≠ j → ¬ Touches (S i) (S j)) →
    ∀ g h : Fin L → UG (Fin q × Fin q), circuit S (g * h) = circuit S g * circuit S h
  | 0, S, _, g, h => by simp only [circuit_zero, Matrix.one_mul]
  | L + 1, S, hS, g, h => by
    have ih := circuit_mul_circuit (fun k => S k.succ) (fun i j hij => hS _ _ (by simpa using hij))
      (fun k => g k.succ) fun k => h k.succ
    have hc := circuit_mul_embedGate_comm (fun k => S k.succ) (fun k => h k.succ) (S 0)
      (g 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) fun i => hS 0 i.succ (Fin.succ_ne_zero i).symm
    have e1 : circuit (fun k => S k.succ) (fun k => (g * h) k.succ) =
        circuit (fun k => S k.succ) ((fun k => g k.succ) * fun k => h k.succ) := rfl
    have e2 : embedGate (S 0) (((g * h) 0 : UG (Fin q × Fin q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) =
        embedGate (S 0) (g 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) *
          embedGate (S 0) (h 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := by rw [Mixed.embedGate_mul]; rfl
    rw [circuit_succ_eq, circuit_succ_eq S g, circuit_succ_eq S h, e1, ih, e2]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]

theorem circuit_one : ∀ {L : ℕ} (S : Fin L → Edge n), circuit S (1 : Fin L → UG (Fin q × Fin q)) = 1
  | 0, S => circuit_zero S _
  | L + 1, S => by
    rw [circuit_succ_eq]
    have e1 : circuit (fun k => S k.succ) (fun k => (1 : Fin (L + 1) → UG (Fin q × Fin q)) k.succ) = 1 :=
      circuit_one fun k => S k.succ
    have e2 : embedGate (S 0) (((1 : Fin (L + 1) → UG (Fin q × Fin q)) 0 : UG (Fin q × Fin q)) :
        Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) = 1 := Mixed.embedGate_one
    rw [e1, e2, Matrix.one_mul]

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The gates of a layer, as a representation of `U(q²)^L` on the register with `p + p'` copies. -/
def layerRep {L : ℕ} (S : Fin L → Edge n) (hS : ∀ i j, i ≠ j → ¬ Touches (S i) (S j)) :
    (Fin L → UG (Fin q × Fin q)) →ₜ* unitaryGroup (PReg n q p p') ℂ where
  toFun g := ⟨parRep p p' (circuit S g), parRep_mem p p' (circuit_mem_unitary S g)⟩
  map_one' := Subtype.ext (by
    show parRep p p' (circuit S 1) = 1
    rw [circuit_one, parRep_one])
  map_mul' g h := Subtype.ext (by
    show parRep p p' (circuit S (g * h)) = parRep p p' (circuit S g) * parRep p p' (circuit S h)
    rw [circuit_mul_circuit S hS, parRep_mul])
  continuous_toFun := (continuous_parRep p p' (continuous_circuit S)).subtype_mk _

/-- `|tr (U^{⊗p} ⊗ Ū^{⊗p'})| = |tr U|^(p + p')`. -/
theorem norm_trace_parRep (U : Matrix (Reg n q) (Reg n q) ℂ) : ‖(parRep p p' U).trace‖ = ‖U.trace‖ ^ (p + p') := by
  have h : (parRep p p' U).trace = U.trace ^ p * star U.trace ^ p' := by
    simp only [Matrix.trace, Matrix.diag_apply, parRep, Matrix.of_apply]
    rw [Fintype.sum_prod_type, star_sum, Fintype.sum_pow, Fintype.sum_pow, Finset.sum_mul_sum]
  rw [h, norm_mul, norm_pow, norm_pow, norm_star, pow_add]

/-- The average of `|tr|` over the group of a layer. -/
theorem integral_norm_trace_layer (hq : 1 ≤ q) {L : ℕ} (S : Fin L → Edge n)
    (hS : ∀ i j, i ≠ j → ¬ Touches (S i) (S j)) :
    (((q : ℝ) ^ 2) ^ L) ^ (p + p') * ∫ g, ‖(layerRep p p' S hS g : Matrix (PReg n q p p') (PReg n q p p') ℂ).trace‖
        ∂gateMeasure q L =
      ((q : ℝ) ^ n) ^ (p + p') * (∫ u : UG (Fin q × Fin q),
        ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ (p + p') ∂haar (Fin q × Fin q)) ^ L := by
  have h1 : ∀ g : Fin L → UG (Fin q × Fin q), (((q : ℝ) ^ 2) ^ L) ^ (p + p') *
      ‖(layerRep p p' S hS g : Matrix (PReg n q p p') (PReg n q p p') ℂ).trace‖ =
        ((q : ℝ) ^ n) ^ (p + p') * ∏ i, ‖(g i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ (p + p') := fun g => by
    show _ * ‖(parRep p p' (circuit S g)).trace‖ = _
    rw [norm_trace_parRep, ← mul_pow, norm_trace_circuit hq S hS, mul_pow, Finset.prod_pow]
  have h2 := integral_fintype_prod_eq_pow (ι := Fin L) (μ := haar (Fin q × Fin q)) fun u : UG (Fin q × Fin q) =>
    ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ (p + p')
  rw [Fintype.card_fin] at h2
  rw [← integral_const_mul]
  simp only [h1]
  rw [integral_const_mul, ← h2]
  rfl

/-! ## The bound -/

/-- A global twirl does not change the partial trace over the register. -/
theorem ptraceLeft_haarCE (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ptraceLeft (haarCE p p' α X) = ptraceLeft X := by
  have hc := continuous_conj_rep (parRepA (n := n) (q := q) p p' α) X
  ext a b
  have h1 : ∀ U : UG (Reg n q), ∑ r, ((parRepA p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) * X *
      (parRepA p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)ᴴ) (r, a) (r, b) = ptraceLeft X a b := fun U => by
    have hU : (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ * parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) = 1 :=
      conjTranspose_mul_self_of_mem_unitaryGroup (parRep_mem p p' U.2)
    have h2 := congrFun (congrFun (ptraceLeft_kronecker_one_conj hU X) a) b
    rw [← h2, coe_parRepA, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rfl
  show ∑ r, ∫ U : UG (Reg n q), ((parRepA p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) * X *
      (parRepA p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)ᴴ) (r, a) (r, b) ∂haar (Reg n q) = _
  rw [← integral_finsetSum _ fun r _ => integrable_of_cont (hc.matrix_elem _ _)]
  simp only [h1]
  simp

/-- **One layer of disjoint gates against the global twirl**, for positive semidefinite `Y`. -/
theorem hsN_chanList_ofFn_le_haarCE {L : ℕ} (S : Fin L → Edge n) (hS : ∀ i j, i ≠ j → ¬ Touches (S i) (S j))
    {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hY : Y.PosSemidef) :
    hsN (chanList p p' α (List.ofFn S) Y) ≤
      (∫ g, ‖(layerRep p p' S hS g : Matrix (PReg n q p p') (PReg n q p p') ℂ).trace‖ ∂gateMeasure q L) *
        (Fintype.card (PReg n q p p') * hsN (haarCE p p' α Y)) := by
  have : (gateMeasure q L).IsMulLeftInvariant := by
    unfold gateMeasure
    have : (haar (Fin q × Fin q)).IsMulLeftInvariant := by rw [haar_eq_haarι]; infer_instance
    infer_instance
  let ρ : (Fin L → UG (Fin q × Fin q)) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ :=
    { toFun := fun g => ⟨parRep p p' (circuit S g) ⊗ₖ (1 : Matrix α α ℂ),
        parRep_kron_one_mem p p' α (circuit_mem_unitary S g)⟩
      map_one' := Subtype.ext (by
        show parRep p p' (circuit S 1) ⊗ₖ (1 : Matrix α α ℂ) = 1
        rw [circuit_one, parRep_kron_one_one])
      map_mul' := fun g h => Subtype.ext (by
        show parRep p p' (circuit S (g * h)) ⊗ₖ (1 : Matrix α α ℂ) =
          (parRep p p' (circuit S g) ⊗ₖ (1 : Matrix α α ℂ)) * (parRep p p' (circuit S h) ⊗ₖ (1 : Matrix α α ℂ))
        rw [circuit_mul_circuit S hS, parRep_kron_one_mul])
      continuous_toFun := (continuous_kron_one (continuous_parRep p p' (continuous_circuit S))).subtype_mk _ }
  have h1 : chanList p p' α (List.ofFn S) Y = groupTwirl (gateMeasure q L) ρ Y := (circChan_eq_chanList p p' α S Y).symm
  have hinv : InRepCommutant ρ (chanList p p' α (List.ofFn S) Y) := by
    rw [h1]
    exact inRepCommutant_groupTwirl _ ρ Y
  have h2 := hsN_le_of_inRepCommutant (gateMeasure q L) (layerRep p p' S hS) (posSemidef_chanList p p' α (List.ofFn S) hY)
    fun g => hinv g
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun g => norm_nonneg _))
  rw [← ptraceLeft_haarCE, haarCE_chanList]
  exact hsN_ptraceLeft_le _

end StrongKDesign

end
