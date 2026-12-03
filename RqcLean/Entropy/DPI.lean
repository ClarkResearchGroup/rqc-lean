import RqcLean.Entropy.Basic
import RqcLean.Entropy.Frenkel
import RqcLean.Channel.CondExp
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Data processing, joint convexity and the chain rule for conditional expectations

Consequences of Frenkel's formula (`RqcLean/Entropy/Frenkel`) and of the conditional-expectation API
(`RqcLean/Channel/CondExp`); any finite index type.

* **Positive definiteness is preserved** by a positive linear map `Φ` with `Φ 1 ≻ 0`
  (`posDef_map_of_posDef_map_one`: `Φ X ⪰ r Φ 1` when `X ⪰ r 1`), in particular by unital positive maps
  (`posDef_map_of_unital`).
* **Data processing** `D(Φ ρ‖Φ σ) ≤ D(ρ‖σ)`:
  - `Drel_map_le_of_unital` (positive, unital, trace-preserving `Φ`; `ρ, σ ≻ 0`);
  - `Drel_map_le_of_mem_stateSet` (positive trace-preserving `Φ` that keeps positive definiteness; `ρ` any
    state, `σ ≻ 0`), by the density device `le_of_le_on_posDef`; `Drel_map_le_of_unital_of_mem_stateSet`;
  - for a conditional expectation `E`: `IsCondExp.Drel_le` (`ρ, σ ≻ 0`), `IsCondExp.Drel_le_of_mem_stateSet`
    (`ρ` a state, `σ ≻ 0`).
* **Joint convexity**, finite form: `Drel_sum_smul_le : D(Σ pᵢ ρᵢ‖Σ pᵢ σᵢ) ≤ Σ pᵢ D(ρᵢ‖σᵢ)` for `ρᵢ, σᵢ ≻ 0`
  (from `convexOn_Drel_pair`), and `Drel_sum_smul_le_of_mem_stateSet` for states `ρᵢ` and `σᵢ ≻ 0`.
* **`log` of the range of a CE stays in the range**: `IsCondExp.mlog_mem` (`E X = X → E (log X) = log X`), via the
  closed star subalgebra `IsCondExp.fixedSubalgebra` of fixed points and the continuous functional calculus;
  for any real function, `IsCondExp.cfc_mem_fixed` (`E X = X → E (f X) = f X`). Hence the hypothesis-free forms `IsCondExp.Drel_chain'` (`D(ρ‖E σ) = D(ρ‖E ρ) + D(E ρ‖E σ)`, any matrices)
  and `IsCondExp.Drel_eq_vnEntropy_sub'` (`D(ρ‖E ρ) = S(E ρ) − S(ρ)` for a state `ρ`).
* **Chain rule** (LaRacuente, "Quasi-factorization of quantum relative entropy for subalgebras with scalar
  intersection", Lemma 3.2, cited as [71] in Gao–Rouzé, arXiv 2102.04146, proof of Cor. 5.5):
  `Drel_listProd_le : D(ρ‖E₁ ⋯ E_m ρ) ≤ Σᵢ D(ρ‖Eᵢ ρ)` for conditional expectations `E₁, …, E_m` (a list, with
  `E₁ ⋯ E_m = E₁ ∘ ⋯ ∘ E_m`) and `ρ ≻ 0`. Proof: `D(ρ‖E₁ τ) = D(ρ‖E₁ ρ) + D(E₁ ρ‖E₁ τ) ≤ D(ρ‖E₁ ρ) + D(ρ‖τ)`
  with `τ = E₂ ⋯ E_m ρ`, and induction.
-/

noncomputable section

namespace Rqc

open Matrix Filter Topology
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Positive maps keep positive definiteness -/

section PosDefMap

/-- A positive linear map `Φ` with `Φ 1 ≻ 0` maps positive definite matrices to positive definite matrices:
`X ⪰ r 1` with `r > 0` gives `Φ X ⪰ r Φ 1 ≻ 0`. -/
theorem posDef_map_of_posDef_map_one {κ : Type*} [Fintype κ] (Φ : Mat →ₗ[ℂ] Matrix κ κ ℂ)
    (hpos : ∀ X : Mat, X.PosSemidef → (Φ X).PosSemidef) (h1 : (Φ 1).PosDef) {X : Mat} (hX : X.PosDef) :
    (Φ X).PosDef := by
  obtain ⟨r, hr, hXr⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hX
  have h2 := hpos _ hXr
  rw [map_sub, LinearMap.map_smul_of_tower] at h2
  have e : Φ X = (Φ X - r • Φ 1) + r • Φ 1 := (sub_add_cancel _ _).symm
  rw [e]
  exact Matrix.PosDef.posSemidef_add h2 (h1.smul hr)

/-- A positive unital linear map maps positive definite matrices to positive definite matrices. -/
theorem posDef_map_of_unital {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : Mat →ₗ[ℂ] Matrix κ κ ℂ)
    (hpos : ∀ X : Mat, X.PosSemidef → (Φ X).PosSemidef) (hunit : Φ 1 = 1) {X : Mat} (hX : X.PosDef) :
    (Φ X).PosDef :=
  posDef_map_of_posDef_map_one Φ hpos (hunit ▸ Matrix.PosDef.one) hX

end PosDefMap

/-! ## Data processing -/

section DPI

/-- **Data processing** for a positive, unital, trace-preserving linear map and positive definite `ρ, σ`. -/
theorem Drel_map_le_of_unital {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : Mat →ₗ[ℂ] Matrix κ κ ℂ)
    (hpos : ∀ X : Mat, X.PosSemidef → (Φ X).PosSemidef) (htp : ∀ X : Mat, (Φ X).trace = X.trace)
    (hunit : Φ 1 = 1) {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Drel (Φ ρ) (Φ σ) ≤ Drel ρ σ :=
  Drel_map_le Φ hpos htp hρ hσ (posDef_map_of_unital Φ hpos hunit hρ) (posDef_map_of_unital Φ hpos hunit hσ)

/-- **Data processing for states**: `D(Φ ρ‖Φ σ) ≤ D(ρ‖σ)` for a positive trace-preserving linear map `Φ` that
keeps positive definiteness, a state `ρ` (not necessarily positive definite) and `σ ≻ 0`. -/
theorem Drel_map_le_of_mem_stateSet {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : Mat →ₗ[ℂ] Matrix κ κ ℂ)
    (hpos : ∀ X : Mat, X.PosSemidef → (Φ X).PosSemidef) (htp : ∀ X : Mat, (Φ X).trace = X.trace)
    (hpd : ∀ X : Mat, X.PosDef → (Φ X).PosDef) {ρ σ : Mat} (hρ : ρ ∈ stateSet ι) (hσ : σ.PosDef) :
    Drel (Φ ρ) (Φ σ) ≤ Drel ρ σ := by
  have hf : ContinuousOn (fun τ => Drel (Φ τ) (Φ σ)) (stateSet ι) :=
    (continuousOn_Drel_left (Φ σ)).comp Φ.continuous_of_finiteDimensional.continuousOn
      (mapsTo_stateSet Φ hpos htp)
  exact le_of_le_on_posDef (f := fun τ => Drel (Φ τ) (Φ σ)) (g := fun τ => Drel τ σ) hρ (hf ρ hρ)
    (continuousOn_Drel_left σ ρ hρ) fun τ _ hτ => Drel_map_le Φ hpos htp hτ hσ (hpd τ hτ) (hpd σ hσ)

/-- **Data processing for states** under a positive, unital, trace-preserving linear map (`σ ≻ 0`). -/
theorem Drel_map_le_of_unital_of_mem_stateSet {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : Mat →ₗ[ℂ] Matrix κ κ ℂ) (hpos : ∀ X : Mat, X.PosSemidef → (Φ X).PosSemidef)
    (htp : ∀ X : Mat, (Φ X).trace = X.trace) (hunit : Φ 1 = 1) {ρ σ : Mat} (hρ : ρ ∈ stateSet ι)
    (hσ : σ.PosDef) : Drel (Φ ρ) (Φ σ) ≤ Drel ρ σ :=
  Drel_map_le_of_mem_stateSet Φ hpos htp (fun _ hX => posDef_map_of_unital Φ hpos hunit hX) hρ hσ

/-- **Data processing for a conditional expectation**: `D(E ρ‖E σ) ≤ D(ρ‖σ)` for `ρ, σ ≻ 0`. -/
theorem IsCondExp.Drel_le {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Drel (E ρ) (E σ) ≤ Drel ρ σ :=
  Drel_map_le E hE.posSemidef hE.trace hρ hσ (hE.posDef hρ) (hE.posDef hσ)

/-- **Data processing for a conditional expectation**, `ρ` a state and `σ ≻ 0`. -/
theorem IsCondExp.Drel_le_of_mem_stateSet {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {ρ σ : Mat}
    (hρ : ρ ∈ stateSet ι) (hσ : σ.PosDef) :
    Drel (E ρ) (E σ) ≤ Drel ρ σ :=
  Drel_map_le_of_mem_stateSet E hE.posSemidef hE.trace (fun _ hX => hE.posDef hX) hρ hσ

end DPI

/-! ## Joint convexity -/

section JointConvex

/-- **Joint convexity** of `(ρ, σ) ↦ D(ρ‖σ)` on pairs of positive definite matrices. -/
theorem convexOn_Drel_pair :
    ConvexOn ℝ {x : Mat × Mat | x.1.PosDef ∧ x.2.PosDef} (fun x => Drel x.1 x.2) := by
  refine ⟨fun x hx y hy a b ha hb hab =>
    ⟨posDef_convex_comb hx.1 hy.1 ha hb hab, posDef_convex_comb hx.2 hy.2 ha hb hab⟩,
    fun x hx y hy a b ha hb hab => ?_⟩
  simpa only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using
    Drel_convex_comb_le hx.1 hy.1 hx.2 hy.2 ha hb hab

/-- **Joint convexity**, finite form: `D(Σ pᵢ ρᵢ‖Σ pᵢ σᵢ) ≤ Σ pᵢ D(ρᵢ‖σᵢ)` for positive definite `ρᵢ, σᵢ` and
probability weights `p`. -/
theorem Drel_sum_smul_le {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ σ : κ → Mat)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hρ : ∀ i ∈ s, (ρ i).PosDef)
    (hσ : ∀ i ∈ s, (σ i).PosDef) :
    Drel (∑ i ∈ s, p i • ρ i) (∑ i ∈ s, p i • σ i) ≤ ∑ i ∈ s, p i * Drel (ρ i) (σ i) := by
  have h := convexOn_Drel_pair.map_sum_le (t := s) (w := p) (p := fun i => (ρ i, σ i)) hp hp1
    fun i hi => ⟨hρ i hi, hσ i hi⟩
  have e1 : (∑ i ∈ s, p i • (ρ i, σ i)).1 = ∑ i ∈ s, p i • ρ i := by rw [Prod.fst_sum]; rfl
  have e2 : (∑ i ∈ s, p i • (ρ i, σ i)).2 = ∑ i ∈ s, p i • σ i := by rw [Prod.snd_sum]; rfl
  simp only [e1, e2, smul_eq_mul] at h
  exact h

/-- **Joint convexity for states**: `D(Σ pᵢ ρᵢ‖Σ pᵢ σᵢ) ≤ Σ pᵢ D(ρᵢ‖σᵢ)` for states `ρᵢ` (not necessarily
positive definite), `σᵢ ≻ 0` and probability weights `p`. -/
theorem Drel_sum_smul_le_of_mem_stateSet {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ σ : κ → Mat)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hρ : ∀ i ∈ s, ρ i ∈ stateSet ι)
    (hσ : ∀ i ∈ s, (σ i).PosDef) :
    Drel (∑ i ∈ s, p i • ρ i) (∑ i ∈ s, p i • σ i) ≤ ∑ i ∈ s, p i * Drel (ρ i) (σ i) := by
  have hR : ∑ i ∈ s, p i • ρ i ∈ stateSet ι :=
    ⟨posSemidef_sum_smul s p ρ hp fun i hi => (hρ i hi).1,
      re_trace_sum_smul_of_state s p ρ hp1 fun i hi => (hρ i hi).2⟩
  have hL : Tendsto (fun δ => Drel (∑ i ∈ s, p i • mixId δ (ρ i)) (∑ i ∈ s, p i • σ i)) (𝓝[>] 0)
      (𝓝 (Drel (∑ i ∈ s, p i • ρ i) (∑ i ∈ s, p i • σ i))) := by
    simp_rw [sum_smul_mixId s p ρ hp1]
    exact (continuousOn_Drel_left _ _ hR).tendsto.comp (tendsto_mixId hR)
  have hRt : Tendsto (fun δ => ∑ i ∈ s, p i * Drel (mixId δ (ρ i)) (σ i)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ s, p i * Drel (ρ i) (σ i))) :=
    tendsto_finsetSum s fun i hi => Tendsto.const_mul _
      ((continuousOn_Drel_left _ _ (hρ i hi)).tendsto.comp (tendsto_mixId (hρ i hi)))
  refine le_of_tendsto_of_tendsto hL hRt ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  exact Drel_sum_smul_le s p (fun i => mixId δ (ρ i)) σ hp hp1
    (fun i hi => posDef_mixId (hρ i hi).1 (hρ i hi).2 hδ.1 hδ.2.le) hσ

end JointConvex

/-! ## The logarithm of the range of a conditional expectation -/

section CondExpLog

/-- The fixed points `{X | E X = X}` (the range) of a conditional expectation, as a star subalgebra. -/
def IsCondExp.fixedSubalgebra {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) : StarSubalgebra ℂ Mat where
  carrier := {X | E X = X}
  mul_mem' {a b} ha hb := by
    show E (a * b) = a * b
    have h := hE.mul_left a b
    rw [show E a = a from ha] at h
    rw [h, show E b = b from hb]
  one_mem' := hE.map_one
  add_mem' {a b} ha hb := by
    show E (a + b) = a + b
    rw [map_add, show E a = a from ha, show E b = b from hb]
  zero_mem' := map_zero E
  algebraMap_mem' c := by
    show E (algebraMap ℂ Mat c) = algebraMap ℂ Mat c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hE.map_one]
  star_mem' {a} ha := by
    show E aᴴ = aᴴ
    rw [hE.map_conjTranspose, show E a = a from ha]

theorem IsCondExp.mem_fixedSubalgebra {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {X : Mat} :
    X ∈ hE.fixedSubalgebra ↔ E X = X := Iff.rfl

/-- **The range of a CE is closed under the real functional calculus**: `E X = X → E (f X) = f X`. -/
theorem IsCondExp.cfc_mem_fixed {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {X : Mat} (hX : E X = X) (f : ℝ → ℝ) :
    E (cfc f X) = cfc f X := by
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  have hcl : IsClosed (hE.fixedSubalgebra : Set Mat) :=
    isClosed_eq (LinearMap.continuous_of_finiteDimensional E) continuous_id
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  exact (hE.mem_fixedSubalgebra).mp
    (cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := hE.fixedSubalgebra) (hs := hcl) f ((hE.mem_fixedSubalgebra).mpr hX))

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- **The logarithm of a fixed point of a CE is a fixed point**: `E X = X → E (log X) = log X`. -/
theorem IsCondExp.mlog_mem {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {X : Mat} (hX : E X = X) : E (mlog X) = mlog X := by
  have hcl : IsClosed (hE.fixedSubalgebra : Set Mat) :=
    isClosed_eq (LinearMap.continuous_of_finiteDimensional E) continuous_id
  rw [mlog_eq_log]
  unfold CFC.log
  exact (hE.mem_fixedSubalgebra).mp
    (cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := hE.fixedSubalgebra) (hs := hcl) Real.log
      ((hE.mem_fixedSubalgebra).mpr hX))

/-- `E (log (E σ)) = log (E σ)` for a conditional expectation `E` and any `σ`. -/
theorem IsCondExp.mlog_map {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (σ : Mat) : E (mlog (E σ)) = mlog (E σ) :=
  hE.mlog_mem (hE.idem σ)

/-- **Eisert (4.7), identity part**, without side conditions: `D(ρ‖E σ) = D(ρ‖E ρ) + D(E ρ‖E σ)` for a
conditional expectation `E` and any matrices `ρ, σ`. -/
theorem IsCondExp.Drel_chain' {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (ρ σ : Mat) :
    Drel ρ (E σ) = Drel ρ (E ρ) + Drel (E ρ) (E σ) :=
  hE.Drel_chain ρ σ (hE.mlog_map ρ) (hE.mlog_map σ)

/-- **Eisert (4.6)** without side conditions: `D(ρ‖E ρ) = S(E ρ) − S(ρ)` for a conditional expectation `E` and a
state `ρ`. -/
theorem IsCondExp.Drel_eq_vnEntropy_sub' {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {ρ : Mat}
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    Drel ρ (E ρ) = vnEntropy (E ρ) - vnEntropy ρ :=
  hE.Drel_eq_vnEntropy_sub hρ htr (hE.mlog_map ρ)

/-- **Eisert (4.7)**, inequality: `D(ρ‖E σ) ≤ D(ρ‖E ρ) + D(ρ‖σ)` for `ρ, σ ≻ 0`. -/
theorem IsCondExp.Drel_map_le_add {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Drel ρ (E σ) ≤ Drel ρ (E ρ) + Drel ρ σ := by
  rw [hE.Drel_chain' ρ σ]
  exact add_le_add le_rfl (hE.Drel_le hρ hσ)

end CondExpLog

/-! ## The chain rule -/

section ChainRule

/-- `D(ρ‖ρ) = 0` -/
theorem Drel_self (ρ : Mat) : Drel ρ ρ = 0 := by
  simp [Drel]

/-- A product (composition) of conditional expectations maps positive definite matrices to positive definite
matrices. -/
theorem posDef_listProd_apply (Es : List (Mat →ₗ[ℂ] Mat)) (hE : ∀ E ∈ Es, IsCondExp E) {ρ : Mat}
    (hρ : ρ.PosDef) : (Es.prod ρ).PosDef := by
  induction Es with
  | nil => simpa using hρ
  | cons E Es ih =>
    rw [List.prod_cons, Module.End.mul_apply]
    exact (hE E List.mem_cons_self).posDef (ih fun F hF => hE F (List.mem_cons_of_mem E hF))

/-- **Chain rule** (LaRacuente, Lemma 3.2; used in Gao–Rouzé, arXiv 2102.04146, Cor. 5.5):
`D(ρ‖E₁ ⋯ E_m ρ) ≤ Σᵢ D(ρ‖Eᵢ ρ)` for conditional expectations `E₁, …, E_m` (the list `Es`; the product is
composition, `E₁` applied last) and `ρ ≻ 0`. -/
theorem Drel_listProd_le (Es : List (Mat →ₗ[ℂ] Mat)) (hE : ∀ E ∈ Es, IsCondExp E) {ρ : Mat}
    (hρ : ρ.PosDef) : Drel ρ (Es.prod ρ) ≤ (Es.map fun E => Drel ρ (E ρ)).sum := by
  induction Es with
  | nil => simp [Drel_self]
  | cons E Es ih =>
    have hE' : ∀ F ∈ Es, IsCondExp F := fun F hF => hE F (List.mem_cons_of_mem E hF)
    rw [List.prod_cons, Module.End.mul_apply, List.map_cons, List.sum_cons]
    exact ((hE E List.mem_cons_self).Drel_map_le_add hρ (posDef_listProd_apply Es hE' hρ)).trans
      (add_le_add le_rfl (ih hE'))

/-- **Chain rule**, indexed form: `D(ρ‖E₀ ⋯ E_{m−1} ρ) ≤ Σᵢ D(ρ‖Eᵢ ρ)` for conditional expectations `Eᵢ` and
`ρ ≻ 0`. -/
theorem Drel_ofFn_prod_le {m : ℕ} (E : Fin m → Mat →ₗ[ℂ] Mat) (hE : ∀ i, IsCondExp (E i)) {ρ : Mat}
    (hρ : ρ.PosDef) : Drel ρ ((List.ofFn E).prod ρ) ≤ ∑ i, Drel ρ (E i ρ) := by
  have h := Drel_listProd_le (List.ofFn E) (fun F hF => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hF
    exact hE i) hρ
  rwa [List.map_ofFn, List.sum_ofFn] at h

end ChainRule

end Rqc
