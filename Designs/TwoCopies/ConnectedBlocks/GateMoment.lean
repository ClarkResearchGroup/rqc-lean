import Designs.TwoCopies.ConnectedBlocks.TwoCopyOperators

/-!
# The moment of a single gate, on products
-/

open Matrix MeasureTheory Finset
open scoped Kronecker

noncomputable section

namespace BlockEquilibration

open ExactEntropyStatement

variable {n q : ℕ}

private theorem integrable_of_continuous {d : ℕ} {F : U d → ℂ} (h : Continuous F) :
    Integrable F (haar : Measure (U d)) := by
  have : (haar : Measure (U d)).IsHaarMeasure := by
    unfold ExactEntropyStatement.haar
    infer_instance
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

private theorem continuous_gate (e : Gate n) (x y : Basis n q) :
    Continuous fun u : U (q * q) => twoSiteGate e u x y := by
  unfold twoSiteGate
  split_ifs
  · exact continuous_subtype_val.matrix_elem _ _
  · exact continuous_const

private theorem continuous_dbl (e : Gate n) :
    Continuous fun u : U (q * q) => dbl (q := q) (twoSiteGate e u) :=
  continuous_matrix fun _ _ => (continuous_gate e _ _).mul (continuous_gate e _ _)

private theorem moment_integrable (e : Gate n) (Z : Op n q) (f g : W n q) :
    Integrable (fun u : U (q * q) => (dbl (twoSiteGate e u) * Z * (dbl (twoSiteGate e u))ᴴ) f g)
      (haar : Measure (U (q * q))) :=
  integrable_of_continuous ((((continuous_dbl e).matrix_mul continuous_const).matrix_mul
    (continuous_dbl e).matrix_conjTranspose).matrix_elem f g)

/-- The moment map `Z ↦ ∫ (U ⊗ U) Z (U ⊗ U)† dU` of the gate on `e`. -/
def gateMoment (e : Gate n) : Op n q →ₗ[ℂ] Op n q where
  toFun Z := Matrix.of fun f g => ∫ u : U (q * q),
    (dbl (twoSiteGate e u) * Z * (dbl (twoSiteGate e u))ᴴ) f g ∂(haar : Measure (U (q * q)))
  map_add' Y Z := by
    ext f g
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]
    exact integral_add (moment_integrable e Y f g) (moment_integrable e Z f g)
  map_smul' c Z := by
    ext f g
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul c _

/-- The integrand of `gateMoment` is integrable. -/
theorem gateMoment_integrable (e : Gate n) (Z : Op n q) (f g : W n q) :
    Integrable (fun u : U (q * q) => (dbl (twoSiteGate e u) * Z * (dbl (twoSiteGate e u))ᴴ) f g)
      (haar : Measure (U (q * q))) := moment_integrable e Z f g

/-- Replace the two sites of `e` by the same operator `Y`. -/
def onPair (e : Gate n) (Y : SiteOp q) (X : Fin n → SiteOp q) : Fin n → SiteOp q :=
  fun k => if k = e.fst ∨ k = e.snd then Y else X k

/-- `α` of the gate formula: `(q² a - b)/(q²(q⁴-1))`, with `a = tr X_i tr X_j` and
`b = tr(S X_i) tr(S X_j)`. -/
def gateCoeffA (a b : ℂ) (q : ℕ) : ℂ := ((q : ℂ) ^ 2 * a - b) / ((q : ℂ) ^ 2 * ((q : ℂ) ^ 4 - 1))

/-- The sites away from `e`. -/
private abbrev Rest (e : Gate n) := {k : Fin n // k ≠ e.fst ∧ k ≠ e.snd}

/-- Pair index on `Fin q × Fin q`. -/
private abbrev PP (q : ℕ) := (Fin q × Fin q) × (Fin q × Fin q)

/-- Split a two-copy index into the two-copy index of the pair and the sites away from it. -/
private def splitW (e : Gate n) : W n q ≃ PP q × (Rest e → Dbl q) where
  toFun f := ((((f e.fst).1, (f e.snd).1), ((f e.fst).2, (f e.snd).2)), fun k => f k.1)
  invFun p k := if h1 : k = e.fst then (p.1.1.1, p.1.2.1)
    else if h2 : k = e.snd then (p.1.1.2, p.1.2.2) else p.2 ⟨k, h1, h2⟩
  left_inv f := by
    funext k
    by_cases h1 : k = e.fst
    · subst h1; simp
    · by_cases h2 : k = e.snd
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv p := by
    obtain ⟨⟨⟨a, b⟩, c, d⟩, r⟩ := p
    have hne := e.ne.symm
    simp only [Prod.mk.injEq]
    refine ⟨by simp [hne], ?_⟩
    funext k
    simp [k.2.1, k.2.2]

private theorem prod_split (e : Gate n) (F : Fin n → ℂ) :
    ∏ k, F k = F e.fst * F e.snd * ∏ k : Rest e, F k.1 := by
  have hs : ∀ k, k ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd ↔ k ≠ e.fst ∧ k ≠ e.snd := by
    intro k; simp [and_comm]
  rw [← Finset.prod_subtype _ hs F, mul_assoc,
    Finset.mul_prod_erase _ F (Finset.mem_erase.2 ⟨e.ne.symm, mem_univ _⟩),
    Finset.mul_prod_erase _ F (mem_univ _)]

/-- Regroup two pair-site operators as an operator on the pair, in the pair's two-copy index. -/
private def pairOp (A B : SiteOp q) : Matrix (PP q) (PP q) ℂ :=
  (A ⊗ₖ B).submatrix (Equiv.prodProdProdComm _ _ _ _) (Equiv.prodProdProdComm _ _ _ _)

private theorem pairOp_trace (A B : SiteOp q) : (pairOp A B).trace = A.trace * B.trace := by
  rw [← Matrix.trace_kronecker]
  exact Equiv.sum_comp (Equiv.prodProdProdComm (Fin q) (Fin q) (Fin q) (Fin q))
    (fun p => (A ⊗ₖ B) p p)

private theorem pairOp_mul (A B C D : SiteOp q) :
    pairOp A B * pairOp C D = pairOp (A * C) (B * D) := by
  simp only [pairOp, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

private theorem pairOp_one : pairOp (1 : SiteOp q) 1 = 1 := by
  simp only [pairOp, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem pairOp_swap : pairOp (siteSwap q) (siteSwap q) = swapIdx (Fin q × Fin q) := by
  ext ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩
  simp only [pairOp, siteSwap, swapIdx, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Equiv.prodProdProdComm_apply, Matrix.of_apply, Prod.mk.injEq]
  by_cases h1 : a = c' <;> by_cases h2 : c = a' <;> by_cases h3 : b = d' <;> by_cases h4 : d = b' <;>
    simp [h1, h2, h3, h4]

/-- The spectator factor of a product operator. -/
private def restOp (e : Gate n) (X : Fin n → SiteOp q) :
    Matrix (Rest e → Dbl q) (Rest e → Dbl q) ℂ :=
  fun r r' => ∏ k : Rest e, X k.1 (r k) (r' k)

private theorem prodOp_split (e : Gate n) (X : Fin n → SiteOp q) :
    prodOp X = (pairOp (X e.fst) (X e.snd) ⊗ₖ restOp e X).submatrix (splitW e) (splitW e) := by
  ext f g
  simp only [prodOp, Matrix.submatrix_apply]
  rw [prod_split e]
  rfl

/-- `V ⊗ V` for the gate unitary, indexed by the pair. -/
private def pairGate (u : U (q * q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  (u : Matrix (Fin (q * q)) (Fin (q * q)) ℂ).submatrix finProdFinEquiv finProdFinEquiv

private theorem dbl_split (e : Gate n) (u : U (q * q)) :
    dbl (twoSiteGate e u) =
      ((pairGate u ⊗ₖ pairGate u) ⊗ₖ (1 : Matrix (Rest e → Dbl q) (Rest e → Dbl q) ℂ)).submatrix
        (splitW e) (splitW e) := by
  ext f g
  have hR : ((splitW e f).2 = (splitW e g).2) ↔ ∀ k, k ≠ e.fst → k ≠ e.snd → f k = g k := by
    constructor
    · intro h k h1 h2
      exact congrFun h ⟨k, h1, h2⟩
    · intro h
      funext k
      exact h k.1 k.2.1 k.2.2
  show dbl (twoSiteGate e u) f g = (pairGate u ⊗ₖ pairGate u) (splitW e f).1 (splitW e g).1 *
    (1 : Matrix (Rest e → Dbl q) (Rest e → Dbl q) ℂ) (splitW e f).2 (splitW e g).2
  simp only [dbl, twoSiteGate, Matrix.one_apply]
  by_cases h : ∀ k, k ≠ e.fst → k ≠ e.snd → f k = g k
  · have h1 : ∀ k, k ≠ e.fst → k ≠ e.snd → (f k).1 = (g k).1 := fun k a b => by rw [h k a b]
    have h2 : ∀ k, k ≠ e.fst → k ≠ e.snd → (f k).2 = (g k).2 := fun k a b => by rw [h k a b]
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hR.2 h), mul_one]
    rfl
  · rw [ite_eq_right (fun h' => h (hR.1 h')), mul_zero]
    by_cases h1 : ∀ k, k ≠ e.fst → k ≠ e.snd → (f k).1 = (g k).1
    · by_cases h2 : ∀ k, k ≠ e.fst → k ≠ e.snd → (f k).2 = (g k).2
      · exact absurd (fun k a b => Prod.ext (h1 k a b) (h2 k a b)) h
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private theorem conj_split (e : Gate n) (X : Fin n → SiteOp q) (u : U (q * q)) :
    dbl (twoSiteGate e u) * prodOp X * (dbl (twoSiteGate e u))ᴴ =
      (((pairGate u ⊗ₖ pairGate u) * pairOp (X e.fst) (X e.snd) * (pairGate u ⊗ₖ pairGate u)ᴴ) ⊗ₖ
        restOp e X).submatrix (splitW e) (splitW e) := by
  rw [dbl_split, prodOp_split, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private theorem prodOp_onPair (e : Gate n) (Y : SiteOp q) (X : Fin n → SiteOp q) (f g : W n q) :
    prodOp (onPair e Y X) f g = pairOp Y Y (splitW e f).1 (splitW e g).1 * restOp e X
      (splitW e f).2 (splitW e g).2 := by
  have h1 : ∀ k : Rest e, onPair e Y X k.1 = X k.1 := fun k => by
    simp [onPair, k.2.1, k.2.2]
  have h2 : onPair e Y X e.fst = Y := by simp [onPair]
  have h3 : onPair e Y X e.snd = Y := by simp [onPair]
  simp only [prodOp, restOp]
  rw [prod_split e, h2, h3, Finset.prod_congr rfl (fun k _ => by rw [h1 k])]
  rfl

/-- The gate formula on products: site operators off `e` are spectators, and the pair becomes
`α (1 ⊗ 1) + γ (S ⊗ S)`, with `α = gateCoeffA a b` and `γ = gateCoeffA b a`. -/
theorem gateMoment_prodOp (hq : 2 ≤ q) (e : Gate n) (X : Fin n → SiteOp q) :
    gateMoment e (prodOp X) =
      gateCoeffA ((X e.fst).trace * (X e.snd).trace)
        ((siteSwap q * X e.fst).trace * (siteSwap q * X e.snd).trace) q • prodOp (onPair e 1 X) +
      gateCoeffA ((siteSwap q * X e.fst).trace * (siteSwap q * X e.snd).trace)
        ((X e.fst).trace * (X e.snd).trace) q • prodOp (onPair e (siteSwap q) X) := by
  have hd : 2 ≤ q * q := by nlinarith
  have hc : ((q * q : ℕ) : ℂ) = (q : ℂ) ^ 2 := by push_cast; ring
  have hc2 : (((q : ℂ) ^ 2) ^ 2) = (q : ℂ) ^ 4 := by ring
  ext f g
  have hint : ∀ u : U (q * q), (dbl (twoSiteGate e u) * prodOp X * (dbl (twoSiteGate e u))ᴴ) f g =
      ((pairGate u ⊗ₖ pairGate u) * pairOp (X e.fst) (X e.snd) * (pairGate u ⊗ₖ pairGate u)ᴴ)
        (splitW e f).1 (splitW e g).1 * restOp e X (splitW e f).2 (splitW e g).2 := fun u => by
    rw [conj_split]
    rfl
  have hT := twirl_general (ι := Fin q × Fin q) finProdFinEquiv hd (pairOp (X e.fst) (X e.snd))
    (splitW e f).1 (splitW e g).1
  have hS : (swapIdx (Fin q × Fin q) * pairOp (X e.fst) (X e.snd)).trace =
      (siteSwap q * X e.fst).trace * (siteSwap q * X e.snd).trace := by
    rw [← pairOp_swap, pairOp_mul, pairOp_trace]
  rw [pairOp_trace, hS, hc, hc2] at hT
  have hL : gateMoment e (prodOp X) f g = ∫ u : U (q * q),
      ((pairGate u ⊗ₖ pairGate u) * pairOp (X e.fst) (X e.snd) * (pairGate u ⊗ₖ pairGate u)ᴴ)
        (splitW e f).1 (splitW e g).1 * restOp e X (splitW e f).2 (splitW e g).2
      ∂(haar : Measure (U (q * q))) := by
    simp only [← hint]
    rfl
  have hT' : ∫ u : U (q * q),
      ((pairGate u ⊗ₖ pairGate u) * pairOp (X e.fst) (X e.snd) * (pairGate u ⊗ₖ pairGate u)ᴴ)
        (splitW e f).1 (splitW e g).1 ∂(haar : Measure (U (q * q))) = _ := hT
  rw [hL, integral_mul_const, hT']
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, prodOp_onPair, pairOp_one,
    pairOp_swap, gateCoeffA]
  ring

end BlockEquilibration
