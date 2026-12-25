import RqcLean.Matrix.Adjoint
import RqcLean.Probability.Integrable
import Designs.Model.TwoQueries.CircuitMeasure
import Designs.TwoCopies.VoterReduction.MixedUnitary
import Designs.Model.Segments
import RqcLean.Matrix.KroneckerProduct

/-!
# Strong `k`-designs: monotonicity

TEX (`Notes/02_12_strong_designs_brickwork_arbitrary.tex`) Proposition 2: composing an ensemble with independent
unitaries before and after it does not increase its error. For the law `ν_S` of a schedule this reads: adding
independent segments before or after `S` does not increase the strong error on any word, nor the parallel error of
any sector, for the law and for the inverse law.

## Method

For fixed unitaries `Z`, `X`, each query of `Z Y X` is `a · Q(Y) · b` with unitaries `a`, `b` that depend only on
`Z`, `X` and the letter (`apply_mul3`). The factor `b` is absorbed into the channel before the query and `a` into
the channel after it (or into the measurement): `absorb` is the resulting experiment, and
`kProb w (absorb w c Z X) Y = kProb w c (Z Y X)` (`kProb_absorb`). The parallel sectors are simpler, as
`U ↦ U^{⊗p} ⊗ Ū^{⊗p'}` is multiplicative (`parRep_mul`); `absorbPar` moves the factors into the input state and the
measurement. Haar measure is invariant under `U ↦ Z U X`. The error of the composed ensemble is then an average over
`(Z, X)` of errors of the original ensemble (Fubini), and the total variation distance is convex
(`tv_integral_le`).

## Main results

* `wordErrLe_sand`, `parErrLe_sand`: the abstract statement for `Z Y X` with `Y` from a base ensemble and `(Z, X)`
  independent of it.
* `wordErrLe_cat_left`, `wordErrLe_cat_right`, `sErrLe_cat_left`, `sErrLe_cat_right`, `sErrLe_cat_sandwich`: the
  strong error of `cat B S`, `cat S A`, `cat (cat B S) A` is at most that of `S`.
* `parErrLe_cat_left`, `parErrLe_cat_right`, `aFwdLe_cat_left`, `aFwdLe_cat_right`: the same for the parallel
  error of the law; `parErrLe_inv_cat_left`, `parErrLe_inv_cat_right`, `aFwdLe_inv_cat_left`,
  `aFwdLe_inv_cat_right`: for the inverse law; `mErrLe_cat_left`, `mErrLe_cat_right`: for `m`.
* `sErrLe_mono`, `mErrLe_mono`, `parErrLe_mono`: a bound on the error implies every larger bound.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Haar measure is invariant under left and right multiplication -/

instance instIsMulLeftInvariantHaar (ι : Type*) [Fintype ι] [DecidableEq ι] : (haar ι).IsMulLeftInvariant := by
  rw [haar_eq_haarι]; infer_instance

instance instIsMulRightInvariantHaar (ι : Type*) [Fintype ι] [DecidableEq ι] : (haar ι).IsMulRightInvariant := by
  rw [haar_eq_haarι]; infer_instance

/-- `E_Haar f(Z U X) = E_Haar f(U)`. -/
theorem haarLaw_mul (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) (Z X : UG (Reg n q)) :
    haarLaw (fun U => f ((Z : Matrix (Reg n q) (Reg n q) ℂ) * U * (X : Matrix (Reg n q) (Reg n q) ℂ))) =
      haarLaw f := by
  unfold haarLaw
  have h1 := integral_mul_right_eq_self (μ := haar (Reg n q))
    (fun U : UG (Reg n q) => f ((U : Matrix (Reg n q) (Reg n q) ℂ) * (X : Matrix (Reg n q) (Reg n q) ℂ))) Z⁻¹
  have h2 := integral_mul_right_eq_self (μ := haar (Reg n q))
    (fun U : UG (Reg n q) => f (U : Matrix (Reg n q) (Reg n q) ℂ)) X
  have h3 := integral_mul_left_eq_self (μ := haar (Reg n q))
    (fun U : UG (Reg n q) => f ((U : Matrix (Reg n q) (Reg n q) ℂ) * (X : Matrix (Reg n q) (Reg n q) ℂ))) Z
  simp only [Submonoid.coe_mul] at h1 h2 h3
  rw [← h2, ← h3]

/-! ## Unitaries -/

/-- The circuit of `S` as an element of the unitary group. -/
def circU {L : ℕ} (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q)) : UG (Reg n q) :=
  ⟨circuit S g, circuit_mem_unitary S g⟩

theorem continuous_circU {L : ℕ} (S : Fin L → Edge n) : Continuous (circU (q := q) S) :=
  (continuous_circuit S).subtype_mk _

theorem transpose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (h : X ∈ unitaryGroup ι ℂ) : Xᵀ ∈ unitaryGroup ι ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose]
  have h1 := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup h
  have h2 : Xᵀ * (Xᵀ)ᴴ = (Xᴴ * X)ᵀ := by
    ext i j; simp [mul_apply, mul_comm]
  rw [h2, h1, transpose_one]

theorem map_star_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (h : X ∈ unitaryGroup ι ℂ) : X.map star ∈ unitaryGroup ι ℂ := by
  have : X.map star = (Xᴴ)ᵀ := by ext i j; simp
  rw [this]
  exact transpose_mem_unitaryGroup (Rqc.conjTranspose_mem_unitaryGroup h)

theorem map_star_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j; simp [mul_apply]

/-! ## Queries of a product -/

/-- The left factor: `Q(Z Y X) = qLeft Q Z X * Q(Y) * qRight Q Z X`. -/
def qLeft {ι : Type*} : Query → Matrix ι ι ℂ → Matrix ι ι ℂ → Matrix ι ι ℂ
  | .fwd, Z, _ => Z
  | .trans, _, X => Xᵀ
  | .adj, _, X => Xᴴ
  | .conj, Z, _ => Z.map star

/-- The right factor: `Q(Z Y X) = qLeft Q Z X * Q(Y) * qRight Q Z X`. -/
def qRight {ι : Type*} : Query → Matrix ι ι ℂ → Matrix ι ι ℂ → Matrix ι ι ℂ
  | .fwd, _, X => X
  | .trans, Z, _ => Zᵀ
  | .adj, Z, _ => Zᴴ
  | .conj, _, X => X.map star

theorem apply_mul3 {ι : Type*} [Fintype ι] (Q : Query) (Z Y X : Matrix ι ι ℂ) :
    Q.apply (Z * Y * X) = qLeft Q Z X * Q.apply Y * qRight Q Z X := by
  cases Q <;> simp [Query.apply, qLeft, qRight, transpose_mul, conjTranspose_mul, Matrix.mul_assoc]

theorem qLeft_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Query) {Z X : Matrix ι ι ℂ}
    (hZ : Z ∈ unitaryGroup ι ℂ) (hX : X ∈ unitaryGroup ι ℂ) : qLeft Q Z X ∈ unitaryGroup ι ℂ := by
  cases Q
  · exact hZ
  · exact transpose_mem_unitaryGroup hX
  · exact Rqc.conjTranspose_mem_unitaryGroup hX
  · exact map_star_mem_unitaryGroup hZ

theorem qRight_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Query) {Z X : Matrix ι ι ℂ}
    (hZ : Z ∈ unitaryGroup ι ℂ) (hX : X ∈ unitaryGroup ι ℂ) : qRight Q Z X ∈ unitaryGroup ι ℂ := by
  cases Q
  · exact hX
  · exact transpose_mem_unitaryGroup hZ
  · exact Rqc.conjTranspose_mem_unitaryGroup hZ
  · exact map_star_mem_unitaryGroup hX

/-! ## Operators on system and ancilla -/

/-- `A ⊗ 1` on a system and the ancilla `α`. -/
abbrev ext1 {ι : Type*} (α : Type*) [DecidableEq α] (A : Matrix ι ι ℂ) : Matrix (ι × α) (ι × α) ℂ :=
  A ⊗ₖ (1 : Matrix α α ℂ)

theorem ext1_mul {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (A B : Matrix ι ι ℂ) :
    ext1 α (A * B) = ext1 α A * ext1 α B := by
  rw [ext1, ext1, ext1, ← mul_kronecker_mul, Matrix.one_mul]

theorem conjTranspose_ext1 {ι α : Type*} [DecidableEq α] (A : Matrix ι ι ℂ) :
    (ext1 α A)ᴴ = ext1 α Aᴴ := by
  rw [ext1, ext1, conjTranspose_kronecker, conjTranspose_one]

theorem ext1_one {ι α : Type*} [DecidableEq ι] [DecidableEq α] : ext1 α (1 : Matrix ι ι ℂ) = 1 :=
  one_kronecker_one

theorem ext1_unitary {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {A : Matrix ι ι ℂ}
    (h : A ∈ unitaryGroup ι ℂ) : (ext1 α A)ᴴ * ext1 α A = 1 := by
  rw [conjTranspose_ext1, ← ext1_mul, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup h, ext1_one]

/-! ## Absorbing fixed unitaries into an experiment -/

section Absorb

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

/-- The left factor after the last query of `w` (`1` for the empty word). -/
def lastA (α : Type*) [DecidableEq α] {r : ℕ} (w : Word r) (Z X : Matrix (Reg n q) (Reg n q) ℂ) :
    Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  if h : r = 0 then 1 else ext1 α (qLeft (w ⟨r - 1, by omega⟩) Z X)

/-- The left factor of the query before query `j` (`1` for `j = 0`). -/
def prevA (α : Type*) [DecidableEq α] {r : ℕ} (w : Word r) (Z X : Matrix (Reg n q) (Reg n q) ℂ) (j : Fin r) :
    Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  if h : j.1 = 0 then 1 else ext1 α (qLeft (w ⟨j.1 - 1, by omega⟩) Z X)

/-- The channels of the absorbed experiment: `K'_j = (b_j ⊗ 1) K_j (a_{j−1} ⊗ 1)`. -/
def absorbK {r : ℕ} (w : Word r) (K : Fin r → κ → Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (Z X : Matrix (Reg n q) (Reg n q) ℂ) (j : Fin r) (i : κ) : Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  ext1 α (qRight (w j) Z X) * K j i * prevA α w Z X j

omit [Fintype α] in
theorem prevA_castSucc {r : ℕ} (w : Word (r + 1)) (Z X : Matrix (Reg n q) (Reg n q) ℂ) (j : Fin r) :
    prevA α w Z X j.castSucc = prevA α (fun j => w j.castSucc) Z X j := by
  unfold prevA
  simp only [Fin.val_castSucc]
  split_ifs
  · rfl
  · rfl

omit [Fintype α] in
theorem lastA_succ {r : ℕ} (w : Word (r + 1)) (Z X : Matrix (Reg n q) (Reg n q) ℂ) :
    lastA α w Z X = ext1 α (qLeft (w (Fin.last r)) Z X) := by
  unfold lastA
  simp only [Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
  rfl

theorem prevA_unitary {r : ℕ} (w : Word r) {Z X : Matrix (Reg n q) (Reg n q) ℂ}
    (hZ : Z ∈ unitaryGroup (Reg n q) ℂ) (hX : X ∈ unitaryGroup (Reg n q) ℂ) (j : Fin r) :
    (prevA α w Z X j)ᴴ * prevA α w Z X j = 1 := by
  unfold prevA
  split_ifs
  · simp
  · exact ext1_unitary (qLeft_mem _ hZ hX)

theorem lastA_unitary {r : ℕ} (w : Word r) {Z X : Matrix (Reg n q) (Reg n q) ℂ}
    (hZ : Z ∈ unitaryGroup (Reg n q) ℂ) (hX : X ∈ unitaryGroup (Reg n q) ℂ) :
    (lastA α w Z X)ᴴ * lastA α w Z X = 1 := by
  unfold lastA
  split_ifs
  · simp
  · exact ext1_unitary (qLeft_mem _ hZ hX)

/-- One round with the factors moved out. -/
theorem queryStep_mul3 (Q : Query) (Z Y X : Matrix (Reg n q) (Reg n q) ℂ)
    (K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ) (P F : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    queryStep Q (Z * Y * X) K (P * F * Pᴴ) =
      ext1 α (qLeft Q Z X) * queryStep Q Y (fun i => ext1 α (qRight Q Z X) * K i * P) F *
        (ext1 α (qLeft Q Z X))ᴴ := by
  simp only [queryStep, krausApply, ext1]
  rw [apply_mul3, kron_one_mul, kron_one_mul]
  simp only [conjTranspose_mul, Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul]

theorem foldl_absorb (Z Y X : Matrix (Reg n q) (Reg n q) ℂ) :
    ∀ (r : ℕ) (w : Word r) (K : Fin r → κ → Matrix (Reg n q × α) (Reg n q × α) ℂ)
      (X0 : Matrix (Reg n q × α) (Reg n q × α) ℂ),
      Fin.foldl r (fun S j => queryStep (w j) (Z * Y * X) (K j) S) X0 =
        lastA α w Z X * Fin.foldl r (fun S j => queryStep (w j) Y (absorbK w K Z X j) S) X0 *
          (lastA α w Z X)ᴴ
  | 0, w, K, X0 => by simp [lastA]
  | r + 1, w, K, X0 => by
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    have ih := foldl_absorb Z Y X r (fun j => w j.castSucc) (fun j => K j.castSucc) X0
    have hK : ∀ j : Fin r, absorbK w K Z X j.castSucc = absorbK (fun j => w j.castSucc) (fun j => K j.castSucc) Z X j := by
      intro j
      funext i
      simp only [absorbK, prevA_castSucc]
    simp only [hK]
    rw [ih, queryStep_mul3, lastA_succ]
    congr 3

/-- The experiment `c` with the fixed unitaries `Z` (after) and `X` (before) absorbed. -/
def absorb {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (Z X : Matrix (Reg n q) (Reg n q) ℂ)
    (hZ : Z ∈ unitaryGroup (Reg n q) ℂ) (hX : X ∈ unitaryGroup (Reg n q) ℂ) : KComb n q r α κ Ω where
  ρ := c.ρ
  ρ_psd := c.ρ_psd
  ρ_trace := c.ρ_trace
  K := absorbK w c.K Z X
  K_tp := by
    intro j
    have hb := ext1_unitary (α := α) (qRight_mem (w j) hZ hX)
    have h1 : ∀ i, (absorbK w c.K Z X j i)ᴴ * absorbK w c.K Z X j i =
        (prevA α w Z X j)ᴴ * ((c.K j i)ᴴ * c.K j i) * prevA α w Z X j := by
      intro i
      simp only [absorbK, conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ext1 α (qRight (w j) Z X))ᴴ, hb, Matrix.one_mul]
    simp only [h1, ← Finset.sum_mul, ← Finset.mul_sum, c.K_tp j, Matrix.mul_one]
    exact prevA_unitary w hZ hX j
  M := fun o => (lastA α w Z X)ᴴ * c.M o * lastA α w Z X
  M_psd := fun o => (c.M_psd o).conjTranspose_mul_mul_same _
  M_sum := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, c.M_sum, Matrix.mul_one]
    exact lastA_unitary w hZ hX

theorem trace_mul_conj {β : Type*} [Fintype β] (M A F : Matrix β β ℂ) :
    (Aᴴ * M * A * F).trace = (M * (A * F * Aᴴ)).trace := by
  rw [← Matrix.mul_assoc M, ← Matrix.mul_assoc M, Matrix.trace_mul_comm _ Aᴴ, ← Matrix.mul_assoc Aᴴ,
    ← Matrix.mul_assoc Aᴴ]

theorem kProb_absorb {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) {Z X : Matrix (Reg n q) (Reg n q) ℂ}
    (hZ : Z ∈ unitaryGroup (Reg n q) ℂ) (hX : X ∈ unitaryGroup (Reg n q) ℂ)
    (Y : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    kProb w (absorb w c Z X hZ hX) Y o = kProb w c (Z * Y * X) o := by
  unfold kProb kOutput
  rw [foldl_absorb]
  simp only [absorb]
  rw [trace_mul_conj]

end Absorb

/-! ## The parallel representation is multiplicative -/

section Par

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]

theorem parRep_mul (p p' : ℕ) (A B : Matrix (Reg n q) (Reg n q) ℂ) :
    parRep p p' (A * B) = parRep p p' A * parRep p p' B := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [parRep, of_apply, Matrix.mul_apply, star_sum, star_mul']
  rw [Finset.prod_univ_sum, Finset.prod_univ_sum, Fintype.piFinset_univ, Fintype.piFinset_univ,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun z1 _ => Finset.sum_congr rfl fun z2 _ => ?_
  simp only [Finset.prod_mul_distrib]
  ring

theorem parRep_conjTranspose (p p' : ℕ) (A : Matrix (Reg n q) (Reg n q) ℂ) :
    parRep p p' Aᴴ = (parRep p p' A)ᴴ := by
  ext x y
  simp [parRep, conjTranspose_apply, star_prod]

theorem parRep_one (p p' : ℕ) : parRep p p' (1 : Matrix (Reg n q) (Reg n q) ℂ) = 1 := by
  ext x y
  simp only [parRep, of_apply, one_apply]
  simp only [apply_ite star, star_one, star_zero, Finset.prod_boole, Finset.mem_univ, true_implies]
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have e1 : (∀ i, x1 i = y1 i) ↔ x1 = y1 := funext_iff.symm
  have e2 : (∀ j, x2 j = y2 j) ↔ x2 = y2 := funext_iff.symm
  simp only [e1, e2, Prod.mk.injEq]
  by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;> simp [h1, h2]

theorem parRep_mem (p p' : ℕ) {Z : Matrix (Reg n q) (Reg n q) ℂ} (hZ : Z ∈ unitaryGroup (Reg n q) ℂ) :
    parRep p p' Z ∈ unitaryGroup (PReg n q p p') ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, ← parRep_conjTranspose, ← parRep_mul,
    Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hZ, parRep_one]

/-- The parallel test `t` with the fixed unitaries `Z` (after) and `X` (before) absorbed into the measurement and the
input state. -/
def absorbPar {p p' : ℕ} (t : ParTest n q p p' α Ω) (Z X : Matrix (Reg n q) (Reg n q) ℂ)
    (hZ : Z ∈ unitaryGroup (Reg n q) ℂ) (hX : X ∈ unitaryGroup (Reg n q) ℂ) : ParTest n q p p' α Ω where
  ρ := ext1 α (parRep p p' X) * t.ρ * (ext1 α (parRep p p' X))ᴴ
  ρ_psd := t.ρ_psd.mul_mul_conjTranspose_same _
  ρ_trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ext1_unitary (parRep_mem p p' hX), Matrix.one_mul, t.ρ_trace]
  M := fun o => (ext1 α (parRep p p' Z))ᴴ * t.M o * ext1 α (parRep p p' Z)
  M_psd := fun o => (t.M_psd o).conjTranspose_mul_mul_same _
  M_sum := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, t.M_sum, Matrix.mul_one]
    exact ext1_unitary (parRep_mem p p' hZ)

theorem parProb_absorbPar {p p' : ℕ} (t : ParTest n q p p' α Ω) {Z X : Matrix (Reg n q) (Reg n q) ℂ}
    (hZ : Z ∈ unitaryGroup (Reg n q) ℂ) (hX : X ∈ unitaryGroup (Reg n q) ℂ) (Y : Matrix (Reg n q) (Reg n q) ℂ)
    (o : Ω) : parProb (absorbPar t Z X hZ hX) Y o = parProb t (Z * Y * X) o := by
  unfold parProb
  simp only [absorbPar]
  rw [trace_mul_conj]
  congr 3
  simp only [parRep_mul, kron_one_mul, conjTranspose_mul, Matrix.mul_assoc]

end Par

/-! ## Continuity -/

section Cont

variable {G : Type*} [TopologicalSpace G]

theorem continuous_query_apply {ι : Type*} (Q : Query) {Ψ : G → Matrix ι ι ℂ} (hΨ : Continuous Ψ) :
    Continuous fun g => Q.apply (Ψ g) := by
  cases Q
  · exact hΨ
  · exact hΨ.matrix_transpose
  · exact hΨ.matrix_conjTranspose
  · exact hΨ.matrix_map continuous_star

theorem continuous_kron_one {ι α : Type*} [DecidableEq α] {Ψ : G → Matrix ι ι ℂ} (hΨ : Continuous Ψ) :
    Continuous fun g => Ψ g ⊗ₖ (1 : Matrix α α ℂ) :=
  continuous_matrix fun x y => (hΨ.matrix_elem x.1 y.1).mul continuous_const

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

theorem continuous_queryStep (Q : Query) {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ)
    (K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ) {Φ : G → Matrix (Reg n q × α) (Reg n q × α) ℂ}
    (hΦ : Continuous Φ) : Continuous fun g => queryStep Q (Ψ g) K (Φ g) := by
  unfold queryStep krausApply
  have h1 := continuous_kron_one (α := α) (continuous_query_apply Q hΨ)
  exact (h1.matrix_mul (continuous_finsetSum _ fun i _ =>
    (continuous_const.matrix_mul hΦ).matrix_mul continuous_const)).matrix_mul h1.matrix_conjTranspose

theorem continuous_foldl {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    ∀ (r : ℕ) (w : Word r) (K : Fin r → κ → Matrix (Reg n q × α) (Reg n q × α) ℂ)
      (X0 : Matrix (Reg n q × α) (Reg n q × α) ℂ),
      Continuous fun g => Fin.foldl r (fun S j => queryStep (w j) (Ψ g) (K j) S) X0
  | 0, w, K, X0 => by simp only [Fin.foldl_zero]; exact continuous_const
  | r + 1, w, K, X0 => by
    simp only [Fin.foldl_succ_last]
    exact continuous_queryStep _ hΨ _
      (continuous_foldl hΨ r (fun j => w j.castSucc) (fun j => K j.castSucc) X0)

theorem continuous_kProb {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ}
    (hΨ : Continuous Ψ) (o : Ω) : Continuous fun g => kProb w c (Ψ g) o := by
  unfold kProb kOutput
  exact Complex.continuous_re.comp
    ((continuous_const.matrix_mul (continuous_foldl hΨ r w c.K c.ρ)).matrix_trace)

theorem continuous_parRep (p p' : ℕ) {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    Continuous fun g => parRep p p' (Ψ g) :=
  continuous_matrix fun _ _ => (continuous_finsetProd _ fun _ _ => hΨ.matrix_elem _ _).mul
    (continuous_finsetProd _ fun _ _ => (hΨ.matrix_elem _ _).star)

theorem continuous_parProb {p p' : ℕ} (t : ParTest n q p p' α Ω) {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ}
    (hΨ : Continuous Ψ) (o : Ω) : Continuous fun g => parProb t (Ψ g) o := by
  unfold parProb
  have h1 := continuous_kron_one (α := α) (continuous_parRep p p' hΨ)
  exact Complex.continuous_re.comp ((continuous_const.matrix_mul
    ((h1.matrix_mul continuous_const).matrix_mul h1.matrix_conjTranspose)).matrix_trace)

end Cont

/-! ## Convexity of the total variation distance -/

theorem tv_integral_le {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    {β : Type*} [Fintype β] (P H : Ω' → β → ℝ) (hP : ∀ b, Integrable (fun ω => P ω b) ν)
    (hH : ∀ b, Integrable (fun ω => H ω b) ν) {ε : ℝ} (h : ∀ ω, tv (P ω) (H ω) ≤ ε) :
    tv (fun b => ∫ ω, P ω b ∂ν) (fun b => ∫ ω, H ω b ∂ν) ≤ ε := by
  unfold tv at h ⊢
  have hint : ∀ b, Integrable (fun ω => |P ω b - H ω b|) ν := fun b => ((hP b).sub (hH b)).abs
  calc (1 / 2) * ∑ b, |∫ ω, P ω b ∂ν - ∫ ω, H ω b ∂ν|
      = (1 / 2) * ∑ b, |∫ ω, (P ω b - H ω b) ∂ν| := by
        simp_rw [integral_sub (hP _) (hH _)]
    _ ≤ (1 / 2) * ∑ b, ∫ ω, |P ω b - H ω b| ∂ν := by
        gcongr with b
        exact abs_integral_le_integral_abs
    _ = ∫ ω, (1 / 2) * ∑ b, |P ω b - H ω b| ∂ν := by
        rw [integral_const_mul, integral_finsetSum _ fun b _ => hint b]
    _ ≤ ∫ _ω, ε ∂ν := integral_mono ((integrable_finsetSum _ fun b _ => hint b).const_mul _)
        (integrable_const ε) h
    _ = ε := by simp

/-! ## The abstract monotonicity -/

section Sand

variable {Ωs G : Type*} [TopologicalSpace Ωs] [CompactSpace Ωs] [MeasurableSpace Ωs] [BorelSpace Ωs]
  [SecondCountableTopology Ωs] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

/-- The law of `Y g` with `g ~ μ`. -/
def baseAvg (μ : Measure G) (Y : G → Matrix (Reg n q) (Reg n q) ℂ) : Avg n q :=
  fun f => ∫ g, f (Y g) ∂μ

/-- The law of `Z ω · Y g · X ω` with independent `ω ~ ν`, `g ~ μ`. -/
def sandAvg (ν : Measure Ωs) (μ : Measure G) (Y : G → Matrix (Reg n q) (Reg n q) ℂ) (Zf Xf : Ωs → UG (Reg n q)) :
    Avg n q :=
  fun f => ∫ p, f ((Zf p.1 : Matrix (Reg n q) (Reg n q) ℂ) * Y p.2 * (Xf p.1 : Matrix (Reg n q) (Reg n q) ℂ))
    ∂ν.prod μ

variable (ν : Measure Ωs) [IsProbabilityMeasure ν] (μ : Measure G) [IsProbabilityMeasure μ]
  {Y : G → Matrix (Reg n q) (Reg n q) ℂ} (hY : Continuous Y) {Zf Xf : Ωs → UG (Reg n q)}
  (hZ : Continuous Zf) (hX : Continuous Xf)
include hY hZ hX

omit hY hZ hX in
/-- The core of the monotonicity: against Haar, `sandAvg` is the `ν`-average of `baseAvg` with the fixed unitaries
of `ω` absorbed (`Fω ω U = F (Z ω · U · X ω)`), and the total variation distance is convex. -/
theorem tv_sand_le {Ω : Type*} [Fintype Ω] (F : Matrix (Reg n q) (Reg n q) ℂ → Ω → ℝ)
    (hcont : ∀ o, Continuous fun p : Ωs × G =>
      F ((Zf p.1 : Matrix (Reg n q) (Reg n q) ℂ) * Y p.2 * (Xf p.1 : Matrix (Reg n q) (Reg n q) ℂ)) o)
    (Fω : Ωs → Matrix (Reg n q) (Reg n q) ℂ → Ω → ℝ)
    (hFω : ∀ ω U o, Fω ω U o =
      F ((Zf ω : Matrix (Reg n q) (Reg n q) ℂ) * U * (Xf ω : Matrix (Reg n q) (Reg n q) ℂ)) o)
    {ε : ℝ} (h : ∀ ω, tv (fun o => baseAvg μ Y (fun U => Fω ω U o)) (fun o => haarLaw (fun U => Fω ω U o)) ≤ ε) :
    tv (fun o => sandAvg ν μ Y Zf Xf (fun U => F U o)) (fun o => haarLaw (fun U => F U o)) ≤ ε := by
  have hint : ∀ o, Integrable (fun p : Ωs × G =>
      F ((Zf p.1 : Matrix (Reg n q) (Reg n q) ℂ) * Y p.2 * (Xf p.1 : Matrix (Reg n q) (Reg n q) ℂ)) o) (ν.prod μ) :=
    fun o => Rqc.integrable_of_continuous _ (hcont o)
  have hH : ∀ ω o, haarLaw (fun U => Fω ω U o) = haarLaw (fun U => F U o) := by
    intro ω o
    simp only [hFω]
    exact haarLaw_mul (fun U => F U o) (Zf ω) (Xf ω)
  have e1 : ∀ o, sandAvg ν μ Y Zf Xf (fun U => F U o) = ∫ ω, baseAvg μ Y (fun U => Fω ω U o) ∂ν := by
    intro o
    simp only [sandAvg, baseAvg, hFω]
    exact integral_prod _ (hint o)
  have e2 : ∀ o, haarLaw (fun U => F U o) = ∫ ω, haarLaw (fun U => Fω ω U o) ∂ν := by
    intro o
    simp only [hH, integral_const, probReal_univ, one_smul]
  rw [show (fun o => sandAvg ν μ Y Zf Xf (fun U => F U o)) = _ from funext e1,
    show (fun o => haarLaw (fun U => F U o)) = _ from funext e2]
  refine tv_integral_le ν _ _ (fun o => ?_) (fun o => ?_) h
  · simp only [baseAvg, hFω]
    exact (hint o).integral_prod_left
  · simp only [hH]
    exact integrable_const _

omit [CompactSpace Ωs] [MeasurableSpace Ωs] [BorelSpace Ωs] [SecondCountableTopology Ωs] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem continuous_sand : Continuous fun p : Ωs × G =>
    (Zf p.1 : Matrix (Reg n q) (Reg n q) ℂ) * Y p.2 * (Xf p.1 : Matrix (Reg n q) (Reg n q) ℂ) :=
  ((continuous_subtype_val.comp (hZ.comp continuous_fst)).matrix_mul (hY.comp continuous_snd)).matrix_mul
    (continuous_subtype_val.comp (hX.comp continuous_fst))

/-- Monotonicity of the error on a word, abstractly. -/
theorem wordErrLe_sand {r : ℕ} (w : Word r) {ε : ℝ} (h : WordErrLe (baseAvg μ Y) w ε) :
    WordErrLe (sandAvg ν μ Y Zf Xf) w ε := by
  intro α κ Ω _ _ _ _ _ c
  exact tv_sand_le ν μ (fun U o => kProb w c U o)
    (fun o => continuous_kProb w c (continuous_sand hY hZ hX) o)
    (fun ω U o => kProb w (absorb w c (Zf ω) (Xf ω) (Zf ω).2 (Xf ω).2) U o)
    (fun ω U o => kProb_absorb w c _ _ U o) (fun ω => h _ _ _ _)

/-- Monotonicity of the parallel error of a sector, abstractly. -/
theorem parErrLe_sand {p p' : ℕ} {ε : ℝ} (h : ParErrLe (baseAvg μ Y) p p' ε) :
    ParErrLe (sandAvg ν μ Y Zf Xf) p p' ε := by
  intro α Ω _ _ _ t
  exact tv_sand_le ν μ (fun U o => parProb t U o)
    (fun o => continuous_parProb t (continuous_sand hY hZ hX) o)
    (fun ω U o => parProb (absorbPar t (Zf ω) (Xf ω) (Zf ω).2 (Xf ω).2) U o)
    (fun ω U o => parProb_absorbPar t _ _ U o) (fun ω => h _ _ _)

end Sand

/-! ## Segments before and after -/

section Cat

variable {a b s : ℕ}

theorem continuous_star_circU {L : ℕ} (S : Fin L → Edge n) :
    Continuous fun g => star (circU (q := q) S g) :=
  continuous_induced_rng.2 (continuous_circuit S).matrix_conjTranspose

theorem lawAvg_cat_eq_sand_left (B : Fin b → Edge n) (S : Fin s → Edge n) :
    lawAvg (q := q) (cat B S) = sandAvg (gateMeasure q b) (gateMeasure q s) (circuit S) (fun _ => 1) (circU B) := by
  funext f
  rw [lawAvg_cat]
  simp [sandAvg, circU]

theorem lawAvg_cat_eq_sand_right (S : Fin s → Edge n) (A : Fin a → Edge n) :
    lawAvg (q := q) (cat S A) = sandAvg (gateMeasure q a) (gateMeasure q s) (circuit S) (circU A) (fun _ => 1) := by
  funext f
  rw [lawAvg_cat, ← integral_prod_swap]
  simp [sandAvg, circU]

theorem lawInvAvg_cat_eq_sand_left (B : Fin b → Edge n) (S : Fin s → Edge n) :
    lawInvAvg (q := q) (cat B S) = sandAvg (gateMeasure q b) (gateMeasure q s) (fun g => (circuit S g)ᴴ)
      (fun g => star (circU B g)) (fun _ => 1) := by
  funext f
  show lawAvg (cat B S) (fun U => f Uᴴ) = _
  rw [lawAvg_cat]
  simp [sandAvg, circU, conjTranspose_mul]
  rfl

theorem lawInvAvg_cat_eq_sand_right (S : Fin s → Edge n) (A : Fin a → Edge n) :
    lawInvAvg (q := q) (cat S A) = sandAvg (gateMeasure q a) (gateMeasure q s) (fun g => (circuit S g)ᴴ)
      (fun _ => 1) (fun g => star (circU A g)) := by
  funext f
  show lawAvg (cat S A) (fun U => f Uᴴ) = _
  rw [lawAvg_cat, ← integral_prod_swap]
  simp [sandAvg, circU, conjTranspose_mul]
  rfl

theorem wordErrLe_cat_left (B : Fin b → Edge n) (S : Fin s → Edge n) {r : ℕ} (w : Word r) {ε : ℝ}
    (h : WordErrLe (lawAvg (q := q) S) w ε) : WordErrLe (lawAvg (q := q) (cat B S)) w ε := by
  rw [lawAvg_cat_eq_sand_left]
  exact wordErrLe_sand _ _ (continuous_circuit S) continuous_const (continuous_circU B) w h

theorem wordErrLe_cat_right (S : Fin s → Edge n) (A : Fin a → Edge n) {r : ℕ} (w : Word r) {ε : ℝ}
    (h : WordErrLe (lawAvg (q := q) S) w ε) : WordErrLe (lawAvg (q := q) (cat S A)) w ε := by
  rw [lawAvg_cat_eq_sand_right]
  exact wordErrLe_sand _ _ (continuous_circuit S) (continuous_circU A) continuous_const w h

theorem sErrLe_cat_left (B : Fin b → Edge n) (S : Fin s → Edge n) {k : ℕ} {ε : ℝ}
    (h : SErrLe (lawAvg (q := q) S) k ε) : SErrLe (lawAvg (q := q) (cat B S)) k ε :=
  fun r hr w => wordErrLe_cat_left B S w (h r hr w)

theorem sErrLe_cat_right (S : Fin s → Edge n) (A : Fin a → Edge n) {k : ℕ} {ε : ℝ}
    (h : SErrLe (lawAvg (q := q) S) k ε) : SErrLe (lawAvg (q := q) (cat S A)) k ε :=
  fun r hr w => wordErrLe_cat_right S A w (h r hr w)

/-- TEX Proposition 2 for the strong error: `s_k(ν_{A S B}) ≤ s_k(ν_S)`. -/
theorem sErrLe_cat_sandwich (B : Fin b → Edge n) (S : Fin s → Edge n) (A : Fin a → Edge n) {k : ℕ} {ε : ℝ}
    (h : SErrLe (lawAvg (q := q) S) k ε) : SErrLe (lawAvg (q := q) (cat (cat B S) A)) k ε :=
  sErrLe_cat_right _ A (sErrLe_cat_left B S h)

theorem parErrLe_cat_left (B : Fin b → Edge n) (S : Fin s → Edge n) {p p' : ℕ} {ε : ℝ}
    (h : ParErrLe (lawAvg (q := q) S) p p' ε) : ParErrLe (lawAvg (q := q) (cat B S)) p p' ε := by
  rw [lawAvg_cat_eq_sand_left]
  exact parErrLe_sand _ _ (continuous_circuit S) continuous_const (continuous_circU B) h

theorem parErrLe_cat_right (S : Fin s → Edge n) (A : Fin a → Edge n) {p p' : ℕ} {ε : ℝ}
    (h : ParErrLe (lawAvg (q := q) S) p p' ε) : ParErrLe (lawAvg (q := q) (cat S A)) p p' ε := by
  rw [lawAvg_cat_eq_sand_right]
  exact parErrLe_sand _ _ (continuous_circuit S) (continuous_circU A) continuous_const h

theorem parErrLe_inv_cat_left (B : Fin b → Edge n) (S : Fin s → Edge n) {p p' : ℕ} {ε : ℝ}
    (h : ParErrLe (lawInvAvg (q := q) S) p p' ε) : ParErrLe (lawInvAvg (q := q) (cat B S)) p p' ε := by
  rw [lawInvAvg_cat_eq_sand_left]
  exact parErrLe_sand _ _ (continuous_circuit S).matrix_conjTranspose (continuous_star_circU B) continuous_const h

theorem parErrLe_inv_cat_right (S : Fin s → Edge n) (A : Fin a → Edge n) {p p' : ℕ} {ε : ℝ}
    (h : ParErrLe (lawInvAvg (q := q) S) p p' ε) : ParErrLe (lawInvAvg (q := q) (cat S A)) p p' ε := by
  rw [lawInvAvg_cat_eq_sand_right]
  exact parErrLe_sand _ _ (continuous_circuit S).matrix_conjTranspose continuous_const (continuous_star_circU A) h

theorem aFwdLe_cat_left (B : Fin b → Edge n) (S : Fin s → Edge n) {k : ℕ} {ε : ℝ}
    (h : AFwdLe (lawAvg (q := q) S) k ε) : AFwdLe (lawAvg (q := q) (cat B S)) k ε :=
  fun p p' hp => parErrLe_cat_left B S (h p p' hp)

theorem aFwdLe_cat_right (S : Fin s → Edge n) (A : Fin a → Edge n) {k : ℕ} {ε : ℝ}
    (h : AFwdLe (lawAvg (q := q) S) k ε) : AFwdLe (lawAvg (q := q) (cat S A)) k ε :=
  fun p p' hp => parErrLe_cat_right S A (h p p' hp)

theorem aFwdLe_inv_cat_left (B : Fin b → Edge n) (S : Fin s → Edge n) {k : ℕ} {ε : ℝ}
    (h : AFwdLe (lawInvAvg (q := q) S) k ε) : AFwdLe (lawInvAvg (q := q) (cat B S)) k ε :=
  fun p p' hp => parErrLe_inv_cat_left B S (h p p' hp)

theorem aFwdLe_inv_cat_right (S : Fin s → Edge n) (A : Fin a → Edge n) {k : ℕ} {ε : ℝ}
    (h : AFwdLe (lawInvAvg (q := q) S) k ε) : AFwdLe (lawInvAvg (q := q) (cat S A)) k ε :=
  fun p p' hp => parErrLe_inv_cat_right S A (h p p' hp)

theorem mErrLe_cat_left (B : Fin b → Edge n) (S : Fin s → Edge n) {ε : ℝ} (h : MErrLe (q := q) S ε) :
    MErrLe (q := q) (cat B S) ε :=
  ⟨parErrLe_cat_left B S h.1, parErrLe_inv_cat_left B S h.2⟩

theorem mErrLe_cat_right (S : Fin s → Edge n) (A : Fin a → Edge n) {ε : ℝ} (h : MErrLe (q := q) S ε) :
    MErrLe (q := q) (cat S A) ε :=
  ⟨parErrLe_cat_right S A h.1, parErrLe_inv_cat_right S A h.2⟩

end Cat

/-! ## A larger error bound -/

theorem sErrLe_mono {μ : Avg n q} {k : ℕ} {ε ε' : ℝ} (h : SErrLe μ k ε) (hε : ε ≤ ε') : SErrLe μ k ε' :=
  fun r hr w α κ Ω _ _ _ _ _ c => (h r hr w α κ Ω c).trans hε

theorem mErrLe_mono {a : ℕ} {S : Fin a → Edge n} {ε ε' : ℝ} (h : MErrLe (q := q) S ε) (hε : ε ≤ ε') :
    MErrLe (q := q) S ε' :=
  ⟨fun α Ω _ _ _ t => (h.1 α Ω t).trans hε, fun α Ω _ _ _ t => (h.2 α Ω t).trans hε⟩

section ParMono

/-- `ParErrLe` is monotone in the error. -/
theorem parErrLe_mono {μ : Avg n q} {p p' : ℕ} {ε ε' : ℝ} (h : ParErrLe μ p p' ε) (hε : ε ≤ ε') :
    ParErrLe μ p p' ε' :=
  fun α Ω _ _ _ t => (h α Ω t).trans hε

end ParMono

end StrongKDesign
