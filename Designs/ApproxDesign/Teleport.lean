import Designs.ApproxDesign.Basic
import Results.Definitions.AdditiveError

/-!
# Two adaptive queries are no better than two parallel ones, for invariant ensembles

`exists_parallel_of_two`: if the ensemble is invariant under multiplication by the elements of a unitary 1-design (for
example the Pauli strings), every experiment with two queries has the outcome probabilities of an experiment that makes
both queries in parallel. Bob applies the channel between the queries in advance, to one half of a maximally entangled
state that stands for the output of the first query, and teleports through the first query.

Write `A`, `B` for the matrices of the two queries and `K` for a Kraus operator of the channel between them. The
parallel experiment starts from `teleportState₁ K` or `teleportState₂ K` and ends with a measurement in the basis given
by the 1-design (`teleportMeas`). Outcome `j` leaves Bob with `B' K A'`, where `A'` and `B'` are `A` and `B` multiplied
by an element of the 1-design. If the outputs of both queries lie on the same side of `U`, this is the adaptive
experiment with `V j * U` or `U * V j` in place of `U` (`teleportMeas_mul_state₁`). Otherwise Bob queries `Aᵀ` in place
of `A`, and the same holds (`teleportMeas_mul_state₂`). The invariance of the ensemble removes `V j`
(`exists_parallel_of_teleport`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar Query)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The teleportation identities -/

section Identities

variable {μ : Type} [Fintype μ] [DecidableEq μ]

/-- The measurement operator of teleportation: `S` pairs the first copy with the reference system, and `C` corrects the
second copy. -/
def teleportMeas (μ : Type) [DecidableEq μ] (S C : Matrix ι ι ℂ) : Matrix (ι × μ) ((Fin 2 → ι) × (ι × μ)) ℂ :=
  Matrix.of fun b a => S a.2.1 (a.1 0) * C b.1 (a.1 1) * (1 : Matrix μ μ ℂ) b.2 a.2.2

/-- The system goes to the first copy; `K` acts on one half of a maximally entangled pair and the memory, and its output
goes to the second copy. -/
def teleportState₁ (K : Matrix (ι × μ) (ι × μ) ℂ) : Matrix ((Fin 2 → ι) × (ι × μ)) (ι × μ) ℂ :=
  Matrix.of fun a s => (1 : Matrix ι ι ℂ) (a.1 0) s.1 * K (a.1 1, a.2.2) (a.2.1, s.2)

/-- As `teleportState₁`, with the first copy and the reference system exchanged. -/
def teleportState₂ (K : Matrix (ι × μ) (ι × μ) ℂ) : Matrix ((Fin 2 → ι) × (ι × μ)) (ι × μ) ℂ :=
  Matrix.of fun a s => (1 : Matrix ι ι ℂ) a.2.1 s.1 * K (a.1 1, a.2.2) (a.1 0, s.2)

omit [DecidableEq ι] [DecidableEq μ] in
/-- A sum over two copies, reference and memory, written as an iterated sum. -/
theorem sum_two_copies (f : (Fin 2 → ι) × (ι × μ) → ℂ) :
    ∑ a, f a = ∑ a₀, ∑ a₁, ∑ y, ∑ m, f (![a₀, a₁], (y, m)) := by
  rw [Fintype.sum_prod_type, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype μ] in
theorem teleportMeas_apply (S C : Matrix ι ι ℂ) (b a₀ a₁ y : ι) (m n : μ) :
    teleportMeas μ S C (b, m) (![a₀, a₁], (y, n)) = if m = n then S y a₀ * C b a₁ else 0 := by
  rw [← mul_boole, ← Matrix.one_apply]
  rfl

omit [Fintype ι] [Fintype μ] [DecidableEq μ] in
theorem teleportState₁_apply (K : Matrix (ι × μ) (ι × μ) ℂ) (a₀ a₁ y s : ι) (n m : μ) :
    teleportState₁ K (![a₀, a₁], (y, n)) (s, m) = if a₀ = s then K (a₁, n) (y, m) else 0 := by
  rw [← boole_mul, ← Matrix.one_apply]
  rfl

omit [Fintype ι] [Fintype μ] [DecidableEq μ] in
theorem teleportState₂_apply (K : Matrix (ι × μ) (ι × μ) ℂ) (a₀ a₁ y s : ι) (n m : μ) :
    teleportState₂ K (![a₀, a₁], (y, n)) (s, m) = if y = s then K (a₁, n) (a₀, m) else 0 := by
  rw [← boole_mul, ← Matrix.one_apply]
  rfl

/-- Parallel queries before the measurement can be absorbed into it. -/
theorem teleportMeas_mul_queryPow (w : Fin 2 → Query) (S C U : Matrix ι ι ℂ) :
    teleportMeas μ S C * (queryPow w U ⊗ₖ (1 : Matrix (ι × μ) (ι × μ) ℂ)) =
      teleportMeas μ (S * (w 0).apply U) (C * (w 1).apply U) := by
  ext ⟨b, m⟩ ⟨a, y, m'⟩
  obtain ⟨⟨a₀, a₁⟩, rfl⟩ := (finTwoArrowEquiv ι).symm.surjective a
  have hq (c₀ c₁ : ι) : queryPow w U ![c₀, c₁] ![a₀, a₁] = (w 0).apply U c₀ a₀ * (w 1).apply U c₁ a₁ :=
    Fin.prod_univ_two fun k => (w k).apply U (![c₀, c₁] k) (![a₀, a₁] k)
  rw [finTwoArrowEquiv_symm_apply, Matrix.mul_apply, sum_two_copies]
  simp only [teleportMeas_apply, Matrix.kroneckerMap_apply, hq, Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite,
    ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  split_ifs with h
  · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rfl

/-- Teleportation when the first query is made after the state is prepared: `S` acts after the first query. -/
theorem teleportMeas_mul_state₁ (S C : Matrix ι ι ℂ) (K : Matrix (ι × μ) (ι × μ) ℂ) :
    teleportMeas μ S C * teleportState₁ K = (C ⊗ₖ (1 : Matrix μ μ ℂ)) * K * (S ⊗ₖ (1 : Matrix μ μ ℂ)) := by
  ext ⟨b, m⟩ ⟨s, m'⟩
  rw [Matrix.mul_apply, sum_two_copies, Finset.sum_eq_single s (fun a₀ _ h => by simp [teleportState₁_apply, h])
    (by simp), Finset.sum_comm]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, teleportMeas_apply, teleportState₁_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Teleportation of the system through the first copy: `Sᵀ` acts on the system before `K`. -/
theorem teleportMeas_mul_state₂ (S C : Matrix ι ι ℂ) (K : Matrix (ι × μ) (ι × μ) ℂ) :
    teleportMeas μ S C * teleportState₂ K = (C ⊗ₖ (1 : Matrix μ μ ℂ)) * K * (Sᵀ ⊗ₖ (1 : Matrix μ μ ℂ)) := by
  ext ⟨b, m⟩ ⟨s, m'⟩
  rw [Matrix.mul_apply, sum_two_copies]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, teleportMeas_apply, teleportState₂_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The entries of `∑ Kᴴ K = 1`. -/
theorem sum_kraus_entry {κ : Type} [Fintype κ] {K : κ → Matrix (ι × μ) (ι × μ) ℂ} (hK : ∑ k, (K k)ᴴ * K k = 1)
    (p p' : ι × μ) : ∑ k, ∑ a, ∑ m, star (K k (a, m) p) * K k (a, m) p' = (1 : Matrix (ι × μ) (ι × μ) ℂ) p p' := by
  rw [← hK, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]

theorem sum_teleportState₁ {κ : Type} [Fintype κ] {K : κ → Matrix (ι × μ) (ι × μ) ℂ} (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k, (teleportState₁ (K k))ᴴ * teleportState₁ (K k) = (Fintype.card ι : ℂ) • 1 := by
  ext ⟨s, m⟩ ⟨s', m'⟩
  have hc : ∀ k, ((teleportState₁ (K k))ᴴ * teleportState₁ (K k)) (s, m) (s', m') =
      if s = s' then ∑ y, ∑ a, ∑ n, star (K k (a, n) (y, m)) * K k (a, n) (y, m') else 0 := by
    intro k
    rw [Matrix.mul_apply, sum_two_copies, Finset.sum_eq_single s
      (fun a₀ _ h => by simp [teleportState₁_apply, Matrix.conjTranspose_apply, h]) (by simp), Finset.sum_comm]
    split_ifs with hs <;> simp [teleportState₁_apply, Matrix.conjTranspose_apply, hs]
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun k _ => hc k]
  split_ifs with hs
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => sum_kraus_entry hK (y, m) (y, m')]
    simp [Matrix.one_apply, hs]
  · simp [hs]

omit [DecidableEq μ] in
/-- Exchanging the first copy with the reference system does not change the normalisation. -/
theorem conjTranspose_mul_teleportState₂ (K : Matrix (ι × μ) (ι × μ) ℂ) :
    (teleportState₂ K)ᴴ * teleportState₂ K = (teleportState₁ K)ᴴ * teleportState₁ K := by
  ext ⟨s, m⟩ ⟨s', m'⟩
  simp only [Matrix.mul_apply, sum_two_copies, Matrix.conjTranspose_apply, teleportState₁_apply, teleportState₂_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm, Finset.sum_comm]

/-- The twirl identity of a 1-design, for the entries of the family `S`. -/
def EntryTwirl {κ : Type} [Fintype κ] (S : κ → Matrix ι ι ℂ) : Prop :=
  ∀ y y' a a', ∑ j, star (S j y a) * S j y' a' =
    (Fintype.card κ : ℂ) / Fintype.card ι * ((1 : Matrix ι ι ℂ) y y' * (1 : Matrix ι ι ℂ) a a')

/-- The teleportation measurement is complete. -/
theorem sum_teleportMeas {κ : Type} [Fintype κ] {S C : κ → Matrix ι ι ℂ} (hS : EntryTwirl S)
    (hC : ∀ j, (C j)ᴴ * C j = 1) :
    ∑ j, (teleportMeas μ (S j) (C j))ᴴ * teleportMeas μ (S j) (C j) =
      ((Fintype.card κ : ℂ) / Fintype.card ι) • 1 := by
  ext ⟨a, y, m⟩ ⟨a', y', m'⟩
  have hc : ∀ j, ((teleportMeas μ (S j) (C j))ᴴ * teleportMeas μ (S j) (C j)) (a, y, m) (a', y', m') =
      star (S j y (a 0)) * S j y' (a' 0) * ((1 : Matrix ι ι ℂ) (a 1) (a' 1) * (1 : Matrix μ μ ℂ) m m') := by
    intro j
    rw [← hC j]
    rcases eq_or_ne m m' with rfl | hm
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, teleportMeas, Matrix.of_apply, Fintype.sum_prod_type,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, apply_ite star, star_zero, star_mul', ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [Matrix.one_apply_ne hm, mul_zero, mul_zero, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨b, n⟩ _ => ?_
      rcases eq_or_ne n m with rfl | hn
      · simp [teleportMeas, hm]
      · simp [teleportMeas, hn]
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun j _ => hc j, ← Finset.sum_mul, hS]
  have ha : a = a' ↔ a 0 = a' 0 ∧ a 1 = a' 1 := by rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, ha, smul_eq_mul]
  split_ifs <;> simp_all

end Identities

/-! ## Multiplying the black box by an element of the 1-design -/

/-- `true` if the output index of the query is the row index of `U`. -/
def outputLeft : Query → Bool
  | .fwd => true
  | .trans => false
  | .adj => false
  | .conj => true

/-- Multiplication by `V`, on the left or on the right. -/
def mulSide (left : Bool) (V U : UG ι) : UG ι := if left then V * U else U * V

/-- The query type whose matrix is the transpose of that of `Q`. -/
def transposeQuery : Query → Query
  | .fwd => .trans
  | .trans => .fwd
  | .adj => .conj
  | .conj => .adj

omit [Fintype ι] [DecidableEq ι] in
theorem transposeQuery_apply (Q : Query) (U : Matrix ι ι ℂ) : (transposeQuery Q).apply U = (Q.apply U)ᵀ := by
  cases Q <;> rfl

theorem apply_mulSide_output (Q : Query) (V U : UG ι) :
    Q.apply (mulSide (outputLeft Q) V U : Matrix ι ι ℂ) = Q.apply (V : Matrix ι ι ℂ) * Q.apply (U : Matrix ι ι ℂ) := by
  cases Q
  · rfl
  · exact Matrix.transpose_mul _ _
  · exact Matrix.conjTranspose_mul _ _
  · exact Matrix.map_mul (f := starRingEnd ℂ)

theorem apply_mulSide_input (Q : Query) (V U : UG ι) :
    Q.apply (mulSide (!outputLeft Q) V U : Matrix ι ι ℂ) =
      Q.apply (U : Matrix ι ι ℂ) * Q.apply (V : Matrix ι ι ℂ) := by
  cases Q
  · rfl
  · exact Matrix.transpose_mul _ _
  · exact Matrix.conjTranspose_mul _ _
  · exact Matrix.map_mul (f := starRingEnd ℂ)

theorem continuous_mulSide (left : Bool) (V : UG ι) : Continuous (mulSide left V) := by
  cases left
  · exact continuous_mul_const V
  · exact continuous_const_mul V

/-- Transposes, adjoints and conjugates of a 1-design are 1-designs. -/
theorem entryTwirl_apply {κ : Type} [Fintype κ] {V : κ → UG ι}
    (hV : ∀ A : Matrix ι ι ℂ, ∑ j, (V j : Matrix ι ι ℂ) * A * (V j : Matrix ι ι ℂ)ᴴ =
      ((Fintype.card κ : ℂ) / Fintype.card ι * A.trace) • (1 : Matrix ι ι ℂ)) (Q : Query) :
    EntryTwirl fun j => Q.apply (V j : Matrix ι ι ℂ) := by
  have h : ∀ y y' a a', ∑ j, star ((V j : Matrix ι ι ℂ) y a) * (V j : Matrix ι ι ℂ) y' a' =
      (Fintype.card κ : ℂ) / Fintype.card ι * ((1 : Matrix ι ι ℂ) y y' * (1 : Matrix ι ι ℂ) a a') := by
    intro y y' a a'
    have h1 := congrFun (congrFun (hV (Matrix.single a' a 1)) y') y
    rw [Matrix.sum_apply] at h1
    have h2 (j : κ) : star ((V j : Matrix ι ι ℂ) y a) * (V j : Matrix ι ι ℂ) y' a' =
        ((V j : Matrix ι ι ℂ) * (Matrix.single a' a 1 : Matrix ι ι ℂ) * (V j : Matrix ι ι ℂ)ᴴ) y' y := by
      rw [mul_comm]
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
    rw [Finset.sum_congr rfl fun j _ => h2 j, h1]
    by_cases ha : a = a' <;> by_cases hy : y = y' <;>
      simp [Matrix.trace, Matrix.one_apply, ha, hy, eq_comm]
  have h' : ∀ y y' a a', ∑ j, star (star ((V j : Matrix ι ι ℂ) y a)) * star ((V j : Matrix ι ι ℂ) y' a') =
      (Fintype.card κ : ℂ) / Fintype.card ι * ((1 : Matrix ι ι ℂ) y y' * (1 : Matrix ι ι ℂ) a a') := by
    intro y y' a a'
    rw [← Matrix.transpose_apply (1 : Matrix ι ι ℂ) y' y, ← Matrix.transpose_apply (1 : Matrix ι ι ℂ) a' a,
      Matrix.transpose_one, ← h]
    exact Finset.sum_congr rfl fun j _ => by rw [star_star, mul_comm]
  intro y y' a a'
  cases Q
  · exact h y y' a a'
  · exact (h a a' y y').trans (by rw [mul_comm ((1 : Matrix ι ι ℂ) a a')])
  · exact (h' a a' y y').trans (by rw [mul_comm ((1 : Matrix ι ι ℂ) a a')])
  · exact h' y y' a a'

/-! ## The parallel experiment -/

/-- The final state of an experiment with two queries. -/
theorem Experiment.run_two (x : Experiment ι 2) (U : Matrix ι ι ℂ) :
    x.run U = ∑ k, (((x.query 1).apply U ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ)) * x.K 1 k *
      ((x.query 0).apply U ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ))) * (∑ j, x.K 0 j * x.ρ * (x.K 0 j)ᴴ) *
      (((x.query 1).apply U ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ)) * x.K 1 k *
      ((x.query 0).apply U ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ)))ᴴ := by
  simp only [Experiment.run, Fin.foldl_succ, Fin.foldl_zero, Fin.succ_zero_eq_one, Matrix.conjTranspose_mul]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by simp only [Matrix.mul_assoc]

/-- The common part of the two cases. If the measurement outcome `j` of the parallel experiment leaves the state of the
adaptive experiment with `g j U` in place of `U`, and the ensemble is invariant under `g j`, then the parallel
experiment has the same outcome probabilities. -/
theorem exists_parallel_of_teleport [Nonempty ι] {κ : Type} [Fintype κ] [Nonempty κ] (x : Experiment ι 2)
    (w : Fin 2 → Query) {S C : κ → Matrix ι ι ℂ} (hS : EntryTwirl S) (hC : ∀ j, (C j)ᴴ * C j = 1)
    {L : x.Kraus → Matrix ((Fin 2 → ι) × (ι × x.Memory)) (ι × x.Memory) ℂ}
    (hL : ∑ k, (L k)ᴴ * L k = (Fintype.card ι : ℂ) • 1) {g : κ → UG ι → UG ι} (hg : ∀ j, Continuous (g j))
    (hrun : ∀ j k (U : UG ι), teleportMeas x.Memory (S j * (w 0).apply (U : Matrix ι ι ℂ))
        (C j * (w 1).apply (U : Matrix ι ι ℂ)) * L k =
      ((x.query 1).apply (g j U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ)) * x.K 1 k *
        ((x.query 0).apply (g j U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ))) :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R)
      (X : Matrix ((Fin 2 → ι) × R) ((Fin 2 → ι) × R) ℂ)
      (M : x.Outcome → Matrix ((Fin 2 → ι) × R) ((Fin 2 → ι) × R) ℂ),
      X.PosSemidef ∧ X.trace = 1 ∧ (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1 ∧
      ∀ ν : Measure (UG ι), IsProbabilityMeasure ν → (∀ j, ν.map (g j) = ν) →
        ∀ o, x.prob ν o = ∫ U : UG ι, (M o * ((queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)) * X *
          (queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ))ᴴ)).trace.re ∂ν := by
  have hι : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ' : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set σ := ∑ j, x.K 0 j * x.ρ * (x.K 0 j)ᴴ with hσ
  have hσ_psd : σ.PosSemidef := posSemidef_sum _ fun _ _ => x.ρ_psd.mul_mul_conjTranspose_same _
  have hσ_tr : σ.trace = 1 := (trace_sum_kraus (x.K_sum 0) x.ρ).trans x.ρ_trace
  let N : κ → Matrix (ι × x.Memory) ((Fin 2 → ι) × (ι × x.Memory)) ℂ := fun j => teleportMeas x.Memory (S j) (C j)
  refine ⟨ι × x.Memory, inferInstance, inferInstance, (Fintype.card ι : ℂ)⁻¹ • ∑ k, L k * σ * (L k)ᴴ,
    fun o => ((Fintype.card ι : ℂ) / Fintype.card κ) • ∑ j, (N j)ᴴ * x.M o * N j, ?_, ?_, fun o => ?_, ?_, ?_⟩
  · exact (posSemidef_sum _ fun _ _ => hσ_psd.mul_mul_conjTranspose_same _).smul (by positivity)
  · rw [Matrix.trace_smul, Matrix.trace_sum, Finset.sum_congr rfl fun k _ => Matrix.trace_mul_cycle (L k) σ (L k)ᴴ,
      ← Matrix.trace_sum, ← Matrix.sum_mul, hL, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hσ_tr]
    simp [hι]
  · exact (posSemidef_sum _ fun _ _ => (x.M_psd o).conjTranspose_mul_mul_same _).smul (by positivity)
  · rw [← Finset.smul_sum, Finset.sum_comm]
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, x.M_sum, Matrix.mul_one]
    rw [sum_teleportMeas hS hC, smul_smul, div_mul_div_cancel₀ hκ, div_self hι, one_smul]
  · intro ν _ hν o
    have key (U : UG ι) : Matrix.trace ((((Fintype.card ι : ℂ) / Fintype.card κ) • ∑ j, (N j)ᴴ * x.M o * N j) *
          ((queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix (ι × x.Memory) (ι × x.Memory) ℂ)) *
            ((Fintype.card ι : ℂ)⁻¹ • ∑ k, L k * σ * (L k)ᴴ) *
          (queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix (ι × x.Memory) (ι × x.Memory) ℂ))ᴴ)) =
        (((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j, (x.M o * x.run (g j U : Matrix ι ι ℂ)).trace := by
      set W := queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix (ι × x.Memory) (ι × x.Memory) ℂ) with hW
      have hj (j : κ) : (x.M o * x.run (g j U : Matrix ι ι ℂ)).trace =
          ((N j)ᴴ * x.M o * N j * (W * (∑ k, L k * σ * (L k)ᴴ) * Wᴴ)).trace := by
        have h1 : x.run (g j U : Matrix ι ι ℂ) = N j * (W * (∑ k, L k * σ * (L k)ᴴ) * Wᴴ) * (N j)ᴴ := by
          rw [x.run_two, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← hrun j k U, ← teleportMeas_mul_queryPow, ← hW, ← hσ]
          simp only [N, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [h1, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl fun j _ => hj j, ← Matrix.trace_sum, ← Matrix.sum_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      push_cast
      field_simp
    have hc : Continuous fun U : UG ι => (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re :=
      Complex.continuous_re.comp (continuous_const.matrix_mul x.continuous_run).matrix_trace
    have hint (j : κ) : ∫ U, (x.M o * x.run (g j U : Matrix ι ι ℂ)).trace.re ∂ν = x.prob ν o := by
      rw [Experiment.prob]
      conv_rhs => rw [← hν j]
      exact (integral_map (hg j).aemeasurable hc.aestronglyMeasurable).symm
    simp only [key, Complex.re_ofReal_mul, Complex.re_sum]
    have hi (j : κ) : Integrable (fun U => (x.M o * x.run (g j U : Matrix ι ι ℂ)).trace.re) ν :=
      Rqc.integrable_of_continuous ν (hc.comp (hg j))
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hi j,
      Finset.sum_congr rfl fun j _ => hint j]
    simp [hκ']

/-- **Two adaptive queries are no better than two parallel ones** if the ensemble is invariant under multiplication by
the elements of a unitary 1-design: for every experiment there is one with parallel queries and the same outcome
probabilities. -/
theorem exists_parallel_of_two [Nonempty ι] {κ : Type} [Fintype κ] [Nonempty κ] (V : κ → UG ι)
    (hV : ∀ A : Matrix ι ι ℂ, ∑ j, (V j : Matrix ι ι ℂ) * A * (V j : Matrix ι ι ℂ)ᴴ =
      ((Fintype.card κ : ℂ) / Fintype.card ι * A.trace) • (1 : Matrix ι ι ℂ))
    (x : Experiment ι 2) :
    ∃ (w : Fin 2 → Query) (R : Type) (_ : Fintype R) (_ : DecidableEq R)
      (X : Matrix ((Fin 2 → ι) × R) ((Fin 2 → ι) × R) ℂ)
      (M : x.Outcome → Matrix ((Fin 2 → ι) × R) ((Fin 2 → ι) × R) ℂ),
      X.PosSemidef ∧ X.trace = 1 ∧ (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1 ∧
      ∀ ν : Measure (UG ι), IsProbabilityMeasure ν → (∀ j, ν.map (V j * ·) = ν ∧ ν.map (· * V j) = ν) →
        ∀ o, x.prob ν o = ∫ U : UG ι, (M o * ((queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)) * X *
          (queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ))ᴴ)).trace.re ∂ν := by
  have hC (Q : Query) (j : κ) : (Q.apply (V j : Matrix ι ι ℂ))ᴴ * Q.apply (V j : Matrix ι ι ℂ) = 1 :=
    (Unitary.mem_iff.mp (Q.apply_mem_unitary (V j).2)).1
  have hinv (ν : Measure (UG ι)) (h : ∀ j, ν.map (V j * ·) = ν ∧ ν.map (· * V j) = ν) (left : Bool) (j : κ) :
      ν.map (mulSide left (V j)) = ν := by
    cases left
    · exact (h j).2
    · exact (h j).1
  by_cases hside : outputLeft (x.query 0) = outputLeft (x.query 1)
  · obtain ⟨R, i₁, i₂, X, M, h₁, h₂, h₃, h₄, h₅⟩ := exists_parallel_of_teleport x x.query
      (entryTwirl_apply hV (x.query 0)) (hC (x.query 1)) (sum_teleportState₁ (x.K_sum 1))
      (fun j => continuous_mulSide (outputLeft (x.query 1)) (V j)) fun j k U => by
        rw [teleportMeas_mul_state₁, apply_mulSide_output, ← hside, apply_mulSide_output]
    exact ⟨x.query, R, i₁, i₂, X, M, h₁, h₂, h₃, h₄, fun ν hν h => h₅ ν hν (hinv ν h _)⟩
  · have hside' : outputLeft (x.query 1) = !outputLeft (x.query 0) := by
      revert hside
      cases outputLeft (x.query 0) <;> cases outputLeft (x.query 1) <;> simp
    obtain ⟨R, i₁, i₂, X, M, h₁, h₂, h₃, h₄, h₅⟩ := exists_parallel_of_teleport x
      ![transposeQuery (x.query 0), x.query 1]
      (entryTwirl_apply hV (transposeQuery (x.query 0))) (hC (x.query 1))
      ((Finset.sum_congr rfl fun k _ => conjTranspose_mul_teleportState₂ (x.K 1 k)).trans
        (sum_teleportState₁ (x.K_sum 1)))
      (fun j => continuous_mulSide (outputLeft (x.query 1)) (V j)) fun j k U => by
        rw [teleportMeas_mul_state₂, apply_mulSide_output, hside', apply_mulSide_input]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, transposeQuery_apply, Matrix.transpose_mul,
          Matrix.transpose_transpose]
    exact ⟨_, R, i₁, i₂, X, M, h₁, h₂, h₃, h₄, fun ν hν h => h₅ ν hν (hinv ν h _)⟩

end ApproxDesign
