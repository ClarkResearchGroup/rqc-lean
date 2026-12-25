import Misc.AdaptiveTests.TesterRealize
import RqcLean.Channel.Index

/-!
# Every sequential experiment is a tester

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), §3.1, eqs. (3.2)–(3.4): the acceptance probability of an
adaptive experiment that queries a box `r` times is `Tr(T · J)`, where `J` is the link operator of the box and `T` a
tester that depends on the experiment only (G. Gutoski and J. Watrous, STOC 2007; G. Chiribella, G. M. D'Ariano and
P. Perinotti, PRA 80, 022339 (2009)). This is the easy direction of the tester representation; the converse is
`IsTester.exists_seqRealization` (`Misc/AdaptiveTests/TesterRealize.lean`).

The experiment is the sequential experiment `seqOutput ρ K V` of `Misc/AdaptiveTests/TesterRealize.lean`: an input
state `ρ` on system `ι` and memory `M`, a Kraus channel `K j` on system and memory before query `j`, and the query
`V j` on the system. For an operator `F` on system and memory (the final effect), the tester is

  `combTester ρ K F (x, y) = ∑ᵢ Tr(F Γᵢ(y) ρ Γᵢ(x)ᴴ)`,

where `i` runs over the Kraus indices of all rounds, `x, y` over the wires `Wires ι ι r` (`(output, input)` per
round), and `Γᵢ(x) = (|b_{r−1}⟩⟨a_{r−1}| ⊗ 1) K_{r−1, i_{r−1}} ⋯ (|b_0⟩⟨a_0| ⊗ 1) K_{0, i_0}` (`combGam`) is the
Kraus product with every query replaced by a matrix unit. Expanding each query `V ⊗ 1 = ∑_{b,a} V_{ba} |b⟩⟨a| ⊗ 1`
gives the identity

  `Tr(F · seqOutput ρ K V) = Tr(combTester ρ K F · linkOp V)`

for every family of matrices `V j` (not only unitaries). For `F = 1` the tester is a co-strategy when `ρ` is a state
and every channel is trace preserving, by induction on the rounds: the last round contributes `1_{O} ⊗ Ξ` and
tracing out its input uses `∑ₖ Kₖᴴ Kₖ = 1`.

The two vectorization conventions of the core are related by `vecK_eq_vec_comp_swap`: `Link.vec` puts the output
index first, `Choi.vecK` the input index first.

## Main results

* `trace_mul_seqOutput : Tr(F · seqOutput ρ K V) = Tr(combTester ρ K F · linkOp V)`;
* `posSemidef_combTester`: `combTester ρ K F ⪰ 0` for `F, ρ ⪰ 0`;
* `isCoStrategy_combTester_one`: `combTester ρ K 1` is a co-strategy for a state `ρ` and trace-preserving channels;
* `isTester_combTester`: `combTester ρ K F` is a tester for `0 ⪯ F ⪯ 1`;
* `exists_isTester_trace_mul_seqOutput`: the acceptance probability of every sequential experiment is
  `Tr(T · linkOp V)` for a tester `T` that does not depend on the queries `V`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

/-! ## Vectorization conventions -/

/-- `Choi.vecK` (input index first) is `Link.vec` (output index first) with the two indices swapped. -/
theorem vecK_eq_vec_comp_swap {m n : Type*} (K : Matrix m n ℂ) : vecK K = vec K ∘ Prod.swap := rfl

/-- `|vecK K⟩⟨vecK K|` is `|K⟩⟩⟨⟨K| = vecProj K` with the two tensor factors swapped. -/
theorem vecMulVec_vecK {m n : Type*} (K : Matrix m n ℂ) :
    vecMulVec (vecK K) (star (vecK K)) = (vecProj K).submatrix Prod.swap Prod.swap := rfl

/-! ## Sums over the Kraus indices and the wires of `r + 1` rounds -/

/-- `(Fin r → γ) × γ ≃ (Fin (r + 1) → γ)`, `(i, c) ↦ Fin.snoc i c`. -/
def finSnocEquiv (γ : Type*) (r : ℕ) : (Fin r → γ) × γ ≃ (Fin (r + 1) → γ) where
  toFun p := Fin.snoc (α := fun _ => γ) p.1 p.2
  invFun i := (Fin.init i, i (Fin.last r))
  left_inv p := by simp
  right_inv i := by simp

theorem sum_fin_succ_arrow {γ R : Type*} [Fintype γ] [AddCommMonoid R] {r : ℕ} (f : (Fin (r + 1) → γ) → R) :
    ∑ i, f i = ∑ i : Fin r → γ, ∑ c, f (Fin.snoc (α := fun _ => γ) i c) := by
  rw [← (finSnocEquiv γ r).sum_comp, Fintype.sum_prod_type]
  rfl

/-! ## Matrix units on the system -/

section Units

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M]

/-- `|b⟩⟨a| ⊗ 1` on system and memory, for a wire `c = (b, a)` (output `b`, input `a`). -/
def wireUnit (c : ι × ι) : Matrix (ι × M) (ι × M) ℂ := single c.1 c.2 (1 : ℂ) ⊗ₖ (1 : Matrix M M ℂ)

omit [Fintype ι] [Fintype M] in
theorem wireUnit_apply (b a i j : ι) (e e' : M) :
    (wireUnit (b, a) : Matrix (ι × M) (ι × M) ℂ) (i, e) (j, e') =
      (if b = i ∧ a = j then 1 else 0) * (1 : Matrix M M ℂ) e e' := by
  simp [wireUnit, kroneckerMap_apply, single_apply]

omit [Fintype M] in
/-- `V ⊗ 1 = ∑_{b,a} V_{ba} |b⟩⟨a| ⊗ 1`. -/
theorem kron_one_eq_sum_wireUnit (V : Matrix ι ι ℂ) :
    V ⊗ₖ (1 : Matrix M M ℂ) = ∑ c : ι × ι, V c.1 c.2 • (wireUnit c : Matrix (ι × M) (ι × M) ℂ) := by
  ext ⟨b, e⟩ ⟨a, e'⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, wireUnit_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b (fun b' _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single a (fun a' _ ha => by simp [ha]) (by simp)]
  simp

/-- `(|b⟩⟨a| ⊗ 1)ᴴ (|b'⟩⟨a'| ⊗ 1) = δ_{bb'} |a⟩⟨a'| ⊗ 1`. -/
theorem conjTranspose_wireUnit_mul_wireUnit (b a b' a' : ι) :
    (wireUnit (b, a) : Matrix (ι × M) (ι × M) ℂ)ᴴ * wireUnit (b', a') =
      (1 : Matrix ι ι ℂ) b b' • (single a a' (1 : ℂ) ⊗ₖ (1 : Matrix M M ℂ)) := by
  ext ⟨i, e⟩ ⟨j, e'⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, wireUnit_apply, Matrix.smul_apply,
    kroneckerMap_apply, single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b (fun k _ hk => Finset.sum_eq_zero fun f _ => by simp [Ne.symm hk]) (by simp)]
  rw [Finset.sum_eq_single e (fun f _ hf => by simp [one_apply, hf]) (by simp)]
  by_cases h1 : b = b' <;> by_cases h2 : a = i <;> by_cases h3 : a' = j <;> by_cases h4 : e = e' <;>
    simp [h1, h2, h3, h4, one_apply, eq_comm (a := b')]

omit [Fintype M] in
/-- `∑ₐ |a⟩⟨a| ⊗ 1 = 1`. -/
theorem sum_single_kron_one : ∑ a : ι, (single a a (1 : ℂ) ⊗ₖ (1 : Matrix M M ℂ)) = 1 := by
  ext ⟨i, e⟩ ⟨j, e'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  by_cases hij : i = j <;> by_cases hee : e = e' <;> simp [hij, hee]

end Units

/-! ## Kraus products -/

section Comb

variable {ι M κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Fintype κ]

/-- The Kraus product `Γᵢ(x)` of the experiment with every query replaced by the matrix unit of its wire:
`Γᵢ(x) = (|b_{r−1}⟩⟨a_{r−1}| ⊗ 1) K_{r−1, i_{r−1}} ⋯ (|b_0⟩⟨a_0| ⊗ 1) K_{0, i_0}`, `x_j = (b_j, a_j)`. -/
def combGam : (r : ℕ) → (Fin r → κ → Matrix (ι × M) (ι × M) ℂ) → (Fin r → κ) → Wires ι ι r →
    Matrix (ι × M) (ι × M) ℂ
  | 0, _, _, _ => 1
  | r + 1, K, i, x => wireUnit (x (Fin.last r)) * K (Fin.last r) (i (Fin.last r)) *
      combGam r (fun j => K j.castSucc) (Fin.init i) (Fin.init x)

/-- The Kraus product `(V_{r−1} ⊗ 1) K_{r−1, i_{r−1}} ⋯ (V_0 ⊗ 1) K_{0, i_0}` of the experiment with queries `V`. -/
def combKraus : (r : ℕ) → (Fin r → κ → Matrix (ι × M) (ι × M) ℂ) → (Fin r → Matrix ι ι ℂ) → (Fin r → κ) →
    Matrix (ι × M) (ι × M) ℂ
  | 0, _, _, _ => 1
  | r + 1, K, V, i => (V (Fin.last r) ⊗ₖ (1 : Matrix M M ℂ)) * K (Fin.last r) (i (Fin.last r)) *
      combKraus r (fun j => K j.castSucc) (fun j => V j.castSucc) (Fin.init i)

/-- The output state is `∑ᵢ Aᵢ ρ Aᵢᴴ` with the Kraus products `Aᵢ = combKraus r K V i`. -/
theorem seqOutput_eq_sum_combKraus {r : ℕ} (ρ : Matrix (ι × M) (ι × M) ℂ)
    (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ) (V : Fin r → Matrix ι ι ℂ) :
    seqOutput ρ K V = ∑ i, combKraus r K V i * ρ * (combKraus r K V i)ᴴ := by
  induction r with
  | zero => simp [seqOutput_zero, combKraus]
  | succ r ih =>
    rw [seqOutput_succ, ih, sum_fin_succ_arrow, Finset.sum_comm, seqStep]
    simp only [combKraus, Fin.snoc_last, Fin.init_snoc, Finset.mul_sum, Finset.sum_mul, conjTranspose_mul,
      Matrix.mul_assoc]

omit [Fintype κ] in
/-- Expanding every query: `Aᵢ = ∑ₓ (⊗ⱼ |Vⱼ⟩⟩)(x) Γᵢ(x)`. -/
theorem combKraus_eq_sum {r : ℕ} (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ) (V : Fin r → Matrix ι ι ℂ)
    (i : Fin r → κ) : combKraus r K V i = ∑ x, tvec V x • combGam r K i x := by
  induction r with
  | zero => simp [combKraus, combGam, tvec]
  | succ r ih =>
    rw [sum_fin_succ_arrow]
    simp only [combKraus, combGam, Fin.snoc_last, Fin.init_snoc, tvec_snoc, ih, kron_one_eq_sum_wireUnit,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul]

/-! ## The tester of an experiment -/

/-- The tester of the experiment `(ρ, K)` with final effect `F`:
`combTester ρ K F (x, y) = ∑ᵢ Tr(F Γᵢ(y) ρ Γᵢ(x)ᴴ)`. -/
def combTester {r : ℕ} (ρ : Matrix (ι × M) (ι × M) ℂ) (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ)
    (F : Matrix (ι × M) (ι × M) ℂ) : Matrix (Wires ι ι r) (Wires ι ι r) ℂ :=
  Matrix.of fun x y => ∑ i, (F * combGam r K i y * ρ * (combGam r K i x)ᴴ).trace

theorem combTester_apply {r : ℕ} (ρ : Matrix (ι × M) (ι × M) ℂ) (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ)
    (F : Matrix (ι × M) (ι × M) ℂ) (x y : Wires ι ι r) :
    combTester ρ K F x y = ∑ i, (F * combGam r K i y * ρ * (combGam r K i x)ᴴ).trace := rfl

theorem combTester_sub {r : ℕ} (ρ : Matrix (ι × M) (ι × M) ℂ) (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ)
    (F G : Matrix (ι × M) (ι × M) ℂ) : combTester ρ K (F - G) = combTester ρ K F - combTester ρ K G := by
  ext x y
  simp [combTester_apply, Matrix.sub_mul, Matrix.trace_sub, Finset.sum_sub_distrib]

theorem combTester_sum {r : ℕ} {Ω : Type*} (ρ : Matrix (ι × M) (ι × M) ℂ)
    (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ) (s : Finset Ω) (F : Ω → Matrix (ι × M) (ι × M) ℂ) :
    combTester ρ K (∑ o ∈ s, F o) = ∑ o ∈ s, combTester ρ K (F o) := by
  ext x y
  simp only [combTester_apply, Matrix.sum_apply, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_comm

/-- The quadratic form of the tester: `⟨u, T u⟩ = ∑ᵢ Tr(F Bᵢ ρ Bᵢᴴ)` with `Bᵢ = ∑ₓ u(x) Γᵢ(x)`. -/
theorem star_dotProduct_combTester_mulVec {r : ℕ} (ρ : Matrix (ι × M) (ι × M) ℂ)
    (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ) (F : Matrix (ι × M) (ι × M) ℂ) (u : Wires ι ι r → ℂ) :
    star u ⬝ᵥ (combTester ρ K F *ᵥ u) =
      ∑ i, (F * (∑ x, u x • combGam r K i x) * ρ * (∑ x, u x • combGam r K i x)ᴴ).trace := by
  simp only [dotProduct, mulVec, combTester_apply, Pi.star_apply, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **Acceptance probability as a tester.** `Tr(F · seqOutput ρ K V) = Tr(combTester ρ K F · linkOp V)` for every
family of matrices `V`. -/
theorem trace_mul_seqOutput {r : ℕ} (ρ : Matrix (ι × M) (ι × M) ℂ) (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ)
    (F : Matrix (ι × M) (ι × M) ℂ) (V : Fin r → Matrix ι ι ℂ) :
    (F * seqOutput ρ K V).trace = (combTester ρ K F * linkOp V).trace := by
  rw [linkOp, trace_mul_vecMulVec, star_dotProduct_combTester_mulVec, seqOutput_eq_sum_combKraus,
    Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← combKraus_eq_sum]
  simp only [Matrix.mul_assoc]

theorem isHermitian_combTester {r : ℕ} {ρ : Matrix (ι × M) (ι × M) ℂ} (hρ : ρ.IsHermitian)
    (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ) {F : Matrix (ι × M) (ι × M) ℂ} (hF : F.IsHermitian) :
    (combTester ρ K F).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, combTester_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.trace_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hρ.eq, hF.eq, Matrix.mul_assoc]
  have key : ∀ A B C D : Matrix (ι × M) (ι × M) ℂ, (A * (B * (C * D))).trace = (D * (A * (B * C))).trace :=
    fun A B C D => by
      rw [Matrix.trace_mul_comm D]
      simp only [Matrix.mul_assoc]
  exact key _ _ _ _

theorem posSemidef_combTester {r : ℕ} {ρ : Matrix (ι × M) (ι × M) ℂ} (hρ : ρ.PosSemidef)
    (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ) {F : Matrix (ι × M) (ι × M) ℂ} (hF : F.PosSemidef) :
    (combTester ρ K F).PosSemidef := by
  refine posSemidef_of_re_nonneg (isHermitian_combTester hρ.isHermitian K hF.isHermitian) fun u => ?_
  rw [star_dotProduct_combTester_mulVec, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ ρ]
  exact re_trace_mul_nonneg hF (hρ.mul_mul_conjTranspose_same _)

/-! ## The tester of `F = 1` is a co-strategy -/

/-- The entries of `combTester ρ K 1` on `r + 1` rounds: the last round contributes `δ_{bb'}` times a block `Ξ`. -/
theorem combTester_one_snoc {r : ℕ} (ρ : Matrix (ι × M) (ι × M) ℂ)
    (K : Fin (r + 1) → κ → Matrix (ι × M) (ι × M) ℂ) (x y : Wires ι ι r) (b a b' a' : ι) :
    combTester ρ K 1 (Fin.snoc (α := fun _ => ι × ι) x (b, a)) (Fin.snoc (α := fun _ => ι × ι) y (b', a')) =
      (∑ i : Fin r → κ, ∑ k, ((single a a' (1 : ℂ) ⊗ₖ (1 : Matrix M M ℂ)) * (K (Fin.last r) k *
        (combGam r (fun j => K j.castSucc) i y * ρ * (combGam r (fun j => K j.castSucc) i x)ᴴ) *
          (K (Fin.last r) k)ᴴ)).trace) * (1 : Matrix ι ι ℂ) b b' := by
  rw [combTester_apply, sum_fin_succ_arrow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [combGam, Fin.snoc_last, Fin.init_snoc, Matrix.one_mul, conjTranspose_mul]
  rw [show ∀ W W' A B C D E : Matrix (ι × M) (ι × M) ℂ,
      (W' * A * B * C * (D * (E * W))).trace = (W * W' * (A * (B * C * D) * E)).trace from
    fun W W' A B C D E => by rw [Matrix.mul_assoc W, Matrix.trace_mul_comm W]; simp only [Matrix.mul_assoc]]
  rw [conjTranspose_wireUnit_mul_wireUnit, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- **The tester of `F = 1` is a co-strategy** when `ρ` is a state and every channel is trace preserving. -/
theorem isCoStrategy_combTester_one {r : ℕ} {ρ : Matrix (ι × M) (ι × M) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ) (hK : ∀ j, ∑ k, (K j k)ᴴ * K j k = 1) :
    IsCoStrategy r (combTester ρ K 1) := by
  induction r with
  | zero =>
    rw [isCoStrategy_zero]
    ext x y
    rw [Subsingleton.elim x y, one_apply_eq, combTester_apply]
    simp [combGam, hρ1]
  | succ r ih =>
    obtain ⟨b₀⟩ : Nonempty ι := by
      rcases isEmpty_or_nonempty ι with h | h
      · exfalso
        rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at hρ1
        exact zero_ne_one hρ1
      · exact h
    let K' : Fin r → κ → Matrix (ι × M) (ι × M) ℂ := fun j => K j.castSucc
    let Ξ : Matrix (Wires ι ι r × ι) (Wires ι ι r × ι) ℂ := Matrix.of fun p p' =>
      ∑ i : Fin r → κ, ∑ k, ((single p.2 p'.2 (1 : ℂ) ⊗ₖ (1 : Matrix M M ℂ)) * (K (Fin.last r) k *
        (combGam r K' i p'.1 * ρ * (combGam r K' i p.1)ᴴ) * (K (Fin.last r) k)ᴴ)).trace
    have hN : combTester ρ K 1 = idLastOut Ξ := by
      ext x y
      obtain ⟨⟨⟨x', a⟩, b⟩, rfl⟩ := (lastSplit ι ι r).symm.surjective x
      obtain ⟨⟨⟨y', a'⟩, b'⟩, rfl⟩ := (lastSplit ι ι r).symm.surjective y
      rw [lastSplit_symm_apply, lastSplit_symm_apply, idLastOut_apply, combTester_one_snoc]
      rfl
    refine isCoStrategy_succ.2 ⟨Ξ, ?_, hN, combTester ρ K' 1, ih K' fun j => hK _, ?_⟩
    · have hsub : Ξ = (combTester ρ K 1).submatrix (fun p => Fin.snoc (α := fun _ => ι × ι) p.1 (b₀, p.2))
          (fun p => Fin.snoc (α := fun _ => ι × ι) p.1 (b₀, p.2)) := by
        ext ⟨x, a⟩ ⟨y, a'⟩
        rw [submatrix_apply, combTester_one_snoc, one_apply_eq, mul_one]
        rfl
      rw [hsub]
      exact (posSemidef_combTester hρ K PosSemidef.one).submatrix _
    · ext x y
      rw [ptraceRight_apply, combTester_apply]
      simp only [Ξ, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      have h1 : ∀ k, ∑ a, ((single a a (1 : ℂ) ⊗ₖ (1 : Matrix M M ℂ)) * (K (Fin.last r) k *
          (combGam r K' i y * ρ * (combGam r K' i x)ᴴ) * (K (Fin.last r) k)ᴴ)).trace =
          ((K (Fin.last r) k)ᴴ * K (Fin.last r) k * (combGam r K' i y * ρ * (combGam r K' i x)ᴴ)).trace :=
        fun k => by
          rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_single_kron_one, Matrix.one_mul, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      simp only [h1]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul, Matrix.one_mul]

/-- **Every sequential experiment is a tester.** For a state `ρ`, trace-preserving channels and an effect
`0 ⪯ F ⪯ 1`, `combTester ρ K F` is a tester. -/
theorem isTester_combTester {r : ℕ} {ρ : Matrix (ι × M) (ι × M) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ) (hK : ∀ j, ∑ k, (K j k)ᴴ * K j k = 1)
    {F : Matrix (ι × M) (ι × M) ℂ} (hF : F.PosSemidef) (hF1 : (1 - F).PosSemidef) :
    IsTester r (combTester ρ K F) :=
  ⟨combTester ρ K 1, isCoStrategy_combTester_one hρ hρ1 K hK, posSemidef_combTester hρ K hF, by
    rw [← combTester_sub]
    exact posSemidef_combTester hρ K hF1⟩

/-- **Tester representation (easy direction).** The acceptance probability of a sequential experiment with a state
`ρ`, trace-preserving channels and an effect `0 ⪯ F ⪯ 1` is `Tr(T · linkOp V)` for a tester `T` that does not
depend on the queries `V`; the identity holds for all matrices `V j`. -/
theorem exists_isTester_trace_mul_seqOutput {r : ℕ} {ρ : Matrix (ι × M) (ι × M) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) (K : Fin r → κ → Matrix (ι × M) (ι × M) ℂ) (hK : ∀ j, ∑ k, (K j k)ᴴ * K j k = 1)
    {F : Matrix (ι × M) (ι × M) ℂ} (hF : F.PosSemidef) (hF1 : (1 - F).PosSemidef) :
    ∃ T, IsTester r T ∧ ∀ V : Fin r → Matrix ι ι ℂ, (F * seqOutput ρ K V).trace = (T * linkOp V).trace :=
  ⟨_, isTester_combTester hρ hρ1 K hK hF hF1, trace_mul_seqOutput ρ K F⟩

end Comb

end Rqc
