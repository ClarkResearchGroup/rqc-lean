import PathGap.Qubit.PauliOps
import PathGap.Qubit.System
import RqcLean.Matrix.Projections.EvenOddChain
import RqcLean.Matrix.Projections.SpinTriangle

/-!
# The operators on `t` copies of `n` qubits as a `PauliSystem`

The Hilbert space is the space `Op n 2 t` of operators on `t` copies, vectorised by `Rqc.vecE`. The projection `F p` is
`defectL t p`, the projection onto the orthogonal complement of the operators fixed by the rotations about the Pauli
string with label `p`, and the isometry `C r` is conjugation by the quarter rotation about `r` on every copy.

## Main results

* **`opSystem n t`**: the system. The triangle inequality is `Rqc.SpinTriple.complSum_sq_ge` for the three commutators
  with the Pauli strings `P`, `Q`, `-i P Q`;
* `regionTwirl_eq_self_iff_axisFix`: the twirl over the sites of `S` fixes `X` iff `X` lies in `axisFix t p` for every
  label `p` supported on `S`;
* `hsOp_layerTwirlL`, `hsOp_globalTwirlL`: the layer twirls and the global twirl are the projections onto
  `(opSystem n t).haarFix ℓ` and `(opSystem n t).haarAll`;
* **`brickworkBound_iff_haarBound`**: `BrickworkBound 2 t n c ↔ (opSystem n t).HaarBound c`;
* `brickworkBound_two`: on two sites the bound holds with the constant `0`;
* `permE σ`: the permutation `σ` of the sites acting on vectorised operators. It maps `F p` and `C r` to those of the
  permuted labels (`permE_defectL`, `permE_C`), and **`permE_swap_of_fixed`**: the exchange of the two sites of an edge
  fixes the vectors that are fixed by the quarter rotations of that edge;
* `revE`: the reversal of the order of the sites, with `revE_revE`, `revE_isSymmetric`, `revE_F`, and for three sites
  `revE_of_mem_cliffAll`, `mem_cliffFix_zero_iff_revE`, `mem_cliffFix_one_iff_revE`.
-/

open Matrix Rqc Rqc.PauliLabel
open Rqc.Weingarten (lieActι lieCommutant mem_lieCommutant)

noncomputable section

namespace PathGap.Qubit

/-- The space of vectorised operators on `t` copies of `n` qubits. -/
abbrev OpVec (n t : ℕ) := EuclideanSpace ℂ ((Fin t → Reg n 2) × (Fin t → Reg n 2))

variable {n t : ℕ}

/-! ## Projections and isometries -/

section Generic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A symmetric projection with range `K` is `fixProj K`. -/
theorem eq_fixProj_of_forall {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) {K : Submodule ℂ V}
    (h : ∀ x, P x = x ↔ x ∈ K) : P = fixProj K := by
  refine LinearMap.ext fun x => (fixProj_eq_of_mem_of_orthogonal ((h _).1 (symProj_idem hP x)) fun w hw => ?_).symm
  rw [inner_sub_right, ← hP.isSymmetric, (h w).2 hw, sub_self]

/-- An isometry `T` that maps `K` onto `K'` intertwines the projections onto `K` and `K'`. -/
theorem fixProj_map_isometry {T : V →ₗ[ℂ] V} (hT : ∀ x y, inner ℂ (T x) (T y) = inner ℂ x y) {K K' : Submodule ℂ V}
    (hK : ∀ x, T x ∈ K' ↔ x ∈ K) (x : V) : fixProj K' (T x) = T (fixProj K x) := by
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h := hT y y
    rw [hy, inner_zero_left] at h
    exact inner_self_eq_zero.1 h.symm
  refine fixProj_eq_of_mem_of_orthogonal ((hK _).2 (fixProj_mem K x)) fun w hw => ?_
  obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj w
  rw [← map_sub, hT, inner_sub_right, inner_fixProj_right ((hK w).1 hw), sub_self]

end Generic

/-! ## Commutators with the infinitesimal action -/

/-- The commutator with the infinitesimal action of `M` on `t` copies, on vectorised operators. -/
def adE (t : ℕ) (M : Matrix (Reg n 2) (Reg n 2) ℂ) : OpVec n t →ₗ[ℂ] OpVec n t :=
  hsOp (LinearMap.mulLeft ℂ (lieActι t M) - LinearMap.mulRight ℂ (lieActι t M))

theorem adE_vecE (M : Matrix (Reg n 2) (Reg n 2) ℂ) (X : Op n 2 t) :
    adE t M (vecE X) = vecE (lieActι t M * X - X * lieActι t M) := by
  rw [adE, hsOp_vecE]
  rfl

theorem adE_smul (c : ℂ) (M : Matrix (Reg n 2) (Reg n 2) ℂ) : adE t (c • M) = c • adE t M := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [LinearMap.smul_apply, adE_vecE, adE_vecE, Rqc.Weingarten.lieActι_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_sub, map_smul]

/-- The commutator with a Hermitian matrix is symmetric. -/
theorem adE_isSymmetric {M : Matrix (Reg n 2) (Reg n 2) ℂ} (hM : Mᴴ = M) : (adE t M).IsSymmetric := by
  intro x y
  obtain ⟨X, rfl⟩ := vecE.surjective x
  obtain ⟨Y, rfl⟩ := vecE.surjective y
  rw [adE_vecE, adE_vecE, inner_vecE, inner_vecE, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    Rqc.Weingarten.conjTranspose_lieActι, hM, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.trace_mul_comm (lieActι t M), Matrix.mul_assoc]

/-- The commutators represent the Lie algebra of matrices. -/
theorem adE_commutator (M N : Matrix (Reg n 2) (Reg n 2) ℂ) (x : OpVec n t) :
    adE t M (adE t N x) - adE t N (adE t M x) = adE t (M * N - N * M) x := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  simp only [adE_vecE, ← map_sub, Rqc.Weingarten.lieActι_commutator]
  congr 1
  noncomm_ring

theorem adE_eq_zero_iff {M : Matrix (Reg n 2) (Reg n 2) ℂ} {X : Op n 2 t} :
    adE t M (vecE X) = 0 ↔ M ∈ lieCommutant t X := by
  rw [adE_vecE, LinearEquiv.map_eq_zero_iff, sub_eq_zero, mem_lieCommutant]

/-! ## The defects -/

/-- The vectorised operators fixed by the rotations about `p`. -/
def axisE (t : ℕ) (p : PauliLabel n) : Submodule ℂ (OpVec n t) :=
  (axisFix t p).map (vecE (ι := Fin t → Reg n 2)).toLinearMap

theorem vecE_mem_axisE {p : PauliLabel n} {X : Op n 2 t} : vecE X ∈ axisE t p ↔ X ∈ axisFix t p :=
  (Submodule.mem_map_equiv _).trans (by rw [LinearEquiv.symm_apply_apply])

theorem mem_axisE_iff {p : PauliLabel n} {x : OpVec n t} : x ∈ axisE t p ↔ adE t (hPauli p) x = 0 := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [vecE_mem_axisE, adE_eq_zero_iff, mem_axisFix_iff_mem_lieCommutant]

theorem defectL_apply (p : PauliLabel n) (x : OpVec n t) : defectL t p x = x - fixProj (axisE t p) x := rfl

theorem defectL_eq_zero_iff {p : PauliLabel n} {x : OpVec n t} : defectL t p x = 0 ↔ x ∈ axisE t p := by
  rw [defectL_apply, sub_eq_zero, eq_comm, fixProj_eq_self_iff]

/-- `defectL t p` vanishes exactly on the operators fixed by the rotations about `p`. -/
theorem defectL_vecE_eq_zero_iff {p : PauliLabel n} {X : Op n 2 t} : defectL t p (vecE X) = 0 ↔ X ∈ axisFix t p := by
  rw [defectL_eq_zero_iff, vecE_mem_axisE]

theorem defectL_isSymmetricProjection (p : PauliLabel n) : (defectL t p).IsSymmetricProjection := by
  have h := fixProj_isSymmetricProjection (axisE t p)
  refine ⟨LinearMap.ext fun x => ?_, fun x y => ?_⟩
  · rw [Module.End.mul_apply, defectL_apply, defectL_apply, map_sub, symProj_idem h, sub_self, sub_zero]
  · rw [defectL_apply, defectL_apply, inner_sub_left, inner_sub_right, h.isSymmetric]

theorem defectL_zero : defectL t (0 : PauliLabel n) = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [LinearMap.zero_apply, defectL_vecE_eq_zero_iff, axisFix_zero]
  exact Submodule.mem_top

/-- The projection onto the operators fixed by the rotations about `p` is the projection onto the kernel of the
commutator. -/
theorem fixProj_axisE_eq_eigProjL (p : PauliLabel n) : fixProj (axisE t p) = eigProjL (adE t (hPauli p)) 0 := by
  refine (eq_fixProj_of_forall (eigProjL_isSymmetricProjection _ _) fun x => ?_).symm
  rw [mem_axisE_iff]
  refine ⟨fun h => ?_, fun h => eigProjL_eq_self (by rw [h, Complex.ofReal_zero, zero_smul])⟩
  have h2 := apply_eigProjL (adE t (hPauli p)) 0 x
  rwa [h, Complex.ofReal_zero, zero_smul] at h2

/-- The defects of commuting Pauli strings commute. -/
theorem defectL_comm {p q : PauliLabel n} (h : sympl p q = 0) (x : OpVec n t) :
    defectL t p (defectL t q x) = defectL t q (defectL t p x) := by
  have h1 : ∀ y, adE t (hPauli p) (adE t (hPauli q) y) = adE t (hPauli q) (adE t (hPauli p) y) := fun y => by
    rw [← sub_eq_zero, adE_commutator, hPauli_comm h, sub_self, ← zero_smul ℂ (1 : Matrix (Reg n 2) (Reg n 2) ℂ),
      adE_smul, zero_smul, LinearMap.zero_apply]
  have h2 : ∀ y, eigProjL (adE t (hPauli p)) 0 (eigProjL (adE t (hPauli q)) 0 y) =
      eigProjL (adE t (hPauli q)) 0 (eigProjL (adE t (hPauli p)) 0 y) :=
    eigProjL_comm (eigProjL_isSymmetricProjection _ _).isSymmetric
      (fun y => (eigProjL_comm (adE_isSymmetric (conjTranspose_hPauli p)) (fun z => (h1 z).symm) 0 y).symm) 0
  simp only [defectL_apply, fixProj_axisE_eq_eigProjL, map_sub, h2]
  abel

/-! ## The triangle inequality -/

/-- For anticommuting `P`, `Q` the commutators with `P`, `Q` and `-i P Q` satisfy the spin relations. -/
theorem spinTriple_adE {p q : PauliLabel n} (h : sympl p q = 1) :
    SpinTriple (adE t (hPauli p)) (adE t (hPauli q)) (adE t (-Complex.I • (hPauli p * hPauli q))) := by
  have hqp : hPauli q * hPauli p = -(hPauli p * hPauli q) := by rw [hPauli_anticomm h, neg_neg]
  have h1 : hPauli p * hPauli q - hPauli q * hPauli p =
      (2 * Complex.I) • (-Complex.I • (hPauli p * hPauli q)) := by
    rw [hqp, smul_smul, show 2 * Complex.I * -Complex.I = 2 by linear_combination -2 * Complex.I_mul_I]
    module
  have hpqp : hPauli p * hPauli q * hPauli p = -hPauli q := by
    rw [Matrix.mul_assoc, hqp, Matrix.mul_neg, ← Matrix.mul_assoc, hPauli_mul_self, Matrix.one_mul]
  have hqpq : hPauli q * (hPauli p * hPauli q) = -hPauli p := by
    rw [← Matrix.mul_assoc, hqp, Matrix.neg_mul, Matrix.mul_assoc, hPauli_mul_self, Matrix.mul_one]
  have hpqq : hPauli p * hPauli q * hPauli q = hPauli p := by
    rw [Matrix.mul_assoc, hPauli_mul_self, Matrix.mul_one]
  have hppq : hPauli p * (hPauli p * hPauli q) = hPauli q := by
    rw [← Matrix.mul_assoc, hPauli_mul_self, Matrix.one_mul]
  refine ⟨adE_isSymmetric (conjTranspose_hPauli p), adE_isSymmetric (conjTranspose_hPauli q), adE_isSymmetric ?_,
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_hPauli, conjTranspose_hPauli, hqp, smul_neg, ← neg_smul]
    simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg]
  · rw [adE_commutator, h1, adE_smul, LinearMap.smul_apply]
  · rw [adE_commutator, Matrix.mul_smul, Matrix.smul_mul, hqpq, hpqq, ← LinearMap.smul_apply, ← adE_smul]
    congr 2
    module
  · rw [adE_commutator, Matrix.mul_smul, Matrix.smul_mul, hpqp, hppq, ← LinearMap.smul_apply, ← adE_smul]
    congr 2
    module

/-- The triangle inequality for the defects of three Pauli strings `P`, `Q`, `± i P Q`. -/
theorem defectL_triangle {p q : PauliLabel n} (h : sympl p q = 1) (x : OpVec n t) :
    5 / 4 * (inner ℂ x (defectL t p x + defectL t q x + defectL t (p + q) x)).re ≤
      ‖defectL t p x + defectL t q x + defectL t (p + q) x‖ ^ 2 := by
  have h3 : ∀ y : OpVec n t, adE t (-Complex.I • (hPauli p * hPauli q)) y = 0 ↔ y ∈ axisE t (p + q) := by
    intro y
    rw [mem_axisE_iff, hPauli_mul, smul_smul, adE_smul, LinearMap.smul_apply, smul_eq_zero, or_iff_right]
    rcases pauliPhase_of_anticomm h with h | h <;> rw [h] <;> simp
  have h4 := (spinTriple_adE (t := t) h).complSum_sq_ge
    (P := ![fixProj (axisE t p), fixProj (axisE t q), fixProj (axisE t (p + q))])
    (fun a => by fin_cases a <;> exact fixProj_isSymmetricProjection _)
    (fun y => fixProj_eq_self_iff.trans mem_axisE_iff) (fun y => fixProj_eq_self_iff.trans mem_axisE_iff)
    (fun y => fixProj_eq_self_iff.trans (h3 y).symm) x
  rw [complSum_apply, Fin.sum_univ_three] at h4
  exact h4

/-! ## The system -/

theorem inner_hsOp_quarterConj (r : PauliLabel n) (x y : OpVec n t) :
    inner ℂ (hsOp (quarterConj t r) x) (hsOp (quarterConj t r) y) = inner ℂ x y := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  obtain ⟨Y, rfl⟩ := vecE.surjective y
  rw [hsOp_vecE, hsOp_vecE, inner_vecE, inner_vecE, trace_quarterConj]

theorem hsOp_quarterConj_mem_axisE_iff (r p : PauliLabel n) (x : OpVec n t) :
    hsOp (quarterConj t r) x ∈ axisE t (transvection r p) ↔ x ∈ axisE t p := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [hsOp_vecE, vecE_mem_axisE, vecE_mem_axisE, mem_axisFix_iff_quarter_conj]

/-- **The vectorised operators on `t` copies of `n` qubits**, with the defects of the Pauli rotations and the
conjugations by quarter rotations. -/
def opSystem (n t : ℕ) : PauliSystem n (OpVec n t) where
  C r := hsOp (quarterConj t r)
  F p := defectL t p
  inner_C := inner_hsOp_quarterConj
  F_proj := defectL_isSymmetricProjection
  F_zero := defectL_zero
  C_of_F r x h := by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    rw [hsOp_vecE, quarterConj_eq_self_of_mem_axisFix (defectL_vecE_eq_zero_iff.1 h)]
  cov r p x := by
    rw [defectL_apply, defectL_apply, map_sub,
      fixProj_map_isometry (inner_hsOp_quarterConj r) (hsOp_quarterConj_mem_axisE_iff r p)]
  comm _ _ h x := defectL_comm h x
  triangle _ _ h x := defectL_triangle h x

theorem opSystem_C (r : PauliLabel n) : (opSystem n t).C r = hsOp (quarterConj t r) := rfl

theorem opSystem_F (p : PauliLabel n) : (opSystem n t).F p = defectL t p := rfl

theorem opSystem_C_vecE (r : PauliLabel n) (X : Op n 2 t) : (opSystem n t).C r (vecE X) = vecE (quarterConj t r X) :=
  hsOp_vecE _ X

theorem vecE_mem_haarFixOn {A : Set (PauliLabel n)} {X : Op n 2 t} :
    vecE X ∈ (opSystem n t).haarFixOn A ↔ ∀ p ∈ A, X ∈ axisFix t p :=
  forall₂_congr fun _ _ => defectL_vecE_eq_zero_iff

theorem vecE_mem_cliffFixOn {A : Set (PauliLabel n)} {X : Op n 2 t} :
    vecE X ∈ (opSystem n t).cliffFixOn A ↔ ∀ r ∈ A, quarterConj t r X = X :=
  forall₂_congr fun r _ => by rw [opSystem_C_vecE, vecE.injective.eq_iff]

/-! ## Twirls over a set of sites -/

/-- A Pauli string supported on `S` is an operator on the sites of `S`. -/
theorem hPauli_eq_embedGateHom {S : Finset (Fin n)} {p : PauliLabel n} (hp : ∀ k, k ∉ S → p k = 0) :
    hPauli p = embedGateHom S (Matrix.of fun x y : ↥S → Fin 2 => ∏ k : ↥S, sitePauli (p k) (x k) (y k)) := by
  ext x y
  rw [hPauli_apply, embedGateHom_apply, embedGate_apply', ← Finset.prod_mul_prod_compl S]
  refine congrArg₂ _ (Finset.prod_coe_sort S fun k => sitePauli (p k) (x k) (y k)).symm ?_
  have h : ∀ k ∈ Sᶜ, sitePauli (p k) (x k) (y k) = if x k = y k then 1 else 0 := fun k hk => by
    rw [hp k (Finset.mem_compl.1 hk)]
    change sitePauli (0, 0) _ _ = _
    rw [sitePauli_zero_zero, ← Matrix.one_fin_two, Matrix.one_apply]
  rw [Finset.prod_congr rfl h, Finset.prod_ite_zero, Finset.prod_const_one]
  simp only [Finset.mem_compl]

/-- The trace of an operator on `S` against a Pauli string that is not supported on `S` is zero. -/
theorem trace_hPauli_mul_embedGateHom {S : Finset (Fin n)} {p : PauliLabel n} {k : Fin n} (hk : k ∉ S) (hp : p k ≠ 0)
    (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) : (hPauli p * embedGateHom S M).trace = 0 := by
  obtain ⟨b, hb⟩ := exists_site_pairing (p k) hp
  have hr : sympl p (Pi.single k b) = 1 := by rw [sympl_single_right, hb]
  have hs : ∀ j, j ∉ ({k} : Finset (Fin n)) → (Pi.single k b : PauliLabel n) j = 0 := fun j hj => by
    have h : j ≠ k := fun h => hj (Finset.mem_singleton.2 h)
    simp [h]
  have hc : embedGateHom S M * hPauli (Pi.single k b) = hPauli (Pi.single k b) * embedGateHom S M := by
    rw [hPauli_eq_embedGateHom hs]
    exact embedGate_comm_of_disjoint (Finset.disjoint_singleton_right.2 hk) _ _
  have h1 : (hPauli p * embedGateHom S M).trace = -(hPauli p * embedGateHom S M).trace :=
    calc _ = (hPauli p * embedGateHom S M * (hPauli (Pi.single k b) * hPauli (Pi.single k b))).trace := by
          rw [hPauli_mul_self, Matrix.mul_one]
      _ = (hPauli (Pi.single k b) * (hPauli p * embedGateHom S M * hPauli (Pi.single k b))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (-(hPauli p * hPauli (Pi.single k b)) * (embedGateHom S M * hPauli (Pi.single k b))).trace := by
          rw [hPauli_anticomm hr, neg_neg]
          simp only [Matrix.mul_assoc]
      _ = -(hPauli p * (hPauli (Pi.single k b) * hPauli (Pi.single k b)) * embedGateHom S M).trace := by
          rw [hc, Matrix.neg_mul, trace_neg]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPauli_mul_self, Matrix.mul_one]
  exact self_eq_neg.1 h1

/-- **The twirl over the sites of `S` fixes `X` iff the rotations about all Pauli strings on `S` fix `X`.** -/
theorem regionTwirl_eq_self_iff_axisFix {S : Finset (Fin n)} {X : Op n 2 t} :
    regionTwirl 2 t S X = X ↔ ∀ p : PauliLabel n, (∀ k, k ∉ S → p k = 0) → X ∈ axisFix t p := by
  refine ⟨fun h p hp => ?_, fun h => ?_⟩
  · rw [mem_axisFix_iff_mem_lieCommutant, hPauli_eq_embedGateHom hp]
    exact embedGateHom_mem_lieCommutant h _
  · have hall : ∀ M, embedGateHom (q := 2) S M ∈ lieCommutant t X := by
      intro M
      rw [eq_hPauli_expansion (embedGateHom S M)]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => ?_)
      by_cases hp : ∀ k, k ∉ S → p k = 0
      · exact Submodule.smul_mem _ _ (h p hp)
      · push Not at hp
        obtain ⟨k, hk, hpk⟩ := hp
        rw [trace_hPauli_mul_embedGateHom hk hpk, zero_smul]
        exact Submodule.zero_mem _
    refine regionTwirl_eq_self_iff.2 fun u => Rqc.Weingarten.commute_tpowι_of_commute_lieActι_pow _ fun j _ => ?_
    rw [← map_pow]
    exact hall _

theorem onEdge_iff {i : Fin (n - 1)} {p : PauliLabel n} : OnEdge i p ↔ ∀ k, k ∉ edgeSites i → p k = 0 := by
  simp only [OnEdge, edgeSites, Finset.mem_insert, Finset.mem_singleton, not_or, and_imp]

/-- The edge twirl fixes `X` iff the rotations about the Pauli strings on the edge fix `X`. -/
theorem edgeTwirl_eq_self_iff_axisFix {i : Fin (n - 1)} {X : Op n 2 t} :
    edgeTwirl 2 t i X = X ↔ ∀ p : PauliLabel n, OnEdge i p → X ∈ axisFix t p := by
  rw [← edgeTwirlL_apply, edgeTwirlL_eq_regionTwirl, regionTwirl_eq_self_iff_axisFix]
  simp only [onEdge_iff]

/-! ## The layer twirls and the global twirl -/

theorem layerTwirl_eq_self_iff_haarFix {ℓ : ℕ} {X : Op n 2 t} :
    layerTwirl 2 t n ℓ X = X ↔ vecE X ∈ (opSystem n t).haarFix ℓ := by
  rw [layerTwirl_eq_self_iff, PauliSystem.haarFix, vecE_mem_haarFixOn]
  simp only [edgeTwirl_eq_self_iff_axisFix]
  exact ⟨fun h p ⟨i, hi, hp⟩ => h i hi p hp, fun h i hi p hp => h p ⟨i, hi, hp⟩⟩

theorem globalTwirl_eq_self_iff_haarAll (hn : 2 ≤ n) {X : Op n 2 t} :
    globalTwirl 2 t n X = X ↔ vecE X ∈ (opSystem n t).haarAll := by
  rw [globalTwirl_eq_self_iff_layers le_rfl hn, layerTwirl_eq_self_iff_haarFix, layerTwirl_eq_self_iff_haarFix]
  rfl

/-- **The layer twirl is the projection onto the vectors fixed by the Haar layer.** -/
theorem hsOp_layerTwirlL (n t ℓ : ℕ) : hsOp (layerTwirlL 2 t n ℓ) = fixProj ((opSystem n t).haarFix ℓ) := by
  refine eq_fixProj_of_forall (isHSProjection_layerTwirlL 2 t n ℓ).isSymmetricProjection_hsOp fun x => ?_
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [hsOp_vecE, vecE.injective.eq_iff, layerTwirlL_apply, layerTwirl_eq_self_iff_haarFix]

/-- **The global twirl is the projection onto the vectors fixed by both Haar layers.** -/
theorem hsOp_globalTwirlL (hn : 2 ≤ n) (t : ℕ) : hsOp (globalTwirlL 2 t n) = fixProj (opSystem n t).haarAll := by
  refine eq_fixProj_of_forall (isHSProjection_globalTwirlL 2 t n).isSymmetricProjection_hsOp fun x => ?_
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [hsOp_vecE, vecE.injective.eq_iff, globalTwirlL_apply, globalTwirl_eq_self_iff_haarAll hn]

theorem fixProj_haarFix_vecE (ℓ : ℕ) (X : Op n 2 t) :
    fixProj ((opSystem n t).haarFix ℓ) (vecE X) = vecE (layerTwirl 2 t n ℓ X) := by
  rw [← hsOp_layerTwirlL, hsOp_vecE, layerTwirlL_apply]

theorem fixProj_haarAll_vecE (hn : 2 ≤ n) (X : Op n 2 t) :
    fixProj (opSystem n t).haarAll (vecE X) = vecE (globalTwirl 2 t n X) := by
  rw [← hsOp_globalTwirlL hn, hsOp_vecE, globalTwirlL_apply]

/-- **The bound on the brickwork layer operator is the bound on the product of the two Haar projections.** -/
theorem brickworkBound_iff_haarBound (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    BrickworkBound 2 t n c ↔ (opSystem n t).HaarBound c := by
  have h0 := fixProj_isSymmetricProjection ((opSystem n t).haarFix 0)
  have h1 := fixProj_isSymmetricProjection ((opSystem n t).haarFix 1)
  have hG := fixProj_isSymmetricProjection (opSystem n t).haarAll
  have h : BrickworkBound 2 t n c ↔ ∀ x : OpVec n t, ‖fixProj ((opSystem n t).haarFix 0)
      (fixProj ((opSystem n t).haarFix 1) x) - fixProj (opSystem n t).haarAll x‖ ≤ c * ‖x‖ := by
    refine Iff.trans (forall_congr' fun X => ?_) (vecE (ι := Fin t → Reg n 2)).surjective.forall.symm
    rw [fixProj_haarFix_vecE, fixProj_haarFix_vecE, fixProj_haarAll_vecE hn, ← map_sub,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), mul_pow, norm_sq_vecE, norm_sq_vecE]
    rfl
  rw [h]
  exact ⟨symProj_norm_swap_sub_le h1 h0 hG, symProj_norm_swap_sub_le h0 h1 hG⟩

/-- On two sites one layer is empty and the other one is the global twirl, so the bound holds with constant `0`. -/
theorem brickworkBound_two (t : ℕ) : BrickworkBound 2 t 2 0 := by
  rw [brickworkBound_iff_haarBound le_rfl le_rfl]
  have h1 : (opSystem 2 t).haarFix 1 = ⊤ := by
    refine eq_top_iff.2 fun x _ p hp => ?_
    obtain ⟨i, hi, -⟩ := hp
    have := i.2
    omega
  intro x
  have h : fixProj (opSystem 2 t).haarAll x = fixProj ((opSystem 2 t).haarFix 0) x := by
    rw [PauliSystem.haarAll, h1, inf_top_eq]
  rw [h, h1, fixProj_eq_self_iff.2 Submodule.mem_top, sub_self, norm_zero, zero_mul]

/-! ## Permutations of the sites -/

/-- The permutation `σ` of the sites acting on basis states of the register: `x ↦ x ∘ σ`. -/
def regPerm (σ : Equiv.Perm (Fin n)) : Reg n 2 ≃ Reg n 2 where
  toFun x := fun k => x (σ k)
  invFun x := fun k => x (σ.symm k)
  left_inv x := by simp
  right_inv x := by simp

theorem regPerm_apply (σ : Equiv.Perm (Fin n)) (x : Reg n 2) (k : Fin n) : regPerm σ x k = x (σ k) := rfl

/-- The permutation `σ` of the sites acting on operators on `t` copies. -/
def permConj (t : ℕ) (σ : Equiv.Perm (Fin n)) : Op n 2 t →ₗ[ℂ] Op n 2 t where
  toFun X := X.submatrix ((Equiv.refl (Fin t)).arrowCongr (regPerm σ)) ((Equiv.refl (Fin t)).arrowCongr (regPerm σ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permConj_apply (σ : Equiv.Perm (Fin n)) (X : Op n 2 t) : permConj t σ X =
    X.submatrix ((Equiv.refl (Fin t)).arrowCongr (regPerm σ)) ((Equiv.refl (Fin t)).arrowCongr (regPerm σ)) := rfl

theorem permConj_mul (σ : Equiv.Perm (Fin n)) (X Y : Op n 2 t) :
    permConj t σ (X * Y) = permConj t σ X * permConj t σ Y := by
  simp only [permConj_apply, Matrix.submatrix_mul_equiv]

theorem permConj_conjTranspose (σ : Equiv.Perm (Fin n)) (X : Op n 2 t) :
    (permConj t σ X)ᴴ = permConj t σ Xᴴ := by
  simp only [permConj_apply, conjTranspose_submatrix]

theorem permConj_permConj (σ τ : Equiv.Perm (Fin n)) (X : Op n 2 t) :
    permConj t σ (permConj t τ X) = permConj t (σ * τ) X := rfl

theorem permConj_one (X : Op n 2 t) : permConj t (1 : Equiv.Perm (Fin n)) X = X := rfl

theorem permConj_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (permConj (n := n) t σ) := fun X Y h => by
  have h2 := congrArg (permConj t σ⁻¹) h
  rwa [permConj_permConj, permConj_permConj, inv_mul_cancel, permConj_one, permConj_one] at h2

theorem hPauli_submatrix (σ : Equiv.Perm (Fin n)) (p : PauliLabel n) :
    (hPauli p).submatrix (regPerm σ) (regPerm σ) = hPauli fun k => p (σ.symm k) := by
  ext x y
  rw [Matrix.submatrix_apply, hPauli_apply, hPauli_apply]
  refine (Equiv.prod_comp σ _).symm.trans (Finset.prod_congr rfl fun k _ => ?_) |>.symm
  rw [Equiv.symm_apply_apply]
  rfl

theorem quarter_submatrix (σ : Equiv.Perm (Fin n)) (p : PauliLabel n) :
    (quarter p).submatrix (regPerm σ) (regPerm σ) = quarter fun k => p (σ.symm k) := by
  have h : (quarter p).submatrix (regPerm σ) (regPerm σ) = ((√2 : ℝ) : ℂ)⁻¹ •
      ((1 : Matrix (Reg n 2) (Reg n 2) ℂ).submatrix (regPerm σ) (regPerm σ) +
        Complex.I • (hPauli p).submatrix (regPerm σ) (regPerm σ)) := rfl
  rw [h, Matrix.submatrix_one_equiv, hPauli_submatrix, quarter]

theorem permConj_quarterConj (σ : Equiv.Perm (Fin n)) (r : PauliLabel n) (X : Op n 2 t) :
    permConj t σ (quarterConj t r X) = quarterConj t (fun k => r (σ.symm k)) (permConj t σ X) := by
  have h : permConj t σ (tpowι t (quarter r)) = tpowι t (quarter fun k => r (σ.symm k)) := by
    rw [← quarter_submatrix, Rqc.Weingarten.tpowι_submatrix]
    rfl
  rw [quarterConj_apply, quarterConj_apply, permConj_mul, permConj_mul, ← permConj_conjTranspose, h]

theorem permConj_mem_axisFix_iff (σ : Equiv.Perm (Fin n)) (p : PauliLabel n) (X : Op n 2 t) :
    permConj t σ X ∈ axisFix t (fun k => p (σ.symm k)) ↔ X ∈ axisFix t p := by
  have h : lieActι t (hPauli fun k => p (σ.symm k)) = permConj t σ (lieActι t (hPauli p)) := by
    rw [← hPauli_submatrix, Rqc.Weingarten.lieActι_submatrix]
    rfl
  rw [mem_axisFix, mem_axisFix, h, ← permConj_mul, ← permConj_mul, (permConj_injective σ).eq_iff]

/-- The permutation `σ` of the sites acting on vectorised operators. -/
def permE (t : ℕ) (σ : Equiv.Perm (Fin n)) : OpVec n t →ₗ[ℂ] OpVec n t := hsOp (permConj t σ)

theorem permE_vecE (σ : Equiv.Perm (Fin n)) (X : Op n 2 t) : permE t σ (vecE X) = vecE (permConj t σ X) :=
  hsOp_vecE _ X

theorem permE_permE (σ τ : Equiv.Perm (Fin n)) (x : OpVec n t) : permE t σ (permE t τ x) = permE t (σ * τ) x := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [permE_vecE, permE_vecE, permE_vecE, permConj_permConj]

theorem permE_one (x : OpVec n t) : permE t (1 : Equiv.Perm (Fin n)) x = x := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [permE_vecE, permConj_one]

theorem inner_permE (σ : Equiv.Perm (Fin n)) (x y : OpVec n t) :
    inner ℂ (permE t σ x) (permE t σ y) = inner ℂ x y := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  obtain ⟨Y, rfl⟩ := vecE.surjective y
  rw [permE_vecE, permE_vecE, inner_vecE, inner_vecE, permConj_conjTranspose, ← permConj_mul]
  exact Equiv.sum_comp ((Equiv.refl (Fin t)).arrowCongr (regPerm σ)) fun a => (Xᴴ * Y) a a

/-- A permutation of the sites maps the quarter rotations to those of the permuted labels. -/
theorem permE_C (σ : Equiv.Perm (Fin n)) (r : PauliLabel n) (x : OpVec n t) :
    permE t σ ((opSystem n t).C r x) = (opSystem n t).C (fun k => r (σ.symm k)) (permE t σ x) := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [opSystem_C_vecE, permE_vecE, permE_vecE, opSystem_C_vecE, permConj_quarterConj]

/-- A permutation of the sites maps the defects to those of the permuted labels. -/
theorem permE_defectL (σ : Equiv.Perm (Fin n)) (p : PauliLabel n) (x : OpVec n t) :
    permE t σ (defectL t p x) = defectL t (fun k => p (σ.symm k)) (permE t σ x) := by
  have h : ∀ y : OpVec n t, permE t σ y ∈ axisE t (fun k => p (σ.symm k)) ↔ y ∈ axisE t p := fun y => by
    obtain ⟨Y, rfl⟩ := vecE.surjective y
    rw [permE_vecE, vecE_mem_axisE, vecE_mem_axisE, permConj_mem_axisFix_iff]
  rw [defectL_apply, defectL_apply, map_sub, fixProj_map_isometry (inner_permE σ) h]

/-! ## The exchange of the two sites of an edge -/

/-- The label with the entry `w` on both sites of the edge `i` and `0` elsewhere. -/
def edgeLabel (i : Fin (n - 1)) (w : ZMod 2 × ZMod 2) : PauliLabel n := fun k =>
  if k = siteL i ∨ k = siteR i then w else 0

theorem onEdge_edgeLabel (i : Fin (n - 1)) (w : ZMod 2 × ZMod 2) : OnEdge i (edgeLabel i w) := fun k h1 h2 => by
  simp [edgeLabel, h1, h2]

theorem hPauli_edgeLabel_mul (i : Fin (n - 1)) (v w : ZMod 2 × ZMod 2) :
    hPauli (edgeLabel i v) * hPauli (edgeLabel i w) =
      (sitePhase v w * sitePhase v w) • hPauli (edgeLabel i (v + w)) := by
  have h1 : pauliPhase (edgeLabel i v) (edgeLabel i w) = sitePhase v w * sitePhase v w := by
    rw [pauliPhase, Fintype.prod_eq_mul (siteL i) (siteR i) (siteL_ne_siteR i) fun k hk => ?_]
    · simp [edgeLabel]
    · simp [edgeLabel, hk.1, hk.2, sitePhase]
  have h2 : edgeLabel i v + edgeLabel i w = edgeLabel i (v + w) := by
    funext k
    simp only [Pi.add_apply, edgeLabel]
    split_ifs <;> simp
  rw [hPauli_mul, h1, h2]

theorem hPauli_edgeLabel_apply (i : Fin (n - 1)) (w : ZMod 2 × ZMod 2) (x y : Reg n 2) :
    hPauli (edgeLabel i w) x y = sitePauli w (x (siteL i)) (y (siteL i)) * sitePauli w (x (siteR i)) (y (siteR i)) *
      if ∀ k, k ≠ siteL i → k ≠ siteR i → x k = y k then 1 else 0 := by
  rw [hPauli_eq_embedGateHom (onEdge_iff.1 (onEdge_edgeLabel i w)), embedGateHom_apply, embedGate_apply',
    Matrix.of_apply, Finset.prod_coe_sort (edgeSites i) fun k => sitePauli (edgeLabel i w k) (x k) (y k), edgeSites,
    Finset.prod_pair (siteL_ne_siteR i)]
  simp only [edgeLabel, true_or, or_true, ite_true, Finset.mem_insert, Finset.mem_singleton, not_or, and_imp]

theorem sum_sitePauli_mul (a b c d : Fin 2) :
    sitePauli (0, 0) a b * sitePauli (0, 0) c d + sitePauli (1, 0) a b * sitePauli (1, 0) c d +
      sitePauli (1, 1) a b * sitePauli (1, 1) c d + sitePauli (0, 1) a b * sitePauli (0, 1) c d =
        if a = d ∧ c = b then 2 else 0 := by
  rw [sitePauli_zero_zero, sitePauli_one_zero, sitePauli_zero_one, sitePauli_one_one]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> norm_num

/-- `1 + XX + YY + ZZ` on an edge is twice the matrix of the exchange of the two sites. -/
theorem one_add_hPauli_edgeLabel (i : Fin (n - 1)) :
    1 + hPauli (edgeLabel i (1, 0)) + hPauli (edgeLabel i (1, 1)) + hPauli (edgeLabel i (0, 1)) =
      (2 : ℂ) • (1 : Matrix (Reg n 2) (Reg n 2) ℂ).submatrix (regPerm (Equiv.swap (siteL i) (siteR i))) id := by
  have h0 : (1 : Matrix (Reg n 2) (Reg n 2) ℂ) = hPauli (edgeLabel i (0, 0)) := by
    rw [← hPauli_zero]
    congr 1
    funext k
    simp only [edgeLabel, Pi.zero_apply]
    split_ifs <;> rfl
  conv_lhs => rw [h0]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, hPauli_edgeLabel_apply, ← add_mul,
    sum_sitePauli_mul, Matrix.one_apply, id_eq, smul_eq_mul]
  have hiff : regPerm (Equiv.swap (siteL i) (siteR i)) x = y ↔
      (x (siteL i) = y (siteR i) ∧ x (siteR i) = y (siteL i)) ∧
        ∀ k, k ≠ siteL i → k ≠ siteR i → x k = y k := by
    constructor
    · rintro rfl
      refine ⟨⟨by simp [regPerm_apply], by simp [regPerm_apply]⟩, fun k h1 h2 => ?_⟩
      rw [regPerm_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      funext k
      rw [regPerm_apply]
      by_cases hL : k = siteL i
      · rw [hL, Equiv.swap_apply_left, h2]
      by_cases hR : k = siteR i
      · rw [hR, Equiv.swap_apply_right, h1]
      rw [Equiv.swap_apply_of_ne_of_ne hL hR, h3 k hL hR]
  have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)],
      (if P then (2 : ℂ) else 0) * (if Q then 1 else 0) = 2 * if P ∧ Q then 1 else 0 := fun P Q _ _ _ => by
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  rw [if_congr hiff rfl rfl, hite]

/-- The product of the quarter rotations about `XX`, `YY`, `ZZ` on an edge is a phase times the exchange of the two
sites. -/
theorem quarter_mul_quarter_mul_quarter (i : Fin (n - 1)) :
    quarter (edgeLabel i (1, 0)) * quarter (edgeLabel i (1, 1)) * quarter (edgeLabel i (0, 1)) =
      (((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)) •
        (1 : Matrix (Reg n 2) (Reg n 2) ℂ).submatrix (regPerm (Equiv.swap (siteL i) (siteR i))) id := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hab : hPauli (edgeLabel i (1, 0)) * hPauli (edgeLabel i (1, 1)) = -hPauli (edgeLabel i (0, 1)) := by
    rw [hPauli_edgeLabel_mul, ← neg_one_smul ℂ]
    simp [sitePhase, h11]
  have hac : hPauli (edgeLabel i (1, 0)) * hPauli (edgeLabel i (0, 1)) = -hPauli (edgeLabel i (1, 1)) := by
    rw [hPauli_edgeLabel_mul, ← neg_one_smul ℂ]
    simp [sitePhase]
  have hbc : hPauli (edgeLabel i (1, 1)) * hPauli (edgeLabel i (0, 1)) = -hPauli (edgeLabel i (1, 0)) := by
    rw [hPauli_edgeLabel_mul, ← neg_one_smul ℂ]
    simp [sitePhase, h11]
  have h2 : (((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)) •
      (1 : Matrix (Reg n 2) (Reg n 2) ℂ).submatrix (regPerm (Equiv.swap (siteL i) (siteR i))) id =
        (((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) / 2) • (1 + hPauli (edgeLabel i (1, 0)) + hPauli (edgeLabel i (1, 1)) +
          hPauli (edgeLabel i (0, 1))) := by
    rw [one_add_hPauli_edgeLabel, smul_smul]
    congr 1
    ring
  have h3 : (1 + Complex.I • hPauli (edgeLabel i (1, 0))) * (1 + Complex.I • hPauli (edgeLabel i (1, 1))) *
      (1 + Complex.I • hPauli (edgeLabel i (0, 1))) = (1 + Complex.I) • (1 + hPauli (edgeLabel i (1, 0)) +
        hPauli (edgeLabel i (1, 1)) + hPauli (edgeLabel i (0, 1))) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hab,
      hac, hbc, hPauli_mul_self, smul_add, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    module
  rw [h2]
  simp only [quarter, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h3, smul_smul]
  congr 1
  linear_combination ((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) * sqrt_two_inv_mul_self

theorem tpowι_smul (c : ℂ) (M : Matrix (Reg n 2) (Reg n 2) ℂ) : tpowι t (c • M) = c ^ t • tpowι t M := by
  ext x y
  simp only [tpowι_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **The exchange of the two sites of an edge fixes the vectors that are fixed by the quarter rotations on that
edge.** -/
theorem permE_swap_of_fixed {i : Fin (n - 1)} {x : OpVec n t} (hx : ∀ r, OnEdge i r → (opSystem n t).C r x = x) :
    permE t (Equiv.swap (siteL i) (siteR i)) x = x := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  have hq : ∀ w, quarterConj t (edgeLabel i w) X = X := fun w =>
    vecE.injective ((opSystem_C_vecE _ X).symm.trans (hx _ (onEdge_edgeLabel i w)))
  set σ := Equiv.swap (siteL i) (siteR i)
  set c : ℂ := ((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) with hc
  set W := (1 : Matrix (Reg n 2) (Reg n 2) ℂ).submatrix (regPerm σ) id with hW
  have hcc : c ^ t * star (c ^ t) = 1 := by
    have h : c * star c = 1 := by
      rw [hc]
      simp only [star_mul', star_inv₀, star_add, star_one, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (1 + Complex.I) * (1 - Complex.I) * sqrt_two_inv_mul_self - 1 / 2 * Complex.I_mul_I
    rw [star_pow, ← mul_pow, h, one_pow]
  have h1 : tpowι t (c • W) * X * (tpowι t (c • W))ᴴ = X := by
    rw [← quarter_mul_quarter_mul_quarter, tpowι_mul, tpowι_mul, conjTranspose_mul, conjTranspose_mul]
    calc _ = quarterConj t (edgeLabel i (1, 0)) (quarterConj t (edgeLabel i (1, 1))
          (quarterConj t (edgeLabel i (0, 1)) X)) := by simp only [quarterConj_apply, Matrix.mul_assoc]
      _ = X := by rw [hq, hq, hq]
  have hT : tpowι t W = (1 : Op n 2 t).submatrix ((Equiv.refl (Fin t)).arrowCongr (regPerm σ)) id := by
    ext x y
    rw [← tpowι_one t]
    rfl
  rw [tpowι_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc, one_smul,
    hT, conjTranspose_submatrix, conjTranspose_one] at h1
  rw [permE_vecE, permConj_apply]
  congr 1
  conv_rhs => rw [← h1]
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply]

/-! ## The reversal of the sites -/

/-- The reversal `k ↦ n - 1 - k` of the sites on vectorised operators. -/
def revE (n t : ℕ) : OpVec n t →ₗ[ℂ] OpVec n t := permE t Fin.revPerm

theorem revE_revE (x : OpVec n t) : revE n t (revE n t x) = x := by
  have h : (Fin.revPerm * Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by
    ext k
    simp
  rw [revE, permE_permE, h, permE_one]

theorem inner_revE (x y : OpVec n t) : inner ℂ (revE n t x) (revE n t y) = inner ℂ x y := inner_permE _ x y

theorem revE_isSymmetric : (revE n t).IsSymmetric := fun x y => by
  rw [← inner_revE, revE_revE]

theorem revE_F (p : PauliLabel n) (x : OpVec n t) :
    revE n t ((opSystem n t).F p x) = (opSystem n t).F (revLabel p) (revE n t x) := permE_defectL _ p x

theorem revE_C (r : PauliLabel n) (x : OpVec n t) :
    revE n t ((opSystem n t).C r x) = (opSystem n t).C (revLabel r) (revE n t x) := permE_C _ r x

/-- The reversal of three sites fixes the vectors that are fixed by both Clifford layers. -/
theorem revE_of_mem_cliffAll {x : OpVec 3 t} (hx : x ∈ (opSystem 3 t).cliffAll) : revE 3 t x = x := by
  have h : (Fin.revPerm : Equiv.Perm (Fin 3)) = Equiv.swap (siteL (n := 3) 0) (siteR (n := 3) 0) *
      (Equiv.swap (siteL (n := 3) 1) (siteR (n := 3) 1) * Equiv.swap (siteL (n := 3) 0) (siteR (n := 3) 0)) := by
    decide
  have h0 := permE_swap_of_fixed (i := (0 : Fin (3 - 1))) fun r hr => hx.1 r ⟨0, rfl, hr⟩
  have h1 := permE_swap_of_fixed (i := (1 : Fin (3 - 1))) fun r hr => hx.2 r ⟨1, rfl, hr⟩
  rw [revE, h, ← permE_permE, ← permE_permE, h0, h1, h0]

theorem onLayer_revLabel_three {p : PauliLabel 3} : OnLayer 1 (revLabel p) ↔ OnLayer 0 p := by
  have e0 : siteL (n := 3) (0 : Fin (3 - 1)) = 0 := rfl
  have e1 : siteR (n := 3) (0 : Fin (3 - 1)) = 1 := rfl
  have e2 : siteL (n := 3) (1 : Fin (3 - 1)) = 1 := rfl
  have e3 : siteR (n := 3) (1 : Fin (3 - 1)) = 2 := rfl
  have h0 : ∀ q : PauliLabel 3, OnLayer 0 q ↔ q 2 = 0 := fun q => by
    constructor
    · rintro ⟨i, hi, h⟩
      have hi0 : i = (0 : Fin (3 - 1)) := Fin.ext (by have := i.2; change i.1 = 0; omega)
      subst hi0
      exact h 2 (by decide) (by decide)
    · refine fun h => ⟨(0 : Fin (3 - 1)), rfl, fun k h1 h2 => ?_⟩
      rw [e0] at h1
      rw [e1] at h2
      obtain rfl : k = 2 := by omega
      exact h
  have h1 : ∀ q : PauliLabel 3, OnLayer 1 q ↔ q 0 = 0 := fun q => by
    constructor
    · rintro ⟨i, hi, h⟩
      have hi0 : i = (1 : Fin (3 - 1)) := Fin.ext (by have := i.2; change i.1 = 1; omega)
      subst hi0
      exact h 0 (by decide) (by decide)
    · refine fun h => ⟨(1 : Fin (3 - 1)), rfl, fun k h1 h2 => ?_⟩
      rw [e2] at h1
      rw [e3] at h2
      obtain rfl : k = 0 := by omega
      exact h
  rw [h0, h1]
  rfl

theorem revLabel_revLabel (p : PauliLabel n) : revLabel (revLabel p) = p := funext fun k => by
  simp [revLabel]

/-- On three sites the reversal exchanges the two Clifford layers. -/
theorem mem_cliffFix_zero_iff_revE {x : OpVec 3 t} :
    x ∈ (opSystem 3 t).cliffFix 0 ↔ revE 3 t x ∈ (opSystem 3 t).cliffFix 1 := by
  constructor
  · intro h r hr
    have h2 : OnLayer 0 (revLabel r) := onLayer_revLabel_three.1 (by rwa [revLabel_revLabel])
    rw [← revLabel_revLabel r, ← revE_C, h _ h2]
  · intro h r hr
    have h2 := h _ (onLayer_revLabel_three.2 hr)
    rw [← revE_C] at h2
    rw [← revE_revE ((opSystem 3 t).C r x), h2, revE_revE]

theorem mem_cliffFix_one_iff_revE {x : OpVec 3 t} :
    x ∈ (opSystem 3 t).cliffFix 1 ↔ revE 3 t x ∈ (opSystem 3 t).cliffFix 0 := by
  rw [mem_cliffFix_zero_iff_revE, revE_revE]

end PathGap.Qubit

end
