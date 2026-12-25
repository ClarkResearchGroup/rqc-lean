import StrongKDesign.BlockMiddle.HsSweep
import StrongKDesign.SweepSharp.FiltrationDecomp
import RqcLean.Entropy.Pinching.Reassembly
import StrongKDesign.Tools.BellDefect.HellDefect
import RqcLean.Matrix.OperatorJensen

/-!
# Reassembly of a sector from its harmonic parts (PDF Lemmas 9.1 and 9.2)

The interface is in `StrongKDesign/SweepSharp/ReassembleDefs.lean`. The state is carried by the intertwiners of
`exists_sectorDecomp` to the direct sum of the harmonic sectors; there its diagonal blocks are the harmonic states, and
`Rqc.tv_reassemble` puts them together. The Hilbert–Schmidt contraction on the direct sum follows from the one of the
sector `(p, r)`, since every level embeds into it by EPR insertions.

Three pieces, each usable alone:

1. the embedding `SectorDecomp.lift` of `K_{p,r} ⊗ α` into the direct sum intertwines the circuit channels and the
   Haar twirl (`lift_mixChan`, `lift_haarCE`), so an error bound on the direct sum gives one on `K_{p,r}`
   (`sum_povm_le_of_lift`);
2. reassembly on the direct sum, for every harmonic (subnormalized) state (`Levels.reassembly`);
3. the entropy corollary per block (`Levels.hell_le_sum_Drel`, `SectorDecomp.sum_Drel_blocks_le`).

## Main results

* **`harmonicReassembly`** : `HarmonicReassembly`, the composition for states of `K_{p,r}`;
* `abs_effect_le_of_povm`: from POVM bounds to effects `0 ≤ M ≤ 1`;
* **`parErrLe_cat_of_harm`**: the same as a parallel error of the circuit `S` then `T`;
* `harmLe_of_qsecLe`, `harmLe_of_secLe`: the harmonic hypothesis from `QSecLe` (mixed sectors) and `SecLe`
  (one-sided sectors);
* `hsContr_sweeps`: the contraction hypothesis for consecutive sweeps;
* `hell_le_Drel`: `tr (√ρ − √(E ρ))² ≤ D(ρ‖E ρ)` for every state and conditional expectation.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Hellinger distance to a conditional expectation, every state -/

section Hell

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem continuousOn_msqrt_stateSet : ContinuousOn (Rqc.msqrt (ι := ι)) (Rqc.stateSet ι) := by
  have h : ContinuousOn (CFC.sqrt : Matrix ι ι ℂ → Matrix ι ι ℂ) (Rqc.stateSet ι) :=
    CFC.continuousOn_sqrt.mono fun X hX => Matrix.nonneg_iff_posSemidef.2 hX.1
  exact h.congr fun X hX => Rqc.msqrt_eq_cfc_sqrt hX.1

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive semidefinite square root is the square root. -/
theorem msqrt_eq_of_sq {X Y : Matrix ι ι ℂ} (hY : Y.PosSemidef) (h : Y * Y = X) : Rqc.msqrt X = Y := by
  have hX : X.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self Y
    rwa [hY.isHermitian.eq, h] at this
  rw [Rqc.msqrt_eq_cfc_sqrt hX]
  exact CFC.sqrt_unique h (Matrix.nonneg_iff_posSemidef.2 hY)

theorem msqrt_smul_nonneg {X : Matrix ι ι ℂ} (hX : X.PosSemidef) {w : ℝ} (hw : 0 ≤ w) :
    Rqc.msqrt (w • X) = Real.sqrt w • Rqc.msqrt X := by
  have hs : (Rqc.msqrt X).PosSemidef := Rqc.msqrt_posSemidef hX
  refine msqrt_eq_of_sq (hs.smul (Real.sqrt_nonneg _)) ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hw, Rqc.msqrt_mul_msqrt_of_posSemidef hX]

/-- `tr (√x − √(Ex))² ≤ D(x‖Ex)` for every state `x`. -/
theorem hell_le_Drel {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : Rqc.IsCondExp E) {x : Matrix ι ι ℂ}
    (hx : x ∈ Rqc.stateSet ι) :
    ((Rqc.msqrt x - Rqc.msqrt (E x)) ^ 2).trace.re ≤ Rqc.Drel x (E x) := by
  have hEs : Set.MapsTo E (Rqc.stateSet ι) (Rqc.stateSet ι) := fun σ hσ =>
    ⟨hE.posSemidef σ hσ.1, by rw [hE.trace]; exact hσ.2⟩
  have hEc : Continuous E := LinearMap.continuous_of_finiteDimensional E
  have heq : ∀ σ ∈ Rqc.stateSet ι, Rqc.Drel σ (E σ) = Rqc.vnEntropy (E σ) - Rqc.vnEntropy σ := fun σ hσ =>
    hE.Drel_eq_vnEntropy_sub' hσ.1 hσ.2
  have hf : ContinuousOn (fun σ => ((Rqc.msqrt σ - Rqc.msqrt (E σ)) ^ 2).trace.re) (Rqc.stateSet ι) := by
    have h1 : ContinuousOn (fun σ => Rqc.msqrt σ - Rqc.msqrt (E σ)) (Rqc.stateSet ι) :=
      continuousOn_msqrt_stateSet.sub (continuousOn_msqrt_stateSet.comp hEc.continuousOn hEs)
    have h2 : Continuous fun Y : Matrix ι ι ℂ => (Y ^ 2).trace.re :=
      Complex.continuous_re.comp (continuous_id.pow 2).matrix_trace
    exact h2.comp_continuousOn h1
  have hg : ContinuousOn (fun σ => Rqc.vnEntropy (E σ) - Rqc.vnEntropy σ) (Rqc.stateSet ι) :=
    (Rqc.continuousOn_vnEntropy_stateSet.comp hEc.continuousOn hEs).sub Rqc.continuousOn_vnEntropy_stateSet
  rw [heq x hx]
  refine Rqc.le_of_le_on_posDef (f := fun σ => ((Rqc.msqrt σ - Rqc.msqrt (E σ)) ^ 2).trace.re) hx
    (hf x hx) (hg x hx) fun σ hσ hpd => ?_
  have h := Rqc.whell_one_le_drelU hpd (hE.posDef hpd)
  rw [Rqc.whell, Rqc.drelU, Matrix.one_mul, hE.trace, heq σ hσ] at h
  linarith

end Hell

/-! ## Channels of a representation -/

section RepChan

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- The global twirl of a representation of the unitaries of the whole register. -/
def repHaar (π : UG (Reg n q) →ₜ* unitaryGroup m ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
  Rqc.groupTwirl (haar (Reg n q)) π

/-- The gate twirls of the representation `π` along an edge list, in firing order. -/
def repChan (π : UG (Reg n q) →ₜ* unitaryGroup m ℂ) : List (Edge n) → (Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)
  | [] => LinearMap.id
  | e :: l => repChan π l ∘ₗ Rqc.groupTwirl (haar (Fin q × Fin q)) (π.comp (gateRep e))

/-- A mixture of edge lists, for the representation `π`. -/
def repMix {σ : Type*} [Fintype σ] (π : UG (Reg n q) →ₜ* unitaryGroup m ℂ) (w : σ → ℝ)
    (ls : σ → List (Edge n)) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
  ∑ s, (w s : ℂ) • repChan π (ls s)

theorem chanList_eq_repChan (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (l : List (Edge n))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α l X = repChan (parRepA p p' α) l X := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => exact ih _

theorem mixChan_eq_repMix {σ : Type*} [Fintype σ] (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (w : σ → ℝ) (ls : σ → List (Edge n)) :
    mixChan p p' α w ls = repMix (parRepA (n := n) (q := q) p p' α) w ls := by
  refine LinearMap.ext fun X => ?_
  simp only [mixChan, repMix, LinearMap.sum_apply, LinearMap.smul_apply, chanList_eq_repChan]

theorem repMix_apply {σ : Type*} [Fintype σ] (π : UG (Reg n q) →ₜ* unitaryGroup m ℂ) (w : σ → ℝ)
    (ls : σ → List (Edge n)) (X : Matrix m m ℂ) :
    repMix π w ls X = ∑ s, (w s : ℂ) • repChan π (ls s) X := by
  simp only [repMix, LinearMap.sum_apply, LinearMap.smul_apply]

/-- An intertwiner transports a twirl. -/
theorem conj_groupTwirl {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    {π : G →ₜ* unitaryGroup m ℂ} {π' : G →ₜ* unitaryGroup k ℂ} (A : Matrix k m ℂ)
    (h : ∀ g, (π' g : Matrix k k ℂ) * A = A * (π g : Matrix m m ℂ)) (X : Matrix m m ℂ) :
    A * Rqc.groupTwirl μ π X * Aᴴ = Rqc.groupTwirl μ π' (A * X * Aᴴ) := by
  have hc : Continuous fun g => (π g : Matrix m m ℂ) * X * (π g : Matrix m m ℂ)ᴴ :=
    ((Rqc.continuous_rep π).matrix_mul continuous_const).matrix_mul (Rqc.continuous_rep π).matrix_conjTranspose
  rw [Rqc.groupTwirl_apply, Rqc.groupTwirl_apply, Rqc.mint_conj_rect A hc]
  congr 1
  funext g
  have h' : (π g : Matrix m m ℂ)ᴴ * Aᴴ = Aᴴ * (π' g : Matrix k k ℂ)ᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, h g]
  calc A * ((π g : Matrix m m ℂ) * X * (π g : Matrix m m ℂ)ᴴ) * Aᴴ
      = (A * (π g : Matrix m m ℂ)) * X * ((π g : Matrix m m ℂ)ᴴ * Aᴴ) := by simp only [Matrix.mul_assoc]
    _ = (π' g : Matrix k k ℂ) * (A * X * Aᴴ) * (π' g : Matrix k k ℂ)ᴴ := by
      rw [← h g, h']; simp only [Matrix.mul_assoc]

variable {π : UG (Reg n q) →ₜ* unitaryGroup m ℂ} {π' : UG (Reg n q) →ₜ* unitaryGroup k ℂ} {A : Matrix k m ℂ}

theorem conj_repHaar (h : ∀ U, (π' U : Matrix k k ℂ) * A = A * (π U : Matrix m m ℂ)) (X : Matrix m m ℂ) :
    A * repHaar π X * Aᴴ = repHaar π' (A * X * Aᴴ) :=
  conj_groupTwirl _ A h X

theorem conj_repChan (h : ∀ U, (π' U : Matrix k k ℂ) * A = A * (π U : Matrix m m ℂ)) (l : List (Edge n))
    (X : Matrix m m ℂ) : A * repChan π l X * Aᴴ = repChan π' l (A * X * Aᴴ) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    change A * repChan π l (Rqc.groupTwirl _ (π.comp (gateRep e)) X) * Aᴴ =
      repChan π' l (Rqc.groupTwirl _ (π'.comp (gateRep e)) (A * X * Aᴴ))
    rw [ih, conj_groupTwirl (π := π.comp (gateRep e)) (π' := π'.comp (gateRep e)) _ A (fun u => h (gateRep e u))]

theorem conj_repMix {σ : Type*} [Fintype σ] (h : ∀ U, (π' U : Matrix k k ℂ) * A = A * (π U : Matrix m m ℂ))
    (w : σ → ℝ) (ls : σ → List (Edge n)) (X : Matrix m m ℂ) :
    A * repMix π w ls X * Aᴴ = repMix π' w ls (A * X * Aᴴ) := by
  simp only [repMix_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, conj_repChan h]

theorem posSemidef_repChan (l : List (Edge n)) {X : Matrix m m ℂ} (hX : X.PosSemidef) :
    (repChan π l X).PosSemidef := by
  induction l generalizing X with
  | nil => exact hX
  | cons e l ih => exact ih ((Rqc.isCondExp_groupTwirl _ _).posSemidef _ hX)

theorem trace_repChan (l : List (Edge n)) (X : Matrix m m ℂ) : (repChan π l X).trace = X.trace := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    exact (ih _).trans ((Rqc.isCondExp_groupTwirl _ _).trace _)

theorem repChan_one (l : List (Edge n)) : repChan π l 1 = 1 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change repChan π l (Rqc.groupTwirl _ (π.comp (gateRep e)) 1) = 1
    rw [(Rqc.isCondExp_groupTwirl _ _).map_one, ih]

theorem repChan_mul_fixed (l : List (Edge n)) {F : Matrix m m ℂ} (hF : Rqc.InRepCommutant π F)
    (X : Matrix m m ℂ) : repChan π l (X * F) = repChan π l X * F := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    change repChan π l (Rqc.groupTwirl _ (π.comp (gateRep e)) (X * F)) =
      repChan π l (Rqc.groupTwirl _ (π.comp (gateRep e)) X) * F
    rw [Rqc.groupTwirl_mul_right _ (π := π.comp (gateRep e)) (fun u => hF (gateRep e u)), ih]

theorem posSemidef_repMix {σ : Type*} [Fintype σ] {w : σ → ℝ} (hw : IsMixWeight w) (ls : σ → List (Edge n))
    {X : Matrix m m ℂ} (hX : X.PosSemidef) : (repMix π w ls X).PosSemidef := by
  rw [repMix_apply]
  refine posSemidef_sum _ fun s _ => (posSemidef_repChan (ls s) hX).smul ?_
  exact_mod_cast hw.nonneg s

theorem sum_weight {σ : Type*} [Fintype σ] {w : σ → ℝ} (hw : IsMixWeight w) : ∑ s, (w s : ℂ) = 1 := by
  exact_mod_cast hw.sum_eq_one

theorem trace_repMix {σ : Type*} [Fintype σ] {w : σ → ℝ} (hw : IsMixWeight w) (ls : σ → List (Edge n))
    (X : Matrix m m ℂ) : (repMix π w ls X).trace = X.trace := by
  simp only [repMix_apply, trace_sum, trace_smul, trace_repChan, ← Finset.sum_smul, sum_weight hw, one_smul]

theorem repMix_one {σ : Type*} [Fintype σ] {w : σ → ℝ} (hw : IsMixWeight w) (ls : σ → List (Edge n)) :
    repMix π w ls 1 = 1 := by
  simp only [repMix_apply, repChan_one, ← Finset.sum_smul, sum_weight hw, one_smul]

theorem repMix_mul_fixed {σ : Type*} [Fintype σ] (w : σ → ℝ) (ls : σ → List (Edge n)) {F : Matrix m m ℂ}
    (hF : Rqc.InRepCommutant π F) (X : Matrix m m ℂ) : repMix π w ls (X * F) = repMix π w ls X * F := by
  simp only [repMix_apply, repChan_mul_fixed _ hF, Matrix.sum_mul, Matrix.smul_mul]

theorem repHaar_repMix_eq {σ : Type*} [Fintype σ] {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {w : σ → ℝ} (hw : IsMixWeight w) (ls : σ → List (Edge n))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (mixChan p p' α w ls X) = haarCE p p' α X := by
  simp only [mixChan, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, haarCE_chanList,
    ← Finset.sum_smul, sum_weight hw, one_smul]

end RepChan

/-! ## Direct sums -/

section Blocks

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {K : κ → Type*} [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]

/-- The inclusion of the block `x` into the direct sum. -/
def blockIncl (K : κ → Type*) [∀ x, DecidableEq (K x)] (x : κ) : Matrix (Σ y, K y) (K x) ℂ := (1 : Matrix (Σ y, K y) (Σ y, K y) ℂ).submatrix id (Sigma.mk x)

theorem mul_blockIncl {l : Type*} [Fintype l] (A : Matrix l (Σ y, K y) ℂ) (x : κ) :
    A * blockIncl K x = A.submatrix id (Sigma.mk x) := by
  ext i j
  simp only [blockIncl, mul_apply, submatrix_apply, id, one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem blockDiagonal'_mul_blockIncl (M : ∀ x, Matrix (K x) (K x) ℂ) (x : κ) :
    blockDiagonal' M * blockIncl K x = blockIncl K x * M x := by
  ext ⟨y, i⟩ j
  rw [mul_blockIncl]
  have h : (blockIncl K x * M x : Matrix (Σ y, K y) (K x) ℂ) ⟨y, i⟩ j =
      ∑ a, (1 : Matrix (Σ y, K y) (Σ y, K y) ℂ) ⟨y, i⟩ ⟨x, a⟩ * M x a j := rfl
  rw [h, submatrix_apply, id]
  by_cases hyx : y = x
  · subst hyx
    rw [blockDiagonal'_apply_eq, Finset.sum_eq_single i]
    · rw [one_apply_eq, one_mul]
    · intro a _ ha
      rw [one_apply_ne (fun e => ha (eq_of_heq (Sigma.mk.inj e).2).symm), zero_mul]
    · simp
  · rw [blockDiagonal'_apply_ne _ _ _ hyx, Finset.sum_eq_zero]
    intro a _
    rw [one_apply_ne (fun e => hyx (Sigma.mk.inj e).1), zero_mul]

theorem blockDiagonal'_eq_sum_incl (M : ∀ x, Matrix (K x) (K x) ℂ) :
    blockDiagonal' M = ∑ x, blockIncl K x * M x * (blockIncl K x)ᴴ := by
  have h1 : ∑ x, blockIncl K x * (blockIncl K x)ᴴ = 1 := by
    ext ⟨y, i⟩ ⟨z, j⟩
    have h : ∀ x, (blockIncl K x * (blockIncl K x)ᴴ) ⟨y, i⟩ ⟨z, j⟩ =
        ∑ a, (1 : Matrix (Σ y, K y) (Σ y, K y) ℂ) ⟨y, i⟩ ⟨x, a⟩ *
          star ((1 : Matrix (Σ y, K y) (Σ y, K y) ℂ) ⟨z, j⟩ ⟨x, a⟩) := fun x => rfl
    rw [Matrix.sum_apply]
    simp only [h]
    rw [← Fintype.sum_sigma' (fun x a => (1 : Matrix (Σ y, K y) (Σ y, K y) ℂ) ⟨y, i⟩ ⟨x, a⟩ *
          star ((1 : Matrix (Σ y, K y) (Σ y, K y) ℂ) ⟨z, j⟩ ⟨x, a⟩)), Finset.sum_eq_single ⟨y, i⟩]
    · rw [one_apply_eq, one_mul, one_apply, one_apply]
      by_cases e : (⟨y, i⟩ : Σ y, K y) = ⟨z, j⟩
      · rw [ite_eq_left e, ite_eq_left e.symm, star_one]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e), star_zero]
    · intro a _ ha
      rw [one_apply_ne ha.symm, zero_mul]
    · simp
  conv_lhs => rw [← Matrix.mul_one (blockDiagonal' M), ← h1, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← Matrix.mul_assoc, blockDiagonal'_mul_blockIncl]

theorem posSemidef_blockDiag {M : ∀ x, Matrix (K x) (K x) ℂ} (hM : ∀ x, (M x).PosSemidef) :
    (blockDiagonal' M).PosSemidef := by
  rw [blockDiagonal'_eq_sum_incl]
  exact posSemidef_sum _ fun x _ => (hM x).mul_mul_conjTranspose_same _

theorem msqrt_blockDiagonal' {M : ∀ x, Matrix (K x) (K x) ℂ} (hM : ∀ x, (M x).PosSemidef) :
    Rqc.msqrt (blockDiagonal' M) = blockDiagonal' fun x => Rqc.msqrt (M x) := by
  refine msqrt_eq_of_sq (posSemidef_blockDiag fun x => Rqc.msqrt_posSemidef (hM x)) ?_
  rw [← blockDiagonal'_mul]
  exact congrArg _ (funext fun x => Rqc.msqrt_mul_msqrt_of_posSemidef (hM x))

theorem blockPinch_eq_blockDiagonal' (X : Matrix (Σ y, K y) (Σ y, K y) ℂ) :
    Rqc.blockPinch Sigma.fst X = blockDiagonal' fun x => X.submatrix (Sigma.mk x) (Sigma.mk x) := by
  ext ⟨y, i⟩ ⟨z, j⟩
  have h : ∀ k, (Rqc.blockP (Sigma.fst : (Σ y, K y) → κ) k * X * Rqc.blockP (Sigma.fst : (Σ y, K y) → κ) k) ⟨y, i⟩ ⟨z, j⟩ =
      (if y = k then 1 else 0) * X ⟨y, i⟩ ⟨z, j⟩ * (if z = k then 1 else 0) := fun k => by
    rw [Rqc.blockP, mul_diagonal, diagonal_mul]
  rw [Rqc.blockPinch, Matrix.sum_apply]
  simp only [h]
  by_cases hyz : y = z
  · subst hyz
    rw [blockDiagonal'_apply_eq, Finset.sum_eq_single y]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · rw [blockDiagonal'_apply_ne _ _ _ hyz, Finset.sum_eq_zero]
    intro k _
    by_cases h1 : y = k
    · have h2 : z ≠ k := fun h2 => hyz (h1.trans h2.symm)
      simp [h2]
    · simp [h1]

/-- The direct sum of representations. -/
def sigmaRep {G : Type*} [Group G] [TopologicalSpace G] (π : ∀ x, G →ₜ* unitaryGroup (K x) ℂ) :
    G →ₜ* unitaryGroup (Σ y, K y) ℂ where
  toFun g := ⟨blockDiagonal' fun x => (π x g : Matrix (K x) (K x) ℂ), by
    rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
      ← blockDiagonal'_one]
    exact congrArg _ (funext fun x => mem_unitaryGroup_iff'.1 (π x g).2)⟩
  map_one' := Subtype.ext (by
    change (blockDiagonal' fun x => (π x 1 : Matrix (K x) (K x) ℂ)) = 1
    simp only [map_one, OneMemClass.coe_one]
    exact blockDiagonal'_one)
  map_mul' g h := Subtype.ext (by
    change (blockDiagonal' fun x => (π x (g * h) : Matrix (K x) (K x) ℂ)) =
      (blockDiagonal' fun x => (π x g : Matrix (K x) (K x) ℂ)) *
        blockDiagonal' fun x => (π x h : Matrix (K x) (K x) ℂ)
    rw [← blockDiagonal'_mul]
    simp only [map_mul, Submonoid.coe_mul])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.matrix_blockDiagonal' (continuous_pi fun x => Rqc.continuous_rep (π x))

theorem coe_sigmaRep {G : Type*} [Group G] [TopologicalSpace G] (π : ∀ x, G →ₜ* unitaryGroup (K x) ℂ)
    (g : G) : (sigmaRep π g : Matrix (Σ y, K y) (Σ y, K y) ℂ) =
      blockDiagonal' fun x => (π x g : Matrix (K x) (K x) ℂ) := rfl

omit [(x : κ) → DecidableEq (K x)] in
theorem blockDiagonal'_mul_apply {l : Type*} (M : ∀ x, Matrix (K x) (K x) ℂ) (N : Matrix (Σ y, K y) l ℂ) (x : κ)
    (s : K x) (c : l) :
    (blockDiagonal' M * N) ⟨x, s⟩ c = ∑ t, M x s t * N ⟨x, t⟩ c := by
  rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single x]
  · simp only [blockDiagonal'_apply_eq]
  · intro z _ hz
    simp [blockDiagonal'_apply_ne _ _ _ hz.symm]
  · simp

end Blocks

/-! ## Sector facts -/

section Sector

/-- EPR insertions, with the sector numbers as variables. -/
theorem exists_eprTower' [NeZero q] {a b d p r : ℕ} (ha : a + d = p) (hb : b + d = r) :
    ∃ V : Matrix (PReg n q p r) (PReg n q a b) ℂ, Vᴴ * V = 1 ∧
      (∀ U : UG (Reg n q), parRep p r (U : Matrix (Reg n q) (Reg n q) ℂ) * V =
        V * parRep a b (U : Matrix (Reg n q) (Reg n q) ℂ)) := by
  subst ha hb
  exact exists_eprTower a b d

/-- A reference-carrying intertwiner between harmonic sectors of different depth vanishes. -/
theorem eq_zero_of_harm_ref [NeZero q] {P1 R1 P2 R2 e : ℕ} (hP : P2 + e + 1 = P1) (hR : R2 + e + 1 = R1)
    {M1 M2 : Type} [Fintype M1] [DecidableEq M1] [Fintype M2] [DecidableEq M2]
    (Z : Matrix (PReg n q P1 R1 × M1) (PReg n q P2 R2 × M2) ℂ)
    (hZ : ∀ U : UG (Reg n q), (parRepA P1 R1 M1 U : Matrix (PReg n q P1 R1 × M1) (PReg n q P1 R1 × M1) ℂ) * Z =
      Z * (parRepA P2 R2 M2 U : Matrix (PReg n q P2 R2 × M2) (PReg n q P2 R2 × M2) ℂ))
    (hh : harmProj n q P1 R1 M1 * Z = Z) : Z = 0 := by
  subst hP hR
  have hPZ : pairProj (n := n) (q := q) (P2 + e) (R2 + e) M1 * Z = 0 := by
    have h := hh
    simp only [harmProj, Matrix.sub_mul, Matrix.one_mul] at h
    exact sub_eq_self.1 h
  have hentry : ∀ (U : UG (Reg n q)) (u : PReg n q (P2 + e + 1) (R2 + e + 1)) (m : M1) (v : PReg n q P2 R2)
      (g : M2), ∑ u', parRep (P2 + e + 1) (R2 + e + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) u u' * Z (u', m) (v, g) =
        ∑ v', Z (u, m) (v', g) * parRep P2 R2 (U : Matrix (Reg n q) (Reg n q) ℂ) v' v := by
    intro U u m v g
    have h := congrFun (congrFun (hZ U) (u, m)) (v, g)
    rw [mul_apply, mul_apply, Fintype.sum_prod_type] at h
    conv at h => rhs; rw [Fintype.sum_prod_type]
    simp only [coe_parRepA, kroneckerMap_apply, one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  ext ⟨u, m⟩ ⟨v, g⟩
  set Y : Matrix (PReg n q (P2 + e + 1) (R2 + e + 1) × M1) (PReg n q P2 R2 × M1) ℂ :=
    Matrix.of fun x y => if y.2 = m then Z x (y.1, g) else 0 with hY
  have hY0 : Y = 0 := by
    refine eq_zero_of_harm_intertwiner P2 R2 e M1 Y (fun U => ?_) ?_
    · ext ⟨u1, m1⟩ ⟨v1, m2⟩
      rw [mul_apply, mul_apply, Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      simp only [hY, of_apply, coe_parRepA, kroneckerMap_apply, one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
        Finset.sum_const_zero]
      split_ifs
      · exact hentry U u1 m1 v1 g
      · rfl
    · ext ⟨u1, m1⟩ ⟨v1, m2⟩
      have h : (pairProj (n := n) (q := q) (P2 + e) (R2 + e) M1 * Y) (u1, m1) (v1, m2) =
          if m2 = m then (pairProj (n := n) (q := q) (P2 + e) (R2 + e) M1 * Z) (u1, m1) (v1, g) else 0 := by
        rw [mul_apply, mul_apply]
        split_ifs with hm
        · simp only [hY, of_apply, ite_eq_left hm]
        · simp only [hY, of_apply, ite_eq_right hm, mul_zero, Finset.sum_const_zero]
      rw [h, hPZ]
      simp
  have := congrFun (congrFun hY0 (u, m)) (v, m)
  simpa [hY] using this

end Sector

/-! ## The direct sum of the levels -/

/-- `tr (√x − √(Ex))² ≤ D(x‖Ex)` for every positive semidefinite `x`. -/
theorem hell_le_Drel_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : Rqc.IsCondExp E) {x : Matrix ι ι ℂ} (hx : x.PosSemidef) :
    ((Rqc.msqrt x - Rqc.msqrt (E x)) ^ 2).trace.re ≤ Rqc.Drel x (E x) := by
  have hnn : 0 ≤ x.trace.re := (Complex.le_def.mp hx.trace_nonneg).1
  rcases hnn.eq_or_lt with h0 | hpos
  · have him : x.trace.im = 0 := ((Complex.le_def.mp hx.trace_nonneg).2).symm
    have hx0 : x = 0 := hx.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
    subst hx0
    have hs0 : Rqc.msqrt (0 : Matrix ι ι ℂ) = 0 := msqrt_eq_of_sq PosSemidef.zero (Matrix.zero_mul _)
    simp [hs0, Rqc.Drel]
  · set w := x.trace.re with hw
    set y := (w⁻¹ : ℝ) • x with hy
    have hys : y ∈ Rqc.stateSet ι := by
      refine ⟨hx.smul (inv_nonneg.2 hpos.le), ?_⟩
      rw [hy, trace_smul, Complex.smul_re, smul_eq_mul, ← hw, inv_mul_cancel₀ hpos.ne']
    have e : x = w • y := by rw [hy, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hEy : E x = w • E y := by rw [e, LinearMap.map_smul_of_tower]
    have hD : Rqc.Drel x (E x) = w * Rqc.Drel y (E y) := by
      conv_lhs => rw [e]
      exact hE.Drel_smul hys.1.isHermitian hpos
    have hH : ((Rqc.msqrt x - Rqc.msqrt (E x)) ^ 2).trace.re =
        w * ((Rqc.msqrt y - Rqc.msqrt (E y)) ^ 2).trace.re := by
      rw [hEy]
      conv_lhs => rw [e]
      rw [msqrt_smul_nonneg hys.1 hpos.le, msqrt_smul_nonneg (hE.posSemidef _ hys.1) hpos.le, ← smul_sub, sq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hpos.le, ← sq, trace_smul,
        Complex.smul_re, smul_eq_mul]
    rw [hH, hD]
    exact mul_le_mul_of_nonneg_left (hell_le_Drel hE hys) hpos.le

namespace Levels

variable {p r : ℕ} (D : Levels p r) (n q : ℕ)

/-- The basis of the direct sum of the levels. -/
abbrev Idx : Type := Σ x, PReg n q (D.P x) (D.R x) × D.Mu x

/-- The representation on the direct sum. -/
def rep : UG (Reg n q) →ₜ* unitaryGroup (D.Idx n q) ℂ := sigmaRep fun x => parRepA (D.P x) (D.R x) (D.Mu x)

theorem coe_rep (U : UG (Reg n q)) : (D.rep n q U : Matrix (D.Idx n q) (D.Idx n q) ℂ) =
    blockDiagonal' fun x => (parRepA (D.P x) (D.R x) (D.Mu x) U :
      Matrix (PReg n q (D.P x) (D.R x) × D.Mu x) (PReg n q (D.P x) (D.R x) × D.Mu x) ℂ) := rfl

/-- The harmonic projection of the direct sum. -/
def harmSum : Matrix (D.Idx n q) (D.Idx n q) ℂ := blockDiagonal' fun x => harmProj n q (D.P x) (D.R x) (D.Mu x)

variable {n q}

theorem conjTranspose_harmSum : (D.harmSum n q)ᴴ = (D.harmSum n q) := by
  rw [harmSum, blockDiagonal'_conjTranspose]
  exact congrArg _ (funext fun x => conjTranspose_harmProj _ _ _)

theorem harmSum_mul_self : (D.harmSum n q) * (D.harmSum n q) = (D.harmSum n q) := by
  rw [harmSum, ← blockDiagonal'_mul]
  exact congrArg _ (funext fun x => harmProj_mul_self _ _ _)

theorem inRepCommutant_harmSum : Rqc.InRepCommutant (D.rep n q) (D.harmSum n q) := fun U => by
  rw [coe_rep, harmSum, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  exact congrArg _ (funext fun x => inRepCommutant_harmProj (D.P x) (D.R x) (D.Mu x) U)

theorem inRepCommutant_blockP (k : D.L) : Rqc.InRepCommutant (D.rep n q) (Rqc.blockP Sigma.fst k) := fun U => by
  ext i j
  rw [Rqc.blockP, mul_diagonal, diagonal_mul, coe_rep]
  obtain ⟨x, a⟩ := i
  obtain ⟨y, b⟩ := j
  by_cases h : x = y
  · subst h; rw [mul_comm]
  · rw [blockDiagonal'_apply_ne _ _ _ h]; simp

theorem commute_blockP_harmSum (k : D.L) : Commute (Rqc.blockP Sigma.fst k) (D.harmSum n q) := by
  show Rqc.blockP Sigma.fst k * (D.harmSum n q) = (D.harmSum n q) * Rqc.blockP Sigma.fst k
  ext i j
  rw [Rqc.blockP, mul_diagonal, diagonal_mul, harmSum]
  obtain ⟨x, a⟩ := i
  obtain ⟨y, b⟩ := j
  by_cases h : x = y
  · subst h; rw [mul_comm]
  · rw [blockDiagonal'_apply_ne _ _ _ h]; simp

/-- **The global twirl kills the off-block harmonic operators**: no intertwiners between different depths. -/
theorem repHaar_eq_zero_of_offBlock [NeZero q] (X : Matrix (D.Idx n q) (D.Idx n q) ℂ) (hX : (D.harmSum n q) * X * (D.harmSum n q) = X)
    (hpin : Rqc.blockPinch Sigma.fst X = 0) : repHaar (D.rep n q) X = 0 := by
  set E := repHaar (D.rep n q) with hEdef
  set H := (D.harmSum n q) with hH
  have hE : Rqc.IsCondExp E := Rqc.isCondExp_groupTwirl _ _
  have hHcomm : Rqc.InRepCommutant (D.rep n q) H := D.inRepCommutant_harmSum
  have hcomm_blockP : ∀ k, Rqc.InRepCommutant (D.rep n q) (Rqc.blockP Sigma.fst k) := D.inRepCommutant_blockP
  have hHh : Hᴴ = H := D.conjTranspose_harmSum
  have hHH : H * H = H := D.harmSum_mul_self
  set Y := E X with hY
  have hYc : Rqc.InRepCommutant (D.rep n q) Y := Rqc.inRepCommutant_groupTwirl _ _ _
  have hHY : H * Y * H = Y := by
    rw [hY, hEdef, repHaar, ← Rqc.groupTwirl_mul_left _ hHcomm, ← Rqc.groupTwirl_mul_right _ hHcomm, hX]
  have hpinY : Rqc.blockPinch Sigma.fst Y = 0 := by
    have h : Rqc.blockPinch Sigma.fst Y = E (Rqc.blockPinch Sigma.fst X) := by
      rw [Rqc.blockPinch, Rqc.blockPinch, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hY, hEdef, repHaar, Rqc.groupTwirl_mul_right _ (hcomm_blockP k),
        Rqc.groupTwirl_mul_left _ (hcomm_blockP k)]
    rw [h, hpin, map_zero]
  have key : ∀ Y' : Matrix (Σ x, PReg n q (D.P x) (D.R x) × D.Mu x)
      (Σ x, PReg n q (D.P x) (D.R x) × D.Mu x) ℂ, Rqc.InRepCommutant (D.rep n q) Y' → H * Y' * H = Y' →
      ∀ x y, D.d x < D.d y → Y'.submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) (Sigma.mk y) = 0 := by
    intro Y' hc' hH' x y hxy
    have hPx := D.hP x
    have hPy := D.hP y
    have hRx := D.hR x
    have hRy := D.hR y
    refine eq_zero_of_harm_ref (e := D.d y - D.d x - 1) (by omega) (by omega) _ (fun U => ?_) ?_
    · ext a b
      have h := congrFun (congrFun (hc' U) ⟨x, a⟩) ⟨y, b⟩
      rw [mul_apply, mul_apply, Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_eq_single x,
        Finset.sum_eq_single y] at h
      · simp only [coe_rep, blockDiagonal'_apply_eq] at h
        exact h
      · intro z _ hz
        simp [coe_rep, blockDiagonal'_apply_ne _ _ _ hz]
      · simp
      · intro z _ hz
        simp [coe_rep, blockDiagonal'_apply_ne _ _ _ hz.symm]
      · simp
    · have h1 : H * Y' = Y' := by
        conv_rhs => rw [← hH']
        conv_lhs => rw [← hH']
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hHH]
      ext a b
      have h := congrFun (congrFun h1 ⟨x, a⟩) ⟨y, b⟩
      rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single x] at h
      · simp only [hH, harmSum, blockDiagonal'_apply_eq] at h
        exact h
      · intro z _ hz
        simp [hH, harmSum, blockDiagonal'_apply_ne _ _ _ hz.symm]
      · simp
  ext ⟨x, a⟩ ⟨y, b⟩
  rcases lt_trichotomy (D.d x) (D.d y) with h | h | h
  · exact congrFun (congrFun (key Y hYc hHY x y h) a) b
  · have hxy : x = y := D.d_injective h
    subst hxy
    have h2 := congrFun (congrFun hpinY ⟨x, a⟩) ⟨x, b⟩
    rw [blockPinch_eq_blockDiagonal', blockDiagonal'_apply_eq] at h2
    exact h2
  · have hYc' : Rqc.InRepCommutant (D.rep n q) Yᴴ := fun U => by
      have h1 : Yᴴ = E Xᴴ := by rw [hY, hE.map_conjTranspose]
      rw [h1]
      exact Rqc.inRepCommutant_groupTwirl _ _ _ U
    have hHY' : H * Yᴴ * H = Yᴴ := by
      have := congrArg conjTranspose hHY
      rwa [conjTranspose_mul, conjTranspose_mul, hHh, ← Matrix.mul_assoc] at this
    have h2 := congrFun (congrFun (key _ hYc' hHY' y x h) b) a
    simpa using h2

/-- **The contraction on the direct sum** follows from the one on the sector `(p, r)`. -/
theorem hsContr_rep [NeZero q] {σ : Type*} [Fintype σ] {w : σ → ℝ} {ls : σ → List (Edge n)} {c : ℝ}
    (hc : HsContr n q p r w ls c) (X : Matrix (D.Idx n q) (D.Idx n q) ℂ) (hX : repHaar (D.rep n q) X = 0) :
    hsN (repMix (D.rep n q) w ls X) ≤ c * hsN X := by
  have hV : ∀ x, ∃ V : Matrix (PReg n q p r) (PReg n q (D.P x) (D.R x)) ℂ, Vᴴ * V = 1 ∧
      (∀ U : UG (Reg n q), parRep p r (U : Matrix (Reg n q) (Reg n q) ℂ) * V =
        V * parRep (D.P x) (D.R x) (U : Matrix (Reg n q) (Reg n q) ℂ)) := fun x =>
    exists_eprTower' (D.hP x) (D.hR x)
  choose V hViso hVint using hV
  set W : Matrix (PReg n q p r × (Σ x, D.Mu x)) (D.Idx n q) ℂ :=
    Matrix.of fun a i => if a.2 = ⟨i.1, i.2.2⟩ then V i.1 a.1 i.2.1 else 0 with hW
  have hWW : Wᴴ * W = 1 := by
    ext ⟨x, k, m⟩ ⟨y, k', m'⟩
    rw [mul_apply, Fintype.sum_prod_type]
    simp only [conjTranspose_apply, hW, of_apply, apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [one_apply]
    by_cases h : (⟨x, m⟩ : Σ x, D.Mu x) = ⟨y, m'⟩
    · obtain ⟨rfl, hm⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq hm
      simp only [ite_true]
      have h2 := congrFun (congrFun (hViso x) k) k'
      rw [mul_apply] at h2
      simp only [conjTranspose_apply] at h2
      rw [h2, one_apply]
      by_cases hk : k = k'
      · subst hk; simp
      · rw [ite_eq_right hk, ite_eq_right]
        intro e
        exact hk (Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj e).2)).1
    · rw [Finset.sum_ite_irrel, Finset.sum_const_zero, ite_eq_right (Ne.symm h), ite_eq_right]
      intro e
      obtain ⟨rfl, e2⟩ := Sigma.mk.inj e
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (eq_of_heq e2)
      exact h rfl
  have hWU : ∀ U, (parRepA p r (Σ x, D.Mu x) U : Matrix (PReg n q p r × (Σ x, D.Mu x))
        (PReg n q p r × (Σ x, D.Mu x)) ℂ) * W = W * ((D.rep n q) U : Matrix (D.Idx n q) (D.Idx n q) ℂ) := by
    intro U
    ext ⟨a, c'⟩ ⟨x, k, m⟩
    have hL : ((parRepA p r (Σ x, D.Mu x) U : Matrix (PReg n q p r × (Σ x, D.Mu x))
          (PReg n q p r × (Σ x, D.Mu x)) ℂ) * W) (a, c') ⟨x, k, m⟩ =
        if c' = ⟨x, m⟩ then (parRep p r (U : Matrix (Reg n q) (Reg n q) ℂ) * V x) a k else 0 := by
      rw [mul_apply, Fintype.sum_prod_type]
      simp only [coe_parRepA, kroneckerMap_apply, one_apply, hW, of_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      split_ifs
      · rw [mul_apply]
      · simp
    have hR : (W * ((D.rep n q) U : Matrix (D.Idx n q) (D.Idx n q) ℂ)) (a, c') ⟨x, k, m⟩ =
        if c' = ⟨x, m⟩ then (V x * parRep (D.P x) (D.R x) (U : Matrix (Reg n q) (Reg n q) ℂ)) a k else 0 := by
      have h1 : (W * ((D.rep n q) U : Matrix (D.Idx n q) (D.Idx n q) ℂ)) (a, c') ⟨x, k, m⟩ =
          ∑ z : PReg n q (D.P x) (D.R x) × D.Mu x, W (a, c') ⟨x, z⟩ * (parRepA (D.P x) (D.R x) (D.Mu x) U :
          Matrix (PReg n q (D.P x) (D.R x) × D.Mu x) (PReg n q (D.P x) (D.R x) × D.Mu x) ℂ) z (k, m) := by
        rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single x]
        · simp only [coe_rep, blockDiagonal'_apply_eq]
        · intro z _ hz
          simp [coe_rep, blockDiagonal'_apply_ne _ _ _ hz]
        · simp
      rw [h1, Fintype.sum_prod_type]
      simp only [coe_parRepA, kroneckerMap_apply, one_apply, hW, of_apply, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      split_ifs with h
      · rw [mul_apply]
      · simp
    rw [hL, hR, hVint x U]
  have hhsW : ∀ Y : Matrix (Σ x, PReg n q (D.P x) (D.R x) × D.Mu x)
      (Σ x, PReg n q (D.P x) (D.R x) × D.Mu x) ℂ, hsN (W * Y * Wᴴ) = hsN Y := fun Y => by
    have e : (W * Y * Wᴴ)ᴴ * (W * Y * Wᴴ) = W * (Yᴴ * Y) * Wᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc W * (Yᴴ * Wᴴ) * (W * Y * Wᴴ) = W * Yᴴ * (Wᴴ * W) * Y * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (Yᴴ * Y) * Wᴴ := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsN, hsN, e, Matrix.trace_mul_cycle, hWW, Matrix.one_mul]
  have h0 : haarCE p r (Σ x, D.Mu x) (W * X * Wᴴ) = 0 := by
    have h := conj_repHaar (π := (D.rep n q)) (π' := parRepA p r (Σ x, D.Mu x)) (A := W) hWU X
    rw [show repHaar (D.rep n q) X = 0 from hX, Matrix.mul_zero, Matrix.zero_mul] at h
    exact h.symm
  have h1 := hc (Σ x, D.Mu x) (W * X * Wᴴ) h0
  rw [mixChan_eq_repMix, ← conj_repMix (π := (D.rep n q)) (A := W) hWU, hhsW, hhsW] at h1
  exact h1

/-- The global twirl of the direct sum acts block by block on block-diagonal matrices. -/
theorem repHaar_blockDiagonal' (A : ∀ x, Matrix (PReg n q (D.P x) (D.R x) × D.Mu x)
      (PReg n q (D.P x) (D.R x) × D.Mu x) ℂ) :
    repHaar (D.rep n q) (blockDiagonal' A) = blockDiagonal' fun x => haarCE (D.P x) (D.R x) (D.Mu x) (A x) := by
  rw [blockDiagonal'_eq_sum_incl, blockDiagonal'_eq_sum_incl, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (conj_repHaar (π := parRepA (D.P x) (D.R x) (D.Mu x)) (π' := D.rep n q)
    (A := blockIncl (fun x => PReg n q (D.P x) (D.R x) × D.Mu x) x)
    (fun U => blockDiagonal'_mul_blockIncl (fun x => (parRepA (D.P x) (D.R x) (D.Mu x) U :
      Matrix (PReg n q (D.P x) (D.R x) × D.Mu x) (PReg n q (D.P x) (D.R x) × D.Mu x) ℂ)) x) (A x)).symm

/-- **The entropy corollary per block**: the Hellinger distance of the block-diagonal part from its twirl is at most
the sum of the relative entropies of the blocks. -/
theorem hell_le_sum_Drel {X : Matrix (D.Idx n q) (D.Idx n q) ℂ} (hX : X.PosSemidef) :
    ((Rqc.msqrt (Rqc.blockPinch Sigma.fst X) -
        Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst X))) ^ 2).trace.re ≤
      ∑ x, Rqc.Drel (X.submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x))
        (haarCE (D.P x) (D.R x) (D.Mu x) (X.submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x))) := by
  set A := fun x => X.submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) with hA
  have hApsd : ∀ x, (A x).PosSemidef := fun x => hX.submatrix _
  have hE : ∀ x, Rqc.IsCondExp (haarCE (n := n) (q := q) (D.P x) (D.R x) (D.Mu x)) := fun x => isCondExp_haarCE _ _ _
  rw [blockPinch_eq_blockDiagonal', ← hA, D.repHaar_blockDiagonal', msqrt_blockDiagonal' hApsd,
    msqrt_blockDiagonal' fun x => (hE x).posSemidef _ (hApsd x), ← blockDiagonal'_sub, sq,
    ← blockDiagonal'_mul, trace_blockDiagonal', Complex.re_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := hell_le_Drel_of_posSemidef (hE x) (hApsd x)
  rwa [sq] at h

/-- **Reassembly on the direct sum** (PDF Lemma 9.2), for every harmonic state of `⊕_x K_{P x,R x} ⊗ Mu x`
(subnormalized states included): if `Φ` contracts the sector `(p, r)` by `c` and the block-diagonal part of `ρ` is
within Hellinger distance `δ` of its twirl, then `Σ_o |tr M_o (Φρ) − tr M_o (Eρ)| ≤ 2δ + √(c · min p r)`. -/
theorem reassembly [NeZero q] {σ : Type*} [Fintype σ] {w : σ → ℝ} {ls : σ → List (Edge n)} {c : ℝ}
    (hw : IsMixWeight w) (hc0 : 0 ≤ c) (hc : HsContr n q p r w ls c)
    {ρ : Matrix (D.Idx n q) (D.Idx n q) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace.re ≤ 1)
    (hHρ : D.harmSum n q * ρ = ρ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hhell : ((Rqc.msqrt (Rqc.blockPinch Sigma.fst ρ) -
      Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst ρ))) ^ 2).trace.re ≤ δ ^ 2)
    {Ω : Type*} [Fintype Ω] (M : Ω → Matrix (D.Idx n q) (D.Idx n q) ℂ) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) :
    ∑ o, |(M o * repMix (D.rep n q) w ls ρ).trace.re - (M o * repHaar (D.rep n q) ρ).trace.re| ≤
      2 * δ + Real.sqrt (c * (min p r : ℕ)) := by
  have hnn : 0 ≤ ρ.trace.re := (Complex.le_def.mp hρ.trace_nonneg).1
  rcases hnn.eq_or_lt with h0 | hpos
  · have him : ρ.trace.im = 0 := ((Complex.le_def.mp hρ.trace_nonneg).2).symm
    have hρ0 : ρ = 0 := hρ.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
    subst hρ0
    simp only [map_zero, Matrix.mul_zero, trace_zero, Complex.zero_re, sub_zero, abs_zero, Finset.sum_const_zero]
    positivity
  · set t := ρ.trace.re with ht
    set ρ₀ := (t⁻¹ : ℝ) • ρ with hρ₀
    have hρ₀psd : ρ₀.PosSemidef := hρ.smul (inv_nonneg.2 hpos.le)
    have hρ₀tr : ρ₀.trace.re = 1 := by
      rw [hρ₀, trace_smul, Complex.smul_re, smul_eq_mul, ← ht, inv_mul_cancel₀ hpos.ne']
    have e : ρ = t • ρ₀ := by rw [hρ₀, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hE : Rqc.IsCondExp (repHaar (D.rep n q)) := Rqc.isCondExp_groupTwirl _ _
    have hpin : Rqc.blockPinch Sigma.fst ρ = t • Rqc.blockPinch Sigma.fst ρ₀ := by
      rw [e]
      simp only [Rqc.blockPinch, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    have hP₀ : (Rqc.blockPinch Sigma.fst ρ₀).PosSemidef := Rqc.posSemidef_blockPinch _ hρ₀psd
    have hhell₀ : ((Rqc.msqrt (Rqc.blockPinch Sigma.fst ρ₀) -
        Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst ρ₀))) ^ 2).trace.re ≤ (δ / Real.sqrt t) ^ 2 := by
      rw [hpin, LinearMap.map_smul_of_tower, msqrt_smul_nonneg hP₀ hpos.le,
        msqrt_smul_nonneg (hE.posSemidef _ hP₀) hpos.le, ← smul_sub, sq, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Real.mul_self_sqrt hpos.le, ← sq, trace_smul, Complex.smul_re, smul_eq_mul] at hhell
      rw [div_pow, Real.sq_sqrt hpos.le, le_div_iff₀ hpos, mul_comm]
      exact hhell
    have main := Rqc.tv_reassemble (ι := D.Idx n q) Sigma.fst (E := repHaar (D.rep n q))
      (Λ := repMix (D.rep n q) w ls) hE
      (fun k => Rqc.groupTwirl_of_inRepCommutant _ (D.inRepCommutant_blockP k))
      (fun X hX => posSemidef_repMix hw ls hX) (trace_repMix hw ls) (repMix_one hw ls)
      (fun X F hF => repMix_mul_fixed w ls (by rw [← hF]; exact Rqc.inRepCommutant_groupTwirl _ _ _) X)
      hc0 (D.hsContr_rep hc) D.conjTranspose_harmSum D.commute_blockP_harmSum D.repHaar_eq_zero_of_offBlock
      hρ₀psd hρ₀tr (by rw [hρ₀, Matrix.mul_smul, hHρ]) (δ := δ / Real.sqrt t) (by positivity) hhell₀ M hM hsum
    have hsc : ∀ o, (M o * repMix (D.rep n q) w ls ρ).trace.re - (M o * repHaar (D.rep n q) ρ).trace.re =
        t * ((M o * repMix (D.rep n q) w ls ρ₀).trace.re - (M o * repHaar (D.rep n q) ρ₀).trace.re) := fun o => by
      conv_lhs => rw [e]
      simp only [LinearMap.map_smul_of_tower, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, mul_sub]
    simp only [hsc, abs_mul, abs_of_pos hpos, ← Finset.mul_sum]
    have hcard : Real.sqrt (c * ((Fintype.card D.L - 1 : ℕ) : ℝ)) ≤ Real.sqrt (c * (min p r : ℕ)) := by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hc0)
      have h := D.card_le
      exact_mod_cast (show Fintype.card D.L - 1 ≤ min p r by omega)
    have hst : t * (δ / Real.sqrt t) ≤ δ := by
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 hpos
      have h1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 htr
      have h2 : t * (δ / Real.sqrt t) = Real.sqrt t * δ := by
        conv_lhs => arg 1; rw [← Real.mul_self_sqrt hpos.le]
        field_simp
      rw [h2]
      exact mul_le_of_le_one_left hδ h1
    calc t * ∑ o, |(M o * repMix (D.rep n q) w ls ρ₀).trace.re - (M o * repHaar (D.rep n q) ρ₀).trace.re|
        ≤ t * (2 * (δ / Real.sqrt t) + Real.sqrt (c * (min p r : ℕ))) :=
          mul_le_mul_of_nonneg_left (main.trans (add_le_add le_rfl hcard)) hpos.le
      _ = 2 * (t * (δ / Real.sqrt t)) + t * Real.sqrt (c * (min p r : ℕ)) := by ring
      _ ≤ 2 * δ + Real.sqrt (c * (min p r : ℕ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hst zero_le_two)
            (mul_le_of_le_one_left (Real.sqrt_nonneg _) htr)

end Levels

/-! ## The embedding of the sector `(p, r)` -/

namespace SectorDecomp

variable {p r : ℕ} {α : Type} [Fintype α] [DecidableEq α] (D : SectorDecomp n q p r α)

/-- The intertwiner into the direct sum. -/
def lift : Matrix (D.Idx n q) (PReg n q p r × α) ℂ := Matrix.of fun i c => D.J i.1 i.2 c

theorem lift_isometry : D.liftᴴ * D.lift = 1 := by
  rw [← D.complete]
  ext a b
  rw [mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
  rfl

theorem rep_mul_lift (U : UG (Reg n q)) : (D.rep n q U : Matrix (D.Idx n q) (D.Idx n q) ℂ) * D.lift =
    D.lift * (parRepA p r α U : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ) := by
  ext ⟨x, s⟩ c
  rw [Levels.coe_rep, blockDiagonal'_mul_apply]
  exact congrFun (congrFun (D.intertwine x U) s) c

theorem harmSum_mul_lift : D.harmSum n q * D.lift = D.lift := by
  ext ⟨x, s⟩ c
  rw [Levels.harmSum, blockDiagonal'_mul_apply]
  exact congrFun (congrFun (D.harm x) s) c

theorem trace_lift_conj (X : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ) :
    (D.lift * X * D.liftᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, D.lift_isometry, Matrix.one_mul]

/-- **The embedding intertwines the circuit channels.** -/
theorem lift_mixChan {σ : Type*} [Fintype σ] (w : σ → ℝ) (ls : σ → List (Edge n))
    (X : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ) :
    D.lift * mixChan p r α w ls X * D.liftᴴ = repMix (D.rep n q) w ls (D.lift * X * D.liftᴴ) := by
  rw [mixChan_eq_repMix]
  exact conj_repMix (π := parRepA p r α) (π' := D.rep n q) (A := D.lift) D.rep_mul_lift w ls X

/-- **The embedding intertwines the Haar twirl.** -/
theorem lift_haarCE (X : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ) :
    D.lift * haarCE p r α X * D.liftᴴ = repHaar (D.rep n q) (D.lift * X * D.liftᴴ) :=
  conj_repHaar (π := parRepA p r α) (π' := D.rep n q) (A := D.lift) D.rep_mul_lift X

/-- **An error bound on the direct sum gives one on `K_{p,r}`.** -/
theorem sum_povm_le_of_lift {X Y : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ} {B : ℝ} (hB : 0 ≤ B)
    {Ω : Type*} [Fintype Ω]
    (h : ∀ M' : Ω → Matrix (D.Idx n q) (D.Idx n q) ℂ, (∀ o, (M' o).PosSemidef) → ∑ o, M' o = 1 →
      ∑ o, |(M' o * (D.lift * X * D.liftᴴ)).trace.re - (M' o * (D.lift * Y * D.liftᴴ)).trace.re| ≤ B)
    (M : Ω → Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) :
    ∑ o, |(M o * X).trace.re - (M o * Y).trace.re| ≤ B := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨o0⟩⟩
  · simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hB
  set J := D.lift with hJ
  have hJJ : Jᴴ * J = 1 := D.lift_isometry
  set M' : Ω → Matrix (D.Idx n q) (D.Idx n q) ℂ :=
    fun o => J * M o * Jᴴ + if o = o0 then 1 - J * Jᴴ else 0 with hM'
  have hJJ1 : (1 - J * Jᴴ).PosSemidef := by
    have hh : (1 - J * Jᴴ)ᴴ = 1 - J * Jᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    have hi : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJJ, Matrix.one_mul]
    have e : 1 - J * Jᴴ = (1 - J * Jᴴ)ᴴ * (1 - J * Jᴴ) := by
      rw [hh, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
    rw [e]
    exact posSemidef_conjTranspose_mul_self _
  have hM'psd : ∀ o, (M' o).PosSemidef := fun o => by
    refine ((hM o).mul_mul_conjTranspose_same J).add ?_
    split_ifs
    exacts [hJJ1, PosSemidef.zero]
  have hM'sum : ∑ o, M' o = 1 := by
    simp only [hM', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Matrix.sum_mul,
      ← Matrix.mul_sum, hsum, Matrix.mul_one, add_sub_cancel]
  have htrM' : ∀ (o : Ω) (X : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ),
      (M' o * (J * X * Jᴴ)).trace = (M o * X).trace := fun o X => by
    have h1 : J * M o * Jᴴ * (J * X * Jᴴ) = J * (M o * X) * Jᴴ := by
      calc J * M o * Jᴴ * (J * X * Jᴴ) = J * M o * (Jᴴ * J) * X * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = J * (M o * X) * Jᴴ := by rw [hJJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : (1 - J * Jᴴ) * (J * X * Jᴴ) = 0 := by
      have : (1 - J * Jᴴ) * J = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hJJ, Matrix.mul_one, sub_self]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.zero_mul, Matrix.zero_mul]
    have h3 : (if o = o0 then 1 - J * Jᴴ else 0) * (J * X * Jᴴ) = 0 := by
      split_ifs
      exacts [h2, Matrix.zero_mul _]
    rw [hM', Matrix.add_mul, h1, h3, add_zero, D.trace_lift_conj]
  have := h M' hM'psd hM'sum
  simpa only [htrM'] using this

/-- **The blocks of a lifted state** have total relative entropy at most `t` after a circuit that brings every harmonic
sector within `t`. -/
theorem sum_Drel_blocks_le {σ₁ : Type*} [Fintype σ₁] {w₁ : σ₁ → ℝ} {ls₁ : σ₁ → List (Edge n)} {t : ℝ}
    (hw₁ : IsMixWeight w₁) (hharm : ∀ j a b : ℕ, a + j = p → b + j = r → HarmLe n q a b w₁ ls₁ t)
    {ρ : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p r × α)) :
    ∑ x, Rqc.Drel ((D.lift * mixChan p r α w₁ ls₁ ρ * D.liftᴴ).submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x))
      (haarCE (D.P x) (D.R x) (D.Mu x)
        ((D.lift * mixChan p r α w₁ ls₁ ρ * D.liftᴴ).submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x))) ≤ t := by
  set η : ∀ x, Matrix (PReg n q (D.P x) (D.R x) × D.Mu x) (PReg n q (D.P x) (D.R x) × D.Mu x) ℂ :=
    fun x => D.J x * ρ * (D.J x)ᴴ with hη
  have hηpsd : ∀ x, (η x).PosSemidef := fun x => hρ.1.mul_mul_conjTranspose_same _
  have hsub : ∀ x, (D.lift * mixChan p r α w₁ ls₁ ρ * D.liftᴴ).submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) =
      mixChan (D.P x) (D.R x) (D.Mu x) w₁ ls₁ (η x) := fun x => by
    have h1 : (D.lift * mixChan p r α w₁ ls₁ ρ * D.liftᴴ).submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x) =
        D.J x * mixChan p r α w₁ ls₁ ρ * (D.J x)ᴴ := by
      ext a b
      simp only [submatrix_apply, mul_apply, conjTranspose_apply, lift, of_apply]
    rw [h1]
    simp only [mixChan_eq_repMix, hη]
    exact conj_repMix (D.intertwine x) w₁ ls₁ ρ
  have hw_nn : ∀ x, 0 ≤ (η x).trace.re := fun x => (Complex.le_def.mp (hηpsd x).trace_nonneg).1
  have hw_sum : ∑ x, (η x).trace.re = 1 := by
    have h : ∑ x, (η x).trace = ρ.trace := by
      have h1 : ∀ x, (η x).trace = ((D.J x)ᴴ * D.J x * ρ).trace := fun x => by
        rw [hη]; exact Matrix.trace_mul_cycle _ _ _
      simp only [h1, ← trace_sum, ← Matrix.sum_mul, D.complete, Matrix.one_mul]
    rw [← Complex.re_sum, h, hρ.2]
  refine (Finset.sum_le_sum (g := fun x => (η x).trace.re * t) fun x _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, hw_sum, one_mul])
  rw [hsub]
  rcases (hw_nn x).eq_or_lt with h0 | hpos
  · have him : (η x).trace.im = 0 := ((Complex.le_def.mp (hηpsd x).trace_nonneg).2).symm
    have hη0 : η x = 0 := (hηpsd x).trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
    rw [← h0, zero_mul, hη0]
    simp [Rqc.Drel]
  · set wx := (η x).trace.re with hwx
    set η₀ := (wx⁻¹ : ℝ) • η x with hη₀
    have hη₀s : η₀ ∈ Rqc.stateSet (PReg n q (D.P x) (D.R x) × D.Mu x) := by
      refine ⟨(hηpsd x).smul (inv_nonneg.2 hpos.le), ?_⟩
      rw [hη₀, trace_smul, Complex.smul_re, smul_eq_mul, ← hwx, inv_mul_cancel₀ hpos.ne']
    have hharm₀ : harmProj n q (D.P x) (D.R x) (D.Mu x) * η₀ = η₀ := by
      rw [hη₀, Matrix.mul_smul, hη]
      simp only [← Matrix.mul_assoc, D.harm]
    have hD := hharm (D.d x) (D.P x) (D.R x) (D.hP x) (D.hR x) (D.Mu x) η₀ hη₀s hharm₀
    set ξ := mixChan (D.P x) (D.R x) (D.Mu x) w₁ ls₁ η₀ with hξ
    have hξpsd : ξ.PosSemidef := by
      rw [hξ, mixChan_eq_repMix]; exact posSemidef_repMix hw₁ ls₁ hη₀s.1
    have hAξ : mixChan (D.P x) (D.R x) (D.Mu x) w₁ ls₁ (η x) = wx • ξ := by
      have e : η x = wx • η₀ := by rw [hη₀, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [hξ, e, LinearMap.map_smul_of_tower]
    rw [hAξ, (isCondExp_haarCE (D.P x) (D.R x) (D.Mu x)).Drel_smul hξpsd.isHermitian hpos]
    exact mul_le_mul_of_nonneg_left hD hpos.le

end SectorDecomp

/-! ## The composition -/

/-- **Reassembly of a sector from its harmonic parts** (PDF Lemmas 9.1 and 9.2). -/
theorem harmonicReassembly : HarmonicReassembly := by
  intro n q p r hq σ₁ σ₂ _ _ w₁ ls₁ w₂ ls₂ t c hw₁ hw₂ ht hc0 hharm hc α Ω _ _ _ ρ M hρ hM hsum
  have : NeZero q := ⟨by omega⟩
  obtain ⟨D⟩ := exists_sectorDecomp (n := n) (q := q) p r α
  set σ := mixChan p r α w₁ ls₁ ρ with hσdef
  have hσ : σ.PosSemidef := by
    rw [hσdef, mixChan_eq_repMix]; exact posSemidef_repMix hw₁ ls₁ hρ.1
  have hσtr : σ.trace = ρ.trace := by rw [hσdef, mixChan_eq_repMix, trace_repMix hw₁]
  have hEσ : haarCE p r α σ = haarCE p r α ρ := repHaar_repMix_eq hw₁ ls₁ ρ
  set ρh := D.lift * σ * D.liftᴴ with hρh
  have hρhpsd : ρh.PosSemidef := hσ.mul_mul_conjTranspose_same _
  have hρhtr : ρh.trace.re ≤ 1 := by rw [hρh, D.trace_lift_conj, hσtr, hρ.2]
  have hHρh : D.harmSum n q * ρh = ρh := by
    rw [hρh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.harmSum_mul_lift]
  have hhell : ((Rqc.msqrt (Rqc.blockPinch Sigma.fst ρh) -
      Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst ρh))) ^ 2).trace.re ≤ Real.sqrt t ^ 2 := by
    rw [Real.sq_sqrt ht]
    exact (D.hell_le_sum_Drel hρhpsd).trans (D.sum_Drel_blocks_le hw₁ hharm hρ)
  refine D.sum_povm_le_of_lift (by positivity) (fun M' hM' hsum' => ?_) M hM hsum
  rw [D.lift_mixChan, ← hρh, ← hEσ, D.lift_haarCE, ← hρh]
  exact D.reassembly hw₂ hc0 hc hρhpsd hρhtr hHρh (Real.sqrt_nonneg t) hhell M' hM' hsum'

/-- A bound against POVMs bounds every effect `0 ≤ M ≤ 1` by half, for two matrices of equal trace. -/
theorem abs_effect_le_of_povm {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ}
    (htr : X.trace = Y.trace) {B : ℝ}
    (h : ∀ M : Bool → Matrix ι ι ℂ, (∀ o, (M o).PosSemidef) → ∑ o, M o = 1 →
      ∑ o, |(M o * X).trace.re - (M o * Y).trace.re| ≤ B)
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * X).trace.re - (M * Y).trace.re| ≤ B / 2 := by
  have h2 := h (fun o => bif o then M else 1 - M) (fun o => by cases o <;> assumption)
    (by rw [Fintype.sum_bool]; exact add_sub_cancel M 1)
  rw [Fintype.sum_bool] at h2
  have e : ((1 - M) * X).trace.re - ((1 - M) * Y).trace.re = -((M * X).trace.re - (M * Y).trace.re) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, trace_sub, trace_sub, Complex.sub_re,
      Complex.sub_re, htr]
    ring
  simp only [Bool.cond_true, Bool.cond_false] at h2
  rw [e, abs_neg] at h2
  linarith

/-! ## Consequences and the hypotheses -/

/-- The mixture of one edge list is its channel. -/
theorem mixChan_unit (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (l : List (Edge n))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    mixChan p p' α (fun _ : Unit => 1) (fun _ => l) X = chanList p p' α l X := by
  simp [mixChan]

theorem isMixWeight_unit : IsMixWeight (fun _ : Unit => (1 : ℝ)) :=
  ⟨fun _ => zero_le_one, by simp⟩

/-- A harmonic bound in a mixed sector from `QSecLe`. -/
theorem harmLe_of_qsecLe {a b : ℕ} {l : List (Edge n)} {t : ℝ} (h : QSecLe n q a b l t) :
    HarmLe n q (a + 1) (b + 1) (fun _ : Unit => 1) (fun _ => l) t := by
  intro α _ _ ρ hρ hh
  rw [mixChan_unit]
  refine h α ρ hρ ?_
  simpa only [harmProj] using hh

/-- A harmonic bound from the bound for the whole sector (used for the one-sided sectors). -/
theorem harmLe_of_secLe {p p' : ℕ} {l : List (Edge n)} {t : ℝ} (ht : 0 ≤ t) (h : SecLe n q p p' l t) :
    HarmLe n q p p' (fun _ : Unit => 1) (fun _ => l) t := by
  intro α _ _ ρ hρ _
  rw [mixChan_unit]
  have h1 := entropyLe_psd (h.entropyLe ht) α hρ
  rwa [Real.sq_sqrt (by linarith), mul_div_cancel₀ t two_ne_zero] at h1

/-- **The reassembly as a parallel error**: `S` brings the harmonic sectors within `t`, `T` contracts by `c`. -/
theorem parErrLe_cat_of_harm (hq : 1 ≤ q) {p r a b : ℕ} (S : Fin a → Edge n) (T : Fin b → Edge n) {t c θ : ℝ}
    (ht : 0 ≤ t) (hc0 : 0 ≤ c)
    (hharm : ∀ j a b : ℕ, a + j = p → b + j = r →
      HarmLe n q a b (fun _ : Unit => 1) (fun _ => List.ofFn S) t)
    (hc : HsContr n q p r (fun _ : Unit => 1) (fun _ => List.ofFn T) c)
    (hθ : Real.sqrt t + Real.sqrt (c * (min p r : ℕ)) / 2 ≤ θ) :
    ParErrLe (lawAvg (q := q) (cat S T)) p r θ := by
  intro α Ω _ _ _ test
  have hρ : test.ρ ∈ Rqc.stateSet (PReg n q p r × α) := ⟨test.ρ_psd, by rw [test.ρ_trace, Complex.one_re]⟩
  have h := harmonicReassembly n q p r hq Unit Unit _ _ _ _ t c isMixWeight_unit isMixWeight_unit ht hc0 hharm hc
    α Ω test.ρ test.M hρ test.M_psd test.M_sum
  simp only [mixChan_unit] at h
  have e1 : ∀ o, lawAvg (cat S T) (fun U => parProb test U o) =
      (test.M o * chanList p r α (List.ofFn T) (chanList p r α (List.ofFn S) test.ρ)).trace.re := fun o => by
    rw [lawAvg_parProb, circChan_eq_chanList, chanList_ofFn_cat]
  have e2 : ∀ o, haarLaw (fun U => parProb test U o) = (test.M o * haarCE p r α test.ρ).trace.re :=
    fun o => haarLaw_parProb p r test o
  show (1 / 2 : ℝ) * ∑ o, |lawAvg (cat S T) (fun U => parProb test U o) -
    haarLaw (fun U => parProb test U o)| ≤ θ
  simp only [e1, e2]
  linarith

/-- **Contraction of consecutive sweeps**: any `g`-sweeps, one after the other. -/
theorem hsContr_sweeps {p p' k g : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hg : 1 ≤ g) (hn : 2 ≤ n) (Ts : List (List (Edge n))) (hT : ∀ T ∈ Ts, IsGSweep g T) :
    HsContr n q p p' (fun _ : Unit => 1) (fun _ => Ts.flatten) (sweepRate g Δ ^ Ts.length) := by
  intro α _ _ X hX
  rw [mixChan_unit]
  induction Ts generalizing X with
  | nil => simp
  | cons T Ts ih =>
    have hr0 : 0 ≤ sweepRate g Δ := by unfold sweepRate; positivity
    rw [List.flatten_cons, chanList_append, List.length_cons, pow_succ, mul_assoc]
    refine (ih (fun T' hT' => hT T' (List.mem_cons_of_mem _ hT')) _ ?_).trans ?_
    · rw [haarCE_chanList, hX]
    · exact mul_le_mul_of_nonneg_left
        (hsN_chanList_le_of_haarCE_eq_zero p p' α hΔ hgap hr hpk hg hn (hT T (List.mem_cons_self ..)) hX)
        (pow_nonneg hr0 _)

end StrongKDesign

end
