import Designs.TwoCopies.ConnectedBlocks.Equilibration
import Designs.TwoCopies.ConnectedBlocks.GateMeasure
import Designs.TwoCopies.ConnectedBlocks.HaarMoment

/-!
# Assembly of the circuit theorems
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace BlockEquilibration

variable {n q : ℕ}

/-- `(C ⊗ C ⊗ 1) X (C ⊗ C ⊗ 1)†` acts on each ancilla block of `X` separately. -/
def block {R : Type} (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ)
    (r r' : R) : Op n q :=
  fun f g => X (dblEquiv.symm f, r) (dblEquiv.symm g, r')

/-- The ancilla matrix `tr_W(Q_τ X) / tr Q_τ`. -/
private def coeffMat {R : Type} (τ : Config n)
    (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ) : Matrix R R ℂ :=
  fun r r' => qCoeff τ (block X r r')

/-- The projector `Q_x` is positive semidefinite. -/
theorem Qop_posSemidef (x : Config n) : (Qop (q := q) x).PosSemidef := by
  have h : (Qop (q := q) x)ᴴ * Qop x = Qop x := by
    rw [(Qop_isHermitian x).eq, Qop_mul]
    simp
  rw [← h]
  exact posSemidef_conjTranspose_mul_self _

private theorem Qop_entry (τ : Config n) (f g : W n q) :
    Qop (q := q) τ f g = ∑ h, Qop τ h g * star (Qop (q := q) τ h f) := by
  have h : (Qop (q := q) τ)ᴴ * Qop τ = Qop τ := by
    rw [(Qop_isHermitian τ).eq, Qop_mul]
    simp
  conv_lhs => rw [← h]
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.conjTranspose_apply, mul_comm]

/-- The row vector `v ⊗ e_r`, for each `r`. -/
private def sliceMat {ι R : Type} [DecidableEq R] (v : ι → ℂ) : Matrix R (ι × R) ℂ :=
  Matrix.of fun r a => if a.2 = r then v a.1 else 0

private theorem sliceMat_conj {ι R : Type} [Fintype ι] [Fintype R] [DecidableEq R] (v : ι → ℂ)
    (Y : Matrix (ι × R) (ι × R) ℂ) (r r' : R) :
    ((sliceMat v : Matrix R (ι × R) ℂ) * Y * (sliceMat v : Matrix R (ι × R) ℂ)ᴴ) r r' =
      ∑ g, ∑ f, v g * star (v f) * Y (g, r) (f, r') := by
  simp only [sliceMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.of_apply, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul, apply_ite star,
    star_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => by ring

private theorem coeffMat_posSemidef {R : Type} [Fintype R] [DecidableEq R] (hq : 2 ≤ q)
    (τ : Config n)
    {X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ} (hX : X.PosSemidef) :
    (coeffMat τ X).PosSemidef := by
  let e : W n q × R ≃ (Basis n q × Basis n q) × R := dblEquiv.symm.prodCongr (Equiv.refl R)
  let X' : Matrix (W n q × R) (W n q × R) ℂ := X.submatrix e e
  have hX' : X'.PosSemidef := hX.submatrix e
  let A : W n q → Matrix R (W n q × R) ℂ := fun h => sliceMat (R := R) (Qop τ h)
  have hA : ∀ h r r', (A h * X' * (A h)ᴴ) r r' =
      ∑ g, ∑ f, Qop τ h g * star (Qop (q := q) τ h f) *
        X (dblEquiv.symm g, r) (dblEquiv.symm f, r') := fun h r r' => sliceMat_conj (Qop τ h) X' r r'
  have htr : ∀ r r', (Qop τ * block X r r').trace = ∑ h, (A h * X' * (A h)ᴴ) r r' := by
    intro r r'
    simp only [hA, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, block]
    calc ∑ f, ∑ g, Qop (q := q) τ f g * X (dblEquiv.symm g, r) (dblEquiv.symm f, r')
        = ∑ f, ∑ g, ∑ h, Qop τ h g * star (Qop (q := q) τ h f) *
            X (dblEquiv.symm g, r) (dblEquiv.symm f, r') :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by
            rw [Qop_entry τ f g, Finset.sum_mul]
      _ = ∑ h, ∑ g, ∑ f, Qop τ h g * star (Qop (q := q) τ h f) *
            X (dblEquiv.symm g, r) (dblEquiv.symm f, r') := by
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
          rw [Finset.sum_comm]
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hc : (0 : ℂ) ≤ ((Qop (q := q) τ).trace)⁻¹ := by
    have e2 : (Qop (q := q) τ).trace = (((q : ℝ) ^ (2 * n) * piWeight q τ : ℝ) : ℂ) := by
      rw [Qop_trace]
      push_cast
      rfl
    rw [e2, ← Complex.ofReal_inv, Complex.zero_le_real]
    exact inv_nonneg.2 (mul_pos (by positivity) (piWeight_pos hq' τ)).le
  have hT : coeffMat τ X =
      ((Qop (q := q) τ).trace)⁻¹ • ∑ h ∈ Finset.univ, A h * X' * (A h)ᴴ := by
    ext r r'
    simp only [coeffMat, qCoeff, Matrix.smul_apply, Matrix.sum_apply, htr, smul_eq_mul, div_eq_inv_mul]
  rw [hT]
  exact (posSemidef_sum _ fun h _ => hX'.mul_mul_conjTranspose_same (A h)).smul hc

/-- `∑_{σ,τ} w_{στ} Q_σ ⊗ tr_W(Q_τ X)` is positive semidefinite for `w ≥ 0` and `X ≥ 0`. -/
theorem posSemidef_measurePrepare {R : Type} [Fintype R] [DecidableEq R]
    (hq : 2 ≤ q) (w : Config n → Config n → ℝ) (hw : ∀ σ τ, 0 ≤ w σ τ)
    {X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ} (hX : X.PosSemidef) :
    (Matrix.of fun a b : (Basis n q × Basis n q) × R =>
      ∑ τ, ∑ σ, ((w σ τ : ℂ) * qCoeff τ (block X a.2 b.2)) •
        Qop (q := q) σ (dblEquiv a.1) (dblEquiv b.1)).PosSemidef := by
  have h : (Matrix.of fun a b : (Basis n q × Basis n q) × R =>
      ∑ τ, ∑ σ, ((w σ τ : ℂ) * qCoeff τ (block X a.2 b.2)) •
        Qop (q := q) σ (dblEquiv a.1) (dblEquiv b.1)) =
      ∑ τ ∈ Finset.univ, ∑ σ ∈ Finset.univ, (w σ τ : ℂ) •
        (((Qop (q := q) σ).submatrix dblEquiv dblEquiv) ⊗ₖ coeffMat τ X) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply, coeffMat, smul_eq_mul]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [h]
  refine posSemidef_sum _ fun τ _ => posSemidef_sum _ fun σ _ => ?_
  refine Matrix.PosSemidef.smul ?_ (by exact_mod_cast hw σ τ)
  exact ((Qop_posSemidef σ).submatrix _).kronecker (coeffMat_posSemidef hq τ hX)

/-- The matrix of `posSemidef_measurePrepare`. -/
def mp {R : Type} (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ)
    (w : Config n → Config n → ℝ) :
    Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ :=
  Matrix.of fun a b => ∑ τ, ∑ σ, ((w σ τ : ℂ) * qCoeff τ (block X a.2 b.2)) •
    Qop (q := q) σ (dblEquiv a.1) (dblEquiv b.1)

theorem mp_lin {R : Type}
    (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ) (c d : ℝ)
    (u v : Config n → Config n → ℝ) :
    (c : ℂ) • mp X u - (d : ℂ) • mp X v = mp X fun σ τ => c * u σ τ - d * v σ τ := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, mp, Matrix.of_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  push_cast
  ring

/-- Conjugation by `A ⊗ 1` acts on each ancilla block. -/
theorem conj_kron_one {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    (A : Matrix ι ι ℂ) (X : Matrix (ι × R) (ι × R) ℂ) (a b : ι × R) :
    ((A ⊗ₖ (1 : Matrix R R ℂ)) * X * (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ) a b =
      (A * (Matrix.of fun s s' => X (s, a.2) (s', b.2)) * Aᴴ) a.1 b.1 := by
  obtain ⟨p, r⟩ := a
  obtain ⟨p', r'⟩ := b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Finset.sum_mul,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, apply_ite star, star_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem twoCopyConj_eq {R : Type} [Fintype R] [DecidableEq R]
    (C : Matrix (Basis n q) (Basis n q) ℂ)
    (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ)
    (a b : (Basis n q × Basis n q) × R) :
    twoCopyConj C X a b =
      (dbl C * block X a.2 b.2 * (dbl C)ᴴ) (dblEquiv a.1) (dblEquiv b.1) := by
  rw [twoCopyConj, conj_kron_one]
  have hb : block X a.2 b.2 = (Matrix.of fun s s' => X (s, a.2) (s', b.2)).submatrix
      dblEquiv.symm dblEquiv.symm := rfl
  rw [hb, ← dbl_eq_reindex, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  simp

theorem circuitMoment_eq {R : Type} [Fintype R] [DecidableEq R] (hq : 2 ≤ q)
    {S : List (Gate n)} (hcov : ∀ k, ∃ e ∈ S, k = e.fst ∨ k = e.snd)
    (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ) :
    circuitMoment (q := q) S X = mp X (schedKernel (q : ℝ) S) := by
  ext a b
  simp only [circuitMoment, Matrix.of_apply, twoCopyConj_eq, circuit_moment_eq,
    schedMoment_expansion hq hcov, mp, Matrix.sum_apply, Matrix.smul_apply]

/-- The indicator-weighted kernel of the Haar moment. -/
def sectorKernel (q : ℝ) (σ τ : Config n) : ℝ :=
  if parity σ = parity τ then sectorWeight q τ else 0

theorem haarMoment_eq {R : Type} [Fintype R] [DecidableEq R] (hn : 1 ≤ n) (hq : 2 ≤ q)
    (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ) :
    haarMoment X = mp X (sectorKernel (q : ℝ)) := by
  ext a b
  simp only [haarMoment, Matrix.of_apply, twoCopyConj_eq, globalMoment_expansion hn hq, mp,
    Matrix.sum_apply, Matrix.smul_apply, sectorKernel]

theorem sectorWeight_pos {q : ℝ} (hq : 1 < q) (τ : Config n) : 0 < sectorWeight q τ :=
  div_pos (piWeight_pos hq τ)
    (Finset.sum_pos (fun y _ => piWeight_pos hq y) ⟨τ, by simp⟩)

theorem sectorKernel_nonneg {q : ℝ} (hq : 1 < q) (σ τ : Config n) :
    0 ≤ sectorKernel q σ τ := by
  unfold sectorKernel
  split_ifs
  · exact (sectorWeight_pos hq τ).le
  · exact le_rfl

private theorem haarMoment_posSemidef {R : Type} [Fintype R] [DecidableEq R] (hn : 1 ≤ n)
    (hq : 2 ≤ q) {X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ}
    (hX : X.PosSemidef) : (haarMoment X).PosSemidef := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [haarMoment_eq hn hq]
  exact posSemidef_measurePrepare hq _ (sectorKernel_nonneg hq') hX

/-- A window touches every site. -/
theorem covers_of_hasDisjointWindows (hn : 2 ≤ n) {S : List (Gate n)} {K : ℕ} (hK : 1 ≤ K)
    (h : HasDisjointWindows S K) (k : Fin n) : ∃ e ∈ S, k = e.fst ∨ k = e.snd := by
  obtain ⟨w, hw, -⟩ := h
  obtain ⟨-, -, hc⟩ := hw ⟨0, hK⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne k
  obtain ⟨p⟩ := hc.preconnected k j
  cases p with
  | nil => exact absurd rfl hj
  | cons hadj _ =>
    rw [gateGraph, SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨⟨e, he, hz⟩, -⟩ := hadj
    refine ⟨e, List.mem_of_mem_drop (List.mem_of_mem_take he), ?_⟩
    rcases Sym2.eq_iff.1 hz with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1

theorem circuitTheorem : CircuitTheorem := by
  intro n q S K hn hq hK hw hδ R _ _ X hX
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hcov := covers_of_hasDisjointWindows hn hK hw
  have hmain := mainTheorem n q S K hn hq' hK hw hδ
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = delta n q K := ⟨_, rfl⟩
  rw [← hδdef] at hmain hδ ⊢
  have hd : 0 < 1 - δ := by linarith
  rw [circuitMoment_eq hq hcov, haarMoment_eq (by omega) hq]
  have hlo : ∀ σ τ, 0 ≤ schedKernel (q : ℝ) S σ τ - (1 - δ) * sectorKernel (q : ℝ) σ τ := by
    intro σ τ
    unfold sectorKernel
    split_ifs with h
    · have := (hmain σ τ h).1
      rw [le_div_iff₀ (sectorWeight_pos hq' τ)] at this
      linarith
    · rw [sched_parity hq' S h]
      simp
  have hup : ∀ σ τ, 0 ≤ 1 / (1 - δ) * sectorKernel (q : ℝ) σ τ - schedKernel (q : ℝ) S σ τ := by
    intro σ τ
    unfold sectorKernel
    split_ifs with h
    · have := (hmain σ τ h).2
      rw [div_le_iff₀ (sectorWeight_pos hq' τ)] at this
      linarith
    · rw [sched_parity hq' S h]
      simp
  constructor
  · have e := mp_lin X 1 (1 - δ) (schedKernel (q : ℝ) S) (sectorKernel (q : ℝ))
    rw [Complex.ofReal_one, one_smul] at e
    rw [e]
    exact posSemidef_measurePrepare hq _ (fun σ τ => by simpa using hlo σ τ) hX
  · have e := mp_lin X (1 / (1 - δ)) 1 (sectorKernel (q : ℝ)) (schedKernel (q : ℝ) S)
    rw [Complex.ofReal_one, one_smul] at e
    rw [e]
    exact posSemidef_measurePrepare hq _ (fun σ τ => by simpa using hup σ τ) hX

private theorem windows_le' {S : List (Gate n)} {K : ℕ} (h : HasDisjointWindows S K) :
    K ≤ S.length := by
  obtain ⟨w, hw, hd⟩ := h
  have hlt : ∀ k, (w k).1 < S.length := fun k => lt_of_le_of_lt (hw k).1 (hw k).2.1
  let f : Fin K → Fin S.length := fun k => ⟨(w k).1, hlt k⟩
  have hf : Function.Injective f := by
    intro k l hkl
    by_contra hne
    have he : (w k).1 = (w l).1 := congrArg Fin.val hkl
    exact Finset.disjoint_left.mp (hd k l hne) (mem_Icc.2 ⟨le_rfl, (hw k).1⟩)
      (mem_Icc.2 ⟨he.ge, he.le.trans (hw l).1⟩)
  simpa using Fintype.card_le_of_injective f hf

private theorem windowNumber_mem' (S : List (Gate n)) :
    HasDisjointWindows S (windowNumber S) :=
  Nat.sSup_mem (s := {K | HasDisjointWindows S K})
    ⟨0, ⟨Fin.elim0, fun k => k.elim0, fun k => k.elim0⟩⟩
    ⟨S.length, fun _ hK => windows_le' hK⟩

private theorem theta_pos' {q : ℝ} (hq : 1 < q) : 0 < theta q := by
  unfold theta
  positivity

private theorem theta_lt_one' {q : ℝ} (hq : 1 < q) : theta q < 1 := by
  unfold theta
  rw [div_lt_one (by positivity)]
  nlinarith [sq_pos_of_pos (by linarith : 0 < q - 1)]

/-- The arithmetic of the corollary: enough windows give `1 ≤ K` and `δ ≤ ε/2`. -/
private theorem window_arith {q ε : ℝ} (hn : 2 ≤ n) (hq : 1 < q) (hε : 0 < ε) (hε1 : ε ≤ 1) {K : ℕ}
    (hK : 2 / Real.log ((q + 1) ^ 2 / (4 * q)) * (Real.log n + Real.log (1 / ε)) ≤ K) :
    1 ≤ K ∧ delta n q K ≤ ε / 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hθ0 := theta_pos' hq
  have hθ1 := theta_lt_one' hq
  have hL : Real.log ((q + 1) ^ 2 / (4 * q)) = -Real.log (theta q) := by
    rw [theta, ← Real.log_inv, inv_div]
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log ((q + 1) ^ 2 / (4 * q)) := ⟨_, rfl⟩
  rw [← hLdef] at hK hL
  have hLpos : 0 < L := by
    rw [hL]
    linarith [Real.log_neg hθ0 hθ1]
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hKL : 2 * (Real.log n + Real.log (1 / ε)) ≤ K * L := by
    have := mul_le_mul_of_nonneg_right hK hLpos.le
    have e : 2 / L * (Real.log n + Real.log (1 / ε)) * L =
        2 * (Real.log n + Real.log (1 / ε)) := by
      field_simp
    rwa [e] at this
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hKL
      simp only [Nat.cast_zero, zero_mul] at hKL
      linarith
    · exact h
  have hθK : theta q ^ K ≤ ε / (2 * n) := by
    apply (Real.log_le_log_iff (pow_pos hθ0 K) (by positivity)).mp
    rw [Real.log_pow, Real.log_div hε.ne' (by positivity), Real.log_mul (by norm_num) hnpos.ne']
    have h1 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    have hc : (K : ℝ) * Real.log (theta q) = -(K * L) := by
      rw [hL]
      ring
    rw [hc]
    rw [h1] at hKL hA
    linarith
  have hθKpos : 0 ≤ theta q ^ K := (pow_pos hθ0 K).le
  refine ⟨hK1, ?_⟩
  have h1 : delta n q K ≤ n * theta q ^ K :=
    mul_le_mul_of_nonneg_right (by linarith) hθKpos
  have h2 := mul_le_mul_of_nonneg_left hθK hnpos.le
  have e : (n : ℝ) * (ε / (2 * n)) = ε / 2 := by
    field_simp
  linarith

theorem designCorollary : DesignCorollary := by
  intro n q ε S hn hq hε hε1 hK R _ _ X hX
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hK1, hδ⟩ := window_arith hn hq' hε hε1 hK
  have hδ1 : delta n q (windowNumber S) < 1 := by linarith
  obtain ⟨h1, h2⟩ := circuitTheorem n q S _ hn hq hK1 (windowNumber_mem' S) hδ1 R X hX
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = delta n q (windowNumber S) := ⟨_, rfl⟩
  rw [← hδdef] at h1 h2 hδ hδ1
  have hd : 0 < 1 - δ := by linarith
  have hH := haarMoment_posSemidef (q := q) (n := n) (by omega) hq hX
  have widen : ∀ (r : ℝ), 0 ≤ r → (haarMoment X).PosSemidef →
      (((r : ℝ) : ℂ) • haarMoment X).PosSemidef := fun r hr h =>
    h.smul (by exact_mod_cast hr)
  have hb : 1 / (1 - δ) ≤ 1 + ε := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg hε.le (by linarith : 0 ≤ 1 / 2 - δ)]
  constructor
  · have e : circuitMoment (q := q) S X - ((1 - ε : ℝ) : ℂ) • haarMoment X =
        (circuitMoment (q := q) S X - ((1 - δ : ℝ) : ℂ) • haarMoment X) +
          ((ε - δ : ℝ) : ℂ) • haarMoment X := by
      push_cast
      module
    rw [e]
    exact h1.add (widen _ (by linarith) hH)
  · have e : ((1 + ε : ℝ) : ℂ) • haarMoment X - circuitMoment (q := q) S X =
        (((1 / (1 - δ) : ℝ) : ℂ) • haarMoment X - circuitMoment (q := q) S X) +
          ((1 + ε - 1 / (1 - δ) : ℝ) : ℂ) • haarMoment X := by
      rw [Complex.ofReal_sub]
      module
    rw [e]
    exact h2.add (widen _ (by linarith) hH)

end BlockEquilibration
