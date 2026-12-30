import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.LightCones
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.OperatorFamily
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.TreeForgets
import Misc.Designs.Sharpenings.Sharp1D.Walls
import RqcLean.Channel.HSToRelativeError

/-!
# The operators `siteUnit` before random matchings

## Main results

* `tree_operator_le`: a traceless operator on the root of a tree becomes small, from `TreeDefect`;
* `chanList_layersOf_mul`: operators with disjoint backward light cones evolve independently;
* `exists_isTree_family`: on sites whose cones are disjoint trees the layers act as the gates of the trees;
* **`familyBound_layersOf`**: for matching layers, one small factor for every site of `B` that is not bad.

## Method

`SqLe c A` says `A Aᴴ ≤ c`. This bound is kept by the gate twirls, and it is multiplicative (`SqLe.mul`, `SqLe.map`). It follows
from a bound on the expectation values in all states (`sqLe_of_states`). For a tree that bound is Pinsker's inequality for
the state of the root.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign Ops

namespace Ops

/-! ## Bounds on `A Aᴴ` -/

section SqLe

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `A Aᴴ ≤ c`. -/
def SqLe (c : ℝ) (A : Matrix ι ι ℂ) : Prop := (c • (1 : Matrix ι ι ℂ) - A * Aᴴ).PosSemidef

theorem sqLe_one : SqLe 1 (1 : Matrix ι ι ℂ) := by
  have e : (1 : ℝ) • (1 : Matrix ι ι ℂ) - 1 * (1 : Matrix ι ι ℂ)ᴴ = 0 := by
    rw [conjTranspose_one, Matrix.mul_one, one_smul, sub_self]
  unfold SqLe
  rw [e]
  exact Matrix.PosSemidef.zero

theorem SqLe.mul {a b : ℝ} {A B : Matrix ι ι ℂ} (hb : 0 ≤ b) (hA : SqLe a A) (hB : SqLe b B) : SqLe (a * b) (A * B) := by
  have e : (a * b) • (1 : Matrix ι ι ℂ) - A * B * (A * B)ᴴ =
      b • (a • (1 : Matrix ι ι ℂ) - A * Aᴴ) + A * (b • (1 : Matrix ι ι ℂ) - B * Bᴴ) * Aᴴ := by
    have e1 : A * B * (A * B)ᴴ = A * (B * Bᴴ) * Aᴴ := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have e2 : A * (b • (1 : Matrix ι ι ℂ) - B * Bᴴ) * Aᴴ = b • (A * Aᴴ) - A * (B * Bᴴ) * Aᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [e1, e2]
    module
  unfold SqLe
  rw [e]
  exact (Matrix.PosSemidef.smul hA hb).add (Matrix.PosSemidef.mul_mul_conjTranspose_same hB A)

theorem SqLe.smul {c : ℝ} {A : Matrix ι ι ℂ} (r : ℝ) (hA : SqLe c A) : SqLe (r ^ 2 * c) (r • A) := by
  have e : (r ^ 2 * c) • (1 : Matrix ι ι ℂ) - (r • A) * (r • A)ᴴ = (r ^ 2) • (c • (1 : Matrix ι ι ℂ) - A * Aᴴ) := by
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul]
    module
  unfold SqLe
  rw [e]
  exact Matrix.PosSemidef.smul hA (sq_nonneg r)

theorem SqLe.sub {A B : Matrix ι ι ℂ} (hA : SqLe 1 A) (hB : SqLe 1 B) : SqLe 4 (A - B) := by
  have e : (4 : ℝ) • (1 : Matrix ι ι ℂ) - (A - B) * (A - B)ᴴ = (2 : ℝ) • ((1 : ℝ) • (1 : Matrix ι ι ℂ) - A * Aᴴ) +
      (2 : ℝ) • ((1 : ℝ) • (1 : Matrix ι ι ℂ) - B * Bᴴ) + (A + B) * (A + B)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_add]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add]
    module
  unfold SqLe
  rw [e]
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  exact ((Matrix.PosSemidef.smul hA h2).add (Matrix.PosSemidef.smul hB h2)).add
    (posSemidef_self_mul_conjTranspose _)

/-- A conditional expectation keeps the bound. -/
theorem SqLe.map {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F) {c : ℝ} {A : Matrix ι ι ℂ}
    (hA : SqLe c A) : SqLe c (F A) := by
  have e1 : F ((A - F A) * (A - F A)ᴴ) = F (A * Aᴴ) - F A * F Aᴴ := by
    rw [conjTranspose_sub, ← hF.map_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, map_sub, hF.mul_right, hF.mul_left, hF.idem, sub_self, sub_zero]
  have e2 : F (c • (1 : Matrix ι ι ℂ) - A * Aᴴ) = c • (1 : Matrix ι ι ℂ) - F (A * Aᴴ) := by
    rw [map_sub, LinearMap.map_smul_of_tower, hF.map_one]
  have e : c • (1 : Matrix ι ι ℂ) - F A * (F A)ᴴ =
      F (c • (1 : Matrix ι ι ℂ) - A * Aᴴ) + F ((A - F A) * (A - F A)ᴴ) := by
    rw [e1, e2, hF.map_conjTranspose]
    abel
  unfold SqLe
  rw [e]
  exact (hF.posSemidef _ hA).add (hF.posSemidef _ (posSemidef_self_mul_conjTranspose _))

/-- Partial isometries. -/
theorem sqLe_of_isometry {u : Matrix ι ι ℂ} (h : u * uᴴ * u = u) : SqLe 1 u := by
  have hP : u * uᴴ * (u * uᴴ) = u * uᴴ := by rw [← Matrix.mul_assoc, h]
  have e : (1 : ℝ) • (1 : Matrix ι ι ℂ) - u * uᴴ = (1 - u * uᴴ) * (1 - u * uᴴ)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose, one_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP, sub_self, sub_zero]
  unfold SqLe
  rw [e]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq ι] in
theorem isometry_conjTranspose {u : Matrix ι ι ℂ} (h : u * uᴴ * u = u) : uᴴ * uᴴᴴ * uᴴ = uᴴ := by
  have h1 := congrArg conjTranspose h
  rwa [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc] at h1

/-! ## Operator bounds from expectation values -/

/-- `-a ≤ H ≤ a` gives `H² ≤ a²`. -/
theorem sq_le_of_abs_le {a : ℝ} {H : Matrix ι ι ℂ} (h1 : (a • (1 : Matrix ι ι ℂ) - H).PosSemidef)
    (h2 : (a • (1 : Matrix ι ι ℂ) + H).PosSemidef) : ((a ^ 2) • (1 : Matrix ι ι ℂ) - H * H).PosSemidef := by
  obtain ⟨G, hG, hGG, hc⟩ := Rqc.exists_hermitian_sqrt h1
  have hcomm : Commute (a • (1 : Matrix ι ι ℂ) - H) (a • (1 : Matrix ι ι ℂ) + H) := by
    show (a • (1 : Matrix ι ι ℂ) - H) * (a • (1 : Matrix ι ι ℂ) + H) =
      (a • (1 : Matrix ι ι ℂ) + H) * (a • (1 : Matrix ι ι ℂ) - H)
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    module
  have e : (a ^ 2) • (1 : Matrix ι ι ℂ) - H * H = Gᴴ * (a • (1 : Matrix ι ι ℂ) + H) * G := by
    rw [hG, (hc _ hcomm).eq, Matrix.mul_assoc, hGG]
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  rw [e]
  exact h2.conjTranspose_mul_mul_same G

/-- A bound on the expectation values in all positive definite states holds for positive semidefinite matrices. -/
theorem re_trace_mul_le_of_states [Nonempty ι] {L : Matrix ι ι ℂ} {s : ℝ}
    (h : ∀ ρ : Matrix ι ι ℂ, ρ.PosDef → ρ.trace.re = 1 → (L * ρ).trace.re ≤ s) {Z : Matrix ι ι ℂ} (hZ : Z.PosSemidef) :
    (L * Z).trace.re ≤ s * Z.trace.re := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hτ : 0 ≤ Z.trace.re := (Complex.nonneg_iff.1 hZ.trace_nonneg).1
  have key : ∀ δ : ℝ, 0 < δ → (L * Z).trace.re + δ * L.trace.re ≤ s * (Z.trace.re + δ * Fintype.card ι) := by
    intro δ hδ
    have hpd : (Z + δ • (1 : Matrix ι ι ℂ)).PosDef := Matrix.PosDef.posSemidef_add hZ (Matrix.PosDef.one.smul hδ)
    obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = Z.trace.re + δ * Fintype.card ι := ⟨_, rfl⟩
    have ht : (Z + δ • (1 : Matrix ι ι ℂ)).trace.re = T := by
      rw [trace_add, trace_smul, trace_one, Complex.add_re, Complex.smul_re, Complex.natCast_re, smul_eq_mul, hTd]
    have hT : 0 < T := by
      rw [hTd]
      exact add_pos_of_nonneg_of_pos hτ (mul_pos hδ hN)
    have h1 := h (T⁻¹ • (Z + δ • (1 : Matrix ι ι ℂ))) (hpd.smul (inv_pos.2 hT))
      (by rw [trace_smul, Complex.smul_re, ht, smul_eq_mul, inv_mul_cancel₀ hT.ne'])
    have e1 : (L * (T⁻¹ • (Z + δ • (1 : Matrix ι ι ℂ)))).trace.re =
        T⁻¹ * ((L * Z).trace.re + δ * L.trace.re) := by
      rw [Matrix.mul_smul, trace_smul, Complex.smul_re, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add,
        trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hT.le
    rw [mul_inv_cancel_left₀ hT.ne', mul_comm T s] at h2
    rw [← hTd]
    exact h2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  rw [← hNd] at key hN
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = L.trace.re := ⟨_, rfl⟩
  rw [← hk] at key
  have hM : 0 < |s| * N + |k| + 1 := by positivity
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = ε / (|s| * N + |k| + 1) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδd]
    exact div_pos hε hM
  have a1 : s * (δ * N) ≤ |s| * (δ * N) := mul_le_mul_of_nonneg_right (le_abs_self s) (mul_pos hδ hN).le
  have a2 : δ * (-k) ≤ δ * |k| := mul_le_mul_of_nonneg_left (neg_le_abs k) hδ.le
  have a3 : δ * (|s| * N + |k| + 1) = ε := by
    rw [hδd]
    exact div_mul_cancel₀ ε hM.ne'
  have a4 := key δ hδ
  have a5 : s * (Z.trace.re + δ * N) = s * Z.trace.re + s * (δ * N) := by ring
  have a6 : δ * (|s| * N + |k| + 1) = |s| * (δ * N) + δ * |k| + δ := by ring
  have a7 : δ * (-k) = -(δ * k) := by ring
  rw [a5] at a4
  rw [a6] at a3
  rw [a7] at a2
  linarith only [a1, a2, a3, a4, hδ]

theorem posSemidef_sub_of_states [Nonempty ι] {L : Matrix ι ι ℂ} {s : ℝ}
    (h : ∀ ρ : Matrix ι ι ℂ, ρ.PosDef → ρ.trace.re = 1 → (L * ρ).trace.re ≤ s) :
    ((2 * s) • (1 : Matrix ι ι ℂ) - (L + Lᴴ)).PosSemidef := by
  refine relSandwich_posSemidef_of_trace ?_ fun Z hZ => ?_
  · rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, star_trivial, conjTranspose_add,
      conjTranspose_conjTranspose, add_comm Lᴴ L]
  · have hc : (Z * Lᴴ).trace.re = (L * Z).trace.re := by
      have e : Z * Lᴴ = (L * Z)ᴴ := by rw [conjTranspose_mul, hZ.1.eq]
      rw [e, trace_conjTranspose]
      exact Complex.conj_re _
    have h1 := re_trace_mul_le_of_states h hZ
    have e1 : (Z * ((2 * s) • (1 : Matrix ι ι ℂ) - (L + Lᴴ))).trace.re =
        2 * s * Z.trace.re - ((L * Z).trace.re + (L * Z).trace.re) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_add, trace_sub, trace_smul, trace_add,
        Complex.sub_re, Complex.smul_re, Complex.add_re, hc, trace_mul_comm Z L, smul_eq_mul]
    rw [e1]
    linarith only [h1]

theorem sq_add_conjTranspose_le [Nonempty ι] {L : Matrix ι ι ℂ} {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ ρ : Matrix ι ι ℂ, ρ.PosDef → ρ.trace.re = 1 → (L * ρ).trace.re ^ 2 ≤ y) :
    ((4 * y) • (1 : Matrix ι ι ℂ) - (L + Lᴴ) * (L + Lᴴ)).PosSemidef := by
  have h1 : ((2 * Real.sqrt y) • (1 : Matrix ι ι ℂ) - (L + Lᴴ)).PosSemidef :=
    posSemidef_sub_of_states fun ρ hρ hρ1 => (abs_le.1 (Real.abs_le_sqrt (h ρ hρ hρ1))).2
  have h2 : ((2 * Real.sqrt y) • (1 : Matrix ι ι ℂ) - (-L + (-L)ᴴ)).PosSemidef :=
    posSemidef_sub_of_states fun ρ hρ hρ1 => by
      have h3 := (abs_le.1 (Real.abs_le_sqrt (h ρ hρ hρ1))).1
      rw [Matrix.neg_mul, trace_neg, Complex.neg_re]
      linarith only [h3]
  have e2 : (2 * Real.sqrt y) • (1 : Matrix ι ι ℂ) - (-L + (-L)ᴴ) = (2 * Real.sqrt y) • (1 : Matrix ι ι ℂ) + (L + Lᴴ) := by
    rw [conjTranspose_neg]
    abel
  rw [e2] at h2
  have h4 := sq_le_of_abs_le h1 h2
  have e3 : (2 * Real.sqrt y) ^ 2 = 4 * y := by
    rw [mul_pow, Real.sq_sqrt hy]
    norm_num
  rwa [e3] at h4

/-- **Operator bounds from expectation values.** -/
theorem sqLe_of_states [Nonempty ι] {K : Matrix ι ι ℂ} {y : ℝ} (hy : 0 ≤ y)
    (h1 : ∀ ρ : Matrix ι ι ℂ, ρ.PosDef → ρ.trace.re = 1 → (K * ρ).trace.re ^ 2 ≤ y)
    (h2 : ∀ ρ : Matrix ι ι ℂ, ρ.PosDef → ρ.trace.re = 1 → ((Complex.I • K) * ρ).trace.re ^ 2 ≤ y) :
    (((4 * y) • (1 : Matrix ι ι ℂ) - K * Kᴴ).PosSemidef) ∧ ((4 * y) • (1 : Matrix ι ι ℂ) - Kᴴ * K).PosSemidef := by
  have g1 := sq_add_conjTranspose_le hy h1
  have g2 := sq_add_conjTranspose_le hy h2
  have e0 : Complex.I • K + (Complex.I • K)ᴴ = Complex.I • (K - Kᴴ) := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, smul_sub, sub_eq_add_neg]
  have e1 : (Complex.I • K + (Complex.I • K)ᴴ) * (Complex.I • K + (Complex.I • K)ᴴ) = -((K - Kᴴ) * (K - Kᴴ)) := by
    rw [e0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  rw [e1] at g2
  have g3 := Matrix.PosSemidef.smul (g1.add g2) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  constructor
  · have e : (4 * y) • (1 : Matrix ι ι ℂ) - K * Kᴴ =
        (1 / 2 : ℝ) • (((4 * y) • (1 : Matrix ι ι ℂ) - (K + Kᴴ) * (K + Kᴴ)) +
          ((4 * y) • (1 : Matrix ι ι ℂ) - -((K - Kᴴ) * (K - Kᴴ)))) + Kᴴ * K := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add]
      module
    rw [e]
    exact g3.add (posSemidef_conjTranspose_mul_self K)
  · have e : (4 * y) • (1 : Matrix ι ι ℂ) - Kᴴ * K =
        (1 / 2 : ℝ) • (((4 * y) • (1 : Matrix ι ι ℂ) - (K + Kᴴ) * (K + Kᴴ)) +
          ((4 * y) • (1 : Matrix ι ι ℂ) - -((K - Kᴴ) * (K - Kᴴ)))) + K * Kᴴ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add]
      module
    rw [e]
    exact g3.add (posSemidef_self_mul_conjTranspose K)

/-- **Two states with the same expectation values up to Pinsker's inequality.** -/
theorem sq_re_trace_sub_le {E ρ σ : Matrix ι ι ℂ} (hE : (1 - E * Eᴴ).PosSemidef) (hρ : ρ.PosDef) (hρ1 : ρ.trace.re = 1)
    (hσ : σ.PosDef) (hσ1 : σ.trace.re = 1) :
    ((E * ρ).trace.re - (E * σ).trace.re) ^ 2 ≤ 2 * Rqc.Drel ρ σ := by
  obtain ⟨M, hMd⟩ : ∃ M : Matrix ι ι ℂ, M = (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix ι ι ℂ) + E + Eᴴ) := ⟨_, rfl⟩
  have hM : M.PosSemidef := by
    have e : (2 : ℝ) • (1 : Matrix ι ι ℂ) + E + Eᴴ = (1 + E) * (1 + E)ᴴ + (1 - E * Eᴴ) := by
      rw [conjTranspose_add, conjTranspose_one]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      module
    rw [hMd, e]
    exact Matrix.PosSemidef.smul ((posSemidef_self_mul_conjTranspose _).add hE) (by norm_num)
  have hM1 : (1 - M).PosSemidef := by
    have e : 1 - (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix ι ι ℂ) + E + Eᴴ) =
        (1 / 4 : ℝ) • ((1 - E) * (1 - E)ᴴ + (1 - E * Eᴴ)) := by
      rw [conjTranspose_sub, conjTranspose_one]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      module
    rw [hMd, e]
    exact Matrix.PosSemidef.smul ((posSemidef_self_mul_conjTranspose _).add hE) (by norm_num)
  have hMt : ∀ τ : Matrix ι ι ℂ, τ.PosDef → (M * τ).trace.re = 1 / 2 * τ.trace.re + 1 / 2 * (E * τ).trace.re := by
    intro τ hτ
    have hc : (Eᴴ * τ).trace.re = (E * τ).trace.re := by
      have e : Eᴴ * τ = (τ * E)ᴴ := by rw [conjTranspose_mul, hτ.posSemidef.1.eq]
      rw [e, trace_conjTranspose, trace_mul_comm E τ]
      exact Complex.conj_re _
    rw [hMd, Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_add,
      trace_add, trace_smul, Complex.smul_re, Complex.add_re, Complex.add_re, Complex.smul_re, hc, smul_eq_mul,
      smul_eq_mul]
    ring
  have hs : ρ ∈ Rqc.stateSet ι := ⟨hρ.posSemidef, hρ1⟩
  have h := Rqc.two_mul_sq_re_trace_sub_le_Drel hs hσ hσ1 hM hM1
  rw [hMt ρ hρ, hMt σ hσ, hρ1, hσ1] at h
  have e : 2 * (1 / 2 * 1 + 1 / 2 * (E * ρ).trace.re - (1 / 2 * 1 + 1 / 2 * (E * σ).trace.re)) ^ 2 =
      1 / 2 * ((E * ρ).trace.re - (E * σ).trace.re) ^ 2 := by ring
  rw [e] at h
  linarith only [h]

end SqLe

end Ops

variable {n q t : ℕ}

/-! ## The operators of a tree -/

namespace Ops

theorem SqLe.chanList {c : ℝ} (l : List (Edge n)) {A : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ}
    (hA : SqLe c A) : SqLe c (StrongKDesign.chanList t 0 Unit l A) := by
  induction l generalizing A with
  | nil => exact hA
  | cons e l ih => exact ih (hA.map (isCondExp_gateCE t 0 Unit e))

theorem depol_eq_zero_of_mem (hq : 1 ≤ q) {V : Finset (Fin n)} {i : Fin n} (hi : i ∈ V)
    {E : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ} (h0 : depol {i} E = 0) : depol V E = 0 := by
  have h := depol_depol hq V {i} E
  rw [h0, map_zero, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hi)] at h
  exact h.symm

theorem tree_expectation_le (hq : 1 ≤ q) {s : ℕ} {x : ℝ} (hx : TreeDefect q t s x) {i : Fin n} {ℓ : List (Edge n)}
    {S : Finset (Fin n)} (hT : IsTree s i ℓ S) {E : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ}
    (hE : (1 - E * Eᴴ).PosSemidef) (h0 : depol {i} E = 0) (h1 : depol (Finset.univ.erase i) E = E)
    {ρ : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ} (hρ : ρ.PosDef) (hρ1 : ρ.trace.re = 1) :
    (chanList t 0 Unit ℓ.reverse E * ρ).trace.re ^ 2 ≤ 2 * x := by
  obtain ⟨V, hV⟩ : ∃ V : Finset (Fin n), V = Finset.univ.erase i := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = chanList t 0 Unit ℓ ρ := ⟨_, rfl⟩
  have hiV : i ∉ V := by
    rw [hV]
    exact Finset.notMem_erase i _
  have hSV : S.erase i ⊆ V := by
    rw [hV]
    exact Finset.erase_subset_erase i (Finset.subset_univ S)
  have hD := hx n i ℓ S hT V hiV hSV Unit ρ hρ hρ1
  rw [← hσd] at hD
  have hσ : σ.PosDef := by
    rw [hσd]
    exact posDef_chanList t 0 Unit ℓ hρ
  have hσ1 : σ.trace.re = 1 := by rw [hσd, trace_chanList, hρ1]
  have hF := isCondExp_depol (n := n) (t := t) (α := Unit) hq V
  have hG := isCondExp_depol (n := n) (t := t) (α := Unit) hq (insert i V)
  have hP := sq_re_trace_sub_le hE (hF.posDef hσ) (by rw [hF.trace, hσ1]) (hG.posDef hσ) (by rw [hG.trace, hσ1])
  have e1 : (E * depol V σ).trace = (chanList t 0 Unit ℓ.reverse E * ρ).trace := by
    rw [← hF.trace_mul, hV, h1, trace_chanList_reverse_mul, hσd]
  have e2 : (E * depol (insert i V) σ).trace = 0 := by
    rw [← hG.trace_mul, depol_eq_zero_of_mem hq (Finset.mem_insert_self i V) h0, Matrix.zero_mul, trace_zero]
  rw [e1, e2, Complex.zero_re, sub_zero] at hP
  linarith only [hP, hD]

end Ops

/-- **A traceless operator on the root of a tree becomes small.** -/
theorem tree_operator_le (hq : 1 ≤ q) {s : ℕ} {x : ℝ} (hx : TreeDefect q t s x) {i : Fin n} {ℓ : List (Edge n)}
    {S : Finset (Fin n)} (hT : IsTree s i ℓ S) {E : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ}
    (hE : (1 - E * Eᴴ).PosSemidef) (h0 : depol {i} E = 0) (h1 : depol (Finset.univ.erase i) E = E) :
    ((8 * x) • (1 : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) -
        chanList t 0 Unit ℓ.reverse E * (chanList t 0 Unit ℓ.reverse E)ᴴ).PosSemidef ∧
      ((8 * x) • (1 : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) -
        (chanList t 0 Unit ℓ.reverse E)ᴴ * chanList t 0 Unit ℓ.reverse E).PosSemidef := by
  have : Nonempty (PReg n q t 0 × Unit) := ⟨((fun _ _ => ⟨0, by omega⟩, fun j => j.elim0), ())⟩
  have hN : (0 : ℝ) < Fintype.card (PReg n q t 0 × Unit) := Nat.cast_pos.2 Fintype.card_pos
  have a1 : ∀ ρ : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ, ρ.PosDef → ρ.trace.re = 1 →
      (chanList t 0 Unit ℓ.reverse E * ρ).trace.re ^ 2 ≤ 2 * x := fun ρ hρ hρ1 =>
    tree_expectation_le hq hx hT hE h0 h1 hρ hρ1
  have hx0 : 0 ≤ 2 * x := by
    have h2 := a1 ((Fintype.card (PReg n q t 0 × Unit) : ℝ)⁻¹ • (1 : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ))
      (Matrix.PosDef.one.smul (inv_pos.2 hN))
      (by rw [trace_smul, trace_one, Complex.smul_re, Complex.natCast_re, smul_eq_mul, inv_mul_cancel₀ hN.ne'])
    exact (sq_nonneg _).trans h2
  have hE' : (1 - (Complex.I • E) * (Complex.I • E)ᴴ).PosSemidef := by
    have e : (Complex.I • E) * (Complex.I • E)ᴴ = E * Eᴴ := by
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_neg,
        Complex.I_mul_I, neg_neg, one_smul]
    rw [e]
    exact hE
  have a2 : ∀ ρ : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ, ρ.PosDef → ρ.trace.re = 1 →
      ((Complex.I • chanList t 0 Unit ℓ.reverse E) * ρ).trace.re ^ 2 ≤ 2 * x := fun ρ hρ hρ1 => by
    have h2 := tree_expectation_le hq hx hT hE' (by rw [map_smul, h0, smul_zero]) (by rw [map_smul, h1]) hρ hρ1
    rwa [map_smul] at h2
  have h3 := sqLe_of_states hx0 a1 a2
  have e : 4 * (2 * x) = 8 * x := by ring
  rwa [e] at h3

/-! ## Matching layers and disjoint cones -/

namespace Ops

/-- A site is in a pair of the matching, or it is idle. -/
theorem site_cases (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (∃ k : Fin (n / 2), i = ptA σ k) ∨ (∃ k : Fin (n / 2), i = ptB σ k) ∨ mateSite σ i = i := by
  obtain ⟨p, hp⟩ : ∃ p, p = σ.symm i := ⟨_, rfl⟩
  have hi : i = σ p := by
    rw [hp]
    exact (Equiv.apply_symm_apply σ i).symm
  have hlt := p.isLt
  rcases Nat.mod_two_eq_zero_or_one p.val with h | h
  · by_cases h1 : p.val + 1 < n
    · left
      have hk : p.val / 2 < n / 2 := by omega
      have h2 : p = ⟨2 * (p.val / 2), by omega⟩ := Fin.ext (by
        show p.val = 2 * (p.val / 2)
        omega)
      exact ⟨⟨p.val / 2, hk⟩, hi.trans (congrArg (fun y => σ y) h2)⟩
    · right
      right
      have hp' : σ⁻¹ i = p := hp.symm
      rw [mateSite_of_inv_eq hp', ite_eq_left h, dite_eq_right h1]
  · right
    left
    have hk : p.val / 2 < n / 2 := by omega
    have h2 : p = ⟨2 * (p.val / 2) + 1, by omega⟩ := Fin.ext (by
      show p.val = 2 * (p.val / 2) + 1
      omega)
    exact ⟨⟨p.val / 2, hk⟩, hi.trans (congrArg (fun y => σ y) h2)⟩

theorem mateSite_invol (σ : Equiv.Perm (Fin n)) (i : Fin n) : mateSite σ (mateSite σ i) = i := by
  rcases site_cases σ i with ⟨k, h⟩ | ⟨k, h⟩ | h
  · rw [h, mateSite_ptA, mateSite_ptB]
  · rw [h, mateSite_ptB, mateSite_ptA]
  · rw [h, h]

theorem edge_mate {σ : Equiv.Perm (Fin n)} {e : Edge n} (he : e ∈ matchLayer σ) :
    mateSite σ e.1.1 = e.1.2 ∧ mateSite σ e.1.2 = e.1.1 := by
  obtain ⟨k, h1, h2⟩ : ∃ k : Fin (n / 2), e.1.1 = ptA σ k ∧ e.1.2 = ptB σ k := by
    unfold matchLayer at he
    obtain ⟨k, _, hk⟩ := List.mem_map.1 he
    exact ⟨k, congrArg (fun f : Edge n => f.1.1) hk.symm, congrArg (fun f : Edge n => f.1.2) hk.symm⟩
  rw [h1, h2]
  exact ⟨mateSite_ptA σ k, mateSite_ptB σ k⟩

/-- The sites `D` and their partners. -/
def withMates (σ : Equiv.Perm (Fin n)) (D : Finset (Fin n)) : Finset (Fin n) := D ∪ D.image (mateSite σ)

theorem mem_withMates_of_mem {σ : Equiv.Perm (Fin n)} {D : Finset (Fin n)} {i : Fin n} (h : i ∈ D) : i ∈ withMates σ D :=
  Finset.mem_union_left _ h

theorem mate_mem_withMates_of_mem {σ : Equiv.Perm (Fin n)} {D : Finset (Fin n)} {i : Fin n} (h : i ∈ D) :
    mateSite σ i ∈ withMates σ D := Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

theorem mem_withMates {σ : Equiv.Perm (Fin n)} {D : Finset (Fin n)} {j : Fin n} (h : j ∈ withMates σ D) :
    ∃ i ∈ D, j = i ∨ j = mateSite σ i := by
  rcases Finset.mem_union.1 h with h | h
  · exact ⟨j, h, Or.inl rfl⟩
  · obtain ⟨i, hi, hj⟩ := Finset.mem_image.1 h
    exact ⟨i, hi, Or.inr hj.symm⟩

theorem mate_mem_withMates {σ : Equiv.Perm (Fin n)} {D : Finset (Fin n)} {j : Fin n} (h : j ∈ withMates σ D) :
    mateSite σ j ∈ withMates σ D := by
  obtain ⟨i, hi, hj | hj⟩ := mem_withMates h
  · rw [hj]
    exact mate_mem_withMates_of_mem hi
  · rw [hj, mateSite_invol]
    exact mem_withMates_of_mem hi

/-- Every gate of `l` has both sites in `W` or none. -/
def Closed (W : Finset (Fin n)) (l : List (Edge n)) : Prop :=
  ∀ e ∈ l, (e.1.1 ∈ W ∧ e.1.2 ∈ W) ∨ (e.1.1 ∉ W ∧ e.1.2 ∉ W)

theorem closed_withMates (σ : Equiv.Perm (Fin n)) (D : Finset (Fin n)) :
    Closed (withMates σ D) (matchLayer σ).reverse := by
  intro e he
  obtain ⟨h1, h2⟩ := edge_mate (List.mem_reverse.1 he)
  by_cases h : e.1.1 ∈ withMates σ D
  · refine Or.inl ⟨h, ?_⟩
    rw [← h1]
    exact mate_mem_withMates h
  · refine Or.inr ⟨h, fun h' => h ?_⟩
    rw [← h2]
    exact mate_mem_withMates h'

local notation "MatU" => Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ

/-- A gate off the support does not change the operator. -/
theorem gateCE_of_support (hq : 1 ≤ q) {W : Finset (Fin n)} {X : MatU} (hX : depol Wᶜ X = X) {e : Edge n}
    (h1 : e.1.1 ∉ W) (h2 : e.1.2 ∉ W) : gateCE t 0 Unit e X = X := by
  have h := gateCE_depol_of_mem hq (Finset.mem_compl.2 h1) (Finset.mem_compl.2 h2) X
  rwa [hX] at h

theorem support_mono (hq : 1 ≤ q) {D W : Finset (Fin n)} (h : D ⊆ W) {X : MatU} (hX : depol Dᶜ X = X) :
    depol Wᶜ X = X := by
  have h1 := depol_depol hq Wᶜ Dᶜ X
  rwa [Finset.union_eq_right.2 (Finset.compl_subset_compl.2 h), hX] at h1

theorem support_gateCE (hq : 1 ≤ q) {W : Finset (Fin n)} {X : MatU} (hX : depol Wᶜ X = X) {e : Edge n}
    (h : (e.1.1 ∈ W ∧ e.1.2 ∈ W) ∨ (e.1.1 ∉ W ∧ e.1.2 ∉ W)) : depol Wᶜ (gateCE t 0 Unit e X) = gateCE t 0 Unit e X := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [depol_gateCE_of_disjoint (fun h' => Finset.mem_compl.1 h' h1) (fun h' => Finset.mem_compl.1 h' h2), hX]
  · rw [gateCE_of_support hq hX h1 h2, hX]

theorem support_chanList (hq : 1 ≤ q) {W : Finset (Fin n)} (l : List (Edge n)) (hl : Closed W l) {X : MatU}
    (hX : depol Wᶜ X = X) : depol Wᶜ (chanList t 0 Unit l X) = chanList t 0 Unit l X := by
  induction l generalizing X with
  | nil => exact hX
  | cons e l ih =>
    exact ih (fun f hf => hl f (List.mem_cons_of_mem e hf)) (support_gateCE hq hX (hl e (List.mem_cons_self ..)))

theorem chanList_mul_of_closed (hq : 1 ≤ q) {W W' : Finset (Fin n)} (hW : Disjoint W W') (l : List (Edge n))
    (hl : Closed W l) (hl' : Closed W' l) {X X' : MatU} (hX : depol Wᶜ X = X) (hX' : depol W'ᶜ X' = X') :
    chanList t 0 Unit l (X * X') = chanList t 0 Unit l X * chanList t 0 Unit l X' := by
  induction l generalizing X X' with
  | nil => rfl
  | cons e l ih =>
    have hF := isCondExp_gateCE (q := q) t 0 Unit e
    have he := hl e (List.mem_cons_self ..)
    have he' := hl' e (List.mem_cons_self ..)
    have h1 : gateCE t 0 Unit e (X * X') = gateCE t 0 Unit e X * gateCE t 0 Unit e X' := by
      rcases he with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · have h2 : gateCE t 0 Unit e X' = X' :=
          gateCE_of_support hq hX' (Finset.disjoint_left.1 hW a1) (Finset.disjoint_left.1 hW a2)
        have h3 := hF.mul_right X X'
        rw [h2] at h3 ⊢
        exact h3
      · have h2 : gateCE t 0 Unit e X = X := gateCE_of_support hq hX a1 a2
        have h3 := hF.mul_left X X'
        rw [h2] at h3 ⊢
        exact h3
    rw [chanList_cons, chanList_cons, chanList_cons, h1]
    exact ih (fun f hf => hl f (List.mem_cons_of_mem e hf)) (fun f hf => hl' f (List.mem_cons_of_mem e hf))
      (support_gateCE hq hX he) (support_gateCE hq hX' he')

theorem mem_cone_self (Λ : List (Equiv.Perm (Fin n))) (i : Fin n) : i ∈ cone Λ i := by
  induction Λ with
  | nil => exact Finset.mem_singleton_self i
  | cons σ Λ ih => exact Finset.mem_union_left _ ih

theorem biUnion_cone_nil (D : Finset (Fin n)) : D.biUnion (cone []) = D := by
  ext j
  constructor
  · intro h
    obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.1 h
    have h1 : j = i := Finset.mem_singleton.1 (show j ∈ ({i} : Finset (Fin n)) from hj)
    rwa [h1]
  · exact fun h => Finset.mem_biUnion.2 ⟨j, h, mem_cone_self [] j⟩

theorem biUnion_cone_cons (σ : Equiv.Perm (Fin n)) (Λ : List (Equiv.Perm (Fin n))) (D : Finset (Fin n)) :
    D.biUnion (cone (σ :: Λ)) = (withMates σ D).biUnion (cone Λ) := by
  ext j
  constructor
  · intro h
    obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.1 h
    rcases Finset.mem_union.1 (show j ∈ cone Λ i ∪ cone Λ (mateSite σ i) from hj) with h1 | h1
    · exact Finset.mem_biUnion.2 ⟨i, mem_withMates_of_mem hi, h1⟩
    · exact Finset.mem_biUnion.2 ⟨mateSite σ i, mate_mem_withMates_of_mem hi, h1⟩
  · intro h
    obtain ⟨k, hk, hj⟩ := Finset.mem_biUnion.1 h
    obtain ⟨i, hi, h1 | h1⟩ := mem_withMates hk
    · rw [h1] at hj
      exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_union_left _ hj⟩
    · rw [h1] at hj
      exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_union_right _ hj⟩

theorem layersOf_nil_reverse : (layersOf ([] : List (Equiv.Perm (Fin n)))).reverse = [] := rfl

theorem layersOf_cons_reverse (σ : Equiv.Perm (Fin n)) (Λ : List (Equiv.Perm (Fin n))) :
    (layersOf (σ :: Λ)).reverse = (matchLayer σ).reverse ++ (layersOf Λ).reverse := by
  have h : layersOf (σ :: Λ) = layersOf Λ ++ matchLayer σ := by
    have h1 : (([σ] : List (Equiv.Perm (Fin n))).map matchLayer).flatten = matchLayer σ := by simp
    unfold layersOf
    rw [List.reverse_cons, List.map_append, List.flatten_append, h1]
  rw [h, List.reverse_append]

end Ops

/-- An operator on the sites `D`, moved through the layers, is supported on the cones of `D`. -/
theorem depol_chanList_layersOf (hq : 1 ≤ q) (Λ : List (Equiv.Perm (Fin n))) (D : Finset (Fin n))
    {E : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ} (hE : depol Dᶜ E = E) :
    depol (D.biUnion (cone Λ))ᶜ (chanList t 0 Unit (layersOf Λ).reverse E) =
      chanList t 0 Unit (layersOf Λ).reverse E := by
  induction Λ generalizing D E with
  | nil =>
    rw [biUnion_cone_nil, layersOf_nil_reverse, chanList_nil]
    exact hE
  | cons σ Λ ih =>
    rw [biUnion_cone_cons, layersOf_cons_reverse, chanList_append]
    exact ih (withMates σ D) (support_chanList hq _ (closed_withMates σ D)
      (support_mono hq (fun i hi => mem_withMates_of_mem hi) hE))

/-- **Operators with disjoint cones evolve independently.** -/
theorem chanList_layersOf_mul (hq : 1 ≤ q) (Λ : List (Equiv.Perm (Fin n))) {D D' : Finset (Fin n)}
    (hD : Disjoint (D.biUnion (cone Λ)) (D'.biUnion (cone Λ)))
    {E E' : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ} (hE : depol Dᶜ E = E) (hE' : depol D'ᶜ E' = E') :
    chanList t 0 Unit (layersOf Λ).reverse (E * E') =
      chanList t 0 Unit (layersOf Λ).reverse E * chanList t 0 Unit (layersOf Λ).reverse E' := by
  induction Λ generalizing D D' E E' with
  | nil =>
    simp only [layersOf_nil_reverse, chanList_nil]
  | cons σ Λ ih =>
    rw [biUnion_cone_cons, biUnion_cone_cons] at hD
    have hW : Disjoint (withMates σ D) (withMates σ D') := Finset.disjoint_left.2 fun i hi hi' =>
      Finset.disjoint_left.1 hD (Finset.mem_biUnion.2 ⟨i, hi, mem_cone_self Λ i⟩)
        (Finset.mem_biUnion.2 ⟨i, hi', mem_cone_self Λ i⟩)
    have h1 := support_mono hq (D := D) (W := withMates σ D) (fun i hi => mem_withMates_of_mem (σ := σ) hi) hE
    have h2 := support_mono hq (D := D') (W := withMates σ D') (fun i hi => mem_withMates_of_mem (σ := σ) hi) hE'
    have c1 := closed_withMates σ D
    have c2 := closed_withMates σ D'
    rw [layersOf_cons_reverse, chanList_append, chanList_append, chanList_append,
      chanList_mul_of_closed hq hW _ c1 c2 h1 h2]
    exact ih hD (support_chanList hq _ c1 h1) (support_chanList hq _ c2 h2)

/-! ## The order of blocks of gates on disjoint sites -/

namespace Ops

section Blocks

variable {β : Type*}

theorem flatten_map_nil' (L : List β) : (L.map fun _ => ([] : List (Edge n))).flatten = [] := by
  induction L with
  | nil => rfl
  | cons a L ih => exact ih

theorem flatten_map_single (L : List β) (e : β → Edge n) : (L.map fun i => [e i]).flatten = L.map e := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg (fun l => e a :: l) ih

theorem reverse_flatten_map (L : List β) (f : β → List (Edge n)) :
    (L.map f).flatten.reverse = (L.reverse.map fun i => (f i).reverse).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have h1 : (([a] : List β).map fun i => (f i).reverse).flatten = (f a).reverse := by simp
    rw [List.map_cons, List.flatten_cons, List.reverse_append, ih, List.reverse_cons, List.map_append,
      List.flatten_append, h1]

theorem mem_flatten_map {L : List β} {f : β → List (Edge n)} {e : Edge n} (h : e ∈ (L.map f).flatten) :
    ∃ i ∈ L, e ∈ f i := by
  obtain ⟨l, hl, he⟩ := List.mem_flatten.1 h
  obtain ⟨i, hi, hil⟩ := List.mem_map.1 hl
  exact ⟨i, hi, by rwa [hil]⟩

/-- Blocks on disjoint sites can be permuted. -/
theorem chanList_blocks_perm (b : β → List (Edge n)) {L L' : List β} (hp : L.Perm L') :
    (∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ e ∈ b i, ∀ f ∈ b j, ¬ Touches e f) → L.Nodup →
      chanList (q := q) t 0 Unit (L.map b).flatten = chanList (q := q) t 0 Unit (L'.map b).flatten := by
  induction hp with
  | nil => exact fun _ _ => rfl
  | @cons a L L' hp ih =>
    intro h hnd
    have h1 := ih (fun i hi j hj => h i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj)) (List.nodup_cons.1 hnd).2
    refine LinearMap.ext fun X => ?_
    rw [List.map_cons, List.flatten_cons, List.map_cons, List.flatten_cons, chanList_append, chanList_append, h1]
  | swap x y L =>
    intro h hnd
    have hne : y ≠ x := fun hyx => (List.nodup_cons.1 hnd).1 (by
      rw [hyx]
      exact List.mem_cons_self ..)
    have hc := chanList_append_comm (q := q) t 0 Unit (h y (List.mem_cons_self ..) x
      (List.mem_cons_of_mem y (List.mem_cons_self ..)) hne)
    have a1 : ((y :: x :: L).map b).flatten = (b y ++ b x) ++ (L.map b).flatten := by
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    have a2 : ((x :: y :: L).map b).flatten = (b x ++ b y) ++ (L.map b).flatten := by
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    refine LinearMap.ext fun X => ?_
    rw [a1, a2]
    refine (chanList_append t 0 Unit (b y ++ b x) (L.map b).flatten X).trans ?_
    refine Eq.trans ?_ (chanList_append t 0 Unit (b x ++ b y) (L.map b).flatten X).symm
    rw [hc]
  | trans hp1 hp2 ih1 ih2 =>
    intro h hnd
    exact (ih1 h hnd).trans (ih2 (fun i hi j hj => h i (hp1.mem_iff.2 hi) j (hp1.mem_iff.2 hj)) (hp1.nodup_iff.1 hnd))

/-- Two rounds of blocks on disjoint sites are one round of the joined blocks. -/
theorem chanList_blocks_zip (a b : β → List (Edge n)) (L : List β) :
    (∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ e ∈ a i, ∀ f ∈ b j, ¬ Touches e f) → L.Nodup →
      ∀ X : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ,
        chanList t 0 Unit (L.map b).flatten (chanList t 0 Unit (L.map a).flatten X) =
          chanList t 0 Unit (L.map fun i => a i ++ b i).flatten X := by
  induction L with
  | nil => exact fun _ _ _ => rfl
  | cons i L ih =>
    intro h hnd X
    have hnd' := List.nodup_cons.1 hnd
    have h1 := ih (fun j hj k hk => h j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk)) hnd'.2
    have h2 : ∀ e ∈ (L.map a).flatten, ∀ f ∈ b i, ¬ Touches e f := by
      intro e he f hf
      obtain ⟨j, hj, hej⟩ := mem_flatten_map he
      exact h j (List.mem_cons_of_mem i hj) i (List.mem_cons_self ..) (fun hji => hnd'.1 (by rwa [← hji])) e hej f hf
    have h3 : ∀ Y : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ,
        chanList t 0 Unit (b i) (chanList t 0 Unit (L.map a).flatten Y) =
          chanList t 0 Unit (L.map a).flatten (chanList t 0 Unit (b i) Y) := fun Y => by
      have h4 := LinearMap.congr_fun (chanList_append_comm (q := q) t 0 Unit h2) Y
      exact ((chanList_append t 0 Unit _ _ Y).symm.trans h4).trans (chanList_append t 0 Unit _ _ Y)
    rw [List.map_cons, List.flatten_cons, List.map_cons, List.flatten_cons, List.map_cons, List.flatten_cons,
      chanList_append, chanList_append, chanList_append, chanList_append, h3, h1]

end Blocks

end Ops

/-- **Sites whose cones are disjoint trees.** For an operator on these sites the layers act as the gates of the trees. -/
theorem exists_isTree_family (hn : Even n) {Λ : List (Equiv.Perm (Fin n))} (D : Finset (Fin n))
    (hT : ∀ i ∈ D, TreeOK Λ i) (hD : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (cone Λ i) (cone Λ j)) :
    ∃ ℓ : Fin n → List (Edge n), (∀ i ∈ D, IsTree Λ.length i (ℓ i) (cone Λ i)) ∧
      ∀ (q t : ℕ) (E : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ), 1 ≤ q → depol Dᶜ E = E →
        chanList t 0 Unit (layersOf Λ).reverse E = chanList t 0 Unit (D.toList.map ℓ).flatten.reverse E := by
  induction Λ generalizing D with
  | nil =>
    refine ⟨fun _ => [], fun i _ => IsTree.leaf i, fun q t E _ _ => ?_⟩
    simp only [flatten_map_nil', layersOf_nil_reverse, List.reverse_nil]
  | cons σ Λ ih =>
    have hT1 : ∀ i ∈ D, TreeOK Λ i ∧ TreeOK Λ (mateSite σ i) ∧ Disjoint (cone Λ i) (cone Λ (mateSite σ i)) := hT
    have hD1 : ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
        Disjoint (cone Λ i ∪ cone Λ (mateSite σ i)) (cone Λ j ∪ cone Λ (mateSite σ j)) := hD
    have hWT : ∀ j ∈ withMates σ D, TreeOK Λ j := by
      intro j hj
      obtain ⟨i, hi, h | h⟩ := mem_withMates hj
      · rw [h]
        exact (hT1 i hi).1
      · rw [h]
        exact (hT1 i hi).2.1
    have hWD : ∀ a ∈ withMates σ D, ∀ b ∈ withMates σ D, a ≠ b → Disjoint (cone Λ a) (cone Λ b) := by
      intro a ha b hb hab
      obtain ⟨i, hi, h1⟩ := mem_withMates ha
      obtain ⟨j, hj, h2⟩ := mem_withMates hb
      by_cases hij : i = j
      · subst hij
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hab
          · rw [h1, h2]
            exact (hT1 i hi).2.2
        · rcases h2 with h2 | h2
          · rw [h1, h2]
            exact (hT1 i hi).2.2.symm
          · exact absurd (h1.trans h2.symm) hab
      · have s1 : cone Λ a ⊆ cone Λ i ∪ cone Λ (mateSite σ i) := by
          rcases h1 with h1 | h1
          · rw [h1]
            exact Finset.subset_union_left
          · rw [h1]
            exact Finset.subset_union_right
        have s2 : cone Λ b ⊆ cone Λ j ∪ cone Λ (mateSite σ j) := by
          rcases h2 with h2 | h2
          · rw [h2]
            exact Finset.subset_union_left
          · rw [h2]
            exact Finset.subset_union_right
        exact Finset.disjoint_of_subset_left s1 (Finset.disjoint_of_subset_right s2 (hD1 i hi j hj hij))
    obtain ⟨ℓ', hℓ', hact⟩ := ih (withMates σ D) hWT hWD
    have hex : ∀ i, ∃ e : Edge n, e ∈ matchLayer σ ∧ (e.1 = (i, mateSite σ i) ∨ e.1 = (mateSite σ i, i)) := by
      intro i
      obtain ⟨e, he, h⟩ := exists_mem_matchLayer hn σ i
      obtain ⟨m1, m2⟩ := edge_mate he
      rcases h with h | h
      · refine ⟨e, he, Or.inl (Prod.ext h ?_)⟩
        rw [h] at m1
        exact m1.symm
      · refine ⟨e, he, Or.inr (Prod.ext ?_ h)⟩
        rw [h] at m2
        exact m2.symm
    choose e hemem hesite using hex
    have hetree : ∀ i ∈ D, IsTree (Λ.length + 1) i (ℓ' i ++ ℓ' (mateSite σ i) ++ [e i])
        (cone Λ i ∪ cone Λ (mateSite σ i)) := fun i hi =>
      IsTree.node (e i) (hesite i) (hℓ' i (mem_withMates_of_mem hi)) (hℓ' _ (mate_mem_withMates_of_mem hi)) (hT1 i hi).2.2
    refine ⟨fun i => ℓ' i ++ ℓ' (mateSite σ i) ++ [e i], hetree, fun q t E hq hE => ?_⟩
    -- the sites of `D` in the order in which their gates act
    obtain ⟨I, hI⟩ : ∃ I : List (Fin n), I = D.toList.reverse := ⟨_, rfl⟩
    have hInd : I.Nodup := by
      rw [hI]
      exact List.nodup_reverse.2 (Finset.nodup_toList D)
    have hImem : ∀ i, i ∈ I ↔ i ∈ D := fun i => by rw [hI, List.mem_reverse, Finset.mem_toList]
    -- gates of the trees of different sites do not touch
    have hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ f ∈ ℓ' i ++ ℓ' (mateSite σ i) ++ [e i],
        ∀ g ∈ ℓ' j ++ ℓ' (mateSite σ j) ++ [e j], ¬ Touches f g := fun i hi j hj hij f hf g hg =>
      not_touches_of_disjoint (hD1 i ((hImem i).1 hi) j ((hImem j).1 hj) hij)
        ((hetree i ((hImem i).1 hi)).mem_of_mem hf) ((hetree j ((hImem j).1 hj)).mem_of_mem hg)
    have hA : ∀ i, e i ∈ ℓ' i ++ ℓ' (mateSite σ i) ++ [e i] := fun i =>
      List.mem_append_right _ (List.mem_singleton_self _)
    have hB : ∀ i, ∀ f ∈ ℓ' i, f ∈ ℓ' i ++ ℓ' (mateSite σ i) ++ [e i] := fun i f hf =>
      List.mem_append_left _ (List.mem_append_left _ hf)
    have hC : ∀ i, ∀ f ∈ ℓ' (mateSite σ i), f ∈ ℓ' i ++ ℓ' (mateSite σ i) ++ [e i] := fun i f hf =>
      List.mem_append_left _ (List.mem_append_right _ hf)
    -- the first layer
    have hpair : (matchLayer σ).reverse.Pairwise fun f g => ¬ Touches f g := by
      rw [List.pairwise_reverse]
      exact (pairwise_matchLayer σ).imp fun h => not_touches_comm h
    have hpair' : (I.map e).Pairwise fun f g => ¬ Touches f g := by
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {i j} hi hj hij => hsep i hi j hj hij _ (hA i) _ (hA j)) hInd
    have h1 : chanList t 0 Unit (matchLayer σ).reverse E = chanList t 0 Unit (I.map e) E := by
      refine BrickWalls.chanList_eq_of_fixed hpair hpair' (fun f hf => ?_) fun f hf hf' => ?_
      · obtain ⟨i, _, hi⟩ := List.mem_map.1 hf
        rw [← hi]
        exact List.mem_reverse.2 (hemem i)
      · have hfix : ∀ i ∈ D, f.1.1 ≠ i ∧ f.1.2 ≠ i := by
          intro i hi
          have hne : f ≠ e i := fun h => hf' (by
            rw [h]
            exact List.mem_map_of_mem ((hImem i).2 hi))
          have : Std.Symm fun f g : Edge n => ¬ Touches f g := ⟨fun _ _ h => not_touches_comm h⟩
          have h2 : ¬ Touches f (e i) := hpair.forall hf (List.mem_reverse.2 (hemem i)) hne
          obtain ⟨b1, b2, b3, b4⟩ := not_touches_iff.1 h2
          rcases hesite i with h3 | h3
          · have h4 : (e i).1.1 = i := congrArg Prod.fst h3
            rw [h4] at b1 b3
            exact ⟨b1, b3⟩
          · have h4 : (e i).1.2 = i := congrArg Prod.snd h3
            rw [h4] at b2 b4
            exact ⟨b2, b4⟩
        exact gateCE_of_support hq hE (fun h => (hfix _ h).1 rfl) (fun h => (hfix _ h).2 rfl)
    -- the other layers
    obtain ⟨X, hX⟩ : ∃ X, X = chanList t 0 Unit (matchLayer σ).reverse E := ⟨_, rfl⟩
    have hXs : depol (withMates σ D)ᶜ X = X := by
      rw [hX]
      exact support_chanList hq _ (closed_withMates σ D) (support_mono hq (fun i hi => mem_withMates_of_mem hi) hE)
    have hnd2 : (I.map (mateSite σ) ++ I).Nodup := by
      refine List.nodup_append.2 ⟨List.Nodup.map (mateSite_injective hn σ) hInd, hInd, fun a ha b hb hab => ?_⟩
      obtain ⟨i, hi, hia⟩ := List.mem_map.1 ha
      have hi' := (hImem i).1 hi
      have hb' := (hImem b).1 hb
      have hib : mateSite σ i = b := hia.trans hab
      have hne : i ≠ b := fun h => mateSite_ne hn σ i (hib.trans h.symm)
      have hd := hD1 i hi' b hb' hne
      refine Finset.disjoint_left.1 hd (Finset.mem_union_right _ (mem_cone_self Λ (mateSite σ i))) ?_
      rw [hib]
      exact Finset.mem_union_left _ (mem_cone_self Λ b)
    have hperm : (I.map (mateSite σ) ++ I).Perm (withMates σ D).toList.reverse := by
      refine (List.perm_ext_iff_of_nodup hnd2 (List.nodup_reverse.2 (Finset.nodup_toList _))).2 fun a => ?_
      rw [List.mem_reverse, Finset.mem_toList, List.mem_append]
      constructor
      · rintro (h | h)
        · obtain ⟨i, hi, hia⟩ := List.mem_map.1 h
          rw [← hia]
          exact mate_mem_withMates_of_mem ((hImem i).1 hi)
        · exact mem_withMates_of_mem ((hImem a).1 h)
      · intro h
        obtain ⟨i, hi, h2 | h2⟩ := mem_withMates h
        · right
          rw [h2]
          exact (hImem i).2 hi
        · left
          rw [h2]
          exact List.mem_map_of_mem ((hImem i).2 hi)
    have hmemW : ∀ a ∈ I.map (mateSite σ) ++ I, a ∈ withMates σ D := fun a ha =>
      Finset.mem_toList.1 (List.mem_reverse.1 (hperm.mem_iff.1 ha))
    have h2 : chanList (q := q) t 0 Unit ((I.map (mateSite σ) ++ I).map fun j => (ℓ' j).reverse).flatten =
        chanList (q := q) t 0 Unit ((withMates σ D).toList.reverse.map fun j => (ℓ' j).reverse).flatten := by
      refine chanList_blocks_perm (fun j => (ℓ' j).reverse) hperm (fun a ha b hb hab f hf g hg => ?_) hnd2
      exact not_touches_of_disjoint (hWD a (hmemW a ha) b (hmemW b hb) hab)
        ((hℓ' a (hmemW a ha)).mem_of_mem (List.mem_reverse.1 hf)) ((hℓ' b (hmemW b hb)).mem_of_mem (List.mem_reverse.1 hg))
    have h3 : ((I.map (mateSite σ) ++ I).map fun j => (ℓ' j).reverse).flatten =
        (I.map fun i => (ℓ' (mateSite σ i)).reverse).flatten ++ (I.map fun i => (ℓ' i).reverse).flatten := by
      simp only [List.map_append, List.flatten_append, List.map_map, Function.comp_def]
    have h4 : ∀ Y : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ,
        chanList t 0 Unit (I.map fun i => (ℓ' i).reverse).flatten
            (chanList t 0 Unit (I.map fun i => (ℓ' (mateSite σ i)).reverse).flatten Y) =
          chanList t 0 Unit (I.map fun i => (ℓ' (mateSite σ i)).reverse ++ (ℓ' i).reverse).flatten Y :=
      chanList_blocks_zip (fun i => (ℓ' (mateSite σ i)).reverse) (fun i => (ℓ' i).reverse) I
      (fun i hi j hj hij f hf g hg => hsep i hi j hj hij f (hC i f (List.mem_reverse.1 hf)) g
        (hB j g (List.mem_reverse.1 hg))) hInd
    have h5 : ∀ Y : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ,
        chanList t 0 Unit (I.map fun i => (ℓ' (mateSite σ i)).reverse ++ (ℓ' i).reverse).flatten
            (chanList t 0 Unit (I.map fun i => [e i]).flatten Y) =
          chanList t 0 Unit (I.map fun i => [e i] ++ ((ℓ' (mateSite σ i)).reverse ++ (ℓ' i).reverse)).flatten Y :=
      chanList_blocks_zip (fun i => [e i])
      (fun i => (ℓ' (mateSite σ i)).reverse ++ (ℓ' i).reverse) I
      (fun i hi j hj hij f hf g hg => by
        rw [List.mem_singleton.1 hf]
        rcases List.mem_append.1 hg with hg | hg
        · exact hsep i hi j hj hij _ (hA i) g (hC j g (List.mem_reverse.1 hg))
        · exact hsep i hi j hj hij _ (hA i) g (hB j g (List.mem_reverse.1 hg))) hInd
    have h6 : (D.toList.map fun i => ℓ' i ++ ℓ' (mateSite σ i) ++ [e i]).flatten.reverse =
        (I.map fun i => [e i] ++ ((ℓ' (mateSite σ i)).reverse ++ (ℓ' i).reverse)).flatten := by
      rw [reverse_flatten_map, ← hI]
      refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
      show (ℓ' i ++ ℓ' (mateSite σ i) ++ [e i]).reverse = [e i] ++ ((ℓ' (mateSite σ i)).reverse ++ (ℓ' i).reverse)
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append]
    calc chanList t 0 Unit (layersOf (σ :: Λ)).reverse E = chanList t 0 Unit (layersOf Λ).reverse X := by
          rw [layersOf_cons_reverse, chanList_append, hX]
      _ = chanList t 0 Unit ((withMates σ D).toList.reverse.map fun j => (ℓ' j).reverse).flatten X := by
          rw [hact q t X hq hXs, reverse_flatten_map]
      _ = chanList t 0 Unit (I.map fun i => (ℓ' (mateSite σ i)).reverse ++ (ℓ' i).reverse).flatten X := by
          rw [← h2, h3, chanList_append, h4]
      _ = chanList t 0 Unit (D.toList.map fun i => ℓ' i ++ ℓ' (mateSite σ i) ++ [e i]).flatten.reverse E := by
          rw [h6, ← h5, flatten_map_single, ← h1, ← hX]

/-- **The gates that act on a site with a tree as cone.** The other gates do not change an operator on that site. -/
theorem exists_isTree_of_treeOK (hn : Even n) {Λ : List (Equiv.Perm (Fin n))} {i : Fin n} (h : TreeOK Λ i) :
    ∃ ℓ : List (Edge n), IsTree Λ.length i ℓ (cone Λ i) ∧
      ∀ (q t : ℕ) (E : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ), 1 ≤ q →
        depol (Finset.univ.erase i) E = E →
          chanList t 0 Unit (layersOf Λ).reverse E = chanList t 0 Unit ℓ.reverse E := by
  obtain ⟨ℓ, h1, h2⟩ := exists_isTree_family (Λ := Λ) hn {i} (fun j hj => by rwa [Finset.mem_singleton.1 hj])
    fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
  refine ⟨ℓ i, h1 i (Finset.mem_singleton_self i), fun q t E hq hE => ?_⟩
  rw [h2 q t E hq (by rwa [Finset.compl_singleton])]
  simp

/-! ## The products of matrix units -/

namespace Ops

theorem unitM_conjTranspose (v w : Fin t → Fin q) : (unitM v w)ᴴ = unitM w v := by
  ext x y
  rw [Matrix.conjTranspose_apply, unitM_apply, unitM_apply]
  by_cases h : y = v ∧ x = w
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, star_one]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2, h'.1⟩, star_zero]

theorem unitM_mul_apply (v w : Fin t → Fin q) (N : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) (x y : Fin t → Fin q) :
    (unitM v w * N) x y = if x = v then N w y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · rw [unitM_apply]
    by_cases h : x = v
    · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h, one_mul]
    · rw [ite_eq_right fun h' => h h'.1, ite_eq_right h, zero_mul]
  · intro z _ hz
    rw [unitM_apply, ite_eq_right fun h' => hz h'.2, zero_mul]
  · exact fun h => absurd (Finset.mem_univ w) h

theorem unitM_isometry (v w : Fin t → Fin q) : unitM v w * (unitM v w)ᴴ * unitM v w = unitM v w := by
  rw [unitM_conjTranspose, Matrix.mul_assoc]
  ext x y
  rw [unitM_mul_apply, unitM_mul_apply, ite_eq_left (rfl : w = w), unitM_apply, unitM_apply]
  by_cases h : x = v <;> by_cases h2 : y = w <;> simp [h, h2]

theorem unitF_isometry (B : Finset (Fin n)) (a b : Fin t → Reg n q) :
    prodOp (unitF B a b) * (prodOp (unitF B a b))ᴴ * prodOp (unitF B a b) = prodOp (unitF B a b) := by
  rw [prodOp_conjTranspose, prodOp_mul, prodOp_mul]
  refine congrArg prodOp (funext fun i => ?_)
  show unitF B a b i * (unitF B a b i)ᴴ * unitF B a b i = unitF B a b i
  by_cases hi : i ∈ B
  · have h1 : unitF B a b i = unitM (sc a i) (sc b i) := ite_eq_left hi
    rw [h1]
    exact unitM_isometry _ _
  · have h1 : unitF B a b i = 1 := ite_eq_right hi
    rw [h1, conjTranspose_one, Matrix.mul_one, Matrix.mul_one]

/-- One site: the bound `4`, for the operator and its adjoint. -/
theorem sqLe_siteF_single (hq : 1 ≤ q) (i : Fin n) (a b : Fin t → Reg n q) :
    SqLe 4 (prodOp (siteF {i} a b)) ∧ SqLe 4 (prodOp (siteF {i} a b))ᴴ := by
  obtain ⟨u, hu⟩ : ∃ u : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ, u = prodOp (unitF {i} a b) := ⟨_, rfl⟩
  have hiso : u * uᴴ * u = u := by
    rw [hu]
    exact unitF_isometry {i} a b
  have h1 : insert i (∅ : Finset (Fin n)) = {i} := by
    ext j
    simp
  have h2 : ∀ f : Finset (Fin n) → Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ,
      ∑ S ∈ ({i} : Finset (Fin n)).powerset, f S = f ∅ + f {i} := by
    intro f
    rw [← h1, Finset.sum_powerset_insert (Finset.notMem_empty i), Finset.powerset_empty, Finset.sum_singleton,
      Finset.sum_singleton]
  have e : prodOp (siteF {i} a b) = depol ({i}ᶜ ∪ ∅) u - depol ({i}ᶜ ∪ {i}) u := by
    rw [← siteComp_prodOp_unitF hq, ← hu, siteComp_eq_sum, h2, Finset.card_singleton, Finset.card_empty, pow_zero,
      pow_one, one_smul, neg_smul, one_smul, sub_eq_add_neg]
  have hF := isCondExp_depol (n := n) (t := t) (α := Unit) hq ({i}ᶜ ∪ ∅)
  have hG := isCondExp_depol (n := n) (t := t) (α := Unit) hq ({i}ᶜ ∪ {i})
  rw [e]
  constructor
  · exact ((sqLe_of_isometry hiso).map hF).sub ((sqLe_of_isometry hiso).map hG)
  · rw [conjTranspose_sub, ← hF.map_conjTranspose, ← hG.map_conjTranspose]
    have h := sqLe_of_isometry (isometry_conjTranspose hiso)
    exact (h.map hF).sub (h.map hG)

theorem siteF_insert {i : Fin n} {C : Finset (Fin n)} (hi : i ∉ C) (a b : Fin t → Reg n q) :
    prodOp (siteF (insert i C) a b) = prodOp (siteF {i} a b) * prodOp (siteF C a b) := by
  rw [prodOp_mul]
  refine congrArg prodOp (funext fun j => ?_)
  show siteF (insert i C) a b j = siteF {i} a b j * siteF C a b j
  by_cases hji : j = i
  · have h1 : siteF C a b i = 1 := ite_eq_right hi
    have h2 : siteF {i} a b i = siteF (insert i C) a b i := by
      unfold siteF
      rw [ite_eq_left (Finset.mem_singleton_self i), ite_eq_left (Finset.mem_insert_self i C)]
    rw [hji, h1, Matrix.mul_one, h2]
  · have h1 : siteF {i} a b j = 1 := ite_eq_right fun h => hji (Finset.mem_singleton.1 h)
    rw [h1, Matrix.one_mul]
    unfold siteF
    refine if_congr ?_ rfl rfl
    rw [Finset.mem_insert]
    exact or_iff_right hji

theorem siteF_empty (a b : Fin t → Reg n q) : prodOp (siteF ∅ a b) = 1 := by
  have h : siteF (∅ : Finset (Fin n)) a b = fun _ => 1 := funext fun i => ite_eq_right (Finset.notMem_empty i)
  rw [h, prodOp_one]

theorem depol_siteF (hq : 1 ≤ q) (C : Finset (Fin n)) (a b : Fin t → Reg n q) :
    depol Cᶜ (prodOp (siteF C a b)) = prodOp (siteF C a b) := by
  rw [depol_prodOp hq]
  refine congrArg prodOp (funext fun i => ?_)
  by_cases hi : i ∈ C
  · exact ite_eq_right fun h => Finset.mem_compl.1 h hi
  · have h1 : siteF C a b i = 1 := ite_eq_right hi
    rw [ite_eq_left (Finset.mem_compl.2 hi), h1, trace_one_cols, inv_mul_cancel₀ (pow_cast_ne_zero hq t), one_smul]

theorem sqLe_siteF (hq : 1 ≤ q) (C : Finset (Fin n)) (a b : Fin t → Reg n q) :
    SqLe (4 ^ C.card) (prodOp (siteF C a b)) ∧ SqLe (4 ^ C.card) (prodOp (siteF C a b))ᴴ := by
  induction C using Finset.induction_on with
  | empty =>
    rw [siteF_empty, conjTranspose_one, Finset.card_empty, pow_zero]
    exact ⟨sqLe_one, sqLe_one⟩
  | insert i C hi ih =>
    obtain ⟨h1, h2⟩ := sqLe_siteF_single hq i a b
    rw [siteF_insert hi, Finset.card_insert_of_notMem hi, conjTranspose_mul]
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      exact h1.mul (by positivity) ih.1
    · rw [pow_succ]
      exact ih.2.mul (by norm_num) h2

/-- **A site with a tree as cone gives the factor `32 x`.** -/
theorem sqLe_good_site (hq : 1 ≤ q) (hn : Even n) {x : ℝ} {Λ : List (Equiv.Perm (Fin n))}
    (hx : TreeDefect q t Λ.length x) {i : Fin n} (hT : TreeOK Λ i) (a b : Fin t → Reg n q) :
    SqLe (32 * x) (chanList t 0 Unit (layersOf Λ).reverse (prodOp (siteF {i} a b))) ∧
      SqLe (32 * x) (chanList t 0 Unit (layersOf Λ).reverse (prodOp (siteF {i} a b)))ᴴ := by
  obtain ⟨ℓ, hℓ, hact⟩ := exists_isTree_of_treeOK hn hT
  obtain ⟨F, hF⟩ : ∃ F : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ, F = prodOp (siteF {i} a b) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ, E = (1 / 2 : ℝ) • F := ⟨_, rfl⟩
  have hFE : F = (2 : ℝ) • E := by
    rw [hE, smul_smul]
    norm_num
  have h1 : depol (Finset.univ.erase i) F = F := by
    rw [hF, ← Finset.compl_singleton]
    exact depol_siteF hq {i} a b
  have h0 : depol {i} F = 0 := by
    rw [hF, ← siteComp_prodOp_unitF hq]
    exact depol_siteComp_eq_zero hq (Finset.mem_singleton_self i) _
  have hE1 : depol (Finset.univ.erase i) E = E := by rw [hE, LinearMap.map_smul_of_tower, h1]
  have hE0 : depol {i} E = 0 := by rw [hE, LinearMap.map_smul_of_tower, h0, smul_zero]
  have hEs : (1 - E * Eᴴ).PosSemidef := by
    have h2 : SqLe ((1 / 2) ^ 2 * 4) E := by
      rw [hE, hF]
      exact (sqLe_siteF_single hq i a b).1.smul (1 / 2)
    unfold SqLe at h2
    have e : ((1 / 2 : ℝ)) ^ 2 * 4 = 1 := by norm_num
    rwa [e, one_smul] at h2
  obtain ⟨g1, g2⟩ := tree_operator_le hq hx hℓ hEs hE0 hE1
  obtain ⟨K, hK⟩ : ∃ K, K = chanList t 0 Unit ℓ.reverse E := ⟨_, rfl⟩
  rw [← hK] at g1 g2
  have k1 : SqLe (8 * x) K := g1
  have k2 : SqLe (8 * x) Kᴴ := by
    unfold SqLe
    rw [conjTranspose_conjTranspose]
    exact g2
  have e1 : chanList t 0 Unit (layersOf Λ).reverse (prodOp (siteF {i} a b)) = (2 : ℝ) • K := by
    rw [← hF, hFE, LinearMap.map_smul_of_tower, hact q t E hq hE1, hK]
  have e2 : ((2 : ℝ)) ^ 2 * (8 * x) = 32 * x := by ring
  rw [e1, conjTranspose_smul, star_trivial, ← e2]
  exact ⟨k1.smul 2, k2.smul 2⟩

/-- **All sites**: `32 x` for every site that is not bad and `4` for every bad site. -/
theorem sqLe_layersOf (hq : 1 ≤ q) (hn : Even n) {x : ℝ} (hx0 : 0 ≤ x) (Λ : List (Equiv.Perm (Fin n)))
    (hx : TreeDefect q t Λ.length x) (B : Finset (Fin n)) (a b : Fin t → Reg n q) (G : Finset (Fin n)) :
    G ⊆ B \ badSites Λ B →
      SqLe ((32 * x) ^ G.card * 4 ^ (badSites Λ B).card)
          (chanList t 0 Unit (layersOf Λ).reverse (prodOp (siteF (G ∪ badSites Λ B) a b))) ∧
        SqLe ((32 * x) ^ G.card * 4 ^ (badSites Λ B).card)
          (chanList t 0 Unit (layersOf Λ).reverse (prodOp (siteF (G ∪ badSites Λ B) a b)))ᴴ := by
  have hbad : badSites Λ B ⊆ B := fun i hi => (mem_badSites.1 hi).1
  induction G using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨h1, h2⟩ := sqLe_siteF hq (badSites Λ B) a b
    rw [Finset.empty_union, Finset.card_empty, pow_zero, one_mul, ← conjTranspose_chanList]
    exact ⟨h1.chanList _, h2.chanList _⟩
  | insert i G hi ih =>
    intro hG
    have hiG := Finset.mem_sdiff.1 (hG (Finset.mem_insert_self i G))
    have hG' : G ⊆ B \ badSites Λ B := fun j hj => hG (Finset.mem_insert_of_mem hj)
    have hgood : TreeOK Λ i ∧ ∀ j ∈ B, j ≠ i → Disjoint (cone Λ i) (cone Λ j) := by
      by_contra h
      exact hiG.2 (mem_badSites.2 ⟨hiG.1, h⟩)
    have hiC : i ∉ G ∪ badSites Λ B := fun h => by
      rcases Finset.mem_union.1 h with h | h
      · exact hi h
      · exact hiG.2 h
    have hCB : G ∪ badSites Λ B ⊆ B := Finset.union_subset (fun j hj => (Finset.mem_sdiff.1 (hG' hj)).1) hbad
    have hdis : Disjoint (({i} : Finset (Fin n)).biUnion (cone Λ)) ((G ∪ badSites Λ B).biUnion (cone Λ)) := by
      refine Finset.disjoint_left.2 fun k hk hk' => ?_
      obtain ⟨i', hi', hki⟩ := Finset.mem_biUnion.1 hk
      obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.1 hk'
      rw [Finset.mem_singleton.1 hi'] at hki
      exact Finset.disjoint_left.1 (hgood.2 j (hCB hj) fun h => hiC (by rwa [← h])) hki hkj
    obtain ⟨g1, g2⟩ := sqLe_good_site hq hn hx hgood.1 a b
    obtain ⟨i1, i2⟩ := ih hG'
    have hpos : 0 ≤ (32 * x) ^ G.card * (4 : ℝ) ^ (badSites Λ B).card := by positivity
    rw [Finset.insert_union, siteF_insert hiC,
      chanList_layersOf_mul hq Λ hdis (depol_siteF hq {i} a b) (depol_siteF hq _ a b), conjTranspose_mul,
      Finset.card_insert_of_notMem hi]
    have e1 : (32 * x) ^ (G.card + 1) * (4 : ℝ) ^ (badSites Λ B).card =
        32 * x * ((32 * x) ^ G.card * 4 ^ (badSites Λ B).card) := by ring
    have e2 : 32 * x * ((32 * x) ^ G.card * (4 : ℝ) ^ (badSites Λ B).card) =
        (32 * x) ^ G.card * 4 ^ (badSites Λ B).card * (32 * x) := by ring
    rw [e1]
    refine ⟨g1.mul hpos i1, ?_⟩
    rw [e2]
    exact i2.mul (by positivity) g2

/-- A bound for every pair `(a, b)` gives a bound for the sum. -/
theorem posSemidef_sum_pairs {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι] {k : ℝ} (F : A → A → Matrix ι ι ℂ)
    (h : ∀ a b, (k • (1 : Matrix ι ι ℂ) - F a b).PosSemidef) :
    (((Fintype.card A : ℝ) * ((Fintype.card A : ℝ) * k)) • (1 : Matrix ι ι ℂ) - ∑ a, ∑ b, F a b).PosSemidef := by
  have e : ((Fintype.card A : ℝ) * ((Fintype.card A : ℝ) * k)) • (1 : Matrix ι ι ℂ) - ∑ a, ∑ b, F a b =
      ∑ a, ∑ b, (k • (1 : Matrix ι ι ℂ) - F a b) := by
    have h1 : ∀ a, ∑ b, (k • (1 : Matrix ι ι ℂ) - F a b) =
        ((Fintype.card A : ℝ) * k) • (1 : Matrix ι ι ℂ) - ∑ b, F a b := fun a => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [e]
  exact posSemidef_sum _ fun a _ => posSemidef_sum _ fun b _ => h a b

end Ops

/-- **The family for matching layers**: a factor `32 x q^(2t)` for every site of `B` that is not bad, and `4 q^(2t)` for every
bad site. -/
theorem familyBound_layersOf (hq : 1 ≤ q) (hn : Even n) {x : ℝ} (hx0 : 0 ≤ x) (Λ : List (Equiv.Perm (Fin n)))
    (hx : TreeDefect q t Λ.length x) (B : Finset (Fin n)) :
    FamilyBound q t (layersOf Λ) B ((32 * x * (q : ℝ) ^ (2 * t)) ^ (B.card - (badSites Λ B).card) *
      (4 * (q : ℝ) ^ (2 * t)) ^ (badSites Λ B).card) := by
  have hbad : badSites Λ B ⊆ B := fun i hi => (mem_badSites.1 hi).1
  obtain ⟨g, hg⟩ : ∃ g, g = B.card - (badSites Λ B).card := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (badSites Λ B).card := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = n - B.card := ⟨_, rfl⟩
  have hcard : (B \ badSites Λ B).card = g := by rw [Finset.card_sdiff_of_subset hbad, hg]
  have hV : ∀ a b : Fin t → Reg n q, SqLe ((32 * x) ^ g * 4 ^ w) (evolvedUnit (layersOf Λ) B a b) ∧
      SqLe ((32 * x) ^ g * 4 ^ w) (evolvedUnit (layersOf Λ) B a b)ᴴ := by
    intro a b
    have h := sqLe_layersOf hq hn hx0 Λ hx B a b (B \ badSites Λ B) (Finset.Subset.refl _)
    rw [Finset.sdiff_union_of_subset hbad, hcard, ← hw, ← siteUnit_kron_eq_prodOp] at h
    exact h
  have hN : (Fintype.card (Fin t → Reg n q) : ℝ) = (q : ℝ) ^ (t * n) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [← pow_mul, mul_comm n t]
  have hpow : ((q : ℝ) ^ (2 * t)) ^ g * ((q : ℝ) ^ (2 * t)) ^ w * (q : ℝ) ^ (2 * t * d) =
      (q : ℝ) ^ (t * n) * (q : ℝ) ^ (t * n) := by
    have h1 := Finset.card_le_card hbad
    have h2 : B.card ≤ n := (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
    have h3 : g + w + d = n := by omega
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    refine congrArg (fun k => (q : ℝ) ^ k) ?_
    calc 2 * t * g + 2 * t * w + 2 * t * d = 2 * t * (g + w + d) := by ring
      _ = t * n + t * n := by
          rw [h3]
          ring
  have hc : (32 * x * (q : ℝ) ^ (2 * t)) ^ g * (4 * (q : ℝ) ^ (2 * t)) ^ w * (q : ℝ) ^ (2 * t * d) =
      (Fintype.card (Fin t → Reg n q) : ℝ) * ((Fintype.card (Fin t → Reg n q) : ℝ) * ((32 * x) ^ g * 4 ^ w)) := by
    rw [hN, mul_pow (32 * x) ((q : ℝ) ^ (2 * t)) g, mul_pow 4 ((q : ℝ) ^ (2 * t)) w]
    calc (32 * x) ^ g * ((q : ℝ) ^ (2 * t)) ^ g * (4 ^ w * ((q : ℝ) ^ (2 * t)) ^ w) * (q : ℝ) ^ (2 * t * d) =
          (32 * x) ^ g * 4 ^ w * (((q : ℝ) ^ (2 * t)) ^ g * ((q : ℝ) ^ (2 * t)) ^ w * (q : ℝ) ^ (2 * t * d)) := by
            generalize (32 * x) ^ g = u1
            generalize ((q : ℝ) ^ (2 * t)) ^ g = u2
            generalize ((q : ℝ) ^ (2 * t)) ^ w = u3
            generalize (q : ℝ) ^ (2 * t * d) = u4
            generalize (4 : ℝ) ^ w = u5
            ring
      _ = (q : ℝ) ^ (t * n) * ((q : ℝ) ^ (t * n) * ((32 * x) ^ g * 4 ^ w)) := by
            rw [hpow]
            generalize (32 * x) ^ g = u1
            generalize (q : ℝ) ^ (t * n) = u2
            generalize (4 : ℝ) ^ w = u5
            ring
  unfold FamilyBound
  rw [← hg, ← hw, ← hd, hc]
  constructor
  · exact posSemidef_sum_pairs (fun a b => evolvedUnit (layersOf Λ) B a b * (evolvedUnit (layersOf Λ) B a b)ᴴ)
      fun a b => (hV a b).1
  · refine posSemidef_sum_pairs (fun a b => (evolvedUnit (layersOf Λ) B a b)ᴴ * evolvedUnit (layersOf Λ) B a b)
      fun a b => ?_
    have h := (hV a b).2
    unfold SqLe at h
    rwa [conjTranspose_conjTranspose] at h

end StrongKDesign.MatchWeak

end
