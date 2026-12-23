import StrongKDesign.SweepSharp.ColourBurn
import StrongKDesign.SweepSharp.Reassemble

/-!
# One colouring filter for the whole direct sum of harmonic sectors

After the seed, the state of a sector `(p, r)` is embedded into the direct sum of the harmonic sectors
`(p - j, r - j)`. The colouring filter is applied once to this direct sum, with the block-diagonal projections
`⊕_x P_{x,c}`, and averaged over the colourings `c`. The rejection probability of a block is weighted by the weight of
the block, so the distance moved is `√(4 p r z)` in total, `z` being the pair-marginal error of each normalized block.

## Main results

* `exists_block_proj`: the colouring projections of one block, in homogeneous form (no normalization);
* **`exists_filtered`**: a harmonic state of the direct sum is within `√(4 p r z)` of a harmonic state whose diagonal
  blocks have Bell weights at most `max 4 z⁻¹ · α^|A|` times their weight;
* `sum_abs_povm_le_of_effClose`, `effClose_map`: the elementary facts on effects used afterwards.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour

variable {n q : ℕ}

/-! ## Effects -/

section Effects

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive trace-preserving map does not increase the effect distance. -/
theorem effClose_map {Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hpos : ∀ X, X.PosSemidef → (Λ X).PosSemidef)
    (htr : ∀ X, (Λ X).trace = X.trace) {X Y : Matrix ι ι ℂ} {β : ℝ} (h : EffClose X Y β) :
    EffClose (Λ X) (Λ Y) β := by
  intro M hM hM1
  have h1 : (1 - Rqc.dualOf Λ M).PosSemidef := by
    have e : 1 - Rqc.dualOf Λ M = Rqc.dualOf Λ (1 - M) := by
      refine Matrix.ext_iff_trace_mul_right.2 fun Z => ?_
      rw [Rqc.trace_dualOf_mul, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, Rqc.trace_dualOf_mul,
        Matrix.one_mul, Matrix.one_mul, htr]
    rw [e]
    exact Rqc.posSemidef_dualOf hpos hM1
  have := h _ (Rqc.posSemidef_dualOf hpos hM) h1
  rwa [Rqc.trace_dualOf_mul, Rqc.trace_dualOf_mul] at this

/-- Two matrices of equal trace within effect distance `β` are within `2β` against every POVM. -/
theorem sum_abs_povm_le_of_effClose {X Y : Matrix ι ι ℂ} {β : ℝ} (h : EffClose X Y β)
    (htr : X.trace.re = Y.trace.re) {Ω : Type*} [Fintype Ω] (M : Ω → Matrix ι ι ℂ) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) :
    ∑ o, |(M o * X).trace.re - (M o * Y).trace.re| ≤ 2 * β := by
  classical
  set f : Ω → ℝ := fun o => (M o * X).trace.re - (M o * Y).trace.re with hf
  have h0 : ∑ o, f o = 0 := by
    simp only [hf, Finset.sum_sub_distrib, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hsum, Matrix.one_mul]
    rw [htr, sub_self]
  set S := Finset.univ.filter fun o => 0 ≤ f o with hS
  set N := ∑ o ∈ S, M o with hN
  have hNpsd : N.PosSemidef := Matrix.posSemidef_sum _ fun o _ => hM o
  have hN1 : (1 - N).PosSemidef := by
    have e : 1 - N = ∑ o ∈ Finset.univ.filter (fun o => ¬ 0 ≤ f o), M o := by
      rw [← hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ f o), ← hS, ← hN,
        add_sub_cancel_left]
    rw [e]
    exact Matrix.posSemidef_sum _ fun o _ => hM o
  have hNf : (N * X).trace.re - (N * Y).trace.re = ∑ o ∈ S, f o := by
    simp only [hN, hf, Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_sub_distrib]
  have h1 := h N hNpsd hN1
  rw [hNf] at h1
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ f o) f
  have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ f o) (fun o => |f o|)
  have h4 : ∑ o ∈ S, |f o| = ∑ o ∈ S, f o :=
    Finset.sum_congr rfl fun o ho => abs_of_nonneg (Finset.mem_filter.1 ho).2
  have h5 : ∑ o ∈ Finset.univ.filter (fun o => ¬ 0 ≤ f o), |f o| =
      -∑ o ∈ Finset.univ.filter (fun o => ¬ 0 ≤ f o), f o := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun o ho => abs_of_neg (not_le.1 (Finset.mem_filter.1 ho).2)
  rw [← hS] at h2 h3
  have h6 := (le_abs_self _).trans h1
  change ∑ o, |f o| ≤ 2 * β
  linarith

end Effects

/-! ## One block -/

/-- The pair marginals of the block `X`, weighted by its trace (no condition in a one-sided sector). -/
def MargH (n q : ℕ) (z : ℝ) : (p p' : ℕ) → (α : Type) → [Fintype α] → [DecidableEq α] →
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ → Prop
  | a + 1, b + 1, α, _, _, X => ∀ (i : Fin (a + 1)) (j : Fin (b + 1))
      (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ), M.PosSemidef → (1 - M).PosSemidef →
        (pairLift α i j M * X).trace.re ≤ ((M * tauPair n q).trace.re + z) * X.trace.re
  | 0, _, _, _, _, _ => True
  | _ + 1, 0, _, _, _, _ => True

/-- The Bell weights of `X` are at most `B A` (no condition in a one-sided sector). -/
def CapH (n q : ℕ) (B : Finset (Fin n) → ℝ) : (p p' : ℕ) → (α : Type) → [Fintype α] → [DecidableEq α] →
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ → Prop
  | a + 1, b + 1, α, _, _, X => ∀ (A : Finset (Fin n)) (i : Fin (a + 1)) (j : Fin (b + 1)),
      (latPair α A i j * X).trace.re ≤ B A
  | 0, _, _, _, _, _ => True
  | _ + 1, 0, _, _, _, _ => True

/-- **The colouring projections of one block**, one for each colouring `c` of the sites with `d` colours. -/
theorem exists_block_proj (hq : 2 ≤ q) (hn : 1 ≤ n) {d p r : ℕ} (hd : 1 ≤ d) (hp : p ≤ d) (hr : r ≤ d)
    {z : ℝ} (hz : 0 ≤ z) {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ} (hX : X.PosSemidef) (hm : MargH n q z p r α X) :
    ∃ P : (Fin n → Fin d) → Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ,
      (∀ c, IsProj (P c)) ∧ (∀ c, harmProj n q p r α * P c = P c) ∧
      (Fintype.card (Fin n → Fin d) : ℝ)⁻¹ * ∑ c, ((1 - P c) * X).trace.re ≤
        ((p : ℝ) * r) * (2 * z + 2 * colourAlpha q d ^ n) * X.trace.re ∧
      CapH n q (fun A => 2 * colourAlpha q d ^ A.card * X.trace.re) p r α
        ((Fintype.card (Fin n → Fin d) : ℝ)⁻¹ • ∑ c, P c * X * P c) := by
  have hq1 : 1 ≤ q := by omega
  have hα0 := colourAlpha_pos hq1 hd
  have ht0 : 0 ≤ X.trace.re := (Complex.le_def.mp hX.trace_nonneg).1
  have hone : (∀ c : Fin n → Fin d, IsProj (1 : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ)) :=
    fun _ => isProj_one
  have hmass1 : (Fintype.card (Fin n → Fin d) : ℝ)⁻¹ * ∑ _c : Fin n → Fin d,
      ((1 - (1 : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ)) * X).trace.re ≤
        ((p : ℝ) * r) * (2 * z + 2 * colourAlpha q d ^ n) * X.trace.re := by
    simp only [sub_self, Matrix.zero_mul, trace_zero, Complex.zero_re, Finset.sum_const_zero, mul_zero]
    have := pow_nonneg hα0.le n
    positivity
  match p, r, X, hX, hm, hp, hr, ht0, hone, hmass1 with
  | 0, _, X, _, _, _, _, _, hone, hmass1 =>
    exact ⟨fun _ => 1, hone, fun _ => by simp [harmProj], hmass1, trivial⟩
  | _ + 1, 0, X, _, _, _, _, _, hone, hmass1 =>
    exact ⟨fun _ => 1, hone, fun _ => by simp [harmProj], hmass1, trivial⟩
  | a + 1, b + 1, X, hX, hm, hp, hr, ht0, _, _ =>
    rcases ht0.eq_or_lt with h0 | hpos
    · have him : X.trace.im = 0 := ((Complex.le_def.mp hX.trace_nonneg).2).symm
      have hX0 : X = 0 := hX.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
      subst hX0
      refine ⟨fun _ => 0, fun _ => isProj_zero, fun _ => Matrix.mul_zero _, ?_, fun A i j => ?_⟩
      · simp
      · simp
    · set t := X.trace.re with ht
      set ρ := (t⁻¹ : ℝ) • X with hρdef
      have hρ : ρ ∈ Rqc.stateSet (PReg n q (a + 1) (b + 1) × α) := by
        refine ⟨hX.smul (inv_nonneg.2 hpos.le), ?_⟩
        rw [hρdef, trace_smul, Complex.smul_re, smul_eq_mul, ← ht, inv_mul_cancel₀ hpos.ne']
      have hXρ : X = t • ρ := by rw [hρdef, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hmρ : PairMarg ρ z := by
        intro i j M hM hM1
        have h := hm i j M hM hM1
        rw [hρdef, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_le_iff₀ hpos,
          mul_comm t]
        exact h
      choose P hP hkill hmass hcap using fun c : Fin n → Fin d =>
        exists_colour_proj hq hn hp hr hρ hmρ c
      have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
      set N : ℝ := (Fintype.card (Fin n → Fin d) : ℝ) with hN
      have hNd : N = (d : ℝ) ^ n := by rw [hN, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      have hN0 : 0 < N := by rw [hNd]; exact pow_pos (by exact_mod_cast (by omega : 0 < d)) n
      have havg : ∀ (A : Finset (Fin n)) (i : Fin (a + 1)) (j : Fin (b + 1)),
          N⁻¹ * ∑ c : Fin n → Fin d, (((q : ℝ) ^ 2)⁻¹) ^ (A ∩ colourSet c i j).card = colourAlpha q d ^ A.card := by
        intro A i j
        rw [sum_colourSet_pow hd, ← hNd, inv_mul_cancel_left₀ hN0.ne']
      have havgU : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)),
          N⁻¹ * ∑ c : Fin n → Fin d, (((q : ℝ) ^ 2)⁻¹) ^ (colourSet c i j).card = colourAlpha q d ^ n := by
        intro i j
        have h := havg Finset.univ i j
        simpa using h
      refine ⟨P, hP, fun c => ?_, ?_, fun A i j => ?_⟩
      · show (1 - pairProj (n := n) (q := q) a b α) * P c = P c
        rw [Matrix.sub_mul, Matrix.one_mul, pairProj_mul_eq_zero (hkill c), sub_zero]
      · have e1 : ∀ c, ((1 - P c) * X).trace.re = t * ((1 - P c) * ρ).trace.re := fun c => by
          conv_lhs => rw [hXρ]
          rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
        simp only [e1, ← Finset.mul_sum]
        rw [mul_left_comm, mul_comm _ t]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hmass c) (inv_nonneg.2 hN0.le)).trans
          (le_of_eq ?_)
        have e2 : N⁻¹ * ∑ c : Fin n → Fin d, ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
            (2 * z + 2 * (((q : ℝ) ^ 2)⁻¹) ^ (colourSet c i j).card) =
            ∑ _i : Fin (a + 1), ∑ _j : Fin (b + 1), (2 * z + 2 * colourAlpha q d ^ n) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← Finset.mul_sum,
            mul_add, inv_mul_cancel_left₀ hN0.ne', ← havgU i j]
          ring
        rw [e2]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      · have e : (latPair α A i j * (N⁻¹ • ∑ c, P c * X * P c)).trace.re =
            t * (N⁻¹ * ∑ c, (latPair α A i j * (P c * ρ * P c)).trace.re) := by
          have e1 : ∀ c, (latPair α A i j * (P c * X * P c)).trace.re =
              t * (latPair α A i j * (P c * ρ * P c)).trace.re := fun c => by
            conv_lhs => rw [hXρ]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
          rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, Matrix.mul_sum, trace_sum, Complex.re_sum]
          simp only [e1, ← Finset.mul_sum]
          ring
        show _ ≤ 2 * colourAlpha q d ^ A.card * t
        rw [e, mul_comm _ t]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcap c A i j)
          (inv_nonneg.2 hN0.le)).trans (le_of_eq ?_)
        rw [← Finset.mul_sum, ← havg A i j]
        ring

/-! ## The direct sum -/

section Sum

variable {p r : ℕ} (D : Levels p r)

/-- The diagonal block `x`. -/
abbrev blk (x : D.L) (X : Matrix (D.Idx n q) (D.Idx n q) ℂ) :
    Matrix (PReg n q (D.P x) (D.R x) × D.Mu x) (PReg n q (D.P x) (D.R x) × D.Mu x) ℂ :=
  X.submatrix (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x)
    (Sigma.mk (β := fun y => PReg n q (D.P y) (D.R y) × D.Mu y) x)

theorem trace_eq_sum_blk (X : Matrix (D.Idx n q) (D.Idx n q) ℂ) : X.trace.re = ∑ x, (blk D x X).trace.re := by
  rw [Matrix.trace, Fintype.sum_sigma, Complex.re_sum]
  rfl

theorem blk_blockDiagonal'_mul (M : ∀ x, Matrix (PReg n q (D.P x) (D.R x) × D.Mu x)
      (PReg n q (D.P x) (D.R x) × D.Mu x) ℂ) (X : Matrix (D.Idx n q) (D.Idx n q) ℂ) (x : D.L) :
    blk D x (blockDiagonal' M * X) = M x * blk D x X := by
  ext a b
  change (blockDiagonal' M * X) ⟨x, a⟩ ⟨x, b⟩ = ∑ t, M x a t * X ⟨x, t⟩ ⟨x, b⟩
  rw [blockDiagonal'_mul_apply]

theorem blk_mul_blockDiagonal' (M : ∀ x, Matrix (PReg n q (D.P x) (D.R x) × D.Mu x)
      (PReg n q (D.P x) (D.R x) × D.Mu x) ℂ) (X : Matrix (D.Idx n q) (D.Idx n q) ℂ) (x : D.L) :
    blk D x (X * blockDiagonal' M) = blk D x X * M x := by
  ext a b
  change (X * blockDiagonal' M) ⟨x, a⟩ ⟨x, b⟩ = ∑ t, X ⟨x, a⟩ ⟨x, t⟩ * M x t b
  rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single x]
  · simp only [blockDiagonal'_apply_eq]
  · intro z _ hz
    simp [blockDiagonal'_apply_ne _ _ _ hz]
  · simp

theorem blk_smul (c : ℝ) (X : Matrix (D.Idx n q) (D.Idx n q) ℂ) (x : D.L) : blk D x (c • X) = c • blk D x X := rfl

theorem blk_sum {Ω : Type*} (s : Finset Ω) (F : Ω → Matrix (D.Idx n q) (D.Idx n q) ℂ) (x : D.L) :
    blk D x (∑ c ∈ s, F c) = ∑ c ∈ s, blk D x (F c) := by
  ext a b
  simp only [submatrix_apply, Matrix.sum_apply]

/-- **One filter for the whole direct sum.** A harmonic state of the direct sum whose blocks have pair marginals
within `z` of the random ones is within effect distance `√(4 p r z)` of a harmonic state whose blocks have Bell weights
at most `max 4 z⁻¹ · α^|A|` times their weight. -/
theorem exists_filtered (hq : 2 ≤ q) (hn : 1 ≤ n) {d : ℕ} (hd : 1 ≤ d) (hp : p ≤ d) (hr : r ≤ d) {z : ℝ}
    (hz : 0 < z) (hz1 : 8 * ((p : ℝ) * r) * z ≤ 1) {X : Matrix (D.Idx n q) (D.Idx n q) ℂ} (hX : X.PosSemidef)
    (htr : X.trace.re = 1) (hH : D.harmSum n q * X = X)
    (hm : ∀ x, MargH n q z (D.P x) (D.R x) (D.Mu x) (blk D x X)) :
    ∃ X' : Matrix (D.Idx n q) (D.Idx n q) ℂ, X'.PosSemidef ∧ X'.trace.re = 1 ∧ D.harmSum n q * X' = X' ∧
      EffClose X X' (Real.sqrt (4 * ((p : ℝ) * r) * z)) ∧
      ∀ x, CapH n q (fun A => max 4 z⁻¹ * colourAlpha q d ^ A.card * (blk D x X').trace.re)
        (D.P x) (D.R x) (D.Mu x) (blk D x X') := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hα0 := colourAlpha_pos hq1 hd
  have hα1 := colourAlpha_le_one (d := d) hq1
  have hblk : ∀ x, (blk D x X).PosSemidef := fun x => hX.submatrix _
  have hb0 : ∀ x, 0 ≤ (blk D x X).trace.re := fun x => (Complex.le_def.mp (hblk x).trace_nonneg).1
  have hPd : ∀ x, D.P x ≤ d := fun x => (Nat.le.intro (D.hP x)).trans hp
  have hRd : ∀ x, D.R x ≤ d := fun x => (Nat.le.intro (D.hR x)).trans hr
  by_cases hcase : z < colourAlpha q d ^ n
  · -- few sites: no filter
    refine ⟨X, hX, htr, hH, fun M _ _ => by simp, fun x => ?_⟩
    have key : ∀ (P R : ℕ) (β : Type) [Fintype β] [DecidableEq β]
        (Y : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ), Y.PosSemidef →
        CapH n q (fun A => max 4 z⁻¹ * colourAlpha q d ^ A.card * Y.trace.re) P R β Y := by
      intro P R β _ _ Y hY
      match P, R, Y, hY with
      | 0, _, _, _ => exact trivial
      | _ + 1, 0, _, _ => exact trivial
      | a + 1, b + 1, Y, hY =>
        intro A i j
        have hY0 : 0 ≤ Y.trace.re := (Complex.le_def.mp hY.trace_nonneg).1
        have h1 : (latPair β A i j * Y).trace.re ≤ Y.trace.re := by
          have h := Rqc.re_trace_mul_nonneg (posSemidef_one_sub_latPair β hq1 A i j) hY
          rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h
          linarith
        have hA : A.card ≤ n := by simpa using Finset.card_le_univ A
        have h2 : z ≤ colourAlpha q d ^ A.card := hcase.le.trans (pow_le_pow_of_le_one hα0.le hα1 hA)
        have h3 : 1 ≤ z⁻¹ * colourAlpha q d ^ A.card := by
          rw [le_inv_mul_iff₀ hz, mul_one]; exact h2
        exact h1.trans (le_mul_of_one_le_left hY0 (h3.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
    exact key _ _ _ _ (hblk x)
  · push Not at hcase
    have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
    choose P hP hharm hmass hcap using fun x =>
      exists_block_proj hq hn hd (hPd x) (hRd x) hz.le (hblk x) (hm x)
    set N : ℝ := (Fintype.card (Fin n → Fin d) : ℝ) with hN
    have hNd : N = (d : ℝ) ^ n := by rw [hN, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    have hN0 : 0 < N := by rw [hNd]; exact pow_pos (by exact_mod_cast (by omega : 0 < d)) n
    set Q : (Fin n → Fin d) → Matrix (D.Idx n q) (D.Idx n q) ℂ := fun c => blockDiagonal' fun x => P x c with hQdef
    have hQ : ∀ c, IsProj (Q c) := fun c => by
      refine ⟨?_, ?_⟩
      · rw [hQdef]
        simp only [blockDiagonal'_conjTranspose]
        exact congrArg _ (funext fun x => (hP x c).1)
      · rw [hQdef]
        simp only [← blockDiagonal'_mul]
        exact congrArg _ (funext fun x => (hP x c).2)
    set s : ℝ := N⁻¹ * ∑ c, (Q c * X).trace.re with hs
    -- the mass of each block
    have hkept : ∀ x, N⁻¹ * ∑ c, (P x c * blk D x X).trace.re =
        (blk D x X).trace.re - N⁻¹ * ∑ c, ((1 - P x c) * blk D x X).trace.re := fun x => by
      have : ∀ c, ((1 - P x c) * blk D x X).trace.re = (blk D x X).trace.re - (P x c * blk D x X).trace.re :=
        fun c => by rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
      simp only [this]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, mul_sub,
        inv_mul_cancel_left₀ hN0.ne']
      ring
    have hrej : ∀ x, N⁻¹ * ∑ c, ((1 - P x c) * blk D x X).trace.re ≤
        4 * ((p : ℝ) * r) * z * (blk D x X).trace.re := fun x => by
      refine (hmass x).trans (mul_le_mul_of_nonneg_right ?_ (hb0 x))
      have h1 : (D.P x : ℝ) ≤ p := by exact_mod_cast Nat.le.intro (D.hP x)
      have h2 : (D.R x : ℝ) ≤ r := by exact_mod_cast Nat.le.intro (D.hR x)
      have h3 : (D.P x : ℝ) * D.R x ≤ p * r := mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h4 : 2 * z + 2 * colourAlpha q d ^ n ≤ 4 * z := by linarith
      refine (mul_le_mul h3 h4 (add_nonneg (by positivity) (mul_nonneg zero_le_two (pow_nonneg hα0.le _)))
        (by positivity)).trans_eq (by ring)
    have htrQ : ∀ c, (Q c * X).trace.re = ∑ x, (P x c * blk D x X).trace.re := fun c => by
      rw [trace_eq_sum_blk D]
      exact Finset.sum_congr rfl fun x _ => by rw [hQdef, blk_blockDiagonal'_mul]
    have hs_sum : s = ∑ x, N⁻¹ * ∑ c, (P x c * blk D x X).trace.re := by
      rw [hs, ← Finset.mul_sum]
      congr 1
      simp only [htrQ]
      exact Finset.sum_comm
    have h1s : 1 - s ≤ 4 * ((p : ℝ) * r) * z := by
      have e : 1 - s = ∑ x, N⁻¹ * ∑ c, ((1 - P x c) * blk D x X).trace.re := by
        rw [hs_sum, ← htr, trace_eq_sum_blk D X, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hkept x]; ring
      rw [e]
      refine (Finset.sum_le_sum fun x _ => hrej x).trans_eq ?_
      rw [← Finset.mul_sum, ← trace_eq_sum_blk D X, htr, mul_one]
    have hs2 : 1 / 2 ≤ s := by linarith
    have hs0 : 0 < s := by linarith
    set X' : Matrix (D.Idx n q) (D.Idx n q) ℂ := s⁻¹ • N⁻¹ • ∑ c, Q c * X * Q c with hX'
    have htrP : ∀ c, (Q c * X * Q c).trace = (Q c * X).trace := fun c => by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hQ c).2]
    have hpsdc : ∀ c, (Q c * X * Q c).PosSemidef := fun c => by
      have h := hX.mul_mul_conjTranspose_same (Q c)
      rwa [(hQ c).1] at h
    have hblk' : ∀ x, blk D x X' = s⁻¹ • (N⁻¹ • ∑ c, P x c * blk D x X * P x c) := fun x => by
      rw [hX', blk_smul, blk_smul, blk_sum]
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun c _ => ?_))
      rw [hQdef, blk_mul_blockDiagonal', blk_blockDiagonal'_mul]
    refine ⟨X', ((Matrix.posSemidef_sum _ fun c _ => hpsdc c).smul (inv_nonneg.2 hN0.le)).smul
      (inv_nonneg.2 hs0.le), ?_, ?_, ?_, fun x => ?_⟩
    · rw [hX', trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, trace_sum, Complex.re_sum,
        smul_eq_mul, smul_eq_mul]
      simp_rw [htrP]
      rw [← hs, inv_mul_cancel₀ hs0.ne']
    · have hHQ : ∀ c, D.harmSum n q * Q c = Q c := fun c => by
        rw [hQdef, Levels.harmSum, ← blockDiagonal'_mul]
        exact congrArg _ (funext fun x => hharm x c)
      have : D.harmSum n q * ∑ c, Q c * X * Q c = ∑ c, Q c * X * Q c := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hHQ]
      rw [hX', Matrix.mul_smul, Matrix.mul_smul, this]
    · intro M hM hM1
      have h := gentle_average hQ hX htr hM hM1 hs0 (by rw [← hN])
      rw [← hN] at h
      exact h.trans (Real.sqrt_le_sqrt h1s)
    · have hw : (1 / 2 : ℝ) * (blk D x X).trace.re ≤ N⁻¹ * ∑ c, (P x c * blk D x X).trace.re := by
        have h1 := hrej x
        have h2 : 4 * ((p : ℝ) * r) * z * (blk D x X).trace.re ≤ (1 / 2) * (blk D x X).trace.re :=
          mul_le_mul_of_nonneg_right (by linarith) (hb0 x)
        rw [hkept x]; linarith
      have htrY : (blk D x X').trace.re = s⁻¹ * (N⁻¹ * ∑ c, (P x c * blk D x X).trace.re) := by
        rw [hblk', trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, trace_sum, Complex.re_sum,
          smul_eq_mul, smul_eq_mul]
        refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun c _ => ?_))
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hP x c).2]
      have key : ∀ (P' R' : ℕ) (β : Type) [Fintype β] [DecidableEq β]
          (Y : Matrix (PReg n q P' R' × β) (PReg n q P' R' × β) ℂ) (t w : ℝ), 0 ≤ t → (1 / 2) * t ≤ w →
          CapH n q (fun A => 2 * colourAlpha q d ^ A.card * t) P' R' β Y →
          CapH n q (fun A => max 4 z⁻¹ * colourAlpha q d ^ A.card * (s⁻¹ * w)) P' R' β (s⁻¹ • Y) := by
        intro P' R' β _ _ Y t w ht hw h
        match P', R', Y, h with
        | 0, _, _, _ => exact trivial
        | _ + 1, 0, _, _ => exact trivial
        | a + 1, b + 1, Y, h =>
          intro A i j
          rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
          have hα : 0 ≤ colourAlpha q d ^ A.card := pow_nonneg hα0.le _
          have hw0 : 0 ≤ w := by linarith
          have h4 : 2 * colourAlpha q d ^ A.card * t ≤ max 4 z⁻¹ * colourAlpha q d ^ A.card * w := by
            have h5 : 4 * colourAlpha q d ^ A.card * w ≤ max 4 z⁻¹ * colourAlpha q d ^ A.card * w :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hα) hw0
            have h6 : colourAlpha q d ^ A.card * t ≤ colourAlpha q d ^ A.card * (2 * w) :=
              mul_le_mul_of_nonneg_left (by linarith) hα
            linarith
          refine (mul_le_mul_of_nonneg_left ((h A i j).trans h4) (inv_nonneg.2 hs0.le)).trans_eq (by ring)
      rw [htrY, hblk']
      exact key _ _ _ _ _ _ (hb0 x) hw (hcap x)

end Sum

end StrongKDesign

end
