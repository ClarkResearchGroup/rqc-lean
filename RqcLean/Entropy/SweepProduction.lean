import RqcLean.Entropy.Chi2
import RqcLean.Entropy.DPI
import Mathlib.Algebra.Order.Chebyshev

/-!
# Entropy produced by a bounded-overlap sweep (Eisert notes Lemma 4.2, BKM route)

Let `F₀, …, F_{M−1}` be conditional expectations on `Matrix ι ι ℂ` (`IsCondExp`), applied in this order to a
positive definite `ρ`: `ρ₀ = ρ`, `ρ_{j+1} = F_j ρ_j` (`sweepState F ρ j`). Suppose

* **index constant `c ≥ 1`**: `X ≤ c · F_j X` for every `X ⪰ 0` and `j < M` (for a Haar twirl this is
  `posSemidef_smul_groupTwirl_sub` with `c = twirlDim`);
* **overlap `g`**: each `F_i` fails to commute (as a linear map) with at most `g` of the `F_j`, `j < M`
  (`(sweepNonComm F M i).card ≤ g`).

Then (`sum_Drel_sweep_le`, `sum_Drel_sweep_le_vnEntropy`)

  `Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 2 g² c^{g+1} · Σ_{j<M} D(ρ_j‖F_j ρ_j) = 2 g² c^{g+1} · (S(ρ_M) − S(ρ₀))`

(the last equality for a state `ρ`, by Eisert (4.6)). The constant is `sweepConst g c = 2 g² c^{g+1}`.
This constant comes from the BKM route for Eisert Lemma 4.2 and is expected to improve (Virosztek route:
16 q^{4k} g^2).

## Proof (BKM route instead of the √JS metric of Eisert (4.12)–(4.17))

Fix `i` and let `S` be the set of later updates `j > i` that do not commute with `F_i`. Let `P_m` apply the
updates `m, …, M−1` except those in `S` (`sweepComp`), and `X_m = P_m ρ_m`. Then `X_M = ρ_M`, the state
`ω = X_{i+1}` is fixed by `F_i` (all of `P_{i+1}` commutes with `F_i`), and telescoping gives
`ω − ρ_M = Σ_{j∈S} Z_j` with `Z_j = P_{j+1} ρ_j − P_{j+1} ρ_{j+1}`. With `β = F_i ρ_M`:

1. `D(ρ_M‖β) ≤ ‖ρ_M − β‖²_β` (`Drel_le_bkm`), and `ρ_M − β = (id − F_i)(ρ_M − ω)`;
2. `id − F_i` contracts the BKM norm at `β` (`bkm_map_le`: `F_i` is bimodular over its range, which contains
   every function of `β`);
3. `‖Σ_{j∈S} Z_j‖²_β ≤ |S| Σ_{j∈S} ‖Z_j‖²_β` (`bkm_sum_le`);
4. `X_{j+1} ≤ c^{e} ρ_M ≤ c^{e+1} β` with `e + 1 ≤ |S| ≤ g` (each skipped update costs a factor `c`), so
   `‖Z_j‖²_β ≤ c^g ‖Z_j‖²_{X_{j+1}}` (`bkm_le_mul_of_le`);
5. `‖Z_j‖²_{X_{j+1}} ≤ 2c · D(P_{j+1}ρ_j‖P_{j+1}ρ_{j+1}) ≤ 2c · D(ρ_j‖ρ_{j+1})` (`bkm_sub_le_Drel`, since
   `P_{j+1}ρ_j ≤ c X_{j+1}`, and data processing for the positive unital trace-preserving `P_{j+1}`).

So `D(ρ_M‖F_i ρ_M) ≤ g · Σ_{j∈S_i} 2c^{g+1} D(ρ_j‖F_j ρ_j)` (`Drel_sweep_last_le`), and each `j` lies in at
most `g` of the sets `S_i` (`sum_sum_le_mul_sum_of_card_le`).

## Main results

* `sweepConst g c = 2 g² c^{g+1}`;
* `Drel_sweep_last_le` (one `i`), `sum_Drel_sweep_le` (sum form), `sum_Drel_sweep_le_vnEntropy`
  (entropy form, `ρ` a positive definite state).
* One-sided forms: `Drel_sweep_last_le_of_later` needs only that at most `g` later updates fail to commute with
  `F_i`; `sum_Drel_sweep_le_of_overlap` and `sum_Drel_sweep_le_vnEntropy_of_overlap` need only that each `F_i`
  fails to commute with at most `g` later and at most `g` earlier updates (the proof uses nothing more). For a
  `g`-sweep of gates (each gate shares a site with at most `g` later and `g` earlier gates) this keeps the overlap
  at `g` instead of `2g`.

Helpers: `isCondExp_linearMap_id`, `IsCondExp.cfc_mem_fixed` (in `DPI`), `IsCondExp.map_mul_mul_of_fixed`,
`IsCondExp.re_trace_sub_map_sq_le` (`id − E` contracts the Hilbert–Schmidt norm), `bkm_zero_right`, `bkm_neg`,
`sqrt_bkm_sum_le`, `bkm_sum_le`, `sweep_telescope`, `sum_sum_le_mul_sum_of_card_le`.

Positive definiteness of `ρ` is assumed throughout (as in the DPI and χ² API).
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

/-! ## The constant -/

/-- **The sweep constant** `2 g² c^{g+1}` of Eisert Lemma 4.2 by the BKM route (overlap `g`, index constant `c`).
This constant comes from the BKM route for Eisert Lemma 4.2 and is expected to improve (Virosztek route:
16 q^{4k} g^2). -/
def sweepConst (g : ℕ) (c : ℝ) : ℝ := 2 * (g : ℝ) ^ 2 * c ^ (g + 1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Conditional expectations: small facts -/

section CondExpFacts

/-- The identity map is a conditional expectation. -/
theorem isCondExp_linearMap_id : IsCondExp (LinearMap.id : Mat →ₗ[ℂ] Mat) where
  idem _ := rfl
  map_one := rfl
  map_conjTranspose _ := rfl
  posSemidef _ h := h
  mul_left _ _ := rfl
  mul_right _ _ := rfl
  trace_mul _ _ := rfl

/-- A CE is bimodular over its range: `E (A Y B) = A (E Y) B` when `E A = A` and `E B = B`. -/
theorem IsCondExp.map_mul_mul_of_fixed {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {A B : Mat} (hA : E A = A)
    (hB : E B = B) (Y : Mat) : E (A * Y * B) = A * E Y * B := by
  have h1 := hE.mul_right (A * Y) B
  have h2 := hE.mul_left A Y
  rw [hB] at h1
  rw [hA] at h2
  rw [h1, h2]

/-- `id − E` contracts the Hilbert–Schmidt norm: `‖X − E X‖²_HS ≤ ‖X‖²_HS`. -/
theorem IsCondExp.re_trace_sub_map_sq_le {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (X : Mat) :
    ((X - E X)ᴴ * (X - E X)).trace.re ≤ 1 * (Xᴴ * X).trace.re := by
  have h1 : (E Xᴴ * X).trace.re = (Xᴴ * E X).trace.re := congrArg Complex.re (hE.trace_mul _ _)
  have h2 : (E Xᴴ * E X).trace.re = (Xᴴ * E X).trace.re := by
    rw [hE.trace_mul, hE.idem]
  have h3 : 0 ≤ (E Xᴴ * E X).trace.re := by
    rw [hE.map_conjTranspose]
    exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (E X)).trace_nonneg).1
  rw [conjTranspose_sub, ← hE.map_conjTranspose]
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

end CondExpFacts

/-! ## BKM norm of sums -/

section BKMSum

/-- `‖0‖²_ω = 0` -/
theorem bkm_zero_right (ω : Mat) : bkm ω (0 : Mat) = 0 := by
  simp [bkm, bkmInner]

/-- `‖−X‖²_ω = ‖X‖²_ω` -/
theorem bkm_neg {ω : Mat} (hω : ω.PosDef) (X : Mat) : bkm ω (-X) = bkm ω X := by
  have h := bkm_smul hω X (-1)
  rw [neg_one_smul] at h
  rw [h]
  norm_num

/-- Triangle inequality for finite sums: `‖Σ Z_k‖_ω ≤ Σ ‖Z_k‖_ω`. -/
theorem sqrt_bkm_sum_le {ω : Mat} (hω : ω.PosDef) {κ : Type*} (s : Finset κ) (Z : κ → Mat) :
    √(bkm ω (∑ k ∈ s, Z k)) ≤ ∑ k ∈ s, √(bkm ω (Z k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bkm_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_bkm_add_le hω _ _).trans (add_le_add le_rfl ih)

/-- `‖Σ_{k∈s} Z_k‖²_ω ≤ |s| Σ_{k∈s} ‖Z_k‖²_ω` -/
theorem bkm_sum_le {ω : Mat} (hω : ω.PosDef) {κ : Type*} (s : Finset κ) (Z : κ → Mat) :
    bkm ω (∑ k ∈ s, Z k) ≤ s.card * ∑ k ∈ s, bkm ω (Z k) := by
  have h1 := sqrt_bkm_sum_le hω s Z
  have h2 : (∑ k ∈ s, √(bkm ω (Z k))) ^ 2 ≤ s.card * ∑ k ∈ s, √(bkm ω (Z k)) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h0 : 0 ≤ √(bkm ω (∑ k ∈ s, Z k)) := Real.sqrt_nonneg _
  calc bkm ω (∑ k ∈ s, Z k) = √(bkm ω (∑ k ∈ s, Z k)) ^ 2 := (Real.sq_sqrt (bkm_nonneg hω _)).symm
    _ ≤ (∑ k ∈ s, √(bkm ω (Z k))) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ s.card * ∑ k ∈ s, √(bkm ω (Z k)) ^ 2 := h2
    _ = s.card * ∑ k ∈ s, bkm ω (Z k) := by
        rw [Finset.sum_congr rfl fun k _ => Real.sq_sqrt (bkm_nonneg hω (Z k))]

end BKMSum

/-! ## Sweeps -/

section Sweep

/-- The state after the first `j` updates of the sweep: `ρ₀ = ρ`, `ρ_{j+1} = F_j ρ_j`. -/
def sweepState (F : ℕ → Mat →ₗ[ℂ] Mat) (ρ : Mat) : ℕ → Mat
  | 0 => ρ
  | j + 1 => F j (sweepState F ρ j)

/-- `sweepComp G j n = G_{j+n−1} ∘ ⋯ ∘ G_{j+1} ∘ G_j` (apply `G_j` first). -/
def sweepComp (G : ℕ → Mat →ₗ[ℂ] Mat) : ℕ → ℕ → Mat →ₗ[ℂ] Mat
  | _, 0 => LinearMap.id
  | j, n + 1 => sweepComp G (j + 1) n ∘ₗ G j

/-- The updates `j < M` whose map does not commute with `F_i` (as linear maps). -/
def sweepNonComm (F : ℕ → Mat →ₗ[ℂ] Mat) (M i : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun j => F i ∘ₗ F j ≠ F j ∘ₗ F i) (Classical.decPred _) (Finset.range M)

omit [Fintype ι] [DecidableEq ι] in
theorem mem_sweepNonComm {F : ℕ → Mat →ₗ[ℂ] Mat} {M i j : ℕ} :
    j ∈ sweepNonComm F M i ↔ j < M ∧ F i ∘ₗ F j ≠ F j ∘ₗ F i := by
  unfold sweepNonComm
  exact (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).trans (and_congr_left' Finset.mem_range)

omit [Fintype ι] [DecidableEq ι] in
theorem comm_of_not_mem_sweepNonComm {F : ℕ → Mat →ₗ[ℂ] Mat} {M i l : ℕ} (hl : l < M)
    (h : l ∉ sweepNonComm F M i) (X : Mat) : F i (F l X) = F l (F i X) := by
  rw [mem_sweepNonComm] at h
  exact LinearMap.congr_fun (not_not.mp fun hne => h ⟨hl, hne⟩) X

/-- The states of a sweep of conditional expectations starting at `ρ ≻ 0` are positive definite and have the
trace of `ρ`. -/
theorem sweepState_posDef_trace (F : ℕ → Mat →ₗ[ℂ] Mat) {M : ℕ} (hF : ∀ j < M, IsCondExp (F j)) {ρ : Mat}
    (hρ : ρ.PosDef) (j : ℕ) (hj : j ≤ M) :
    (sweepState F ρ j).PosDef ∧ (sweepState F ρ j).trace = ρ.trace := by
  induction j with
  | zero => exact ⟨hρ, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    exact ⟨(hF j (by omega)).posDef h1, ((hF j (by omega)).trace _).trans h2⟩

/-- A composition of conditional expectations is positive, trace preserving and unital. -/
theorem sweepComp_props (G : ℕ → Mat →ₗ[ℂ] Mat) (n : ℕ) :
    ∀ j : ℕ, (∀ l, j ≤ l → l < j + n → IsCondExp (G l)) →
      (∀ X : Mat, X.PosSemidef → (sweepComp G j n X).PosSemidef) ∧
        (∀ X : Mat, (sweepComp G j n X).trace = X.trace) ∧ sweepComp G j n 1 = 1 := by
  induction n with
  | zero => intro j _; exact ⟨fun X hX => hX, fun X => rfl, rfl⟩
  | succ n ih =>
    intro j hG
    have hj : IsCondExp (G j) := hG j le_rfl (by omega)
    obtain ⟨h1, h2, h3⟩ := ih (j + 1) fun l hl1 hl2 => hG l (by omega) (by omega)
    refine ⟨fun X hX => h1 _ (hj.posSemidef X hX), fun X => (h2 _).trans (hj.trace X), ?_⟩
    show sweepComp G (j + 1) n (G j 1) = 1
    rw [hj.map_one, h3]

omit [Fintype ι] [DecidableEq ι] in
/-- A map commuting with every factor commutes with the composition. -/
theorem sweepComp_comm (G : ℕ → Mat →ₗ[ℂ] Mat) (E : Mat →ₗ[ℂ] Mat) (n : ℕ) :
    ∀ j : ℕ, (∀ l, j ≤ l → l < j + n → ∀ X, E (G l X) = G l (E X)) →
      ∀ X, E (sweepComp G j n X) = sweepComp G j n (E X) := by
  induction n with
  | zero => intro j _ X; rfl
  | succ n ih =>
    intro j hG X
    show E (sweepComp G (j + 1) n (G j X)) = sweepComp G (j + 1) n (G j (E X))
    rw [ih (j + 1) (fun l hl1 hl2 => hG l (by omega) (by omega)), hG j le_rfl (by omega)]

omit [Fintype ι] [DecidableEq ι] in
/-- Telescoping over `[a, b)`. -/
theorem sweep_telescope (f : ℕ → Mat) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (f m - f (m + 1)) = f a - f b := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h : ∑ t ∈ Finset.range (b - a), (f (a + t) - f (a + (t + 1))) = f (a + 0) - f (a + (b - a)) :=
    Finset.sum_range_sub' (fun t => f (a + t)) (b - a)
  have hb : a + (b - a) = b := by omega
  rw [add_zero, hb] at h
  exact h

/-- **Double counting.** If `S_i ⊆ [0, M)` and each `j < M` lies in at most `g` of the sets `S_i`, `i < M`, then
`Σ_{i<M} Σ_{j∈S_i} a_j ≤ g Σ_{j<M} a_j` for `a ≥ 0`. -/
theorem sum_sum_le_mul_sum_of_card_le {M g : ℕ} (S : ℕ → Finset ℕ) (a : ℕ → ℝ)
    (hS : ∀ i < M, S i ⊆ Finset.range M) (ha : ∀ j < M, 0 ≤ a j)
    (hcnt : ∀ j < M, ((Finset.range M).filter (fun i => j ∈ S i)).card ≤ g) :
    ∑ i ∈ Finset.range M, ∑ j ∈ S i, a j ≤ g * ∑ j ∈ Finset.range M, a j := by
  have h1 : ∀ i ∈ Finset.range M, ∑ j ∈ S i, a j = ∑ j ∈ Finset.range M, if j ∈ S i then a j else 0 := by
    intro i hi
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hS i (Finset.mem_range.1 hi))]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt j (Finset.mem_range.1 hj))
    (ha j (Finset.mem_range.1 hj))

/-- **Eisert Lemma 4.2, one edge (BKM route).** For conditional expectations `F₀, …, F_{M−1}` with index constant
`c ≥ 1`, `ρ ≻ 0` and `i < M` such that at most `g` later updates `j > i` fail to commute with `F_i`:
`D(ρ_M‖F_i ρ_M) ≤ g · Σ_{j∈S_i} 2c^{g+1} D(ρ_j‖F_j ρ_j)`, where `S_i` is the set of later updates `j > i` that do
not commute with `F_i`.
This constant comes from the BKM route for Eisert Lemma 4.2 and is expected to improve (Virosztek route:
16 q^{4k} g^2). -/
theorem Drel_sweep_last_le_of_later (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) {i : ℕ} (hi : i < M) (hg : ((sweepNonComm F M i).filter (i < ·)).card ≤ g) :
    Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
        2 * c ^ (g + 1) * Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hc0 : 0 < c := by linarith
  have hst := sweepState_posDef_trace F hF hρ
  obtain ⟨R, hR⟩ : ∃ R, R = sweepState F ρ := ⟨_, rfl⟩
  rw [← hR] at hst ⊢
  have hRsucc : ∀ j, R (j + 1) = F j (R j) := fun j => by rw [hR]; rfl
  obtain ⟨S, hS⟩ : ∃ S, S = (sweepNonComm F M i).filter (i < ·) := ⟨_, rfl⟩
  rw [← hS]
  have hSmem : ∀ j, j ∈ S ↔ (j < M ∧ F i ∘ₗ F j ≠ F j ∘ₗ F i) ∧ i < j := fun j => by
    rw [hS, Finset.mem_filter, mem_sweepNonComm]
  have hScard : S.card ≤ g := by
    rw [hS]
    exact hg
  have hSsub : S ⊆ Finset.Ico (i + 1) M := fun j hj => by
    obtain ⟨⟨h1, -⟩, h2⟩ := (hSmem j).1 hj
    exact Finset.mem_Ico.2 ⟨by omega, h1⟩
  -- the pruned updates `G l` (identity on `S`) and the pruned suffixes `P m`
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Mat →ₗ[ℂ] Mat, G = fun l => if l ∈ S then LinearMap.id else F l := ⟨_, rfl⟩
  have hGce : ∀ l < M, IsCondExp (G l) := fun l hl => by
    rw [hG]
    by_cases h : l ∈ S
    · simp only [h, ↓reduceIte]; exact isCondExp_linearMap_id
    · simp only [h, ↓reduceIte]; exact hF l hl
  have hGin : ∀ l ∈ S, ∀ X, G l X = X := fun l h X => by
    rw [hG]; simp only [h, ↓reduceIte, LinearMap.id_apply]
  have hGout : ∀ l ∉ S, ∀ X, G l X = F l X := fun l h X => by
    rw [hG]; simp only [h, ↓reduceIte]
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → Mat →ₗ[ℂ] Mat, P = fun m => sweepComp G m (M - m) := ⟨_, rfl⟩
  have hP : ∀ m, (∀ X : Mat, X.PosSemidef → (P m X).PosSemidef) ∧ (∀ X : Mat, (P m X).trace = X.trace) ∧
      P m 1 = 1 := fun m => by
    rw [hPdef]
    exact sweepComp_props G (M - m) m fun l hl1 hl2 => hGce l (by omega)
  have hPpd : ∀ m (X : Mat), X.PosDef → (P m X).PosDef := fun m X hX =>
    posDef_map_of_unital (P m) (hP m).1 (hP m).2.2 hX
  have hPdpi : ∀ m (X Y : Mat), X.PosDef → Y.PosDef → Drel (P m X) (P m Y) ≤ Drel X Y := fun m X Y hX hY =>
    Drel_map_le_of_unital (P m) (hP m).1 (hP m).2.1 (hP m).2.2 hX hY
  have hPstep : ∀ m < M, ∀ Y, P m Y = P (m + 1) (G m Y) := by
    intro m hm Y
    obtain ⟨k, hk⟩ : ∃ k, M - m = k + 1 := ⟨M - (m + 1), by omega⟩
    have hk' : M - (m + 1) = k := by omega
    rw [hPdef]
    show sweepComp G m (M - m) Y = sweepComp G (m + 1) (M - (m + 1)) (G m Y)
    rw [hk, hk']
    rfl
  have hPM : ∀ Y, P M Y = Y := fun Y => by
    rw [hPdef]
    show sweepComp G M (M - M) Y = Y
    rw [Nat.sub_self]
    rfl
  -- the reference state `β = F_i ρ_M`
  have hRM := hst M le_rfl
  have hFi := hF i hi
  obtain ⟨β, hβ⟩ : ∃ β, β = F i (R M) := ⟨_, rfl⟩
  rw [← hβ]
  have hβpd : β.PosDef := by rw [hβ]; exact hFi.posDef hRM.1
  have hβfix : F i β = β := by rw [hβ, hFi.idem]
  have hβtr : (R M).trace.re = β.trace.re := by rw [hβ, hFi.trace]
  have hMβ : (c • β - R M).PosSemidef := by rw [hβ]; exact hidx i hi _ hRM.1.posSemidef
  -- each skipped update costs a factor `c`: `P_m ρ_m ≤ c^{#(S ∩ [m, M))} ρ_M`
  have hcomp : ∀ t m, m + t = M → (c ^ (S.filter (m ≤ ·)).card • R M - P m (R m)).PosSemidef := by
    intro t
    induction t with
    | zero =>
      intro m hm
      have hm' : m = M := by omega
      rw [hm', hPM]
      have e : c ^ (S.filter (M ≤ ·)).card • R M - R M = (c ^ (S.filter (M ≤ ·)).card - 1) • R M := by
        rw [sub_smul, one_smul]
      rw [e]
      exact hRM.1.posSemidef.smul (by linarith [one_le_pow₀ (n := (S.filter (M ≤ ·)).card) hc])
    | succ t ih =>
      intro m hm
      have hmM : m < M := by omega
      have ih' := ih (m + 1) (by omega)
      rw [hPstep m hmM]
      by_cases hmS : m ∈ S
      · rw [hGin m hmS]
        have hcard : (S.filter (m ≤ ·)).card = (S.filter (m + 1 ≤ ·)).card + 1 := by
          rw [← Finset.card_insert_of_notMem (s := S.filter (m + 1 ≤ ·)) (a := m) (by simp)]
          congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hmx⟩
            rcases Nat.eq_or_lt_of_le hmx with h | h
            · left; exact h.symm
            · right; exact ⟨hx, h⟩
          · rintro (h | ⟨hx, h⟩)
            · subst h; exact ⟨hmS, le_rfl⟩
            · exact ⟨hx, by omega⟩
        have hstep : (c • P (m + 1) (F m (R m)) - P (m + 1) (R m)).PosSemidef := by
          have h := (hP (m + 1)).1 _ (hidx m hmM (R m) (hst m hmM.le).1.posSemidef)
          rwa [map_sub, LinearMap.map_smul_of_tower] at h
        rw [← hRsucc] at hstep
        rw [hcard, pow_succ]
        convert (ih'.smul hc0.le).add hstep using 1
        module
      · rw [hGout m hmS, ← hRsucc]
        have hcard : (S.filter (m ≤ ·)).card = (S.filter (m + 1 ≤ ·)).card := by
          congr 1
          apply Finset.filter_congr
          intro x hx
          have : x ≠ m := fun h => hmS (h ▸ hx)
          omega
        rw [hcard]
        exact ih'
  -- `P_{i+1}` commutes with `F_i`, so `ω = P_{i+1} ρ_{i+1}` is fixed by `F_i`
  have hcommP : ∀ X, F i (P (i + 1) X) = P (i + 1) (F i X) := by
    intro X
    rw [hPdef]
    refine sweepComp_comm G (F i) (M - (i + 1)) (i + 1) (fun l hl1 hl2 Y => ?_) X
    by_cases hlS : l ∈ S
    · simp only [hGin l hlS]
    · simp only [hGout l hlS]
      exact comm_of_not_mem_sweepNonComm (by omega)
        (fun h => hlS ((hSmem l).2 ⟨mem_sweepNonComm.1 h, by omega⟩)) Y
  obtain ⟨ω, hω⟩ : ∃ ω, ω = P (i + 1) (R (i + 1)) := ⟨_, rfl⟩
  have hωfix : F i ω = ω := by
    rw [hω, hcommP, hRsucc i, hFi.idem]
  -- telescoping: `ω − ρ_M = Σ_{m∈S} (P_{m+1} ρ_m − P_{m+1} ρ_{m+1})`
  have htel : ω - R M = ∑ m ∈ S, (P (m + 1) (R m) - P (m + 1) (R (m + 1))) := by
    have h : ∑ m ∈ Finset.Ico (i + 1) M, (P m (R m) - P (m + 1) (R (m + 1)))
        = P (i + 1) (R (i + 1)) - P M (R M) := sweep_telescope (fun m => P m (R m)) (by omega)
    rw [hPM] at h
    rw [hω, ← h]
    have h2 : ∀ m ∈ Finset.Ico (i + 1) M, P m (R m) - P (m + 1) (R (m + 1))
        = if m ∈ S then P (m + 1) (R m) - P (m + 1) (R (m + 1)) else 0 := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [hPstep m hm.2]
      by_cases hmS : m ∈ S
      · simp only [hmS, ↓reduceIte]; rw [hGin m hmS]
      · simp only [hmS, ↓reduceIte]; rw [hGout m hmS, ← hRsucc, sub_self]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSsub]
  -- the per-term bound
  have hterm : ∀ m ∈ S, bkm β (P (m + 1) (R m) - P (m + 1) (R (m + 1)))
      ≤ 2 * c ^ (g + 1) * Drel (R m) (F m (R m)) := by
    intro m hm
    obtain ⟨⟨hmM, -⟩, -⟩ := (hSmem m).1 hm
    have hRm := hst m hmM.le
    have hRm1 := hst (m + 1) hmM
    have hYpd : (P (m + 1) (R m)).PosDef := hPpd _ _ hRm.1
    have hWpd : (P (m + 1) (R (m + 1))).PosDef := hPpd _ _ hRm1.1
    have htrYW : (P (m + 1) (R m)).trace.re = (P (m + 1) (R (m + 1))).trace.re := by
      rw [(hP _).2.1, (hP _).2.1, hRm.2, hRm1.2]
    have hleYW : (c • P (m + 1) (R (m + 1)) - P (m + 1) (R m)).PosSemidef := by
      have h := (hP (m + 1)).1 _ (hidx m hmM (R m) hRm.1.posSemidef)
      rwa [map_sub, LinearMap.map_smul_of_tower, ← hRsucc] at h
    have h1 : bkm (P (m + 1) (R (m + 1))) (P (m + 1) (R m) - P (m + 1) (R (m + 1)))
        ≤ 2 * c * Drel (P (m + 1) (R m)) (P (m + 1) (R (m + 1))) :=
      bkm_sub_le_Drel hYpd hWpd htrYW hc hleYW
    have h2 : Drel (P (m + 1) (R m)) (P (m + 1) (R (m + 1))) ≤ Drel (R m) (F m (R m)) := by
      rw [hRsucc]
      exact hPdpi _ _ _ hRm.1 ((hF m hmM).posDef hRm.1)
    -- comparison of the weights `P_{m+1} ρ_{m+1} ≤ c^g β`
    obtain ⟨e, he⟩ : ∃ e, e = (S.filter (m + 1 ≤ ·)).card := ⟨_, rfl⟩
    have hcmp := hcomp (M - (m + 1)) (m + 1) (by omega)
    rw [← he] at hcmp
    have hge : e + 1 ≤ g := by
      have hsub : insert m (S.filter (m + 1 ≤ ·)) ⊆ S := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_filter] at hx
        rcases hx with rfl | ⟨hx, -⟩
        exacts [hm, hx]
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (s := S.filter (m + 1 ≤ ·)) (a := m) (by simp), ← he] at this
      omega
    have hWβ : (c ^ g • β - P (m + 1) (R (m + 1))).PosSemidef := by
      have hpow : c ^ (e + 1) ≤ c ^ g := pow_le_pow_right₀ hc hge
      have hsplit : c ^ g • β - P (m + 1) (R (m + 1)) = (c ^ g - c ^ (e + 1)) • β + c ^ e • (c • β - R M)
          + (c ^ e • R M - P (m + 1) (R (m + 1))) := by
        rw [pow_succ]
        module
      rw [hsplit]
      exact ((hβpd.posSemidef.smul (by linarith)).add (hMβ.smul (pow_nonneg hc0.le e))).add hcmp
    have h3 : bkm β (P (m + 1) (R m) - P (m + 1) (R (m + 1)))
        ≤ c ^ g * bkm (P (m + 1) (R (m + 1))) (P (m + 1) (R m) - P (m + 1) (R (m + 1))) :=
      bkm_le_mul_of_le hWpd hβpd (pow_pos hc0 g) hWβ _
    calc bkm β (P (m + 1) (R m) - P (m + 1) (R (m + 1)))
        ≤ c ^ g * (2 * c * Drel (R m) (F m (R m))) := by
          refine h3.trans (mul_le_mul_of_nonneg_left (h1.trans ?_) (pow_nonneg hc0.le g))
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 2 * c ^ (g + 1) * Drel (R m) (F m (R m)) := by ring
  -- assembly
  have hA : Drel (R M) β ≤ bkm β (R M - β) := Drel_le_bkm hRM.1 hβpd hβtr
  have hB : R M - β = (R M - ω) - F i (R M - ω) := by
    rw [map_sub, hωfix, hβ]
    abel
  have hC : bkm β ((R M - ω) - F i (R M - ω)) ≤ 1 * bkm β (R M - ω) :=
    bkm_map_le hβpd (fun Y => Y - F i Y)
      (fun f Y => by
        have hf := hFi.cfc_mem_fixed hβfix f
        show cfc f β * Y * cfc f β - F i (cfc f β * Y * cfc f β) = cfc f β * (Y - F i Y) * cfc f β
        rw [hFi.map_mul_mul_of_fixed hf hf Y, Matrix.mul_sub, Matrix.sub_mul])
      (fun Y => hFi.re_trace_sub_map_sq_le Y) (R M - ω)
  have hD : bkm β (R M - ω) = bkm β (∑ m ∈ S, (P (m + 1) (R m) - P (m + 1) (R (m + 1)))) := by
    rw [← htel, ← neg_sub, bkm_neg hβpd]
  have hE : bkm β (∑ m ∈ S, (P (m + 1) (R m) - P (m + 1) (R (m + 1))))
      ≤ S.card * ∑ m ∈ S, bkm β (P (m + 1) (R m) - P (m + 1) (R (m + 1))) := bkm_sum_le hβpd S _
  have hsumnn : 0 ≤ ∑ m ∈ S, 2 * c ^ (g + 1) * Drel (R m) (F m (R m)) :=
    Finset.sum_nonneg fun m hm => (bkm_nonneg hβpd _).trans (hterm m hm)
  calc Drel (R M) β ≤ bkm β (R M - β) := hA
    _ = bkm β ((R M - ω) - F i (R M - ω)) := by rw [hB]
    _ ≤ 1 * bkm β (R M - ω) := hC
    _ = bkm β (∑ m ∈ S, (P (m + 1) (R m) - P (m + 1) (R (m + 1)))) := by rw [one_mul, hD]
    _ ≤ S.card * ∑ m ∈ S, bkm β (P (m + 1) (R m) - P (m + 1) (R (m + 1))) := hE
    _ ≤ S.card * ∑ m ∈ S, 2 * c ^ (g + 1) * Drel (R m) (F m (R m)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg _)
    _ ≤ g * ∑ m ∈ S, 2 * c ^ (g + 1) * Drel (R m) (F m (R m)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hsumnn

/-- **Eisert Lemma 4.2, one edge (BKM route).** For conditional expectations `F₀, …, F_{M−1}` with index constant
`c ≥ 1` and overlap `g` (each `F_i` fails to commute with at most `g` of the `F_j`, `j < M`), `ρ ≻ 0` and `i < M`:
`D(ρ_M‖F_i ρ_M) ≤ g · Σ_{j∈S_i} 2c^{g+1} D(ρ_j‖F_j ρ_j)`, where `S_i` is the set of later updates `j > i` that do
not commute with `F_i`.
This constant comes from the BKM route for Eisert Lemma 4.2 and is expected to improve (Virosztek route:
16 q^{4k} g^2). -/
theorem Drel_sweep_last_le (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hg : ∀ i < M, (sweepNonComm F M i).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) {i : ℕ} (hi : i < M) :
    Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
        2 * c ^ (g + 1) * Drel (sweepState F ρ j) (F j (sweepState F ρ j)) :=
  Drel_sweep_last_le_of_later F hF hc hidx hρ hi ((Finset.card_filter_le _ _).trans (hg i hi))

/-- **Eisert Lemma 4.2, sum form (BKM route), with one-sided overlaps.** Let `F₀, …, F_{M−1}` be conditional
expectations with index constant `c ≥ 1` (`X ≤ c F_j X` for `X ⪰ 0`) such that each `F_i` fails to commute with at
most `g` later and at most `g` earlier `F_j` (`j < M`), and let `ρ ≻ 0`, `ρ_j = sweepState F ρ j`. Then
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 2 g² c^{g+1} Σ_{j<M} D(ρ_j‖F_j ρ_j)`.
This constant comes from the BKM route for Eisert Lemma 4.2 and is expected to improve (Virosztek route:
16 q^{4k} g^2). -/
theorem sum_Drel_sweep_le_of_overlap (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConst g c * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hc0 : 0 < c := by linarith
  have hDnn : ∀ j < M, 0 ≤ Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
    intro j hj
    obtain ⟨hpd, -⟩ := sweepState_posDef_trace F hF hρ j hj.le
    have h := bkm_sub_le_Drel hpd ((hF j hj).posDef hpd) (by rw [(hF j hj).trace]) hc
      (hidx j hj _ hpd.posSemidef)
    have h0 := (bkm_nonneg ((hF j hj).posDef hpd) (sweepState F ρ j - F j (sweepState F ρ j))).trans h
    by_contra hneg
    have : 2 * c * Drel (sweepState F ρ j) (F j (sweepState F ρ j)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (not_le.mp hneg)
    linarith
  have hcnt : ∀ j < M,
      ((Finset.range M).filter (fun i => j ∈ (sweepNonComm F M i).filter (i < ·))).card ≤ g := by
    intro j hj
    refine (Finset.card_le_card fun i hi => ?_).trans (hearlier j hj)
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_filter, mem_sweepNonComm] at hi
    exact Finset.mem_filter.2 ⟨mem_sweepNonComm.2 ⟨hi.1, Ne.symm hi.2.1.2⟩, hi.2.2⟩
  have hS : ∀ i < M, (sweepNonComm F M i).filter (i < ·) ⊆ Finset.range M := fun i _ j hj => by
    rw [Finset.mem_filter, mem_sweepNonComm] at hj
    exact Finset.mem_range.2 hj.1.1
  have hK : 0 ≤ 2 * (g : ℝ) * c ^ (g + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg hc0.le _)
  calc ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M))
      ≤ ∑ i ∈ Finset.range M, (g : ℝ) * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
          2 * c ^ (g + 1) * Drel (sweepState F ρ j) (F j (sweepState F ρ j)) :=
        Finset.sum_le_sum fun i hi =>
          Drel_sweep_last_le_of_later F hF hc hidx hρ (Finset.mem_range.1 hi) (hlater i (Finset.mem_range.1 hi))
    _ = 2 * (g : ℝ) * c ^ (g + 1) * ∑ i ∈ Finset.range M, ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
          Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        ring
    _ ≤ 2 * (g : ℝ) * c ^ (g + 1) * ((g : ℝ) * ∑ j ∈ Finset.range M,
          Drel (sweepState F ρ j) (F j (sweepState F ρ j))) :=
        mul_le_mul_of_nonneg_left (sum_sum_le_mul_sum_of_card_le (fun i => (sweepNonComm F M i).filter (i < ·))
          (fun j => Drel (sweepState F ρ j) (F j (sweepState F ρ j))) hS hDnn hcnt) hK
    _ = sweepConst g c * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
        unfold sweepConst
        ring

/-- **Eisert Lemma 4.2 (4.11), BKM route, with one-sided overlaps.** Under the hypotheses of
`sum_Drel_sweep_le_of_overlap`, for a positive definite state `ρ`:
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 2 g² c^{g+1} (S(ρ_M) − S(ρ))`.
This constant comes from the BKM route for Eisert Lemma 4.2 and is expected to improve (Virosztek route:
16 q^{4k} g^2). -/
theorem sum_Drel_sweep_le_vnEntropy_of_overlap (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConst g c * (vnEntropy (sweepState F ρ M) - vnEntropy ρ) := by
  have h := sum_Drel_sweep_le_of_overlap F hF hc hidx hlater hearlier hρ
  have hs : ∑ j ∈ Finset.range M,
      (vnEntropy (sweepState F ρ (j + 1)) - vnEntropy (sweepState F ρ j))
      = vnEntropy (sweepState F ρ M) - vnEntropy (sweepState F ρ 0) :=
    Finset.sum_range_sub (fun j => vnEntropy (sweepState F ρ j)) M
  have e : ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j))
      = vnEntropy (sweepState F ρ M) - vnEntropy ρ := by
    show _ = vnEntropy (sweepState F ρ M) - vnEntropy (sweepState F ρ 0)
    rw [← hs]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    obtain ⟨hpd, htrj⟩ := sweepState_posDef_trace F hF hρ j hj'.le
    exact (hF j hj').Drel_eq_vnEntropy_sub' hpd.posSemidef (by rw [htrj, htr])
  rwa [e] at h

/-- **Eisert Lemma 4.2, sum form (BKM route).** Let `F₀, …, F_{M−1}` be conditional expectations with index
constant `c ≥ 1` (`X ≤ c F_j X` for `X ⪰ 0`) such that each `F_i` fails to commute with at most `g` of them, and
let `ρ ≻ 0`, `ρ_j = sweepState F ρ j`. Then
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 2 g² c^{g+1} Σ_{j<M} D(ρ_j‖F_j ρ_j)`.
This constant comes from the BKM route for Eisert Lemma 4.2 and is expected to improve (Virosztek route:
16 q^{4k} g^2). -/
theorem sum_Drel_sweep_le (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hg : ∀ i < M, (sweepNonComm F M i).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConst g c * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) :=
  sum_Drel_sweep_le_of_overlap F hF hc hidx (fun i hi => (Finset.card_filter_le _ _).trans (hg i hi))
    (fun j hj => (Finset.card_filter_le _ _).trans (hg j hj)) hρ

/-- **Eisert Lemma 4.2 (4.11), BKM route.** Under the hypotheses of `sum_Drel_sweep_le`, for a positive definite
state `ρ`: `Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 2 g² c^{g+1} (S(ρ_M) − S(ρ))`.
This constant comes from the BKM route for Eisert Lemma 4.2 and is expected to improve (Virosztek route:
16 q^{4k} g^2). -/
theorem sum_Drel_sweep_le_vnEntropy (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hg : ∀ i < M, (sweepNonComm F M i).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConst g c * (vnEntropy (sweepState F ρ M) - vnEntropy ρ) :=
  sum_Drel_sweep_le_vnEntropy_of_overlap F hF hc hidx (fun i hi => (Finset.card_filter_le _ _).trans (hg i hi))
    (fun j hj => (Finset.card_filter_le _ _).trans (hg j hj)) hρ htr

end Sweep

end Rqc

end
