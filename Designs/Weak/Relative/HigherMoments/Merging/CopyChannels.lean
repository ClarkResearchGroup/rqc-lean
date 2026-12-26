import Designs.Weak.Relative.HigherMoments.Merging.CopyRecursion
import Designs.Weak.Relative.HigherMoments.Merging.Count
import Designs.Weak.Relative.HigherMoments.Merging.InitialCost
import Designs.Weak.Relative.HigherMoments.Merging.LowerCopy

/-!
# The norm bound for sequences of channels that act in the same way on every number of copies

Fixed circuits, random gates and random matchings give channels `Ψ j` (the first `j` steps) for every number `t` of
copies and every reference. This file proves one norm bound for all of them.

## Main results

* `CopyChan Ψ`: the channel `Ψ` is positive, is absorbed by the global Haar twirl, and commutes with the removal of one
  copy (`dropCopy`).
* `copyChan_id`, `copyChan_gateCE`, `copyChan_chanList`, `CopyChan.gate`, `CopyChan.comp`, `CopyChan.sum`: the identity,
  single gates, gate lists, further gates, compositions and mixtures.
* **`hsN_partCE_singlesP_le`**: if every step improves exponential bounds at the rates of a system of scales, then
  `10¹⁰ (log q · k min(L, n) / r 0 + L (J + 1) X + log (1/ε) / r 0)` steps, `L = log (2 k)`, bring the squared norm of
  every positive semidefinite matrix, after the twirls of all single sites, within the factor `1 + ε` of its value after
  the global Haar twirl, for every number `t ≤ k` of copies.
* `hsN_partCE_singlesP_le_third`: four times this number of steps gives the factor `1 + ε / 3`.

**Proof idea.** For a matrix `Y` on `d` copies divide the squared norm of `Ψ j Y` after the twirls of the blocks of `P`
by a number `h` that is at least the squared norm of `Y` after the global twirl. These functions of `j` and `P`, for
all `d`, all references and all `Y`, are a `CopyFamily`: removing one copy (`dropCopy`) gives a function of the same
kind for `d - 1` copies, with the same `h`, and costs a factor `d²` per block (`hsN_partCE_succ_le`). For `L ≤ n` the
bound is `CopyFamily.singlesP_le`. For `n < L` the bound `q ^ (2 n k)` for the start (`hsN_partCE_le_pow`) is good
enough, and the second phase of the iteration alone gives the result (`singlesP_le_of_start`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- A linear map on the matrices of `t` copies with reference `α`, for all `t` and `α`. -/
abbrev CopyMaps (n q : ℕ) := ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α],
  Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-- The maps `Ψ` are positive, are absorbed by the global Haar twirl and commute with the removal of one copy. -/
structure CopyChan {n q : ℕ} (Ψ : CopyMaps n q) : Prop where
  pos : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → (Ψ t α Y).PosSemidef
  haar : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    haarCE t 0 α (Ψ t α Y) = haarCE t 0 α Y
  drop : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ),
    dropCopy t α (Ψ (t + 1) α Y) = Ψ t (Reg n q × α) (dropCopy t α Y)

variable {n q : ℕ}

theorem copyChan_id : CopyChan (n := n) (q := q) fun _ _ _ _ => LinearMap.id where
  pos := fun _ _ _ _ _ hY => hY
  haar := fun _ _ _ _ _ => rfl
  drop := fun t α _ _ Y => Eq.symm (LinearMap.id_apply (dropCopy t α Y))

/-- The twirl over one gate. -/
theorem copyChan_gateCE (e : Edge n) : CopyChan (n := n) (q := q) fun t α _ _ => gateCE t 0 α e where
  pos := fun t α _ _ _ hY => (isCondExp_gateCE t 0 α e).posSemidef _ hY
  haar := fun t α _ _ Y => haarCE_gateCE t 0 α e Y
  drop := fun t α _ _ Y => dropCopy_gateCE t α e Y

/-- The composition of two such channels. -/
theorem CopyChan.comp {Ψ Ψ' : CopyMaps n q} (h : CopyChan Ψ) (h' : CopyChan Ψ') :
    CopyChan (n := n) (q := q) fun t α _ _ => Ψ t α ∘ₗ Ψ' t α := by
  refine ⟨fun t α _ _ Y hY => ?_, fun t α _ _ Y => ?_, fun t α _ _ Y => ?_⟩
  · simp only [LinearMap.comp_apply]
    exact h.pos t α _ (h'.pos t α Y hY)
  · simp only [LinearMap.comp_apply]
    exact (h.haar t α _).trans (h'.haar t α Y)
  · simp only [LinearMap.comp_apply]
    rw [h.drop t α, h'.drop t α]

/-- One more gate. -/
theorem CopyChan.gate {Ψ : CopyMaps n q} (h : CopyChan Ψ) (e : Edge n) :
    CopyChan (n := n) (q := q) fun t α _ _ => gateCE t 0 α e ∘ₗ Ψ t α :=
  (copyChan_gateCE e).comp h

/-- `dropCopy` commutes with the twirls along a gate list. -/
theorem dropCopy_chanList (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (l : List (Edge n))
    (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (chanList (t + 1) 0 α l Y) = chanList t 0 (Reg n q × α) l (dropCopy t α Y) := by
  induction l generalizing Y with
  | nil => rw [chanList_nil, chanList_nil]
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, dropCopy_gateCE]

theorem copyChan_chanList (l : List (Edge n)) : CopyChan (n := n) (q := q) fun t α _ _ => chanList t 0 α l where
  pos := fun t α _ _ _ hY => posSemidef_chanList t 0 α l hY
  haar := fun t α _ _ Y => haarCE_chanList t 0 α l Y
  drop := fun t α _ _ Y => dropCopy_chanList t α l Y

/-- A mixture with weights `w`. -/
theorem CopyChan.sum {σ : Type*} [Fintype σ] {Ψ : σ → CopyMaps n q} (h : ∀ i, CopyChan (Ψ i)) {w : σ → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    CopyChan (n := n) (q := q) fun t α _ _ => ∑ i, ((w i : ℝ) : ℂ) • Ψ i t α := by
  refine ⟨fun t α _ _ Y hY => ?_, fun t α _ _ Y => ?_, fun t α _ _ Y => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_induction _ (fun M : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) PosSemidef.zero fun i _ => ?_
    exact ((h i).pos t α Y hY).smul (Complex.zero_le_real.mpr (hw0 i))
  · have h1 : ∀ i, haarCE t 0 α (Ψ i t α Y) = haarCE t 0 α Y := fun i => (h i).haar t α Y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smul, h1]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]
  · have h1 : ∀ i, dropCopy t α (Ψ i (t + 1) α Y) = Ψ i t (Reg n q × α) (dropCopy t α Y) := fun i => (h i).drop t α Y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smul, h1]

/-! ## The family of normalised squared norms -/

/-- The functions `h⁻¹ ‖E_P (Ψ j Y)‖²` of the step `j` and the partition `P`, for positive semidefinite matrices `Y` on
`d` copies with any reference, and numbers `h > 0` that are at least the squared norm of `Y` after the global twirl. -/
def NormFam (Ψ : ℕ → CopyMaps n q) (d : ℕ) (F : ℕ → List (Finset (Fin n)) → ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ) (h : ℝ),
    Y.PosSemidef ∧ 0 < h ∧ hsN (haarCE d 0 α Y) ≤ h ∧ F = fun j P => h⁻¹ * hsN (partCE d α P (Ψ j d α Y))

theorem normFam_mk (Ψ : ℕ → CopyMaps n q) (d : ℕ) (α : Type) [iF : Fintype α] [iD : DecidableEq α]
    {Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ} (hY : Y.PosSemidef) {h : ℝ} (hh : 0 < h)
    (hle : hsN (haarCE d 0 α Y) ≤ h) : NormFam Ψ d fun j P => h⁻¹ * hsN (partCE d α P (Ψ j d α Y)) :=
  ⟨α, iF, iD, Y, h, hY, hh, hle, rfl⟩

/-- The normalised squared norms have the hypotheses of the recursion in the number of copies. -/
theorem copyFamily_normFam {k J N : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} (hq : 2 ≤ q) {Ψ : ℕ → CopyMaps n q}
    (hΨ : ∀ j, CopyChan (Ψ j))
    (hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (fun P => hsN (partCE t α P (Ψ j t α Y)))
        fun P => hsN (partCE t α P (Ψ (j + 1) t α Y))) :
    CopyFamily n k J N R r (NormFam Ψ) where
  zero := by
    intro F hF j P hP
    obtain ⟨α, iF, iD, Y, h, hY, hh, hle, rfl⟩ := hF
    have h1 := hsN_partCE_le_pow (k := 0) (t := 0) α (by omega : 1 ≤ q) le_rfl hP ((hΨ j).pos 0 α Y hY)
    rw [mul_zero, pow_zero, one_mul, (hΨ j).haar 0 α Y] at h1
    show h⁻¹ * hsN (partCE 0 α P (Ψ j 0 α Y)) ≤ 1
    rw [inv_mul_le_iff₀ hh, mul_one]
    exact h1.trans hle
  one_block := by
    intro d F hF j P hP hb
    obtain ⟨α, iF, iD, Y, h, hY, hh, hle, rfl⟩ := hF
    have h1 := hsN_partCE_le (k := d) (t := d) α hq le_rfl hP ((hΨ j).pos d α Y hY)
    rw [hb, Nat.sub_self, pow_zero, one_mul, (hΨ j).haar d α Y] at h1
    show h⁻¹ * hsN (partCE d α P (Ψ j d α Y)) ≤ 1
    rw [inv_mul_le_iff₀ hh, mul_one]
    exact h1.trans hle
  lower := by
    intro d _ F hF
    obtain ⟨α, iF, iD, Y, h, hY, hh, hle, rfl⟩ := hF
    refine ⟨_, normFam_mk Ψ d (Reg n q × α) (posSemidef_dropCopy d α hY) hh
      ((hsN_haarCE_dropCopy_le d α Y).trans hle), fun j P hP => ?_⟩
    have h1 := hsN_partCE_succ_le d α hP ((hΨ j).pos (d + 1) α Y hY)
    rw [(hΨ j).drop d α Y] at h1
    show h⁻¹ * hsN (partCE (d + 1) α P (Ψ j (d + 1) α Y)) ≤ ((d + 1 : ℕ) : ℝ) ^ (2 * nBlocks P) *
      (h⁻¹ * hsN (partCE d (Reg n q × α) P (Ψ j d (Reg n q × α) (dropCopy d α Y))))
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hh.le)).trans_eq (mul_left_comm _ _ _)
  gain := by
    intro d F hF j hj l hl
    obtain ⟨α, iF, iD, Y, h, hY, hh, hle, rfl⟩ := hF
    have h1 := (hstep d α Y j hj l hl).affine (inv_nonneg.2 hh.le) 0
    simpa only [add_zero] using h1

/-! ## The norm bound -/

/-- **The norm bound for all architectures.** Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of
copies, such that each of the first `N` steps improves exponential bounds at the rate `r l` for partitions with at
least `2 R l` blocks, for all scales `l ≤ J`. If `N ≥ 10¹⁰ (log q · k min(L, n) / r 0 + L (J + 1) X + log (1/ε) / r 0)`
with `L = log (2 k)`, then for every `t ≤ k` and every positive semidefinite `Y` the squared norm of `Ψ N Y` after the
twirls of all single sites is at most `1 + ε` times the squared norm of `Y` after the global Haar twirl. -/
theorem hsN_partCE_singlesP_le {k J N : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hR : RateScales n J R r X) {Ψ : ℕ → CopyMaps n q} (hΨ : ∀ j, CopyChan (Ψ j))
    (hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (fun P => hsN (partCE t α P (Ψ j t α Y)))
        fun P => hsN (partCE t α P (Ψ (j + 1) t α Y)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 10 ^ 10 * (Real.log q * (k * min (Real.log (2 * k)) n) / r 0 + Real.log (2 * k) * ((J + 1) * X) +
      Real.log (1 / ε) / r 0) ≤ N)
    {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) :
    hsN (partCE t α (singlesP n) (Ψ N t α Y)) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  have hF : CopyFamily n k J N R r (NormFam Ψ) := copyFamily_normFam hq hΨ hstep
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rcases (hsN_nonneg (haarCE t 0 α Y)).eq_or_lt with h0 | h0
  · have h := hsN_partCE_le_pow α (by omega : 1 ≤ q) ht (validP_singlesP n) ((hΨ N).pos t α Y hY)
    rw [(hΨ N).haar t α Y, ← h0, mul_zero] at h
    rw [← h0, mul_zero]
    exact h
  have hmem : NormFam Ψ t fun j P => (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (Ψ j t α Y)) :=
    normFam_mk Ψ t α hY h0 le_rfl
  have hr := hR.rate_pos 0 (Nat.zero_le _)
  have hlog2 := Real.log_two_gt_d9
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
  have hlq0 : 0 ≤ Real.log q := by linarith only [hlog2, hlq]
  have hL2 := log_two_le_log_two_mul hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hE : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hr.le
  have hJX : 0 ≤ ((J : ℝ) + 1) * X := mul_nonneg (by positivity) (zero_le_one.trans hR.one_le_X)
  have hmain : (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α (singlesP n) (Ψ N t α Y)) ≤ 1 + ε := by
    rcases le_total (Real.log (2 * k)) (n : ℝ) with hLn | hLn
    · -- `L ≤ n`: the recursion in the number of copies
      have hb : 4000000000 * (k * Real.log (2 * k) / r 0 + Real.log (2 * k) * ((J + 1) * X) +
          Real.log (1 / ε) / r 0) ≤ N := by
        refine le_trans ?_ hN
        have h1 : 0 ≤ k * Real.log (2 * k) / r 0 := div_nonneg (mul_nonneg hk0 (by linarith only [hlog2, hL2])) hr.le
        have h2 := mul_le_mul_of_nonneg_right (by linarith only [hlog2, hlq] : 1 / 2 ≤ Real.log q) h1
        have h3 : 0 ≤ Real.log (2 * k) * ((J + 1) * X) := mul_nonneg (by linarith only [hlog2, hL2]) hJX
        rw [min_eq_left hLn, mul_div_assoc (Real.log q)]
        generalize (k : ℝ) * Real.log (2 * k) / r 0 = A at *
        generalize Real.log (2 * k) * ((J + 1) * X) = B at *
        linarith only [h1, h2, h3, hE]
      have h := hF.singlesP_le hR hk hn hε hε1 hb ht hmem
      exact h
    · -- `n ≤ L`: the second phase alone, from the bound `q ^ (2 n k)`
      have hb : 1100000 * (2 * n * k * Real.log q / r 0 + (J + 1) * X + Real.log (1 / ε) / r 0) ≤ N := by
        refine le_trans ?_ hN
        have h1 : 0 ≤ Real.log q * (k * n) / r 0 :=
          div_nonneg (mul_nonneg hlq0 (mul_nonneg hk0 (Nat.cast_nonneg n))) hr.le
        have h2 := mul_le_mul_of_nonneg_right (by linarith only [hlog2, hL2] : 1 / 2 ≤ Real.log (2 * k)) hJX
        have e : 2 * n * k * Real.log q / r 0 = 2 * (Real.log q * (k * n) / r 0) := by ring
        rw [min_eq_right hLn, e]
        generalize Real.log q * (k * n) / r 0 = A at *
        generalize Real.log (2 * k) * ((J + 1) * X) = B at *
        linarith only [h1, h2, hE, hJX]
      have hstart : ∀ P, ValidP P → (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (Ψ 0 t α Y)) ≤
          Real.exp (2 * n * k * Real.log q + 1 / 200000 * potPhi P) := by
        intro P hP
        have h1 := hsN_partCE_le_pow α (by omega : 1 ≤ q) ht hP ((hΨ 0).pos t α Y hY)
        have hΦ : 0 ≤ potPhi P := (Nat.cast_nonneg _).trans (nBlocks_le_potPhi P)
        rw [(hΨ 0).haar t α Y] at h1
        rw [inv_mul_le_iff₀ h0, mul_comm (hsN (haarCE t 0 α Y))]
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ h0.le)
        rw [← Real.exp_log (pow_pos hq0 (2 * n * k)), Real.log_pow]
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith only [hΦ]
      have h := singlesP_le_of_start
        (F := fun j P => (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (Ψ j t α Y))) (N := N) hn hR
        (fun j P hP h1 => hF.one_block t _ hmem j P hP h1) (B := 2 * n * k * Real.log q)
        (mul_nonneg (by positivity) hlq0) hstart
        (fun j hj l hl => hF.gain t _ hmem j hj l hl) hε hε1 hb
      exact h
  rwa [inv_mul_le_iff₀ h0, mul_comm (hsN (haarCE t 0 α Y))] at hmain

/-- **The norm bound with the factor `1 + ε / 3`**, after four times the number of steps in `hsN_partCE_singlesP_le`. A
later part of the circuit that replaces the twirls of the single sites costs another factor `1 + ε / 3`. -/
theorem hsN_partCE_singlesP_le_third {k J N : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hR : RateScales n J R r X) {Ψ : ℕ → CopyMaps n q} (hΨ : ∀ j, CopyChan (Ψ j))
    (hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (fun P => hsN (partCE t α P (Ψ j t α Y)))
        fun P => hsN (partCE t α P (Ψ (j + 1) t α Y)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 4 * 10 ^ 10 * (Real.log q * (k * min (Real.log (2 * k)) n) / r 0 + Real.log (2 * k) * ((J + 1) * X) +
      Real.log (1 / ε) / r 0) ≤ N)
    {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) :
    hsN (partCE t α (singlesP n) (Ψ N t α Y)) ≤ (1 + ε / 3) * hsN (haarCE t 0 α Y) := by
  refine hsN_partCE_singlesP_le hq hk hn hR hΨ hstep (by positivity) (by linarith only [hε1]) (le_trans ?_ hN) ht α hY
  have hr := hR.rate_pos 0 (Nat.zero_le _)
  have hX0 : 0 ≤ X := zero_le_one.trans hR.one_le_X
  have h1 : 0 ≤ Real.log q * (k * min (Real.log (2 * k)) n) / r 0 :=
    div_nonneg (mul_nonneg (Real.log_natCast_nonneg q) (mul_min_log_nonneg k n)) hr.le
  have h2 : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hr.le
  have h3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (three_pos : (0 : ℝ) < 3)
    linarith only [h]
  have h4 : 1 / r 0 ≤ X := by
    rw [div_le_iff₀ hr]
    linarith only [hR.log_le 0 (Nat.zero_le _), Real.log_natCast_nonneg (R (0 + 1))]
  have h5 : Real.log (1 / (ε / 3)) / r 0 = Real.log 3 * (1 / r 0) + Real.log (1 / ε) / r 0 := by
    rw [one_div_div, div_eq_mul_one_div 3 ε, Real.log_mul three_ne_zero (one_div_pos.2 hε).ne']
    ring
  have h6 : Real.log 3 * (1 / r 0) ≤ 2 * X := mul_le_mul h3 h4 (one_div_pos.2 hr).le two_pos.le
  have h7 : X ≤ ((J : ℝ) + 1) * X := le_mul_of_one_le_left hX0 (le_add_of_nonneg_left (Nat.cast_nonneg J))
  have h10 : 0 ≤ ((J : ℝ) + 1) * X := hX0.trans h7
  have h8 := mul_le_mul_of_nonneg_right (log_two_le_log_two_mul hk) h10
  have h9 := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le h10
  rw [h5]
  generalize Real.log q * (k * min (Real.log (2 * k)) n) / r 0 = A at *
  generalize Real.log (2 * k) * ((J + 1) * X) = B at *
  linarith only [h1, h2, h6, h7, h8, h9, h10]

end StrongKDesign

end
