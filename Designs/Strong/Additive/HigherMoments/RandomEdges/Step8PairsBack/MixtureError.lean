import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.Mixtures
import RqcLean.Entropy.DPI

/-!
# Error calculus for mixtures of circuits (row X1 and the positivity part of row X2)

Notation of `Mixtures.lean`. A mixture `a` of total mass `c` (`GateMix c a`) multiplies the
trace by `c`, preserves positivity and maps `1` to `c • 1`, and its trace dual is again a mixture of mass `c`
(the reversed products). Hence a mixture applied after or before two maps with error `δ` gives error `c δ`.

## Main results

* `GateMix.trace`, `GateMix.posSemidef`, `GateMix.map_one`, `GateMix.exists_dual`;
* `aFwdLe_of_winErr`: for a probability vector `w`, a bound `WinErr q k (winAvg w ^ T) winE ε` gives the forward
  `k`-error bound `AFwdLe (iidLawW n q w T) k ε`. The converse (`winErr_of_aFwdLe`) is in
  `Misc/Designs/StrongKDesign/RandomEdge/Window/MapErr.lean`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

section Pos

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {a : WinAlg n} {c : ℝ}

local notation "SecM" => Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

theorem win_ev_smul (t : ℝ) (a : WinAlg n) (X : SecM) :
    winEv q p p' α (t • a) X = (t : ℂ) • winEv q p p' α a X := by
  rw [winEv_smul_apply, Complex.coe_smul]

theorem GateMix.trace (h : GateMix c a) (X : SecM) : (winEv q p p' α a X).trace = (c : ℂ) * X.trace := by
  induction h generalizing X with
  | zero => simp
  | one => simp
  | gate e => rw [winEv_winG, (isCondExp_gateCE p p' α e).trace, Complex.ofReal_one, one_mul]
  | region S => rw [winEv_winR, (isCondExp_regionCE p p' α S).trace, Complex.ofReal_one, one_mul]
  | smul _ _ ih => rw [win_ev_smul, trace_smul, ih, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  | add _ _ h1 h2 => rw [winEv_add_apply, trace_add, h1, h2, Complex.ofReal_add, add_mul]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, h1, h2, Complex.ofReal_mul, mul_assoc]

theorem GateMix.posSemidef (h : GateMix c a) {X : SecM} (hX : X.PosSemidef) : (winEv q p p' α a X).PosSemidef := by
  induction h generalizing X with
  | zero => simpa using PosSemidef.zero
  | one => simpa using hX
  | gate e => rw [winEv_winG]; exact (isCondExp_gateCE p p' α e).posSemidef _ hX
  | region S => rw [winEv_winR]; exact (isCondExp_regionCE p p' α S).posSemidef _ hX
  | smul ht _ ih => rw [win_ev_smul]; exact (ih hX).smul (Complex.zero_le_real.mpr ht)
  | add _ _ h1 h2 => rw [winEv_add_apply]; exact (h1 hX).add (h2 hX)
  | mul _ _ h1 h2 => rw [winEv_mul_apply]; exact h1 (h2 hX)

theorem GateMix.map_one (h : GateMix c a) : winEv q p p' α a (1 : SecM) = (c : ℂ) • 1 := by
  induction h with
  | zero => simp
  | one => simp
  | gate e => rw [winEv_winG, (isCondExp_gateCE p p' α e).map_one, Complex.ofReal_one, one_smul]
  | region S => rw [winEv_winR, (isCondExp_regionCE p p' α S).map_one, Complex.ofReal_one, one_smul]
  | smul _ _ ih => rw [win_ev_smul, ih, smul_smul, Complex.ofReal_mul]
  | add _ _ h1 h2 => rw [winEv_add_apply, h1, h2, Complex.ofReal_add, add_smul]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, h2, LinearMap.map_smul, h1, smul_smul, Complex.ofReal_mul, mul_comm]

theorem GateMix.re_trace (h : GateMix c a) (X : SecM) : (winEv q p p' α a X).trace.re = c * X.trace.re := by
  rw [h.trace, Complex.re_ofReal_mul]

/-- The trace dual of a mixture is again a mixture of the same mass, the same in all sectors. -/
theorem GateMix.exists_dual (h : GateMix c a) : ∃ a' : WinAlg n, GateMix c a' ∧
    ∀ (q p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      (winEv q p p' α a X * Y).trace = (X * winEv q p p' α a' Y).trace := by
  induction h with
  | zero => exact ⟨0, .zero, fun q p p' α _ _ X Y => by simp⟩
  | one => exact ⟨1, .one, fun q p p' α _ _ X Y => by simp⟩
  | gate e =>
    exact ⟨winG e, .gate e, fun q p p' α _ _ X Y => by
      rw [winEv_winG]; exact (isCondExp_gateCE p p' α e).trace_mul X Y⟩
  | region S =>
    exact ⟨winR S, .region S, fun q p p' α _ _ X Y => by
      rw [winEv_winR]; exact (isCondExp_regionCE p p' α S).trace_mul X Y⟩
  | @smul t _ _ ht _ ih =>
    obtain ⟨a', ha', hd⟩ := ih
    exact ⟨t • a', ha'.smul ht, fun q p p' α _ _ X Y => by
      rw [win_ev_smul, win_ev_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, hd]⟩
  | add _ _ h1 h2 =>
    obtain ⟨a1, ha1, hd1⟩ := h1
    obtain ⟨a2, ha2, hd2⟩ := h2
    exact ⟨a1 + a2, ha1.add ha2, fun q p p' α _ _ X Y => by
      rw [winEv_add_apply, winEv_add_apply, Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, hd1, hd2]⟩
  | mul _ _ h1 h2 =>
    obtain ⟨a1, ha1, hd1⟩ := h1
    obtain ⟨a2, ha2, hd2⟩ := h2
    exact ⟨a2 * a1, (ha2.mul ha1).congr (mul_comm _ _), fun q p p' α _ _ X Y => by
      rw [winEv_mul_apply, winEv_mul_apply, hd1, hd2]⟩

end Pos

section Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ Λ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {δ c : ℝ}

/-- The error on a positive semidefinite input of trace `c`. -/
theorem MapErr.of_trace (h : MapErr Λ Λ' δ) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (hc : X.trace.re = c)
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * Λ X).trace.re - (M * Λ' X).trace.re| ≤ c * δ := by
  obtain ⟨hre, him⟩ := Complex.le_def.mp hX.trace_nonneg
  have hc0 : 0 ≤ c := by simpa [hc] using hre
  rcases hc0.eq_or_lt with h0 | hpos
  · have hX0 : X = 0 := hX.trace_eq_zero_iff.mp (Complex.ext (by simp [hc, ← h0]) (by simpa using him.symm))
    simp [hX0, ← h0]
  · have h1 := h (((c⁻¹ : ℝ) : ℂ) • X) ⟨hX.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)), by
      rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hc, inv_mul_cancel₀ hpos.ne']⟩ M hM hM1
    simp only [LinearMap.map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
    rwa [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos] at h1

end Scale

section X1

theorem aFwdLe_of_winErr {w : Edge n → ℝ} (_hw : IsProbW w) {T : ℕ} {ε : ℝ}
    (h : WinErr q k (winAvg w ^ T) winE ε) : AFwdLe (iidLawW n q w T) k ε := by
  intro p p' hp α Ω _ _ _ t
  classical
  have h0 := h p p' hp α t.ρ ⟨t.ρ_psd, by rw [t.ρ_trace, Complex.one_re]⟩
  rw [winEv_winAvg_pow, winEv_winE] at h0
  unfold parErr tv
  simp only [iidLawW_parProb, haarLaw_parProb]
  set d : Ω → ℝ := fun o => (t.M o * annChanW p p' α w T t.ρ).trace.re - (t.M o * haarCE p p' α t.ρ).trace.re with hd
  have key : ∀ s : Finset Ω, |∑ o ∈ s, d o| ≤ ε := by
    intro s
    have h1 := h0 (∑ o ∈ s, t.M o) (posSemidef_sum s fun o _ => t.M_psd o) (by
      rw [← t.M_sum, ← Finset.sum_add_sum_compl s, add_sub_cancel_left]
      exact posSemidef_sum _ fun o _ => t.M_psd o)
    simpa only [Matrix.sum_mul, trace_sum, Complex.re_sum, ← Finset.sum_sub_distrib] using h1
  have h1 := key (Finset.univ.filter fun o => 0 ≤ d o)
  have h2 := key (Finset.univ.filter fun o => ¬ 0 ≤ d o)
  have h3 : ∑ o, |d o| = (∑ o ∈ Finset.univ.filter (fun o => 0 ≤ d o), d o) -
      ∑ o ∈ Finset.univ.filter (fun o => ¬ 0 ≤ d o), d o := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ d o), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun o ho => ?_) (Finset.sum_congr rfl fun o ho => ?_)
    · exact abs_of_nonneg (Finset.mem_filter.1 ho).2
    · exact abs_of_neg (not_le.1 (Finset.mem_filter.1 ho).2)
  show (1 / 2 : ℝ) * ∑ o, |d o| ≤ ε
  rw [h3]
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

end X1

end StrongKDesign

end
