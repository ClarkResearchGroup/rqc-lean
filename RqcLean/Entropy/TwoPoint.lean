import RqcLean.Entropy.WeightedKlein
import RqcLean.Entropy.PatternCE

/-!
# Two-point bounds for a pattern conditional expectation

Let `E` be a conditional expectation and `Q` a family of commuting projections with pattern conditional expectation
`patCE E Q` (`RqcLean/Entropy/PatternCE.lean`), coefficients `a_s = patCoeff E Q s ρ` and weights `E(P_s)`. The
**prior bounds** (`PriorBounds E Q x t`) say that for every pattern `s` and member `b` paired in `s` (`s b = false`),
the paired pattern carries between `t` and `x` of the weight of the two patterns `s`, `s[b ↦ true]`, and the pair-free
one at least `1 − x`. Under them, for one and for two members, the relative entropy of `τ = patCE E Q ρ` (cut
down by a projection `R ∈ Fix E` that commutes with the family) to `E τ` is bounded by the Jensen–Shannon
divergences of the *two-point* pairs `P_s a_s`, `P_s a_{s[b ↦ true]}`, and by `log(1/t)` times the trace.

The proofs work with traces of weights against the integrand `f(a, m) = a (log a − log m) − a + m` (`drelDens`):
`D(τ‖E τ) ≤ D̃(τ‖m) = Σ_s re tr(E(P_s) f(a_s, m))` for every `m ≻ 0` in `Fix E` (`PatData.Drel_le_sum_patW`),
and the compensation identity `Σ_i tr(w_i f(a_i, m)) = Σ_i tr(w_i f(a_i, b)) + tr(W f(b, m))` for `W = Σ_i w_i`,
`W b = Σ_i w_i a_i` (`re_trace_drelDens_split`) takes the place of a tower of conditional expectations. The weights
are central elements of `Fix E` (`IsCentralFixed`). The cut by `R` is handled by padding the coefficients with
`1 − R`.

## Main results

* `PriorBounds`: the prior bounds of a family over `E`.
* `PriorBounds.Drel_one_le`, `PriorBounds.Drel_one_le_log`: one member,
  `D(R τ R‖E(R τ R)) ≤ (2/t) JS(R P_z a_z R, R P_z a_Q R)` and `≤ log(1/t) tr(R ρ R)`.
* `PriorBounds.Drel_two_le`, `PriorBounds.Drel_two_le_log`: two members, with the constant `2(1 + 8x/t)/t` in front
  of the sum of the two-point terms, and `2 log(1/t) tr(R ρ R)`.
* Tools: `drelU_sum_patProj_mul` (`D̃` of a pattern-diagonal matrix), `re_trace_drelDens_split` (compensation
  identity), `re_trace_drelDens_pair_le` (one weighted pair), `qjs_le_two_mul_add` (squared triangle inequality),
  `PatData.Drel_proj_patCE_le_log` (the logarithmic bound for weights `E(P_s) ⪰ d`).
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Prior bounds -/

/-- Prior bounds of a family over `E`: for every pattern and every member `b` paired in it, the paired pattern
carries between `t` and `x` of the two patterns that differ only at `b`; the pair-free one at least `1 − x`. -/
structure PriorBounds (E : Mat →ₗ[ℂ] Mat) {M : ℕ} (Q : Fin M → Mat) (x t : ℝ) : Prop where
  pat : PatData E Q
  lo : ∀ s b, s b = false →
    (E (patProj Q s) - (t : ℂ) • E (patProj Q s + patProj Q (Function.update s b true))).PosSemidef
  hi : ∀ s b, s b = false →
    ((x : ℂ) • E (patProj Q s + patProj Q (Function.update s b true)) - E (patProj Q s)).PosSemidef
  hiQ : ∀ s b, s b = false →
    (E (patProj Q (Function.update s b true)) -
      ((1 - x : ℝ) : ℂ) • E (patProj Q s + patProj Q (Function.update s b true))).PosSemidef
  t_pos : 0 < t
  t_le : t ≤ x
  x_le : x ≤ 1 / 2

/-! ## Order helpers -/

omit [Fintype ι] [DecidableEq ι] in
theorem posSemidef_ofReal_smul {A : Mat} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  rw [Complex.coe_smul]
  exact posSemidef_real_smul hA hc

omit [Fintype ι] [DecidableEq ι] in
theorem posDef_ofReal_smul {A : Mat} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) : ((c : ℂ) • A).PosDef := by
  rw [Complex.coe_smul]
  exact hA.smul hc

omit [Fintype ι] [DecidableEq ι] in
/-- `(c/t) A − c B ⪰ 0` from `A − t B ⪰ 0` (`t > 0`, `c ≥ 0`). -/
theorem posSemidef_div_smul_sub {A B : Mat} {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (h : (A - (t : ℂ) • B).PosSemidef) : (((c / t : ℝ) : ℂ) • A - (c : ℂ) • B).PosSemidef := by
  have e : ((c / t : ℝ) : ℂ) • A - (c : ℂ) • B = ((c / t : ℝ) : ℂ) • (A - (t : ℂ) • B) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ c ht.ne']
  rw [e]
  exact posSemidef_ofReal_smul h (div_nonneg hc ht.le)

omit [Fintype ι] [DecidableEq ι] in
/-- `t⁻¹ W_F − W_T ⪰ 0` from `W_F − t (W_F + W_T) ⪰ 0` and `W_F ⪰ 0`. -/
theorem posSemidef_inv_smul_sub {WF WT : Mat} {t : ℝ} (ht : 0 < t) (hWF : WF.PosSemidef)
    (h : (WF - (t : ℂ) • (WF + WT)).PosSemidef) : (((t⁻¹ : ℝ) : ℂ) • WF - WT).PosSemidef := by
  have e : ((t⁻¹ : ℝ) : ℂ) • WF - WT = ((t⁻¹ : ℝ) : ℂ) • (WF - (t : ℂ) • (WF + WT)) + WF := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one, one_smul]
    abel
  rw [e]
  exact (posSemidef_ofReal_smul h (inv_nonneg.2 ht.le)).add hWF

omit [Fintype ι] [DecidableEq ι] in
/-- `A − c' B ⪰ 0`, `B ⪰ 0` and `c ≤ c'` give `A − c B ⪰ 0`. -/
theorem posSemidef_sub_smul_of_le {A B : Mat} {c c' : ℝ} (h : (A - (c' : ℂ) • B).PosSemidef)
    (hB : B.PosSemidef) (hcc : c ≤ c') : (A - (c : ℂ) • B).PosSemidef := by
  have e : A - (c : ℂ) • B = (A - (c' : ℂ) • B) + ((c' - c : ℝ) : ℂ) • B := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  rw [e]
  exact h.add (posSemidef_ofReal_smul hB (sub_nonneg.2 hcc))

/-- `Z ≤ A` if `Z ≤ A + B ε` for all `0 < ε < 1/2` (`B ≥ 0`). -/
theorem le_of_forall_lt_half_le_add_mul {Z A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → Z ≤ A + B * ε) : Z ≤ A := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hB1 : 0 < B + 1 := by linarith
  have hε0 : 0 < min (1 / 4 : ℝ) (δ / (B + 1)) := lt_min (by norm_num) (div_pos hδ hB1)
  have hε1 : min (1 / 4 : ℝ) (δ / (B + 1)) < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε2 : min (1 / 4 : ℝ) (δ / (B + 1)) * (B + 1) ≤ δ := (le_div_iff₀ hB1).mp (min_le_right _ _)
  have h1 := h _ hε0 hε1
  nlinarith

/-! ## Central elements of the fixed algebra -/

/-- `W` is fixed by `E` and commutes with every fixed point of `E` (a central element of `Fix E`). -/
structure IsCentralFixed (E : Mat →ₗ[ℂ] Mat) (W : Mat) : Prop where
  fixed : E W = W
  comm : ∀ c, E c = c → Commute W c

/-- The product of two fixed points of a conditional expectation is a fixed point. -/
theorem IsCondExp.map_mul_fixed_of_fixed {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {A B : Mat} (hA : E A = A)
    (hB : E B = B) : E (A * B) = A * B := by
  have h1 := hE.map_mul_mul_of_fixed hA hB 1
  rwa [Matrix.mul_one, hE.map_one, Matrix.mul_one] at h1

namespace IsCentralFixed

theorem add {E : Mat →ₗ[ℂ] Mat} {W W' : Mat} (h : IsCentralFixed E W) (h' : IsCentralFixed E W') :
    IsCentralFixed E (W + W') :=
  ⟨by rw [map_add, h.fixed, h'.fixed], fun c hc => (h.comm c hc).add_left (h'.comm c hc)⟩

omit [DecidableEq ι] in
theorem sub {E : Mat →ₗ[ℂ] Mat} {W W' : Mat} (h : IsCentralFixed E W) (h' : IsCentralFixed E W') :
    IsCentralFixed E (W - W') :=
  ⟨by rw [map_sub, h.fixed, h'.fixed], fun c hc => (h.comm c hc).sub_left (h'.comm c hc)⟩

theorem smul {E : Mat →ₗ[ℂ] Mat} {W : Mat} (h : IsCentralFixed E W) (r : ℂ) : IsCentralFixed E (r • W) :=
  ⟨by rw [map_smul, h.fixed], fun c hc => (h.comm c hc).smul_left r⟩

theorem mul {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {W W' : Mat} (h : IsCentralFixed E W)
    (h' : IsCentralFixed E W') :
    IsCentralFixed E (W * W') :=
  ⟨hE.map_mul_fixed_of_fixed h.fixed h'.fixed, fun c hc => (h.comm c hc).mul_left (h'.comm c hc)⟩

theorem smul_one {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (r : ℂ) : IsCentralFixed E (r • (1 : Mat)) :=
  ⟨by rw [map_smul, hE.map_one], fun c _ => (Commute.one_left c).smul_left r⟩

theorem inv {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {W : Mat} (h : IsCentralFixed E W) (hW : W.PosDef) :
    IsCentralFixed E W⁻¹ := by
  have hu : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  refine ⟨?_, fun c hc => commute_nonsing_inv_left_of_commute hu (h.comm c hc)⟩
  have h1 := hE.mul_right W⁻¹ W
  rw [h.fixed, Matrix.nonsing_inv_mul W hu, hE.map_one] at h1
  exact (Matrix.inv_eq_left_inv h1.symm).symm

end IsCentralFixed

/-- The weights `E(P_s)` are central in `Fix E`. -/
theorem PatData.isCentralFixed_patW {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    (s : Fin M → Bool) : IsCentralFixed E (E (patProj Q s)) :=
  ⟨h.ce.idem _, fun _ hc => h.commute_patW s hc⟩

/-! ## The unnormalized relative entropy of a pattern-diagonal matrix -/

/-- **`D̃` of a pattern-diagonal matrix**: `D̃(Σ_s P_s a_s‖y) = Σ_s re tr(P_s f(a_s, y))` for Hermitian `a_s`
commuting with the family and any `y`. -/
theorem drelU_sum_patProj_mul {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) {a : (Fin M → Bool) → Mat}
    (ha : ∀ s, (a s).IsHermitian) (hac : ∀ s b, Commute (a s) (Q b)) (y : Mat) :
    drelU (∑ s, patProj Q s * a s) y = ∑ s, (patProj Q s * drelDens (a s) y).trace.re := by
  have hτQ : ∀ b, Commute (∑ s, patProj Q s * a s) (Q b) := fun b =>
    Commute.sum_left _ _ _ fun s _ => (commute_patProj (fun c => hQ.comm b c) s).symm.mul_left (hac s b)
  have hτh : (∑ s, patProj Q s * a s).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [conjTranspose_mul, (ha s).eq, hQ.conjTranspose_patProj s]
    exact (commute_patProj (hac s) s).eq
  have hPτ : ∀ s, patProj Q s * ∑ t, patProj Q t * a t = patProj Q s * a s := fun s => by
    rw [Matrix.mul_sum, Finset.sum_eq_single s]
    · rw [← Matrix.mul_assoc, hQ.patProj_mul_self s]
    · intro t _ hts
      rw [← Matrix.mul_assoc, hQ.patProj_mul_of_ne (Ne.symm hts), Matrix.zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ s) hn
  have hlog : ∀ s, patProj Q s * mlog (∑ t, patProj Q t * a t) = patProj Q s * mlog (a s) := fun s => by
    have hP := hQ.conjTranspose_patProj s
    have hPP := hQ.patProj_mul_self s
    rw [← mlog_proj_mul hP hPP hτh (commute_patProj hτQ s).symm, hPτ s,
      mlog_proj_mul hP hPP (ha s) (commute_patProj (hac s) s).symm]
  have e1 : ∑ s, (patProj Q s * a s * (mlog (a s) - mlog y)).trace.re =
      ((∑ t, patProj Q t * a t) * (mlog (∑ t, patProj Q t * a t) - mlog y)).trace.re := by
    rw [Finset.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have key : ∀ L : Mat, patProj Q s * a s * (L - mlog y) = a s * (patProj Q s * L - patProj Q s * mlog y) :=
      fun L => by rw [← (commute_patProj (hac s) s).eq, Matrix.mul_assoc, Matrix.mul_sub (patProj Q s)]
    rw [key, key, hlog s]
  have e2 : ∑ s, (patProj Q s * a s).trace.re = (∑ t, patProj Q t * a t).trace.re := by
    rw [trace_sum, Complex.re_sum]
  have e3 : ∑ s, (patProj Q s * y).trace.re = y.trace.re := by
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, sum_patProj, Matrix.one_mul]
  simp only [re_trace_mul_drelDens]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3]
  rfl

/-- `D(τ‖E τ) ≤ D̃(τ‖m)` for `τ, m ≻ 0` and `m` fixed by `E`. -/
theorem IsCondExp.Drel_le_drelU {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {τ m : Mat} (hτ : τ.PosDef)
    (hm : m.PosDef) (hEm : E m = m) : Drel τ (E τ) ≤ drelU τ m := by
  have h := hE.drelU_chain τ hEm
  have h0 := drelU_nonneg (hE.posDef hτ) hm
  linarith

/-- `re tr(P f(x, y)) = re tr(E(P) f(x, y))` for fixed points `x, y` of `E`. -/
theorem IsCondExp.re_trace_mul_drelDens_map {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (P : Mat) {x y : Mat}
    (hx : E x = x) (hy : E y = y) : (P * drelDens x y).trace.re = (E P * drelDens x y).trace.re := by
  rw [hE.trace_mul, hE.drelDens_mem hx hy]

/-- **The weighted bound**: `D(τ‖E τ) ≤ Σ_s re tr(E(P_s) f(a_s, m))` for `τ = Σ_s P_s a_s ≻ 0`,
`a_s ≻ 0` in `Fix E` and `m ≻ 0` in `Fix E`. -/
theorem PatData.Drel_le_sum_patW {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    {a : (Fin M → Bool) → Mat} (ha : ∀ s, (a s).PosDef) (haE : ∀ s, E (a s) = a s)
    (hτ : (∑ s, patProj Q s * a s).PosDef) {m : Mat} (hm : m.PosDef) (hEm : E m = m) :
    Drel (∑ s, patProj Q s * a s) (E (∑ s, patProj Q s * a s)) ≤
      ∑ s, (E (patProj Q s) * drelDens (a s) m).trace.re := by
  have h1 := h.ce.Drel_le_drelU hτ hm hEm
  rw [drelU_sum_patProj_mul h.fam (fun s => (ha s).isHermitian) (fun s b => h.commute_Q_of_fixed b (haE s))
    m] at h1
  refine h1.trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  exact h.ce.re_trace_mul_drelDens_map _ (haE s) hEm

/-- `JS(P_s x, P_s y) = JS(E(P_s) x, E(P_s) y)` for fixed points `x, y ≻ 0`. -/
theorem PatData.qjs_patProj_mul {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    (s : Fin M → Bool) {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) (hxE : E x = x) (hyE : E y = y) :
    qjs (patProj Q s * x) (patProj Q s * y) = qjs (E (patProj Q s) * x) (E (patProj Q s) * y) :=
  h.ce.qjs_proj_mul (h.fam.conjTranspose_patProj s) (h.fam.patProj_mul_self s)
    (fun X => (h.commute_fixed s (h.ce.idem X)).eq.symm) (h.pd s) hx hy hxE hyE

/-! ## Weighted inequalities -/

/-- **Compensation identity**: for `w₁ + w₂ = W` and `w₁ a₁ + w₂ a₂ = W b`,
`tr(w₁ f(a₁, m)) + tr(w₂ f(a₂, m)) = tr(w₁ f(a₁, b)) + tr(w₂ f(a₂, b)) + tr(W f(b, m))`. -/
theorem re_trace_drelDens_split {w₁ w₂ W a₁ a₂ b m : Mat} (hW : w₁ + w₂ = W)
    (hb : w₁ * a₁ + w₂ * a₂ = W * b) :
    (w₁ * drelDens a₁ m).trace.re + (w₂ * drelDens a₂ m).trace.re =
      (w₁ * drelDens a₁ b).trace.re + (w₂ * drelDens a₂ b).trace.re + (W * drelDens b m).trace.re := by
  have f1 : ∀ w a : Mat, (w * a * (mlog a - mlog m)).trace.re =
      (w * a * (mlog a - mlog b)).trace.re + (w * a * (mlog b - mlog m)).trace.re := fun w a => by
    rw [← Complex.add_re, ← trace_add, ← Matrix.mul_add, sub_add_sub_cancel]
  have f2 : (w₁ * a₁ * (mlog b - mlog m)).trace.re + (w₂ * a₂ * (mlog b - mlog m)).trace.re =
      (W * b * (mlog b - mlog m)).trace.re := by
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, hb]
  have f3 : ∀ y : Mat, (w₁ * y).trace.re + (w₂ * y).trace.re = (W * y).trace.re := fun y => by
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, hW]
  simp only [re_trace_mul_drelDens]
  rw [f1 w₁ a₁, f1 w₂ a₂]
  linarith [f2, f3 m, f3 b]

/-- **One weighted pair**: for weights `W_T`, `W_F ≻ 0` commuting with `a_T, a_F ≻ 0` and `W_T ≤ t⁻¹ W_F`,
`tr(W_T f(a_T, m)) + tr(W_F f(a_F, m)) ≤ (2/t) JS(W_F a_F, W_F a_T)`, `m = ½(a_F + a_T)`. -/
theorem re_trace_drelDens_pair_le {WT WF aT aF : Mat} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hWF : WF.PosDef) (hT : aT.PosDef) (hF : aF.PosDef) (hTT : Commute WT aT)
    (hTF : Commute WT aF) (hFT : Commute WF aT) (hFF : Commute WF aF)
    (hle : (((t⁻¹ : ℝ) : ℂ) • WF - WT).PosSemidef) :
    (WT * drelDens aT ((1 / 2 : ℂ) • (aF + aT))).trace.re +
        (WF * drelDens aF ((1 / 2 : ℂ) • (aF + aT))).trace.re ≤
      2 / t * qjs (WF * aF) (WF * aT) := by
  have hm := posDef_half_smul_add hF hT
  have hcm : ∀ C : Mat, Commute C aF → Commute C aT → Commute C ((1 / 2 : ℂ) • (aF + aT)) :=
    fun C h1 h2 => (h1.add_right h2).smul_right _
  have h1 := re_trace_mul_drelDens_nonneg hle hT hm ((hFT.smul_left _).sub_left hTT)
    (hcm _ ((hFF.smul_left _).sub_left hTF) ((hFT.smul_left _).sub_left hTT))
  have ht' : (0 : ℝ) ≤ t⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ ht).2 ht1)
  have h2 := re_trace_mul_drelDens_nonneg (posSemidef_ofReal_smul hWF.posSemidef ht') hF hm
    (hFF.smul_left _) (hcm _ (hFF.smul_left _) (hFT.smul_left _))
  rw [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h1
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h2
  rw [qjs_mul_of_commute hWF hF hT hFF hFT, Matrix.mul_add, trace_add, Complex.add_re]
  have e : ∀ z w : ℝ, 2 / t * ((z + w) / 2) = t⁻¹ * z + t⁻¹ * w := fun z w => by ring
  rw [e]
  nlinarith [h1, h2]

/-- **Squared triangle inequality**: `JS(A, C) ≤ 2 JS(A, B) + 2 JS(B, C)` for positive definite `A, B, C`. -/
theorem qjs_le_two_mul_add {A B C : Mat} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    qjs A C ≤ 2 * qjs A B + 2 * qjs B C := by
  have h := sqrt_qjs_triangle hA hB hC
  have h1 := Real.sq_sqrt (qjs_nonneg_of_posDef hA hB)
  have h2 := Real.sq_sqrt (qjs_nonneg_of_posDef hB hC)
  have h3 := Real.sq_sqrt (qjs_nonneg_of_posDef hA hC)
  have n1 := Real.sqrt_nonneg (qjs A B)
  have n2 := Real.sqrt_nonneg (qjs B C)
  have n3 := Real.sqrt_nonneg (qjs A C)
  nlinarith [sq_nonneg (√(qjs A B) - √(qjs B C)), mul_le_mul h h n3 (add_nonneg n1 n2)]

/-- A monotonicity step for central weights: `G ≤ k W` gives `JS(G a, G a') ≤ k JS(W a, W a')`. -/
theorem qjs_mul_le_of_central {E : Mat →ₗ[ℂ] Mat} {G W a a' : Mat} {k : ℝ} (hk : 0 < k)
    (hG : IsCentralFixed E G) (hW : IsCentralFixed E W) (hGpd : G.PosDef) (hWpd : W.PosDef)
    (hle : ((k : ℂ) • W - G).PosSemidef) (ha : a.PosDef) (ha' : a'.PosDef) (haE : E a = a)
    (ha'E : E a' = a') : qjs (G * a) (G * a') ≤ k * qjs (W * a) (W * a') := by
  have h := qjs_mul_mono hGpd (posDef_ofReal_smul hWpd hk) hle ha ha' (hG.comm a haE) (hG.comm a' ha'E)
    ((hW.comm a haE).smul_left _) ((hW.comm a' ha'E).smul_left _)
  rwa [Matrix.smul_mul, Matrix.smul_mul, qjs_smul_smul hk (posDef_mul_of_commute hWpd ha (hW.comm a haE))
    (posDef_mul_of_commute hWpd ha' (hW.comm a' ha'E))] at h

/-- A common summand is dropped and the rest is compared: `JS(G a + H c, G a' + H c) ≤ k JS(W a, W a')` for
`G ≤ k W` (all central). -/
theorem qjs_add_mul_le_of_central {E : Mat →ₗ[ℂ] Mat} {G H W a a' c : Mat} {k : ℝ} (hk : 0 < k)
    (hG : IsCentralFixed E G) (hH : IsCentralFixed E H) (hW : IsCentralFixed E W) (hGpd : G.PosDef)
    (hHpd : H.PosDef) (hWpd : W.PosDef) (hle : ((k : ℂ) • W - G).PosSemidef) (ha : a.PosDef) (ha' : a'.PosDef)
    (hc : c.PosDef) (haE : E a = a) (ha'E : E a' = a') (hcE : E c = c) :
    qjs (G * a + H * c) (G * a' + H * c) ≤ k * qjs (W * a) (W * a') := by
  have h := qjs_add_le (posDef_mul_of_commute hGpd ha (hG.comm a haE))
    (posDef_mul_of_commute hHpd hc (hH.comm c hcE)) (posDef_mul_of_commute hGpd ha' (hG.comm a' ha'E))
    (posDef_mul_of_commute hHpd hc (hH.comm c hcE))
  rw [qjs_self_eq_zero, add_zero] at h
  exact h.trans (qjs_mul_le_of_central hk hG hW hGpd hWpd hle ha ha' haE ha'E)

/-! ## The two-member estimate in weighted form -/

/-- The column comparison of the two-member estimate (the term `D(τ‖G₂ τ)` of the tower): for one value of the
second member, `tr(w_F f(a_F, M)) + tr(w_T f(a_T, M)) ≤ (2/t) JS(w_F a_F, w_F a_T) + tr(v f(b, M))`, where
`v = w_F + w_T` and `v b = w_F a_F + w_T a_T`. -/
theorem re_trace_col_le {E : Mat →ₗ[ℂ] Mat} {wF wT v b aF aT M : Mat} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hwF : IsCentralFixed E wF) (hwT : IsCentralFixed E wT) (hv : IsCentralFixed E v)
    (hwFpd : wF.PosDef) (hvpd : v.PosDef)
    (haF : aF.PosDef) (haT : aT.PosDef) (hb : b.PosDef) (haFE : E aF = aF) (haTE : E aT = aT) (hbE : E b = b)
    (hvw : wF + wT = v) (hvb : wF * aF + wT * aT = v * b)
    (hlo : (wF - (t : ℂ) • (wF + wT)).PosSemidef) :
    (wF * drelDens aF M).trace.re + (wT * drelDens aT M).trace.re ≤
      2 / t * qjs (wF * aF) (wF * aT) + (v * drelDens b M).trace.re := by
  have hmpd : ((1 / 2 : ℂ) • (aF + aT)).PosDef := posDef_half_smul_add haF haT
  have hmE : E ((1 / 2 : ℂ) • (aF + aT)) = (1 / 2 : ℂ) • (aF + aT) := by rw [map_smul, map_add, haFE, haTE]
  have c1 := re_trace_drelDens_split (m := M) hvw hvb
  have c2 := re_trace_drelDens_split (m := (1 / 2 : ℂ) • (aF + aT)) hvw hvb
  have n := re_trace_mul_drelDens_nonneg hvpd.posSemidef hb hmpd (hv.comm b hbE) (hv.comm _ hmE)
  have p := re_trace_drelDens_pair_le ht ht1 hwFpd haT haF (hwT.comm _ haTE)
    (hwT.comm _ haFE) (hwF.comm _ haTE) (hwF.comm _ haFE) (posSemidef_inv_smul_sub ht hwFpd.posSemidef hlo)
  linarith

/-- Second part of the two-member estimate: the column-`T` weights against the column-`F`
coefficients, `JS(v_F b', v_F b_T) ≤ 2 JS(w_{TF} a_{TF}, w_{TF} a_{TT}) + (x/t) JS(w_{FF} a_{FF}, w_{FF} a_{FT})`,
`b' = u_{TT} a_{TF} + u_{FT} a_{FF}`, `b_T = u_{TT} a_{TT} + u_{FT} a_{FT}`. -/
theorem qjs_col_le {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {vF wTF wFF uTT uFT aTF aTT aFF aFT : Mat}
    {x t : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (hv : IsCentralFixed E vF) (hwT : IsCentralFixed E wTF) (hwF : IsCentralFixed E wFF)
    (huTT : IsCentralFixed E uTT) (huFT : IsCentralFixed E uFT)
    (hvpd : vF.PosDef) (hwTpd : wTF.PosDef) (hwFpd : wFF.PosDef) (huTTpd : uTT.PosDef) (huFTpd : uFT.PosDef)
    (haTF : aTF.PosDef) (haTT : aTT.PosDef) (haFF : aFF.PosDef) (haFT : aFT.PosDef)
    (haTFE : E aTF = aTF) (haTTE : E aTT = aTT) (haFFE : E aFF = aFF) (haFTE : E aFT = aFT)
    (hsT : uTT + uFT = 1) (h2w : (((2 : ℝ) : ℂ) • wTF - vF).PosSemidef)
    (hxu : ((x : ℂ) • 1 - uFT).PosSemidef) (hlo : (wFF - (t : ℂ) • vF).PosSemidef) :
    qjs (vF * (uTT * aTF + uFT * aFF)) (vF * (uTT * aTT + uFT * aFT)) ≤
      2 * qjs (wTF * aTF) (wTF * aTT) + x / t * qjs (wFF * aFF) (wFF * aFT) := by
  have hx0 : 0 < x := lt_of_lt_of_le ht htx
  rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc vF uTT aTF, ← Matrix.mul_assoc vF uFT aFF,
    ← Matrix.mul_assoc vF uTT aTT, ← Matrix.mul_assoc vF uFT aFT]
  have hG1 := hv.mul hE huTT
  have hG2 := hv.mul hE huFT
  have hG1pd := posDef_mul_of_commute hvpd huTTpd (hv.comm _ huTT.fixed)
  have hG2pd := posDef_mul_of_commute hvpd huFTpd (hv.comm _ huFT.fixed)
  have hle1 : (((2 : ℝ) : ℂ) • wTF - vF * uTT).PosSemidef := by
    have e : ((2 : ℝ) : ℂ) • wTF - vF * uTT = (((2 : ℝ) : ℂ) • wTF - vF) + vF * uFT := by
      rw [show uTT = 1 - uFT from eq_sub_of_add_eq hsT, Matrix.mul_sub, Matrix.mul_one]
      abel
    rw [e]
    exact h2w.add hG2pd.posSemidef
  have hle2 : (((x / t : ℝ) : ℂ) • wFF - vF * uFT).PosSemidef := by
    have e : ((x / t : ℝ) : ℂ) • wFF - vF * uFT =
        (((x / t : ℝ) : ℂ) • wFF - (x : ℂ) • vF) + vF * ((x : ℂ) • 1 - uFT) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      abel
    rw [e]
    exact (posSemidef_div_smul_sub ht hx0.le hlo).add (posSemidef_mul_of_commute hvpd.posSemidef hxu
      (hv.comm _ ((IsCentralFixed.smul_one hE _).sub huFT).fixed))
  refine (qjs_add_le (posDef_mul_of_commute hG1pd haTF (hG1.comm _ haTFE))
    (posDef_mul_of_commute hG2pd haFF (hG2.comm _ haFFE)) (posDef_mul_of_commute hG1pd haTT (hG1.comm _ haTTE))
    (posDef_mul_of_commute hG2pd haFT (hG2.comm _ haFTE))).trans (add_le_add ?_ ?_)
  · exact qjs_mul_le_of_central two_pos hG1 hwT hG1pd hwTpd hle1 haTF haTT haTFE haTTE
  · exact qjs_mul_le_of_central (div_pos hx0 ht) hG2 hwF hG2pd hwFpd hle2 haFF haFT haFFE haFTE

/-- First part of the two-member estimate at a level `y` slightly above `x`:
`JS(v_F b_F, v_F b') ≤ 4 (y/t) JS(w_{FF} a_{FF}, w_{FF} a_{TF})`, `b_F = u_{TF} a_{TF} + u_{FF} a_{FF}`,
`b' = u_{TT} a_{TF} + u_{FT} a_{FF}`. -/
theorem qjs_two_col_le_of_lt {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {vF wFF uTF uFF uTT uFT aTF aFF : Mat}
    {t y : ℝ} (ht : 0 < t) (hy0 : 0 < y) (hy1 : y < 1)
    (hv : IsCentralFixed E vF) (hw : IsCentralFixed E wFF) (huFF : IsCentralFixed E uFF)
    (huFT : IsCentralFixed E uFT) (hvpd : vF.PosDef) (hwpd : wFF.PosDef) (huFFpd : uFF.PosDef)
    (huFTpd : uFT.PosDef) (hyFF : ((y : ℂ) • 1 - uFF).PosDef) (hyFT : ((y : ℂ) • 1 - uFT).PosDef)
    (hsF : uTF + uFF = 1) (hsT : uTT + uFT = 1) (hlo : (wFF - (t : ℂ) • vF).PosSemidef)
    (haTF : aTF.PosDef) (haFF : aFF.PosDef) (haTFE : E aTF = aTF) (haFFE : E aFF = aFF) :
    qjs (vF * (uTF * aTF + uFF * aFF)) (vF * (uTT * aTF + uFT * aFF)) ≤
      4 * (y / t) * qjs (wFF * aFF) (wFF * aTF) := by
  have h1y : (0 : ℝ) < 1 - y := by linarith
  have hyc : ∀ u, IsCentralFixed E u → IsCentralFixed E ((y : ℂ) • 1 - u) := fun u hu =>
    (IsCentralFixed.smul_one hE _).sub hu
  have hGF := hv.mul hE (hyc uFF huFF)
  have hGT := hv.mul hE (hyc uFT huFT)
  have hHF := hv.mul hE huFF
  have hHT := hv.mul hE huFT
  have hGFpd := posDef_mul_of_commute hvpd hyFF (hv.comm _ (hyc uFF huFF).fixed)
  have hGTpd := posDef_mul_of_commute hvpd hyFT (hv.comm _ (hyc uFT huFT).fixed)
  have hHFpd := posDef_mul_of_commute hvpd huFFpd (hv.comm _ huFF.fixed)
  have hHTpd := posDef_mul_of_commute hvpd huFTpd (hv.comm _ huFT.fixed)
  have hlek : ∀ u, u.PosDef → IsCentralFixed E u →
      (((y / t : ℝ) : ℂ) • wFF - vF * ((y : ℂ) • 1 - u)).PosSemidef := fun u hupd hu => by
    have e : ((y / t : ℝ) : ℂ) • wFF - vF * ((y : ℂ) • 1 - u) =
        (((y / t : ℝ) : ℂ) • wFF - (y : ℂ) • vF) + vF * u := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      abel
    rw [e]
    exact (posSemidef_div_smul_sub ht hy0.le hlo).add
      (posDef_mul_of_commute hvpd hupd (hv.comm u hu.fixed)).posSemidef
  have hCpd : (((1 - y : ℝ) : ℂ) • (vF * aTF)).PosDef :=
    posDef_ofReal_smul (posDef_mul_of_commute hvpd haTF (hv.comm _ haTFE)) h1y
  have eF : vF * (uTF * aTF + uFF * aFF) =
      (vF * ((y : ℂ) • 1 - uFF) * aTF + vF * uFF * aFF) + ((1 - y : ℝ) : ℂ) • (vF * aTF) := by
    rw [show uTF = 1 - uFF from eq_sub_of_add_eq hsF]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
    push_cast
    module
  have eT : vF * (uTT * aTF + uFT * aFF) =
      (vF * ((y : ℂ) • 1 - uFT) * aTF + vF * uFT * aFF) + ((1 - y : ℝ) : ℂ) • (vF * aTF) := by
    rw [show uTT = 1 - uFT from eq_sub_of_add_eq hsT]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
    push_cast
    module
  have hZ : vF * ((y : ℂ) • 1 - uFF) * aFF + vF * uFF * aFF =
      vF * ((y : ℂ) • 1 - uFT) * aFF + vF * uFT * aFF := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add, sub_add_cancel, sub_add_cancel]
  have pdXF : (vF * ((y : ℂ) • 1 - uFF) * aTF + vF * uFF * aFF).PosDef :=
    (posDef_mul_of_commute hGFpd haTF (hGF.comm _ haTFE)).add (posDef_mul_of_commute hHFpd haFF (hHF.comm _ haFFE))
  have pdXT : (vF * ((y : ℂ) • 1 - uFT) * aTF + vF * uFT * aFF).PosDef :=
    (posDef_mul_of_commute hGTpd haTF (hGT.comm _ haTFE)).add (posDef_mul_of_commute hHTpd haFF (hHT.comm _ haFFE))
  have pdZ : (vF * ((y : ℂ) • 1 - uFF) * aFF + vF * uFF * aFF).PosDef :=
    (posDef_mul_of_commute hGFpd haFF (hGF.comm _ haFFE)).add (posDef_mul_of_commute hHFpd haFF (hHF.comm _ haFFE))
  rw [eF, eT]
  have s1 := qjs_add_le pdXF hCpd pdXT hCpd
  rw [qjs_self_eq_zero, add_zero] at s1
  have s2 := qjs_le_two_mul_add pdXF pdZ pdXT
  have hyt : 0 < y / t := div_pos hy0 ht
  have q1 := qjs_add_mul_le_of_central hyt hGF hHF hw hGFpd hHFpd hwpd (hlek uFF huFFpd huFF) haTF haFF haFF
    haTFE haFFE haFFE
  have q2 := qjs_add_mul_le_of_central hyt hGT hHT hw hGTpd hHTpd hwpd (hlek uFT huFTpd huFT) haFF haTF haFF
    haFFE haTFE haFFE
  rw [← hZ] at q2
  rw [qjs_comm (wFF * aTF) (wFF * aFF)] at q1
  linarith

/-- First part of the two-member estimate: `JS(v_F b_F, v_F b') ≤ 4 (x/t) JS(w_{FF} a_{FF}, w_{FF} a_{TF})`
(the level `x` is reached as a limit of levels `x + ε`). -/
theorem qjs_two_col_le {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {vF wFF uTF uFF uTT uFT aTF aFF : Mat}
    {x t : ℝ} (ht : 0 < t) (htx : t ≤ x) (hx : x ≤ 1 / 2)
    (hv : IsCentralFixed E vF) (hw : IsCentralFixed E wFF) (huFF : IsCentralFixed E uFF)
    (huFT : IsCentralFixed E uFT) (hvpd : vF.PosDef) (hwpd : wFF.PosDef) (huFFpd : uFF.PosDef)
    (huFTpd : uFT.PosDef) (hxFF : ((x : ℂ) • 1 - uFF).PosSemidef) (hxFT : ((x : ℂ) • 1 - uFT).PosSemidef)
    (hsF : uTF + uFF = 1) (hsT : uTT + uFT = 1) (hlo : (wFF - (t : ℂ) • vF).PosSemidef)
    (haTF : aTF.PosDef) (haFF : aFF.PosDef) (haTFE : E aTF = aTF) (haFFE : E aFF = aFF) :
    qjs (vF * (uTF * aTF + uFF * aFF)) (vF * (uTT * aTF + uFT * aFF)) ≤
      4 * (x / t) * qjs (wFF * aFF) (wFF * aTF) := by
  have hT0 : 0 ≤ qjs (wFF * aFF) (wFF * aTF) :=
    qjs_nonneg_of_posDef (posDef_mul_of_commute hwpd haFF (hw.comm _ haFFE))
      (posDef_mul_of_commute hwpd haTF (hw.comm _ haTFE))
  refine le_of_forall_lt_half_le_add_mul (B := 4 * qjs (wFF * aFF) (wFF * aTF) / t)
    (div_nonneg (by linarith) ht.le) fun ε hε hε2 => ?_
  have hy : ∀ u : Mat, ((x : ℂ) • 1 - u).PosSemidef → (((x + ε : ℝ) : ℂ) • 1 - u).PosDef :=
      fun u hu => by
    have e : ((x + ε : ℝ) : ℂ) • (1 : Mat) - u = ((ε : ℝ) : ℂ) • 1 + ((x : ℂ) • 1 - u) := by
      rw [Complex.ofReal_add, add_smul]
      abel
    rw [e]
    exact (posDef_ofReal_smul PosDef.one hε).add_posSemidef hu
  have h := qjs_two_col_le_of_lt hE ht (by linarith) (by linarith) hv hw huFF huFT hvpd hwpd huFFpd huFTpd
    (hy uFF hxFF) (hy uFT hxFT) hsF hsT hlo haTF haFF haTFE haFFE
  calc _ ≤ 4 * ((x + ε) / t) * qjs (wFF * aFF) (wFF * aTF) := h
    _ = 4 * (x / t) * qjs (wFF * aFF) (wFF * aTF) + 4 * qjs (wFF * aFF) (wFF * aTF) / t * ε := by ring

/-- **The two-member estimate in weighted form**, given the conditional weights `u_{ij}` (`w_{ij} = v_j u_{ij}`,
`v_j = w_{Fj} + w_{Tj}`) and the column coefficients `b_j = u_{Tj} a_{Tj} + u_{Fj} a_{Fj}`. -/
theorem two_cell_core {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {w u a : Bool → Bool → Mat} {v b : Bool → Mat}
    {x t : ℝ} (ht : 0 < t) (htx : t ≤ x) (hx : x ≤ 1 / 2)
    (hw : ∀ i j, IsCentralFixed E (w i j)) (hwpd : ∀ i j, (w i j).PosDef)
    (hv : ∀ j, IsCentralFixed E (v j)) (hvpd : ∀ j, (v j).PosDef) (hvw : ∀ j, v j = w false j + w true j)
    (hu : ∀ i j, IsCentralFixed E (u i j)) (hupd : ∀ i j, (u i j).PosDef) (hwu : ∀ i j, w i j = v j * u i j)
    (hu1 : ∀ j, u true j + u false j = 1)
    (ha : ∀ i j, (a i j).PosDef) (haE : ∀ i j, E (a i j) = a i j)
    (hb : ∀ j, b j = u true j * a true j + u false j * a false j)
    (hlo0 : ∀ j, (w false j - (t : ℂ) • (w false j + w true j)).PosSemidef)
    (hlo1 : ∀ i, (w i false - (t : ℂ) • (w i false + w i true)).PosSemidef)
    (hux : ∀ j, ((x : ℂ) • 1 - u false j).PosSemidef)
    (hhiQ : (w true false - ((1 - x : ℝ) : ℂ) • (w false false + w true false)).PosSemidef) :
    (w false false * drelDens (a false false) ((1 / 2 : ℂ) • (b false + b true))).trace.re +
        (w false true * drelDens (a false true) ((1 / 2 : ℂ) • (b false + b true))).trace.re +
      ((w true false * drelDens (a true false) ((1 / 2 : ℂ) • (b false + b true))).trace.re +
        (w true true * drelDens (a true true) ((1 / 2 : ℂ) • (b false + b true))).trace.re) ≤
      2 * (1 + 8 * (x / t)) / t *
        (qjs (w false false * a false false) (w false false * a true false) +
          qjs (w false false * a false false) (w false false * a false true) +
          qjs (w false true * a false true) (w false true * a true true) +
          qjs (w true false * a true false) (w true false * a true true)) := by
  have ht1 : t ≤ 1 := by linarith
  have hpd : ∀ i j, (w i j * a i j).PosDef := fun i j =>
    posDef_mul_of_commute (hwpd i j) (ha i j) ((hw i j).comm _ (haE i j))
  have hpd' : ∀ i j i' j', (w i j * a i' j').PosDef := fun i j i' j' =>
    posDef_mul_of_commute (hwpd i j) (ha i' j') ((hw i j).comm _ (haE i' j'))
  have hbpd : ∀ j, (b j).PosDef := fun j => by
    rw [hb j]
    exact (posDef_mul_of_commute (hupd true j) (ha true j) ((hu true j).comm _ (haE true j))).add
      (posDef_mul_of_commute (hupd false j) (ha false j) ((hu false j).comm _ (haE false j)))
  have hbE : ∀ j, E (b j) = b j := fun j => by
    rw [hb j, map_add, hE.map_mul_fixed_of_fixed (hu true j).fixed (haE true j),
      hE.map_mul_fixed_of_fixed (hu false j).fixed (haE false j)]
  have hvb : ∀ j, w false j * a false j + w true j * a true j = v j * b j := fun j => by
    rw [hb j, hwu false j, hwu true j]
    simp only [Matrix.mul_add, Matrix.mul_assoc]
    abel
  have colF := re_trace_col_le (M := (1 / 2 : ℂ) • (b false + b true)) ht ht1 (hw false false) (hw true false)
    (hv false) (hwpd false false) (hvpd false) (ha false false) (ha true false) (hbpd false)
    (haE false false) (haE true false) (hbE false) (hvw false).symm (hvb false) (hlo0 false)
  have colT := re_trace_col_le (M := (1 / 2 : ℂ) • (b false + b true)) ht ht1 (hw false true) (hw true true)
    (hv true) (hwpd false true) (hvpd true) (ha false true) (ha true true) (hbpd true)
    (haE false true) (haE true true) (hbE true) (hvw true).symm (hvb true) (hlo0 true)
  have hloB : (v false - (t : ℂ) • (v false + v true)).PosSemidef := by
    have e : v false - (t : ℂ) • (v false + v true) =
        (w false false - (t : ℂ) • (w false false + w false true)) +
          (w true false - (t : ℂ) • (w true false + w true true)) := by
      rw [hvw false, hvw true]
      simp only [smul_add]
      abel
    rw [e]
    exact (hlo1 false).add (hlo1 true)
  have pB := re_trace_drelDens_pair_le ht ht1 (hvpd false) (hbpd true) (hbpd false)
    ((hv true).comm _ (hbE true)) ((hv true).comm _ (hbE false)) ((hv false).comm _ (hbE true))
    ((hv false).comm _ (hbE false)) (posSemidef_inv_smul_sub ht (hvpd false).posSemidef hloB)
  have hbp : (u true true * a true false + u false true * a false false).PosDef :=
    (posDef_mul_of_commute (hupd true true) (ha true false) ((hu true true).comm _ (haE true false))).add
      (posDef_mul_of_commute (hupd false true) (ha false false) ((hu false true).comm _ (haE false false)))
  have hbpE : E (u true true * a true false + u false true * a false false) =
      u true true * a true false + u false true * a false false := by
    rw [map_add, hE.map_mul_fixed_of_fixed (hu true true).fixed (haE true false),
      hE.map_mul_fixed_of_fixed (hu false true).fixed (haE false false)]
  have hvbpd : ∀ c : Mat, c.PosDef → E c = c → (v false * c).PosDef := fun c hc hcE =>
    posDef_mul_of_commute (hvpd false) hc ((hv false).comm _ hcE)
  have tri := qjs_le_two_mul_add (hvbpd _ (hbpd false) (hbE false)) (hvbpd _ hbp hbpE)
    (hvbpd _ (hbpd true) (hbE true))
  have hlo' : (w false false - (t : ℂ) • v false).PosSemidef := by
    have h0 := hlo0 false
    rwa [← hvw false] at h0
  have h2w : (((2 : ℝ) : ℂ) • w true false - v false).PosSemidef := by
    have hq := hhiQ
    rw [← hvw false] at hq
    have e : ((2 : ℝ) : ℂ) • w true false - v false =
        ((2 : ℝ) : ℂ) • (w true false - ((1 - x : ℝ) : ℂ) • v false) +
          ((1 - 2 * x : ℝ) : ℂ) • v false := by
      rw [smul_sub, smul_smul]
      push_cast
      module
    rw [e]
    exact (posSemidef_ofReal_smul hq (by norm_num)).add
      (posSemidef_ofReal_smul (hvpd false).posSemidef (by linarith))
  have l4 := qjs_col_le hE ht htx (hv false) (hw true false) (hw false false) (hu true true) (hu false true)
    (hvpd false) (hwpd true false) (hwpd false false) (hupd true true) (hupd false true) (ha true false)
    (ha true true) (ha false false) (ha false true) (haE true false) (haE true true) (haE false false)
    (haE false true) (hu1 true) h2w (hux true) hlo'
  rw [← hb true] at l4
  have l5 := qjs_two_col_le hE ht htx hx (hv false) (hw false false) (hu false false) (hu false true)
    (hvpd false) (hwpd false false) (hupd false false) (hupd false true) (hux false) (hux true) (hu1 false)
    (hu1 true) hlo' (ha true false) (ha false false) (haE true false) (haE false false)
  rw [← hb false] at l5
  have hT1 := qjs_nonneg_of_posDef (hpd false false) (hpd' false false false true)
  have hT2 := qjs_nonneg_of_posDef (hpd false true) (hpd' false true true true)
  have hT3 := qjs_nonneg_of_posDef (hpd true false) (hpd' true false true true)
  have hω : 1 ≤ x / t := (le_div_iff₀ ht).2 (by linarith)
  have hK : 0 ≤ 2 / t := div_nonneg (by norm_num) ht.le
  have hB : 2 / t * qjs (v false * b false) (v false * b true) ≤
      2 / t * (8 * (x / t) * qjs (w false false * a false false) (w false false * a true false) +
        4 * qjs (w true false * a true false) (w true false * a true true) +
        2 * (x / t) * qjs (w false false * a false false) (w false false * a false true)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have hfin : 2 / t * qjs (w false false * a false false) (w false false * a true false) +
      2 / t * qjs (w false true * a false true) (w false true * a true true) +
      2 / t * (8 * (x / t) * qjs (w false false * a false false) (w false false * a true false) +
        4 * qjs (w true false * a true false) (w true false * a true true) +
        2 * (x / t) * qjs (w false false * a false false) (w false false * a false true)) ≤
      2 * (1 + 8 * (x / t)) / t *
        (qjs (w false false * a false false) (w false false * a true false) +
          qjs (w false false * a false false) (w false false * a false true) +
          qjs (w false true * a false true) (w false true * a true true) +
          qjs (w true false * a true false) (w true false * a true true)) := by
    rw [← sub_nonneg]
    have e : 2 * (1 + 8 * (x / t)) / t *
          (qjs (w false false * a false false) (w false false * a true false) +
            qjs (w false false * a false false) (w false false * a false true) +
            qjs (w false true * a false true) (w false true * a true true) +
            qjs (w true false * a true false) (w true false * a true true)) -
        (2 / t * qjs (w false false * a false false) (w false false * a true false) +
          2 / t * qjs (w false true * a false true) (w false true * a true true) +
          2 / t * (8 * (x / t) * qjs (w false false * a false false) (w false false * a true false) +
            4 * qjs (w true false * a true false) (w true false * a true true) +
            2 * (x / t) * qjs (w false false * a false false) (w false false * a false true))) =
        2 / t * ((1 + 6 * (x / t)) * qjs (w false false * a false false) (w false false * a false true) +
          8 * (x / t) * qjs (w false true * a false true) (w false true * a true true) +
          (8 * (x / t) - 3) * qjs (w true false * a true false) (w true false * a true true)) := by
      ring
    rw [e]
    refine mul_nonneg hK (add_nonneg (add_nonneg (mul_nonneg (by linarith) hT1) (mul_nonneg (by linarith) hT2))
      (mul_nonneg (by linarith) hT3))
  linarith

/-- **The two-member estimate in weighted form**: for central positive definite weights `w_{ij}` with the prior
bounds and coefficients `a_{ij} ≻ 0` in `Fix E` there is `m ≻ 0` in `Fix E` with
`Σ_{ij} tr(w_{ij} f(a_{ij}, m)) ≤ 2(1 + 8x/t)/t · (sum of the four two-point terms)`. -/
theorem two_cell_weighted {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {w a : Bool → Bool → Mat} {x t : ℝ}
    (ht : 0 < t) (htx : t ≤ x) (hx : x ≤ 1 / 2)
    (hw : ∀ i j, IsCentralFixed E (w i j)) (hwpd : ∀ i j, (w i j).PosDef)
    (ha : ∀ i j, (a i j).PosDef) (haE : ∀ i j, E (a i j) = a i j)
    (hlo0 : ∀ j, (w false j - (t : ℂ) • (w false j + w true j)).PosSemidef)
    (hlo1 : ∀ i, (w i false - (t : ℂ) • (w i false + w i true)).PosSemidef)
    (hhi0 : ∀ j, ((x : ℂ) • (w false j + w true j) - w false j).PosSemidef)
    (hhiQ : (w true false - ((1 - x : ℝ) : ℂ) • (w false false + w true false)).PosSemidef) :
    ∃ m : Mat, m.PosDef ∧ E m = m ∧
      (w false false * drelDens (a false false) m).trace.re + (w false true * drelDens (a false true) m).trace.re +
        ((w true false * drelDens (a true false) m).trace.re + (w true true * drelDens (a true true) m).trace.re) ≤
      2 * (1 + 8 * (x / t)) / t *
        (qjs (w false false * a false false) (w false false * a true false) +
          qjs (w false false * a false false) (w false false * a false true) +
          qjs (w false true * a false true) (w false true * a true true) +
          qjs (w true false * a true false) (w true false * a true true)) := by
  obtain ⟨v, hvw⟩ : ∃ v : Bool → Mat, ∀ j, v j = w false j + w true j := ⟨_, fun _ => rfl⟩
  have hv : ∀ j, IsCentralFixed E (v j) := fun j => by
    rw [hvw j]
    exact (hw false j).add (hw true j)
  have hvpd : ∀ j, (v j).PosDef := fun j => by
    rw [hvw j]
    exact (hwpd false j).add (hwpd true j)
  have hvu : ∀ j, IsUnit (v j).det := fun j => (Matrix.isUnit_iff_isUnit_det _).mp (hvpd j).isUnit
  have hvi : ∀ j, IsCentralFixed E (v j)⁻¹ := fun j => (hv j).inv hE (hvpd j)
  obtain ⟨u, hudef⟩ : ∃ u : Bool → Bool → Mat, ∀ i j, u i j = (v j)⁻¹ * w i j := ⟨_, fun _ _ => rfl⟩
  have hu : ∀ i j, IsCentralFixed E (u i j) := fun i j => by
    rw [hudef i j]
    exact (hvi j).mul hE (hw i j)
  have hupd : ∀ i j, (u i j).PosDef := fun i j => by
    rw [hudef i j]
    exact posDef_mul_of_commute (hvpd j).inv (hwpd i j) ((hvi j).comm _ (hw i j).fixed)
  have hwu : ∀ i j, w i j = v j * u i j := fun i j => by
    rw [hudef i j, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hvu j), Matrix.one_mul]
  have hu1 : ∀ j, u true j + u false j = 1 := fun j => by
    rw [hudef true j, hudef false j, ← Matrix.mul_add, add_comm, ← hvw j]
    exact Matrix.nonsing_inv_mul _ (hvu j)
  have hux : ∀ j, ((x : ℂ) • 1 - u false j).PosSemidef := fun j => by
    have e : (x : ℂ) • (1 : Mat) - u false j = (v j)⁻¹ * ((x : ℂ) • v j - w false j) := by
      rw [hudef false j, Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (hvu j)]
    have h0 : ((x : ℂ) • v j - w false j).PosSemidef := by
      rw [hvw j]
      exact hhi0 j
    rw [e]
    exact posSemidef_mul_of_commute (hvpd j).inv.posSemidef h0
      ((hvi j).comm _ (((hv j).smul _).sub (hw false j)).fixed)
  obtain ⟨b, hb⟩ : ∃ b : Bool → Mat, ∀ j, b j = u true j * a true j + u false j * a false j :=
    ⟨_, fun _ => rfl⟩
  have hbE : ∀ j, E (b j) = b j := fun j => by
    rw [hb j, map_add, hE.map_mul_fixed_of_fixed (hu true j).fixed (haE true j),
      hE.map_mul_fixed_of_fixed (hu false j).fixed (haE false j)]
  have hbpd : ∀ j, (b j).PosDef := fun j => by
    rw [hb j]
    exact (posDef_mul_of_commute (hupd true j) (ha true j) ((hu true j).comm _ (haE true j))).add
      (posDef_mul_of_commute (hupd false j) (ha false j) ((hu false j).comm _ (haE false j)))
  refine ⟨(1 / 2 : ℂ) • (b false + b true), posDef_half_smul_add (hbpd false) (hbpd true), ?_, ?_⟩
  · rw [map_smul, map_add, hbE, hbE]
  · exact two_cell_core hE ht htx hx hw hwpd hv hvpd hvw hu hupd hwu hu1 ha haE hb hlo0 hlo1 hux hhiQ

omit [Fintype ι] in
/-- The floor of the weights of two members: `E(P_s) ⪰ t²`. -/
theorem two_cell_floor {w : Bool → Bool → Mat} {x t : ℝ} (ht : 0 < t) (htx : t ≤ x) (hx : x ≤ 1 / 2)
    (hw : ∀ i j, (w i j).PosSemidef)
    (hsum : w false false + w false true + (w true false + w true true) = 1)
    (hlo0 : ∀ j, (w false j - (t : ℂ) • (w false j + w true j)).PosSemidef)
    (hlo1 : ∀ i, (w i false - (t : ℂ) • (w i false + w i true)).PosSemidef)
    (hq0 : ∀ j, (w true j - ((1 - x : ℝ) : ℂ) • (w false j + w true j)).PosSemidef)
    (hq1 : ∀ i, (w i true - ((1 - x : ℝ) : ℂ) • (w i false + w i true)).PosSemidef) (i j : Bool) :
    (w i j - ((t ^ 2 : ℝ) : ℂ) • 1).PosSemidef := by
  have htx' : t ≤ 1 - x := by linarith
  have hv : ∀ j, (w false j + w true j).PosSemidef := fun j => (hw false j).add (hw true j)
  have hvt : ∀ j, (w false j + w true j - (t : ℂ) • 1).PosSemidef := by
    intro j
    cases j
    · have e : w false false + w true false - (t : ℂ) • 1 =
          (w false false - (t : ℂ) • (w false false + w false true)) +
            (w true false - (t : ℂ) • (w true false + w true true)) := by
        rw [← hsum]
        simp only [smul_add]
        abel
      rw [e]
      exact (hlo1 false).add (hlo1 true)
    · have h1 : (w false true + w true true - ((1 - x : ℝ) : ℂ) • 1).PosSemidef := by
        have e : w false true + w true true - ((1 - x : ℝ) : ℂ) • 1 =
            (w false true - ((1 - x : ℝ) : ℂ) • (w false false + w false true)) +
              (w true true - ((1 - x : ℝ) : ℂ) • (w true false + w true true)) := by
          rw [← hsum]
          simp only [smul_add]
          abel
        rw [e]
        exact (hq1 false).add (hq1 true)
      exact posSemidef_sub_smul_of_le h1 PosSemidef.one htx'
  have hwv : (w i j - (t : ℂ) • (w false j + w true j)).PosSemidef := by
    cases i
    · exact hlo0 j
    · exact posSemidef_sub_smul_of_le (hq0 j) (hv j) htx'
  have e : w i j - ((t ^ 2 : ℝ) : ℂ) • 1 =
      (w i j - (t : ℂ) • (w false j + w true j)) + (t : ℂ) • (w false j + w true j - (t : ℂ) • 1) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← sq]
    abel
  rw [e]
  exact hwv.add (posSemidef_ofReal_smul (hvt j) ht.le)

/-! ## Enumerating the patterns of one and of two members -/

theorem sum_fin_one_bool {β : Type*} [AddCommMonoid β] (g : (Fin 1 → Bool) → β) :
    ∑ s, g s = g (fun _ => false) + g (fun _ => true) := by
  have hall : ∀ s : Fin 1 → Bool, s = (fun _ => false) ∨ s = (fun _ => true) := by decide
  exact Fintype.sum_eq_add _ _ (by decide) fun s hs => ((hall s).elim hs.1 hs.2).elim

theorem sum_fin_two_bool {β : Type*} [AddCommMonoid β] (g : (Fin 2 → Bool) → β) :
    ∑ s, g s = g ![false, false] + g ![false, true] + (g ![true, false] + g ![true, true]) := by
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool) g (fun p => g ![p.1, p.2])
    (fun s => congrArg g (by funext k; fin_cases k <;> rfl)), Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  try dsimp only
  abel

/-- The two-point sum of two members has the four terms `(FF, 0)`, `(FF, 1)`, `(FT, 0)`, `(TF, 1)`. -/
theorem sum_two_cells (T : (Fin 2 → Bool) → Fin 2 → ℝ) :
    ∑ s : Fin 2 → Bool, ∑ b : Fin 2, (if s b = false then T s b else 0) =
      T ![false, false] 0 + T ![false, false] 1 + T ![false, true] 0 + T ![true, false] 1 := by
  rw [sum_fin_two_bool]
  simp [Fin.sum_univ_two]

theorem update_vecCons_zero (j : Bool) : Function.update ![false, j] 0 true = ![true, j] := by
  cases j <;> decide

theorem update_vecCons_one (i : Bool) : Function.update ![i, false] 1 true = ![i, true] := by
  cases i <;> decide

/-! ## Padding the cut by a projection -/

section Pad

theorem PatData.posDef_padCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} {R : Mat}
    (h : PatData E Q) (hRh : Rᴴ = R) (hRR : R * R = R) (s : Fin M → Bool)
    {ρ : Mat} (hρ : ρ.PosDef) : (R * patCoeff E Q s ρ * R + (1 - R)).PosDef :=
  (posDefOn_one_sub_of_posDef hRh hRR (h.posDef_patCoeff s hρ)).posDef_pad

theorem PatData.map_padCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} {R : Mat}
    (h : PatData E Q) (hER : E R = R) (s : Fin M → Bool) (X : Mat) :
    E (R * patCoeff E Q s X * R + (1 - R)) = R * patCoeff E Q s X * R + (1 - R) := by
  rw [map_add, map_sub, h.ce.map_one, hER, h.ce.map_mul_mul_of_fixed hER hER, h.E_patCoeff]

theorem sum_patProj_mul_padCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} {R : Mat}
    (hRs : ∀ b, Commute R (Q b)) (X : Mat) :
    ∑ s, patProj Q s * (R * patCoeff E Q s X * R + (1 - R)) = R * patCE E Q X * R + (1 - R) := by
  have e : ∀ s, patProj Q s * (R * patCoeff E Q s X * R + (1 - R)) =
      R * (patProj Q s * patCoeff E Q s X) * R + patProj Q s * (1 - R) := fun s => by
    rw [Matrix.mul_add]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (patProj Q s) R, ← (commute_patProj hRs s).eq, Matrix.mul_assoc]
  calc ∑ s, patProj Q s * (R * patCoeff E Q s X * R + (1 - R))
      = ∑ s, (R * (patProj Q s * patCoeff E Q s X) * R + patProj Q s * (1 - R)) :=
        Finset.sum_congr rfl fun s _ => e s
    _ = R * (∑ s, patProj Q s * patCoeff E Q s X) * R + (∑ s, patProj Q s) * (1 - R) := by
        rw [Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
    _ = R * patCE E Q X * R + (1 - R) := by rw [sum_patProj, Matrix.one_mul, patCE_apply]

theorem PatData.posDef_sum_padCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} {R : Mat}
    (h : PatData E Q) (hRh : Rᴴ = R) (hRR : R * R = R)
    (hRs : ∀ b, Commute R (Q b)) {ρ : Mat} (hρ : ρ.PosDef) :
    (∑ s, patProj Q s * (R * patCoeff E Q s ρ * R + (1 - R))).PosDef := by
  rw [sum_patProj_mul_padCoeff hRs]
  exact (posDefOn_one_sub_of_posDef hRh hRR (h.isCondExp_patCE.posDef hρ)).posDef_pad

theorem PatData.Drel_padCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} {R : Mat}
    (h : PatData E Q) (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R)
    (hRs : ∀ b, Commute R (Q b)) {ρ : Mat} (hρ : ρ.PosDef) :
    Drel (∑ s, patProj Q s * (R * patCoeff E Q s ρ * R + (1 - R)))
        (E (∑ s, patProj Q s * (R * patCoeff E Q s ρ * R + (1 - R)))) =
      Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R)) := by
  have hA := posDefOn_one_sub_of_posDef hRh hRR (h.isCondExp_patCE.posDef hρ)
  have hB := h.ce.posDefOn hER hA
  rw [sum_patProj_mul_padCoeff hRs, map_add, map_sub, h.ce.map_one, hER]
  exact Drel_pad hRh hRR hA hB

theorem PatData.qjs_padCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} {R : Mat}
    (h : PatData E Q) (hRh : Rᴴ = R) (hRR : R * R = R) (hRs : ∀ b, Commute R (Q b))
    {X : Mat} (hX : X.IsHermitian) (s t : Fin M → Bool) :
    qjs (patProj Q s * (R * patCoeff E Q s X * R + (1 - R))) (patProj Q s * (R * patCoeff E Q t X * R + (1 - R))) =
      qjs (R * patProj Q s * patCoeff E Q s X * R) (R * patProj Q s * patCoeff E Q t X * R) := by
  have hRP : Commute R (patProj Q s) := commute_patProj hRs s
  have hP := h.fam.conjTranspose_patProj s
  have e : ∀ u, patProj Q s * (R * patCoeff E Q u X * R + (1 - R)) =
      R * patProj Q s * patCoeff E Q u X * R + patProj Q s * (1 - R) := fun u => by
    rw [Matrix.mul_add]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (patProj Q s) R, ← hRP.eq, Matrix.mul_assoc]
  have hsa : ∀ u, IsSelfAdjoint (R * patProj Q s * patCoeff E Q u X * R) := fun u => by
    have hc : (patCoeff E Q u X)ᴴ = patCoeff E Q u X := by rw [h.conjTranspose_patCoeff, hX.eq]
    have hcP : Commute (patCoeff E Q u X) (patProj Q s) := h.commute_patCoeff u s X
    have hh : (R * patProj Q s * patCoeff E Q u X * R).IsHermitian := by
      unfold IsHermitian
      simp only [conjTranspose_mul, hRh, hP, hc, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (patCoeff E Q u X), hcP.eq, Matrix.mul_assoc]
    exact hh.isSelfAdjoint
  have hRl : ∀ u, R * (R * patProj Q s * patCoeff E Q u X * R) = R * patProj Q s * patCoeff E Q u X * R :=
    fun u => by simp only [← Matrix.mul_assoc, hRR]
  have hRr : ∀ u, R * patProj Q s * patCoeff E Q u X * R * R = R * patProj Q s * patCoeff E Q u X * R :=
    fun u => by rw [Matrix.mul_assoc _ R R, hRR]
  have hD : IsSelfAdjoint (patProj Q s * (1 - R)) := by
    have hh : (patProj Q s * (1 - R)).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_mul, hP, conjTranspose_one_sub_proj hRh]
      exact ((Commute.one_left _).sub_left hRP).eq
    exact hh.isSelfAdjoint
  have hPD : R * (patProj Q s * (1 - R)) = 0 := by
    rw [← Matrix.mul_assoc, hRP.eq, Matrix.mul_assoc, proj_mul_one_sub hRR, Matrix.mul_zero]
  have hDP : patProj Q s * (1 - R) * R = 0 := by
    rw [Matrix.mul_assoc, one_sub_mul_proj hRR, Matrix.mul_zero]
  rw [e s, e t]
  exact qjs_add_compl hRR (hsa s) (hsa t) hD (hRl s) (hRr s) (hRl t) (hRr t) hPD hDP

end Pad

/-! ## The logarithmic bound -/

/-- `d⁻¹ E(patCE ρ) − patCE ρ ⪰ 0` for `ρ ⪰ 0` if every weight satisfies `E(P_s) ⪰ d`. -/
theorem PatData.posSemidef_inv_smul_map_patCE_sub {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat}
    (h : PatData E Q) {d : ℝ} (hd : 0 < d) (hW : ∀ s, (E (patProj Q s) - (d : ℂ) • 1).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosSemidef) : (((d⁻¹ : ℝ) : ℂ) • E (patCE E Q ρ) - patCE E Q ρ).PosSemidef := by
  have e : ((d⁻¹ : ℝ) : ℂ) • E (patCE E Q ρ) - patCE E Q ρ =
      ∑ s, (((d⁻¹ : ℝ) : ℂ) • (E (patProj Q s) - (d : ℂ) • 1) + (1 - patProj Q s)) *
        patCoeff E Q s ρ := by
    rw [patCE_apply, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h.map_mul_fixed (h.E_patCoeff s ρ), smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne',
      Complex.ofReal_one, one_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul]
    abel
  rw [e]
  refine Matrix.posSemidef_sum _ fun s _ => ?_
  have hP : (1 - patProj Q s).PosSemidef :=
    posSemidef_one_sub_proj (h.fam.conjTranspose_patProj s) (h.fam.patProj_mul_self s)
  have hc1 : Commute (E (patProj Q s)) (patCoeff E Q s ρ) := h.commute_patW s (h.E_patCoeff s ρ)
  have hc2 : Commute (patProj Q s) (patCoeff E Q s ρ) := (h.commute_patCoeff s s ρ).symm
  exact posSemidef_mul_of_commute ((posSemidef_ofReal_smul (hW s) (inv_nonneg.2 hd.le)).add hP)
    (h.posSemidef_patCoeff s hρ)
    (((hc1.sub_left ((Commute.one_left _).smul_left _)).smul_left _).add_left ((Commute.one_left _).sub_left hc2))

/-- **Logarithmic bound**: if every weight satisfies `E(P_s) ⪰ d` (`0 < d ≤ 1`), then
`D(R τ R‖E(R τ R)) ≤ log(1/d) tr(R ρ R)` for `τ = patCE ρ`. -/
theorem PatData.Drel_proj_patCE_le_log {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    {R : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R) (hRs : ∀ b, Commute R (Q b)) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hW : ∀ s, (E (patProj Q s) - (d : ℂ) • 1).PosSemidef) {ρ : Mat}
    (hρ : ρ.PosDef) :
    Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R)) ≤ Real.log d⁻¹ * (R * ρ * R).trace.re := by
  have hA := posDefOn_one_sub_of_posDef hRh hRR (h.isCondExp_patCE.posDef hρ)
  have hB := h.ce.posDefOn hER hA
  have h0 := h.posSemidef_inv_smul_map_patCE_sub hd hW hρ.posSemidef
  have hle : (((d⁻¹ : ℝ) : ℂ) • E (R * patCE E Q ρ * R) - R * patCE E Q ρ * R).PosSemidef := by
    have e : ((d⁻¹ : ℝ) : ℂ) • E (R * patCE E Q ρ * R) - R * patCE E Q ρ * R =
        R * (((d⁻¹ : ℝ) : ℂ) • E (patCE E Q ρ) - patCE E Q ρ) * R := by
      rw [h.ce.map_mul_mul_of_fixed hER hER, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    have h1 := h0.mul_mul_conjTranspose_same R
    rwa [hRh] at h1
  have key := Drel_le_log_mul_trace_on hRh hRR hA hB ((one_le_inv₀ hd).2 hd1) hle
  have htr : (R * patCE E Q ρ * R).trace.re = (R * ρ * R).trace.re := by
    rw [← h.patCE_mul_fixed_proj hER hRs ρ, h.isCondExp_patCE.trace]
  rwa [htr] at key

/-! ## One member -/

/-- One member, coefficient form: `D(τ‖E τ) ≤ (2/t) JS(P_z a_z, P_z a_Q)` for `τ = Σ_s P_s a_s ≻ 0`,
`a_s ≻ 0` in `Fix E`. -/
theorem PriorBounds.Drel_one_le_of_coeff {E : Mat →ₗ[ℂ] Mat} {Q : Fin 1 → Mat} {x t : ℝ}
    (h : PriorBounds E Q x t) {a : (Fin 1 → Bool) → Mat} (ha : ∀ s, (a s).PosDef) (haE : ∀ s, E (a s) = a s)
    (hτ : (∑ s, patProj Q s * a s).PosDef) :
    Drel (∑ s, patProj Q s * a s) (E (∑ s, patProj Q s * a s)) ≤
      2 / t * qjs (patProj Q (fun _ => false) * a (fun _ => false))
        (patProj Q (fun _ => false) * a (fun _ => true)) := by
  have hm := posDef_half_smul_add (ha fun _ => false) (ha fun _ => true)
  have hmE : E ((1 / 2 : ℂ) • (a (fun _ => false) + a (fun _ => true))) =
      (1 / 2 : ℂ) • (a (fun _ => false) + a (fun _ => true)) := by
    rw [map_smul, map_add, haE, haE]
  have h1 := h.pat.Drel_le_sum_patW ha haE hτ hm hmE
  rw [sum_fin_one_bool (fun s => (E (patProj Q s) *
    drelDens (a s) ((1 / 2 : ℂ) • (a (fun _ => false) + a (fun _ => true)))).trace.re)] at h1
  have hupd : Function.update (fun _ : Fin 1 => false) 0 true = fun _ => true := by decide
  have hlo := h.lo (fun _ => false) 0 rfl
  rw [hupd, map_add] at hlo
  have hcF := h.pat.isCentralFixed_patW (fun _ => false)
  have hcT := h.pat.isCentralFixed_patW (fun _ => true)
  have h2 := re_trace_drelDens_pair_le (WT := E (patProj Q fun _ => true)) (WF := E (patProj Q fun _ => false))
    (aT := a fun _ => true) (aF := a fun _ => false) h.t_pos (by linarith [h.t_le, h.x_le]) (h.pat.pd _) (ha _)
    (ha _) (hcT.comm _ (haE _)) (hcT.comm _ (haE _)) (hcF.comm _ (haE _)) (hcF.comm _ (haE _))
    (posSemidef_inv_smul_sub h.t_pos (h.pat.pd _).posSemidef hlo)
  rw [h.pat.qjs_patProj_mul _ (ha _) (ha _) (haE _) (haE _)]
  linarith

/-- **One member (M8).** For a projection `R ∈ Fix E` commuting with `Q 0` and `ρ ≻ 0`:
`D(R τ R‖E(R τ R)) ≤ (2/t) JS(R P_z a_z R, R P_z a_Q R)`, `τ = patCE ρ`, `z` the paired and `Q` the pair-free
pattern. -/
theorem PriorBounds.Drel_one_le {E : Mat →ₗ[ℂ] Mat} {Q : Fin 1 → Mat} {x t : ℝ} (h : PriorBounds E Q x t)
    {R : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R) (hRQ : Commute R (Q 0)) {ρ : Mat}
    (hρ : ρ.PosDef) :
    Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R)) ≤
      2 / t * qjs (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => false) ρ * R)
        (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => true) ρ * R) := by
  have hRs : ∀ b, Commute R (Q b) := fun b => by
    rw [Subsingleton.elim b 0]
    exact hRQ
  have key := h.Drel_one_le_of_coeff (a := fun s => R * patCoeff E Q s ρ * R + (1 - R))
    (fun s => h.pat.posDef_padCoeff hRh hRR s hρ) (fun s => h.pat.map_padCoeff hER s ρ)
    (h.pat.posDef_sum_padCoeff hRh hRR hRs hρ)
  rw [h.pat.Drel_padCoeff hRh hRR hER hRs hρ] at key
  simp only [h.pat.qjs_padCoeff hRh hRR hRs hρ.isHermitian] at key
  exact key

/-- **One member, logarithmic bound**: `D(R τ R‖E(R τ R)) ≤ log(1/t) tr(R ρ R)`. -/
theorem PriorBounds.Drel_one_le_log {E : Mat →ₗ[ℂ] Mat} {Q : Fin 1 → Mat} {x t : ℝ} (h : PriorBounds E Q x t)
    {R : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R) (hRQ : Commute R (Q 0)) {ρ : Mat}
    (hρ : ρ.PosDef) :
    Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R)) ≤ Real.log (1 / t) * (R * ρ * R).trace.re := by
  have hRs : ∀ b, Commute R (Q b) := fun b => by
    rw [Subsingleton.elim b 0]
    exact hRQ
  have hsum : E (patProj Q (fun _ => false)) + E (patProj Q (fun _ => true)) = 1 := by
    rw [← map_add, ← sum_fin_one_bool (patProj Q), sum_patProj, h.pat.ce.map_one]
  have hupd : Function.update (fun _ : Fin 1 => false) 0 true = fun _ => true := by decide
  have hlo := h.lo (fun _ => false) 0 rfl
  have hhq := h.hiQ (fun _ => false) 0 rfl
  rw [hupd, map_add, hsum] at hlo hhq
  have hW : ∀ s, (E (patProj Q s) - (t : ℂ) • 1).PosSemidef := by
    have hall : ∀ s : Fin 1 → Bool, s = (fun _ => false) ∨ s = (fun _ => true) := by decide
    intro s
    rcases hall s with rfl | rfl
    · exact hlo
    · exact posSemidef_sub_smul_of_le hhq PosSemidef.one (by linarith [h.t_le, h.x_le])
  have key := h.pat.Drel_proj_patCE_le_log hRh hRR hER hRs h.t_pos (by linarith [h.t_le, h.x_le]) hW hρ
  rw [one_div]
  exact key

/-! ## Two members -/

/-- Two members, coefficient form:
`D(τ‖E τ) ≤ 2(1 + 8x/t)/t Σ_{(s,b) : s b = false} JS(P_s a_s, P_s a_{s[b↦true]})`
for `τ = Σ_s P_s a_s ≻ 0`, `a_s ≻ 0` in `Fix E`. -/
theorem PriorBounds.Drel_two_le_of_coeff {E : Mat →ₗ[ℂ] Mat} {Q : Fin 2 → Mat} {x t : ℝ}
    (h : PriorBounds E Q x t) {a : (Fin 2 → Bool) → Mat} (ha : ∀ s, (a s).PosDef) (haE : ∀ s, E (a s) = a s)
    (hτ : (∑ s, patProj Q s * a s).PosDef) :
    Drel (∑ s, patProj Q s * a s) (E (∑ s, patProj Q s * a s)) ≤
      2 * (1 + 8 * (x / t)) / t * ∑ s : Fin 2 → Bool, ∑ b : Fin 2,
        if s b = false then qjs (patProj Q s * a s) (patProj Q s * a (Function.update s b true)) else 0 := by
  have hlo0 : ∀ j : Bool, (E (patProj Q ![false, j]) -
      (t : ℂ) • (E (patProj Q ![false, j]) + E (patProj Q ![true, j]))).PosSemidef := fun j => by
    have hj := h.lo ![false, j] 0 (by simp)
    rwa [update_vecCons_zero, map_add] at hj
  have hlo1 : ∀ i : Bool, (E (patProj Q ![i, false]) -
      (t : ℂ) • (E (patProj Q ![i, false]) + E (patProj Q ![i, true]))).PosSemidef := fun i => by
    have hi := h.lo ![i, false] 1 (by simp)
    rwa [update_vecCons_one, map_add] at hi
  have hhi0 : ∀ j : Bool, ((x : ℂ) • (E (patProj Q ![false, j]) + E (patProj Q ![true, j])) -
      E (patProj Q ![false, j])).PosSemidef := fun j => by
    have hj := h.hi ![false, j] 0 (by simp)
    rwa [update_vecCons_zero, map_add] at hj
  have hhiQ : (E (patProj Q ![true, false]) - ((1 - x : ℝ) : ℂ) •
      (E (patProj Q ![false, false]) + E (patProj Q ![true, false]))).PosSemidef := by
    have hj := h.hiQ ![false, false] 0 (by simp)
    rwa [update_vecCons_zero, map_add] at hj
  obtain ⟨m, hm, hmE, hle⟩ := two_cell_weighted h.pat.ce (w := fun i j => E (patProj Q ![i, j]))
    (a := fun i j => a ![i, j]) h.t_pos h.t_le h.x_le (fun _ _ => h.pat.isCentralFixed_patW _)
    (fun _ _ => h.pat.pd _) (fun _ _ => ha _) (fun _ _ => haE _) hlo0 hlo1 hhi0 hhiQ
  have h1 := h.pat.Drel_le_sum_patW ha haE hτ hm hmE
  rw [sum_fin_two_bool (fun s => (E (patProj Q s) * drelDens (a s) m).trace.re)] at h1
  have hq : ∀ s s₁ s₂ : Fin 2 → Bool, qjs (patProj Q s * a s₁) (patProj Q s * a s₂) =
      qjs (E (patProj Q s) * a s₁) (E (patProj Q s) * a s₂) := fun s s₁ s₂ =>
    h.pat.qjs_patProj_mul s (ha s₁) (ha s₂) (haE s₁) (haE s₂)
  rw [sum_two_cells, update_vecCons_zero, update_vecCons_zero, update_vecCons_one, update_vecCons_one]
  simp only [hq]
  exact h1.trans hle

/-- **Two members (M9).** For a projection `R ∈ Fix E` commuting with both members and `ρ ≻ 0`:
`D(R τ R‖E(R τ R)) ≤ 2(1 + 8x/t)/t Σ_{(s,b) : s b = false} JS(R P_s a_s R, R P_s a_{s[b↦true]} R)`. -/
theorem PriorBounds.Drel_two_le {E : Mat →ₗ[ℂ] Mat} {Q : Fin 2 → Mat} {x t : ℝ} (h : PriorBounds E Q x t)
    {R : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R) (hRQ : ∀ b, Commute R (Q b)) {ρ : Mat}
    (hρ : ρ.PosDef) :
    Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R)) ≤
      2 * (1 + 8 * (x / t)) / t * ∑ s : Fin 2 → Bool, ∑ b : Fin 2, if s b = false then
        qjs (R * patProj Q s * patCoeff E Q s ρ * R)
          (R * patProj Q s * patCoeff E Q (Function.update s b true) ρ * R)
      else 0 := by
  have key := h.Drel_two_le_of_coeff (a := fun s => R * patCoeff E Q s ρ * R + (1 - R))
    (fun s => h.pat.posDef_padCoeff hRh hRR s hρ) (fun s => h.pat.map_padCoeff hER s ρ)
    (h.pat.posDef_sum_padCoeff hRh hRR hRQ hρ)
  rw [h.pat.Drel_padCoeff hRh hRR hER hRQ hρ] at key
  simp only [h.pat.qjs_padCoeff hRh hRR hRQ hρ.isHermitian] at key
  exact key

/-- **Two members, logarithmic bound**: `D(R τ R‖E(R τ R)) ≤ 2 log(1/t) tr(R ρ R)`. -/
theorem PriorBounds.Drel_two_le_log {E : Mat →ₗ[ℂ] Mat} {Q : Fin 2 → Mat} {x t : ℝ} (h : PriorBounds E Q x t)
    {R : Mat} (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R) (hRQ : ∀ b, Commute R (Q b)) {ρ : Mat}
    (hρ : ρ.PosDef) :
    Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R)) ≤ 2 * Real.log (1 / t) * (R * ρ * R).trace.re := by
  have hsum : E (patProj Q ![false, false]) + E (patProj Q ![false, true]) +
      (E (patProj Q ![true, false]) + E (patProj Q ![true, true])) = 1 := by
    rw [← map_add, ← map_add, ← map_add, ← sum_fin_two_bool (patProj Q), sum_patProj, h.pat.ce.map_one]
  have hlo0 : ∀ j : Bool, (E (patProj Q ![false, j]) -
      (t : ℂ) • (E (patProj Q ![false, j]) + E (patProj Q ![true, j]))).PosSemidef := fun j => by
    have hj := h.lo ![false, j] 0 (by simp)
    rwa [update_vecCons_zero, map_add] at hj
  have hlo1 : ∀ i : Bool, (E (patProj Q ![i, false]) -
      (t : ℂ) • (E (patProj Q ![i, false]) + E (patProj Q ![i, true]))).PosSemidef := fun i => by
    have hi := h.lo ![i, false] 1 (by simp)
    rwa [update_vecCons_one, map_add] at hi
  have hq0 : ∀ j : Bool, (E (patProj Q ![true, j]) - ((1 - x : ℝ) : ℂ) •
      (E (patProj Q ![false, j]) + E (patProj Q ![true, j]))).PosSemidef := fun j => by
    have hj := h.hiQ ![false, j] 0 (by simp)
    rwa [update_vecCons_zero, map_add] at hj
  have hq1 : ∀ i : Bool, (E (patProj Q ![i, true]) - ((1 - x : ℝ) : ℂ) •
      (E (patProj Q ![i, false]) + E (patProj Q ![i, true]))).PosSemidef := fun i => by
    have hi := h.hiQ ![i, false] 1 (by simp)
    rwa [update_vecCons_one, map_add] at hi
  have hfl := two_cell_floor (w := fun i j => E (patProj Q ![i, j])) h.t_pos h.t_le h.x_le
    (fun _ _ => (h.pat.pd _).posSemidef) hsum hlo0 hlo1 hq0 hq1
  have hW : ∀ s, (E (patProj Q s) - ((t ^ 2 : ℝ) : ℂ) • 1).PosSemidef := fun s => by
    have hs : s = ![s 0, s 1] := by
      funext k
      fin_cases k <;> rfl
    rw [hs]
    exact hfl (s 0) (s 1)
  have key := h.pat.Drel_proj_patCE_le_log hRh hRR hER hRQ (pow_pos h.t_pos 2)
    (by nlinarith [h.t_pos, h.t_le, h.x_le]) hW hρ
  have e : Real.log (t ^ 2)⁻¹ = 2 * Real.log (1 / t) := by
    rw [Real.log_inv, Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  rwa [e] at key

end Rqc

end
