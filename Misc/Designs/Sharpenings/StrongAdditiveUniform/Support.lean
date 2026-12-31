import Misc.Designs.Sharpenings.MatchingStrongAdditive.Truncation
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit

/-!
# The support chain of a random circuit, and typical states

If inside one step of a random circuit the gates act on disjoint pairs of sites, the circuit acts on the pattern of a pair of
copies by the chain of the support for two copies. So states become typical once the support has grown.

## Main results

* `disj_matchCircuit`, `disj_pairCircuit`: both circuits have this property;
* `re_trace_patOp_mul_run`: `tr (patOp F · Φ_T X) = tr (patOp (suppStep^T F) · X)`;
* **`exists_typical_of_suppStep`**: after the circuit the truncation is close in trace norm;
* `traceNorm_sub_truncOut_of_grows`, `traceNorm_sub_truncOut_of_stays`: the cases of harmonic and of typical states.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {𝒞 : Circuit n}

/-- Inside one step the gates act on disjoint pairs of sites. -/
def Circuit.Disj (𝒞 : Circuit n) : Prop := ∀ ω, (𝒞.one.gates ω).Pairwise fun e f => ¬ Touches e f

theorem disj_matchCircuit : (matchCircuit n).Disj := by
  intro (σ : Fin 1 → Equiv.Perm (Fin n))
  have e : (matchCircuit n).one.gates σ = matchLayer (σ 0) := by
    show (List.ofFn fun i => matchLayer (σ i)).flatten = _
    simp
  rw [e]
  exact pairwise_matchLayer (σ 0)

theorem disj_pairCircuit (hn : 2 ≤ n) : (pairCircuit hn).Disj := by
  intro (S : Fin 1 → Edge n)
  have e : (pairCircuit hn).one.gates S = [S 0] := by
    show List.ofFn S = _
    simp
  rw [e]
  exact List.pairwise_singleton _ _

/-- One step acts on the pattern by one step of the support chain. -/
theorem re_trace_patOp_mul_ch (hd : 𝒞.Disj) (hq : 2 ≤ q) (i : Fin (r + 1)) (j : Fin (r' + 1)) (F : Finset (Fin n) → ℝ)
    (X : SecOp n q (r + 1) (r' + 1) α) :
    (patOp α i j F * 𝒞.one.ch q (r + 1) (r' + 1) α X).trace.re = (patOp α i j (𝒞.suppStep q F) * X).trace.re := by
  have h1 : 𝒞.suppStep q F = fun V => ∑ ω, 𝒞.one.wt ω * suppEx q (𝒞.one.gates ω) fun φ => F (φ V) := rfl
  rw [SiteLaw.re_trace_mul_ch, h1, patOp_sum_mul i j Finset.univ 𝒞.one.wt fun ω V =>
    suppEx q (𝒞.one.gates ω) fun φ => F (φ V), Matrix.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [trace_patOp_mul_chanList i j hq _ (hd ω), Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]

/-- **The averaged circuit acts on the pattern by the support chain.** -/
theorem re_trace_patOp_mul_run (hd : 𝒞.Disj) (hq : 2 ≤ q) (i : Fin (r + 1)) (j : Fin (r' + 1)) (F : Finset (Fin n) → ℝ)
    (T : ℕ) (X : SecOp n q (r + 1) (r' + 1) α) :
    (patOp α i j F * 𝒞.run q (r + 1) (r' + 1) α T X).trace.re = (patOp α i j ((𝒞.suppStep q)^[T] F) * X).trace.re := by
  induction T generalizing F with
  | zero => rw [Circuit.run_zero, Function.iterate_zero_apply]
  | succ T ih => rw [Circuit.run_succ, re_trace_patOp_mul_ch hd hq, ih, Function.iterate_succ_apply]

/-- **States are typical** after the growth of the support: the truncation of the state is close to it. -/
theorem exists_typical_of_suppStep (hd : 𝒞.Disj) (hq : 2 ≤ q) {x : ℝ}
    {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ} (hP : IsTrunc x P) {T : ℕ} {x' δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ V : Finset (Fin n), x' < (V.card : ℝ) → (𝒞.suppStep q)^[T] (smallInd x) V ≤ δ)
    {ρ : SecOp n q (r + 1) (r' + 1) α} (hρ : ρ.PosSemidef) (hT : Typ x' ρ) :
    ApproxDesign.traceNorm (𝒞.run q (r + 1) (r' + 1) α T ρ - truncOut P (𝒞.run q (r + 1) (r' + 1) α T ρ)) ≤
      2 * √(2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * δ) * ρ.trace.re := by
  obtain ⟨W, hW⟩ : ∃ W, W = 𝒞.run q (r + 1) (r' + 1) α T ρ := ⟨_, rfl⟩
  have hW0 : W.PosSemidef := by
    rw [hW]
    exact (𝒞.many T).posSemidef_ch hρ
  have hW1 : W.trace.re = ρ.trace.re := by
    rw [hW]
    exact congrArg Complex.re ((𝒞.many T).trace_ch ρ)
  have hρ1 : 0 ≤ ρ.trace.re := (RCLike.nonneg_iff.1 hρ.trace_nonneg).1
  have h2 : ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1), (patOp α i j (smallInd x) * W).trace.re ≤
      ∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), δ * ρ.trace.re := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [hW, re_trace_patOp_mul_run hd hq]
    exact re_trace_patOp_mul_le i j (le_trans one_le_two hq) h hρ hT
  have h3 : ∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), δ * ρ.trace.re =
      (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (δ * ρ.trace.re) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hwt : ((P ⊗ₖ (1 : Matrix α α ℂ)) * W).trace.re ≤
      2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * δ * ρ.trace.re := by
    refine (hP.trace_le α W hW0).trans ((mul_le_mul_of_nonneg_left (h2.trans_eq h3) two_pos.le).trans_eq ?_)
    ring
  rw [← hW]
  refine (traceNorm_sub_truncOut_le hP hW0 hwt).trans (le_of_eq ?_)
  have hK : 0 ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * δ := mul_nonneg (by positivity) hδ
  rw [hW1, mul_assoc (2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * δ), Real.sqrt_mul hK, Real.sqrt_mul_self hρ1]
  ring

/-- **Harmonic states** are typical after the growth of the support. -/
theorem traceNorm_sub_truncOut_of_grows (hd : 𝒞.Disj) (hq : 2 ≤ q) {x : ℝ}
    {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ} (hP : IsTrunc x P) {T : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : 𝒞.Grows q T x δ) {ρ : SecOp n q (r + 1) (r' + 1) α} (hρ : ρ.PosSemidef)
    (hharm : harmProj n q (r + 1) (r' + 1) α * ρ = ρ) :
    ApproxDesign.traceNorm (𝒞.run q (r + 1) (r' + 1) α T ρ - truncOut P (𝒞.run q (r + 1) (r' + 1) α T ρ)) ≤
      2 * √(2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * δ) * ρ.trace.re :=
  exists_typical_of_suppStep hd hq hP (x' := 0) hδ (fun V hV => h V (Finset.card_pos.1 (by exact_mod_cast hV))) hρ
    (typ_zero_of_harm (le_trans one_le_two hq) hharm)

/-- **Typical states stay typical** while the support stays large. -/
theorem traceNorm_sub_truncOut_of_stays (hd : 𝒞.Disj) (hq : 2 ≤ q) {x : ℝ}
    {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ} (hP : IsTrunc x P) {T₀ : ℕ} {y δ : ℝ}
    (hδ : 0 ≤ δ) (h : 𝒞.Stays q T₀ y x δ) {T : ℕ} (hT : T ≤ T₀) {ρ : SecOp n q (r + 1) (r' + 1) α} (hρ : ρ.PosSemidef)
    (htyp : Typ y ρ) :
    ApproxDesign.traceNorm (𝒞.run q (r + 1) (r' + 1) α T ρ - truncOut P (𝒞.run q (r + 1) (r' + 1) α T ρ)) ≤
      2 * √(2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * δ) * ρ.trace.re :=
  exists_typical_of_suppStep hd hq hP hδ (h T hT) hρ htyp

end StrongKDesign.UnifAdd

end
