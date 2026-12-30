import Misc.Designs.Sharpenings.MatchingStrongAdditive.OneSided
import Misc.Designs.Sharpenings.StrongAdditiveUniform.PairOneGate
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SiteTwirl

/-!
# Both circuits touch every site; the conjugate sectors; more steps do not hurt

## Main results

* `covers_matchCircuit`: for even `n`, one layer of a random matching already touches every site, so the independent one-site
  twirls do not change the output at all;
* `covers_pairCircuit`: for gates on random pairs, `n/2 · log(2n/ε)` gates suffice for an error of `ε`;
* `Circuit.traceNorm_conj_of_fwd`: the sectors `(0, p)` obey the same bound as the sectors `(p, 0)`;
* `Circuit.traceNorm_run_add_le`: more steps do not increase the distance to the Haar average.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux

variable {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-! ## Words that touch every site -/

/-- If every site lies on a gate of the word, the one-site twirls fix the output of the word. -/
theorem siteTwAll_chanList_of_touches (l : List (Edge n)) (hl : ∀ v : Fin n, ∃ e ∈ l, e.1.1 = v ∨ e.1.2 = v)
    (X : SecOp n q p p' α) : siteTwAll p p' α (chanList p p' α l X) = chanList p p' α l X := by
  have h : ∀ P : List (Finset (Fin n)), (∀ A ∈ P, ∃ v, A = {v}) →
      ceComp (regionCE p p' α) P (chanList p p' α l X) = chanList p p' α l X := by
    intro P
    induction P with
    | nil => exact fun _ => rfl
    | cons A P ih =>
      intro hP
      obtain ⟨v, rfl⟩ := hP A List.mem_cons_self
      show ceComp (regionCE p p' α) P (regionCE p p' α {v} (chanList p p' α l X)) = _
      rw [siteTw_regionCE_singleton_chanList p α l (hl v)]
      exact ih fun B hB => hP B (List.mem_cons_of_mem _ hB)
  refine h _ fun A hA => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hA
  exact ⟨v, rfl⟩

/-! ## Random matchings -/

/-- **Random matchings touch every site** after one layer. -/
theorem covers_matchCircuit (hn : Even n) {T : ℕ} (hT : 1 ≤ T) : (matchCircuit n).Covers q T 0 := by
  intro p p' α _ _ X _
  have h : siteTwAll p p' α ((matchCircuit n).run q p p' α T X) = (matchCircuit n).run q p p' α T X := by
    rw [run_matchCircuit, matchOut_eq_schedCE, schedCE_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine congrArg _ (siteTwAll_chanList_of_touches _ (fun v => ?_) X)
    change Fin T → Equiv.Perm (Fin n) at σ
    obtain ⟨e, he, hv⟩ := exists_mem_matchLayer hn (σ ⟨0, hT⟩) v
    exact ⟨e, List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨⟨0, hT⟩, rfl⟩, he⟩, hv⟩
  have h0 : ApproxDesign.traceNorm (0 : SecOp n q p p' α) ≤ 0 :=
    (traceNorm_le_trace Matrix.PosSemidef.zero).trans_eq (by simp)
  rw [h, sub_self, zero_mul]
  exact h0

/-! ## Averages of words -/

/-- The change under the one-site twirls is at most `2 tr X` times the weight of the words that miss a site. -/
theorem traceNorm_sum_sub_siteTwAll_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ ω, 0 ≤ w ω) (l : ι → List (Edge n))
    {X : SecOp n q p p' α} (hX : X.PosSemidef) (b : ι → ℝ) (hb : ∀ ω, 0 ≤ b ω)
    (hmiss : ∀ ω, (¬ ∀ v : Fin n, ∃ e ∈ l ω, e.1.1 = v ∨ e.1.2 = v) → 1 ≤ b ω) :
    ApproxDesign.traceNorm ((∑ ω, ((w ω : ℝ) : ℂ) • chanList p p' α (l ω) X) -
        siteTwAll p p' α (∑ ω, ((w ω : ℝ) : ℂ) • chanList p p' α (l ω) X)) ≤ 2 * X.trace.re * ∑ ω, w ω * b ω := by
  have hY : ∀ ω, (chanList p p' α (l ω) X).PosSemidef := fun ω => posSemidef_chanList p p' α _ hX
  have htX : 0 ≤ X.trace.re := (Complex.le_def.mp hX.trace_nonneg).1
  have hD : ∀ ω, (chanList p p' α (l ω) X - siteTwAll p p' α (chanList p p' α (l ω) X)).IsHermitian := fun ω =>
    (hY ω).isHermitian.sub (posSemidef_siteTwAll (hY ω)).isHermitian
  have e : (∑ ω, ((w ω : ℝ) : ℂ) • chanList p p' α (l ω) X) -
      siteTwAll p p' α (∑ ω, ((w ω : ℝ) : ℂ) • chanList p p' α (l ω) X) =
        ∑ ω, ((w ω : ℝ) : ℂ) • (chanList p p' α (l ω) X - siteTwAll p p' α (chanList p p' α (l ω) X)) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by rw [map_smul, smul_sub]
  have hH : (∑ ω, ((w ω : ℝ) : ℂ) •
      (chanList p p' α (l ω) X - siteTwAll p p' α (chanList p p' α (l ω) X))).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [conjTranspose_smul, (hD ω).eq, Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ ω, ApproxDesign.traceNorm
      (chanList p p' α (l ω) X - siteTwAll p p' α (chanList p p' α (l ω) X)) ≤ 2 * X.trace.re * b ω := by
    intro ω
    by_cases h : ∀ v : Fin n, ∃ e ∈ l ω, e.1.1 = v ∨ e.1.2 = v
    · have h0 : ApproxDesign.traceNorm (0 : SecOp n q p p' α) ≤ 0 :=
        (traceNorm_le_trace Matrix.PosSemidef.zero).trans_eq (by simp)
      rw [siteTwAll_chanList_of_touches _ h, sub_self]
      exact h0.trans (mul_nonneg (mul_nonneg zero_le_two htX) (hb ω))
    · have h1 := traceNorm_sub_le (hY ω).isHermitian (posSemidef_siteTwAll (hY ω)).isHermitian
      have h2 := traceNorm_le_trace (hY ω)
      have h3 := traceNorm_le_trace (posSemidef_siteTwAll (hY ω))
      rw [trace_siteTwAll] at h3
      rw [trace_chanList] at h2 h3
      have h4 := mul_le_mul_of_nonneg_left (hmiss ω h) (mul_nonneg zero_le_two htX)
      linarith only [h1, h2, h3, h4]
  rw [e]
  obtain ⟨S, hS, hS1, h⟩ := ApproxDesign.exists_sign_eq_traceNorm hH
  rw [← h, Matrix.mul_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have h1 := (re_trace_sign_mul_le (hD ω) hS hS1).trans (hterm ω)
  exact (mul_le_mul_of_nonneg_left h1 (hw ω)).trans_eq (by ring)

/-! ## Random pairs -/

/-- A random pair avoids the site `v` with probability `1 - 2/n`. -/
theorem sum_unifW_avoid (hn : 2 ≤ n) (v : Fin n) :
    ∑ e : Edge n, unifW n e * (if ¬(e.1.1 = v ∨ e.1.2 = v) then 1 else 0) = 1 - 2 / (n : ℝ) := by
  have h1 := sum_unifW_one ({v} : Finset (Fin n)) (1 : ℝ)
  have e : ∀ e : Edge n, unifW n e * (if ¬(e.1.1 = v ∨ e.1.2 = v) then (1 : ℝ) else 0) =
      unifW n e - unifW n e *
        (if (e.1.1 ∈ ({v} : Finset (Fin n)) ∧ e.1.2 ∉ ({v} : Finset (Fin n))) ∨
          (e.1.1 ∉ ({v} : Finset (Fin n)) ∧ e.1.2 ∈ ({v} : Finset (Fin n))) then 1 else 0) := by
    intro e
    have hne := e.2
    simp only [Finset.mem_singleton]
    by_cases a : e.1.1 = v <;> by_cases b : e.1.2 = v
    · exact absurd (a.trans b.symm) hne
    · simp [a, b]
    · simp [a, b]
    · simp [a, b]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, sum_unifW hn, h1, Finset.card_singleton, mul_one]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact ne_of_gt (by linarith only [this])
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold pairOne
  rw [Nat.cast_one]
  field_simp

/-- The probability that `T` random pairs all avoid the site `v`. -/
theorem sum_schedWeight_avoid (hn : 2 ≤ n) (v : Fin n) (T : ℕ) :
    ∑ S : Fin T → Edge n, schedWeight (unifW n) S * (∏ t, if ¬((S t).1.1 = v ∨ (S t).1.2 = v) then 1 else 0) =
      (1 - 2 / (n : ℝ)) ^ T := by
  have h := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset (Edge n)))
    (fun _ e => unifW n e * (if ¬(e.1.1 = v ∨ e.1.2 = v) then (1 : ℝ) else 0))
  rw [Fintype.piFinset_univ] at h
  simp only [sum_unifW_avoid hn v, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  exact Finset.sum_congr rfl fun S _ => by rw [schedWeight, Finset.prod_mul_distrib]

/-- **Random pairs touch every site** after `n/2 · log(2n/ε)` gates, up to an error `ε`. -/
theorem covers_pairCircuit (hn : 2 ≤ n) {T : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hT : (n : ℝ) / 2 * Real.log (2 * n / ε) ≤ T) : (pairCircuit hn).Covers q T ε := by
  have _ := hε1
  intro p p' α _ _ X hX
  have htX : 0 ≤ X.trace.re := (Complex.le_def.mp hX.trace_nonneg).1
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnr]
  rw [run_pairCircuit, annChanW_eq_sum]
  refine (traceNorm_sum_sub_siteTwAll_le (fun S : Fin T → Edge n => schedWeight (unifW n) S)
    (schedWeight_nonneg _ (ApproxDesign.unifW_nonneg hn)) (fun S => List.ofFn S) hX
    (fun S => ∑ v : Fin n, ∏ t, if ¬((S t).1.1 = v ∨ (S t).1.2 = v) then (1 : ℝ) else 0)
    (fun S => Finset.sum_nonneg fun v _ => Finset.prod_nonneg fun t _ => by split_ifs <;> norm_num)
    (fun S hS => ?_)).trans ?_
  · obtain ⟨v, hv⟩ := not_forall.1 hS
    refine le_of_eq_of_le ?_ (Finset.single_le_sum
      (fun v _ => Finset.prod_nonneg fun t _ => by split_ifs <;> norm_num) (Finset.mem_univ v))
    refine (Finset.prod_eq_one fun t _ => ite_eq_left fun h => ?_).symm
    exact hv ⟨S t, List.mem_ofFn.2 ⟨t, rfl⟩, h⟩
  · have e : ∑ S : Fin T → Edge n, schedWeight (unifW n) S *
        (∑ v : Fin n, ∏ t, if ¬((S t).1.1 = v ∨ (S t).1.2 = v) then (1 : ℝ) else 0) =
          n * (1 - 2 / (n : ℝ)) ^ T := by
      simp only [Finset.mul_sum (Finset.univ : Finset (Fin n))]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ => sum_schedWeight_avoid hn v T, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hx : (0 : ℝ) ≤ 1 - 2 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn0]
      exact hnr
    have hL : Real.log (2 * n / ε) ≤ 2 / (n : ℝ) * T := by
      have h := mul_le_mul_of_nonneg_left hT (div_nonneg zero_le_two hn0.le)
      rwa [← mul_assoc, show 2 / (n : ℝ) * (n / 2) = 1 by field_simp, one_mul] at h
    have hpow : (1 - 2 / (n : ℝ)) ^ T ≤ ε / (2 * n) := by
      have h1 : 1 - 2 / (n : ℝ) ≤ Real.exp (-(2 / (n : ℝ))) := by
        have := Real.add_one_le_exp (-(2 / (n : ℝ)))
        linarith only [this]
      refine (pow_le_pow_left₀ hx h1 T).trans ?_
      rw [← Real.exp_nat_mul]
      have h2 : (T : ℝ) * -(2 / (n : ℝ)) ≤ -Real.log (2 * n / ε) := by
        rw [mul_neg, mul_comm]
        exact neg_le_neg hL
      refine (Real.exp_le_exp.2 h2).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left hpow hn0.le
    have h4 : (n : ℝ) * (ε / (2 * n)) = ε / 2 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left (h3.trans_eq h4) (mul_nonneg zero_le_two htX)
    exact h5.trans_eq (by ring)

/-! ## The conjugate sectors -/

theorem Circuit.run_flipOp (𝒞 : Circuit n) (T : ℕ) (X : SecOp n q 0 p α) :
    𝒞.run q p 0 α T (flipOp X) = flipOp (𝒞.run q 0 p α T X) := by
  unfold Circuit.run
  rw [SiteLaw.ch_apply, SiteLaw.ch_apply, map_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [LinearMap.map_smul_of_tower, chanList_flipOp]

/-- The sectors `(0, p)` from the sectors `(p, 0)`, for every circuit. -/
theorem Circuit.traceNorm_conj_of_fwd (𝒞 : Circuit n) {p T : ℕ} {ε : ℝ} (α : Type) [Fintype α] [DecidableEq α]
    (h : ∀ ρ : SecOp n q p 0 α, ρ ∈ Rqc.stateSet (PReg n q p 0 × α) →
      ApproxDesign.traceNorm (𝒞.run q p 0 α T ρ - haarCE p 0 α ρ) ≤ ε)
    {ρ : SecOp n q 0 p α} (hρ : ρ ∈ Rqc.stateSet (PReg n q 0 p × α)) :
    ApproxDesign.traceNorm (𝒞.run q 0 p α T ρ - haarCE 0 p α ρ) ≤ ε := by
  have h1 := h (flipOp ρ) (flipOp_mem_stateSet hρ)
  rw [Circuit.run_flipOp, haarCE_flipOp, ← map_sub] at h1
  have hH : (𝒞.run q 0 p α T ρ - haarCE 0 p α ρ).IsHermitian :=
    ((𝒞.many T).isHermitian_ch hρ.1.isHermitian).sub ((isCondExp_haarCE 0 p α).posSemidef _ hρ.1).isHermitian
  exact ((traceNorm_le_transpose hH).trans (traceNorm_le_submatrix (oneSidedSwap n q p α) hH.transpose)).trans h1

/-! ## More steps -/

/-- More steps do not increase the distance to the Haar average. -/
theorem Circuit.traceNorm_run_add_le (𝒞 : Circuit n) {p p' : ℕ} (T s : ℕ) {α : Type} [Fintype α] [DecidableEq α]
    {X : SecOp n q p p' α} (hX : X.IsHermitian) :
    ApproxDesign.traceNorm (𝒞.run q p p' α (T + s) X - haarCE p p' α X) ≤
      ApproxDesign.traceNorm (𝒞.run q p p' α T X - haarCE p p' α X) := by
  have e : 𝒞.run q p p' α (T + s) X - haarCE p p' α X = 𝒞.run q p p' α s (𝒞.run q p p' α T X - haarCE p p' α X) := by
    have h : 𝒞.run q p p' α s (haarCE p p' α X) = haarCE p p' α X := (𝒞.many s).ch_haarCE X
    rw [Circuit.run_add, show 𝒞.run q p p' α s (𝒞.run q p p' α T X - haarCE p p' α X) =
      𝒞.run q p p' α s (𝒞.run q p p' α T X) - 𝒞.run q p p' α s (haarCE p p' α X) from map_sub _ _ _, h]
  have hH : (haarCE p p' α X).IsHermitian := by
    rw [Matrix.IsHermitian, ← (isCondExp_haarCE p p' α).map_conjTranspose, hX.eq]
  rw [e]
  exact (𝒞.many s).traceNorm_ch_le (((𝒞.many T).isHermitian_ch hX).sub hH)

end StrongKDesign.UnifAdd

end
