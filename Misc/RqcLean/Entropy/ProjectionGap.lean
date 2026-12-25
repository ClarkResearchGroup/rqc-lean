import RqcLean.Entropy.Factorization.GapFactor
import RqcLean.Matrix.Projections.Chain

/-!
# Spectral gaps of sums of projections

Gaps `Δ ⟨x, x − F x⟩ ≤ Σᵢ ⟨x, x − Pᵢ x⟩` for orthogonal projections `Pᵢ` on a finite-dimensional complex inner
product space whose common fixed vectors are fixed by the projection `F`, and the same statements for conditional
expectations on matrices with the Hilbert–Schmidt pairing `hsRe`. The general facts on symmetric projections and the
gap criterion `gap_of_sq_ge` are in `RqcLean/Matrix/Projections/Chain.lean`, which also has the sharper chain bound
`1 − 2 η cos (π / (N + 1))`.

## Main results

* `two_projection_anticomm`: `‖P' P − G‖ ≤ η` for a projection `G` below `P` and `P'` implies
  `{1 − P, 1 − P'} ≥ −η ((1 − P) + (1 − P'))`.
* `symProj_gap_chain`, `hsGap_chain`: a chain of projections in which non-neighbours commute and neighbours satisfy
  the overlap bound with `η` has gap at least `1 − 2 η`.
* `exists_symProj_gap`, `exists_hsGap`: a finite family of projections has some positive gap.
-/

noncomputable section

namespace Rqc

open Matrix

section Projections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Two projections.** If `G` is a projection with `P G = G`, `P' G = G` and `‖P' P − G‖ ≤ η`, then
`2 re ⟨(1 − P) x, (1 − P') x⟩ ≥ −η (⟨x, (1 − P) x⟩ + ⟨x, (1 − P') x⟩)`. -/
theorem two_projection_anticomm {P P' G : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection)
    (hP' : P'.IsSymmetricProjection) (hG : G.IsSymmetricProjection) (hPG : ∀ x, P (G x) = G x)
    (hP'G : ∀ x, P' (G x) = G x) {η : ℝ} (hη : 0 ≤ η) (h : ∀ x, ‖P' (P x) - G x‖ ≤ η * ‖x‖) (x : V) :
    -η * ((inner ℂ x (x - P x)).re + (inner ℂ x (x - P' x)).re) ≤
      2 * (inner ℂ (x - P x) (x - P' x)).re := by
  -- `G P = G`
  have hGP : ∀ z, G (P z) = G z := fun z => by
    refine ext_inner_left ℂ fun w => ?_
    rw [← hG.isSymmetric, ← hP.isSymmetric, hPG, hG.isSymmetric]
  obtain ⟨y, hy⟩ : ∃ y, y = x - G x := ⟨_, rfl⟩
  have hGy : G y = 0 := by rw [hy, map_sub, symProj_idem hG, sub_self]
  have e1 : x - P x = y - P y := by rw [hy, map_sub, hPG]; abel
  have e2 : x - P' x = y - P' y := by rw [hy, map_sub, hP'G]; abel
  rw [symProj_re_inner_sub hP, symProj_re_inner_sub hP', e1, e2, ← symProj_re_inner_sub hP,
    ← symProj_re_inner_sub hP']
  obtain ⟨a, ha⟩ : ∃ a, a = P y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = P' y := ⟨_, rfl⟩
  have hya : (inner ℂ y a).re = ‖a‖ ^ 2 := by rw [ha]; exact symProj_re_inner hP y
  have hyb : (inner ℂ y b).re = ‖b‖ ^ 2 := by rw [hb]; exact symProj_re_inner hP' y
  have hay : (inner ℂ a y).re = ‖a‖ ^ 2 := by rw [← hya]; exact inner_re_symm (𝕜 := ℂ) a y
  have hyy : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
  -- the overlap bound
  have hab : (inner ℂ a b).re ≤ η * (‖a‖ * ‖b‖) := by
    have h1 : inner ℂ a b = inner ℂ (P' (P a) - G a) b := by
      have hPa : P a = a := by rw [ha, symProj_idem hP]
      have hGa : G a = 0 := by rw [ha, hGP, hGy]
      have hPb : P' b = b := by rw [hb, symProj_idem hP']
      rw [hGa, sub_zero, hPa, hP'.isSymmetric, hPb]
    rw [h1]
    calc (inner ℂ (P' (P a) - G a) b).re ≤ ‖P' (P a) - G a‖ * ‖b‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ η * ‖a‖ * ‖b‖ := mul_le_mul_of_nonneg_right (h a) (norm_nonneg b)
      _ = η * (‖a‖ * ‖b‖) := by ring
  -- Cauchy–Schwarz for `y` and `a + b`
  have hsum : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (inner ℂ a b).re + ‖b‖ ^ 2 := norm_add_sq (𝕜 := ℂ) a b
  have hCS : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖y‖ * ‖a + b‖ := by
    have h1 : (inner ℂ y (a + b)).re ≤ ‖y‖ * ‖a + b‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    rw [inner_add_right, Complex.add_re, hya, hyb] at h1
    exact h1
  have hA : ‖a‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h1 := symProj_re_inner_sub hP y
    rw [inner_sub_right, Complex.sub_re, hyy, ← ha, hya] at h1
    nlinarith [sq_nonneg ‖y - a‖]
  have hB : ‖b‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h1 := symProj_re_inner_sub hP' y
    rw [inner_sub_right, Complex.sub_re, hyy, ← hb, hyb] at h1
    nlinarith [sq_nonneg ‖y - b‖]
  rw [← ha, ← hb]
  simp only [inner_sub_left, inner_sub_right, Complex.sub_re, hya, hyb, hay, hyy]
  -- real arithmetic
  generalize (inner ℂ a b).re = c at *
  obtain ⟨s, hs⟩ : ∃ s, s = ‖a‖ ^ 2 + ‖b‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ‖y‖ ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hs2 : s ≤ 2 * M := by rw [hs, hM]; linarith
  have h2c : 2 * c ≤ η * s := by
    rw [hs]
    nlinarith [mul_nonneg hη (sq_nonneg (‖a‖ - ‖b‖))]
  have hsq : s ^ 2 ≤ M * (s + 2 * c) := by
    have h1 : s ^ 2 ≤ (‖y‖ * ‖a + b‖) ^ 2 := pow_le_pow_left₀ hs0 (hs ▸ hCS) 2
    rw [mul_pow, hsum, ← hM] at h1
    rw [hs] at h1 ⊢
    linarith
  suffices hgoal : 0 ≤ 2 * M - 2 * s + 2 * c + η * (2 * M - s) by
    rw [← hM]
    rw [hs] at hgoal
    linarith
  rcases hM0.eq_or_lt with h0 | hpos
  · have hs00 : s = 0 := by linarith
    have hae : ‖a‖ = 0 := by
      have : ‖a‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hbe : ‖b‖ = 0 := by
      have : ‖b‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hc : 0 ≤ 2 * c := by
      have := sq_nonneg ‖a + b‖
      rw [hsum, hae, hbe] at this
      linarith
    rw [← h0, hs00]
    linarith
  · have hsM : s ≤ (1 + η) * M := by
      rcases hs0.eq_or_lt with h0 | hspos
      · rw [← h0]; positivity
      · have h1 : s * s ≤ (1 + η) * M * s := by nlinarith [mul_le_mul_of_nonneg_left h2c hM0]
        exact le_of_mul_le_mul_right h1 hspos
    have h1 : 0 ≤ (2 * M - s) * ((1 + η) * M - s) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ M * (2 * M - 2 * s + 2 * c + η * (2 * M - s)) := by nlinarith only [h1, hsq]
    exact nonneg_of_mul_nonneg_right h2 hpos

/-- Along a chain, `Σ_{i, j : i + 1 = j} (dᵢ + dⱼ) ≤ 2 Σᵢ dᵢ` for `d ≥ 0`. -/
theorem sum_neighbour_le {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∑ i : Fin N, ∑ j : Fin N, (if i.1 + 1 = j.1 then d i + d j else 0) ≤ 2 * ∑ i, d i := by
  have h1 : ∑ i : Fin N, ∑ j : Fin N, (if i.1 + 1 = j.1 then d i else 0) ≤ ∑ i, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun j : Fin N => i.1 + 1 = j.1).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => Fin.ext (by
        rw [← (Finset.mem_filter.1 ha).2, ← (Finset.mem_filter.1 hb).2])
    exact mul_le_of_le_one_left (hd i) (by exact_mod_cast hc)
  have h2 : ∑ i : Fin N, ∑ j : Fin N, (if i.1 + 1 = j.1 then d j else 0) ≤ ∑ j, d j := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun i : Fin N => i.1 + 1 = j.1).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => Fin.ext (by
        have h3 := (Finset.mem_filter.1 ha).2
        have h4 := (Finset.mem_filter.1 hb).2
        omega)
    exact mul_le_of_le_one_left (hd j) (by exact_mod_cast hc)
  have h3 : ∀ i j : Fin N, (if i.1 + 1 = j.1 then d i + d j else 0) =
      (if i.1 + 1 = j.1 then d i else 0) + (if i.1 + 1 = j.1 then d j else 0) := fun i j => by
    split_ifs <;> simp
  simp only [h3, Finset.sum_add_distrib]
  linarith

variable [FiniteDimensional ℂ V]

/-- **Gap of a chain of projections.** Projections `P₀, …, P_{N−1}` in which non-neighbours commute, and neighbours
satisfy `‖P_{i+1} Pᵢ − G‖ ≤ η` for a projection `G` below both, satisfy `Σᵢ (1 − Pᵢ) ≥ (1 − 2 η) (1 − F)` for every
projection `F` that fixes the common fixed vectors. -/
theorem symProj_gap_chain {N : ℕ} {P : Fin N → V →ₗ[ℂ] V} {F : V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) (hF : F.IsSymmetricProjection)
    (hker : ∀ x, (∀ i, P i x = x) → F x = x)
    (hcomm : ∀ i j : Fin N, i.1 + 1 < j.1 → ∀ x, P i (P j x) = P j (P i x)) {η : ℝ} (hη : 0 ≤ η)
    (hover : ∀ i j : Fin N, i.1 + 1 = j.1 → ∃ G : V →ₗ[ℂ] V, G.IsSymmetricProjection ∧
      (∀ x, P i (G x) = G x) ∧ (∀ x, P j (G x) = G x) ∧ ∀ x, ‖P j (P i x) - G x‖ ≤ η * ‖x‖) (x : V) :
    (1 - 2 * η) * (inner ℂ x (x - F x)).re ≤ ∑ i, (inner ℂ x (x - P i x)).re := by
  rw [← re_inner_complSum]
  refine gap_of_sq_ge (complSum_isPositive hP) hF
    (fun z hz => hker z fun i => fixed_of_complSum_eq_zero hP hz i) (fun z => ?_) x
  obtain ⟨d, hd⟩ : ∃ d : Fin N → ℝ, d = fun i => (inner ℂ z (z - P i z)).re := ⟨_, rfl⟩
  have hdi : ∀ i, (inner ℂ z (z - P i z)).re = d i := fun i => by rw [hd]
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    rw [← hdi, symProj_re_inner_sub (hP i)]; positivity
  -- one pair
  have hadj : ∀ i j : Fin N, i.1 + 1 = j.1 →
      -(η / 2) * (d i + d j) ≤ (inner ℂ (z - P i z) (z - P j z)).re := fun i j hij => by
    obtain ⟨G, hG, h1, h2, h3⟩ := hover i j hij
    have h4 := two_projection_anticomm (hP i) (hP j) hG h1 h2 hη h3 z
    rw [hdi, hdi] at h4
    linarith
  have hsymm : ∀ i j : Fin N, (inner ℂ (z - P i z) (z - P j z)).re = (inner ℂ (z - P j z) (z - P i z)).re :=
    fun i j => inner_re_symm (𝕜 := ℂ) _ _
  have hpair : ∀ i j : Fin N, (if i = j then d i else 0) - η / 2 * (if i.1 + 1 = j.1 then d i + d j else 0)
      - η / 2 * (if j.1 + 1 = i.1 then d j + d i else 0) ≤ (inner ℂ (z - P i z) (z - P j z)).re := fun i j => by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      rw [ite_eq_right hne, ite_eq_right (show ¬ j.1 + 1 = i.1 by omega)]
      by_cases h1 : i.1 + 1 = j.1
      · rw [ite_eq_left h1]
        linarith [hadj i j h1]
      · rw [ite_eq_right h1]
        have := symProj_inner_sub_nonneg_of_comm (hP i) (hP j) (hcomm i j (by omega)) z
        linarith
    · have he : i = j := Fin.ext h
      subst he
      rw [ite_eq_left rfl, ite_eq_right (show ¬ i.1 + 1 = i.1 by omega), ← hdi, symProj_re_inner_sub (hP i)]
      have : (inner ℂ (z - P i z) (z - P i z)).re = ‖z - P i z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [this]
      linarith
    · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      rw [ite_eq_right hne, ite_eq_right (show ¬ i.1 + 1 = j.1 by omega), hsymm]
      by_cases h1 : j.1 + 1 = i.1
      · rw [ite_eq_left h1]
        linarith [hadj j i h1]
      · rw [ite_eq_right h1]
        have := symProj_inner_sub_nonneg_of_comm (hP j) (hP i) (hcomm j i (by omega)) z
        linarith
  have hexp : ‖complSum P z‖ ^ 2 = ∑ i, ∑ j, (inner ℂ (z - P i z) (z - P j z)).re := by
    have h1 : ‖complSum P z‖ ^ 2 = (inner ℂ (complSum P z) (complSum P z)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [h1, complSum_apply, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Complex.re_sum]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpair i j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
  rw [Finset.sum_comm (f := fun i j : Fin N => if j.1 + 1 = i.1 then d j + d i else 0)] at hsum
  have hn := mul_le_mul_of_nonneg_left (sum_neighbour_le hd0) (div_nonneg hη zero_le_two)
  rw [hexp, re_inner_complSum]
  simp only [hdi]
  linarith

/-- **Some positive gap.** Finitely many projections whose common fixed vectors are fixed by the projection `F` satisfy
`Σᵢ (1 − Pᵢ) ≥ Δ (1 − F)` for some `Δ > 0`. -/
theorem exists_symProj_gap {κ : Type*} [Fintype κ] {P : κ → V →ₗ[ℂ] V} {F : V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) (hF : F.IsSymmetricProjection)
    (hker : ∀ x, (∀ i, P i x = x) → F x = x) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ x, Δ * (inner ℂ x (x - F x)).re ≤ ∑ i, (inner ℂ x (x - P i x)).re := by
  classical
  have hH := complSum_isPositive hP
  obtain ⟨l, hl⟩ : ∃ l, l = hH.isSymmetric.eigenvalues rfl := ⟨_, rfl⟩
  have hl0 : ∀ i, 0 ≤ l i := fun i => by rw [hl]; exact hH.nonneg_eigenvalues rfl i
  -- the least nonzero eigenvalue, or `1`
  obtain ⟨Δ, hΔ, hle⟩ : ∃ Δ : ℝ, 0 < Δ ∧ ∀ i, l i = 0 ∨ Δ ≤ l i := by
    let s : Finset ℝ := insert 1 ((Finset.univ.image l).filter fun t => t ≠ 0)
    have hs : s.Nonempty := Finset.insert_nonempty _ _
    refine ⟨s.min' hs, ?_, fun i => ?_⟩
    · have hm := s.min'_mem hs
      rcases Finset.mem_insert.1 hm with h | h
      · rw [h]; exact one_pos
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h1
        exact lt_of_le_of_ne (hi ▸ hl0 i) (Ne.symm h2)
    · by_cases h : l i = 0
      · exact Or.inl h
      · exact Or.inr (s.min'_le _ (Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem l (Finset.mem_univ i), h⟩)))
  refine ⟨Δ, hΔ, fun x => ?_⟩
  rw [← re_inner_complSum]
  exact gap_of_eigenvalues_ge hH.isSymmetric hF
    (fun z hz => hker z fun i => fixed_of_complSum_eq_zero hP hz i) hΔ.le (fun i => by rw [← hl]; exact hle i) x

end Projections

/-! ## Conditional expectations with the Hilbert–Schmidt pairing -/

section HSGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem IsCondExp.isSymmetricProjection_hsOp {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) :
    (hsOp E).IsSymmetricProjection := by
  refine ⟨LinearMap.ext fun x => ?_, fun x y => ?_⟩
  · obtain ⟨X, rfl⟩ := vecE.surjective x
    rw [Module.End.mul_apply, hsOp_vecE, hsOp_vecE, hE.idem]
  · obtain ⟨X, rfl⟩ := vecE.surjective x
    obtain ⟨Y, rfl⟩ := vecE.surjective y
    rw [hsOp_vecE, hsOp_vecE, inner_vecE, inner_vecE, ← hE.map_conjTranspose, hE.trace_mul]

/-- **Gap of a chain of conditional expectations.** Conditional expectations `E₀, …, E_{N−1}` in which non-neighbours
commute, and neighbours satisfy `‖(E_{i+1} Eᵢ − G) X‖_HS ≤ η ‖X‖_HS` for a conditional expectation `G` below both,
satisfy `(1 − 2 η) ⟨X, X − F X⟩ ≤ Σᵢ ⟨X, X − Eᵢ X⟩`, if `F` fixes every common fixed point. -/
theorem hsGap_chain {N : ℕ} {E : Fin N → Mat →ₗ[ℂ] Mat} {F : Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    (hF : IsCondExp F) (hker : ∀ X, (∀ i, E i X = X) → F X = X)
    (hcomm : ∀ i j : Fin N, i.1 + 1 < j.1 → ∀ X, E i (E j X) = E j (E i X)) {η : ℝ} (hη : 0 ≤ η)
    (hover : ∀ i j : Fin N, i.1 + 1 = j.1 → ∃ G : Mat →ₗ[ℂ] Mat, IsCondExp G ∧ (∀ X, E i (G X) = G X) ∧
      (∀ X, E j (G X) = G X) ∧
      ∀ X, hsRe (E j (E i X) - G X) (E j (E i X) - G X) ≤ η ^ 2 * hsRe X X) (X : Mat) :
    (1 - 2 * η) * hsRe X (X - F X) ≤ ∑ i, hsRe X (X - E i X) := by
  have h := symProj_gap_chain (P := fun i => hsOp (E i)) (F := hsOp F)
    (fun i => (hE i).isSymmetricProjection_hsOp) hF.isSymmetricProjection_hsOp ?_ ?_ hη ?_ (vecE X)
  · simpa only [re_inner_vecE_sub_hsOp] using h
  · intro x hx
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    rw [hsOp_vecE, hker Y fun i => vecE.injective (by rw [← hsOp_vecE]; exact hx i)]
  · intro i j hij x
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, hcomm i j hij]
  · intro i j hij
    obtain ⟨G, hG, h1, h2, h3⟩ := hover i j hij
    refine ⟨hsOp G, hG.isSymmetricProjection_hsOp, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · obtain ⟨Y, rfl⟩ := vecE.surjective x
      simp only [hsOp_vecE, h1]
    · obtain ⟨Y, rfl⟩ := vecE.surjective x
      simp only [hsOp_vecE, h2]
    · obtain ⟨Y, rfl⟩ := vecE.surjective x
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη (norm_nonneg _))).1 ?_
      simp only [hsOp_vecE]
      rw [← map_sub, mul_pow, norm_sq_vecE, norm_sq_vecE]
      exact h3 Y

/-- **Some positive gap** for finitely many conditional expectations whose common fixed points are fixed by `F`. -/
theorem exists_hsGap {κ : Type*} [Fintype κ] {E : κ → Mat →ₗ[ℂ] Mat} {F : Mat →ₗ[ℂ] Mat}
    (hE : ∀ i, IsCondExp (E i)) (hF : IsCondExp F) (hker : ∀ X, (∀ i, E i X = X) → F X = X) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ X, Δ * hsRe X (X - F X) ≤ ∑ i, hsRe X (X - E i X) := by
  obtain ⟨Δ, hΔ, h⟩ := exists_symProj_gap (P := fun i => hsOp (E i)) (F := hsOp F)
    (fun i => (hE i).isSymmetricProjection_hsOp) hF.isSymmetricProjection_hsOp (fun x hx => by
      obtain ⟨Y, rfl⟩ := vecE.surjective x
      rw [hsOp_vecE, hker Y fun i => vecE.injective (by rw [← hsOp_vecE]; exact hx i)])
  refine ⟨Δ, hΔ, fun X => ?_⟩
  simpa only [re_inner_vecE_sub_hsOp] using h (vecE X)

end HSGap

end Rqc
