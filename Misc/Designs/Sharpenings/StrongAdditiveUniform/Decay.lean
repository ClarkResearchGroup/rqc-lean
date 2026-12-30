import Misc.Designs.Sharpenings.MatchingStrongAdditive.Relaxation
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SiteTwirl
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SmoothCaps

/-!
# The decay of smooth operators

`Circuit.traceNorm_smooth_le`: for a smooth operator `Y` with a positive definite reference `G`, the circuit with `s +
T₂ + i + T₃` steps, followed by the independent one-site twirls, is within `tr G · √((2 (p+p')! (D+5) + 2) g ^ T₃)` of
the Haar average in trace norm. The steps are: small components after `s` steps, their recursion for `T₂` steps (this
bounds the partitions with a very large block), one round of merging with `i` steps, and the gap for `T₃` steps. The
reference is removed by scaling with the inverse fourth root of `G`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux MatchAdd.RelaxAux

variable {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The partial transpose commutes with the average over a circuit. -/
theorem run_pT (𝒞 : Circuit n) (u : ℕ) (W : SecOp n q p p' α) :
    𝒞.run q (p + p') 0 α u (pT W) = pT (𝒞.run q p p' α u W) :=
  (SiteLaw.pT_ch _ W).symm

/-- A sum over the subsets of `R` is at most the empty term plus the sum over the sets of size between `1` and `J`. -/
theorem sum_powerset_le_small {R : Finset (Fin n)} {J : ℕ} (hR : R.card ≤ J) (f : Finset (Fin n) → ℝ) (hf : ∀ B, 0 ≤ f B) :
    ∑ B ∈ R.powerset, f B ≤ (∑ B : Finset (Fin n), if 1 ≤ B.card ∧ B.card ≤ J then f B else 0) + f ∅ := by
  have h1 : ∀ B ∈ R.powerset, f B ≤ (if 1 ≤ B.card ∧ B.card ≤ J then f B else 0) + (if B = ∅ then f ∅ else 0) := by
    intro B hB
    have hBc : B.card ≤ J := (card_le_card (mem_powerset.1 hB)).trans hR
    by_cases h : B = ∅
    · subst h
      simp
    · rw [ite_eq_left ⟨card_pos.2 (nonempty_iff_ne_empty.2 h), hBc⟩, ite_eq_right h, add_zero]
  have h2 : ∀ B : Finset (Fin n), 0 ≤ (if 1 ≤ B.card ∧ B.card ≤ J then f B else 0) + (if B = ∅ then f ∅ else 0) := by
    intro B
    refine add_nonneg ?_ ?_
    · split_ifs
      exacts [hf B, le_rfl]
    · split_ifs
      exacts [hf ∅, le_rfl]
  refine (sum_le_sum h1).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun B _ _ => h2 B).trans (le_of_eq ?_))
  rw [sum_add_distrib, sum_ite_eq' univ (∅ : Finset (Fin n)) (fun _ => f ∅), ite_eq_left (mem_univ _)]

/-- **The partitions with a very large block** after `s + T₂` steps. -/
theorem hsN_partCE_giant_le {𝒞 : Circuit n} (hq : 2 ≤ q) {s J J' T₂ : ℕ} {z Λ D : ℝ}
    (hs : 𝒞.SmallComps q p p' s J z Λ) (hC : 𝒞.CompDecays q (p + p') J J' z D T₂)
    (hn : J' + 2 * (p + p') ^ 2 ≤ n) {G : Matrix α α ℂ} {Y : SecOp n q p p' α}
    (hY : Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y) (hN : 0 < refNorm (pT (mixRef n q p p' G)))
    {Qs : List (Finset (Fin n))} (hQs : ValidP Qs) {A : Finset (Fin n)} (hA : A ∈ Qs) (hAc : (Aᶜ).card ≤ J') :
    hsN (partCE (p + p') α Qs (𝒞.run q (p + p') 0 α T₂ (pT (𝒞.run q p p' α s Y)))) ≤
      2 * (p + p').factorial * (D + 5) * refNorm (pT (mixRef n q p p' G)) ^ 2 := by
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = refNorm (pT (mixRef n q p p' G)) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = pT (𝒞.run q p p' α s Y) := ⟨_, rfl⟩
  rw [← hZ, ← hNd]
  rw [← hNd] at hN
  -- at every time the operator is a smooth operator after `s` steps
  have htime : ∀ u, 𝒞.run q (p + p') 0 α u Z = pT (𝒞.run q p p' α s (𝒞.run q p p' α u Y)) := by
    intro u
    rw [hZ, run_pT, ← Circuit.run_add, ← Circuit.run_add, Nat.add_comm s u]
  have hsm : ∀ (u : ℕ) (π : Equiv.Perm (Fin (p + p'))) (B : Finset (Fin n)), B.card ≤ J →
      compNorm π B (𝒞.run q (p + p') 0 α u Z) ≤ (if B.card = 0 then 2 else z ^ B.card) * N := by
    intro u π B hB
    rw [htime, hNd]
    exact hs α G _ (hY.ch _) π B hB
  have hπ : ∀ π : Equiv.Perm (Fin (p + p')),
      ∑ B ∈ Aᶜ.powerset, compNorm π B (𝒞.run q (p + p') 0 α T₂ Z) ^ 2 ≤ (D + 5) * N ^ 2 := by
    intro π
    have h1 := hC α Z π N hN fun u B hB1 hB => by
      have h := hsm u π B hB
      rwa [ite_eq_right (by omega)] at h
    have h2 : compNorm π ∅ (𝒞.run q (p + p') 0 α T₂ Z) ≤ 2 * N := by
      have h := hsm T₂ π ∅ (by simp)
      rwa [ite_eq_left card_empty] at h
    have h3 := pow_le_pow_left₀ (compNorm_nonneg π ∅ _) h2 2
    have h4 := sum_powerset_le_small hAc (fun B => compNorm π B (𝒞.run q (p + p') 0 α T₂ Z) ^ 2) fun _ => sq_nonneg _
    linarith only [h1, h3, h4, sq_nonneg N]
  have hA2 : 2 * (p + p') ^ 2 ≤ A.card := by
    have h := card_add_card_compl A
    rw [Fintype.card_fin] at h
    omega
  refine (hsN_partCE_le_regionCE (p + p') α hQs hA _).trans ((hsN_regionCE_le hq (p + p') A hA2 _).trans ?_)
  have h5 := sum_le_sum fun π (_ : π ∈ (univ : Finset (Equiv.Perm (Fin (p + p'))))) => hπ π
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h5
  refine (mul_le_mul_of_nonneg_left h5 zero_le_two).trans (le_of_eq ?_)
  ring

/-- The squared norm of the reference operator, in terms of `refNorm`. -/
theorem hsN_eq_refNorm_mixRef (hq : 1 ≤ q) (G : Matrix α α ℂ) :
    hsN G = (q : ℝ) ^ ((p + p') * n) * refNorm (pT (mixRef n q p p' G)) ^ 2 := by
  have h := hsN_traceOut_eq_refNorm hq (mixRef n q p p' G)
  rwa [traceOut_mixRef hq] at h

/-- **The squared norm after the circuit and the one-site twirls**, in the distance to the Haar average. -/
theorem hsN_smooth_le {𝒞 : Circuit n} (hq : 2 ≤ q) {s J J' T₂ i T₃ : ℕ} {z Λ D μ g : ℝ}
    (hs : 𝒞.SmallComps q p p' s J z Λ) (hΛ : 1 ≤ Λ) (hD : 0 ≤ D) (hC : 𝒞.CompDecays q (p + p') J J' z D T₂)
    (hM : 𝒞.Merges q (p + p') μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hgap : 𝒞.HasGap q (p + p') g) (hg : 0 ≤ g)
    (hJ1 : 1 ≤ J') (hn : J' + 2 * (p + p') ^ 2 ≤ n) (hi : (1 - μ / 2) ^ i ≤ (J' / n : ℝ) / 2400)
    (hΛJ : Real.log Λ + 1 ≤ (J' : ℝ) / 800) {G : Matrix α α ℂ} {Y : SecOp n q p p' α}
    (hY : Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y) (hN : 0 < refNorm (pT (mixRef n q p p' G))) :
    hsN (siteTwAll p p' α (𝒞.run q p p' α (s + T₂ + i + T₃) Y) - haarCE p p' α Y) ≤
      g ^ T₃ * ((2 * (p + p').factorial * (D + 5) + 1) * refNorm (pT (mixRef n q p p' G)) ^ 2) := by
  have hq1 : 1 ≤ q := by omega
  have : NeZero q := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hJR : (0 : ℝ) < J' := by exact_mod_cast hJ1
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = refNorm (pT (mixRef n q p p' G)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 𝒞.run q (p + p') 0 α T₂ (pT (𝒞.run q p p' α s Y)) := ⟨_, rfl⟩
  have hN2 : 0 < N ^ 2 := by
    rw [hNd]
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * (p + p').factorial * (D + 5) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  rw [← hNd, ← hE]
  have hgiant : ∀ Qs : List (Finset (Fin n)), ValidP Qs → ∀ A ∈ Qs, ((Aᶜ).card : ℝ) ≤ (J' / n : ℝ) * n →
      hsN (partCE (p + p') α Qs W) ≤ E * N ^ 2 := by
    intro Qs hQs A hA hAc
    rw [div_mul_cancel₀ _ hnR.ne'] at hAc
    rw [hW, hE, hNd]
    exact hsN_partCE_giant_le hq hs hC hn hY hN hQs hA (by exact_mod_cast hAc)
  have hstart : hsN W ≤ (E + Real.exp (Real.log Λ)) * N ^ 2 := by
    have e : W = pT (𝒞.run q p p' α T₂ (𝒞.run q p p' α s Y)) := by rw [hW, run_pT]
    have hsm : Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G (𝒞.run q p p' α T₂ (𝒞.run q p p' α s Y)) :=
      (hY.ch _).ch _
    have h1 := hsm.hsN_le (div_nonneg hΛ0.le (Nat.cast_nonneg _))
    have hcard : (Fintype.card (PReg n q p p' × Unit) : ℝ) = (q : ℝ) ^ ((p + p') * n) := by
      rw [Fintype.card_prod, Fintype.card_unit, mul_one, natCast_card_PReg]
    have hq0 : (q : ℝ) ^ ((p + p') * n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    rw [hsN_eq_refNorm_mixRef (n := n) (p := p) (p' := p') hq1 G, ← hNd, hcard, ← mul_assoc,
      div_mul_cancel₀ _ hq0] at h1
    rw [e, hsN_pT, Real.exp_log hΛ0]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hE0]) hN2.le)
  have hround := Circuit.Merges.round hμ0 hμ1 hM hn1 α W hE0 hN2 (div_pos hJR hnR) hi hgiant hstart
  have hexp : Real.exp (Real.log Λ - (J' / n : ℝ) / 800 * n + 1) ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have e : (J' / n : ℝ) / 800 * n = J' / 800 := by
      field_simp
    linarith only [hΛJ, e]
  replace hround := hround.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hexp) hN2.le)
  obtain ⟨V, hV⟩ : ∃ V, V = siteTwAll p p' α (𝒞.run q p p' α (s + T₂ + i) Y) := ⟨_, rfl⟩
  have hVN : hsN V ≤ (E + 1) * N ^ 2 := by
    have e : pT V = partCE (p + p') α (singlesP n) (𝒞.run q (p + p') 0 α i W) := by
      rw [hV, pT_siteTwAll, hW, ← run_pT, Circuit.run_add, Circuit.run_add, ← run_pT]
    rw [← hsN_pT, e]
    exact hround
  have e1 : siteTwAll p p' α (𝒞.run q p p' α (s + T₂ + i + T₃) Y) = 𝒞.run q p p' α T₃ V := by
    rw [Circuit.run_add, siteTwAll_run, hV]
  have e2 : haarCE p p' α V = haarCE p p' α Y := by
    rw [hV, haarCE_siteTwAll]
    exact SiteLaw.haarCE_ch _ Y
  rw [e1, ← e2]
  exact (hgap p p' le_rfl α V T₃).trans (mul_le_mul_of_nonneg_left hVN (pow_nonneg hg T₃))

/-- Operators on the reference pass through every list of gates. -/
theorem chanList_ref (g g' : Matrix α α ℂ) (l : List (Edge n)) (X : SecOp n q p p' α) :
    chanList p p' α l (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * X *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g')) =
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * chanList p p' α l X *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g') := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have h : ∀ h : Matrix α α ℂ, gateCE p p' α e ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ h) =
        (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ h := fun h => gateCE_oneRef e h
    rw [chanList_cons, chanList_cons, (isCondExp_gateCE p p' α e).map_mul_mul_of_fixed (h g) (h g'), ih]

/-- Operators on the reference pass through the average over a circuit. -/
theorem run_ref (𝒞 : Circuit n) (u : ℕ) (g g' : Matrix α α ℂ) (X : SecOp n q p p' α) :
    𝒞.run q p p' α u (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * X *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g')) =
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * 𝒞.run q p p' α u X *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g') := by
  unfold Circuit.run
  rw [SiteLaw.ch_apply, SiteLaw.ch_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [chanList_ref, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq α] in
/-- A smooth operator stays smooth under scaling of the reference. -/
theorem Smooth.ref_conj {c : ℝ} {G : Matrix α α ℂ} {Y : SecOp n q p p' α} (h : Smooth c G Y) {Q : Matrix α α ℂ}
    (hQ : Qᴴ = Q) :
    Smooth c (Q * G * Q) (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q) * Y *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q)) := by
  obtain ⟨u, hu⟩ : ∃ u : SecOp n q p p' α, u = (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q := ⟨_, rfl⟩
  have huh : uᴴ = u := by rw [hu, conjTranspose_ref hQ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := h.pos.mul_mul_conjTranspose_same u
    rwa [huh, hu] at h1
  · have h1 := h.ref_pos.mul_mul_conjTranspose_same Q
    rwa [hQ] at h1
  · have h1 := h.le.mul_mul_conjTranspose_same u
    have e : u * oneRef n q p p' G * u = oneRef n q p p' (Q * G * Q) := by
      unfold oneRef
      rw [hu, ref_mul_ref, ref_mul_ref]
    rwa [huh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e, hu] at h1
  · have h1 := h.traceOut_le.mul_mul_conjTranspose_same Q
    rwa [hQ, Matrix.mul_sub, Matrix.sub_mul, ← traceOut_ref_mul_ref] at h1

/-- **The decay of smooth operators.** -/
theorem Circuit.traceNorm_smooth_le {𝒞 : Circuit n} (hq : 2 ≤ q) {p p' s J J' T₂ i T₃ : ℕ} {z Λ D μ g : ℝ}
    (hs : 𝒞.SmallComps q p p' s J z Λ) (hΛ : 1 ≤ Λ) (hD : 0 ≤ D) (hC : 𝒞.CompDecays q (p + p') J J' z D T₂)
    (hM : 𝒞.Merges q (p + p') μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hgap : 𝒞.HasGap q (p + p') g) (hg : 0 ≤ g)
    (hJ1 : 1 ≤ J') (hn : J' + 2 * (p + p') ^ 2 ≤ n) (hi : (1 - μ / 2) ^ i ≤ (J' / n : ℝ) / 2400)
    (hΛJ : Real.log Λ + 1 ≤ (J' : ℝ) / 800) {α : Type} [Fintype α] [DecidableEq α] {G : Matrix α α ℂ} (hG : G.PosDef)
    {Y : SecOp n q p p' α} (hY : Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y) :
    ApproxDesign.traceNorm (siteTwAll p p' α (𝒞.run q p p' α (s + T₂ + i + T₃) Y) - haarCE p p' α Y) ≤
      G.trace.re * √((2 * (p + p').factorial * (D + 5) + 2) * g ^ T₃) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨P, Q, hP, hQ, hPQ, hQP, hP4, -⟩ := Rqc.exists_fourth_root hG
  obtain ⟨a, ha⟩ : ∃ a : SecOp n q p p' α, a = (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ P := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : SecOp n q p p' α, u = (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q := ⟨_, rfl⟩
  have hau : a * u = 1 := by rw [ha, hu, ref_mul_ref, hPQ, one_kronecker_one]
  have hua : u * a = 1 := by rw [ha, hu, ref_mul_ref, hQP, one_kronecker_one]
  have hah : aᴴ = a := by rw [ha, conjTranspose_ref hP]
  obtain ⟨Y', hY'd⟩ : ∃ Y' : SecOp n q p p' α, Y' = u * Y * u := ⟨_, rfl⟩
  have hY' : Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) (Q * G * Q) Y' := by
    rw [hY'd, hu]
    exact hY.ref_conj hQ
  have hYY : a * Y' * a = Y := by
    calc a * Y' * a = a * u * Y * (u * a) := by
          rw [hY'd]
          simp only [Matrix.mul_assoc]
      _ = Y := by rw [hau, hua, Matrix.one_mul, Matrix.mul_one]
  have hG' : Q * G * Q = P * P := by
    calc Q * G * Q = (Q * P) * P * P * (P * Q) := by
          rw [← hP4]
          simp only [Matrix.mul_assoc]
      _ = P * P := by rw [hQP, hPQ, Matrix.one_mul, Matrix.mul_one]
  have hGh : hsN (Q * G * Q) = G.trace.re := by
    show ((Q * G * Q)ᴴ * (Q * G * Q)).trace.re = _
    rw [hG', conjTranspose_mul, hP, hP4]
  have hG0 : 0 ≤ G.trace.re := (Complex.nonneg_iff.1 hG.posSemidef.trace_nonneg).1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : SecOp n q p p' α → SecOp n q p p' α,
      ∀ X, Φ X = siteTwAll p p' α (𝒞.run q p p' α (s + T₂ + i + T₃) X) - haarCE p p' α X := ⟨_, fun _ => rfl⟩
  rw [← hΦ]
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  -- `Φ` commutes with operators on the reference
  have hΦY : Φ Y = a * Φ Y' * a := by
    have h1 : Φ (a * Y' * a) = a * Φ Y' * a := by
      rw [hΦ, hΦ, ha, run_ref, siteTwAll_ref, hE.map_mul_mul_of_fixed (haarCE_ref P) (haarCE_ref P),
        Matrix.mul_sub, Matrix.sub_mul]
    rwa [hYY] at h1
  have hB : (Φ Y')ᴴ = Φ Y' := by
    have h1 : (Φ Y').IsHermitian := by
      rw [hΦ]
      exact (posSemidef_siteTwAll (SiteLaw.posSemidef_ch _ hY'.pos)).isHermitian.sub
        (hE.posSemidef _ hY'.pos).isHermitian
    exact h1.eq
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = (2 * (p + p').factorial * (D + 5) + 1) * g ^ T₃ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCd]
    exact mul_nonneg (by positivity) (pow_nonneg hg _)
  have hcard : (Fintype.card (PReg n q p p') : ℝ) = (q : ℝ) ^ ((p + p') * n) := natCast_card_PReg _ _ _ _
  have hkey : Fintype.card (PReg n q p p') * hsN (Φ Y') ≤ C * G.trace.re := by
    rcases isEmpty_or_nonempty α with hα | hα
    · have h0 : hsN (Φ Y') = 0 := by
        rw [hsN_eq_sum]
        simp
      rw [h0, mul_zero]
      exact mul_nonneg hC0 hG0
    · have htr : 0 < G.trace.re := (Complex.pos_iff.1 hG.trace_pos).1
      have href := hsN_eq_refNorm_mixRef (n := n) (p := p) (p' := p') hq1 (Q * G * Q)
      rw [hGh, ← hcard] at href
      have hN : 0 < refNorm (pT (mixRef n q p p' (Q * G * Q))) := by
        refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
        rw [← h, zero_pow two_ne_zero, mul_zero] at href
        exact htr.ne' href
      have h1 := hsN_smooth_le (i := i) (T₃ := T₃) hq hs hΛ hD hC hM hμ0 hμ1 hgap hg hJ1 hn hi hΛJ hY' hN
      rw [← hΦ] at h1
      refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [hCd, href]
      ring
  have h1 := ApproxDesign.traceNorm_mul_mul_sq_le hah hB
  rw [← hΦY] at h1
  have h2 : (a * a * (a * a)).trace.re = Fintype.card (PReg n q p p') * G.trace.re := by
    have e : a * a * (a * a) = (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ G := by
      rw [ha, ref_mul_ref, ref_mul_ref, hP4]
    rw [e, trace_kronecker, trace_one, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have h3 : (Φ Y' * Φ Y').trace.re = hsN (Φ Y') := by
    unfold hsN
    rw [hB]
  rw [h2, h3] at h1
  have h4 : ApproxDesign.traceNorm (Φ Y) ^ 2 ≤ G.trace.re ^ 2 * C := by
    refine h1.trans ?_
    calc (Fintype.card (PReg n q p p') : ℝ) * G.trace.re * hsN (Φ Y')
        = G.trace.re * (Fintype.card (PReg n q p p') * hsN (Φ Y')) := by ring
      _ ≤ G.trace.re * (C * G.trace.re) := mul_le_mul_of_nonneg_left hkey hG0
      _ = G.trace.re ^ 2 * C := by ring
  have h5 : C ≤ (2 * (p + p').factorial * (D + 5) + 2) * g ^ T₃ := by
    rw [hCd]
    exact mul_le_mul_of_nonneg_right (by linarith only) (pow_nonneg hg _)
  refine (Real.le_sqrt_of_sq_le (h4.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hG0]

end StrongKDesign.UnifAdd

end
