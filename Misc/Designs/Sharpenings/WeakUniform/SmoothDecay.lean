import Misc.Designs.Sharpenings.WeakUniform.FreeMerging
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Decay

/-!
# The decay of smooth operators, without the one-site twirls

`hsN_smooth_le` (`StrongAdditiveUniform/Decay.lean`) bounds the distance to the Haar average after independent one-site twirls.
For copies of `U` only, the same bound is true for the operator itself, with `Circuit.MergesFree.round` in the place of
`Circuit.Merges.round`.

## Main results

* `hsN_partCE_bigP_giant_le`: partitions with a very large block, where the blocks with fewer than two sites are not twirled;
* `refNorm_mixRef_sq_eq_hsN`: the squared norm of the normalized reference operator is the square of its `refNorm`;
* `Circuit.hsN_run_sub_haarCE_le_of_smooth`: the decay.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux MatchAdd.RelaxAux

variable {n q : ℕ}

/-! ## The partitions with a very large block -/

section Giant

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The twirls of disjoint blocks give at most the squared norm after the twirl of one of them. The blocks need not cover all
sites. -/
theorem hsN_partCE_le_regionCE_of_pairwise (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] {P : List (Finset (Fin n))}
    (hP : P.Pairwise Disjoint) {A : Finset (Fin n)} (hA : A ∈ P) (Z : SecOp n q t 0 α) :
    hsN (partCE t α P Z) ≤ hsN (regionCE t 0 α A Z) := by
  have hp : P.Perm (A :: P.erase A) := List.perm_cons_erase hA
  have hP' : (A :: P.erase A).Pairwise Disjoint := (hp.pairwise_iff fun h => h.symm).1 hP
  rw [partCE_perm t α hP hp, siteTw_partCE_cons]
  exact hsN_map_le (isCondExp_partCE t α (List.pairwise_cons.1 hP').2) _

/-- The twirls of the blocks with at least two sites give at most the squared norm after the twirl of one of them. -/
theorem hsN_partCE_bigP_le_regionCE (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] {Qs : List (Finset (Fin n))}
    (hQs : ValidP Qs) {A : Finset (Fin n)} (hA : A ∈ Qs) (hA2 : 2 ≤ A.card) (Z : SecOp n q t 0 α) :
    hsN (partCE t α (bigP Qs) Z) ≤ hsN (regionCE t 0 α A Z) := by
  have hAb : A ∈ bigP Qs := by
    unfold bigP
    exact List.mem_filter.2 ⟨hA, decide_eq_true hA2⟩
  exact hsN_partCE_le_regionCE_of_pairwise t α (pairwise_bigP hQs) hAb Z

/-- **The twirl of a very large region** after `s + T₂` steps. -/
theorem hsN_regionCE_giant_le {𝒞 : Circuit n} (hq : 2 ≤ q) {s J J' T₂ : ℕ} {z Λ D : ℝ}
    (hs : 𝒞.SmallComps q p p' s J z Λ) (hC : 𝒞.CompDecays q (p + p') J J' z D T₂)
    (hn : J' + 2 * (p + p') ^ 2 ≤ n) {G : Matrix α α ℂ} {Y : SecOp n q p p' α}
    (hY : Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y) (hN : 0 < refNorm (pT (mixRef n q p p' G)))
    {A : Finset (Fin n)} (hAc : (Aᶜ).card ≤ J') :
    hsN (regionCE (p + p') 0 α A (𝒞.run q (p + p') 0 α T₂ (pT (𝒞.run q p p' α s Y)))) ≤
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
  refine (hsN_regionCE_le hq (p + p') A hA2 _).trans ?_
  have h5 := sum_le_sum fun π (_ : π ∈ (univ : Finset (Equiv.Perm (Fin (p + p'))))) => hπ π
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h5
  refine (mul_le_mul_of_nonneg_left h5 zero_le_two).trans (le_of_eq ?_)
  ring

/-- **The partitions with a very large block** after `s + T₂` steps, without the twirls of the blocks with fewer than two
sites. -/
theorem hsN_partCE_bigP_giant_le {𝒞 : Circuit n} (hq : 2 ≤ q) {s J J' T₂ : ℕ} {z Λ D : ℝ}
    (hs : 𝒞.SmallComps q p p' s J z Λ) (hC : 𝒞.CompDecays q (p + p') J J' z D T₂)
    (hn : J' + 2 * (p + p') ^ 2 ≤ n) (hn2 : J' + 2 ≤ n) {G : Matrix α α ℂ} {Y : SecOp n q p p' α}
    (hY : Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y) (hN : 0 < refNorm (pT (mixRef n q p p' G)))
    {Qs : List (Finset (Fin n))} (hQs : ValidP Qs) {A : Finset (Fin n)} (hA : A ∈ Qs) (hAc : (Aᶜ).card ≤ J') :
    hsN (partCE (p + p') α (bigP Qs) (𝒞.run q (p + p') 0 α T₂ (pT (𝒞.run q p p' α s Y)))) ≤
      2 * (p + p').factorial * (D + 5) * refNorm (pT (mixRef n q p p' G)) ^ 2 := by
  have hA2 : 2 ≤ A.card := by
    have h := card_add_card_compl A
    rw [Fintype.card_fin] at h
    omega
  exact (hsN_partCE_bigP_le_regionCE (p + p') α hQs hA hA2 _).trans (hsN_regionCE_giant_le hq hs hC hn hY hN hAc)

end Giant

/-! ## The reference operator -/

section Reference

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The squared norm of the identity is the dimension. -/
theorem hsN_one_eq_natCast {ι : Type*} [Fintype ι] [DecidableEq ι] : hsN (1 : Matrix ι ι ℂ) = Fintype.card ι := by
  simp [hsN]

/-- The squared norm of the normalized reference operator is the square of its `refNorm`. -/
theorem refNorm_mixRef_sq_eq_hsN (hq : 1 ≤ q) (G : Matrix α α ℂ) :
    refNorm (pT (mixRef n q p p' G)) ^ 2 = hsN (mixRef n q p p' G) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (q : ℝ) ^ ((p + p') * n) := ⟨_, rfl⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hD0 : D ≠ 0 := by
    rw [hD]
    exact pow_ne_zero _ hq0
  have h1 := hsN_eq_refNorm_mixRef (n := n) (p := p) (p' := p') hq G
  rw [← hD] at h1
  have h2 : hsN (oneRef n q p p' G) = D * hsN G := by
    unfold oneRef
    rw [hsN_kron, hsN_one_eq_natCast, natCast_card_PReg n q p p', ← hD]
  have h3 : mixRef n q p p' G = ((D⁻¹ : ℝ) : ℂ) • oneRef n q p p' G := by
    unfold mixRef
    rw [hD, ← natCast_card_PReg n q p p', Complex.ofReal_inv, Complex.ofReal_natCast]
  have h4 : hsN (mixRef n q p p' G) = D⁻¹ ^ 2 * (D * hsN G) := by rw [h3, hsN_csmul, h2]
  have h5 : ∀ x : ℝ, D⁻¹ ^ 2 * (D * (D * x)) = x := by
    intro x
    rw [sq, mul_assoc, inv_mul_cancel_left₀ hD0, inv_mul_cancel_left₀ hD0]
  rw [h4, h1, h5]

end Reference

/-! ## The decay -/

section Decay

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **The squared norm after the circuit**, in the distance to the Haar average, if the reference operator does not vanish. -/
theorem hsN_run_smooth_le {𝒞 : Circuit n} (hq : 2 ≤ q) {s J J' T₂ i T₃ : ℕ} {z Λ D μ g : ℝ}
    (hs : 𝒞.SmallComps q p p' s J z Λ) (hΛ : 1 ≤ Λ) (hD : 0 ≤ D) (hC : 𝒞.CompDecays q (p + p') J J' z D T₂)
    (hM : 𝒞.MergesFree q (p + p') μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hgap : 𝒞.HasGap q (p + p') g) (hg : 0 ≤ g)
    (hn : J' + 2 * (p + p') ^ 2 ≤ n) (hn2 : J' + 2 ≤ n) (hi : (1 - μ / 2) ^ i ≤ (J' / n : ℝ) / 2400)
    (hΛJ : Real.log Λ + 1 ≤ (J' : ℝ) / 800) {G : Matrix α α ℂ} {Y : SecOp n q p p' α}
    (hY : Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y) (hN : 0 < refNorm (pT (mixRef n q p p' G))) :
    hsN (𝒞.run q p p' α (s + T₂ + i + T₃) Y - haarCE p p' α Y) ≤
      g ^ T₃ * ((2 * (p + p').factorial * (D + 5) + 1) * refNorm (pT (mixRef n q p p' G)) ^ 2) := by
  have hq1 : 1 ≤ q := by omega
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = refNorm (pT (mixRef n q p p' G)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 𝒞.run q (p + p') 0 α T₂ (pT (𝒞.run q p p' α s Y)) := ⟨_, rfl⟩
  have hN2 : 0 < N ^ 2 := by
    rw [hNd]
    exact pow_pos hN 2
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * (p + p').factorial * (D + 5) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  rw [← hNd, ← hE]
  have hgiant : ∀ Qs : List (Finset (Fin n)), ValidP Qs → ∀ A ∈ Qs, ((Aᶜ).card : ℝ) ≤ (J' / n : ℝ) * n →
      hsN (partCE (p + p') α (bigP Qs) W) ≤ E * N ^ 2 := by
    intro Qs hQs A hA hAc
    rw [div_mul_cancel₀ _ hnR.ne'] at hAc
    rw [hW, hE, hNd]
    exact hsN_partCE_bigP_giant_le hq hs hC hn hn2 hY hN hQs hA (by exact_mod_cast hAc)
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
  have hround := Circuit.MergesFree.round hμ0 hμ1 hM hn1 α W hE0 hN2 hi hgiant hstart
  have hexp : Real.exp (Real.log Λ - (J' / n : ℝ) / 800 * n + 1) ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have e : (J' / n : ℝ) / 800 * n = J' / 800 := by
      field_simp
    linarith only [hΛJ, e]
  replace hround := hround.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hexp) hN2.le)
  obtain ⟨V, hV⟩ : ∃ V, V = 𝒞.run q p p' α (s + T₂ + i) Y := ⟨_, rfl⟩
  have hVN : hsN V ≤ (E + 1) * N ^ 2 := by
    have e : pT V = 𝒞.run q (p + p') 0 α i W := by
      rw [hV, hW, Circuit.run_add, Circuit.run_add, ← run_pT, ← run_pT]
    rw [← hsN_pT, e]
    exact hround
  have e1 : 𝒞.run q p p' α (s + T₂ + i + T₃) Y = 𝒞.run q p p' α T₃ V := by
    rw [Circuit.run_add, hV]
  have e2 : haarCE p p' α V = haarCE p p' α Y := by
    rw [hV]
    exact SiteLaw.haarCE_ch _ Y
  rw [e1, ← e2]
  exact (hgap p p' le_rfl α V T₃).trans (mul_le_mul_of_nonneg_left hVN (pow_nonneg hg T₃))

/-- **The squared norm after the circuit**, in the distance to the Haar average, for copies of both kinds. -/
theorem hsN_run_smooth_le_mixRef {𝒞 : Circuit n} (hq : 2 ≤ q) {s J J' T₂ i T₃ : ℕ} {z Λ D μ g : ℝ}
    (hs : 𝒞.SmallComps q p p' s J z Λ) (hΛ : 1 ≤ Λ) (hD : 0 ≤ D) (hC : 𝒞.CompDecays q (p + p') J J' z D T₂)
    (hM : 𝒞.MergesFree q (p + p') μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hgap : 𝒞.HasGap q (p + p') g) (hg : 0 ≤ g)
    (hn : J' + 2 * (p + p') ^ 2 ≤ n) (hn2 : J' + 2 ≤ n) (hi : (1 - μ / 2) ^ i ≤ (J' / n : ℝ) / 2400)
    (hΛJ : Real.log Λ + 1 ≤ (J' : ℝ) / 800) {G : Matrix α α ℂ} {Y : SecOp n q p p' α}
    (hY : Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y) :
    hsN (𝒞.run q p p' α (s + T₂ + i + T₃) Y - haarCE p p' α Y) ≤
      g ^ T₃ * ((2 * (p + p').factorial * (D + 5) + 1) * hsN (mixRef n q p p' G)) := by
  have hq1 : 1 ≤ q := by omega
  rcases (refNorm_nonneg (pT (mixRef n q p p' G))).eq_or_lt with h0 | hN
  · -- the operator vanishes, and both sides are zero
    have hG : hsN G = 0 := by
      rw [hsN_eq_refNorm_mixRef (n := n) (p := p) (p' := p') hq1 G, ← h0, zero_pow two_ne_zero, mul_zero]
    have hΛ0 : 0 ≤ Λ := by linarith only [hΛ]
    have hY0 := hY.hsN_le (div_nonneg hΛ0 (Nat.cast_nonneg _))
    rw [hG, mul_zero] at hY0
    have h1 := (hgap p p' le_rfl α Y (s + T₂ + i + T₃)).trans (mul_le_mul_of_nonneg_left hY0 (pow_nonneg hg _))
    rw [mul_zero] at h1
    have hE0 : (0 : ℝ) ≤ 2 * (p + p').factorial * (D + 5) + 1 := by positivity
    exact h1.trans (mul_nonneg (pow_nonneg hg _) (mul_nonneg hE0 (hsN_nonneg _)))
  · rw [← refNorm_mixRef_sq_eq_hsN (n := n) (p := p) (p' := p') hq1 G]
    exact hsN_run_smooth_le hq hs hΛ hD hC hM hμ0 hμ1 hgap hg hn hn2 hi hΛJ hY hN

end Decay

/-- **The decay of smooth operators**, in the squared distance to the Haar average. -/
theorem Circuit.hsN_run_sub_haarCE_le_of_smooth {𝒞 : Circuit n} (hq : 2 ≤ q) {t s J J' T₂ i T₃ : ℕ} {z Λ D μ g : ℝ}
    (hs : 𝒞.SmallComps q t 0 s J z Λ) (hΛ : 1 ≤ Λ) (hD : 0 ≤ D) (hC : 𝒞.CompDecays q t J J' z D T₂)
    (hM : 𝒞.MergesFree q t μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hgap : 𝒞.HasGap q t g) (hg : 0 ≤ g)
    (_hJ1 : 1 ≤ J') (hn : J' + 2 * t ^ 2 ≤ n) (hn2 : J' + 2 ≤ n) (hi : (1 - μ / 2) ^ i ≤ (J' / n : ℝ) / 2400)
    (hΛJ : Real.log Λ + 1 ≤ (J' : ℝ) / 800) (α : Type) [Fintype α] [DecidableEq α] {G : Matrix α α ℂ}
    {Y : SecOp n q t 0 α} (hY : Smooth (Λ / Fintype.card (PReg n q t 0 × Unit)) G Y) :
    hsN (𝒞.run q t 0 α (s + T₂ + i + T₃) Y - haarCE t 0 α Y) ≤
      g ^ T₃ * ((2 * t.factorial * (D + 5) + 1) * hsN (mixRef n q t 0 G)) := by
  have hC' : 𝒞.CompDecays q (t + 0) J J' z D T₂ := hC
  have hM' : 𝒞.MergesFree q (t + 0) μ := hM
  have hgap' : 𝒞.HasGap q (t + 0) g := hgap
  have hn' : J' + 2 * (t + 0) ^ 2 ≤ n := hn
  have h := hsN_run_smooth_le_mixRef (T₃ := T₃) hq hs hΛ hD hC' hM' hμ0 hμ1 hgap' hg hn' hn2 hi hΛJ hY
  exact h

end StrongKDesign.UnifAdd

end
