import Designs.Graphs.GraphPacking
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Main

/-!
# Random edges of a graph with large cuts: small blocks, decay, and the assembly of the parts

* `looseRare_minCut`: small blocks are rare after `C E/c` random edges. The proof is that of `looseRare_randomEdges`,
  with the rate `c/E` in `looseRare_mean`.
* `iterate_edgeStep_minCut_le`: every random edge lowers coefficients that vanish off the transient sets by a factor
  `exp (- (1 - 2u) c/E)`.
* `edgeStep_le_sub_cut`: one random edge lowers a coefficient at `A` in proportion to the probability that the edge
  separates `A`.
* `abs_mean_relDev_le_of_rate`: `RandomEdges.MainProof.abs_mean_relDev_le_of` with the factor `ρ` of the last `m` edges as
  a hypothesis.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

open StrongDesign StrongKDesign MainSteps

variable {n : ℕ} {q : ℝ}

/-- The probability that a random edge leaves a set that is neither empty nor full is at least `c/E`. -/
theorem inv_edges_div_cut_le_cutW (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) {c : ℕ}
    (hc : G.IsEdgeConnected c) (A : Finset (Fin n)) (h0 : A ≠ ∅) (h1 : A ≠ univ) :
    ((reE G : ℝ) / c)⁻¹ ≤ cutW (reW G) A := by
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hG
  have h2 : (c : ℝ) ≤ ((SetChain.bd G A).card : ℝ) := by
    exact_mod_cast card_bd_ge_of_isEdgeConnected hc (Finset.nonempty_iff_ne_empty.2 h0) h1
  have h3 : cutW (reW G) A = ((SetChain.bd G A).card : ℝ) / (reE G : ℝ) := cutW_reW G A
  rw [h3, inv_div]
  exact div_le_div_of_nonneg_right h2 hE.le

/-- `1 ≤ E/c`. -/
theorem one_le_edges_div_cut (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) {c : ℕ}
    (hc1 : 1 ≤ c) (hc : G.IsEdgeConnected c) : (1 : ℝ) ≤ (reE G : ℝ) / c := by
  have hE : 0 < reE G := reE_pos hn hG
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  obtain ⟨u, hu⟩ : ∃ u : Fin n, u = (⟨0, by omega⟩ : Fin n) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v = (⟨1, by omega⟩ : Fin n) := ⟨_, rfl⟩
  have huv : v ≠ u := by
    intro h
    rw [hu, hv] at h
    have h' : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  have hne : ({u} : Finset (Fin n)) ≠ univ := by
    intro h
    have h' : v ∈ ({u} : Finset (Fin n)) := by
      rw [h]
      exact Finset.mem_univ v
    exact huv (Finset.mem_singleton.1 h')
  have h1 : ((reE G : ℝ) / c)⁻¹ ≤ cutW (reW G) {u} :=
    inv_edges_div_cut_le_cutW hn G hG hc {u} (Finset.singleton_ne_empty u) hne
  have h2 : cutW (reW G) {u} ≤ ∑ e, reW G e := by
    unfold cutW
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => reW_nonneg G e
  rw [sum_reW hE] at h2
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (div_pos hE0 hc0).le
  rw [mul_inv_cancel₀ (div_pos hE0 hc0).ne', mul_one] at h3
  exact h3

/-- **Small blocks are rare**, random edges of a graph with large cuts. -/
theorem looseRare_minCut (hq : 2 ≤ q) (c₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n T c : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → G.Connected → 1 ≤ c →
      G.IsEdgeConnected c → C * ((reE G : ℝ) / c) ≤ T → ∀ a : Config n,
        LooseRare q c₀ η (meanAct q (reW G) T (pointDensity q a)) := by
  have hq1 : 1 < q := by linarith
  have hr := signCost_pos hq1
  have hm0 := pPrime_pos hq1
  have hm1 := pPrime_le_one hq1
  have hK0 : 0 < 2 * (1 + signCost q) := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min 1 (η / (2 * (1 + signCost q))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min one_pos (div_pos hη hK0)
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact min_le_left _ _
  have hδη : δ * (2 * (1 + signCost q)) ≤ η := by
    have h1 : δ ≤ η / (2 * (1 + signCost q)) := by
      rw [hδdef]
      exact min_le_right _ _
    exact (le_div_iff₀ hK0).1 h1
  obtain ⟨ε, κ, hε, hκ, hκ1⟩ := LooseMean.exists_eps hq1
  -- the constant for the first part
  have hs0 : 0 < ε / signCost q := div_pos hε hr
  have ha0 : 0 < pPrime q / 4 := div_pos hm0 four_pos
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (ε / signCost q)⁻¹ / (pPrime q / 4) := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by
    rw [hK₀]
    exact div_nonneg (inv_nonneg.2 hs0.le) ha0.le
  have hK₀1 : K₀ * (pPrime q / 4) = (ε / signCost q)⁻¹ := by
    rw [hK₀]
    exact div_mul_cancel₀ _ ha0.ne'
  -- the constant for the second part
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = shrink q ^ (c₀ + 2) * δ ^ (c₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [hS]
    exact mul_pos (pow_pos (shrink_pos hq1) _) (pow_pos hδ0 _)
  have hb0 : 0 < (1 - κ) / 4 := div_pos (by linarith) four_pos
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = S⁻¹ / ((1 - κ) / 4) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    exact div_nonneg (inv_nonneg.2 hS0.le) hb0.le
  have hK₁1 : K₁ * ((1 - κ) / 4) = S⁻¹ := by
    rw [hK₁]
    exact div_mul_cancel₀ _ hb0.ne'
  refine ⟨K₀ + K₁ + 1, by linarith, ?_⟩
  intro n T c G inst hn hG hc1 hc hT a
  have hEpos : 0 < reE G := reE_pos hn hG
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (reE G : ℝ) / c := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    rw [hE]
    exact one_le_edges_div_cut hn G hG hc1 hc
  have hE0 : 0 < E := by linarith
  have hT' : (K₀ + K₁ + 1) * E ≤ (T : ℝ) := by
    rw [hE]
    exact hT
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = E⁻¹ := ⟨_, rfl⟩
  have hl0 : 0 ≤ lam := by
    rw [hlam]
    exact inv_nonneg.2 hE0.le
  have hl1 : lam ≤ 1 := by
    rw [hlam]
    exact inv_le_one_of_one_le₀ hE1
  have hlE : lam * E = 1 := by
    rw [hlam]
    exact inv_mul_cancel₀ hE0.ne'
  have hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW (reW G) A := by
    intro A h0 h1
    rw [hlam, hE]
    exact inv_edges_div_cut_le_cutW hn G hG hc A h0 h1
  -- the two numbers of edges
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ, t₀ = ⌈K₀ * E⌉₊ := ⟨_, rfl⟩
  have h1 : K₀ * E ≤ (t₀ : ℝ) := by
    rw [ht₀]
    exact Nat.le_ceil _
  have h2 : (t₀ : ℝ) < K₀ * E + 1 := by
    rw [ht₀]
    exact Nat.ceil_lt_add_one (mul_nonneg hK₀0 hE0.le)
  have h3 : 0 ≤ K₁ * E := mul_nonneg hK₁0 hE0.le
  have h4 : (K₀ + K₁ + 1) * E = K₀ * E + K₁ * E + E := by ring
  have h5 : t₀ ≤ T := by
    have h6 : (t₀ : ℝ) ≤ (T : ℝ) := by linarith
    exact_mod_cast h6
  obtain ⟨t₁, ht₁⟩ := Nat.exists_eq_add_of_le h5
  have h7 : K₁ * E ≤ (t₁ : ℝ) := by
    have h8 : (T : ℝ) = (t₀ : ℝ) + (t₁ : ℝ) := by
      rw [ht₁]
      exact Nat.cast_add t₀ t₁
    linarith
  rw [ht₁]
  refine LooseMean.looseRare_mean hq1 hn (reW_nonneg G) (sum_reW hEpos) hl0 hl1 hcut hε.le hκ hκ1.le hδ0 hδ1 hδη
    (C := c₀ + 2) (Nat.le_add_left 2 c₀) (Nat.le_add_right c₀ 2) ?_ ?_ a
  · -- the labels have almost forgotten the start
    have k1 : (ε / signCost q)⁻¹ ≤ lam * pPrime q / 4 * (t₀ : ℝ) := by
      have k2 := LooseMean.rate_le hl0 hlE ha0.le h1
      rw [hK₀1] at k2
      refine k2.trans (le_of_eq ?_)
      ring
    have k3 : lam * pPrime q / 4 ≤ 1 := by
      have k4 : lam * pPrime q ≤ 1 * 1 := mul_le_mul hl1 hm1 hm0.le zero_le_one
      linarith
    have k5 := mul_le_mul_of_nonneg_left (LooseMean.one_sub_pow_le k3 hs0 t₀ k1) hr.le
    refine k5.trans (le_of_eq ?_)
    exact (mul_comm _ _).trans (div_mul_cancel₀ ε hr.ne')
  · -- the tracked sets have grown
    have k1 : S⁻¹ ≤ (1 - κ) * lam / 4 * (t₁ : ℝ) := by
      have k2 := LooseMean.rate_le hl0 hlE hb0.le h7
      rw [hK₁1] at k2
      refine k2.trans (le_of_eq ?_)
      ring
    rw [mul_assoc, ← hS]
    calc (1 : ℝ) = S⁻¹ * S := (inv_mul_cancel₀ hS0.ne').symm
      _ ≤ Real.exp ((1 - κ) * lam / 4 * (t₁ : ℝ)) * S := mul_le_mul_of_nonneg_right (LooseMean.inv_le_exp k1) hS0.le

/-- **One random edge at a set `A`.** The coefficient at `A` is at most `Y`, and every edge that separates `A` replaces it
by at most `ϖ Y`. -/
theorem edgeStep_le_sub_cut {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {f : Finset (Fin n) → ℝ} {Y ϖ : ℝ}
    {A : Finset (Fin n)} (hY : f A ≤ Y)
    (hsep : ∀ e : Gate n, ¬(e.fst ∈ A ↔ e.snd ∈ A) → setStep q e f A ≤ ϖ * Y) :
    edgeStep q w f A ≤ Y - cutW w A * ((1 - ϖ) * Y) := by
  have hterm : ∀ e : Edge n, w e * setStep q (toGate e) f A ≤
      w e * Y - (if IsConflict A e then w e else 0) * ((1 - ϖ) * Y) := by
    intro e
    by_cases hc : IsConflict A e
    · have hs : ¬((toGate e).fst ∈ A ↔ (toGate e).snd ∈ A) := by
        show ¬(e.1.1 ∈ A ↔ e.1.2 ∈ A)
        rcases hc with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact fun h => h3 (h.1 h2)
        · exact fun h => h2 (h.2 h3)
      rw [ite_eq_left hc]
      calc w e * setStep q (toGate e) f A ≤ w e * (ϖ * Y) := mul_le_mul_of_nonneg_left (hsep (toGate e) hs) (h0 e)
        _ = w e * Y - w e * ((1 - ϖ) * Y) := by ring
    · have hs : (toGate e).fst ∈ A ↔ (toGate e).snd ∈ A := by
        show e.1.1 ∈ A ↔ e.1.2 ∈ A
        constructor
        · intro h2
          by_contra h3
          exact hc (Or.inl ⟨h2, h3⟩)
        · intro h3
          by_contra h2
          exact hc (Or.inr ⟨h2, h3⟩)
      have hval : setStep q (toGate e) f A = f A := by
        unfold setStep
        exact ite_eq_left hs
      rw [ite_eq_right hc, hval, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left hY (h0 e)
  have hsum : edgeStep q w f A ≤ ∑ e, (w e * Y - (if IsConflict A e then w e else 0) * ((1 - ϖ) * Y)) :=
    sum_le_sum fun e _ => hterm e
  refine hsum.trans (le_of_eq ?_)
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, h1, one_mul, cutW, sum_filter]

/-- One random edge on coefficients bounded by `M` on transient sets, `N = E/c`. -/
theorem edgeStep_minCut_le (hq : 1 < q) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    {N : ℝ} (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → N⁻¹ ≤ cutW (reW G) A) {f : Finset (Fin n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ A, f A ≤ if Transient A then M else 0) (A : Finset (Fin n)) :
    edgeStep q (reW G) f A ≤ if Transient A then Real.exp (-((1 - 2 * moveRate q) / N)) * M else 0 := by
  have hE : 0 < reE G := reE_pos hn hG
  have hu1 : 0 ≤ 1 - 2 * moveRate q := sub_nonneg.2 (two_mul_moveRate_lt hq).le
  have hfA := hf A
  by_cases hA : Transient A
  · rw [ite_eq_left hA] at hfA ⊢
    have hfM : ∀ B, f B ≤ M := by
      intro B
      have h := hf B
      by_cases hB : Transient B
      · rw [ite_eq_left hB] at h
        exact h
      · rw [ite_eq_right hB] at h
        exact h.trans hM
    have hsep : ∀ e : Gate n, ¬(e.fst ∈ A ↔ e.snd ∈ A) → setStep q e f A ≤ 2 * moveRate q * M := by
      intro e he
      have h := mul_le_mul_of_nonneg_left
        (add_le_add (hfM (insert e.fst (insert e.snd A))) (hfM ((A.erase e.fst).erase e.snd))) (moveRate_pos hq).le
      unfold setStep
      rw [ite_eq_right he]
      refine h.trans (le_of_eq ?_)
      ring
    have h1 := edgeStep_le_sub_cut (reW_nonneg G) (sum_reW hE) hfA hsep
    have h2 := mul_le_mul_of_nonneg_right (hcut A hA.1 hA.2) (mul_nonneg hu1 hM)
    calc edgeStep q (reW G) f A ≤ M - cutW (reW G) A * ((1 - 2 * moveRate q) * M) := h1
      _ ≤ M - N⁻¹ * ((1 - 2 * moveRate q) * M) := sub_le_sub_left h2 M
      _ = (-((1 - 2 * moveRate q) / N) + 1) * M := by ring
      _ ≤ Real.exp (-((1 - 2 * moveRate q) / N)) * M := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hM
  · rw [ite_eq_right hA] at hfA ⊢
    rw [RandomEdges.MainProof.edgeStep_of_not_transient (sum_reW hE) f hA]
    exact hfA

/-- `m` further random edges on coefficients bounded by `M` on transient sets. -/
theorem iterate_edgeStep_minCut_le (hq : 1 < q) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) {c : ℕ} (hc1 : 1 ≤ c) (hc : G.IsEdgeConnected c) (m : ℕ) {f : Finset (Fin n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ A, f A ≤ if Transient A then M else 0) (A : Finset (Fin n)) :
    (edgeStep q (reW G))^[m] f A ≤
      if Transient A then Real.exp (-((1 - 2 * moveRate q) * m / ((reE G : ℝ) / c))) * M else 0 := by
  have _ := hc1
  have hcut := inv_edges_div_cut_le_cutW hn G hG hc
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (reE G : ℝ) / c := ⟨_, rfl⟩
  rw [← hN] at hcut ⊢
  have key : ∀ (m : ℕ) (f : Finset (Fin n) → ℝ) (M : ℝ), 0 ≤ M → (∀ A, f A ≤ if Transient A then M else 0) →
      ∀ A, (edgeStep q (reW G))^[m] f A ≤
        if Transient A then Real.exp (-((1 - 2 * moveRate q) / N)) ^ m * M else 0 := by
    intro m
    induction m with
    | zero =>
      intro f M _ hf A
      have h : (edgeStep q (reW G))^[0] f A = f A := rfl
      rw [h, pow_zero, one_mul]
      exact hf A
    | succ m ih =>
      intro f M hM hf A
      have h1 := ih (edgeStep q (reW G) f) (Real.exp (-((1 - 2 * moveRate q) / N)) * M)
        (mul_nonneg (Real.exp_pos _).le hM) (edgeStep_minCut_le hq hn G hG hcut hM hf) A
      have h2 : Real.exp (-((1 - 2 * moveRate q) / N)) ^ m * (Real.exp (-((1 - 2 * moveRate q) / N)) * M) =
          Real.exp (-((1 - 2 * moveRate q) / N)) ^ (m + 1) * M := by ring
      have h3 : (edgeStep q (reW G))^[m + 1] f A = (edgeStep q (reW G))^[m] (edgeStep q (reW G) f) A := rfl
      rw [h2] at h1
      rw [h3]
      exact h1
  have h := key m f M hM hf A
  have e : Real.exp (-((1 - 2 * moveRate q) / N)) ^ m = Real.exp (-((1 - 2 * moveRate q) * m / N)) := by
    have e1 : (m : ℝ) * -((1 - 2 * moveRate q) / N) = -((1 - 2 * moveRate q) * m / N) := by ring
    rw [← Real.exp_nat_mul, e1]
  rw [e] at h
  exact h

/-- **The three parts together**, with the factor `ρ` of the last part as a hypothesis. -/
theorem abs_mean_relDev_le_of_rate (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) {t k m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrate : ∀ (f : Finset (Fin n) → ℝ) (M : ℝ), 0 ≤ M → (∀ A, f A ≤ if Transient A then M else 0) →
      ∀ A, (edgeStep q w)^[m] f A ≤ if Transient A then ρ * M else 0)
    {a b : Config n} (hab : parity a = parity b) {H : Finset (Fin n) → ℝ}
    (hH : ∀ A, (edgeStep q w)^[k] H A ≤ if Transient A then runCost q else 0)
    (hdev : ∀ (S : List (Gate n)) (b : Config n),
      |act q S (meanAct q w t (pointDensity q a)) b - act q S (haarDensity q a) b| ≤
        ∑ B, 2 * kappaPow n q * H B * plusValue q S B) (S : List (Gate n)) :
    |(iidSchedule w h0 h1 (t + (m + k))).mean fun L => relDev q (L.map toGate ++ S) a b| ≤
      16 * runCost q * ρ * relDev q S plus plus := by
  have hq1 : 1 < q := by linarith only [hq]
  have hK0 : 0 ≤ runCost q := zero_le_one.trans (one_le_runCost hq1)
  have hκ : 0 ≤ kappaPow n q := kappaPow_nonneg n hq1
  -- the first part as a density
  have e1 := RandomEdges.MainProof.mean_act_add (q := q) h0 h1 t (m + k) S (pointDensity q a) b
  have e2 : (iidSchedule w h0 h1 (m + k)).mean (fun B =>
        act q (B.map toGate ++ S) (meanAct q w t (pointDensity q a)) b - haarDensity q a b) =
      (iidSchedule w h0 h1 (m + k)).mean (fun B =>
        act q (B.map toGate ++ S) (meanAct q w t (pointDensity q a)) b) - haarDensity q a b := by
    have e3 := (iidSchedule w h0 h1 (m + k)).mean_sub
      (fun B => act q (B.map toGate ++ S) (meanAct q w t (pointDensity q a)) b) fun _ => haarDensity q a b
    have e4 : (iidSchedule w h0 h1 (m + k)).mean (fun _ => haarDensity q a b) = haarDensity q a b :=
      (iidSchedule w h0 h1 (m + k)).mean_const _
    rw [e4] at e3
    exact e3
  have h2 : |(iidSchedule w h0 h1 (t + (m + k))).mean fun L => relDev q (L.map toGate ++ S) a b| ≤
      (iidSchedule w h0 h1 (m + k)).mean fun B =>
        2 * kappaPow n q * ∑ D, H D * plusValue q (B.map toGate ++ S) D := by
    refine (RandomEdges.MainProof.abs_mean_relDev_le hq1 _ S hab).trans ?_
    rw [e1, ← e2]
    refine RandomEdges.MainProof.abs_mean_le _ fun B => ?_
    have h3 := hdev (B.map toGate ++ S) b
    rw [act_haarDensity hq1] at h3
    have e5 : ∑ D, 2 * kappaPow n q * H D * plusValue q (B.map toGate ++ S) D =
        2 * kappaPow n q * ∑ D, H D * plusValue q (B.map toGate ++ S) D := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun D _ => mul_assoc _ _ _
    exact h3.trans (le_of_eq e5)
  -- the random edges act on the coefficients
  have h3 : (iidSchedule w h0 h1 (m + k)).mean (fun B =>
        2 * kappaPow n q * ∑ D, H D * plusValue q (B.map toGate ++ S) D) =
      2 * kappaPow n q * ∑ D, (edgeStep q w)^[m + k] H D * plusValue q S D :=
    ((iidSchedule w h0 h1 (m + k)).mean_const_mul (2 * kappaPow n q) fun B =>
      ∑ D, H D * plusValue q (B.map toGate ++ S) D).trans
        (congrArg (fun z : ℝ => 2 * kappaPow n q * z) (RandomEdges.MainProof.mean_plusValue h0 h1 hq1 (m + k) H S))
  have h4 : ∀ D, (edgeStep q w)^[m + k] H D ≤ if Transient D then ρ * runCost q else 0 := by
    intro D
    have e3 : (edgeStep q w)^[m + k] H D = (edgeStep q w)^[m] ((edgeStep q w)^[k] H) D :=
      congrFun (Function.iterate_add_apply (edgeStep q w) m k H) D
    rw [e3]
    exact hrate _ (runCost q) hK0 hH D
  have h5 : ∑ D, (edgeStep q w)^[m + k] H D * plusValue q S D ≤
      ρ * runCost q * ∑ D with Transient D, plusValue q S D := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun D _ => ?_
    have h6 := mul_le_mul_of_nonneg_right (h4 D) (plusValue_nonneg hq1 S D)
    by_cases hD : Transient D
    · rw [ite_eq_left hD] at h6 ⊢
      exact h6
    · rw [ite_eq_right hD] at h6 ⊢
      rw [zero_mul] at h6
      exact h6
  have h6 := transient_sum_le_relDev hq hn S
  have h7 : 0 ≤ 2 * (ρ * runCost q) := mul_nonneg zero_le_two (mul_nonneg hρ hK0)
  calc |(iidSchedule w h0 h1 (t + (m + k))).mean fun L => relDev q (L.map toGate ++ S) a b|
      ≤ 2 * kappaPow n q * ∑ D, (edgeStep q w)^[m + k] H D * plusValue q S D := h2.trans (le_of_eq h3)
    _ ≤ 2 * kappaPow n q * (ρ * runCost q * ∑ D with Transient D, plusValue q S D) :=
      mul_le_mul_of_nonneg_left h5 (mul_nonneg zero_le_two hκ)
    _ = 2 * (ρ * runCost q) * (kappaPow n q * ∑ D with Transient D, plusValue q S D) := by ring
    _ ≤ 2 * (ρ * runCost q) * (8 * relDev q S plus plus) := mul_le_mul_of_nonneg_left h6 h7
    _ = 16 * runCost q * ρ * relDev q S plus plus := by ring

end BlockEquilibration.Collision

end
