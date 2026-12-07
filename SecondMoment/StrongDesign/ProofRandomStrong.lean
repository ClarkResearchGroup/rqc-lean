import BlockEquilibration.RandomEdge.Depth
import StrongDesign.RandomSame
import StrongDesign.RandomStrongStatement
import StrongDesign.TheoremU
import StrongDesign.ProofRandomEdge

/-!
# Strong 2-designs from gates on independently sampled edges: proof

Proves `strongDesignRandomEdge : StrongDesignRandomEdge` (`RandomStrongStatement.lean`).

* Mixed types: `theoremUSparsestTau`, whose threshold is at most `randMixedTime`
  (`sparsestTau_le_randMixedTime`; `c κ ≥ ĉ n ((q² − 1)/(3q² + 1))²` at `λ = 1`).
* Same types: `annAdvantage_same_le` (`RandomSame.lean`) with `δ = ε/2` from Theorem R in depth form
  (`BlockEquilibration.theoremRDepth`, `c_G = ĉ (n − 1)`, `isCutBound_gateW`), whose threshold is at most
  `randSameTime` (`theoremR_threshold_le`, using `3.44 A_q (q + 1)/(q − 1) ≤ 35`), and the weight of the schedules
  that leave a site untouched, `∑_v (1 − w(∂{v}))^T ≤ n e^{−ĉ (n − 1) T} ≤ ε/2` (`sum_offSite_pow_le`).

`strongDesignRandomEdgeDeg` has the same structure with Theorem U at `Δ − 1 < λ < q²` (`theoremUTau`) for mixed
types and the cut constant `c_G = w_min` for same types: on a connected graph every non-absorbed set is crossed by an
edge, whose two orientations carry weight `≥ w_min` (`wmin_le_cutW`).

## Main results

* `sparsestTau_le_randMixedTime`, `isCutBound_gateW`, `theoremR_threshold_le`, `sum_offSite_pow_le`, and their
  versions for a cut constant `c_G`: `isCutBound_gateW_of_le`, `theoremR_threshold_le_cut`, `sum_offSite_pow_le_cut`;
* `wmin_le_cutW`;
* `strongDesignRandomEdge : StrongDesignRandomEdge`, `strongDesignRandomEdgeDeg : StrongDesignRandomEdgeDeg`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## Mixed types -/

/-- The threshold of Theorem U at `λ = 1` is at most `randMixedTime`. -/
theorem sparsestTau_le_randMixedTime (hq : 2 ≤ q) (hn : 2 ≤ n) {chat ε : ℝ} (hchat : 0 < chat) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (2 * Real.log n + Real.log (n / ε)) / (cU q 1 * kappaA n q chat) ≤ randMixedTime n q chat ε := by
  obtain ⟨y, hy⟩ : ∃ y, y = (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hy4 : (4 : ℝ) ≤ y := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    rw [hy]; nlinarith
  have hy1 : 0 < y - 1 := by linarith
  have hy3 : 0 < 3 * y + 1 := by linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hγ : gamU q 1 = (y - 1) / (y + 1) := by unfold gamU; rw [← hy]
  have hc : cU q 1 = (y - 1) / (3 * y + 1) := by
    unfold cU; rw [hγ]; field_simp; ring
  have hk : kappaA n q chat = chat * (n * (y - 1) + 2 * (y + 1)) / (3 * y + 1) := by
    unfold kappaA m0U; rw [hγ]; field_simp; ring
  have hN : 2 * Real.log n + Real.log (n / ε) = 3 * Real.log n + Real.log (1 / ε) := by
    rw [Real.log_div hn0.ne' hε.ne', one_div, Real.log_inv]; ring
  have hN0 : 0 ≤ 3 * Real.log n + Real.log (1 / ε) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)
    have := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith : (1 : ℝ) ≤ 1 / ε)
    linarith
  have hD0 : 0 < chat * n * ((y - 1) / (3 * y + 1)) ^ 2 :=
    mul_pos (mul_pos hchat hn0) (pow_pos (div_pos hy1 hy3) 2)
  have hD : chat * n * ((y - 1) / (3 * y + 1)) ^ 2 ≤ cU q 1 * kappaA n q chat := by
    rw [hc, hk]
    have e : (y - 1) / (3 * y + 1) * (chat * (n * (y - 1) + 2 * (y + 1)) / (3 * y + 1)) =
        chat * n * ((y - 1) / (3 * y + 1)) ^ 2 + 2 * chat * (y - 1) * (y + 1) / (3 * y + 1) ^ 2 := by
      field_simp
    rw [e]
    have : 0 ≤ 2 * chat * (y - 1) * (y + 1) / (3 * y + 1) ^ 2 := by
      have := hchat.le; have := hy1.le; positivity
    linarith
  rw [hN]
  calc (3 * Real.log n + Real.log (1 / ε)) / (cU q 1 * kappaA n q chat)
      ≤ (3 * Real.log n + Real.log (1 / ε)) / (chat * n * ((y - 1) / (3 * y + 1)) ^ 2) :=
        div_le_div_of_nonneg_left hN0 hD0 hD
    _ = randMixedTime n q chat ε := by
        unfold randMixedTime
        rw [← hy]
        field_simp

/-! ## Same types -/

theorem not_absorbed_singleton (hn : 2 ≤ n) (v : Fin n) : ¬ Absorbed ({v} : Finset (Fin n)) := by
  rintro (h | h)
  · exact Finset.singleton_ne_empty v h
  · have := congrArg Finset.card h
    simp at this
    omega

/-- `c_G = ĉ (n − 1)` bounds every cut of `w` moved to gates. -/
theorem isCutBound_gateW (hn : 2 ≤ n) (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {chat : ℝ}
    (hchat : 0 ≤ chat)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) :
    BlockEquilibration.IsCutBound (gateW w) (chat * ((n : ℝ) - 1)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun g => hw _, ?_, mul_nonneg hchat (by linarith), fun A hA hAu => ?_⟩
  · rw [← hw1]
    exact Equiv.sum_comp toGateEquiv.symm w
  · rw [cutWeight_gateW]
    have hab : ¬ Absorbed A := by
      rintro (h | h)
      · exact hA.ne_empty h
      · exact hAu h
    refine le_trans ?_ (hcut A hab)
    have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
    have h2 : (A.card : ℝ) + 1 ≤ n := by
      have hlt : A.card < n := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hAu)
        simpa using this
      exact_mod_cast hlt
    have : (n : ℝ) - 1 ≤ A.card * (n - A.card) := by nlinarith
    exact mul_le_mul_of_nonneg_left this hchat

/-- A cut constant `c_G ≤ w(∂A)` of `w` bounds every cut of `w` moved to gates. -/
theorem isCutBound_gateW_of_le (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {cG : ℝ} (hcG : 0 ≤ cG)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → cG ≤ cutW w A) :
    BlockEquilibration.IsCutBound (gateW w) cG := by
  refine ⟨fun g => hw _, ?_, hcG, fun A hA hAu => ?_⟩
  · rw [← hw1]
    exact Equiv.sum_comp toGateEquiv.symm w
  · rw [cutWeight_gateW]
    refine hcut A ?_
    rintro (h | h)
    · exact hA.ne_empty h
    · exact hAu h

/-- On a connected graph, every cut of `w` is at least `w_min` when `w_min ≤ w(x, y) + w(y, x)` on every edge. -/
theorem wmin_le_cutW {G : SimpleGraph (Fin n)} (hG : G.Connected) (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) {wmin : ℝ}
    (hwe : ∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) {A : Finset (Fin n)}
    (hA : ¬ Absorbed A) : wmin ≤ cutW w A := by
  obtain ⟨x, hx⟩ : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hA (Or.inl h)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h
    exact hA (Or.inr (Finset.eq_univ_iff_forall.2 fun y => by_contra fun hy => h ⟨y, hy⟩))
  obtain ⟨p⟩ := hG.preconnected x y
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (A : Set (Fin n)) (Finset.mem_coe.2 hx)
    (fun h => hy (Finset.mem_coe.1 h))
  have hd1' : d.fst ∈ A := Finset.mem_coe.1 hd1
  have hd2' : d.snd ∉ A := fun h => hd2 (Finset.mem_coe.2 h)
  let e : Edge n := ⟨(d.fst, d.snd), d.adj.ne⟩
  have hne : e ≠ edgeSwap e := fun h => d.adj.ne (congrArg (fun f : Edge n => f.1.1) h)
  have hc1 : IsConflict A e := Or.inl ⟨hd1', hd2'⟩
  have hc2 : IsConflict A (edgeSwap e) := Or.inr ⟨hd2', hd1'⟩
  calc wmin ≤ w e + w (edgeSwap e) := hwe e d.adj
    _ = ∑ f ∈ ({e, edgeSwap e} : Finset (Edge n)), w f := (Finset.sum_pair hne).symm
    _ ≤ cutW w A := by
      unfold cutW
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun f _ _ => hw f
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc1⟩
      · rw [Finset.mem_singleton.1 hf]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc2⟩

/-- The threshold of Theorem R at `ε/2` with cut constant `c_G` is at most `randSameTimeCut`. -/
theorem theoremR_threshold_le_cut (hq : 2 ≤ q) (hn : 2 ≤ n) {cG ε : ℝ} (hcG : 0 < cG) (hε : 0 < ε) :
    2 / (BlockEquilibration.pPrime (q : ℝ) * cG) *
        Real.log (1.72 * BlockEquilibration.constA n (q : ℝ) * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * (ε / 2))) ≤
      randSameTimeCut n q cG ε := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  have hc : 0 < cG := hcG
  set A := BlockEquilibration.constA n (q : ℝ) with hAdef
  set t := ((q : ℝ)⁻¹) ^ n with ht
  have ht0 : 0 ≤ t := by positivity
  have ht4 : t ≤ 1 / 4 := by
    have hi : (q : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    calc t ≤ ((q : ℝ)⁻¹) ^ 2 := pow_le_pow_of_le_one (by positivity) (by linarith) hn
      _ ≤ (1 / 2) ^ 2 := by gcongr
      _ = 1 / 4 := by norm_num
  have hAeq : A * ((q : ℝ) ^ 2 - 1) = 2 * (q : ℝ) ^ 2 * (1 + t) := by
    rw [hAdef]; unfold BlockEquilibration.constA
    rw [← ht]
    have : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
  have hA0 : 0 < A := by
    have : 0 < A * ((q : ℝ) ^ 2 - 1) := by rw [hAeq]; positivity
    exact pos_of_mul_pos_left this (by nlinarith)
  have key : 3.44 * (A * ((q : ℝ) ^ 2 - 1)) ≤ 35 * ((q : ℝ) - 1) ^ 2 := by
    rw [hAeq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q - 2) (by linarith : (0 : ℝ) ≤ q - 2), sq_nonneg (q : ℝ)]
  have hA35 : 3.44 * A * ((q : ℝ) + 1) ≤ 35 * ((q : ℝ) - 1) := by
    have : 3.44 * A * ((q : ℝ) + 1) * ((q : ℝ) - 1) ≤ 35 * ((q : ℝ) - 1) * ((q : ℝ) - 1) := by
      linear_combination key
    exact le_of_mul_le_mul_right this hq1
  have hZ0 : 0 < 1.72 * A * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * (ε / 2)) := by positivity
  have hZ : 1.72 * A * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * (ε / 2)) ≤ 35 * n / ε := by
    rw [div_le_div_iff₀ (by positivity) hε]
    have := mul_le_mul_of_nonneg_right hA35 (by positivity : (0 : ℝ) ≤ n * ε / 2)
    nlinarith
  have hcoef : 2 / (BlockEquilibration.pPrime (q : ℝ) * cG) =
      2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 / cG := by
    unfold BlockEquilibration.pPrime
    have : (q : ℝ) + 1 ≠ 0 := by linarith
    field_simp
  rw [hcoef]
  calc 2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 / cG *
        Real.log (1.72 * A * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * (ε / 2)))
      ≤ 2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 / cG * Real.log (35 * n / ε) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hZ0 hZ) (div_nonneg (by positivity) hc.le)
    _ = randSameTimeCut n q cG ε := by unfold randSameTimeCut; ring

/-- `randSameTime n q ĉ ε = randSameTimeCut n q (ĉ (n − 1)) ε`. -/
theorem randSameTimeCut_eq (n q : ℕ) (chat ε : ℝ) :
    randSameTimeCut n q (chat * ((n : ℝ) - 1)) ε = randSameTime n q chat ε := by
  unfold randSameTimeCut randSameTime; ring

/-- The threshold of Theorem R at `ε/2`, with `c_G = ĉ (n − 1)`, is at most `randSameTime`. -/
theorem theoremR_threshold_le (hq : 2 ≤ q) (hn : 2 ≤ n) {chat ε : ℝ} (hchat : 0 < chat) (hε : 0 < ε) :
    2 / (BlockEquilibration.pPrime (q : ℝ) * (chat * ((n : ℝ) - 1))) *
        Real.log (1.72 * BlockEquilibration.constA n (q : ℝ) * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * (ε / 2))) ≤
      randSameTime n q chat ε := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← randSameTimeCut_eq]
  exact theoremR_threshold_le_cut hq hn (mul_pos hchat (by linarith)) hε

/-- The schedules that leave a site untouched: `∑_v (1 − w(∂{v}))^T ≤ ε/2` for `T ≥ randSameTimeCut`, when
`c_G ≤ w(∂{v})` for every site. -/
theorem sum_offSite_pow_le_cut (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {cG ε : ℝ} (hcG : 0 < cG) (hcut : ∀ v : Fin n, cG ≤ cutW w {v})
    (hε : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ} (hT : randSameTimeCut n q cG ε ≤ T) :
    ∑ v : Fin n, (1 - cutW w {v}) ^ T ≤ ε / 2 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set c := cG with hcdef
  have hc : 0 < c := hcG
  -- `c T ≥ log (2n/ε)`
  have hr : (1 : ℝ) ≤ (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 := by
    have : (1 : ℝ) ≤ ((q : ℝ) + 1) / ((q : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  have hL0 : 0 ≤ Real.log (35 * n / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hL : Real.log (2 * n / ε) ≤ Real.log (35 * n / ε) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hcT : Real.log (2 * n / ε) ≤ c * T := by
    have h1 : c * randSameTimeCut n q c ε = 2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 * Real.log (35 * n / ε) := by
      have : c ≠ 0 := hc.ne'
      unfold randSameTimeCut; field_simp
    have h2 := mul_le_mul_of_nonneg_left hT hc.le
    nlinarith
  have hexp : Real.exp (-(c * T)) ≤ ε / (2 * n) := by
    calc Real.exp (-(c * T)) ≤ Real.exp (-Real.log (2 * n / ε)) := Real.exp_le_exp.2 (by linarith)
      _ = ε / (2 * n) := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hv : ∀ v : Fin n, (1 - cutW w {v}) ^ T ≤ ε / (2 * n) := by
    intro v
    have hcv : c ≤ cutW w {v} := hcut v
    have hle1 : cutW w {v} ≤ 1 := by
      rw [← hw1]; unfold cutW
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => hw e
    calc (1 - cutW w {v}) ^ T ≤ (1 - c) ^ T := pow_le_pow_left₀ (by linarith) (by linarith) T
      _ ≤ Real.exp (-c) ^ T := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) T
      _ = Real.exp (-(c * T)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ε / (2 * n) := hexp
  calc ∑ v : Fin n, (1 - cutW w {v}) ^ T ≤ ∑ _v : Fin n, ε / (2 * n) := Finset.sum_le_sum fun v _ => hv v
    _ = ε / 2 := by simp; field_simp

/-- The schedules that leave a site untouched: `∑_v (1 − w(∂{v}))^T ≤ ε/2` for `T ≥ randSameTime`. -/
theorem sum_offSite_pow_le (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {chat ε : ℝ} (hchat : 0 < chat)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ} (hT : randSameTime n q chat ε ≤ T) :
    ∑ v : Fin n, (1 - cutW w {v}) ^ T ≤ ε / 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine sum_offSite_pow_le_cut hq hn w hw hw1 (mul_pos hchat (by linarith)) (fun v => ?_) hε hε1
    ((randSameTimeCut_eq n q chat ε).trans_le hT)
  have := hcut {v} (not_absorbed_singleton hn v)
  simpa using this

/-! ## The theorem -/

/-- Strong 2-design from i.i.d. edges: `T ≥ randMixedTime` and `T ≥ randSameTime` give advantage `≤ ε` for every
two-query experiment. -/
theorem strongDesignRandomEdge : StrongDesignRandomEdge := by
  intro n q _ w chat ε hq hn hw0 hw1 hchat hcut hε hε1 T hTm hTs Q₁ Q₂ α _ _ x
  by_cases hQ : Q₁.forward = Q₂.forward
  · have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hcb := isCutBound_gateW hn w hw0 hw1 hchat.le hcut
    have hK : ∀ σ τ, BlockEquilibration.parity σ = BlockEquilibration.parity τ →
        (BlockEquilibration.avgKernel (q : ℝ) (gateW w) ^ T) σ τ ≤
          (1 + ε / 2) * BlockEquilibration.sectorWeight (q : ℝ) τ := by
      intro σ τ h
      have hR := BlockEquilibration.theoremRDepth n (q : ℝ) (gateW w) (chat * ((n : ℝ) - 1)) (ε / 2) hn hq' hcb
        (mul_pos hchat (by linarith)) (by positivity) (by linarith) T
        ((theoremR_threshold_le hq hn hchat hε).trans hTs) σ τ h
      have h1 := (abs_le.1 hR).2
      have hs := BlockEquilibration.sectorWeight_pos hq' τ
      rw [← div_le_iff₀ hs]
      linarith
    have := annAdvantage_same_le hq hn w hw0 hw1 T (by positivity) hK
      (sum_offSite_pow_le hq hn w hw0 hw1 hchat hcut hε hε1 hTs) Q₁ Q₂ hQ x
    linarith
  · exact theoremUSparsestTau n q w chat ε hq hn hw0 hw1 hchat hcut hε hε1 T
      ((sparsestTau_le_randMixedTime hq hn hchat hε hε1).trans hTm) Q₁ Q₂ hQ α x

/-- Strong 2-design from i.i.d. edges of a graph of maximum degree `Δ`: the threshold of `TheoremUTau` and
`T ≥ randSameTimeCut n q w_min ε` give advantage `≤ ε` for every two-query experiment. -/
theorem strongDesignRandomEdgeDeg : StrongDesignRandomEdgeDeg := by
  intro n q _ G _ w Δ lam wmin ε hq hn hG hS hdeg hlam1 hlamΔ hlamq hwmin hwe hε hε1 T hTm hTs Q₁ Q₂ α _ _ x
  have hw0 : ∀ e, 0 ≤ w e := hS.1
  have hw1 : ∑ e, w e = 1 := hS.2.1
  have hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → wmin ≤ cutW w A := fun A hA => wmin_le_cutW hG w hw0 hwe hA
  by_cases hQ : Q₁.forward = Q₂.forward
  · have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    have hcb := isCutBound_gateW_of_le w hw0 hw1 hwmin.le hcut
    have hK : ∀ σ τ, BlockEquilibration.parity σ = BlockEquilibration.parity τ →
        (BlockEquilibration.avgKernel (q : ℝ) (gateW w) ^ T) σ τ ≤
          (1 + ε / 2) * BlockEquilibration.sectorWeight (q : ℝ) τ := by
      intro σ τ h
      have hR := BlockEquilibration.theoremRDepth n (q : ℝ) (gateW w) wmin (ε / 2) hn hq' hcb hwmin
        (by positivity) (by linarith) T ((theoremR_threshold_le_cut hq hn hwmin hε).trans hTs) σ τ h
      have h1 := (abs_le.1 hR).2
      have hs := BlockEquilibration.sectorWeight_pos hq' τ
      rw [← div_le_iff₀ hs]
      linarith
    have := annAdvantage_same_le hq hn w hw0 hw1 T (by positivity) hK
      (sum_offSite_pow_le_cut hq hn w hw0 hw1 hwmin (fun v => hcut {v} (not_absorbed_singleton hn v)) hε hε1 hTs)
      Q₁ Q₂ hQ x
    linarith
  · exact theoremUTau n q G w Δ lam wmin ε hq hn hG hS hdeg hlam1 hlamΔ hlamq hwmin hwe hε hε1 T hTm Q₁ Q₂ hQ α x

end StrongDesign
