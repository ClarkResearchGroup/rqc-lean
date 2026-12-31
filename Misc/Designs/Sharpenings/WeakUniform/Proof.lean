import Designs.Operational.AdditiveFromRelative
import Designs.Weak.Relative.HigherMoments.RandomEdges.Proof
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Instances
import Misc.Designs.Sharpenings.WeakUniform.Half
import Misc.Designs.Sharpenings.WeakUniform.Statement

/-!
# Weak `k`-designs from random pairs of sites: the proofs of `RelPairsSharp` and `AddPairsSharp`

For `n ≥ exp (A k)` both halves of the circuit bring the squared norm of every positive operator close to its Haar average
(`Circuit.Good.hsN_run_le`), and `relIidDesignLe_of_hsN` gives the relative error. For smaller `n`, `log n ≤ A k` and
`relRandomEdge` suffices. The bound for the additive error is the one for the relative error of twice as many gates
(`additiveOfRelativeDepth`).
-/

open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign MatchWeak MatchAdd

namespace UnifAdd

/-- The properties of a circuit remain true for a larger constant. -/
theorem Circuit.Good.mono {n q : ℕ} {𝒞 : Circuit n} {u t₁ t₂ C C' β z a : ℝ} (G : 𝒞.Good q u t₁ t₂ C β z a) (h : C ≤ C') :
    𝒞.Good q u t₁ t₂ C' β z a := by
  have hC0 : 0 < C := by linarith only [G.one_le_C]
  have hu0 : 0 < u := by linarith only [G.one_le_u]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hCu0 : 0 < C * u := mul_pos hC0 hu0
  have hCu : C * u ≤ C' * u := mul_le_mul_of_nonneg_right h hu0.le
  have hinv : 1 / C' ≤ 1 / C := one_div_le_one_div_of_le hC0 h
  exact {
    one_le_u := G.one_le_u
    t₁_nonneg := G.t₁_nonneg
    t₂_nonneg := G.t₂_nonneg
    one_le_C := G.one_le_C.trans h
    z_pos := G.z_pos
    z_lt_one := G.z_lt_one
    le_log_z := hinv.trans G.le_log_z
    a_ge := G.a_ge
    a_le := G.a_le.trans h
    β_ge := G.β_ge
    β_le := hinv.trans G.β_le
    disj := G.disj
    grows := fun δ hδ0 hδ hδ1 => by
      obtain ⟨T, hT, hG⟩ := G.grows δ hδ0 hδ hδ1
      refine ⟨T, hT.trans ?_, hG⟩
      have h1 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith only [hδ1])
      have h2 := mul_le_mul_of_nonneg_right hCu h1
      linarith only [h2]
    sym := by
      obtain ⟨c₀, h1, h2, h3, h4⟩ := G.sym
      exact ⟨c₀, h1, h2, h3.trans hCu, h4⟩
    ent := fun k e hk he0 he1 hkn => by
      have h1 : 0 ≤ (k : ℝ) + Real.log (1 / e) :=
        add_nonneg (Nat.cast_nonneg k) (Real.log_nonneg ((one_le_div he0).2 he1))
      have h2 := mul_le_mul_of_nonneg_right h h1
      obtain ⟨ℓ, T₀, h4, h5, h6, h7⟩ := G.ent k e hk he0 he1 (h2.trans hkn)
      refine ⟨ℓ, T₀, h4.trans h2, h5.trans ?_, h6, h7⟩
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCu (mul_nonneg (Nat.cast_nonneg k) ?_)) h1
      exact Real.log_nonneg (by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith only [this])
    cones := fun k L hL hkL => by
      have hL0 : 0 ≤ L := by linarith only [hL]
      have h1 := mul_le_mul_of_nonneg_right h hL0
      obtain ⟨s, b, h2, h3, h4⟩ := G.cones k L hL hkL
      refine ⟨s, b, h2.trans (mul_le_mul_of_nonneg_right hCu hL0), h3.trans (Real.exp_le_exp.2 h1),
        fun J hJ => h4 J (hJ.trans ?_)⟩
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg h1)) hn0
    comp := fun J J' hJ hJ' hJn hlog t =>
      CompDecays_mono (G.comp J J' hJ hJ'
        (hJn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg h)) hn0)) hlog t) h
    merges := by
      obtain ⟨μ, h1, h2, h3, h4⟩ := G.merges
      exact ⟨μ, h1, h2, h3.trans hCu, h4⟩
    gap := fun k => by
      have h1 : 1 / (C * u) ≤ 1 := (div_le_one hCu0).2 (one_le_mul_of_one_le_of_one_le G.one_le_C G.one_le_u)
      have h2 : 1 / (C' * u) ≤ 1 / (C * u) := one_div_le_one_div_of_le hCu0 hCu
      exact HasGap_mono (G.gap k) (by linarith only [h1]) (by linarith only [h2])
    cover := fun ε hε hε1 T hT => by
      refine G.cover ε hε hε1 T (le_trans ?_ hT)
      have h1 : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1])
      have h2 := mul_le_mul_of_nonneg_right hCu h1
      linarith only [h2] }

/-- A uniformly random pair of sites has exactly one end in a nonempty proper set with probability at least `1 / n`. -/
theorem isCutBoundE_unifW {n : ℕ} (hn : 2 ≤ n) : IsCutBoundE (unifW n) (1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcn : (0 : ℝ) ≤ 1 / n := (one_div_pos.2 hn0).le
  refine isCutBoundE_of_cutW (ApproxDesign.unifW_nonneg hn) (sum_unifW hn) hcn fun A hA hA' => ?_
  refine le_trans ?_ (min_card_le_unifW hn A)
  refine le_mul_of_one_le_right hcn ?_
  exact_mod_cast one_le_min_card hA hA'

theorem one_le_sq_mul_log {k : ℕ} (hk : 2 ≤ k) : 1 ≤ (k : ℝ) ^ 2 * Real.log (2 * k) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log two_pos (by linarith only [hk2])
  have h2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2]
  have h3 := mul_le_mul h2 h1 (Real.log_nonneg one_le_two) (sq_nonneg (k : ℝ))
  linarith only [h3, Real.log_two_gt_d9]

/-- The count of `RelRandomEdge` for few sites. -/
theorem relCount_le_of_few {k n n₀ : ℕ} {ε A : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : 1 ≤ A)
    (h : n < n₀ ∨ (n : ℝ) < Real.exp (A * k)) :
    relCount k n ε ≤ (1 + Real.log ((n₀ : ℝ) + 1) + A) * ((k : ℝ) ^ 2 * Real.log (2 * k) + Real.log (1 / ε)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith only [hk2]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hl0 : 0 ≤ Real.log ((n₀ : ℝ) + 1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n₀])
  have hl : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith only [hk2])
  have hAk : 0 ≤ A * k := mul_nonneg hA0 (Nat.cast_nonneg k)
  have h1 : Real.log n ≤ Real.log ((n₀ : ℝ) + 1) + A * k := by
    rcases h with h | h
    · have h2 : (n : ℝ) ≤ n₀ + 1 := by exact_mod_cast (by omega : n ≤ n₀ + 1)
      linarith only [Real.log_le_log hn0 h2, hAk]
    · linarith only [(Real.log_le_iff_le_exp hn0).2 h.le, hl0]
  have h2 : (k : ℝ) * min (Real.log (2 * k)) n ≤ k * Real.log (2 * k) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg k)
  have h3 := mul_le_mul_of_nonneg_left h1 hl
  have h4 : (k : ℝ) * Real.log (2 * k) ≤ (k : ℝ) ^ 2 * Real.log (2 * k) :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hk1 two_ne_zero) hl
  have h5 : Real.log (2 * (k : ℝ)) ≤ (k : ℝ) ^ 2 * Real.log (2 * k) := le_mul_of_one_le_left hl (one_le_pow₀ hk1)
  have h6 := mul_le_mul_of_nonneg_left h5 hl0
  have h7 := mul_le_mul_of_nonneg_left h4 hA0
  have h8 : 0 ≤ (Real.log ((n₀ : ℝ) + 1) + A) * Real.log (1 / ε) := mul_nonneg (add_nonneg hl0 hA0) hlε
  unfold relCount
  linarith only [h2, h3, h4, h6, h7, h8]

/-- **Relative error for `k ≥ 2`.** -/
theorem exists_relPairs_of_two_le {q : ℕ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ (k n T : ℕ) (ε : ℝ), 2 ≤ k → 2 ≤ n → 0 < ε →
    ε ≤ 1 → 1 / (2 * (1 - 2 / ((q : ℝ) ^ 2 + 1))) * (n * Real.log n) +
        C * n * ((k : ℝ) ^ 2 * Real.log (2 * k) + Real.log (1 / ε)) ≤ T →
      ApproxDesign.IsRelativeDesign (ApproxDesign.randomEdgeLaw q (unifW n) T) k ε := by
  obtain ⟨C, C₂, β, z, a, n₀, hC, hC₂, hgood⟩ := exists_good_pairCircuit hq
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = C + 200 := ⟨_, rfl⟩
  obtain ⟨A, hA, hhalf⟩ := Circuit.Good.hsN_run_le hq (show 1 ≤ C' by linarith only [hC, hC'])
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = 2 * 10 ^ 6 * Real.log q := ⟨_, rfl⟩
  have hC₀ : 0 ≤ C₀ := by
    rw [hC₀def]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg q)
  have hl0 : 0 ≤ Real.log ((n₀ : ℝ) + 1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n₀])
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 + Real.log ((n₀ : ℝ) + 1) + A := ⟨_, rfl⟩
  have hB : 0 ≤ C₀ * B := mul_nonneg hC₀ (by linarith only [hBdef, hl0, hA])
  refine ⟨2 * A + 2 * C₂ + 2 + C₀ * B, by linarith only [hA, hC₂, hB], ?_⟩
  intro k n T ε hk hn hε hε1 hT
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hnl : 0 ≤ n * Real.log n := mul_nonneg hn0.le (Real.log_natCast_nonneg n)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (k : ℝ) ^ 2 * Real.log (2 * k) + Real.log (1 / ε) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by linarith only [hW, one_le_sq_mul_log hk, hlε]
  have hW0 : 0 ≤ W := by linarith only [hW1]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 - rateU q := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by linarith only [hρ, rateU_le hq]
  have hρ' : 1 - 2 / ((q : ℝ) ^ 2 + 1) = ρ := hρ.symm
  rw [← hW, hρ'] at hT
  have hlead : 0 ≤ 1 / (2 * ρ) * (n * Real.log n) :=
    mul_nonneg (one_div_pos.2 (by linarith only [hρ0])).le hnl
  by_cases hbig : n₀ ≤ n ∧ Real.exp (A * k) ≤ n
  · have G := (hgood n hn hbig.1).mono (show C ≤ C' by linarith only [hC'])
    have h200 : (0 : ℝ) < 200 * n := by linarith only [hn0]
    have hμ1 : 1 / (200 * (n : ℝ)) ≤ 1 := (div_le_one h200).2 (by linarith only [hn1])
    have hμ2 : 1 / (1 / (200 * (n : ℝ))) ≤ C' * n := by
      rw [one_div_one_div]
      exact mul_le_mul_of_nonneg_right (by linarith only [hC, hC']) hn0.le
    have hexp : Real.exp (-Real.log (1 / ε)) = ε := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
    have hdiv : (T : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : T ≤ 2 * (T / 2) + 1)
    have hle : n * Real.log n / (4 * (1 - rateU q)) + C₂ * n +
        A * n * ((k : ℝ) ^ 2 * Real.log (2 * k) + Real.log (1 / ε)) ≤ ((T / 2 : ℕ) : ℝ) := by
      rw [← hW, ← hρ]
      have h3 : 0 ≤ C₂ * n * (W - 1) := mul_nonneg (mul_nonneg hC₂ hn0.le) (by linarith only [hW1])
      have h4 : 1 ≤ n * W := one_le_mul_of_one_le_of_one_le hn1 hW1
      have h5 : 1 / (2 * ρ) * (n * Real.log n) = 2 * (n * Real.log n / (4 * ρ)) := by ring
      have h6 : 0 ≤ C₀ * B * n * W := mul_nonneg (mul_nonneg hB hn0.le) hW0
      linarith only [hT, h3, h4, h5, h6, hdiv]
    have key : ∀ s : ℕ, T / 2 ≤ s → ∀ t ≤ k, ∀ Y : SecOp n q t 0 (Fin t → Reg n q), Y.PosSemidef →
        hsN (annChanW t 0 (Fin t → Reg n q) (unifW n) s Y) ≤ (1 + ε) * hsN (haarCE t 0 (Fin t → Reg n q) Y) := by
      intro s hs t ht Y hY
      have hs' : ((T / 2 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have h := hhalf n (pairCircuit hn) (n : ℝ) _ _ β z a (1 / (200 * (n : ℝ))) G (selfAdj_pairCircuit hn q)
        (one_div_pos.2 h200) hμ1 hμ2 (fun t => mergesFree_pairCircuit hq hn t) k hk hbig.2 (Real.log (1 / ε)) s hlε
        (hle.trans hs') t ht (Fin t → Reg n q) Y hY
      rwa [run_pairCircuit, hexp] at h
    refine (isRelativeDesign_randomEdgeLaw_iff (by omega) (ApproxDesign.unifW_nonneg hn) (sum_unifW hn) T k ε).2
      ((forall_relIidDesignLe_iff_weakRelLe (q := q) (unifW n) T k ε).1 fun t ht => ?_)
    have h := relIidDesignLe_of_hsN (q := q) (t := t) (a := T / 2) (b := T - T / 2) (ApproxDesign.unifW_nonneg hn)
      (sum_unifW hn) hε.le fun s hs Y hY => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        exact key s (by omega) t ht Y hY
    rwa [show T / 2 + (T - T / 2) = T by omega] at h
  · refine relRandomEdge q k n (unifW n) (1 / (n : ℝ)) T ε hq (by omega) hn hε hε1 (one_div_pos.2 hn0)
      (isCutBoundE_unifW hn) (le_trans ?_ hT)
    have h1 := relCount_le_of_few (n₀ := n₀) hk hn hε hε1 hA (by
      by_contra hcon
      push Not at hcon
      exact hbig hcon)
    rw [← hW, ← hBdef] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₀ hn0.le)
    have h3 : 0 ≤ (2 * A + 2 * C₂ + 2) * n * W :=
      mul_nonneg (mul_nonneg (by linarith only [hA, hC₂]) hn0.le) hW0
    rw [← hC₀def, show C₀ / (1 / (n : ℝ)) = C₀ * n by rw [div_div_eq_mul_div, div_one]]
    linarith only [h2, h3, hlead]

end UnifAdd

open UnifAdd ApproxDesign

/-- **Relative error**: the proof of `RelPairsSharp`. -/
theorem relPairsSharp : RelPairsSharp := by
  intro q hq
  obtain ⟨C, hC, H⟩ := exists_relPairs_of_two_le hq
  refine ⟨8 * C, by linarith only [hC], ?_⟩
  intro k n T ε hk hn hε hε1 hT
  have hCn : 0 ≤ C * n := mul_nonneg hC.le (Nat.cast_nonneg n)
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hE : 0 ≤ C * n * Real.log (1 / ε) := mul_nonneg hCn hlε
  rcases hk.eq_or_lt with rfl | hk2
  · -- one copy: a 2-design is a 1-design
    have h2 : IsRelativeDesign (randomEdgeLaw q (unifW n) T) 2 ε := by
      refine H 2 n T ε le_rfl hn hε hε1 (le_trans (add_le_add le_rfl ?_) hT)
      have l4 : Real.log (2 * ((2 : ℕ) : ℝ)) = 2 * Real.log 2 := by
        rw [show 2 * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have l1 : Real.log (2 * ((1 : ℕ) : ℝ)) = Real.log 2 := by rw [Nat.cast_one, mul_one]
      rw [l4, l1]
      push_cast
      linarith only [hE]
    have hw := ApproxDesign.unifW_nonneg hn
    have hw1 := sum_unifW hn
    exact (isRelativeDesign_randomEdgeLaw_iff (by omega) hw hw1 T 1 ε).2 fun t ht =>
      (isRelativeDesign_randomEdgeLaw_iff (by omega) hw hw1 T 2 ε).1 h2 t (by omega)
  · refine H k n T ε (by omega) hn hε hε1 (le_trans (add_le_add le_rfl ?_) hT)
    have h1 : 0 ≤ C * n * ((k : ℝ) ^ 2 * Real.log (2 * k)) :=
      mul_nonneg hCn (by linarith only [one_le_sq_mul_log (show 2 ≤ k by omega)])
    linarith only [hE, h1]

/-- **Additive error, parallel queries**: the proof of `AddPairsSharp`. -/
theorem addPairsSharp : AddPairsSharp := by
  intro q hq
  obtain ⟨C, hC, H⟩ := relPairsSharp q hq
  refine ⟨C, hC, ?_⟩
  intro k n T ε hk hn hε hε1 hT
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : 0 ≤ C * n * ((k : ℝ) ^ 2 * Real.log (2 * k)) :=
    mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg n))
      (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith only [hk1])))
  have hlog : Real.log (1 / ε ^ 2) = 2 * Real.log (1 / ε) := by
    rw [← one_div_pow, Real.log_pow, Nat.cast_ofNat]
  refine additiveOfRelativeDepth n q (unifW n) T (2 * T) k ε (by omega) (ApproxDesign.unifW_nonneg hn) (sum_unifW hn)
    hε.le le_rfl (H k n (2 * T) (ε ^ 2) hk hn (pow_pos hε 2) (pow_le_one₀ hε.le hε1) ?_)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 - 2 / ((q : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  rw [← hρ] at hT ⊢
  have h5 : 1 / (2 * ρ) * (n * Real.log n) = 2 * (1 / (4 * ρ) * (n * Real.log n)) := by ring
  rw [hlog, h5]
  push_cast
  linarith only [hT, hR]

end StrongKDesign

end
