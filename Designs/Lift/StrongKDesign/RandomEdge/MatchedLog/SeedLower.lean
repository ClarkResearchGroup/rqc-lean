import StrongKDesign.RandomEdge.Exp.IidK2W
import StrongKDesign.RandomEdge.Matched.ConeLower
import StrongKDesign.RandomEdge.Matched.Convert
import StrongKDesign.RandomEdge.Matched.CutLower
import StrongKDesign.RandomEdge.Matched.Submult
import StrongKDesign.RandomEdge.MatchedLog.CountDefs
import StrongKDesign.Witness.PairWeight

/-!
# Random edges: the bounded-degree seed, amplification, and lower bounds on the 2-design count

Notation: `L = log (1/θ)`, `D = diam G`, `E` the number of edges.

## Main results

* `mc_rgT2Deg`, `mc_seed`: at maximum degree at most `q²`, `O(E (D + log (n/θ)))` gates have strong 2-error at most `θ`.
* `mc_card_le_pow_diam`, `mc_log_le_diam`: `n ≤ (d + 1)^D` at maximum degree `d`, so `log n = O(D)`.
* `mc_amplify`: repetition lowers a forward `k`-error `1/4` to `θ` in `O(L)` repetitions.
* `mc_lower`: light cone and one-site cut give `E (D + L) ≤ 36 d T₂` on at least three sites.
* `mc_two_sites`, `mc_one_le_T₂`: two sites, and `1 ≤ T₂`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign MeasureTheory

variable {n q k E : ℕ} {Δ θ : ℝ}

/-! ## Elementary facts -/

theorem mc_ceil_le {x y : ℝ} (h : x ≤ y) (hy : 0 ≤ y) : (⌈x⌉₊ : ℝ) ≤ y + 1 := by
  rcases le_or_gt 0 x with hx | hx
  · exact ((Nat.ceil_lt_add_one hx).le).trans (by linarith)
  · rw [Nat.ceil_eq_zero.mpr hx.le]
    simpa using by linarith

theorem mc_log_two_le_log (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

/-! ## The bounded-degree seed -/

theorem mcLm_facts (hq : 2 ≤ q) :
    1 ≤ mcLm q ∧ ((q ^ 2 : ℕ) : ℝ) - 1 < mcLm q ∧ mcLm q < (q : ℝ) ^ 2 ∧
      omegaDeg (mcLm q) (q ^ 2) = 1 + 2 * (q : ℝ) ^ 2 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  unfold mcLm omegaDeg
  push_cast
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have : (q : ℝ) ^ 2 - 1 / 2 - (q : ℝ) ^ 2 + 1 = 1 / 2 := by ring
  rw [this]
  ring

/-- The rate of the bounded-degree seed at unit weight. -/
theorem mc_rate_pos (hq : 2 ≤ q) :
    0 < cU q (mcLm q) * kappaB q (mcLm q) 1 (omegaDeg (mcLm q) (q ^ 2)) := by
  obtain ⟨h1, -, h3, h4⟩ := mcLm_facts hq
  have hc := cU_pos q (mcLm q) h3
  have hm := m0U_pos q (mcLm q) h3
  have hl : 0 < mcLm q := by linarith
  rw [h4]
  unfold kappaB
  have : 0 < min 1 (mcLm q / (m0U q (mcLm q) + 1)) := lt_min one_pos (by positivity)
  positivity

theorem mcS_facts (hq : 2 ≤ q) : 0 ≤ Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) ∧ 1 ≤ mcS q := by
  obtain ⟨h1, -, -, h4⟩ := mcLm_facts hq
  have hr := mc_rate_pos hq
  have h5 := Real.log_nonneg h1
  have h6 : 0 ≤ Real.log (omegaDeg (mcLm q) (q ^ 2)) := by
    rw [h4]
    exact Real.log_nonneg (by have : 0 ≤ (q : ℝ) ^ 2 := by positivity
                              linarith)
  refine ⟨by linarith, ?_⟩
  unfold mcS
  have h7 : 0 ≤ (Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) + 1) /
      (cU q (mcLm q) * kappaB q (mcLm q) 1 (omegaDeg (mcLm q) (q ^ 2))) := div_nonneg (by linarith) hr.le
  have h8 : 0 ≤ 8 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 := by positivity
  linarith

/-- The bounded-degree seed at accuracy `η` takes `O(E (D + log (n/η)))` gates. -/
theorem mc_rgT2Deg (hq : 2 ≤ q) (hn : 2 ≤ n) (hE : 1 ≤ E) {D : ℕ} (hD : 1 ≤ D) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (rgT2Deg n q (q ^ 2) E D (mcLm q) η : ℝ) ≤ mcS q * (E * (D + (Real.log n + Real.log (1 / η)))) := by
  obtain ⟨hA, -⟩ := mcS_facts hq
  have hr := mc_rate_pos hq
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < E := by linarith
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hln := mc_log_two_le_log hn
  have hl2 := Real.log_two_gt_d9
  norm_num at hl2
  have hl2' := Real.log_two_lt_d9
  norm_num at hl2'
  have hη2 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hX : Real.log ((n : ℝ) / η) = Real.log n + Real.log (1 / η) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
  have h35 : Real.log (35 * n / η) ≤ 5 + (Real.log n + Real.log (1 / η)) := by
    have h1 : Real.log 35 ≤ 5 := by
      have : Real.log 35 ≤ Real.log (2 ^ 6) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    rw [show 35 * (n : ℝ) / η = 35 * (n / η) by ring, Real.log_mul (by norm_num) (by positivity), hX]
    linarith
  set X := Real.log n + Real.log (1 / η) with hXdef
  have hX0 : 69 / 100 ≤ X := by linarith
  set A := Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) with hAdef
  set R := cU q (mcLm q) * kappaB q (mcLm q) 1 (omegaDeg (mcLm q) (q ^ 2)) with hRdef
  set B := (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  have h5 := Real.log_nonneg (mcLm_facts hq).1
  have hΩ : 0 ≤ Real.log (omegaDeg (mcLm q) (q ^ 2)) := by
    rw [(mcLm_facts hq).2.2.2]
    exact Real.log_nonneg (by have : 0 ≤ (q : ℝ) ^ 2 := by positivity
                              linarith)
  have hS : mcS q = (A + 1) / R + 8 * B + 1 := rfl
  have hDX : 1 ≤ D + X := by linarith
  have h1E : 1 ≤ E * (D + X) := one_le_mul_of_one_le_of_one_le hE1 hDX
  have hP0 : 0 ≤ (A + 1) / R * (E * (D + X)) := mul_nonneg (div_nonneg (by linarith) hr.le) (by linarith)
  have hP1 : 0 ≤ 8 * B * (E * (D + X)) := mul_nonneg (by positivity) (by linarith)
  have hk : cU q (mcLm q) * kappaB q (mcLm q) (1 / (E : ℝ)) (omegaDeg (mcLm q) (q ^ 2)) = R / E := by
    rw [hRdef]; unfold kappaB; ring
  have hfirst : ((D : ℝ) * Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) +
      Real.log ((n : ℝ) / η)) / (cU q (mcLm q) * kappaB q (mcLm q) (1 / (E : ℝ)) (omegaDeg (mcLm q) (q ^ 2))) ≤
      (A + 1) / R * (E * (D + X)) := by
    rw [hk, hX, div_div_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hr.le
    rw [mul_comm (E : ℝ), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hE0.le
    have e1 : Real.log (omegaDeg (mcLm q) (q ^ 2)) ≤ Real.log (omegaDeg (mcLm q) (q ^ 2)) * D :=
      le_mul_of_one_le_right hΩ hD1
    have e2 : 0 ≤ A * X := mul_nonneg hA (by linarith)
    rw [hAdef] at e2 ⊢
    linarith
  have hsecond : randSameTimeCut n q (1 / (E : ℝ)) η ≤ 8 * B * (E * (D + X)) := by
    unfold randSameTimeCut
    rw [← hBdef, div_div_eq_mul_div, div_one]
    have e1 : Real.log (35 * n / η) ≤ 4 * (D + X) + 1 := by linarith
    have e2 : Real.log (35 * n / η) ≤ 4 * (D + X) := by linarith
    calc 2 * B * Real.log (35 * n / η) * E ≤ 2 * B * (4 * (D + X)) * E := by gcongr
      _ = _ := by ring
  unfold rgT2Deg
  refine (mc_ceil_le (max_le (hfirst.trans (le_add_of_nonneg_right hP1))
    (hsecond.trans (le_add_of_nonneg_left hP0))) (by linarith)).trans ?_
  rw [hS]
  linarith

/-! ## Diameter and size -/

/-- A connected graph of maximum degree `d` has at most `(d + 1)^diam` sites. -/
theorem mc_card_le_pow_diam (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) : n ≤ (d + 1) ^ G.diam := by
  classical
  let x : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨x⟩
  have key : ∀ r : ℕ, (Finset.univ.filter fun v => G.dist x v ≤ r).card ≤ (d + 1) ^ r := by
    intro r
    induction r with
    | zero =>
      rw [pow_zero, Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero] at ha hb
      rw [← (hconn x a).dist_eq_zero_iff.mp ha, ← (hconn x b).dist_eq_zero_iff.mp hb]
    | succ r ih =>
      have hsub : (Finset.univ.filter fun v => G.dist x v ≤ r + 1) ⊆
          (Finset.univ.filter fun v => G.dist x v ≤ r).biUnion fun u => insert u (G.neighborFinset u) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset]
        by_cases h : G.dist x v ≤ r
        · exact ⟨v, h, Or.inl rfl⟩
        · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v x
          rw [SimpleGraph.dist_comm] at hp
          cases p with
          | nil => simp at h
          | @cons _ u _ hadj p' =>
            refine ⟨u, ?_, Or.inr hadj.symm⟩
            have h1 := SimpleGraph.dist_le p'
            rw [SimpleGraph.dist_comm] at h1
            simp only [SimpleGraph.Walk.length_cons] at hp
            omega
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ (d + 1) fun u _ => ?_).trans ?_
      · refine (Finset.card_insert_le _ _).trans ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact Nat.succ_le_succ (hdeg u)
      · rw [smul_eq_mul, pow_succ]
        exact Nat.mul_le_mul_right _ ih
  have h := key G.diam
  rwa [Finset.filter_true_of_mem fun v _ =>
    SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn), Finset.card_univ,
    Fintype.card_fin] at h

theorem mc_one_le_diam (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hconn : G.Connected) : 1 ≤ G.diam := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact Nat.one_le_iff_ne_zero.mpr (SimpleGraph.connected_iff_diam_ne_zero.mp hconn)

/-- `log n ≤ q² diam` at maximum degree `q²`. -/
theorem mc_log_le_diam (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ q ^ 2) : Real.log n ≤ (q : ℝ) ^ 2 * G.diam := by
  have h := mc_card_le_pow_diam hn hconn hdeg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (n : ℝ) ≤ ((q : ℝ) ^ 2 + 1) ^ G.diam := by exact_mod_cast h
  have h2 := Real.log_le_log hn0 h1
  rw [Real.log_pow] at h2
  have h3 : Real.log ((q : ℝ) ^ 2 + 1) ≤ (q : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < (q : ℝ) ^ 2 + 1 by positivity)
    linarith
  calc Real.log n ≤ G.diam * Real.log ((q : ℝ) ^ 2 + 1) := h2
    _ ≤ G.diam * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

/-! ## Amplification -/

section Graph

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The bounded-degree seed in the form used below. -/
theorem mc_seed (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ q ^ 2) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) {m : ℕ} (hm : rgT2Deg n q (q ^ 2) (reE G) G.diam (mcLm q) η ≤ m) :
    SErrLe (iidLawW n q (reW G) m) 2 η ∧ ParErrLe (iidLawW n q (reW G) m) 1 1 η := by
  obtain ⟨h1, h2, h3, -⟩ := mcLm_facts hq
  have hE : (0 : ℝ) < 1 / (reE G : ℝ) := by
    have := reE_pos hn hconn
    positivity
  exact k2_iidLawW_deg hq hn hconn (reW_isSampling hn hconn) hdeg h1 h2 h3 hE (fun _ he => reW_add_swap he) hη hη1 hm

/-- Amplification: from error `θ₁ ≤ 1/4` at `T₁` gates to error `θ ≤ θ₁` at `3 T₁ log (1/θ)/log (1/θ₁)` gates. -/
theorem mc_amplify {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {θ₁ : ℝ} (hθ1 : 0 < θ₁)
    (hθ14 : θ₁ ≤ 1 / 4) (hθ : 0 < θ) (hle : θ ≤ θ₁) {T₁ : ℕ} (h : AFwdLe (iidLawW n q w T₁) k θ₁) :
    ∃ T : ℕ, (T : ℝ) ≤ 3 * (Real.log (1 / θ) / Real.log (1 / θ₁)) * T₁ ∧ AFwdLe (iidLawW n q w T) k θ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log (1 / θ₁) with hℓ
  set L := Real.log (1 / θ) with hL
  have h4 : 2 * Real.log 2 ≤ ℓ := by
    have : Real.log (2 ^ 2) ≤ ℓ := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hθ1]; linarith)
    rwa [Real.log_pow] at this
  have hLℓ : ℓ ≤ L := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hθ hle)
  have hℓ0 : 0 < ℓ := by linarith
  have hr : 1 ≤ L / ℓ := by rwa [le_div_iff₀ hℓ0, one_mul]
  have hj1 : 2 * (L / ℓ) ≤ (⌈2 * (L / ℓ)⌉₊ : ℝ) := Nat.le_ceil _
  have hj2 : (⌈2 * (L / ℓ)⌉₊ : ℝ) ≤ 3 * (L / ℓ) := (mc_ceil_le le_rfl (by linarith)).trans (by linarith)
  set j := ⌈2 * (L / ℓ)⌉₊ with hj
  have hj0 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  refine ⟨j * T₁, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_right hj2 (Nat.cast_nonneg _)
  · have hit := aFwdLe_iidLawW_iterate hw0 hw1 h hj0 le_rfl
    refine fun p p' hp => parErrLe_mono (hit p p' hp) ?_
    have hpos : 0 < (2 * θ₁) ^ j / 2 := by positivity
    rw [← Real.log_le_log_iff hpos hθ, Real.log_div (by positivity) (by norm_num), Real.log_pow,
      Real.log_mul (by norm_num) hθ1.ne']
    have e1 : Real.log θ₁ = -ℓ := by rw [hℓ, one_div, Real.log_inv, neg_neg]
    have e2 : Real.log θ = -L := by rw [hL, one_div, Real.log_inv, neg_neg]
    rw [e1, e2]
    have h5 : L ≤ j * (ℓ - Real.log 2) := by
      calc L = 2 * (L / ℓ) * (ℓ / 2) := by field_simp
        _ ≤ j * (ℓ - Real.log 2) := mul_le_mul hj1 (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith

end Graph

/-! ## The lower bound on `T₂` -/

/-- **Lower bound at `k = 2`** on at least three sites of maximum degree `d`: `E (diam G + log (1/θ)) ≤ 36 d T₂`. -/
theorem mc_lower {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hn : 3 ≤ n) (hconn : G.Connected)
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (hθ4 : θ ≤ 1 / 4) {T₂ : ℕ}
    (h : AFwdLe (iidLawW n q (reW G) T₂) 2 θ) :
    (reE G : ℝ) * (G.diam + Real.log (1 / θ)) ≤ 36 * d * T₂ := by
  classical
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos (by omega) hconn
  let x : Fin n := ⟨0, by omega⟩
  have hT : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hdx : 0 < G.degree x := hconn.preconnected.degree_pos_of_nontrivial x
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hdx.trans_le (hdeg x)
  have hmd : MaxDegLe G d := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have h1 := ConeLower.cone_lower_diam hq (by omega) hconn hmd hθ4 (h 1 1 (by norm_num))
  have hl2 := Real.log_two_gt_d9
  norm_num at hl2
  have hcone : (reE G : ℝ) * G.diam ≤ 12 * d * T₂ := by
    have e : Real.log 2 / 8 * ((reE G : ℝ) / d) * G.diam = Real.log 2 * (reE G * G.diam) / (8 * d) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ (reE G : ℝ) * G.diam := by positivity
    have h3 := mul_le_mul_of_nonneg_right hl2.le h2
    linarith
  have hne : ({x} : Finset (Fin n)) ≠ Finset.univ := fun h => by
    have := congrArg Finset.card h
    simp at this
    omega
  have hbd : (SetChain.bd G {x}).card ≤ d := by
    refine le_trans ?_ (hdeg x)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      obtain ⟨hp1, -, hp3⟩ := SetChain.mem_bd.1 hp
      rw [Finset.mem_singleton] at hp1
      simpa [hp1] using hp3
    · intro p hp p' hp' hpp
      have h1 := Finset.mem_singleton.1 (SetChain.mem_bd.1 hp).1
      have h2 := Finset.mem_singleton.1 (SetChain.mem_bd.1 hp').1
      exact Prod.ext (h1.trans h2.symm) hpp
  have h4 := log_le_of_parErrLe hq hn (reW_nonneg G) (sum_reW (reE_pos (by omega) hconn))
    (Finset.singleton_nonempty x) hne hθ4 (h 2 0 (by norm_num))
  rw [cutW_reW_eq_bd] at h4
  have hcut : (reE G : ℝ) * Real.log (1 / θ) ≤ 24 * d * T₂ := by
    have hbd' : ((SetChain.bd G {x}).card : ℝ) ≤ d := by exact_mod_cast hbd
    calc (reE G : ℝ) * Real.log (1 / θ)
        ≤ reE G * (24 * (((SetChain.bd G {x}).card : ℝ) / reE G) * T₂) := mul_le_mul_of_nonneg_left h4 hE.le
      _ = 24 * ((SetChain.bd G {x}).card : ℝ) * T₂ := by field_simp
      _ ≤ _ := by gcongr
  linarith

/-! ## Two sites -/

/-- The register of two sites, read on the pair of sites of an ordered edge. -/
def mcPairEquiv (q : ℕ) (e : Edge 2) : Fin q × Fin q ≃ Reg 2 q where
  toFun p := fun i => if i = e.1.1 then p.1 else p.2
  invFun x := (x e.1.1, x e.1.2)
  left_inv p := by simp [e.2.symm]
  right_inv x := by
    funext i
    have he := e.2
    by_cases h : i = e.1.1
    · simp [h]
    · have : i = e.1.2 := by
        have h1 := i.2; have h2 := e.1.1.2; have h3 := e.1.2.2
        rw [Fin.ext_iff] at h ⊢
        have : (e.1.1 : ℕ) ≠ e.1.2 := fun h' => he (Fin.ext h')
        omega
      simp [this, e.2.symm]

/-- On two sites one gate is Haar on the whole register. -/
theorem mc_lawAvg_two (e : Edge 2) (f : Matrix (Reg 2 q) (Reg 2 q) ℂ → ℝ) :
    lawAvg (q := q) (fun _ : Fin 1 => e) f = haarLaw f := by
  have hgate : ∀ u : UG (Fin q × Fin q), embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) =
      ((Rqc.reindexUG (mcPairEquiv q e) u : UG (Reg 2 q)) : Matrix (Reg 2 q) (Reg 2 q) ℂ) := by
    intro u
    rw [Rqc.coe_reindexUG]
    ext x y
    have : ∀ k : Fin 2, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k := by
      intro k h1 h2
      exfalso
      have he : (e.1.1 : ℕ) ≠ e.1.2 := fun h' => e.2 (Fin.ext h')
      have h3 := k.2; have h4 := e.1.1.2; have h5 := e.1.2.2
      rw [Ne, Fin.ext_iff] at h1 h2
      omega
    simp only [embedGate, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [ite_eq_left this]
    rfl
  unfold lawAvg haarLaw gateMeasure
  have hc : ∀ g : Fin 1 → UG (Fin q × Fin q), circuit (fun _ : Fin 1 => e) g = embedGate e (g 0 : Matrix _ _ ℂ) := by
    intro g
    simp [circuit]
  simp only [hc, hgate]
  have hpi := (measurePreserving_funUnique (haar (Fin q × Fin q)) (Fin 1)).integral_comp
    (MeasurableEquiv.measurableEmbedding _)
    (fun u => f ((Rqc.reindexUG (mcPairEquiv q e) u : UG (Reg 2 q)) : Matrix (Reg 2 q) (Reg 2 q) ℂ))
  refine Eq.trans hpi ?_
  exact Rqc.integral_reindexUG (mcPairEquiv q e)
    (fun U : UG (Reg 2 q) => f (U : Matrix (Reg 2 q) (Reg 2 q) ℂ))

/-- On two sites every positive number of gates has error `0`. -/
theorem mc_two_sites {w : Edge 2 → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hθ : 0 ≤ θ) {T : ℕ} (hT : 1 ≤ T) :
    SErrLe (iidLawW 2 q w T) k θ := by
  have hsum : ∑ S : Fin 1 → Edge 2, w (S 0) = 1 :=
    ((Equiv.funUnique (Fin 1) (Edge 2)).sum_comp fun e => w e).trans hw1
  have h1 : iidLawW 2 q w 1 = haarLaw := by
    funext f
    unfold iidLawW
    have : ∀ S : Fin 1 → Edge 2, schedWeight w S * lawAvg (q := q) S f = w (S 0) * haarLaw f := by
      intro S
      have hS : S = fun _ => S 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hS, mc_lawAvg_two]
      simp [schedWeight]
    simp only [this]
    rw [← Finset.sum_mul, hsum, one_mul]
  refine sErrLe_iidLawW_of_le hw0 hw1 (T := 1) ?_ hT
  rw [h1]
  intro r _ wd α κ Ω _ _ _ _ _ c
  simpa [wordErr, tv] using hθ

/-- Strong 2-error at most `1/4` needs at least one gate. -/
theorem mc_one_le_T₂ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ q ^ 2) (hθ4 : θ ≤ 1 / 4) {T₂ : ℕ} (h : AFwdLe (iidLawW n q (reW G) T₂) 2 θ) :
    1 ≤ T₂ := by
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  have hmd : MaxDegLe G (q ^ 2) := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have h1 := ConeLower.cone_lower_diam hq hn hconn hmd hθ4 (h 1 1 (by norm_num))
  have hD : (1 : ℝ) ≤ G.diam := by exact_mod_cast mc_one_le_diam hn hconn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : (0 : ℝ) < ((q ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < q ^ 2)
  have h2 : 0 < Real.log 2 / 8 * ((reE G : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * G.diam := by positivity
  exact_mod_cast h2.trans_le h1

end StrongKDesign

end
