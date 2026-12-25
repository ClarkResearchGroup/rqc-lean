import Mathlib

/-!
# Weights around a shortest path

`G` is a connected graph of maximum degree at most `Δ`, `P` a walk. A site at distance `d` from `P` has level
`j = d − 1` (zero if `d ≤ 1`) and weight `log (1 + z_j)`, where `z_0 = 1` and `z_{j+1} = z_j / (Q − z_j)`.

## Main results

* `zseq_le`: `z_j ≤ (3 / 2) Q^{-j}`.
* `card_ball_le`: a ball of radius `r` has at most `2 (Δ − 1)^r` sites.
* `sum_zseq_le`: if `Δ − 1 > Q` and `α = log Q / log (Δ − 1)`, then any `m` sites have total weight at most
  `K · m · min 1 ((D / m)^α)`, where `D` is the length of `P`.
-/

open Finset

noncomputable section

namespace StrongKDesign.Diam

/-- The sequence `z_j`. -/
def zseq (Q : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => zseq Q j / (Q - zseq Q j)

theorem zseq_bounds {Q : ℝ} (hQ : 4 ≤ Q) (j : ℕ) : 0 < zseq Q j ∧ zseq Q j ≤ 1 := by
  induction j with
  | zero => exact ⟨one_pos, le_rfl⟩
  | succ j ih =>
    have h : 0 < Q - zseq Q j := by linarith [ih.2]
    refine ⟨div_pos ih.1 h, ?_⟩
    show zseq Q j / (Q - zseq Q j) ≤ 1
    rw [div_le_one h]; linarith [ih.2]

theorem zseq_anti {Q : ℝ} (hQ : 4 ≤ Q) : Antitone (zseq Q) := by
  refine antitone_nat_of_succ_le fun j => ?_
  have h := zseq_bounds hQ j
  have h' : 0 < Q - zseq Q j := by linarith [h.2]
  show zseq Q j / (Q - zseq Q j) ≤ zseq Q j
  rw [div_le_iff₀ h']
  exact le_mul_of_one_le_right h.1.le (by linarith [h.2])

theorem zseq_le {Q : ℝ} (hQ : 4 ≤ Q) (j : ℕ) : zseq Q j ≤ 3 / 2 * (Q⁻¹) ^ j := by
  have key : ∀ j, (Q - 2) / (Q - 1) * Q ^ j + 1 / (Q - 1) ≤ (zseq Q j)⁻¹ := by
    intro j
    have h1 : Q - 1 ≠ 0 := by linarith
    induction j with
    | zero =>
      simp only [pow_zero, mul_one, zseq, inv_one]
      rw [← add_div, div_le_one (by linarith)]; linarith
    | succ j ih =>
      have h := zseq_bounds hQ j
      have e : (zseq Q (j + 1))⁻¹ = Q * (zseq Q j)⁻¹ - 1 := by
        show (zseq Q j / (Q - zseq Q j))⁻¹ = _
        rw [inv_div, sub_div, div_self h.1.ne', div_eq_mul_inv]
      have e2 : (Q - 2) / (Q - 1) * Q ^ (j + 1) + 1 / (Q - 1) =
          Q * ((Q - 2) / (Q - 1) * Q ^ j + 1 / (Q - 1)) - 1 := by
        field_simp
        ring
      rw [e, e2]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left ih (by linarith)) 1
  have h := zseq_bounds hQ j
  have h1 := key j
  have h2 : 2 / 3 * Q ^ j ≤ (zseq Q j)⁻¹ := by
    have h3 : (2 : ℝ) / 3 ≤ (Q - 2) / (Q - 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (show (0 : ℝ) ≤ Q by linarith) j)
    have h5 : (0 : ℝ) ≤ 1 / (Q - 1) := div_nonneg one_pos.le (by linarith)
    linarith
  have hQj : 0 < Q ^ j := pow_pos (by linarith) j
  have h6 := inv_anti₀ (mul_pos (by norm_num) hQj) h2
  rw [inv_inv] at h6
  refine h6.trans_eq ?_
  rw [mul_inv, inv_pow]; norm_num

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ : ℕ}

/-- The ball of radius `r`. -/
def ball (G : SimpleGraph (Fin n)) (u : Fin n) (r : ℕ) : Finset (Fin n) := univ.filter fun v => G.dist u v ≤ r

/-- The sphere of radius `r`. -/
def sphere (G : SimpleGraph (Fin n)) (u : Fin n) (r : ℕ) : Finset (Fin n) := univ.filter fun v => G.dist u v = r

omit [DecidableRel G.Adj] in
theorem exists_adj_dist_pred (hG : G.Connected) {u v : Fin n} {r : ℕ} (h : G.dist u v = r + 1) :
    ∃ w, G.Adj w v ∧ G.dist u w = r := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have hr : r < p.length := by omega
  have hadj := p.adj_getVert_succ hr
  have e : p.getVert (r + 1) = v := by
    rw [show r + 1 = p.length by omega, p.getVert_length]
  rw [e] at hadj
  refine ⟨_, hadj, le_antisymm ?_ ?_⟩
  · refine (SimpleGraph.dist_le (p.take r)).trans ?_
    rw [p.take_length]; omega
  · have h1 := hG.dist_triangle (u := u) (v := p.getVert r) (w := v)
    have h2 : G.dist (p.getVert r) v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj
    omega

theorem card_sphere_le (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) (u : Fin n) (r : ℕ) :
    (sphere G u (r + 1)).card ≤ Δ * (Δ - 1) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, mul_one]
    refine le_trans (card_le_card fun v hv => ?_) (hdeg u)
    rw [sphere, mem_filter] at hv
    rw [SimpleGraph.mem_neighborFinset]
    exact SimpleGraph.dist_eq_one_iff_adj.1 hv.2
  | succ r ih =>
    have hsub : sphere G u (r + 1 + 1) ⊆
        (sphere G u (r + 1)).biUnion fun w => (G.neighborFinset w).filter fun v => G.dist u v = r + 2 := by
      intro v hv
      rw [sphere, mem_filter] at hv
      obtain ⟨w, hw, hd⟩ := exists_adj_dist_pred hG hv.2
      rw [mem_biUnion]
      refine ⟨w, mem_filter.2 ⟨mem_univ _, hd⟩, mem_filter.2 ⟨?_, hv.2⟩⟩
      rwa [SimpleGraph.mem_neighborFinset]
    have hone : ∀ w ∈ sphere G u (r + 1),
        ((G.neighborFinset w).filter fun v => G.dist u v = r + 2).card ≤ Δ - 1 := by
      intro w hw
      rw [sphere, mem_filter] at hw
      obtain ⟨x, hx, hdx⟩ := exists_adj_dist_pred hG hw.2
      have hsub2 : ((G.neighborFinset w).filter fun v => G.dist u v = r + 2) ⊆ (G.neighborFinset w).erase x := by
        intro v hv
        rw [mem_filter] at hv
        rw [mem_erase]
        refine ⟨?_, hv.1⟩
        rintro rfl
        omega
      refine (card_le_card hsub2).trans ?_
      rw [card_erase_of_mem (by simpa using hx.symm), SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hdeg w) 1
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hone).trans ?_)
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ih

theorem card_ball_le (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) (hΔ : 4 ≤ Δ) (u : Fin n) (r : ℕ) :
    (ball G u r).card ≤ 2 * (Δ - 1) ^ r := by
  induction r with
  | zero =>
    have : ball G u 0 ⊆ {u} := by
      intro v hv
      rw [ball, mem_filter, Nat.le_zero] at hv
      rw [mem_singleton]
      exact ((hG.dist_eq_zero_iff).1 hv.2).symm
    refine (card_le_card this).trans ?_
    simp
  | succ r ih =>
    have hsub : ball G u (r + 1) ⊆ ball G u r ∪ sphere G u (r + 1) := by
      intro v hv
      rw [ball, mem_filter] at hv
      rw [mem_union, ball, sphere, mem_filter, mem_filter]
      rcases Nat.lt_or_ge (G.dist u v) (r + 1) with h | h
      · exact Or.inl ⟨mem_univ _, by omega⟩
      · exact Or.inr ⟨mem_univ _, by omega⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    refine (Nat.add_le_add ih (card_sphere_le hG hdeg u r)).trans ?_
    rw [pow_succ']
    have h1 : 2 + Δ ≤ (Δ - 1) * 2 := by omega
    calc 2 * (Δ - 1) ^ r + Δ * (Δ - 1) ^ r = (2 + Δ) * (Δ - 1) ^ r := by ring
      _ ≤ (Δ - 1) * 2 * (Δ - 1) ^ r := Nat.mul_le_mul_right _ h1
      _ = 2 * ((Δ - 1) * (Δ - 1) ^ r) := by ring

/-- Distance to the set `P`. -/
def distP (G : SimpleGraph (Fin n)) (P : List (Fin n)) (v : Fin n) : ℕ := sInf {d | ∃ u ∈ P, G.dist u v = d}

/-- The level of a site: its distance from `P` minus one. -/
def level (G : SimpleGraph (Fin n)) (P : List (Fin n)) (v : Fin n) : ℕ := distP G P v - 1

omit [DecidableRel G.Adj] in
theorem distP_le {P : List (Fin n)} {u v : Fin n} (hu : u ∈ P) : distP G P v ≤ G.dist u v :=
  Nat.sInf_le ⟨u, hu, rfl⟩

omit [DecidableRel G.Adj] in
theorem exists_distP {P : List (Fin n)} (hP : P ≠ []) (v : Fin n) : ∃ u ∈ P, G.dist u v = distP G P v := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil P hP
  exact Nat.sInf_mem (s := {d | ∃ u ∈ P, G.dist u v = d}) ⟨_, u, hu, rfl⟩

omit [DecidableRel G.Adj] in
theorem level_adj (hG : G.Connected) {P : List (Fin n)} (hP : P ≠ []) {x y : Fin n} (h : G.Adj x y) :
    level G P y ≤ level G P x + 1 := by
  obtain ⟨u, hu, hd⟩ := exists_distP (G := G) hP x
  have h1 := distP_le (G := G) (v := y) hu
  have h2 := hG.dist_triangle (u := u) (v := x) (w := y)
  rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h2
  unfold level
  omega

omit [DecidableRel G.Adj] in
theorem level_of_adj_mem {P : List (Fin n)} {x y : Fin n} (hx : x ∈ P) (h : G.Adj x y) :
    level G P x = 0 ∧ level G P y = 0 := by
  have h1 := distP_le (G := G) (v := x) hx
  have h2 := distP_le (G := G) (v := y) hx
  rw [SimpleGraph.dist_self] at h1
  rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h2
  unfold level
  omega

/-- The number of sites of level at most `j`. -/
theorem card_level_le (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) (hΔ : 4 ≤ Δ) {P : List (Fin n)}
    (hP : P ≠ []) (j : ℕ) :
    (univ.filter fun v => level G P v ≤ j).card ≤ P.length * (2 * (Δ - 1) ^ (j + 1)) := by
  have hsub : (univ.filter fun v => level G P v ≤ j) ⊆ P.toFinset.biUnion fun u => ball G u (j + 1) := by
    intro v hv
    rw [mem_filter] at hv
    obtain ⟨u, hu, hd⟩ := exists_distP (G := G) hP v
    rw [mem_biUnion]
    refine ⟨u, List.mem_toFinset.2 hu, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have := hv.2
    unfold level at this
    omega
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ fun u _ => card_ball_le hG hdeg hΔ u _).trans ?_)
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le P)

/-- The constant of `sum_zseq_le`. -/
def wK (Q : ℝ) (Δ : ℕ) : ℝ := 3 / 2 * (1 + 4 * ((Δ : ℝ) - 1) / (((Δ : ℝ) - 1) / Q - 1)) * Q

theorem wK_nonneg {Q : ℝ} (hQ : 4 ≤ Q) (hQΔ : Q < (Δ : ℝ) - 1) : 0 ≤ wK Q Δ := by
  have h1 : 0 < ((Δ : ℝ) - 1) / Q - 1 := by
    rw [sub_pos, one_lt_div (by linarith)]; exact hQΔ
  unfold wK
  have : 0 ≤ (Δ : ℝ) - 1 := by linarith
  have : 0 ≤ Q := by linarith
  positivity

/-- **The total weight of `m` sites.** -/
theorem sum_zseq_le (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) {Q : ℝ} (hQ : 4 ≤ Q)
    (hQΔ : Q < (Δ : ℝ) - 1) {P : List (Fin n)} (hP : P ≠ []) {D : ℕ} (hD : 1 ≤ D) (hPD : P.length ≤ D + 1)
    (T : Finset (Fin n)) {m : ℕ} (hm : 1 ≤ m) (hT : T.card ≤ m) :
    ∑ v ∈ T, zseq Q (level G P v) ≤
      wK Q Δ * (m * min 1 (((D : ℝ) / m) ^ (Real.log Q / Real.log ((Δ : ℝ) - 1)))) := by
  set α := Real.log Q / Real.log ((Δ : ℝ) - 1) with hα
  set d : ℝ := (Δ : ℝ) - 1 with hd
  have hQ0 : 0 < Q := by linarith
  have hd1 : 1 < d := by linarith
  have hd0 : 0 < d := by linarith
  have hlQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hld : 0 < Real.log d := Real.log_pos hd1
  have hα0 : 0 < α := div_pos hlQ hld
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hld]
    exact Real.log_le_log hQ0 hQΔ.le
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hΔ4 : 4 ≤ Δ := by
    have : (4 : ℝ) < Δ := by linarith
    have : 4 < Δ := by exact_mod_cast this
    omega
  set β := d / Q with hβ
  have hβ1 : 1 < β := (one_lt_div hQ0).2 hQΔ
  have hterm : ∀ v, zseq Q (level G P v) ≤ 3 / 2 * (Q⁻¹) ^ level G P v := fun v => zseq_le hQ _
  have hK : 1 ≤ 3 / 2 * (1 + 4 * d / (β - 1)) * Q := by
    have h1 : 0 ≤ 4 * d / (β - 1) := div_nonneg (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hwK : wK Q Δ = 3 / 2 * (1 + 4 * d / (β - 1)) * Q := rfl
  have hcard : (T.card : ℝ) ≤ m := by exact_mod_cast hT
  rcases le_or_gt ((D : ℝ)) m with hDm | hDm
  swap
  · have h1 : min 1 (((D : ℝ) / m) ^ α) = 1 := by
      refine min_eq_left (Real.one_le_rpow ?_ hα0.le)
      rw [one_le_div hm0]; exact hDm.le
    rw [h1, mul_one, hwK]
    refine le_trans (sum_le_card_nsmul T _ 1 fun v _ => (zseq_bounds hQ _).2) ?_
    rw [nsmul_eq_mul, mul_one]
    exact hcard.trans (le_mul_of_one_le_left hm0.le hK)
  have hmin : min 1 (((D : ℝ) / m) ^ α) = ((D : ℝ) / m) ^ α := by
    refine min_eq_right (Real.rpow_le_one (div_nonneg hD0.le hm0.le) ?_ hα0.le)
    rw [div_le_one hm0]; exact hDm
  set x : ℝ := Real.log ((m : ℝ) / D) / Real.log d with hx
  have hx0 : 0 ≤ x := by
    refine div_nonneg (Real.log_nonneg ?_) hld.le
    rwa [one_le_div hD0]
  set J := ⌊x⌋₊ with hJ
  have hJx : (J : ℝ) ≤ x := Nat.floor_le hx0
  have hxJ : x < J + 1 := Nat.lt_floor_add_one x
  -- `d ^ J ≤ m / D`
  have hdJ : (D : ℝ) * d ^ J ≤ m := by
    have h1 : (J : ℝ) * Real.log d ≤ Real.log ((m : ℝ) / D) := by
      rw [← le_div_iff₀ hld]; exact hJx
    have h2 : d ^ J ≤ (m : ℝ) / D := by
      have h3 := Real.exp_le_exp.2 h1
      rwa [Real.exp_nat_mul, Real.exp_log hd0, Real.exp_log (div_pos hm0 hD0)] at h3
    rw [le_div_iff₀ hD0] at h2
    linarith
  -- `Q ^ (-J) ≤ Q (D / m) ^ α`
  have hQJ : (Q⁻¹) ^ J ≤ Q * ((D : ℝ) / m) ^ α := by
    have e1 : ((D : ℝ) / m) ^ α = Real.exp (-(x * Real.log Q)) := by
      rw [Real.rpow_def_of_pos (div_pos hD0 hm0)]
      congr 1
      rw [hα, hx, Real.log_div hD0.ne' hm0.ne', Real.log_div hm0.ne' hD0.ne']
      ring
    have e2 : (Q⁻¹) ^ J = Real.exp (-(J * Real.log Q)) := by
      rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hQ0]
    have e3 : Q * Real.exp (-(x * Real.log Q)) = Real.exp (Real.log Q - x * Real.log Q) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hQ0]
    rw [e1, e2, e3, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right hxJ.le hlQ.le
    linarith
  have hsmall : ∑ v ∈ T.filter (fun v => ¬ level G P v < J), zseq Q (level G P v) ≤
      m * (3 / 2 * (Q⁻¹) ^ J) := by
    refine (sum_le_card_nsmul _ _ (3 / 2 * (Q⁻¹) ^ J) fun v hv => ?_).trans ?_
    · rw [mem_filter, not_lt] at hv
      exact (hterm v).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (inv_nonneg.2 hQ0.le) (inv_le_one_of_one_le₀ (by linarith)) hv.2)
        (by norm_num))
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_filter_le _ _)).trans hcard) ?_
      exact mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.2 hQ0.le) _)
  have hlarge : ∑ v ∈ T.filter (fun v => level G P v < J), zseq Q (level G P v) ≤
      3 / 2 * (4 * D * d) * (β ^ J / (β - 1)) := by
    have h1 : ∀ j < J, ∑ v ∈ (T.filter (fun v => level G P v < J)).filter (fun v => level G P v = j),
        zseq Q (level G P v) ≤ 3 / 2 * (4 * D * d) * β ^ j := by
      intro j _
      refine (sum_le_card_nsmul _ _ (3 / 2 * (Q⁻¹) ^ j) fun v hv => ?_).trans ?_
      · rw [mem_filter] at hv
        exact hv.2 ▸ hterm v
      have hc : (((T.filter (fun v => level G P v < J)).filter (fun v => level G P v = j)).card : ℝ) ≤
          4 * D * d ^ (j + 1) := by
        have h2 : ((T.filter (fun v => level G P v < J)).filter (fun v => level G P v = j)).card ≤
            P.length * (2 * (Δ - 1) ^ (j + 1)) := by
          refine le_trans (card_le_card fun v hv => ?_) (card_level_le hG hdeg hΔ4 hP j)
          rw [mem_filter] at hv
          exact mem_filter.2 ⟨mem_univ _, hv.2.le⟩
        have h3 : ((T.filter (fun v => level G P v < J)).filter (fun v => level G P v = j)).card ≤
            (2 * D) * (2 * (Δ - 1) ^ (j + 1)) := h2.trans (Nat.mul_le_mul_right _ (by omega))
        have h4 := (Nat.cast_le (α := ℝ)).2 h3
        have e : ((Δ - 1 : ℕ) : ℝ) = d := by
          rw [Nat.cast_sub (by omega), hd]; norm_num
        push_cast at h4
        rw [e] at h4
        linarith
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc
        (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.2 hQ0.le) _))).trans_eq ?_
      rw [hβ, div_pow, inv_pow, pow_succ]
      ring
    have h2 : ∑ v ∈ T.filter (fun v => level G P v < J), zseq Q (level G P v) =
        ∑ j ∈ range J, ∑ v ∈ (T.filter (fun v => level G P v < J)).filter (fun v => level G P v = j),
          zseq Q (level G P v) := by
      refine (sum_fiberwise_of_maps_to (fun v hv => ?_) _).symm
      rw [mem_filter] at hv
      exact mem_range.2 hv.2
    rw [h2]
    refine (sum_le_sum fun j hj => h1 j (mem_range.1 hj)).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) hD0.le) hd0.le))
    rw [geom_sum_eq hβ1.ne']
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hDβ : (D : ℝ) * β ^ J ≤ m * (Q⁻¹) ^ J := by
    rw [hβ, div_eq_mul_inv, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdJ (pow_nonneg (inv_nonneg.2 hQ0.le) _)
  have htot : ∑ v ∈ T, zseq Q (level G P v) ≤ m * (Q⁻¹) ^ J * (3 / 2 * (1 + 4 * d / (β - 1))) := by
    rw [← sum_filter_add_sum_filter_not T (fun v => level G P v < J)]
    refine (add_le_add hlarge hsmall).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hDβ
      (show 0 ≤ 3 / 2 * (4 * d) / (β - 1) from div_nonneg (by linarith) (by linarith))
    have e1 : 3 / 2 * (4 * (D : ℝ) * d) * (β ^ J / (β - 1)) = 3 / 2 * (4 * d) / (β - 1) * (D * β ^ J) := by
      ring
    have e2 : m * (Q⁻¹) ^ J * (3 / 2 * (1 + 4 * d / (β - 1))) =
        3 / 2 * (4 * d) / (β - 1) * (m * (Q⁻¹) ^ J) + m * (3 / 2 * (Q⁻¹) ^ J) := by ring
    rw [e1, e2]
    linarith
  refine htot.trans ?_
  have h1 : 0 ≤ 3 / 2 * (1 + 4 * d / (β - 1)) := by
    have : 0 ≤ 4 * d / (β - 1) := div_nonneg (by linarith) (by linarith)
    linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQJ hm0.le) h1).trans_eq ?_
  rw [hwK, hmin]; ring

end StrongKDesign.Diam

end
