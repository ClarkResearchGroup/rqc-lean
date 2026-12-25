import Designs.Model.TwoQueries.WeightStatement

/-!
# The volume bound `Ω_o ≤ 1 + Δ/(λ − Δ + 1)` for graphs of maximum degree `Δ`

* `distSphere G o j`: the vertices at graph distance `j` from `o`.
* `card_distSphere_succ_le`: in a connected graph of maximum degree `≤ Δ`, `|S_{j+1}| ≤ Δ (Δ − 1)^j`.
* `omegaDegree : OmegaDegree`: `volW G lam o ≤ 1 + Δ/(lam − Δ + 1)` when `Δ − 1 < lam` and `1 ≤ lam`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- The sphere of radius `j` around `o`. -/
def distSphere (G : SimpleGraph (Fin n)) (o : Fin n) (j : ℕ) : Finset (Fin n) :=
  univ.filter fun z => G.dist o z = j

lemma mem_distSphere {G : SimpleGraph (Fin n)} {o z : Fin n} {j : ℕ} :
    z ∈ distSphere G o j ↔ G.dist o z = j := by
  simp [distSphere]

/-- Every vertex at distance `m + 1` has a neighbour at distance `m`. -/
lemma exists_parent {G : SimpleGraph (Fin n)} (hG : G.Connected) {o z : Fin n} {m : ℕ}
    (hz : G.dist o z = m + 1) : ∃ y, G.Adj z y ∧ G.dist o y = m := by
  obtain ⟨p, hp⟩ := (hG.preconnected z o).exists_walk_length_eq_dist
  have c0 : G.dist o z = G.dist z o := SimpleGraph.dist_comm
  cases p with
  | nil => rw [SimpleGraph.Walk.length_nil] at hp; omega
  | cons h q =>
    rename_i y
    refine ⟨y, h, ?_⟩
    have h1 : G.dist y o ≤ q.length := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp
    have h2 : G.dist z o ≤ G.dist z y + G.dist y o := hG.dist_triangle
    have h3 : G.dist z y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
    have c1 : G.dist y o = G.dist o y := SimpleGraph.dist_comm
    have c2 : G.dist z y = G.dist y z := SimpleGraph.dist_comm
    omega

/-- Distances of adjacent vertices from `o` differ by at most one. -/
lemma dist_le_succ_of_adj {G : SimpleGraph (Fin n)} (hG : G.Connected) {o y z : Fin n}
    (h : G.Adj y z) : G.dist o z ≤ G.dist o y + 1 := by
  have := hG.dist_triangle (u := o) (v := y) (w := z)
  have h3 : G.dist y z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  omega

/-- `|S_{j+2}| ≤ (Δ − 1) |S_{j+1}|`. -/
lemma card_distSphere_add_two_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (o : Fin n) (j : ℕ) :
    (distSphere G o (j + 2)).card ≤ (Δ - 1) * (distSphere G o (j + 1)).card := by
  classical
  let f : Fin n → Fin n := fun z =>
    if h : ∃ y, G.Adj z y ∧ G.dist o y + 1 = G.dist o z then h.choose else z
  have hf : ∀ z ∈ distSphere G o (j + 2), G.Adj z (f z) ∧ f z ∈ distSphere G o (j + 1) := by
    intro z hz
    rw [mem_distSphere] at hz
    have h : ∃ y, G.Adj z y ∧ G.dist o y + 1 = G.dist o z := by
      obtain ⟨y, hy, hd⟩ := exists_parent hG (hz.trans rfl : G.dist o z = (j + 1) + 1)
      exact ⟨y, hy, by omega⟩
    have := h.choose_spec
    simp only [f, h, dite_true]
    exact ⟨this.1, by rw [mem_distSphere]; omega⟩
  have himg : (distSphere G o (j + 2)).image f ⊆ distSphere G o (j + 1) := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    exact (hf z hz).2
  calc (distSphere G o (j + 2)).card
      ≤ (Δ - 1) * ((distSphere G o (j + 2)).image f).card := by
        apply Finset.card_le_mul_card_image
        intro a ha
        have ha' := himg ha
        rw [mem_distSphere] at ha'
        obtain ⟨w, hw, hwd⟩ := exists_parent hG (m := j) (z := a) ha'
        have hsub : (distSphere G o (j + 2)).filter (fun x => f x = a) ⊆
            G.neighborFinset a \ {w} := by
          intro z hz
          rw [mem_filter] at hz
          obtain ⟨hz1, hz2⟩ := hz
          have := (hf z hz1).1
          rw [hz2] at this
          rw [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_singleton]
          refine ⟨this.symm, ?_⟩
          rintro rfl
          rw [mem_distSphere] at hz1
          omega
        calc _ ≤ (G.neighborFinset a \ {w}).card := card_le_card hsub
          _ = G.degree a - 1 := by
            rw [card_sdiff_of_subset (by simpa using hw), SimpleGraph.card_neighborFinset_eq_degree]
            simp
          _ ≤ Δ - 1 := Nat.sub_le_sub_right (hΔ a) 1
    _ ≤ (Δ - 1) * (distSphere G o (j + 1)).card :=
        Nat.mul_le_mul_left _ (card_le_card himg)

/-- `|S_{j+1}| ≤ Δ (Δ − 1)^j`. -/
theorem card_distSphere_succ_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (o : Fin n) (j : ℕ) :
    (distSphere G o (j + 1)).card ≤ Δ * (Δ - 1) ^ j := by
  induction j with
  | zero =>
    have : distSphere G o 1 = G.neighborFinset o := by
      ext z
      rw [mem_distSphere, SimpleGraph.mem_neighborFinset]
      constructor
      · intro h; exact SimpleGraph.dist_eq_one_iff_adj.mp h
      · intro h; exact SimpleGraph.dist_eq_one_iff_adj.mpr h
    rw [this, SimpleGraph.card_neighborFinset_eq_degree]
    simpa using hΔ o
  | succ j ih =>
    calc (distSphere G o (j + 1 + 1)).card ≤ (Δ - 1) * (distSphere G o (j + 1)).card :=
          card_distSphere_add_two_le G hG Δ hΔ o j
      _ ≤ (Δ - 1) * (Δ * (Δ - 1) ^ j) := Nat.mul_le_mul_left _ ih
      _ = Δ * (Δ - 1) ^ (j + 1) := by ring

theorem omegaDegree : OmegaDegree := by
  intro n G _ Δ lam o hG hΔ hlt hlam
  classical
  have hlam0 : 0 < lam := by linarith
  set r : ℝ := lam⁻¹ with hr
  have hr0 : 0 < r := inv_pos.mpr hlam0
  set d : ℝ := ((Δ - 1 : ℕ) : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hdlam : d < lam := by
    rcases Nat.eq_zero_or_pos Δ with h | h
    · simp [hd, h]; exact hlam0
    · have : d = (Δ : ℝ) - 1 := by simp [hd, Nat.cast_sub h]
      linarith
  set q : ℝ := r * d with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have : r * d < r * lam := mul_lt_mul_of_pos_left hdlam hr0
    rw [hq]; calc r * d < r * lam := this
      _ = 1 := by rw [hr]; field_simp
  -- group by distance
  have hdist : ∀ z, G.dist o z < n := by
    intro z
    obtain ⟨p, hp, hl⟩ := (hG.preconnected o z).exists_path_of_dist
    rw [← hl]
    simpa using hp.length_lt
  have hgroup : volW G lam o = ∑ j ∈ range n, ((distSphere G o j).card : ℝ) * r ^ j := by
    unfold volW kWt
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range n) (g := fun z => G.dist o z)
      (fun z _ => mem_range.mpr (hdist z))]
    refine sum_congr rfl fun j _ => ?_
    have : (univ.filter fun z => G.dist o z = j) = distSphere G o j := rfl
    rw [this, sum_congr rfl (g := fun _ => r ^ j) (fun z hz => by rw [mem_distSphere.mp hz]),
      sum_const, nsmul_eq_mul]
  have hterm : ∀ j, ((distSphere G o (j + 1)).card : ℝ) * r ^ (j + 1) ≤ Δ * r * q ^ j := by
    intro j
    have h1 : ((distSphere G o (j + 1)).card : ℝ) ≤ Δ * d ^ j := by
      have := card_distSphere_succ_le G hG Δ hΔ o j
      rw [hd]; exact_mod_cast this
    calc ((distSphere G o (j + 1)).card : ℝ) * r ^ (j + 1) ≤ Δ * d ^ j * r ^ (j + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Δ * r * q ^ j := by rw [hq, mul_pow]; ring
  have hS0 : (distSphere G o 0).card = 1 := by
    have : distSphere G o 0 = {o} := by
      ext z
      rw [mem_distSphere, mem_singleton, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
      constructor
      · rintro (h | h)
        · exact h.symm
        · exact absurd (hG.preconnected o z) h
      · rintro rfl; exact Or.inl rfl
    rw [this]; simp
  have hnpos : 0 < n := Fin.pos o
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hsum : volW G lam o ≤ 1 + Δ * r * ∑ j ∈ range N, q ^ j := by
    rw [hgroup, sum_range_succ', hS0, mul_sum]
    simp only [pow_zero, Nat.cast_one, mul_one]
    rw [add_comm]
    exact add_le_add_right (sum_le_sum fun j _ => hterm j) _
  have hgeom : ∑ j ∈ range N, q ^ j ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (by linarith)]
    have := geom_sum_mul_neg q N
    have hqN : 0 ≤ q ^ N := by positivity
    nlinarith [this, hqN]
  have hden : 0 < 1 - q := by linarith
  have hfinal : Δ * r * (1 / (1 - q)) = Δ / (lam - Δ + 1) := by
    rcases Nat.eq_zero_or_pos Δ with h | h
    · simp [h]
    · have hd' : d = (Δ : ℝ) - 1 := by simp [hd, Nat.cast_sub h]
      have hl' : lam - d ≠ 0 := by linarith
      have : 1 - q = (lam - d) / lam := by
        rw [hq, hr]; field_simp
      rw [this, hr, hd'] at *
      have hl2 : lam - ((Δ : ℝ) - 1) = lam - Δ + 1 := by ring
      rw [hl2] at *
      field_simp
  calc volW G lam o ≤ 1 + Δ * r * ∑ j ∈ range N, q ^ j := hsum
    _ ≤ 1 + Δ * r * (1 / (1 - q)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hgeom (by positivity)) _
    _ = omegaDeg lam Δ := by rw [hfinal]; rfl

end StrongDesign

end
