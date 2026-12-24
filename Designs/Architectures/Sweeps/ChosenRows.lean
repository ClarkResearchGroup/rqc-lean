import Architectures.Sweeps.ChosenDesign
import Architectures.Sweeps.ChosenRowsStatement
import Architectures.Sweeps.RowsSharp

/-!
# Table rows for designed schedules: trees, expanders, all-to-all

Corollaries of `chosenDesign` (`Sweeps/ChosenDesign.lean`); statements in `Sweeps/ChosenRowsStatement.lean`.

## Main results

* **`chosenRowTree`**, **`chosenRowExpander`**, **`chosenRowComplete`**;
* **`chosenRowTreeFixedK`**, **`chosenRowExpanderFixedK`**, **`chosenRowCompleteFixedK`**;
* `diam_le_of_expansion`: a connected graph with degrees `≤ Δ` and edge expansion `≥ h` has
  `diam ≤ 2 + 2 log n / log (1 + h / Δ)`;
* `heapGraph n`, the balanced binary tree on `Fin n`: connected, degrees `≤ 3`, `diam ≤ 2 log₂ n`.
-/

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign

/-! ## The diameter of an expander -/

section Expander

variable {n Δ : ℕ} {h : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The sites within distance `r` of `u`. -/
def rowBall (G : SimpleGraph (Fin n)) (u : Fin n) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => G.dist u v ≤ r

/-- While a ball has at most half of the sites, the next one is larger by a factor `1 + h / Δ`. -/
theorem rowBall_growth (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) (hexp : EdgeExpansionGe G h)
    (u : Fin n) (r : ℕ) (hhalf : 2 * (rowBall G u r).card ≤ n) :
    ((Δ : ℝ) + h) * (rowBall G u r).card ≤ Δ * (rowBall G u (r + 1)).card := by
  set B := rowBall G u r with hB
  set B' := rowBall G u (r + 1) with hB'
  have hsub : B ⊆ B' := fun v hv => by
    simp only [hB, hB', rowBall, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  have huB : u ∈ B := by simp [hB, rowBall]
  have hcut := hexp B (Finset.card_pos.2 ⟨u, huB⟩) hhalf
  have hcount : ((B ×ˢ Bᶜ).filter fun x => G.Adj x.1 x.2).card ≤ Δ * (B' \ B).card := by
    rw [mul_comm]
    have hmap : ∀ x ∈ (B ×ˢ Bᶜ).filter (fun x => G.Adj x.1 x.2), x.2 ∈ B' \ B := by
      rintro ⟨a, b⟩ hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hx
      obtain ⟨⟨ha, hb⟩, hab⟩ := hx
      refine Finset.mem_sdiff.2 ⟨?_, hb⟩
      simp only [hB, rowBall, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [hB', rowBall, Finset.mem_filter, Finset.mem_univ, true_and]
      have t := hconn.dist_triangle (u := u) (v := a) (w := b)
      have e : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hab
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_le_card_nsmul _ _ Δ fun b _ => ?_
    refine le_trans (Finset.card_le_card_of_injOn (fun x => x.1) (t := G.neighborFinset b) ?_ ?_) ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hx
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ← hx.2]
      exact hx.1.2.symm
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact Prod.ext hxy (hx.2.trans hy.2.symm)
    · rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hdeg b
  have hcard : (B' \ B).card + B.card = B'.card := Finset.card_sdiff_add_card_eq_card hsub
  have h1 : h * B.card ≤ (Δ : ℝ) * (B' \ B).card := hcut.trans (by exact_mod_cast hcount)
  have h2 : ((B' \ B).card : ℝ) + B.card = B'.card := by exact_mod_cast hcard
  rw [← h2]
  linear_combination h1

/-- **Expanders have logarithmic diameter.** -/
theorem diam_le_of_expansion (hn : 2 ≤ n) (hΔ : 1 ≤ Δ) (hh : 0 < h) (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hexp : EdgeExpansionGe G h) :
    (G.diam : ℝ) ≤ 2 + 2 * Real.log n / Real.log (1 + h / Δ) := by
  classical
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hl : 0 < Real.log (1 + h / Δ) := Real.log_pos (by have := div_pos hh hΔ0; linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- the first radius at which the ball around `u` has more than half of the sites
  have half : ∀ u : Fin n, ∃ r : ℕ, n < 2 * (rowBall G u r).card ∧
      (r : ℝ) ≤ 1 + Real.log n / Real.log (1 + h / Δ) := by
    intro u
    have hex : ∃ r, n < 2 * (rowBall G u r).card := by
      refine ⟨Finset.univ.sup fun v => G.dist u v, ?_⟩
      have : rowBall G u (Finset.univ.sup fun v => G.dist u v) = Finset.univ :=
        Finset.filter_true_of_mem fun v _ => Finset.le_sup (f := fun v => G.dist u v) (Finset.mem_univ v)
      rw [this, Finset.card_univ, Fintype.card_fin]
      omega
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    have grow : ∀ m, m < Nat.find hex → (1 + h / Δ) ^ m ≤ ((rowBall G u m).card : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro _
        have : u ∈ rowBall G u 0 := by simp [rowBall]
        rw [pow_zero]
        exact_mod_cast Finset.card_pos.2 ⟨u, this⟩
      | succ m ih =>
        intro hm
        have hhalf : 2 * (rowBall G u m).card ≤ n := not_lt.1 (Nat.find_min hex (by omega))
        have g := rowBall_growth hconn hdeg hexp u m hhalf
        have g' : (1 + h / Δ) * ((rowBall G u m).card : ℝ) ≤ (rowBall G u (m + 1)).card := by
          refine le_of_mul_le_mul_left ?_ hΔ0
          refine le_trans (le_of_eq ?_) g
          field_simp
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans g'
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, Nat.cast_zero]
      have := div_nonneg (Real.log_natCast_nonneg n) hl.le
      linarith
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hle : (1 + h / Δ) ^ m ≤ (n : ℝ) := by
      refine (grow m (by omega)).trans ?_
      exact_mod_cast (Finset.card_le_univ (rowBall G u m)).trans_eq (Fintype.card_fin n)
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hlog
    have : (m : ℝ) ≤ Real.log n / Real.log (1 + h / Δ) := (le_div_iff₀ hl).2 hlog
    rw [hm, Nat.cast_succ]
    linarith
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨r, hr, hrle⟩ := half u
  obtain ⟨s, hs, hsle⟩ := half v
  have hmeet : (rowBall G u r ∩ rowBall G v s).Nonempty := by
    have h1 := Finset.card_union_add_card_inter (rowBall G u r) (rowBall G v s)
    have h2 := (Finset.card_le_univ (rowBall G u r ∪ rowBall G v s)).trans_eq (Fintype.card_fin n)
    exact Finset.card_pos.1 (by omega)
  obtain ⟨w, hw⟩ := hmeet
  simp only [rowBall, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have t := hconn.dist_triangle (u := u) (v := w) (w := v)
  rw [SimpleGraph.dist_comm (u := w)] at t
  have hd : G.diam ≤ r + s := by omega
  have hd' : (G.diam : ℝ) ≤ r + s := by exact_mod_cast hd
  rw [mul_div_assoc]
  linarith

end Expander

/-! ## The balanced binary tree on `Fin n` -/

/-- The balanced binary tree on `Fin n`: the parent of `v > 0` is `(v - 1) / 2`. -/
def heapGraph (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => u.val = (v.val - 1) / 2

/-- Every site is joined to the site `0` by a walk of length at most `log₂ (v + 1)`. -/
theorem heapGraph_walk {n : ℕ} (hn : 0 < n) (v : Fin n) :
    ∃ p : (heapGraph n).Walk v ⟨0, hn⟩, p.length ≤ Nat.log 2 (v.val + 1) := by
  obtain ⟨m, hm⟩ := v
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact ⟨.nil, Nat.zero_le _⟩
    obtain ⟨p, hp⟩ := ih ((m - 1) / 2) (by omega) (by omega)
    have hadj : (heapGraph n).Adj ⟨m, hm⟩ ⟨(m - 1) / 2, by omega⟩ := by
      rw [heapGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun e => ?_, Or.inr rfl⟩
      have := Fin.ext_iff.1 e
      simp only at this
      omega
    refine ⟨.cons hadj p, ?_⟩
    have e : (m - 1) / 2 + 1 = (m + 1) / 2 := by omega
    have hlog : 1 ≤ Nat.log 2 (m + 1) := Nat.log_pos one_lt_two (by omega)
    simp only [SimpleGraph.Walk.length_cons] at hp ⊢
    rw [e, Nat.log_div_base] at hp
    omega

theorem heapGraph_connected {n : ℕ} (hn : 0 < n) : (heapGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, -⟩ := heapGraph_walk hn u
  obtain ⟨p', -⟩ := heapGraph_walk hn v
  exact p.reachable.trans p'.reachable.symm

theorem heapGraph_dist {n : ℕ} (hn : 0 < n) (v : Fin n) : (heapGraph n).dist ⟨0, hn⟩ v ≤ Nat.log 2 n := by
  obtain ⟨p, hp⟩ := heapGraph_walk hn v
  rw [SimpleGraph.dist_comm]
  exact (SimpleGraph.dist_le p).trans (hp.trans (Nat.log_mono_right v.isLt))

theorem heapGraph_degree {n : ℕ} [DecidableRel (heapGraph n).Adj] (v : Fin n) : (heapGraph n).degree v ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ (Fin.val_injective (n := n))]
  have hsub : ((heapGraph n).neighborFinset v).image Fin.val ⊆
      {(v.val - 1) / 2, 2 * v.val + 1, 2 * v.val + 2} := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    rw [SimpleGraph.mem_neighborFinset, heapGraph, SimpleGraph.fromRel_adj] at hw
    have hne : v.val ≠ w.val := fun e => hw.1 (Fin.ext e)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

/-! ## The rows -/

/-- `1 ≤ k log (2 n k / ε)` and `log n ≤ k log (2 n k / ε)`. -/
theorem chosenRow_logs {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ (k : ℝ) * Real.log (2 * n * k / ε) ∧ Real.log n ≤ (k : ℝ) * Real.log (2 * n * k / ε) := by
  obtain ⟨-, h1, h2⟩ := log_le_rowA hk hn hε hε1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h := le_mul_of_one_le_left (zero_le_one.trans h1) hk1
  exact ⟨h1.trans h, h2.trans h⟩

/-- **`ChosenRowTree` holds.** -/
theorem chosenRowTree : ChosenRowTree := by
  intro q Δ γ hq hγ
  obtain ⟨C, hC, H'⟩ := chosenDesign q Δ γ hq hγ
  refine ⟨2 * C, by positivity, fun k n H G _ r hk hn hgap hconn hdeg hr ε hε hε1 => ?_⟩
  obtain ⟨L, R, S, hS, hadj, hR, herr⟩ := H' k n G hk hn hgap hconn hdeg ε hε hε1
  refine ⟨L, R, S, hS, hadj, hR.trans ?_, herr⟩
  have hd : (G.diam : ℝ) ≤ 2 * H := by exact_mod_cast diam_le_two_mul hconn r hr
  have h1 := (chosenRow_logs hk hn hε hε1).1
  exact (mul_le_mul_of_nonneg_left (show _ ≤ 2 * ((H : ℝ) + (k : ℝ) * Real.log (2 * n * k / ε)) by linarith)
    hC.le).trans_eq (by ring)

/-- **`ChosenRowExpander` holds.** -/
theorem chosenRowExpander : ChosenRowExpander := by
  intro q Δ γ h hq hγ hh
  obtain ⟨C, hC, H'⟩ := chosenDesign q Δ γ hq hγ
  set c : ℝ := 3 + 2 / Real.log (1 + h / (max Δ 1 : ℕ)) with hc
  have hΔ1 : 1 ≤ max Δ 1 := le_max_right _ _
  have hΔ0 : (0 : ℝ) < (max Δ 1 : ℕ) := by exact_mod_cast hΔ1
  have hl : 0 < Real.log (1 + h / (max Δ 1 : ℕ)) := Real.log_pos (by have := div_pos hh hΔ0; linarith)
  have hc0 : 0 < c := by positivity
  refine ⟨C * c, mul_pos hC hc0, fun k n G _ hk hn hgap hconn hdeg hexp ε hε hε1 => ?_⟩
  obtain ⟨L, R, S, hS, hadj, hR, herr⟩ := H' k n G hk hn hgap hconn hdeg ε hε hε1
  refine ⟨L, R, S, hS, hadj, hR.trans ?_, herr⟩
  have hd := diam_le_of_expansion hn hΔ1 hh hconn (fun v => (hdeg v).trans (le_max_left _ _)) hexp
  obtain ⟨h1, h2⟩ := chosenRow_logs hk hn hε hε1
  set X := (k : ℝ) * Real.log (2 * n * k / ε) with hX
  have h3 : 2 * Real.log n / Real.log (1 + h / (max Δ 1 : ℕ)) ≤ 2 / Real.log (1 + h / (max Δ 1 : ℕ)) * X := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  refine (mul_le_mul_of_nonneg_left (show _ ≤ c * X from ?_) hC.le).trans_eq (by ring)
  rw [hc, add_mul]
  linarith

/-- **`ChosenRowComplete` holds**: the schedule uses the edges of the balanced binary tree. -/
theorem chosenRowComplete : ChosenRowComplete := by
  classical
  intro q γ hq hγ
  obtain ⟨C, hC, H'⟩ := chosenRowTree q 3 γ hq hγ
  refine ⟨3 * C, by positivity, fun k n hk hn hgap ε hε hε1 => ?_⟩
  have hn0 : 0 < n := by omega
  obtain ⟨L, R, S, hS, -, hR, herr⟩ := H' k n (Nat.log 2 n) (heapGraph n) ⟨0, hn0⟩ hk hn hgap
    (heapGraph_connected hn0) (fun v => heapGraph_degree v) (heapGraph_dist hn0) ε hε hε1
  refine ⟨L, R, S, hS, hR.trans ?_, herr⟩
  obtain ⟨-, h2⟩ := chosenRow_logs hk hn hε hε1
  have h2n : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn0.ne'
  have hH := Real.log_le_log (by positivity) h2n
  rw [Real.log_pow] at hH
  have h3 : (Nat.log 2 n : ℝ) * (1 / 2) ≤ Nat.log 2 n * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (show _ ≤ 3 * ((k : ℝ) * Real.log (2 * n * k / ε)) by linarith)
    hC.le).trans_eq (by ring)

/-! ## One fixed `k` -/

/-- For one `k`, `k log (2 n k / ε)` is at most a constant times `log (n / ε)`. -/
theorem chosenRow_fixedK {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (k : ℝ) * Real.log (2 * n * k / ε) ≤
        (k * (1 + 2 * Real.log (2 * k))) * Real.log ((n : ℝ) / ε) ∧
      0 ≤ Real.log ((n : ℝ) / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : (2 : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hlX : 1 / 2 ≤ Real.log ((n : ℝ) / ε) :=
    le_trans (by linarith only [Real.log_two_gt_d9]) (Real.log_le_log two_pos hX)
  have hl2k : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  have e : Real.log (2 * n * k / ε) = Real.log ((n : ℝ) / ε) + Real.log (2 * k) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨?_, by linarith⟩
  rw [e, mul_assoc (k : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left hlX hl2k
  linear_combination 2 * this

/-- **`ChosenRowTreeFixedK` holds.** -/
theorem chosenRowTreeFixedK : ChosenRowTreeFixedK := by
  intro q Δ k hq hk
  obtain ⟨C, hC, H'⟩ := chosenRowTree q Δ (pathGap q k) hq (pathGap_pos hq (by omega))
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set K : ℝ := k * (1 + 2 * Real.log (2 * k)) with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  refine ⟨C * K, mul_pos hC (by linarith), fun n H G _ r hn hconn hdeg hr ε hε hε1 => ?_⟩
  obtain ⟨L, R, S, hS, hadj, hR, herr⟩ :=
    H' k n H G r hk hn (pathGapGe_pathGap q k) hconn hdeg hr ε hε hε1
  refine ⟨L, R, S, hS, hadj, hR.trans ?_, herr⟩
  have h := (chosenRow_fixedK hk hn hε hε1).1
  refine (mul_le_mul_of_nonneg_left (show _ ≤ K * ((H : ℝ) + Real.log ((n : ℝ) / ε)) from ?_) hC.le).trans_eq
    (by ring)
  have := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) H) hK1
  linear_combination h + this

/-- **`ChosenRowExpanderFixedK` holds.** -/
theorem chosenRowExpanderFixedK : ChosenRowExpanderFixedK := by
  intro q Δ k h hq hk hh
  obtain ⟨C, hC, H'⟩ := chosenRowExpander q Δ (pathGap q k) h hq (pathGap_pos hq (by omega)) hh
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  refine ⟨C * (k * (1 + 2 * Real.log (2 * k))), by positivity,
    fun n G _ hn hconn hdeg hexp ε hε hε1 => ?_⟩
  obtain ⟨L, R, S, hS, hadj, hR, herr⟩ :=
    H' k n G hk hn (pathGapGe_pathGap q k) hconn hdeg hexp ε hε hε1
  refine ⟨L, R, S, hS, hadj, hR.trans ?_, herr⟩
  exact (mul_le_mul_of_nonneg_left (chosenRow_fixedK hk hn hε hε1).1 hC.le).trans_eq (by ring)

/-- **`ChosenRowCompleteFixedK` holds.** -/
theorem chosenRowCompleteFixedK : ChosenRowCompleteFixedK := by
  intro q k hq hk
  obtain ⟨C, hC, H'⟩ := chosenRowComplete q (pathGap q k) hq (pathGap_pos hq (by omega))
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  refine ⟨C * (k * (1 + 2 * Real.log (2 * k))), by positivity, fun n hn ε hε hε1 => ?_⟩
  obtain ⟨L, R, S, hS, hR, herr⟩ := H' k n hk hn (pathGapGe_pathGap q k) ε hε hε1
  refine ⟨L, R, S, hS, hR.trans ?_, herr⟩
  exact (mul_le_mul_of_nonneg_left (chosenRow_fixedK hk hn hε hε1).1 hC.le).trans_eq (by ring)

end Chosen

end StrongKDesign

end
