import Architectures.Sweeps.Headline
import Architectures.Sweeps.RowsSharpStatement
import Architectures.Sweeps.SweepRows
import Architectures.Tree.Graph

/-!
# Table rows for one fixed sweep, cost `k log(2k)`

Proofs of the statements of `Sweeps/RowsSharpStatement.lean`, from `periodicDesign`, `periodicProfileDesign` and
`sweepSharpDesignPoly`.

## Main results

* **`rowDiam`**, **`rowPathCycle`**, **`rowTree`**, **`rowDaryTree`**, **`rowExpander`**, **`rowGrid`**;
* **`rowDiamFixedK`**, **`rowPathCycleFixedK`**, **`rowTreeFixedK`**, **`rowDaryTreeFixedK`**,
  **`rowExpanderFixedK`**, **`rowGridFixedK`**;
* `rowExpanderW`: `W_G ≤ (2∆ − 1)(1 + log n) / h` on a graph with edge expansion `≥ h`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## Arithmetic of `A` -/

/-- `log (2nk/ε) ≤ A` and `1 ≤ log (2nk/ε)`. -/
theorem log_le_rowA {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (2 * n * k / ε) ≤ rowA k n ε ∧ 1 ≤ Real.log (2 * n * k / ε) ∧ Real.log n ≤ Real.log (2 * n * k / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨h1, h2⟩ := headline_logs hk hn hε hε1
  have hnX : (n : ℝ) ≤ 2 * n * k / ε := by
    rw [le_div_iff₀ hε]
    have h := mul_le_mul_of_nonneg_left hε1 hn0.le
    have h' := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * n) (show (1 : ℝ) ≤ k by linarith)
    linarith only [h, h', hn0]
  have hkl : 1 ≤ (k : ℝ) * Real.log (2 * k) := one_le_mul_of_one_le_of_one_le (by linarith) h1
  refine ⟨le_mul_of_one_le_left (by linarith) hkl, by linarith, Real.log_le_log hn0 hnX⟩

/-- The factor that `k` costs when `A` is compared with `log (n/ε)`. -/
def rowK (k : ℕ) : ℝ := 1 + (k : ℝ) * Real.log (2 * k) * (1 + 2 * Real.log (2 * k))

theorem one_le_rowK {k : ℕ} (hk : 2 ≤ k) : 1 ≤ rowK k := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  have : 0 ≤ (k : ℝ) * Real.log (2 * k) * (1 + 2 * Real.log (2 * k)) := by positivity
  unfold rowK
  linarith

/-- `A ≤ rowK k · log (n/ε)`. -/
theorem rowA_le {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    rowA k n ε ≤ rowK k * Real.log ((n : ℝ) / ε) ∧ 0 ≤ Real.log ((n : ℝ) / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlk : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : (2 : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hlx : 1 / 2 ≤ Real.log (n / ε) := by
    have := Real.log_le_log (by norm_num) hx
    linarith only [this, Real.log_two_gt_d9]
  have hsplit : Real.log (2 * n * k / ε) = Real.log (2 * k) + Real.log (n / ε) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨?_, by linarith⟩
  unfold rowA rowK
  rw [hsplit]
  have b : (k : ℝ) * Real.log (2 * k) * (Real.log (2 * k) + Real.log (n / ε)) ≤
      (k : ℝ) * Real.log (2 * k) * ((1 + 2 * Real.log (2 * k)) * Real.log (n / ε)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hlx hlk
    linear_combination 2 * this
  have e : (0 : ℝ) ≤ Real.log (n / ε) := by linarith
  linear_combination b + e

/-- `C (X + A) ≤ C · rowK k · (X + log (n/ε))`. -/
theorem fixedK_bound {k n : ℕ} {ε C X : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    (hX : 0 ≤ X) : C * (X + rowA k n ε) ≤ C * rowK k * (X + Real.log ((n : ℝ) / ε)) := by
  have h := (rowA_le hk hn hε hε1).1
  have h' := le_mul_of_one_le_left hX (one_le_rowK hk)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linear_combination h + h'

/-! ## Degree at most `q² + 1`: the diameter -/

/-- **`RowDiam` holds.** -/
theorem rowDiam : RowDiam := by
  intro q Δ χ γ hq hΔ hγ
  obtain ⟨C, hC, H⟩ := periodicDesign q Δ χ γ hq hγ
  refine ⟨C, hC, fun k n ε G _ B₀ R M S hk hn hε hε1 hconn hdeg hB hgap hS hR => ?_⟩
  refine H k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hgap hS (le_trans ?_ hR)
  rw [rowA, sweepPhi, ite_eq_left hΔ]
  refine mul_le_mul_of_nonneg_left (add_le_add_left (min_le_right _ _) _) hC.le

/-- The diameter of a connected graph is at most its number of sites. -/
theorem diam_le_card {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 0 < n) (hconn : G.Connected) : G.diam ≤ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, v, h⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hl⟩ := hconn.exists_path_of_dist u v
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  omega

/-- **`RowPathCycle` holds.** -/
theorem rowPathCycle : RowPathCycle := by
  intro q χ γ hq hγ
  have h4 : 4 ≤ q ^ 2 := by nlinarith
  obtain ⟨C, hC, H⟩ := rowDiam q 2 χ γ hq (by omega) hγ
  refine ⟨C, hC, fun k n ε G _ B₀ R M S hk hn hε hε1 hconn hdeg hB hgap hS hR => ?_⟩
  refine H k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hgap hS (le_trans ?_ hR)
  have h : (G.diam : ℝ) ≤ n := by exact_mod_cast diam_le_card (by omega) hconn
  exact mul_le_mul_of_nonneg_left (add_le_add_left h _) hC.le

/-! ## Trees -/

/-- A connected graph of radius at most `H` has diameter at most `2H`. -/
theorem diam_le_two_mul {n H : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (r : Fin n)
    (hr : ∀ v, G.dist r v ≤ H) : G.diam ≤ 2 * H := by
  have : Nonempty (Fin n) := ⟨r⟩
  obtain ⟨u, v, h⟩ := G.exists_dist_eq_diam
  have h1 := hconn.dist_triangle (u := u) (v := r) (w := v)
  rw [SimpleGraph.dist_comm (u := u) (v := r)] at h1
  have := hr u
  have := hr v
  omega

/-- **`RowTree` holds.** -/
theorem rowTree : RowTree := by
  intro q Δ χ γ hq hΔ hγ
  obtain ⟨C, hC, H'⟩ := rowDiam q Δ χ γ hq hΔ hγ
  refine ⟨2 * C, by linarith, fun k n H ε G _ r B₀ R M S hk hn hε hε1 hconn hdeg hr hB hgap hS hR => ?_⟩
  refine H' k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hgap hS (le_trans ?_ hR)
  have h : (G.diam : ℝ) ≤ 2 * H := by exact_mod_cast diam_le_two_mul hconn r hr
  have hA := log_le_rowA hk hn hε hε1
  have hA0 : 0 ≤ rowA k n ε := by linarith [hA.1, hA.2.1]
  rw [mul_comm 2 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

/-! ## Complete `b`-ary trees -/

section Dary

variable {n b H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

theorem daryGraph_adj_par (T : IsDaryTree b H root par ht) {x : Fin n} (hx : x ≠ root) :
    (daryGraph root par).Adj x (par x) :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨(T.par_ne_self hx).symm, Or.inl ⟨hx, rfl⟩⟩

/-- Every site of the `b`-ary tree is joined to the root by a walk of length at most `H`. -/
theorem daryGraph_walk (T : IsDaryTree b H root par ht) (x : Fin n) :
    ∃ p : (daryGraph root par).Walk x root, p.length ≤ H := by
  have key : ∀ (m : ℕ) (x : Fin n), H - ht x = m →
      ∃ p : (daryGraph root par).Walk x root, p.length ≤ m := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have hxr : x = root := (T.ht_eq_iff x).1 (by have := T.ht_le x; omega)
      subst hxr
      exact ⟨.nil, le_rfl⟩
    | succ m ih =>
      intro x hx
      have hxr : x ≠ root := fun h => by
        rw [h, T.ht_root] at hx
        omega
      obtain ⟨p, hp⟩ := ih (par x) (by rw [T.ht_par x hxr]; omega)
      exact ⟨.cons (daryGraph_adj_par T hxr) p, by simpa using hp⟩
  obtain ⟨p, hp⟩ := key _ x rfl
  exact ⟨p, hp.trans (Nat.sub_le _ _)⟩

theorem daryGraph_connected (T : IsDaryTree b H root par ht) : (daryGraph root par).Connected := by
  have : Nonempty (Fin n) := ⟨root⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, -⟩ := daryGraph_walk T u
  obtain ⟨p', -⟩ := daryGraph_walk T v
  exact p.reachable.trans p'.reachable.symm

theorem daryGraph_dist (T : IsDaryTree b H root par ht) (v : Fin n) : (daryGraph root par).dist root v ≤ H := by
  obtain ⟨p, hp⟩ := daryGraph_walk T v
  rw [SimpleGraph.dist_comm]
  exact (SimpleGraph.dist_le p).trans hp

theorem daryGraph_degree (T : IsDaryTree b H root par ht) [DecidableRel (daryGraph root par).Adj] (v : Fin n) :
    (daryGraph root par).degree v ≤ b + 1 := by
  have hsub : (daryGraph root par).neighborFinset v ⊆ insert (par v) (daryChildren root par v) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, daryGraph, SimpleGraph.fromRel_adj] at hw
    rw [Finset.mem_insert, mem_daryChildren]
    rcases hw.2 with h | h
    · exact Or.inl h.2.symm
    · exact Or.inr h
  have hch : (daryChildren root par v).card ≤ b := by
    rcases Nat.eq_zero_or_pos (ht v) with h | h
    · rw [T.daryChildren_eq_empty h]
      exact Nat.zero_le _
    · rw [T.card_daryChildren h]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

/-- The height of a `b`-ary tree with `b ≥ 2` is logarithmic. -/
theorem dary_height_le (T : IsDaryTree b H root par ht) (hb : 2 ≤ b) :
    (H : ℝ) * Real.log 2 ≤ Real.log n := by
  have h1 : 2 ^ H ≤ n := by
    have h : b ^ H ≤ ∑ i ∈ Finset.range (H + 1), b ^ i :=
      Finset.single_le_sum (f := fun i => b ^ i) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ H)
    rw [← T.card_eq] at h
    exact (Nat.pow_le_pow_left hb H).trans h
  have h2 : ((2 : ℝ) ^ H) ≤ n := by exact_mod_cast h1
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h2

end Dary

/-- **`RowDaryTree` holds.** -/
theorem rowDaryTree : RowDaryTree := by
  classical
  intro q b χ γ hq hb hbq hγ
  obtain ⟨C, hC, H'⟩ := rowTree q (b + 1) χ γ hq (by omega) hγ
  refine ⟨5 * C, by linarith, fun k n H ε root par ht B₀ R M S T hk hn hε hε1 hB hgap hS hR => ?_⟩
  refine H' k n H ε (daryGraph root par) root B₀ R M S hk hn hε hε1 (daryGraph_connected T)
    (fun v => daryGraph_degree T v) (daryGraph_dist T) hB hgap hS (le_trans ?_ hR)
  obtain ⟨hA, -, hln⟩ := log_le_rowA hk hn hε hε1
  have hH := dary_height_le T hb
  have h2 : (H : ℝ) * (1 / 2) ≤ H * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg H)
  rw [mul_comm 5 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

/-! ## Expanders -/

/-- On a graph of maximum degree `∆`, a largest crossing matching has a `1/(2∆ − 1)` fraction of the cut edges. -/
theorem card_cut_le_crossMatch {n Δ : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (A : Finset (Fin n)) :
    ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card ≤ (2 * Δ - 1) * crossMatch G A := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_crossMatching G A
  set E := (A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2 with hE
  have memE : ∀ x : Fin n × Fin n, x ∈ E ↔ x.1 ∈ A ∧ x.2 ∉ A ∧ G.Adj x.1 x.2 := fun x => by
    rw [hE, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, and_assoc]
  -- every cut edge meets the matching
  have hmax : ∀ e ∈ E, ∃ m ∈ M, e.1 = m.1 ∨ e.2 = m.2 := by
    intro e he
    by_contra hne
    push Not at hne
    have heM : e ∉ M := fun h => (hne e h).1 rfl
    have hins : IsCrossMatching G A (insert e M) := by
      refine ⟨fun m hm => ?_, fun m hm m' hm' h => ?_⟩
      · rcases Finset.mem_insert.1 hm with rfl | hm
        · exact (memE _).1 he
        · exact hM.1 m hm
      · rcases Finset.mem_insert.1 hm with h1 | h1 <;> rcases Finset.mem_insert.1 hm' with h2 | h2
        · rw [h1, h2]
        · rw [h1] at h
          exact absurd h (not_or.2 (hne m' h2))
        · rw [h2] at h
          exact absurd (h.imp Eq.symm Eq.symm) (not_or.2 (hne m h1))
        · exact hM.2 m h1 m' h2 h
    have h := card_le_crossMatch hins
    rw [Finset.card_insert_of_notMem heM] at h
    omega
  -- each edge of the matching meets at most `2∆ − 1` cut edges
  have hfib : ∀ m ∈ M, (E.filter fun e => e.1 = m.1 ∨ e.2 = m.2).card ≤ 2 * Δ - 1 := by
    intro m hm
    have hmE : m ∈ E := (memE _).2 (hM.1 m hm)
    have h1 : (E.filter fun e => e.1 = m.1).card ≤ Δ := by
      refine le_trans (Finset.card_le_card_of_injOn (t := G.neighborFinset m.1) Prod.snd (fun e he => ?_)
        (fun a ha c hc h => ?_)) (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _)
      · have he' := Finset.mem_filter.1 he
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ← he'.2]
        exact ((memE _).1 he'.1).2.2
      · have ha' := (Finset.mem_filter.1 ha).2
        have hc' := (Finset.mem_filter.1 hc).2
        exact Prod.ext (ha'.trans hc'.symm) h
    have h2 : (E.filter fun e => e.2 = m.2).card ≤ Δ := by
      refine le_trans (Finset.card_le_card_of_injOn (t := G.neighborFinset m.2) Prod.fst (fun e he => ?_)
        (fun a ha c hc h => ?_)) (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _)
      · have he' := Finset.mem_filter.1 he
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ← he'.2]
        exact ((memE _).1 he'.1).2.2.symm
      · have ha' := (Finset.mem_filter.1 ha).2
        have hc' := (Finset.mem_filter.1 hc).2
        exact Prod.ext h (ha'.trans hc'.symm)
    have hint : 0 < ((E.filter fun e => e.1 = m.1) ∩ E.filter fun e => e.2 = m.2).card :=
      Finset.card_pos.2 ⟨m, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hmE, rfl⟩, Finset.mem_filter.2 ⟨hmE, rfl⟩⟩⟩
    have h := Finset.card_union_add_card_inter (E.filter fun e => e.1 = m.1) (E.filter fun e => e.2 = m.2)
    rw [Finset.filter_or]
    omega
  have hcover : E ⊆ M.biUnion fun m => E.filter fun e => e.1 = m.1 ∨ e.2 = m.2 := fun e he => by
    obtain ⟨m, hm, h⟩ := hmax e he
    exact Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_filter.2 ⟨he, h⟩⟩
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum hfib).trans (le_of_eq ?_)
  rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]

/-- **`RowExpanderW` holds.** -/
theorem rowExpanderW : RowExpanderW := by
  intro n Δ h G _ hΔ hh hdeg hexp
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hd : 0 < 2 * (Δ : ℝ) - 1 := by linarith
  have hcross : ∀ A : Finset (Fin n),
      h / (2 * Δ - 1) * (min A.card (n - A.card) : ℕ) ≤ crossMatch G A := by
    intro A
    have hcut : h * (min A.card (n - A.card) : ℕ) ≤ (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) := by
      have hAn : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
      rcases Nat.eq_zero_or_pos (min A.card (n - A.card)) with h0 | h0
      · rw [h0]
        simp
      have hcompl : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
      rcases Nat.le_total (2 * A.card) n with h2 | h2
      · rw [show min A.card (n - A.card) = A.card by omega]
        exact hexp A (by omega) h2
      · rw [show min A.card (n - A.card) = Aᶜ.card by omega]
        refine (hexp Aᶜ (by omega) (by omega)).trans (Nat.cast_le.2 ?_)
        refine Finset.card_le_card_of_injOn Prod.swap (fun x hx => ?_) (Prod.swap_injective.injOn)
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, compl_compl] at hx
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.symm⟩
    have hm : (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) ≤ (2 * Δ - 1) * crossMatch G A := by
      have h' := Nat.cast_le (α := ℝ) |>.2 (card_cut_le_crossMatch hΔ hdeg A)
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
      simpa using h'
    rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm (crossMatch G A : ℝ)]
    exact hcut.trans hm
  refine (profileWLog n G (h / (2 * Δ - 1)) (div_pos hh hd) hcross).trans (le_of_eq ?_)
  rw [div_div_eq_mul_div, mul_comm]

/-- **`RowExpander` holds.** -/
theorem rowExpander : RowExpander := by
  intro q Δ γ h hq hγ hh
  obtain ⟨C, hC, H⟩ := periodicProfileDesign q Δ γ hq hγ
  set c : ℝ := 256 / 3 * (2 * (2 * Δ + 1) / h) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c + C, by linarith, fun k n χ ε G _ B₀ R M S hk hn hε hε1 hconn hdeg hexp hB hgap hS hR => ?_⟩
  refine H k n χ ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hgap hS (le_trans ?_ hR)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hΔ : 1 ≤ Δ := by
    have h1 := hconn.preconnected.degree_pos_of_nontrivial ⟨0, by omega⟩
    have h2 := hdeg ⟨0, by omega⟩
    omega
  have hW := rowExpanderW n Δ h G hΔ hh hdeg hexp
  obtain ⟨hA, h1, hln⟩ := log_le_rowA hk hn hε hε1
  have hln0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hW' : profileW G ≤ 2 * (2 * Δ + 1) / h * rowA k n ε := by
    refine hW.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hh.le
    have a : (2 * (Δ : ℝ) - 1) * (1 + Real.log n) ≤ (2 * Δ + 1) * (1 + Real.log n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have b : (2 * (Δ : ℝ) + 1) * (1 + Real.log n) ≤ (2 * Δ + 1) * (2 * rowA k n ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linear_combination a + b
  have e : C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) = C * rowA k n ε := by
    unfold rowA
    ring
  have hW'' := mul_le_mul_of_nonneg_left hW' (show (0 : ℝ) ≤ 256 / 3 by norm_num)
  rw [e, hc]
  linear_combination hW''

/-! ## Brickwork -/

/-- **`RowGrid` holds.** -/
theorem rowGrid : RowGrid := by
  intro q D γ hq hD hγ
  obtain ⟨C, A, hC, hA, H⟩ := sweepSharpDesignPoly q (4 * D - 2) γ hq (by omega) hγ
  set C' : ℝ := 156 * (D : ℝ) ^ 2 + 194 * (2 + A) + 1026 + C with hC'
  have hD2 : (0 : ℝ) ≤ 156 * (D : ℝ) ^ 2 := by positivity
  refine ⟨C', by linarith, fun k L s M ε σ S hk hL hε hε1 hgap hσ hS hs => ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hn : 2 ≤ L ^ D := GridD.two_le_pow hD hL
  have hB := period_isGSweep hL hσ 0
  obtain ⟨h0, h1, h2⟩ := headline_seed_log (A := A) hk hn hε hε1 hA
  obtain ⟨ha, -, hln⟩ := log_le_rowA hk hn hε hε1
  set ε' := (ε / (2 * ((L ^ D : ℕ) : ℝ) * k)) ^ A with hε'
  have hε'0 : 0 < ε' := by
    have : (0 : ℝ) < ((L ^ D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L ^ D)
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hlog : Real.log ((L : ℝ) ^ (2 * D) / ε') =
      Real.log ((L ^ D : ℕ) : ℝ) + Real.log (((L ^ D : ℕ) : ℝ) / ε') := by
    have hn0 : ((L ^ D : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ^ D ≠ 0)
    rw [← Real.log_mul hn0 (div_ne_zero hn0 hε'0.ne'), ← mul_div_assoc]
    congr 2
    push_cast
    ring
  have hln0 : 0 ≤ Real.log ((L ^ D : ℕ) : ℝ) := Real.log_natCast_nonneg _
  refine H k (L ^ D) ε (gateGraph (period L D σ 0)) (fun B => B = period L D σ 0)
    (fun ε' => 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε') + 512) s M S hk hn hε hε1 hB.1 hgap
    (fun B h => by rw [h]; exact graphSweep_gateGraph hB) ?_ ?_ ?_
  · intro ε'' h0' h1' R M' S' hS' hR
    refine brickworkDepth_k2 L D q (2 * D * R) M' σ S' ε'' hD hL hq h0' h1' hσ
      ((tiled_const_iff.1 hS').trans (brickwork_eq_replicate hσ R).symm) ?_
    have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    push_cast
    have h2 := mul_le_mul_of_nonneg_left hR (by linarith : (0 : ℝ) ≤ 2 * D)
    nlinarith
  · refine (hasWindows_iff S 1 _).2 (hasWindowsL_one_tiled.2 ⟨[], _, [], ?_, by rw [List.nil_append, List.append_nil]⟩)
    exact tiled_const_iff.2 (hS.trans (brickwork_eq_replicate hσ s))
  · rw [← hε']
    set a := rowA k (L ^ D) ε with haa
    have e : C * k * Real.log (2 * k) * Real.log (2 * ((L ^ D : ℕ) : ℝ) * k / ε) = C * a := by
      rw [haa, rowA]
      ring
    have h1' : Real.log (((L ^ D : ℕ) : ℝ) / ε') ≤ (1 + A) * a := by
      rw [haa, rowA]
      exact h1
    have h2' : 1 ≤ a := by
      rw [haa, rowA]
      exact h2
    have hP0 : 0 ≤ 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε') + 512 := by
      have : 0 ≤ Real.log ((L : ℝ) ^ (2 * D) / ε') := by
        rw [hlog]
        exact add_nonneg hln0 h0
      positivity
    have hceil := (Nat.ceil_lt_add_one hP0).le
    have hlogle : Real.log ((L : ℝ) ^ (2 * D) / ε') ≤ (2 + A) * a := by
      rw [hlog]
      linear_combination h1' + hln + ha
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hx : 0 ≤ (194 * (2 + A) + 1026 + C) * L := mul_nonneg (by linarith) hL0
    have hy : 0 ≤ 156 * (D : ℝ) ^ 2 * a := mul_nonneg hD2 (by linarith)
    rw [e]
    rw [hC'] at hs
    linear_combination hs + 2 * hceil + 194 * hlogle + hx + hy + 1026 * h2'

/-! ## One fixed `k` -/

/-- **`RowDiamFixedK` holds.** -/
theorem rowDiamFixedK : RowDiamFixedK := by
  intro q Δ χ k hq hΔ hk
  obtain ⟨C, hC, H⟩ := rowDiam q Δ χ (pathGap q k) hq hΔ (pathGap_pos hq (by omega))
  refine ⟨C * rowK k, mul_pos hC (by linarith [one_le_rowK hk]), fun n ε G _ B₀ R M S hn hε hε1 hconn hdeg hB hS hR =>
    H k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB (pathGapGe_pathGap q k) hS (le_trans ?_ hR)⟩
  exact fixedK_bound hk hn hε hε1 hC.le (Nat.cast_nonneg _)

/-- **`RowPathCycleFixedK` holds.** -/
theorem rowPathCycleFixedK : RowPathCycleFixedK := by
  intro q χ k hq hk
  obtain ⟨C, hC, H⟩ := rowPathCycle q χ (pathGap q k) hq (pathGap_pos hq (by omega))
  have hK := one_le_rowK hk
  refine ⟨C * rowK k * 2, by positivity, fun n ε G _ B₀ R M S hn hε hε1 hconn hdeg hB hS hR =>
    H k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB (pathGapGe_pathGap q k) hS (le_trans ?_ hR)⟩
  refine (fixedK_bound hk hn hε hε1 hC.le (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc (C * rowK k) 2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsplit : Real.log ((n : ℝ) / ε) = Real.log n + Real.log (1 / ε) := by
    rw [← Real.log_mul hn0.ne' (by positivity), mul_one_div]
  have hle := Real.log_le_self hn0.le
  have h1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  linarith

/-- **`RowTreeFixedK` holds.** -/
theorem rowTreeFixedK : RowTreeFixedK := by
  intro q Δ χ k hq hΔ hk
  obtain ⟨C, hC, H'⟩ := rowTree q Δ χ (pathGap q k) hq hΔ (pathGap_pos hq (by omega))
  refine ⟨C * rowK k, mul_pos hC (by linarith [one_le_rowK hk]),
    fun n H ε G _ r B₀ R M S hn hε hε1 hconn hdeg hr hB hS hR =>
      H' k n H ε G r B₀ R M S hk hn hε hε1 hconn hdeg hr hB (pathGapGe_pathGap q k) hS (le_trans ?_ hR)⟩
  exact fixedK_bound hk hn hε hε1 hC.le (Nat.cast_nonneg _)

/-- **`RowDaryTreeFixedK` holds.** -/
theorem rowDaryTreeFixedK : RowDaryTreeFixedK := by
  intro q b χ k hq hb hbq hk
  obtain ⟨C, hC, H'⟩ := rowDaryTree q b χ (pathGap q k) hq hb hbq (pathGap_pos hq (by omega))
  refine ⟨C * rowK k, mul_pos hC (by linarith [one_le_rowK hk]),
    fun n H ε root par ht B₀ R M S T hn hε hε1 hB hS hR =>
      H' k n H ε root par ht B₀ R M S T hk hn hε hε1 hB (pathGapGe_pathGap q k) hS (le_trans ?_ hR)⟩
  simpa using fixedK_bound (X := 0) hk hn hε hε1 hC.le le_rfl

/-- **`RowExpanderFixedK` holds.** -/
theorem rowExpanderFixedK : RowExpanderFixedK := by
  intro q Δ k h hq hk hh
  obtain ⟨C, hC, H⟩ := rowExpander q Δ (pathGap q k) h hq (pathGap_pos hq (by omega)) hh
  refine ⟨C * rowK k, mul_pos hC (by linarith [one_le_rowK hk]),
    fun n χ ε G _ B₀ R M S hn hε hε1 hconn hdeg hexp hB hS hR =>
      H k n χ ε G B₀ R M S hk hn hε hε1 hconn hdeg hexp hB (pathGapGe_pathGap q k) hS (le_trans ?_ hR)⟩
  simpa using fixedK_bound (X := 0) hk hn hε hε1 hC.le le_rfl

/-- **`RowGridFixedK` holds.** -/
theorem rowGridFixedK : RowGridFixedK := by
  intro q D k hq hD hk
  obtain ⟨C, hC, H⟩ := rowGrid q D (pathGap q k) hq hD (pathGap_pos hq (by omega))
  have hK := one_le_rowK hk
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  refine ⟨C * (1 + rowK k * (D + 1)), by positivity, fun L s M ε σ S hL hε hε1 hσ hS hs =>
    H k L s M ε σ S hk hL hε hε1 (pathGapGe_pathGap q k) hσ hS (le_trans ?_ hs)⟩
  have hn : 2 ≤ L ^ D := GridD.two_le_pow hD hL
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h := (rowA_le hk hn hε hε1).1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hsplit : Real.log (((L ^ D : ℕ) : ℝ) / ε) = D * Real.log L + Real.log (1 / ε) := by
    rw [← Real.log_pow, ← Real.log_mul (pow_ne_zero _ hL0.ne') (by positivity), mul_one_div, Nat.cast_pow]
  have h1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hll : (D : ℝ) * Real.log L ≤ D * L := mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) hD0
  have a : rowK k * Real.log (((L ^ D : ℕ) : ℝ) / ε) ≤ rowK k * (D * L + Real.log (1 / ε)) :=
    mul_le_mul_of_nonneg_left (by rw [hsplit]; linarith) (by linarith)
  have x : 0 ≤ rowK k * L := mul_nonneg (by linarith) hL0.le
  have y : 0 ≤ rowK k * D * Real.log (1 / ε) := mul_nonneg (mul_nonneg (by linarith) hD0) h1
  linear_combination h + a + x + y + h1

end StrongKDesign

end
