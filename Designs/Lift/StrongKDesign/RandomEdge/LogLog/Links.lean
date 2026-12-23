import StrongKDesign.RandomEdge.LogLog.Instance
import StrongKDesign.RandomEdge.LogLog.InstanceSingle
import StrongKDesign.RandomEdge.LogLog.ManyCuts
import StrongKDesign.RandomEdge.LogLog.SeedStep

/-!
# Links between the entropy theorem on scales and random circuits

The entropy theorem speaks about the numerical structure `DecayData` only. This file states it as a proposition
`EngineStmt` and connects it, taken as a hypothesis, with the sectors of a random circuit.

## Main results

* `EngineStmt`: the statement of the entropy theorem, for all valid constants `d : DC`.
* `X_of_design`: the hypotheses on `X` in `EngineStmt` hold with `X = 256 T₂` if `T₂` gates have `(2, 0)`-error at most
  `1/4`.
* `cut_facts`: the hypotheses on the minimum cut `c`: `1 ≤ c`, every cut has at least `c` edges, and `c n ≤ 2 E`.
* `mixed_fit`: a sector with both families of copies has error at most `3 δ` on states without global pairs.
* `single_fit`: in a sector with one family of copies the relative entropy is at most `v`.
-/

open Finset Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SetChain ScaleChain

variable {n q k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- **The statement of the entropy theorem.** For all valid constants `d`, the entropy `Y.y N` is at most `v` after
`N ≥ C (X (1 + log (1 + log n)) + (E/c) (1 + log K + log (1/v)))` steps, where `X` bounds `E/c` and `(E/κ) log r_κ` at
every scale `κ ≥ c`, and `K ≥ CK (1 + log n + log (1/v))` is the largest size of the sets that are followed. -/
def EngineStmt : Prop :=
  ∀ d : DC, d.Valid → ∃ CK C : ℝ, 0 < CK ∧ 0 < C ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Y : DecayData d G) (c K : ℕ) (v X : ℝ),
      3 ≤ n → G.Connected → 1 ≤ c → (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) →
      c * n ≤ 2 * G.edgeFinset.card → 0 < v → v ≤ 1 →
      CK * (1 + Real.log n + Real.log (1 / v)) ≤ K → 4 * K ≤ n →
      (∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
        (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) →
      (G.edgeFinset.card : ℝ) / c ≤ X → ∀ N : ℕ,
      C * (X * (1 + Real.log (1 + Real.log n)) +
        (G.edgeFinset.card : ℝ) / c * (1 + Real.log K + Real.log (1 / v))) ≤ N → Y.y N ≤ v

/-! ## The hypotheses on the graph -/

/-- **What the 2-design pays for.** If `T₂` gates have `(2, 0)`-error at most `1/4`, then `E/c` and all `(E/κ) log r_κ`,
`r_κ` the number of classes at scale `κ ≥ c`, are at most `256 T₂`. -/
theorem X_of_design (hq : 2 ≤ q) (hn : 3 ≤ n) (hconn : G.Connected) {c T₂ : ℕ} (hc : IsMinCut G c) (hc1 : 1 ≤ c)
    (h : ParErrLe (iidLawW n q (reW G) T₂) 2 0 (1 / 4)) :
    (G.edgeFinset.card : ℝ) / c ≤ 256 * (T₂ : ℝ) ∧ ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ 256 * (T₂ : ℝ) := by
  have hE := reE_pos (by omega) hconn
  obtain ⟨-, A, hA, hA', hcard⟩ := hc
  have h1 := graph_log_lower_of_parErrLe hq hn hA hA' hcard le_rfl h
  have hl : 1 ≤ Real.log (1 / (1 / 4 : ℝ)) := by
    rw [one_div_one_div]; linarith [ma_log_four.1]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have h0 : 0 ≤ (reE G : ℝ) / c := by positivity
  have h2 : (reE G : ℝ) / c ≤ 24 * T₂ := by nlinarith
  rw [← reE_eq_card_edgeFinset]
  refine ⟨h2.trans (by linarith [Nat.cast_nonneg (α := ℝ) T₂]), fun κ hκ _ => ?_⟩
  have h3 := classes_log_le hq (by omega) hE (hc1.trans hκ) h
  have h4 : (reE G : ℝ) / κ ≤ (reE G : ℝ) / c :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc0 (by exact_mod_cast hκ)
  linarith

/-- The facts on the minimum cut `c` that the entropy theorem uses. -/
theorem cut_facts (hn : 2 ≤ n) (hconn : G.Connected) {c : ℕ} (hc : IsMinCut G c) :
    1 ≤ c ∧ (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) ∧ c * n ≤ 2 * G.edgeFinset.card := by
  have hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card :=
    fun A h h' => card_bd_ge_of_isEdgeConnected hc.1 h h'
  refine ⟨(hc.bounds hconn).1, hcut, ?_⟩
  have h1 : ∀ x : Fin n, c ≤ G.degree x := by
    intro x
    have h2 := hcut {x} (singleton_nonempty x) (fun h => by
      have := congrArg Finset.card h
      simp at this
      omega)
    refine h2.trans ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    · obtain ⟨a, -, b⟩ := mem_bd.1 hp
      rw [mem_singleton] at a
      simpa [a] using b
    · have a := (mem_bd.1 hp).1
      have b := (mem_bd.1 hp').1
      rw [mem_singleton] at a b
      exact Prod.ext (a.trans b.symm) h
  have h3 := sum_le_sum fun x (_ : x ∈ univ) => h1 x
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
  linarith [Nat.mul_comm c n]

/-! ## The two kinds of sectors -/

/-- **Sectors with both families of copies.** After a seed of `T₁` gates, `N` gates give error at most `3 δ` on states
without global pairs. -/
theorem mixed_fit (heng : EngineStmt) (hq : 2 ≤ q) (hk : 2 ≤ k) {r r' : ℕ} (hrk : (r + 1) + (r' + 1) ≤ k) :
    ∃ CK C : ℝ, 0 < CK ∧ 0 < C ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c K T₁ : ℕ) (δ X : ℝ),
      3 ≤ n → G.Connected → 1 ≤ c → (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) →
      c * n ≤ 2 * G.edgeFinset.card → 0 < δ → δ ≤ 1 / 2 →
      CK * (1 + Real.log n + Real.log (1 / midTmin k δ)) ≤ K → 4 * K ≤ n →
      (∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
        (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) →
      (G.edgeFinset.card : ℝ) / c ≤ X →
      ParErrLe (iidLawW n q (reW G) T₁) 1 1 ((1 / 64 : ℝ) ^ mlExp k * δ ^ mlExp k) → ∀ N : ℕ,
      C * (X * (1 + Real.log (1 + Real.log n)) +
        (G.edgeFinset.card : ℝ) / c * (1 + Real.log K + Real.log (1 / midTmin k δ))) ≤ N →
      ∀ (α : Type) [Fintype α] [DecidableEq α],
      ∀ ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α), (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      ∀ M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
        M.PosSemidef → (1 - M).PosSemidef →
        |(M * annChanW (r + 1) (r' + 1) α (reW G) (T₁ + N) ρ).trace.re -
          (M * haarCE (r + 1) (r' + 1) α ρ).trace.re| ≤ 3 * δ := by
  obtain ⟨hκ0, hκ1, hflat⟩ := flat_state q k hq hk
  obtain ⟨d, hd, hY⟩ := decayData_mixed hq hrk hκ0 hκ1
  obtain ⟨CK, C, hCK, hC, h⟩ := heng d hd
  refine ⟨CK + d.a, C, by positivity, hC, ?_⟩
  intro n G _ c K T₁ δ X hn hconn hc hcut hcn hδ hδ2 hK hKn hX hXe hS N hN α _ _ ρ hρ hQ M hM hM1
  have hv := midTmin_pos (k := k) hδ
  have hv1 : midTmin k δ ≤ 1 := (midTmin_le_half hδ hδ2).trans (by norm_num)
  have hs : 1 ≤ 1 + Real.log n + Real.log (1 / midTmin k δ) := by
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h2 : 0 ≤ Real.log (1 / midTmin k δ) := Real.log_nonneg ((one_le_div hv).2 hv1)
    linarith
  have ha0 : (0 : ℝ) ≤ d.a := Nat.cast_nonneg _
  have hK1 : CK * (1 + Real.log n + Real.log (1 / midTmin k δ)) ≤ K := by nlinarith
  have hK2 : d.a ≤ K := by exact_mod_cast (by nlinarith : (d.a : ℝ) ≤ K)
  refine ml_qblk_of_decay (k := k) hq (by omega) hconn hδ
    (fun σ hσ hp => hflat (by omega) hδ (by linarith) hσ hp) hS (fun σ' h1 h2 h3 => ?_) hρ hQ hM hM1
  obtain ⟨Y, hYy⟩ := hY G hconn (by omega) (by omega) α σ' h1 h2 h3
  rw [← hYy]
  exact h G Y c K _ X hn hconn hc hcut hcn hv hv1 hK1 hKn hX hXe N hN

/-- **Sectors with one family of copies.** `N` gates bring the relative entropy to the global Haar twirl below `v`. -/
theorem single_fit (heng : EngineStmt) (hq : 2 ≤ q) {p p' : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) :
    ∃ CK C : ℝ, 0 < CK ∧ 0 < C ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c K : ℕ) (v X : ℝ),
      3 ≤ n → G.Connected → 1 ≤ c → (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) →
      c * n ≤ 2 * G.edgeFinset.card → 0 < v → v ≤ 1 →
      CK * (1 + Real.log n + Real.log (1 / v)) ≤ K → 4 * K ≤ n →
      (∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
        (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) →
      (G.edgeFinset.card : ℝ) / c ≤ X → ∀ N : ℕ,
      C * (X * (1 + Real.log (1 + Real.log n)) +
        (G.edgeFinset.card : ℝ) / c * (1 + Real.log K + Real.log (1 / v))) ≤ N →
      SecLeW n q (reW G) p p' N v := by
  obtain ⟨d, hd, hY⟩ := decayData_single (k := k) hq hs hpk
  obtain ⟨CK, C, hCK, hC, h⟩ := heng d hd
  refine ⟨CK + d.a, C, by positivity, hC, ?_⟩
  intro n G _ c K v X hn hconn hc hcut hcn hv hv1 hK hKn hX hXe N hN α _ _ ρ hρ hpd
  have hs : 1 ≤ 1 + Real.log n + Real.log (1 / v) := by
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h2 : 0 ≤ Real.log (1 / v) := Real.log_nonneg ((one_le_div hv).2 hv1)
    linarith
  have ha0 : (0 : ℝ) ≤ d.a := Nat.cast_nonneg _
  have hK1 : CK * (1 + Real.log n + Real.log (1 / v)) ≤ K := by nlinarith
  have hK2 : d.a ≤ K := by exact_mod_cast (by nlinarith : (d.a : ℝ) ≤ K)
  obtain ⟨Y, hYy⟩ := hY G hconn (by omega) (by omega) α ρ hpd hρ.2
  rw [haarCE_annChanW _ _ α _ (sum_reW (G := G) (reE_pos (by omega) hconn)), ← hYy]
  exact h G Y c K _ X hn hconn hc hcut hcn hv hv1 hK1 hKn hX hXe N hN

end StrongKDesign

end
