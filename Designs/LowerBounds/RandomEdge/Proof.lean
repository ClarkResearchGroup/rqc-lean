import Designs.CutBounds.LightCone
import Designs.CutBounds.ManyCuts
import Designs.CutBounds.OneCut
import Designs.CutBounds.UntouchedSites
import Designs.Graphs.ExpansionStatement
import Designs.KCopies.Step6DefectShrinks.Scaled
import Designs.Model.GraphWeightStatement
import Designs.Model.RandomEdgeErrors
import Designs.Model.RandomEdgeStatement
import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.Criteria.WitnessWeight
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountTools
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.LowerBounds.Geometry

/-!
# Lower bounds on the number of gates for circuits on random edges of a graph: proofs

The statements are in `Results/LowerBounds/Geometry.lean`. Errors are half norms, logarithms natural, `T` is the
number of Haar gates on uniformly random edges of the graph, `q ≥ 2` the local dimension and `k ≥ 2` the design order.

## Main results

* `randomEdgeLower : RandomEdgeLower`.
* `randomEdgeLowerComplete`, `randomEdgeLowerStar`, `randomEdgeLowerPath`: the complete graph, the star and the path.
* `randomEdgeForwardBounds_of_weakErrLe`, `randomEdgeLowerComplete_of_weakErrLe`, `randomEdgeLowerStar_of_weakErrLe`: the
  same bounds if only the error against parallel queries to `U` is small.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k T : ℕ} {ε : ℝ}

/-- A strong `k`-design error bound for random edges implies the weak one. -/
theorem weakErrLe_iidLawW_of_sErrLe (hq : 1 ≤ q) {w : Edge n → ℝ} (h : SErrLe (iidLawW n q w T) k ε) :
    WeakErrLe (iidLawW n q w T) k ε :=
  fun p hp => aFwdLe_iidLawW_of_sErrLe hq h p 0 (by omega)

/-- Bounds 1, 2 and 4 from the weak error. -/
theorem randomEdgeForwardBounds_of_weakErrLe {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q)
    (hk : 2 ≤ k) (hn : 3 ≤ n) (hε : ε ≤ 1 / 4)
    (h : WeakErrLe (iidLawW n q (reW G) T) k ε) : RandomEdgeForwardBounds G T ε := by
  refine ⟨fun S hS hS' => ?_, fun F d hd => ?_, fun r b B hb hne hnu hdis hbd => ?_⟩
  · exact graph_log_lower_of_parErrLe (G := G) hq hn hS hS' (c := reBd G S) rfl hε (h 2 hk)
  · exact Coupon.couponLower (G := G) hq hε (h 1 (by omega)) (d := (d : ℝ)) (Nat.cast_nonneg d) F
      fun v hv => by exact_mod_cast hd v hv
  · rcases Nat.eq_zero_or_pos (reE G) with hE | hE
    · simp [hE]
    · exact manyCuts_lower (G := G) hq (by omega) hE hb hne hnu hdis hbd (parErrLe_mono (h 2 hk) hε)

/-- **Lower bounds for random edges.** -/
theorem randomEdgeLower : RandomEdgeLower := by
  intro n q k T G _ ε hq hk hn hε
  refine ⟨fun h => randomEdgeForwardBounds_of_weakErrLe hq hk hn hε
    (ApproxDesign.weakErrLe_iidLawW_of_isWeakDesign (by omega) (reW_nonneg G) h), fun h => ?_⟩
  replace h := ApproxDesign.sErrLe_iidLawW_of_isStrongDesign (reW_nonneg G) h
  refine ⟨?_, fun hconn D hD => ?_⟩
  · exact randomEdgeForwardBounds_of_weakErrLe hq hk hn hε (weakErrLe_iidLawW_of_sErrLe (by omega) h)
  · exact ConeLower.cone_lower_diam hq (by omega) hconn hD hε
      (aFwdLe_iidLawW_of_sErrLe (by omega) h 1 1 (by omega))

/-! ## The complete graph -/

/-- Random pairs of sites, from the error against parallel queries. -/
theorem randomEdgeLowerComplete_of_weakErrLe (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 3 ≤ n) (hε : ε ≤ 1 / 4)
    (h : WeakErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T) k ε) :
    (n : ℝ) / 48 * Real.log (1 / ε) ≤ T ∧ (n : ℝ) / 16 * (Real.log n - 6) ≤ T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨h1, h2, -⟩ := randomEdgeForwardBounds_of_weakErrLe hq hk hn hε h
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hE : (reE (⊤ : SimpleGraph (Fin n)) : ℝ) = n * (n - 1) / 2 := by
    rw [reE_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      Nat.cast_choose_two]
  have hdeg : ∀ v : Fin n, (Finset.univ.filter fun u => (⊤ : SimpleGraph (Fin n)).Adj v u).card = n - 1 := by
    intro v
    have : (Finset.univ.filter fun u => (⊤ : SimpleGraph (Fin n)).Adj v u) = Finset.univ.erase v := by
      ext u
      simp [eq_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  constructor
  · set v : Fin n := ⟨0, by omega⟩ with hv
    have hc : reBd (⊤ : SimpleGraph (Fin n)) {v} = n - 1 := by
      have : (({v} : Finset (Fin n)) ×ˢ ({v} : Finset (Fin n))ᶜ).filter
          (fun p => (⊤ : SimpleGraph (Fin n)).Adj p.1 p.2) = ({v} : Finset (Fin n)) ×ˢ ({v} : Finset (Fin n))ᶜ := by
        refine Finset.filter_true_of_mem fun p hp => ?_
        rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_compl, Finset.mem_singleton] at hp
        rw [SimpleGraph.top_adj, hp.1]
        exact Ne.symm hp.2
      rw [reBd, this, Finset.card_product, Finset.card_compl, Finset.card_singleton, Fintype.card_fin, one_mul]
    have huniv : ({v} : Finset (Fin n)) ≠ Finset.univ := by
      intro h0
      have := congrArg Finset.card h0
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega
    have := h1 {v} (Finset.singleton_nonempty v) huniv
    rw [hc, hE, Nat.cast_sub hn1, Nat.cast_one] at this
    have he : (n : ℝ) / 48 = 1 / 24 * ((n : ℝ) * (n - 1) / 2 / (n - 1)) := by field_simp; ring
    rw [he]
    exact this
  · have := h2 Finset.univ (n - 1) fun v _ => (hdeg v).le
    rw [hE, Nat.cast_sub hn1, Nat.cast_one, Finset.card_univ, Fintype.card_fin] at this
    have he : (n : ℝ) / 16 = n * (n - 1) / 2 / (8 * (n - 1)) := by field_simp; ring
    rw [he]
    exact this

/-- All pairs of sites. -/
theorem randomEdgeLowerComplete : RandomEdgeLowerComplete := by
  intro n q k T ε hq hk hn hε h
  exact randomEdgeLowerComplete_of_weakErrLe hq hk hn hε
    (ApproxDesign.weakErrLe_iidLawW_of_isWeakDesign (by omega) (reW_nonneg _) h)

/-! ## The star -/

/-- Random edges of the star with centre `z`, from the error against parallel queries. -/
theorem randomEdgeLowerStar_of_weakErrLe (z : Fin n) (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 3 ≤ n) (hε : ε ≤ 1 / 4)
    (h : WeakErrLe (iidLawW n q (reW (starGraph z)) T) k ε) :
    ((n : ℝ) - 1) / 24 * Real.log (1 / ε) ≤ T ∧ ((n : ℝ) - 1) / 8 * (Real.log ((n : ℝ) - 1) - 6) ≤ T := by
  obtain ⟨h1, h2, -⟩ := randomEdgeForwardBounds_of_weakErrLe hq hk hn hε h
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hleaves : (Finset.univ.erase z).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
  have hE : (reE (starGraph z) : ℝ) = (n : ℝ) - 1 := by
    rw [reE_starGraph, Nat.cast_sub hn1, Nat.cast_one]
  have hadj : ∀ v : Fin n, v ≠ z → ∀ u, (starGraph z).Adj v u ↔ u = z := by
    intro v hv u
    rw [starGraph_adj]
    constructor
    · rintro ⟨-, h0 | h0⟩
      · exact absurd h0 hv
      · exact h0
    · rintro rfl
      exact ⟨hv, Or.inr rfl⟩
  constructor
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨v, hvz⟩ := exists_ne z
    have hc : reBd (starGraph z) {v} = 1 := by
      have : (({v} : Finset (Fin n)) ×ˢ ({v} : Finset (Fin n))ᶜ).filter
          (fun p => (starGraph z).Adj p.1 p.2) = {(v, z)} := by
        ext ⟨a, b⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_compl, Finset.mem_singleton,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl, -⟩, hab⟩
          exact ⟨rfl, (hadj _ hvz b).1 hab⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨rfl, hvz.symm⟩, (hadj _ hvz _).2 rfl⟩
      rw [reBd, this, Finset.card_singleton]
    have huniv : ({v} : Finset (Fin n)) ≠ Finset.univ := by
      intro h0
      have := congrArg Finset.card h0
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega
    have := h1 {v} (Finset.singleton_nonempty v) huniv
    rw [hc, hE, Nat.cast_one, div_one] at this
    have he : ((n : ℝ) - 1) / 24 = 1 / 24 * ((n : ℝ) - 1) := by ring
    rw [he]
    exact this
  · have hdeg : ∀ v ∈ Finset.univ.erase z, (Finset.univ.filter fun u => (starGraph z).Adj v u).card ≤ 1 := by
      intro v hv
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      have hv' := (Finset.mem_erase.1 hv).1
      rw [((hadj v hv' a).1 (Finset.mem_filter.1 ha).2), ((hadj v hv' b).1 (Finset.mem_filter.1 hb).2)]
    have := h2 (Finset.univ.erase z) 1 hdeg
    rw [hE, hleaves, Nat.cast_sub hn1, Nat.cast_one, mul_one] at this
    exact this

/-- The star with centre `z`. -/
theorem randomEdgeLowerStar : RandomEdgeLowerStar := by
  intro n q k T z ε hq hk hn hε h
  exact randomEdgeLowerStar_of_weakErrLe z hq hk hn hε
    (ApproxDesign.weakErrLe_iidLawW_of_isWeakDesign (by omega) (reW_nonneg _) h)

/-! ## The path -/

/-- Along a walk in the path graph the site index grows by at most the length. -/
private theorem pathGraph_val_le_add_length {a b : Fin n} (p : (SimpleGraph.pathGraph n).Walk a b) :
    b.val ≤ a.val + p.length := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    rw [SimpleGraph.pathGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- The path. -/
theorem randomEdgeLowerPath : RandomEdgeLowerPath := by
  intro n q k T _ ε hq hk hn hε h
  replace h := ApproxDesign.sErrLe_iidLawW_of_isStrongDesign (reW_nonneg _) h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hconn := SimpleGraph.pathGraph_connected m
  have hdeg : MaxDegLe (SimpleGraph.pathGraph (m + 1)) 2 := by
    intro v
    have hsub : (Finset.univ.filter fun w => (SimpleGraph.pathGraph (m + 1)).Adj v w) ⊆
        (Finset.univ.filter fun w : Fin (m + 1) => v.val + 1 = w.val) ∪
          Finset.univ.filter fun w : Fin (m + 1) => w.val + 1 = v.val := by
      intro w hw
      simpa [SimpleGraph.pathGraph_adj] using hw
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add (b := 1) (d := 1) (Finset.card_le_one.2 fun a ha b hb => Fin.ext ?_)
      (Finset.card_le_one.2 fun a ha b hb => Fin.ext ?_)
    · have h1 := (Finset.mem_filter.1 ha).2
      have h2 := (Finset.mem_filter.1 hb).2
      omega
    · have h1 := (Finset.mem_filter.1 ha).2
      have h2 := (Finset.mem_filter.1 hb).2
      omega
  have hE : (reE (SimpleGraph.pathGraph (m + 1)) : ℝ) = m := by
    have he : (SimpleGraph.pathGraph (m + 1)).edgeFinset =
        Finset.univ.image fun i : Fin m => s(i.castSucc, i.succ) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj, Finset.mem_image]
        constructor
        · rintro (hab | hab)
          · refine ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
            exact Sym2.eq_iff.2 (Or.inl ⟨Fin.ext rfl, Fin.ext hab⟩)
          · refine ⟨⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩
            exact Sym2.eq_iff.2 (Or.inr ⟨Fin.ext rfl, Fin.ext hab⟩)
        · rintro ⟨i, -, hi⟩
          rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
    have hinj : Function.Injective fun i : Fin m => s(i.castSucc, i.succ) := by
      intro i j hij
      rcases Sym2.eq_iff.1 hij with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective _ h1
      · have h1' := congrArg Fin.val h1
        have h2' := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
        omega
    rw [reE_eq_card_edgeFinset, he, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hdist : m ≤ (SimpleGraph.pathGraph (m + 1)).dist 0 (Fin.last m) := by
    obtain ⟨p, hp⟩ := (hconn.preconnected 0 (Fin.last m)).exists_walk_length_eq_dist
    have := pathGraph_val_le_add_length p
    simp only [Fin.val_last, Fin.val_zero] at this
    omega
  have key := ConeLower.cone_lower_dist hq (by omega) hconn hdeg hε
    (aFwdLe_iidLawW_of_sErrLe (by omega) h 1 1 (by omega)) 0 (Fin.last m)
  rw [hE, Nat.cast_ofNat] at key
  have hdist' : (m : ℝ) ≤ ((SimpleGraph.pathGraph (m + 1)).dist 0 (Fin.last m) : ℝ) := by exact_mod_cast hdist
  have hc : (0 : ℝ) ≤ Real.log 2 / 8 * ((m : ℝ) / 2) :=
    mul_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by positivity)
  have hsimp : Real.log 2 / 16 * (((m + 1 : ℕ) : ℝ) - 1) ^ 2 = Real.log 2 / 8 * ((m : ℝ) / 2) * m := by
    push_cast
    ring
  rw [hsimp]
  exact (mul_le_mul_of_nonneg_left hdist' hc).trans key

end StrongKDesign

end
