import Architectures.TwoDesignStatement
import Architectures.Grid.GridDProof
import Architectures.Hypercube.HypercubeWall
import Architectures.Matchings.Complete.RandomMatchings
import Architectures.RandomEdges.Depth
import StrongDesign.Brickwork.GridDAdj
import StrongDesign.Brickwork.GridDBrick
import StrongDesign.Core.BlockProof
import StrongDesign.Core.CutBoundary
import StrongDesign.ProofStrong
import StrongDesign.StrongAssembly
import StrongDesign.WallBasic
import StrongDesign.DepthStatement
import StrongDesign.Theorem3bRun
import StrongKDesign.RandomEdge.Annealed.Chan
import StrongKDesign.RandomEdge.MatchedLog.SeedLower

/-!
# Strong 2-designs, architecture by architecture: proofs

Proofs of the propositions of `Architectures/TwoDesignStatement.lean`, as corollaries of the criteria for independent
random blocks and of the annealed voter bound.

## Main results

* `StrongDesign.mean_concat_edgeBlock`, `StrongDesign.annAdvantage_eq_concat`: `T` independent random edges, as a sum
  over schedules and as `T` independent random blocks.
* `twoDesignExpansion`, `twoDesignAllToAll`, `twoDesignStar`, `twoDesignTypical`, `twoDesignTypicalAllToAll`,
  `twoDesignExpanderSweeps`, `twoDesignBrickworkWindows`, `twoDesignBrickwork`, `twoDesignBrickworkLine`,
  `twoDesignHypercube`, `twoDesignMatchings`, `twoDesignWeak`, `twoDesignWeakTree`.
* `twoDesignConnected`, `twoDesignPath`, `twoDesignGridRandom`, `twoDesignGridRandomSites`: from the edge boundaries.
* `twoDesignDiam`, `twoDesignDiamSweeps`: maximum degree at most `q²`, in terms of the diameter.
-/

open Finset Real

noncomputable section

namespace StrongDesign

open RandomSchedule StrongKDesign Boundary

variable {n q : ℕ}

namespace TwoDesign

/-! ## Random edges with a boundary profile -/

open Classical in
/-- One sample of `T ≥ (34/c) log (8n/(εδ))` random edges, for a boundary
profile `φ ≥ c` with `c ∑ 1/φ ≤ 2 (1 + log n)`. -/
theorem typical_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (φ : ℕ → ℝ) {c ε δ : ℝ} (hc : 0 < c) (hφ : ∀ s, 1 ≤ s → s + 1 ≤ n → c ≤ φ s)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A)
    (hS : c * ∑ s ∈ Ico 1 n, (φ s)⁻¹ ≤ 2 * (1 + log n)) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (T : ℕ)
    (hT : 34 / c * log (8 * n / (ε * δ)) ≤ T) :
    (∑ S : Fin T → Edge n, schedWeight w S * if IsStrongTwoDesign q (List.ofFn S) ε then 0 else 1) ≤ δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hch : (edgeBlock w h0 h1).Charges (fun k => φ k / c) c := by
    intro A hA
    obtain ⟨a1, a2⟩ := not_absorbed_card hA
    have hp := hc.trans_le (hφ _ a1 a2)
    have hle : c / φ A.card ≤ 1 := (div_le_one hp).2 (hφ _ a1 a2)
    have hone : ∀ e : Edge n, min 1 (minCharge (fun k => φ k / c) [e] A) =
        if IsConflict A e then c / φ A.card else 0 := by
      intro e
      simp only [minCharge, min_self, add_zero, one_div_div]
      split_ifs
      · exact min_eq_right hle
      · simp
    have hm : c ≤ ∑ e, w e * min 1 (minCharge (fun k => φ k / c) [e] A) := by
      simp_rw [hone, mul_ite, mul_zero]
      rw [← sum_filter, ← sum_mul]
      calc c = φ A.card * (c / φ A.card) := by field_simp
        _ ≤ cutW w A * (c / φ A.card) := mul_le_mul_of_nonneg_right (hcut A hA) (by positivity)
    exact ⟨hm, hm⟩
  have hcount : T ≤ countBlocks (RandomSchedule.Charges (fun k => φ k / c) c)
      (List.replicate T (edgeBlock w h0 h1)) := by
    classical
    unfold countBlocks
    rw [List.countP_replicate, ite_eq_left (by simpa using hch)]
  have hsum : ∑ k ∈ Ico 1 n, 1 / (φ k / c) = c * ∑ s ∈ Ico 1 n, (φ s)⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [one_div_div, div_eq_mul_inv]
  have hcond : 8 * ∑ k ∈ Ico 1 n, 1 / (φ k / c) + 18 * log (8 * n / (ε * δ)) ≤ c * T := by
    have h34 : 34 * log (8 * n / (ε * δ)) ≤ c * T := by
      have := mul_le_mul_of_nonneg_left hT hc.le
      have e : c * (34 / c * log (8 * n / (ε * δ))) = 34 * log (8 * n / (ε * δ)) := by field_simp
      linarith only [this, e]
    have hbig : log 8 + log n ≤ log (8 * n / (ε * δ)) := by
      rw [← log_mul (by norm_num) hn0.ne']
      refine log_le_log (by positivity) ?_
      rw [le_div_iff₀ (mul_pos hε hδ)]
      exact mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_right hε.le hδ1).trans hε1)
    have h8 : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
      norm_num
    have l2 := log_two_gt_d9
    norm_num at l2
    rw [hsum]
    linarith only [hS, h34, hbig, h8, l2]
  have h := blockCriterionTypical n q hq hn (fun k => φ k / c) c ε δ _ T
    (fun k a b => (one_le_div hc).2 (hφ k a (by omega))) hc.le hε hε1 hδ hδ1 hcount hcond
  rw [mean_concat_edgeBlock] at h
  exact h

/-! ## The profile of an expander -/

theorem expansion_data (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {h : ℝ} (hh : 0 < h)
    (hexp : EdgeExpansionGe G h) :
    0 < reE G ∧ 0 < h / reE G ∧
      (∀ s, 1 ≤ s → s + 1 ≤ n → h / reE G ≤ h * (min s (n - s) : ℕ) / reE G) ∧
      (∀ A : Finset (Fin n), ¬ Absorbed A → h * (min A.card (n - A.card) : ℕ) / reE G ≤ cutW (reW G) A) ∧
      h / reE G * ∑ s ∈ Ico 1 n, (h * (min s (n - s) : ℕ) / reE G)⁻¹ ≤ 2 * (1 + log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE := reE_pos hn (me_connected hn hh hexp)
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  refine ⟨hE, div_pos hh hEr, fun s a b => ?_, fun A hA => ?_, ?_⟩
  · have : (1 : ℝ) ≤ (min s (n - s) : ℕ) := by exact_mod_cast (by omega : 1 ≤ min s (n - s))
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hh.le this) hEr.le
  · obtain ⟨a1, a2⟩ := not_absorbed_card hA
    rw [cutW_reW]
    refine div_le_div_of_nonneg_right ?_ hEr.le
    by_cases h2 : 2 * A.card ≤ n
    · rw [min_eq_left (by omega)]
      exact hexp A (by omega) h2
    · have hc : Aᶜ.card = n - A.card := by rw [card_compl, Fintype.card_fin]
      have := hexp Aᶜ (by omega) (by omega)
      rw [card_boundary_compl, hc] at this
      rw [min_eq_right (by omega)]
      exact this
  · have e : h / reE G * ∑ s ∈ Ico 1 n, (h * (min s (n - s) : ℕ) / reE G)⁻¹ =
        ∑ s ∈ Ico 1 n, (((min s (n - s) : ℕ) : ℝ))⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [inv_div]
      field_simp
    rw [e]
    refine (sum_inv_min_le hn).trans ?_
    have : log ((n : ℝ) / 2) ≤ log n := log_le_log (by linarith only [hn']) (by linarith only [hn'])
    linarith only [this]

/-! ## The profile of the complete graph -/

theorem cutW_unifW (hn : 2 ≤ n) (A : Finset (Fin n)) :
    cutW (unifW n) A = 2 * (A.card : ℝ) * ((n : ℝ) - A.card) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : (reE (⊤ : SimpleGraph (Fin n)) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [reE_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      Nat.cast_choose_two]
  have hb : (((A ×ˢ Aᶜ).filter fun x => (⊤ : SimpleGraph (Fin n)).Adj x.1 x.2).card : ℝ) =
      (A.card : ℝ) * ((n : ℝ) - A.card) := by
    have h : ((A ×ˢ Aᶜ).filter fun x => (⊤ : SimpleGraph (Fin n)).Adj x.1 x.2) = A ×ˢ Aᶜ := by
      refine filter_true_of_mem fun x hx => ?_
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      exact fun e => mem_compl.1 h2 (e ▸ h1)
    have hle : A.card ≤ n := by simpa using card_le_univ A
    rw [h, card_product, card_compl, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hle]
  rw [← me_reW_top hn, cutW_reW, hb, hE]
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith only [hn']
  field_simp

theorem complete_data (hn : 2 ≤ n) :
    (0 : ℝ) < 2 / n ∧
      (∀ s : ℕ, 1 ≤ s → s + 1 ≤ n → (2 : ℝ) / n ≤ 2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1))) ∧
      (∀ A : Finset (Fin n), ¬ Absorbed A →
        2 * (A.card : ℝ) * ((n : ℝ) - A.card) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ cutW (unifW n) A) ∧
      (2 : ℝ) / n * ∑ s ∈ Ico 1 n, (2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1)))⁻¹ ≤ 2 * log (2 * n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  refine ⟨div_pos two_pos hn0, fun s a b => ?_, fun A _ => (cutW_unifW hn A).ge, ?_⟩
  · have a' : (1 : ℝ) ≤ s := by exact_mod_cast a
    have b' : (s : ℝ) + 1 ≤ n := by exact_mod_cast b
    rw [div_le_div_iff₀ hn0 (mul_pos hn0 hn1)]
    have := mul_nonneg (sub_nonneg.2 a') (sub_nonneg.2 (le_sub_iff_add_le.2 b'))
    nlinarith only [mul_nonneg hn0.le this]
  · have hsum : ∑ s ∈ Ico 1 n, ((s : ℝ))⁻¹ ≤ log (2 * n) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 := (eulerMascheroniSeq_lt_eulerMascheroniConstant m).trans eulerMascheroniConstant_lt_two_thirds
      unfold eulerMascheroniSeq at h1
      rw [harmonic_eq_sum_Icc] at h1
      push_cast at h1
      have e : Ico 1 (m + 1) = Icc 1 m := by
        ext s
        rw [mem_Ico, mem_Icc]
        omega
      have l2 := log_two_gt_d9
      norm_num at l2
      rw [e, log_mul two_ne_zero hn0.ne']
      push_cast
      linarith only [h1, l2]
    have hrefl : ∑ s ∈ Ico 1 n, ((n : ℝ) - s)⁻¹ = ∑ s ∈ Ico 1 n, ((s : ℝ))⁻¹ := by
      refine sum_nbij' (fun s => n - s) (fun s => n - s) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
        (fun s hs => ?_) (fun s hs => ?_)
      · rw [mem_Ico] at hs ⊢
        omega
      · rw [mem_Ico] at hs ⊢
        omega
      · rw [mem_Ico] at hs
        omega
      · rw [mem_Ico] at hs
        omega
      · rw [mem_Ico] at hs
        rw [Nat.cast_sub hs.2.le]
    have hterm : (2 : ℝ) / n * ∑ s ∈ Ico 1 n, (2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1)))⁻¹ ≤
        ∑ s ∈ Ico 1 n, (((s : ℝ))⁻¹ + ((n : ℝ) - s)⁻¹) := by
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      rw [mem_Ico] at hs
      have s0 : (0 : ℝ) < s := by exact_mod_cast hs.1
      have s1 : (0 : ℝ) < (n : ℝ) - s := sub_pos.2 (by exact_mod_cast hs.2)
      have e1 : (2 : ℝ) / n * (2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1)))⁻¹ =
          ((n : ℝ) - 1) / (s * ((n : ℝ) - s)) := by
        rw [inv_div]
        field_simp
      have e2 : ((s : ℝ))⁻¹ + ((n : ℝ) - s)⁻¹ = n / (s * ((n : ℝ) - s)) := by
        rw [inv_add_inv s0.ne' s1.ne']
        congr 1
        ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by linarith only) (mul_pos s0 s1).le
    rw [sum_add_distrib, hrefl] at hterm
    linarith only [hterm, hsum]

/-! ## Fixed schedules with windows -/

theorem mean_concat_fixed (Ls : List (List (Edge n))) (f : List (Edge n) → ℝ) :
    (concat (Ls.map RandomSchedule.fixed)).mean f = f Ls.flatten := by
  induction Ls generalizing f with
  | nil => exact mean_concat_nil f
  | cons L Ls ih =>
    change ((RandomSchedule.fixed L).append (concat (Ls.map RandomSchedule.fixed))).mean f = _
    rw [mean_append, mean_fixed, ih, List.flatten_cons]

theorem advantage_concat_fixed [NeZero q] {M : ℕ} (S : Fin M → Edge n) (Ls : List (List (Edge n)))
    (h : List.ofFn S = Ls.flatten) (Q₁ Q₂ : Query) {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (concat (Ls.map RandomSchedule.fixed)).advantage Q₁ Q₂ x = StrongDesign.advantage S Q₁ Q₂ x := by
  unfold RandomSchedule.advantage StrongDesign.advantage
  rw [mean_concat_fixed, ← h]
  congr 2
  exact apply_get_ofFn S fun M R => ∫ g, accept Q₁ Q₂ x (circuit R g) ∂ gateMeasure q M

theorem le_countBlocks_windows {P : RandomSchedule n → Prop} : ∀ (R : ℕ) (Bw G : Fin R → List (Edge n)),
    (∀ k, P (RandomSchedule.fixed (Bw k))) →
    R ≤ countBlocks P ((List.ofFn fun k => [Bw k, G k]).flatten.map RandomSchedule.fixed)
  | 0, _, _, _ => Nat.zero_le _
  | R + 1, Bw, G, h => by
    classical
    have ih := le_countBlocks_windows R (fun k => Bw k.succ) (fun k => G k.succ) fun k => h k.succ
    unfold countBlocks at ih ⊢
    simp only [List.ofFn_succ, List.flatten_cons, List.map_append, List.countP_append, List.map_cons, List.map_nil,
      List.countP_cons, List.countP_nil, h 0, decide_true, ite_true]
    omega

/-- `wallBlocks` for one fixed schedule with `R` windows that each meet `f (min |A| (n − |A|))` conflicts. -/
theorem advantage_le_of_windows [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {M R : ℕ} (S : Fin M → Edge n)
    (f : ℕ → ℝ) (hf : AdmissibleF n f) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : HasWindows S R fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
      f (min A.card (n - A.card)) ≤ wallCost B A)
    (hR : 16 * sigmaF n f + 18 * log (2 * n / ε) ≤ log 2 * R) (Q₁ Q₂ : Query) {α : Type} [Fintype α]
    [DecidableEq α] (x : Experiment n q α) : StrongDesign.advantage S Q₁ Q₂ x ≤ ε := by
  obtain ⟨W, Bw, hP, hS⟩ := hW
  have hflat : List.ofFn S = (W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).flatten := by
    rw [hS, List.flatten_cons, List.flatten_flatten, List.map_ofFn]
    congr 2
    exact congrArg List.ofFn (funext fun k => by simp)
  rw [← advantage_concat_fixed S _ hflat]
  refine wallBlocks n q hq hn f ε _ R hf hε hε1 ?_ hR Q₁ Q₂ α x
  have hc := le_countBlocks_windows (P := fun B => ∀ ω : B.Ω, B.prob ω ≠ 0 → ∀ A : Finset (Fin n), ¬ Absorbed A →
    f (min A.card (n - A.card)) ≤ wallCost (B.sched ω) A) R Bw (fun k => W k.succ) fun k _ _ => hP k
  refine hc.trans ?_
  classical
  unfold countBlocks
  rw [List.map_cons, List.countP_cons]
  exact Nat.le_add_right _ _

/-! ## Matching layers -/

/-- A layer of disjoint gates with `cnt S D` conflicts has charge at least `cnt S D / K` for the profile
`g k = min k (n − k)`, when `K` bounds the sizes that the voter can reach. -/
theorem cnt_div_le_minCharge (S : List (Edge n)) (hS : S.Pairwise GDisj) (K : ℕ) (D : Finset (Fin n))
    (hK : min D.card (n - D.card) + cnt D S ≤ K + 1) :
    (cnt D S : ℝ) / K ≤ minCharge (fun k => ((min k (n - k) : ℕ) : ℝ)) S D := by
  induction S generalizing D with
  | nil => simp [cnt, minCharge]
  | cons e S ih =>
    rw [List.pairwise_cons] at hS
    obtain ⟨s1, s2⟩ := cnt_step hS.1 D
    by_cases hc : IsConflict D e
    · rw [cnt_cons_pos S hc] at hK ⊢
      have hne : e.1.1 ≠ e.1.2 := e.2
      have hcards : (insert e.1.1 (insert e.1.2 D)).card = D.card + 1 ∧
          ((D.erase e.1.1).erase e.1.2).card + 1 = D.card := by
        rcases hc with ⟨a, b⟩ | ⟨a, b⟩
        · have b' : e.1.2 ∉ D.erase e.1.1 := fun h => b (mem_of_mem_erase h)
          rw [erase_eq_of_notMem b', insert_eq_of_mem (mem_insert_of_mem a), card_insert_of_notMem b]
          exact ⟨rfl, card_erase_add_one a⟩
        · have a' : e.1.1 ∉ insert e.1.2 D := by
            rw [mem_insert]
            push Not
            exact ⟨hne, a⟩
          rw [erase_eq_of_notMem a, card_insert_of_notMem a', insert_eq_of_mem b]
          exact ⟨rfl, card_erase_add_one b⟩
      have hpos : 1 ≤ min D.card (n - D.card) := by
        have hlt : D.card < n := by
          have h2 := card_le_univ (insert e.1.1 (insert e.1.2 D))
          rw [Fintype.card_fin, hcards.1] at h2
          omega
        omega
      have h1 := ih hS.2 (insert e.1.1 (insert e.1.2 D)) (by rw [s1, hcards.1]; omega)
      have h2 := ih hS.2 ((D.erase e.1.1).erase e.1.2) (by rw [s2]; omega)
      rw [s1] at h1
      rw [s2] at h2
      have h3 : (1 : ℝ) / K ≤ 1 / ((min D.card (n - D.card) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast hpos)
          (by exact_mod_cast (by omega : min D.card (n - D.card) ≤ K))
      simp only [minCharge, ite_eq_left hc]
      rw [Nat.cast_add, Nat.cast_one, add_div, add_comm]
      exact add_le_add h3 (le_min h1 h2)
    · rw [cnt_cons_neg S hc] at hK ⊢
      simp only [minCharge, ite_eq_right hc]
      exact ih hS.2 D hK

theorem matchingBlock_charges (hn : 2 ≤ n) :
    (matchingBlock n).Charges (fun k => ((min k (n - k) : ℕ) : ℝ)) (1 / 4) := by
  intro A hA
  obtain ⟨a1, a2⟩ := not_absorbed_card hA
  obtain ⟨s, hs⟩ : ∃ s, s = min A.card (n - A.card) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hcnt : ∀ perm : Equiv.Perm (Fin n), cnt A (matchLayer perm) ≤ s := by
    intro perm
    have h1 := cnt_matchLayer_le perm A
    have h2 := cnt_matchLayer_le perm Aᶜ
    have e : cnt Aᶜ (matchLayer perm) = cnt A (matchLayer perm) := by
      unfold cnt
      refine List.countP_congr fun g _ => ?_
      by_cases x : g.1.1 ∈ A <;> by_cases y : g.1.2 ∈ A <;> simp [x, y]
    rw [e, card_compl, Fintype.card_fin] at h2
    omega
  have hmean : (1 : ℝ) / 4 ≤ ∑ perm : Equiv.Perm (Fin n),
      1 / (n.factorial : ℝ) * ((cnt A (matchLayer perm) : ℝ) / (2 * s)) := by
    have h := sum_wallCost_matchLayer_ge A hn
    simp only [wallCost_matchLayer] at h
    have hprod : n * s ≤ 2 * (A.card * (n - A.card)) := by
      rcases le_total A.card (n - A.card) with hle | hle
      · rw [min_eq_left hle] at hs
        rw [hs]
        calc n * A.card ≤ 2 * (n - A.card) * A.card := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (A.card * (n - A.card)) := by ring
      · rw [min_eq_right hle] at hs
        rw [hs]
        calc n * (n - A.card) ≤ 2 * A.card * (n - A.card) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (A.card * (n - A.card)) := by ring
    have h2 : s * n.factorial ≤ 2 * ∑ perm : Equiv.Perm (Fin n), cnt A (matchLayer perm) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n by omega)
      calc n * (s * n.factorial) = (n * s) * n.factorial := by ring
        _ ≤ 2 * (A.card * (n - A.card)) * n.factorial := Nat.mul_le_mul_right _ hprod
        _ = 2 * (A.card * (n - A.card) * n.factorial) := by ring
        _ ≤ 2 * (n * ∑ perm : Equiv.Perm (Fin n), cnt A (matchLayer perm)) := Nat.mul_le_mul_left _ h
        _ = n * (2 * ∑ perm : Equiv.Perm (Fin n), cnt A (matchLayer perm)) := by ring
    have h3 : (s : ℝ) * n.factorial ≤ 2 * ∑ perm : Equiv.Perm (Fin n), (cnt A (matchLayer perm) : ℝ) := by
      exact_mod_cast h2
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [← mul_sum, ← sum_div]
    rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    linarith only [h3]
  have key : ∀ S : List (Edge n), S.Pairwise GDisj → cnt A S ≤ s →
      (cnt A S : ℝ) / (2 * s) ≤ min 1 (minCharge (fun k => ((min k (n - k) : ℕ) : ℝ)) S A) := by
    intro S hS hc
    refine le_min ?_ ?_
    · have : (cnt A S : ℝ) ≤ s := by exact_mod_cast hc
      rw [div_le_one (by positivity)]
      linarith only [this, hsR]
    · have := cnt_div_le_minCharge S hS (2 * s) A (by omega)
      push_cast at this ⊢
      exact this
  constructor
  · refine hmean.trans (sum_le_sum fun perm _ => ?_)
    exact mul_le_mul_of_nonneg_left (key _ (matchLayer_pairwise perm) (hcnt perm)) (by positivity)
  · refine hmean.trans (sum_le_sum fun perm _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := key _ (matchLayer_reverse_pairwise perm) (by rw [cnt_reverse]; exact hcnt perm)
    rw [cnt_reverse] at h
    exact h

/-! ## Random edges and edge boundaries -/

/-- `randomEdgeBoundary` for uniformly random edges of a graph in which at least `b k ≥ 1` edges leave every set of
`k` sites. -/
theorem boundary_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : ℕ → ℝ) (hb : ∀ k, 1 ≤ k → k < n → 1 ≤ b k)
    (hbd : ∀ A : Finset (Fin n), ¬ Absorbed A → b A.card ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hT : 8 * (reE G : ℝ) * ∑ k ∈ Ico 1 n, 1 / b k + 18 * (reE G : ℝ) * log (2 * n / ε) ≤ T)
    (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    annAdvantage (q := q) (reW G) T Q₁ Q₂ x ≤ ε := by
  have hE : 0 < reE G := by
    have y : Fin n := ⟨0, by omega⟩
    have hy := not_absorbed_singleton hn y
    obtain ⟨a1, a2⟩ := not_absorbed_card hy
    have h1 := (hb _ a1 (by omega)).trans (hbd {y} hy)
    have h2 : 0 < ((({y} : Finset (Fin n)) ×ˢ ({y} : Finset (Fin n))ᶜ).filter fun x => G.Adj x.1 x.2).card := by
      exact_mod_cast lt_of_lt_of_le one_pos h1
    obtain ⟨p, hp⟩ := card_pos.1 h2
    have hadj := (mem_filter.1 hp).2
    unfold reE
    refine card_pos.2 ?_
    rcases lt_or_gt_of_ne hadj.ne with h | h
    · exact ⟨⟨(p.1, p.2), hadj.ne⟩, mem_filter.2 ⟨mem_univ _, h, hadj⟩⟩
    · exact ⟨⟨(p.2, p.1), hadj.ne'⟩, mem_filter.2 ⟨mem_univ _, h, hadj.symm⟩⟩
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  rw [annAdvantage_eq_concat _ (reW_nonneg G) (sum_reW hE)]
  refine randomEdgeBoundary n q hq hn (reW G) (reW_nonneg G) (sum_reW hE) (fun k => b k / reE G) (1 / reE G) ε T
    (div_pos one_pos hEr) (fun k a c => div_le_div_of_nonneg_right (hb k a c) hEr.le) (fun A hA => ?_) hε hε1 ?_
    Q₁ Q₂ α x
  · rw [cutW_reW]
    exact div_le_div_of_nonneg_right (hbd A hA) hEr.le
  · have e : ∑ k ∈ Ico 1 n, 1 / (b k / reE G) = (reE G : ℝ) * ∑ k ∈ Ico 1 n, 1 / b k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [one_div_div, mul_one_div]
    rw [e, div_div_eq_mul_div, div_one, ← mul_assoc]
    exact hT

/-- The `D`-dimensional grid on `L^D` sites has at most `D L^D` edges. -/
theorem reE_grid_le {L D : ℕ} (G : SimpleGraph (Fin (L ^ D))) [DecidableRel G.Adj]
    (hG : ∀ x y, G.Adj x y ↔ gridDAdj L D x y) : reE G ≤ D * L ^ D := by
  classical
  have key : ∀ e ∈ reEdges G, ∃ i : Fin D, e.1.2.1 = e.1.1.1 + L ^ i.1 := by
    intro e he
    obtain ⟨-, hlt, hadj⟩ := mem_filter.1 he
    obtain ⟨i, hi, hstep⟩ := (GridD.gridDAdj_iff _ _).1 ((hG _ _).1 hadj)
    refine ⟨i, ?_⟩
    set f := finFunctionFinEquiv.symm e.1.1 with hf
    set g := finFunctionFinEquiv.symm e.1.2 with hg
    have hx : (finFunctionFinEquiv f : Fin (L ^ D)) = e.1.1 := finFunctionFinEquiv.apply_symm_apply _
    have hy : (finFunctionFinEquiv g : Fin (L ^ D)) = e.1.2 := finFunctionFinEquiv.apply_symm_apply _
    have up : ∀ u v : Fin D → Fin L, (∀ j, j ≠ i → u j = v j) → (u i).1 + 1 = (v i).1 →
        (finFunctionFinEquiv v : Fin (L ^ D)).1 = (finFunctionFinEquiv u : Fin (L ^ D)).1 + L ^ i.1 := by
      intro u v huv h
      rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
      have : ∀ j : Fin D, (v j : ℕ) * L ^ j.1 = (u j : ℕ) * L ^ j.1 + if j = i then L ^ i.1 else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          rw [ite_eq_left rfl, ← h]
          ring
        · rw [ite_eq_right hj, huv j hj, add_zero]
      rw [sum_congr rfl fun j _ => this j, sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
    rcases hstep with h | h
    · have := up f g hi h
      rwa [hx, hy] at this
    · have := up g f (fun j hj => (hi j hj).symm) h
      rw [hx, hy] at this
      have : e.1.1.1 < e.1.2.1 := hlt
      omega
  have hcard : (reEdges G).card ≤ (univ : Finset (Fin D × Fin (L ^ D))).card := by
    rcases Nat.eq_zero_or_pos D with hD | hD
    · have : reEdges G = ∅ := by
        refine eq_empty_of_forall_notMem fun e he => ?_
        obtain ⟨-, -, hadj⟩ := mem_filter.1 he
        obtain ⟨i, -⟩ := (hG _ _).1 hadj
        have := i.2
        omega
      simp [this]
    · have i0 : Fin D := ⟨0, hD⟩
      have : Nonempty (Fin D) := ⟨i0⟩
      choose! axis haxis using key
      refine card_le_card_of_injOn (fun e => (axis e, e.1.1))
        (fun _ _ => mem_univ _) fun a ha b hb hab => ?_
      rw [mem_coe] at ha hb
      simp only [Prod.mk.injEq] at hab
      have h2 : a.1.2 = b.1.2 := Fin.ext (by rw [haxis a ha, haxis b hb, hab.1, hab.2])
      exact Subtype.ext (Prod.ext hab.2 h2)
  simpa [reE] using hcard

/-- `∑_{s ≤ N} 1/max(a, s)` is at most `N/a` for `N ≤ a` and at most `1 + log (N/a)` above. -/
theorem sum_inv_max_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ((N : ℝ) ≤ a → ∑ s ∈ Icc 1 N, (max a (s : ℝ))⁻¹ ≤ N / a) ∧
      (a ≤ N → ∑ s ∈ Icc 1 N, (max a (s : ℝ))⁻¹ ≤ 1 + log (N / a)) := by
  induction N with
  | zero => exact ⟨fun _ => by simp, fun h => absurd h (by simpa using ha)⟩
  | succ N ih =>
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith only [hN]
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    constructor
    · intro h
      rw [max_eq_left h, add_div, ← one_div a]
      linarith only [ih.1 (by linarith only [h])]
    · intro h
      rw [max_eq_right h]
      have hy : 0 < ((N : ℝ) + 1) / a := div_pos hN1 ha
      rcases le_total a (N : ℝ) with h' | h'
      · have hN0 : (0 : ℝ) < N := ha.trans_le h'
        have h1 := one_sub_inv_le_log_of_pos (div_pos hN1 hN0)
        have e : log (((N : ℝ) + 1) / a) = log (((N : ℝ) + 1) / N) + log (N / a) := by
          rw [← log_mul (by positivity) (by positivity)]
          congr 1
          field_simp
        have e2 : 1 - (((N : ℝ) + 1) / N)⁻¹ = ((N : ℝ) + 1)⁻¹ := by
          field_simp
          ring
        rw [e2] at h1
        rw [e]
        linarith only [ih.2 h', h1]
      · have h1 := one_sub_inv_le_log_of_pos hy
        rw [inv_div] at h1
        have h2 : (N : ℝ) / a + ((N : ℝ) + 1)⁻¹ + a / (N + 1) ≤ 2 := by
          have e : 2 - ((N : ℝ) / a + ((N : ℝ) + 1)⁻¹ + a / (N + 1)) = (a - N) * (N + 1 - a) / (a * (N + 1)) := by
            field_simp
            ring
          have : 0 ≤ (a - N) * (N + 1 - a) / (a * (N + 1)) :=
            div_nonneg (mul_nonneg (by linarith only [h']) (by linarith only [h])) (by positivity)
          linarith only [e, this]
        linarith only [ih.1 h', h1, h2]

/-- Every cut of an `m`-edge-connected graph has weight at least `m/E`. -/
theorem edgeConnected_cutW (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    (hconn : G.IsEdgeConnected m) : 0 < reE G ∧ ∀ A : Finset (Fin n), ¬ Absorbed A →
      (m : ℝ) / reE G ≤ cutW (reW G) A := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hG := hconn.connected (by omega : m ≠ 0)
  obtain ⟨-, -, -, hcut⟩ := isCutBoundE_reW hn hG hconn
  refine ⟨reE_pos hn hG, fun A hA => ?_⟩
  refine (hcut A (nonempty_iff_ne_empty.2 fun h => hA (Or.inl h)) fun h => hA (Or.inr h)).trans (le_of_eq ?_)
  unfold cutW
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases a : e.1.1 ∈ A <;> by_cases b : e.1.2 ∈ A <;> simp [IsConflict, a, b]

/-- `(34 E/h) log (2n/ε)` random edges of a graph with edge expansion at least `h`. -/
theorem expansion_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {h : ℝ}
    (hh : 0 < h) (hexp : EdgeExpansionGe G h) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hT : 34 * ((reE G : ℝ) / h) * log (2 * n / ε) ≤ T) (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : annAdvantage (q := q) (reW G) T Q₁ Q₂ x ≤ ε := by
  have hE := reE_pos hn (me_connected hn hh hexp)
  refine annAdvantage_le_of_cutW_min hq hn (reW G) (reW_nonneg G) (sum_reW hE)
    (div_pos hh (by exact_mod_cast hE)) (me_cutW_min hexp) hε hε1 T ?_ Q₁ Q₂ x
  rwa [div_div_eq_mul_div, mul_div_assoc]

/-- `8 (n − 1) E + 18 E log (2n/ε)` random edges of a connected graph. -/
theorem connected_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hT : 8 * ((n : ℝ) - 1) * reE G + 18 * (reE G : ℝ) * log (2 * n / ε) ≤ T) (Q₁ Q₂ : Query) {α : Type}
    [Fintype α] [DecidableEq α] (x : Experiment n q α) : annAdvantage (q := q) (reW G) T Q₁ Q₂ x ≤ ε := by
  have hbd : ∀ A : Finset (Fin n), ¬ Absorbed A → (1 : ℝ) ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card := by
    intro A hA
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 fun h => hA (Or.inl h)
    obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
      by_contra h
      push Not at h
      exact hA (Or.inr (eq_univ_iff_forall.2 h))
    obtain ⟨p⟩ := hG.preconnected u v
    obtain ⟨d, -, d1, d2⟩ := p.exists_boundary_dart (A : Set (Fin n)) (by simpa using hu) (by simpa using hv)
    have : (d.fst, d.snd) ∈ (A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2 :=
      mem_filter.2 ⟨mem_product.2 ⟨by simpa using d1, mem_compl.2 (by simpa using d2)⟩, d.adj⟩
    exact_mod_cast card_pos.2 ⟨_, this⟩
  refine boundary_le hq hn G (fun _ => 1) (fun _ _ _ => le_rfl) hbd hε hε1 T (le_of_eq_of_le ?_ hT) Q₁ Q₂ x
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

end TwoDesign

open TwoDesign

/-! ## Random edges -/

/-- **Random edges of a graph with edge expansion at least `h` and at least `c` edges across every cut.** -/
theorem twoDesignRandomEdges : TwoDesignRandomEdges := by
  intro n q _ G _ h c ε T hq hn hh hexp hc hconn hε hε1 hT Q₁ Q₂ α _ _ x
  obtain ⟨hE, hcutc⟩ := edgeConnected_cutW hn hc hconn
  obtain ⟨-, -, -, hcuth, -⟩ := expansion_data hn hh hexp
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum : ∑ s ∈ Ico 1 n, 1 / (max (c : ℝ) (h * (min s (n - s) : ℕ)) / reE G) ≤
      2 * ((reE G : ℝ) / h) * (1 + log (max 1 (h * n / (2 * c)))) := by
    have hterm : ∀ s : ℕ, 1 / (max (c : ℝ) (h * (s : ℝ)) / reE G) = (reE G : ℝ) / h * (max (c / h) (s : ℝ))⁻¹ := by
      intro s
      have e : max (c : ℝ) (h * s) = h * max (c / h) (s : ℝ) := by
        rw [mul_max_of_nonneg _ _ hh.le, mul_div_cancel₀ _ hh.ne']
      rw [e, one_div_div, div_mul_eq_div_div, div_eq_mul_inv]
    have h1 := sum_min_le (n := n) (fun s => 1 / (max (c : ℝ) (h * (s : ℝ)) / reE G)) fun s _ =>
      one_div_nonneg.2 (div_nonneg (hcr.le.trans (le_max_left _ _)) hEr.le)
    simp_rw [hterm] at h1 ⊢
    rw [← mul_sum (Icc 1 (n / 2))] at h1
    have ha : 0 < (c : ℝ) / h := div_pos hcr hh
    have hhalf : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := by exact_mod_cast Nat.cast_div_le (m := n) (n := 2)
    have h2 : ∑ s ∈ Icc 1 (n / 2), (max ((c : ℝ) / h) (s : ℝ))⁻¹ ≤ 1 + log (max 1 (h * n / (2 * c))) := by
      obtain ⟨b1, b2⟩ := sum_inv_max_le ha (n / 2)
      rcases le_total ((n / 2 : ℕ) : ℝ) ((c : ℝ) / h) with hle | hle
      · have := (div_le_one ha).2 hle
        have h0 : 0 ≤ log (max 1 (h * n / (2 * c))) := log_nonneg (le_max_left _ _)
        linarith only [b1 hle, this, h0]
      · refine (b2 hle).trans (add_le_add le_rfl ?_)
        refine log_le_log (div_pos (ha.trans_le hle) ha) (le_trans ?_ (le_max_right _ _))
        refine (div_le_div_of_nonneg_right hhalf ha.le).trans (le_of_eq ?_)
        field_simp
    have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hEr hh).le
    linarith only [h1, h3]
  refine annAdvantage_le_of_profile hq hn (reW G) (reW_nonneg G) (sum_reW hE)
    (fun s => max (c : ℝ) (h * (min s (n - s) : ℕ)) / reE G) (div_pos hcr hEr)
    (fun s _ _ => div_le_div_of_nonneg_right (le_max_left _ _) hEr.le) (fun A hA => ?_) hε hε1 T ?_ Q₁ Q₂ x
  · rw [← max_div_div_right hEr.le]
    exact max_le (hcutc A hA) (hcuth A hA)
  · refine le_trans (add_le_add ?_ (le_of_eq ?_)) hT
    · linarith only [hsum]
    · rw [div_div_eq_mul_div, mul_div_assoc]

/-- **All-to-all random circuits.** -/
theorem twoDesignAllToAll : TwoDesignAllToAll := by
  intro n q _ ε T hq hn hε hε1 hT Q₁ Q₂ α _ _ x
  obtain ⟨hc, hφ, hcut, hS⟩ := complete_data hn
  refine annAdvantage_le_of_profile_log hq hn (unifW n) (fun e => ?_) (sum_unifW hn) _ hc
    (fun s a b => hφ s a b) hcut hS hε hε1 T ?_ Q₁ Q₂ x
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold unifW
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith only [hn']))
  · have e : (34 : ℝ) / (2 / n) = 17 * n := by
      rw [div_div_eq_mul_div]
      ring
    rwa [e]

/-- **Uniformly random edges of a star.** -/
theorem twoDesignStar : TwoDesignStar := by
  intro n q _ c ε T hq hn hε hε1 hT Q₁ Q₂ α _ _ x
  refine expansion_le hq hn one_pos (starGraph_expansion c) hε hε1 T ?_ Q₁ Q₂ x
  rwa [div_one, reE_starGraph, Nat.cast_sub (by omega), Nat.cast_one]

/-- **Typical circuits of random edges of an expander.** -/
theorem twoDesignTypical : TwoDesignTypical := by
  intro n q _ G _ h ε δ T hq hn hh hexp hε hε1 hδ hδ1 hT
  obtain ⟨hE, hc, hφ, hcut, hS⟩ := expansion_data hn hh hexp
  refine typical_le hq hn (reW G) (reW_nonneg G) (sum_reW hE) _ hc hφ hcut hS hε hε1 hδ hδ1 T ?_
  rwa [div_div_eq_mul_div, mul_div_assoc]

/-- **Typical all-to-all circuits.** -/
theorem twoDesignTypicalAllToAll : TwoDesignTypicalAllToAll := by
  intro n q _ ε δ T hq hn hε hε1 hδ hδ1 hT
  obtain ⟨hc, hφ, hcut, hS⟩ := complete_data hn
  have hS' : 2 * log (2 * n) ≤ 2 * (1 + log n) := by
    have l2 := log_two_lt_d9
    norm_num at l2
    rw [log_mul two_ne_zero (by positivity)]
    linarith only [l2]
  refine typical_le hq hn (unifW n) (fun e => ?_) (sum_unifW hn) _ hc hφ hcut (hS.trans hS') hε hε1 hδ hδ1 T ?_
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold unifW
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith only [hn']))
  · have e : (34 : ℝ) / (2 / n) = 17 * n := by
      rw [div_div_eq_mul_div]
      ring
    rwa [e]

/-- **Weak designs on edge-connected graphs.** -/
theorem twoDesignWeak : TwoDesignWeak := by
  intro n q _ G _ m ε T hq hn hm hconn hε hε1 hT Q₁ Q₂ hQ α _ _ x
  obtain ⟨hE, hcut⟩ := edgeConnected_cutW hn hm hconn
  have hc : (0 : ℝ) < m / reE G := div_pos (by exact_mod_cast hm) (by exact_mod_cast hE)
  refine same_le hq hn (reW G) (reW_nonneg G) (sum_reW hE) hc hcut hε hε1 T ?_ Q₁ Q₂ hQ x
  rwa [div_div_eq_mul_div, mul_div_assoc]

/-- **Weak designs on trees.** -/
theorem twoDesignWeakTree : TwoDesignWeakTree := by
  intro n q _ G _ ε T hq hn htree hε hε1 hT Q₁ Q₂ hQ α _ _ x
  have h1 : G.IsEdgeConnected 1 := SimpleGraph.isEdgeConnected_one.2 htree.connected.preconnected
  have hE : reE G + 1 = n := by
    rw [reE_eq_card_edgeFinset, htree.card_edgeFinset, Fintype.card_fin]
  refine twoDesignWeak n q G 1 ε T hq hn le_rfl h1 hε hε1 ?_ Q₁ Q₂ hQ α x
  have e : (reE G : ℝ) = (n : ℝ) - 1 := by
    have : (reE G : ℝ) + 1 = n := by exact_mod_cast hE
    linarith only [this]
  rwa [Nat.cast_one, div_one, e]

/-! ## Independent blocks -/

/-- **Sweeps of an expander of bounded degree.** -/
theorem twoDesignExpanderSweeps : TwoDesignExpanderSweeps := by
  intro n q _ G _ Δ h ε Bs R hq hn hdeg hh hexp hε hε1 hR hT Q₁ Q₂ α _ _ x
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdeg' : ∀ v, G.degree v ≤ Δ := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have hbd : ∀ A : Finset (Fin n), ¬ Absorbed A →
      max 1 (h * (min A.card (n - A.card) : ℕ)) ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card := by
    intro A hA
    obtain ⟨hE, -, -, hcut, -⟩ := expansion_data hn hh hexp
    have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
    have h1 := hcut A hA
    rw [cutW_reW, div_le_div_iff_of_pos_right hEr] at h1
    have h2 := me_le_cut hh.le hexp (S := A) (nonempty_iff_ne_empty.2 fun h => hA (Or.inl h))
      fun h => hA (Or.inr h)
    have h3 : (0 : ℝ) < (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) := hh.trans_le h2
    exact max_le (by exact_mod_cast (Nat.cast_pos.1 h3)) h1
  have hb : AdmissibleF n fun s => max 1 (h * s) :=
    ⟨fun _ _ _ => le_max_left _ _, fun s t _ hst _ =>
      max_le_max le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hh.le)⟩
  have hhΔ : h ≤ Δ := by
    have y : Fin n := ⟨0, by omega⟩
    have h1 := hexp {y} (by simp) (by simpa using hn)
    have h2 : (({y} ×ˢ ({y} : Finset (Fin n))ᶜ).filter fun x => G.Adj x.1 x.2).card ≤ Δ := by
      refine le_trans (card_le_card_of_injOn Prod.snd (t := univ.filter fun w => G.Adj y w) ?_ ?_) (hdeg y)
      · intro p hp
        simp only [coe_filter, mem_product, mem_singleton, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
        rw [← hp.1.1]
        exact hp.2
      · intro a ha b hb' hab
        simp only [coe_filter, mem_product, mem_singleton, Set.mem_ofPred_eq] at ha hb'
        exact Prod.ext (ha.1.1.trans hb'.1.1.symm) hab
    rw [card_singleton, Nat.cast_one, mul_one] at h1
    exact h1.trans (by exact_mod_cast h2)
  have hsig : sigmaF n (fun s => max 1 (h * s)) ≤ (1 + log ((n : ℝ) / 2)) / h := by
    have h1 := sigma_id_le hn
    unfold sigmaF at h1 ⊢
    rw [le_div_iff₀ hh, sum_mul]
    refine le_trans (sum_le_sum fun s hs => ?_) h1
    have s0 : (0 : ℝ) < s := by exact_mod_cast (mem_Icc.1 hs).1
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)) s0, one_mul]
    exact le_max_right _ _
  refine sweepBoundary n q G hq hn Δ _ ε Bs R hdeg' hb hbd hε hε1 hR ?_ Q₁ Q₂ α x
  have hΔh : 1 ≤ (Δ : ℝ) / h := (one_le_div hh).2 hhΔ
  have hL : log (2 * n / ε) = log 2 + log n - log ε := by
    rw [log_div (by positivity) hε.ne', log_mul two_ne_zero (by positivity)]
  have hle : log ε ≤ 0 := log_nonpos hε.le hε1
  have hln : log 2 ≤ log n := log_le_log two_pos hn'
  have hl2 : log ((n : ℝ) / 2) = log n - log 2 := log_div (by positivity) two_ne_zero
  have l2 := log_two_gt_d9
  norm_num at l2
  set L := log (2 * n / ε) with hLdef
  have hL0 : 0 ≤ L := by linarith only [hL, hle, hln, l2]
  set r := (Δ : ℝ) / h
  have h1 : (Δ : ℝ) * sigmaF n (fun s => max 1 (h * s)) ≤ r * L := by
    refine (mul_le_mul_of_nonneg_left hsig (Nat.cast_nonneg _)).trans ?_
    rw [show (Δ : ℝ) * ((1 + log ((n : ℝ) / 2)) / h) = r * (1 + log ((n : ℝ) / 2)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hL, hl2, hle, l2]) (by linarith only [hΔh])
  have h2 : L ≤ r * L := le_mul_of_one_le_left hL0 hΔh
  have h3 := mul_le_mul_of_nonneg_left hT (log_pos one_lt_two).le
  have h4 : 34 * (r * L) ≤ log 2 * (50 * r * L) := by
    have : 0 ≤ r * L := hL0.trans h2
    nlinarith only [mul_le_mul_of_nonneg_right l2.le this, this]
  linarith only [h1, h2, h3, h4]

/-- **Grid windows in `D` dimensions.** -/
theorem twoDesignBrickworkWindows : TwoDesignBrickworkWindows := by
  intro L D q M R _ S ε hD hL hq hε hε1 hW hR Q₁ Q₂ α _ _ x
  have hn : 2 ≤ L ^ D := hL.trans (le_self_pow (by omega) (by omega))
  set f : ℕ → ℝ := fun s => max 1 (GridD.fD D s / 2) with hfdef
  have hfD := GridD.admissible_fD (D := D) (L ^ D) hD
  have hf : AdmissibleF (L ^ D) f :=
    ⟨fun _ _ _ => le_max_left _ _, fun s t a b c =>
      max_le_max le_rfl (div_le_div_of_nonneg_right (hfD.2 s t a b c) zero_le_two)⟩
  refine advantage_le_of_windows hq hn S f hf hε hε1 (hasWindows_mono (fun B hB A hA => ?_) hW) ?_ Q₁ Q₂ x
  · obtain ⟨Mt, m1, m2, m3, m4⟩ := GridD.matchingBound_gridD hD hL B hB A hA
    obtain ⟨a1, a2⟩ := not_absorbed_card hA
    have h1 := hfD.1 (min A.card (L ^ D - A.card)) (by omega) (by omega)
    have h2 : Mt.card ≤ 2 * wallCost B A := by
      unfold wallCost
      rcases min_choice (minConf B A) (minConf B.reverse A) with h | h
      · rw [h]; exact card_le_two_mul_minConf _ A Mt m1 m2 m3
      · rw [h]
        exact card_le_two_mul_minConf _ A Mt (fun e he => List.mem_reverse.2 (m1 e he)) m2 m3
    have h3 : (Mt.card : ℝ) ≤ 2 * wallCost B A := by exact_mod_cast h2
    have h4 : (1 : ℝ) ≤ Mt.card := h1.trans m4
    have h5 : 0 < wallCost B A := by
      by_contra h0
      have e : wallCost B A = 0 := by omega
      rw [e, Nat.cast_zero] at h3
      linarith only [h3, h4]
    exact max_le (by exact_mod_cast h5) (by linarith only [h3, m4])
  · have hsig : sigmaF (L ^ D) f ≤ 2 * ((D : ℝ) ^ 2 * L / log 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (GridD.sigma_le (L := L) hD) zero_le_two)
      unfold sigmaF
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      obtain ⟨s1, s2⟩ := mem_Icc.1 hs
      have h1 := hfD.1 s s1 s2
      have h0 : 0 < GridD.fD D s := by linarith only [h1]
      calc 1 / f s ≤ 1 / (GridD.fD D s / 2) := one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
        _ = 2 * (1 / GridD.fD D s) := by rw [one_div_div, mul_one_div]
    have l2 := log_two_gt_d9
    norm_num at l2
    have l0 : 0 < log 2 := log_pos one_lt_two
    rw [Nat.cast_pow]
    set Λ := log (2 * (L : ℝ) ^ D / ε) with hΛ
    have hΛ0 : 0 ≤ Λ := by
      refine log_nonneg ?_
      rw [le_div_iff₀ hε]
      have : (2 : ℝ) ≤ (L : ℝ) ^ D := by exact_mod_cast hn
      linarith only [this, hε1]
    set P := (D : ℝ) ^ 2 * L with hP
    have hP0 : 0 ≤ P := by positivity
    have h1 := mul_le_mul_of_nonneg_left hR l0.le
    have h2 : 32 * (P / log 2) ≤ log 2 * (67 * P) := by
      rw [← mul_div_assoc, div_le_iff₀ l0]
      have h3 : (0.48 : ℝ) ≤ log 2 * log 2 := by nlinarith only [l2]
      nlinarith only [mul_le_mul_of_nonneg_right h3 hP0, hP0]
    have h4 : 18 * Λ ≤ log 2 * (26 * Λ) := by nlinarith only [mul_le_mul_of_nonneg_right l2.le hΛ0, hΛ0]
    have h5 : 67 * (D : ℝ) ^ 2 * L = 67 * P := by rw [hP]; ring
    rw [h5] at h1
    linarith only [hsig, h1, h2, h4]

/-- **`D`-dimensional brickwork, in depth.** -/
theorem twoDesignBrickwork : TwoDesignBrickwork := by
  intro L D q T M _ σ S ε hD hL hq hε hε1 hσ hS hT Q₁ Q₂ α _ _ x
  refine twoDesignBrickworkWindows L D q M (T / (2 * D)) S ε hD hL hq hε hε1
    (GridDBrick.hasWindows_brickwork hσ hS) ?_ Q₁ Q₂ α x
  have h1 : T < 2 * D * (T / (2 * D) + 1) := Nat.lt_mul_div_succ T (by omega)
  have h2 : (T : ℝ) < 2 * D * (((T / (2 * D) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  have hD' : (0 : ℝ) < 2 * D := by exact_mod_cast (by omega : 0 < 2 * D)
  have h3 := lt_of_mul_lt_mul_left (hT.trans_lt h2) hD'.le
  linarith only [h3]

/-- **One-dimensional brickwork.** -/
theorem twoDesignBrickworkLine : TwoDesignBrickworkLine := by
  intro L q T M _ σ S ε hL hq hε hε1 hσ hS hT Q₁ Q₂ α _ _ x
  have hn : 2 ≤ L ^ 1 := by rwa [pow_one]
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hW : HasWindows S (T / (2 * 1)) IsWindow :=
    hasWindows_mono (fun B hB => GridD.isWindow_of_gridD (by omega) hB) (GridDBrick.hasWindows_brickwork hσ hS)
  refine strongDesignUniversal (L ^ 1) q M _ S ε hn hq hε hε1 hW ?_ Q₁ Q₂ α x
  have h1 : T < 2 * (T / (2 * 1) + 1) := by omega
  have h2 : (T : ℝ) < 2 * (((T / (2 * 1) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  rw [pow_one]
  set Λ := log (2 * (L : ℝ) / ε) with hΛ
  have hΛ0 : 0 ≤ Λ := log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hL'])
  have h3 : 11.6 * (L : ℝ) + 26 * Λ ≤ ((T / (2 * 1) : ℕ) : ℝ) := by linarith only [h2, hT]
  have h4 : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := L) (n := 2))
  have l2 := log_two_gt_d9
  norm_num at l2
  have l0 : 0 < log 2 := log_pos one_lt_two
  have h5 := mul_le_mul_of_nonneg_left h3 l0.le
  have h6 : 8 * (L : ℝ) ≤ log 2 * (11.6 * L) := by nlinarith only [l2, hL']
  have h7 : 18 * Λ ≤ log 2 * (26 * Λ) := by nlinarith only [mul_le_mul_of_nonneg_right l2.le hΛ0, hΛ0]
  linarith only [h4, h5, h6, h7]

/-- **Hypercube blocks.** -/
theorem twoDesignHypercube : TwoDesignHypercube := by
  intro d q _ ε Bs R hd hq hε hε1 hR hT Q₁ Q₂ α _ _ x
  have hn : 2 ≤ 2 ^ d := le_self_pow (by omega) (by omega)
  have hf : AdmissibleF (2 ^ d) fun s => (s : ℝ) :=
    ⟨fun _ hs _ => Nat.one_le_cast.2 hs, fun _ _ _ hst _ => Nat.cast_le.2 hst⟩
  refine wallBlocks (2 ^ d) q hq hn _ ε Bs R hf hε hε1
    (hR.trans (countBlocks_mono (fun B hB ω hω A _ => ?_) Bs)) ?_ Q₁ Q₂ α x
  · obtain ⟨σ, hσ⟩ := hB ω hω
    rw [hσ]
    exact_mod_cast hypercubeWall d σ A
  · have hsig := sigma_id_le hn
    have l2 := log_two_gt_d9
    norm_num at l2
    have hn' : (2 : ℝ) ≤ (2 : ℝ) ^ d := le_self_pow₀ one_le_two (by omega)
    have e : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
    rw [e] at hsig ⊢
    set a := 1 + log ((2 : ℝ) ^ d / 2) with ha
    set Λ := log (2 * (2 : ℝ) ^ d / ε) with hΛ
    have ha0 : 0 ≤ a := by
      have : 0 ≤ log ((2 : ℝ) ^ d / 2) := log_nonneg (by rw [le_div_iff₀ two_pos]; linarith only [hn'])
      linarith only [ha, this]
    have hΛ0 : 0 ≤ Λ := by
      refine log_nonneg ?_
      rw [le_div_iff₀ hε]
      linarith only [hn', hε1]
    have h1 := mul_le_mul_of_nonneg_left hT (log_pos one_lt_two).le
    have h2 : 16 * a ≤ log 2 * (24 * a) := by nlinarith only [mul_le_mul_of_nonneg_right l2.le ha0, ha0]
    have h3 : 18 * Λ ≤ log 2 * (26 * Λ) := by nlinarith only [mul_le_mul_of_nonneg_right l2.le hΛ0, hΛ0]
    linarith only [hsig, h1, h2, h3]

/-- **Random matching layers.** -/
theorem twoDesignMatchings : TwoDesignMatchings := by
  intro n q _ ε R hq hn hε hε1 hR Q₁ Q₂ α _ _ x
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcount : R ≤ countBlocks (RandomSchedule.Charges (fun k => ((min k (n - k) : ℕ) : ℝ)) (1 / 4))
      (List.replicate R (matchingBlock n)) := by
    classical
    unfold countBlocks
    rw [List.countP_replicate, ite_eq_left (by simpa using matchingBlock_charges hn)]
  refine blockCriterion n q hq hn _ (1 / 4) ε _ R
    (fun k a b => by exact_mod_cast (by omega : 1 ≤ min k (n - k))) (by norm_num) hε hε1 hcount ?_ Q₁ Q₂ α x
  have hsum := sum_inv_min_le hn
  simp only [one_div (((min _ _ : ℕ)) : ℝ)]
  have hL : log (2 * n / ε) = log 2 + log n - log ε := by
    rw [log_div (by positivity) hε.ne', log_mul two_ne_zero (by positivity)]
  have hle : log ε ≤ 0 := log_nonpos hε.le hε1
  have hl2 : log ((n : ℝ) / 2) = log n - log 2 := log_div (by positivity) two_ne_zero
  have l2 := log_two_gt_d9
  norm_num at l2
  linarith only [hsum, hR, hL, hle, hl2, l2]

/-! ## Paths and grids -/

/-- **Uniformly random edges of a path.** -/
theorem twoDesignPath : TwoDesignPath := by
  intro n q _ _ ε T hq hn hε hε1 hT Q₁ Q₂ α _ _ x
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hG : (SimpleGraph.pathGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact SimpleGraph.pathGraph_connected m
  have hE : reE (SimpleGraph.pathGraph n) ≤ n - 1 := by
    have h : (reEdges (SimpleGraph.pathGraph n)).card ≤ (range (n - 1)).card := by
      have key : ∀ e ∈ reEdges (SimpleGraph.pathGraph n), e.1.1.1 + 1 = e.1.2.1 := by
        intro e he
        obtain ⟨-, hlt, hadj⟩ := mem_filter.1 he
        have : e.1.1.1 < e.1.2.1 := hlt
        rcases SimpleGraph.pathGraph_adj.1 hadj with h | h
        · exact h
        · omega
      refine card_le_card_of_injOn (fun e => e.1.1.1) (fun e he => ?_) fun a ha b hb hab => ?_
      · have h1 := key e he
        have h2 := e.1.2.2
        exact mem_range.2 (show e.1.1.1 < n - 1 by omega)
      · have h1 := key a ha
        have h2 := key b hb
        dsimp only at hab
        exact Subtype.ext (Prod.ext (Fin.ext hab) (Fin.ext (by omega)))
    rwa [card_range] at h
  have hEr : (reE (SimpleGraph.pathGraph n) : ℝ) ≤ (n : ℝ) - 1 := by
    have : (reE (SimpleGraph.pathGraph n) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hE
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hL : 0 ≤ log (2 * n / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hn'])
  refine connected_le hq hn hG hε hε1 T (le_trans ?_ hT) Q₁ Q₂ x
  have h1 := mul_le_mul_of_nonneg_left hEr (show (0 : ℝ) ≤ 8 * ((n : ℝ) - 1) by linarith only [hn'])
  have h2 := mul_le_mul_of_nonneg_right hEr hL
  linarith only [h1, h2]

/-- **Uniformly random edges of a `D`-dimensional grid.** -/
theorem twoDesignGridRandom : TwoDesignGridRandom := by
  intro L D q _ G _ ε T hD hL hq hG hε hε1 hT Q₁ Q₂ α _ _ x
  have hn : 2 ≤ L ^ D := hL.trans (le_self_pow (by omega) (by omega))
  have hfD := GridD.admissible_fD (D := D) (L ^ D) hD
  set b : ℕ → ℝ := fun k => GridD.fD D (min k (L ^ D - k)) with hbdef
  have hb : ∀ k, 1 ≤ k → k < L ^ D → 1 ≤ b k := fun k a c => hfD.1 _ (by omega) (by omega)
  have hbd : ∀ A : Finset (Fin (L ^ D)), ¬ Absorbed A →
      b A.card ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card := by
    intro A hA
    obtain ⟨a1, a2⟩ := not_absorbed_card hA
    have hm : 1 ≤ min A.card (L ^ D - A.card) := by omega
    obtain ⟨M, hM, -, hMc⟩ := GridD.iso_match_gridD hD (by omega) A hm
    have hsub : M ⊆ (A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2 := by
      intro p hp
      have h := hM hp
      simp only [GridD.bdGD, mem_filter, mem_univ, true_and] at h
      obtain ⟨h1, h2, h3⟩ := h
      exact mem_filter.2 ⟨mem_product.2 ⟨h1, mem_compl.2 h2⟩, (hG _ _).2 h3⟩
    have hc : (M.card : ℝ) ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card := by exact_mod_cast card_le_card hsub
    refine le_trans (max_le ?_ hMc) hc
    have hr : 0 < 1 - (GridD.rD D)⁻¹ := GridD.one_sub_rD_inv_pos hD
    have hm' : (0 : ℝ) < ((min A.card (L ^ D - A.card) : ℕ) : ℝ) := by exact_mod_cast hm
    have h0 : (0 : ℝ) < (M.card : ℝ) :=
      lt_of_lt_of_le (mul_pos hr (pow_pos (rpow_pos_of_pos hm' _) _)) hMc
    exact_mod_cast (Nat.cast_pos.1 h0 : 0 < M.card)
  refine boundary_le hq hn G b hb hbd hε hε1 T (le_trans ?_ hT) Q₁ Q₂ x
  have hsum : ∑ k ∈ Ico 1 (L ^ D), 1 / b k ≤ 2 * sigmaF (L ^ D) (GridD.fD D) :=
    sum_min_le (n := L ^ D) (fun s => 1 / GridD.fD D s) fun s hs =>
      one_div_nonneg.2 (zero_le_one.trans (hfD.1 s (mem_Icc.1 hs).1 (mem_Icc.1 hs).2))
  have hsig := GridD.sigma_le (L := L) hD
  have l0 : 0 < log 2 := log_pos one_lt_two
  set P := (D : ℝ) ^ 2 * L with hP
  have hP0 : 0 ≤ P := by positivity
  have h16 : 16 * (P / log 2) ≤ 24 * P := by
    rw [← mul_div_assoc, div_le_iff₀ l0]
    have l2 := log_two_gt_d9
    norm_num at l2
    nlinarith only [mul_le_mul_of_nonneg_right l2.le hP0, hP0]
  have h : 8 * ∑ k ∈ Ico 1 (L ^ D), 1 / b k ≤ 24 * P := by linarith only [hsum, hsig, h16]
  have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (reE G))
  have e : 24 * (D : ℝ) ^ 2 * L = 24 * P := by rw [hP]; ring
  rw [e, Nat.cast_pow]
  linarith only [h']

/-- **Uniformly random edges of a `D`-dimensional grid**, in terms of the number of sites. -/
theorem twoDesignGridRandomSites : TwoDesignGridRandomSites := by
  intro L D q _ G _ ε T hD hL hq hG hε hε1 hT Q₁ Q₂ α _ _ x
  have hn : 2 ≤ L ^ D := hL.trans (le_self_pow (by omega) (by omega))
  have hE : (reE G : ℝ) ≤ (D : ℝ) * (L : ℝ) ^ D := by exact_mod_cast reE_grid_le G hG
  have hL0 : 0 ≤ log (2 * (L : ℝ) ^ D / ε) := by
    refine log_nonneg ?_
    rw [le_div_iff₀ hε]
    have : (2 : ℝ) ≤ (L : ℝ) ^ D := by exact_mod_cast hn
    linarith only [this, hε1]
  refine twoDesignGridRandom L D q G ε T hD hL hq hG hε hε1 (le_trans ?_ hT) Q₁ Q₂ α x
  have h1 := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 24 * (D : ℝ) ^ 2 * L by positivity)
  have h2 := mul_le_mul_of_nonneg_right hE hL0
  have e : 24 * (D : ℝ) ^ 2 * L * ((D : ℝ) * (L : ℝ) ^ D) = 24 * (D : ℝ) ^ 3 * L * (L : ℝ) ^ D := by ring
  linarith only [h1, h2, e]

/-! ## Bounded degree: the diameter -/

/-- **Uniformly random edges of a connected graph of maximum degree at most `q²`.** -/
theorem twoDesignDiam : TwoDesignDiam := by
  intro n q _ G _ ε T hq hn hconn hdeg hε hε1 hT Q₁ Q₂ α _ _ x
  have hE := reE_pos hn hconn
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hD1 := mc_one_le_diam hn hconn
  have hD : (1 : ℝ) ≤ G.diam := by exact_mod_cast hD1
  have hlog := mc_log_le_diam hn hconn hdeg
  obtain ⟨h1, h2, h3, -⟩ := mcLm_facts hq
  have hX : 0 ≤ log (1 / ε) := log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  have hs : 0 ≤ mcS q := zero_le_one.trans (mcS_facts hq).2
  have hT' : rgT2Deg n q (q ^ 2) (reE G) G.diam (mcLm q) ε ≤ T := by
    have b := mc_rgT2Deg hq hn hE hD1 hε hε1
    have b1 : (G.diam : ℝ) + (log n + log (1 / ε)) ≤ ((q : ℝ) ^ 2 + 1) * (G.diam + log (1 / ε)) := by
      have := mul_nonneg (sq_nonneg (q : ℝ)) hX
      linarith only [hlog, this]
    have b2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 hEr.le) hs
    have : (rgT2Deg n q (q ^ 2) (reE G) G.diam (mcLm q) ε : ℝ) ≤ T :=
      b.trans (b2.trans (le_of_eq_of_le (by ring) hT))
    exact_mod_cast this
  have hce := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hT')
  exact strongDesignRandomEdgeVol n q G (reW G) (mcLm q) (omegaDeg (mcLm q) (q ^ 2)) (1 / (reE G : ℝ)) ε hq hn
    hconn (reW_isSampling hn hconn) h1 h3 (fun o => omegaDegree n G _ _ o hconn hdeg h2 h1) (div_pos one_pos hEr)
    (fun _ he => (reW_add_swap he).ge) hε hε1 T ((le_max_left _ _).trans hce) ((le_max_right _ _).trans hce)
    Q₁ Q₂ α x

/-- **Windows that fire every edge of a graph of maximum degree at most `q²`**, in any order. -/
theorem twoDesignDiamSweeps : TwoDesignDiamSweeps := by
  intro n q _ G _ ε L R S hq hn hconn hdeg hε hε1 hSadj hW hR Q₁ Q₂ α _ _ x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD1 := mc_one_le_diam hn hconn
  have hD : (1 : ℝ) ≤ G.diam := by exact_mod_cast hD1
  have hlog := mc_log_le_diam hn hconn hdeg
  obtain ⟨h1, h2, h3, h4⟩ := mcLm_facts hq
  have hX : 0 ≤ log (1 / ε) := log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  have hΩ1 : 1 ≤ omegaDeg (mcLm q) (q ^ 2) := by
    rw [h4]
    linarith only [sq_nonneg (q : ℝ)]
  have hΔ : (0 : ℝ) < ((q ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < q) 2
  have hρ : 0 < rhoW q (mcLm q) (q ^ 2) (omegaDeg (mcLm q) (q ^ 2)) := by
    have := cU_pos q (mcLm q) h3
    have := m0U_pos q (mcLm q) h3
    have : 0 < mcLm q := by linarith only [h1]
    have : 0 < omegaDeg (mcLm q) (q ^ 2) := by linarith only [hΩ1]
    unfold rhoW
    positivity
  have hl1 := log_nonneg h1
  have hl2 := log_nonneg hΩ1
  have hsame := sameTypeCount_le n q ε (by omega) hq hε hε1
  have hln : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hnum0 : 0 ≤ (log (mcLm q) + 2 * log (omegaDeg (mcLm q) (q ^ 2)) + (q : ℝ) ^ 2 + 1) /
      rhoW q (mcLm q) (q ^ 2) (omegaDeg (mcLm q) (q ^ 2)) :=
    div_nonneg (by linarith only [hl1, hl2, sq_nonneg (q : ℝ)]) hρ.le
  have hDX : 0 ≤ (G.diam : ℝ) + log (1 / ε) := by linarith only [hD, hX]
  have h18 : 0 ≤ 18 * ((q : ℝ) ^ 2 + 1) := by positivity
  unfold diamSweepsC at hR
  rw [add_mul] at hR
  have hP := mul_nonneg hnum0 hDX
  have hQ := mul_nonneg h18 hDX
  have hsplit : log ((n : ℝ) / ε) = log n + log (1 / ε) := by
    rw [← log_mul hn0.ne' (one_div_pos.2 hε).ne', mul_one_div]
  refine strongDesignBoundedDegree n q G (q ^ 2) (mcLm q) ε L R S hq hn hconn hdeg h1 h2 h3 hε hε1 hSadj hW
    ?_ ?_ Q₁ Q₂ α x
  · refine le_trans ?_ ((le_add_of_nonneg_right hQ).trans hR)
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    have e1 := le_mul_of_one_le_right (show 0 ≤ 2 * log (omegaDeg (mcLm q) (q ^ 2)) by linarith only [hl2]) hD
    have e2 := mul_nonneg (show 0 ≤ log (mcLm q) + 2 * log (omegaDeg (mcLm q) (q ^ 2)) + (q : ℝ) ^ 2 by
      linarith only [hl1, hl2, sq_nonneg (q : ℝ)]) hX
    rw [hsplit]
    linarith only [e1, e2, hlog, hD]
  · refine hsame.trans (le_trans ?_ ((le_add_of_nonneg_left hP).trans hR))
    have e1 : log n + log (1 / ε) ≤ ((q : ℝ) ^ 2 + 1) * (G.diam + log (1 / ε)) := by
      have := mul_nonneg (sq_nonneg (q : ℝ)) hX
      linarith only [hlog, this, hD]
    linarith only [e1]

end StrongDesign

end
