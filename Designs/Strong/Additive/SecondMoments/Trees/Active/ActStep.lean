import Designs.Strong.Additive.SecondMoments.Trees.Star.Est

/-!
# Activity of a site: the switching chain of the site itself

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Star/Est.lean`: `T : IsDaryTree d H root par ht`, `2 ≤ n`,
`2 ≤ q`, `p = coefP q ≥ 4/5`. The chain of a site `z` runs along i.i.d. own-gate words of `z`; `E = #(ownEdges z)`. This
file is the first step of the activity lemma (`Notes/13_12_tree_upper_bound_proof.tex`, Lemma 7 and Section 10): as long
as at least `K` children of `z` are active, `z` is switched on at rate at least `2 p K / E` and switched off at rate
at most `2 (1 - p) (d + 1) / E`.

## Main definitions (namespace `StrongDesign`)

* `lowSet root par z K`: the configurations with fewer than `K` active children of `z`; `offZ root par z K D`:
  `1` if `D ∉ lowSet` and `z ∉ D`, else `0`.
* `offA q d E = 2 (1 - p) (d + 1) / E`, `offB q K E = 2 p K / E`.

## Main results

* Words: `wordProb_wordTake` (an event of the first `k` letters), `wordTake_append`, `localRun_append`,
  `wordProb_pathOf`; `wordProb_off_le` (generic: being in `Off` after `W` letters costs the probability of visiting
  `Bad` plus a drift bound for a function that is `≥ 1` on `Off \ Bad`).
* `IsDaryTree.offZ_drift`: for `1 ≤ ht z`, one step of the chain of `z` stopped in `lowSet` satisfies
  `E offZ(next) ≤ (1 - offA - offB) offZ + offA`.
* `IsDaryTree.off_window_le`: for `2 ≤ ht z`, `K ≤ d`, `E = 2 W` and `m₀ + W ≤ L`, the probability that `z` is
  inactive after `m₀ + W` own gates is at most
  `∑_{s ≤ W} P[fewer than K active children after m₀ + s gates] + (1 - offA - offB) ^ W + offA ∑_{i < W} (1 - offA - offB) ^ i`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Words: prefixes and concatenation -/

theorem indicator_one_congr {β β' : Type*} {A : Set β} {B : Set β'} {x : β} {y : β'} (h : x ∈ A ↔ y ∈ B) :
    A.indicator (fun _ => (1 : ℝ)) x = B.indicator (fun _ => (1 : ℝ)) y := by
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.1 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hy => hx (h.2 hy))]

/-- An event of the first `k` letters of a word of length `L ≥ k`. -/
theorem wordProb_wordTake {α : Type*} [Fintype α] {π : α → ℝ} (hπ1 : ∑ x, π x = 1) {L k : ℕ} (hk : k ≤ L)
    (P : (Fin k → α) → Prop) :
    Rqc.wordProb π L {γ | P (wordTake γ k hk)} = Rqc.wordProb π k {ω | P ω} := by
  unfold Rqc.wordProb
  rw [← Rqc.wordEx_comp_injective hπ1 (Fin.castLE_injective hk)]
  rfl

theorem wordTake_append {α : Type*} {M M' k : ℕ} (ω : Fin M → α) (ω' : Fin M' → α) (hk : k ≤ M')
    (hk' : M + k ≤ M + M') : wordTake (Fin.append ω ω') (M + k) hk' = Fin.append ω (wordTake ω' k hk) := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t
  · rw [Fin.append_left]
    have : Fin.castLE hk' (Fin.castAdd k i) = Fin.castAdd M' i := Fin.ext rfl
    simp only [wordTake, this, Fin.append_left]
  · rw [Fin.append_right]
    have : Fin.castLE hk' (Fin.natAdd M i) = Fin.natAdd M (Fin.castLE hk i) := Fin.ext rfl
    simp only [wordTake, this, Fin.append_right]

theorem localRun_append (z : Fin n) {M M' : ℕ} (ω : Fin M → OwnGate root par z) (ω' : Fin M' → OwnGate root par z)
    (D : Finset (Fin n)) :
    localRun root par z (Fin.append ω ω') D = localRun root par z ω' (localRun root par z ω D) := by
  unfold localRun
  rw [← runIn_append, ← List.ofFn_fin_append]
  congr 2
  funext t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

/-- An event of the configuration after `s ≤ M` gates. -/
theorem wordProb_pathOf {z : Fin n} {π : OwnGate root par z → ℝ} (hπ1 : ∑ x, π x = 1) (D₀ : Finset (Fin n))
    (P : Finset (Fin n) → Prop) {M s : ℕ} (hs : s ≤ M) :
    Rqc.wordProb π M {γ | P (pathOf root par z γ D₀ s)} =
      Rqc.wordProb π s {ω | P (localRun root par z ω D₀)} := by
  have h := wordProb_wordTake hπ1 hs (fun ω => P (localRun root par z ω D₀))
  beta_reduce at h
  rw [← h]
  congr 1
  ext γ
  simp only [Set.mem_ofPred_eq, pathOf_eq γ D₀ hs]

/-! ## Being in a set at the end of a run -/

/-- **Being in `Off` at the end.** If `f ≥ 0`, `f ≥ 1` on `Off \ Bad`, and the chain stopped in `Bad` satisfies
`E f(next) ≤ r f + c`, then the probability of ending in `Off` is at most the probability of visiting `Bad` plus
`r ^ W f(s₀) + c ∑_{i < W} r ^ i`. -/
theorem wordProb_off_le {S α : Type*} [Fintype α] {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (step : S → α → S) (Bad Off : Set S) (f : S → ℝ) (hf0 : ∀ s, 0 ≤ f s)
    (hfOff : ∀ s, s ∉ Bad → s ∈ Off → 1 ≤ f s) {r c : ℝ} (hr : 0 ≤ r)
    (hdr : ∀ s, ∑ x, π x * f (stopStep step Bad s x) ≤ r * f s + c) (W : ℕ) (s₀ : S) :
    Rqc.wordProb π W {ω | Rqc.wordRun step s₀ ω ∈ Off} ≤
      Rqc.wordProb π W {ω | Rqc.wordVisits step Bad s₀ ω} + (r ^ W * f s₀ + c * ∑ i ∈ range W, r ^ i) := by
  classical
  have hpt : ∀ ω : Fin W → α, ({ω | Rqc.wordRun step s₀ ω ∈ Off} : Set _).indicator (fun _ => (1 : ℝ)) ω ≤
      ({ω | Rqc.wordVisits step Bad s₀ ω} : Set _).indicator (fun _ => (1 : ℝ)) ω +
        f (Rqc.wordRun (stopStep step Bad) s₀ ω) := by
    intro ω
    have hf := hf0 (Rqc.wordRun (stopStep step Bad) s₀ ω)
    by_cases hv : Rqc.wordVisits step Bad s₀ ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | Rqc.wordVisits step Bad s₀ ω} from hv)]
      have : ({ω | Rqc.wordRun step s₀ ω ∈ Off} : Set _).indicator (fun _ => (1 : ℝ)) ω ≤ 1 :=
        Set.indicator_le_self' (fun _ _ => zero_le_one) ω
      linarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | Rqc.wordVisits step Bad s₀ ω} from hv), zero_add]
      obtain ⟨h1, h2⟩ := wordRun_stopStep_of_not_visits step Bad s₀ ω hv
      rw [h1]
      by_cases ho : Rqc.wordRun step s₀ ω ∈ Off
      · rw [Set.indicator_of_mem (show ω ∈ {ω | Rqc.wordRun step s₀ ω ∈ Off} from ho)]
        exact hfOff _ h2 ho
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | Rqc.wordRun step s₀ ω ∈ Off} from ho)]
        exact hf0 _
  calc Rqc.wordProb π W {ω | Rqc.wordRun step s₀ ω ∈ Off}
      ≤ Rqc.wordEx π W (fun ω => ({ω | Rqc.wordVisits step Bad s₀ ω} : Set _).indicator (fun _ => (1 : ℝ)) ω +
          f (Rqc.wordRun (stopStep step Bad) s₀ ω)) := Rqc.wordEx_mono hπ0 hpt
    _ = Rqc.wordProb π W {ω | Rqc.wordVisits step Bad s₀ ω} +
          Rqc.wordEx π W (fun ω => f (Rqc.wordRun (stopStep step Bad) s₀ ω)) := Rqc.wordEx_add _ _ _ _
    _ ≤ _ := add_le_add le_rfl (Rqc.wordEx_wordRun_drift (stopStep step Bad) hπ0 hπ1 f hr hdr W s₀)

/-! ## The switching chain of a site -/

/-- The configurations with fewer than `K` active children of `z`. -/
def lowSet (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (K : ℕ) : Set (Finset (Fin n)) :=
  {D | starAct root par z D < K}

/-- `1` if at least `K` children of `z` are active and `z` is inactive, else `0`. -/
def offZ (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (K : ℕ) (D : Finset (Fin n)) : ℝ :=
  if starAct root par z D < K then 0 else if z ∈ D then 0 else 1

/-- The rate at which `z` is switched off, per own gate: `2 (1 - p) (d + 1) / E`. -/
def offA (q d : ℕ) (E : ℝ) : ℝ := 2 * (1 - coefP q) * (d + 1) / E

/-- The rate at which `z` is switched on with `K` active children, per own gate: `2 p K / E`. -/
def offB (q K : ℕ) (E : ℝ) : ℝ := 2 * coefP q * K / E

theorem offZ_nonneg (z : Fin n) (K : ℕ) (D : Finset (Fin n)) : 0 ≤ offZ root par z K D := by
  unfold offZ
  split_ifs <;> norm_num

theorem offZ_le_one (z : Fin n) (K : ℕ) (D : Finset (Fin n)) : offZ root par z K D ≤ 1 := by
  unfold offZ
  split_ifs <;> norm_num

theorem offZ_of_mem {z : Fin n} (K : ℕ) {D : Finset (Fin n)} (h : z ∈ D) : offZ root par z K D = 0 := by
  unfold offZ
  split_ifs <;> rfl

/-- A gate on an edge whose owner `o` has `z ∉ {o, par o}` does not move `z`. -/
theorem mem_stepIn_of_not_end {S D : Finset (Fin n)} {e : Edge n} {β : Bool} {o z : Fin n}
    (he : IsOwner root par e o) (hz : z ∈ S) (h1 : z ≠ o) (h2 : z ≠ par o) : z ∈ stepIn S D e β ↔ z ∈ D := by
  rw [mem_stepIn_owner he hz]
  have : ¬(z = o ∨ z = par o) := by tauto
  tauto

theorem sum_ite_mem_le {s t : Finset (Edge n)} (c : ℝ) (hc : 0 ≤ c) :
    ∑ e ∈ s, (if e ∈ t then c else 0) ≤ #t * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  exact_mod_cast card_le_card (fun e he => (mem_filter.1 he).2)

theorem sum_ite_mem_eq {s t : Finset (Edge n)} (hts : t ⊆ s) (c : ℝ) :
    ∑ e ∈ s, (if e ∈ t then c else 0) = #t * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_eq_right.2 hts]

namespace IsDaryTree

/-- The edges incident to `z`: owned by `z` or by a child of `z`. At most `2 (d + 1)` of them. -/
theorem card_incEdges_le (T : IsDaryTree d H root par ht) {z : Fin n} (hz : 1 ≤ ht z) :
    #(treeEdgesIn root par (insert z (daryChildren root par z))) ≤ 2 * (d + 1) := by
  rw [T.card_treeEdgesIn]
  have h1 := card_erase_le (s := insert z (daryChildren root par z)) (a := root)
  have h2 := card_insert_le z (daryChildren root par z)
  rw [T.card_daryChildren hz] at h2
  omega

theorem card_ownEdges_ge (T : IsDaryTree d H root par ht) {z : Fin n} (hz : 2 ≤ ht z) (hd : 1 ≤ d) :
    2 * (d + 1) ≤ #(ownEdges root par z) := by
  show 2 * (d + 1) ≤ #(treeEdgesIn root par (darySub par z))
  rw [T.card_treeEdgesIn]
  have h1 := pred_card_le_card_erase (s := darySub par z) (a := root)
  have h2 : ∑ i ∈ range 3, d ^ i ≤ #(darySub par z) := by
    rw [T.card_darySub z]
    exact sum_le_sum_of_subset (range_subset_range.2 (by omega))
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one] at h2
  have h3 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

/-- **One step of the switching chain.** For `1 ≤ ht z`, in the chain of `z` stopped in `lowSet z K`:
`E offZ(next) ≤ (1 - offA - offB) offZ + offA`. -/
theorem offZ_drift (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {z : Fin n}
    (hz : 1 ≤ ht z) (K : ℕ) (D : Finset (Fin n)) :
    ∑ g, ownW q root par z g * offZ root par z K (stopStep (ownStep root par z) (lowSet root par z K) D g) ≤
      (1 - offA q d #(ownEdges root par z) - offB q K #(ownEdges root par z)) * offZ root par z K D +
        offA q d #(ownEdges root par z) := by
  classical
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  have hE : (0 : ℝ) < #(ownEdges root par z) := by exact_mod_cast (T.ownEdges_nonempty hn z).card_pos
  have ha0 : 0 ≤ offA q d #(ownEdges root par z) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) hE.le
  have hzS : z ∈ darySub par z := mem_darySub_self z
  by_cases hB : D ∈ lowSet root par z K
  · simp only [stopStep_of_mem _ hB]
    rw [← sum_mul, T.sum_ownW hn q z, one_mul]
    have : offZ root par z K D = 0 := by
      have hB' : starAct root par z D < K := hB
      simp [offZ, hB']
    rw [this]
    linarith
  · simp only [stopStep_of_not_mem _ hB]
    have hB' : ¬ starAct root par z D < K := hB
    rw [T.sum_ownW_ownStep hn q z D]
    by_cases hzD : z ∈ D
    · rw [offZ_of_mem K hzD]
      set Inc := treeEdgesIn root par (insert z (daryChildren root par z))
      have hpt : ∀ e ∈ ownEdges root par z, gateDrift q (darySub par z) D (offZ root par z K) e ≤
          if e ∈ Inc then 1 - coefP q else 0 := by
        intro e he
        unfold gateDrift
        rw [offZ_of_mem K hzD, offZ_of_mem K (mem_stepIn_true hzS hzD)]
        by_cases hI : e ∈ Inc
        · rw [ite_eq_left hI]
          have := offZ_le_one (root := root) (par := par) z K (stepIn (darySub par z) D e false)
          nlinarith
        · rw [ite_eq_right hI]
          obtain ⟨o, ho, heo⟩ := mem_treeEdgesIn.1 he
          have hoI : o ∉ insert z (daryChildren root par z) := fun h => hI (mem_treeEdgesIn.2 ⟨o, h, heo⟩)
          have h1 : z ≠ o := fun h => hoI (h ▸ mem_insert_self _ _)
          have h2 : z ≠ par o := fun h => hoI (mem_insert_of_mem (mem_daryChildren.2 ⟨heo.1, h.symm⟩))
          rw [offZ_of_mem K ((mem_stepIn_of_not_end heo hzS h1 h2).2 hzD)]
          norm_num
      have hsum := (sum_le_sum hpt).trans (sum_ite_mem_le (s := ownEdges root par z) (t := Inc) _ (by linarith))
      have hInc : (#Inc : ℝ) ≤ 2 * ((d : ℝ) + 1) := by exact_mod_cast T.card_incEdges_le hz
      have : (∑ e ∈ ownEdges root par z, gateDrift q (darySub par z) D (offZ root par z K) e) /
          (#(ownEdges root par z) : ℝ) ≤ offA q d #(ownEdges root par z) := by
        unfold offA
        rw [div_le_div_iff_of_pos_right hE]
        nlinarith
      linarith
    · have hD1 : offZ root par z K D = 1 := by simp [offZ, hB', hzD]
      rw [hD1]
      set J := (daryChildren root par z).filter fun c => c ∈ D
      set Act := treeEdgesIn root par J
      have hActS : Act ⊆ ownEdges root par z := by
        intro e he
        obtain ⟨o, ho, heo⟩ := mem_treeEdgesIn.1 he
        exact mem_treeEdgesIn.2 ⟨o, child_mem_darySub hzS (mem_filter.1 ho).1, heo⟩
      have hpt : ∀ e ∈ ownEdges root par z, gateDrift q (darySub par z) D (offZ root par z K) e ≤
          if e ∈ Act then -coefP q else 0 := by
        intro e _
        unfold gateDrift
        rw [hD1]
        have hf := offZ_le_one (root := root) (par := par) z K (stepIn (darySub par z) D e false)
        have ht1 := offZ_le_one (root := root) (par := par) z K (stepIn (darySub par z) D e true)
        by_cases hA : e ∈ Act
        · rw [ite_eq_left hA]
          obtain ⟨o, ho, heo⟩ := mem_treeEdgesIn.1 hA
          obtain ⟨hoc, hoD⟩ := mem_filter.1 ho
          have hpo : par o = z := (mem_daryChildren.1 hoc).2
          have hzt : z ∈ stepIn (darySub par z) D e true := by
            rw [mem_stepIn_owner heo hzS]
            left
            refine ⟨⟨?_, Or.inr hpo.symm⟩, rfl⟩
            rw [hpo]
            tauto
          rw [offZ_of_mem K hzt]
          nlinarith
        · rw [ite_eq_right hA]
          nlinarith
      have hsum := (sum_le_sum hpt).trans (le_of_eq (sum_ite_mem_eq hActS (-coefP q)))
      have hJ : #Act = 2 * starAct root par z D := by
        rw [T.card_treeEdgesIn]
        have hr : root ∉ J := fun h => (mem_daryChildren.1 (mem_filter.1 h).1).1 rfl
        rw [erase_eq_of_notMem hr]
        rfl
      have hK : (K : ℝ) ≤ starAct root par z D := by exact_mod_cast not_lt.1 hB'
      have hAct : 2 * (K : ℝ) ≤ #Act := by
        rw [hJ]
        push_cast
        linarith
      have hnum : ∑ e ∈ ownEdges root par z, gateDrift q (darySub par z) D (offZ root par z K) e ≤
          -(2 * coefP q * K) := by
        nlinarith [mul_le_mul_of_nonneg_left hAct (by linarith : (0 : ℝ) ≤ coefP q)]
      have : (∑ e ∈ ownEdges root par z, gateDrift q (darySub par z) D (offZ root par z K) e) /
          (#(ownEdges root par z) : ℝ) ≤ -offB q K #(ownEdges root par z) := by
        unfold offB
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hnum hE.le
      linarith

/-- **The window.** For `2 ≤ ht z`, `K ≤ d`, `#(ownEdges z) = 2 W` and `m₀ + W ≤ L`, the probability that `z` is
inactive after `m₀ + W` own gates is at most the sum over the steps `m₀ + s`, `s ≤ W`, of the probability of fewer
than `K` active children, plus `r ^ W + offA ∑_{i < W} r ^ i` with `r = 1 - offA - offB`. -/
theorem off_window_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {z : Fin n}
    (hz : 2 ≤ ht z) (hd : 1 ≤ d) {K : ℕ} (hK : K ≤ d) (D₀ : Finset (Fin n)) {L m₀ W : ℕ}
    (hm : m₀ + W ≤ L) :
    Rqc.wordProb (ownW q root par z) L {γ | z ∉ localRun root par z (wordTake γ (m₀ + W) hm) D₀} ≤
      ∑ s ∈ range (W + 1), Rqc.wordProb (ownW q root par z) L
          {γ | starAct root par z (pathOf root par z γ D₀ (m₀ + s)) < K} +
        ((1 - offA q d #(ownEdges root par z) - offB q K #(ownEdges root par z)) ^ W +
          offA q d #(ownEdges root par z) *
            ∑ i ∈ range W, (1 - offA q d #(ownEdges root par z) - offB q K #(ownEdges root par z)) ^ i) := by
  classical
  have hπ0 := ownW_nonneg q root par z
  have hπ1 := T.sum_ownW hn q z
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  have hE : (0 : ℝ) < #(ownEdges root par z) := by exact_mod_cast (T.ownEdges_nonempty hn z).card_pos
  have hEd : 2 * ((d : ℝ) + 1) ≤ #(ownEdges root par z) := by exact_mod_cast T.card_ownEdges_ge hz hd
  have hKd : (K : ℝ) ≤ d := by exact_mod_cast hK
  have hab : offA q d #(ownEdges root par z) + offB q K #(ownEdges root par z) ≤ 1 := by
    unfold offA offB
    rw [← add_div, div_le_one hE]
    nlinarith [mul_le_mul_of_nonneg_left (show (K : ℝ) ≤ d + 1 by linarith)
      (show (0 : ℝ) ≤ coefP q by linarith)]
  set E : ℝ := ((#(ownEdges root par z) : ℕ) : ℝ) with hEdef
  set r := 1 - offA q d E - offB q K E with hr
  set C := offA q d E * ∑ i ∈ range W, r ^ i with hC
  have hr0 : 0 ≤ r := by linarith
  have hrW : 0 ≤ r ^ W := pow_nonneg hr0 W
  set Vis : Set (Fin (m₀ + W) → OwnGate root par z) :=
    {γ | ∃ s ∈ range (W + 1), starAct root par z (pathOf root par z γ D₀ (m₀ + s)) < K} with hVis
  -- the bound after the first `m₀` letters
  have hinner : ∀ ω : Fin m₀ → OwnGate root par z,
      Rqc.wordEx (ownW q root par z) W (fun ω' =>
          ({ω | z ∉ localRun root par z ω D₀} : Set (Fin (m₀ + W) → OwnGate root par z)).indicator
            (fun _ => (1 : ℝ)) (Fin.append ω ω')) ≤
        Rqc.wordEx (ownW q root par z) W (fun ω' => Vis.indicator (fun _ => (1 : ℝ)) (Fin.append ω ω')) +
          (r ^ W + C) := by
    intro ω
    have h1 : Rqc.wordEx (ownW q root par z) W (fun ω' =>
          ({ω | z ∉ localRun root par z ω D₀} : Set (Fin (m₀ + W) → OwnGate root par z)).indicator
            (fun _ => (1 : ℝ)) (Fin.append ω ω')) =
        Rqc.wordProb (ownW q root par z) W
          {ω' | Rqc.wordRun (ownStep root par z) (localRun root par z ω D₀) ω' ∈ {D | z ∉ D}} := by
      unfold Rqc.wordProb
      congr 1
      funext ω'
      refine indicator_one_congr ?_
      simp only [Set.mem_ofPred_eq, wordRun_ownStep, localRun_append]
    have h2 : Rqc.wordEx (ownW q root par z) W (fun ω' => Vis.indicator (fun _ => (1 : ℝ)) (Fin.append ω ω')) =
        Rqc.wordProb (ownW q root par z) W
          {ω' | Rqc.wordVisits (ownStep root par z) (lowSet root par z K) (localRun root par z ω D₀) ω'} := by
      unfold Rqc.wordProb
      congr 1
      funext ω'
      refine indicator_one_congr ?_
      rw [hVis]
      simp only [Set.mem_ofPred_eq, wordVisits_ownStep_iff, mem_range]
      constructor
      · rintro ⟨s, hs, h⟩
        have hsW : s ≤ W := by omega
        refine ⟨s, hsW, ?_⟩
        show starAct root par z (localRun root par z (wordTake ω' s hsW) (localRun root par z ω D₀)) < K
        rw [← localRun_append, ← wordTake_append (k := s) ω ω' hsW (by omega), ← pathOf_eq]
        exact h
      · rintro ⟨s, hs, h⟩
        refine ⟨s, by omega, ?_⟩
        have h' : starAct root par z (localRun root par z (wordTake ω' s hs) (localRun root par z ω D₀)) < K := h
        rw [← localRun_append, ← wordTake_append (k := s) ω ω' hs (by omega), ← pathOf_eq] at h'
        exact h'
    rw [h1, h2]
    have hoff := wordProb_off_le hπ0 hπ1 (ownStep root par z) (lowSet root par z K) {D | z ∉ D}
      (offZ root par z K) (offZ_nonneg z K)
      (fun D hD hzD => by
        have hD' : ¬ starAct root par z D < K := hD
        have hzD' : z ∉ D := hzD
        simp [offZ, hD', hzD'])
      (r := r) (c := offA q d E) hr0 (fun D => T.offZ_drift hn hq (by omega) K D) W (localRun root par z ω D₀)
    have hf1 := offZ_le_one (root := root) (par := par) z K (localRun root par z ω D₀)
    have : r ^ W * offZ root par z K (localRun root par z ω D₀) ≤ r ^ W := mul_le_of_le_one_right hrW hf1
    linarith
  have hsplit : Rqc.wordProb (ownW q root par z) (m₀ + W) {ω | z ∉ localRun root par z ω D₀} ≤
      Rqc.wordProb (ownW q root par z) (m₀ + W) Vis + (r ^ W + C) := by
    unfold Rqc.wordProb
    rw [Rqc.wordEx_append (ownW q root par z) m₀ W
        (({ω | z ∉ localRun root par z ω D₀} : Set (Fin (m₀ + W) → OwnGate root par z)).indicator
          (fun _ => (1 : ℝ))),
      Rqc.wordEx_append (ownW q root par z) m₀ W (Vis.indicator (fun _ => (1 : ℝ)))]
    refine (Rqc.wordEx_mono hπ0 hinner).trans (le_of_eq ?_)
    rw [Rqc.wordEx_add, Rqc.wordEx_const hπ1]
  -- reduce to words of length `m₀ + W`
  have hL := wordProb_wordTake hπ1 hm (fun ω => z ∉ localRun root par z ω D₀)
  beta_reduce at hL
  rw [hL]
  refine hsplit.trans (add_le_add ?_ le_rfl)
  -- union bound over the steps of the window
  have hset : Vis = ⋃ s ∈ range (W + 1), {γ | starAct root par z (pathOf root par z γ D₀ (m₀ + s)) < K} := by
    ext γ
    simp [hVis]
  rw [hset]
  refine (Rqc.wordProb_biUnion_le hπ0 _ _).trans (le_of_eq (sum_congr rfl fun s hs => ?_))
  have hs' : m₀ + s ≤ m₀ + W := by have := mem_range.1 hs; omega
  have e1 := wordProb_pathOf hπ1 D₀ (fun D => starAct root par z D < K) hs'
  have e2 := wordProb_pathOf hπ1 D₀ (fun D => starAct root par z D < K) (hs'.trans hm)
  beta_reduce at e1 e2
  rw [e1, e2]

end IsDaryTree

end StrongDesign
