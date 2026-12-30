import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Merging.CappedRecursion
import Designs.Weak.Relative.HigherMoments.RandomEdges.OneGate
import Results.Weak.Relative.HigherMomentsBoundary

/-!
# Fixed circuits in terms of the boundaries of small sets: `C ((k + log n) / h + log (1/ε))` windows

The proof of `RelWindowsBoundary` (`Results/Weak/Relative/HigherMomentsBoundary.lean`).

## Main results

* `gateWt V p`: the total weight of the gates with the property `p` in a list `V` of gates with weights.
* `GateWeights k h V`: the weights satisfy the conditions of `HasBoundary k h`.
* `JoinsBlocks P e`: the gate `e` does not have both ends in one block of the partition `P`.
* `gatePot V P = Φ(P) + gateWt V (JoinsBlocks P) / 1500`: the potential of the proof, with `Φ = potPhi`, for the list `V` of
  the gates that are still to come.
* `window_claim_weights`: an exponential bound in the potential `gatePot V` before the gates `V` gives the same bound in
  the potential `Φ` after them.
* `mul_restCap_le_gateWt`: `gateWt V (JoinsBlocks P)` is at least `h / 10` times the sum of `min(|A|, m)` over the blocks
  other than a largest one.
* `capGain_window`: so every window has the gain `h / (3 · 10⁹)`, for the potential of its own gates before it and the
  potential of the gates of the next window after it.
* `hasBoundary_of_coversG`: a gate list that contains every edge of a graph with degrees at most `Δ`, in which at least
  `η cutCap k A` edges lead out of every `A`, has boundary at least `η / Δ`.
* `exists_hsN_chanList_le`: the norm bound with the factor `1 + ε` for a circuit with enough windows.
* **`relWindowsBoundary`**.

**Proof idea.** Read the gates of a window from the one that is nearest to the twirls of the blocks. If a gate joins two
blocks of `P` and they merge, then no gate starts to join different blocks. If they split, then the two ends of the gate
become blocks of their own, so only the gates at these two sites can start to join different blocks. Their total weight
is at most `2`, and the decrease of `Φ` pays for it. At the end of the window no gate is left, so the exponent contains
`Φ(P)` only. For the gates `V` of the next window this is `gatePot V P - gateWt V (JoinsBlocks P) / 1500`, and
`gateWt V (JoinsBlocks P)` is at least half of the sum of the weights across the blocks. So the recursion in the number of
copies (`exists_start_of_gain`) applies, with the potential of the next window after every step. One more window removes
the weights from the exponent, and `hsN_partCE_singlesP_le_of_start` gives the partition into single sites; it uses only
that every window is connected.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

variable {n q : ℕ}

/-! ## Gates with weights -/

open Classical in
/-- The total weight of the gates with the property `p` in a list of gates with weights. -/
def gateWt (V : List (Edge n × ℝ)) (p : Edge n → Prop) : ℝ := (V.map fun v => if p v.1 then v.2 else 0).sum

theorem gateWt_nil (p : Edge n → Prop) : gateWt [] p = 0 := rfl

theorem gateWt_cons_pos {v : Edge n × ℝ} {p : Edge n → Prop} (h : p v.1) (V : List (Edge n × ℝ)) :
    gateWt (v :: V) p = v.2 + gateWt V p := by
  rw [gateWt, List.map_cons, List.sum_cons, ite_eq_left h, gateWt]

theorem gateWt_cons_neg {v : Edge n × ℝ} {p : Edge n → Prop} (h : ¬ p v.1) (V : List (Edge n × ℝ)) :
    gateWt (v :: V) p = gateWt V p := by
  rw [gateWt, List.map_cons, List.sum_cons, ite_eq_right h, zero_add, gateWt]

theorem gateWt_append (V V' : List (Edge n × ℝ)) (p : Edge n → Prop) :
    gateWt (V ++ V') p = gateWt V p + gateWt V' p := by
  rw [gateWt, List.map_append, List.sum_append, gateWt, gateWt]

theorem gateWt_reverse (V : List (Edge n × ℝ)) (p : Edge n → Prop) : gateWt V.reverse p = gateWt V p := by
  rw [gateWt, List.map_reverse, List.sum_reverse, gateWt]

/-- Gates of weight `0`. -/
theorem gateWt_zero (l : List (Edge n)) (p : Edge n → Prop) : gateWt (l.map fun e => (e, 0)) p = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons]
    by_cases h : p e
    · rw [gateWt_cons_pos h, ih, add_zero]
    · rw [gateWt_cons_neg h, ih]

theorem gateWt_nonneg {V : List (Edge n × ℝ)} (hV : ∀ v ∈ V, 0 ≤ v.2) (p : Edge n → Prop) : 0 ≤ gateWt V p := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [hV v hv, le_rfl]

theorem gateWt_mono {V : List (Edge n × ℝ)} (hV : ∀ v ∈ V, 0 ≤ v.2) {p p' : Edge n → Prop} (h : ∀ e, p e → p' e) :
    gateWt V p ≤ gateWt V p' := by
  refine List.sum_le_sum fun v hv => ?_
  by_cases hp : p v.1
  · rw [ite_eq_left hp, ite_eq_left (h _ hp)]
  · rw [ite_eq_right hp]
    split_ifs
    exacts [hV v hv, le_rfl]

theorem gateWt_or_le {V : List (Edge n × ℝ)} (hV : ∀ v ∈ V, 0 ≤ v.2) (p p' : Edge n → Prop) :
    gateWt V (fun e => p e ∨ p' e) ≤ gateWt V p + gateWt V p' := by
  rw [gateWt, gateWt, gateWt, ← List.sum_map_add]
  refine List.sum_le_sum fun v hv => ?_
  have h0 := hV v hv
  by_cases hp : p v.1 <;> by_cases hp' : p' v.1 <;> simp [hp, hp', h0]

/-- If the gates with the property `p` have positive weight, then there is one. -/
theorem exists_of_gateWt_pos {V : List (Edge n × ℝ)} {p : Edge n → Prop} (h : 0 < gateWt V p) :
    ∃ e ∈ V.map Prod.fst, p e := by
  by_contra hne
  refine h.ne' (List.sum_eq_zero fun x hx => ?_)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  exact ite_eq_right fun hp => hne ⟨v.1, List.mem_map_of_mem hv, hp⟩

/-- The conditions on the weights in `HasBoundary k h`: they are nonnegative, the gates at every site have total weight
at most `1`, and the gates across every nonempty proper set `A` have total weight at least `h · cutCap k A`. -/
structure GateWeights (k : ℕ) (h : ℝ) (V : List (Edge n × ℝ)) : Prop where
  nonneg : ∀ v ∈ V, 0 ≤ v.2
  site : ∀ x : Fin n, gateWt V (fun e => e.1.1 = x ∨ e.1.2 = x) ≤ 1
  cut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ gateWt V (IsConflict A)

theorem gateWt_ofFn {L : ℕ} (e : Fin L → Edge n) (x : Fin L → ℝ) (p : Edge n → Prop) {_ : DecidablePred p} :
    gateWt (List.ofFn fun i => (e i, x i)) p = ∑ i with p (e i), x i := by
  rw [gateWt, List.map_ofFn, List.sum_ofFn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p (e i) <;> simp [h]

theorem HasBoundary.exists_gateWeights {k : ℕ} {h : ℝ} {W : List (Edge n)}
    (hW : HasBoundary k h W) : ∃ V, GateWeights k h V ∧ V.map Prod.fst = W := by
  obtain ⟨x, h0, h1, h2⟩ := hW
  refine ⟨List.ofFn fun i => (W.get i, x i), ⟨fun v hv => ?_, fun v => ?_, fun A hA hA' => ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact h0 i
  · exact (gateWt_ofFn W.get x fun e => e.1.1 = v ∨ e.1.2 = v).trans_le (h1 v)
  · exact (h2 A hA hA').trans_eq (gateWt_ofFn W.get x (IsConflict A)).symm
  · rw [List.map_ofFn]
    exact List.ofFn_get W

/-- Gates of weight `0` can be added before and after. -/
theorem GateWeights.pad {k : ℕ} {h : ℝ} {V : List (Edge n × ℝ)} (hV : GateWeights k h V) (x y : List (Edge n)) :
    GateWeights k h ((x.map fun e => (e, 0)) ++ (V ++ y.map fun e => (e, 0))) := by
  have h0 : ∀ p, gateWt ((x.map fun e => (e, 0)) ++ (V ++ y.map fun e => (e, 0))) p = gateWt V p := fun p => by
    rw [gateWt_append, gateWt_append, gateWt_zero, gateWt_zero, add_zero, zero_add]
  refine ⟨fun v hv => ?_, fun x => (h0 _).trans_le (hV.site x), fun A hA hA' => (hV.cut A hA hA').trans_eq (h0 _).symm⟩
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hv
    exact le_rfl
  rcases List.mem_append.1 hv with hv | hv
  · exact hV.nonneg v hv
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hv
    exact le_rfl

theorem GateWeights.reverse {k : ℕ} {h : ℝ} {V : List (Edge n × ℝ)} (hV : GateWeights k h V) :
    GateWeights k h V.reverse :=
  ⟨fun v hv => hV.nonneg v (List.mem_reverse.1 hv), fun x => (gateWt_reverse V _).trans_le (hV.site x),
    fun A hA hA' => (hV.cut A hA hA').trans_eq (gateWt_reverse V _).symm⟩

/-- `h ≤ 2`, from the gates at a single site. -/
theorem GateWeights.le_two {k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {h : ℝ} (hh : 0 ≤ h) {V : List (Edge n × ℝ)}
    (hV : GateWeights k h V) : h ≤ 2 := by
  obtain ⟨v, -⟩ : ∃ v : Fin n, v = ⟨0, by omega⟩ := ⟨_, rfl⟩
  have hne : ({v} : Finset (Fin n)) ≠ Finset.univ := by
    intro hu
    have := congrArg Finset.card hu
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
    omega
  have h1 := hV.cut {v} (Finset.singleton_nonempty v) hne
  have h2 := mul_le_mul_of_nonneg_left (half_le_cutCap hk (Finset.singleton_nonempty v) hne) hh
  have h3 : gateWt V (IsConflict {v}) ≤ gateWt V fun e => e.1.1 = v ∨ e.1.2 = v :=
    gateWt_mono hV.nonneg fun e he => by
      rcases he with ⟨h, -⟩ | ⟨-, h⟩
      exacts [Or.inl (Finset.mem_singleton.1 h), Or.inr (Finset.mem_singleton.1 h)]
  linarith only [h1, h2, h3, hV.site v]

/-- The graph of the gates is connected, because gates of positive weight lead out of every nonempty proper set. -/
theorem GateWeights.isWindow {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) {V : List (Edge n × ℝ)}
    (hV : GateWeights k h V) : IsWindow (V.map Prod.fst) := by
  classical
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨0, hn⟩, fun y => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n),
      A = Finset.univ.filter fun y => (gateGraph (V.map Prod.fst)).Reachable ⟨0, hn⟩ y := ⟨_, rfl⟩
  have hmem : ∀ y, y ∈ A ↔ (gateGraph (V.map Prod.fst)).Reachable ⟨0, hn⟩ y := fun y => by simp [hA]
  have hne : A.Nonempty := ⟨_, (hmem _).2 (SimpleGraph.Reachable.refl _)⟩
  by_cases hu : A = Finset.univ
  · exact (hmem y).1 (hu ▸ Finset.mem_univ y)
  have h1 := mul_pos hh (one_half_pos.trans_le (half_le_cutCap hk hne hu))
  obtain ⟨e, he, hc⟩ := exists_of_gateWt_pos (h1.trans_le (hV.cut A hne hu))
  have hadj : (gateGraph (V.map Prod.fst)).Adj e.1.1 e.1.2 := by
    unfold gateGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨e, he, rfl⟩, e.2⟩
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd ((hmem _).2 (((hmem _).1 h1).trans hadj.reachable)) h2
  · exact absurd ((hmem _).2 (((hmem _).1 h2).trans hadj.symm.reachable)) h1

/-! ## Gates between different blocks -/

/-- The gate `e` does not have both ends in one block of `P`. -/
def JoinsBlocks (P : List (Finset (Fin n))) (e : Edge n) : Prop := ¬ ∃ A ∈ P, e.1.1 ∈ A ∧ e.1.2 ∈ A

/-- After a merge no gate starts to join different blocks. -/
theorem joins_merge {A B : Finset (Fin n)} {R : List (Finset (Fin n))} {e : Edge n} (h : JoinsBlocks ((A ∪ B) :: R) e) :
    JoinsBlocks (A :: B :: R) e := by
  rintro ⟨S, hS, hx, hy⟩
  simp only [List.mem_cons] at hS
  rcases hS with rfl | rfl | hS
  · exact h ⟨_, List.mem_cons_self, Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
  · exact h ⟨_, List.mem_cons_self, Finset.mem_union_right _ hx, Finset.mem_union_right _ hy⟩
  · exact h ⟨S, List.mem_cons_of_mem _ hS, hx, hy⟩

/-- After a split at the gate `f` only gates at the ends of `f` can start to join different blocks. -/
theorem joins_split {A B : Finset (Fin n)} {R : List (Finset (Fin n))} {e f : Edge n} (h : JoinsBlocks (splitP f A B R) e) :
    JoinsBlocks (A :: B :: R) e ∨ (e.1.1 = f.1.1 ∨ e.1.2 = f.1.1) ∨ (e.1.1 = f.1.2 ∨ e.1.2 = f.1.2) := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨h1, ha, hb⟩ := hne
  obtain ⟨S, hS, hx, hy⟩ := not_not.1 h1
  simp only [List.mem_cons] at hS
  rcases hS with rfl | rfl | hS
  · exact h ⟨S.erase f.1.1, by simp [splitP], Finset.mem_erase.2 ⟨ha.1, hx⟩, Finset.mem_erase.2 ⟨ha.2, hy⟩⟩
  · exact h ⟨S.erase f.1.2, by simp [splitP], Finset.mem_erase.2 ⟨hb.1, hx⟩, Finset.mem_erase.2 ⟨hb.2, hy⟩⟩
  · exact h ⟨S, by simp [splitP, hS], hx, hy⟩

/-! ## The claim for one window -/

/-- The potential `Φ(P)` plus `1 / 1500` times the weight of the gates of `V` between different blocks of `P`. -/
def gatePot (V : List (Edge n × ℝ)) (P : List (Finset (Fin n))) : ℝ := potPhi P + 1 / 1500 * gateWt V (JoinsBlocks P)

theorem gatePot_nonneg {V : List (Edge n × ℝ)} (hV : ∀ v ∈ V, 0 ≤ v.2) (P : List (Finset (Fin n))) :
    0 ≤ gatePot V P :=
  add_nonneg (iter_potPhi_nonneg P) (mul_nonneg (by norm_num) (gateWt_nonneg hV _))

theorem gatePot_perm (V : List (Edge n × ℝ)) {P P' : List (Finset (Fin n))} (h : P.Perm P') :
    gatePot V P = gatePot V P' := by
  have h1 : (JoinsBlocks P : Edge n → Prop) = JoinsBlocks P' := by
    funext e
    simp only [JoinsBlocks, h.mem_iff]
  rw [gatePot, gatePot, iter_potPhi_perm h, h1]

/-- One gate that joins the blocks `A` and `B`: if at most `s` is added to the exponent for the merged and for the split
partition, with `s ≤ a / 500`, then the bound for the old partition holds without `s`. -/
theorem merge_step_add {a b s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 200000) (hs : s ≤ a / 500) {e : Edge n}
    {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B)
    {x y z : ℝ} (hz : z ≤ mergeP A.card B.card * x + (1 - mergeP A.card B.card) * y)
    (hx : x ≤ Real.exp (b + s + a * potPhi ((A ∪ B) :: R))) (hy : y ≤ Real.exp (b + s + a * potPhi (splitP e A B R))) :
    z ≤ Real.exp (b + a * potPhi (A :: B :: R)) := by
  have hm := exp_potPhi_merge_le hP h₁ h₂ ha ha'
  obtain ⟨hc, hc'⟩ := mergeP_mem A.card B.card
  rw [← sub_nonneg] at hc'
  generalize mergeP A.card B.card = c at *
  rw [Real.exp_add] at hx hy
  have hE := Real.exp_pos (b + s)
  calc z ≤ c * x + (1 - c) * y := hz
    _ ≤ c * (Real.exp (b + s) * Real.exp (a * potPhi ((A ∪ B) :: R))) +
        (1 - c) * (Real.exp (b + s) * Real.exp (a * potPhi (splitP e A B R))) :=
      add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hc')
    _ = Real.exp (b + s) * (c * Real.exp (a * potPhi ((A ∪ B) :: R)) +
        (1 - c) * Real.exp (a * potPhi (splitP e A B R))) := by ring
    _ ≤ Real.exp (b + s) * Real.exp (a * potPhi (A :: B :: R) - a / 500) := mul_le_mul_of_nonneg_left hm hE.le
    _ = Real.exp (b + s + (a * potPhi (A :: B :: R) - a / 500)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith only [hs])

/-- **The claim for one window.** Let the gates of `V` have weights `≥ 0`, with total weight at most `1` at every site.
If `K l P ≤ exp (b + a gatePot V P)` for all partitions `P`, then after the gates of `V` the bound `exp (b + a Φ(P))`
holds. -/
theorem window_claim_weights {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K) {a b : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1 / 200000) {V : List (Edge n × ℝ)} (hV : ∀ v ∈ V, 0 ≤ v.2)
    (hs : ∀ x : Fin n, gateWt V (fun e => e.1.1 = x ∨ e.1.2 = x) ≤ 1) (l : List (Edge n))
    (hl : ∀ P, ValidP P → K l P ≤ Real.exp (b + a * gatePot V P)) :
    ∀ P, ValidP P → K (l ++ V.map Prod.fst) P ≤ Real.exp (b + a * potPhi P) := by
  induction V generalizing l with
  | nil =>
    intro P hP
    have h := hl P hP
    rw [gatePot, gateWt_nil, mul_zero, add_zero] at h
    rwa [List.map_nil, List.append_nil]
  | cons v V ih =>
    obtain ⟨e, c⟩ := v
    have hc : 0 ≤ c := hV (e, c) List.mem_cons_self
    have hV' : ∀ v ∈ V, 0 ≤ v.2 := fun v hv => hV v (List.mem_cons_of_mem _ hv)
    rw [List.map_cons, List.append_cons]
    refine ih hV' (fun x => le_trans ?_ (hs x)) (l ++ [e]) fun P hP => ?_
    · by_cases hx : e.1.1 = x ∨ e.1.2 = x
      · rw [gateWt_cons_pos hx]
        exact le_add_of_nonneg_left hc
      · rw [gateWt_cons_neg hx]
    obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
    obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
    by_cases hAB : A = B
    · subst hAB
      refine (hK.inside l P e A hP hA h₁ h₂).trans ((hl P hP).trans_eq ?_)
      rw [gatePot, gatePot, gateWt_cons_neg fun h => h ⟨A, hA, h₁, h₂⟩]
    · have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
        (List.perm_cons_erase hA).trans
          ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
      generalize (P.erase A).erase B = R at hperm
      have hP' := hP.perm hperm
      rw [hK.perm _ _ _ hP hperm, gatePot_perm V hperm]
      refine le_of_le_of_eq (merge_step_add (b := b + a * (1 / 1500 * gateWt V (JoinsBlocks (A :: B :: R)))) (s := a / 750)
        ha ha' (by linarith only [ha]) hP' h₁ h₂ (hK.merge l e A B R hP' h₁ h₂)
        ((hl _ hP'.merge).trans (Real.exp_le_exp.2 ?_)) ((hl _ (hP'.split h₁ h₂)).trans (Real.exp_le_exp.2 ?_))) ?_
      · have h3 : gateWt ((e, c) :: V) (JoinsBlocks ((A ∪ B) :: R)) ≤ gateWt V (JoinsBlocks (A :: B :: R)) := by
          rw [gateWt_cons_neg fun h => h ⟨_, List.mem_cons_self, Finset.mem_union_left _ h₁,
            Finset.mem_union_right _ h₂⟩]
          exact gateWt_mono hV' fun _ => joins_merge
        rw [gatePot]
        linarith only [mul_le_mul_of_nonneg_left h3 ha, ha]
      · have h3 : gateWt V (JoinsBlocks (splitP e A B R)) ≤ gateWt V (JoinsBlocks (A :: B :: R)) +
            (gateWt V (fun f => f.1.1 = e.1.1 ∨ f.1.2 = e.1.1) + gateWt V fun f => f.1.1 = e.1.2 ∨ f.1.2 = e.1.2) :=
          (gateWt_mono hV' fun _ => joins_split).trans
            ((gateWt_or_le hV' _ _).trans (add_le_add_right (gateWt_or_le hV' _ _) _))
        have h4 : gateWt ((e, c) :: V) (JoinsBlocks (splitP e A B R)) ≤ c + gateWt V (JoinsBlocks (splitP e A B R)) := by
          by_cases h : JoinsBlocks (splitP e A B R) e
          · rw [gateWt_cons_pos h]
          · rw [gateWt_cons_neg h]
            exact le_add_of_nonneg_left hc
        have h5 := hs e.1.1
        rw [gateWt_cons_pos (Or.inl rfl)] at h5
        have h6 := hs e.1.2
        rw [gateWt_cons_pos (Or.inr rfl)] at h6
        have h7 : gateWt ((e, c) :: V) (JoinsBlocks (splitP e A B R)) ≤ gateWt V (JoinsBlocks (A :: B :: R)) + 2 := by
          linarith only [h3, h4, h5, h6, hc]
        rw [gatePot]
        linarith only [mul_le_mul_of_nonneg_left h7 ha]
      · rw [gatePot]
        congr 1
        ring

/-! ## The weight across the blocks -/

/-- The sum over the blocks of the weight across them counts every gate between different blocks at most twice. -/
theorem sum_gateWt_le {V : List (Edge n × ℝ)} (hV : ∀ v ∈ V, 0 ≤ v.2) {P : List (Finset (Fin n))} (hP : ValidP P) :
    ∑ A ∈ P.toFinset.filter (fun A => A ≠ ∅), gateWt V (IsConflict A) ≤ 2 * gateWt V (JoinsBlocks P) := by
  classical
  induction V with
  | nil => simp [gateWt_nil]
  | cons v V ih =>
    have ih := ih fun v hv => hV v (List.mem_cons_of_mem _ hv)
    by_cases h : JoinsBlocks P v.1
    · have h1 : ∀ A : Finset (Fin n), gateWt (v :: V) (IsConflict A) =
          (if IsConflict A v.1 then v.2 else 0) + gateWt V (IsConflict A) := fun A => by
        by_cases hA : IsConflict A v.1
        · rw [gateWt_cons_pos hA, ite_eq_left hA]
        · rw [gateWt_cons_neg hA, ite_eq_right hA, zero_add]
      rw [Finset.sum_congr rfl fun A _ => h1 A, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, gateWt_cons_pos h, mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (hV v List.mem_cons_self)) ih
      have h2 : ((P.toFinset.filter fun A => A ≠ ∅).filter fun A => IsConflict A v.1).card ≤ 2 :=
        (Finset.card_le_card fun A hA => Finset.mem_filter.2 (Finset.mem_filter.1 hA)).trans
          (card_conflictBlocks_le hP v.1)
      exact_mod_cast h2
    · rw [gateWt_cons_neg h]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun A hA => gateWt_cons_neg ?_ V) ih
      obtain ⟨B, hB, h₁, h₂⟩ := not_not.1 h
      exact iter_not_conflict_inside hP hB h₁ h₂ (List.mem_toFinset.1 (Finset.mem_filter.1 hA).1)

/-- The weight of the gates between different blocks is at least `h / 10` times the sum of `min(|A|, m)` over the blocks
other than a largest one. -/
theorem mul_restCap_le_gateWt (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 ≤ h) {V : List (Edge n × ℝ)}
    (hV : GateWeights k h V) {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)} (hB : B ∈ P)
    (hmax : ∀ A ∈ P, A.card ≤ B.card) : h / 10 * restCap (capLen q k) B P ≤ gateWt V (JoinsBlocks P) := by
  have h1 := mul_restCap_le_sum hq hk hh (f := fun A => gateWt V (IsConflict A))
    (fun A => gateWt_nonneg hV.nonneg _) hV.cut hP hB hmax
  linarith only [h1, sum_gateWt_le hV.nonneg hP]

/-! ## The channels of a circuit -/

theorem dropChan_chanList (l : List (Edge n)) : DropChan (n := n) (q := q) fun t α _ _ => chanList t 0 α l where
  pos := fun t α _ _ _ hY => posSemidef_chanList t 0 α l hY
  haar := fun t α _ _ Y => haarCE_chanList t 0 α l Y
  drop := fun h t α _ _ Y => dropCopies_chanList h t α l Y

/-- After the gates of `V` the squared norms have a bound without the weights of these gates. -/
theorem hsN_window_le (hq : 2 ≤ q) {t : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {V : List (Edge n × ℝ)} (hV : ∀ v ∈ V, 0 ≤ v.2)
    (hs : ∀ x : Fin n, gateWt V (fun e => e.1.1 = x ∨ e.1.2 = x) ≤ 1) (l : List (Edge n)) {b N : ℝ} (hN : 0 < N)
    (hl : ∀ P, ValidP P → hsN (partCE t α P (chanList t 0 α l Y)) ≤ Real.exp (b + 1 / 200000 * gatePot V P) * N)
    {P : List (Finset (Fin n))} (hP : ValidP P) :
    hsN (partCE t α P (chanList t 0 α (l ++ V.map Prod.fst) Y)) ≤ Real.exp (b + 1 / 200000 * potPhi P) * N := by
  have h := window_claim_weights ((mergeRec_procK t α hq Y).affine (inv_nonneg.2 hN.le) 0) (a := 1 / 200000) (b := b)
    (by norm_num) le_rfl hV hs l (fun P hP => by
      rw [add_zero, inv_mul_le_iff₀ hN, mul_comm N]
      exact hl P hP) P hP
  rw [add_zero, inv_mul_le_iff₀ hN, mul_comm N] at h
  exact h

/-- **The gain of one window** with the gates `V`. The potential after the window belongs to the gates `V'` of any other
window whose boundary is at least `h`. -/
theorem capGain_window (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 ≤ h) {V V' : List (Edge n × ℝ)}
    (hV : GateWeights k h V) (hV' : GateWeights k h V') (l : List (Edge n)) :
    CapGain (n := n) (q := q) (capLen q k) (h / (3 * 10 ^ 9)) (fun P => 1 / 200000 * gatePot V P)
      (fun P => 1 / 200000 * gatePot V' P) (fun t α _ _ => chanList t 0 α l)
      fun t α _ _ => chanList t 0 α (l ++ V.map Prod.fst) := by
  intro t α _ _ Y _ b N hN hl P hP B hB hmax
  refine (hsN_window_le hq Y hV.nonneg hV.site l hN hl hP).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
  have h1 := mul_restCap_le_gateWt hq hk hh hV' hP hB hmax
  unfold gatePot
  linarith only [h1]

/-- The weights of consecutive windows: if `u (j + 1)` is `u j` followed by a window for every `j ≤ N`, then the gates
between `u j` and `u (j + 1)` have weights as in `GateWeights`. -/
theorem exists_window_weights {k N : ℕ} {h : ℝ} {u : ℕ → List (Edge n)}
    (hu : ∀ j < N + 1, ∃ W, HasWindowsL W 1 (fun B => ∃ V, GateWeights k h V ∧ V.map Prod.fst = B) ∧
      u (j + 1) = u j ++ W) (j : ℕ) :
    ∃ V, GateWeights k h V ∧ (j ≤ N → u (j + 1) = u j ++ V.map Prod.fst) := by
  obtain ⟨W, hW, hWj⟩ := hu (min j N) (Nat.lt_succ_of_le (Nat.min_le_right j N))
  obtain ⟨x, _, y, ⟨V, hV, rfl⟩, -, rfl⟩ := hasWindowsL_succ.1 hW
  refine ⟨_, hV.pad x y, fun hj => ?_⟩
  rw [min_eq_left hj] at hWj
  rw [hWj, List.map_append, List.map_append, List.map_map, List.map_map]
  simp [Function.comp_def]

/-! ## Windows that contain every edge of a graph -/

theorem ends_of_edgeSym_eq {e f : Edge n} (h : edgeSym f = edgeSym e) :
    (f.1.1 = e.1.1 ∧ f.1.2 = e.1.2) ∨ (f.1.1 = e.1.2 ∧ f.1.2 = e.1.1) := by
  simpa only [edgeSym, Sym2.eq_iff] using h

/-- At most `G.degree v` edges of `G` have an end at `v`. -/
theorem card_incident_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    ((reEdges G).filter fun e => e.1.1 = v ∨ e.1.2 = v).card ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun e => if e.1.1 = v then e.1.2 else e.1.1) ?_ ?_
  · intro e he
    obtain ⟨he, hv⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
    have hadj := (Finset.mem_filter.1 he).2.2
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    dsimp only
    split_ifs with h
    · exact h ▸ hadj
    · exact (hv.resolve_left h) ▸ hadj.symm
  · intro e he e' he' hee
    obtain ⟨he, hv⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
    obtain ⟨he', hv'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he')
    have hlt := (Finset.mem_filter.1 he).2.1
    have hlt' := (Finset.mem_filter.1 he').2.1
    dsimp only at hee
    refine Subtype.ext (Prod.ext ?_ ?_)
    all_goals
      split_ifs at hee with h h'
      all_goals omega

/-- `cutEdges G A` is at most the number of edges of `G` with exactly one end in `A`. -/
theorem cutEdges_le_card_filter (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    cutEdges G A ≤ ((reEdges G).filter (IsConflict A)).card := by
  refine Finset.card_le_card_of_surjOn (fun e : Edge n => if e.1.1 ∈ A then (e.1.1, e.1.2) else (e.1.2, e.1.1)) ?_
  rintro ⟨x, y⟩ hxy
  obtain ⟨h, hadj⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hxy)
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 h
  have hy := Finset.mem_compl.1 hy
  dsimp only at hx hy hadj
  rcases lt_or_gt_of_ne hadj.ne with h | h
  · exact ⟨⟨(x, y), hadj.ne⟩, Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hadj⟩, Or.inl ⟨hx, hy⟩⟩), ite_eq_left hx⟩
  · exact ⟨⟨(y, x), hadj.ne'⟩, Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hadj.symm⟩, Or.inr ⟨hy, hx⟩⟩), ite_eq_right hy⟩

/-- A gate list that contains every edge of a graph with degrees at most `Δ`, in which at least `η · cutCap k A` edges
lead out of every nonempty proper set `A`, has boundary at least `η / Δ`: one gate for every edge gets the weight
`1 / Δ`. -/
theorem hasBoundary_of_coversG {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {k Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) {η : ℝ}
    (hG : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → η * cutCap k A ≤ cutEdges G A) {W : List (Edge n)}
    (hW : CoversG G W) : HasBoundary k (η / Δ) W := by
  classical
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hex : ∀ e : reEdges G, ∃ i : Fin W.length, edgeSym (W.get i) = edgeSym e.1 := fun e => by
    obtain ⟨f, hf, hfe⟩ := hW _ _ (Finset.mem_filter.1 e.2).2.2
    obtain ⟨i, rfl⟩ := List.get_of_mem hf
    exact ⟨i, hfe⟩
  choose f hf using hex
  have hsum : ∀ (p : Edge n → Prop) {_ : DecidablePred p}, (∀ e e', edgeSym e = edgeSym e' → (p e ↔ p e')) →
      ∑ i with p (W.get i), (∑ e : reEdges G, if f e = i then 1 / (Δ : ℝ) else 0) =
        ((reEdges G).filter p).card * (1 / (Δ : ℝ)) := fun p _ hp => by
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter,
      ← Finset.sum_coe_sort (reEdges G)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp _ _ (hf e)]
  refine ⟨fun i => ∑ e : reEdges G, if f e = i then 1 / (Δ : ℝ) else 0,
    fun i => Finset.sum_nonneg fun e _ => ?_, fun v => ?_, fun A hA hA' => ?_⟩
  · split_ifs
    exacts [(one_div_pos.2 hΔ0).le, le_rfl]
  · refine (hsum (fun e => e.1.1 = v ∨ e.1.2 = v) fun e e' h => ?_).trans_le ?_
    · rcases ends_of_edgeSym_eq h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      exact or_comm
    rw [mul_one_div, div_le_one hΔ0]
    exact_mod_cast (card_incident_le G v).trans (hdeg v)
  · rw [hsum (IsConflict A) fun e e' h => by
      rcases ends_of_edgeSym_eq h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [IsConflict, a, b]
      tauto]
    rw [mul_one_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((hG A hA hA').trans (by exact_mod_cast cutEdges_le_card_filter G A)) hΔ0.le

/-! ## The norm bound and the design -/

/-- **The norm bound.** `C ((k + log n) / h + log (1/ε))` windows with boundary at least `h` bring the squared norm of
every positive semidefinite matrix on `t ≤ k` copies within the factor `1 + ε` of its value after the global twirl. -/
theorem exists_hsN_chanList_le (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ (n k N : ℕ) (l : List (Edge n)) (h ε : ℝ),
    4 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 → 0 < h → h ≤ 2 →
    HasWindowsL l N (fun B => ∃ V, GateWeights k h V ∧ V.map Prod.fst = B) →
    C * ((k + Real.log n) / h + Real.log (1 / ε)) ≤ N →
    ∀ t ≤ k, ∀ Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ, Y.PosSemidef →
      hsN (chanList t 0 _ l Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
  obtain ⟨C₁, hC₁, hstart⟩ := exists_start_of_gain hq
  refine ⟨4 * 10 ^ 9 * C₁ + 10 ^ 7, by positivity,
    fun n k N l h ε hn hk hkq hε hε1 hh hh2 hl hN t ht Y hY => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (k + Real.log n) / h := ⟨_, rfl⟩
  have hT2 : k + Real.log n ≤ 2 * T := by
    rw [hT, ← mul_div_assoc, le_div_iff₀ hh]
    have := mul_le_mul_of_nonneg_left hh2 (by linarith only [hk1, hlogn] : 0 ≤ k + Real.log n)
    linarith only [this]
  have hCT : 0 ≤ C₁ * T := mul_nonneg hC₁.le (by linarith only [hT2, hk1, hlogn])
  -- the division of the windows
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = ⌈C₁ * ((k + Real.log n) / (h / (3 * 10 ^ 9)))⌉₊ := ⟨_, rfl⟩
  have e1 : C₁ * ((k + Real.log n) / (h / (3 * 10 ^ 9))) = 3 * 10 ^ 9 * (C₁ * T) := by
    rw [hT]; field_simp
  have hN₁l : C₁ * ((k + Real.log n) / (h / (3 * 10 ^ 9))) ≤ N₁ := by rw [hN₁]; exact Nat.le_ceil _
  have hN₁u : (N₁ : ℝ) ≤ 3 * 10 ^ 9 * (C₁ * T) + 1 := by
    rw [hN₁, e1]; exact (Nat.ceil_lt_add_one (by linarith only [hCT])).le
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ,
    N₂ = ⌈1100000 * ((C₁ * k + 1 + Real.log n + Real.log (1 / ε)) / 1)⌉₊ := ⟨_, rfl⟩
  have hC₁k : 0 ≤ C₁ * k := mul_nonneg hC₁.le (Nat.cast_nonneg k)
  have hN₂l : 1100000 * ((C₁ * k + 1 + Real.log n + Real.log (1 / ε)) / 1) ≤ N₂ := by
    rw [hN₂]; exact Nat.le_ceil _
  have hN₂u : (N₂ : ℝ) ≤ 1100000 * (C₁ * k + 1 + Real.log n + Real.log (1 / ε)) + 1 := by
    rw [hN₂, div_one]
    exact (Nat.ceil_lt_add_one (by linarith only [hC₁k, hlogn, hlε])).le
  have hNN : N₁ + 1 + N₂ ≤ N := by
    have h1 : ((N₁ + 1 + N₂ : ℕ) : ℝ) ≤ N := by
      refine le_trans ?_ hN
      rw [← hT]
      have h2 : C₁ * k ≤ 2 * (C₁ * T) := by
        have := mul_le_mul_of_nonneg_left (by linarith only [hT2, hlogn] : (k : ℝ) ≤ 2 * T) hC₁.le
        linarith only [this]
      have h3 : 0 ≤ C₁ * Real.log (1 / ε) := mul_nonneg hC₁.le hlε
      push_cast
      linarith only [hN₁u, hN₂u, h2, h3, hT2, hk1, hlogn, hlε, hCT]
    exact_mod_cast h1
  obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := hasWindowsL_split (N₁ + 1) N₂ l (hasWindowsL_le hl hNN)
  have hwin : ∀ B : List (Edge n), (∃ V, GateWeights k h V ∧ V.map Prod.fst = B) → IsWindow B := by
    rintro _ ⟨V, hV, rfl⟩
    exact hV.isWindow hk (by omega) hh
  have htouch : ∀ x : Fin n, ∃ e ∈ l₁ ++ l₂, e.1.1 = x ∨ e.1.2 = x := by
    intro x
    have hw : HasWindowsL (l₁ ++ l₂) N IsWindow := hasWindowsL_mono hl hwin
    obtain ⟨i, hi⟩ := StrongDesign.Grid.everyTouched_of (by omega : 2 ≤ n) (l₁ ++ l₂).get
      (by omega : 1 ≤ N) ((hasWindows_get_iff _ N _).2 hw) x
    exact ⟨_, List.get_mem _ _, hi⟩
  rw [← partCE_chanList_singlesP t _ htouch]
  rcases (hsN_nonneg (haarCE t 0 (Fin t → Reg n q) Y)).eq_or_lt with h0 | h0
  · have h1 := hsN_partCE_le_pow (Fin t → Reg n q) (by omega : 1 ≤ q) ht (validP_singlesP n)
      (posSemidef_chanList t 0 _ (l₁ ++ l₂) hY)
    rw [haarCE_chanList, ← h0, mul_zero] at h1
    rw [← h0, mul_zero]
    exact h1
  -- the recursion in the number of copies
  obtain ⟨u, rfl, hu⟩ := exists_window_prefixes (N₁ + 1) l₁ hl₁
  choose V hV hcov using exists_window_weights hu
  have hs1 := hstart n k (capLen q k) N₁ (h / (3 * 10 ^ 9)) (fun j P => 1 / 200000 * gatePot (V j) P)
    (fun j t α _ _ => chanList t 0 α (u j)) hn hk hkq (le_pow_capLen hq k) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith only [hh2])
    (fun j P _ => mul_nonneg (by norm_num) (gatePot_nonneg (hV j).nonneg P)) (fun j => dropChan_chanList (u j))
    (fun j hj => by
      have h1 := capGain_window (q := q) hq hk hh.le (hV j) (hV (j + 1)) (u j)
      rw [← hcov j hj.le] at h1
      exact h1) hN₁l t ht (Fin t → Reg n q) Y hY
  -- one more window, and the last phase
  obtain ⟨v, rfl, hv⟩ := exists_window_prefixes N₂ l₂ hl₂
  have hs2 := fun P hP => hsN_window_le hq Y (hV N₁).nonneg (hV N₁).site (u N₁) h0 hs1 (P := P) hP
  rw [← hcov N₁ le_rfl] at hs2
  refine hsN_partCE_singlesP_le_of_start (N := N₂) hq (by omega) (Y := Y)
    (X := fun j => chanList t 0 (Fin t → Reg n q) (u (N₁ + 1) ++ v j) Y)
    (fun j => posSemidef_chanList t 0 _ _ hY) (fun j => haarCE_chanList t 0 _ _ Y) hC₁k one_pos le_rfl hε hε1
    (fun P hP => ?_) (fun j hj => ?_) hN₂l
  · -- the gates of `v 0` get the weight `0`
    have h1 := hsN_window_le hq Y (V := (v 0).map fun e => (e, 0)) (fun w hw => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hw
      exact le_rfl) (fun x => (gateWt_zero _ _).trans_le zero_le_one) (u (N₁ + 1)) h0 (fun P hP => by
        rw [gatePot, gateWt_zero, mul_zero, add_zero]
        exact hs2 P hP) hP
    rw [List.map_map] at h1
    simpa only [Function.comp_def, List.map_id'] using h1
  obtain ⟨W, hW, hWj⟩ := hv j hj
  have h1 := (mergeRec_procK t (Fin t → Reg n q) hq Y).stepGain (u (N₁ + 1) ++ v j) (hasWindowsL_mono hW hwin)
  rw [List.append_assoc, ← hWj] at h1
  exact h1

/-- **Fixed circuits, in terms of the gates across the boundaries of small sets**: the proof of `RelWindowsBoundary`.
-/
theorem relWindowsBoundary : RelWindowsBoundary := by
  intro q hq
  obtain ⟨C, hC, hmain⟩ := exists_hsN_chanList_le hq
  have hlq := log_q_pos hq
  refine ⟨2 * C + 4 + 56 * 10 ^ 11 * Real.log q, by positivity,
    fun n k L K S h ε hn hk hkq hε hε1 hh hS hK => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hK1 : 1 ≤ K := by
    have h1 := (mul_pos (by positivity : 0 < 2 * C + 4 + 56 * 10 ^ 11 * Real.log q) (add_pos_of_pos_of_nonneg
      (div_pos (by linarith only [hk1, hlogn] : 0 < k + Real.log n) hh) hlε)).trans_le hK
    exact_mod_cast h1
  have hS' : HasWindows S K fun B => ∃ V, GateWeights k h V ∧ V.map Prod.fst = B :=
    hasWindows_mono hS fun _ hB => hB.exists_gateWeights
  obtain ⟨_, _, _, ⟨_, hV, -⟩, -⟩ := hasWindowsL_succ.1 (hasWindowsL_le ((hasWindows_iff S K _).1 hS') hK1)
  have hh2 := hV.le_two hk hn hh.le
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (k + Real.log n) / h := ⟨_, rfl⟩
  have hT2 : k + Real.log n ≤ 2 * T := by
    rw [hT, ← mul_div_assoc, le_div_iff₀ hh]
    have := mul_le_mul_of_nonneg_left hh2 (by linarith only [hk1, hlogn] : 0 ≤ k + Real.log n)
    linarith only [this]
  have hT1 : 1 / 2 ≤ T := by linarith only [hT2, hk1, hlogn]
  have hCTL : 0 ≤ C * (T + Real.log (1 / ε)) := mul_nonneg hC.le (by linarith only [hT1, hlε])
  have hqT : 0 ≤ Real.log q * T := mul_nonneg hlq.le (by linarith only [hT1])
  have hqL : 0 ≤ Real.log q * Real.log (1 / ε) := mul_nonneg hlq.le hlε
  rw [← hT] at hK
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · refine relKDesign q k n L K S ε hq hk hn hε hε1 (hasWindows_mono hS' ?_) (le_trans ?_ hK)
    · rintro _ ⟨V, hV, rfl⟩
      exact hV.isWindow hk (by omega) hh
    have h0 : relCount k n ε ≤ 14 * T + Real.log (1 / ε) :=
      (relCount_le_of_le_three hk (by omega) (by omega) ε).trans (by linarith only [hT2, hlogn, hk1])
    have h1 := mul_le_mul_of_nonneg_left h0 hlq.le
    linarith only [h1, hCTL, hqT, hqL, hT1, hlε]
  refine (isRelativeDesign_circuitLaw_iff (by omega) S k ε).2
    ((forall_relDesignLe_iff_weakRelLe (q := q) S k ε).1 fun t ht => ?_)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈C * (T + Real.log (1 / ε))⌉₊ := ⟨_, rfl⟩
  have ha1 : C * ((k + Real.log n) / h + Real.log (1 / ε)) ≤ a := by rw [ha, ← hT]; exact Nat.le_ceil _
  have ha2 : (a : ℝ) ≤ C * (T + Real.log (1 / ε)) + 1 := by rw [ha]; exact (Nat.ceil_lt_add_one hCTL).le
  have haK : a + a ≤ K := by
    have : ((a + a : ℕ) : ℝ) ≤ K := by
      push_cast
      linarith only [ha2, hK, hT1, hlε, hqT, hqL]
    exact_mod_cast this
  obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := hasWindowsL_split a a _ (hasWindowsL_le ((hasWindows_iff S K _).1 hS') haK)
  refine relDesignLe_of_hsN hl hε.le fun l hmem Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact hmain n k a _ h ε hn4 hk hkq hε hε1 hh hh2 h₁ ha1 t ht Y hY
  · refine hmain n k a _ h ε hn4 hk hkq hε hε1 hh hh2 (hasWindowsL_reverse ?_ h₂) ha1 t ht Y hY
    rintro _ ⟨V, hV, rfl⟩
    exact ⟨V.reverse, hV.reverse, List.map_reverse⟩

end StrongKDesign

end
