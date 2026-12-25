import Misc.Designs.Sharpenings.BrickworkSpeedStatement
import Designs.Graphs.GridDBrick
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Designs.TwoCopies.Criteria.CriteriaProof
import Designs.TwoCopies.Criteria.SameKernel

/-!
# One-dimensional brickwork at the speed of the walls

A wall sits on a bond where the two sides differ. After a brickwork layer the two sites of every fired gate agree, so
every wall is on a bond of the other parity and the next layer hits it. A weighted count of walls therefore contracts
at every layer after the first: by `(q²/z + z)/(q² + 1)` for the voter model (mixed queries) and by `4q/(q+1)²` for
the class process (same-direction queries). No interval structure is used.

## Main results

* `StrongDesign.twoDesignBrickworkLineRate`: any weight `z ∈ [1, q²]`.
* `StrongDesign.twoDesignBrickworkLineSpeed`: depth `L/v + O(√(L log(L/ε)) + log(L/ε))`, `v = (q² − 1)/(q² + 1)`.
-/

open Real Finset BlockEquilibration

noncomputable section

namespace StrongDesign

namespace BrickworkSpeed

variable {n : ℕ}

/-! ## Alternating layer lists -/

/-- A layer of parity `p` on the line: disjoint nearest-neighbour gates, exactly on the bonds `k ≡ p (mod 2)`. -/
structure IsLayer (p : ℕ) (G : List (Edge n)) : Prop where
  pair : G.Pairwise GateDisjoint
  adj : ∀ e ∈ G, e.1.2.val = e.1.1.val + 1
  par : ∀ e ∈ G, e.1.1.val % 2 = p % 2
  full : ∀ k, k + 1 < n → k % 2 = p % 2 → ∃ e ∈ G, e.1.1.val = k

/-- Layers of alternating parity, the first one of parity `p`. -/
def Alt : ℕ → List (List (Edge n)) → Prop
  | _, [] => True
  | p, G :: Gs => IsLayer p G ∧ Alt (p + 1) Gs

theorem gateDisjoint_symm {e f : Edge n} (h : GateDisjoint e f) : GateDisjoint f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem isLayer_reverse {p : ℕ} {G : List (Edge n)} (h : IsLayer p G) : IsLayer p G.reverse where
  pair := List.pairwise_reverse.2 (h.pair.imp fun h => gateDisjoint_symm h)
  adj e he := h.adj e (List.mem_reverse.1 he)
  par e he := h.par e (List.mem_reverse.1 he)
  full k hk hp := by
    obtain ⟨e, he, h'⟩ := h.full k hk hp
    exact ⟨e, List.mem_reverse.2 he, h'⟩

theorem isLayer_congr {p p' : ℕ} {G : List (Edge n)} (h : IsLayer p G) (hp : p % 2 = p' % 2) : IsLayer p' G :=
  ⟨h.pair, h.adj, fun e he => (h.par e he).trans hp, fun k hk hk' => h.full k hk (hk'.trans hp.symm)⟩

theorem alt_congr : ∀ {p p' : ℕ} {Gs : List (List (Edge n))}, Alt p Gs → p % 2 = p' % 2 → Alt p' Gs
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, h, hp => ⟨isLayer_congr h.1 hp, alt_congr h.2 (by omega)⟩

theorem alt_range' (a : ℕ) (M : ℕ → List (Edge n)) (hM : ∀ t, IsLayer (a + t) (M t)) :
    ∀ (T t₀ : ℕ), Alt (a + t₀) ((List.range' t₀ T).map M)
  | 0, _ => trivial
  | T + 1, t₀ => by
    rw [List.range'_succ, List.map_cons]
    exact ⟨hM t₀, alt_range' a M hM T (t₀ + 1)⟩

theorem alt_reverse (a : ℕ) (M : ℕ → List (Edge n)) (hM : ∀ t, IsLayer (a + t) (M t)) :
    ∀ T, Alt (a + T + 1) ((List.range T).map fun t => (M t).reverse).reverse
  | 0 => trivial
  | T + 1 => by
    rw [List.range_succ, List.map_append, List.reverse_append]
    refine ⟨isLayer_congr (isLayer_reverse (hM T)) (by omega), ?_⟩
    exact alt_congr (alt_reverse a M hM T) (by omega)

/-! ## Gates of one layer -/

/-- The bonds of the gates of a layer are distinct. -/
theorem nodup_bonds {G : List (Edge n)} (h : G.Pairwise GateDisjoint) : (G.map fun e => e.1.1.val).Nodup :=
  List.pairwise_map.2 (h.imp fun h he => h.1 (Fin.ext he))

theorem sum_gates_le {G : List (Edge n)} (hG : G.Pairwise GateDisjoint) (hadj : ∀ e ∈ G, e.1.2.val = e.1.1.val + 1)
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (G.map fun e => f e.1.1.val).sum ≤ ∑ k ∈ range (n - 1), f k := by
  have h := List.sum_toFinset f (nodup_bonds hG)
  rw [List.map_map] at h
  change _ = (G.map fun e => f e.1.1.val).sum at h
  rw [← h]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hf k
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
  have := hadj e he
  have := e.1.2.isLt
  exact mem_range.2 (by omega)

/-- If `f` vanishes off the parity of a full layer, the gates of the layer carry all of `f`. -/
theorem sum_gates_eq {p : ℕ} {G : List (Edge n)} (hG : IsLayer p G) (f : ℕ → ℝ)
    (hf : ∀ k, k + 1 < n → k % 2 ≠ p % 2 → f k = 0) :
    (G.map fun e => f e.1.1.val).sum = ∑ k ∈ range (n - 1), f k := by
  have h := List.sum_toFinset f (nodup_bonds hG.pair)
  rw [List.map_map] at h
  change _ = (G.map fun e => f e.1.1.val).sum at h
  rw [← h]
  refine sum_subset (fun k hk => ?_) fun k hk hk' => ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
    have := hG.adj e he
    have := e.1.2.isLt
    exact mem_range.2 (by omega)
  · have hk1 : k + 1 < n := by have := mem_range.1 hk; omega
    refine hf k hk1 fun hp => hk' ?_
    obtain ⟨e, he, rfl⟩ := hG.full k hk1 hp
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩)

/-! ## The voter walls -/

/-- Some element of `D` has index `k`. -/
def Has (D : Finset (Fin n)) (k : ℕ) : Prop := ∃ x ∈ D, x.val = k

instance (D : Finset (Fin n)) (k : ℕ) : Decidable (Has D k) := by unfold Has; infer_instance

theorem has_val (D : Finset (Fin n)) (x : Fin n) : Has D x.val ↔ x ∈ D :=
  ⟨fun ⟨_, hy, h⟩ => Fin.ext h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- Weight of the wall on the bond `k`: `z^(n-1-k)` for a right wall, `z^(k+1)` for a left wall. -/
def wt (z : ℝ) (D : Finset (Fin n)) (k : ℕ) : ℝ :=
  if Has D k ∧ ¬ Has D (k + 1) then z ^ (n - 1 - k) else
    if ¬ Has D k ∧ Has D (k + 1) then z ^ (k + 1) else 0

/-- The wall potential. -/
def pot (z : ℝ) (D : Finset (Fin n)) : ℝ := ∑ k ∈ range (n - 1), wt z D k

theorem wt_nonneg {z : ℝ} (hz : 0 ≤ z) (D : Finset (Fin n)) (k : ℕ) : 0 ≤ wt z D k := by
  unfold wt; split_ifs <;> positivity

theorem pot_nonneg {z : ℝ} (hz : 0 ≤ z) (D : Finset (Fin n)) : 0 ≤ pot z D :=
  sum_nonneg fun k _ => wt_nonneg hz D k

theorem wt_congr {z : ℝ} {D D' : Finset (Fin n)} {k : ℕ} (h0 : Has D' k ↔ Has D k)
    (h1 : Has D' (k + 1) ↔ Has D (k + 1)) : wt z D' k = wt z D k := by
  unfold wt; simp only [h0, h1]

theorem isConflict_iff {e : Edge n} (he : e.1.2.val = e.1.1.val + 1) (D : Finset (Fin n)) :
    IsConflict D e ↔ ¬ (Has D e.1.1.val ↔ Has D (e.1.1.val + 1)) := by
  rw [← he, has_val, has_val]
  unfold IsConflict
  tauto

theorem wt_eq_zero {z : ℝ} {e : Edge n} (he : e.1.2.val = e.1.1.val + 1) {D : Finset (Fin n)}
    (h : ¬ IsConflict D e) : wt z D e.1.1.val = 0 := by
  rw [isConflict_iff he, not_not] at h
  unfold wt
  simp [h]

/-- One conflict: the potential drops by at least `(1 − ρ)` times the weight of the wall, on average. -/
theorem pot_gate {z p : ℝ} (hz : 1 ≤ z) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {e : Edge n}
    (he : e.1.2.val = e.1.1.val + 1) {D : Finset (Fin n)} (hc : IsConflict D e) :
    p * pot z (Coins.step D e true) + (1 - p) * pot z (Coins.step D e false) ≤
      pot z D - (1 - (p / z + (1 - p) * z)) * wt z D e.1.1.val := by
  have hz0 : 0 < z := by linarith
  have hkn : e.1.1.val + 1 < n := he ▸ e.1.2.isLt
  set k := e.1.1.val with hk
  have hkm : k ∈ range (n - 1) := mem_range.2 (by omega)
  have hc' := (isConflict_iff he D).1 hc
  rw [← hk] at hc'
  have hout : ∀ (b : Bool) (j : ℕ), j ≠ k → j ≠ k + 1 → (Has (Coins.step D e b) j ↔ Has D j) := by
    intro b j h1 h2
    refine exists_congr fun x => and_congr_left fun hx => Coins.mem_step_iff b (Or.inr ⟨?_, ?_⟩)
    · rintro rfl; omega
    · rintro rfl; omega
  have hinT : ∀ j, j = k ∨ j = k + 1 → Has (Coins.step D e true) j := by
    rintro j (rfl | rfl)
    · exact (has_val _ _).2 (by rw [Coins.step_true hc]; simp)
    · rw [← he, has_val, Coins.step_true hc]; simp
  have hinF : ∀ j, j = k ∨ j = k + 1 → ¬ Has (Coins.step D e false) j := by
    rintro j (rfl | rfl)
    · rw [hk, has_val, Coins.step_false hc]; simp
    · rw [← he, has_val, Coins.step_false hc]; simp
  have hsame : ∀ (b : Bool) (j : ℕ), j + 1 < k ∨ k + 1 < j → wt z (Coins.step D e b) j = wt z D j :=
    fun b j hj => wt_congr (hout b j (by omega) (by omega)) (hout b (j + 1) (by omega) (by omega))
  have hzero : ∀ b : Bool, wt z (Coins.step D e b) k = 0 := by
    intro b
    have h : Has (Coins.step D e b) k ↔ Has (Coins.step D e b) (k + 1) := by
      cases b
      · exact iff_of_false (hinF _ (Or.inl rfl)) (hinF _ (Or.inr rfl))
      · exact iff_of_true (hinT _ (Or.inl rfl)) (hinT _ (Or.inr rfl))
    unfold wt
    simp [h]
  -- the two outcomes, bond by bond
  have hsum : ∀ (b : Bool) (j₀ : ℕ) (c : ℝ), 0 ≤ c →
      (∀ j, wt z (Coins.step D e b) j ≤
        wt z D j - (if j = k then wt z D k else 0) + (if j = j₀ then c else 0)) →
      pot z (Coins.step D e b) ≤ pot z D - wt z D k + c := by
    intro b j₀ c hc0 h
    refine (sum_le_sum fun j _ => h j).trans ?_
    rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left hkm]
    unfold pot
    split_ifs <;> linarith
  have main : pot z (Coins.step D e true) ≤ pot z D - wt z D k + wt z D k / z ∧
      pot z (Coins.step D e false) ≤ pot z D - wt z D k + z * wt z D k := by
    have hw0 := wt_nonneg (n := n) hz0.le
    by_cases hA : Has D k
    · have hB : ¬ Has D (k + 1) := fun h => hc' (iff_of_true hA h)
      have hwk : wt z D k = z ^ (n - 1 - k) := by unfold wt; rw [ite_eq_left ⟨hA, hB⟩]
      constructor
      · refine hsum true (k + 1) _ (div_nonneg (hw0 D k) hz0.le) fun j => ?_
        rcases lt_trichotomy j k with hj | rfl | hj
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, add_zero]
          refine le_of_eq ?_
          rcases Nat.lt_or_ge (j + 1) k with h | h
          · exact hsame _ _ (Or.inl h)
          · have h' : j + 1 = k := by omega
            exact wt_congr (hout _ _ (by omega) (by omega))
              (by rw [h']; exact iff_of_true (hinT _ (Or.inl rfl)) hA)
        · rw [hzero, ite_eq_left rfl, ite_eq_right (by omega)]; linarith
        · rw [ite_eq_right (by omega), sub_zero]
          rcases eq_or_ne j (k + 1) with rfl | hj'
          · rw [ite_eq_left rfl]
            by_cases h2 : Has D (k + 1 + 1)
            · have : wt z (Coins.step D e true) (k + 1) = 0 := by
                have h' : Has (Coins.step D e true) (k + 1 + 1) := (hout _ _ (by omega) (by omega)).2 h2
                unfold wt
                simp [hinT (k + 1) (Or.inr rfl), h']
              rw [this]
              exact add_nonneg (hw0 D _) (div_nonneg (hw0 D k) hz0.le)
            · have h' : ¬ Has (Coins.step D e true) (k + 1 + 1) := fun h => h2 ((hout _ _ (by omega) (by omega)).1 h)
              have : wt z (Coins.step D e true) (k + 1) = z ^ (n - 1 - (k + 1)) := by
                unfold wt; rw [ite_eq_left ⟨hinT (k + 1) (Or.inr rfl), h'⟩]
              have hpow : z ^ (n - 1 - (k + 1)) = wt z D k / z := by
                rw [hwk, show n - 1 - k = n - 1 - (k + 1) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ hz0.ne']
              rw [this, hpow]
              exact le_add_of_nonneg_left (hw0 D _)
          · rw [ite_eq_right hj', add_zero, hsame _ _ (Or.inr (by omega))]
      · refine hsum false (k - 1) _ (mul_nonneg hz0.le (hw0 D k)) fun j => ?_
        rcases lt_trichotomy j k with hj | rfl | hj
        · rw [ite_eq_right (show j ≠ k by omega), sub_zero]
          rcases Nat.lt_or_ge (j + 1) k with h | h
          · rw [ite_eq_right (show j ≠ k - 1 by omega), add_zero, hsame _ _ (Or.inl h)]
          · have h' : j + 1 = k := by omega
            rw [ite_eq_left (show j = k - 1 by omega)]
            have hnk : ¬ Has (Coins.step D e false) (j + 1) := by rw [h']; exact hinF _ (Or.inl rfl)
            have hj0 := hout false j (by omega) (by omega)
            by_cases h2 : Has D j
            · have : wt z (Coins.step D e false) j = z ^ (n - 1 - j) := by
                unfold wt; rw [ite_eq_left ⟨hj0.2 h2, hnk⟩]
              have hpow : z ^ (n - 1 - j) = z * wt z D k := by
                rw [hwk, ← pow_succ', show n - 1 - j = n - 1 - k + 1 by omega]
              rw [this, hpow]
              exact le_add_of_nonneg_left (hw0 D _)
            · have : wt z (Coins.step D e false) j = 0 := by
                unfold wt; simp [mt hj0.1 h2, hnk]
              rw [this]
              exact add_nonneg (hw0 D _) (mul_nonneg hz0.le (hw0 D k))
        · rw [hzero, ite_eq_left rfl]
          split_ifs <;> linarith [mul_nonneg hz0.le (hw0 D k)]
        · rw [ite_eq_right (show j ≠ k by omega), ite_eq_right (show j ≠ k - 1 by omega), sub_zero, add_zero]
          refine le_of_eq ?_
          rcases eq_or_ne j (k + 1) with rfl | hj'
          · exact wt_congr (iff_of_false (hinF _ (Or.inr rfl)) hB) (hout _ _ (by omega) (by omega))
          · exact hsame _ _ (Or.inr (by omega))
    · have hB : Has D (k + 1) := by
        by_contra h
        exact hc' (iff_of_false hA h)
      have hwk : wt z D k = z ^ (k + 1) := by
        unfold wt; rw [ite_eq_right (fun h => hA h.1), ite_eq_left ⟨hA, hB⟩]
      constructor
      · refine hsum true (k - 1) _ (div_nonneg (hw0 D k) hz0.le) fun j => ?_
        rcases lt_trichotomy j k with hj | rfl | hj
        · rw [ite_eq_right (show j ≠ k by omega), sub_zero]
          rcases Nat.lt_or_ge (j + 1) k with h | h
          · rw [ite_eq_right (show j ≠ k - 1 by omega), add_zero, hsame _ _ (Or.inl h)]
          · have h' : j + 1 = k := by omega
            rw [ite_eq_left (show j = k - 1 by omega)]
            have hnk : Has (Coins.step D e true) (j + 1) := by rw [h']; exact hinT _ (Or.inl rfl)
            have hj0 := hout true j (by omega) (by omega)
            by_cases h2 : Has D j
            · have : wt z (Coins.step D e true) j = 0 := by
                unfold wt; simp [hj0.2 h2, hnk]
              rw [this]
              exact add_nonneg (hw0 D _) (div_nonneg (hw0 D k) hz0.le)
            · have : wt z (Coins.step D e true) j = z ^ (j + 1) := by
                unfold wt; rw [ite_eq_right (fun h => h2 (hj0.1 h.1)), ite_eq_left ⟨mt hj0.1 h2, hnk⟩]
              have hpow : z ^ (j + 1) = wt z D k / z := by
                rw [hwk, h', pow_succ, mul_div_cancel_right₀ _ hz0.ne']
              rw [this, hpow]
              exact le_add_of_nonneg_left (hw0 D _)
        · rw [hzero, ite_eq_left rfl]
          split_ifs <;> linarith [div_nonneg (hw0 D k) hz0.le]
        · rw [ite_eq_right (show j ≠ k by omega), ite_eq_right (show j ≠ k - 1 by omega), sub_zero, add_zero]
          refine le_of_eq ?_
          rcases eq_or_ne j (k + 1) with rfl | hj'
          · exact wt_congr (iff_of_true (hinT _ (Or.inr rfl)) hB) (hout _ _ (by omega) (by omega))
          · exact hsame _ _ (Or.inr (by omega))
      · refine hsum false (k + 1) _ (mul_nonneg hz0.le (hw0 D k)) fun j => ?_
        rcases lt_trichotomy j k with hj | rfl | hj
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, add_zero]
          refine le_of_eq ?_
          rcases Nat.lt_or_ge (j + 1) k with h | h
          · exact hsame _ _ (Or.inl h)
          · have h' : j + 1 = k := by omega
            exact wt_congr (hout _ _ (by omega) (by omega))
              (by rw [h']; exact iff_of_false (hinF _ (Or.inl rfl)) hA)
        · rw [hzero, ite_eq_left rfl, ite_eq_right (by omega)]; linarith
        · rw [ite_eq_right (by omega), sub_zero]
          rcases eq_or_ne j (k + 1) with rfl | hj'
          · rw [ite_eq_left rfl]
            have hnk := hinF (k + 1) (Or.inr rfl)
            have hj0 := hout false (k + 1 + 1) (by omega) (by omega)
            by_cases h2 : Has D (k + 1 + 1)
            · have : wt z (Coins.step D e false) (k + 1) = z ^ (k + 1 + 1) := by
                unfold wt; rw [ite_eq_right (fun h => hnk h.1), ite_eq_left ⟨hnk, hj0.2 h2⟩]
              have hpow : z ^ (k + 1 + 1) = z * wt z D k := by rw [hwk, ← pow_succ']
              rw [this, hpow]
              exact le_add_of_nonneg_left (hw0 D _)
            · have : wt z (Coins.step D e false) (k + 1) = 0 := by
                unfold wt; simp [hnk, mt hj0.1 h2]
              rw [this]
              exact add_nonneg (hw0 D _) (mul_nonneg hz0.le (hw0 D k))
          · rw [ite_eq_right hj', add_zero, hsame _ _ (Or.inr (by omega))]
  obtain ⟨hT, hF⟩ := main
  refine (add_le_add (mul_le_mul_of_nonneg_left hT hp0)
    (mul_le_mul_of_nonneg_left hF (sub_nonneg.2 hp1))).trans_eq ?_
  ring

/-- **Layer lemma, voter model.** -/
theorem ex_layer {q : ℕ} {z c : ℝ} (hz : 1 ≤ z) (hc : 0 ≤ c) (R : List (Edge n))
    (F : Finset (Fin n) → ℝ) :
    ∀ (G H : List (Edge n)), (∀ e ∈ G, e.1.2.val = e.1.1.val + 1) → G.Pairwise GateDisjoint →
      (∀ h ∈ H, ∀ g ∈ G, GateDisjoint h g) →
      (∀ D, (∀ e ∈ H ++ G, ¬ IsConflict D e) → Coins.ex q R D F ≤ c * pot z D) →
      ∀ D, (∀ h ∈ H, ¬ IsConflict D h) →
        Coins.ex q (G ++ R) D F ≤
          c * (pot z D - (1 - (coefP q / z + (1 - coefP q) * z)) * (G.map fun e => wt z D e.1.1.val).sum) := by
  intro G
  induction G with
  | nil =>
    intro H _ _ _ hF D hD
    simpa using hF D (by simpa using hD)
  | cons g G ih =>
    intro H hadj hpair hHG hF D hD
    rw [List.pairwise_cons] at hpair
    have hga := hadj g List.mem_cons_self
    have hF' : ∀ D, (∀ e ∈ (H ++ [g]) ++ G, ¬ IsConflict D e) → Coins.ex q R D F ≤ c * pot z D :=
      fun D h => hF D (by simpa using h)
    have hHG' : ∀ h ∈ H ++ [g], ∀ g' ∈ G, GateDisjoint h g' := by
      intro h hh g' hg'
      rcases List.mem_append.1 hh with hh | hh
      · exact hHG h hh g' (List.mem_cons_of_mem _ hg')
      · rw [List.mem_singleton.1 hh]; exact hpair.1 g' hg'
    have IH := ih (H ++ [g]) (fun e he => hadj e (List.mem_cons_of_mem _ he)) hpair.2 hHG' hF'
    rw [List.cons_append, Coins.ex_cons, List.map_cons, List.sum_cons]
    by_cases hcg : IsConflict D g
    swap
    · have hD' : ∀ h ∈ H ++ [g], ¬ IsConflict D h := by
        intro h hh
        rcases List.mem_append.1 hh with hh | hh
        · exact hD h hh
        · rwa [List.mem_singleton.1 hh]
      simp only [Coins.step_of_not_conflict hcg, wt_eq_zero hga hcg, zero_add]
      refine le_trans (le_of_eq ?_) (IH D hD')
      ring
    have hfix : ∀ (b : Bool) (h : Edge n), GateDisjoint h g →
        ((h.1.1 ∈ Coins.step D g b ↔ h.1.1 ∈ D) ∧ (h.1.2 ∈ Coins.step D g b ↔ h.1.2 ∈ D)) := fun b h hd =>
      ⟨Coins.mem_step_iff b (Or.inr ⟨hd.1, hd.2.1⟩), Coins.mem_step_iff b (Or.inr ⟨hd.2.2.1, hd.2.2.2⟩)⟩
    have hD' : ∀ b : Bool, ∀ h ∈ H ++ [g], ¬ IsConflict (Coins.step D g b) h := by
      intro b h hh
      rcases List.mem_append.1 hh with hh | hh
      · have hd := hfix b h (hHG h hh g List.mem_cons_self)
        have := hD h hh
        unfold IsConflict at this ⊢
        rwa [hd.1, hd.2]
      · rw [List.mem_singleton.1 hh]
        unfold IsConflict
        cases b
        · rw [Coins.step_false hcg]; simp
        · rw [Coins.step_true hcg]; simp
    have hS : ∀ b : Bool, (G.map fun e => wt z (Coins.step D g b) e.1.1.val).sum =
        (G.map fun e => wt z D e.1.1.val).sum := by
      intro b
      refine congrArg List.sum (List.map_congr_left fun e he => ?_)
      have hd := hfix b e (gateDisjoint_symm (hpair.1 e he))
      have hea := hadj e (List.mem_cons_of_mem _ he)
      refine wt_congr ?_ ?_
      · rw [has_val, has_val]; exact hd.1
      · rw [← hea, has_val, has_val]; exact hd.2
    have h1 := IH _ (hD' true)
    have h2 := IH _ (hD' false)
    rw [hS] at h1 h2
    have hp0 : 0 ≤ coefP q := Coins.coefP_nonneg q
    have hp1 : 0 ≤ 1 - coefP q := Coins.one_sub_coefP_nonneg q
    have h3 := mul_le_mul_of_nonneg_left (pot_gate (z := z) hz hp0 (Coins.coefP_le_one q) hga hcg) hc
    refine (add_le_add (mul_le_mul_of_nonneg_left h1 hp0) (mul_le_mul_of_nonneg_left h2 hp1)).trans ?_
    linear_combination h3

theorem notAbs_le {z : ℝ} (hz : 1 ≤ z) (D : Finset (Fin n)) : Coins.notAbs D ≤ pot z D / z := by
  have hz0 : 0 < z := by linarith
  unfold Coins.notAbs
  split_ifs with h
  · exact div_nonneg (pot_nonneg hz0.le D) hz0.le
  rw [one_le_div hz0]
  have hex : ∃ k ∈ range (n - 1), ¬ (Has D k ↔ Has D (k + 1)) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k, k < n → (Has D k ↔ Has D 0) := by
      intro k
      induction k with
      | zero => exact fun _ => Iff.rfl
      | succ k ih =>
        intro hk
        exact (hcon k (mem_range.2 (by omega))).symm.trans (ih (by omega))
    refine h ?_
    by_cases h0 : Has D 0
    · exact Or.inr (eq_univ_iff_forall.2 fun x => (has_val D x).1 ((hall _ x.isLt).2 h0))
    · exact Or.inl (eq_empty_of_forall_notMem fun x hx => h0 ((hall _ x.isLt).1 ((has_val D x).2 hx)))
  obtain ⟨k, hk, hne⟩ := hex
  have hk' := mem_range.1 hk
  refine le_trans ?_ (single_le_sum (fun j _ => wt_nonneg hz0.le D j) hk)
  unfold wt
  by_cases hA : Has D k
  · have hB : ¬ Has D (k + 1) := fun hB => hne (iff_of_true hA hB)
    rw [ite_eq_left ⟨hA, hB⟩]
    exact le_self_pow₀ hz (by omega)
  · have hB : Has D (k + 1) := by
      by_contra hB
      exact hne (iff_of_false hA hB)
    rw [ite_eq_right (fun h => hA h.1), ite_eq_left ⟨hA, hB⟩]
    exact le_self_pow₀ hz (by omega)

/-- The voter rate `p/z + (1 − p) z` is `wallRate q z`. -/
theorem coefP_rate (q : ℕ) {z : ℝ} (hz : z ≠ 0) :
    coefP q / z + (1 - coefP q) * z = wallRate q z := by
  have : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  unfold coefP wallRate
  field_simp
  ring

theorem wallRate_nonneg (q : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ wallRate q z := by
  unfold wallRate; positivity

theorem wallRate_le_one {q : ℕ} {z : ℝ} (hz : 1 ≤ z) (hzq : z ≤ (q : ℝ) ^ 2) : wallRate q z ≤ 1 := by
  have hz0 : 0 < z := by linarith
  unfold wallRate
  rw [div_le_one (by positivity), div_add' _ _ _ hz0.ne', div_le_iff₀ hz0]
  nlinarith only [mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hzq)]

/-- Every layer of an alternating list whose walls are all on its bonds contracts the potential by `wallRate`. -/
theorem ex_alt {q : ℕ} {z : ℝ} (hz : 1 ≤ z) :
    ∀ (Ls : List (List (Edge n))) (p : ℕ), Alt p Ls → ∀ D,
      (∀ k, k + 1 < n → k % 2 ≠ p % 2 → wt z D k = 0) →
      Coins.ex q Ls.flatten D Coins.notAbs ≤ wallRate q z ^ Ls.length * pot z D / z := by
  have hz0 : 0 < z := by linarith
  have hr := wallRate_nonneg q hz0.le
  intro Ls
  induction Ls with
  | nil =>
    intro p _ D _
    simpa using notAbs_le hz D
  | cons G Gs ih =>
    intro p h D hD
    have hc : 0 ≤ wallRate q z ^ Gs.length / z := div_nonneg (pow_nonneg hr _) hz0.le
    have key : ∀ D', (∀ e ∈ ([] : List (Edge n)) ++ G, ¬ IsConflict D' e) →
        Coins.ex q Gs.flatten D' Coins.notAbs ≤ wallRate q z ^ Gs.length / z * pot z D' := by
      intro D' h'
      refine (ih (p + 1) h.2 D' fun k hk hp => ?_).trans_eq (by ring)
      obtain ⟨e, he, rfl⟩ := h.1.full k hk (by omega)
      exact wt_eq_zero (h.1.adj e he) (h' e (by simpa using he))
    have := ex_layer (q := q) hz hc Gs.flatten Coins.notAbs G [] h.1.adj h.1.pair (by simp) key D (by simp)
    rw [List.flatten_cons]
    refine this.trans_eq ?_
    rw [sum_gates_eq h.1 (wt z D) hD, coefP_rate q hz0.ne', List.length_cons, pow_succ]
    unfold pot
    ring

/-- The whole circuit from any set: the first layer gives no decay, every later one the factor `wallRate`. -/
theorem ex_circuit {q : ℕ} {z : ℝ} (hz : 1 ≤ z) (hzq : z ≤ (q : ℝ) ^ 2) {G : List (Edge n)}
    {Gs : List (List (Edge n))} {p : ℕ} (h : Alt p (G :: Gs)) (D : Finset (Fin n)) :
    Coins.ex q (G :: Gs).flatten D Coins.notAbs ≤ wallRate q z ^ Gs.length * pot z D / z := by
  have hz0 : 0 < z := by linarith
  have hr := wallRate_nonneg q hz0.le
  have hc : 0 ≤ wallRate q z ^ Gs.length / z := div_nonneg (pow_nonneg hr _) hz0.le
  have key : ∀ D', (∀ e ∈ ([] : List (Edge n)) ++ G, ¬ IsConflict D' e) →
      Coins.ex q Gs.flatten D' Coins.notAbs ≤ wallRate q z ^ Gs.length / z * pot z D' := by
    intro D' h'
    refine (ex_alt hz Gs (p + 1) h.2 D' fun k hk hp => ?_).trans_eq (by ring)
    obtain ⟨e, he, rfl⟩ := h.1.full k hk (by omega)
    exact wt_eq_zero (h.1.adj e he) (h' e (by simpa using he))
  have := ex_layer (q := q) hz hc Gs.flatten Coins.notAbs G [] h.1.adj h.1.pair (by simp) key D (by simp)
  rw [List.flatten_cons]
  refine this.trans ?_
  have hsum : 0 ≤ (G.map fun e => wt z D e.1.1.val).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      exact wt_nonneg hz0.le _ _
  rw [coefP_rate q hz0.ne']
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg
    (sub_nonneg.2 (wallRate_le_one hz hzq)) hsum)) hc).trans_eq (by ring)

theorem wt_singleton (z : ℝ) (y : Fin n) (k : ℕ) :
    wt z {y} k = (if y.val = k then z ^ (n - 1 - k) else 0) + (if y.val = k + 1 then z ^ (k + 1) else 0) := by
  have h : ∀ j, Has {y} j ↔ y.val = j := fun j => by simp [Has]
  unfold wt
  simp only [h]
  by_cases h1 : y.val = k
  · simp [h1]
  · by_cases h2 : y.val = k + 1 <;> simp [h2]

theorem sum_pot_singleton (z : ℝ) :
    ∑ y : Fin n, pot z {y} = 2 * z * ∑ j ∈ range (n - 1), z ^ j := by
  have hone : ∀ (j : ℕ) (a : ℝ), j < n → ∑ y : Fin n, (if y.val = j then a else 0) = a := by
    intro j a hj
    rw [sum_eq_single (⟨j, hj⟩ : Fin n)]
    · simp
    · intro y _ hy
      exact ite_eq_right fun h => hy (Fin.ext h)
    · simp
  have hk : ∀ k ∈ range (n - 1), ∑ y : Fin n, wt z {y} k = z * z ^ (n - 1 - 1 - k) + z * z ^ k := by
    intro k hk
    have := mem_range.1 hk
    simp only [wt_singleton]
    rw [sum_add_distrib, hone _ _ (by omega), hone _ _ (by omega), ← pow_succ', ← pow_succ',
      show n - 1 - 1 - k + 1 = n - 1 - k by omega]
  unfold pot
  rw [sum_comm, sum_congr rfl hk, sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_reflect (fun j => z ^ j)]
  ring

/-- Mixed queries: the sum over the starting sites. -/
theorem sum_ex_le {q : ℕ} {z : ℝ} (hz : 1 ≤ z) (hzq : z ≤ (q : ℝ) ^ 2) {G : List (Edge n)}
    {Gs : List (List (Edge n))} {p : ℕ} (h : Alt p (G :: Gs)) :
    ∑ y, Coins.ex q (G :: Gs).flatten {y} Coins.notAbs ≤
      2 * wallRate q z ^ Gs.length * ∑ j ∈ range (n - 1), z ^ j := by
  have hz0 : z ≠ 0 := by positivity
  refine (sum_le_sum fun y _ => ex_circuit hz hzq h {y}).trans_eq ?_
  rw [← sum_div, ← mul_sum, sum_pot_singleton]
  field_simp

/-! ## The walls of a partition -/

theorem moveS_iff (t : Setoid (Fin n)) (u v x y : Fin n) :
    moveS t u v x y ↔ t (relabel u v x) (relabel u v y) := Iff.rfl

theorem relabel_at (u v : Fin n) : relabel u v u = v := Function.update_self _ _ _

theorem relabel_off {u v x : Fin n} (h : x ≠ u) : relabel u v x = x := Function.update_of_ne h _ _

/-- `1` if the partition separates the two sites of the bond `k`. -/
def cut (t : Setoid (Fin n)) (k : ℕ) : ℝ := by
  classical
  exact if h : k + 1 < n then (if t ⟨k, by omega⟩ ⟨k + 1, h⟩ then 0 else 1) else 0

/-- Number of walls. -/
def walls (t : Setoid (Fin n)) : ℝ := ∑ k ∈ range (n - 1), cut t k

theorem cut_nonneg (t : Setoid (Fin n)) (k : ℕ) : 0 ≤ cut t k := by
  unfold cut; split_ifs <;> norm_num

theorem cut_le_one (t : Setoid (Fin n)) (k : ℕ) : cut t k ≤ 1 := by
  unfold cut; split_ifs <;> norm_num

theorem cut_edge {e : Edge n} (he : e.1.2.val = e.1.1.val + 1) (t : Setoid (Fin n)) [Decidable (t e.1.1 e.1.2)] :
    cut t e.1.1.val = if t e.1.1 e.1.2 then 0 else 1 := by
  have h : e.1.1.val + 1 < n := he ▸ e.1.2.isLt
  have h2 : (⟨e.1.1.val + 1, h⟩ : Fin n) = e.1.2 := Fin.ext he.symm
  unfold cut
  rw [dite_eq_left h]
  simp only [Fin.eta, h2]

theorem cut_anti {s t : Setoid (Fin n)} (h : s ≤ t) (k : ℕ) : cut t k ≤ cut s k := by
  unfold cut
  split_ifs with hk h1 h2 h2 <;> try norm_num
  exact h1 (h h2)

/-- A move of one end of a wall removes that wall and creates at most one new one. -/
theorem walls_move {u v : Fin n} {t : Setoid (Fin n)} {k j₀ : ℕ} (hk : k + 1 < n)
    (hu : u.val = k ∨ u.val = k + 1) (hv : v.val = k ∨ v.val = k + 1) (hne : u ≠ v)
    (hj : ∀ j, j ≠ k → (j = u.val ∨ j + 1 = u.val) → j = j₀) (hcut : cut t k = 1) :
    walls (moveS t u v) ≤ walls t := by
  have hkm : k ∈ range (n - 1) := mem_range.2 (by omega)
  have hterm : ∀ j, cut (moveS t u v) j ≤
      cut t j - (if j = k then 1 else 0) + (if j = j₀ then 1 else 0) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      have huv' : moveS t u v u v := by
        rw [moveS_iff, relabel_at, relabel_off hne.symm]
      have h0 : cut (moveS t u v) j = 0 := by
        have hr : moveS t u v ⟨j, by omega⟩ ⟨j + 1, hk⟩ := by
          have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
          rcases hu with hu | hu
          · have h1 : (⟨j, by omega⟩ : Fin n) = u := Fin.ext hu.symm
            have h2 : (⟨j + 1, hk⟩ : Fin n) = v := Fin.ext (show j + 1 = v.val by omega)
            rw [h1, h2]; exact huv'
          · have h1 : (⟨j, by omega⟩ : Fin n) = v := Fin.ext (show j = v.val by omega)
            have h2 : (⟨j + 1, hk⟩ : Fin n) = u := Fin.ext hu.symm
            rw [h1, h2]; exact (moveS t u v).symm' huv'
        unfold cut
        rw [dite_eq_left hk, ite_eq_left hr]
      rw [h0, ite_eq_left rfl, hcut]
      split_ifs <;> norm_num
    · rw [ite_eq_right hjk, sub_zero]
      by_cases h : j = u.val ∨ j + 1 = u.val
      · rw [ite_eq_left (hj j hjk h)]
        linarith [cut_le_one (moveS t u v) j, cut_nonneg t j]
      · rw [not_or] at h
        have heq : cut (moveS t u v) j = cut t j := by
          unfold cut
          split_ifs with hj1 h1 h2 h2 <;> try rfl
          all_goals
            have a : (⟨j, by omega⟩ : Fin n) ≠ u := fun hh => h.1 (congrArg Fin.val hh)
            have b : (⟨j + 1, hj1⟩ : Fin n) ≠ u := fun hh => h.2 (congrArg Fin.val hh)
            rw [moveS_iff, relabel_off a, relabel_off b] at h1
            exact absurd h1 (by simpa using h2)
        rw [heq]
        exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left hkm]
  unfold walls
  split_ifs <;> linarith

/-- **Layer lemma, class process.** -/
theorem sameVal_layer {th c : ℝ} (hth0 : 0 ≤ th) (hth1 : th ≤ 1) (hc : 0 ≤ c) (R : List (Edge n)) :
    ∀ (G H : List (Edge n)), (∀ e ∈ G, e.1.2.val = e.1.1.val + 1) → G.Pairwise GateDisjoint →
      (∀ h ∈ H, ∀ g ∈ G, GateDisjoint h g) →
      (∀ t : Setoid (Fin n), (∀ e ∈ H ++ G, t e.1.1 e.1.2) → sameVal th R t ≤ c * walls t) →
      ∀ t : Setoid (Fin n), (∀ h ∈ H, t h.1.1 h.1.2) →
        sameVal th (G ++ R) t ≤ c * (walls t - (1 - th) * (G.map fun e => cut t e.1.1.val).sum) := by
  classical
  intro G
  induction G with
  | nil =>
    intro H _ _ _ hF t ht
    simpa using hF t (by simpa using ht)
  | cons g G ih =>
    intro H hadj hpair hHG hF t ht
    rw [List.pairwise_cons] at hpair
    have hga := hadj g List.mem_cons_self
    have hGadj : ∀ e ∈ G, e.1.2.val = e.1.1.val + 1 := fun e he => hadj e (List.mem_cons_of_mem _ he)
    have hF' : ∀ t : Setoid (Fin n), (∀ e ∈ (H ++ [g]) ++ G, t e.1.1 e.1.2) → sameVal th R t ≤ c * walls t :=
      fun t h => hF t (by simpa using h)
    have hHG' : ∀ h ∈ H ++ [g], ∀ g' ∈ G, GateDisjoint h g' := by
      intro h hh g' hg'
      rcases List.mem_append.1 hh with hh | hh
      · exact hHG h hh g' (List.mem_cons_of_mem _ hg')
      · rw [List.mem_singleton.1 hh]; exact hpair.1 g' hg'
    have IH := ih (H ++ [g]) hGadj hpair.2 hHG' hF'
    have hrel : ∀ t' : Setoid (Fin n), (∀ h ∈ H, t' h.1.1 h.1.2) → t' g.1.1 g.1.2 →
        ∀ h ∈ H ++ [g], t' h.1.1 h.1.2 := by
      intro t' h1 h2 h hh
      rcases List.mem_append.1 hh with hh | hh
      · exact h1 h hh
      · rwa [List.mem_singleton.1 hh]
    rw [List.cons_append, List.map_cons, List.sum_cons]
    simp only [sameVal]
    by_cases hcg : t g.1.1 g.1.2
    · rw [sup_pairS_eq_self hcg, moveS_eq_self hcg, moveS_eq_self (t.symm' hcg), cut_edge hga, ite_eq_left hcg,
        zero_add]
      refine le_trans (le_of_eq ?_) (IH t (hrel t ht hcg))
      ring
    have hcut : cut t g.1.1.val = 1 := by rw [cut_edge hga, ite_eq_right hcg]
    have hkn : g.1.1.val + 1 < n := hga ▸ g.1.2.isLt
    set M := t ⊔ pairS g.1.1 g.1.2 with hM
    have hMrel : M g.1.1 g.1.2 := pairS_le.1 (le_sup_right : pairS g.1.1 g.1.2 ≤ M)
    have hMt : ∀ h ∈ H ++ [g], M h.1.1 h.1.2 :=
      hrel M (fun h hh => (le_sup_left : t ≤ M) (ht h hh)) hMrel
    -- the two moves keep the other gates of the layer
    have hmv : ∀ (u v : Fin n), (u = g.1.1 ∧ v = g.1.2) ∨ (u = g.1.2 ∧ v = g.1.1) →
        (∀ h : Edge n, GateDisjoint h g → (moveS t u v h.1.1 h.1.2 ↔ t h.1.1 h.1.2)) ∧ moveS t u v u v := by
      intro u v huv
      have hne : u ≠ v := by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact g.2
        · exact g.2.symm
      refine ⟨fun h hd => ?_, by rw [moveS_iff, relabel_at, relabel_off hne.symm]⟩
      have a : h.1.1 ≠ u := by
        rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [hd.1, hd.2.1]
      have b : h.1.2 ≠ u := by
        rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [hd.2.2.1, hd.2.2.2]
      rw [moveS_iff, relabel_off a, relabel_off b]
    have hmove : ∀ (u v : Fin n), (u = g.1.1 ∧ v = g.1.2) ∨ (u = g.1.2 ∧ v = g.1.1) →
        sameVal th (G ++ R) (moveS t u v) ≤
          c * (walls t - (1 - th) * (G.map fun e => cut t e.1.1.val).sum) := by
      intro u v huv
      obtain ⟨hfix, hm⟩ := hmv u v huv
      have hHm : ∀ h ∈ H, moveS t u v h.1.1 h.1.2 := fun h hh =>
        (hfix h (hHG h hh g List.mem_cons_self)).2 (ht h hh)
      have hgm : moveS t u v g.1.1 g.1.2 := by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hm, (moveS t _ _).symm' hm]
      refine (IH _ (hrel _ hHm hgm)).trans (mul_le_mul_of_nonneg_left ?_ hc)
      have hS : (G.map fun e => cut (moveS t u v) e.1.1.val).sum = (G.map fun e => cut t e.1.1.val).sum := by
        refine congrArg List.sum (List.map_congr_left fun e he => ?_)
        rw [cut_edge (hGadj e he), cut_edge (hGadj e he)]
        simp only [hfix e (gateDisjoint_symm (hpair.1 e he))]
      have hw : walls (moveS t u v) ≤ walls t := by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine walls_move (k := g.1.1.val) (j₀ := g.1.1.val - 1) hkn (Or.inl rfl) (Or.inr hga) g.2
            (fun j h1 h2 => by omega) hcut
        · refine walls_move (k := g.1.1.val) (j₀ := g.1.1.val + 1) hkn (Or.inr hga)
            (Or.inl rfl) g.2.symm (fun j h1 h2 => by omega) hcut
      rw [hS]
      exact sub_le_sub_right hw _
    have hmerge : sameVal th (G ++ R) M ≤
        c * (walls t - (1 - th) * (G.map fun e => cut t e.1.1.val).sum - 1) := by
      refine (IH M hMt).trans (mul_le_mul_of_nonneg_left ?_ hc)
      have hle : t ≤ M := le_sup_left
      have h0 : cut M g.1.1.val = 0 := by rw [cut_edge hga, ite_eq_left hMrel]
      have hsum := sum_gates_le (G := g :: G) (List.pairwise_cons.2 hpair) hadj (fun k => cut t k - cut M k)
        fun k => sub_nonneg.2 (cut_anti hle k)
      rw [List.map_cons, List.sum_cons, sum_sub_distrib, hcut, h0, sub_zero] at hsum
      change _ ≤ walls t - walls M at hsum
      have hsub : (G.map fun e => cut t e.1.1.val - cut M e.1.1.val).sum =
          (G.map fun e => cut t e.1.1.val).sum - (G.map fun e => cut M e.1.1.val).sum := by
        have := List.sum_map_add (l := G) (f := fun e => cut t e.1.1.val - cut M e.1.1.val)
          (g := fun e => cut M e.1.1.val)
        simp only [sub_add_cancel] at this
        linarith only [this]
      have hmono : (G.map fun e => cut M e.1.1.val).sum ≤ (G.map fun e => cut t e.1.1.val).sum :=
        List.sum_le_sum fun e _ => cut_anti hle _
      rw [hsub] at hsum
      nlinarith only [hsum, mul_nonneg hth0 (sub_nonneg.2 hmono)]
    have h1 := hmove g.1.1 g.1.2 (Or.inl ⟨rfl, rfl⟩)
    have h2 := hmove g.1.2 g.1.1 (Or.inr ⟨rfl, rfl⟩)
    refine (add_le_add (mul_le_mul_of_nonneg_left hmerge (sub_nonneg.2 hth1))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add h1 h2) two_pos.le) hth0)).trans_eq ?_
    rw [hcut]
    ring

/-- The number of classes other than one is at most the number of walls. -/
theorem numClasses_le_walls (hn : 0 < n) (t : Setoid (Fin n)) : (numClasses t : ℝ) - 1 ≤ walls t := by
  classical
  set z : Fin n := ⟨0, hn⟩ with hz
  have hrep : ∀ c : Quotient t, ∃ x : Fin n, Quotient.mk t x = c ∧ ∀ y, Quotient.mk t y = c → x ≤ y := by
    intro c
    have hne : (univ.filter fun x => Quotient.mk t x = c).Nonempty := by
      obtain ⟨x, hx⟩ := Quotient.exists_rep c
      exact ⟨x, by simpa using hx⟩
    refine ⟨(univ.filter fun x => Quotient.mk t x = c).min' hne, ?_, fun y hy => ?_⟩
    · exact (mem_filter.1 (min'_mem _ hne)).2
    · exact min'_le _ _ (by simpa using hy)
  choose rep hrep hmin using hrep
  have : Fintype (Quotient t) := Fintype.ofFinite _
  set A := (univ : Finset (Quotient t)).erase (Quotient.mk t z) with hA
  set W := (range (n - 1)).filter fun k => cut t k = 1 with hW
  have hpos : ∀ c ∈ A, 0 < (rep c).val := by
    intro c hc
    refine Nat.pos_of_ne_zero fun h => (mem_erase.1 hc).1 ?_
    rw [← hrep c]
    exact congrArg _ (Fin.ext h)
  have hcard : A.card ≤ W.card := by
    refine card_le_card_of_injOn (fun c => (rep c).val - 1) (fun c hc => ?_) fun c hc d hd h => ?_
    · have h0 := hpos c hc
      have hlt := (rep c).isLt
      have hk : (rep c).val - 1 + 1 < n := by omega
      refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (show (rep c).val - 1 < n - 1 by omega), ?_⟩)
      have hsucc : (⟨(rep c).val - 1 + 1, hk⟩ : Fin n) = rep c :=
        Fin.ext (show (rep c).val - 1 + 1 = (rep c).val by omega)
      unfold cut
      rw [dite_eq_left hk, ite_eq_right]
      intro hr
      rw [hsucc] at hr
      have := hmin c _ ((Quotient.sound hr).trans (hrep c))
      have : (rep c).val ≤ (rep c).val - 1 := this
      omega
    · have h1 := hpos c hc
      have h2 := hpos d hd
      have : rep c = rep d := Fin.ext (by simp only at h; omega)
      rw [← hrep c, ← hrep d, this]
  have hAc : A.card + 1 = numClasses t := by
    rw [hA, card_erase_add_one (mem_univ _), card_univ, numClasses, Nat.card_eq_fintype_card]
  have hWc : (W.card : ℝ) ≤ walls t := by
    have : (W.card : ℝ) = ∑ k ∈ W, cut t k := by
      rw [sum_congr rfl fun k hk => (mem_filter.1 hk).2, sum_const, nsmul_eq_mul, mul_one]
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => cut_nonneg t k
  have : (A.card : ℝ) ≤ W.card := by exact_mod_cast hcard
  rw [← hAc]
  push_cast
  linarith only [this, hWc]

theorem sameVal_alt (hn : 0 < n) {th : ℝ} (hth0 : 0 ≤ th) (hth1 : th ≤ 1) :
    ∀ (Ls : List (List (Edge n))) (p : ℕ), Alt p Ls → ∀ t : Setoid (Fin n),
      (∀ k, k + 1 < n → k % 2 ≠ p % 2 → cut t k = 0) →
      sameVal th Ls.flatten t ≤ th ^ Ls.length * walls t := by
  classical
  intro Ls
  induction Ls with
  | nil =>
    intro p _ t _
    simpa [sameVal] using numClasses_le_walls hn t
  | cons G Gs ih =>
    intro p h t ht
    have key : ∀ t' : Setoid (Fin n), (∀ e ∈ ([] : List (Edge n)) ++ G, t' e.1.1 e.1.2) →
        sameVal th Gs.flatten t' ≤ th ^ Gs.length * walls t' := by
      intro t' h'
      refine ih (p + 1) h.2 t' fun k hk hp => ?_
      obtain ⟨e, he, rfl⟩ := h.1.full k hk (by omega)
      rw [cut_edge (h.1.adj e he), ite_eq_left (h' e (by simpa using he))]
    have := sameVal_layer hth0 hth1 (pow_nonneg hth0 _) Gs.flatten G [] h.1.adj h.1.pair (by simp) key t (by simp)
    rw [List.flatten_cons]
    refine this.trans_eq ?_
    rw [sum_gates_eq h.1 (cut t) ht, List.length_cons, pow_succ]
    unfold walls
    ring

/-- Same-direction queries: the value of the whole circuit from the partition into singletons. -/
theorem sameVal_circuit (hn : 0 < n) {th : ℝ} (hth0 : 0 ≤ th) (hth1 : th ≤ 1) {G : List (Edge n)}
    {Gs : List (List (Edge n))} {p : ℕ} (h : Alt p (G :: Gs)) :
    sameVal th (G :: Gs).flatten ⊥ ≤ th ^ Gs.length * ((n - 1 : ℕ) : ℝ) := by
  classical
  have key : ∀ t' : Setoid (Fin n), (∀ e ∈ ([] : List (Edge n)) ++ G, t' e.1.1 e.1.2) →
      sameVal th Gs.flatten t' ≤ th ^ Gs.length * walls t' := by
    intro t' h'
    refine sameVal_alt hn hth0 hth1 Gs (p + 1) h.2 t' fun k hk hp => ?_
    obtain ⟨e, he, rfl⟩ := h.1.full k hk (by omega)
    rw [cut_edge (h.1.adj e he), ite_eq_left (h' e (by simpa using he))]
  have := sameVal_layer hth0 hth1 (pow_nonneg hth0 _) Gs.flatten G [] h.1.adj h.1.pair (by simp) key ⊥ (by simp)
  rw [List.flatten_cons]
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hth0 _))
  have hsum : 0 ≤ (G.map fun e => cut (⊥ : Setoid (Fin n)) e.1.1.val).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      exact cut_nonneg _ _
  have hw : walls (⊥ : Setoid (Fin n)) ≤ ((n - 1 : ℕ) : ℝ) := by
    refine (sum_le_sum fun k _ => cut_le_one _ k).trans_eq ?_
    simp
  exact (sub_le_self _ (mul_nonneg (sub_nonneg.2 hth1) hsum)).trans hw

/-! ## The brickwork -/

theorem isLayer_brickLayer (L : ℕ) (b : Fin 2) : IsLayer b.val (brickLayer L 1 0 b) where
  pair := GridDBrick.brickLayer_pairwise _ _
  adj e he := by
    obtain ⟨x, h, -, rfl⟩ := GridDBrick.mem_brickLayer he
    simp [brickGate]
  par e he := by
    obtain ⟨x, h, hp, rfl⟩ := GridDBrick.mem_brickLayer he
    have hx : x.val < L := lt_of_lt_of_eq x.isLt (pow_one L)
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx] at hp
    change x.val % 2 = b.val % 2
    omega
  full k hk hp := by
    have hkL : k + 1 < L := by simpa using hk
    have hkn : k < L ^ 1 := by omega
    have hd : k / L ^ (0 : Fin 1).val % L = k := by
      simp [Nat.mod_eq_of_lt (show k < L by omega)]
    have hbk : k % 2 = b.val := by have := b.isLt; omega
    refine ⟨brickGate L 1 0 ⟨k, hkn⟩ (by simp only [hd]; exact hkL),
      GridDBrick.brickGate_mem (by simp only [hd]; exact hbk) _, rfl⟩

/-- The brickwork, and its reverse, are alternating lists of layers. -/
theorem brickwork_alt {L T : ℕ} {σ : ℕ → Fin 1 × Fin 2} (hσ : IsBrickOrder 1 σ) (Q : Query) :
    ∃ (p : ℕ) (Ls : List (List (Edge (L ^ 1)))), Alt p Ls ∧ Ls.length = T ∧
      lastSched Q (brickwork L 1 T σ) = Ls.flatten := by
  have h01 : (σ 1).2.val ≠ (σ 0).2.val := by
    intro h
    have hall : ∀ t, (σ t).2.val = (σ 0).2.val := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        match t, ih with
        | 0, _ => rfl
        | 1, _ => exact h
        | t + 2, ih => rw [show σ (t + 2) = σ t from hσ.1 t]; exact ih t (by omega)
    obtain ⟨t, -, ht⟩ := hσ.2 (0, 0)
    obtain ⟨t', -, ht'⟩ := hσ.2 (0, 1)
    have h1 := hall t
    have h2 := hall t'
    rw [ht] at h1
    rw [ht'] at h2
    exact absurd (h1.trans h2.symm) (by decide)
  have hpar : ∀ t, (σ t).2.val % 2 = ((σ 0).2.val + t) % 2 := by
    intro t
    have a := (σ 0).2.isLt
    have b := (σ 1).2.isLt
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      match t, ih with
      | 0, _ => rfl
      | 1, _ => omega
      | t + 2, ih =>
        rw [show σ (t + 2) = σ t from hσ.1 t, ih t (by omega)]
        omega
  set M : ℕ → List (Edge (L ^ 1)) := fun t => brickLayer L 1 (σ t).1 (σ t).2 with hM
  have hlayer : ∀ t, IsLayer ((σ 0).2.val + t) (M t) := by
    intro t
    have h := isLayer_brickLayer L (σ t).2
    rw [hM]
    simp only [Subsingleton.elim (σ t).1 0]
    exact isLayer_congr h (hpar t)
  have hfwd : ∃ (p : ℕ) (Ls : List (List (Edge (L ^ 1)))), Alt p Ls ∧ Ls.length = T ∧
      brickwork L 1 T σ = Ls.flatten := by
    refine ⟨(σ 0).2.val + 0, (List.range T).map M, ?_, by simp, ?_⟩
    · rw [List.range_eq_range']
      exact alt_range' _ M hlayer T 0
    · rw [brickwork, List.flatMap_def]
  have hrev : ∃ (p : ℕ) (Ls : List (List (Edge (L ^ 1)))), Alt p Ls ∧ Ls.length = T ∧
      (brickwork L 1 T σ).reverse = Ls.flatten := by
    refine ⟨(σ 0).2.val + T + 1, ((List.range T).map fun t => (M t).reverse).reverse,
      alt_reverse _ M hlayer T, by simp, ?_⟩
    rw [brickwork, List.flatMap_def, List.reverse_flatten, List.map_map]
    rfl
  cases Q
  · exact hrev
  · exact hfwd
  · exact hfwd
  · exact hrev

end BrickworkSpeed

open BrickworkSpeed

/-- **One-dimensional brickwork**, any weight `z ∈ [1, q²]`. -/
theorem twoDesignBrickworkLineRate : TwoDesignBrickworkLineRate := by
  intro L q T M _ σ S z ε hL hq hT hz hzq hσ hS hmix hsame Q₁ Q₂ α _ _ x
  have hn : 2 ≤ L ^ 1 := by rwa [pow_one]
  have hadv : advantage S Q₁ Q₂ x = advantage (List.ofFn S).get Q₁ Q₂ x :=
    (Boundary.apply_get_ofFn S fun _ R => advantage R Q₁ Q₂ x).symm
  obtain ⟨p, Ls, hAlt, hlen, heq⟩ := brickwork_alt (L := L) (T := T) hσ Q₂
  rw [← hS] at heq
  cases Ls with
  | nil => simp at hlen; omega
  | cons G Gs =>
    have hGs : Gs.length = T - 1 := by simp at hlen; omega
    rw [hadv]
    by_cases hQ : Q₁.forward = Q₂.forward
    · have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have hth1 : 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith only [sq_nonneg ((q : ℝ) - 1)]
      refine (advantage_same_le_sameVal hq hn _ Q₁ Q₂ hQ x).trans ?_
      rw [heq]
      refine (sameVal_circuit (by omega) (by positivity) hth1 hAlt).trans (le_trans (le_of_eq ?_) hsame)
      rw [hGs, pow_one, Nat.cast_sub (by omega), Nat.cast_one]
      ring
    · refine (advantage_mixed_le hq hn _ Q₁ Q₂ hQ x).trans ?_
      rw [heq]
      refine (sum_ex_le hz hzq hAlt).trans (le_trans (le_of_eq ?_) hmix)
      rw [hGs, pow_one]

namespace BrickworkSpeed

/-- `sinh s ≤ s cosh s` and the drift give `cosh s − v sinh s ≤ exp(−vs + s²/2)` for `0 ≤ s ≤ v`. -/
theorem drift_le_exp {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) (hsv : s ≤ v) :
    cosh s - v * sinh s ≤ exp (-(v * s) + s ^ 2 / 2) := by
  have hsinh : ∀ u : ℝ, 0 ≤ u → sinh u ≤ u * cosh u := by
    intro u hu
    have hmono : MonotoneOn (fun x => x * cosh x - sinh x) (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
        (f' := fun x => x * sinh x) (fun x _ => ?_) fun x hx => ?_
      · have h := ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
        refine (h.congr_deriv ?_).hasDerivWithinAt
        simp
      · have hx0 : 0 ≤ x := interior_subset hx
        exact mul_nonneg hx0 (sinh_nonneg_iff.2 hx0)
    have := hmono Set.self_mem_Ici hu hu
    simpa using this
  have hanti : AntitoneOn (fun x => (cosh x - v * sinh x) * exp (v * x - x ^ 2 / 2)) (Set.Icc 0 v) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 v) (by fun_prop)
      (f' := fun x => ((sinh x - x * cosh x) + v * sinh x * (x - v)) * exp (v * x - x ^ 2 / 2))
      (fun x _ => ?_) fun x hx => ?_
    · have h1 := (hasDerivAt_cosh x).sub ((hasDerivAt_sinh x).const_mul v)
      have h2 := (((hasDerivAt_id x).const_mul v).sub (((hasDerivAt_id x).pow 2).div_const 2)).exp
      refine ((h1.mul h2).congr_deriv ?_).hasDerivWithinAt
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      push_cast
      ring
    · have hx' : x ∈ Set.Icc 0 v := interior_subset hx
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
      have h1 := hsinh x hx'.1
      have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv (sinh_nonneg_iff.2 hx'.1)) (sub_nonpos.2 hx'.2)
      linarith only [h1, h2]
  have h := hanti (Set.left_mem_Icc.2 hv) ⟨hs, hsv⟩ hs
  simp only [cosh_zero, sinh_zero, mul_zero, sub_zero, one_mul] at h
  rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num, sub_zero, exp_zero] at h
  rw [show -(v * s) + s ^ 2 / 2 = -(v * s - s ^ 2 / 2) by ring, exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact h

theorem wallRate_exp_le {q : ℕ} (hq : 1 ≤ q) {s : ℝ} (hs : 0 ≤ s) (hsv : s ≤ wallSpeed q) :
    wallRate q (exp s) ≤ exp (-(wallSpeed q * s) + s ^ 2 / 2) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hv : 0 ≤ wallSpeed q := hs.trans hsv
  refine le_trans (le_of_eq ?_) (drift_le_exp hv hs hsv)
  have h1 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h2 := exp_ne_zero s
  unfold wallRate wallSpeed
  rw [cosh_eq, sinh_eq, exp_neg]
  field_simp
  ring

/-- The arithmetic of the explicit depth: `(vm − d)² ≥ 2 m lam` once `m` is past the stated depth. -/
theorem depth_square {v L d m lam : ℝ} (hv : 0 < v) (hL : 0 ≤ L) (hd : d ≤ L) (hlam : 0 ≤ lam)
    (hm : (L + √(2 * L * lam / v) + 2 * lam / v) / v ≤ m) : 2 * m * lam ≤ (v * m - d) ^ 2 := by
  set r := √(2 * L * lam / v) with hr
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * L * lam / v := sq_sqrt (by positivity)
  set b := lam / v with hb
  have hb0 : 0 ≤ b := div_nonneg hlam hv.le
  have hlb : lam = b * v := by rw [hb, div_mul_cancel₀ _ hv.ne']
  have hr2' : r ^ 2 = 2 * L * b := by rw [hr2, hb]; ring
  have h2b : 2 * lam / v = 2 * b := by rw [hb]; ring
  rw [h2b, div_le_iff₀ hv] at hm
  set A := v * m - L with hA
  have hAge : r + 2 * b ≤ A := by rw [hA]; linarith only [hm]
  have hvm : v * m = L + A := by rw [hA]; ring
  have key : 2 * m * lam = 2 * b * (L + A) := by
    rw [hlb, ← hvm]; ring
  have hsq : 2 * b * (L + A) ≤ A ^ 2 := by
    have h1 : r ^ 2 ≤ (A - 2 * b) ^ 2 := pow_le_pow_left₀ hr0 (by linarith only [hAge]) 2
    nlinarith only [h1, hr2', hAge, hr0, hb0, mul_nonneg hb0 (sub_nonneg.2 hAge), mul_nonneg hb0 hr0]
  rw [key]
  refine hsq.trans (pow_le_pow_left₀ (by linarith only [hAge, hr0, hb0]) (by linarith only [hA, hd]) 2)

end BrickworkSpeed

/-- **One-dimensional brickwork**: depth `L/v + O(√(L log(L/ε)) + log(L/ε))`. -/
theorem twoDesignBrickworkLineSpeed : TwoDesignBrickworkLineSpeed := by
  intro L q T M _ σ S ε hL hq hε hε1 hσ hS hmixT hsameT Q₁ Q₂ α _ _ x
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  set v := wallSpeed q with hv
  have hv0 : 0 < v := by
    rw [hv]; unfold wallSpeed
    exact div_pos (by linarith only [hq2]) (by positivity)
  have hv1 : v ≤ 1 := by
    rw [hv]; unfold wallSpeed
    rw [div_le_one (by positivity)]
    linarith only
  set lam := log (2 * L / ε) with hlam
  have hlam0 : 0 < lam := by
    refine log_pos ?_
    rw [lt_div_iff₀ hε]
    linarith only [hL', hε1]
  set m : ℝ := (T : ℝ) - 1 with hm
  set d : ℝ := (L : ℝ) - 1 with hd
  have hm0 : ((L : ℝ) + √(2 * L * lam / v) + 2 * lam / v) / v ≤ m := by rw [hm]; linarith only [hmixT]
  have hLm : (L : ℝ) ≤ v * m := by
    have := (div_le_iff₀ hv0).1 hm0
    have h1 : 0 ≤ 2 * lam / v := div_nonneg (by linarith only [hlam0]) hv0.le
    linarith only [this, h1, sqrt_nonneg (2 * L * lam / v)]
  have hmpos : 0 < m := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith only [hL']) hLm) hv0.le
  have hT : 1 ≤ T := by
    have : (1 : ℝ) < T := by rw [hm] at hmpos; linarith only [hmpos]
    exact_mod_cast this.le
  have hmcast : ((T - 1 : ℕ) : ℝ) = m := by rw [Nat.cast_sub hT, Nat.cast_one]
  set s := v - d / m with hs
  have hd0 : 0 ≤ d := by rw [hd]; linarith only [hL']
  have hsv : s ≤ v := by
    have := div_nonneg hd0 hmpos.le
    linarith only [hs, this]
  have hs0 : 0 ≤ s := by
    have : d / m ≤ v := by
      rw [div_le_iff₀ hmpos]
      linarith only [hLm, hd]
    linarith only [hs, this]
  have hz1 : 1 ≤ exp s := one_le_exp hs0
  have hzq : exp s ≤ (q : ℝ) ^ 2 :=
    ((exp_le_exp.2 (hsv.trans hv1)).trans exp_one_lt_three.le).trans (by linarith only [hq2])
  refine twoDesignBrickworkLineRate L q T M σ S (exp s) ε hL hq hT hz1 hzq hσ hS ?_ ?_ Q₁ Q₂ α x
  · have hr := wallRate_exp_le (q := q) (by omega) hs0 hsv
    have hpow : wallRate q (exp s) ^ (T - 1) ≤ exp (m * (-(v * s) + s ^ 2 / 2)) := by
      rw [← hmcast, exp_nat_mul]
      exact pow_le_pow_left₀ (wallRate_nonneg q (exp_pos s).le) hr _
    have hsum : ∑ j ∈ Finset.range (L - 1), exp s ^ j ≤ d * exp (d * s) := by
      have hcast : ((L - 1 : ℕ) : ℝ) = d := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine (sum_le_sum fun j hj => pow_le_pow_right₀ hz1 (Finset.mem_range.1 hj).le).trans_eq ?_
      rw [sum_const, card_range, nsmul_eq_mul, ← exp_nat_mul, hcast]
    have hsq := depth_square (d := d) (m := m) hv0 (by positivity : (0 : ℝ) ≤ L) (by linarith only [hd]) hlam0.le hm0
    have hexp : m * (-(v * s) + s ^ 2 / 2) + d * s = -((v * m - d) ^ 2 / (2 * m)) := by
      rw [hs]
      have := hmpos.ne'
      field_simp
      ring
    have hle : -((v * m - d) ^ 2 / (2 * m)) ≤ -lam := by
      rw [neg_le_neg_iff, le_div_iff₀ (by linarith only [hmpos])]
      linarith only [hsq]
    have hexplam : exp (-lam) = ε / (2 * L) := by
      rw [exp_neg, hlam, exp_log (by positivity), inv_div]
    calc 2 * wallRate q (exp s) ^ (T - 1) * ∑ j ∈ Finset.range (L - 1), exp s ^ j
        ≤ 2 * exp (m * (-(v * s) + s ^ 2 / 2)) * (d * exp (d * s)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow two_pos.le) hsum
            (sum_nonneg fun j _ => pow_nonneg (exp_pos s).le _) (by positivity)
      _ = 2 * d * exp (m * (-(v * s) + s ^ 2 / 2) + d * s) := by rw [exp_add]; ring
      _ ≤ 2 * L * exp (-lam) := by
          rw [hexp]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hd]) two_pos.le) (exp_le_exp.2 hle)
            (exp_pos _).le (by positivity)
      _ = ε := by
          rw [hexplam]
          field_simp
  · set th : ℝ := 4 * q / ((q : ℝ) + 1) ^ 2 with hth
    have hth0 : 0 < th := by positivity
    set l := log (((q : ℝ) + 1) ^ 2 / (4 * q)) with hl
    have hl0 : 0 < l := by
      refine log_pos ?_
      rw [lt_div_iff₀ (by positivity)]
      nlinarith only [hq']
    have hlth : log th = -l := by rw [hl, hth, ← log_inv, inv_div]
    have h1 : log (L / ε) ≤ m * l := by
      rw [← div_le_iff₀ hl0]
      linarith only [hsameT, hm]
    have h2 : th ^ (T - 1) ≤ ε / L := by
      rw [← log_le_log_iff (pow_pos hth0 _) (by positivity), log_pow, hlth, hmcast,
        show ε / L = (L / ε)⁻¹ by rw [inv_div], log_inv]
      linarith only [h1]
    refine (mul_le_mul (show (L : ℝ) - 1 ≤ L by linarith only) h2 (pow_nonneg hth0.le _)
      (by positivity)).trans_eq ?_
    field_simp

end StrongDesign
