import Misc.Designs.Architectures.AllToAll.RandomLayer.QuenchedK2
import Designs.Strong.Additive.SecondMoments.Matchings.RandomMatchings
import Designs.Graphs.Staircase

/-!
# A deterministic strong 2-design seed on the complete graph, every `n ≥ 2`

The schedule is `M ++ Bw ++ M'`: `M` and `M'` are `L` matching layers each (perfect for even `n`, one site idle
for odd `n`), and `Bw` is `R` path windows of two layers each (the gates `(i, i + 1)` with `i` even, then with `i`
odd). The matching layers are found by averaging (`randomMatchingsAll`): for `L ≥ (4(1 + m₀)/c) log(n³/u)` some
sequence of permutations has `∑_y α_y ≤ u`. Appending gates cannot increase non-absorption (`ex_append_le`), so
`∑_y α_y(S) ≤ ∑_y α_y(M)`, and for the reversed schedule `S^rev = M'^rev ++ ⋯` the same holds with `M'^rev`, which
is chosen to be a list of matching layers.

## Main results

* `completeSeedDepth n q u = 2 ⌈(4(1 + m₀)/c) log(n³/u)⌉ + 2 ⌈sameTypeCount n q u⌉`.
* `exists_completeSeed`: for `n ≥ 2`, `q ≥ 2`, `0 < u ≤ 1` a list of at most `completeSeedDepth n q u` layers of
  pairwise disjoint gates whose schedule has `s_2 ≤ u` and `m ≤ u`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.Coins

variable {n q : ℕ}

/-! ## Appending gates cannot increase non-absorption -/

theorem notAbs_le_one (D : Finset (Fin n)) : notAbs D ≤ 1 := by
  unfold notAbs; split_ifs <;> simp

theorem ex_append_le (q : ℕ) (B B' : List (Edge n)) (V : Finset (Fin n)) :
    ex q (B ++ B') V notAbs ≤ ex q B V notAbs := by
  rw [ex_append]
  refine ex_mono q B V fun D => ?_
  by_cases hD : Absorbed D
  · rw [ex_of_absorbed q B' hD]
  · have h1 : notAbs D = 1 := by simp [notAbs, hD]
    rw [h1]
    exact ex_le_of_le q B' D notAbs_le_one

/-- `α_y` of a gate list, in terms of `ex`. -/
theorem alphaAt_get (q : ℕ) (l : List (Edge n)) (y : Fin n) :
    alphaAt q l.get y = ex q l {y} notAbs := by
  rw [Coins.alphaAt_eq_alphaFrom, alphaFrom_eq_ex, List.ofFn_get]

theorem alphaAt_rev_get (q : ℕ) (l : List (Edge n)) (y : Fin n) :
    alphaAt q (rev l.get) y = ex q l.reverse {y} notAbs := by
  rw [Coins.alphaAt_eq_alphaFrom, alphaFrom_eq_ex]
  have : List.ofFn (rev l.get) = l.reverse := by
    show List.ofFn (fun k => l.get (Fin.rev k)) = _
    rw [ofFn_comp_rev', List.ofFn_get]
  rw [this]

/-! ## Windows: appending at the end -/

theorem hasWindowsL_append {P : List (Edge n) → Prop} (z : List (Edge n)) :
    ∀ (R : ℕ) (l : List (Edge n)), HasWindowsL l R P → HasWindowsL (l ++ z) R P := by
  intro R
  induction R with
  | zero => intro l _; exact hasWindowsL_zero _ _
  | succ R ih =>
    intro l h
    obtain ⟨x, B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 h
    exact hasWindowsL_succ.2 ⟨x, B, y ++ z, hB, ih y hy, by simp only [List.append_assoc]⟩

/-! ## Layers -/

theorem touches_symm {e f : Edge n} (h : Touches e f) : Touches f e := by
  unfold Touches at *
  rcases h with h | h | h | h
  exacts [Or.inl h.symm, Or.inr (Or.inr (Or.inl h.symm)), Or.inr (Or.inl h.symm), Or.inr (Or.inr (Or.inr h.symm))]

theorem not_touches_of_gdisj {e f : Edge n} (h : GDisj e f) : ¬ Touches e f := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rintro (h | h | h | h) <;> contradiction

/-- A layer: pairwise disjoint gates. -/
def IsLayer (l : List (Edge n)) : Prop := l.Pairwise fun e f => ¬ Touches e f

theorem isLayer_reverse {l : List (Edge n)} (h : IsLayer l) : IsLayer l.reverse := by
  unfold IsLayer at *
  rw [List.pairwise_reverse]
  exact h.imp fun {a b} hab hba => hab (touches_symm hba)

theorem isLayer_matchLayer (perm : Equiv.Perm (Fin n)) : IsLayer (matchLayer perm) :=
  (matchLayer_pairwise perm).imp fun h => not_touches_of_gdisj h

/-- The gates `(i, i + 1)` of the path with `i ≡ p (mod 2)`. -/
def seedPathLayer (n p : ℕ) : List (Edge n) :=
  ((List.finRange (n - 1)).filter fun i => i.val % 2 = p).map (stairGate n)

theorem isLayer_pathLayer (n p : ℕ) : IsLayer (seedPathLayer n p) := by
  unfold IsLayer seedPathLayer
  rw [List.pairwise_map]
  have h1 : ((List.finRange (n - 1)).filter fun i => i.val % 2 = p).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hlt => ?_) h1
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
  have hlt' : a.val < b.val := hlt
  intro ht
  simp only [Touches, stairGate, Fin.ext_iff] at ht
  omega

/-- The two path layers together form a window. -/
theorem isWindow_pathLayers (hn : 2 ≤ n) : IsWindow (seedPathLayer n 0 ++ seedPathLayer n 1) := by
  refine (show (gateGraph (stair n)).Connected from stair_isWindow hn).mono ?_
  unfold gateGraph
  apply SimpleGraph.fromEdgeSet_mono
  rintro z ⟨e, he, rfl⟩
  unfold stair at he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
  refine ⟨stairGate n i, ?_, rfl⟩
  rw [List.mem_append]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · left
    exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simp [h]⟩, rfl⟩
  · right
    exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simp [h]⟩, rfl⟩

/-! ## The seed -/

/-- The `L` matching layers of a sequence of permutations. -/
def matchLayers {L : ℕ} (π : Fin L → Equiv.Perm (Fin n)) : List (List (Edge n)) :=
  List.ofFn fun k => matchLayer (π k)

/-- The layers of the seed: `L` matching layers, `R` path windows, `L` matching layers (the last block is the
layer-wise reverse of `matchLayers π'`, so that the reversed schedule starts with `matchLayers π'`). -/
def seedLayers {L : ℕ} (π π' : Fin L → Equiv.Perm (Fin n)) (R : ℕ) : List (List (Edge n)) :=
  matchLayers π ++ (List.replicate R [seedPathLayer n 0, seedPathLayer n 1]).flatten ++
    ((matchLayers π').reverse.map List.reverse)

theorem seedLayers_isLayer {L : ℕ} (π π' : Fin L → Equiv.Perm (Fin n)) (R : ℕ) :
    ∀ l ∈ seedLayers π π' R, IsLayer l := by
  intro l hl
  unfold seedLayers at hl
  rw [List.mem_append, List.mem_append] at hl
  rcases hl with (h | h) | h
  · unfold matchLayers at h
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h
    exact isLayer_matchLayer _
  · obtain ⟨m, hm, hl⟩ := List.mem_flatten.1 h
    obtain ⟨_, rfl⟩ := List.mem_replicate.1 hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact isLayer_pathLayer _ _
    · exact isLayer_pathLayer _ _
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
    rw [List.mem_reverse] at hm
    unfold matchLayers at hm
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hm
    exact isLayer_reverse (isLayer_matchLayer _)

theorem seedLayers_length {L : ℕ} (π π' : Fin L → Equiv.Perm (Fin n)) (R : ℕ) :
    (seedLayers π π' R).length = L + 2 * R + L := by
  unfold seedLayers matchLayers
  simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  ring

theorem flatten_replicate_flatten (a b : List (Edge n)) (R : ℕ) :
    (List.replicate R [a, b]).flatten.flatten = (List.replicate R (a ++ b)).flatten := by
  induction R with
  | zero => simp
  | succ R ih => simp [List.replicate_succ, ih]

/-- The gate list of the seed. -/
theorem seedLayers_flatten {L : ℕ} (π π' : Fin L → Equiv.Perm (Fin n)) (R : ℕ) :
    (seedLayers π π' R).flatten =
      (matchLayers π).flatten ++ ((List.replicate R (seedPathLayer n 0 ++ seedPathLayer n 1)).flatten ++
        (matchLayers π').flatten.reverse) := by
  unfold seedLayers
  rw [List.flatten_append, List.flatten_append, flatten_replicate_flatten, List.append_assoc]
  congr 2
  rw [List.reverse_flatten, List.map_reverse]

theorem seedLayers_flatten_reverse {L : ℕ} (π π' : Fin L → Equiv.Perm (Fin n)) (R : ℕ) :
    (seedLayers π π' R).flatten.reverse =
      (matchLayers π').flatten ++ ((List.replicate R (seedPathLayer n 0 ++ seedPathLayer n 1)).flatten.reverse ++
        (matchLayers π).flatten.reverse) := by
  rw [seedLayers_flatten]
  simp [List.reverse_append]

theorem seedLayers_windows (hn : 2 ≤ n) {L : ℕ} (π π' : Fin L → Equiv.Perm (Fin n)) (R : ℕ) :
    HasWindows (seedLayers π π' R).flatten.get R IsWindow := by
  rw [hasWindows_get_iff, seedLayers_flatten, ← List.append_assoc]
  exact hasWindowsL_append _ R _ (hasWindowsL_prepend _ (hasWindowsL_replicate (isWindow_pathLayers hn) R))

/-! ## Existence of good matching layers by averaging -/

/-- Some sequence of `L` permutations has `∑_y α_y ≤ u`, if the average bound is at most `u`. -/
theorem exists_perms (hq : 2 ≤ q) (hn : 2 ≤ n) (L : ℕ) {u : ℝ}
    (hu : (n : ℝ) ^ 3 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ L ≤ u) :
    ∃ π : Fin L → Equiv.Perm (Fin n),
      ∑ y : Fin n, ex q (matchLayers π).flatten {y} notAbs ≤ u := by
  by_contra hcon
  push Not at hcon
  have hfac : (0 : ℝ) < (n.factorial : ℝ) ^ L := by positivity
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin L → Equiv.Perm (Fin n)))
    (fun π _ => hcon π)
  have hcard : ∑ _π : Fin L → Equiv.Perm (Fin n), u = (n.factorial : ℝ) ^ L * u := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
  rw [hcard, Finset.sum_comm] at hlt
  have hy : ∀ y : Fin n, ∑ π : Fin L → Equiv.Perm (Fin n), ex q (matchLayers π).flatten {y} notAbs ≤
      (n : ℝ) ^ 2 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ L * (n.factorial : ℝ) ^ L := by
    intro y
    have h := randomMatchingsAll n q L {y} hq hn
    rw [div_le_iff₀ hfac] at h
    refine le_of_eq_of_le ?_ h
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [alphaFrom_eq_ex, VProof.ofFn_listSched]
    rfl
  have hs := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Fin n))) => hy y
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hKu : (n : ℝ) ^ 3 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ L * (n.factorial : ℝ) ^ L ≤
      (n.factorial : ℝ) ^ L * u := by
    rw [mul_comm ((n.factorial : ℝ) ^ L) u]
    exact mul_le_mul_of_nonneg_right hu hfac.le
  have : (n : ℝ) * ((n : ℝ) ^ 2 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ L * (n.factorial : ℝ) ^ L) =
      (n : ℝ) ^ 3 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ L * (n.factorial : ℝ) ^ L := by ring
  linarith

/-- The number of matching layers per side: `⌈(4(1 + m₀)/c) log(n³/u)⌉`. -/
def matchLayerCount (n q : ℕ) (u : ℝ) : ℕ :=
  ⌈4 * (1 + m0U q 1) / cU q 1 * Real.log ((n : ℝ) ^ 3 / u)⌉₊

/-- The depth of the complete-graph seed: `2 ⌈(4(1 + m₀)/c) log(n³/u)⌉` matching layers (both ends together) plus
`2 ⌈sameTypeCount n q u⌉` path layers. -/
def completeSeedDepth (n q : ℕ) (u : ℝ) : ℕ :=
  2 * matchLayerCount n q u + 2 * ⌈sameTypeCount n q u⌉₊

theorem matchLayerCount_spec (hq : 2 ≤ q) (hn : 2 ≤ n) {u : ℝ} (hu0 : 0 < u) :
    (n : ℝ) ^ 3 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ matchLayerCount n q u ≤ u := by
  have hlq : (1 : ℝ) < (q : ℝ) ^ 2 := VProof.one_lt_qsq hq
  have hm0 := m0U_pos q 1 hlq
  have hc := cU_pos q 1 hlq
  have hc1 := cU_lt_one q 1 hlq
  set ρ := cU q 1 / (4 * (1 + m0U q 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]; nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set X := Real.log ((n : ℝ) ^ 3 / u)
  have hX : X ≤ ρ * matchLayerCount n q u := by
    have e : 4 * (1 + m0U q 1) / cU q 1 = ρ⁻¹ := by rw [hρ]; field_simp
    have h := Nat.le_ceil (4 * (1 + m0U q 1) / cU q 1 * X)
    rw [e] at h
    unfold matchLayerCount
    rw [e]
    rw [inv_mul_le_iff₀ hρ0] at h
    exact h
  set N := matchLayerCount n q u
  have hpow : (1 - ρ) ^ N ≤ Real.exp (-(ρ * N)) := by
    calc (1 - ρ) ^ N ≤ Real.exp (-ρ) ^ N := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg ρ) N
      _ = Real.exp (-(ρ * N)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hpos : 0 < (n : ℝ) ^ 3 / u := by positivity
  calc (n : ℝ) ^ 3 * (1 - ρ) ^ N ≤ (n : ℝ) ^ 3 * Real.exp (-(ρ * N)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (n : ℝ) ^ 3 * Real.exp (-X) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = u := by
        rw [Real.exp_neg, Real.exp_log hpos]; field_simp

/-! ## The seed -/

theorem exists_completeSeed [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃ layers : List (List (Edge n)), layers.length ≤ completeSeedDepth n q u ∧
      (∀ l ∈ layers, l.Pairwise fun e f => ¬ Touches e f) ∧
      SErrLe (lawAvg (q := q) (layers.flatten).get) 2 u ∧ MErrLe (q := q) (layers.flatten).get u := by
  obtain ⟨π, hπ⟩ := exists_perms (q := q) hq hn (matchLayerCount n q u) (matchLayerCount_spec hq hn hu0)
  obtain ⟨π', hπ'⟩ := exists_perms (q := q) hq hn (matchLayerCount n q u) (matchLayerCount_spec hq hn hu0)
  set R := ⌈sameTypeCount n q u⌉₊
  refine ⟨seedLayers π π' R, ?_, seedLayers_isLayer π π' R, ?_⟩
  · rw [seedLayers_length]; unfold completeSeedDepth; omega
  · refine k2_of_goodL hq hn (seedLayers π π' R).flatten.get hu0 hu1 ?_ ?_ (seedLayers_windows hn π π' R)
      (Nat.le_ceil _) le_rfl le_rfl
    · refine le_trans (Finset.sum_le_sum fun y _ => ?_) hπ
      rw [alphaAt_get, seedLayers_flatten]
      exact ex_append_le q _ _ _
    · refine le_trans (Finset.sum_le_sum fun y _ => ?_) hπ'
      rw [alphaAt_rev_get, seedLayers_flatten_reverse]
      exact ex_append_le q _ _ _

end StrongKDesign
