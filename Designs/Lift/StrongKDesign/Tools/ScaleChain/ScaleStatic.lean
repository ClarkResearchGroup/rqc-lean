import StrongKDesign.RandomEdge.TreePacking
import StrongKDesign.Tools.BellDefect.DefectStep
import StrongKDesign.Tools.ScaleChain.Classes

/-!
# The static inequality at one cut level

If `y` is at most `cD` times the sum of `j` over every
connected list of edges of `G` that reaches all sites, then `κ y ≤ 2 cD (∑_E j + κ ∑_F j)`, where `F` is a set of edges
that meets the boundary of every nonempty proper union of classes at cut level `κ` (`exists_linkEdges`). The proof
applies the fractional spanning-tree packing `treePackingE_of_cutBound` to the edge weight `1 + κ 1_F`: a cut that
splits a class has at least `κ` edges, and any other cut contains an edge of `F`.

## Main results

* `packing_average_le`: the average of `j` over a packing at level `c` is at most `(2/c) ∑ₑ w e · j e`.
* `scale_static`: the static inequality.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ}

/-- A sum over ordered adjacent pairs counts every edge twice. -/
theorem sum_adj_edgeSym (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Sym2 (Fin n) → ℝ) :
    ∑ e : Edge n, (if G.Adj e.1.1 e.1.2 then f (edgeSym e) else 0) = 2 * ∑ z ∈ G.edgeFinset, f z := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := edgeSym)
    (fun e he => by simpa [edgeSym] using he), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
  congr 1
  induction z using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := by simpa using hz
    have hset : ((univ.filter fun e : Edge n => G.Adj e.1.1 e.1.2).filter fun e => edgeSym e = s(u, v)) =
        {⟨(u, v), hadj.ne⟩, ⟨(v, u), hadj.ne'⟩} := by
      ext ⟨⟨x, y⟩, hxy⟩
      simp only [mem_filter, mem_univ, true_and, edgeSym, Sym2.eq_iff, mem_insert, mem_singleton,
        Subtype.mk.injEq, Prod.mk.injEq]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    rw [hset, card_pair (fun h => hadj.ne (congrArg (fun e : Edge n => e.1.1) h))]
    norm_num

/-- The average of `j` over the random list of a packing. -/
theorem packing_average_le {m : ℕ} {π : Fin m → ℝ} {T : Fin m → List (Edge n)} {w : Edge n → ℝ} {c : ℝ}
    (hT : ∀ e : Edge n, ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) ≤
      (2 / c) * (w e + w (edgeSwap e)))
    {j : Sym2 (Fin n) → ℝ} (hj : ∀ z, 0 ≤ j z) :
    ∑ i, π i * ((T i).map fun e => j (edgeSym e)).sum ≤ 2 / c * ∑ e, w e * j (edgeSym e) := by
  have hsw : ∀ e : Edge n, edgeSym (edgeSwap e) = edgeSym e := fun e => Sym2.eq_swap
  have hdouble : ∀ a : Edge n → ℝ,
      ∑ e, (a e + a (edgeSwap e)) * j (edgeSym e) = 2 * ∑ e, a e * j (edgeSym e) := by
    intro a
    have h : ∑ e, a (edgeSwap e) * j (edgeSym e) = ∑ e, a e * j (edgeSym e) := by
      rw [← edgeSwapEquiv.sum_comp fun e => a e * j (edgeSym e)]
      exact sum_congr rfl fun e _ => by rw [← hsw e]; rfl
    simp only [add_mul, sum_add_distrib, h]
    ring
  have hlist : ∀ i, ((T i).map fun e => j (edgeSym e)).sum = ∑ e, ((T i).count e : ℝ) * j (edgeSym e) := by
    intro i
    induction T i with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, add_mul, sum_add_distrib, ← ih, ite_mul, one_mul, zero_mul, sum_ite_eq,
        mem_univ, ite_true]
      ring
  have hswap : ∑ i, π i * ((T i).map fun e => j (edgeSym e)).sum =
      ∑ e, (∑ i, π i * ((T i).count e : ℝ)) * j (edgeSym e) := by
    simp only [hlist, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => by ring
  have hle : ∑ e, (∑ i, π i * ((T i).count e : ℝ) + ∑ i, π i * ((T i).count (edgeSwap e) : ℝ)) * j (edgeSym e) ≤
      ∑ e, (2 / c * w e + 2 / c * w (edgeSwap e)) * j (edgeSym e) := by
    refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ (hj _)
    have h := hT e
    simp only [Nat.cast_add, mul_add, sum_add_distrib] at h
    exact h
  rw [hdouble fun e => ∑ i, π i * ((T i).count e : ℝ), hdouble fun e => 2 / c * w e] at hle
  rw [hswap, mul_sum]
  simp only [← mul_assoc]
  linarith only [hle]

/-- Lists of positive probability use only pairs of positive weight. -/
theorem weight_ne_zero_of_mem {m : ℕ} {π : Fin m → ℝ} {T : Fin m → List (Edge n)} {w : Edge n → ℝ} {c : ℝ}
    (hπ : ∀ i, 0 ≤ π i)
    (hT : ∀ e : Edge n, ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) ≤
      (2 / c) * (w e + w (edgeSwap e))) {i : Fin m} (hi : 0 < π i) {e : Edge n} (he : e ∈ T i) :
    w e + w (edgeSwap e) ≠ 0 := by
  intro h0
  have h := hT e
  rw [h0, mul_zero] at h
  have hle := (single_le_sum (f := fun i => π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ))
    (fun j _ => mul_nonneg (hπ j) (Nat.cast_nonneg _)) (mem_univ i)).trans h
  have hpos : 0 < π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) :=
    mul_pos hi (by exact_mod_cast Nat.add_pos_left (List.count_pos_iff.2 he) _)
  exact absurd hle (not_le.2 hpos)

/-- Every cut has weight at least `κ` for the edge weight `1 + κ 1_F`. -/
theorem le_sum_bd_weight {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {κ : ℕ} {F : Finset (Sym2 (Fin n))}
    (hlink : ∀ W : Finset (Fin n), W.Nonempty → W ≠ univ → (∀ x ∈ W, cls G κ x ⊆ W) →
      ∃ p ∈ bd G W, s(p.1, p.2) ∈ F) {A : Finset (Fin n)} (hA : A.Nonempty) (hA' : A ≠ univ) :
    (κ : ℝ) ≤ ∑ p ∈ bd G A, (1 + κ * if s(p.1, p.2) ∈ F then (1 : ℝ) else 0) := by
  have hnn : ∀ p : Fin n × Fin n, (0 : ℝ) ≤ κ * if s(p.1, p.2) ∈ F then (1 : ℝ) else 0 := fun p => by
    split_ifs <;> simp
  by_cases h : ∀ x ∈ A, cls G κ x ⊆ A
  · obtain ⟨p, hp, hpF⟩ := hlink A hA hA' h
    refine le_trans ?_ (single_le_sum (fun p _ => add_nonneg zero_le_one (hnn p)) hp)
    simp only [hpF, ite_true]
    linarith
  · push Not at h
    obtain ⟨x, hx, hxA⟩ := h
    obtain ⟨y, hy, hyA⟩ := not_subset.1 hxA
    have hκ : (κ : ℝ) ≤ (bd G A).card := by exact_mod_cast mem_cls.1 hy A hx hyA
    refine hκ.trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ => hnn p)

/-- An edge weight whose cuts all have weight at least `κ`, normalised to a weight on ordered pairs of sum `1`. -/
theorem isCutBoundE_normalised {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {f : Sym2 (Fin n) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hW : 0 < ∑ z ∈ G.edgeFinset, f z) {κ : ℝ} (hκ : 0 ≤ κ)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → κ ≤ ∑ p ∈ bd G A, f s(p.1, p.2)) :
    IsCutBoundE (fun e : Edge n => if G.Adj e.1.1 e.1.2 then f (edgeSym e) / (2 * ∑ z ∈ G.edgeFinset, f z) else 0)
      (κ / ∑ z ∈ G.edgeFinset, f z) := by
  set W := ∑ z ∈ G.edgeFinset, f z with hWdef
  refine ⟨fun e => ?_, ?_, div_nonneg hκ hW.le, fun A hA hA' => ?_⟩
  · dsimp only
    split_ifs
    · exact div_nonneg (hf _) (by linarith)
    · exact le_rfl
  · rw [sum_adj_edgeSym G fun z => f z / (2 * W), ← sum_div, ← hWdef]
    field_simp
  · have hpt : ∀ e : Edge n, (if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then (0 : ℝ) else
        if G.Adj e.1.1 e.1.2 then f (edgeSym e) / (2 * W) else 0) =
        (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then
          (fun p : Fin n × Fin n => f s(p.1, p.2) / (2 * W)) e.1 else 0) +
        (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then
          (fun p : Fin n × Fin n => f s(p.1, p.2) / (2 * W)) (e.1.2, e.1.1) else 0) := by
      intro e
      have hs : s(e.1.2, e.1.1) = s(e.1.1, e.1.2) := Sym2.eq_swap
      by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A <;> by_cases h3 : G.Adj e.1.1 e.1.2 <;>
        simp [edgeSym, h1, h2, h3, hs]
    rw [sum_congr rfl fun e _ => hpt e, sum_add_distrib,
      sum_edge_cross G A (fun p => f s(p.1, p.2) / (2 * W)),
      sum_edge_cross' G A (fun p => f s(p.1, p.2) / (2 * W)), ← sum_div]
    have h := div_le_div_of_nonneg_right (hcut A hA hA') hW.le
    refine h.trans (le_of_eq ?_)
    field_simp
    ring

/-- The static inequality at cut level `κ`, from the tree packing with weight `1 + κ 1_F`. -/
theorem scale_static {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n) (hconn : G.Connected) {κ : ℕ}
    (hκ : 1 ≤ κ) {F : Finset (Sym2 (Fin n))} (hF : F ⊆ G.edgeFinset)
    (hlink : ∀ W : Finset (Fin n), W.Nonempty → W ≠ univ → (∀ x ∈ W, cls G κ x ⊆ W) →
      ∃ p ∈ bd G W, s(p.1, p.2) ∈ F)
    {j : Sym2 (Fin n) → ℝ} (hj : ∀ z, 0 ≤ j z) {y cD : ℝ} (hcD : 0 ≤ cD)
    (hy : ∀ B : List (Edge n), IsWindow B → B.Nodup → (∀ e ∈ B, G.Adj e.1.1 e.1.2) →
      y ≤ cD * (B.map fun e => j (edgeSym e)).sum) :
    (κ : ℝ) * y ≤ 2 * cD * (∑ z ∈ G.edgeFinset, j z + κ * ∑ z ∈ F, j z) := by
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  set f : Sym2 (Fin n) → ℝ := fun z => 1 + κ * if z ∈ F then (1 : ℝ) else 0 with hf
  have hf1 : ∀ z, 1 ≤ f z := fun z => by
    simp only [hf]
    split_ifs <;> simp
  have hf0 : ∀ z, 0 ≤ f z := fun z => zero_le_one.trans (hf1 z)
  have hEne : G.edgeFinset.Nonempty := by
    obtain ⟨p, hp⟩ := bd_nonempty G hconn (A := {(⟨0, by omega⟩ : Fin n)}) (x := ⟨0, by omega⟩)
      (y := ⟨1, by omega⟩) (mem_singleton_self _) (by simp [Fin.ext_iff])
    exact ⟨s(p.1, p.2), by simpa using (mem_bd.1 hp).2.2⟩
  have hW : 0 < ∑ z ∈ G.edgeFinset, f z := sum_pos (fun z _ => one_pos.trans_le (hf1 z)) hEne
  have hcb := isCutBoundE_normalised hf0 hW hκ0.le fun A hA hA' => le_sum_bd_weight hlink hA hA'
  obtain ⟨m, π, T, hπ0, hπ1, hwin, hcount⟩ := treePackingE_of_cutBound hn (div_pos hκ0 hW) hcb
  set W := ∑ z ∈ G.edgeFinset, f z with hWdef
  have hadj : ∀ i, 0 < π i → ∀ e ∈ T i, G.Adj e.1.1 e.1.2 := by
    intro i hi e he
    by_contra hne
    have hne' : ¬ G.Adj (edgeSwap e).1.1 (edgeSwap e).1.2 := fun h => hne h.symm
    exact weight_ne_zero_of_mem hπ0 hcount hi he (by simp only [hne, hne', ite_false, add_zero])
  have hyi : ∀ i, π i * y ≤ cD * (π i * ((T i).map fun e => j (edgeSym e)).sum) := by
    intro i
    rcases (hπ0 i).eq_or_lt with h | h
    · simp [← h]
    · have := mul_le_mul_of_nonneg_left (hy (T i) (hwin i).1 (hwin i).2 (hadj i h)) h.le
      linarith only [this]
  have hsum : y ≤ cD * ∑ i, π i * ((T i).map fun e => j (edgeSym e)).sum := by
    have := sum_le_sum fun i (_ : i ∈ univ) => hyi i
    rwa [← sum_mul, hπ1, one_mul, ← mul_sum] at this
  have hval : ∑ e : Edge n, (if G.Adj e.1.1 e.1.2 then f (edgeSym e) / (2 * W) else 0) * j (edgeSym e) =
      (∑ z ∈ G.edgeFinset, f z * j z) / W := by
    have h := sum_adj_edgeSym G fun z => f z / (2 * W) * j z
    simp only [ite_mul, zero_mul]
    rw [h, mul_sum, sum_div]
    exact sum_congr rfl fun z _ => by field_simp
  have hfj : ∑ z ∈ G.edgeFinset, f z * j z = ∑ z ∈ G.edgeFinset, j z + κ * ∑ z ∈ F, j z := by
    simp only [hf, add_mul, one_mul, sum_add_distrib, mul_assoc, ite_mul, zero_mul, ← mul_sum]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hF]
  have havg := packing_average_le hcount hj
  rw [hval, hfj] at havg
  have hfin := hsum.trans (mul_le_mul_of_nonneg_left havg hcD)
  have hmul := mul_le_mul_of_nonneg_left hfin hκ0.le
  refine hmul.trans (le_of_eq ?_)
  field_simp

end StrongKDesign.ScaleChain

end
