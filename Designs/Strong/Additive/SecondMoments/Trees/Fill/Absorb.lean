import Designs.Strong.Additive.SecondMoments.Trees.Star.Est

/-!
# Absorption of the chain of the root while every star is half active

Setting: `T : IsDaryTree d H root par ht`, `2 ≤ n`, `2 ≤ q`, `4 ≤ d`, `p = coefP q`. The chain of the root runs
along i.i.d. words `γ` of own gates of the root (law `ownW q root par root`: uniform on the `2 (n - 1)` ordered
tree edges, times a coin that is `true` with probability `p`); `pathOf root par root γ D₀ s` is its configuration
after the first `min s L` gates.

## Main definitions (namespace `StrongDesign`)

* `bdryGood root par ht d D`: every star (site of height `1`) has at most `d / 2` inactive children at `D`.
* `absorbI D = n - #D`, the number of inactive sites; `absorbRho q n = 1 - (2 p - 1) / (2 (n - 1))`.
* `absorbF`: `absorbI` killed (set to `0`) outside `bdryGood`; `absorbBad`: the complement of `bdryGood`.

## Main results

* `IsDaryTree.card_compl_le_bdry` (counting lemma): under `bdryGood` and `4 ≤ d`, `n - #D ≤ 2 B(D)`, where
  `B(D)` is the number of sites `x ≠ root` with exactly one of `x`, `par x` active.
* `IsDaryTree.two_mul_bdry_le_conflict`: the number of ordered tree edges with exactly one active endpoint is at
  least `2 B(D)`.
* `IsDaryTree.absorb_drift`: under `bdryGood`, one own gate of the root takes `absorbI` to at most
  `absorbRho q n · absorbI` in expectation.
* `IsDaryTree.absorb_le`: the probability that every star has at least half of its leaves active at every step
  `≤ L` and the chain is not all active after `L` gates is at most `n · absorbRho q n ^ L`.
* `IsDaryTree.absorb_le_of_le`: that probability is at most `δ` once `L ≥ 2 (n - 1) / (2 p - 1) · log (n / δ)`.
-/

open Finset

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Definitions -/

/-- Every star (site of height `1`) has at most `d / 2` inactive children at `D`. -/
def bdryGood (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (d : ℕ) (D : Finset (Fin n)) : Prop :=
  ∀ y ∈ starsOf par ht root, 2 * starInact root par y D ≤ d

/-- The configurations at which `bdryGood` fails. -/
def absorbBad (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (d : ℕ) : Set (Finset (Fin n)) :=
  {D | ¬ bdryGood root par ht d D}

/-- The number of inactive sites, `n - #D`. -/
noncomputable def absorbI (D : Finset (Fin n)) : ℝ := (n : ℝ) - #D

/-- The contraction factor `1 - (2 p - 1) / (2 (n - 1))` of `absorbI` per gate. -/
noncomputable def absorbRho (q n : ℕ) : ℝ := 1 - (2 * coefP q - 1) / (2 * ((n : ℝ) - 1))

open Classical in
/-- `absorbI` killed outside `bdryGood`. -/
noncomputable def absorbF (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (d : ℕ) (D : Finset (Fin n)) :
    ℝ :=
  if bdryGood root par ht d D then absorbI D else 0

theorem absorbI_nonneg (D : Finset (Fin n)) : 0 ≤ absorbI D := by
  unfold absorbI
  have h : #D ≤ n := by simpa using card_le_univ D
  have h' : (#D : ℝ) ≤ n := by exact_mod_cast h
  linarith

theorem absorbI_le (D : Finset (Fin n)) : absorbI D ≤ n := by
  unfold absorbI
  have : (0 : ℝ) ≤ #D := Nat.cast_nonneg _
  linarith

theorem one_le_absorbI {D : Finset (Fin n)} (h : D ≠ univ) : 1 ≤ absorbI D := by
  unfold absorbI
  have h1 : #D < #(univ : Finset (Fin n)) := card_lt_card (ssubset_univ_iff.2 h)
  rw [card_univ, Fintype.card_fin] at h1
  have h2 : (#D : ℝ) + 1 ≤ n := by exact_mod_cast h1
  linarith

theorem absorbF_nonneg (D : Finset (Fin n)) : 0 ≤ absorbF root par ht d D := by
  unfold absorbF
  split_ifs
  exacts [absorbI_nonneg D, le_rfl]

theorem absorbF_le_absorbI (D : Finset (Fin n)) : absorbF root par ht d D ≤ absorbI D := by
  unfold absorbF
  split_ifs
  exacts [le_rfl, absorbI_nonneg D]

theorem absorbF_of_good {D : Finset (Fin n)} (h : bdryGood root par ht d D) :
    absorbF root par ht d D = absorbI D := by
  unfold absorbF
  rw [ite_eq_left h]

theorem absorbF_of_not_good {D : Finset (Fin n)} (h : ¬ bdryGood root par ht d D) :
    absorbF root par ht d D = 0 := by
  unfold absorbF
  rw [ite_eq_right h]

theorem absorbRho_nonneg (hn : 2 ≤ n) (q : ℕ) : 0 ≤ absorbRho q n := by
  unfold absorbRho
  have hp1 := Coins.coefP_le_one q
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by linarith
  have : (2 * coefP q - 1) / (2 * ((n : ℝ) - 1)) ≤ 1 := (div_le_one hN).2 (by linarith)
  linarith

/-! ## Counting: inactive sites against boundary edges -/

/-- Summing a count over the children of every site counts every site `≠ root` once. -/
theorem sum_card_filter_children_bdry (p : Fin n → Prop) [DecidablePred p] :
    ∑ w, #((daryChildren root par w).filter p) = #(univ.filter fun x => x ≠ root ∧ p x) := by
  rw [card_eq_sum_card_fiberwise (f := par) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  ext x
  simp only [daryChildren, mem_filter, mem_univ, true_and]
  tauto

/-- **The local inequality at a site `w`.** With `i` inactive children, `b` boundary children and `j` inactive
children of height `≥ 1`: `i + 2 [w inactive, ht w ≥ 1] ≤ 2 b + 2 j`, provided a star `w` has `2 i ≤ d`. -/
theorem IsDaryTree.bdry_local (T : IsDaryTree d H root par ht) (hd : 4 ≤ d) (D : Finset (Fin n)) (w : Fin n)
    (hw : ht w = 1 → 2 * starInact root par w D ≤ d) :
    #((daryChildren root par w).filter fun c => c ∉ D) + 2 * (if w ∉ D ∧ 1 ≤ ht w then 1 else 0) ≤
      2 * #((daryChildren root par w).filter fun c => (c ∈ D ↔ par c ∉ D)) +
        2 * #((daryChildren root par w).filter fun c => c ∉ D ∧ 1 ≤ ht c) := by
  have hpar : ∀ c ∈ daryChildren root par w, par c = w := fun c hc => (mem_daryChildren.1 hc).2
  by_cases hwD : w ∈ D
  · have h1 : (daryChildren root par w).filter (fun c => (c ∈ D ↔ par c ∉ D)) =
        (daryChildren root par w).filter (fun c => c ∉ D) := by
      refine filter_congr fun c hc => ?_
      rw [hpar c hc]
      tauto
    rw [h1, ite_eq_right (fun h => h.1 hwD)]
    omega
  · rcases Nat.lt_or_ge (ht w) 1 with h0 | h1
    · rw [T.daryChildren_eq_empty (by omega), ite_eq_right (fun h => absurd h.2 (by omega))]
      simp
    · have hcard := T.card_daryChildren h1
      have hsplit := starAct_add_starInact (root := root) (par := par) w D
      unfold starAct starInact at hsplit
      have hact : (daryChildren root par w).filter (fun c => (c ∈ D ↔ par c ∉ D)) =
          (daryChildren root par w).filter (fun c => c ∈ D) := by
        refine filter_congr fun c hc => ?_
        rw [hpar c hc]
        tauto
      rw [hact, ite_eq_left ⟨hwD, h1⟩]
      rcases Nat.lt_or_ge (ht w) 2 with h2 | h2
      · have hi := hw (by omega)
        unfold starInact at hi
        have hemp : (daryChildren root par w).filter (fun c => c ∉ D ∧ 1 ≤ ht c) = ∅ := by
          refine filter_false_of_mem fun c hc h => ?_
          have := T.ht_child hc
          have := h.2
          omega
        rw [hemp, card_empty]
        omega
      · have heq : (daryChildren root par w).filter (fun c => c ∉ D ∧ 1 ≤ ht c) =
            (daryChildren root par w).filter (fun c => c ∉ D) := by
          refine filter_congr fun c hc => ?_
          have := T.ht_child hc
          exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
        rw [heq]
        omega

/-- **Counting lemma.** If every star has at most `d / 2` inactive children and `4 ≤ d`, the number of inactive
sites is at most twice the number of boundary sites `x ≠ root` (exactly one of `x`, `par x` active). -/
theorem IsDaryTree.card_compl_le_bdry (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (hd : 4 ≤ d)
    {D : Finset (Fin n)} (hD : bdryGood root par ht d D) :
    n - #D ≤ 2 * #(univ.filter fun x => x ≠ root ∧ (x ∈ D ↔ par x ∉ D)) := by
  have hloc := fun w : Fin n => T.bdry_local hd D w fun hw =>
    hD w (mem_starsOf.2 ⟨by rw [T.darySub_root]; exact mem_univ _, hw⟩)
  have hs := sum_le_sum fun w (_ : w ∈ (univ : Finset (Fin n))) => hloc w
  simp only [sum_add_distrib, ← mul_sum] at hs
  have e1 : ∑ w, #((daryChildren root par w).filter fun c => c ∉ D) =
      #(univ.filter fun x => x ≠ root ∧ x ∉ D) := sum_card_filter_children_bdry _
  have e2 : ∑ w, #((daryChildren root par w).filter fun c => (c ∈ D ↔ par c ∉ D)) =
      #(univ.filter fun x => x ≠ root ∧ (x ∈ D ↔ par x ∉ D)) := sum_card_filter_children_bdry _
  have e3 : ∑ w, #((daryChildren root par w).filter fun c => c ∉ D ∧ 1 ≤ ht c) =
      #(univ.filter fun x => x ≠ root ∧ (x ∉ D ∧ 1 ≤ ht x)) := sum_card_filter_children_bdry _
  have e4 : ∑ w, (if w ∉ D ∧ 1 ≤ ht w then 1 else 0) = #(univ.filter fun w => w ∉ D ∧ 1 ≤ ht w) :=
    (card_filter _ _).symm
  obtain ⟨x0, hx0⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) root
  have hH : 1 ≤ ht root := by
    rw [T.ht_root]
    have := T.ht_lt hx0
    omega
  have hDc : #D + #(univ.filter fun x => x ∉ D) = n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun x => x ∈ D)
    rwa [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at this
  by_cases hr : root ∈ D
  · have hA : #(univ.filter fun x => x ∉ D) ≤ #(univ.filter fun x => x ≠ root ∧ x ∉ D) :=
      card_le_card fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨fun h => hx (h ▸ hr), hx⟩
    have hW : #(univ.filter fun x => x ≠ root ∧ (x ∉ D ∧ 1 ≤ ht x)) ≤
        #(univ.filter fun w => w ∉ D ∧ 1 ≤ ht w) :=
      card_le_card fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact hx.2
    omega
  · have hA : #(univ.filter fun x => x ∉ D) ≤ #(univ.filter fun x => x ≠ root ∧ x ∉ D) + 1 := by
      refine (card_le_card (t := insert root (univ.filter fun x => x ≠ root ∧ x ∉ D)) ?_).trans
        (card_insert_le _ _)
      intro x hx
      simp only [mem_filter, mem_univ, true_and, mem_insert] at hx ⊢
      by_cases h : x = root
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    have hW : #(univ.filter fun x => x ≠ root ∧ (x ∉ D ∧ 1 ≤ ht x)) + 1 ≤
        #(univ.filter fun w => w ∉ D ∧ 1 ≤ ht w) := by
      rw [← card_insert_of_notMem (s := univ.filter fun x => x ≠ root ∧ (x ∉ D ∧ 1 ≤ ht x)) (a := root)
        (by simp)]
      refine card_le_card fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and, mem_insert] at hx ⊢
      rcases hx with rfl | hx
      · exact ⟨hr, hH⟩
      · exact hx.2
    omega

/-- The ordered tree edges with exactly one active endpoint number at least twice the boundary sites. -/
theorem IsDaryTree.two_mul_bdry_le_conflict (T : IsDaryTree d H root par ht) (D : Finset (Fin n)) :
    2 * #(univ.filter fun x => x ≠ root ∧ (x ∈ D ↔ par x ∉ D)) ≤
      #((ownEdges root par root).filter fun e => IsConflict D e) := by
  set U := univ.filter fun e : Edge n => e.1.1 ≠ root ∧ par e.1.1 = e.1.2 ∧ IsConflict D e with hU
  set V := univ.filter fun e : Edge n => e.1.2 ≠ root ∧ par e.1.2 = e.1.1 ∧ IsConflict D e with hV
  have hUc : #U = #(univ.filter fun x => x ≠ root ∧ (x ∈ D ↔ par x ∉ D)) := by
    refine card_bij (fun e _ => e.1.1) ?_ ?_ ?_
    · intro e he
      rw [hU, mem_filter] at he
      obtain ⟨_, h1, h2, h3⟩ := he
      refine mem_filter.2 ⟨mem_univ _, h1, ?_⟩
      unfold IsConflict at h3
      rw [h2]
      tauto
    · intro e₁ he₁ e₂ he₂ h
      rw [hU, mem_filter] at he₁ he₂
      exact Subtype.ext (Prod.ext h (by rw [← he₁.2.2.1, ← he₂.2.2.1]; exact congrArg par h))
    · intro x hx
      rw [mem_filter] at hx
      refine ⟨⟨(x, par x), (T.par_ne_self hx.2.1).symm⟩, ?_, rfl⟩
      rw [hU, mem_filter]
      refine ⟨mem_univ _, hx.2.1, rfl, ?_⟩
      show (x ∈ D ∧ par x ∉ D) ∨ (x ∉ D ∧ par x ∈ D)
      have := hx.2.2
      tauto
  have hVc : #V = #(univ.filter fun x => x ≠ root ∧ (x ∈ D ↔ par x ∉ D)) := by
    refine card_bij (fun e _ => e.1.2) ?_ ?_ ?_
    · intro e he
      rw [hV, mem_filter] at he
      obtain ⟨_, h1, h2, h3⟩ := he
      refine mem_filter.2 ⟨mem_univ _, h1, ?_⟩
      unfold IsConflict at h3
      rw [h2]
      tauto
    · intro e₁ he₁ e₂ he₂ h
      rw [hV, mem_filter] at he₁ he₂
      exact Subtype.ext (Prod.ext (by rw [← he₁.2.2.1, ← he₂.2.2.1]; exact congrArg par h) h)
    · intro x hx
      rw [mem_filter] at hx
      refine ⟨⟨(par x, x), T.par_ne_self hx.2.1⟩, ?_, rfl⟩
      rw [hV, mem_filter]
      refine ⟨mem_univ _, hx.2.1, rfl, ?_⟩
      show (par x ∈ D ∧ x ∉ D) ∨ (par x ∉ D ∧ x ∈ D)
      have := hx.2.2
      tauto
  have hdisj : Disjoint U V := by
    rw [hU, hV, disjoint_filter]
    intro e _ h1 h2
    exact T.not_both e ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩⟩
  have hsub : U ∪ V ⊆ (ownEdges root par root).filter fun e => IsConflict D e := by
    intro e he
    rw [mem_union, hU, hV, mem_filter, mem_filter] at he
    rw [mem_filter, mem_treeEdgesIn]
    have hmem : ∀ x : Fin n, x ∈ darySub par root := fun x => by rw [T.darySub_root]; exact mem_univ _
    rcases he with ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
    · exact ⟨⟨e.1.1, hmem _, h1, Or.inl ⟨rfl, h2.symm⟩⟩, h3⟩
    · exact ⟨⟨e.1.2, hmem _, h1, Or.inr ⟨rfl, h2.symm⟩⟩, h3⟩
  calc 2 * #(univ.filter fun x => x ≠ root ∧ (x ∈ D ↔ par x ∉ D)) = #U + #V := by rw [hUc, hVc]; ring
    _ = #(U ∪ V) := (card_union_of_disjoint hdisj).symm
    _ ≤ _ := card_le_card hsub

/-! ## Drift of the number of inactive sites -/

theorem card_step_true_absorb {D : Finset (Fin n)} {e : Edge n} (hc : IsConflict D e) :
    (#(Coins.step D e true) : ℝ) = #D + 1 := by
  rw [Coins.step_true hc]
  unfold IsConflict at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [insert_eq_of_mem (mem_insert_of_mem h1), card_insert_of_notMem h2]
    norm_cast
  · rw [insert_eq_of_mem h2, card_insert_of_notMem h1]
    norm_cast

theorem card_step_false_absorb {D : Finset (Fin n)} {e : Edge n} (hc : IsConflict D e) :
    (#(Coins.step D e false) : ℝ) = #D - 1 := by
  rw [Coins.step_false hc]
  unfold IsConflict at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [erase_eq_of_notMem (fun h => h2 (mem_of_mem_erase h))]
    have h := card_erase_add_one h1
    have h' : ((#(D.erase e.1.1) : ℕ) : ℝ) + 1 = #D := by exact_mod_cast h
    linarith
  · rw [erase_eq_of_notMem h1]
    have h := card_erase_add_one h2
    have h' : ((#(D.erase e.1.2) : ℕ) : ℝ) + 1 = #D := by exact_mod_cast h
    linarith

/-- One gate of the full chain changes `absorbI` by `1 - 2 p` in expectation at a conflict, by `0` otherwise. -/
theorem gateDrift_absorbI (q : ℕ) (D : Finset (Fin n)) (e : Edge n) :
    gateDrift q univ D absorbI e = if IsConflict D e then 1 - 2 * coefP q else 0 := by
  unfold gateDrift stepIn absorbI
  rw [inter_univ, inter_univ]
  split_ifs with hc
  · rw [card_step_true_absorb hc, card_step_false_absorb hc]
    ring
  · rw [Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc]
    ring

/-- **Drift.** If every star has at most `d / 2` inactive children, one own gate of the root takes the number of
inactive sites to at most `absorbRho q n` times itself in expectation. -/
theorem IsDaryTree.absorb_drift (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hd : 4 ≤ d) {D : Finset (Fin n)} (hD : bdryGood root par ht d D) :
    ∑ g, ownW q root par root g * absorbI (ownStep root par root D g) ≤ absorbRho q n * absorbI D := by
  rw [T.sum_ownW_ownStep hn q root D absorbI]
  have hp := coefP_ge q hq
  have hdr : ∀ e, gateDrift q (darySub par root) D absorbI e =
      if IsConflict D e then 1 - 2 * coefP q else 0 := by
    intro e
    rw [T.darySub_root]
    exact gateDrift_absorbI q D e
  simp only [hdr]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : (#(ownEdges root par root) : ℝ) = 2 * ((n : ℝ) - 1) := by
    rw [T.card_treeEdgesIn_root]
    have h1 : 1 ≤ n := root.pos
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, Nat.cast_ofNat]
  rw [hcard]
  have hK : absorbI D ≤ #((ownEdges root par root).filter fun e => IsConflict D e) := by
    have h1 := T.card_compl_le_bdry hn hd hD
    have h2 := T.two_mul_bdry_le_conflict D
    have h3 : #D ≤ n := by simpa using card_le_univ D
    have h4 : ((n - #D : ℕ) : ℝ) = absorbI D := by
      rw [Nat.cast_sub h3]
      rfl
    rw [← h4]
    exact Nat.cast_le.mpr (h1.trans h2)
  have hN : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h5 : (2 * coefP q - 1) * absorbI D / (2 * ((n : ℝ) - 1)) ≤
      (2 * coefP q - 1) * (#((ownEdges root par root).filter fun e => IsConflict D e) : ℝ) /
        (2 * ((n : ℝ) - 1)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by linarith)) hN.le
  calc absorbI D + (#((ownEdges root par root).filter fun e => IsConflict D e) : ℝ) * (1 - 2 * coefP q) /
        (2 * ((n : ℝ) - 1))
      = absorbI D - (2 * coefP q - 1) * (#((ownEdges root par root).filter fun e => IsConflict D e) : ℝ) /
          (2 * ((n : ℝ) - 1)) := by ring
    _ ≤ absorbI D - (2 * coefP q - 1) * absorbI D / (2 * ((n : ℝ) - 1)) := sub_le_sub_left h5 _
    _ = absorbRho q n * absorbI D := by
        unfold absorbRho
        ring

/-- **Killed drift.** The chain stopped outside `bdryGood`, with `absorbF`: `E absorbF(next) ≤ absorbRho · absorbF`. -/
theorem IsDaryTree.absorbF_drift (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hd : 4 ≤ d) (D : Finset (Fin n)) :
    ∑ g, ownW q root par root g *
        absorbF root par ht d (stopStep (ownStep root par root) (absorbBad root par ht d) D g) ≤
      absorbRho q n * absorbF root par ht d D + 0 := by
  rw [add_zero]
  by_cases hD : bdryGood root par ht d D
  · have hnot : D ∉ absorbBad root par ht d := by
      simp only [absorbBad, Set.mem_ofPred_eq, not_not]
      exact hD
    have hfun : ∀ g, stopStep (ownStep root par root) (absorbBad root par ht d) D g = ownStep root par root D g :=
      fun g => stopStep_of_not_mem _ hnot g
    simp only [hfun]
    rw [absorbF_of_good hD]
    refine le_trans (sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (absorbF_le_absorbI _) (ownW_nonneg q root par root g)) ?_
    exact T.absorb_drift hn hq hd hD
  · have hmem : D ∈ absorbBad root par ht d := hD
    have hfun : ∀ g, absorbF root par ht d (stopStep (ownStep root par root) (absorbBad root par ht d) D g) = 0 :=
      fun g => by rw [stopStep_of_mem _ hmem, absorbF_of_not_good hD]
    simp only [hfun, mul_zero, sum_const_zero]
    rw [absorbF_of_not_good hD, mul_zero]

/-! ## Absorption -/

/-- **Absorption.** If at every step `≤ L` every star has at least half of its leaves active, the chain of the root
is all active after `L` gates, except with probability `n · absorbRho q n ^ L`. -/
theorem IsDaryTree.absorb_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) (hd : 4 ≤ d)
    (D₀ : Finset (Fin n)) (L : ℕ) :
    Rqc.wordProb (ownW q root par root) L
        {γ | (∀ s ≤ L, ∀ y ∈ starsOf par ht root, 2 * starInact root par y (pathOf root par root γ D₀ s) ≤ d)
          ∧ pathOf root par root γ D₀ L ≠ Finset.univ} ≤
      n * absorbRho q n ^ L := by
  have hπ0 := ownW_nonneg q root par root
  have hπ1 := T.sum_ownW hn q root
  have hρ := absorbRho_nonneg hn q
  have hsub : {γ : Fin L → OwnGate root par root |
        (∀ s ≤ L, ∀ y ∈ starsOf par ht root, 2 * starInact root par y (pathOf root par root γ D₀ s) ≤ d)
          ∧ pathOf root par root γ D₀ L ≠ Finset.univ} ⊆
      {γ | 1 ≤ absorbF root par ht d
        (Rqc.wordRun (stopStep (ownStep root par root) (absorbBad root par ht d)) D₀ γ)} := by
    rintro γ ⟨hgood, hne⟩
    have hv : ¬ Rqc.wordVisits (ownStep root par root) (absorbBad root par ht d) D₀ γ := by
      rw [wordVisits_ownStep_iff]
      rintro ⟨k, hk, hbad⟩
      have hbad' : ¬ bdryGood root par ht d (localRun root par root (wordTake γ k hk) D₀) := hbad
      apply hbad'
      rw [← pathOf_eq γ D₀ hk]
      exact hgood k hk
    obtain ⟨h1, -⟩ := wordRun_stopStep_of_not_visits _ _ _ _ hv
    show 1 ≤ absorbF root par ht d
      (Rqc.wordRun (stopStep (ownStep root par root) (absorbBad root par ht d)) D₀ γ)
    rw [h1, wordRun_ownStep]
    have hL : localRun root par root γ D₀ = pathOf root par root γ D₀ L := by
      rw [pathOf_eq γ D₀ le_rfl]
      rfl
    rw [hL, absorbF_of_good (hgood L le_rfl)]
    exact one_le_absorbI hne
  refine (wordProb_mono_set hπ0 hsub).trans ?_
  refine (Rqc.wordProb_ge_le hπ0 (F := fun γ => absorbF root par ht d
    (Rqc.wordRun (stopStep (ownStep root par root) (absorbBad root par ht d)) D₀ γ))
    (fun γ => absorbF_nonneg _) one_pos).trans ?_
  rw [div_one]
  have hdr := Rqc.wordEx_wordRun_drift (stopStep (ownStep root par root) (absorbBad root par ht d)) hπ0 hπ1
    (absorbF root par ht d) (r := absorbRho q n) (c := 0) hρ (fun D => T.absorbF_drift hn hq hd D) L D₀
  have hF : absorbF root par ht d D₀ ≤ n := (absorbF_le_absorbI D₀).trans (absorbI_le D₀)
  have hpow : 0 ≤ absorbRho q n ^ L := pow_nonneg hρ L
  refine hdr.trans ?_
  rw [zero_mul, add_zero, mul_comm]
  exact mul_le_mul_of_nonneg_right hF hpow

/-- **Absorption time.** With `L ≥ 2 (n - 1) / (2 p - 1) · log (n / δ)` the bound of `absorb_le` is at most `δ`. -/
theorem IsDaryTree.absorb_le_of_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hd : 4 ≤ d) (D₀ : Finset (Fin n)) {L : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hL : 2 * ((n : ℝ) - 1) / (2 * coefP q - 1) * Real.log (n / δ) ≤ L) :
    Rqc.wordProb (ownW q root par root) L
        {γ | (∀ s ≤ L, ∀ y ∈ starsOf par ht root, 2 * starInact root par y (pathOf root par root γ D₀ s) ≤ d)
          ∧ pathOf root par root γ D₀ L ≠ Finset.univ} ≤ δ := by
  refine (T.absorb_le hn hq hd D₀ L).trans ?_
  have hp := coefP_ge q hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by linarith
  have hp1 : (0 : ℝ) < 2 * coefP q - 1 := by linarith
  set a : ℝ := (2 * coefP q - 1) / (2 * ((n : ℝ) - 1)) with ha
  have ha0 : 0 < a := div_pos hp1 hN
  have hρ : absorbRho q n ≤ Real.exp (-a) := by
    have := Real.add_one_le_exp (-a)
    unfold absorbRho
    linarith
  have hρ0 := absorbRho_nonneg hn q
  have hpow : absorbRho q n ^ L ≤ Real.exp (-a * L) := by
    calc absorbRho q n ^ L ≤ Real.exp (-a) ^ L := pow_le_pow_left₀ hρ0 hρ L
      _ = Real.exp (-a * L) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have h1 : a * (2 * ((n : ℝ) - 1) / (2 * coefP q - 1)) = 1 := by
    rw [ha, div_mul_div_comm, mul_comm (2 * coefP q - 1), div_self (mul_ne_zero hN.ne' hp1.ne')]
  have haL : Real.log (n / δ) ≤ a * L := by
    calc Real.log (n / δ) = a * (2 * ((n : ℝ) - 1) / (2 * coefP q - 1) * Real.log (n / δ)) := by
          rw [← mul_assoc, h1, one_mul]
      _ ≤ a * L := mul_le_mul_of_nonneg_left hL ha0.le
  have hexp : Real.exp (-a * L) ≤ δ / n := by
    calc Real.exp (-a * L) ≤ Real.exp (-Real.log (n / δ)) := Real.exp_le_exp.2 (by linarith)
      _ = δ / n := by rw [Real.exp_neg, Real.exp_log (div_pos hn0 hδ), inv_div]
  calc (n : ℝ) * absorbRho q n ^ L ≤ n * (δ / n) := mul_le_mul_of_nonneg_left (hpow.trans hexp) hn0.le
    _ = δ := by field_simp

end StrongDesign
