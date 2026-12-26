import Designs.Graphs.PackingFamily
import Designs.Graphs.VirtualPathExists
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Data

/-!
# Blocks cut out of trees at one cut level

At cut level `κ` the graph has a weighted packing of spanning connected lists of edges, in which an edge inside a class
has weight at most of order `1/κ`. Each list gives an order of the sites, and the order is cut into interval blocks of
between `2 M` and `9 M + 1` sites. The blocks that are not active meet an edge between two classes or fill a class,
so their total weight is at most of order `κ` times the number of classes.

## Main results

* `exists_levelBlocks`: the family of the active blocks, with weights at most `8` per pair.
* `levFam_ge`, `WLS_levFam_le_two_mul`: the combined family contains the blocks of its level, and passing to the next
  level loses at most a factor two.
* `static_c`: `κ y` is bounded by the gate entropies, the Bell defects of the blocks of the level, and an error of order
  `κ` times the number of classes.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a mult : ℕ}

/-! ## Weights that vanish at sets that are not active -/

open Classical in
/-- `x` if `A` is active, otherwise `0`. -/
private def actW (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (κ K : ℕ) (x : ℝ)
    (A : Finset (Fin n)) : ℝ := if Act G κ K A then x else 0

private theorem actW_of_act {κ K : ℕ} {x : ℝ} {A : Finset (Fin n)} (h : Act G κ K A) :
    actW G κ K x A = x := by
  unfold actW
  exact ite_eq_left h

private theorem actW_of_not {κ K : ℕ} {x : ℝ} {A : Finset (Fin n)} (h : ¬ Act G κ K A) :
    actW G κ K x A = 0 := by
  unfold actW
  exact ite_eq_right h

private theorem actW_nonneg {κ K : ℕ} {x : ℝ} {A : Finset (Fin n)} (hx : 0 ≤ x) :
    0 ≤ actW G κ K x A := by
  by_cases h : Act G κ K A
  · exact hx.trans_eq (actW_of_act h).symm
  · exact (actW_of_not h).ge

private theorem actW_le {κ K : ℕ} {x : ℝ} {A : Finset (Fin n)} (hx : 0 ≤ x) :
    actW G κ K x A ≤ x := by
  by_cases h : Act G κ K A
  · exact (actW_of_act h).le
  · exact (actW_of_not h).trans_le hx

private theorem actW_mul {κ K : ℕ} (w x : ℝ) (A : Finset (Fin n)) :
    actW G κ K (w * x) A = w * actW G κ K x A := by
  by_cases h : Act G κ K A
  · rw [actW_of_act h, actW_of_act h]
  · rw [actW_of_not h, actW_of_not h, mul_zero]

private theorem sum_filter_act {ι : Type*} {κ K : ℕ} (s : Finset ι) (A : ι → Finset (Fin n))
    (f : ι → ℝ) {hdec : DecidablePred fun i => Act G κ K (A i)} :
    ∑ i ∈ s.filter (fun i => Act G κ K (A i)), f i = ∑ i ∈ s, actW G κ K (f i) (A i) := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : Act G κ K (A i)
  · rw [ite_eq_left h, actW_of_act h]
  · rw [ite_eq_right h, actW_of_not h]

/-! ## Blocks, crossing edges and classes -/

private theorem nonempty_of_conn {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)} (h : ConnOn Γ A)
    (hA : A.Nonempty) : Γ.Nonempty := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨z, hz, -⟩ := (h.2.1 x).1 hx
  exact ⟨z, hz⟩

/-- A block inside a class has no crossing edge. -/
private theorem not_cross_of_subset_cls {κ : ℕ} {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)}
    (hconn : ConnOn Γ A) {x : Fin n} (hA : A ⊆ cls G κ x) {z : Sym2 (Fin n)} (hz : z ∈ Γ) :
    z ∉ crossEdges G κ := by
  induction z using Sym2.ind with
  | _ u v =>
    intro hc
    have hu : u ∈ A := (hconn.2.1 u).2 ⟨_, hz, Sym2.mem_mk_left u v⟩
    have hv : v ∈ A := (hconn.2.1 v).2 ⟨_, hz, Sym2.mem_mk_right u v⟩
    have heq := linked_equivalence G κ
    exact (mem_crossEdges.1 hc).2
      (heq.trans (heq.symm (mem_cls.1 (hA hu))) (mem_cls.1 (hA hv)))

/-- A block with a crossing edge is not active. -/
private theorem not_act_of_cross {κ K : ℕ} {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)}
    (hconn : ConnOn Γ A) {z : Sym2 (Fin n)} (hz : z ∈ Γ) (hc : z ∈ crossEdges G κ) :
    ¬ Act G κ K A := by
  rintro ⟨-, -, x, hx⟩
  exact not_cross_of_subset_cls hconn hx.subset hz hc

/-- A block that is not active contains a crossing edge or is a class. -/
private theorem crossing_or_class {κ K : ℕ} {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)}
    (hconn : ConnOn Γ A) (hsub : (↑Γ : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (hA : A.Nonempty)
    (hAK : A.card < K) (h : ¬ Act G κ K A) :
    (∃ e ∈ crossEdges G κ, e ∈ Γ) ∨ A ∈ classes G κ := by
  by_cases hc : ∃ e ∈ crossEdges G κ, e ∈ Γ
  · exact Or.inl hc
  · right
    push Not at hc
    obtain ⟨x, hx⟩ := hA
    have hs := subset_cls_of_connOn hconn hsub (fun e he he' => hc e he' he) hx
    refine mem_classes.2 ⟨x, ?_⟩
    by_contra hne
    exact h ⟨⟨x, hx⟩, hAK, x, hs.ssubset_of_ne (Ne.symm hne)⟩

/-- At the cut level of the minimum cut every small nonempty set is active. -/
private theorem act_of_cut {c K : ℕ}
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card)
    {A : Finset (Fin n)} (hA : A.Nonempty) (hAK : A.card < K) (hKn : K < n) : Act G c K A := by
  obtain ⟨x, hx⟩ := hA
  refine ⟨⟨x, hx⟩, hAK, x, ?_⟩
  rw [cls_eq_univ hcut x, ssubset_univ_iff]
  intro hu
  rw [hu, card_univ, Fintype.card_fin] at hAK
  omega

section Inactive

variable {ι : Type} [Fintype ι] {x : ι → ℝ} {A : ι → Finset (Fin n)}
  {Γ : ι → Finset (Sym2 (Fin n))} {κ K : ℕ} {F : Finset (Sym2 (Fin n))}

/-- The blocks that are equal to a given class have total weight at most `8 a²`. -/
private theorem class_weight_le {S : Finset (Fin n)} (hS : S ∈ classes G κ)
    (hF : F ⊆ crossEdges G κ) (hx : ∀ i, 0 ≤ x i) (hconn : ∀ i, ConnOn (Γ i) (A i))
    (hne : ∀ i, (A i).Nonempty) (hcard : ∀ i, (A i).card ≤ a)
    (hload : ∀ e, ∑ i, (if e ∈ Γ i then x i else 0) ≤
      8 * (1 + (κ : ℝ) * if e ∈ F then (1 : ℝ) else 0)) :
    ∑ i, (if A i = S then x i else 0) ≤ 8 * (a : ℝ) ^ 2 := by
  obtain ⟨v₀, hv₀⟩ := mem_classes.1 hS
  by_cases hSa : S.card ≤ a
  · obtain ⟨P, hP⟩ : ∃ P : Finset (Fin n × Fin n),
        P = (S ×ˢ S).filter fun q => s(q.1, q.2) ∉ F := ⟨_, rfl⟩
    have hPc : (P.card : ℝ) ≤ (a : ℝ) ^ 2 := by
      have h1 : P.card ≤ a ^ 2 := by
        rw [hP]
        refine (card_filter_le _ _).trans ?_
        rw [card_product, ← sq]
        exact Nat.pow_le_pow_left hSa 2
      exact_mod_cast h1
    have hpt : ∀ i, (if A i = S then x i else 0) ≤
        ∑ q ∈ P, (if s(q.1, q.2) ∈ Γ i then x i else 0) := by
      intro i
      have hnn : ∀ q ∈ P, (0 : ℝ) ≤ if s(q.1, q.2) ∈ Γ i then x i else 0 := fun q _ => by
        split_ifs
        exacts [hx i, le_rfl]
      by_cases hi : A i = S
      · rw [ite_eq_left hi]
        obtain ⟨z, hz⟩ := nonempty_of_conn (hconn i) (hne i)
        have hzc : z ∉ crossEdges G κ :=
          not_cross_of_subset_cls (hconn i) (subset_of_eq (hi.trans hv₀.symm)) hz
        induction z using Sym2.ind with
        | _ u v =>
          have hu : u ∈ S := by
            rw [← hi]
            exact ((hconn i).2.1 u).2 ⟨_, hz, Sym2.mem_mk_left u v⟩
          have hv : v ∈ S := by
            rw [← hi]
            exact ((hconn i).2.1 v).2 ⟨_, hz, Sym2.mem_mk_right u v⟩
          have hq : (u, v) ∈ P := by
            rw [hP]
            exact mem_filter.2 ⟨mem_product.2 ⟨hu, hv⟩, fun h => hzc (hF h)⟩
          have h1 := single_le_sum
            (f := fun q : Fin n × Fin n => if s(q.1, q.2) ∈ Γ i then x i else 0) hnn hq
          have h2 : x i = if s(u, v) ∈ Γ i then x i else 0 := (ite_eq_left hz).symm
          exact h2.le.trans h1
      · rw [ite_eq_right hi]
        exact sum_nonneg hnn
    have hP8 : ∀ q ∈ P, ∑ i, (if s(q.1, q.2) ∈ Γ i then x i else 0) ≤ (8 : ℝ) := by
      intro q hq
      rw [hP] at hq
      have h := hload s(q.1, q.2)
      rw [ite_eq_right (mem_filter.1 hq).2, mul_zero, add_zero, mul_one] at h
      exact h
    calc ∑ i, (if A i = S then x i else 0)
        ≤ ∑ i, ∑ q ∈ P, (if s(q.1, q.2) ∈ Γ i then x i else 0) := sum_le_sum fun i _ => hpt i
      _ = ∑ q ∈ P, ∑ i, (if s(q.1, q.2) ∈ Γ i then x i else 0) := sum_comm
      _ ≤ ∑ _q ∈ P, (8 : ℝ) := sum_le_sum hP8
      _ = (P.card : ℝ) * 8 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 8 * (a : ℝ) ^ 2 := by linarith only [hPc]
  · refine le_trans (le_of_eq (sum_eq_zero fun i _ => ite_eq_right fun hi => hSa ?_)) (by positivity)
    rw [← hi]
    exact hcard i

/-- The blocks that are not active have total weight at most `(16 + 8 a²) κ r`, where `r` is the
number of classes. -/
private theorem inactive_sum_le (hn0 : 0 < n) (haK : a < K) (hκ : 1 ≤ κ)
    (hF : F ⊆ crossEdges G κ) (hFr : F.card ≤ (classes G κ).card) (hx : ∀ i, 0 ≤ x i)
    (hconn : ∀ i, ConnOn (Γ i) (A i)) (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    (hne : ∀ i, (A i).Nonempty) (hcard : ∀ i, (A i).card ≤ a)
    (hload : ∀ e, ∑ i, (if e ∈ Γ i then x i else 0) ≤
      8 * (1 + (κ : ℝ) * if e ∈ F then (1 : ℝ) else 0)) :
    ∑ i, (x i - actW G κ K (x i) (A i)) ≤
      (16 + 8 * (a : ℝ) ^ 2) * ((κ : ℝ) * (classes G κ).card) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hi1 : ∀ i, ∀ e : Sym2 (Fin n), (0 : ℝ) ≤ if e ∈ Γ i then x i else 0 := fun i e => by
    split_ifs
    exacts [hx i, le_rfl]
  have hi2 : ∀ i, ∀ S : Finset (Fin n), (0 : ℝ) ≤ if A i = S then x i else 0 := fun i S => by
    split_ifs
    exacts [hx i, le_rfl]
  have hpt : ∀ i, x i - actW G κ K (x i) (A i) ≤
      ∑ e ∈ crossEdges G κ, (if e ∈ Γ i then x i else 0) +
        ∑ S ∈ classes G κ, (if A i = S then x i else 0) := by
    intro i
    have h1 : 0 ≤ ∑ e ∈ crossEdges G κ, (if e ∈ Γ i then x i else 0) :=
      sum_nonneg fun e _ => hi1 i e
    have h2 : 0 ≤ ∑ S ∈ classes G κ, (if A i = S then x i else 0) :=
      sum_nonneg fun S _ => hi2 i S
    by_cases hact : Act G κ K (A i)
    · rw [actW_of_act hact, sub_self]
      exact add_nonneg h1 h2
    · rw [actW_of_not hact, sub_zero]
      rcases crossing_or_class (hconn i) (hsub i) (hne i) ((hcard i).trans_lt haK) hact with
        ⟨e, he, hei⟩ | hS
      · have h3 := single_le_sum (f := fun e : Sym2 (Fin n) => if e ∈ Γ i then x i else 0)
          (fun e _ => hi1 i e) he
        have h4 : x i = if e ∈ Γ i then x i else 0 := (ite_eq_left hei).symm
        exact (h4.le.trans h3).trans (le_add_of_nonneg_right h2)
      · have h3 := single_le_sum (f := fun S : Finset (Fin n) => if A i = S then x i else 0)
          (fun S _ => hi2 i S) hS
        have h4 : x i = if A i = A i then x i else 0 := (ite_eq_left rfl).symm
        exact (h4.le.trans h3).trans (le_add_of_nonneg_left h1)
  have hcr : ((crossEdges G κ).card : ℝ) ≤ (κ : ℝ) * (classes G κ).card := by
    have h := (card_crossEdges_le G κ).trans (Nat.mul_le_mul_left κ (Nat.sub_le _ 1))
    exact_mod_cast h
  have hF2 : (κ : ℝ) * F.card ≤ (κ : ℝ) * (classes G κ).card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hFr) (Nat.cast_nonneg κ)
  have hr : ((classes G κ).card : ℝ) ≤ (κ : ℝ) * (classes G κ).card := by
    have h : (classes G κ).card ≤ κ * (classes G κ).card := Nat.le_mul_of_pos_left _ hκ
    exact_mod_cast h
  have hb : ∑ e ∈ crossEdges G κ, (if e ∈ F then (1 : ℝ) else 0) = F.card := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 hF]
  have hs : ∑ e ∈ crossEdges G κ, 8 * (1 + (κ : ℝ) * if e ∈ F then (1 : ℝ) else 0) =
      8 * (((crossEdges G κ).card : ℝ) + (κ : ℝ) * F.card) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hb, sum_const, nsmul_eq_mul, mul_one]
  have h1 : ∑ i, ∑ e ∈ crossEdges G κ, (if e ∈ Γ i then x i else 0) ≤
      8 * ((κ : ℝ) * (classes G κ).card) + 8 * ((κ : ℝ) * (classes G κ).card) := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun e _ => hload e) ?_
    rw [hs]
    linarith only [hcr, hF2]
  have h2 : ∑ i, ∑ S ∈ classes G κ, (if A i = S then x i else 0) ≤
      (κ : ℝ) * (classes G κ).card * (8 * (a : ℝ) ^ 2) := by
    rw [sum_comm]
    calc ∑ S ∈ classes G κ, ∑ i, (if A i = S then x i else 0)
        ≤ ∑ _S ∈ classes G κ, 8 * (a : ℝ) ^ 2 :=
          sum_le_sum fun S hS => class_weight_le hS hF hx hconn hne hcard hload
      _ = ((classes G κ).card : ℝ) * (8 * (a : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (κ : ℝ) * (classes G κ).card * (8 * (a : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
  calc ∑ i, (x i - actW G κ K (x i) (A i))
      ≤ ∑ i, (∑ e ∈ crossEdges G κ, (if e ∈ Γ i then x i else 0) +
          ∑ S ∈ classes G κ, (if A i = S then x i else 0)) := sum_le_sum fun i _ => hpt i
    _ = ∑ i, ∑ e ∈ crossEdges G κ, (if e ∈ Γ i then x i else 0) +
          ∑ i, ∑ S ∈ classes G κ, (if A i = S then x i else 0) := sum_add_distrib
    _ ≤ (8 * ((κ : ℝ) * (classes G κ).card) + 8 * ((κ : ℝ) * (classes G κ).card)) +
          (κ : ℝ) * (classes G κ).card * (8 * (a : ℝ) ^ 2) := add_le_add h1 h2
    _ = (16 + 8 * (a : ℝ) ^ 2) * ((κ : ℝ) * (classes G κ).card) := by ring

end Inactive

/-! ## The packing at one cut level -/

/-- A probability distribution on spanning connected lists of edges of `G`. An edge has probability
at most `2/κ`, except the edges of a small set `F` of edges between classes. -/
private structure LevelPacking (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (κ : ℕ) {m : ℕ}
    (π : Fin m → ℝ) (T : Fin m → List (Edge n)) (F : Finset (Sym2 (Fin n))) : Prop where
  nonneg : ∀ i, 0 ≤ π i
  sum_one : ∑ i, π i = 1
  window : ∀ i, IsWindow (T i)
  nodup : ∀ i, (T i).Nodup
  adj : ∀ i, ∀ e ∈ T i, G.Adj e.1.1 e.1.2
  link_sub : F ⊆ crossEdges G κ
  link_card : F.card ≤ (classes G κ).card
  count_le : ∀ e : Edge n,
    (κ : ℝ) * ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) ≤
      2 * (1 + (κ : ℝ) * if edgeSym e ∈ F then (1 : ℝ) else 0)

private theorem pack_arith {κ W x : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    κ * (2 / (κ / W) * (x / W)) = 2 * x := by
  field_simp

/-- The packing exists, from the edge weight `1 + κ 1_F`. -/
private theorem exists_levelPacking (hn : 2 ≤ n) (hconn : G.Connected) {κ : ℕ} (hκ : 1 ≤ κ) :
    ∃ (m : ℕ) (π : Fin m → ℝ) (T : Fin m → List (Edge n)) (F : Finset (Sym2 (Fin n))),
      LevelPacking G κ π T F := by
  obtain ⟨F, hFc, hFr, hlink⟩ := exists_linkEdges G hconn κ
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
  set W := ∑ z ∈ G.edgeFinset, f z
  have hadj : ∀ i, 0 < π i → ∀ e ∈ T i, G.Adj e.1.1 e.1.2 := by
    intro i hi e he
    by_contra hne
    have hne' : ¬ G.Adj (edgeSwap e).1.1 (edgeSwap e).1.2 := fun h => hne h.symm
    exact weight_ne_zero_of_mem hπ0 hcount hi he
      (by simp only [hne, hne', ite_false, add_zero])
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < π i := by
    by_contra h
    push Not at h
    have h1 : ∑ i, π i ≤ 0 := sum_nonpos fun i _ => h i
    linarith only [h1, hπ1]
  have hT : ∀ i, ∃ L : List (Edge n), IsWindow L ∧ L.Nodup ∧ (∀ e ∈ L, G.Adj e.1.1 e.1.2) ∧
      ∀ e, π i * ((L.count e + L.count (edgeSwap e) : ℕ) : ℝ) =
        π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) := by
    intro i
    rcases (hπ0 i).eq_or_lt with h | h
    · exact ⟨T i₀, (hwin i₀).1, (hwin i₀).2, hadj i₀ hi₀, fun e => by
        rw [← h, zero_mul, zero_mul]⟩
    · exact ⟨T i, (hwin i).1, (hwin i).2, hadj i h, fun _ => rfl⟩
  choose T' h1 h2 h3 h4 using hT
  refine ⟨m, π, T', F, hπ0, hπ1, h1, h2, h3, hFc, (Nat.le_succ _).trans hFr, fun e => ?_⟩
  rw [sum_congr rfl fun i _ => h4 i e]
  have hsw : edgeSym (edgeSwap e) = edgeSym e := Sym2.eq_swap
  have hval : (if G.Adj e.1.1 e.1.2 then f (edgeSym e) / (2 * W) else 0) +
      (if G.Adj (edgeSwap e).1.1 (edgeSwap e).1.2 then f (edgeSym (edgeSwap e)) / (2 * W)
        else 0) ≤ f (edgeSym e) / W := by
    rw [hsw]
    by_cases ha : G.Adj e.1.1 e.1.2
    · have ha' : G.Adj (edgeSwap e).1.1 (edgeSwap e).1.2 := ha.symm
      rw [ite_eq_left ha, ite_eq_left ha']
      exact le_of_eq (by ring)
    · have ha' : ¬ G.Adj (edgeSwap e).1.1 (edgeSwap e).1.2 := fun h => ha h.symm
      rw [ite_eq_right ha, ite_eq_right ha', add_zero]
      exact div_nonneg (hf0 _) hW.le
  have hc0 : 0 ≤ 2 / ((κ : ℝ) / W) := (div_pos two_pos (div_pos hκ0 hW)).le
  calc (κ : ℝ) * ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ)
      ≤ (κ : ℝ) * (2 / ((κ : ℝ) / W) * (f (edgeSym e) / W)) :=
        mul_le_mul_of_nonneg_left
          ((hcount e).trans (mul_le_mul_of_nonneg_left hval hc0)) hκ0.le
    _ = 2 * f (edgeSym e) := pack_arith hκ0 hW
    _ = 2 * (1 + (κ : ℝ) * if edgeSym e ∈ F then (1 : ℝ) else 0) := rfl

/-! ## The blocks of the lists of a packing -/

private theorem ivBlock_facts {L : List (Edge n)} (VP : VPath L) {M s : ℕ} (hM : 1 ≤ M)
    (hMn : 2 * M ≤ n) (hs : s < ivN n M) :
    ConnOn (ivEdges VP (ivLo M s) (ivHi n M s)) (ivVerts VP (ivLo M s) (ivHi n M s)) ∧
      2 * M ≤ (ivVerts VP (ivLo M s) (ivHi n M s)).card ∧
      (ivVerts VP (ivLo M s) (ivHi n M s)).card ≤ 9 * M + 1 := by
  have h1 := two_mul_le_ivHi_sub_ivLo hM hMn hs
  have h2 := ivHi_le hM hMn hs
  have h3 := ivHi_sub_ivLo_lt hM hMn hs
  have h4 : ivLo M s + 2 ≤ ivHi n M s := by omega
  have h5 := le_card_ivVerts VP h4 h2
  have h6 := card_ivVerts_le VP h4 h2
  exact ⟨connOn_ivEdges VP h4 h2, by omega, by omega⟩

private theorem ivBlock_nonempty {L : List (Edge n)} (VP : VPath L) {M s : ℕ} (hM : 1 ≤ M)
    (hMn : 2 * M ≤ n) (hs : s < ivN n M) : (ivVerts VP (ivLo M s) (ivHi n M s)).Nonempty := by
  have h := (ivBlock_facts VP hM hMn hs).2.1
  exact card_pos.1 (by omega)

section Packing

variable {m κ : ℕ} {π : Fin m → ℝ} {T : Fin m → List (Edge n)} {F : Finset (Sym2 (Fin n))}

/-- The sites of the block `s` of the list `i`, for `p = (i, s)`. -/
private abbrev trA (VP : ∀ i, VPath (T i)) (M : ℕ) (p : Fin m × Fin (ivN n M)) :
    Finset (Fin n) := ivVerts (VP p.1) (ivLo M p.2) (ivHi n M p.2)

/-- The edges of the block `s` of the list `i`, for `p = (i, s)`. -/
private abbrev trE (VP : ∀ i, VPath (T i)) (M : ℕ) (p : Fin m × Fin (ivN n M)) :
    Finset (Sym2 (Fin n)) := ivEdges (VP p.1) (ivLo M p.2) (ivHi n M p.2)

private theorem tree_load_edge (h : LevelPacking G κ π T F) (VP : ∀ i, VPath (T i)) {M : ℕ}
    (hM : 1 ≤ M) (hMn : 2 * M ≤ n) (e : Edge n) :
    ∑ i : Fin m, ∑ s : Fin (ivN n M),
        (if edgeSym e ∈ ivEdges (VP i) (ivLo M s) (ivHi n M s) then (κ : ℝ) * π i else 0) ≤
      8 * (1 + (κ : ℝ) * if edgeSym e ∈ F then (1 : ℝ) else 0) := by
  have hin : ∀ i, ∑ s : Fin (ivN n M),
      (if edgeSym e ∈ ivEdges (VP i) (ivLo M s) (ivHi n M s) then (κ : ℝ) * π i else 0) ≤
      (κ : ℝ) * (π i * (4 * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ))) := by
    intro i
    have h4 := card_blocks_mem_le_count (VP i) (h.nodup i) hM hMn e
    have h5 : (((range (ivN n M)).filter fun s =>
        edgeSym e ∈ ivEdges (VP i) (ivLo M s) (ivHi n M s)).card : ℝ) ≤
        4 * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) := by
      exact_mod_cast h4
    rw [Fin.sum_univ_eq_sum_range (fun s =>
        if edgeSym e ∈ ivEdges (VP i) (ivLo M s) (ivHi n M s) then (κ : ℝ) * π i else 0)
        (ivN n M), ← sum_filter, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h5
      (mul_nonneg (Nat.cast_nonneg κ) (h.nonneg i))).trans (le_of_eq ?_)
    ring
  calc ∑ i : Fin m, ∑ s : Fin (ivN n M),
        (if edgeSym e ∈ ivEdges (VP i) (ivLo M s) (ivHi n M s) then (κ : ℝ) * π i else 0)
      ≤ ∑ i, (κ : ℝ) * (π i * (4 * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ))) :=
        sum_le_sum fun i _ => hin i
    _ = 4 * ((κ : ℝ) * ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ)) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ 4 * (2 * (1 + (κ : ℝ) * if edgeSym e ∈ F then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left (h.count_le e) (by norm_num)
    _ = 8 * (1 + (κ : ℝ) * if edgeSym e ∈ F then (1 : ℝ) else 0) := by ring

/-- The load of all blocks, active or not. -/
private theorem tree_load (h : LevelPacking G κ π T F) (VP : ∀ i, VPath (T i)) {M : ℕ}
    (hM : 1 ≤ M) (hMn : 2 * M ≤ n) (z : Sym2 (Fin n)) :
    ∑ p : Fin m × Fin (ivN n M), (if z ∈ trE VP M p then (κ : ℝ) * π p.1 else 0) ≤
      8 * (1 + (κ : ℝ) * if z ∈ F then (1 : ℝ) else 0) := by
  refine (Fintype.sum_prod_type (fun p : Fin m × Fin (ivN n M) =>
    if z ∈ trE VP M p then (κ : ℝ) * π p.1 else 0)).le.trans ?_
  induction z using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      have hnot : ∀ i (s : Fin (ivN n M)), s(u, u) ∉ ivEdges (VP i) (ivLo M s) (ivHi n M s) := by
        intro i s hs
        obtain ⟨j, _, hj⟩ := mem_biUnion.1 hs
        exact segEdges_not_diag (VP i) j _ hj (Sym2.mk_isDiag_iff.2 rfl)
      refine le_trans (le_of_eq (sum_eq_zero fun i _ => sum_eq_zero fun s _ =>
        ite_eq_right (hnot i s))) ?_
      refine mul_nonneg (by norm_num) (add_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg κ) ?_))
      split_ifs
      exacts [zero_le_one, le_rfl]
    · exact tree_load_edge h VP hM hMn ⟨(u, v), huv⟩

/-- The active blocks have load `8`. -/
private theorem treeBlocks_load (h : LevelPacking G κ π T F) (VP : ∀ i, VPath (T i)) {M : ℕ}
    (hM : 1 ≤ M) (hMn : 2 * M ≤ n) (K : ℕ) (z : Sym2 (Fin n)) :
    ∑ p : Fin m × Fin (ivN n M),
      (if z ∈ trE VP M p then actW G κ K ((κ : ℝ) * π p.1) (trA VP M p) else 0) ≤ 8 := by
  by_cases hz : z ∈ F
  · refine le_trans (le_of_eq (sum_eq_zero fun p _ => ?_)) (by norm_num)
    by_cases hp : z ∈ trE VP M p
    · rw [ite_eq_left hp]
      exact actW_of_not
        (not_act_of_cross (ivBlock_facts (VP p.1) hM hMn p.2.2).1 hp (h.link_sub hz))
    · exact ite_eq_right hp
  · have h1 := tree_load h VP hM hMn z
    rw [ite_eq_right hz, mul_zero, add_zero, mul_one] at h1
    refine le_trans (sum_le_sum fun p _ => ?_) h1
    split_ifs
    · exact actW_le (mul_nonneg (Nat.cast_nonneg κ) (h.nonneg p.1))
    · exact le_rfl

/-- The family of the active blocks of a packing. The block `s` of the list `i` has weight
`κ π i`. -/
private def treeBlocks (h : LevelPacking G κ π T F) (VP : ∀ i, VPath (T i)) {M : ℕ} (hM : 1 ≤ M)
    (hMn : 2 * M ≤ n) (ha : a = 9 * M + 1) (K : ℕ) : WBlocks G a 8 where
  ι := Fin m × Fin (ivN n M)
  fin := inferInstance
  w p := actW G κ K ((κ : ℝ) * π p.1) (trA VP M p)
  A p := trA VP M p
  Γ p := trE VP M p
  w_nonneg p := actW_nonneg (mul_nonneg (Nat.cast_nonneg κ) (h.nonneg p.1))
  conn p := (ivBlock_facts (VP p.1) hM hMn p.2.2).1
  sub p := ivEdges_subset_of_adj (VP p.1) (h.adj p.1)
  ne p := nonempty_of_conn (ivBlock_facts (VP p.1) hM hMn p.2.2).1
    (ivBlock_nonempty (VP p.1) hM hMn p.2.2)
  card_le p := (ivBlock_facts (VP p.1) hM hMn p.2.2).2.2.trans ha.ge
  load z := treeBlocks_load h VP hM hMn K z

/-- The bound of `y` along each list, averaged over the packing. -/
private theorem avg_y_le (h : LevelPacking G κ π T F) (VP : ∀ i, VPath (T i)) {M : ℕ}
    {D : Finset (Fin n) → ℝ} {y : ℝ}
    (hy : ∀ i, y ≤ 2 * ∑ s ∈ range (ivN n M), D (ivVerts (VP i) (ivLo M s) (ivHi n M s))) :
    (κ : ℝ) * y ≤ 2 * ∑ p : Fin m × Fin (ivN n M), (κ : ℝ) * π p.1 * D (trA VP M p) := by
  have h1 : ∀ i, π i * y ≤
      π i * (2 * ∑ s : Fin (ivN n M), D (ivVerts (VP i) (ivLo M s) (ivHi n M s))) := by
    intro i
    have h2 : ∑ s : Fin (ivN n M), D (ivVerts (VP i) (ivLo M s) (ivHi n M s)) =
        ∑ s ∈ range (ivN n M), D (ivVerts (VP i) (ivLo M s) (ivHi n M s)) :=
      Fin.sum_univ_eq_sum_range (fun s => D (ivVerts (VP i) (ivLo M s) (ivHi n M s))) (ivN n M)
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hy i) (h.nonneg i)
  have h3 : y ≤
      ∑ i, π i * (2 * ∑ s : Fin (ivN n M), D (ivVerts (VP i) (ivLo M s) (ivHi n M s))) := by
    calc y = (∑ i, π i) * y := by rw [h.sum_one, one_mul]
      _ = ∑ i, π i * y := sum_mul _ _ _
      _ ≤ _ := sum_le_sum fun i _ => h1 i
  calc (κ : ℝ) * y
      ≤ (κ : ℝ) *
          ∑ i, π i * (2 * ∑ s : Fin (ivN n M), D (ivVerts (VP i) (ivLo M s) (ivHi n M s))) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg κ)
    _ = 2 * ∑ i, ∑ s : Fin (ivN n M),
          (κ : ℝ) * π i * D (ivVerts (VP i) (ivLo M s) (ivHi n M s)) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]
        ring
    _ = 2 * ∑ p : Fin m × Fin (ivN n M), (κ : ℝ) * π p.1 * D (trA VP M p) :=
        congrArg (fun x : ℝ => 2 * x) (Fintype.sum_prod_type (fun p : Fin m × Fin (ivN n M) =>
          (κ : ℝ) * π p.1 * D (trA VP M p))).symm

/-- The total weight of the blocks that are not active, with the error `phi0`. -/
private theorem inactive_total_le (h : LevelPacking G κ π T F) (VP : ∀ i, VPath (T i))
    {M c K : ℕ} (hM : 1 ≤ M) (hMn : 2 * M ≤ n) (ha : a = 9 * M + 1) (hκ : 1 ≤ κ) (haK : a < K)
    (hKn : K < n) (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) :
    ∑ p : Fin m × Fin (ivN n M),
        ((κ : ℝ) * π p.1 - actW G κ K ((κ : ℝ) * π p.1) (trA VP M p)) ≤
      (16 + 8 * (a : ℝ) ^ 2) * ((κ : ℝ) * phi0 G c κ) := by
  have hcard : ∀ p : Fin m × Fin (ivN n M), (trA VP M p).card ≤ a := fun p =>
    (ivBlock_facts (VP p.1) hM hMn p.2.2).2.2.trans ha.ge
  have hne : ∀ p : Fin m × Fin (ivN n M), (trA VP M p).Nonempty := fun p =>
    ivBlock_nonempty (VP p.1) hM hMn p.2.2
  unfold phi0
  split_ifs with hκc
  · refine le_trans (le_of_eq (sum_eq_zero fun p _ => ?_)) (by simp)
    have hact : Act G κ K (trA VP M p) := by
      rw [hκc]
      exact act_of_cut hcut (hne p) ((hcard p).trans_lt haK) hKn
    rw [actW_of_act hact, sub_self]
  · exact inactive_sum_le (x := fun p : Fin m × Fin (ivN n M) => (κ : ℝ) * π p.1)
      (A := trA VP M) (Γ := trE VP M) (by omega) haK hκ h.link_sub h.link_card
      (fun p => mul_nonneg (Nat.cast_nonneg κ) (h.nonneg p.1))
      (fun p => (ivBlock_facts (VP p.1) hM hMn p.2.2).1)
      (fun p => ivEdges_subset_of_adj (VP p.1) (h.adj p.1)) hne hcard (tree_load h VP hM hMn)

/-- Truncating nonnegative weights costs at most `Dmax` times the weight removed. -/
private theorem sum_split_le {ι : Type} [Fintype ι] {κ K : ℕ} {x : ι → ℝ}
    {A : ι → Finset (Fin n)} {D : Finset (Fin n) → ℝ} {Dmax : ℝ} (hx : ∀ i, 0 ≤ x i)
    (hD : ∀ i, D (A i) ≤ Dmax) :
    ∑ i, x i * D (A i) ≤ ∑ i, actW G κ K (x i) (A i) * D (A i) +
      Dmax * ∑ i, (x i - actW G κ K (x i) (A i)) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h1 := mul_le_mul_of_nonneg_left (hD i)
    (sub_nonneg.2 (actW_le (G := G) (κ := κ) (K := K) (A := A i) (hx i)))
  linarith only [h1]

private theorem treeBlocks_isLevel (h : LevelPacking G κ π T F) (VP : ∀ i, VPath (T i))
    {M c K : ℕ} (hM : 1 ≤ M) (hMn : 2 * M ≤ n) (ha : a = 9 * M + 1) (hκ : 1 ≤ κ) (haK : a < K)
    (hKn : K < n) (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) :
    IsLevelFamily c κ K M (treeBlocks h VP hM hMn ha K) := by
  refine ⟨?_, fun p : Fin m × Fin (ivN n M) => (ivBlock_facts (VP p.1) hM hMn p.2.2).2.1, ?_⟩
  · intro p hp
    by_contra hna
    exact hp (actW_of_not hna)
  · intro D y Dmax hD hDmax hy
    have h1 := avg_y_le h VP (M := M) (D := D) (y := y) fun i =>
      hy (T i) (h.window i) (h.nodup i) (h.adj i) (VP i)
    have h2 := sum_split_le (G := G) (κ := κ) (K := K)
      (x := fun p : Fin m × Fin (ivN n M) => (κ : ℝ) * π p.1) (A := trA VP M) (D := D)
      (Dmax := Dmax) (fun p => mul_nonneg (Nat.cast_nonneg κ) (h.nonneg p.1))
      (fun p => hDmax _ ((ivBlock_facts (VP p.1) hM hMn p.2.2).2.2.trans ha.ge))
    have hD0 : 0 ≤ Dmax := (hD ∅).trans (hDmax ∅ (by simp))
    have h3 := mul_le_mul_of_nonneg_left
      (inactive_total_le h VP hM hMn ha hκ haK hKn hcut) hD0
    change (κ : ℝ) * y ≤ 2 * ∑ p : Fin m × Fin (ivN n M),
      actW G κ K ((κ : ℝ) * π p.1) (trA VP M p) * D (trA VP M p) +
        2 * Dmax * ((16 + 8 * (a : ℝ) ^ 2) * ((κ : ℝ) * phi0 G c κ))
    have h4 := h2.trans (add_le_add le_rfl h3)
    calc (κ : ℝ) * y
        ≤ 2 * ∑ p : Fin m × Fin (ivN n M), (κ : ℝ) * π p.1 * D (trA VP M p) := h1
      _ ≤ 2 * (∑ p : Fin m × Fin (ivN n M),
            actW G κ K ((κ : ℝ) * π p.1) (trA VP M p) * D (trA VP M p) +
              Dmax * ((16 + 8 * (a : ℝ) ^ 2) * ((κ : ℝ) * phi0 G c κ))) :=
          mul_le_mul_of_nonneg_left h4 zero_le_two
      _ = _ := by ring

end Packing

/-- **Active blocks from a packing of trees.** -/
theorem exists_levelBlocks (hn : 2 ≤ n) (hconn : G.Connected) {c κ M K : ℕ} (hc : 1 ≤ c) (hκ : c ≤ κ)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) (hM : 1 ≤ M) (ha : a = 9 * M + 1)
    (haK : a < K) (hKn : K < n) : ∃ W : WBlocks G a 8, IsLevelFamily c κ K M W := by
  have hMn : 2 * M ≤ n := by omega
  obtain ⟨m, π, T, F, h⟩ := exists_levelPacking hn hconn (hc.trans hκ)
  have hVP : ∀ i, Nonempty (VPath (T i)) := fun i => vPath_exists hn (h.window i)
  exact ⟨treeBlocks h (fun i => (hVP i).some) hM hMn ha K,
    treeBlocks_isLevel h _ hM hMn ha (hc.trans hκ) haK hKn hcut⟩

/-! ## Weighted sums over a family -/

section FamSum

variable {ℓ ℓ' ℓ₁ ℓ₂ : ℝ}

/-- The weighted sum of a function of the sites and edges of a block. -/
private def famSum (W : WBlocks G a ℓ) (g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ) : ℝ :=
  ∑ i, W.w i * g (W.A i) (W.Γ i)

omit [DecidableRel G.Adj] in
private theorem famSum_mono (W : WBlocks G a ℓ) (h : ℓ ≤ ℓ')
    (g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ) : famSum (W.mono h) g = famSum W g := rfl

omit [DecidableRel G.Adj] in
private theorem famSum_sum (W₁ : WBlocks G a ℓ₁) (W₂ : WBlocks G a ℓ₂)
    (g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ) :
    famSum (W₁.sum W₂) g = famSum W₁ g + famSum W₂ g :=
  Fintype.sum_sum_type (fun i : W₁.ι ⊕ W₂.ι =>
    (W₁.sum W₂).w i * g ((W₁.sum W₂).A i) ((W₁.sum W₂).Γ i))

omit [DecidableRel G.Adj] in
private theorem famSum_scale (W : WBlocks G a ℓ) {x : ℝ} (hx : 0 ≤ x)
    (g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ) :
    famSum (W.scale hx) g = x * famSum W g := by
  change ∑ i : W.ι, x * W.w i * g (W.A i) (W.Γ i) = x * ∑ i : W.ι, W.w i * g (W.A i) (W.Γ i)
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

omit [DecidableRel G.Adj] in
private theorem famSum_nonneg (W : WBlocks G a ℓ)
    {g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ} (hg : ∀ A Γ, 0 ≤ g A Γ) :
    0 ≤ famSum W g := sum_nonneg fun i _ => mul_nonneg (W.w_nonneg i) (hg _ _)

private theorem famSum_toW (B : Blocks G a mult)
    (g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ) :
    famSum B.toW g = ∑ f ∈ G.edgeFinset, g (B.A f) (B.Γ f) := by
  have h : ∑ f ∈ G.edgeFinset, g (B.A f) (B.Γ f) =
      ∑ i : B.toW.ι, g (B.toW.A i) (B.toW.Γ i) :=
    Finset.sum_subtype (p := fun f => f ∈ G.edgeFinset) G.edgeFinset (fun _ => Iff.rfl)
      fun f => g (B.A f) (B.Γ f)
  calc famSum B.toW g = ∑ i : B.toW.ι, g (B.toW.A i) (B.toW.Γ i) :=
        sum_congr rfl fun i _ => one_mul _
    _ = ∑ f ∈ G.edgeFinset, g (B.A f) (B.Γ f) := h.symm

omit [DecidableRel G.Adj] in
private theorem famSum_treeSum_zero (W : ℕ → WBlocks G a 8)
    (g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ) :
    famSum (treeSum W 0) g = famSum (W 0) g := by
  have h : treeSum W 0 = (W 0).mono (by norm_num) := rfl
  rw [h, famSum_mono]

omit [DecidableRel G.Adj] in
private theorem famSum_treeSum_succ (W : ℕ → WBlocks G a 8) (l : ℕ)
    (g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ) :
    famSum (treeSum W (l + 1)) g = 1 / 2 * famSum (treeSum W l) g + famSum (W (l + 1)) g := by
  have h : treeSum W (l + 1) =
      (((treeSum W l).scale (x := 1 / 2) (by norm_num)).sum (W (l + 1))).mono (by norm_num) := rfl
  rw [h, famSum_mono, famSum_sum, famSum_scale]

private theorem famSum_levFam (B : Blocks G a mult) (W : ℕ → WBlocks G a 8) (l : ℕ)
    (g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ) :
    famSum (levFam B W l) g = famSum B.toW g + famSum (treeSum W l) g := by
  unfold levFam
  exact famSum_sum B.toW (treeSum W l) g

omit [DecidableRel G.Adj] in
/-- The family `treeSum W l` contains `W l`. -/
private theorem famSum_le_treeSum (W : ℕ → WBlocks G a 8) (l : ℕ)
    {g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ} (hg : ∀ A Γ, 0 ≤ g A Γ) :
    famSum (W l) g ≤ famSum (treeSum W l) g := by
  cases l with
  | zero => exact (famSum_treeSum_zero W g).ge
  | succ l =>
    rw [famSum_treeSum_succ]
    have h := famSum_nonneg (treeSum W l) hg
    linarith only [h]

private theorem famSum_levFam_le (B : Blocks G a mult) (W : ℕ → WBlocks G a 8) (l : ℕ)
    {g : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ} (hg : ∀ A Γ, 0 ≤ g A Γ) :
    famSum (levFam B W l) g ≤ 2 * famSum (levFam B W (l + 1)) g := by
  rw [famSum_levFam B W l, famSum_levFam B W (l + 1), famSum_treeSum_succ]
  have h1 := famSum_nonneg B.toW hg
  have h2 := famSum_nonneg (W (l + 1)) hg
  linarith only [h1, h2]

private theorem WLS_eq_famSum {d : DC} (W : WBlocks G a ℓ) (κ K : ℕ) (mu : ℝ)
    (σ : State (Fin n) → ℝ) (m : ℕ) :
    WLS d W κ K mu σ m = famSum W fun A Γ =>
      actW G κ K (gLev G κ K d.lam G.edgeFinset.card mu σ m (A, Γ, A.card)) A := by
  unfold WLS
  exact (sum_filter_act (G := G) (κ := κ) (K := K) univ W.A fun i =>
    W.w i * gLev G κ K d.lam G.edgeFinset.card mu σ m (wstart W i)).trans
      (sum_congr rfl fun i _ => actW_mul _ _ _)

/-- Exchange of the sums over blocks and edges. -/
private theorem sum_mul_edgeSum_le (W : WBlocks G a ℓ) {f : Sym2 (Fin n) → ℝ}
    (hf : ∀ z, 0 ≤ f z) :
    ∑ i, W.w i * ∑ z ∈ W.Γ i, f z ≤ ℓ * ∑ z ∈ G.edgeFinset, f z := by
  have h1 : ∀ i, ∑ z ∈ G.edgeFinset, (if z ∈ W.Γ i then W.w i else 0) * f z =
      W.w i * ∑ z ∈ W.Γ i, f z := by
    intro i
    have hfil : G.edgeFinset.filter (fun z => z ∈ W.Γ i) = W.Γ i := by
      ext z
      simp only [mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨fun h => h.2, fun h => ⟨W.sub i h, h⟩⟩
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter, hfil, mul_sum]
  calc ∑ i, W.w i * ∑ z ∈ W.Γ i, f z
      = ∑ i, ∑ z ∈ G.edgeFinset, (if z ∈ W.Γ i then W.w i else 0) * f z :=
        sum_congr rfl fun i _ => (h1 i).symm
    _ = ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ W.Γ i then W.w i else 0)) * f z := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => (sum_mul _ _ _).symm
    _ ≤ ∑ z ∈ G.edgeFinset, ℓ * f z :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (W.load z) (hf z)
    _ = ℓ * ∑ z ∈ G.edgeFinset, f z := (mul_sum _ _ _).symm

end FamSum

open Classical in
/-- The active blocks of the family of level `l` contain the active blocks of the edges and the blocks of `W l`. -/
theorem levFam_ge (B : Blocks G a mult) (W : ℕ → WBlocks G a 8) (l : ℕ) {κ K : ℕ} {F : Finset (Fin n) → ℝ}
    (hF : ∀ A, 0 ≤ F A) (hact : ∀ i, (W l).w i ≠ 0 → Act G κ K ((W l).A i)) :
    ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)), F (B.A f) + ∑ i, (W l).w i * F ((W l).A i) ≤
      ∑ i ∈ univ.filter (fun i => Act G κ K ((levFam B W l).A i)), (levFam B W l).w i * F ((levFam B W l).A i) := by
  have hg : ∀ (A : Finset (Fin n)) (_ : Finset (Sym2 (Fin n))), 0 ≤ actW G κ K (F A) A :=
    fun A _ => actW_nonneg (hF A)
  have h1 : ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)), F (B.A f) =
      famSum B.toW fun A _ => actW G κ K (F A) A :=
    (sum_filter_act (G := G) (κ := κ) (K := K) G.edgeFinset B.A fun f => F (B.A f)).trans
      (famSum_toW B fun A _ => actW G κ K (F A) A).symm
  have h2 : ∑ i, (W l).w i * F ((W l).A i) = famSum (W l) fun A _ => actW G κ K (F A) A := by
    unfold famSum
    refine sum_congr rfl fun i _ => ?_
    change (W l).w i * F ((W l).A i) = (W l).w i * actW G κ K (F ((W l).A i)) ((W l).A i)
    by_cases h : (W l).w i = 0
    · rw [h, zero_mul, zero_mul]
    · rw [actW_of_act (hact i h)]
  have h3 : ∑ i ∈ univ.filter (fun i => Act G κ K ((levFam B W l).A i)),
      (levFam B W l).w i * F ((levFam B W l).A i) =
      famSum (levFam B W l) fun A _ => actW G κ K (F A) A :=
    (sum_filter_act (G := G) (κ := κ) (K := K) univ (levFam B W l).A fun i =>
      (levFam B W l).w i * F ((levFam B W l).A i)).trans
        (sum_congr rfl fun i _ => actW_mul _ _ _)
  rw [h1, h2, h3, famSum_levFam]
  exact add_le_add le_rfl (famSum_le_treeSum W l hg)

/-- Passing from the family of level `l` to that of level `l + 1`, at one cut level. -/
theorem WLS_levFam_le_two_mul {d : DC} (hd : d.Valid) (hE : (0 : ℝ) < G.edgeFinset.card) (B : Blocks G a mult)
    (W : ℕ → WBlocks G a 8) (l : ℕ) {κ K : ℕ} {mu : ℝ} (hmu : 0 ≤ mu) {σ : State (Fin n) → ℝ}
    (hσ : ∀ s, Act G κ K s.1 → 0 ≤ σ s) (m : ℕ) :
    WLS d (levFam B W l) κ K mu σ m ≤ 2 * WLS d (levFam B W (l + 1)) κ K mu σ m := by
  rw [WLS_eq_famSum (levFam B W l), WLS_eq_famSum (levFam B W (l + 1))]
  refine famSum_levFam_le B W l fun A Γ => ?_
  by_cases h : Act G κ K A
  · have h1 : 0 ≤ gLev G κ K d.lam G.edgeFinset.card mu σ m (A, Γ, A.card) :=
      gLev_nonneg hd.lam_pos.le hE hmu bd_le_E (stepInv_act κ K) hσ m h
    exact h1.trans_eq (actW_of_act h).symm
  · exact (actW_of_not h).ge

/-- **The global entropy at one cut level.** The coefficient of the gate entropies is `16 a'`. -/
theorem static_c {d : DC} {M : ℕ} (hd : TreeValid d M) (Y : TreeData d M G) {c K κ : ℕ} {W : WBlocks G d.a 8}
    (hW : IsLevelFamily c κ K M W) (t : ℕ) :
    κ * Y.y t ≤ 16 * d.a' * ∑ z ∈ G.edgeFinset, Y.dd t z + 2 * d.h * ∑ i, W.w i * Y.H t (W.A i) +
      2 * d.cI * d.a * (16 + 8 * (d.a : ℝ) ^ 2) * (κ * phi0 G c κ) := by
  obtain ⟨-, -, hcI, -, -, ha', -, -⟩ := hd.valid.nonneg
  have h1 := hW.average (Y.DB t) (Y.y t) (d.cI * d.a) (Y.DB_nonneg t)
    (fun A hA => (Y.DB_index t A).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hA) hcI)) (Y.y_blocks t)
  have h2 : ∀ i, W.w i * Y.DB t (W.A i) ≤
      d.a' * (W.w i * ∑ e ∈ W.Γ i, Y.dd t e) + d.h * (W.w i * Y.H t (W.A i)) := by
    intro i
    have h := mul_le_mul_of_nonneg_left (Y.DB_block t (W.Γ i) (W.A i) (W.sub i) (W.conn i) (W.ne i)
      (hW.size i) (W.card_le i)) (W.w_nonneg i)
    exact h.trans (le_of_eq (by ring))
  have h3 : ∑ i, W.w i * Y.DB t (W.A i) ≤
      d.a' * ∑ i, W.w i * ∑ e ∈ W.Γ i, Y.dd t e + d.h * ∑ i, W.w i * Y.H t (W.A i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => h2 i
  have h4 := mul_le_mul_of_nonneg_left (sum_mul_edgeSum_le W (Y.dd_nonneg t))
    (zero_le_one.trans ha')
  have h5 : ∑ i, W.w i * Y.DB t (W.A i) ≤
      d.a' * (8 * ∑ z ∈ G.edgeFinset, Y.dd t z) + d.h * ∑ i, W.w i * Y.H t (W.A i) :=
    h3.trans (add_le_add h4 le_rfl)
  refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left h5 zero_le_two) le_rfl).trans
    (le_of_eq ?_))
  ring

end StrongKDesign.ScaleChain

end
