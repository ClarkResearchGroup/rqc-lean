import Misc.Designs.Sharpenings.GridSpeed.Grid
import Misc.Designs.Sharpenings.GridStrongRel.Fold

/-!
# Layers of the support chain on the grid

Expectations over the support chain of the layers `a, …, a + n - 1` of the brickwork (`GridWeak.slab`).

## Main results

* `slab_add`, `slab_congr`, `brickwork_eq_slab`: lists of layers.
* `suppEx_perm`: the order of disjoint gates does not matter.
* `suppEx_mono_cone`: in `n` layers a site moves in the direction `i` at most by the number `cnt σ a n i` of layers of
  this direction (`InCone`), and only maps with this property matter in an expectation.
* `suppEx_reverse`: the reversed circuit is brickwork with the layer order `backOrder`.
* `ex_eq_suppEx`: duality between the voter model and the support chain, for single sites.
-/

open Finset

noncomputable section

namespace StrongDesign.GridFront

open GridSpeed (dig cnt miss siteLag_le_of_tiles)
open GridWeak (slab box)
open Graphical (Mark Meets suppMap)

variable {n q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## Lists of layers -/

theorem brickwork_eq_slab (L D T : ℕ) (σ : ℕ → Fin D × Fin 2) : brickwork L D T σ = slab L D σ 0 T := by
  unfold brickwork slab
  rw [List.range_eq_range']

theorem slab_add (L : ℕ) (σ : ℕ → Fin D × Fin 2) (a m n : ℕ) :
    slab L D σ a (m + n) = slab L D σ a m ++ slab L D σ (a + m) n := by
  unfold slab
  rw [← List.range'_append_1, List.flatMap_append]

/-- One more layer, which acts first. -/
theorem slab_succ (L : ℕ) (σ : ℕ → Fin D × Fin 2) (a m : ℕ) :
    slab L D σ a (m + 1) = slab L D σ a m ++ brickLayer L D (σ (a + m)).1 (σ (a + m)).2 := by
  unfold slab
  rw [List.range'_1_concat, List.flatMap_append, List.flatMap_singleton]

theorem slab_congr (L : ℕ) {σ σ' : ℕ → Fin D × Fin 2} {a a' n : ℕ} (h : ∀ k < n, σ (a + k) = σ' (a' + k)) :
    slab L D σ a n = slab L D σ' a' n := by
  induction n with
  | zero =>
    unfold slab
    rw [List.range'_zero, List.range'_zero, List.flatMap_nil, List.flatMap_nil]
  | succ n ih =>
    rw [slab_succ L σ a n, slab_succ L σ' a' n, ih fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

/-! ## The order of disjoint gates -/

/-- The order of the gates inside a layer does not matter. -/
theorem suppEx_perm (q : ℕ) {S S' : List (Edge n)} (h : S.Perm S') (hS : S.Pairwise GateDisjoint)
    (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) : suppEx q S F = suppEx q S' F := by
  induction S generalizing S' F with
  | nil =>
    cases S' with
    | nil => rfl
    | cons e S' => exact absurd (h.mem_iff.2 List.mem_cons_self) List.not_mem_nil
  | cons e S ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hS
    have he : e ∈ S' := h.mem_iff.1 List.mem_cons_self
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
    have hp : S.Perm (l₁ ++ l₂) := (h.trans List.perm_middle).cons_inv
    have hd : ∀ f ∈ l₁, GateDisjoint e f := fun f hf => h1 f (hp.mem_iff.2 (List.mem_append.2 (Or.inl hf)))
    rw [GridSharp.suppEx_front hd, suppEx_cons q e S F, suppEx_cons q e (l₁ ++ l₂) F]
    exact sum_congr rfl fun mk _ => congrArg (Graphical.wt q mk * ·)
      (ih hp h2 fun φ => F (Graphical.gateS e mk ∘ φ))

/-- Permutations of the gates in each block of disjoint gates. -/
private theorem suppEx_flatMap_perm (q : ℕ) {G G' : ℕ → List (Edge n)} (h : ∀ t, (G t).Perm (G' t))
    (hG : ∀ t, (G t).Pairwise GateDisjoint) (l : List ℕ) (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q (l.flatMap G) F = suppEx q (l.flatMap G') F := by
  induction l generalizing F with
  | nil => rw [List.flatMap_nil, List.flatMap_nil]
  | cons t l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, suppEx_append, suppEx_append, ih]
    exact congrArg (suppEx q (l.flatMap G')) (funext fun φ' => suppEx_perm q (h t) (hG t) fun φ => F (φ ∘ φ'))

/-! ## The light cone -/

private theorem cnt_succ (σ : ℕ → Fin D × Fin 2) (a m : ℕ) (i : Fin D) :
    cnt σ a (m + 1) i = cnt σ a m i + if (σ (a + m)).1 = i then 1 else 0 := by
  unfold cnt
  exact Nat.count_succ _ _

theorem sum_cnt (σ : ℕ → Fin D × Fin 2) (a n : ℕ) : ∑ i, cnt σ a n i = n := by
  induction n with
  | zero => exact sum_eq_zero fun i _ => by simp only [cnt, Nat.count_zero]
  | succ n ih =>
    rw [sum_congr rfl fun i _ => cnt_succ σ a n i, sum_add_distrib, ih, sum_ite_eq, ite_eq_left (mem_univ _)]

theorem cnt_le (σ : ℕ → Fin D × Fin 2) (a n : ℕ) (i : Fin D) : cnt σ a n i ≤ n :=
  (single_le_sum (f := cnt σ a n) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (sum_cnt σ a n)

/-- Light cone: every site of `φ A` has a site of `A` near it, in the direction `i` within the number of layers of this
direction. -/
def InCone (σ : ℕ → Fin D × Fin 2) (a n : ℕ) (φ : Finset (Fin (L ^ D)) → Finset (Fin (L ^ D))) : Prop :=
  ∀ A, ∀ y ∈ φ A, ∃ x ∈ A, ∀ i, dig y i ≤ dig x i + cnt σ a n i ∧ dig x i ≤ dig y i + cnt σ a n i

/-- The coordinates of the two ends of a gate. -/
private theorem dig_gate {j : Fin D} {p : Fin 2} {e : Edge (L ^ D)} (he : e ∈ brickLayer L D j p) (i : Fin D) :
    dig e.1.2 i = dig e.1.1 i + if j = i then 1 else 0 := by
  obtain ⟨x, hx, -, rfl⟩ := GridDBrick.mem_brickLayer he
  obtain ⟨h1, h2⟩ := GridSpeed.dig_brickGate hx
  by_cases hi : j = i
  · rw [ite_eq_left hi, ← hi]
    exact h1
  · rw [ite_eq_right hi, add_zero]
    exact h2 i (Ne.symm hi)

private theorem foldr_cone (σ : ℕ → Fin D × Fin 2) (a : ℕ) : ∀ (m : ℕ) (A : Finset (Fin (L ^ D))) (y : Fin (L ^ D)),
    y ∈ (slab L D σ a m).foldr lcStep A →
      ∃ x ∈ A, ∀ i, dig y i ≤ dig x i + cnt σ a m i ∧ dig x i ≤ dig y i + cnt σ a m i
  | 0, A, y, hy => ⟨y, by simpa [slab] using hy, fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩⟩
  | m + 1, A, y, hy => by
    rw [slab_succ L σ a m, List.foldr_append] at hy
    obtain ⟨z, hz, hzy⟩ := foldr_cone σ a m _ y hy
    rcases mem_foldr_matching (brickLayer L D _ _) (GridDBrick.brickLayer_pairwise _ _) A z hz with h | ⟨e, he, hm, hze⟩
    · refine ⟨z, h, fun i => ?_⟩
      have h1 := hzy i
      have h2 : cnt σ a m i ≤ cnt σ a (m + 1) i := (Nat.le_add_right _ _).trans_eq (cnt_succ σ a m i).symm
      omega
    · have key : ∀ x, x = e.1.1 ∨ x = e.1.2 → ∀ i, dig y i ≤ dig x i + cnt σ a (m + 1) i ∧
          dig x i ≤ dig y i + cnt σ a (m + 1) i := by
        intro x hx i
        have h1 := hzy i
        have h2 := cnt_succ σ a m i
        have h3 := dig_gate he i
        obtain ⟨t, ht⟩ : ∃ t : ℕ, t = if (σ (a + m)).1 = i then 1 else 0 := ⟨_, rfl⟩
        rw [← ht] at h2 h3
        clear ht
        rcases hx with hx | hx <;> rcases hze with hze | hze <;> rw [hze] at h1 <;> rw [hx] <;> omega
      exact hm.elim (fun h => ⟨_, h, key _ (Or.inl rfl)⟩) fun h => ⟨_, h, key _ (Or.inr rfl)⟩

private theorem inCone_suppMap (σ : ℕ → Fin D × Fin 2) (a n : ℕ) (m : Fin (slab L D σ a n).length → Mark) :
    InCone σ a n (suppMap (slab L D σ a n).get m) := by
  intro A y hy
  have h := suppMap_subset (slab L D σ a n).get m A hy
  rw [lightcone, List.ofFn_get] at h
  exact foldr_cone σ a n A y h

/-- Expectations are monotone; only monotone maps that respect the light cone and send nonempty sets to nonempty sets
occur. -/
theorem suppEx_mono_cone (hq : 1 ≤ q) (σ : ℕ → Fin D × Fin 2) (a n : ℕ)
    {F G : (Finset (Fin (L ^ D)) → Finset (Fin (L ^ D))) → ℝ}
    (h : ∀ φ : Finset (Fin (L ^ D)) → Finset (Fin (L ^ D)), Monotone φ →
      (∀ T : Finset (Fin (L ^ D)), T.Nonempty → (φ T).Nonempty) → InCone σ a n φ → F φ ≤ G φ) :
    suppEx q (slab L D σ a n) F ≤ suppEx q (slab L D σ a n) G :=
  GridSharp.suppEx_mono_marks hq fun m => h (suppMap (slab L D σ a n).get m) (suppMap_mono _ m)
    (fun _ hT => suppMap_nonempty _ m hT) (inCone_suppMap σ a n m)

/-! ## The reversed circuit -/

/-- The layer order run backwards: `2 D - 1 = -1` modulo the period `2 D`. -/
def backOrder (D : ℕ) (σ : ℕ → Fin D × Fin 2) : ℕ → Fin D × Fin 2 := fun t => σ ((2 * D - 1) * t)

theorem isBrickOrder_back (hσ : IsBrickOrder D σ) : IsBrickOrder D (backOrder D σ) := by
  have h := GridSpeed.isBrickOrder_rev hσ 0
  simp only [Nat.zero_add] at h
  exact h

private theorem backOrder_apply (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) {T k : ℕ} (hk : k < T) :
    backOrder D σ ((2 * D - 1) * (T - 1) + k) = σ (T - 1 - (0 + k)) := by
  obtain ⟨r, hr⟩ : ∃ r, 2 * D = r + 2 := ⟨2 * D - 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, T - 1 = k + j := ⟨T - 1 - k, by omega⟩
  have e1 : (2 * D - 1) * ((2 * D - 1) * (T - 1) + k) = j + 2 * D * (k * (r + 1) + j * r) := by
    rw [hj, hr, show r + 2 - 1 = r + 1 by omega]
    ring
  have e2 : T - 1 - (0 + k) = j := by omega
  change σ ((2 * D - 1) * ((2 * D - 1) * (T - 1) + k)) = σ (T - 1 - (0 + k))
  rw [e1, e2, GridDBrick.order_periodic hσ]

theorem suppEx_reverse (q L : ℕ) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) (T : ℕ)
    (F : (Finset (Fin (L ^ D)) → Finset (Fin (L ^ D))) → ℝ) :
    suppEx q (brickwork L D T σ).reverse F = suppEx q (slab L D (backOrder D σ) ((2 * D - 1) * (T - 1)) T) F := by
  have h1 : (brickwork L D T σ).reverse =
      (List.range T).flatMap fun t => (brickLayer L D (σ (T - 1 - t)).1 (σ (T - 1 - t)).2).reverse := by
    unfold brickwork
    exact GridSpeed.reverse_flatMap_range _ T
  have h2 : slab L D (backOrder D σ) ((2 * D - 1) * (T - 1)) T = slab L D (fun t => σ (T - 1 - t)) 0 T :=
    slab_congr L fun k hk => backOrder_apply hD hσ hk
  rw [h1, h2, ← brickwork_eq_slab]
  exact suppEx_flatMap_perm q (G := fun t => (brickLayer L D (σ (T - 1 - t)).1 (σ (T - 1 - t)).2).reverse)
    (G' := fun t => brickLayer L D (σ (T - 1 - t)).1 (σ (T - 1 - t)).2) (fun _ => List.reverse_perm _)
    (fun _ => List.pairwise_reverse.2 ((GridDBrick.brickLayer_pairwise _ _).imp fun h => gateDisjoint_symm h))
    (List.range T) F

/-! ## Duality -/

/-- The probability that the support chain from `{u}` meets `V` at the end. -/
private def hit (q : ℕ) (S : List (Edge n)) (u : Fin n) (V : Finset (Fin n)) : ℝ :=
  open Classical in suppEx q S fun φ => if Meets (φ {u}) V then 1 else 0

private theorem hit_eq_ex (q : ℕ) (S : List (Edge n)) (u : Fin n) (V : Finset (Fin n)) :
    hit q S u V = Coins.ex q S V fun W => if u ∈ W then (1 : ℝ) else 0 := by
  classical
  induction S generalizing V with
  | nil =>
    have hm : Meets (id ({u} : Finset (Fin n))) V ↔ u ∈ V :=
      (Graphical.meets_comm _ _).trans (Graphical.meets_singleton V u)
    unfold hit
    rw [suppEx_nil, Coins.ex_nil]
    by_cases hu : u ∈ V
    · rw [ite_eq_left (hm.2 hu), ite_eq_left hu]
    · rw [ite_eq_right (fun h => hu (hm.1 h)), ite_eq_right hu]
  | cons e S ih =>
    rw [Coins.ex_cons, ← ih (Coins.step V e true), ← ih (Coins.step V e false),
      ← Coins.voterGate_sum q e V (hit q S u), Graphical.voterGate_sum]
    unfold hit
    rw [suppEx_cons]
    simp only [Function.comp_apply, Graphical.gate_duality]

/-- Duality: the voter model from `{v}` contains `u` as often as the support chain from `{u}` contains `v`. -/
theorem ex_eq_suppEx (q : ℕ) (S : List (Edge n)) (u v : Fin n) :
    Coins.ex q S {v} (fun V => if u ∈ V then (1 : ℝ) else 0) =
      suppEx q S fun φ => if v ∈ φ {u} then (1 : ℝ) else 0 := by
  classical
  refine (hit_eq_ex q S u {v}).symm.trans ?_
  unfold hit
  refine congrArg (suppEx q S) (funext fun φ => ?_)
  have hm : Meets (φ {u}) {v} ↔ v ∈ φ {u} := Graphical.meets_singleton _ v
  by_cases hv : v ∈ φ {u}
  · rw [ite_eq_left (hm.2 hv), ite_eq_left hv]
  · rw [ite_eq_right (fun h => hv (hm.1 h)), ite_eq_right hv]

end StrongDesign.GridFront

end
