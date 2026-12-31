import Misc.Designs.Sharpenings.HubGraph.DiscEarly
import Misc.Designs.Sharpenings.HubGraph.Moments
import Misc.Designs.Sharpenings.PairsStrong.Positions
import Misc.Designs.Sharpenings.PairsStrong.SameDirection
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsCover

/-!
# Opposite directions: assembly

**`suppCover`**: `SuppCover` from the statements about the support chain.

Fix a start `B` and compare it with the start `univ`, with the same outcomes. The list has three parts.

1. The first gates bring the support of `B` into the window (`entry`).
2. The next `(1 + η/2) (q² + 1)/(4 (q² - 1)) N log N` gates reduce the probability that a given site is a difference to less than
   `N^(-1/2)` (`DiscEarly`).
3. The last `s₀ N` gates raise it by a constant factor (`DiscLate`).

The isolated gates among the last `θ N` hide the remaining differences (`SmoothList`, `NoiseEnough`). They hide a difference only
from functions of the number of sites in each part of a partition, here the blocks divided by `B`: `exists_symmetric`.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover Disc

open private mean_map_relabel untouched_map_relabel from Misc.Designs.Sharpenings.HubGraph.Moments

variable {n N m q : ℕ}

/-- The blocks of `blk`, each divided into the part inside `B` and the part outside. -/
def splitBlk (blk : Fin N → Fin m) (B : Finset (Fin N)) (x : Fin N) : Fin (m + m) :=
  if x ∈ B then Fin.castAdd m (blk x) else Fin.natAdd m (blk x)

private theorem splitBlk_eq {blk : Fin N → Fin m} {B : Finset (Fin N)} {x y : Fin N}
    (h : splitBlk blk B x = splitBlk blk B y) : (x ∈ B ↔ y ∈ B) ∧ blk x = blk y := by
  unfold splitBlk at h
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ B
    · rw [ite_eq_left hx, ite_eq_left hy] at h
      have h' : (blk x : ℕ) = blk y := congrArg (fun z : Fin (m + m) => (z : ℕ)) h
      exact ⟨⟨fun _ => hy, fun _ => hx⟩, Fin.ext h'⟩
    · rw [ite_eq_left hx, ite_eq_right hy] at h
      have h' : (blk x : ℕ) = m + blk y := congrArg Fin.val h
      have h2 := (blk x).2
      omega
  · by_cases hy : y ∈ B
    · rw [ite_eq_right hx, ite_eq_left hy] at h
      have h' : m + (blk x : ℕ) = blk y := congrArg Fin.val h
      have h2 := (blk y).2
      omega
    · rw [ite_eq_right hx, ite_eq_right hy] at h
      have h' : m + (blk x : ℕ) = m + blk y := congrArg Fin.val h
      exact ⟨⟨fun h => absurd h hx, fun h => absurd h hy⟩, Fin.ext (by omega)⟩

private theorem map_perm_mul (A : Finset (Fin N)) (σ τ : Equiv.Perm (Fin N)) :
    (A.map σ.toEmbedding).map τ.toEmbedding = A.map (τ * σ).toEmbedding := by
  ext y
  have h : y ∈ A.map (τ * σ).toEmbedding ↔ σ.symm (τ.symm y) ∈ A := mem_map_equiv
  rw [h, mem_map_equiv, mem_map_equiv]

/-- A relabelling that keeps the blocks and the start does not change the mean over the covering lists. -/
private theorem mean_relabel_start {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {τ : Equiv.Perm (Fin N)}
    (hτ : ∀ e, w (relabelEdge τ e) = w e) (T : ℕ) {V : Finset (Fin N)} (hV : V.map τ.toEmbedding = V)
    (g : Finset (Fin N) → ℝ) :
    (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then
        suppEx q S.reverse fun φ => g ((φ V).map τ.toEmbedding) else 0) =
      (randomEdges w h0 h1 T).mean fun S => if untouched S = ∅ then suppEx q S.reverse fun φ => g (φ V) else 0 := by
  refine Eq.trans ?_ (mean_map_relabel h0 h1 τ hτ T fun S =>
    if untouched S = ∅ then suppEx q S.reverse fun φ => g (φ V) else 0)
  refine congrArg (randomEdges w h0 h1 T).mean (funext fun S => ?_)
  have h2 : suppEx q (S.map (relabelEdge τ)).reverse (fun φ => g (φ V)) =
      suppEx q S.reverse fun φ => g ((φ V).map τ.toEmbedding) := by
    have h3 := suppEx_map q τ S.reverse g V
    rw [hV, List.map_reverse] at h3
    exact h3
  have h4 : untouched (S.map (relabelEdge τ)) = ∅ ↔ untouched S = ∅ := by
    rw [untouched_map_relabel]
    exact Finset.map_eq_empty
  by_cases h5 : untouched S = ∅
  · rw [ite_eq_left h5, ite_eq_left (h4.2 h5), h2]
  · have h6 : ¬ untouched (S.map (relabelEdge τ)) = ∅ := fun h => h5 (h4.1 h)
    rw [ite_eq_right h5, ite_eq_right h6]

/-- A test function can be replaced by one that depends only on the number of sites in each part, since the law of the lists
and the starts `B` and `univ` are invariant under the permutations that keep the parts. -/
theorem exists_symmetric {w : Edge N → ℝ} {blk : Fin N → Fin m} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (hw : ∀ e e' : Edge N, blk e.1.1 = blk e'.1.1 → blk e.1.2 = blk e'.1.2 → w e = w e') (B : Finset (Fin N))
    {g : Finset (Fin N) → ℝ} (hg : ∀ A, 0 ≤ g A ∧ g A ≤ 1) :
    ∃ g' : Finset (Fin N) → ℝ, (∀ A, 0 ≤ g' A ∧ g' A ≤ 1) ∧
      (∀ A A' : Finset (Fin N), (∀ i, (A ∩ cell (splitBlk blk B) i).card = (A' ∩ cell (splitBlk blk B) i).card) →
        g' A = g' A') ∧
      ∀ (T : ℕ) (V : Finset (Fin N)), V = B ∨ V = univ →
        (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then suppEx q S.reverse fun φ => g (φ V) else 0) =
          (randomEdges w h0 h1 T).mean fun S => if untouched S = ∅ then suppEx q S.reverse fun φ => g' (φ V) else 0 := by
  obtain ⟨G, hG⟩ : ∃ G : Finset (Equiv.Perm (Fin N)),
      G = univ.filter fun τ => ∀ x, splitBlk blk B (τ x) = splitBlk blk B x := ⟨_, rfl⟩
  have hmem : ∀ τ, τ ∈ G ↔ ∀ x, splitBlk blk B (τ x) = splitBlk blk B x := fun τ => by
    rw [hG, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ τ, h⟩⟩
  have hone : (1 : Equiv.Perm (Fin N)) ∈ G := (hmem 1).2 fun x => rfl
  have hc : (0 : ℝ) < G.card := by exact_mod_cast card_pos.2 ⟨1, hone⟩
  have hcc : 1 / (G.card : ℝ) * G.card = 1 := one_div_mul_cancel hc.ne'
  have hi : 0 ≤ 1 / (G.card : ℝ) := (one_div_pos.2 hc).le
  refine ⟨fun A => 1 / (G.card : ℝ) * ∑ τ ∈ G, g (A.map τ.toEmbedding), fun A => ⟨?_, ?_⟩, fun A A' hA => ?_,
    fun T V hV => ?_⟩
  · exact mul_nonneg hi (sum_nonneg fun τ _ => (hg _).1)
  · have h2 := sum_le_card_nsmul G (fun τ => g (A.map τ.toEmbedding)) 1 fun τ _ => (hg _).2
    rw [nsmul_eq_mul, mul_one] at h2
    exact (mul_le_mul_of_nonneg_left h2 hi).trans_eq hcc
  · -- `g'` depends only on the number of sites in each part
    obtain ⟨σ, hσ, hσA⟩ := exists_perm (splitBlk blk B) hA
    have h2 : ∑ τ ∈ G, g (A.map τ.toEmbedding) = ∑ τ ∈ G, g (A'.map τ.toEmbedding) := by
      have h3 : ∀ f : Equiv.Perm (Fin N) → ℝ, ∑ τ ∈ G, f τ = ∑ τ, if τ ∈ G then f τ else 0 := fun f => by
        rw [← sum_filter]
        exact sum_congr (by ext τ; simp) fun _ _ => rfl
      rw [h3, h3, ← Equiv.sum_comp (Equiv.mulRight σ) fun τ : Equiv.Perm (Fin N) =>
        if τ ∈ G then g (A.map τ.toEmbedding) else 0]
      refine sum_congr rfl fun τ _ => ?_
      change (if τ * σ ∈ G then g (A.map (τ * σ).toEmbedding) else 0) = if τ ∈ G then g (A'.map τ.toEmbedding) else 0
      rw [← hσA, map_perm_mul]
      have h4 : τ * σ ∈ G ↔ τ ∈ G := by
        rw [hmem, hmem]
        constructor
        · intro h x
          have h5 := h (σ.symm x)
          have h6 := hσ (σ.symm x)
          rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h5
          rw [Equiv.apply_symm_apply] at h6
          exact h5.trans h6.symm
        · intro h x
          rw [Equiv.Perm.mul_apply]
          exact (h (σ x)).trans (hσ x)
      by_cases h7 : τ ∈ G
      · rw [ite_eq_left h7, ite_eq_left (h4.2 h7)]
      · have h8 : τ * σ ∉ G := fun h => h7 (h4.1 h)
        rw [ite_eq_right h7, ite_eq_right h8]
    change 1 / (G.card : ℝ) * ∑ τ ∈ G, g (A.map τ.toEmbedding) = 1 / (G.card : ℝ) * ∑ τ ∈ G, g (A'.map τ.toEmbedding)
    rw [h2]
  · -- the means agree
    have hVτ : ∀ τ ∈ G, V.map τ.toEmbedding = V := by
      intro τ hτ
      ext y
      rw [mem_map_equiv]
      rcases hV with hV | hV
      · have h2 := (splitBlk_eq ((hmem τ).1 hτ (τ.symm y))).1
        rw [Equiv.apply_symm_apply] at h2
        rw [hV]
        exact h2.symm
      · rw [hV]
        exact ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩
    have hwτ : ∀ τ ∈ G, ∀ e, w (relabelEdge τ e) = w e := fun τ hτ e =>
      hw (relabelEdge τ e) e (splitBlk_eq ((hmem τ).1 hτ e.1.1)).2 (splitBlk_eq ((hmem τ).1 hτ e.1.2)).2
    have h2 : (fun S : List (Edge N) => if untouched S = ∅ then
        suppEx q S.reverse fun φ => 1 / (G.card : ℝ) * ∑ τ ∈ G, g ((φ V).map τ.toEmbedding) else 0) =
        fun S => 1 / (G.card : ℝ) * ∑ τ ∈ G, if untouched S = ∅ then
          suppEx q S.reverse fun φ => g ((φ V).map τ.toEmbedding) else 0 := by
      funext S
      have h3 : suppEx q S.reverse (fun φ => 1 / (G.card : ℝ) * ∑ τ ∈ G, g ((φ V).map τ.toEmbedding)) =
          1 / (G.card : ℝ) * ∑ τ ∈ G, suppEx q S.reverse fun φ => g ((φ V).map τ.toEmbedding) := by
        rw [suppEx_const_mul]
        exact congrArg (1 / (G.card : ℝ) * ·)
          (SharpLower.suppEx_sum G S.reverse fun τ φ => g ((φ V).map τ.toEmbedding))
      by_cases h4 : untouched S = ∅
      · rw [ite_eq_left h4, h3]
        exact congrArg (1 / (G.card : ℝ) * ·) (sum_congr rfl fun τ _ => (ite_eq_left h4).symm)
      · have h5 : ∑ τ ∈ G, (if untouched S = ∅ then
            suppEx q S.reverse fun φ => g ((φ V).map τ.toEmbedding) else 0) = 0 := sum_eq_zero fun τ _ => ite_eq_right h4
        rw [ite_eq_right h4, h5, mul_zero]
    have h5 : (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then
        suppEx q S.reverse fun φ => 1 / (G.card : ℝ) * ∑ τ ∈ G, g ((φ V).map τ.toEmbedding) else 0) =
        1 / (G.card : ℝ) * ∑ τ ∈ G, (randomEdges w h0 h1 T).mean fun S =>
          if untouched S = ∅ then suppEx q S.reverse fun φ => g (φ V) else 0 := by
      refine (congrArg (randomEdges w h0 h1 T).mean h2).trans ?_
      rw [RandomSchedule.mean_const_mul]
      refine congrArg (1 / (G.card : ℝ) * ·) ((RandomSchedule.mean_sum (randomEdges w h0 h1 T) G fun τ S =>
        if untouched S = ∅ then suppEx q S.reverse fun φ => g ((φ V).map τ.toEmbedding) else 0).trans ?_)
      exact sum_congr rfl fun τ hτ => mean_relabel_start h0 h1 (hwτ τ hτ) T (hVτ τ hτ) g
    refine Eq.trans ?_ h5.symm
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, hcc, one_mul]

private theorem mem_noiseSet {S : List (Edge N)} {A β : Finset (Fin N)} {i : Fin S.length} :
    i ∈ noiseSet S A β ↔ (∀ j, j ≠ i → ¬ Ends (S.get i).1.1 (S.get j) ∧ ¬ Ends (S.get i).1.2 (S.get j)) ∧
      (S.get i).1.1 ∈ β ∧ ((S.get i).1.1 ∈ A ∨ (S.get i).1.2 ∈ A) := by
  unfold noiseSet
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩

/-- Lists that differ by the order of the gates have the same number of isolated gates. -/
private theorem card_noiseSet_of_equiv {S S' : List (Edge N)} (e : Fin S.length ≃ Fin S'.length)
    (h : ∀ i, S'.get (e i) = S.get i) (A β : Finset (Fin N)) : (noiseSet S A β).card = (noiseSet S' A β).card := by
  have hmem : ∀ i, e i ∈ noiseSet S' A β ↔ i ∈ noiseSet S A β := by
    intro i
    rw [mem_noiseSet, mem_noiseSet, h i]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, h2⟩
      have h3 := h1 (e j) fun h' => hj (e.injective h')
      rw [h j] at h3
      exact h3
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, h2⟩
      have h3 := h1 (e.symm j) fun h' => hj (by rw [← h', Equiv.apply_symm_apply])
      have h4 := h (e.symm j)
      rw [Equiv.apply_symm_apply] at h4
      rw [← h4] at h3
      exact h3
  refine card_bij (fun i _ => e i) (fun i hi => (hmem i).2 hi) (fun i _ j _ hij => e.injective hij) fun k hk => ?_
  refine ⟨e.symm k, (hmem (e.symm k)).1 ?_, Equiv.apply_symm_apply e k⟩
  rw [Equiv.apply_symm_apply]
  exact hk

/-- The isolated gates of a list and of the reversed list. -/
theorem card_noiseSet_reverse (S : List (Edge N)) (A β : Finset (Fin N)) :
    (noiseSet S.reverse A β).card = (noiseSet S A β).card := by
  have hl : S.reverse.length = S.length := List.length_reverse
  have p1 : ∀ i : Fin S.reverse.length, S.length - 1 - i.1 < S.length := fun i => by
    have h := i.2
    omega
  have p2 : ∀ i : Fin S.length, S.length - 1 - i.1 < S.reverse.length := fun i => by
    have h := i.2
    omega
  refine card_noiseSet_of_equiv ⟨fun i => ⟨S.length - 1 - i.1, p1 i⟩, fun i => ⟨S.length - 1 - i.1, p2 i⟩, fun i => ?_,
    fun i => ?_⟩ (fun i => ?_) A β
  · refine Fin.ext ?_
    change S.length - 1 - (S.length - 1 - i.1) = i.1
    have h := i.2
    omega
  · refine Fin.ext ?_
    change S.length - 1 - (S.length - 1 - i.1) = i.1
    have h := i.2
    omega
  · change S.get ⟨S.length - 1 - i.1, p1 i⟩ = S.reverse.get i
    simp only [List.get_eq_getElem, List.getElem_reverse]

/-! ## The support chain along a list drawn from a policy -/

/-- The mean of `F S φ` over the lists `S` of `k` gates drawn from the policy `v` and over the outcomes, where `φ` is the map
from the support at the start to the support at the end. -/
private def chainMean (q : ℕ) (v : Policy N) (s k : ℕ) (U : Finset (Fin N))
    (F : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ) : ℝ :=
  polMean v s k U fun S => suppEx q S.reverse (F S)

private theorem chain_mono (hq : 1 ≤ q) {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e) (s k : ℕ) (U : Finset (Fin N))
    {F G : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ}
    (h : ∀ S φ, Monotone φ → (∀ T : Finset (Fin N), T.Nonempty → (φ T).Nonempty) → F S φ ≤ G S φ) :
    chainMean q v s k U F ≤ chainMean q v s k U G :=
  polMean_mono hv s k U fun S _ => suppEx_mono_nested hq S.reverse fun φ h1 h2 => h S φ h1 h2

private theorem chain_add (q : ℕ) (v : Policy N) (s k : ℕ) (U : Finset (Fin N))
    (F G : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ) :
    chainMean q v s k U (fun S φ => F S φ + G S φ) = chainMean q v s k U F + chainMean q v s k U G := by
  have h : (fun S : List (Edge N) => suppEx q S.reverse fun φ => F S φ + G S φ) =
      fun S => suppEx q S.reverse (F S) + suppEx q S.reverse (G S) := funext fun S => suppEx_add q S.reverse (F S) (G S)
  exact (congrArg (polMean v s k U) h).trans (polMean_add v s k U _ _)

private theorem chain_const_mul (q : ℕ) (v : Policy N) (s k : ℕ) (U : Finset (Fin N)) (a : ℝ)
    (F : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ) :
    chainMean q v s k U (fun S φ => a * F S φ) = a * chainMean q v s k U F := by
  have h : (fun S : List (Edge N) => suppEx q S.reverse fun φ => a * F S φ) = fun S => a * suppEx q S.reverse (F S) :=
    funext fun S => suppEx_const_mul q S.reverse a (F S)
  exact (congrArg (polMean v s k U) h).trans (polMean_const_mul v s k U a _)

private theorem chain_sum {ι : Type*} (I : Finset ι) (q : ℕ) (v : Policy N) (s k : ℕ) (U : Finset (Fin N))
    (F : ι → List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ) :
    chainMean q v s k U (fun S φ => ∑ i ∈ I, F i S φ) = ∑ i ∈ I, chainMean q v s k U (F i) := by
  have h : (fun S : List (Edge N) => suppEx q S.reverse fun φ => ∑ i ∈ I, F i S φ) =
      fun S => ∑ i ∈ I, suppEx q S.reverse (F i S) := funext fun S => SharpLower.suppEx_sum I S.reverse fun i => F i S
  exact (congrArg (polMean v s k U) h).trans (polMean_sum I v s k U fun i S => suppEx q S.reverse (F i S))

/-- A function of the list only. -/
private theorem chain_list (q : ℕ) (v : Policy N) (s k : ℕ) (U : Finset (Fin N)) (f : List (Edge N) → ℝ) :
    chainMean q v s k U (fun S _ => f S) = polMean v s k U f :=
  congrArg (polMean v s k U) (funext fun S => suppEx_const q S.reverse (f S))

private theorem chain_le_const (hq : 1 ≤ q) {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e) (h1 : ∀ t U, ∑ e, v t U e ≤ 1)
    (s k : ℕ) (U : Finset (Fin N)) {F : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ S φ, Monotone φ → (∀ T : Finset (Fin N), T.Nonempty → (φ T).Nonempty) → F S φ ≤ a) :
    chainMean q v s k U F ≤ a := by
  refine (chain_mono hq hv s k U h).trans ?_
  rw [chain_list q v s k U fun _ => a]
  exact polMean_le_const hv h1 s k U ha fun _ _ => le_rfl

private theorem chain_nonneg (hq : 1 ≤ q) {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e) (s k : ℕ) (U : Finset (Fin N))
    {F : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ} (h : ∀ S φ, 0 ≤ F S φ) : 0 ≤ chainMean q v s k U F := by
  have h2 : chainMean q v s k U (fun _ _ => (0 : ℝ) * 0) = 0 :=
    (chain_const_mul q v s k U 0 fun _ _ => 0).trans (zero_mul _)
  rw [← h2]
  refine chain_mono hq hv s k U fun S φ _ _ => ?_
  rw [zero_mul]
  exact h S φ

/-- The mean over the outcomes of a fixed list and the mean over a policy commute. -/
private theorem polMean_suppEx (q : ℕ) (v : Policy N) (s k : ℕ) (U : Finset (Fin N)) (L : List (Edge N)) :
    ∀ G : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ,
      polMean v s k U (fun S => suppEx q L (G S)) = suppEx q L fun φ => polMean v s k U fun S => G S φ := by
  induction L with
  | nil =>
    intro G
    simp only [suppEx_nil]
  | cons e L ih =>
    intro G
    simp only [suppEx_cons]
    refine (polMean_sum (univ : Finset Mark) v s k U fun mk S =>
      wt q mk * suppEx q L fun φ => G S (gateS e mk ∘ φ)).trans ?_
    refine sum_congr rfl fun mk _ => ?_
    refine (polMean_const_mul v s k U (wt q mk) fun S => suppEx q L fun φ => G S (gateS e mk ∘ φ)).trans ?_
    exact congrArg (wt q mk * ·) (ih fun S φ => G S (gateS e mk ∘ φ))

/-- The first `a` gates, then `b` gates. -/
private theorem chain_comp (q : ℕ) (v : Policy N) (s a b : ℕ) (U : Finset (Fin N))
    (F : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ) :
    chainMean q v s (a + b) U F = chainMean q v (s + b) a U fun S₁ φ₁ =>
      chainMean q v s b (Cover.rest U S₁) fun S₂ φ₂ => F (S₁ ++ S₂) (φ₂ ∘ φ₁) := by
  refine (polMean_comp v s a b U fun S => suppEx q S.reverse (F S)).trans ?_
  refine congrArg (polMean v (s + b) a U) (funext fun S₁ => ?_)
  refine Eq.trans ?_ (polMean_suppEx q v s b (Cover.rest U S₁) S₁.reverse fun S₂ φ₁ =>
    suppEx q S₂.reverse fun φ₂ => F (S₁ ++ S₂) (φ₂ ∘ φ₁))
  exact congrArg (polMean v s b (Cover.rest U S₁)) (funext fun S₂ => suppEx_append_reverse S₁ S₂ (F (S₁ ++ S₂)))

private theorem chain_comp_zero (q : ℕ) (v : Policy N) (a b : ℕ) (U : Finset (Fin N))
    (F : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ) :
    chainMean q v 0 (a + b) U F = chainMean q v b a U fun S₁ φ₁ =>
      chainMean q v 0 b (Cover.rest U S₁) fun S₂ φ₂ => F (S₁ ++ S₂) (φ₂ ∘ φ₁) := by
  have h := chain_comp q v 0 a b U F
  have h2 : 0 + b = b := Nat.zero_add b
  rw [h2] at h
  exact h

private theorem ceil_le_add_one {x : ℝ} (hx : 0 ≤ x) : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le

private theorem le_log_of_ceil {R : ℝ} (h : ⌈Real.exp R⌉₊ ≤ N) (hN : (0 : ℝ) < N) : R ≤ Real.log N :=
  (Real.le_log_iff_exp_le hN).2 ((Nat.le_ceil _).trans (by exact_mod_cast h))

/-- **From every start into the window**, within `η N log N` gates. -/
theorem entry (hR : HubReach) (hF : WindowFill) (hK : WindowKeep) (q : ℕ) (η : ℝ) (hq : 2 ≤ q) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ (m : ℕ) (c C ε₁ δ : ℝ), 0 < c → 0 < ε₁ → 0 < δ → ∃ ε' s₀ : ℝ, 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' →
      ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N →
        GoodWeight c C (1 / 4) L blk w → IsPolicy ε w v → ∀ s k : ℕ, s₀ * N ≤ s → η * (N * Real.log N) ≤ k →
        ∀ U B : Finset (Fin N), B.Nonempty →
          polMean v s k U (fun S => suppEx q S.reverse fun φ =>
            open Classical in if Window q ε₁ blk (φ B) then 0 else 1) ≤ δ := by
  classical
  have _ := hK
  have hq1 : 1 ≤ q := by omega
  obtain ⟨L, hL, hr⟩ := hR q (η / 2) hq (by linarith only [hη])
  refine ⟨L, hL, fun m c C ε₁ δ hc hε₁ hδ => ?_⟩
  have hδ2 : 0 < δ / 2 := by linarith only [hδ]
  obtain ⟨θ, εr, s₀, hθ, hεr, hr1⟩ := hr m c C (δ / 2) hc hδ2
  obtain ⟨k₁, εf, hk₁, hεf, hf1⟩ := hF q m c C L θ ε₁ (δ / 2) hq hc hL hθ hε₁ hδ2
  refine ⟨min εr εf, s₀, lt_min hεr hεf, fun ε hε hε' => ?_⟩
  obtain ⟨Nr, hr2⟩ := hr1 ε hε (hε'.trans (min_le_left _ _))
  obtain ⟨Nf, hf2⟩ := hf1 ε hε (hε'.trans (min_le_right _ _))
  obtain ⟨R, hR'⟩ : ∃ R : ℝ, R = (k₁ + 1) * (2 / η) := ⟨_, rfl⟩
  refine ⟨max (max Nr Nf) (max 1 ⌈Real.exp R⌉₊), fun N blk w v hN hw hv s k hs hk U B hB => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast n3
  have hN0 : (0 : ℝ) < N := by linarith only [hN1]
  have hlog := le_log_of_ceil n4 hN0
  obtain ⟨a, ha⟩ := hw.hub
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈k₁ * (N : ℝ)⌉₊ := ⟨_, rfl⟩
  have hJ1 : (J : ℝ) ≤ k₁ * N + 1 := by
    rw [hJ]
    exact ceil_le_add_one (mul_nonneg hk₁.le hN0.le)
  -- the gates of the second stage are few
  have h1 : k₁ * N + 1 ≤ η / 2 * (N * Real.log N) := by
    have t1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ η / 2 * N from mul_nonneg (by linarith only [hη]) hN0.le)
    have t2 : η / 2 * N * R = (k₁ + 1) * N := by
      have t3 : η * (1 / η) = 1 := mul_one_div_cancel hη.ne'
      rw [hR']
      linear_combination (k₁ + 1) * N * t3
    linarith only [t1, t2, hN1]
  have h2 : (J : ℝ) ≤ k := by linarith only [hJ1, h1, hk, hk₁, mul_nonneg hk₁.le hN0.le]
  have h2' : J ≤ k := by exact_mod_cast h2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + J := ⟨k - J, by omega⟩
  have hk' : η / 2 * (N * Real.log N) ≤ k' := by
    rw [Nat.cast_add] at hk
    linarith only [hJ1, h1, hk]
  have hs' : s₀ * N ≤ ((s + J : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    linarith only [hs, (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have e1 := hr2 N blk w v n1 hw hv a ha (s + J) k' hs' hk' U B hB
  have e2 := chain_comp q v s k' J U fun _ φ => if Window q ε₁ blk (φ B) then 0 else 1
  refine (le_of_eq e2).trans ?_
  have e3 : chainMean q v (s + J) k' U (fun S₁ φ₁ => chainMean q v s J (Cover.rest U S₁) fun _ φ₂ =>
      if Window q ε₁ blk ((φ₂ ∘ φ₁) B) then 0 else 1) ≤ chainMean q v (s + J) k' U fun _ φ₁ =>
        (if ((φ₁ B ∩ cell blk a).card : ℝ) < θ * (cell blk a).card then 1 else 0) + δ / 2 := by
    refine chain_mono hq1 hv.nonneg (s + J) k' U fun S₁ φ₁ _ _ => ?_
    by_cases h3 : ((φ₁ B ∩ cell blk a).card : ℝ) < θ * (cell blk a).card
    · rw [ite_eq_left h3]
      refine (chain_le_const hq1 hv.nonneg hv.sum_le s J (Cover.rest U S₁) zero_le_one fun S₂ φ₂ _ _ => ?_).trans ?_
      · split_ifs
        · exact zero_le_one
        · exact le_rfl
      · linarith only [hδ]
    · rw [ite_eq_right h3, zero_add, hJ]
      exact hf2 N blk w v n2 hw hv a ha s (Cover.rest U S₁) (φ₁ B) (not_lt.1 h3)
  refine e3.trans ?_
  rw [chain_add]
  have e4 := chain_le_const hq1 hv.nonneg hv.sum_le (s + J) k' U hδ2.le (F := fun _ _ => δ / 2) fun _ _ _ _ => le_rfl
  have e5 : chainMean q v (s + J) k' U (fun _ φ₁ =>
      if ((φ₁ B ∩ cell blk a).card : ℝ) < θ * (cell blk a).card then 1 else 0) ≤ δ / 2 := e1
  linarith only [e4, e5]

/-! ## A difference at one site -/

/-- The early gates, then the late ones. -/
private theorem disc_site_le (hq : 1 ≤ q) {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e) (hN : (0 : ℝ) < N) {kA s₁ : ℕ}
    {K πE : ℝ} (U : Finset (Fin N)) {B B' : Finset (Fin N)} (hBB : B ⊆ B')
    (hE : ∀ x, chainMean q v s₁ kA U (fun _ φ => if x ∈ φ B' \ φ B then 1 else 0) ≤ πE)
    (hL : ∀ (U B B' : Finset (Fin N)), B ⊆ B' → ∀ x, chainMean q v 0 s₁ U (fun _ φ => if x ∈ φ B' \ φ B then 1 else 0) ≤
      K * ((if x ∈ B' \ B then 1 else 0) + ((B' \ B).card : ℝ) / N)) (x : Fin N) :
    chainMean q v 0 (kA + s₁) U (fun _ φ => if x ∈ φ B' \ φ B then 1 else 0) ≤ |K| * (2 * πE) := by
  have h1 := chain_comp_zero q v kA s₁ U fun _ φ => if x ∈ φ B' \ φ B then 1 else 0
  have h2 : chainMean q v s₁ kA U (fun S₁ φ₁ => chainMean q v 0 s₁ (Cover.rest U S₁) fun _ φ₂ =>
      if x ∈ (φ₂ ∘ φ₁) B' \ (φ₂ ∘ φ₁) B then 1 else 0) ≤ chainMean q v s₁ kA U fun _ φ₁ =>
        |K| * ((if x ∈ φ₁ B' \ φ₁ B then (1 : ℝ) else 0) + 1 / (N : ℝ) * ∑ y, if y ∈ φ₁ B' \ φ₁ B then (1 : ℝ) else 0) := by
    refine chain_mono hq hv s₁ kA U fun S₁ φ₁ hφ _ => ?_
    refine (hL (Cover.rest U S₁) (φ₁ B) (φ₁ B') (hφ hBB) x).trans ?_
    rw [← disc_card_eq, one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_right (le_abs_self K)
      (add_nonneg (disc_ind_nonneg _) (div_nonneg (Nat.cast_nonneg _) hN.le))
  have h3 : chainMean q v s₁ kA U (fun _ φ₁ => ∑ y, if y ∈ φ₁ B' \ φ₁ B then (1 : ℝ) else 0) ≤ N * πE := by
    rw [chain_sum univ q v s₁ kA U fun y _ φ₁ => if y ∈ φ₁ B' \ φ₁ B then (1 : ℝ) else 0]
    refine (sum_le_card_nsmul univ _ πE fun y _ => hE y).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  refine h2.trans ?_
  rw [chain_const_mul, chain_add, chain_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
  have h4 := mul_le_mul_of_nonneg_left h3 (one_div_pos.2 hN).le
  have h5 : 1 / (N : ℝ) * (N * πE) = πE := by
    have h6 : 1 / (N : ℝ) * N = 1 := one_div_mul_cancel hN.ne'
    linear_combination πE * h6
  linarith only [h4, h5, hE x]

/-! ## The noise hides the differences -/

/-- The gates at the end of the list, on supports `A ⊆ A'`. -/
private theorem smooth_end {M J : ℕ} {K : ℝ} {b : Fin N → Fin M} {g : Finset (Fin N) → ℝ}
    (hS : ∀ (S : List (Edge N)) (A A' : Finset (Fin N)), A ⊆ A' →
      |suppEx q S (fun φ => g (φ A)) - suppEx q S fun φ => g (φ A')| ≤
        suppEx q S fun φ => min 1 (∑ i, K * (((φ A' \ φ A) ∩ cell b i).card : ℝ) /
          √((noiseSet S A (cell b i)).card + 1)))
    {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e) (U : Finset (Fin N)) {A A' : Finset (Fin N)} (hA : A ⊆ A') :
    |chainMean q v 0 J U (fun _ φ => g (φ A)) - chainMean q v 0 J U fun _ φ => g (φ A')| ≤
      chainMean q v 0 J U fun S φ => min 1 (∑ i, K * (((φ A' \ φ A) ∩ cell b i).card : ℝ) /
        √((noiseSet S A (cell b i)).card + 1)) := by
  have h : ∀ S : List (Edge N), |suppEx q S.reverse (fun φ => g (φ A)) - suppEx q S.reverse fun φ => g (φ A')| ≤
      suppEx q S.reverse fun φ => min 1 (∑ i, K * (((φ A' \ φ A) ∩ cell b i).card : ℝ) /
        √((noiseSet S A (cell b i)).card + 1)) := by
    intro S
    have h2 := hS S.reverse A A' hA
    simp only [card_noiseSet_reverse] at h2
    exact h2
  have up : ∀ f f' H : List (Edge N) → ℝ, (∀ S, |f S - f' S| ≤ H S) →
      polMean v 0 J U f - polMean v 0 J U f' ≤ polMean v 0 J U H := by
    intro f f' H hf
    have h2 := polMean_mono hv 0 J U (f := f) (g := fun S => f' S + H S) fun S _ => by
      linarith only [(abs_le.1 (hf S)).2]
    rw [polMean_add] at h2
    linarith only [h2]
  refine abs_le.2 ⟨?_, up _ _ _ h⟩
  have h3 : chainMean q v 0 J U (fun _ φ => g (φ A')) - chainMean q v 0 J U (fun _ φ => g (φ A)) ≤
      chainMean q v 0 J U fun S φ => min 1 (∑ i, K * (((φ A' \ φ A) ∩ cell b i).card : ℝ) /
        √((noiseSet S A (cell b i)).card + 1)) := up _ _ _ fun S => (abs_sub_comm _ _).trans_le (h S)
  linarith only [h3]

open Classical in
/-- In each part either the noise is too weak, or a difference costs the inverse of the square root of the size of the part.
In small parts every difference counts. -/
private theorem hidden_le {M : ℕ} {K c' ν : ℝ} (hK : 0 ≤ K) (hc' : 0 < c') (hν : 0 < ν) (β x n : Fin M → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hn : ∀ i, 0 ≤ n i) :
    min 1 (∑ i, K * x i / √(n i + 1)) ≤ ∑ i, ((if ν ≤ β i ∧ n i < c' * β i then 1 else 0) +
      (if ν ≤ β i then K * (1 / √(c' * β i)) else K) * x i) := by
  have hcoef : ∀ i, 0 ≤ if ν ≤ β i then K * (1 / √(c' * β i)) else K := fun i => by
    split_ifs
    · exact mul_nonneg hK (one_div_nonneg.2 (Real.sqrt_nonneg _))
    · exact hK
  have hnn : ∀ i, 0 ≤ (if ν ≤ β i ∧ n i < c' * β i then (1 : ℝ) else 0) +
      (if ν ≤ β i then K * (1 / √(c' * β i)) else K) * x i := fun i =>
    add_nonneg (disc_ind_nonneg _) (mul_nonneg (hcoef i) (hx i))
  by_cases hbad : ∃ i, ν ≤ β i ∧ n i < c' * β i
  · obtain ⟨i, hi⟩ := hbad
    have h1 := single_le_sum (f := fun i => (if ν ≤ β i ∧ n i < c' * β i then (1 : ℝ) else 0) +
      (if ν ≤ β i then K * (1 / √(c' * β i)) else K) * x i) (fun i _ => hnn i) (mem_univ i)
    refine (min_le_left _ _).trans (le_trans ?_ h1)
    change 1 ≤ (if ν ≤ β i ∧ n i < c' * β i then (1 : ℝ) else 0) + (if ν ≤ β i then K * (1 / √(c' * β i)) else K) * x i
    rw [ite_eq_left hi]
    exact le_add_of_nonneg_right (mul_nonneg (hcoef i) (hx i))
  · refine (min_le_right _ _).trans (sum_le_sum fun i _ => ?_)
    have hKx : 0 ≤ K * x i := mul_nonneg hK (hx i)
    have hs1 : 1 ≤ √(n i + 1) := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n i + 1 by linarith only [hn i])
      rw [Real.sqrt_one] at h
      exact h
    have hs0 : 0 < √(n i + 1) := by linarith only [hs1]
    refine le_trans ?_ (le_add_of_nonneg_left (disc_ind_nonneg _))
    by_cases hi : ν ≤ β i
    · have h1 : c' * β i ≤ n i := not_lt.1 fun h => hbad ⟨i, hi, h⟩
      have h2 : 0 < √(c' * β i) := Real.sqrt_pos.2 (mul_pos hc' (hν.trans_le hi))
      have h3 : √(c' * β i) ≤ √(n i + 1) := Real.sqrt_le_sqrt (by linarith only [h1])
      rw [ite_eq_left hi]
      refine (div_le_div_of_nonneg_left hKx h2 h3).trans_eq ?_
      ring
    · rw [ite_eq_right hi]
      exact div_le_self hKx hs1

/-- The cost of the differences in one part, if each site is a difference with a small probability. -/
private theorem coef_mul_card_le {K c' ν n β : ℝ} (hK : 0 ≤ K) (hc' : 0 < c') (hν : 0 < ν) (hνn : ν * ν = n) (hβ : β ≤ n)
    (P : Prop) [Decidable P] (hP : P ↔ ν ≤ β) :
    (if P then K * (1 / √(c' * β)) else K) * β ≤ K * (1 + √c' / c') * ν := by
  have hs : 0 ≤ √c' / c' := div_nonneg (Real.sqrt_nonneg _) hc'.le
  by_cases h : P
  · have hb : 0 < β := hν.trans_le (hP.1 h)
    rw [ite_eq_left h]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(c' * β) := ⟨_, rfl⟩
    have hr0 : 0 < r := by
      rw [hr]
      exact Real.sqrt_pos.2 (mul_pos hc' hb)
    have hrr : r * r = c' * β := by
      rw [hr]
      exact Real.mul_self_sqrt (mul_pos hc' hb).le
    have hrs : r ≤ √c' * ν := by
      have h1 : √c' * ν = √(c' * n) := by
        rw [Real.sqrt_mul hc'.le, ← hνn, Real.sqrt_mul_self hν.le]
      rw [h1, hr]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hβ hc'.le)
    rw [← hr]
    have h2 : K * (1 / r) * β = K * (r / c') := by
      have h3 : 1 / r * r = 1 := one_div_mul_cancel hr0.ne'
      have h4 : 1 / c' * c' = 1 := one_div_mul_cancel hc'.ne'
      have h5 : β = r * r * (1 / c') := by linear_combination (-β) * h4 - 1 / c' * hrr
      rw [h5]
      linear_combination K * r * (1 / c') * h3
    have h6 : r / c' ≤ √c' * ν / c' := div_le_div_of_nonneg_right hrs hc'.le
    have h7 := mul_le_mul_of_nonneg_left h6 hK
    have h8 : K * (√c' * ν / c') = K * (√c' / c') * ν := by ring
    have h9 := mul_nonneg hK hν.le
    rw [h2]
    linarith only [h7, h8, h9]
  · have h1 : β ≤ ν := (not_le.1 fun h' => h (hP.2 h')).le
    rw [ite_eq_right h]
    have h2 := mul_le_mul_of_nonneg_left h1 hK
    have h3 := mul_nonneg (mul_nonneg hK hs) hν.le
    linarith only [h2, h3]

/-- In the window at least half of every block is in the support. -/
private theorem half_of_window (hq : 2 ≤ q) {ε₂ : ℝ} (hε : ε₂ ≤ 1 / 10) {blk : Fin N → Fin m} {A : Finset (Fin N)}
    (hA : Window q (2 * ε₂) blk A) (b : Fin m) : (cell blk b).card ≤ 2 * (A ∩ cell blk b).card := by
  obtain ⟨-, -, -, -, -, -, s1, -⟩ := disc_consts hq
  have h1 := hA b
  have h2 : ((cell blk b \ A).card : ℝ) + (A ∩ cell blk b).card = (cell blk b).card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter (cell blk b) A
  have h3 : (1 / (q : ℝ) ^ 2 + 2 * ε₂) * (cell blk b).card ≤ 9 / 20 * (cell blk b).card :=
    mul_le_mul_of_nonneg_right (by linarith only [s1, hε]) (Nat.cast_nonneg _)
  have h4 : ((cell blk b).card : ℝ) ≤ 2 * (A ∩ cell blk b).card := by
    linarith only [h1, h2, h3, (Nat.cast_nonneg (cell blk b).card : (0 : ℝ) ≤ (cell blk b).card)]
  exact_mod_cast h4

open Classical in
/-- **The two chains are close**, for a test function that depends only on the number of sites in each part, if the differences
are rare, the first chain stays in the window and most sites are touched before the last `J` gates. -/
private theorem core {M a₂ J : ℕ} {K c' ν ε₂ τ₁ τ₂ τ₃ π : ℝ} (hq : 2 ≤ q) (hε₂ : ε₂ ≤ 1 / 10) {v : Policy N}
    (hv : ∀ t U e, 0 ≤ v t U e) (h1 : ∀ t U, ∑ e, v t U e ≤ 1) {b : Fin N → Fin M} {blk : Fin N → Fin m}
    (hb : ∀ i, ∃ j, cell b i ⊆ cell blk j) {g : Finset (Fin N) → ℝ} (hK : 0 ≤ K) (hc' : 0 < c') (hν : 0 < ν)
    (hνN : ν * ν = N) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ₃ : 0 ≤ τ₃) (hπ0 : 0 ≤ π)
    (hS : ∀ (S : List (Edge N)) (A A' : Finset (Fin N)), A ⊆ A' →
      |suppEx q S (fun φ => g (φ A)) - suppEx q S fun φ => g (φ A')| ≤
        suppEx q S fun φ => min 1 (∑ i, K * (((φ A' \ φ A) ∩ cell b i).card : ℝ) /
          √((noiseSet S A (cell b i)).card + 1)))
    (hN : ∀ (U A β : Finset (Fin N)) (j : Fin m), β ⊆ cell blk j → ν ≤ β.card → 2 * (β ∩ U).card ≤ β.card →
      (∀ b', (cell blk b').card ≤ 2 * (A ∩ cell blk b').card) →
      polMean v 0 J U (fun S => if ((noiseSet S A β).card : ℝ) < c' * β.card then 1 else 0) ≤ τ₁)
    (U : Finset (Fin N)) {B B' : Finset (Fin N)} (hBB : B ⊆ B')
    (hU : ∀ β : Finset (Fin N), polMean v J a₂ U (fun S => ((Cover.rest U S ∩ β).card : ℝ)) ≤ β.card * τ₂)
    (hW : chainMean q v J a₂ U (fun _ φ => if Window q (2 * ε₂) blk (φ B) then 0 else 1) ≤ τ₃)
    (hπ : ∀ x, chainMean q v 0 (a₂ + J) U (fun _ φ => if x ∈ φ B' \ φ B then 1 else 0) ≤ π) :
    |chainMean q v 0 (a₂ + J) U (fun _ φ => g (φ B)) - chainMean q v 0 (a₂ + J) U fun _ φ => g (φ B')| ≤
      M * (τ₁ + 2 * τ₂ + τ₃ + K * (1 + √c' / c') * ν * π) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin M → ℝ, ∀ i, κ i =
    if ν ≤ ((cell b i).card : ℝ) then K * (1 / √(c' * (cell b i).card)) else K := ⟨_, fun _ => rfl⟩
  have hκ0 : ∀ i, 0 ≤ κ i := fun i => by
    rw [hκ]
    split_ifs
    · exact mul_nonneg hK (one_div_nonneg.2 (Real.sqrt_nonneg _))
    · exact hK
  -- the noise is too weak in the part `i`
  obtain ⟨bad, hbad⟩ : ∃ bad : Fin M → Finset (Fin N) → List (Edge N) → ℝ, ∀ i A S, bad i A S =
    if ν ≤ ((cell b i).card : ℝ) ∧ ((noiseSet S A (cell b i)).card : ℝ) < c' * (cell b i).card then 1 else 0 :=
    ⟨_, fun _ _ _ => rfl⟩
  -- the last `J` gates
  have hend : ∀ (U' A A' : Finset (Fin N)), A ⊆ A' →
      |chainMean q v 0 J U' (fun _ φ => g (φ A)) - chainMean q v 0 J U' fun _ φ => g (φ A')| ≤
        ∑ i, (polMean v 0 J U' (bad i A) + κ i * chainMean q v 0 J U' fun _ φ =>
          (((φ A' \ φ A) ∩ cell b i).card : ℝ)) := by
    intro U' A A' hA
    refine (smooth_end hS hv U' hA).trans ?_
    have h2 : chainMean q v 0 J U' (fun S φ => min 1 (∑ i, K * (((φ A' \ φ A) ∩ cell b i).card : ℝ) /
        √((noiseSet S A (cell b i)).card + 1))) ≤ chainMean q v 0 J U' fun S φ =>
          ∑ i, (bad i A S + κ i * (((φ A' \ φ A) ∩ cell b i).card : ℝ)) := by
      refine chain_mono hq1 hv 0 J U' fun S φ _ _ => ?_
      refine (hidden_le hK hc' hν (fun i => ((cell b i).card : ℝ)) (fun i => (((φ A' \ φ A) ∩ cell b i).card : ℝ))
        (fun i => ((noiseSet S A (cell b i)).card : ℝ)) (fun i => Nat.cast_nonneg _) fun i => Nat.cast_nonneg _).trans_eq ?_
      refine sum_congr rfl fun i _ => ?_
      rw [hbad, hκ]
    refine h2.trans_eq ?_
    rw [chain_sum univ q v 0 J U' fun i S φ => bad i A S + κ i * (((φ A' \ φ A) ∩ cell b i).card : ℝ)]
    refine sum_congr rfl fun i _ => ?_
    rw [chain_add q v 0 J U' (fun S _ => bad i A S) fun _ φ => κ i * (((φ A' \ φ A) ∩ cell b i).card : ℝ), chain_list,
      chain_const_mul]
  -- the first `a₂` gates
  have hall : |chainMean q v 0 (a₂ + J) U (fun _ φ => g (φ B)) - chainMean q v 0 (a₂ + J) U fun _ φ => g (φ B')| ≤
      ∑ i, (chainMean q v J a₂ U (fun S₁ φ₁ => polMean v 0 J (Cover.rest U S₁) (bad i (φ₁ B))) +
        κ i * chainMean q v 0 (a₂ + J) U fun _ φ => (((φ B' \ φ B) ∩ cell b i).card : ℝ)) := by
    obtain ⟨F, hF⟩ : ∃ F : Finset (Fin N) → List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ, F = fun V S₁ φ₁ =>
      chainMean q v 0 J (Cover.rest U S₁) fun _ φ₂ => g (φ₂ (φ₁ V)) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ, H = fun S₁ φ₁ =>
      ∑ i, (polMean v 0 J (Cover.rest U S₁) (bad i (φ₁ B)) + κ i * chainMean q v 0 J (Cover.rest U S₁) fun _ φ₂ =>
        (((φ₂ (φ₁ B') \ φ₂ (φ₁ B)) ∩ cell b i).card : ℝ)) := ⟨_, rfl⟩
    have hFH : ∀ S₁ φ₁, Monotone φ₁ → |F B S₁ φ₁ - F B' S₁ φ₁| ≤ H S₁ φ₁ := by
      intro S₁ φ₁ hφ
      rw [hF, hH]
      exact hend (Cover.rest U S₁) (φ₁ B) (φ₁ B') (hφ hBB)
    have hB1 : ∀ V, chainMean q v 0 (a₂ + J) U (fun _ φ => g (φ V)) = chainMean q v J a₂ U (F V) := by
      intro V
      rw [hF]
      exact chain_comp_zero q v a₂ J U fun _ φ => g (φ V)
    have hH1 : chainMean q v J a₂ U H = ∑ i, (chainMean q v J a₂ U (fun S₁ φ₁ =>
        polMean v 0 J (Cover.rest U S₁) (bad i (φ₁ B))) +
          κ i * chainMean q v 0 (a₂ + J) U fun _ φ => (((φ B' \ φ B) ∩ cell b i).card : ℝ)) := by
      rw [hH, chain_sum univ q v J a₂ U fun i S₁ φ₁ => polMean v 0 J (Cover.rest U S₁) (bad i (φ₁ B)) +
        κ i * chainMean q v 0 J (Cover.rest U S₁) fun _ φ₂ => (((φ₂ (φ₁ B') \ φ₂ (φ₁ B)) ∩ cell b i).card : ℝ)]
      refine sum_congr rfl fun i _ => ?_
      have h2 : chainMean q v 0 (a₂ + J) U (fun _ φ => (((φ B' \ φ B) ∩ cell b i).card : ℝ)) =
          chainMean q v J a₂ U fun S₁ φ₁ => chainMean q v 0 J (Cover.rest U S₁) fun _ φ₂ =>
            (((φ₂ (φ₁ B') \ φ₂ (φ₁ B)) ∩ cell b i).card : ℝ) :=
        chain_comp_zero q v a₂ J U fun _ φ => (((φ B' \ φ B) ∩ cell b i).card : ℝ)
      rw [chain_add q v J a₂ U (fun S₁ φ₁ => polMean v 0 J (Cover.rest U S₁) (bad i (φ₁ B))) fun S₁ φ₁ =>
        κ i * chainMean q v 0 J (Cover.rest U S₁) fun _ φ₂ => (((φ₂ (φ₁ B') \ φ₂ (φ₁ B)) ∩ cell b i).card : ℝ),
        chain_const_mul, h2]
    rw [hB1, hB1, ← hH1]
    have u1 : chainMean q v J a₂ U (F B) ≤ chainMean q v J a₂ U fun S φ => F B' S φ + H S φ :=
      chain_mono hq1 hv J a₂ U fun S φ hφ _ => by linarith only [(abs_le.1 (hFH S φ hφ)).2]
    have u2 : chainMean q v J a₂ U (F B') ≤ chainMean q v J a₂ U fun S φ => F B S φ + H S φ :=
      chain_mono hq1 hv J a₂ U fun S φ hφ _ => by linarith only [(abs_le.1 (hFH S φ hφ)).1]
    rw [chain_add] at u1 u2
    exact abs_le.2 ⟨by linarith only [u2], by linarith only [u1]⟩
  -- the differences in the part `i`
  have hdiff : ∀ i, chainMean q v 0 (a₂ + J) U (fun _ φ => (((φ B' \ φ B) ∩ cell b i).card : ℝ)) ≤ (cell b i).card * π := by
    intro i
    have h2 : chainMean q v 0 (a₂ + J) U (fun _ φ => (((φ B' \ φ B) ∩ cell b i).card : ℝ)) ≤
        chainMean q v 0 (a₂ + J) U fun _ φ => ∑ x ∈ cell b i, if x ∈ φ B' \ φ B then (1 : ℝ) else 0 := by
      refine chain_mono hq1 hv 0 (a₂ + J) U fun _ φ _ _ => le_of_eq ?_
      rw [disc_card_eq, disc_sum_mem (cell b i) fun x => if x ∈ φ B' \ φ B then (1 : ℝ) else 0]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ cell b i
      · rw [ite_eq_left hx]
        exact disc_ind_congr ⟨fun h => (mem_inter.1 h).1, fun h => mem_inter.2 ⟨h, hx⟩⟩
      · have h3 : x ∉ (φ B' \ φ B) ∩ cell b i := fun h => hx (mem_inter.1 h).2
        rw [ite_eq_right hx, ite_eq_right h3]
    refine h2.trans ?_
    rw [chain_sum (cell b i) q v 0 (a₂ + J) U fun x _ φ => if x ∈ φ B' \ φ B then (1 : ℝ) else 0]
    exact (sum_le_card_nsmul _ _ π fun x _ => hπ x).trans_eq (nsmul_eq_mul _ _)
  -- the parts in which the noise is too weak
  have hweak : ∀ i, chainMean q v J a₂ U (fun S₁ φ₁ => polMean v 0 J (Cover.rest U S₁) (bad i (φ₁ B))) ≤
      τ₁ + 2 * τ₂ + τ₃ := by
    intro i
    by_cases hi : ν ≤ ((cell b i).card : ℝ)
    · have hβ0 : (0 : ℝ) < (cell b i).card := hν.trans_le hi
      obtain ⟨j, hj⟩ := hb i
      have h2 : chainMean q v J a₂ U (fun S₁ φ₁ => polMean v 0 J (Cover.rest U S₁) (bad i (φ₁ B))) ≤
          chainMean q v J a₂ U fun S₁ φ₁ => (τ₁ + 2 / (cell b i).card * ((Cover.rest U S₁ ∩ cell b i).card : ℝ)) +
            if Window q (2 * ε₂) blk (φ₁ B) then 0 else 1 := by
        refine chain_mono hq1 hv J a₂ U fun S₁ φ₁ _ _ => ?_
        have h3 : 0 ≤ 2 / ((cell b i).card : ℝ) * ((Cover.rest U S₁ ∩ cell b i).card : ℝ) :=
          mul_nonneg (div_nonneg zero_le_two hβ0.le) (Nat.cast_nonneg _)
        have h4 : polMean v 0 J (Cover.rest U S₁) (bad i (φ₁ B)) ≤ 1 := by
          refine polMean_le_const hv h1 0 J _ zero_le_one fun S _ => ?_
          rw [hbad]
          exact disc_ind_le_one _
        by_cases hWi : Window q (2 * ε₂) blk (φ₁ B)
        · rw [ite_eq_left hWi, add_zero]
          by_cases h5 : 2 * (cell b i ∩ Cover.rest U S₁).card ≤ (cell b i).card
          · have h6 := hN (Cover.rest U S₁) (φ₁ B) (cell b i) j hj hi h5 (half_of_window hq hε₂ hWi)
            have h7 : polMean v 0 J (Cover.rest U S₁) (bad i (φ₁ B)) ≤ polMean v 0 J (Cover.rest U S₁) fun S =>
                if ((noiseSet S (φ₁ B) (cell b i)).card : ℝ) < c' * (cell b i).card then 1 else 0 := by
              refine polMean_mono hv 0 J _ fun S _ => le_of_eq ?_
              rw [hbad]
              exact disc_ind_congr ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
            linarith only [h3, h6, h7]
          · have h6 : ((cell b i).card : ℝ) ≤ 2 * ((Cover.rest U S₁ ∩ cell b i).card : ℝ) := by
              rw [inter_comm] at h5
              exact_mod_cast (not_le.1 h5).le
            have h7 := mul_le_mul_of_nonneg_left h6 (one_div_pos.2 hβ0).le
            have h8 : 1 / ((cell b i).card : ℝ) * (cell b i).card = 1 := one_div_mul_cancel hβ0.ne'
            have h9 : 1 / ((cell b i).card : ℝ) * (2 * ((Cover.rest U S₁ ∩ cell b i).card : ℝ)) =
                2 / ((cell b i).card : ℝ) * ((Cover.rest U S₁ ∩ cell b i).card : ℝ) := by ring
            linarith only [h4, h7, h8, h9, hτ₁]
        · rw [ite_eq_right hWi]
          linarith only [h3, h4, hτ₁]
      refine h2.trans ?_
      rw [chain_add q v J a₂ U (fun S₁ _ => τ₁ + 2 / (cell b i).card * ((Cover.rest U S₁ ∩ cell b i).card : ℝ)) fun _ φ₁ =>
        if Window q (2 * ε₂) blk (φ₁ B) then 0 else 1, chain_list,
        polMean_add v J a₂ U (fun _ => τ₁) fun S₁ => 2 / (cell b i).card * ((Cover.rest U S₁ ∩ cell b i).card : ℝ),
        polMean_const_mul]
      have h3 := polMean_le_const hv h1 J a₂ U hτ₁ (f := fun _ => τ₁) fun _ _ => le_rfl
      have h4 := mul_le_mul_of_nonneg_left (hU (cell b i)) (show 0 ≤ 2 / ((cell b i).card : ℝ) from
        div_nonneg zero_le_two hβ0.le)
      have h5 : 2 / ((cell b i).card : ℝ) * ((cell b i).card * τ₂) = 2 * τ₂ := by
        have h6 : 2 / ((cell b i).card : ℝ) * (cell b i).card = 2 := div_mul_cancel₀ _ hβ0.ne'
        linear_combination τ₂ * h6
      linarith only [h3, h4, h5, hW]
    · have h0' : 0 ≤ τ₁ + 2 * τ₂ + τ₃ := by linarith only [hτ₁, hτ₂, hτ₃]
      refine chain_le_const hq1 hv h1 J a₂ U h0' fun S₁ φ₁ _ _ => ?_
      refine (polMean_le_const hv h1 0 J _ le_rfl fun S _ => ?_).trans h0'
      have h2 : ¬ (ν ≤ ((cell b i).card : ℝ) ∧ ((noiseSet S (φ₁ B) (cell b i)).card : ℝ) < c' * (cell b i).card) :=
        fun h => hi h.1
      rw [hbad, ite_eq_right h2]
  refine hall.trans ?_
  have hterm : ∀ i, chainMean q v J a₂ U (fun S₁ φ₁ => polMean v 0 J (Cover.rest U S₁) (bad i (φ₁ B))) +
      κ i * chainMean q v 0 (a₂ + J) U (fun _ φ => (((φ B' \ φ B) ∩ cell b i).card : ℝ)) ≤
      τ₁ + 2 * τ₂ + τ₃ + K * (1 + √c' / c') * ν * π := by
    intro i
    have h2 := mul_le_mul_of_nonneg_left (hdiff i) (hκ0 i)
    have h3 : κ i * (cell b i).card ≤ K * (1 + √c' / c') * ν := by
      rw [hκ]
      refine coef_mul_card_le hK hc' hν hνN ?_ _ Iff.rfl
      exact_mod_cast card_finset_fin_le (cell b i)
    have h4 := mul_le_mul_of_nonneg_right h3 hπ0
    linarith only [hweak i, h2, h4]
  refine (sum_le_card_nsmul univ _ _ fun i _ => hterm i).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Conditioning on the event that every site is touched -/

section Condition

variable {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)

/-- The two orders of a covering list have the same law. -/
private theorem mean_orient (hc : 0 < coverMass (randomEdges w h0 h1 T)) (Q : Query) (f : Finset (Fin N) → ℝ)
    (V : Finset (Fin N)) :
    ((condCover (randomEdges w h0 h1 T) hc).orient Q).mean (fun S => suppEx q S fun φ => f (φ V)) =
      (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then suppEx q S.reverse fun φ => f (φ V) else 0) /
        coverMass (randomEdges w h0 h1 T) := by
  have e1 : (condCover (randomEdges w h0 h1 T) hc).mean (fun S => suppEx q S fun φ => f (φ V)) =
      (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then suppEx q S.reverse fun φ => f (φ V) else 0) /
        coverMass (randomEdges w h0 h1 T) := by
    rw [mean_condCover]
    refine congrArg (fun x => x / coverMass (randomEdges w h0 h1 T)) ?_
    refine (mean_randomEdges_rev w h0 h1 T fun S => if untouched S = ∅ then suppEx q S fun φ => f (φ V) else 0).symm.trans ?_
    change (randomEdges w h0 h1 T).mean (fun S => if untouched S.reverse = ∅ then
      suppEx q S.reverse fun φ => f (φ V) else 0) = _
    refine congrArg (randomEdges w h0 h1 T).mean (funext fun S => ?_)
    rw [untouched_reverse]
  have e2 : (condCover (randomEdges w h0 h1 T) hc).rev.mean (fun S => suppEx q S fun φ => f (φ V)) =
      (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then suppEx q S.reverse fun φ => f (φ V) else 0) /
        coverMass (randomEdges w h0 h1 T) :=
    mean_condCover (randomEdges w h0 h1 T) hc fun S => suppEx q S.reverse fun φ => f (φ V)
  cases Q
  · exact e2
  · exact e1
  · exact e1
  · exact e2

/-- The mean over the covering lists is close to the mean over the lists of the policy. -/
private theorem cover_close {ε P₁ cW : ℝ} (hcW : coverMass (randomEdges w h0 h1 T) = cW) (hc : 0 < cW)
    {P : (List (Edge N) → ℝ) → ℝ}
    (hP : ∀ f, (randomEdges w h0 h1 T).mean (fun S => good ε univ S * f S) = cW * P f) (hP₁ : P₁ = P fun _ => 1)
    {f : List (Edge N) → ℝ} (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1) :
    0 ≤ (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then f S else 0) / cW - P f ∧
      (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then f S else 0) / cW - P f ≤ 1 - P₁ := by
  have hg : ∀ S : List (Edge N), good ε univ S ≤ if untouched S = ∅ then 1 else 0 := fun S => by
    have h2 := good_le ε S univ
    rw [rest_univ] at h2
    exact h2
  have hgf : ∀ S : List (Edge N), good ε univ S * f S ≤ if untouched S = ∅ then f S else 0 := fun S => by
    have h2 := mul_le_mul_of_nonneg_right (hg S) (hf S).1
    by_cases h : untouched S = ∅
    · rw [ite_eq_left h, one_mul] at h2
      rw [ite_eq_left h]
      exact h2
    · rw [ite_eq_right h, zero_mul] at h2
      rw [ite_eq_right h]
      exact h2
  have hgf' : ∀ S : List (Edge N), (if untouched S = ∅ then f S else 0) + good ε univ S * 1 ≤
      (if untouched S = ∅ then 1 else 0) + good ε univ S * f S := fun S => by
    have h2 := mul_nonneg (sub_nonneg.2 (hg S)) (sub_nonneg.2 (hf S).2)
    by_cases h : untouched S = ∅
    · rw [ite_eq_left h] at h2
      rw [ite_eq_left h, ite_eq_left h]
      linarith only [h2]
    · rw [ite_eq_right h] at h2
      rw [ite_eq_right h, ite_eq_right h]
      linarith only [h2]
  have m1 := RandomSchedule.mean_mono (randomEdges w h0 h1 T) hgf
  have m2 := RandomSchedule.mean_mono (randomEdges w h0 h1 T) hgf'
  rw [RandomSchedule.mean_add, RandomSchedule.mean_add, hP, hP] at m2
  have m3 : (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then 1 else 0) = cW := hcW
  rw [hP] at m1
  rw [m3, ← hP₁] at m2
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then f S else 0) / cW := ⟨_, rfl⟩
  have hAc : (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then f S else 0) = cW * A := by
    rw [hA]
    exact ((mul_comm _ _).trans (div_mul_cancel₀ _ hc.ne')).symm
  rw [← hA]
  rw [hAc] at m1 m2
  constructor
  · have h2 := le_of_mul_le_mul_left m1 hc
    linarith only [h2]
  · have h2 : cW * (A + P₁) ≤ cW * (1 + P f) := by linarith only [m2]
    have h3 := le_of_mul_le_mul_left h2 hc
    linarith only [h3]

end Condition

/-! ## The number of gates -/

private theorem rate_prod {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : 4 * (a / (4 * b) * (b / a)) = 1 := by
  have h1 : a * (1 / a) = 1 := mul_one_div_cancel ha
  have h2 : b * (1 / b) = 1 := mul_one_div_cancel hb
  linear_combination b * (1 / b) * h1 + h2

private theorem exp_small {K a τ y : ℝ} (ha : 0 < a) (hτ : 0 < τ) (h : K / (a * τ) ≤ y) : K * Real.exp (-(a * y)) ≤ τ := by
  have h1 : K ≤ y * (a * τ) := (div_le_iff₀ (mul_pos ha hτ)).1 h
  have h2 : a * y ≤ Real.exp (a * y) := by linarith only [Real.add_one_le_exp (a * y)]
  have h3 : K ≤ τ * Real.exp (a * y) := by
    have h4 := mul_le_mul_of_nonneg_left h2 hτ.le
    linarith only [h1, h4]
  have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(a * y))).le
  have h6 : Real.exp (a * y) * Real.exp (-(a * y)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h7 : τ * Real.exp (a * y) * Real.exp (-(a * y)) = τ := by linear_combination τ * h6
  linarith only [h5, h7]

/-- `N = e^ℓ` is much larger than `ℓ = log N`. -/
private theorem log_facts {ℓ : ℝ} (hN : (0 : ℝ) < N) (hℓ : ℓ = Real.log N) (h0 : 0 ≤ ℓ) :
    (N : ℝ) = Real.exp ℓ ∧ 2 * ℓ ≤ N ∧ ℓ ≤ N ∧ √(N : ℝ) = Real.exp (ℓ / 2) ∧ ℓ / 2 ≤ √(N : ℝ) := by
  have h1 : (N : ℝ) = Real.exp ℓ := by
    rw [hℓ]
    exact (Real.exp_log hN).symm
  have h2 := Real.quadratic_le_exp_of_nonneg h0
  have h3 : √(N : ℝ) = Real.exp (ℓ / 2) := by
    have h4 : Real.exp ℓ = Real.exp (ℓ / 2) * Real.exp (ℓ / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1, h4, Real.sqrt_mul_self (Real.exp_pos _).le]
  have h5 : 2 * ℓ ≤ N := by
    rw [h1]
    linarith only [h2, sq_nonneg (ℓ - 1)]
  refine ⟨h1, h5, by linarith only [h5, h0], h3, ?_⟩
  rw [h3]
  linarith only [Real.add_one_le_exp (ℓ / 2)]

/-- The number of gates of the three stages. -/
private theorem count_facts {P η η₁ s₀ ℓ T kA s₁ : ℝ} {n : ℝ} (hn : 1 ≤ n) (hP1 : 1 / 4 ≤ P) (hP2 : P ≤ 5 / 12)
    (hη₁ : 0 < η₁) (hη1 : η₁ ≤ η) (hη2 : η₁ ≤ 1) (hs₀ : 0 ≤ s₀) (hℓn : 2 * ℓ ≤ n) (hℓ : (s₀ + 2) * (16 / η₁) ≤ ℓ)
    (hℓ0 : 2 * (s₀ + 2) ≤ ℓ) (hT : (1 + η) * (P * n * ℓ) ≤ T) (hkA : kA ≤ (1 + η₁ / 2) * P * (n * ℓ) + 1)
    (hs₁ : s₁ ≤ s₀ * n + 1) :
    kA + s₁ + η₁ / 16 * (n * ℓ) ≤ T ∧ kA + s₁ ≤ n ^ 2 ∧ 1 / 4 * (n * ℓ) ≤ T := by
  have hℓ' : 0 ≤ ℓ := by linarith only [hs₀, hℓ0]
  have hn0 : 0 ≤ n := by linarith only [hn]
  have hnℓ : 0 ≤ n * ℓ := mul_nonneg hn0 hℓ'
  have a1 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hη₁.le hn0)
  have a2 : η₁ * n * ((s₀ + 2) * (16 / η₁)) = 16 * ((s₀ + 2) * n) := by
    have h : η₁ * (1 / η₁) = 1 := mul_one_div_cancel hη₁.ne'
    linear_combination 16 * n * (s₀ + 2) * h
  have a3 := mul_le_mul_of_nonneg_right hP1 (mul_nonneg hη₁.le hnℓ)
  have a4 := mul_le_mul_of_nonneg_right hη1 (mul_nonneg (show 0 ≤ P by linarith only [hP1]) hnℓ)
  have a5 : 0 ≤ P * (n * ℓ) := mul_nonneg (by linarith only [hP1]) hnℓ
  refine ⟨?_, ?_, ?_⟩
  · linarith only [a1, a2, a3, a4, hT, hkA, hs₁, hn]
  · have b1 : (1 + η₁ / 2) * P ≤ 5 / 8 := by
      have h := mul_le_mul (show 1 + η₁ / 2 ≤ 3 / 2 by linarith only [hη2]) hP2 (by linarith only [hP1]) (by norm_num)
      linarith only [h]
    have b2 := mul_le_mul_of_nonneg_right b1 hnℓ
    have b3 := mul_le_mul_of_nonneg_left hℓn hn0
    have b4 := mul_le_mul_of_nonneg_left (hℓ0.trans (show ℓ ≤ n / 2 by linarith only [hℓn])) hn0
    have b5 : n ^ 2 = n * n := sq n
    have b6 := mul_le_mul_of_nonneg_left hn hn0
    rw [b5]
    have b7 : 0 ≤ s₀ * n := mul_nonneg hs₀ hn0
    linarith only [hkA, hs₁, b2, b3, b4, b6, b7, hn]
  · have c1 := mul_le_mul_of_nonneg_right hP1 hnℓ
    have c2 : 0 ≤ η * (P * (n * ℓ)) := mul_nonneg (by linarith only [hη₁, hη1]) a5
    linarith only [c1, c2, hT]

/-- After the early gates a given site is a difference with probability much smaller than `N^(-1/2)`. -/
private theorem rate_facts {P G η₁ ℓ kA cE : ℝ} (hN : (1 : ℝ) ≤ N) (hNℓ : (N : ℝ) = Real.exp ℓ)
    (hsq : √(N : ℝ) = Real.exp (ℓ / 2)) (hℓ0 : 0 ≤ ℓ) (hPG : 4 * (P * G) = 1) (hG : 0 ≤ G) (hη₁ : 0 < η₁) (hη2 : η₁ ≤ 1)
    (hkA : (1 + η₁ / 2) * P * (N * ℓ) ≤ kA) (hcE : 0 < cE) (hNc : (6 / cE) ^ 3 ≤ (N : ℝ)) :
    √(N : ℝ) * (Real.exp (-((1 - η₁ / 8) * (2 * G) * kA / N)) + Real.exp (-(cE * N))) ≤
      Real.exp (-(η₁ / 8 * ℓ)) + Real.exp (-(cE / 2 * N)) := by
  have hN0 : (0 : ℝ) < N := by linarith only [hN]
  have h1 : √(N : ℝ) * Real.exp (-((1 - η₁ / 8) * (2 * G) * kA / N)) ≤ Real.exp (-(η₁ / 8 * ℓ)) := by
    rw [hsq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have a1 : (1 + η₁ / 2) * P * ℓ ≤ kA / N := by
      rw [le_div_iff₀ hN0]
      linarith only [hkA]
    have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ (1 - η₁ / 8) * (2 * G) from
      mul_nonneg (by linarith only [hη2]) (by linarith only [hG]))
    have a3 : (1 - η₁ / 8) * (2 * G) * ((1 + η₁ / 2) * P * ℓ) = (1 - η₁ / 8) * (1 + η₁ / 2) / 2 * ℓ := by
      linear_combination (1 - η₁ / 8) * (1 + η₁ / 2) * ℓ / 2 * hPG
    have a4 : (1 - η₁ / 8) * (2 * G) * (kA / N) = (1 - η₁ / 8) * (2 * G) * kA / N := (mul_div_assoc _ _ _).symm
    have a5 : 1 / 2 + η₁ / 8 ≤ (1 - η₁ / 8) * (1 + η₁ / 2) / 2 := by
      have h := mul_le_mul_of_nonneg_left hη2 hη₁.le
      linarith only [h, hη₁]
    have a6 := mul_le_mul_of_nonneg_right a5 hℓ0
    rw [a3, a4] at a2
    linarith only [a2, a6]
  have h2 : √(N : ℝ) * Real.exp (-(cE * N)) ≤ Real.exp (-(cE / 2 * N)) := by
    have a1 : √(N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have b1 : √(N : ℝ) ≤ N := by
        rw [hsq, hNℓ]
        exact Real.exp_le_exp.2 (by linarith only [hℓ0])
      have b2 := mul_le_mul_of_nonneg_left hN hN0.le
      have b3 : (N : ℝ) ^ 2 = N * N := sq _
      rw [b3]
      linarith only [b1, b2]
    have a2 := a1.trans (sq_le_exp hcE hN0.le hNc)
    refine (mul_le_mul_of_nonneg_right a2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_add]
  exact add_le_add h1 h2

/-- **Opposite directions, on a covering list.** -/
theorem suppCover (hP : CoverPolicy) (hS : SmoothList) (hN : NoiseEnough) (hU : UntouchedDecay) (hR : HubReach)
    (hF : WindowFill) (hK : WindowKeep) (hE : DiscEarly) (hL : DiscLate) : SuppCover := by
  classical
  intro q η δ hq hη hδ
  have hq1 : 1 ≤ q := by omega
  -- the constants of the rate
  obtain ⟨-, -, -, -, r0, r1, -, g1⟩ := disc_consts hq
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) := ⟨_, rfl⟩
  have hG0 : 3 / 5 ≤ G := by
    rw [hG, g1]
    linarith only [r1]
  have hG1 : G ≤ 1 := by
    rw [hG, g1]
    linarith only [r0]
  have hPG : 4 * (P * G) = 1 := by
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    have h2 : (q : ℝ) ^ 2 - 1 ≠ 0 := by
      have h3 : 0 < (q : ℝ) ^ 2 - 1 := by nlinarith only [hq']
      exact h3.ne'
    rw [hP', hG]
    exact rate_prod h1 h2
  have hP0 : 0 ≤ P := by
    by_contra h
    have h1 := mul_neg_of_neg_of_pos (not_le.1 h) (show 0 < G by linarith only [hG0])
    linarith only [h1, hPG]
  have hP1 : 1 / 4 ≤ P := by linarith only [mul_le_mul_of_nonneg_left hG1 hP0, hPG]
  have hP2 : P ≤ 5 / 12 := by linarith only [mul_le_mul_of_nonneg_left hG0 hP0, hPG]
  obtain ⟨η₁, hη₁⟩ : ∃ η₁ : ℝ, η₁ = min η 1 := ⟨_, rfl⟩
  have hη1 : η₁ ≤ η := hη₁.trans_le (min_le_left _ _)
  have hη2 : η₁ ≤ 1 := hη₁.trans_le (min_le_right _ _)
  have hη0 : 0 < η₁ := by
    rw [hη₁]
    exact lt_min hη one_pos
  -- the constants that do not depend on the graph
  obtain ⟨ε₀, ε₁, hε₀, hε₀', hε₁, hE1⟩ := hE q (η₁ / 8) hq (by linarith only [hη0])
  obtain ⟨L, hL0, hen⟩ := entry hR hF hK q (η₁ / 16) hq (by linarith only [hη0])
  obtain ⟨KS, hKS, hS1⟩ := hS q hq
  refine ⟨ε₀, L, hε₀, hε₀', hL0, fun m c C hc => ?_⟩
  obtain ⟨Mm, hMm⟩ : ∃ Mm : ℝ, Mm = ((m + m : ℕ) : ℝ) + 1 := ⟨_, rfl⟩
  have hm0 : (0 : ℝ) ≤ ((m + m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hMm0 : 0 < Mm := by linarith only [hMm, hm0]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = δ / (16 * Mm) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by
    rw [hτ]
    exact div_pos hδ (by linarith only [hMm0])
  have hτM : τ * (16 * Mm) = δ := by
    rw [hτ]
    exact div_mul_cancel₀ _ (show 16 * Mm ≠ 0 from mul_ne_zero (by norm_num) hMm0.ne')
  have hδ16 : 0 < δ / 16 := by linarith only [hδ]
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂ : ℝ, ε₂ = min ε₁ (1 / 10) := ⟨_, rfl⟩
  have h21 : ε₂ ≤ ε₁ := hε₂.trans_le (min_le_left _ _)
  have h22 : ε₂ ≤ 1 / 10 := hε₂.trans_le (min_le_right _ _)
  have h20 : 0 < ε₂ := by
    rw [hε₂]
    exact lt_min hε₁ (by norm_num)
  obtain ⟨KE, cE, εE, sE, hcE, hεE, hE2⟩ := hE1 m c C hc
  obtain ⟨εn, sn, hεn, hen1⟩ := hen m c C ε₂ (δ / 16) hc h20 hδ16
  obtain ⟨cK, εK, hcK, hεK, hK1⟩ := hK q m c C ε₂ hq hc h20 h22
  obtain ⟨θ, c', εN, hθ, hθ1, hc', hεN, hN1⟩ := hN m c C τ hc hτ0
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = max (max sE sn) 1 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s₀ := (le_max_right _ _).trans_eq hs₀.symm
  have hsE : sE ≤ s₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans_eq hs₀.symm
  have hsn : sn ≤ s₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans_eq hs₀.symm
  obtain ⟨KL, εL, hεL, hL1⟩ := hL q m c C s₀ hq hc (by linarith only [hs1])
  -- the policy
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min (min εE εn) (min εK εN)) (min εL (1 / 4)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (lt_min (lt_min hεE hεn) (lt_min hεK hεN)) (lt_min hεL (by norm_num))
  have e1 : ε ≤ εE := hε.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have e2 : ε ≤ εn := hε.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have e3 : ε ≤ εK := hε.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e4 : ε ≤ εN := hε.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have e5 : ε ≤ εL := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e6 : ε ≤ 1 / 4 := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N1, hE3⟩ := hE2 ε hε0 e1
  obtain ⟨N2, hen2⟩ := hen1 ε hε0 e2
  obtain ⟨N3, hK2⟩ := hK1 ε hε0 e3
  obtain ⟨N4, hN2⟩ := hN1 ε hε0 e4
  obtain ⟨N5, hL2⟩ := hL1 ε hε0 e5
  obtain ⟨N6, hP3⟩ := hP ε (δ / 16) hε0 e6 hδ16
  -- the size of the graph
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = KS * (1 + √c' / c') * (|KL| * (2 * |KE|)) := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by
    rw [hK₀]
    exact mul_nonneg (mul_nonneg hKS.le (add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) hc'.le)))
      (mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _)))
  have hτ2 : 0 < τ / 2 := by linarith only [hτ0]
  obtain ⟨R, hR'⟩ : ∃ R : ℝ, R = max (max (max ((s₀ + 2) * (16 / η₁)) (2 * (s₀ + 2))) (max ((6 / cE) ^ 3) (2 * (N4 : ℝ))))
    (max (max (1 / (1 / 4 * τ)) (1 / (cK * τ))) (max (K₀ / (η₁ / 8 * (τ / 2))) (K₀ / (cE / 2 * (τ / 2))))) := ⟨_, rfl⟩
  refine ⟨max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) (max 1 ⌈Real.exp R⌉₊)),
    fun N T blk w h0 h1 hNN hw hT hcov Q g hg V W hV hW => ?_⟩
  simp only [max_le_iff] at hNN
  obtain ⟨⟨⟨n1, n2⟩, n3, n4⟩, ⟨n5, n6⟩, n7, n8⟩ := hNN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast n7
  have hN0 : (0 : ℝ) < N := by linarith only [hN1']
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log N := ⟨_, rfl⟩
  have hRℓ : R ≤ ℓ := by
    rw [hℓ]
    exact le_log_of_ceil n8 hN0
  rw [hR'] at hRℓ
  simp only [max_le_iff] at hRℓ
  obtain ⟨⟨⟨R1, R2⟩, R3, R4⟩, ⟨R5, R6⟩, R7, R8⟩ := hRℓ
  have hℓ0 : 0 ≤ ℓ := by linarith only [R2, hs1]
  obtain ⟨hNℓ, h2ℓ, hℓN, hsq, hsqℓ⟩ := log_facts hN0 hℓ hℓ0
  have hwc : GoodWeight c C (1 / 4) L blk w := hw.mono hε₀' le_rfl
  have hw4 : GoodWeight c C (1 / 4) 0 blk w := hw.mono hε₀' hL0.le
  have hwE : GoodWeight c C ε₀ 0 blk w := hw.mono le_rfl hL0.le
  -- the three stages
  obtain ⟨kA, hkA⟩ : ∃ kA : ℕ, kA = ⌈(1 + η₁ / 2) * P * ((N : ℝ) * ℓ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℕ, s₁ = ⌈s₀ * (N : ℝ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈θ * (N : ℝ)⌉₊ := ⟨_, rfl⟩
  have hkA0 : (1 + η₁ / 2) * P * ((N : ℝ) * ℓ) ≤ kA := by
    rw [hkA]
    exact Nat.le_ceil _
  have hkA1 : (kA : ℝ) ≤ (1 + η₁ / 2) * P * ((N : ℝ) * ℓ) + 1 := by
    rw [hkA]
    exact ceil_le_add_one (mul_nonneg (mul_nonneg (by linarith only [hη0]) hP0) (mul_nonneg hN0.le hℓ0))
  have hs₁0 : s₀ * N ≤ s₁ := by
    rw [hs₁]
    exact Nat.le_ceil _
  have hs₁1 : (s₁ : ℝ) ≤ s₀ * N + 1 := by
    rw [hs₁]
    exact ceil_le_add_one (mul_nonneg (by linarith only [hs1]) hN0.le)
  have hJs : J ≤ s₁ := by
    rw [hJ, hs₁]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (hθ1.trans hs1) hN0.le)
  have hT' : (1 + η) * (P * N * ℓ) ≤ T := by
    rw [hP', hℓ]
    exact hT
  obtain ⟨c1, c2, c3⟩ := count_facts hN1' hP1 hP2 hη0 hη1 hη2 (by linarith only [hs1]) h2ℓ R1 R2 hT' hkA1 hs₁1
  have hsum : kA + s₁ ≤ N ^ 2 := by exact_mod_cast c2
  have hTn : kA + s₁ ≤ T := by
    have h2 : ((kA + s₁ : ℕ) : ℝ) ≤ T := by
      rw [Nat.cast_add]
      linarith only [c1, mul_nonneg hη0.le (mul_nonneg hN0.le hℓ0)]
    exact_mod_cast h2
  obtain ⟨kX, hkX⟩ : ∃ kX, T = kX + (kA + s₁) := ⟨T - (kA + s₁), by omega⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, kA + s₁ = a₂ + J := ⟨kA + (s₁ - J), by omega⟩
  have hkXℓ : η₁ / 16 * (N * Real.log N) ≤ kX := by
    have h2 : (T : ℝ) = kX + (kA + s₁) := by
      rw [hkX, Nat.cast_add, Nat.cast_add]
    rw [← hℓ]
    linarith only [c1, h2]
  have ha₂A : (kA : ℝ) ≤ a₂ := by exact_mod_cast (show kA ≤ a₂ by omega)
  -- the policy
  have hrate : ∀ x, 1 / (N : ℝ) ≤ siteRate w x := fun x => by
    refine le_trans ?_ (hw4.rate_ge x)
    have h2 : (1 - 1 / 4 : ℝ) * (2 / N) = 3 / 2 * (1 / N) := by ring
    rw [h2]
    linarith only [(one_div_pos.2 hN0).le]
  obtain ⟨hv, hcm, hcW, hgood, hmass⟩ := hP3 N T w h0 h1 n6 hrate (by rw [← hℓ]; exact c3)
  obtain ⟨v, hv'⟩ : ∃ v : Policy N, v = tiltPolicy ε w := ⟨_, rfl⟩
  rw [← hv'] at hv hgood hmass
  -- the error terms
  obtain ⟨πE, hπE⟩ : ∃ πE : ℝ, πE = |KE| *
    (Real.exp (-((1 - η₁ / 8) * (2 * G) * kA / N)) + Real.exp (-(cE * N))) := ⟨_, rfl⟩
  have hπE0 : 0 ≤ πE := by
    rw [hπE]
    exact mul_nonneg (abs_nonneg _) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have t2 : Real.exp (-((a₂ : ℝ) / N)) ≤ τ := by
    have h2 : 1 / 4 * ℓ ≤ (a₂ : ℝ) / N := by
      rw [le_div_iff₀ hN0]
      have h3 := mul_le_mul (show (1 : ℝ) ≤ 1 + η₁ / 2 by linarith only [hη0]) hP1 (by norm_num)
        (show 0 ≤ 1 + η₁ / 2 by linarith only [hη0])
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hN0.le hℓ0)
      linarith only [h4, hkA0, ha₂A]
    have h5 := exp_small (K := 1) (show (0 : ℝ) < 1 / 4 by norm_num) hτ0 R5
    rw [one_mul] at h5
    exact (Real.exp_le_exp.2 (neg_le_neg h2)).trans h5
  have t3 : Real.exp (-(cK * N)) ≤ τ := by
    have h5 := exp_small (K := 1) hcK hτ0 (R6.trans hℓN)
    rw [one_mul] at h5
    exact h5
  have t4 : KS * (1 + √c' / c') * √(N : ℝ) * (|KL| * (2 * πE)) ≤ τ := by
    have h2 := rate_facts hN1' hNℓ hsq hℓ0 hPG (by linarith only [hG0]) hη0 hη2 hkA0 hcE (R3.trans hℓN)
    have h3 := mul_le_mul_of_nonneg_left h2 hK₀0
    have h4 := exp_small (show 0 < η₁ / 8 by linarith only [hη0]) hτ2 R7
    have h5 := exp_small (show 0 < cE / 2 by linarith only [hcE]) hτ2 (R8.trans hℓN)
    have h6 : KS * (1 + √c' / c') * √(N : ℝ) * (|KL| * (2 * πE)) =
        K₀ * (√(N : ℝ) * (Real.exp (-((1 - η₁ / 8) * (2 * G) * kA / N)) + Real.exp (-(cE * N)))) := by
      rw [hK₀, hπE]
      ring
    rw [h6]
    linarith only [h3, h4, h5]
  have hsqN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
  have hsq0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  -- one start compared with all sites
  have key : ∀ V : Finset (Fin N), V.Nonempty →
      |((condCover (randomEdges w h0 h1 T) hcov).orient Q).mean (fun S => suppEx q S fun φ => g (φ V)) -
        ((condCover (randomEdges w h0 h1 T) hcov).orient Q).mean (fun S => suppEx q S fun φ => g (φ univ))| ≤ δ / 2 := by
    intro B hB
    obtain ⟨g', hg', hsym, hmean⟩ := exists_symmetric (q := q) h0 h1 hw.blocks B hg
    rw [mean_orient, mean_orient, hmean T B (Or.inl rfl), hmean T univ (Or.inr rfl), hcm]
    have hf : ∀ (V : Finset (Fin N)) (S : List (Edge N)), 0 ≤ suppEx q S.reverse (fun φ => g' (φ V)) ∧
        suppEx q S.reverse (fun φ => g' (φ V)) ≤ 1 := by
      intro V S
      have h2 := suppEx_mono_nested hq1 S.reverse (F := fun _ => 0) (G := fun φ => g' (φ V)) fun φ _ _ => (hg' _).1
      have h3 := suppEx_mono_nested hq1 S.reverse (F := fun φ => g' (φ V)) (G := fun _ => 1) fun φ _ _ => (hg' _).2
      rw [suppEx_const] at h2 h3
      exact ⟨h2, h3⟩
    have close : ∀ V : Finset (Fin N),
        0 ≤ (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then
          suppEx q S.reverse fun φ => g' (φ V) else 0) / covW w T univ - chainMean q v 0 T univ (fun _ φ => g' (φ V)) ∧
        (randomEdges w h0 h1 T).mean (fun S => if untouched S = ∅ then
          suppEx q S.reverse fun φ => g' (φ V) else 0) / covW w T univ - chainMean q v 0 T univ (fun _ φ => g' (φ V)) ≤
            1 - polMean v 0 T univ fun _ => 1 := fun V =>
      cover_close h0 h1 T hcm hcW (P := fun f => polMean v 0 T univ f) (P₁ := polMean v 0 T univ fun _ => 1) hgood rfl
        (f := fun S => suppEx q S.reverse fun φ => g' (φ V)) (hf V)
    -- the start `V` along the policy
    have hstart : |chainMean q v 0 T univ (fun _ φ => g' (φ B)) - chainMean q v 0 T univ fun _ φ => g' (φ univ)| ≤
        δ / 16 + (m + m : ℕ) * (4 * τ + τ) := by
      -- the support is in the window after the first stage
      have hcore : ∀ (U A A' : Finset (Fin N)), A ⊆ A' → Window q ε₂ blk A →
          |chainMean q v 0 (kA + s₁) U (fun _ φ => g' (φ A)) - chainMean q v 0 (kA + s₁) U fun _ φ => g' (φ A')| ≤
            (m + m : ℕ) * (4 * τ + τ) := by
        intro U A A' hAA hWA
        have hπ : ∀ x, chainMean q v 0 (a₂ + J) U (fun _ φ => if x ∈ φ A' \ φ A then 1 else 0) ≤ |KL| * (2 * πE) := by
          rw [← ha₂]
          refine disc_site_le hq1 hv.nonneg hN0 U hAA (fun x => ?_) (fun U B B' hBB x => ?_)
          · have h2 := hE3 N blk w v n1 hwE hv s₁ kA ((mul_le_mul_of_nonneg_right hsE hN0.le).trans hs₁0)
              ((Nat.le_add_right kA s₁).trans hsum) U A A' hAA (window_mono h21 hWA) x
            refine le_trans h2 ?_
            rw [← hG, hπE]
            exact mul_le_mul_of_nonneg_right (le_abs_self KE) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          · exact hL2 N blk w v n5 hw4 hv s₁ hs₁0 (by linarith only [hs₁1, hN1']) U B B' hBB x
        have hbl : ∀ i, ∃ j, cell (splitBlk blk B) i ⊆ cell blk j := by
          intro i
          by_cases hne : (cell (splitBlk blk B) i).Nonempty
          · obtain ⟨y, hy⟩ := hne
            refine ⟨blk y, fun z hz => mem_filter.2 ⟨mem_univ z, ?_⟩⟩
            exact (splitBlk_eq ((mem_filter.1 hz).2.trans (mem_filter.1 hy).2.symm)).2
          · obtain ⟨x, _⟩ := hB
            refine ⟨blk x, fun z hz => absurd ⟨z, hz⟩ hne⟩
        have hnoise : ∀ (U A β : Finset (Fin N)) (j : Fin m), β ⊆ cell blk j → √(N : ℝ) ≤ β.card →
            2 * (β ∩ U).card ≤ β.card → (∀ b', (cell blk b').card ≤ 2 * (A ∩ cell blk b').card) →
            polMean v 0 J U (fun S => if ((noiseSet S A β).card : ℝ) < c' * β.card then 1 else 0) ≤ τ := by
          intro U A β j hβ hβN h2 h3
          have h4 : (N4 : ℝ) ≤ β.card := by linarith only [R4, hsqℓ, hβN]
          rw [hJ]
          exact hN2 N blk w v n4 hw4 hv U A β j hβ (by exact_mod_cast h4) h2 h3
        have hdecay : ∀ β : Finset (Fin N), polMean v J a₂ U (fun S => ((Cover.rest U S ∩ β).card : ℝ)) ≤
            β.card * Real.exp (-((a₂ : ℝ) / N)) := fun β => hU N m c C ε blk w v hε0 e6 n7 hw4 hv J a₂ U β
        have hkeep : chainMean q v J a₂ U (fun _ φ => if Window q (2 * ε₂) blk (φ A) then 0 else 1) ≤
            Real.exp (-(cK * N)) :=
          hK2 N blk w v n3 hw4 hv J a₂ ((Nat.le_add_right a₂ J).trans (ha₂.symm.trans_le hsum)) U A hWA
        have hres := core hq h22 hv.nonneg hv.sum_le hbl hKS.le hc' hsq0 hsqN hτ0.le (Real.exp_pos _).le (Real.exp_pos _).le
          (mul_nonneg (abs_nonneg KL) (mul_nonneg zero_le_two hπE0)) (hS1 N (m + m) (splitBlk blk B) g' hg' hsym)
          hnoise U hAA hdecay hkeep hπ
        rw [ha₂]
        refine hres.trans (mul_le_mul_of_nonneg_left ?_ hm0)
        linarith only [t2, t3, t4]
      have hE' : chainMean q v (kA + s₁) kX univ (fun _ φ => if Window q ε₂ blk (φ B) then 0 else 1) ≤ δ / 16 := by
        refine hen2 N blk w v n2 hwc hv (kA + s₁) kX ?_ hkXℓ univ B hB
        rw [Nat.cast_add]
        have h2 := mul_le_mul_of_nonneg_right hsn hN0.le
        linarith only [h2, hs₁0, (Nat.cast_nonneg kA : (0 : ℝ) ≤ kA)]
      have hc0 : 0 ≤ ((m + m : ℕ) : ℝ) * (4 * τ + τ) := mul_nonneg hm0 (by linarith only [hτ0])
      obtain ⟨F, hF'⟩ : ∃ F : Finset (Fin N) → List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ, F = fun V S₁ φ₁ =>
        chainMean q v 0 (kA + s₁) (Cover.rest univ S₁) fun _ φ₂ => g' (φ₂ (φ₁ V)) := ⟨_, rfl⟩
      have hF1 : ∀ V, chainMean q v 0 T univ (fun _ φ => g' (φ V)) = chainMean q v (kA + s₁) kX univ (F V) := by
        intro V
        rw [hF', hkX]
        exact chain_comp_zero q v kX (kA + s₁) univ fun _ φ => g' (φ V)
      have hF01 : ∀ V S₁ φ₁, 0 ≤ F V S₁ φ₁ ∧ F V S₁ φ₁ ≤ 1 := by
        intro V S₁ φ₁
        rw [hF']
        exact ⟨chain_nonneg hq1 hv.nonneg 0 _ _ fun _ _ => (hg' _).1,
          chain_le_const hq1 hv.nonneg hv.sum_le 0 _ _ zero_le_one fun _ _ _ _ => (hg' _).2⟩
      have hFd : ∀ S₁ φ₁, Monotone φ₁ → |F B S₁ φ₁ - F univ S₁ φ₁| ≤
          (if Window q ε₂ blk (φ₁ B) then 0 else 1) + ((m + m : ℕ) : ℝ) * (4 * τ + τ) := by
        intro S₁ φ₁ hφ
        by_cases hWB : Window q ε₂ blk (φ₁ B)
        · rw [ite_eq_left hWB, zero_add, hF']
          exact hcore (Cover.rest univ S₁) (φ₁ B) (φ₁ univ) (hφ (subset_univ B)) hWB
        · rw [ite_eq_right hWB]
          have a1 := hF01 B S₁ φ₁
          have a2 := hF01 univ S₁ φ₁
          exact abs_le.2 ⟨by linarith only [a1.1, a2.2, hc0], by linarith only [a1.2, a2.1, hc0]⟩
      have hsumE : chainMean q v (kA + s₁) kX univ (fun _ φ₁ => (if Window q ε₂ blk (φ₁ B) then 0 else 1) +
          ((m + m : ℕ) : ℝ) * (4 * τ + τ)) ≤ δ / 16 + ((m + m : ℕ) : ℝ) * (4 * τ + τ) := by
        rw [chain_add q v (kA + s₁) kX univ (fun _ φ₁ => if Window q ε₂ blk (φ₁ B) then 0 else 1) fun _ _ =>
          ((m + m : ℕ) : ℝ) * (4 * τ + τ)]
        exact add_le_add hE' (chain_le_const hq1 hv.nonneg hv.sum_le _ _ _ hc0 fun _ _ _ _ => le_rfl)
      rw [hF1, hF1]
      have u1 : chainMean q v (kA + s₁) kX univ (F B) ≤ chainMean q v (kA + s₁) kX univ fun S₁ φ₁ => F univ S₁ φ₁ +
          ((if Window q ε₂ blk (φ₁ B) then 0 else 1) + ((m + m : ℕ) : ℝ) * (4 * τ + τ)) :=
        chain_mono hq1 hv.nonneg _ _ _ fun S₁ φ₁ hφ _ => by linarith only [(abs_le.1 (hFd S₁ φ₁ hφ)).2]
      have u2 : chainMean q v (kA + s₁) kX univ (F univ) ≤ chainMean q v (kA + s₁) kX univ fun S₁ φ₁ => F B S₁ φ₁ +
          ((if Window q ε₂ blk (φ₁ B) then 0 else 1) + ((m + m : ℕ) : ℝ) * (4 * τ + τ)) :=
        chain_mono hq1 hv.nonneg _ _ _ fun S₁ φ₁ hφ _ => by linarith only [(abs_le.1 (hFd S₁ φ₁ hφ)).1]
      rw [chain_add q v (kA + s₁) kX univ (F univ) fun _ φ₁ => (if Window q ε₂ blk (φ₁ B) then 0 else 1) +
        ((m + m : ℕ) : ℝ) * (4 * τ + τ)] at u1
      rw [chain_add q v (kA + s₁) kX univ (F B) fun _ φ₁ => (if Window q ε₂ blk (φ₁ B) then 0 else 1) +
        ((m + m : ℕ) : ℝ) * (4 * τ + τ)] at u2
      exact abs_le.2 ⟨by linarith only [u2, hsumE], by linarith only [u1, hsumE]⟩
    have hsmall : ((m + m : ℕ) : ℝ) * (4 * τ + τ) ≤ 5 * (δ / 16) := by
      have h2 : ((m + m : ℕ) : ℝ) * τ ≤ Mm * τ := mul_le_mul_of_nonneg_right (by linarith only [hMm]) hτ0.le
      linarith only [h2, hτM]
    have d1 := close B
    have d2 := close univ
    have d3 := abs_le.1 (hstart.trans (add_le_add le_rfl hsmall))
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [d1.1, d2.2, d3.1, hmass, hδ]
    · linarith only [d1.2, d2.1, d3.2, hmass, hδ]
  have k1 := abs_le.1 (key V hV)
  have k2 := abs_le.1 (key W hW)
  exact abs_le.2 ⟨by linarith only [k1.1, k2.2], by linarith only [k1.2, k2.1]⟩

end StrongDesign.HubGraph

end
