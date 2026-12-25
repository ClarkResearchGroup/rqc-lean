import Misc.Designs.BlockEquilibration.WallCost.Basic

/-!
# Wall cost of layered architectures (Lemma 5.2 and the 1D brickwork case of Lemma 5.3)

* `layerBound` (`LayerBound`, Lemma 5.2): if the layers `M₁, …, M_L` are matchings and every two consecutive layers
  together form a connected graph, then `m*(M₁ ⋯ M_L) ≥ L - 1`.
  Proof: after a matching layer every wall set is closed under that layer (no gate of it crosses); a closed live
  set cannot be closed under the next layer too, since the union is connected; so the next layer costs a crossing.
* `brickworkMstar` (`BrickworkMstar`): `m*(brickwork n L) = L - 1` for `n ≥ 3`; the upper bound is the wall that
  alternates between `{0}` and `{0, 1}`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Closed sets and the layer lemma -/

/-- No gate of `M` crosses `D`. -/
private def LClosed (M : List (Gate n)) (D : Finset (Fin n)) : Prop := ∀ e ∈ M, ¬ IsCross D e

private theorem lclosed_append {M N : List (Gate n)} {D : Finset (Fin n)} :
    LClosed (M ++ N) D ↔ LClosed M D ∧ LClosed N D := by
  unfold LClosed
  simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he

/-- A live set closed under all gates of a connected gate graph is trivial. -/
private theorem lclosed_connected {M : List (Gate n)} {D : Finset (Fin n)} (hD : IsLive D)
    (hM : LClosed M D) (hc : (gateGraph M).Connected) : False := by
  obtain ⟨⟨x, hx⟩, hne⟩ := hD
  have : ∃ y, y ∉ D := by
    by_contra h
    push Not at h
    exact hne (eq_univ_of_forall h)
  obtain ⟨y, hy⟩ := this
  have hr := (hc.preconnected x y)
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ z, Relation.ReflTransGen (gateGraph M).Adj x z → z ∈ D := by
    intro z hz
    induction hz with
    | refl => exact hx
    | tail _ hab ih =>
      rename_i a b
      simp only [gateGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hab
      obtain ⟨⟨e, he, heq⟩, -⟩ := hab
      have hcl := hM e he
      unfold IsCross at hcl
      rw [not_not] at hcl
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2]; rw [h1] at ih; exact hcl.mp ih
      · rw [h2]; rw [h1] at ih; exact hcl.mpr ih
  exact hy (key y hr)

/-- Main step: a matching layer `M`, processed from `A`. Every closing set costs at least `m`; if `M` has a
crossing gate at `A` we gain `k ≤ 1` more. `F = R ++ M`, `R` already processed. -/
private theorem layer_ge {F : List (Gate n)} (hF : IsMatching F) (W : List (Gate n)) (m : ℕ∞)
    (H : ∀ D, LClosed F D → m ≤ mstarFrom W D) :
    ∀ (M R : List (Gate n)), F = R ++ M → ∀ A : Finset (Fin n), LClosed R A → ∀ k : ℕ∞, k ≤ 1 →
      (k ≠ 0 → ∃ e ∈ M, IsCross A e) → m + k ≤ mstarFrom (M ++ W) A := by
  intro M
  induction M with
  | nil =>
    intro R hR A hA k hk hk0
    have hk0' : k = 0 := by
      by_contra h
      obtain ⟨e, he, -⟩ := hk0 h
      simp at he
    subst hk0'
    simp only [List.nil_append, add_zero]
    by_cases hl : IsLive A
    · exact H A (by simpa [hR] using hA)
    · rw [mstarFrom_of_not_live hl]; exact le_top
  | cons e M ih =>
    intro R hR A hA k hk hk0
    by_cases hl : IsLive A
    · have hF' : IsMatching (R ++ e :: M) := hR ▸ hF
      by_cases hc : IsCross A e
      · rw [List.cons_append, mstarFrom_cons_cross hl hc]
        have hpw := List.pairwise_append.mp hF'
        have hdis : ∀ g ∈ R, g.fst ≠ e.fst ∧ g.fst ≠ e.snd ∧ g.snd ≠ e.fst ∧ g.snd ≠ e.snd := by
          intro g hg
          exact hpw.2.2 g hg e (List.mem_cons_self)
        have hcl : ∀ B : Finset (Fin n), (B = A ∪ {e.fst, e.snd} ∨ B = A \ {e.fst, e.snd}) →
            m ≤ mstarFrom (M ++ W) B := by
          intro B hB
          have := ih (R ++ [e]) (by simpa using hR) B ?_ 0 (by simp) ?_
          · simpa using this
          · intro g hg
            simp only [List.mem_append, List.mem_singleton] at hg
            rcases hg with hg | rfl
            · obtain ⟨h1, h2, h3, h4⟩ := hdis g hg
              have := hA g hg
              unfold IsCross at this ⊢
              rcases hB with rfl | rfl <;> simpa [h1, h2, h3, h4] using this
            · unfold IsCross
              rw [not_not]
              rcases hB with rfl | rfl
              · simp
              · simp
          · intro h; simp at h
        have h1 := hcl _ (Or.inl rfl)
        have h2 := hcl _ (Or.inr rfl)
        calc m + k ≤ 1 + m := by rw [add_comm]; gcongr
          _ ≤ 1 + min _ _ := by gcongr; exact le_min h1 h2
      · rw [List.cons_append, mstarFrom_cons_not_cross hl hc]
        refine ih (R ++ [e]) (by simpa using hR) A ?_ k hk ?_
        · intro g hg
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hA g hg
          · exact hc
        · intro h
          obtain ⟨g, hg, hgc⟩ := hk0 h
          rcases List.mem_cons.mp hg with rfl | hg
          · exact absurd hgc hc
          · exact ⟨g, hg, hgc⟩
    · rw [List.cons_append, mstarFrom_of_not_live hl]; exact le_top

private theorem layer_ge' {M : List (Gate n)} (hM : IsMatching M) (W : List (Gate n)) (m k : ℕ∞) (hk : k ≤ 1)
    (H : ∀ D, LClosed M D → m ≤ mstarFrom W D) (A : Finset (Fin n))
    (hk0 : k ≠ 0 → ∃ e ∈ M, IsCross A e) : m + k ≤ mstarFrom (M ++ W) A :=
  layer_ge hM W m H M [] (by simp) A (by intro e he; simp at he) k hk hk0

/-- Walls after a closed start: the layers after `P` cost one each. -/
private theorem layer_G (Ms : List (List (Gate n))) :
    ∀ P : List (Gate n), (∀ M ∈ P :: Ms, IsMatching M) →
    (P :: Ms).IsChain (fun M M' => (gateGraph (M ++ M')).Connected) →
    ∀ D, LClosed P D → (Ms.length : ℕ∞) ≤ mstarFrom Ms.flatten D := by
  induction Ms with
  | nil => intro P _ _ D _; simp
  | cons M2 Ms ih =>
    intro P hmat hch D hD
    by_cases hl : IsLive D
    · have hch' : (P :: M2 :: Ms).IsChain _ := hch
      rw [List.isChain_cons_cons] at hch'
      obtain ⟨hconn, hch2⟩ := hch'
      have hnc : ∃ e ∈ M2, IsCross D e := by
        by_contra hno
        push Not at hno
        exact lclosed_connected hl (lclosed_append.mpr ⟨hD, fun e he => by simpa using hno e he⟩) hconn
      have := layer_ge' (hmat M2 (by simp)) Ms.flatten (Ms.length : ℕ∞) 1 le_rfl
        (fun D' hD' => ih M2 (fun M hM => hmat M (by simpa using Or.inr hM)) hch2 D' hD') D (fun _ => hnc)
      rw [List.flatten_cons]
      simpa [add_comm] using this
    · rw [mstarFrom_of_not_live hl]; exact le_top

/-- **Lemma 5.2.** -/
theorem layerBound : LayerBound := by
  intro n Ms hmat hch
  refine le_mstar fun A => ?_
  cases Ms with
  | nil => simp
  | cons M Ms =>
    rw [List.flatten_cons]
    have := layer_ge' (hmat M (by simp)) Ms.flatten (Ms.length : ℕ∞) 0 (by simp)
      (fun D hD => layer_G Ms M hmat hch D hD) A (by simp)
    simpa using this

/-! ## Brickwork layers -/

private theorem mem_brickLayer {par : ℕ} {g : Gate n} (hg : g ∈ brickLayer n par) :
    g.fst.val % 2 = par % 2 ∧ g.snd.val = g.fst.val + 1 := by
  unfold brickLayer at hg
  rw [List.mem_filterMap] at hg
  obtain ⟨i, -, hi⟩ := hg
  split_ifs at hi with h
  · cases hi
    exact ⟨h.1, rfl⟩

private theorem exists_mem_brickLayer {par i : ℕ} (hi : i + 1 < n) (hp : i % 2 = par % 2) :
    ∃ e ∈ brickLayer n par, e.fst.val = i ∧ e.snd.val = i + 1 := by
  refine ⟨⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, fun hc => by simpa using congrArg Fin.val hc⟩, ?_, rfl, rfl⟩
  unfold brickLayer
  rw [List.mem_filterMap]
  refine ⟨⟨i, by omega⟩, List.mem_finRange _, ?_⟩
  simp [hp, hi]

private theorem brickLayer_matching (par : ℕ) : IsMatching (brickLayer n par) := by
  unfold IsMatching brickLayer
  rw [List.pairwise_filterMap]
  have := List.pairwise_lt_finRange n
  refine this.imp ?_
  intro i j hij a ha b hb
  split_ifs at ha hb with h1 h2
  · cases ha; cases hb
    have hij' : i.val < j.val := hij
    have : i.val + 2 ≤ j.val := by omega
    simp only [ne_eq, Fin.ext_iff]
    omega

private theorem brickLayer_nodup (par : ℕ) : (brickLayer n par).Nodup := by
  have h := brickLayer_matching (n := n) par
  unfold IsMatching at h
  refine List.Pairwise.imp ?_ h
  intro a b hab hc
  exact hab.1 (by rw [hc])

/-- `{0, …, k-1}`. -/
private def pre (n k : ℕ) : Finset (Fin n) := univ.filter fun x => x.val < k

private theorem mem_pre {k : ℕ} {x : Fin n} : x ∈ pre n k ↔ x.val < k := by simp [pre]

private theorem isCross_pre {k : ℕ} {g : Gate n} (hg : g.snd.val = g.fst.val + 1) :
    IsCross (pre n k) g ↔ g.fst.val + 1 = k := by
  unfold IsCross
  rw [mem_pre, mem_pre, hg]
  omega

private theorem pre_live (hn : 3 ≤ n) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 2) : IsLive (pre n k) := by
  refine ⟨⟨⟨0, by omega⟩, ?_⟩, ?_⟩
  · rw [mem_pre]; exact h1
  · intro h
    have : (⟨2, by omega⟩ : Fin n) ∈ pre n k := h ▸ mem_univ _
    rw [mem_pre] at this
    simp at this
    omega

private theorem brickLayer_connected (hn : 3 ≤ n) (a : ℕ) :
    (gateGraph (brickLayer n a ++ brickLayer n (a + 1))).Connected := by
  have hadj : ∀ i : ℕ, ∀ h : i + 1 < n,
      (gateGraph (brickLayer n a ++ brickLayer n (a + 1))).Adj ⟨i, by omega⟩ ⟨i + 1, h⟩ := by
    intro i h
    simp only [gateGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [Fin.ext_iff]⟩
    obtain ⟨e, he, h1, h2⟩ : ∃ e ∈ brickLayer n a ++ brickLayer n (a + 1), e.fst.val = i ∧ e.snd.val = i + 1 := by
      by_cases hp : i % 2 = a % 2
      · obtain ⟨e, he, h⟩ := exists_mem_brickLayer (par := a) h hp
        exact ⟨e, List.mem_append_left _ he, h⟩
      · obtain ⟨e, he, h⟩ := exists_mem_brickLayer (par := a + 1) h (by omega)
        exact ⟨e, List.mem_append_right _ he, h⟩
    refine ⟨e, he, ?_⟩
    have : e.fst = ⟨i, by omega⟩ := Fin.ext h1
    have h' : e.snd = ⟨i + 1, h⟩ := Fin.ext h2
    rw [this, h']
  have hreach : ∀ i : ℕ, ∀ h : i < n,
      (gateGraph (brickLayer n a ++ brickLayer n (a + 1))).Reachable ⟨0, by omega⟩ ⟨i, h⟩ := by
    intro i
    induction i with
    | zero => intro h; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro h
      exact (ih (by omega)).trans (hadj i h).reachable
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro x y
  exact ((hreach x.val x.isLt).symm).trans (hreach y.val y.isLt)

/-! ## Following one crossing per layer -/

private theorem mstarFrom_skip {M : List (Gate n)} {A : Finset (Fin n)} (h : ∀ g ∈ M, ¬ IsCross A g)
    (W : List (Gate n)) : mstarFrom (M ++ W) A = mstarFrom W A := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    rw [List.cons_append, mstarFrom_cons_of_not_cross (h e (by simp))]
    exact ih fun g hg => h g (by simp [hg])

private theorem mstarFrom_layer_step {M : List (Gate n)} (hM : M.Nodup) {e0 : Gate n} (he0 : e0 ∈ M)
    {A A' : Finset (Fin n)} (hA : IsLive A) (hc : IsCross A e0)
    (hA' : A' = A ∪ {e0.fst, e0.snd} ∨ A' = A \ {e0.fst, e0.snd})
    (h : ∀ g ∈ M, g ≠ e0 → ¬ IsCross A g ∧ ¬ IsCross A' g) (W : List (Gate n)) :
    mstarFrom (M ++ W) A ≤ 1 + mstarFrom W A' := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he0
  have hnd := List.nodup_append.mp hM
  have hs : ∀ g ∈ s, g ≠ e0 := fun g hg => hnd.2.2 g hg e0 List.mem_cons_self
  have ht : ∀ g ∈ t, g ≠ e0 := fun g hg hge => by
    subst hge
    exact (List.nodup_cons.mp hnd.2.1).1 hg
  have hsA : ∀ g ∈ s, ¬ IsCross A g := fun g hg => (h g (by simp [hg]) (hs g hg)).1
  have htA : ∀ g ∈ t, ¬ IsCross A' g := fun g hg => (h g (by simp [hg]) (ht g hg)).2
  rw [List.append_assoc, mstarFrom_skip hsA, List.cons_append, mstarFrom_cons_cross hA hc]
  gcongr
  rw [← mstarFrom_skip htA W]
  rcases hA' with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

private theorem brick_step (hn : 3 ≤ n) {s i0 k k' : ℕ} (hi0 : i0 + 1 < n) (hp : i0 % 2 = s % 2)
    (hk : k = i0 + 1) (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hother : ∀ i : ℕ, i % 2 = s % 2 → i ≠ i0 → i + 1 ≠ k ∧ i + 1 ≠ k')
    (hA' : (∀ x : Fin n, x ∈ pre n k' ↔ x ∈ pre n k ∨ x.val = i0 ∨ x.val = i0 + 1) ∨
      (∀ x : Fin n, x ∈ pre n k' ↔ x ∈ pre n k ∧ x.val ≠ i0 ∧ x.val ≠ i0 + 1))
    (W : List (Gate n)) :
    mstarFrom (brickLayer n s ++ W) (pre n k) ≤ 1 + mstarFrom W (pre n k') := by
  obtain ⟨e0, he0, h1, h2⟩ := exists_mem_brickLayer (par := s) hi0 hp
  refine mstarFrom_layer_step (brickLayer_nodup s) he0 (pre_live hn hk1 hk2) ?_ ?_ ?_ W
  · rw [isCross_pre (by omega)]; omega
  · rcases hA' with h | h
    · left; ext x; rw [h x]; simp [Fin.ext_iff, mem_pre, h1, h2]; try tauto
    · right; ext x; rw [h x]; simp [Fin.ext_iff, mem_pre, h1, h2]; try tauto
  · intro g hg hne
    obtain ⟨hg1, hg2⟩ := mem_brickLayer hg
    have hgi : g.fst.val ≠ i0 := fun hh => hne (by
      have a1 : g.fst = e0.fst := Fin.ext (by omega)
      have a2 : g.snd = e0.snd := Fin.ext (by omega)
      cases g; cases e0; simp_all)
    obtain ⟨o1, o2⟩ := hother _ hg1 hgi
    rw [isCross_pre hg2, isCross_pre hg2]
    exact ⟨o1, o2⟩

/-- Layers `s, s+1, …, s+L-1`. -/
private def brickFrom (n s L : ℕ) : List (Gate n) := ((List.range L).map fun l => brickLayer n (s + l)).flatten

private theorem brickFrom_succ (s L : ℕ) :
    brickFrom n s (L + 1) = brickLayer n s ++ brickFrom n (s + 1) L := by
  unfold brickFrom
  rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
  simp only [Function.comp_def, add_zero]
  refine congrArg (fun f => brickLayer n s ++ (List.map f (List.range L)).flatten) (funext fun l => ?_)
  simp only [Nat.succ_eq_add_one]
  congr 1
  omega

private theorem brickFrom_nil (s : ℕ) : brickFrom n s 0 = [] := rfl

private theorem brick_upper (hn : 3 ≤ n) (L : ℕ) : ∀ s : ℕ,
    (s % 2 = 1 → mstarFrom (brickFrom n s L) (pre n 2) ≤ L) ∧
    (s % 2 = 0 → mstarFrom (brickFrom n s L) (pre n 1) ≤ L) := by
  induction L with
  | zero =>
    intro s
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [brickFrom_nil, mstarFrom_nil]; simp [pre_live hn (by omega) le_rfl]
    · rw [brickFrom_nil, mstarFrom_nil]; simp [pre_live hn le_rfl (by omega)]
  | succ L ih =>
    intro s
    rw [brickFrom_succ]
    constructor
    · intro hs
      refine le_trans (brick_step hn (i0 := 1) (k := 2) (k' := 1) (by omega) (by omega) rfl (by omega)
        le_rfl ?_ ?_ _) ?_
      · intro i hi hne; omega
      · right; intro x; simp [mem_pre]; omega
      · have := (ih (s + 1)).2 (by omega)
        calc 1 + mstarFrom (brickFrom n (s + 1) L) (pre n 1) ≤ 1 + (L : ℕ∞) := by gcongr
          _ = ((L + 1 : ℕ) : ℕ∞) := by push_cast; ring
    · intro hs
      refine le_trans (brick_step hn (i0 := 0) (k := 1) (k' := 2) (by omega) (by omega) rfl le_rfl
        (by omega) ?_ ?_ _) ?_
      · intro i hi hne; omega
      · left; intro x; simp [mem_pre]; omega
      · have := (ih (s + 1)).1 (by omega)
        calc 1 + mstarFrom (brickFrom n (s + 1) L) (pre n 2) ≤ 1 + (L : ℕ∞) := by gcongr
          _ = ((L + 1 : ℕ) : ℕ∞) := by push_cast; ring

private theorem brickwork_eq (L : ℕ) : brickwork n L = brickFrom n 0 L := by
  unfold brickwork brickFrom
  simp

/-- **Lemma 5.3 (1D)**: `m*(brickwork n L) = L - 1` for `n ≥ 3`. -/
theorem brickworkMstar : BrickworkMstar := by
  intro n L hn
  apply le_antisymm
  · cases L with
    | zero =>
      refine le_trans (mstar_le _ (pre n 1)) ?_
      simp [brickwork, mstarFrom_nil, pre_live hn le_rfl (by omega)]
    | succ L =>
      refine le_trans (mstar_le _ (pre n 2)) ?_
      rw [brickwork_eq, brickFrom_succ, mstarFrom_skip, Nat.add_sub_cancel]
      · exact (brick_upper hn L 1).1 rfl
      · intro g hg
        obtain ⟨h1, h2⟩ := mem_brickLayer hg
        rw [isCross_pre h2]; omega
  · have hmat : ∀ M ∈ (List.range L).map (brickLayer n), IsMatching M := by
      intro M hM
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hM
      exact brickLayer_matching a
    have hch : ((List.range L).map (brickLayer n)).IsChain (fun M M' => (gateGraph (M ++ M')).Connected) := by
      rw [List.isChain_map, List.isChain_range]
      intro m _
      exact brickLayer_connected hn m
    have := layerBound n _ hmat hch
    simpa [brickwork] using this

end BlockEquilibration
