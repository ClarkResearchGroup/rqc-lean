import StrongKDesign.BlockMiddle.HsSweep
import StrongKDesign.IntervalProj.Statement
import StrongKDesign.Brickwork.Rows.Brick

/-!
# The sum bound and the contraction of one sweep

`G` is a connected graph on `n ≥ 2` sites with maximum degree at most `D`, and `B` is a list of gates that fires every edge
of `G` exactly once and no other gate (`FiresOnce G B`); layers are not needed here. `γ` is a lower bound for the path gap
of the orders `r ≤ k` (`PathGapGe q k γ`). `(p, p')` is a sector with `1 ≤ p + p' ≤ k` and `α` a reference system.

## Main results (whole system)

* `sum_gate_ge`: `(γ² / 2) ⟨X, X - E X⟩ ≤ ∑_{e ∈ B} ⟨X, X - E_e X⟩`, with `E = haarCE` and `E_e = gateCE e`.
* `sweep_contraction`: `‖S^s X - E X‖² ≤ sweepRate (2 D) γ ^ s ‖X‖²` for the sweep `S = chanList B`. Here
  `sweepRate (2 D) γ = 1 / (1 + (γ² / 2) / (2 D)²)` is the square of the contraction factor of one sweep.

## Region versions

* `mapE f e`: the image of a gate under an embedding `f : Fin n ↪ Fin N` of the sites.
* `sum_gate_ge_region`, `sweep_contraction_region`: the same for the images of the gates on `N` sites, with the twirl of the
  image region `regionCE (univ.map f)` in place of the global twirl.
* `SiteLe D l`: every site lies on at most `D` gates of the list `l`; `SiteLe.touch`, `SiteLe.sublist`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

variable {n N q : ℕ}

/-! ## Lists of gates of bounded degree -/

/-- Every site lies on at most `D` gates of the list. -/
def SiteLe (D : ℕ) (l : List (Edge n)) : Prop := ∀ y, l.countP (OnSite y) ≤ D

theorem SiteLe.sublist {D : ℕ} {l l' : List (Edge n)} (h : SiteLe D l) (hs : l'.Sublist l) : SiteLe D l' :=
  fun y => (hs.countP_le).trans (h y)

theorem SiteLe.reverse {D : ℕ} {l : List (Edge n)} (h : SiteLe D l) : SiteLe D l.reverse :=
  fun y => by rw [List.countP_reverse]; exact h y

/-- A gate shares a site with at most `2 D` later and at most `2 D` earlier gates. -/
theorem SiteLe.touch {D : ℕ} {l : List (Edge n)} (h : SiteLe D l) (i : Fin l.length) :
    (Finset.univ.filter fun j : Fin l.length => i < j ∧ Touches (l.get i) (l.get j)).card ≤ 2 * D ∧
      (Finset.univ.filter fun j : Fin l.length => j < i ∧ Touches (l.get i) (l.get j)).card ≤ 2 * D := by
  have h1 := card_filter_touches_le h i (fun j => i < j) (fun j h => (ne_of_lt h).symm)
  have h2 := card_filter_touches_le h i (fun j => j < i) (fun j h => ne_of_lt h)
  omega

/-- The list fires every edge of `G` exactly once and no other gate. -/
def FiresOnce (G : SimpleGraph (Fin n)) (B : List (Edge n)) : Prop :=
  (∀ e ∈ B, G.Adj e.1.1 e.1.2) ∧ (∀ u v, G.Adj u v → s(u, v) ∈ B.map edgeSym) ∧ (B.map edgeSym).Nodup

theorem _root_.StrongKDesign.LayeredSweep.firesOnce {G : SimpleGraph (Fin n)} {χ : ℕ} {B : List (Edge n)} (h : LayeredSweep G χ B) :
    FiresOnce G B := ⟨h.1, h.2.1, h.2.2.1⟩

theorem FiresOnce.siteLe {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    {B : List (Edge n)} (h : FiresOnce G B) : SiteLe D B := by
  intro y
  refine le_trans ?_ (hD y)
  rw [List.countP_eq_length_filter, ← SimpleGraph.card_incidenceFinset_eq_degree,
    ← List.length_map (f := edgeSym)]
  have hnd : ((B.filter (OnSite y)).map edgeSym).Nodup := h.2.2.sublist (List.filter_sublist.map _)
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun z hz => ?_
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, OnSite, decide_eq_true_eq] at hz
  obtain ⟨e, ⟨he, hy⟩, rfl⟩ := hz
  rw [SimpleGraph.mem_incidenceFinset]
  refine ⟨h.1 e he, ?_⟩
  unfold edgeSym
  rw [Sym2.mem_iff]
  tauto

theorem FiresOnce.isWindow {G : SimpleGraph (Fin n)} (hG : G.Connected) {B : List (Edge n)} (h : FiresOnce G B) :
    IsWindow B := by
  refine hG.mono fun u v huv => ?_
  unfold StrongDesign.gateGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  obtain ⟨e, he, he'⟩ := List.mem_map.1 (h.2.1 u v huv)
  exact ⟨⟨e, he, he'.symm⟩, huv.ne⟩

/-! ## Images of gates -/

/-- The image of a gate under an embedding of the sites. -/
def mapE (f : Fin n ↪ Fin N) (e : Edge n) : Edge N := ⟨(f e.1.1, f e.1.2), fun h => e.2 (f.injective h)⟩

theorem edgeSym_mapE (f : Fin n ↪ Fin N) (e : Edge n) : edgeSym (mapE f e) = (edgeSym e).map f := rfl

theorem mapE_refl (e : Edge n) : mapE (Function.Embedding.refl _) e = e := rfl

theorem siteLe_map (f : Fin n ↪ Fin N) {D : ℕ} {l : List (Edge n)} (h : SiteLe D l) : SiteLe D (l.map (mapE f)) := by
  intro y
  rw [List.countP_map]
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    refine le_trans (le_of_eq (List.countP_congr fun e _ => ?_)) (h x)
    simp [OnSite, mapE]
  · rw [List.countP_eq_zero.2]
    · exact Nat.zero_le _
    · intro e _ h
      have h := of_decide_eq_true h
      exact h.elim (fun h => hy ⟨_, h⟩) fun h => hy ⟨_, h⟩

/-! ## Region versions -/

section Region

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem mapE_mem (f : Fin n ↪ Fin N) (e : Edge n) :
    (mapE f e).1.1 ∈ Finset.univ.map f ∧ (mapE f e).1.2 ∈ Finset.univ.map f :=
  ⟨Finset.mem_map_of_mem f (Finset.mem_univ _), Finset.mem_map_of_mem f (Finset.mem_univ _)⟩

/-- A region twirl absorbs the gates inside the region, after them. -/
theorem regionCE_chanList {R : Finset (Fin N)} : ∀ {l : List (Edge N)}, (∀ e ∈ l, e.1.1 ∈ R ∧ e.1.2 ∈ R) →
    ∀ X : Matrix (PReg N q p p' × α) (PReg N q p p' × α) ℂ,
      regionCE p p' α R (chanList p p' α l X) = regionCE p p' α R X
  | [], _, _ => rfl
  | e :: l, h, X => by
    have he := h e List.mem_cons_self
    rw [chanList_cons, regionCE_chanList (fun e' he' => h e' (List.mem_cons_of_mem _ he')),
      regionCE_gateCE p p' α e he.1 he.2]

/-- The image of a region twirl is fixed by the gates inside the region. -/
theorem chanList_regionCE {R : Finset (Fin N)} : ∀ {l : List (Edge N)}, (∀ e ∈ l, e.1.1 ∈ R ∧ e.1.2 ∈ R) →
    ∀ X : Matrix (PReg N q p p' × α) (PReg N q p p' × α) ℂ,
      chanList p p' α l (regionCE p p' α R X) = regionCE p p' α R X
  | [], _, _ => rfl
  | e :: l, h, X => by
    have he := h e List.mem_cons_self
    rw [chanList_cons, gateCE_regionCE p p' α e he.1 he.2,
      chanList_regionCE (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]

/-- **The sum bound on a region.** The gates of a window `T` on `n ≥ 2` sites are mapped into `N` sites by `f`. -/
theorem sum_gate_ge_region (f : Fin n ↪ Fin N) {k : ℕ} {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ)
    (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) (hn : 2 ≤ n) {T : List (Edge n)} (hT : IsWindow T)
    (X : Matrix (PReg N q p p' × α) (PReg N q p p' × α) ℂ) :
    γ ^ 2 / 2 * hsF (regionCE p p' α (Finset.univ.map f)) X ≤
      ∑ m : Fin T.length, hsF (gateCE p p' α (mapE f (T.get m))) X := by
  obtain ⟨VP⟩ := vPath_exists hn hT
  have hf : ∀ m : Fin T.length, 0 ≤ hsF (gateCE p p' α (mapE f (T.get m))) X := fun m =>
    hsF_nonneg (isCondExp_gateCE (q := q) p p' α _) X
  have hgate : ∀ (j : Fin (n - 1)) (i : Fin (VP.len j - 1)),
      hsF (gateCE p p' α (blockEdge ((VP.seg j).trans f) i)) X =
        hsF (gateCE p p' α (mapE f (T.get (VP.gate j i)))) X := by
    intro j i
    have h1 : edgeSym (mapE f (T.get (VP.gate j i))) = edgeSym (blockEdge ((VP.seg j).trans f) i) := by
      rw [edgeSym_mapE, VP.gate_sym j i]
      rfl
    rw [gateCE_eq_of_edgeSym_eq (q := q) p p' α h1]
  have hj : ∀ j : Fin (n - 1),
      γ * hsF (gateCE p p' α (mapE f (vEdge VP.v j (by have := j.2; omega)))) X ≤
        ∑ i : Fin (VP.len j - 1), hsF (gateCE p p' α (mapE f (T.get (VP.gate j i)))) X := by
    intro j
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := VP.ends_mem j
    have h := hsF_gateCE_le_seg p p' α hγ hgap hr hpk ((VP.seg j).trans f) (VP.two_le_len j)
      (mapE f (vEdge VP.v j (by have := j.2; omega))) ⟨a, congrArg f ha⟩ ⟨b, congrArg f hb⟩ X
    rwa [Finset.sum_congr rfl fun i _ => hgate j i] at h
  have hcount : ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1),
      hsF (gateCE p p' α (mapE f (T.get (VP.gate j i)))) X ≤
      2 * ∑ m : Fin T.length, hsF (gateCE p p' α (mapE f (T.get m))) X := by
    rw [show ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), hsF (gateCE p p' α (mapE f (T.get (VP.gate j i)))) X =
        ∑ x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)), hsF (gateCE p p' α (mapE f (T.get (VP.gate x.1 x.2)))) X from
      (Fintype.sum_sigma (fun x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)) =>
        hsF (gateCE p p' α (mapE f (T.get (VP.gate x.1 x.2)))) X)).symm]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Σ j : Fin (n - 1), Fin (VP.len j - 1)))
      (fun x => VP.gate x.1 x.2), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast VP.cong m) (hf m)
  -- the path gap on the virtual order
  have hn0 : 0 + n ≤ n := by omega
  set s := (vInterval VP.v 0 n hn0).trans f with hs
  have hpath := hsGap_blockTwirl s p p' α hgap hr hpk (by omega)
    (fun i => (parRepA p p' α).comp (gateRep (blockEdge s i))) (fun i u => rfl) X
  have hreg : regionCE (q := q) p p' α (Finset.univ.map f) = blockTwirl s p p' α := by
    refine regionCE_eq_blockTwirl s (fun x => ?_) p p' α
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨VP.v.symm y, congrArg f ?_⟩
      show VP.v ⟨0 + (VP.v.symm y).1, _⟩ = y
      simp only [Nat.zero_add, Fin.eta, Equiv.apply_symm_apply]
    · rintro ⟨j, rfl⟩
      exact ⟨_, rfl⟩
  rw [← hreg] at hpath
  have hsum : γ * hsF (regionCE p p' α (Finset.univ.map f)) X ≤ ∑ j : Fin (n - 1),
      hsF (gateCE p p' α (mapE f (vEdge VP.v j (by have := j.2; omega)))) X := by
    refine hpath.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : blockEdge s j = mapE f (vEdge VP.v j (by have := j.2; omega)) := by
      have := blockEdge_vInterval VP.v hn0 j
      simp only [Nat.zero_add] at this
      rw [← this]
      rfl
    rw [h1]
    rfl
  have h3 : γ * (γ * hsF (regionCE p p' α (Finset.univ.map f)) X) ≤
      2 * ∑ m : Fin T.length, hsF (gateCE p p' α (mapE f (T.get m))) X :=
    calc γ * (γ * hsF (regionCE p p' α (Finset.univ.map f)) X)
        ≤ γ * ∑ j : Fin (n - 1), hsF (gateCE p p' α (mapE f (vEdge VP.v j (by have := j.2; omega)))) X :=
          mul_le_mul_of_nonneg_left hsum hγ.le
      _ = ∑ j : Fin (n - 1), γ * hsF (gateCE p p' α (mapE f (vEdge VP.v j (by have := j.2; omega)))) X := by
          rw [Finset.mul_sum]
      _ ≤ ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1),
            hsF (gateCE p p' α (mapE f (T.get (VP.gate j i)))) X := Finset.sum_le_sum fun j _ => hj j
      _ ≤ _ := hcount
  nlinarith [h3]

theorem sweepRate_nonneg (g : ℕ) (γ : ℝ) : 0 ≤ sweepRate g γ := by unfold sweepRate; positivity

theorem sum_get_map {β : Type*} (f : Edge n → β) (T : List (Edge n)) (F : β → ℝ) :
    ∑ m : Fin (T.map f).length, F ((T.map f).get m) = ∑ m : Fin T.length, F (f (T.get m)) := by
  rw [← Equiv.sum_comp (finCongr (List.length_map (as := T) f).symm)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

/-- One sweep on a region, on the kernel of the region twirl. -/
theorem sweep_contraction_region_one (f : Fin n ↪ Fin N) {k D : ℕ} {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ)
    (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) (hD : 1 ≤ D) (hn : 2 ≤ n) {T : List (Edge n)} (hT : IsWindow T)
    (hTD : SiteLe D T) {X : Matrix (PReg N q p p' × α) (PReg N q p p' × α) ℂ}
    (hX : regionCE p p' α (Finset.univ.map f) X = 0) :
    hsN (chanList p p' α (T.map (mapE f)) X) ≤ sweepRate (2 * D) γ * hsN X := by
  have hin : ∀ e ∈ T.map (mapE f), e.1.1 ∈ Finset.univ.map f ∧ e.1.2 ∈ Finset.univ.map f := by
    intro e he
    obtain ⟨e', _, rfl⟩ := List.mem_map.1 he
    exact mapE_mem f e'
  set y := chanList p p' α (T.map (mapE f)) X with hy
  have hy0 : regionCE p p' α (Finset.univ.map f) y = 0 := by rw [hy, regionCE_chanList p p' α hin, hX]
  have hF : hsF (regionCE p p' α (Finset.univ.map f)) y = hsN y := by
    rw [hsF_eq (isCondExp_regionCE p p' α _), hy0, sub_zero]
  have h1 := sum_gate_ge_region p p' α f hγ hgap hr hpk hn hT y
  have h2 := sum_hsF_chanList_le p p' α (siteLe_map f hTD).touch X
  rw [sum_get_map (mapE f) T (fun e => hsF (gateCE p p' α e) (chanList p p' α (T.map (mapE f)) X))] at h2
  rw [hF] at h1
  have hg1 : (1 : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * D by omega)
  have hG : (0 : ℝ) < ((2 * D : ℕ) : ℝ) ^ 2 := by positivity
  have hrate : sweepRate (2 * D) γ = ((2 * D : ℕ) : ℝ) ^ 2 / (γ ^ 2 / 2 + ((2 * D : ℕ) : ℝ) ^ 2) := by
    unfold sweepRate
    field_simp
    ring
  have hD' : (0 : ℝ) < γ ^ 2 / 2 + ((2 * D : ℕ) : ℝ) ^ 2 := by positivity
  rw [hrate, div_mul_eq_mul_div, le_div_iff₀ hD']
  have h3 := h1.trans h2
  rw [← hy] at h3
  linarith

/-- **Contraction of `s` sweeps on a region**: the sweep `T` on `n` sites is mapped into `N` sites by `f`. -/
theorem sweep_contraction_region (f : Fin n ↪ Fin N) {k D : ℕ} {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ)
    (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) (hD : 1 ≤ D) (hn : 2 ≤ n) {T : List (Edge n)} (hT : IsWindow T)
    (hTD : SiteLe D T) (s : ℕ) (X : Matrix (PReg N q p p' × α) (PReg N q p p' × α) ℂ) :
    hsN (chanList p p' α (List.replicate s (T.map (mapE f))).flatten X -
      regionCE p p' α (Finset.univ.map f) X) ≤ sweepRate (2 * D) γ ^ s * hsN X := by
  have hin : ∀ e ∈ T.map (mapE f), e.1.1 ∈ Finset.univ.map f ∧ e.1.2 ∈ Finset.univ.map f := by
    intro e he
    obtain ⟨e', _, rfl⟩ := List.mem_map.1 he
    exact mapE_mem f e'
  have hE' := isCondExp_regionCE (q := q) p p' α (Finset.univ.map f)
  induction s with
  | zero => simpa using hsN_sub_map_le hE' X
  | succ s ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, chanList_append]
    set Y := chanList p p' α (List.replicate s (T.map (mapE f))).flatten X with hY
    have hE : regionCE p p' α (Finset.univ.map f) Y = regionCE p p' α (Finset.univ.map f) X := by
      rw [hY, regionCE_chanList p p' α]
      intro e he
      obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
      rw [List.eq_of_mem_replicate hl] at hel
      exact hin e hel
    have hW : regionCE p p' α (Finset.univ.map f) (Y - regionCE p p' α (Finset.univ.map f) Y) = 0 := by
      rw [map_sub, hE'.idem, sub_self]
    have h1 := sweep_contraction_region_one p p' α f hγ hgap hr hpk hD hn hT hTD hW
    rw [← hE] at ih
    have h3 : chanList p p' α (T.map (mapE f)) Y - regionCE p p' α (Finset.univ.map f) X =
        chanList p p' α (T.map (mapE f)) (Y - regionCE p p' α (Finset.univ.map f) Y) := by
      rw [map_sub, chanList_regionCE p p' α hin, hE]
    rw [h3, pow_succ, mul_comm (sweepRate (2 * D) γ ^ s)]
    calc _ ≤ sweepRate (2 * D) γ * hsN (Y - regionCE p p' α (Finset.univ.map f) Y) := h1
      _ ≤ sweepRate (2 * D) γ * (sweepRate (2 * D) γ ^ s * hsN X) :=
        mul_le_mul_of_nonneg_left ih (sweepRate_nonneg _ _)
      _ = _ := by ring

end Region

/-! ## The whole system -/

section Whole

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **The sum bound for a connected graph**: `(γ² / 2) ⟨X, X - E X⟩ ≤ ∑_{e ∈ B} ⟨X, X - E_e X⟩`. -/
theorem sum_gate_ge {k : ℕ} {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p') (hpk : p + p' ≤ k)
    (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected) {B : List (Edge n)} (hB : FiresOnce G B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    γ ^ 2 / 2 * hsF (haarCE p p' α) X ≤ ∑ m : Fin B.length, hsF (gateCE p p' α (B.get m)) X :=
  treeGap_haarCE p p' α hγ hgap hr hpk hn (hB.isWindow hG) X

theorem FiresOnce.isGSweep {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) {B : List (Edge n)} (hB : FiresOnce G B) : IsGSweep (2 * D) B :=
  ⟨hB.isWindow hG, (hB.siteLe hD).touch⟩

theorem one_le_of_degree (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) : 1 ≤ D := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact (hG.preconnected.degree_pos_of_nontrivial ⟨0, by omega⟩).trans_le (hD _)

/-- **The contraction of `s` sweeps of a connected graph of maximum degree at most `D`**:
`‖S^s X - E X‖² ≤ sweepRate (2 D) γ ^ s ‖X‖²`, `sweepRate (2 D) γ = 1 / (1 + (γ² / 2) / (2 D)²)`. -/
theorem sweep_contraction {k D : ℕ} {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected)
    (hD : ∀ v, G.degree v ≤ D) {B : List (Edge n)} (hB : FiresOnce G B) (s : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (chanList p p' α (List.replicate s B).flatten X - haarCE p p' α X) ≤ sweepRate (2 * D) γ ^ s * hsN X :=
  hsN_sweeps_sub_haarCE_le p p' α hγ hgap hr hpk (by have := one_le_of_degree hn hG hD; omega) hn
    (hB.isGSweep hG hD) s X

/-- The rate is less than one. -/
theorem sweepRate_lt_one {g : ℕ} {γ : ℝ} (hg : 1 ≤ g) (hγ : 0 < γ) : sweepRate g γ < 1 := by
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  unfold sweepRate
  rw [div_lt_one (by positivity)]
  have : 0 < γ ^ 2 / (2 * (g : ℝ) ^ 2) := by positivity
  linarith

end Whole

end IntervalProj

end StrongKDesign

end
