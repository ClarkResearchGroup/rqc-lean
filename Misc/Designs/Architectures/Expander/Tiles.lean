import Misc.Designs.Architectures.Expander.TileDefs
import RqcLean.Graph.TreeListing

/-!
# Cutting a bounded-degree connected graph into connected tiles of size between `ℓ` and `(D + 1) ℓ`

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, Section 2.2 of the expander note. Take a rooted spanning tree of `G`
(`Rqc.exists_rootedTree`; every vertex has at most `D` children). Repeatedly cut off the subtree of a deepest vertex
whose subtree has at least `ℓ` vertices: its children subtrees have fewer than `ℓ` vertices each, so it has at most
`1 + D (ℓ - 1)` vertices, and the rest stays closed under the parent map. When at most `(D + 1) ℓ` vertices remain,
they form the last tile.

## Main results

* `exists_tiles`: a connected graph `G` on `Fin n` with `DegLe G D` and `1 ≤ ℓ ≤ n` has a partition of the
  sites into `t` tiles `V i`, each connected inside `G` (`ConnIn`), with `ℓ ≤ |V i| ≤ (D + 1) ℓ`.
-/

noncomputable section

namespace StrongKDesign

open Classical

variable {n : ℕ}

section Peel

variable {par : Fin n → Fin n} {dep : Fin n → ℕ} {r : Fin n}

/-- `P` hangs from a top vertex: every other vertex of `P` is a non-root whose parent lies in `P`. -/
def TopConn (r : Fin n) (par : Fin n → Fin n) (P : Finset (Fin n)) : Prop :=
  ∃ top ∈ P, ∀ x ∈ P, x ≠ top → x ≠ r ∧ par x ∈ P

theorem exists_iter_root (ht : Rqc.RootedTree r par dep) (x : Fin n) : ∃ i, par^[i] x = r := by
  suffices h : ∀ k x, dep x = k → ∃ i, par^[i] x = r from h _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hk
    by_cases hx : x = r
    · exact ⟨0, hx⟩
    · obtain ⟨i, hi⟩ := ih (dep (par x)) (by have := ht.dep_par x hx; omega) (par x) rfl
      exact ⟨i + 1, by rwa [Function.iterate_succ_apply]⟩

theorem iter_mem {W : Finset (Fin n)} (hW : ∀ x ∈ W, par x ∈ W) {x : Fin n} (hx : x ∈ W) (k : ℕ) :
    par^[k] x ∈ W := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hW _ ih

theorem root_mem {W : Finset (Fin n)} (ht : Rqc.RootedTree r par dep) (hW : ∀ x ∈ W, par x ∈ W)
    (hne : W.Nonempty) : r ∈ W := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := exists_iter_root ht x
  rw [← hi]; exact iter_mem hW hx i

/-- The vertices of `W` below `v`. -/
def subW (par : Fin n → Fin n) (W : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  W.filter fun y => Rqc.IsDesc par v y

theorem mem_subW {W : Finset (Fin n)} {v y : Fin n} : y ∈ subW par W v ↔ y ∈ W ∧ ∃ i, par^[i] y = v :=
  Finset.mem_filter

theorem exists_child (hr : par r = r) {W : Finset (Fin n)} (hW : ∀ x ∈ W, par x ∈ W) (v : Fin n) :
    ∀ (i : ℕ) (y : Fin n), y ∈ W → par^[i] y = v → y ≠ v →
      ∃ c ∈ W, c ≠ r ∧ par c = v ∧ y ∈ subW par W c := by
  intro i
  induction i with
  | zero => intro y _ h hy; exact absurd h hy
  | succ i ih =>
    intro y hyW h hy
    rw [Function.iterate_succ_apply] at h
    by_cases hv : par y = v
    · refine ⟨y, hyW, ?_, hv, mem_subW.2 ⟨hyW, 0, rfl⟩⟩
      rintro rfl; exact hy (hr.symm.trans hv)
    · obtain ⟨c, hcW, hcr, hcv, hc⟩ := ih (par y) (hW y hyW) h hv
      obtain ⟨-, j, hj⟩ := mem_subW.1 hc
      exact ⟨c, hcW, hcr, hcv, mem_subW.2 ⟨hyW, j + 1, by rwa [Function.iterate_succ_apply]⟩⟩

theorem exists_parts (ht : Rqc.RootedTree r par dep) {D ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hch : ∀ x, (Finset.univ.filter fun c => c ≠ r ∧ par c = x).card ≤ D) :
    ∀ (m : ℕ) (W : Finset (Fin n)), W.card = m → (∀ x ∈ W, par x ∈ W) → ℓ ≤ W.card →
    ∃ parts : Finset (Finset (Fin n)),
      (∀ P ∈ parts, TopConn r par P ∧ ℓ ≤ P.card ∧ P.card ≤ (D + 1) * ℓ) ∧
      (∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q) ∧ (∀ x, x ∈ W ↔ ∃ P ∈ parts, x ∈ P) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro W hm hW hℓ
  by_cases hsmall : W.card ≤ (D + 1) * ℓ
  · have hne : W.Nonempty := Finset.card_pos.1 (by omega)
    have hr := root_mem ht hW hne
    refine ⟨{W}, ?_, ?_, ?_⟩
    · intro P hP
      rw [Finset.mem_singleton] at hP; subst hP
      exact ⟨⟨r, hr, fun x hx hxr => ⟨hxr, hW x hx⟩⟩, hℓ, hsmall⟩
    · intro P hP Q hQ hPQ
      simp only [Finset.mem_singleton] at hP hQ
      exact absurd (hP.trans hQ.symm) hPQ
    · intro x; simp
  · rw [not_le] at hsmall
    have hDℓ : (D + 1) * ℓ = D * ℓ + ℓ := by ring
    have hne : W.Nonempty := Finset.card_pos.1 (by omega)
    have hr := root_mem ht hW hne
    set C := W.filter fun w => ℓ ≤ (subW par W w).card with hC
    have hrC : r ∈ C := by
      refine Finset.mem_filter.2 ⟨hr, ?_⟩
      have : subW par W r = W := by
        ext y; rw [mem_subW]; constructor
        · exact fun h => h.1
        · intro hy; exact ⟨hy, exists_iter_root ht y⟩
      rw [this]; exact hℓ
    obtain ⟨v, hvC, hvmax⟩ := Finset.exists_max_image C dep ⟨r, hrC⟩
    obtain ⟨hvW, hvℓ⟩ := Finset.mem_filter.1 hvC
    set Ch := W.filter fun c => c ≠ r ∧ par c = v with hCh
    have hChD : Ch.card ≤ D := le_trans (Finset.card_le_card (fun c hc => by
        have hc' := (Finset.mem_filter.1 hc).2
        simp only [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc'⟩)) (hch v)
    have hchild : ∀ c ∈ Ch, (subW par W c).card ≤ ℓ - 1 := by
      intro c hc
      obtain ⟨hcW, hcr, hcv⟩ := Finset.mem_filter.1 hc
      by_contra hlt
      have hcC : c ∈ C := Finset.mem_filter.2 ⟨hcW, by omega⟩
      have h1 := hvmax c hcC
      have h2 := ht.dep_par c hcr
      rw [hcv] at h2; omega
    have hsubv : subW par W v ⊆ insert v (Ch.biUnion fun c => subW par W c) := by
      intro y hy
      obtain ⟨hyW, i, hi⟩ := mem_subW.1 hy
      by_cases hyv : y = v
      · exact Finset.mem_insert.2 (Or.inl hyv)
      · obtain ⟨c, hcW, hcr, hcv, hc⟩ := exists_child ht.par_root hW v i y hyW hi hyv
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hcW, hcr, hcv⟩, hc⟩))
    have hbi : (Ch.biUnion fun c => subW par W c).card ≤ D * ℓ := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (ℓ - 1) hchild).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul hChD (Nat.sub_le _ _)
    have hcardv : (subW par W v).card ≤ D * ℓ + 1 :=
      (Finset.card_le_card hsubv).trans ((Finset.card_insert_le _ _).trans (by omega))
    have hvsub : v ∈ subW par W v := mem_subW.2 ⟨hvW, 0, rfl⟩
    have hsubW : subW par W v ⊆ W := Finset.filter_subset _ _
    have hcardW' : (W \ subW par W v).card = W.card - (subW par W v).card :=
      Finset.card_sdiff_of_subset hsubW
    have hclosed' : ∀ x ∈ W \ subW par W v, par x ∈ W \ subW par W v := by
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨hW x hx.1, fun hp => hx.2 ?_⟩
      obtain ⟨-, i, hi⟩ := mem_subW.1 hp
      exact mem_subW.2 ⟨hx.1, i + 1, by rwa [Function.iterate_succ_apply]⟩
    have hvpos : 0 < (subW par W v).card := Finset.card_pos.2 ⟨v, hvsub⟩
    have hℓ' : ℓ ≤ (W \ subW par W v).card := by rw [hcardW']; omega
    obtain ⟨parts', h1, h2, h3⟩ := ih (W \ subW par W v).card (by omega) (W \ subW par W v) rfl hclosed' hℓ'
    have hmem' : ∀ P ∈ parts', ∀ x ∈ P, x ∈ W \ subW par W v := fun P hP x hx => (h3 x).2 ⟨P, hP, hx⟩
    have hdisj : ∀ Q ∈ parts', Disjoint (subW par W v) Q := fun Q hQ =>
      Finset.disjoint_left.2 fun x hx hxQ => (Finset.mem_sdiff.1 (hmem' Q hQ x hxQ)).2 hx
    have hnot : subW par W v ∉ parts' := fun hin =>
      (Finset.mem_sdiff.1 (hmem' _ hin v hvsub)).2 hvsub
    refine ⟨insert (subW par W v) parts', ?_, ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_insert.1 hP with rfl | hP
      · refine ⟨⟨v, hvsub, fun x hx hxv => ?_⟩, hvℓ, by omega⟩
        obtain ⟨hxW, i, hi⟩ := mem_subW.1 hx
        refine ⟨?_, ?_⟩
        · rintro rfl
          rw [Function.iterate_fixed ht.par_root] at hi
          exact hxv hi
        · refine mem_subW.2 ⟨hW x hxW, ?_⟩
          cases i with
          | zero => exact absurd hi hxv
          | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hi⟩
      · exact h1 P hP
    · intro P hP Q hQ hPQ
      rcases Finset.mem_insert.1 hP with rfl | hP <;> rcases Finset.mem_insert.1 hQ with rfl | hQ
      · exact absurd rfl hPQ
      · exact hdisj Q hQ
      · exact (hdisj P hP).symm
      · exact h2 P hP Q hQ hPQ
    · intro x
      constructor
      · intro hx
        by_cases hxs : x ∈ subW par W v
        · exact ⟨_, Finset.mem_insert_self _ _, hxs⟩
        · obtain ⟨P, hP, hxP⟩ := (h3 x).1 (Finset.mem_sdiff.2 ⟨hx, hxs⟩)
          exact ⟨P, Finset.mem_insert_of_mem hP, hxP⟩
      · rintro ⟨P, hP, hxP⟩
        rcases Finset.mem_insert.1 hP with rfl | hP
        · exact hsubW hxP
        · exact (Finset.mem_sdiff.1 (hmem' P hP x hxP)).1

theorem connIn_of_topConn {G : SimpleGraph (Fin n)} (ht : Rqc.RootedTree r par dep)
    (hadj : ∀ x, x ≠ r → G.Adj x (par x)) {P : Finset (Fin n)} (hP : TopConn r par P) : ConnIn G P := by
  obtain ⟨top, htop, hP⟩ := hP
  have key : ∀ k x, dep x = k → x ∈ P → (restrG G P).Reachable x top := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hk hx
      by_cases hxt : x = top
      · rw [hxt]
      · obtain ⟨hxr, hpx⟩ := hP x hx hxt
        have hd := ht.dep_par x hxr
        exact (SimpleGraph.Adj.reachable (show (restrG G P).Adj x (par x) from ⟨hx, hpx, hadj x hxr⟩)).trans (ih (dep (par x)) (by omega) (par x) rfl hpx)
  intro x hx y hy
  exact (key _ x rfl hx).trans (key _ y rfl hy).symm

end Peel

/-- **Tiles.** A connected graph of maximum degree `≤ D` on `Fin n` is cut into connected tiles with
`ℓ ≤ |V i| ≤ (D + 1) ℓ` (for `1 ≤ ℓ ≤ n`). -/
theorem exists_tiles {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {D : ℕ}
    (hD : DegLe G D) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∃ (t : ℕ) (V : Fin t → Finset (Fin n)), (∀ i, ConnIn G (V i)) ∧ (∀ i, ℓ ≤ (V i).card) ∧
      (∀ i, (V i).card ≤ (D + 1) * ℓ) ∧ (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧ (∀ x, ∃ i, x ∈ V i) := by
  obtain ⟨x0⟩ := hconn.nonempty
  obtain ⟨par, dep, ht, hadj⟩ := Rqc.exists_rootedTree hconn x0
  have hch : ∀ x, (Finset.univ.filter fun c => c ≠ x0 ∧ par c = x).card ≤ D := by
    intro x
    refine le_trans (Finset.card_le_card ?_) (hD x)
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have := hadj c hc.1
    rw [hc.2] at this
    exact this.symm
  obtain ⟨parts, h1, h2, h3⟩ := exists_parts ht hℓ1 hch _ Finset.univ rfl (fun _ _ => Finset.mem_univ _)
    (by simpa using hℓn)
  refine ⟨parts.card, fun i => (parts.equivFin.symm i).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact connIn_of_topConn ht hadj (h1 _ (parts.equivFin.symm i).2).1
  · intro i; exact (h1 _ (parts.equivFin.symm i).2).2.1
  · intro i; exact (h1 _ (parts.equivFin.symm i).2).2.2
  · intro i j hij
    refine h2 _ (parts.equivFin.symm i).2 _ (parts.equivFin.symm j).2 fun h => hij ?_
    exact parts.equivFin.symm.injective (Subtype.ext h)
  · intro x
    obtain ⟨P, hP, hxP⟩ := (h3 x).1 (Finset.mem_univ _)
    exact ⟨parts.equivFin ⟨P, hP⟩, by simpa using hxP⟩

end StrongKDesign
