import Designs.Graphs.BfsTree

/-!
# Matchings from the breadth-first tree

For a connected `G` of maximum degree `≤ Δ` and a set `V`, the tops `bfsTops G o V` (outside `V`, parent in `V`) and the
entries `bfsEntries G o V` (inside `V`, parent outside `V`) carry tree edges `(par c, c)` that are conflicts at `V`.
Sites with the same parent have the same weight and there are at most `Δ` of them, so one site per parent gives a set of
pairwise vertex-disjoint conflict edges of `G` of weight at least `1/Δ` of the total.

* `exists_matching_tops`: `∑_{t ∈ tops} kWt o t ≤ Δ ∑_{e ∈ Mt} min (kWt o e.1.1) (kWt o e.1.2)`.
* `exists_matching_entries`: the same for the entries.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

section Match

variable {G : SimpleGraph (Fin n)} {o : Fin n}

/-- One site per parent: a subset `T ⊆ X` on which `par` is injective, with `∑_X kWt ≤ Δ ∑_T kWt`. -/
lemma exists_rep [DecidableRel G.Adj] (hG : G.Connected) {lam : ℝ} (hlam : 1 ≤ lam) {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) (X : Finset (Fin n)) (hX : ∀ x ∈ X, x ≠ o) :
    ∃ T : Finset (Fin n), T ⊆ X ∧ Set.InjOn (bfsPar G o) ↑T ∧
      ∑ x ∈ X, kWt G lam o x ≤ Δ * ∑ x ∈ T, kWt G lam o x := by
  classical
  obtain ⟨T, hTX, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := bfsPar G o) (↑X)
    (X.image (bfsPar G o)) (by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (by simpa using hu)
      exact ⟨x, hx, rfl⟩)
  refine ⟨T, fun x hx => hTX hx, hinj, ?_⟩
  set h : Fin n → ℝ := fun u => lam⁻¹ * kWt G lam o u with hh
  have hlam0 : 0 < lam := by linarith
  have hk : ∀ x ∈ X, kWt G lam o x = h (bfsPar G o x) := by
    intro x hx
    simp only [hh, kWt_bfsPar hG hlam (hX x hx)]
    field_simp
  have hh0 : ∀ u, 0 ≤ h u := fun u => mul_nonneg (inv_nonneg.2 hlam0.le) (kWt_nonneg hlam0.le u)
  have e1 : ∑ x ∈ X, kWt G lam o x = ∑ x ∈ X, h (bfsPar G o x) := Finset.sum_congr rfl hk
  have e2 : ∑ x ∈ T, kWt G lam o x = ∑ x ∈ T, h (bfsPar G o x) :=
    Finset.sum_congr rfl fun x hx => hk x (hTX hx)
  have e3 : ∑ x ∈ T, h (bfsPar G o x) = ∑ u ∈ X.image (bfsPar G o), h u := by
    rw [← himg, Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
  rw [e1, e2, e3, Finset.sum_comp, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hcard : (X.filter fun x => bfsPar G o x = u).card ≤ Δ := by
    calc (X.filter fun x => bfsPar G o x = u).card ≤ (G.neighborFinset u).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨hxX, hxu⟩ := Finset.mem_filter.1 hx
          rw [SimpleGraph.mem_neighborFinset]
          rw [← hxu]
          exact bfsPar_adj hG (hX x hxX)
      _ = G.degree u := (G.card_neighborFinset_eq_degree u)
      _ ≤ Δ := hdeg u
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hh0 u)

/-- Matching from a set `X` of tree children: tree edges `(par x, x)`, one per parent. -/
theorem exists_matching_of [DecidableRel G.Adj] (hG : G.Connected) {lam : ℝ} (hlam : 1 ≤ lam) {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) (V X : Finset (Fin n)) (hX : ∀ x ∈ X, x ≠ o)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, bfsPar G o x ≠ y)
    (hconf : ∀ x ∈ X, (bfsPar G o x ∈ V ∧ x ∉ V) ∨ (bfsPar G o x ∉ V ∧ x ∈ V)) :
    ∃ Mt : Finset (Edge n), (∀ e ∈ Mt, G.Adj e.1.1 e.1.2) ∧ (∀ e ∈ Mt, IsConflict V e) ∧
      (∀ e ∈ Mt, ∀ e' ∈ Mt, e ≠ e' →
        Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) ∧
      ∑ x ∈ X, kWt G lam o x ≤
        Δ * ∑ e ∈ Mt, min (kWt G lam o e.1.1) (kWt G lam o e.1.2) := by
  classical
  obtain ⟨T, hTX, hinj, hsum⟩ := exists_rep hG hlam hdeg X hX
  let g : {x // x ∈ T} → Edge n := fun x => ⟨(bfsPar G o x.1, x.1), bfsPar_ne hG (hX _ (hTX x.2))⟩
  have hginj : Function.Injective g := by
    intro x y h
    exact Subtype.ext (congrArg (fun e : Edge n => e.1.2) h)
  refine ⟨Finset.univ.image g, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
    exact bfsPar_adj hG (hX _ (hTX x.2))
  · intro e he
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
    exact hconf _ (hTX x.2)
  · intro e he e' he' hne
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 he'
    have hxy : x.1 ≠ y.1 := fun h => hne (by rw [Subtype.ext h])
    have h1 : bfsPar G o x.1 ≠ bfsPar G o y.1 := fun h => hxy (hinj x.2 y.2 h)
    have h2 := hsep x.1 (hTX x.2) y.1 (hTX y.2)
    have h3 := hsep y.1 (hTX y.2) x.1 (hTX x.2)
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h <;> simp_all
  · rw [Finset.sum_image (fun a _ b _ h => hginj h), Finset.sum_coe_sort T
      (fun x => min (kWt G lam o (bfsPar G o x)) (kWt G lam o x))]
    refine hsum.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    exact (min_eq_right (kWt_le_bfsPar hG hlam (hX x (hTX hx)))).symm

/-- A matching in the tops: pairwise vertex-disjoint conflict edges of `G` at `V`, with
`∑_{t ∈ tops} kWt o t ≤ Δ ∑_{e ∈ Mt} min (kWt o e.1.1) (kWt o e.1.2)`. -/
theorem exists_matching_tops [DecidableRel G.Adj] (hG : G.Connected) {lam : ℝ} (hlam : 1 ≤ lam) {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) (V : Finset (Fin n)) :
    ∃ Mt : Finset (Edge n), (∀ e ∈ Mt, G.Adj e.1.1 e.1.2) ∧ (∀ e ∈ Mt, IsConflict V e) ∧
      (∀ e ∈ Mt, ∀ e' ∈ Mt, e ≠ e' →
        Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) ∧
      ∑ t ∈ bfsTops G o V, kWt G lam o t ≤
        Δ * ∑ e ∈ Mt, min (kWt G lam o e.1.1) (kWt G lam o e.1.2) := by
  refine exists_matching_of hG hlam hdeg V _ (fun x hx => (mem_bfsTops.1 hx).2.1) ?_ ?_
  · intro x hx y hy h
    exact (mem_bfsTops.1 hy).1 (h ▸ (mem_bfsTops.1 hx).2.2)
  · intro x hx
    obtain ⟨h1, -, h3⟩ := mem_bfsTops.1 hx
    exact Or.inl ⟨h3, h1⟩

/-- A matching in the entries; as `exists_matching_tops`. -/
theorem exists_matching_entries [DecidableRel G.Adj] (hG : G.Connected) {lam : ℝ} (hlam : 1 ≤ lam) {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) (V : Finset (Fin n)) :
    ∃ Mt : Finset (Edge n), (∀ e ∈ Mt, G.Adj e.1.1 e.1.2) ∧ (∀ e ∈ Mt, IsConflict V e) ∧
      (∀ e ∈ Mt, ∀ e' ∈ Mt, e ≠ e' →
        Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) ∧
      ∑ v ∈ bfsEntries G o V, kWt G lam o v ≤
        Δ * ∑ e ∈ Mt, min (kWt G lam o e.1.1) (kWt G lam o e.1.2) := by
  refine exists_matching_of hG hlam hdeg V _ (fun x hx => (mem_bfsEntries.1 hx).2.1) ?_ ?_
  · intro x hx y hy h
    exact (mem_bfsEntries.1 hx).2.2 (h ▸ (mem_bfsEntries.1 hy).1)
  · intro x hx
    obtain ⟨h1, -, h3⟩ := mem_bfsEntries.1 hx
    exact Or.inr ⟨h3, h1⟩

end Match

end StrongDesign
