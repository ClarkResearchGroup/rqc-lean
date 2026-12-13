import Architectures.Grid.GridStatement

/-!
# Edge isoperimetry of the square grid

For `A ⊆ Fin (L * L)` (the `L × L` grid of `GridStatement.lean`), `bdG L A` is the set of ordered pairs `(x, y)` of
grid-adjacent sites with `x ∈ A`, `y ∉ A` (one pair per boundary edge).

## Main results

* `StrongDesign.Grid.iso_grid`: for `1 ≤ L`, `√(min(|A|, n − |A|)/2) ≤ |bdG L A|` with `n = L * L`.
* `StrongDesign.Grid.gridAdj_symm`, `StrongDesign.Grid.card_bdG_compl`: symmetry of the adjacency and
  `|bdG L Aᶜ| = |bdG L A|`.

The proof works on `Fin L × Fin L` (`adjP`, `bdP`) and transfers through `finProdFinEquiv`: a set with `|A| ≤ n/2`
either has no full row and no full column (then every row and column meeting `A` carries a boundary edge, and
`|A| ≤ r c`), or has a full row, so all columns meet `A`, at most `L/2` of them are full, and the others carry a
boundary edge each.
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongDesign.Grid

/-- Grid adjacency on `Fin L × Fin L` (row, column). -/
def adjP (L : ℕ) (a b : Fin L × Fin L) : Prop :=
  (a.1 = b.1 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1)) ∨
    (a.2 = b.2 ∧ (a.1.1 + 1 = b.1.1 ∨ b.1.1 + 1 = a.1.1))

/-- Boundary pairs `(x, y)`, `x ∈ A`, `y ∉ A`, adjacent, on `Fin L × Fin L`. -/
def bdP (L : ℕ) (A : Finset (Fin L × Fin L)) : Finset ((Fin L × Fin L) × (Fin L × Fin L)) :=
  univ.filter fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ adjP L p.1 p.2

/-- Boundary pairs `(x, y)`, `x ∈ A`, `y ∉ A`, grid-adjacent, on `Fin (L * L)`. -/
def bdG (L : ℕ) (A : Finset (Fin (L * L))) : Finset (Fin (L * L) × Fin (L * L)) :=
  univ.filter fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ gridAdj L p.1 p.2

theorem gridAdj_symm {L : ℕ} {x y : Fin (L * L)} (h : gridAdj L x y) : gridAdj L y x := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

theorem exists_change (p : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) (h : ¬ (p a ↔ p b)) :
    ∃ k, a ≤ k ∧ k < b ∧ ¬ (p k ↔ p (k + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd Iff.rfl h
  | succ b hab ih =>
    by_cases hb : (p a ↔ p b)
    · exact ⟨b, hab, Nat.lt_succ_self b, fun h' => h (hb.trans h')⟩
    · obtain ⟨k, h1, h2, h3⟩ := ih hb
      exact ⟨k, h1, Nat.lt_succ_of_lt h2, h3⟩

/-- A row meeting `A` and not contained in `A` carries a horizontal boundary pair. -/
theorem row_edge {L : ℕ} (A : Finset (Fin L × Fin L)) (i : Fin L)
    (h1 : ∃ j, (i, j) ∈ A) (h2 : ∃ j, (i, j) ∉ A) :
    ∃ q ∈ bdP L A, q.1.1 = i ∧ q.2.1 = i := by
  obtain ⟨j1, hj1⟩ := h1
  obtain ⟨j2, hj2⟩ := h2
  let p : ℕ → Prop := fun k => ∃ h : k < L, (i, (⟨k, h⟩ : Fin L)) ∈ A
  have hp : ∀ (k : ℕ) (h : k < L), p k ↔ (i, (⟨k, h⟩ : Fin L)) ∈ A :=
    fun k h => ⟨fun ⟨_, m⟩ => m, fun m => ⟨h, m⟩⟩
  have hne : ¬ (p j1.1 ↔ p j2.1) := by
    rw [hp j1.1 j1.2, hp j2.1 j2.2]
    simp [hj1, hj2]
  obtain ⟨k, hk', hk3⟩ : ∃ k, k + 1 < L ∧ ¬ (p k ↔ p (k + 1)) := by
    have := j1.2
    have := j2.2
    rcases le_total j1.1 j2.1 with hle | hle
    · obtain ⟨k, _, hk2, hk3⟩ := exists_change p hle hne
      exact ⟨k, by omega, hk3⟩
    · obtain ⟨k, _, hk2, hk3⟩ := exists_change p hle (fun h => hne h.symm)
      exact ⟨k, by omega, hk3⟩
  have hk : k < L := by omega
  rw [hp k hk, hp (k + 1) hk'] at hk3
  by_cases hA : (i, (⟨k, hk⟩ : Fin L)) ∈ A
  · have hB : (i, (⟨k + 1, hk'⟩ : Fin L)) ∉ A := fun hb => hk3 ⟨fun _ => hb, fun _ => hA⟩
    exact ⟨((i, ⟨k, hk⟩), (i, ⟨k + 1, hk'⟩)),
      mem_filter.2 ⟨mem_univ _, hA, hB, Or.inl ⟨rfl, Or.inl rfl⟩⟩, rfl, rfl⟩
  · have hB : (i, (⟨k + 1, hk'⟩ : Fin L)) ∈ A := by
      by_contra hb
      exact hk3 ⟨fun h => absurd h hA, fun h => absurd h hb⟩
    exact ⟨((i, ⟨k + 1, hk'⟩), (i, ⟨k, hk⟩)),
      mem_filter.2 ⟨mem_univ _, hB, hA, Or.inl ⟨rfl, Or.inr rfl⟩⟩, rfl, rfl⟩

/-- A column meeting `A` and not contained in `A` carries a vertical boundary pair. -/
theorem col_edge {L : ℕ} (A : Finset (Fin L × Fin L)) (j : Fin L)
    (h1 : ∃ i, (i, j) ∈ A) (h2 : ∃ i, (i, j) ∉ A) :
    ∃ q ∈ bdP L A, q.1.2 = j ∧ q.2.2 = j := by
  obtain ⟨j1, hj1⟩ := h1
  obtain ⟨j2, hj2⟩ := h2
  let p : ℕ → Prop := fun k => ∃ h : k < L, ((⟨k, h⟩ : Fin L), j) ∈ A
  have hp : ∀ (k : ℕ) (h : k < L), p k ↔ ((⟨k, h⟩ : Fin L), j) ∈ A :=
    fun k h => ⟨fun ⟨_, m⟩ => m, fun m => ⟨h, m⟩⟩
  have hne : ¬ (p j1.1 ↔ p j2.1) := by
    rw [hp j1.1 j1.2, hp j2.1 j2.2]
    simp [hj1, hj2]
  obtain ⟨k, hk', hk3⟩ : ∃ k, k + 1 < L ∧ ¬ (p k ↔ p (k + 1)) := by
    have := j1.2
    have := j2.2
    rcases le_total j1.1 j2.1 with hle | hle
    · obtain ⟨k, _, hk2, hk3⟩ := exists_change p hle hne
      exact ⟨k, by omega, hk3⟩
    · obtain ⟨k, _, hk2, hk3⟩ := exists_change p hle (fun h => hne h.symm)
      exact ⟨k, by omega, hk3⟩
  have hk : k < L := by omega
  rw [hp k hk, hp (k + 1) hk'] at hk3
  by_cases hA : ((⟨k, hk⟩ : Fin L), j) ∈ A
  · have hB : ((⟨k + 1, hk'⟩ : Fin L), j) ∉ A := fun hb => hk3 ⟨fun _ => hb, fun _ => hA⟩
    exact ⟨((⟨k, hk⟩, j), (⟨k + 1, hk'⟩, j)),
      mem_filter.2 ⟨mem_univ _, hA, hB, Or.inr ⟨rfl, Or.inl rfl⟩⟩, rfl, rfl⟩
  · have hB : ((⟨k + 1, hk'⟩ : Fin L), j) ∈ A := by
      by_contra hb
      exact hk3 ⟨fun h => absurd h hA, fun h => absurd h hb⟩
    exact ⟨((⟨k + 1, hk'⟩, j), (⟨k, hk⟩, j)),
      mem_filter.2 ⟨mem_univ _, hB, hA, Or.inr ⟨rfl, Or.inr rfl⟩⟩, rfl, rfl⟩

/-- The arithmetic core of the isoperimetric inequality. -/
theorem arith_core (L m rm rf rp cm cf cp H V D : ℕ) (hL : 1 ≤ L) (h1 : m ≤ rm * cm)
    (h2 : rm ≤ rp + rf) (h3 : cm ≤ cp + cf) (h4 : rp ≤ H) (h4' : cp ≤ V) (h5 : H + V ≤ D)
    (h6 : 1 ≤ rf → L ≤ cm ∧ cf * L ≤ m) (h7 : 1 ≤ cf → L ≤ rm ∧ rf * L ≤ m)
    (h8 : 2 * m ≤ L * L) : m ≤ 2 * D ^ 2 := by
  rcases Nat.eq_zero_or_pos rf with hrf | hrf
  · rcases Nat.eq_zero_or_pos cf with hcf | hcf
    · subst hrf; subst hcf
      have a1 : rm ≤ H := by omega
      have a2 : cm ≤ V := by omega
      have a3 : m ≤ H * V := h1.trans (Nat.mul_le_mul a1 a2)
      nlinarith [Nat.zero_le (H - V), sq_nonneg ((H : ℤ) - V)]
    · obtain ⟨hLr, hrf'⟩ := h7 hcf
      have a1 : 2 * rf ≤ L := by
        by_contra hc
        push Not at hc
        nlinarith
      have a2 : L ≤ 2 * H := by omega
      have a3 : 2 * m ≤ (2 * H) * (2 * H) := h8.trans (Nat.mul_le_mul a2 a2)
      have a4 : H ≤ D := by omega
      nlinarith [Nat.mul_le_mul a4 a4]
  · obtain ⟨hLc, hcf'⟩ := h6 hrf
    have a1 : 2 * cf ≤ L := by
      by_contra hc
      push Not at hc
      nlinarith
    have a2 : L ≤ 2 * V := by omega
    have a3 : 2 * m ≤ (2 * V) * (2 * V) := h8.trans (Nat.mul_le_mul a2 a2)
    have a4 : V ≤ D := by omega
    nlinarith [Nat.mul_le_mul a4 a4]

theorem iso_P {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin L × Fin L)) (hA : 2 * A.card ≤ L * L) :
    Real.sqrt ((A.card : ℝ) / 2) ≤ (bdP L A).card := by
  set rowsMeet : Finset (Fin L) := univ.filter fun i => ∃ j, (i, j) ∈ A with hrM
  set rowsFull : Finset (Fin L) := univ.filter fun i => ∀ j, (i, j) ∈ A with hrF
  set rowsPart : Finset (Fin L) := univ.filter fun i => (∃ j, (i, j) ∈ A) ∧ ∃ j, (i, j) ∉ A with hrP
  set colsMeet : Finset (Fin L) := univ.filter fun j => ∃ i, (i, j) ∈ A with hcM
  set colsFull : Finset (Fin L) := univ.filter fun j => ∀ i, (i, j) ∈ A with hcF
  set colsPart : Finset (Fin L) := univ.filter fun j => (∃ i, (i, j) ∈ A) ∧ ∃ i, (i, j) ∉ A with hcP
  set H := (bdP L A).filter (fun q => q.1.1 = q.2.1) with hH
  set V := (bdP L A).filter (fun q => q.1.2 = q.2.2) with hV
  have b1 : rowsPart.card ≤ H.card := by
    refine Finset.card_le_card_of_surjOn (fun q => q.1.1) fun i hi => ?_
    simp only [hrP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
    obtain ⟨q, hq, h1, h2⟩ := row_edge A i hi.1 hi.2
    exact ⟨q, by simp [hH, hq, h1, h2], h1⟩
  have b2 : colsPart.card ≤ V.card := by
    refine Finset.card_le_card_of_surjOn (fun q => q.1.2) fun j hj => ?_
    simp only [hcP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
    obtain ⟨q, hq, h1, h2⟩ := col_edge A j hj.1 hj.2
    exact ⟨q, by simp [hV, hq, h1, h2], h1⟩
  have b3 : H.card + V.card ≤ (bdP L A).card := by
    have hd : Disjoint H V := by
      rw [Finset.disjoint_left]
      intro q hqH hqV
      simp only [hH, hV, mem_filter, bdP, mem_univ, true_and] at hqH hqV
      have : q.1 = q.2 := Prod.ext hqH.2 hqV.2
      exact hqH.1.2.1 (this ▸ hqH.1.1)
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have b4 : rowsMeet.card ≤ rowsPart.card + rowsFull.card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro i hi
    simp only [hrM, mem_filter, mem_univ, true_and] at hi
    simp only [mem_union, hrP, hrF, mem_filter, mem_univ, true_and]
    by_cases h : ∀ j, (i, j) ∈ A
    · exact Or.inr h
    · push Not at h
      exact Or.inl ⟨hi, h⟩
  have b5 : colsMeet.card ≤ colsPart.card + colsFull.card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro j hj
    simp only [hcM, mem_filter, mem_univ, true_and] at hj
    simp only [mem_union, hcP, hcF, mem_filter, mem_univ, true_and]
    by_cases h : ∀ i, (i, j) ∈ A
    · exact Or.inr h
    · push Not at h
      exact Or.inl ⟨hj, h⟩
  have b6 : A.card ≤ rowsMeet.card * colsMeet.card := by
    rw [← card_product]
    refine card_le_card fun x hx => ?_
    simp only [mem_product, hrM, hcM, mem_filter, mem_univ, true_and]
    exact ⟨⟨x.2, by simpa using hx⟩, ⟨x.1, by simpa using hx⟩⟩
  have b7 : 1 ≤ rowsFull.card → L ≤ colsMeet.card ∧ colsFull.card * L ≤ A.card := by
    intro h
    obtain ⟨i0, hi0⟩ := card_pos.1 h
    simp only [hrF, mem_filter, mem_univ, true_and] at hi0
    have hc : colsMeet = univ := by
      ext j
      simp only [hcM, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨i0, hi0 j⟩
    refine ⟨by rw [hc]; simp, ?_⟩
    have : (univ : Finset (Fin L)) ×ˢ colsFull ⊆ A := by
      intro x hx
      simp only [mem_product, hcF, mem_filter, mem_univ, true_and] at hx
      simpa using hx x.1
    have := card_le_card this
    simpa [card_product, mul_comm] using this
  have b8 : 1 ≤ colsFull.card → L ≤ rowsMeet.card ∧ rowsFull.card * L ≤ A.card := by
    intro h
    obtain ⟨j0, hj0⟩ := card_pos.1 h
    simp only [hcF, mem_filter, mem_univ, true_and] at hj0
    have hc : rowsMeet = univ := by
      ext i
      simp only [hrM, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨j0, hj0 i⟩
    refine ⟨by rw [hc]; simp, ?_⟩
    have : rowsFull ×ˢ (univ : Finset (Fin L)) ⊆ A := by
      intro x hx
      simp only [mem_product, hrF, mem_filter, mem_univ, true_and, and_true] at hx
      simpa using hx x.2
    have := card_le_card this
    simpa [card_product] using this
  have key := arith_core L A.card rowsMeet.card rowsFull.card rowsPart.card colsMeet.card colsFull.card
    colsPart.card H.card V.card (bdP L A).card hL b6 b4 b5 b1 b2 b3 b7 b8 hA
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : (A.card : ℝ) ≤ 2 * ((bdP L A).card : ℝ) ^ 2 := by exact_mod_cast key
  linarith

/-- The grid adjacency of `GridStatement.lean` is `adjP` on `(row, column)` coordinates. -/
theorem gridAdj_iff {L : ℕ} (x y : Fin (L * L)) :
    gridAdj L x y ↔ adjP L (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) := by
  simp [gridAdj, adjP, finProdFinEquiv, Fin.divNat, Fin.modNat, Fin.ext_iff]

theorem card_bdG {L : ℕ} (A : Finset (Fin (L * L))) :
    (bdG L A).card = (bdP L (A.map (finProdFinEquiv (m := L) (n := L)).symm.toEmbedding)).card := by
  refine card_nbij' (fun p => (finProdFinEquiv.symm p.1, finProdFinEquiv.symm p.2))
    (fun p => (finProdFinEquiv p.1, finProdFinEquiv p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [bdG, bdP, mem_filter, mem_univ, true_and, mem_coe, mem_map_equiv, Equiv.symm_symm,
      Equiv.apply_symm_apply, ← gridAdj_iff] at hp ⊢
    simpa using hp
  · intro p hp
    simp only [bdG, bdP, mem_filter, mem_univ, true_and, mem_coe, mem_map_equiv, Equiv.symm_symm,
      gridAdj_iff, Equiv.symm_apply_apply] at hp ⊢
    simpa using hp
  · intro p _; exact Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
  · intro p _; exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)

theorem iso_G {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin (L * L))) (hA : 2 * A.card ≤ L * L) :
    Real.sqrt ((A.card : ℝ) / 2) ≤ (bdG L A).card := by
  rw [card_bdG]
  have := iso_P hL (A.map (finProdFinEquiv (m := L) (n := L)).symm.toEmbedding)
    (by simpa using hA)
  simpa using this

theorem card_bdG_compl {L : ℕ} (A : Finset (Fin (L * L))) : (bdG L Aᶜ).card = (bdG L A).card := by
  refine card_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [bdG, mem_filter, mem_univ, true_and, mem_coe, mem_compl] at hp ⊢
    exact ⟨not_not.1 hp.2.1, hp.1, gridAdj_symm hp.2.2⟩
  · intro p hp
    simp only [bdG, mem_filter, mem_univ, true_and, mem_coe, mem_compl] at hp ⊢
    exact ⟨hp.2.1, not_not.2 hp.1, gridAdj_symm hp.2.2⟩
  · intro p _; simp
  · intro p _; simp

/-- Edge isoperimetry of the grid: `√(min(|A|, n − |A|)/2) ≤ |∂A|`. -/
theorem iso_grid {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin (L * L))) :
    Real.sqrt (((min A.card (L * L - A.card) : ℕ) : ℝ) / 2) ≤ (bdG L A).card := by
  by_cases h : 2 * A.card ≤ L * L
  · rw [min_eq_left (by omega)]
    exact iso_G hL A h
  · rw [min_eq_right (by omega)]
    have hc : (Aᶜ).card = L * L - A.card := by simp [card_compl]
    have := iso_G hL Aᶜ (by omega)
    rw [hc, card_bdG_compl] at this
    exact this

end StrongDesign.Grid
