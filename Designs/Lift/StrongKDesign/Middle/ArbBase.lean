import StrongKDesign.Middle.SectorInduction
import StrongKDesign.MiddleArbConst
import StrongKDesign.Brickwork.Middle.Snake
import StrongKDesign.Tools.BellDefect.EdgeSet

/-!
# Shared definitions for the middle theorem on arbitrary `g`-sweeps

Brief `Notes/plans/ARB_BRIEF.md`, Step 0. For a window `B` (an `IsGSweep g` list) the brickwork snake is replaced by
a virtual Hamiltonian order `v : Fin n ≃ Fin n` of the sites, whose consecutive pairs are joined by short paths of
gates of `B` (`VPath`). Tiles, blocks and the coherence region are taken along `v`.

## Main definitions

* `vEdge v j`: the virtual pair `(v j, v (j + 1))`; `pathSitesV v a b`: the sites at positions `[a, b)` of `v`;
  `blockSitesV v ℓ i`: tiles `i` and `i + 1` of `v`; `vInterval v a b`: positions `[a, a + b)` as a block;
* `VPath B`: a virtual order of the window `B` with paths of 2–4 sites and congestion at most 2;
* `SweepSeq n g`: a sequence of `g`-sweeps with extra gates, and `SweepSeq.list`.

The per-window bounds `WinBound`, `WinBlk`, `WinCoh` and the coherence bound `CohLeR` are in
`StrongKDesign/Criteria/Definitions.lean`.

## Main results

* `mem_pathSitesV_iff`, `card_pathSitesV`, `pathSitesV_zero_full`, `card_blockSitesV`, `SweepSeq.list_succ`;
* `pathSitesV_union_pathSitesV`, `disjoint_pathSitesV_pathSitesV`: unions and disjointness of intervals.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Virtual orders -/

section Virtual

/-- The virtual pair at position `j` of the order `v`. -/
def vEdge (v : Fin n ≃ Fin n) (j : ℕ) (hj : j + 1 < n) : Edge n :=
  ⟨(v ⟨j, by omega⟩, v ⟨j + 1, hj⟩), fun h => by
    have := congrArg Fin.val (v.injective h)
    simp at this⟩

/-- The sites at the positions `[a, b)` of `v` (positions `≥ n` dropped). -/
def pathSitesV (v : Fin n ≃ Fin n) (a b : ℕ) : Finset (Fin n) :=
  ((Finset.Ico a (min b n)).attachFin fun m hm => by
    rw [Finset.mem_Ico] at hm
    omega).map v.toEmbedding

/-- Block `i`: tiles `i` and `i + 1` of the positions of `v`. -/
def blockSitesV (v : Fin n ≃ Fin n) (ℓ i : ℕ) : Finset (Fin n) :=
  pathSitesV v (tileStart n ℓ i) (tileStart n ℓ (i + 2))

/-- The positions `[a, a + b)` of `v` as a block. -/
def vInterval (v : Fin n ≃ Fin n) (a b : ℕ) (h : a + b ≤ n) : Fin b ↪ Fin n :=
  ⟨fun j => v ⟨a + j, by omega⟩, fun j j' hjj => by
    have := congrArg Fin.val (v.injective hjj)
    exact Fin.ext (by simpa using this)⟩

/-- A virtual path of the window `B`: an order `v` of the sites, for each consecutive pair a path of at most
4 sites containing both, whose edges are gates of `B`, each gate used at most 2 times. -/
structure VPath (B : List (Edge n)) where
  v : Fin n ≃ Fin n
  len : Fin (n - 1) → ℕ
  two_le_len : ∀ j, 2 ≤ len j
  len_le_four : ∀ j, len j ≤ 4
  seg : (j : Fin (n - 1)) → Fin (len j) ↪ Fin n
  ends_mem : ∀ j : Fin (n - 1),
    (vEdge v j (by have := j.2; omega)).1.1 ∈ Set.range (seg j) ∧
      (vEdge v j (by have := j.2; omega)).1.2 ∈ Set.range (seg j)
  gate : (j : Fin (n - 1)) → Fin (len j - 1) → Fin B.length
  gate_sym : ∀ j i, edgeSym (B.get (gate j i)) = edgeSym (blockEdge (seg j) i)
  cong : ∀ m : Fin B.length,
    (Finset.univ.filter fun x : (Σ j : Fin (n - 1), Fin (len j - 1)) => gate x.1 x.2 = m).card ≤ 2

theorem mem_pathSitesV_iff (v : Fin n ≃ Fin n) {a b : ℕ} (s : Fin n) :
    s ∈ pathSitesV v a b ↔ a ≤ (v.symm s).1 ∧ (v.symm s).1 < b := by
  rw [pathSitesV, Finset.mem_map_equiv, Finset.mem_attachFin, Finset.mem_Ico]
  have := (v.symm s).2
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, lt_min h2 this⟩

theorem card_pathSitesV (v : Fin n ≃ Fin n) {a b : ℕ} (hb : b ≤ n) : (pathSitesV v a b).card = b - a := by
  rw [pathSitesV, Finset.card_map, Finset.card_attachFin, Nat.card_Ico, min_eq_left hb]

theorem pathSitesV_zero_full (v : Fin n ≃ Fin n) : pathSitesV v 0 n = Finset.univ := by
  ext s
  simp only [Finset.mem_univ, iff_true, mem_pathSitesV_iff]
  exact ⟨Nat.zero_le _, (v.symm s).2⟩

/-- A block of `v` has between `2ℓ` and `3ℓ` sites. -/
theorem card_blockSitesV (v : Fin n ≃ Fin n) {ℓ i : ℕ} (hℓ : 1 ≤ ℓ) (hi : i + 1 < n / ℓ) :
    2 * ℓ ≤ (blockSitesV v ℓ i).card ∧ (blockSitesV v ℓ i).card < 3 * ℓ := by
  rw [blockSitesV, card_pathSitesV v (tileStart_le _)]
  have := block_size (n := n) hℓ hi
  omega

end Virtual

/-! ## Sweep sequences and per-window hypotheses -/

section Windows

/-- A sequence of `g`-sweeps with arbitrary extra gates after each. -/
structure SweepSeq (n g : ℕ) where
  win : ℕ → List (Edge n)
  gap : ℕ → List (Edge n)
  isGSweep : ∀ s, IsGSweep g (win s)

/-- The first `s` windows with their trailing extra gates. -/
def SweepSeq.list {g : ℕ} (S : SweepSeq n g) : ℕ → List (Edge n)
  | 0 => []
  | s + 1 => S.list s ++ (S.win s ++ S.gap s)

theorem SweepSeq.list_succ {g : ℕ} (S : SweepSeq n g) (s : ℕ) :
    S.list (s + 1) = S.list s ++ (S.win s ++ S.gap s) := rfl

end Windows

/-! ## Unions of intervals of positions -/

section PathSitesV

theorem pathSitesV_union_pathSitesV (v : Fin n ≃ Fin n) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    pathSitesV v a b ∪ pathSitesV v b c = pathSitesV v a c := by
  ext s
  simp only [Finset.mem_union, mem_pathSitesV_iff]
  omega

theorem disjoint_pathSitesV_pathSitesV (v : Fin n ≃ Fin n) {a b c d : ℕ} (h : b ≤ c) :
    Disjoint (pathSitesV v a b) (pathSitesV v c d) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  rw [mem_pathSitesV_iff] at h1 h2
  omega

end PathSitesV

end StrongKDesign
