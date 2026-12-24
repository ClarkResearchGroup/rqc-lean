import StrongKDesign.Middle.SectorInduction
import StrongKDesign.MiddleArbConst

/-!
# Shared definitions for the middle theorem on arbitrary `g`-sweeps

Brief `Notes/plans/ARB_BRIEF.md`, Step 0. For a window `B` (an `IsGSweep g` list) the brickwork snake is replaced by
a virtual Hamiltonian order `v : Fin n ≃ Fin n` of the sites, whose consecutive pairs are joined by short paths of
gates of `B` (`VPath`). Tiles, blocks and the coherence region are taken along `v`.

## Main definitions

* `vEdge v j`: the virtual pair `(v j, v (j + 1))`; `pathSitesV v a b`: the sites at positions `[a, b)` of `v`;
  `blockSitesV v ℓ i`: tiles `i` and `i + 1` of `v`; `vInterval v a b`: positions `[a, a + b)` as a block;
* `VPath B`: a virtual order of the window `B` with paths of 2–4 sites and congestion at most 2;
* `SweepSeq n g`: a sequence of `g`-sweeps with extra gates, and `SweepSeq.list`;
* `CohLeR`: Lemma 6.2 hypothesis form with the region as a parameter;
* `WinBound`, `WinBlk`, `WinCoh`: per-window bounds.

## Main results

* `mem_pathSitesV_iff`, `card_pathSitesV`, `pathSitesV_zero_full`, `card_blockSitesV`, `SweepSeq.list_succ`;
* `vnEntropy_le_chanList`, `Drel_haarCE_eq_vnEntropy_sub`, `Drel_haarCE_chanList_le` (gate twirls only decrease
  `D(ρ‖Eρ)`), `Drel_haarCE_le_index_n` (Eisert (4.8) on `n` sites);
* `SecLe.append`, `QSecLe.append`.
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

/-- Lemma 6.2 hypothesis form with the region `B` as a parameter: after the gate list `l`, the coherence of the
region-twirled state between the paired sector and its complement is at most `t`. -/
def CohLeR (n q r r' : ℕ) (B : Finset (Fin n)) (l : List (Edge n)) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → ρ.PosDef →
      Rqc.Drel (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α l ρ))
        (Rqc.pinch (pairProj r r' α)
          (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α l ρ))) ≤ t

/-- Per-window bound: after every `g`-sweep `B`, `D(ρ'‖Eρ') ≤ c (S(ρ') − S(ρ)) + β`, `ρ' = chanList B ρ`. -/
def WinBound (n q g p p' : ℕ) (c β : ℝ) : Prop :=
  ∀ B : List (Edge n), IsGSweep g B →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel (chanList p p' α B ρ) (haarCE p p' α (chanList p p' α B ρ)) ≤
        c * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) + β

/-- Per-window bound for the blocks of some virtual order `v` of `B`. -/
def WinBlk (n q g p p' ℓ : ℕ) (c : ℝ) : Prop :=
  ∀ B : List (Edge n), IsGSweep g B → ∃ v : Fin n ≃ Fin n,
    ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 →
      ∑ i : Fin (n / ℓ - 1), Rqc.Drel (chanList p p' α B ρ)
          (regionCE p p' α (blockSitesV v ℓ i) (chanList p p' α B ρ)) ≤
        c * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ)

/-- Per-window bound for the first `b` sites of some virtual order `v` of `B`. -/
def WinCoh (n q g p p' b : ℕ) (c : ℝ) : Prop :=
  ∀ B : List (Edge n), IsGSweep g B → ∃ v : Fin n ≃ Fin n,
    ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel (chanList p p' α B ρ) (regionCE p p' α (pathSitesV v 0 b) (chanList p p' α B ρ)) ≤
        c * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ)

end Windows

/-! ## Monotonicity under gate twirls -/

section Mono

variable {q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- Gate twirls do not decrease the von Neumann entropy. -/
theorem vnEntropy_le_chanList (l : List (Edge n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) : Rqc.vnEntropy ρ ≤ Rqc.vnEntropy (chanList p p' α l ρ) := by
  induction l generalizing ρ with
  | nil => exact le_rfl
  | cons e l ih =>
    have hE := isCondExp_gateCE (q := q) p p' α e
    rw [chanList_cons]
    refine (Rqc.vnEntropy_le_map _ hE.posSemidef hE.map_one hE.trace hρ htr).trans (ih (hE.posSemidef _ hρ) ?_)
    rw [hE.trace]
    exact htr

theorem Drel_haarCE_eq_vnEntropy_sub {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) = Rqc.vnEntropy (haarCE p p' α ρ) - Rqc.vnEntropy ρ :=
  (isCondExp_haarCE p p' α).Drel_eq_vnEntropy_sub' hρ htr

/-- `D(Φρ‖E Φρ) ≤ D(ρ‖Eρ)` for every composition `Φ` of gate twirls. -/
theorem Drel_haarCE_chanList_le (l : List (Edge n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α (chanList p p' α l ρ)) ≤ Rqc.Drel ρ (haarCE p p' α ρ) := by
  have hΦ := posSemidef_chanList p p' α l hρ
  have hΦt : (chanList p p' α l ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  rw [Drel_haarCE_eq_vnEntropy_sub p p' α hΦ hΦt, Drel_haarCE_eq_vnEntropy_sub p p' α hρ htr,
    haarCE_chanList]
  linarith [vnEntropy_le_chanList p p' α l hρ htr]

/-- **Index bound (Eisert (4.8))** on `n` sites: `D(ρ‖E ρ) ≤ 2 n (p + p') log q`. -/
theorem Drel_haarCE_le_index_n (hq : 1 ≤ q) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ 2 * ((n * (p + p') : ℕ) : ℝ) * Real.log q := by
  have hB : ∀ k : Fin n, k ∈ (Finset.univ : Finset (Fin n)) ↔
      ∃ j, vInterval (Equiv.refl (Fin n)) 0 n (by omega) j = k := fun k =>
    ⟨fun _ => ⟨⟨k.1, k.2⟩, Fin.ext (by simp [vInterval])⟩, fun _ => Finset.mem_univ k⟩
  rw [haarCE_eq_regionCE_univ, regionCE_eq_blockTwirl _ hB p p' α]
  exact Drel_blockTwirl_le_index _ p p' α hq hρ htr

end Mono

section SecAppend

theorem SecLe.append {q p p' : ℕ} {l : List (Edge n)} {t : ℝ} (h : SecLe n q p p' l t) (l' : List (Edge n)) :
    SecLe n q p p' (l ++ l') t := fun α _ _ ρ hρ hpd => by
  rw [chanList_append]
  refine (Drel_haarCE_chanList_le p p' α l' (posSemidef_chanList p p' α l hρ.1) ?_).trans (h α ρ hρ hpd)
  rw [trace_chanList]
  exact hρ.2

theorem QSecLe.append {q r r' : ℕ} {l : List (Edge n)} {t : ℝ} (h : QSecLe n q r r' l t) (l' : List (Edge n)) :
    QSecLe n q r r' (l ++ l') t := fun α _ _ ρ hρ hQ => by
  rw [chanList_append]
  refine (Drel_haarCE_chanList_le (r + 1) (r' + 1) α l' (posSemidef_chanList _ _ α l hρ.1) ?_).trans
    (h α ρ hρ hQ)
  rw [trace_chanList]
  exact hρ.2

end SecAppend

end StrongKDesign
