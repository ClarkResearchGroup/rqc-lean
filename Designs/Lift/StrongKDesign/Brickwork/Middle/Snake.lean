import StrongKDesign.Brickwork.Rows.Brick

/-!
# The snake Hamiltonian path on the `D`-dimensional box, tiles and blocks

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P3; EIS (`Notes/strong_designs_lattice_rewrite.pdf`) §4.3
and (4.18), (4.22). Sites are `Fin (L ^ D)` with base-`L` digits, as in `StrongDesign/GridDStatement.lean`.

## The snake

On digit vectors `p : Fin D → Fin L` (digit `0` lowest), `snakeDig` reads the position `p` along the path and
returns the site: the lowest coordinate runs along a row, forwards if the position `v` of the row along the snake of
the remaining `D − 1` coordinates is even and backwards if `v` is odd; the remaining coordinates follow the snake in
dimension `D − 1`:
`snakeDig (p₀, t) = (if v even then p₀ else L − 1 − p₀, snakeDig t)`, with `v = ∑ᵢ tᵢ Lⁱ`.
So consecutive positions give grid-adjacent sites (`adjF_snakeDig`): either the row coordinate moves by one, or
(at the end of a row) the row coordinate stays at `0` or `L − 1` and the remaining coordinates move to the next
site of the lower-dimensional snake. `snakeDig` is injective, hence a bijection.

## Main results

* `snake L D : Fin (L ^ D) ≃ Fin (L ^ D)`: position along the path ↦ site. It is a Hamiltonian path of the grid:
  a bijection (`Equiv`), and `gridDAdj_snake`: the sites at positions `j` and `j + 1` are grid-adjacent.
* `snakeEdge`, and `snakeEdge_mem_period`: every brickwork sweep (a period of `2D` layers in a periodic layer order,
  `StrongDesign.GridDBrick.period`) fires every snake edge; `period_infix_brickwork`: the `s` sweeps of brickwork of
  depth `2Ds` are consecutive sublists of it; `snakeEdge_mem_brickwork_sweep` combines both.
* `period_isGSweep_snake`: every sweep is a `(4D − 2)`-sweep (overlap `g = 4D − 2`: each gate shares a site with at
  most `4D − 2` earlier and at most `4D − 2` later gates of the sweep; this is `period_isGSweep` of
  `StrongKDesign/Rows/Brick.lean`) and fires each snake edge.
* Tiles and blocks of path positions (EIS (4.22)), for `1 ≤ ℓ` and `2ℓ ≤ n`: `m = n / ℓ ≥ 2` tiles
  `[tileStart i, tileStart (i + 1))`, `i < m`, the first `m − 1` of size `ℓ` and the last of size in `[ℓ, 2ℓ)`
  (`tile_size`); they partition `[0, n)` (`tileIdx_spec`, `tile_unique`). Block `i < m − 1` is
  `[tileStart i, tileStart (i + 2))` (tiles `i` and `i + 1`), of size in `[2ℓ, 3ℓ)` (`block_size`). Every path edge
  `(j, j + 1)` with `j + 1 < n` lies in some block (`exists_block_of_edge`) and in at most two blocks
  (`card_blocks_of_edge_le`).
* `pathSites L D a b`: the sites at positions `[a, b)`, of cardinality `b − a` (`card_pathSites`), and the block
  site sets `blockSites`, of cardinality in `[2ℓ, 3ℓ)` (`card_blockSites`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick StrongDesign.GridD

/-! ## Digit vectors -/

/-- The value `∑ᵢ pᵢ Lⁱ` of a base-`L` digit vector (digit `0` lowest). -/
def digVal (L D : ℕ) (p : Fin D → Fin L) : ℕ := ∑ i, (p i : ℕ) * L ^ (i : ℕ)

theorem digVal_eq {L D : ℕ} (p : Fin D → Fin L) : digVal L D p = (finFunctionFinEquiv p : ℕ) :=
  (finFunctionFinEquiv_apply p).symm

theorem digVal_symm {L D : ℕ} (x : Fin (L ^ D)) : digVal L D (finFunctionFinEquiv.symm x) = x.1 := by
  rw [digVal_eq, Equiv.apply_symm_apply]

theorem digVal_injective {L D : ℕ} : Function.Injective (digVal L D) := fun p p' h => by
  rw [digVal_eq, digVal_eq] at h
  exact finFunctionFinEquiv.injective (Fin.ext h)

theorem digVal_succ {L D : ℕ} (p : Fin (D + 1) → Fin L) :
    digVal L (D + 1) p = (p 0 : ℕ) + L * digVal L D (Fin.tail p) := by
  simp only [digVal, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum, Fin.tail]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Adding one to `a + L v` (`a < L`): either no carry, or `a = L − 1` and a carry into `v`. -/
theorem carry_cases {L a a' v v' : ℕ} (ha : a < L) (ha' : a' < L) (h : a + L * v + 1 = a' + L * v') :
    (a' = a + 1 ∧ v' = v) ∨ (a + 1 = L ∧ a' = 0 ∧ v' = v + 1) := by
  rcases lt_trichotomy v v' with hv | rfl | hv
  · rcases Nat.lt_or_ge v' (v + 2) with hv2 | hv2
    · have hv' : v' = v + 1 := by omega
      subst hv'
      rw [mul_add, mul_one] at h
      omega
    · have h2 : L * (v + 2) ≤ L * v' := Nat.mul_le_mul_left L hv2
      rw [mul_add] at h2
      omega
  · omega
  · have h2 : L * (v' + 1) ≤ L * v := Nat.mul_le_mul_left L hv
    rw [mul_add, mul_one] at h2
    omega

/-! ## The snake on digit vectors -/

/-- The snake on digit vectors: position ↦ site. The row coordinate `0` runs forwards on even rows and backwards on
odd rows, where the row index is the position of the remaining coordinates along the snake in dimension `D − 1`. -/
def snakeDig (L : ℕ) : (D : ℕ) → (Fin D → Fin L) → Fin D → Fin L
  | 0, p => p
  | D + 1, p => Fin.cons (if Even (digVal L D (Fin.tail p)) then p 0 else Fin.rev (p 0))
      (snakeDig L D (Fin.tail p))

theorem snakeDig_succ {L D : ℕ} (p : Fin (D + 1) → Fin L) :
    snakeDig L (D + 1) p = Fin.cons (if Even (digVal L D (Fin.tail p)) then p 0 else Fin.rev (p 0))
      (snakeDig L D (Fin.tail p)) := rfl

theorem adjF_cons_same {L D : ℕ} {a a' : Fin L} (t : Fin D → Fin L) (h : a.1 + 1 = a'.1 ∨ a'.1 + 1 = a.1) :
    adjF (Fin.cons a t : Fin (D + 1) → Fin L) (Fin.cons a' t) := by
  refine ⟨0, fun j hj => ?_, by simpa using h⟩
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
  simp

theorem adjF_cons_tail {L D : ℕ} (a : Fin L) {t t' : Fin D → Fin L} (h : adjF t t') :
    adjF (Fin.cons a t : Fin (D + 1) → Fin L) (Fin.cons a t') := by
  obtain ⟨i, hi, hs⟩ := h
  refine ⟨i.succ, fun j hj => ?_, by simpa using hs⟩
  cases j using Fin.cases with
  | zero => simp
  | succ j' =>
    simp only [Fin.cons_succ]
    exact hi j' fun h' => hj (by rw [h'])

/-- Consecutive positions give grid-adjacent sites. -/
theorem adjF_snakeDig {L : ℕ} : ∀ (D : ℕ) (p p' : Fin D → Fin L), digVal L D p' = digVal L D p + 1 →
    adjF (snakeDig L D p) (snakeDig L D p')
  | 0, p, p', h => by simp [digVal] at h
  | D + 1, p, p', h => by
    rw [digVal_succ, digVal_succ] at h
    rw [snakeDig_succ, snakeDig_succ]
    rcases carry_cases (p 0).2 (p' 0).2 h.symm with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [digVal_injective h2]
      apply adjF_cons_same
      have := (p' 0).2
      split_ifs
      · left; exact h1.symm
      · right; simp only [Fin.val_rev]; omega
    · have hc : (if Even (digVal L D (Fin.tail p)) then p 0 else Fin.rev (p 0)) =
          (if Even (digVal L D (Fin.tail p')) then p' 0 else Fin.rev (p' 0)) := by
        rw [h3]
        by_cases he : Even (digVal L D (Fin.tail p))
        · have he' : ¬Even (digVal L D (Fin.tail p) + 1) := fun h' => Nat.even_add_one.1 h' he
          simp only [he, he', ↓reduceIte]
          apply Fin.ext
          simp only [Fin.val_rev]
          omega
        · have he' : Even (digVal L D (Fin.tail p) + 1) := Nat.even_add_one.2 he
          simp only [he, he', ↓reduceIte]
          apply Fin.ext
          simp only [Fin.val_rev]
          omega
      rw [hc]
      exact adjF_cons_tail _ (adjF_snakeDig D _ _ h3)

theorem snakeDig_injective {L : ℕ} : ∀ D : ℕ, Function.Injective (snakeDig L D)
  | 0 => fun _ _ h => h
  | D + 1 => fun p p' h => by
    rw [snakeDig_succ, snakeDig_succ] at h
    have ht : Fin.tail p = Fin.tail p' := snakeDig_injective D (funext fun j => by
      simpa using congrFun h j.succ)
    have h0 := congrFun h 0
    simp only [Fin.cons_zero, ht] at h0
    have hp0 : p 0 = p' 0 := by
      split_ifs at h0
      · exact h0
      · exact Fin.rev_injective h0
    rw [← Fin.cons_self_tail p, ← Fin.cons_self_tail p', hp0, ht]

/-- The snake on digit vectors, as a bijection. -/
def snakeDigEquiv (L D : ℕ) : (Fin D → Fin L) ≃ (Fin D → Fin L) :=
  Equiv.ofBijective (snakeDig L D) (Finite.injective_iff_bijective.1 (snakeDig_injective D))

/-! ## The snake on the box -/

/-- The snake Hamiltonian path of the box `{0, …, L − 1}^D`: position along the path ↦ site. -/
def snake (L D : ℕ) : Fin (L ^ D) ≃ Fin (L ^ D) :=
  finFunctionFinEquiv.symm.trans ((snakeDigEquiv L D).trans finFunctionFinEquiv)

theorem snake_apply (L D : ℕ) (j : Fin (L ^ D)) :
    snake L D j = finFunctionFinEquiv (snakeDig L D (finFunctionFinEquiv.symm j)) := rfl

/-- The snake is a Hamiltonian path: the sites at consecutive positions are grid-adjacent (and `snake` is a
bijection). -/
theorem gridDAdj_snake {L D j : ℕ} (hj : j + 1 < L ^ D) :
    gridDAdj L D (snake L D ⟨j, by omega⟩) (snake L D ⟨j + 1, hj⟩) := by
  rw [gridDAdj_iff, snake_apply, snake_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply adjF_snakeDig
  simp [digVal_symm]

/-- The snake edge at position `j`: the gate on the sites at positions `j` and `j + 1`. -/
def snakeEdge (L D j : ℕ) (hj : j + 1 < L ^ D) : Edge (L ^ D) :=
  ⟨(snake L D ⟨j, by omega⟩, snake L D ⟨j + 1, hj⟩), fun h => by
    have := congrArg Fin.val ((snake L D).injective h)
    simp at this⟩

theorem gridDAdj_snakeEdge {L D j : ℕ} (hj : j + 1 < L ^ D) :
    gridDAdj L D (snakeEdge L D j hj).1.1 (snakeEdge L D j hj).1.2 :=
  gridDAdj_snake hj

/-! ## Brickwork sweeps fire every snake edge -/

/-- Every brickwork sweep fires every snake edge. -/
theorem snakeEdge_mem_period {L D : ℕ} {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (k : ℕ) {j : ℕ}
    (hj : j + 1 < L ^ D) : ∃ e ∈ period L D σ k, edgeSym e = edgeSym (snakeEdge L D j hj) :=
  (isGridDWindow_period hσ k).2 _ _ (gridDAdj_snake hj)

/-- The sweeps of brickwork: for `k < s`, the sweep `k` is a consecutive sublist of brickwork of depth `2Ds`. -/
theorem period_infix_brickwork {L D : ℕ} (σ : ℕ → Fin D × Fin 2) {k s : ℕ} (hk : k < s) :
    period L D σ k <:+: brickwork L D (2 * D * s) σ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have e : 2 * D * (k + m + 1) = 2 * D * k + (2 * D + 2 * D * m) := by ring
  rw [brickwork, List.range_eq_range', e, ← List.range'_append, ← List.range'_append, List.flatMap_append,
    List.flatMap_append]
  have hp : period L D σ k =
      (List.range' (0 + 1 * (2 * D * k)) (2 * D)).flatMap fun t => brickLayer L D (σ t).1 (σ t).2 := by
    rw [period, zero_add, one_mul]
  rw [hp]
  exact List.infix_append' _ _ _

/-- In brickwork of depth `2Ds`, each of the `s` sweeps fires every snake edge. -/
theorem snakeEdge_mem_brickwork_sweep {L D : ℕ} {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {k s : ℕ}
    (hk : k < s) {j : ℕ} (hj : j + 1 < L ^ D) :
    period L D σ k <:+: brickwork L D (2 * D * s) σ ∧
      ∃ e ∈ period L D σ k, edgeSym e = edgeSym (snakeEdge L D j hj) :=
  ⟨period_infix_brickwork σ hk, snakeEdge_mem_period hσ k hj⟩

/-- Every brickwork sweep is a `(4D − 2)`-sweep (overlap `g = 4D − 2`, `period_isGSweep`) and fires every snake
edge. -/
theorem period_isGSweep_snake {L D : ℕ} (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (k : ℕ) :
    IsGSweep (4 * D - 2) (period L D σ k) ∧
      ∀ j (hj : j + 1 < L ^ D), ∃ e ∈ period L D σ k, edgeSym e = edgeSym (snakeEdge L D j hj) :=
  ⟨period_isGSweep hL hσ k, fun _ hj => snakeEdge_mem_period hσ k hj⟩

/-! ## Tiles and blocks of path positions -/

/-- The start of tile `i` of the positions `[0, n)` cut into `m = n / ℓ` tiles: `i ℓ` for `i < m`, and `n` for
`i ≥ m`. The tiles `0, …, m − 2` have size `ℓ` and the last tile `m − 1` takes the remainder. -/
def tileStart (n ℓ i : ℕ) : ℕ := if i < n / ℓ then i * ℓ else n

/-- The tile of position `j`: `min (j / ℓ) (m − 1)`. -/
def tileIdx (n ℓ j : ℕ) : ℕ := min (j / ℓ) (n / ℓ - 1)

section Tiles

variable {n ℓ : ℕ}

theorem two_le_numTiles (hℓ : 1 ≤ ℓ) (hn : 2 * ℓ ≤ n) : 2 ≤ n / ℓ :=
  (Nat.le_div_iff_mul_le hℓ).2 (by omega)

theorem numTiles_mul_le : n / ℓ * ℓ ≤ n := Nat.div_mul_le_self n ℓ

theorem lt_numTiles_mul_add (hℓ : 1 ≤ ℓ) : n < n / ℓ * ℓ + ℓ := Nat.lt_div_mul_add hℓ

theorem tileStart_of_lt {i : ℕ} (hi : i < n / ℓ) : tileStart n ℓ i = i * ℓ := by
  simp only [tileStart, hi, ↓reduceIte]

theorem tileStart_of_ge {i : ℕ} (hi : n / ℓ ≤ i) : tileStart n ℓ i = n := by
  simp only [tileStart, show ¬i < n / ℓ by omega, ↓reduceIte]

theorem tileStart_zero (hℓ : 1 ≤ ℓ) (hn : 2 * ℓ ≤ n) : tileStart n ℓ 0 = 0 := by
  rw [tileStart_of_lt (by have := two_le_numTiles hℓ hn; omega), zero_mul]

theorem tileStart_le (i : ℕ) : tileStart n ℓ i ≤ n := by
  unfold tileStart
  split_ifs with hi
  · exact (Nat.mul_le_mul_right ℓ hi.le).trans numTiles_mul_le
  · exact le_rfl

theorem tileStart_mono {i i' : ℕ} (h : i ≤ i') : tileStart n ℓ i ≤ tileStart n ℓ i' := by
  by_cases hi' : i' < n / ℓ
  · rw [tileStart_of_lt (lt_of_le_of_lt h hi'), tileStart_of_lt hi']
    exact Nat.mul_le_mul_right ℓ h
  · rw [tileStart_of_ge (i := i') (by omega)]
    exact tileStart_le i

/-- Tile `i < m` has size in `[ℓ, 2ℓ)` (size `ℓ` except the last tile). -/
theorem tile_size (hℓ : 1 ≤ ℓ) {i : ℕ} (hi : i < n / ℓ) :
    tileStart n ℓ i + ℓ ≤ tileStart n ℓ (i + 1) ∧ tileStart n ℓ (i + 1) < tileStart n ℓ i + 2 * ℓ := by
  have h1 := numTiles_mul_le (n := n) (ℓ := ℓ)
  have h2 := lt_numTiles_mul_add (n := n) hℓ
  have h3 : (i + 1) * ℓ = i * ℓ + ℓ := by ring
  rw [tileStart_of_lt hi]
  by_cases hi1 : i + 1 < n / ℓ
  · rw [tileStart_of_lt hi1]
    omega
  · rw [tileStart_of_ge (by omega)]
    have h4 : n / ℓ = i + 1 := by omega
    rw [h4] at h1 h2
    omega

theorem tileStart_lt_succ (hℓ : 1 ≤ ℓ) {i : ℕ} (hi : i < n / ℓ) : tileStart n ℓ i < tileStart n ℓ (i + 1) := by
  have := (tile_size hℓ hi).1
  omega

/-- Every position `j < n` lies in the tile `tileIdx n ℓ j < m`. -/
theorem tileIdx_spec (hℓ : 1 ≤ ℓ) (hn : 2 * ℓ ≤ n) {j : ℕ} (hj : j < n) :
    tileIdx n ℓ j < n / ℓ ∧ tileStart n ℓ (tileIdx n ℓ j) ≤ j ∧ j < tileStart n ℓ (tileIdx n ℓ j + 1) := by
  have hm := two_le_numTiles hℓ hn
  have hjl : j / ℓ * ℓ ≤ j := Nat.div_mul_le_self j ℓ
  have hjl' : j < j / ℓ * ℓ + ℓ := Nat.lt_div_mul_add hℓ
  unfold tileIdx
  refine ⟨by omega, ?_, ?_⟩
  · rw [tileStart_of_lt (by omega)]
    exact (Nat.mul_le_mul_right ℓ (min_le_left _ _)).trans hjl
  · by_cases hc : j / ℓ < n / ℓ - 1
    · rw [min_eq_left hc.le, tileStart_of_lt (by omega)]
      rw [add_mul, one_mul]
      exact hjl'
    · rw [min_eq_right (by omega), tileStart_of_ge (by omega)]
      exact hj

/-- The tiles are disjoint: a position lies in at most one tile. -/
theorem tile_unique {i i' j : ℕ} (h : tileStart n ℓ i ≤ j ∧ j < tileStart n ℓ (i + 1))
    (h' : tileStart n ℓ i' ≤ j ∧ j < tileStart n ℓ (i' + 1)) : i = i' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := tileStart_mono (n := n) (ℓ := ℓ) (show i + 1 ≤ i' by omega)
    omega
  · have := tileStart_mono (n := n) (ℓ := ℓ) (show i' + 1 ≤ i by omega)
    omega

/-- Block `i < m − 1` (tiles `i` and `i + 1`) has size in `[2ℓ, 3ℓ)`. -/
theorem block_size (hℓ : 1 ≤ ℓ) {i : ℕ} (hi : i + 1 < n / ℓ) :
    tileStart n ℓ i + 2 * ℓ ≤ tileStart n ℓ (i + 2) ∧ tileStart n ℓ (i + 2) < tileStart n ℓ i + 3 * ℓ := by
  have h1 := tile_size hℓ (show i < n / ℓ by omega)
  have h2 := tile_size hℓ hi
  rw [show i + 1 + 1 = i + 2 by ring] at h2
  have h3 : tileStart n ℓ (i + 1) = tileStart n ℓ i + ℓ := by
    rw [tileStart_of_lt hi, tileStart_of_lt (by omega)]
    ring
  omega

/-- Every path edge `(j, j + 1)`, `j + 1 < n`, lies in some block `i < m − 1`. -/
theorem exists_block_of_edge (hℓ : 1 ≤ ℓ) (hn : 2 * ℓ ≤ n) {j : ℕ} (hj : j + 1 < n) :
    ∃ i, i + 1 < n / ℓ ∧ tileStart n ℓ i ≤ j ∧ j + 1 < tileStart n ℓ (i + 2) := by
  have hm := two_le_numTiles hℓ hn
  obtain ⟨hc, hc1, hc2⟩ := tileIdx_spec hℓ hn (show j < n by omega)
  by_cases hcm : tileIdx n ℓ j + 1 < n / ℓ
  · refine ⟨tileIdx n ℓ j, hcm, hc1, ?_⟩
    have := tileStart_lt_succ hℓ hcm
    rw [show tileIdx n ℓ j + 1 + 1 = tileIdx n ℓ j + 2 by ring] at this
    omega
  · refine ⟨n / ℓ - 2, by omega, ?_, ?_⟩
    · exact (tileStart_mono (by omega)).trans hc1
    · rw [tileStart_of_ge (by omega)]
      exact hj

/-- Every path edge `(j, j + 1)` lies in at most two blocks. -/
theorem card_blocks_of_edge_le (j : ℕ) :
    ((Finset.range (n / ℓ - 1)).filter fun i => tileStart n ℓ i ≤ j ∧ j + 1 < tileStart n ℓ (i + 2)).card ≤ 2 := by
  by_cases hj : ∃ i ∈ Finset.range (n / ℓ - 1), tileStart n ℓ i ≤ j ∧ j + 1 < tileStart n ℓ (i + 2)
  · obtain ⟨i₀, hi₀, hi₀'⟩ := hj
    -- two blocks that contain the edge differ by at most `1`
    have key : ∀ i i', i ∈ Finset.range (n / ℓ - 1) → (tileStart n ℓ i ≤ j ∧ j + 1 < tileStart n ℓ (i + 2)) →
        i' ∈ Finset.range (n / ℓ - 1) → (tileStart n ℓ i' ≤ j ∧ j + 1 < tileStart n ℓ (i' + 2)) → i' < i + 2 := by
      intro i i' _ hi _ hi'
      by_contra hc
      have := tileStart_mono (n := n) (ℓ := ℓ) (show i + 2 ≤ i' by omega)
      omega
    set S := (Finset.range (n / ℓ - 1)).filter fun i => tileStart n ℓ i ≤ j ∧ j + 1 < tileStart n ℓ (i + 2)
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hi₀'⟩⟩
    have hsub : S ⊆ Finset.Icc (S.min' hS) (S.min' hS + 1) := by
      intro i hi
      have hmin := Finset.min'_le S i hi
      have hmem := Finset.mem_filter.1 (Finset.min'_mem S hS)
      have hi' := Finset.mem_filter.1 hi
      have := key _ _ hmem.1 hmem.2 hi'.1 hi'.2
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  · have : ((Finset.range (n / ℓ - 1)).filter fun i => tileStart n ℓ i ≤ j ∧ j + 1 < tileStart n ℓ (i + 2)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i hi h => hj ⟨i, hi, h⟩
    rw [this, Finset.card_empty]
    omega

end Tiles

/-! ## Sites of path intervals and blocks -/

/-- The sites at the positions `[a, b)` of the snake (positions `≥ L ^ D` are dropped). -/
def pathSites (L D a b : ℕ) : Finset (Fin (L ^ D)) :=
  ((Finset.Ico a (min b (L ^ D))).attachFin fun m hm => by
    rw [Finset.mem_Ico] at hm
    omega).map (snake L D).toEmbedding

theorem card_pathSites {L D a b : ℕ} (hb : b ≤ L ^ D) : (pathSites L D a b).card = b - a := by
  rw [pathSites, Finset.card_map, Finset.card_attachFin, Nat.card_Ico, min_eq_left hb]

theorem snake_mem_pathSites {L D a b : ℕ} (j : Fin (L ^ D)) :
    snake L D j ∈ pathSites L D a b ↔ a ≤ j.1 ∧ j.1 < b := by
  rw [pathSites, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_attachFin, Finset.mem_Ico]
  have := j.2
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, lt_min h2 this⟩

/-- The sites of block `i` (tiles `i` and `i + 1` of the snake positions, tiles of size `ℓ`). -/
def blockSites (L D ℓ i : ℕ) : Finset (Fin (L ^ D)) :=
  pathSites L D (tileStart (L ^ D) ℓ i) (tileStart (L ^ D) ℓ (i + 2))

/-- A block has between `2ℓ` and `3ℓ` sites (EIS (4.22) states `[2ℓ, 4ℓ]`). -/
theorem card_blockSites {L D ℓ i : ℕ} (hℓ : 1 ≤ ℓ) (hi : i + 1 < L ^ D / ℓ) :
    2 * ℓ ≤ (blockSites L D ℓ i).card ∧ (blockSites L D ℓ i).card < 3 * ℓ := by
  rw [blockSites, card_pathSites (tileStart_le _)]
  have := block_size (n := L ^ D) hℓ hi
  omega

/-- Both sites of a snake edge in block `i` lie in the block. -/
theorem snakeEdge_mem_blockSites {L D ℓ i j : ℕ} (hj : j + 1 < L ^ D)
    (h : tileStart (L ^ D) ℓ i ≤ j ∧ j + 1 < tileStart (L ^ D) ℓ (i + 2)) :
    (snakeEdge L D j hj).1.1 ∈ blockSites L D ℓ i ∧ (snakeEdge L D j hj).1.2 ∈ blockSites L D ℓ i := by
  have h1 : snake L D ⟨j, by omega⟩ ∈ blockSites L D ℓ i :=
    (snake_mem_pathSites _).2 ⟨h.1, show j < _ by omega⟩
  have h2 : snake L D ⟨j + 1, hj⟩ ∈ blockSites L D ℓ i :=
    (snake_mem_pathSites _).2 ⟨show _ ≤ j + 1 by omega, h.2⟩
  exact ⟨h1, h2⟩

end StrongKDesign
