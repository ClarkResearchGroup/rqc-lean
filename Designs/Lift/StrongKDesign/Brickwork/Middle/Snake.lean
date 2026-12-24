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

* Tiles and blocks of path positions (EIS (4.22)), for `1 ≤ ℓ` and `2ℓ ≤ n`: `m = n / ℓ ≥ 2` tiles
  `[tileStart i, tileStart (i + 1))`, `i < m`, the first `m − 1` of size `ℓ` and the last of size in `[ℓ, 2ℓ)`
  (`tile_size`); they partition `[0, n)` (`tileIdx_spec`, `tile_unique`). Block `i < m − 1` is
  `[tileStart i, tileStart (i + 2))` (tiles `i` and `i + 1`), of size in `[2ℓ, 3ℓ)` (`block_size`). Every path edge
  `(j, j + 1)` with `j + 1 < n` lies in some block (`exists_block_of_edge`) and in at most two blocks
  (`card_blocks_of_edge_le`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick StrongDesign.GridD

/-! ## Brickwork sweeps fire every snake edge -/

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

end StrongKDesign
