import Designs.KCopies.Step3RegionsToAll.IndependentBisection
import Designs.KCopies.Pairs.IndependentPairs

/-!
# Interval blocks of an order of the sites

For a block length `M` and `n` sites in an order `v`, the interval blocks are
`[s M, ivHi s)` for `s < ivN = n / M - 1`; consecutive blocks overlap in `M` positions, the last one is stretched
to `n`.

## Main definitions

* `ivN n M = n / M - 1`, `ivLo M s = s * M`, `ivHi n M s` (`= n` for the last block, `(s + 2) * M` otherwise).

## Main results

* arithmetic: `one_le_ivN`, `ivLo_lt_ivHi`, `ivHi_le`, `two_mul_le_ivHi_sub_ivLo`, `ivHi_sub_ivLo_lt`,
  `exists_block_of_short`, `card_blocks_pair_le_two`.

The entropy bounds along these blocks are in `Misc/Designs/StrongKDesign/Tools/BellDefect/BlockGlue.lean`, and with a
better constant in `Designs/KCopies/Step3RegionsToAll/WeightedFamily.lean`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

/-! ## Arithmetic of the blocks -/

/-- The number of interval blocks. -/
def ivN (n M : ℕ) : ℕ := n / M - 1

/-- The first position of block `s`. -/
def ivLo (M s : ℕ) : ℕ := s * M

/-- One past the last position of block `s`; the last block ends at `n`. -/
def ivHi (n M s : ℕ) : ℕ := if s + 1 = ivN n M then n else (s + 2) * M

section Arith

variable {n M : ℕ}

theorem iv_key (hM : 1 ≤ M) (hn : 2 * M ≤ n) : 2 ≤ n / M ∧ n / M * M ≤ n ∧ n < (n / M + 1) * M := by
  refine ⟨?_, Nat.div_mul_le_self n M, ?_⟩
  · exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  · rw [add_mul, one_mul]
    have := Nat.lt_div_mul_add (a := n) hM
    omega

theorem one_le_ivN (hM : 1 ≤ M) (hn : 2 * M ≤ n) : 1 ≤ ivN n M := by
  have := (iv_key hM hn).1
  unfold ivN; omega

theorem ivHi_of_last {s : ℕ} (h : s + 1 = ivN n M) : ivHi n M s = n := by simp [ivHi, h]

theorem ivHi_of_not_last {s : ℕ} (h : s + 1 ≠ ivN n M) : ivHi n M s = (s + 2) * M := by simp [ivHi, h]

/-- Facts about the last block: `n / M = s + 2`. -/
theorem iv_last {s : ℕ} (hM : 1 ≤ M) (hn : 2 * M ≤ n) (h : s + 1 = ivN n M) :
    s * M + 2 * M ≤ n ∧ n < s * M + 3 * M := by
  obtain ⟨h2, h3, h4⟩ := iv_key hM hn
  have hm : n / M = s + 2 := by unfold ivN at h; omega
  rw [hm] at h3 h4
  constructor <;> nlinarith

theorem ivLo_lt_ivHi (hM : 1 ≤ M) (hn : 2 * M ≤ n) {s : ℕ} (_hs : s < ivN n M) :
    ivLo M s < ivHi n M s := by
  unfold ivLo
  by_cases h : s + 1 = ivN n M
  · rw [ivHi_of_last h]; have := iv_last hM hn h; omega
  · rw [ivHi_of_not_last h]; nlinarith

theorem ivHi_le (hM : 1 ≤ M) (hn : 2 * M ≤ n) {s : ℕ} (hs : s < ivN n M) : ivHi n M s ≤ n := by
  by_cases h : s + 1 = ivN n M
  · rw [ivHi_of_last h]
  · rw [ivHi_of_not_last h]
    obtain ⟨h2, h3, h4⟩ := iv_key hM hn
    have : s + 2 ≤ n / M := by unfold ivN at hs h; omega
    exact (Nat.mul_le_mul_right M this).trans h3

theorem two_mul_le_ivHi_sub_ivLo (hM : 1 ≤ M) (hn : 2 * M ≤ n) {s : ℕ} (_hs : s < ivN n M) :
    2 * M ≤ ivHi n M s - ivLo M s := by
  unfold ivLo
  by_cases h : s + 1 = ivN n M
  · rw [ivHi_of_last h]; have := iv_last hM hn h; omega
  · rw [ivHi_of_not_last h]; have : (s + 2) * M = s * M + 2 * M := by ring
    omega

theorem ivHi_sub_ivLo_lt (hM : 1 ≤ M) (hn : 2 * M ≤ n) {s : ℕ} (_hs : s < ivN n M) :
    ivHi n M s - ivLo M s < 3 * M := by
  unfold ivLo
  by_cases h : s + 1 = ivN n M
  · rw [ivHi_of_last h]; have := iv_last hM hn h; omega
  · rw [ivHi_of_not_last h]; have : (s + 2) * M = s * M + 2 * M := by ring
    omega

/-- Every short interval `[a, c)` lies in a block. -/
theorem exists_block_of_short (hM : 1 ≤ M) (hn : 2 * M ≤ n) {a c : ℕ} (hac : a < c) (hcn : c ≤ n)
    (hcM : c - a ≤ M) : ∃ s < ivN n M, ivLo M s ≤ a ∧ c ≤ ivHi n M s := by
  have h1 := one_le_ivN hM hn
  by_cases ha : a / M ≤ ivN n M - 1
  · refine ⟨a / M, by omega, Nat.div_mul_le_self a M, ?_⟩
    by_cases h : a / M + 1 = ivN n M
    · rw [ivHi_of_last h]; exact hcn
    · rw [ivHi_of_not_last h]
      have := Nat.lt_div_mul_add (a := a) hM
      have e : (a / M + 2) * M = a / M * M + 2 * M := by ring
      omega
  · refine ⟨ivN n M - 1, by omega, ?_, ?_⟩
    · have : ivN n M ≤ a / M := by omega
      have := (Nat.le_div_iff_mul_le (by omega)).1 this
      unfold ivLo
      have e : (ivN n M - 1) * M + M = ivN n M * M := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · rw [ivHi_of_last (by omega)]; exact hcn

/-- Each position `i` is an inner position of at most two blocks. -/
theorem card_blocks_pair_le_two (hM : 1 ≤ M) (hn : 2 * M ≤ n) (i : ℕ) :
    ((Finset.range (ivN n M)).filter fun s => ivLo M s ≤ i ∧ i + 1 < ivHi n M s).card ≤ 2 := by
  have h1 := one_le_ivN hM hn
  have hmem : ∀ s ∈ (Finset.range (ivN n M)).filter fun s => ivLo M s ≤ i ∧ i + 1 < ivHi n M s,
      s ≤ i / M ∧ (s + 1 = ivN n M ∨ i / M ≤ s + 1) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hs1, hs2, hs3⟩ := hs
    refine ⟨(Nat.le_div_iff_mul_le (by omega)).2 hs2, ?_⟩
    by_cases h : s + 1 = ivN n M
    · exact Or.inl h
    · right
      rw [ivHi_of_not_last h] at hs3
      have : i / M < s + 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
      omega
  by_cases hc : ivN n M ≤ i / M + 1
  · -- the set lies in `{ivN - 2, ivN - 1}`
    have hsub : ((Finset.range (ivN n M)).filter fun s => ivLo M s ≤ i ∧ i + 1 < ivHi n M s) ⊆
        {ivN n M - 2, ivN n M - 2 + 1} := by
      intro s hs
      have := hmem s hs
      have hlt : s < ivN n M := (Finset.mem_range.1 (Finset.mem_filter.1 hs).1)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · have hsub : ((Finset.range (ivN n M)).filter fun s => ivLo M s ≤ i ∧ i + 1 < ivHi n M s) ⊆
        {i / M - 1, i / M - 1 + 1} := by
      intro s hs
      have := hmem s hs
      have hlt : s < ivN n M := (Finset.mem_range.1 (Finset.mem_filter.1 hs).1)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

end Arith

/-! ## Monotonicity and the gluing inequality -/

section Glue

variable {n q k : ℕ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

theorem pathSitesV_subset (v : Fin n ≃ Fin n) {a b a' b' : ℕ} (h1 : a' ≤ a) (h2 : b ≤ b') :
    pathSitesV v a b ⊆ pathSitesV v a' b' := by
  intro s hs
  rw [mem_pathSitesV_iff] at hs ⊢
  omega

end Glue

end StrongKDesign
