import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring

/-!
# Cutting an interval into blocks of two alternating lengths

Let `k₀ ≥ 2` and `L ≥ 4 k₀` be even. This file cuts `{0, …, n − 1}`, for any `n ≥ L`, into at least two consecutive
blocks such that every block has length at least `k₀`, every block starts at an even number, and any two neighbouring
blocks have total length between `L` and `L + 2 k₀`.

The blocks are given by the increasing function `start : ℕ → ℕ` of their left ends: block `i` is
`{start i, …, start (i + 1) − 1}` for `i < m`, with `start 0 = 0` and `start m = n`.

## Main results

* `blockStart L u m n`: the function with values `0, u, L, L + u, 2 L, 2 L + u, …` below `m`, with value `n` at `m`, and
  increasing by one after that;
* **`exists_blockPartition`**: the partition described above.

## Construction

Write `n = p L + r` with `r < L`. If `r < 2 k₀`, take `m = 2 p` blocks with alternating lengths `k₀` and `L − k₀`, and
add `r` to the last one. Otherwise put `u = 2 ⌊r / 2⌋ − k₀` and take `m = 2 p + 1` blocks: `p` pairs of lengths `u` and
`L − u`, and a last block of length `r`.
-/

namespace Rqc

/-- The left ends of blocks with alternating lengths `u` and `L − u`, the last of `m` blocks being cut off or extended
to end at `n`: the value at `i` is `(i / 2) L + (i % 2) u` for `i < m`, and `n + (i − m)` for `i ≥ m`. -/
def blockStart (L u m n i : ℕ) : ℕ := if i < m then i / 2 * L + i % 2 * u else n + (i - m)

theorem blockStart_even {L u m n a : ℕ} (h : 2 * a < m) : blockStart L u m n (2 * a) = a * L := by
  have h1 : 2 * a / 2 = a := by omega
  have h2 : 2 * a % 2 = 0 := by omega
  rw [blockStart, ite_eq_left h, h1, h2, Nat.zero_mul, Nat.add_zero]

theorem blockStart_odd {L u m n a : ℕ} (h : 2 * a + 1 < m) : blockStart L u m n (2 * a + 1) = a * L + u := by
  have h1 : (2 * a + 1) / 2 = a := by omega
  have h2 : (2 * a + 1) % 2 = 1 := by omega
  rw [blockStart, ite_eq_left h, h1, h2, Nat.one_mul]

theorem blockStart_of_le {L u m n i : ℕ} (h : m ≤ i) : blockStart L u m n i = n + (i - m) :=
  ite_eq_right (by omega)

/-- **Partition into blocks.** Let `k₀ ≥ 2` and `L ≥ 4 k₀` be even and let `n ≥ L`. There are `m ≥ 2` and a strictly
increasing function `start` with `start 0 = 0` and `start m = n` such that, for the blocks
`{start i, …, start (i + 1) − 1}` with `i < m`: every left end is even, every block has length at least `k₀`, and two
neighbouring blocks have total length between `L` and `L + 2 k₀`. -/
theorem exists_blockPartition {k₀ L n : ℕ} (hk : Even k₀) (hk2 : 2 ≤ k₀) (hL : Even L) (hkL : 4 * k₀ ≤ L)
    (hn : L ≤ n) :
    ∃ (m : ℕ) (start : ℕ → ℕ), 2 ≤ m ∧ StrictMono start ∧ start 0 = 0 ∧ start m = n ∧
      (∀ i < m, Even (start i)) ∧ (∀ i < m, start i + k₀ ≤ start (i + 1)) ∧
      ∀ i, i + 1 < m → start i + L ≤ start (i + 2) ∧ start (i + 2) ≤ start i + L + 2 * k₀ := by
  obtain ⟨p, r, hpr, hr⟩ : ∃ p r, n = p * L + r ∧ r < L :=
    ⟨n / L, n % L, by rw [Nat.mul_comm]; exact (Nat.div_add_mod n L).symm, Nat.mod_lt _ (by omega)⟩
  have hp : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h] at hpr; omega
    · exact h
  -- the first length `u` and the number of blocks `m`
  obtain ⟨u, m, hu, huk, huL, hm⟩ : ∃ u m, Even u ∧ k₀ ≤ u ∧ u + k₀ ≤ L ∧
      ((m = 2 * p ∧ u = k₀ ∧ r < 2 * k₀) ∨ (m = 2 * p + 1 ∧ u + k₀ ≤ r ∧ r ≤ u + k₀ + 1)) := by
    obtain ⟨k, rfl⟩ := hk
    rcases Nat.lt_or_ge r (2 * (k + k)) with h | h
    · exact ⟨k + k, 2 * p, ⟨k, rfl⟩, le_rfl, by omega, Or.inl ⟨rfl, rfl, h⟩⟩
    · exact ⟨2 * (r / 2) - (k + k), 2 * p + 1, ⟨r / 2 - k, by omega⟩, by omega, by omega, Or.inr ⟨rfl, by omega, by omega⟩⟩
  have hsucc : ∀ a : ℕ, (a + 1) * L = a * L + L := fun a => by ring
  have hstep : ∀ i < m, blockStart L u m n i + k₀ ≤ blockStart L u m n (i + 1) := by
    intro i hi
    obtain ⟨a, rfl | rfl⟩ : ∃ a, i = 2 * a ∨ i = 2 * a + 1 := ⟨i / 2, by omega⟩
    · rw [blockStart_even hi]
      rcases Nat.lt_or_ge (2 * a + 1) m with h | h
      · rw [blockStart_odd h]; omega
      · obtain rfl : a = p := by omega
        rw [blockStart_of_le h]; omega
    · rw [blockStart_odd hi, show 2 * a + 1 + 1 = 2 * (a + 1) by ring]
      rcases Nat.lt_or_ge (2 * (a + 1)) m with h | h
      · rw [blockStart_even h, hsucc]; omega
      · obtain rfl : p = a + 1 := by omega
        rw [blockStart_of_le h, hpr, hsucc]; omega
  refine ⟨m, blockStart L u m n, by omega, strictMono_nat_of_lt_succ fun i => ?_, ?_, ?_, fun i hi => ?_, hstep,
    fun i hi => ?_⟩
  · rcases Nat.lt_or_ge i m with h | h
    · have := hstep i h
      omega
    · rw [blockStart_of_le h, blockStart_of_le (by omega : m ≤ i + 1)]; omega
  · have h : 2 * 0 < m := by omega
    simpa using blockStart_even (L := L) (u := u) (n := n) h
  · rw [blockStart_of_le le_rfl]; omega
  · obtain ⟨a, rfl | rfl⟩ : ∃ a, i = 2 * a ∨ i = 2 * a + 1 := ⟨i / 2, by omega⟩
    · rw [blockStart_even hi]; exact hL.mul_left a
    · rw [blockStart_odd hi]; exact (hL.mul_left a).add hu
  · obtain ⟨a, rfl | rfl⟩ : ∃ a, i = 2 * a ∨ i = 2 * a + 1 := ⟨i / 2, by omega⟩
    · rw [blockStart_even (by omega : 2 * a < m), show 2 * a + 2 = 2 * (a + 1) by ring]
      rcases Nat.lt_or_ge (2 * (a + 1)) m with h | h
      · rw [blockStart_even h, hsucc]; omega
      · obtain rfl : p = a + 1 := by omega
        rw [blockStart_of_le h, hpr, hsucc]; omega
    · rw [blockStart_odd (by omega : 2 * a + 1 < m), show 2 * a + 1 + 2 = 2 * (a + 1) + 1 by ring]
      rcases Nat.lt_or_ge (2 * (a + 1) + 1) m with h | h
      · rw [blockStart_odd h, hsucc]; omega
      · obtain rfl : p = a + 1 := by omega
        rw [blockStart_of_le h, hpr, hsucc]; omega

end Rqc
