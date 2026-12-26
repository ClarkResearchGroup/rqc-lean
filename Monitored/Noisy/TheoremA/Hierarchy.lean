import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Noisy/TheoremA/Hierarchy: the moment hierarchy of Theorem A (`moment_theorem.tex` §1.3)

The right-hand side of the hierarchy `ṁ_n = v 𝖠_n(m) + γ 𝖡_n(m)`, `m_n(0) = 1`:
`𝖠_n(m) = (n/2) ∑_{j=1}^{n-1} m_j m_{n-j}` (`hA`) and `𝖡_n(m) = -n (m_n - m_{n-1})` (`hB`).

* `hA_nonneg`, `hA_mono`, `hA_le_succ`: positivity and monotonicity of `𝖠`;
* `sum_catalan_pow`: the Catalan convolution in the form used by `𝖠`;
* `statSup ρ n = ρ^{n-1} Cat_{n-1}`, the comparison sequence for the solution, with `hA_statSup`:
  `𝖠_{k+2}(statSup ρ) = ((k+2)/2) ρ^k Cat_{k+1}`, and `one_le_statSup`.
-/

open Finset

noncomputable section

namespace NoisyA

/-- `𝖠_n(m) = (n/2) ∑_{j=1}^{n-1} m_j m_{n-j}`, written with `j = i + 1`, `i < n - 1` -/
def hA (m : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ) / 2 * ∑ i ∈ range (n - 1), m (i + 1) * m (n - 1 - i)

/-- `𝖡_n(m) = -n (m_n - m_{n-1})` (for `n = 0` this is `0`) -/
def hB (m : ℕ → ℝ) (n : ℕ) : ℝ := -(n : ℝ) * (m n - m (n - 1))

theorem hA_zero (m : ℕ → ℝ) : hA m 0 = 0 := by simp [hA]

theorem hA_one (m : ℕ → ℝ) : hA m 1 = 0 := by simp [hA]

theorem hB_zero (m : ℕ → ℝ) : hB m 0 = 0 := by simp [hB]

/-! ## Elementary properties of `𝖠` -/

theorem hA_nonneg {m : ℕ → ℝ} {n : ℕ} (hm : ∀ j, 1 ≤ j → j < n → 0 ≤ m j) : 0 ≤ hA m n := by
  unfold hA
  refine mul_nonneg (by positivity) (sum_nonneg fun i hi => ?_)
  rw [mem_range] at hi
  exact mul_nonneg (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega))

theorem hA_mono {m m' : ℕ → ℝ} {n : ℕ} (hm : ∀ j, 1 ≤ j → j < n → 0 ≤ m j)
    (hmm : ∀ j, 1 ≤ j → j < n → m j ≤ m' j) : hA m n ≤ hA m' n := by
  unfold hA
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [mem_range] at hi
  exact mul_le_mul (hmm _ (by omega) (by omega)) (hmm _ (by omega) (by omega))
    (hm _ (by omega) (by omega)) ((hm _ (by omega) (by omega)).trans (hmm _ (by omega) (by omega)))

/-- `𝖠_n ≤ 𝖠_{n+1}` for a nonnegative sequence that is nondecreasing on `[1, n]` -/
theorem hA_le_succ {m : ℕ → ℝ} {n : ℕ} (hm : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ m j)
    (hmono : ∀ j, 1 ≤ j → j < n → m j ≤ m (j + 1)) : hA m n ≤ hA m (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hA]
  unfold hA
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [sum_range_succ (fun i => m (i + 1) * m (k + 1 - i)) k]
  have hS : ∑ i ∈ range k, m (i + 1) * m (k - i) ≤ ∑ i ∈ range k, m (i + 1) * m (k + 1 - i) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    have h1 : m (k - i) ≤ m (k - i + 1) := hmono _ (by omega) (by omega)
    rw [show k + 1 - i = k - i + 1 by omega]
    exact mul_le_mul_of_nonneg_left h1 (hm _ (by omega) (by omega))
  have hS0 : 0 ≤ ∑ i ∈ range k, m (i + 1) * m (k - i) :=
    sum_nonneg fun i hi => by
      rw [mem_range] at hi
      exact mul_nonneg (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega))
  have hlast : 0 ≤ m (k + 1) * m (k + 1 - k) := by
    rw [show k + 1 - k = 1 by omega]
    exact mul_nonneg (hm _ (by omega) le_rfl) (hm _ le_rfl (by omega))
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-! ## Catalan numbers and the comparison sequence -/

theorem one_le_catalan (n : ℕ) : 1 ≤ catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [catalan_succ]
    calc 1 ≤ catalan (0 : Fin n.succ) * catalan (n - (0 : Fin n.succ)) := by
          simp only [Fin.val_zero, catalan_zero, Nat.sub_zero, one_mul]; exact ih
      _ ≤ ∑ i : Fin n.succ, catalan i * catalan (n - i) :=
          Finset.single_le_sum (f := fun i : Fin n.succ => catalan i * catalan (n - i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem catalan_le_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [catalan_succ]
  calc catalan n = catalan (0 : Fin n.succ) * catalan (n - (0 : Fin n.succ)) := by simp
    _ ≤ ∑ i : Fin n.succ, catalan i * catalan (n - i) :=
        Finset.single_le_sum (f := fun i : Fin n.succ => catalan i * catalan (n - i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

/-- the Catalan convolution in the form used by `𝖠`, with weights `a^i b^{k-i}` folded into `c^k` -/
theorem sum_catalan_pow (c : ℝ) (k : ℕ) :
    ∑ i ∈ range (k + 1), (c ^ i * catalan i) * (c ^ (k - i) * catalan (k - i)) = c ^ k * catalan (k + 1) := by
  rw [catalan_succ, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.2
  push_cast
  rw [show c ^ k = c ^ (i : ℕ) * c ^ (k - i) by rw [← pow_add, Nat.add_sub_cancel' hi]]
  ring

/-- the comparison sequence `S_n = ρ^{n-1} Cat_{n-1}` -/
def statSup (ρ : ℝ) (n : ℕ) : ℝ := ρ ^ (n - 1) * catalan (n - 1)

theorem hA_statSup (ρ : ℝ) (k : ℕ) : hA (statSup ρ) (k + 2) = ((k : ℝ) + 2) / 2 * (ρ ^ k * catalan (k + 1)) := by
  unfold hA statSup
  rw [← sum_catalan_pow ρ k, show k + 2 - 1 = k + 1 by omega]
  push_cast
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show k + 1 - i - 1 = k - i by omega]

theorem one_le_statSup {ρ : ℝ} (hρ : 1 ≤ ρ) (n : ℕ) : 1 ≤ statSup ρ n := by
  unfold statSup
  have h1 : (1 : ℝ) ≤ catalan (n - 1) := by exact_mod_cast one_le_catalan _
  have h2 : (1 : ℝ) ≤ ρ ^ (n - 1) := one_le_pow₀ hρ
  nlinarith

end NoisyA
