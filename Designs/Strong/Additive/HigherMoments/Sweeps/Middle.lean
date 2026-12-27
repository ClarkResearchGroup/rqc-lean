import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Additive.HigherMoments.Sweeps.MiddleStatement
import Designs.Strong.Additive.HigherMoments.Sweeps.FromHarmonic
import Designs.Strong.Additive.HigherMoments.Sweeps.Ordinary
import Designs.KCopies.Step7CloseRecursion.Decay

/-!
# Consecutive sweeps of a connected graph with cost `k log(2k)`

The assembly of the sharp middle theorem. On a small system, `n ≤ C_b log (2nk/θ)`, one uses Hilbert–Schmidt
contraction alone. On a large one the sweeps are split in two blocks. After the first block every harmonic sector is
within relative entropy `θ²/4` of Haar (the ordinary sectors by `secLe_ordinary_sweepSharp`, the `Q` sectors by
`qsec_sweep_sharp` after the seed), and the second block of `O(log (k/θ))` sweeps finishes.

## Main results

* `middleSweepSharp_ge`: the middle conclusion for every block of at least `N` sweeps, `N ≤ C k log(2k) log(2nk/θ)`;
* **`middleSweepSharp : MiddleSweepSharp`**.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **The sharp middle theorem, for every long enough block**: `N ≤ C k log(2k) log(2nk/θ)`, the seed accuracy `η` has
`log (1/η) ≤ C log (2nk/θ)`, and any `N' ≥ N` consecutive sweeps give `MiddleWinAt` with error `θ`. -/
theorem middleSweepSharp_ge (q g : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hg : 1 ≤ g) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)), 2 ≤ k → 2 ≤ n → 0 < θ → θ ≤ 1 / 2 →
      G.Connected → PathGapGe q k γ →
      ∃ (N : ℕ) (η : ℝ), (N : ℝ) ≤ C * k * Real.log (2 * k) * Real.log (2 * n * k / θ) ∧
        0 < η ∧ Real.log (1 / η) ≤ C * Real.log (2 * n * k / θ) ∧
        ∀ N', N ≤ N' → MiddleWinAt n q k (Tiled N' (GraphSweep G g)) θ 1 η := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
  obtain ⟨hC₁', H₁⟩ := secLe_ordinary_sweepSharp q g γ hq hg hγ
  generalize ordSweepsC q g γ = C₁ at hC₁' H₁
  have hC₁ : 0 < C₁ := by linarith only [hC₁']
  obtain ⟨C₂, hC₂, H₂⟩ := qsec_sweep_sharp q g γ hq hγ
  obtain ⟨hCs, Hs⟩ := middleWinAt_smallN_sweeps q g γ (C₁ + 2 * C₂) hq hg hγ (by positivity)
  generalize smallSweepsC q g γ * (C₁ + 2 * C₂ + 1) = Cs at hCs Hs
  set C₃ : ℝ := 2 / Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) + 1 with hC₃
  have hC₃0 : 0 ≤ C₃ := by
    have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
    have hx : 0 ≤ γ ^ 2 / (2 * (g : ℝ) ^ 2) := by positivity
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + γ ^ 2 / (2 * (g : ℝ) ^ 2) by linarith)
    positivity
  set C : ℝ := Cs + (1 + 2 * C₁ + 2 * C₂ + C₃) + 4 * C₂ * Real.log q with hC
  have hC4 : 0 ≤ 4 * C₂ * Real.log q := by positivity
  have hCsC : Cs ≤ C := by rw [hC]; linarith
  have hClarge : 1 + 2 * C₁ + 2 * C₂ + C₃ ≤ C := by rw [hC]; linarith
  have hCeta : 4 * C₂ * Real.log q ≤ C := by rw [hC]; linarith
  refine ⟨C, lt_of_lt_of_le hCs hCsC, fun k n θ G hk hn hθ hθ2 hconn hgap => ?_⟩
  obtain ⟨hΛ1, hL1, hLΛ, hΛt⟩ := mw_logs hk hn hθ hθ2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set Λ := Real.log (2 * n * k / θ) with hΛ
  set L := Real.log (2 * k) with hL
  have hP0 : (0 : ℝ) ≤ k * L * Λ := by
    have : 0 ≤ L := by linarith
    have : 0 ≤ Λ := by linarith
    positivity
  rcases le_or_gt (n : ℝ) ((C₁ + 2 * C₂) * Λ) with hsmall | hlarge
  · obtain ⟨N₀, hN₀, h⟩ := Hs k n θ G hk hn hθ hθ2 hgap hsmall
    refine ⟨N₀, 1, hN₀.trans ?_, one_pos, ?_, fun N' hN' => h N' hN' 1⟩
    · have := mul_le_mul_of_nonneg_right hCsC hP0
      rw [← hΛ, ← hL]
      linarith
    · rw [div_one, Real.log_one]
      exact mul_nonneg ((hCs.le).trans hCsC) (by linarith)
  · have ht : 0 < θ ^ 2 / 4 := by positivity
    have ht1 : θ ^ 2 / 4 ≤ 1 := by nlinarith
    set Λt := Real.log (2 * n * k / (θ ^ 2 / 4)) with hΛtdef
    have hn1 : 2 * pfW q k ≤ n := by
      have h0 := mul_le_mul_of_nonneg_right hC₁' (show 0 ≤ L by linarith)
      have h1 := mul_le_mul_of_nonneg_left hLΛ hC₁.le
      have h2 : 0 ≤ C₂ * Λ := mul_nonneg hC₂.le (by linarith)
      have h3 : (2 : ℝ) * pfW q k ≤ n := by linarith [pfW_le_twelve_log hq hk]
      exact_mod_cast h3
    have hn2 : C₂ * Λt ≤ n := by
      have h1 := mul_le_mul_of_nonneg_left hΛt hC₂.le
      have h2 : 0 ≤ C₁ * Λ := mul_nonneg hC₁.le (by linarith)
      linarith
    obtain ⟨N₀, hN₀, hord⟩ := H₁ k n (θ ^ 2 / 4) G hk hn ht ht1 hconn hgap hn1
    obtain ⟨Lc, Nq, -, hLc, hNq, -, hQ⟩ := H₂ k n (θ ^ 2 / 4) G hk ht ht1 hconn hgap hn2
    set N₁ := max 1 (max N₀ Nq) with hN₁
    have hηpos : (0 : ℝ) < 1 / (q : ℝ) ^ (2 * Lc) := by positivity
    refine ⟨N₁ + mwN2 k g γ θ, 1 / (q : ℝ) ^ (2 * Lc), ?_, hηpos, ?_, fun N' hN' => ?_⟩
    · have h1 : (N₁ : ℝ) ≤ 1 + N₀ + Nq := by
        have : N₁ ≤ 1 + N₀ + Nq := by omega
        exact_mod_cast this
      have hbound : ∀ c : ℝ, 0 ≤ c → c * k * L * Λt ≤ 2 * c * (k * L * Λ) := by
        intro c hc
        have h0 : 0 ≤ c * k * L := mul_nonneg (mul_nonneg hc (by positivity)) (by linarith)
        have := mul_le_mul_of_nonneg_left hΛt h0
        linarith
      have h2 := hN₀.trans (hbound C₁ hC₁.le)
      have h3 := hNq.trans (hbound C₂ hC₂.le)
      have hkL : (1 : ℝ) ≤ k * L := one_le_mul_of_one_le_of_one_le (by linarith) hL1
      have hP1 : (1 : ℝ) ≤ k * L * Λ := one_le_mul_of_one_le_of_one_le hkL hΛ1
      have h4 : (mwN2 k g γ θ : ℝ) ≤ C₃ * (k * L * Λ) :=
        (mwN2_le hg hγ hk hn hθ hθ2).trans
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hkL) hC₃0)
      have h5 := mul_le_mul_of_nonneg_right hClarge hP0
      push_cast
      linarith
    · rw [one_div_one_div, Real.log_pow]
      have h1 : (Lc : ℝ) ≤ 2 * C₂ * Λ := by
        have hLc' : (Lc : ℝ) ≤ C₂ * Λt := hLc
        have := mul_le_mul_of_nonneg_left hΛt hC₂.le
        linarith
      have h2 := mul_le_mul_of_nonneg_right hCeta (show 0 ≤ Λ by linarith)
      have h3 := mul_le_mul_of_nonneg_right h1 hlq
      push_cast
      linarith
    · refine middleWinAt_sweeps_of_harm (N₁ := N₁) hq1 hγ hgap hg (by omega) hn hθ hN' ?_
      intro a W hW x B₁ hB₁ b c hbc
      obtain ⟨Bw, hBw, rfl⟩ := hB₁
      have h1N : 1 ≤ N₁ := le_max_left _ _
      let Bs : ℕ → List (Edge n) := fun s => Bw ⟨min s (N₁ - 1), by omega⟩
      have hBs : ∀ s, GraphSweep G g (Bs s) := fun s => hBw _
      have hwin : winList Bs N₁ = (List.ofFn Bw).flatten := by
        rw [winList_eq]
        congr 2
        funext i
        simp only [Bs]
        congr 1
        exact Fin.ext (by have := i.2; simp only; omega)
      have hW' : MErrLe (q := q) (cat W x.get) (1 / (q : ℝ) ^ (2 * Lc)) := mErrLe_cat_right W x.get hW
      have hpre : List.ofFn W ++ (x ++ (List.ofFn Bw).flatten) =
          List.ofFn (cat W x.get) ++ winList Bs N₁ := by
        rw [hwin, show List.ofFn (cat W x.get) = List.ofFn W ++ List.ofFn x.get from List.ofFn_fin_append W x.get,
          List.ofFn_get, List.append_assoc]
      refine harmLe_of_ordinary_mixed hq1 ht.le _ ?_ ?_ b c hbc
      · intro p p' hs h1 hpk
        rw [← List.append_assoc]
        exact hord N₁ ((le_max_left _ _).trans (le_max_right _ _)) p p' hs h1 hpk _ _ ⟨Bw, hBw, rfl⟩
      · intro r r' hrk
        rw [hpre]
        exact hQ r r' hrk _ (cat W x.get) hW' Bs hBs N₁ ((le_max_right _ _).trans (le_max_right _ _))

/-- **Middle theorem for consecutive sweeps with cost `k log(2k) log(2nk/θ)`.** -/
theorem middleSweepSharp : MiddleSweepSharp := by
  intro q g hq hg
  obtain ⟨γ, hγ, hgap⟩ := exists_pathGapGe hq
  obtain ⟨C, hC, H⟩ := middleSweepSharp_ge q g γ hq hg hγ
  refine ⟨C, hC, fun k n θ G hk hn hθ hθ2 hconn => ?_⟩
  obtain ⟨N, η, hN, hη, hlog, h⟩ := H k n θ G hk hn hθ hθ2 hconn (hgap k)
  exact ⟨N, η, hN, hη, hlog, h N le_rfl⟩

end StrongKDesign

end
