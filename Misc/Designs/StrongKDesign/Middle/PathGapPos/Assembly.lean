import Misc.Designs.StrongKDesign.Middle.PathGapPos.Defs

/-!
# From short paths to long paths

Part D3 of `Notes/plans/PATHGAP_POS_INTERFACE.md`: the path on `b > 2m` sites is covered by the windows
`W_j = [jm, min((j + 2)m, b))`, `j < N = (b − 1)/m`. Each window has between `m + 1` and `2m` sites, consecutive
windows share exactly `m` sites, other pairs are disjoint, and each edge of the path lies in at most two windows.

* `chainWin b m j`: the window `W_j`; `card_chainWin_inter`, `disjoint_chainWin`, `sum_chainWin_edges_le`.
* **`pathGapAt_of_parts`**: if the path inequality holds with constant `Δ` on all intervals of length at most `2m`,
  it holds with constant `Δ/4` for the path on `b > 2m` sites. The inputs are the chain inequality for projections
  (`hchain`) and four facts on region twirls: twirls of disjoint regions commute (`hcomm`), a larger region absorbs
  a smaller one (`hsub`), the overlap estimate with constant `1/4` (`hover`) and the fixed space of two overlapping
  regions (`hunion`).
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsRe IsCondExp)

variable {q : ℕ}

/-- The window `W_j = [jm, jm + min (2m) (b − jm))` of the path on `b` sites. -/
def chainWin (b m j : ℕ) : Finset (Fin b) := pathIco b (j * m) (j * m + min (2 * m) (b - j * m))

/-- A window with index `j < (b − 1)/m` ends at least `m + 1` sites after its start. -/
theorem chainWin_start_le {b m j : ℕ} (hm : 1 ≤ m) (hj : j < (b - 1) / m) : j * m + m + 1 ≤ b := by
  have h1 : (j + 1) * m ≤ b - 1 := (Nat.le_div_iff_mul_le (by omega)).1 hj
  rw [Nat.succ_mul] at h1
  omega

theorem mem_chainWin {b m j : ℕ} {i : Fin b} : i ∈ chainWin b m j ↔ j * m ≤ i.1 ∧ i.1 < j * m + 2 * m := by
  have := i.2
  rw [chainWin, mem_pathIco]
  omega

theorem disjoint_chainWin {b m i j : ℕ} (hij : i + 1 < j) : Disjoint (chainWin b m i) (chainWin b m j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_chainWin] at hx hy
  have h : (i + 2) * m ≤ j * m := Nat.mul_le_mul_right m hij
  rw [Nat.add_mul] at h
  omega

theorem card_chainWin_inter {b m j : ℕ} (hm : 1 ≤ m) (hj : j + 1 < (b - 1) / m) :
    m ≤ (chainWin b m j ∩ chainWin b m (j + 1)).card := by
  have hb := chainWin_start_le hm hj
  rw [Nat.succ_mul] at hb
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m)))
    (t := chainWin b m j ∩ chainWin b m (j + 1)) (fun i => (⟨j * m + m + i.1, by omega⟩ : Fin b))
    (fun i _ => by
      have := i.2
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, mem_chainWin, Nat.succ_mul]
      omega)
    (fun i _ i' _ h => by simpa [Fin.ext_iff] using h)
  simpa using h

/-- Each edge lies in at most two windows: summing a nonnegative function over the edges of every window gives at
most twice the sum over all edges. -/
theorem sum_chainWin_edges_le {b m N : ℕ} (hm : 1 ≤ m) (f : Fin (b - 1) → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ j : Fin N, ∑ i : Fin (b - 1) with j.1 * m ≤ i.1 ∧ i.1 + 1 < j.1 * m + min (2 * m) (b - j.1 * m), f i ≤
      2 * ∑ i, f i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf i)
  have h : (Finset.univ.filter fun j : Fin N =>
      j.1 * m ≤ i.1 ∧ i.1 + 1 < j.1 * m + min (2 * m) (b - j.1 * m)).card ≤
      ({i.1 / m, i.1 / m - 1} : Finset ℕ).card := by
    refine Finset.card_le_card_of_injOn (fun j => j.1) (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
    have h1 : j.1 ≤ i.1 / m := (Nat.le_div_iff_mul_le (by omega)).2 hj.1
    have h2 : i.1 / m < j.1 + 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.add_mul]; omega)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  exact_mod_cast h.trans Finset.card_le_two

/-- **Long paths from short ones.** The hypotheses are the conclusions of parts A, B, C and D2 of the plan. -/
theorem pathGapAt_of_parts {r m : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ)
    (hchain : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {E : Fin N → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
      {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}, (∀ i, IsCondExp (E i)) → IsCondExp F →
      (∀ X, (∀ i, E i X = X) → F X = X) →
      (∀ i j : Fin N, i.1 + 1 < j.1 → ∀ X, E i (E j X) = E j (E i X)) → ∀ {η : ℝ}, 0 ≤ η →
      (∀ i j : Fin N, i.1 + 1 = j.1 → ∃ G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, IsCondExp G ∧
        (∀ X, E i (G X) = G X) ∧ (∀ X, E j (G X) = G X) ∧
        ∀ X, hsRe (E j (E i X) - G X) (E j (E i X) - G X) ≤ η ^ 2 * hsRe X X) →
      ∀ X, (1 - 2 * η) * hsRe X (X - F X) ≤ ∑ i, hsRe X (X - E i X))
    (hcomm : ∀ {n : ℕ} {S T : Finset (Fin n)}, Disjoint S T → ∀ X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ,
      regTwirlR q r S (regTwirlR q r T X) = regTwirlR q r T (regTwirlR q r S X))
    (hsub : ∀ {n : ℕ} {S T : Finset (Fin n)}, S ⊆ T → ∀ X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ,
      regTwirlR q r S (regTwirlR q r T X) = regTwirlR q r T X)
    (hover : ∀ {n : ℕ} (S T : Finset (Fin n)), m ≤ (S ∩ T).card →
      ∀ X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ,
      hsRe (regTwirlR q r T (regTwirlR q r S X) - regTwirlR q r (S ∪ T) X)
        (regTwirlR q r T (regTwirlR q r S X) - regTwirlR q r (S ∪ T) X) ≤ (1 / 4) ^ 2 * hsRe X X)
    (hunion : ∀ {n : ℕ} {S T : Finset (Fin n)}, (S ∩ T).Nonempty →
      ∀ {X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ},
      regTwirlR q r S X = X → regTwirlR q r T X = X → regTwirlR q r (S ∪ T) X = X)
    (hinterval : ∀ {ℓ b a : ℕ}, 2 ≤ ℓ → ℓ ≤ 2 * m → a + ℓ ≤ b →
      ∀ X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ,
      Δ * hsRe X (X - regTwirlR q r (pathIco b a (a + ℓ)) X) ≤
        ∑ i : Fin (b - 1) with a ≤ i.1 ∧ i.1 + 1 < a + ℓ, hsRe X (X - edgeTwirlR q r (pathEdge b i) X))
    {b : ℕ} (hb : 2 * m < b) : PathGapAt q r b (Δ / 4) := by
  intro X
  have hN : 1 ≤ (b - 1) / m := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  -- the windows generate the whole path
  have hker : ∀ Y : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ,
      (∀ j : Fin ((b - 1) / m), regTwirlR q r (chainWin b m j.1) Y = Y) → regTwirlR q r Finset.univ Y = Y := by
    intro Y hY
    have hind : ∀ j, j < (b - 1) / m → regTwirlR q r (pathIco b 0 (j * m + 2 * m)) Y = Y := by
      intro j
      induction j with
      | zero =>
        intro h0
        have hS : pathIco b 0 (0 * m + 2 * m) = chainWin b m 0 := by
          ext i
          rw [mem_pathIco, mem_chainWin]
          omega
        rw [hS]
        exact hY ⟨0, h0⟩
      | succ j ih =>
        intro hj
        have hbj := chainWin_start_le hm hj
        have hS : pathIco b 0 ((j + 1) * m + 2 * m) = pathIco b 0 (j * m + 2 * m) ∪ chainWin b m (j + 1) := by
          ext i
          rw [Finset.mem_union, mem_pathIco, mem_pathIco, mem_chainWin, Nat.succ_mul]
          omega
        rw [hS]
        refine hunion ⟨⟨(j + 1) * m, by omega⟩, ?_⟩ (ih (by omega)) (hY ⟨j + 1, hj⟩)
        have hs : (j + 1) * m = j * m + m := Nat.succ_mul j m
        simp only [Finset.mem_inter, mem_pathIco, mem_chainWin]
        omega
    have hlast := hind ((b - 1) / m - 1) (by omega)
    have hU : pathIco b 0 (((b - 1) / m - 1) * m + 2 * m) = Finset.univ := by
      ext i
      have h1 : b - 1 < ((b - 1) / m + 1) * m := by
        have := Nat.lt_div_mul_add (a := b - 1) (b := m) (by omega)
        rw [Nat.succ_mul]
        omega
      have h2 : ((b - 1) / m + 1) * m = ((b - 1) / m - 1) * m + 2 * m := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have := i.2
      rw [mem_pathIco]
      simp only [Finset.mem_univ, iff_true]
      omega
    rwa [hU] at hlast
  have hc := hchain (E := fun j : Fin ((b - 1) / m) => regTwirlR q r (chainWin b m j.1))
    (F := regTwirlR q r (Finset.univ : Finset (Fin b))) (fun j => isCondExp_regTwirlR q r _)
    (isCondExp_regTwirlR q r _) hker (fun i j hij Y => hcomm (disjoint_chainWin hij) Y)
    (η := 1 / 4) (by norm_num)
    (fun i j hij => ⟨regTwirlR q r (chainWin b m i.1 ∪ chainWin b m j.1), isCondExp_regTwirlR q r _,
      fun Y => hsub Finset.subset_union_left Y, fun Y => hsub Finset.subset_union_right Y, fun Y => by
        refine hover _ _ ?_ Y
        have hj := j.2
        rw [← hij] at hj ⊢
        exact card_chainWin_inter hm hj⟩) X
  -- each window is a short path
  have hw : ∀ j : Fin ((b - 1) / m), Δ * hsRe X (X - regTwirlR q r (chainWin b m j.1) X) ≤
      ∑ i : Fin (b - 1) with j.1 * m ≤ i.1 ∧ i.1 + 1 < j.1 * m + min (2 * m) (b - j.1 * m),
        hsRe X (X - edgeTwirlR q r (pathEdge b i) X) := fun j => by
    have hbj := chainWin_start_le hm j.2
    exact hinterval (by omega) (by omega) (by omega) X
  have hsum := (Finset.sum_le_sum fun j _ => hw j).trans
    (sum_chainWin_edges_le hm (fun i => hsRe X (X - edgeTwirlR q r (pathEdge b i) X)) fun i => by
      rw [edgeTwirlR_eq_groupTwirl]
      exact hsRe_sub_condExp_nonneg (isCondExp_edgeTwirlR r (pathEdge b i)) X)
  rw [← Finset.mul_sum] at hsum
  have hc' := mul_le_mul_of_nonneg_left hc hΔ.le
  rw [globalTwirlR_eq_regTwirlR_univ]
  linarith

end StrongKDesign

end
