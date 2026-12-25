import Designs.KCopies.HilbertSchmidt.BlockSweeps
import Designs.KCopies.Averages.TotalVariation
import Designs.Graphs.TiledSweeps

/-!
# Small systems: consecutive sweeps by Hilbert–Schmidt contraction

One sweep contracts the Hilbert–Schmidt distance to the global twirl by `√(sweepRate g γ)`, a constant that does not
depend on `k`, with any reference. Converting to total variation costs `q^{3kn/2}`, so `C (k n + log(1/θ))` consecutive
sweeps suffice in every sector `p + p' ≤ k`. This is the part of the middle theorem used when `n` is small.

## Main results

* `hsN_tiled_sub_haarCE_le`: `N` distinct sweeps inside a gate list contract by `sweepRate g γ ^ N`;
* `tvLe_small_sweeps`: the total-variation bound `localErr q k n g γ N`;
* `aFwdLe_small_sweeps`: `AFwdLe` for a schedule and for the inverse law, gates before and after allowed;
* **`middleWinAt_small_sweeps`**: `MiddleWinAt` for blocks of `N ≥ N₀`, `N₀ ≤ C (k n + log(1/θ))`, sweeps.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g N : ℕ} {γ θ : ℝ} {p p' : ℕ}

/-- A gate list does not increase the Hilbert–Schmidt norm. -/
theorem hsN_chanList_le_hsN (α : Type*) [Fintype α] [DecidableEq α] (l : List (Edge n))
    (Z : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : hsN (chanList p p' α l Z) ≤ hsN Z := by
  induction l generalizing Z with
  | nil => simp
  | cons e l ih =>
    rw [chanList_cons]
    exact (ih _).trans (hsN_map_le (isCondExp_gateCE p p' α e) Z)

/-- **Contraction of consecutive sweeps**, which may differ: `‖(chanList B − E) X‖² ≤ sweepRate g γ ^ N ‖X‖²`. -/
theorem hsN_sweepList_sub_haarCE_le (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hg : 1 ≤ g) (hn : 2 ≤ n) (α : Type*) [Fintype α] [DecidableEq α]
    (Ts : List (List (Edge n))) (hT : ∀ T ∈ Ts, IsGSweep g T)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (chanList p p' α Ts.flatten X - haarCE p p' α X) ≤ sweepRate g γ ^ Ts.length * hsN X := by
  have hr0 : 0 ≤ sweepRate g γ := sweepRate_nonneg g γ
  induction Ts using List.reverseRecOn with
  | nil => simpa using hsN_sub_map_le (isCondExp_haarCE p p' α) X
  | append_singleton Ts T ih =>
    rw [List.flatten_append, List.flatten_singleton, chanList_append, List.length_append,
      List.length_singleton]
    set Y := chanList p p' α Ts.flatten X with hY
    have hE : haarCE p p' α Y = haarCE p p' α X := by rw [hY, haarCE_chanList]
    have hW : haarCE p p' α (Y - haarCE p p' α Y) = 0 := by
      rw [map_sub, (isCondExp_haarCE (q := q) p p' α).idem, sub_self]
    have h1 := hsN_chanList_le_of_haarCE_eq_zero p p' α hγ hgap hr hpk hg hn
      (hT T (List.mem_append_right _ (List.mem_singleton_self _))) hW
    have h2 := ih fun T' hT' => hT T' (List.mem_append_left _ hT')
    rw [← hE] at h2
    have h3 : chanList p p' α T Y - haarCE p p' α X =
        chanList p p' α T (Y - haarCE p p' α Y) := by
      rw [map_sub, chanList_haarCE, hE]
    rw [h3, pow_succ, mul_comm (sweepRate g γ ^ Ts.length)]
    calc _ ≤ sweepRate g γ * hsN (Y - haarCE p p' α Y) := h1
      _ ≤ sweepRate g γ * (sweepRate g γ ^ Ts.length * hsN X) := mul_le_mul_of_nonneg_left h2 hr0
      _ = _ := by ring

/-- `N` sweeps inside a gate list `x ++ B ++ y`: the whole list contracts by `sweepRate g γ ^ N`. -/
theorem hsN_tiled_sub_haarCE_le (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hg : 1 ≤ g) (hn : 2 ≤ n) (α : Type*) [Fintype α] [DecidableEq α]
    {x B y : List (Edge n)} (hB : Tiled N (IsGSweep g) B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (chanList p p' α (x ++ (B ++ y)) X - haarCE p p' α X) ≤ sweepRate g γ ^ N * hsN X := by
  obtain ⟨Bw, hBw, rfl⟩ := hB
  set Ts := List.ofFn Bw with hTs
  have hT : ∀ T ∈ Ts, IsGSweep g T := fun T hT => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hT
    exact hBw i
  set Y := chanList p p' α x X with hY
  have hE : haarCE p p' α Y = haarCE p p' α X := by rw [hY, haarCE_chanList]
  have h1 : chanList p p' α (x ++ (Ts.flatten ++ y)) X - haarCE p p' α X =
      chanList p p' α y (chanList p p' α Ts.flatten Y - haarCE p p' α Y) := by
    rw [map_sub, chanList_haarCE, hE, chanList_append, chanList_append]
  rw [h1]
  refine (hsN_chanList_le_hsN α y _).trans ?_
  have h2 := hsN_sweepList_sub_haarCE_le (q := q) (p := p) (p' := p') hγ hgap hr hpk hg hn α Ts hT Y
  have hlen : Ts.length = N := by simp [hTs]
  rw [hlen] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (hsN_chanList_le_hsN α x X) (pow_nonneg (sweepRate_nonneg g γ) N))

/-- **Total variation after `N` sweeps**, any reference: at most `localErr q k n g γ N = q^{3kn/2} λ^N`. -/
theorem tvLe_small_sweeps (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hg : 1 ≤ g) (hn : 2 ≤ n) {x B y : List (Edge n)} (hB : Tiled N (IsGSweep g) B)
    (α : Type) [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    TvLe (chanList p p' α (x ++ (B ++ y)) ρ) (haarCE p p' α ρ) (localErr q k n g γ N) := by
  intro Ω _ M hM hsum
  set l := x ++ (B ++ y) with hl
  set D₁ := chanList (q := q) p p' α l - haarCE p p' α with hD₁
  set D₂ := chanList (q := q) p p' (PReg n q p p') l - haarCE p p' (PReg n q p p') with hD₂
  have hnat : ∀ (V : Matrix α (PReg n q p p') ℂ)
      (Z : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ),
      D₁ (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * Z *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ) =
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * D₂ Z *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ := by
    intro V Z
    simp only [hD₁, hD₂, LinearMap.sub_apply, chanList_natural, haarCE_natural, Matrix.mul_sub, Matrix.sub_mul]
  have hhs : ∀ Z, hsN (D₂ Z) ≤ (localRate g γ ^ N) ^ 2 * hsN Z := by
    intro Z
    rw [localRate_pow_sq]
    exact hsN_tiled_sub_haarCE_le hγ hgap hr hpk hg hn (PReg n q p p') hB Z
  have htr : ∀ Z, (D₁ Z).trace = 0 := by
    intro Z
    simp only [hD₁, LinearMap.sub_apply, trace_sub, trace_chanList, (isCondExp_haarCE p p' α).trace, sub_self]
  have hmain := tv_le_of_natural D₁ D₂ (pow_nonneg (localRate_nonneg g γ) N) hnat hhs htr hρ Ω M hM hsum
  have hconv : ∀ o, |(M o * chanList p p' α l ρ).trace.re - (M o * haarCE p p' α ρ).trace.re| =
      |(M o * D₁ ρ).trace.re| := by
    intro o
    simp only [hD₁, LinearMap.sub_apply, Matrix.mul_sub, trace_sub, Complex.sub_re]
  simp only [hconv]
  refine hmain.trans ?_
  have hN := card_preg_le (b := n) hq hpk
  have hc0 : (0 : ℝ) ≤ Fintype.card (PReg n q p p') := Nat.cast_nonneg _
  have hlam : 0 ≤ localRate g γ ^ N := pow_nonneg (localRate_nonneg g γ) N
  unfold localErr
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt hN) hN hc0 (Real.sqrt_nonneg _)) hlam

/-- **The forward errors after `N` sweeps**, in every sector `p + p' ≤ k`: for a schedule containing `N` consecutive
sweeps, its law, and for a schedule whose reversal contains them, its inverse law. -/
theorem aFwdLe_small_sweeps (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hθ : 0 ≤ θ) (hN : localErr q k n g γ N ≤ θ) {L : ℕ} (S : Fin L → Edge n) {x B y : List (Edge n)}
    (hB : Tiled N (IsGSweep g) B) :
    (List.ofFn S = x ++ (B ++ y) → AFwdLe (lawAvg (q := q) S) k θ) ∧
      ((List.ofFn S).reverse = x ++ (B ++ y) → AFwdLe (lawInvAvg (q := q) S) k θ) := by
  have h00 : ∀ (l : List (Edge n)), EntropyLe n q 0 0 l θ := fun l =>
    secLe_two_sq_iff.mp (secLe_zero_zero hq l (by positivity))
  have htv : ∀ p p', 1 ≤ p + p' → p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet (PReg n q p p' × α) →
        TvLe (chanList p p' α (x ++ (B ++ y)) ρ) (haarCE p p' α ρ) θ := by
    intro p p' hr hpk α _ _ ρ hρ Ω _ M hM hsum
    exact (tvLe_small_sweeps hq hγ hgap hr hpk hg hn hB α hρ Ω M hM hsum).trans hN
  constructor
  · intro hS p p' hpk
    rcases Nat.eq_zero_or_pos (p + p') with h0 | hr
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := by omega
      exact parErrLe_lawAvg_of_Drel S 0 0 hθ (h00 _)
    · refine parErrLe_of_tvLe S p p' fun α _ _ ρ hρ => ?_
      rw [hS]
      exact htv p p' hr hpk α ρ hρ
  · intro hS p p' hpk
    rcases Nat.eq_zero_or_pos (p + p') with h0 | hr
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := by omega
      exact parErrLe_lawInvAvg_of_Drel S 0 0 hθ (h00 _)
    · refine parErrLe_inv_of_tvLe S p p' fun α _ _ ρ hρ => ?_
      rw [hS]
      exact htv p p' hr hpk α ρ hρ

/-- **The middle conclusion on a small system.** For all `q ≥ 2`, `g ≥ 1`, `γ > 0` there is `C > 0` such that for all
`k ≥ 2`, `n ≥ 2`, `0 < θ ≤ 1` and every `G` with `PathGapGe q k γ`, blocks of `N ≥ N₀` consecutive sweeps of `G`, with
`N₀ ≤ C (k n + log(1/θ))`, give `MiddleWinAt` with error `θ`, for any seed accuracy `η`. Connectedness of `G` is not
assumed: every sweep of `G` is a window. -/
theorem middleWinAt_small_sweeps (q g : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hg : 1 ≤ g) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)), 2 ≤ k → 2 ≤ n → 0 < θ → θ ≤ 1 →
      PathGapGe q k γ →
      ∃ N₀ : ℕ, (N₀ : ℝ) ≤ C * (k * n + Real.log (1 / θ)) ∧
        ∀ N, N₀ ≤ N → ∀ η : ℝ, MiddleWinAt n q k (Tiled N (GraphSweep G g)) θ 1 η := by
  have hq1 : 1 ≤ q := by omega
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  set r : ℝ := Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) with hr
  have hr0 : 0 < r := Real.log_pos (by
    have : 0 < γ ^ 2 / (2 * (g : ℝ) ^ 2) := by positivity
    linarith)
  set D : ℝ := (3 * Real.log q + 2) / r + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D, hD0, fun k n θ G hk hn hθ hθ1 hgap => ?_⟩
  set Λ := Real.log (1 / θ) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hθ]; linarith)
  have hkn : (1 : ℝ) ≤ k * n := by
    have h1 : 1 ≤ k * n := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast h1
  set Y : ℝ := (3 * k * n * Real.log q + 2 * Λ) / r with hY
  have hY0 : 0 ≤ Y := by positivity
  refine ⟨⌈Y⌉₊, ?_, fun N hN η => ?_⟩
  · have h1 := (Nat.ceil_lt_add_one hY0).le
    have h2 : Y ≤ (3 * Real.log q + 2) / r * (k * n + Λ) := by
      rw [hY, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hr0.le
      nlinarith [mul_nonneg hlq.le hΛ0]
    have e : D * (k * n + Λ) = (3 * Real.log q + 2) / r * (k * n + Λ) + (k * n + Λ) := by
      rw [hD]; ring
    linarith
  · have herr : localErr q k n g γ N ≤ θ :=
      localErr_le_of_sweeps hq1 hγ hg hθ ((Nat.le_ceil Y).trans (by exact_mod_cast hN))
    intro a b W T _ hT
    have hIs : ∀ B : List (Edge n), Tiled N (GraphSweep G g) B → Tiled N (IsGSweep g) B :=
      fun B hB => hB.mono (Pw' := IsGSweep g) fun _ h => h.1.1
    obtain ⟨x, B, y, hB, hl⟩ := hasWindowsL_one_tiled.1 ((hasWindows_iff T 1 _).1 hT)
    constructor
    · refine (aFwdLe_small_sweeps hq1 hγ hgap hg hn hθ.le herr (cat W T) (x := List.ofFn W ++ x) (y := y)
        (hIs B hB)).1 ?_
      rw [show List.ofFn (cat W T) = List.ofFn W ++ List.ofFn T from List.ofFn_fin_append W T, hl,
        List.append_assoc]
    · have hrev : Tiled N (GraphSweep G g) B.reverse :=
        tiled_reverse (Pw := GraphSweep G g) (fun _ h => graphSweep_reverse h) hB
      refine (aFwdLe_small_sweeps hq1 hγ hgap hg hn hθ.le herr (cat T W)
        (x := (List.ofFn W).reverse ++ y.reverse) (y := x.reverse) (hIs _ hrev)).2 ?_
      rw [show List.ofFn (cat T W) = List.ofFn T ++ List.ofFn W from List.ofFn_fin_append T W, hl]
      simp only [List.reverse_append, List.append_assoc]

end StrongKDesign

end
