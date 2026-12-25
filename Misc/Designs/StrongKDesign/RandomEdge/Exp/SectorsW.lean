import Misc.Designs.StrongKDesign.RandomEdge.Exp.Step1W
import Designs.Strong.Additive.HigherMoments.Criteria.Levels
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.SmallSystems

/-!
# The induction on `min(p, p')` for random gates drawn from `w`

Notation of `Misc/Designs/StrongKDesign/RandomEdge/Exp/Base.lean`: `w` a probability vector on `Edge n`,
`Φ = Σ_e w_e E_e`,
`E = haarCE`, `x(σ) = D(σ‖Eσ)`, `g_w(σ) = Σ_e w_e D(σ‖E_e σ)`; sector `(r + 1, r' + 1)`, `P = pairProj r r' α`,
`Z = pinch P`. The level step `LvlStepW … a T t` is `x(σ) ≤ a g_w(σ) + t + D(Zσ‖E Zσ)` at `σ = Φ^T ρ₀`.

One level: write `x_j = x(Φ^{T₀ + N₁ + j} ρ₀)`. Step 1 (`Drel_pinch_annChanW_le`) bounds `D(Zσ‖E Zσ) ≤ t/4` once
the lower sector `(r, r')` and the `Q` sector are within `t/4`, so the level step gives `x_j ≤ a g_j + t/2`; the
per-gate drop `x_{j+1} ≤ x_j − g_j` (`Drel_haarCE_avgGateCEw_le`) then gives
`x_{j+1} ≤ a (x_j − x_{j+1}) + t/2`. The start value is `x_0 ≤ log 2 + t/4` (`Rqc.Drel_le_log_two_add_pinch` and
Step 1), and `lvlRec_le` finishes after `lvlN a k θ` gates.

## Main results

* `secLeW_step_of_lvlStep`: one level;
* `secLeW_level`: level `m = min(p, p')` is within `4^m · midTmin k θ` after `T₀ + N₀ + m · lvlN a k θ` gates;
* **`aFwdLe_iidLawW_of_levels`**: the middle theorem `AFwdLe (iidLawW n q w (T₀ + b)) k θ` for
  `b ≥ N₀ + midJ k · lvlN a k θ`, from the ordinary and `Q` sectors and the level step.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {θ : ℝ}

/-- **One level** (random gates drawn from `w`). Sector `(r + 1, r' + 1)`, target `midTmin k θ ≤ t ≤ 1`. If from
time `T₀ + N₁` on the lower sector `(r, r')` and the `Q` sector are within `t/4` and the level step holds with rate
`a` and error `t/4`, then the sector is within `t` at every time `T₀ + N` with `N ≥ N₁ + lvlN a k θ`. -/
theorem secLeW_step_of_lvlStep {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {a : ℝ} (ha : 0 ≤ a)
    (hθ : 0 < θ) {r r' T₀ : ℕ} {t : ℝ} (ht : midTmin k θ ≤ t) (ht1 : t ≤ 1) {N₁ : ℕ}
    (hlow : ∀ s, N₁ ≤ s → SecLeW n q w r r' (T₀ + s) (t / 4))
    (hQ : ∀ s, N₁ ≤ s → QSecLeW n q w r r' (T₀ + s) (t / 4))
    (hcoh : ∀ s, N₁ ≤ s → LvlStepW n q w r r' a (T₀ + s) (t / 4))
    {N : ℕ} (hN : N₁ + lvlN a k θ ≤ N) : SecLeW n q w (r + 1) (r' + 1) (T₀ + N) t := by
  intro α _ _ ρ0 hρ0 hpd0
  have htm := midTmin_pos (k := k) hθ
  have ht0 : 0 < t := lt_of_lt_of_le htm ht
  have ht4 : (0 : ℝ) ≤ t / 4 := by linarith
  set σ : ℕ → Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
    fun j => annChanW (r + 1) (r' + 1) α w (T₀ + (N₁ + j)) ρ0 with hσ
  have hpd : ∀ j, (σ j).PosDef := fun j => posDef_annChanW _ _ α w hw0 hw1 _ hpd0
  have htrs : ∀ j, (σ j).trace.re = 1 := fun j => by
    rw [hσ]; dsimp only; rw [trace_annChanW _ _ α w hw1]; exact hρ0.2
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hEZ : ∀ X, haarCE (r + 1) (r' + 1) α (Rqc.pinch (pairProj r r' α) X) = haarCE (r + 1) (r' + 1) α X :=
    fun X => haarCE_pinch hPP hPc (pairCentral n q r r' α) X
  set x : ℕ → ℝ := fun j => Rqc.Drel (σ j) (haarCE (r + 1) (r' + 1) α (σ j)) with hxdef
  -- Step 1 at every time from `T₀ + N₁` on
  have hz : ∀ j, Rqc.Drel (Rqc.pinch (pairProj r r' α) (σ j))
      (haarCE (r + 1) (r' + 1) α (Rqc.pinch (pairProj r r' α) (σ j))) ≤ t / 4 := fun j =>
    Drel_pinch_annChanW_le hw0 hw1 ht4 (hlow (N₁ + j) (by omega)) (hQ (N₁ + j) (by omega)) α hρ0
  have hstep : ∀ j < N - N₁, x (j + 1) ≤ a * (x j - x (j + 1)) + t / 2 := by
    intro j _
    have hnext : σ (j + 1) = avgGateCEw (r + 1) (r' + 1) α w (σ j) := by
      simp only [hσ]
      rw [show T₀ + (N₁ + (j + 1)) = T₀ + (N₁ + j) + 1 by omega, annChanW_succ]
    have hdrop : x (j + 1) ≤ x j - gAvgW (r + 1) (r' + 1) α w (σ j) := by
      show Rqc.Drel (σ (j + 1)) (haarCE (r + 1) (r' + 1) α (σ (j + 1))) ≤ _
      rw [hnext]
      exact Drel_haarCE_avgGateCEw_le _ _ α w hw0 hw1 (hpd j) (htrs j)
    have hg := gAvgW_nonneg _ _ α w hw0 (hpd j) (htrs j)
    have hc : x j ≤ a * gAvgW (r + 1) (r' + 1) α w (σ j) + t / 4 +
        Rqc.Drel (Rqc.pinch (pairProj r r' α) (σ j))
          (haarCE (r + 1) (r' + 1) α (Rqc.pinch (pairProj r r' α) (σ j))) :=
      hcoh (N₁ + j) (by omega) α ρ0 hρ0 hpd0
    have hzj := hz j
    have hcm : a * gAvgW (r + 1) (r' + 1) α w (σ j) ≤ a * (x j - x (j + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    linarith
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd 0).posSemidef (hE.posDef (hpd 0)) (htrs 0)
    (by rw [hE.trace]; exact htrs 0)
  have hxI : x 0 ≤ Real.log 2 + t / 4 := by
    have h1 := Rqc.Drel_le_log_two_add_pinch hE hPh hPP hEZ (hpd 0) (htrs 0)
    have h2 := hz 0
    show Rqc.Drel (σ 0) (haarCE (r + 1) (r' + 1) α (σ 0)) ≤ Real.log 2 + t / 4
    linarith
  have hrec := lvlRec_le (k := k) ha hθ ht ht1 hx0 hxI (N := N - N₁) (by omega) hstep
  have hNN : T₀ + (N₁ + (N - N₁)) = T₀ + N := by omega
  have hxN : x (N - N₁) = Rqc.Drel (annChanW (r + 1) (r' + 1) α w (T₀ + N) ρ0)
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α w (T₀ + N) ρ0)) := by
    simp only [hxdef, hσ, hNN]
  rw [← hxN]
  exact hrec

/-- `4^m · midTmin k θ ≤ 2 θ²` for `m ≤ midJ k`. -/
theorem four_pow_mul_midTmin_le (hθ : 0 < θ) {m : ℕ} (hm : m ≤ midJ k) :
    4 ^ m * midTmin k θ ≤ 2 * θ ^ 2 := by
  have h4 : (4 : ℝ) ^ m ≤ 4 ^ midJ k := pow_le_pow_right₀ (by norm_num) hm
  have htm := midTmin_pos (k := k) hθ
  have e : (4 : ℝ) ^ midJ k * midTmin k θ = 2 * θ ^ 2 := by
    unfold midTmin midT
    field_simp
  calc (4 : ℝ) ^ m * midTmin k θ ≤ 4 ^ midJ k * midTmin k θ := mul_le_mul_of_nonneg_right h4 htm.le
    _ = 2 * θ ^ 2 := e

/-- **The induction on `m = min(p, p')`** (random gates drawn from `w`). Given the ordinary sectors (`hord`) and
the `Q` sectors (`hQ`) within `midTmin` from time `T₀ + N₀` on, and the level step with rate `a` and error
`midTmin` for every mixed sector from time `T₀ + N₀` on (`hcoh`): every sector with `min(p, p') = m`,
`p + p' ≤ k` is within `4^m · midTmin k θ` at every time `T₀ + s` with `s ≥ N₀ + m · lvlN a k θ`. -/
theorem secLeW_level {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {a : ℝ} (ha : 0 ≤ a)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {T₀ N₀ : ℕ}
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, N₀ ≤ s → SecLeW n q w p p' (T₀ + s) (midTmin k θ))
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s → QSecLeW n q w r r' (T₀ + s) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s → LvlStepW n q w r r' a (T₀ + s) (midTmin k θ)) :
    ∀ m p p', min p p' = m → p + p' ≤ k → ∀ s, N₀ + m * lvlN a k θ ≤ s →
      SecLeW n q w p p' (T₀ + s) (4 ^ m * midTmin k θ) := by
  intro m
  induction m with
  | zero =>
    intro p p' hm hpk s hs
    rw [pow_zero, one_mul]
    exact hord p p' (by omega) hpk s (by simpa using hs)
  | succ m ih =>
    intro p p' hm hpk s hs
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', p' = r' + 1 := ⟨p' - 1, by omega⟩
    have hmin : min r r' = m := by omega
    have htm := midTmin_pos (k := k) hθ
    have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have ht4 : 4 ^ (m + 1) * midTmin k θ / 4 = 4 ^ m * midTmin k θ := by rw [pow_succ]; ring
    have hle : midTmin k θ ≤ 4 ^ m * midTmin k θ := le_mul_of_one_le_left htm.le h4
    have hle' : midTmin k θ ≤ 4 ^ (m + 1) * midTmin k θ :=
      le_mul_of_one_le_left htm.le (one_le_pow₀ (by norm_num))
    have hmJ : m + 1 ≤ midJ k := by unfold midJ; omega
    have h1 : 4 ^ (m + 1) * midTmin k θ ≤ 1 := by
      have hT := midT_le_half hθ hθ2
      unfold midT at hT
      have := four_pow_mul_midTmin_le (k := k) hθ hmJ
      linarith
    have hs' : N₀ + m * lvlN a k θ + lvlN a k θ ≤ s := by
      rw [add_mul, one_mul] at hs
      omega
    refine secLeW_step_of_lvlStep hw0 hw1 ha hθ hle' h1 (N₁ := N₀ + m * lvlN a k θ) ?_ ?_ ?_ hs'
    · intro s' hs'
      rw [ht4]
      exact ih r r' hmin (by omega) s' hs'
    · intro s' hs'
      rw [ht4]
      exact (hQ r r' (by omega) s' (by omega)).mono hle
    · intro s' hs'
      rw [ht4]
      exact (hcoh r r' (by omega) s' (by omega)).mono hle

/-- **The middle theorem from its parts** (random gates drawn from `w`). Inputs as in `secLeW_level`; after
`T₀ + b` gates with `b ≥ N₀ + midJ k · lvlN a k θ`, the law `iidLawW n q w (T₀ + b)` satisfies `AFwdLe … k θ`. -/
theorem aFwdLe_iidLawW_of_levels {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {a : ℝ}
    (ha : 0 ≤ a) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {T₀ N₀ : ℕ}
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, N₀ ≤ s → SecLeW n q w p p' (T₀ + s) (midTmin k θ))
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s → QSecLeW n q w r r' (T₀ + s) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s → LvlStepW n q w r r' a (T₀ + s) (midTmin k θ))
    {b : ℕ} (hb : N₀ + midJ k * lvlN a k θ ≤ b) : AFwdLe (iidLawW n q w (T₀ + b)) k θ := by
  refine aFwdLe_iidLawW_of_secLeW hw0 hw1 hθ.le fun p p' hpk => ?_
  have hmJ : min p p' ≤ midJ k := by unfold midJ; omega
  have hNs : N₀ + min p p' * lvlN a k θ ≤ b := by
    have := Nat.mul_le_mul_right (lvlN a k θ) hmJ
    omega
  exact (secLeW_level hw0 hw1 ha hθ hθ2 hord hQ hcoh (min p p') p p' rfl hpk b hNs).mono
    (four_pow_mul_midTmin_le hθ hmJ)

end StrongKDesign

end
