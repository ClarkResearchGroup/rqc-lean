import Designs.Constants.Basic
import Designs.Constants.AnyGraphStatement

/-!
# Explicit constants of the middle theorem for arbitrary `g`-sweeps

The definitions are in `Results/ConstantsInternal.lean` and `AnyGraphStatement.lean`. They are the brickwork
constants of `BasicStatement.lean` at `L = n`, `D = 1`, except for the sweep factor
`arbPsweep q k g` (overlap `g` in place of `4D − 2`) and the extra comparison factor `2 arbK4` in the rates.

## Main results

* bridges `arbEll_eq`, `arbKblk_eq`, `arbLam_eq`, `etaArb_eq` to the brickwork constants at `L = n`, `D = 1`;
* `one_le_arbEll`, `two_mul_sq_le_pow_arbEll`, `arbLam_pos`, `etaArb_pos`, `etaArb_le_one`;
* `arbKblk_ge_four`, `arbK4_ge_four`, `arbPsweep_nonneg`, `arbA0_nonneg`, `arbA0_le_arbA`, `two_mul_arbA0_le_arbA`;
* the rate-generic counts `arbNordG`, `arbNqG`, `NarbG` (rate `a0` a variable), the `rfl` bridges `arbNord_eq_G`, `arbNq_eq_G`,
  `Narb_eq_G`, and `le_arbNordG`, `le_arbNqG`, `arbNordG_le_NarbG`, `arbNqG_le_NarbG`, `one_le_arbNordG`;
* `le_arbNord`, `le_arbNq`, `arbNord_le_Narb`, `arbNq_le_Narb`, `one_le_arbNord` (the case `a0 = arbA0`).
-/

noncomputable section

namespace StrongKDesign

section ArbArith

variable {n q k g : ℕ} {Δ θ : ℝ}

theorem arbEll_eq : arbEll n q k θ = midEll n 1 q k θ := by simp [arbEll, midEll]

theorem arbKblk_eq : arbKblk n q k Δ θ = midKblk n 1 q k Δ θ := by
  rw [arbKblk, midKblk, arbEll_eq]

theorem arbLam_eq : arbLam n q k θ = midLam n 1 q k θ := by simp [arbLam, midLam]

theorem etaArb_eq : etaArb n q k θ = etaMid n 1 q k θ := by simp [etaArb, etaMid]

theorem one_le_arbEll (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    1 ≤ arbEll n q k θ := by
  rw [arbEll_eq]
  exact one_le_midEll hq hk hn le_rfl hθ hθ2

theorem two_mul_sq_le_pow_arbEll (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    2 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ arbEll n q k θ := by
  rw [arbEll_eq]
  exact two_mul_sq_le_pow_midEll hq hk hn le_rfl hθ hθ2

theorem arbLam_pos (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    0 < arbLam n q k θ := by
  rw [arbLam_eq]
  exact midLam_pos hq hk hn le_rfl hθ hθ2

theorem arbKblk_ge_four (hq : 2 ≤ q) (hΔ : 0 < Δ) : 4 ≤ arbKblk n q k Δ θ := by
  rw [arbKblk_eq]
  exact midKblk_ge_four hq hΔ

theorem arbK4_ge_four (hq : 1 ≤ q) (hΔ : 0 < Δ) : 4 ≤ arbK4 q k Δ := by
  unfold arbK4
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ 16 * (k : ℝ) * Real.log q := mul_nonneg (by positivity) hlq
  have : 0 ≤ (2 * Real.log 4 + 16 * (k : ℝ) * Real.log q) / Δ := div_nonneg (by linarith) hΔ.le
  linarith

theorem arbPsweep_nonneg : 0 ≤ arbPsweep q k g := by
  unfold arbPsweep
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hkl : 0 ≤ 104 / 5 * (k : ℝ) * Real.log q := mul_nonneg (by positivity) hlq
  have h2 : (0 : ℝ) ≤ (g : ℝ) ^ 2 := by positivity
  exact mul_nonneg (by linarith) h2

theorem arbA0_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ arbA0 n q k g Δ θ := by
  unfold arbA0
  have h1 := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have h2 := arbK4_ge_four (k := k) (by omega : 1 ≤ q) hΔ
  have h3 := arbPsweep_nonneg (q := q) (k := k) (g := g)
  have : 0 ≤ 2 * arbKblk n q k Δ θ * arbK4 q k Δ := by positivity
  exact mul_nonneg this h3

theorem arbA0_le_arbA (hq : 2 ≤ q) (hΔ : 0 < Δ) : arbA0 n q k g Δ θ ≤ arbA n q k g Δ θ := by
  unfold arbA; linarith [arbA0_nonneg (n := n) (k := k) (g := g) (θ := θ) hq hΔ]

/-- `arbA = 2 arbA0` (an equality by definition, stated as the inequality the recursions use). -/
theorem two_mul_arbA0_le_arbA : 2 * arbA0 n q k g Δ θ ≤ arbA n q k g Δ θ := by
  unfold arbA; exact le_rfl

/-- `arbNord` with the rate `a0` as a variable: `⌈(1 + 2 a0) Λ⌉₊`. -/
def arbNordG (a0 : ℝ) (n q k : ℕ) (θ : ℝ) : ℕ := ⌈(1 + 2 * a0) * arbLam n q k θ⌉₊

/-- `arbNq` with the rate `a0` as a variable: `⌈(1 + a0) Λ⌉₊`. -/
def arbNqG (a0 : ℝ) (n q k : ℕ) (θ : ℝ) : ℕ := ⌈(1 + a0) * arbLam n q k θ⌉₊

/-- `Narb` with the rate `a0` as a variable: `arbNordG + midJ k · arbNqG`. -/
def NarbG (a0 : ℝ) (n q k : ℕ) (θ : ℝ) : ℕ := arbNordG a0 n q k θ + midJ k * arbNqG a0 n q k θ

theorem arbNord_eq_G : arbNord n q k g Δ θ = arbNordG (arbA0 n q k g Δ θ) n q k θ := rfl

theorem arbNq_eq_G : arbNq n q k g Δ θ = arbNqG (arbA0 n q k g Δ θ) n q k θ := rfl

theorem Narb_eq_G : Narb n q k g Δ θ = NarbG (arbA0 n q k g Δ θ) n q k θ := rfl

theorem le_arbNordG {a0 : ℝ} : (1 + 2 * a0) * arbLam n q k θ ≤ arbNordG a0 n q k θ := Nat.le_ceil _

theorem le_arbNqG {a0 : ℝ} : (1 + a0) * arbLam n q k θ ≤ arbNqG a0 n q k θ := Nat.le_ceil _

theorem arbNordG_le_NarbG {a0 : ℝ} : arbNordG a0 n q k θ ≤ NarbG a0 n q k θ := Nat.le_add_right _ _

theorem arbNqG_le_NarbG {a0 : ℝ} (hk : 2 ≤ k) : arbNqG a0 n q k θ ≤ NarbG a0 n q k θ := by
  unfold NarbG
  have hJ : 1 ≤ midJ k := by unfold midJ; omega
  have : arbNqG a0 n q k θ ≤ midJ k * arbNqG a0 n q k θ := Nat.le_mul_of_pos_left _ hJ
  omega

theorem one_le_arbNordG {a0 : ℝ} (ha0 : 0 ≤ a0) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) : 1 ≤ arbNordG a0 n q k θ := by
  have hL := arbLam_pos hq hk hn hθ hθ2
  exact Nat.ceil_pos.2 (mul_pos (by linarith) hL)

theorem le_arbNord : (1 + arbA n q k g Δ θ) * arbLam n q k θ ≤ arbNord n q k g Δ θ := Nat.le_ceil _

theorem le_arbNq : (1 + arbA0 n q k g Δ θ) * arbLam n q k θ ≤ arbNq n q k g Δ θ := Nat.le_ceil _

theorem arbNord_le_Narb : arbNord n q k g Δ θ ≤ Narb n q k g Δ θ := arbNordG_le_NarbG

theorem arbNq_le_Narb (hk : 2 ≤ k) : arbNq n q k g Δ θ ≤ Narb n q k g Δ θ := arbNqG_le_NarbG hk

theorem one_le_arbNord (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) : 1 ≤ arbNord n q k g Δ θ :=
  one_le_arbNordG (arbA0_nonneg hq hΔ) hq hk hn hθ hθ2

theorem etaArb_pos (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) : 0 < etaArb n q k θ := by
  rw [etaArb_eq]
  exact etaMid_pos hq hk hn hθ

theorem etaArb_le_one (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    etaArb n q k θ ≤ 1 := by
  unfold etaArb
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlq := half_le_log_q hq
  have hden : (1 : ℝ) ≤ 64 * 4 ^ k * (k : ℝ) ^ 3 * (n : ℝ) * Real.log q := by
    calc (1 : ℝ) ≤ 64 * 1 * 1 * 2 * (1 / 2) := by norm_num
      _ ≤ 64 * 4 ^ k * (k : ℝ) ^ 3 * (n : ℝ) * Real.log q := by gcongr
  have hθ4 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
  rw [div_le_one (by linarith)]
  linarith

end ArbArith

end StrongKDesign
