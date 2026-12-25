import Misc.Designs.StrongKDesign.BlockMiddle.Sectors
import Designs.KCopies.Pairs.PairBridge
import Designs.Strong.Additive.HigherMoments.Criteria.ReversedCircuit
import Misc.Designs.StrongKDesign.BlockMiddle.GlueChain
import Designs.KCopies.Step4PairsAreRare.TwoDesign

/-!
# The block middle theorem

Plan `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, section 2 and work package 7. A seed `W` with `m(ν_W) ≤ v`,
`v = bmV n k θ = θ² / (128 k⁴ n)`, followed by the two block layers of a tile tree with tiles of at least `ℓ` sites,
`q^{−ℓ} ≤ v`, and block circuits of local accuracy `δ = θ / (4 (k + 1) n)`, is a `θ`-approximate forward `k`-design
in every sector (`blockMiddle_tv`), and so is the inverse law of the mirrored schedule (`blockMiddle_tv_inv`).

## Error budget (half norm)

With `t ≤ n` tiles, `c = glueC q k ℓ^{t−1} ≤ exp(θ²/(32k²))`, `τ = 4k²v` (local pair weight), `ζ = 2k²v`:
* ordinary sectors: `t δ + (c − 1)`; the sector without a global pair: `t (δ + τ + ζ) + (c² − 1) + (τ + ζ)`;
  both `≤ θ/4`;
* every level of the induction on `min(p, p') ≤ k` adds `2δ + √τ`, and `k (2δ + √τ) ≤ θ/4 + θ/8`.

## Main results

* `blockMiddle_tvLe`: the total-variation bound in every sector, for every reference and state;
* **`blockMiddle_tv`**: `AFwdLe (lawAvg (cat W (L₁.flatMap circ ++ L₂.flatMap circ).get)) k θ`;
* **`blockMiddle_tv_inv`**: `AFwdLe (lawInvAvg (cat (L₁.flatMap circ ++ L₂.flatMap circ).get W)) k θ`, given the
  local accuracy of the reversed block circuits.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `e^x − 1 ≤ 2x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_sub_one_le_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x - 1 ≤ 2 * x := by
  have he : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos x
  have h2 : Real.exp x * (1 - x) ≤ 1 := by
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left he hE.le
      _ = 1 := hprod
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_right hc hpos]

variable {n q k : ℕ}

/-! ## The induction on `min(p, p')` -/

/-- **Every sector from the ordinary and `Q` sectors.** If every ordinary sector and every `Q`-supported input of a
mixed sector is within `e₀`, and every level of the induction costs at most `inc ≥ 2δ + √τ`, then the sector
`(p, p')` is within `e₀ + min(p, p') · inc`. -/
theorem tvLe_induction (hq : 1 ≤ q) {κ : Type*} (circ : κ → List (Edge n)) (block : κ → Finset (Fin n))
    {δ τ e₀ inc : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hinc : 2 * δ + √τ ≤ inc)
    (hloc : ∀ i, LocalApprox q k (block i) (circ i) δ) (lW : List (Edge n)) (i₁ : κ) (rest : List κ)
    (hw : ∀ r r' : ℕ, r + 1 + (r' + 1) ≤ k → PairWeightLe n q r r' (block i₁) lW τ)
    (hOrd : ∀ p p' : ℕ, (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet _ →
      TvLe (chanList p p' α (lW ++ (i₁ :: rest).flatMap circ) ρ) (haarCE p p' α ρ) e₀)
    (hQs : ∀ r r' : ℕ, r + 1 + (r' + 1) ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (σ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
      σ₀ ∈ Rqc.stateSet _ → (1 - pairProj (n := n) (q := q) r r' α) * σ₀ = σ₀ →
      TvLe (chanList (r + 1) (r' + 1) α (lW ++ (i₁ :: rest).flatMap circ) σ₀) (haarCE (r + 1) (r' + 1) α σ₀) e₀) :
    ∀ p p' : ℕ, p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet _ →
      TvLe (chanList p p' α (lW ++ (i₁ :: rest).flatMap circ) ρ) (haarCE p p' α ρ)
        (e₀ + (min p p' : ℕ) * inc) := by
  have hinc0 : 0 ≤ inc := by linarith [Real.sqrt_nonneg τ]
  intro p
  induction p with
  | zero =>
    intro p' hpk α _ _ ρ hρ
    refine (hOrd 0 p' (Or.inl rfl) hpk α ρ hρ).mono ?_
    simp
  | succ r ih =>
    intro p' hpk α _ _ ρ hρ
    cases p' with
    | zero =>
      refine (hOrd (r + 1) 0 (Or.inr rfl) hpk α ρ hρ).mono ?_
      simp
    | succ r' =>
      have hstep := tvLe_mixed_step α hq hpk circ block hτ hloc lW i₁ rest (hw r r' hpk)
        (fun β _ _ ρ hρ => ih r' (by omega) β ρ hρ) (hQs r r' hpk α) hρ
      refine hstep.mono ?_
      rw [Nat.succ_min_succ, Nat.cast_succ]
      have hm : 0 ≤ ((min r r' : ℕ) : ℝ) * inc := mul_nonneg (Nat.cast_nonneg _) hinc0
      rw [max_eq_left (by linarith : e₀ ≤ e₀ + ((min r r' : ℕ) : ℝ) * inc)]
      linarith

/-! ## Constants -/

section Const

variable {θ : ℝ}

theorem bmV_pos (hk : 1 ≤ k) (hn : 1 ≤ n) (hθ : 0 < θ) : 0 < bmV n k θ := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [bmV]; positivity

/-- `k² n v = θ² / (128 k²)`. -/
theorem sq_mul_bmV (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (k : ℝ) ^ 2 * n * bmV n k θ = θ ^ 2 / (128 * (k : ℝ) ^ 2) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [bmV]; field_simp

/-- The tile scale is large: `1024 k⁴ ≤ q^ℓ`. -/
theorem qpow_ge_of_bmV (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {q ℓ : ℕ} (hq : 1 ≤ q)
    (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ) : (1024 : ℝ) * (k : ℝ) ^ 4 ≤ (q : ℝ) ^ ℓ := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hqℓpos : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos (by exact_mod_cast hq) ℓ
  have h1 : 1 ≤ bmV n k θ * (q : ℝ) ^ ℓ := by
    have := mul_le_mul_of_nonneg_right hqℓ hqℓpos.le
    rwa [inv_mul_cancel₀ hqℓpos.ne'] at this
  have h3 : (1024 * (k : ℝ) ^ 4) * bmV n k θ ≤ 1 := by
    rw [bmV, mul_div_assoc', div_le_one (by positivity)]
    have hθ1 : θ ^ 2 ≤ 1 / 4 := by nlinarith
    have hk4 : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
    nlinarith
  have hv := bmV_pos (θ := θ) hk (by omega) hθ
  nlinarith

theorem two_sq_le_qpow (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {q ℓ : ℕ} (hq : 1 ≤ q)
    (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ) : 2 * k ^ 2 ≤ q ^ ℓ := by
  have h := qpow_ge_of_bmV hk hn hθ hθ2 hq hqℓ
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : (2 * k ^ 2 : ℝ) ≤ (q : ℝ) ^ ℓ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hkR 2]
  exact_mod_cast this

theorem inv_sq_qpow_le_bmV {q ℓ m : ℕ} (hq : 1 ≤ q) (hm : ℓ ≤ m) (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ) :
    1 / ((q : ℝ) ^ m) ^ 2 ≤ bmV n k θ := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqℓpos : (0 : ℝ) < (q : ℝ) ^ ℓ := by positivity
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ hqR
  have h0 : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ m := pow_le_pow_right₀ hqR hm
  have h2 : 1 / ((q : ℝ) ^ m) ^ 2 ≤ ((q : ℝ) ^ ℓ)⁻¹ := by
    rw [one_div, inv_le_inv₀ (by positivity) hqℓpos]
    nlinarith
  exact h2.trans hqℓ

theorem mul_le_sq_of_add_le {r r' : ℕ} (hrk : r + 1 + (r' + 1) ≤ k) :
    ((r : ℝ) + 1) * ((r' : ℝ) + 1) ≤ (k : ℝ) ^ 2 := by
  have : ((r : ℝ) + 1) + ((r' : ℝ) + 1) ≤ k := by exact_mod_cast hrk
  nlinarith

theorem pairAlpha_half_of_bmV (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {q ℓ m r r' : ℕ}
    (hq : 1 ≤ q) (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ) (hm : ℓ ≤ m) (hrk : r + 1 + (r' + 1) ≤ k) :
    1 / 2 ≤ pairAlpha (q ^ m) (r + 1) (r' + 1) := by
  have h := (two_sq_le_qpow hk hn hθ hθ2 hq hqℓ).trans (Nat.pow_le_pow_right hq hm)
  exact pairAlpha_ge_half ((by nlinarith : 2 * (r + 1 + (r' + 1)) ≤ 2 * k ^ 2).trans h)

theorem pairZeta_le_bmV (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {q ℓ m r r' : ℕ}
    (hq : 1 ≤ q) (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ) (hm : ℓ ≤ m) (hrk : r + 1 + (r' + 1) ≤ k) :
    pairZeta (q ^ m) (r + 1) (r' + 1) ≤ 2 * (k : ℝ) ^ 2 * bmV n k θ := by
  have h := (two_sq_le_qpow hk hn hθ hθ2 hq hqℓ).trans (Nat.pow_le_pow_right hq hm)
  have h1 := pairZeta_le (h := q ^ m) (p := r + 1) (p' := r' + 1)
    ((by nlinarith : 2 * (r + 1 + (r' + 1)) ≤ 2 * k ^ 2).trans h) (pow_pos (by omega) m)
  have h2 := inv_sq_qpow_le_bmV (n := n) (k := k) (θ := θ) hq hm hqℓ
  have h3 := mul_le_sq_of_add_le hrk
  push_cast at h1
  have e : 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) / ((q : ℝ) ^ m) ^ 2 =
      2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (1 / ((q : ℝ) ^ m) ^ 2) := by ring
  calc _ ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) / ((q : ℝ) ^ m) ^ 2 := h1
    _ = _ := e
    _ ≤ 2 * (k : ℝ) ^ 2 * bmV n k θ := mul_le_mul (by linarith) h2 (by positivity) (by positivity)

/-- The local pair weight after the seed and any edge list: `τ = 4 k² v`. -/
theorem pairWeightLe_bmV (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {ℓ : ℕ}
    (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ) {a : ℕ} (W : Fin a → Edge n) (hW : MErrLe (q := q) W (bmV n k θ))
    {r r' : ℕ} (hrk : r + 1 + (r' + 1) ≤ k) (l' : List (Edge n)) (B : Finset (Fin n)) (hB : ℓ ≤ B.card) :
    PairWeightLe n q r r' B (List.ofFn W ++ l') (4 * (k : ℝ) ^ 2 * bmV n k θ) := by
  have hα := pairAlpha_half_of_bmV hk hn hθ hθ2 (by omega) hqℓ hB hrk
  have h1 := pairWeightLe_of_parErrLe (r := r) (r' := r') hq (by omega) B (cat W l'.get)
    (mErrLe_cat_right W l'.get hW).1 (by linarith)
  rw [List.ofFn_fin_append, List.ofFn_get] at h1
  refine h1.mono ?_
  have hinv : (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hv := bmV_pos (θ := θ) hk (by omega : 1 ≤ n) hθ
  have h2 : 1 / ((q : ℝ) ^ B.card) ^ 2 + bmV n k θ ≤ 2 * bmV n k θ := by
    linarith [inv_sq_qpow_le_bmV (n := n) (k := k) (θ := θ) (by omega : 1 ≤ q) hB hqℓ]
  have h3 := mul_le_sq_of_add_le hrk
  have h4 : 0 ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + bmV n k θ := by positivity
  calc (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ *
        (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + bmV n k θ))
      ≤ 2 * ((k : ℝ) ^ 2 * (2 * bmV n k θ)) :=
        mul_le_mul hinv (mul_le_mul h3 h2 h4 (by positivity)) (by positivity) (by norm_num)
    _ = 4 * (k : ℝ) ^ 2 * bmV n k θ := by ring

/-- **The error budget.** With `t ≤ n`, `c = glueC q k ℓ^{t−1}`, `δ = θ/(4(k+1)n)`, `τ = 4k²v`, `ζ = 2k²v`:
`t (δ + τ + ζ) + (c² − 1) + (τ + ζ) + k (2δ + √τ) ≤ θ`. -/
theorem blockMiddle_budget (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {q ℓ t : ℕ} (hq : 1 ≤ q)
    (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ) (htn : t ≤ n) :
    t * (θ / (4 * (k + 1) * n) + (4 * (k : ℝ) ^ 2 * bmV n k θ + 2 * (k : ℝ) ^ 2 * bmV n k θ)) +
        ((glueC q k ℓ ^ (t - 1)) ^ 2 - 1) + (4 * (k : ℝ) ^ 2 * bmV n k θ + 2 * (k : ℝ) ^ 2 * bmV n k θ) +
      k * (2 * (θ / (4 * (k + 1) * n)) + √(4 * (k : ℝ) ^ 2 * bmV n k θ)) ≤ θ := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have htnR : (t : ℝ) ≤ n := by exact_mod_cast htn
  have hv := bmV_pos (θ := θ) hk (by omega : 1 ≤ n) hθ
  have hkv := sq_mul_bmV (θ := θ) hk (by omega : 1 ≤ n)
  have hqℓpos : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos (by exact_mod_cast hq) ℓ
  generalize bmV n k θ = v at hv hkv hqℓ
  have hδ0 : 0 ≤ θ / (4 * (k + 1) * n) := by positivity
  -- `c² − 1 ≤ θ/16`
  have hy : 2 * (((t - 1 : ℕ) : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ)) ≤ θ ^ 2 / (16 * (k : ℝ) ^ 2) := by
    have h1 : ((t - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le _ _).trans htn
    have h2 : 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ ≤ 4 * (k : ℝ) ^ 2 * v := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hqℓ (by positivity)
    have h3 : ((t - 1 : ℕ) : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ) ≤ n * (4 * (k : ℝ) ^ 2 * v) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (n : ℝ) * (4 * (k : ℝ) ^ 2 * v) = 4 * (θ ^ 2 / (128 * (k : ℝ) ^ 2)) := by
      rw [← hkv]; ring
    have h5 : 2 * (4 * (θ ^ 2 / (128 * (k : ℝ) ^ 2))) = θ ^ 2 / (16 * (k : ℝ) ^ 2) := by field_simp; ring
    linarith
  have hθk : θ ^ 2 / (16 * (k : ℝ) ^ 2) ≤ θ / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : θ ^ 2 * 32 ≤ θ * 16 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hkR 2)
      (by positivity : (0 : ℝ) ≤ θ * 16)]
  have hc2 : (glueC q k ℓ ^ (t - 1)) ^ 2 - 1 ≤ θ / 16 := by
    have hce : (glueC q k ℓ ^ (t - 1)) ^ 2 = Real.exp (2 * (((t - 1 : ℕ) : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ))) := by
      rw [glueC, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      push_cast; ring_nf
    have h0 : 0 ≤ 2 * (((t - 1 : ℕ) : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ)) := by positivity
    rw [hce]
    have := exp_sub_one_le_two_mul h0 (by linarith)
    linarith
  -- the local term
  have htδ : (t : ℝ) * (θ / (4 * (k + 1) * n)) ≤ θ / 8 := by
    have h1 : (t : ℝ) * (θ / (4 * (k + 1) * n)) ≤ n * (θ / (4 * (k + 1) * n)) :=
      mul_le_mul_of_nonneg_right htnR hδ0
    have h2 : (n : ℝ) * (θ / (4 * (k + 1) * n)) = θ / (4 * (k + 1)) := by field_simp
    have h3 : θ / (4 * ((k : ℝ) + 1)) ≤ θ / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  -- the pair and zeta terms
  have hτζ : ((t : ℝ) + 1) * (4 * (k : ℝ) ^ 2 * v + 2 * (k : ℝ) ^ 2 * v) ≤ θ / 16 := by
    have h1 : ((t : ℝ) + 1) * (4 * (k : ℝ) ^ 2 * v + 2 * (k : ℝ) ^ 2 * v) ≤
        (2 * n) * (4 * (k : ℝ) ^ 2 * v + 2 * (k : ℝ) ^ 2 * v) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (2 * (n : ℝ)) * (4 * (k : ℝ) ^ 2 * v + 2 * (k : ℝ) ^ 2 * v) = 12 * ((k : ℝ) ^ 2 * n * v) := by ring
    rw [h2, hkv] at h1
    have h3 : 12 * (θ ^ 2 / (128 * (k : ℝ) ^ 2)) = 3 / 2 * (θ ^ 2 / (16 * (k : ℝ) ^ 2)) := by field_simp; ring
    linarith
  -- the increment
  have hτk : 4 * (k : ℝ) ^ 2 * v ≤ (θ / (8 * k)) ^ 2 := by
    have h1 : 4 * (k : ℝ) ^ 2 * v * n = 4 * (θ ^ 2 / (128 * (k : ℝ) ^ 2)) := by rw [← hkv]; ring
    have h2 : (θ / (8 * k)) ^ 2 * 2 = 4 * (θ ^ 2 / (128 * (k : ℝ) ^ 2)) := by field_simp; ring
    have h4 : 4 * (k : ℝ) ^ 2 * v * 2 ≤ 4 * (k : ℝ) ^ 2 * v * n :=
      mul_le_mul_of_nonneg_left hnR (by positivity)
    nlinarith
  have hsq : √(4 * (k : ℝ) ^ 2 * v) ≤ θ / (8 * k) := by
    calc √(4 * (k : ℝ) ^ 2 * v) ≤ √((θ / (8 * k)) ^ 2) := Real.sqrt_le_sqrt hτk
      _ = θ / (8 * k) := Real.sqrt_sq (by positivity)
  have hkinc1 : (k : ℝ) * (2 * (θ / (4 * (k + 1) * n))) ≤ θ / 4 := by
    have e : (k : ℝ) * (2 * (θ / (4 * (k + 1) * n))) = θ / 2 * (k / ((k + 1) * n)) := by field_simp; ring
    rw [e]
    have h2 : (k : ℝ) / ((k + 1) * n) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith
  have hkinc2 : (k : ℝ) * √(4 * (k : ℝ) ^ 2 * v) ≤ θ / 8 := by
    calc (k : ℝ) * √(4 * (k : ℝ) ^ 2 * v) ≤ k * (θ / (8 * k)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = θ / 8 := by field_simp
  have hsplit : (t : ℝ) * (θ / (4 * (k + 1) * n) + (4 * (k : ℝ) ^ 2 * v + 2 * (k : ℝ) ^ 2 * v)) +
      (4 * (k : ℝ) ^ 2 * v + 2 * (k : ℝ) ^ 2 * v) =
      (t : ℝ) * (θ / (4 * (k + 1) * n)) + ((t : ℝ) + 1) * (4 * (k : ℝ) ^ 2 * v + 2 * (k : ℝ) ^ 2 * v) := by ring
  have hk2 : (k : ℝ) * (2 * (θ / (4 * (k + 1) * n)) + √(4 * (k : ℝ) ^ 2 * v)) =
      (k : ℝ) * (2 * (θ / (4 * (k + 1) * n))) + (k : ℝ) * √(4 * (k : ℝ) ^ 2 * v) := by ring
  linarith

end Const

/-! ## The block middle theorem -/

/-- **The block middle in total variation, every sector.** -/
theorem blockMiddle_tvLe (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (C : TileTree n) (ℓ : ℕ) (hℓ : ∀ i, ℓ ≤ (C.tile i).card) (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ)
    (circ : Fin C.t → List (Edge n))
    (hloc : ∀ i, LocalApprox q k (C.block i) (circ i) (θ / (4 * (k + 1) * n)))
    (b : Bool) (L₁ L₂ : List (Fin C.t))
    (h₁ : L₁.Perm ((List.finRange C.t).filter fun i => C.layer i = b))
    (h₂ : L₂.Perm ((List.finRange C.t).filter fun i => C.layer i = !b))
    {a : ℕ} (W : Fin a → Edge n) (hW : MErrLe (q := q) W (bmV n k θ)) {p p' : ℕ} (hpk : p + p' ≤ k)
    (α : Type) [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    TvLe (chanList p p' α (List.ofFn W ++ (L₁ ++ L₂).flatMap circ) ρ) (haarCE p p' α ρ) θ := by
  have h2r := two_sq_le_qpow hk hn hθ hθ2 (by omega) hqℓ
  have hℓ1 : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · rw [h0, pow_zero] at h2r; nlinarith
    · exact h0
  have htn : C.t ≤ n := C.t_le fun i => hℓ1.trans (hℓ i)
  have hℓn : ℓ ≤ n := (hℓ ⟨0, C.t_pos⟩).trans (by simpa using Finset.card_le_univ (C.tile ⟨0, C.t_pos⟩))
  have hv := bmV_pos (θ := θ) hk (by omega : 1 ≤ n) hθ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδ0 : 0 ≤ θ / (4 * (k + 1) * n) := by positivity
  have hτ0 : 0 ≤ 4 * (k : ℝ) ^ 2 * bmV n k θ := by positivity
  have hζ1 : 2 * (k : ℝ) ^ 2 * bmV n k θ < 1 := by
    have h1 := sq_mul_bmV (θ := θ) hk (by omega : 1 ≤ n)
    have h2 : θ ^ 2 / (128 * (k : ℝ) ^ 2) ≤ 1 / 512 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
      nlinarith
    have h3 : (k : ℝ) ^ 2 * bmV n k θ ≤ (k : ℝ) ^ 2 * n * bmV n k θ := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [mul_pos (pow_pos hkR 2) hv]
    nlinarith
  obtain ⟨i₁, rest, hLs⟩ : ∃ i₁ rest, L₁ ++ L₂ = i₁ :: rest := by
    have hlen := C.length_layers b h₁ h₂
    cases hL : L₁ ++ L₂ with
    | nil => rw [hL] at hlen; simp at hlen; exact absurd hlen.symm C.t_pos.ne'
    | cons i₁ rest => exact ⟨i₁, rest, rfl⟩
  have hOrd := fun p p' (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (hρ : ρ ∈ Rqc.stateSet _) =>
    tvLe_ordinary C circ (by omega) hs hpk h2r hℓ hloc b L₁ L₂ h₁ h₂ (List.ofFn W) α hρ
  have hQs := fun r r' (hrk : r + 1 + (r' + 1) ≤ k) (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (σ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)
      (hσ₀ : σ₀ ∈ Rqc.stateSet _) (hQ : (1 - pairProj (n := n) (q := q) r r' α) * σ₀ = σ₀) =>
    tvLe_qsector C circ (by omega) hrk h2r hℓ hℓn hloc b L₁ L₂ h₁ h₂ (List.ofFn W)
      (fun B hB => by linarith [pairAlpha_half_of_bmV hk hn hθ hθ2 (by omega) hqℓ hB hrk])
      (fun B hB => pairZeta_le_bmV hk hn hθ hθ2 (by omega) hqℓ hB hrk) hζ1
      (pairWeightLe_bmV hq hk hn hθ hθ2 hqℓ W hW hrk) α hσ₀ hQ
  rw [hLs] at hOrd hQs ⊢
  set e₀ : ℝ := C.t * (θ / (4 * (k + 1) * n) + (4 * (k : ℝ) ^ 2 * bmV n k θ + 2 * (k : ℝ) ^ 2 * bmV n k θ)) +
    ((glueC q k ℓ ^ (C.t - 1)) ^ 2 - 1) + (4 * (k : ℝ) ^ 2 * bmV n k θ + 2 * (k : ℝ) ^ 2 * bmV n k θ) with he₀
  have hc1 : 1 ≤ glueC q k ℓ ^ (C.t - 1) := one_le_pow₀ (one_le_glueC q k ℓ)
  have hOrd' : ∀ p p' : ℕ, (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet _ →
      TvLe (chanList p p' α (List.ofFn W ++ (i₁ :: rest).flatMap circ) ρ) (haarCE p p' α ρ) e₀ := by
    intro p p' hs hpk α _ _ ρ hρ
    refine (hOrd p p' hs hpk α inferInstance inferInstance ρ hρ).mono ?_
    have h1 : glueC q k ℓ ^ (C.t - 1) - 1 ≤ (glueC q k ℓ ^ (C.t - 1)) ^ 2 - 1 := by nlinarith
    have h3 : 0 ≤ 4 * (k : ℝ) ^ 2 * bmV n k θ + 2 * (k : ℝ) ^ 2 * bmV n k θ := by positivity
    have h2 : (C.t : ℝ) * (θ / (4 * (k + 1) * n)) ≤
        C.t * (θ / (4 * (k + 1) * n) + (4 * (k : ℝ) ^ 2 * bmV n k θ + 2 * (k : ℝ) ^ 2 * bmV n k θ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h3) (Nat.cast_nonneg _)
    rw [he₀]; linarith
  have hmain := tvLe_induction (by omega) circ C.block hδ0 hτ0 le_rfl hloc (List.ofFn W) i₁ rest
    (fun r r' hrk => by
      have := pairWeightLe_bmV hq hk hn hθ hθ2 hqℓ W hW hrk [] (C.block i₁) (C.card_block_ge hℓ i₁)
      rwa [List.append_nil] at this)
    hOrd' (fun r r' hrk α _ _ σ₀ hσ₀ hQ => (hQs r r' hrk α inferInstance inferInstance σ₀ hσ₀ hQ))
    p p' hpk α ρ hρ
  refine hmain.mono ?_
  have hmk : ((min p p' : ℕ) : ℝ) ≤ k := by exact_mod_cast (min_le_left p p').trans (by omega)
  have hinc0 : 0 ≤ 2 * (θ / (4 * (k + 1) * n)) + √(4 * (k : ℝ) ^ 2 * bmV n k θ) := by positivity
  have hb := blockMiddle_budget hk hn hθ hθ2 (by omega : 1 ≤ q) hqℓ htn
  have := mul_le_mul_of_nonneg_right hmk hinc0
  rw [he₀]
  linarith

/-- **The block middle theorem** (forward law). -/
theorem blockMiddle_tv (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (C : TileTree n) (ℓ : ℕ) (hℓ : ∀ i, ℓ ≤ (C.tile i).card) (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ)
    (circ : Fin C.t → List (Edge n))
    (hloc : ∀ i, LocalApprox q k (C.block i) (circ i) (θ / (4 * (k + 1) * n)))
    (b : Bool) (L₁ L₂ : List (Fin C.t))
    (h₁ : L₁.Perm ((List.finRange C.t).filter fun i => C.layer i = b))
    (h₂ : L₂.Perm ((List.finRange C.t).filter fun i => C.layer i = !b))
    {a : ℕ} (W : Fin a → Edge n) (hW : MErrLe (q := q) W (bmV n k θ)) :
    AFwdLe (lawAvg (q := q) (cat W (L₁.flatMap circ ++ L₂.flatMap circ).get)) k θ := by
  intro p p' hpk
  refine parErrLe_of_tvLe _ p p' fun α _ _ ρ hρ => ?_
  rw [List.ofFn_fin_append, List.ofFn_get, ← List.flatMap_append]
  exact blockMiddle_tvLe hq hk hn hθ hθ2 C ℓ hℓ hqℓ circ hloc b L₁ L₂ h₁ h₂ W hW hpk α hρ

/-- **The block middle theorem, mirror form**: the inverse law of the schedule `T` then `W`
(`T = L₁.flatMap circ ++ L₂.flatMap circ`), given the local accuracy of the reversed block circuits. -/
theorem blockMiddle_tv_inv (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (C : TileTree n) (ℓ : ℕ) (hℓ : ∀ i, ℓ ≤ (C.tile i).card) (hqℓ : ((q : ℝ) ^ ℓ)⁻¹ ≤ bmV n k θ)
    (circ : Fin C.t → List (Edge n))
    (hloc' : ∀ i, LocalApprox q k (C.block i) (circ i).reverse (θ / (4 * (k + 1) * n)))
    (b : Bool) (L₁ L₂ : List (Fin C.t))
    (h₁ : L₁.Perm ((List.finRange C.t).filter fun i => C.layer i = b))
    (h₂ : L₂.Perm ((List.finRange C.t).filter fun i => C.layer i = !b))
    {a : ℕ} (W : Fin a → Edge n) (hW : MErrLe (q := q) W (bmV n k θ)) :
    AFwdLe (lawInvAvg (q := q) (cat (L₁.flatMap circ ++ L₂.flatMap circ).get W)) k θ := by
  intro p p' hpk
  refine parErrLe_inv_of_tvLe _ p p' fun α _ _ ρ hρ => ?_
  have h₂' : L₁.reverse.Perm ((List.finRange C.t).filter fun i => C.layer i = !!b) := by
    rw [Bool.not_not]; exact (List.reverse_perm L₁).trans h₁
  have e : (List.ofFn (cat (L₁.flatMap circ ++ L₂.flatMap circ).get W)).reverse =
      List.ofFn (rev W) ++ (L₂.reverse ++ L₁.reverse).flatMap fun i => (circ i).reverse := by
    rw [List.ofFn_fin_append, List.ofFn_get, List.reverse_append, ← ofFn_comp_rev' W, List.reverse_append,
      List.reverse_flatMap, List.reverse_flatMap, List.flatMap_append]
    rfl
  rw [e]
  exact blockMiddle_tvLe hq hk hn hθ hθ2 C ℓ hℓ hqℓ (fun i => (circ i).reverse) hloc' (!b) L₂.reverse
    L₁.reverse ((List.reverse_perm L₂).trans h₂) h₂' (rev W) (mErrLe_rev hW) hpk α hρ

end StrongKDesign
