import Misc.RqcLean.Entropy.FamilyPinch
import Misc.Designs.StrongKDesign.Witness.Avg
import Misc.Designs.StrongKDesign.Witness.Const
import Misc.Designs.StrongKDesign.Witness.Leaf
import Designs.KCopies.Step3RegionsToAll.IndependentBisection
import Misc.Designs.StrongKDesign.Witness.K1
import Misc.Designs.StrongKDesign.Witness.PosDrel

/-!
# The static inequality of the `Q` sector with witness blocks

For the single-log strong `k`-design theorem with random all-to-all gates (steps S1–S9 of the plan). Fix a
mixed sector `(r + 1, r' + 1)`, an order `v : Fin n ≃ Fin n` of the sites, a prefix of `N` positions and `M`
witness blocks `J_b = witBlock v N m1 b` of `m1` sites behind it (`Witness/Leaf.lean`). `P` is the pinching by
the projectors `Q_{J_b}` and `w_bad(ρ) = tr(badProj · ρ)` the weight of the patterns with fewer than `M/2`
pair-free blocks. `X_v(i, j) = posDrelN v ρ i j` is the relative entropy of `ρ` to its twirl on the pair of the
sites at the positions `i`, `j`.

## Main definitions

* `witG v N m1 M ρ i = (1/M) Σ_b (Σ_{path edges of J_b} X_v + X_v(last position of J_b, i))`;
* `witD v N m1 M h ρ i = X_v(i, i + 1) + witG … i + h`: the per-position quantity of the path factorization
  (step S7), with an additive constant `h`;
* `witEdgeSum v N m1 M K ρ = K Σ_b Σ_{path edges of J_b} X_v + 2 K e^{33/32} Σ_{i < N − 1} witD … 0 ρ i`: the
  template of pairs of positions of the prefix region.

## Main results

* `sum_equiv_witEdgeSum`: the sum of `witEdgeSum` over all orders is
  `n! · K (M (m1 − 1) + 2 e^{33/32} (N − 1)(m1 + 1)) · g(ρ)`; `exists_order_witEdgeSum_add_vRev_le`: some order
  `v` has `witEdgeSum v + witEdgeSum (vRev v)` at most twice the average.
* `Drel_latIndepCE_le_famPinch_add` (step S3): `D(ρ‖F_L ρ) ≤ D(ρ‖Pρ) + D(Pρ‖F_L Pρ)` for a region `L` of the
  prefix.
* `Drel_latIndepCE_famPinch_leaf_le`, `Drel_latIndepCE_famPinch_leaf_le_witD` (steps S6, S7): the leaf bound
  `D(Pρ‖F_{[a,c)} Pρ) ≤ 2 K Σ_{a ≤ i < c − 1} witD … h ρ i` with `K = (12 k ℓ ln q + 3)/Δ + 4`,
  `h = 2 k ln q · w_bad(ρ) / K`, for `m1 + (c − a) ≤ 3ℓ`.
* **`Drel_latIndepCE_prefix_le_witK`**, `Drel_latIndepCE_prefix_le_wit` (steps S3–S8 for the prefix of one
  order): `D(ρ‖F_{[0,N)} ρ) ≤ witEdgeSum v N m1 M K ρ + 4 e^{33/32} k (N − 1) ln q · w_bad(ρ)`.
* **`witQ_static_le`** (steps S1–S9): if `2 M m₁ + w₀ ≤ n` and the bad weight of the family of every order is
  at most `w`, then `D(σ‖Eσ) ≤ witA · g(σ) + 9 e^{33/32} k n ln q · w`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Arithmetic -/

private theorem leafConst_pos {Δ : ℝ} (hq : 1 ≤ q) (hΔ : 0 < Δ) (k ℓ : ℕ) :
    0 < (12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4 := by
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have h : 0 ≤ (12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ :=
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
      (Nat.cast_nonneg ℓ)) hlog) (by norm_num)) hΔ.le
  linarith

/-- Averaging `M` bounds `D b ≤ K (g b + S)`: `(2/M) Σ_b D b ≤ 2 K ((1/M) Σ_b g b + S)`. -/
private theorem leaf_avg_aux {M : ℕ} (hM : 0 < M) {K S : ℝ} (D : Fin M → ℝ) (g : ℕ → ℝ)
    (h : ∀ b : Fin M, D b ≤ K * (g (b : ℕ) + S)) :
    2 / (M : ℝ) * ∑ b : Fin M, D b ≤ 2 * K * (1 / (M : ℝ) * ∑ b ∈ Finset.range M, g b + S) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hM' : (M : ℝ) * (1 / (M : ℝ)) = 1 := mul_one_div_cancel hM0.ne'
  have h1 : ∑ b : Fin M, D b ≤ ∑ b : Fin M, K * (g (b : ℕ) + S) := Finset.sum_le_sum fun b _ => h b
  have h2 : ∑ b : Fin M, K * (g (b : ℕ) + S) = K * (∑ b ∈ Finset.range M, g b + (M : ℝ) * S) := by
    rw [Fin.sum_univ_eq_sum_range (fun b => K * (g b + S)) M, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : 2 / (M : ℝ) * ∑ b : Fin M, D b ≤
      2 / (M : ℝ) * (K * (∑ b ∈ Finset.range M, g b + (M : ℝ) * S)) :=
    mul_le_mul_of_nonneg_left (h1.trans h2.le) (div_nonneg (by norm_num) hM0.le)
  refine h3.trans (le_of_eq ?_)
  linear_combination (2 * K * S) * hM'

/-- The arithmetic of the leaf bound: the witness term of the first position and the additive term are
absorbed into the sum over the positions of the leaf. -/
private theorem leaf_arith_aux {K G SG Se P C C' κ L wb : ℝ} (hK : 0 < K) (hG : G ≤ SG) (hPk : P ≤ κ)
    (hC : C ≤ 2 * C') (hC0 : 0 ≤ C) (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hwb : 0 ≤ wb) :
    2 * K * (G + Se) + 2 * P * C * L * wb ≤ 2 * K * (Se + SG + C' * (2 * κ * L * wb / K)) := by
  have hKX : K * (2 * κ * L * wb / K) = 2 * κ * L * wb := by
    linear_combination (2 * κ * L * wb) * mul_one_div_cancel hK.ne'
  have h1 : K * G ≤ K * SG := mul_le_mul_of_nonneg_left hG hK.le
  have h2 : P * C ≤ κ * (2 * C') := mul_le_mul hPk hC hC0 hκ
  have h3 : P * C * (L * wb) ≤ κ * (2 * C') * (L * wb) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hL hwb)
  have h4 : 2 * K * (Se + SG + C' * (2 * κ * L * wb / K)) =
      2 * K * Se + 2 * (K * SG) + 2 * C' * (2 * κ * L * wb) := by
    linear_combination (2 * C') * hKX
  rw [h4]
  linarith

/-- The arithmetic of the prefix bound: pinching cost plus the path factorization of the pinched state. -/
private theorem prefix_arith_aux {K Γ S0 Nr κ L wb A B C T : ℝ} (hK : 0 < K) (h3 : A ≤ B + C)
    (h4 : B ≤ K * T) (h7 : C ≤ 2 * K * Γ * (S0 + Nr * (2 * κ * L * wb / K))) :
    A ≤ K * T + 2 * K * Γ * S0 + 4 * Γ * κ * Nr * L * wb := by
  have hKX : K * (2 * κ * L * wb / K) = 2 * κ * L * wb := by
    linear_combination (2 * κ * L * wb) * mul_one_div_cancel hK.ne'
  have e : 2 * K * Γ * (S0 + Nr * (2 * κ * L * wb / K)) = 2 * K * Γ * S0 + 4 * Γ * κ * Nr * L * wb := by
    linear_combination (2 * Γ * Nr) * hKX
  linarith

/-- The arithmetic of the static inequality: two regions, the chosen order and the additive terms. -/
private theorem static_arith_aux {X U A B Ev Er c w K W g c' : ℝ} (h1 : X ≤ U) (h2 : U ≤ 9 / 8 * (A + B))
    (ha : A ≤ Ev + c * w) (hb : B ≤ Er + c * w) (hv : Ev + Er ≤ 2 * (K * W * g))
    (hc : 9 / 4 * c * w ≤ c') : X ≤ 9 / 4 * K * W * g + c' := by
  linarith

/-! ## The template of pairs of positions -/

section Template

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

private theorem static_gAvg_nonneg {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) : 0 ≤ gAvg p p' α ρ := by
  refine Finset.sum_nonneg fun e _ => mul_nonneg (unifW_nonneg e) ?_
  have hE := isCondExp_gateCE (q := q) p p' α e
  exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)

/-- The witness part of the per-position quantity: the average over the blocks `b < M` of the path edges of
`J_b` and of the junction pair (last position of `J_b`, position `i`). -/
def witG (v : Fin n ≃ Fin n) (N m1 M : ℕ) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (i : ℕ) : ℝ :=
  1 / (M : ℝ) * ∑ b ∈ Finset.range M,
    (∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), vEdgeDrel p p' α v ρ j +
      posDrelN p p' α v ρ (N + (b + 1) * m1 - 1) i)

/-- The per-position quantity of the path factorization (step S7), total on `ℕ`: the path edge at `i`, the
witness part and an additive constant `h`. -/
def witD (v : Fin n ≃ Fin n) (N m1 M : ℕ) (h : ℝ) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (i : ℕ) : ℝ :=
  vEdgeDrel p p' α v ρ i + witG p p' α v N m1 M ρ i + h

/-- The template sum of the prefix region for the order `v`: `K` times the path edges of the witness blocks
plus `2 K e^{33/32}` times the per-position quantities (without additive constant) of the prefix. -/
def witEdgeSum (v : Fin n ≃ Fin n) (N m1 M : ℕ) (K : ℝ)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : ℝ :=
  K * ∑ b ∈ Finset.range M, ∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), vEdgeDrel p p' α v ρ j +
    2 * K * pfGamma * ∑ i ∈ Finset.Ico 0 (N - 1), witD p p' α v N m1 M 0 ρ i

theorem witG_nonneg (v : Fin n ≃ Fin n) (N m1 M : ℕ)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (i : ℕ) :
    0 ≤ witG p p' α v N m1 M ρ i := by
  unfold witG
  exact mul_nonneg (one_div_nonneg.2 (Nat.cast_nonneg M)) (Finset.sum_nonneg fun b _ =>
    add_nonneg (Finset.sum_nonneg fun j _ => vEdgeDrel_nonneg p p' α v hρ htr j)
      (posDrelN_nonneg p p' α v hρ htr _ _))

theorem witD_nonneg (v : Fin n ≃ Fin n) (N m1 M : ℕ) {h : ℝ} (hh : 0 ≤ h)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (i : ℕ) :
    0 ≤ witD p p' α v N m1 M h ρ i := by
  unfold witD
  exact add_nonneg (add_nonneg (vEdgeDrel_nonneg p p' α v hρ htr i) (witG_nonneg p p' α v N m1 M hρ htr i)) hh

/-- The sum of the per-position quantities over a set of positions. -/
theorem sum_witD (v : Fin n ≃ Fin n) (N m1 M : ℕ) (h : ℝ)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (s : Finset ℕ) :
    ∑ i ∈ s, witD p p' α v N m1 M h ρ i =
      ∑ i ∈ s, vEdgeDrel p p' α v ρ i + ∑ i ∈ s, witG p p' α v N m1 M ρ i + (s.card : ℝ) * h := by
  unfold witD
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- The additive constant of the per-position quantities, summed over a set of positions. -/
theorem sum_witD_eq (v : Fin n ≃ Fin n) (N m1 M : ℕ) (h : ℝ)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (s : Finset ℕ) :
    ∑ i ∈ s, witD p p' α v N m1 M h ρ i = ∑ i ∈ s, witD p p' α v N m1 M 0 ρ i + (s.card : ℝ) * h := by
  rw [sum_witD p p' α v N m1 M h ρ s, sum_witD p p' α v N m1 M 0 ρ s]
  ring

/-! ### Sums over all orders -/

/-- The path edges of one witness block, summed over all orders: `(m1 − 1) · n! · g(ρ)`. -/
theorem sum_equiv_witBlockEdges (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {N m1 b : ℕ} (hb : N + (b + 1) * m1 ≤ n) (hm1 : 1 ≤ m1) :
    ∑ v : Fin n ≃ Fin n, ∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), vEdgeDrel p p' α v ρ j =
      ((m1 : ℝ) - 1) * ((Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ) := by
  have hsucc : (b + 1) * m1 = b * m1 + m1 := Nat.succ_mul b m1
  have h1 : ∀ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1),
      ∑ v : Fin n ≃ Fin n, vEdgeDrel p p' α v ρ j =
        (Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact sum_equiv_vEdgeDrel p p' α hn ρ (by omega)
  rw [Finset.sum_comm, Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    show N + (b + 1) * m1 - 1 - (N + b * m1) = m1 - 1 by omega, Nat.cast_sub hm1, Nat.cast_one]

/-- The witness part at a position `i < N`, summed over all orders: `m1 · n! · g(ρ)`. -/
theorem sum_equiv_witG (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {N m1 M i : ℕ} (hM : 0 < M) (hm1 : 1 ≤ m1) (hi : i < N) (hNM : N + M * m1 ≤ n) :
    ∑ v : Fin n ≃ Fin n, witG p p' α v N m1 M ρ i =
      (m1 : ℝ) * ((Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ) := by
  have hM' : (M : ℝ) * (1 / (M : ℝ)) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.2 hM.ne')
  have h1 : ∀ b ∈ Finset.range M,
      ∑ v : Fin n ≃ Fin n, (∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), vEdgeDrel p p' α v ρ j +
        posDrelN p p' α v ρ (N + (b + 1) * m1 - 1) i) =
      (m1 : ℝ) * ((Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ) := by
    intro b hb
    rw [Finset.mem_range] at hb
    have hsucc : (b + 1) * m1 = b * m1 + m1 := Nat.succ_mul b m1
    have hle : (b + 1) * m1 ≤ M * m1 := Nat.mul_le_mul_right m1 (Nat.succ_le_of_lt hb)
    rw [Finset.sum_add_distrib,
      sum_equiv_witBlockEdges p p' α hn ρ (show N + (b + 1) * m1 ≤ n by omega) hm1,
      sum_equiv_posDrelN p p' α hn ρ (show N + (b + 1) * m1 - 1 < n by omega) (show i < n by omega)
        (show N + (b + 1) * m1 - 1 ≠ i by omega)]
    ring
  unfold witG
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  linear_combination ((m1 : ℝ) * ((Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ)) * hM'

/-- The per-position quantity (without additive constant) at a position `i < N − 1`, summed over all orders:
`(m1 + 1) · n! · g(ρ)`. -/
theorem sum_equiv_witD (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {N m1 M i : ℕ} (hM : 0 < M) (hm1 : 1 ≤ m1) (hi : i + 1 < N) (hNM : N + M * m1 ≤ n) :
    ∑ v : Fin n ≃ Fin n, witD p p' α v N m1 M 0 ρ i =
      ((m1 : ℝ) + 1) * ((Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ) := by
  unfold witD
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_equiv_vEdgeDrel p p' α hn ρ (show i + 1 < n by omega),
    sum_equiv_witG p p' α hn ρ hM hm1 (show i < N by omega) hNM, Finset.sum_const_zero]
  ring

/-- **The template sum over all orders**:
`Σ_v witEdgeSum v = n! · K (M (m1 − 1) + 2 e^{33/32} (N − 1)(m1 + 1)) · g(ρ)`. -/
theorem sum_equiv_witEdgeSum (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {N m1 M : ℕ} (K : ℝ) (hM : 0 < M) (hm1 : 1 ≤ m1) (hN : 1 ≤ N) (hNM : N + M * m1 ≤ n) :
    ∑ v : Fin n ≃ Fin n, witEdgeSum p p' α v N m1 M K ρ =
      (Fintype.card (Fin n ≃ Fin n) : ℝ) *
        (K * ((M : ℝ) * ((m1 : ℝ) - 1) + 2 * pfGamma * ((N : ℝ) - 1) * ((m1 : ℝ) + 1)) * gAvg p p' α ρ) := by
  have h1 : ∑ v : Fin n ≃ Fin n, ∑ b ∈ Finset.range M,
      ∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), vEdgeDrel p p' α v ρ j =
      (M : ℝ) * (((m1 : ℝ) - 1) * ((Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ)) := by
    have h : ∀ b ∈ Finset.range M,
        ∑ v : Fin n ≃ Fin n, ∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), vEdgeDrel p p' α v ρ j =
        ((m1 : ℝ) - 1) * ((Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ) := by
      intro b hb
      rw [Finset.mem_range] at hb
      have hle : (b + 1) * m1 ≤ M * m1 := Nat.mul_le_mul_right m1 (Nat.succ_le_of_lt hb)
      exact sum_equiv_witBlockEdges p p' α hn ρ (by omega) hm1
    rw [Finset.sum_comm, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ v : Fin n ≃ Fin n, ∑ i ∈ Finset.Ico 0 (N - 1), witD p p' α v N m1 M 0 ρ i =
      ((N : ℝ) - 1) * (((m1 : ℝ) + 1) * ((Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ)) := by
    have h : ∀ i ∈ Finset.Ico 0 (N - 1), ∑ v : Fin n ≃ Fin n, witD p p' α v N m1 M 0 ρ i =
        ((m1 : ℝ) + 1) * ((Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact sum_equiv_witD p p' α hn ρ hM hm1 (by omega) hNM
    rw [Finset.sum_comm, Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero,
      Nat.cast_sub hN, Nat.cast_one]
  unfold witEdgeSum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  ring

/-- **Choice of the order**: some order `v` has the template sums of `v` and of the reversed order at most
twice the average, `witEdgeSum v + witEdgeSum (vRev v) ≤ 2 K (M (m1 − 1) + 2 e^{33/32} (N − 1)(m1 + 1)) g(ρ)`. -/
theorem exists_order_witEdgeSum_add_vRev_le (hn : 2 ≤ n)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) {N m1 M : ℕ} (K : ℝ) (hM : 0 < M) (hm1 : 1 ≤ m1)
    (hN : 1 ≤ N) (hNM : N + M * m1 ≤ n) :
    ∃ v : Fin n ≃ Fin n, witEdgeSum p p' α v N m1 M K ρ + witEdgeSum p p' α (vRev v) N m1 M K ρ ≤
      2 * (K * ((M : ℝ) * ((m1 : ℝ) - 1) + 2 * pfGamma * ((N : ℝ) - 1) * ((m1 : ℝ) + 1)) * gAvg p p' α ρ) :=
  exists_order_add_vRev_le (T := fun v => witEdgeSum p p' α v N m1 M K ρ)
    (sum_equiv_witEdgeSum p p' α hn ρ K hM hm1 hN hNM).le

/-! ### The pinching and the independent twirl of a region of the prefix (step S3) -/

/-- **Step S3**: for a region `L` of the prefix `[0, N)` and the pinching `P` by the witness blocks,
`D(ρ‖F_L ρ) ≤ D(ρ‖Pρ) + D(Pρ‖F_L Pρ)` (`P` and `F_L` commute; two chain rules). -/
theorem Drel_latIndepCE_le_famPinch_add (v : Fin n ≃ Fin n) (N m1 M : ℕ) {L : Finset (Fin n)}
    (hL : L ⊆ pathSitesV v 0 N) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α L ρ) ≤ Rqc.Drel ρ (famPinch (witQ p p' α v N m1 M) ρ) +
      Rqc.Drel (famPinch (witQ p p' α v N m1 M) ρ)
        (latIndepCE p p' α L (famPinch (witQ p p' α v N m1 M) ρ)) := by
  have hQ := isProjFamily_witQ (q := q) p p' α v N m1 M
  have hP := hQ.isCondExp_famPinch
  have hF := isCondExp_latIndepCE (q := q) p p' α L
  have hFQ : ∀ b, latIndepCE p p' α L (witQ (q := q) p p' α v N m1 M b) = witQ p p' α v N m1 M b :=
    fun b => latIndepCE_latQ_of_disjoint p p' α (disjoint_prefix_witBlock v m1 b hL)
  have hcomm := hQ.famPinch_comm (E := latIndepCE p p' α L) fun b X => pinch_map_of_fixed hF (hFQ b) X
  have h1 := hP.Drel_chain' ρ (latIndepCE p p' α L ρ)
  rw [hcomm] at h1
  have h2 := hF.Drel_chain' ρ (famPinch (witQ p p' α v N m1 M) ρ)
  have h3 := Rqc.Drel_nonneg (hF.posDef hρ).posSemidef (hF.posDef (hP.posDef hρ))
    (by rw [hF.trace]; exact htr) (by rw [hF.trace, hP.trace]; exact htr)
  linarith

end Template

/-! ## The prefix region of one order (steps S3–S8) -/

section Static

variable {k : ℕ} {Δ : ℝ} {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **The leaf bound (steps S6, S7), first form.** For positions `[a, c)` of the prefix, `a + 2 ≤ c ≤ N`,
`m1 + (c − a) ≤ 3ℓ`, `K = (12 k ℓ ln q + 3)/Δ + 4` and the pinching `P` by the `M ≥ 1` witness blocks:
`D(Pρ‖F_{[a,c)} Pρ) ≤ 2 K (witG a + Σ_{a ≤ i < c − 1} X(i, i + 1)) + 2 (p + p') (c − a) ln q · w_bad(ρ)`. -/
theorem Drel_latIndepCE_famPinch_leaf_le (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : r + 1 + (r' + 1) ≤ k) (v : Fin n ≃ Fin n) {N m1 M a c ℓ : ℕ} (hM : 0 < M) (hm1 : 1 ≤ m1)
    (h2 : a + 2 ≤ c) (hc : c ≤ N) (hNM : N + M * m1 ≤ n) (hℓ : m1 + (c - a) ≤ 3 * ℓ) {K : ℝ}
    (hK : K = (12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel (famPinch (witQ (r + 1) (r' + 1) α v N m1 M) ρ)
        (latIndepCE (r + 1) (r' + 1) α (pathSitesV v a c) (famPinch (witQ (r + 1) (r' + 1) α v N m1 M) ρ)) ≤
      2 * K * (witG (r + 1) (r' + 1) α v N m1 M ρ a +
          ∑ i ∈ Finset.Ico a (c - 1), vEdgeDrel (r + 1) (r' + 1) α v ρ i) +
        2 * ((r + 1 + (r' + 1) : ℕ) : ℝ) * ((c - a : ℕ) : ℝ) * Real.log q *
          (badProj (witQ (r + 1) (r' + 1) α v N m1 M) * ρ).trace.re := by
  subst hK
  have hL : pathSitesV v a c ⊆ pathSitesV v 0 N := fun x hx => by
    rw [mem_pathSitesV_iff] at hx ⊢
    omega
  have hbn : ∀ b : Fin M, N + ((b : ℕ) + 1) * m1 ≤ n := fun b => by
    have hle : ((b : ℕ) + 1) * m1 ≤ M * m1 := Nat.mul_le_mul_right m1 (Nat.succ_le_of_lt b.2)
    omega
  have key := Drel_latIndepCE_famPinch_le hq v hM hL hρ htr (m1 := m1)
  rw [card_pathSitesV v (show c ≤ n by omega)] at key
  refine key.trans (add_le_add ?_ le_rfl)
  unfold witG
  exact leaf_avg_aux hM _
    (fun b => ∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), vEdgeDrel (r + 1) (r' + 1) α v ρ j +
      posDrelN (r + 1) (r' + 1) α v ρ (N + (b + 1) * m1 - 1) a)
    (fun b => Drel_regionCE_leafWit_le (r + 1) (r' + 1) α hq hΔ hgap (by omega) hpk v (b : ℕ) hm1 h2 hc
      (hbn b) hℓ hρ htr)

/-- **The leaf bound (steps S6, S7)** in the form of the path factorization: with
`K = (12 k ℓ ln q + 3)/Δ + 4` and the additive constant `h = 2 k ln q · w_bad(ρ) / K`,
`D(Pρ‖F_{[a,c)} Pρ) ≤ 2 K Σ_{a ≤ i < c − 1} witD … h ρ i`. -/
theorem Drel_latIndepCE_famPinch_leaf_le_witD (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : r + 1 + (r' + 1) ≤ k) (v : Fin n ≃ Fin n) {N m1 M a c ℓ : ℕ} (hM : 0 < M) (hm1 : 1 ≤ m1)
    (h2 : a + 2 ≤ c) (hc : c ≤ N) (hNM : N + M * m1 ≤ n) (hℓ : m1 + (c - a) ≤ 3 * ℓ) {K : ℝ}
    (hK : K = (12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel (famPinch (witQ (r + 1) (r' + 1) α v N m1 M) ρ)
        (latIndepCE (r + 1) (r' + 1) α (pathSitesV v a c) (famPinch (witQ (r + 1) (r' + 1) α v N m1 M) ρ)) ≤
      2 * K * ∑ i ∈ Finset.Ico a (c - 1), witD (r + 1) (r' + 1) α v N m1 M
        (2 * (k : ℝ) * Real.log q * (badProj (witQ (r + 1) (r' + 1) α v N m1 M) * ρ).trace.re / K) ρ i := by
  have hKpos : 0 < K := by
    rw [hK]
    exact leafConst_pos hq hΔ k ℓ
  have hwb := (isProjFamily_witQ (q := q) (r + 1) (r' + 1) α v N m1 M).re_trace_badProj_mul_nonneg
    hρ.posSemidef
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have h1 := Drel_latIndepCE_famPinch_leaf_le hq hΔ hgap hpk v hM hm1 h2 hc hNM hℓ hK hρ htr
  have hG : witG (r + 1) (r' + 1) α v N m1 M ρ a ≤
      ∑ i ∈ Finset.Ico a (c - 1), witG (r + 1) (r' + 1) α v N m1 M ρ i :=
    Finset.single_le_sum (f := fun i => witG (r + 1) (r' + 1) α v N m1 M ρ i)
      (fun i _ => witG_nonneg (r + 1) (r' + 1) α v N m1 M hρ htr i) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  have hP : ((r + 1 + (r' + 1) : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hpk
  have hC : ((c - a : ℕ) : ℝ) ≤ 2 * ((c - 1 - a : ℕ) : ℝ) := by
    have hnat : c - a ≤ 2 * (c - 1 - a) := by omega
    exact_mod_cast hnat
  rw [sum_witD (r + 1) (r' + 1) α v N m1 M _ ρ (Finset.Ico a (c - 1)), Nat.card_Ico]
  exact h1.trans (leaf_arith_aux hKpos hG hP hC (Nat.cast_nonneg _) (Nat.cast_nonneg k) hlog hwb)

/-- **Steps S3–S8 for the prefix region of one order**, the block-lemma constant as a parameter. For `M ≥ 1`
witness blocks of `m1 ≥ 2` sites behind the prefix `[0, N)`, `N ≥ 2`, `m1 + 32 pfW q k ≤ 3ℓ` and
`K = (12 k ℓ ln q + 3)/Δ + 4`:
`D(ρ‖F_{[0,N)} ρ) ≤ witEdgeSum v N m1 M K ρ + 4 e^{33/32} k (N − 1) ln q · w_bad(ρ)`. -/
theorem Drel_latIndepCE_prefix_le_witK (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : r + 1 + (r' + 1) ≤ k) (v : Fin n ≃ Fin n) {N m1 M ℓ : ℕ} (hM : 0 < M) (hm1 : 2 ≤ m1)
    (hN2 : 2 ≤ N) (hNM : N + M * m1 ≤ n) (hℓ : m1 + 32 * pfW q k ≤ 3 * ℓ) {K : ℝ}
    (hK : K = (12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α (pathSitesV v 0 N) ρ) ≤
      witEdgeSum (r + 1) (r' + 1) α v N m1 M K ρ +
        4 * pfGamma * (k : ℝ) * ((N : ℝ) - 1) * Real.log q *
          (badProj (witQ (r + 1) (r' + 1) α v N m1 M) * ρ).trace.re := by
  have hKpos : 0 < K := by
    rw [hK]
    exact leafConst_pos (by omega) hΔ k ℓ
  have hQ := isProjFamily_witQ (q := q) (r + 1) (r' + 1) α v N m1 M
  have hP := hQ.isCondExp_famPinch
  have hwb := hQ.re_trace_badProj_mul_nonneg hρ.posSemidef
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have h3 := Drel_latIndepCE_le_famPinch_add (r + 1) (r' + 1) α v N m1 M (Finset.Subset.refl _) hρ htr
  have h4 := Drel_famPinch_witQ_le (r + 1) (r' + 1) α hq hΔ hgap hpk v hm1 (show m1 ≤ 3 * ℓ by omega) hNM
    hρ htr
  rw [← hK, Fin.sum_univ_eq_sum_range (fun b => ∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1),
    vEdgeDrel (r + 1) (r' + 1) α v ρ j) M] at h4
  have hh : 0 ≤ 2 * (k : ℝ) * Real.log q * (badProj (witQ (r + 1) (r' + 1) α v N m1 M) * ρ).trace.re / K :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hlog) hwb) hKpos.le
  have h7 := Drel_latIndepCE_prefix_le_pf (r + 1) (r' + 1) α hq hpk v hN2 (show N ≤ n by omega)
    (show (0 : ℝ) ≤ 2 * K by linarith) (fun i => witD_nonneg (r + 1) (r' + 1) α v N m1 M hh hρ htr i)
    (hP.posDef hρ) (by rw [hP.trace]; exact htr)
    (fun a c h2 hc hlen => Drel_latIndepCE_famPinch_leaf_le_witD (show 1 ≤ q by omega) hΔ hgap hpk v hM
      (show 1 ≤ m1 by omega) h2 hc hNM (show m1 + (c - a) ≤ 3 * ℓ by omega) hK hρ htr)
  rw [sum_witD_eq (r + 1) (r' + 1) α v N m1 M _ ρ (Finset.Ico 0 (N - 1)), Nat.card_Ico, Nat.sub_zero,
    Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one] at h7
  unfold witEdgeSum
  exact prefix_arith_aux hKpos h3 h4 h7

/-- **Steps S3–S8 for the prefix region of one order**, with the constant of blocks of at most
`33 pfW q k + 3 m1` sites. -/
theorem Drel_latIndepCE_prefix_le_wit (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : r + 1 + (r' + 1) ≤ k) (v : Fin n ≃ Fin n) {N m1 M : ℕ} (hM : 0 < M) (hm1 : 2 ≤ m1) (hN2 : 2 ≤ N)
    (hNM : N + M * m1 ≤ n)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α (pathSitesV v 0 N) ρ) ≤
      witEdgeSum (r + 1) (r' + 1) α v N m1 M
          ((12 * (k : ℝ) * ((11 * pfW q k + m1 : ℕ) : ℝ) * Real.log q + 3) / Δ + 4) ρ +
        4 * pfGamma * (k : ℝ) * ((N : ℝ) - 1) * Real.log q *
          (badProj (witQ (r + 1) (r' + 1) α v N m1 M) * ρ).trace.re :=
  Drel_latIndepCE_prefix_le_witK (ℓ := 11 * pfW q k + m1) hq hΔ hgap hpk v hM hm1 hN2 hNM (by omega) rfl
    hρ htr

/-! ## The static inequality (steps S1–S9) -/

/-- Steps S1–S9 with the parameters of the witness family free: `M ≥ 1` blocks of `m1 ≥ 2` sites,
`N + M m1 = n`, `2 M m1 + pfW q k ≤ n`, `m1 + 32 pfW q k ≤ 3ℓ`, `K = (12 k ℓ ln q + 3)/Δ + 4`. If the bad
weight of the family of every order is at most `w`, then
`D(σ‖Eσ) ≤ (9/4) K (M (m1 − 1) + 2 e^{33/32} (N − 1)(m1 + 1)) g(σ) + 9 e^{33/32} k n ln q · w`. -/
theorem witQ_static_le_aux (hq : 2 ≤ q) (hn2 : 2 ≤ n) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : r + 1 + (r' + 1) ≤ k) {N m1 M ℓ : ℕ} (hM : 0 < M) (hm1 : 2 ≤ m1) (hN2 : 2 ≤ N)
    (hNM : N + M * m1 = n) (h2m : 2 * (M * m1) + pfW q k ≤ n) (hℓ : m1 + 32 * pfW q k ≤ 3 * ℓ) {K : ℝ}
    (hK : K = (12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) {w : ℝ}
    (hw : ∀ v : Fin n ≃ Fin n, (badProj (witQ (r + 1) (r' + 1) α v N m1 M) * σ).trace.re ≤ w) :
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤
      9 / 4 * K * ((M : ℝ) * ((m1 : ℝ) - 1) + 2 * pfGamma * ((N : ℝ) - 1) * ((m1 : ℝ) + 1)) *
          gAvg (r + 1) (r' + 1) α σ +
        9 * pfGamma * (k : ℝ) * (n : ℝ) * Real.log q * w := by
  have hΓ : 0 < pfGamma := Real.exp_pos _
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hN1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (by omega)
  have hw0 : 0 ≤ w :=
    le_trans ((isProjFamily_witQ (q := q) (r + 1) (r' + 1) α (Equiv.refl (Fin n)) N m1
      M).re_trace_badProj_mul_nonneg hσ.posSemidef) (hw (Equiv.refl (Fin n)))
  have hc0 : 0 ≤ 4 * pfGamma * (k : ℝ) * ((N : ℝ) - 1) * Real.log q :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΓ.le) (Nat.cast_nonneg k)) (by linarith))
      hlog
  have hpre : ∀ v : Fin n ≃ Fin n,
      Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (pathSitesV v 0 N) σ) ≤
        witEdgeSum (r + 1) (r' + 1) α v N m1 M K σ +
          4 * pfGamma * (k : ℝ) * ((N : ℝ) - 1) * Real.log q * w :=
    fun v => (Drel_latIndepCE_prefix_le_witK hq hΔ hgap hpk v hM hm1 hN2 hNM.le hℓ hK hσ htr).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw v) hc0))
  have hsuf : ∀ v : Fin n ≃ Fin n, pathSitesV (vRev v) 0 N = pathSitesV v (M * m1) n := fun v => by
    rw [pathSitesV_vRev, Nat.sub_zero, show n - N = M * m1 by omega]
  obtain ⟨v, hv⟩ := exists_order_witEdgeSum_add_vRev_le (r + 1) (r' + 1) α hn2 σ K hM
    (show 1 ≤ m1 by omega) (show 1 ≤ N by omega) hNM.le
  have h1 := Drel_haarCE_le_latIndepCE_univ (r + 1) (r' + 1) α hσ htr
  have h2 := Drel_latIndepCE_univ_le_two_regions (r + 1) (r' + 1) α hq hpk v h2m hσ htr
  rw [show n - M * m1 = N by omega, ← hsuf v] at h2
  have hc : 9 / 4 * (4 * pfGamma * (k : ℝ) * ((N : ℝ) - 1) * Real.log q) * w ≤
      9 * pfGamma * (k : ℝ) * (n : ℝ) * Real.log q * w := by
    have hpos : 0 ≤ pfGamma * (k : ℝ) * Real.log q * w :=
      mul_nonneg (mul_nonneg (mul_nonneg hΓ.le (Nat.cast_nonneg k)) hlog) hw0
    have hd : ((N : ℝ) - 1) * (pfGamma * (k : ℝ) * Real.log q * w) ≤
        (n : ℝ) * (pfGamma * (k : ℝ) * Real.log q * w) := mul_le_mul_of_nonneg_right (by linarith) hpos
    linarith
  exact static_arith_aux h1 h2 (hpre v) (hpre (vRev v)) hv hc

/-- **The static inequality of the `Q` sector (steps S1–S9).** In a sector `(r + 1, r' + 1)` with
`r + r' + 2 ≤ k`, for `n ≥ 2 M m₁ + w₀` (`M = witM n q k θ`, `m₁ = witM1 q k`, `w₀ = witW q k`): a positive
definite state `σ` of trace one whose bad weight on the family of the `M` witness blocks behind the prefix of
`n − M m₁` positions of every order is at most `w` obeys
`D(σ‖Eσ) ≤ witA · g(σ) + 9 e^{33/32} k n ln q · w`. -/
theorem witQ_static_le {θ : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hlarge : 2 * witM n q k θ * witM1 q k + witW q k ≤ n)
    (hpk : r + 1 + (r' + 1) ≤ k)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) {w : ℝ}
    (hw : ∀ v : Fin n ≃ Fin n, (badProj (witQ (r + 1) (r' + 1) α v (n - witM n q k θ * witM1 q k)
      (witM1 q k) (witM n q k θ)) * σ).trace.re ≤ w) :
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤ witA n q k Δ θ * gAvg (r + 1) (r' + 1) α σ +
      9 * witGamma * (k : ℝ) * (n : ℝ) * Real.log q * w := by
  have hroom := witM_mul_witM1_add_le hlarge
  have hM := one_le_witM (θ := θ) hq hk hn2 hθ hθ2
  have hm1 : 2 ≤ witM1 q k := two_le_witM1
  have h2m : 2 * (witM n q k θ * witM1 q k) + pfW q k ≤ n := by
    rw [← mul_assoc]
    exact hlarge
  have hℓ : witM1 q k + 32 * pfW q k ≤ 3 * (11 * witW q k + witM1 q k) := by
    rw [witW_eq]
    omega
  have hK : witKleaf q k Δ =
      (12 * (k : ℝ) * ((11 * witW q k + witM1 q k : ℕ) : ℝ) * Real.log q + 3) / Δ + 4 := rfl
  have h := witQ_static_le_aux hq hn2 hΔ hgap hpk (N := n - witM n q k θ * witM1 q k)
    (show 0 < witM n q k θ by omega) hm1 (by omega) (by omega) h2m hℓ hK hσ htr hw
  have hA := witEdge_weight_le_witA (k := k) (θ := θ) hq hΔ (Nat.sub_le n (witM n q k θ * witM1 q k))
  rw [witGamma_eq] at hA
  have h3 := mul_le_mul_of_nonneg_right hA (static_gAvg_nonneg (r + 1) (r' + 1) α hσ htr)
  rw [witGamma_eq]
  linarith

end Static

end StrongKDesign

end
