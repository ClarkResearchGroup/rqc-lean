import Misc.Designs.Sharpenings.GridWeakAdditive.Fold
import Misc.Designs.Sharpenings.GridWeakAdditive.Reverse
import Misc.Designs.Sharpenings.TorusWeakRel.Upper
import Misc.Designs.Sharpenings.TorusWeakRel.Bound

/-!
# Brickwork on the open two-dimensional grid, weak additive error: the sharp upper bound from the weights near the sides

`openAdditive_upper`: depth `(1 + η) log n / (2 log (1/b))`, `b = decayRate q σ`, is enough for additive error
`ε ≥ L ^ (-δ)`, given two bounds on the weight of a set in a box:

* a box that stays away from all sides: at most `supWeight`, the bound of the infinite grid;
* a box that comes near at most one side: at most `(2/(q² + 1)) ^ (2 P)` over `P + 1` periods.

There are `L²` sites of the first kind, `O(L polylog L)` of the second kind and `O(polylog L)` near a corner. Since
`2/(q² + 1) ≤ b`, the sites near a side contribute less than those in the interior. Near a corner the count of conflicts
(`wt_grid_le`) is enough.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open BlockEquilibration (pPrime pPrime_le_one eta zero_lt_eta eta_lt_one')
open GridWeak (wt box slab cuts rad dg gridGeom)
open TorusWeak (Paired supWeight decayRate)
open ApproxDesign (IsWeakDesign circuitLaw)

private theorem exists_nat_near {a : ℝ} (ha : 0 ≤ a) : ∃ k : ℕ, a ≤ k ∧ (k : ℝ) ≤ a + 1 :=
  ⟨⌈a⌉₊, Nat.le_ceil a, (Nat.ceil_lt_add_one ha).le⟩

/-- Sum over the sites of the open square, by the number of sides near the site. -/
private theorem sum_classes_le {L r : ℕ} {B w0 w1 w2 : ℝ} (hB : 2 * (r : ℝ) + 3 ≤ B) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1)
    (h2 : 0 ≤ w2) (f : Fin (L ^ 2) → ℝ) (f0 : ∀ z, (cuts z r).card = 0 → f z ≤ w0)
    (f1 : ∀ z, (cuts z r).card = 1 → f z ≤ w1) (f2 : ∀ z, (cuts z r).card = 2 → f z ≤ w2) :
    ∑ z, f z ≤ (L : ℝ) ^ 2 * w0 + 2 * B * L * w1 + B ^ 2 * w2 := by
  obtain ⟨g, hg⟩ : ∃ g : Fin L → ℝ, g = fun t => if t.1 ≤ r ∨ L ≤ t.1 + r + 1 then 1 else 0 := ⟨_, rfl⟩
  have g0 : ∀ t, 0 ≤ g t := fun t => by
    rw [hg]
    dsimp only
    split <;> norm_num
  have hterm : ∀ z : Fin (L ^ 2), f z ≤ w0 +
      (g (finFunctionFinEquiv.symm z 0) + g (finFunctionFinEquiv.symm z 1)) * w1 +
      g (finFunctionFinEquiv.symm z 0) * g (finFunctionFinEquiv.symm z 1) * w2 := fun z => by
    have key : ∀ i : Fin 2, g (finFunctionFinEquiv.symm z i) = if i ∈ cuts z r then 1 else 0 := fun i => by
      have hm : i ∈ cuts z r ↔ dg z i ≤ r ∨ L ≤ dg z i + r + 1 := by simp [cuts]
      simp only [hg, finFunctionFinEquiv_symm_apply_val, hm, dg]
    have hc : (cuts z r).card = (if (0 : Fin 2) ∈ cuts z r then 1 else 0) +
        (if (1 : Fin 2) ∈ cuts z r then 1 else 0) := by
      have h : (cuts z r).card = ∑ i : Fin 2, if i ∈ cuts z r then 1 else 0 := by
        rw [sum_boole, filter_univ_mem, Nat.cast_id]
      rw [h, Fin.sum_univ_two]
    rw [key, key]
    by_cases a : (0 : Fin 2) ∈ cuts z r <;> by_cases b : (1 : Fin 2) ∈ cuts z r <;>
      simp only [a, b, ite_true, ite_false] at hc ⊢
    · linarith only [f2 z hc, h0, h1]
    · linarith only [f1 z hc, h0]
    · linarith only [f1 z hc, h0]
    · linarith only [f0 z hc]
  have hsum : ∑ t, g t ≤ B := by
    have h4 : (univ.filter fun t : Fin L => t.1 ≤ r ∨ L ≤ t.1 + r + 1).card ≤ 2 * r + 2 := by
      refine (card_le_card_of_injOn Fin.val (t := range (r + 1) ∪ Ico (L - (r + 1)) L) (fun t ht => ?_)
        Fin.val_injective.injOn).trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; omega))
      have := (mem_filter.1 (mem_coe.1 ht)).2
      rw [mem_coe, mem_union, mem_range, mem_Ico]
      omega
    have h5 : ((univ.filter fun t : Fin L => t.1 ≤ r ∨ L ≤ t.1 + r + 1).card : ℝ) ≤ 2 * r + 2 := by
      exact_mod_cast h4
    rw [hg, sum_boole]
    linarith only [h5, hB]
  refine (sum_le_sum fun z _ => hterm z).trans ?_
  rw [Equiv.sum_comp finFunctionFinEquiv.symm fun u : Fin 2 → Fin L =>
    w0 + (g (u 0) + g (u 1)) * w1 + g (u 0) * g (u 1) * w2]
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin L)).symm]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_prod_type,
    sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul]
  have hS : 0 ≤ ∑ t, g t := sum_nonneg fun t _ => g0 t
  have a1 := mul_le_mul_of_nonneg_left hsum (mul_nonneg (Nat.cast_nonneg L) h1 : (0 : ℝ) ≤ L * w1)
  have a2 := mul_le_mul_of_nonneg_right (mul_le_mul hsum hsum hS (hS.trans hsum)) h2
  nlinarith only [a1, a2]

/-- The parameters, for `X = log L`. The weights after `s` layers are `C exp (-γ ℓ s)` in the interior, `exp (-ℓ)` per
two layers near a side, and `exp (-μ)` per period near a corner. -/
private theorem exists_params {ℓ μ η γ C : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) (hη : 0 < η)
    (hγ0 : 0 < γ) (hγ : γ * (1 + η / 2) = 1 + η / 4) :
    ∃ δ K x₀ : ℝ, 0 < δ ∧ ∀ X ≥ x₀, ∃ w P m M : ℕ, M = w + w + P ∧ 1 ≤ P ∧
      ((2 * 2 * M : ℕ) : ℝ) ≤ (1 + η) * (X / ℓ) ∧ 2 * (rad m (2 * (2 * 2 * M)) : ℝ) + 3 ≤ K * X ^ 2 ∧
      K * X ^ 2 ≤ Real.exp X ∧ 3 * (K * X ^ 2) ^ 2 * Real.exp (-(1 / 18)) ^ w ≤ 1 ∧
      Real.exp (2 * X) * (1 / 3) ^ m ≤ Real.exp (-(2 * δ * X)) / 8 ∧
      Real.exp (2 * X) * (C ^ 2 * Real.exp (-(γ * ℓ)) ^ (8 * P)) ≤ Real.exp (-(2 * δ * X)) / 216 ∧
      2 * (K * X ^ 2) * Real.exp X * Real.exp (-ℓ) ^ (4 * (P - 1)) ≤ Real.exp (-(2 * δ * X)) / 216 ∧
      (K * X ^ 2) ^ 2 * Real.exp (-μ) ^ (4 * (P - 1)) ≤ Real.exp (-(2 * δ * X)) / 216 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ℓ⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact inv_pos.2 hℓ
  have hℓu : ℓ * u = 1 := by rw [hu, mul_inv_cancel₀ hℓ.ne']
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 + η / 2) * μ * u := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  obtain ⟨δ, hδ0, hδ1, hδη, hδκ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ η / 16 ∧ δ ≤ κ / 8 :=
    ⟨min 1 (min (η / 16) (κ / 8)), lt_min one_pos (lt_min (by linarith only [hη]) (by linarith only [hκ0])),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * (1 + η) * u := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 53 + 50 * a := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    linarith only [ha0]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = η / 32 * u := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact mul_pos (by linarith only [hη]) hu0
  obtain ⟨x₁, h₁⟩ := TorusWeak.poly_le_exp (by positivity : 0 < c / 18) (3 * K ^ 2) 4
  obtain ⟨x₂, h₂⟩ := TorusWeak.poly_le_exp (by positivity : 0 < η / 4) (216 * C ^ 2) 0
  obtain ⟨x₃, h₃⟩ := TorusWeak.poly_le_exp (by positivity : 0 < η / 4) (432 * K * Real.exp (4 * ℓ)) 2
  obtain ⟨x₄, h₄⟩ := TorusWeak.poly_le_exp (by positivity : 0 < κ / 2) (216 * K ^ 2 * Real.exp (4 * μ)) 4
  obtain ⟨x₅, h₅⟩ := TorusWeak.poly_le_exp (by norm_num : (0 : ℝ) < 1) K 2
  refine ⟨δ, K, max (max (max x₁ x₂) (max x₃ x₄)) (max x₅ (max 1 (48 * ℓ / η))), hδ0, fun X hX => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hX
  obtain ⟨⟨⟨hX1, hX2⟩, hX3, hX4⟩, hX5, hX1', hXℓ⟩ := hX
  have hX0 : 0 < X := by linarith only [hX1']
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X * u := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  have hxℓ : x * ℓ = X := by rw [hx, mul_assoc, mul_comm u ℓ, hℓu, mul_one]
  have hxη : 48 ≤ η * x := by
    rw [div_le_iff₀ hη] at hXℓ
    have h := mul_le_mul_of_nonneg_right hXℓ hu0.le
    rw [mul_assoc, hℓu, mul_one] at h
    rw [hx]
    linarith only [h]
  obtain ⟨w, hw1, hw2⟩ := exists_nat_near (mul_pos hc0 hX0).le
  obtain ⟨P, hP1, hP2⟩ := exists_nat_near (by positivity : 0 ≤ (1 + η / 2) * x / 4)
  have hP : 1 ≤ P := by
    have h : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) hP1
    exact_mod_cast h
  have hδX : δ * X ≤ X := mul_le_of_le_one_left hX0.le hδ1
  have hδX0 : 0 ≤ δ * X := (mul_pos hδ0 hX0).le
  obtain ⟨m, hm1, hm2⟩ := exists_nat_near (by linarith only [hX0, hδX0] : 0 ≤ 2 * X + 2 * δ * X + 7)
  have hcX : c * X = η * x / 32 := by
    rw [hc, hx]
    ring
  have hM : ((2 * 2 * (w + w + P) : ℕ) : ℝ) ≤ (1 + η) * x := by
    push_cast
    rw [hcX] at hw2
    linarith only [hw2, hP2, hxη]
  have hPx : (1 + η / 2) * x ≤ 4 * P := by linarith only [hP1]
  have hsub : ((4 * (P - 1) : ℕ) : ℝ) = 4 * P - 4 := by
    rw [Nat.cast_mul, Nat.cast_sub hP]
    push_cast
    ring
  have hPℓ : (1 + η / 2) * X ≤ 4 * P * ℓ := by
    have h := mul_le_mul_of_nonneg_right hPx hℓ.le
    rwa [mul_assoc, hxℓ] at h
  have hPμ : κ * X ≤ 4 * P * μ := by
    have h := mul_le_mul_of_nonneg_right hPx hμ.le
    have e : κ * X = (1 + η / 2) * x * μ := by
      rw [hκ, hx]
      ring
    rwa [e]
  have hηX : δ * X ≤ η / 16 * X := mul_le_mul_of_nonneg_right hδη hX0.le
  have hκX : δ * X ≤ κ / 8 * X := mul_le_mul_of_nonneg_right hδκ hX0.le
  have hηX0 : 0 ≤ η * X := (mul_pos hη hX0).le
  have hκX0 : 0 ≤ κ * X := (mul_pos hκ0 hX0).le
  refine ⟨w, P, m, _, rfl, hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [div_eq_mul_inv, ← hu, ← hx]
  · have hT : ((2 * (2 * 2 * (w + w + P)) : ℕ) : ℝ) ≤ a * X := by
      rw [Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [ha, hx]
      push_cast
      ring
    obtain ⟨T, hTe⟩ : ∃ T : ℕ, T = 2 * (2 * 2 * (w + w + P)) := ⟨_, rfl⟩
    rw [← hTe] at hT ⊢
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have h1 : (m : ℝ) ≤ 12 * X := by linarith only [hm2, hδX, hX1']
    have h3 := mul_le_mul h1 (by linarith only [hT] : 2 * (T : ℝ) + 2 ≤ 2 * (a * X) + 2)
      (by linarith only [hT0]) (by linarith only [hX0] : 0 ≤ 12 * X)
    have h4 : X ≤ X ^ 2 := by nlinarith only [hX1']
    have h5 := mul_le_mul_of_nonneg_left h4 ha0.le
    have h6 : (rad m T : ℝ) = 1 + m * (2 * T + 2) + T := by
      exact_mod_cast (rfl : rad m T = 1 + m * (2 * T + 2) + T)
    rw [h6, hK]
    linarith only [h3, hT, h4, h5, hX1']
  · have h := h₅ X hX5
    rwa [one_mul] at h
  · have h1 := h₁ X hX1
    have h2 : 3 * (K * X ^ 2) ^ 2 = 3 * K ^ 2 * X ^ 4 := by ring
    rw [h2, ← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith only [hw1])
  · have h1 : (1 / 3 : ℝ) ^ m ≤ Real.exp (m * -1) := by
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ m
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith only [Real.exp_one_lt_d9])
    have h2 : Real.exp (-7) ≤ 1 / 8 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (7 : ℝ)])
    have h3 : Real.exp (-(2 * δ * X)) / 8 = Real.exp (-(2 * δ * X)) * (1 / 8) := by ring
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hm1])
  · have h1 := h₂ X hX2
    rw [pow_zero, mul_one] at h1
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 216), ← Real.exp_nat_mul]
    have e : Real.exp (2 * X) * (C ^ 2 * Real.exp ((8 * P : ℕ) * -(γ * ℓ))) * 216 =
        216 * C ^ 2 * (Real.exp (2 * X) * Real.exp ((8 * P : ℕ) * -(γ * ℓ))) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_right hPℓ hγ0.le
    have h3 : (1 + η / 2) * X * γ = (1 + η / 4) * X := by
      rw [← hγ]
      ring
    rw [h3] at h2
    push_cast
    linarith only [h2, hηX, hηX0]
  · have h1 := h₃ X hX3
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 216), ← Real.exp_nat_mul]
    have e : 2 * (K * X ^ 2) * Real.exp X * Real.exp ((4 * (P - 1) : ℕ) * -ℓ) * 216 =
        432 * K * X ^ 2 * (Real.exp X * Real.exp ((4 * (P - 1) : ℕ) * -ℓ)) := by ring
    have e' : 432 * K * Real.exp (4 * ℓ) * X ^ 2 = 432 * K * X ^ 2 * Real.exp (4 * ℓ) := by ring
    rw [e]
    rw [e'] at h1
    have h2 : 432 * K * X ^ 2 ≤ Real.exp (η / 4 * X - 4 * ℓ) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      exact h1
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [hsub]
    linarith only [hPℓ, hηX, hηX0]
  · have h1 := h₄ X hX4
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 216), ← Real.exp_nat_mul]
    have e : (K * X ^ 2) ^ 2 * Real.exp ((4 * (P - 1) : ℕ) * -μ) * 216 =
        216 * K ^ 2 * X ^ 4 * Real.exp ((4 * (P - 1) : ℕ) * -μ) := by ring
    have e' : 216 * K ^ 2 * Real.exp (4 * μ) * X ^ 4 = 216 * K ^ 2 * X ^ 4 * Real.exp (4 * μ) := by ring
    rw [e]
    rw [e'] at h1
    have h2 : 216 * K ^ 2 * X ^ 4 ≤ Real.exp (κ / 2 * X - 4 * μ) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      exact h1
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [hsub]
    linarith only [hPμ, hκX, hκX0]

/-- The bound in the interior: a set in a box that stays away from all sides keeps at most the weight `supWeight` of the
infinite grid, for every order of the layers in which the two layers of each direction follow each other. -/
def InteriorBound (q : ℕ) : Prop :=
  ∀ (τ : ℕ → Fin 2 × Fin 2) (L : ℕ) (z : Fin (L ^ 2)) (ρ a s R : ℕ) (A : Finset (Fin (L ^ 2))), Paired 2 τ →
    ρ + s ≤ R → 2 * R + 2 ≤ L → cuts z R = ∅ → A ⊆ box z ρ →
      wt (q : ℝ) (slab L 2 τ (2 * 2 * a) s) A ≤ supWeight q τ s

/-- The bound near a side: a set in a box that comes near at most one side keeps at most the weight
`(2/(q² + 1)) ^ (2 P)` over `P + 1` periods. -/
def SideBound (q : ℕ) : Prop :=
  ∀ (τ : ℕ → Fin 2 × Fin 2) (L : ℕ) (z : Fin (L ^ 2)) (ρ a P R : ℕ) (i : Fin 2) (A : Finset (Fin (L ^ 2))),
    Paired 2 τ → ρ + 2 * 2 * (P + 1) ≤ R → 2 * R + 2 ≤ L → cuts z R ⊆ {i} → A ⊆ box z ρ →
      wt (q : ℝ) (slab L 2 τ (2 * 2 * a) (2 * 2 * (P + 1))) A ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P)

/-- **The upper bound on the open two-dimensional grid**, from the bounds on the weight in the interior and near a
side: depth `(1 + η) log n / (2 log (1/b))`, `b = decayRate q σ`, is enough for every error `ε ≥ L ^ (-δ)`. -/
theorem openAdditive_upper {q : ℕ} {σ : ℕ → Fin 2 × Fin 2} (hq : 2 ≤ q) (hσ : Paired 2 σ) (hint : InteriorBound q)
    (hside : SideBound q) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ≤ δ * Real.log L →
      (1 + η) * (Real.log ((L : ℝ) ^ 2) / (2 * Real.log (1 / decayRate q σ))) ≤ T →
      IsWeakDesign (circuitLaw q (brickwork L 2 T σ).get) 2 ε := by
  have hD : 2 ≤ 2 := le_rfl
  have hb0 := TorusWeak.decayRate_pos hq hD hσ
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (1 / decayRate q σ) := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    exact Real.log_pos ((one_lt_div hb0).2 (TorusWeak.decayRate_lt_one hq hD hσ))
  have hbℓ : decayRate q σ = Real.exp (-ℓ) := by rw [hℓ, one_div, Real.log_inv, neg_neg, Real.exp_log hb0]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith only [hq2]
  have he0 := zero_lt_eta hq1
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = -Real.log (eta q) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμ, neg_pos]
    exact Real.log_neg he0 (eta_lt_one' hq1)
  have heμ : eta q = Real.exp (-μ) := by rw [hμ, neg_neg, Real.exp_log he0]
  have hη2 : 0 < 1 + η / 2 := by linarith only [hη]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (1 + η / 4) / (1 + η / 2) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    rw [hγ]
    exact div_pos (by linarith only [hη]) hη2
  have hγ1 : γ < 1 := by
    rw [hγ, div_lt_one hη2]
    linarith only [hη]
  have hγη : γ * (1 + η / 2) = 1 + η / 4 := by
    rw [hγ]
    exact div_mul_cancel₀ _ hη2.ne'
  have hβ : decayRate q σ < Real.exp (-(γ * ℓ)) := by
    rw [hbℓ]
    refine Real.exp_lt_exp.2 ?_
    have h := mul_lt_mul_of_pos_right hγ1 hℓ0
    linarith only [h]
  obtain ⟨C, hC, hsup⟩ := TorusWeak.exists_sup_le hq hD hσ hβ
  obtain ⟨δ, K, x₀, hδ0, hpar⟩ := exists_params (C := C) hℓ0 hμ0 hη hγ0 hγη
  refine ⟨δ, hδ0, max ⌈Real.exp x₀⌉₊ 2, fun L T ε hL hε hε1 hlog hT => ?_⟩
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  obtain ⟨X, hXe⟩ : ∃ X, X = Real.log L := ⟨_, rfl⟩
  have hLX : (L : ℝ) = Real.exp X := by rw [hXe, Real.exp_log hL0]
  have hX : x₀ ≤ X := by
    have h : Real.exp x₀ ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hL)
    rwa [hLX, Real.exp_le_exp] at h
  obtain ⟨w, P, m, M, hM, hP, hMT, hB, hBL, hw, hm, h0, h1, h2⟩ := hpar X hX
  obtain ⟨B, hBe⟩ : ∃ B, B = K * X ^ 2 := ⟨_, rfl⟩
  rw [← hBe] at hB hBL hw h1 h2
  rw [← hLX] at hBL h1
  have hr0' : (0 : ℝ) ≤ rad m (2 * (2 * 2 * M)) := Nat.cast_nonneg _
  have hB1 : 1 ≤ B := by linarith only [hB, hr0']
  have hB0 : 0 ≤ B := by linarith only [hB1]
  -- the depth
  have hMT' : 2 * 2 * M ≤ T := by
    have e : Real.log ((L : ℝ) ^ 2) / (2 * Real.log (1 / decayRate q σ)) = X / ℓ := by
      rw [Real.log_pow, ← hXe, ← hℓ, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero]
    rw [e] at hT
    exact_mod_cast hMT.trans hT
  have hMr : 2 * 2 * M ≤ rad m (2 * (2 * 2 * M)) := by
    unfold rad
    omega
  have hrL : 2 * rad m (2 * (2 * 2 * M)) + 3 ≤ L := by exact_mod_cast hB.trans hBL
  have hPM : P ≤ M := by omega
  obtain ⟨r, hr⟩ : ∃ r, r = rad m (2 * (2 * 2 * M)) := ⟨_, rfl⟩
  -- the weight over `n` periods, by the number of sides near the site
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → Fin (L ^ 2) → ℝ, θ = fun n z =>
      if (cuts z r).card = 0 then C * Real.exp (-(γ * ℓ)) ^ (4 * n)
      else if (cuts z r).card = 1 then decayRate q σ ^ (2 * (n - 1)) else eta q ^ (2 * (n - 1)) := ⟨_, rfl⟩
  have hθ0 : ∀ n z, 0 ≤ θ n z := fun n z => by
    rw [hθ]
    dsimp only
    split_ifs
    exacts [mul_nonneg hC.le (pow_nonneg (Real.exp_pos _).le _), pow_nonneg hb0.le _, pow_nonneg he0.le _]
  have hwt : ∀ (τ : ℕ → Fin 2 × Fin 2), Paired 2 τ → ∀ (a n : ℕ), 1 ≤ n → n ≤ M → ∀ (z : Fin (L ^ 2))
      (A : Finset (Fin (L ^ 2))), A ⊆ box z (r - 2 * 2 * n) → wt q (slab L 2 τ (2 * 2 * a) (2 * 2 * n)) A ≤ θ n z := by
    intro τ hτ a n hn hnM z A hA
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hnr : 2 * 2 * (k + 1) ≤ r := by omega
    have hsum : r - 2 * 2 * (k + 1) + 2 * 2 * (k + 1) = r := Nat.sub_add_cancel hnr
    have hrL' : 2 * r + 2 ≤ L := by omega
    have hcard : (cuts z r).card ≤ 2 := (card_le_univ _).trans_eq (Fintype.card_fin 2)
    rw [hθ]
    dsimp only
    split_ifs with c0 c1
    · have h := hint τ L z _ a (2 * 2 * (k + 1)) r A hτ hsum.le hrL' (card_eq_zero.1 c0) hA
      rw [supWeight_eq_of_paired hτ hσ] at h
      exact h.trans (hsup _)
    · obtain ⟨i, hi⟩ := card_eq_one.1 c1
      refine (hside τ L z _ a k r i A hτ hsum.le hrL' hi.subset hA).trans ?_
      exact pow_le_pow_left₀ (by positivity) (TorusWeak.two_div_le_decayRate hq hD hσ) _
    · have c2 : (cuts z r).card = 2 := by omega
      have h := GridWeak.wt_grid_le (P := k) (a := a) hq1 hD hτ.brick hτ.pair z (by rwa [hsum]) hA
      rw [hsum, ite_eq_left c2] at h
      exact h
  have hrev : ∀ (n : ℕ), 1 ≤ n → n ≤ M → ∀ (z : Fin (L ^ 2)) (A : Finset (Fin (L ^ 2))),
      A ⊆ box z (r - 2 * 2 * n) → wt q (slab L 2 σ 0 (2 * 2 * n)).reverse A ≤ θ n z := by
    intro n hn hnM z A hA
    unfold GridWeak.wt
    rw [schedAct_slab_reverse hσ]
    exact hwt (revOrder σ) (paired_revOrder hσ) 0 n hn hnM z A hA
  have hslab : ∀ s, (List.range s).flatMap (gridGeom (L := L) hD hσ.brick).lay = slab L 2 σ 0 s := fun s => by
    rw [List.range_eq_range']
    rfl
  -- the three classes of sites
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = C ^ 2 * Real.exp (-(γ * ℓ)) ^ (8 * P) := ⟨_, rfl⟩
  obtain ⟨w1, hw1e⟩ : ∃ w1, w1 = decayRate q σ ^ (4 * (P - 1)) := ⟨_, rfl⟩
  obtain ⟨w2, hw2e⟩ : ∃ w2, w2 = eta q ^ (4 * (P - 1)) := ⟨_, rfl⟩
  have hw00 : 0 ≤ w0 := by
    rw [hw0]
    positivity
  have hw10 : 0 ≤ w1 := by
    rw [hw1e]
    exact pow_nonneg hb0.le _
  have hw20 : 0 ≤ w2 := by
    rw [hw2e]
    exact pow_nonneg he0.le _
  have hexp : Real.exp (-(2 * δ * X)) ≤ ε ^ 2 := by
    have h : Real.exp (-(δ * X)) ≤ ε := by
      rw [← Real.exp_log hε, Real.exp_le_exp]
      rw [one_div, Real.log_inv, ← hXe] at hlog
      linarith only [hlog]
    have e : Real.exp (-(2 * δ * X)) = Real.exp (-(δ * X)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h 2
  have hLsq : Real.exp (2 * X) = (L : ℝ) ^ 2 := by
    rw [hLX, ← Real.exp_nat_mul, Nat.cast_ofNat]
  rw [hLsq] at hm h0
  rw [← hbℓ, ← hw1e] at h1
  rw [← heμ, ← hw2e] at h2
  rw [← hw0] at h0
  have s0 : (L : ℝ) ^ 2 * w0 ≤ ε ^ 2 / 216 := h0.trans (by linarith only [hexp])
  have s1 : 2 * B * L * w1 ≤ ε ^ 2 / 216 := h1.trans (by linarith only [hexp])
  have s2 : B ^ 2 * w2 ≤ ε ^ 2 / 216 := h2.trans (by linarith only [hexp])
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hprod0 : ∀ z, (cuts z r).card = 0 → θ P z * θ M z ≤ w0 := fun z c => by
    rw [hθ, hw0]
    dsimp only
    rw [ite_eq_left c, ite_eq_left c, mul_mul_mul_comm, ← pow_two, ← pow_add]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (Real.exp_pos _).le ?_ (by omega)) (sq_nonneg _)
    exact Real.exp_le_one_iff.2 (by linarith only [mul_pos hγ0 hℓ0])
  have hprod1 : ∀ z, (cuts z r).card = 1 → θ P z * θ M z ≤ w1 := fun z c => by
    have c0 : (cuts z r).card ≠ 0 := by omega
    rw [hθ, hw1e]
    dsimp only
    rw [ite_eq_right c0, ite_eq_right c0, ite_eq_left c, ite_eq_left c, ← pow_add]
    exact pow_le_pow_of_le_one hb0.le (TorusWeak.decayRate_lt_one hq hD hσ).le (by omega)
  have hprod2 : ∀ z, (cuts z r).card = 2 → θ P z * θ M z ≤ w2 := fun z c => by
    have c0 : (cuts z r).card ≠ 0 := by omega
    have c1 : (cuts z r).card ≠ 1 := by omega
    rw [hθ, hw2e]
    dsimp only
    rw [ite_eq_right c0, ite_eq_right c0, ite_eq_right c1, ite_eq_right c1, ← pow_add]
    exact pow_le_pow_of_le_one he0.le (eta_lt_one' hq1).le (by omega)
  have hθ6 : ∀ z, θ P z * θ M z ≤ 1 / 6 := fun z => by
    have b0 : w0 ≤ (L : ℝ) ^ 2 * w0 := le_mul_of_one_le_left hw00 (one_le_pow₀ hL1)
    have b1 : w1 ≤ 2 * B * L * w1 :=
      le_mul_of_one_le_left hw10 (one_le_mul_of_one_le_of_one_le (by linarith only [hB1]) hL1)
    have b2 : w2 ≤ B ^ 2 * w2 := le_mul_of_one_le_left hw20 (one_le_pow₀ hB1)
    have hcard : (cuts z r).card ≤ 2 := (card_le_univ _).trans_eq (Fintype.card_fin 2)
    rcases (by omega : (cuts z r).card = 0 ∨ (cuts z r).card = 1 ∨ (cuts z r).card = 2) with c | c | c
    · linarith only [hprod0 z c, b0, s0, hε2]
    · linarith only [hprod1 z c, b1, s1, hε2]
    · linarith only [hprod2 z c, b2, s2, hε2]
  have hsum : ∑ z, (9 * (θ P z * θ M z) + (1 / 3) ^ m) ≤ ε ^ 2 / 4 := by
    have hS := sum_classes_le (r := r) (B := B) (by rw [hr]; exact hB) hw00 hw10 hw20 (fun z => θ P z * θ M z)
      hprod0 hprod1 hprod2
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    linarith only [hS, s0, s1, s2, hm, hexp]
  -- the first two phases
  have hp1 : pPrime q ≤ 1 := pPrime_le_one hq1
  have hp9 : 1 / 9 ≤ pPrime q := by
    have h1 : 1 / 3 ≤ ((q : ℝ) - 1) / (q + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [hq2])]
      linarith only [hq2]
    unfold pPrime
    nlinarith only [h1]
  have hw₂ : 3 * B ^ 2 * (1 - pPrime q / 2) ^ w ≤ 1 := by
    have h1 : (1 - pPrime q / 2) ^ w ≤ Real.exp (-(1 / 18)) ^ w :=
      pow_le_pow_left₀ (by linarith only [hp1]) (by linarith only [hp9, Real.add_one_le_exp (-(1 / 18) : ℝ)]) w
    exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pow_nonneg hB0 2))).trans hw
  have hw₁ : (1 - pPrime q) ^ w * B ^ 2 ≤ 1 / 3 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hp1] : 0 ≤ 1 - pPrime q)
      (by linarith only [hp9] : 1 - pPrime q ≤ 1 - pPrime q / 2) w) (pow_nonneg hB0 2)
    linarith only [h, hw₂]
  have hmain := isWeakDesign_of_shells (gridGeom (L := L) hD hσ.brick) hq (GridD.two_le_pow (by omega) hL2)
    (by omega) (by omega) (P := P) (M := M) (m := m) (w₁ := w) (w₂ := w) (B := B) (ε := ε) hM hB hBL hw₁ hw₂
    (θ P) (θ M)
    (fun z A _ hA => by
      rw [← hr] at hA
      rw [List.range'_eq_map_range, List.flatMap_map]
      have h := hwt σ hσ (w + w) P hP hPM z A hA
      unfold slab at h
      rw [List.range'_eq_map_range, List.flatMap_map] at h
      exact h)
    (fun z A _ hA => by
      rw [← hr] at hA
      rw [hslab]
      exact hrev P hP hPM z A hA)
    (fun z A _ hA => by
      rw [← hr] at hA
      rw [hslab]
      exact hwt σ hσ 0 M (hP.trans hPM) le_rfl z A hA)
    (fun z A _ hA => by
      rw [← hr] at hA
      rw [hslab]
      exact hrev M (hP.trans hPM) le_rfl z A hA)
    hθ6 hε hε1 hsum
  -- the remaining layers
  have hsplit : brickwork L 2 T σ = (List.range (2 * 2 * M)).flatMap (gridGeom (L := L) hD hσ.brick).lay ++
      slab L 2 σ (2 * 2 * M) (T - 2 * 2 * M) := by
    obtain ⟨s, rfl⟩ : ∃ s, T = 2 * 2 * M + s := ⟨T - 2 * 2 * M, by omega⟩
    rw [Nat.add_sub_cancel_left]
    unfold brickwork slab
    rw [List.range_add, List.flatMap_append, List.range'_eq_map_range]
    rfl
  rw [hsplit]
  exact isWeakDesign_append (by omega) _ _ hmain

end StrongDesign.GridAdditive

end
