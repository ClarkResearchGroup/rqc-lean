import Misc.Designs.Sharpenings.GridWeak.Boxes
import Misc.Designs.Sharpenings.TorusWeakRel.Bound

/-!
# The sum over the sites, and the parameters

* `sum_le_of_cuts`: if the bound at a site near `m` sides is `Y / L ^ (D - m)`, then the sum over all sites is
  `Y polylog L`.
* `exists_face_params`: the numbers of periods and shells, for relative error (`s = 1`) and additive error (`s = 2`).
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open GridWeak (cuts rad)

variable {L D : ℕ}

theorem sum_le_of_cuts {Y B : ℝ} {R : ℕ} (hY : 0 ≤ Y) (hL : 1 ≤ L) (hB : 2 * (R : ℝ) + 3 ≤ B) (θ : Fin (L ^ D) → ℝ)
    (h : ∀ z, θ z ≤ Y * (1 / (L : ℝ)) ^ (D - (cuts z R).card)) : ∑ z, θ z ≤ Y * B ^ D := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  let g : Fin L → ℝ := fun t => if t.1 ≤ R ∨ L ≤ t.1 + R + 1 then 1 else 1 / L
  have hg0 : ∀ t, 0 ≤ g t := fun t => by
    simp only [g]
    split <;> positivity
  have hterm : ∀ z : Fin (L ^ D), θ z ≤ Y * ∏ i, g (finFunctionFinEquiv.symm z i) := fun z => by
    have hg : ∏ i, g (finFunctionFinEquiv.symm z i) = (1 / (L : ℝ)) ^ (D - (cuts z R).card) := by
      have : ∀ i, g (finFunctionFinEquiv.symm z i) = if i ∈ cuts z R then 1 else 1 / (L : ℝ) := fun i => by
        have hm : i ∈ cuts z R ↔ GridWeak.dg z i ≤ R ∨ L ≤ GridWeak.dg z i + R + 1 := by simp [GridWeak.cuts]
        simp only [g, finFunctionFinEquiv_symm_apply_val, hm, GridWeak.dg]
      rw [prod_congr rfl fun i _ => this i, prod_ite, prod_const_one, one_mul, prod_const]
      congr 1
      rw [show univ.filter (fun i => i ∉ cuts z R) = (cuts z R)ᶜ by ext; simp, card_compl, Fintype.card_fin]
    rw [hg]
    exact h z
  have hsum : ∑ t, g t ≤ B := by
    have h3 : ∀ t : Fin L, g t ≤ (if t.1 ≤ R ∨ L ≤ t.1 + R + 1 then (1 : ℝ) else 0) + 1 / L := fun t => by
      have : (0 : ℝ) ≤ 1 / L := by positivity
      simp only [g]
      split <;> linarith only [this]
    have h4 : (univ.filter fun t : Fin L => t.1 ≤ R ∨ L ≤ t.1 + R + 1).card ≤ 2 * R + 2 := by
      refine (card_le_card_of_injOn Fin.val (t := range (R + 1) ∪ Ico (L - (R + 1)) L) (fun t ht => ?_)
        Fin.val_injective.injOn).trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; omega))
      have := (mem_filter.1 (mem_coe.1 ht)).2
      rw [mem_coe, mem_union, mem_range, mem_Ico]
      omega
    refine (sum_le_sum fun t _ => h3 t).trans ?_
    rw [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hL0.ne']
    have h5 : ((univ.filter fun t : Fin L => t.1 ≤ R ∨ L ≤ t.1 + R + 1).card : ℝ) ≤ 2 * R + 2 := by
      exact_mod_cast h4
    linarith only [h5, hB]
  refine (sum_le_sum fun z _ => hterm z).trans ?_
  rw [← mul_sum, Equiv.sum_comp finFunctionFinEquiv.symm fun u : Fin D → Fin L => ∏ i, g (u i), ← Fintype.sum_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun t _ => hg0 t) hsum D) hY

private theorem exists_nat_near {a : ℝ} (ha : 0 ≤ a) : ∃ k : ℕ, a ≤ k ∧ (k : ℝ) ≤ a + 1 :=
  ⟨⌈a⌉₊, Nat.le_ceil a, (Nat.ceil_lt_add_one ha).le⟩

/-- The radius is at most a constant times `X ^ 2`. -/
private theorem radius_le {m T : ℕ} {a d X : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hX : 1 ≤ X) (hm : (m : ℝ) ≤ d * X)
    (hT : (T : ℝ) ≤ a * X) : 2 * (rad m T : ℝ) + 3 ≤ (5 + 4 * d * (a + 1) + 2 * a) * X ^ 2 := by
  have h6 : (rad m T : ℝ) = 1 + m * (2 * T + 2) + T := by
    exact_mod_cast (rfl : rad m T = 1 + m * (2 * T + 2) + T)
  have hX0 : 0 ≤ X := by linarith only [hX]
  have h1 : 2 * (T : ℝ) + 2 ≤ 2 * (a + 1) * X := by linarith only [hT, hX]
  have h2 := mul_le_mul hm h1 (by positivity) (mul_nonneg hd hX0)
  have h4 : X ≤ X ^ 2 := by nlinarith only [hX]
  have h5 := mul_le_mul_of_nonneg_left h4 ha
  have h7 : 1 ≤ X ^ 2 := hX.trans h4
  rw [h6]
  linarith only [h2, hT, h5, h7]

/-- `(1 / 3) ^ m` beats `exp (D X)`. -/
private theorem shells_le {m : ℕ} {a b : ℝ} (hm : a + b + 7 ≤ (m : ℝ)) :
    Real.exp a * (1 / 3) ^ m ≤ Real.exp (-b) / 8 := by
  have h1 : (1 / 3 : ℝ) ^ m ≤ Real.exp (m * -1) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ m
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (by linarith only [Real.exp_one_lt_d9])
  have h2 : Real.exp (-7) ≤ 1 / 8 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (7 : ℝ)])
  have h3 : Real.exp (-b) / 8 = Real.exp (-b) * (1 / 8) := by ring
  rw [h3]
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith only [hm])

/-- A polynomial factor `Z` is absorbed by the exponent `g`. -/
private theorem absorb {Z E e g b : ℝ} (hZ : 72 * Z ≤ Real.exp g) (hE : E ≤ Real.exp e) (hZ0 : 0 ≤ Z)
    (h : e + g ≤ -b) : E * Z ≤ Real.exp (-b) / 72 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 72)]
  have h1 := mul_le_mul hE hZ (mul_nonneg (by norm_num) hZ0) (Real.exp_pos _).le
  rw [← Real.exp_add] at h1
  have h2 := h1.trans (Real.exp_le_exp.2 h)
  linarith only [h2]

/-- The depth: `2 D (2 w + P)` periods of layers. -/
private theorem depth_le {w P : ℕ} {D η x : ℝ} (hD : 0 ≤ D) (hw : (w : ℝ) ≤ η * x / 16 + 1)
    (hP : (P : ℝ) ≤ (1 + η / 2) * x / 2 + 1) (hx : 24 ≤ η * x) :
    2 * D * ((w : ℝ) + w + P) ≤ (1 + η) * (D * x) := by
  have h : 2 * ((w : ℝ) + w + P) ≤ (1 + η) * x := by linarith only [hw, hP, hx]
  have h1 := mul_le_mul_of_nonneg_left h hD
  linarith only [h1]

/-- The parameters, for `X = log L`. The weights over `P` periods are `C exp (-(γ ℓ)) ^ (2 f P)` near `D - f` sides,
`f ≥ 1`, and `exp (-μ) ^ (D P)` in a corner. -/
theorem exists_face_params {s D : ℕ} (hs : s = 1 ∨ s = 2) (hD : 2 ≤ D) {ℓ μ η γ C : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hη : 0 < η) (hγ0 : 0 < γ) (hγ : γ * (1 + η / 2) = 1 + η / 4) (hC : 1 ≤ C) :
    ∃ δ K x₀ : ℝ, 0 < δ ∧ ∀ X ≥ x₀, ∃ w P m M : ℕ, M = w + w + P ∧ 1 ≤ P ∧
      ((2 * D * M : ℕ) : ℝ) ≤ (1 + η) * (D * X / (s * ℓ)) ∧ 2 * (rad m (s * (2 * D * M)) : ℝ) + 3 ≤ K * X ^ 2 ∧
      K * X ^ 2 ≤ Real.exp X ∧ 3 * (K * X ^ 2) ^ D * Real.exp (-(1 / 18)) ^ w ≤ 1 ∧
      Real.exp (D * X) * (1 / 3) ^ m ≤ Real.exp (-(s * δ * X)) / 8 ∧
      C ^ s * (Real.exp X * Real.exp (-(γ * ℓ)) ^ (2 * s * P)) * (K * X ^ 2) ^ D ≤ Real.exp (-(s * δ * X)) / 72 ∧
      Real.exp (-μ) ^ (D * (s * P)) * (K * X ^ 2) ^ D ≤ Real.exp (-(s * δ * X)) / 72 := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : (s : ℝ) ≤ 2 := by exact_mod_cast (show s ≤ 2 by omega)
  have hsC : C ^ s ≤ C ^ 2 := pow_le_pow_right₀ hC (by omega)
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = D * (1 + η / 2) * μ / (2 * ℓ) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  obtain ⟨δ, hδ0, hδ1, hδη, hδκ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ η / 16 ∧ δ ≤ κ / 8 :=
    ⟨min 1 (min (η / 16) (κ / 8)), lt_min one_pos (lt_min (by linarith only [hη]) (by linarith only [hκ0])),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + η) * D / ℓ := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 5 + 4 * (D + 10) * (a + 1) + 2 * a := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = η / (32 * ℓ) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨x₁, h₁⟩ := TorusWeak.poly_le_exp (by positivity : 0 < c / 18) (3 * K ^ D) (2 * D)
  obtain ⟨x₂, h₂⟩ := TorusWeak.poly_le_exp (by positivity : 0 < η / 8) (72 * (C ^ 2 * K ^ D)) (2 * D)
  obtain ⟨x₃, h₃⟩ := TorusWeak.poly_le_exp (by positivity : 0 < κ / 2) (72 * K ^ D) (2 * D)
  obtain ⟨x₄, h₄⟩ := TorusWeak.poly_le_exp (by norm_num : (0 : ℝ) < 1) K 2
  refine ⟨δ, K, max (max (max x₁ x₂) (max x₃ x₄)) (max 1 (48 * ℓ / η)), hδ0, fun X hX => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hX
  obtain ⟨⟨⟨hX1, hX2⟩, hX3, hX4⟩, hX1', hXℓ⟩ := hX
  have hX0 : 0 < X := by linarith only [hX1']
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X / (s * ℓ) := ⟨_, rfl⟩
  have hs0 : (0 : ℝ) < s := by linarith only [hs1]
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  have hxℓ : x * (s * ℓ) = X := by
    rw [hx]
    exact div_mul_cancel₀ _ (mul_pos hs0 hℓ).ne'
  have hxη : 24 ≤ η * x := by
    rw [div_le_iff₀ hη] at hXℓ
    have h : 24 * (s * ℓ) ≤ η * x * (s * ℓ) := by
      have e : η * x * (s * ℓ) = X * η := by rw [mul_assoc, hxℓ, mul_comm]
      have h' := mul_le_mul_of_nonneg_right hs2 hℓ.le
      linarith only [e, h', hXℓ]
    exact le_of_mul_le_mul_right h (mul_pos hs0 hℓ)
  obtain ⟨w, hw1, hw2⟩ := exists_nat_near (by positivity : 0 ≤ η * x / 16)
  obtain ⟨P, hP1, hP2⟩ := exists_nat_near (by positivity : 0 ≤ (1 + η / 2) * x / 2)
  have hP : 1 ≤ P := by
    have h : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) hP1
    exact_mod_cast h
  have hδX : δ * X ≤ X := mul_le_of_le_one_left hX0.le hδ1
  have hδX0 : 0 ≤ δ * X := (mul_pos hδ0 hX0).le
  have hsδ : s * δ * X ≤ 2 * (δ * X) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hs2 hδX0
  have hsδ0 : 0 ≤ s * δ * X := by
    rw [mul_assoc]
    exact mul_nonneg hs0.le hδX0
  have hDX0 : (0 : ℝ) ≤ D * X := (mul_pos hD0 hX0).le
  obtain ⟨m, hm1, hm2⟩ := exists_nat_near (by linarith only [hDX0, hsδ0] : 0 ≤ D * X + s * δ * X + 7)
  have hM : ((2 * D * (w + w + P) : ℕ) : ℝ) ≤ (1 + η) * (D * x) := by
    push_cast
    exact depth_le hD0.le hw2 hP2 hxη
  have hsPℓ : (1 + η / 2) * X ≤ 2 * s * P * ℓ := by
    have h := mul_le_mul_of_nonneg_right hP1 (mul_pos hs0 hℓ).le
    have e : (1 + η / 2) * x / 2 * (s * ℓ) = (1 + η / 2) * X / 2 := by
      rw [← hxℓ]
      ring
    linarith only [h, e]
  have hBX : (K * X ^ 2) ^ D = K ^ D * X ^ (2 * D) := by rw [mul_pow, ← pow_mul]
  have hB0 : 0 ≤ (K * X ^ 2) ^ D := pow_nonneg (mul_nonneg hK0.le (sq_nonneg X)) D
  refine ⟨w, P, m, _, rfl, hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (D : ℝ) * X / (s * ℓ) = D * x := by rw [hx, mul_div_assoc]
    rwa [e]
  · have hT : ((s * (2 * D * (w + w + P)) : ℕ) : ℝ) ≤ a * X := by
      rw [Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [ha, ← hxℓ]
      field_simp
    have hm : (m : ℝ) ≤ (D + 10) * X := by linarith only [hm2, hsδ, hδX, hX1']
    rw [hK]
    exact radius_le ha0.le (by positivity) hX1' hm hT
  · have h := h₄ X hX4
    rwa [one_mul] at h
  · have h1 := h₁ X hX1
    have h2 : 3 * (K * X ^ 2) ^ D = 3 * K ^ D * X ^ (2 * D) := by rw [hBX, mul_assoc]
    rw [h2, ← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    have h3 : c * X ≤ η * x / 16 := by
      have h4 : X ≤ x * (2 * ℓ) := hxℓ ▸ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs2 hℓ.le) hx0.le
      refine (mul_le_mul_of_nonneg_left h4 hc0.le).trans (le_of_eq ?_)
      rw [hc]
      field_simp
      ring
    linarith only [h3, hw1]
  · exact shells_le hm1
  · have h1 := h₂ X hX2
    have hCs : 0 ≤ C ^ s := pow_nonneg (by linarith only [hC]) _
    have e : C ^ s * (Real.exp X * Real.exp (-(γ * ℓ)) ^ (2 * s * P)) * (K * X ^ 2) ^ D =
        (Real.exp X * Real.exp (-(γ * ℓ)) ^ (2 * s * P)) * (C ^ s * (K * X ^ 2) ^ D) := by ring
    rw [e]
    refine absorb (e := X - γ * ℓ * (2 * s * P)) (g := η / 8 * X) ?_ ?_ (mul_nonneg hCs hB0) ?_
    · have h2 := mul_le_mul_of_nonneg_right hsC hB0
      refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
      rw [hBX]
      exact le_of_eq_of_le (by ring) h1
    · refine le_of_eq ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    · have h2 := mul_le_mul_of_nonneg_left hsPℓ hγ0.le
      have h3 : γ * ((1 + η / 2) * X) = (1 + η / 4) * X := by rw [← mul_assoc, hγ]
      have h4 : γ * (2 * s * P * ℓ) = γ * ℓ * (2 * s * P) := by ring
      have h5 : δ * X ≤ η / 16 * X := mul_le_mul_of_nonneg_right hδη hX0.le
      linarith only [h2, h3, h4, h5, hsδ]
  · have h1 := h₃ X hX3
    refine absorb (e := -(κ * X)) (g := κ / 2 * X) ?_ ?_ hB0 ?_
    · rw [hBX]
      exact le_of_eq_of_le (by ring) h1
    · rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h2 := mul_le_mul_of_nonneg_left hsPℓ (by positivity : 0 ≤ D * μ / (2 * ℓ))
      have e1 : D * μ / (2 * ℓ) * ((1 + η / 2) * X) = κ * X := by
        rw [hκ]
        ring
      have e2 : D * μ / (2 * ℓ) * (2 * s * P * ℓ) = μ * (D * (s * P)) := by field_simp
      push_cast
      linarith only [h2, e1, e2]
    · have h2 : δ * X ≤ κ / 8 * X := mul_le_mul_of_nonneg_right hδκ hX0.le
      have h3 : 0 ≤ κ * X := (mul_pos hκ0 hX0).le
      linarith only [h2, h3, hsδ]

end StrongDesign.GridAdditive

end
