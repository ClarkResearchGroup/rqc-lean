import Mathlib

/-!
# Arithmetic of the one-step inequality of the Bell-weighted defect

Pure real-number lemmas for item (c) of the step inequality of the Bell-weighted defect under the random-edge
channel (`Designs/KCopies/Step6DefectShrinks/Scaled.lean`). Sector `(r + 1, r' + 1)`, `K0 = (r + 1) + (r' + 1)`
(`bellK0`), a set of size `a`, `Λ_a = 2 log((q^{a+1})^{2 K0}) = 4 K0 (a + 1) log q` (`stepLog`, `stepLog_eq`).

## Main definitions

* `crossIdx`, `crossLam`: the index constant `c = (q^{|B|})^{2 K0}` of the independent twirl of a set `B` and
  `Λ = 2 log c` (`crossLam_insert` for a set with one more site);
* `stepLam q δ = (1 + δ) · 2q/(q² + 1)`: the coefficient `λ` of the neighbour terms;
* `stepKappa q r r' R t β a = ((1 + R)(6 + 2Λ_a) + β(a)(1 + 1/t)(2 + t)) / q^a`: the defect coefficient `κ`;
* `stepBeta B0 N a = B0 (a + N)`: the Hellinger weights;
* `stepCS q r r' R B0 N t = (1 + R)(3 + 8 K0 log q) + B0 N (1 + 1/t)(2 + t)`: the uniform bound on `κ`;
* `SetChain.countConst λ = 2/(1 − λ) + 4 (2/(1 − λ) + 1) (4/(1 − λ) + 4/(1 − √λ)³)`: the constant of the weighted count
  of starts (`Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/StartBound.lean`).

## Main results

* `stepBeta_cond`: for `q ≥ 2`, `δ > 0`, `N ≥ 1`, `4(1 + δ) ≤ δ N`, `(1 + t)² ≤ 1 + δ/4`,
  `16 K0 log q ≤ δ B0` and `a ≥ 1`, both coefficient conditions
  `2Λ_a + (1 + t)² β(a) ≤ (1 + δ) β(a ∓ 1)` hold for `β = stepBeta B0 N`;
* `stepKappa_le`: under `q ≥ 2`, `R ≥ 0`, `t > 0`, `B0 ≥ 0`, `N ≥ 1`, `a ≥ 1`: `κ ≤ stepCS`.
-/

noncomputable section

namespace StrongKDesign

/-- `K0 = (r + 1) + (r' + 1)` as a real number. -/
def bellK0 (r r' : ℕ) : ℝ := ((r : ℝ) + 1) + ((r' : ℝ) + 1)

/-- `Λ_a = 2 log((q^{a+1})^{2 K0})`, the crossing constant of a set of size `a` (`crossLam` of `A ∪ {y}`). -/
def stepLog (q r r' a : ℕ) : ℝ := 2 * Real.log (((q : ℝ) ^ (a + 1)) ^ (2 * ((r + 1) + (r' + 1))))

/-- `λ = (1 + δ) · 2q/(q² + 1)`. -/
def stepLam (q : ℕ) (δ : ℝ) : ℝ := (1 + δ) * (2 * q / ((q : ℝ) ^ 2 + 1))

/-- `κ = ((1 + R)(6 + 2Λ_a) + β(a)(1 + 1/t)(2 + t)) / q^a`. -/
def stepKappa (q r r' : ℕ) (R t : ℝ) (β : ℕ → ℝ) (a : ℕ) : ℝ :=
  ((1 + R) * (6 + 2 * stepLog q r r' a) + β a * (1 + 1 / t) * (2 + t)) / (q : ℝ) ^ a

/-- `β(a) = B0 (a + N)`. -/
def stepBeta (B0 N : ℝ) (a : ℕ) : ℝ := B0 * ((a : ℝ) + N)

/-- `cS = (1 + R)(3 + 8 K0 log q) + B0 N (1 + 1/t)(2 + t)`. -/
def stepCS (q r r' : ℕ) (R B0 N t : ℝ) : ℝ :=
  (1 + R) * (3 + 8 * bellK0 r r' * Real.log q) + B0 * N * (1 + 1 / t) * (2 + t)

theorem bellK0_pos (r r' : ℕ) : 0 < bellK0 r r' := by
  unfold bellK0
  positivity

theorem stepLog_eq (q r r' a : ℕ) : stepLog q r r' a = 4 * bellK0 r r' * ((a : ℝ) + 1) * Real.log q := by
  unfold stepLog bellK0
  rw [Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem stepBeta_nonneg {B0 N : ℝ} (hB0 : 0 ≤ B0) (hN : 0 ≤ N) (a : ℕ) : 0 ≤ stepBeta B0 N a := by
  unfold stepBeta
  have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  exact mul_nonneg hB0 (by linarith)

/-- `a + 1 ≤ q^a` for `q ≥ 2`. -/
theorem add_one_le_pow_of_two_le {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : (a : ℝ) + 1 ≤ (q : ℝ) ^ a := by
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
  have h2 : (2 : ℝ) ^ a ≤ (q : ℝ) ^ a := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) a
  have h3 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h3, mul_one] at h1
  linarith

theorem log_nonneg_of_two_le {q : ℕ} (hq : 2 ≤ q) : 0 ≤ Real.log q :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))

/-- `16 K0 log q ≤ δ B0` with `δ > 0` forces `B0 ≥ 0`. -/
theorem stepB0_nonneg {q r r' : ℕ} (hq : 2 ≤ q) {δ B0 : ℝ} (hδ : 0 < δ)
    (hB0 : 16 * bellK0 r r' * Real.log q ≤ δ * B0) : 0 ≤ B0 := by
  have hL := log_nonneg_of_two_le hq
  have hK := bellK0_pos r r'
  have h0 : 0 ≤ 16 * bellK0 r r' * Real.log q := by positivity
  by_contra h
  push Not at h
  have := mul_neg_of_pos_of_neg hδ h
  linarith

/-- **(c), the coefficient conditions** for `β(a) = B0 (a + N)`. -/
theorem stepBeta_cond {q r r' : ℕ} (hq : 2 ≤ q) {δ t B0 N : ℝ} (hδ : 0 < δ) (hN1 : 1 ≤ N)
    (hN : 4 * (1 + δ) ≤ δ * N) (ht : (1 + t) ^ 2 ≤ 1 + δ / 4)
    (hB0 : 16 * bellK0 r r' * Real.log q ≤ δ * B0) {a : ℕ} (ha : 1 ≤ a) :
    2 * stepLog q r r' a + (1 + t) ^ 2 * stepBeta B0 N a ≤ (1 + δ) * stepBeta B0 N (a - 1) ∧
      2 * stepLog q r r' a + (1 + t) ^ 2 * stepBeta B0 N a ≤ (1 + δ) * stepBeta B0 N (a + 1) := by
  have hL := log_nonneg_of_two_le hq
  have hK := bellK0_pos r r'
  have hKL : 0 ≤ bellK0 r r' * Real.log q := mul_nonneg hK.le hL
  have hB0pos := stepB0_nonneg hq hδ hB0
  have hx : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  have hxN : 0 ≤ (a : ℝ) + N := by linarith
  have hβ0 : 0 ≤ B0 * ((a : ℝ) + N) := mul_nonneg hB0pos hxN
  rw [stepLog_eq]
  unfold stepBeta
  rw [hcast]
  push_cast
  have hA : 16 * bellK0 r r' * Real.log q * (((a : ℝ) + N) / 2) ≤ δ * B0 * (((a : ℝ) + N) / 2) :=
    mul_le_mul_of_nonneg_right hB0 (by linarith)
  have hB : bellK0 r r' * Real.log q * ((a : ℝ) + 1) ≤ bellK0 r r' * Real.log q * ((a : ℝ) + N) :=
    mul_le_mul_of_nonneg_left (by linarith) hKL
  have hC : (1 + t) ^ 2 * (B0 * ((a : ℝ) + N)) ≤ (1 + δ / 4) * (B0 * ((a : ℝ) + N)) :=
    mul_le_mul_of_nonneg_right ht hβ0
  have hδx : 0 ≤ δ * (a : ℝ) := mul_nonneg hδ.le (by linarith)
  have hD0 : δ / 2 * ((a : ℝ) + N) ≤ (1 + δ) * ((a : ℝ) - 1 + N) - (1 + δ / 4) * ((a : ℝ) + N) := by
    linarith
  have hD : B0 * (δ / 2 * ((a : ℝ) + N)) ≤
      B0 * ((1 + δ) * ((a : ℝ) - 1 + N) - (1 + δ / 4) * ((a : ℝ) + N)) :=
    mul_le_mul_of_nonneg_left hD0 hB0pos
  have h1 : 2 * (4 * bellK0 r r' * ((a : ℝ) + 1) * Real.log q) + (1 + t) ^ 2 * (B0 * ((a : ℝ) + N)) ≤
      (1 + δ) * (B0 * ((a : ℝ) - 1 + N)) := by
    linarith
  refine ⟨h1, ?_⟩
  have hE : (1 + δ) * (B0 * ((a : ℝ) - 1 + N)) ≤ (1 + δ) * (B0 * ((a : ℝ) + 1 + N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB0pos) (by linarith)
  linarith

/-- **(c), the bound on `κ`**: `κ ≤ cS` for `β(a) = B0 (a + N)`. -/
theorem stepKappa_le {q r r' : ℕ} (hq : 2 ≤ q) {R t B0 N : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (hB0 : 0 ≤ B0)
    (hN1 : 1 ≤ N) {a : ℕ} (ha : 1 ≤ a) :
    stepKappa q r r' R t (stepBeta B0 N) a ≤ stepCS q r r' R B0 N t := by
  have hL := log_nonneg_of_two_le hq
  have hK := bellK0_pos r r'
  have hQ := add_one_le_pow_of_two_le hq a
  have hx : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hQpos : (0 : ℝ) < (q : ℝ) ^ a := by linarith
  have hc : 0 ≤ (1 + 1 / t) * (2 + t) := by positivity
  have h8 : 0 ≤ 8 * bellK0 r r' * Real.log q := mul_nonneg (by linarith) hL
  unfold stepKappa stepCS stepBeta
  rw [stepLog_eq, div_le_iff₀ hQpos]
  have h1 : (1 + R) * 6 ≤ (1 + R) * (3 * (q : ℝ) ^ a) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (1 + R) * (8 * bellK0 r r' * Real.log q * ((a : ℝ) + 1)) ≤
      (1 + R) * (8 * bellK0 r r' * Real.log q * (q : ℝ) ^ a) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ h8) (by linarith)
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hNQ1 : N * ((a : ℝ) + 1) ≤ N * (q : ℝ) ^ a := mul_le_mul_of_nonneg_left hQ hN0
  have hNQ2 : 1 * (a : ℝ) ≤ N * (a : ℝ) := mul_le_mul_of_nonneg_right hN1 (by linarith)
  have hNQ : (a : ℝ) + N ≤ N * (q : ℝ) ^ a := by linarith
  have h3 : B0 * ((1 + 1 / t) * (2 + t)) * ((a : ℝ) + N) ≤ B0 * ((1 + 1 / t) * (2 + t)) * (N * (q : ℝ) ^ a) :=
    mul_le_mul_of_nonneg_left hNQ (mul_nonneg hB0 hc)
  linarith

/-! ## The constant of one crossing gate -/

section CrossingConstant

variable {n : ℕ}

/-- The index constant `c_B = (q^{|B|})^{2((r+1)+(r'+1))}` of `F_B` in the sector `(r + 1, r' + 1)`. -/
def crossIdx (q r r' : ℕ) (B : Finset (Fin n)) : ℝ :=
  ((q : ℝ) ^ B.card) ^ (2 * ((r + 1) + (r' + 1)))

/-- `Λ_B = 2 log c_B = log c_B²`, the logarithmic constant of the crossing estimate. -/
def crossLam (q r r' : ℕ) (B : Finset (Fin n)) : ℝ :=
  2 * Real.log (crossIdx q r r' B)

theorem crossLam_eq (q r r' : ℕ) (B : Finset (Fin n)) :
    crossLam q r r' B = 2 * Real.log (((q : ℝ) ^ B.card) ^ (2 * ((r + 1) + (r' + 1)))) := rfl

theorem one_le_crossIdx {q : ℕ} (hq : 1 ≤ q) (r r' : ℕ) (B : Finset (Fin n)) : 1 ≤ crossIdx q r r' B := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold crossIdx
  exact one_le_pow₀ (one_le_pow₀ hq1)

theorem crossIdx_mono {q : ℕ} (hq : 1 ≤ q) (r r' : ℕ) {B L : Finset (Fin n)} (h : B ⊆ L) :
    crossIdx q r r' B ≤ crossIdx q r r' L := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc : B.card ≤ L.card := Finset.card_le_card h
  have h1 : (q : ℝ) ^ B.card ≤ (q : ℝ) ^ L.card := pow_le_pow_right₀ hq1 hc
  have h0 : (0 : ℝ) ≤ (q : ℝ) ^ B.card := by positivity
  unfold crossIdx
  exact pow_le_pow_left₀ h0 h1 _

theorem crossLam_nonneg {q : ℕ} (hq : 1 ≤ q) (r r' : ℕ) (B : Finset (Fin n)) : 0 ≤ crossLam q r r' B := by
  have h := Real.log_nonneg (one_le_crossIdx hq r r' B)
  unfold crossLam
  linarith

theorem log_crossIdx_sq (q r r' : ℕ) (B : Finset (Fin n)) :
    Real.log (crossIdx q r r' B ^ 2) = crossLam q r r' B := by
  have h2 : Real.log (crossIdx q r r' B ^ 2) = 2 * Real.log (crossIdx q r r' B) := by
    rw [Real.log_pow]
    norm_num
  rw [h2]
  rfl

end CrossingConstant

section CrossingInsert

theorem crossLam_insert {n q r r' : ℕ} {A : Finset (Fin n)} {y : Fin n} (hy : y ∉ A) :
    crossLam q r r' (insert y A) = stepLog q r r' A.card := by
  rw [crossLam_eq, Finset.card_insert_of_notMem hy]
  rfl

end CrossingInsert

/-! ## The constant of the weighted count -/

namespace SetChain

/-- The constant of the weighted count. -/
def countConst (lam : ℝ) : ℝ :=
  2 / (1 - lam) + 4 * (2 / (1 - lam) + 1) * (4 / (1 - lam) + 4 / (1 - Real.sqrt lam) ^ 3)

end SetChain

end StrongKDesign

end
