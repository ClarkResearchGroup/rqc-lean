import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import ExactEntropy.FluctSimple

/-!
# Lemma m2, eq. (Em2sq): the algebraic/analytic Steps 1–3

We formalise the three estimates behind
`d² E m̂₂² = Σ_μ χ_μ n_μ ζ_μ^t ≤ d² · Mb(d, τ, ε)` for the five labels
`μ ∈ {(4), (3,1), (2,2), (2,1,1), (1⁴)}` with characters `χ = (1,−1,2,−1,1)`, contents
`c_μ = (6, 2, 0, −2, −6)` and Weyl dimensions `n_μ`.

* **Step 1** (`zeta_hat_close`): given the five exact expansions of `ζ_μ` in the power sums
  `p₂, p₃, p₄` (AX5 of the plan), `|ζ_μ − ζ̂_μ| ≤ 13 κ ε / d²` with
  `ζ̂_μ = 1 + (κ/d)(c_μ − 6/d)`, `κ = d p₂/(d² − 1)`, for `d ≥ 8`, `ε ≤ 1/33`.
* **Step 2** (`newton_identity`, `divdiff_bound`): the Newton divided-difference identity at the
  fixed nodes `(6, 2, 0, −2, −6)`, with the coefficients `λ_r`, and the bound
  `|f[c₀..c_r]| ≤ (κ t/d)^r / r! · (1 + 6κ/d)^t` for `f(x) = (1 − 6κ/d² + κ x/d)^t`, obtained
  algebraically through complete homogeneous symmetric polynomials (`hsym`), no Rolle.
* **Step 3** (`abs_pow_sub_pow_le`, `Em2sq_bound`): `|a^t − b^t| ≤ t |a − b| max(a,b)^{t−1}` and the
  final assembly landing exactly on `FluctSimple.Mb d (κ t) ε`. The constant `33/5` needs `d ≥ 9`
  (`13(d²+1)/(2d²) ≤ 33/5 ⟺ d² ≥ 65`); the paper's `d ≥ 8` is off by a hair (`6.6016 > 6.6`).

One bookkeeping remark on the paper's Step 2: it says `|λ_r| ≤ Λ_r d^{2+r}` and then "gains two
factors of `d`"; what is actually used (and proved here) is `|λ₃| ≤ 16 d⁴`, `|λ₄| ≤ 96 d⁴`
(`λ₃ = −16 d(d−1)(d−2)(d−5)`, `λ₄ = 96 d(d−1)(d−2)(d−3)` are quartic), which gives the stated
`8τ³/(3d) + 4τ⁴/d²` directly.
-/

open Real Finset

namespace CChannel

/-! ### Complete homogeneous symmetric polynomials -/

/-- Complete homogeneous symmetric polynomial `h_n` of a list of reals:
`h_0 = 1`, `h_{n+1}(∅) = 0`, `h_{n+1}(x, Y) = x h_n(x, Y) + h_{n+1}(Y)`. -/
def hsym : ℕ → List ℝ → ℝ
  | 0, _ => 1
  | _ + 1, [] => 0
  | n + 1, x :: Y => x * hsym n (x :: Y) + hsym (n + 1) Y

theorem hsym_zero (L : List ℝ) : hsym 0 L = 1 := by cases L <;> simp [hsym]

theorem hsym_succ_nil (n : ℕ) : hsym (n + 1) [] = 0 := by simp [hsym]

theorem hsym_succ_cons (n : ℕ) (x : ℝ) (Y : List ℝ) :
    hsym (n + 1) (x :: Y) = x * hsym n (x :: Y) + hsym (n + 1) Y := by rw [hsym]

theorem hsym_singleton (n : ℕ) (x : ℝ) : hsym n [x] = x ^ n := by
  induction n with
  | zero => simp [hsym]
  | succ n ih => rw [hsym_succ_cons, ih, hsym_succ_nil]; ring

/-- Difference-quotient identity: `h_{n+1}(x, Y) − h_{n+1}(y, Y) = (x − y) h_n(x, y, Y)`. -/
theorem hsym_succ_sub (n : ℕ) (x y : ℝ) (Y : List ℝ) :
    hsym (n + 1) (x :: Y) - hsym (n + 1) (y :: Y) = (x - y) * hsym n (x :: y :: Y) := by
  induction n with
  | zero => simp [hsym]
  | succ n ih =>
    rw [hsym_succ_cons (n+1) x Y, hsym_succ_cons (n+1) y Y, hsym_succ_cons n x (y :: Y)]
    linear_combination x * ih

/-- Bound: if all entries have `|z| ≤ M` then `|h_n(x, Y)| ≤ C(n + |Y|, |Y|) M^n`. -/
theorem abs_hsym_le (M : ℝ) (hM : 0 ≤ M) :
    ∀ (n : ℕ) (x : ℝ) (Y : List ℝ), (∀ z ∈ x :: Y, |z| ≤ M) →
      |hsym n (x :: Y)| ≤ ((n + Y.length).choose Y.length : ℝ) * M ^ n := by
  intro n
  induction n with
  | zero => intro x Y _; simp [hsym_zero]
  | succ n ih =>
    intro x Y
    induction Y generalizing x with
    | nil =>
      intro h
      have hx : |x| ≤ M := h x (by simp)
      rw [hsym_succ_cons, hsym_succ_nil, add_zero, abs_mul, hsym_singleton, abs_pow]
      simp only [List.length_nil, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      calc |x| * |x| ^ n ≤ M * M ^ n := by gcongr
        _ = M ^ (n + 1) := by ring
    | cons y Y' ihY =>
      intro h
      have hx : |x| ≤ M := h x (by simp)
      have h1 : ∀ z ∈ y :: Y', |z| ≤ M := fun z hz => h z (by simp [hz])
      have hA := ih x (y :: Y') h
      have hB := ihY y h1
      rw [hsym_succ_cons]
      calc |x * hsym n (x :: y :: Y') + hsym (n + 1) (y :: Y')|
          ≤ |x * hsym n (x :: y :: Y')| + |hsym (n + 1) (y :: Y')| := abs_add_le _ _
        _ = |x| * |hsym n (x :: y :: Y')| + |hsym (n + 1) (y :: Y')| := by rw [abs_mul]
        _ ≤ M * (((n + (y :: Y').length).choose (y :: Y').length : ℝ) * M ^ n)
              + ((n + 1 + Y'.length).choose Y'.length : ℝ) * M ^ (n + 1) := by gcongr
        _ = ((n + (y :: Y').length).choose (y :: Y').length
              + (n + 1 + Y'.length).choose Y'.length : ℕ) * M ^ (n + 1) := by push_cast; ring
        _ = ((n + 1 + (y :: Y').length).choose (y :: Y').length : ℝ) * M ^ (n + 1) := by
          congr 2
          simp only [List.length_cons]
          rw [show n + 1 + (Y'.length + 1) = (n + 1 + Y'.length) + 1 by ring,
            Nat.choose_succ_succ' (n + 1 + Y'.length) Y'.length]
          rw [show n + (Y'.length + 1) = n + 1 + Y'.length by ring]
          ring

/-- `hsym` with an integer degree (`0` for negative degree), so that the difference-quotient
identity holds uniformly. -/
noncomputable def hsZ (n : ℤ) (L : List ℝ) : ℝ := if 0 ≤ n then hsym n.toNat L else 0

theorem hsZ_sub (n : ℤ) (x y : ℝ) (Y : List ℝ) :
    hsZ n (x :: Y) - hsZ n (y :: Y) = (x - y) * hsZ (n - 1) (x :: y :: Y) := by
  unfold hsZ
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [ite_eq_right (not_le.mpr hn), ite_eq_right (not_le.mpr hn), ite_eq_right (not_le.mpr (by omega))]; ring
  · rw [ite_eq_left le_rfl, ite_eq_left le_rfl, ite_eq_right (by norm_num)]
    simp [hsym_zero]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    subst hm
    have h1 : (0 : ℤ) ≤ (m : ℤ) + 1 := by omega
    have h2 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have h3 : (0 : ℤ) ≤ (m : ℤ) + 1 - 1 := by omega
    have h4 : ((m : ℤ) + 1 - 1).toNat = m := by omega
    rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h3, h2, h4]
    exact hsym_succ_sub m x y Y

/-! ### Divided differences -/

/-- Divided differences of `g` at a list of nodes, via the recursion
`g[x, y, ys] = (g[x, ys] − g[y, ys])/(x − y)`. -/
noncomputable def dd (g : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [x] => g x
  | x :: y :: ys => (dd g (x :: ys) - dd g (y :: ys)) / (x - y)
termination_by L => L.length

theorem dd_singleton (g : ℝ → ℝ) (x : ℝ) : dd g [x] = g x := by simp [dd]

theorem dd_cons_cons (g : ℝ → ℝ) (x y : ℝ) (ys : List ℝ) :
    dd g (x :: y :: ys) = (dd g (x :: ys) - dd g (y :: ys)) / (x - y) := by
  rw [dd]

/-- Divided differences of `x ↦ (a + b x)^t` at distinct nodes are `b^r h_{t−r}` of the values
`a + b x_i` (with `h` of negative degree read as `0`). -/
theorem dd_affine_pow (a b : ℝ) (t : ℕ) :
    ∀ (ys : List ℝ) (x : ℝ), (x :: ys).Nodup →
      dd (fun z => (a + b * z) ^ t) (x :: ys)
        = b ^ ys.length * hsZ ((t : ℤ) - ys.length) (List.map (fun z => a + b * z) (x :: ys)) := by
  intro ys
  induction ys with
  | nil =>
    intro x _
    simp [dd_singleton, hsZ, hsym_singleton]
  | cons y ys ih =>
    intro x hnd
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hxy : x ≠ y := by
      rintro rfl
      exact hnd.1 (by simp)
    have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hnd1 : (x :: ys).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hnd.1 (List.mem_cons_of_mem _ h), hnd.2.2⟩
    have hnd2 : (y :: ys).Nodup := List.nodup_cons.mpr hnd.2
    rw [dd_cons_cons, ih x hnd1, ih y hnd2, ← mul_sub]
    simp only [List.map_cons]
    rw [hsZ_sub]
    have hfxy : (a + b * x) - (a + b * y) = b * (x - y) := by ring
    rw [hfxy]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [show (t : ℤ) - ((ys.length : ℤ) + 1) = (t : ℤ) - ys.length - 1 by ring, pow_succ]
    field_simp

/-- The divided-difference bound for `x ↦ (a + b x)^t`, `b ≥ 0`, at `r + 1` distinct nodes whose
values `a + b x_i` are bounded by `M ≥ 1` in absolute value:
`|g[x₀..x_r]| ≤ (b t)^r / r! · M^t`. -/
theorem abs_dd_affine_pow_le (a b : ℝ) (hb : 0 ≤ b) (t r : ℕ) (M : ℝ) (hM1 : 1 ≤ M)
    (L : List ℝ) (hL : L.length = r + 1) (hnd : L.Nodup)
    (hbnd : ∀ z ∈ L, |a + b * z| ≤ M) :
    |dd (fun z => (a + b * z) ^ t) L| ≤ (b * t) ^ r / r.factorial * M ^ t := by
  obtain ⟨x, ys, rfl⟩ : ∃ x ys, L = x :: ys := by
    cases L with
    | nil => simp at hL
    | cons x ys => exact ⟨x, ys, rfl⟩
  have hr : ys.length = r := by simpa using hL
  rw [dd_affine_pow a b t ys x hnd, hr, abs_mul, abs_pow, abs_of_nonneg hb]
  have hM0 : 0 ≤ M := by linarith
  by_cases hrt : r ≤ t
  · have hnn : (0 : ℤ) ≤ (t : ℤ) - r := by omega
    have hkey : |hsZ ((t : ℤ) - r) (List.map (fun z => a + b * z) (x :: ys))|
        ≤ (t.choose r : ℝ) * M ^ (t - r) := by
      unfold hsZ
      rw [ite_eq_left hnn, List.map_cons]
      have hmem : ∀ z ∈ (a + b * x) :: List.map (fun z => a + b * z) ys, |z| ≤ M := by
        intro z hz
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hbnd x (by simp)
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
          exact hbnd w (by simp [hw])
      have h := abs_hsym_le M hM0 ((t : ℤ) - r).toNat (a + b * x)
        (List.map (fun z => a + b * z) ys) hmem
      have htn : ((t : ℤ) - r).toNat = t - r := by omega
      rw [htn, List.length_map, hr, Nat.sub_add_cancel hrt] at h
      rw [htn]
      exact h
    calc b ^ r * |hsZ ((t : ℤ) - r) (List.map (fun z => a + b * z) (x :: ys))|
        ≤ b ^ r * ((t.choose r : ℝ) * M ^ (t - r)) := by gcongr
      _ ≤ b ^ r * ((t : ℝ) ^ r / r.factorial * M ^ t) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (Nat.choose_le_pow_div r t) (pow_le_pow_right₀ hM1 (Nat.sub_le t r))
            (by positivity) (by positivity)
      _ = (b * t) ^ r / r.factorial * M ^ t := by ring
  · have hneg : ¬ (0 : ℤ) ≤ (t : ℤ) - r := by omega
    have h0 : hsZ ((t : ℤ) - r) (List.map (fun z => a + b * z) (x :: ys)) = 0 := by
      unfold hsZ; rw [ite_eq_right hneg]
    rw [h0, abs_zero, mul_zero]
    positivity

/-- **Step 2, divided-difference bound.** For `f(x) = (1 − 6κ/d² + κ x/d)^t` and `r + 1` distinct
nodes in `[−6, 6]`, `|f[x₀..x_r]| ≤ (κ t/d)^r / r! · (1 + 6κ/d)^t`. -/
theorem divdiff_bound (κ d : ℝ) (hκ : 0 ≤ κ) (hd : 8 ≤ d) (hκd : 3 * κ ≤ d ^ 2) (t r : ℕ)
    (g : ℝ → ℝ) (hg : g = fun x => (1 - 6 * κ / d ^ 2 + κ / d * x) ^ t)
    (L : List ℝ) (hL : L.length = r + 1) (hnd : L.Nodup) (h6 : ∀ z ∈ L, |z| ≤ 6) :
    |dd g L| ≤ (κ * t / d) ^ r / r.factorial * (1 + 6 * κ / d) ^ t := by
  have hd0 : 0 < d := by linarith
  have hb : 0 ≤ κ / d := by positivity
  have hM1 : 1 ≤ 1 + 6 * κ / d := by
    have : 0 ≤ 6 * κ / d := by positivity
    linarith
  have hbnd : ∀ z ∈ L, |1 - 6 * κ / d ^ 2 + κ / d * z| ≤ 1 + 6 * κ / d := by
    intro z hz
    have hz6 := h6 z hz
    have hA : |1 - 6 * κ / d ^ 2| ≤ 1 := by
      rw [abs_le]
      have h1 : 0 ≤ 6 * κ / d ^ 2 := by positivity
      have h2 : 6 * κ / d ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      constructor <;> linarith
    calc |1 - 6 * κ / d ^ 2 + κ / d * z| ≤ |1 - 6 * κ / d ^ 2| + |κ / d * z| := abs_add_le _ _
      _ = |1 - 6 * κ / d ^ 2| + κ / d * |z| := by rw [abs_mul, abs_of_nonneg hb]
      _ ≤ 1 + κ / d * 6 := by gcongr
      _ = 1 + 6 * κ / d := by ring
  have h := abs_dd_affine_pow_le (1 - 6 * κ / d ^ 2) (κ / d) hb t r (1 + 6 * κ / d) hM1 L hL hnd hbnd
  rw [hg]
  convert h using 3
  ring

/-! ### Step 3: `|a^t − b^t| ≤ t |a − b| max(a,b)^{t−1}` -/

theorem abs_pow_sub_pow_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℕ) :
    |a ^ t - b ^ t| ≤ t * |a - b| * (max a b) ^ (t - 1) := by
  rw [← geom_sum₂_mul a b t, abs_mul]
  have hM : ∀ i ∈ range t, |a ^ i * b ^ (t - 1 - i)| ≤ (max a b) ^ (t - 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [abs_of_nonneg (by positivity)]
    calc a ^ i * b ^ (t - 1 - i) ≤ (max a b) ^ i * (max a b) ^ (t - 1 - i) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (max a b) ^ (t - 1) := by rw [← pow_add]; congr 1; omega
  calc |∑ i ∈ range t, a ^ i * b ^ (t - 1 - i)| * |a - b|
      ≤ (∑ i ∈ range t, |a ^ i * b ^ (t - 1 - i)|) * |a - b| := by
        gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ (∑ i ∈ range t, (max a b) ^ (t - 1)) * |a - b| := by
        gcongr with i hi; exact hM i hi
    _ = t * |a - b| * (max a b) ^ (t - 1) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ### Weyl dimensions and the Newton identity at the nodes `(6, 2, 0, −2, −6)` -/

/-- `n_{(4)} = C(d+3, 4)`. -/
noncomputable def n4R (d : ℝ) : ℝ := d * (d + 1) * (d + 2) * (d + 3) / 24
/-- `n_{(3,1)}`. -/
noncomputable def n31R (d : ℝ) : ℝ := (d + 2) * (d + 1) * d * (d - 1) / 8
/-- `n_{(2,2)}`. -/
noncomputable def n22R (d : ℝ) : ℝ := d ^ 2 * (d ^ 2 - 1) / 12
/-- `n_{(2,1,1)}`. -/
noncomputable def n211R (d : ℝ) : ℝ := (d + 1) * d * (d - 1) * (d - 2) / 8
/-- `n_{(1⁴)} = C(d, 4)`. -/
noncomputable def n1111R (d : ℝ) : ℝ := d * (d - 1) * (d - 2) * (d - 3) / 24

theorem sum_abs_chi_nR (d : ℝ) :
    n4R d + n31R d + 2 * n22R d + n211R d + n1111R d = d ^ 2 * (d ^ 2 + 1) / 2 := by
  unfold n4R n31R n22R n211R n1111R; ring

theorem sum_chi_nR (d : ℝ) :
    n4R d - n31R d + 2 * n22R d - n211R d + n1111R d = d ^ 2 := by
  unfold n4R n31R n22R n211R n1111R; ring

/-- **Step 2, Newton identity** at the nodes `(6, 2, 0, −2, −6)`, for arbitrary values
`f₀, …, f₄`: `Σ_μ χ_μ n_μ f_μ = Σ_r f[c₀..c_r] λ_r` with the explicit divided differences and
`λ₀ = d²`, `λ₁ = 2d(d−1)(d−2)`, `λ₂ = 2d(d−1)(d²−7d+16)`, `λ₃ = −16d(d−1)(d−2)(d−5)`,
`λ₄ = 96 d(d−1)(d−2)(d−3)`. -/
theorem newton_identity (d f0 f1 f2 f3 f4 : ℝ) :
    n4R d * f0 - n31R d * f1 + 2 * n22R d * f2 - n211R d * f3 + n1111R d * f4
      = f0 * d ^ 2 + (f0 - f1) / 4 * (2 * d * (d - 1) * (d - 2))
        + (f0 / 24 - f1 / 8 + f2 / 12) * (2 * d * (d - 1) * (d ^ 2 - 7 * d + 16))
        + (f0 / 192 - f1 / 32 + f2 / 24 - f3 / 64) * (-16 * d * (d - 1) * (d - 2) * (d - 5))
        + (f0 / 2304 - f1 / 256 + f2 / 144 - f3 / 256 + f4 / 2304)
            * (96 * d * (d - 1) * (d - 2) * (d - 3)) := by
  unfold n4R n31R n22R n211R n1111R; ring

/-- The Newton identity in terms of `dd`. -/
theorem newton_identity_dd (d : ℝ) (g : ℝ → ℝ) :
    n4R d * g 6 - n31R d * g 2 + 2 * n22R d * g 0 - n211R d * g (-2) + n1111R d * g (-6)
      = dd g [6] * d ^ 2 + dd g [6, 2] * (2 * d * (d - 1) * (d - 2))
        + dd g [6, 2, 0] * (2 * d * (d - 1) * (d ^ 2 - 7 * d + 16))
        + dd g [6, 2, 0, -2] * (-16 * d * (d - 1) * (d - 2) * (d - 5))
        + dd g [6, 2, 0, -2, -6] * (96 * d * (d - 1) * (d - 2) * (d - 3)) := by
  simp only [dd_cons_cons, dd_singleton]
  unfold n4R n31R n22R n211R n1111R
  norm_num
  ring

/-! ### Step 1: `|ζ_μ − ζ̂_μ| ≤ 13 κ ε / d²` -/

/-- Generic Step-1 estimate: if `Θ = (c₁ p₃ + c₂ p₄ + c₃ p₂²)/D` with `|c_i| ≤ cA, cB, cC`, and the
`ε`-free key inequality `(cA + (cB + cC d)/33) d(d²−1) ≤ 13 D` holds, then `|Θ| ≤ 13 κ ε/d²`. -/
theorem theta_bound_aux (d ε κ p2 p3 p4 Θ D c1 c2 c3 cA cB cC : ℝ) (hd : 8 ≤ d)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hp2 : 0 ≤ p2) (hp2ε : p2 ≤ d * ε ^ 2)
    (hp3 : |p3| ≤ ε * p2) (hp4 : |p4| ≤ ε ^ 2 * p2) (hκ : κ = d * p2 / (d ^ 2 - 1))
    (hΘ : Θ = (c1 * p3 + c2 * p4 + c3 * p2 ^ 2) / D) (hD : 0 < D)
    (hA : |c1| ≤ cA) (hB : |c2| ≤ cB) (hC : |c3| ≤ cC)
    (hkey : (cA + (cB + cC * d) * (1 / 33)) * (d * (d ^ 2 - 1)) ≤ 13 * D) :
    |Θ| ≤ 13 * κ * ε / d ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hd21 : 0 < d ^ 2 - 1 := by nlinarith
  have hpos : 0 < d * (d ^ 2 - 1) := by positivity
  have hcA : 0 ≤ cA := le_trans (abs_nonneg _) hA
  have hcB : 0 ≤ cB := le_trans (abs_nonneg _) hB
  have hcC : 0 ≤ cC := le_trans (abs_nonneg _) hC
  have hp22 : p2 ^ 2 ≤ d * ε ^ 2 * p2 := by
    have := mul_le_mul_of_nonneg_left hp2ε hp2
    nlinarith
  have hN : |c1 * p3 + c2 * p4 + c3 * p2 ^ 2| ≤ cA * |p3| + cB * |p4| + cC * p2 ^ 2 := by
    calc |c1 * p3 + c2 * p4 + c3 * p2 ^ 2| ≤ |c1 * p3 + c2 * p4| + |c3 * p2 ^ 2| := abs_add_le _ _
      _ ≤ |c1 * p3| + |c2 * p4| + |c3 * p2 ^ 2| := by gcongr; exact abs_add_le _ _
      _ = |c1| * |p3| + |c2| * |p4| + |c3| * p2 ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, sq_abs]
      _ ≤ cA * |p3| + cB * |p4| + cC * p2 ^ 2 := by gcongr
  have hX : |c1 * p3 + c2 * p4 + c3 * p2 ^ 2| ≤ (cA + cB * ε + cC * d * ε) * (ε * p2) := by
    calc |c1 * p3 + c2 * p4 + c3 * p2 ^ 2| ≤ cA * |p3| + cB * |p4| + cC * p2 ^ 2 := hN
      _ ≤ cA * (ε * p2) + cB * (ε ^ 2 * p2) + cC * (d * ε ^ 2 * p2) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp3 hcA)
            (mul_le_mul_of_nonneg_left hp4 hcB)) (mul_le_mul_of_nonneg_left hp22 hcC)
      _ = (cA + cB * ε + cC * d * ε) * (ε * p2) := by ring
  have hε' : cA + cB * ε + cC * d * ε ≤ cA + (cB + cC * d) * (1 / 33) := by
    have := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ cB + cC * d)
    linarith
  have hkey' : (cA + cB * ε + cC * d * ε) * (d * (d ^ 2 - 1)) ≤ 13 * D :=
    le_trans (mul_le_mul_of_nonneg_right hε' hpos.le) hkey
  have hrhs : 13 * κ * ε / d ^ 2 = 13 * (ε * p2) / (d * (d ^ 2 - 1)) := by
    rw [hκ]; field_simp
  rw [hΘ, abs_div, abs_of_pos hD, hrhs, div_le_div_iff₀ hD hpos]
  have hεp : 0 ≤ ε * p2 := mul_nonneg hε0 hp2
  calc |c1 * p3 + c2 * p4 + c3 * p2 ^ 2| * (d * (d ^ 2 - 1))
      ≤ ((cA + cB * ε + cC * d * ε) * (ε * p2)) * (d * (d ^ 2 - 1)) := by gcongr
    _ = (ε * p2) * ((cA + cB * ε + cC * d * ε) * (d * (d ^ 2 - 1))) := by ring
    _ ≤ (ε * p2) * (13 * D) := by gcongr
    _ = 13 * (ε * p2) * D := by ring

theorem key4 (d : ℝ) (hd : 8 ≤ d) :
    (8*(d+3) + (6 + 3*d)*(1/33)) * (d*(d^2-1)) ≤ 13*(d*(d+1)*(d+2)*(d+3)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ d = s + 8 := ⟨d - 8, by linarith, by ring⟩
  have h : 13*((s+8)*((s+8)+1)*((s+8)+2)*((s+8)+3))
      - (8*((s+8)+3) + (6 + 3*(s+8))*(1/33)) * ((s+8)*((s+8)^2-1))
      = 54/11*s^4 + 2320/11*s^3 + 36606/11*s^2 + 251972/11*s + 639648/11 := by ring
  have h0 : 0 ≤ 54/11*s^4 + 2320/11*s^3 + 36606/11*s^2 + 251972/11*s + 639648/11 := by
    positivity
  linarith

theorem key31 (d : ℝ) (hd : 8 ≤ d) :
    (8 + (2 + 1*d)*(1/33)) * (d*(d^2-1)) ≤ 13*(d*(d-1)*(d+1)*(d+2)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ d = s + 8 := ⟨d - 8, by linarith, by ring⟩
  have h : 13*((s+8)*((s+8)-1)*((s+8)+1)*((s+8)+2))
      - (8 + (2 + 1*(s+8))*(1/33)) * ((s+8)*((s+8)^2-1))
      = 428/33*s^4 + 14288/33*s^3 + 178132/33*s^2 + 982768/33*s + 674688/11 := by ring
  have h0 : 0 ≤ 428/33*s^4 + 14288/33*s^3 + 178132/33*s^2 + 982768/33*s + 674688/11 := by
    positivity
  linarith

theorem key22 (d : ℝ) (hd : 8 ≤ d) :
    (4*d + (0 + 3*d)*(1/33)) * (d*(d^2-1)) ≤ 13*(d^2*(d-1)*(d+1)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ d = s + 8 := ⟨d - 8, by linarith, by ring⟩
  have h : 13*((s+8)^2*((s+8)-1)*((s+8)+1))
      - (4*(s+8) + (0 + 3*(s+8))*(1/33)) * ((s+8)*((s+8)^2-1))
      = 98/11*s^4 + 3136/11*s^3 + 37534/11*s^2 + 199136/11*s + 395136/11 := by ring
  have h0 : 0 ≤ 98/11*s^4 + 3136/11*s^3 + 37534/11*s^2 + 199136/11*s + 395136/11 := by
    positivity
  linarith

theorem key211 (d : ℝ) (hd : 8 ≤ d) :
    (8 + (2 + 1*d)*(1/33)) * (d*(d^2-1)) ≤ 13*(d*(d-2)*(d-1)*(d+1)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ d = s + 8 := ⟨d - 8, by linarith, by ring⟩
  have h : 13*((s+8)*((s+8)-2)*((s+8)-1)*((s+8)+1))
      - (8 + (2 + 1*(s+8))*(1/33)) * ((s+8)*((s+8)^2-1))
      = 428/33*s^4 + 12572/33*s^3 + 136948/33*s^2 + 655012/33*s + 386400/11 := by ring
  have h0 : 0 ≤ 428/33*s^4 + 12572/33*s^3 + 136948/33*s^2 + 655012/33*s + 386400/11 := by
    positivity
  linarith

theorem key1111 (d : ℝ) (hd : 8 ≤ d) :
    (8*(d-3) + (6 + 3*d)*(1/33)) * (d*(d^2-1)) ≤ 13*(d*(d-3)*(d-2)*(d-1)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ d = s + 8 := ⟨d - 8, by linarith, by ring⟩
  have h : 13*((s+8)*((s+8)-3)*((s+8)-2)*((s+8)-1))
      - (8*((s+8)-3) + (6 + 3*(s+8))*(1/33)) * ((s+8)*((s+8)^2-1))
      = 54/11*s^4 + 1132/11*s^3 + 8094/11*s^2 + 21632/11*s + 13440/11 := by ring
  have h0 : 0 ≤ 54/11*s^4 + 1132/11*s^3 + 8094/11*s^2 + 21632/11*s + 13440/11 := by
    positivity
  linarith

/-- `κ = d p₂/(d² − 1) ≤ (4/3) ε²` when `p₂ ≤ d ε²` and `d ≥ 2`. -/
theorem kappa_le (d p2 ε κ : ℝ) (hd : 2 ≤ d) (hp2ε : p2 ≤ d * ε ^ 2)
    (hκ : κ = d * p2 / (d ^ 2 - 1)) : κ ≤ (4 / 3) * ε ^ 2 := by
  have hd21 : 0 < d ^ 2 - 1 := by nlinarith
  rw [hκ, div_le_iff₀ hd21]
  have h1 : d * p2 ≤ d * (d * ε ^ 2) := mul_le_mul_of_nonneg_left hp2ε (by linarith)
  have h2 : 0 ≤ ε ^ 2 := by positivity
  have h3 : d ^ 2 * ε ^ 2 ≤ (4 / 3) * ε ^ 2 * (d ^ 2 - 1) := by
    nlinarith [mul_nonneg h2 (by nlinarith : (0:ℝ) ≤ d ^ 2 - 4)]
  nlinarith

/-- **Step 1.** Given the five exact expansions of `ζ_μ` (AX5), with `|p₃| ≤ ε p₂`,
`|p₄| ≤ ε² p₂`, `p₂ ≤ d ε²` (i.e. `|c_i| ≤ ε`), `κ = d p₂/(d² − 1)`, `d ≥ 8`, `ε ≤ 1/33`:
`|ζ_μ − ζ̂_μ| ≤ 13 κ ε / d²` for all five labels, where `ζ̂_μ = 1 + (κ/d)(c_μ − 6/d)`. -/
theorem zeta_hat_close (d : ℝ) (hd : 8 ≤ d) (p2 p3 p4 ε κ : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hp2 : 0 ≤ p2) (hp2ε : p2 ≤ d * ε ^ 2) (hp3 : |p3| ≤ ε * p2) (hp4 : |p4| ≤ ε ^ 2 * p2)
    (hκ : κ = d * p2 / (d ^ 2 - 1)) :
    |(1 + 12*(p2/2)/(d*(d+1)) + 24*(p3/3)/(d*(d+1)*(d+2))
        + 24*(p4/4 + p2^2/8)/(d*(d+1)*(d+2)*(d+3)))
      - (1 + κ/d*(6 - 6/d))| ≤ 13*κ*ε/d^2 ∧
    |(1 + 8*(p2/2)/(d*(d+1)) - 4*(p2/2)/(d*(d-1)) + 8*(p3/3)/(d*(d+1)*(d+2))
        - 8*(p3/3)/((d-1)*d*(d+1)) - 8*(p4/4 + p2^2/8)/((d-1)*d*(d+1)*(d+2)))
      - (1 + κ/d*(2 - 6/d))| ≤ 13*κ*ε/d^2 ∧
    |(1 + 6*(p2/2)/(d*(d+1)) - 6*(p2/2)/(d*(d-1)) - 12*(p3/3)/((d-1)*d*(d+1))
        + 12*(p2^2/4)/(d^2*(d^2-1)))
      - (1 + κ/d*(0 - 6/d))| ≤ 13*κ*ε/d^2 ∧
    |(1 + 4*(p2/2)/(d*(d+1)) - 8*(p2/2)/(d*(d-1)) - 8*(p3/3)/((d-1)*d*(d+1))
        + 8*(p3/3)/(d*(d-1)*(d-2)) + 8*(p4/4 - p2^2/8)/((d-2)*(d-1)*d*(d+1)))
      - (1 + κ/d*(-2 - 6/d))| ≤ 13*κ*ε/d^2 ∧
    |(1 - 12*(p2/2)/(d*(d-1)) + 24*(p3/3)/(d*(d-1)*(d-2))
        + 24*(-p4/4 + p2^2/8)/(d*(d-1)*(d-2)*(d-3)))
      - (1 + κ/d*(-6 - 6/d))| ≤ 13*κ*ε/d^2 := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hd3 : 0 < d - 3 := by linarith
  have hdp1 : 0 < d + 1 := by linarith
  have hdp2 : 0 < d + 2 := by linarith
  have hdp3 : 0 < d + 3 := by linarith
  have hd21 : 0 < d ^ 2 - 1 := by nlinarith
  have hd0' : d ≠ 0 := hd0.ne'
  have hd1' : d - 1 ≠ 0 := hd1.ne'
  have hd2' : d - 2 ≠ 0 := hd2.ne'
  have hd3' : d - 3 ≠ 0 := hd3.ne'
  have hdp1' : d + 1 ≠ 0 := hdp1.ne'
  have hdp2' : d + 2 ≠ 0 := hdp2.ne'
  have hdp3' : d + 3 ≠ 0 := hdp3.ne'
  have hd21' : d ^ 2 - 1 ≠ 0 := hd21.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine theta_bound_aux d ε κ p2 p3 p4 _ (d*(d+1)*(d+2)*(d+3)) (8*(d+3)) 6 3 (8*(d+3)) 6 3
      hd hε0 hε hp2 hp2ε hp3 hp4 hκ ?_ (by positivity) ?_ (by norm_num) (by norm_num) (key4 d hd)
    · rw [hκ]; field_simp; ring
    · rw [abs_of_nonneg (by positivity)]
  · refine theta_bound_aux d ε κ p2 p3 p4 _ (d*(d-1)*(d+1)*(d+2)) (-8) (-2) (-1) 8 2 1
      hd hε0 hε hp2 hp2ε hp3 hp4 hκ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (key31 d hd)
    · rw [hκ]; field_simp; ring
    · exact mul_pos (mul_pos (mul_pos hd0 hd1) hdp1) hdp2
  · refine theta_bound_aux d ε κ p2 p3 p4 _ (d^2*(d-1)*(d+1)) (-(4*d)) 0 3 (4*d) 0 3
      hd hε0 hε hp2 hp2ε hp3 hp4 hκ ?_ ?_ ?_ (by norm_num) (by norm_num) (key22 d hd)
    · rw [hκ]; field_simp; ring
    · exact mul_pos (mul_pos (by positivity) hd1) hdp1
    · rw [abs_neg, abs_of_nonneg (by positivity)]
  · refine theta_bound_aux d ε κ p2 p3 p4 _ (d*(d-2)*(d-1)*(d+1)) 8 2 (-1) 8 2 1
      hd hε0 hε hp2 hp2ε hp3 hp4 hκ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (key211 d hd)
    · rw [hκ]; field_simp; ring
    · exact mul_pos (mul_pos (mul_pos hd0 hd2) hd1) hdp1
  · refine theta_bound_aux d ε κ p2 p3 p4 _ (d*(d-3)*(d-2)*(d-1)) (8*(d-3)) (-6) 3 (8*(d-3)) 6 3
      hd hε0 hε hp2 hp2ε hp3 hp4 hκ ?_ ?_ ?_ (by norm_num) (by norm_num) (key1111 d hd)
    · rw [hκ]; field_simp; ring
    · exact mul_pos (mul_pos (mul_pos hd0 hd3) hd2) hd1
    · rw [abs_of_nonneg (by linarith)]

/-! ### Final assembly -/

/-- `x * y ≤ bx * by` from `|x| ≤ bx`, `|y| ≤ by`. -/
theorem mul_le_of_abs_le (x y bx by' : ℝ) (hx : |x| ≤ bx) (hy : |y| ≤ by') : x * y ≤ bx * by' :=
  calc x * y ≤ |x * y| := le_abs_self _
    _ = |x| * |y| := abs_mul _ _
    _ ≤ bx * by' := mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)

/-- The bounds `|λ_r| ≤ (1, 2, 2, 16, 96)_r · d^{(2,3,4,4,4)_r}` for `d ≥ 9`. -/
theorem lambda_bounds (d : ℝ) (hd : 9 ≤ d) :
    |d ^ 2| ≤ d ^ 2 ∧ |2 * d * (d - 1) * (d - 2)| ≤ 2 * d ^ 3 ∧
    |2 * d * (d - 1) * (d ^ 2 - 7 * d + 16)| ≤ 2 * d ^ 4 ∧
    |-16 * d * (d - 1) * (d - 2) * (d - 5)| ≤ 16 * d ^ 4 ∧
    |96 * d * (d - 1) * (d - 2) * (d - 3)| ≤ 96 * d ^ 4 := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 ≤ d - 1 := by linarith
  have hd2 : 0 ≤ d - 2 := by linarith
  have hd3 : 0 ≤ d - 3 := by linarith
  have hd5 : 0 ≤ d - 5 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
  · rw [abs_le]; constructor
    · nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * d) hd1) hd2]
    · nlinarith [mul_nonneg hd0.le (by linarith : (0:ℝ) ≤ 3 * d - 2)]
  · have hq : 0 ≤ d ^ 2 - 7 * d + 16 := by nlinarith [sq_nonneg (d - 7/2)]
    rw [abs_le]; constructor
    · nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * d) hd1) hq]
    · nlinarith [mul_nonneg hd0.le (by nlinarith : (0:ℝ) ≤ 8 * d ^ 2 - 23 * d + 16)]
  · rw [abs_le]; constructor
    · nlinarith [mul_nonneg hd0.le (by nlinarith : (0:ℝ) ≤ 8 * d ^ 2 - 17 * d + 10)]
    · nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 16 * d) hd1) hd2) hd5,
        pow_nonneg hd0.le 4]
  · rw [abs_le]; constructor
    · nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 96 * d) hd1) hd2) hd3,
        pow_nonneg hd0.le 4]
    · nlinarith [mul_nonneg hd0.le (by nlinarith : (0:ℝ) ≤ 6 * d ^ 2 - 11 * d + 6)]

/-- The five nodes lie in `[−6, 6]`. -/
theorem abs_node_le (z : ℝ) (hz : z = 6 ∨ z = 2 ∨ z = 0 ∨ z = -2 ∨ z = -6) : |z| ≤ 6 := by
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> rw [abs_le] <;> constructor <;> norm_num

/-- **Part A**: the `ζ̂` sum. With `g(x) = (1 − 6κ/d² + κx/d)^t`,
`Σ_μ χ_μ n_μ g(c_μ) ≤ d² (1 + 6κ/d)^t [(1+τ)² + 8τ³/(3d) + 4τ⁴/d²]`, `τ = κ t`. -/
theorem zetahat_sum_bound (κ d : ℝ) (hκ0 : 0 ≤ κ) (hd : 9 ≤ d) (hκd : 3 * κ ≤ d ^ 2) (t : ℕ)
    (g : ℝ → ℝ) (hg : g = fun x => (1 - 6 * κ / d ^ 2 + κ / d * x) ^ t) :
    n4R d * g 6 - n31R d * g 2 + 2 * n22R d * g 0 - n211R d * g (-2) + n1111R d * g (-6)
      ≤ d ^ 2 * (1 + 6 * κ / d) ^ t
          * ((1 + κ * t) ^ 2 + 8 * (κ * t) ^ 3 / (3 * d) + 4 * (κ * t) ^ 4 / d ^ 2) := by
  have hd0 : 0 < d := by linarith
  have hd8 : 8 ≤ d := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = κ * t := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (1 + 6 * κ / d) ^ t := ⟨_, rfl⟩
  have hD0 := divdiff_bound κ d hκ0 hd8 hκd t 0 g hg [6] rfl (by norm_num)
    (fun z hz => abs_node_le z (by simp at hz; tauto))
  have hD1 := divdiff_bound κ d hκ0 hd8 hκd t 1 g hg [6, 2] rfl (by norm_num)
    (fun z hz => abs_node_le z (by simp at hz; tauto))
  have hD2 := divdiff_bound κ d hκ0 hd8 hκd t 2 g hg [6, 2, 0] rfl (by norm_num)
    (fun z hz => abs_node_le z (by simp at hz; tauto))
  have hD3 := divdiff_bound κ d hκ0 hd8 hκd t 3 g hg [6, 2, 0, -2] rfl (by norm_num)
    (fun z hz => abs_node_le z (by simp at hz; tauto))
  have hD4 := divdiff_bound κ d hκ0 hd8 hκd t 4 g hg [6, 2, 0, -2, -6] rfl (by norm_num)
    (fun z hz => abs_node_le z (by simp at hz; tauto))
  rw [← hE, ← hτ] at hD0 hD1 hD2 hD3 hD4
  have hf0 : ((Nat.factorial 0 : ℕ) : ℝ) = 1 := by norm_num [Nat.factorial]
  have hf1 : ((Nat.factorial 1 : ℕ) : ℝ) = 1 := by norm_num [Nat.factorial]
  have hf2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hf3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have hf4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf0] at hD0; rw [hf1] at hD1; rw [hf2] at hD2; rw [hf3] at hD3; rw [hf4] at hD4
  obtain ⟨hl0, hl1, hl2, hl3, hl4⟩ := lambda_bounds d hd
  rw [newton_identity_dd d g, ← hE, ← hτ]
  have m0 := mul_le_of_abs_le _ _ _ _ hD0 hl0
  have m1 := mul_le_of_abs_le _ _ _ _ hD1 hl1
  have m2 := mul_le_of_abs_le _ _ _ _ hD2 hl2
  have m3 := mul_le_of_abs_le _ _ _ _ hD3 hl3
  have m4 := mul_le_of_abs_le _ _ _ _ hD4 hl4
  have hsum : (τ / d) ^ 0 / 1 * E * d ^ 2 + (τ / d) ^ 1 / 1 * E * (2 * d ^ 3)
      + (τ / d) ^ 2 / 2 * E * (2 * d ^ 4) + (τ / d) ^ 3 / 6 * E * (16 * d ^ 4)
      + (τ / d) ^ 4 / 24 * E * (96 * d ^ 4)
      = d ^ 2 * E * ((1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2) := by
    field_simp
    ring
  linarith

/-- **Part B**: the `Θ` correction. With `u(x) = 1 − 6κ/d² + κx/d`, `X = 13κε/d²`,
`|ζ_μ − u(c_μ)| ≤ X`, `ζ_μ ≥ 0`, `κ ≤ 1`, `d ≥ 9`:
`Σ_μ χ_μ n_μ (ζ_μ^t − u(c_μ)^t) ≤ d² · (33/5) τ ε e^{6τ/d} e^{13τε/d²}`. -/
theorem theta_sum_bound (d κ ε : ℝ) (hd : 9 ≤ d) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε0 : 0 ≤ ε)
    (t : ℕ) (ζ4 ζ31 ζ22 ζ211 ζ1111 : ℝ)
    (hz0 : 0 ≤ ζ4) (hz1 : 0 ≤ ζ31) (hz2 : 0 ≤ ζ22) (hz3 : 0 ≤ ζ211) (hz4 : 0 ≤ ζ1111)
    (hc0 : |ζ4 - (1 - 6 * κ / d ^ 2 + κ / d * 6)| ≤ 13 * κ * ε / d ^ 2)
    (hc1 : |ζ31 - (1 - 6 * κ / d ^ 2 + κ / d * 2)| ≤ 13 * κ * ε / d ^ 2)
    (hc2 : |ζ22 - (1 - 6 * κ / d ^ 2 + κ / d * 0)| ≤ 13 * κ * ε / d ^ 2)
    (hc3 : |ζ211 - (1 - 6 * κ / d ^ 2 + κ / d * (-2))| ≤ 13 * κ * ε / d ^ 2)
    (hc4 : |ζ1111 - (1 - 6 * κ / d ^ 2 + κ / d * (-6))| ≤ 13 * κ * ε / d ^ 2) :
    n4R d * (ζ4 ^ t - (1 - 6 * κ / d ^ 2 + κ / d * 6) ^ t)
      - n31R d * (ζ31 ^ t - (1 - 6 * κ / d ^ 2 + κ / d * 2) ^ t)
      + 2 * n22R d * (ζ22 ^ t - (1 - 6 * κ / d ^ 2 + κ / d * 0) ^ t)
      - n211R d * (ζ211 ^ t - (1 - 6 * κ / d ^ 2 + κ / d * (-2)) ^ t)
      + n1111R d * (ζ1111 ^ t - (1 - 6 * κ / d ^ 2 + κ / d * (-6)) ^ t)
    ≤ d ^ 2 * ((33 / 5) * ((κ * t) * ε)
        * (exp (6 * (κ * t) / d) * exp (13 * (κ * t) * ε / d ^ 2))) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 ≤ d - 1 := by linarith
  have hd2 : 0 ≤ d - 2 := by linarith
  have hd3 : 0 ≤ d - 3 := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = 13 * κ * ε / d ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  rw [← hX] at hc0 hc1 hc2 hc3 hc4
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = κ * t := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  rw [← hτ]
  -- the base `u(x)` lies in `[0, 1 + 6κ/d]`
  have hu_le : ∀ x : ℝ, |x| ≤ 6 → 1 - 6 * κ / d ^ 2 + κ / d * x ≤ 1 + 6 * κ / d := by
    intro x hx
    have h1 : κ / d * x ≤ κ / d * 6 := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (by positivity)
    have h2 : 0 ≤ 6 * κ / d ^ 2 := by positivity
    have h3 : κ / d * 6 = 6 * κ / d := by ring
    linarith
  have hu_nn : ∀ x : ℝ, |x| ≤ 6 → 0 ≤ 1 - 6 * κ / d ^ 2 + κ / d * x := by
    intro x hx
    have h1 : κ / d * (-6) ≤ κ / d * x :=
      mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (by positivity)
    have h2 : 6 * κ / d ^ 2 ≤ 1 / 9 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 6 * κ / d ≤ 2 / 3 := by
      rw [div_le_iff₀ hd0]; nlinarith
    have h4 : κ / d * (-6) = -(6 * κ / d) := by ring
    linarith
  have hM1 : 1 ≤ 1 + 6 * κ / d + X := by
    have : 0 ≤ 6 * κ / d := by positivity
    linarith
  -- Step 3 applied to each label
  have hΔ : ∀ ζ x : ℝ, 0 ≤ ζ → |x| ≤ 6 → |ζ - (1 - 6 * κ / d ^ 2 + κ / d * x)| ≤ X →
      |ζ ^ t - (1 - 6 * κ / d ^ 2 + κ / d * x) ^ t|
        ≤ t * X * (1 + 6 * κ / d + X) ^ (t - 1) := by
    intro ζ x hζ hx hc
    have h1 := abs_pow_sub_pow_le ζ (1 - 6 * κ / d ^ 2 + κ / d * x) hζ (hu_nn x hx) t
    have hmax : max ζ (1 - 6 * κ / d ^ 2 + κ / d * x) ≤ 1 + 6 * κ / d + X :=
      max_le (by linarith [abs_le.mp hc, hu_le x hx]) (by linarith [hu_le x hx])
    calc |ζ ^ t - (1 - 6 * κ / d ^ 2 + κ / d * x) ^ t|
        ≤ t * |ζ - (1 - 6 * κ / d ^ 2 + κ / d * x)|
            * (max ζ (1 - 6 * κ / d ^ 2 + κ / d * x)) ^ (t - 1) := h1
      _ ≤ t * X * (1 + 6 * κ / d + X) ^ (t - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity))
            (pow_le_pow_left₀ (le_max_of_le_left hζ) hmax _) (by positivity) (by positivity)
  have hB0 := hΔ ζ4 6 hz0 (abs_node_le 6 (by norm_num)) hc0
  have hB1 := hΔ ζ31 2 hz1 (abs_node_le 2 (by norm_num)) hc1
  have hB2 := hΔ ζ22 0 hz2 (abs_node_le 0 (by norm_num)) hc2
  have hB3 := hΔ ζ211 (-2) hz3 (abs_node_le (-2) (by norm_num)) hc3
  have hB4 := hΔ ζ1111 (-6) hz4 (abs_node_le (-6) (by norm_num)) hc4
  have hn4 : 0 ≤ n4R d := by unfold n4R; positivity
  have hn31 : 0 ≤ n31R d := by
    unfold n31R
    exact div_nonneg (mul_nonneg (by positivity) hd1) (by norm_num)
  have hn22 : 0 ≤ n22R d := by
    unfold n22R
    exact div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by norm_num)
  have hn211 : 0 ≤ n211R d := by
    unfold n211R
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hd1) hd2) (by norm_num)
  have hn1111 : 0 ≤ n1111R d := by
    unfold n1111R
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hd0.le hd1) hd2) hd3) (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, B = t * X * (1 + 6 * κ / d + X) ^ (t - 1) := ⟨_, rfl⟩
  rw [← hB] at hB0 hB1 hB2 hB3 hB4
  have hR : n4R d * (ζ4 ^ t - (1 - 6 * κ / d ^ 2 + κ / d * 6) ^ t)
      - n31R d * (ζ31 ^ t - (1 - 6 * κ / d ^ 2 + κ / d * 2) ^ t)
      + 2 * n22R d * (ζ22 ^ t - (1 - 6 * κ / d ^ 2 + κ / d * 0) ^ t)
      - n211R d * (ζ211 ^ t - (1 - 6 * κ / d ^ 2 + κ / d * (-2)) ^ t)
      + n1111R d * (ζ1111 ^ t - (1 - 6 * κ / d ^ 2 + κ / d * (-6)) ^ t)
      ≤ (d ^ 2 * (d ^ 2 + 1) / 2) * B := by
    rw [← sum_abs_chi_nR d]
    have p0 := mul_le_mul_of_nonneg_left (abs_le.mp hB0).2 hn4
    have p1 := mul_le_mul_of_nonneg_left (neg_le.mp (abs_le.mp hB1).1) hn31
    have p2 := mul_le_mul_of_nonneg_left (abs_le.mp hB2).2 hn22
    have p3 := mul_le_mul_of_nonneg_left (neg_le.mp (abs_le.mp hB3).1) hn211
    have p4 := mul_le_mul_of_nonneg_left (abs_le.mp hB4).2 hn1111
    linarith
  have hMpow : (1 + 6 * κ / d + X) ^ (t - 1) ≤ exp (6 * τ / d) * exp (13 * τ * ε / d ^ 2) := by
    calc (1 + 6 * κ / d + X) ^ (t - 1) ≤ (1 + 6 * κ / d + X) ^ t :=
          pow_le_pow_right₀ hM1 (Nat.sub_le t 1)
      _ ≤ (exp (6 * κ / d + X)) ^ t :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (6 * κ / d + X)]) t
      _ = exp (6 * τ / d) * exp (13 * τ * ε / d ^ 2) := by
          rw [← exp_nat_mul, ← exp_add]
          congr 1
          rw [hX, hτ]
          ring
  have hcoef : 13 * (d ^ 2 + 1) / (2 * d ^ 2) ≤ 33 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hB' : (d ^ 2 * (d ^ 2 + 1) / 2) * B
      = d ^ 2 * ((13 * (d ^ 2 + 1) / (2 * d ^ 2)) * (τ * ε) * (1 + 6 * κ / d + X) ^ (t - 1)) := by
    rw [hB, hX, hτ]; field_simp
  have hfin : d ^ 2 * ((13 * (d ^ 2 + 1) / (2 * d ^ 2)) * (τ * ε) * (1 + 6 * κ / d + X) ^ (t - 1))
      ≤ d ^ 2 * ((33 / 5) * (τ * ε) * (exp (6 * τ / d) * exp (13 * τ * ε / d ^ 2))) := by
    gcongr
  linarith

/-- **Lemma m2, eq. (Em2sq), Steps 1–3 assembled.** For `d ≥ 9`, `0 ≤ ε ≤ 1/33`,
`0 ≤ κ ≤ (4/3) ε²`, `ζ_μ ≥ 0` and `|ζ_μ − ζ̂_μ| ≤ 13 κ ε / d²` (Step 1),
`(1/d²) Σ_μ χ_μ n_μ ζ_μ^t ≤ Mb(d, κ t, ε)`. -/
theorem Em2sq_bound (d : ℝ) (hd : 9 ≤ d) (κ ε : ℝ) (hκ0 : 0 ≤ κ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hκε : κ ≤ (4 / 3) * ε ^ 2) (t : ℕ) (ζ4 ζ31 ζ22 ζ211 ζ1111 : ℝ)
    (h0 : 0 ≤ ζ4 ∧ 0 ≤ ζ31 ∧ 0 ≤ ζ22 ∧ 0 ≤ ζ211 ∧ 0 ≤ ζ1111)
    (hclose : |ζ4 - (1 + κ/d*(6 - 6/d))| ≤ 13*κ*ε/d^2 ∧
      |ζ31 - (1 + κ/d*(2 - 6/d))| ≤ 13*κ*ε/d^2 ∧
      |ζ22 - (1 + κ/d*(0 - 6/d))| ≤ 13*κ*ε/d^2 ∧
      |ζ211 - (1 + κ/d*(-2 - 6/d))| ≤ 13*κ*ε/d^2 ∧
      |ζ1111 - (1 + κ/d*(-6 - 6/d))| ≤ 13*κ*ε/d^2) :
    (1/d^2) * (n4R d * ζ4^t - n31R d * ζ31^t + 2 * n22R d * ζ22^t - n211R d * ζ211^t
        + n1111R d * ζ1111^t)
      ≤ FluctSimple.Mb d (κ * t) ε := by
  obtain ⟨hz0, hz1, hz2, hz3, hz4⟩ := h0
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := hclose
  have hd0 : 0 < d := by linarith
  have hε33 : ε ^ 2 ≤ 1 / 1089 := by
    have : ε ^ 2 ≤ (1/33) ^ 2 := pow_le_pow_left₀ hε0 hε 2
    linarith
  have hκ1 : κ ≤ 1 := by linarith
  have hκd : 3 * κ ≤ d ^ 2 := by nlinarith
  have e0 : 1 + κ/d*(6 - 6/d) = 1 - 6 * κ / d ^ 2 + κ / d * 6 := by ring
  have e1 : 1 + κ/d*(2 - 6/d) = 1 - 6 * κ / d ^ 2 + κ / d * 2 := by ring
  have e2 : 1 + κ/d*(0 - 6/d) = 1 - 6 * κ / d ^ 2 + κ / d * 0 := by ring
  have e3 : 1 + κ/d*(-2 - 6/d) = 1 - 6 * κ / d ^ 2 + κ / d * (-2) := by ring
  have e4 : 1 + κ/d*(-6 - 6/d) = 1 - 6 * κ / d ^ 2 + κ / d * (-6) := by ring
  rw [e0] at hc0; rw [e1] at hc1; rw [e2] at hc2; rw [e3] at hc3; rw [e4] at hc4
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => (1 - 6 * κ / d ^ 2 + κ / d * x) ^ t := ⟨_, rfl⟩
  have hA := zetahat_sum_bound κ d hκ0 hd hκd t g hg
  have hB := theta_sum_bound d κ ε hd hκ0 hκ1 hε0 t ζ4 ζ31 ζ22 ζ211 ζ1111 hz0 hz1 hz2 hz3 hz4
    hc0 hc1 hc2 hc3 hc4
  have g6 : g 6 = (1 - 6 * κ / d ^ 2 + κ / d * 6) ^ t := by rw [hg]
  have g2 : g 2 = (1 - 6 * κ / d ^ 2 + κ / d * 2) ^ t := by rw [hg]
  have g0 : g 0 = (1 - 6 * κ / d ^ 2 + κ / d * 0) ^ t := by rw [hg]
  have gm2 : g (-2) = (1 - 6 * κ / d ^ 2 + κ / d * (-2)) ^ t := by rw [hg]
  have gm6 : g (-6) = (1 - 6 * κ / d ^ 2 + κ / d * (-6)) ^ t := by rw [hg]
  rw [g6, g2, g0, gm2, gm6] at hA
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = κ * t := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  rw [← hτ] at hA hB ⊢
  -- `E ≤ e^{6τ/d}`
  have hEexp : (1 + 6 * κ / d) ^ t ≤ exp (6 * τ / d) := by
    rw [hτ, show 6 * (κ * t) / d = t * (6 * κ / d) by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (6 * κ / d)]) t
  have hΦ : 0 ≤ (1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2 := by positivity
  have hA' : d ^ 2 * (1 + 6 * κ / d) ^ t * ((1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2)
      ≤ d ^ 2 * exp (6 * τ / d) * ((1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2) := by
    gcongr
  have hMb : FluctSimple.Mb d τ ε = exp (6 * τ / d) * ((1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d)
      + 4 * τ ^ 4 / d ^ 2 + (33 / 5) * τ * ε * exp (13 * τ * ε / d ^ 2)) := rfl
  rw [hMb, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have hid : exp (6 * τ / d) * ((1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2
        + (33 / 5) * τ * ε * exp (13 * τ * ε / d ^ 2)) * d ^ 2
      = d ^ 2 * exp (6 * τ / d) * ((1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2)
        + d ^ 2 * ((33 / 5) * (τ * ε) * (exp (6 * τ / d) * exp (13 * τ * ε / d ^ 2))) := by
    ring
  rw [hid]
  linarith

end CChannel
