import Noisy.TheoremA.Apriori
import Noisy.TheoremA.Fluct
import Noisy.TheoremA.HierODE

/-!
# Noisy/TheoremA/MomentProof: proof of Theorem A (moment part), `TheoremA_b` and `TheoremA_a`

Both cases follow from one statement about a single system. Notation: `v = vRate`, `γ = gRate` of `kraus B K`, `X_t` the
chain started at `X_0 = 1`, `e_n(t) = hierSol v γ n t` the solution of the hierarchy, `S_t = ∑_{s<t} (1 − γ)^s`, and
`msq K n t = E (m̃_n(X_t) − e_n(t))²`.

* **`moment_claim`**: for `H ≥ 1`, `n ≥ 1` and `δ > 0` there is `c > 0` such that `msq (kraus B K) j t ≤ δ` for all
  `1 ≤ j ≤ n`, every system with `Apriori.SmallErr c B K ε η`, and every `t` with budget `(v + γ) S_t ≤ H`.
  Induction on `n`.
* `Pstep_sq_sub_le`: `E (m̃_n(X') − y)² ≤ E (m̃_n(X') − m̃_n(X))² + (E m̃_n(X') − y)²` over one step `X → X'`.
* `step_pointwise`: over one step the squared error of order `n` is multiplied by at most `1 − γn + (v + γ)/(4H)`, plus
  `(v + γ) A (w ∑_{1≤j<n} (m̃_j(X) − e_j)² + w⁻¹ m̃_{6n}(X) + c m̃_{2n}(X))` for any `w > 0`. Inputs: the mean of one step
  (`OneStep.oneStep`), its fluctuation (`Fluct.fluct_sq`), the Lipschitz bound for `𝖠_n` (`abs_hA_sub_le`), and
  `D² Z² ≤ w D² + w⁻¹ D² Z⁴` for the product of the lower-order error `D` and `Z = m̃_n(X)`.
* `moment_step`: integrated along the chain and summed with `Rqc.rec_budget`:
  `msq n t ≤ A (w q + w⁻¹ + c)` if the lower orders have `msq j s ≤ q` for `s ≤ t`; moments of `X_t` are bounded by
  `Apriori.Emt_le_of_budget`.
* `errScale_tendsto`: under the hypotheses of Theorem A, `errScale → 0`, hence `SmallErr c` holds eventually for every
  `c > 0` (`eventually_smallErr`).
* `theoremA_b` (budget `1 + 2/θ₀`, `budget_b`) and `theoremA_a` (budget `T + 1`, `budget_a`).
-/

open Matrix MeasureTheory Filter Topology Rqc
open scoped ComplexOrder

noncomputable section

namespace NoisyA.MomentProof

open ExactEntropyStatement (pathMeasure)
open NoisyStatement (chain effStep chain_posSemidef)
open Rates (errScale)
open Apriori (SmallErr Emt)

universe u

/-! ## Scalar inequalities -/

/-- `((1−p) x + G)² ≤ (1 − p + θ) x² + (1 + i) G²` for `0 ≤ p ≤ 1`, `θ i = 1` -/
theorem sq_step_le {p θ i x G : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 ≤ θ) (hi0 : 0 ≤ i) (hi : θ * i = 1) :
    ((1 - p) * x + G) ^ 2 ≤ (1 - p + θ) * x ^ 2 + (1 + i) * G ^ 2 := by
  have h1 : 0 ≤ i * ((1 - p) * θ * x - G) ^ 2 := mul_nonneg hi0 (sq_nonneg _)
  have e : i * ((1 - p) * θ * x - G) ^ 2
      = (1 - p) ^ 2 * θ * x ^ 2 - 2 * (1 - p) * x * G + i * G ^ 2 := by
    linear_combination ((1 - p) ^ 2 * θ * x ^ 2 - 2 * (1 - p) * x * G) * hi
  rw [e] at h1
  have hq0 : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hq1 : 1 - p ≤ 1 := by linarith
  have h2 : (1 - p) ^ 2 ≤ 1 - p := by
    rw [sq]; exact mul_le_of_le_one_right hq0 hq1
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
  have h4 := mul_le_mul_of_nonneg_right (h2.trans hq1) (mul_nonneg hθ (sq_nonneg x))
  calc ((1 - p) * x + G) ^ 2 = (1 - p) ^ 2 * x ^ 2 + 2 * (1 - p) * x * G + G ^ 2 := by ring
    _ ≤ (1 - p) * x ^ 2 + 1 * (θ * x ^ 2) + (1 + i) * G ^ 2 := by linarith
    _ = (1 - p + θ) * x ^ 2 + (1 + i) * G ^ 2 := by ring

/-- the square of the remainder `|G| ≤ a (N D Z + c L Z)`, with the product `D Z` split by `Z² ≤ w + w⁻¹ Z⁴` -/
theorem remainder_sq_le {a c N L U D Z S m₆ m₂ w G κ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hw : 0 < w)
    (hG : |G| ≤ a * (N * (D * Z) + c * (L * Z))) (hS : D ^ 2 ≤ κ * S) (hU0 : 0 ≤ U)
    (hU : D ^ 2 * Z ^ 4 ≤ U * Z ^ 6) (h6 : Z ^ 6 ≤ m₆) (h2 : Z ^ 2 ≤ m₂) :
    G ^ 2 ≤ 2 * a ^ 2 * (N ^ 2 * (w * (κ * S) + w⁻¹ * (U * m₆)) + L ^ 2 * (c * m₂)) := by
  have h1 : G ^ 2 ≤ (a * (N * (D * Z) + c * (L * Z))) ^ 2 := by
    rw [← sq_abs G]
    exact pow_le_pow_left₀ (abs_nonneg _) hG 2
  obtain ⟨i, hiw⟩ : ∃ i : ℝ, i = w⁻¹ := ⟨_, rfl⟩
  have hi : w * i = 1 := by rw [hiw]; exact mul_inv_cancel₀ hw.ne'
  have hi0 : 0 ≤ i := by rw [hiw]; exact (inv_pos.2 hw).le
  rw [← hiw]
  have h3 : Z ^ 2 ≤ w + i * Z ^ 4 := by
    have h := mul_nonneg hi0 (sq_nonneg (Z ^ 2 - w))
    have e : i * (Z ^ 2 - w) ^ 2 = i * Z ^ 4 - 2 * Z ^ 2 + w := by
      linear_combination (w - 2 * Z ^ 2) * hi
    rw [e] at h
    linarith [sq_nonneg Z]
  have h4 : D ^ 2 * Z ^ 2 ≤ w * (κ * S) + i * (U * m₆) := by
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg D)
    have h6' := mul_le_mul_of_nonneg_left hS hw.le
    have h7 := mul_le_mul_of_nonneg_left (hU.trans (mul_le_mul_of_nonneg_left h6 hU0)) hi0
    calc D ^ 2 * Z ^ 2 ≤ D ^ 2 * (w + i * Z ^ 4) := h5
      _ = w * D ^ 2 + i * (D ^ 2 * Z ^ 4) := by ring
      _ ≤ w * (κ * S) + i * (U * m₆) := add_le_add h6' h7
  have h8 : (c * (L * Z)) ^ 2 ≤ L ^ 2 * (c * m₂) := by
    have h9 : c ^ 2 ≤ c := by rw [sq]; exact mul_le_of_le_one_right hc0 hc1
    have h10 := mul_le_mul h9 h2 (sq_nonneg Z) hc0
    calc (c * (L * Z)) ^ 2 = L ^ 2 * (c ^ 2 * Z ^ 2) := by ring
      _ ≤ L ^ 2 * (c * m₂) := mul_le_mul_of_nonneg_left h10 (sq_nonneg L)
  have h11 : (N * (D * Z)) ^ 2 ≤ N ^ 2 * (w * (κ * S) + i * (U * m₆)) := by
    calc (N * (D * Z)) ^ 2 = N ^ 2 * (D ^ 2 * Z ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg N)
  have h12 : (N * (D * Z) + c * (L * Z)) ^ 2
      ≤ 2 * (N ^ 2 * (w * (κ * S) + i * (U * m₆)) + L ^ 2 * (c * m₂)) := by
    have h13 := sq_nonneg (N * (D * Z) - c * (L * Z))
    calc (N * (D * Z) + c * (L * Z)) ^ 2
        = 2 * (N * (D * Z)) ^ 2 + 2 * (c * (L * Z)) ^ 2 - (N * (D * Z) - c * (L * Z)) ^ 2 := by ring
      _ ≤ _ := by linarith
  calc G ^ 2 ≤ (a * (N * (D * Z) + c * (L * Z))) ^ 2 := h1
    _ = a ^ 2 * (N * (D * Z) + c * (L * Z)) ^ 2 := by ring
    _ ≤ a ^ 2 * (2 * (N ^ 2 * (w * (κ * S) + i * (U * m₆)) + L ^ 2 * (c * m₂))) :=
        mul_le_mul_of_nonneg_left h12 (sq_nonneg a)
    _ = _ := by ring

/-- `α s₁ + β s₂ + κ s₃ ≤ (α + β + κ)(s₁ + s₂ + s₃)` for nonnegative numbers -/
theorem collect_le {α β κ s₁ s₂ s₃ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂)
    (h3 : 0 ≤ s₃) : α * s₁ + β * s₂ + κ * s₃ ≤ (α + β + κ) * (s₁ + s₂ + s₃) := by
  have : 0 ≤ (β + κ) * s₁ + (α + κ) * s₂ + (α + β) * s₃ := by positivity
  linarith

/-! ## One step -/

variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem abs_sq_sub_le {Y : Mat d} (hY : Y.PosSemidef) {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    |(mt n Y - c) ^ 2| ≤ ((d : ℝ) ^ (n - 1) + |c|) ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [abs_mt_le hY hn])) 2

theorem measurable_sq_sub (n : ℕ) (c : ℝ) : Measurable fun Y : Mat d => (mt n Y - c) ^ 2 :=
  ((measurable_mt n).sub_const c).pow_const 2

/-- `E (m̃_n(X') − c)² ≤ E (m̃_n(X') − m̃_n(X))² + (E m̃_n(X') − c)²` for one step `X → X'` -/
theorem Pstep_sq_sub_le (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    Pstep K (fun Y => (mt n Y - c) ^ 2) X
      ≤ ∫ u, (mt n (effStep K u X) - mt n X) ^ 2 ∂haarU + (Pstep K (mt n) X - c) ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = mt n X := ⟨_, rfl⟩
  have i1 : Integrable (fun u => mt n (effStep K u X)) (haarU (d := d)) :=
    integrable_step_of_bdd K (measurable_mt n) (fun _ hY => abs_mt_le hY hn) hX
  have i2 : Integrable (fun u => (mt n (effStep K u X) - x) ^ 2) (haarU (d := d)) :=
    integrable_step_of_bdd K (measurable_sq_sub n x) (fun _ hY => abs_sq_sub_le hY hn x) hX
  have i3 : Integrable (fun u => 2 * (x - c) * mt n (effStep K u X)) (haarU (d := d)) := i1.const_mul _
  have i4 : Integrable (fun _ : UG d => (x - c) ^ 2 - 2 * (x - c) * x) (haarU (d := d)) := integrable_const _
  have i5 : Integrable (fun u => 2 * (x - c) * mt n (effStep K u X) + ((x - c) ^ 2 - 2 * (x - c) * x))
      (haarU (d := d)) := i3.add i4
  have e1 : Pstep K (fun Y => (mt n Y - c) ^ 2) X = ∫ u, ((mt n (effStep K u X) - x) ^ 2
      + (2 * (x - c) * mt n (effStep K u X) + ((x - c) ^ 2 - 2 * (x - c) * x))) ∂haarU := by
    have hpt : ∀ u : UG d, (mt n (effStep K u X) - c) ^ 2 = (mt n (effStep K u X) - x) ^ 2
        + (2 * (x - c) * mt n (effStep K u X) + ((x - c) ^ 2 - 2 * (x - c) * x)) := fun u => by ring
    unfold Pstep
    exact integral_congr_ae (ae_of_all _ hpt)
  have e2 : ∫ u, mt n (effStep K u X) ∂haarU = Pstep K (mt n) X := rfl
  rw [integral_add i2 i5, integral_add i3 i4, integral_const_mul, integral_const, probReal_univ, one_smul,
    e2] at e1
  rw [e1, ← hx]
  have := sq_nonneg (Pstep K (mt n) X - x)
  linarith

/-- **One step.** Let `a = v + γ`, and let `y` be within `a² C'` of `e_n + v 𝖠_n(e) + γ 𝖡_n(e)`, `|e_j| ≤ R` for
`1 ≤ j ≤ n`. Then `E (m̃_n(X') − y)²` is at most `(1 − γn + a/(4H)) (m̃_n(X) − e_n)²` plus
`a A (w ∑_{1≤j<n} (m̃_j(X) − e_j)² + w⁻¹ m̃_{6n}(X) + c m̃_{2n}(X))`, for every `w > 0`. -/
theorem step_pointwise {n : ℕ} (hn : 2 ≤ n) {H R C' : ℝ} (hH : 1 ≤ H) (hR : 1 ≤ R) (hC' : 0 ≤ C') :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η c : ℝ},
      SmallErr c B K ε η → c ≤ 1 → c ≤ 1 / n → ∀ (e : ℕ → ℝ) (y w : ℝ),
        (∀ j, 1 ≤ j → j ≤ n → |e j| ≤ R) → 0 < w →
        |y - e n - (vRate (kraus B K) * hA e n + gRate (kraus B K) * hB e n)|
          ≤ (vRate (kraus B K) + gRate (kraus B K)) ^ 2 * C' →
        ∀ X : Mat d, X.PosSemidef → 0 < X.trace.re →
          Pstep (kraus B K) (fun Y => (mt n Y - y) ^ 2) X
            ≤ (1 - gRate (kraus B K) * n + (vRate (kraus B K) + gRate (kraus B K)) / (4 * H))
                * (mt n X - e n) ^ 2
              + (vRate (kraus B K) + gRate (kraus B K))
                * (A * (w * ∑ j ∈ Finset.range (n - 1), (mt (j + 1) X - e (j + 1)) ^ 2
                    + w⁻¹ * mt (6 * n) X + c * mt (2 * n) X)) := by
  obtain ⟨C, hC, hone⟩ := OneStep.oneStep.{u} n hn
  obtain ⟨C₂, hC₂, hfl⟩ := Fluct.fluct_sq.{u} n (by omega)
  have hn1 : 1 ≤ n := by omega
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hH0 : 0 < H := lt_of_lt_of_le one_pos hH
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n : ℝ) ^ 2 * R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = C + C' := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = ((n : ℝ) * (1 + R)) ^ 2 := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [hU]; exact sq_nonneg _
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hnN : (n : ℝ) ≤ N := by
    rw [hN]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg n) hn1'
    exact h1.trans (le_mul_of_one_le_right (sq_nonneg _) hR)
  refine ⟨10 * H * (N ^ 2 * n) + 10 * H * (N ^ 2 * U) + (10 * H * L ^ 2 + C₂), by positivity, ?_⟩
  intro d ι _ B K ε η c hs hc1 hcn e y w he hw hy X hX hT
  have hγn := hs.g_mul_le hn1 hcn
  have hv := hs.v_nonneg
  have hγ := hs.g_nonneg
  have ha := hs.pos
  have hac := hs.rate_le
  have hc0 : 0 ≤ c := ha.le.trans hac
  have hΔ := hs.Delta_le
  have hΔ₂ := hs.Delta2_le
  have hvar := Pstep_sq_sub_le (kraus B K) hX hn1 y
  have hfl' := hfl B K hs.nf hs.two_le hs.sum_le X hX hT
  have hone' : |Pstep (kraus B K) (mt n) X - mt n X - vRate (kraus B K) * hA (fun k => mt k X) n
      - gRate (kraus B K) * hB (fun k => mt k X) n|
      ≤ C * Rates.Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η * mt n X :=
    hone B K X hs.two_le hs.nf hs.sum_le hX hT
  have h6 : mt n X ^ 6 ≤ mt (6 * n) X := mt_pow_le hX hT hn1 5
  have h2 : mt n X ^ 2 ≤ mt (2 * n) X := mt_pow_le hX hT hn1 1
  set v := vRate (kraus B K)
  set γ := gRate (kraus B K)
  set Δ := Rates.Delta d v γ ε η
  set Δ₂ := Rates.Delta2 d v ε η
  -- the moments of `X`, all at most `Z = m̃_n(X)`
  have hZ1 : 1 ≤ mt n X := one_le_mt hX hT hn1
  have hZ0 : 0 ≤ mt n X := zero_le_one.trans hZ1
  have hmZ : ∀ j, 1 ≤ j → j ≤ n → |mt j X| ≤ mt n X := fun j hj1 hj2 => by
    rw [abs_of_nonneg (mt_nonneg hX j)]; exact mt_mono hX hT hj1 hj2
  have hRZ : R ≤ R * mt n X := le_mul_of_one_le_right hR0 hZ1
  have hx : ∀ j, 1 ≤ j → j ≤ n → |mt j X - e j| ≤ (1 + R) * mt n X := fun j hj1 hj2 => by
    refine (abs_sub _ _).trans ?_
    linarith [hmZ j hj1 hj2, he j hj1 hj2]
  -- the lower-order error
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ j ∈ Finset.range (n - 1), |mt (j + 1) X - e (j + 1)| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcard : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hxD : ∀ j, 1 ≤ j → j < n → |mt j X - e j| ≤ D := fun j hj1 hj2 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [hD]
    exact Finset.single_le_sum (f := fun i => |mt (i + 1) X - e (i + 1)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hDle : D ≤ n * ((1 + R) * mt n X) := by
    rw [hD]
    calc ∑ j ∈ Finset.range (n - 1), |mt (j + 1) X - e (j + 1)|
        ≤ ∑ _j ∈ Finset.range (n - 1), (1 + R) * mt n X := Finset.sum_le_sum fun j hj => by
          rw [Finset.mem_range] at hj
          exact hx (j + 1) (by omega) (by omega)
      _ = ((n - 1 : ℕ) : ℝ) * ((1 + R) * mt n X) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ n * ((1 + R) * mt n X) := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hDS : D ^ 2 ≤ n * ∑ j ∈ Finset.range (n - 1), (mt (j + 1) X - e (j + 1)) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (n - 1))
      (f := fun j => |mt (j + 1) X - e (j + 1)|)
    simp only [sq_abs, Finset.card_range] at h
    rw [hD]
    exact h.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hDU : D ^ 2 * mt n X ^ 4 ≤ U * mt n X ^ 6 := by
    calc D ^ 2 * mt n X ^ 4 ≤ (n * ((1 + R) * mt n X)) ^ 2 * mt n X ^ 4 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hDle 2) (pow_nonneg hZ0 4)
      _ = U * mt n X ^ 6 := by rw [hU]; ring
  have hNDZ : 0 ≤ N * (D * mt n X) := mul_nonneg hN0 (mul_nonneg hD0 hZ0)
  -- the remainder `G` of the mean
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Pstep (kraus B K) (mt n) X - y - (1 - γ * n) * (mt n X - e n) := ⟨_, rfl⟩
  have hBn : hB (fun k => mt k X) n - hB e n
      = -(n : ℝ) * (mt n X - e n) + n * (mt (n - 1) X - e (n - 1)) := by
    show -(n : ℝ) * (mt n X - mt (n - 1) X) - -(n : ℝ) * (e n - e (n - 1)) = _
    ring
  have hGe : G = (Pstep (kraus B K) (mt n) X - mt n X - v * hA (fun k => mt k X) n
      - γ * hB (fun k => mt k X) n) + v * (hA (fun k => mt k X) n - hA e n)
      + γ * (n * (mt (n - 1) X - e (n - 1))) - (y - e n - (v * hA e n + γ * hB e n)) := by
    rw [hG]; linear_combination γ * hBn
  have t1 : C * Δ * mt n X ≤ (v + γ) * (c * (C * mt n X)) := by
    have h := mul_le_mul_of_nonneg_right hΔ (mul_nonneg hC hZ0)
    calc C * Δ * mt n X = Δ * (C * mt n X) := by ring
      _ ≤ c * (v + γ) * (C * mt n X) := h
      _ = (v + γ) * (c * (C * mt n X)) := by ring
  have t2 : |v * (hA (fun k => mt k X) n - hA e n)| ≤ v * (N * (D * mt n X)) := by
    rw [abs_mul, abs_of_nonneg hv]
    refine mul_le_mul_of_nonneg_left ?_ hv
    have h := abs_hA_sub_le (p := fun k => mt k X) (q := e) (n := n) (M := R * mt n X) (D := D)
      (mul_nonneg hR0 hZ0) hD0 fun j hj1 hj2 =>
        ⟨(hmZ j hj1 hj2.le).trans (le_mul_of_one_le_left hZ0 hR), (he j hj1 hj2.le).trans hRZ, hxD j hj1 hj2⟩
    refine h.trans (le_of_eq ?_)
    rw [hN]; ring
  have t3 : |γ * (n * (mt (n - 1) X - e (n - 1)))| ≤ γ * (N * (D * mt n X)) := by
    rw [abs_mul, abs_of_nonneg hγ, abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ hγ
    exact mul_le_mul hnN ((hxD (n - 1) (by omega) (by omega)).trans (le_mul_of_one_le_right hD0 hZ1))
      (abs_nonneg _) hN0
  have t4 : (v + γ) ^ 2 * C' ≤ (v + γ) * (c * (C' * mt n X)) := by
    have h := mul_le_mul hac (le_mul_of_one_le_right hC' hZ1) hC' hc0
    calc (v + γ) ^ 2 * C' = (v + γ) * ((v + γ) * C') := by ring
      _ ≤ (v + γ) * (c * (C' * mt n X)) := mul_le_mul_of_nonneg_left h ha.le
  have hG' : |G| ≤ (v + γ) * (N * (D * mt n X) + c * (L * mt n X)) := by
    rw [hGe]
    refine (abs_sub _ _).trans ?_
    have s1 := abs_add_le (Pstep (kraus B K) (mt n) X - mt n X - v * hA (fun k => mt k X) n
      - γ * hB (fun k => mt k X) n + v * (hA (fun k => mt k X) n - hA e n))
      (γ * (n * (mt (n - 1) X - e (n - 1))))
    have s2 := abs_add_le (Pstep (kraus B K) (mt n) X - mt n X - v * hA (fun k => mt k X) n
      - γ * hB (fun k => mt k X) n) (v * (hA (fun k => mt k X) n - hA e n))
    have s3 : (v + γ) * (N * (D * mt n X) + c * (L * mt n X)) = v * (N * (D * mt n X))
        + γ * (N * (D * mt n X)) + (v + γ) * (c * (C * mt n X)) + (v + γ) * (c * (C' * mt n X)) := by
      rw [hL]; ring
    rw [s3]
    linarith [hone'.trans t1, hy.trans t4]
  -- its square
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j ∈ Finset.range (n - 1), (mt (j + 1) X - e (j + 1)) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hS] at hDS ⊢
  have hG2 := remainder_sq_le hc0 hc1 hw hG' hDS hU0 hDU h6 h2
  have hw0 : 0 ≤ w⁻¹ := (inv_pos.2 hw).le
  have hm6 : 0 ≤ mt (6 * n) X := mt_nonneg hX _
  have hm2 : 0 ≤ mt (2 * n) X := mt_nonneg hX _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = N ^ 2 * (w * (n * S) + w⁻¹ * (U * mt (6 * n) X))
      + L ^ 2 * (c * mt (2 * n) X) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  rw [← hE] at hG2
  have h4H : 0 < 4 * H := by positivity
  have hθi : (v + γ) / (4 * H) * (4 * H / (v + γ)) = 1 := by
    rw [div_mul_div_comm, mul_comm (v + γ) (4 * H)]
    exact div_self (mul_pos h4H ha).ne'
  have hi0 : 0 ≤ 4 * H / (v + γ) := div_nonneg h4H.le ha.le
  have hsq := sq_step_le (x := mt n X - e n) (G := G) (mul_nonneg hγ (Nat.cast_nonneg n)) hγn
    (div_nonneg ha.le h4H.le) hi0 hθi
  have e1 : (1 - γ * n) * (mt n X - e n) + G = Pstep (kraus B K) (mt n) X - y := by rw [hG]; ring
  rw [e1] at hsq
  have hGE : (1 + 4 * H / (v + γ)) * G ^ 2 ≤ (v + γ) * (10 * H * E) := by
    have hia : 4 * H / (v + γ) * (v + γ) ^ 2 = 4 * H * (v + γ) := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    have h1 : (v + γ) ^ 2 ≤ H * (v + γ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right ((hac.trans hc1).trans hH) ha.le
    have h3 := mul_le_mul_of_nonneg_right h1 hE0
    calc (1 + 4 * H / (v + γ)) * G ^ 2 ≤ (1 + 4 * H / (v + γ)) * (2 * (v + γ) ^ 2 * E) :=
          mul_le_mul_of_nonneg_left hG2 (by linarith)
      _ = 2 * ((v + γ) ^ 2 * E) + 2 * (4 * H / (v + γ) * (v + γ) ^ 2) * E := by ring
      _ = 2 * ((v + γ) ^ 2 * E) + 2 * (4 * H * (v + γ)) * E := by rw [hia]
      _ ≤ 2 * (H * (v + γ) * E) + 2 * (4 * H * (v + γ)) * E := by linarith
      _ = (v + γ) * (10 * H * E) := by ring
  -- the fluctuation
  have hfl2 : C₂ * Δ₂ * mt (2 * n) X ≤ (v + γ) * (C₂ * (c * mt (2 * n) X)) := by
    have h := mul_le_mul_of_nonneg_right hΔ₂ (mul_nonneg hC₂ hm2)
    calc C₂ * Δ₂ * mt (2 * n) X = Δ₂ * (C₂ * mt (2 * n) X) := by ring
      _ ≤ c * (v + γ) * (C₂ * mt (2 * n) X) := h
      _ = (v + γ) * (C₂ * (c * mt (2 * n) X)) := by ring
  have hcoll := collect_le (α := 10 * H * (N ^ 2 * n)) (β := 10 * H * (N ^ 2 * U)) (κ := 10 * H * L ^ 2 + C₂)
    (s₁ := w * S) (s₂ := w⁻¹ * mt (6 * n) X) (s₃ := c * mt (2 * n) X) (by positivity) (by positivity)
    (by positivity) (mul_nonneg hw.le hS0) (mul_nonneg hw0 hm6) (mul_nonneg hc0 hm2)
  have hfin : 10 * H * E + C₂ * (c * mt (2 * n) X)
      ≤ (10 * H * (N ^ 2 * n) + 10 * H * (N ^ 2 * U) + (10 * H * L ^ 2 + C₂))
        * (w * S + w⁻¹ * mt (6 * n) X + c * mt (2 * n) X) := by
    refine le_trans (le_of_eq ?_) hcoll
    rw [hE]; ring
  have hfin' := mul_le_mul_of_nonneg_left hfin ha.le
  have hsq' := hsq.trans (add_le_add le_rfl hGE)
  calc Pstep (kraus B K) (fun Y => (mt n Y - y) ^ 2) X
      ≤ ∫ u, (mt n (effStep (kraus B K) u X) - mt n X) ^ 2 ∂haarU + (Pstep (kraus B K) (mt n) X - y) ^ 2 := hvar
    _ ≤ (v + γ) * (C₂ * (c * mt (2 * n) X)) + ((1 - γ * n + (v + γ) / (4 * H)) * (mt n X - e n) ^ 2
          + (v + γ) * (10 * H * E)) := add_le_add (hfl'.trans hfl2) hsq'
    _ = (1 - γ * n + (v + γ) / (4 * H)) * (mt n X - e n) ^ 2
          + (v + γ) * (10 * H * E + C₂ * (c * mt (2 * n) X)) := by ring
    _ ≤ _ := add_le_add le_rfl hfin'

/-! ## Along the chain -/

/-- `E (m̃_n(X_s) − e_n(s))²` for the chain started at `X_0 = 1`, `e` the solution of the hierarchy with the rates of `K` -/
def msq (K : ι → Mat d) (n s : ℕ) : ℝ :=
  ∫ V, (mt n (chain K s 1 V) - hierSol (vRate K) (gRate K) n s) ^ 2 ∂(pathMeasure s)

theorem msq_nonneg (K : ι → Mat d) (n s : ℕ) : 0 ≤ msq K n s := integral_nonneg fun _ => sq_nonneg _

theorem msq_zero (hd : 0 < d) (K : ι → Mat d) {n : ℕ} (hn : 1 ≤ n) : msq K n 0 = 0 := by
  have h : ∀ᵐ V ∂(pathMeasure 0),
      (mt n (chain K 0 1 V) - hierSol (vRate K) (gRate K) n ((0 : ℕ) : ℝ)) ^ 2 = 0 := ae_of_all _ fun V => by
    have e : chain K 0 1 V = 1 := by simp only [chain]
    rw [e, Apriori.mt_one_mat hd hn, Nat.cast_zero, (isHier_hierSol _ _).1 n]
    norm_num
  unfold msq
  rw [integral_congr_ae h]
  simp

/-- `m̃_1 = 1 = e_1` -/
theorem msq_one {B : Mat d} {K : ι → Mat d} {ε η c : ℝ} (hs : SmallErr c B K ε η) (t : ℕ) :
    msq (kraus B K) 1 t = 0 := by
  have h : ∀ᵐ V ∂(pathMeasure t), (mt 1 (chain (kraus B K) t 1 V)
      - hierSol (vRate (kraus B K)) (gRate (kraus B K)) 1 t) ^ 2 = 0 := by
    filter_upwards [chain_trace_pos_ae_NF hs.nf hs.two_le t] with V hV
    have h1 : mt 1 (chain (kraus B K) t 1 V) = 1 := le_antisymm (Apriori.mt_one_le _)
      (one_le_mt (chain_posSemidef _ t 1 V Matrix.PosSemidef.one) hV le_rfl)
    rw [h1, hierSol_one]
    norm_num
  unfold msq
  rw [integral_congr_ae h]
  simp

theorem integrable_sq_sub_chain (K : ι → Mat d) {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (s : ℕ) :
    Integrable (fun V => (mt n (chain K s 1 V) - c) ^ 2) (pathMeasure s) :=
  integrable_chain_of_bdd K (measurable_sq_sub n c) (fun _ hY => abs_sq_sub_le hY hn c)
    Matrix.PosSemidef.one s

/-- integral of the linear combination that occurs in `step_pointwise` -/
theorem integral_lin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h k : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ) (ρ a A w i c : ℝ) :
    Integrable (fun x => ρ * f x + a * (A * (w * g x + i * h x + c * k x))) μ ∧
      ∫ x, (ρ * f x + a * (A * (w * g x + i * h x + c * k x))) ∂μ
        = ρ * ∫ x, f x ∂μ + a * (A * (w * ∫ x, g x ∂μ + i * ∫ x, h x ∂μ + c * ∫ x, k x ∂μ)) := by
  have i1 : Integrable (fun x => ρ * f x) μ := hf.const_mul ρ
  have i2 : Integrable (fun x => w * g x) μ := hg.const_mul w
  have i3 : Integrable (fun x => i * h x) μ := hh.const_mul i
  have i4 : Integrable (fun x => c * k x) μ := hk.const_mul c
  have i5 : Integrable (fun x => w * g x + i * h x) μ := i2.add i3
  have i6 : Integrable (fun x => w * g x + i * h x + c * k x) μ := i5.add i4
  have i7 : Integrable (fun x => a * (A * (w * g x + i * h x + c * k x))) μ :=
    (i6.const_mul A).const_mul a
  refine ⟨i1.add i7, ?_⟩
  rw [integral_add i1 i7, integral_const_mul, integral_const_mul, integral_const_mul, integral_add i5 i4,
    integral_add i2 i3, integral_const_mul, integral_const_mul, integral_const_mul]

/-- **Induction step.** Under budget `H` at time `t`: if the orders `1 ≤ j < n` have `msq j s ≤ q` for `s ≤ t`, then
`msq n t ≤ A (w q + w⁻¹ + c)` for every `w > 0`. -/
theorem moment_step {n : ℕ} (hn : 2 ≤ n) {H : ℝ} (hH : 1 ≤ H) : ∃ A c₀ : ℝ, 0 ≤ A ∧ 0 < c₀ ∧
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η c : ℝ}, SmallErr c B K ε η → c ≤ c₀ →
      ∀ w q : ℝ, 0 < w → 0 ≤ q → ∀ t : ℕ,
        (vRate (kraus B K) + gRate (kraus B K)) * geoSum (gRate (kraus B K)) t ≤ H →
        (∀ s ≤ t, ∀ j ∈ Finset.range (n - 1), msq (kraus B K) (j + 1) s ≤ q) →
        msq (kraus B K) n t ≤ A * (w * q + w⁻¹ + c) := by
  have hn1 : 1 ≤ n := by omega
  have hH0 : 0 < H := lt_of_lt_of_le one_pos hH
  obtain ⟨M₆, c₆, hM₆, hc₆, hb₆⟩ := Apriori.Emt_le_of_budget.{u} hH0.le (6 * n) (by omega)
  obtain ⟨M₂, c₂, hM₂, hc₂, hb₂⟩ := Apriori.Emt_le_of_budget.{u} hH0.le (2 * n) (by omega)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = statSup (1 + H) n := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; exact one_le_statSup (by linarith) n
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨A, hA0, hstep⟩ := step_pointwise.{u} hn hH hR1 (C' := (3 * (n : ℝ) ^ 2 * R) ^ 2 * R) (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hM₆0 : 0 ≤ M₆ := zero_le_one.trans hM₆
  have hM₂0 : 0 ≤ M₂ := zero_le_one.trans hM₂
  refine ⟨2 * H * A * (n + M₆ + M₂), min (min c₆ c₂) (1 / n), by positivity,
    lt_min (lt_min hc₆ hc₂) (one_div_pos.2 hn0), ?_⟩
  intro d ι _ B K ε η c hs hcc w q hw hq t ht hlow
  have hs6 := hs.mono (hcc.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hs2 := hs.mono (hcc.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hcn : c ≤ 1 / n := hcc.trans (min_le_right _ _)
  have hc1 : c ≤ 1 := hcn.trans (by rw [div_le_one hn0]; exact hn1')
  have hγn := hs.g_mul_le hn1 hcn
  have hv := hs.v_nonneg
  have hγ := hs.g_nonneg
  have hγ1 : gRate (kraus B K) ≤ 1 := Rates.gRate_le_one _
  have ha := hs.pos
  have hc0 : 0 ≤ c := ha.le.trans hs.rate_le
  have hd0 : 0 < d := lt_of_lt_of_le two_pos hs.two_le
  have hw0 : 0 ≤ w⁻¹ := (inv_pos.2 hw).le
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (vRate (kraus B K) + gRate (kraus B K))
      * (A * (w * (n * q) + w⁻¹ * M₆ + c * M₂)) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg ha.le (mul_nonneg hA0 (by positivity))
  -- the recursion
  have hrec : ∀ s < t, msq (kraus B K) n (s + 1)
      ≤ (1 - gRate (kraus B K) * n + (vRate (kraus B K) + gRate (kraus B K)) / (4 * H)) * msq (kraus B K) n s
        + b := by
    intro s hst
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hst' : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
    have hhier := isHier_hierSol (vRate (kraus B K)) (gRate (kraus B K))
    obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun j => hierSol (vRate (kraus B K)) (gRate (kraus B K)) j s := ⟨_, rfl⟩
    have hsol : ∀ j ≤ n, ∀ x ∈ Set.Icc (s : ℝ) (s + 1),
        hierSol (vRate (kraus B K)) (gRate (kraus B K)) j x ≤ R := fun j hj x hx => by
      rw [hR]
      exact hhier.le_of_budget hv hγ hγ1 ht hj (hs0.trans hx.1) (hx.2.trans hst')
    have heR : ∀ j, 1 ≤ j → j ≤ n → |e j| ≤ R := fun j _ hj => by
      rw [he]
      show |hierSol (vRate (kraus B K)) (gRate (kraus B K)) j s| ≤ R
      rw [abs_of_nonneg (zero_le_one.trans (hhier.one_le hv hγ j s hs0))]
      exact hsol j hj s ⟨le_rfl, by linarith⟩
    have hy : |hierSol (vRate (kraus B K)) (gRate (kraus B K)) n ((s : ℝ) + 1) - e n
        - (vRate (kraus B K) * hA e n + gRate (kraus B K) * hB e n)|
        ≤ (vRate (kraus B K) + gRate (kraus B K)) ^ 2 * ((3 * (n : ℝ) ^ 2 * R) ^ 2 * R) := by
      rw [he]
      exact hhier.abs_step_sub_le hv hγ hs0 hR1 hsol
    have hpt := hstep B K hs hc1 hcn e _ w heR hw hy
    -- integrate over the path of length `s`
    have e1 : msq (kraus B K) n (s + 1) = ∫ W, Pstep (kraus B K)
        (fun Y => (mt n Y - hierSol (vRate (kraus B K)) (gRate (kraus B K)) n ((s : ℝ) + 1)) ^ 2)
        (chain (kraus B K) s 1 W) ∂(pathMeasure s) := by
      have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := Nat.cast_succ s
      unfold msq
      rw [hcast]
      exact integral_chain_succ (kraus B K)
        (f := fun Y => (mt n Y - hierSol (vRate (kraus B K)) (gRate (kraus B K)) n ((s : ℝ) + 1)) ^ 2)
        (measurable_sq_sub n _) (fun _ hY => abs_sq_sub_le hY hn1 _) Matrix.PosSemidef.one s
    have iSum : Integrable (fun V => ∑ j ∈ Finset.range (n - 1),
        (mt (j + 1) (chain (kraus B K) s 1 V) - e (j + 1)) ^ 2) (pathMeasure s) :=
      integrable_finsetSum _ fun j _ =>
        integrable_sq_sub_chain (kraus B K) (n := j + 1) (by omega) (e (j + 1)) s
    obtain ⟨iR, eR⟩ := integral_lin (integrable_sq_sub_chain (kraus B K) hn1 (e n) s) iSum
      (integrable_mt_chain (kraus B K) Matrix.PosSemidef.one (by omega : 1 ≤ 6 * n) s)
      (integrable_mt_chain (kraus B K) Matrix.PosSemidef.one (by omega : 1 ≤ 2 * n) s)
      (1 - gRate (kraus B K) * n + (vRate (kraus B K) + gRate (kraus B K)) / (4 * H))
      (vRate (kraus B K) + gRate (kraus B K)) A w w⁻¹ c
    have hmono := integral_mono_ae (integrable_Pstep_chain (kraus B K) (measurable_sq_sub n _)
      (fun _ hY => abs_sq_sub_le hY hn1 (hierSol (vRate (kraus B K)) (gRate (kraus B K)) n ((s : ℝ) + 1)))
      Matrix.PosSemidef.one s) iR (by
        filter_upwards [chain_trace_pos_ae_NF hs.nf hs.two_le s] with W hW
        exact hpt _ (chain_posSemidef _ s 1 W Matrix.PosSemidef.one) hW)
    obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ V, ∑ j ∈ Finset.range (n - 1),
        (mt (j + 1) (chain (kraus B K) s 1 V) - e (j + 1)) ^ 2 ∂(pathMeasure s) := ⟨_, rfl⟩
    have hn2 : msq (kraus B K) n s = ∫ V, (mt n (chain (kraus B K) s 1 V) - e n) ^ 2 ∂(pathMeasure s) := by
      rw [he]; rfl
    have hle : msq (kraus B K) n (s + 1)
        ≤ (1 - gRate (kraus B K) * n + (vRate (kraus B K) + gRate (kraus B K)) / (4 * H)) * msq (kraus B K) n s
          + (vRate (kraus B K) + gRate (kraus B K)) * (A * (w * I + w⁻¹ * Emt (kraus B K) (6 * n) s
            + c * Emt (kraus B K) (2 * n) s)) := by
      rw [e1, hn2, hI]
      exact hmono.trans (le_of_eq eR)
    -- the lower orders and the moments
    have hbs : (vRate (kraus B K) + gRate (kraus B K)) * geoSum (gRate (kraus B K)) s ≤ H :=
      (mul_le_mul_of_nonneg_left (geoSum_mono hγ1 hst.le) ha.le).trans ht
    have hsum : I ≤ n * q := by
      rw [hI, integral_finsetSum _ fun j _ =>
        integrable_sq_sub_chain (kraus B K) (n := j + 1) (by omega) (e (j + 1)) s]
      have h1 : ∀ j ∈ Finset.range (n - 1),
          ∫ V, (mt (j + 1) (chain (kraus B K) s 1 V) - e (j + 1)) ^ 2 ∂(pathMeasure s) ≤ q := fun j hj => by
        rw [he]; exact hlow s hst.le j hj
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hq
    have hin := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsum hw.le)
      (mul_le_mul_of_nonneg_left (hb₆ B K hs6 s hbs) hw0)) (mul_le_mul_of_nonneg_left (hb₂ B K hs2 s hbs) hc0)
    rw [hb]
    exact hle.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin hA0) ha.le))
  have hαH : (vRate (kraus B K) + gRate (kraus B K)) / (4 * H) * H
      ≤ (vRate (kraus B K) + gRate (kraus B K)) / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_pos ha hH0
    linarith
  have h := rec_budget (u := msq (kraus B K) n) hγ (le_mul_of_one_le_right hγ hn1') hγn
    (div_nonneg ha.le (by positivity)) hb0 ha (msq_nonneg _ n) ht hαH hrec t le_rfl
  rw [msq_zero hd0 _ hn1] at h
  have e2 : 2 * b * H / (vRate (kraus B K) + gRate (kraus B K))
      = 2 * H * A * (n * (w * q) + M₆ * w⁻¹ + M₂ * c) := by
    rw [div_eq_iff ha.ne', hb]; ring
  rw [e2, mul_zero, zero_add] at h
  refine h.trans ?_
  have hcoll := mul_le_mul_of_nonneg_left (collect_le hn0.le hM₆0 hM₂0 (mul_nonneg hw.le hq) hw0 hc0)
    (by positivity : 0 ≤ 2 * H * A)
  exact hcoll.trans (le_of_eq (by ring))

/-- **Theorem A for a single system.** For `H ≥ 1`, `n ≥ 1` and `δ > 0` there is `c > 0` such that
`E (m̃_j(X_t) − e_j(t))² ≤ δ` for `1 ≤ j ≤ n`, every system with `SmallErr c`, and every `t` with `(v + γ) S_t ≤ H`. -/
theorem moment_claim {H : ℝ} (hH : 1 ≤ H) (n : ℕ) (hn : 1 ≤ n) : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ}, SmallErr c B K ε η → ∀ t : ℕ,
      (vRate (kraus B K) + gRate (kraus B K)) * geoSum (gRate (kraus B K)) t ≤ H →
      ∀ j, 1 ≤ j → j ≤ n → msq (kraus B K) j t ≤ δ := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro δ hδ
    refine ⟨1, one_pos, ?_⟩
    intro d ι _ B K ε η hs t _ j hj1 hj2
    obtain rfl : j = 1 := le_antisymm hj2 hj1
    rw [msq_one hs t]
    exact hδ.le
  | succ n hn ih =>
    intro δ hδ
    obtain ⟨A, c₀, hA0, hc₀, hstep⟩ := moment_step.{u} (by omega : 2 ≤ n + 1) hH
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = δ / (3 * (A + 1)) := ⟨_, rfl⟩
    have hz0 : 0 < z := by rw [hz]; positivity
    have hAz : A * (z + z + z) ≤ δ := by
      have h1 : z * (3 * (A + 1)) = δ := by rw [hz]; exact div_mul_cancel₀ _ (by positivity)
      linarith
    obtain ⟨c₁, hc₁, h₁⟩ := ih (z ^ 2) (by positivity)
    obtain ⟨c₂, hc₂, h₂⟩ := ih δ hδ
    refine ⟨min (min c₁ c₂) (min c₀ z), lt_min (lt_min hc₁ hc₂) (lt_min hc₀ hz0), ?_⟩
    intro d ι _ B K ε η hs t ht j hj1 hj2
    have hs1 := hs.mono ((min_le_left _ _).trans (min_le_left _ _))
    have hs2 := hs.mono ((min_le_left _ _).trans (min_le_right _ _))
    rcases Nat.lt_or_ge n j with hj | hj
    · obtain rfl : j = n + 1 := by omega
      have h := hstep B K hs ((min_le_right _ _).trans (min_le_left _ _)) z⁻¹ (z ^ 2) (inv_pos.2 hz0)
        (sq_nonneg z) t ht (fun s hst i hi => by
          rw [Finset.mem_range] at hi
          exact h₁ B K hs1 s ((mul_le_mul_of_nonneg_left (geoSum_mono (Rates.gRate_le_one _) hst)
            hs.pos.le).trans ht) (i + 1) (by omega) (by omega))
      have e : z⁻¹ * z ^ 2 = z := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hz0.ne', one_mul]
      rw [e, inv_inv] at h
      refine h.trans ((mul_le_mul_of_nonneg_left ?_ hA0).trans hAz)
      have : min (min c₁ c₂) (min c₀ z) ≤ z := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    · exact h₂ B K hs2 t ht j hj1 hj

/-! ## The limit -/

/-- `errScale → 0` under `d → ∞`, `ε, η → 0`, `v + γ > 0` and (H) `(ε³ + εη + η²)/(v + γ) → 0` -/
theorem errScale_tendsto {d : ℕ → ℕ} {ι : ℕ → Type u} [∀ n, Fintype (ι n)] {B : ∀ n, Mat (d n)}
    {K : ∀ n, ι n → Mat (d n)} {ε η : ℕ → ℝ} (hd : ∀ n, 2 ≤ d n) (hNF : ∀ n, NF (B n) (K n) (ε n) (η n))
    (hdlim : Tendsto (fun n => (d n : ℝ)) atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0))
    (hpos : ∀ n, 0 < vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))
    (hH : Tendsto (fun n => (ε n ^ 3 + ε n * η n + η n ^ 2)
        / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0)) :
    Tendsto (fun n => errScale (d n) (vRate (kraus (B n) (K n))) (gRate (kraus (B n) (K n))) (ε n) (η n))
      atTop (𝓝 0) := by
  have hε1 : ∀ᶠ n in atTop, ε n < 1 := (tendsto_order.1 hε).2 1 one_pos
  have hvg : Tendsto (fun n => vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => 4 / 3 * (3 * ε n + η n) ^ 2 + η n) atTop (𝓝 0) := by
      have := (((hε.const_mul 3).add hη).pow 2).const_mul (4 / 3) |>.add hη
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => (hpos n).le) ?_ hlim
    filter_upwards [hε1] with n hn
    have h := hNF n
    have hd0 : 0 < d n := by have := hd n; omega
    have h1 := Rates.vRate_le h (hd n) hn.le
    have h2 := (Rates.gRate_le_eta1 h hd0).trans (Rates.eta1_le h hd0)
    linarith
  have hlim : Tendsto (fun n => 3 * ((ε n ^ 3 + ε n * η n + η n ^ 2)
      / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) + 2 * (d n : ℝ)⁻¹
      + (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0) := by
    have := ((hH.const_mul 3).add ((tendsto_inv_atTop_zero.comp hdlim).const_mul 2)).add hvg
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
  · have h := hNF n
    have hd0 : 0 < d n := by have := hd n; omega
    exact Rates.errScale_nonneg (Rates.vRate_nonneg _ (hd n)) (Rates.gRate_nonneg h (hd n))
      (Rates.eps_nonneg h hd0) (Rates.eta_nonneg h hd0)
  · filter_upwards [hε1] with n hn
    have h := hNF n
    have hd0 : 0 < d n := by have := hd n; omega
    exact Rates.errScale_le (by have := hd n; omega) (Rates.vRate_nonneg _ (hd n))
      (Rates.gRate_nonneg h (hd n)) (Rates.eps_nonneg h hd0) hn.le (Rates.eta_nonneg h hd0) (hpos n)

/-- under the hypotheses of Theorem A, `SmallErr c` holds eventually, for every `c > 0` -/
theorem eventually_smallErr {c : ℝ} (hc : 0 < c) {d : ℕ → ℕ} {ι : ℕ → Type u} [∀ n, Fintype (ι n)]
    {B : ∀ n, Mat (d n)} {K : ∀ n, ι n → Mat (d n)} {ε η : ℕ → ℝ} (hd : ∀ n, 2 ≤ d n)
    (hNF : ∀ n, NF (B n) (K n) (ε n) (η n))
    (hdlim : Tendsto (fun n => (d n : ℝ)) atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0))
    (hpos : ∀ n, 0 < vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))
    (hH : Tendsto (fun n => (ε n ^ 3 + ε n * η n + η n ^ 2)
        / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, SmallErr c (B n) (K n) (ε n) (η n) := by
  have hεη : Tendsto (fun n => ε n + η n) atTop (𝓝 0) := by simpa using hε.add hη
  filter_upwards [(tendsto_order.1 hεη).2 (1 / 6) (by norm_num),
    (tendsto_order.1 (errScale_tendsto hd hNF hdlim hε hη hpos hH)).2 c hc] with n h1 h2
  exact ⟨hd n, hNF n, h1.le, hpos n, h2.le⟩

/-! ## Theorem A -/

/-- **Theorem A(b)** (moments): `E |m̃_k(ρ_t) − m_k(vt, γt)|² → 0` uniformly in `t ∈ ℕ` when `θ ≥ θ₀`. -/
theorem theoremA_b : TheoremA_b := by
  intro θ₀ hθ k hk m hmf d ι _ B K ε η hd hNF hdlim hεlim hηlim hpos hH hθv δ hδ
  have hB1 : 1 ≤ 1 + 2 / θ₀ := by linarith [div_pos two_pos hθ]
  obtain ⟨c, hc, hclaim⟩ := moment_claim.{0} hB1 k (by omega) δ hδ
  filter_upwards [eventually_smallErr hc hd hNF hdlim hεlim hηlim hpos hH] with n hs t
  rw [hier_family_eq hmf hs.v_nonneg hs.g_nonneg (Nat.cast_nonneg t) k]
  exact hclaim (B n) (K n) hs t (budget_b (Rates.gRate_le_one _) hθ (hθv n) t) k (by omega) le_rfl

/-- **Theorem A(a)** (moments): `E |m̃_k(ρ_t) − m_k(vt, γt)|² → 0` uniformly in `t` with `(v + γ) t ≤ T`. -/
theorem theoremA_a : TheoremA_a := by
  intro T hT k hk m hmf d ι _ B K ε η hd hNF hdlim hεlim hηlim hpos hH δ hδ
  obtain ⟨c, hc, hclaim⟩ := moment_claim.{0} (by linarith : 1 ≤ T + 1) k (by omega) δ hδ
  filter_upwards [eventually_smallErr hc hd hNF hdlim hεlim hηlim hpos hH] with n hs t ht
  rw [hier_family_eq hmf hs.v_nonneg hs.g_nonneg (Nat.cast_nonneg t) k]
  exact hclaim (B n) (K n) hs t (budget_a hs.v_nonneg hs.g_nonneg (Rates.gRate_le_one _) ht) k (by omega) le_rfl

end NoisyA.MomentProof

end
