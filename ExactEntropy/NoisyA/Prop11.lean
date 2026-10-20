import ExactEntropy.NoisyA.ProdMoments
import ExactEntropy.NoisyA.Apriori
import ExactEntropy.NoisyA.Bridge

/-!
# NoisyA/Prop11: Proposition 11 of `moment_theorem.tex` (discrete form: chain versus Euler scheme)

Plan `writeups/noisy/thmA_formal_plan.md`, §4 row `Prop11`. Notation: `v = vRate (kraus B K)`,
`γ = gRate (kraus B K)`, `Q_κ(t) = E π_κ(X_t)` (`ProdMoments.Q`, chain started at `X_0 = 1`),
`Δ = ε³ + εη + η² + (v + γ)/d` (`ProdMoments.Delta`), `Δ₂ = ε⁴ + η² + (v + εη + η²)/d²` (`Fluct.Delta2`).

The comparison variable is `X_κ(t) = Q_κ(t) − π_κ(eul v γ t)` (`Xc`). By `chain_rec` and `eul_prod_step` it satisfies
`X(t+1) = X(t) + 𝓛 X(t) + r(t)` (`Xc_step`), `X(0) = 0` (`Xc_init`: `X_0 = 1` has `m̃_k = 1 = eul_k(0)`),
`X_∅ ≡ 0` (`Xc_empty`), with `|r_κ(t)| ≤ C_W (Δ + Δ₂) E m̃_{2W+1}(X_t) + (v + γ)² eulErrC W M` (`abs_res_le`).

## Main results
* `prop11_b` (case (b), `θ₀ v ≤ 2γ`): there are `A, c > 0` such that, if `d ≥ 2`, `NF B K ε η`, `ε + η ≤ 1/6`,
  `0 < v + γ`, `γ W ≤ 1`, `v + γ ≤ 1`, `η ≤ c`, `Δ ≤ c γ`, then for all `t ∈ ℕ` and `κ ∈ PW W`:
  `|Q_κ(t) − π_κ(eul v γ t)| ≤ A · errScale`, `errScale = (Δ + Δ₂)/(v + γ) + (v + γ)`.
* `prop11_a` (case (a)): there is `A` such that, if `d ≥ 2`, NF, `ε + η ≤ 1/6`, `0 < v + γ`, `γ W ≤ 1`,
  `v + γ ≤ 1`, `Δ ≤ v + γ`, then for all `t` with `(v + γ) t ≤ T` and `κ ∈ PW W`: the same bound.
* `integral_sq_sub_eq`: `E (m̃_k(X_t) − a)² = X_{k,k}(t) − 2a X_k(t) + (eul_k(t) − a)²` (via `q_{k,k} = q_k²`).
* `errScale_le`: `errScale ≤ 3 (ε³ + εη + η²)/(v + γ) + 2/d + (v + γ)` (for `0 ≤ ε ≤ 1`, `d ≥ 1`), so
  `errScale → 0` under (H), `d → ∞`, `v + γ → 0`.
-/

open Matrix MeasureTheory Finset
open scoped ComplexOrder

noncomputable section

namespace NoisyA.Prop11

open ExactEntropyStatement (pathMeasure)
open NoisyStatement (chain)
open ProdMoments (Q)

universe u

/-- the error scale `(Δ + Δ₂)/(v + γ) + (v + γ)` of Proposition 11 -/
def errScale (d : ℕ) (v γ ε η : ℝ) : ℝ :=
  (ProdMoments.Delta d v γ ε η + Fluct.Delta2 d v ε η) / (v + γ) + (v + γ)

theorem Delta2_nonneg {d : ℕ} {v ε η : ℝ} (hv : 0 ≤ v) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    0 ≤ Fluct.Delta2 d v ε η := by
  unfold Fluct.Delta2; positivity

theorem errScale_nonneg {d : ℕ} {v γ ε η : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    0 ≤ errScale d v γ ε η := by
  unfold errScale
  have := ProdMoments.Delta_nonneg (d := d) hv hγ hε hη
  have := Delta2_nonneg (d := d) hv hε hη
  positivity

/-- `Δ + Δ₂ ≤ errScale · (v + γ)` -/
theorem Delta_le_errScale {d : ℕ} {v γ ε η : ℝ} (hv : 0 ≤ v) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hpos : 0 < v + γ) :
    ProdMoments.Delta d v γ ε η + Fluct.Delta2 d v ε η ≤ errScale d v γ ε η * (v + γ) := by
  unfold errScale
  have h2 := Delta2_nonneg (d := d) hv hε hη
  rw [add_mul, div_mul_cancel₀ _ hpos.ne']
  nlinarith

theorem vg_le_errScale {d : ℕ} {v γ ε η : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    v + γ ≤ errScale d v γ ε η := by
  unfold errScale
  have := ProdMoments.Delta_nonneg (d := d) hv hγ hε hη
  have := Delta2_nonneg (d := d) hv hε hη
  have : 0 ≤ (ProdMoments.Delta d v γ ε η + Fluct.Delta2 d v ε η) / (v + γ) := by positivity
  linarith

/-- `errScale ≤ 3 (ε³ + εη + η²)/(v + γ) + 2/d + (v + γ)` -/
theorem errScale_le {d : ℕ} {v γ ε η : ℝ} (hd : 1 ≤ d) (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hη : 0 ≤ η) (hpos : 0 < v + γ) :
    errScale d v γ ε η ≤ 3 * ((ε ^ 3 + ε * η + η ^ 2) / (v + γ)) + 2 * (d : ℝ)⁻¹ + (v + γ) := by
  unfold errScale ProdMoments.Delta Fluct.Delta2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have he4 : ε ^ 4 ≤ ε ^ 3 := by
    have : ε ^ 4 = ε ^ 3 * ε := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hε1
  have hx : (v + ε * η + η ^ 2) / (d : ℝ) ^ 2 ≤ (v + γ) / d + (ε * η + η ^ 2) := by
    rw [add_div]
    have h1 : v / (d : ℝ) ^ 2 ≤ (v + γ) / d := by
      calc v / (d : ℝ) ^ 2 ≤ v / d := div_le_div_of_nonneg_left hv hd0 hdd
        _ ≤ (v + γ) / d := div_le_div_of_nonneg_right (by linarith) hd0.le
    have h2 : (ε * η + η ^ 2) / (d : ℝ) ^ 2 ≤ ε * η + η ^ 2 :=
      div_le_self (by positivity) (by nlinarith)
    have e : (v + ε * η + η ^ 2) / (d : ℝ) ^ 2 = v / (d : ℝ) ^ 2 + (ε * η + η ^ 2) / (d : ℝ) ^ 2 := by ring
    rw [← add_div, e]; linarith
  have hsum : ε ^ 3 + ε * η + η ^ 2 + (v + γ) / d + (ε ^ 4 + η ^ 2 + (v + ε * η + η ^ 2) / (d : ℝ) ^ 2)
      ≤ 3 * (ε ^ 3 + ε * η + η ^ 2) + 2 * ((v + γ) / d) := by
    have : 0 ≤ ε * η := by positivity
    have : 0 ≤ ε ^ 3 := by positivity
    nlinarith
  have hfin : (ε ^ 3 + ε * η + η ^ 2 + (v + γ) / d + (ε ^ 4 + η ^ 2 + (v + ε * η + η ^ 2) / (d : ℝ) ^ 2))
      / (v + γ) ≤ 3 * ((ε ^ 3 + ε * η + η ^ 2) / (v + γ)) + 2 * (d : ℝ)⁻¹ := by
    rw [div_le_iff₀ hpos]
    have e : (3 * ((ε ^ 3 + ε * η + η ^ 2) / (v + γ)) + 2 * (d : ℝ)⁻¹) * (v + γ)
        = 3 * (ε ^ 3 + ε * η + η ^ 2) + 2 * ((v + γ) / d) := by
      field_simp
    rw [e]; exact hsum
  linarith

/-! ## The comparison variable -/

section comparison

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- `X_κ(t) = Q_κ(t) − π_κ(eul v γ t)` -/
def Xc (K : ι → Mat d) (v γ : ℝ) (t : ℕ) (κ : Multiset ℕ) : ℝ := Q K t κ - prodMom (eul v γ t) κ

/-- the residual `r_κ(t) = e_κ(t) − e′_κ(t)` (chain error minus Euler defect) -/
def res (K : ι → Mat d) (v γ : ℝ) (t : ℕ) (κ : Multiset ℕ) : ℝ :=
  (Q K (t + 1) κ - Q K t κ - Lop v γ (Q K t) κ) - eulErr v γ t κ

theorem Q_empty (K : ι → Mat d) (t : ℕ) : Q K t 0 = 1 := by
  simp [Q, mtProd]

theorem Xc_empty (K : ι → Mat d) (v γ : ℝ) (t : ℕ) : Xc K v γ t 0 = 0 := by
  simp [Xc, Q_empty]

theorem mtProd_one (hd : 0 < d) {κ : Multiset ℕ} (hκ : ∀ k ∈ κ, 1 ≤ k) : mtProd κ (1 : Mat d) = 1 := by
  unfold mtProd
  rw [Multiset.map_congr rfl (fun k hk => Apriori.mt_one_mat hd (hκ k hk))]
  simp

theorem prodMom_eul_zero (v γ : ℝ) (κ : Multiset ℕ) : prodMom (eul v γ 0) κ = 1 := by
  simp [prodMom, eul]

theorem Xc_init (hd : 0 < d) (K : ι → Mat d) (v γ : ℝ) {κ : Multiset ℕ} (hκ : ∀ k ∈ κ, 1 ≤ k) :
    Xc K v γ 0 κ = 0 := by
  have h1 : Q K 0 κ = 1 := by
    unfold Q
    simp only [chain]
    rw [mtProd_one hd hκ]
    simp
  simp [Xc, h1, prodMom_eul_zero]

theorem Xc_step (K : ι → Mat d) (v γ : ℝ) (t : ℕ) (κ : Multiset ℕ) :
    Xc K v γ (t + 1) κ = Xc K v γ t κ + Lop v γ (Xc K v γ t) κ + res K v γ t κ := by
  have e : Xc K v γ t = Q K t - prodMom (eul v γ t) := funext fun _ => rfl
  have hL : Lop v γ (Xc K v γ t) κ = Lop v γ (Q K t) κ - Lop v γ (prodMom (eul v γ t)) κ := by
    rw [e, Lop_sub]
  rw [hL]
  unfold Xc res eulErr
  ring

theorem prodMom_pair (m : ℕ → ℝ) (k : ℕ) : prodMom m {k, k} = m k ^ 2 := by
  simp [prodMom, sq]

/-- `E (m̃_k(X_t) − a)² = Q_{k,k} − 2a Q_k + a²` -/
theorem integral_sq_sub (K : ι → Mat d) {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (a : ℝ) :
    ∫ V, (mt k (chain K t 1 V) - a) ^ 2 ∂(pathMeasure t) = Q K t {k, k} - 2 * a * Q K t {k} + a ^ 2 := by
  have hi : Integrable (fun V => mt k (chain K t 1 V)) (pathMeasure t) :=
    integrable_mt_chain K PosSemidef.one hk t
  have hi2 : Integrable (fun V => mtProd {k, k} (chain K t 1 V)) (pathMeasure t) :=
    ProdMoments.integrable_mtProd_chain_any K PosSemidef.one _ t
  have e : ∀ V, (mt k (chain K t 1 V) - a) ^ 2
      = mtProd {k, k} (chain K t 1 V) - 2 * a * mt k (chain K t 1 V) + a ^ 2 := by
    intro V; simp only [mtProd, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]; ring
  have h3 : Integrable (fun V => mtProd {k, k} (chain K t 1 V) - 2 * a * mt k (chain K t 1 V))
      (pathMeasure t) := hi2.sub (hi.const_mul _)
  have hint : ∫ V, (mt k (chain K t 1 V) - a) ^ 2 ∂(pathMeasure t)
      = (∫ V, mtProd {k, k} (chain K t 1 V) ∂(pathMeasure t))
        - 2 * a * (∫ V, mt k (chain K t 1 V) ∂(pathMeasure t)) + a ^ 2 := by
    simp_rw [e]
    rw [integral_add h3 (integrable_const _), integral_sub hi2 (hi.const_mul _), integral_const_mul,
      integral_const]
    simp
  rw [hint]
  have hQ1 : Q K t {k} = ∫ V, mt k (chain K t 1 V) ∂(pathMeasure t) := by
    unfold Q; congr 1; funext V; simp [mtProd]
  rw [hQ1]
  rfl

/-- `E (m̃_k(X_t) − a)² = X_{k,k}(t) − 2a X_k(t) + (eul_k(t) − a)²` -/
theorem integral_sq_sub_eq (K : ι → Mat d) {k : ℕ} (hk : 1 ≤ k) (v γ : ℝ) (t : ℕ) (a : ℝ) :
    ∫ V, (mt k (chain K t 1 V) - a) ^ 2 ∂(pathMeasure t)
      = Xc K v γ t {k, k} - 2 * a * Xc K v γ t {k} + (eul v γ t k - a) ^ 2 := by
  rw [integral_sq_sub K hk t a]
  unfold Xc
  rw [prodMom_pair]
  simp only [prodMom, Multiset.map_singleton, Multiset.prod_singleton]
  ring

end comparison

/-! ## The residual bound -/

theorem abs_res_le {d : ℕ} {ι : Type u} [Fintype ι] {B : Mat d} {K : ι → Mat d} {ε η : ℝ} {W : ℕ} {C : ℝ}
    (hC : ∀ κ : Multiset ℕ, (∀ k ∈ κ, 2 ≤ k) → κ.sum ≤ W → ∀ t : ℕ,
      |Q (kraus B K) (t + 1) κ - Q (kraus B K) t κ
          - Lop (vRate (kraus B K)) (gRate (kraus B K)) (Q (kraus B K) t) κ|
        ≤ C * (ProdMoments.Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η
            + Fluct.Delta2 d (vRate (kraus B K)) ε η)
          * ∫ V, mt (2 * W + 1) (chain (kraus B K) t 1 V) ∂(pathMeasure t))
    (hC0 : 0 ≤ C) (hd : 2 ≤ d) (h : NF B K ε η)
    (hW : gRate (kraus B K) * W ≤ 1) (hvγ : vRate (kraus B K) + gRate (kraus B K) ≤ 1)
    {t : ℕ} {M Ma : ℝ} (hM : eul (vRate (kraus B K)) (gRate (kraus B K)) t W ≤ M)
    (hMa : Apriori.Emt (kraus B K) (2 * W + 1) t ≤ Ma) {κ : Multiset ℕ} (hκ : κ ∈ PW W) :
    |res (kraus B K) (vRate (kraus B K)) (gRate (kraus B K)) t κ|
      ≤ C * (ProdMoments.Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η
            + Fluct.Delta2 d (vRate (kraus B K)) ε η) * Ma
        + (vRate (kraus B K) + gRate (kraus B K)) ^ 2 * eulErrC W M := by
  set v := vRate (kraus B K)
  set γ := gRate (kraus B K)
  have hd0 : 0 < d := by omega
  have hv0 : 0 ≤ v := Rates.vRate_nonneg _ hd
  have hγ0 : 0 ≤ γ := Rates.gRate_nonneg h hd
  have hε0 : 0 ≤ ε := Rates.eps_nonneg h hd0
  have hη0 : 0 ≤ η := Rates.eta_nonneg h hd0
  obtain ⟨hκ2, hκW⟩ := mem_PW.mp hκ
  have h1 := hC κ hκ2 hκW t
  have h2 := abs_eulErr_le hv0 hγ0 hW hvγ hM hκ
  have hDD : 0 ≤ C * (ProdMoments.Delta d v γ ε η + Fluct.Delta2 d v ε η) := by
    have := ProdMoments.Delta_nonneg (d := d) hv0 hγ0 hε0 hη0
    have := Delta2_nonneg (d := d) hv0 hε0 hη0
    positivity
  have h3 : C * (ProdMoments.Delta d v γ ε η + Fluct.Delta2 d v ε η)
      * ∫ V, mt (2 * W + 1) (chain (kraus B K) t 1 V) ∂(pathMeasure t)
      ≤ C * (ProdMoments.Delta d v γ ε η + Fluct.Delta2 d v ε η) * Ma :=
    mul_le_mul_of_nonneg_left hMa hDD
  unfold res
  calc _ ≤ |Q (kraus B K) (t + 1) κ - Q (kraus B K) t κ - Lop v γ (Q (kraus B K) t) κ| + |eulErr v γ t κ| :=
        abs_sub _ _
    _ ≤ _ := by linarith

/-! ## Proposition 11, case (b) -/

/-- **Proposition 11(b), discrete form.** For `W ∈ ℕ`, `θ₀ > 0` there are `A ≥ 0`, `c > 0` such that, if `d ≥ 2`,
`NF B K ε η`, `ε + η ≤ 1/6`, `θ₀ v ≤ 2γ`, `0 < v + γ`, `γ W ≤ 1`, `v + γ ≤ 1`, `η ≤ c`, `Δ ≤ c γ`, then for all
`t ∈ ℕ` and `κ ∈ PW W`: `|E π_κ(X_t) − π_κ(eul v γ t)| ≤ A ((Δ + Δ₂)/(v + γ) + (v + γ))`. -/
theorem prop11_b (W : ℕ) {θ₀ : ℝ} (hθ : 0 < θ₀) : ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 → θ₀ * vRate (kraus B K) ≤ 2 * gRate (kraus B K) →
      0 < vRate (kraus B K) + gRate (kraus B K) → gRate (kraus B K) * W ≤ 1 →
      vRate (kraus B K) + gRate (kraus B K) ≤ 1 → η ≤ c →
      ProdMoments.Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ c * gRate (kraus B K) →
      ∀ t : ℕ, ∀ κ ∈ PW W,
        |Xc (kraus B K) (vRate (kraus B K)) (gRate (kraus B K)) t κ|
          ≤ A * errScale d (vRate (kraus B K)) (gRate (kraus B K)) ε η := by
  obtain ⟨Cw, hCw0, hrec⟩ := ProdMoments.chain_rec.{u} W
  obtain ⟨c, hc0, hap⟩ := Apriori.apriori_b'.{u} (2 * W + 1) (by omega) θ₀ hθ
  set Ma := Apriori.boundB θ₀ (2 * W + 1) with hMa_def
  set Me := statSup (1 + 1 / θ₀) W with hMe_def
  set N : ℝ := ((PWp W).card : ℝ) with hN_def
  set ρ : ℝ := (1 + 2 / θ₀) / 2 with hρ_def
  have hMa0 : 0 ≤ Ma := le_trans zero_le_one (Apriori.one_le_boundB hθ _)
  have hMe1 : 1 ≤ Me := one_le_statSup (by have : 0 < 1 / θ₀ := (by positivity); linarith) W
  have hρ0 : 0 ≤ ρ := by positivity
  have hE0 : 0 ≤ eulErrC W Me := by unfold eulErrC; positivity
  set G : ℝ := (1 + W ^ 2 * N * ρ) ^ ((W + 1) * W) with hG_def
  have hG1 : 1 ≤ G := one_le_pow₀ (by have : 0 ≤ (W : ℝ) ^ 2 * N * ρ := (by positivity); linarith)
  refine ⟨ρ * G * (Cw * Ma + eulErrC W Me), c, by positivity, hc0, ?_⟩
  intro d ι _ B K ε η hd h hεη hθv hpos hW hvγ1 hη hΔ t κ hκ
  set v := vRate (kraus B K) with hv_def
  set γ := gRate (kraus B K) with hγ_def
  have hd0 : 0 < d := by omega
  have hv0 : 0 ≤ v := Rates.vRate_nonneg _ hd
  have hγ0 : 0 ≤ γ := Rates.gRate_nonneg h hd
  have hε0 : 0 ≤ ε := Rates.eps_nonneg h hd0
  have hη0 : 0 ≤ η := Rates.eta_nonneg h hd0
  have hγ : 0 < γ := by
    rcases hγ0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have : θ₀ * v ≤ 0 := by rw [← heq] at hθv; linarith
      have : v ≤ 0 := by
        by_contra hc; have := mul_pos hθ (not_le.mp hc); linarith
      linarith
  have hS0 := errScale_nonneg (d := d) hv0 hγ0 hε0 hη0 (ε := ε)
  have hA0 : 0 ≤ ρ * G * (Cw * Ma + eulErrC W Me) := by positivity
  -- the empty multiset
  by_cases hκ0 : κ = 0
  · subst hκ0; rw [Xc_empty, abs_zero]; positivity
  have hκp : κ ∈ PWp W := mem_PWp.mpr ⟨hκ0, hκ⟩
  -- the residual bound
  set DD := ProdMoments.Delta d v γ ε η + Fluct.Delta2 d v ε η with hDD_def
  have hDD0 : 0 ≤ DD := by
    have := ProdMoments.Delta_nonneg (d := d) hv0 hγ0 hε0 hη0
    have := Delta2_nonneg (d := d) hv0 hε0 hη0
    positivity
  set rbar := Cw * DD * Ma + (v + γ) ^ 2 * eulErrC W Me with hrbar_def
  have hrbar0 : 0 ≤ rbar := by positivity
  have hr : ∀ s, ∀ l ∈ PWp W, |res (kraus B K) v γ s l| ≤ rbar := by
    intro s l hl
    exact abs_res_le (hrec B K hd h hεη) hCw0 hd h hW hvγ1
      (eul_le_stat hv0 hγ0 hθ hθv hW s W le_rfl)
      (hap B K hd h hεη hθv hη hΔ s) (PWp_subset W hl)
  have key := prod_gronwall_b hv0 hγ hW (Xc (kraus B K) v γ) (res (kraus B K) v γ) hrbar0
    (Xc_empty _ v γ) (fun s l _ => Xc_step _ v γ s l) hr
    (fun l hl => Xc_init hd0 _ v γ fun k hk => by
      have := (mem_PW.mp (PWp_subset W hl)).1 k hk; omega) t κ hκp
  -- estimate the Gronwall bound
  have hvγρ : v + γ ≤ 2 * γ * ρ := by
    have : v ≤ 2 * γ / θ₀ := by rw [le_div_iff₀ hθ]; linarith
    have e : 2 * γ * ρ = γ + 2 * γ / θ₀ := by rw [hρ_def]; field_simp
    rw [e]; linarith
  have hbase : 1 + W ^ 2 * (v + γ) * (PWp W).card / (2 * γ) ≤ 1 + W ^ 2 * N * ρ := by
    have : (v + γ) / (2 * γ) ≤ ρ := by rw [div_le_iff₀ (by positivity)]; linarith
    have e : (W : ℝ) ^ 2 * (v + γ) * (PWp W).card / (2 * γ) = W ^ 2 * N * ((v + γ) / (2 * γ)) := by
      rw [hN_def]; ring
    rw [e]
    have : (0 : ℝ) ≤ W ^ 2 * N := by positivity
    nlinarith
  have hpow : (1 + W ^ 2 * (v + γ) * (PWp W).card / (2 * γ)) ^ rk W κ ≤ G := by
    have h1 : (1 : ℝ) ≤ 1 + W ^ 2 * (v + γ) * (PWp W).card / (2 * γ) := by
      have : (0 : ℝ) ≤ W ^ 2 * (v + γ) * (PWp W).card / (2 * γ) := by positivity
      linarith
    calc _ ≤ (1 + W ^ 2 * N * ρ) ^ rk W κ := pow_le_pow_left₀ (by linarith) hbase _
      _ ≤ G := pow_le_pow_right₀ (by linarith) (rk_le hκ)
  have hrb : rbar / (2 * γ) ≤ ρ * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) := by
    have hDDle := Delta_le_errScale (d := d) hv0 hε0 hη0 hpos (ε := ε)
    have hvle := vg_le_errScale (d := d) hv0 hγ0 hε0 hη0 (ε := ε)
    -- `rbar ≤ (v+γ) (Cw Ma + eulErrC) errScale`
    have h1 : rbar ≤ (v + γ) * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) := by
      have a1 : Cw * DD * Ma ≤ Cw * Ma * (errScale d v γ ε η * (v + γ)) := by
        have : Cw * DD * Ma = Cw * Ma * DD := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hDDle (by positivity)
      have a2 : (v + γ) ^ 2 * eulErrC W Me ≤ (v + γ) * (eulErrC W Me * errScale d v γ ε η) := by
        have : (v + γ) ^ 2 * eulErrC W Me = (v + γ) * (eulErrC W Me * (v + γ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvle hE0) hpos.le
      calc rbar = Cw * DD * Ma + (v + γ) ^ 2 * eulErrC W Me := rfl
        _ ≤ Cw * Ma * (errScale d v γ ε η * (v + γ)) + (v + γ) * (eulErrC W Me * errScale d v γ ε η) :=
            add_le_add a1 a2
        _ = (v + γ) * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) := by ring
    rw [div_le_iff₀ (by positivity)]
    have hX0 : 0 ≤ (Cw * Ma + eulErrC W Me) * errScale d v γ ε η := by positivity
    calc rbar ≤ (v + γ) * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) := h1
      _ ≤ (2 * γ * ρ) * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) :=
          mul_le_mul_of_nonneg_right hvγρ hX0
      _ = ρ * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) * (2 * γ) := by ring
  calc |Xc (kraus B K) v γ t κ|
      ≤ rbar / (2 * γ) * (1 + W ^ 2 * (v + γ) * (PWp W).card / (2 * γ)) ^ rk W κ := key
    _ ≤ (ρ * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η)) * G := by
        apply mul_le_mul hrb hpow (by positivity) (by positivity)
    _ = ρ * G * (Cw * Ma + eulErrC W Me) * errScale d v γ ε η := by ring

/-! ## Proposition 11, case (a) -/

/-- **Proposition 11(a), discrete form.** For `W ∈ ℕ`, `T ≥ 0` there is `A ≥ 0` such that, if `d ≥ 2`,
`NF B K ε η`, `ε + η ≤ 1/6`, `0 < v + γ`, `γ W ≤ 1`, `v + γ ≤ 1`, `Δ ≤ v + γ`, then for all `t ∈ ℕ` with
`(v + γ) t ≤ T` and `κ ∈ PW W`: `|E π_κ(X_t) − π_κ(eul v γ t)| ≤ A ((Δ + Δ₂)/(v + γ) + (v + γ))`. -/
theorem prop11_a (W : ℕ) {T : ℝ} (hT : 0 ≤ T) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 →
      0 < vRate (kraus B K) + gRate (kraus B K) → gRate (kraus B K) * W ≤ 1 →
      vRate (kraus B K) + gRate (kraus B K) ≤ 1 →
      ProdMoments.Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ vRate (kraus B K) + gRate (kraus B K) →
      ∀ t : ℕ, (vRate (kraus B K) + gRate (kraus B K)) * t ≤ T → ∀ κ ∈ PW W,
        |Xc (kraus B K) (vRate (kraus B K)) (gRate (kraus B K)) t κ|
          ≤ A * errScale d (vRate (kraus B K)) (gRate (kraus B K)) ε η := by
  obtain ⟨Cw, hCw0, hrec⟩ := ProdMoments.chain_rec.{u} W
  obtain ⟨Ma₀, hap⟩ := Apriori.apriori_a'.{u} (2 * W + 1) (by omega) T hT
  set Ma := max Ma₀ 0 with hMa_def
  set Me : ℝ := 4 ^ (W - 1) * Real.exp (W * T) with hMe_def
  set N : ℝ := ((PWp W).card : ℝ) with hN_def
  have hMa0 : 0 ≤ Ma := le_max_right _ _
  have hMe0 : 0 ≤ Me := by positivity
  have hE0 : 0 ≤ eulErrC W Me := by unfold eulErrC; positivity
  set G : ℝ := Real.exp (W ^ 2 * N * T) with hG_def
  refine ⟨T * G * (Cw * Ma + eulErrC W Me), by positivity, ?_⟩
  intro d ι _ B K ε η hd h hεη hpos hW hvγ1 hΔ t ht κ hκ
  set v := vRate (kraus B K) with hv_def
  set γ := gRate (kraus B K) with hγ_def
  have hd0 : 0 < d := by omega
  have hv0 : 0 ≤ v := Rates.vRate_nonneg _ hd
  have hγ0 : 0 ≤ γ := Rates.gRate_nonneg h hd
  have hε0 : 0 ≤ ε := Rates.eps_nonneg h hd0
  have hη0 : 0 ≤ η := Rates.eta_nonneg h hd0
  have hS0 := errScale_nonneg (d := d) hv0 hγ0 hε0 hη0 (ε := ε)
  by_cases hκ0 : κ = 0
  · subst hκ0; rw [Xc_empty, abs_zero]; positivity
  have hκp : κ ∈ PWp W := mem_PWp.mpr ⟨hκ0, hκ⟩
  set DD := ProdMoments.Delta d v γ ε η + Fluct.Delta2 d v ε η with hDD_def
  have hDD0 : 0 ≤ DD := by
    have := ProdMoments.Delta_nonneg (d := d) hv0 hγ0 hε0 hη0
    have := Delta2_nonneg (d := d) hv0 hε0 hη0
    positivity
  set rbar := Cw * DD * Ma + (v + γ) ^ 2 * eulErrC W Me with hrbar_def
  have hrbar0 : 0 ≤ rbar := by positivity
  have hr : ∀ s < t, ∀ l ∈ PWp W, |res (kraus B K) v γ s l| ≤ rbar := by
    intro s hs l hl
    have hst : (v + γ) * s ≤ T := by
      have : (s : ℝ) ≤ t := by exact_mod_cast hs.le
      nlinarith
    have hvs : v * s ≤ T := by
      have : (0 : ℝ) ≤ γ * s := by positivity
      nlinarith
    exact abs_res_le (hrec B K hd h hεη) hCw0 hd h hW hvγ1
      (eul_le_noiseless_exp hv0 hγ0 hW hvs le_rfl)
      ((hap B K hd h hεη hΔ s hst).trans (le_max_left _ _)) (PWp_subset W hl)
  have key := prod_gronwall_a_fin hv0 hγ0 (W := W) (Xc (kraus B K) v γ) (res (kraus B K) v γ) hrbar0
    (Xc_empty _ v γ) (fun s l _ => Xc_step _ v γ s l) hr
    (fun l hl => Xc_init hd0 _ v γ fun k hk => by
      have := (mem_PW.mp (PWp_subset W hl)).1 k hk; omega) κ hκp
  have hexp : Real.exp (W ^ 2 * (v + γ) * (PWp W).card * t) ≤ G := by
    apply Real.exp_le_exp.mpr
    have e : (W : ℝ) ^ 2 * (v + γ) * (PWp W).card * t = W ^ 2 * N * ((v + γ) * t) := by rw [hN_def]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have htr : (t : ℝ) * rbar ≤ T * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) := by
    have hDDle := Delta_le_errScale (d := d) hv0 hε0 hη0 hpos (ε := ε)
    have hvle := vg_le_errScale (d := d) hv0 hγ0 hε0 hη0 (ε := ε)
    have h1 : rbar ≤ (v + γ) * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) := by
      have a1 : Cw * DD * Ma ≤ Cw * Ma * (errScale d v γ ε η * (v + γ)) := by
        have : Cw * DD * Ma = Cw * Ma * DD := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hDDle (by positivity)
      have a2 : (v + γ) ^ 2 * eulErrC W Me ≤ (v + γ) * (eulErrC W Me * errScale d v γ ε η) := by
        have : (v + γ) ^ 2 * eulErrC W Me = (v + γ) * (eulErrC W Me * (v + γ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvle hE0) hpos.le
      calc rbar = Cw * DD * Ma + (v + γ) ^ 2 * eulErrC W Me := rfl
        _ ≤ Cw * Ma * (errScale d v γ ε η * (v + γ)) + (v + γ) * (eulErrC W Me * errScale d v γ ε η) :=
            add_le_add a1 a2
        _ = (v + γ) * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) := by ring
    have hX0 : 0 ≤ (Cw * Ma + eulErrC W Me) * errScale d v γ ε η := by positivity
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    calc (t : ℝ) * rbar ≤ t * ((v + γ) * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η)) :=
          mul_le_mul_of_nonneg_left h1 ht0
      _ = ((v + γ) * t) * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) := by ring
      _ ≤ T * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η) := mul_le_mul_of_nonneg_right ht hX0
  calc |Xc (kraus B K) v γ t κ| ≤ t * rbar * Real.exp (W ^ 2 * (v + γ) * (PWp W).card * t) := key
    _ ≤ (T * ((Cw * Ma + eulErrC W Me) * errScale d v γ ε η)) * G :=
        mul_le_mul htr hexp (Real.exp_pos _).le (by positivity)
    _ = T * G * (Cw * Ma + eulErrC W Me) * errScale d v γ ε η := by ring

end NoisyA.Prop11

end

#print axioms NoisyA.Prop11.errScale_le
#print axioms NoisyA.Prop11.integral_sq_sub_eq
#print axioms NoisyA.Prop11.prop11_b
#print axioms NoisyA.Prop11.prop11_a
