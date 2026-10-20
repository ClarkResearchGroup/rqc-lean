import ExactEntropy.NoisyA.OneStep
import ExactEntropy.NoisyA.Fluct
import ExactEntropy.NoisyA.Product
import ExactEntropy.NoisyA.ChainMarkov
import RqcLean.Analysis.Moments

/-!
# NoisyA/ProdMoments: Lemma 7 of `moment_theorem.tex` (product moments) and the chain recursion (eq:rec)

Module `ProdMoments` of the Theorem A plan (`writeups/noisy/thmA_formal_plan.md`, §4).

Notation: `X' = effStep (kraus B K) u X` (one step of the effect chain), `v = vRate (kraus B K)`,
`γ = gRate (kraus B K)`, `mtProd κ X = ∏_{k ∈ κ} m̃_k(X)`, `Lop v γ` the operator `𝓛` of (eq:Lop),
`Δ = ε³ + εη + η² + (v + γ)/d` (`Delta`, eq:Delta), `Δ₂ = ε⁴ + η² + (v + εη + η²)/d²` (`Fluct.Delta2`, eq:Delta2).

## Main results
* `prodMoments` (**Lemma 7**): for each `W` there is `C_W` such that for `d ≥ 2`, `NF B K ε η`, `ε + η ≤ 1/6`,
  `X ⪰ 0`, `tr X > 0` and every multiset `κ` of parts `≥ 2` with `|κ| = ∑ κ ≤ W` (`∅` included; this is
  `κ ∈ PW W`, cf. `mem_PW`, stated with explicit hypotheses):
  `|∫ mtProd κ X' du − mtProd κ X − (𝓛 π(X))_κ| ≤ C_W (Δ + Δ₂) m̃_{2W+1}(X)`,
  where `π(X) = fun λ => mtProd λ X` (so `π(X)_∅ = 1`, the inhomogeneity of `𝓛`).
  The smallness threshold is `c_W = 1/6` for every `W` (the threshold of Lemmas 5, 6).
* `chain_rec` (**eq:rec**): along the chain `X_t = chain (kraus B K) t 1 V`, with
  `Q_κ(t) = E mtProd κ (X_t)`: `|Q_κ(t+1) − Q_κ(t) − (𝓛 Q(t))_κ| ≤ C_W (Δ + Δ₂) E m̃_{2W+1}(X_t)`.

## Route (as in the tex, with the per-factor product expansion)
Write `m̃_k(X') = m̃_k(X) + D_k` and apply `prod_expand_le` with `M_k = (1 + C_p) m̃_k(X)` (`C_p` the pathwise
constant of Lemma 6, so `|D_k| ≤ C_p m̃_k(X)`):
* the linear part `∑ᵢ E[Dᵢ] ∏_{l≠i} m̃_{k_l}` is `(𝓛π)_κ + O(Δ |κ| π_κ)` by `oneStep` and `alg_id`;
* the remainder is `≤ r ∑ᵢ (E Dᵢ²/Mᵢ) ∏_{l≠i} M_l` (AM–GM is built into `prod_expand_le`, replacing
  Cauchy–Schwarz), and `E Dᵢ² ≤ C Δ₂ m̃_{2kᵢ}` by `fluct_sq`;
* indices: `m̃_{2kᵢ} ∏_{l≠i} m̃_{k_l} ≤ m̃_{kᵢ + |κ|} ≤ m̃_{2W+1}` by anchored log-convexity (`mtProd_le_mt`) and
  monotonicity, and `π_κ ≤ m̃_{1+∑(k−1)} ≤ m̃_{2W+1}`.
Constant: `C_W = W C_o + W² C_s (1 + C_p)^W` (sums of the per-index constants of Lemmas 5, 6 over `k ≤ W`).
-/

open Matrix MeasureTheory HaarTwirl Finset
open scoped ComplexOrder

noncomputable section

namespace NoisyA

namespace ProdMoments

open NoisyStatement (effStep chain effStep_posSemidef chain_posSemidef continuous_effStep_comp)
open ExactEntropyStatement (pathMeasure haar)

/-- the one-step error scale `Δ = ε³ + εη + η² + (v + γ)/d` (eq:Delta) -/
def Delta (d : ℕ) (v γ ε η : ℝ) : ℝ := ε ^ 3 + ε * η + η ^ 2 + (v + γ) / d

theorem Delta_nonneg {d : ℕ} {v γ ε η : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    0 ≤ Delta d v γ ε η := by
  unfold Delta; positivity

/-! ## Choosing per-index constants -/

/-- turn a family of existential constants `∀ k ≥ 2, ∃ C ≥ 0, P k C` into a function `k ↦ C k` -/
theorem choose_fn {P : ℕ → ℝ → Prop} (h : ∀ k, 2 ≤ k → ∃ C, 0 ≤ C ∧ P k C) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ k, 2 ≤ k → P k (C k) := by
  classical
  refine ⟨fun k => if hk : 2 ≤ k then Classical.choose (h k hk) else 0, fun k => ?_, fun k hk => ?_⟩
  · by_cases hk : 2 ≤ k
    · simp only [hk, ↓reduceDIte]; exact (Classical.choose_spec (h k hk)).1
    · simp only [hk, ↓reduceDIte, le_refl]
  · simp only [hk, ↓reduceDIte]; exact (Classical.choose_spec (h k hk)).2

theorem le_sum_range {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {W k : ℕ} (hk : k ≤ W) :
    C k ≤ ∑ j ∈ range (W + 1), C j :=
  single_le_sum (fun j _ => hC j) (mem_range.mpr (by omega))

/-! ## `dprod` helpers -/

section dprod

variable {α : Type*} [DecidableEq α]

theorem dprod_sub (a f g : α → ℝ) (s : Multiset α) :
    dprod a f s - dprod a g s = dprod a (fun k => f k - g k) s := by
  unfold dprod
  rw [← Multiset.sum_map_sub]
  exact congrArg _ (Multiset.map_congr rfl fun _ _ => by ring)

theorem abs_dprod_le {a f g : α → ℝ} {s : Multiset α} (ha : ∀ k ∈ s, 0 ≤ a k) (hfg : ∀ k ∈ s, |f k| ≤ g k) :
    |dprod a f s| ≤ dprod a g s := by
  unfold dprod
  refine (Multiset.abs_sum_le_sum_abs).trans ?_
  rw [Multiset.map_map]
  refine Multiset.sum_map_le_sum_map _ _ fun k hk => ?_
  have hP : 0 ≤ ((s.erase k).map a).prod := Multiset.prod_nonneg fun x hx => by
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hx; exact ha l (Multiset.mem_of_mem_erase hl)
  simp only [Function.comp, abs_mul, abs_of_nonneg hP]
  exact mul_le_mul_of_nonneg_right (hfg k hk) hP

theorem dprod_mono {a f g : α → ℝ} {s : Multiset α} (ha : ∀ k ∈ s, 0 ≤ a k) (hfg : ∀ k ∈ s, f k ≤ g k) :
    dprod a f s ≤ dprod a g s := by
  unfold dprod
  refine Multiset.sum_map_le_sum_map _ _ fun k hk => ?_
  have hP : 0 ≤ ((s.erase k).map a).prod := Multiset.prod_nonneg fun x hx => by
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hx; exact ha l (Multiset.mem_of_mem_erase hl)
  exact mul_le_mul_of_nonneg_right (hfg k hk) hP

/-- `∑ᵢ c a(kᵢ) ∏_{l≠i} a(k_l) = c r ∏ a` -/
theorem dprod_self (a : α → ℝ) (c : ℝ) (s : Multiset α) :
    dprod a (fun k => c * a k) s = c * Multiset.card s * (s.map a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [dprod_cons, ih, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    push_cast; ring

/-- a termwise bound: `dprod a f s ≤ r T` if every term `f(kᵢ) ∏_{l≠i} a(k_l) ≤ T` -/
theorem dprod_le_card_mul {a f : α → ℝ} {s : Multiset α} {T : ℝ}
    (h : ∀ k ∈ s, f k * ((s.erase k).map a).prod ≤ T) : dprod a f s ≤ Multiset.card s * T := by
  unfold dprod
  have := Multiset.sum_le_card_nsmul (s.map fun k => f k * ((s.erase k).map a).prod) T fun x hx => by
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx; exact h k hk
  rwa [Multiset.card_map, nsmul_eq_mul] at this

end dprod

/-! ## Integrals of finite sums -/

section integral

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α : Type*}

theorem integral_msum (s : Multiset α) (g : α → Ω → ℝ) (hg : ∀ k ∈ s, Integrable (g k) μ) :
    Integrable (fun u => (s.map fun k => g k u).sum) μ ∧
      ∫ u, (s.map fun k => g k u).sum ∂μ = (s.map fun k => ∫ u, g k u ∂μ).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    obtain ⟨hi, he⟩ := ih fun k hk => hg k (Multiset.mem_cons_of_mem hk)
    have hj := hg j (Multiset.mem_cons_self j s)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨hj.add hi, by rw [integral_add hj hi, he]⟩

theorem integral_dprod [DecidableEq α] (a : α → ℝ) (s : Multiset α) (g : α → Ω → ℝ)
    (hg : ∀ k ∈ s, Integrable (g k) μ) :
    Integrable (fun u => dprod a (fun k => g k u) s) μ ∧
      ∫ u, dprod a (fun k => g k u) s ∂μ = dprod a (fun k => ∫ u, g k u ∂μ) s := by
  unfold dprod
  obtain ⟨hi, he⟩ := integral_msum s (fun k u => g k u * ((s.erase k).map a).prod)
    fun k hk => (hg k hk).mul_const _
  refine ⟨hi, he.trans ?_⟩
  exact congrArg _ (Multiset.map_congr rfl fun k _ => integral_mul_const _ _)

end integral

/-! ## Matrix-level helpers -/

section Mat

variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem mt_one_eq {X : Mat d} (hT : 0 < X.trace.re) : mt 1 X = 1 := by
  simp [mt, hT.ne']

/-- `k ↦ m̃_k(X)` is nondecreasing on `k ≥ 1` (for `X ⪰ 0`, `tr X > 0`) -/
theorem mt_mono {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    mt i X ≤ mt j X := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hT
    · exact h
  rw [mt_eq_logConvex hX hT hi, mt_eq_logConvex hX hT (hi.trans hij)]
  exact Rqc.LogConvex.mt_monotone hd (eigNorm_nonneg hX) (eigNorm_sum hX hT) hij

/-- `π_κ(X) ≤ m̃_N(X)` whenever `1 + ∑ (kᵢ − 1) ≤ N` (anchored log-convexity plus monotonicity) -/
theorem mtProd_le_mt_of_le {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) (κ : Multiset ℕ)
    (hκ : ∀ k ∈ κ, 1 ≤ k) {N : ℕ} (hN : 1 + (κ.map (· - 1)).sum ≤ N) : mtProd κ X ≤ mt N X :=
  (mtProd_le_mt hX hT κ hκ).trans (mt_mono hX hT (by omega) hN)

theorem sum_map_pred_le (κ : Multiset ℕ) : (κ.map (· - 1)).sum ≤ κ.sum := by
  have := Multiset.sum_map_le_sum_map (s := κ) (fun k => k - 1) (fun k => k) fun k _ => Nat.sub_le k 1
  simpa using this

/-- `|m̃_k(X)| ≤ d^{k+1}` for every `k` (including `k = 0`, where `m̃_0 = d`) -/
theorem abs_mt_le_any {X : Mat d} (hX : X.PosSemidef) (k : ℕ) : |mt k X| ≤ (d : ℝ) ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [mt]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [mt]
  · exact (abs_mt_le hX hk).trans (pow_le_pow_right₀ hd1 (by omega))

theorem abs_mtProd_le_any {X : Mat d} (hX : X.PosSemidef) (κ : Multiset ℕ) :
    |mtProd κ X| ≤ (d : ℝ) ^ (κ.map (· + 1)).sum := by
  induction κ using Multiset.induction_on with
  | empty => simp [mtProd]
  | cons a κ ih =>
    have e : mtProd (a ::ₘ κ) X = mt a X * mtProd κ X := by simp [mtProd]
    rw [e, Multiset.map_cons, Multiset.sum_cons, pow_add, abs_mul]
    exact mul_le_mul (abs_mt_le_any hX a) ih (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg d) _)

theorem measurable_effStep_u (K : ι → Mat d) (X : Mat d) : Measurable fun u : UG d => effStep K u X :=
  (continuous_effStep_comp K continuous_id continuous_const).measurable

theorem integrable_of_bdd {f : UG d → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ u, |f u| ≤ C) :
    Integrable f (haarU (d := d)) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact h u)

theorem integrable_mt_step (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) (k : ℕ) :
    Integrable (fun u => mt k (effStep K u X)) (haarU (d := d)) :=
  integrable_of_bdd ((measurable_mt k).comp (measurable_effStep_u K X))
    fun u => abs_mt_le_any (effStep_posSemidef K u hX) k

theorem integrable_mtProd_step (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) (κ : Multiset ℕ) :
    Integrable (fun u => mtProd κ (effStep K u X)) (haarU (d := d)) :=
  integrable_of_bdd ((measurable_mtProd κ).comp (measurable_effStep_u K X))
    fun u => abs_mtProd_le_any (effStep_posSemidef K u hX) κ

theorem prod_map_const_mul (A : ℝ) (a : ℕ → ℝ) (s : Multiset ℕ) :
    (s.map fun k => A * a k).prod = A ^ Multiset.card s * (s.map a).prod := by
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]

end Mat

/-! ## Lemma 7 -/

universe u

/-- **Lemma 7 (product moments).** For each `W` there is `C_W ≥ 0` such that for every `d ≥ 2`, every NF family
`(B, K)` with `ε + η ≤ 1/6`, every `X ⪰ 0` with `tr X > 0` and every multiset `κ` of parts `≥ 2` with
`|κ| ≤ W` (i.e. `κ ∈ PW W`; `κ = ∅` allowed):
`|E_u π_κ(X') − π_κ(X) − (𝓛 π(X))_κ| ≤ C_W (Δ + Δ₂) m̃_{2W+1}(X)`,
`X' = effStep (kraus B K) u X`, `π(X) = (λ ↦ mtProd λ X)`, `𝓛 = Lop v γ`, `v = vRate`, `γ = gRate`. -/
theorem prodMoments (W : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ} (X : Mat d),
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 → X.PosSemidef → 0 < X.trace.re →
      ∀ κ : Multiset ℕ, (∀ k ∈ κ, 2 ≤ k) → κ.sum ≤ W →
      |∫ u, mtProd κ (effStep (kraus B K) u X) ∂haarU - mtProd κ X
          - Lop (vRate (kraus B K)) (gRate (kraus B K)) (fun l => mtProd l X) κ|
        ≤ C * (Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η + Fluct.Delta2 d (vRate (kraus B K)) ε η)
          * mt (2 * W + 1) X := by
  classical
  obtain ⟨Co, hCo0, hCo⟩ := choose_fn fun k hk => OneStep.oneStep.{u} k hk
  obtain ⟨Cp, hCp0, hCp⟩ := choose_fn fun k (hk : 2 ≤ k) => Fluct.fluct_pathwise.{u} k (by omega)
  obtain ⟨Cs, hCs0, hCs⟩ := choose_fn fun k (hk : 2 ≤ k) => Fluct.fluct_sq.{u} k (by omega)
  have hCo' : 0 ≤ ∑ j ∈ range (W + 1), Co j := sum_nonneg fun j _ => hCo0 j
  have hCp' : 0 ≤ ∑ j ∈ range (W + 1), Cp j := sum_nonneg fun j _ => hCp0 j
  have hCs' : 0 ≤ ∑ j ∈ range (W + 1), Cs j := sum_nonneg fun j _ => hCs0 j
  set Co' := ∑ j ∈ range (W + 1), Co j with hCo'_def
  set Cp' := ∑ j ∈ range (W + 1), Cp j with hCp'_def
  set Cs' := ∑ j ∈ range (W + 1), Cs j with hCs'_def
  set A : ℝ := 1 + Cp' with hA_def
  have hA1 : 1 ≤ A := by linarith
  refine ⟨W * Co' + W ^ 2 * Cs' * A ^ W, by positivity, ?_⟩
  intro d ι _ B K ε η X hd h hεη hX hT κ hκ2 hκW
  have hd0 : 0 < d := by omega
  have hv : 0 ≤ vRate (kraus B K) := Rates.vRate_nonneg _ hd
  have hγ : 0 ≤ gRate (kraus B K) := Rates.gRate_nonneg h hd
  have hε : 0 ≤ ε := Rates.eps_nonneg h hd0
  have hη : 0 ≤ η := Rates.eta_nonneg h hd0
  have hΔ := Delta_nonneg (d := d) hv hγ hε hη
  have hΔ₂ := Fluct.Delta2_nonneg (d := d) hv hε hη
  set v := vRate (kraus B K) with hv_def
  set γ := gRate (kraus B K) with hγ_def
  set Δ := Delta d v γ ε η with hΔ_def
  set Δ₂ := Fluct.Delta2 d v ε η with hΔ₂_def
  have hεη0 : 0 ≤ ε + η := by linarith
  have hεη1 : ε + η ≤ 1 := by linarith
  have hκ1 : ∀ k ∈ κ, 1 ≤ k := fun k hk => by have := hκ2 k hk; omega
  have hκW' : ∀ k ∈ κ, k ≤ W := fun k hk => (Multiset.le_sum_of_mem hk).trans hκW
  have hcardN : Multiset.card κ ≤ W := by have := two_mul_card_le_sum hκ2; omega
  have hcard : (Multiset.card κ : ℝ) ≤ W := by exact_mod_cast hcardN
  have hcard0 : (0 : ℝ) ≤ Multiset.card κ := Nat.cast_nonneg _
  have ha1 : ∀ k ∈ κ, 1 ≤ mt k X := fun k hk => one_le_mt hX hT (hκ1 k hk)
  set m : ℝ := mt (2 * W + 1) X with hm_def
  have hm1 : 1 ≤ m := one_le_mt hX hT (by omega)
  -- the pathwise bound `|D_k| ≤ C_p m̃_k`
  have hpath : ∀ k ∈ κ, ∀ u : UG d, |mt k (effStep (kraus B K) u X) - mt k X| ≤ Cp' * mt k X := by
    intro k hk u
    have h1 := hCp k (hκ2 k hk) B K h hd hεη X hX hT u
    have hle : Cp k ≤ Cp' := le_sum_range hCp0 (hκW' k hk)
    have hmk : 0 ≤ mt k X := by linarith [ha1 k hk]
    calc _ ≤ Cp k * (ε + η) * mt k X := h1
      _ ≤ Cp' * 1 * mt k X := by gcongr
      _ = Cp' * mt k X := by ring
  -- the decomposition
  set D : UG d → ℝ := fun u => dprod (fun k => mt k X)
    (fun k => mt k (effStep (kraus B K) u X) - mt k X) κ with hD_def
  set R : UG d → ℝ := fun u => mtProd κ (effStep (kraus B K) u X) - mtProd κ X - D u with hR_def
  have hbi : ∀ k ∈ κ, Integrable (fun u => mt k (effStep (kraus B K) u X) - mt k X) haarU :=
    fun k _ => (integrable_mt_step _ hX k).sub (integrable_const _)
  obtain ⟨hDi, hDe⟩ := integral_dprod (μ := haarU) (fun k => mt k X) κ
    (fun k u => mt k (effStep (kraus B K) u X) - mt k X) hbi
  have hFi := integrable_mtProd_step (kraus B K) hX κ
  have hRi : Integrable R haarU := (hFi.sub (integrable_const _)).sub hDi
  have hsplit : ∫ u, mtProd κ (effStep (kraus B K) u X) ∂haarU - mtProd κ X - Lop v γ (fun l => mtProd l X) κ
      = ∫ u, R u ∂haarU + (∫ u, D u ∂haarU - Lop v γ (fun l => mtProd l X) κ) := by
    have e1 : ∫ u, R u ∂haarU = ∫ u, mtProd κ (effStep (kraus B K) u X) ∂haarU - mtProd κ X
        - ∫ u, D u ∂haarU := by
      have hF1 : Integrable (fun u => mtProd κ (effStep (kraus B K) u X) - mtProd κ X) haarU :=
        hFi.sub (integrable_const _)
      simp only [hR_def]
      rw [integral_sub hF1 hDi, integral_sub hFi (integrable_const _), integral_const]
      simp only [probReal_univ, one_smul]
      rfl
    rw [e1]; ring
  rw [hsplit]
  -- linear part
  have hlin : |∫ u, D u ∂haarU - Lop v γ (fun l => mtProd l X) κ|
      ≤ Co' * Δ * Multiset.card κ * mtProd κ X := by
    have hm1' : (fun k => mt k X) 1 = 1 := mt_one_eq hT
    have hL : Lop v γ (fun l => mtProd l X) κ
        = dprod (fun k => mt k X) (fun k => v * hA (fun k => mt k X) k + γ * hB (fun k => mt k X) k) κ :=
      alg_id v γ hm1' hκ2
    rw [hL, hDe, dprod_sub]
    refine (abs_dprod_le (fun k hk => by linarith [ha1 k hk]) (g := fun k => Co' * Δ * mt k X)
      fun k hk => ?_).trans ?_
    · have h1 := hCo k (hκ2 k hk) B K X hd h hεη hX hT
      have e : ∫ u, mt k (effStep (kraus B K) u X) ∂haar = ∫ u, mt k (effStep (kraus B K) u X) ∂haarU := rfl
      rw [e] at h1
      have e2 : ∫ u, (mt k (effStep (kraus B K) u X) - mt k X) ∂haarU
          = ∫ u, mt k (effStep (kraus B K) u X) ∂haarU - mt k X := by
        rw [integral_sub (integrable_mt_step _ hX k) (integrable_const _), integral_const]; simp
      rw [e2]
      have hle : Co k ≤ Co' := le_sum_range hCo0 (hκW' k hk)
      have hmk : 0 ≤ mt k X := by linarith [ha1 k hk]
      calc _ = |∫ u, mt k (effStep (kraus B K) u X) ∂haarU - mt k X - v * hA (fun k => mt k X) k
            - γ * hB (fun k => mt k X) k| := by ring_nf
        _ ≤ Co k * (ε ^ 3 + ε * η + η ^ 2 + (v + γ) / d) * mt k X := h1
        _ ≤ Co' * Δ * mt k X := by rw [hΔ_def, Delta]; gcongr
    · rw [dprod_self]; rfl
  -- quadratic remainder: `prod_expand_le` with `M_k = (1 + C_p) m̃_k`
  set M : ℕ → ℝ := fun k => A * mt k X with hM_def
  have hMa : ∀ k ∈ κ, 1 ≤ M k := fun k hk => one_le_mul_of_one_le_of_one_le hA1 (ha1 k hk)
  have hM0 : ∀ k ∈ κ, 0 < M k := fun k hk => by linarith [hMa k hk]
  have hMb : ∀ u : UG d, ∀ k ∈ κ, |mt k X| + |mt k (effStep (kraus B K) u X) - mt k X| ≤ M k := by
    intro u k hk
    rw [abs_of_nonneg (by linarith [ha1 k hk] : 0 ≤ mt k X)]
    have := hpath k hk u
    simp only [hM_def, hA_def]; linarith
  have hRpt : ∀ u, |R u| ≤ Multiset.card κ
      * dprod M (fun k => (mt k (effStep (kraus B K) u X) - mt k X) ^ 2 / M k) κ := by
    intro u
    have := prod_expand_le κ (fun k => mt k X) (fun k => mt k (effStep (kraus B K) u X) - mt k X) M
      (hMb u) hM0
    have e : (κ.map fun k => mt k X + (mt k (effStep (kraus B K) u X) - mt k X)).prod
        = mtProd κ (effStep (kraus B K) u X) := by
      unfold mtProd; congr 1; exact Multiset.map_congr rfl fun k _ => by ring
    rw [e] at this
    exact this
  have hb2i : ∀ k ∈ κ, Integrable (fun u => (mt k (effStep (kraus B K) u X) - mt k X) ^ 2 / M k) haarU := by
    intro k hk
    refine integrable_of_bdd ((((measurable_mt k).comp (measurable_effStep_u _ X)).sub_const _).pow_const 2
      |>.div_const _) (C := (Cp' * mt k X) ^ 2 / M k) fun u => ?_
    rw [abs_div, abs_of_pos (hM0 k hk), abs_of_nonneg (sq_nonneg _)]
    have h2 : (mt k (effStep (kraus B K) u X) - mt k X) ^ 2 ≤ (Cp' * mt k X) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpath k hk u) 2
    have hMk := (hM0 k hk).le
    gcongr ?_ / _
  obtain ⟨hQi, hQe⟩ := integral_dprod (μ := haarU) M κ
    (fun k u => (mt k (effStep (kraus B K) u X) - mt k X) ^ 2 / M k) hb2i
  have hquad : |∫ u, R u ∂haarU| ≤ Multiset.card κ
      * dprod M (fun k => ∫ u, (mt k (effStep (kraus B K) u X) - mt k X) ^ 2 / M k ∂haarU) κ := by
    calc |∫ u, R u ∂haarU| ≤ ∫ u, |R u| ∂haarU := abs_integral_le_integral_abs
      _ ≤ ∫ u, (Multiset.card κ : ℝ)
            * dprod M (fun k => (mt k (effStep (kraus B K) u X) - mt k X) ^ 2 / M k) κ ∂haarU :=
          integral_mono hRi.abs (hQi.const_mul _) hRpt
      _ = _ := by rw [integral_const_mul, hQe]
  have hterm : ∀ k ∈ κ, (∫ u, (mt k (effStep (kraus B K) u X) - mt k X) ^ 2 / M k ∂haarU)
      * ((κ.erase k).map M).prod ≤ Cs' * Δ₂ * A ^ W * m := by
    intro k hk
    have hk2 := hκ2 k hk
    rw [integral_div]
    have h1 := hCs k hk2 B K h hd hεη X hX hT
    have hle : Cs k ≤ Cs' := le_sum_range hCs0 (hκW' k hk)
    have hm2k : 0 ≤ mt (2 * k) X := mt_nonneg hX _
    have hE : ∫ u, (mt k (effStep (kraus B K) u X) - mt k X) ^ 2 ∂haarU ≤ Cs' * Δ₂ * mt (2 * k) X :=
      h1.trans (by gcongr)
    have hEnn : 0 ≤ ∫ u, (mt k (effStep (kraus B K) u X) - mt k X) ^ 2 ∂haarU :=
      integral_nonneg fun u => sq_nonneg _
    have hP : ((κ.erase k).map M).prod
        = A ^ Multiset.card (κ.erase k) * ((κ.erase k).map fun l => mt l X).prod := prod_map_const_mul A _ _
    have hP0 : 0 ≤ ((κ.erase k).map fun l => mt l X).prod := Multiset.prod_nonneg fun x hx => by
      obtain ⟨l, _, rfl⟩ := Multiset.mem_map.mp hx; exact mt_nonneg hX l
    have hcardE : Multiset.card (κ.erase k) ≤ W :=
      (Multiset.card_le_card (Multiset.erase_le k κ)).trans hcardN
    have hAc : A ^ Multiset.card (κ.erase k) ≤ A ^ W := pow_le_pow_right₀ hA1 hcardE
    have hidx : mt (2 * k) X * ((κ.erase k).map fun l => mt l X).prod ≤ m := by
      have e : mt (2 * k) X * ((κ.erase k).map fun l => mt l X).prod = mtProd ((2 * k) ::ₘ κ.erase k) X := by
        simp [mtProd]
      rw [e]
      refine mtProd_le_mt_of_le hX hT _ (fun x hx => ?_) ?_
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · omega
        · exact hκ1 x (Multiset.mem_of_mem_erase hx)
      · rw [Multiset.map_cons, Multiset.sum_cons]
        have h1 := sum_map_pred_le (κ.erase k)
        have h2 := Multiset.sum_erase hk
        have h3 := hκW' k hk
        omega
    have hA0 : 0 ≤ A := by linarith
    calc (∫ u, (mt k (effStep (kraus B K) u X) - mt k X) ^ 2 ∂haarU) / M k * ((κ.erase k).map M).prod
        ≤ (Cs' * Δ₂ * mt (2 * k) X) * (A ^ W * ((κ.erase k).map fun l => mt l X).prod) := by
          rw [hP]
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · exact (div_le_self hEnn (hMa k hk)).trans hE
          · exact mul_le_mul_of_nonneg_right hAc hP0
      _ = Cs' * Δ₂ * A ^ W * (mt (2 * k) X * ((κ.erase k).map fun l => mt l X).prod) := by ring
      _ ≤ Cs' * Δ₂ * A ^ W * m := by gcongr
  have hQ := dprod_le_card_mul hterm
  -- assembly
  have hπ : mtProd κ X ≤ m :=
    mtProd_le_mt_of_le hX hT κ hκ1 (by have := sum_map_pred_le κ; omega)
  have hπ0 : 0 ≤ mtProd κ X := mtProd_nonneg hX κ
  have hm0 : 0 ≤ m := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hT0 : 0 ≤ Cs' * Δ₂ * A ^ W * m := by positivity
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  calc |∫ u, R u ∂haarU + (∫ u, D u ∂haarU - Lop v γ (fun l => mtProd l X) κ)|
      ≤ |∫ u, R u ∂haarU| + |∫ u, D u ∂haarU - Lop v γ (fun l => mtProd l X) κ| := abs_add_le _ _
    _ ≤ Multiset.card κ * (Multiset.card κ * (Cs' * Δ₂ * A ^ W * m))
          + Co' * Δ * Multiset.card κ * mtProd κ X :=
        add_le_add (hquad.trans (mul_le_mul_of_nonneg_left hQ hcard0)) hlin
    _ ≤ W * (W * (Cs' * Δ₂ * A ^ W * m)) + Co' * Δ * W * m := by
        apply add_le_add
        · exact mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard hT0) (by positivity) hW0
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hcard (by positivity)) hπ hπ0 (by positivity)
    _ ≤ (W * Co' + W ^ 2 * Cs' * A ^ W) * (Δ + Δ₂) * m := by
        have hx : 0 ≤ W * Co' * Δ₂ * m + W ^ 2 * Cs' * A ^ W * Δ * m := by positivity
        have e : (W * Co' + W ^ 2 * Cs' * A ^ W) * (Δ + Δ₂) * m = W * (W * (Cs' * Δ₂ * A ^ W * m))
            + Co' * Δ * W * m + (W * Co' * Δ₂ * m + W ^ 2 * Cs' * A ^ W * Δ * m) := by ring
        linarith

/-! ## Along the chain: the linear recursion (eq:rec) -/

section chain

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- `Q_κ(t) = E π_κ(X_t)`, `X_t = chain K t 1 V` (the effect chain started at `1`) -/
def Q (K : ι → Mat d) (t : ℕ) (κ : Multiset ℕ) : ℝ := ∫ V, mtProd κ (chain K t 1 V) ∂(pathMeasure t)

theorem integrable_mtProd_chain_any (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) (κ : Multiset ℕ) (t : ℕ) :
    Integrable (fun V => mtProd κ (chain K t X V)) (pathMeasure t) :=
  integrable_chain_of_bdd K (measurable_mtProd κ) (fun _ hY => abs_mtProd_le_any hY κ) hX t

/-- `E (𝓛 π(X_t))_κ = (𝓛 Q(t))_κ` (`𝓛` is a finite linear combination) -/
theorem integral_Lop_chain (K : ι → Mat d) (v γ : ℝ) (κ : Multiset ℕ) (t : ℕ) :
    Integrable (fun V => Lop v γ (fun l => mtProd l (chain K t 1 V)) κ) (pathMeasure t) ∧
      ∫ V, Lop v γ (fun l => mtProd l (chain K t 1 V)) κ ∂(pathMeasure t) = Lop v γ (Q K t) κ := by
  unfold Lop
  obtain ⟨hi, he⟩ := integral_msum (μ := pathMeasure t) (terms v γ κ)
    (fun p V => p.1 * mtProd p.2 (chain K t 1 V))
    fun p _ => (integrable_mtProd_chain_any K PosSemidef.one p.2 t).const_mul _
  exact ⟨hi, he.trans (congrArg _ (Multiset.map_congr rfl fun p _ => integral_const_mul _ _))⟩

end chain

/-- **The chain recursion (eq:rec).** With `Q_κ(t) = E π_κ(X_t)` along the effect chain `X_t = chain (kraus B K) t 1 V`:
`Q_κ(t+1) = Q_κ(t) + (𝓛 Q(t))_κ + e_κ(t)`, `|e_κ(t)| ≤ C_W (Δ + Δ₂) E m̃_{2W+1}(X_t)`, for every multiset `κ` of
parts `≥ 2` with `|κ| ≤ W`, `d ≥ 2`, NF with `ε + η ≤ 1/6` (same constant as `prodMoments W`). -/
theorem chain_rec (W : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 →
      ∀ κ : Multiset ℕ, (∀ k ∈ κ, 2 ≤ k) → κ.sum ≤ W → ∀ t : ℕ,
      |Q (kraus B K) (t + 1) κ - Q (kraus B K) t κ
          - Lop (vRate (kraus B K)) (gRate (kraus B K)) (Q (kraus B K) t) κ|
        ≤ C * (Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η + Fluct.Delta2 d (vRate (kraus B K)) ε η)
          * ∫ V, mt (2 * W + 1) (chain (kraus B K) t 1 V) ∂(pathMeasure t) := by
  obtain ⟨C, hC, hmain⟩ := prodMoments.{u} W
  refine ⟨C, hC, ?_⟩
  intro d ι _ B K ε η hd h hεη κ hκ2 hκW t
  have hκ1 : ∀ k ∈ κ, 1 ≤ k := fun k hk => by have := hκ2 k hk; omega
  set v := vRate (kraus B K) with hv_def
  set γ := gRate (kraus B K) with hγ_def
  set c := C * (Delta d v γ ε η + Fluct.Delta2 d v ε η) with hc_def
  have htower : Q (kraus B K) (t + 1) κ
      = ∫ V, Pstep (kraus B K) (mtProd κ) (chain (kraus B K) t 1 V) ∂(pathMeasure t) :=
    tower_mtProd (kraus B K) PosSemidef.one κ hκ1 t
  obtain ⟨hLi, hLe⟩ := integral_Lop_chain (kraus B K) v γ κ t
  have hPi := integrable_Pstep_mtProd_chain (kraus B K) PosSemidef.one κ hκ1 t
  have hFi := integrable_mtProd_chain_any (kraus B K) PosSemidef.one κ t
  have hPF : Integrable (fun V => Pstep (kraus B K) (mtProd κ) (chain (kraus B K) t 1 V)
      - mtProd κ (chain (kraus B K) t 1 V)) (pathMeasure t) := hPi.sub hFi
  have hfi : Integrable (fun V => Pstep (kraus B K) (mtProd κ) (chain (kraus B K) t 1 V)
      - mtProd κ (chain (kraus B K) t 1 V) - Lop v γ (fun l => mtProd l (chain (kraus B K) t 1 V)) κ)
      (pathMeasure t) := hPF.sub hLi
  have he : Q (kraus B K) (t + 1) κ - Q (kraus B K) t κ - Lop v γ (Q (kraus B K) t) κ
      = ∫ V, (Pstep (kraus B K) (mtProd κ) (chain (kraus B K) t 1 V) - mtProd κ (chain (kraus B K) t 1 V)
          - Lop v γ (fun l => mtProd l (chain (kraus B K) t 1 V)) κ) ∂(pathMeasure t) := by
    rw [htower, ← hLe, integral_sub hPF hLi, integral_sub hPi hFi]; rfl
  rw [he]
  have hmi := integrable_mt_chain (kraus B K) PosSemidef.one (by omega : 1 ≤ 2 * W + 1) t
  calc _ ≤ ∫ V, |Pstep (kraus B K) (mtProd κ) (chain (kraus B K) t 1 V) - mtProd κ (chain (kraus B K) t 1 V)
          - Lop v γ (fun l => mtProd l (chain (kraus B K) t 1 V)) κ| ∂(pathMeasure t) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ V, c * mt (2 * W + 1) (chain (kraus B K) t 1 V) ∂(pathMeasure t) := by
        refine integral_mono_ae hfi.abs (hmi.const_mul c) ?_
        filter_upwards [chain_trace_pos_ae_NF h hd t] with V hV
        exact hmain B K _ hd h hεη (chain_posSemidef _ t 1 V PosSemidef.one) hV κ hκ2 hκW
    _ = c * ∫ V, mt (2 * W + 1) (chain (kraus B K) t 1 V) ∂(pathMeasure t) := integral_const_mul _ _

end ProdMoments

end NoisyA

#print axioms NoisyA.ProdMoments.prodMoments
#print axioms NoisyA.ProdMoments.chain_rec
