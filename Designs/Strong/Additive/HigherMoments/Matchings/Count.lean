import Designs.Strong.Additive.HigherMoments.Matchings.Relabel
import Designs.Strong.Additive.HigherMoments.Matchings.PairWeight
import Designs.KCopies.Step7CloseRecursion.OneGate
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.BlockSums

/-!
# The count of the Bell defects over independent random matching layers

Sector `(r + 1, r' + 1)`. The initial states `ρ ω` carry weights `p ω` (the histories of a seed), and `s` independent
uniform matching layers with independent Haar gates follow. `matchH p ρ s A` is the average of `h_S` over all layers
and over uniform sets `S` of size `|A|`; `matchDF p ρ s A` is the same average of `D(·‖F_S ·)`.

The layers are read backwards from the set `A`. A crossing gate discounts by `λ = stepLam q (1/8) < 1`, and a layer
crosses a proper nonempty set with probability at least `1/2`, so one layer discounts by `γ = (1 + λ)/2` on average. A
source at a crossing gate is bounded by `D(τ‖F_U τ)`, `τ` the state before the layer and `U` the set entering the gate
closed under the matching; after averaging over relabellings of the sites, `U` is uniform and independent of `τ`.

## Main results

* **`match_count`**: under a cap on the Bell weights on at most `L` sites,
  `matchH s A ≤ q^(−|A|) (b_L + γ^s b + C k² Σ_{j<s} γ^j matchDF (s − 1 − j) A)` for `2 ≤ |A| < L ≤ n`, with
  `b = sdB q k r r'` (linear in `k`), `b_L = b (L + 1)/q^L` and `C = matchCountC q γ`.
* `match_count_paired`: the same bound, times `lem7C`, for the paired block `D(E_S ·‖F_S ·)`.
* `match_count_conv`: the bound in the shape of the hypothesis `hZ` of `sweep_close`.
* `matching_seed_cap`, `matchAvg_eq_seed_family`: the cap and the states for a random matching seed.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' k : ℕ} {γ : ℝ} {α : Type} [Fintype α] [DecidableEq α]
variable {Ω : Type*} [Fintype Ω]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-! ## Constants -/

/-- The discount of one random matching layer. -/
def matchDecay (q : ℕ) : ℝ := (1 + stepLam q (1 / 8)) / 2

theorem matchDecay_pos (hq : 2 ≤ q) : 0 < matchDecay q := by
  unfold matchDecay
  linarith [stepLam_eighth_pos hq]

theorem matchDecay_le (hq : 2 ≤ q) : matchDecay q ≤ 19 / 20 := by
  unfold matchDecay
  linarith [stepLam_eighth_le hq]

/-- The part of the coefficient of one crossing gate that depends on `q` only. -/
def crossC (q : ℕ) : ℝ :=
  (1 + sdR) * (6 + 8 * Real.log q) + 128 * Real.log q * 36 * (1 + 1 / (1 / 65)) * (2 + 1 / 65)

/-- The source coefficient, without the factor `k²`. It depends on `q` and the path-gap bound only. -/
def matchCountC (q : ℕ) (γ : ℝ) : ℝ := 160 * crossC q * locC q γ

theorem crossC_nonneg (hq : 2 ≤ q) : 0 ≤ crossC q := by
  unfold crossC
  have := log_nonneg_of_two_le hq
  have := one_le_sdR
  have h1 : 0 ≤ (1 + sdR) * (6 + 8 * Real.log q) := by
    apply mul_nonneg <;> linarith
  have h2 : 0 ≤ 128 * Real.log q * 36 * (1 + 1 / (1 / 65 : ℝ)) * (2 + 1 / 65) := by positivity
  linarith

theorem matchCountC_nonneg (hq : 2 ≤ q) (γ : ℝ) : 0 ≤ matchCountC q γ := by
  unfold matchCountC
  have := crossC_nonneg hq
  have := locC_nonneg (by omega : 1 ≤ q) γ
  positivity

theorem stepKappa_le_crossC (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (a : ℕ) :
    stepKappa q r r' sdR (1 / 65) (stepBeta (sdB0 q k) 36) a ≤ crossC q * k * (((a : ℝ) + 1) / (q : ℝ) ^ a) := by
  have hlog := log_nonneg_of_two_le hq
  have hR := one_le_sdR
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hK : bellK0 r r' ≤ k := by
    unfold bellK0
    exact_mod_cast hrk
  have hK0 := bellK0_pos r r'
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : 6 + 2 * stepLog q r r' a ≤ (6 + 8 * Real.log q) * k * ((a : ℝ) + 1) := by
    rw [stepLog_eq]
    have h2 : bellK0 r r' * (((a : ℝ) + 1) * Real.log q) ≤ k * (((a : ℝ) + 1) * Real.log q) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    have h3 : (1 : ℝ) ≤ k * ((a : ℝ) + 1) := by nlinarith
    nlinarith only [h2, h3]
  have h4 : stepBeta (sdB0 q k) 36 a ≤ 128 * Real.log q * 36 * k * ((a : ℝ) + 1) := by
    unfold stepBeta sdB0
    have h5 : (a : ℝ) + 36 ≤ 36 * ((a : ℝ) + 1) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 128 * (k : ℝ) * Real.log q by positivity)
    linarith
  have h7 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + sdR by linarith)
  have h8 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ (1 + 1 / (1 / 65)) * (2 + 1 / 65) by positivity)
  unfold crossC
  nlinarith only [h7, h8]

theorem add_one_pow_three_le (hq : 2 ≤ q) (a : ℕ) : ((a : ℝ) + 1) ^ 3 ≤ 8 * (q : ℝ) ^ a := by
  have h2 : ∀ m : ℕ, (m + 1) ^ 3 ≤ 8 * 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rcases Nat.lt_or_ge m 3 with h | h
      · interval_cases m <;> norm_num
      · have h1 : (m + 2) ^ 3 ≤ 2 * (m + 1) ^ 3 := by
          have h3 : 3 * m ≤ m * m := Nat.mul_le_mul_right m h
          have h4 : 3 * (m * m) ≤ m * m * m := by
            have := Nat.mul_le_mul_right (m * m) h
            nlinarith
          nlinarith
        calc (m + 1 + 1) ^ 3 = (m + 2) ^ 3 := by ring
          _ ≤ 2 * (m + 1) ^ 3 := h1
          _ ≤ 2 * (8 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
          _ = 8 * 2 ^ (m + 1) := by ring
  have h3 : ((a : ℝ) + 1) ^ 3 ≤ 8 * (2 : ℝ) ^ a := by exact_mod_cast h2 a
  exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) a) (by norm_num))

/-- The source of one crossing gate: the coefficient at the entering size times the cost of the closed set, which has at
most `2 (a + 1)` sites, is bounded uniformly in `a`. -/
theorem stepKappa_mul_cost_le (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) {a u : ℕ} (hu : 1 ≤ u)
    (hua : u ≤ 2 * (a + 1)) :
    stepKappa q r r' sdR (1 / 65) (stepBeta (sdB0 q k) 36) a * (locC q γ * k * u * (((u : ℝ) - 1) / 2)) ≤
      matchCountC q γ / 10 * (k : ℝ) ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have hc := crossC_nonneg hq
  have hl := locC_nonneg hq1 γ
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hu2 : (u : ℝ) ≤ 2 * ((a : ℝ) + 1) := by exact_mod_cast hua
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hQ : (0 : ℝ) < (q : ℝ) ^ a := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  have h1 : (u : ℝ) * (((u : ℝ) - 1) / 2) ≤ 2 * ((a : ℝ) + 1) ^ 2 := by
    nlinarith [mul_le_mul hu2 hu2 (by linarith) (by positivity)]
  have h2 : locC q γ * k * u * (((u : ℝ) - 1) / 2) ≤ locC q γ * k * (2 * ((a : ℝ) + 1) ^ 2) := by
    rw [mul_assoc (locC q γ * k)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 0 ≤ locC q γ * k * u * (((u : ℝ) - 1) / 2) := by
    have : (0 : ℝ) ≤ ((u : ℝ) - 1) / 2 := by linarith
    positivity
  refine (mul_le_mul (stepKappa_le_crossC hq hrk a) h2 h3 (by positivity)).trans ?_
  have h4 : ((a : ℝ) + 1) / (q : ℝ) ^ a * ((a : ℝ) + 1) ^ 2 ≤ 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hQ, ← pow_succ']
    exact add_one_pow_three_le hq a
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * crossC q * locC q γ * (k : ℝ) ^ 2 by positivity)
  unfold matchCountC
  linarith

/-- The step inequality of one gate with the coefficient that decays in the size of the set. -/
theorem bellHq_gateStep_card (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (e : Edge n) {ρ : LatM} (hρ : ρ.PosDef)
    {A : Finset (Fin n)} (hA : 1 ≤ A.card) :
    (¬SetChain.Cross e.1.1 e.1.2 A →
      bellHq α sdR (stepBeta (sdB0 q k) 36) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
        bellHq α sdR (stepBeta (sdB0 q k) 36) A ρ) ∧
    (SetChain.Cross e.1.1 e.1.2 A →
      bellHq α sdR (stepBeta (sdB0 q k) 36) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
        stepLam q (1 / 8) / 2 *
          (bellHq α sdR (stepBeta (sdB0 q k) 36) (SetChain.pull e.1.1 e.1.2 e.1.1 A) ρ +
            bellHq α sdR (stepBeta (sdB0 q k) 36) (SetChain.pull e.1.1 e.1.2 e.1.2 A) ρ) +
        stepKappa q r r' sdR (1 / 65) (stepBeta (sdB0 q k) 36) A.card *
          Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert e.1.1 (insert e.1.2 A)) ρ)) := by
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hmR : (2 : ℝ) ^ (96 + 1) ≤ 1 + sdR := by unfold sdR; norm_num
  have hδ : 12 / ((96 : ℕ) : ℝ) ≤ 1 / 8 := by norm_num
  have ht : (0 : ℝ) < 1 / 65 := by norm_num
  have hK : bellK0 r r' ≤ k := by
    unfold bellK0
    exact_mod_cast hrk
  have hlog := log_nonneg_of_two_le hq
  have hB0 : 16 * bellK0 r r' * Real.log q ≤ 1 / 8 * sdB0 q k := by
    unfold sdB0
    nlinarith
  have hB := sdB0_nonneg hq k
  have hβ : 0 ≤ stepBeta (sdB0 q k) 36 A.card := stepBeta_nonneg hB (by norm_num) A.card
  obtain ⟨hM, hP⟩ := stepBeta_cond (r := r) (r' := r') (δ := 1 / 8) (t := 1 / 65) (N := 36) hq (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hB0 hA
  have hQ : (0 : ℝ) ≤ (q : ℝ) ^ A.card := by positivity
  have key : ∀ a b : Fin n, a ∈ A → b ∉ A →
      bellHG α sdR (stepBeta (sdB0 q k) 36 A.card) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
        crossB α sdR (1 / 8) (1 / 65) (stepBeta (sdB0 q k) 36) A ρ (a, b) →
      bellHq α sdR (stepBeta (sdB0 q k) 36) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
        stepLam q (1 / 8) / 2 * (bellHq α sdR (stepBeta (sdB0 q k) 36) (A.erase a) ρ +
          bellHq α sdR (stepBeta (sdB0 q k) 36) (insert b A) ρ) +
        stepKappa q r r' sdR (1 / 65) (stepBeta (sdB0 q k) 36) A.card *
          Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert b A) ρ) := by
    intro a b ha hb h
    have h1 := mul_le_mul_of_nonneg_left h hQ
    rw [crossB_scale hq1 (p := (a, b)) ha hb] at h1
    unfold bellHq at h1 ⊢
    linarith
  constructor
  · intro hx
    have hx' : e.1.1 ∈ A ↔ e.1.2 ∈ A := not_not.1 hx
    have hnc : (e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∉ A) := by tauto
    rw [bellHq_eq, bellHq_eq]
    refine mul_le_mul_of_nonneg_left ?_ hQ
    have h1 := bellH_gateCE_le hq hR e hnc hρ
    have h2 := mul_le_mul_of_nonneg_left (bellG_gateCE_le hq e hnc hρ) hβ
    linarith
  · intro hx
    unfold SetChain.Cross at hx
    by_cases h1 : e.1.1 ∈ A
    · have h2 : e.1.2 ∉ A := fun h => hx ⟨fun _ => h, fun _ => h1⟩
      have hc := bellHG_gateCE_cross_estimate (α := α) hq hR e h1 h2 hρ (m := 96) (by norm_num) hmR ht hβ hδ
        (βM := stepBeta (sdB0 q k) 36 (A.card - 1)) (βP := stepBeta (sdB0 q k) 36 (A.card + 1))
        (by rw [crossLam_insert h2]; exact hM) (by rw [crossLam_insert h2]; exact hP)
      rw [crossLam_insert h2] at hc
      have h3 := key e.1.1 e.1.2 h1 h2 hc
      have e1 : insert e.1.1 (insert e.1.2 A) = insert e.1.2 A :=
        Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)
      simp only [SetChain.pull_fst h1, SetChain.pull_snd h2, e1]
      linarith
    · have h2 : e.1.2 ∈ A := by tauto
      have hc := bellHG_gateCE_cross_estimate' (α := α) hq hR e h2 h1 hρ (m := 96) (by norm_num) hmR ht hβ hδ
        (βM := stepBeta (sdB0 q k) 36 (A.card - 1)) (βP := stepBeta (sdB0 q k) 36 (A.card + 1))
        (by rw [crossLam_insert h1]; exact hM) (by rw [crossLam_insert h1]; exact hP)
      rw [crossLam_insert h1] at hc
      have h3 := key e.1.2 e.1.1 h2 h1 hc
      have e1 : insert e.1.1 (insert e.1.2 A) = insert e.1.1 A := by rw [Finset.insert_eq_of_mem h2]
      simp only [SetChain.pull_comm e.1.1 e.1.2, SetChain.pull_fst h2, SetChain.pull_snd h1, e1]
      linarith

/-! ## The average over histories -/

/-- The average of `F` of the state after `s` random matching layers, over the initial states `ρ ω` with weights `p ω`
and over the layers. -/
def histAvg (p : Ω → ℝ) (ρ : Ω → LatM) (s : ℕ) (F : LatM → ℝ) : ℝ :=
  ∑ ω, p ω * matchAvg n s fun l => F (chanList (r + 1) (r' + 1) α l (ρ ω))

theorem histAvg_mono {p : Ω → ℝ} {ρ : Ω → LatM} (hp : ∀ ω, 0 ≤ p ω) (hρ : ∀ ω, (ρ ω).PosDef) (htr :
    ∀ ω, (ρ ω).trace.re = 1) (s : ℕ)
    {F G : LatM → ℝ} (h : ∀ τ : LatM, τ.PosDef → τ.trace.re = 1 → F τ ≤ G τ) : histAvg p ρ s F ≤ histAvg p ρ s G :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (matchAvg_mono fun _ => h _ (posDef_chanList _ _ α _ (hρ ω)) (by rw [trace_chanList]; exact htr ω)) (hp ω)

theorem histAvg_add {p : Ω → ℝ} {ρ : Ω → LatM} (s : ℕ) (F G : LatM → ℝ) :
    histAvg p ρ s (fun τ => F τ + G τ) = histAvg p ρ s F + histAvg p ρ s G := by
  unfold histAvg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by rw [matchAvg_add, mul_add]

theorem histAvg_const_mul {p : Ω → ℝ} {ρ : Ω → LatM} (s : ℕ) (c : ℝ) (F : LatM → ℝ) :
    histAvg p ρ s (fun τ => c * F τ) = c * histAvg p ρ s F := by
  unfold histAvg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [matchAvg_const_mul]; ring

theorem histAvg_const {p : Ω → ℝ} {ρ : Ω → LatM} (hp1 : ∑ ω, p ω = 1) (s : ℕ) (c : ℝ) :
    histAvg p ρ s (fun _ => c) = c := by
  unfold histAvg
  simp only [matchAvg_const]
  rw [← Finset.sum_mul, hp1, one_mul]

theorem histAvg_relabAvg {p : Ω → ℝ} {ρ : Ω → LatM} (s : ℕ) (F : Equiv.Perm (Fin n) → LatM → ℝ) :
    histAvg p ρ s (fun τ => relabAvg n fun π => F π τ) = relabAvg n fun π => histAvg p ρ s (F π) := by
  unfold histAvg relabAvg
  simp only [matchAvg_const_mul, matchAvg_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun ω _ => by ring

theorem matchAvg_single (F : List (Edge n) → ℝ) : matchAvg n 1 F = relabAvg n fun σ => F (matchLayer σ) := by
  have hc : Fintype.card (Fin 1 → Equiv.Perm (Fin n)) = Fintype.card (Equiv.Perm (Fin n)) :=
    Fintype.card_congr (Equiv.funUnique (Fin 1) _)
  unfold matchAvg relabAvg
  rw [hc, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun σ => ?_
  have h : matchSched σ = matchLayer (σ 0) := by simp [matchSched, List.ofFn_succ]
  rw [h]
  rfl

/-- One more layer, fired last. -/
theorem histAvg_succ {p : Ω → ℝ} {ρ : Ω → LatM} (s : ℕ) (F : LatM → ℝ) :
    histAvg p ρ (s + 1) F = relabAvg n fun σ => histAvg p ρ s fun τ => F (chanList (r + 1) (r' + 1) α
        (matchLayer σ) τ) := by
  rw [← histAvg_relabAvg]
  unfold histAvg
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [matchAvg_append]
  congr 1
  refine matchAvg_congr fun l => ?_
  rw [matchAvg_single]
  simp only [chanList_append]

/-! ## The two averaged quantities -/

/-- The average of `h_S` over the histories of `s` layers and uniform sets `S` of size `|A|`. -/
def matchH (p : Ω → ℝ) (ρ : Ω → LatM) (s : ℕ) (A : Finset (Fin n)) : ℝ :=
  symAvg A fun S => histAvg p ρ s fun τ => bellH α sdR S τ

/-- The average of `D(·‖F_S ·)` over the histories of `s` layers and uniform sets `S` of size `|A|`. -/
def matchDF (p : Ω → ℝ) (ρ : Ω → LatM) (s : ℕ) (A : Finset (Fin n)) : ℝ :=
  histAvg p ρ s fun τ => symAvg A fun S => Rqc.Drel τ (latIndepCE (r + 1) (r' + 1) α S τ)

theorem matchDF_nonneg {p : Ω → ℝ} {ρ : Ω → LatM} (hp : ∀ ω, 0 ≤ p ω) (hρ : ∀ ω, (ρ ω).PosDef) (s : ℕ) (A :
    Finset (Fin n)) :
    0 ≤ matchDF p ρ s A :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (matchAvg_nonneg fun _ => relabAvg_nonneg fun _ =>
    Drel_latIndepCE_nonneg _ (posDef_chanList _ _ _ _ (hρ ω)))

/-! ## The terminal bound -/

/-- A cap on the average Bell weight bounds the average of `H_S`, because `H_S` is below an affine function of the
weight. -/
theorem histAvg_bellHq_le {p : Ω → ℝ} {ρ : Ω → LatM} (hq : 2 ≤ q) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hρ :
    ∀ ω, (ρ ω).PosDef)
    (htr : ∀ ω, (ρ ω).trace.re = 1) (s : ℕ) (l : List (Edge n)) (S : Finset (Fin n))
    (hcap : histAvg p ρ s (fun τ => (bellK α S * chanList (r + 1) (r' + 1) α l τ).trace.re) ≤ 3 * bellU q S) :
    histAvg p ρ s (fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) S (chanList (r + 1) (r' + 1) α l τ)) ≤
      (seedC1 q r r' sdR (sdB0 q k) * S.card + seedC2 (sdB0 q k) 36) / (q : ℝ) ^ S.card := by
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hlog := log_nonneg_of_two_le hq
  have hK0 := bellK0_pos r r'
  have hu := bellU_pos hq1 S
  have hQ : (0 : ℝ) < (q : ℝ) ^ S.card := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  set β := stepBeta (sdB0 q k) 36 S.card with hβdef
  have hβ : 0 ≤ β := stepBeta_nonneg (sdB0_nonneg hq k) (by norm_num) S.card
  set c1 : ℝ := (2 * bellK0 r r' + 2) * S.card * Real.log q with hc1
  set c2 : ℝ := 2 * bellK0 r r' * S.card * Real.log q with hc2
  set a : ℝ := (q : ℝ) ^ S.card * (c1 + 2 * β) with ha
  set b : ℝ := (q : ℝ) ^ S.card * (2 * bellU q S + sdR * bellU q S * c2 + 2 * β * bellU q S) with hb
  have ha0 : 0 ≤ a := by
    have : 0 ≤ c1 := by positivity
    positivity
  have hlin : ∀ τ : LatM, τ.PosDef → τ.trace.re = 1 →
      bellHq α sdR (stepBeta (sdB0 q k) 36) S (chanList (r + 1) (r' + 1) α l τ) ≤
        a * (bellK α S * chanList (r + 1) (r' + 1) α l τ).trace.re + b := by
    intro τ hτ hτ1
    have hpd := posDef_chanList (r + 1) (r' + 1) α l hτ
    have htr' : (chanList (r + 1) (r' + 1) α l τ).trace.re = 1 := by rw [trace_chanList]; exact hτ1
    have hH := bellH_le_boundary hq1 hR S hpd htr'
    have hG := whell_le_boundary hq1 S hpd htr'
    have hlogc : Real.log (((q : ℝ) ^ S.card) ^ (2 * ((r + 1) + (r' + 1)))) = c2 := by
      rw [hc2, Real.log_pow, Real.log_pow]
      unfold bellK0
      push_cast
      ring
    have hlogcu : Real.log (((q : ℝ) ^ S.card) ^ (2 * ((r + 1) + (r' + 1))) / bellU q S) = c1 := by
      rw [Real.log_div (pow_pos hQ _).ne' hu.ne', hlogc, hc1, hc2]
      unfold bellU
      rw [Real.log_inv, Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [hlogcu, hlogc] at hH
    have hG' := mul_le_mul_of_nonneg_left hG hβ
    rw [bellHq_eq, ← hβdef]
    refine (mul_le_mul_of_nonneg_left (add_le_add hH hG') hQ.le).trans (le_of_eq ?_)
    rw [ha, hb]
    ring
  refine (histAvg_mono hp hρ htr s hlin).trans ?_
  rw [histAvg_add, histAvg_const_mul, histAvg_const hp1]
  refine (add_le_add (mul_le_mul_of_nonneg_left hcap ha0) le_rfl).trans (le_of_eq ?_)
  have hQu : (q : ℝ) ^ S.card * bellU q S = 1 / (q : ℝ) ^ S.card := by
    unfold bellU
    field_simp
  have e : a * (3 * bellU q S) + b =
      ((q : ℝ) ^ S.card * bellU q S) * (3 * c1 + 8 * β + 2 + sdR * c2) := by
    rw [ha, hb]
    ring
  rw [e, hQu, one_div_mul_eq_div]
  congr 1
  rw [hc1, hc2, hβdef]
  unfold seedC1 seedC2 stepBeta
  ring

/-! ## One layer -/

/-- The average of `H_B` over relabellings, after `s` layers and the first `i` gates of the layer of `π σ`, the set `B`
relabelled by the same `π`. -/
def matchG (k : ℕ) (p : Ω → ℝ) (ρ : Ω → LatM) (s : ℕ) (σ : Equiv.Perm (Fin n)) (i : ℕ) (B : Finset (Fin n)) : ℝ :=
  relabAvg n fun π => histAvg p ρ s fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) (B.image π)
    (chanList (r + 1) (r' + 1) α ((matchLayer (π * σ)).take i) τ)

theorem chanList_take_succ (π σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n / 2) (τ : LatM) :
    chanList (r + 1) (r' + 1) α ((matchLayer (π * σ)).take (i + 1)) τ =
      gateCE (r + 1) (r' + 1) α (posEdge π (matchGate σ ⟨i, hi⟩))
        (chanList (r + 1) (r' + 1) α ((matchLayer (π * σ)).take i) τ) := by
  have h : (matchLayer (π * σ)).take (i + 1) =
      (matchLayer (π * σ)).take i ++ [posEdge π (matchGate σ ⟨i, hi⟩)] := by
    rw [matchLayer_eq_ofFn, List.take_succ_eq_append_getElem (by simpa using hi), List.getElem_ofFn]
    rfl
  rw [h, chanList_append]
  rfl

theorem cross_posEdge (π : Equiv.Perm (Fin n)) (e : Edge n) (B : Finset (Fin n)) :
    SetChain.Cross (posEdge π e).1.1 (posEdge π e).1.2 (B.image π) ↔ SetChain.Cross e.1.1 e.1.2 B := by
  unfold SetChain.Cross
  show ¬(π e.1.1 ∈ B.image π ↔ π e.1.2 ∈ B.image π) ↔ _
  rw [π.injective.mem_finset_image, π.injective.mem_finset_image]

theorem pull_image (π : Equiv.Perm (Fin n)) (x y z : Fin n) (B : Finset (Fin n)) :
    SetChain.pull (π x) (π y) (π z) (B.image π) = (SetChain.pull x y z B).image π := by
  ext v
  obtain ⟨u, rfl⟩ := π.surjective v
  rw [π.injective.mem_finset_image, SetChain.mem_pull, SetChain.mem_pull]
  simp only [π.injective.eq_iff, ← apply_ite π, π.injective.mem_finset_image]

/-- The entering set of a crossing gate, closed under the matching of its layer: at most `2 (|B| + 1)` sites, at least
two, contains both ends of the gate and every gate of the layer is inside or outside it. -/
theorem exists_closed_set (σ : Equiv.Perm (Fin n)) (e : Edge n) (B : Finset (Fin n))
    (hx : SetChain.Cross e.1.1 e.1.2 B) :
    ∃ U : Finset (Fin n), insert e.1.1 (insert e.1.2 B) ⊆ U ∧ 2 ≤ U.card ∧ U.card ≤ 2 * (B.card + 1) ∧
      ∀ j : Fin (n / 2), (matchGate σ j).1.1 ∈ U ↔ (matchGate σ j).1.2 ∈ U := by
  set Bp := insert e.1.1 (insert e.1.2 B) with hBp
  set U := Bp ∪ Bp.image (partner σ) with hU
  have hBpU : Bp ⊆ U := subset_union_left
  have hclosed : ∀ x ∈ U, partner σ x ∈ U := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      rw [partner_partner]
      exact mem_union_left _ hy
  have hBpc : Bp.card ≤ B.card + 1 := by
    unfold SetChain.Cross at hx
    by_cases h1 : e.1.1 ∈ B
    · rw [hBp, insert_eq_of_mem (mem_insert_of_mem h1)]
      exact card_insert_le _ _
    · have h2 : e.1.2 ∈ B := by tauto
      rw [hBp, insert_eq_of_mem h2]
      exact card_insert_le _ _
  refine ⟨U, hBpU, ?_, ?_, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine le_trans ?_ (card_le_card (show ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ U from ?_))
    · rw [card_pair e.2]
    · refine subset_trans ?_ hBpU
      intro x hx
      rw [hBp]
      rcases mem_insert.1 hx with h | h
      · exact h ▸ mem_insert_self _ _
      · rw [mem_singleton.1 h]
        exact mem_insert_of_mem (mem_insert_self _ _)
  · have h1 := card_union_le Bp (Bp.image (partner σ))
    have h2 := card_image_le (s := Bp) (f := partner σ)
    rw [← hU] at h1
    omega
  · rw [← partner_matchGate]
    exact hclosed _ h
  · have := hclosed _ h
    rwa [← partner_matchGate, partner_partner] at this

theorem stepKappa_nonneg' (hq : 2 ≤ q) (k a : ℕ) :
    0 ≤ stepKappa q r r' sdR (1 / 65) (stepBeta (sdB0 q k) 36) a := by
  have hlog := log_nonneg_of_two_le hq
  have hK := bellK0_pos r r'
  have hR := one_le_sdR
  unfold stepKappa
  refine div_nonneg (add_nonneg (mul_nonneg (by linarith) ?_) ?_) (by positivity)
  · have : 0 ≤ stepLog q r r' a := by
      rw [stepLog_eq]
      positivity
    linarith
  · have := stepBeta_nonneg (sdB0_nonneg hq k) (by norm_num : (0 : ℝ) ≤ 36) a
    positivity

/-- **A crossing gate inside a layer.** The source is at most `C k²/10` times the entropy distance of a uniform pair
in the state before the layer. -/
theorem matchG_cross (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk : (r + 1) + (r' + 1) ≤ k)
    {p : Ω → ℝ} {ρ : Ω → LatM} (hp : ∀ ω, 0 ≤ p ω) (hρ : ∀ ω, (ρ ω).PosDef) (htr : ∀ ω, (ρ ω).trace.re = 1)
    {E : Finset (Fin n)} (hE : E.card = 2) (s : ℕ) (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n / 2)
    {B : Finset (Fin n)} (h0 : 1 ≤ B.card)
    (hx : SetChain.Cross (matchGate σ ⟨i, hi⟩).1.1 (matchGate σ ⟨i, hi⟩).1.2 B) :
    matchG k p ρ s σ (i + 1) B ≤
      stepLam q (1 / 8) / 2 *
        (matchG k p ρ s σ i (SetChain.pull (matchGate σ ⟨i, hi⟩).1.1 (matchGate σ ⟨i, hi⟩).1.2
            (matchGate σ ⟨i, hi⟩).1.1 B) +
          matchG k p ρ s σ i (SetChain.pull (matchGate σ ⟨i, hi⟩).1.1 (matchGate σ ⟨i, hi⟩).1.2
            (matchGate σ ⟨i, hi⟩).1.2 B)) +
      matchCountC q γ / 10 * (k : ℝ) ^ 2 * matchDF p ρ s E := by
  have hq1 : 1 ≤ q := by omega
  set e : Edge n := matchGate σ ⟨i, hi⟩ with he
  obtain ⟨U, hBpU, hU2, hUc, hUgate⟩ := exists_closed_set σ e B hx
  set κ := stepKappa q r r' sdR (1 / 65) (stepBeta (sdB0 q k) 36) B.card with hκ
  have hκ0 : 0 ≤ κ := stepKappa_nonneg' hq k _
  set D : ℝ := relabAvg n fun π => histAvg p ρ s fun τ =>
    Rqc.Drel τ (latIndepCE (r + 1) (r' + 1) α (U.image π) τ) with hD
  have hpt : ∀ (π : Equiv.Perm (Fin n)) (τ : LatM), τ.PosDef → τ.trace.re = 1 →
      bellHq α sdR (stepBeta (sdB0 q k) 36) (B.image π)
          (chanList (r + 1) (r' + 1) α ((matchLayer (π * σ)).take (i + 1)) τ) ≤
        stepLam q (1 / 8) / 2 *
            (bellHq α sdR (stepBeta (sdB0 q k) 36) ((SetChain.pull e.1.1 e.1.2 e.1.1 B).image π)
                (chanList (r + 1) (r' + 1) α ((matchLayer (π * σ)).take i) τ) +
              bellHq α sdR (stepBeta (sdB0 q k) 36) ((SetChain.pull e.1.1 e.1.2 e.1.2 B).image π)
                (chanList (r + 1) (r' + 1) α ((matchLayer (π * σ)).take i) τ)) +
          κ * Rqc.Drel τ (latIndepCE (r + 1) (r' + 1) α (U.image π) τ) := by
    intro π τ hτ hτ1
    have hpd := posDef_chanList (r + 1) (r' + 1) α ((matchLayer (π * σ)).take i) hτ
    have hξ1 : (chanList (r + 1) (r' + 1) α ((matchLayer (π * σ)).take i) τ).trace.re = 1 := by
      rw [trace_chanList]; exact hτ1
    have hcard : (B.image π).card = B.card := card_image_of_injective _ π.injective
    have h := (bellHq_gateStep_card hq hrk (posEdge π e) hpd (A := B.image π) (by rw [hcard]; exact h0)).2
      ((cross_posEdge π e B).2 hx)
    have e1 : (posEdge π e).1.1 = π e.1.1 := rfl
    have e2 : (posEdge π e).1.2 = π e.1.2 := rfl
    have e3 : insert (π e.1.1) (insert (π e.1.2) (B.image π)) = (insert e.1.1 (insert e.1.2 B)).image π := by
      rw [image_insert, image_insert]
    rw [e1, e2, pull_image, pull_image, e3, hcard, ← hκ] at h
    rw [chanList_take_succ π σ hi, ← he]
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hκ0))
    refine (Drel_latIndepCE_mono (r + 1) (r' + 1) α hq1 (image_subset_image hBpU) hpd hξ1).trans ?_
    refine Drel_latIndepCE_chanList_le (U := U.image π) _ (fun f hf => ?_) hτ
    have hf' := List.mem_of_mem_take hf
    rw [matchLayer_eq_ofFn, List.mem_ofFn] at hf'
    obtain ⟨j, rfl⟩ := hf'
    show π (matchGate σ j).1.1 ∈ U.image π ↔ π (matchGate σ j).1.2 ∈ U.image π
    rw [π.injective.mem_finset_image, π.injective.mem_finset_image]
    exact hUgate j
  have havg : matchG k p ρ s σ (i + 1) B ≤
      stepLam q (1 / 8) / 2 * (matchG k p ρ s σ i (SetChain.pull e.1.1 e.1.2 e.1.1 B) +
        matchG k p ρ s σ i (SetChain.pull e.1.1 e.1.2 e.1.2 B)) + κ * D := by
    refine (relabAvg_mono fun π => histAvg_mono hp hρ htr s (hpt π)).trans (le_of_eq ?_)
    simp only [histAvg_add, histAvg_const_mul, relabAvg_add, relabAvg_const_mul]
    rfl
  have hDb : D ≤ locC q γ * k * U.card * (((U.card : ℝ) - 1) / 2) * matchDF p ρ s E := by
    have h1 : D = histAvg p ρ s fun τ => symAvg U fun V => Rqc.Drel τ (latIndepCE (r + 1) (r' + 1) α V τ) :=
      (histAvg_relabAvg s _).symm
    rw [h1]
    unfold matchDF
    rw [← histAvg_const_mul]
    exact histAvg_mono hp hρ htr s fun τ hτ _ => symAvg_Drel_latIndepCE_le hq1 hγ hgap (by omega) (by omega) hrk
      hτ hU2 hE
  have hsrc : κ * D ≤ matchCountC q γ / 10 * (k : ℝ) ^ 2 * matchDF p ρ s E := by
    refine (mul_le_mul_of_nonneg_left hDb hκ0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (stepKappa_mul_cost_le (γ := γ) hq hrk (by omega : 1 ≤ U.card) hUc)
      (matchDF_nonneg hp hρ s E)
  linarith

/-- The number of crossing gates among the first `i` gates of the layer of `σ`. -/
def crossUpTo (σ : Equiv.Perm (Fin n)) (i : ℕ) (B : Finset (Fin n)) : ℕ :=
  (univ.filter fun j : Fin (n / 2) =>
    j.val < i ∧ SetChain.Cross (matchGate σ j).1.1 (matchGate σ j).1.2 B).card

theorem crossUpTo_succ (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n / 2) (B : Finset (Fin n)) :
    crossUpTo σ (i + 1) B = crossUpTo σ i B +
      if SetChain.Cross (matchGate σ ⟨i, hi⟩).1.1 (matchGate σ ⟨i, hi⟩).1.2 B then 1 else 0 := by
  set P : Fin (n / 2) → Prop := fun j => SetChain.Cross (matchGate σ j).1.1 (matchGate σ j).1.2 B with hP
  show (univ.filter fun j : Fin (n / 2) => j.val < i + 1 ∧ P j).card =
    (univ.filter fun j : Fin (n / 2) => j.val < i ∧ P j).card + if P ⟨i, hi⟩ then 1 else 0
  have h : (univ.filter fun j : Fin (n / 2) => j.val < i + 1 ∧ P j) =
      (univ.filter fun j : Fin (n / 2) => j.val < i ∧ P j) ∪ (if P ⟨i, hi⟩ then {⟨i, hi⟩} else ∅) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases hji : j = ⟨i, hi⟩
    · subst hji
      split_ifs with h <;> simp [h]
    · have hne : j.val ≠ i := fun h => hji (Fin.ext h)
      have hlt : j.val < i + 1 ↔ j.val < i := by omega
      rw [hlt]
      split_ifs <;> simp [hji]
  rw [h, card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · rw [disjoint_singleton_right, mem_filter]
      exact fun h => lt_irrefl i h.2.1
    · exact disjoint_empty_right _

/-- A gate does not change which of the other gates of its layer cross the set. -/
theorem crossUpTo_pull (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n / 2) (z : Fin n) (B : Finset (Fin n)) :
    crossUpTo σ i (SetChain.pull (matchGate σ ⟨i, hi⟩).1.1 (matchGate σ ⟨i, hi⟩).1.2 z B) = crossUpTo σ i B := by
  unfold crossUpTo
  congr 1
  refine filter_congr fun j _ => and_congr_right fun hj => ?_
  have hne : (⟨i, hi⟩ : Fin (n / 2)) ≠ j := fun h => by
    have := congrArg Fin.val h
    simp only at this
    omega
  have hd := not_touches_matchGate σ hne
  unfold Touches at hd
  push Not at hd
  have hm : ∀ v, v ≠ (matchGate σ ⟨i, hi⟩).1.1 → v ≠ (matchGate σ ⟨i, hi⟩).1.2 →
      (v ∈ SetChain.pull (matchGate σ ⟨i, hi⟩).1.1 (matchGate σ ⟨i, hi⟩).1.2 z B ↔ v ∈ B) := by
    intro v h1 h2
    rw [SetChain.mem_pull, ite_eq_right (not_or.2 ⟨h1, h2⟩)]
  unfold SetChain.Cross
  rw [hm _ (by tauto) (by tauto), hm _ (by tauto) (by tauto)]

/-- **One layer.** If `H_B` is at most `b_L + N` on the active sets before the layer of `σ`, then after it `H_A` is at
most `b_L + λ^{#crossing gates} N` plus the sources. -/
theorem match_layer (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk : (r + 1) + (r' + 1) ≤ k)
    {p : Ω → ℝ} {ρ : Ω → LatM} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hρ : ∀ ω, (ρ ω).PosDef)
    (htr : ∀ ω, (ρ ω).trace.re = 1) {L : ℕ}
    (hcap : ∀ s (l : List (Edge n)) (S : Finset (Fin n)), S.card ≤ L →
      histAvg p ρ s (fun τ => (bellK α S * chanList (r + 1) (r' + 1) α l τ).trace.re) ≤ 3 * bellU q S)
    {E : Finset (Fin n)} (hE : E.card = 2) (s : ℕ) {N S : ℝ} (hN : 0 ≤ N) (hS : 0 ≤ S)
    (hfix : stepLam q (1 / 8) * S + matchCountC q γ / 10 * (k : ℝ) ^ 2 * matchDF p ρ s E ≤ S)
    (ih : ∀ B : Finset (Fin n), 1 ≤ B.card → B.card < L →
      relabAvg n (fun π => histAvg p ρ s fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) (B.image π) τ) ≤
        sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L + N)
    (σ : Equiv.Perm (Fin n)) {A : Finset (Fin n)} (hA : A.card ≤ L) :
    matchG k p ρ s σ (n / 2) A ≤
      sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L + stepLam q (1 / 8) ^ crossCount σ A * N + S := by
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hB0 := sdB0_nonneg hq k
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hc1 := seedC1_nonneg (r := r) (r' := r') hq1 hR hB0
  have hc2 := seedC2_nonneg hB0 (by norm_num : (0 : ℝ) ≤ 36)
  have hb : 0 ≤ sdB q k r r' := sdB_nonneg hq k r r'
  set bL : ℝ := sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L with hbL
  have hbL0 : 0 ≤ bL := div_nonneg (mul_nonneg hb (by positivity)) (by positivity)
  have hstep : ∀ i ≤ n / 2, ∀ B : Finset (Fin n), B.card ≤ L →
      matchG k p ρ s σ i B ≤ bL + stepLam q (1 / 8) ^ crossUpTo σ i B * N + S := by
    intro i
    induction i with
    | zero =>
      intro _ B hB
      have hc0 : crossUpTo σ 0 B = 0 := by simp [crossUpTo]
      rw [hc0, pow_zero, one_mul]
      have hG0 : matchG k p ρ s σ 0 B = relabAvg n fun π => histAvg p ρ s fun τ =>
          bellHq α sdR (stepBeta (sdB0 q k) 36) (B.image π) τ := by
        simp only [matchG, List.take_zero, chanList_nil]
      rcases Nat.eq_zero_or_pos B.card with h0 | h0
      · rw [card_eq_zero.1 h0]
        have h2 : matchG k p ρ s σ 0 ∅ ≤ 0 := by
          refine (relabAvg_mono (G := fun _ => 0) fun π => ?_).trans_eq (relabAvg_const 0)
          refine (histAvg_mono hp hρ htr s (G := fun _ => 0) fun τ hτ _ => ?_).trans_eq (histAvg_const hp1 s 0)
          rw [image_empty]
          exact (bellHq_empty hq1 hR _ (posDef_chanList _ _ α _ hτ)).le
        linarith
      rcases hB.eq_or_lt with hBL | hBL
      · have h2 : matchG k p ρ s σ 0 B ≤ bL := by
          refine (relabAvg_mono (G := fun _ => bL) fun π => ?_).trans_eq (relabAvg_const bL)
          have hcard : (B.image π).card = L := by rw [card_image_of_injective _ π.injective, hBL]
          have h := histAvg_bellHq_le (k := k) hq hp hp1 hρ htr s ((matchLayer (π * σ)).take 0) (B.image π)
            (hcap s _ _ hcard.le)
          rw [hcard] at h
          exact h.trans (boundary_le_succ hc1 hc2 hq L)
        linarith
      · rw [hG0]
        linarith [ih B h0 hBL]
    | succ i ihi =>
      intro hi B hB
      have him : i < n / 2 := by omega
      have hpow : 0 ≤ stepLam q (1 / 8) ^ crossUpTo σ (i + 1) B * N := mul_nonneg (pow_nonneg hlam0.le _) hN
      rcases Nat.eq_zero_or_pos B.card with h0 | h0
      · rw [card_eq_zero.1 h0] at hpow ⊢
        have h2 : matchG k p ρ s σ (i + 1) ∅ ≤ 0 := by
          refine (relabAvg_mono (G := fun _ => 0) fun π => ?_).trans_eq (relabAvg_const 0)
          refine (histAvg_mono hp hρ htr s (G := fun _ => 0) fun τ hτ _ => ?_).trans_eq (histAvg_const hp1 s 0)
          rw [image_empty]
          exact (bellHq_empty hq1 hR _ (posDef_chanList _ _ α _ hτ)).le
        linarith
      rcases hB.eq_or_lt with hBL | hBL
      · have h2 : matchG k p ρ s σ (i + 1) B ≤ bL := by
          refine (relabAvg_mono (G := fun _ => bL) fun π => ?_).trans_eq (relabAvg_const bL)
          have hcard : (B.image π).card = L := by rw [card_image_of_injective _ π.injective, hBL]
          have h := histAvg_bellHq_le (k := k) hq hp hp1 hρ htr s ((matchLayer (π * σ)).take (i + 1)) (B.image π)
            (hcap s _ _ hcard.le)
          rw [hcard] at h
          exact h.trans (boundary_le_succ hc1 hc2 hq L)
        linarith
      by_cases hx : SetChain.Cross (matchGate σ ⟨i, him⟩).1.1 (matchGate σ ⟨i, him⟩).1.2 B
      swap
      · have h2 : matchG k p ρ s σ (i + 1) B ≤ matchG k p ρ s σ i B := by
          refine relabAvg_mono fun π => histAvg_mono hp hρ htr s fun τ hτ _ => ?_
          rw [chanList_take_succ π σ him]
          exact (bellHq_gateStep_card hq hrk _ (posDef_chanList _ _ α _ hτ)
            (by rw [card_image_of_injective _ π.injective]; exact h0)).1
            (fun h => hx ((cross_posEdge π _ B).1 h))
        rw [crossUpTo_succ σ him, ite_eq_right hx, add_zero]
        exact h2.trans (ihi him.le B hB)
      · have hcross := matchG_cross hq hγ hgap hrk hp hρ htr hE s σ him h0 hx
        have hG₁ := ihi him.le _ ((SetChain.card_pull_le
          (c := (matchGate σ ⟨i, him⟩).1.1) hx).trans hBL)
        have hG₂ := ihi him.le _ ((SetChain.card_pull_le
          (c := (matchGate σ ⟨i, him⟩).1.2) hx).trans hBL)
        rw [crossUpTo_pull] at hG₁ hG₂
        rw [crossUpTo_succ σ him, ite_eq_left hx, pow_succ]
        have h1 := mul_le_mul_of_nonneg_left (add_le_add hG₁ hG₂)
          (show 0 ≤ stepLam q (1 / 8) / 2 by linarith)
        have h2 := mul_le_mul_of_nonneg_right (show stepLam q (1 / 8) ≤ 1 by linarith) hbL0
        nlinarith only [hcross, h1, h2, hfix]
  have hcfull : crossUpTo σ (n / 2) A = crossCount σ A := by
    unfold crossUpTo crossCount
    congr 1
    exact filter_congr fun j _ => and_iff_right j.isLt
  rw [← hcfull]
  exact hstep (n / 2) le_rfl A hA

/-- One more layer, in the form of `matchG`: relabel the new layer together with the set. -/
theorem relabAvg_histAvg_succ (k : ℕ) {p : Ω → ℝ} {ρ : Ω → LatM} (s : ℕ) (A : Finset (Fin n)) :
    relabAvg n (fun π => histAvg p ρ (s + 1) fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π) τ) =
      relabAvg n fun σ => matchG k p ρ s σ (n / 2) A := by
  have hfull : ∀ σ π : Equiv.Perm (Fin n), (matchLayer (π * σ)).take (n / 2) = matchLayer (π * σ) :=
    fun σ π => List.take_of_length_le (by rw [matchLayer_eq_ofFn, List.length_ofFn])
  have h1 : ∀ π : Equiv.Perm (Fin n),
      (histAvg p ρ (s + 1) fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π) τ) =
        relabAvg n fun σ => histAvg p ρ s fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π)
          (chanList (r + 1) (r' + 1) α (matchLayer (π * σ)) τ) := by
    intro π
    rw [histAvg_succ]
    exact (relabAvg_mul_left (fun σ => histAvg p ρ s fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π)
      (chanList (r + 1) (r' + 1) α (matchLayer σ) τ)) π).symm
  simp only [h1, matchG, hfull]
  exact relabAvg_comm _

/-! ## The count -/

/-- The bound of `H_A` after `s` layers, averaged over relabellings: `b_L + γ^s b + C k² Σ_{j<s} γ^j X_{s−1−j}`. -/
theorem match_count_bellHq (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk : (r + 1) + (r' + 1) ≤ k)
    {p : Ω → ℝ} {ρ : Ω → LatM} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hρ : ∀ ω, (ρ ω).PosDef)
    (htr : ∀ ω, (ρ ω).trace.re = 1) {L : ℕ} (hLn : L ≤ n)
    (hcap : ∀ l : List (Edge n), ∀ S : Finset (Fin n), S.card ≤ L →
      ∑ ω, p ω * (bellK α S * chanList (r + 1) (r' + 1) α l (ρ ω)).trace.re ≤ 3 * bellU q S)
    {E : Finset (Fin n)} (hE : E.card = 2) (s : ℕ) :
    ∀ A : Finset (Fin n), 1 ≤ A.card → A.card < L →
      relabAvg n (fun π => histAvg p ρ s fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π) τ) ≤
        sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L + (matchDecay q ^ s * sdB q k r r' +
          matchCountC q γ * (k : ℝ) ^ 2 * ∑ j ∈ range s, matchDecay q ^ j * matchDF p ρ (s - 1 - j) E) := by
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hB0 := sdB0_nonneg hq k
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hc1 := seedC1_nonneg (r := r) (r' := r') hq1 hR hB0
  have hc2 := seedC2_nonneg hB0 (by norm_num : (0 : ℝ) ≤ 36)
  have hb : 0 ≤ sdB q k r r' := sdB_nonneg hq k r r'
  have hC := matchCountC_nonneg hq γ
  have hmd := matchDecay_pos hq
  have hX : ∀ h, 0 ≤ matchDF p ρ h E := fun h => matchDF_nonneg hp hρ h E
  set N : ℕ → ℝ := fun s => matchDecay q ^ s * sdB q k r r' +
    matchCountC q γ * (k : ℝ) ^ 2 * ∑ j ∈ range s, matchDecay q ^ j * matchDF p ρ (s - 1 - j) E with hN
  have hN0 : ∀ s, 0 ≤ N s := fun s => by
    refine add_nonneg (mul_nonneg (pow_nonneg hmd.le s) hb) (mul_nonneg (mul_nonneg hC (by positivity))
      (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hmd.le j) (hX _)))
  -- the cap for the states after `s` layers followed by any gate list
  have hcap' : ∀ s (l : List (Edge n)) (S : Finset (Fin n)), S.card ≤ L →
      histAvg p ρ s (fun τ => (bellK α S * chanList (r + 1) (r' + 1) α l τ).trace.re) ≤ 3 * bellU q S := by
    intro s l S hS
    have h1 : histAvg p ρ s (fun τ => (bellK α S * chanList (r + 1) (r' + 1) α l τ).trace.re) =
        matchAvg n s fun l' => ∑ ω, p ω * (bellK α S * chanList (r + 1) (r' + 1) α (l' ++ l) (ρ ω)).trace.re := by
      unfold histAvg
      rw [matchAvg_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [matchAvg_const_mul]
      simp only [chanList_append]
    rw [h1]
    exact (matchAvg_mono (G := fun _ => 3 * bellU q S) fun σ => hcap _ S hS).trans_eq (matchAvg_const _)
  change ∀ A : Finset (Fin n), 1 ≤ A.card → A.card < L →
    relabAvg n (fun π => histAvg p ρ s fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π) τ) ≤
      sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L + N s
  induction s with
  | zero =>
    intro A _ hAL
    have h1 : ∀ π : Equiv.Perm (Fin n), histAvg p ρ 0 (fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π) τ) ≤
        sdB q k r r' := by
      intro π
      have h := histAvg_bellHq_le (k := k) hq hp hp1 hρ htr 0 [] (A.image π)
        (hcap' 0 [] _ (by rw [card_image_of_injective _ π.injective]; omega))
      simp only [chanList_nil] at h
      exact h.trans (boundary_le hc1 hc2 hq _)
    refine (relabAvg_mono h1).trans ?_
    rw [relabAvg_const]
    have e : N 0 = sdB q k r r' := by simp [hN]
    have hbL0 : 0 ≤ sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L :=
      div_nonneg (mul_nonneg hb (by positivity)) (by positivity)
    linarith
  | succ s ih =>
    intro A hA1 hAL
    set X := matchDF p ρ s E with hXdef
    set S : ℝ := matchCountC q γ / 10 * (k : ℝ) ^ 2 * X / (1 - stepLam q (1 / 8)) with hSdef
    have h1l : 0 < 1 - stepLam q (1 / 8) := by linarith
    have hK0 : 0 ≤ matchCountC q γ / 10 * (k : ℝ) ^ 2 := mul_nonneg (by linarith) (by positivity)
    have hS0 : 0 ≤ S := div_nonneg (mul_nonneg hK0 (hX s)) h1l.le
    have hfix : stepLam q (1 / 8) * S + matchCountC q γ / 10 * (k : ℝ) ^ 2 * matchDF p ρ s E ≤ S := by
      rw [← hXdef, hSdef]
      refine le_of_eq ?_
      field_simp
      ring
    have h5 : relabAvg n (fun σ => matchG k p ρ s σ (n / 2) A) ≤
        relabAvg n (fun σ => sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L +
          stepLam q (1 / 8) ^ crossCount σ A * N s + S) :=
      relabAvg_mono fun σ => match_layer (γ := γ) (N := N s) (S := S) hq hγ hgap hrk hp hp1 hρ htr hcap' hE s
        (hN0 s) hS0 hfix ih σ hAL.le
    rw [relabAvg_histAvg_succ]
    refine h5.trans ?_
    have h2 : relabAvg n (fun σ => sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L +
          stepLam q (1 / 8) ^ crossCount σ A * N s + S) =
        sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L +
          N s * relabAvg n (fun σ => stepLam q (1 / 8) ^ crossCount σ A) + S := by
      rw [relabAvg_add, relabAvg_add, relabAvg_const, relabAvg_const, ← relabAvg_const_mul]
      simp only [mul_comm (N s)]
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left
      (relabAvg_pow_crossCount_le hA1 (hAL.trans_le hLn) hlam0.le (by linarith : stepLam q (1 / 8) ≤ 1)) (hN0 s)
    have h4 : S ≤ matchCountC q γ * (k : ℝ) ^ 2 * X := by
      rw [hSdef, div_le_iff₀ h1l]
      have h5 : 0 ≤ matchCountC q γ * (k : ℝ) ^ 2 * X := mul_nonneg (mul_nonneg hC (by positivity)) (hX s)
      have h6 := mul_le_mul_of_nonneg_left (show 1 / 10 ≤ 1 - stepLam q (1 / 8) by linarith) h5
      linarith
    have h7 : N (s + 1) = matchDecay q * N s + matchCountC q γ * (k : ℝ) ^ 2 * X := by
      simp only [hN]
      rw [sum_range_succ', pow_zero, one_mul]
      have e1 : ∀ j, matchDecay q ^ (j + 1) * matchDF p ρ (s + 1 - 1 - (j + 1)) E =
          matchDecay q * (matchDecay q ^ j * matchDF p ρ (s - 1 - j) E) := by
        intro j
        have e2 : s + 1 - 1 - (j + 1) = s - 1 - j := by omega
        rw [e2, pow_succ]
        ring
      rw [sum_congr rfl fun j _ => e1 j, ← mul_sum, Nat.add_sub_cancel, Nat.sub_zero, ← hXdef, pow_succ]
      ring
    have h8 : matchDecay q = (1 + stepLam q (1 / 8)) / 2 := rfl
    rw [h7, h8]
    linarith

/-- **The count over independent random matching layers** (inequality (11.6) of the sweeps paper). -/
theorem match_count {p : Ω → ℝ} {ρ : Ω → LatM} (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk :
    (r + 1) + (r' + 1) ≤ k)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hρ : ∀ ω, (ρ ω).PosDef) (htr : ∀ ω, (ρ ω).trace.re = 1)
    {L : ℕ} (hLn : L ≤ n)
    (hcap : ∀ l : List (Edge n), ∀ S : Finset (Fin n), S.card ≤ L →
      ∑ ω, p ω * (bellK α S * chanList (r + 1) (r' + 1) α l (ρ ω)).trace.re ≤ 3 * bellU q S)
    {A : Finset (Fin n)} (hA2 : 2 ≤ A.card) (hAL : A.card < L) (s : ℕ) :
    matchH p ρ s A ≤ 1 / (q : ℝ) ^ A.card *
      (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L + (matchDecay q ^ s * sdB q k r r' +
        matchCountC q γ * (k : ℝ) ^ 2 * ∑ j ∈ range s, matchDecay q ^ j * matchDF p ρ (s - 1 - j) A)) := by
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hQ : (0 : ℝ) < (q : ℝ) ^ A.card := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  obtain ⟨E, hEA, hE⟩ := exists_subset_card_eq hA2
  have h1 : matchH p ρ s A ≤ 1 / (q : ℝ) ^ A.card *
      relabAvg n (fun π => histAvg p ρ s fun τ => bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π) τ) := by
    unfold matchH symAvg
    rw [← relabAvg_const_mul]
    refine relabAvg_mono fun π => ?_
    rw [← histAvg_const_mul]
    refine histAvg_mono hp hρ htr s fun τ hτ _ => ?_
    have hcard : (A.image π).card = A.card := card_image_of_injective _ π.injective
    rw [bellHq_eq, hcard, ← mul_assoc, one_div_mul_cancel hQ.ne', one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (stepBeta_nonneg (sdB0_nonneg hq k) (by norm_num) _)
      (bellG_nonneg hq1 _ _))
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (match_count_bellHq hq hγ hgap hrk hp hp1 hρ htr hLn hcap hE s A (by omega) hAL).trans ?_
  refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_))
  swap
  · have := matchCountC_nonneg hq γ
    positivity
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (matchDecay_pos hq).le j)
  refine histAvg_mono hp hρ htr _ fun τ hτ hτ1 => relabAvg_mono fun π => ?_
  exact Drel_latIndepCE_mono (r + 1) (r' + 1) α hq1 (image_subset_image hEA) hτ hτ1

/-- **The paired block** `D(E_S ·‖F_S ·)` over random matching layers. -/
theorem match_count_paired {p : Ω → ℝ} {ρ : Ω → LatM} (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk :
    (r + 1) + (r' + 1) ≤ k)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hρ : ∀ ω, (ρ ω).PosDef) (htr : ∀ ω, (ρ ω).trace.re = 1)
    {L : ℕ} (hLn : L ≤ n)
    (hcap : ∀ l : List (Edge n), ∀ S : Finset (Fin n), S.card ≤ L →
      ∑ ω, p ω * (bellK α S * chanList (r + 1) (r' + 1) α l (ρ ω)).trace.re ≤ 3 * bellU q S)
    {A : Finset (Fin n)} (hA2 : 2 ≤ A.card) (hAL : A.card < L)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card) (s : ℕ) :
    histAvg p ρ s (fun τ => symAvg A fun S => Rqc.Drel (regionCE (r + 1) (r' + 1) α S τ)
        (latIndepCE (r + 1) (r' + 1) α S τ)) ≤
      lem7C q r r' A.card * (1 / (q : ℝ) ^ A.card *
        (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L + (matchDecay q ^ s * sdB q k r r' +
          matchCountC q γ * (k : ℝ) ^ 2 * ∑ j ∈ range s, matchDecay q ^ j * matchDF p ρ (s - 1 - j) A))) := by
  have hq1 : 1 ≤ q := by omega
  have h := mul_le_mul_of_nonneg_left (match_count hq hγ hgap hrk hp hp1 hρ htr hLn hcap hA2 hAL s)
    (lem7C_nonneg hq1 r r' A.card)
  refine le_trans ?_ h
  unfold matchH symAvg
  rw [histAvg_relabAvg, ← relabAvg_const_mul]
  refine relabAvg_mono fun π => ?_
  rw [← histAvg_const_mul]
  refine histAvg_mono hp hρ htr s fun τ hτ hτ1 => ?_
  have hcard : (A.image π).card = A.card := card_image_of_injective _ π.injective
  have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α (A.image π)
  have hchain := hE.Drel_chain' τ (latIndepCE (r + 1) (r' + 1) α (A.image π) τ)
  rw [regionCE_latIndepCE] at hchain
  have hnn : 0 ≤ Rqc.Drel τ (regionCE (r + 1) (r' + 1) α (A.image π) τ) := hE.Drel_nonneg_of_posDef hτ
  have h7 := Drel_latIndepCE_le_regionCE_add_bellH hq1 (A := A.image π) (by rw [hcard]; exact hd) one_le_sdR hτ hτ1
  have hc : 24 * (r + 1) * (r' + 1) *
      (10 + 52 / 5 * Real.log (((q : ℝ) ^ (A.image π).card) ^ (2 * ((r + 1) + (r' + 1))))) =
      lem7C q r r' A.card := by
    rw [hcard]
    unfold lem7C bellK0
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  rw [hc] at h7
  linarith

/-- The count in the shape of the hypothesis `hZ` of `sweep_close` (with `A2 = 0`): `x` is any sequence, `c ≥ 0` a
normalisation such as `n/|A|`, `y s = c · matchDF s A` and `Z s = c · matchH s A`. -/
theorem match_count_conv {p : Ω → ℝ} {ρ : Ω → LatM} (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk :
    (r + 1) + (r' + 1) ≤ k)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hρ : ∀ ω, (ρ ω).PosDef) (htr : ∀ ω, (ρ ω).trace.re = 1)
    {L : ℕ} (hLn : L ≤ n)
    (hcap : ∀ l : List (Edge n), ∀ S : Finset (Fin n), S.card ≤ L →
      ∑ ω, p ω * (bellK α S * chanList (r + 1) (r' + 1) α l (ρ ω)).trace.re ≤ 3 * bellU q S)
    {A : Finset (Fin n)} (hA2 : 2 ≤ A.card) (hAL : A.card < L) {c : ℝ} (hc : 0 ≤ c) (x : ℕ → ℝ) (s : ℕ) :
    c * matchH p ρ (s + 1) A ≤
      c * (1 / (q : ℝ) ^ A.card * sdB q k r r') * matchDecay q ^ (s + 1) +
      c * (1 / (q : ℝ) ^ A.card * (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L)) +
      ∑ t ∈ range (s + 1), ((t : ℝ) + 1) * matchDecay q ^ t *
        ((1 / (q : ℝ) ^ A.card * (matchCountC q γ * (k : ℝ) ^ 2)) * (c * matchDF p ρ (s - t) A) +
          0 * (x (s - t) - x (s - t + 1))) := by
  have hmd := matchDecay_pos hq
  have h := mul_le_mul_of_nonneg_left (match_count hq hγ hgap hrk hp hp1 hρ htr hLn hcap hA2 hAL (s + 1)) hc
  have hC : 0 ≤ 1 / (q : ℝ) ^ A.card * (matchCountC q γ * (k : ℝ) ^ 2) := by
    have := matchCountC_nonneg hq γ
    positivity
  have h1 : (1 / (q : ℝ) ^ A.card * (matchCountC q γ * (k : ℝ) ^ 2)) * c *
        ∑ t ∈ range (s + 1), matchDecay q ^ t * matchDF p ρ (s - t) A ≤
      ∑ t ∈ range (s + 1), ((t : ℝ) + 1) * matchDecay q ^ t *
        ((1 / (q : ℝ) ^ A.card * (matchCountC q γ * (k : ℝ) ^ 2)) * (c * matchDF p ρ (s - t) A) +
          0 * (x (s - t) - x (s - t + 1))) := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    have h2 : 0 ≤ (1 / (q : ℝ) ^ A.card * (matchCountC q γ * (k : ℝ) ^ 2)) * c *
        (matchDecay q ^ t * matchDF p ρ (s - t) A) :=
      mul_nonneg (mul_nonneg hC hc) (mul_nonneg (pow_nonneg hmd.le t) (matchDF_nonneg hp hρ _ A))
    have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (t : ℝ) + 1 by
      have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith) h2
    rw [zero_mul, add_zero]
    linarith
  simp only [Nat.add_sub_cancel] at h
  linarith

/-! ## The random matching seed -/

/-- **The cap after a random matching seed**: the initial states `chanList (matchSched ω) (mixId δ ρ₀)`, `ω` uniform,
satisfy the hypothesis of `match_count`. -/
theorem matching_seed_cap (hq : 2 ≤ q) (hn : 1 ≤ n) {L a : ℕ}
    (hW : ParErrLe (matchLaw n q a) 1 1 (1 / (q : ℝ) ^ (2 * L))) {ρ₀ : LatM}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ ≤ 1 / (q : ℝ) ^ (2 * L)) (l : List (Edge n)) (S : Finset (Fin n)) (hS : S.card ≤ L) :
    ∑ ω : Fin a → Equiv.Perm (Fin n), (Fintype.card (Fin a → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      (bellK α S * chanList (r + 1) (r' + 1) α l
        (chanList (r + 1) (r' + 1) α (matchSched ω) (Rqc.mixId δ ρ₀))).trace.re ≤ 3 * bellU q S := by
  have h := bellK_cap_of_matching_seed hq hn hW l hρ₀ hQ hδ0 hδ1 hδ S hS
  unfold matchAvg at h
  simpa only [chanList_append] using h

/-- After a random matching seed of `a` layers, `histAvg` of `s` further layers is the average over `a + s` layers. -/
theorem matchAvg_eq_seed_family (a s : ℕ) (σ : LatM) (F : LatM → ℝ) :
    histAvg (fun _ : Fin a → Equiv.Perm (Fin n) => (Fintype.card (Fin a → Equiv.Perm (Fin n)) : ℝ)⁻¹)
        (fun ω => chanList (r + 1) (r' + 1) α (matchSched ω) σ) s F =
      matchAvg n (a + s) fun W => F (chanList (r + 1) (r' + 1) α W σ) := by
  rw [matchAvg_append]
  unfold histAvg
  simp only [matchAvg, chanList_append]

end StrongKDesign

end
