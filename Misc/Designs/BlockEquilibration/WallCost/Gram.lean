import Misc.Designs.BlockEquilibration.WallCost.Paths
import Misc.Designs.BlockEquilibration.WallCost.ProjPi

/-!
# The Gram matrix of the centred characters

Lemma 1(c) of the note `BlockEquilibration/note/wall_cost.md`, in the form used by Theorems 2 and 3.

* `wc_piInner_charF : ⟨χ_T, χ_U⟩ = ∏ᵢ (1 if (i ∈ T ↔ i ∈ U), else 1/q)` (so `q^{-|T Δ U|}`), with the bounds
  `wc_charInner_self`, `wc_charInner_nonneg`, `wc_charInner_le_of_ne` (`≤ 1/q` for `T ≠ U`).
* `wc_projPi_mulVec`: `Π f(σ) = (⟨1, f⟩ + χ(σ) ⟨χ, f⟩) / (⟨1, 1⟩ + χ(σ) ⟨χ, 1⟩)`;
  `wc_projPi_charF_abs_le : |Π χ_T| ≤ 3/q` for live `T` and `q ≥ 4`.
* `wcVChar q T = v_T = χ_T - Π χ_T` (`wc_vChar_of_not_live`: `v_T = 0` for the absorbers) and
  `wcGram q T U = G(T, U) = ⟨v_T, v_U⟩`.
* `wc_gram_approx : |G(T, U) - [T = U live]| ≤ 10/q` for `q ≥ 4`, and its consequences
  `wc_gram_abs_le_of_ne`, `wc_gram_self_ge`, `wc_gram_abs_le`, `wc_gram_of_not_live_left/right`.
* `wc_sched_mulVec_vChar : P_S v_T = ∑_V M_S(V, T) v_V`; the adjoint identity
  `wc_gram_adj : ∑_V M_R(V, T) G(V, U) = ∑_V M_{R^rev}(V, U) G(T, V)`, `wc_inner_sched_vChar`,
  `wc_norm_sched_vChar : ‖P_S v_T‖² = ∑_V M_{S^rev S}(V, T) G(T, V)`.
* `wc_term_le_of_ne`, `wc_term_le`: the bounds on the terms `M_R(V, T) G(V, U)` from (P1).
-/

open Finset
open scoped Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Bilinearity of `piInner` -/

theorem wc_piInner_comm (q : ℝ) (f g : Config n → ℝ) : piInner q f g = piInner q g f := by
  unfold piInner; exact Finset.sum_congr rfl fun x _ => by ring

theorem wc_piInner_sum_left (q : ℝ) {ι : Type*} [Fintype ι] (c : ι → ℝ) (g : ι → Config n → ℝ)
    (h : Config n → ℝ) :
    piInner q (fun x => ∑ i, c i * g i x) h = ∑ i, c i * piInner q (g i) h := by
  simp only [piInner, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem wc_piInner_sum_right (q : ℝ) {ι : Type*} [Fintype ι] (c : ι → ℝ) (g : ι → Config n → ℝ)
    (h : Config n → ℝ) :
    piInner q h (fun x => ∑ i, c i * g i x) = ∑ i, c i * piInner q h (g i) := by
  rw [wc_piInner_comm, wc_piInner_sum_left]
  simp only [wc_piInner_comm q h]

/-! ## Inner products of characters -/

theorem wc_piInner_charF {q : ℝ} (hq : 1 < q) (T U : Finset (Fin n)) :
    piInner q (charF T) (charF U) = ∏ i, if (i ∈ T ↔ i ∈ U) then 1 else q⁻¹ := by
  have hq0 : q ≠ 0 := by positivity
  have h1 : ∀ x : Config n, piWeight q x * charF T x * charF U x =
      ∏ i, ((1 + spin (x i) / q) / 2 * (if i ∈ T then spin (x i) else 1) *
        (if i ∈ U then spin (x i) else 1)) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem]
    rfl
  simp only [piInner, h1]
  rw [← Fintype.prod_sum (fun i b => ((1 + spin b / q) / 2 * (if i ∈ T then spin b else 1) *
    (if i ∈ U then spin b else 1)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;> simp [hT, hU, spin] <;> field_simp <;> ring

theorem wc_charInner_nonneg {q : ℝ} (hq : 1 < q) (T U : Finset (Fin n)) :
    0 ≤ piInner q (charF T) (charF U) := by
  rw [wc_piInner_charF hq]
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> positivity

theorem wc_charInner_self {q : ℝ} (hq : 1 < q) (T : Finset (Fin n)) :
    piInner q (charF T) (charF T) = 1 := by
  rw [wc_piInner_charF hq]; simp

theorem wc_charInner_le_of_ne {q : ℝ} (hq : 1 < q) {T U : Finset (Fin n)} (h : T ≠ U) :
    piInner q (charF T) (charF U) ≤ q⁻¹ := by
  rw [wc_piInner_charF hq]
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ T ↔ i ∈ U) := by
    by_contra hc
    push Not at hc
    exact h (Finset.ext hc)
  have hq1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  have hq0 : 0 ≤ q⁻¹ := by positivity
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [hi, ite_false]
  refine mul_le_of_le_one_right hq0 (Finset.prod_le_one₀ (fun j _ => by split_ifs <;> positivity)
    (fun j _ => by split_ifs <;> linarith))

theorem wc_sum_piWeight {q : ℝ} (hq : 1 < q) : ∑ x : Config n, piWeight q x = 1 := by
  have h := wc_charInner_self hq (∅ : Finset (Fin n))
  simpa [piInner, charF] using h

theorem wc_abs_charF_le (T : Finset (Fin n)) (x : Config n) : |charF T x| ≤ 1 := by
  unfold charF
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => by cases x i <;> simp [spin])

/-! ## The projection `Π` on characters -/

private theorem ind_parity (σ τ : Config n) :
    (if parity σ = parity τ then (1 : ℝ) else 0) = (1 + parity σ * parity τ) / 2 := by
  rcases wc_parity_eq_one_or_neg_one σ with h1 | h1 <;>
    rcases wc_parity_eq_one_or_neg_one τ with h2 | h2 <;> rw [h1, h2] <;> norm_num

private theorem charF_empty (τ : Config n) : charF (∅ : Finset (Fin n)) τ = 1 := by simp [charF]

private theorem sum_ind (q : ℝ) (σ : Config n) (f : Config n → ℝ) :
    ∑ τ, (if parity σ = parity τ then (1 : ℝ) else 0) * piWeight q τ * f τ =
      (piInner q (charF ∅) f + parity σ * piInner q (charF univ) f) / 2 := by
  simp only [ind_parity, piInner, charF_empty, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have : charF (univ : Finset (Fin n)) τ = parity τ := rfl
  rw [this]; ring

theorem wc_two_sectorZ (q : ℝ) (σ : Config n) :
    2 * sectorZ q σ = piInner q (charF (∅ : Finset (Fin n))) (charF ∅) +
      parity σ * piInner q (charF (univ : Finset (Fin n))) (charF ∅) := by
  have hZ : sectorZ q σ = ∑ τ : Config n,
      (if parity σ = parity τ then (1 : ℝ) else 0) * piWeight q τ * charF (∅ : Finset (Fin n)) τ := by
    unfold sectorZ
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [charF_empty]
    by_cases h : parity σ = parity τ
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hZ, sum_ind]; ring

/-- `Π f(σ) = (⟨1, f⟩ + χ(σ) ⟨χ, f⟩) / (⟨1, 1⟩ + χ(σ) ⟨χ, 1⟩)`. -/
theorem wc_projPi_mulVec (q : ℝ) (f : Config n → ℝ) (σ : Config n) :
    (projPi q).mulVec f σ =
      (piInner q (charF ∅) f + parity σ * piInner q (charF univ) f) /
        (piInner q (charF (∅ : Finset (Fin n))) (charF ∅) +
          parity σ * piInner q (charF (univ : Finset (Fin n))) (charF ∅)) := by
  have hnum : (projPi q).mulVec f σ =
      (∑ τ, (if parity σ = parity τ then (1 : ℝ) else 0) * piWeight q τ * f τ) / sectorZ q σ := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : parity σ = parity τ
    · rw [projPi_of_eq q h, sectorZ_congr q h]; simp [h]; ring
    · rw [projPi_of_ne q h]; simp [h]
  rw [hnum, sum_ind, ← wc_two_sectorZ]
  ring

theorem wc_projPi_denom_pos {q : ℝ} (hq : 1 < q) (σ : Config n) :
    0 < piInner q (charF (∅ : Finset (Fin n))) (charF ∅) +
      parity σ * piInner q (charF (univ : Finset (Fin n))) (charF ∅) := by
  rw [← wc_two_sectorZ]; exact mul_pos two_pos (sectorZ_pos hq σ)

/-- `|Π χ_T| ≤ 3/q` for live `T` and `q ≥ 4`. -/
theorem wc_projPi_charF_abs_le {q : ℝ} (hq : 4 ≤ q) {T : Finset (Fin n)} (hT : IsLive T)
    (σ : Config n) : |(projPi q).mulVec (charF T) σ| ≤ 3 * q⁻¹ := by
  have hq1 : 1 < q := by linarith
  have hqi : q⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hq
  have hqi0 : 0 < q⁻¹ := by positivity
  have hne : (univ : Finset (Fin n)) ≠ ∅ := by
    obtain ⟨i, _⟩ := hT.1
    exact Finset.ne_empty_of_mem (Finset.mem_univ i)
  have hT0 : (∅ : Finset (Fin n)) ≠ T := fun h => by
    obtain ⟨i, hi⟩ := hT.1; rw [← h] at hi; simp at hi
  have hT1 : (univ : Finset (Fin n)) ≠ T := fun h => hT.2 h.symm
  have c1 := wc_charInner_le_of_ne hq1 hT0
  have c2 := wc_charInner_le_of_ne hq1 hT1
  have c3 := wc_charInner_le_of_ne hq1 hne
  have d1 := wc_charInner_nonneg hq1 (∅ : Finset (Fin n)) T
  have d2 := wc_charInner_nonneg hq1 (univ : Finset (Fin n)) T
  have d3 := wc_charInner_nonneg hq1 (univ : Finset (Fin n)) ∅
  have hD := wc_projPi_denom_pos hq1 σ
  rw [wc_projPi_mulVec, abs_div, abs_of_pos hD, div_le_iff₀ hD, wc_charInner_self hq1]
  rw [wc_charInner_self hq1] at hD
  rcases wc_parity_eq_one_or_neg_one σ with hs | hs <;> rw [hs] <;>
    rw [abs_le] <;> constructor <;> nlinarith

/-! ## Centred characters and their Gram matrix -/

/-- `v_T = χ_T - Π χ_T`. -/
def wcVChar (q : ℝ) (T : Finset (Fin n)) : Config n → ℝ := fun x =>
  charF T x - (projPi q).mulVec (charF T) x

/-- `G(T, U) = ⟨v_T, v_U⟩`. -/
def wcGram (q : ℝ) (T U : Finset (Fin n)) : ℝ := piInner q (wcVChar q T) (wcVChar q U)

/-- `v_∅ = v_{[n]} = 0`. -/
theorem wc_vChar_of_not_live {q : ℝ} (hq : 1 < q) {T : Finset (Fin n)} (hT : ¬ IsLive T) :
    wcVChar q T = 0 := by
  funext x
  simp only [wcVChar, Pi.zero_apply, sub_eq_zero]
  have hD := wc_projPi_denom_pos hq x
  rcases wc_not_isLive_iff.1 hT with rfl | rfl
  · rw [wc_projPi_mulVec, div_self hD.ne', charF_empty]
  · rw [wc_projPi_mulVec, eq_div_iff hD.ne']
    simp only [wc_charInner_self hq]
    rw [wc_piInner_comm q (charF ∅)]
    rw [wc_charInner_self hq] at hD
    have hs : parity x * parity x = 1 := by
      rcases wc_parity_eq_one_or_neg_one x with h | h <;> rw [h] <;> norm_num
    have : charF (univ : Finset (Fin n)) x = parity x := rfl
    rw [this]
    linear_combination (piInner q (charF univ) (charF ∅)) * hs

theorem wc_gram_comm (q : ℝ) (T U : Finset (Fin n)) : wcGram q T U = wcGram q U T :=
  wc_piInner_comm q _ _

theorem wc_gram_of_not_live_left {q : ℝ} (hq : 1 < q) {T : Finset (Fin n)} (hT : ¬ IsLive T)
    (U : Finset (Fin n)) : wcGram q T U = 0 := by
  simp [wcGram, wc_vChar_of_not_live hq hT, piInner]

theorem wc_gram_of_not_live_right {q : ℝ} (hq : 1 < q) (T : Finset (Fin n)) {U : Finset (Fin n)}
    (hU : ¬ IsLive U) : wcGram q T U = 0 := by
  rw [wc_gram_comm]; exact wc_gram_of_not_live_left hq hU T

private theorem abs_prod_sub_le {a b c d ε : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ ε)
    (hd : |d| ≤ ε) (hε : ε ≤ 1) : |(a - c) * (b - d) - a * b| ≤ 3 * ε := by
  have e : (a - c) * (b - d) - a * b = -(a * d) - c * b + c * d := by ring
  have hε0 : 0 ≤ ε := (abs_nonneg c).trans hc
  have h1 : |a * d| ≤ ε := by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg d]
  have h2 : |c * b| ≤ ε := by
    rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg b]
  have h3 : |c * d| ≤ ε := by
    rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg d]
  rw [e]
  obtain ⟨h1l, h1r⟩ := abs_le.1 h1
  obtain ⟨h2l, h2r⟩ := abs_le.1 h2
  obtain ⟨h3l, h3r⟩ := abs_le.1 h3
  rw [abs_le]; constructor <;> linarith

private theorem gram_sub_charInner {q : ℝ} (hq : 4 ≤ q) {T U : Finset (Fin n)} (hT : IsLive T)
    (hU : IsLive U) : |wcGram q T U - piInner q (charF T) (charF U)| ≤ 9 * q⁻¹ := by
  have hq1 : 1 < q := by linarith
  have hqi : q⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hq
  have hpt : ∀ x, |wcVChar q T x * wcVChar q U x - charF T x * charF U x| ≤ 3 * (3 * q⁻¹) :=
    fun x => abs_prod_sub_le (wc_abs_charF_le T x) (wc_abs_charF_le U x)
      (wc_projPi_charF_abs_le hq hT x) (wc_projPi_charF_abs_le hq hU x) (by linarith)
  have e : wcGram q T U - piInner q (charF T) (charF U) =
      ∑ x, piWeight q x * (wcVChar q T x * wcVChar q U x - charF T x * charF U x) := by
    simp only [wcGram, piInner, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x, |piWeight q x * (wcVChar q T x * wcVChar q U x - charF T x * charF U x)|
      ≤ ∑ x : Config n, piWeight q x * (3 * (3 * q⁻¹)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_of_pos (piWeight_pos hq1 x)]
        exact mul_le_mul_of_nonneg_left (hpt x) (piWeight_pos hq1 x).le
    _ = 9 * q⁻¹ := by rw [← Finset.sum_mul, wc_sum_piWeight hq1]; ring

/-- `|G(T, U) - [T = U live]| ≤ 10/q` for `q ≥ 4`. -/
theorem wc_gram_approx {q : ℝ} (hq : 4 ≤ q) (T U : Finset (Fin n)) :
    |wcGram q T U - (if T = U ∧ IsLive T then 1 else 0)| ≤ 10 * q⁻¹ := by
  have hq1 : 1 < q := by linarith
  have hqi0 : 0 < q⁻¹ := by positivity
  by_cases hT : IsLive T
  swap
  · rw [wc_gram_of_not_live_left hq1 hT]; simp [hT]; positivity
  by_cases hU : IsLive U
  swap
  · have : ¬ (T = U ∧ IsLive T) := fun h => hU (h.1 ▸ h.2)
    rw [wc_gram_of_not_live_right hq1 T hU]; simp only [this, ite_false]; simp; positivity
  have h1 := gram_sub_charInner hq hT hU
  have h2 : |piInner q (charF T) (charF U) - (if T = U ∧ IsLive T then 1 else 0)| ≤ q⁻¹ := by
    by_cases h : T = U
    · subst h; simp [hT, wc_charInner_self hq1]; positivity
    · simp only [h, false_and, ite_false, sub_zero]
      rw [abs_of_nonneg (wc_charInner_nonneg hq1 T U)]
      exact wc_charInner_le_of_ne hq1 h
  calc |wcGram q T U - (if T = U ∧ IsLive T then 1 else 0)|
      = |(wcGram q T U - piInner q (charF T) (charF U)) +
          (piInner q (charF T) (charF U) - (if T = U ∧ IsLive T then 1 else 0))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 9 * q⁻¹ + q⁻¹ := add_le_add h1 h2
    _ = 10 * q⁻¹ := by ring

theorem wc_gram_abs_le_of_ne {q : ℝ} (hq : 4 ≤ q) {T U : Finset (Fin n)} (h : T ≠ U) :
    |wcGram q T U| ≤ 10 * q⁻¹ := by
  have := wc_gram_approx hq T U
  simpa [h] using this

theorem wc_gram_self_ge {q : ℝ} (hq : 4 ≤ q) {T : Finset (Fin n)} (hT : IsLive T) :
    1 - 10 * q⁻¹ ≤ wcGram q T T := by
  have := wc_gram_approx hq T T
  simp only [hT, and_self, ite_true] at this
  linarith [(abs_le.1 this).1]

theorem wc_gram_abs_le {q : ℝ} (hq : 4 ≤ q) (T U : Finset (Fin n)) :
    |wcGram q T U| ≤ 1 + 10 * q⁻¹ := by
  have h := wc_gram_approx hq T U
  have h' : |(if T = U ∧ IsLive T then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  calc |wcGram q T U| = |(wcGram q T U - (if T = U ∧ IsLive T then 1 else 0)) +
        (if T = U ∧ IsLive T then 1 else 0)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 10 * q⁻¹ + 1 := add_le_add h h'
    _ = 1 + 10 * q⁻¹ := by ring

/-! ## `P_S` on the centred characters, and the adjoint identity -/

/-- `P_S v_T = ∑_V M_S(V, T) v_V`. -/
theorem wc_sched_mulVec_vChar {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (T : Finset (Fin n)) :
    (schedKernel q S).mulVec (wcVChar q T) = fun x => ∑ V, schedCharMat q S V T * wcVChar q V x := by
  have h2 : (schedKernel q S).mulVec (charF T) = fun y => ∑ U, schedCharMat q S U T * charF U y :=
    funext (sched_mulVec_charF hq S T)
  have key : ∀ x, (projPi q).mulVec (charF T) x =
      ∑ V, schedCharMat q S V T * (projPi q).mulVec (charF V) x := by
    intro x
    have h1 : (projPi q).mulVec (charF T) x = (projPi q).mulVec ((schedKernel q S).mulVec (charF T)) x := by
      rw [Matrix.mulVec_mulVec, wc_projPi_mul_sched hq]
    rw [h1, h2]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun y _ => by ring
  have hv : wcVChar q T = charF T - (projPi q).mulVec (charF T) := rfl
  funext x
  rw [hv, Matrix.mulVec_sub, Matrix.mulVec_mulVec, wc_sched_mul_projPi hq, Pi.sub_apply, h2, key x]
  simp only [wcVChar, mul_sub, Finset.sum_sub_distrib]

theorem wc_inner_sched_vChar {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (T U : Finset (Fin n)) :
    piInner q ((schedKernel q S).mulVec (wcVChar q T)) (wcVChar q U) =
      ∑ V, schedCharMat q S V T * wcGram q V U := by
  rw [wc_sched_mulVec_vChar hq, wc_piInner_sum_left]; rfl

/-- The adjoint identity `∑_V M_R(V, T) G(V, U) = ∑_V M_{R^rev}(V, U) G(T, V)`. -/
theorem wc_gram_adj {q : ℝ} (hq : 1 < q) (R : List (Gate n)) (T U : Finset (Fin n)) :
    ∑ V, schedCharMat q R V T * wcGram q V U = ∑ V, schedCharMat q R.reverse V U * wcGram q T V := by
  have h := piInner_mulVec (wc_sched_detailed hq R) (wcVChar q T) (wcVChar q U)
  rw [wc_sched_mulVec_vChar hq, wc_sched_mulVec_vChar hq, wc_piInner_sum_left,
    wc_piInner_sum_right] at h
  exact h

/-- `‖P_S v_T‖² = ∑_V M_{S^rev S}(V, T) G(T, V)`. -/
theorem wc_norm_sched_vChar {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (T : Finset (Fin n)) :
    piInner q ((schedKernel q S).mulVec (wcVChar q T)) ((schedKernel q S).mulVec (wcVChar q T)) =
      ∑ V, schedCharMat q (S.reverse ++ S) V T * wcGram q T V := by
  rw [piInner_mulVec (wc_sched_detailed hq S), Matrix.mulVec_mulVec, ← wc_schedKernel_append,
    wc_sched_mulVec_vChar hq, wc_piInner_sum_right]
  rfl

/-! ## Bounds on the terms -/

/-- For `V ≠ U`: `|M_R(V, T) G(V, U)| ≤ 2^{|R|} β^{m*(R^rev; T)} · 10/q`. -/
theorem wc_term_le_of_ne {q : ℝ} (hq : 4 ≤ q) (R : List (Gate n)) (T : Finset (Fin n))
    {U V : Finset (Fin n)} (hV : V ≠ U) :
    |schedCharMat q R V T * wcGram q V U| ≤
      2 ^ R.length * epow (beta q) (mstarFrom R.reverse T) * (10 * q⁻¹) := by
  have hq1 : 1 < q := by linarith
  by_cases hVl : IsLive V
  · have hM := wc_M_le_mstarFrom hq1 R.reverse T hVl
    rw [List.reverse_reverse, List.length_reverse] at hM
    rw [abs_mul, abs_of_nonneg (schedCharMat_nonneg hq1 R V T)]
    exact mul_le_mul hM (wc_gram_abs_le_of_ne hq hV) (abs_nonneg _)
      (mul_nonneg (by positivity) (epow_nonneg (wc_beta_nonneg hq1) _))
  · rw [wc_gram_of_not_live_left hq1 hVl, mul_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (epow_nonneg (wc_beta_nonneg hq1) _)) (by positivity)

/-- `|M_R(V, T) G(V, U)| ≤ 2^{|R|} β^{m*(R^rev; T)} (1 + 10/q)`. -/
theorem wc_term_le {q : ℝ} (hq : 4 ≤ q) (R : List (Gate n)) (T U V : Finset (Fin n)) :
    |schedCharMat q R V T * wcGram q V U| ≤
      2 ^ R.length * epow (beta q) (mstarFrom R.reverse T) * (1 + 10 * q⁻¹) := by
  have hq1 : 1 < q := by linarith
  by_cases hVl : IsLive V
  · have hM := wc_M_le_mstarFrom hq1 R.reverse T hVl
    rw [List.reverse_reverse, List.length_reverse] at hM
    rw [abs_mul, abs_of_nonneg (schedCharMat_nonneg hq1 R V T)]
    exact mul_le_mul hM (wc_gram_abs_le hq V U) (abs_nonneg _)
      (mul_nonneg (by positivity) (epow_nonneg (wc_beta_nonneg hq1) _))
  · rw [wc_gram_of_not_live_left hq1 hVl, mul_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (epow_nonneg (wc_beta_nonneg hq1) _)) (by positivity)

end BlockEquilibration
