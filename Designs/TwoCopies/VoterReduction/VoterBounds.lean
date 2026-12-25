import Designs.TwoCopies.VoterReduction.VoterCoupling

/-!
# Theorem 2 in support-chain form: the voter sandwich

Note `Designs/TwoCopies/note/strong_additive.md`, Section 3, proof of Theorem 2, for the support chain `suppKernel` and
`tauSupp = max_{T ≠ ∅} TV(k_S(T, ·), pihat)` (`SupportChainDefs.lean`). No hypothesis on the schedule is needed.

## Main results

* `tv_suppKernel_pihat_le`: `TV(k_S(T, ·), pihat) ≤ ∑_y α_y(S)` for every nonempty `T` (upper bound: off the event
  that some voter `D_end({y})` is neither extinct nor fixed, `X_end(T)` does not depend on `T ≠ ∅`).
* `alphaAt_le_tauSupp`: `α_y(S)/(2n) − q^{−2n} ≤ tauSupp q S` for every site `y` (lower bound: duality, the martingale
  `q^{−2|D|}` and the bound `1 − k/n − q^{−2k} ≥ 1/(2n)` for `1 ≤ k ≤ n − 1`).
* `theorem2_supp`: `α(S)/(2n) − q^{−2n} ≤ tauSupp q S ≤ ∑_y α_y(S) ≤ n α(S)` for `2 ≤ q`, `2 ≤ n`.
-/

noncomputable section

open Finset

namespace StrongDesign

namespace Graphical

variable {n : ℕ}

/-! ## Total variation -/

theorem markEx_sum_swap (q L : ℕ) {β : Type*} [Fintype β] (H : (Fin L → Mark) → β → ℝ) :
    markEx q L (fun m => ∑ b, H m b) = ∑ b, markEx q L (fun m => H m b) := by
  unfold markEx
  simp_rw [mul_sum]
  exact sum_comm

theorem tv_pushforward_le {q : ℕ} (hq : 1 ≤ q) {L : ℕ} (f g : (Fin L → Mark) → Finset (Fin n)) :
    tv (fun T' => markEx q L (fun m => if f m = T' then 1 else 0))
      (fun T' => markEx q L (fun m => if g m = T' then 1 else 0)) ≤
      markEx q L (fun m => if f m = g m then 0 else 1) := by
  unfold tv
  have key : ∀ T', |markEx q L (fun m => if f m = T' then 1 else 0) -
      markEx q L (fun m => if g m = T' then 1 else 0)| ≤
      markEx q L (fun m => if f m = g m then 0 else
        (if f m = T' then 1 else 0) + (if g m = T' then 1 else 0)) := by
    intro T'
    rw [← markEx_sub]
    unfold markEx
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
    rw [abs_mul, abs_of_nonneg (wtSeq_nonneg hq m)]
    refine mul_le_mul_of_nonneg_left ?_ (wtSeq_nonneg hq m)
    by_cases hfg : f m = g m
    · simp [hfg]
    · simp only [hfg, ↓reduceIte]
      split_ifs <;> norm_num
  have hpt : ∀ m, ∑ T', (if f m = g m then (0 : ℝ) else
      (if f m = T' then 1 else 0) + (if g m = T' then 1 else 0)) = 2 * (if f m = g m then 0 else 1) := by
    intro m
    by_cases hfg : f m = g m
    · simp [hfg]
    · simp only [hfg, ite_false, sum_add_distrib, sum_ite_eq, mem_univ]
      norm_num
  calc (1 / 2) * ∑ T', |markEx q L (fun m => if f m = T' then 1 else 0) -
        markEx q L (fun m => if g m = T' then 1 else 0)|
      ≤ (1 / 2) * ∑ T', markEx q L (fun m => if f m = g m then 0 else
        (if f m = T' then 1 else 0) + (if g m = T' then 1 else 0)) := by
        gcongr with T' _
        exact key T'
    _ = (1 / 2) * markEx q L (fun m => 2 * (if f m = g m then 0 else 1)) := by
        rw [← markEx_sum_swap]
        simp only [hpt]
    _ = markEx q L (fun m => if f m = g m then 0 else 1) := by
        rw [markEx_const_mul]
        ring

theorem tv_mixture_le {β : Type*} [Fintype β] (μ : β → ℝ) (K : β → β → ℝ) (π : β → ℝ) (hπ : ∀ b, 0 ≤ π b)
    (hs : ∑ b, π b = 1) : tv μ (fun b' => ∑ b, π b * K b b') ≤ ∑ b, π b * tv μ (K b) := by
  unfold tv
  have hpt : ∀ b', |μ b' - ∑ b, π b * K b b'| ≤ ∑ b, π b * |μ b' - K b b'| := by
    intro b'
    have he : μ b' - ∑ b, π b * K b b' = ∑ b, π b * (μ b' - K b b') := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hs, one_mul]
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun b _ => ?_))
    rw [abs_mul, abs_of_nonneg (hπ b)]
  calc (1 / 2) * ∑ b', |μ b' - ∑ b, π b * K b b'| ≤ (1 / 2) * ∑ b', ∑ b, π b * |μ b' - K b b'| := by
        gcongr with b' _
        exact hpt b'
    _ = ∑ b, π b * ((1 / 2) * ∑ b', |μ b' - K b b'|) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring

theorem sub_le_tv {β : Type*} [Fintype β] (μ ν : β → ℝ) (h : ∑ b, μ b = ∑ b, ν b) (p : β → Prop)
    [DecidablePred p] : (∑ b, if p b then μ b else 0) - (∑ b, if p b then ν b else 0) ≤ tv μ ν := by
  unfold tv
  have hpt : ∀ b, 2 * ((if p b then μ b else 0) - (if p b then ν b else 0)) - (μ b - ν b) ≤ |μ b - ν b| := by
    intro b
    split_ifs
    · linarith [le_abs_self (μ b - ν b)]
    · linarith [neg_abs_le (μ b - ν b)]
  have hs := sum_le_sum fun b (_ : b ∈ univ) => hpt b
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, h] at hs
  linarith

/-! ## Upper bound -/

/-- Some voter started at a single site is neither extinct nor fixed at the end. -/
def Bad {L : ℕ} (S : Fin L → Edge n) (m : Fin L → Mark) : Prop :=
  ∃ y, voterMap S m {y} ≠ ∅ ∧ voterMap S m {y} ≠ univ

instance {L : ℕ} (S : Fin L → Edge n) : DecidablePred (Bad S) := fun m => by
  unfold Bad
  infer_instance

theorem suppMap_eq_of_not_bad {L : ℕ} {S : Fin L → Edge n} {m : Fin L → Mark} {T T₁ : Finset (Fin n)}
    (hT : T.Nonempty) (hT₁ : T₁.Nonempty) (h : ¬ Bad S m) : suppMap S m T = suppMap S m T₁ := by
  ext y
  rw [← meets_singleton, ← meets_singleton, duality, duality]
  simp only [Bad, not_exists, not_and, not_not] at h
  by_cases hD : voterMap S m {y} = ∅
  · rw [hD]
    exact iff_of_false (fun ⟨x, _, hx⟩ => by simp at hx) (fun ⟨x, _, hx⟩ => by simp at hx)
  · rw [h y hD]
    have hu : ∀ A : Finset (Fin n), A.Nonempty → Meets A univ := fun A ⟨x, hx⟩ => ⟨x, hx, mem_univ x⟩
    exact iff_of_true (hu T hT) (hu T₁ hT₁)

theorem tv_suppKernel_le_bad {q : ℕ} (hq : 1 ≤ q) {L : ℕ} (S : Fin L → Edge n) {T T₁ : Finset (Fin n)}
    (hT : T.Nonempty) (hT₁ : T₁.Nonempty) :
    tv (suppKernel q S T) (suppKernel q S T₁) ≤ markEx q L (fun m => if Bad S m then 1 else 0) := by
  have e1 : suppKernel q S T = fun T' => markEx q L (fun m => if suppMap S m T = T' then 1 else 0) :=
    funext (suppKernel_apply q S T)
  have e2 : suppKernel q S T₁ = fun T' => markEx q L (fun m => if suppMap S m T₁ = T' then 1 else 0) :=
    funext (suppKernel_apply q S T₁)
  rw [e1, e2]
  refine (tv_pushforward_le hq _ _).trans (markEx_mono hq fun m => ?_)
  by_cases hb : Bad S m
  · simp only [hb, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hb, suppMap_eq_of_not_bad hT hT₁ hb, ↓reduceIte, le_refl]

theorem alphaAt_eq (q : ℕ) (hn : 1 ≤ n) {L : ℕ} (S : Fin L → Edge n) (y : Fin n) :
    alphaAt q S y = markEx q L (fun m => if voterMap S m {y} ≠ ∅ ∧ voterMap S m {y} ≠ univ then 1 else 0) := by
  have hne : (∅ : Finset (Fin n)) ≠ univ := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (univ_nonempty (α := Fin n)).ne_empty.symm
  have hpt : ∀ m : Fin L → Mark, (if voterMap S m {y} ≠ ∅ ∧ voterMap S m {y} ≠ univ then (1 : ℝ) else 0) =
      1 - (if voterMap S m {y} = ∅ then 1 else 0) - (if voterMap S m {y} = univ then 1 else 0) := by
    intro m
    by_cases h1 : voterMap S m {y} = ∅
    · simp [h1, hne]
    · by_cases h2 : voterMap S m {y} = univ <;> simp [h1, h2, hne.symm]
  unfold alphaAt
  rw [voterKernel_apply, voterKernel_apply]
  simp only [hpt]
  rw [markEx_sub, markEx_sub, markEx_one]

theorem markEx_bad_le {q : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) {L : ℕ} (S : Fin L → Edge n) :
    markEx q L (fun m => if Bad S m then 1 else 0) ≤ ∑ y, alphaAt q S y := by
  simp only [alphaAt_eq q hn S]
  rw [← markEx_sum_swap]
  refine markEx_mono hq fun m => ?_
  by_cases hb : Bad S m
  · simp only [hb, ↓reduceIte]
    obtain ⟨y, hy⟩ := hb
    have h := single_le_sum (f := fun y => if voterMap S m {y} ≠ ∅ ∧ voterMap S m {y} ≠ univ then (1 : ℝ)
      else 0) (fun y _ => by split_ifs <;> norm_num) (mem_univ y)
    refine le_trans (le_of_eq ?_) h
    simp [hy.1, hy.2]
  · simp only [hb, ↓reduceIte]
    exact sum_nonneg fun y _ => by split_ifs <;> norm_num

/-- Upper bound: `TV(k_S(T, ·), pihat) ≤ ∑_y α_y(S)` for nonempty `T`. -/
theorem tv_suppKernel_pihat_le {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) {L : ℕ} (S : Fin L → Edge n)
    {T : Finset (Fin n)} (hT : T.Nonempty) : tv (suppKernel q S T) (pihat q n) ≤ ∑ y, alphaAt q S y := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hstat : pihat q n = fun T' => ∑ T₁, pihat q n T₁ * suppKernel q S T₁ T' :=
    funext fun T' => (pihat_stationary q S T').symm
  rw [hstat]
  refine (tv_mixture_le _ _ _ (pihat_nonneg hq hn) (sum_pihat hq hn)).trans ?_
  calc ∑ T₁, pihat q n T₁ * tv (suppKernel q S T) (suppKernel q S T₁)
      ≤ ∑ T₁, pihat q n T₁ * markEx q L (fun m => if Bad S m then 1 else 0) := by
        refine sum_le_sum fun T₁ _ => ?_
        by_cases h : T₁ = ∅
        · simp [pihat, h]
        · exact mul_le_mul_of_nonneg_left (tv_suppKernel_le_bad hq1 S hT (nonempty_iff_ne_empty.2 h))
            (pihat_nonneg hq hn T₁)
    _ = markEx q L (fun m => if Bad S m then 1 else 0) := by rw [← sum_mul, sum_pihat hq hn, one_mul]
    _ ≤ ∑ y, alphaAt q S y := markEx_bad_le hq1 hn S

/-! ## Lower bound -/

/-- `q^{−2}`. -/
def wq (q : ℕ) : ℝ := 1 / (q : ℝ) ^ 2

theorem wq_pos {q : ℕ} (hq : 2 ≤ q) : 0 < wq q := by
  unfold wq
  have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  positivity

theorem wq_key {q : ℕ} (hq : 2 ≤ q) : (coefA q + coefB q) * wq q ^ 2 + coefB q = wq q := by
  rw [← coefP_eq]
  unfold coefP coefB wq
  have : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem gateD_martingale {q : ℕ} (hq : 2 ≤ q) (e : Edge n) (D : Finset (Fin n)) :
    ∑ mk, wt q mk * wq q ^ (gateD e mk D).card = wq q ^ D.card := by
  have hs := coefA_add_two_coefB q
  have hk := wq_key hq
  rw [Fin.sum_univ_three]
  simp only [gateD, card_setPair]
  rw [card_rest e D]
  generalize (rest e D).card = r
  by_cases h1 : e.1.1 ∈ D <;> by_cases h2 : e.1.2 ∈ D <;>
    simp [h1, h2, bits, voterOut, wt, pow_add]
  all_goals first
    | linear_combination (wq q ^ r * wq q * wq q) * hs
    | linear_combination (wq q ^ r) * hk
    | linear_combination (wq q ^ r) * hs

/-- `q^{−2|D|}` is a martingale of the voter model. -/
theorem voter_martingale {q : ℕ} (hq : 2 ≤ q) : ∀ {L : ℕ} (S : Fin L → Edge n) (D : Finset (Fin n)),
    markEx q L (fun m => wq q ^ (voterMap S m D).card) = wq q ^ D.card
  | 0, S, D => by simp [voterMap, markEx_const]
  | L + 1, S, D => by
    rw [markEx_succ]
    simp only [voterMap, Fin.cons_zero, Fin.cons_succ]
    simp only [voter_martingale hq (fun k => S k.succ)]
    exact gateD_martingale hq (S 0) D

theorem three_mul_wq_pow_le {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : (3 * (k : ℝ) + 1) * wq q ^ k ≤ 1 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (4 : ℝ) ^ k ≤ ((q : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (by norm_num) (by nlinarith) k
  have hb := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) k
  have hpos : (0 : ℝ) < ((q : ℝ) ^ 2) ^ k := by positivity
  unfold wq
  rw [div_pow, one_pow, mul_one_div, div_le_one hpos]
  norm_num at hb
  linarith

theorem g_bound_real {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (x : ℝ) (hx : 0 ≤ x)
    (h3 : (3 * (k : ℝ) + 1) * x ≤ 1) : 1 / (2 * (n : ℝ)) ≤ 1 - (k : ℝ) / n - x := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKN : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hN : (0 : ℝ) < n := by linarith
  have h1 : 0 ≤ ((k : ℝ) - 1) * x := mul_nonneg (by linarith) hx
  have hx4 : 4 * x ≤ 1 := by nlinarith only [h1, h3]
  have h2 : 0 ≤ ((n : ℝ) - k - 1) * (1 - 4 * x) := mul_nonneg (by linarith) (by linarith)
  have hmain : 0 ≤ (n : ℝ) - k - n * x - 1 / 2 := by nlinarith only [h1, h2, h3, hKN]
  have he : 1 - (k : ℝ) / n - x - 1 / (2 * n) = ((n : ℝ) - k - n * x - 1 / 2) / n := by
    field_simp
  have : 0 ≤ 1 - (k : ℝ) / n - x - 1 / (2 * n) := by rw [he]; exact div_nonneg hmain hN.le
  linarith

/-- `1 − k/n − q^{−2k} ≥ [D ∉ {∅, [n]}]/(2n) − q^{−2n}` with `k = |D|`. -/
theorem g_bound {q : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (D : Finset (Fin n)) :
    1 / (2 * (n : ℝ)) * (if D ≠ ∅ ∧ D ≠ univ then 1 else 0) - wq q ^ n ≤
      1 - 1 / (n : ℝ) * D.card - wq q ^ D.card := by
  have hW := (wq_pos hq).le
  have hWn : 0 ≤ wq q ^ n := pow_nonneg hW n
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  by_cases h1 : D = ∅
  · simp [h1, hWn]
  by_cases h2 : D = univ
  · simp only [h2, ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero, zero_sub, card_univ,
      Fintype.card_fin]
    rw [one_div_mul_cancel hN]
    linarith
  simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, mul_one]
  have hk : 1 ≤ D.card := card_pos.2 (nonempty_iff_ne_empty.2 h1)
  have hkn : D.card + 1 ≤ n := by
    have := card_lt_card (ssubset_univ_iff.2 h2)
    rw [card_univ, Fintype.card_fin] at this
    omega
  have := g_bound_real hk hkn (wq q ^ D.card) (pow_nonneg hW _) (three_mul_wq_pow_le hq D.card)
  rw [one_div_mul_eq_div]
  linarith

theorem mem_suppMap_singleton {L : ℕ} (S : Fin L → Edge n) (m : Fin L → Mark) (x y : Fin n) :
    y ∈ suppMap S m {x} ↔ x ∈ voterMap S m {y} := by
  rw [← meets_singleton, duality, meets_comm, meets_singleton]

theorem sum_not_mem (D : Finset (Fin n)) : ∑ x, (if x ∉ D then (1 : ℝ) else 0) = n - D.card := by
  have h : ∀ x, (if x ∉ D then (1 : ℝ) else 0) = 1 - if x ∈ D then 1 else 0 := by
    intro x; by_cases hx : x ∈ D <;> simp [hx]
  simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [sum_boole]
  simp

theorem sum_pihat_avoid {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (y : Fin n) :
    ∑ T, (if y ∉ T then pihat q n T else 0) ≤ wq q := by
  have hfil : univ.filter (fun T : Finset (Fin n) => y ∉ T) = (univ.erase y).powerset := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    constructor
    · intro hy x hx
      exact mem_erase.2 ⟨fun h => hy (h ▸ hx), mem_univ x⟩
    · intro h hy
      exact (mem_erase.1 (h hy)).1 rfl
  rw [← sum_filter, hfil]
  simp_rw [pihat_eq]
  rw [← sum_div, sum_sub_distrib, sum_ite_eq' _ (∅ : Finset (Fin n))]
  simp only [empty_mem_powerset, ↓reduceIte]
  have hpow := Finset.sum_pow_mul_eq_add_pow ((q : ℝ) ^ 2 - 1) 1 (univ.erase y)
  simp only [one_pow, mul_one, sub_add_cancel] at hpow
  have hc : (univ.erase y).card = n - 1 := by rw [card_erase_of_mem (mem_univ y), card_univ, Fintype.card_fin]
  have hrho : ∑ T ∈ (univ.erase y).powerset, rho q T = ((q : ℝ) ^ 2) ^ (n - 1) := by
    rw [← hc, ← hpow]; rfl
  rw [hrho]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hA : (1 : ℝ) ≤ ((q : ℝ) ^ 2) ^ (n - 1) := one_le_pow₀ (by nlinarith)
  have hZ : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ 2 * ((q : ℝ) ^ 2) ^ (n - 1) := by
    rw [← pow_succ', ← pow_mul]
    congr 1
    omega
  rw [hZ]
  unfold wq
  have hq2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

/-- Lower bound at one site: `α_y(S)/(2n) − q^{−2n} ≤ tauSupp q S`. -/
theorem alphaAt_le_tauSupp {q : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) {L : ℕ} (S : Fin L → Edge n) (y : Fin n) :
    alphaAt q S y / (2 * n) - wq q ^ n ≤ tauSupp q S := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set c := alphaAt q S y / (2 * n) - wq q ^ n with hc
  set P : Fin n → ℝ := fun x => markEx q L (fun m => if x ∉ voterMap S m {y} then 1 else 0) with hP
  set E1 := markEx q L (fun m => ((voterMap S m {y}).card : ℝ)) with hE1
  have hsumP : ∑ x, P x = n - E1 := by
    simp only [hP]
    rw [← markEx_sum_swap]
    simp only [sum_not_mem]
    rw [markEx_sub, markEx_const]
  have hmart := voter_martingale hq S {y}
  rw [card_singleton, pow_one] at hmart
  have hg := markEx_mono hq1 (fun m => g_bound hq hn (voterMap S m {y}))
  rw [markEx_sub, markEx_sub, markEx_sub, markEx_const, markEx_const, markEx_const_mul, markEx_const_mul,
    ← alphaAt_eq q hn1, hmart, ← hE1] at hg
  -- some site `x` does at least as well as the average
  obtain ⟨x, -, hx⟩ : ∃ x ∈ (univ : Finset (Fin n)), c ≤ P x - wq q := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hlt := sum_lt_sum_of_nonempty univ_nonempty hcon
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sub_distrib, hsumP, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hlt
    have : (n : ℝ) * c ≤ n * (1 - 1 / n * E1 - wq q) := by
      have hα : alphaAt q S y / (2 * n) = 1 / (2 * n) * alphaAt q S y := by ring
      have : c ≤ 1 - 1 / n * E1 - wq q := by rw [hc, hα]; linarith
      exact mul_le_mul_of_nonneg_left this hN.le
    have he : (n : ℝ) * (1 - 1 / n * E1 - wq q) = n - E1 - n * wq q := by field_simp
    linarith
  -- the support chain from `{x}` misses `y` with probability `P x`
  have hrow : ∑ T', suppKernel q S {x} T' = ∑ T', pihat q n T' := by
    have h := suppKernel_sum q S {x} (fun _ => 1)
    simp only [mul_one, markEx_one] at h
    rw [h, sum_pihat hq hn1]
  have hmiss : ∑ T', (if y ∉ T' then suppKernel q S {x} T' else 0) = P x := by
    have h := suppKernel_sum q S {x} (fun T' => if y ∉ T' then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h, hP]
    simp only [mem_suppMap_singleton]
  have htv := sub_le_tv (suppKernel q S {x}) (pihat q n) hrow (fun T' => y ∉ T')
  rw [hmiss] at htv
  have hav := sum_pihat_avoid hq hn1 y
  have hle : tv (suppKernel q S {x}) (pihat q n) ≤ tauSupp q S :=
    le_ciSup (f := fun T : {T : Finset (Fin n) // T.Nonempty} => tv (suppKernel q S T.1) (pihat q n))
      (Finite.bddAbove_range _) ⟨{x}, singleton_nonempty x⟩
  linarith

end Graphical

open Graphical

/-- Theorem 2 for the support chain: `α(S)/(2n) − q^{−2n} ≤ tauSupp q S ≤ ∑_y α_y(S) ≤ n α(S)`. -/
theorem theorem2_supp {n q L : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (S : Fin L → Edge n) :
    alpha q S / (2 * n) - 1 / (q : ℝ) ^ (2 * n) ≤ tauSupp q S ∧
    tauSupp q S ≤ ∑ y, alphaAt q S y ∧
    ∑ y, alphaAt q S y ≤ n * alpha q S := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hN : (0 : ℝ) < 2 * n := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · have hW : 1 / (q : ℝ) ^ (2 * n) = wq q ^ n := by
      unfold wq
      rw [div_pow, one_pow, ← pow_mul]
    rw [hW]
    have hα : alpha q S ≤ 2 * n * (tauSupp q S + wq q ^ n) := by
      refine ciSup_le fun y => ?_
      have h := alphaAt_le_tauSupp hq hn S y
      rw [div_sub' (ne_of_gt hN), div_le_iff₀ hN] at h
      linarith
    rw [div_sub' (ne_of_gt hN), div_le_iff₀ hN]
    linarith
  · have : Nonempty {T : Finset (Fin n) // T.Nonempty} := ⟨⟨univ, univ_nonempty⟩⟩
    exact ciSup_le fun T => tv_suppKernel_pihat_le hq hn1 S T.2
  · calc ∑ y, alphaAt q S y ≤ ∑ _y : Fin n, alpha q S :=
          sum_le_sum fun y _ => le_ciSup (Finite.bddAbove_range _) y
      _ = n * alpha q S := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end StrongDesign
