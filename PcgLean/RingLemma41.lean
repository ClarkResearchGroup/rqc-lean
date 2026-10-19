import PcgLean.RingChainDefs
import PcgLean.RingSetup
open Real
noncomputable section
namespace PCG

section General
set_option linter.unusedSectionVars false

variable {Ω α α' : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']

/-- Pushing forward along `e ∘ F` with `e` injective: mass at `e a` is the mass of `F = a`. -/
lemma push_inj_apply (F : Ω → α) (e : α → α') (he : Function.Injective e) (μ : Ω → ℝ) (a : α) :
    push (fun ω => e (F ω)) μ (e a) = push F μ a := by
  unfold push
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [he.eq_iff]

/-- Mass outside the range of `e` vanishes. -/
lemma push_inj_notrange (F : Ω → α) (e : α → α') (μ : Ω → ℝ) (b : α') (hb : b ∉ Set.range e) :
    push (fun ω => e (F ω)) μ b = 0 := by
  unfold push
  refine Finset.sum_eq_zero fun ω _ => ?_
  have : e (F ω) ≠ b := fun h => hb ⟨F ω, h⟩
  simp [this]

/-- Conditional KL is unchanged when the conditioning variable is re-encoded injectively. -/
lemma condKL_inj (μ : Ω → ℝ) (Y : Ω → Bool) (F : Ω → α) (e : α → α') (he : Function.Injective e)
    (ρ' : α' → ℝ) :
    condKL μ Y (fun ω => e (F ω)) ρ' = condKL μ Y F (fun a => ρ' (e a)) := by
  unfold condKL
  have he2 : Function.Injective (fun p : α × Bool => (e p.1, p.2)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [he h.1, h.2]
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro b hb
    rw [push_inj_notrange F e μ b hb]; simp
  · intro a
    have h1 := push_inj_apply F e he μ a
    have h2 := push_inj_apply (fun ω => (F ω, Y ω)) (fun p : α × Bool => (e p.1, p.2)) he2 μ (a, true)
    simp only at h2
    rw [h1, h2]

/-- Conditional KL against a constant reference is at most `log (1 / min r (1-r))`. -/
lemma condKL_le_L {μ : Ω → ℝ} (hμ : IsLaw μ) (Y : Ω → Bool) (F : Ω → α) {r : ℝ}
    (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    condKL μ Y F (fun _ => r) ≤ log (1 / min r (1 - r)) := by
  have hm := isLaw_push F hμ
  have hp := isLaw_push (fun ω => (F ω, Y ω)) hμ
  unfold condKL
  calc ∑ a, push F μ a * klb (push (fun ω => (F ω, Y ω)) μ (a, true) / push F μ a) r
      ≤ ∑ a, push F μ a * log (1 / min r (1 - r)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine mul_le_mul_of_nonneg_left (klb_le_log_inv_min ⟨div_nonneg (hp.1 _) (hm.1 a), ?_⟩ hr)
          (hm.1 a)
        rcases (hm.1 a).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [div_le_one h]; exact push_pair_le hμ F Y a
    _ = log (1 / min r (1 - r)) := by rw [← Finset.sum_mul, hm.2, one_mul]

end General

/-- Splitting a sum over `range (2k)` into pairs. -/
lemma sum_range_two_mul (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), f j = ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ _ k]
    ring


section Ring

variable {k : ℕ}

lemma preN_eq_pre (x : Cfg k) (j : Fin (2 * k)) : preN x j.val = pre j x := by
  funext i
  have := i.isLt; have := j.isLt
  have h : (i : ℕ) < 2 * k := by omega
  simp [preN, xAt, pre, h]

lemma xAt_fin (x : Cfg k) (j : Fin (2 * k)) : xAt x j.val = x j := by
  simp [xAt]

lemma preN_succ (x : Cfg k) (n : ℕ) :
    preN x (n + 1) = (ck_split n).symm (preN x n, xAt x n) := by
  funext m
  refine Fin.lastCases ?_ (fun i => ?_) m
  · simp [ck_split, preN]
  · simp [ck_split, preN]

lemma ee_fin (q : ℝ) (μ : Cfg k → ℝ) (j : Fin (2 * k)) :
    condKL μ (fun x => x j) (pre j) (fun _ => xs q) = ee q μ j.val := by
  unfold ee
  have h1 : (fun x : Cfg k => x j) = fun x => xAt x j.val := by funext x; rw [xAt_fin]
  have h2 : (pre j : Cfg k → Fin j.val → Bool) = fun x => preN x j.val := by
    funext x; rw [preN_eq_pre]
  rw [h1, h2]

lemma KL_ring_chain {q : ℝ} (hq : 2 ≤ q) {μ : Cfg k → ℝ} (hμ : IsLaw μ) :
    KL μ (piRing q k) = ∑ j ∈ Finset.range (2 * k), ee q μ j := by
  have h := KL_prod_chain (n := 2 * k) hμ (ck_xs_mem hq)
  unfold piRing
  rw [h, ← Fin.sum_univ_eq_sum_range (fun j => ee q μ j) (2 * k)]
  exact Finset.sum_congr rfl fun j _ => ee_fin q μ j

lemma ee_succ (q : ℝ) (μ : Cfg k → ℝ) (i : ℕ) :
    ee q μ (2 * i + 1) = condKL μ (fun x => xAt x (2 * i + 1))
      (fun x => (preN x (2 * i), xAt x (2 * i))) (fun _ => xs q) := by
  unfold ee
  have h : (fun x : Cfg k => preN x (2 * i + 1))
      = fun x => (ck_split (2 * i)).symm (preN x (2 * i), xAt x (2 * i)) := by
    funext x; exact preN_succ x (2 * i)
  rw [h]
  exact condKL_inj μ _ _ _ (ck_split (2 * i)).symm.injective _

lemma pair_eq {q : ℝ} (hq : 2 ≤ q) {μ : Cfg k → ℝ} (hμ : IsLaw μ) (i : ℕ) :
    ee q μ (2 * i) + ee q μ (2 * i + 1) = cc q μ (2 * i) + bb q μ i := by
  rw [ee_succ]
  exact condKL_pair_chain hq hμ (fun x => preN x (2 * i)) (fun x => xAt x (2 * i))
    (fun x => xAt x (2 * i + 1))

theorem cc_nonneg {q : ℝ} (hq : 2 ≤ q) {k : ℕ} {μ : Cfg k → ℝ} (hμ : IsLaw μ) (j : ℕ) :
    0 ≤ cc q μ j :=
  condKL_nonneg hμ _ _ (fun _ => ck_beta_mem hq)

theorem bb_nonneg {q : ℝ} (hq : 2 ≤ q) {k : ℕ} {μ : Cfg k → ℝ} (hμ : IsLaw μ) (i : ℕ) :
    0 ≤ bb q μ i :=
  condKL_nonneg hμ _ _ (fun a => ck_Kp_mem hq a.2)

theorem lemma41_i {q : ℝ} (hq : 2 ≤ q) {k : ℕ} {μ : Cfg k → ℝ} (hμ : IsLaw μ) :
    KL μ (piRing q k) = ∑ i ∈ Finset.range k, (cc q μ (2 * i) + bb q μ i) := by
  rw [KL_ring_chain hq hμ, sum_range_two_mul]
  exact Finset.sum_congr rfl fun i _ => pair_eq hq hμ i

lemma wall_fin (ν : (Fin k → Bool) → ℝ) (ρ : ℝ) (i : Fin k) :
    condKL ν (fun w => w i) (pre i) (fun _ => ρ)
      = condKL ν (fun w => wAt w i.val) (fun w => preW w i.val) (fun _ => ρ) := by
  have h1 : (fun w : Fin k → Bool => w i) = fun w => wAt w i.val := by
    funext w; simp [wAt]
  have h2 : (pre i : (Fin k → Bool) → Fin i.val → Bool) = fun w => preW w i.val := by
    funext w m
    have := m.isLt; have := i.isLt
    have h : (m : ℕ) < k := by omega
    simp [preW, wAt, pre, h]
  rw [h1, h2]

lemma KL_wall_chain {q : ℝ} (hq : 2 ≤ q) {ν : (Fin k → Bool) → ℝ} (hν : IsLaw ν) :
    KL ν (rhoW q k)
      = ∑ i ∈ Finset.range k, condKL ν (fun w => wAt w i) (fun w => preW w i) (fun _ => beta q) := by
  have h := KL_prod_chain (n := k) hν (ck_beta_mem hq)
  unfold rhoW
  rw [h, ← Fin.sum_univ_eq_sum_range
    (fun i => condKL ν (fun w => wAt w i) (fun w => preW w i) (fun _ => beta q)) k]
  exact Finset.sum_congr rfl fun i _ => wall_fin ν (beta q) i

theorem lemma41_ii_eq {q : ℝ} (hq : 2 ≤ q) {k : ℕ} {μ : Cfg k → ℝ} (hμ : IsLaw μ) :
    KL (push wallW μ) (rhoW q k) = ∑ i ∈ Finset.range k, aa q μ i :=
  KL_wall_chain hq (isLaw_push _ hμ)

theorem lemma41_ii_le {q : ℝ} (hq : 2 ≤ q) {k : ℕ} {μ : Cfg k → ℝ} (hμ : IsLaw μ) {i : ℕ}
    (hi : i < k) : aa q μ i ≤ cc q μ (2 * i) := by
  have hY : (fun w : Fin k → Bool => wAt w i) ∘ wallW = fun x => dAt x (2 * i) := by
    funext x
    have h1 : 2 * i < 2 * k := by omega
    have h2 : 2 * i + 1 < 2 * k := by omega
    simp [wAt, wallW, dAt, xAt, hi, h1, h2]
  have h : aa q μ i = condKL μ (fun x => dAt x (2 * i)) (fun x => preW (wallW x) i)
      (fun _ => beta q) := by
    unfold aa
    rw [condKL_push, hY]
    rfl
  rw [h]
  unfold cc
  refine condKL_mono hμ _ (fun x => preW (wallW x) i) (fun x => preN x (2 * i))
    (fun y m => xor (y ⟨2 * m.val, by have := m.isLt; omega⟩)
      (y ⟨2 * m.val + 1, by have := m.isLt; omega⟩)) ?_ (ck_beta_mem hq)
  intro x
  funext m
  have := m.isLt
  have h1 : (m : ℕ) < k := by omega
  have h2 : 2 * (m : ℕ) < 2 * k := by omega
  have h3 : 2 * (m : ℕ) + 1 < 2 * k := by omega
  have h4 : 2 * (m : ℕ) < 2 * i := by omega
  have h5 : 2 * (m : ℕ) + 1 < 2 * i := by omega
  simp [preW, wAt, wallW, preN, xAt, h1, h2, h3]

lemma wall'_le_cc {q : ℝ} (hq : 2 ≤ q) {k : ℕ} {μ : Cfg k → ℝ} (hμ : IsLaw μ) {i : ℕ}
    (hi : i + 1 < k) :
    condKL (push wallW' μ) (fun w => wAt w i) (fun w => preW w i) (fun _ => beta q)
      ≤ cc q μ (2 * i + 1) := by
  have hik : i < k := by omega
  have hY : (fun w : Fin k → Bool => wAt w i) ∘ wallW' = fun x => dAt x (2 * i + 1) := by
    funext x
    have h1 : 2 * i + 1 < 2 * k := by omega
    have h2 : 2 * i + 1 + 1 < 2 * k := by omega
    have h3 : (2 * i + 2) % (2 * k) = 2 * i + 2 := Nat.mod_eq_of_lt (by omega)
    simp [wAt, wallW', dAt, xAt, hik, h1, h2, h3]
  have h : condKL (push wallW' μ) (fun w => wAt w i) (fun w => preW w i) (fun _ => beta q)
      = condKL μ (fun x => dAt x (2 * i + 1)) (fun x => preW (wallW' x) i) (fun _ => beta q) := by
    rw [condKL_push, hY]
    rfl
  rw [h]
  unfold cc
  refine condKL_mono hμ _ (fun x => preW (wallW' x) i) (fun x => preN x (2 * i + 1))
    (fun y m => xor (y ⟨2 * m.val + 1, by have := m.isLt; omega⟩)
      (y ⟨2 * m.val + 2, by have := m.isLt; omega⟩)) ?_ (ck_beta_mem hq)
  intro x
  funext m
  have := m.isLt
  have h1 : (m : ℕ) < k := by omega
  have h2 : 2 * (m : ℕ) + 1 < 2 * k := by omega
  have h3 : 2 * (m : ℕ) + 2 < 2 * k := by omega
  have h4 : 2 * (m : ℕ) + 1 < 2 * i + 1 := by omega
  have h5 : 2 * (m : ℕ) + 2 < 2 * i + 1 := by omega
  have h6 : (2 * (m : ℕ) + 2) % (2 * k) = 2 * (m : ℕ) + 2 := Nat.mod_eq_of_lt h3
  simp [preW, wAt, wallW', preN, xAt, h1, h2, h3, h6]

theorem lemma41_iii {q : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 2 ≤ k) {μ : Cfg k → ℝ} (hμ : IsLaw μ) :
    KL (push wallW' μ) (rhoW q k) ≤ ∑ i ∈ Finset.range (k - 1), cc q μ (2 * i + 1) + Lbeta q := by
  rw [KL_wall_chain hq (isLaw_push _ hμ)]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ, Nat.add_sub_cancel]
  refine add_le_add (Finset.sum_le_sum fun i hi => ?_) ?_
  · exact wall'_le_cc hq hμ (by have := Finset.mem_range.1 hi; omega)
  · exact condKL_le_L (isLaw_push _ hμ) _ _ (ck_beta_mem hq)

end Ring

end PCG
