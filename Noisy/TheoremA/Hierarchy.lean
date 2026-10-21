import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# NoisyA/Hierarchy: the moment hierarchy of Theorem A, Euler form (`moment_theorem.tex` §1.3, Lemma 9(1)–(3))

The hierarchy `ṁ_n = v 𝖠_n(m) + γ 𝖡_n(m)`, `m_n(0) = 1`, with
`𝖠_n(m) = (n/2) ∑_{j=1}^{n-1} m_j m_{n-j}` and `𝖡_n(m) = -n (m_n - m_{n-1})`,
is used here in its **Euler form** with unit step,
`m(t+1) = m(t) + v 𝖠(m(t)) + γ 𝖡(m(t))` (`eul v γ t n`), the object that the chain is compared with
in the proof of Proposition 11 (see `writeups/noisy/thmA_formal_plan.md`, Decision 2).

* `hA`, `hB`, `eulStep`, `eul`; `eul_zero`, `eul_one`: `m_0 = m_1 = 1` for all `t`;
* `eul_basic` (Lemma 9(1), Euler form): if `γ W ≤ 1`, then `1 ≤ m_n(t)` and `m_n(t) ≤ m_{n+1}(t)` for indices `≤ W`;
* `eul_le_stat` (Lemma 9(3), Euler form, geometric): if `θ₀ v ≤ 2γ`, then
  `m_n(t) ≤ (1 + 1/θ₀)^{n-1} Cat_{n-1}` for all `t`;
* `eul_le_noiseless` (Lemma 9(2), Euler form, geometric): `m_n(t) ≤ Cat_{n-1} (1 + v)^{n t}`, hence
  `m_n(t) ≤ 4^{n-1} e^{n T}` when `v t ≤ T` (`eul_le_noiseless_exp`).

The geometric form (rather than mere boundedness) is what Lemma 12 needs for the supports.
-/

open Finset

noncomputable section

namespace NoisyA

/-- `𝖠_n(m) = (n/2) ∑_{j=1}^{n-1} m_j m_{n-j}`, written with `j = i + 1`, `i < n - 1` -/
def hA (m : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ) / 2 * ∑ i ∈ range (n - 1), m (i + 1) * m (n - 1 - i)

/-- `𝖡_n(m) = -n (m_n - m_{n-1})` (for `n = 0` this is `0`) -/
def hB (m : ℕ → ℝ) (n : ℕ) : ℝ := -(n : ℝ) * (m n - m (n - 1))

/-- one Euler step of the hierarchy with rates `(v, γ)` -/
def eulStep (v γ : ℝ) (m : ℕ → ℝ) (n : ℕ) : ℝ := m n + v * hA m n + γ * hB m n

/-- the Euler scheme `m(t+1) = m(t) + v 𝖠(m(t)) + γ 𝖡(m(t))`, `m(0) ≡ 1` -/
def eul (v γ : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | t + 1 => eulStep v γ (eul v γ t)

theorem eul_succ (v γ : ℝ) (t n : ℕ) : eul v γ (t + 1) n = eulStep v γ (eul v γ t) n := rfl

theorem hA_zero (m : ℕ → ℝ) : hA m 0 = 0 := by simp [hA]

theorem hA_one (m : ℕ → ℝ) : hA m 1 = 0 := by simp [hA]

theorem hB_zero (m : ℕ → ℝ) : hB m 0 = 0 := by simp [hB]

/-- the update in the form `(1 - γn) m_n + γ n m_{n-1} + v 𝖠_n` -/
theorem eulStep_eq (v γ : ℝ) (m : ℕ → ℝ) (n : ℕ) :
    eulStep v γ m n = (1 - γ * n) * m n + γ * n * m (n - 1) + v * hA m n := by
  unfold eulStep hB; ring

theorem eul_zero (v γ : ℝ) (t : ℕ) : eul v γ t 0 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [eul_succ, eulStep, hA_zero, hB_zero, ih]; ring

theorem eul_one (v γ : ℝ) (t : ℕ) : eul v γ t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [eul_succ, eulStep, hA_one, hB]
    simp only [Nat.sub_self, eul_zero, ih]; ring

/-! ## Elementary properties of `𝖠` -/

theorem hA_nonneg {m : ℕ → ℝ} {n : ℕ} (hm : ∀ j, 1 ≤ j → j < n → 0 ≤ m j) : 0 ≤ hA m n := by
  unfold hA
  refine mul_nonneg (by positivity) (sum_nonneg fun i hi => ?_)
  rw [mem_range] at hi
  exact mul_nonneg (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega))

theorem hA_mono {m m' : ℕ → ℝ} {n : ℕ} (hm : ∀ j, 1 ≤ j → j < n → 0 ≤ m j)
    (hmm : ∀ j, 1 ≤ j → j < n → m j ≤ m' j) : hA m n ≤ hA m' n := by
  unfold hA
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [mem_range] at hi
  exact mul_le_mul (hmm _ (by omega) (by omega)) (hmm _ (by omega) (by omega))
    (hm _ (by omega) (by omega)) ((hm _ (by omega) (by omega)).trans (hmm _ (by omega) (by omega)))

/-- `𝖠_n ≤ 𝖠_{n+1}` for a nonnegative sequence that is nondecreasing on `[1, n]` -/
theorem hA_le_succ {m : ℕ → ℝ} {n : ℕ} (hm : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ m j)
    (hmono : ∀ j, 1 ≤ j → j < n → m j ≤ m (j + 1)) : hA m n ≤ hA m (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hA]
  unfold hA
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [sum_range_succ (fun i => m (i + 1) * m (k + 1 - i)) k]
  have hS : ∑ i ∈ range k, m (i + 1) * m (k - i) ≤ ∑ i ∈ range k, m (i + 1) * m (k + 1 - i) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    have h1 : m (k - i) ≤ m (k - i + 1) := hmono _ (by omega) (by omega)
    rw [show k + 1 - i = k - i + 1 by omega]
    exact mul_le_mul_of_nonneg_left h1 (hm _ (by omega) (by omega))
  have hS0 : 0 ≤ ∑ i ∈ range k, m (i + 1) * m (k - i) :=
    sum_nonneg fun i hi => by
      rw [mem_range] at hi
      exact mul_nonneg (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega))
  have hlast : 0 ≤ m (k + 1) * m (k + 1 - k) := by
    rw [show k + 1 - k = 1 by omega]
    exact mul_nonneg (hm _ (by omega) le_rfl) (hm _ le_rfl (by omega))
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-! ## Lemma 9(1), Euler form: positivity and monotonicity in `n` -/

/-- **Lemma 9(1), Euler form.** If `v, γ ≥ 0` and `γ W ≤ 1`, then for every `t`:
`1 ≤ m_n(t)` for `n ≤ W`, and `m_n(t) ≤ m_{n+1}(t)` for `n + 1 ≤ W`. -/
theorem eul_basic {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} (hW : γ * W ≤ 1) (t : ℕ) :
    (∀ n ≤ W, 1 ≤ eul v γ t n) ∧ (∀ n, n + 1 ≤ W → eul v γ t n ≤ eul v γ t (n + 1)) := by
  induction t with
  | zero => exact ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  | succ t ih =>
    obtain ⟨hge, hmono⟩ := ih
    set m := eul v γ t with hm
    have hγn : ∀ n ≤ W, 0 ≤ 1 - γ * n := fun n hn => by
      have : γ * n ≤ γ * W := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hγ
      linarith
    -- `m_n - m_{n-1} ≥ 0` for `n ≤ W`
    have hdiff : ∀ n ≤ W, 0 ≤ m n - m (n - 1) := fun n hn => by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have := hmono (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega] at this
        linarith
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [eul_succ, eulStep_eq]
      have h1 := hge n hn
      have h2 := hge (n - 1) (by omega)
      have hA0 : 0 ≤ hA m n := hA_nonneg fun j hj1 hj2 => by linarith [hge j (by omega)]
      have hg := hγn n hn
      have hγn0 : 0 ≤ γ * n := by positivity
      nlinarith [mul_nonneg hv hA0, mul_le_mul_of_nonneg_left h1 hg, mul_le_mul_of_nonneg_left h2 hγn0]
    · rw [eul_succ, eul_succ, eulStep_eq, eulStep_eq]
      have hA1 : hA m n ≤ hA m (n + 1) :=
        hA_le_succ (fun j hj1 hj2 => by linarith [hge j (by omega)])
          (fun j hj1 hj2 => hmono j (by omega))
      have hd1 := hmono n hn
      have hd0 := hdiff n (by omega)
      have hg := hγn (n + 1) hn
      simp only [Nat.add_sub_cancel]
      push_cast at hg ⊢
      have e : (1 - γ * (n + 1)) * m (n + 1) + γ * (n + 1) * m n + v * hA m (n + 1)
          - ((1 - γ * n) * m n + γ * n * m (n - 1) + v * hA m n)
          = (1 - γ * (n + 1)) * (m (n + 1) - m n) + γ * n * (m n - m (n - 1))
            + v * (hA m (n + 1) - hA m n) := by ring
      have hγn0 : 0 ≤ γ * n := by positivity
      nlinarith [mul_nonneg hg (sub_nonneg.mpr hd1), mul_nonneg hγn0 hd0, mul_nonneg hv (sub_nonneg.mpr hA1)]

theorem eul_nonneg {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} (hW : γ * W ≤ 1) (t : ℕ) {n : ℕ}
    (hn : n ≤ W) : 0 ≤ eul v γ t n :=
  zero_le_one.trans ((eul_basic hv hγ hW t).1 n hn)

/-- `𝖡_n(m(t)) ≤ 0` (monotonicity in `n`) -/
theorem hB_eul_nonpos {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} (hW : γ * W ≤ 1) (t : ℕ) {n : ℕ}
    (hn : n ≤ W) : hB (eul v γ t) n ≤ 0 := by
  unfold hB
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have := (eul_basic hv hγ hW t).2 (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-! ## Catalan supersolutions -/

theorem one_le_catalan (n : ℕ) : 1 ≤ catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [catalan_succ]
    calc 1 ≤ catalan (0 : Fin n.succ) * catalan (n - (0 : Fin n.succ)) := by
          simp only [Fin.val_zero, catalan_zero, Nat.sub_zero, one_mul]; exact ih
      _ ≤ ∑ i : Fin n.succ, catalan i * catalan (n - i) :=
          Finset.single_le_sum (f := fun i : Fin n.succ => catalan i * catalan (n - i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem catalan_le_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [catalan_succ]
  calc catalan n = catalan (0 : Fin n.succ) * catalan (n - (0 : Fin n.succ)) := by simp
    _ ≤ ∑ i : Fin n.succ, catalan i * catalan (n - i) :=
        Finset.single_le_sum (f := fun i : Fin n.succ => catalan i * catalan (n - i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

/-- the Catalan convolution in the form used by `𝖠`, with weights `a^i b^{k-i}` folded into `c^k` -/
theorem sum_catalan_pow (c : ℝ) (k : ℕ) :
    ∑ i ∈ range (k + 1), (c ^ i * catalan i) * (c ^ (k - i) * catalan (k - i)) = c ^ k * catalan (k + 1) := by
  rw [catalan_succ, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.2
  push_cast
  rw [show c ^ k = c ^ (i : ℕ) * c ^ (k - i) by rw [← pow_add, Nat.add_sub_cancel' hi]]
  ring

/-- the stationary supersolution `S_n = ρ^{n-1} Cat_{n-1}` -/
def statSup (ρ : ℝ) (n : ℕ) : ℝ := ρ ^ (n - 1) * catalan (n - 1)

theorem hA_statSup (ρ : ℝ) (k : ℕ) : hA (statSup ρ) (k + 2) = ((k : ℝ) + 2) / 2 * (ρ ^ k * catalan (k + 1)) := by
  unfold hA statSup
  rw [← sum_catalan_pow ρ k, show k + 2 - 1 = k + 1 by omega]
  push_cast
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show k + 1 - i - 1 = k - i by omega]

theorem one_le_statSup {ρ : ℝ} (hρ : 1 ≤ ρ) (n : ℕ) : 1 ≤ statSup ρ n := by
  unfold statSup
  have h1 : (1 : ℝ) ≤ catalan (n - 1) := by exact_mod_cast one_le_catalan _
  have h2 : (1 : ℝ) ≤ ρ ^ (n - 1) := one_le_pow₀ hρ
  nlinarith

/-- the supersolution inequality `v 𝖠_n(S) ≤ γ n (S_n − S_{n−1})` for `θ₀ v ≤ 2γ`, `ρ = 1 + 1/θ₀` -/
theorem statSup_super {v γ θ₀ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hθ : 0 < θ₀) (hvγ : θ₀ * v ≤ 2 * γ) (n : ℕ) :
    v * hA (statSup (1 + 1 / θ₀)) n ≤ γ * n * (statSup (1 + 1 / θ₀) n - statSup (1 + 1 / θ₀) (n - 1)) := by
  set ρ := 1 + 1 / θ₀ with hρ
  match n with
  | 0 => simp [hA_zero]
  | 1 => simp [hA_one, statSup]
  | k + 2 =>
    rw [hA_statSup]
    have hθ' : 0 < 1 / θ₀ := by positivity
    have hρ1 : 1 ≤ ρ := by rw [hρ]; linarith
    have hc : (catalan k : ℝ) ≤ catalan (k + 1) := by exact_mod_cast catalan_le_succ k
    have hc0 : (0 : ℝ) ≤ catalan k := Nat.cast_nonneg _
    have hpk : 0 < ρ ^ k := pow_pos (by linarith) k
    have hdiff : statSup ρ (k + 2) - statSup ρ (k + 2 - 1) ≥ ρ ^ k * catalan (k + 1) / θ₀ := by
      unfold statSup
      rw [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ]
      have : ρ ^ k * ρ * catalan (k + 1) - ρ ^ k * catalan k
          = ρ ^ k * catalan (k + 1) / θ₀ + ρ ^ k * (catalan (k + 1) - catalan k) := by
        rw [hρ]; field_simp; ring
      rw [this]
      have := mul_nonneg hpk.le (sub_nonneg.mpr hc)
      linarith
    have hX : 0 ≤ ρ ^ k * catalan (k + 1) := by positivity
    -- `v (k+2)/2 X ≤ γ (k+2) X / θ₀ ≤ γ (k+2) (S − S)`
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have step1 : v * (((k : ℝ) + 2) / 2 * (ρ ^ k * catalan (k + 1)))
        ≤ γ * ((k : ℝ) + 2) * (ρ ^ k * catalan (k + 1) / θ₀) := by
      have hv' : v ≤ 2 * γ / θ₀ := by rw [le_div_iff₀ hθ]; linarith
      have := mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ ((k : ℝ) + 2) / 2 * (ρ ^ k * catalan (k + 1)))
      calc _ ≤ 2 * γ / θ₀ * (((k : ℝ) + 2) / 2 * (ρ ^ k * catalan (k + 1))) := this
        _ = γ * ((k : ℝ) + 2) * (ρ ^ k * catalan (k + 1) / θ₀) := by field_simp
    push_cast
    calc _ ≤ γ * ((k : ℝ) + 2) * (ρ ^ k * catalan (k + 1) / θ₀) := step1
      _ ≤ γ * ((k : ℝ) + 2) * (statSup ρ (k + 2) - statSup ρ (k + 2 - 1)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)

/-! ## Lemma 9(3), Euler form: uniform-in-time geometric bound for `θ ≥ θ₀` -/

/-- **Lemma 9(3), Euler form.** If `v, γ ≥ 0`, `θ₀ > 0`, `θ₀ v ≤ 2γ` (i.e. `θ ≥ θ₀`) and `γ W ≤ 1`, then
`m_n(t) ≤ (1 + 1/θ₀)^{n-1} Cat_{n-1}` for all `t` and `n ≤ W`. -/
theorem eul_le_stat {v γ θ₀ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) (hθ : 0 < θ₀) (hvγ : θ₀ * v ≤ 2 * γ) {W : ℕ}
    (hW : γ * W ≤ 1) (t : ℕ) : ∀ n ≤ W, eul v γ t n ≤ statSup (1 + 1 / θ₀) n := by
  have hθ' : 0 < 1 / θ₀ := by positivity
  have hρ1 : 1 ≤ 1 + 1 / θ₀ := by linarith
  induction t with
  | zero => exact fun n _ => one_le_statSup hρ1 n
  | succ t ih =>
    intro n hn
    set m := eul v γ t
    set S := statSup (1 + 1 / θ₀)
    rw [eul_succ, eulStep_eq]
    have hg : 0 ≤ 1 - γ * n := by
      have : γ * n ≤ γ * W := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hγ
      linarith
    have hγn0 : 0 ≤ γ * n := by positivity
    have h1 := ih n hn
    have h2 := ih (n - 1) (by omega)
    have hA' : hA m n ≤ hA S n :=
      hA_mono (fun j hj1 hj2 => eul_nonneg hv hγ hW t (by omega)) (fun j hj1 hj2 => ih j (by omega))
    have hsup := statSup_super hv hγ hθ hvγ n
    nlinarith [mul_le_mul_of_nonneg_left h1 hg, mul_le_mul_of_nonneg_left h2 hγn0,
      mul_le_mul_of_nonneg_left hA' hv]

/-! ## Lemma 9(2), Euler form: geometric bound on bounded `v t` -/

/-- the noiseless supersolution at time `t`: `Cat_{n-1} (1 + v)^{n t}` -/
def noiseSup (v : ℝ) (t n : ℕ) : ℝ := catalan (n - 1) * (1 + v) ^ (n * t)

theorem hA_noiseSup (v : ℝ) (t k : ℕ) :
    hA (noiseSup v t) (k + 2) = ((k : ℝ) + 2) / 2 * ((1 + v) ^ ((k + 2) * t) * catalan (k + 1)) := by
  unfold hA noiseSup
  push_cast
  congr 1
  have key := sum_catalan_pow 1 k
  simp only [one_pow, one_mul] at key
  rw [← key, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show k + 1 - i - 1 = k - i by omega,
    show (k + 2) * t = (i + 1) * t + (k + 1 - i) * t by
      rw [← add_mul]; congr 1; omega, pow_add]
  ring

/-- **Lemma 9(2), Euler form.** If `v, γ ≥ 0` and `γ W ≤ 1`, then `m_n(t) ≤ Cat_{n-1} (1 + v)^{n t}` for `n ≤ W`. -/
theorem eul_le_noiseless {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} (hW : γ * W ≤ 1) (t : ℕ) :
    ∀ n ≤ W, eul v γ t n ≤ noiseSup v t n := by
  induction t with
  | zero =>
    intro n _
    simp only [noiseSup, mul_zero, pow_zero, mul_one]
    show (1 : ℝ) ≤ _
    exact_mod_cast one_le_catalan _
  | succ t ih =>
    intro n hn
    set m := eul v γ t
    have hstep : eul v γ (t + 1) n ≤ m n + v * hA m n := by
      rw [eul_succ, eulStep]
      have := hB_eul_nonpos hv hγ hW t hn
      nlinarith
    have hA' : hA m n ≤ hA (noiseSup v t) n :=
      hA_mono (fun j hj1 hj2 => eul_nonneg hv hγ hW t (by omega)) (fun j hj1 hj2 => ih j (by omega))
    have h1 := ih n hn
    refine hstep.trans ((add_le_add h1 (mul_le_mul_of_nonneg_left hA' hv)).trans ?_)
    have hq : 1 ≤ 1 + v := by linarith
    match n with
    | 0 => simp [hA_zero, noiseSup]
    | 1 =>
      simp only [hA_one, mul_zero, add_zero, noiseSup, one_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (Nat.cast_nonneg _)
    | k + 2 =>
      rw [hA_noiseSup]
      unfold noiseSup
      rw [show k + 2 - 1 = k + 1 by omega]
      have hb : 1 + ((k : ℝ) + 2) * v ≤ (1 + v) ^ (k + 2) := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ v by linarith) (k + 2)
        push_cast at this; linarith
      have hP : 0 ≤ (1 + v) ^ ((k + 2) * t) * (catalan (k + 1) : ℝ) := by positivity
      rw [show (k + 2) * (t + 1) = (k + 2) * t + (k + 2) by ring, pow_add]
      set P := (1 + v) ^ ((k + 2) * t) * (catalan (k + 1) : ℝ)
      have hk : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
      have e1 : (catalan (k + 1) : ℝ) * (1 + v) ^ ((k + 2) * t) + v * (((k : ℝ) + 2) / 2 * P)
          = P * (1 + ((k : ℝ) + 2) * v) - P * v * ((k : ℝ) + 2) / 2 := by simp only [P]; ring
      have e2 : (catalan (k + 1) : ℝ) * ((1 + v) ^ ((k + 2) * t) * (1 + v) ^ (k + 2)) = P * (1 + v) ^ (k + 2) := by
        simp only [P]; ring
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left hb hP
      have : 0 ≤ P * v * ((k : ℝ) + 2) / 2 := by positivity
      linarith

/-- `m_n(t) ≤ 4^{n-1} e^{n T}` whenever `v t ≤ T` -/
theorem eul_le_noiseless_exp {v γ T : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} (hW : γ * W ≤ 1) {t : ℕ}
    (hT : v * t ≤ T) {n : ℕ} (hn : n ≤ W) : eul v γ t n ≤ 4 ^ (n - 1) * Real.exp (n * T) := by
  refine (eul_le_noiseless hv hγ hW t n hn).trans ?_
  unfold noiseSup
  have hc : (catalan (n - 1) : ℝ) ≤ 4 ^ (n - 1) := by
    have h1 := succ_mul_catalan_eq_centralBinom (n - 1)
    have h2 := Nat.centralBinom_le_four_pow (n - 1)
    have : catalan (n - 1) ≤ 4 ^ (n - 1) := by nlinarith
    exact_mod_cast this
  have he : (1 + v) ^ (n * t) ≤ Real.exp (n * T) := by
    calc (1 + v) ^ (n * t) ≤ Real.exp v ^ (n * t) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp v]) _
      _ = Real.exp (v * (n * t)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp (n * T) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
  exact mul_le_mul hc he (by positivity) (by positivity)

end NoisyA

#print axioms NoisyA.eul_basic
#print axioms NoisyA.eul_le_stat
#print axioms NoisyA.eul_le_noiseless_exp
