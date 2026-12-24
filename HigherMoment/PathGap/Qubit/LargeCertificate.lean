import PathGap.Qubit.Sine

/-!
# The certificate for chains of at least sixteen qubits

The estimate follows Section 6.3 of Z. Dong and X. Fan, arXiv:2609.40164, with an `ℓ¹` bound for the words that touch no
end of the chain.

## Main results

* `labelCertificate_large`: `LabelCertificate n ((4/5) cos (π / n))` for `n ≥ 16`;
* `exists_solution`: the solution `z` of `(c² - p₀ p₁) z = x - 1/N` for a weight `x` on the edges of the layer `0` that
  is orthogonal to the two sine modes with eigenvalue `c²`, and the bound for `⟨z, x⟩`;
* `exists_weights`: a weight that is orthogonal to the two modes;
* `twoLayerAvg_cutWord`: the product of the averages over the two layers on the words with even ends.
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

variable {n : ℕ}

/-! ## Bounds in the weighted `ℓ¹` norm -/

section L1

variable {α : Type*} (s : Finset α) (M : α → α → ℝ)

/-- Weighted `ℓ¹` bound for a solution of `μ z - M z = q` with a nonnegative matrix `M`. -/
theorem l1_bound (hM : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ M a b) {μ : ℝ} (hμ : 0 ≤ μ) {z q g h : α → ℝ}
    (hz : ∀ a ∈ s, μ * z a - ∑ b ∈ s, M a b * z b = q a) (hh : ∀ a ∈ s, 0 ≤ h a)
    (hg : ∀ b ∈ s, ∑ a ∈ s, M a b * h a + g b ≤ μ * h b) : ∑ a ∈ s, |z a| * g a ≤ ∑ a ∈ s, |q a| * h a := by
  have h1 : ∀ a ∈ s, μ * |z a| * h a ≤ |q a| * h a + ∑ b ∈ s, |z b| * (M a b * h a) := by
    intro a ha
    have h2 : μ * |z a| ≤ |q a| + ∑ b ∈ s, M a b * |z b| := by
      calc μ * |z a| = |q a + ∑ b ∈ s, M a b * z b| := by
            rw [← hz a ha, sub_add_cancel, abs_mul, abs_of_nonneg hμ]
        _ ≤ |q a| + |∑ b ∈ s, M a b * z b| := abs_add_le _ _
        _ ≤ |q a| + ∑ b ∈ s, M a b * |z b| := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b hb => ?_))
            rw [abs_mul, abs_of_nonneg (hM a ha b hb)]
    calc μ * |z a| * h a ≤ (|q a| + ∑ b ∈ s, M a b * |z b|) * h a := mul_le_mul_of_nonneg_right h2 (hh a ha)
      _ = _ := by rw [add_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun b _ => by ring
  have h3 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_comm] at h3
  have h4 : ∑ b ∈ s, ∑ a ∈ s, |z b| * (M a b * h a) ≤ ∑ b ∈ s, |z b| * (μ * h b - g b) := by
    refine Finset.sum_le_sum fun b hb => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith [hg b hb]) (abs_nonneg _)
  have h5 : ∑ b ∈ s, |z b| * (μ * h b - g b) = ∑ b ∈ s, μ * |z b| * h b - ∑ b ∈ s, |z b| * g b := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
  linarith

/-- The equation `μ z - M z = q` has a solution if the column sums of `M ≥ 0` are at most `κ < μ`. -/
theorem l1_solve (hM : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ M a b) {κ μ : ℝ} (hμ : 0 ≤ μ) (hκ : ∀ b ∈ s, ∑ a ∈ s, M a b ≤ κ)
    (h : κ < μ) (q : α → ℝ) : ∃ z : α → ℝ, ∀ a ∈ s, μ * z a - ∑ b ∈ s, M a b * z b = q a := by
  classical
  let L : (s → ℝ) →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun z a => μ * z a - ∑ b : s, M a b * z b
      map_add' := fun x y => by
        funext a; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c x => by
        funext a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun b _ => by ring }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hz' : ∀ a ∈ (Finset.univ : Finset s), μ * z a - ∑ b ∈ (Finset.univ : Finset s), M a b * z b = 0 :=
      fun a _ => congrFun hz a
    have h1 := l1_bound (Finset.univ : Finset s) (fun a b => M a b) (fun a _ b _ => hM a a.2 b b.2) hμ
      (g := fun _ => 1) (h := fun _ => (μ - κ)⁻¹) hz' (fun _ _ => inv_nonneg.2 (by linarith)) (fun b _ => by
        rw [← Finset.sum_mul, Finset.sum_coe_sort s fun a => M a b]
        have h2 : 0 < μ - κ := by linarith
        have h3 := mul_le_mul_of_nonneg_right (hκ b b.2) (inv_nonneg.2 h2.le)
        have h4 : κ * (μ - κ)⁻¹ + 1 = μ * (μ - κ)⁻¹ := by field_simp; ring
        linarith)
    simp only [abs_zero, zero_mul, Finset.sum_const_zero, mul_one] at h1
    funext a
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg (z a)).1
      (le_antisymm h1 (Finset.sum_nonneg fun a _ => abs_nonneg _)) a (Finset.mem_univ a)
    exact abs_eq_zero.1 h2
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hinj) fun a => q a
  refine ⟨fun a => if ha : a ∈ s then z ⟨a, ha⟩ else 0, fun a ha => ?_⟩
  have h1 := congrFun hz ⟨a, ha⟩
  rw [← h1, ← Finset.sum_coe_sort s]
  simp [L, ha]

end L1

/-! ## Two steps of the walk of both ends -/

/-- The centred word on the sites `2 i ≤ k < min (2 j) n`. -/
def cutWord (n i j : ℕ) : PauliLabel n → ℝ := cword n (2 * i) (min (2 * j) n)

/-- Weight of the right end that stays, in units of `4 / 25`. -/
def stay (n j : ℕ) : ℝ := if 2 * j + 1 = n then 1 else 2

/-- Weight of the right end that moves outwards, in units of `4 / 25`. For odd `n` the end `n` absorbs after one
step. -/
def out (n j : ℕ) : ℝ := if 2 * j + 1 = n then 5 / 2 else 1

/-- `1` for an interval of length two. The two ends cannot meet and return. -/
def meet (i j : ℕ) : ℝ := if j = i + 1 then 1 else 0

/-- Two steps of the walk of the two ends of a word, applied to a function of the ends. -/
def walk {V : Type*} [AddCommGroup V] [Module ℝ V] (n i j : ℕ) : (ℕ → ℕ → V) →ₗ[ℝ] V where
  toFun h := (16 / 625 : ℝ) •
    (h (i - 1) (j - 1) + stay n j • h (i - 1) j + out n j • h (i - 1) (j + 1) +
      ((2 : ℝ) • h i (j - 1) + (2 * stay n j - meet i j) • h i j + (2 * out n j) • h i (j + 1)) +
      (h (i + 1) (j - 1) + stay n j • h (i + 1) j + out n j • h (i + 1) (j + 1)))
  map_add' h h' := by simp only [Pi.add_apply]; module
  map_smul' c h := by simp only [Pi.smul_apply, RingHom.id_apply]; module

theorem walk_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (n i j : ℕ) (h : ℕ → ℕ → V) :
    walk n i j h = (16 / 625 : ℝ) •
    (h (i - 1) (j - 1) + stay n j • h (i - 1) j + out n j • h (i - 1) (j + 1) +
      ((2 : ℝ) • h i (j - 1) + (2 * stay n j - meet i j) • h i j + (2 * out n j) • h i (j + 1)) +
      (h (i + 1) (j - 1) + stay n j • h (i + 1) j + out n j • h (i + 1) (j + 1))) := rfl

theorem walk_smul_const {V : Type*} [AddCommGroup V] [Module ℝ V] (n i j : ℕ) (f : ℕ → ℕ → ℝ) (v : V) :
    walk n i j (fun a b => f a b • v) = walk n i j f • v := by
  simp only [walk_apply, smul_eq_mul]; module

theorem layerAvg_zero_odd {i b : ℕ} (hi : 2 * i + 1 < n) (hb : 2 * b + 1 < n) (hib : i ≤ b) :
    layerAvg 0 (word (2 * i + 1) (2 * b + 1) : PauliLabel n → ℝ) = (4 / 25 : ℝ) •
      (word (2 * i) (2 * b) + word (2 * i) (2 * b + 2) + word (2 * i + 2) (2 * b) + word (2 * i + 2) (2 * b + 2)) -
      (if b = i then (4 / 25 : ℝ) else 0) • word (2 * i) (2 * b + 2) := by
  rcases hib.eq_or_lt with rfl | h
  · rw [word_of_le le_rfl, layerAvg_zero, word_of_le (a := 2 * i) le_rfl, word_of_le (a := 2 * i + 2) (by omega),
      word_of_le (a := 2 * i + 2) le_rfl, ite_eq_left rfl]
    module
  · rw [layerAvg_word_both ⟨by omega, hi, by omega⟩ ⟨by omega, hb, by omega⟩ (by omega), ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel, zero_smul, sub_zero]

theorem layerAvg_zero_odd_full {i : ℕ} (hi : 2 * i + 1 < n) :
    layerAvg 0 (word (2 * i + 1) n : PauliLabel n → ℝ) = (2 / 5 : ℝ) • (word (2 * i) n + word (2 * i + 2) n) := by
  rw [layerAvg_word_left ⟨by omega, hi, by omega⟩ (by simp [IsSplit]) hi]
  rfl

/-- The product of the averages over the two layers moves the two ends of a word by two steps of the walk. -/
theorem twoLayerAvg_cutWord {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : 2 * j < n) :
    twoLayerAvg n (cutWord n i j) = walk n i j (cutWord n) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  have hw : layerAvg 0 (layerAvg 1 (word (2 * (a + 1)) (2 * (b + 1)) : PauliLabel n → ℝ)) =
      walk n (a + 1) (b + 1) fun i j => word (2 * i) (min (2 * j) n) := by
    rw [layerAvg_word_both ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ (by omega), layerAvg_smul,
      layerAvg_add, layerAvg_add, layerAvg_add, show 2 * (a + 1) - 1 = 2 * a + 1 by omega,
      show 2 * (a + 1) + 1 = 2 * (a + 1) + 1 by omega, show 2 * (b + 1) - 1 = 2 * b + 1 by omega,
      layerAvg_zero_odd (i := a) (b := b) (by omega) (by omega) (by omega),
      layerAvg_zero_odd (i := a + 1) (b := b) (by omega) (by omega) (by omega),
      ite_eq_right (show ¬ b = a by omega), walk_apply]
    simp only [Nat.add_sub_cancel, show min (2 * b) n = 2 * b by omega, show min (2 * (b + 1)) n = 2 * (b + 1) by omega,
      show 2 * b + 2 = 2 * (b + 1) by omega, show 2 * a + 2 = 2 * (a + 1) by omega,
      show 2 * (a + 1) + 2 = 2 * (a + 1 + 1) by omega]
    have hm : (if b = a + 1 then (4 / 25 : ℝ) else 0) • (word (2 * (a + 1)) (2 * (b + 1)) : PauliLabel n → ℝ) =
        (4 / 25 * meet (a + 1) (b + 1)) • word (2 * (a + 1)) (2 * (b + 1)) := by
      simp only [meet, Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero]
    rw [hm]
    by_cases hn : 2 * (b + 1) + 1 = n
    · rw [hn, layerAvg_zero_odd_full (by omega), layerAvg_zero_odd_full (by omega),
        show min (2 * (b + 1 + 1)) n = n by omega, stay, out, ite_eq_left hn, ite_eq_left hn,
        show 2 * a + 2 = 2 * (a + 1) by omega, show 2 * (a + 1) + 2 = 2 * (a + 1 + 1) by omega]
      module
    · rw [layerAvg_zero_odd (i := a) (b := b + 1) (by omega) (by omega) (by omega),
        layerAvg_zero_odd (i := a + 1) (b := b + 1) (by omega) (by omega) (by omega),
        show min (2 * (b + 1 + 1)) n = 2 * (b + 1 + 1) by omega, stay, out, ite_eq_right hn, ite_eq_right hn,
        ite_eq_right (show ¬ b + 1 = a by omega), ite_eq_right (show ¬ b + 1 = a + 1 by omega),
        show 2 * a + 2 = 2 * (a + 1) by omega, show 2 * (a + 1) + 2 = 2 * (a + 1 + 1) by omega,
        show 2 * (b + 1) + 2 = 2 * (b + 1 + 1) by omega]
      module
  have hc : ∀ h : ℕ → ℕ → PauliLabel n → ℝ, walk n (a + 1) (b + 1) (fun i j => centered (h i j)) =
      centered (walk n (a + 1) (b + 1) h) := by
    intro h
    simp only [walk_apply, ← centeredL_apply, map_smul, map_add]
  rw [twoLayerAvg_apply, cutWord, show min (2 * (b + 1)) n = 2 * (b + 1) by omega, layerAvg_cword,
    layerAvg_centered 0 (by rw [layerAvg_apply_zero, word_apply_zero]), hw, ← hc]
  rfl

/-! ## The norm of a function of labels -/

/-- The Euclidean norm of a function of labels. -/
def nrm (f : PauliLabel n → ℝ) : ℝ := ‖WithLp.toLp 2 f‖

theorem nrm_sq (f : PauliLabel n → ℝ) : nrm f ^ 2 = f ⬝ᵥ f := by
  rw [nrm, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun p _ => by simp [sq]

theorem nrm_add_le (f g : PauliLabel n → ℝ) : nrm (f + g) ≤ nrm f + nrm g := by
  rw [nrm, WithLp.toLp_add]; exact norm_add_le _ _

theorem nrm_smul (c : ℝ) (f : PauliLabel n → ℝ) : nrm (c • f) = |c| * nrm f := by
  rw [nrm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]; rfl

@[simp] theorem nrm_zero : nrm (0 : PauliLabel n → ℝ) = 0 := by simp [nrm]

theorem nrm_nonneg (f : PauliLabel n → ℝ) : 0 ≤ nrm f := norm_nonneg _

/-! ## Inner products of centred words -/

theorem word_dot_nonneg {a b a' b' : ℕ} (hb : b ≤ n) : 0 ≤ (word a b : PauliLabel n → ℝ) ⬝ᵥ word a' b' := by
  rw [word_dot hb]
  have : (1 : ℝ) ≤ 4 ^ (min b b' - max a a') := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) ≤ 4 ^ (min b b' - max a a') - 1 := by linarith
  positivity

theorem word_dot_le {a b a' b' m : ℕ} (hb : b ≤ n) (hm : 2 * (min b b' - max a a') + m ≤ (b - a) + (b' - a')) :
    (word a b : PauliLabel n → ℝ) ⬝ᵥ word a' b' ≤ (2 : ℝ)⁻¹ ^ m := by
  rw [word_dot hb, ← pow_add]
  obtain ⟨e, he⟩ : ∃ e, (b - a) + (b' - a') = 2 * (min b b' - max a a') + m + e := ⟨_, (Nat.add_sub_of_le hm).symm⟩
  rw [he, pow_add, pow_add, pow_mul]
  set o := min b b' - max a a'
  have h1 : ((2 : ℝ)⁻¹ ^ 2) ^ o * 4 ^ o = 1 := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ)⁻¹ ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : 0 < ((2 : ℝ)⁻¹ ^ 2) ^ o := by positivity
  have h4 : 0 < (2 : ℝ)⁻¹ ^ m := by positivity
  have h5 : 0 < (2 : ℝ)⁻¹ ^ e := by positivity
  calc ((2 : ℝ)⁻¹ ^ 2) ^ o * (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ e * (4 ^ o - 1)
      = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ e * (((2 : ℝ)⁻¹ ^ 2) ^ o * 4 ^ o - ((2 : ℝ)⁻¹ ^ 2) ^ o) := by ring
    _ ≤ (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ e * 1 := by gcongr; linarith
    _ ≤ (2 : ℝ)⁻¹ ^ m := by rw [mul_one]; exact mul_le_of_le_one_right h4.le h2

theorem sum_word_nonneg {a b : ℕ} (hb : b ≤ n) : 0 ≤ ∑ p : PauliLabel n, word a b p := by
  rw [sum_word hb]
  have h1 : (1 : ℝ) ≤ 2 ^ (b - a) := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ)⁻¹ ^ (b - a) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem sum_word_le {a b : ℕ} (hb : b ≤ n) : ∑ p : PauliLabel n, word a b p ≤ 2 ^ (b - a) := by
  rw [sum_word hb]
  have h2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (b - a) := by positivity
  linarith

theorem nrm_cword_le (hn : 1 ≤ n) {a b : ℕ} (hb : b ≤ n) : nrm (cword n a b) ≤ 1 := by
  have h1 : nrm (cword n a b) ^ 2 ≤ 1 := by
    rw [nrm_sq, cword, centered_dot_centered hn (word_apply_zero a b) (word_apply_zero a b)]
    have h2 := word_dot_le (n := n) (a := a) (b := b) (a' := a) (b' := b) (m := 0) hb (by omega)
    have h3 : 0 ≤ (∑ p : PauliLabel n, word a b p) * (∑ p : PauliLabel n, word a b p) / numLabels n :=
      div_nonneg (mul_self_nonneg _) (numLabels_pos hn).le
    rw [pow_zero] at h2
    linarith
  exact (sq_le_one_iff₀ (nrm_nonneg _)).1 h1

theorem abs_cword_dot_le (hn : 1 ≤ n) {a b a' b' : ℕ} (hb : b ≤ n) (hb' : b' ≤ n)
    (h1 : 2 * (min b b' - max a a') + 1 ≤ (b - a) + (b' - a')) (h2 : (b - a) + (b' - a') + 2 ≤ 2 * n) :
    |cword n a b ⬝ᵥ cword n a' b'| ≤ 1 / 2 := by
  rw [cword, cword, centered_dot_centered hn (word_apply_zero a b) (word_apply_zero a' b')]
  have h3 := word_dot_le (n := n) hb h1
  have h4 := word_dot_nonneg (n := n) (a := a) (b := b) (a' := a') (b' := b') hb
  have hN := numLabels_pos (n := n) hn
  have h5 : (∑ p : PauliLabel n, word a b p) * (∑ p : PauliLabel n, word a' b' p) / numLabels n ≤ 1 / 2 := by
    rw [div_le_iff₀ hN]
    calc (∑ p : PauliLabel n, word a b p) * (∑ p : PauliLabel n, word a' b' p)
        ≤ 2 ^ (b - a) * 2 ^ (b' - a') :=
          mul_le_mul (sum_word_le hb) (sum_word_le hb') (sum_word_nonneg hb') (by positivity)
      _ = 2 ^ ((b - a) + (b' - a')) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * n - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 1 / 2 * numLabels n := by
          have e : (4 : ℝ) ^ n = 4 * 2 ^ (2 * n - 2) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
          have h6 : (1 : ℝ) ≤ 2 ^ (2 * n - 2) := one_le_pow₀ (by norm_num)
          rw [numLabels, e]; linarith
  have h6 : 0 ≤ (∑ p : PauliLabel n, word a b p) * (∑ p : PauliLabel n, word a' b' p) / numLabels n :=
    div_nonneg (mul_nonneg (sum_word_nonneg hb) (sum_word_nonneg hb')) hN.le
  rw [pow_one] at h3
  rw [abs_le]
  constructor <;> linarith

/-! ## Combinations of words with one end at an end of the chain -/

/-- The pairs `(i, j)` for which the word on the sites `2 i ≤ k < 2 j` touches no end of the chain. -/
def innerPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun e => 0 < e.1 ∧ e.1 < e.2 ∧ 2 * e.2 < n

theorem mem_innerPairs {e : ℕ × ℕ} : e ∈ innerPairs n ↔ 0 < e.1 ∧ e.1 < e.2 ∧ 2 * e.2 < n := by
  simp only [innerPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

/-- The function `f` lies in `oneChange n`, has norm at most `B`, and inner products at most `B / 2` with the centred
words of `innerPairs n`. This holds for combinations of the spanning words with sum of the absolute values of the
coefficients at most `B`. -/
structure IsLeak (f : PauliLabel n → ℝ) (B : ℝ) : Prop where
  mem : f ∈ oneChange n
  norm_le : nrm f ≤ B
  dot_le : ∀ e ∈ innerPairs n, |f ⬝ᵥ cutWord n e.1 e.2| ≤ B / 2

theorem IsLeak.zero {B : ℝ} (hB : 0 ≤ B) : IsLeak (0 : PauliLabel n → ℝ) B :=
  ⟨zero_mem _, by simpa using hB, fun e _ => by simp; linarith⟩

theorem IsLeak.add {f g : PauliLabel n → ℝ} {A B : ℝ} (hf : IsLeak f A) (hg : IsLeak g B) : IsLeak (f + g) (A + B) :=
  ⟨add_mem hf.mem hg.mem, (nrm_add_le f g).trans (add_le_add hf.norm_le hg.norm_le), fun e he => by
    rw [add_dotProduct]
    have := abs_add_le (f ⬝ᵥ cutWord n e.1 e.2) (g ⬝ᵥ cutWord n e.1 e.2)
    linarith [hf.dot_le e he, hg.dot_le e he]⟩

theorem IsLeak.smul {f : PauliLabel n → ℝ} {B : ℝ} (hf : IsLeak f B) (c : ℝ) : IsLeak (c • f) (|c| * B) :=
  ⟨Submodule.smul_mem _ _ hf.mem, by
    rw [nrm_smul]; exact mul_le_mul_of_nonneg_left hf.norm_le (abs_nonneg c), fun e he => by
    rw [smul_dotProduct, smul_eq_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left (hf.dot_le e he) (abs_nonneg c)
    linarith⟩

theorem IsLeak.smul_nonneg {f : PauliLabel n → ℝ} {B : ℝ} (hf : IsLeak f B) {c : ℝ} (hc : 0 ≤ c) :
    IsLeak (c • f) (c * B) := by
  have := hf.smul c
  rwa [abs_of_nonneg hc] at this

theorem IsLeak.mono {f : PauliLabel n → ℝ} {A B : ℝ} (hf : IsLeak f A) (h : A ≤ B) : IsLeak f B :=
  ⟨hf.mem, hf.norm_le.trans h, fun e he => (hf.dot_le e he).trans (by linarith)⟩

theorem IsLeak.sum {ι : Type*} (s : Finset ι) {f : ι → PauliLabel n → ℝ} {B : ι → ℝ}
    (h : ∀ i ∈ s, IsLeak (f i) (B i)) : IsLeak (∑ i ∈ s, f i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsLeak.zero le_rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- `1` for the ends of a word that touches an end of the chain. -/
def touch (n i j : ℕ) : ℝ := if i = 0 ∨ n ≤ 2 * j then 1 else 0

/-- `1` for the elements of `innerPairs n`. -/
def isInner (n i j : ℕ) : ℝ := if (i, j) ∈ innerPairs n then 1 else 0

theorem isLeak_cutWord {i j : ℕ} (hi : 2 * i < n) :
    IsLeak ((1 - isInner n i j) • cutWord n i j) (touch n i j) := by
  have ht : 0 ≤ touch n i j := by rw [touch]; split_ifs <;> norm_num
  by_cases hin : (i, j) ∈ innerPairs n
  · rw [isInner, ite_eq_left hin, sub_self, zero_smul]; exact IsLeak.zero ht
  rw [isInner, ite_eq_right hin, sub_zero, one_smul]
  have hn : 1 ≤ n := by omega
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [cutWord, cword_of_le (by omega)]; exact IsLeak.zero ht
    by_cases hj : 2 * j < n
    · rw [touch, ite_eq_left (Or.inl rfl)]
      refine ⟨endWord_mem_oneChange true hj0 hj |> fun h => ?_, nrm_cword_le hn (by omega), fun e he => ?_⟩
      · rw [cutWord, show min (2 * j) n = 2 * j by omega]; exact h
      · have := mem_innerPairs.1 he
        exact abs_cword_dot_le hn (by omega) (by omega) (by omega) (by omega)
    · rw [cutWord, show min (2 * j) n = n by omega, mul_zero, cword_full hn]; exact IsLeak.zero ht
  · by_cases hj : 2 * j < n
    · rw [cutWord, cword_of_le]
      · exact IsLeak.zero ht
      · by_contra h
        exact hin (mem_innerPairs.2 ⟨hi0, by simp only; omega, hj⟩)
    · rw [touch, ite_eq_left (Or.inr (by omega))]
      refine ⟨endWord_mem_oneChange false hi0 hi |> fun h => ?_, nrm_cword_le hn (by omega), fun e he => ?_⟩
      · rw [cutWord, show min (2 * j) n = n by omega]; exact h
      · have := mem_innerPairs.1 he
        exact abs_cword_dot_le hn (by omega) (by omega) (by omega) (by omega)

theorem stay_bounds (n j : ℕ) : 1 ≤ stay n j := by rw [stay]; split_ifs <;> norm_num

theorem out_bounds (n j : ℕ) : 1 ≤ out n j := by rw [out]; split_ifs <;> norm_num

theorem meet_le (i j : ℕ) : meet i j ≤ 1 := by rw [meet]; split_ifs <;> norm_num

/-- The walk is monotone. -/
theorem walk_mono {i j : ℕ} {h h' : ℕ → ℕ → ℝ} (H : ∀ a b, h a b ≤ h' a b) : walk n i j h ≤ walk n i j h' := by
  have h1 := stay_bounds n j
  have h2 := out_bounds n j
  have h3 := meet_le i j
  have h4 : 0 ≤ 2 * stay n j - meet i j := by linarith
  have h5 : 0 ≤ stay n j := by linarith
  have h6 : 0 ≤ out n j := by linarith
  have h7 : 0 ≤ 2 * out n j := by linarith
  simp only [walk_apply, smul_eq_mul]
  gcongr <;> exact H _ _

theorem IsLeak.walk {i j : ℕ} (hi : 2 * (i + 1) < n) {F : ℕ → ℕ → PauliLabel n → ℝ} {B : ℕ → ℕ → ℝ}
    (h : ∀ a b, 2 * a < n → IsLeak (F a b) (B a b)) : IsLeak (walk n i j F) (walk n i j B) := by
  have h1 := stay_bounds n j
  have h2 := out_bounds n j
  have h3 := meet_le i j
  have h4 : 0 ≤ 2 * stay n j - meet i j := by linarith
  have h5 : 0 ≤ stay n j := by linarith
  have h6 : 0 ≤ out n j := by linarith
  have h7 : 0 ≤ 2 * out n j := by linarith
  have a1 := fun b => h (i - 1) b (by omega)
  have a2 := fun b => h i b (by omega)
  have a3 := fun b => h (i + 1) b hi
  rw [walk_apply, walk_apply]
  exact ((((a1 _).add ((a1 _).smul_nonneg h5)).add ((a1 _).smul_nonneg h6)).add
    ((((a2 _).smul_nonneg two_pos.le).add ((a2 _).smul_nonneg h4)).add ((a2 _).smul_nonneg h7))).add
    (((a3 _).add ((a3 _).smul_nonneg h5)).add ((a3 _).smul_nonneg h6)) |>.smul_nonneg (by norm_num)

/-! ## The potential -/

/-- The potential `θ ^ i + θ ^ ⌊(n - 2 j) / 2⌋` with `θ = 7 / 25`. -/
def pot (n i j : ℕ) : ℝ := (7 / 25 : ℝ) ^ i + (7 / 25 : ℝ) ^ ((n - 2 * j) / 2)

theorem pot_nonneg (n i j : ℕ) : 0 ≤ pot n i j := by rw [pot]; positivity

/-- The potential decreases under the walk by the factor `0.6155`. -/
theorem walk_pot_le {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hjn : 2 * j < n) :
    walk n i j (pot n) ≤ 6155 / 10000 * pot n i j := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  have hL : (0 : ℝ) < (7 / 25) ^ a := by positivity
  have hL1 : ((7 : ℝ) / 25) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hm : (0 : ℝ) ≤ meet (a + 1) j := by rw [meet]; split_ifs <;> norm_num
  have hp : 0 ≤ meet (a + 1) j * pot n (a + 1) j := mul_nonneg hm (pot_nonneg _ _ _)
  simp only [walk_apply, smul_eq_mul, sub_mul]
  by_cases hn : 2 * j + 1 = n
  · rw [stay, out, ite_eq_left hn, ite_eq_left hn]
    simp only [pot, Nat.add_sub_cancel, show (n - 2 * (j - 1)) / 2 = 1 by omega, show (n - 2 * j) / 2 = 0 by omega,
      show (n - 2 * (j + 1)) / 2 = 0 by omega, pow_succ, pow_zero] at hp ⊢
    linarith
  · obtain ⟨b, hb⟩ : ∃ b, (n - 2 * j) / 2 = b + 1 := ⟨(n - 2 * j) / 2 - 1, by omega⟩
    have hR : (0 : ℝ) < (7 / 25) ^ b := by positivity
    rw [stay, out, ite_eq_right hn, ite_eq_right hn]
    simp only [pot, Nat.add_sub_cancel, show (n - 2 * (j - 1)) / 2 = b + 2 by omega, hb,
      show (n - 2 * (j + 1)) / 2 = b by omega, pow_succ] at hp ⊢
    linarith

theorem isInner_mul_pot_add_touch_le (i j : ℕ) : isInner n i j * pot n i j + touch n i j ≤ pot n i j := by
  have h1 : (0 : ℝ) < (7 / 25) ^ i := by positivity
  have h2 : (0 : ℝ) < (7 / 25) ^ ((n - 2 * j) / 2) := by positivity
  by_cases hin : (i, j) ∈ innerPairs n
  · have := mem_innerPairs.1 hin
    simp only at this
    rw [isInner, ite_eq_left hin, touch, ite_eq_right (by omega)]; simp
  · rw [isInner, ite_eq_right hin, zero_mul, zero_add, touch]
    split_ifs with h
    · rcases h with rfl | h
      · rw [pot, pow_zero]; linarith
      · rw [pot, show (n - 2 * j) / 2 = 0 by omega, pow_zero]; linarith
    · exact pot_nonneg _ _ _

/-- The column sums of the walk on the inner pairs. -/
def colBound (i j : ℕ) : ℝ := if j = i + 1 then 32 / 125 else 256 / 625

theorem walk_isInner_le {i j : ℕ} (hi : 0 < i) : walk n i j (isInner n) ≤ colBound i j := by
  have h0 : ∀ a b, isInner n a b ≤ 1 := fun a b => by rw [isInner]; split_ifs <;> norm_num
  have h0' : ∀ a b, 0 ≤ isInner n a b := fun a b => by rw [isInner]; split_ifs <;> norm_num
  have hz : ∀ a b, (b ≤ a ∨ n ≤ 2 * b) → isInner n a b = 0 := fun a b h => by
    rw [isInner, ite_eq_right]; intro h'; have := mem_innerPairs.1 h'; simp only at this; omega
  simp only [walk_apply, smul_eq_mul, colBound, meet]
  by_cases hn : 2 * j + 1 = n
  · rw [stay, out, ite_eq_left hn, ite_eq_left hn, hz _ (j + 1) (by omega), hz _ (j + 1) (by omega),
      hz _ (j + 1) (by omega)]
    split_ifs with h
    · linarith [h0 (i - 1) (j - 1), h0 (i - 1) j, h0 i (j - 1), h0 i j, h0 (i + 1) (j - 1), h0 (i + 1) j]
    · linarith [h0 (i - 1) (j - 1), h0 (i - 1) j, h0 i (j - 1), h0 i j, h0 (i + 1) (j - 1), h0 (i + 1) j]
  · rw [stay, out, ite_eq_right hn, ite_eq_right hn]
    split_ifs with h
    · rw [hz i (j - 1) (by omega), hz (i + 1) (j - 1) (by omega), hz (i + 1) j (by omega)]
      linarith [h0 (i - 1) (j - 1), h0 (i - 1) j, h0 (i - 1) (j + 1), h0 i j, h0 i (j + 1), h0 (i + 1) (j + 1)]
    · linarith [h0 (i - 1) (j - 1), h0 (i - 1) j, h0 i (j - 1), h0 i j, h0 (i + 1) (j - 1), h0 (i + 1) j,
        h0 (i - 1) (j + 1), h0 i (j + 1), h0 (i + 1) (j + 1)]

/-! ## The equation on the inner pairs -/

/-- The coefficient of the word `a` in two steps of the walk from the word `b`. -/
def stepM (n : ℕ) (a b : ℕ × ℕ) : ℝ := walk n b.1 b.2 fun i j => if (i, j) = a then 1 else 0

theorem stepM_nonneg (a b : ℕ × ℕ) : 0 ≤ stepM n a b := by
  have h := walk_mono (n := n) (i := b.1) (j := b.2) (h := fun _ _ => 0)
    (h' := fun i j => if (i, j) = a then (1 : ℝ) else 0) fun i j => by split_ifs <;> norm_num
  have h0 : walk n b.1 b.2 (fun _ _ => (0 : ℝ)) = 0 := map_zero _
  rw [h0] at h
  exact h

theorem sum_stepM {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → ℕ → V) (b : ℕ × ℕ) :
    ∑ a ∈ innerPairs n, stepM n a b • f a.1 a.2 = walk n b.1 b.2 fun i j => isInner n i j • f i j := by
  simp only [stepM, ← walk_smul_const]
  rw [← map_sum]
  congr 1
  funext i j
  simp only [Finset.sum_apply, ite_smul, one_smul, zero_smul, isInner]
  by_cases h : (i, j) ∈ innerPairs n
  · rw [ite_eq_left h, Finset.sum_eq_single (i, j)]
    · rw [ite_eq_left rfl]
    · intro a _ ha; rw [ite_eq_right ha.symm]
    · intro h'; exact absurd h h'
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a ha => ite_eq_right ?_
    rintro rfl; exact h ha

/-- The part of two steps of the walk from the word `b` that lands on words with an end at an end of the chain. -/
def leakFn (n : ℕ) (b : ℕ × ℕ) : PauliLabel n → ℝ := walk n b.1 b.2 fun i j => (1 - isInner n i j) • cutWord n i j

theorem isLeak_leakFn {b : ℕ × ℕ} (hb : b ∈ innerPairs n) : IsLeak (leakFn n b) (walk n b.1 b.2 (touch n)) := by
  have := mem_innerPairs.1 hb
  exact IsLeak.walk (by omega) fun i j hi => isLeak_cutWord hi

theorem twoLayerAvg_cutWord_eq {b : ℕ × ℕ} (hb : b ∈ innerPairs n) :
    twoLayerAvg n (cutWord n b.1 b.2) = ∑ a ∈ innerPairs n, stepM n a b • cutWord n a.1 a.2 + leakFn n b := by
  have := mem_innerPairs.1 hb
  rw [twoLayerAvg_cutWord this.1 this.2.1 this.2.2, sum_stepM, leakFn, ← map_add]
  congr 1
  funext i j
  simp only [Pi.add_apply, ← add_smul, add_sub_cancel, one_smul]

/-- The solution of the equation on the coefficients of the inner pairs, with its two `ℓ¹` bounds. -/
theorem exists_inner_solve {μ : ℝ} (hμ : 6155 / 10000 ≤ μ) (q : ℕ × ℕ → ℝ) :
    ∃ z : ℕ × ℕ → ℝ, (∀ a ∈ innerPairs n, μ * z a - ∑ b ∈ innerPairs n, stepM n a b * z b = q a) ∧
      (∑ a ∈ innerPairs n, |z a| * walk n a.1 a.2 (touch n) ≤ ∑ a ∈ innerPairs n, |q a| * pot n a.1 a.2) ∧
      ((∀ a, a.2 ≠ a.1 + 1 → q a = 0) → ∑ a ∈ innerPairs n, |z a| ≤ 3645 / 1000 * ∑ a ∈ innerPairs n, |q a|) := by
  have hM : ∀ a ∈ innerPairs n, ∀ b ∈ innerPairs n, 0 ≤ stepM n a b := fun a _ b _ => stepM_nonneg a b
  have hcol : ∀ b ∈ innerPairs n, ∑ a ∈ innerPairs n, stepM n a b ≤ colBound b.1 b.2 := by
    intro b hb
    have h := sum_stepM (n := n) (fun _ _ => (1 : ℝ)) b
    simp only [smul_eq_mul, mul_one] at h
    rw [h]
    exact walk_isInner_le (mem_innerPairs.1 hb).1
  have hcb : ∀ i j, colBound i j ≤ 256 / 625 := fun i j => by rw [colBound]; split_ifs <;> norm_num
  obtain ⟨z, hz⟩ := l1_solve (innerPairs n) (stepM n) hM (κ := 256 / 625) (μ := μ) (by linarith)
    (fun b hb => (hcol b hb).trans (hcb _ _)) (by norm_num at hμ ⊢; linarith) q
  refine ⟨z, hz, ?_, fun hq => ?_⟩
  · refine l1_bound (innerPairs n) (stepM n) hM (by linarith) hz (fun a _ => pot_nonneg _ _ _) fun b hb => ?_
    have hb' := mem_innerPairs.1 hb
    have h := sum_stepM (n := n) (pot n) b
    simp only [smul_eq_mul] at h
    rw [h, ← map_add]
    refine (walk_mono fun i j => isInner_mul_pot_add_touch_le i j).trans
      ((walk_pot_le hb'.1 (by omega) hb'.2.2).trans ?_)
    exact mul_le_mul_of_nonneg_right hμ (pot_nonneg _ _ _)
  · have h := l1_bound (innerPairs n) (stepM n) hM (by linarith) hz (g := fun _ => 1)
      (h := fun a => if a.2 = a.1 + 1 then 3645 / 1000 else 4857 / 1000)
      (fun a _ => by split_ifs <;> norm_num) fun b hb => by
        have h1 : ∑ a ∈ innerPairs n, stepM n a b * (if a.2 = a.1 + 1 then (3645 / 1000 : ℝ) else 4857 / 1000) ≤
            colBound b.1 b.2 * (4857 / 1000) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (hcol b hb) (by norm_num))
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (stepM_nonneg a b)
          split_ifs <;> norm_num
        rw [colBound] at h1
        split_ifs at h1 ⊢ <;> linarith
    simp only [mul_one] at h
    refine h.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.2 = a.1 + 1
    · rw [ite_eq_left ha, mul_comm]
    · rw [hq a ha, abs_zero, zero_mul, mul_zero]

/-! ## The solution for a weight on the pairs -/

/-- The uniform distribution on the nonzero labels of the sites `2 r, 2 r + 1`. -/
def pairUnif (n r : ℕ) : PauliLabel n → ℝ := (4 / 15 : ℝ) • word (2 * r) (2 * r + 2)

theorem centered_pairUnif {r : ℕ} (hr : r < n / 2) :
    centered (pairUnif n r) = (4 / 15 : ℝ) • cutWord n r (r + 1) := by
  rw [pairUnif, centered_smul, cutWord, cword, show min (2 * (r + 1)) n = 2 * r + 2 by omega]

theorem sum_innerPairs_pairs {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → V) :
    ∑ a ∈ innerPairs n, (if a.2 = a.1 + 1 then f a.1 else 0) =
      ∑ r ∈ Finset.range (n / 2), isInner n r (r + 1) • f r := by
  rw [← Finset.sum_filter]
  simp only [isInner, ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    simp only at h2; subst h2
    have := mem_innerPairs.1 h1
    simp only at this
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by simp only; omega), h1⟩
  · rintro ⟨i, j⟩ ha ⟨i', j'⟩ ha' h
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 := (Finset.mem_filter.1 ha').2
    simp only at h h1 h2
    subst h h1 h2; rfl
  · intro r hr
    exact ⟨(r, r + 1), Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).2, rfl⟩, rfl⟩
  · intro a _; rfl

theorem layerAvg_cutWord (i j : ℕ) : layerAvg 0 (cutWord n i j) = cutWord n i j := by
  rw [cutWord, layerAvg_cword, layerAvg_word_none (by simp only [IsSplit]; omega) (by simp only [IsSplit]; omega)]
  rfl

/-- The solution of `c² z - twoLayerAvg z = x - 1 / N` for a weight `x` on the pairs that is orthogonal to the two sine
modes with eigenvalue `c²`, and a bound for its inner product with `x`. -/
theorem exists_solution (hn : 16 ≤ n) (hμ : 6155 / 10000 ≤ modeVal n 1) (w : ℕ → ℝ) {x : PauliLabel n → ℝ}
    (hx : x = ∑ r ∈ Finset.range (n / 2), w r • pairUnif n r) (hort : ∀ s, x ⬝ᵥ mode n 1 s = 0) {L Z V : ℝ}
    (hL : 4 / 15 * ∑ r ∈ Finset.range (n / 2), |w r| * pot n r (r + 1) ≤ L)
    (hZ : 3645 / 1000 * (4 / 15 * ∑ r ∈ Finset.range (n / 2), isInner n r (r + 1) * |w r|) ≤ Z)
    (hV : ∀ e ∈ innerPairs n, |cutWord n e.1 e.2 ⬝ᵥ x| ≤ V) (hV0 : 0 ≤ V) :
    ∃ z : PauliLabel n → ℝ, z 0 = 0 ∧ ∑ p, z p = 0 ∧ layerAvg 0 z = z ∧
      modeVal n 1 • z - twoLayerAvg n z = centered x ∧
      z ⬝ᵥ x ≤ Z * V + L ^ 2 / (modeVal n 1 - modeVal n 2) + Z * (L / 2) := by
  have hn1 : 1 ≤ n := by omega
  set μ := modeVal n 1 with hμd
  have hx0 : x 0 = 0 := by rw [hx]; simp [pairUnif]
  let q : ℕ × ℕ → ℝ := fun a => if a.2 = a.1 + 1 then 4 / 15 * w a.1 else 0
  obtain ⟨c, hc, hc1, hc2⟩ := exists_inner_solve (n := n) hμ q
  have hq : ∀ f : ℕ → ℕ → ℝ, ∑ a ∈ innerPairs n, |q a| * f a.1 a.2 =
      ∑ r ∈ Finset.range (n / 2), isInner n r (r + 1) * (4 / 15 * |w r| * f r (r + 1)) := by
    intro f
    have h0 := sum_innerPairs_pairs (n := n) (V := ℝ) (fun r => 4 / 15 * |w r| * f r (r + 1))
    simp only [smul_eq_mul] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [q]
    split_ifs with h
    · rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 15)]
    · simp
  have hcZ : ∑ a ∈ innerPairs n, |c a| ≤ Z := by
    refine (hc2 fun a ha => ite_eq_right ha).trans (le_trans (le_of_eq ?_) hZ)
    have h := hq fun _ _ => 1
    simp only [mul_one] at h
    rw [h, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  -- the leak
  let Y : PauliLabel n → ℝ := ∑ a ∈ innerPairs n, c a • leakFn n a +
    ∑ r ∈ Finset.range (n / 2), (4 / 15 * w r) • ((1 - isInner n r (r + 1)) • cutWord n r (r + 1))
  have hY : IsLeak Y L := by
    refine IsLeak.mono ((IsLeak.sum _ fun a ha => (isLeak_leakFn ha).smul (c a)).add
      (IsLeak.sum _ fun r hr => (isLeak_cutWord (n := n) (i := r) (j := r + 1)
        (by have := Finset.mem_range.1 hr; omega)).smul (4 / 15 * w r))) ?_
    refine le_trans (add_le_add_left hc1 _) (le_trans (le_of_eq ?_) (le_trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
        (isInner_mul_pot_add_touch_le (n := n) r (r + 1)) (abs_nonneg (w r))) (by norm_num)) hL))
    rw [hq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 15)]
    ring
  let Z₂ : PauliLabel n → ℝ := ∑ a ∈ innerPairs n, c a • cutWord n a.1 a.2
  have hZ₂0 : Z₂ 0 = 0 := by simp [Z₂, cutWord]
  have hZ₂s : ∑ p, Z₂ p = 0 := by
    simp only [Z₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, cutWord, sum_cword hn1, mul_zero, Finset.sum_const_zero]
  have hZ₂l : layerAvg 0 Z₂ = Z₂ := by
    simp only [Z₂]
    rw [layerAvg_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [layerAvg_smul, layerAvg_cutWord]
  have hcen : centered x = ∑ r ∈ Finset.range (n / 2), (4 / 15 * w r) • cutWord n r (r + 1) := by
    rw [hx, ← centeredL_apply, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [map_smul, centeredL_apply, centered_pairUnif (Finset.mem_range.1 hr), smul_smul, mul_comm]
  have hqW : ∑ a ∈ innerPairs n, q a • cutWord n a.1 a.2 =
      ∑ r ∈ Finset.range (n / 2), isInner n r (r + 1) • ((4 / 15 * w r) • cutWord n r (r + 1)) := by
    rw [← sum_innerPairs_pairs (n := n) (fun r => (4 / 15 * w r) • cutWord n r (r + 1))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [q]
    split_ifs with h
    · rw [h]
    · rw [zero_smul]
  have hS : twoLayerAvg n Z₂ = ∑ a ∈ innerPairs n, (∑ b ∈ innerPairs n, stepM n a b * c b) • cutWord n a.1 a.2 +
      ∑ a ∈ innerPairs n, c a • leakFn n a := by
    simp only [Z₂, map_sum, map_smul]
    rw [Finset.sum_congr rfl fun b hb => by rw [twoLayerAvg_cutWord_eq hb, smul_add, Finset.smul_sum],
      Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun b _ => by rw [smul_smul, mul_comm]
  have hYeq : centered x = μ • Z₂ - twoLayerAvg n Z₂ + Y := by
    have h1 : μ • Z₂ - twoLayerAvg n Z₂ + ∑ a ∈ innerPairs n, c a • leakFn n a =
        ∑ a ∈ innerPairs n, q a • cutWord n a.1 a.2 := by
      rw [hS, Finset.smul_sum, add_comm (∑ a ∈ innerPairs n, _) (∑ a ∈ innerPairs n, c a • leakFn n a), ← sub_sub,
        sub_right_comm, sub_add_cancel, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [smul_smul, ← sub_smul, hc a ha]
    simp only [Y]
    rw [← add_assoc, h1, hqW, hcen, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    module
  have hYort : ∀ s, Y ⬝ᵥ mode n 1 s = 0 := by
    intro s
    have hm := modeSpan_facts hn1 (Submodule.subset_span ⟨s, rfl⟩ : mode n 1 s ∈ modeSpan n 1)
    have h1 : centered x ⬝ᵥ mode n 1 s = 0 := by
      rw [centered_dot hx0 hm.1, hm.2.1, hort s]; simp
    rw [hYeq, add_dotProduct, sub_dotProduct, twoLayerAvg_dot hZ₂l hm.2.2.1, hm.2.2.2, smul_dotProduct,
      dotProduct_smul, sub_self, zero_add] at h1
    exact h1
  obtain ⟨y, hy0, hys, hyl, hye, hyb⟩ := oneChange_solve (by omega : 5 ≤ n) hY.mem hYort
  have hgap : 0 < modeVal n 1 - modeVal n 2 := sub_pos.2 (modeVal_lt (by norm_num) (by omega))
  have heq : μ • (Z₂ + y) - twoLayerAvg n (Z₂ + y) = centered x := by
    rw [hYeq, ← hye, map_add]; module
  refine ⟨Z₂ + y, by simp [hZ₂0, hy0], by simp [Finset.sum_add_distrib, hZ₂s, hys],
    by rw [layerAvg_add, hZ₂l, hyl], heq, ?_⟩
  have hdot : ∀ (f : PauliLabel n → ℝ) (B : ℝ), 0 ≤ B → (∀ e ∈ innerPairs n, |cutWord n e.1 e.2 ⬝ᵥ f| ≤ B) →
      Z₂ ⬝ᵥ f ≤ Z * B := by
    intro f B hB hf
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcZ hB)
    rw [Finset.sum_mul, sum_dotProduct]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [smul_dotProduct, smul_eq_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf a ha) (abs_nonneg _)
  have h1 := hdot x V hV0 hV
  have hL0 : 0 ≤ L := (nrm_nonneg _).trans hY.norm_le
  have h2 := hdot Y (L / 2) (by linarith) fun e he => by rw [dotProduct_comm]; exact hY.dot_le e he
  have h3 : y ⬝ᵥ Y ≤ L ^ 2 / (modeVal n 1 - modeVal n 2) := by
    rw [le_div_iff₀ hgap, mul_comm]
    refine hyb.trans ?_
    rw [← nrm_sq]
    exact pow_le_pow_left₀ (nrm_nonneg _) hY.norm_le 2
  have h4 : y ⬝ᵥ x = y ⬝ᵥ Y + Z₂ ⬝ᵥ Y := by
    have h5 : y ⬝ᵥ x = y ⬝ᵥ centered x := by
      rw [dotProduct_comm y (centered x), centered_dot hx0 hy0, hys, dotProduct_comm]; simp
    rw [h5, hYeq, dotProduct_add, dotProduct_sub, ← twoLayerAvg_dot hyl hZ₂l, dotProduct_smul, ← smul_dotProduct,
      ← sub_dotProduct, hye, dotProduct_comm Y Z₂]
    ring
  rw [add_dotProduct, h4]
  linarith

/-! ## Inner products of the weights on the pairs with words and with the sine modes -/

theorem pairUnif_apply_zero (r : ℕ) : pairUnif n r 0 = 0 := by simp [pairUnif]

theorem sum_pairUnif {r : ℕ} (hr : 2 * r + 2 ≤ n) : ∑ p, pairUnif n r p = 1 := by
  simp only [pairUnif, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, sum_word hr, Nat.add_sub_cancel_left]; norm_num

theorem pairUnif_dot_word {r a b : ℕ} (hr : 2 * r + 2 ≤ n) (ha : a ≤ 2 * r) (hb : 2 * r + 2 ≤ b) :
    pairUnif n r ⬝ᵥ word a b = (2 : ℝ)⁻¹ ^ (b - a) := by
  rw [pairUnif, smul_dotProduct, word_dot hr, show min (2 * r + 2) b - max (2 * r) a = 2 by omega,
    Nat.add_sub_cancel_left, smul_eq_mul]
  ring

theorem pairUnif_dot_word_of_disjoint {r a b : ℕ} (hr : 2 * r + 2 ≤ n) (h : b ≤ 2 * r ∨ 2 * r + 2 ≤ a) :
    pairUnif n r ⬝ᵥ word a b = 0 := by
  rw [pairUnif, smul_dotProduct, word_dot hr, show min (2 * r + 2) b - max (2 * r) a = 0 by omega]
  simp

theorem pairUnif_dot_cword {r : ℕ} (hr : 2 * r + 2 ≤ n) (a b : ℕ) :
    pairUnif n r ⬝ᵥ cword n a b =
      pairUnif n r ⬝ᵥ word a b - (∑ p : PauliLabel n, word a b p) / numLabels n := by
  rw [dotProduct_comm, cword, centered_dot (word_apply_zero a b) (pairUnif_apply_zero r), sum_pairUnif hr, mul_one,
    dotProduct_comm]

theorem dot_mode (f : PauliLabel n → ℝ) (s : Bool) : f ⬝ᵥ mode n 1 s =
    ∑ i ∈ modeSet n, Real.sin ((2 * i : ℕ) * (Real.pi / n)) * (f ⬝ᵥ endWord n s (2 * i)) := by
  rw [mode, sineSum, dotProduct_sum]
  symm
  refine Finset.sum_of_injOn (fun i => 2 * i - 1) ?_ ?_ ?_ ?_
  · intro i hi j hj h
    have h1 := mem_modeSet.1 hi
    have h2 := mem_modeSet.1 hj
    have h3 : 2 * i - 1 = 2 * j - 1 := h
    omega
  · intro i hi
    have h1 := mem_modeSet.1 hi
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  · intro j hj h
    have hj' := Finset.mem_range.1 hj
    rw [paritySin, ite_eq_right, zero_smul, dotProduct_zero]
    intro h2
    exact h ⟨(j + 1) / 2, mem_modeSet.2 (by omega), by simp only; omega⟩
  · intro i hi
    have h1 := mem_modeSet.1 hi
    rw [show 2 * i - 1 + 1 = 2 * i by omega, paritySin, ite_eq_left (by omega), dotProduct_smul, smul_eq_mul,
      Nat.cast_one, mul_one]

/-- The sum of `sin (l y) 2 ^ (-l)` over the lengths `l = 2 t + d` with `ρ < t < M`. -/
def sineTail (d M : ℕ) (y : ℝ) (ρ : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico (ρ + 1) M, Real.sin ((2 * t + d : ℕ) * y) * (2 : ℝ)⁻¹ ^ (2 * t + d)

theorem sin_len_nonneg {l : ℕ} (hn : 1 ≤ n) (hl : l ≤ n) : 0 ≤ Real.sin (l * (Real.pi / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl' : (l : ℝ) ≤ n := by exact_mod_cast hl
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm]
  exact mul_le_mul_of_nonneg_left hl' Real.pi_pos.le

/-- The inner product of the weight on one pair with the first mode, up to the contribution of the mean. -/
theorem pairUnif_dot_mode_mem {r : ℕ} (hn : 1 ≤ n) (hr : 2 * r + 2 ≤ n) (s : Bool) {T : ℝ}
    (hT : ∑ i ∈ modeSet n, Real.sin ((2 * i : ℕ) * (Real.pi / n)) *
      (pairUnif n r ⬝ᵥ (if s then word 0 (2 * i) else word (2 * i) n)) = T) :
    pairUnif n r ⬝ᵥ mode n 1 s ≤ T ∧
      T - n ^ 2 / 4 * (2 ^ n / numLabels n) * (Real.pi / n) ≤ pairUnif n r ⬝ᵥ mode n 1 s := by
  have hN := numLabels_pos (n := n) hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 < Real.pi / n := by positivity
  let e : ℕ → ℝ := fun i => (∑ p : PauliLabel n, (if s then word 0 (2 * i) else word (2 * i) n : PauliLabel n → ℝ) p) /
    numLabels n
  have h1 : pairUnif n r ⬝ᵥ mode n 1 s = T - ∑ i ∈ modeSet n, Real.sin ((2 * i : ℕ) * (Real.pi / n)) * e i := by
    rw [dot_mode, ← hT, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub]
    congr 1
    cases s
    · simp only [endWord, e, Bool.false_eq_true, ite_false]; exact pairUnif_dot_cword hr _ _
    · simp only [endWord, e, ite_true]; exact pairUnif_dot_cword hr _ _
  have h2 : ∀ i ∈ modeSet n, 0 ≤ e i ∧ e i ≤ 2 ^ n / 2 / numLabels n := by
    intro i hi
    have hi' := mem_modeSet.1 hi
    have hp : ∀ l, l + 1 ≤ n → (2 : ℝ) ^ l ≤ 2 ^ n / 2 := by
      intro l hl
      rw [le_div_iff₀ two_pos, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hl
    cases s
    · simp only [e, Bool.false_eq_true, ite_false]
      refine ⟨div_nonneg (sum_word_nonneg le_rfl) hN.le, ?_⟩
      gcongr
      exact (sum_word_le le_rfl).trans (hp _ (by omega))
    · simp only [e, ite_true]
      refine ⟨div_nonneg (sum_word_nonneg (by omega)) hN.le, ?_⟩
      gcongr
      exact (sum_word_le (by omega)).trans (hp _ (by omega))
  have h3 : ∀ i ∈ modeSet n, 0 ≤ Real.sin ((2 * i : ℕ) * (Real.pi / n)) := fun i hi =>
    sin_len_nonneg hn (mem_modeSet.1 hi).2.le
  have hcard : ((modeSet n).card : ℝ) ≤ n / 2 := by
    have h : (modeSet n) ⊆ Finset.Ico 1 (n / 2 + 1) := fun i hi => by
      have := mem_modeSet.1 hi; exact Finset.mem_Ico.2 (by omega)
    have h' := Finset.card_le_card h
    rw [Nat.card_Ico] at h'
    have h'' : 2 * (modeSet n).card ≤ n := by omega
    have : (2 : ℝ) * (modeSet n).card ≤ n := by exact_mod_cast h''
    linarith
  have h4 : ∑ i ∈ modeSet n, Real.sin ((2 * i : ℕ) * (Real.pi / n)) * e i ≤
      n ^ 2 / 4 * (2 ^ n / numLabels n) * (Real.pi / n) := by
    have h5 : ∀ i ∈ modeSet n, Real.sin ((2 * i : ℕ) * (Real.pi / n)) * e i ≤
        (n * (Real.pi / n)) * (2 ^ n / 2 / numLabels n) := by
      intro i hi
      refine mul_le_mul ?_ (h2 i hi).2 (h2 i hi).1 (by positivity)
      refine (Real.sin_le (by positivity)).trans ?_
      have : ((2 * i : ℕ) : ℝ) ≤ n := by exact_mod_cast (mem_modeSet.1 hi).2.le
      gcongr
    refine (Finset.sum_le_sum h5).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    ring
  rw [h1]
  exact ⟨sub_le_self _ (Finset.sum_nonneg fun i hi => mul_nonneg (h3 i hi) (h2 i hi).1), by linarith⟩

theorem pairUnif_dot_mode_true {r : ℕ} (hn : 1 ≤ n) (hr : 2 * r + 2 ≤ n) :
    pairUnif n r ⬝ᵥ mode n 1 true ≤ sineTail 0 ((n + 1) / 2) (Real.pi / n) r ∧
      sineTail 0 ((n + 1) / 2) (Real.pi / n) r - n ^ 2 / 4 * (2 ^ n / numLabels n) * (Real.pi / n) ≤
        pairUnif n r ⬝ᵥ mode n 1 true := by
  refine pairUnif_dot_mode_mem hn hr true ?_
  have h : ∀ i ∈ modeSet n, Real.sin ((2 * i : ℕ) * (Real.pi / n)) *
      (pairUnif n r ⬝ᵥ (if true then word 0 (2 * i) else word (2 * i) n)) =
      if r < i then Real.sin ((2 * i + 0 : ℕ) * (Real.pi / n)) * (2 : ℝ)⁻¹ ^ (2 * i + 0) else 0 := by
    intro i _
    simp only [ite_true]
    split_ifs with h
    · rw [pairUnif_dot_word hr (by omega) (by omega)]; rfl
    · rw [pairUnif_dot_word_of_disjoint hr (by omega), mul_zero]
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter, sineTail]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, mem_modeSet, Finset.mem_Ico]; omega

theorem pairUnif_dot_mode_false {ρ : ℕ} (hn : 1 ≤ n) (hr : ρ < n / 2) :
    pairUnif n (n / 2 - 1 - ρ) ⬝ᵥ mode n 1 false ≤ sineTail (n % 2) (n / 2) (Real.pi / n) ρ ∧
      sineTail (n % 2) (n / 2) (Real.pi / n) ρ - n ^ 2 / 4 * (2 ^ n / numLabels n) * (Real.pi / n) ≤
        pairUnif n (n / 2 - 1 - ρ) ⬝ᵥ mode n 1 false := by
  have hr' : 2 * (n / 2 - 1 - ρ) + 2 ≤ n := by omega
  refine pairUnif_dot_mode_mem hn hr' false ?_
  have h : ∀ i ∈ modeSet n, Real.sin ((2 * i : ℕ) * (Real.pi / n)) *
      (pairUnif n (n / 2 - 1 - ρ) ⬝ᵥ (if false then word 0 (2 * i) else word (2 * i) n)) =
      if i ≤ n / 2 - 1 - ρ then Real.sin ((2 * i : ℕ) * (Real.pi / n)) * (2 : ℝ)⁻¹ ^ (n - 2 * i) else 0 := by
    intro i _
    simp only [Bool.false_eq_true, ite_false]
    split_ifs with h
    · rw [pairUnif_dot_word hr' (by omega) (by omega)]
    · rw [pairUnif_dot_word_of_disjoint hr' (by omega), mul_zero]
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter, sineTail]
  refine Finset.sum_nbij' (fun i => n / 2 - i) (fun t => n / 2 - t) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, mem_modeSet, Finset.mem_Ico] at hi ⊢; omega
  · intro i hi
    simp only [Finset.mem_filter, mem_modeSet, Finset.mem_Ico] at hi ⊢; omega
  · intro i hi
    simp only [Finset.mem_filter, mem_modeSet] at hi; omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi; omega
  · intro i hi
    simp only [Finset.mem_filter, mem_modeSet] at hi
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [show 2 * (n / 2 - i) + n % 2 = n - 2 * i by omega, Nat.cast_sub (by omega), sub_mul,
      mul_div_cancel₀ _ hn', Real.sin_pi_sub]

/-! ## Bounds for the tails -/

theorem sineTail_nonneg {d M ρ : ℕ} (hn : 1 ≤ n) (h : 2 * M + d ≤ n + 2) : 0 ≤ sineTail d M (Real.pi / n) ρ :=
  Finset.sum_nonneg fun t ht => mul_nonneg
    (sin_len_nonneg hn (by have := Finset.mem_Ico.1 ht; omega)) (by positivity)

theorem sineTail_le (d M ρ : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    sineTail d M y ρ ≤ y * ((2 : ℝ)⁻¹ ^ d * ((1 / 4) ^ ρ * (2 * ρ / 3 + 8 / 9 + d / 3))) := by
  have h1 : ∀ k : ℕ, ∑ t ∈ Finset.Ico (ρ + 1) (ρ + 1 + k), ((2 * t + d : ℕ) : ℝ) * (1 / 4) ^ t +
      (1 / 4 : ℝ) ^ (ρ + k) * (2 * (ρ + k : ℕ) / 3 + 8 / 9 + d / 3) =
      (1 / 4) ^ ρ * (2 * ρ / 3 + 8 / 9 + d / 3) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← add_assoc (ρ + 1) k 1, Finset.sum_Ico_succ_top (by omega)]
      rw [show ρ + 1 + k = ρ + k + 1 by omega, show ρ + (k + 1) = ρ + k + 1 by omega, pow_succ]
      push_cast
      ring
  have h2 : ∀ t ∈ Finset.Ico (ρ + 1) M, Real.sin ((2 * t + d : ℕ) * y) * (2 : ℝ)⁻¹ ^ (2 * t + d) ≤
      y * (2 : ℝ)⁻¹ ^ d * (((2 * t + d : ℕ) : ℝ) * (1 / 4) ^ t) := by
    intro t _
    have e : (2 : ℝ)⁻¹ ^ (2 * t + d) = (2 : ℝ)⁻¹ ^ d * (1 / 4) ^ t := by
      rw [pow_add, pow_mul, mul_comm]; norm_num
    rw [e]
    calc _ ≤ ((2 * t + d : ℕ) * y) * ((2 : ℝ)⁻¹ ^ d * (1 / 4) ^ t) :=
          mul_le_mul_of_nonneg_right (Real.sin_le (by positivity)) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hy
  rw [← h1 M]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
    fun t _ _ => by positivity) (le_add_of_nonneg_right (by positivity))

theorem pi_div_le (hn : 16 ≤ n) : (Real.pi / n) ^ 2 ≤ 38554 / 1000000 := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.pi / n ≤ 3.1416 / 16 := by
    have := Real.pi_lt_d4
    gcongr
  have h0 : 0 ≤ Real.pi / n := by positivity
  calc (Real.pi / n) ^ 2 ≤ (3.1416 / 16) ^ 2 := by gcongr
    _ ≤ _ := by norm_num

/-- Lower bound from the three shortest words. -/
theorem le_sineTail_zero {d M : ℕ} (hn : 16 ≤ n) (hM : 4 ≤ M) (h : 2 * M + d ≤ n + 2) (hd : d < 2) :
    (if d = 0 then 7834 / 10000 else 5218 / 10000) * (Real.pi / n) ≤ sineTail d M (Real.pi / n) 0 := by
  have hn' : (0 : ℝ) < n := by positivity
  have hy : 0 < Real.pi / n := by positivity
  have hy2 := pi_div_le hn
  have hs := fun l : ℕ => Real.sin_ge_sub_cube (x := (l : ℝ) * (Real.pi / n)) (by positivity)
  have h1 : ∑ t ∈ Finset.Ico 1 4, Real.sin ((2 * t + d : ℕ) * (Real.pi / n)) * (2 : ℝ)⁻¹ ^ (2 * t + d) ≤
      sineTail d M (Real.pi / n) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hM) fun t ht _ => mul_nonneg
      (sin_len_nonneg (by omega) (by have := Finset.mem_Ico.1 ht; omega)) (by positivity)
  refine le_trans ?_ h1
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc := mul_le_mul_of_nonneg_left hy2 hy.le
  generalize Real.pi / n = y at *
  interval_cases d
  · have a := hs 2
    have b := hs 4
    have c := hs 6
    norm_num at a b c ⊢
    nlinarith only [a, b, c, hc, hy]
  · have a := hs 3
    have b := hs 5
    have c := hs 7
    norm_num at a b c ⊢
    nlinarith only [a, b, c, hc, hy]

/-! ## Numerical bounds -/

theorem cube_le_two_pow (hn : 16 ≤ n) : 16 * (n : ℝ) ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    rw [pow_succ (2 : ℝ)]
    have h : ((n : ℝ) + 1) ^ 3 ≤ 2 * n ^ 3 := by
      nlinarith [mul_self_nonneg ((n : ℝ) - 16), pow_pos (by linarith : (0 : ℝ) < n) 2]
    linarith

theorem two_pow_div_numLabels_le (hn : 16 ≤ n) : 2 ^ n / numLabels n ≤ 1 / (15 * (n : ℝ) ^ 3) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h := cube_le_two_pow hn
  have hN := numLabels_pos (n := n) (by omega)
  have h3 : (4096 : ℝ) ≤ n ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ n ^ 3 := by gcongr
  rw [div_le_div_iff₀ hN (by positivity), numLabels, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  nlinarith

theorem modeVal_one_ge (hn : 16 ≤ n) : 61555 / 100000 ≤ modeVal n 1 := by
  have h := pi_div_le hn
  have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / n)
  rw [modeVal, Nat.cast_one, mul_one, mul_pow]
  have h2 : (980723 / 1000000 : ℝ) ≤ Real.cos (Real.pi / n) := by linarith
  have h3 : (980723 / 1000000 : ℝ) ^ 2 ≤ Real.cos (Real.pi / n) ^ 2 := by gcongr
  norm_num at h3 ⊢
  linarith

theorem modeVal_sub_ge (hn : 16 ≤ n) : 1762 / 100 ≤ (modeVal n 1 - modeVal n 2) * (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by positivity
  have h := pi_div_le hn
  have hy : 0 < Real.pi / n := by positivity
  have h1 := Real.sin_ge_sub_cube hy.le
  have h2 := Real.sin_le hy.le
  have hs0 : 0 ≤ Real.sin (Real.pi / n) := by simpa using sin_len_nonneg (n := n) (l := 1) (by omega) (by omega)
  have e : modeVal n 1 - modeVal n 2 =
      16 / 25 * (Real.sin (Real.pi / n) ^ 2 * (3 - 4 * Real.sin (Real.pi / n) ^ 2)) := by
    rw [modeVal, modeVal, Nat.cast_one, mul_one, show Real.pi * (2 : ℕ) / n = 2 * (Real.pi / n) by push_cast; ring,
      Real.cos_two_mul, mul_pow, mul_pow, Real.cos_sq']
    ring
  have hpi : (9869 / 1000 : ℝ) ≤ (Real.pi / n) ^ 2 * n ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    have h3 := Real.pi_gt_d4
    have h4 : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by gcongr
    norm_num at h4 ⊢
    linarith
  rw [e]
  have h5 : Real.pi / n * (99357 / 100000) ≤ Real.sin (Real.pi / n) := by
    nlinarith only [h1, hy, mul_le_mul_of_nonneg_left h hy.le]
  have h6 : (Real.pi / n * (99357 / 100000)) ^ 2 ≤ Real.sin (Real.pi / n) ^ 2 := by gcongr
  have h7 : Real.sin (Real.pi / n) ^ 2 ≤ (Real.pi / n) ^ 2 := by gcongr
  have h8 : (28457 / 10000 : ℝ) ≤ 3 - 4 * Real.sin (Real.pi / n) ^ 2 := by linarith
  have h9 : (Real.pi / n * (99357 / 100000)) ^ 2 * (28457 / 10000) ≤
      Real.sin (Real.pi / n) ^ 2 * (3 - 4 * Real.sin (Real.pi / n) ^ 2) := by gcongr
  have h10 := mul_le_mul_of_nonneg_right h9 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
  rw [mul_pow] at h10
  linarith

theorem certConst_bound (hn : 16 ≤ n) : 0 ≤ (1 - modeVal n 1) * certConst n ∧
    (1 - modeVal n 1) * certConst n ≤ 5385 / 1000 := by
  have h := modeVal_one_ge hn
  have h1 : modeVal n 1 ≤ 1 := by
    rw [modeVal, mul_pow]
    have := Real.cos_sq_le_one (Real.pi * (1 : ℕ) / n)
    linarith
  have hd : (65536 : ℝ) ≤ 2 ^ n := by
    calc (65536 : ℝ) = 2 ^ 16 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hc : 0 ≤ certConst n ∧ certConst n ≤ 14003 / 1000 := by
    rw [certConst]
    generalize (2 : ℝ) ^ n = d at hd
    have h2 : 0 < (d - 2) * (d - 8) := mul_pos (by linarith) (by linarith)
    refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) h2.le, ?_⟩
    rw [div_le_iff₀ h2]
    nlinarith
  refine ⟨mul_nonneg (by linarith) hc.1, ?_⟩
  calc _ ≤ (38445 / 100000 : ℝ) * (14003 / 1000) := mul_le_mul (by linarith) hc.2 hc.1 (by norm_num)
    _ ≤ _ := by norm_num

/-! ## The weights -/

/-- The weights `a` on the first pair, `b` on the last pair, `g` on the pairs `2 ≤ r < m - 2`, and `0` on the two
others. -/
def pairWeight (m : ℕ) (a b g : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then a else if r = m - 1 then b else if r ∈ Finset.Ico 2 (m - 2) then g else 0

theorem abs_pairWeight (m : ℕ) (a b g : ℝ) (r : ℕ) : |pairWeight m a b g r| = pairWeight m |a| |b| |g| r := by
  simp only [pairWeight]; split_ifs <;> simp

theorem pairWeight_le {m : ℕ} {a b g W : ℝ} (ha : a ≤ W) (hb : b ≤ W) (hg : g ≤ W) (hW : 0 ≤ W) (r : ℕ) :
    pairWeight m a b g r ≤ W := by
  simp only [pairWeight]; split_ifs <;> assumption

theorem sum_pairWeight {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ} (hm : 5 ≤ m) (a b g : ℝ) (F : ℕ → V) :
    ∑ r ∈ Finset.range m, pairWeight m a b g r • F r =
      a • F 0 + b • F (m - 1) + g • ∑ r ∈ Finset.Ico 2 (m - 2), F r := by
  have h : ∀ r ∈ Finset.range m, pairWeight m a b g r • F r = (if r = 0 then a • F r else 0) +
      (if r = m - 1 then b • F r else 0) + (if r ∈ Finset.Ico 2 (m - 2) then g • F r else 0) := by
    intro r _
    simp only [pairWeight]
    by_cases h0 : r = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right (by omega), ite_eq_right (by rw [Finset.mem_Ico]; omega)]
      simp
    · by_cases h1 : r = m - 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1,
          ite_eq_right (by rw [Finset.mem_Ico]; omega)]
        simp
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]
        split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_left (Finset.mem_range.2 (by omega)), ← Finset.sum_filter,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

theorem sum_Ico_reflect' {V : Type*} [AddCommMonoid V] (m : ℕ) (f : ℕ → V) :
    ∑ r ∈ Finset.Ico 2 (m - 2), f (m - 1 - r) = ∑ r ∈ Finset.Ico 2 (m - 2), f r := by
  refine Finset.sum_nbij' (fun r => m - 1 - r) (fun r => m - 1 - r) ?_ ?_ ?_ ?_ ?_ <;> intro r hr <;>
    simp only [Finset.mem_Ico] at hr ⊢ <;> omega

theorem sum_pow_le (M : ℕ) : ∑ r ∈ Finset.Ico 2 M, (7 / 25 : ℝ) ^ r ≤ 49 / 450 := by
  have h : ∀ k : ℕ, ∑ r ∈ Finset.Ico 2 (2 + k), (7 / 25 : ℝ) ^ r + 25 / 18 * (7 / 25) ^ (2 + k) = 49 / 450 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [← ih, ← add_assoc 2 k 1, Finset.sum_Ico_succ_top (by omega), pow_succ]; ring
  rw [← h M]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
    fun t _ _ => by positivity) (le_add_of_nonneg_right (by positivity))

theorem sum_tail_le (d M : ℕ) :
    ∑ r ∈ Finset.Ico 2 M, (1 / 4 : ℝ) ^ r * (2 * r / 3 + 8 / 9 + d / 3) ≤ 11 / 54 + d / 36 := by
  have h : ∀ k : ℕ, ∑ r ∈ Finset.Ico 2 (2 + k), (1 / 4 : ℝ) ^ r * (2 * r / 3 + 8 / 9 + d / 3) +
      (1 / 4) ^ (2 + k) * (8 * (2 + k : ℕ) / 9 + 40 / 27 + 4 * d / 9) = 11 / 54 + d / 36 := by
    intro k
    induction k with
    | zero => simp only [add_zero, Finset.Ico_self, Finset.sum_empty]; push_cast; ring
    | succ k ih =>
      rw [← ih, ← add_assoc 2 k 1, Finset.sum_Ico_succ_top (by omega), pow_succ]; push_cast; ring
  rw [← h M]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
    fun t _ _ => by positivity) (le_add_of_nonneg_right (by positivity))

theorem quarter_pow_mul_le {j : ℕ} (hj : 7 ≤ j) : (1 / 4 : ℝ) ^ j * (2 * j / 3 + 8 / 9 + 1 / 3) ≤ 1 / 1000 := by
  have h : 1000 * ((j : ℝ) + 2) ≤ 4 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih => push_cast; rw [pow_succ]; linarith
  have h1 : (1 / 4 : ℝ) ^ j * 4 ^ j = 1 := by rw [← mul_pow]; norm_num
  have h2 : (0 : ℝ) < (1 / 4) ^ j := by positivity
  have h3 := mul_le_mul_of_nonneg_left h h2.le
  have h4 : (1 / 4 : ℝ) ^ j * (2 * j / 3 + 8 / 9 + 1 / 3) ≤ (1 / 4) ^ j * (j + 2) :=
    mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) h2.le
  linarith

/-- The error from the means, for `n ≥ 16`. -/
theorem mean_error_le (hn : 16 ≤ n) : n ^ 2 / 4 * (2 ^ n / numLabels n) * (Real.pi / n) ≤
    1 / (60 * n) * (Real.pi / n) := by
  have hn' : (0 : ℝ) < n := by positivity
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (two_pow_div_numLabels_le hn) (by positivity)).trans (le_of_eq ?_)
  field_simp
  norm_num

/-- The values that determine the weights: the first pair dominates the last one and the sum of the others. -/
theorem mode_values {d M : ℕ} (hn : 16 ≤ n) (hM : 4 ≤ M) (h : 2 * M + d ≤ n + 2) (hd : d < 2) {f : ℕ → ℝ}
    (hf : ∀ ρ < n / 2, f ρ ≤ sineTail d M (Real.pi / n) ρ ∧
      sineTail d M (Real.pi / n) ρ - n ^ 2 / 4 * (2 ^ n / numLabels n) * (Real.pi / n) ≤ f ρ) :
    0 < f 0 ∧ |f (n / 2 - 1)| ≤ 1 / 100 * f 0 ∧
      |∑ ρ ∈ Finset.Ico 2 (n / 2 - 2), f ρ| ≤ 262 / 1000 * f 0 := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 0 < Real.pi / n := by positivity
  have he := mean_error_le hn
  have h0 := le_sineTail_zero hn hM h hd
  have ht := fun ρ => sineTail_nonneg (ρ := ρ) (by omega : 1 ≤ n) h
  have hT := fun ρ => sineTail_le d M ρ hy.le
  have hS := sum_tail_le d (n / 2 - 2)
  have hq := quarter_pow_mul_le (j := n / 2 - 1) (by omega)
  have hlast := hf (n / 2 - 1) (by omega)
  have hfirst := hf 0 (by omega)
  have hsum1 : ∑ ρ ∈ Finset.Ico 2 (n / 2 - 2), f ρ ≤
      Real.pi / n * ((2 : ℝ)⁻¹ ^ d * (11 / 54 + d / 36)) := by
    refine (Finset.sum_le_sum fun ρ hρ => (hf ρ (by have := Finset.mem_Ico.1 hρ; omega)).1.trans (hT ρ)).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
  have hsum2 : -(1 / 120 * (Real.pi / n)) ≤ ∑ ρ ∈ Finset.Ico 2 (n / 2 - 2), f ρ := by
    have h1 : ∑ ρ ∈ Finset.Ico 2 (n / 2 - 2), -(1 / (60 * (n : ℝ)) * (Real.pi / n)) ≤
        ∑ ρ ∈ Finset.Ico 2 (n / 2 - 2), f ρ := by
      refine Finset.sum_le_sum fun ρ hρ => ?_
      linarith [(hf ρ (by have := Finset.mem_Ico.1 hρ; omega)).2, ht ρ]
    refine le_trans ?_ h1
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg, neg_le_neg_iff, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hy.le
    have h2 : ((n / 2 - 2 - 2 : ℕ) : ℝ) ≤ n / 2 := by
      have h3 : 2 * (n / 2 - 2 - 2) ≤ n := by omega
      have h4 : 2 * ((n / 2 - 2 - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
      linarith
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
    field_simp; norm_num
  have he2 : 1 / (60 * (n : ℝ)) * (Real.pi / n) ≤ 1 / 960 * (Real.pi / n) := by
    refine mul_le_mul_of_nonneg_right ?_ hy.le
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hT1 := hT (n / 2 - 1)
  have ht1 := ht (n / 2 - 1)
  generalize Real.pi / n = y at *
  have hq' : sineTail d M y (n / 2 - 1) ≤ y * (1 / 1000) := by
    refine hT1.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hq) hy.le)
    have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    gcongr
  interval_cases d
  · norm_num at h0 hsum1
    refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · norm_num at h0 hsum1
    refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem solve_two {P Q u v p q κ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hu : |u| ≤ 1 / 100 * P) (hv : |v| ≤ 1 / 100 * Q)
    (hp : |p| ≤ 262 / 1000 * P) (hq : |q| ≤ 262 / 1000 * Q) (hκ : 0 ≤ κ) :
    ∃ a b : ℝ, a * P + b * u = κ * p ∧ a * v + b * Q = κ * q ∧ |a| ≤ 265 / 1000 * κ ∧ |b| ≤ 265 / 1000 * κ := by
  have key : ∀ {P Q u v p q : ℝ}, 0 < P → 0 < Q → |u| ≤ 1 / 100 * P → |v| ≤ 1 / 100 * Q → |p| ≤ 262 / 1000 * P →
      |q| ≤ 262 / 1000 * Q → 0 < P * Q - u * v ∧ |p * Q - u * q| ≤ 265 / 1000 * (P * Q - u * v) := by
    intro P Q u v p q hP hQ hu hv hp hq
    have hPQ : 0 < P * Q := mul_pos hP hQ
    have h1 : |u * v| ≤ 1 / 10000 * (P * Q) := by
      rw [abs_mul]
      calc _ ≤ (1 / 100 * P) * (1 / 100 * Q) := mul_le_mul hu hv (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 : |p * Q| ≤ 262 / 1000 * (P * Q) := by
      rw [abs_mul, abs_of_pos hQ]
      calc _ ≤ (262 / 1000 * P) * Q := mul_le_mul_of_nonneg_right hp hQ.le
        _ = _ := by ring
    have h3 : |u * q| ≤ 262 / 100000 * (P * Q) := by
      rw [abs_mul]
      calc _ ≤ (1 / 100 * P) * (262 / 1000 * Q) := mul_le_mul hu hq (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h4 := (abs_le.1 h1).2
    have h5 := abs_sub (p * Q) (u * q)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hD, h1⟩ := key hP hQ hu hv hp hq
  obtain ⟨-, h2⟩ := key hQ hP hv hu hq hp
  rw [mul_comm Q P, mul_comm v u] at h2
  have hD' := hD.ne'
  have hb : ∀ {t : ℝ}, |t| ≤ 265 / 1000 * (P * Q - u * v) → |κ * (t / (P * Q - u * v))| ≤ 265 / 1000 * κ := by
    intro t ht
    rw [abs_mul, abs_of_nonneg hκ, abs_div, abs_of_pos hD, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hκ
    rwa [div_le_iff₀ hD]
  refine ⟨κ * ((p * Q - u * q) / (P * Q - u * v)), κ * ((q * P - v * p) / (P * Q - u * v)), ?_, ?_, hb h1, hb h2⟩
  · rw [show κ * ((p * Q - u * q) / (P * Q - u * v)) * P + κ * ((q * P - v * p) / (P * Q - u * v)) * u =
      κ * (p * (P * Q - u * v) / (P * Q - u * v)) by ring, mul_div_cancel_right₀ _ hD']
  · rw [show κ * ((p * Q - u * q) / (P * Q - u * v)) * v + κ * ((q * P - v * p) / (P * Q - u * v)) * Q =
      κ * (q * (P * Q - u * v) / (P * Q - u * v)) by ring, mul_div_cancel_right₀ _ hD']

/-- Weights with sum one that are orthogonal to the two modes. -/
theorem exists_weights (hn : 16 ≤ n) {κ : ℝ} (hκ : κ * ((n / 2 : ℕ) - 4) = 1) :
    ∃ a b g : ℝ, a + b + g * ((n / 2 : ℕ) - 4) = 1 ∧ |a| ≤ 306 / 1000 * κ ∧ |b| ≤ 306 / 1000 * κ ∧
      |g| ≤ 1153 / 1000 * κ ∧
      ∀ s, a * (pairUnif n 0 ⬝ᵥ mode n 1 s) + b * (pairUnif n (n / 2 - 1) ⬝ᵥ mode n 1 s) +
        g * ∑ r ∈ Finset.Ico 2 (n / 2 - 2), pairUnif n r ⬝ᵥ mode n 1 s = 0 := by
  have hk : (4 : ℝ) ≤ (n / 2 : ℕ) - 4 := by
    have : (8 : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast (by omega : 8 ≤ n / 2)
    linarith
  have hκ0 : 0 < κ := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by linarith : (0 : ℝ) ≤ (n / 2 : ℕ) - 4)
    linarith
  have hκ1 : κ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hk hκ0.le
    linarith
  have hL := mode_values (d := 0) (M := (n + 1) / 2) hn (by omega) (by omega) (by norm_num)
    (f := fun r => pairUnif n r ⬝ᵥ mode n 1 true) fun ρ hρ => pairUnif_dot_mode_true (by omega) (by omega)
  have hR := mode_values (d := n % 2) (M := n / 2) hn (by omega) (by omega) (by omega)
    (f := fun ρ => pairUnif n (n / 2 - 1 - ρ) ⬝ᵥ mode n 1 false) fun ρ hρ => pairUnif_dot_mode_false (by omega) hρ
  simp only [sum_Ico_reflect' (n / 2) fun r => pairUnif n r ⬝ᵥ mode n 1 false, Nat.sub_self, Nat.sub_zero] at hL hR
  obtain ⟨a, b, h1, h2, ha, hb⟩ := solve_two hL.1 hR.1 hL.2.1 hR.2.1 hL.2.2 hR.2.2 hκ0.le
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  have hσ : 8675 / 10000 ≤ 1 - a - b := by linarith
  have hσ0 : 0 < 1 - a - b := by linarith
  have hi : (1 - a - b)⁻¹ ≤ 1153 / 1000 := by
    rw [inv_le_comm₀ hσ0 (by norm_num)]; refine le_trans ?_ hσ; norm_num
  have hi0 : 0 < (1 - a - b)⁻¹ := inv_pos.2 hσ0
  have hbd : ∀ {t : ℝ}, |t| ≤ 265 / 1000 * κ → |-(t * (1 - a - b)⁻¹)| ≤ 306 / 1000 * κ := by
    intro t ht
    rw [abs_neg, abs_mul, abs_of_pos hi0]
    refine (mul_le_mul ht hi hi0.le (by positivity)).trans ?_
    linarith
  refine ⟨-(a * (1 - a - b)⁻¹), -(b * (1 - a - b)⁻¹), κ * (1 - a - b)⁻¹, ?_, hbd ha, hbd hb, ?_, ?_⟩
  · rw [mul_right_comm κ, hκ]; field_simp; ring
  · rw [abs_mul, abs_of_pos hκ0, abs_of_pos hi0, mul_comm]
    exact mul_le_mul_of_nonneg_right hi hκ0.le
  · intro s
    cases s
    · linear_combination (-(1 - a - b)⁻¹) * h2
    · linear_combination (-(1 - a - b)⁻¹) * h1

theorem mul_quarter_pow_le (l : ℕ) : (l : ℝ) * (1 / 4) ^ l ≤ 1 / 4 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · norm_num
    · have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have h2 : (0 : ℝ) < (1 / 4) ^ l := by positivity
      push_cast
      rw [pow_succ]
      nlinarith

/-- The inner product of a centred word with a weight on the pairs of total mass one. -/
theorem abs_cutWord_dot_le (hn : 16 ≤ n) {w : ℕ → ℝ} {W : ℝ} (hw : ∀ r, |w r| ≤ W)
    (h1 : ∑ r ∈ Finset.range (n / 2), w r = 1) {e : ℕ × ℕ} (he : e ∈ innerPairs n) :
    |cutWord n e.1 e.2 ⬝ᵥ ∑ r ∈ Finset.range (n / 2), w r • pairUnif n r| ≤ W / 4 + 1 / (15 * (n : ℝ) ^ 3) := by
  obtain ⟨i, j⟩ := e
  have hij := mem_innerPairs.1 he
  simp only at hij ⊢
  have hW : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hN := numLabels_pos (n := n) (by omega)
  have hr : ∀ r ∈ Finset.range (n / 2), 2 * r + 2 ≤ n := fun r hr => by have := Finset.mem_range.1 hr; omega
  have e1 : cutWord n i j ⬝ᵥ ∑ r ∈ Finset.range (n / 2), w r • pairUnif n r =
      ∑ r ∈ Finset.range (n / 2), w r * (pairUnif n r ⬝ᵥ word (2 * i) (2 * j)) -
        (∑ p : PauliLabel n, word (2 * i) (2 * j) p) / numLabels n := by
    rw [cutWord, show min (2 * j) n = 2 * j by omega, dotProduct_comm, sum_dotProduct,
      Finset.sum_congr rfl fun r h => by rw [smul_dotProduct, pairUnif_dot_cword (hr r h), smul_eq_mul, mul_sub],
      Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  have h2 : |∑ r ∈ Finset.range (n / 2), w r * (pairUnif n r ⬝ᵥ word (2 * i) (2 * j))| ≤ W / 4 := by
    have h3 : ∀ r ∈ Finset.range (n / 2), |w r * (pairUnif n r ⬝ᵥ word (2 * i) (2 * j))| ≤
        if r ∈ Finset.Ico i j then W * (1 / 4) ^ (j - i) else 0 := by
      intro r h
      by_cases hm : r ∈ Finset.Ico i j
      · have hm' := Finset.mem_Ico.1 hm
        have e2 : (2 : ℝ)⁻¹ ^ (2 * j - 2 * i) = (1 / 4) ^ (j - i) := by
          rw [← Nat.mul_sub, pow_mul]; norm_num
        rw [ite_eq_left hm, pairUnif_dot_word (hr r h) (by omega) (by omega), e2, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) ^ (j - i))]
        exact mul_le_mul_of_nonneg_right (hw r) (by positivity)
      · rw [Finset.mem_Ico] at hm
        rw [ite_eq_right (by rwa [Finset.mem_Ico]), pairUnif_dot_word_of_disjoint (hr r h) (by omega), mul_zero,
          abs_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h3).trans ?_)
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ico i j)
      (fun r hr => (Finset.mem_filter.1 hr).2) fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left (mul_quarter_pow_le (j - i)) hW
    linarith
  have h4 : (∑ p : PauliLabel n, word (2 * i) (2 * j) p) / numLabels n ≤ 1 / (15 * (n : ℝ) ^ 3) := by
    refine le_trans ?_ (two_pow_div_numLabels_le hn)
    gcongr
    exact (sum_word_le (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h5 : 0 ≤ (∑ p : PauliLabel n, word (2 * i) (2 * j) p) / numLabels n :=
    div_nonneg (sum_word_nonneg (by omega)) hN.le
  rw [e1]
  have h6 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (15 * (n : ℝ) ^ 3) by positivity]⟩

theorem onLayer_of_pairUnif_ne_zero {r : ℕ} (hr : 2 * r + 2 ≤ n) {p : PauliLabel n} (h : pairUnif n r p ≠ 0) :
    OnLayer 0 p := by
  have h1 : p ≠ 0 ∧ ∀ k : Fin n, p k ≠ 0 → 2 * r ≤ k.1 ∧ k.1 < 2 * r + 2 := by
    by_contra h2
    exact h (by simp only [pairUnif, Pi.smul_apply, word, ite_eq_right h2, smul_zero])
  refine ⟨⟨2 * r, by omega⟩, by simp only; omega, fun k hL hR => ?_⟩
  by_contra h2
  have h3 := h1.2 k h2
  rcases (show k.1 = 2 * r ∨ k.1 = 2 * r + 1 by omega) with h4 | h4
  · exact hL (Fin.ext h4)
  · exact hR (Fin.ext h4)

/-- The final inequality. -/
theorem certificate_value {κ ν gap Z V L A : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4) (hν : 0 < ν)
    (hνκ : ν * κ ≤ 17 / 4) (hgap : 1762 / 100 ≤ gap * ν ^ 2) (hZ0 : Z = 1196 / 1000) (hV : V = 289 / 1000 * κ)
    (hL : L = 231 / 1000 * κ) (hA : A ≤ 5385 / 1000) :
    A * (Z * V + L ^ 2 / gap + Z * (L / 2)) ≤ 1 := by
  have hg : 0 < gap := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (sq_nonneg ν)
    linarith
  have h1 : (ν * κ) ^ 2 ≤ (17 / 4) ^ 2 := by gcongr
  have h2 : κ ^ 2 ≤ 10252 / 10000 * gap := by
    have h3 : 1762 / 100 * κ ^ 2 ≤ gap * (ν * κ) ^ 2 := by
      calc _ ≤ gap * ν ^ 2 * κ ^ 2 := mul_le_mul_of_nonneg_right hgap (sq_nonneg κ)
        _ = _ := by ring
    have h4 := mul_le_mul_of_nonneg_left h1 hg.le
    linarith
  have h3 : L ^ 2 / gap ≤ 548 / 10000 := by
    rw [div_le_iff₀ hg, hL, mul_pow]; linarith
  have h4 : Z * V + L ^ 2 / gap + Z * (L / 2) ≤ 1760 / 10000 := by
    rw [hZ0, hV]; rw [hL] at h3 ⊢; linarith
  have h5 : 0 ≤ Z * V + L ^ 2 / gap + Z * (L / 2) := by
    rw [hZ0, hV, hL]; positivity
  calc _ ≤ (5385 / 1000 : ℝ) * (1760 / 10000) := mul_le_mul hA h4 h5 (by norm_num)
    _ ≤ 1 := by norm_num

/-! ## The certificate -/

/-- The certificate for chains of at least sixteen qubits. The weight lives on the edges `(2 r, 2 r + 1)` with
`2 ≤ r < ⌊n / 2⌋ - 2`, where it is uniform, and on the first and the last of these edges, where it is chosen so that the
weight is orthogonal to the two sine modes with eigenvalue `((4/5) cos (π / n)) ^ 2`. -/
theorem labelCertificate_large (hn : 16 ≤ n) : LabelCertificate n (4 / 5 * Real.cos (Real.pi / n)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hm8 : 8 ≤ n / 2 := by omega
  have hk : (4 : ℝ) ≤ (n / 2 : ℕ) - 4 := by
    have : (8 : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast hm8
    linarith
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = ((n / 2 : ℕ) - 4 : ℝ)⁻¹ := ⟨_, rfl⟩
  have hκ : κ * ((n / 2 : ℕ) - 4) = 1 := by rw [hκd]; exact inv_mul_cancel₀ (by linarith)
  have hκ0 : 0 < κ := by rw [hκd]; exact inv_pos.2 (by linarith)
  have hκ1 : κ ≤ 1 / 4 := by linarith [mul_le_mul_of_nonneg_left hk hκ0.le]
  have hnκ : n * κ ≤ 17 / 4 := by
    have h1 : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have h2 := mul_le_mul_of_nonneg_right h1 hκ0.le
    linarith
  have hκn : 1 / (15 * (n : ℝ) ^ 3) ≤ 5 / 10000 * κ := by
    have h1 : 2 * (((n / 2 : ℕ) : ℝ) - 4) ≤ n := by
      have : (2 : ℝ) * (n / 2 : ℕ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
      linarith
    have h2 : 2 ≤ n * κ := by linarith [mul_le_mul_of_nonneg_right h1 hκ0.le]
    have h3 : (256 : ℝ) ≤ n ^ 2 := by
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have h4 : 256 * 2 ≤ (n : ℝ) ^ 2 * (n * κ) := mul_le_mul h3 h2 (by norm_num) (by positivity)
    have h5 : 5 / 10000 * κ * (15 * (n : ℝ) ^ 3) = 75 / 10000 * ((n : ℝ) ^ 2 * (n * κ)) := by ring
    rw [h5]; linarith
  obtain ⟨a, b, g, hsum, ha, hb, hg, hort⟩ := exists_weights hn hκ
  have hsumw : ∑ r ∈ Finset.range (n / 2), pairWeight (n / 2) a b g r = 1 := by
    have h := sum_pairWeight (m := n / 2) (by omega) a b g fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h
    rw [h, ← hsum, show n / 2 - 2 - 2 = n / 2 - 4 by omega, Nat.cast_sub (by omega)]
    norm_num
  obtain ⟨x, hx⟩ : ∃ x : PauliLabel n → ℝ, x = ∑ r ∈ Finset.range (n / 2), pairWeight (n / 2) a b g r • pairUnif n r :=
    ⟨_, rfl⟩
  have hr : ∀ r ∈ Finset.range (n / 2), 2 * r + 2 ≤ n := fun r hr => by have := Finset.mem_range.1 hr; omega
  have hx0 : x 0 = 0 := by rw [hx]; simp [pairUnif_apply_zero]
  have hxs : ∑ p, x p = 1 := by
    simp only [hx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, ← hsumw]
    refine Finset.sum_congr rfl fun r h => ?_
    rw [← Finset.mul_sum, sum_pairUnif (hr r h), mul_one]
  have hxo : ∀ s, x ⬝ᵥ mode n 1 s = 0 := by
    intro s
    rw [hx, sum_pairWeight (by omega), add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, sum_dotProduct]
    exact hort s
  -- the three bounds
  have hθ : (7 / 25 : ℝ) ^ (n / 2 - 1) ≤ 2 / 10000 := by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 7 ≤ n / 2 - 1)).trans ?_
    norm_num
  have hθ0 : (0 : ℝ) ≤ (7 / 25 : ℝ) ^ (n / 2 - 1) := by positivity
  have hpot : ∀ r, r < n / 2 → pot n r (r + 1) = (7 / 25) ^ r + (7 / 25) ^ (n / 2 - 1 - r) := fun r hr => by
    rw [pot, show (n - 2 * (r + 1)) / 2 = n / 2 - 1 - r by omega]
  have hL : 4 / 15 * ∑ r ∈ Finset.range (n / 2), |pairWeight (n / 2) a b g r| * pot n r (r + 1) ≤ 231 / 1000 * κ := by
    have h := sum_pairWeight (m := n / 2) (by omega) |a| |b| |g| fun r => pot n r (r + 1)
    simp only [smul_eq_mul, ← abs_pairWeight] at h
    have h1 : ∑ r ∈ Finset.Ico 2 (n / 2 - 2), pot n r (r + 1) ≤ 49 / 225 := by
      rw [Finset.sum_congr rfl fun r hr => hpot r (by have := Finset.mem_Ico.1 hr; omega), Finset.sum_add_distrib,
        sum_Ico_reflect' (n / 2) fun r => (7 / 25 : ℝ) ^ r]
      linarith [sum_pow_le (n / 2 - 2)]
    have h10 : 0 ≤ ∑ r ∈ Finset.Ico 2 (n / 2 - 2), pot n r (r + 1) := Finset.sum_nonneg fun _ _ => pot_nonneg _ _ _
    have h2 : pot n 0 (0 + 1) ≤ 10002 / 10000 := by
      rw [hpot 0 (by omega), pow_zero, Nat.sub_zero]; linarith
    have h3 : pot n (n / 2 - 1) (n / 2 - 1 + 1) ≤ 10002 / 10000 := by
      rw [hpot _ (by omega), Nat.sub_self, pow_zero]; linarith
    have h4 := mul_le_mul ha h2 (pot_nonneg _ _ _) (by positivity)
    have h5 := mul_le_mul hb h3 (pot_nonneg _ _ _) (by positivity)
    have h6 := mul_le_mul hg h1 h10 (by positivity)
    rw [h]; linarith
  have hZ : 3645 / 1000 * (4 / 15 * ∑ r ∈ Finset.range (n / 2), isInner n r (r + 1) * |pairWeight (n / 2) a b g r|) ≤
      1196 / 1000 := by
    have h := sum_pairWeight (m := n / 2) (by omega) |a| |b| |g| fun r => isInner n r (r + 1)
    simp only [smul_eq_mul, ← abs_pairWeight] at h
    have h0 : ∀ a b, isInner n a b ≤ 1 := fun a b => by rw [isInner]; split_ifs <;> norm_num
    have h1 : ∑ r ∈ Finset.Ico 2 (n / 2 - 2), isInner n r (r + 1) ≤ (n / 2 : ℕ) - 4 := by
      refine (Finset.sum_le_sum fun r _ => h0 r (r + 1)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, show n / 2 - 2 - 2 = n / 2 - 4 by omega,
        Nat.cast_sub (by omega)]
      norm_num
    have h2 : isInner n 0 (0 + 1) = 0 := by
      rw [isInner, ite_eq_right]; intro h'; exact absurd (mem_innerPairs.1 h').1 (lt_irrefl 0)
    have h3 := mul_le_mul_of_nonneg_left (h0 (n / 2 - 1) (n / 2 - 1 + 1)) (abs_nonneg b)
    have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg g)
    have h5 := mul_le_mul_of_nonneg_right hg (by linarith : (0 : ℝ) ≤ (n / 2 : ℕ) - 4)
    rw [Finset.sum_congr rfl fun r _ => mul_comm (isInner n r (r + 1)) _, h, h2]
    rw [mul_assoc, hκ] at h5
    linarith
  have hV : ∀ e ∈ innerPairs n, |cutWord n e.1 e.2 ⬝ᵥ x| ≤ 289 / 1000 * κ := by
    intro e he
    rw [hx]
    refine (abs_cutWord_dot_le hn (W := 1153 / 1000 * κ) (fun r => ?_) hsumw he).trans (by linarith)
    rw [abs_pairWeight]
    exact pairWeight_le (by linarith) (by linarith) hg (by positivity) r
  obtain ⟨z, hz0, hzs, hzl, hze, hzb⟩ := exists_solution hn (by linarith [modeVal_one_ge hn]) _ hx hxo hL hZ hV
    (by positivity)
  have hc : (4 / 5 * Real.cos (Real.pi / n)) ^ 2 = modeVal n 1 := by rw [modeVal, Nat.cast_one, mul_one]
  refine ⟨x, z, hx0, fun p hp => ?_, hxs, hz0, hzs, hzl, fun p hp => ?_, ?_⟩
  · rw [hx, Finset.sum_apply] at hp
    obtain ⟨r, h, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact onLayer_of_pairUnif_ne_zero (hr r h) (right_ne_zero_of_mul hne)
  · have h := congrFun hze p
    rw [twoLayerAvg_apply] at h
    rw [hc]
    refine h.trans ?_
    rw [centered, ite_eq_right hp, hxs, one_div]
  · rw [hc]
    have hA := certConst_bound hn
    refine (mul_le_mul_of_nonneg_left hzb hA.1).trans ?_
    exact certificate_value hκ0 hκ1 hn0 hnκ (modeVal_sub_ge hn) rfl rfl rfl hA.2

end PathGap.Qubit

end
