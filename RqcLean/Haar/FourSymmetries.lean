import RqcLean.Haar.Index
import RqcLean.Haar.NegativeMoment
import RqcLean.Haar.Poincare.ShortLog
import RqcLean.Probability.MeasurableSection

/-!
# Every unitary matrix is a product of four symmetries and a phase

A symmetry is a unitary matrix `r` with `r² = 1`, so `r = 1 - 2 p` with a projection `p`.

* `exists_four_symmetries`: every unitary matrix is `c r₀ r₁ r₂ r₃` with symmetries `r_j` and `|c| = 1`.
* **`exists_measurable_four_symmetries`**: the symmetries can be chosen as measurable functions of the matrix.

**Proof idea.** Diagonalise the matrix, and choose the phase such that the eigenvalues `l₀, …, l_{N-1}` have product
one. Let `m_k = l₀ ⋯ l_{k-1}`, so `m₀ = m_N = 1`. Then `diag(l)` is the product of
`diag(m₁, m₁⁻¹, m₃, m₃⁻¹, …)` and `diag(1, m₂, m₂⁻¹, m₄, m₄⁻¹, …)`. A diagonal matrix whose entries of modulus one come
in pairs `m, m⁻¹` is a product of two symmetries, because
`diag(m, m⁻¹) = !![0, m; m⁻¹, 0] * !![0, 1; 1, 0]`. The measurable choice is `exists_measurable_section`.
-/

open Matrix MeasureTheory

namespace Rqc

section Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Let `σ` be an involution and `w i * w (σ i) = 1` with `|w i| = 1`. Then `diag(w)` is a product of two symmetries. -/
theorem exists_symmetries_mul_eq_diagonal {σ : ι → ι} (hσ : ∀ i, σ (σ i) = i) {w : ι → ℂ} (h1 : ∀ i, ‖w i‖ = 1)
    (h2 : ∀ i, w i * w (σ i) = 1) :
    ∃ r s : UGι ι, r * r = 1 ∧ s * s = 1 ∧ ((r * s : UGι ι) : Matrix ι ι ℂ) = diagonal w := by
  let A : (ι → ℂ) → Matrix ι ι ℂ := fun w => Matrix.of fun i j => if j = σ i then w i else 0
  have hA : ∀ w w' : ι → ℂ, A w * A w' = diagonal fun i => w i * w' (σ i) := fun w w' => by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · by_cases h : i = j
      · subst h
        simp [A, hσ]
      · simp [A, hσ, h, Ne.symm h]
    · intro k _ hk
      simp [A, hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hstar : ∀ w : ι → ℂ, (∀ i, ‖w i‖ = 1) → (∀ i, w i * w (σ i) = 1) → (A w)ᴴ = A w := fun w h1 h2 => by
    have h3 : ∀ i, star (w (σ i)) = w i := fun i => by
      have h4 : w (σ i) * star (w (σ i)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1, one_pow, Complex.ofReal_one]
      calc star (w (σ i)) = w i * w (σ i) * star (w (σ i)) := by rw [h2, one_mul]
        _ = w i := by rw [mul_assoc, h4, mul_one]
    ext i j
    rw [Matrix.conjTranspose_apply]
    by_cases h : j = σ i
    · subst h
      simp [A, hσ, h3]
    · have h' : i ≠ σ j := fun h'' => h (by rw [h'', hσ])
      simp [A, h, h']
  have hone : ∀ w : ι → ℂ, (∀ i, w i * w (σ i) = 1) → A w * A w = 1 := fun w h2 => by
    rw [hA]
    simp only [h2]
    exact diagonal_one
  have hU : ∀ w : ι → ℂ, (∀ i, ‖w i‖ = 1) → (∀ i, w i * w (σ i) = 1) → A w ∈ unitaryGroup ι ℂ := fun w h1 h2 => by
    rw [mem_unitaryGroup_iff_mul_conjTranspose, hstar w h1 h2, hone w h2]
  have k1 : ∀ i : ι, ‖(fun _ : ι => (1 : ℂ)) i‖ = 1 := fun _ => norm_one
  have k2 : ∀ i : ι, (fun _ : ι => (1 : ℂ)) i * (fun _ : ι => (1 : ℂ)) (σ i) = 1 := fun _ => one_mul 1
  refine ⟨⟨A w, hU w h1 h2⟩, ⟨A fun _ => 1, hU _ k1 k2⟩, Subtype.ext (hone w h2), Subtype.ext (hone _ k2), ?_⟩
  change A w * A (fun _ => 1) = _
  rw [hA]
  simp only [mul_one]

end Pairs

/-- The involution of `{0, …, N - 1}` that exchanges `i` and `i + 1` for `i ≡ p` modulo 2, as far as `i + 1 < N`. -/
def pairShift (N p : ℕ) (i : Fin N) : Fin N :=
  if i.val % 2 = p then (if h : i.val + 1 < N then ⟨i.val + 1, h⟩ else i) else ⟨i.val - 1, by omega⟩

theorem pairShift_val (N p : ℕ) (i : Fin N) :
    (pairShift N p i).val = if i.val % 2 = p then (if i.val + 1 < N then i.val + 1 else i.val) else i.val - 1 := by
  unfold pairShift
  split_ifs <;> rfl

theorem pairShift_pairShift {N p : ℕ} (hp : p < 2) (i : Fin N) : pairShift N p (pairShift N p i) = i := by
  apply Fin.ext
  have hi := i.2
  by_cases h : i.val % 2 = p
  · by_cases h' : i.val + 1 < N
    · have e : (pairShift N p i).val = i.val + 1 := by rw [pairShift_val, ite_eq_left h, ite_eq_left h']
      have h2 : ¬(i.val + 1) % 2 = p := by omega
      rw [pairShift_val, e, ite_eq_right h2]
      omega
    · have e : (pairShift N p i).val = i.val := by rw [pairShift_val, ite_eq_left h, ite_eq_right h']
      rw [pairShift_val, e, ite_eq_left h, ite_eq_right h']
  · have e : (pairShift N p i).val = i.val - 1 := by rw [pairShift_val, ite_eq_right h]
    rw [pairShift_val, e]
    split_ifs <;> omega

/-- A diagonal unitary matrix of determinant one is a product of four symmetries. -/
theorem exists_symmetries_mul_eq_diagonal_of_prod_eq_one {N : ℕ} {l : Fin N → ℂ} (h1 : ∀ i, ‖l i‖ = 1)
    (hl : ∏ i, l i = 1) :
    ∃ r : Fin 4 → UGι (Fin N), (∀ j, r j * r j = 1) ∧
      ((r 0 * r 1 * r 2 * r 3 : UGι (Fin N)) : Matrix (Fin N) (Fin N) ℂ) = diagonal l := by
  -- the partial products
  let m : ℕ → ℂ := fun k => ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), l i
  have hmn : ∀ k, ‖m k‖ = 1 := fun k => by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => h1 i
  have hm0 : ∀ k, m k ≠ 0 := fun k h => by
    have h2 := hmn k
    rw [h, norm_zero] at h2
    exact zero_ne_one h2
  have hmz : m 0 = 1 := by
    have h2 : Finset.univ.filter (fun i : Fin N => i.val < 0) = ∅ := Finset.filter_eq_empty_iff.2 fun i _ => by omega
    change ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < 0), l i = 1
    rw [h2, Finset.prod_empty]
  have hmN : m N = 1 := by
    have h2 : Finset.univ.filter (fun i : Fin N => i.val < N) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => i.2
    change ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < N), l i = 1
    rw [h2, hl]
  have hms : ∀ i : Fin N, m (i.val + 1) = l i * m i.val := fun i => by
    have h2 : Finset.univ.filter (fun j : Fin N => j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin N => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    change ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val < i.val + 1), l j = _
    rw [h2, Finset.prod_insert (by simp)]
  -- the two diagonal matrices
  let w : ℕ → ℕ → ℂ := fun p k => if k % 2 = p then m (k + 1) else (m k)⁻¹
  have hwp : ∀ {p k}, k % 2 = p → w p k = m (k + 1) := fun h => ite_eq_left h
  have hwn : ∀ {p k}, ¬k % 2 = p → w p k = (m k)⁻¹ := fun h => ite_eq_right h
  have hw1 : ∀ p k, ‖w p k‖ = 1 := fun p k => by
    by_cases h : k % 2 = p
    · rw [hwp h, hmn]
    · rw [hwn h, norm_inv, hmn, inv_one]
  have hw2 : ∀ p, p < 2 → ∀ i : Fin N, w p i.val * w p (pairShift N p i).val = 1 := fun p hp i => by
    have hi := i.2
    by_cases h : i.val % 2 = p
    · by_cases h' : i.val + 1 < N
      · have e : (pairShift N p i).val = i.val + 1 := by rw [pairShift_val, ite_eq_left h, ite_eq_left h']
        have h2 : ¬(i.val + 1) % 2 = p := by omega
        rw [e, hwp h, hwn h2, mul_inv_cancel₀ (hm0 _)]
      · have e : (pairShift N p i).val = i.val := by rw [pairShift_val, ite_eq_left h, ite_eq_right h']
        have h2 : i.val + 1 = N := by omega
        rw [e, hwp h, h2, hmN, mul_one]
    · have e : (pairShift N p i).val = i.val - 1 := by rw [pairShift_val, ite_eq_right h]
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · have h2 : i.val - 1 = i.val := by omega
        rw [e, h2, hwn h, h0, hmz, inv_one, mul_one]
      · have h2 : (i.val - 1) % 2 = p := by omega
        rw [e, hwn h, hwp h2, Nat.sub_add_cancel h0, inv_mul_cancel₀ (hm0 _)]
  have hw3 : ∀ i : Fin N, w 0 i.val * w 1 i.val = l i := fun i => by
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h
    · rw [hwp h, hwn (p := 1) (by omega), hms, mul_assoc, mul_inv_cancel₀ (hm0 _), mul_one]
    · rw [hwn (p := 0) (by omega), hwp h, hms, mul_comm, mul_assoc, mul_inv_cancel₀ (hm0 _), mul_one]
  obtain ⟨r₀, r₁, e0, e1, h01⟩ := exists_symmetries_mul_eq_diagonal
    (pairShift_pairShift (N := N) (p := 0) (by norm_num))
    (w := fun i => w 0 i.val) (fun i => hw1 0 _) (hw2 0 (by norm_num))
  obtain ⟨r₂, r₃, e2, e3, h23⟩ := exists_symmetries_mul_eq_diagonal
    (pairShift_pairShift (N := N) (p := 1) (by norm_num))
    (w := fun i => w 1 i.val) (fun i => hw1 1 _) (hw2 1 (by norm_num))
  refine ⟨![r₀, r₁, r₂, r₃], fun j => ?_, ?_⟩
  · fin_cases j
    exacts [e0, e1, e2, e3]
  · change ((r₀ * r₁ * r₂ * r₃ : UGι (Fin N)) : Matrix (Fin N) (Fin N) ℂ) = diagonal l
    rw [mul_assoc, UnitaryGroup.mul_val, h01, h23, diagonal_mul_diagonal]
    simp only [hw3]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every unitary matrix on `Fin N` is a product of a phase and four symmetries. -/
theorem exists_four_symmetries_fin {N : ℕ} (U : UGι (Fin N)) :
    ∃ (c : ℂ) (r : Fin 4 → UGι (Fin N)), ‖c‖ = 1 ∧ (∀ j, r j * r j = 1) ∧
      (U : Matrix (Fin N) (Fin N) ℂ) = c • ((r 0 * r 1 * r 2 * r 3 : UGι (Fin N)) : Matrix (Fin N) (Fin N) ℂ) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    exact ⟨1, fun _ => 1, norm_one, fun _ => one_mul 1, Subsingleton.elim _ _⟩
  obtain ⟨H, hH, hexp⟩ := Poincare.exists_log_unitary (U : Matrix (Fin N) (Fin N) ℂ) U.2
  obtain ⟨V, a, ha⟩ := exists_unitary_diagonal (C := H) hH
  have hV : (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
    mul_conjTranspose_self_of_mem_unitaryGroup V.2
  rw [ha, Poincare.exp_conj_diag _ hV] at hexp
  -- divide by the phase
  set b : ℝ := (∑ i, a i) / N with hb
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  let l : Fin N → ℂ := fun i => Complex.exp ((a i - b : ℝ) * Complex.I)
  have hl1 : ∀ i, ‖l i‖ = 1 := fun i => Complex.norm_exp_ofReal_mul_I _
  have hl : ∏ i, l i = 1 := by
    have h1 : ∑ i, (a i - b) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hb,
        mul_div_cancel₀ _ hN0, sub_self]
    change ∏ i, Complex.exp ((a i - b : ℝ) * Complex.I) = 1
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, h1, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  obtain ⟨r, hr, hrl⟩ := exists_symmetries_mul_eq_diagonal_of_prod_eq_one hl1 hl
  refine ⟨Complex.exp ((b : ℝ) * Complex.I), fun j => V * r j * V⁻¹, Complex.norm_exp_ofReal_mul_I _, fun j => ?_, ?_⟩
  · calc V * r j * V⁻¹ * (V * r j * V⁻¹) = V * (r j * r j) * V⁻¹ := by group
      _ = 1 := by rw [hr, mul_one, mul_inv_cancel]
  · have h1 : V * r 0 * V⁻¹ * (V * r 1 * V⁻¹) * (V * r 2 * V⁻¹) * (V * r 3 * V⁻¹) =
        V * (r 0 * r 1 * r 2 * r 3) * V⁻¹ := by group
    have h2 : ((V * (r 0 * r 1 * r 2 * r 3) * V⁻¹ : UGι (Fin N)) : Matrix (Fin N) (Fin N) ℂ) =
        (V : Matrix (Fin N) (Fin N) ℂ) * diagonal l * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
      rw [← hrl]
      rfl
    rw [h1, h2, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul, ← hexp]
    congr 3
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- **Every unitary matrix is a product of a phase and four symmetries.** -/
theorem exists_four_symmetries (U : UGι ι) :
    ∃ (c : ℂ) (r : Fin 4 → UGι ι), ‖c‖ = 1 ∧ (∀ j, r j * r j = 1) ∧
      (U : Matrix ι ι ℂ) = c • ((r 0 * r 1 * r 2 * r 3 : UGι ι) : Matrix ι ι ℂ) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨c, r, hc, hr, h⟩ := exists_four_symmetries_fin (reindexUG e U)
  refine ⟨c, fun j => reindexUG e.symm (r j), hc, fun j => by rw [← map_mul, hr, map_one], ?_⟩
  rw [← map_mul, ← map_mul, ← map_mul]
  ext i j
  have h1 := congrFun (congrFun h (e i)) (e j)
  rw [coe_reindexUG, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
  rw [h1, Matrix.smul_apply, Matrix.smul_apply, coe_reindexUG, reindex_apply, submatrix_apply, Equiv.symm_symm]

/-- **The four symmetries can be chosen measurably.** -/
theorem exists_measurable_four_symmetries (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ r : UGι ι → Fin 4 → UGι ι, (∀ j, Measurable fun U => r U j) ∧ (∀ U j, r U j * r U j = 1) ∧
      ∀ U, ∃ c : ℂ, ‖c‖ = 1 ∧
        (U : Matrix ι ι ℂ) = c • ((r U 0 * r U 1 * r U 2 * r U 3 : UGι ι) : Matrix ι ι ℂ) := by
  let S : Set (Metric.sphere (0 : ℂ) 1 × (Fin 4 → UGι ι)) := {x | ∀ j, x.2 j * x.2 j = 1}
  have hSc : IsClosed S := by
    have h1 : S = ⋂ j, {x | x.2 j * x.2 j = 1} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h1]
    refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
    have h2 : Continuous fun x : Metric.sphere (0 : ℂ) 1 × (Fin 4 → UGι ι) => x.2 j :=
      (continuous_apply j).comp continuous_snd
    exact h2.mul h2
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc.isCompact
  have hcs : ∀ c : Metric.sphere (0 : ℂ) 1, ‖(c : ℂ)‖ = 1 := fun c => by simpa using c.2
  have hmem : ∀ (c : Metric.sphere (0 : ℂ) 1) (g : UGι ι), (c : ℂ) • (g : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := by
    intro c g
    rw [mem_unitaryGroup_iff_mul_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_conjTranspose_self_of_mem_unitaryGroup g.2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hcs c, one_pow, Complex.ofReal_one, one_smul]
  let F : S → UGι ι := fun x =>
    ⟨(x.1.1 : ℂ) • ((x.1.2 0 * x.1.2 1 * x.1.2 2 * x.1.2 3 : UGι ι) : Matrix ι ι ℂ), hmem _ _⟩
  have hcoord : ∀ j, Continuous fun x : S => x.1.2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun x : S => (x.1.1 : ℂ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous fun x : S => x.1.2 0 * x.1.2 1 * x.1.2 2 * x.1.2 3 :=
      (((hcoord 0).mul (hcoord 1)).mul (hcoord 2)).mul (hcoord 3)
    exact h1.smul (continuous_subtype_val.comp h2)
  have hs : Function.Surjective F := fun U => by
    obtain ⟨c, r, hc, hr, h⟩ := exists_four_symmetries U
    exact ⟨⟨(⟨c, by simpa using hc⟩, r), hr⟩, Subtype.ext h.symm⟩
  obtain ⟨s, hsm, hsF⟩ := exists_measurable_section hF hs
  refine ⟨fun U => (s U).1.2, fun j => (hcoord j).measurable.comp hsm, fun U j => (s U).2 j, fun U => ?_⟩
  exact ⟨(s U).1.1, hcs _, (congrArg Subtype.val (hsF U)).symm⟩

end Rqc
