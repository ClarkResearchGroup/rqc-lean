import Designs.Strong.Relative.DegreeDecay.Matchings.LayerTwirls

/-!
# The norm of the average over a random matching on traceless operators

`matchMean q j n` is the average of `layT σ` over all permutations `σ`: the average over a uniformly random maximum
matching and Haar gates on its edges. Let `b_j = degreeNorm q C a j` bound two brickwork layers on traceless operators.

* `hsN_matchMean_le_of_six_le`: for `n ≥ 6` and `m = n / 2`,
  `‖matchMean X‖² ≤ (b_j + (√(2m + 1) / m)^(1/2)) ‖X‖²` for traceless `X`;
* `hsN_matchMean_le_of_card`: for all `n ≥ 2`, `‖matchMean X‖² ≤ (1 - (1 - b_j) / n!) ‖X‖²`;
* **`exists_matchMean_bound`**: `‖matchMean X‖ ≤ β ‖X‖` with `β ≤ exp (-g)` and `β ≤ C' (1 + min n j)^(-a')`, where
  `g, a' > 0` and `C'` do not depend on `n` and `j`.

## Proof of the first bound

Let `F σ = layT σ X`. Average `re ⟨F σ, F (σ h c h')⟩` over `σ` and over `h, h'` in the stabilizer `H` of the matching of
the positions. Since `F (σ h) = F σ`, every term is at most `b_j ‖X‖²` by `hsRe_layT_mul_shift_le`. The average is
`‖matchMean X‖²` plus the contribution of the part of `F` with mean `0`, and the latter is at least
`-(√(2m + 1) / m)^(1/2) ‖X‖²` by `sum_norm_conv_cosetF_le`, applied to every matrix entry of `F`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign hiding Experiment
open Rqc (hsRe hsRe_symm hsRe_self_nonneg)
open Rqc.Weingarten (IsTraceless)

namespace PermSpaces

/-! ## Sums of pairings -/

section Pairing

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem hsRe_sum_right (X : Matrix ι ι ℂ) (F : κ → Matrix ι ι ℂ) : hsRe X (∑ k, F k) = ∑ k, hsRe X (F k) := by
  unfold hsRe
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]

theorem hsRe_sum_left (F : κ → Matrix ι ι ℂ) (Y : Matrix ι ι ℂ) : hsRe (∑ k, F k) Y = ∑ k, hsRe (F k) Y := by
  rw [hsRe_symm, hsRe_sum_right]
  exact Finset.sum_congr rfl fun k _ => hsRe_symm _ _

theorem hsRe_le_of_le {X Y : Matrix ι ι ℂ} {N : ℝ} (hN : 0 ≤ N) (hX : hsN X ≤ N) (hY : hsN Y ≤ N) : hsRe X Y ≤ N := by
  refine (abs_le_of_sq_le_sq' ?_ hN).2
  refine (Rqc.sq_hsRe_le_mul X Y).trans ((mul_le_mul hX hY (hsRe_self_nonneg Y) hN).trans (le_of_eq (by ring)))

variable {G : Type*} [Group G] [Fintype G]

/-- If `conv φ` has norm at most `δ` on `f`, then `re ⟨f, conv φ f⟩ ≥ -δ ‖f‖²`. -/
theorem neg_le_re_sum_conv {φ : G → ℝ} {f : G → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∑ σ, ‖conv φ f σ‖ ^ 2 ≤ δ ^ 2 * ∑ σ, ‖f σ‖ ^ 2) :
    -(δ * ∑ σ, ‖f σ‖ ^ 2) ≤ ∑ σ, (star (f σ) * conv φ f σ).re := by
  have h1 : ∀ σ, -(δ / 2 * ‖f σ‖ ^ 2 + 1 / (2 * δ) * ‖conv φ f σ‖ ^ 2) ≤ (star (f σ) * conv φ f σ).re := by
    intro σ
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (star (f σ) * conv φ f σ))).1
    rw [norm_mul, norm_star] at h2
    have h3 : ‖f σ‖ * ‖conv φ f σ‖ ≤ δ / 2 * ‖f σ‖ ^ 2 + 1 / (2 * δ) * ‖conv φ f σ‖ ^ 2 := by
      have h4 : δ / 2 * ‖f σ‖ ^ 2 + 1 / (2 * δ) * ‖conv φ f σ‖ ^ 2 - ‖f σ‖ * ‖conv φ f σ‖ =
          1 / (2 * δ) * (δ * ‖f σ‖ - ‖conv φ f σ‖) ^ 2 := by
        field_simp
        ring
      have h5 : 0 ≤ 1 / (2 * δ) * (δ * ‖f σ‖ - ‖conv φ f σ‖) ^ 2 := by positivity
      linarith only [h4, h5]
    linarith only [h2, h3]
  have h6 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h1 σ
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h6
  have h7 : 1 / (2 * δ) * ∑ σ, ‖conv φ f σ‖ ^ 2 ≤ δ / 2 * ∑ σ, ‖f σ‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    field_simp
  linarith only [h6, h7]

/-- The same for functions with values in matrices. -/
theorem neg_le_sum_hsRe {φ : G → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ f : G → ℂ, ∑ σ, ‖conv φ f σ‖ ^ 2 ≤ δ ^ 2 * ∑ σ, ‖f σ‖ ^ 2) (F : G → Matrix ι ι ℂ) :
    -(δ * ∑ σ, hsN (F σ)) ≤ ∑ σ, ∑ g, φ g * hsRe (F σ) (F (σ * g)) := by
  have hl : ∑ σ, hsN (F σ) = ∑ i, ∑ k, ∑ σ, ‖F σ k i‖ ^ 2 := by
    simp only [hsN_eq_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hterm : ∀ σ, ∑ g, φ g * hsRe (F σ) (F (σ * g)) =
      ∑ i, ∑ k, (star (F σ k i) * conv φ (fun τ => F τ k i) σ).re := by
    intro σ
    have h1 : ∀ g, φ g * hsRe (F σ) (F (σ * g)) = ∑ i, ∑ k, φ g * (star (F σ k i) * F (σ * g) k i).re := by
      intro g
      rw [show hsRe (F σ) (F (σ * g)) = _ from re_trace_conjTranspose_mul_eq_sum _ _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conv, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Complex.re_ofReal_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_comm, hl, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => neg_le_re_sum_conv hδ (h fun τ => F τ k i)

/-- `∑ σ, ∑ g, re ⟨F σ, F (σ g)⟩ = ‖∑ σ, F σ‖²`. -/
theorem sum_sum_hsRe (F : G → Matrix ι ι ℂ) : ∑ σ, ∑ g, hsRe (F σ) (F (σ * g)) = hsN (∑ σ, F σ) := by
  have h : ∀ σ, ∑ g, hsRe (F σ) (F (σ * g)) = hsRe (F σ) (∑ τ, F τ) := fun σ => by
    rw [hsRe_sum_right]
    exact Equiv.sum_comp (Equiv.mulLeft σ) fun τ => hsRe (F σ) (F τ)
  rw [Finset.sum_congr rfl fun σ _ => h σ, ← hsRe_sum_left]
  rfl

end Pairing

/-! ## The average over all matchings -/

variable {n q j : ℕ}

/-- The sum of `layT σ` over all permutations. -/
def matchSum (q j n : ℕ) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ →ₗ[ℂ] Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ :=
  ∑ σ : Equiv.Perm (Fin n), layT q j σ

/-- The average over a uniformly random matching with Haar gates. -/
def matchMean (q j n : ℕ) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ →ₗ[ℂ] Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ :=
  (((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ : ℝ) : ℂ) • matchSum q j n

theorem matchSum_apply (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    matchSum q j n X = ∑ σ : Equiv.Perm (Fin n), layT q j σ X := by
  rw [matchSum, LinearMap.sum_apply]

theorem hsN_matchMean (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsN (matchMean q j n X) = ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) ^ 2 * hsN (matchSum q j n X) := by
  show hsRe ((((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ : ℝ) : ℂ) • matchSum q j n X)
    ((((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ : ℝ) : ℂ) • matchSum q j n X) = _
  rw [Rqc.hsRe_smul_left, Rqc.hsRe_smul_right]
  show _ = _ * hsRe _ _
  ring

theorem isTraceless_matchMean {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    IsTraceless (matchMean q j n X) := by
  refine mem_tracelessOps.1 ?_
  rw [matchMean, LinearMap.smul_apply, matchSum_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => mem_tracelessOps.2 (isTraceless_layT σ hX))

theorem degreeNorm_le_exp (C a : ℝ) (j : ℕ) : degreeNorm q C a j ≤ Real.exp (-brickRate q) := min_le_left _ _

/-- **A bound for every `n ≥ 2`**, which is weak for large `n`. -/
theorem hsN_matchMean_le_of_card {C a : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hdec : BrickworkDegreeDecay q C a) (hn : 2 ≤ n)
    (hj : 1 ≤ j) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    hsN (matchMean q j n X) ≤ (1 - (1 - degreeNorm q C a j) / n.factorial) * hsN X := by
  classical
  obtain ⟨c, hc⟩ := exists_shift n
  set b := degreeNorm q C a j with hb
  have hN : 0 ≤ hsN X := hsRe_self_nonneg X
  have hG : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hterm : ∀ σ g : Equiv.Perm (Fin n), hsRe (layT q j σ X) (layT q j (σ * g) X) ≤
      hsN X - if g = c then (1 - b) * hsN X else 0 := by
    intro σ g
    split_ifs with h
    · rw [h]
      have h1 := hsRe_layT_mul_shift_le hq hC hdec hn hj hc σ hX
      rw [← hb] at h1
      linarith only [h1]
    · rw [sub_zero]
      exact hsRe_le_of_le hN (hsN_layT_le _ X) (hsN_layT_le _ X)
  have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) =>
    Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hterm σ g
  rw [sum_sum_hsRe fun σ => layT q j σ X] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin] at hsum
  rw [hsN_matchMean, matchSum_apply, Fintype.card_perm, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The average of `⟨T_σ X, T_{σ g} X⟩` over `g = h c h'` with `h`, `h'` in the stabilizer of the matching of the
positions. -/
theorem sum_cosetW_hsRe_layT_le {C a : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hdec : BrickworkDegreeDecay q C a) (hn : 6 ≤ n)
    (hj : 1 ≤ j) {c : Equiv.Perm (Fin n)} (hc : ∀ (x : Fin n) (h : x.1 + 1 < n), c x = ⟨x.1 + 1, h⟩)
    (σ : Equiv.Perm (Fin n)) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    ∑ g, cosetW (posStab n) c g * hsRe (layT q j σ X) (layT q j (σ * g) X) ≤ degreeNorm q C a j * hsN X := by
  have hH := pow_pos (card_pos' (posStab n)) 2
  have h1 := sum_cosetCount_smul (posStab n) c fun g => hsRe (layT q j σ X) (layT q j (σ * g) X)
  have h2 : ∀ h h' : posStab n,
      hsRe (layT q j σ X) (layT q j (σ * (h.1 * c * h'.1)) X) ≤ degreeNorm q C a j * hsN X := by
    intro h h'
    have e0 : σ * (h.1 * c * h'.1) = σ * h.1 * c * h'.1 := by simp only [mul_assoc]
    have e1 : layT q j (σ * (h.1 * c * h'.1)) X = layT q j (σ * h.1 * c) X := by
      rw [e0, layT_mul_of_mem _ h'.2]
    have e2 : layT q j σ X = layT q j (σ * h.1) X := by rw [layT_mul_of_mem σ h.2]
    rw [e1, e2]
    exact hsRe_layT_mul_shift_le hq hC hdec (by omega) hj hc _ hX
  have h4 := h1.le.trans (Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun h' _ => h2 h h')
  simp only [nsmul_eq_mul, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at h4
  have h5 : ∑ g, cosetW (posStab n) c g * hsRe (layT q j σ X) (layT q j (σ * g) X) =
      (∑ g, (cosetCount (posStab n) c g : ℝ) * hsRe (layT q j σ X) (layT q j (σ * g) X)) /
        (Nat.card (posStab n) : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun g _ => by rw [cosetW, div_mul_eq_mul_div]
  rw [h5, div_le_iff₀ hH]
  linarith only [h4]

/-- **The bound for `n ≥ 6`.** -/
theorem hsN_matchMean_le_of_six_le {C a : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hdec : BrickworkDegreeDecay q C a) (hn : 6 ≤ n)
    (hj : 1 ≤ j) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    hsN (matchMean q j n X) ≤
      (degreeNorm q C a j + Real.sqrt (Real.sqrt (2 * (n / 2 : ℕ) + 1) / (n / 2 : ℕ))) * hsN X := by
  classical
  obtain ⟨c, hc⟩ := exists_shift n
  set b := degreeNorm q C a j with hb
  set δ := Real.sqrt (Real.sqrt (2 * (n / 2 : ℕ) + 1) / (n / 2 : ℕ)) with hδdef
  have hm : (0 : ℝ) < (n / 2 : ℕ) := by exact_mod_cast (by omega : 0 < n / 2)
  have hδ0 : 0 < Real.sqrt (2 * (n / 2 : ℕ) + 1) / (n / 2 : ℕ) :=
    div_pos (Real.sqrt_pos.2 (by positivity)) hm
  have hδ : 0 < δ := Real.sqrt_pos.2 hδ0
  have hN : 0 ≤ hsN X := hsRe_self_nonneg X
  let F : Equiv.Perm (Fin n) → Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ := fun σ => layT q j σ X
  have hG : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  set G : ℝ := ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) with hGdef
  have hW : ∀ σ, ∑ g, cosetW (posStab n) c g * hsRe (F σ) (F (σ * g)) ≤ b * hsN X := fun σ =>
    sum_cosetW_hsRe_layT_le hq hC hdec hn hj hc σ hX
  -- split off the uniform distribution
  have hsplit : ∑ σ, ∑ g, cosetF (posStab n) c g * hsRe (F σ) (F (σ * g)) =
      ∑ σ, ∑ g, cosetW (posStab n) c g * hsRe (F σ) (F (σ * g)) - G⁻¹ * hsN (matchSum q j n X) := by
    rw [matchSum_apply, ← sum_sum_hsRe fun σ => layT q j σ X, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [cosetF]; exact sub_mul _ _ _
  -- the part with mean zero
  have hlow := neg_le_sum_hsRe (φ := cosetF (posStab n) c) hδ (fun f => by
    have h := sum_norm_conv_cosetF_le hn hc f
    rw [hδdef, Real.sq_sqrt hδ0.le, div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith only [h]) F
  have hFN : ∑ σ, hsN (F σ) ≤ G * hsN X := by
    refine (Finset.sum_le_sum fun σ _ => hsN_layT_le σ X).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hWsum : ∑ σ, ∑ g, cosetW (posStab n) c g * hsRe (F σ) (F (σ * g)) ≤ G * (b * hsN X) := by
    refine (Finset.sum_le_sum fun σ _ => hW σ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfin : G⁻¹ * hsN (matchSum q j n X) ≤ G * ((b + δ) * hsN X) := by
    have h1 := mul_le_mul_of_nonneg_left hFN hδ.le
    rw [hsplit] at hlow
    linarith only [hlow, h1, hWsum]
  rw [hsN_matchMean, ← hGdef]
  calc G⁻¹ ^ 2 * hsN (matchSum q j n X) = G⁻¹ * (G⁻¹ * hsN (matchSum q j n X)) := by ring
    _ ≤ G⁻¹ * (G * ((b + δ) * hsN X)) := mul_le_mul_of_nonneg_left hfin (inv_nonneg.2 hG.le)
    _ = (b + δ) * hsN X := by rw [inv_mul_cancel_left₀ hG.ne']

/-! ## A uniform bound -/

/-- `(√(2m + 1) / m)^(1/2) ≤ 4 (1 + n)^(-1/4)` for `n ≥ 6`, `m = n / 2`. -/
theorem sqrt_sqrt_div_le (hn : 6 ≤ n) :
    Real.sqrt (Real.sqrt (2 * (n / 2 : ℕ) + 1) / (n / 2 : ℕ)) ≤ 4 * (1 + (n : ℝ)) ^ (-(1 / 4) : ℝ) := by
  have hx : (0 : ℝ) < 1 + n := by positivity
  have hm : (0 : ℝ) < (n / 2 : ℕ) := by exact_mod_cast (by omega : 0 < n / 2)
  have hm1 : (2 * (n / 2 : ℕ) + 1 : ℝ) ≤ 1 + n := by exact_mod_cast (by omega : 2 * (n / 2) + 1 ≤ 1 + n)
  have hm2 : (1 + n : ℝ) ≤ 3 * (n / 2 : ℕ) := by exact_mod_cast (by omega : 1 + n ≤ 3 * (n / 2))
  have hs : 0 < Real.sqrt (1 + n) := Real.sqrt_pos.2 hx
  have hss : Real.sqrt (1 + n) * Real.sqrt (1 + n) = 1 + n := Real.mul_self_sqrt hx.le
  have h1 : Real.sqrt (2 * (n / 2 : ℕ) + 1) / (n / 2 : ℕ) ≤ 16 * (Real.sqrt (1 + n))⁻¹ := by
    rw [div_le_iff₀ hm]
    have h2 : Real.sqrt (2 * (n / 2 : ℕ) + 1) ≤ Real.sqrt (1 + n) := Real.sqrt_le_sqrt hm1
    have h3 : Real.sqrt (1 + n) = (Real.sqrt (1 + n))⁻¹ * (1 + n) :=
      (inv_mul_cancel_left₀ hs.ne' _).symm.trans (congrArg _ hss)
    have h4 : (Real.sqrt (1 + n))⁻¹ * (1 + n) ≤ (Real.sqrt (1 + n))⁻¹ * (16 * (n / 2 : ℕ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm2, hm]) (inv_nonneg.2 hs.le)
    calc _ ≤ (Real.sqrt (1 + n))⁻¹ * (16 * (n / 2 : ℕ)) := (h2.trans h3.le).trans h4
      _ = _ := by ring
  have h5 : (4 * (1 + (n : ℝ)) ^ (-(1 / 4) : ℝ)) ^ 2 = 16 * (Real.sqrt (1 + n))⁻¹ := by
    have hp : ((1 + (n : ℝ)) ^ (-(1 / 4) : ℝ)) ^ 2 = (1 + (n : ℝ)) ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    rw [mul_pow, hp, Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le]
    norm_num
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * (1 + (n : ℝ)) ^ (-(1 / 4) : ℝ)), h5]
  exact Real.sqrt_le_sqrt h1

/-- **The norm of a random matching layer on traceless operators.** There are `g, a' > 0` and `C' ≥ 1` such that for
all `n ≥ 2` and `j ≥ 1` the average over a random matching has norm at most `β` on traceless operators on `j` copies,
with `β ≤ exp (-g)` and `β ≤ C' (1 + min n j)^(-a')`. -/
theorem exists_matchMean_bound {C a : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (ha : 0 < a) (hdec : BrickworkDegreeDecay q C a) :
    ∃ g C' a' : ℝ, 0 < g ∧ 1 ≤ C' ∧ 0 < a' ∧ ∀ n j : ℕ, 2 ≤ n → 1 ≤ j → ∃ β : ℝ, 0 ≤ β ∧ β ≤ Real.exp (-g) ∧
      β ≤ C' * (1 + ((min n j : ℕ) : ℝ)) ^ (-a') ∧
      ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, IsTraceless X → hsN (matchMean q j n X) ≤ β ^ 2 * hsN X := by
  set r := Real.exp (-brickRate q) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (brickRate_pos hq))
  -- the exponent
  obtain ⟨e, he⟩ : ∃ e, e = min a (1 / 4) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min ha (by norm_num)
  have hea : e ≤ a := he ▸ min_le_left _ _
  have he4 : e ≤ 1 / 4 := he ▸ min_le_right _ _
  -- from `n₀` on, the second term is at most `(1 - r) / 2`
  obtain ⟨n₀, hn₀6, hn₀⟩ : ∃ n₀ : ℕ, 6 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → 4 * (1 + (n : ℝ)) ^ (-(1 / 4) : ℝ) ≤ (1 - r) / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((8 / (1 - r)) ^ 4)
    refine ⟨max N 6, le_max_right _ _, fun n hn => ?_⟩
    have h1r : 0 < 1 - r := by linarith only [hr1]
    have h1 : (8 / (1 - r)) ^ 4 ≤ 1 + (n : ℝ) := by
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
      linarith only [hN, h2]
    have h3 : 8 / (1 - r) ≤ (1 + (n : ℝ)) ^ (1 / 4 : ℝ) := by
      have h4 := Real.rpow_le_rpow (pow_nonneg (div_nonneg (by norm_num) h1r.le) 4) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (by norm_num) h1r.le), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
        Real.rpow_one] at h4
    have hp : 0 < (1 + (n : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ hp]
    rw [div_le_iff₀ h1r] at h3
    linarith only [h3]
  -- the square of the norm for small `n`
  have hf0 : (1 : ℝ) ≤ n₀.factorial := by exact_mod_cast n₀.factorial_pos
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = max ((1 + r) / 2) (1 - (1 - r) / n₀.factorial) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact lt_max_of_lt_left (by linarith only [hr0])
  have hθ1 : θ < 1 := by
    rw [hθ]
    refine max_lt (by linarith only [hr1]) ?_
    have : 0 < (1 - r) / n₀.factorial := div_pos (by linarith only [hr1]) (by linarith only [hf0])
    linarith only [this]
  have hlogθ : 0 < -(Real.log θ / 2) := by linarith only [Real.log_neg hθ0 hθ1]
  have hsqθ : Real.sqrt θ = Real.exp (-(-(Real.log θ / 2))) := by
    rw [neg_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hθ0]
    congr 1
    ring
  have hn₀1 : (1 : ℝ) ≤ 1 + n₀ := by linarith only [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  have hbig : 1 ≤ (1 + (n₀ : ℝ)) ^ (e / 2) := Real.one_le_rpow hn₀1 (by linarith only [he0])
  refine ⟨-(Real.log θ / 2), max (C + 4) ((1 + (n₀ : ℝ)) ^ (e / 2)), e / 2, hlogθ, le_max_of_le_right hbig,
    by linarith only [he0], fun n j hn hj => ?_⟩
  have hx1 : (1 : ℝ) ≤ 1 + ((min n j : ℕ) : ℝ) := by
    linarith only [(Nat.cast_nonneg (min n j) : (0 : ℝ) ≤ ((min n j : ℕ) : ℝ))]
  have hx0 : (0 : ℝ) < 1 + ((min n j : ℕ) : ℝ) := one_pos.trans_le hx1
  have hpow : 0 < (1 + ((min n j : ℕ) : ℝ)) ^ (-(e / 2)) := Real.rpow_pos_of_pos hx0 _
  have hb0 : 0 ≤ degreeNorm q C a j := degreeNorm_nonneg hC j
  have hbr : degreeNorm q C a j ≤ r := degreeNorm_le_exp C a j
  rw [← hsqθ]
  by_cases hnn : n₀ ≤ n
  · -- large `n`
    set δ := Real.sqrt (Real.sqrt (2 * (n / 2 : ℕ) + 1) / (n / 2 : ℕ)) with hδ
    have hδ1 : δ ≤ 4 * (1 + (n : ℝ)) ^ (-(1 / 4) : ℝ) := sqrt_sqrt_div_le (hn₀6.trans hnn)
    have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
    refine ⟨Real.sqrt (degreeNorm q C a j + δ), Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_, ?_, fun X hX => ?_⟩
    · have h1 := hδ1.trans (hn₀ n hnn)
      rw [hθ]
      exact le_max_of_le_left (by linarith only [h1, hbr])
    · have h1 : degreeNorm q C a j ≤ C * (1 + ((min n j : ℕ) : ℝ)) ^ (-e) := by
        refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hC]))
        have h2 : 1 + ((min n j : ℕ) : ℝ) ≤ 1 + (j : ℝ) := by
          have : ((min n j : ℕ) : ℝ) ≤ j := by exact_mod_cast min_le_right n j
          linarith only [this]
        exact (Real.rpow_le_rpow_of_nonpos hx0 h2 (by linarith only [ha])).trans
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hea]))
      have h3 : δ ≤ 4 * (1 + ((min n j : ℕ) : ℝ)) ^ (-e) := by
        refine hδ1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        have h2 : 1 + ((min n j : ℕ) : ℝ) ≤ 1 + (n : ℝ) := by
          have : ((min n j : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_left n j
          linarith only [this]
        exact (Real.rpow_le_rpow_of_nonpos hx0 h2 (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [he4]))
      have hC4 : 1 ≤ C + 4 := by linarith only [hC]
      have h4 : degreeNorm q C a j + δ ≤ ((C + 4) * (1 + ((min n j : ℕ) : ℝ)) ^ (-(e / 2))) ^ 2 := by
        have h5 : ((1 + ((min n j : ℕ) : ℝ)) ^ (-(e / 2))) ^ 2 = (1 + ((min n j : ℕ) : ℝ)) ^ (-e) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          congr 1
          push_cast
          ring
        rw [mul_pow, h5]
        have h6 : C + 4 ≤ (C + 4) ^ 2 := by nlinarith only [hC4]
        have h7 := mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hx0.le (-e))
        linarith only [h1, h3, h7]
      refine (Real.sqrt_le_sqrt h4).trans ?_
      rw [Real.sqrt_sq (mul_nonneg (by linarith only [hC]) hpow.le)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le
    · rw [Real.sq_sqrt (add_nonneg hb0 hδ0)]
      exact hsN_matchMean_le_of_six_le hq hC hdec (hn₀6.trans hnn) hj hX
  · -- the finitely many small `n`
    have hnn' : n ≤ n₀ := (not_le.1 hnn).le
    refine ⟨Real.sqrt θ, Real.sqrt_nonneg _, le_rfl, ?_, fun X hX => ?_⟩
    · have h1 : Real.sqrt θ ≤ 1 := Real.sqrt_le_one.2 hθ1.le
      refine h1.trans ?_
      have h2 : (1 : ℝ) ≤ (1 + (n₀ : ℝ)) ^ (e / 2) * (1 + ((min n j : ℕ) : ℝ)) ^ (-(e / 2)) := by
        have h3 : 1 + ((min n j : ℕ) : ℝ) ≤ 1 + (n₀ : ℝ) := by
          have : ((min n j : ℕ) : ℝ) ≤ n₀ := by exact_mod_cast (min_le_left n j).trans hnn'
          linarith only [this]
        rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hx0 _)]
        exact Real.rpow_le_rpow hx0.le h3 (by linarith only [he0])
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow.le)
    · rw [Real.sq_sqrt hθ0.le]
      refine (hsN_matchMean_le_of_card hq hC hdec hn hj hX).trans
        (mul_le_mul_of_nonneg_right ?_ (hsRe_self_nonneg X))
      rw [hθ]
      refine le_max_of_le_right ?_
      have hfac : (n.factorial : ℝ) ≤ n₀.factorial := by exact_mod_cast Nat.factorial_le hnn'
      have hfn : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      have h1 : (1 - r) / n₀.factorial ≤ (1 - degreeNorm q C a j) / n.factorial :=
        div_le_div₀ (by linarith only [hbr, hr1]) (by linarith only [hbr]) hfn hfac
      linarith only [h1]

end PermSpaces

end StrongKDesign
