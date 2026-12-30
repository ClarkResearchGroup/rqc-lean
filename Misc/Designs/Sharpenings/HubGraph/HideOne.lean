import Designs.TwoCopies.Criteria.RandomEdgeSameTypes
import Designs.TwoCopies.VoterReduction.MixedCaseAB
import Designs.TwoCopies.VoterReduction.MixedCov
import Designs.Model.TwoQueries.GateTwirl
import Misc.Designs.Sharpenings.HubGraph.HideSame
import Misc.Designs.Sharpenings.HubGraph.Restrict
import RqcLean.Matrix.Positive.Factorization

/-!
# The identity at one random site is hidden from queries in opposite directions

**`hideOne : HideOne`**. Let `Q₁` be a forward and `Q₂` a backward query.

## Proof

* The acceptance probability is `‖F U Uᴴ‖²` for a bilinear map `F` with values in a Hilbert space (`ampF`), and `‖F A B‖ ≤ 1`
  for all unitaries `A`, `B`, related or not.
* For the Pauli strings `P_s` let `ee F a b` be the mean over `s` of `F (P_s P_a) (P_b P_s)ᴴ`. The Haar average of `‖F U Uᴴ‖²`
  is `‖ee F 0 0‖²` plus the mean of `‖ee F a b‖²` over all `a, b ≠ 0`, up to normalization (`haar_value`). By the completeness
  of the Pauli strings the sum over all `a, b` is a mean of `‖F P_u P_vᴴ‖²` (`sum_ee`).
* For a unitary that is the identity at the site `y`, every mean over the strings `s` gets the weight
  `siteWt y s = q² [s y = 0]` (`ee_restrict`). These weights have mean one and are pairwise uncorrelated for different sites,
  so that the mean over `m` sites changes every term by at most the order `1/√m` (`abs_sum_wt_le`, `sum_eew_le`).
* This bounds the difference from below. The same bound for the effect `1 - E` gives the other side.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

namespace OneSite

/-! ## Sums of vectors -/

section Vectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S T ι : Type*} [Fintype S] [Fintype T]

theorem ofReal_norm_sq (v : H) : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
  have h : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  exact h.symm

theorem ofReal_norm_sq_sum (c : T → ℂ) (v : T → H) :
    ((‖∑ t, c t • v t‖ ^ 2 : ℝ) : ℂ) = ∑ t, ∑ t', c t * star (c t') * inner ℂ (v t') (v t) := by
  rw [ofReal_norm_sq, inner_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [inner_smul_left, inner_smul_right]
  change star (c t') * (c t * inner ℂ (v t') (v t)) = _
  ring

/-- **Parseval's identity** for coefficients with orthogonal columns. -/
theorem sum_norm_sq_eq [DecidableEq T] (c : S → T → ℂ) {D : ℝ}
    (h : ∀ t t', ∑ s, c s t * star (c s t') = if t = t' then (D : ℂ) else 0) (v : T → H) :
    ∑ s, ‖∑ t, c s t • v t‖ ^ 2 = D * ∑ t, ‖v t‖ ^ 2 := by
  have h2 : ∀ t t', ∑ s, c s t * star (c s t') * inner ℂ (v t') (v t) =
      if t = t' then (D : ℂ) * inner ℂ (v t') (v t) else 0 := fun t t' => by
    rw [← Finset.sum_mul, h]
    by_cases ht : t = t'
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht, zero_mul]
  have h3 : ∀ t, ∑ s, ∑ t', c s t * star (c s t') * inner ℂ (v t') (v t) = (D : ℂ) * ((‖v t‖ ^ 2 : ℝ) : ℂ) := fun t => by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun t' _ => h2 t t', Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ t),
      ofReal_norm_sq]
  have h1 : ((∑ s, ‖∑ t, c s t • v t‖ ^ 2 : ℝ) : ℂ) = ((D * ∑ t, ‖v t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    calc ∑ s, ((‖∑ t, c s t • v t‖ ^ 2 : ℝ) : ℂ)
        = ∑ s, ∑ t, ∑ t', c s t * star (c s t') * inner ℂ (v t') (v t) :=
          Finset.sum_congr rfl fun s _ => ofReal_norm_sq_sum (c s) v
      _ = ∑ t, ∑ s, ∑ t', c s t * star (c s t') * inner ℂ (v t') (v t) := Finset.sum_comm
      _ = ∑ t, (D : ℂ) * ((‖v t‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun t _ => h3 t
  exact Complex.ofReal_injective h1

/-- **Bessel's inequality** for real coefficients with orthogonal rows. -/
theorem sum_norm_sq_le [Fintype ι] [DecidableEq ι] (g : ι → S → ℝ) {M : ℝ} (hM : 0 < M)
    (h : ∀ y y', ∑ s, g y s * g y' s = if y = y' then M else 0) (v : S → H) :
    ∑ y, ‖∑ s, (g y s : ℂ) • v s‖ ^ 2 ≤ M * ∑ s, ‖v s‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ι → H, ∀ y, w y = ∑ s, (g y s : ℂ) • v s := ⟨_, fun _ => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : S → H, ∀ s, k s = ∑ y, (g y s : ℂ) • w y := ⟨_, fun _ => rfl⟩
  have hs : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by rw [Complex.star_def, Complex.conj_ofReal]
  have h1 : ∑ s, ‖k s‖ ^ 2 = M * ∑ y, ‖w y‖ ^ 2 := by
    have h2 : ∑ s, ‖k s‖ ^ 2 = ∑ s, ‖∑ y, (g y s : ℂ) • w y‖ ^ 2 := Finset.sum_congr rfl fun s _ => by rw [hk s]
    refine h2.trans (sum_norm_sq_eq (fun s y => (g y s : ℂ)) (fun y y' => ?_) w)
    have h3 : ∀ s, (g y s : ℂ) * star (g y' s : ℂ) = ((g y s * g y' s : ℝ) : ℂ) := fun s => by
      rw [hs, Complex.ofReal_mul]
    rw [Finset.sum_congr rfl fun s _ => h3 s, ← Complex.ofReal_sum, h, apply_ite Complex.ofReal, Complex.ofReal_zero]
  have h2 : ∑ y, ‖w y‖ ^ 2 = ∑ s, (inner ℂ (v s) (k s)).re := by
    have h3 : ((∑ y, ‖w y‖ ^ 2 : ℝ) : ℂ) = ∑ s, inner ℂ (v s) (k s) := by
      calc ((∑ y, ‖w y‖ ^ 2 : ℝ) : ℂ) = ∑ y, inner ℂ (w y) (w y) := by
            rw [Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun y _ => ofReal_norm_sq (w y)
        _ = ∑ y, ∑ s, (g y s : ℂ) * inner ℂ (v s) (w y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have h4 : inner ℂ (w y) (w y) = inner ℂ (∑ s, (g y s : ℂ) • v s) (w y) :=
              congrArg (fun z => inner ℂ z (w y)) (hw y)
            rw [h4, sum_inner]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [inner_smul_left, Complex.conj_ofReal]
        _ = ∑ s, ∑ y, (g y s : ℂ) * inner ℂ (v s) (w y) := Finset.sum_comm
        _ = ∑ s, inner ℂ (v s) (k s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hk s, inner_sum]
            exact Finset.sum_congr rfl fun y _ => (inner_smul_right _ _ _).symm
    have h4 := congrArg Complex.re h3
    rwa [Complex.ofReal_re, Complex.re_sum] at h4
  have h3 : ∀ s, 2 * M * (inner ℂ (v s) (k s)).re ≤ M ^ 2 * ‖v s‖ ^ 2 + ‖k s‖ ^ 2 := fun s => by
    have h4 : (inner ℂ (v s) (k s)).re ≤ ‖v s‖ * ‖k s‖ := re_inner_le_norm (𝕜 := ℂ) (v s) (k s)
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos two_pos hM).le
    nlinarith only [h5, sq_nonneg (M * ‖v s‖ - ‖k s‖)]
  have h4 : 2 * M * ∑ y, ‖w y‖ ^ 2 ≤ M ^ 2 * ∑ s, ‖v s‖ ^ 2 + M * ∑ y, ‖w y‖ ^ 2 := by
    rw [← h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => h3 s
  have h5 : M * ∑ y, ‖w y‖ ^ 2 ≤ M * (M * ∑ s, ‖v s‖ ^ 2) := by linarith only [h4]
  have h6 := le_of_mul_le_mul_left h5 hM
  have h7 : ∑ y, ‖∑ s, (g y s : ℂ) • v s‖ ^ 2 = ∑ y, ‖w y‖ ^ 2 := Finset.sum_congr rfl fun y _ => by rw [hw y]
  exact h7.trans_le h6

/-- A sum of pairwise orthogonal functions `g y`, tested with a function of absolute value at most one. -/
theorem abs_sum_wt_le [DecidableEq ι] (β : Finset ι) (g : ι → T → ℝ) (φ : T → ℝ) (hφ : ∀ t, |φ t| ≤ 1) {W C : ℝ}
    (hW : (Fintype.card T : ℝ) = W) (hC : 0 ≤ C)
    (hg : ∀ y y', ∑ t, g y t * g y' t ≤ if y = y' then C ^ 2 * W else 0) :
    |∑ y ∈ β, ∑ t, g y t * φ t| ≤ W * C * √(β.card : ℝ) := by
  have hW0 : 0 ≤ W := by
    rw [← hW]
    exact Nat.cast_nonneg _
  have h1 : ∑ y ∈ β, ∑ t, g y t * φ t = ∑ t, (∑ y ∈ β, g y t) * φ t := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
  have h2 : |∑ t, (∑ y ∈ β, g y t) * φ t| ≤ ∑ t, |∑ y ∈ β, g y t| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hφ t)
  have h3 : ∑ t, (∑ y ∈ β, g y t) ^ 2 ≤ β.card * (C ^ 2 * W) := by
    calc ∑ t, (∑ y ∈ β, g y t) ^ 2 = ∑ t, ∑ y ∈ β, ∑ y' ∈ β, g y t * g y' t :=
          Finset.sum_congr rfl fun t _ => by rw [sq, Finset.sum_mul_sum]
      _ = ∑ y ∈ β, ∑ y' ∈ β, ∑ t, g y t * g y' t := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ ≤ ∑ y ∈ β, ∑ y' ∈ β, if y = y' then C ^ 2 * W else 0 :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => hg y y'
      _ = ∑ y ∈ β, C ^ 2 * W := Finset.sum_congr rfl fun y hy => by rw [Finset.sum_ite_eq, ite_eq_left hy]
      _ = β.card * (C ^ 2 * W) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : (∑ t, |∑ y ∈ β, g y t|) ^ 2 ≤ (W * C * √(β.card : ℝ)) ^ 2 := by
    have h5 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset T)) (f := fun t => |∑ y ∈ β, g y t|)
    simp only [sq_abs] at h5
    rw [Finset.card_univ, hW] at h5
    refine h5.trans ((mul_le_mul_of_nonneg_left h3 hW0).trans (le_of_eq ?_))
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have h6 : 0 ≤ W * C * √(β.card : ℝ) := mul_nonneg (mul_nonneg hW0 hC) (Real.sqrt_nonneg _)
  have h7 := Real.abs_le_sqrt h4
  rw [Real.sqrt_sq h6] at h7
  rw [h1]
  exact h2.trans ((le_abs_self _).trans h7)

end Vectors

/-! ## The weights of the strings that are the identity at a site -/

section Weights

variable [NeZero q]

/-- The weight `q²` of the strings that are the identity at the site `y`. -/
def siteWt (y : Fin n) (s : PString n q) : ℝ := if s y = 0 then (q : ℝ) ^ 2 else 0

/-- The factors of `siteWt`. -/
def siteFac (q : ℕ) [NeZero q] (y i : Fin n) (c : Fin q × Fin q) : ℝ := if i = y then (if c = 0 then (q : ℝ) ^ 2 else 0) else 1

theorem siteWt_eq_prod (y : Fin n) (s : PString n q) : siteWt y s = ∏ i, siteFac q y i (s i) := by
  unfold siteFac
  rw [Finset.prod_ite_eq' Finset.univ y fun i => if s i = 0 then (q : ℝ) ^ 2 else 0, ite_eq_left (Finset.mem_univ y)]
  rfl

omit [NeZero q] in
theorem sum_prod_site (f : Fin n → Fin q × Fin q → ℝ) : ∑ s : PString n q, ∏ i, f i (s i) = ∏ i, ∑ c, f i c :=
  (Fintype.prod_sum f).symm

omit [NeZero q] in
theorem sum_one_site : ∑ _c : Fin q × Fin q, (1 : ℝ) = (q : ℝ) ^ 2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, sq]

theorem sum_siteFac (y i : Fin n) : ∑ c, siteFac q y i c = (q : ℝ) ^ 2 := by
  unfold siteFac
  by_cases h : i = y
  · have h1 : ∀ c : Fin q × Fin q, (if i = y then (if c = 0 then (q : ℝ) ^ 2 else 0) else 1) =
        if c = 0 then (q : ℝ) ^ 2 else 0 := fun c => ite_eq_left h
    rw [Finset.sum_congr rfl fun c _ => h1 c,
      Finset.sum_ite_eq' Finset.univ (0 : Fin q × Fin q) fun _ => (q : ℝ) ^ 2, ite_eq_left (Finset.mem_univ _)]
  · have h1 : ∀ c : Fin q × Fin q, (if i = y then (if c = 0 then (q : ℝ) ^ 2 else 0) else 1) = 1 := fun c =>
      ite_eq_right h
    rw [Finset.sum_congr rfl fun c _ => h1 c]
    exact sum_one_site

omit [NeZero q] in
theorem card_strings : (Fintype.card (PString n q) : ℝ) = (q : ℝ) ^ (2 * n) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, ← sq, ← pow_mul]

theorem sum_siteWt (y : Fin n) : ∑ s : PString n q, siteWt y s = (q : ℝ) ^ (2 * n) := by
  rw [Finset.sum_congr rfl fun s _ => siteWt_eq_prod y s, sum_prod_site (siteFac q y),
    Finset.prod_congr rfl fun i _ => sum_siteFac y i, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem siteWt_nonneg (y : Fin n) (s : PString n q) : 0 ≤ siteWt y s := by
  unfold siteWt
  split_ifs
  · positivity
  · exact le_rfl

theorem siteWt_le (y : Fin n) (s : PString n q) : siteWt y s ≤ (q : ℝ) ^ 2 := by
  unfold siteWt
  split_ifs
  · exact le_rfl
  · positivity

theorem sum_siteWt_mul (y y' : Fin n) :
    ∑ s : PString n q, siteWt y s * siteWt y' s = if y = y' then (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * n) else (q : ℝ) ^ (2 * n) := by
  by_cases h : y = y'
  · subst h
    have h1 : ∀ s : PString n q, siteWt y s * siteWt y s = (q : ℝ) ^ 2 * siteWt y s := fun s => by
      unfold siteWt
      split_ifs
      · rfl
      · rw [mul_zero, mul_zero]
    rw [ite_eq_left (rfl : y = y), Finset.sum_congr rfl fun s _ => h1 s, ← Finset.mul_sum, sum_siteWt]
  · have h1 : ∀ s : PString n q, siteWt y s * siteWt y' s = ∏ i, siteFac q y i (s i) * siteFac q y' i (s i) := fun s => by
      rw [siteWt_eq_prod, siteWt_eq_prod, Finset.prod_mul_distrib]
    have h2 : ∀ i, ∑ c, siteFac q y i c * siteFac q y' i c = (q : ℝ) ^ 2 := fun i => by
      by_cases hi : i = y
      · have hi' : ¬ i = y' := fun h3 => h (hi.symm.trans h3)
        have h3 : ∀ c, siteFac q y i c * siteFac q y' i c = siteFac q y i c := fun c => by
          have h4 : siteFac q y' i c = 1 := ite_eq_right hi'
          rw [h4, mul_one]
        rw [Finset.sum_congr rfl fun c _ => h3 c, sum_siteFac]
      · have h3 : ∀ c, siteFac q y i c * siteFac q y' i c = siteFac q y' i c := fun c => by
          have h4 : siteFac q y i c = 1 := ite_eq_right hi
          rw [h4, one_mul]
        rw [Finset.sum_congr rfl fun c _ => h3 c, sum_siteFac]
    rw [ite_eq_right h, Finset.sum_congr rfl fun s _ => h1 s, sum_prod_site fun i c => siteFac q y i c * siteFac q y' i c,
      Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- The centred weights of different sites are uncorrelated. -/
theorem sum_centred (y y' : Fin n) : ∑ s : PString n q, (siteWt y s - 1) * (siteWt y' s - 1) =
    if y = y' then ((q : ℝ) ^ 2 - 1) * (q : ℝ) ^ (2 * n) else 0 := by
  have h1 : ∀ s : PString n q, (siteWt y s - 1) * (siteWt y' s - 1) =
      siteWt y s * siteWt y' s - siteWt y s - siteWt y' s + 1 := fun s => by ring
  have h2 : ∑ _s : PString n q, (1 : ℝ) = (q : ℝ) ^ (2 * n) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_strings]
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_siteWt_mul, sum_siteWt, sum_siteWt, h2]
  by_cases h : y = y'
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

theorem sum_centred_le (y y' : Fin n) : ∑ s : PString n q, (siteWt y s - 1) * (siteWt y' s - 1) ≤
    if y = y' then (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * n) else 0 := by
  rw [sum_centred]
  by_cases h : y = y'
  · rw [ite_eq_left h, ite_eq_left h]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
  · exact le_of_eq (by rw [ite_eq_right h, ite_eq_right h])

theorem sum_pair_mul {S : Type*} [Fintype S] (f g : S → ℝ) : ∑ t : S × S, f t.1 * g t.2 = (∑ s, f s) * ∑ s, g s := by
  rw [Finset.sum_mul_sum]
  exact Fintype.sum_prod_type _

/-- The centred weights of pairs of strings. -/
theorem sum_centred_pair_le (y y' : Fin n) :
    ∑ t : PString n q × PString n q, (siteWt y t.1 * siteWt y t.2 - 1) * (siteWt y' t.1 * siteWt y' t.2 - 1) ≤
      if y = y' then ((q : ℝ) ^ 2) ^ 2 * ((q : ℝ) ^ (2 * n)) ^ 2 else 0 := by
  have h1 : ∀ t : PString n q × PString n q, (siteWt y t.1 * siteWt y t.2 - 1) * (siteWt y' t.1 * siteWt y' t.2 - 1) =
      (siteWt y t.1 * siteWt y' t.1) * (siteWt y t.2 * siteWt y' t.2) - siteWt y t.1 * siteWt y t.2 -
        siteWt y' t.1 * siteWt y' t.2 + 1 := fun t => by ring
  have h2 : ∑ _t : PString n q × PString n q, (1 : ℝ) = ((q : ℝ) ^ (2 * n)) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod, Nat.cast_mul, card_strings, sq]
  have h4 : ∑ t : PString n q × PString n q, (siteWt y t.1 * siteWt y' t.1) * (siteWt y t.2 * siteWt y' t.2) =
      (∑ s : PString n q, siteWt y s * siteWt y' s) * ∑ s : PString n q, siteWt y s * siteWt y' s :=
    sum_pair_mul (fun s => siteWt y s * siteWt y' s) fun s => siteWt y s * siteWt y' s
  have h5 : ∀ z : Fin n, ∑ t : PString n q × PString n q, siteWt z t.1 * siteWt z t.2 =
      (q : ℝ) ^ (2 * n) * (q : ℝ) ^ (2 * n) := fun z => by
    rw [sum_pair_mul (siteWt z) (siteWt z), sum_siteWt]
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    h4, h5, h5, sum_siteWt_mul, h2]
  have h3 : 0 ≤ ((q : ℝ) ^ (2 * n)) ^ 2 := sq_nonneg _
  generalize (q : ℝ) ^ (2 * n) = W at h3 ⊢
  by_cases h : y = y'
  · rw [ite_eq_left h, ite_eq_left h]
    nlinarith only [h3]
  · rw [ite_eq_right h, ite_eq_right h]
    exact le_of_eq (by ring)

end Weights

/-! ## Means over the strings -/

section Means

variable [NeZero q] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [NeZero q] in
theorem norm_mean_sq (v : H) : ‖((q : ℂ) ^ (2 * n))⁻¹ • v‖ ^ 2 = (((q : ℝ) ^ (2 * n))⁻¹) ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]

theorem norm_mean_le {v : PString n q → H} (hv : ∀ s, ‖v s‖ ≤ 1) : ‖((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, v s‖ ≤ 1 := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hW : (0 : ℝ) < (q : ℝ) ^ (2 * n) := pow_pos hq0 _
  have h1 : ‖∑ s, v s‖ ≤ (q : ℝ) ^ (2 * n) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => hv s).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_strings]
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((q : ℝ) ^ (2 * n))⁻¹ * ‖∑ s, v s‖ ≤ ((q : ℝ) ^ (2 * n))⁻¹ * (q : ℝ) ^ (2 * n) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hW.le)
    _ = 1 := inv_mul_cancel₀ hW.ne'

theorem mean_wt_eq (y : Fin n) (v : PString n q → H) :
    ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, (siteWt y s : ℂ) • v s =
      ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, v s + ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, ((siteWt y s - 1 : ℝ) : ℂ) • v s := by
  rw [← smul_add, ← Finset.sum_add_distrib]
  refine congrArg (fun z => ((q : ℂ) ^ (2 * n))⁻¹ • z) (Finset.sum_congr rfl fun s _ => ?_)
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, add_sub_cancel]

private theorem add_sq_le_of_pos {x z r : ℝ} (hr : 0 < r) : (x + z) ^ 2 ≤ (1 + r⁻¹) * x ^ 2 + (1 + r) * z ^ 2 := by
  have h1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have h2 : 0 ≤ r⁻¹ * (x - r * z) ^ 2 := mul_nonneg (inv_nonneg.2 hr.le) (sq_nonneg _)
  have h3 : r⁻¹ * (x - r * z) ^ 2 = r⁻¹ * x ^ 2 - 2 * (r⁻¹ * r) * (x * z) + (r⁻¹ * r) * r * z ^ 2 := by ring
  rw [h3, h1] at h2
  linarith only [h2]

/-- **The sums over one index.** The weights change the sum over `a` of the squares of the means over `s` by at most the
order `1/√m` on average over `m` sites. -/
theorem sum_eew_le (hq : 2 ≤ q) {β : Finset (Fin n)} (hβ : β.Nonempty) (G : PString n q → PString n q → H)
    (hG : ∀ a s, ‖G a s‖ ≤ 1) :
    ∑ y ∈ β, ∑ a, siteWt y a * ‖((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, (siteWt y s : ℂ) • G a s‖ ^ 2 ≤
      β.card * ∑ a, ‖((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, G a s‖ ^ 2 +
        (q : ℝ) ^ (2 * n) * (3 * (q : ℝ) ^ 4) * √(β.card : ℝ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have hW0 : (0 : ℝ) < (q : ℝ) ^ (2 * n) := pow_pos hq0 _
  have hm1 : (1 : ℝ) ≤ β.card := by exact_mod_cast hβ.card_pos
  have hr0 : (0 : ℝ) ≤ √(β.card : ℝ) := Real.sqrt_nonneg _
  have hrr : √(β.card : ℝ) * √(β.card : ℝ) = β.card := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hr1 : (1 : ℝ) ≤ √(β.card : ℝ) := Real.one_le_sqrt.2 hm1
  -- the mean, and its change
  obtain ⟨e, he⟩ : ∃ e : PString n q → H, ∀ a, e a = ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, G a s := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n → PString n q → H, ∀ y a,
    v y a = ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, ((siteWt y s - 1 : ℝ) : ℂ) • G a s := ⟨_, fun _ _ => rfl⟩
  have hsplit : ∀ y a, ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, (siteWt y s : ℂ) • G a s = e a + v y a := fun y a => by
    rw [he, hv]
    exact mean_wt_eq y (G a)
  have he1 : ∀ a, ‖e a‖ ^ 2 ≤ 1 := fun a => by
    rw [he]
    exact pow_le_one₀ (norm_nonneg _) (norm_mean_le (hG a))
  have hS : ∑ a, ‖e a‖ ^ 2 ≤ (q : ℝ) ^ (2 * n) := by
    refine (Finset.sum_le_sum fun a _ => he1 a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_strings]
  -- Bessel's inequality for the changes
  have hM : 0 < ((q : ℝ) ^ 2 - 1) * (q : ℝ) ^ (2 * n) := mul_pos (by nlinarith only [hq2]) hW0
  have hB : ∀ a, ∑ y ∈ β, ‖v y a‖ ^ 2 ≤ (q : ℝ) ^ 2 := fun a => by
    have h1 : ∑ y ∈ β, ‖v y a‖ ^ 2 ≤ ∑ y, ‖v y a‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ β) fun y _ _ => sq_nonneg _
    have h2 : ∑ y, ‖∑ s, ((siteWt y s - 1 : ℝ) : ℂ) • G a s‖ ^ 2 ≤
        ((q : ℝ) ^ 2 - 1) * (q : ℝ) ^ (2 * n) * ∑ s, ‖G a s‖ ^ 2 :=
      sum_norm_sq_le (fun (y : Fin n) (s : PString n q) => siteWt y s - 1) hM sum_centred (G a)
    have h3 : ∑ s, ‖G a s‖ ^ 2 ≤ (q : ℝ) ^ (2 * n) := by
      refine (Finset.sum_le_sum fun s _ => pow_le_one₀ (norm_nonneg _) (hG a s)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_strings]
    have h4 : ∑ y, ‖v y a‖ ^ 2 =
        (((q : ℝ) ^ (2 * n))⁻¹) ^ 2 * ∑ y, ‖∑ s, ((siteWt y s - 1 : ℝ) : ℂ) • G a s‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [hv, norm_mean_sq]
    have h5 := h2.trans (mul_le_mul_of_nonneg_left h3 hM.le)
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (((q : ℝ) ^ (2 * n))⁻¹))
    have h7 : (((q : ℝ) ^ (2 * n))⁻¹) ^ 2 * (((q : ℝ) ^ 2 - 1) * (q : ℝ) ^ (2 * n) * (q : ℝ) ^ (2 * n)) =
        (q : ℝ) ^ 2 - 1 := by
      have h8 : ((q : ℝ) ^ (2 * n))⁻¹ * (q : ℝ) ^ (2 * n) = 1 := inv_mul_cancel₀ hW0.ne'
      calc (((q : ℝ) ^ (2 * n))⁻¹) ^ 2 * (((q : ℝ) ^ 2 - 1) * (q : ℝ) ^ (2 * n) * (q : ℝ) ^ (2 * n))
          = ((q : ℝ) ^ 2 - 1) * (((q : ℝ) ^ (2 * n))⁻¹ * (q : ℝ) ^ (2 * n)) ^ 2 := by ring
        _ = (q : ℝ) ^ 2 - 1 := by rw [h8, one_pow, mul_one]
    rw [h7] at h6
    rw [h4] at h1
    linarith only [h1, h6]
  -- the weights at the index `a`
  have hA : ∑ y ∈ β, ∑ a, siteWt y a * ‖e a‖ ^ 2 ≤
      β.card * ∑ a, ‖e a‖ ^ 2 + (q : ℝ) ^ (2 * n) * q * √(β.card : ℝ) := by
    have h1 : |∑ y ∈ β, ∑ a : PString n q, (siteWt y a - 1) * ‖e a‖ ^ 2| ≤ (q : ℝ) ^ (2 * n) * q * √(β.card : ℝ) :=
      abs_sum_wt_le β (fun (y : Fin n) (a : PString n q) => siteWt y a - 1) (fun a => ‖e a‖ ^ 2)
        (fun a => (abs_of_nonneg (sq_nonneg _)).trans_le (he1 a)) card_strings hq0.le sum_centred_le
    have h2 := (abs_le.1 h1).2
    have h3 : ∀ y, ∑ a, (siteWt y a - 1) * ‖e a‖ ^ 2 = ∑ a, siteWt y a * ‖e a‖ ^ 2 - ∑ a, ‖e a‖ ^ 2 := fun y => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl fun y _ => h3 y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith only [h2]
  -- both parts together
  have hpt : ∀ y a, siteWt y a * ‖((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, (siteWt y s : ℂ) • G a s‖ ^ 2 ≤
      (1 + (√(β.card : ℝ))⁻¹) * (siteWt y a * ‖e a‖ ^ 2) + (q : ℝ) ^ 2 * (1 + √(β.card : ℝ)) * ‖v y a‖ ^ 2 := fun y a => by
    rw [hsplit]
    have h1 : ‖e a + v y a‖ ^ 2 ≤ (‖e a‖ + ‖v y a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have h2 := h1.trans (add_sq_le_of_pos (x := ‖e a‖) (z := ‖v y a‖) (r := √(β.card : ℝ)) (by linarith only [hr1]))
    have h3 := mul_le_mul_of_nonneg_left h2 (siteWt_nonneg y a)
    have h4 : 0 ≤ (1 + √(β.card : ℝ)) * ‖v y a‖ ^ 2 := mul_nonneg (by linarith only [hr0]) (sq_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right (siteWt_le y a) h4
    linarith only [h3, h5]
  have h1 : ∑ y ∈ β, ∑ a, siteWt y a * ‖((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, (siteWt y s : ℂ) • G a s‖ ^ 2 ≤
      (1 + (√(β.card : ℝ))⁻¹) * (∑ y ∈ β, ∑ a, siteWt y a * ‖e a‖ ^ 2) +
        (q : ℝ) ^ 2 * (1 + √(β.card : ℝ)) * ∑ y ∈ β, ∑ a, ‖v y a‖ ^ 2 := by
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun a _ => hpt y a).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : ∑ y ∈ β, ∑ a, ‖v y a‖ ^ 2 ≤ (q : ℝ) ^ (2 * n) * (q : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun a _ => hB a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_strings]
  have hE : ∑ a, ‖((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, G a s‖ ^ 2 = ∑ a, ‖e a‖ ^ 2 := Finset.sum_congr rfl fun a _ => by rw [he a]
  rw [hE]
  refine h1.trans ?_
  have hS0 : 0 ≤ ∑ a, ‖e a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hri0 : 0 ≤ (√(β.card : ℝ))⁻¹ := inv_nonneg.2 hr0
  have hri1 : (√(β.card : ℝ))⁻¹ * √(β.card : ℝ) = 1 := inv_mul_cancel₀ (by linarith only [hr1])
  have h3 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 1 + (√(β.card : ℝ))⁻¹ by linarith only [hri0])
  have h4 := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ (q : ℝ) ^ 2 * (1 + √(β.card : ℝ)) from mul_nonneg (sq_nonneg _) (by linarith only [hr0]))
  generalize ∑ y ∈ β, ∑ a, siteWt y a * ‖e a‖ ^ 2 = B₁ at h3 ⊢
  generalize ∑ y ∈ β, ∑ a, ‖v y a‖ ^ 2 = B₂ at h4 ⊢
  generalize ∑ a, ‖e a‖ ^ 2 = A at hS hS0 h3 ⊢
  generalize (q : ℝ) ^ (2 * n) = W at hS hW0 h3 h4 ⊢
  generalize √(β.card : ℝ) = r at hrr hr0 hr1 hri0 hri1 h3 h4 ⊢
  rw [← hrr] at h3 ⊢
  have h5 : (1 + r⁻¹) * (r * r * A + W * q * r) = r * r * A + W * q * r + (r⁻¹ * r) * (r * A) + (r⁻¹ * r) * (W * q) := by
    ring
  rw [h5, hri1, one_mul, one_mul] at h3
  have h6 : r * A ≤ r * W := mul_le_mul_of_nonneg_left hS hr0
  have h7 : W * q ≤ W * q * r := le_mul_of_one_le_right (mul_nonneg hW0.le hq0.le) hr1
  have h8 : (q : ℝ) ^ 2 * (1 + r) * (W * (q : ℝ) ^ 2) ≤ 2 * (r * W * (q : ℝ) ^ 4) := by
    have h9 : 0 ≤ W * (q : ℝ) ^ 4 := mul_nonneg hW0.le (by positivity)
    have h10 := mul_le_mul_of_nonneg_right hr1 h9
    linarith only [h10]
  have h9 : 2 * (q : ℝ) + 1 ≤ (q : ℝ) ^ 4 := by
    have h10 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2]
    nlinarith only [h10, mul_self_nonneg ((q : ℝ) ^ 2 - 4), sq_nonneg ((q : ℝ) - 1)]
  have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg hr0 hW0.le)
  linarith only [h3, h4, h6, h7, h8, h10]

end Means

/-! ## Bilinear maps on pairs of operators -/

section Bilinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The square operators on the register. -/
abbrev Op (n q : ℕ) := Matrix (Reg n q) (Reg n q) ℂ

/-- `F` at two matrix units. -/
def unitF (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (p r : Reg n q × Reg n q) : H :=
  F (Matrix.single p.1 p.2 1) (Matrix.single r.1 r.2 1)

/-- `F` at two matrix units, with the indices regrouped. -/
def unitR (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (z z' : Reg n q × Reg n q) : H := unitF F (z'.2, z.2) (z.1, z'.1)

theorem sum_regroup {R V : Type*} [Fintype R] [AddCommMonoid V] (g : R × R → R × R → V) :
    ∑ p : R × R, ∑ r : R × R, g p r = ∑ z : R × R, ∑ z' : R × R, g (z'.2, z.2) (z.1, z'.1) := by
  let e : (R × R) × (R × R) ≃ (R × R) × (R × R) :=
    ⟨fun u => ((u.2.1, u.1.2), (u.2.2, u.1.1)), fun u => ((u.2.2, u.1.2), (u.1.1, u.2.1)), fun _ => rfl, fun _ => rfl⟩
  calc ∑ p : R × R, ∑ r : R × R, g p r = ∑ u : (R × R) × (R × R), g u.1 u.2 := (Fintype.sum_prod_type' g).symm
    _ = ∑ u : (R × R) × (R × R), g (u.2.2, u.1.2) (u.1.1, u.2.1) := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∑ z : R × R, ∑ z' : R × R, g (z'.2, z.2) (z.1, z'.1) :=
      Fintype.sum_prod_type' fun z z' : R × R => g (z'.2, z.2) (z.1, z'.1)

theorem op_eq_sum (A : Op n q) : A = ∑ p : Reg n q × Reg n q, A p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]

theorem apply_eq_sum (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (A B : Op n q) :
    F A B = ∑ p : Reg n q × Reg n q, A p.1 p.2 • ∑ r : Reg n q × Reg n q, B r.1 r.2 • unitF F p r := by
  have h1 : ∀ C : Op n q, F C B = ∑ r : Reg n q × Reg n q, B r.1 r.2 • F C (Matrix.single r.1 r.2 1) := fun C => by
    have h := congrArg (F C) (op_eq_sum B)
    rw [map_sum (F C)] at h
    exact h.trans (Finset.sum_congr rfl fun r _ => map_smul (F C) _ _)
  have h2 : F A = ∑ p : Reg n q × Reg n q, A p.1 p.2 • F (Matrix.single p.1 p.2 1) := by
    have h := congrArg F (op_eq_sum A)
    rw [map_sum F] at h
    exact h.trans (Finset.sum_congr rfl fun p _ => map_smul F _ _)
  rw [h2, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.smul_apply, h1]
  rfl

theorem apply_eq_sum_regroup (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (A B : Op n q) :
    F A B = ∑ z : Reg n q × Reg n q, ∑ z' : Reg n q × Reg n q, (A z'.2 z.2 * B z.1 z'.1) • unitR F z z' := by
  have h : ∀ p : Reg n q × Reg n q, A p.1 p.2 • ∑ r : Reg n q × Reg n q, B r.1 r.2 • unitF F p r =
      ∑ r : Reg n q × Reg n q, (A p.1 p.2 * B r.1 r.2) • unitF F p r := fun p => by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => smul_smul _ _ _
  rw [apply_eq_sum, Finset.sum_congr rfl fun p _ => h p]
  exact sum_regroup fun p r : Reg n q × Reg n q => (A p.1 p.2 * B r.1 r.2) • unitF F p r

variable [NeZero q]

/-- The mean of `F (P_s P_a) (P_b P_s)ᴴ` over the strings `s`. -/
def ee (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (a b : PString n q) : H :=
  ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, F (pauli s * pauli a) ((pauli b * pauli s)ᴴ)

/-- The same mean with the weights `siteWt y`. -/
def eew (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (y : Fin n) (a b : PString n q) : H :=
  ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, (siteWt y s : ℂ) • F (pauli s * pauli a) ((pauli b * pauli s)ᴴ)

/-- The coefficients of the expansion of `F U Uᴴ` in the entries of `Uᴴ P_b U`. -/
def coefF (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (b : PString n q) (z : Reg n q × Reg n q) : H :=
  ∑ z' : Reg n q × Reg n q, (((q : ℂ) ^ n)⁻¹ * star (pauli b z'.1 z'.2)) • unitR F z z'

theorem pow_ne (n : ℕ) : ((q : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))

/-- `F U Uᴴ` in terms of the operators `Uᴴ P_s U`. -/
theorem apply_unitary_eq (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (U : Op n q) :
    F U Uᴴ = ∑ s : PString n q, ∑ z : Reg n q × Reg n q, tw1 s U z.1 z.2 • coefF F s z := by
  rw [apply_eq_sum_regroup]
  symm
  calc ∑ s : PString n q, ∑ z : Reg n q × Reg n q, tw1 s U z.1 z.2 • coefF F s z
      = ∑ z : Reg n q × Reg n q, ∑ s : PString n q, tw1 s U z.1 z.2 • coefF F s z := Finset.sum_comm
    _ = ∑ z : Reg n q × Reg n q, ∑ z' : Reg n q × Reg n q, ∑ s : PString n q,
          (tw1 s U z.1 z.2 * (((q : ℂ) ^ n)⁻¹ * star (pauli s z'.1 z'.2))) • unitR F z z' := by
        refine Finset.sum_congr rfl fun z _ => ?_
        refine (Finset.sum_congr rfl fun s _ => ?_).trans Finset.sum_comm
        unfold coefF
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun z' _ => smul_smul _ _ _
    _ = ∑ z : Reg n q × Reg n q, ∑ z' : Reg n q × Reg n q, (U z'.2 z.2 * Uᴴ z.1 z'.1) • unitR F z z' := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
        rw [← Finset.sum_smul]
        have h : ∑ s : PString n q, tw1 s U z.1 z.2 * (((q : ℂ) ^ n)⁻¹ * star (pauli s z'.1 z'.2)) =
            Uᴴ z.1 z'.1 * U z'.2 z.2 := sum_tw_mul Uᴴ U z.1 z.2 z'.1 z'.2
        rw [h, mul_comm]

theorem sum_pauli_pair (A B : Op n q) (l k k' i : Reg n q) :
    ∑ s : PString n q, (pauli s * A) l k * star ((B * pauli s) k' i) = (q : ℂ) ^ n * (A i k * star (B k' l)) := by
  have h : ∀ s : PString n q, (pauli s * A) l k * star ((B * pauli s) k' i) =
      ∑ r, star (B k' r) * (((1 : Op n q) * pauli s * A) l k * star (pauli s r i)) := fun s => by
    have h0 : (B * pauli s) k' i = ∑ r, B k' r * pauli s r i := Matrix.mul_apply
    rw [h0, star_sum, Finset.mul_sum, Matrix.one_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [star_mul']
    ring
  have h2 : ∀ r, ∑ s : PString n q, star (B k' r) * (((1 : Op n q) * pauli s * A) l k * star (pauli s r i)) =
      if l = r then star (B k' r) * ((q : ℂ) ^ n * A i k) else 0 := fun r => by
    rw [← Finset.mul_sum, sum_mul_pauli_star, Matrix.one_apply]
    by_cases hr : l = r
    · rw [ite_eq_left hr, ite_eq_left hr, one_mul]
    · rw [ite_eq_right hr, ite_eq_right hr, zero_mul, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_comm, Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ l)]
  ring

/-- The means `ee` in terms of the coefficients `coefF`. -/
theorem ee_eq (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (a b : PString n q) :
    ee F a b = ∑ z : Reg n q × Reg n q, pauli a z.1 z.2 • coefF F b z := by
  have h : ∀ s : PString n q, F (pauli s * pauli a) ((pauli b * pauli s)ᴴ) =
      ∑ z : Reg n q × Reg n q, ∑ z' : Reg n q × Reg n q,
        ((pauli s * pauli a) z'.2 z.2 * star ((pauli b * pauli s) z'.1 z.1)) • unitR F z z' := fun s =>
    apply_eq_sum_regroup F (pauli s * pauli a) ((pauli b * pauli s)ᴴ)
  have h1 : ∑ s : PString n q, F (pauli s * pauli a) ((pauli b * pauli s)ᴴ) =
      ∑ z : Reg n q × Reg n q, ∑ z' : Reg n q × Reg n q,
        ((q : ℂ) ^ n * (pauli a z.1 z.2 * star (pauli b z'.1 z'.2))) • unitR F z z' := by
    rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [← Finset.sum_smul, sum_pauli_pair]
  have hW : ((q : ℂ) ^ (2 * n))⁻¹ * (q : ℂ) ^ n = ((q : ℂ) ^ n)⁻¹ := by
    rw [two_mul, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne (q := q) n), mul_one]
  unfold ee
  rw [h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold coefF
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [smul_smul, smul_smul]
  refine congrArg (fun c : ℂ => c • unitR F z z') ?_
  rw [← mul_assoc, hW]
  ring

/-! ## The Haar average -/

theorem haar_norm_sq (hq : 2 ≤ q) (hn : 1 ≤ n) (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) :
    ∫ U : UG (Reg n q), ‖F (U : Op n q) (U : Op n q)ᴴ‖ ^ 2 ∂haar (Reg n q) =
      ∑ b : PString n q, ∑ a : PString n q, haarKernel b a * ‖ee F a b‖ ^ 2 := by
  have hcov := covHaar1 (n := n) (q := q) haarPauliTwirl hq hn
  -- the product of two entries, times the inner product of the coefficients
  have hint : ∀ t t' : PString n q × (Reg n q × Reg n q), Integrable (fun U : UG (Reg n q) =>
      tw1 t.1 (U : Op n q) t.2.1 t.2.2 * star (tw1 t'.1 (U : Op n q) t'.2.1 t'.2.2) *
        inner ℂ (coefF F t'.1 t'.2) (coefF F t.1 t.2)) (haar (Reg n q)) := fun t t' =>
    (integrable_cov_entry (haar (Reg n q)) (fun U : UG (Reg n q) => tw1 t.1 (U : Op n q))
      (fun U : UG (Reg n q) => tw1 t'.1 (U : Op n q)) ((continuous_tw1 t.1).comp continuous_subtype_val)
      ((continuous_tw1 t'.1).comp continuous_subtype_val) t.2.1 t.2.2 t'.2.1 t'.2.2).mul_const _
  have h2 : ∀ U : UG (Reg n q), ((‖F (U : Op n q) (U : Op n q)ᴴ‖ ^ 2 : ℝ) : ℂ) =
      ∑ t : PString n q × (Reg n q × Reg n q), ∑ t' : PString n q × (Reg n q × Reg n q),
        tw1 t.1 (U : Op n q) t.2.1 t.2.2 * star (tw1 t'.1 (U : Op n q) t'.2.1 t'.2.2) *
          inner ℂ (coefF F t'.1 t'.2) (coefF F t.1 t.2) := fun U => by
    have h3 : F (U : Op n q) (U : Op n q)ᴴ =
        ∑ t : PString n q × (Reg n q × Reg n q), tw1 t.1 (U : Op n q) t.2.1 t.2.2 • coefF F t.1 t.2 := by
      rw [Fintype.sum_prod_type]
      exact apply_unitary_eq F (U : Op n q)
    rw [h3]
    exact ofReal_norm_sq_sum (fun t : PString n q × (Reg n q × Reg n q) => tw1 t.1 (U : Op n q) t.2.1 t.2.2)
      fun t => coefF F t.1 t.2
  have h4 : ∀ t t' : PString n q × (Reg n q × Reg n q), ∫ U : UG (Reg n q),
      tw1 t.1 (U : Op n q) t.2.1 t.2.2 * star (tw1 t'.1 (U : Op n q) t'.2.1 t'.2.2) *
        inner ℂ (coefF F t'.1 t'.2) (coefF F t.1 t.2) ∂haar (Reg n q) =
      (if t.1 = t'.1 then ∑ s', ((haarKernel t.1 s' : ℝ) : ℂ) *
        (pauli s' t.2.1 t.2.2 * star (pauli s' t'.2.1 t'.2.2)) else 0) *
          inner ℂ (coefF F t'.1 t'.2) (coefF F t.1 t.2) := fun t t' => by
    rw [integral_mul_const]
    exact congrArg (fun z : ℂ => z * inner ℂ (coefF F t'.1 t'.2) (coefF F t.1 t.2))
      (hcov t.1 t'.1 t.2.1 t.2.2 t'.2.1 t'.2.2)
  have h5 : ∀ s s' : PString n q, ((haarKernel s s' * ‖ee F s' s‖ ^ 2 : ℝ) : ℂ) = ((haarKernel s s' : ℝ) : ℂ) *
      ∑ u : Reg n q × Reg n q, ∑ u' : Reg n q × Reg n q, pauli s' u.1 u.2 * star (pauli s' u'.1 u'.2) *
        inner ℂ (coefF F s u') (coefF F s u) := fun s s' => by
    rw [Complex.ofReal_mul, ee_eq]
    exact congrArg (fun z : ℂ => ((haarKernel s s' : ℝ) : ℂ) * z)
      (ofReal_norm_sq_sum (fun u : Reg n q × Reg n q => pauli s' u.1 u.2) fun u => coefF F s u)
  have h1 : ((∫ U : UG (Reg n q), ‖F (U : Op n q) (U : Op n q)ᴴ‖ ^ 2 ∂haar (Reg n q) : ℝ) : ℂ) =
      ((∑ b : PString n q, ∑ a : PString n q, haarKernel b a * ‖ee F a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine (integral_congr_ae (Filter.Eventually.of_forall h2)).trans ?_
    rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ => hint t t']
    have h6 : ∀ t : PString n q × (Reg n q × Reg n q), ∫ U : UG (Reg n q),
        ∑ t' : PString n q × (Reg n q × Reg n q),
          tw1 t.1 (U : Op n q) t.2.1 t.2.2 * star (tw1 t'.1 (U : Op n q) t'.2.1 t'.2.2) *
            inner ℂ (coefF F t'.1 t'.2) (coefF F t.1 t.2) ∂haar (Reg n q) =
        ∑ t' : PString n q × (Reg n q × Reg n q),
          (if t.1 = t'.1 then ∑ s', ((haarKernel t.1 s' : ℝ) : ℂ) *
            (pauli s' t.2.1 t.2.2 * star (pauli s' t'.2.1 t'.2.2)) else 0) *
              inner ℂ (coefF F t'.1 t'.2) (coefF F t.1 t.2) := fun t => by
      rw [integral_finsetSum _ fun t' _ => hint t t']
      exact Finset.sum_congr rfl fun t' _ => h4 t t'
    refine (Finset.sum_congr rfl fun t _ => h6 t).trans ?_
    refine (comb_sum haarKernel fun t t' : PString n q × (Reg n q × Reg n q) =>
      inner ℂ (coefF F t'.1 t'.2) (coefF F t.1 t.2)).trans ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun s' _ => (h5 s s').symm
  exact Complex.ofReal_injective h1

/-- The part of the Haar average from the strings `a, b ≠ 0`. -/
def restF (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) : ℝ :=
  ∑ a : PString n q, ∑ b : PString n q, if a = 0 ∨ b = 0 then 0 else ‖ee F a b‖ ^ 2

theorem restF_nonneg (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) : 0 ≤ restF F :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _

private theorem sum_zero_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι) (f : ι → ι → ℝ) :
    ∑ a, ∑ b, (if a = o then (if b = o then f a b else 0) else 0) = f o o := by
  have h : ∀ a, ∑ b, (if a = o then (if b = o then f a b else 0) else 0) = if a = o then f a o else 0 := fun a => by
    by_cases ha : a = o
    · have h1 : ∀ b, (if a = o then (if b = o then f a b else 0) else 0) = if b = o then f a b else 0 := fun b =>
        ite_eq_left ha
      rw [ite_eq_left ha, Finset.sum_congr rfl fun b _ => h1 b,
        Finset.sum_ite_eq' Finset.univ o fun b => f a b, ite_eq_left (Finset.mem_univ o)]
    · have h1 : ∀ b, (if a = o then (if b = o then f a b else 0) else 0) = 0 := fun b => ite_eq_right ha
      rw [ite_eq_right ha, Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_ite_eq' Finset.univ o fun a => f a o,
    ite_eq_left (Finset.mem_univ o)]

private theorem sum_off_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι) (f : ι → ι → ℝ) :
    ∑ a, ∑ b, (if a = o ∨ b = o then 0 else f a b) = ∑ a, ∑ b, f a b - ∑ a, f a o - ∑ b, f o b + f o o := by
  have h1 : ∀ a b, (if a = o ∨ b = o then 0 else f a b) = f a b - (if b = o then f a b else 0) -
      (if a = o then f a b else 0) + (if a = o then (if b = o then f a b else 0) else 0) := fun a b => by
    by_cases ha : a = o <;> by_cases hb : b = o <;> simp [ha, hb]
  have h2 : ∑ a, ∑ b, (if b = o then f a b else 0) = ∑ a, f a o := Finset.sum_congr rfl fun a _ => by
    rw [Finset.sum_ite_eq' Finset.univ o fun b => f a b, ite_eq_left (Finset.mem_univ o)]
  have h3 : ∑ a, ∑ b, (if a = o then f a b else 0) = ∑ b, f o b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by
      rw [Finset.sum_ite_eq' Finset.univ o fun a => f a b, ite_eq_left (Finset.mem_univ o)]
  have h4 : ∀ a, ∑ b, (if a = o ∨ b = o then 0 else f a b) = ∑ b, f a b - ∑ b, (if b = o then f a b else 0) -
      ∑ b, (if a = o then f a b else 0) + ∑ b, (if a = o then (if b = o then f a b else 0) else 0) := fun a => by
    rw [Finset.sum_congr rfl fun b _ => h1 a b, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun a _ => h4 a, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h2, h3,
    sum_zero_zero]

/-- **The Haar average** of `‖F U Uᴴ‖²`. -/
theorem haar_value (hq : 2 ≤ q) (hn : 1 ≤ n) (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) :
    ∫ U : UG (Reg n q), ‖F (U : Op n q) (U : Op n q)ᴴ‖ ^ 2 ∂haar (Reg n q) =
      ‖ee F 0 0‖ ^ 2 + ((q : ℝ) ^ (2 * n) - 1)⁻¹ * restF F := by
  have h1 : ∀ a b : PString n q, haarKernel b a * ‖ee F a b‖ ^ 2 =
      (if a = 0 then (if b = 0 then ‖ee F a b‖ ^ 2 else 0) else 0) +
        ((q : ℝ) ^ (2 * n) - 1)⁻¹ * (if a = 0 ∨ b = 0 then 0 else ‖ee F a b‖ ^ 2) := fun a b => by
    generalize ‖ee F a b‖ ^ 2 = f
    unfold haarKernel
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  rw [haar_norm_sq hq hn F, Finset.sum_comm]
  have h2 : ∀ a : PString n q, ∑ b : PString n q, haarKernel b a * ‖ee F a b‖ ^ 2 =
      ∑ b : PString n q, (if a = 0 then (if b = 0 then ‖ee F a b‖ ^ 2 else 0) else 0) +
        ((q : ℝ) ^ (2 * n) - 1)⁻¹ * ∑ b : PString n q, (if a = 0 ∨ b = 0 then 0 else ‖ee F a b‖ ^ 2) := fun a => by
    rw [Finset.sum_congr rfl fun b _ => h1 a b, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_zero_zero (0 : PString n q) fun a b => ‖ee F a b‖ ^ 2]
  rfl

/-! ## Completeness of the Pauli strings -/

theorem sum_pauli_star (x y x' y' : Reg n q) :
    ∑ s : PString n q, pauli s x y * star (pauli s x' y') = if x = x' ∧ y = y' then (((q : ℝ) ^ n : ℝ) : ℂ) else 0 := by
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact Rqc.sum_pauliStr_mul_star x y x' y'

theorem sum_star_pauli (x y x' y' : Reg n q) :
    ∑ s : PString n q, star (pauli s x y) * star (star (pauli s x' y')) =
      if x = x' ∧ y = y' then (((q : ℝ) ^ n : ℝ) : ℂ) else 0 := by
  have h : star (∑ s : PString n q, pauli s x y * star (pauli s x' y')) =
      star (if x = x' ∧ y = y' then (((q : ℝ) ^ n : ℝ) : ℂ) else 0) := congrArg star (sum_pauli_star x y x' y')
  have hs : star (if x = x' ∧ y = y' then (((q : ℝ) ^ n : ℝ) : ℂ) else 0) =
      if x = x' ∧ y = y' then (((q : ℝ) ^ n : ℝ) : ℂ) else 0 := by
    rw [apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal]
  rw [star_sum, hs] at h
  rw [← h]
  exact Finset.sum_congr rfl fun s _ => (star_mul' _ _).symm

/-- **Completeness.** -/
theorem sum_ee (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) :
    (q : ℝ) ^ (2 * n) * ∑ a : PString n q, ∑ b : PString n q, ‖ee F a b‖ ^ 2 =
      ∑ u : PString n q, ∑ v : PString n q, ‖F (pauli u) (pauli v)ᴴ‖ ^ 2 := by
  have hd : ((q : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hP : ∀ z z' : Reg n q × Reg n q, ∑ s : PString n q, pauli s z.1 z.2 * star (pauli s z'.1 z'.2) =
      if z = z' then (((q : ℝ) ^ n : ℝ) : ℂ) else 0 := fun z z' =>
    (sum_pauli_star z.1 z.2 z'.1 z'.2).trans (if_congr Prod.ext_iff.symm rfl rfl)
  have hQ : ∀ z z' : Reg n q × Reg n q, ∑ s : PString n q, (((q : ℂ) ^ n)⁻¹ * star (pauli s z.1 z.2)) *
      star (((q : ℂ) ^ n)⁻¹ * star (pauli s z'.1 z'.2)) = if z = z' then ((((q : ℝ) ^ n)⁻¹ : ℝ) : ℂ) else 0 := fun z z' => by
    have h1 : star (((q : ℂ) ^ n)⁻¹) = ((q : ℂ) ^ n)⁻¹ := by
      have h2 : ((q : ℂ) ^ n)⁻¹ = ((((q : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
      rw [h2, Complex.star_def, Complex.conj_ofReal]
    have h3 : ∀ s : PString n q, (((q : ℂ) ^ n)⁻¹ * star (pauli s z.1 z.2)) *
        star (((q : ℂ) ^ n)⁻¹ * star (pauli s z'.1 z'.2)) =
        ((q : ℂ) ^ n)⁻¹ * ((q : ℂ) ^ n)⁻¹ * (star (pauli s z.1 z.2) * star (star (pauli s z'.1 z'.2))) := fun s => by
      rw [star_mul', h1]
      ring
    rw [Finset.sum_congr rfl fun s _ => h3 s, ← Finset.mul_sum, sum_star_pauli]
    by_cases h : z = z'
    · rw [ite_eq_left h, ite_eq_left (Prod.ext_iff.1 h), Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
        mul_assoc, inv_mul_cancel₀ (pow_ne (q := q) n), mul_one]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Prod.ext_iff.2 h'), mul_zero]
  have hR : ∀ r r' : Reg n q × Reg n q, ∑ s : PString n q, star (pauli s r.2 r.1) * star (star (pauli s r'.2 r'.1)) =
      if r = r' then (((q : ℝ) ^ n : ℝ) : ℂ) else 0 := fun r r' =>
    (sum_star_pauli r.2 r.1 r'.2 r'.1).trans
      (if_congr ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩ rfl rfl)
  -- the left side
  have h1 : ∑ a : PString n q, ∑ b : PString n q, ‖ee F a b‖ ^ 2 =
      ∑ z : Reg n q × Reg n q, ∑ z' : Reg n q × Reg n q, ‖unitR F z z'‖ ^ 2 := by
    calc ∑ a : PString n q, ∑ b : PString n q, ‖ee F a b‖ ^ 2
        = ∑ b : PString n q, ∑ a : PString n q, ‖ee F a b‖ ^ 2 := Finset.sum_comm
      _ = ∑ b : PString n q, (q : ℝ) ^ n * ∑ z : Reg n q × Reg n q, ‖coefF F b z‖ ^ 2 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← sum_norm_sq_eq (fun (a : PString n q) (z : Reg n q × Reg n q) => pauli a z.1 z.2) hP (coefF F b)]
          exact Finset.sum_congr rfl fun a _ => congrArg (fun x : H => ‖x‖ ^ 2) (ee_eq F a b)
      _ = (q : ℝ) ^ n * ∑ z : Reg n q × Reg n q, ∑ b : PString n q, ‖coefF F b z‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (q : ℝ) ^ n * ∑ z : Reg n q × Reg n q, ((q : ℝ) ^ n)⁻¹ * ∑ z' : Reg n q × Reg n q, ‖unitR F z z'‖ ^ 2 := by
          refine congrArg (fun x : ℝ => (q : ℝ) ^ n * x) (Finset.sum_congr rfl fun z _ => ?_)
          exact sum_norm_sq_eq (fun (b : PString n q) (z' : Reg n q × Reg n q) =>
            ((q : ℂ) ^ n)⁻¹ * star (pauli b z'.1 z'.2)) hQ (unitR F z)
      _ = ∑ z : Reg n q × Reg n q, ∑ z' : Reg n q × Reg n q, ‖unitR F z z'‖ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  -- the right side
  have h2 : ∀ u v : PString n q, F (pauli u) (pauli v)ᴴ = ∑ p : Reg n q × Reg n q, pauli u p.1 p.2 •
      ∑ r : Reg n q × Reg n q, star (pauli v r.2 r.1) • unitF F p r := fun u v => apply_eq_sum F (pauli u) (pauli v)ᴴ
  have h3 : ∑ u : PString n q, ∑ v : PString n q, ‖F (pauli u) (pauli v)ᴴ‖ ^ 2 =
      (q : ℝ) ^ n * ((q : ℝ) ^ n * ∑ p : Reg n q × Reg n q, ∑ r : Reg n q × Reg n q, ‖unitF F p r‖ ^ 2) := by
    calc ∑ u : PString n q, ∑ v : PString n q, ‖F (pauli u) (pauli v)ᴴ‖ ^ 2
        = ∑ v : PString n q, ∑ u : PString n q, ‖F (pauli u) (pauli v)ᴴ‖ ^ 2 := Finset.sum_comm
      _ = ∑ v : PString n q, (q : ℝ) ^ n * ∑ p : Reg n q × Reg n q,
            ‖∑ r : Reg n q × Reg n q, star (pauli v r.2 r.1) • unitF F p r‖ ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← sum_norm_sq_eq (fun (u : PString n q) (p : Reg n q × Reg n q) => pauli u p.1 p.2) hP
            fun p => ∑ r : Reg n q × Reg n q, star (pauli v r.2 r.1) • unitF F p r]
          exact Finset.sum_congr rfl fun u _ => congrArg (fun x : H => ‖x‖ ^ 2) (h2 u v)
      _ = (q : ℝ) ^ n * ∑ p : Reg n q × Reg n q, ∑ v : PString n q,
            ‖∑ r : Reg n q × Reg n q, star (pauli v r.2 r.1) • unitF F p r‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (q : ℝ) ^ n * ∑ p : Reg n q × Reg n q, (q : ℝ) ^ n * ∑ r : Reg n q × Reg n q, ‖unitF F p r‖ ^ 2 := by
          refine congrArg (fun x : ℝ => (q : ℝ) ^ n * x) (Finset.sum_congr rfl fun p _ => ?_)
          exact sum_norm_sq_eq (fun (v : PString n q) (r : Reg n q × Reg n q) => star (pauli v r.2 r.1)) hR (unitF F p)
      _ = (q : ℝ) ^ n * ((q : ℝ) ^ n * ∑ p : Reg n q × Reg n q, ∑ r : Reg n q × Reg n q, ‖unitF F p r‖ ^ 2) := by
          rw [← Finset.mul_sum]
  have h4 : ∑ p : Reg n q × Reg n q, ∑ r : Reg n q × Reg n q, ‖unitF F p r‖ ^ 2 =
      ∑ z : Reg n q × Reg n q, ∑ z' : Reg n q × Reg n q, ‖unitR F z z'‖ ^ 2 :=
    sum_regroup fun p r : Reg n q × Reg n q => ‖unitF F p r‖ ^ 2
  rw [h1, h3, h4, ← mul_assoc, ← pow_add, ← two_mul]

theorem restF_eq (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) :
    restF F = ((q : ℝ) ^ (2 * n))⁻¹ * (∑ u : PString n q, ∑ v : PString n q, ‖F (pauli u) (pauli v)ᴴ‖ ^ 2) -
      ∑ a : PString n q, ‖ee F a 0‖ ^ 2 - ∑ b : PString n q, ‖ee F 0 b‖ ^ 2 + ‖ee F 0 0‖ ^ 2 := by
  have hW : ((q : ℝ) ^ (2 * n)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [← sum_ee, ← mul_assoc, inv_mul_cancel₀ hW, one_mul]
  exact sum_off_zero (0 : PString n q) fun a b => ‖ee F a b‖ ^ 2

end Bilinear

/-! ## The restriction to the sites outside `y` -/

section Restricted

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem embedBlock_conjTranspose (s : Fin N ↪ Fin n) (U : Matrix (Reg N q) (Reg N q) ℂ) :
    embedBlock s Uᴴ = (embedBlock s U)ᴴ := (query_embedBlock Query.adj s U).symm

/-- `embedBlock s` as a linear map. -/
def embL (q : ℕ) (s : Fin N ↪ Fin n) : Op N q →ₗ[ℂ] Op n q where
  toFun U := embedBlock s U
  map_add' U V := by
    ext x y
    rw [Matrix.add_apply, embedBlock_apply', embedBlock_apply', embedBlock_apply', Matrix.add_apply, add_mul]
  map_smul' c U := by
    ext x y
    rw [RingHom.id_apply, Matrix.smul_apply, embedBlock_apply', embedBlock_apply', Matrix.smul_apply, smul_mul_assoc]

/-- `F` at operators on the sites `s`. -/
def resF (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (s : Fin N ↪ Fin n) : Op N q →ₗ[ℂ] Op N q →ₗ[ℂ] H :=
  F.compl₁₂ (embL q s) (embL q s)

theorem resF_apply (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (s : Fin N ↪ Fin n) (A B : Op N q) :
    resF F s A B = F (embedBlock s A) (embedBlock s B) := rfl

/-- The string `a` on the sites `s`, extended by the identity. -/
def extS [NeZero q] (s : Fin N ↪ Fin n) (a : PString N q) : PString n q := Function.extend s a 0

variable [NeZero q]

theorem extS_apply (s : Fin N ↪ Fin n) (a : PString N q) (j : Fin N) : extS s a (s j) = a j :=
  s.injective.extend_apply a 0 j

theorem extS_off (s : Fin N ↪ Fin n) (a : PString N q) {i : Fin n} (hi : ∀ j, s j ≠ i) : extS s a i = 0 :=
  Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi j hj

theorem extS_zero (s : Fin N ↪ Fin n) : extS s (0 : PString N q) = 0 := by
  funext i
  by_cases hi : ∃ j, s j = i
  · obtain ⟨j, rfl⟩ := hi
    exact extS_apply s 0 j
  · exact extS_off s 0 fun j hj => hi ⟨j, hj⟩

theorem mem_compl_map (s : Fin N ↪ Fin n) {i : Fin n} : i ∈ (Finset.univ.map s)ᶜ ↔ ∀ j, s j ≠ i := by
  rw [Finset.mem_compl, Finset.mem_map]
  exact ⟨fun h j hj => h ⟨j, Finset.mem_univ j, hj⟩, fun h ⟨j, _, hj⟩ => h j hj⟩

theorem embedBlock_pauli (s : Fin N ↪ Fin n) (a : PString N q) : embedBlock s (pauli a) = pauli (extS s a) := by
  ext x y
  rw [embedBlock_apply']
  have h1 : pauli (extS s a) x y =
      (∏ j : Fin N, weyl q (a j) (x (s j)) (y (s j))) *
        ∏ i ∈ (Finset.univ.map s)ᶜ, weyl q (extS s a i) (x i) (y i) := by
    have h2 : (∏ i ∈ Finset.univ.map s, weyl q (extS s a i) (x i) (y i)) *
        ∏ i ∈ (Finset.univ.map s)ᶜ, weyl q (extS s a i) (x i) (y i) = ∏ i, weyl q (extS s a i) (x i) (y i) :=
      Finset.prod_mul_prod_compl (Finset.univ.map s) fun i => weyl q (extS s a i) (x i) (y i)
    have h3 : ∏ i ∈ Finset.univ.map s, weyl q (extS s a i) (x i) (y i) =
        ∏ j : Fin N, weyl q (a j) (x (s j)) (y (s j)) := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun j _ => by rw [extS_apply]
    rw [h3] at h2
    exact h2.symm
  have h4 : ∏ i ∈ (Finset.univ.map s)ᶜ, weyl q (extS s a i) (x i) (y i) =
      if ∀ o : OutSite s, x o.1 = y o.1 then 1 else 0 := by
    have h5 : ∀ i ∈ (Finset.univ.map s)ᶜ, weyl q (extS s a i) (x i) (y i) = if x i = y i then 1 else 0 := fun i hi => by
      rw [extS_off s a ((mem_compl_map s).1 hi), weyl_zero', Matrix.one_apply]
    rw [Finset.prod_congr rfl h5]
    by_cases hx : ∀ o : OutSite s, x o.1 = y o.1
    · rw [ite_eq_left hx]
      exact Finset.prod_eq_one fun i hi => ite_eq_left (hx ⟨i, (mem_compl_map s).1 hi⟩)
    · rw [ite_eq_right hx]
      obtain ⟨o, ho⟩ := not_forall.1 hx
      exact Finset.prod_eq_zero ((mem_compl_map s).2 o.2) (ite_eq_right ho)
  rw [h1, h4]
  rfl

/-- A sum over the strings on the sites other than `y`. -/
theorem sum_extS {y : Fin n} {s : Fin N ↪ Fin n} (hs : ∀ i, (∃ j, s j = i) ↔ i ≠ y) {V : Type*} [AddCommMonoid V]
    (φ : PString n q → V) : ∑ t : PString N q, φ (extS s t) = ∑ t : PString n q, if t y = 0 then φ t else 0 := by
  have hy : ∀ j, s j ≠ y := fun j => (hs (s j)).1 ⟨j, rfl⟩
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (extS s) (fun t j => t (s j)) (fun t _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun t _ => funext fun j => extS_apply s t j) (fun t ht => funext fun i => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, extS_off s t hy⟩
  · by_cases hi : i = y
    · rw [hi, extS_off s _ hy]
      exact (Finset.mem_filter.1 ht).2.symm
    · obtain ⟨j, rfl⟩ := (hs i).2 hi
      exact extS_apply s _ j

theorem sum_extS_wt {y : Fin n} {s : Fin N ↪ Fin n} (hs : ∀ i, (∃ j, s j = i) ↔ i ≠ y) (φ : PString n q → ℝ) :
    ∑ t : PString N q, φ (extS s t) = ((q : ℝ) ^ 2)⁻¹ * ∑ t : PString n q, siteWt y t * φ t := by
  have hq2 : ((q : ℝ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [sum_extS hs φ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold siteWt
  by_cases h : t y = 0
  · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, inv_mul_cancel₀ hq2, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero]

/-- **The identity at the site `y`** gives the weights `siteWt y`. -/
theorem ee_restrict (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) {y : Fin n} {s : Fin N ↪ Fin n}
    (hs : ∀ i, (∃ j, s j = i) ↔ i ≠ y) (hN : N + 1 = n) (a b : PString N q) :
    ee (resF F s) a b = eew F y (extS s a) (extS s b) := by
  have h1 : ∀ t : PString N q, resF F s (pauli t * pauli a) ((pauli b * pauli t)ᴴ) =
      F (pauli (extS s t) * pauli (extS s a)) ((pauli (extS s b) * pauli (extS s t))ᴴ) := fun t => by
    rw [resF_apply, embedBlock_conjTranspose, embedBlock_mul, embedBlock_mul, embedBlock_pauli s t, embedBlock_pauli s a,
      embedBlock_pauli s b]
  have hW : ((q : ℂ) ^ (2 * N))⁻¹ = ((q : ℂ) ^ (2 * n))⁻¹ * (((q : ℝ) ^ 2 : ℝ) : ℂ) := by
    have h2 : (q : ℂ) ^ (2 * n) = (q : ℂ) ^ (2 * N) * (q : ℂ) ^ 2 := by
      rw [← hN, ← pow_add]
      rfl
    rw [h2, Complex.ofReal_pow, Complex.ofReal_natCast, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne (q := q) 2), mul_one]
  unfold ee eew
  rw [Finset.sum_congr rfl fun t _ => h1 t,
    sum_extS hs fun t => F (pauli t * pauli (extS s a)) ((pauli (extS s b) * pauli t)ᴴ), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold siteWt
  by_cases h : t y = 0
  · rw [ite_eq_left h, ite_eq_left h, smul_smul, ← hW]
  · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero, zero_smul, smul_zero, smul_zero]

/-- The part of the average over a site `y` that does not come from `a = b = 0`. -/
def partW (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) (y : Fin n) : ℝ :=
  ((q : ℝ) ^ (2 * n))⁻¹ * (∑ u : PString n q, ∑ v : PString n q, siteWt y u * siteWt y v * ‖F (pauli u) (pauli v)ᴴ‖ ^ 2) -
    ∑ a : PString n q, siteWt y a * ‖eew F y a 0‖ ^ 2 - ∑ b : PString n q, siteWt y b * ‖eew F y 0 b‖ ^ 2

private theorem inv_mul_le_of_pos {W W' Q P z : ℝ} (hQ : 1 ≤ Q) (hW : W = W' * Q) (hW' : 1 < W')
    (hB : 0 ≤ Q⁻¹ * P + z) (hz : 0 ≤ z) : (W - 1)⁻¹ * P ≤ (W' - 1)⁻¹ * (Q⁻¹ * P + z) := by
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ
  have h1 : 0 < W' - 1 := sub_pos.2 hW'
  have h2 : W' ≤ W := by
    rw [hW]
    exact le_mul_of_one_le_right (by linarith only [hW']) hQ
  have h3 : 0 < W - 1 := by linarith only [h1, h2]
  rcases le_total P 0 with hP | hP
  · exact (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h3.le) hP).trans (mul_nonneg (inv_nonneg.2 h1.le) hB)
  · have h4 : (W' - 1) * Q ≤ W - 1 := by
      rw [hW]
      linarith only [hQ]
    have h5 : (W - 1)⁻¹ ≤ ((W' - 1) * Q)⁻¹ := inv_anti₀ (mul_pos h1 hQ0) h4
    have h6 := mul_le_mul_of_nonneg_right h5 hP
    have h7 : ((W' - 1) * Q)⁻¹ * P = (W' - 1)⁻¹ * (Q⁻¹ * P) := by
      rw [mul_inv, mul_assoc]
    have h8 := mul_nonneg (inv_nonneg.2 h1.le) hz
    rw [h7] at h6
    rw [mul_add]
    linarith only [h6, h8]

/-- **The average for the identity at the site `y`**, from below. -/
theorem restricted_lower (hq : 2 ≤ q) (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) {y : Fin n} {s : Fin N ↪ Fin n}
    (hs : ∀ i, (∃ j, s j = i) ↔ i ≠ y) (hN : N + 1 = n) (hN1 : 1 ≤ N) :
    ‖eew F y 0 0‖ ^ 2 + ((q : ℝ) ^ (2 * n) - 1)⁻¹ * partW F y ≤
      ∫ U : UG (Reg N q), ‖F (embedBlock s (U : Op N q)) (embedBlock s (U : Op N q))ᴴ‖ ^ 2 ∂haar (Reg N q) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith only [hq2]
  have h1 : ∫ U : UG (Reg N q), ‖F (embedBlock s (U : Op N q)) (embedBlock s (U : Op N q))ᴴ‖ ^ 2 ∂haar (Reg N q) =
      ∫ U : UG (Reg N q), ‖resF F s (U : Op N q) (U : Op N q)ᴴ‖ ^ 2 ∂haar (Reg N q) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U =>
      congrArg (fun B : Op n q => ‖F (embedBlock s (U : Op N q)) B‖ ^ 2) (embedBlock_conjTranspose s (U : Op N q)).symm)
  have hW : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ (2 * N) * (q : ℝ) ^ 2 := by
    rw [← hN, ← pow_add]
    rfl
  have h00 : ee (resF F s) 0 0 = eew F y 0 0 := by rw [ee_restrict F hs hN, extS_zero]
  -- the three sums over strings on `N` sites
  have hX : ∑ u : PString N q, ∑ v : PString N q, ‖resF F s (pauli u) (pauli v)ᴴ‖ ^ 2 =
      ((q : ℝ) ^ 2)⁻¹ * (((q : ℝ) ^ 2)⁻¹ *
        ∑ u : PString n q, ∑ v : PString n q, siteWt y u * siteWt y v * ‖F (pauli u) (pauli v)ᴴ‖ ^ 2) := by
    have h2 : ∀ u v : PString N q, ‖resF F s (pauli u) (pauli v)ᴴ‖ ^ 2 =
        ‖F (pauli (extS s u)) (pauli (extS s v))ᴴ‖ ^ 2 := fun u v => by
      rw [resF_apply, embedBlock_conjTranspose, embedBlock_pauli s u, embedBlock_pauli s v]
    have h3 : ∀ u : PString N q, ∑ v : PString N q, ‖resF F s (pauli u) (pauli v)ᴴ‖ ^ 2 =
        ((q : ℝ) ^ 2)⁻¹ * ∑ v : PString n q, siteWt y v * ‖F (pauli (extS s u)) (pauli v)ᴴ‖ ^ 2 := fun u => by
      rw [Finset.sum_congr rfl fun v _ => h2 u v]
      exact sum_extS_wt hs fun v => ‖F (pauli (extS s u)) (pauli v)ᴴ‖ ^ 2
    rw [Finset.sum_congr rfl fun u _ => h3 u, ← Finset.mul_sum,
      sum_extS_wt hs fun u => ∑ v : PString n q, siteWt y v * ‖F (pauli u) (pauli v)ᴴ‖ ^ 2]
    refine congrArg (fun x : ℝ => ((q : ℝ) ^ 2)⁻¹ * (((q : ℝ) ^ 2)⁻¹ * x)) (Finset.sum_congr rfl fun u _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => (mul_assoc _ _ _).symm
  have hA : ∑ a : PString N q, ‖ee (resF F s) a 0‖ ^ 2 =
      ((q : ℝ) ^ 2)⁻¹ * ∑ a : PString n q, siteWt y a * ‖eew F y a 0‖ ^ 2 := by
    have h2 : ∀ a : PString N q, ‖ee (resF F s) a 0‖ ^ 2 = ‖eew F y (extS s a) 0‖ ^ 2 := fun a => by
      rw [ee_restrict F hs hN, extS_zero]
    rw [Finset.sum_congr rfl fun a _ => h2 a]
    exact sum_extS_wt hs fun a => ‖eew F y a 0‖ ^ 2
  have hB : ∑ b : PString N q, ‖ee (resF F s) 0 b‖ ^ 2 =
      ((q : ℝ) ^ 2)⁻¹ * ∑ b : PString n q, siteWt y b * ‖eew F y 0 b‖ ^ 2 := by
    have h2 : ∀ b : PString N q, ‖ee (resF F s) 0 b‖ ^ 2 = ‖eew F y 0 (extS s b)‖ ^ 2 := fun b => by
      rw [ee_restrict F hs hN, extS_zero]
    rw [Finset.sum_congr rfl fun b _ => h2 b]
    exact sum_extS_wt hs fun b => ‖eew F y 0 b‖ ^ 2
  have hR : restF (resF F s) = ((q : ℝ) ^ 2)⁻¹ * partW F y + ‖eew F y 0 0‖ ^ 2 := by
    rw [restF_eq, hX, hA, hB, h00]
    unfold partW
    rw [hW, mul_inv]
    ring
  have hpos := restF_nonneg (resF F s)
  rw [hR] at hpos
  have hW' : (1 : ℝ) < (q : ℝ) ^ (2 * N) := one_lt_pow₀ (by linarith only [hq2]) (by omega)
  have hQ : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hq2])
  rw [h1, haar_value hq hN1 (resF F s), h00, hR]
  exact add_le_add le_rfl (inv_mul_le_of_pos hQ hW hW' hpos (sq_nonneg _))

end Restricted

/-! ## The mean over the sites -/

section Average

variable [NeZero q] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `F` has norm at most one at pairs of unitary operators. -/
def UnitBound (F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H) : Prop :=
  ∀ A B : Op n q, A ∈ unitary (Op n q) → B ∈ unitary (Op n q) → ‖F A B‖ ≤ 1

theorem pauli_mem_unitary (s : PString n q) : (pauli s : Op n q) ∈ unitary (Op n q) := Rqc.pauliStr_mem_unitary s

omit [NeZero q] in
theorem conjTranspose_mem_unitary {A : Op n q} (hA : A ∈ unitary (Op n q)) : Aᴴ ∈ unitary (Op n q) :=
  Query.apply_mem_unitary Query.adj hA

theorem UnitBound.norm_term_le {F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H} (hF : UnitBound F) (a b s : PString n q) :
    ‖F (pauli s * pauli a) ((pauli b * pauli s)ᴴ)‖ ≤ 1 :=
  hF _ _ (mul_mem (pauli_mem_unitary s) (pauli_mem_unitary a))
    (conjTranspose_mem_unitary (mul_mem (pauli_mem_unitary b) (pauli_mem_unitary s)))

/-- The weights change the square of the mean `ee F 0 0` by at most the order `1/√m` on average. -/
theorem sum_norm_ee_sub_le {F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H} (hF : UnitBound F) (β : Finset (Fin n)) :
    β.card * ‖ee F 0 0‖ ^ 2 - ∑ y ∈ β, ‖eew F y 0 0‖ ^ 2 ≤ 2 * q * √(β.card : ℝ) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hW : (0 : ℝ) < (q : ℝ) ^ (2 * n) := pow_pos hq0 _
  obtain ⟨v, hv⟩ : ∃ v : PString n q → H, ∀ s, v s = F (pauli s * pauli 0) ((pauli 0 * pauli s)ᴴ) := ⟨_, fun _ => rfl⟩
  have hv1 : ∀ s, ‖v s‖ ≤ 1 := fun s => by
    rw [hv]
    exact hF.norm_term_le 0 0 s
  have hZ : ee F 0 0 = ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, v s := by
    unfold ee
    exact congrArg (fun z : H => ((q : ℂ) ^ (2 * n))⁻¹ • z) (Finset.sum_congr rfl fun s _ => (hv s).symm)
  have hZ1 : ‖ee F 0 0‖ ≤ 1 := by
    rw [hZ]
    exact norm_mean_le hv1
  obtain ⟨φ, hφ⟩ : ∃ φ : PString n q → ℝ, ∀ s, φ s = (inner ℂ (ee F 0 0) (v s)).re := ⟨_, fun _ => rfl⟩
  have hφ1 : ∀ s, |φ s| ≤ 1 := fun s => by
    rw [hφ]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) hZ1).trans (hv1 s)
  have h1 : ∀ y, ‖ee F 0 0‖ ^ 2 - ‖eew F y 0 0‖ ^ 2 ≤
      -(2 * (((q : ℝ) ^ (2 * n))⁻¹ * ∑ s, (siteWt y s - 1) * φ s)) := fun y => by
    obtain ⟨w, hw⟩ : ∃ w : H, w = ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, ((siteWt y s - 1 : ℝ) : ℂ) • v s := ⟨_, rfl⟩
    have h2 : eew F y 0 0 = ee F 0 0 + w := by
      have h3 : eew F y 0 0 = ((q : ℂ) ^ (2 * n))⁻¹ • ∑ s, (siteWt y s : ℂ) • v s := by
        unfold eew
        exact congrArg (fun z : H => ((q : ℂ) ^ (2 * n))⁻¹ • z)
          (Finset.sum_congr rfl fun s _ => congrArg (fun z : H => (siteWt y s : ℂ) • z) (hv s).symm)
      rw [h3, hZ, hw]
      exact mean_wt_eq y v
    have h4 : (inner ℂ (ee F 0 0) w).re = ((q : ℝ) ^ (2 * n))⁻¹ * ∑ s, (siteWt y s - 1) * φ s := by
      have h5 : ((q : ℂ) ^ (2 * n))⁻¹ = ((((q : ℝ) ^ (2 * n))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
      rw [hw, h5, inner_smul_right, Complex.re_ofReal_mul, inner_sum, Complex.re_sum]
      refine congrArg (fun x : ℝ => ((q : ℝ) ^ (2 * n))⁻¹ * x) (Finset.sum_congr rfl fun s _ => ?_)
      rw [inner_smul_right, Complex.re_ofReal_mul, hφ]
    have h6 : ‖ee F 0 0 + w‖ ^ 2 = ‖ee F 0 0‖ ^ 2 + 2 * (inner ℂ (ee F 0 0) w).re + ‖w‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) _ _
    rw [h2, h6, h4]
    linarith only [sq_nonneg ‖w‖]
  have h2 : |∑ y ∈ β, ∑ s : PString n q, (siteWt y s - 1) * φ s| ≤ (q : ℝ) ^ (2 * n) * q * √(β.card : ℝ) :=
    abs_sum_wt_le β (fun (y : Fin n) (s : PString n q) => siteWt y s - 1) φ hφ1 card_strings hq0.le sum_centred_le
  have h3 := (abs_le.1 h2).1
  have h4 : β.card * ‖ee F 0 0‖ ^ 2 - ∑ y ∈ β, ‖eew F y 0 0‖ ^ 2 =
      ∑ y ∈ β, (‖ee F 0 0‖ ^ 2 - ‖eew F y 0 0‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h5 : ∑ y ∈ β, -(2 * (((q : ℝ) ^ (2 * n))⁻¹ * ∑ s : PString n q, (siteWt y s - 1) * φ s)) =
      2 * (((q : ℝ) ^ (2 * n))⁻¹ * -∑ y ∈ β, ∑ s : PString n q, (siteWt y s - 1) * φ s) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have h6 : ((q : ℝ) ^ (2 * n))⁻¹ * -∑ y ∈ β, ∑ s : PString n q, (siteWt y s - 1) * φ s ≤ q * √(β.card : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (neg_le.1 h3) (inv_nonneg.2 hW.le)).trans (le_of_eq ?_)
    rw [mul_assoc, ← mul_assoc, inv_mul_cancel₀ hW.ne', one_mul]
  rw [h4]
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [h5]
  linarith only [h6]

/-- The weights change the mean of `‖F P_u P_vᴴ‖²` by at most the order `1/√m` on average. -/
theorem sum_pair_sub_le {F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H} (hF : UnitBound F) (β : Finset (Fin n)) :
    β.card * (∑ u : PString n q, ∑ v : PString n q, ‖F (pauli u) (pauli v)ᴴ‖ ^ 2) -
      ∑ y ∈ β, ∑ u : PString n q, ∑ v : PString n q, siteWt y u * siteWt y v * ‖F (pauli u) (pauli v)ᴴ‖ ^ 2 ≤
        ((q : ℝ) ^ (2 * n)) ^ 2 * (q : ℝ) ^ 2 * √(β.card : ℝ) := by
  have hcard : (Fintype.card (PString n q × PString n q) : ℝ) = ((q : ℝ) ^ (2 * n)) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, card_strings, sq]
  have h1 : |∑ y ∈ β, ∑ t : PString n q × PString n q,
      (siteWt y t.1 * siteWt y t.2 - 1) * ‖F (pauli t.1) (pauli t.2)ᴴ‖ ^ 2| ≤
        ((q : ℝ) ^ (2 * n)) ^ 2 * (q : ℝ) ^ 2 * √(β.card : ℝ) :=
    abs_sum_wt_le β (fun (y : Fin n) (t : PString n q × PString n q) => siteWt y t.1 * siteWt y t.2 - 1)
      (fun t => ‖F (pauli t.1) (pauli t.2)ᴴ‖ ^ 2)
      (fun t => (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_one₀ (norm_nonneg _)
        (hF _ _ (pauli_mem_unitary t.1) (conjTranspose_mem_unitary (pauli_mem_unitary t.2)))))
      hcard (sq_nonneg _) sum_centred_pair_le
  have h2 : ∀ y, ∑ t : PString n q × PString n q,
      (siteWt y t.1 * siteWt y t.2 - 1) * ‖F (pauli t.1) (pauli t.2)ᴴ‖ ^ 2 =
      ∑ u : PString n q, ∑ v : PString n q, siteWt y u * siteWt y v * ‖F (pauli u) (pauli v)ᴴ‖ ^ 2 -
        ∑ u : PString n q, ∑ v : PString n q, ‖F (pauli u) (pauli v)ᴴ‖ ^ 2 := fun y => by
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  linarith only [(abs_le.1 h1).1]

private theorem final_num {M z X Si So K W r q sz sX sSi sSo sA A : ℝ} (hq : 2 ≤ q) (hK : 0 ≤ K) (hKW : K * W ≤ 2)
    (hW : 0 < W) (hr : 0 ≤ r) (hM : M ≤ r * W) (hM0 : 0 ≤ M) (hz : z ≤ 1) (hA : A = z + K * (W⁻¹ * X - Si - So + z))
    (h1 : M * z - sz ≤ 2 * q * r) (h2 : M * X - sX ≤ W ^ 2 * q ^ 2 * r) (h3 : sSi ≤ M * Si + W * (3 * q ^ 4) * r)
    (h4 : sSo ≤ M * So + W * (3 * q ^ 4) * r) (h5 : sz + K * (W⁻¹ * sX - sSi - sSo) ≤ sA) :
    M * A - sA ≤ 20 * q ^ 4 * r := by
  have h6 : W⁻¹ * (M * X - sX) ≤ W * q ^ 2 * r := by
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hW.le)).trans (le_of_eq ?_)
    have h7 : W⁻¹ * W = 1 := inv_mul_cancel₀ hW.ne'
    calc W⁻¹ * (W ^ 2 * q ^ 2 * r) = (W⁻¹ * W) * (W * q ^ 2 * r) := by ring
      _ = W * q ^ 2 * r := by rw [h7, one_mul]
  have h7 : M * z ≤ r * W := (mul_le_of_le_one_right hM0 hz).trans hM
  have h8 : W⁻¹ * (M * X - sX) - (M * Si - sSi) - (M * So - sSo) + M * z ≤ W * ((q ^ 2 + 6 * q ^ 4 + 1) * r) := by
    linarith only [h6, h3, h4, h7]
  have h9 := mul_le_mul_of_nonneg_left h8 hK
  have hq2 : 4 ≤ q ^ 2 := by nlinarith only [hq]
  have hq4 : 4 * q ^ 2 ≤ q ^ 4 := by nlinarith only [hq2]
  have hc : 0 ≤ (q ^ 2 + 6 * q ^ 4 + 1) * r := mul_nonneg (by positivity) hr
  have h10 := mul_le_mul_of_nonneg_right hKW hc
  have h11 : 2 * q + 2 * (q ^ 2 + 6 * q ^ 4 + 1) ≤ 20 * q ^ 4 := by nlinarith only [hq, hq2, hq4]
  have h12 := mul_le_mul_of_nonneg_right h11 hr
  have h13 : M * A - sA ≤ (M * z - sz) + K * (W⁻¹ * (M * X - sX) - (M * Si - sSi) - (M * So - sSo) + M * z) := by
    rw [hA]
    linarith only [h5]
  have h14 : K * (W * ((q ^ 2 + 6 * q ^ 4 + 1) * r)) = K * W * ((q ^ 2 + 6 * q ^ 4 + 1) * r) := (mul_assoc _ _ _).symm
  rw [h14] at h9
  linarith only [h13, h9, h10, h12, h1]

/-- **The bound from below** for a bilinear map with norm at most one at pairs of unitary operators. -/
theorem haar_sub_le (hq : 2 ≤ q) (hn : 2 ≤ n) {F : Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] H} (hF : UnitBound F)
    {β : Finset (Fin n)} (hβ : β.Nonempty) :
    β.card * (∫ U : UG (Reg n q), ‖F (U : Op n q) (U : Op n q)ᴴ‖ ^ 2 ∂haar (Reg n q)) -
      ∑ y ∈ β, ∫ U : UG (Reg (({y} : Finset (Fin n))ᶜ.card) q),
        ‖F (embedBlock (siteOf {y}) (U : Op (({y} : Finset (Fin n))ᶜ.card) q))
          (embedBlock (siteOf {y}) (U : Op (({y} : Finset (Fin n))ᶜ.card) q))ᴴ‖ ^ 2
            ∂haar (Reg (({y} : Finset (Fin n))ᶜ.card) q) ≤ 20 * (q : ℝ) ^ 4 * √(β.card : ℝ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hW2 : (2 : ℝ) ≤ (q : ℝ) ^ (2 * n) := by
    have h1 : (q : ℝ) ^ 1 ≤ (q : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by linarith only [hq2]) (by omega)
    rw [pow_one] at h1
    exact hq2.trans h1
  have hW0 : (0 : ℝ) < (q : ℝ) ^ (2 * n) := by linarith only [hW2]
  -- the number of sites is at most `q ^ (2 n)`
  have hmW : (β.card : ℝ) ≤ √(β.card : ℝ) * (q : ℝ) ^ (2 * n) := by
    have h1 : β.card ≤ n := (Finset.card_le_univ β).trans_eq (Fintype.card_fin n)
    have h2 : n < q ^ n := Nat.lt_pow_self (by omega)
    have h3 : q ^ n ≤ q ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (β.card : ℝ) ≤ (q : ℝ) ^ (2 * n) := by exact_mod_cast h1.trans (h2.le.trans h3)
    have h5 : (1 : ℝ) ≤ β.card := by exact_mod_cast hβ.card_pos
    have h6 : √(β.card : ℝ) * √(β.card : ℝ) = β.card := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have h7 : (0 : ℝ) ≤ √(β.card : ℝ) := Real.sqrt_nonneg _
    have h8 : √(β.card : ℝ) ≤ (q : ℝ) ^ (2 * n) := by
      have h9 := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.2 h5) h7
      rw [mul_one, h6] at h9
      exact h9.trans h4
    have h9 := mul_le_mul_of_nonneg_left h8 h7
    rwa [h6] at h9
  have hK : (0 : ℝ) ≤ ((q : ℝ) ^ (2 * n) - 1)⁻¹ := inv_nonneg.2 (by linarith only [hW2])
  have hKW : ((q : ℝ) ^ (2 * n) - 1)⁻¹ * (q : ℝ) ^ (2 * n) ≤ 2 := by
    have h1 : (0 : ℝ) < (q : ℝ) ^ (2 * n) - 1 := by linarith only [hW2]
    have h2 : (q : ℝ) ^ (2 * n) ≤ 2 * ((q : ℝ) ^ (2 * n) - 1) := by linarith only [hW2]
    refine (mul_le_mul_of_nonneg_left h2 hK).trans (le_of_eq ?_)
    calc ((q : ℝ) ^ (2 * n) - 1)⁻¹ * (2 * ((q : ℝ) ^ (2 * n) - 1))
        = 2 * (((q : ℝ) ^ (2 * n) - 1)⁻¹ * ((q : ℝ) ^ (2 * n) - 1)) := by ring
      _ = 2 := by rw [inv_mul_cancel₀ h1.ne', mul_one]
  have hz : ‖ee F 0 0‖ ^ 2 ≤ 1 := by
    refine pow_le_one₀ (norm_nonneg _) ?_
    exact norm_mean_le (v := fun s => F (pauli s * pauli 0) ((pauli 0 * pauli s)ᴴ)) fun s => hF.norm_term_le 0 0 s
  have hA := haar_value hq (by omega) F
  rw [restF_eq] at hA
  have hSi : ∑ y ∈ β, ∑ a : PString n q, siteWt y a * ‖eew F y a 0‖ ^ 2 ≤
      β.card * ∑ a : PString n q, ‖ee F a 0‖ ^ 2 + (q : ℝ) ^ (2 * n) * (3 * (q : ℝ) ^ 4) * √(β.card : ℝ) :=
    sum_eew_le hq hβ (fun a s => F (pauli s * pauli a) ((pauli 0 * pauli s)ᴴ)) fun a s => hF.norm_term_le a 0 s
  have hSo : ∑ y ∈ β, ∑ b : PString n q, siteWt y b * ‖eew F y 0 b‖ ^ 2 ≤
      β.card * ∑ b : PString n q, ‖ee F 0 b‖ ^ 2 + (q : ℝ) ^ (2 * n) * (3 * (q : ℝ) ^ 4) * √(β.card : ℝ) :=
    sum_eew_le hq hβ (fun b s => F (pauli s * pauli 0) ((pauli b * pauli s)ᴴ)) fun b s => hF.norm_term_le 0 b s
  have hlow : ∑ y ∈ β, ‖eew F y 0 0‖ ^ 2 + ((q : ℝ) ^ (2 * n) - 1)⁻¹ * (((q : ℝ) ^ (2 * n))⁻¹ *
        (∑ y ∈ β, ∑ u : PString n q, ∑ v : PString n q, siteWt y u * siteWt y v * ‖F (pauli u) (pauli v)ᴴ‖ ^ 2) -
      ∑ y ∈ β, ∑ a : PString n q, siteWt y a * ‖eew F y a 0‖ ^ 2 -
      ∑ y ∈ β, ∑ b : PString n q, siteWt y b * ‖eew F y 0 b‖ ^ 2) ≤
      ∑ y ∈ β, ∫ U : UG (Reg (({y} : Finset (Fin n))ᶜ.card) q),
        ‖F (embedBlock (siteOf {y}) (U : Op (({y} : Finset (Fin n))ᶜ.card) q))
          (embedBlock (siteOf {y}) (U : Op (({y} : Finset (Fin n))ᶜ.card) q))ᴴ‖ ^ 2
            ∂haar (Reg (({y} : Finset (Fin n))ᶜ.card) q) := by
    have h1 : ∀ y ∈ β, ‖eew F y 0 0‖ ^ 2 + ((q : ℝ) ^ (2 * n) - 1)⁻¹ * partW F y ≤
        ∫ U : UG (Reg (({y} : Finset (Fin n))ᶜ.card) q),
          ‖F (embedBlock (siteOf {y}) (U : Op (({y} : Finset (Fin n))ᶜ.card) q))
            (embedBlock (siteOf {y}) (U : Op (({y} : Finset (Fin n))ᶜ.card) q))ᴴ‖ ^ 2
              ∂haar (Reg (({y} : Finset (Fin n))ᶜ.card) q) := fun y _ => by
      have hc : ({y} : Finset (Fin n))ᶜ.card + 1 = n := by
        have h2 := Finset.card_add_card_compl ({y} : Finset (Fin n))
        rw [Finset.card_singleton, Fintype.card_fin] at h2
        omega
      exact restricted_lower hq F (s := siteOf {y})
        (fun i => exists_siteOf.trans (not_congr Finset.mem_singleton)) hc (by omega)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h1)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold partW
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact final_num hq2 hK hKW hW0 (Real.sqrt_nonneg _) hmW (Nat.cast_nonneg _) hz hA (sum_norm_ee_sub_le hF β)
    (sum_pair_sub_le hF β) hSi hSo hlow

end Average

/-! ## The acceptance probability as the square of a norm -/

section Amplitude

/-- `O ↦ b O cᴴ` as a vector. -/
def ampVec {B : Type*} [Fintype B] (b c : Matrix B B ℂ) : Matrix B B ℂ →ₗ[ℂ] EuclideanSpace ℂ (B × B) where
  toFun O := WithLp.toLp 2 fun p => (b * O * cᴴ) p.1 p.2
  map_add' O O' := by
    ext p
    have h : b * (O + O') * cᴴ = b * O * cᴴ + b * O' * cᴴ := by rw [Matrix.mul_add, Matrix.add_mul]
    exact congrFun (congrFun h p.1) p.2
  map_smul' r O := by
    ext p
    have h : b * (r • O) * cᴴ = r • (b * O * cᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    exact congrFun (congrFun h p.1) p.2

theorem norm_sq_ampVec {B : Type*} [Fintype B] (b c O : Matrix B B ℂ) :
    ‖ampVec b c O‖ ^ 2 = (bᴴ * b * (O * (cᴴ * c) * Oᴴ)).trace.re := by
  have h1 : (bᴴ * b * (O * (cᴴ * c) * Oᴴ)).trace = ((b * O * cᴴ) * (b * O * cᴴ)ᴴ).trace := by
    have h2 : (b * O * cᴴ) * (b * O * cᴴ)ᴴ = b * (O * (cᴴ * c) * Oᴴ) * bᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_comm (b * (O * (cᴴ * c) * Oᴴ)) bᴴ]
    exact congrArg Matrix.trace (Matrix.mul_assoc bᴴ b _)
  have h3 : ‖ampVec b c O‖ ^ 2 = ∑ p : B × B, ‖(b * O * cᴴ) p.1 p.2‖ ^ 2 := EuclideanSpace.norm_sq_eq (ampVec b c O)
  have h4 : ((b * O * cᴴ) * (b * O * cᴴ)ᴴ).trace = ∑ i, ∑ j, (b * O * cᴴ) i j * star ((b * O * cᴴ) i j) :=
    Finset.sum_congr rfl fun i _ => Matrix.mul_apply
  rw [h1, h3, h4, Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem apply_add_fwd : ∀ (Q : Query), Q.forward = true → ∀ A B : Op n q, Q.apply (A + B) = Q.apply A + Q.apply B
  | .fwd, _, _, _ => rfl
  | .trans, _, A, B => Matrix.transpose_add A B
  | .adj, h, _, _ => absurd h (by decide)
  | .conj, h, _, _ => absurd h (by decide)

theorem apply_smul_fwd : ∀ (Q : Query), Q.forward = true → ∀ (c : ℂ) (A : Op n q), Q.apply (c • A) = c • Q.apply A
  | .fwd, _, _, _ => rfl
  | .trans, _, c, A => Matrix.transpose_smul c A
  | .adj, h, _, _ => absurd h (by decide)
  | .conj, h, _, _ => absurd h (by decide)

theorem map_star_conjTranspose (A : Op n q) : (Aᴴ).map star = Aᵀ := by
  ext i j
  exact star_star (A j i)

theorem apply_add_bwd : ∀ (Q : Query), Q.forward = false → ∀ A B : Op n q,
    Q.apply (A + B)ᴴ = Q.apply Aᴴ + Q.apply Bᴴ
  | .fwd, h, _, _ => absurd h (by decide)
  | .trans, h, _, _ => absurd h (by decide)
  | .adj, _, A, B => by
      change (A + B)ᴴᴴ = Aᴴᴴ + Bᴴᴴ
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  | .conj, _, A, B => by
      change ((A + B)ᴴ).map star = (Aᴴ).map star + (Bᴴ).map star
      rw [map_star_conjTranspose, map_star_conjTranspose, map_star_conjTranspose, Matrix.transpose_add]

theorem apply_smul_bwd : ∀ (Q : Query), Q.forward = false → ∀ (c : ℂ) (A : Op n q),
    Q.apply (c • A)ᴴ = c • Q.apply Aᴴ
  | .fwd, h, _, _ => absurd h (by decide)
  | .trans, h, _, _ => absurd h (by decide)
  | .adj, _, c, A => by
      change (c • A)ᴴᴴ = c • Aᴴᴴ
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  | .conj, _, c, A => by
      change ((c • A)ᴴ).map star = c • (Aᴴ).map star
      rw [map_star_conjTranspose, map_star_conjTranspose, Matrix.transpose_smul]

end Amplitude

end OneSite

section Forms

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The output amplitude for two unrelated unitaries `A` (first query) and `B` (second query). -/
def pairOut (x : Experiment n q α) (A B : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  (B ⊗ₖ (1 : Matrix α α ℂ)) * x.V * (A ⊗ₖ (1 : Matrix α α ℂ))

/-- The acceptance form with the effect `E`: a positive semidefinite sesquilinear form in the operator `∑ᵢ Aᵢ ⊗ Bᵢ`, written for
two families of operators. -/
def accForm (x : Experiment n q α) (E : Matrix (Reg n q × α) (Reg n q × α) ℂ) {ι : Type*} [Fintype ι]
    (A B : ι → Matrix (Reg n q) (Reg n q) ℂ) : ℝ :=
  (E * ((∑ i, pairOut x (A i) (B i)) * x.ρ * (∑ i, pairOut x (A i) (B i))ᴴ)).trace.re

theorem accForm_nonneg (x : Experiment n q α) {E : Matrix (Reg n q × α) (Reg n q × α) ℂ} (hE : E.PosSemidef) {ι : Type*}
    [Fintype ι] (A B : ι → Matrix (Reg n q) (Reg n q) ℂ) : 0 ≤ accForm x E A B :=
  re_trace_mul_nonneg hE (x.ρ_psd.mul_mul_conjTranspose_same _)

/-- The amplitude of two unitaries is a unitary, so that the output has trace one. -/
theorem trace_pairOut (x : Experiment n q α) {A B : Matrix (Reg n q) (Reg n q) ℂ}
    (hA : A ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) (hB : B ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) :
    (pairOut x A B * x.ρ * (pairOut x A B)ᴴ).trace = 1 := by
  have hY : pairOut x A B ∈ unitary (Matrix (Reg n q × α) (Reg n q × α) ℂ) := by
    unfold pairOut
    exact mul_mem (mul_mem (kron_one_mem_unitary hB) x.V_unitary) (kron_one_mem_unitary hA)
  have h1 := (Unitary.mem_iff.mp hY).1
  rw [Matrix.star_eq_conjTranspose] at h1
  rw [Matrix.trace_mul_cycle, h1, Matrix.one_mul, x.ρ_trace]

/-- For the effect 1 and two unitaries, related or not, the form is one. -/
theorem accForm_one (x : Experiment n q α) {A B : Matrix (Reg n q) (Reg n q) ℂ}
    (hA : A ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) (hB : B ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) :
    accForm x 1 (fun _ : Unit => A) (fun _ => B) = 1 := by
  have h1 : ∑ _i : Unit, pairOut x A B = pairOut x A B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  change ((1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) *
    ((∑ _i : Unit, pairOut x A B) * x.ρ * (∑ _i : Unit, pairOut x A B)ᴴ)).trace.re = 1
  rw [h1, Matrix.one_mul, trace_pairOut x hA hB, Complex.one_re]

namespace OneSite

theorem pairOut_add_left (x : Experiment n q α) (A A' B : Op n q) :
    pairOut x (A + A') B = pairOut x A B + pairOut x A' B := by
  unfold pairOut
  rw [Matrix.add_kronecker, Matrix.mul_add]

theorem pairOut_smul_left (x : Experiment n q α) (r : ℂ) (A B : Op n q) : pairOut x (r • A) B = r • pairOut x A B := by
  unfold pairOut
  rw [Matrix.smul_kronecker, Matrix.mul_smul]

theorem pairOut_add_right (x : Experiment n q α) (A B B' : Op n q) :
    pairOut x A (B + B') = pairOut x A B + pairOut x A B' := by
  unfold pairOut
  rw [Matrix.add_kronecker, Matrix.add_mul, Matrix.add_mul]

theorem pairOut_smul_right (x : Experiment n q α) (r : ℂ) (A B : Op n q) : pairOut x A (r • B) = r • pairOut x A B := by
  unfold pairOut
  rw [Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul]

/-- **The amplitude** of a forward query to `A` and a backward query to `Bᴴ`, bilinear in `A` and `B`. The acceptance
probability is `‖ampF A Aᴴ‖²` if `E = bᴴ b` and `ρ = cᴴ c`. -/
def ampF (x : Experiment n q α) (b c : Matrix (Reg n q × α) (Reg n q × α) ℂ) {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true)
    (h₂ : Q₂.forward = false) :
    Op n q →ₗ[ℂ] Op n q →ₗ[ℂ] EuclideanSpace ℂ ((Reg n q × α) × (Reg n q × α)) :=
  LinearMap.mk₂ ℂ (fun A B : Op n q => ampVec b c (pairOut x (Q₁.apply A) (Q₂.apply Bᴴ)))
    (fun A A' B => by rw [apply_add_fwd Q₁ h₁, pairOut_add_left, map_add])
    (fun r A B => by rw [apply_smul_fwd Q₁ h₁, pairOut_smul_left, map_smul])
    (fun A B B' => by rw [apply_add_bwd Q₂ h₂, pairOut_add_right, map_add])
    (fun r A B => by rw [apply_smul_bwd Q₂ h₂, pairOut_smul_right, map_smul])

variable {x : Experiment n q α} {b c : Matrix (Reg n q × α) (Reg n q × α) ℂ} {Q₁ Q₂ : Query}

theorem norm_sq_ampF (hb : x.E = bᴴ * b) (hc : x.ρ = cᴴ * c) (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = false)
    (A B : Op n q) : ‖ampF x b c h₁ h₂ A B‖ ^ 2 =
      (x.E * (pairOut x (Q₁.apply A) (Q₂.apply Bᴴ) * x.ρ * (pairOut x (Q₁.apply A) (Q₂.apply Bᴴ))ᴴ)).trace.re := by
  rw [hb, hc]
  exact norm_sq_ampVec b c (pairOut x (Q₁.apply A) (Q₂.apply Bᴴ))

/-- The acceptance probability is the square of a norm. -/
theorem accept_eq_norm_sq (hb : x.E = bᴴ * b) (hc : x.ρ = cᴴ * c) (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = false)
    (U : Op n q) : accept Q₁ Q₂ x U = ‖ampF x b c h₁ h₂ U Uᴴ‖ ^ 2 := by
  rw [norm_sq_ampF hb hc h₁ h₂, Matrix.conjTranspose_conjTranspose]
  rfl

/-- The amplitude has norm at most one at any two unitaries. -/
theorem unitBound_ampF (hb : x.E = bᴴ * b) (hc : x.ρ = cᴴ * c) (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = false) :
    UnitBound (ampF x b c h₁ h₂) := by
  intro A B hA hB
  have hA' := Q₁.apply_mem_unitary hA
  have hB' := Q₂.apply_mem_unitary (conjTranspose_mem_unitary hB)
  have h1 : 0 ≤ ((1 - x.E) * (pairOut x (Q₁.apply A) (Q₂.apply Bᴴ) * x.ρ *
      (pairOut x (Q₁.apply A) (Q₂.apply Bᴴ))ᴴ)).trace.re :=
    re_trace_mul_nonneg x.E_le_one (x.ρ_psd.mul_mul_conjTranspose_same _)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_pairOut x hA' hB', Complex.sub_re, Complex.one_re,
    ← norm_sq_ampF hb hc h₁ h₂ A B] at h1
  by_contra hcon
  have h2 := not_le.1 hcon
  nlinarith only [h1, h2]

end OneSite

open OneSite in
/-- **The Haar average.** For a Haar unitary `U` the map `V ↦ Uᴴ V U` is the identity on the multiples of `1` and irreducible on
the traceless matrices. In the basis of the Pauli strings, `V ↦ tr (P_bᴴ V) P_a` is given by the families `P_s P_a` and
`P_sᴴ P_bᴴ`, up to the factor `q^n`. -/
theorem haarAcc_fwd_adj_eq [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) (x : Experiment n q α) :
    haarAccQ .fwd .adj x =
      ((q : ℝ) ^ (4 * n))⁻¹ * (accForm x x.E (fun s : PString n q => pauli s) (fun s => (pauli s)ᴴ) +
        ((q : ℝ) ^ (2 * n) - 1)⁻¹ * ∑ a : PString n q, ∑ b : PString n q, if a = 0 ∨ b = 0 then 0 else
          accForm x x.E (fun s : PString n q => pauli s * pauli a) (fun s => (pauli s)ᴴ * (pauli b)ᴴ)) := by
  obtain ⟨b, hb⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef x.E_psd
  obtain ⟨c, hc⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef x.ρ_psd
  have h₁ : Query.fwd.forward = true := rfl
  have h₂ : Query.adj.forward = false := rfl
  have hW : (((q : ℝ) ^ (2 * n))⁻¹) ^ 2 = ((q : ℝ) ^ (4 * n))⁻¹ := by
    rw [inv_pow, ← pow_mul]
    congr 2
    omega
  have h1 : ∀ a a' : PString n q, ‖ee (ampF x b c h₁ h₂) a a'‖ ^ 2 = ((q : ℝ) ^ (4 * n))⁻¹ *
      accForm x x.E (fun s : PString n q => pauli s * pauli a) (fun s => (pauli s)ᴴ * (pauli a')ᴴ) := fun a a' => by
    have h2 : ∀ s : PString n q, ampF x b c h₁ h₂ (pauli s * pauli a) ((pauli a' * pauli s)ᴴ) =
        ampVec b c (pairOut x (pauli s * pauli a) ((pauli s)ᴴ * (pauli a')ᴴ)) := fun s => by
      have h3 : (((pauli a' * pauli s : OneSite.Op n q)ᴴ)ᴴ)ᴴ = (pauli s)ᴴ * (pauli a')ᴴ := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
      exact congrArg (fun B : OneSite.Op n q => ampVec b c (pairOut x (pauli s * pauli a) B)) h3
    have h4 : ee (ampF x b c h₁ h₂) a a' = ((q : ℂ) ^ (2 * n))⁻¹ •
        ampVec b c (∑ s : PString n q, pairOut x (pauli s * pauli a) ((pauli s)ᴴ * (pauli a')ᴴ)) := by
      unfold ee
      rw [Finset.sum_congr rfl fun s _ => h2 s, ← map_sum (ampVec b c)]
    rw [h4, norm_mean_sq, hW, norm_sq_ampVec, ← hb, ← hc]
    rfl
  have h0 : ∀ s : PString n q, (pauli s * pauli 0 : OneSite.Op n q) = pauli s := fun s => by
    have h2 : (pauli (0 : PString n q) : OneSite.Op n q) = 1 := Rqc.pauliStr_zero
    rw [h2, Matrix.mul_one]
  have h0' : ∀ s : PString n q, ((pauli s)ᴴ * (pauli 0)ᴴ : OneSite.Op n q) = (pauli s)ᴴ := fun s => by
    have h2 : (pauli (0 : PString n q) : OneSite.Op n q) = 1 := Rqc.pauliStr_zero
    rw [h2, Matrix.conjTranspose_one, Matrix.mul_one]
  have h5 : haarAccQ .fwd .adj x =
      ∫ U : UG (Reg n q), ‖ampF x b c h₁ h₂ (U : OneSite.Op n q) (U : OneSite.Op n q)ᴴ‖ ^ 2 ∂haar (Reg n q) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => accept_eq_norm_sq hb hc h₁ h₂ (U : OneSite.Op n q))
  have h6 : ‖ee (ampF x b c h₁ h₂) 0 0‖ ^ 2 = ((q : ℝ) ^ (4 * n))⁻¹ *
      accForm x x.E (fun s : PString n q => pauli s) (fun s => (pauli s)ᴴ) := by
    rw [h1, funext h0, funext h0']
  have h7 : restF (ampF x b c h₁ h₂) = ((q : ℝ) ^ (4 * n))⁻¹ * ∑ a : PString n q, ∑ b : PString n q,
      if a = 0 ∨ b = 0 then 0 else
        accForm x x.E (fun s : PString n q => pauli s * pauli a) (fun s => (pauli s)ᴴ * (pauli b)ᴴ) := by
    unfold restF
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases h : a = 0 ∨ a' = 0
    · rw [ite_eq_left h, ite_eq_left h, mul_zero]
    · rw [ite_eq_right h, ite_eq_right h, h1]
  rw [h5, haar_value hq hn, h6, h7]
  ring

end Forms

namespace OneSite

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The bound from below for one experiment, before the division by the number of sites. -/
theorem haarAccQ_sub_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true)
    (h₂ : Q₂.forward = false) {β : Finset (Fin n)} (hβ : β.Nonempty) (x : Experiment n q α) :
    β.card * haarAccQ Q₁ Q₂ x - ∑ y ∈ β, offAccQ Q₁ Q₂ x {y} ≤ 20 * (q : ℝ) ^ 4 * √(β.card : ℝ) := by
  obtain ⟨b, hb⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef x.E_psd
  obtain ⟨c, hc⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef x.ρ_psd
  have h1 : haarAccQ Q₁ Q₂ x =
      ∫ U : UG (Reg n q), ‖ampF x b c h₁ h₂ (U : Op n q) (U : Op n q)ᴴ‖ ^ 2 ∂haar (Reg n q) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => accept_eq_norm_sq hb hc h₁ h₂ (U : Op n q))
  have h2 : ∀ y : Fin n, offAccQ Q₁ Q₂ x {y} = ∫ U : UG (Reg (({y} : Finset (Fin n))ᶜ.card) q),
      ‖ampF x b c h₁ h₂ (embedBlock (siteOf {y}) (U : Op (({y} : Finset (Fin n))ᶜ.card) q))
        (embedBlock (siteOf {y}) (U : Op (({y} : Finset (Fin n))ᶜ.card) q))ᴴ‖ ^ 2
          ∂haar (Reg (({y} : Finset (Fin n))ᶜ.card) q) := fun y =>
    integral_congr_ae (Filter.Eventually.of_forall fun U =>
      accept_eq_norm_sq hb hc h₁ h₂ (embedBlock (siteOf {y}) (U : Op (({y} : Finset (Fin n))ᶜ.card) q)))
  rw [h1, Finset.sum_congr rfl fun y _ => h2 y]
  exact haar_sub_le hq hn (unitBound_ampF hb hc h₁ h₂) hβ

theorem embAccQ_compl (Q₁ Q₂ : Query) (x : Experiment n q α) (s : Fin N ↪ Fin n) :
    embAccQ Q₁ Q₂ x.compl s = 1 - embAccQ Q₁ Q₂ x s := by
  have h1 : embAccQ Q₁ Q₂ x.compl s =
      ∫ U : UG (Reg N q), (1 - accept Q₁ Q₂ x (embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ))) ∂haar (Reg N q) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U =>
      accept_compl Q₁ Q₂ x (embedBlock_mem_unitary s U.2))
  have h2 : ∫ _U : UG (Reg N q), (1 : ℝ) ∂haar (Reg N q) = 1 := by simp
  rw [h1, integral_sub (integrable_const 1) (integrable_haar_of_continuous (continuous_accept Q₁ Q₂ x
    (continuous_embedBlock_haar s))), h2]
  rfl

theorem haarAccQ_compl (Q₁ Q₂ : Query) (x : Experiment n q α) : haarAccQ Q₁ Q₂ x.compl = 1 - haarAccQ Q₁ Q₂ x :=
  integral_accept_compl_haar Q₁ Q₂ x

end OneSite

/-- The bound from below with the constant `20 q⁴`. -/
theorem hideOne_lower_explicit (hq : 2 ≤ q) {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = false)
    {β : Finset (Fin n)} (hβ : β.Nonempty) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    haarAccQ Q₁ Q₂ x - 20 * (q : ℝ) ^ 4 / √(β.card : ℝ) ≤ (∑ y ∈ β, offAccQ Q₁ Q₂ x {y}) / β.card := by
  have : NeZero q := ⟨by omega⟩
  have hm : (0 : ℝ) < β.card := by exact_mod_cast hβ.card_pos
  have hr : 0 < √(β.card : ℝ) := Real.sqrt_pos.2 hm
  have hrr : √(β.card : ℝ) * √(β.card : ℝ) = β.card := Real.mul_self_sqrt hm.le
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases hn : 2 ≤ n
  · have h := OneSite.haarAccQ_sub_le hq hn h₁ h₂ hβ x
    have h3 : 20 * (q : ℝ) ^ 4 / √(β.card : ℝ) * β.card = 20 * (q : ℝ) ^ 4 * √(β.card : ℝ) := by
      calc 20 * (q : ℝ) ^ 4 / √(β.card : ℝ) * β.card
          = 20 * (q : ℝ) ^ 4 / √(β.card : ℝ) * (√(β.card : ℝ) * √(β.card : ℝ)) := by rw [hrr]
        _ = 20 * (q : ℝ) ^ 4 / √(β.card : ℝ) * √(β.card : ℝ) * √(β.card : ℝ) := (mul_assoc _ _ _).symm
        _ = 20 * (q : ℝ) ^ 4 * √(β.card : ℝ) := by rw [div_mul_cancel₀ _ hr.ne']
    rw [le_div_iff₀ hm, sub_mul, h3]
    linarith only [h]
  · have h1 : β.card ≤ n := (Finset.card_le_univ β).trans_eq (Fintype.card_fin n)
    have h2 : 0 < β.card := hβ.card_pos
    have h3 : β.card = 1 := by omega
    have h4 : haarAccQ Q₁ Q₂ x ≤ 1 := by
      rw [haarAccQ_eq_embAccQ]
      exact embAccQ_le_one Q₁ Q₂ x _
    have h5 : 0 ≤ ∑ y ∈ β, offAccQ Q₁ Q₂ x {y} := Finset.sum_nonneg fun y _ => embAccQ_nonneg Q₁ Q₂ x (siteOf {y})
    have h6 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hq2])
    rw [h3, Nat.cast_one, Real.sqrt_one, div_one, div_one]
    linarith only [h4, h5, h6]

/-- One of the two inequalities, for the first query `U` or `Uᵀ` and the second query `U†` or `Ū`, up to complex conjugation. -/
theorem hideOne_lower : ∀ q : ℕ, 2 ≤ q → ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (Q₁ Q₂ : Query), Q₁.forward = true →
    Q₂.forward = false → ∀ β : Finset (Fin n), β.Nonempty → ∀ (α : Type) [Fintype α] [DecidableEq α]
    (x : Experiment n q α), haarAccQ Q₁ Q₂ x - K / √(β.card : ℝ) ≤ (∑ y ∈ β, offAccQ Q₁ Q₂ x {y}) / β.card := by
  intro q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨20 * (q : ℝ) ^ 4, mul_pos (by norm_num) (pow_pos hq0 4), fun n Q₁ Q₂ h₁ h₂ β hβ α _ _ x =>
    hideOne_lower_explicit hq h₁ h₂ hβ x⟩

/-- Both inequalities, for a forward query followed by a backward one. -/
theorem hideOne_forward (hq : 2 ≤ q) {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = false)
    {β : Finset (Fin n)} (hβ : β.Nonempty) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    |(∑ y ∈ β, offAccQ Q₁ Q₂ x {y}) / β.card - haarAccQ Q₁ Q₂ x| ≤ 20 * (q : ℝ) ^ 4 / √(β.card : ℝ) := by
  have hm : (β.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hβ.card_pos.ne'
  have h3 := hideOne_lower_explicit hq h₁ h₂ hβ x
  have h4 := hideOne_lower_explicit hq h₁ h₂ hβ x.compl
  have h5 : ∑ y ∈ β, offAccQ Q₁ Q₂ x.compl {y} = β.card - ∑ y ∈ β, offAccQ Q₁ Q₂ x {y} := by
    have h6 : ∀ y : Fin n, offAccQ Q₁ Q₂ x.compl {y} = 1 - offAccQ Q₁ Q₂ x {y} := fun y =>
      OneSite.embAccQ_compl Q₁ Q₂ x (siteOf {y})
    rw [Finset.sum_congr rfl fun y _ => h6 y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [OneSite.haarAccQ_compl, h5, sub_div, div_self hm] at h4
  rw [abs_le]
  constructor
  · linarith only [h3]
  · linarith only [h4]

/-- **The identity at one random site is hidden**, with the constant `20 q⁴`. -/
theorem hideOne_explicit (hq : 2 ≤ q) {Q₁ Q₂ : Query} (h : Q₁.forward ≠ Q₂.forward)
    {β : Finset (Fin n)} (hβ : β.Nonempty) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    |(∑ y ∈ β, offAccQ Q₁ Q₂ x {y}) / β.card - haarAccQ Q₁ Q₂ x| ≤ 20 * (q : ℝ) ^ 4 / √(β.card : ℝ) := by
  by_cases h₁ : Q₁.forward = true
  · have h₂ : Q₂.forward = false := Bool.eq_false_iff.2 fun h2 => h (h₁.trans h2.symm)
    exact hideOne_forward hq h₁ h₂ hβ x
  · have h₁' : Q₁.forward = false := Bool.eq_false_iff.2 h₁
    have h₂' : Q₂.forward = true := by
      by_contra h2
      exact h (h₁'.trans (Bool.eq_false_iff.2 h2).symm)
    have h3 : (cq Q₁).forward = true := by rw [cq_forward, h₁']; rfl
    have h4 : (cq Q₂).forward = false := by rw [cq_forward, h₂']; rfl
    have h5 := hideOne_forward hq h3 h4 hβ (conjExp x)
    rw [haarAccQ_conj, Finset.sum_congr rfl fun y _ => offAccQ_conj Q₁ Q₂ x {y}] at h5
    exact h5

/-- **The identity at one random site is hidden.** -/
theorem hideOne : HideOne := by
  intro q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨20 * (q : ℝ) ^ 4, mul_pos (by norm_num) (pow_pos hq0 4), fun n Q₁ Q₂ h β hβ α _ _ x =>
    hideOne_explicit hq h hβ x⟩

end StrongDesign.HubGraph

end
