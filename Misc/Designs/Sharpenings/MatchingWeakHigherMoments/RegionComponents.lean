import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.Components
import Designs.Weak.Relative.HigherMoments.Merging.LowerCopies
import RqcLean.Haar.Weingarten.SplitCopies

/-!
# The twirl of a large region in terms of the components

The range of the twirl of a region `A` is spanned by the `t!` permutations of the copies on `A`, times arbitrary operators off
`A`. For a large region the permutations are almost orthogonal. So the squared norm of the twirl is at most twice the sum, over
the permutations, of the squared norms of the projections. A projection is the sum of the components on the subsets of `Aᶜ`.

**Proof idea.** By the Weingarten formula the twirl `W` of `X` has the entries `W (x, s) (y, s') = ∑ τ, [y = x ∘ τ] r τ s s'`,
where `x` and `y` are the configurations of the copies of `A` (`regionTwirl_entries`). Let `D` be the dimension of `A`. If `x`
has distinct values, then the entry at `y = x ∘ τ` is `r τ s s'`. At least half of the `D^t` configurations `x` have distinct
values, so `‖W‖² ≥ (D^t / 2) ∑ ‖r‖²`. The twirl is an orthogonal projection, so `‖W‖²` is also the pairing of `X` with `W`,
which contains only the partial traces of `X` against the permutations. The two facts together give the bound.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

/-! ## Sums over the configurations of the copies -/

/-- A sum over the range of an injective map is at most the sum over all points. -/
theorem rc_sum_injective_le {A B : Type*} [Fintype A] [Fintype B] (f : A → B) (hf : Function.Injective f)
    (G : B → ℝ) (hG : ∀ b, 0 ≤ G b) : ∑ a, G (f a) ≤ ∑ b, G b :=
  (Finset.sum_map Finset.univ (⟨f, hf⟩ : A ↪ B) G).symm.le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hG b)

/-- At least half of all families of `k` elements of a set of size `D ≥ 2 k²` have distinct entries. -/
theorem half_pow_le_descFactorial {D k : ℕ} (hD0 : 0 < D) (hD : 2 * k ^ 2 ≤ D) :
    (D : ℝ) ^ k / 2 ≤ (D.descFactorial k : ℝ) := by
  have hpos : (0 : ℝ) < D := Nat.cast_pos.2 hD0
  have hkD : k ≤ D := by
    have h := Nat.le_mul_self k
    nlinarith only [h, hD]
  have hkD' : (k : ℝ) ≤ D := Nat.cast_le.2 hkD
  have hD' : 2 * (k : ℝ) ^ 2 ≤ D := by exact_mod_cast hD
  have h1 : (((D + 1 - k : ℕ) : ℝ)) ^ k ≤ (D.descFactorial k : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial D k
  have hx : (D : ℝ) * ((k : ℝ) / D) = k := by rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
  have hle : k ≤ D + 1 := by omega
  have h2 : (D : ℝ) * (1 + -((k : ℝ) / D)) ≤ ((D + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_neg, hx]
    linarith
  have h3 : (k : ℝ) * ((k : ℝ) / D) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith only [hD']
  have h4 : (k : ℝ) / D ≤ 1 := (div_le_one hpos).2 hkD'
  have hb := one_add_mul_le_pow (a := -((k : ℝ) / D)) (by linarith only [h4]) k
  have h5 : (1 : ℝ) / 2 ≤ (1 + -((k : ℝ) / D)) ^ k := by
    refine le_trans ?_ hb
    rw [mul_neg]
    linarith only [h3]
  calc (D : ℝ) ^ k / 2 = (D : ℝ) ^ k * (1 / 2) := by ring
    _ ≤ (D : ℝ) ^ k * (1 + -((k : ℝ) / D)) ^ k := mul_le_mul_of_nonneg_left h5 (pow_nonneg hpos.le k)
    _ = ((D : ℝ) * (1 + -((k : ℝ) / D))) ^ k := (mul_pow _ _ _).symm
    _ ≤ (((D + 1 - k : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ (mul_nonneg hpos.le (by linarith only [h4])) h2 k
    _ ≤ _ := h1

section Perms

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}

/-- **The permutations are almost orthogonal.** -/
theorem card_pow_mul_sum_le [Nonempty κ] (hD : 2 * k ^ 2 ≤ Fintype.card κ) (c : Equiv.Perm (Fin k) → ℂ) :
    (Fintype.card κ : ℝ) ^ k / 2 * ∑ τ, ‖c τ‖ ^ 2 ≤
      ∑ x : Fin k → κ, ∑ y : Fin k → κ,
        ‖∑ τ : Equiv.Perm (Fin k), (if y = x ∘ ⇑τ then c τ else 0)‖ ^ 2 := by
  have h1 : ∀ x : Fin k → κ, Function.Injective x → ∑ τ, ‖c τ‖ ^ 2 ≤
      ∑ y : Fin k → κ, ‖∑ τ : Equiv.Perm (Fin k), (if y = x ∘ ⇑τ then c τ else 0)‖ ^ 2 := by
    intro x hx
    have hinj : Function.Injective fun τ : Equiv.Perm (Fin k) => x ∘ ⇑τ := fun τ τ' h =>
      Equiv.ext fun i => hx (congrFun h i)
    have hv : ∀ τ : Equiv.Perm (Fin k),
        ∑ τ' : Equiv.Perm (Fin k), (if x ∘ ⇑τ = x ∘ ⇑τ' then c τ' else 0) = c τ := by
      intro τ
      rw [Finset.sum_eq_single τ (fun τ' _ h => ite_eq_right fun h' => h (hinj h').symm)
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    have h2 := rc_sum_injective_le (fun τ : Equiv.Perm (Fin k) => x ∘ ⇑τ) hinj
      (fun y => ‖∑ τ : Equiv.Perm (Fin k), (if y = x ∘ ⇑τ then c τ else 0)‖ ^ 2) (fun y => sq_nonneg _)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun τ _ => ?_)) h2
    show ‖c τ‖ ^ 2 = ‖∑ τ' : Equiv.Perm (Fin k), (if x ∘ ⇑τ = x ∘ ⇑τ' then c τ' else 0)‖ ^ 2
    rw [hv τ]
  have h3 := rc_sum_injective_le (fun x : Fin k ↪ κ => (x : Fin k → κ)) DFunLike.coe_injective
    (fun x => ∑ y : Fin k → κ, ‖∑ τ : Equiv.Perm (Fin k), (if y = x ∘ ⇑τ then c τ else 0)‖ ^ 2)
    (fun x => Finset.sum_nonneg fun y _ => sq_nonneg _)
  refine le_trans ?_ h3
  calc (Fintype.card κ : ℝ) ^ k / 2 * ∑ τ, ‖c τ‖ ^ 2
      ≤ ((Fintype.card κ).descFactorial k : ℝ) * ∑ τ, ‖c τ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (half_pow_le_descFactorial Fintype.card_pos hD)
          (Finset.sum_nonneg fun τ _ => sq_nonneg _)
    _ = ∑ _x : Fin k ↪ κ, ∑ τ, ‖c τ‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun x _ => h1 x x.injective

/-- The pairing with a combination of permutations contains only the traces against the permutations. -/
theorem sum_re_star_perm (c : Equiv.Perm (Fin k) → ℂ) (M : (Fin k → κ) → (Fin k → κ) → ℂ) :
    ∑ x : Fin k → κ, ∑ y : Fin k → κ,
        (star (∑ τ : Equiv.Perm (Fin k), (if y = x ∘ ⇑τ then c τ else 0)) * M x y).re =
      ∑ τ : Equiv.Perm (Fin k), (star (c τ) * ∑ x : Fin k → κ, M x (x ∘ ⇑τ)).re := by
  have h1 : ∀ x y : Fin k → κ,
      (star (∑ τ : Equiv.Perm (Fin k), (if y = x ∘ ⇑τ then c τ else 0)) * M x y).re =
        ∑ τ : Equiv.Perm (Fin k), (if y = x ∘ ⇑τ then (star (c τ) * M x y).re else 0) := by
    intro x y
    rw [star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : y = x ∘ ⇑τ
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, star_zero, zero_mul, Complex.zero_re]
  calc _ = ∑ x : Fin k → κ, ∑ y : Fin k → κ, ∑ τ : Equiv.Perm (Fin k),
        (if y = x ∘ ⇑τ then (star (c τ) * M x y).re else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h1 x y
    _ = ∑ x : Fin k → κ, ∑ τ : Equiv.Perm (Fin k), ∑ y : Fin k → κ,
        (if y = x ∘ ⇑τ then (star (c τ) * M x y).re else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : Fin k → κ, ∑ τ : Equiv.Perm (Fin k), (star (c τ) * M x (x ∘ ⇑τ)).re := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_ite_eq' Finset.univ (x ∘ ⇑τ) (fun y => (star (c τ) * M x y).re),
          ite_eq_left (Finset.mem_univ _)]
    _ = ∑ τ : Equiv.Perm (Fin k), ∑ x : Fin k → κ, (star (c τ) * M x (x ∘ ⇑τ)).re := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]

/-- The relabelling `x ↦ x ∘ τ` of the families of `k` elements. -/
def copyPermFun {β : Type*} (τ : Equiv.Perm (Fin k)) : (Fin k → β) ≃ (Fin k → β) where
  toFun x := x ∘ ⇑τ
  invFun x := x ∘ ⇑(τ⁻¹)
  left_inv x := funext fun i => congrArg x (τ.apply_symm_apply i)
  right_inv x := funext fun i => congrArg x (τ.symm_apply_apply i)

end Perms

/-- The inequality between the means, for a pairing. -/
theorem rc_re_star_mul_le {w : ℝ} (hw : 0 < w) (a b : ℂ) : (star a * b).re ≤ w / 4 * ‖a‖ ^ 2 + w⁻¹ * ‖b‖ ^ 2 := by
  have h1 : (star a * b).re ≤ ‖a‖ * ‖b‖ :=
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (le_of_eq (by rw [norm_mul, norm_star]))
  have h2 : 0 ≤ w⁻¹ * (w / 2 * ‖a‖ - ‖b‖) ^ 2 := mul_nonneg (inv_nonneg.2 hw.le) (sq_nonneg _)
  have hw' : w⁻¹ * w = 1 := inv_mul_cancel₀ hw.ne'
  have h3 : w⁻¹ * (w / 2 * ‖a‖ - ‖b‖) ^ 2 = w / 4 * ‖a‖ ^ 2 - ‖a‖ * ‖b‖ + w⁻¹ * ‖b‖ ^ 2 := by
    linear_combination (w / 4 * ‖a‖ ^ 2 - ‖a‖ * ‖b‖) * hw'
  linarith only [h1, h2, h3]

/-! ## The twirl of a region -/

section Twirl

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq κ] [DecidableEq S] [DecidableEq I] in
/-- A double sum over the basis, split into the copies and the rest. -/
theorem rc_sum_sum_region (e : I ≃ (Fin k → κ) × S) (F : I → I → ℝ) :
    ∑ b, ∑ a, F a b = ∑ s : S, ∑ s' : S, ∑ x : Fin k → κ, ∑ y : Fin k → κ, F (e.symm (x, s)) (e.symm (y, s')) := by
  calc ∑ b, ∑ a, F a b = ∑ a, ∑ b, F a b := Finset.sum_comm
    _ = ∑ p : (Fin k → κ) × S, ∑ b, F (e.symm p) b := (Equiv.sum_comp e.symm fun a => ∑ b, F a b).symm
    _ = ∑ p : (Fin k → κ) × S, ∑ p' : (Fin k → κ) × S, F (e.symm p) (e.symm p') :=
        Finset.sum_congr rfl fun p _ => (Equiv.sum_comp e.symm fun b => F (e.symm p) b).symm
    _ = ∑ x : Fin k → κ, ∑ s : S, ∑ y : Fin k → κ, ∑ s' : S, F (e.symm (x, s)) (e.symm (y, s')) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ x : Fin k → κ, ∑ s : S, ∑ s' : S, ∑ y : Fin k → κ, F (e.symm (x, s)) (e.symm (y, s')) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s : S, ∑ x : Fin k → κ, ∑ s' : S, ∑ y : Fin k → κ, F (e.symm (x, s)) (e.symm (y, s')) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_comm

/-- **The range of a region twirl**: on the copies the entries are combinations of permutations. -/
theorem regionTwirl_entries (hk : k ≤ Fintype.card κ) (e : I ≃ (Fin k → κ) × S) (X : Matrix I I ℂ) :
    ∃ r : Equiv.Perm (Fin k) → S → S → ℂ, ∀ a b, Rqc.Weingarten.regionTwirl κ k e X a b =
      ∑ τ : Equiv.Perm (Fin k), (if (e b).1 = (e a).1 ∘ ⇑τ then r τ (e a).2 (e b).2 else 0) := by
  obtain ⟨T, hT⟩ : ∃ T : Equiv.Perm (Fin k) → Equiv.Perm (Fin k) → S → S → I → I → ℂ, ∀ τ σ s s' i j,
      T τ σ s s' i j = X i j * ((if s = (e i).2 then 1 else 0) * (if s' = (e j).2 then 1 else 0) *
        ((if (e j).1 = (e i).1 ∘ ⇑σ then 1 else 0) * Rqc.Weingarten.Wg (Fintype.card κ) k τ σ)) :=
    ⟨fun τ σ s s' i j => X i j * ((if s = (e i).2 then 1 else 0) * (if s' = (e j).2 then 1 else 0) *
      ((if (e j).1 = (e i).1 ∘ ⇑σ then 1 else 0) * Rqc.Weingarten.Wg (Fintype.card κ) k τ σ)),
      fun _ _ _ _ _ _ => rfl⟩
  refine ⟨fun τ s s' => ∑ i, ∑ j, ∑ σ, T τ σ s s' i j, fun a b => ?_⟩
  have h1 : Rqc.Weingarten.regionTwirl κ k e X a b =
      ∑ i, ∑ j, X i j * Rqc.choi (Rqc.Weingarten.regionTwirl κ k e) (i, a) (j, b) := by
    conv_lhs => rw [Rqc.apply_eq_sum_single (Rqc.Weingarten.regionTwirl κ k e) X]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Rqc.choi_apply]
  have h2 : ∀ i j, X i j * Rqc.choi (Rqc.Weingarten.regionTwirl κ k e) (i, a) (j, b) =
      ∑ τ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
        (if (e b).1 = (e a).1 ∘ ⇑τ then T τ σ (e a).2 (e b).2 i j else 0) := by
    intro i j
    rw [Rqc.Weingarten.choi_regionTwirl hk e]
    simp only [Rqc.Weingarten.liftChoi, Rqc.Weingarten.haarChoiW, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : (e b).1 = (e a).1 ∘ ⇑τ
    · rw [ite_eq_left h, ite_eq_left h, hT, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, zero_mul, mul_zero, mul_zero]
  have h3 : ∀ τ : Equiv.Perm (Fin k),
      (if (e b).1 = (e a).1 ∘ ⇑τ then ∑ i, ∑ j, ∑ σ, T τ σ (e a).2 (e b).2 i j else 0) =
        ∑ i, ∑ j, ∑ σ : Equiv.Perm (Fin k),
          (if (e b).1 = (e a).1 ∘ ⇑τ then T τ σ (e a).2 (e b).2 i j else 0) := by
    intro τ
    by_cases h : (e b).1 = (e a).1 ∘ ⇑τ
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, Finset.sum_const_zero]
  calc Rqc.Weingarten.regionTwirl κ k e X a b
      = ∑ i, ∑ j, ∑ τ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
          (if (e b).1 = (e a).1 ∘ ⇑τ then T τ σ (e a).2 (e b).2 i j else 0) :=
        h1.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j)
    _ = ∑ i, ∑ τ : Equiv.Perm (Fin k), ∑ j, ∑ σ : Equiv.Perm (Fin k),
          (if (e b).1 = (e a).1 ∘ ⇑τ then T τ σ (e a).2 (e b).2 i j else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ τ : Equiv.Perm (Fin k), ∑ i, ∑ j, ∑ σ : Equiv.Perm (Fin k),
          (if (e b).1 = (e a).1 ∘ ⇑τ then T τ σ (e a).2 (e b).2 i j else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun τ _ => (h3 τ).symm

/-- **The norm of a region twirl** in terms of the partial traces against the permutations of the copies. -/
theorem hsN_regionTwirl_le [Nonempty κ] (hD : 2 * k ^ 2 ≤ Fintype.card κ) (e : I ≃ (Fin k → κ) × S)
    (X : Matrix I I ℂ) :
    hsN (Rqc.Weingarten.regionTwirl κ k e X) ≤ 2 * ∑ τ : Equiv.Perm (Fin k), ((Fintype.card κ : ℝ) ^ k)⁻¹ *
      ∑ s : S, ∑ s' : S, ‖∑ x : Fin k → κ, X (e.symm (x, s)) (e.symm (x ∘ ⇑τ, s'))‖ ^ 2 := by
  have hk : k ≤ Fintype.card κ := by
    have h := Nat.le_mul_self k
    nlinarith only [h, hD]
  have hE : Rqc.IsCondExp (Rqc.Weingarten.regionTwirl κ k e) :=
    Rqc.isCondExp_groupTwirl (Rqc.haarι κ) (Rqc.Weingarten.regionRep κ k e)
  have hw : (0 : ℝ) < (Fintype.card κ : ℝ) ^ k := pow_pos (Nat.cast_pos.2 Fintype.card_pos) k
  obtain ⟨r, hr⟩ := regionTwirl_entries hk e X
  obtain ⟨W, hWdef⟩ : ∃ W, W = Rqc.Weingarten.regionTwirl κ k e X := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = (Fintype.card κ : ℝ) ^ k := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hwdef]
    exact hw
  obtain ⟨g, hg⟩ : ∃ g : Equiv.Perm (Fin k) → S → S → ℂ, ∀ τ s s',
      g τ s s' = ∑ x : Fin k → κ, X (e.symm (x, s)) (e.symm (x ∘ ⇑τ, s')) :=
    ⟨fun τ s s' => ∑ x : Fin k → κ, X (e.symm (x, s)) (e.symm (x ∘ ⇑τ, s')), fun _ _ _ => rfl⟩
  have hW : ∀ (s s' : S) (x y : Fin k → κ), W (e.symm (x, s)) (e.symm (y, s')) =
      ∑ τ : Equiv.Perm (Fin k), (if y = x ∘ ⇑τ then r τ s s' else 0) := by
    intro s s' x y
    have h := hr (e.symm (x, s)) (e.symm (y, s'))
    simp only [Equiv.apply_symm_apply] at h
    rw [hWdef]
    exact h
  -- the lower bound
  have h1 : w / 2 * ∑ s : S, ∑ s' : S, ∑ τ : Equiv.Perm (Fin k), ‖r τ s s'‖ ^ 2 ≤ hsN W := by
    have h : hsN W = ∑ s : S, ∑ s' : S, ∑ x : Fin k → κ, ∑ y : Fin k → κ,
        ‖W (e.symm (x, s)) (e.symm (y, s'))‖ ^ 2 :=
      (hsN_eq_sum W).trans (rc_sum_sum_region e fun a b => ‖W a b‖ ^ 2)
    rw [h, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s' _ => ?_
    simp only [hW s s']
    rw [hwdef]
    exact card_pow_mul_sum_le hD fun τ => r τ s s'
  -- the pairing with `X`
  have h2 : hsN W = ∑ s : S, ∑ s' : S, ∑ τ : Equiv.Perm (Fin k), (star (r τ s s') * g τ s s').re := by
    have ha : hsN W = (Wᴴ * X).trace.re := by
      rw [hWdef]
      exact (congrArg Complex.re (re_trace_map_conjTranspose_mul hE X)).symm
    rw [ha, re_trace_conjTranspose_mul_eq_sum W X]
    refine (rc_sum_sum_region e fun a b => (star (W a b) * X a b).re).trans ?_
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    simp only [hW s s', hg]
    exact sum_re_star_perm (fun τ => r τ s s') fun x y => X (e.symm (x, s)) (e.symm (y, s'))
  have h3 : hsN W ≤ w / 4 * ∑ s : S, ∑ s' : S, ∑ τ : Equiv.Perm (Fin k), ‖r τ s s'‖ ^ 2 +
      w⁻¹ * ∑ s : S, ∑ s' : S, ∑ τ : Equiv.Perm (Fin k), ‖g τ s s'‖ ^ 2 := by
    have h : ∑ s : S, ∑ s' : S, ∑ τ : Equiv.Perm (Fin k), (w / 4 * ‖r τ s s'‖ ^ 2 + w⁻¹ * ‖g τ s s'‖ ^ 2) =
        w / 4 * ∑ s : S, ∑ s' : S, ∑ τ : Equiv.Perm (Fin k), ‖r τ s s'‖ ^ 2 +
          w⁻¹ * ∑ s : S, ∑ s' : S, ∑ τ : Equiv.Perm (Fin k), ‖g τ s s'‖ ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib]
    rw [← h, h2]
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => Finset.sum_le_sum fun τ _ =>
      rc_re_star_mul_le hw0 _ _
  have h4 : ∑ τ : Equiv.Perm (Fin k), w⁻¹ * ∑ s : S, ∑ s' : S, ‖g τ s s'‖ ^ 2 =
      w⁻¹ * ∑ s : S, ∑ s' : S, ∑ τ : Equiv.Perm (Fin k), ‖g τ s s'‖ ^ 2 := by
    rw [← Finset.mul_sum]
    exact congrArg (fun z => w⁻¹ * z)
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => Finset.sum_comm))
  have h5 : hsN W ≤ 2 * ∑ τ : Equiv.Perm (Fin k), w⁻¹ * ∑ s : S, ∑ s' : S, ‖g τ s s'‖ ^ 2 := by
    rw [h4]
    linarith only [h1, h3]
  simp only [hg] at h5
  rw [← hWdef, ← hwdef]
  exact h5

end Twirl

/-! ## The projection on the sites off the region -/

section Bridge

variable {n q t : ℕ} {α : Type*}

/-- The configurations of all copies are the configurations of the copies of `A` and of `Aᶜ`. -/
def regionCopySplit (t : ℕ) (A : Finset (Fin n)) :
    (Fin t → Reg n q) ≃ (Fin t → (↥A → Fin q)) × (Fin t → (↥Aᶜ → Fin q)) where
  toFun z := (fun m => restrictB A (z m), fun m => restrictB Aᶜ (z m))
  invFun y := fun m => (regionSplit A).symm (y.1 m, y.2 m)
  left_inv z := funext fun m => regionSplit_symm_restrictB A (z m)
  right_inv y := Prod.ext (funext fun m => restrictB_regionSplit_symm A (y.1 m, y.2 m))
    (funext fun m => restrictB_compl_regionSplit_symm A (y.1 m, y.2 m))

/-- A sum over all configurations of a function of the sites of `A`. -/
theorem rc_sum_restrictB (A : Finset (Fin n)) (F : (Fin t → (↥A → Fin q)) → ℂ) :
    ∑ z : Fin t → Reg n q, F (fun m => restrictB A (z m)) =
      ((q : ℂ) ^ (Aᶜ).card) ^ t * ∑ x : Fin t → (↥A → Fin q), F x := by
  have hc : Fintype.card (Fin t → (↥Aᶜ → Fin q)) = (q ^ (Aᶜ).card) ^ t := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  calc ∑ z : Fin t → Reg n q, F (fun m => restrictB A (z m))
      = ∑ p : (Fin t → (↥A → Fin q)) × (Fin t → (↥Aᶜ → Fin q)), F p.1 :=
        Equiv.sum_comp (regionCopySplit t A) fun p => F p.1
    _ = ∑ x : Fin t → (↥A → Fin q), ∑ _y : Fin t → (↥Aᶜ → Fin q), F x := Fintype.sum_prod_type _
    _ = ∑ x : Fin t → (↥A → Fin q), ((q : ℂ) ^ (Aᶜ).card) ^ t * F x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow]
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem rc_inv_mul_mul_cancel_aux {a b S : ℂ} (hb : b ≠ 0) : (a * b)⁻¹ * (b * S) = a⁻¹ * S := by
  rw [mul_inv, mul_assoc, ← mul_assoc b⁻¹, inv_mul_cancel₀ hb, one_mul]

theorem agreeCells_region_iff (A : Finset (Fin n)) (x y : PReg n q t 0 × α) :
    AgreeCells ((Finset.univ : Finset (Fin t)) ×ˢ A) x y ↔
      (regionCopiesEquiv α t A x).1 = (regionCopiesEquiv α t A y).1 := by
  constructor
  · intro h
    funext m i
    exact h (m, i.1) (Finset.mem_product.2 ⟨Finset.mem_univ _, i.2⟩)
  · intro h p hp
    exact congrFun (congrFun h p.1) ⟨p.2, (Finset.mem_product.1 hp).2⟩

theorem putCells_region (A : Finset (Fin n)) (z : Fin t → Reg n q) (x : PReg n q t 0 × α) :
    putCells ((Finset.univ : Finset (Fin t)) ×ˢ A) z x =
      (regionCopiesEquiv α t A).symm (fun m => restrictB A (z m), (regionCopiesEquiv α t A x).2) := by
  refine ((Equiv.symm_apply_eq _).2 ?_).symm
  refine Prod.ext (funext fun m => funext fun i => ?_) (Prod.ext (funext fun m => funext fun i => ?_) rfl)
  · show z m i.1 = if (m, i.1) ∈ (Finset.univ : Finset (Fin t)) ×ˢ A then z m i.1 else x.1.1 m i.1
    rw [ite_eq_left (Finset.mem_product.2 ⟨Finset.mem_univ _, i.2⟩)]
  · show x.1.1 m i.1 = if (m, i.1) ∈ (Finset.univ : Finset (Fin t)) ×ˢ A then z m i.1 else x.1.1 m i.1
    rw [ite_eq_right fun h => Finset.mem_compl.1 i.2 (Finset.mem_product.1 h).2]

/-- The entries of `depol A M` in the coordinates of `regionCopiesEquiv`. -/
theorem depol_apply_region (hq : 1 ≤ q) (A : Finset (Fin n))
    (M : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (x y : PReg n q t 0 × α) :
    depol A M x y = if (regionCopiesEquiv α t A x).1 = (regionCopiesEquiv α t A y).1 then
      (((q : ℂ) ^ A.card) ^ t)⁻¹ * ∑ w : Fin t → (↥A → Fin q),
        M ((regionCopiesEquiv α t A).symm (w, (regionCopiesEquiv α t A x).2))
          ((regionCopiesEquiv α t A).symm (w, (regionCopiesEquiv α t A y).2)) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc : (q : ℂ) ^ (n * t) = ((q : ℂ) ^ A.card) ^ t * ((q : ℂ) ^ (Aᶜ).card) ^ t := by
    rw [← mul_pow, ← pow_add, Finset.card_add_card_compl, Fintype.card_fin, pow_mul]
  show (if AgreeCells ((Finset.univ : Finset (Fin t)) ×ˢ A) x y then ((q : ℂ) ^ (n * t))⁻¹ *
    ∑ z : Fin t → Reg n q, M (putCells ((Finset.univ : Finset (Fin t)) ×ˢ A) z x)
      (putCells ((Finset.univ : Finset (Fin t)) ×ˢ A) z y) else 0) = _
  by_cases h : AgreeCells ((Finset.univ : Finset (Fin t)) ×ˢ A) x y
  · rw [ite_eq_left h, ite_eq_left ((agreeCells_region_iff A x y).1 h)]
    have hs := rc_sum_restrictB (t := t) A fun w => M ((regionCopiesEquiv α t A).symm (w, (regionCopiesEquiv α t A x).2))
      ((regionCopiesEquiv α t A).symm (w, (regionCopiesEquiv α t A y).2))
    simp only [putCells_region]
    rw [hs, hc]
    exact rc_inv_mul_mul_cancel_aux (pow_ne_zero _ (pow_ne_zero _ hq0))
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((agreeCells_region_iff A x y).2 h')]

variable [Fintype α] [DecidableEq α]

/-- A permutation of the copies in front of `Z` permutes the row index. -/
theorem rc_permR_mul_apply (π : Equiv.Perm (Fin t)) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    (x y : PReg n q t 0 × α) :
    (permR n q α π * Z) x y = Z ((fun c => x.1.1 (π c), x.1.2), x.2) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (((fun c => x.1.1 (π c), x.1.2), x.2) : PReg n q t 0 × α)]
  · rw [permR, Matrix.of_apply, ite_eq_left rfl, one_mul]
  · intro z _ hz
    rw [permR, Matrix.of_apply, ite_eq_right hz, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The same in the coordinates of `regionCopiesEquiv`. -/
theorem rc_permR_mul_apply_region (A : Finset (Fin n)) (π : Equiv.Perm (Fin t))
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (w : Fin t → (↥A → Fin q))
    (s : (Fin t → (↥Aᶜ → Fin q)) × α) (y : PReg n q t 0 × α) :
    (permR n q α π * Z) ((regionCopiesEquiv α t A).symm (w, s)) y =
      Z ((regionCopiesEquiv α t A).symm (w ∘ ⇑π, (s.1 ∘ ⇑π, s.2))) y := by
  rw [rc_permR_mul_apply]
  obtain ⟨p, hp⟩ : ∃ p, p = (regionCopiesEquiv α t A).symm (w, s) := ⟨_, rfl⟩
  have hp' : regionCopiesEquiv α t A p = (w, s) := by rw [hp, Equiv.apply_symm_apply]
  have h1 : ∀ m, restrictB A (p.1.1 m) = w m := fun m => congrFun (congrArg Prod.fst hp') m
  have h2 : ∀ m, restrictB Aᶜ (p.1.1 m) = s.1 m := fun m =>
    congrFun (congrArg (fun z => z.2.1) hp') m
  have h3 : p.2 = s.2 := congrArg (fun z => z.2.2) hp'
  rw [← hp]
  refine congrArg (fun x => Z x y) ((Equiv.symm_apply_eq _).2 ?_).symm
  exact Prod.ext (funext fun m => (h1 (π m)).symm) (Prod.ext (funext fun m => (h2 (π m)).symm) h3.symm)

/-- The partial trace of `Z` against `τ` on the copies of `A` has the norm of `depol A (τ⁻¹ Z)`. -/
theorem hsN_depol_permR (hq : 1 ≤ q) (A : Finset (Fin n)) (τ : Equiv.Perm (Fin t))
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    (((q : ℝ) ^ A.card) ^ t)⁻¹ * ∑ s : (Fin t → (↥Aᶜ → Fin q)) × α, ∑ s' : (Fin t → (↥Aᶜ → Fin q)) × α,
        ‖∑ x : Fin t → (↥A → Fin q), Z ((regionCopiesEquiv α t A).symm (x, s))
          ((regionCopiesEquiv α t A).symm (x ∘ ⇑τ, s'))‖ ^ 2 =
      hsN (depol A (permR n q α τ⁻¹ * Z)) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((q : ℝ) ^ A.card) ^ t := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    rw [hw]
    exact pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega)))
  have hc : (Fintype.card (Fin t → (↥A → Fin q)) : ℝ) = w := by
    rw [hw]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  obtain ⟨g, hg⟩ : ∃ g : (Fin t → (↥Aᶜ → Fin q)) × α → (Fin t → (↥Aᶜ → Fin q)) × α → ℂ, ∀ s s', g s s' =
      ∑ x : Fin t → (↥A → Fin q), Z ((regionCopiesEquiv α t A).symm (x, s))
        ((regionCopiesEquiv α t A).symm (x ∘ ⇑τ, s')) :=
    ⟨fun s s' => ∑ x : Fin t → (↥A → Fin q), Z ((regionCopiesEquiv α t A).symm (x, s))
      ((regionCopiesEquiv α t A).symm (x ∘ ⇑τ, s')), fun _ _ => rfl⟩
  -- the partial trace of `τ⁻¹ Z`
  have h1 : ∀ s s' : (Fin t → (↥Aᶜ → Fin q)) × α, ∑ x : Fin t → (↥A → Fin q),
      (permR n q α τ⁻¹ * Z) ((regionCopiesEquiv α t A).symm (x, s)) ((regionCopiesEquiv α t A).symm (x, s')) =
        g (s.1 ∘ ⇑(τ⁻¹), s.2) s' := by
    intro s s'
    rw [hg]
    calc _ = ∑ x : Fin t → (↥A → Fin q), Z ((regionCopiesEquiv α t A).symm (x ∘ ⇑(τ⁻¹), (s.1 ∘ ⇑(τ⁻¹), s.2)))
          ((regionCopiesEquiv α t A).symm (x, s')) :=
          Finset.sum_congr rfl fun x _ => rc_permR_mul_apply_region A τ⁻¹ Z x s _
      _ = ∑ x : Fin t → (↥A → Fin q), Z ((regionCopiesEquiv α t A).symm ((x ∘ ⇑τ) ∘ ⇑(τ⁻¹), (s.1 ∘ ⇑(τ⁻¹), s.2)))
          ((regionCopiesEquiv α t A).symm (x ∘ ⇑τ, s')) :=
          (Equiv.sum_comp (copyPermFun τ) fun x : Fin t → (↥A → Fin q) =>
            Z ((regionCopiesEquiv α t A).symm (x ∘ ⇑(τ⁻¹), (s.1 ∘ ⇑(τ⁻¹), s.2)))
              ((regionCopiesEquiv α t A).symm (x, s'))).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hx : (x ∘ ⇑τ) ∘ ⇑(τ⁻¹) = x := (copyPermFun τ).left_inv x
          rw [hx]
  -- the entries of the projection
  have h2 : ∀ (s s' : (Fin t → (↥Aᶜ → Fin q)) × α) (u v : Fin t → (↥A → Fin q)), ‖depol A (permR n q α τ⁻¹ * Z)
      ((regionCopiesEquiv α t A).symm (u, s)) ((regionCopiesEquiv α t A).symm (v, s'))‖ ^ 2 =
        if v = u then (w⁻¹) ^ 2 * ‖g (s.1 ∘ ⇑(τ⁻¹), s.2) s'‖ ^ 2 else 0 := by
    intro s s' u v
    have h := depol_apply_region hq A (permR n q α τ⁻¹ * Z) ((regionCopiesEquiv α t A).symm (u, s))
      ((regionCopiesEquiv α t A).symm (v, s'))
    simp only [Equiv.apply_symm_apply] at h
    rw [h]
    by_cases huv : u = v
    · rw [ite_eq_left huv, ite_eq_left huv.symm, h1, norm_mul, mul_pow, norm_inv, norm_pow, norm_pow, Complex.norm_natCast, hw]
    · rw [ite_eq_right huv, ite_eq_right (Ne.symm huv), norm_zero, zero_pow two_ne_zero]
  have h3 : hsN (depol A (permR n q α τ⁻¹ * Z)) = ∑ s : (Fin t → (↥Aᶜ → Fin q)) × α,
      ∑ s' : (Fin t → (↥Aᶜ → Fin q)) × α, w⁻¹ * ‖g (s.1 ∘ ⇑(τ⁻¹), s.2) s'‖ ^ 2 := by
    refine (hsN_eq_sum _).trans ((rc_sum_sum_region (regionCopiesEquiv α t A) fun a b =>
      ‖depol A (permR n q α τ⁻¹ * Z) a b‖ ^ 2).trans ?_)
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    calc _ = ∑ u : Fin t → (↥A → Fin q), (w⁻¹) ^ 2 * ‖g (s.1 ∘ ⇑(τ⁻¹), s.2) s'‖ ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          refine (Finset.sum_congr rfl fun v _ => h2 s s' u v).trans ?_
          rw [Finset.sum_ite_eq' Finset.univ u (fun _ => (w⁻¹) ^ 2 * ‖g (s.1 ∘ ⇑(τ⁻¹), s.2) s'‖ ^ 2),
            ite_eq_left (Finset.mem_univ _)]
      _ = w * ((w⁻¹) ^ 2 * ‖g (s.1 ∘ ⇑(τ⁻¹), s.2) s'‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
      _ = _ := by
          have h := mul_inv_cancel₀ hw0
          linear_combination (w⁻¹ * ‖g (s.1 ∘ ⇑(τ⁻¹), s.2) s'‖ ^ 2) * h
  have h4 : ∑ s : (Fin t → (↥Aᶜ → Fin q)) × α, ∑ s' : (Fin t → (↥Aᶜ → Fin q)) × α,
      w⁻¹ * ‖g (s.1 ∘ ⇑(τ⁻¹), s.2) s'‖ ^ 2 = ∑ s : (Fin t → (↥Aᶜ → Fin q)) × α,
        ∑ s' : (Fin t → (↥Aᶜ → Fin q)) × α, w⁻¹ * ‖g s s'‖ ^ 2 :=
    Equiv.sum_comp ((copyPermFun τ⁻¹).prodCongr (Equiv.refl α)) fun s : (Fin t → (↥Aᶜ → Fin q)) × α =>
      ∑ s' : (Fin t → (↥Aᶜ → Fin q)) × α, w⁻¹ * ‖g s s'‖ ^ 2
  rw [h3, h4, ← hw]
  simp only [Finset.mul_sum, hg]

end Bridge

/-! ## The bound -/

/-- **The twirl of a large region**, with the explicit size `2 t^2`. -/
theorem hsN_regionCE_le {q n : ℕ} (hq : 2 ≤ q) (t : ℕ) {α : Type} [Fintype α] [DecidableEq α] (A : Finset (Fin n))
    (hA : 2 * t ^ 2 ≤ A.card) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (regionCE t 0 α A Z) ≤ 2 * ∑ π : Equiv.Perm (Fin t), ∑ B ∈ Aᶜ.powerset, compNorm π B Z ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have : Nonempty (Fin q) := ⟨⟨0, hq1⟩⟩
  have hcard : Fintype.card (↥A → Fin q) = q ^ A.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hD : 2 * t ^ 2 ≤ Fintype.card (↥A → Fin q) := by
    rw [hcard]
    calc 2 * t ^ 2 ≤ A.card := hA
      _ ≤ 2 ^ A.card := (Nat.lt_two_pow_self (n := A.card)).le
      _ ≤ q ^ A.card := Nat.pow_le_pow_left hq _
  have h := hsN_regionTwirl_le hD (regionCopiesEquiv α t A) Z
  rw [← regionCE_eq_regionTwirl] at h
  refine h.trans (le_of_eq (congrArg (fun z : ℝ => 2 * z) ?_))
  have h1 : ∀ τ : Equiv.Perm (Fin t), ((Fintype.card (↥A → Fin q) : ℝ) ^ t)⁻¹ *
      ∑ s : (Fin t → (↥Aᶜ → Fin q)) × α, ∑ s' : (Fin t → (↥Aᶜ → Fin q)) × α,
        ‖∑ x : Fin t → (↥A → Fin q), Z ((regionCopiesEquiv α t A).symm (x, s))
          ((regionCopiesEquiv α t A).symm (x ∘ ⇑τ, s'))‖ ^ 2 = ∑ B ∈ Aᶜ.powerset, compNorm τ⁻¹ B Z ^ 2 := by
    intro τ
    have hc : (Fintype.card (↥A → Fin q) : ℝ) = (q : ℝ) ^ A.card := by rw [hcard, Nat.cast_pow]
    rw [hc, hsN_depol_permR hq1 A τ Z, hsN_depol_eq_sum_siteComp hq1]
    exact Finset.sum_congr rfl fun B _ => (hsNorm_sq _).symm
  exact (Finset.sum_congr rfl fun τ _ => h1 τ).trans
    (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin t))) fun π => ∑ B ∈ Aᶜ.powerset, compNorm π B Z ^ 2)

/-- **The twirl of a large region.** The size `m` that is needed depends on `q` and `t` only. -/
theorem exists_hsN_regionCE_le {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    ∃ m : ℕ, ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α] (A : Finset (Fin n)), m ≤ A.card →
      ∀ Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
        hsN (regionCE t 0 α A Z) ≤ 2 * ∑ π : Equiv.Perm (Fin t), ∑ B ∈ Aᶜ.powerset, compNorm π B Z ^ 2 :=
  ⟨2 * t ^ 2, fun _ _ _ _ A hA Z => hsN_regionCE_le hq t A hA Z⟩

end StrongKDesign.MatchWeak

end
