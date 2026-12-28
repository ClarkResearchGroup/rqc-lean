import Designs.Strong.Relative.DegreeDecay.Matchings.DoubleCoset
import Designs.Strong.Relative.DegreeDecay.Matchings.PermSpaces

/-!
# The matching of the positions and its stabilizer

The positions `0, …, n - 1` are matched in the pairs `{2i, 2i + 1}`, `i < n / 2`; for odd `n` the last position is
unmatched. Let `H` (`posStab n`) be the group of the permutations that preserve this matching, and let `c` be a
permutation with `c x = x + 1` for `x + 1 < n`. The pairs of the matching and of its image under `c` form a cycle
through all positions if `n` is even, and a path if `n` is odd.

* `le_card_posStab`: `2^m m! ≤ |H|`, `m = n / 2`;
* `card_cosetInter_le`, `card_cosetInter_le_one`: `|H ∩ c H c⁻¹| ≤ n`, and `≤ 1` if `n` is odd;
* **`sum_norm_conv_cosetF_le`**: for `n ≥ 6`, averaging over `σ ↦ σ h c h'` contracts the functions on permutations of
  sum `0`: `m ‖conv (cosetF H c) f‖² ≤ √(2 m + 1) ‖f‖²`.
-/

open Equiv Function

noncomputable section

namespace StrongKDesign

namespace PermSpaces

variable {n : ℕ}

/-! ## The matching of the positions -/

/-- The partner of a position. -/
def partner (x : Fin n) : Fin n :=
  if x.1 % 2 = 0 then (if h : x.1 + 1 < n then ⟨x.1 + 1, h⟩ else x) else ⟨x.1 - 1, by omega⟩

theorem partner_even {x : Fin n} (h : x.1 % 2 = 0) (h' : x.1 + 1 < n) : partner x = ⟨x.1 + 1, h'⟩ := by
  simp [partner, h, h']

theorem partner_last {x : Fin n} (h : x.1 % 2 = 0) (h' : ¬ x.1 + 1 < n) : partner x = x := by
  simp [partner, h, h']

theorem partner_odd {x : Fin n} (h : x.1 % 2 = 1) : partner x = ⟨x.1 - 1, by omega⟩ := by
  simp [partner, h]

theorem partner_partner (x : Fin n) : partner (partner x) = x := by
  rcases Nat.mod_two_eq_zero_or_one x.1 with h | h
  · by_cases h' : x.1 + 1 < n
    · rw [partner_even h h', partner_odd (by show (x.1 + 1) % 2 = 1; omega)]
      exact Fin.ext (by show x.1 + 1 - 1 = x.1; omega)
    · rw [partner_last h h', partner_last h h']
  · rw [partner_odd h, partner_even (by show (x.1 - 1) % 2 = 0; omega) (by show x.1 - 1 + 1 < n; omega)]
    exact Fin.ext (by show x.1 - 1 + 1 = x.1; omega)

/-- The permutation that exchanges the partners. -/
def posInv (n : ℕ) : Perm (Fin n) := Function.Involutive.toPerm partner partner_partner

theorem posInv_apply (x : Fin n) : posInv n x = partner x := rfl

theorem posInv_posInv (x : Fin n) : posInv n (posInv n x) = x := partner_partner x

/-- The permutations that preserve the matching of the positions. -/
def posStab (n : ℕ) : Subgroup (Perm (Fin n)) := Subgroup.centralizer {posInv n}

theorem mem_posStab {h : Perm (Fin n)} : h ∈ posStab n ↔ ∀ x, h (posInv n x) = posInv n (h x) := by
  rw [posStab, Subgroup.mem_centralizer_iff]
  constructor
  · intro H x
    have h1 := congrArg (fun g : Perm (Fin n) => g x) (H _ rfl)
    exact h1.symm
  · intro H g hg
    rw [Set.mem_singleton_iff.1 hg]
    exact Equiv.ext fun x => (H x).symm

/-- The transposition of two partners preserves the matching. -/
theorem swap_mem_posStab (x : Fin n) : swap x (posInv n x) ∈ posStab n := by
  rw [mem_posStab]
  intro y
  have h : posInv n * swap x (posInv n x) = swap x (posInv n x) * posInv n := by
    rw [Equiv.mul_swap_eq_swap_mul, posInv_posInv, swap_comm]
  exact (congrArg (fun g : Perm (Fin n) => g y) h).symm

/-! ## The order of the stabilizer -/

theorem card_support_posInv (n : ℕ) : (posInv n).support.card = 2 * (n / 2) := by
  have h : (posInv n).support = Finset.univ.map (Fin.castLEEmb (show 2 * (n / 2) ≤ n by omega)) := by
    ext x
    rw [Perm.mem_support, posInv_apply, Finset.mem_map]
    constructor
    · intro hx
      refine ⟨⟨x.1, ?_⟩, Finset.mem_univ _, Fin.ext rfl⟩
      by_contra hlt
      exact hx (partner_last (by omega) (by omega))
    · rintro ⟨y, _, rfl⟩ hy
      have hy2 := y.2
      have hv : (Fin.castLEEmb (show 2 * (n / 2) ≤ n by omega) y).1 = y.1 := rfl
      have hy' := congrArg Fin.val hy
      rcases Nat.mod_two_eq_zero_or_one y.1 with h | h
      · rw [partner_even (by rw [hv]; exact h) (by rw [hv]; omega)] at hy'
        simp only [hv] at hy'
        omega
      · rw [partner_odd (by rw [hv]; exact h)] at hy'
        simp only [hv] at hy'
        omega
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem cycleType_posInv (n : ℕ) : (posInv n).cycleType = Multiset.replicate (n / 2) 2 := by
  have h2 : posInv n ^ 2 = 1 := by
    rw [sq]
    exact Equiv.ext fun x => posInv_posInv x
  have hall : ∀ r ∈ (posInv n).cycleType, r = 2 := fun r hr =>
    le_antisymm (Nat.le_of_dvd two_pos ((Perm.dvd_of_mem_cycleType hr).trans (orderOf_dvd_of_pow_eq_one h2)))
      (Perm.two_le_of_mem_cycleType hr)
  have h := Multiset.eq_replicate_card.2 hall
  have hs := Perm.sum_cycleType (posInv n)
  rw [card_support_posInv, h, Multiset.sum_replicate, smul_eq_mul] at hs
  rw [h]
  congr 1
  omega

/-- The order of the stabilizer is `2^m m!`, `m = n / 2`. -/
theorem card_posStab (n : ℕ) : Nat.card (posStab n) = 2 ^ (n / 2) * (n / 2).factorial := by
  rw [posStab, Perm.nat_card_centralizer, cycleType_posInv, Multiset.sum_replicate, Multiset.prod_replicate,
    Fintype.card_fin, smul_eq_mul]
  have h1 : (n - n / 2 * 2).factorial = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show n - n / 2 * 2 = 0 by omega, Nat.factorial_zero]
    · rw [show n - n / 2 * 2 = 1 by omega, Nat.factorial_one]
  rw [h1, one_mul]
  congr 1
  rcases Nat.eq_zero_or_pos (n / 2) with h | h
  · simp [h]
  · rw [Multiset.toFinset_replicate, ite_eq_right h.ne', Finset.prod_singleton, Multiset.count_replicate_self]

/-! ## The intersection with the conjugate stabilizer -/

section Shift

variable {c : Perm (Fin n)} (hc : ∀ (x : Fin n) (h : x.1 + 1 < n), c x = ⟨x.1 + 1, h⟩)
include hc

/-- `c` maps the last position to the first one. -/
theorem shift_last {x y : Fin n} (hx : ¬ x.1 + 1 < n) (hy : y.1 = 0) : c x = y := by
  obtain ⟨z, hz⟩ := c.surjective y
  by_cases h : z.1 + 1 < n
  · have h1 := congrArg Fin.val ((hc z h).symm.trans hz)
    simp only [hy] at h1
    omega
  · rw [show x = z from Fin.ext (by omega), hz]

omit hc in
theorem cosetInter_apply_shift {k : Perm (Fin n)} (hk : k ∈ cosetInter (posStab n) c) (y : Fin n) :
    k (c (posInv n y)) = c (posInv n (c⁻¹ (k (c y)))) := by
  have h := mem_posStab.1 ((mem_cosetInter _ _).1 hk).2 y
  simp only [Perm.mul_apply] at h
  rw [← h]
  exact (c.apply_symm_apply _).symm

/-- An element of `H ∩ c H c⁻¹` is determined by its value at the first position. -/
theorem cosetInter_ext {k k' : Perm (Fin n)} (hk : k ∈ cosetInter (posStab n) c)
    (hk' : k' ∈ cosetInter (posStab n) c) (h0 : ∀ x : Fin n, x.1 = 0 → k x = k' x) : k = k' := by
  have key : ∀ (i : ℕ) (hi : i < n), k ⟨i, hi⟩ = k' ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => exact fun hi => h0 _ rfl
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have e : (⟨i + 1, hi⟩ : Fin n) = posInv n ⟨i, by omega⟩ := (partner_even (x := ⟨i, by omega⟩) h hi).symm
        rw [e, mem_posStab.1 ((mem_cosetInter _ _).1 hk).1, mem_posStab.1 ((mem_cosetInter _ _).1 hk').1, ih']
      · -- `i + 1 = c (partner (i - 1))` and `i = c (i - 1)`
        have e1 : c ⟨i - 1, by omega⟩ = (⟨i, by omega⟩ : Fin n) :=
          (hc ⟨i - 1, by omega⟩ (by show i - 1 + 1 < n; omega)).trans (Fin.ext (by show i - 1 + 1 = i; omega))
        have e2 : posInv n ⟨i - 1, by omega⟩ = (⟨i, by omega⟩ : Fin n) :=
          (partner_even (x := ⟨i - 1, by omega⟩) (by show (i - 1) % 2 = 0; omega)
            (by show i - 1 + 1 < n; omega)).trans (Fin.ext (by show i - 1 + 1 = i; omega))
        have e3 : (⟨i + 1, hi⟩ : Fin n) = c (posInv n ⟨i - 1, by omega⟩) := by rw [e2, hc ⟨i, by omega⟩ hi]
        rw [e3, cosetInter_apply_shift hk, cosetInter_apply_shift hk', e1, ih']
  exact Equiv.ext fun x => key x.1 x.2

theorem card_cosetInter_le (hn : 0 < n) : (cosetInter (posStab n) c).card ≤ n := by
  classical
  have h := Finset.card_le_card_of_injOn (s := cosetInter (posStab n) c) (t := (Finset.univ : Finset (Fin n)))
    (fun k => k ⟨0, hn⟩) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun k hk k' hk' he =>
      cosetInter_ext hc (Finset.mem_coe.1 hk) (Finset.mem_coe.1 hk') fun x hx => by
        rw [show x = ⟨0, hn⟩ from Fin.ext hx]
        exact he
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem card_cosetInter_le_one (hn : n % 2 = 1) : (cosetInter (posStab n) c).card ≤ 1 := by
  -- the first position is fixed, because its image under `c⁻¹` is the only unmatched position
  have hfix : ∀ k ∈ cosetInter (posStab n) c, ∀ x : Fin n, x.1 = 0 → k x = x := by
    intro k hk x hx
    have hl : partner (⟨n - 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      partner_last (by show (n - 1) % 2 = 0; omega) (by show ¬ n - 1 + 1 < n; omega)
    have hcl : c ⟨n - 1, by omega⟩ = x := shift_last hc (by show ¬ n - 1 + 1 < n; omega) hx
    have h := cosetInter_apply_shift hk ⟨n - 1, by omega⟩
    rw [posInv_apply, hl, hcl] at h
    -- `z = c⁻¹ (k x)` is its own partner
    obtain ⟨z, hz⟩ := c.surjective (k x)
    rw [← hz, show c⁻¹ (c z) = z from c.symm_apply_apply z, posInv_apply] at h
    have hzz : partner z = z := (c.injective h).symm
    have hzl : ¬ z.1 + 1 < n := by
      intro hlt
      have h' := congrArg Fin.val hzz
      rcases Nat.mod_two_eq_zero_or_one z.1 with e | e
      · rw [partner_even e hlt] at h'
        simp only at h'
        omega
      · rw [partner_odd e] at h'
        simp only at h'
        omega
    rw [← hz]
    exact shift_last hc hzl hx
  exact Finset.card_le_one.2 fun k hk k' hk' => cosetInter_ext hc hk hk' fun x hx =>
    (hfix k hk x hx).trans (hfix k' hk' x hx).symm

end Shift

/-! ## Arithmetic -/

/-- `C(2m, m)² (2m + 1) ≤ 16^m`. -/
theorem centralBinom_sq_mul_le (m : ℕ) : (m.centralBinom : ℝ) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ((m : ℝ) + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : (((m + 1).centralBinom : ℝ)) ^ 2 * (2 * ((m : ℝ) + 1) + 1) * ((m : ℝ) + 1) ^ 2 =
        4 * ((2 * m + 1) * (2 * m + 3)) * ((m.centralBinom : ℝ) ^ 2 * (2 * m + 1)) := by
      calc _ = (((m : ℝ) + 1) * (m + 1).centralBinom) ^ 2 * (2 * m + 3) := by ring
        _ = _ := by rw [h]; ring
    have h2 : 4 * (((2 : ℝ) * m + 1) * (2 * m + 3)) ≤ 16 * ((m : ℝ) + 1) ^ 2 := by linarith only
    refine le_of_mul_le_mul_right ?_ (pow_pos hm 2)
    push_cast
    rw [h1]
    calc _ ≤ 16 * ((m : ℝ) + 1) ^ 2 * 16 ^ m := mul_le_mul h2 ih (by positivity) (by positivity)
      _ = _ := by ring

/-- `(2m + 1) C(2m, m) ≤ √(2m + 1) 4^m`. -/
theorem mul_centralBinom_le (m : ℕ) : (2 * m + 1) * (m.centralBinom : ℝ) ≤ Real.sqrt (2 * m + 1) * 4 ^ m := by
  have hs : (0 : ℝ) ≤ 2 * m + 1 := by positivity
  have h1 : (m.centralBinom : ℝ) * Real.sqrt (2 * m + 1) ≤ 4 ^ m := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hs, ← pow_mul, mul_comm m 2, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact centralBinom_sq_mul_le m
  calc (2 * m + 1) * (m.centralBinom : ℝ)
      = Real.sqrt (2 * m + 1) * ((m.centralBinom : ℝ) * Real.sqrt (2 * m + 1)) := by
        nth_rewrite 1 [← Real.mul_self_sqrt hs]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)

theorem factorial_two_mul (m : ℕ) : ((2 * m).factorial : ℝ) = m.centralBinom * (m.factorial : ℝ) ^ 2 := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  rw [← h]
  push_cast
  ring

/-- `n! |H ∩ c H c⁻¹| ≤ √(2m + 1) |H|²`, `m = n / 2`. -/
theorem factorial_mul_card_cosetInter_le {c : Perm (Fin n)}
    (hc : ∀ (x : Fin n) (h : x.1 + 1 < n), c x = ⟨x.1 + 1, h⟩) (hn : 0 < n) :
    (n.factorial : ℝ) * (cosetInter (posStab n) c).card ≤
      Real.sqrt (2 * (n / 2 : ℕ) + 1) * (Nat.card (posStab n) : ℝ) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
  rw [card_posStab, ← hm]
  have hmain : (n.factorial : ℝ) * (cosetInter (posStab n) c).card ≤
      (2 * m + 1) * (m.centralBinom : ℝ) * (m.factorial : ℝ) ^ 2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h1 : ((cosetInter (posStab n) c).card : ℝ) ≤ 2 * m + 1 := by
        have h2 := card_cosetInter_le hc hn
        have h3 : (cosetInter (posStab n) c).card ≤ 2 * m + 1 := by omega
        exact_mod_cast h3
      have h4 : (n.factorial : ℝ) = m.centralBinom * (m.factorial : ℝ) ^ 2 := by
        rw [← factorial_two_mul, show 2 * m = n by omega]
      rw [h4]
      calc _ ≤ m.centralBinom * (m.factorial : ℝ) ^ 2 * (2 * m + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    · have h1 : ((cosetInter (posStab n) c).card : ℝ) ≤ 1 := by exact_mod_cast card_cosetInter_le_one hc h
      have h4 : (n.factorial : ℝ) = (2 * m + 1) * (m.centralBinom * (m.factorial : ℝ) ^ 2) := by
        rw [← factorial_two_mul, show n = 2 * m + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      rw [h4]
      calc _ ≤ (2 * m + 1) * (m.centralBinom * (m.factorial : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
  refine hmain.trans ((mul_le_mul_of_nonneg_right (mul_centralBinom_le m) (by positivity)).trans (le_of_eq ?_))
  push_cast
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring

/-! ## The norm of the average over a double coset -/

/-- The eigenspace of `(conv φ)† (conv φ)` for `μ`. -/
def convEig {G : Type*} [Group G] [Fintype G] (φ : G → ℝ) (μ : ℝ) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ σ, convAdj φ (conv φ f) σ = μ * f σ}
  zero_mem' σ := by simp [convAdj, conv]
  add_mem' {f g} hf hg σ := by
    have h : convAdj φ (conv φ (f + g)) σ = convAdj φ (conv φ f) σ + convAdj φ (conv φ g) σ := by
      simp only [convAdj, conv, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h, hf σ, hg σ, Pi.add_apply, mul_add]
  smul_mem' a f hf σ := by
    have h : convAdj φ (conv φ (a • f)) σ = a * convAdj φ (conv φ f) σ := by
      simp only [convAdj, conv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => by ring
    rw [h, hf σ, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Contraction of the average over `σ ↦ σ h c h'`.** For `n ≥ 6` sites and `m = n / 2`,
`m ‖conv (cosetF H c) f‖² ≤ √(2m + 1) ‖f‖²` for every function `f` on the permutations. -/
theorem sum_norm_conv_cosetF_le (hn : 6 ≤ n) {c : Perm (Fin n)}
    (hc : ∀ (x : Fin n) (h : x.1 + 1 < n), c x = ⟨x.1 + 1, h⟩) (f : Perm (Fin n) → ℂ) :
    ((n / 2 : ℕ) : ℝ) * ∑ σ, ‖conv (cosetF (posStab n) c) f σ‖ ^ 2 ≤
      Real.sqrt (2 * (n / 2 : ℕ) + 1) * ∑ σ, ‖f σ‖ ^ 2 := by
  set φ := cosetF (posStab n) c with hφ
  let x₀ : Fin n := ⟨0, by omega⟩
  have hx₀ : posInv n x₀ = ⟨1, by omega⟩ := partner_even (x := x₀) rfl (by show 0 + 1 < n; omega)
  have hne₀ : x₀ ≠ posInv n x₀ := by
    rw [hx₀]
    exact fun h => absurd (congrArg Fin.val h) (by simp [x₀])
  let a : Fin (n / 2) → Fin n := fun i => ⟨2 * i.1, by omega⟩
  let b : Fin (n / 2) → Fin n := fun i => ⟨2 * i.1 + 1, by omega⟩
  have hab : Injective (Sum.elim a b) := by
    rintro (i | i) (k | k) h
    · have h' : 2 * i.1 = 2 * k.1 := congrArg Fin.val h
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have h' : 2 * i.1 = 2 * k.1 + 1 := congrArg Fin.val h
      omega
    · have h' : 2 * i.1 + 1 = 2 * k.1 := congrArg Fin.val h
      omega
    · have h' : 2 * i.1 + 1 = 2 * k.1 + 1 := congrArg Fin.val h
      exact congrArg Sum.inr (Fin.ext (by omega))
  have h := mul_sum_norm_conv_le φ (m := n / 2) (by omega) (fun μ hμ u hu hue => by
    have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
    obtain ⟨w, hw, horth⟩ := exists_orthogonal_family (W := convEig φ μ) (by rw [Fintype.card_fin]; exact hn)
      (fun g u hu σ => (convAdj_conv_translate φ u g σ).trans (hu (g * σ))) hne₀
      (fun u hu σ => mul_left_cancel₀ hμ' (by
        have hu' : ∀ σ, convAdj φ (conv φ u) σ = μ * u σ := hu
        rw [← hu', ← hu', convAdj_mul_right (φ := φ) fun g => cosetF_mul_right _ c (swap_mem_posStab x₀) g]))
      (fun u hu => mul_left_cancel₀ hμ' (by
        rw [Finset.mul_sum, mul_zero, Finset.sum_congr rfl fun σ _ => (hu σ).symm]
        exact sum_convAdj (sum_cosetF _ c) _))
      (show u ∈ convEig φ μ from hue) hu hab (by omega)
    exact ⟨w, hw, horth⟩) f
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun σ _ => sq_nonneg _))
  have hH := pow_pos (card_pos' (posStab n)) 2
  rw [Fintype.card_perm, Fintype.card_fin]
  calc (n.factorial : ℝ) * ∑ g, φ g ^ 2
      ≤ n.factorial * ((cosetInter (posStab n) c).card / (Nat.card (posStab n) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_cosetF_sq_le _ c) (by positivity)
    _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ hH]
        exact factorial_mul_card_cosetInter_le hc (by omega)

end PermSpaces

end StrongKDesign
