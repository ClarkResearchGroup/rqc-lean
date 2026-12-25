import Designs.Weak.Relative.HigherMoments.Merging.CellAverage

/-!
# Relative-error `k`-designs: one gate at a large block

A matrix `X` on `t` copies of the register that is invariant under the twirl of a region `R`, and that vanishes when all
copies of `R` are depolarised, loses most of its Hilbert-Schmidt norm when a smaller part of `R` is depolarised. The
consequence is an upper bound for the norm that survives one gate between a block and a site in the maximally mixed
state.

## Main results

* `hsN_cdep_univ_le`: depolarising all copies of a nonempty `R₀ ⊆ R` multiplies the squared norm by at most
  `(q ^ (2 (|R| − |R₀|)) − 1) / (q ^ (2 |R|) − 1)`;
* `hsN_regionCE_pair_le`: a gate on `{i, l}`, where `i` lies in the block `A` and the site `l ∉ A` is maximally mixed,
  multiplies the squared norm by at most `2 / 5`.

## Proof idea

The first bound is an induction over the set of copies that are depolarised. The conditional expectation
`T = cdep ({m} ×ˢ R)` of the new copy `m` splits `X` into `T X` and `X - T X`, and the images of the two parts stay
orthogonal. The single-copy bound `hsN_cdep_copy_le` applies to `X - T X`, the induction hypothesis to `T X`.

For the second bound, `X₀ = cdep (univ ×ˢ {i}) X` is fixed by the gate and carries at most `1 / 4` of the squared norm.
The gate maps `X - X₀` to a matrix `w` that is orthogonal to `X₀`, and the first bound for the region `{i, l}` with
Cauchy–Schwarz gives `‖w‖² ≤ ‖X - X₀‖² / 5`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The factor `(q ^ (2 (r − r₀)) − 1) / (q ^ (2 r) − 1)` is nonnegative. -/
theorem oneGate_factor_nonneg (hq : 2 ≤ q) (r r₀ : ℕ) :
    0 ≤ ((q : ℝ) ^ (2 * (r - r₀)) - 1) / ((q : ℝ) ^ (2 * r) - 1) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  exact div_nonneg (sub_nonneg.2 (one_le_pow₀ hq1)) (sub_nonneg.2 (one_le_pow₀ hq1))

/-- For one site in a region of `r ≥ 1` sites the factor is at most `1 / 4`. -/
theorem oneGate_factor_le_quarter (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    ((q : ℝ) ^ (2 * (r - 1)) - 1) / ((q : ℝ) ^ (2 * r) - 1) ≤ 1 / 4 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ (2 * (r - 1)) := one_le_pow₀ (by linarith)
  have h2 : (q : ℝ) ^ (2 * r) = (q : ℝ) ^ (2 * (r - 1)) * (q : ℝ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2]
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith only [h1] : (0 : ℝ) ≤ (q : ℝ) ^ (2 * (r - 1)))
  rw [h2, div_le_iff₀ (by linarith only [h1, h5])]
  linarith only [h1, h5]

/-- For one site in a region of two sites the factor is at most `1 / 5`. -/
theorem oneGate_factor_le_fifth (hq : 2 ≤ q) :
    ((q : ℝ) ^ (2 * (2 - 1)) - 1) / ((q : ℝ) ^ (2 * 2) - 1) ≤ 1 / 5 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2]
  have h2 : (q : ℝ) ^ (2 * 2) = (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
  rw [h2, show 2 * (2 - 1) = 2 from rfl, div_le_iff₀ (by nlinarith only [h4])]
  nlinarith only [h4]

omit [Fintype α] [DecidableEq α] in
/-- Two conditional expectations that depolarise cells commute. -/
theorem oneGate_cdep_comm (hq : 1 ≤ q) (Q Q' : Finset (Fin t × Fin n))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    cdep t α Q (cdep t α Q' X) = cdep t α Q' (cdep t α Q X) := by
  rw [cdep_cdep t α hq, cdep_cdep t α hq, Finset.union_comm]

/-- The bound of `hsN_cdep_univ_le` for an arbitrary set `s` of copies. -/
theorem oneGate_hsN_cdep_le (hq : 2 ≤ q) {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (h₀ : R₀.Nonempty)
    (s : Finset (Fin t)) : ∀ {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}, regionCE t 0 α R X = X →
    cdep t α (s ×ˢ R) X = 0 → hsN (cdep t α (s ×ˢ R₀) X) ≤
      ((q : ℝ) ^ (2 * (R.card - R₀.card)) - 1) / ((q : ℝ) ^ (2 * R.card) - 1) * hsN X := by
  have hq1 : 1 ≤ q := by omega
  induction s using Finset.induction_on with
  | empty =>
    intro X _ h0
    rw [Finset.empty_product] at h0 ⊢
    rw [h0]
    exact (by simp [hsN] : hsN (0 : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) = 0).le.trans
      (mul_nonneg (oneGate_factor_nonneg hq _ _) (hsN_nonneg X))
  | insert m s _ ih =>
    intro X hX h0
    have hs : ∀ S : Finset (Fin n), insert m s ×ˢ S = {m} ×ˢ S ∪ s ×ˢ S := fun S => by
      rw [Finset.insert_eq, Finset.union_product]
    have hT := isCondExp_cdep (q := q) t α hq1 ({m} ×ˢ R)
    have hY : regionCE t 0 α R (cdep t α ({m} ×ˢ R) X) = cdep t α ({m} ×ˢ R) X :=
      regionCE_cdep_of_fixed t α {m} hX
    have hY0 : cdep t α (s ×ˢ R) (cdep t α ({m} ×ˢ R) X) = 0 := by
      rw [cdep_cdep t α hq1, Finset.union_comm, ← hs, h0]
    have hX' : regionCE t 0 α R (X - cdep t α ({m} ×ˢ R) X) = X - cdep t α ({m} ×ˢ R) X := by
      rw [map_sub, hX, hY]
    have hX'0 : cdep t α ({m} ×ˢ R) (X - cdep t α ({m} ×ˢ R) X) = 0 := by
      rw [map_sub, hT.idem, sub_self]
    have b1 := ih hY hY0
    have b2 := hsN_cdep_copy_le t α hq h h₀ m hX' hX'0
    have c1 : hsN (cdep t α (insert m s ×ˢ R₀) (cdep t α ({m} ×ˢ R) X)) ≤
        hsN (cdep t α (s ×ˢ R₀) (cdep t α ({m} ×ˢ R) X)) := by
      rw [hs, ← cdep_cdep t α hq1]
      exact hsN_map_le (isCondExp_cdep t α hq1 _) _
    have c2 : hsN (cdep t α (insert m s ×ˢ R₀) (X - cdep t α ({m} ×ˢ R) X)) ≤
        hsN (cdep t α ({m} ×ˢ R₀) (X - cdep t α ({m} ×ˢ R) X)) := by
      rw [hs, Finset.union_comm, ← cdep_cdep t α hq1]
      exact hsN_map_le (isCondExp_cdep t α hq1 _) _
    have p1 := hsN_pythagoras hT X
    have p2 := hsN_pythagoras hT (cdep t α (insert m s ×ˢ R₀) X)
    rw [oneGate_cdep_comm t α hq1, ← map_sub] at p2
    rw [p2, p1, mul_add]
    exact add_le_add (c1.trans b1) (c2.trans b2)

/-- **Depolarising a part of a region on all copies.** If `X` is fixed by the twirl of `R` and vanishes when all copies
of `R` are depolarised, then depolarising all copies of a nonempty `R₀ ⊆ R` multiplies the squared norm by at most
`(q ^ (2 (|R| − |R₀|)) − 1) / (q ^ (2 |R|) − 1)`. -/
theorem hsN_cdep_univ_le (hq : 2 ≤ q) {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (h₀ : R₀.Nonempty)
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : regionCE t 0 α R X = X)
    (h0 : cdep t α (Finset.univ ×ˢ R) X = 0) :
    hsN (cdep t α (Finset.univ ×ˢ R₀) X) ≤
      ((q : ℝ) ^ (2 * (R.card - R₀.card)) - 1) / ((q : ℝ) ^ (2 * R.card) - 1) * hsN X :=
  oneGate_hsN_cdep_le t α hq h h₀ Finset.univ hX h0

/-- Let `G`, `L` be conditional expectations and `L Z = Z`. If `L` keeps at most the fraction `c` of the squared norm of
`G Z`, then `G` keeps at most the fraction `c` of the squared norm of `Z`. -/
theorem oneGate_hsN_le_of_fixed {ι : Type*} [Fintype ι] [DecidableEq ι] {G L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hG : Rqc.IsCondExp G) (hL : Rqc.IsCondExp L) {c : ℝ} (hc : 0 ≤ c) {Z : Matrix ι ι ℂ} (hZ : L Z = Z)
    (h : hsN (L (G Z)) ≤ c * hsN (G Z)) : hsN (G Z) ≤ c * hsN Z := by
  have e : hsN (G Z) = ((L (G Z))ᴴ * Z).trace.re := by
    rw [hsN, ← re_trace_map_conjTranspose_mul hG, ← hL.map_conjTranspose, hL.trace_mul, hZ]
  have cs := (le_abs_self _).trans (abs_re_trace_le (L (G Z)) Z)
  rw [← e] at cs
  have hw := hsN_nonneg (G Z)
  have sq := pow_le_pow_left₀ hw cs 2
  rw [mul_pow, hsNorm_sq, hsNorm_sq] at sq
  have sq' := sq.trans (mul_le_mul_of_nonneg_right h (hsN_nonneg Z))
  rcases hw.eq_or_lt with hw | hw
  · rw [← hw]
    exact mul_nonneg hc (hsN_nonneg Z)
  · refine le_of_mul_le_mul_left ?_ hw
    linarith only [sq']

/-- If `Z` is maximally mixed on the site `l` and vanishes when all copies of `{i, l}` are depolarised, then the gate on
`{i, l}` keeps at most `1 / 5` of the squared norm of `Z`. -/
theorem oneGate_hsN_regionCE_le_fifth (hq : 2 ≤ q) {i l : Fin n} (hil : i ≠ l)
    {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hl : cdep t α (Finset.univ ×ˢ {l}) Z = Z)
    (h0 : cdep t α (Finset.univ ×ˢ {i, l}) Z = 0) : hsN (regionCE t 0 α {i, l} Z) ≤ 1 / 5 * hsN Z := by
  have hq1 : 1 ≤ q := by omega
  have hG := isCondExp_regionCE (q := q) t 0 α {i, l}
  have hL := isCondExp_cdep (q := q) t α hq1 (Finset.univ ×ˢ {l})
  have hw0 : cdep t α (Finset.univ ×ˢ {i, l}) (regionCE t 0 α {i, l} Z) = 0 := by
    rw [cdep_univ_regionCE_of_subset t α hq1 (Finset.Subset.refl _), h0]
  have b := hsN_cdep_univ_le t α hq (R := {i, l}) (R₀ := {l}) (by simp) (Finset.singleton_nonempty l) (hG.idem Z) hw0
  rw [Finset.card_pair hil, Finset.card_singleton] at b
  have b' := b.trans (mul_le_mul_of_nonneg_right (oneGate_factor_le_fifth hq) (hsN_nonneg _))
  exact oneGate_hsN_le_of_fixed hG hL (by norm_num) hl b'

/-- **One gate between a block and a maximally mixed site.** If `X` is fixed by the twirl of `A`, maximally mixed on the
site `l ∉ A`, and vanishes when all copies of `A` are depolarised, then the gate on `{i, l}` with `i ∈ A` keeps at most
`2 / 5` of the squared norm. -/
theorem hsN_regionCE_pair_le (hq : 2 ≤ q) {A : Finset (Fin n)} {i l : Fin n} (hi : i ∈ A) (hl : l ∉ A)
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : regionCE t 0 α A X = X)
    (hXl : cdep t α (Finset.univ ×ˢ {l}) X = X) (h0 : cdep t α (Finset.univ ×ˢ A) X = 0) :
    hsN (regionCE t 0 α {i, l} X) ≤ 2 / 5 * hsN X := by
  have hq1 : 1 ≤ q := by omega
  have hil : i ≠ l := fun h => hl (h ▸ hi)
  have hD := isCondExp_cdep (q := q) t α hq1 (Finset.univ ×ˢ {i, l})
  have e0 : cdep t α (Finset.univ ×ˢ {i, l}) X = cdep t α (Finset.univ ×ˢ {i}) X := by
    conv_rhs => rw [← hXl]
    rw [cdep_cdep t α hq1, ← Finset.product_union, ← Finset.insert_eq]
  have b0 := hsN_cdep_univ_le t α hq (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i) hX h0
  rw [Finset.card_singleton, ← e0] at b0
  have b0' := b0.trans (mul_le_mul_of_nonneg_right (oneGate_factor_le_quarter hq (Finset.card_pos.2 ⟨i, hi⟩))
    (hsN_nonneg X))
  have b1 := oneGate_hsN_regionCE_le_fifth t α hq hil (Z := X - cdep t α (Finset.univ ×ˢ {i, l}) X)
    (by rw [map_sub, oneGate_cdep_comm t α hq1, hXl]) (by rw [map_sub, hD.idem, sub_self])
  rw [map_sub, regionCE_cdep_univ] at b1
  have p1 := hsN_pythagoras hD X
  have p2 := hsN_pythagoras hD (regionCE t 0 α {i, l} X)
  rw [cdep_univ_regionCE_of_subset t α hq1 (Finset.Subset.refl _)] at p2
  linarith only [b0', b1, p1, p2]

end StrongKDesign

end
