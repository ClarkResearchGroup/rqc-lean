import RqcLean.Matrix.Projections.EvenOddChain
import RqcLean.Matrix.Projections.TwoLayers

/-!
# Three projections, two of which commute

Let `p`, `e`, `f` be symmetric projections on a finite-dimensional complex inner product space, with `p f = f p`. Let `G`
be the projection onto `ran p ∩ ran e`, `Y` the one onto `ran e ∩ ran f` and `F` the one onto the intersection of all
three ranges. Bounds on `‖p e − G‖` and `‖f e − Y‖` give bounds on `‖G Y − F‖` and `‖G f − F‖`.

`ProdSqLe P Q F c` is the bound `‖P Q − F‖² ≤ c` on the operator norm.

## Main results

* **`ProdSqLe.middle`**: `‖p e − G‖² ≤ A` and `‖f e − Y‖² ≤ B` with `A, B < 1` give `‖G Y − F‖² ≤ A B / ((1 − A) (1 − B))`;
* **`ProdSqLe.outer`**: under the same hypotheses `‖G f − F‖² ≤ B / (1 − A)`;
* `ProdSqLe.middle_of_large`: `‖p Y − F‖² ≤ a` and `‖f G − F‖² ≤ b` give `‖G Y − F‖² ≤ a b`;
* `ProdSqLe.symm`: `‖P Q − F‖ = ‖Q P − F‖`;
* `ProdSqLe.exists_lt_one`: `‖P Q − F‖ < 1` if `F` projects onto `ran P ∩ ran Q`.

## Proof

Let `θ = ‖G Y − F‖²`. For `y` in the range of `Y` with `F y = 0` let `g = G y`. Then `⟨y, g⟩ = ⟨p y, f g⟩`, because `p` and `f`
commute. The bound for `p e` gives `‖p y‖² ≤ A ‖y‖² + (1 − A) ‖g‖²`, and the one for `f e` gives
`‖f g‖² ≤ B ‖g‖² + (1 − B) ‖Y g‖²`. Hence `θ ≤ (A + (1 − A) θ) (B + (1 − B) θ)`, that is
`(1 − θ) (A B − (1 − A) (1 − B) θ) ≥ 0`. In finite dimension `θ < 1`, so the second factor is nonnegative.
-/

noncomputable section

namespace Rqc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `‖P Q − F‖² ≤ c` in operator norm. -/
def ProdSqLe (P Q F : V →ₗ[ℂ] V) (c : ℝ) : Prop := ∀ x, ‖P (Q x) - F x‖ ^ 2 ≤ c * ‖x‖ ^ 2

namespace ProdSqLe

variable {P Q F p e f G Y : V →ₗ[ℂ] V} {A B a b c : ℝ}

theorem mono (h : ProdSqLe P Q F a) (hab : a ≤ b) : ProdSqLe P Q F b := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hab (sq_nonneg _))

/-- `‖P Q − F‖ = ‖Q P − F‖` for symmetric projections. -/
theorem symm (h : ProdSqLe P Q F c) (hc : 0 ≤ c) (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    (hF : F.IsSymmetricProjection) : ProdSqLe Q P F c := by
  have hs : ∀ x : V, (Real.sqrt c * ‖x‖) ^ 2 = c * ‖x‖ ^ 2 := fun x => by rw [mul_pow, Real.sq_sqrt hc]
  intro x
  rw [← hs]
  refine pow_le_pow_left₀ (norm_nonneg _) (symProj_norm_swap_sub_le hQ hP hF (fun y => ?_) x) 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hs]
  exact h y

/-- `‖P y‖² ≤ A ‖y‖² + (1 − A) ‖G y‖²` for `y` in the range of `Q`, if `‖P Q − G‖² ≤ A`. -/
theorem norm_sq_le (h : ProdSqLe P Q G A) (hP : P.IsSymmetricProjection) (hG : G.IsSymmetricProjection)
    (hPG : ∀ x, P (G x) = G x) (hQG : ∀ x, Q (G x) = G x) {y : V} (hy : Q y = y) :
    ‖P y‖ ^ 2 ≤ A * ‖y‖ ^ 2 + (1 - A) * ‖G y‖ ^ 2 := by
  have h1 := h (y - G y)
  have h2 := symProj_norm_sq_sub hG (P y)
  rw [symProj_comp_eq_of_fixed hP hG fun x hx => by rw [← hx, hPG]] at h2
  rw [map_sub, hy, hQG, map_sub, hPG, map_sub, symProj_idem hG, sub_self, sub_zero, h2, symProj_norm_sq_sub hG] at h1
  linarith only [h1]

/-- In finite dimension `‖P Q − F‖ < 1`, if every vector fixed by `P` and by `Q` is fixed by `F`. -/
theorem exists_lt_one [FiniteDimensional ℂ V] (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    (hF : F.IsSymmetricProjection) (hPF : ∀ x, P (F x) = F x) (hQF : ∀ x, Q (F x) = F x)
    (hfix : ∀ x, P x = x → Q x = x → F x = x) : ∃ c < 1, ProdSqLe P Q F c := by
  let T : V →ₗ[ℂ] V := P ∘ₗ Q - F
  have hT : ∀ x, T x = P (Q x) - F x := fun _ => rfl
  have hcont : Continuous fun x => ‖T x‖ ^ 2 := (T.continuous_of_finiteDimensional.norm).pow 2
  -- the bound on the unit sphere
  obtain ⟨c, hc1, hc⟩ : ∃ c < 1, ∀ x : V, ‖x‖ = 1 → ‖T x‖ ^ 2 ≤ c := by
    have : ProperSpace V := FiniteDimensional.proper ℂ V
    rcases (Metric.sphere (0 : V) 1).eq_empty_or_nonempty with h0 | hne
    · refine ⟨0, one_pos, fun x hx => ?_⟩
      have : x ∈ Metric.sphere (0 : V) 1 := mem_sphere_zero_iff_norm.2 hx
      rw [h0] at this
      exact absurd this (Set.notMem_empty x)
    · obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn hne hcont.continuousOn
      refine ⟨‖T x‖ ^ 2, ?_, fun y hy => hmax (mem_sphere_zero_iff_norm.2 hy)⟩
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
      obtain ⟨z, hz⟩ : ∃ z, z = x - F x := ⟨_, rfl⟩
      have hFz : F z = 0 := by rw [hz, map_sub, symProj_idem hF, sub_self]
      have hTz : T x = P (Q z) := by rw [hT, hz, map_sub, hQF, map_sub, hPF]
      have h1 := symProj_norm_sq_sub hF x
      have h2 := symProj_norm_sq_sub hQ z
      have h3 := symProj_norm_sq_sub hP (Q z)
      rw [← hz, hx1] at h1
      rw [hTz]
      by_contra hge
      push Not at hge
      -- all three inequalities are equalities
      have k1 : ‖Q z - P (Q z)‖ ^ 2 = 0 := le_antisymm
        (by linarith only [h1, h2, h3, hge, sq_nonneg ‖F x‖, sq_nonneg ‖z - Q z‖]) (sq_nonneg _)
      have k2 : ‖z - Q z‖ ^ 2 = 0 := le_antisymm
        (by linarith only [h1, h2, h3, hge, sq_nonneg ‖F x‖, sq_nonneg ‖Q z - P (Q z)‖]) (sq_nonneg _)
      have k1' : Q z = P (Q z) := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 k1))
      have k2' : z = Q z := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 k2))
      have hz0 : z = 0 := by rw [← hfix z (by rw [← k2'] at k1'; exact k1'.symm) k2'.symm, hFz]
      rw [hz0, map_zero, map_zero, norm_zero] at hge
      norm_num at hge
  refine ⟨c, hc1, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := hc ((‖x‖⁻¹ : ℂ) • x) (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le, inv_mul_cancel₀ hx0.ne'])
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h
  rw [← hT, mul_comm c]
  exact h

/-- One step: a bound `c` on `‖G Y − F‖²` improves to `(A + (1 − A) c) (B + (1 − B) c)`. -/
theorem step (hp : p.IsSymmetricProjection) (hf : f.IsSymmetricProjection) (hG : G.IsSymmetricProjection)
    (hY : Y.IsSymmetricProjection) (hF : F.IsSymmetricProjection) (hpf : ∀ x, p (f x) = f (p x))
    (hpG : ∀ x, p (G x) = G x) (heG : ∀ x, e (G x) = G x) (heY : ∀ x, e (Y x) = Y x) (hfY : ∀ x, f (Y x) = Y x)
    (hGF : ∀ x, G (F x) = F x) (hYF : ∀ x, Y (F x) = F x) (hA : ProdSqLe p e G A) (hB : ProdSqLe f e Y B)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hc0 : 0 ≤ c) (hc : ProdSqLe G Y F c) :
    ProdSqLe G Y F ((A + (1 - A) * c) * (B + (1 - B) * c)) := by
  have hc' := hc.symm hc0 hG hY hF
  intro x
  obtain ⟨y, hy⟩ : ∃ y, y = Y x - F x := ⟨_, rfl⟩
  have hYy : Y y = y := by rw [hy, map_sub, symProj_idem hY, hYF]
  have hFy : F y = 0 := by
    rw [hy, map_sub, symProj_idem hF, symProj_comp_eq_of_fixed hY hF fun z hz => by rw [← hz, hYF], sub_self]
  have hey : e y = y := by rw [← hYy, heY]
  have hfy : f y = y := by rw [← hYy, hfY]
  have hGy : G (Y x) - F x = G y := by rw [hy, map_sub, hGF]
  have hyx : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 := symProj_norm_sq_sub hF (Y x)
    have h2 := symProj_norm_sq_sub hY x
    rw [symProj_comp_eq_of_fixed hY hF fun z hz => by rw [← hz, hYF], ← hy] at h1
    linarith only [h1, h2, sq_nonneg ‖F x‖, sq_nonneg ‖x - Y x‖]
  rw [hGy]
  obtain ⟨g, hg⟩ : ∃ g, g = G y := ⟨_, rfl⟩
  have hGg : G g = g := by rw [hg, symProj_idem hG]
  have hFg : F g = 0 := by rw [hg, symProj_comp_eq_of_fixed hG hF fun z hz => by rw [← hz, hGF], hFy]
  have h1 := hA.norm_sq_le hp hG hpG heG hey
  have h2 := hB.norm_sq_le hf hY hfY heY (show e g = g by rw [hg, heG])
  have h3 := hc y
  have h4 := hc' g
  rw [hYy, hFy, sub_zero, ← hg] at h3
  rw [hGg, hFg, sub_zero] at h4
  rw [← hg] at h1 ⊢
  -- `‖g‖² = ⟨p y, f g⟩`
  have h5 : ‖g‖ ^ 2 ≤ ‖p y‖ * ‖f g‖ := by
    have e1 : inner ℂ (p y) (f g) = inner ℂ y g := by
      rw [hp.isSymmetric, hpf, show p g = g by rw [hg, hpG], ← hf.isSymmetric, hfy]
    have e2 : (inner ℂ y g).re = ‖g‖ ^ 2 := by rw [hg]; exact symProj_re_inner hG y
    rw [← e2, ← e1]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  have h6 : ‖p y‖ ^ 2 ≤ (A + (1 - A) * c) * ‖y‖ ^ 2 := by
    linarith only [h1, mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hA1)]
  have h7 : ‖f g‖ ^ 2 ≤ (B + (1 - B) * c) * ‖g‖ ^ 2 := by
    linarith only [h2, mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hB1)]
  have hα : 0 ≤ A + (1 - A) * c := add_nonneg hA0 (mul_nonneg (sub_nonneg.2 hA1) hc0)
  have hβ : 0 ≤ B + (1 - B) * c := add_nonneg hB0 (mul_nonneg (sub_nonneg.2 hB1) hc0)
  rcases (norm_nonneg g).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
  · have h8 : (‖g‖ ^ 2) * ‖g‖ ^ 2 ≤ (A + (1 - A) * c) * ‖y‖ ^ 2 * (B + (1 - B) * c) * ‖g‖ ^ 2 := by
      calc (‖g‖ ^ 2) * ‖g‖ ^ 2 = (‖g‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖p y‖ * ‖f g‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h5 2
        _ = ‖p y‖ ^ 2 * ‖f g‖ ^ 2 := by ring
        _ ≤ (A + (1 - A) * c) * ‖y‖ ^ 2 * ((B + (1 - B) * c) * ‖g‖ ^ 2) :=
          mul_le_mul h6 h7 (sq_nonneg _) (mul_nonneg hα (sq_nonneg _))
        _ = _ := by ring
    have h9 := le_of_mul_le_mul_right h8 (by positivity)
    calc ‖g‖ ^ 2 ≤ (A + (1 - A) * c) * ‖y‖ ^ 2 * (B + (1 - B) * c) := h9
      _ = (A + (1 - A) * c) * (B + (1 - B) * c) * ‖y‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hyx (mul_nonneg hα hβ)

/-- **Three projections, the product of the two intersections.** `‖p e − G‖² ≤ A` and `‖f e − Y‖² ≤ B` with `A, B < 1`
give `‖G Y − F‖² ≤ A B / ((1 − A) (1 − B))`. -/
theorem middle [FiniteDimensional ℂ V] (hp : p.IsSymmetricProjection) (hf : f.IsSymmetricProjection)
    (hG : G.IsSymmetricProjection) (hY : Y.IsSymmetricProjection) (hF : F.IsSymmetricProjection)
    (hpf : ∀ x, p (f x) = f (p x)) (hpG : ∀ x, p (G x) = G x) (heG : ∀ x, e (G x) = G x)
    (heY : ∀ x, e (Y x) = Y x) (hfY : ∀ x, f (Y x) = Y x) (hGF : ∀ x, G (F x) = F x) (hYF : ∀ x, Y (F x) = F x)
    (hfix : ∀ x, G x = x → Y x = x → F x = x) (hA : ProdSqLe p e G A) (hB : ProdSqLe f e Y B)
    (hA0 : 0 ≤ A) (hA1 : A < 1) (hB0 : 0 ≤ B) (hB1 : B < 1) : ProdSqLe G Y F (A * B / ((1 - A) * (1 - B))) := by
  let T : V →L[ℂ] V := LinearMap.toContinuousLinearMap (G ∘ₗ Y - F)
  have hT : ∀ x, T x = G (Y x) - F x := fun _ => rfl
  have hval : ProdSqLe G Y F (‖T‖ ^ 2) := fun x => by
    rw [← hT, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2
  have hleast : ∀ {c : ℝ}, 0 ≤ c → ProdSqLe G Y F c → ‖T‖ ^ 2 ≤ c := fun {c} hc h => by
    rw [← Real.sq_sqrt hc]
    refine pow_le_pow_left₀ (norm_nonneg _) (T.opNorm_le_bound (Real.sqrt_nonneg c) fun x => ?_) 2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hc]
    exact h x
  have hθ0 : 0 ≤ ‖T‖ ^ 2 := sq_nonneg _
  have hθ1 : ‖T‖ ^ 2 < 1 := by
    obtain ⟨c, hc1, hc⟩ := exists_lt_one hG hY hF hGF hYF hfix
    refine (hleast (le_max_left 0 c) (hc.mono (le_max_right 0 c))).trans_lt (max_lt one_pos hc1)
  have hstep := hleast ?_ (step hp hf hG hY hF hpf hpG heG heY hfY hGF hYF hA hB hA0 hA1.le hB0 hB1.le hθ0 hval)
  · refine hval.mono ?_
    generalize ‖T‖ ^ 2 = θ at hstep hθ0 hθ1
    rw [le_div_iff₀ (mul_pos (sub_pos.2 hA1) (sub_pos.2 hB1))]
    have h : 0 ≤ (1 - θ) * (A * B - θ * ((1 - A) * (1 - B))) := by linarith only [hstep]
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h (sub_pos.2 hθ1))
  · exact mul_nonneg (add_nonneg hA0 (mul_nonneg (sub_pos.2 hA1).le hθ0))
      (add_nonneg hB0 (mul_nonneg (sub_pos.2 hB1).le hθ0))

/-- **Three projections, one of the two intersections and the third projection.** `‖p e − G‖² ≤ A` and `‖f e − Y‖² ≤ B`
with `A, B < 1` give `‖G f − F‖² ≤ B / (1 − A)`. -/
theorem outer [FiniteDimensional ℂ V] (hp : p.IsSymmetricProjection) (hf : f.IsSymmetricProjection)
    (hG : G.IsSymmetricProjection) (hY : Y.IsSymmetricProjection) (hF : F.IsSymmetricProjection)
    (hpf : ∀ x, p (f x) = f (p x)) (hpG : ∀ x, p (G x) = G x) (heG : ∀ x, e (G x) = G x)
    (heY : ∀ x, e (Y x) = Y x) (hfY : ∀ x, f (Y x) = Y x) (hGF : ∀ x, G (F x) = F x) (hYF : ∀ x, Y (F x) = F x)
    (hfix : ∀ x, G x = x → Y x = x → F x = x) (hA : ProdSqLe p e G A) (hB : ProdSqLe f e Y B)
    (hA0 : 0 ≤ A) (hA1 : A < 1) (hB0 : 0 ≤ B) (hB1 : B < 1) : ProdSqLe G f F (B / (1 - A)) := by
  have hA' := sub_pos.2 hA1
  have hB' := sub_pos.2 hB1
  have hfF : ∀ x, f (F x) = F x := fun x => by rw [← hYF, hfY]
  have hm := (middle hp hf hG hY hF hpf hpG heG heY hfY hGF hYF hfix hA hB hA0 hA1 hB0 hB1).symm
    (div_nonneg (mul_nonneg hA0 hB0) (mul_pos hA' hB').le) hG hY hF
  refine symm (fun x => ?_) (div_nonneg hB0 hA'.le) hf hG hF
  obtain ⟨g, hg⟩ : ∃ g, g = G x - F x := ⟨_, rfl⟩
  have hGg : G g = g := by rw [hg, map_sub, symProj_idem hG, hGF]
  have hFg : F g = 0 := by
    rw [hg, map_sub, symProj_idem hF, symProj_comp_eq_of_fixed hG hF fun z hz => by rw [← hz, hGF], sub_self]
  have hfg : f (G x) - F x = f g := by rw [hg, map_sub, hfF]
  have hgx : ‖g‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 := symProj_norm_sq_sub hF (G x)
    have h2 := symProj_norm_sq_sub hG x
    rw [symProj_comp_eq_of_fixed hG hF fun z hz => by rw [← hz, hGF], ← hg] at h1
    linarith only [h1, h2, sq_nonneg ‖F x‖, sq_nonneg ‖x - G x‖]
  have h1 := hB.norm_sq_le hf hY hfY heY (show e g = g by rw [← hGg, heG])
  have h2 := hm g
  rw [hGg, hFg, sub_zero] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hB'.le
  have e : B * ‖g‖ ^ 2 + (1 - B) * (A * B / ((1 - A) * (1 - B)) * ‖g‖ ^ 2) = B / (1 - A) * ‖g‖ ^ 2 := by
    field_simp
    ring
  rw [hfg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgx (div_nonneg hB0 hA'.le))
  linarith only [h1, h3, e]

/-- `‖p Y − F‖² ≤ a` and `‖f G − F‖² ≤ b` give `‖G Y − F‖² ≤ a b`. -/
theorem middle_of_large (hp : p.IsSymmetricProjection) (hf : f.IsSymmetricProjection) (hG : G.IsSymmetricProjection)
    (hY : Y.IsSymmetricProjection) (hF : F.IsSymmetricProjection) (hpf : ∀ x, p (f x) = f (p x))
    (hpG : ∀ x, p (G x) = G x) (hfY : ∀ x, f (Y x) = Y x) (hGF : ∀ x, G (F x) = F x) (hYF : ∀ x, Y (F x) = F x)
    (ha : ProdSqLe p Y F a) (hb : ProdSqLe f G F b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) : ProdSqLe G Y F (a * b) := by
  intro x
  obtain ⟨y, hy⟩ : ∃ y, y = Y x - F x := ⟨_, rfl⟩
  have hYy : Y y = y := by rw [hy, map_sub, symProj_idem hY, hYF]
  have hFy : F y = 0 := by
    rw [hy, map_sub, symProj_idem hF, symProj_comp_eq_of_fixed hY hF fun z hz => by rw [← hz, hYF], sub_self]
  have hfy : f y = y := by rw [← hYy, hfY]
  have hGy : G (Y x) - F x = G y := by rw [hy, map_sub, hGF]
  have hyx : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 := symProj_norm_sq_sub hF (Y x)
    have h2 := symProj_norm_sq_sub hY x
    rw [symProj_comp_eq_of_fixed hY hF fun z hz => by rw [← hz, hYF], ← hy] at h1
    linarith only [h1, h2, sq_nonneg ‖F x‖, sq_nonneg ‖x - Y x‖]
  rw [hGy]
  obtain ⟨g, hg⟩ : ∃ g, g = G y := ⟨_, rfl⟩
  have hGg : G g = g := by rw [hg, symProj_idem hG]
  have hFg : F g = 0 := by rw [hg, symProj_comp_eq_of_fixed hG hF fun z hz => by rw [← hz, hGF], hFy]
  have h1 := ha y
  have h2 := hb g
  rw [hYy, hFy, sub_zero] at h1
  rw [hGg, hFg, sub_zero] at h2
  rw [← hg]
  have h5 : ‖g‖ ^ 2 ≤ ‖p y‖ * ‖f g‖ := by
    have e1 : inner ℂ (p y) (f g) = inner ℂ y g := by
      rw [hp.isSymmetric, hpf, show p g = g by rw [hg, hpG], ← hf.isSymmetric, hfy]
    have e2 : (inner ℂ y g).re = ‖g‖ ^ 2 := by rw [hg]; exact symProj_re_inner hG y
    rw [← e2, ← e1]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hyx (mul_nonneg ha0 hb0))
  rcases (norm_nonneg g).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg ha0 hb0) (sq_nonneg _)
  · refine le_of_mul_le_mul_right (a := ‖g‖ ^ 2) ?_ (by positivity)
    calc (‖g‖ ^ 2) * ‖g‖ ^ 2 = (‖g‖ ^ 2) ^ 2 := by ring
      _ ≤ (‖p y‖ * ‖f g‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h5 2
      _ = ‖p y‖ ^ 2 * ‖f g‖ ^ 2 := by ring
      _ ≤ a * ‖y‖ ^ 2 * (b * ‖g‖ ^ 2) := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg ha0 (sq_nonneg _))
      _ = _ := by ring

end ProdSqLe

end Rqc

end
