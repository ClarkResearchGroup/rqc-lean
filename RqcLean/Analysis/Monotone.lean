import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Monotonicity, sign and convexity from derivative signs

One family of derivative-sign lemmas on half-lines and compact intervals, with `HasDerivAt` and
`HasDerivWithinAt` variants:

* `Rqc.monotoneOn_Ici_of_hasDerivWithinAt_nonneg`, `Rqc.monotoneOn_Ici_of_hasDerivAt_nonneg`: `f' ≥ 0` on
  `(a, ∞)` gives `f` monotone on `[a, ∞)` (derivative one-sided at `a` in the first form);
* `Rqc.monotoneOn_Ioi_of_hasDerivAt_nonneg`: `f' ≥ 0` on `(a, ∞)` and `f` differentiable on `(a, ∞)` give `f`
  monotone on `(a, ∞)`;
* `Rqc.monotoneOn_Icc_of_continuousOn_hasDerivAt_nonneg`, `Rqc.monotoneOn_Icc_of_hasDerivAt_nonneg`: `f' ≥ 0`
  on `(a, b)` gives `f` monotone on `[a, b]` (`f` continuous on `[a, b]` and differentiable on `(a, b)` in the
  first form, differentiable on all of `[a, b]` in the second);
* `Rqc.antitoneOn_Icc_of_hasDerivAt_nonpos`: `f' ≤ 0` on `(a, b)` gives `f` antitone on `[a, b]`;
* `Rqc.nonneg_Ici_of_hasDerivAt_nonneg`: `f a = 0` and `f' ≥ 0` on `(a, ∞)` give `f ≥ 0` on `[a, ∞)`;
* `Rqc.nonneg_Icc_of_hasDerivAt_nonneg`: `f a = 0` and `f' ≥ 0` on `(a, b)` give `f ≥ 0` on `[a, b]`;
* `Rqc.nonneg_Icc_of_hasDerivAt_nonpos`: `f b = 0` and `f' ≤ 0` on `(a, b)` give `f ≥ 0` on `[a, b]`;
* `Rqc.nonneg_of_deriv_nonneg`: `f 0 = 0` and `f' ≥ 0` on `[0, ∞)` give `f ≥ 0` on `[0, ∞)` (`f` differentiable
  on all of `ℝ`);
* `Rqc.nonneg_of_deriv2_nonneg`: `f 0 = f' 0 = 0` and `f'' ≥ 0` on `(a, ∞)` give `f ≥ 0` on `[a, ∞)`, `a ≤ 0`.

The second-order family gives convexity or concavity from the sign of `f''`, with `f'` and `f''` given by
`HasDerivAt` on the interior:

* `Rqc.concaveOn_Ici_of_hasDerivAt2_nonpos`, `Rqc.convexOn_Ici_of_hasDerivAt2_nonneg`: `f` continuous on
  `[a, ∞)`, `f' = (f)'` and `f'' = (f')'` on `(a, ∞)` and `f'' ≤ 0` (resp. `≥ 0`) there give `f` concave
  (resp. convex) on `[a, ∞)`;
* `Rqc.concaveOn_Icc_of_hasDerivAt2_nonpos`, `Rqc.convexOn_Icc_of_hasDerivAt2_nonneg`: the same on `[a, b]`
  with the derivatives on `(a, b)`.
-/

open Set

namespace Rqc

/-- `f' ≥ 0` on `(a, ∞)` and `f` differentiable within `[a, ∞)` on `[a, ∞)` give `f` monotone on `[a, ∞)`. -/
theorem monotoneOn_Ici_of_hasDerivWithinAt_nonneg {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivWithinAt f (f' x) (Ici a) x) (h' : ∀ x, a < x → 0 ≤ f' x) :
    MonotoneOn f (Ici a) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a) (f' := f')
    (fun y hy => (hf y hy).continuousWithinAt) ?_ ?_
  · intro y hy
    rw [interior_Ici] at hy ⊢
    exact ((hf y hy.le).hasDerivAt (Ici_mem_nhds hy)).hasDerivWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact h' y hy

/-- `f' ≥ 0` on `(a, ∞)` and `f` differentiable on `[a, ∞)` give `f` monotone on `[a, ∞)`. -/
theorem monotoneOn_Ici_of_hasDerivAt_nonneg {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x) (h' : ∀ x, a < x → 0 ≤ f' x) :
    MonotoneOn f (Ici a) :=
  monotoneOn_Ici_of_hasDerivWithinAt_nonneg (fun x hx => (hf x hx).hasDerivWithinAt) h'

/-- `f' ≥ 0` on `(a, ∞)` and `f` differentiable on `(a, ∞)` give `f` monotone on `(a, ∞)`. -/
theorem monotoneOn_Ioi_of_hasDerivAt_nonneg {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a < x → HasDerivAt f (f' x) x) (h' : ∀ x, a < x → 0 ≤ f' x) :
    MonotoneOn f (Ioi a) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi a) (f' := f')
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt) ?_ ?_
  · intro y hy
    rw [interior_Ioi] at hy
    exact (hf y hy).hasDerivWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    exact h' y hy

/-- `f` continuous on `[a, b]`, differentiable on `(a, b)` with `f' ≥ 0` there, give `f` monotone on `[a, b]`. -/
theorem monotoneOn_Icc_of_continuousOn_hasDerivAt_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hf : ∀ x, a < x → x < b → HasDerivAt f (f' x) x)
    (h' : ∀ x, a < x → x < b → 0 ≤ f' x) : MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := f') hc ?_ ?_
  · intro y hy
    rw [interior_Icc] at hy
    exact (hf y hy.1 hy.2).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact h' y hy.1 hy.2

/-- `f' ≥ 0` on `(a, b)` and `f` differentiable on `[a, b]` give `f` monotone on `[a, b]`. -/
theorem monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → x ≤ b → HasDerivAt f (f' x) x) (h' : ∀ x, a < x → x < b → 0 ≤ f' x) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_Icc_of_continuousOn_hasDerivAt_nonneg
    (fun y hy => (hf y hy.1 hy.2).continuousAt.continuousWithinAt)
    (fun x hx hxb => hf x hx.le hxb.le) h'

/-- `f' ≤ 0` on `(a, b)` and `f` differentiable on `[a, b]` give `f` antitone on `[a, b]`. -/
theorem antitoneOn_Icc_of_hasDerivAt_nonpos {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → x ≤ b → HasDerivAt f (f' x) x) (h' : ∀ x, a < x → x < b → f' x ≤ 0) :
    AntitoneOn f (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (f' := f')
    (fun y hy => (hf y hy.1 hy.2).continuousAt.continuousWithinAt) ?_ ?_
  · intro y hy
    rw [interior_Icc] at hy
    exact (hf y hy.1.le hy.2.le).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact h' y hy.1 hy.2

/-- If `f a = 0` and `f' ≥ 0` on `(a, ∞)` (`f` differentiable on `[a, ∞)`) then `f ≥ 0` on `[a, ∞)`. -/
theorem nonneg_Ici_of_hasDerivAt_nonneg {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x) (h' : ∀ x, a < x → 0 ≤ f' x) (h0 : f a = 0)
    {x : ℝ} (hx : a ≤ x) : 0 ≤ f x := by
  have := monotoneOn_Ici_of_hasDerivAt_nonneg hf h' (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  rwa [h0] at this

/-- If `f a = 0` and `f' ≥ 0` on `(a, b)` (`f` differentiable on `[a, b]`) then `f ≥ 0` on `[a, b]`. -/
theorem nonneg_Icc_of_hasDerivAt_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → x ≤ b → HasDerivAt f (f' x) x) (h' : ∀ x, a < x → x < b → 0 ≤ f' x)
    (h0 : f a = 0) {x : ℝ} (hx : a ≤ x) (hxb : x ≤ b) : 0 ≤ f x := by
  have := monotoneOn_Icc_of_hasDerivAt_nonneg hf h' ⟨le_rfl, hx.trans hxb⟩ ⟨hx, hxb⟩ hx
  rwa [h0] at this

/-- If `f b = 0` and `f' ≤ 0` on `(a, b)` (`f` differentiable on `[a, b]`) then `f ≥ 0` on `[a, b]`. -/
theorem nonneg_Icc_of_hasDerivAt_nonpos {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → x ≤ b → HasDerivAt f (f' x) x) (h' : ∀ x, a < x → x < b → f' x ≤ 0)
    (h0 : f b = 0) {x : ℝ} (hx : a ≤ x) (hxb : x ≤ b) : 0 ≤ f x := by
  have := antitoneOn_Icc_of_hasDerivAt_nonpos hf h' ⟨hx, hxb⟩ ⟨hx.trans hxb, le_rfl⟩ hxb
  rwa [h0] at this

/-- If `f(0) = 0` and `f' ≥ 0` on `[0,∞)` then `f ≥ 0` on `[0,∞)`. -/
theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t :=
  nonneg_Ici_of_hasDerivAt_nonneg (fun x _ => hf x) (fun x hx => hf' x hx.le) h0 ht

/-- If `f(0) = f'(0) = 0` and `f'' ≥ 0` on `(a, ∞)` (`a ≤ 0`; `f`, `f'` differentiable on `[a, ∞)`) then
`f ≥ 0` on `[a, ∞)`. -/
theorem nonneg_of_deriv2_nonneg {a : ℝ} (ha : a ≤ 0) {f f1 f2 : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f (f1 x) x) (hf1 : ∀ x, a ≤ x → HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x, a < x → 0 ≤ f2 x) (h0 : f 0 = 0) (h10 : f1 0 = 0) {x : ℝ} (hx : a ≤ x) :
    0 ≤ f x := by
  have hmono := monotoneOn_Ici_of_hasDerivAt_nonneg hf1 hf2
  rcases le_total 0 x with h | h
  · refine nonneg_Ici_of_hasDerivAt_nonneg (a := 0) (fun y hy => hf y (ha.trans hy))
      (fun y hy => ?_) h0 h
    rw [← h10]
    exact hmono (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hy.le)) hy.le
  · refine nonneg_Icc_of_hasDerivAt_nonpos (a := x) (b := 0) (fun y h1 _ => hf y (hx.trans h1))
      (fun y h1 h2 => ?_) h0 le_rfl h
    rw [← h10]
    exact hmono (mem_Ici.2 (hx.trans h1.le)) (mem_Ici.2 ha) h2.le

/-- `f` continuous on `[a, ∞)`, `f' = (f)'` and `f'' = (f')'` on `(a, ∞)` with `f'' ≤ 0` there, give `f`
concave on `[a, ∞)`. -/
theorem concaveOn_Ici_of_hasDerivAt2_nonpos {a : ℝ} {f f' f'' : ℝ → ℝ} (hc : ContinuousOn f (Ici a))
    (hf : ∀ x, a < x → HasDerivAt f (f' x) x) (hf' : ∀ x, a < x → HasDerivAt f' (f'' x) x)
    (h'' : ∀ x, a < x → f'' x ≤ 0) : ConcaveOn ℝ (Ici a) f := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici a) (f' := f') (f'' := f'') hc ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx ⊢
    exact (hf x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx ⊢
    exact (hf' x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact h'' x hx

/-- `f` continuous on `[a, ∞)`, `f' = (f)'` and `f'' = (f')'` on `(a, ∞)` with `f'' ≥ 0` there, give `f`
convex on `[a, ∞)`. -/
theorem convexOn_Ici_of_hasDerivAt2_nonneg {a : ℝ} {f f' f'' : ℝ → ℝ} (hc : ContinuousOn f (Ici a))
    (hf : ∀ x, a < x → HasDerivAt f (f' x) x) (hf' : ∀ x, a < x → HasDerivAt f' (f'' x) x)
    (h'' : ∀ x, a < x → 0 ≤ f'' x) : ConvexOn ℝ (Ici a) f := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici a) (f' := f') (f'' := f'') hc ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx ⊢
    exact (hf x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx ⊢
    exact (hf' x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact h'' x hx

/-- `f` continuous on `[a, b]`, `f' = (f)'` and `f'' = (f')'` on `(a, b)` with `f'' ≤ 0` there, give `f`
concave on `[a, b]`. -/
theorem concaveOn_Icc_of_hasDerivAt2_nonpos {a b : ℝ} {f f' f'' : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hf : ∀ x, a < x → x < b → HasDerivAt f (f' x) x)
    (hf' : ∀ x, a < x → x < b → HasDerivAt f' (f'' x) x) (h'' : ∀ x, a < x → x < b → f'' x ≤ 0) :
    ConcaveOn ℝ (Icc a b) f := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b) (f' := f') (f'' := f'') hc ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (hf x hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (hf' x hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact h'' x hx.1 hx.2

/-- `f` continuous on `[a, b]`, `f' = (f)'` and `f'' = (f')'` on `(a, b)` with `f'' ≥ 0` there, give `f`
convex on `[a, b]`. -/
theorem convexOn_Icc_of_hasDerivAt2_nonneg {a b : ℝ} {f f' f'' : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hf : ∀ x, a < x → x < b → HasDerivAt f (f' x) x)
    (hf' : ∀ x, a < x → x < b → HasDerivAt f' (f'' x) x) (h'' : ∀ x, a < x → x < b → 0 ≤ f'' x) :
    ConvexOn ℝ (Icc a b) f := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (f' := f') (f'' := f'') hc ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (hf x hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (hf' x hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact h'' x hx.1 hx.2

end Rqc
