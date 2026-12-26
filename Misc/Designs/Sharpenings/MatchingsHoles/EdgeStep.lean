import Misc.Designs.Sharpenings.LabelChain.EdgeCoupling

/-!
# One layer on two label strings that differ at two sites, for any potential

Two strings `x` and `x'` differ at two sites and have equal labels there (type P, see `LabelChain/EdgeCoupling.lean`). The
difference of two values of `g` is bounded by a function `V` of the sum of the other labels if the two sites still have
equal labels, and by `s` if not. This file bounds the difference of the averages of `g` over a layer.

## Main results

* `layer_typeP_of_le`: if `c` bounds the mean of `V` after the gates away from the difference, then the two strings
  contribute at most `c (1 + η² v)/2 + s (1 - η² v)/2`, `v` the product of the labels of the two partners.
-/

open Finset Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ} {r : ℝ} {g : Config n → ℝ} {R : List (Gate n)}

/-- Gates that avoid the two sites of a difference. -/
theorem abs_rest_sub_le_of (hr : 1 < r) (d : Gate n) (hd : ∀ e ∈ R, e.Avoids d.fst ∧ e.Avoids d.snd) (y : Config n)
    {F : Config n → ℝ} (hF : ∀ z, (∀ i, (∀ e ∈ R, e.Avoids i) → z i = y i) → |g z - g (d.flip z)| ≤ F z) :
    |(schedKernel r R *ᵥ g) y - (schedKernel r R *ᵥ g) (d.flip y)| ≤ (schedKernel r R *ᵥ F) y := by
  have e : (schedKernel r R *ᵥ g) y - (schedKernel r R *ᵥ g) (d.flip y) =
      (schedKernel r R *ᵥ (g - fun z => g (d.flip z))) y := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, sched_mulVec_flip hr R d hd]
  rw [e, abs_le]
  constructor
  · have h := sched_mulVec_mono_on hr R (f := -F) (g := g - fun z => g (d.flip z)) y fun z hz =>
      (abs_le.1 (hF z hz)).1
    rwa [Matrix.mulVec_neg, Pi.neg_apply] at h
  · exact sched_mulVec_mono_on hr R y fun z hz => (abs_le.1 (hF z hz)).2

/-- The bound for two strings with labels `u`, `v` at the two sites of the difference. -/
def pairBound (c s : ℝ) (u v : Bool) : ℝ := if u = v then c else s

/-- The sum over the independent outcomes of the two gates in both copies. -/
theorem sum_pairBound (r c s : ℝ) (ya yc yd : Bool) :
    (∑ t : Bool × Bool, ∑ t' : Bool × Bool,
      outW r t.1 ya yc * outW r t.2 ya yd * (outW r t'.1 (!ya) yc * outW r t'.2 (!ya) yd) *
        pairBound c s (if t.1 = t'.1 then t.1 ^^ ya else t.1 ^^ yc) (if t.2 = t'.2 then t.2 ^^ ya else t.2 ^^ yd)) =
      c * ((1 + eta r ^ 2 * (spin yc * spin yd)) / 2) + s * ((1 - eta r ^ 2 * (spin yc * spin yd)) / 2) := by
  cases ya <;> cases yc <;> cases yd <;>
    simp [Fintype.sum_prod_type, outW, coin, pairBound, spin] <;> ring

theorem abs_spin_add_le (u v : Bool) : |spin u + spin v| ≤ 2 := by
  cases u <;> cases v <;> norm_num [spin]

variable {a c' b d : Fin n}

/-- **Type P, any potential.** -/
theorem layer_typeP_of_le (hr : 1 < r) {V : ℝ → ℝ} {c s : ℝ}
    (hg : ∀ (e : Gate n) (z : Config n), |g z - g (e.flip z)| ≤
      if z e.fst = z e.snd then V (spinSum z - spin (z e.fst) - spin (z e.snd)) else s)
    (h : Four a c' b d) (hR : RestOf R a c' b d) (x : Config n) (hx : x a = x b)
    (hc : ∀ (o : ℝ) (y : Config n), |o| ≤ 2 → eqOn R y = eqOn R x →
      (schedKernel r R *ᵥ fun z => V (o + spinOn R z)) y ≤ c) :
    |(schedKernel r (⟨a, c', h.ac⟩ :: ⟨b, d, h.bd⟩ :: R) *ᵥ g) x -
        (schedKernel r (⟨a, c', h.ac⟩ :: ⟨b, d, h.bd⟩ :: R) *ᵥ g) (Gate.flip ⟨a, b, h.ab⟩ x)| ≤
      c * ((1 + eta r ^ 2 * (spin (x c') * spin (x d))) / 2) +
        s * ((1 - eta r ^ 2 * (spin (x c') * spin (x d))) / 2) := by
  set f := schedKernel r R *ᵥ g with hf
  have hav := hR.avoids
  -- the four possible pairs of sites
  have rest : ∀ (i j : Fin n) (hij : i ≠ j) (o₁ o₂ : Fin n) (ya yc yb yd : Bool),
      (∀ e ∈ R, e.Avoids i ∧ e.Avoids j) → (∀ e ∈ R, e.Avoids o₁ ∧ e.Avoids o₂) →
      (∀ z : Config n, spinSum z - spin (z i) - spin (z j) = spin (z o₁) + spin (z o₂) + spinOn R z) →
      |f (put x a c' b d ya yc yb yd) - f (Gate.flip ⟨i, j, hij⟩ (put x a c' b d ya yc yb yd))| ≤
        pairBound c s (put x a c' b d ya yc yb yd i) (put x a c' b d ya yc yb yd j) := by
    intro i j hij o₁ o₂ ya yc yb yd h1 h2 h3
    have hy := eqOn_put hR x ya yc yb yd
    generalize put x a c' b d ya yc yb yd = y at hy ⊢
    unfold pairBound
    split_ifs with hij'
    · refine (abs_rest_sub_le_of hr ⟨i, j, hij⟩ h1 y (F := fun z => V (spin (y o₁) + spin (y o₂) + spinOn R z))
        fun z hz => ?_).trans (hc _ y (abs_spin_add_le _ _) hy)
      have h4 := hg ⟨i, j, hij⟩ z
      rw [ite_eq_left (by simp only [hz i fun e he => (h1 e he).1, hz j fun e he => (h1 e he).2, hij'])] at h4
      simp only [h3 z] at h4
      rwa [hz o₁ fun e he => (h2 e he).1, hz o₂ fun e he => (h2 e he).2] at h4
    · refine (abs_rest_sub_le_of hr ⟨i, j, hij⟩ h1 y (F := fun _ => s) fun z hz => ?_).trans
        (sched_mulVec_const hr R s y).le
      have h4 := hg ⟨i, j, hij⟩ z
      rwa [ite_eq_right (by simpa only [hz i fun e he => (h1 e he).1, hz j fun e he => (h1 e he).2] using hij')] at h4
  have k1 : ∀ ya yc yb yd, |f (put x a c' b d ya yc yb yd) - f (put x a c' b d (!ya) yc (!yb) yd)| ≤
      pairBound c s ya yb := fun ya yc yb yd => by
    have := rest a b h.ab c' d ya yc yb yd (fun e he => ⟨(hav e he).1, (hav e he).2.2.1⟩)
      (fun e he => ⟨(hav e he).2.1, (hav e he).2.2.2⟩) fun z => by rw [hR.cover z]; ring
    rwa [(flip_put h x _ _ _ _).2.2.1, put_a, put_b h] at this
  have k2 : ∀ ya yc yb yd, |f (put x a c' b d ya yc yb yd) - f (put x a c' b d ya (!yc) (!yb) yd)| ≤
      pairBound c s yc yb := fun ya yc yb yd => by
    have := rest c' b h.cb a d ya yc yb yd (fun e he => ⟨(hav e he).2.1, (hav e he).2.2.1⟩)
      (fun e he => ⟨(hav e he).1, (hav e he).2.2.2⟩) fun z => by rw [hR.cover z]; ring
    rwa [(flip_put h x _ _ _ _).2.2.2.1, put_b h, put_c h] at this
  have k3 : ∀ ya yc yb yd, |f (put x a c' b d ya yc yb yd) - f (put x a c' b d (!ya) yc yb (!yd))| ≤
      pairBound c s ya yd := fun ya yc yb yd => by
    have := rest a d h.ad c' b ya yc yb yd (fun e he => ⟨(hav e he).1, (hav e he).2.2.2⟩)
      (fun e he => ⟨(hav e he).2.1, (hav e he).2.2.1⟩) fun z => by rw [hR.cover z]; ring
    rwa [(flip_put h x _ _ _ _).2.2.2.2.1, put_a, put_d h] at this
  have k4 : ∀ ya yc yb yd, |f (put x a c' b d ya yc yb yd) - f (put x a c' b d ya (!yc) yb (!yd))| ≤
      pairBound c s yc yd := fun ya yc yb yd => by
    have := rest c' d h.cd a b ya yc yb yd (fun e he => ⟨(hav e he).2.1, (hav e he).2.2.2⟩)
      (fun e he => ⟨(hav e he).1, (hav e he).2.2.1⟩) fun z => by rw [hR.cover z]; ring
    rwa [(flip_put h x _ _ _ _).2.2.2.2.2, put_c h, put_d h] at this
  have hx1 : x = put x a c' b d (x a) (x c') (x a) (x d) := by
    conv_lhs => rw [← put_self (a := a) (c := c') (b := b) (d := d) x, ← hx]
  have hx2 : Gate.flip ⟨a, b, h.ab⟩ x = put x a c' b d (!x a) (x c') (!x a) (x d) := by
    conv_lhs => rw [hx1, (flip_put h x _ _ _ _).2.2.1]
  rw [sched_cons_mulVec, sched_cons_mulVec, ← hf, hx2]
  rw [congrArg (gateKernel r ⟨a, c', h.ac⟩ *ᵥ (gateKernel r ⟨b, d, h.bd⟩ *ᵥ f)) hx1, two_gates_put hr h,
    two_gates_put hr h, ← sum_pairBound r c s (x a) (x c') (x d)]
  refine abs_sum_sub_sum_le (fun t => mul_nonneg (outW_nonneg hr _ _ _) (outW_nonneg hr _ _ _))
    (fun t => mul_nonneg (outW_nonneg hr _ _ _) (outW_nonneg hr _ _ _)) (sum_outW r _ _ _ _) (sum_outW r _ _ _ _) ?_
  generalize x a = ya
  generalize x c' = yc
  generalize x d = yd
  rintro ⟨t1, t2⟩ ⟨t1', t2'⟩
  cases t1 <;> cases t1' <;> cases t2 <;> cases t2' <;>
    simp only [Bool.true_xor, Bool.false_xor, Bool.not_not, ite_true, ite_false, reduceCtorEq]
  · exact k1 _ _ _ _
  · simpa using k3 ya yc ya yd
  · simpa using k3 ya yc (!ya) (!yd)
  · simpa using k1 ya yc (!ya) (!yd)
  · simpa using k2 ya yc ya yd
  · simpa using k4 ya yc ya yd
  · simpa using k4 ya yc (!ya) (!yd)
  · simpa using k2 ya yc (!ya) (!yd)
  · simpa using k2 (!ya) (!yc) ya yd
  · simpa using k4 (!ya) (!yc) ya yd
  · simpa using k4 (!ya) (!yc) (!ya) (!yd)
  · simpa using k2 (!ya) (!yc) (!ya) (!yd)
  · simpa using k1 (!ya) (!yc) ya yd
  · simpa using k3 (!ya) (!yc) ya yd
  · simpa using k3 (!ya) (!yc) (!ya) (!yd)
  · simpa using k1 (!ya) (!yc) (!ya) (!yd)

end BlockEquilibration

end
