import Designs.TwoCopies.LabelChain.GateLists

/-!
# One layer of disjoint gates on two label strings that differ at two sites

Two strings `x` and `x'` differ exactly at the sites `a` and `b`, which are matched with `c` and `d` by the gates of a
layer; the other gates of the layer form the list `R`. If `x a = x b` the difference is of type P, otherwise of type S.
Run the gates at `a` and `b` independently in the two copies and all other gates with common outcomes. Then the two
copies still differ at exactly two sites afterwards, one of `a`, `c` and one of `b`, `d`.

For a function `g` with a bound on `g z - g z'` for all pairs of strings that differ at two sites, this bounds the
difference of the averages of `g` over the layer.

## Main results

* `edgeBound p s N z i j`: the bound `p (1 + (S/N)²)` for type P, with `S` the sum of the labels of `z` at the sites other
  than `i`, `j`, and `s` for type S.
* `layer_typeP`: the bound after one layer for a difference of type P.
* `layer_typeS`: a function that is odd under the exchange of `a` and `b`, on a string with `x a ≠ x b`, is reduced by
  a factor `1/2`.
* `abs_sub_le_of_parity`: a bound for all pairs of strings that differ at two sites gives `n/2` times the bound for all
  strings of equal parity.
-/

open Finset Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ} {r : ℝ}

/-- The sum of all labels. -/
def spinSum (x : Config n) : ℝ := ∑ i, spin (x i)

/-- The bound for two strings that differ at the sites `i` and `j`. -/
def edgeBound (p s N : ℝ) (z : Config n) (i j : Fin n) : ℝ :=
  if z i = z j then p * (1 + (spinSum z - spin (z i) - spin (z j)) ^ 2 / N ^ 2) else s

/-! ## Independent coupling -/

/-- Two averages compared through independent samples. -/
theorem abs_sum_sub_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ] {α f : ι → ℝ} {β f' : κ → ℝ} {B : ι → κ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hα1 : ∑ i, α i = 1) (hβ1 : ∑ j, β j = 1)
    (hB : ∀ i j, |f i - f' j| ≤ B i j) :
    |∑ i, α i * f i - ∑ j, β j * f' j| ≤ ∑ i, ∑ j, α i * β j * B i j := by
  have e1 : ∑ i, α i * f i = ∑ i, ∑ j, α i * β j * f i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hβ1, mul_one]
  have e2 : ∑ j, β j * f' j = ∑ i, ∑ j, α i * β j * f' j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hα1, one_mul]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (hα i) (hβ j))]
  exact mul_le_mul_of_nonneg_left (hB i j) (mul_nonneg (hα i) (hβ j))

/-! ## The gates away from the difference -/

/-- Gates that avoid the two sites `d` of the difference. -/
theorem abs_rest_sub_le (hr : 1 < r) {p s N C : ℝ} {g : Config n → ℝ}
    (hg : ∀ (d : Gate n) (z : Config n), |g z - g (d.flip z)| ≤ edgeBound p s N z d.fst d.snd)
    (R : List (Gate n)) (hR : R.Pairwise Gate.Disj) (d : Gate n) (hd : ∀ e ∈ R, e.Avoids d.fst ∧ e.Avoids d.snd)
    (y : Config n)
    (hC : ∀ z : Config n, (∀ i, (∀ e ∈ R, e.Avoids i) → z i = y i) →
      spinSum z - spin (z d.fst) - spin (z d.snd) = C + spinOn R z) :
    |(schedKernel r R *ᵥ g) y - (schedKernel r R *ᵥ g) (d.flip y)| ≤
      if y d.fst = y d.snd then
        p * (1 + ((C + eta r * eqOn R y) ^ 2 + 2 * (1 - eta r ^ 2) * eqOn R y) / N ^ 2) else s := by
  have hlin : ∀ (a b : ℝ) (f f' : Config n → ℝ), (schedKernel r R *ᵥ fun z => a * f z + b * f' z) y =
      a * (schedKernel r R *ᵥ f) y + b * (schedKernel r R *ᵥ f') y := by
    intro a b f f'
    have : (fun z => a * f z + b * f' z) = a • f + b • f' := rfl
    rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rfl
  set D : Config n → ℝ := fun z => 1 * g z + (-1) * g (d.flip z) with hD
  have e : (schedKernel r R *ᵥ g) y - (schedKernel r R *ᵥ g) (d.flip y) = (schedKernel r R *ᵥ D) y := by
    rw [hD, hlin, sched_mulVec_flip hr R d hd]
    ring
  set F : Config n → ℝ := fun z =>
    if y d.fst = y d.snd then p * 1 + p / N ^ 2 * (C + spinOn R z) ^ 2 else s with hF
  have hDF : ∀ z : Config n, (∀ i, (∀ e ∈ R, e.Avoids i) → z i = y i) → |D z| ≤ F z := by
    intro z hz
    have h1 := hz d.fst fun e he => (hd e he).1
    have h2 := hz d.snd fun e he => (hd e he).2
    have h := hg d z
    rw [edgeBound, hC z hz, h1, h2] at h
    simp only [hD, hF, one_mul, neg_one_mul, ← sub_eq_add_neg]
    refine h.trans (le_of_eq ?_)
    split_ifs
    · ring
    · rfl
  have hFy : (schedKernel r R *ᵥ F) y = if y d.fst = y d.snd then
      p * (1 + ((C + eta r * eqOn R y) ^ 2 + 2 * (1 - eta r ^ 2) * eqOn R y) / N ^ 2) else s := by
    simp only [hF]
    split_ifs
    · have := hlin p (p / N ^ 2) (fun _ => 1) (fun z => (C + spinOn R z) ^ 2)
      rw [this, sched_mulVec_const hr, sched_mulVec_sq hr R hR]
      ring
    · exact sched_mulVec_const hr R s y
  rw [e, ← hFy, abs_le]
  constructor
  · have h := sched_mulVec_mono_on hr R (f := fun z => (-1) * F z + 0 * F z) (g := D) y fun z hz => by
      have := (abs_le.1 (hDF z hz)).1
      linarith
    rw [hlin] at h
    linarith
  · exact sched_mulVec_mono_on hr R y fun z hz => (abs_le.1 (hDF z hz)).2

/-! ## Strings with prescribed labels at four sites -/

/-- `x` with the labels at the sites `a`, `c`, `b`, `d` replaced. -/
def put (x : Config n) (a c b d : Fin n) (ya yc yb yd : Bool) : Config n := fun i =>
  if i = a then ya else if i = c then yc else if i = b then yb else if i = d then yd else x i

/-- Four distinct sites. -/
structure Four (a c b d : Fin n) : Prop where
  ac : a ≠ c
  ab : a ≠ b
  ad : a ≠ d
  cb : c ≠ b
  cd : c ≠ d
  bd : b ≠ d

section FourSites

variable {a c b d : Fin n}

theorem put_a (x : Config n) (ya yc yb yd : Bool) : put x a c b d ya yc yb yd a = ya := by simp [put]

theorem put_c (h : Four a c b d) (x : Config n) (ya yc yb yd : Bool) : put x a c b d ya yc yb yd c = yc := by
  simp [put, h.ac.symm]

theorem put_b (h : Four a c b d) (x : Config n) (ya yc yb yd : Bool) : put x a c b d ya yc yb yd b = yb := by
  simp [put, h.ab.symm, h.cb.symm]

theorem put_d (h : Four a c b d) (x : Config n) (ya yc yb yd : Bool) : put x a c b d ya yc yb yd d = yd := by
  simp [put, h.ad.symm, h.cd.symm, h.bd.symm]

theorem put_self (x : Config n) : put x a c b d (x a) (x c) (x b) (x d) = x := by
  funext i
  simp only [put]
  split_ifs with h1 h2 h3 h4
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · rw [h4]
  · rfl

theorem put_rest (x : Config n) (ya yc yb yd : Bool) {i : Fin n} (h1 : i ≠ a) (h2 : i ≠ c) (h3 : i ≠ b) (h4 : i ≠ d) :
    put x a c b d ya yc yb yd i = x i := by
  simp [put, h1, h2, h3, h4]

/-- The flips of two of the four sites. -/
theorem flip_put (h : Four a c b d) (x : Config n) (ya yc yb yd : Bool) :
    Gate.flip ⟨a, c, h.ac⟩ (put x a c b d ya yc yb yd) = put x a c b d (!ya) (!yc) yb yd ∧
    Gate.flip ⟨b, d, h.bd⟩ (put x a c b d ya yc yb yd) = put x a c b d ya yc (!yb) (!yd) ∧
    Gate.flip ⟨a, b, h.ab⟩ (put x a c b d ya yc yb yd) = put x a c b d (!ya) yc (!yb) yd ∧
    Gate.flip ⟨c, b, h.cb⟩ (put x a c b d ya yc yb yd) = put x a c b d ya (!yc) (!yb) yd ∧
    Gate.flip ⟨a, d, h.ad⟩ (put x a c b d ya yc yb yd) = put x a c b d (!ya) yc yb (!yd) ∧
    Gate.flip ⟨c, d, h.cd⟩ (put x a c b d ya yc yb yd) = put x a c b d ya (!yc) yb (!yd) := by
  have h1 := h.ac
  have h2 := h.ab
  have h3 := h.ad
  have h4 := h.cb
  have h5 := h.cd
  have h6 := h.bd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · funext i
    simp only [Gate.flip, put]
    by_cases ha : i = a
    · subst ha
      simp [h1, h2, h3]
    by_cases hc : i = c
    · subst hc
      simp [ha, h4, h5]
    by_cases hb : i = b
    · subst hb
      simp [ha, hc, h6]
    by_cases hd : i = d
    · subst hd
      simp [ha, hc, hb]
    simp [ha, hc, hb, hd]

/-- The weight of one outcome of a gate: `true` is a flip. -/
def outW (r : ℝ) (t b c : Bool) : ℝ := coin r (t ^^ b) (t ^^ c)

/-- The two gates at `a` and `b`, as a sum over their outcomes. -/
theorem two_gates_put (hr : 1 < r) (h : Four a c b d) (f : Config n → ℝ) (x : Config n) (ya yc yb yd : Bool) :
    (gateKernel r ⟨a, c, h.ac⟩ *ᵥ (gateKernel r ⟨b, d, h.bd⟩ *ᵥ f)) (put x a c b d ya yc yb yd) =
      ∑ t : Bool × Bool, outW r t.1 ya yc * outW r t.2 yb yd *
        f (put x a c b d (t.1 ^^ ya) (t.1 ^^ yc) (t.2 ^^ yb) (t.2 ^^ yd)) := by
  simp only [gate_mulVec hr, put_a, put_b h, put_c h, put_d h, (flip_put h x _ _ _ _).1, (flip_put h x _ _ _ _).2.1,
    Fintype.sum_prod_type, Fintype.sum_bool, outW, Bool.true_xor, Bool.false_xor]
  ring

theorem outW_nonneg (hr : 1 < r) (t b c : Bool) : 0 ≤ outW r t b c := coin_nonneg hr _ _

theorem sum_outW (r : ℝ) (ya yc yb yd : Bool) :
    ∑ t : Bool × Bool, outW r t.1 ya yc * outW r t.2 yb yd = 1 := by
  have h1 := coin_add_not r ya yc
  have h2 := coin_add_not r yb yd
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, outW, Bool.true_xor, Bool.false_xor]
  linear_combination coin r yb yd * h1 + coin r (!yb) (!yd) * h1 + h2

/-! ## One layer -/

/-- The bound for the two strings after the layer, in terms of the labels at the four sites: the copies differ at two sites
with labels `u`, `v`; the other two of the four sites have labels `o₁`, `o₂`. -/
def siteBound (p s N m w : ℝ) (u v o₁ o₂ : Bool) : ℝ :=
  if u = v then p * (1 + ((spin o₁ + spin o₂ + m) ^ 2 + w) / N ^ 2) else s

/-- The mean of the potential on the event that a difference of type P stays of type P. Here `v` is the product of the
labels of the two partners, `X` twice the number of other gates with equal labels. -/
def potP (η N v X : ℝ) : ℝ :=
  ((1 + η ^ 2 * v) * (1 + ((η * X) ^ 2 + 2 * (1 - η ^ 2) * X) / N ^ 2) +
    (1 + v) * (2 + 2 * η ^ 2 + 4 * η * (η * X)) / N ^ 2) / 2

/-- The sum over the independent outcomes of the two gates in both copies. -/
theorem sum_siteBound (η p s N X : ℝ) (hη : eta r = η) (ya yc yd : Bool) :
    (∑ t : Bool × Bool, ∑ t' : Bool × Bool,
      outW r t.1 ya yc * outW r t.2 ya yd * (outW r t'.1 (!ya) yc * outW r t'.2 (!ya) yd) *
        siteBound p s N (η * X) (2 * (1 - η ^ 2) * X)
          (if t.1 = t'.1 then t.1 ^^ ya else t.1 ^^ yc) (if t.2 = t'.2 then t.2 ^^ ya else t.2 ^^ yd)
          (if t.1 = t'.1 then t.1 ^^ yc else t.1 ^^ ya) (if t.2 = t'.2 then t.2 ^^ yd else t.2 ^^ ya)) =
      p * potP η N (spin yc * spin yd) X + s * ((1 - η ^ 2 * (spin yc * spin yd)) / 2) := by
  cases ya <;> cases yc <;> cases yd <;>
    simp [Fintype.sum_prod_type, outW, coin, siteBound, spin, potP, hη] <;> ring

variable {p s N : ℝ} {g : Config n → ℝ} {R : List (Gate n)}

/-- `R` consists of disjoint gates that avoid the four sites, and with them covers all sites. -/
structure RestOf (R : List (Gate n)) (a c b d : Fin n) : Prop where
  disj : R.Pairwise Gate.Disj
  avoids : ∀ e ∈ R, e.Avoids a ∧ e.Avoids c ∧ e.Avoids b ∧ e.Avoids d
  cover : ∀ z : Config n, spinSum z = spin (z a) + spin (z c) + spin (z b) + spin (z d) + spinOn R z

theorem eqOn_put (h : RestOf R a c b d) (x : Config n) (ya yc yb yd : Bool) :
    eqOn R (put x a c b d ya yc yb yd) = eqOn R x := by
  refine eqOn_congr fun e he => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h.avoids e he
  exact ⟨put_rest x _ _ _ _ h1.1.symm h2.1.symm h3.1.symm h4.1.symm,
    put_rest x _ _ _ _ h1.2.symm h2.2.symm h3.2.symm h4.2.symm⟩

/-- **Type P.** The difference of the averages of `g` over the layer, for two strings that differ at `a` and `b` and have
equal labels there. -/
theorem layer_typeP (hr : 1 < r)
    (hg : ∀ (e : Gate n) (z : Config n), |g z - g (e.flip z)| ≤ edgeBound p s N z e.fst e.snd)
    (h : Four a c b d) (hR : RestOf R a c b d) (x : Config n) (hx : x a = x b) :
    |(schedKernel r (⟨a, c, h.ac⟩ :: ⟨b, d, h.bd⟩ :: R) *ᵥ g) x -
        (schedKernel r (⟨a, c, h.ac⟩ :: ⟨b, d, h.bd⟩ :: R) *ᵥ g) (Gate.flip ⟨a, b, h.ab⟩ x)| ≤
      p * potP (eta r) N (spin (x c) * spin (x d)) (eqOn R x) +
        s * ((1 - eta r ^ 2 * (spin (x c) * spin (x d))) / 2) := by
  set f := schedKernel r R *ᵥ g with hf
  set m := eta r * eqOn R x with hm
  set w := 2 * (1 - eta r ^ 2) * eqOn R x with hw
  have hav := hR.avoids
  -- the four possible pairs of sites
  have rest : ∀ (i j : Fin n) (hij : i ≠ j) (o₁ o₂ : Fin n) (ya yc yb yd : Bool),
      (∀ e ∈ R, e.Avoids i ∧ e.Avoids j) → (∀ e ∈ R, e.Avoids o₁ ∧ e.Avoids o₂) →
      (∀ z : Config n, spinSum z - spin (z i) - spin (z j) = spin (z o₁) + spin (z o₂) + spinOn R z) →
      |f (put x a c b d ya yc yb yd) - f (Gate.flip ⟨i, j, hij⟩ (put x a c b d ya yc yb yd))| ≤
        siteBound p s N m w (put x a c b d ya yc yb yd i) (put x a c b d ya yc yb yd j)
          (put x a c b d ya yc yb yd o₁) (put x a c b d ya yc yb yd o₂) := by
    intro i j hij o₁ o₂ ya yc yb yd h1 h2 h3
    have := abs_rest_sub_le hr hg R hR.disj ⟨i, j, hij⟩ h1 (put x a c b d ya yc yb yd)
      (C := spin (put x a c b d ya yc yb yd o₁) + spin (put x a c b d ya yc yb yd o₂)) fun z hz => by
        rw [h3 z, hz o₁ fun e he => (h2 e he).1, hz o₂ fun e he => (h2 e he).2]
    rw [eqOn_put hR] at this
    exact this
  have k1 : ∀ ya yc yb yd, |f (put x a c b d ya yc yb yd) - f (put x a c b d (!ya) yc (!yb) yd)| ≤
      siteBound p s N m w ya yb yc yd := fun ya yc yb yd => by
    have := rest a b h.ab c d ya yc yb yd (fun e he => ⟨(hav e he).1, (hav e he).2.2.1⟩)
      (fun e he => ⟨(hav e he).2.1, (hav e he).2.2.2⟩) fun z => by rw [hR.cover z]; ring
    rwa [(flip_put h x _ _ _ _).2.2.1, put_a, put_b h, put_c h, put_d h] at this
  have k2 : ∀ ya yc yb yd, |f (put x a c b d ya yc yb yd) - f (put x a c b d ya (!yc) (!yb) yd)| ≤
      siteBound p s N m w yc yb ya yd := fun ya yc yb yd => by
    have := rest c b h.cb a d ya yc yb yd (fun e he => ⟨(hav e he).2.1, (hav e he).2.2.1⟩)
      (fun e he => ⟨(hav e he).1, (hav e he).2.2.2⟩) fun z => by rw [hR.cover z]; ring
    rwa [(flip_put h x _ _ _ _).2.2.2.1, put_a, put_b h, put_c h, put_d h] at this
  have k3 : ∀ ya yc yb yd, |f (put x a c b d ya yc yb yd) - f (put x a c b d (!ya) yc yb (!yd))| ≤
      siteBound p s N m w ya yd yc yb := fun ya yc yb yd => by
    have := rest a d h.ad c b ya yc yb yd (fun e he => ⟨(hav e he).1, (hav e he).2.2.2⟩)
      (fun e he => ⟨(hav e he).2.1, (hav e he).2.2.1⟩) fun z => by rw [hR.cover z]; ring
    rwa [(flip_put h x _ _ _ _).2.2.2.2.1, put_a, put_b h, put_c h, put_d h] at this
  have k4 : ∀ ya yc yb yd, |f (put x a c b d ya yc yb yd) - f (put x a c b d ya (!yc) yb (!yd))| ≤
      siteBound p s N m w yc yd ya yb := fun ya yc yb yd => by
    have := rest c d h.cd a b ya yc yb yd (fun e he => ⟨(hav e he).2.1, (hav e he).2.2.2⟩)
      (fun e he => ⟨(hav e he).1, (hav e he).2.2.1⟩) fun z => by rw [hR.cover z]; ring
    rwa [(flip_put h x _ _ _ _).2.2.2.2.2, put_a, put_b h, put_c h, put_d h] at this
  have hx1 : x = put x a c b d (x a) (x c) (x a) (x d) := by
    conv_lhs => rw [← put_self (a := a) (c := c) (b := b) (d := d) x, ← hx]
  have hx2 : Gate.flip ⟨a, b, h.ab⟩ x = put x a c b d (!x a) (x c) (!x a) (x d) := by
    conv_lhs => rw [hx1, (flip_put h x _ _ _ _).2.2.1]
  rw [sched_cons_mulVec, sched_cons_mulVec, ← hf, hx2]
  rw [congrArg (gateKernel r ⟨a, c, h.ac⟩ *ᵥ (gateKernel r ⟨b, d, h.bd⟩ *ᵥ f)) hx1, two_gates_put hr h, two_gates_put hr h]
  rw [← sum_siteBound (r := r) (eta r) p s N (eqOn R x) rfl (x a) (x c) (x d)]
  refine abs_sum_sub_sum_le (fun t => mul_nonneg (outW_nonneg hr _ _ _) (outW_nonneg hr _ _ _))
    (fun t => mul_nonneg (outW_nonneg hr _ _ _) (outW_nonneg hr _ _ _)) (sum_outW r _ _ _ _) (sum_outW r _ _ _ _) ?_
  generalize x a = ya
  generalize x c = yc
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

/-- **Type S.** If `|g z| ≤ s` and `g z = 0` whenever `z a = z b`, then on a string with `x a ≠ x b` the average of `g` over
the layer is at most `s / 2`. -/
theorem layer_typeS (hr : 1 < r) (hs : 0 ≤ s) (hg : ∀ z : Config n, |g z| ≤ if z a = z b then 0 else s)
    (h : Four a c b d) (hR : RestOf R a c b d) (x : Config n) (hx : x a ≠ x b) :
    |(schedKernel r (⟨a, c, h.ac⟩ :: ⟨b, d, h.bd⟩ :: R) *ᵥ g) x| ≤ s / 2 := by
  set f := schedKernel r R *ᵥ g with hf
  have hB : ∀ y : Config n, |f y| ≤ if y a = y b then 0 else s := by
    intro y
    have hz : ∀ z : Config n, (∀ i, (∀ e ∈ R, e.Avoids i) → z i = y i) → |g z| ≤ if y a = y b then 0 else s := by
      intro z hz
      rw [← hz a fun e he => (hR.avoids e he).1, ← hz b fun e he => (hR.avoids e he).2.2.1]
      exact hg z
    generalize (if y a = y b then 0 else s) = B at hz
    rw [abs_le]
    constructor
    · have := sched_mulVec_mono_on hr R (f := fun _ => -B) (g := g) y fun z h => (abs_le.1 (hz z h)).1
      rwa [sched_mulVec_const hr] at this
    · have := sched_mulVec_mono_on hr R (f := g) (g := fun _ => B) y fun z h => (abs_le.1 (hz z h)).2
      rwa [sched_mulVec_const hr] at this
  have hxb : x b = !x a := by
    revert hx
    cases x a <;> cases x b <;> simp
  have hx1 : x = put x a c b d (x a) (x c) (!x a) (x d) := by rw [← hxb, put_self]
  rw [sched_cons_mulVec, sched_cons_mulVec, ← hf,
    congrArg (gateKernel r ⟨a, c, h.ac⟩ *ᵥ (gateKernel r ⟨b, d, h.bd⟩ *ᵥ f)) hx1, two_gates_put hr h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ t : Bool × Bool, |outW r t.1 (x a) (x c) * outW r t.2 (!x a) (x d) *
      f (put x a c b d (t.1 ^^ x a) (t.1 ^^ x c) (t.2 ^^ !x a) (t.2 ^^ x d))| ≤
      outW r t.1 (x a) (x c) * outW r t.2 (!x a) (x d) * if t.1 = t.2 then s else 0 := by
    intro t
    have h0 := mul_nonneg (outW_nonneg hr t.1 (x a) (x c)) (outW_nonneg hr t.2 (!x a) (x d))
    rw [abs_mul, abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ((hB _).trans (le_of_eq ?_)) h0
    rw [put_a, put_b h]
    obtain ⟨t1, t2⟩ := t
    cases t1 <;> cases t2 <;> cases x a <;> simp
  refine (Finset.sum_le_sum fun t _ => this t).trans ?_
  obtain ⟨h0, h1⟩ := eta_mem hr
  have h2 : 0 ≤ eta r ^ 2 * s := mul_nonneg (sq_nonneg _) hs
  cases x a <;> cases x c <;> cases x d <;>
    simp [Fintype.sum_prod_type, outW, coin, spin] <;> nlinarith

end FourSites

/-! ## From two sites to all strings of equal parity -/

theorem parity_mul_parity (x y : Config n) :
    parity x * parity y = (-1) ^ (Finset.univ.filter fun i => x i ≠ y i).card := by
  unfold parity
  rw [← Finset.prod_mul_distrib, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp [spin]

/-- Two strings of equal parity are joined by at most `n / 2` flips of two labels. -/
theorem abs_sub_le_of_parity {g : Config n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ (e : Gate n) (z : Config n), |g z - g (e.flip z)| ≤ B) (x y : Config n) (h : parity x = parity y) :
    |g x - g y| ≤ (n : ℝ) / 2 * B := by
  suffices H : ∀ (m : ℕ) (x : Config n), parity x = parity y → (Finset.univ.filter fun i => x i ≠ y i).card = m →
      |g x - g y| ≤ (m : ℝ) / 2 * B by
    refine (H _ x h rfl).trans (mul_le_mul_of_nonneg_right ?_ hB)
    have : (Finset.univ.filter fun i => x i ≠ y i).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have : ((Finset.univ.filter fun i => x i ≠ y i).card : ℝ) ≤ n := by exact_mod_cast this
    linarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x h hm
    set D := Finset.univ.filter fun i => x i ≠ y i with hD
    have hev : Even m := by
      have h1 := parity_mul_parity x y
      have h2 : parity y * parity y = 1 := by
        unfold parity
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => spin_mul_self _
      rw [h, h2, ← hD, hm] at h1
      by_contra ho
      rw [(Nat.not_even_iff_odd.1 ho).neg_one_pow] at h1
      norm_num at h1
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have : x = y := by
        funext i
        by_contra hi
        have : i ∈ D := by simp [hD, hi]
        rw [Finset.card_eq_zero.1 hm] at this
        exact absurd this (Finset.notMem_empty i)
      rw [this]
      simp
    have h2 : 1 < D.card := by
      rw [hm]
      obtain ⟨l, hl⟩ := hev
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
    set e : Gate n := ⟨a, b, hab⟩ with he
    have hset : (Finset.univ.filter fun i => e.flip x i ≠ y i) = (D.erase a).erase b := by
      ext i
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Gate.flip, he]
      by_cases h1 : i = a
      · subst h1
        revert ha
        cases x i <;> cases y i <;> simp
      by_cases h3 : i = b
      · subst h3
        revert hb
        cases x i <;> cases y i <;> simp
      simp [h1, h3]
    have hcard : (Finset.univ.filter fun i => e.flip x i ≠ y i).card = m - 2 := by
      rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha, hm]
      omega
    have hpar : parity (e.flip x) = parity y := by
      have h1 := parity_mul_parity (e.flip x) x
      have h3 : (Finset.univ.filter fun i => e.flip x i ≠ x i) = {a, b} := by
        ext i
        by_cases h1 : i = a <;> by_cases h3 : i = b <;> simp [Gate.flip, he, h1, h3]
      rw [h3, Finset.card_pair hab, neg_one_sq] at h1
      have h4 : parity x * parity x = 1 := by
        unfold parity
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => spin_mul_self _
      rw [← h]
      have h5 : parity (e.flip x) * (parity x * parity x) = parity x := by rw [← mul_assoc, h1, one_mul]
      rwa [h4, mul_one] at h5
    have h1 := ih (m - 2) (by omega) (e.flip x) hpar hcard
    have h3 := abs_sub_le (g x) (g (e.flip x)) (g y)
    have h4 := hg e x
    have h5 : ((m - 2 : ℕ) : ℝ) = m - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [h5] at h1
    linarith

end BlockEquilibration
