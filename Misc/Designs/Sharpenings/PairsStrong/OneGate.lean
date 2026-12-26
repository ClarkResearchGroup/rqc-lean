import Designs.TwoCopies.LabelChain.EdgeCoupling
import Designs.TwoCopies.LabelChain.TotalVariation
import Misc.Designs.Sharpenings.PairsStrong.EdgeClasses

/-!
# One gate on a random pair of sites, acting on two label strings that differ at two sites

`x` and `e.flip x` differ at the two sites of `e`: the difference has type P if the two labels of `x` are equal and
type S if they are different. A function `g` of the strings has one bound for each type, which depends on the number `k`
of labels `false` at the other sites (`EdgeLe`). The same holds after a gate on a uniformly random pair, with new bounds
that are explicit linear combinations of the old ones.

## Main results

* `abs_labelGate_sub_le_typeP`: type P, one gate; the two copies use independent coins if it acts on one site of `e`.
* `abs_labelGate_sub_le_typeS`: type S, one gate; the second copy uses the gate with the two sites of `e` exchanged.
* `abs_edgeBlock_sub_flip_le`: the mean over all pairs, with the bounds `stepP` and `stepS`.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign

open StrongKDesign BlockEquilibration SharpLower RandomSchedule

variable {n q : ℕ}

/-- The number of labels `false` away from the two sites of `e`. -/
def falseOut (z : Config n) (e : Gate n) : ℕ := (univ.filter fun i => z i = false ∧ i ≠ e.fst ∧ i ≠ e.snd).card

/-- The class of a site: whether `e` acts on it, and its label. -/
def siteClass (e : Gate n) (z : Config n) (i : Fin n) : Bool × Bool := (decide (i = e.fst ∨ i = e.snd), z i)

/-- The mean of `g` after the gate `d`. -/
def labelGate (q : ℕ) (g : Config n → ℝ) (d : Edge n) (z : Config n) : ℝ :=
  coin (q : ℝ) (z d.1.1) (z d.1.2) * g z + coin (q : ℝ) (!z d.1.1) (!z d.1.2) * g ((toGate d).flip z)

/-- `falseOut` after a flip of two labels `b`, `c` away from `e`. -/
def outK (k : ℕ) (b c : Bool) : ℕ := if b = c then (if b then k + 2 else k - 2) else k

/-- The bound after a gate on sites of the given classes, for a difference of type P (equal labels `true`). -/
def rowP (q : ℕ) (bP bS : ℕ → ℝ) (k : ℕ) (s t : Bool × Bool) : ℝ :=
  if s.1 then
    if t.1 then 0 else coin (q : ℝ) t.2 t.2 * bP k + coin (q : ℝ) (!t.2) (!t.2) * bS (if t.2 then k + 1 else k - 1)
  else if t.1 then coin (q : ℝ) s.2 s.2 * bP k + coin (q : ℝ) (!s.2) (!s.2) * bS (if s.2 then k + 1 else k - 1)
  else coin (q : ℝ) s.2 t.2 * bP k + coin (q : ℝ) (!s.2) (!t.2) * bP (outK k s.2 t.2)

/-- The same for a difference of type S (different labels). -/
def rowS (q : ℕ) (bS : ℕ → ℝ) (k : ℕ) (s t : Bool × Bool) : ℝ :=
  if s.1 then if t.1 then bS k else coin (q : ℝ) s.2 t.2 * bS k
  else if t.1 then coin (q : ℝ) s.2 t.2 * bS k
  else coin (q : ℝ) s.2 t.2 * bS k + coin (q : ℝ) (!s.2) (!t.2) * bS (outK k s.2 t.2)

/-- `coin` for two equal labels `true`, and for two labels `false`. -/
def upCoin (q : ℕ) : ℝ := (1 + eta (q : ℝ)) / 2
def dnCoin (q : ℕ) : ℝ := (1 - eta (q : ℝ)) / 2

def stepP (q n : ℕ) (bP bS : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((n : ℝ) - 2 - k) * ((n : ℝ) - 2 - k - 1) * (upCoin q * bP k + dnCoin q * bP (k + 2)) +
    k * ((k : ℝ) - 1) * (dnCoin q * bP k + upCoin q * bP (k - 2)) + 2 * ((n : ℝ) - 2 - k) * k * bP k +
    4 * ((n : ℝ) - 2 - k) * (upCoin q * bP k + dnCoin q * bS (k + 1)) +
    4 * k * (dnCoin q * bP k + upCoin q * bS (k - 1))
def stepS (q n : ℕ) (bS : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((n : ℝ) - 2 - k) * ((n : ℝ) - 2 - k - 1) * (upCoin q * bS k + dnCoin q * bS (k + 2)) +
    k * ((k : ℝ) - 1) * (dnCoin q * bS k + upCoin q * bS (k - 2)) + 2 * ((n : ℝ) - 2 - k) * k * bS k +
    ((n : ℝ) - 2 - k) * (2 * upCoin q + 1) * bS k + k * (2 * dnCoin q + 1) * bS k + 2 * bS k

/-- The hypothesis on `g`: bounds for all pairs of strings that differ at two sites. -/
def EdgeLe (bP bS : ℕ → ℝ) (g : Config n → ℝ) : Prop := ∀ (e : Gate n) (z : Config n),
  |g z - g (e.flip z)| ≤ if z e.fst = z e.snd then bP (falseOut z e) else bS (falseOut z e)


/-! ## Counting labels -/

/-- The number of labels `false`. -/
def falseCount (z : Config n) : ℕ := (univ.filter fun i => z i = false).card

theorem falseOut_add (z : Config n) (e : Gate n) :
    falseOut z e + (!z e.fst).toNat + (!z e.snd).toNat = falseCount z := by
  have h : falseCount z = ∑ i, (!z i).toNat := by
    rw [falseCount, card_filter]
    exact sum_congr rfl fun i _ => by cases z i <;> rfl
  have h1 : falseOut z e = ∑ i ∈ (univ.erase e.fst).erase e.snd, (!z i).toNat := by
    rw [falseOut, card_filter, ← sum_subset (subset_univ ((univ.erase e.fst).erase e.snd))]
    · refine sum_congr rfl fun i hi => ?_
      obtain ⟨h2, h3, -⟩ := (by simpa using hi : i ≠ e.snd ∧ i ≠ e.fst ∧ True)
      cases z i <;> simp [h2, h3]
    · intro i _ hi
      by_cases h2 : i = e.fst
      · simp [h2]
      · have h3 : i = e.snd := by
          by_contra h3
          exact hi (by simp [h2, h3])
        simp [h3]
  rw [h, h1, ← add_sum_erase univ (fun i => (!z i).toNat) (mem_univ e.fst),
    ← add_sum_erase (univ.erase e.fst) (fun i => (!z i).toNat) (mem_erase.2 ⟨e.ne.symm, mem_univ e.snd⟩)]
  ring

theorem falseOut_flip (z : Config n) (e : Gate n) : falseOut (e.flip z) e = falseOut z e := by
  unfold falseOut
  congr 1
  refine filter_congr fun i _ => ?_
  by_cases h : i = e.fst ∨ i = e.snd
  · rcases h with h | h <;> simp [h]
  · rw [not_or] at h
    simp [Gate.flip, h.1, h.2]

/-- The number of labels `false` after a flip. -/
theorem falseCount_flip (z : Config n) (e : Gate n) :
    falseCount (e.flip z) + (!z e.fst).toNat + (!z e.snd).toNat = falseCount z + (z e.fst).toNat + (z e.snd).toNat := by
  have h1 := falseOut_add z e
  have h2 := falseOut_add (e.flip z) e
  rw [falseOut_flip, flip_fst, flip_snd, Bool.not_not, Bool.not_not] at h2
  omega

/-! ## One gate -/

private theorem one_lt_cast (hq : 2 ≤ q) : (1 : ℝ) < q := by exact_mod_cast hq

theorem labelKernel_edgeBlock_mulVec (hq : 2 ≤ q) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (f : Config n → ℝ) (x : Config n) :
    (labelKernel q (edgeBlock w h0 h1) *ᵥ f) x = ∑ d, w d * labelGate q f d x := by
  have h : ∀ y, labelKernel q (edgeBlock w h0 h1) x y =
      ∑ d, w d * BlockEquilibration.gateKernel (q : ℝ) (toGate d) x y := fun y => by
    rw [labelKernel_apply]
    refine sum_congr rfl fun d _ => ?_
    change w d * schedKernel (q : ℝ) [toGate d] x y = _
    simp [schedKernel]
  simp only [Matrix.mulVec, dotProduct, h, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  have h2 := gate_mulVec (one_lt_cast hq) (toGate d) f x
  simp only [Matrix.mulVec, dotProduct] at h2
  simp only [mul_assoc, ← mul_sum]
  rw [h2]
  rfl

/-- The pair in the other order. -/
private def swapE (d : Edge n) : Edge n := ⟨(d.1.2, d.1.1), d.2.symm⟩

private theorem labelGate_swapE (g : Config n → ℝ) (d : Edge n) (z : Config n) :
    labelGate q g (swapE d) z = labelGate q g d z := by
  have h : (toGate (swapE d)).flip z = (toGate d).flip z := by
    funext i
    exact if_congr or_comm rfl rfl
  unfold labelGate
  rw [h]
  simp only [swapE, coin]
  ring

theorem flip_flip_of_shared {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Config n) :
    Gate.flip ⟨a, c, hac⟩ (Gate.flip ⟨a, b, hab⟩ z) = Gate.flip ⟨b, c, hbc⟩ z := by
  funext i
  simp only [Gate.flip]
  by_cases h1 : i = a
  · subst h1; simp [hab, hac]
  · by_cases h2 : i = b
    · subst h2; simp [h1, hbc]
    · by_cases h3 : i = c
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]

/-- A gate on one of the two sites, for a difference of type P. -/
theorem typeP_shared (hq : 2 ≤ q) {bP bS : ℕ → ℝ} {g : Config n → ℝ} (hg : EdgeLe bP bS g) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Config n) (ha : z a = true) (hb : z b = true) :
    |labelGate q g ⟨(a, c), hac⟩ z - labelGate q g ⟨(a, c), hac⟩ (Gate.flip ⟨a, b, hab⟩ z)| ≤
      coin (q : ℝ) (z c) (z c) * bP (falseOut z ⟨a, b, hab⟩) +
        coin (q : ℝ) (!z c) (!z c) * bS (if z c then falseOut z ⟨a, b, hab⟩ + 1 else falseOut z ⟨a, b, hab⟩ - 1) := by
  have hr := one_lt_cast hq
  obtain ⟨k, hk⟩ : ∃ k, k = falseOut z ⟨a, b, hab⟩ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Gate.flip ⟨a, c, hac⟩ z := ⟨_, rfl⟩
  have ya : y a = false := by simp [hy, Gate.flip, ha]
  have yb : y b = true := by simp [hy, Gate.flip, hb, hab.symm, hbc]
  have yc : y c = !z c := by simp [hy, Gate.flip]
  have z1 : Gate.flip ⟨a, b, hab⟩ z a = false := by simp [Gate.flip, ha]
  have z2 : Gate.flip ⟨a, b, hab⟩ z c = z c := by simp [Gate.flip, hac.symm, hbc.symm]
  have e1 : Gate.flip ⟨a, c, hac⟩ (Gate.flip ⟨a, b, hab⟩ z) = Gate.flip ⟨b, c, hbc⟩ z :=
    flip_flip_of_shared hab hac hbc z
  have e2 : Gate.flip ⟨a, b, hab⟩ z = Gate.flip ⟨b, c, hbc⟩ y := by
    rw [← flip_flip_of_shared hab hac hbc y, hy, flip_comm, BlockEquilibration.flip_flip]
  have e3 : Gate.flip ⟨b, c, hbc⟩ z = Gate.flip ⟨a, b, hab⟩ y := by rw [← e1, hy, flip_comm]
  have g1 := hg ⟨a, b, hab⟩ z
  have g2 := hg ⟨b, c, hbc⟩ z
  have g3 := hg ⟨b, c, hbc⟩ y
  have g4 := hg ⟨a, b, hab⟩ y
  have c1 := falseOut_add z ⟨a, b, hab⟩
  have c2 := falseOut_add z ⟨b, c, hbc⟩
  have c3 := falseOut_add y ⟨b, c, hbc⟩
  have c4 := falseOut_add y ⟨a, b, hab⟩
  have c5 := falseCount_flip z ⟨a, c, hac⟩
  rw [← hy] at c5
  rw [← e2] at g3
  rw [← e3] at g4
  simp only [ha, hb, ya, yb, yc, ← hk] at g1 g2 g3 g4 c1 c2 c3 c4 c5
  have key := abs_sum_sub_sum_le (ι := Bool) (κ := Bool)
    (α := fun t => if t then coin (q : ℝ) (!true) (!z c) else coin q true (z c))
    (β := fun t => if t then coin (q : ℝ) (!false) (!z c) else coin q false (z c))
    (f := fun t => if t then g y else g z)
    (f' := fun t => if t then g (Gate.flip ⟨b, c, hbc⟩ z) else g (Gate.flip ⟨a, b, hab⟩ z))
    (B := fun s t => if s then (if t then bS (if z c then k + 1 else k - 1) else if z c then bS (k + 1) else bP k)
      else if t then (if z c then bP k else bS (k - 1)) else bP k)
    (fun t => by cases t <;> exact coin_nonneg hr _ _) (fun t => by cases t <;> exact coin_nonneg hr _ _)
    (by simpa [add_comm] using coin_add_not (q : ℝ) true (z c))
    (by simpa [add_comm] using coin_add_not (q : ℝ) false (z c))
    (by
      cases hc : z c <;> simp only [hc, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, ite_true,
        ite_false, reduceCtorEq] at g1 g2 g3 g4 c1 c2 c3 c4 c5
      · have k2 : falseOut z ⟨b, c, hbc⟩ = k - 1 := by omega
        have k3 : falseOut y ⟨b, c, hbc⟩ = k := by omega
        have k4 : falseOut y ⟨a, b, hab⟩ = k - 1 := by omega
        rw [k2] at g2; rw [k3] at g3; rw [k4] at g4
        rintro (_ | _) (_ | _) <;> simpa
      · have k2 : falseOut z ⟨b, c, hbc⟩ = k := by omega
        have k3 : falseOut y ⟨b, c, hbc⟩ = k + 1 := by omega
        have k4 : falseOut y ⟨a, b, hab⟩ = k + 1 := by omega
        rw [k2] at g2; rw [k3] at g3; rw [k4] at g4
        rintro (_ | _) (_ | _) <;> simpa)
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · simp only [labelGate, toGate, z1, z2, e1, ← hy, ha, Fintype.sum_bool, ite_true, ite_false, reduceCtorEq]
    congr 1
    simp
    ring
  · rw [← hk]
    cases z c <;> simp [coin, spin] <;> ring

theorem abs_labelGate_sub_le_typeP (hq : 2 ≤ q) {bP bS : ℕ → ℝ} {g : Config n → ℝ} (hg : EdgeLe bP bS g) (e : Gate n)
    (z : Config n) (ha : z e.fst = true) (hb : z e.snd = true) (d : Edge n) :
    |labelGate q g d z - labelGate q g d (e.flip z)| ≤
      rowP q bP bS (falseOut z e) (siteClass e z d.1.1) (siteClass e z d.1.2) := by
  have hr := one_lt_cast hq
  -- one site in common, in the first place of `d`
  have h1 : ∀ d : Edge n, (d.1.1 = e.fst ∨ d.1.1 = e.snd) → ¬(d.1.2 = e.fst ∨ d.1.2 = e.snd) →
      |labelGate q g d z - labelGate q g d (e.flip z)| ≤ coin (q : ℝ) (z d.1.2) (z d.1.2) * bP (falseOut z e) +
        coin (q : ℝ) (!z d.1.2) (!z d.1.2) * bS (if z d.1.2 then falseOut z e + 1 else falseOut z e - 1) := by
    rintro ⟨⟨i, c⟩, hic⟩ hi hc
    obtain ⟨a, b, hab⟩ := e
    simp only [not_or] at hi hc ha hb ⊢
    rcases hi with rfl | rfl
    · exact typeP_shared hq hg hab hic (Ne.symm hc.2) z ha hb
    · have h2 := typeP_shared hq hg hab.symm hic (Ne.symm hc.1) z hb ha
      have h3 : Gate.flip ⟨i, a, hab.symm⟩ z = Gate.flip ⟨a, i, hab⟩ z := by
        funext l
        simp only [Gate.flip, or_comm]
      have h4 : falseOut z ⟨i, a, hab.symm⟩ = falseOut z ⟨a, i, hab⟩ := by
        have h5 := falseOut_add z ⟨i, a, hab.symm⟩
        have h6 := falseOut_add z ⟨a, i, hab⟩
        simp only at h5 h6
        omega
      rwa [h3, h4] at h2
  by_cases hi : d.1.1 = e.fst ∨ d.1.1 = e.snd <;> by_cases hj : d.1.2 = e.fst ∨ d.1.2 = e.snd
  · have h2 : (toGate d).flip z = e.flip z ∧ (toGate d).flip (e.flip z) = z := by
      have h3 : ∀ y : Config n, (toGate d).flip y = e.flip y := fun y => by
        funext l
        have h4 : (l = d.1.1 ∨ l = d.1.2) ↔ (l = e.fst ∨ l = e.snd) := by
          rcases hi with hi | hi <;> rcases hj with hj | hj
          · exact absurd (hi.trans hj.symm) d.2
          · rw [hi, hj]
          · rw [hi, hj, or_comm]
          · exact absurd (hi.trans hj.symm) d.2
        simp only [Gate.flip, toGate, h4]
      exact ⟨h3 z, by rw [h3, BlockEquilibration.flip_flip]⟩
    have h5 : ∀ i, (i = e.fst ∨ i = e.snd) → z i = true ∧ e.flip z i = false := by
      rintro i (rfl | rfl)
      · exact ⟨ha, by rw [flip_fst, ha]; rfl⟩
      · exact ⟨hb, by rw [flip_snd, hb]; rfl⟩
    simp only [labelGate, h2, h5 _ hi, h5 _ hj, rowP, siteClass, hi, hj, decide_true, ite_true]
    simp [add_comm]
  · simpa [rowP, siteClass, hi, hj] using h1 d hi hj
  · have := h1 (swapE d) hj hi
    rw [labelGate_swapE, labelGate_swapE] at this
    refine this.trans_eq ?_
    simp only [rowP, siteClass, hi, hj, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
    rfl
  · have h3 : ∀ i, ¬(i = e.fst ∨ i = e.snd) → e.flip z i = z i := fun i h => by simp only [Gate.flip, h, ite_false]
    have g1 := hg e z
    have g2 := hg e ((toGate d).flip z)
    have h4 : (toGate d).flip z e.fst = true ∧ (toGate d).flip z e.snd = true := by
      rw [not_or] at hi hj
      constructor
      · rw [Gate.Avoids.flip_apply ⟨Ne.symm hi.1, Ne.symm hj.1⟩, ha]
      · rw [Gate.Avoids.flip_apply ⟨Ne.symm hi.2, Ne.symm hj.2⟩, hb]
    have c1 := falseOut_add z e
    have c2 := falseOut_add ((toGate d).flip z) e
    have c3 := falseCount_flip z (toGate d)
    have c4 := falseOut_add z (toGate d)
    have k1 : falseOut ((toGate d).flip z) e = outK (falseOut z e) (z d.1.1) (z d.1.2) := by
      have t1 : (toGate d).fst = d.1.1 := rfl
      have t2 : (toGate d).snd = d.1.2 := rfl
      simp only [ha, hb, h4, t1, t2] at c1 c2 c3 c4
      unfold outK
      cases h5 : z d.1.1 <;> cases h6 : z d.1.2 <;> simp [h5, h6] at c1 c2 c3 c4 ⊢ <;> omega
    rw [ite_eq_left (by rw [ha, hb])] at g1
    rw [ite_eq_left (by rw [h4.1, h4.2]), k1] at g2
    have e1 : labelGate q g d z - labelGate q g d (e.flip z) = coin (q : ℝ) (z d.1.1) (z d.1.2) * (g z - g (e.flip z)) +
        coin (q : ℝ) (!z d.1.1) (!z d.1.2) * (g ((toGate d).flip z) - g (e.flip ((toGate d).flip z))) := by
      simp only [labelGate, h3 _ hi, h3 _ hj, flip_comm (toGate d) e]
      ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (coin_nonneg hr _ _), abs_of_nonneg (coin_nonneg hr _ _)]
    simpa [rowP, siteClass, hi, hj] using add_le_add (mul_le_mul_of_nonneg_left g1 (coin_nonneg hr (z d.1.1) (z d.1.2)))
      (mul_le_mul_of_nonneg_left g2 (coin_nonneg hr (!z d.1.1) (!z d.1.2)))

theorem comp_swap_eq (z : Config n) (e : Gate n) :
    z ∘ Equiv.swap e.fst e.snd = if z e.fst = z e.snd then z else e.flip z := by
  funext i
  by_cases h1 : i = e.fst
  · subst h1
    by_cases h : z e.fst = z e.snd <;> simp [h, Gate.flip]
    revert h; cases z e.fst <;> cases z e.snd <;> simp
  by_cases h2 : i = e.snd
  · subst h2
    by_cases h : z e.fst = z e.snd <;> simp [h, Gate.flip]
    revert h; cases z e.fst <;> cases z e.snd <;> simp
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  split_ifs <;> simp [Gate.flip, h1, h2]

theorem abs_labelGate_sub_le_typeS (hq : 2 ≤ q) {bP bS : ℕ → ℝ} {g : Config n → ℝ} (hg : EdgeLe bP bS g) (e : Gate n)
    (z : Config n) (hz : z e.fst ≠ z e.snd) (d : Edge n) :
    |labelGate q g d z - labelGate q g (relabelEdge (Equiv.swap e.fst e.snd) d) (e.flip z)| ≤
      rowS q bS (falseOut z e) (siteClass e z d.1.1) (siteClass e z d.1.2) := by
  have hr := one_lt_cast hq
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Equiv.swap e.fst e.snd := ⟨_, rfl⟩
  have hττ : ∀ i, τ (τ i) = i := fun i => by rw [hτ, Equiv.swap_apply_self]
  -- exchanging the labels of the two sites
  have hx : ∀ y : Config n, |g y - g (y ∘ τ)| ≤ if y e.fst = y e.snd then 0 else bS (falseOut y e) := by
    intro y
    have h1 := hg e y
    rw [hτ, comp_swap_eq]
    split_ifs at h1 ⊢
    · simp
    · exact h1
  have hzτ : e.flip z = z ∘ τ := by rw [hτ, comp_swap_eq, ite_eq_right hz]
  have e1 : labelGate q g d z - labelGate q g (relabelEdge τ d) (e.flip z) =
      coin (q : ℝ) (z d.1.1) (z d.1.2) * (g z - g (z ∘ τ)) +
        coin (q : ℝ) (!z d.1.1) (!z d.1.2) * (g ((toGate d).flip z) - g ((toGate d).flip z ∘ τ)) := by
    have h1 : (toGate (relabelEdge τ d)).flip (z ∘ τ) = (toGate d).flip z ∘ τ := by
      funext i
      have h2 : ∀ j, i = τ j ↔ τ i = j := fun j => ⟨fun h => by rw [h, hττ], fun h => by rw [← h, hττ]⟩
      simp only [Gate.flip, toGate, relabelEdge, Function.comp_apply, h2]
    rw [hzτ]
    unfold labelGate
    rw [h1]
    simp only [relabelEdge, Function.comp_apply, hττ]
    ring
  rw [← hτ, e1]
  have g1 := hx z
  have g2 := hx ((toGate d).flip z)
  rw [ite_eq_right hz] at g1
  have c1 := falseOut_add z e
  have c2 := falseOut_add ((toGate d).flip z) e
  have c3 := falseCount_flip z (toGate d)
  have c4 := falseOut_add z (toGate d)
  have t1 : (toGate d).fst = d.1.1 := rfl
  have t2 : (toGate d).snd = d.1.2 := rfl
  have hfl : ∀ i, (toGate d).flip z i = if i = d.1.1 ∨ i = d.1.2 then !z i else z i := fun i => rfl
  simp only [t1, t2] at c3 c4
  have k0 := coin_nonneg hr (z d.1.1) (z d.1.2)
  have k1 := coin_nonneg hr (!z d.1.1) (!z d.1.2)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg k0, abs_of_nonneg k1]
  refine (add_le_add (mul_le_mul_of_nonneg_left g1 k0) (mul_le_mul_of_nonneg_left g2 k1)).trans_eq ?_
  by_cases hi : d.1.1 = e.fst ∨ d.1.1 = e.snd <;> by_cases hj : d.1.2 = e.fst ∨ d.1.2 = e.snd
  · -- the gate on the two sites themselves
    have h3 : (toGate d).flip z = e.flip z := by
      funext l
      have h4 : (l = d.1.1 ∨ l = d.1.2) ↔ (l = e.fst ∨ l = e.snd) := by
        rcases hi with hi | hi <;> rcases hj with hj | hj
        · exact absurd (hi.trans hj.symm) d.2
        · rw [hi, hj]
        · rw [hi, hj, or_comm]
        · exact absurd (hi.trans hj.symm) d.2
      simp only [Gate.flip, toGate, h4]
    rw [h3, falseOut_flip, flip_fst, flip_snd, ite_eq_right (fun h => hz (Bool.not_inj h)), ← add_mul, coin_add_not]
    simp [rowS, siteClass, hi, hj]
  · have h4 : (toGate d).flip z e.fst = (toGate d).flip z e.snd := by
      rw [not_or] at hj
      have h5 := e.ne
      rw [hfl, hfl]
      rcases hi with hi | hi <;> simp [hi, Ne.symm hj.1, Ne.symm hj.2, h5, h5.symm] <;>
        revert hz <;> cases z e.fst <;> cases z e.snd <;> simp
    rw [ite_eq_left h4]
    simp [rowS, siteClass, hi, hj]
  · have h4 : (toGate d).flip z e.fst = (toGate d).flip z e.snd := by
      rw [not_or] at hi
      have h5 := e.ne
      rw [hfl, hfl]
      rcases hj with hj | hj <;> simp [hj, Ne.symm hi.1, Ne.symm hi.2, h5, h5.symm] <;>
        revert hz <;> cases z e.fst <;> cases z e.snd <;> simp
    rw [ite_eq_left h4]
    simp [rowS, siteClass, hi, hj]
  · have h4 : (toGate d).flip z e.fst = z e.fst ∧ (toGate d).flip z e.snd = z e.snd := by
      rw [not_or] at hi hj
      exact ⟨Gate.Avoids.flip_apply ⟨Ne.symm hi.1, Ne.symm hj.1⟩ z,
        Gate.Avoids.flip_apply ⟨Ne.symm hi.2, Ne.symm hj.2⟩ z⟩
    have k1 : falseOut ((toGate d).flip z) e = outK (falseOut z e) (z d.1.1) (z d.1.2) := by
      rw [h4.1, h4.2] at c2
      unfold outK
      cases h5 : z d.1.1 <;> cases h6 : z d.1.2 <;> simp [h5, h6] at c3 c4 ⊢ <;> omega
    rw [h4.1, h4.2, ite_eq_right hz, k1]
    simp [rowS, siteClass, hi, hj]

/-! ## The sum over the gates -/

theorem card_class_out_false (e : Gate n) (z : Config n) :
    (univ.filter fun i => siteClass e z i = (false, false)).card = falseOut z e := by
  unfold falseOut
  congr 1
  refine filter_congr fun i _ => ?_
  simp only [siteClass, Prod.mk.injEq, decide_eq_false_iff_not, not_or]
  tauto

theorem card_class_in (e : Gate n) (z : Config n) (b : Bool) :
    (univ.filter fun i => siteClass e z i = (true, b)).card =
      (if z e.fst = b then 1 else 0) + if z e.snd = b then 1 else 0 := by
  have h : (univ.filter fun i => siteClass e z i = (true, b)) =
      ({e.fst, e.snd} : Finset (Fin n)).filter fun i => z i = b := by
    ext i
    simp [siteClass]
  rw [h, card_filter, Finset.sum_pair e.ne]

theorem card_class_out_true (e : Gate n) (z : Config n) :
    ((univ.filter fun i => siteClass e z i = (false, true)).card : ℝ) = (n : ℝ) - 2 - falseOut z e := by
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n)) (univ : Finset (Bool × Bool)) (siteClass e z)
  simp only [mem_univ, filter_true, card_univ, Fintype.card_fin, Fintype.sum_prod_type, Fintype.sum_bool,
    card_class_out_false, card_class_in] at h
  have h2 : (n : ℝ) = ((n : ℕ) : ℝ) := rfl
  have h3 : ∀ b : Bool, ((if b = true then 1 else 0) + if b = false then 1 else 0) = 1 := by decide
  have h4 := h3 (z e.fst)
  have h5 := h3 (z e.snd)
  have h6 : (univ.filter fun i => siteClass e z i = (false, true)).card + 2 + falseOut z e = n := by omega
  have h7 : (((univ.filter fun i => siteClass e z i = (false, true)).card + 2 + falseOut z e : ℕ) : ℝ) = n := by rw [h6]
  push_cast at h7
  linarith only [h7]

theorem sum_rowP (bP bS : ℕ → ℝ) (e : Gate n) (z : Config n) (ha : z e.fst = true) (hb : z e.snd = true) :
    ∑ d : Edge n, rowP q bP bS (falseOut z e) (siteClass e z d.1.1) (siteClass e z d.1.2) =
      stepP q n bP bS (falseOut z e) := by
  rw [sum_edge_class (siteClass e z) (rowP q bP bS (falseOut z e))]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, card_class_out_false, card_class_out_true, card_class_in, ha, hb,
    rowP, stepP, outK, upCoin, dnCoin, coin, spin]
  simp
  ring

theorem sum_rowS (bS : ℕ → ℝ) (e : Gate n) (z : Config n) (hz : z e.fst ≠ z e.snd) :
    ∑ d : Edge n, rowS q bS (falseOut z e) (siteClass e z d.1.1) (siteClass e z d.1.2) =
      stepS q n bS (falseOut z e) := by
  rw [sum_edge_class (siteClass e z) (rowS q bS (falseOut z e))]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, card_class_out_false, card_class_out_true, card_class_in,
    rowS, stepS, outK, upCoin, dnCoin, coin, spin]
  revert hz
  cases z e.fst <;> cases z e.snd <;> simp <;> ring

theorem abs_edgeBlock_sub_flip_le (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1)
    {bP bS : ℕ → ℝ} {g : Config n → ℝ} (hg : EdgeLe bP bS g) (e : Gate n) (z : Config n) :
    |(labelKernel q (edgeBlock (unifW n) h0 h1) *ᵥ g) z -
        (labelKernel q (edgeBlock (unifW n) h0 h1) *ᵥ g) (e.flip z)| ≤
      (if z e.fst = z e.snd then stepP q n bP bS (falseOut z e) else stepS q n bS (falseOut z e)) /
        (n * (n - 1)) := by
  have hw : ∀ (B : Edge n → ℝ) (y y' : Edge n → ℝ), (∀ d, |y d - y' d| ≤ B d) →
      |∑ d, unifW n d * y d - ∑ d, unifW n d * y' d| ≤ (∑ d, B d) / (n * (n - 1)) := by
    intro B y y' h
    rw [← sum_sub_distrib, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (h0 d)]
    refine (mul_le_mul_of_nonneg_left (h d) (h0 d)).trans_eq ?_
    unfold unifW
    ring
  rw [labelKernel_edgeBlock_mulVec hq, labelKernel_edgeBlock_mulVec hq]
  by_cases hz : z e.fst = z e.snd
  · rw [ite_eq_left hz]
    cases hf : z e.fst
    · have ha : e.flip z e.fst = true := by rw [flip_fst, hf]; rfl
      have hb : e.flip z e.snd = true := by rw [flip_snd, ← hz, hf]; rfl
      have h3 := hw _ _ _ (abs_labelGate_sub_le_typeP hq hg e (e.flip z) ha hb)
      rw [sum_rowP bP bS e (e.flip z) ha hb, falseOut_flip, BlockEquilibration.flip_flip] at h3
      rwa [abs_sub_comm]
    · rw [← sum_rowP bP bS e z hf (hz ▸ hf)]
      exact hw _ _ _ (abs_labelGate_sub_le_typeP hq hg e z hf (hz ▸ hf))
  · rw [ite_eq_right hz, ← sum_rowS bS e z hz]
    have h2 : ∑ d, unifW n d * labelGate q g d (e.flip z) =
        ∑ d, unifW n d * labelGate q g (relabelEdge (Equiv.swap e.fst e.snd) d) (e.flip z) :=
      (sum_relabelEdge (Equiv.swap e.fst e.snd) fun d => unifW n d * labelGate q g d (e.flip z)).symm
    rw [h2]
    exact hw _ _ _ (abs_labelGate_sub_le_typeS hq hg e z hz)

end StrongDesign

end
