import Misc.Designs.Sharpenings.GridStrongAdd.Layers

/-!
# How far the support spreads: a first-moment bound

The probability that the support chain from the site `x` contains the site `v` at the end is at most the sum over the
paths of gates from `x` to `v` of `(q²/(q² + 1)) ^ (number of gates)`. The sum is bounded with the weight
`pot s P x = ∏ i, cosh (s mid_i)`, where `mid_i` is the coordinate of the middle of the next gate of direction `i` at
`x`. A gate of direction `i` moves this middle by `-1` or `+1`, and `cosh (s (m - 1)) + cosh (s (m + 1)) = 2 cosh s
cosh (s m)`. So one layer multiplies the weight by at most `hitRate q s = q²/(q² + 1) · 2 cosh s`. At a side of the grid
the middle is reflected from `-1/2` to `1/2`, which does not change `cosh`.

## Main results

* `suppEx_layer`, `suppEx_idle`: one layer, as an equation.
* `hitProb_pair_le`: the chain from two sites contains `v` only if one of the chains from the single sites does.
* `hitProb_mul_pot_le`: the bound for all layers.
* `corner_hit_le`: from a corner to the sites near the opposite corner.
-/

open Finset

noncomputable section

namespace StrongDesign.GridBounds

open StrongDesign (brickwork IsBrickOrder GateDisjoint)
open GridSpeed (dig Next)
open GridWeak (slab)

variable {n q L D : ℕ}

/-- The probability that the support chain from the set `A` contains `v` at the end. -/
def hitProb (q : ℕ) (S : List (Edge n)) (A : Finset (Fin n)) (v : Fin n) : ℝ :=
  suppEx q S fun φ => if v ∈ φ A then (1 : ℝ) else 0

/-- The middle of the bond that a layer of parity `p` has at the coordinate `X`. -/
def mid (p : Fin 2) (X : ℕ) : ℝ := (if X % 2 = p.1 then (X : ℝ) else X - 1) + 1 / 2

/-- The weight of a site; `P i` is the parity of the next layer of direction `i`. -/
def pot (s : ℝ) (P : Fin D → Fin 2) (x : Fin (L ^ D)) : ℝ := ∏ i, Real.cosh (s * mid (P i) (dig x i))

/-- The factor of one layer. -/
def hitRate (q : ℕ) (s : ℝ) : ℝ := coefP q * (2 * Real.cosh s)

/-! ## One gate and one layer -/

open Graphical (Mark gateS wt bits suppOut rest)

/-- A gate does not change a set that it does not touch. -/
private theorem gateS_off {e : Edge n} {T : Finset (Fin n)} (h1 : e.1.1 ∉ T) (h2 : e.1.2 ∉ T) (mk : Mark) :
    gateS e mk T = T := by
  have hb : bits e T = (false, false) := by simp [bits, h1, h2]
  have hs : suppOut mk (false, false) = (false, false) := by
    fin_cases mk <;> rfl
  unfold gateS
  rw [hb, hs, Graphical.setPair_eq_iff]
  exact ⟨rfl, by simp [h1], by simp [h2]⟩

private theorem suppOut_of_one {b : Bool × Bool} (h : b = (true, false) ∨ b = (false, true)) :
    suppOut 0 b = (true, true) ∧ suppOut 1 b = (true, false) ∧ suppOut 2 b = (false, true) := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- The three outcomes of a gate at one of its ends. -/
private theorem gateS_end {x : Fin n} {e : Edge n} (hx : x = e.1.1 ∨ x = e.1.2) :
    gateS e 0 {x} = {e.1.1, e.1.2} ∧ gateS e 1 {x} = {e.1.1} ∧ gateS e 2 {x} = {e.1.2} := by
  have hr : ∀ T : Finset (Fin n), (∀ y ∈ T, y = e.1.1 ∨ y = e.1.2) → rest e T = ∅ := by
    intro T hT
    unfold rest
    exact filter_eq_empty_iff.2 fun y hy h => (hT y hy).elim h.1 h.2
  have hrx : rest e {x} = ∅ := hr {x} fun y hy => by
    rw [mem_singleton.1 hy]
    exact hx
  have hb : bits e {x} = (true, false) ∨ bits e {x} = (false, true) := by
    rcases hx with rfl | rfl
    · exact Or.inl (by simp [bits, Ne.symm e.2])
    · exact Or.inr (by simp [bits, e.2])
  obtain ⟨b0, b1, b2⟩ := suppOut_of_one hb
  unfold gateS
  rw [b0, b1, b2, Graphical.setPair_eq_iff, Graphical.setPair_eq_iff, Graphical.setPair_eq_iff, hrx]
  refine ⟨⟨hr _ fun y hy => ?_, by simp, by simp⟩, ⟨hr _ fun y hy => ?_, by simp, by simp [Ne.symm e.2]⟩,
    ⟨hr _ fun y hy => ?_, by simp [e.2], by simp⟩⟩
  · rcases mem_insert.1 hy with h | h
    · exact Or.inl h
    · exact Or.inr (mem_singleton.1 h)
  · exact Or.inl (mem_singleton.1 hy)
  · exact Or.inr (mem_singleton.1 hy)

private theorem suppEx_three (q : ℕ) (e : Edge n) (S : List (Edge n)) (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q (e :: S) F = coefA q * suppEx q S (fun φ => F (gateS e 0 ∘ φ)) +
      coefB q * suppEx q S (fun φ => F (gateS e 1 ∘ φ)) + coefB q * suppEx q S (fun φ => F (gateS e 2 ∘ φ)) := by
  rw [suppEx_cons, Fin.sum_univ_three]
  rfl

/-- A gate whose outcome does not matter. -/
private theorem suppEx_cons_of_const {e : Edge n} {S : List (Edge n)} {F : (Finset (Fin n) → Finset (Fin n)) → ℝ}
    {c : ℝ} (h : ∀ mk, suppEx q S (fun φ => F (gateS e mk ∘ φ)) = c) : suppEx q (e :: S) F = c := by
  have h1 : ∑ mk, wt q mk * suppEx q S (fun φ => F (gateS e mk ∘ φ)) = ∑ mk, wt q mk * c :=
    sum_congr rfl fun mk _ => congrArg (fun y => wt q mk * y) (h mk)
  rw [suppEx_cons, h1, ← sum_mul, Graphical.sum_wt, one_mul]

/-- A site that no gate touches stays. -/
theorem suppEx_idle {x : Fin n} {G : List (Edge n)} (hG : ∀ e ∈ G, x ≠ e.1.1 ∧ x ≠ e.1.2) (f : Finset (Fin n) → ℝ) :
    suppEx q G (fun φ => f (φ {x})) = f {x} := by
  induction G generalizing f with
  | nil => exact suppEx_nil q _
  | cons e G ih =>
    have hx := hG e List.mem_cons_self
    have hs : ∀ mk, gateS e mk {x} = {x} := fun mk =>
      gateS_off (fun h => hx.1 (mem_singleton.1 h).symm) (fun h => hx.2 (mem_singleton.1 h).symm) mk
    refine suppEx_cons_of_const (F := fun φ => f (φ {x})) fun mk => ?_
    exact (ih (fun g hg => hG g (List.mem_cons_of_mem _ hg)) fun T => f (gateS e mk T)).trans (congrArg f (hs mk))

/-- A site on the gate `e` of a layer: both ends of `e` are occupied afterwards with probability `coefA q`, and each of
them alone with probability `coefB q`. -/
theorem suppEx_layer {x : Fin n} {e : Edge n} (hx : x = e.1.1 ∨ x = e.1.2) {G : List (Edge n)}
    (hG : G.Pairwise GateDisjoint) (he : e ∈ G) (f : Finset (Fin n) → ℝ) :
    suppEx q G (fun φ => f (φ {x})) = coefA q * f {e.1.1, e.1.2} + coefB q * f {e.1.1} + coefB q * f {e.1.2} := by
  induction G generalizing f with
  | nil => exact absurd he List.not_mem_nil
  | cons g G ih =>
    obtain ⟨hg, hG'⟩ := List.pairwise_cons.1 hG
    rcases List.mem_cons.1 he with heg | he'
    · rw [← heg] at hg ⊢
      have hno : ∀ g' ∈ G, x ≠ g'.1.1 ∧ x ≠ g'.1.2 := fun g' hg' => by
        obtain ⟨d1, d2, d3, d4⟩ := hg g' hg'
        rcases hx with h | h
        · rw [h]
          exact ⟨d1, d2⟩
        · rw [h]
          exact ⟨d3, d4⟩
      have h : ∀ mk, suppEx q G (fun φ => f ((gateS e mk ∘ φ) {x})) = f (gateS e mk {x}) := fun mk =>
        suppEx_idle hno fun T => f (gateS e mk T)
      obtain ⟨g0, g1, g2⟩ := gateS_end hx
      have k0 := (h 0).trans (congrArg f g0)
      have k1 := (h 1).trans (congrArg f g1)
      have k2 := (h 2).trans (congrArg f g2)
      refine (suppEx_three q e G _).trans ?_
      exact congrArg₂ (fun a b : ℝ => a + b) (congrArg₂ (fun a b : ℝ => a + b)
        (congrArg (fun y => coefA q * y) k0) (congrArg (fun y => coefB q * y) k1))
        (congrArg (fun y => coefB q * y) k2)
    · obtain ⟨d1, d2, d3, d4⟩ := hg e he'
      have t0 : ∀ mk, gateS g mk {e.1.1, e.1.2} = {e.1.1, e.1.2} := fun mk =>
        gateS_off (fun h => (mem_insert.1 h).elim d1 fun h' => d2 (mem_singleton.1 h'))
          (fun h => (mem_insert.1 h).elim d3 fun h' => d4 (mem_singleton.1 h')) mk
      have t1 : ∀ mk, gateS g mk {e.1.1} = {e.1.1} := fun mk =>
        gateS_off (fun h => d1 (mem_singleton.1 h)) (fun h => d3 (mem_singleton.1 h)) mk
      have t2 : ∀ mk, gateS g mk {e.1.2} = {e.1.2} := fun mk =>
        gateS_off (fun h => d2 (mem_singleton.1 h)) (fun h => d4 (mem_singleton.1 h)) mk
      refine suppEx_cons_of_const (F := fun φ => f (φ {x})) fun mk => ?_
      refine (ih hG' he' fun T => f (gateS g mk T)).trans ?_
      beta_reduce
      rw [t0 mk, t1 mk, t2 mk]

/-! ## The probability to contain a site -/

private theorem ind_le_add {p r s : Prop} [Decidable p] [Decidable r] [Decidable s] (h : p → r ∨ s) :
    (if p then (1 : ℝ) else 0) ≤ (if r then (1 : ℝ) else 0) + if s then (1 : ℝ) else 0 := by
  by_cases hp : p
  · rcases h hp with h' | h'
    · rw [ite_eq_left hp, ite_eq_left h']
      split_ifs <;> norm_num
    · rw [ite_eq_left hp, ite_eq_left h']
      split_ifs <;> norm_num
  · rw [ite_eq_right hp]
    split_ifs <;> norm_num

private theorem hitProb_nonneg (hq : 1 ≤ q) (S : List (Edge n)) (A : Finset (Fin n)) (v : Fin n) :
    0 ≤ hitProb q S A v := by
  rw [← suppEx_const q S 0]
  refine GridSpeed.suppEx_mono hq S fun φ => ?_
  split_ifs <;> norm_num

private theorem hitProb_append (S G : List (Edge n)) (A : Finset (Fin n)) (v : Fin n) :
    hitProb q (S ++ G) A v = suppEx q G fun φ => hitProb q S (φ A) v :=
  suppEx_append q S G fun φ => if v ∈ φ A then (1 : ℝ) else 0

theorem hitProb_pair_le (hq : 1 ≤ q) (S : List (Edge n)) (a b v : Fin n) :
    hitProb q S {a, b} v ≤ hitProb q S {a} v + hitProb q S {b} v := by
  unfold hitProb
  rw [← suppEx_add]
  refine GridSharp.suppEx_mono_marks hq fun m => ?_
  have hd : ∀ A : Finset (Fin n), v ∈ Graphical.suppMap S.get m A ↔
      Graphical.Meets A (Graphical.voterMap S.get m {v}) := fun A =>
    (Graphical.meets_singleton _ v).symm.trans (Graphical.duality S.get m A {v})
  refine ind_le_add fun h => ?_
  obtain ⟨y, hy, hy'⟩ := (hd {a, b}).1 h
  rcases mem_insert.1 hy with h1 | h1
  · exact Or.inl ((hd {a}).2 ⟨y, mem_singleton.2 h1, hy'⟩)
  · exact Or.inr ((hd {b}).2 ⟨y, h1, hy'⟩)

/-! ## The weight -/

private theorem mid_same {p : Fin 2} {X : ℕ} (h : X % 2 = p.1) : mid p X = X + 1 / 2 := by
  unfold mid
  rw [ite_eq_left h]

private theorem mid_other {p : Fin 2} {X : ℕ} (h : X % 2 ≠ p.1) : mid p X = X - 1 + 1 / 2 := by
  unfold mid
  rw [ite_eq_right h]

/-- The mean of the weight after a gate. -/
private theorem cosh_step (s M : ℝ) : Real.cosh (s * (M - 1 + 1 / 2)) + Real.cosh (s * (M + 1 + 1 / 2)) =
    2 * Real.cosh s * Real.cosh (s * (M + 1 / 2)) := by
  have h1 : s * (M - 1 + 1 / 2) = s * (M + 1 / 2) + -s := by ring
  have h2 : s * (M + 1 + 1 / 2) = s * (M + 1 / 2) + s := by ring
  rw [h1, h2, Real.cosh_add, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]
  ring

private theorem cosh_mul_le (s : ℝ) {a b : ℝ} (h : |a| ≤ |b|) : Real.cosh (s * a) ≤ Real.cosh (s * b) := by
  refine Real.cosh_le_cosh.2 ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg s)

private theorem pot_nonneg (s : ℝ) (P : Fin D → Fin 2) (x : Fin (L ^ D)) : 0 ≤ pot s P x :=
  prod_nonneg fun _ _ => (Real.cosh_pos _).le

/-- The weight of a site that differs from `x` only in the direction `i`. -/
private theorem pot_update (s : ℝ) (P : Fin D → Fin 2) (i : Fin D) (r : Fin 2) {x y : Fin (L ^ D)}
    (h : ∀ j, j ≠ i → dig y j = dig x j) : pot s (Function.update P i r) y =
      Real.cosh (s * mid r (dig y i)) * ∏ j ∈ univ.erase i, Real.cosh (s * mid (P j) (dig x j)) := by
  unfold pot
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj), h j (ne_of_mem_erase hj)]

theorem one_le_hitRate (hq : 2 ≤ q) (s : ℝ) : 1 ≤ hitRate q s := by
  have h1 := GridSpeed.four_fifths_le_coefP hq
  have h2 := Real.one_le_cosh s
  have h3 := mul_nonneg (sub_nonneg.2 h1) (Real.cosh_pos s).le
  unfold hitRate
  linarith only [h2, h3]

private theorem gate_arith {A B h h₁ h₂ W K E c₁ c₂ c r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (h12 : h ≤ h₁ + h₂) (f₁ : h₁ * W ≤ K * (c₁ * E)) (f₂ : h₂ * W ≤ K * (c₂ * E)) (hc : c₁ + c₂ = 2 * r * c) :
    (A * h + B * h₁ + B * h₂) * W ≤ (A + B) * (2 * r) * K * (c * E) := by
  have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hA) hW
  have a2 := mul_le_mul_of_nonneg_left (add_le_add f₁ f₂) (add_nonneg hA hB)
  calc (A * h + B * h₁ + B * h₂) * W ≤ (A + B) * (h₁ * W + h₂ * W) := by linarith only [a1]
    _ ≤ (A + B) * (K * (c₁ * E) + K * (c₂ * E)) := a2
    _ = (A + B) * K * E * (c₁ + c₂) := by ring
    _ = (A + B) * (2 * r) * K * (c * E) := by
      rw [hc]
      ring

/-- **The first-moment bound.** `P` and `P'` are the parities of the next layers of each direction before the first and
after the last layer; the layers act in the order of decreasing time. -/
theorem hitProb_mul_pot_le (hq : 2 ≤ q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s : ℝ) (v : Fin (L ^ D))
    (a : ℕ) {P' : Fin D → Fin 2} (hP' : ∀ i, Next σ a i (1 - P' i)) (m : ℕ) (x : Fin (L ^ D)) {P : Fin D → Fin 2}
    (hP : ∀ i, Next σ (a + m) i (1 - P i)) :
    hitProb q (slab L D σ a m) {x} v * pot s P' v ≤ hitRate q s ^ m * pot s P x := by
  have hq1 : 1 ≤ q := by omega
  have hinj : ∀ r r' : Fin 2, 1 - r = 1 - r' → r = r' := by decide
  have hr1 := one_le_hitRate hq s
  have hr0 : 0 ≤ hitRate q s := zero_le_one.trans hr1
  have hW := pot_nonneg s P' v
  induction m generalizing x P with
  | zero =>
    have hPP : P = P' := funext fun i => hinj _ _ (GridSpeed.next_unique (hP i) (hP' i))
    have h0 : slab L D σ a 0 = [] := by
      unfold slab
      rw [List.range'_zero, List.flatMap_nil]
    rw [h0, hPP, pow_zero, one_mul]
    by_cases hv : v = x
    · have h1 : hitProb q [] {x} v = 1 :=
        (suppEx_nil q fun φ : Finset (Fin (L ^ D)) → Finset (Fin (L ^ D)) => if v ∈ φ {x} then (1 : ℝ) else 0).trans
          (ite_eq_left (mem_singleton.2 hv))
      refine le_of_eq ?_
      rw [h1, one_mul, hv]
    · have h1 : hitProb q [] {x} v = 0 :=
        (suppEx_nil q fun φ : Finset (Fin (L ^ D)) → Finset (Fin (L ^ D)) => if v ∈ φ {x} then (1 : ℝ) else 0).trans
          (ite_eq_right fun h => hv (mem_singleton.1 h))
      rw [h1, zero_mul]
      exact pot_nonneg s P' x
  | succ m ih =>
    rcases hip : σ (a + m) with ⟨i, p⟩
    have hsl : slab L D σ a (m + 1) = slab L D σ a m ++ brickLayer L D i p := by
      have h := GridFront.slab_succ L σ a m
      rw [hip] at h
      exact h
    have hG : GridSpeed.IsBrick (i, p) (brickLayer L D i p) :=
      ⟨GridDBrick.brickLayer_pairwise i p, fun _ => Iff.rfl⟩
    have hPi : P i = p := hinj _ _ (GridSpeed.next_after hσ hip (hP i))
    have hP1 : ∀ j, Next σ (a + m) j (1 - Function.update P i (1 - p) j) := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, show (1 - (1 - p) : Fin 2) = p from (by decide : ∀ r : Fin 2, 1 - (1 - r) = r) p]
        exact ⟨0, hip, fun k' hk' => absurd hk' (Nat.not_lt_zero k')⟩
      · rw [Function.update_of_ne hj]
        exact GridSpeed.next_of_ne (by rw [hip]; exact Ne.symm hj) (hP j)
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∏ j ∈ univ.erase i, Real.cosh (s * mid (P j) (dig x j)) := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := by
      rw [hE]
      exact prod_nonneg fun _ _ => (Real.cosh_pos _).le
    have hpx : pot s P x = Real.cosh (s * mid p (dig x i)) * E := by
      have h := pot_update s P i (P i) (x := x) (y := x) fun _ _ => rfl
      rw [Function.update_eq_self, hPi] at h
      rw [hE]
      exact h
    -- the bound for the first `m` layers, at a site that differs from `x` only in the direction `i`
    have hy : ∀ y : Fin (L ^ D), (∀ j, j ≠ i → dig y j = dig x j) →
        hitProb q (slab L D σ a m) {y} v * pot s P' v ≤
          hitRate q s ^ m * (Real.cosh (s * mid (1 - p) (dig y i)) * E) := fun y hyx => by
      have h := ih y (P := Function.update P i (1 - p)) hP1
      rw [pot_update s P i (1 - p) hyx, ← hE] at h
      exact h
    have hp2 : ((1 - p : Fin 2) : ℕ) = 1 - p.1 := (by decide : ∀ r : Fin 2, ((1 - r : Fin 2) : ℕ) = 1 - r.1) p
    have hplt := p.2
    rcases GridSpeed.gate_or_idle hG x with ⟨e, he, hxe, e1, e2, e3⟩ | ⟨hno, hidle⟩
    · have hL : hitProb q (slab L D σ a (m + 1)) {x} v =
          coefA q * hitProb q (slab L D σ a m) {e.1.1, e.1.2} v + coefB q * hitProb q (slab L D σ a m) {e.1.1} v +
            coefB q * hitProb q (slab L D σ a m) {e.1.2} v := by
        rw [hsl, hitProb_append]
        exact suppEx_layer hxe hG.1 he fun A => hitProb q (slab L D σ a m) A v
      have h12 := hitProb_pair_le hq1 (slab L D σ a m) e.1.1 e.1.2 v
      have f1 := hy e.1.1 fun j hj => (e3 j hj).1
      have f2 := hy e.1.2 fun j hj => (e3 j hj).2
      have m1 : mid (1 - p) (dig e.1.1 i) = (dig e.1.1 i : ℝ) - 1 + 1 / 2 := mid_other (by omega)
      have m2 : mid (1 - p) (dig e.1.2 i) = (dig e.1.1 i : ℝ) + 1 + 1 / 2 := by
        rw [e2, mid_same (by omega), Nat.cast_add, Nat.cast_one]
      have m3 : mid p (dig x i) = (dig e.1.1 i : ℝ) + 1 / 2 := by
        rcases hxe with h1 | h1
        · rw [h1]
          exact mid_same e1
        · rw [h1, e2, mid_other (by omega), Nat.cast_add, Nat.cast_one]
          ring
      rw [m1] at f1
      rw [m2] at f2
      have hrate : hitRate q s = (coefA q + coefB q) * (2 * Real.cosh s) := by
        unfold hitRate
        rw [Graphical.coefP_eq]
      rw [hL, hpx, m3]
      refine (gate_arith (Graphical.coefA_nonneg hq1) (Graphical.coefB_nonneg q) hW h12 f1 f2
        (cosh_step s (dig e.1.1 i : ℝ))).trans_eq ?_
      rw [← hrate, pow_succ']
    · have hL : hitProb q (slab L D σ a (m + 1)) {x} v = hitProb q (slab L D σ a m) {x} v := by
        rw [hsl, hitProb_append]
        exact suppEx_idle hno fun A => hitProb q (slab L D σ a m) A v
      have hc : Real.cosh (s * mid (1 - p) (dig x i)) ≤ Real.cosh (s * mid p (dig x i)) := by
        refine cosh_mul_le s ?_
        rcases hidle with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have a1 : mid (1 - p) (dig x i) = 1 / 2 := by
            rw [h1, mid_same (by omega), Nat.cast_zero, zero_add]
          have a2 : mid p (dig x i) = -(1 / 2) := by
            rw [h1, mid_other (by omega), Nat.cast_zero]
            norm_num
          refine le_of_eq ?_
          rw [a1, a2, abs_neg]
        · have a1 : mid (1 - p) (dig x i) = (dig x i : ℝ) - 1 + 1 / 2 := mid_other (by omega)
          have a2 : mid p (dig x i) = (dig x i : ℝ) + 1 / 2 := mid_same h2
          have a3 : (0 : ℝ) ≤ dig x i := Nat.cast_nonneg _
          have a4 := le_abs_self ((dig x i : ℝ) + 1 / 2)
          rw [a1, a2]
          exact abs_le.2 ⟨by linarith only [a3, a4], by linarith only [a4]⟩
      have hK : 0 ≤ hitRate q s ^ m := pow_nonneg hr0 m
      have hKc : 0 ≤ hitRate q s ^ m * (Real.cosh (s * mid p (dig x i)) * E) :=
        mul_nonneg hK (mul_nonneg (Real.cosh_pos _).le hE0)
      rw [hL, hpx, pow_succ', mul_assoc]
      refine (hy x fun _ _ => rfl).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hE0) hK).trans ?_
      exact le_mul_of_one_le_left hKc hr1

/-! ## From a corner to the opposite corner -/

private theorem cosh_le_exp {x y : ℝ} (h1 : x ≤ y) (h2 : -x ≤ y) : Real.cosh x ≤ Real.exp y := by
  have e1 := Real.exp_le_exp.2 h1
  have e2 := Real.exp_le_exp.2 h2
  rw [Real.cosh_eq]
  linarith only [e1, e2]

private theorem exp_half_le_cosh {x y : ℝ} (h : y ≤ x) : Real.exp y / 2 ≤ Real.cosh x := by
  have e1 := Real.exp_le_exp.2 h
  have e2 := Real.exp_pos (-x)
  rw [Real.cosh_eq]
  linarith only [e1, e2]

private theorem mid_le (p : Fin 2) (X : ℕ) : mid p X ≤ X + 1 / 2 := by
  by_cases h : X % 2 = p.1
  · exact (mid_same h).le
  · rw [mid_other h]
    linarith only

private theorem le_mid (p : Fin 2) (X : ℕ) : (X : ℝ) - 1 / 2 ≤ mid p X := by
  by_cases h : X % 2 = p.1
  · rw [mid_same h]
    linarith only
  · rw [mid_other h]
    linarith only

private theorem exists_parity {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (a : ℕ) :
    ∃ P : Fin D → Fin 2, ∀ i, Next σ a i (1 - P i) := by
  have h : ∀ i, ∃ r : Fin 2, Next σ a i (1 - r) := fun i => by
    obtain ⟨r, hr⟩ := GridSpeed.exists_next hσ a i
    refine ⟨1 - r, ?_⟩
    rw [show (1 - (1 - r) : Fin 2) = r from (by decide : ∀ r : Fin 2, 1 - (1 - r) = r) r]
    exact hr
  choose P hP using h
  exact ⟨P, hP⟩

/-- From the corner `u` to a site `v` whose coordinates are all at least `L - 1 - J`. -/
theorem corner_hit_le (hq : 2 ≤ q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {s : ℝ} (hs : 0 ≤ s) (T J : ℕ)
    {u v : Fin (L ^ D)} (hu : ∀ i, dig u i = 0) (hv : ∀ i, L ≤ dig v i + J + 1) :
    hitProb q (brickwork L D T σ) {u} v ≤
      hitRate q s ^ T * (2 * Real.exp (s * (J + 2))) ^ D * Real.exp (-(s * D * L)) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨P, hP⟩ := exists_parity hσ (0 + T)
  obtain ⟨P', hP'⟩ := exists_parity hσ 0
  have h1 := hitProb_mul_pot_le (L := L) hq hσ s v 0 hP' T u hP
  rw [← GridFront.brickwork_eq_slab] at h1
  have hK : 0 ≤ hitRate q s ^ T := pow_nonneg (zero_le_one.trans (one_le_hitRate hq s)) T
  -- the weight at the corner
  have h2 : pot s P u ≤ Real.exp (s / 2) ^ D := by
    have h : pot s P u ≤ ∏ _i : Fin D, Real.exp (s / 2) := by
      unfold pot
      refine prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le) fun i _ => ?_
      have a1 := mul_le_mul_of_nonneg_left (mid_le (P i) (dig u i)) hs
      have a2 := mul_le_mul_of_nonneg_left (le_mid (P i) (dig u i)) hs
      rw [hu i, Nat.cast_zero] at a1 a2
      rw [hu i]
      exact cosh_le_exp (by linarith only [a1]) (by linarith only [a2])
    rwa [prod_const, card_univ, Fintype.card_fin] at h
  -- the weight at the opposite corner
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.exp (s * (L - J - 3 / 2)) / 2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    exact div_pos (Real.exp_pos _) two_pos
  have h3 : b ^ D ≤ pot s P' v := by
    have h : ∏ _i : Fin D, b ≤ pot s P' v := by
      unfold pot
      refine prod_le_prod₀ (fun _ _ => hb0.le) fun i _ => ?_
      have a1 : (L : ℝ) ≤ dig v i + J + 1 := by exact_mod_cast hv i
      have a2 := le_mid (P' i) (dig v i)
      rw [hb]
      exact exp_half_le_cosh (mul_le_mul_of_nonneg_left (by linarith only [a1, a2]) hs)
    rwa [prod_const, card_univ, Fintype.card_fin] at h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * Real.exp (s * (J + 2)) * Real.exp (-(s * L)) := ⟨_, rfl⟩
  have hcb : c * b = Real.exp (s / 2) := by
    have h : s / 2 = s * (J + 2) + -(s * L) + s * (L - J - 3 / 2) := by ring
    rw [hc, hb, h, Real.exp_add, Real.exp_add]
    ring
  have hcD : (2 * Real.exp (s * (J + 2))) ^ D * Real.exp (-(s * D * L)) = c ^ D := by
    have h : -(s * D * L) = (D : ℝ) * -(s * L) := by ring
    rw [hc, mul_pow _ (Real.exp (-(s * L))) D, h, Real.exp_nat_mul]
  rw [mul_assoc, hcD]
  refine le_of_mul_le_mul_right ?_ (pow_pos hb0 D)
  calc hitProb q (brickwork L D T σ) {u} v * b ^ D
      ≤ hitProb q (brickwork L D T σ) {u} v * pot s P' v :=
        mul_le_mul_of_nonneg_left h3 (hitProb_nonneg hq1 _ _ _)
    _ ≤ hitRate q s ^ T * pot s P u := h1
    _ ≤ hitRate q s ^ T * Real.exp (s / 2) ^ D := mul_le_mul_of_nonneg_left h2 hK
    _ = hitRate q s ^ T * c ^ D * b ^ D := by
      rw [← hcb, mul_pow, mul_assoc]

end StrongDesign.GridBounds

end
