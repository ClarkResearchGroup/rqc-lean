import Misc.Designs.Sharpenings.GridStrongAdd.Layers
import Misc.Designs.Sharpenings.GridStrongAdd.Statement

/-!
# The reach of the support, and maps between grids

`reach ε u A` is the distance from `u` that the set `A` has reached in all the directions with signs `ε` at once, and
`EM` is its mean for the support chain that starts at `u`. A map between two grids that sends each layer to the same
layer near the start gives an inequality between the two support chains (`GridSharp.suppEx_layer_le`, one layer). It is
used for shifts and reflections and for the fold of a large grid onto a small one.

## Main results

* `le_reach_iff`, `reach_comp`: the reach in two steps is at least the sum of the reaches of the steps.
* `EM_move`: far from the sides the mean reach depends only on the parities, the signs and the layers.
* `exists_unfold`: the way from a corner to the opposite corner, on a grid without sides.
-/

open Finset

noncomputable section

namespace StrongDesign.GridFront

open GridSpeed (dig cnt miss siteLag_le_of_tiles)
open GridWeak (slab box)
open GridSharp (Fits LineMate foldDigit foldMap foldMap_low fits_of_digits exists_fold suppEx_layer_le)

variable {n q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## The reach -/

/-- The distance of `u` from all sides is at least `m`. -/
def Deep (m : ℕ) (u : Fin (L ^ D)) : Prop := ∀ i, m ≤ dig u i ∧ dig u i + m < L

/-- The largest distance from `u` that `A` has reached in all the directions with signs `ε` at once. -/
def reach (ε : Fin D → ℤˣ) (u : Fin (L ^ D)) (A : Finset (Fin (L ^ D))) : ℝ :=
  ⨆ x : {x // x ∈ A}, ⨅ i : Fin D, (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x.1 i : ℝ) - dig u i)

private theorem sign_one : (((1 : ℤˣ) : ℤ) : ℝ) = 1 := by simp

private theorem sign_neg : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by simp

theorem gridReach_eq (u : Fin (L ^ D)) (A : Finset (Fin (L ^ D))) : gridReach u A = reach 1 u A := by
  unfold gridReach reach GridSpeed.dig
  refine iSup_congr fun x => iInf_congr fun i => ?_
  simp only [Pi.one_apply, Units.val_one, Int.cast_one, one_mul]

theorem le_reach_iff (hD : 1 ≤ D) {ε : Fin D → ℤˣ} {u : Fin (L ^ D)} {A : Finset (Fin (L ^ D))} (hA : A.Nonempty)
    {r : ℝ} : r ≤ reach ε u A ↔ ∃ x ∈ A, ∀ i, r ≤ (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x i : ℝ) - dig u i) := by
  have i1 : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have i2 : Nonempty {x // x ∈ A} := by
    obtain ⟨x, hx⟩ := hA
    exact ⟨⟨x, hx⟩⟩
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite
      (f := fun x : {x // x ∈ A} => ⨅ i : Fin D, (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x.1 i : ℝ) - dig u i))
    have h1 : r ≤ ⨅ i : Fin D, (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x.1 i : ℝ) - dig u i) := h.trans_eq hx.symm
    exact ⟨x.1, x.2, fun i => h1.trans (ciInf_le
      (f := fun i : Fin D => (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x.1 i : ℝ) - dig u i)) (Finite.bddBelow_range _) i)⟩
  · rintro ⟨x, hx, h⟩
    have h1 : r ≤ ⨅ i : Fin D, (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x i : ℝ) - dig u i) := le_ciInf h
    exact h1.trans (le_ciSup
      (f := fun x : {x // x ∈ A} => ⨅ i : Fin D, (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x.1 i : ℝ) - dig u i))
      (Finite.bddAbove_range _) ⟨x, hx⟩)

private theorem exists_reach (hD : 1 ≤ D) (ε : Fin D → ℤˣ) (u : Fin (L ^ D)) {A : Finset (Fin (L ^ D))}
    (hA : A.Nonempty) :
    ∃ x ∈ A, ∀ i, reach ε u A ≤ (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x i : ℝ) - dig u i) :=
  (le_reach_iff hD hA).1 (le_refl (reach ε u A))

theorem reach_mono (hD : 1 ≤ D) (ε : Fin D → ℤˣ) (u : Fin (L ^ D)) {A B : Finset (Fin (L ^ D))} (hA : A.Nonempty)
    (h : A ⊆ B) : reach ε u A ≤ reach ε u B := by
  obtain ⟨x, hx, hr⟩ := exists_reach hD ε u hA
  exact (le_reach_iff hD (hA.mono h)).2 ⟨x, h hx, hr⟩

private theorem sign_abs (e : ℤˣ) {a b m : ℕ} (h : a ≤ b + m ∧ b ≤ a + m) :
    |((e : ℤ) : ℝ) * ((a : ℝ) - b)| ≤ m := by
  have h1 : (a : ℝ) ≤ b + m := by exact_mod_cast h.1
  have h2 : (b : ℝ) ≤ a + m := by exact_mod_cast h.2
  rcases Int.units_eq_one_or e with he | he
  · rw [he, sign_one]
    exact abs_le.2 ⟨by linarith only [h2], by linarith only [h1]⟩
  · rw [he, sign_neg]
    exact abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩

theorem abs_reach_le (hD : 1 ≤ D) (ε : Fin D → ℤˣ) {u : Fin (L ^ D)} {A : Finset (Fin (L ^ D))} (hA : A.Nonempty)
    {m : ℕ} (h : ∀ x ∈ A, ∀ i, dig x i ≤ dig u i + m ∧ dig u i ≤ dig x i + m) : |reach ε u A| ≤ m := by
  obtain ⟨x, hx, hr⟩ := exists_reach hD ε u hA
  exact abs_le.2 ⟨(le_reach_iff hD hA).2 ⟨x, hx, fun i => (abs_le.1 (sign_abs (ε i) (h x hx i))).1⟩,
    (hr ⟨0, hD⟩).trans (abs_le.1 (sign_abs (ε ⟨0, hD⟩) (h x hx ⟨0, hD⟩))).2⟩

/-- The reach from `u` in two steps is at least the sum of the reaches of the steps. -/
theorem reach_comp (hD : 1 ≤ D) {ε : Fin D → ℤˣ} {φ : Finset (Fin (L ^ D)) → Finset (Fin (L ^ D))} (hφ : Monotone φ)
    {u x : Fin (L ^ D)} {A : Finset (Fin (L ^ D))} (hx : x ∈ A)
    (hr : ∀ i, reach ε u A ≤ (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x i : ℝ) - dig u i)) (hne : (φ {x}).Nonempty) :
    reach ε u A + reach ε x (φ {x}) ≤ reach ε u (φ A) := by
  obtain ⟨y, hy, hy'⟩ := exists_reach hD ε x hne
  have h1 : ({x} : Finset (Fin (L ^ D))) ⊆ A := singleton_subset_iff.2 hx
  have h2 : φ {x} ⊆ φ A := hφ h1
  have hyA : y ∈ φ A := h2 hy
  refine (le_reach_iff hD ⟨y, hyA⟩).2 ⟨y, hyA, fun i => ?_⟩
  have e : (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig y i : ℝ) - dig u i) =
      (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x i : ℝ) - dig u i) + (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig y i : ℝ) - dig x i) := by
    ring
  rw [e]
  exact add_le_add (hr i) (hy' i)

/-- Minus the reach, with a large value at the empty set, is antitone. -/
private theorem exists_antitone (hD : 1 ≤ D) (ε : Fin D → ℤˣ) (u : Fin (L ^ D)) :
    ∃ g : Finset (Fin (L ^ D)) → ℝ, Antitone g ∧ ∀ B : Finset (Fin (L ^ D)), B.Nonempty → g B = -1 * reach ε u B := by
  have hbd : ∀ B : Finset (Fin (L ^ D)), B.Nonempty → -1 * reach ε u B ≤ (L : ℝ) := fun B hB => by
    have h1 : |reach ε u B| ≤ (L : ℝ) := abs_reach_le hD ε hB fun x _ i => by
      have h2 := GridSpeed.dig_lt x i
      have h3 := GridSpeed.dig_lt u i
      exact ⟨by omega, by omega⟩
    linarith only [neg_abs_le (reach ε u B), h1]
  refine ⟨fun B => if B.Nonempty then -1 * reach ε u B else (L : ℝ), fun B B' h => ?_, fun B hB => ite_eq_left hB⟩
  show (if B'.Nonempty then -1 * reach ε u B' else (L : ℝ)) ≤ if B.Nonempty then -1 * reach ε u B else (L : ℝ)
  by_cases hB : B.Nonempty
  · have hB' : B'.Nonempty := hB.mono h
    rw [ite_eq_left hB, ite_eq_left hB']
    linarith only [reach_mono hD ε u hB h]
  · rw [ite_eq_right hB]
    by_cases hB' : B'.Nonempty
    · rw [ite_eq_left hB']
      exact hbd B' hB'
    · exact le_of_eq (ite_eq_right hB')

/-- The mean reach of the support chain of the layers `a, …, a + m - 1` from the site `u`. -/
def EM (q : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : Fin D → ℤˣ) (a m : ℕ) (u : Fin (L ^ D)) : ℝ :=
  suppEx q (slab L D σ a m) fun φ => reach ε u (φ {u})

/-! ## Many layers -/

/-- In `m` layers a site moves by at most `m` in every direction. -/
theorem near_of_cone {a m : ℕ} {φ : Finset (Fin (L ^ D)) → Finset (Fin (L ^ D))} (h : InCone σ a m φ)
    {x y : Fin (L ^ D)} (hy : y ∈ φ {x}) (i : Fin D) : dig y i ≤ dig x i + m ∧ dig x i ≤ dig y i + m := by
  obtain ⟨z, hz, h1⟩ := h {x} y hy
  rw [mem_singleton.1 hz] at h1
  have h2 := h1 i
  have h3 := cnt_le σ a m i
  exact ⟨by omega, by omega⟩

private theorem slab_head (L : ℕ) (σ : ℕ → Fin D × Fin 2) (a m : ℕ) :
    slab L D σ a (m + 1) = brickLayer L D (σ a).1 (σ a).2 ++ slab L D σ (a + 1) m := by
  unfold GridWeak.slab
  rw [List.range'_succ, List.flatMap_cons]

/-- `m` layers: `suppEx_layer_le` for each layer. The map `f` has to fit the layers only at the sites that the support
can reach before the last layer. -/
private theorem suppEx_slab_le {L' m₀ : ℕ} (hq : 1 ≤ q) (σ : ℕ → Fin D × Fin 2) (x : Fin (L' ^ D))
    (f : Fin (L' ^ D) → Fin (L ^ D))
    (hf : ∀ j p y, (∀ i, dig y i < dig x i + m₀ ∧ dig x i < dig y i + m₀) →
      Fits (brickLayer L' D j p) (brickLayer L D j p) f y) (m : ℕ) :
    ∀ a, m ≤ m₀ → ∀ g : Finset (Fin (L ^ D)) → ℝ, Antitone g →
      suppEx q (slab L' D σ a m) (fun φ => g ((φ {x}).image f)) ≤
        suppEx q (slab L D σ a m) (fun φ => g (φ {f x})) := by
  induction m with
  | zero =>
    intro a _ g _
    have e1 : slab L' D σ a 0 = [] := rfl
    have e2 : slab L D σ a 0 = [] := rfl
    simp only [e1, e2, suppEx_nil, id_eq, image_singleton, le_refl]
  | succ m ih =>
    intro a hm g hg
    have hanti : Antitone fun Z : Finset (Fin (L ^ D)) =>
        suppEx q (brickLayer L D (σ a).1 (σ a).2) fun φ => g (φ Z) := fun Z Z' hZ =>
      GridSharp.suppEx_mono_marks hq fun k => hg (suppMap_mono _ k hZ)
    have h1 : suppEx q (slab L' D σ (a + 1) m) (fun φ' =>
          suppEx q (brickLayer L' D (σ a).1 (σ a).2) fun φ => g ((φ (φ' {x})).image f)) ≤
        suppEx q (slab L' D σ (a + 1) m) (fun φ' =>
          suppEx q (brickLayer L D (σ a).1 (σ a).2) fun φ => g (φ ((φ' {x}).image f))) := by
      refine suppEx_mono_cone hq σ (a + 1) m fun φ' _ _ hφ' => ?_
      refine suppEx_layer_le hq (GridDBrick.brickLayer_pairwise (σ a).1 (σ a).2)
        (GridDBrick.brickLayer_pairwise (σ a).1 (σ a).2) f (A := φ' {x})
        (fun y hy => hf (σ a).1 (σ a).2 y fun i => ?_) (g := g) hg
      have h2 := near_of_cone hφ' hy i
      exact ⟨by omega, by omega⟩
    have h2 := ih (a + 1) (by omega) _ hanti
    rw [slab_head L' σ a m, slab_head L σ a m, suppEx_append, suppEx_append]
    exact h1.trans h2

/-! ## Shifts and reflections -/

/-- A shift by an even distance and a reflection at a bond respect the pairs of each layer, away from the sides. -/
private theorem line_move {N N' m r a a' d : ℕ} {c : ℕ → ℕ} (h1 : m ≤ a) (h2 : a + m < N)
    (h4 : a' + m < N') (h5 : d < a + m) (h6 : a < d + m)
    (hc : (a % 2 = a' % 2 ∧ ∀ X, X ≤ a + m → a ≤ X + m → c X + a = a' + X) ∨
      (a % 2 ≠ a' % 2 ∧ ∀ X, X ≤ a + m → a ≤ X + m → c X + X = a' + a)) :
    (∀ d', LineMate N r d d' → c d' = c d ∨ LineMate N' r (c d) (c d')) ∧
      ∀ w, LineMate N' r (c d) w → ∃ d', LineMate N r d d' ∧ c d' = w := by
  obtain ⟨b, rfl⟩ : ∃ b, d = b + 1 := ⟨d - 1, by omega⟩
  unfold LineMate
  rcases hc with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · have e0 := hc b (by omega) (by omega)
    have e1 := hc (b + 1) (by omega) (by omega)
    have e2 := hc (b + 1 + 1) (by omega) (by omega)
    constructor
    · rintro d' (⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩)
      · rw [b3]
        omega
      · have hd : d' = b := by omega
        rw [hd] at b1 ⊢
        omega
    · rintro w (⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩)
      · exact ⟨b + 1 + 1, Or.inl ⟨by omega, by omega, rfl⟩, by omega⟩
      · exact ⟨b, Or.inr ⟨by omega, by omega, rfl⟩, by omega⟩
  · have e0 := hc b (by omega) (by omega)
    have e1 := hc (b + 1) (by omega) (by omega)
    have e2 := hc (b + 1 + 1) (by omega) (by omega)
    constructor
    · rintro d' (⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩)
      · rw [b3]
        omega
      · have hd : d' = b := by omega
        rw [hd] at b1 ⊢
        omega
    · rintro w (⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩)
      · exact ⟨b, Or.inr ⟨by omega, by omega, rfl⟩, by omega⟩
      · exact ⟨b + 1 + 1, Or.inl ⟨by omega, by omega, rfl⟩, by omega⟩

/-- One half of `EM_move`. -/
private theorem EM_le (hq : 1 ≤ q) (hD : 1 ≤ D) (σ : ℕ → Fin D × Fin 2) {N N' m : ℕ} (a : ℕ) {u : Fin (N ^ D)}
    {u' : Fin (N' ^ D)} (hu : Deep m u) (hu' : Deep m u') (s ε : Fin D → ℤˣ)
    (hs : ∀ i, (s i = 1 → dig u i % 2 = dig u' i % 2) ∧ (s i = -1 → dig u i % 2 ≠ dig u' i % 2)) :
    EM q σ ε a m u' ≤ EM q σ (fun i => s i * ε i) a m u := by
  have hex : ∀ i, ∃ c : ℕ → ℕ, (∀ X, c X < N') ∧
      ((s i = 1 ∧ ∀ X, X ≤ dig u i + m → dig u i ≤ X + m → c X + dig u i = dig u' i + X) ∨
        (s i = -1 ∧ ∀ X, X ≤ dig u i + m → dig u i ≤ X + m → c X + X = dig u' i + dig u i)) := by
    intro i
    obtain ⟨h1, h2⟩ := hu i
    obtain ⟨h3, h4⟩ := hu' i
    rcases Int.units_eq_one_or (s i) with hsi | hsi
    · refine ⟨fun X => min (dig u' i + X - dig u i) (N' - 1), fun X => ?_, Or.inl ⟨hsi, fun X hX hX' => ?_⟩⟩
      · show min (dig u' i + X - dig u i) (N' - 1) < N'
        omega
      · show min (dig u' i + X - dig u i) (N' - 1) + dig u i = dig u' i + X
        omega
    · refine ⟨fun X => min (dig u' i + dig u i - X) (N' - 1), fun X => ?_, Or.inr ⟨hsi, fun X hX hX' => ?_⟩⟩
      · show min (dig u' i + dig u i - X) (N' - 1) < N'
        omega
      · show min (dig u' i + dig u i - X) (N' - 1) + X = dig u' i + dig u i
        omega
  choose c hc1 hc2 using hex
  obtain ⟨f, hf⟩ : ∃ f : Fin (N ^ D) → Fin (N' ^ D), ∀ x i, dig (f x) i = c i (dig x i) :=
    ⟨fun x => finFunctionFinEquiv fun i => ⟨c i (dig x i), hc1 i _⟩, fun x i => GridWeak.dg_equiv _ i⟩
  have hfit : ∀ j p y, (∀ i, dig y i < dig u i + m ∧ dig u i < dig y i + m) →
      Fits (brickLayer N D j p) (brickLayer N' D j p) f y := fun j p y hy => by
    have hl := line_move (c := c j) (r := p.1) (hu j).1 (hu j).2 (hu' j).2 (hy j).1 (hy j).2
      ((hc2 j).imp (fun h => ⟨(hs j).1 h.1, h.2⟩) fun h => ⟨(hs j).2 h.1, h.2⟩)
    exact fits_of_digits (c := c) hf hl.1 hl.2
  have hfu : f u = u' := GridWeak.dg_ext fun i => by
    have h2 : c i (dig u i) = dig u' i := by
      rcases hc2 i with ⟨-, h⟩ | ⟨-, h⟩
      · have h1 := h (dig u i) (by omega) (by omega)
        omega
      · have h1 := h (dig u i) (by omega) (by omega)
        omega
    exact (hf u i).trans h2
  obtain ⟨g, hg, hg'⟩ := exists_antitone hD ε u'
  have key := suppEx_slab_le hq σ u f hfit m a le_rfl g hg
  rw [hfu] at key
  have h1 : -1 * EM q σ (fun i => s i * ε i) a m u ≤
      suppEx q (slab N D σ a m) (fun φ => g ((φ {u}).image f)) := by
    unfold EM
    rw [← suppEx_const_mul]
    refine suppEx_mono_cone hq σ a m fun φ _ hne hφ => ?_
    have hn := hne {u} (singleton_nonempty u)
    show -1 * reach (fun i => s i * ε i) u (φ {u}) ≤ g ((φ {u}).image f)
    have h3 : reach ε u' ((φ {u}).image f) ≤ reach (fun i => s i * ε i) u (φ {u}) := by
      obtain ⟨z, hz, hr⟩ := exists_reach hD ε u' (hn.image f)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      refine (le_reach_iff hD hn).2 ⟨x, hx, fun i => (hr i).trans_eq ?_⟩
      show (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig (f x) i : ℝ) - dig u' i) =
        (((s i * ε i : ℤˣ) : ℤ) : ℝ) * ((dig x i : ℝ) - dig u i)
      obtain ⟨h4, h5⟩ := near_of_cone hφ hx i
      rw [hf x i, Units.val_mul, Int.cast_mul]
      rcases hc2 i with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have e3 : (c i (dig x i) : ℝ) + dig u i = dig u' i + dig x i := by exact_mod_cast e2 _ h4 h5
        have e4 : (c i (dig x i) : ℝ) - dig u' i = dig x i - dig u i := by linarith only [e3]
        rw [e1, sign_one, e4]
        ring
      · have e3 : (c i (dig x i) : ℝ) + dig x i = dig u' i + dig u i := by exact_mod_cast e2 _ h4 h5
        have e4 : (c i (dig x i) : ℝ) - dig u' i = -1 * ((dig x i : ℝ) - dig u i) := by linarith only [e3]
        rw [e1, sign_neg, e4]
        ring
    rw [hg' _ (hn.image f)]
    linarith only [h3]
  have h2 : suppEx q (slab N' D σ a m) (fun φ => g (φ {u'})) ≤ -1 * EM q σ ε a m u' := by
    unfold EM
    rw [← suppEx_const_mul]
    refine suppEx_mono_nested hq _ fun φ _ hne => ?_
    exact (hg' _ (hne {u'} (singleton_nonempty u'))).le
  linarith only [h1, key, h2]

/-- Shifts and reflections: far from the sides the mean reach depends only on the parities, the signs and the layers. -/
theorem EM_move (hq : 1 ≤ q) (hD : 1 ≤ D) {N N' a a' m : ℕ} {u : Fin (N ^ D)} {u' : Fin (N' ^ D)} (hu : Deep m u)
    (hu' : Deep m u') (s ε : Fin D → ℤˣ)
    (hs : ∀ i, (s i = 1 → dig u i % 2 = dig u' i % 2) ∧ (s i = -1 → dig u i % 2 ≠ dig u' i % 2))
    (hσ : ∀ k < m, σ (a + k) = σ (a' + k)) : EM q σ (fun i => s i * ε i) a m u = EM q σ ε a' m u' := by
  have hc : slab N' D σ a' m = slab N' D σ a m := slab_congr N' fun k hk => (hσ k hk).symm
  have h0 : EM q σ ε a' m u' = EM q σ ε a m u' := by
    unfold EM
    rw [hc]
  have hss : (fun i => s i * (s i * ε i)) = ε := funext fun i => by
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  have h1 : EM q σ (fun i => s i * ε i) a m u ≤ EM q σ (fun i => s i * (s i * ε i)) a m u' :=
    EM_le hq hD σ a hu' hu s (fun i => s i * ε i) fun i =>
      ⟨fun h => ((hs i).1 h).symm, fun h => ((hs i).2 h).symm⟩
  rw [hss] at h1
  rw [h0]
  exact le_antisymm h1 (EM_le hq hD σ a hu hu' s ε hs)

/-! ## The fold -/

private theorem foldDigit_corner {L K M : ℕ} (hM : M = K * L) : foldDigit L (2 * M) = 0 := by
  have h : 2 * M % (2 * L) = 0 := by
    rw [hM, show 2 * (K * L) = 2 * L * K by ring]
    exact Nat.mul_mod_right _ _
  unfold GridSharp.foldDigit
  rw [h]
  split <;> omega

/-- The fold does not increase the distance from the image `2 M` of the corner. -/
private theorem foldDigit_far {L K M X J : ℕ} (hL : 1 ≤ L) (hM : M = K * L) (h : L ≤ foldDigit L X + J) :
    L + 2 * M ≤ X + J ∨ L + X ≤ 2 * M + J := by
  obtain ⟨Q, r, hr, hX, hf⟩ : ∃ Q r, r < 2 * L ∧ X = 2 * L * Q + r ∧
      foldDigit L X = if r < L then r else 2 * L - 1 - r :=
    ⟨X / (2 * L), X % (2 * L), Nat.mod_lt _ (by omega), (Nat.div_add_mod X (2 * L)).symm, rfl⟩
  have e : 2 * L * K = 2 * M := by
    rw [hM]
    ring
  rw [hf] at h
  rcases Nat.lt_or_ge Q K with hQ | hQ
  · have h1 : 2 * L * (Q + 1) ≤ 2 * L * K := Nat.mul_le_mul_left (2 * L) hQ
    have h2 : 2 * L * (Q + 1) = 2 * L * Q + 2 * L := by ring
    rw [h2, e] at h1
    clear h2
    generalize 2 * L * Q = P at h1 hX
    refine Or.inr ?_
    split_ifs at h <;> omega
  · have h1 : 2 * L * K ≤ 2 * L * Q := Nat.mul_le_mul_left (2 * L) hQ
    rw [e] at h1
    generalize 2 * L * Q = P at h1 hX
    refine Or.inl ?_
    split_ifs at h <;> omega

/-- The indicator that `B` contains a site within `J` of the far corner. -/
private def far (J : ℕ) (B : Finset (Fin (L ^ D))) : ℝ := if ∃ x ∈ B, ∀ i, L ≤ dig x i + J then (1 : ℝ) else 0

private theorem ind_nonneg (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then (1 : ℝ) else 0 := by
  split_ifs <;> norm_num

private theorem far_anti (J : ℕ) : Antitone fun B : Finset (Fin (L ^ D)) => -1 * far J B := by
  intro B B' h
  show -1 * far J B' ≤ -1 * far J B
  have h1 : far J B ≤ far J B' := by
    unfold far
    by_cases hB : ∃ x ∈ B, ∀ i, L ≤ dig x i + J
    · have hB' : ∃ x ∈ B', ∀ i, L ≤ dig x i + J := by
        obtain ⟨x, hx, hi⟩ := hB
        exact ⟨x, h hx, hi⟩
      exact le_of_eq (by rw [ite_eq_left hB, ite_eq_left hB'])
    · rw [ite_eq_right hB]
      exact ind_nonneg _
  linarith only [h1]

private theorem suppEx_univ_sum {ι : Type*} [Fintype ι] (S : List (Edge n))
    (F : ι → (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q S (fun φ => ∑ i, F i φ) = ∑ i, suppEx q S (F i) :=
  Graphical.markEx_sum_swap q S.length fun m i => F i (Graphical.suppMap S.get m)

/-- Unfolding the grid at a corner: from the corner to the opposite corner is as hard as the same distance in one of the
`2^D` diagonal directions of a grid without sides. -/
theorem exists_unfold (hq : 1 ≤ q) (hD : 1 ≤ D) (hL : 1 ≤ L) (σ : ℕ → Fin D × Fin 2) {u : Fin (L ^ D)}
    (hu : ∀ i, dig u i = 0) (a m J : ℕ) : ∃ (N : ℕ) (x₀ : Fin (N ^ D)), Deep m x₀ ∧
    suppEx q (slab L D σ a m) (fun φ => if ∃ x ∈ φ {u}, ∀ i, L ≤ dig x i + J then (1 : ℝ) else 0) ≤
      ∑ ε : Fin D → ℤˣ, suppEx q (slab N D σ a m) fun φ =>
        if (L : ℝ) - J ≤ reach ε x₀ (φ {x₀}) then (1 : ℝ) else 0 := by
  obtain ⟨M, hM⟩ : ∃ M, M = (m + 1) * L := ⟨_, rfl⟩
  have hM1 : m + 1 ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_right (m + 1) hL
  obtain ⟨x₀, hx⟩ : ∃ x₀ : Fin ((4 * M + L) ^ D), ∀ i, dig x₀ i = 2 * M :=
    ⟨finFunctionFinEquiv fun _ => ⟨2 * M, by omega⟩, fun i => GridWeak.dg_equiv _ i⟩
  obtain ⟨f, hf1, hf2⟩ := exists_fold (R := m) hL (show 2 * m + 4 ≤ 4 * M + L by omega)
    (show (4 * M + L) % 2 = L % 2 by omega) x₀
  have hlow : foldMap L (4 * M + L) m (2 * M) = foldDigit L := foldMap_low L (by omega)
  have hf : ∀ y i, dig (f y) i = foldDigit L (dig y i) := fun y i => by
    have h : dig (f y) i = foldMap L (4 * M + L) m (dig x₀ i) (dig y i) := hf1 y i
    rw [h, hx i]
    exact congrFun hlow _
  have hfx : f x₀ = u := GridWeak.dg_ext fun i => by
    have h : dig (f x₀) i = dig u i := by rw [hf x₀ i, hx i, foldDigit_corner hM, hu i]
    exact h
  have hfit : ∀ j p y, (∀ i, dig y i < dig x₀ i + m ∧ dig x₀ i < dig y i + m) →
      Fits (brickLayer (4 * M + L) D j p) (brickLayer L D j p) f y := fun j p y hy =>
    hf2 j p y (GridWeak.mem_box.2 fun i => ⟨(hy i).1.le, (hy i).2.le⟩)
  have key : suppEx q (slab (4 * M + L) D σ a m) (fun φ => -1 * far J ((φ {x₀}).image f)) ≤
      suppEx q (slab L D σ a m) (fun φ => -1 * far J (φ {f x₀})) :=
    suppEx_slab_le hq σ x₀ f hfit m a le_rfl (fun B => -1 * far J B) (far_anti J)
  rw [suppEx_const_mul, suppEx_const_mul, hfx] at key
  have h1 : suppEx q (slab L D σ a m) (fun φ => far J (φ {u})) ≤
      suppEx q (slab (4 * M + L) D σ a m) (fun φ => far J ((φ {x₀}).image f)) := by linarith only [key]
  have h2 : suppEx q (slab (4 * M + L) D σ a m) (fun φ => far J ((φ {x₀}).image f)) ≤
      suppEx q (slab (4 * M + L) D σ a m) (fun φ =>
        ∑ ε : Fin D → ℤˣ, if (L : ℝ) - J ≤ reach ε x₀ (φ {x₀}) then (1 : ℝ) else 0) := by
    refine suppEx_mono_nested hq _ fun φ _ hne => ?_
    have hn := hne {x₀} (singleton_nonempty x₀)
    show far J ((φ {x₀}).image f) ≤ ∑ ε : Fin D → ℤˣ, if (L : ℝ) - J ≤ reach ε x₀ (φ {x₀}) then (1 : ℝ) else 0
    unfold far
    by_cases h : ∃ x ∈ (φ {x₀}).image f, ∀ i, L ≤ dig x i + J
    · rw [ite_eq_left h]
      obtain ⟨z, hz, hzL⟩ := h
      obtain ⟨x, hx1, rfl⟩ := mem_image.1 hz
      have hs : ∀ i, ∃ e : ℤˣ, (L : ℝ) - J ≤ ((e : ℤ) : ℝ) * ((dig x i : ℝ) - dig x₀ i) := by
        intro i
        have h3 : (dig x₀ i : ℝ) = 2 * M := by exact_mod_cast hx i
        have h4 := hzL i
        rw [hf x i] at h4
        rcases foldDigit_far hL hM h4 with h5 | h5
        · have h6 : (L : ℝ) + 2 * M ≤ dig x i + J := by exact_mod_cast h5
          refine ⟨1, ?_⟩
          rw [sign_one, h3]
          linarith only [h6]
        · have h6 : (L : ℝ) + dig x i ≤ 2 * M + J := by exact_mod_cast h5
          refine ⟨-1, ?_⟩
          rw [sign_neg, h3]
          linarith only [h6]
      choose ε hε using hs
      have h5 : (if (L : ℝ) - J ≤ reach ε x₀ (φ {x₀}) then (1 : ℝ) else 0) = 1 :=
        ite_eq_left ((le_reach_iff hD hn).2 ⟨x, hx1, hε⟩)
      have h6 := single_le_sum
        (f := fun ε : Fin D → ℤˣ => if (L : ℝ) - J ≤ reach ε x₀ (φ {x₀}) then (1 : ℝ) else 0)
        (fun _ _ => ind_nonneg _) (mem_univ ε)
      exact h5.symm.trans_le h6
    · rw [ite_eq_right h]
      exact sum_nonneg fun _ _ => ind_nonneg _
  have h3 := suppEx_univ_sum (q := q) (slab (4 * M + L) D σ a m)
    fun (ε : Fin D → ℤˣ) φ => if (L : ℝ) - J ≤ reach ε x₀ (φ {x₀}) then (1 : ℝ) else 0
  refine ⟨4 * M + L, x₀, fun i => ?_, (h1.trans h2).trans_eq h3⟩
  rw [hx i]
  exact ⟨by omega, by omega⟩

end StrongDesign.GridFront

end
