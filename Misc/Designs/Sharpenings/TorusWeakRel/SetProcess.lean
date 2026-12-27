import Misc.Designs.Sharpenings.TorusWeakRel.Statement

/-!
# The set process of a list of layers

A layer is a map `p` that sends every site to its partner. It acts on functions of a finite set of sites by
`StrongKDesign.layerStep c p`; `run c ps` is the action of the layers `ps`, on any set of sites.

* `run_mono`, `run_mul`, `run_add`, `run_append`, `run_empty`: `run` is linear, monotone and multiplicative.
* `run_one_le`, `run_ne_append_le`: the total weight never grows if `2 c ≤ 1`.
* `run_pow_card`: for `c = q/(q² + 1)` the function `q ^ (-|A|)` is preserved. `weight_le_excess`: the weight of the
  nonempty sets is at most twice the excess of the total weight over `q ^ (-|A|)`.
* `run_union`: sets that do not meet within the layers are independent.
* `run_image`: transport along a map that is injective on the sites reached.
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open StrongKDesign (layerStep)

section SetProcess

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- The layers `ps`, the first one acts on the set first. -/
def run (c : ℝ) (ps : List (V → V)) (f : Finset V → ℝ) : Finset V → ℝ := ps.foldr (layerStep c) f

/-- The indicator of the nonempty sets. -/
def ne (A : Finset V) : ℝ := if A = ∅ then 0 else 1

/-- The sites of `A` whose partner is not in `A`. -/
def cf (p : V → V) (A : Finset V) : Finset V := A.filter fun x => p x ∉ A

theorem step_eq (c : ℝ) (p : V → V) (f : Finset V → ℝ) (A : Finset V) :
    layerStep c p f A = c ^ (cf p A).card * ∑ S ∈ (cf p A).powerset, f ((A \ cf p A) ∪ S ∪ S.image p) := rfl

/-- `p` exchanges the ends of gates that cover all sites. -/
def Pairing (p : V → V) : Prop := (∀ x, p (p x) = x) ∧ ∀ x, p x ≠ x

/-! ## One layer -/

/-- The set after the layer, if the gates at `S` keep both ends and the other gates in conflict lose both. -/
private def upd (p : V → V) (A S : Finset V) : Finset V := (A \ cf p A) ∪ S ∪ S.image p

private theorem step_upd (c : ℝ) (p : V → V) (f : Finset V → ℝ) (A : Finset V) :
    layerStep c p f A = c ^ (cf p A).card * ∑ S ∈ (cf p A).powerset, f (upd p A S) := rfl

theorem mem_cf {p : V → V} {A : Finset V} {x : V} : x ∈ cf p A ↔ x ∈ A ∧ p x ∉ A := mem_filter

private theorem mem_upd {p : V → V} {A S : Finset V} {x : V} :
    x ∈ upd p A S ↔ (x ∈ A ∧ p x ∈ A) ∨ x ∈ S ∨ x ∈ S.image p := by
  simp only [upd, cf, mem_union, mem_sdiff, mem_filter]
  tauto

/-- The new set consists of sites of `A` and their partners. -/
private theorem of_mem_upd {p : V → V} {A S : Finset V} {P : V → Prop} (hA : ∀ x ∈ A, P x ∧ P (p x))
    (hS : S ⊆ cf p A) : ∀ x ∈ upd p A S, P x := fun x hx => by
  rcases mem_upd.1 hx with ⟨h1, _⟩ | h1 | h1
  · exact (hA x h1).1
  · exact (hA x (mem_cf.1 (hS h1)).1).1
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
    exact (hA y (mem_cf.1 (hS hy)).1).2

private theorem step_mono {c : ℝ} (hc : 0 ≤ c) (p : V → V) {f g : Finset V → ℝ} (h : ∀ A, f A ≤ g A)
    (A : Finset V) : layerStep c p f A ≤ layerStep c p g A := by
  rw [step_upd, step_upd]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => h _) (pow_nonneg hc _)

private theorem step_mul (c : ℝ) (p : V → V) (b : ℝ) (f : Finset V → ℝ) (A : Finset V) :
    layerStep c p (fun B => b * f B) A = b * layerStep c p f A := by
  rw [step_upd, step_upd, ← mul_sum]
  exact mul_left_comm _ _ _

private theorem step_add (c : ℝ) (p : V → V) (f g : Finset V → ℝ) (A : Finset V) :
    layerStep c p (fun B => f B + g B) A = layerStep c p f A + layerStep c p g A := by
  rw [step_upd, step_upd, step_upd, sum_add_distrib, mul_add]

private theorem step_empty (c : ℝ) (p : V → V) (f : Finset V → ℝ) : layerStep c p f ∅ = f ∅ := by
  have h : cf p (∅ : Finset V) = ∅ := by simp [cf]
  rw [step_eq, h]
  simp

/-! ## Linearity and monotonicity -/

private theorem run_cons (c : ℝ) (p : V → V) (ps : List (V → V)) (f : Finset V → ℝ) :
    run c (p :: ps) f = layerStep c p (run c ps f) := rfl

theorem run_append (c : ℝ) (ps qs : List (V → V)) (f : Finset V → ℝ) :
    run c (ps ++ qs) f = run c ps (run c qs f) := by
  unfold run
  rw [List.foldr_append]

theorem run_mono {c : ℝ} (hc : 0 ≤ c) (ps : List (V → V)) {f g : Finset V → ℝ} (h : ∀ A, f A ≤ g A) (A : Finset V) :
    run c ps f A ≤ run c ps g A := by
  induction ps generalizing A with
  | nil => exact h A
  | cons p ps ih =>
    rw [run_cons, run_cons]
    exact step_mono hc p ih A

theorem run_mul (c : ℝ) (ps : List (V → V)) (b : ℝ) (f : Finset V → ℝ) (A : Finset V) :
    run c ps (fun B => b * f B) A = b * run c ps f A := by
  induction ps generalizing A with
  | nil => rfl
  | cons p ps ih =>
    have h : run c ps (fun B => b * f B) = fun B => b * run c ps f B := funext ih
    rw [run_cons, run_cons, h]
    exact step_mul c p b (run c ps f) A

theorem run_add (c : ℝ) (ps : List (V → V)) (f g : Finset V → ℝ) (A : Finset V) :
    run c ps (fun B => f B + g B) A = run c ps f A + run c ps g A := by
  induction ps generalizing A with
  | nil => rfl
  | cons p ps ih =>
    have h : run c ps (fun B => f B + g B) = fun B => run c ps f B + run c ps g B := funext ih
    rw [run_cons, run_cons, run_cons, h]
    exact step_add c p (run c ps f) (run c ps g) A

theorem run_empty (c : ℝ) (ps : List (V → V)) (f : Finset V → ℝ) : run c ps f ∅ = f ∅ := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [run_cons, step_empty]
    exact ih

/-! ## The total weight -/

theorem step_one (c : ℝ) (p : V → V) (A : Finset V) : layerStep c p (fun _ => 1) A = (2 * c) ^ (cf p A).card := by
  rw [step_upd, sum_const, card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 : ℝ) c,
    mul_pow]

/-- The weight never grows. -/
theorem run_one_le {c : ℝ} (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (ps : List (V → V)) (A : Finset V) :
    run c ps (fun _ => 1) A ≤ 1 := by
  induction ps generalizing A with
  | nil => exact le_refl (1 : ℝ)
  | cons p ps ih =>
    rw [run_cons]
    have h1 : layerStep c p (run c ps fun _ => 1) A ≤ layerStep c p (fun _ => 1) A :=
      step_mono hc p (g := fun _ => 1) ih A
    exact (h1.trans_eq (step_one c p A)).trans (pow_le_one₀ (mul_nonneg zero_le_two hc) h2)

private theorem ne_empty_eq : ne (∅ : Finset V) = 0 := ite_eq_left rfl

private theorem ne_eq_one {A : Finset V} (h : A ≠ ∅) : ne A = 1 := ite_eq_right h

theorem ne_nonneg (A : Finset V) : 0 ≤ ne A := by
  by_cases h : A = ∅
  · rw [h]
    exact ne_empty_eq.ge
  · rw [ne_eq_one h]
    exact zero_le_one

theorem ne_le_one (A : Finset V) : ne A ≤ 1 := by
  by_cases h : A = ∅
  · rw [h]
    exact ne_empty_eq.trans_le zero_le_one
  · exact (ne_eq_one h).le

theorem run_nonneg {c : ℝ} (hc : 0 ≤ c) (ps : List (V → V)) {f : Finset V → ℝ} (h : ∀ A, 0 ≤ f A) (A : Finset V) :
    0 ≤ run c ps f A := by
  induction ps generalizing A with
  | nil => exact h A
  | cons p ps ih =>
    rw [run_cons, step_upd]
    exact mul_nonneg (pow_nonneg hc _) (sum_nonneg fun S _ => ih _)

theorem run_ne_le {c : ℝ} (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (ps : List (V → V)) (A : Finset V) :
    run c ps ne A ≤ ne A := by
  by_cases h : A = ∅
  · rw [h]
    exact (run_empty c ps ne).le
  · have h1 : run c ps ne A ≤ run c ps (fun _ => 1) A := run_mono hc ps (g := fun _ => 1) ne_le_one A
    exact (h1.trans (run_one_le hc h2 ps A)).trans_eq (ne_eq_one h).symm

theorem run_ne_append_le {c : ℝ} (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (ps qs : List (V → V)) (A : Finset V) :
    run c (ps ++ qs) ne A ≤ run c ps ne A := by
  rw [run_append]
  exact run_mono hc ps (run_ne_le hc h2 qs) A

theorem run_ne_mul_le {c β : ℝ} (hc : 0 ≤ c) (ps qs : List (V → V)) (h : ∀ B, run c qs ne B ≤ β) (A : Finset V) :
    run c (ps ++ qs) ne A ≤ β * run c ps ne A := by
  have h1 : ∀ B : Finset V, run c qs ne B ≤ β * ne B := fun B => by
    by_cases hB : B = ∅
    · have h2 : run c qs ne (∅ : Finset V) = β * ne (∅ : Finset V) := by
        rw [run_empty, ne_empty_eq, mul_zero]
      rw [hB]
      exact h2.le
    · have h2 : β = β * ne B := by rw [ne_eq_one hB, mul_one]
      exact (h B).trans_eq h2
  rw [run_append]
  exact (run_mono hc ps (g := fun B => β * ne B) h1 A).trans_eq (run_mul c ps β ne A)

/-! ## The preserved function -/

private theorem step_pow_card {q s : ℝ} (hs : q * s = 1) {p : V → V} (hp : Pairing p) (A : Finset V) :
    layerStep (q / (q ^ 2 + 1)) p (fun B => s ^ B.card) A = s ^ A.card := by
  have hinj : Function.Injective p := fun x y h => ((hp.1 x).symm.trans (congrArg p h)).trans (hp.1 y)
  obtain ⟨C, hC⟩ : ∃ C, C = cf p A := ⟨_, rfl⟩
  have hCA : C ⊆ A := by
    rw [hC]
    exact filter_subset _ _
  have hcard : ∀ S ∈ C.powerset, s ^ ((A \ C) ∪ S ∪ S.image p).card =
      s ^ (A \ C).card * ((s ^ 2) ^ S.card * 1 ^ (C.card - S.card)) := by
    intro S hS
    have hSC : S ⊆ C := mem_powerset.1 hS
    have d1 : Disjoint (A \ C) S := disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (hSC hx')
    have d2 : Disjoint ((A \ C) ∪ S) (S.image p) := disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
      have h1 : y ∈ cf p A := by
        rw [← hC]
        exact hSC hy
      exact (mem_cf.1 h1).2 ((mem_union.1 hx).elim (fun h => (mem_sdiff.1 h).1) fun h => hCA (hSC h))
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, card_image_of_injective S hinj, one_pow]
    ring
  have hsum : ∑ S ∈ C.powerset, s ^ ((A \ C) ∪ S ∪ S.image p).card = s ^ (A \ C).card * (s ^ 2 + 1) ^ C.card := by
    rw [sum_congr rfl hcard, ← mul_sum, sum_pow_mul_eq_add_pow]
  have hq0 : q ^ 2 + 1 ≠ 0 := by positivity
  have hc : q / (q ^ 2 + 1) * (s ^ 2 + 1) = s := by
    rw [div_mul_eq_mul_div, div_eq_iff hq0]
    linear_combination (s - q) * hs
  rw [step_eq, ← hC, hsum, mul_left_comm, ← mul_pow, hc, ← pow_add, card_sdiff_add_card_eq_card hCA]

private theorem run_pow_aux {q s : ℝ} (hs : q * s = 1) : ∀ ps : List (V → V), (∀ p ∈ ps, Pairing p) →
    ∀ A : Finset V, run (q / (q ^ 2 + 1)) ps (fun B => s ^ B.card) A = s ^ A.card
  | [], _, _ => rfl
  | p :: ps, hp, A => by
    have h : run (q / (q ^ 2 + 1)) ps (fun B => s ^ B.card) = fun B => s ^ B.card :=
      funext (run_pow_aux hs ps fun p' h' => hp p' (List.mem_cons_of_mem _ h'))
    rw [run_cons, h]
    exact step_pow_card hs (hp p List.mem_cons_self) A

/-- The function `q ^ (-|A|)` is preserved. -/
theorem run_pow_card {q : ℝ} (hq : 1 < q) (ps : List (V → V)) (hp : ∀ p ∈ ps, Pairing p) (A : Finset V) :
    run (q / (q ^ 2 + 1)) ps (fun B => q⁻¹ ^ B.card) A = q⁻¹ ^ A.card :=
  run_pow_aux (mul_inv_cancel₀ (zero_lt_one.trans hq).ne') ps hp A

theorem weight_le_excess {q : ℝ} (hq : 2 ≤ q) (ps : List (V → V)) (hp : ∀ p ∈ ps, Pairing p) (A : Finset V) :
    q⁻¹ ^ A.card + 1 / 2 * run (q / (q ^ 2 + 1)) ps ne A ≤ run (q / (q ^ 2 + 1)) ps (fun _ => 1) A := by
  have hq0 : 0 < q := by linarith only [hq]
  have hq1 : 1 < q := by linarith only [hq]
  have hc : 0 ≤ q / (q ^ 2 + 1) := div_nonneg hq0.le (by positivity)
  have hi0 : 0 ≤ q⁻¹ := (inv_pos.2 hq0).le
  have hi : q⁻¹ ≤ 1 / 2 := (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq).trans_eq (by norm_num)
  have h : ∀ B : Finset V, q⁻¹ ^ B.card + 1 / 2 * ne B ≤ 1 := fun B => by
    by_cases hB : B = ∅
    · have h1 : q⁻¹ ^ (∅ : Finset V).card + 1 / 2 * ne (∅ : Finset V) = 1 := by
        rw [card_empty, pow_zero, ne_empty_eq, mul_zero, add_zero]
      rw [hB]
      exact h1.le
    · have h1 : 1 ≤ B.card := card_pos.2 (nonempty_iff_ne_empty.2 hB)
      have h2 : q⁻¹ ^ B.card ≤ q⁻¹ ^ 1 := pow_le_pow_of_le_one hi0 (by linarith only [hi]) h1
      rw [pow_one] at h2
      rw [ne_eq_one hB]
      linarith only [h2, hi]
  have e1 : run (q / (q ^ 2 + 1)) ps (fun B => q⁻¹ ^ B.card + 1 / 2 * ne B) A =
      run (q / (q ^ 2 + 1)) ps (fun B => q⁻¹ ^ B.card) A + run (q / (q ^ 2 + 1)) ps (fun B => 1 / 2 * ne B) A :=
    run_add _ ps (fun B => q⁻¹ ^ B.card) (fun B => 1 / 2 * ne B) A
  have e2 : run (q / (q ^ 2 + 1)) ps (fun B => 1 / 2 * ne B) A = 1 / 2 * run (q / (q ^ 2 + 1)) ps ne A :=
    run_mul _ ps (1 / 2) ne A
  have e3 : run (q / (q ^ 2 + 1)) ps (fun B => q⁻¹ ^ B.card + 1 / 2 * ne B) A ≤
      run (q / (q ^ 2 + 1)) ps (fun _ => 1) A :=
    run_mono hc ps (f := fun B => q⁻¹ ^ B.card + 1 / 2 * ne B) (g := fun _ => 1) h A
  rw [e1, e2, run_pow_card hq1 ps hp A] at e3
  exact e3

/-! ## Independence -/

/-- `U t` contains everything that `U 0` reaches in `t` layers. -/
def Reach (ps : List (V → V)) (U : ℕ → Set V) : Prop :=
  ∀ (t : ℕ) (ht : t < ps.length), ∀ x ∈ U t, x ∈ U (t + 1) ∧ ps[t] x ∈ U (t + 1)

omit [DecidableEq V] in
private theorem reach_tail {p : V → V} {ps : List (V → V)} {U : ℕ → Set V} (h : Reach (p :: ps) U) :
    Reach ps fun t => U (t + 1) := by
  intro t ht x hx
  exact h (t + 1) (Nat.succ_lt_succ ht) x hx

omit [DecidableEq V] in
private theorem reach_head {p : V → V} {ps : List (V → V)} {U : ℕ → Set V} (h : Reach (p :: ps) U) {x : V}
    (hx : x ∈ U 0) : x ∈ U (0 + 1) ∧ p x ∈ U (0 + 1) :=
  h 0 (Nat.zero_lt_succ ps.length) x hx

omit [DecidableEq V] in
private theorem reach_last : ∀ (ps : List (V → V)) (U : ℕ → Set V), Reach ps U → ∀ x ∈ U 0, x ∈ U ps.length
  | [], _, _, _, hx => hx
  | _ :: ps, U, h, x, hx => reach_last ps (fun t => U (t + 1)) (reach_tail h) x (reach_head h hx).1

/-- The subsets of a disjoint union. -/
private theorem sum_powerset_union {C E : Finset V} : (∀ x ∈ C, x ∉ E) → ∀ F : Finset V → ℝ,
    ∑ S ∈ (C ∪ E).powerset, F S = ∑ S ∈ C.powerset, ∑ S' ∈ E.powerset, F (S ∪ S') := by
  induction C using Finset.induction_on with
  | empty =>
    intro _ F
    rw [empty_union, powerset_empty, sum_singleton]
    exact sum_congr rfl fun S _ => by rw [empty_union]
  | insert a C ha ih =>
    intro h F
    have ha' : a ∉ C ∪ E := fun h' => (mem_union.1 h').elim ha (h a (mem_insert_self a C))
    have hC : ∀ x ∈ C, x ∉ E := fun x hx => h x (mem_insert_of_mem hx)
    have e : ∑ S ∈ (C ∪ E).powerset, F (insert a S) =
        ∑ S ∈ C.powerset, ∑ S' ∈ E.powerset, F (insert a S ∪ S') := by
      refine (ih hC fun S => F (insert a S)).trans (sum_congr rfl fun S _ => sum_congr rfl fun S' _ => ?_)
      rw [insert_union]
    rw [insert_union, sum_powerset_insert ha', ih hC F, e, sum_powerset_insert ha]

private theorem step_union (c : ℝ) {p : V → V} {A B : Finset V} (hA : ∀ x ∈ A, x ∉ B ∧ p x ∉ B)
    (hB : ∀ x ∈ B, x ∉ A ∧ p x ∉ A) {f g h : Finset V → ℝ}
    (hf : ∀ S ⊆ cf p A, ∀ S' ⊆ cf p B, f (upd p A S ∪ upd p B S') = g (upd p A S) * h (upd p B S')) :
    layerStep c p f (A ∪ B) = layerStep c p g A * layerStep c p h B := by
  have hC : cf p (A ∪ B) = cf p A ∪ cf p B := by
    ext x
    have h1 := hA x
    have h2 := hB x
    simp only [mem_cf, mem_union]
    tauto
  have hd : ∀ x ∈ cf p A, x ∉ cf p B := fun x hx hx' => (hA x (mem_cf.1 hx).1).1 (mem_cf.1 hx').1
  have hd' : Disjoint (cf p A) (cf p B) := disjoint_left.2 fun x hx => hd x hx
  have hU : ∀ S S' : Finset V, upd p (A ∪ B) (S ∪ S') = upd p A S ∪ upd p B S' := by
    intro S S'
    ext x
    have h1 := hA x
    have h2 := hB x
    simp only [mem_upd, image_union, mem_union]
    constructor
    · rintro (⟨ha | hb, ha' | hb'⟩ | (hs | hs) | (hi | hi))
      · exact Or.inl (Or.inl ⟨ha, ha'⟩)
      · exact absurd hb' (h1 ha).2
      · exact absurd ha' (h2 hb).2
      · exact Or.inr (Or.inl ⟨hb, hb'⟩)
      · exact Or.inl (Or.inr (Or.inl hs))
      · exact Or.inr (Or.inr (Or.inl hs))
      · exact Or.inl (Or.inr (Or.inr hi))
      · exact Or.inr (Or.inr (Or.inr hi))
    · rintro ((⟨ha, ha'⟩ | hs | hi) | (⟨hb, hb'⟩ | hs | hi))
      · exact Or.inl ⟨Or.inl ha, Or.inl ha'⟩
      · exact Or.inr (Or.inl (Or.inl hs))
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inl ⟨Or.inr hb, Or.inr hb'⟩
      · exact Or.inr (Or.inl (Or.inr hs))
      · exact Or.inr (Or.inr (Or.inr hi))
  have hs : ∑ S ∈ (cf p A).powerset, ∑ S' ∈ (cf p B).powerset, f (upd p (A ∪ B) (S ∪ S')) =
      (∑ S ∈ (cf p A).powerset, g (upd p A S)) * ∑ S' ∈ (cf p B).powerset, h (upd p B S') := by
    rw [sum_mul_sum]
    refine sum_congr rfl fun S hS => sum_congr rfl fun S' hS' => ?_
    rw [hU]
    exact hf S (mem_powerset.1 hS) S' (mem_powerset.1 hS')
  rw [step_upd c p f, step_upd c p g, step_upd c p h, hC, card_union_of_disjoint hd', sum_powerset_union hd,
    hs, pow_add]
  ring

private theorem run_union_aux {c : ℝ} {f g h : Finset V → ℝ} : ∀ (ps : List (V → V)) (U Z : ℕ → Set V),
    Reach ps U → Reach ps Z → (∀ x ∈ U ps.length, x ∉ Z ps.length) →
    (∀ X Y : Finset V, (∀ x ∈ X, x ∈ U ps.length) → (∀ x ∈ Y, x ∈ Z ps.length) → f (X ∪ Y) = g X * h Y) →
    ∀ A B : Finset V, (∀ x ∈ A, x ∈ U 0) → (∀ x ∈ B, x ∈ Z 0) → run c ps f (A ∪ B) = run c ps g A * run c ps h B
  | [], _, _, _, _, _, hf, A, B, hA, hB => hf A B hA hB
  | p :: ps, U, Z, hU, hZ, hd, hf, A, B, hA, hB => by
    have hA1 : ∀ x ∈ A, x ∈ U (0 + 1) ∧ p x ∈ U (0 + 1) := fun x hx => reach_head hU (hA x hx)
    have hB1 : ∀ x ∈ B, x ∈ Z (0 + 1) ∧ p x ∈ Z (0 + 1) := fun x hx => reach_head hZ (hB x hx)
    have hdis : ∀ x, x ∈ U (0 + 1) → x ∈ Z (0 + 1) → False := fun x hx hz =>
      hd x (reach_last ps (fun t => U (t + 1)) (reach_tail hU) x hx)
        (reach_last ps (fun t => Z (t + 1)) (reach_tail hZ) x hz)
    have hrec : ∀ X Y : Finset V, (∀ x ∈ X, x ∈ U (0 + 1)) → (∀ x ∈ Y, x ∈ Z (0 + 1)) →
        run c ps f (X ∪ Y) = run c ps g X * run c ps h Y :=
      run_union_aux ps (fun t => U (t + 1)) (fun t => Z (t + 1)) (reach_tail hU) (reach_tail hZ) hd hf
    rw [run_cons, run_cons, run_cons]
    refine step_union c (fun x hx => ⟨fun h1 => ?_, fun h1 => ?_⟩) (fun x hx => ⟨fun h1 => ?_, fun h1 => ?_⟩)
      fun S hS S' hS' => ?_
    · exact hdis x (hA1 x hx).1 (hB1 x h1).1
    · exact hdis (p x) (hA1 x hx).2 (hB1 (p x) h1).1
    · exact hdis x (hA1 x h1).1 (hB1 x hx).1
    · exact hdis (p x) (hA1 (p x) h1).1 (hB1 x hx).2
    · exact hrec _ _ (of_mem_upd (P := fun x => x ∈ U (0 + 1)) hA1 hS)
        (of_mem_upd (P := fun x => x ∈ Z (0 + 1)) hB1 hS')

/-- Sets that do not meet within the layers `ps` are independent. -/
theorem run_union {c : ℝ} (ps : List (V → V)) (U Z : ℕ → Set V) (hU : Reach ps U) (hZ : Reach ps Z)
    (hd : Disjoint (U ps.length) (Z ps.length)) {f g h : Finset V → ℝ}
    (hf : ∀ X Y : Finset V, ↑X ⊆ U ps.length → ↑Y ⊆ Z ps.length → f (X ∪ Y) = g X * h Y) {A B : Finset V}
    (hA : ↑A ⊆ U 0) (hB : ↑B ⊆ Z 0) : run c ps f (A ∪ B) = run c ps g A * run c ps h B :=
  run_union_aux ps U Z hU hZ (fun _ hx hz => Set.disjoint_left.1 hd hx hz)
    (fun X Y hX hY => hf X Y (fun x hx => hX x (Finset.mem_coe.1 hx)) fun x hx => hY x (Finset.mem_coe.1 hx)) A B
    (fun _ hx => hA (Finset.mem_coe.2 hx)) fun _ hx => hB (Finset.mem_coe.2 hx)

/-! ## Transport -/

private theorem sum_powerset_image (φ : V → W) {C : Finset V} : (∀ x ∈ C, ∀ y ∈ C, φ x = φ y → x = y) →
    ∀ F : Finset W → ℝ, ∑ T ∈ (C.image φ).powerset, F T = ∑ S ∈ C.powerset, F (S.image φ) := by
  induction C using Finset.induction_on with
  | empty =>
    intro _ F
    simp
  | insert a C ha ih =>
    intro h F
    have hC : ∀ x ∈ C, ∀ y ∈ C, φ x = φ y → x = y := fun x hx y hy =>
      h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have ha' : φ a ∉ C.image φ := fun h' => by
      obtain ⟨y, hy, e⟩ := mem_image.1 h'
      have h1 : y = a := h y (mem_insert_of_mem hy) a (mem_insert_self a C) e
      rw [h1] at hy
      exact ha hy
    have e : ∑ T ∈ (C.image φ).powerset, F (insert (φ a) T) = ∑ S ∈ C.powerset, F ((insert a S).image φ) := by
      refine (ih hC fun T => F (insert (φ a) T)).trans (sum_congr rfl fun S _ => ?_)
      rw [image_insert]
    rw [image_insert, sum_powerset_insert ha', ih hC F, e, sum_powerset_insert ha]

private theorem step_image (c : ℝ) {φ : V → W} {p : V → V} {p' : W → W} {P : V → Prop}
    (hinj : ∀ x y, P x → P y → φ x = φ y → x = y) {A : Finset V} (hA : ∀ x ∈ A, P x ∧ P (p x))
    (hφ : ∀ x ∈ A, φ (p x) = p' (φ x)) {f : Finset W → ℝ} {g : Finset V → ℝ}
    (hf : ∀ S ⊆ cf p A, f ((upd p A S).image φ) = g (upd p A S)) :
    layerStep c p' f (A.image φ) = layerStep c p g A := by
  have hk : ∀ x ∈ A, (p' (φ x) ∈ A.image φ ↔ p x ∈ A) := fun x hx => by
    rw [← hφ x hx]
    refine ⟨fun h => ?_, fun h => mem_image_of_mem φ h⟩
    obtain ⟨y, hy, e⟩ := mem_image.1 h
    rw [← hinj y (p x) (hA y hy).1 (hA x hx).2 e]
    exact hy
  have hC : cf p' (A.image φ) = (cf p A).image φ := by
    ext w
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := mem_cf.1 h
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
      exact mem_image_of_mem φ (mem_cf.2 ⟨hx, fun h3 => h2 ((hk x hx).2 h3)⟩)
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      obtain ⟨h1, h2⟩ := mem_cf.1 hx
      exact mem_cf.2 ⟨mem_image_of_mem φ h1, fun h3 => h2 ((hk x h1).1 h3)⟩
  have hU : ∀ S ⊆ cf p A, upd p' (A.image φ) (S.image φ) = (upd p A S).image φ := by
    intro S hS
    ext w
    constructor
    · intro h
      rcases mem_upd.1 h with ⟨h1, h2⟩ | h1 | h1
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
        exact mem_image_of_mem φ (mem_upd.2 (Or.inl ⟨hx, (hk x hx).1 h2⟩))
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
        exact mem_image_of_mem φ (mem_upd.2 (Or.inr (Or.inl hx)))
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
        rw [← hφ x (mem_cf.1 (hS hx)).1]
        exact mem_image_of_mem φ (mem_upd.2 (Or.inr (Or.inr (mem_image_of_mem p hx))))
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      rcases mem_upd.1 hx with ⟨h1, h2⟩ | h1 | h1
      · exact mem_upd.2 (Or.inl ⟨mem_image_of_mem φ h1, (hk x h1).2 h2⟩)
      · exact mem_upd.2 (Or.inr (Or.inl (mem_image_of_mem φ h1)))
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
        rw [hφ y (mem_cf.1 (hS hy)).1]
        exact mem_upd.2 (Or.inr (Or.inr (mem_image_of_mem p' (mem_image_of_mem φ hy))))
  have hi : ∀ x ∈ cf p A, ∀ y ∈ cf p A, φ x = φ y → x = y := fun x hx y hy =>
    hinj x y (hA x (mem_cf.1 hx).1).1 (hA y (mem_cf.1 hy).1).1
  have hcard : ((cf p A).image φ).card = (cf p A).card :=
    card_image_of_injOn fun x hx y hy e => hi x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) e
  rw [step_upd c p' f, step_upd c p g, hC, hcard, sum_powerset_image φ hi]
  refine congrArg (fun t : ℝ => c ^ (cf p A).card * t) (sum_congr rfl fun S hS => ?_)
  rw [hU S (mem_powerset.1 hS)]
  exact hf S (mem_powerset.1 hS)

private theorem run_image_aux {c : ℝ} (φ : V → W) (f : Finset W → ℝ) : ∀ (ps : List (V → V)) (ps' : List (W → W)),
    ps.length = ps'.length → ∀ U : ℕ → Set V, Reach ps U →
    (∀ x y, x ∈ U ps.length → y ∈ U ps.length → φ x = φ y → x = y) →
    (∀ (t : ℕ) (ht : t < ps.length) (ht' : t < ps'.length), ∀ x ∈ U t, φ (ps[t] x) = ps'[t] (φ x)) →
    ∀ A : Finset V, (∀ x ∈ A, x ∈ U 0) → run c ps' f (A.image φ) = run c ps (fun B => f (B.image φ)) A
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _, _, _, _ => by
    rw [List.length_nil, List.length_cons] at hl
    omega
  | _ :: _, [], hl, _, _, _, _, _, _ => by
    rw [List.length_nil, List.length_cons] at hl
    omega
  | p :: ps, p' :: ps', hl, U, hU, hinj, hφ, A, hA => by
    have hl' : ps.length = ps'.length := by
      rw [List.length_cons, List.length_cons] at hl
      omega
    have hA1 : ∀ x ∈ A, x ∈ U (0 + 1) ∧ p x ∈ U (0 + 1) := fun x hx => reach_head hU (hA x hx)
    have hφ0 : ∀ x ∈ A, φ (p x) = p' (φ x) := fun x hx =>
      hφ 0 (Nat.zero_lt_succ ps.length) (Nat.zero_lt_succ ps'.length) x (hA x hx)
    have hφ1 : ∀ (t : ℕ) (ht : t < ps.length) (ht' : t < ps'.length), ∀ x ∈ U (t + 1),
        φ (ps[t] x) = ps'[t] (φ x) := fun t ht ht' x hx =>
      hφ (t + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ ht') x hx
    have hinj1 : ∀ x y, x ∈ U (0 + 1) → y ∈ U (0 + 1) → φ x = φ y → x = y := fun x y hx hy =>
      hinj x y (reach_last ps (fun t => U (t + 1)) (reach_tail hU) x hx)
        (reach_last ps (fun t => U (t + 1)) (reach_tail hU) y hy)
    have hrec : ∀ X : Finset V, (∀ x ∈ X, x ∈ U (0 + 1)) →
        run c ps' f (X.image φ) = run c ps (fun B => f (B.image φ)) X :=
      run_image_aux φ f ps ps' hl' (fun t => U (t + 1)) (reach_tail hU) hinj hφ1
    rw [run_cons, run_cons]
    exact step_image c (P := fun x => x ∈ U (0 + 1)) hinj1 hA1 hφ0 fun S hS =>
      hrec _ (of_mem_upd (P := fun x => x ∈ U (0 + 1)) hA1 hS)

/-- Transport along a map that is injective on the sites reached. -/
theorem run_image {c : ℝ} (φ : V → W) (ps : List (V → V)) (ps' : List (W → W)) (hl : ps.length = ps'.length)
    (U : ℕ → Set V) (hU : Reach ps U) (hinj : Set.InjOn φ (U ps.length))
    (hφ : ∀ (t : ℕ) (ht : t < ps.length) (ht' : t < ps'.length), ∀ x ∈ U t, φ (ps[t] x) = ps'[t] (φ x))
    (f : Finset W → ℝ) {A : Finset V} (hA : ↑A ⊆ U 0) :
    run c ps' f (A.image φ) = run c ps (fun B => f (B.image φ)) A :=
  run_image_aux φ f ps ps' hl U hU (fun _ _ hx hy e => hinj hx hy e) hφ A fun _ hx => hA (Finset.mem_coe.2 hx)

end SetProcess

end StrongDesign.TorusWeak

end
