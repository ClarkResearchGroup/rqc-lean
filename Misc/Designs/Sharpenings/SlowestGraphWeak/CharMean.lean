import Designs.Weak.Relative.SecondMoments.Converse
import Misc.Designs.Sharpenings.SlowestGraphWeak.EdgeMean

/-!
# Characters under the process on signed partitions

A signed partition `X` describes a density `X.g` with respect to the product measure `piWeight q`; its integral is
`X.h q`. `charMean q S X` is the integral of the character of the set `S` against this density. It is a product over
the blocks. One gate of the process on `X` acts on it as the gate acts on functions of the set `S` (`gateAct`). So the
mean of `charMean q S` after `T` gates from `X` is computed from the numbers `charMean q B X` by the chain on sets.

## Main results

* `charMean_empty`, `charMean_univ`.
* `sum_piWeight_charF_mul_g`: `charMean` is the integral of a character.
* `gateMean_charMean`: the duality for one gate; `edgeMean_iterate_charMean`: for `T` random gates.
* `siteSum q X`: the sum of `charMean q {x} X` over the sites, and `edgeMean_iterate_siteSum`.
* `siteSum_sub_gateMean`: one gate changes `siteSum` only through its two ends.

## Proof of the duality

The gate moves the density `X.g` by the gate kernel. The kernel is symmetric for `piWeight`, so it can be moved to the
character, where its action is `gateAct`.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign
open WeakRelativeLower (gateAct)
open private sum_pi_charF from Designs.Weak.Relative.SecondMoments.Converse

variable {n : ℕ} {q : ℝ}

/-- The integral of the character of `S` against the density of the signed partition `X`: the product over the labels
`k`, with fibre `F` and sign `s`, of `q^(-|S ∩ F|) + s q^(-|F \ S|)`. -/
def charMean (q : ℝ) (S : Finset (Fin n)) (X : SLab n) : ℝ :=
  ∏ k, (q⁻¹ ^ (S ∩ X.fib k).card + spin (X.t k) * q⁻¹ ^ (X.fib k \ S).card)

/-- The sum of `charMean` over the single sites. -/
def siteSum (q : ℝ) (X : SLab n) : ℝ := ∑ x, charMean q {x} X

/-- The integral of the constant `1` is the weight `h`. -/
theorem charMean_empty (q : ℝ) (X : SLab n) : charMean q ∅ X = X.h q := by
  unfold charMean SLab.h
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.empty_inter, Finset.card_empty, pow_zero, Finset.sdiff_empty]

/-- The character of all sites is the sign `X.sgn` on the support of the density. -/
theorem charMean_univ (q : ℝ) (X : SLab n) : charMean q univ X = X.sgn * X.h q := by
  unfold charMean SLab.sgn SLab.h
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 : spin (X.t k) * spin (X.t k) = 1 := by
    rcases spin_cases (X.t k) with h | h <;> rw [h] <;> norm_num
  have h2 : X.fib k \ univ = ∅ := Finset.sdiff_eq_empty_iff_subset.2 (Finset.subset_univ _)
  rw [Finset.univ_inter, h2, Finset.card_empty, pow_zero]
  linear_combination (-(q⁻¹ ^ (X.fib k).card)) * h1

/-! ## The integral of a character -/

/-- For a set `T` of labels, let `U` be the sites of `S` with a label in `T` and the sites outside `S` with a label
outside `T`. A product over `U` is a product over the labels. -/
private theorem prod_choice (S T : Finset (Fin n)) (X : SLab n) (f : Fin n → ℝ) :
    ∏ i ∈ univ.filter (fun i => i ∈ S ↔ X.l i ∈ T), f i =
      (∏ k ∈ univ \ T, ∏ i ∈ X.fib k \ S, f i) * ∏ k ∈ T, ∏ i ∈ S ∩ X.fib k, f i := by
  have h1 : ∏ i ∈ univ.filter (fun i => i ∈ S ↔ X.l i ∈ T), f i =
      ∏ k, ∏ i ∈ (univ.filter (fun i => i ∈ S ↔ X.l i ∈ T)).filter (fun i => X.l i = k), f i :=
    (Finset.prod_fiberwise (univ.filter fun i => i ∈ S ↔ X.l i ∈ T) X.l f).symm
  rw [h1, ← Finset.prod_sdiff (Finset.subset_univ T)]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => Finset.prod_congr ?_ fun i _ => rfl
    have hkT : k ∉ T := (Finset.mem_sdiff.1 hk).2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SLab.mem_fib, Finset.mem_sdiff]
    constructor
    · rintro ⟨h2, h3⟩
      rw [h3] at h2
      exact ⟨h3, fun hS => hkT (h2.1 hS)⟩
    · rintro ⟨h3, hS⟩
      rw [h3]
      exact ⟨⟨fun h => absurd h hS, fun h => absurd h hkT⟩, rfl⟩
  · refine Finset.prod_congr rfl fun k hk => Finset.prod_congr ?_ fun i _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SLab.mem_fib, Finset.mem_inter]
    constructor
    · rintro ⟨h2, h3⟩
      rw [h3] at h2
      exact ⟨h2.2 hk, h3⟩
    · rintro ⟨hS, h3⟩
      rw [h3]
      exact ⟨⟨fun _ => hk, fun _ => hS⟩, rfl⟩

/-- The product over the labels, expanded into a sum over the sets `T` of labels. -/
private theorem prod_labels_expand (S : Finset (Fin n)) (X : SLab n) (f : Fin n → ℝ) :
    ∏ k, ((∏ i ∈ S ∩ X.fib k, f i) + spin (X.t k) * ∏ i ∈ X.fib k \ S, f i) =
      ∑ T ∈ (univ : Finset (Fin n)).powerset, (∏ k ∈ univ \ T, spin (X.t k)) *
        ∏ i ∈ univ.filter (fun i => i ∈ S ↔ X.l i ∈ T), f i := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [prod_choice S T X f, Finset.prod_mul_distrib]
  ring

/-- The character of `S` times the density, as a product over the labels. -/
private theorem charF_mul_g (S : Finset (Fin n)) (X : SLab n) (x : Config n) :
    charF S x * X.g x =
      ∏ k, ((∏ i ∈ S ∩ X.fib k, spin (x i)) + spin (X.t k) * ∏ i ∈ X.fib k \ S, spin (x i)) := by
  have h1 : charF S x = ∏ k, ∏ i ∈ S ∩ X.fib k, spin (x i) := by
    have h2 : ∏ k, ∏ i ∈ S.filter (fun i => X.l i = k), spin (x i) = charF S x :=
      Finset.prod_fiberwise S X.l fun i => spin (x i)
    rw [← h2]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr ?_ fun i _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_inter, SLab.mem_fib]
  unfold SLab.g
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h3 : charF (X.fib k) x = (∏ i ∈ X.fib k \ S, spin (x i)) * ∏ i ∈ S ∩ X.fib k, spin (x i) := by
    have h4 : X.fib k \ S = X.fib k \ (S ∩ X.fib k) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [h4]
    exact (Finset.prod_sdiff (Finset.inter_subset_right : S ∩ X.fib k ⊆ X.fib k)).symm
  have h5 : (∏ i ∈ S ∩ X.fib k, spin (x i)) * ∏ i ∈ S ∩ X.fib k, spin (x i) = 1 := by
    have h6 : ∏ i ∈ S ∩ X.fib k, spin (x i) = 1 ∨ ∏ i ∈ S ∩ X.fib k, spin (x i) = -1 :=
      charF_cases (S ∩ X.fib k) x
    rcases h6 with h | h <;> rw [h] <;> norm_num
  rw [h3]
  linear_combination (spin (X.t k) * ∏ i ∈ X.fib k \ S, spin (x i)) * h5

/-- `charMean` is the integral of the character of `S` against the density of `X`. -/
theorem sum_piWeight_charF_mul_g (_hq : 1 < q) (S : Finset (Fin n)) (X : SLab n) :
    ∑ x, piWeight q x * (charF S x * X.g x) = charMean q S X := by
  have h1 : ∀ x : Config n, piWeight q x * (charF S x * X.g x) =
      ∑ T ∈ (univ : Finset (Fin n)).powerset, (∏ k ∈ univ \ T, spin (X.t k)) *
        (piWeight q x * charF (univ.filter fun i => i ∈ S ↔ X.l i ∈ T) x) := fun x => by
    rw [charF_mul_g, prod_labels_expand S X fun i => spin (x i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => mul_left_comm _ _ _
  have h2 : charMean q S X =
      ∑ T ∈ (univ : Finset (Fin n)).powerset, (∏ k ∈ univ \ T, spin (X.t k)) *
        q⁻¹ ^ (univ.filter fun i => i ∈ S ↔ X.l i ∈ T).card := by
    have h3 := prod_labels_expand S X fun _ => q⁻¹
    simp only [Finset.prod_const] at h3
    exact h3
  calc ∑ x, piWeight q x * (charF S x * X.g x)
      = ∑ x : Config n, ∑ T ∈ (univ : Finset (Fin n)).powerset, (∏ k ∈ univ \ T, spin (X.t k)) *
          (piWeight q x * charF (univ.filter fun i => i ∈ S ↔ X.l i ∈ T) x) :=
        Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ T ∈ (univ : Finset (Fin n)).powerset, ∑ x : Config n, (∏ k ∈ univ \ T, spin (X.t k)) *
          (piWeight q x * charF (univ.filter fun i => i ∈ S ↔ X.l i ∈ T) x) := Finset.sum_comm
    _ = ∑ T ∈ (univ : Finset (Fin n)).powerset, (∏ k ∈ univ \ T, spin (X.t k)) *
          q⁻¹ ^ (univ.filter fun i => i ∈ S ↔ X.l i ∈ T).card :=
        Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum, sum_pi_charF, one_div]
    _ = charMean q S X := h2.symm

/-! ## One gate -/

/-- A gate inside a block does nothing. -/
private theorem gateMean_same {e : Edge n} {X : SLab n} (h : X.l e.1.1 = X.l e.1.2) (G : SLab n → ℝ) :
    gateMean q G e X = G X := ite_eq_left h

/-- A gate between two blocks: the merge and the two moves. -/
private theorem gateMean_cross {e : Edge n} {X : SLab n} (h : ¬ X.l e.1.1 = X.l e.1.2) (G : SLab n → ℝ) :
    gateMean q G e X = (1 - eta q) / 2 * G (X.merge (X.l e.1.1) (X.l e.1.2)) +
      eta q / 2 * G (X.move e.1.1 (X.l e.1.2)) + eta q / 2 * G (X.move e.1.2 (X.l e.1.1)) := ite_eq_right h

/-- One gate moves the density by the gate kernel. -/
private theorem gateMean_g (hq : 1 < q) (e : Edge n) (X : SLab n) (x : Config n) :
    gateMean q (fun Y => Y.g x) e X = ((BlockEquilibration.gateKernel q (toGate e)).mulVec X.g) x := by
  by_cases h : X.l e.1.1 = X.l e.1.2
  · exact (gateMean_same h fun Y => Y.g x).trans (congrFun (SLab.gate_same hq X (toGate e) h) x).symm
  · exact (gateMean_cross h fun Y => Y.g x).trans (congrFun (SLab.gate_split hq X (toGate e) h) x).symm

/-- The mean of `charMean` after one gate is the integral against the mean of the density. -/
private theorem gateMean_charMean_eq_sum (hq : 1 < q) (S : Finset (Fin n)) (e : Edge n) (X : SLab n) :
    gateMean q (charMean q S) e X =
      ∑ x, piWeight q x * (charF S x * gateMean q (fun Y => Y.g x) e X) := by
  by_cases h : X.l e.1.1 = X.l e.1.2
  · rw [gateMean_same h, ← sum_piWeight_charF_mul_g hq S X]
    exact Finset.sum_congr rfl fun x _ => by rw [gateMean_same h]
  · rw [gateMean_cross h, ← sum_piWeight_charF_mul_g hq S (X.merge (X.l e.1.1) (X.l e.1.2)),
      ← sum_piWeight_charF_mul_g hq S (X.move e.1.1 (X.l e.1.2)),
      ← sum_piWeight_charF_mul_g hq S (X.move e.1.2 (X.l e.1.1)), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [gateMean_cross h]
    ring

/-- The gate kernel is symmetric for the measure `piWeight q`. -/
private theorem gate_adjoint (q : ℝ) (e : Edge n) (f g : Config n → ℝ) :
    ∑ x, piWeight q x * (f x * ((BlockEquilibration.gateKernel q (toGate e)).mulVec g) x) =
      ∑ y, piWeight q y * (((BlockEquilibration.gateKernel q (toGate e)).mulVec f) y * g y) := by
  have hK : schedKernel q [toGate e] = BlockEquilibration.gateKernel q (toGate e) := by simp [schedKernel]
  have hb : ∀ x y : Config n, piWeight q x * BlockEquilibration.gateKernel q (toGate e) x y =
      piWeight q y * BlockEquilibration.gateKernel q (toGate e) y x := fun x y => by
    have h : piWeight q x * schedKernel q [toGate e] x y = piWeight q y * schedKernel q [toGate e] y x :=
      sched_balance (r := q) [toGate e] x y
    rw [hK] at h
    exact h
  have hm : ∀ (v : Config n → ℝ) (x : Config n), ((BlockEquilibration.gateKernel q (toGate e)).mulVec v) x =
      ∑ y, BlockEquilibration.gateKernel q (toGate e) x y * v y := fun _ _ => rfl
  calc ∑ x, piWeight q x * (f x * ((BlockEquilibration.gateKernel q (toGate e)).mulVec g) x)
      = ∑ x : Config n, ∑ y : Config n,
          piWeight q x * (f x * (BlockEquilibration.gateKernel q (toGate e) x y * g y)) :=
        Finset.sum_congr rfl fun x _ => by rw [hm g x, Finset.mul_sum, Finset.mul_sum]
    _ = ∑ y : Config n, ∑ x : Config n,
          piWeight q x * (f x * (BlockEquilibration.gateKernel q (toGate e) x y * g y)) := Finset.sum_comm
    _ = ∑ y, piWeight q y * (((BlockEquilibration.gateKernel q (toGate e)).mulVec f) y * g y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hm f y, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        linear_combination (f x * g y) * hb x y

/-- **Duality for one gate.** The mean of `charMean q S` after the gate `e` from `X` is the action of the gate on the
set `S`, applied to the numbers `charMean q B X`. -/
theorem gateMean_charMean (hq : 1 < q) (S : Finset (Fin n)) (e : Edge n) (X : SLab n) :
    gateMean q (charMean q S) e X = gateAct q e (fun B => charMean q B X) S := by
  have hc : ∀ y : Config n, ((BlockEquilibration.gateKernel q (toGate e)).mulVec (charF S)) y =
      (if Crosses S (e.1.1, e.1.2) then eta q else 1) *
        ((charF (pullback S e.1.1 e.1.2) y + charF (pullback S e.1.2 e.1.1) y) / 2) :=
    fun y => gate_char hq (toGate e) S y
  calc gateMean q (charMean q S) e X
      = ∑ x, piWeight q x * (charF S x * gateMean q (fun Y => Y.g x) e X) := gateMean_charMean_eq_sum hq S e X
    _ = ∑ x, piWeight q x * (charF S x * ((BlockEquilibration.gateKernel q (toGate e)).mulVec X.g) x) :=
        Finset.sum_congr rfl fun x _ => by rw [gateMean_g hq e X x]
    _ = ∑ y, piWeight q y * (((BlockEquilibration.gateKernel q (toGate e)).mulVec (charF S)) y * X.g y) :=
        gate_adjoint q e (charF S) X.g
    _ = ∑ y, (if Crosses S (e.1.1, e.1.2) then eta q else 1) *
          ((piWeight q y * (charF (pullback S e.1.1 e.1.2) y * X.g y) +
            piWeight q y * (charF (pullback S e.1.2 e.1.1) y * X.g y)) / 2) :=
        Finset.sum_congr rfl fun y _ => by
          rw [hc y]
          ring
    _ = (if Crosses S (e.1.1, e.1.2) then eta q else 1) *
          ((charMean q (pullback S e.1.1 e.1.2) X + charMean q (pullback S e.1.2 e.1.1) X) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
          sum_piWeight_charF_mul_g hq (pullback S e.1.1 e.1.2) X,
          sum_piWeight_charF_mul_g hq (pullback S e.1.2 e.1.1) X]
    _ = gateAct q e (fun B => charMean q B X) S := rfl

/-- The duality for one gate on a random edge. -/
theorem edgeMean_charMean (hq : 1 < q) (w : Edge n → ℝ) (S : Finset (Fin n)) (X : SLab n) :
    edgeMean q w (charMean q S) X = setMean q w (fun B => charMean q B X) S := by
  unfold edgeMean setMean
  exact Finset.sum_congr rfl fun e _ => by rw [gateMean_charMean hq S e X]

/-! ## Many gates -/

/-- Iterates of `setMean` are linear. -/
private theorem setMean_iterate_sum (q : ℝ) (w : Edge n → ℝ) (T : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    (setMean q w)^[T] (fun B => ∑ i ∈ s, c i * F i B) S = ∑ i ∈ s, c i * (setMean q w)^[T] (F i) S := by
  induction T generalizing F with
  | zero => rfl
  | succ T ih =>
    have h : setMean q w (fun B => ∑ i ∈ s, c i * F i B) = fun B => ∑ i ∈ s, c i * setMean q w (F i) B :=
      funext fun B => setMean_sum q w s c F B
    rw [Function.iterate_succ_apply, h]
    exact ih fun i => setMean q w (F i)

/-- Iterates of `edgeMean` are linear. -/
private theorem edgeMean_iterate_sum (q : ℝ) (w : Edge n → ℝ) (T : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → SLab n → ℝ) (X : SLab n) :
    (edgeMean q w)^[T] (fun Y => ∑ i ∈ s, c i * F i Y) X = ∑ i ∈ s, c i * (edgeMean q w)^[T] (F i) X := by
  induction T generalizing F with
  | zero => rfl
  | succ T ih =>
    have h : edgeMean q w (fun Y => ∑ i ∈ s, c i * F i Y) = fun Y => ∑ i ∈ s, c i * edgeMean q w (F i) Y :=
      funext fun Y => edgeMean_sum q w s c F Y
    rw [Function.iterate_succ_apply, h]
    exact ih fun i => edgeMean q w (F i)

/-- The coefficient of the value at `B` in the function `(setMean q w)^[T] f` at `S`. -/
private def setCoef (q : ℝ) (w : Edge n → ℝ) (T : ℕ) (S B : Finset (Fin n)) : ℝ :=
  (setMean q w)^[T] (fun B' => if B' = B then 1 else 0) S

/-- An iterate of `setMean` as a finite linear combination. -/
private theorem setMean_iterate_eq (q : ℝ) (w : Edge n → ℝ) (T : ℕ) (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    (setMean q w)^[T] f S = ∑ B, f B * setCoef q w T S B := by
  have h : (fun B' : Finset (Fin n) => ∑ B, f B * (if B' = B then (1 : ℝ) else 0)) = f := by
    funext B'
    rw [Finset.sum_eq_single B']
    · rw [ite_eq_left rfl, mul_one]
    · intro B _ hB
      rw [ite_eq_right (Ne.symm hB), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  calc (setMean q w)^[T] f S
      = (setMean q w)^[T] (fun B' => ∑ B, f B * (if B' = B then (1 : ℝ) else 0)) S := by rw [h]
    _ = ∑ B, f B * setCoef q w T S B :=
        setMean_iterate_sum q w T univ f (fun B B' => if B' = B then (1 : ℝ) else 0) S

/-- **Duality for `T` gates.** The mean of `charMean q S` after `T` random gates from `X` is computed by the chain on
sets from the numbers `charMean q B X`. -/
theorem edgeMean_iterate_charMean (hq : 1 < q) (w : Edge n → ℝ) (T : ℕ) (S : Finset (Fin n)) (X : SLab n) :
    (edgeMean q w)^[T] (charMean q S) X = (setMean q w)^[T] (fun B => charMean q B X) S := by
  induction T generalizing X with
  | zero => rfl
  | succ T ih =>
    have h : (edgeMean q w)^[T] (charMean q S) = fun Y => ∑ B, setCoef q w T S B * charMean q B Y := by
      funext Y
      rw [ih Y, setMean_iterate_eq q w T (fun B => charMean q B Y) S]
      exact Finset.sum_congr rfl fun B _ => mul_comm _ _
    calc (edgeMean q w)^[T + 1] (charMean q S) X
        = edgeMean q w (fun Y => ∑ B, setCoef q w T S B * charMean q B Y) X := by
          rw [Function.iterate_succ_apply', h]
      _ = ∑ B, setCoef q w T S B * edgeMean q w (charMean q B) X :=
          edgeMean_sum q w univ (setCoef q w T S) (charMean q) X
      _ = ∑ B, setMean q w (fun B' => charMean q B' X) B * setCoef q w T S B :=
          Finset.sum_congr rfl fun B _ => by
            rw [edgeMean_charMean hq w B X]
            exact mul_comm _ _
      _ = (setMean q w)^[T] (setMean q w fun B' => charMean q B' X) S :=
          (setMean_iterate_eq q w T (setMean q w fun B' => charMean q B' X) S).symm
      _ = (setMean q w)^[T + 1] (fun B => charMean q B X) S := rfl

/-- The duality for `T` gates, summed over the single sites. -/
theorem edgeMean_iterate_siteSum (hq : 1 < q) (w : Edge n → ℝ) (T : ℕ) (X : SLab n) :
    (edgeMean q w)^[T] (siteSum q) X = ∑ y, (setMean q w)^[T] (fun B => charMean q B X) {y} := by
  have h : (siteSum q : SLab n → ℝ) = fun Y => ∑ y : Fin n, (1 : ℝ) * charMean q {y} Y := by
    funext Y
    unfold siteSum
    exact Finset.sum_congr rfl fun y _ => (one_mul _).symm
  calc (edgeMean q w)^[T] (siteSum q) X
      = (edgeMean q w)^[T] (fun Y => ∑ y : Fin n, (1 : ℝ) * charMean q {y} Y) X := by rw [h]
    _ = ∑ y : Fin n, (1 : ℝ) * (edgeMean q w)^[T] (charMean q {y}) X :=
        edgeMean_iterate_sum q w T univ (fun _ => (1 : ℝ)) (fun y : Fin n => charMean q {y}) X
    _ = ∑ y, (setMean q w)^[T] (fun B => charMean q B X) {y} :=
        Finset.sum_congr rfl fun y _ => (one_mul _).trans (edgeMean_iterate_charMean hq w T {y} X)

/-! ## One gate and the single sites -/

private theorem mem_pullback_iff (A : Finset (Fin n)) (u v i : Fin n) :
    i ∈ pullback A u v ↔ (if i = u then v else i) ∈ A := by
  have h : i ∈ pullback A u v ↔ relabel u v i ∈ A :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
  rw [h]
  by_cases hi : i = u
  · rw [ite_eq_left hi, hi, relabel, Function.update_self]
  · rw [ite_eq_right hi, relabel, Function.update_of_ne hi, id]

private theorem pullback_singleton_off {x u v : Fin n} (hu : x ≠ u) (hv : x ≠ v) :
    pullback {x} u v = {x} := by
  ext i
  rw [mem_pullback_iff, Finset.mem_singleton, Finset.mem_singleton]
  by_cases hi : i = u
  · rw [ite_eq_left hi]
    exact ⟨fun h => absurd h.symm hv, fun h => absurd (h.symm.trans hi) hu⟩
  · rw [ite_eq_right hi]

private theorem pullback_singleton_self {u v : Fin n} (h : u ≠ v) : pullback {u} u v = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
  rw [mem_pullback_iff, Finset.mem_singleton] at hi
  by_cases hu : i = u
  · rw [ite_eq_left hu] at hi
    exact h hi.symm
  · rw [ite_eq_right hu] at hi
    exact hu hi

private theorem pullback_singleton_pair (u v : Fin n) : pullback {u} v u = {u, v} := by
  ext i
  rw [mem_pullback_iff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
  by_cases hv : i = v
  · rw [ite_eq_left hv]
    exact ⟨fun _ => Or.inr hv, fun _ => rfl⟩
  · rw [ite_eq_right hv]
    exact ⟨fun h => Or.inl h, fun h => h.resolve_right hv⟩

/-- A gate does not change the value at a site that is not one of its ends. -/
private theorem gateAct_singleton_off (q : ℝ) (e : Edge n) (F : Finset (Fin n) → ℝ) {x : Fin n} (h1 : x ≠ e.1.1)
    (h2 : x ≠ e.1.2) : gateAct q e F {x} = F {x} := by
  have hc : ¬ Crosses {x} (e.1.1, e.1.2) := by
    unfold Crosses
    exact not_not.2 ⟨fun h => absurd (Finset.mem_singleton.1 h).symm h1,
      fun h => absurd (Finset.mem_singleton.1 h).symm h2⟩
  unfold gateAct
  rw [ite_eq_right hc, pullback_singleton_off h1 h2, pullback_singleton_off h2 h1]
  ring

/-- A gate at its first end. -/
private theorem gateAct_singleton_fst (q : ℝ) (e : Edge n) (F : Finset (Fin n) → ℝ) :
    gateAct q e F {e.1.1} = eta q * ((F ∅ + F {e.1.1, e.1.2}) / 2) := by
  have hc : Crosses {e.1.1} (e.1.1, e.1.2) := by
    unfold Crosses
    exact fun h => e.2 (Finset.mem_singleton.1 (h.1 (Finset.mem_singleton_self e.1.1))).symm
  unfold gateAct
  rw [ite_eq_left hc, pullback_singleton_self e.2, pullback_singleton_pair e.1.1 e.1.2]

/-- A gate at its second end. -/
private theorem gateAct_singleton_snd (q : ℝ) (e : Edge n) (F : Finset (Fin n) → ℝ) :
    gateAct q e F {e.1.2} = eta q * ((F ∅ + F {e.1.1, e.1.2}) / 2) := by
  have hc : Crosses {e.1.2} (e.1.1, e.1.2) := by
    unfold Crosses
    exact fun h => e.2 (Finset.mem_singleton.1 (h.2 (Finset.mem_singleton_self e.1.2)))
  unfold gateAct
  rw [ite_eq_left hc, pullback_singleton_self (Ne.symm e.2), pullback_singleton_pair e.1.2 e.1.1,
    Finset.pair_comm e.1.2 e.1.1, add_comm (F {e.1.1, e.1.2}) (F ∅)]

/-- The mean of `siteSum` after one gate, site by site. -/
private theorem gateMean_siteSum (e : Edge n) (X : SLab n) :
    gateMean q (siteSum q) e X = ∑ x, gateMean q (charMean q {x}) e X := by
  by_cases h : X.l e.1.1 = X.l e.1.2
  · rw [gateMean_same h]
    unfold siteSum
    exact Finset.sum_congr rfl fun x _ => (gateMean_same h (charMean q {x})).symm
  · rw [gateMean_cross h]
    unfold siteSum
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (gateMean_cross h (charMean q {x})).symm

/-- A sum over the sites with at most two nonzero terms. -/
private theorem sum_eq_two_sites (F : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b)
    (h : ∀ x, x ≠ a → x ≠ b → F x = 0) : ∑ x, F x = F a + F b := by
  have h1 : ∑ x ∈ ({a, b} : Finset (Fin n)), F x = ∑ x, F x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => h x (fun hxa => hx ?_) fun hxb => hx ?_
    · exact Finset.mem_insert.2 (Or.inl hxa)
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 hxb))
  rw [← h1, Finset.sum_pair hab]

/-- **A gate `e` changes `siteSum` only through its two ends.** For another site `x` the gate does not cross `{x}`; for
an end, the two sets of `gateAct` are `∅` and the pair of ends. -/
theorem siteSum_sub_gateMean (hq : 1 < q) (e : Edge n) (X : SLab n) :
    siteSum q X - gateMean q (siteSum q) e X =
      charMean q {e.1.1} X + charMean q {e.1.2} X - eta q * (X.h q + charMean q {e.1.1, e.1.2} X) := by
  have h0 : gateMean q (siteSum q) e X = ∑ x, gateAct q e (fun B => charMean q B X) {x} :=
    (gateMean_siteSum e X).trans (Finset.sum_congr rfl fun x _ => gateMean_charMean hq {x} e X)
  have h1 : gateAct q e (fun B => charMean q B X) {e.1.1} =
      eta q * ((charMean q ∅ X + charMean q {e.1.1, e.1.2} X) / 2) := gateAct_singleton_fst q e _
  have h2 : gateAct q e (fun B => charMean q B X) {e.1.2} =
      eta q * ((charMean q ∅ X + charMean q {e.1.1, e.1.2} X) / 2) := gateAct_singleton_snd q e _
  calc siteSum q X - gateMean q (siteSum q) e X
      = ∑ x, (charMean q {x} X - gateAct q e (fun B => charMean q B X) {x}) := by
        rw [h0, Finset.sum_sub_distrib, siteSum]
    _ = (charMean q {e.1.1} X - gateAct q e (fun B => charMean q B X) {e.1.1}) +
          (charMean q {e.1.2} X - gateAct q e (fun B => charMean q B X) {e.1.2}) :=
        sum_eq_two_sites (fun x => charMean q {x} X - gateAct q e (fun B => charMean q B X) {x}) e.2
          fun x hx1 hx2 => sub_eq_zero.2 (gateAct_singleton_off q e (fun B => charMean q B X) hx1 hx2).symm
    _ = charMean q {e.1.1} X + charMean q {e.1.2} X - eta q * (X.h q + charMean q {e.1.1, e.1.2} X) := by
        rw [h1, h2, charMean_empty]
        ring

end StrongDesign.SlowestGraphWeak

end
