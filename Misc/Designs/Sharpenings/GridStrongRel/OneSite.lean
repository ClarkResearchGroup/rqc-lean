import Designs.Graphs.GridDBrick
import Designs.LowerBounds.RelativeDepth.Proof
import Designs.LowerBounds.WeakRelative.Characters
import Designs.TwoCopies.FlipRatio.OneGate
import Designs.TwoCopies.SupportCoupling.Coupling
import Misc.Designs.Sharpenings.GridStrongRel.KernelBounds
import Misc.Designs.Sharpenings.GridStrongRel.Statement

/-!
# One-site tools: reversal, waiting, small sets

`siteRow q S x` is the probability that the support of a Pauli matrix on the site `x`, taken through the gate list `S`
in the order in which the gates fire, is one site at the end. `siteProb` is its largest value for brickwork of
`2 D t` layers.

## Main results

* `periods_add`, `brickwork_eq_periods_append`: brickwork is cut into whole periods.
* `suppKernel_append`, `suppKernel_reverse`: composition of the support chain, and its reversal, which is detailed
  balance for the weight `Graphical.rho`.
* `siteRow_eq`: `siteRow q S x` is `q` times the action of `S` on the function `|C| q^(-|C|)`, at the set `{x}`;
  `siteRow_le` bounds it by the row sum of the two-copy process.
* `suppKernel_stay`: in `R` layers the support stays on its site with probability at least `(q² + 1)^(-R)`. Hence
  `siteRow_append_ge`, and `siteProb_le_mul`: `siteProb` loses at most this factor in further layers.
* `schedAct_small_le`: for every circuit, the weight that goes from a set of at most `β` sites to nonempty sets of at
  most `β` sites is at most `2^β q^(3β)` times the largest value of `siteRow`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridSharp

open BlockEquilibration
open WeakRelativeLower (schedAct schedAct_cons gateAct)
open StrongKDesign (siteProb siteGates)

variable {n L D : ℕ}

/-! ## Definitions -/

/-- The probability that a Pauli matrix on `x`, taken through `S` in the order in which the gates fire, ends on one
site. -/
def siteRow (q : ℕ) (S : List (Edge n)) (x : Fin n) : ℝ := ∑ y, suppKernel q S.reverse.get {x} {y}

/-- Brickwork of `t` periods, that is, of `2 D t` layers. -/
abbrev periods (L D : ℕ) (σ : ℕ → Fin D × Fin 2) (t : ℕ) : List (Edge (L ^ D)) := brickwork L D (2 * D * t) σ

private theorem siteProb_eq_iSup (q : ℕ) (σ : ℕ → Fin D × Fin 2) (t : ℕ) :
    siteProb q D σ L t = ⨆ x, siteRow q (periods L D σ t) x := rfl

theorem suppKernel_nonneg {q : ℕ} (hq : 1 ≤ q) {l : ℕ} (S : Fin l → Edge n) (T T' : Finset (Fin n)) :
    0 ≤ suppKernel q S T T' := by
  have h : ∀ m : Fin l → Graphical.Mark, (0 : ℝ) ≤ if Graphical.suppMap S m T = T' then 1 else 0 := fun m => by
    split_ifs <;> norm_num
  rw [Graphical.suppKernel_apply]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (Graphical.wtSeq_nonneg hq m) (h m)

theorem siteProb_nonneg {q : ℕ} (hq : 1 ≤ q) (σ : ℕ → Fin D × Fin 2) (L t : ℕ) :
    0 ≤ siteProb q D σ L t :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => suppKernel_nonneg hq _ _ _

/-! ## Whole periods -/

private theorem brickwork_add_of_order {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s T : ℕ) :
    brickwork L D (2 * D * s + T) σ = brickwork L D (2 * D * s) σ ++ brickwork L D T σ := by
  have h : ∀ t, σ (2 * D * s + t) = σ t := fun t => by
    rw [Nat.add_comm]
    exact GridDBrick.order_periodic hσ t s
  simp only [brickwork, List.range_add, List.flatMap_append, List.flatMap_map, h]

theorem periods_add {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s t : ℕ) :
    periods L D σ (s + t) = periods L D σ s ++ periods L D σ t := by
  change brickwork L D (2 * D * (s + t)) σ = _
  rw [Nat.mul_add]
  exact brickwork_add_of_order hσ s (2 * D * t)

theorem brickwork_eq_periods_append {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (T : ℕ) :
    brickwork L D T σ = periods L D σ (T / (2 * D)) ++ brickwork L D (T % (2 * D)) σ := by
  have h := brickwork_add_of_order (L := L) hσ (T / (2 * D)) (T % (2 * D))
  rw [Nat.div_add_mod] at h
  exact h

/-! ## The support chain of a gate list -/

private theorem suppKernel_get_eq_prod (q : ℕ) (S : List (Edge n)) :
    suppKernel q S.get = (S.map (suppGate q)).reverse.prod := by
  have h : suppKernel q S.get = ((List.ofFn S.get).map (suppGate q)).reverse.prod := by
    rw [List.map_ofFn]
    rfl
  rw [h, List.ofFn_get]

/-- The last gates act first. -/
theorem suppKernel_append (q : ℕ) (S S' : List (Edge n)) :
    suppKernel q (S ++ S').get = suppKernel q S'.get * suppKernel q S.get := by
  rw [suppKernel_get_eq_prod q (S ++ S'), suppKernel_get_eq_prod q S, suppKernel_get_eq_prod q S', List.map_append,
    List.reverse_append, List.prod_append]

private theorem suppKernel_get_nil (q : ℕ) : suppKernel q ([] : List (Edge n)).get = 1 :=
  (suppKernel_get_eq_prod q []).trans rfl

private theorem suppKernel_get_cons (q : ℕ) (e : Edge n) (S : List (Edge n)) :
    suppKernel q (e :: S).get = suppKernel q S.get * suppGate q e :=
  Graphical.suppKernel_succ q (L := S.length) (e :: S).get

private theorem suppKernel_get_singleton (q : ℕ) (e : Edge n) : suppKernel q [e].get = suppGate q e := by
  rw [suppKernel_get_cons, suppKernel_get_nil, Matrix.one_mul]

private theorem suppKernel_get_nonneg {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) (A B : Finset (Fin n)) :
    0 ≤ suppKernel q S.get A B := by
  have h : ∀ m : Fin S.length → Graphical.Mark,
      (0 : ℝ) ≤ if Graphical.suppMap S.get m A = B then 1 else 0 := fun m => by split_ifs <;> norm_num
  rw [Graphical.suppKernel_apply]
  exact sum_nonneg fun m _ => mul_nonneg (Graphical.wtSeq_nonneg hq m) (h m)

/-- The support never becomes empty. -/
private theorem suppKernel_get_empty (q : ℕ) (S : List (Edge n)) {A : Finset (Fin n)} (hA : A.Nonempty) :
    suppKernel q S.get A ∅ = 0 := by
  have h : ∀ m : Fin S.length → Graphical.Mark,
      (if Graphical.suppMap S.get m A = ∅ then (1 : ℝ) else 0) = 0 := fun m =>
    ite_eq_right (suppMap_nonempty S.get m hA).ne_empty
  rw [Graphical.suppKernel_apply]
  exact sum_eq_zero fun m _ => (congrArg (fun r => Graphical.wtSeq q m * r) (h m)).trans (mul_zero _)

/-- A larger set is less likely to end on the site `x`. -/
private theorem suppKernel_get_singleton_anti {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) {T : Finset (Fin n)}
    {y : Fin n} (hy : y ∈ T) (x : Fin n) : suppKernel q S.get T {x} ≤ suppKernel q S.get {y} {x} := by
  have key : ∀ m : Fin S.length → Graphical.Mark,
      (if Graphical.suppMap S.get m T = {x} then (1 : ℝ) else 0) ≤
        if Graphical.suppMap S.get m {y} = {x} then 1 else 0 := by
    intro m
    by_cases h : Graphical.suppMap S.get m T = {x}
    · have h1 : Graphical.suppMap S.get m {y} ⊆ Graphical.suppMap S.get m T :=
        suppMap_mono S.get m (singleton_subset_iff.2 hy)
      rw [h] at h1
      have h2 : Graphical.suppMap S.get m {y} = {x} :=
        (Finset.subset_singleton_iff.1 h1).resolve_left (suppMap_nonempty S.get m (singleton_nonempty y)).ne_empty
      rw [ite_eq_left h, ite_eq_left h2]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  rw [Graphical.suppKernel_apply, Graphical.suppKernel_apply]
  exact Graphical.markEx_mono hq key

/-! ## Reversal -/

/-- **Reversal**: detailed balance of the support chain for the weight `(q² − 1)^|T|`. -/
theorem suppKernel_reverse (q : ℕ) (S : List (Edge n)) (T T' : Finset (Fin n)) :
    Graphical.rho q T * suppKernel q S.get T T' = Graphical.rho q T' * suppKernel q S.reverse.get T' T := by
  induction S generalizing T T' with
  | nil =>
    rw [List.reverse_nil, suppKernel_get_nil]
    by_cases h : T = T'
    · rw [h]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), mul_zero, mul_zero]
  | cons e S ih =>
    have h1 : suppKernel q (e :: S).get T T' = ∑ U, suppKernel q S.get T U * suppGate q e U T' := by
      rw [suppKernel_get_cons, Matrix.mul_apply]
    have h2 : suppKernel q (e :: S).reverse.get T' T = ∑ U, suppGate q e T' U * suppKernel q S.reverse.get U T := by
      rw [List.reverse_cons, suppKernel_append, suppKernel_get_singleton, Matrix.mul_apply]
    rw [h1, h2, mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    linear_combination suppGate q e U T' * ih T U +
      suppKernel q S.reverse.get U T * Graphical.suppGate_detailed q e U T'

private theorem one_le_sq_sub_one {q : ℕ} (hq : 2 ≤ q) : (1 : ℝ) ≤ (q : ℝ) ^ 2 - 1 := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith only [h]

private theorem suppKernel_singleton_reverse {q : ℕ} (hq : 2 ≤ q) (S : List (Edge n)) (x y : Fin n) :
    suppKernel q S.get {y} {x} = suppKernel q S.reverse.get {x} {y} := by
  have h := suppKernel_reverse q S {y} {x}
  simp only [Graphical.rho, Finset.card_singleton, pow_one] at h
  exact mul_left_cancel₀ (lt_of_lt_of_le one_pos (one_le_sq_sub_one hq)).ne' h

/-! ## The one-site probability in the two-copy process -/

private theorem sum_lowWeight_singleton (q : ℝ) (C : Finset (Fin n)) :
    ∑ y, lowWeight q {y} C = C.card * (q ^ C.card)⁻¹ := by
  have h : ∀ y, lowWeight q {y} C = if y ∈ C then (q ^ C.card)⁻¹ else 0 := by
    intro y
    by_cases hy : y ∈ C
    · rw [lowWeight, ite_eq_left (singleton_subset_iff.2 hy), ite_eq_left hy]
    · rw [lowWeight, ite_eq_right fun h' => hy (singleton_subset_iff.1 h'), ite_eq_right hy]
  simp only [h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem siteRow_eq {q : ℕ} (hq : 2 ≤ q) (S : List (Edge n)) (x : Fin n) :
    siteRow q S x = q * schedAct (q : ℝ) S (fun C => C.card * ((q : ℝ) ^ C.card)⁻¹) {x} := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : ∀ y, suppKernel q S.reverse.get {x} {y} = q * schedAct (q : ℝ) S (lowWeight (q : ℝ) {y}) {x} := by
    intro y
    have h : ∑ T, suppKernel q S.get {y} T * lowWeight (q : ℝ) T {x} = suppKernel q S.get {y} {x} * (q : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single ({x} : Finset (Fin n))]
      · rw [lowWeight, ite_eq_left (Finset.Subset.refl _), Finset.card_singleton, pow_one]
      · intro T _ hT
        by_cases h : T ⊆ {x}
        · have hT0 : T = ∅ := (Finset.subset_singleton_iff.1 h).resolve_right hT
          rw [hT0, suppKernel_get_empty q S (singleton_nonempty y), zero_mul]
        · rw [lowWeight, ite_eq_right h, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    rw [← suppKernel_low hq1 S {y} {x}, h, suppKernel_singleton_reverse hq S x y, mul_left_comm,
      mul_inv_cancel₀ hq0, mul_one]
  have h2 := schedAct_sum (q : ℝ) S (univ : Finset (Fin n)) (fun _ => 1) (fun y => lowWeight (q : ℝ) {y}) {x}
  simp only [one_mul, sum_lowWeight_singleton] at h2
  calc siteRow q S x = ∑ y, q * schedAct (q : ℝ) S (lowWeight (q : ℝ) {y}) {x} := sum_congr rfl fun y _ => h1 y
    _ = q * ∑ y, schedAct (q : ℝ) S (lowWeight (q : ℝ) {y}) {x} := (mul_sum _ _ _).symm
    _ = _ := congrArg (fun r => (q : ℝ) * r) h2.symm

private theorem schedAct_add_fun (q : ℝ) (S : List (Edge n)) (F G : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    schedAct q S (fun B => F B + G B) A = schedAct q S F A + schedAct q S G A := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    have h : schedAct q S (fun B => F B + G B) = fun B => schedAct q S F B + schedAct q S G B := funext ih
    rw [schedAct_cons, schedAct_cons, schedAct_cons, h]
    simp only [gateAct]
    ring

private theorem card_mul_inv_pow_le {q : ℕ} (hq : 2 ≤ q) (C : Finset (Fin n)) :
    (C.card : ℝ) * ((q : ℝ) ^ C.card)⁻¹ ≤ nontriv C + n / (q : ℝ) ^ n := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hc : (0 : ℝ) ≤ n / (q : ℝ) ^ n := by positivity
  rw [← div_eq_mul_inv]
  by_cases h : C = ∅ ∨ C = univ
  · rw [nontriv, ite_eq_left h, zero_add]
    rcases h with h | h
    · rw [h, Finset.card_empty, Nat.cast_zero, zero_div]
      exact hc
    · exact le_of_eq (by rw [h, Finset.card_univ, Fintype.card_fin])
  · have hj : (C.card : ℝ) ≤ (q : ℝ) ^ C.card := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < q)).le
    have h1 : (C.card : ℝ) / (q : ℝ) ^ C.card ≤ 1 := (div_le_one (pow_pos hq0 _)).2 hj
    rw [nontriv, ite_eq_right h]
    linarith only [h1, hc]

theorem siteRow_le {q : ℕ} (hq : 2 ≤ q) (S : List (Edge n)) {w : ℝ} (hw : RowLe (q : ℝ) S w) (x : Fin n) :
    siteRow q S x ≤ q * (w + n / (q : ℝ) ^ n) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hc : (0 : ℝ) ≤ n / (q : ℝ) ^ n := by positivity
  have h1 : schedAct (q : ℝ) S (fun C => C.card * ((q : ℝ) ^ C.card)⁻¹) {x} ≤
      schedAct (q : ℝ) S (fun C => nontriv C + n / (q : ℝ) ^ n) {x} :=
    schedAct_mono hq1 S (card_mul_inv_pow_le hq) {x}
  have h2 : schedAct (q : ℝ) S (fun C => nontriv C + n / (q : ℝ) ^ n) {x} =
      schedAct (q : ℝ) S nontriv {x} + schedAct (q : ℝ) S (fun _ => n / (q : ℝ) ^ n) {x} :=
    schedAct_add_fun (q : ℝ) S nontriv (fun _ => n / (q : ℝ) ^ n) {x}
  have h3 : schedAct (q : ℝ) S (fun _ => n / (q : ℝ) ^ n) {x} ≤ n / (q : ℝ) ^ n :=
    (schedAct_le_minConf hq1 S (F := fun _ => n / (q : ℝ) ^ n) hc (fun _ => le_rfl) {x}).trans
      (mul_le_of_le_one_left hc (pow_le_one₀ (zero_lt_eta hq1).le (eta_le_one hq1)))
  have h4 : schedAct (q : ℝ) S nontriv {x} ≤ w := hw {x}
  rw [siteRow_eq hq]
  exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3, h4]) (Nat.cast_nonneg q)

/-! ## Waiting on one site -/

/-- A gate at `x` leaves the support on `x` with probability `1/(q² + 1)`. -/
private theorem suppGate_singleton_of_mem (q : ℕ) {e : Edge n} {x : Fin n} (h : e.1.1 = x ∨ e.1.2 = x) :
    suppGate q e {x} {x} = coefB q := by
  have h1 : ¬(e.1.1 ∉ ({x} : Finset (Fin n)) ∧ e.1.2 ∉ ({x} : Finset (Fin n))) := fun h' =>
    h.elim (fun a => h'.1 (mem_singleton.2 a)) fun b => h'.2 (mem_singleton.2 b)
  have h2 : ¬(({x} : Finset (Fin n)) = insert e.1.1 (insert e.1.2 {x})) := by
    intro h'
    have ha : e.1.1 ∈ ({x} : Finset (Fin n)) := (Finset.ext_iff.1 h' e.1.1).2 (mem_insert_self _ _)
    have hb : e.1.2 ∈ ({x} : Finset (Fin n)) :=
      (Finset.ext_iff.1 h' e.1.2).2 (mem_insert_of_mem (mem_insert_self _ _))
    exact e.2 ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm)
  unfold suppGate
  refine (ite_eq_right h1).trans ((ite_eq_right h2).trans ?_)
  rcases h with h | h
  · have hn : e.1.2 ∉ ({x} : Finset (Fin n)) := fun h' => e.2 (h.trans (mem_singleton.1 h').symm)
    have hm : e.1.1 ∈ ({x} : Finset (Fin n)) := mem_singleton.2 h
    have h3 : ({x} : Finset (Fin n)) = insert e.1.1 (({x} : Finset (Fin n)).erase e.1.2) := by
      rw [Finset.erase_eq_of_notMem hn, Finset.insert_eq_of_mem hm]
    exact ite_eq_left h3
  · have hn : e.1.1 ∉ ({x} : Finset (Fin n)) := fun h' => e.2 ((mem_singleton.1 h').trans h.symm)
    have hm : e.1.2 ∈ ({x} : Finset (Fin n)) := mem_singleton.2 h
    have h3 : ¬(({x} : Finset (Fin n)) = insert e.1.1 (({x} : Finset (Fin n)).erase e.1.2)) := fun h' =>
      hn ((Finset.ext_iff.1 h' e.1.1).2 (mem_insert_self _ _))
    have h4 : ({x} : Finset (Fin n)) = insert e.1.2 (({x} : Finset (Fin n)).erase e.1.1) := by
      rw [Finset.erase_eq_of_notMem hn, Finset.insert_eq_of_mem hm]
    exact (ite_eq_right h3).trans (ite_eq_left h4)

private theorem suppGate_singleton_of_not_mem (q : ℕ) {e : Edge n} {x : Fin n} (h : ¬(e.1.1 = x ∨ e.1.2 = x)) :
    suppGate q e {x} {x} = 1 := by
  have h1 : e.1.1 ∉ ({x} : Finset (Fin n)) ∧ e.1.2 ∉ ({x} : Finset (Fin n)) :=
    ⟨fun h' => h (Or.inl (mem_singleton.1 h')), fun h' => h (Or.inr (mem_singleton.1 h'))⟩
  unfold suppGate
  exact (ite_eq_left h1).trans (ite_eq_left rfl)

private theorem inv_pow_siteGates_le {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) (x : Fin n) :
    (((q : ℝ) ^ 2 + 1) ^ siteGates x S)⁻¹ ≤ suppKernel q S.get {x} {x} := by
  induction S with
  | nil =>
    have h1 : siteGates x ([] : List (Edge n)) = 0 := rfl
    have h2 : suppKernel q ([] : List (Edge n)).get {x} {x} = 1 := by
      rw [suppKernel_get_nil, Matrix.one_apply_eq]
    exact le_of_eq (by rw [h1, h2, pow_zero, inv_one])
  | cons e S ih =>
    have hg : suppKernel q S.get {x} {x} * suppGate q e {x} {x} ≤ suppKernel q (e :: S).get {x} {x} := by
      rw [suppKernel_get_cons, Matrix.mul_apply]
      refine Finset.single_le_sum (f := fun U => suppKernel q S.get {x} U * suppGate q e U {x}) (fun U _ => ?_)
        (mem_univ ({x} : Finset (Fin n)))
      refine mul_nonneg (suppKernel_get_nonneg hq S {x} U) ?_
      rw [← suppKernel_get_singleton]
      exact suppKernel_get_nonneg hq [e] U {x}
    by_cases h : e.1.1 = x ∨ e.1.2 = x
    · have h1 : siteGates x (e :: S) = siteGates x S + 1 := List.countP_cons_of_pos (decide_eq_true h)
      have hb : ((q : ℝ) ^ 2 + 1)⁻¹ = coefB q := by rw [coefB, one_div]
      rw [suppGate_singleton_of_mem q h] at hg
      rw [h1, pow_succ ((q : ℝ) ^ 2 + 1) (siteGates x S), mul_inv, hb]
      exact (mul_le_mul_of_nonneg_right ih (Graphical.coefB_nonneg q)).trans hg
    · have h1 : siteGates x (e :: S) = siteGates x S :=
        List.countP_cons_of_neg (by rw [decide_eq_true_eq]; exact h)
      rw [suppGate_singleton_of_not_mem q h, mul_one] at hg
      rw [h1]
      exact ih.trans hg

/-- In a circuit of `R` layers the support stays on its site with probability at least `(q² + 1)^(-R)`. -/
theorem suppKernel_stay {q : ℕ} (hq : 2 ≤ q) {S : List (Edge n)} {R : ℕ} (hS : IsLayered S.get R) (x : Fin n) :
    (((q : ℝ) ^ 2 + 1) ^ R)⁻¹ ≤ suppKernel q S.get {x} {x} := by
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg _)
  have h2 := StrongKDesign.siteGates_le_of_isLayered x hS
  exact (inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos h1) _) (pow_le_pow_right₀ h1 h2)).trans
    (inv_pow_siteGates_le (by omega) S x)

theorem siteRow_append_ge {q : ℕ} (hq : 2 ≤ q) (S : List (Edge n)) {S' : List (Edge n)} {R : ℕ}
    (hS' : IsLayered S'.get R) (x : Fin n) :
    (((q : ℝ) ^ 2 + 1) ^ R)⁻¹ * siteRow q S x ≤ siteRow q (S ++ S') x := by
  have hq1 : 1 ≤ q := by omega
  unfold siteRow
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h1 : (((q : ℝ) ^ 2 + 1) ^ R)⁻¹ ≤ suppKernel q S'.reverse.get {y} {y} := by
    rw [← suppKernel_singleton_reverse hq S' y y]
    exact suppKernel_stay hq hS' y
  have h2 : suppKernel q (S ++ S').reverse.get {x} {y} =
      ∑ U, suppKernel q S.reverse.get {x} U * suppKernel q S'.reverse.get U {y} := by
    rw [List.reverse_append, suppKernel_append, Matrix.mul_apply]
  have h3 : suppKernel q S.reverse.get {x} {y} * suppKernel q S'.reverse.get {y} {y} ≤
      ∑ U, suppKernel q S.reverse.get {x} U * suppKernel q S'.reverse.get U {y} :=
    Finset.single_le_sum (f := fun U => suppKernel q S.reverse.get {x} U * suppKernel q S'.reverse.get U {y})
      (fun U _ => mul_nonneg (suppKernel_get_nonneg hq1 _ _ _) (suppKernel_get_nonneg hq1 _ _ _))
      (mem_univ ({y} : Finset (Fin n)))
  rw [h2]
  refine le_trans (le_of_eq (mul_comm _ _)) (le_trans ?_ h3)
  exact mul_le_mul_of_nonneg_left h1 (suppKernel_get_nonneg hq1 _ _ _)

theorem siteProb_le_mul {q : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (u r : ℕ) :
    siteProb q D σ L u ≤ ((q : ℝ) ^ 2 + 1) ^ (2 * D * r) * siteProb q D σ L (u + r) := by
  have hne : Nonempty (Fin (L ^ D)) := ⟨⟨0, pow_pos (by omega) D⟩⟩
  have hpos : (0 : ℝ) < ((q : ℝ) ^ 2 + 1) ^ (2 * D * r) := by positivity
  rw [siteProb_eq_iSup q σ u, siteProb_eq_iSup q σ (u + r)]
  refine ciSup_le fun x => ?_
  have hr : IsLayered (periods L D σ r).get (2 * D * r) := GridDBrick.brickwork_layered (List.ofFn_get _)
  have h1 := siteRow_append_ge hq (periods L D σ u) hr x
  rw [← periods_add hσ, inv_mul_le_iff₀ hpos] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (le_ciSup (f := fun x => siteRow q (periods L D σ (u + r)) x) (Finite.bddAbove_range _) x) hpos.le)

/-! ## From small sets to small sets -/

private theorem suppKernel_singleton_le {q : ℕ} (hq : 2 ≤ q) (S : List (Edge n)) (x : Fin n) {T : Finset (Fin n)}
    {β : ℕ} (hT : T.card ≤ β) :
    suppKernel q S.get {x} T ≤ ((q : ℝ) ^ 2) ^ β * suppKernel q S.reverse.get T {x} := by
  have hq1 : 1 ≤ q := by omega
  have h1 := one_le_sq_sub_one hq
  have h := suppKernel_reverse q S {x} T
  simp only [Graphical.rho, Finset.card_singleton, pow_one] at h
  have h3 : (0 : ℝ) ≤ (q : ℝ) ^ 2 - 1 := by linarith only [h1]
  have h4 : (q : ℝ) ^ 2 - 1 ≤ (q : ℝ) ^ 2 := sub_le_self _ zero_le_one
  have h2 : ((q : ℝ) ^ 2 - 1) ^ T.card ≤ ((q : ℝ) ^ 2) ^ β :=
    (pow_le_pow_left₀ h3 h4 T.card).trans (pow_le_pow_right₀ (h1.trans h4) hT)
  calc suppKernel q S.get {x} T ≤ ((q : ℝ) ^ 2 - 1) * suppKernel q S.get {x} T :=
        le_mul_of_one_le_left (suppKernel_get_nonneg hq1 _ _ _) h1
    _ = ((q : ℝ) ^ 2 - 1) ^ T.card * suppKernel q S.reverse.get T {x} := h
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (suppKernel_get_nonneg hq1 _ _ _)

/-- The part of the weight that passes through the set `T`. -/
private theorem sum_suppKernel_lowWeight_le {q : ℕ} (hq : 2 ≤ q) (S : List (Edge n)) {m : ℝ}
    (hm : ∀ x, siteRow q S x ≤ m) (hm0 : 0 ≤ m) {β : ℕ} {B : Finset (Fin n)} (hB : B.card ≤ β) (T : Finset (Fin n)) :
    ∑ x, suppKernel q S.get {x} T * lowWeight (q : ℝ) T B ≤
      if T ∈ B.powerset then ((q : ℝ) ^ 2) ^ β * m else 0 := by
  have hq1 : 1 ≤ q := by omega
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hQ : (0 : ℝ) ≤ ((q : ℝ) ^ 2) ^ β := by positivity
  by_cases hT : T ⊆ B
  · rw [ite_eq_left (mem_powerset.2 hT)]
    rcases T.eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · have h1 : ∑ x, suppKernel q S.get {x} T * lowWeight (q : ℝ) T B = 0 := sum_eq_zero fun x _ => by
        rw [h0, suppKernel_get_empty q S (singleton_nonempty x), zero_mul]
      rw [h1]
      exact mul_nonneg hQ hm0
    · have hl : lowWeight (q : ℝ) T B ≤ 1 := by
        rw [lowWeight, ite_eq_left hT]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1')
      calc ∑ x, suppKernel q S.get {x} T * lowWeight (q : ℝ) T B
          ≤ ∑ x, ((q : ℝ) ^ 2) ^ β * suppKernel q S.reverse.get {y} {x} := sum_le_sum fun x _ =>
            (mul_le_of_le_one_right (suppKernel_get_nonneg hq1 _ _ _) hl).trans
              ((suppKernel_singleton_le hq S x ((Finset.card_le_card hT).trans hB)).trans
                (mul_le_mul_of_nonneg_left (suppKernel_get_singleton_anti hq1 S.reverse hy x) hQ))
        _ = ((q : ℝ) ^ 2) ^ β * siteRow q S y := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hm y) hQ
  · rw [ite_eq_right fun h => hT (mem_powerset.1 h)]
    exact le_of_eq (sum_eq_zero fun x _ => by rw [lowWeight, ite_eq_right hT, mul_zero])

/-- **Weight from a small set to small sets**, for every circuit. The hypothesis `1 ≤ n` only excludes a negative `m`
without any site. -/
theorem schedAct_small_le {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (S : List (Edge n)) {m : ℝ}
    (hm : ∀ x, siteRow q S x ≤ m) (β : ℕ) {B : Finset (Fin n)} (hB : B.card ≤ β) :
    schedAct (q : ℝ) S (fun C => if C.Nonempty ∧ C.card ≤ β then 1 else 0) B ≤ 2 ^ β * (q : ℝ) ^ (3 * β) * m := by
  have hq1 : 1 ≤ q := by omega
  have hq1' : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := lt_trans one_pos hq1'
  have hm0 : 0 ≤ m := by
    have h0 : 0 ≤ siteRow q S ⟨0, hn⟩ := sum_nonneg fun y _ => suppKernel_get_nonneg hq1 _ _ _
    exact h0.trans (hm _)
  have hQ : (0 : ℝ) ≤ ((q : ℝ) ^ 2) ^ β := by positivity
  have hqβ : (0 : ℝ) ≤ (q : ℝ) ^ β := by positivity
  have hF : ∀ C : Finset (Fin n), (if C.Nonempty ∧ C.card ≤ β then (1 : ℝ) else 0) ≤
      ∑ x, (q : ℝ) ^ β * lowWeight (q : ℝ) {x} C := by
    intro C
    rw [← mul_sum, sum_lowWeight_singleton]
    by_cases h : C.Nonempty ∧ C.card ≤ β
    · have a0 : 1 ≤ C.card := Finset.card_pos.2 h.1
      have a1 : (1 : ℝ) ≤ C.card := by exact_mod_cast a0
      have a2 : (q : ℝ) ^ C.card ≤ (q : ℝ) ^ β := pow_le_pow_right₀ hq1'.le h.2
      have a3 : (1 : ℝ) ≤ (q : ℝ) ^ β * ((q : ℝ) ^ C.card)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (one_le_div (pow_pos hq0 _)).2 a2
      rw [ite_eq_left h]
      calc (1 : ℝ) ≤ (q : ℝ) ^ β * ((q : ℝ) ^ C.card)⁻¹ := a3
        _ ≤ C.card * ((q : ℝ) ^ β * ((q : ℝ) ^ C.card)⁻¹) := le_mul_of_one_le_left (le_trans zero_le_one a3) a1
        _ = (q : ℝ) ^ β * (C.card * ((q : ℝ) ^ C.card)⁻¹) := by ring
    · rw [ite_eq_right h]
      positivity
  have hlow : ∀ x : Fin n, schedAct (q : ℝ) S (lowWeight (q : ℝ) {x}) B =
      ∑ T, suppKernel q S.get {x} T * lowWeight (q : ℝ) T B := fun x => (suppKernel_low hq1 S {x} B).symm
  calc schedAct (q : ℝ) S (fun C => if C.Nonempty ∧ C.card ≤ β then 1 else 0) B
      ≤ schedAct (q : ℝ) S (fun C => ∑ x, (q : ℝ) ^ β * lowWeight (q : ℝ) {x} C) B := schedAct_mono hq1' S hF B
    _ = ∑ x, (q : ℝ) ^ β * schedAct (q : ℝ) S (lowWeight (q : ℝ) {x}) B :=
        schedAct_sum (q : ℝ) S (univ : Finset (Fin n)) (fun _ => (q : ℝ) ^ β) (fun x => lowWeight (q : ℝ) {x}) B
    _ = (q : ℝ) ^ β * ∑ x, ∑ T, suppKernel q S.get {x} T * lowWeight (q : ℝ) T B := by
        simp only [hlow]
        exact (mul_sum _ _ _).symm
    _ = (q : ℝ) ^ β * ∑ T, ∑ x, suppKernel q S.get {x} T * lowWeight (q : ℝ) T B :=
        congrArg (fun r => (q : ℝ) ^ β * r) Finset.sum_comm
    _ ≤ (q : ℝ) ^ β * ∑ T, if T ∈ B.powerset then ((q : ℝ) ^ 2) ^ β * m else 0 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun T _ => sum_suppKernel_lowWeight_le hq S hm hm0 hB T) hqβ
    _ = (q : ℝ) ^ β * (2 ^ B.card * (((q : ℝ) ^ 2) ^ β * m)) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
    _ ≤ (q : ℝ) ^ β * (2 ^ β * (((q : ℝ) ^ 2) ^ β * m)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hB) (mul_nonneg hQ hm0)) hqβ
    _ = 2 ^ β * (q : ℝ) ^ (3 * β) * m := by ring

end StrongDesign.GridSharp

end
