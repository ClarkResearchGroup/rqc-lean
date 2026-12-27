import Designs.LowerBounds.SharpTwoDesign.Chain
import Designs.Model.TwoQueries.LightConeStatement
import Designs.TwoCopies.VoterReduction.Coins
import Designs.TwoCopies.VoterReduction.VoterCoupling

/-!
# The voter model under layers of disjoint gates

A *hole* is a site outside the voter set `D`. In a layer of disjoint gates let `c` be the number of conflicts, the gates with
exactly one site in `D`. Each of them adds one site to `D` with probability `p = q²/(q² + 1)` and removes one otherwise,
independently. As `c` is at most the size of `D` and at most the number of holes, for every layer

* the mean size of `D` grows at most by the factor `2 p`;
* the mean number of holes shrinks at most by the factor `u = 2 (1 - p) = 2/(q² + 1)`;
* the variance is at most `(1 - u²) n`.

The layer need not touch every site.

## Main definitions

* `conflicts D B`: the number of gates of `B` with exactly one site in `D`.
* `holes D`: the number of sites outside `D`.
* `holeRate q = 2/(q² + 1)`, the factor `u`.

## Main results

* `ex_card_sq_layer`, `ex_card_layer`: the first two moments of the size after one layer.
* `sq_layers`: the function `max (c - holes) 0 ^ 2` after any number of layers.
* `ex_card_layers`: the mean size after any number of layers.
* `sq_two_phases`: both together, for the voter model started at one site.
-/

open Finset

noncomputable section

namespace StrongDesign.LayerHoles

open SharpLower

variable {n q : ℕ}

/-! ## The number of conflicts -/

/-- The number of gates of `B` with exactly one site in `D`. -/
def conflicts (D : Finset (Fin n)) : List (Edge n) → ℝ
  | [] => 0
  | e :: B => (if IsConflict D e then 1 else 0) + conflicts D B

theorem conflicts_cons_pos {D : Finset (Fin n)} {e : Edge n} (h : IsConflict D e) (B : List (Edge n)) :
    conflicts D (e :: B) = 1 + conflicts D B := by
  have h1 : conflicts D (e :: B) = (if IsConflict D e then 1 else 0) + conflicts D B := rfl
  rw [h1, ite_eq_left h]

theorem conflicts_cons_neg {D : Finset (Fin n)} {e : Edge n} (h : ¬ IsConflict D e) (B : List (Edge n)) :
    conflicts D (e :: B) = conflicts D B := by
  have h1 : conflicts D (e :: B) = (if IsConflict D e then 1 else 0) + conflicts D B := rfl
  rw [h1, ite_eq_right h, zero_add]

theorem conflicts_nonneg (D : Finset (Fin n)) (B : List (Edge n)) : 0 ≤ conflicts D B := by
  induction B with
  | nil => exact le_rfl
  | cons e B ih =>
    by_cases h : IsConflict D e
    · rw [conflicts_cons_pos h]
      linarith only [ih]
    · rw [conflicts_cons_neg h]
      exact ih

/-- A gate does not change the conflicts of gates that are disjoint from it. -/
theorem conflicts_step (D : Finset (Fin n)) (e : Edge n) (β : Bool) (B : List (Edge n))
    (h : ∀ f ∈ B, GateDisjoint e f) : conflicts (Coins.step D e β) B = conflicts D B := by
  induction B with
  | nil => rfl
  | cons f B ih =>
    have ih' := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨h1, h2, h3, h4⟩ := h f List.mem_cons_self
    have m1 : f.1.1 ∈ Coins.step D e β ↔ f.1.1 ∈ D := Coins.mem_step_iff β (Or.inr ⟨h1.symm, h3.symm⟩)
    have m2 : f.1.2 ∈ Coins.step D e β ↔ f.1.2 ∈ D := Coins.mem_step_iff β (Or.inr ⟨h2.symm, h4.symm⟩)
    have hc : IsConflict (Coins.step D e β) f ↔ IsConflict D f := by
      unfold IsConflict
      rw [m1, m2]
    by_cases hf : IsConflict D f
    · rw [conflicts_cons_pos hf, conflicts_cons_pos (hc.2 hf), ih']
    · rw [conflicts_cons_neg hf, conflicts_cons_neg (fun h' => hf (hc.1 h')), ih']

theorem card_step_true {D : Finset (Fin n)} {e : Edge n} (h : IsConflict D e) :
    ((Coins.step D e true).card : ℝ) = D.card + 1 := by
  have h1 : (Coins.step D e true).card = D.card + 1 := by
    rw [Coins.step_true h]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [insert_eq_of_mem (mem_insert_of_mem h1), card_insert_of_notMem h2]
    · rw [insert_eq_of_mem h2, card_insert_of_notMem h1]
  rw [h1, Nat.cast_add, Nat.cast_one]

theorem card_step_false {D : Finset (Fin n)} {e : Edge n} (h : IsConflict D e) :
    ((Coins.step D e false).card : ℝ) = D.card - 1 := by
  have h1 : (Coins.step D e false).card + 1 = D.card := by
    rw [Coins.step_false h]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : e.1.2 ∉ D.erase e.1.1 := fun h' => h2 (mem_of_mem_erase h')
      rw [erase_eq_of_notMem h3, card_erase_add_one h1]
    · rw [erase_eq_of_notMem h1, card_erase_add_one h2]
  have h2 : ((Coins.step D e false).card : ℝ) + 1 = D.card := by exact_mod_cast h1
  linarith only [h2]

/-- Disjoint conflicts have different sites in `D`. -/
theorem conflicts_le_card (B : List (Edge n)) : ∀ D : Finset (Fin n), B.Pairwise GateDisjoint →
    conflicts D B ≤ D.card := by
  induction B with
  | nil =>
    intro D _
    have h0 : conflicts D ([] : List (Edge n)) = 0 := rfl
    rw [h0]
    exact Nat.cast_nonneg _
  | cons e B ih =>
    intro D hB
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hB
    by_cases h : IsConflict D e
    · have h3 := ih (Coins.step D e false) h2
      rw [conflicts_step D e false B h1, card_step_false h] at h3
      rw [conflicts_cons_pos h]
      linarith only [h3]
    · rw [conflicts_cons_neg h]
      exact ih D h2

/-- The number of sites outside `D`. -/
def holes (D : Finset (Fin n)) : ℝ := (n : ℝ) - D.card

theorem holes_nonneg (D : Finset (Fin n)) : 0 ≤ holes D := by
  have h : (D.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ D).trans_eq (Fintype.card_fin n)
  unfold holes
  linarith only [h]

/-- Disjoint conflicts have different sites outside `D`. -/
theorem conflicts_le_holes (B : List (Edge n)) : ∀ D : Finset (Fin n), B.Pairwise GateDisjoint →
    conflicts D B ≤ holes D := by
  induction B with
  | nil =>
    intro D _
    have h0 : conflicts D ([] : List (Edge n)) = 0 := rfl
    rw [h0]
    exact holes_nonneg D
  | cons e B ih =>
    intro D hB
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hB
    by_cases h : IsConflict D e
    · have h3 := ih (Coins.step D e true) h2
      rw [conflicts_step D e true B h1, holes, card_step_true h] at h3
      rw [conflicts_cons_pos h, holes]
      linarith only [h3]
    · rw [conflicts_cons_neg h]
      exact ih D h2

/-! ## One layer -/

/-- The mean size of the voter set after a layer. -/
theorem ex_card_layer (B : List (Edge n)) : ∀ D : Finset (Fin n), B.Pairwise GateDisjoint →
    Coins.ex q B D (fun D' => (D'.card : ℝ)) = D.card + (2 * coefP q - 1) * conflicts D B := by
  induction B with
  | nil =>
    intro D _
    have h1 : Coins.ex q ([] : List (Edge n)) D (fun D' => (D'.card : ℝ)) = D.card := rfl
    have h2 : conflicts D ([] : List (Edge n)) = 0 := rfl
    rw [h1, h2, mul_zero, add_zero]
  | cons e B ih =>
    intro D hB
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hB
    by_cases h : IsConflict D e
    · rw [Coins.ex_cons, ih _ h2, ih _ h2, conflicts_step D e true B h1, conflicts_step D e false B h1,
        card_step_true h, card_step_false h, conflicts_cons_pos h]
      ring
    · rw [Coins.ex_cons, Coins.step_of_not_conflict h, Coins.step_of_not_conflict h, ih _ h2, conflicts_cons_neg h]
      ring

/-- The mean square distance of the size of the voter set after a layer from any number `y`. -/
theorem ex_card_sq_layer (y : ℝ) (B : List (Edge n)) : ∀ D : Finset (Fin n), B.Pairwise GateDisjoint →
    Coins.ex q B D (fun D' => ((D'.card : ℝ) - y) ^ 2) =
      (D.card + (2 * coefP q - 1) * conflicts D B - y) ^ 2 + (1 - (2 * coefP q - 1) ^ 2) * conflicts D B := by
  induction B with
  | nil =>
    intro D _
    have h1 : Coins.ex q ([] : List (Edge n)) D (fun D' => ((D'.card : ℝ) - y) ^ 2) = ((D.card : ℝ) - y) ^ 2 := rfl
    have h2 : conflicts D ([] : List (Edge n)) = 0 := rfl
    rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero]
  | cons e B ih =>
    intro D hB
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hB
    by_cases h : IsConflict D e
    · rw [Coins.ex_cons, ih _ h2, ih _ h2, conflicts_step D e true B h1, conflicts_step D e false B h1,
        card_step_true h, card_step_false h, conflicts_cons_pos h]
      ring
    · rw [Coins.ex_cons, Coins.step_of_not_conflict h, Coins.step_of_not_conflict h, ih _ h2, conflicts_cons_neg h]
      ring

/-- A gate list of the voter model as an averaging operator. -/
theorem isMarkov_ex (q : ℕ) (B : List (Edge n)) :
    IsMarkov (fun _ : Finset (Fin n) => True) (fun F D => Coins.ex q B D F) where
  mono F G h D _ := Coins.ex_mono q B D fun D' => h D' trivial
  const c D := Coins.ex_const q B D c
  linear a b F G D := (Coins.ex_add q B D (fun y => a * F y) (fun y => b * G y)).trans
    (congrArg₂ (· + ·) (Coins.ex_smul q B D a F) (Coins.ex_smul q B D b G))

/-- The factor by which a layer shrinks the number of holes at most, `2/(q² + 1)`. -/
def holeRate (q : ℕ) : ℝ := 2 * coefB q

theorem two_mul_coefP (q : ℕ) : 2 * coefP q - 1 = 1 - holeRate q := by
  have h := Graphical.one_sub_coefP q
  rw [holeRate, ← h]
  ring

theorem holeRate_pos (q : ℕ) : 0 < holeRate q := by
  have h : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos
  have h1 : holeRate q = 2 * (1 / ((q : ℝ) ^ 2 + 1)) := rfl
  rw [h1]
  exact mul_pos two_pos (div_pos one_pos h)

theorem holeRate_le (hq : 2 ≤ q) : holeRate q ≤ 2 / 5 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (5 : ℝ) ≤ (q : ℝ) ^ 2 + 1 := by nlinarith only [hq']
  have h2 : 1 / ((q : ℝ) ^ 2 + 1) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h1
  have h3 : holeRate q = 2 * (1 / ((q : ℝ) ^ 2 + 1)) := rfl
  rw [h3]
  linarith only [h2]

theorem ex_holes_layer {B : List (Edge n)} (hB : B.Pairwise GateDisjoint) (D : Finset (Fin n)) :
    Coins.ex q B D (fun D' => holes D') = holes D - (1 - holeRate q) * conflicts D B := by
  have e : Coins.ex q B D (fun D' => holes D') = Coins.ex q B D (fun D' => (-1) * (D'.card : ℝ) + n) :=
    Coins.ex_congr q B D fun D' => by
      unfold holes
      ring
  have h : Coins.ex q B D (fun D' => (-1) * (D'.card : ℝ) + n) =
      (-1) * Coins.ex q B D (fun D' => (D'.card : ℝ)) + n := (isMarkov_ex q B).affine (-1) n (fun D' => (D'.card : ℝ)) D
  rw [e, h, ex_card_layer B D hB, two_mul_coefP, holes]
  ring

/-- The mean number of holes shrinks at most by the factor `holeRate q`. -/
theorem holes_drift (hq : 2 ≤ q) {B : List (Edge n)} (hB : B.Pairwise GateDisjoint) (D : Finset (Fin n)) :
    holeRate q * holes D ≤ Coins.ex q B D (fun D' => holes D') := by
  rw [ex_holes_layer (q := q) hB D]
  have h1 := holeRate_le hq
  have h2 := mul_le_mul_of_nonneg_left (conflicts_le_holes B D hB) (show 0 ≤ 1 - holeRate q by linarith only [h1])
  linarith only [h2]

/-- The variance of the number of holes after one layer. -/
theorem holes_var (hq : 2 ≤ q) {B : List (Edge n)} (hB : B.Pairwise GateDisjoint) (D : Finset (Fin n)) :
    Coins.ex q B D (fun D' => (holes D' - Coins.ex q B D (fun D' => holes D')) ^ 2) ≤ (1 - holeRate q ^ 2) * n := by
  have h0 := holeRate_pos q
  have h1 := holeRate_le hq
  rw [ex_holes_layer (q := q) hB D]
  have e : Coins.ex q B D (fun D' => (holes D' - (holes D - (1 - holeRate q) * conflicts D B)) ^ 2) =
      Coins.ex q B D (fun D' => ((D'.card : ℝ) - (D.card + (1 - holeRate q) * conflicts D B)) ^ 2) :=
    Coins.ex_congr q B D fun D' => by
      unfold holes
      ring
  have h2 := ex_card_sq_layer (q := q) (D.card + (1 - holeRate q) * conflicts D B) B D hB
  rw [two_mul_coefP, sub_self, zero_pow two_ne_zero, zero_add] at h2
  rw [e, h2]
  have h3 : conflicts D B ≤ n := by
    have h4 := conflicts_le_holes B D hB
    have h5 : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
    unfold holes at h4
    linarith only [h4, h5]
  have h6 : 0 ≤ 1 - (1 - holeRate q) ^ 2 := by nlinarith only [h0, h1]
  have h7 : 1 - (1 - holeRate q) ^ 2 ≤ 1 - holeRate q ^ 2 := by nlinarith only [h0, h1]
  exact (mul_le_mul_of_nonneg_left h3 h6).trans (mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg n))

/-- The mean size of the voter set grows at most by the factor `2 p`. -/
theorem card_growth (hq : 2 ≤ q) {B : List (Edge n)} (hB : B.Pairwise GateDisjoint) (D : Finset (Fin n)) :
    Coins.ex q B D (fun D' => (D'.card : ℝ)) ≤ 2 * coefP q * D.card := by
  have h1 := holeRate_le hq
  have h2 := two_mul_coefP q
  have h3 := mul_le_mul_of_nonneg_left (conflicts_le_card B D hB)
    (show 0 ≤ 2 * coefP q - 1 by linarith only [h1, h2])
  rw [ex_card_layer B D hB]
  linarith only [h3]

/-! ## Any number of layers -/

/-- The mean size after any number of layers. -/
theorem ex_card_layers (hq : 2 ≤ q) (Ls : List (List (Edge n))) : (∀ M ∈ Ls, M.Pairwise GateDisjoint) →
    ∀ D : Finset (Fin n), Coins.ex q Ls.flatten D (fun D' => (D'.card : ℝ)) ≤ (2 * coefP q) ^ Ls.length * D.card := by
  induction Ls with
  | nil =>
    intro _ D
    have h1 : Coins.ex q ([] : List (List (Edge n))).flatten D (fun D' => (D'.card : ℝ)) = D.card := rfl
    have h2 : (2 * coefP q) ^ ([] : List (List (Edge n))).length * (D.card : ℝ) = D.card := by
      rw [List.length_nil, pow_zero, one_mul]
    exact (h1.trans h2.symm).le
  | cons M Ls ih =>
    intro hL D
    have ih' := ih fun M' hM' => hL M' (List.mem_cons_of_mem _ hM')
    have hp : 0 ≤ 2 * coefP q := mul_nonneg two_pos.le (Coins.coefP_nonneg q)
    rw [List.flatten_cons, Coins.ex_append, List.length_cons]
    have h1 : Coins.ex q M D (fun V => Coins.ex q Ls.flatten V (fun D' => (D'.card : ℝ))) ≤
        Coins.ex q M D (fun V => (2 * coefP q) ^ Ls.length * (V.card : ℝ)) := Coins.ex_mono q M D ih'
    have h2 : Coins.ex q M D (fun V => (2 * coefP q) ^ Ls.length * (V.card : ℝ)) =
        (2 * coefP q) ^ Ls.length * Coins.ex q M D (fun V => (V.card : ℝ)) :=
      Coins.ex_smul q M D _ fun V => (V.card : ℝ)
    have h3 := mul_le_mul_of_nonneg_left (card_growth hq (hL M List.mem_cons_self) D) (pow_nonneg hp Ls.length)
    rw [h2] at h1
    refine (h1.trans h3).trans_eq ?_
    rw [pow_succ (2 * coefP q) Ls.length]
    ring

/-- The holes after any number of layers: the mean of `max (c - holes) 0 ^ 2`. -/
theorem sq_layers (hq : 2 ≤ q) (c : ℝ) (Ls : List (List (Edge n))) : (∀ M ∈ Ls, M.Pairwise GateDisjoint) →
    ∀ D : Finset (Fin n), Coins.ex q Ls.flatten D (fun D' => (max (c - holes D') 0) ^ 2) ≤
      (max (c - holeRate q ^ Ls.length * holes D) 0) ^ 2 + n * (1 - (holeRate q ^ Ls.length) ^ 2) := by
  induction Ls with
  | nil =>
    intro _ D
    have h1 : Coins.ex q ([] : List (List (Edge n))).flatten D (fun D' => (max (c - holes D') 0) ^ 2) =
        (max (c - holes D) 0) ^ 2 := rfl
    have h2 : (max (c - holeRate q ^ ([] : List (List (Edge n))).length * holes D) 0) ^ 2 +
        n * (1 - (holeRate q ^ ([] : List (List (Edge n))).length) ^ 2) = (max (c - holes D) 0) ^ 2 := by
      rw [List.length_nil, pow_zero, one_mul, one_pow, sub_self, mul_zero, add_zero]
    exact (h1.trans h2.symm).le
  | cons M Ls ih =>
    intro hL D
    have ih' := ih fun M' hM' => hL M' (List.mem_cons_of_mem _ hM')
    have hM := hL M List.mem_cons_self
    obtain ⟨a, ha⟩ : ∃ a, a = holeRate q ^ Ls.length := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by
      rw [ha]
      exact pow_nonneg (holeRate_pos q).le _
    rw [← ha] at ih'
    rw [List.flatten_cons, Coins.ex_append, List.length_cons, pow_succ (holeRate q) Ls.length, ← ha]
    have h1 : Coins.ex q M D (fun V => Coins.ex q Ls.flatten V (fun D' => (max (c - holes D') 0) ^ 2)) ≤
        Coins.ex q M D (fun V => (max (c - a * holes V) 0) ^ 2 + n * (1 - a ^ 2)) := Coins.ex_mono q M D ih'
    have h2 : Coins.ex q M D (fun V => (max (c - a * holes V) 0) ^ 2 + n * (1 - a ^ 2)) =
        Coins.ex q M D (fun V => (max (c - a * holes V) 0) ^ 2) + n * (1 - a ^ 2) :=
      (Coins.ex_add q M D (fun V => (max (c - a * holes V) 0) ^ 2) (fun _ => n * (1 - a ^ 2))).trans
        (congrArg₂ (· + ·) rfl (Coins.ex_const q M D _))
    have h3 : Coins.ex q M D (fun V => (max (c - a * holes V) 0) ^ 2) ≤
        (max (c - a * holeRate q * holes D) 0) ^ 2 + a ^ 2 * ((1 - holeRate q ^ 2) * n) :=
      (isMarkov_ex q M).sq_step (z := fun D' => holes D') (x := D) trivial (holes_drift hq hM D) (holes_var hq hM D)
        ha0 c
    rw [h2] at h1
    have h4 : (n : ℝ) * (1 - (a * holeRate q) ^ 2) = a ^ 2 * ((1 - holeRate q ^ 2) * n) + n * (1 - a ^ 2) := by ring
    rw [h4]
    linarith only [h1, h3]

/-- **Two phases.** After `s` layers from one site the voter set has at most `n / 2` sites, except with probability of order
`(2p)^s / n`. If `u^r n / 2 ≥ c`, then `r` more layers leave about `c` holes. -/
theorem sq_two_phases (hq : 2 ≤ q) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) {s r : ℕ} (hc : c ≤ holeRate q ^ r * (n / 2))
    {Ls : List (List (Edge n))} (hL : ∀ M ∈ Ls, M.Pairwise GateDisjoint) (hlen : Ls.length = s + r) (x : Fin n) :
    Coins.ex q Ls.flatten {x} (fun D => (max (c - holes D) 0) ^ 2) ≤
      c ^ 2 * (2 / n) * (2 * coefP q) ^ s + n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hu0 := holeRate_pos q
  have l1 : (Ls.take s).length = s := by
    rw [List.length_take]
    omega
  have l2 : (Ls.drop s).length = r := by
    rw [List.length_drop]
    omega
  have hsplit : Ls.flatten = (Ls.take s).flatten ++ (Ls.drop s).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hL1 : ∀ M ∈ Ls.take s, M.Pairwise GateDisjoint := fun M hM => hL M (List.mem_of_mem_take hM)
  have hL2 : ∀ M ∈ Ls.drop s, M.Pairwise GateDisjoint := fun M hM => hL M (List.mem_of_mem_drop hM)
  obtain ⟨a, ha⟩ : ∃ a, a = holeRate q ^ r := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact pow_nonneg hu0.le _
  rw [← ha] at hc
  have hw : 0 ≤ c ^ 2 * (2 / n) := mul_nonneg (sq_nonneg c) (div_nonneg two_pos.le hn0.le)
  -- the second phase from any set
  have hpt : ∀ V : Finset (Fin n), Coins.ex q (Ls.drop s).flatten V (fun D => (max (c - holes D) 0) ^ 2) ≤
      c ^ 2 * (2 / n) * V.card + n := by
    intro V
    have h1 := sq_layers hq c (Ls.drop s) hL2 V
    rw [l2, ← ha] at h1
    have h2 : (n : ℝ) * (1 - a ^ 2) ≤ n := by
      have := mul_nonneg hn0.le (sq_nonneg a)
      linarith only [this]
    have h3 : (max (c - a * holes V) 0) ^ 2 ≤ c ^ 2 * (2 / n) * V.card := by
      rcases le_total (V.card : ℝ) (n / 2) with h4 | h4
      · have h5 : (n : ℝ) / 2 ≤ holes V := by
          unfold holes
          linarith only [h4]
        have h6 := mul_le_mul_of_nonneg_left h5 ha0
        have h7 : c - a * holes V ≤ 0 := by linarith only [h6, hc]
        rw [max_eq_right h7, zero_pow two_ne_zero]
        exact mul_nonneg hw (Nat.cast_nonneg _)
      · have h5 : c - a * holes V ≤ c := by
          have := mul_nonneg ha0 (holes_nonneg V)
          linarith only [this]
        refine (max_sq_le h5).trans ?_
        have h6 : 1 ≤ 2 / (n : ℝ) * V.card := by
          have h7 : 2 / (n : ℝ) * (n / 2) = 1 := by
            rw [div_mul_div_comm, mul_comm (2 : ℝ) (n : ℝ)]
            exact div_self (mul_pos hn0 two_pos).ne'
          have h8 := mul_le_mul_of_nonneg_left h4 (div_nonneg two_pos.le hn0.le)
          linarith only [h7, h8]
        have h9 := mul_le_mul_of_nonneg_left h6 (sq_nonneg c)
        linarith only [h9]
    linarith only [h1, h2, h3]
  rw [hsplit, Coins.ex_append]
  have h1 : Coins.ex q (Ls.take s).flatten {x}
      (fun V => Coins.ex q (Ls.drop s).flatten V (fun D => (max (c - holes D) 0) ^ 2)) ≤
        Coins.ex q (Ls.take s).flatten {x} (fun V => c ^ 2 * (2 / n) * (V.card : ℝ) + n) :=
    Coins.ex_mono q _ _ hpt
  have h2 : Coins.ex q (Ls.take s).flatten {x} (fun V => c ^ 2 * (2 / n) * (V.card : ℝ) + n) =
      c ^ 2 * (2 / n) * Coins.ex q (Ls.take s).flatten {x} (fun V => (V.card : ℝ)) + n :=
    (isMarkov_ex q (Ls.take s).flatten).affine (c ^ 2 * (2 / n)) n (fun V => (V.card : ℝ)) {x}
  have h3 := ex_card_layers hq (Ls.take s) hL1 {x}
  rw [l1, card_singleton, Nat.cast_one, mul_one] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hw
  rw [h2] at h1
  linarith only [h1, h4]

end StrongDesign.LayerHoles

end
