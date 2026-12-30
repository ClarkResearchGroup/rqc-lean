import Designs.KCopies.Averages.GateRules
import Designs.KCopies.TwoHalves.Lift
import Designs.Model.Windows
import Designs.Operational.AdditiveFromRelative
import Designs.Strong.Relative.BrickworkDesign
import Designs.Weak.ConnectedBlocks.Statement

/-!
# A layer that is fired twice counts once

Two independent Haar gates in a row on the same pair of sites have the law of one Haar gate, and gates on disjoint pairs
commute. So a layer of disjoint gates that is fired twice has the law of the layer fired once, and mirrored brickwork
with `R` connected blocks has the law of brickwork with `R + 1` layers.

* `hasWindows_mirroredBrickwork`: mirrored brickwork has `R` connected blocks.
* `circuitLaw_mirroredBrickwork`: `R ≥ 1` blocks of mirrored brickwork have the law of `R + 1` layers of brickwork.
* `circuitLaw_mirror_chainBrickwork`: `m + 1` layers of brickwork, followed by the same gates in reverse order, have the
  law of `2 m + 1` layers of brickwork.

The law of a list `l` of gates is `circuitLaw q l.get`. `circuitLaw_get_append` turns `l ++ l'` into a convolution.
For lists of disjoint gates, `circuitLaw_get_append_self` says that firing the list twice has the law of firing it once,
and `circuitLaw_get_reverse` that the order of the gates does not matter.
-/

open MeasureTheory

noncomputable section

namespace StrongDesign

open ApproxDesign (circuitLaw gateLaw gateUnitary measurable_gateUnitary)
open StrongKDesign (chainBrickwork chainLayer Touches HasWindowsL)

variable {n q : ℕ}

/-! ## Windows -/

/-- Mirrored brickwork with `R + 1` blocks is two layers of brickwork followed by `R` more blocks. -/
theorem mirroredBrickwork_succ' (n s R : ℕ) :
    mirroredBrickwork n s (R + 1) = chainBrickwork n s 2 ++ mirroredBrickwork n (s + 1) R := by
  have e : (fun j => chainLayer n ((s + (j + 1)) % 2) ++ chainLayer n ((s + (j + 1) + 1) % 2)) =
      fun j => chainLayer n ((s + 1 + j) % 2) ++ chainLayer n ((s + 1 + j + 1) % 2) :=
    funext fun j => by rw [show s + (j + 1) = s + 1 + j by omega]
  have h2 : chainBrickwork n s 2 = chainLayer n (s % 2) ++ chainLayer n ((s + 1) % 2) := by
    rw [StrongKDesign.chainBrickwork_succ, StrongKDesign.chainBrickwork_succ]
    rfl
  unfold mirroredBrickwork
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, h2]
  exact congrArg (fun f => (chainLayer n (s % 2) ++ chainLayer n ((s + 1) % 2)) ++ (List.range R).flatMap f) e

/-- Mirrored brickwork with `R + 1` blocks is `R` blocks followed by two more layers. -/
theorem mirroredBrickwork_succ (n s R : ℕ) :
    mirroredBrickwork n s (R + 1) =
      mirroredBrickwork n s R ++ (chainLayer n ((s + R) % 2) ++ chainLayer n ((s + R + 1) % 2)) := by
  unfold mirroredBrickwork
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- Mirrored brickwork has `R` connected blocks, as a statement about its list of gates. -/
theorem hasWindowsL_mirroredBrickwork (hn : 2 ≤ n) (R : ℕ) :
    ∀ s : ℕ, HasWindowsL (mirroredBrickwork n s R) R IsWindow := by
  induction R with
  | zero => exact fun s => StrongKDesign.hasWindowsL_zero _ _
  | succ R ih =>
    intro s
    obtain ⟨x, B, y, hB, -, h⟩ := StrongKDesign.hasWindowsL_succ.1 (StrongKDesign.hasWindowsL_chainBrickwork hn 1 s)
    refine StrongKDesign.hasWindowsL_succ.2
      ⟨x, B, y ++ mirroredBrickwork n (s + 1) R, hB, StrongKDesign.hasWindowsL_prepend y (ih (s + 1)), ?_⟩
    rw [mirroredBrickwork_succ', show chainBrickwork n s 2 = x ++ (B ++ y) from h]
    simp only [List.append_assoc]

/-- Mirrored brickwork has `R` connected blocks. -/
theorem hasWindows_mirroredBrickwork (hn : 2 ≤ n) (s R : ℕ) :
    HasWindows (mirroredBrickwork n s R).get R IsWindow :=
  (StrongKDesign.hasWindows_get_iff _ _ _).2 (hasWindowsL_mirroredBrickwork hn R s)

/-! ## Two gates -/

/-- Two independent Haar gates in a row on the same pair of sites have the law of one Haar gate. -/
theorem gateLaw_mconv_self (e : Edge n) : gateLaw q e ∗ₘ gateLaw q e = gateLaw q e := by
  have : Measure.IsMulLeftInvariant (haar (Fin q × Fin q)) :=
    inferInstanceAs (Measure.IsMulLeftInvariant (Measure.haarMeasure ⊤))
  have h : haar (Fin q × Fin q) ∗ₘ haar (Fin q × Fin q) = haar (Fin q × Fin q) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_mconv hf]
    simp only [lintegral_mul_left_eq_self, lintegral_const, measure_univ, mul_one]
  have h1 := Measure.map_mconv_monoidHom (μ := haar (Fin q × Fin q)) (ν := haar (Fin q × Fin q))
    (StrongKDesign.gateRep (n := n) e).toMonoidHom (measurable_gateUnitary e)
  rw [h] at h1
  exact h1.symm

/-- Independent gates on disjoint pairs of sites commute. -/
theorem gateLaw_mconv_comm {e f : Edge n} (h : ¬ Touches e f) :
    gateLaw q e ∗ₘ gateLaw q f = gateLaw q f ∗ₘ gateLaw q e := by
  have hm : Measurable fun p : UG (Fin q × Fin q) × UG (Fin q × Fin q) => gateUnitary f p.1 * gateUnitary e p.2 :=
    ((measurable_gateUnitary f).comp measurable_fst).mul ((measurable_gateUnitary e).comp measurable_snd)
  have hc : (fun p : UG (Fin q × Fin q) × UG (Fin q × Fin q) => gateUnitary f p.1 * gateUnitary e p.2) ∘ Prod.swap =
      fun p => gateUnitary e p.1 * gateUnitary f p.2 :=
    funext fun p => Subtype.ext (StrongKDesign.embedGate_comm_of_not_touches h _ _).symm
  have hs : ((haar (Fin q × Fin q)).prod (haar (Fin q × Fin q))).map Prod.swap =
      (haar (Fin q × Fin q)).prod (haar (Fin q × Fin q)) := Measure.prod_swap
  unfold gateLaw
  rw [← Rqc.map_prod_mul (measurable_gateUnitary e) (measurable_gateUnitary f),
    ← Rqc.map_prod_mul (measurable_gateUnitary f) (measurable_gateUnitary e), ← hc,
    ← Measure.map_map hm measurable_swap, hs]

/-! ## The law of a list of gates -/

/-- The law of two lists of gates one after the other. -/
theorem circuitLaw_get_append (l l' : List (Edge n)) :
    circuitLaw q (l ++ l').get = circuitLaw q l'.get ∗ₘ circuitLaw q l.get := by
  rw [← ApproxDesign.circuitLaw_append]
  exact StrongKDesign.circuitLaw_congr
    (by rw [List.ofFn_get, List.ofFn_fin_append, List.ofFn_get, List.ofFn_get])

/-- The law of the empty list of gates. -/
theorem circuitLaw_get_nil : circuitLaw q ([] : List (Edge n)).get = Measure.dirac 1 :=
  ApproxDesign.circuitLaw_zero ([] : List (Edge n)).get

/-- The law of a list of gates with one more gate in front. -/
theorem circuitLaw_get_cons (e : Edge n) (l : List (Edge n)) :
    circuitLaw q (e :: l).get = circuitLaw q l.get ∗ₘ gateLaw q e :=
  ApproxDesign.circuitLaw_succ' (L := l.length) (e :: l).get

/-- The law of a single gate. -/
theorem circuitLaw_get_singleton (e : Edge n) : circuitLaw q [e].get = gateLaw q e := by
  rw [circuitLaw_get_cons, circuitLaw_get_nil, Measure.dirac_one_mconv]

/-- A gate commutes with a list of gates that do not touch it. -/
theorem gateLaw_mconv_circuitLaw_comm {e : Edge n} {l : List (Edge n)} (h : ∀ f ∈ l, ¬ Touches e f) :
    gateLaw q e ∗ₘ circuitLaw q l.get = circuitLaw q l.get ∗ₘ gateLaw q e := by
  induction l with
  | nil => rw [circuitLaw_get_nil, Measure.mconv_dirac_one, Measure.dirac_one_mconv]
  | cons f l ih =>
    rw [circuitLaw_get_cons, ← Measure.mconv_assoc, ih fun g hg => h g (List.mem_cons_of_mem _ hg),
      Measure.mconv_assoc, gateLaw_mconv_comm (h f List.mem_cons_self), Measure.mconv_assoc]

/-- The order of the gates in a list of disjoint gates does not matter: the reversed list has the same law. -/
theorem circuitLaw_get_reverse {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f) :
    circuitLaw q l.reverse.get = circuitLaw q l.get := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.reverse_cons, circuitLaw_get_append, ih hl.2, circuitLaw_get_singleton, circuitLaw_get_cons,
      gateLaw_mconv_circuitLaw_comm hl.1]

/-- The law of a list of disjoint gates is idempotent under convolution. -/
theorem circuitLaw_get_mconv_self {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f) :
    circuitLaw q l.get ∗ₘ circuitLaw q l.get = circuitLaw q l.get := by
  induction l with
  | nil => rw [circuitLaw_get_nil, Measure.dirac_one_mconv]
  | cons e l ih =>
    rw [List.pairwise_cons] at hl
    rw [circuitLaw_get_cons, Measure.mconv_assoc, ← Measure.mconv_assoc (gateLaw q e),
      gateLaw_mconv_circuitLaw_comm hl.1, Measure.mconv_assoc, gateLaw_mconv_self, ← Measure.mconv_assoc, ih hl.2]

/-- **A layer that is fired twice counts once**: for a list of disjoint gates, `l ++ l` has the law of `l`. -/
theorem circuitLaw_get_append_self {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f) :
    circuitLaw q (l ++ l).get = circuitLaw q l.get := by
  rw [circuitLaw_get_append, circuitLaw_get_mconv_self hl]

/-! ## Brickwork -/

/-- The law of brickwork with one more layer. -/
theorem circuitLaw_chainBrickwork_succ (s T : ℕ) :
    circuitLaw q (chainBrickwork n s (T + 1)).get =
      circuitLaw q (chainLayer n ((s + T) % 2)).get ∗ₘ circuitLaw q (chainBrickwork n s T).get := by
  rw [StrongKDesign.chainBrickwork_succ, circuitLaw_get_append]

/-- Firing the last layer of brickwork again changes nothing. -/
theorem circuitLaw_layer_mconv_chainBrickwork (s T : ℕ) :
    circuitLaw q (chainLayer n ((s + T) % 2)).get ∗ₘ circuitLaw q (chainBrickwork n s (T + 1)).get =
      circuitLaw q (chainBrickwork n s (T + 1)).get := by
  rw [circuitLaw_chainBrickwork_succ, ← Measure.mconv_assoc,
    circuitLaw_get_mconv_self (StrongKDesign.pairwise_chainLayer n _)]

/-- `R` blocks of mirrored brickwork, followed by the first layer of the next block, have the law of `R + 1` layers of
brickwork. -/
theorem circuitLaw_layer_mconv_mirroredBrickwork (s R : ℕ) :
    circuitLaw q (chainLayer n ((s + R) % 2)).get ∗ₘ circuitLaw q (mirroredBrickwork n s R).get =
      circuitLaw q (chainBrickwork n s (R + 1)).get := by
  induction R with
  | zero =>
    rw [circuitLaw_chainBrickwork_succ]
    rfl
  | succ R ih =>
    rw [mirroredBrickwork_succ, circuitLaw_get_append, circuitLaw_get_append, Measure.mconv_assoc, ih,
      circuitLaw_chainBrickwork_succ s (R + 1), Nat.add_assoc s R 1, ← Measure.mconv_assoc,
      circuitLaw_get_mconv_self (StrongKDesign.pairwise_chainLayer n _)]

/-- **Mirrored brickwork is brickwork with one new layer per block**: `R ≥ 1` blocks have the law of `R + 1` layers. -/
theorem circuitLaw_mirroredBrickwork (_hq : 1 ≤ q) (s : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    circuitLaw q (mirroredBrickwork n s R).get = circuitLaw q (chainBrickwork n s (R + 1)).get := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le' hR
  rw [mirroredBrickwork_succ, circuitLaw_get_append, circuitLaw_get_append, Measure.mconv_assoc,
    circuitLaw_layer_mconv_mirroredBrickwork, circuitLaw_chainBrickwork_succ s (R + 1), Nat.add_assoc s R 1]

/-- `j` layers of brickwork followed by `m` layers in reverse order, if the parities alternate where the two meet. -/
theorem circuitLaw_reverse_mconv_chainBrickwork (s m : ℕ) : ∀ j : ℕ, j % 2 = (m + 1) % 2 →
    circuitLaw q (chainBrickwork n s m).reverse.get ∗ₘ circuitLaw q (chainBrickwork n s j).get =
      circuitLaw q (chainBrickwork n s (j + m)).get := by
  induction m with
  | zero =>
    intro j _
    have h : circuitLaw q (chainBrickwork n s 0).reverse.get = Measure.dirac 1 := circuitLaw_get_nil
    rw [h, Measure.dirac_one_mconv, Nat.add_zero]
  | succ m ih =>
    intro j hj
    rw [StrongKDesign.chainBrickwork_succ, List.reverse_append, circuitLaw_get_append,
      circuitLaw_get_reverse (StrongKDesign.pairwise_chainLayer n _), Measure.mconv_assoc,
      show (s + m) % 2 = (s + j) % 2 by omega, ← circuitLaw_chainBrickwork_succ, ih (j + 1) (by omega),
      show j + 1 + m = j + (m + 1) by omega]

/-- **Brickwork followed by its mirror image**: `m + 1` layers and then the same gates in reverse order have the law of
`2 m + 1` layers of brickwork. -/
theorem circuitLaw_mirror_chainBrickwork (s m : ℕ) :
    circuitLaw q (chainBrickwork n s (m + 1) ++ (chainBrickwork n s (m + 1)).reverse).get =
      circuitLaw q (chainBrickwork n s (2 * m + 1)).get := by
  have h : (chainBrickwork n s (m + 1)).reverse =
      (chainLayer n ((s + m) % 2)).reverse ++ (chainBrickwork n s m).reverse := by
    rw [StrongKDesign.chainBrickwork_succ, List.reverse_append]
  rw [circuitLaw_get_append, h, circuitLaw_get_append,
    circuitLaw_get_reverse (StrongKDesign.pairwise_chainLayer n _), Measure.mconv_assoc,
    circuitLaw_layer_mconv_chainBrickwork, circuitLaw_reverse_mconv_chainBrickwork s m (m + 1) rfl,
    show m + 1 + m = 2 * m + 1 by omega]

end StrongDesign
