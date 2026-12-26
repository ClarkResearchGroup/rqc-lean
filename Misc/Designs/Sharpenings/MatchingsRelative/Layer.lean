import Designs.LowerBounds.WeakRelative.Characters
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeLayer
import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters
import Misc.Designs.Sharpenings.MatchingsRelative.MatchingAverage
import Misc.Designs.Sharpenings.MatchingsRelative.SetChain

/-!
# Characters under layers of random perfect matchings

A character `χ_A` pulled back through a gate is a mixture of characters of sets that differ from `A` on the two sites of
the gate (`setStep`). For a layer of disjoint gates the result is a product over the gates. Averaged over the matching,
the function `ζ ^ |A|` contracts to at most `ζ' ^ |A|`, `ζ' - 1 = (1/(q² + 1) + α) (ζ² - 1)`, as long as
`|A| ≤ α (n - |A|)`. The last layer dominates all signs, at the price of starting from `ζ = √(q² + 2)`; after that
`ζ - 1` decreases by the factor `2 (1/(q² + 1) + α)` in every layer. Sets of more than `m` sites are compared with
`(q²) ^ |A|`, which no gate changes.

## Main results

* `setRun_matchLayer`: one layer applied to a product function is a product over the gates.
* `exists_dom_layers`: `t + 1` layers applied to the signed product function of a configuration have a majorant that is
  at most `(1 + 13 λ^(t-1)) ^ |A|`, `λ = 2 (1/(q² + 1) + m/(n - m))`, plus a term for large sets.
-/

open Finset

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign Real

variable {n : ℕ} {q : ℝ}

/-! ## A layer of disjoint gates -/

/-- The factor of the gate `e` in the image of `siteProd z` under a layer of disjoint gates. -/
private def gateVal (q : ℝ) (z : Fin n → ℝ) (A : Finset (Fin n)) (e : Edge n) : ℝ :=
  pairWt (1 + 1 / (q ^ 2 + 1) * (z e.1.1 * z e.1.2 - 1)) (1 + (z e.1.1 * z e.1.2 - 1)) A e

private theorem gateVal_eq (q : ℝ) (z : Fin n → ℝ) (A : Finset (Fin n)) (e : Edge n) :
    gateVal q z A e = if e.1.1 ∈ A ↔ e.1.2 ∈ A then (if e.1.1 ∈ A then z e.1.1 * z e.1.2 else 1)
      else 1 / (q ^ 2 + 1) * (z e.1.1 * z e.1.2) + (1 - 1 / (q ^ 2 + 1)) := by
  unfold gateVal pairWt
  by_cases h1 : e.1.1 ∈ A
  · by_cases h2 : e.1.2 ∈ A
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (iff_of_true h1 h2), ite_eq_left h1]
      ring
    · have h : ¬(e.1.1 ∈ A ↔ e.1.2 ∈ A) := fun h => h2 (h.1 h1)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h]
      ring
  · by_cases h2 : e.1.2 ∈ A
    · have h : ¬(e.1.1 ∈ A ↔ e.1.2 ∈ A) := fun h => h1 (h.2 h2)
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (iff_of_false h1 h2), ite_eq_right h1]

/-- The part of the product that belongs to the gate `e`, if the other gates `S` do not touch the sites of `e` and `B`
differs from `A` at most on these two sites. -/
private theorem free_step {e : Edge n} {S : List (Edge n)} (h : ∀ g ∈ S, GDisj e g) (z : Fin n → ℝ)
    {A B : Finset (Fin n)} (hB : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ B ↔ x ∈ A)) :
    (∏ i ∈ freeSites B S, z i) * (S.map (gateVal q z B)).prod =
      (if e.1.1 ∈ B then z e.1.1 else 1) * (if e.1.2 ∈ B then z e.1.2 else 1) *
        ((∏ i ∈ freeSites A (e :: S), z i) * (S.map (gateVal q z A)).prod) := by
  have h1 : e.1.1 ∈ freeSites B S ↔ e.1.1 ∈ B := by
    rw [freeSites, mem_filter]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, fun g hg => ⟨(h g hg).1.symm, (h g hg).2.1.symm⟩⟩⟩
  have h2 : e.1.2 ∈ freeSites B S ↔ e.1.2 ∈ B := by
    rw [freeSites, mem_filter]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, fun g hg => ⟨(h g hg).2.2.1.symm, (h g hg).2.2.2.symm⟩⟩⟩
  have h3 : ((freeSites B S).erase e.1.1).erase e.1.2 = freeSites A (e :: S) := by
    ext x
    rw [mem_erase, mem_erase, freeSites, mem_filter, freeSites, mem_filter, List.forall_mem_cons]
    constructor
    · rintro ⟨x2, x1, hx, hS⟩
      exact ⟨(hB x x1 x2).1 hx, ⟨x1.symm, x2.symm⟩, hS⟩
    · rintro ⟨hx, ⟨x1, x2⟩, hS⟩
      exact ⟨x2.symm, x1.symm, (hB x x1.symm x2.symm).2 hx, hS⟩
  have h4 : S.map (gateVal q z B) = S.map (gateVal q z A) := by
    refine List.map_congr_left fun g hg => ?_
    obtain ⟨a1, a2, a3, a4⟩ := h g hg
    have b1 := hB g.1.1 a1.symm a3.symm
    have b2 := hB g.1.2 a2.symm a4.symm
    simp only [gateVal, pairWt, b1, b2]
  rw [WeakRelativeLower.prod_split_two (freeSites B S) z e.2, h3, h4]
  simp only [h1, h2]
  ring

private theorem setRun_siteProd (q : ℝ) (z : Fin n → ℝ) (S : List (Edge n)) (hS : S.Pairwise GDisj) :
    ∀ A, setRun q (siteProd z) S A = (∏ i ∈ freeSites A S, z i) * (S.map (gateVal q z A)).prod := by
  induction S with
  | nil =>
    intro A
    simp [setRun, siteProd, freeSites]
  | cons e S ih =>
    intro A
    obtain ⟨h, hS'⟩ := List.pairwise_cons.1 hS
    replace ih := ih hS'
    rw [List.map_cons, List.prod_cons, gateVal_eq]
    change setStep q e (setRun q (siteProd z) S) A = _
    rw [setStep]
    by_cases hc : e.1.1 ∈ A ↔ e.1.2 ∈ A
    · rw [ite_eq_left hc, ite_eq_left hc, ih A, free_step h z (A := A) (B := A) fun _ _ _ => Iff.rfl]
      by_cases h1 : e.1.1 ∈ A
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (hc.1 h1)]
        ring
      · have h2 : e.1.2 ∉ A := fun h2 => h1 (hc.2 h2)
        rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]
        ring
    · have hB1 : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ insert e.1.1 (insert e.1.2 A) ↔ x ∈ A) := by
        intro x x1 x2
        rw [mem_insert, mem_insert, or_iff_right x1, or_iff_right x2]
      have hB2 : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ (A.erase e.1.1).erase e.1.2 ↔ x ∈ A) := by
        intro x x1 x2
        rw [mem_erase, mem_erase, and_iff_right x2, and_iff_right x1]
      have m1 : e.1.1 ∈ insert e.1.1 (insert e.1.2 A) := mem_insert_self _ _
      have m2 : e.1.2 ∈ insert e.1.1 (insert e.1.2 A) := mem_insert_of_mem (mem_insert_self _ _)
      have m3 : e.1.1 ∉ (A.erase e.1.1).erase e.1.2 := fun hh => notMem_erase _ _ (mem_of_mem_erase hh)
      have m4 : e.1.2 ∉ (A.erase e.1.1).erase e.1.2 := notMem_erase _ _
      rw [ite_eq_right hc, ite_eq_right hc, ih (insert e.1.1 (insert e.1.2 A)), ih ((A.erase e.1.1).erase e.1.2),
        free_step h z hB1, free_step h z hB2, ite_eq_left m1, ite_eq_left m2, ite_eq_right m3, ite_eq_right m4]
      ring

private theorem setRun_layer (hn : Even n) (q : ℝ) (z : Fin n → ℝ) (v : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    setRun q (siteProd z) (matchLayer v) A = ((matchLayer v).map (gateVal q z A)).prod := by
  rw [setRun_siteProd q z _ (matchLayer_pairwise v) A, freeSites_matchLayer hn, prod_empty, one_mul]

/-- **One layer applied to a product function.** Each gate contributes a factor that depends on how many of its two
sites lie in `A`. -/
theorem setRun_matchLayer (hn : Even n) (q : ℝ) (z : Fin n → ℝ) (v : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    setRun q (siteProd z) (matchLayer v) A = ((matchLayer v).map fun e =>
      if e.1.1 ∈ A ↔ e.1.2 ∈ A then (if e.1.1 ∈ A then z e.1.1 * z e.1.2 else 1)
      else 1 / (q ^ 2 + 1) * (z e.1.1 * z e.1.2) + (1 - 1 / (q ^ 2 + 1))).prod :=
  (setRun_layer hn q z v A).trans
    (congrArg List.prod (List.map_congr_left fun e _ => gateVal_eq q z A e))

/-! ## Powers of the size of the set -/

private theorem siteProd_const (c : ℝ) (A : Finset (Fin n)) : siteProd (fun _ => c) A = c ^ A.card :=
  prod_const c

private theorem setStep_pow_le {c : ℝ} (h1 : 1 ≤ c) (h2 : c ≤ q ^ 2) (e : Edge n) (A : Finset (Fin n)) :
    setStep q e (siteProd fun _ => c) A ≤ c ^ A.card := by
  have hp : (0 : ℝ) < q ^ 2 + 1 := by positivity
  have hs : 1 / (q ^ 2 + 1) * (c + 1) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hp]
    linarith only [h2]
  rw [setStep]
  by_cases hc : e.1.1 ∈ A ↔ e.1.2 ∈ A
  · rw [ite_eq_left hc, siteProd_const]
  rw [ite_eq_right hc, siteProd_const, siteProd_const]
  obtain ⟨m, hm, hi, he⟩ : ∃ m, A.card = m + 1 ∧ (insert e.1.1 (insert e.1.2 A)).card = m + 2 ∧
      ((A.erase e.1.1).erase e.1.2).card = m := by
    by_cases a : e.1.1 ∈ A
    · have b : e.1.2 ∉ A := fun b => hc (iff_of_true a b)
      have h := card_erase_add_one a
      refine ⟨(A.erase e.1.1).card, h.symm, ?_, ?_⟩
      · rw [insert_eq_of_mem (mem_insert_of_mem a), card_insert_of_notMem b]
        omega
      · have b' : e.1.2 ∉ A.erase e.1.1 := fun hh => b (mem_of_mem_erase hh)
        rw [erase_eq_of_notMem b']
    · have b : e.1.2 ∈ A := by
        by_contra b
        exact hc (iff_of_false a b)
      have h := card_erase_add_one b
      refine ⟨(A.erase e.1.2).card, h.symm, ?_, ?_⟩
      · rw [insert_eq_of_mem b, card_insert_of_notMem a]
        omega
      · rw [erase_eq_of_notMem a]
  rw [hm, hi, he]
  generalize 1 / (q ^ 2 + 1) = s at hs ⊢
  have hg : s * (c * c) + (1 - s) ≤ c := by
    nlinarith only [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hs)]
  calc s * c ^ (m + 2) + (1 - s) * c ^ m = c ^ m * (s * (c * c) + (1 - s)) := by ring
    _ ≤ c ^ m * c := mul_le_mul_of_nonneg_left hg (pow_nonneg (by linarith only [h1]) m)
    _ = c ^ (m + 1) := (pow_succ c m).symm

private theorem setRun_pow_le {c : ℝ} (h1 : 1 ≤ c) (h2 : c ≤ q ^ 2) (S : List (Edge n)) :
    ∀ A, setRun q (siteProd fun _ => c) S A ≤ c ^ A.card := by
  have hs0 : (0 : ℝ) ≤ 1 / (q ^ 2 + 1) := by positivity
  have hs1 : 1 / (q ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [sq_nonneg q]
  induction S with
  | nil => exact fun A => (siteProd_const c A).le
  | cons e S ih =>
    intro A
    refine le_trans ?_ (setStep_pow_le h1 h2 e A)
    change setStep q e (setRun q (siteProd fun _ => c) S) A ≤ _
    have ih' : ∀ B, setRun q (siteProd fun _ => c) S B ≤ siteProd (fun _ => c) B :=
      fun B => (ih B).trans_eq (siteProd_const c B).symm
    unfold setStep
    split_ifs
    · exact ih' A
    · exact add_le_add (mul_le_mul_of_nonneg_left (ih' _) hs0) (mul_le_mul_of_nonneg_left (ih' _) (sub_nonneg.2 hs1))

/-- With `Q = q²`, `s = 1/(Q + 1)`, `x = ζ² - 1`: the new base `ζ' = 1 + (s + α) x` satisfies `ζ'² ≤ ζ²`. -/
private theorem rate_sq_le {Q s α x : ℝ} (hQ : 4 ≤ Q) (hs0 : 0 ≤ s) (hs : s * (Q + 1) = 1) (hα0 : 0 ≤ α)
    (hα : 20 * α ≤ s) (hx0 : 0 ≤ x) (hx : x ≤ Q + 1) :
    (1 + (s + α) * x) * (1 + (s + α) * x) ≤ 1 + x := by
  have h1 : s * x ≤ 1 := (mul_le_mul_of_nonneg_left hx hs0).trans_eq hs
  have h2 : s ≤ 1 / 5 := by nlinarith only [hs, mul_nonneg hs0 (sub_nonneg.2 hQ)]
  have h3 : 20 * α * x ≤ s * x := mul_le_mul_of_nonneg_right hα hx0
  have hc : (s + α) * x ≤ 21 / 20 := by nlinarith only [h1, h3]
  have h4 : (s + α) * ((s + α) * x) ≤ (s + α) * (21 / 20) := mul_le_mul_of_nonneg_left hc (add_nonneg hs0 hα0)
  have h5 : (s + α) * 2 + (s + α) * ((s + α) * x) ≤ 1 := by linarith only [h4, h2, hα]
  nlinarith only [mul_le_mul_of_nonneg_right h5 hx0]

/-- One layer contracts `ζ ^ |A|` on sets of at most `n/2` sites with `w ≤ α (n - w)` for `w < |A|`. -/
private theorem permAvg_layer_le (hq : 2 ≤ q) (hn : Even n) {ζ α : ℝ} (h1 : 1 ≤ ζ) (hζ : ζ * ζ ≤ q ^ 2 + 2)
    (hα0 : 0 ≤ α) (hα : 20 * α ≤ 1 / (q ^ 2 + 1)) (A : Finset (Fin n)) (hA : 2 * A.card ≤ n)
    (ha : ∀ w < A.card, (w : ℝ) ≤ α * (n - w)) :
    permAvg n (fun v => setRun q (siteProd fun _ => ζ) (matchLayer v) A) ≤
      (1 + (1 / (q ^ 2 + 1) + α) * (ζ * ζ - 1)) ^ A.card := by
  have hQ : (4 : ℝ) ≤ q ^ 2 := by nlinarith only [hq]
  have hs0 : (0 : ℝ) ≤ 1 / (q ^ 2 + 1) := by positivity
  have hs : 1 / (q ^ 2 + 1) * (q ^ 2 + 1) = 1 := one_div_mul_cancel (by positivity)
  have hx0 : 0 ≤ ζ * ζ - 1 := by nlinarith only [h1]
  have hB := rate_sq_le hQ hs0 hs hα0 hα hx0 (by linarith only [hζ])
  have hrun : ∀ v : Equiv.Perm (Fin n), setRun q (siteProd fun _ => ζ) (matchLayer v) A =
      ((matchLayer v).map (pairWt (1 + 1 / (q ^ 2 + 1) * (ζ * ζ - 1)) (1 + (ζ * ζ - 1)) A)).prod :=
    fun v => setRun_layer hn q _ v A
  simp only [hrun]
  generalize 1 / (q ^ 2 + 1) = s at hs0 hB ⊢
  generalize ζ * ζ - 1 = x at hx0 hB ⊢
  have hsx : 0 ≤ s * x := mul_nonneg hs0 hx0
  have hαx : 0 ≤ α * x := mul_nonneg hα0 hx0
  have hgB : 1 + s * x ≤ 1 + (s + α) * x := by nlinarith only [hαx]
  have hB1 : 1 ≤ 1 + (s + α) * x := by linarith only [hsx, hgB]
  have hgB1 : 1 ≤ (1 + s * x) * (1 + (s + α) * x) := one_le_mul_of_one_le_of_one_le (by linarith only [hsx]) hB1
  refine permAvg_prod_pairWt_le hn (a := α) (by linarith only [hsx]) (by linarith only [hx0]) (by linarith only [hB1])
    hgB ((mul_le_mul_of_nonneg_right hgB (by linarith only [hB1])).trans hB) ?_ A hA hα0 ha
  nlinarith only [mul_nonneg hαx (sub_nonneg.2 hB1), mul_nonneg hα0 (sub_nonneg.2 hgB1)]

/-! ## The bases of the successive layers -/

/-- `ζ_0 = √(q² + 2)`, `ζ_{j+1} = 1 + (1/(q² + 1) + α) (ζ_j² - 1)`. -/
private def layerBase (q α : ℝ) : ℕ → ℝ
  | 0 => √(q ^ 2 + 2)
  | j + 1 => 1 + (1 / (q ^ 2 + 1) + α) * (layerBase q α j * layerBase q α j - 1)

private theorem layerBase_bounds (hq : 2 ≤ q) {α : ℝ} (hα0 : 0 ≤ α) (hα : 20 * α ≤ 1 / (q ^ 2 + 1)) (j : ℕ) :
    1 ≤ layerBase q α j ∧ layerBase q α j * layerBase q α j ≤ q ^ 2 + 2 := by
  have hQ : (4 : ℝ) ≤ q ^ 2 := by nlinarith only [hq]
  have hs0 : (0 : ℝ) ≤ 1 / (q ^ 2 + 1) := by positivity
  have hs : 1 / (q ^ 2 + 1) * (q ^ 2 + 1) = 1 := one_div_mul_cancel (by positivity)
  induction j with
  | zero =>
    rw [layerBase]
    exact ⟨Real.le_sqrt_of_sq_le (by linarith only [hQ]), (Real.mul_self_sqrt (by linarith only [hQ])).le⟩
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih
    have hx0 : 0 ≤ layerBase q α j * layerBase q α j - 1 := by nlinarith only [i1]
    rw [layerBase]
    constructor
    · linarith only [mul_nonneg (add_nonneg hs0 hα0) hx0]
    · linarith only [rate_sq_le hQ hs0 hs hα0 hα hx0 (by linarith only [i2]), i2]

/-- A number `c ≥ 1` with `c² ≤ q² + 2` is at most `q²`. -/
private theorem le_sq_of_mul_self_le (hq : 2 ≤ q) {c : ℝ} (h : c * c ≤ q ^ 2 + 2) : c ≤ q ^ 2 := by
  have hQ : (4 : ℝ) ≤ q ^ 2 := by nlinarith only [hq]
  by_contra hc
  have hc' : q ^ 2 < c := not_le.1 hc
  have h0 : 0 ≤ c := by linarith only [hQ, hc']
  have h4 : 0 ≤ c - 4 := by linarith only [hQ, hc']
  nlinarith only [h, hc', hQ, mul_nonneg h0 h4]

/-- The step of `layerBase_succ_le`: `y = ζ_j - 1`, `l = 2 (s + α)`, `P` the bound for `y`. -/
private theorem base_step {y P l : ℝ} (hy : 0 ≤ y) (hP : 0 ≤ P) (hl0 : 0 ≤ l) (hl : l ≤ 21 / 50)
    (h : y * (1 + 7 / 8 * P) ≤ P) : l * (y * (1 + y / 2)) * (1 + 7 / 8 * (P * l)) ≤ P * l := by
  have hPl : P * l ≤ P * (21 / 50) := mul_le_mul_of_nonneg_left hl hP
  have a1 : y * (1 + 7 / 8 * (P * l)) ≤ P :=
    (mul_le_mul_of_nonneg_left (by linarith only [hPl, hP]) hy).trans h
  have a2 : (1 + y / 2) * (1 + 7 / 8 * (P * l)) ≤ 1 + 7 / 8 * P := by nlinarith only [a1, hPl, hP]
  have a3 : y * ((1 + y / 2) * (1 + 7 / 8 * (P * l))) ≤ P := (mul_le_mul_of_nonneg_left a2 hy).trans h
  calc l * (y * (1 + y / 2)) * (1 + 7 / 8 * (P * l)) = l * (y * ((1 + y / 2) * (1 + 7 / 8 * (P * l)))) := by ring
    _ ≤ l * P := mul_le_mul_of_nonneg_left a3 hl0
    _ = P * l := mul_comm _ _

private theorem layerBase_succ_le (hq : 2 ≤ q) {α : ℝ} (hα0 : 0 ≤ α) (hα : 20 * α ≤ 1 / (q ^ 2 + 1)) (j : ℕ) :
    layerBase q α (j + 1) ≤ 1 + 13 * (2 * (1 / (q ^ 2 + 1) + α)) ^ j := by
  have hQ : (4 : ℝ) ≤ q ^ 2 := by nlinarith only [hq]
  have hs0 : (0 : ℝ) ≤ 1 / (q ^ 2 + 1) := by positivity
  have hs : 1 / (q ^ 2 + 1) * (q ^ 2 + 1) = 1 := one_div_mul_cancel (by positivity)
  have hs5 : 1 / (q ^ 2 + 1) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hQ])
  have hl0 : 0 ≤ 2 * (1 / (q ^ 2 + 1) + α) := by linarith only [hs0, hα0]
  have hl : 2 * (1 / (q ^ 2 + 1) + α) ≤ 21 / 50 := by linarith only [hs5, hα]
  have key : (layerBase q α (j + 1) - 1) * (1 + 7 / 8 * (13 * (2 * (1 / (q ^ 2 + 1) + α)) ^ j)) ≤
      13 * (2 * (1 / (q ^ 2 + 1) + α)) ^ j := by
    induction j with
    | zero =>
      have e0 : layerBase q α 0 * layerBase q α 0 = q ^ 2 + 2 := Real.mul_self_sqrt (by linarith only [hQ])
      have h1 : 20 * α * (q ^ 2 + 1) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hα (by linarith only [hQ])).trans_eq hs
      have h2 : layerBase q α (0 + 1) - 1 ≤ 21 / 20 := by
        rw [layerBase, e0]
        nlinarith only [hs, h1]
      rw [pow_zero]
      linarith only [h2]
    | succ j ih =>
      have hy : 0 ≤ layerBase q α (j + 1) - 1 := sub_nonneg.2 (layerBase_bounds hq hα0 hα (j + 1)).1
      have h := base_step hy (mul_nonneg (by norm_num) (pow_nonneg hl0 j)) hl0 hl ih
      have e1 : layerBase q α (j + 1 + 1) - 1 = 2 * (1 / (q ^ 2 + 1) + α) *
          ((layerBase q α (j + 1) - 1) * (1 + (layerBase q α (j + 1) - 1) / 2)) := by
        have e2 : layerBase q α (j + 1 + 1) = 1 + (1 / (q ^ 2 + 1) + α) *
          (layerBase q α (j + 1) * layerBase q α (j + 1) - 1) := rfl
        rw [e2]
        ring
      rw [e1, pow_succ (2 * (1 / (q ^ 2 + 1) + α)) j, ← mul_assoc (13 : ℝ)]
      exact h
  have hy : 0 ≤ layerBase q α (j + 1) - 1 := sub_nonneg.2 (layerBase_bounds hq hα0 hα (j + 1)).1
  have hP : 0 ≤ 13 * (2 * (1 / (q ^ 2 + 1) + α)) ^ j := mul_nonneg (by norm_num) (pow_nonneg hl0 j)
  nlinarith only [key, mul_nonneg hy hP]

/-! ## The last layer -/

private theorem pairWt_expand (s x : ℝ) (A : Finset (Fin n)) (e : Edge n) :
    pairWt (1 + s * x) (1 + x) A e = 1 + (s * x * (if {e.1.1} ⊆ A then 1 else 0) +
      (s * x * (if {e.1.2} ⊆ A then 1 else 0) + (1 - 2 * s) * x * (if {e.1.1, e.1.2} ⊆ A then 1 else 0))) := by
  have h12 : ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ A ↔ e.1.1 ∈ A ∧ e.1.2 ∈ A := by
    rw [insert_subset_iff, singleton_subset_iff]
  simp only [pairWt, singleton_subset_iff, h12]
  by_cases h1 : e.1.1 ∈ A
  · by_cases h2 : e.1.2 ∈ A
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2)]
      ring
    · have h : ¬(e.1.1 ∈ A ∧ e.1.2 ∈ A) := fun h => h2 h.2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2, ite_eq_right h]
      ring
  · have h : ¬(e.1.1 ∈ A ∧ e.1.2 ∈ A) := fun h => h1 h.1
    by_cases h2 : e.1.2 ∈ A
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, ite_eq_right h]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, ite_eq_right h]
      ring

private theorem dom_gate {s x y : ℝ} (hs0 : 0 ≤ s) (hs : 2 * s ≤ 1) (h : |x| ≤ y) (e : Edge n) :
    Dom (fun A => pairWt (1 + s * x) (1 + x) A e) fun A => pairWt (1 + s * y) (1 + y) A e := by
  have b1 : |s * x| ≤ s * y := by
    rw [abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left h hs0
  have b2 : |(1 - 2 * s) * x| ≤ (1 - 2 * s) * y := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hs)]
    exact mul_le_mul_of_nonneg_left h (sub_nonneg.2 hs)
  exact (Dom.add Dom.one (Dom.add (Dom.smul b1 (Dom.up {e.1.1})) (Dom.add (Dom.smul b1 (Dom.up {e.1.2}))
    (Dom.smul b2 (Dom.up {e.1.1, e.1.2}))))).congr (fun A => pairWt_expand s x A e) fun A => pairWt_expand s y A e

/-- The last layer applied to the signed product function of `σ` is dominated by the same layer applied to
`√(q² + 2) ^ |A|`. -/
private theorem dom_layer (hq : 2 ≤ q) (hn : Even n) (σ : Config n) (v : Equiv.Perm (Fin n)) :
    Dom (setRun q (siteProd fun i => q * spin (σ i)) (matchLayer v))
      (setRun q (siteProd fun _ => √(q ^ 2 + 2)) (matchLayer v)) := by
  have hq0 : 0 ≤ q := by linarith only [hq]
  have hQ : (4 : ℝ) ≤ q ^ 2 := by nlinarith only [hq]
  have hs0 : (0 : ℝ) ≤ 1 / (q ^ 2 + 1) := by positivity
  have hs2 : 2 * (1 / (q ^ 2 + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith only [hQ]
  have hspin : ∀ b : Bool, |q * spin b| = q := by
    intro b
    cases b <;> simp [spin, abs_of_nonneg hq0]
  have hz : ∀ i j, |q * spin (σ i) * (q * spin (σ j)) - 1| ≤ q ^ 2 + 1 := by
    intro i j
    have h : |q * spin (σ i) * (q * spin (σ j))| = q ^ 2 := by
      rw [abs_mul, hspin, hspin, sq]
    obtain ⟨h1, h2⟩ := abs_le.1 h.le
    exact abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩
  have hζ : √(q ^ 2 + 2) * √(q ^ 2 + 2) - 1 = q ^ 2 + 1 := by
    rw [Real.mul_self_sqrt (by positivity)]
    ring
  have hlist : ∀ S : List (Edge n), Dom (fun A => (S.map (gateVal q (fun i => q * spin (σ i)) A)).prod)
      fun A => (S.map (gateVal q (fun _ => √(q ^ 2 + 2)) A)).prod := by
    intro S
    induction S with
    | nil => exact Dom.one.congr (fun _ => List.prod_nil) fun _ => List.prod_nil
    | cons e S ih =>
      have he : Dom (fun A => gateVal q (fun i => q * spin (σ i)) A e)
          fun A => gateVal q (fun _ => √(q ^ 2 + 2)) A e := by
        refine (dom_gate hs0 hs2 (hz e.1.1 e.1.2) e).congr (fun _ => rfl) fun A => ?_
        change pairWt (1 + 1 / (q ^ 2 + 1) * (√(q ^ 2 + 2) * √(q ^ 2 + 2) - 1))
          (1 + (√(q ^ 2 + 2) * √(q ^ 2 + 2) - 1)) A e = _
        rw [hζ]
      exact (he.mul ih).congr (fun _ => List.prod_cons) fun _ => List.prod_cons
  exact (hlist (matchLayer v)).congr (fun A => setRun_layer hn q _ v A) fun A => setRun_layer hn q _ v A

/-! ## All layers -/

/-- `j` layers applied to `√(q² + 2) ^ |A|`. -/
private theorem matchAvg_pow_le (hq : 2 ≤ q) (hn : Even n) {m : ℕ} (hmn : 2 * m ≤ n)
    (hα0 : 0 ≤ (m : ℝ) / (n - m)) (hα : 20 * ((m : ℝ) / (n - m)) ≤ 1 / (q ^ 2 + 1)) (j : ℕ) :
    ∀ A : Finset (Fin n), matchAvg n j (fun S => setRun q (siteProd fun _ => √(q ^ 2 + 2)) S A) ≤
      layerBase q (m / (n - m)) j ^ A.card + j * (√(q ^ 2 + 2) / q ^ 2) ^ m * (q ^ 2) ^ A.card := by
  have hQ : (4 : ℝ) ≤ q ^ 2 := by nlinarith only [hq]
  have hb := layerBase_bounds hq hα0 hα
  have hle := fun j => le_sq_of_mul_self_le hq (hb j).2
  have ha : ∀ A : Finset (Fin n), A.card ≤ m → ∀ w < A.card, (w : ℝ) ≤ m / (n - m) * (n - w) := by
    intro A hA w hw
    have h1 : (w : ℝ) ≤ m := by exact_mod_cast (hw.trans_le hA).le
    have h2 : (0 : ℝ) < n - m := by
      have : (m : ℝ) < n := by exact_mod_cast (show m < n by omega)
      linarith only [this]
    calc (w : ℝ) ≤ m := h1
      _ = m / (n - m) * (n - m) := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ m / (n - m) * (n - w) := mul_le_mul_of_nonneg_left (by linarith only [h1]) hα0
  generalize (m : ℝ) / (n - m) = α at hα0 hα hb hle ha ⊢
  set P : Finset (Fin n) → ℝ := siteProd fun _ => √(q ^ 2 + 2)
  set θ : ℝ := (√(q ^ 2 + 2) / q ^ 2) ^ m with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    positivity
  have hQ0 : 0 < q ^ 2 := by linarith only [hQ]
  -- sets of more than `m` sites
  have hbig : ∀ (j : ℕ) (A : Finset (Fin n)), m ≤ A.card →
      layerBase q α j ^ A.card ≤ θ * (q ^ 2) ^ A.card := by
    intro j A hA
    have h0 : layerBase q α j ≤ √(q ^ 2 + 2) :=
      Real.le_sqrt_of_sq_le ((pow_two _).trans_le (hb j).2)
    have h1 : √(q ^ 2 + 2) / q ^ 2 ≤ 1 :=
      (div_le_one hQ0).2 (le_sq_of_mul_self_le hq (Real.mul_self_sqrt (by positivity)).le)
    calc layerBase q α j ^ A.card ≤ √(q ^ 2 + 2) ^ A.card :=
          pow_le_pow_left₀ (by linarith only [(hb j).1]) h0 _
      _ = (√(q ^ 2 + 2) / q ^ 2) ^ A.card * (q ^ 2) ^ A.card := by
          rw [← mul_pow, div_mul_cancel₀ _ hQ0.ne']
      _ ≤ θ * (q ^ 2) ^ A.card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) h1 hA) (by positivity)
  -- one layer
  have hstep : ∀ (j : ℕ) (A : Finset (Fin n)),
      permAvg n (fun v => setRun q (siteProd fun _ => layerBase q α j) (matchLayer v) A) ≤
        layerBase q α (j + 1) ^ A.card + θ * (q ^ 2) ^ A.card := by
    intro j A
    rcases le_total A.card m with hA | hA
    · refine (permAvg_layer_le hq hn (hb j).1 (hb j).2 hα0 hα A (by omega) (ha A hA)).trans ?_
      exact le_add_of_nonneg_right (by positivity)
    · refine (permAvg_mono fun v => setRun_pow_le (hb j).1 (hle j) (matchLayer v) A).trans ?_
      rw [permAvg_const]
      exact (hbig j A hA).trans
        (le_add_of_nonneg_left (pow_nonneg (by linarith only [(hb (j + 1)).1]) _))
  induction j with
  | zero =>
    intro A
    rw [matchAvg_zero]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact (siteProd_const _ A).le
  | succ j ih =>
    intro A
    have e1 : matchAvg n (j + 1) (fun S => setRun q P S A) =
        permAvg n fun v => setRun q (fun B => matchAvg n j fun S => setRun q P S B) (matchLayer v) A := by
      rw [add_comm j 1, matchAvg_append, matchAvg_one]
      refine congrArg (permAvg n) (funext fun v => ?_)
      exact (congrArg (matchAvg n j) (funext fun S => setRun_append q P (matchLayer v) S A)).trans
        (setRun_matchAvg q j (setRun q P) (matchLayer v) A).symm
    have e2 : ∀ v : Equiv.Perm (Fin n),
        setRun q (fun B => matchAvg n j fun S => setRun q P S B) (matchLayer v) A ≤
          setRun q (siteProd fun _ => layerBase q α j) (matchLayer v) A + j * θ * (q ^ 2) ^ A.card := by
      intro v
      have h1 : ∀ B : Finset (Fin n), matchAvg n j (fun S => setRun q P S B) ≤
          siteProd (fun _ => layerBase q α j) B + j * θ * siteProd (fun _ => q ^ 2) B := by
        intro B
        rw [siteProd_const, siteProd_const]
        exact ih B
      refine (setRun_mono q h1 (matchLayer v) A).trans ?_
      rw [setRun_add q (siteProd fun _ => layerBase q α j) (fun B => j * θ * siteProd (fun _ => q ^ 2) B),
        setRun_const_mul q (j * θ) (siteProd fun _ => q ^ 2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (setRun_pow_le (by linarith only [hQ]) le_rfl (matchLayer v) A) (by positivity))
    have e3 : ((j + 1 : ℕ) : ℝ) * θ * (q ^ 2) ^ A.card = θ * (q ^ 2) ^ A.card + j * θ * (q ^ 2) ^ A.card := by
      push_cast
      ring
    rw [e1, e3, ← add_assoc]
    refine (permAvg_mono e2).trans ?_
    rw [permAvg_add, permAvg_const]
    exact add_le_add (hstep j A) le_rfl

/-- **`t + 1` layers.** The signed product function `∏_{i ∈ A} q σ_i` after `t + 1` averaged layers has a majorant `Φ`
with `Φ ∅ = 1` that is close to `1` on small sets. -/
theorem exists_dom_layers (hq : 2 ≤ q) (hn : Even n) (σ : Config n) {t m : ℕ} (ht : 1 ≤ t) (hmn : 2 * m ≤ n)
    (hm : 20 * (q ^ 2 + 1) * m ≤ n - m) :
    ∃ Φ, Dom (fun A => matchAvg n (t + 1) fun S => setRun q (siteProd fun i => q * spin (σ i)) S A) Φ ∧ Φ ∅ = 1 ∧
      ∀ A, Φ A ≤ (1 + 13 * (2 * (1 / (q ^ 2 + 1) + m / (n - m))) ^ (t - 1)) ^ A.card +
        t * (√(q ^ 2 + 2) / q ^ 2) ^ m * (q ^ 2) ^ A.card := by
  have hd : (0 : ℝ) ≤ n - m := le_trans (by positivity) hm
  have hα0 : 0 ≤ (m : ℝ) / (n - m) := div_nonneg (Nat.cast_nonneg m) hd
  have hs : 1 / (q ^ 2 + 1) * (q ^ 2 + 1) = 1 := one_div_mul_cancel (by positivity)
  have hs0 : (0 : ℝ) ≤ 1 / (q ^ 2 + 1) := by positivity
  have hα : 20 * ((m : ℝ) / (n - m)) ≤ 1 / (q ^ 2 + 1) := by
    rcases hd.eq_or_lt with h | h
    · rw [← h, div_zero, mul_zero]
      exact hs0
    · rw [← mul_div_assoc, div_le_iff₀ h]
      calc (20 : ℝ) * m = 1 / (q ^ 2 + 1) * (q ^ 2 + 1) * (20 * m) := by rw [hs, one_mul]
        _ = 1 / (q ^ 2 + 1) * (20 * (q ^ 2 + 1) * m) := by ring
        _ ≤ 1 / (q ^ 2 + 1) * (n - m) := mul_le_mul_of_nonneg_left hm hs0
  have hb := layerBase_bounds hq hα0 hα
  have hsplit : ∀ (φ : Finset (Fin n) → ℝ) (A : Finset (Fin n)), matchAvg n (t + 1) (fun S => setRun q φ S A) =
      matchAvg n t fun S => permAvg n fun v => setRun q (setRun q φ (matchLayer v)) S A := by
    intro φ A
    rw [matchAvg_succ_right]
    simp only [setRun_append]
  refine ⟨fun A => matchAvg n (t + 1) fun S => setRun q (siteProd fun _ => √(q ^ 2 + 2)) S A, ?_, ?_, fun A => ?_⟩
  · exact (Dom.matchAvg (T := t) fun S => Dom.permAvg fun v =>
      (dom_layer hq hn σ v).setRun (by linarith only [hq]) S).congr (fun A => hsplit _ A) fun A => hsplit _ A
  · simp only [setRun_empty, siteProd, prod_empty, matchAvg_const]
  · have h1 : matchAvg n (t + 1) (fun S => setRun q (siteProd fun _ => √(q ^ 2 + 2)) S A) ≤
        matchAvg n t fun S => setRun q (siteProd fun _ => √(q ^ 2 + 2)) S A := by
      have h0 : ∀ (S : List (Edge n)) (v : Equiv.Perm (Fin n)),
          setRun q (setRun q (siteProd fun _ => √(q ^ 2 + 2)) (matchLayer v)) S A ≤
            setRun q (siteProd fun _ => √(q ^ 2 + 2)) S A := fun S v => setRun_mono q (fun B =>
        (setRun_pow_le (hb 0).1 (le_sq_of_mul_self_le hq (hb 0).2) (matchLayer v) B).trans_eq
          (siteProd_const _ B).symm) S A
      rw [hsplit]
      exact matchAvg_mono fun τ => (permAvg_mono (h0 (matchSched τ))).trans_eq (permAvg_const _)
    refine h1.trans ((matchAvg_pow_le hq hn hmn hα0 hα t A).trans (add_le_add ?_ le_rfl))
    refine pow_le_pow_left₀ (by linarith only [(hb t).1]) ?_ _
    have h2 := layerBase_succ_le hq hα0 hα (t - 1)
    rwa [Nat.sub_add_cancel ht] at h2

end StrongDesign

end
