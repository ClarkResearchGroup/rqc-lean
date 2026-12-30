import Designs.Weak.Relative.SecondMoments.SharpWindows.GateForms

/-!
# Swap functions of a signed partition

For a set `S` of sites let `F_S` be the operator that swaps the two copies on `S`. Its expectation in the state of the
signed partition `X`, times the weight `h X`, is the product over the labels `k` of
`q^(-|F_k ∩ S|) + t_k q^(-|F_k \ S|)`, where `F_k` is the set of sites and `t_k` the sign of the label `k`.

## Main definitions

* `swapW q X S`: this product. `swapW q X ∅ = h X`.
* `swapSum q X`: the sum of `swapW q X {x}` over all sites `x`.
* `swapStep q e f`, `swapList q L f`: the action of one gate and of a list of gates on functions of sets. A gate with
  exactly one site in `S` replaces `f S` by `(η/2) (f (S ∪ e) + f (S \ e))`, `η = 2q/(q²+1)`.
* `swapK q = q/(q+1)²`.

## Main results

* `tilt_swapW` (duality): the mean of `swapW q Y S` over the final states `Y` of the process is
  `swapList q L (swapW q X) S`.
* `swapSum_gate`: at a gate between two parts, `1 - η` times the weight of the state is the weight of the merge plus
  `swapK q` times the mean decrease of `swapSum`. So the defect of the merge probability telescopes along the circuit.
-/

open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

open Finset

noncomputable section

namespace StrongDesign.SharpWindows

open BlockEquilibration

variable {n : ℕ}

/-! ## The factor of one part -/

/-- `q^(-|F ∩ S|)`. -/
def inP (q : ℝ) (S F : Finset (Fin n)) : ℝ := q⁻¹ ^ (F ∩ S).card

/-- `q^(-|F \ S|)`. -/
def outP (q : ℝ) (S F : Finset (Fin n)) : ℝ := q⁻¹ ^ (F \ S).card

/-- `q^(-|F ∩ S|) + t q^(-|F \ S|)`. -/
def swapF (q : ℝ) (S : Finset (Fin n)) (t : Bool) (F : Finset (Fin n)) : ℝ := inP q S F + spin t * outP q S F

theorem inP_insert (q : ℝ) (S : Finset (Fin n)) {F : Finset (Fin n)} {i : Fin n} (hi : i ∉ F) :
    inP q S (insert i F) = (if i ∈ S then q⁻¹ else 1) * inP q S F := by
  unfold inP
  split_ifs with h
  · rw [insert_inter_of_mem h, card_insert_of_notMem (fun h' => hi (mem_inter.1 h').1), pow_succ']
  · rw [insert_inter_of_notMem h, one_mul]

theorem outP_insert (q : ℝ) (S : Finset (Fin n)) {F : Finset (Fin n)} {i : Fin n} (hi : i ∉ F) :
    outP q S (insert i F) = (if i ∈ S then 1 else q⁻¹) * outP q S F := by
  unfold outP
  split_ifs with h
  · rw [insert_sdiff_of_mem _ h, one_mul]
  · rw [insert_sdiff_of_notMem _ h, card_insert_of_notMem (fun h' => hi (mem_sdiff.1 h').1), pow_succ']

theorem inP_union (q : ℝ) (S : Finset (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) :
    inP q S (A ∪ B) = inP q S A * inP q S B := by
  unfold inP
  rw [union_inter_distrib_right, card_union_of_disjoint (h.mono inter_subset_left inter_subset_left), pow_add]

theorem outP_union (q : ℝ) (S : Finset (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) :
    outP q S (A ∪ B) = outP q S A * outP q S B := by
  unfold outP
  rw [union_sdiff_distrib, card_union_of_disjoint (h.mono sdiff_subset sdiff_subset), pow_add]

theorem inP_congr (q : ℝ) {S S' F : Finset (Fin n)} (h : ∀ i ∈ F, (i ∈ S ↔ i ∈ S')) : inP q S F = inP q S' F := by
  have : F ∩ S = F ∩ S' := by
    ext i
    simp only [mem_inter]
    exact ⟨fun hi => ⟨hi.1, (h i hi.1).1 hi.2⟩, fun hi => ⟨hi.1, (h i hi.1).2 hi.2⟩⟩
  rw [inP, inP, this]

theorem outP_congr (q : ℝ) {S S' F : Finset (Fin n)} (h : ∀ i ∈ F, (i ∈ S ↔ i ∈ S')) : outP q S F = outP q S' F := by
  have : F \ S = F \ S' := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun hi => ⟨hi.1, fun h' => hi.2 ((h i hi.1).2 h')⟩, fun hi => ⟨hi.1, fun h' => hi.2 ((h i hi.1).1 h')⟩⟩
  rw [outP, outP, this]

theorem swapF_congr (q : ℝ) {S S' F : Finset (Fin n)} (t : Bool) (h : ∀ i ∈ F, (i ∈ S ↔ i ∈ S')) :
    swapF q S t F = swapF q S' t F := by
  rw [swapF, swapF, inP_congr q h, outP_congr q h]

/-! ## The swap functions -/

/-- The expectation of the swap of the two copies on the sites of `S`, times the weight `h` of the signed partition. -/
def swapW (q : ℝ) (X : SLab n) (S : Finset (Fin n)) : ℝ := labelProd (swapF q S) X

theorem swapW_empty (q : ℝ) (X : SLab n) : swapW q X ∅ = X.h q := by
  unfold swapW labelProd SLab.h
  refine prod_congr rfl fun k _ => ?_
  simp [swapF, inP, outP]

/-- The sum over the sites of the swap function of one site. -/
def swapSum (q : ℝ) (X : SLab n) : ℝ := ∑ x, swapW q X {x}

/-- One gate on the values of `swapW`: `S'` may differ from `S` on the two sites of the gate. -/
private theorem swapW_forms (q : ℝ) (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) (S : Finset (Fin n)) :
    ∃ pA oA pB oB R : ℝ,
      (∀ S' : Finset (Fin n), (∀ i, i ≠ e.1.1 → i ≠ e.1.2 → (i ∈ S' ↔ i ∈ S)) →
        swapW q X S' =
          ((if e.1.1 ∈ S' then q⁻¹ else 1) * pA + spin (X.t (X.l e.1.1)) * ((if e.1.1 ∈ S' then 1 else q⁻¹) * oA)) *
          ((if e.1.2 ∈ S' then q⁻¹ else 1) * pB + spin (X.t (X.l e.1.2)) * ((if e.1.2 ∈ S' then 1 else q⁻¹) * oB)) *
          R) ∧
      swapW q (X.merge (X.l e.1.1) (X.l e.1.2)) S =
        2 * ((if e.1.1 ∈ S then q⁻¹ else 1) * ((if e.1.2 ∈ S then q⁻¹ else 1) * (pA * pB)) +
          spin (X.t (X.l e.1.1)) * spin (X.t (X.l e.1.2)) *
            ((if e.1.1 ∈ S then 1 else q⁻¹) * ((if e.1.2 ∈ S then 1 else q⁻¹) * (oA * oB)))) * R ∧
      swapW q (X.move e.1.1 (X.l e.1.2)) S = (pA + spin (X.t (X.l e.1.1)) * oA) *
        ((if e.1.1 ∈ S then q⁻¹ else 1) * ((if e.1.2 ∈ S then q⁻¹ else 1) * pB) +
          spin (X.t (X.l e.1.2)) * ((if e.1.1 ∈ S then 1 else q⁻¹) * ((if e.1.2 ∈ S then 1 else q⁻¹) * oB))) * R ∧
      swapW q (X.move e.1.2 (X.l e.1.1)) S = (pB + spin (X.t (X.l e.1.2)) * oB) *
        ((if e.1.1 ∈ S then q⁻¹ else 1) * ((if e.1.2 ∈ S then q⁻¹ else 1) * pA) +
          spin (X.t (X.l e.1.1)) * ((if e.1.1 ∈ S then 1 else q⁻¹) * ((if e.1.2 ∈ S then 1 else q⁻¹) * oA))) * R := by
  obtain ⟨A, B, hxA, hyA, hxB, hyB, hd, hfa, hfb, hf⟩ := gate_forms X e hab
  have hxy : e.1.1 ≠ e.1.2 := e.2
  have hxA' : e.1.1 ∉ insert e.1.2 A := by simp [hxy, hxA]
  have hxB' : e.1.1 ∉ insert e.1.2 B := by simp [hxy, hxB]
  have hyAB : e.1.2 ∉ A ∪ B := by simp [hyA, hyB]
  have hxAB : e.1.1 ∉ insert e.1.2 (A ∪ B) := by simp [hxy, hxA, hxB]
  refine ⟨inP q S A, outP q S A, inP q S B, outP q S B, labelRest (swapF q S) X (X.l e.1.1) (X.l e.1.2),
    fun S' hS' => ?_, ?_, ?_, ?_⟩
  · have hoff : ∀ F : Finset (Fin n), e.1.1 ∉ F → e.1.2 ∉ F → ∀ i ∈ F, (i ∈ S' ↔ i ∈ S) := fun F h1 h2 i hi =>
      hS' i (fun h => h1 (h ▸ hi)) (fun h => h2 (h ▸ hi))
    have hR : labelRest (swapF q S') X (X.l e.1.1) (X.l e.1.2) =
        labelRest (swapF q S) X (X.l e.1.1) (X.l e.1.2) := by
      unfold labelRest
      refine prod_congr rfl fun k hk => ?_
      simp only [mem_erase] at hk
      exact swapF_congr q _ (hoff _ (fun h => hk.2.1 (SLab.mem_fib.1 h).symm) (fun h => hk.1 (SLab.mem_fib.1 h).symm))
    rw [swapW, (hf (swapF q S')).1, hR, swapF, swapF, inP_insert q S' hxA, outP_insert q S' hxA, inP_insert q S' hyB,
      outP_insert q S' hyB, inP_congr q (hoff A hxA hyA), outP_congr q (hoff A hxA hyA), inP_congr q (hoff B hxB hyB),
      outP_congr q (hoff B hxB hyB)]
  · have h0 : swapF q S true ∅ = 2 := by
      simp [swapF, inP, outP, spin]
      norm_num
    rw [swapW, (hf (swapF q S)).2.1, h0, swapF, inP_insert q S hxAB, outP_insert q S hxAB, inP_insert q S hyAB,
      outP_insert q S hyAB, inP_union q S hd, outP_union q S hd, SLab.spin_beq]
  · rw [swapW, (hf (swapF q S)).2.2.1, swapF, swapF, inP_insert q S hxB', outP_insert q S hxB', inP_insert q S hyB,
      outP_insert q S hyB]
  · rw [swapW, (hf (swapF q S)).2.2.2, swapF, swapF, inP_insert q S hxA', outP_insert q S hxA', inP_insert q S hyA,
      outP_insert q S hyA]

/-! ## The dual action on functions of sets -/

/-- One gate on functions of sets: `(η/2) (f (S ∪ e) + f (S \ e))` if the gate has exactly one site in `S`. -/
def swapStep (q : ℝ) (e : Edge n) (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  if IsConflict S e then eta q / 2 * (f (insert e.1.1 (insert e.1.2 S)) + f ((S.erase e.1.1).erase e.1.2)) else f S

/-- A list of gates on functions of sets. -/
def swapList (q : ℝ) : List (Edge n) → (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ
  | [], f => f
  | e :: L, f => swapList q L (swapStep q e f)

theorem swapStep_linear (q : ℝ) (e : Edge n) (a b c : ℝ) (f g h : Finset (Fin n) → ℝ) :
    swapStep q e (fun S => a * f S + b * g S + c * h S) =
      fun S => a * swapStep q e f S + b * swapStep q e g S + c * swapStep q e h S := by
  funext S
  unfold swapStep
  split_ifs <;> ring

theorem swapList_linear (q : ℝ) (L : List (Edge n)) : ∀ (a b c : ℝ) (f g h : Finset (Fin n) → ℝ) (S : Finset (Fin n)),
    swapList q L (fun S => a * f S + b * g S + c * h S) S =
      a * swapList q L f S + b * swapList q L g S + c * swapList q L h S := by
  induction L with
  | nil => exact fun a b c f g h S => rfl
  | cons e L ih =>
    intro a b c f g h S
    simp only [swapList, swapStep_linear, ih]

/-- **Duality at a gate between two parts.** -/
theorem swapW_gate {q : ℝ} (hq : 1 < q) (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2)
    (S : Finset (Fin n)) :
    (1 - eta q) / 2 * swapW q (X.merge (X.l e.1.1) (X.l e.1.2)) S + eta q / 2 * swapW q (X.move e.1.1 (X.l e.1.2)) S +
      eta q / 2 * swapW q (X.move e.1.2 (X.l e.1.1)) S = swapStep q e (swapW q X) S := by
  obtain ⟨pA, oA, pB, oB, R, hX, hM, hI, hJ⟩ := swapW_forms q X e hab S
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
  have h1 := hX (insert e.1.1 (insert e.1.2 S)) (by intro i h1 h2; simp [h1, h2])
  have h2 := hX ((S.erase e.1.1).erase e.1.2) (by intro i h1 h2; simp [h1, h2])
  have h3 := hX S fun _ _ _ => Iff.rfl
  simp only [mem_insert, true_or, or_true, ite_true] at h1
  simp only [mem_erase, ne_eq, not_true_eq_false, false_and, and_false, ite_false] at h2
  rw [hM, hI, hJ, swapStep]
  generalize spin (X.t (X.l e.1.1)) = s at *
  generalize spin (X.t (X.l e.1.2)) = t at *
  by_cases hx : e.1.1 ∈ S <;> by_cases hy : e.1.2 ∈ S <;>
    simp only [IsConflict, hx, hy, not_true_eq_false, not_false_eq_true, and_true, and_false, or_false, or_true,
      ite_true, ite_false] at h3 ⊢
  · rw [h3, eta]
    field_simp
    ring
  · rw [h1, h2, eta]
    field_simp
    ring
  · rw [h1, h2, eta]
    field_simp
    ring
  · rw [h3, eta]
    field_simp
    ring

/-- **Duality at a gate inside a part**: it does not change the swap functions. -/
theorem swapStep_same {q : ℝ} (hq : 1 < q) (X : SLab n) (e : Edge n) (h : X.l e.1.1 = X.l e.1.2) :
    swapStep q e (swapW q X) = swapW q X := by
  funext S
  unfold swapStep
  split_ifs with hc
  swap
  · rfl
  have hxy : e.1.1 ≠ e.1.2 := e.2
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
  -- the part of the gate is `insert x (insert y A)`
  obtain ⟨A, hA⟩ : ∃ A, A = ((X.fib (X.l e.1.1)).erase e.1.1).erase e.1.2 := ⟨_, rfl⟩
  have hx : e.1.1 ∈ X.fib (X.l e.1.1) := SLab.mem_fib.2 rfl
  have hy : e.1.2 ∈ (X.fib (X.l e.1.1)).erase e.1.1 := mem_erase.2 ⟨hxy.symm, SLab.mem_fib.2 h.symm⟩
  have hF : X.fib (X.l e.1.1) = insert e.1.1 (insert e.1.2 A) := by rw [hA, insert_erase hy, insert_erase hx]
  have hyA : e.1.2 ∉ A := by simp [hA]
  have hxA : e.1.1 ∉ A := by simp [hA]
  have hxA' : e.1.1 ∉ insert e.1.2 A := by simp [hxy, hxA]
  have hval : ∀ S' : Finset (Fin n), (∀ i, i ≠ e.1.1 → i ≠ e.1.2 → (i ∈ S' ↔ i ∈ S)) →
      swapW q X S' = ((if e.1.1 ∈ S' then q⁻¹ else 1) * ((if e.1.2 ∈ S' then q⁻¹ else 1) * inP q S A) +
        spin (X.t (X.l e.1.1)) * ((if e.1.1 ∈ S' then 1 else q⁻¹) * ((if e.1.2 ∈ S' then 1 else q⁻¹) * outP q S A))) *
          ∏ k ∈ univ.erase (X.l e.1.1), swapF q S (X.t k) (X.fib k) := fun S' hS' => by
    have hoff : ∀ F : Finset (Fin n), e.1.1 ∉ F → e.1.2 ∉ F → ∀ i ∈ F, (i ∈ S' ↔ i ∈ S) := fun F h1 h2 i hi =>
      hS' i (fun h => h1 (h ▸ hi)) (fun h => h2 (h ▸ hi))
    have hR : ∏ k ∈ univ.erase (X.l e.1.1), swapF q S' (X.t k) (X.fib k) =
        ∏ k ∈ univ.erase (X.l e.1.1), swapF q S (X.t k) (X.fib k) := by
      refine prod_congr rfl fun k hk => ?_
      have hk' := (mem_erase.1 hk).1
      exact swapF_congr q _ (hoff _ (fun h' => hk' (SLab.mem_fib.1 h').symm)
        (fun h' => hk' (h.trans (SLab.mem_fib.1 h')).symm))
    rw [swapW, labelProd, ← mul_prod_erase univ _ (mem_univ (X.l e.1.1)), hR, hF, swapF, inP_insert q S' hxA',
      outP_insert q S' hxA', inP_insert q S' hyA, outP_insert q S' hyA, inP_congr q (hoff A hxA hyA),
      outP_congr q (hoff A hxA hyA)]
  have h1 := hval (insert e.1.1 (insert e.1.2 S)) (by intro i h1 h2; simp [h1, h2])
  have h2 := hval ((S.erase e.1.1).erase e.1.2) (by intro i h1 h2; simp [h1, h2])
  have h3 := hval S fun _ _ _ => Iff.rfl
  simp only [mem_insert, true_or, or_true, ite_true] at h1
  simp only [mem_erase, ne_eq, not_true_eq_false, false_and, and_false, ite_false] at h2
  rw [h1, h2, h3]
  rcases hc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
    · simp only [hc1, hc2, ite_true, ite_false, eta]
      field_simp
      ring

/-- **Duality**: the mean of the swap function of `S` over the final states of the process, times the weight of the
initial state. -/
theorem tilt_swapW {q : ℝ} (hq : 1 < q) (S : Finset (Fin n)) (L : List (Edge n)) : ∀ X : SLab n,
    tilt q (fun Y => swapW q Y S) L X = swapList q L (swapW q X) S := by
  induction L with
  | nil => exact fun X => rfl
  | cons e L ih =>
    intro X
    simp only [tilt, swapList, ih]
    split_ifs with hab
    · rw [swapStep_same hq X e hab]
    · rw [← swapList_linear]
      congr 1
      funext T
      exact swapW_gate hq X e hab T

/-! ## The defect of the merge probability is the decrease of `swapSum` -/

/-- `q/(q+1)²`. -/
def swapK (q : ℝ) : ℝ := q / (q + 1) ^ 2

/-- **The defect telescopes.** At a gate between two parts the weight of the merge is `1 - η` times the weight of the
state, minus `q/(q+1)²` times the mean decrease of `swapSum`. -/
theorem swapSum_gate {q : ℝ} (hq : 1 < q) (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) :
    (1 - eta q) / 2 * (X.merge (X.l e.1.1) (X.l e.1.2)).h q + swapK q * (swapSum q X -
      ((1 - eta q) / 2 * swapSum q (X.merge (X.l e.1.1) (X.l e.1.2)) +
        eta q / 2 * swapSum q (X.move e.1.1 (X.l e.1.2)) + eta q / 2 * swapSum q (X.move e.1.2 (X.l e.1.1)))) =
      (1 - eta q) * X.h q := by
  have hxy : e.1.1 ≠ e.1.2 := e.2
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
  have hq2 : q + 1 ≠ 0 := by linarith
  have hsum : swapSum q X - ((1 - eta q) / 2 * swapSum q (X.merge (X.l e.1.1) (X.l e.1.2)) +
      eta q / 2 * swapSum q (X.move e.1.1 (X.l e.1.2)) + eta q / 2 * swapSum q (X.move e.1.2 (X.l e.1.1))) =
      ∑ z, (swapW q X {z} - swapStep q e (swapW q X) {z}) := by
    simp only [← swapW_gate hq X e hab, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rfl
  have hz : ∑ z, (swapW q X {z} - swapStep q e (swapW q X) {z}) =
      (swapW q X {e.1.1} - eta q / 2 * (swapW q X {e.1.1, e.1.2} + swapW q X ∅)) +
        (swapW q X {e.1.2} - eta q / 2 * (swapW q X {e.1.1, e.1.2} + swapW q X ∅)) := by
    rw [Fintype.sum_eq_add e.1.1 e.1.2 hxy]
    · have c1 : IsConflict {e.1.1} e := Or.inl ⟨by simp, by simp [hxy.symm]⟩
      have c2 : IsConflict {e.1.2} e := Or.inr ⟨by simp [hxy], by simp⟩
      have e1 : insert e.1.1 (insert e.1.2 ({e.1.1} : Finset (Fin n))) = {e.1.1, e.1.2} := by
        ext i; simp; tauto
      have e2 : insert e.1.1 (insert e.1.2 ({e.1.2} : Finset (Fin n))) = {e.1.1, e.1.2} := by
        ext i; simp
      have e3 : (({e.1.1} : Finset (Fin n)).erase e.1.1).erase e.1.2 = ∅ := by
        ext i; simp
      have e4 : (({e.1.2} : Finset (Fin n)).erase e.1.1).erase e.1.2 = ∅ := by
        ext i; simp; tauto
      simp only [swapStep, c1, c2, ite_true, e1, e2, e3, e4]
    · rintro z ⟨h1, h2⟩
      have c : ¬ IsConflict {z} e := by
        simp only [IsConflict, mem_singleton]
        tauto
      simp only [swapStep, c, ite_false, sub_self]
  obtain ⟨pA, oA, pB, oB, R, hX, hM, -, -⟩ := swapW_forms q X e hab ∅
  have h0 := hX ∅ fun _ _ _ => Iff.rfl
  have h1 := hX {e.1.1} (by intro i h1 h2; simp [h1])
  have h2 := hX {e.1.2} (by intro i h1 h2; simp [h2])
  have h3 := hX {e.1.1, e.1.2} (by intro i h1 h2; simp [h1, h2])
  simp only [mem_insert, mem_singleton, true_or, or_true, notMem_empty, hxy, hxy.symm, ite_true, ite_false]
    at h0 h1 h2 h3 hM
  rw [hsum, hz, ← swapW_empty q X, ← swapW_empty q (X.merge _ _), h0, h1, h2, h3, hM, eta, swapK]
  field_simp
  ring

end StrongDesign.SharpWindows
