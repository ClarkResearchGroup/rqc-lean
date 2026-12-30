import Designs.Weak.Relative.HigherMoments.EveryCircuit.ReadingRun
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Reorder
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Transport
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.Weak.Relative.HigherMoments.Merging.Potential
import Designs.Weak.Relative.HigherMoments.OneCopy.GroupStates

/-!
# A legal reading bounds the links

The rules of `Instructions.lean` are sound: if all threads of a class of links can be finished with `k` events, then
the mean value of the product of the links in the state after the window is at most `exp (κ k)` times the bound for the
state before the window. The constant `κ` is explicit in the constants of the operator inequalities.

## Main definitions and results

* `StepBounds q L C c b s₀`: the operator inequalities that are used, with the constants as variables.
* `readSigma`, `readTau`, `readCost`: the exponents of the threads and the cost of one event.
* `linkWeight q t α L τ c`: the product over the links of the class `c`.
* **`reading_le`**: soundness.

**Proof.** For a partition `P` and a site `x` let `P(x)` be the block of `x`. A thread with the sites `s₀, ..., s_m`
and the level `l` has the weight `(L + V_(P(s₀) ∪ P(s_m)))^τ ∏ᵢ (L + V_(P(s₍₂ᵢ₋₁₎) ∪ P(s₍₂ᵢ₎)))^(-σ_l)`, with `σ_l =
readSigma C s₀ * c ^ l`. The induction hypothesis (`Holds`) is a bound `exp (u + potPhi P)` for the mean value of the
product of all weights, for every partition `P` in which all sites of the threads except the moving one are blocks and
the two sites of the last gate are in one block. The files are

* `ReadingFactors.lean`: the list of the weights and its change under each instruction, without operators;
* `ReadingForms.lean`: the mean values, and how an operator inequality for a few blocks is used with other blocks;
* `ReadingSteps.lean`: one case for each instruction;
* `ReadingRun.lean`: the induction on the run, and the start.

* `pass`: if both sites of the gate are in one block, the average over the gate is absorbed. Otherwise the blocks are
  merged or the gate becomes a block, by the bound `transport`, for the exponent `0` if the moving site is in neither of
  the blocks. The exponents are at most `s₀ / (5000 C)`, and so the sum over the two partitions is at most
  `exp (potPhi P)`, because the potential decreases on average.
* `slide`: the block of the moving site is the same.
* `meet`: the blocks `{x}` and `{y}` are replaced by `{x, y}`. The factor becomes a number, or `endMiddle` or
  `middleMiddle` is used. The exponents of the other pairs decrease from `σ_l` to `σ_(l+1)`.
* `turn`: `V_{x,y} = 0` on the range of the average over the block of `x` and `y`, so the new factor is `L^(-σ)`. Then
  the average is replaced by the larger projection for the partition with `{x}` and `{y}` split off.
* `rest`: `forget` for the block of the moving site and its part `{x}`.

An event increases the potential by at most 1 and costs a factor of at most `L C`. *Start:* `start` for each link and
the argument of `turn` for each pair inside a block.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (shiftRpow vecE)

variable {n : ℕ}

/-- **The operator inequalities for one step**, for exponents up to `s₀`: start and rest (`OneSite.lean`), a gate at the
block of the moving site (`Transport.lean`), and the two kinds of meetings (`Meetings.lean`). -/
structure StepBounds (q : ℕ) (L C c b s₀ : ℝ) : Prop where
  one_le_L : 1 ≤ L
  one_le_C : 1 ≤ C
  c_pos : 0 < c
  c_le : c ≤ 1
  one_le_b : 1 ≤ b
  s₀_pos : 0 < s₀
  s₀_le : s₀ ≤ 1
  start : ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {B B' S S' : Finset (Fin n)}, S ⊆ B → S.Nonempty →
    S' ⊆ B' → S'.Nonempty → Disjoint B B' → ∀ r : ℝ, |r| ≤ s₀ →
      blockAvg q t α B * blockAvg q t α B' * shiftRpow L (regionV q t α (S ∪ S')) r *
          (blockAvg q t α B * blockAvg q t α B') ≤
        C • (shiftRpow L (regionV q t α (S ∪ S')) r * (blockAvg q t α (B \ S) * blockAvg q t α S *
          (blockAvg q t α (B' \ S') * blockAvg q t α S')))
  forget : ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty →
    Disjoint O R → ∀ r : ℝ, |r| ≤ s₀ →
      shiftRpow L (regionV q t α (O ∪ R)) r * (blockAvg q t α O * blockAvg q t α R) ≤
        C • (shiftRpow L (regionV q t α (S ∪ R)) r * (blockAvg q t α (O \ S) * blockAvg q t α S * blockAvg q t α R))
  transport : ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {M D R T : Finset (Fin n)} {x y : Fin n},
    Disjoint M D → Disjoint M R → Disjoint D R → x ∈ M → y ∈ D → (T = M.erase x ∧ T.Nonempty ∨ T = {x, y}) →
      ∀ s : ℝ, |s| ≤ s₀ →
        blockAvg q t α {x, y} * (blockAvg q t α M * blockAvg q t α D * blockAvg q t α R *
            shiftRpow L (regionV q t α (M ∪ R)) s) * blockAvg q t α {x, y} ≤
          (mergeP M.card D.card + C * |s|) •
              (shiftRpow L (regionV q t α (M ∪ D ∪ R)) s * (blockAvg q t α (M ∪ D) * blockAvg q t α R)) +
            (1 - mergeP M.card D.card + C * |s|) •
              (shiftRpow L (regionV q t α (T ∪ R)) s * (blockAvg q t α (M.erase x) * blockAvg q t α {x, y} *
                blockAvg q t α (D.erase y) * blockAvg q t α R))
  endMiddle : ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {x y r r' : Fin n}, [x, y, r, r'].Nodup →
    ∀ τ s : ℝ, 0 ≤ τ → b * τ ≤ s → s ≤ s₀ →
      blockAvg q t α {x, y} * (shiftRpow L (regionV q t α {x, r}) τ * shiftRpow L (regionV q t α {y, r'}) (-s)) *
          blockAvg q t α {x, y} ≤
        C • (shiftRpow L (regionV q t α {r, r'}) τ * blockAvg q t α {x, y})
  middleMiddle : ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {x y r r' : Fin n}, [x, y, r, r'].Nodup →
    ∀ s : ℝ, 0 ≤ s → s ≤ s₀ →
      blockAvg q t α {x, y} * (shiftRpow L (regionV q t α {x, r}) (-s) * shiftRpow L (regionV q t α {y, r'}) (-s)) *
          blockAvg q t α {x, y} ≤
        C • (shiftRpow L (regionV q t α {r, r'}) (-(c * s)) * blockAvg q t α {x, y})

/-- The exponent of the pairs that are known to be small, before any meeting. After `l` meetings it is
`readSigma C s₀ * c ^ l`. -/
def readSigma (C s₀ : ℝ) : ℝ := s₀ / (5000 * C)

/-- The exponent of the links. -/
def readTau (C c b s₀ : ℝ) : ℝ := readSigma C s₀ * c ^ 3 / b

/-- The logarithm of the cost of one event, and of one site at the start. -/
def readCost (L C : ℝ) : ℝ := 1 + Real.log L + Real.log C

namespace StepBounds

variable {q : ℕ} {L C c b s₀ : ℝ}

theorem readSigma_pos (h : StepBounds q L C c b s₀) : 0 < readSigma C s₀ :=
  div_pos h.s₀_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h.one_le_C))

theorem readSigma_le (h : StepBounds q L C c b s₀) : readSigma C s₀ ≤ s₀ :=
  div_le_self h.s₀_pos.le (by linarith only [h.one_le_C])

theorem readTau_pos (h : StepBounds q L C c b s₀) : 0 < readTau C c b s₀ :=
  div_pos (mul_pos h.readSigma_pos (pow_pos h.c_pos 3)) (zero_lt_one.trans_le h.one_le_b)

theorem readTau_le (h : StepBounds q L C c b s₀) : readTau C c b s₀ ≤ 1 := by
  have h1 : 0 ≤ readSigma C s₀ * c ^ 3 := (mul_pos h.readSigma_pos (pow_pos h.c_pos 3)).le
  have h2 := mul_le_of_le_one_right h.readSigma_pos.le (pow_le_one₀ h.c_pos.le h.c_le (n := 3))
  exact (div_le_self h1 h.one_le_b).trans (h2.trans (h.readSigma_le.trans h.s₀_le))

theorem readCost_nonneg (h : StepBounds q L C c b s₀) : 0 ≤ readCost L C := by
  have h1 := Real.log_nonneg h.one_le_L
  have h2 := Real.log_nonneg h.one_le_C
  unfold readCost
  linarith only [h1, h2]

end StepBounds

/-- The product over the links `{x, y}` of a class of `(L + V_{x,y})^τ`. The factors commute for disjoint links. -/
def linkWeight (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (L τ : ℝ) (c : List (Edge n)) :
    OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  (c.map fun l => shiftRpow L (regionV q t α {l.1.1, l.1.2}) τ).prod

/-! ## The operators for `t` copies -/

section Concrete

variable {q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {L C c b s₀ : ℝ}

/-- The averages over blocks and the Casimir operators have the properties that a reading uses. -/
theorem StepBounds.readBounds (h : StepBounds q L C c b s₀) (n t : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    ReadBounds (n := n) (blockAvg q t α) (regionV q t α) L C c b s₀ where
  sys := isBlockSystem_blockAvg q t α
  av_empty := Rqc.clm_ext_vecE fun X => by
    rw [Rqc.hsCLM_vecE, regionCE_empty, LinearMap.id_apply, one_apply_eq_self]
  comm_off h := commute_regionV (Or.inr (Or.inr h))
  mul_zero S := ContinuousLinearMap.ext fun Y => by
    rw [mul_apply_eq_comp, _root_.zero_apply]
    refine regionV_apply_eq_zero_of_fixed ?_
    rw [← mul_apply_eq_comp, (isStarProjection_regionCE S).isIdempotentElem.eq]
  one_le_L := h.one_le_L
  one_le_C := h.one_le_C
  c_pos := h.c_pos
  c_le := h.c_le
  one_le_b := h.one_le_b
  s₀_pos := h.s₀_pos
  s₀_le := h.s₀_le
  start := h.start α
  forget := h.forget α
  transport := h.transport α
  endMiddle := h.endMiddle α
  middleMiddle := h.middleMiddle α

/-- The exponents of the threads satisfy the conditions of a reading. -/
theorem StepBounds.goodExponents (h : StepBounds q L C c b s₀) :
    GoodExponents C c b s₀ (readTau C c b s₀) (readSigma C s₀) := by
  have hC : 0 < C := zero_lt_one.trans_le h.one_le_C
  have hb : 0 < b := zero_lt_one.trans_le h.one_le_b
  have h1 : 0 ≤ readSigma C s₀ * c ^ 3 := (mul_pos h.readSigma_pos (pow_pos h.c_pos 3)).le
  refine ⟨h.readTau_pos.le, h.readSigma_pos.le, ?_, (mul_div_cancel₀ _ hb.ne').le, h.readSigma_le, ?_⟩
  · exact (div_le_self h1 h.one_le_b).trans
      (mul_le_of_le_one_right h.readSigma_pos.le (pow_le_one₀ h.c_pos.le h.c_le))
  · have h2 : C * readSigma C s₀ = s₀ / 5000 := by
      unfold readSigma
      field_simp
    rw [h2]
    linarith only [h.s₀_le]

/-- The gates of a list as averages over pairs of sites. -/
theorem actGates_vecE (W : List (Edge n)) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    actGates (blockAvg q t α) W (vecE Y) = vecE (chanList t 0 α W Y) := by
  induction W generalizing Y with
  | nil => rfl
  | cons e W ih =>
    have h1 : actGates (blockAvg q t α) (e :: W) (vecE Y) =
        actGates (blockAvg q t α) W (blockAvg q t α {e.1.1, e.1.2} (vecE Y)) := rfl
    rw [h1, Rqc.hsCLM_vecE, ih, chanList_cons, gateCE_eq_regionCE_pair]

/-- The product of the averages over the blocks. -/
theorem avgs_blockAvg {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) :
    avgs (blockAvg q t α) P = Rqc.hsCLM (partCE t α P) := by
  induction P with
  | nil =>
    refine Rqc.clm_ext_vecE fun X => ?_
    rw [Rqc.hsCLM_vecE]
    rfl
  | cons A P ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hP
    have h3 : partCE (q := q) t α (A :: P) = partCE t α P ∘ₗ regionCE t 0 α A := rfl
    rw [avgs_cons, ih h2, h3, Rqc.hsCLM_comp, ← ih h2]
    refine Commute.list_prod_right _ _ fun Y hY => ?_
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hY
    exact commute_blockAvg (h1 B hB)

/-- The links of one class have their sites in different blocks. -/
theorem LinkFamily.pairwise_edgeSites {P : List (Finset (Fin n))} {Λ : List (List (Edge n))} (h : LinkFamily P Λ)
    {d : List (Edge n)} (hd : d ∈ Λ) : (edgeSites d).Pairwise fun s t => ¬ SameBlock P s t := by
  refine List.pairwise_flatMap.2 ⟨fun l hl => ?_, (h.disjoint d hd).imp fun {l l'} hll s hs s' hs' => ?_⟩
  · refine List.pairwise_cons.2 ⟨fun s hs => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.1 hs]
    rintro ⟨B, hB, h1, h2⟩
    exact h.separated d hd l hl B hB ⟨h1, h2⟩
  · rintro ⟨B, hB, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hs'
    refine hll B hB ⟨?_, ?_⟩
    · rcases hs with rfl | rfl
      exacts [Or.inl h1, Or.inr h1]
    · rcases hs' with rfl | rfl
      exacts [Or.inl h2, Or.inr h2]

end Concrete

/-- **Soundness of the instructions.** Let `T` be the threads for a class `c` of links in different blocks, and let the
gates of `W`, in some order, be read with `k` events until no thread is left. Then the mean value of the product of the
links after the window costs at most `readCost L C` for each event and each site of `T`. -/
theorem reading_le {q : ℕ} (_hq : 2 ≤ q) {L C c b s₀ : ℝ} (h : StepBounds q L C c b s₀) {W W' : List (Edge n)}
    {P : List (Finset (Fin n))} (hP : ValidP P) {Λ : List (List (Edge n))} (hΛ : LinkFamily P Λ) {d : List (Edge n)}
    (hd : d ∈ Λ) {T : List (Thread n)} (hT : IsStart P d T) (hW : Reorder W W') {k : ℕ} {f : Option (Edge n)}
    (hrun : Run ⟨T, none, none⟩ W' k ⟨[], none, f⟩) (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (u : ℝ) (hY : FineBound potPhi t 1 u Y) :
    (⟪vecE (partCE t α P (chanList t 0 α W Y)),
      linkWeight q t α L (readTau C c b s₀) d (vecE (partCE t α P (chanList t 0 α W Y)))⟫_ℂ).re ≤
        Real.exp (u + potPhi P + readCost L C * (k + (threadSites T).length : ℕ)) := by
  have hO := h.readBounds n t α
  have hG := h.goodExponents
  have hadj : ∀ {R : List (Finset (Fin n))}, ValidP R → ∀ x y : OpSpace n q t α,
      ⟪avgs (blockAvg q t α) R x, y⟫_ℂ = ⟪x, avgs (blockAvg q t α) R y⟫_ℂ := fun hR x y =>
    (hO.isStarProjection_avgs hR.1).isSelfAdjoint.isSymmetric x y
  -- after the last instruction there is no factor
  have h0 : Holds (blockAvg q t α) (regionV q t α) L (vecE Y) u none f [] := fun R hR _ => by
    have h1 := hY R hR.valid
    have h2 : form (blockAvg q t α) (regionV q t α) L R [] (vecE Y) = hsN (partCE t α R Y) := by
      have h3 := (hO.isStarProjection_avgs hR.valid.1).isIdempotentElem.eq
      unfold form
      rw [factorsOp_nil, one_mul, ← h3, mul_apply_eq_comp, ← hadj hR.valid, avgs_blockAvg hR.valid.1, Rqc.hsCLM_vecE,
        ← norm_vecE_sq]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rwa [h2, ← one_mul (potPhi R)]
  have h1 := hrun.holds hO hG (evenThreads_of_startsAs hT.1) h0
  rw [actGates_vecE, ← hW.chanList_eq α] at h1
  have h2 := linkForm_start_le hO hG hP hT (hΛ.pairwise_edgeSites hd) h1
  have h3 : linkForm (blockAvg q t α) (regionV q t α) L (readTau C c b s₀) P [] d (vecE (chanList t 0 α W Y)) =
      (⟪vecE (partCE t α P (chanList t 0 α W Y)),
        linkWeight q t α L (readTau C c b s₀) d (vecE (partCE t α P (chanList t 0 α W Y)))⟫_ℂ).re := by
    have h4 : linksOp (regionV q t α) L (readTau C c b s₀) d = linkWeight q t α L (readTau C c b s₀) d := rfl
    unfold linkForm
    rw [factorsOp_nil, one_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hadj hP, h4, avgs_blockAvg hP.1, Rqc.hsCLM_vecE]
  rw [h3] at h2
  refine h2.trans (Real.exp_le_exp.2 (le_of_eq ?_))
  unfold readCost
  push_cast
  ring

end StrongKDesign

end
