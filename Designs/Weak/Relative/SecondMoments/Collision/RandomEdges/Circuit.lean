import Designs.Graphs.EdgeWeight
import Designs.Graphs.GraphPacking
import Designs.Model.RandomSchedule
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Designs.TwoCopies.Criteria.SameValue
import Designs.Weak.Relative.HigherMoments.RandomEdges.UntouchedSites
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.CollisionWeights
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Statement
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.UntouchedChannel

/-!
# Anticoncentration and relative error, random edges: from the label chain to circuits

`anticoncentrationRelativeRandomEdges_of`: the label-chain theorem `CollisionRelativeRandomEdges` implies the theorem
about circuits, `ApproxDesign.AnticoncentrationRelativeRandomEdges`.

## Proof

The `T'` gates are split into three blocks that fire one after the other: the first `T` gates `S`, then `s` gates `G₁`,
then `j` gates `G₀`. The last two blocks have about the same length. Notation: `λ = q² (q² + 1)/2`, `g = (q + 1)/2`,
`u(S)` is the number of sites that `S` leaves untouched, `d(S) ≥ 0` the relative deviation of the label chain of `S` at
the labels that are all `plus`, and `r = exp (- log⁺ (M/ε))`.

* The mean of `W(S) = g^u(S) (1 + d(S))` is at most `1 + M`: this is the assumption on the collision probability
  (`meanCollision_randomEdgeLaw`).
* For fixed `S` and `G₀`, the average over `G₁` of the label chain of the whole list is within a factor `1 ± r d(S)` of
  its Haar value (`abs_middle_le`). This uses the label-chain theorem for `S` followed by `G₁`; the gates `G₀` act as a
  stochastic matrix.
* The mean over `G₀` of `λ` to the power of the number of sites of `F` that `G₀` leaves untouched is at most
  `(1 + (λ - 1) (1 - 1/(2E))^j)^|F|` (`mean_pow_untouched_le`), and `(λ - 1) (1 - 1/(2E))^j ≤ r (g - 1)`.
* So for fixed `S` the means over `G₁` and `G₀` of `λ^u K` and of `(2 - λ^u) K`, where `u` and `K` belong to the whole
  list, are at most `1 + r (W(S) - 1)` and at least `1 - r (W(S) - 1)` times the Haar value (`upper_block`,
  `lower_block`, `weight_le`).
* The mean over `S` gives `1 ± r M`, and `r M ≤ ε`. The bounds `momentLe_of_untouched` and `momentGe_of_untouched` turn
  this into the relative error of the circuit.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision.RandomEdges

open StrongDesign StrongKDesign

variable {n q : ℕ}

/-! ## Independent gates drawn from a law -/

section Means

variable {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)

theorem mean_iid_eq (T : ℕ) (f : List (Edge n) → ℝ) :
    (iidSchedule w h0 h1 T).mean f = (RandomSchedule.concat (List.replicate T (edgeBlock w h0 h1))).mean f :=
  (Boundary.mean_concat_edgeBlock w h0 h1 T f).symm

theorem mean_iid_zero (f : List (Edge n) → ℝ) : (iidSchedule w h0 h1 0).mean f = f [] := by
  rw [mean_iid_eq, List.replicate_zero, RandomSchedule.mean_concat_nil]

theorem mean_iid_succ (j : ℕ) (f : List (Edge n) → ℝ) :
    (iidSchedule w h0 h1 (j + 1)).mean f =
      ∑ e, w e * (iidSchedule w h0 h1 j).mean fun G => f (e :: G) := by
  rw [mean_iid_eq, List.replicate_succ, RandomSchedule.mean_concat_cons]
  change ∑ e : Edge n, w e * (RandomSchedule.concat (List.replicate j (edgeBlock w h0 h1))).mean
    (fun G => f ([e] ++ G)) = _
  refine Finset.sum_congr rfl fun e _ => ?_
  exact congrArg (fun z : ℝ => w e * z) (mean_iid_eq h0 h1 j fun G => f (e :: G)).symm

/-- `a + b` independent gates are `a` gates and then `b` gates. -/
theorem mean_iid_add (a b : ℕ) (f : List (Edge n) → ℝ) :
    (iidSchedule w h0 h1 (a + b)).mean f =
      (iidSchedule w h0 h1 a).mean fun A => (iidSchedule w h0 h1 b).mean fun B => f (A ++ B) := by
  have h : ∀ A : List (Edge n), (iidSchedule w h0 h1 b).mean (fun B => f (A ++ B)) =
      (RandomSchedule.concat (List.replicate b (edgeBlock w h0 h1))).mean fun B => f (A ++ B) :=
    fun A => mean_iid_eq h0 h1 b _
  rw [mean_iid_eq h0 h1 (a + b) f, List.replicate_add, RandomSchedule.mean_concat_append,
    mean_iid_eq h0 h1 a (fun A => (iidSchedule w h0 h1 b).mean fun B => f (A ++ B))]
  simp only [h]

theorem reverse_ofFn_rev {T : ℕ} (S : Fin T → Edge n) :
    (List.ofFn S).reverse = List.ofFn (StrongDesign.rev S) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, StrongDesign.rev, Function.comp_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

/-- Independent gates have the same law in the reversed order. -/
theorem mean_iid_reverse (T : ℕ) (f : List (Edge n) → ℝ) :
    (iidSchedule w h0 h1 T).mean (fun G => f G.reverse) = (iidSchedule w h0 h1 T).mean f := by
  change ∑ S : Fin T → Edge n, schedWeight w S * f (List.ofFn S).reverse =
    ∑ S : Fin T → Edge n, schedWeight w S * f (List.ofFn S)
  refine Fintype.sum_equiv (revEquiv T) _ _ fun S => ?_
  change _ = schedWeight w (StrongDesign.rev S) * f (List.ofFn (StrongDesign.rev S))
  rw [schedWeight_rev, reverse_ofFn_rev]

end Means

theorem mean_affine (X : RandomSchedule n) (a b : ℝ) (f : List (Edge n) → ℝ) :
    X.mean (fun S => a + b * f S) = a + b * X.mean f := by
  have h1 : X.mean (fun S => a + b * f S) = X.mean (fun _ => a) + X.mean (fun S => b * f S) :=
    X.mean_add (fun _ => a) fun S => b * f S
  have h2 : X.mean (fun _ => a) = a := X.mean_const a
  have h3 : X.mean (fun S => b * f S) = b * X.mean f := X.mean_const_mul b f
  rw [h1, h2, h3]

/-! ## Untouched sites after independent gates -/

theorem untouched_nil : untouched ([] : List (Edge n)) = univ := by
  ext k
  simp [mem_untouched_iff]

theorem inter_untouched_cons (F : Finset (Fin n)) (e : Edge n) (G : List (Edge n)) :
    F ∩ untouched (e :: G) = ((F.erase e.1.1).erase e.1.2) ∩ untouched G := by
  ext k
  simp only [Finset.mem_inter, mem_untouched_iff, Finset.mem_erase, List.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨hF, ⟨h1, h2⟩, h⟩
    exact ⟨⟨h2.symm, h1.symm, hF⟩, h⟩
  · rintro ⟨⟨h2, h1, hF⟩, h⟩
    exact ⟨hF, ⟨h1.symm, h2.symm⟩, h⟩

/-- **Untouched sites of `j` independent gates**, if every gate acts on every site with probability at least `κ`. -/
theorem mean_pow_untouched_le {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {κ μ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hμ : 0 ≤ μ)
    (hκ : ∀ z, κ ≤ ∑ e : Edge n, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0)) (j : ℕ) :
    ∀ F : Finset (Fin n), (iidSchedule w h0 h1 j).mean (fun G => (1 + μ) ^ (F ∩ untouched G).card) ≤
      (1 + μ * (1 - κ / 2) ^ j) ^ F.card := by
  induction j with
  | zero =>
    intro F
    rw [mean_iid_zero, untouched_nil, Finset.inter_univ, pow_zero, mul_one]
  | succ j ih =>
    intro F
    have hy : 0 ≤ μ * (1 - κ / 2) ^ j := mul_nonneg hμ (pow_nonneg (by linarith only [hκ1]) j)
    have hstep : ∀ e : Edge n, (iidSchedule w h0 h1 j).mean (fun G => (1 + μ) ^ (F ∩ untouched (e :: G)).card) ≤
        ∏ _x ∈ (F.erase e.1.1).erase e.1.2, (1 + μ * (1 - κ / 2) ^ j) := by
      intro e
      have h := ih ((F.erase e.1.1).erase e.1.2)
      rw [Finset.prod_const]
      simp only [inter_untouched_cons]
      exact h
    have hprod : ∑ e : Edge n, w e * ∏ _x ∈ (F.erase e.1.1).erase e.1.2, (1 + μ * (1 - κ / 2) ^ j) ≤
        ∏ _x ∈ F, (1 + μ * (1 - κ / 2) ^ j * (1 - κ / 2)) :=
      sum_mul_prod_erase_le h0 h1 (d := fun _ => κ) (y := fun _ => μ * (1 - κ / 2) ^ j) (fun _ => hκ0)
        (fun _ => hκ1) hκ (fun _ => hy) F
    have hlast : ∏ _x ∈ F, (1 + μ * (1 - κ / 2) ^ j * (1 - κ / 2)) = (1 + μ * (1 - κ / 2) ^ (j + 1)) ^ F.card := by
      rw [Finset.prod_const, mul_assoc, ← pow_succ]
    rw [mean_iid_succ, ← hlast]
    exact (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hstep e) (h0 e)).trans hprod

/-! ## The three blocks -/

/-- The gate list of the three blocks. -/
theorem gateList_blocks (S G₁ G₀ : List (Edge n)) :
    gateList (S ++ (G₁ ++ G₀)) = gateList G₀ ++ gateList (S ++ G₁) := by
  simp only [gateList, List.map_append, List.reverse_append, List.append_assoc]

theorem card_untouched_blocks_le (S G₁ G₀ : List (Edge n)) :
    (untouched (S ++ (G₁ ++ G₀))).card ≤ (untouched S ∩ untouched G₀).card := by
  refine Finset.card_le_card fun k hk => ?_
  rw [mem_untouched_iff] at hk
  refine Finset.mem_inter.2 ⟨mem_untouched_iff.2 fun e he => ?_, mem_untouched_iff.2 fun e he => ?_⟩
  · exact hk e (List.mem_append.2 (Or.inl he))
  · exact hk e (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr he))))

/-- **The middle block.** If the average over `G₁` of the label chain of `S ++ G₁` is within `η` of its Haar value, in
relative error, then so is that of `S ++ (G₁ ++ G₀)`, for every `G₀`. -/
theorem abs_middle_le (hq : 2 ≤ q) (X : RandomSchedule n) (S G₀ : List (Edge n)) {η : ℝ}
    (hK : ∀ a b : Config n, parity a = parity b →
      |X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) a b) / sectorWeight (q : ℝ) b - 1| ≤ η)
    {a b : Config n} (hab : parity a = parity b) :
    |X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) - sectorWeight (q : ℝ) b| ≤
      sectorWeight (q : ℝ) b * η := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hw := sectorWeight_pos hq' b
  have e1 : X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) =
      ∑ c, schedKernel (q : ℝ) (gateList G₀) a c *
        X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) c b) := by
    have e2 : (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) = fun G₁ =>
        ∑ c, schedKernel (q : ℝ) (gateList G₀) a c * schedKernel (q : ℝ) (gateList (S ++ G₁)) c b :=
      funext fun G₁ => by rw [gateList_blocks, kernel_append]
    rw [e2]
    refine (X.mean_sum Finset.univ fun c G₁ =>
      schedKernel (q : ℝ) (gateList G₀) a c * schedKernel (q : ℝ) (gateList (S ++ G₁)) c b).trans ?_
    exact Finset.sum_congr rfl fun c _ => X.mean_const_mul _ _
  have e3 : X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) - sectorWeight (q : ℝ) b =
      ∑ c, schedKernel (q : ℝ) (gateList G₀) a c *
        (X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) c b) - sectorWeight (q : ℝ) b) := by
    have e4 : ∑ c, schedKernel (q : ℝ) (gateList G₀) a c * sectorWeight (q : ℝ) b = sectorWeight (q : ℝ) b := by
      rw [← Finset.sum_mul, sum_kernel hq', one_mul]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [e4, e1]
  have hterm : ∀ c, |schedKernel (q : ℝ) (gateList G₀) a c *
        (X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) c b) - sectorWeight (q : ℝ) b)| ≤
      schedKernel (q : ℝ) (gateList G₀) a c * (sectorWeight (q : ℝ) b * η) := by
    intro c
    have hk := kernel_nonneg hq' (gateList G₀) a c
    rw [abs_mul, abs_of_nonneg hk]
    by_cases hc : parity a = parity c
    · refine mul_le_mul_of_nonneg_left ?_ hk
      have h := hK c b (hc.symm.trans hab)
      generalize X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) c b) = m at h ⊢
      have e5 : m - sectorWeight (q : ℝ) b = sectorWeight (q : ℝ) b * (m / sectorWeight (q : ℝ) b - 1) := by
        rw [mul_sub, mul_div_cancel₀ _ hw.ne', mul_one]
      rw [e5, abs_mul, abs_of_pos hw]
      exact mul_le_mul_of_nonneg_left h hw.le
    · rw [sched_parity hq' _ hc, zero_mul, zero_mul]
  rw [e3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [← Finset.sum_mul, sum_kernel hq', one_mul]

/-- The upper bound for a fixed first block. -/
theorem upper_block (hq : 2 ≤ q) (X Y : RandomSchedule n) (S : List (Edge n)) {η ρ : ℝ} (hη : 0 ≤ η)
    (hK : ∀ a b : Config n, parity a = parity b →
      |X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) a b) / sectorWeight (q : ℝ) b - 1| ≤ η)
    (hY : Y.mean (fun G₀ => twirlConst q ^ (untouched S ∩ untouched G₀).card) ≤ ρ)
    {a b : Config n} (hab : parity a = parity b) :
    X.mean (fun G₁ => Y.mean fun G₀ => twirlConst q ^ (untouched (S ++ (G₁ ++ G₀))).card *
        schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) ≤
      sectorWeight (q : ℝ) b * (ρ * (1 + η)) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hw := sectorWeight_pos hq' b
  have hl : 1 ≤ twirlConst q := one_le_two.trans (two_le_twirlConst hq)
  rw [RandomSchedule.mean_comm X Y fun G₁ G₀ => twirlConst q ^ (untouched (S ++ (G₁ ++ G₀))).card *
    schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b]
  have hstep : ∀ G₀ : List (Edge n),
      X.mean (fun G₁ => twirlConst q ^ (untouched (S ++ (G₁ ++ G₀))).card *
        schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) ≤
      sectorWeight (q : ℝ) b * (1 + η) * twirlConst q ^ (untouched S ∩ untouched G₀).card := by
    intro G₀
    have hpow : 0 ≤ twirlConst q ^ (untouched S ∩ untouched G₀).card := pow_nonneg (zero_le_one.trans hl) _
    have h1 : X.mean (fun G₁ => twirlConst q ^ (untouched (S ++ (G₁ ++ G₀))).card *
          schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) ≤
        X.mean (fun G₁ => twirlConst q ^ (untouched S ∩ untouched G₀).card *
          schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) :=
      X.mean_mono fun G₁ => mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hl (card_untouched_blocks_le S G₁ G₀)) (kernel_nonneg hq' _ a b)
    have h2 : X.mean (fun G₁ => twirlConst q ^ (untouched S ∩ untouched G₀).card *
          schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) =
        twirlConst q ^ (untouched S ∩ untouched G₀).card *
          X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) := X.mean_const_mul _ _
    have h3 := (abs_le.1 (abs_middle_le hq X S G₀ hK hab)).2
    have h4 : X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) ≤
        sectorWeight (q : ℝ) b * (1 + η) := by linarith only [h3]
    rw [h2] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left h4 hpow).trans_eq ?_)
    ring
  refine (Y.mean_mono hstep).trans ?_
  rw [Y.mean_const_mul (sectorWeight (q : ℝ) b * (1 + η)) fun G₀ =>
    twirlConst q ^ (untouched S ∩ untouched G₀).card]
  refine (mul_le_mul_of_nonneg_left hY (mul_nonneg hw.le (by linarith only [hη]))).trans_eq ?_
  ring

/-- The lower bound for a fixed first block. -/
theorem lower_block (hq : 2 ≤ q) (X Y : RandomSchedule n) (S : List (Edge n)) {η ρ : ℝ} (hη : 0 ≤ η)
    (hK : ∀ a b : Config n, parity a = parity b →
      |X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) a b) / sectorWeight (q : ℝ) b - 1| ≤ η)
    (hY : Y.mean (fun G₀ => twirlConst q ^ (untouched S ∩ untouched G₀).card) ≤ ρ)
    {a b : Config n} (hab : parity a = parity b) :
    sectorWeight (q : ℝ) b * (2 - ρ * (1 + η)) ≤
      X.mean (fun G₁ => Y.mean fun G₀ => (2 - twirlConst q ^ (untouched (S ++ (G₁ ++ G₀))).card) *
        schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hw := sectorWeight_pos hq' b
  have hl : 1 ≤ twirlConst q := one_le_two.trans (two_le_twirlConst hq)
  rw [RandomSchedule.mean_comm X Y fun G₁ G₀ => (2 - twirlConst q ^ (untouched (S ++ (G₁ ++ G₀))).card) *
    schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b]
  have hstep : ∀ G₀ : List (Edge n),
      2 * sectorWeight (q : ℝ) b + -(sectorWeight (q : ℝ) b * (1 + η)) *
          twirlConst q ^ (untouched S ∩ untouched G₀).card ≤
        X.mean (fun G₁ => (2 - twirlConst q ^ (untouched (S ++ (G₁ ++ G₀))).card) *
          schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) := by
    intro G₀
    have hpow : 1 ≤ twirlConst q ^ (untouched S ∩ untouched G₀).card := one_le_pow₀ hl
    have h1 : X.mean (fun G₁ => (2 - twirlConst q ^ (untouched S ∩ untouched G₀).card) *
          schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) ≤
        X.mean (fun G₁ => (2 - twirlConst q ^ (untouched (S ++ (G₁ ++ G₀))).card) *
          schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) :=
      X.mean_mono fun G₁ => mul_le_mul_of_nonneg_right
        (sub_le_sub_left (pow_le_pow_right₀ hl (card_untouched_blocks_le S G₁ G₀)) 2) (kernel_nonneg hq' _ a b)
    have h2 : X.mean (fun G₁ => (2 - twirlConst q ^ (untouched S ∩ untouched G₀).card) *
          schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) =
        (2 - twirlConst q ^ (untouched S ∩ untouched G₀).card) *
          X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) := X.mean_const_mul _ _
    have h3 := abs_le.1 (abs_middle_le hq X S G₀ hK hab)
    rw [h2] at h1
    refine le_trans ?_ h1
    generalize X.mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ (G₁ ++ G₀))) a b) = m at h3 ⊢
    generalize twirlConst q ^ (untouched S ∩ untouched G₀).card = p at hpow ⊢
    generalize sectorWeight (q : ℝ) b = z at h3 ⊢
    have h5 : (p - 1) * m ≤ (p - 1) * (z + z * η) :=
      mul_le_mul_of_nonneg_left (by linarith only [h3.2]) (sub_nonneg.2 hpow)
    have h6 : z - z * η ≤ m := by linarith only [h3.1]
    have e1 : 2 * z + -(z * (1 + η)) * p = (z - z * η) - (p - 1) * (z + z * η) := by ring
    have e2 : (2 - p) * m = m - (p - 1) * m := by ring
    rw [e1, e2]
    exact sub_le_sub h6 h5
  refine le_trans ?_ (Y.mean_mono hstep)
  rw [mean_affine Y (2 * sectorWeight (q : ℝ) b) (-(sectorWeight (q : ℝ) b * (1 + η))) fun G₀ =>
    twirlConst q ^ (untouched S ∩ untouched G₀).card]
  have h7 := mul_le_mul_of_nonneg_left hY (mul_nonneg hw.le (by linarith only [hη]) : 0 ≤
    sectorWeight (q : ℝ) b * (1 + η))
  have e3 : sectorWeight (q : ℝ) b * (2 - ρ * (1 + η)) =
      2 * sectorWeight (q : ℝ) b - sectorWeight (q : ℝ) b * (1 + η) * ρ := by ring
  rw [e3, neg_mul, ← sub_eq_add_neg]
  exact sub_le_sub_left h7 _

/-! ## Arithmetic -/

/-- `(1 + δ)^y ≤ 1 + r (g^y - 1)` for `δ ≤ r (g - 1)` and `r ≤ 1`. -/
theorem one_add_pow_le {r δ δ₀ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ : 0 ≤ δ) (hδ₀ : 0 ≤ δ₀) (h : δ ≤ r * δ₀) (y : ℕ) :
    (1 + δ) ^ y ≤ 1 + r * ((1 + δ₀) ^ y - 1) := by
  induction y with
  | zero => rw [pow_zero, pow_zero, sub_self, mul_zero, add_zero]
  | succ y ih =>
    have hg : 1 ≤ (1 + δ₀) ^ y := one_le_pow₀ (by linarith only [hδ₀])
    rw [pow_succ, pow_succ]
    generalize (1 + δ₀) ^ y = g at ih hg ⊢
    generalize (1 + δ) ^ y = p at ih ⊢
    have h1 : p * (1 + δ) ≤ (1 + r * (g - 1)) * (1 + r * δ₀) :=
      mul_le_mul ih (by linarith only [h]) (by linarith only [hδ])
        (add_nonneg zero_le_one (mul_nonneg hr0 (sub_nonneg.2 hg)))
    have h2 : 0 ≤ r * (1 - r) * ((g - 1) * δ₀) :=
      mul_nonneg (mul_nonneg hr0 (sub_nonneg.2 hr1)) (mul_nonneg (sub_nonneg.2 hg) hδ₀)
    have e : 1 + r * (g * (1 + δ₀) - 1) = (1 + r * (g - 1)) * (1 + r * δ₀) + r * (1 - r) * ((g - 1) * δ₀) := by ring
    rw [e]
    linarith only [h1, h2]

/-- The two errors of a fixed first block together. -/
theorem weight_le {r δ δ₀ θ d : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ : 0 ≤ δ) (hδ₀ : 0 ≤ δ₀) (h : δ ≤ r * δ₀)
    (hd : 0 ≤ d) (hθ0 : 0 ≤ θ) (hθ : θ ≤ r) (y : ℕ) :
    (1 + δ) ^ y * (1 + θ * d) ≤ 1 + r * ((1 + δ₀) ^ y * (1 + d) - 1) := by
  have h1 := one_add_pow_le hr0 hr1 hδ hδ₀ h y
  have hg : 1 ≤ (1 + δ₀) ^ y := one_le_pow₀ (by linarith only [hδ₀])
  generalize (1 + δ₀) ^ y = g at h1 hg ⊢
  generalize (1 + δ) ^ y = p at h1 ⊢
  have h2 : θ * d ≤ r * d := mul_le_mul_of_nonneg_right hθ hd
  have h3 : p * (1 + θ * d) ≤ (1 + r * (g - 1)) * (1 + r * d) :=
    mul_le_mul h1 (by linarith only [h2]) (add_nonneg zero_le_one (mul_nonneg hθ0 hd))
      (add_nonneg zero_le_one (mul_nonneg hr0 (sub_nonneg.2 hg)))
  have h4 : 0 ≤ r * (1 - r) * ((g - 1) * d) :=
    mul_nonneg (mul_nonneg hr0 (sub_nonneg.2 hr1)) (mul_nonneg (sub_nonneg.2 hg) hd)
  have e : 1 + r * (g * (1 + d) - 1) = (1 + r * (g - 1)) * (1 + r * d) + r * (1 - r) * ((g - 1) * d) := by ring
  rw [e]
  linarith only [h3, h4]

theorem le_exp_self (x : ℝ) : x ≤ Real.exp x := by
  have h := Real.add_one_le_exp x
  linarith only [h]

/-- The rate of the middle block. -/
theorem middle_rate {C E L s : ℝ} (hC : 1 ≤ C) (hE : 1 ≤ E) (hs : C * E * (1 + C + L) ≤ s) :
    C * Real.exp (-(s / (C * E))) ≤ Real.exp (-L) := by
  have hCE : 0 < C * E := mul_pos (by linarith only [hC]) (by linarith only [hE])
  have h1 : C + L ≤ s / (C * E) := by
    rw [le_div_iff₀ hCE]
    have e : (C + L) * (C * E) = C * E * (1 + C + L) - C * E := by ring
    linarith only [hs, e, hCE]
  have h2 : Real.exp (-(s / (C * E))) ≤ Real.exp (-(C + L)) := Real.exp_le_exp.2 (neg_le_neg h1)
  calc C * Real.exp (-(s / (C * E))) ≤ Real.exp C * Real.exp (-(C + L)) :=
        mul_le_mul (le_exp_self C) h2 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-L) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- The rate of the last block. -/
theorem last_rate {A E L δ₀ : ℝ} {j : ℕ} (hE : 1 ≤ E) (hδ₀ : 0 ≤ δ₀) (hA : 0 ≤ A) (hj : 2 * E * (A + L) ≤ j) :
    δ₀ * A * (1 - 1 / E / 2) ^ j ≤ Real.exp (-L) * δ₀ := by
  -- `A ≥ 0` holds in the application, but the proof does not need it
  have _ := hA
  have hE0 : 0 < E := by linarith only [hE]
  have h1E : 1 / E ≤ 1 := (div_le_one hE0).2 hE
  have h1 : (1 - 1 / E / 2) ^ j ≤ Real.exp (-(1 / E / 2)) ^ j :=
    pow_le_pow_left₀ (by linarith only [h1E]) (Real.one_sub_le_exp_neg _) j
  have h2 : A + L ≤ j * (1 / E / 2) := by
    have e : (j : ℝ) * (1 / E / 2) = j / (2 * E) := by
      rw [div_div, mul_one_div, mul_comm E 2]
    rw [e, le_div_iff₀ (mul_pos two_pos hE0)]
    linarith only [hj]
  have h3 : Real.exp (-(1 / E / 2)) ^ j ≤ Real.exp (-(A + L)) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [mul_neg]
    exact neg_le_neg h2
  have h4 : A * (1 - 1 / E / 2) ^ j ≤ Real.exp (-L) := by
    calc A * (1 - 1 / E / 2) ^ j ≤ Real.exp A * Real.exp (-(A + L)) :=
          mul_le_mul (le_exp_self A) (h1.trans h3) (pow_nonneg (by linarith only [h1E]) j) (Real.exp_pos _).le
      _ = Real.exp (-L) := by
          rw [← Real.exp_add]
          congr 1
          ring
  calc δ₀ * A * (1 - 1 / E / 2) ^ j = δ₀ * (A * (1 - 1 / E / 2) ^ j) := mul_assoc _ _ _
    _ ≤ δ₀ * Real.exp (-L) := mul_le_mul_of_nonneg_left h4 hδ₀
    _ = Real.exp (-L) * δ₀ := mul_comm _ _

theorem posLog_nonneg_aux (y : ℝ) : 0 ≤ Real.posLog y := by
  first
    | exact Real.posLog_nonneg
    | exact le_max_left 0 (Real.log y)

theorem log_le_posLog_aux (y : ℝ) : Real.log y ≤ Real.posLog y := by
  first
    | exact le_max_right 0 (Real.log y)
    | exact Real.log_le_posLog

/-- `exp (- log⁺ (M/ε)) M ≤ ε`. -/
theorem exp_neg_posLog_mul_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    Real.exp (-Real.posLog (M / ε)) * M ≤ ε := by
  have h1 : M / ε ≤ Real.exp (Real.posLog (M / ε)) := by
    rcases (div_nonneg hM hε.le).eq_or_lt with h | h
    · rw [← h]
      exact (Real.exp_pos _).le
    · calc M / ε = Real.exp (Real.log (M / ε)) := (Real.exp_log h).symm
        _ ≤ Real.exp (Real.posLog (M / ε)) := Real.exp_le_exp.2 (log_le_posLog_aux _)
  have h2 : M ≤ Real.exp (Real.posLog (M / ε)) * ε := (div_le_iff₀ hε).1 h1
  have h3 : Real.exp (-Real.posLog (M / ε)) * Real.exp (Real.posLog (M / ε)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-Real.posLog (M / ε)) * M
      ≤ Real.exp (-Real.posLog (M / ε)) * (Real.exp (Real.posLog (M / ε)) * ε) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = ε := by rw [← mul_assoc, h3, one_mul]

/-- The two lengths `s` and `j`, from the number `k` of further gates. -/
theorem lengths {A C E L k s j : ℝ} (hA : 0 ≤ A) (hC : 1 ≤ C) (hE : 1 ≤ E) (hL : 0 ≤ L)
    (hk : (2 * C * (1 + C) + 4 * A + 5) * E * (1 + L) ≤ k) (hs : k ≤ 2 * s) (hj : k ≤ 2 * j + 1) :
    C * E * (1 + C + L) ≤ s ∧ 2 * E * (A + L) ≤ j := by
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hE0 : 0 ≤ E := by linarith only [hE]
  have p1 : 0 ≤ C * E * (C * L) := mul_nonneg (mul_nonneg hC0 hE0) (mul_nonneg hC0 hL)
  have p2 : 0 ≤ C * E * (1 + C + L) :=
    mul_nonneg (mul_nonneg hC0 hE0) (by linarith only [hC0, hL])
  have p3 : 0 ≤ E * (A * L) := mul_nonneg hE0 (mul_nonneg hA hL)
  have p4 : 0 ≤ E * A := mul_nonneg hE0 hA
  have p5 : 0 ≤ E * L := mul_nonneg hE0 hL
  have e : (2 * C * (1 + C) + 4 * A + 5) * E * (1 + L) =
      2 * (C * E * (1 + C + L)) + 2 * (C * E * (C * L)) + 4 * (E * (A * L)) + 4 * (E * A) + 5 * E + 5 * (E * L) := by
    ring
  rw [e] at hk
  refine ⟨by linarith only [hk, hs, p1, p3, p4, p5, hE0], ?_⟩
  have e2 : 2 * E * (A + L) = 2 * (E * A) + 2 * (E * L) := by ring
  rw [e2]
  linarith only [hk, hj, p1, p2, p3, p4, p5, hE]

theorem exists_split (k : ℕ) : ∃ s j : ℕ, k = s + j ∧ k ≤ 2 * s ∧ k ≤ 2 * j + 1 :=
  ⟨k - k / 2, k / 2, by omega, by omega, by omega⟩

/-! ## The label-chain theorem for a list of edges -/

section Chain

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The label-chain theorem, with the gates of the first block and the averaged gates in one list. -/
theorem abs_mean_kernel_le (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1) {C : ℝ} {s : ℕ} (S : List (Edge n))
    (h : ∀ a b : Config n, parity a = parity b →
      |(∑ γ : Fin s → Edge n, schedWeight (reW G) γ * schedKernel (q : ℝ)
          (((List.ofFn γ).map fun e => (⟨e.1.1, e.1.2, e.2⟩ : Gate n)) ++ gateList S) a b) /
          sectorWeight (q : ℝ) b - 1| ≤
        C * Real.exp (-(s / (C * reE G))) * (schedKernel (q : ℝ) (gateList S) (fun _ => true) (fun _ => true) /
          sectorWeight (q : ℝ) (fun _ : Fin n => true) - 1))
    (a b : Config n) (hab : parity a = parity b) :
    |(iidSchedule (reW G) h0 h1 s).mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) a b) /
        sectorWeight (q : ℝ) b - 1| ≤
      C * Real.exp (-(s / (C * reE G))) * relDev (q : ℝ) (gateList S) plus plus := by
  have e1 : (iidSchedule (reW G) h0 h1 s).mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) a b) =
      (iidSchedule (reW G) h0 h1 s).mean fun G₁ => schedKernel (q : ℝ) (G₁.map toGate ++ gateList S) a b := by
    have e2 : ∀ G₁ : List (Edge n), gateList (S ++ G₁) = G₁.reverse.map toGate ++ gateList S := fun G₁ => by
      simp only [gateList, List.map_append, List.reverse_append, List.map_reverse]
    simp only [e2]
    exact mean_iid_reverse h0 h1 s fun G₁ => schedKernel (q : ℝ) (G₁.map toGate ++ gateList S) a b
  rw [e1]
  exact h a b hab

end Chain

/-! ## The theorem -/

/-- **From the label chain to circuits, random edges.** -/
theorem relativeDesign_of_lengths (hn : 2 ≤ n) (hq : 2 ≤ q) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) {C A M ε : ℝ} (hC : 1 ≤ C) (hA : ((q : ℝ) - 1) / 2 * A = twirlConst q - 1) (hA0 : 0 ≤ A)
    (hM : 0 ≤ M) (hε : 0 < ε) (x : Reg n q) (T s j : ℕ)
    (h : ∀ (t : ℕ) (R : List (Gate n)), C * reE G ≤ t → ∀ a b : Config n, parity a = parity b →
      |(∑ γ : Fin t → Edge n, schedWeight (reW G) γ * schedKernel (q : ℝ)
          (((List.ofFn γ).map fun e => (⟨e.1.1, e.1.2, e.2⟩ : Gate n)) ++ R) a b) /
          sectorWeight (q : ℝ) b - 1| ≤
        C * Real.exp (-(t / (C * reE G))) * (schedKernel (q : ℝ) R (fun _ => true) (fun _ => true) /
          sectorWeight (q : ℝ) (fun _ : Fin n => true) - 1))
    (hcoll : ApproxDesign.meanCollision (ApproxDesign.randomEdgeLaw q (reW G) T) x ≤
      (1 + M) * (2 / ((q : ℝ) ^ n + 1)))
    (hs : C * reE G * (1 + C + Real.posLog (M / ε)) ≤ s) (hj : 2 * reE G * (A + Real.posLog (M / ε)) ≤ j) :
    ApproxDesign.IsRelativeDesign (ApproxDesign.randomEdgeLaw q (reW G) (T + (s + j))) 2 ε := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (1 : ℝ) < q := by linarith only [hq2]
  have hEpos : 0 < reE G := reE_pos hn hG
  have hE : (1 : ℝ) ≤ reE G := by exact_mod_cast hEpos
  have h0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have h1 : ∑ e, reW G e = 1 := sum_reW hEpos
  have hC0 : 0 < C := by linarith only [hC]
  have hCE : 0 < C * (reE G : ℝ) := mul_pos hC0 (by linarith only [hE])
  have hL : 0 ≤ Real.posLog (M / ε) := posLog_nonneg_aux _
  -- the deviations of the first block are nonnegative
  have hd : ∀ S : List (Edge n), 0 ≤ relDev (q : ℝ) (gateList S) (plus : Config n) plus := by
    intro S
    have h2 := (abs_nonneg _).trans (h ⌈C * (reE G : ℝ)⌉₊ (gateList S) (Nat.le_ceil _) plus plus rfl)
    refine le_of_mul_le_mul_left ?_ (mul_pos hC0 (Real.exp_pos (-((⌈C * (reE G : ℝ)⌉₊ : ℝ) / (C * reE G)))))
    rw [mul_zero]
    exact h2
  -- the rates
  set r : ℝ := Real.exp (-Real.posLog (M / ε))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hL)
  have hrM : r * M ≤ ε := exp_neg_posLog_mul_le hM hε
  have hδ₀ : 0 ≤ ((q : ℝ) - 1) / 2 := by linarith only [hq2]
  have hs' : C * (reE G : ℝ) ≤ s := by
    refine le_trans ?_ hs
    exact le_mul_of_one_le_right hCE.le (by linarith only [hC0, hL])
  have hθ : C * Real.exp (-(s / (C * reE G))) ≤ r := middle_rate hC hE hs
  have hθ0 : 0 ≤ C * Real.exp (-((s : ℝ) / (C * reE G))) := mul_nonneg hC0.le (Real.exp_pos _).le
  have hδ : (twirlConst q - 1) * (1 - 1 / (reE G : ℝ) / 2) ^ j ≤ r * (((q : ℝ) - 1) / 2) := by
    rw [← hA]
    exact last_rate hE hδ₀ hA0 hj
  have hl := two_le_twirlConst hq
  have h1E : 1 / (reE G : ℝ) ≤ 1 := (div_le_one (by linarith only [hE])).2 hE
  have h1E0 : 0 ≤ 1 / (reE G : ℝ) := div_nonneg zero_le_one (by linarith only [hE])
  have hδ1 : 0 ≤ (twirlConst q - 1) * (1 - 1 / (reE G : ℝ) / 2) ^ j :=
    mul_nonneg (by linarith only [hl]) (pow_nonneg (by linarith only [h1E]) j)
  -- the last block
  have hcut : IsCutBoundE (reW G) (((1 : ℕ) : ℝ) / reE G) :=
    isCutBoundE_reW hn hG (SimpleGraph.isEdgeConnected_one.2 hG.preconnected)
  rw [Nat.cast_one] at hcut
  have hY : ∀ S : List (Edge n), (iidSchedule (reW G) h0 h1 j).mean
      (fun G₀ => twirlConst q ^ (untouched S ∩ untouched G₀).card) ≤
        (1 + (twirlConst q - 1) * (1 - 1 / (reE G : ℝ) / 2) ^ j) ^ (untouched S).card := by
    intro S
    have h2 := mean_pow_untouched_le h0 h1 h1E0 h1E (by linarith only [hl] : 0 ≤ twirlConst q - 1)
      (hcut.le_site hn) j (untouched S)
    rw [add_sub_cancel] at h2
    exact h2
  -- the weight of the first block
  set W : List (Edge n) → ℝ := fun S => (((q : ℝ) + 1) / 2) ^ (untouched S).card *
    (1 + relDev (q : ℝ) (gateList S) plus plus)
  have hWmean : (iidSchedule (reW G) h0 h1 T).mean W ≤ 1 + M := by
    have hh : (0 : ℝ) < 2 / ((q : ℝ) ^ n + 1) :=
      div_pos two_pos (add_pos (pow_pos (by linarith only [hq2]) n) one_pos)
    refine le_of_mul_le_mul_right ?_ hh
    have h2 := meanCollision_randomEdgeLaw hq h0 T x
    rw [h2] at hcoll
    exact hcoll
  have hweight : ∀ S : List (Edge n),
      (1 + (twirlConst q - 1) * (1 - 1 / (reE G : ℝ) / 2) ^ j) ^ (untouched S).card *
        (1 + C * Real.exp (-((s : ℝ) / (C * reE G))) * relDev (q : ℝ) (gateList S) plus plus) ≤
      1 + r * (W S - 1) := by
    intro S
    have h2 := weight_le hr0 hr1 hδ1 hδ₀ hδ (hd S) hθ0 hθ (untouched S).card
    have e : 1 + ((q : ℝ) - 1) / 2 = ((q : ℝ) + 1) / 2 := by ring
    rw [e] at h2
    exact h2
  have hK : ∀ (S : List (Edge n)) (a b : Config n), parity a = parity b →
      |(iidSchedule (reW G) h0 h1 s).mean (fun G₁ => schedKernel (q : ℝ) (gateList (S ++ G₁)) a b) /
          sectorWeight (q : ℝ) b - 1| ≤
        C * Real.exp (-((s : ℝ) / (C * reE G))) * relDev (q : ℝ) (gateList S) plus plus :=
    fun S => abs_mean_kernel_le G h0 h1 S (h s (gateList S) hs')
  have hη : ∀ S : List (Edge n),
      0 ≤ C * Real.exp (-((s : ℝ) / (C * reE G))) * relDev (q : ℝ) (gateList S) plus plus :=
    fun S => mul_nonneg hθ0 (hd S)
  have hWM : (iidSchedule (reW G) h0 h1 T).mean W - 1 ≤ M := by linarith only [hWmean]
  have hrW : r * ((iidSchedule (reW G) h0 h1 T).mean W - 1) ≤ ε :=
    (mul_le_mul_of_nonneg_left hWM hr0).trans hrM
  -- the upper bound
  have hup : (iidSchedule (reW G) h0 h1 (T + (s + j))).MomentLe q (1 + ε) := by
    refine momentLe_of_untouched (by omega) hq _ fun a b hab => ?_
    have hw := (sectorWeight_pos hq' b).le
    rw [mean_iid_add h0 h1 T (s + j)]
    have h2 : ∀ S : List (Edge n), (iidSchedule (reW G) h0 h1 (s + j)).mean (fun B =>
          twirlConst q ^ (untouched (S ++ B)).card * schedKernel (q : ℝ) (gateList (S ++ B)) a b) ≤
        sectorWeight (q : ℝ) b * (1 - r) + sectorWeight (q : ℝ) b * r * W S := by
      intro S
      rw [mean_iid_add h0 h1 s j]
      refine (upper_block hq _ _ S (hη S) (hK S) (hY S) hab).trans ?_
      refine (mul_le_mul_of_nonneg_left (hweight S) hw).trans_eq ?_
      ring
    refine ((iidSchedule (reW G) h0 h1 T).mean_mono h2).trans ?_
    rw [mean_affine (iidSchedule (reW G) h0 h1 T) (sectorWeight (q : ℝ) b * (1 - r)) (sectorWeight (q : ℝ) b * r) W]
    have h3 := mul_le_mul_of_nonneg_left hrW hw
    have e : sectorWeight (q : ℝ) b * (1 - r) + sectorWeight (q : ℝ) b * r *
          (iidSchedule (reW G) h0 h1 T).mean W =
        sectorWeight (q : ℝ) b + sectorWeight (q : ℝ) b *
          (r * ((iidSchedule (reW G) h0 h1 T).mean W - 1)) := by ring
    rw [e]
    linarith only [h3]
  -- the lower bound
  have hlo : (iidSchedule (reW G) h0 h1 (T + (s + j))).MomentGe q (1 - ε) := by
    refine momentGe_of_untouched (by omega) hq _ fun a b hab => ?_
    have hw := (sectorWeight_pos hq' b).le
    rw [mean_iid_add h0 h1 T (s + j)]
    have h2 : ∀ S : List (Edge n), sectorWeight (q : ℝ) b * (1 + r) + -(sectorWeight (q : ℝ) b * r) * W S ≤
        (iidSchedule (reW G) h0 h1 (s + j)).mean (fun B =>
          (2 - twirlConst q ^ (untouched (S ++ B)).card) * schedKernel (q : ℝ) (gateList (S ++ B)) a b) := by
      intro S
      rw [mean_iid_add h0 h1 s j]
      refine le_trans ?_ (lower_block hq _ _ S (hη S) (hK S) (hY S) hab)
      have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_left (hweight S) 2) hw
      refine le_trans (le_of_eq ?_) h3
      ring
    refine le_trans ?_ ((iidSchedule (reW G) h0 h1 T).mean_mono h2)
    rw [mean_affine (iidSchedule (reW G) h0 h1 T) (sectorWeight (q : ℝ) b * (1 + r))
      (-(sectorWeight (q : ℝ) b * r)) W]
    have h3 := mul_le_mul_of_nonneg_left hrW hw
    have e : sectorWeight (q : ℝ) b * (1 + r) + -(sectorWeight (q : ℝ) b * r) *
          (iidSchedule (reW G) h0 h1 T).mean W =
        sectorWeight (q : ℝ) b - sectorWeight (q : ℝ) b *
          (r * ((iidSchedule (reW G) h0 h1 T).mean W - 1)) := by ring
    rw [e]
    linarith only [h3]
  have hrel := (moment_iff_weakRelLe (by omega) _ ε).1 ⟨hlo, hup⟩
  rw [randLaw_iidSchedule] at hrel
  exact (isRelativeDesign_randomEdgeLaw_iff (by omega) h0 h1 (T + (s + j)) 2 ε).2 hrel

end BlockEquilibration.Collision.RandomEdges

namespace BlockEquilibration.Collision

open StrongDesign StrongKDesign BlockEquilibration.Collision.RandomEdges

/-- **Anticoncentration controls the relative error, random edges.** The theorem about the label chain implies the
theorem about circuits. -/
theorem anticoncentrationRelativeRandomEdges_of (h : CollisionRelativeRandomEdges) :
    ApproxDesign.AnticoncentrationRelativeRandomEdges := by
  intro q hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨C, hC, hmain⟩ := h (q : ℝ) hq2
  have hδ₀ : 0 < ((q : ℝ) - 1) / 2 := by linarith only [hq2]
  have hl := two_le_twirlConst hq
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ((q : ℝ) - 1) / 2 * A = twirlConst q - 1 :=
    ⟨(twirlConst q - 1) / (((q : ℝ) - 1) / 2), div_nonneg (by linarith only [hl]) hδ₀.le,
      mul_div_cancel₀ _ hδ₀.ne'⟩
  have hB : 0 < 2 * C * (1 + C) + 4 * A + 5 := by
    have h1 : 0 ≤ 2 * C * (1 + C) := mul_nonneg (by linarith only [hC]) (by linarith only [hC])
    linarith only [h1, hA0]
  refine ⟨2 * C * (1 + C) + 4 * A + 5, hB, ?_⟩
  intro n G _ x T T' M ε hn hG hM hε _ hcoll hT
  have hE : (1 : ℝ) ≤ reE G := by exact_mod_cast reE_pos hn hG
  have hL : 0 ≤ Real.posLog (M / ε) := posLog_nonneg_aux _
  have hpos : 0 ≤ (2 * C * (1 + C) + 4 * A + 5) * reE G * (1 + Real.posLog (M / ε)) :=
    mul_nonneg (mul_nonneg hB.le (by linarith only [hE])) (by linarith only [hL])
  have hTT : T ≤ T' := by
    have h1 : (T : ℝ) ≤ T' := by linarith only [hT, hpos]
    exact_mod_cast h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hTT
  obtain ⟨s, j, rfl, hs, hj⟩ := exists_split k
  have hs' : ((s + j : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hs
  have hj' : ((s + j : ℕ) : ℝ) ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast hj
  have hk : (2 * C * (1 + C) + 4 * A + 5) * reE G * (1 + Real.posLog (M / ε)) ≤ ((s + j : ℕ) : ℝ) := by
    rw [Nat.cast_add T (s + j)] at hT
    linarith only [hT]
  obtain ⟨h1, h2⟩ := lengths hA0 hC hE hL hk hs' hj'
  exact relativeDesign_of_lengths hn hq G hG hC hA hA0 hM hε x T s j
    (fun t R ht a b hab => hmain n t G R hn hG ht a b hab) hcoll h1 h2

end BlockEquilibration.Collision

end
