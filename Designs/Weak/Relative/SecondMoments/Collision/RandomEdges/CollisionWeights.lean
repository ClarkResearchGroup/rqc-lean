import Designs.Weak.Relative.SecondMoments.ChannelComparison
import Designs.Weak.Relative.SecondMoments.Collision.CollisionProbability

/-!
# The mean collision probability with untouched sites

`kernel_plus_le_meanCollision` bounds the mean collision probability of a circuit from below by its label chain and
loses the sites without a gate. Here is the exact value.

* `meanCollision_circuitLaw`: for a fixed layout `S` with `u` untouched sites and every input,
  `mean collision probability = ((q + 1)/2)^u (1 + d) 2/(q^n + 1)`, where `d = relDev q S plus plus` is the relative
  deviation of the label chain of `S` at the labels that are all `plus`.
* `meanCollision_randomEdgeLaw`: the same for independent random gates, averaged over the layouts.

The proof follows `exists_sweep` and keeps track of the factor: replacing the input of a site by its average over a
unitary of the site changes nothing if the site has a gate, and gives the factor `2/(q + 1)` if it has none.
-/

open Matrix MeasureTheory

noncomputable section

namespace BlockEquilibration.Collision.RandomEdges

open StrongDesign BlockEquilibration.Collision.Probability

variable {n q : ℕ}

/-! ## Lists of gates -/

theorem mem_untouched_iff {S : List (Edge n)} {k : Fin n} :
    k ∈ untouched S ↔ ∀ e ∈ S, e.1.1 ≠ k ∧ e.1.2 ≠ k := by
  simp [untouched]

/-- The two orders of the gates of a schedule agree with each other. -/
theorem gateList_ofFn {T : ℕ} (S : Fin T → Edge n) : gateList (List.ofFn S) = toGateList S := by
  have h : List.map toGate (List.ofFn S) = List.ofFn fun k => toGate (S k) := by
    first
      | (rw [List.map_ofFn]; rfl)
      | rw [List.map_ofFn]
  exact congrArg List.reverse h

theorem ne_of_mem_untouched {S : List (Edge n)} {k : Fin n} (h : k ∈ untouched S) :
    ∀ e ∈ gateList S, k ≠ e.fst ∧ k ≠ e.snd := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
  have h' := mem_untouched_iff.1 h e' he'
  exact ⟨fun hk => h'.1 hk.symm, fun hk => h'.2 hk.symm⟩

theorem exists_gate_of_notMem_untouched {S : List (Edge n)} {k : Fin n} (h : k ∉ untouched S) :
    ∃ e ∈ gateList S, k = e.fst ∨ k = e.snd := by
  by_contra hc
  refine h (mem_untouched_iff.2 fun e he => ?_)
  have hm : toGate e ∈ gateList S := List.mem_reverse.2 (List.mem_map_of_mem he)
  exact ⟨fun hk => hc ⟨toGate e, hm, Or.inl hk.symm⟩, fun hk => hc ⟨toGate e, hm, Or.inr hk.symm⟩⟩

/-! ## The sweep with its exact factor -/

/-- Averaging the input over the sites of `l` multiplies the collision probability by `2/(q + 1)` for every site of `l`
that has no gate. -/
theorem exists_sweep_eq (hq : 2 ≤ q) (S : List (Edge n)) (x : Basis n q) (l : List (Fin n)) (hl : l.Nodup) :
    ∃ X : Fin n → SiteOp q,
      sweepE l (prodOp fun k => sitePoint (x k)) = prodOp X ∧
      (∀ k, k ∉ l → X k = sitePoint (x k)) ∧
      diagL (schedMoment (gateList S) (prodOp X)) =
        (((l.map fun k => if k ∈ untouched S then 2 / ((q : ℝ) + 1) else 1).prod : ℝ) : ℂ) *
          diagL (schedMoment (gateList S) (prodOp fun k => sitePoint (x k))) := by
  induction l with
  | nil =>
    refine ⟨fun k => sitePoint (x k), rfl, fun _ _ => rfl, ?_⟩
    rw [List.map_nil, List.prod_nil, Complex.ofReal_one, one_mul]
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨X, hX, hoff, hD⟩ := ih hl'
    have hXa : X a = sitePoint (x a) := hoff a ha
    have hE : sweepE (a :: l) (prodOp fun k => sitePoint (x k)) =
        prodOp (Function.update X a (siteCE q (X a))) := by
      rw [sweepE_cons, hX, siteE_prodOp]
    have hoff' : ∀ k, k ∉ a :: l → Function.update X a (siteCE q (X a)) k = sitePoint (x k) := by
      intro k hk
      rw [List.mem_cons, not_or] at hk
      rw [Function.update_of_ne hk.1]
      exact hoff k hk.2
    refine ⟨Function.update X a (siteCE q (X a)), hE, hoff', ?_⟩
    rw [List.map_cons, List.prod_cons]
    by_cases ht : a ∈ untouched S
    · have hd : diagL (schedMoment (gateList S) (prodOp (Function.update X a (siteCE q (X a))))) *
            siteDiag (sitePoint (x a)) =
          diagL (schedMoment (gateList S) (prodOp (Function.update X a (sitePoint (x a))))) *
            siteDiag (siteCE q (X a)) :=
        diagAt_schedMoment hq (gateList S) diagL (ne_of_mem_untouched ht) (diagAt_diagL a) X (siteCE q (X a))
          (sitePoint (x a))
      have hupd : Function.update X a (sitePoint (x a)) = X := by
        rw [← hXa]
        exact Function.update_eq_self a X
      have hce : siteDiag (siteCE q (X a)) = ((2 / ((q : ℝ) + 1) : ℝ) : ℂ) := by
        rw [hXa]
        exact siteDiag_siteCE_sitePoint hq (x a)
      rw [hupd, hce, siteDiag_sitePoint, mul_one] at hd
      rw [hd, hD, ite_eq_left ht, Complex.ofReal_mul]
      ring
    · have hs : schedMoment (gateList S) (siteE a (prodOp X)) = schedMoment (gateList S) (prodOp X) :=
        LinearMap.congr_fun (schedMoment_siteE hq (exists_gate_of_notMem_untouched ht)) (prodOp X)
      rw [← siteE_prodOp a X, hs, hD, ite_eq_right ht, one_mul]

/-! ## Fixed layouts -/

/-- The collision probability times `(2/(q + 1))^u` is the entry of the label chain. -/
theorem pow_mul_meanCollision (hq : 2 ≤ q) {T : ℕ} (S : Fin T → Edge n) (x : Reg n q) :
    (2 / ((q : ℝ) + 1)) ^ (untouched (List.ofFn S)).card *
        ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x =
      schedKernel (q : ℝ) (gateList (List.ofFn S)) plus plus * (2 / ((q : ℝ) + 1)) ^ n := by
  obtain ⟨X, hX, -, hD⟩ := exists_sweep_eq hq (List.ofFn S) x (List.finRange n) (List.nodup_finRange n)
  have h1 := diagL_sweep_univ hq (gateList (List.ofFn S)) x
  rw [← Fin.prod_univ_def, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const] at hD
  rw [hX, hD, gateList_ofFn, diagL_schedMoment_points] at h1
  rw [gateList_ofFn]
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_mul]
  exact h1

/-- **Mean collision probability of a fixed layout**, with the factor `(q + 1)/2` for every untouched site. -/
theorem meanCollision_circuitLaw (hq : 2 ≤ q) {T : ℕ} (S : Fin T → Edge n) (x : Reg n q) :
    ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x =
      (((q : ℝ) + 1) / 2) ^ (untouched (List.ofFn S)).card *
        (1 + relDev (q : ℝ) (gateList (List.ofFn S)) plus plus) * (2 / ((q : ℝ) ^ n + 1)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hw : 0 < sectorWeight (q : ℝ) (plus : Config n) := sectorWeight_pos (by linarith only [hq2]) _
  have h1 := pow_mul_meanCollision hq S x
  have hg : ((q : ℝ) + 1) / 2 * (2 / ((q : ℝ) + 1)) = 1 := by
    have h0 : (q : ℝ) + 1 ≠ 0 := by linarith only [hq2]
    rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero two_ne_zero h0)]
  have hK : schedKernel (q : ℝ) (gateList (List.ofFn S)) plus plus =
      (1 + relDev (q : ℝ) (gateList (List.ofFn S)) plus plus) * sectorWeight (q : ℝ) (plus : Config n) := by
    unfold relDev
    rw [add_sub_cancel, div_mul_cancel₀ _ hw.ne']
  rw [hK, mul_assoc, sectorWeight_plus_mul hq] at h1
  rw [mul_assoc, ← h1, ← mul_assoc, ← mul_pow, hg, one_pow, one_mul]

/-! ## Independent random gates -/

/-- **Mean collision probability of independent random gates.** -/
theorem meanCollision_randomEdgeLaw (hq : 2 ≤ q) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ) (x : Reg n q) :
    ApproxDesign.meanCollision (ApproxDesign.randomEdgeLaw q w T) x =
      (∑ S : Fin T → Edge n, schedWeight w S * ((((q : ℝ) + 1) / 2) ^ (untouched (List.ofFn S)).card *
        (1 + relDev (q : ℝ) (gateList (List.ofFn S)) plus plus))) * (2 / ((q : ℝ) ^ n + 1)) := by
  have hc : ∀ y : Reg n q, Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => ‖U y x‖ ^ 4 := by
    intro y
    have hid : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => U y x := continuous_id.matrix_elem y x
    exact hid.norm.pow 4
  have hs : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => ∑ y, ‖U y x‖ ^ 4 :=
    continuous_finsetSum _ fun y _ => hc y
  have h1 : ApproxDesign.meanCollision (ApproxDesign.randomEdgeLaw q w T) x =
      ∑ S : Fin T → Edge n, schedWeight w S *
        ∫ g, ∑ y, ‖StrongDesign.circuit S g y x‖ ^ 4 ∂StrongDesign.gateMeasure q T :=
    ApproxDesign.integral_randomEdgeLaw hw T hs
  have h2 : ∀ S : Fin T → Edge n, ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x =
      ∫ g, ∑ y, ‖StrongDesign.circuit S g y x‖ ^ 4 ∂StrongDesign.gateMeasure q T :=
    fun S => ApproxDesign.integral_circuitLaw S hs
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← h2 S, meanCollision_circuitLaw hq S x, mul_assoc (schedWeight w S)]

end BlockEquilibration.Collision.RandomEdges

end
