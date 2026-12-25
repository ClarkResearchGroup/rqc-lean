import Designs.Strong.Additive.SecondMoments.Trees.Local.Defs

/-!
# The restricted voter semigroup: positivity, comparison, independence

* `semi_add`, `semi_le_semi`, `semi_const`, `semi_monotone`, `semi_depOn`: `semi q r A t` is a Markov semigroup that
  preserves monotone functions and functions of `V ∩ A`.
* `semi_mul_left`, `semi_semi_le`, `semi_prod_le`: disjoint regions behave independently, and restricting to them lowers
  monotone functions.
* `le_semi_of_subsolution`: subsolutions of `u' = gen u` stay below the semigroup.
* `exp_mul_ind_le_semi`, `hop_le_semi`: lower bounds for staying active and for one step along an edge.
-/

open Finset

noncomputable section

namespace StrongDesign.Local

variable {n q : ℕ} {r : Edge n → ℝ} {A B C : Finset (Fin n)} {f g : Fn n} {s t : ℝ}

noncomputable local instance : NormedAlgebra ℚ (Fn n →L[ℝ] Fn n) := NormedAlgebra.restrictScalars ℚ ℝ _

/-! ## One gate of the restricted process -/

/-- The set after the edge `e` rings in the process restricted to `A`, with coin `β`. -/
def regionStep (A : Finset (Fin n)) (e : Edge n) (β : Bool) (V : Finset (Fin n)) : Finset (Fin n) :=
  if e.1.1 ∈ A ∧ e.1.2 ∈ A then Coins.step V e β
  else if e.1.1 ∈ A then (if β then V else V.erase e.1.1)
  else if e.1.2 ∈ A then (if β then V else V.erase e.1.2)
  else V

theorem edgeGen_eq_regionStep (A : Finset (Fin n)) (e : Edge n) (f : Fn n) (V : Finset (Fin n)) :
    edgeGen q A e f V
      = coefP q * f (regionStep A e true V) + (1 - coefP q) * f (regionStep A e false V) - f V := by
  unfold edgeGen regionStep
  by_cases h : e.1.1 ∈ A ∧ e.1.2 ∈ A
  · simp [h, gateOp]
  by_cases h1 : e.1.1 ∈ A
  · have h2 : e.1.2 ∉ A := fun h2 => h ⟨h1, h2⟩
    simp [h1, h2, killOp]
  by_cases h2 : e.1.2 ∈ A
  · simp [h1, h2, killOp]
  simp only [h1, h2, and_self, ite_false, LinearMap.zero_apply, Pi.zero_apply]
  ring

/-- A site that is not an endpoint keeps its membership. -/
theorem mem_regionStep_of_ne (A : Finset (Fin n)) (e : Edge n) (β : Bool) (V : Finset (Fin n)) {x : Fin n}
    (h1 : x ≠ e.1.1) (h2 : x ≠ e.1.2) : x ∈ regionStep A e β V ↔ x ∈ V := by
  unfold regionStep
  split_ifs
  · exact Coins.mem_step_iff β (Or.inr ⟨h1, h2⟩)
  all_goals simp [Finset.mem_erase, h1, h2]

/-- A site outside the region keeps its membership. -/
theorem mem_regionStep_of_not_mem (e : Edge n) (β : Bool) (V : Finset (Fin n)) {x : Fin n} (hx : x ∉ A) :
    x ∈ regionStep A e β V ↔ x ∈ V := by
  unfold regionStep
  split_ifs with h h1 _ h2
  · exact Coins.mem_step_iff β (Or.inr ⟨fun hy => hx (hy ▸ h.1), fun hy => hx (hy ▸ h.2)⟩)
  · rfl
  · have : x ≠ e.1.1 := fun hy => hx (hy ▸ h1)
    simp [Finset.mem_erase, this]
  · rfl
  · have : x ≠ e.1.2 := fun hy => hx (hy ▸ h2)
    simp [Finset.mem_erase, this]
  · rfl

/-- One gate with a fixed coin is monotone in the set. -/
theorem step_subset_step {V V' : Finset (Fin n)} (h : V ⊆ V') (e : Edge n) (β : Bool) :
    Coins.step V e β ⊆ Coins.step V' e β := by
  have hab : e.1.1 ≠ e.1.2 := e.2
  have hba : e.1.2 ≠ e.1.1 := e.2.symm
  have ha : e.1.1 ∈ V → e.1.1 ∈ V' := fun hy => h hy
  have hb : e.1.2 ∈ V → e.1.2 ∈ V' := fun hy => h hy
  intro x hx
  have hxV : x ∈ V → x ∈ V' := fun hy => h hy
  by_cases hc : IsConflict V e <;> by_cases hc' : IsConflict V' e <;> cases β <;>
    simp only [Coins.step_true, Coins.step_false, Coins.step_of_not_conflict, hc, hc', not_false_eq_true]
      at hx ⊢ <;>
    unfold IsConflict at hc hc' <;>
    (try simp only [Finset.mem_insert, Finset.mem_erase, ne_eq] at hx ⊢) <;>
    rcases eq_or_ne x e.1.1 with rfl | hxa <;>
    (try rcases eq_or_ne x e.1.2 with rfl | hxb) <;>
    simp_all <;> tauto

theorem regionStep_mono (A : Finset (Fin n)) (e : Edge n) (β : Bool) {V V' : Finset (Fin n)} (h : V ⊆ V') :
    regionStep A e β V ⊆ regionStep A e β V' := by
  unfold regionStep
  split_ifs
  · exact step_subset_step h e β
  all_goals first | exact h | exact Finset.erase_subset_erase _ h

/-- Inside a set that contains the region, the new set depends only on the old one there. -/
theorem mem_regionStep_congr {Y : Finset (Fin n)} (hAY : A ⊆ Y) (e : Edge n) (β : Bool)
    {V V' : Finset (Fin n)} (h : V ∩ Y = V' ∩ Y) {x : Fin n} (hx : x ∈ Y) :
    x ∈ regionStep A e β V ↔ x ∈ regionStep A e β V' := by
  have hm : ∀ y ∈ Y, (y ∈ V ↔ y ∈ V') := fun y hy => by
    have := Finset.ext_iff.1 h y
    simpa [Finset.mem_inter, hy] using this
  unfold regionStep
  split_ifs with hAA h1 _ h2
  · have ha := hm _ (hAY hAA.1)
    have hb := hm _ (hAY hAA.2)
    have hc : IsConflict V e ↔ IsConflict V' e := by simp only [IsConflict, ha, hb]
    by_cases hv : IsConflict V e
    · cases β
      · rw [Coins.step_false hv, Coins.step_false (hc.1 hv)]
        simp only [Finset.mem_erase, hm x hx]
      · rw [Coins.step_true hv, Coins.step_true (hc.1 hv)]
        simp only [Finset.mem_insert, hm x hx]
    · rw [Coins.step_of_not_conflict hv, Coins.step_of_not_conflict (mt hc.2 hv)]
      exact hm x hx
  · exact hm x hx
  · simp only [Finset.mem_erase, hm x hx]
  · exact hm x hx
  · simp only [Finset.mem_erase, hm x hx]
  · exact hm x hx

/-- Gates of disjoint regions commute. -/
theorem regionStep_comm (hAB : Disjoint A B) (e e' : Edge n) (β β' : Bool) (V : Finset (Fin n)) :
    regionStep A e β (regionStep B e' β' V) = regionStep B e' β' (regionStep A e β V) := by
  have h1 : regionStep B e' β' V ∩ A = V ∩ A := by
    ext x
    simp only [Finset.mem_inter, and_congr_left_iff]
    exact fun hx => mem_regionStep_of_not_mem e' β' V (Finset.disjoint_left.1 hAB hx)
  have h2 : regionStep A e β V ∩ B = V ∩ B := by
    ext x
    simp only [Finset.mem_inter, and_congr_left_iff]
    exact fun hx => mem_regionStep_of_not_mem e β V (Finset.disjoint_right.1 hAB hx)
  ext x
  by_cases hxA : x ∈ A
  · rw [mem_regionStep_of_not_mem e' β' _ (Finset.disjoint_left.1 hAB hxA)]
    exact mem_regionStep_congr subset_rfl e β h1 hxA
  · rw [mem_regionStep_of_not_mem e β _ hxA]
    by_cases hxB : x ∈ B
    · exact (mem_regionStep_congr subset_rfl e' β' h2 hxB).symm
    · rw [mem_regionStep_of_not_mem e' β' _ hxB, mem_regionStep_of_not_mem e' β' _ hxB,
        mem_regionStep_of_not_mem e β _ hxA]

/-! ## The generator -/

/-- The generator plus the total rate is an average over gates, with nonnegative weights. -/
theorem gen_add_total_apply (f : Fn n) (V : Finset (Fin n)) :
    gen q r A f V + (∑ e, r e) * f V
      = ∑ e, r e * (coefP q * f (regionStep A e true V) + (1 - coefP q) * f (regionStep A e false V)) := by
  rw [gen_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeGen_eq_regionStep]
  ring

/-- A function that no gate of the region changes is killed by the generator. -/
theorem gen_eq_zero_of_invariant {g : Fn n} (h : ∀ e β V, g (regionStep A e β V) = g V) : gen q r A g = 0 := by
  funext V
  rw [gen_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [edgeGen_eq_regionStep, h, h]
  ring

theorem apply_regionStep_of_disjoint (hAB : Disjoint A B) (hg : DepOn B g) (e : Edge n) (β : Bool)
    (V : Finset (Fin n)) : g (regionStep A e β V) = g V := by
  refine hg _ _ ?_
  ext x
  simp only [Finset.mem_inter, and_congr_left_iff]
  exact fun hx => mem_regionStep_of_not_mem e β V (Finset.disjoint_right.1 hAB hx)

theorem gen_depOn {Y : Finset (Fin n)} (hAY : A ⊆ Y) (hf : DepOn Y f) : DepOn Y (gen q r A f) := by
  intro V V' h
  have hstep : ∀ e β, f (regionStep A e β V) = f (regionStep A e β V') := fun e β => by
    refine hf _ _ ?_
    ext x
    simp only [Finset.mem_inter, and_congr_left_iff]
    exact fun hx => mem_regionStep_congr hAY e β h hx
  rw [gen_apply, gen_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeGen_eq_regionStep, edgeGen_eq_regionStep, hstep, hstep, hf V V' h]

/-- Multiplication by `g`, as an operator. -/
def mulOp (g : Fn n) : Fn n →L[ℝ] Fn n := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ g)

theorem mulOp_apply (g f : Fn n) (V : Finset (Fin n)) : mulOp g f V = g V * f V := by
  simp [mulOp]

theorem commute_mulOp_gen (hAB : Disjoint A B) (hg : DepOn B g) : Commute (mulOp g) (gen q r A) := by
  refine ContinuousLinearMap.ext fun f => ?_
  funext V
  simp only [mul_apply_eq_comp, mulOp_apply, gen_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeGen_eq_regionStep, edgeGen_eq_regionStep]
  simp only [mulOp_apply, apply_regionStep_of_disjoint hAB hg]
  ring

/-- Generators of disjoint regions commute. -/
theorem commute_gen_gen (hAB : Disjoint A B) : Commute (gen q r A) (gen q r B) := by
  refine ContinuousLinearMap.ext fun f => ?_
  funext V
  simp only [mul_apply_eq_comp]
  have key : ∀ (X Y : Finset (Fin n)) (h : Fn n) (W : Finset (Fin n)),
      gen q r X (gen q r Y h) W = ∑ e, ∑ e', r e * r e' *
        (coefP q * (coefP q * h (regionStep Y e' true (regionStep X e true W))
            + (1 - coefP q) * h (regionStep Y e' false (regionStep X e true W))
            - h (regionStep X e true W))
          + (1 - coefP q) * (coefP q * h (regionStep Y e' true (regionStep X e false W))
            + (1 - coefP q) * h (regionStep Y e' false (regionStep X e false W))
            - h (regionStep X e false W))
          - (coefP q * h (regionStep Y e' true W) + (1 - coefP q) * h (regionStep Y e' false W) - h W)) := by
    intro X Y h W
    rw [gen_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [edgeGen_eq_regionStep]
    simp only [gen_apply, edgeGen_eq_regionStep, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e' _ => by ring
  rw [key A B, key B A]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  simp only [regionStep_comm hAB]
  ring

theorem gen_empty : gen q r ∅ = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [gen_eq_zero_of_invariant (fun e β V => by simp [regionStep])]
  rfl

/-! ## The exponential series -/

/-- A closed cone that is preserved by `T` is preserved by `exp T`. -/
theorem exp_apply_mem {P : Fn n → Prop} (hcl : IsClosed {g | P g}) (h0 : P 0)
    (hadd : ∀ g h, P g → P h → P (g + h)) (hsmul : ∀ (a : ℝ) g, 0 ≤ a → P g → P (a • g))
    (T : Fn n →L[ℝ] Fn n) (hT : ∀ g, P g → P (T g)) (hf : P f) : P (NormedSpace.exp T f) := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).mapL (ContinuousLinearMap.apply ℝ (Fn n) f)
  simp only [ContinuousLinearMap.apply_apply, smul_apply] at hs
  have hpow : ∀ k : ℕ, P ((T ^ k) f) := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hT _ ih
  refine hcl.mem_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
  exact Finset.sum_induction _ P (fun g h => hadd g h) h0
    fun k _ => hsmul _ _ (by positivity) (hpow k)

/-- The semigroup is a positive multiple of the exponential of the generator plus a constant. -/
theorem semi_eq_exp_shift (c t : ℝ) (f : Fn n) :
    semi q r A t f = Real.exp (-(t * c)) • NormedSpace.exp (t • (gen q r A + c • 1)) f := by
  have h1 : t • gen q r A = t • (gen q r A + c • 1) + algebraMap ℝ (Fn n →L[ℝ] Fn n) (-(t * c)) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, neg_smul, add_neg_cancel_right]
  have h2 : NormedSpace.exp (algebraMap ℝ (Fn n →L[ℝ] Fn n) (-(t * c)))
      = algebraMap ℝ (Fn n →L[ℝ] Fn n) (Real.exp (-(t * c))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.algebraMap_exp_comm _).symm
  unfold semi
  rw [h1, NormedSpace.exp_add_of_commute (Algebra.commutes _ _).symm, h2, ← Algebra.commutes,
    ← Algebra.smul_def]
  rfl

/-- A closed cone preserved by the generator plus the total rate is preserved by the semigroup. -/
theorem semi_mem {P : Fn n → Prop} (hcl : IsClosed {g | P g}) (h0 : P 0)
    (hadd : ∀ g h, P g → P h → P (g + h)) (hsmul : ∀ (a : ℝ) g, 0 ≤ a → P g → P (a • g))
    (ht : 0 ≤ t) (hM : ∀ g, P g → P (gen q r A g + (∑ e, r e) • g)) (hf : P f) : P (semi q r A t f) := by
  rw [semi_eq_exp_shift (∑ e, r e)]
  refine hsmul _ _ (Real.exp_pos _).le ?_
  refine exp_apply_mem hcl h0 hadd hsmul _ (fun g hg => ?_) hf
  exact hsmul t _ ht (hM g hg)

theorem semi_apply_of_gen_eq_zero (h : gen q r A g = 0) (t : ℝ) : semi q r A t g = g := by
  have hd : ∀ s, HasDerivAt (fun s => semi q r A s g) 0 s := fun s => by
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (gen q r A) s).clm_apply (hasDerivAt_const s g)
    simpa [semi, mul_apply_eq_comp, h] using this
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [hc]
  simp [semi]

/-! ## Comparison of regions -/

/-- An edge with no endpoint in `B` has no term in the generator of `B`. -/
theorem edgeGen_eq_zero_of_not_mem (e : Edge n) (h1 : e.1.1 ∉ B) (h2 : e.1.2 ∉ B) (f : Fn n)
    (V : Finset (Fin n)) : edgeGen q B e f V = 0 := by
  simp [edgeGen, h1, h2]

/-- A gate of the larger region `C` with no endpoint in `B` keeps more of `A ∪ B` active than the gate of `A`. -/
theorem regionStep_inter_subset (hAC : A ⊆ C) (e : Edge n) (h1 : e.1.1 ∉ B) (h2 : e.1.2 ∉ B) (β : Bool)
    (V : Finset (Fin n)) : regionStep A e β V ∩ (A ∪ B) ⊆ regionStep C e β V ∩ (A ∪ B) := by
  intro x hx
  rw [Finset.mem_inter] at hx ⊢
  refine ⟨?_, hx.2⟩
  obtain ⟨hx, hxAB⟩ := hx
  by_cases hC : e.1.1 ∈ C ∧ e.1.2 ∈ C
  swap
  · have hA : ¬(e.1.1 ∈ A ∧ e.1.2 ∈ A) := fun h => hC ⟨hAC h.1, hAC h.2⟩
    unfold regionStep at hx ⊢
    rw [ite_eq_right hA] at hx
    rw [ite_eq_right hC]
    by_cases ha : e.1.1 ∈ C
    · have hb : e.1.2 ∉ A := fun hb => hC ⟨ha, hAC hb⟩
      rw [ite_eq_left ha]
      by_cases ha' : e.1.1 ∈ A
      · rwa [ite_eq_left ha'] at hx
      · rw [ite_eq_right ha', ite_eq_right hb] at hx
        cases β
        · refine Finset.mem_erase.2 ⟨fun hxa => ?_, hx⟩
          rcases Finset.mem_union.1 hxAB with h | h
          · exact ha' (hxa ▸ h)
          · exact h1 (hxa ▸ h)
        · exact hx
    · have ha' : e.1.1 ∉ A := fun h => ha (hAC h)
      rw [ite_eq_right ha]
      rw [ite_eq_right ha'] at hx
      by_cases hb : e.1.2 ∈ C
      · rw [ite_eq_left hb]
        by_cases hb' : e.1.2 ∈ A
        · rwa [ite_eq_left hb'] at hx
        · rw [ite_eq_right hb'] at hx
          cases β
          · refine Finset.mem_erase.2 ⟨fun hxb => ?_, hx⟩
            rcases Finset.mem_union.1 hxAB with h | h
            · exact hb' (hxb ▸ h)
            · exact h2 (hxb ▸ h)
          · exact hx
      · have hb' : e.1.2 ∉ A := fun h => hb (hAC h)
        rw [ite_eq_right hb]
        rwa [ite_eq_right hb'] at hx
  have hRC : regionStep C e β V = Coins.step V e β := ite_eq_left hC
  rw [hRC]
  have hne : ∀ y ∈ A ∪ B, y ∉ A → y ≠ e.1.1 ∧ y ≠ e.1.2 := fun y hy hyA => by
    have hyB : y ∈ B := (Finset.mem_union.1 hy).resolve_left hyA
    exact ⟨fun h => h1 (h ▸ hyB), fun h => h2 (h ▸ hyB)⟩
  by_cases hxA : x ∈ A
  swap
  · rw [mem_regionStep_of_not_mem e β V hxA] at hx
    exact (Coins.mem_step_iff β (Or.inr (hne x hxAB hxA))).2 hx
  by_cases hc : IsConflict V e
  swap
  · rw [Coins.step_of_not_conflict hc]
    unfold regionStep at hx
    split_ifs at hx
    · rwa [Coins.step_of_not_conflict hc] at hx
    all_goals first | exact hx | exact Finset.mem_of_mem_erase hx
  cases β
  · have hxa : x ≠ e.1.1 := by
      rintro rfl
      unfold regionStep at hx
      by_cases hAA : e.1.1 ∈ A ∧ e.1.2 ∈ A
      · rw [ite_eq_left hAA, Coins.step_false hc] at hx
        simp at hx
      · rw [ite_eq_right hAA, ite_eq_left hxA] at hx
        simp at hx
    have hxb : x ≠ e.1.2 := by
      rintro rfl
      unfold regionStep at hx
      by_cases hAA : e.1.1 ∈ A ∧ e.1.2 ∈ A
      · rw [ite_eq_left hAA, Coins.step_false hc] at hx
        simp at hx
      · have ha : e.1.1 ∉ A := fun ha => hAA ⟨ha, hxA⟩
        rw [ite_eq_right hAA, ite_eq_right ha, ite_eq_left hxA] at hx
        simp at hx
    rw [Coins.step_false hc]
    exact Finset.mem_erase.2 ⟨hxb, Finset.mem_erase.2 ⟨hxa, (mem_regionStep_of_ne A e false V hxa hxb).1 hx⟩⟩
  · rw [Coins.step_true hc, Finset.mem_insert, Finset.mem_insert]
    by_cases hxa : x = e.1.1
    · exact Or.inl hxa
    by_cases hxb : x = e.1.2
    · exact Or.inr (Or.inl hxb)
    exact Or.inr (Or.inr ((mem_regionStep_of_ne A e true V hxa hxb).1 hx))

/-- The one-sided case of the comparison: the edge does not touch `B`. -/
theorem edgeGen_add_le_of_not_mem (hAC : A ⊆ C) (e : Edge n) (h1 : e.1.1 ∉ B) (h2 : e.1.2 ∉ B)
    (hf : Monotone f) (hdep : DepOn (A ∪ B) f) (V : Finset (Fin n)) :
    edgeGen q A e f V + edgeGen q B e f V ≤ edgeGen q C e f V := by
  have key : ∀ β, f (regionStep A e β V) ≤ f (regionStep C e β V) := fun β => by
    have e1 : ∀ W, f W = f (W ∩ (A ∪ B)) := fun W => hdep _ _ (by rw [Finset.inter_assoc, Finset.inter_self])
    rw [e1 (regionStep A e β V), e1 (regionStep C e β V)]
    exact hf (regionStep_inter_subset hAC e h1 h2 β V)
  rw [edgeGen_eq_zero_of_not_mem e h1 h2, add_zero, edgeGen_eq_regionStep, edgeGen_eq_regionStep]
  exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left (key true) (Coins.coefP_nonneg q))
    (mul_le_mul_of_nonneg_left (key false) (Coins.one_sub_coefP_nonneg q))) _

/-- The cross case of the comparison: a gate between two sites against two killing gates. -/
theorem kill_add_kill_le_gate (e : Edge n) (hf : Monotone f) (V : Finset (Fin n)) :
    (coefP q * f V + (1 - coefP q) * f (V.erase e.1.1) - f V)
        + (coefP q * f V + (1 - coefP q) * f (V.erase e.1.2) - f V)
      ≤ coefP q * f (Coins.step V e true) + (1 - coefP q) * f (Coins.step V e false) - f V := by
  have hp := Coins.coefP_nonneg q
  have hp1 := Coins.one_sub_coefP_nonneg q
  have hab : e.1.1 ≠ e.1.2 := e.2
  have hea : f (V.erase e.1.1) ≤ f V := hf (Finset.erase_subset _ _)
  have heb : f (V.erase e.1.2) ≤ f V := hf (Finset.erase_subset _ _)
  by_cases hc : IsConflict V e
  · have ht : f V ≤ f (Coins.step V e true) := by
      rw [Coins.step_true hc]
      exact hf ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    have h3 := mul_le_mul_of_nonneg_left ht hp
    rw [Coins.step_false hc]
    rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h4 : (V.erase e.1.1).erase e.1.2 = V.erase e.1.1 :=
        Finset.erase_eq_of_notMem fun h => hb (Finset.mem_of_mem_erase h)
      rw [h4, Finset.erase_eq_of_notMem hb]
      linarith only [h3]
    · rw [Finset.erase_eq_of_notMem ha]
      have h5 := mul_le_mul_of_nonneg_left heb hp1
      linarith only [h3, h5]
  · rw [Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc]
    have h4 := mul_le_mul_of_nonneg_left hea hp1
    have h5 := mul_le_mul_of_nonneg_left heb hp1
    linarith only [h4, h5]

/-- Edge by edge, the generator of `C` dominates those of two disjoint regions inside it. -/
theorem edgeGen_add_le (hAB : Disjoint A B) (hC : A ∪ B ⊆ C) (e : Edge n) (hf : Monotone f)
    (hdep : DepOn (A ∪ B) f) (V : Finset (Fin n)) :
    edgeGen q A e f V + edgeGen q B e f V ≤ edgeGen q C e f V := by
  have hAC : A ⊆ C := Finset.union_subset_left hC
  have hBC : B ⊆ C := Finset.union_subset_right hC
  by_cases hB : e.1.1 ∉ B ∧ e.1.2 ∉ B
  · exact edgeGen_add_le_of_not_mem hAC e hB.1 hB.2 hf hdep V
  by_cases hA : e.1.1 ∉ A ∧ e.1.2 ∉ A
  · rw [add_comm]
    rw [Finset.union_comm] at hdep
    exact edgeGen_add_le_of_not_mem hBC e hA.1 hA.2 hf hdep V
  have hab : e.1.1 ≠ e.1.2 := e.2
  have hd : ∀ x, x ∈ A → x ∉ B := fun x hx => Finset.disjoint_left.1 hAB hx
  have hcross : (e.1.1 ∈ A ∧ e.1.2 ∈ B) ∨ (e.1.2 ∈ A ∧ e.1.1 ∈ B) := by
    have h1 := hd e.1.1
    have h2 := hd e.1.2
    tauto
  have key := kill_add_kill_le_gate (q := q) e hf V
  rcases hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have ha' : e.1.1 ∉ B := hd _ ha
    have hb' : e.1.2 ∉ A := fun h => hd _ h hb
    have hCa : e.1.1 ∈ C := hAC ha
    have hCb : e.1.2 ∈ C := hBC hb
    simpa [edgeGen, ha, hb, ha', hb', hCa, hCb, gateOp, killOp] using key
  · have hb' : e.1.2 ∉ B := hd _ hb
    have ha' : e.1.1 ∉ A := fun h => hd _ h ha
    have hCa : e.1.1 ∈ C := hBC ha
    have hCb : e.1.2 ∈ C := hAC hb
    rw [add_comm] at key
    simpa [edgeGen, ha, hb, ha', hb', hCa, hCb, gateOp, killOp] using key

/-! ## Indicators -/

/-- The indicator of a site changes only through gates that touch it. -/
theorem neg_le_edgeGen (A : Finset (Fin n)) (e : Edge n) {F : Fn n} (hF : 0 ≤ F) (V : Finset (Fin n)) :
    -F V ≤ edgeGen q A e F V := by
  rw [edgeGen_eq_regionStep]
  have h1 : 0 ≤ coefP q * F (regionStep A e true V) := mul_nonneg (Coins.coefP_nonneg q) (hF _)
  have h2 : 0 ≤ (1 - coefP q) * F (regionStep A e false V) :=
    mul_nonneg (Coins.one_sub_coefP_nonneg q) (hF _)
  linarith only [h1, h2]

/-- A gate that does not touch the sites on which `F` depends does not change `F`. -/
theorem edgeGen_eq_zero_of_far (A : Finset (Fin n)) (e : Edge n) {Y : Finset (Fin n)} {F : Fn n}
    (hF : DepOn Y F) (h1 : e.1.1 ∉ Y) (h2 : e.1.2 ∉ Y) (V : Finset (Fin n)) : edgeGen q A e F V = 0 := by
  have h : ∀ β, F (regionStep A e β V) = F V := fun β => by
    refine hF _ _ ?_
    ext x
    simp only [Finset.mem_inter, and_congr_left_iff]
    exact fun hx => mem_regionStep_of_ne A e β V (fun h => h1 (h ▸ hx)) (fun h => h2 (h ▸ hx))
  rw [edgeGen_eq_regionStep, h, h]
  ring

/-- The functions that depend only on `Y` form a closed set. -/
theorem isClosed_depOn (Y : Finset (Fin n)) : IsClosed {g : Fn n | DepOn Y g} := by
  simp only [DepOn, Set.ofPred_forall]
  exact isClosed_iInter fun V => isClosed_iInter fun V' => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply V) (continuous_apply V')

/-- The semigroup of `A` preserves dependence on any set that contains `A`. -/
theorem semi_depOn_superset {Y : Finset (Fin n)}
    (hAY : A ⊆ Y) (h : DepOn Y f) (t : ℝ) : DepOn Y (semi q r A t f) := by
  have hsmul : ∀ (a : ℝ) (g : Fn n), DepOn Y g → DepOn Y (a • g) := fun a g hg V V' hV => by
    simp only [Pi.smul_apply, hg V V' hV]
  refine exp_apply_mem (P := DepOn Y) (isClosed_depOn Y) (fun _ _ _ => rfl)
    (fun g k hg hk V V' hV => by simp only [Pi.add_apply, hg V V' hV, hk V V' hV])
    (fun a g _ hg => hsmul a g hg) _ (fun g hg => ?_) h
  exact hsmul t _ (gen_depOn hAY hg)

/-! ## The statements -/

theorem semi_zero : semi q r A 0 = 1 := by
  simp [semi]

theorem semi_add (s t : ℝ) : semi q r A (s + t) = semi q r A s * semi q r A t := by
  unfold semi
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (gen q r A)).smul_left s).smul_right t)

theorem semi_add_apply (s t : ℝ) (f : Fn n) : semi q r A (s + t) f = semi q r A s (semi q r A t f) := by
  rw [semi_add]
  rfl

/-- Rescaling the rates rescales time. -/
theorem semi_smul_rate (c t : ℝ) : semi q (fun e => c * r e) A t = semi q r A (c * t) := by
  have h : gen q (fun e => c * r e) A = c • gen q r A := by
    refine ContinuousLinearMap.ext fun f => ?_
    funext V
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul, gen_apply, Finset.mul_sum, mul_assoc]
  unfold semi
  rw [h, smul_smul, mul_comm t c]

theorem hasDerivAt_semi (t : ℝ) (f : Fn n) (V : Finset (Fin n)) :
    HasDerivAt (fun t => semi q r A t f V) (semi q r A t (gen q r A f) V) t := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (gen q r A) t).clm_apply (hasDerivAt_const t f)
  rw [map_zero, add_zero] at h
  exact hasDerivAt_pi.1 h V

/-- The generator commutes with its semigroup. -/
theorem gen_semi (t : ℝ) (f : Fn n) : gen q r A (semi q r A t f) = semi q r A t (gen q r A f) := by
  have h : Commute (gen q r A) (semi q r A t) := ((Commute.refl (gen q r A)).smul_right t).exp_right
  exact congrArg (fun T : Fn n →L[ℝ] Fn n => T f) h.eq

/-- Positivity. -/
theorem semi_le_semi (hr : ∀ e, 0 ≤ r e) (ht : 0 ≤ t) (h : f ≤ g) : semi q r A t f ≤ semi q r A t g := by
  have h0 : 0 ≤ semi q r A t (g - f) := by
    refine semi_mem (P := fun h : Fn n => 0 ≤ h) (isClosed_le continuous_const continuous_id) le_rfl
      (fun _ _ => add_nonneg) (fun _ _ ha hg => smul_nonneg ha hg) ht (fun k hk V => ?_) (sub_nonneg.2 h)
    rw [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gen_add_total_apply]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hr e)
      (add_nonneg (mul_nonneg (Coins.coefP_nonneg q) (hk _))
        (mul_nonneg (Coins.one_sub_coefP_nonneg q) (hk _)))
  rw [map_sub] at h0
  exact sub_nonneg.1 h0

theorem semi_const (t c : ℝ) : semi q r A t (fun _ => c) = fun _ => c := by
  exact semi_apply_of_gen_eq_zero (gen_eq_zero_of_invariant fun _ _ _ => rfl) t

theorem semi_nonneg (hr : ∀ e, 0 ≤ r e) (ht : 0 ≤ t) (h : 0 ≤ f) : 0 ≤ semi q r A t f := by
  have h0 := semi_le_semi (q := q) (A := A) hr ht h
  rwa [map_zero] at h0

theorem semi_monotone (hr : ∀ e, 0 ≤ r e) (ht : 0 ≤ t) (h : Monotone f) : Monotone (semi q r A t f) := by
  have hcl : IsClosed {g : Fn n | Monotone g} := by
    simp only [Monotone, Set.ofPred_forall]
    exact isClosed_iInter fun V => isClosed_iInter fun V' => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply V) (continuous_apply V')
  refine semi_mem (P := fun h : Fn n => Monotone h) hcl monotone_const (fun _ _ => Monotone.add)
    (fun a g ha hg V V' hV => smul_le_smul_of_nonneg_left (hg hV) ha) ht (fun k hk V V' hV => ?_) h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gen_add_total_apply]
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hk (regionStep_mono A e true hV)) (Coins.coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (hk (regionStep_mono A e false hV)) (Coins.one_sub_coefP_nonneg q)))
    (hr e)

theorem semi_depOn (h : DepOn A f) (t : ℝ) : DepOn A (semi q r A t f) := by
  exact semi_depOn_superset subset_rfl h t

/-- Factors that do not depend on the region can be pulled out. -/
theorem semi_mul_left (hAB : Disjoint A B) (hg : DepOn B g) (t : ℝ) (f : Fn n) :
    semi q r A t (fun V => g V * f V) = fun V => g V * semi q r A t f V := by
  have hc : Commute (mulOp g) (semi q r A t) := ((commute_mulOp_gen hAB hg).smul_right t).exp_right
  have h := congrArg (fun T : Fn n →L[ℝ] Fn n => T f) hc.eq
  simp only [mul_apply_eq_comp] at h
  have h1 : mulOp g f = fun V => g V * f V := funext fun V => mulOp_apply g f V
  rw [h1] at h
  rw [← h]
  exact funext fun V => mulOp_apply g _ V

/-- Functions that do not depend on the region are not changed. -/
theorem semi_of_depOn (hAB : Disjoint A B) (hg : DepOn B g) (t : ℝ) : semi q r A t g = g := by
  exact semi_apply_of_gen_eq_zero
    (gen_eq_zero_of_invariant fun e β V => apply_regionStep_of_disjoint hAB hg e β V) t

/-- Subsolutions stay below the semigroup. -/
theorem le_semi_of_subsolution (hr : ∀ e, 0 ≤ r e) {u u' : ℝ → Fn n} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Set.Icc 0 t, ∀ V, HasDerivAt (fun s => u s V) (u' s V) s)
    (hsub : ∀ s ∈ Set.Icc 0 t, u' s ≤ gen q r A (u s)) : u t ≤ semi q r A t (u 0) := by
  have hu_vec : ∀ s ∈ Set.Icc 0 t, HasDerivAt u (u' s) s := fun s hs => hasDerivAt_pi.2 (hu s hs)
  set w : ℝ → Fn n := fun s => semi q r A (t - s) (u s) with hw
  have hd : ∀ s ∈ Set.Icc 0 t, ∀ V,
      HasDerivAt (fun s => w s V) (semi q r A (t - s) (u' s - gen q r A (u s)) V) s := by
    intro s hs V
    have h1 : HasDerivAt (fun s => semi q r A (t - s)) ((-1 : ℝ) • (semi q r A (t - s) * gen q r A)) s :=
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (gen q r A) (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    refine (hasDerivAt_pi.1 (h1.clm_apply (hu_vec s hs)) V).congr_deriv ?_
    simp only [smul_apply, neg_smul, one_smul, mul_apply_eq_comp, map_sub]
    rw [neg_add_eq_sub]
  have hw_le : w t ≤ w 0 := fun V => by
    have hanti : AntitoneOn (fun s => w s V) (Set.Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (f' := fun s => semi q r A (t - s) (u' s - gen q r A (u s)) V)
        (fun s hs => (hd s hs V).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs) V).hasDerivWithinAt) (fun s hs => ?_)
      have hs' := interior_subset hs
      have h := semi_le_semi (q := q) (A := A) (f := u' s - gen q r A (u s)) (g := 0) hr
        (sub_nonneg.2 hs'.2) (sub_nonpos.2 (hsub s hs'))
      rw [map_zero] at h
      exact h V
    exact hanti (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht) ht
  simpa [hw, semi_zero] using hw_le

/-- **Independent lower bound**: disjoint regions `A`, `B` inside `C`, on monotone functions of `V ∩ (A ∪ B)`. -/
theorem semi_semi_le (hr : ∀ e, 0 ≤ r e) (ht : 0 ≤ t) (hAB : Disjoint A B) (hC : A ∪ B ⊆ C) (hf : Monotone f)
    (hdep : DepOn (A ∪ B) f) : semi q r A t (semi q r B t f) ≤ semi q r C t f := by
  set u : ℝ → Fn n := fun s => semi q r A s (semi q r B s f) with hu
  have h0 : u 0 = f := by simp [hu, semi_zero]
  change u t ≤ semi q r C t f
  rw [← h0]
  refine le_semi_of_subsolution (u' := fun s => gen q r A (u s) + gen q r B (u s)) hr ht
    (fun s _ V => ?_) (fun s hs V => ?_)
  · have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (gen q r A) s).clm_apply
      ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (gen q r B) s).clm_apply (hasDerivAt_const s f))
    rw [map_zero, add_zero] at h
    have hcomm : Commute (gen q r B) (semi q r A s) := ((commute_gen_gen hAB.symm).smul_right s).exp_right
    have hc := congrArg (fun T : Fn n →L[ℝ] Fn n => T (semi q r B s f)) hcomm.eq
    simp only [mul_apply_eq_comp] at hc
    have hg : semi q r A s (gen q r A (semi q r B s f)) = gen q r A (u s) := (gen_semi s _).symm
    refine (hasDerivAt_pi.1 h V).congr_deriv ?_
    change (semi q r A s (gen q r A (semi q r B s f))
      + semi q r A s (semi q r B s (gen q r B f))) V = _
    rw [← gen_semi (A := B) s f, hg, ← hc]
  · have hmono : Monotone (u s) := semi_monotone hr hs.1 (semi_monotone hr hs.1 hf)
    have hd : DepOn (A ∪ B) (u s) := semi_depOn_superset Finset.subset_union_left
      (semi_depOn_superset Finset.subset_union_right hdep s) s
    rw [Pi.add_apply, gen_apply, gen_apply, gen_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (edgeGen_add_le hAB hC e hmono hd V) (hr e)

/-- Restricting the process to a smaller region lowers it on monotone functions of that region. -/
theorem semi_le_of_subset (hr : ∀ e, 0 ≤ r e) (ht : 0 ≤ t) (hAC : A ⊆ C) (hf : Monotone f) (hdep : DepOn A f) :
    semi q r A t f ≤ semi q r C t f := by
  have h := semi_semi_le (q := q) (B := ∅) (C := C) hr ht (Finset.disjoint_empty_right A)
    (by rwa [Finset.union_empty]) hf (by rwa [Finset.union_empty])
  have h1 : semi q r ∅ t f = f := semi_apply_of_gen_eq_zero (by rw [gen_empty]; rfl) t
  rwa [h1] at h

/-- Products of antitone functions of disjoint regions. -/
theorem semi_prod_le {ι : Type*} (hr : ∀ e, 0 ≤ r e) (ht : 0 ≤ t) (I : Finset ι) (Rg : ι → Finset (Fin n))
    (G : ι → Fn n) (hdisj : (I : Set ι).PairwiseDisjoint Rg) (hC : ∀ i ∈ I, Rg i ⊆ C) (hG0 : ∀ i ∈ I, 0 ≤ G i)
    (hG : ∀ i ∈ I, Antitone (G i)) (hdep : ∀ i ∈ I, DepOn (Rg i) (G i)) :
    semi q r C t (fun V => ∏ i ∈ I, G i V) ≤ fun V => ∏ i ∈ I, semi q r (Rg i) t (G i) V := by
  induction I using Finset.cons_induction generalizing C with
  | empty =>
    simp only [Finset.prod_empty]
    rw [semi_const]
  | cons i I hi ih =>
    simp only [Finset.prod_cons]
    have hmI : ∀ j ∈ I, j ∈ Finset.cons i I hi := fun j hj => Finset.mem_cons_of_mem hj
    have hmi : i ∈ Finset.cons i I hi := Finset.mem_cons_self i I
    set U := I.biUnion Rg with hU
    have hRU : ∀ j ∈ I, Rg j ⊆ U := fun j hj => Finset.subset_biUnion_of_mem Rg hj
    have hdj : Disjoint (Rg i) U := by
      rw [hU, Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj hmi (hmI j hj) fun h => hi (h ▸ hj)
    set P : Fn n := fun V => ∏ j ∈ I, G j V with hP
    set H : Fn n := fun V => ∏ j ∈ I, semi q r (Rg j) t (G j) V with hH
    have hPH : semi q r U t P ≤ H :=
      ih (hdisj.subset fun j hj => hmI j hj) hRU (fun j hj => hG0 j (hmI j hj))
        (fun j hj => hG j (hmI j hj)) (fun j hj => hdep j (hmI j hj))
    change semi q r C t (fun V => G i V * P V) ≤ fun V => semi q r (Rg i) t (G i) V * H V
    have hP0 : 0 ≤ P := fun V => Finset.prod_nonneg fun j hj => hG0 j (hmI j hj) V
    have hPanti : Antitone P := fun V V' h =>
      Finset.prod_le_prod₀ (fun j hj => hG0 j (hmI j hj) V') fun j hj => hG j (hmI j hj) h
    have hmono : Monotone (-fun V => G i V * P V) := fun V V' h =>
      neg_le_neg (mul_le_mul (hG i hmi h) (hPanti h) (hP0 V') (hG0 i hmi V))
    have hdepAll : DepOn (Rg i ∪ U) (-fun V => G i V * P V) := by
      intro V V' h
      have hsub : ∀ X, X ⊆ Rg i ∪ U → V ∩ X = V' ∩ X := fun X hX => by
        have := congrArg (· ∩ X) h
        simpa only [Finset.inter_assoc, Finset.inter_eq_right.2 hX] using this
      have h1 : G i V = G i V' := hdep i hmi _ _ (hsub _ Finset.subset_union_left)
      have h2 : P V = P V' := Finset.prod_congr rfl fun j hj =>
        hdep j (hmI j hj) _ _ (hsub _ ((hRU j hj).trans Finset.subset_union_right))
      simp only [Pi.neg_apply, h1, h2]
    have hC' : Rg i ∪ U ⊆ C :=
      Finset.union_subset (hC i hmi) (Finset.biUnion_subset.2 fun j hj => hC j (hmI j hj))
    have h1 := semi_semi_le (q := q) hr ht hdj hC' hmono hdepAll
    simp only [map_neg, neg_le_neg_iff] at h1
    refine h1.trans ?_
    have h2 : semi q r U t (fun V => G i V * P V) = fun V => G i V * semi q r U t P V :=
      semi_mul_left hdj.symm (hdep i hmi) t P
    rw [h2]
    have h3 : (fun V => G i V * semi q r U t P V) ≤ fun V => H V * G i V := fun V => by
      change G i V * semi q r U t P V ≤ H V * G i V
      rw [mul_comm (H V)]
      exact mul_le_mul_of_nonneg_left (hPH V) (hG0 i hmi V)
    refine (semi_le_semi hr ht h3).trans (le_of_eq ?_)
    have hHdep : DepOn U H := fun V V' h => Finset.prod_congr rfl fun j hj => by
      refine semi_depOn (hdep j (hmI j hj)) t _ _ ?_
      have := congrArg (· ∩ Rg j) h
      simpa only [Finset.inter_assoc, Finset.inter_eq_right.2 (hRU j hj)] using this
    rw [semi_mul_left hdj hHdep]
    exact funext fun V => mul_comm _ _

theorem ind_monotone (u : Fin n) : Monotone (ind u) := by
  intro V V' h
  unfold ind
  by_cases hu : u ∈ V
  · rw [ite_eq_left hu, ite_eq_left (h hu)]
  · rw [ite_eq_right hu]
    split_ifs <;> norm_num

theorem ind_depOn {u : Fin n} (hu : u ∈ A) : DepOn A (ind u) := by
  intro V V' h
  have : u ∈ V ↔ u ∈ V' := by
    have := Finset.ext_iff.1 h u
    simpa [Finset.mem_inter, hu] using this
  simp only [ind, this]

/-- An active site stays active as long as no gate acts on it. -/
theorem exp_mul_ind_le_semi (hr : ∀ e, 0 ≤ r e) (ht : 0 ≤ t) {u : Fin n} (hu : u ∈ A) (V : Finset (Fin n)) :
    Real.exp (-(siteRate r u * t)) * ind u V ≤ semi q r A t (ind u) V := by
  have _ := hu
  set ρ := siteRate r u with hρ
  have hind : (0 : Fn n) ≤ ind u := fun V => by
    unfold ind
    split_ifs <;> norm_num
  have hdep : DepOn {u} (ind u) := ind_depOn (Finset.mem_singleton_self u)
  have hL : ∀ V, -ρ * ind u V ≤ gen q r A (ind u) V := fun V => by
    rw [gen_apply, hρ, siteRate, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with h
    · rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_edgeGen A e hind V) (hr e)
    · rw [not_or] at h
      rw [edgeGen_eq_zero_of_far A e hdep (by simpa using h.1) (by simpa using h.2)]
      simp
  have h := le_semi_of_subsolution (q := q) (A := A) hr (u := fun s => Real.exp (-(ρ * s)) • ind u)
    (u' := fun s => (Real.exp (-(ρ * s)) * -ρ) • ind u) ht (fun s _ V => ?_) (fun s _ V => ?_)
  · simpa using h V
  · have h1 : HasDerivAt (fun s => -(ρ * s)) (-ρ) s := by
      simpa using ((hasDerivAt_id s).const_mul ρ).fun_neg
    simpa only [Pi.smul_apply, smul_eq_mul] using h1.exp.mul_const (ind u V)
  · rw [map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL V) (Real.exp_pos _).le

/-- One step along an edge `e` between `v` and `w`, in either orientation. -/
theorem hop_le_semi (hr : ∀ e, 0 ≤ r e) (ht : 0 ≤ t) {v w : Fin n} (hv : v ∈ A) (hw : w ∈ A) (e : Edge n)
    (he : (e.1.1 = v ∧ e.1.2 = w) ∨ (e.1.1 = w ∧ e.1.2 = v)) :
    coefP q * r e * t * Real.exp (-((siteRate r v + siteRate r w) * t)) ≤ semi q r A t (ind w) {v} := by
  have hvw : v ≠ w := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 ▸ h2 ▸ e.2
    · exact h1 ▸ h2 ▸ e.2.symm
  set c := siteRate r v + siteRate r w with hc
  set a : Fn n := fun V => if v ∈ V ∧ w ∈ V then 1 else 0 with ha
  set b : Fn n := fun V => if v ∈ V ∧ w ∉ V then coefP q * r e else 0 with hb
  have ha0 : (0 : Fn n) ≤ a := fun V => by
    rw [ha]
    dsimp only
    split_ifs <;> norm_num
  have hb0 : (0 : Fn n) ≤ b := fun V => by
    rw [hb]
    dsimp only
    split_ifs
    exacts [mul_nonneg (Coins.coefP_nonneg q) (hr e), le_rfl]
  have hmem : ∀ V V' : Finset (Fin n), V ∩ {v, w} = V' ∩ {v, w} → (v ∈ V ↔ v ∈ V') ∧ (w ∈ V ↔ w ∈ V') := by
    intro V V' h
    have h1 := Finset.ext_iff.1 h v
    have h2 := Finset.ext_iff.1 h w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_true] at h1 h2
    exact ⟨h1, h2⟩
  have hadep : DepOn {v, w} a := fun V V' h => by simp only [ha, (hmem V V' h).1, (hmem V V' h).2]
  have hbdep : DepOn {v, w} b := fun V V' h => by simp only [hb, (hmem V V' h).1, (hmem V V' h).2]
  set touch : Edge n → ℝ := fun e' =>
    if e'.1.1 ∈ ({v, w} : Finset (Fin n)) ∨ e'.1.2 ∈ ({v, w} : Finset (Fin n)) then r e' else 0 with htouch
  have htc : ∑ e', touch e' ≤ c := by
    rw [hc, siteRate, siteRate, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e' _ => ?_
    have h0 := hr e'
    simp only [htouch, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : e'.1.1 = v ∨ e'.1.2 = v
    · rw [ite_eq_left h1]
      split_ifs <;> linarith only [h0]
    · rw [ite_eq_right h1, zero_add]
      rw [not_or] at h1
      simp only [h1.1, h1.2, false_or]
      exact le_rfl
  have hterm : ∀ (F : Fn n), 0 ≤ F → DepOn {v, w} F → ∀ e' V,
      -(touch e' * F V) ≤ r e' * edgeGen q A e' F V := by
    intro F hF hFd e' V
    simp only [htouch]
    split_ifs with h
    · rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_edgeGen A e' hF V) (hr e')
    · rw [not_or] at h
      rw [edgeGen_eq_zero_of_far A e' hFd h.1 h.2]
      simp
  have hLb : ∀ V, -(c * b V) ≤ gen q r A b V := fun V => by
    rw [gen_apply]
    refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right htc (hb0 V))) ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun e' _ => hterm b hb0 hbdep e' V
  have hgate : ∀ V, b V ≤ r e * edgeGen q A e a V + touch e * a V := fun V => by
    have htouche : touch e = r e := by
      simp only [htouch]
      refine ite_eq_left (Or.inl ?_)
      rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    rw [htouche, ← mul_add]
    simp only [hb]
    split_ifs with h
    swap
    · refine mul_nonneg (hr e) ?_
      linarith only [neg_le_edgeGen (q := q) A e ha0 V]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hr e)
    have hin : e.1.1 ∈ A ∧ e.1.2 ∈ A := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hv, h2 ▸ hw⟩
      · exact ⟨h1 ▸ hw, h2 ▸ hv⟩
    have hcf : IsConflict V e := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ h.1, h2 ▸ h.2⟩
      · exact Or.inr ⟨h1 ▸ h.2, h2 ▸ h.1⟩
    have h1a : a (regionStep A e true V) = 1 := by
      rw [regionStep, ite_eq_left hin, Coins.step_true hcf]
      refine ite_eq_left ?_
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have h0a : a V = 0 := ite_eq_right fun h' => h.2 h'.2
    have h2a : 0 ≤ (1 - coefP q) * a (regionStep A e false V) :=
      mul_nonneg (Coins.one_sub_coefP_nonneg q) (ha0 _)
    rw [edgeGen_eq_regionStep, h1a, h0a]
    linarith only [h2a]
  have hLa : ∀ V, b V - c * a V ≤ gen q r A a V := fun V => by
    rw [gen_apply]
    have h1 : b V ≤ ∑ e', (r e' * edgeGen q A e' a V + touch e' * a V) := by
      refine (hgate V).trans (Finset.single_le_sum
        (f := fun e' => r e' * edgeGen q A e' a V + touch e' * a V) (fun e' _ => ?_) (Finset.mem_univ e))
      linarith only [hterm a ha0 hadep e' V]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right htc (ha0 V)
    linarith only [h1, h2]
  have h := le_semi_of_subsolution (q := q) (A := A) hr (u := fun s => Real.exp (-(c * s)) • (a + s • b))
    (u' := fun s => Real.exp (-(c * s)) • (b - c • (a + s • b))) ht (fun s _ V => ?_) (fun s hs V => ?_)
  · have h0 : Real.exp (-(c * 0)) • (a + (0 : ℝ) • b) = a := by simp
    rw [h0] at h
    have h1 : a ≤ ind w := fun V => by
      simp only [ha, ind]
      by_cases hwV : w ∈ V
      · rw [ite_eq_left hwV]
        split_ifs <;> norm_num
      · rw [ite_eq_right hwV, ite_eq_right fun h' => hwV h'.2]
    have h2 := (h.trans (semi_le_semi hr ht h1)) {v}
    have h3 : (Real.exp (-(c * t)) • (a + t • b)) {v} = coefP q * r e * t * Real.exp (-(c * t)) := by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ha, hb, Finset.mem_singleton, hvw.symm,
        and_false, ite_false, not_false_eq_true, and_true, ite_true]
      ring
    rwa [h3] at h2
  · have h1 : HasDerivAt (fun s => Real.exp (-(c * s))) (Real.exp (-(c * s)) * -c) s := by
      have h0 : HasDerivAt (fun s => -(c * s)) (-c) s := by
        simpa using ((hasDerivAt_id s).const_mul c).fun_neg
      exact h0.exp
    have h2 : HasDerivAt (fun s => a V + s * b V) (b V) s := by
      simpa using ((hasDerivAt_id s).mul_const (b V)).const_add (a V)
    refine (h1.mul h2).congr_deriv ?_
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  · rw [map_smul, map_add, map_smul]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h1 := hLa V
    have h2 := mul_le_mul_of_nonneg_left (hLb V) hs.1
    linarith only [h1, h2]

end StrongDesign.Local

end
