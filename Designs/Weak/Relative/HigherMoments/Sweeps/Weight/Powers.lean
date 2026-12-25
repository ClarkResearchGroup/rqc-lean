import Designs.Weak.Relative.HigherMoments.Sweeps.Weight.Definition

/-!
# Powers of the exponential weight

The weight `wBlk β T L` is `∑ β^r Π_r`, where `Π_r` is the projection onto the runs with `r` failures. This file proves the
two consequences of this fact that the smoothing argument uses, without the projections `Π_r` themselves.

## Main results

* `wBlk_mul`: `wBlk β T L * wBlk β' T' L = wBlk (β β') (T T') L`.
* `wBlk_pow`: `(wBlk β (wBlk β 1 L₂) L₁) ^ (m + 1) = wBlk (β ^ (m + 1)) (wBlk (β ^ (m + 1)) 1 L₂) L₁`.
* `le_wBlk`: `T ≤ wBlk β T L` for `1 ≤ β` and `0 ≤ T`.
-/

noncomputable section

namespace StrongKDesign

namespace IntervalProj

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {V : Type*} {E : Finset V → 𝒜} [DecidableEq V]

theorem blkChain_true {good : Finset V → Prop} {UT : Finset V} : ∀ {L : List (Finset V)}, BlkChain good UT L →
    BlkChain (fun _ => True) UT L
  | [], _ => trivial
  | _ :: _, h => ⟨trivial, h.2.1, blkChain_true h.2.2⟩

theorem ut_subset_un (UT : Finset V) : ∀ L : List (Finset V), UT ⊆ un UT L
  | [] => subset_rfl
  | A :: L => (ut_subset_un UT L).trans (un_subset_cons UT A L)

/-- The projection of a run absorbs the weighted sum over its continuations. -/
theorem mul_wRun (hE : TwirlFam E) {β : ℝ} {T : 𝒜} : ∀ (L : List (Finset V)) (h : 𝒜) (P : Finset V), IsTw E P h →
    h * wRun E β T L h P = wRun E β T L h P
  | [], h, P, hh => by
    show h * (h * T) = h * T
    rw [← mul_assoc, (hh.proj hE).isIdempotentElem.eq]
  | A :: L, h, P, hh => by
    have h1 : h * E (P ∪ A) = E (P ∪ A) := hh.below hE Finset.subset_union_left
    have h2 := mul_wRun hE (β := β) (T := T) L (E (P ∪ A)) (P ∪ A) (Or.inr rfl)
    rw [wRun_cons, mul_add]
    congr 1
    · rw [← h2, ← mul_assoc, h1]
    · rw [mul_smul_comm, ← mul_assoc, mul_sub, (hh.proj hE).isIdempotentElem.eq, h1]

theorem wRun_mul_right (hE : TwirlFam E) {β : ℝ} {T : 𝒜} {UT : Finset V} (hT : Loc E UT T) :
    ∀ (L : List (Finset V)) (Q : Finset V), BlkChain (fun _ => True) UT L → Disjoint Q (un UT L) →
      wRun E β T L (E Q) Q * E Q = wRun E β T L (E Q) Q
  | [], Q, _, hd => by
    show E Q * T * E Q = E Q * T
    rw [mul_assoc, (hT Q hd.symm).eq, ← mul_assoc, (hE.proj Q).isIdempotentElem.eq]
  | A :: L, Q, hL, hd => by
    have hdL : Disjoint Q (un UT L) := Finset.disjoint_of_subset_right (un_subset_cons UT A L) hd
    have ih := wRun_mul_right hE (β := β) hT L (Q ∪ A) hL.2.2 (Finset.disjoint_union_left.2 ⟨hdL, hL.2.1⟩)
    have h1 : E (Q ∪ A) * E Q = E (Q ∪ A) := hE.absorb' Finset.subset_union_left
    have h2 : wBlk E β T L * E Q = E Q * wBlk E β T L := (wBlk_loc hE hT L Q hdL.symm).eq
    rw [wRun_cons, add_mul]
    congr 1
    · rw [← ih, mul_assoc, h1]
    · rw [smul_mul_assoc, mul_assoc, h2, ← mul_assoc, sub_mul, (hE.proj Q).isIdempotentElem.eq, h1]

theorem wRun_mul (hE : TwirlFam E) {β β' : ℝ} {T T' : 𝒜} {UT : Finset V} (hT : Loc E UT T) (hT' : Loc E UT T') :
    ∀ (m : ℕ) (L : List (Finset V)), L.length ≤ m → BlkChain (fun _ => True) UT L →
      (∀ (h : 𝒜) (P : Finset V), IsTw E P h → Disjoint P (un UT L) →
        wRun E β T L h P * wRun E β' T' L h P = wRun E (β * β') (T * T') L h P) ∧
      wBlk E β T L * wBlk E β' T' L = wBlk E (β * β') (T * T') L := by
  intro m
  induction m with
  | zero =>
    intro L hL _
    obtain rfl : L = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hL)
    refine ⟨fun h P hh hd => ?_, rfl⟩
    show h * T * (h * T') = h * (T * T')
    have hc : Commute h T := hh.commute hT hd.symm
    rw [mul_assoc, ← mul_assoc T h, ← hc.eq, ← mul_assoc, ← mul_assoc, (hh.proj hE).isIdempotentElem.eq, mul_assoc]
  | succ m ih =>
    intro L hL hch
    match L, hL, hch with
    | [], _, _ => exact ih [] (Nat.zero_le _) trivial
    | A :: L, hL, hch =>
      have hL' : L.length ≤ m := Nat.le_of_succ_le_succ hL
      obtain ⟨ih1, ih2⟩ := ih L hL' hch.2.2
      refine ⟨fun h P hh hd => ?_, ih1 1 A (Or.inl rfl) hch.2.1⟩
      have hdA : Disjoint (P ∪ A) (un UT L) := Finset.disjoint_union_left.2
        ⟨Finset.disjoint_of_subset_right (un_subset_cons UT A L) hd, hch.2.1⟩
      have hr := ih1 (E (P ∪ A)) (P ∪ A) (Or.inr rfl) hdA
      have h1 : h * E (P ∪ A) = E (P ∪ A) := hh.below hE Finset.subset_union_left
      have h1' : E (P ∪ A) * h = E (P ∪ A) := proj_mul_comm_of (hh.proj hE) (hE.proj _) h1
      have pp := (hE.proj (P ∪ A)).isIdempotentElem.eq
      have ph := (hh.proj hE).isIdempotentElem.eq
      have aR := mul_wRun hE (β := β) (T := T) L (E (P ∪ A)) (P ∪ A) (Or.inr rfl)
      have aR' := mul_wRun hE (β := β') (T := T') L (E (P ∪ A)) (P ∪ A) (Or.inr rfl)
      have lw : Loc E (un UT L) (wBlk E β T L) := wBlk_loc hE hT L
      have lw' : Loc E (un UT L) (wBlk E β' T' L) := wBlk_loc hE hT' L
      have cp : Commute (E (P ∪ A)) (wBlk E β T L) := (lw _ hdA.symm).symm
      have ch : Commute h (wBlk E β T L) := hh.commute lw (Finset.disjoint_of_subset_left Finset.subset_union_left
        hdA).symm
      have lR : Loc E (P ∪ A ∪ un UT L) (wRun E β T L (E (P ∪ A)) (P ∪ A)) := wRun_loc hE hT L _ _ (hE.loc _)
      rw [wRun_cons, wRun_cons, wRun_cons]
      set p := E (P ∪ A) with hp
      set R := wRun E β T L p (P ∪ A) with hR
      set R' := wRun E β' T' L p (P ∪ A) with hR'
      set w := wBlk E β T L with hw
      set w' := wBlk E β' T' L with hw'
      have d1 : (h - p) * p = 0 := by rw [sub_mul, h1, pp, sub_self]
      have d2 : (h - p) * (h - p) = h - p := by rw [mul_sub, d1, sub_zero, sub_mul, ph, h1']
      have cd : (h - p) * w = w * (h - p) := (ch.sub_left cp).eq
      -- `R` ends with the projection `p` too
      have aR2 : R * p = R := wRun_mul_right hE hT L (P ∪ A) hch.2.2 hdA
      have c1 : R * ((h - p) * w') = 0 := by
        rw [← aR2, mul_assoc R p, ← mul_assoc p, mul_sub, h1', pp, sub_self, zero_mul, mul_zero]
      have c2 : (h - p) * w * R' = 0 := by
        rw [cd, ← aR', mul_assoc w, ← mul_assoc (h - p) p, d1, zero_mul, mul_zero]
      have c3 : (h - p) * w * ((h - p) * w') = (h - p) * (w * w') := by
        rw [← mul_assoc, mul_assoc (h - p) w, ← cd, ← mul_assoc, d2, mul_assoc]
      rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm, c1, c2, c3, ih2, hr]
      simp

theorem wBlk_mul (hE : TwirlFam E) {β β' : ℝ} {T T' : 𝒜} {UT : Finset V} (hT : Loc E UT T) (hT' : Loc E UT T')
    {L : List (Finset V)} (hL : BlkChain (fun _ => True) UT L) :
    wBlk E β T L * wBlk E β' T' L = wBlk E (β * β') (T * T') L :=
  (wRun_mul hE hT hT' _ L le_rfl hL).2

/-- **Powers of the weight for two chains.** -/
theorem wBlk_pow (hE : TwirlFam E) (β : ℝ) {L₁ L₂ : List (Finset V)} (h₂ : BlkChain (fun _ => True) ∅ L₂)
    (h₁ : BlkChain (fun _ => True) (un ∅ L₂) L₁) (m : ℕ) :
    wBlk E β (wBlk E β 1 L₂) L₁ ^ (m + 1) = wBlk E (β ^ (m + 1)) (wBlk E (β ^ (m + 1)) 1 L₂) L₁ := by
  induction m with
  | zero => simp only [zero_add, pow_one]
  | succ m ih =>
    rw [pow_succ, ih, wBlk_mul hE (wBlk_loc hE Loc.one L₂) (wBlk_loc hE Loc.one L₂) h₁,
      wBlk_mul hE Loc.one Loc.one h₂, mul_one, ← pow_succ]

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-- **The weight is at least the value without failures.** -/
theorem le_wRun (hE : TwirlFam E) {β : ℝ} (hβ : 1 ≤ β) {T : 𝒜} {UT : Finset V} (hT : Loc E UT T) (hT0 : 0 ≤ T) :
    ∀ (m : ℕ) (L : List (Finset V)), L.length ≤ m → BlkChain (fun _ => True) UT L →
      (∀ (h : 𝒜) (P : Finset V), IsTw E P h → Disjoint P (un UT L) → h * T ≤ wRun E β T L h P) ∧
      T ≤ wBlk E β T L := by
  intro m
  induction m with
  | zero =>
    intro L hL _
    obtain rfl : L = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hL)
    exact ⟨fun h P _ _ => le_rfl, le_rfl⟩
  | succ m ih =>
    intro L hL hch
    match L, hL, hch with
    | [], _, _ => exact ih [] (Nat.zero_le _) trivial
    | A :: L, hL, hch =>
      have hL' : L.length ≤ m := Nat.le_of_succ_le_succ hL
      obtain ⟨ih1, ih2⟩ := ih L hL' hch.2.2
      have key : ∀ (h : 𝒜) (P : Finset V), IsTw E P h → Disjoint P (un UT (A :: L)) →
          h * T ≤ wRun E β T (A :: L) h P := by
        intro h P hh hd
        have hdA : Disjoint (P ∪ A) (un UT L) := Finset.disjoint_union_left.2
          ⟨Finset.disjoint_of_subset_right (un_subset_cons UT A L) hd, hch.2.1⟩
        have h1 : h * E (P ∪ A) = E (P ∪ A) := hh.below hE Finset.subset_union_left
        have hTL : Loc E (un UT L) T := hT.mono (ut_subset_un UT L)
        have lw : Loc E (un UT L) (wBlk E β T L) := wBlk_loc hE hT L
        have hP0 : Disjoint (un UT L) P := (Finset.disjoint_of_subset_left Finset.subset_union_left hdA).symm
        have hc : ∀ {X}, Loc E (un UT L) X → Commute (h - E (P ∪ A)) X := fun hX =>
          (hh.commute hX hP0).sub_left (hX _ hdA.symm).symm
        have hp0 : 0 ≤ h - E (P ∪ A) := proj_sub_nonneg (hh.proj hE) (hE.proj _) h1
        have h2 : (h - E (P ∪ A)) * T ≤ (h - E (P ∪ A)) * wBlk E β T L :=
          mul_le_mul_of_commute_left ih2 hp0 (hc (lw.sub hTL))
        have h3 : (h - E (P ∪ A)) * wBlk E β T L ≤ β • ((h - E (P ∪ A)) * wBlk E β T L) := by
          have h4 : 0 ≤ (h - E (P ∪ A)) * wBlk E β T L := (hc lw).mul_nonneg hp0 (hT0.trans ih2)
          have := smul_le_smul_of_nonneg_right hβ h4
          rwa [one_smul] at this
        rw [wRun_cons]
        calc h * T = E (P ∪ A) * T + (h - E (P ∪ A)) * T := by rw [sub_mul]; abel
          _ ≤ _ := add_le_add (ih1 _ _ (Or.inr rfl) hdA) (h2.trans h3)
      refine ⟨key, ?_⟩
      have := ih1 1 A (Or.inl rfl) hch.2.1
      rwa [one_mul] at this

theorem le_wBlk (hE : TwirlFam E) {β : ℝ} (hβ : 1 ≤ β) {T : 𝒜} {UT : Finset V} (hT : Loc E UT T) (hT0 : 0 ≤ T)
    {L : List (Finset V)} (hL : BlkChain (fun _ => True) UT L) : T ≤ wBlk E β T L :=
  (le_wRun hE hβ hT hT0 _ L le_rfl hL).2

end IntervalProj

end StrongKDesign

end
