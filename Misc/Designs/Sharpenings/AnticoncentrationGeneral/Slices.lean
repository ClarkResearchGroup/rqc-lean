import Designs.Weak.Relative.SecondMoments.Collision.SiteOrder
import Designs.Weak.Relative.SecondMoments.Collision.Walks
import Misc.Designs.Sharpenings.AnticoncentrationGeneral.UnitWeight

/-!
# The slices remove the cost of the cuts

* `applySlices_le`: let `G` be coefficients with `G B ≤ M ∏ j, g j (A j) ζ^|Z|` for all sets `A j` that differ from `B`
  only on `Z`. After `K` slices, of which the `j`-th has total weight at most `1` if its final set `B` is charged `g j B`
  and every changed site `ζ`, the coefficients are at most `M`. The sets `A j` are the ones at which the walk of sets
  leaves the slices, and `Z` is the set of the sites that change on the way.
* `sliceBound_word`: a word whose gates connect all sites is a slice. A walk from `A` has at least `cuts F A / 2`
  conflicts, and each of them changes the number of cuts by at most two.
* `exists_slices_weight`: the two parts together, for a mixture of unit states.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

open MainSteps

variable {n : ℕ} {q : ℝ}

/-- The first slice: the coefficients after it are bounded as the original ones, without the factor of its own set. -/
private theorem firstSlice_le {K : ℕ} {ζ M : ℝ} (hζ : 1 ≤ ζ) (hM : 0 ≤ M) {T : CoeffMap n}
    {g : Fin (K + 1) → Finset (Fin n) → ℝ} (hg : ∀ j B, 0 ≤ g j B) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ) f, T (c • f) = c • T f)
    (hstep : ∀ A : Finset (Fin n), Transient A →
      T (fun B => if Transient B then ζ ^ (symmDiff A B).card * g 0 B else 0) A ≤ 1)
    {G : Finset (Fin n) → ℝ} (hG0 : ∀ B, ¬Transient B → G B = 0)
    (hG : ∀ B, Transient B → ∀ (A : Fin (K + 1) → Finset (Fin n)) (Z : Finset (Fin n)),
      (∀ j, symmDiff B (A j) ⊆ Z) → G B ≤ M * (∏ j, g j (A j)) * ζ ^ Z.card)
    {A : Finset (Fin n)} (hA : Transient A) (A' : Fin K → Finset (Fin n)) (Z : Finset (Fin n))
    (hAZ : ∀ j, symmDiff A (A' j) ⊆ Z) : T G A ≤ M * (∏ j : Fin K, g j.succ (A' j)) * ζ ^ Z.card := by
  have hζ0 : 0 ≤ ζ := zero_le_one.trans hζ
  have hp0 : 0 ≤ ∏ j : Fin K, g j.succ (A' j) := Finset.prod_nonneg fun j _ => hg j.succ (A' j)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = M * (∏ j : Fin K, g j.succ (A' j)) * ζ ^ Z.card := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (mul_nonneg hM hp0) (pow_nonneg hζ0 _)
  have h1 : G ≤ c • (fun B : Finset (Fin n) => if Transient B then ζ ^ (symmDiff A B).card * g 0 B else 0) := by
    intro B
    show G B ≤ c * (if Transient B then ζ ^ (symmDiff A B).card * g 0 B else 0)
    by_cases hB : Transient B
    · rw [ite_eq_left hB]
      have e0 : Fin.cons (α := fun _ => Finset (Fin n)) B A' 0 = B := by
        first | rfl | simp only [Fin.cons_zero]
      have e1 : ∀ i : Fin K, Fin.cons (α := fun _ => Finset (Fin n)) B A' i.succ = A' i := fun i => by
        first | rfl | simp only [Fin.cons_succ]
      have hj : ∀ j : Fin (K + 1),
          symmDiff B (Fin.cons (α := fun _ => Finset (Fin n)) B A' j) ⊆ Z ∪ symmDiff A B := by
        intro j
        induction j using Fin.cases with
        | zero =>
          rw [e0, symmDiff_self, Finset.bot_eq_empty]
          exact Finset.empty_subset _
        | succ i =>
          rw [e1 i]
          intro x hx
          by_cases h2 : x ∈ symmDiff A B
          · exact Finset.mem_union_right _ h2
          · have h3 : x ∈ A ↔ x ∈ B := by
              by_contra h4
              exact h2 (PathWeight.mem_symmDiff_of_not_iff h4)
            refine Finset.mem_union_left _ (hAZ i ?_)
            rw [Finset.mem_symmDiff] at hx ⊢
            rw [h3]
            exact hx
      have h2 := hG B hB (Fin.cons (α := fun _ => Finset (Fin n)) B A') (Z ∪ symmDiff A B) hj
      have h3 : ∏ j : Fin (K + 1), g j (Fin.cons (α := fun _ => Finset (Fin n)) B A' j) =
          g 0 B * ∏ j : Fin K, g j.succ (A' j) :=
        (Fin.prod_univ_succ fun j : Fin (K + 1) => g j (Fin.cons (α := fun _ => Finset (Fin n)) B A' j)).trans
          (congrArg₂ (fun u v : ℝ => u * v) (congrArg (g 0) e0)
            (Finset.prod_congr rfl fun i _ => congrArg (g i.succ) (e1 i)))
      rw [h3] at h2
      have h4 : ζ ^ (Z ∪ symmDiff A B).card ≤ ζ ^ Z.card * ζ ^ (symmDiff A B).card := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hζ (Finset.card_union_le _ _)
      have h5 : 0 ≤ M * (g 0 B * ∏ j : Fin K, g j.succ (A' j)) := mul_nonneg hM (mul_nonneg (hg 0 B) hp0)
      refine (h2.trans (mul_le_mul_of_nonneg_left h4 h5)).trans (le_of_eq ?_)
      rw [hc]
      ring
    · rw [ite_eq_right hB, mul_zero]
      exact (hG0 B hB).le
  have h2 : T G A ≤ T (c • (fun B : Finset (Fin n) =>
      if Transient B then ζ ^ (symmDiff A B).card * g 0 B else 0)) A := hmono h1 A
  have h3 : T (c • (fun B : Finset (Fin n) => if Transient B then ζ ^ (symmDiff A B).card * g 0 B else 0)) A =
      c * T (fun B : Finset (Fin n) => if Transient B then ζ ^ (symmDiff A B).card * g 0 B else 0) A :=
    congrFun (hsmul c _) A
  rw [h3] at h2
  rw [← hc]
  exact h2.trans (mul_le_of_le_one_right hc0 (hstep A hA))

private theorem applySlices_aux {ζ M : ℝ} (hζ : 1 ≤ ζ) (hM : 0 ≤ M) (K : ℕ) :
    ∀ (T : Fin K → CoeffMap n) (g : Fin K → Finset (Fin n) → ℝ), (∀ j B, 0 ≤ g j B) → (∀ j, Monotone (T j)) →
      (∀ j (c : ℝ) f, T j (c • f) = c • T j f) →
      (∀ j f (A : Finset (Fin n)), ¬Transient A → T j f A = f A) →
      (∀ j (A : Finset (Fin n)), Transient A →
        T j (fun B => if Transient B then ζ ^ (symmDiff A B).card * g j B else 0) A ≤ 1) →
      ∀ G : Finset (Fin n) → ℝ, (∀ B, ¬Transient B → G B = 0) →
        (∀ B, Transient B → ∀ (A : Fin K → Finset (Fin n)) (Z : Finset (Fin n)), (∀ j, symmDiff B (A j) ⊆ Z) →
          G B ≤ M * (∏ j, g j (A j)) * ζ ^ Z.card) →
        ∀ A : Finset (Fin n), applySlices (List.ofFn T) G A ≤ if Transient A then M else 0 := by
  induction K with
  | zero =>
    intro T g _ _ _ _ _ G hG0 hG A
    have e0 : List.ofFn T = [] := List.ofFn_zero
    have e : applySlices (List.ofFn T) G = G := congrArg (fun L : List (CoeffMap n) => applySlices L G) e0
    rw [e]
    by_cases hA : Transient A
    · rw [ite_eq_left hA]
      have h1 := hG A hA (fun _ => A) ∅ fun j => Fin.elim0 j
      rw [Fin.prod_univ_zero, Finset.card_empty, pow_zero, mul_one, mul_one] at h1
      exact h1
    · rw [ite_eq_right hA]
      exact (hG0 A hA).le
  | succ K ih =>
    intro T g hg hmono hsmul hfix hstep G hG0 hG A
    have e0 : List.ofFn T = T 0 :: List.ofFn (fun i : Fin K => T i.succ) := by rw [List.ofFn_succ]
    have e : applySlices (List.ofFn T) G = applySlices (List.ofFn fun i : Fin K => T i.succ) (T 0 G) :=
      congrArg (fun L : List (CoeffMap n) => applySlices L G) e0
    rw [e]
    exact ih (fun i => T i.succ) (fun i => g i.succ) (fun j => hg j.succ) (fun j => hmono j.succ)
      (fun j => hsmul j.succ) (fun j => hfix j.succ) (fun j => hstep j.succ) (T 0 G)
      (fun B hB => (hfix 0 G B hB).trans (hG0 B hB))
      (fun B hB A' Z hAZ => firstSlice_le hζ hM hg (hmono 0) (hsmul 0) (hstep 0) hG0 hG hB A' Z hAZ) A

/-- **The walk through the slices.** -/
theorem applySlices_le {K : ℕ} {ζ M : ℝ} (hζ : 1 ≤ ζ) (hM : 0 ≤ M) {T : Fin K → CoeffMap n}
    {g : Fin K → Finset (Fin n) → ℝ} (hg : ∀ j B, 0 ≤ g j B) (hmono : ∀ j, Monotone (T j))
    (hsmul : ∀ j (c : ℝ) f, T j (c • f) = c • T j f) (hfix : ∀ j f (A : Finset (Fin n)), ¬Transient A → T j f A = f A)
    (hstep : ∀ j (A : Finset (Fin n)), Transient A →
      T j (fun B => if Transient B then ζ ^ (symmDiff A B).card * g j B else 0) A ≤ 1)
    {G : Finset (Fin n) → ℝ} (hG0 : ∀ B, ¬Transient B → G B = 0)
    (hG : ∀ B, Transient B → ∀ (A : Fin K → Finset (Fin n)) (Z : Finset (Fin n)), (∀ j, symmDiff B (A j) ⊆ Z) →
      G B ≤ M * (∏ j, g j (A j)) * ζ ^ Z.card) (A : Finset (Fin n)) :
    applySlices (List.ofFn T) G A ≤ if Transient A then M else 0 :=
  applySlices_aux hζ hM K T g hg hmono hsmul hfix hstep G hG0 hG A

/-- **A connected word is a slice.** -/
theorem sliceBound_word (hq : 1 < q) {ζ δ : ℝ} (hζ : 1 ≤ ζ) (hδ : 0 ≤ δ)
    (h : 2 * moveRate q * ζ * Real.exp (4 * δ) ≤ 1) {W : List (Gate n)} (hW : ConnectedWord W) :
    ∃ F : List (Fin n), SliceBound ζ δ (ListLaw.point F) (setAct q W) := by
  obtain ⟨F, hF, hsteps⟩ := exists_order hq W hW
  have hu : 0 ≤ moveRate q := (moveRate_pos hq).le
  have hζ0 : 0 ≤ ζ := zero_le_one.trans hζ
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (2 * δ) := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by
    rw [he]
    exact Real.one_le_exp (mul_nonneg zero_le_two hδ)
  have he0 : 0 ≤ e := zero_le_one.trans he1
  have he4 : Real.exp (4 * δ) = e * e := by
    rw [he, ← Real.exp_add]
    refine congrArg Real.exp ?_
    ring
  have hr0 : 0 ≤ 2 * moveRate q * (ζ * e) := mul_nonneg (mul_nonneg zero_le_two hu) (mul_nonneg hζ0 he0)
  have hr : 2 * moveRate q * (ζ * e) * e ≤ 1 := by
    rw [he4] at h
    refine le_trans (le_of_eq ?_) h
    ring
  have hr1 : 2 * moveRate q * (ζ * e) ≤ 1 := (le_mul_of_one_le_right hr0 he1).trans hr
  have hsmul : ∀ (c : ℝ) (f : Finset (Fin n) → ℝ), setAct q W (c • f) = c • setAct q W f := fun c f =>
    funext fun A => SiteOrder.setAct_const_mul c W f A
  have hb := hsteps (ζ * e) (one_le_mul_of_one_le_of_one_le hζ he1) hr1
  have hexp : ∀ k : ℕ, Real.exp (δ * (2 * (k : ℝ))) = e ^ k := by
    intro k
    rw [he, ← Real.exp_nat_mul]
    refine congrArg Real.exp ?_
    ring
  refine ⟨F, ⟨fun _ => hF, setAct_mono hq W, hsmul, fun f A hA => SiteOrder.setAct_of_not_transient hA W f,
    fun A hA => ?_⟩⟩
  have hm : 1 ≤ cuts F A := Walks.one_le_cuts hF hA
  have hg : ∀ B : Finset (Fin n), (if Transient B then ζ ^ (symmDiff A B).card *
      (ListLaw.point F).mean (fun F => Real.exp (δ * (cuts F B : ℝ))) else 0) ≤
        if Transient B then Real.exp (δ * (cuts F A : ℝ)) * (ζ * e) ^ (symmDiff A B).card else 0 := by
    intro B
    by_cases hB : Transient B
    · rw [ite_eq_left hB, ite_eq_left hB, ListLaw.mean_point]
      have h1 : (cuts F B : ℝ) ≤ (cuts F A : ℝ) + 2 * ((symmDiff A B).card : ℝ) := by
        exact_mod_cast cuts_le_add_symmDiff hF.1 A B
      have h2 : Real.exp (δ * (cuts F B : ℝ)) ≤ Real.exp (δ * (cuts F A : ℝ)) * e ^ (symmDiff A B).card := by
        rw [← hexp, ← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hδ)
      calc ζ ^ (symmDiff A B).card * Real.exp (δ * (cuts F B : ℝ))
          ≤ ζ ^ (symmDiff A B).card * (Real.exp (δ * (cuts F A : ℝ)) * e ^ (symmDiff A B).card) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hζ0 _)
        _ = Real.exp (δ * (cuts F A : ℝ)) * (ζ * e) ^ (symmDiff A B).card := by
            rw [mul_pow]
            exact mul_left_comm _ _ _
    · exact le_of_eq ((ite_eq_right hB).trans (ite_eq_right hB).symm)
  refine (Walks.step_le (E := A) hb hsmul (Real.exp_pos _).le hm hA le_rfl hg).trans ?_
  have hAA : (symmDiff A A).card = 0 := by rw [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (cuts F A + 1) / 2 := ⟨_, rfl⟩
  have hk2 : cuts F A ≤ 2 * k := by omega
  have hk3 : (cuts F A : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk2
  have h4 : Real.exp (δ * (cuts F A : ℝ)) ≤ e ^ k := by
    rw [← hexp]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk3 hδ)
  show Real.exp (δ * (cuts F A : ℝ)) *
    ((2 * moveRate q * (ζ * e)) ^ ((cuts F A + 1) / 2) * (ζ * e) ^ (symmDiff A A).card) ≤ 1
  rw [hAA, ← hk, pow_zero, mul_one]
  calc Real.exp (δ * (cuts F A : ℝ)) * (2 * moveRate q * (ζ * e)) ^ k
      ≤ e ^ k * (2 * moveRate q * (ζ * e)) ^ k := mul_le_mul_of_nonneg_right h4 (pow_nonneg hr0 k)
    _ = (e * (2 * moveRate q * (ζ * e))) ^ k := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg he0 hr0) ((mul_comm _ _).le.trans hr)

/-- **A mixture of unit states followed by `K` slices.** -/
theorem exists_slices_weight (hq : 2 ≤ q) {ζ δ : ℝ} (hζ : 1 < ζ) (hδ : 0 < δ) :
    ∃ (K c : ℕ) (η : ℝ), 0 < η ∧ ∀ (n : ℕ) (T : Fin K → CoeffMap n) (f : Config n → ℝ) (a : Config n), 2 ≤ n →
      (∀ j, ∃ ℒ, SliceBound ζ δ ℒ (T j)) → LooseRare q c η f → (∀ x, parity a ≠ parity x → f x = 0) →
      ∃ G : Finset (Fin n) → ℝ, (∀ A, applySlices (List.ofFn T) G A ≤ if Transient A then runCost q else 0) ∧
        ∀ (S : List (Gate n)) (b : Config n), |act q S f b - act q S (haarDensity q a) b| ≤
          ∑ B, 2 * kappaPow n q * G B * plusValue q S B := by
  have hq1 : 1 < q := by linarith only [hq]
  have hK0 : 0 ≤ runCost q := zero_le_one.trans (one_le_runCost hq1)
  obtain ⟨K, c, η, hη, h⟩ := exists_mixture_weight hq hζ hδ
  refine ⟨K, c, η, hη, fun n T f a hn hT hf hsupp => ?_⟩
  choose ℒ hℒ using hT
  obtain ⟨G, _, hGt, hG, hdev⟩ := h n ℒ f a hn (fun j => (hℒ j).isOrder) hf hsupp
  refine ⟨G, fun A => ?_, hdev⟩
  exact applySlices_le (g := fun j B => (ℒ j).mean fun F => Real.exp (δ * (cuts F B : ℝ))) hζ.le hK0
    (fun j B => (ℒ j).mean_nonneg fun _ => (Real.exp_pos _).le) (fun j => (hℒ j).mono) (fun j => (hℒ j).smul)
    (fun j => (hℒ j).fixed) (fun j => (hℒ j).le_one) hGt hG A

end BlockEquilibration.Collision

end
