import Designs.TwoCopies.VoterReduction.VoterBounds

/-!
# Support chains from all starting sets, coupled

The support chain of a gate list is run from all starting sets with the same gate outcomes (`Graphical.suppMap`). A gate
that acts on a larger set leaves a larger set, so the chain started from one site stays inside the chain started from
all sites. If the two agree at the end, then so do the chains from all sets that contain the site.

## Main definitions

* `suppEx q S F`: the expectation of `F φ`, where `φ` maps a starting set to the set at the end of the gate list `S`. As
  in `suppKernel`, the last gate of `S` acts first.
* `siteLag q S u`: the probability that the chains from `{u}` and from all sites are different at the end.
* `siteGap q S u`: the mean difference of the sizes of the two sets.

## Main results

* `suppEx_append`, `suppEx_mono_nested`.
* `siteLag_le_siteGap`.
* `tv_suppKernel_le_siteLag`: the distance of the law of the chain from the stationary law `pihat` is at most the sum of
  two averages of `siteLag`.
-/

open Finset

noncomputable section

namespace StrongDesign

open Graphical

variable {n : ℕ}

/-! ## Expectations over the gate outcomes -/

/-- The expectation of `F φ` over the gate outcomes of the list `S`, where `φ` is the map from the starting set to the
final set of the support chain. The last gate of `S` acts first. -/
def suppEx (q : ℕ) (S : List (Edge n)) (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) : ℝ :=
  markEx q S.length fun m => F (suppMap S.get m)

theorem suppEx_nil (q : ℕ) (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) : suppEx q [] F = F id := by
  simp only [suppEx, List.length_nil, markEx, wtSeq, univ_unique, sum_singleton, univ_eq_empty, prod_empty, one_mul]
  rfl

theorem suppEx_cons (q : ℕ) (e : Edge n) (S : List (Edge n)) (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q (e :: S) F = ∑ mk, wt q mk * suppEx q S fun φ => F (gateS e mk ∘ φ) :=
  markEx_succ q S.length fun m => F (suppMap (e :: S).get m)

theorem suppEx_append (q : ℕ) (S S' : List (Edge n)) (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q (S ++ S') F = suppEx q S' fun φ' => suppEx q S fun φ => F (φ ∘ φ') := by
  induction S generalizing F with
  | nil => simp only [List.nil_append, suppEx_nil, Function.id_comp]
  | cons e S ih =>
    simp only [List.cons_append, suppEx_cons, ih, Function.comp_assoc]
    exact (markEx_sum_comm q S'.length fun mk m =>
      suppEx q S fun φ => F (gateS e mk ∘ φ ∘ suppMap S'.get m)).symm

theorem suppEx_const (q : ℕ) (S : List (Edge n)) (c : ℝ) : suppEx q S (fun _ => c) = c := markEx_const _ _ _

theorem suppEx_const_mul (q : ℕ) (S : List (Edge n)) (c : ℝ) (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q S (fun φ => c * F φ) = c * suppEx q S F := markEx_const_mul _ _ _ _

theorem suppEx_sub (q : ℕ) (S : List (Edge n)) (F G : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q S (fun φ => F φ - G φ) = suppEx q S F - suppEx q S G := markEx_sub _ _ _ _

theorem suppEx_add (q : ℕ) (S : List (Edge n)) (F G : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q S (fun φ => F φ + G φ) = suppEx q S F + suppEx q S G := by
  simp only [suppEx, markEx, mul_add, sum_add_distrib]

/-! ## The chains are nested -/

theorem gateS_mono (e : Edge n) (mk : Mark) : Monotone (gateS e mk) := by
  intro T T' h x hx
  have h1 := @h e.1.1
  have h2 := @h e.1.2
  unfold gateS at hx ⊢
  by_cases hx1 : x = e.1.1
  · subst hx1
    rw [mem_setPair_fst] at hx ⊢
    fin_cases mk <;> simp [suppOut, bits] at hx ⊢ <;> tauto
  by_cases hx2 : x = e.1.2
  · subst hx2
    rw [mem_setPair_snd] at hx ⊢
    fin_cases mk <;> simp [suppOut, bits] at hx ⊢ <;> tauto
  rw [mem_setPair_of_ne _ _ _ _ hx1 hx2] at hx ⊢
  exact h hx

theorem gateS_nonempty (e : Edge n) (mk : Mark) {T : Finset (Fin n)} (hT : T.Nonempty) : (gateS e mk T).Nonempty := by
  by_cases h : e.1.1 ∈ T ∨ e.1.2 ∈ T
  · fin_cases mk
    · exact ⟨e.1.1, by simpa [gateS, mem_setPair_fst, suppOut, bits] using h⟩
    · exact ⟨e.1.1, by simpa [gateS, mem_setPair_fst, suppOut, bits] using h⟩
    · exact ⟨e.1.2, by simpa [gateS, mem_setPair_snd, suppOut, bits] using h⟩
  · obtain ⟨x, hx⟩ := hT
    push Not at h
    have h1 : x ≠ e.1.1 := fun hh => h.1 (hh ▸ hx)
    have h2 : x ≠ e.1.2 := fun hh => h.2 (hh ▸ hx)
    exact ⟨x, by rw [gateS, mem_setPair_of_ne _ _ _ _ h1 h2]; exact hx⟩

theorem suppMap_mono : ∀ {L : ℕ} (S : Fin L → Edge n) (m : Fin L → Mark), Monotone (suppMap S m)
  | 0, _, _ => monotone_id
  | _ + 1, S, m => (gateS_mono (S 0) (m 0)).comp (suppMap_mono (fun k => S k.succ) fun k => m k.succ)

theorem suppMap_nonempty : ∀ {L : ℕ} (S : Fin L → Edge n) (m : Fin L → Mark) {T : Finset (Fin n)}, T.Nonempty →
    (suppMap S m T).Nonempty
  | 0, _, _, _, h => h
  | _ + 1, S, m, _, h => gateS_nonempty (S 0) (m 0) (suppMap_nonempty (fun k => S k.succ) (fun k => m k.succ) h)

/-- Expectations are monotone. Only maps that preserve inclusions and send nonempty sets to nonempty sets occur. -/
theorem suppEx_mono_nested {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) {F G : (Finset (Fin n) → Finset (Fin n)) → ℝ}
    (h : ∀ φ : Finset (Fin n) → Finset (Fin n), Monotone φ → (∀ T : Finset (Fin n), T.Nonempty → (φ T).Nonempty) →
      F φ ≤ G φ) : suppEx q S F ≤ suppEx q S G :=
  markEx_mono hq fun m => h _ (suppMap_mono S.get m) fun _ hT => suppMap_nonempty S.get m hT

/-! ## One site against all sites -/

/-- The probability that the support chains started from `{u}` and from all sites, with the same gate outcomes, are
different at the end. -/
def siteLag (q : ℕ) (S : List (Edge n)) (u : Fin n) : ℝ := suppEx q S fun φ => if φ {u} = φ univ then 0 else 1

/-- The mean size of the support started from all sites minus the mean size of the support started from `{u}`. -/
def siteGap (q : ℕ) (S : List (Edge n)) (u : Fin n) : ℝ :=
  suppEx q S fun φ => ((φ univ).card : ℝ) - (φ {u}).card

theorem siteLag_nonneg {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) (u : Fin n) : 0 ≤ siteLag q S u := by
  rw [← suppEx_const q S 0]
  exact markEx_mono hq fun m => by beta_reduce; split_ifs <;> norm_num

theorem siteLag_le_siteGap {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) (u : Fin n) : siteLag q S u ≤ siteGap q S u := by
  refine suppEx_mono_nested hq S fun φ hφ _ => ?_
  have hsub : φ {u} ⊆ φ univ := hφ (subset_univ _)
  split_ifs with h
  · rw [h, sub_self]
  · have hc : (φ {u}).card + 1 ≤ (φ univ).card := card_lt_card (hsub.ssubset_of_ne h)
    have hc' : ((φ {u}).card : ℝ) + 1 ≤ (φ univ).card := by exact_mod_cast hc
    linarith only [hc']

/-- Two starting sets that contain `u` and `v` give the same final set unless one of the chains from `{u}` and `{v}`
differs from the chain from all sites. -/
theorem tv_suppKernel_le_add {q : ℕ} (hq : 1 ≤ q) (S : List (Edge n)) {T T' : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ T) (hv : v ∈ T') :
    tv (suppKernel q S.get T) (suppKernel q S.get T') ≤ siteLag q S u + siteLag q S v := by
  have e1 : suppKernel q S.get T = fun A => markEx q S.length (fun m => if suppMap S.get m T = A then 1 else 0) :=
    funext (suppKernel_apply q S.get T)
  have e2 : suppKernel q S.get T' = fun A => markEx q S.length (fun m => if suppMap S.get m T' = A then 1 else 0) :=
    funext (suppKernel_apply q S.get T')
  rw [e1, e2, siteLag, siteLag, ← suppEx_add]
  refine (tv_pushforward_le hq _ _).trans (markEx_mono hq fun m => ?_)
  have hm := suppMap_mono S.get m
  have hag : ∀ {A : Finset (Fin n)} {w : Fin n}, w ∈ A → suppMap S.get m {w} = suppMap S.get m univ →
      suppMap S.get m A = suppMap S.get m univ := fun hw h =>
    Subset.antisymm (hm (subset_univ _)) (h.symm.trans_le (hm (singleton_subset_iff.2 hw)))
  by_cases h1 : suppMap S.get m {u} = suppMap S.get m univ <;>
    by_cases h2 : suppMap S.get m {v} = suppMap S.get m univ
  · simp [h1, h2, hag hu h1, hag hv h2]
  all_goals
    simp only [h1, h2, ↓reduceIte]
    split_ifs <;> norm_num

/-- A site of `T` (any site if `T` is empty). -/
def pickSite (hn : 1 ≤ n) (T : Finset (Fin n)) : Fin n := if h : T.Nonempty then T.min' h else ⟨0, hn⟩

theorem pickSite_mem (hn : 1 ≤ n) {T : Finset (Fin n)} (h : T.Nonempty) : pickSite hn T ∈ T := by
  rw [pickSite, dite_eq_left h]
  exact T.min'_mem h

/-- The distance of the support chain from its stationary law. The second term is the same for a stationary start. -/
theorem tv_suppKernel_le_siteLag {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (S : List (Edge n)) {T : Finset (Fin n)}
    (hT : T.Nonempty) : tv (suppKernel q S.get T) (pihat q n) ≤
      siteLag q S (pickSite hn T) + ∑ A, pihat q n A * siteLag q S (pickSite hn A) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hstat : pihat q n = fun T' => ∑ A, pihat q n A * suppKernel q S.get A T' :=
    funext fun T' => (pihat_stationary q S.get T').symm
  have h1 : tv (suppKernel q S.get T) (pihat q n) ≤
      ∑ A, pihat q n A * tv (suppKernel q S.get T) (suppKernel q S.get A) := by
    conv_lhs => rw [hstat]
    exact tv_mixture_le _ _ _ (pihat_nonneg hq hn) (sum_pihat hq hn)
  refine h1.trans ?_
  have h2 : ∀ A, pihat q n A * tv (suppKernel q S.get T) (suppKernel q S.get A) ≤
      pihat q n A * siteLag q S (pickSite hn T) + pihat q n A * siteLag q S (pickSite hn A) := by
    intro A
    rw [← mul_add]
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [pihat]
    · exact mul_le_mul_of_nonneg_left (tv_suppKernel_le_add hq1 S (pickSite_mem hn hT) (pickSite_mem hn hA))
        (pihat_nonneg hq hn A)
  refine (sum_le_sum fun A _ => h2 A).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, sum_pihat hq hn, one_mul]

end StrongDesign

end
