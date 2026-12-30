import Designs.Graphs.GridDAdj
import Misc.Designs.Sharpenings.GridWeakThird.Words

/-!
# Reading layers, and the last phase

* `flatOff_of_reads`: if `P` is flat off `J`, then every partition after `s` layers is flat off the sites at distance at
  most `s` from `J`.
* `reads_gates_le`: the inequality `MergeRecC.gates`, with the assumption only for the partitions that can occur.
* `rest_le`: `2 N` periods, and any further layers after them, bring the squared norm at a partition that is flat off `J`
  within the factor `exp (restLoss · |J|)` of its Haar value. `restLoss` decays exponentially in `N`. It does not contain the
  number of sites.
-/

open Finset Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (box dg cone cuts slab wt)

section General

variable {n : ℕ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} {c : ℝ}

theorem readsFrom_append (r r' : List (Edge n)) : ∀ P P' : List (Finset (Fin n)),
    ReadsFrom (r ++ r') P P' ↔ ∃ P₁, ReadsFrom r P P₁ ∧ ReadsFrom r' P₁ P' := by
  induction r with
  | nil =>
    intro P P'
    constructor
    · intro h
      exact ⟨P, rfl, h⟩
    · rintro ⟨P₁, h1, h2⟩
      have h3 : P₁ = P := h1
      rw [h3] at h2
      exact h2
  | cons e r ih =>
    intro P P'
    constructor
    · intro h
      obtain ⟨P₂, hs, h1⟩ : ∃ P₂, ReadStep e P P₂ ∧ ReadsFrom (r ++ r') P₂ P' := h
      obtain ⟨P₁, h2, h3⟩ := (ih P₂ P').1 h1
      exact ⟨P₁, ⟨P₂, hs, h2⟩, h3⟩
    · rintro ⟨P₁, h1, h3⟩
      obtain ⟨P₂, hs, h2⟩ : ∃ P₂, ReadStep e P P₂ ∧ ReadsFrom r P₂ P₁ := h1
      exact ⟨P₂, hs, (ih P₂ P').2 ⟨P₁, h2, h3⟩⟩

theorem reads_append {l l' : List (Edge n)} {P P' : List (Finset (Fin n))} :
    Reads (l ++ l') P P' ↔ ∃ P₁, Reads l' P P₁ ∧ Reads l P₁ P' := by
  unfold Reads
  rw [List.reverse_append]
  exact readsFrom_append _ _ P P'

theorem reads_nil {P P' : List (Finset (Fin n))} : Reads [] P P' ↔ P' = P := Iff.rfl

/-- The last gate is read first. -/
theorem reads_concat {W : List (Edge n)} {e : Edge n} {P P' : List (Finset (Fin n))} :
    Reads (W ++ [e]) P P' ↔ ∃ P₁, ReadStep e P P₁ ∧ Reads W P₁ P' := by
  have h : (W ++ [e]).reverse = e :: W.reverse := by simp
  unfold Reads
  rw [h]
  exact Iff.rfl

theorem validP_of_readStep {e : Edge n} {P P₁ : List (Finset (Fin n))} (hP : ValidP P) (h : ReadStep e P P₁) :
    ValidP P₁ := by
  rcases h with ⟨h, -⟩ | ⟨A, B, R, hperm, h₁, h₂, h | h⟩
  · rw [h]
    exact hP
  · rw [h]
    exact (hP.perm hperm).merge
  · rw [h]
    exact (hP.perm hperm).keepGate h₁ h₂

theorem validP_of_readsFrom {r : List (Edge n)} : ∀ {P P' : List (Finset (Fin n))}, ValidP P → ReadsFrom r P P' →
    ValidP P' := by
  induction r with
  | nil =>
    intro P P' hP h
    have h1 : P' = P := h
    rw [h1]
    exact hP
  | cons e r ih =>
    intro P P' hP h
    obtain ⟨P₁, hs, h1⟩ : ∃ P₁, ReadStep e P P₁ ∧ ReadsFrom r P₁ P' := h
    exact ih (validP_of_readStep hP hs) h1

theorem validP_of_reads {l : List (Edge n)} {P P' : List (Finset (Fin n))} (hP : ValidP P) (h : Reads l P P') :
    ValidP P' := validP_of_readsFrom hP h

private theorem le_of_reads_aux (hK : MergeRecC c K) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (l : List (Edge n)) (b : ℝ)
    (W : List (Edge n)) :
    ∀ P : List (Finset (Fin n)), ValidP P → (∀ P', Reads W P P' → K l P' ≤ b) → K (l ++ W) P ≤ b := by
  induction W using List.reverseRecOn with
  | nil =>
    intro P _ h
    rw [List.append_nil]
    exact h P (reads_nil.2 rfl)
  | append_singleton W e ih =>
    intro P hP h
    rw [← List.append_assoc]
    obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
    obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
    by_cases hAB : A = B
    · subst hAB
      exact (hK.inside _ P e A hP hA h₁ h₂).trans (ih P hP fun P' hr =>
        h P' (reads_concat.2 ⟨P, Or.inl ⟨rfl, A, hA, h₁, h₂⟩, hr⟩))
    · have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
        (List.perm_cons_erase hA).trans
          ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
      generalize (P.erase A).erase B = R at hperm
      have hP' := hP.perm hperm
      have hx := ih ((A ∪ B) :: R) hP'.merge fun P' hr =>
        h P' (reads_concat.2 ⟨(A ∪ B) :: R, Or.inr ⟨A, B, R, hperm, h₁, h₂, Or.inl rfl⟩, hr⟩)
      have hy := ih (keepGateP e A B R) (hP'.keepGate h₁ h₂) fun P' hr =>
        h P' (reads_concat.2 ⟨keepGateP e A B R, Or.inr ⟨A, B, R, hperm, h₁, h₂, Or.inr rfl⟩, hr⟩)
      rw [hK.perm _ _ _ hP hperm]
      refine (hK.merge (l ++ W) e A B R hP' h₁ h₂).trans ?_
      have h3 := mul_le_mul_of_nonneg_left hx hc0
      have h4 := mul_le_mul_of_nonneg_left hy (sub_nonneg.2 hc1)
      linarith only [h3, h4]

/-- A bound for all partitions that can occur after the gates of `W` holds before them. -/
theorem le_of_reads (hK : MergeRecC c K) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {l W : List (Edge n)}
    {P : List (Finset (Fin n))} (hP : ValidP P) {b : ℝ} (h : ∀ P', Reads W P P' → K l P' ≤ b) : K (l ++ W) P ≤ b :=
  le_of_reads_aux hK hc0 hc1 l b W P hP h

private theorem reads_gates_le_aux (hK : MergeRecC c K) (hc : 11 / 20 ≤ c) (hc1 : c ≤ 1) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 20) (l W : List (Edge n)) :
    ∀ P : List (Finset (Fin n)), ValidP P → (∀ P', Reads W P P' → K l P' ≤ Real.exp (b + a * nBlocks P')) →
      ∀ U : Finset (Finset (Fin n)), (∀ A ∈ U, A ∈ P ∧ A.Nonempty ∧ ∃ e ∈ W, IsConflict A e) →
        K (l ++ W) P ≤ Real.exp (b + a * nBlocks P - a / 40 * U.card) := by
  induction W using List.reverseRecOn with
  | nil =>
    intro P hP hl U hU
    have hU0 : U = ∅ := Finset.eq_empty_of_forall_notMem fun A hA => by
      obtain ⟨-, -, e, he, -⟩ := hU A hA
      exact absurd he List.not_mem_nil
    subst hU0
    simpa using hl P (reads_nil.2 rfl)
  | append_singleton W e ih =>
    intro P hP hl U hU
    rw [← List.append_assoc]
    obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
    obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
    by_cases hAB : A = B
    · subst hAB
      refine (hK.inside _ P e A hP hA h₁ h₂).trans (ih P hP (fun P' hr =>
        hl P' (reads_concat.2 ⟨P, Or.inl ⟨rfl, A, hA, h₁, h₂⟩, hr⟩)) U fun C hC => ?_)
      obtain ⟨hCP, hne, f, hf, hcf⟩ := hU C hC
      refine ⟨hCP, hne, f, ?_, hcf⟩
      rcases List.mem_append.1 hf with hf | hf
      · exact hf
      · rw [List.mem_singleton.1 hf] at hcf
        exact absurd hcf (iter_not_conflict_inside hP hA h₁ h₂ hCP)
    · have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
        (List.perm_cons_erase hA).trans
          ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
      generalize (P.erase A).erase B = R at hperm
      have hP' := hP.perm hperm
      have hU' : ∀ C ∈ (U.erase A).erase B, C ∈ R ∧ C.Nonempty ∧ ∃ f ∈ W, IsConflict C f := by
        intro C hC
        obtain ⟨hCB, hC⟩ := Finset.mem_erase.1 hC
        obtain ⟨hCA, hC⟩ := Finset.mem_erase.1 hC
        obtain ⟨hCP, hne, f, hf, hcf⟩ := hU C hC
        refine ⟨by simpa [hCA, hCB] using hperm.mem_iff.1 hCP, hne, f, ?_, hcf⟩
        rcases List.mem_append.1 hf with hf | hf
        · exact hf
        · rw [List.mem_singleton.1 hf] at hcf
          exact absurd hcf (iter_not_conflict_other hP hA hB h₁ h₂ hCP hCA hCB)
      have hx := ih ((A ∪ B) :: R) hP'.merge (fun P' hr =>
        hl P' (reads_concat.2 ⟨(A ∪ B) :: R, Or.inr ⟨A, B, R, hperm, h₁, h₂, Or.inl rfl⟩, hr⟩))
        ((U.erase A).erase B) fun C hC => ⟨List.mem_cons_of_mem _ (hU' C hC).1, (hU' C hC).2⟩
      have hy := ih (keepGateP e A B R) (hP'.keepGate h₁ h₂) (fun P' hr =>
        hl P' (reads_concat.2 ⟨keepGateP e A B R, Or.inr ⟨A, B, R, hperm, h₁, h₂, Or.inr rfl⟩, hr⟩))
        ((U.erase A).erase B) fun C hC =>
          ⟨by simp only [keepGateP, List.mem_cons, (hU' C hC).1, or_true], (hU' C hC).2⟩
      have hz := hK.merge (l ++ W) e A B R hP' h₁ h₂
      have hm₁ : (nBlocks ((A ∪ B) :: R) : ℝ) + 1 = nBlocks P := by
        rw [show nBlocks P = nBlocks (A :: B :: R) from hperm.countP_eq _]
        exact_mod_cast nBlocks_merge h₁ h₂
      have hm₂ : (nBlocks (keepGateP e A B R) : ℝ) ≤ nBlocks P + 1 := by
        rw [show nBlocks P = nBlocks (A :: B :: R) from hperm.countP_eq _]
        exact_mod_cast nBlocks_keepGateP_le h₁ h₂
      have hu : (U.card : ℝ) ≤ ((U.erase A).erase B).card + 2 := by
        have h3 := Finset.pred_card_le_card_erase (s := U) (a := A)
        have h4 := Finset.pred_card_le_card_erase (s := U.erase A) (a := B)
        exact_mod_cast (by omega : U.card ≤ ((U.erase A).erase B).card + 2)
      rw [hK.perm _ _ _ hP hperm]
      clear hl hU hU' ih
      generalize (((U.erase A).erase B).card : ℝ) = u' at *
      generalize (nBlocks P : ℝ) = m at *
      obtain ⟨E, hE⟩ : ∃ E, E = b + a * m - a / 40 * u' := ⟨_, rfl⟩
      have hx' : K (l ++ W) ((A ∪ B) :: R) ≤ Real.exp E * Real.exp (-a) := by
        rw [← Real.exp_add]
        exact hx.trans (Real.exp_le_exp.2 (by rw [hE, ← hm₁]; linarith only []))
      have hy' : K (l ++ W) (keepGateP e A B R) ≤ Real.exp E * Real.exp a := by
        rw [← Real.exp_add]
        exact hy.trans (Real.exp_le_exp.2 (by rw [hE]; linarith only [mul_le_mul_of_nonneg_left hm₂ ha0]))
      calc _ ≤ c * (Real.exp E * Real.exp (-a)) + (1 - c) * (Real.exp E * Real.exp a) :=
            hz.trans (add_le_add (mul_le_mul_of_nonneg_left hx' (by linarith only [hc]))
              (mul_le_mul_of_nonneg_left hy' (by linarith only [hc1])))
        _ = Real.exp E * (c * Real.exp (-a) + (1 - c) * Real.exp a) := by ring
        _ ≤ Real.exp E * Real.exp (-(a / 20)) :=
            mul_le_mul_of_nonneg_left (merge_exp_avg_le hc ha0 ha) (Real.exp_pos E).le
        _ ≤ _ := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by rw [hE]; linarith only [mul_le_mul_of_nonneg_left hu ha0])

/-- `MergeRecC.gates` with the assumption only for the partitions that can occur after the gates of `W`. -/
theorem reads_gates_le (hK : MergeRecC c K) (hc : 11 / 20 ≤ c) (hc1 : c ≤ 1) {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 20)
    {l W : List (Edge n)} {P : List (Finset (Fin n))} (hP : ValidP P)
    (hl : ∀ P', Reads W P P' → K l P' ≤ Real.exp (b + a * nBlocks P')) {U : Finset (Finset (Fin n))}
    (hU : ∀ A ∈ U, A ∈ P ∧ A.Nonempty ∧ ∃ e ∈ W, IsConflict A e) :
    K (l ++ W) P ≤ Real.exp (b + a * nBlocks P - a / 40 * U.card) :=
  reads_gates_le_aux hK hc hc1 ha0 ha l W P hP hl U hU

/-- One window, with the assumption only for the partitions that can occur (`MergeRecC.window`). -/
theorem reads_window_le (hK : MergeRecC c K) (hc : 11 / 20 ≤ c) (hc1 : c ≤ 1) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 20) {l W : List (Edge n)} (hW : IsWindow W) {P : List (Finset (Fin n))} (hP : ValidP P)
    (h₂ : 2 ≤ nBlocks P) (hl : ∀ P', Reads W P P' → K l P' ≤ Real.exp (b + a * (nBlocks P' - 1))) :
    K (l ++ W) P ≤ Real.exp (b + a * (nBlocks P - 1) - a / 40 * nBlocks P) := by
  have hU : ∀ A ∈ (P.toFinset.filter fun A => A ≠ ∅), A ∈ P ∧ A.Nonempty ∧ ∃ e ∈ W, IsConflict A e := by
    intro A hA
    obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
    have hA := List.mem_toFinset.1 hA
    have hne := Finset.nonempty_iff_ne_empty.2 hne
    exact ⟨hA, hne, Coins.exists_conflict_of_isWindow hW (hP.not_absorbed h₂ hA hne)⟩
  have hl' : ∀ P', Reads W P P' → K l P' ≤ Real.exp ((b - a) + a * nBlocks P') := fun P' hr =>
    (hl P' hr).trans_eq (by congr 1; ring)
  have h := reads_gates_le hK hc hc1 ha0 ha hP hl' hU
  rw [hP.card_blocks] at h
  exact h.trans_eq (by congr 1; ring)

/-- **`2 N` windows.** The words `w j` grow by a window `W j` at each step, and `Good j` contains the partitions that can
occur when `j` windows are left. If the partitions of `Good 0` have at most `1 + Z` blocks, then the bound
`exp (Λ (m - 1))` for `m` blocks improves to an additive term that is exponentially small in `N`. -/
theorem reads_windows_le (hK : MergeRecC c K) (hc : 11 / 20 ≤ c) (hc1 : c ≤ 1) (hn : 1 ≤ n) {Λ Z : ℝ} (hΛ : 1 ≤ Λ)
    (hZ : 0 ≤ Z) (hidx : ∀ l P, ValidP P → K l P ≤ Real.exp (Λ * (nBlocks P - 1))) {w W : ℕ → List (Edge n)}
    (hw : ∀ j, w (j + 1) = w j ++ W j) (hW : ∀ j, IsWindow (W j)) {Good : ℕ → List (Finset (Fin n)) → Prop} (N : ℕ)
    (hV : ∀ j P, Good j P → ValidP P) (h0 : ∀ P, Good 0 P → (nBlocks P : ℝ) - 1 ≤ Z)
    (hstep : ∀ j < 2 * N, ∀ P P', Good (j + 1) P → Reads (W j) P P' → Good j P') {P : List (Finset (Fin n))}
    (hP : Good (2 * N) P) :
    K (w (2 * N)) P ≤
      Real.exp ((1 - 1 / (1600 * Λ)) ^ N * (Λ * Z) + 1 / 20 * (1 - 1 / 40) ^ N * (nBlocks P - 1)) := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hm : ∀ {P : List (Finset (Fin n))}, ValidP P → (1 : ℝ) ≤ nBlocks P := fun hP => by
    exact_mod_cast hP.one_le_nBlocks hn
  -- a partition with one block needs no step
  have one : ∀ l P, ValidP P → ¬ 2 ≤ nBlocks P → ∀ x : ℝ, 0 ≤ x → K l P ≤ Real.exp x := fun l P hP h x hx => by
    have h1 := hidx l P hP
    rw [show nBlocks P = 1 by have := hP.one_le_nBlocks hn; omega, Nat.cast_one, sub_self, mul_zero] at h1
    exact h1.trans (Real.exp_le_exp.2 hx)
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / (1600 * Λ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsΛ : s * Λ = 1 / 1600 := by rw [hs]; field_simp
  have hs1 : s ≤ 1 / 1600 := by rw [← hsΛ]; exact le_mul_of_one_le_right hs0.le hΛ
  have hs2 : 0 ≤ 1 - s := by linarith only [hs1]
  rw [← hs]
  -- the additive term shrinks by a factor
  have p1 : ∀ j ≤ N, ∀ P, Good j P → K (w j) P ≤ Real.exp ((1 - s) ^ j * (Λ * Z) + 1 / 20 * (nBlocks P - 1)) := by
    intro j
    induction j with
    | zero =>
      intro _ P hP
      refine (hidx _ P (hV 0 P hP)).trans (Real.exp_le_exp.2 ?_)
      have h1 := hm (hV 0 P hP)
      have h2 := mul_le_mul_of_nonneg_left (h0 P hP) hΛ0.le
      rw [pow_zero, one_mul]
      linarith only [h1, h2]
    | succ j ih =>
      intro hj P hP
      have hVP := hV _ P hP
      have h1 := hm hVP
      have hx : 0 ≤ (1 - s) ^ j * (Λ * Z) := mul_nonneg (pow_nonneg hs2 _) (mul_nonneg hΛ0.le hZ)
      have key : (1 - s) ^ (j + 1) * (Λ * Z) = (1 - s) * ((1 - s) ^ j * (Λ * Z)) := by ring
      have hl : ∀ P', Reads (W j) P P' →
          K (w j) P' ≤ Real.exp ((1 - s) ^ j * (Λ * Z) + 1 / 20 * (nBlocks P' - 1)) := fun P' hr =>
        ih (by omega) P' (hstep j (by omega) P P' hP hr)
      rw [hw, key]
      clear ih key
      generalize (1 - s) ^ j * (Λ * Z) = x at *
      have hx' : 0 ≤ (1 - s) * x := mul_nonneg hs2 hx
      by_cases h2 : 2 ≤ nBlocks P
      · by_cases h3 : x ≤ 2 * Λ * nBlocks P
        · refine (reads_window_le hK hc hc1 (by norm_num) le_rfl (hW j) hVP h2 hl).trans (Real.exp_le_exp.2 ?_)
          have h4 := mul_le_mul_of_nonneg_left h3 hs0.le
          have h5 : s * (2 * Λ * nBlocks P) = nBlocks P / 800 := by linear_combination 2 * (nBlocks P : ℝ) * hsΛ
          linarith only [h4, h5]
        · refine (hidx _ P hVP).trans (Real.exp_le_exp.2 ?_)
          have h4 := mul_le_mul_of_nonneg_right hs1 hx
          linarith only [h3, h4, h1, hx, hΛ0]
      · exact one _ P hVP h2 _ (by linarith only [hx', h1])
  -- the weight of the number of blocks shrinks by a factor
  obtain ⟨x, hx⟩ : ∃ x, x = (1 - s) ^ N * (Λ * Z) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg (pow_nonneg hs2 _) (mul_nonneg hΛ0.le hZ)
  have p2 : ∀ i ≤ N, ∀ P, Good (N + i) P →
      K (w (N + i)) P ≤ Real.exp (x + 1 / 20 * (1 - 1 / 40) ^ i * (nBlocks P - 1)) := by
    intro i
    induction i with
    | zero =>
      intro _ P hP
      rw [hx, pow_zero, mul_one]
      exact p1 N le_rfl P hP
    | succ i ih =>
      intro hi P hP
      have hVP := hV _ P hP
      have h1 := hm hVP
      have hl : ∀ P', Reads (W (N + i)) P P' →
          K (w (N + i)) P' ≤ Real.exp (x + 1 / 20 * (1 - 1 / 40) ^ i * (nBlocks P' - 1)) := fun P' hr =>
        ih (by omega) P' (hstep (N + i) (by omega) P P' hP hr)
      have ha0 : (0 : ℝ) ≤ 1 / 20 * (1 - 1 / 40) ^ i := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
      have ha1 : (1 / 20 : ℝ) * (1 - 1 / 40) ^ i ≤ 1 / 20 :=
        mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      rw [show N + (i + 1) = N + i + 1 from rfl, hw,
        show (1 / 20 : ℝ) * (1 - 1 / 40) ^ (i + 1) = (1 - 1 / 40) * (1 / 20 * (1 - 1 / 40) ^ i) by ring]
      clear ih
      generalize (1 / 20 : ℝ) * (1 - 1 / 40) ^ i = a at *
      by_cases h2 : 2 ≤ nBlocks P
      · refine (reads_window_le hK hc hc1 ha0 ha1 (hW (N + i)) hVP h2 hl).trans (Real.exp_le_exp.2 ?_)
        linarith only [ha0]
      · exact one _ P hVP h2 _ (by
          have := mul_nonneg ha0 (sub_nonneg.2 h1)
          linarith only [this, hx0])
  have h2N : 2 * N = N + N := two_mul N
  rw [h2N] at hP
  rw [← hx, h2N]
  exact p2 N le_rfl P hP

end General

section Together

variable {n : ℕ}

/-- A gate does not separate two sites of one block, unless it joins two blocks and one of the sites is an end of it. -/
theorem together_of_readStep {e : Edge n} {P P₁ : List (Finset (Fin n))} (hP : ValidP P) (h : ReadStep e P P₁)
    {x y : Fin n} (hxy : Together P x y)
    (hne : ¬ Together P e.1.1 e.1.2 → (x ≠ e.1.1 ∧ x ≠ e.1.2) ∧ (y ≠ e.1.1 ∧ y ≠ e.1.2)) : Together P₁ x y := by
  rcases h with ⟨h, -⟩ | ⟨A, B, R, hperm, h₁, h₂, h⟩
  · rw [h]
    exact hxy
  · have hAB : Disjoint A B := (List.pairwise_cons.1 (hP.perm hperm).1).1 B List.mem_cons_self
    have hA : A ∈ P := hperm.mem_iff.2 List.mem_cons_self
    have hno : ¬ Together P e.1.1 e.1.2 := by
      rintro ⟨C, hC, hC1, hC2⟩
      have hCA : C = A := iter_eq_of_mem hP hC hA hC1 h₁
      rw [hCA] at hC2
      exact Finset.disjoint_left.1 hAB hC2 h₂
    obtain ⟨⟨x1, x2⟩, y1, y2⟩ := hne hno
    obtain ⟨C, hC, hxC, hyC⟩ := hxy
    have hC' := hperm.mem_iff.1 hC
    rw [List.mem_cons, List.mem_cons] at hC'
    rcases h with h | h
    · rw [h]
      rcases hC' with hCA | hCB | hC'
      · rw [hCA] at hxC hyC
        exact ⟨A ∪ B, List.mem_cons_self, Finset.mem_union_left _ hxC, Finset.mem_union_left _ hyC⟩
      · rw [hCB] at hxC hyC
        exact ⟨A ∪ B, List.mem_cons_self, Finset.mem_union_right _ hxC, Finset.mem_union_right _ hyC⟩
      · exact ⟨C, List.mem_cons_of_mem _ hC', hxC, hyC⟩
    · rw [h]
      unfold keepGateP
      rcases hC' with hCA | hCB | hC'
      · rw [hCA] at hxC hyC
        exact ⟨A.erase e.1.1, List.mem_cons_self, Finset.mem_erase.2 ⟨x1, hxC⟩, Finset.mem_erase.2 ⟨y1, hyC⟩⟩
      · rw [hCB] at hxC hyC
        exact ⟨B.erase e.1.2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          Finset.mem_erase.2 ⟨x2, hxC⟩, Finset.mem_erase.2 ⟨y2, hyC⟩⟩
      · exact ⟨C, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC')), hxC, hyC⟩

/-- Disjoint gates do not separate two sites of one block that are not ends of a gate between two blocks. -/
theorem together_of_readsFrom {r : List (Edge n)} (hr : r.Pairwise GateDisjoint) :
    ∀ P P' : List (Finset (Fin n)), ValidP P → ReadsFrom r P P' → ∀ x y, Together P x y →
      (∀ e ∈ r, ¬ Together P e.1.1 e.1.2 → (x ≠ e.1.1 ∧ x ≠ e.1.2) ∧ (y ≠ e.1.1 ∧ y ≠ e.1.2)) → Together P' x y := by
  induction r with
  | nil =>
    intro P P' _ h x y hxy _
    have h1 : P' = P := h
    rw [h1]
    exact hxy
  | cons e r ih =>
    intro P P' hP h x y hxy hne
    obtain ⟨P₁, hs, h1⟩ : ∃ P₁, ReadStep e P P₁ ∧ ReadsFrom r P₁ P' := h
    obtain ⟨hr1, hr2⟩ := List.pairwise_cons.1 hr
    refine ih hr2 P₁ P' (validP_of_readStep hP hs) h1 x y
      (together_of_readStep hP hs hxy (hne e List.mem_cons_self)) fun f hf hf' => ?_
    refine hne f (List.mem_cons_of_mem _ hf) fun hT => hf' ?_
    obtain ⟨d1, d2, d3, d4⟩ := hr1 f hf
    exact together_of_readStep hP hs hT fun _ => ⟨⟨Ne.symm d1, Ne.symm d3⟩, Ne.symm d2, Ne.symm d4⟩

end Together

variable {q L D : ℕ}

theorem FlatOff.mono {P : List (Finset (Fin (L ^ D)))} {J J' : Finset (Fin (L ^ D))} (h : FlatOff P J) (hJ : J ⊆ J') :
    FlatOff P J' := fun x y hxy => (h x y hxy).imp_right fun h => ⟨hJ h.1, hJ h.2⟩

/-- **One layer.** Its gates are disjoint, so whether a gate is in conflict depends only on `P`. -/
theorem flatOff_of_reads_layer {c : List (Edge (L ^ D))} (hc : IsLayer c) {P P' : List (Finset (Fin (L ^ D)))}
    (hP : ValidP P) {J : Finset (Fin (L ^ D))} (h : FlatOff P J) (hr : Reads c P P') : FlatOff P' (thick J 1) := by
  have hc' : c.reverse.Pairwise GateDisjoint := by
    rw [List.pairwise_reverse]
    exact hc.1.imp fun hd => ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
  have hself : ∀ z : Fin (L ^ D), z ∈ box z 0 := fun z =>
    GridWeak.mem_box.2 fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  -- a neighbour of a site of `J`
  have hnb : ∀ u v : Fin (L ^ D), gridDAdj L D u v → u ∈ J → v ∈ thick J 1 := fun u v huv hu =>
    mem_thick.2 ⟨u, hu, GridWeak.mem_box_of_adj huv (hself u)⟩
  intro x y hxy
  by_cases hT : Together P x y
  · by_cases hT' : Together P' x y
    · exact Or.inl hT'
    · refine Or.inr ?_
      have hJ : x ∈ J ∨ y ∈ J := by
        by_contra hno
        rw [not_or] at hno
        refine hT' (together_of_readsFrom hc' P P' hP hr x y hT fun e he hne => ?_)
        obtain ⟨h1, h2⟩ := (h _ _ (hc.2 e (List.mem_reverse.1 he))).resolve_left hne
        exact ⟨⟨fun hx => hno.1 (by rw [hx]; exact h1), fun hx => hno.1 (by rw [hx]; exact h2)⟩,
          fun hy => hno.2 (by rw [hy]; exact h1), fun hy => hno.2 (by rw [hy]; exact h2)⟩
      rcases hJ with hx | hy
      · exact ⟨subset_thick J 1 hx, hnb x y hxy hx⟩
      · exact ⟨hnb y x (GridD.gridDAdj_symm hxy) hy, subset_thick J 1 hy⟩
  · have h1 := (h x y hxy).resolve_left hT
    exact Or.inr ⟨subset_thick J 1 h1.1, subset_thick J 1 h1.2⟩

private theorem flatOff_of_reads_aux (Cs : List (List (Edge (L ^ D)))) : (∀ c ∈ Cs, IsLayer c) →
    ∀ (P P' : List (Finset (Fin (L ^ D)))) (J : Finset (Fin (L ^ D))), ValidP P → FlatOff P J →
      Reads Cs.flatten P P' → FlatOff P' (thick J Cs.length) := by
  induction Cs using List.reverseRecOn with
  | nil =>
    intro _ P P' J _ h hr
    have h1 : P' = P := hr
    rw [h1]
    exact h.mono (subset_thick J _)
  | append_singleton Cs c ih =>
    intro hC P P' J hP h hr
    rw [List.flatten_append, List.flatten_singleton] at hr
    obtain ⟨P₁, h1, h2⟩ := reads_append.1 hr
    have h3 := flatOff_of_reads_layer (hC c (List.mem_append_right _ (List.mem_singleton_self c))) hP h h1
    have h4 := ih (fun c' hc' => hC c' (List.mem_append_left _ hc')) P₁ P' (thick J 1) (validP_of_reads hP h1) h3 h2
    refine h4.mono ((thick_thick_subset J 1 Cs.length).trans (thick_mono subset_rfl ?_))
    rw [List.length_append, List.length_singleton]
    omega

theorem flatOff_of_reads {Cs : List (List (Edge (L ^ D)))} (hC : ∀ c ∈ Cs, IsLayer c)
    {P P' : List (Finset (Fin (L ^ D)))} (hP : ValidP P) {J : Finset (Fin (L ^ D))} (h : FlatOff P J)
    (hr : Reads Cs.flatten P P') : FlatOff P' (thick J Cs.length) :=
  flatOff_of_reads_aux Cs hC P P' J hP h hr

/-- A list of all edges of the grid. -/
theorem exists_gridDWindow (L D : ℕ) : ∃ B : List (Edge (L ^ D)), IsGridDWindow L D B := by
  classical
  refine ⟨(univ.filter fun e : Edge (L ^ D) => gridDAdj L D e.1.1 e.1.2).toList, fun e he => ?_, fun x y h => ?_⟩
  · exact (Finset.mem_filter.1 (Finset.mem_toList.1 he)).2
  · exact ⟨⟨(x, y), GridD.gridDAdj_ne h⟩, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), rfl⟩

/-- If there are at least two blocks, then every block contains a site of `J`. -/
theorem nBlocks_le_of_flatOff (hL : 1 ≤ L) {P : List (Finset (Fin (L ^ D)))} (hP : ValidP P)
    {J : Finset (Fin (L ^ D))} (h : FlatOff P J) : nBlocks P ≤ 1 + J.card := by
  by_cases h₂ : 2 ≤ nBlocks P
  · choose g hg hxg using hP.2
    obtain ⟨B, hB⟩ := exists_gridDWindow L D
    have hw := GridD.isWindow_of_gridD (by omega) hB
    have hsub : (P.toFinset.filter fun A => A ≠ ∅) ⊆ J.image g := fun A hA => by
      obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
      have hA := List.mem_toFinset.1 hA
      have hne := Finset.nonempty_iff_ne_empty.2 hne
      obtain ⟨e, he, hce⟩ := Coins.exists_conflict_of_isWindow hw (hP.not_absorbed h₂ hA hne)
      have hno : ¬ Together P e.1.1 e.1.2 := by
        rintro ⟨C, hC, h1, h2⟩
        exact iter_not_conflict_inside hP hC h1 h2 hA hce
      obtain ⟨h1, h2⟩ := (h _ _ (hB.1 e he)).resolve_left hno
      rcases hce with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact Finset.mem_image.2 ⟨e.1.1, h1, iter_eq_of_mem hP (hg _) hA (hxg _) h3⟩
      · exact Finset.mem_image.2 ⟨e.1.2, h2, iter_eq_of_mem hP (hg _) hA (hxg _) h3⟩
    rw [← hP.card_blocks]
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  · omega

theorem restLoss_nonneg (D : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) (N s : ℕ) : 0 ≤ restLoss D Λ N s := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have h1 : 1 / (1600 * Λ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [hΛ]
  unfold restLoss
  exact mul_nonneg (mul_nonneg (by linarith only [hΛ0]) (pow_nonneg (sub_nonneg.2 h1) _)) (by positivity)

private theorem slab_append' (σ : ℕ → Fin D × Fin 2) (a s s' : ℕ) :
    slab L D σ a (s + s') = slab L D σ a s ++ slab L D σ (a + s) s' := by
  unfold slab
  rw [← List.range'_append_1, List.flatMap_append]

/-- The partitions that can occur when `j` of `2 N` periods are left, if `s` layers are read before the periods. -/
private def RestGood (J : Finset (Fin (L ^ D))) (s N j : ℕ) (P : List (Finset (Fin (L ^ D)))) : Prop :=
  ValidP P ∧ FlatOff P (thick J (s + 2 * D * (2 * N - j)))

/-- The last phase for a function that satisfies the merge recursion. -/
private theorem rest_le_aux {K : List (Edge (L ^ D)) → List (Finset (Fin (L ^ D))) → ℝ} {c₀ : ℝ} (hK : MergeRecC c₀ K)
    (hc : 11 / 20 ≤ c₀) (hc1 : c₀ ≤ 1) (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hidx : ∀ l P, ValidP P → K l P ≤ Real.exp (Λ * (nBlocks P - 1))) (w₀ : List (Edge (L ^ D)))
    (N a : ℕ) {Cs : List (List (Edge (L ^ D)))} (hC : ∀ c ∈ Cs, IsLayer c) {P : List (Finset (Fin (L ^ D)))}
    (hP : ValidP P) {J : Finset (Fin (L ^ D))} (hJ : FlatOff P J) :
    K ((w₀ ++ slab L D σ (2 * D * a) (2 * D * (2 * N))) ++ Cs.flatten) P ≤
      Real.exp (restLoss D Λ N Cs.length * J.card) := by
  have hL0 : 0 < L := by omega
  have hn : 1 ≤ L ^ D := Nat.succ_le_of_lt (pow_pos hL0 D)
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (2 * (4 * D * N + Cs.length) + 1) ^ D * J.card := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hblocks : ∀ j P', RestGood J Cs.length N j P' → (nBlocks P' : ℝ) - 1 ≤ Z := by
    intro j P' hG
    have h1 := nBlocks_le_of_flatOff (by omega) hG.1 hG.2
    have h2 : 2 * D * (2 * N - j) ≤ 2 * D * (2 * N) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h3 : 2 * D * (2 * N) = 4 * D * N := by ring
    have h4 : Cs.length + 2 * D * (2 * N - j) ≤ 4 * D * N + Cs.length := by omega
    have h5 := (Finset.card_le_card (thick_mono (subset_refl J) h4)).trans (card_thick_le J (4 * D * N + Cs.length))
    have h6 : (nBlocks P' : ℝ) ≤ 1 + (2 * (4 * D * N + Cs.length) + 1) ^ D * J.card := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h5 1)
    rw [hZ]
    linarith only [h6]
  have hstep : ∀ j < 2 * N, ∀ P₁ P₂, RestGood J Cs.length N (j + 1) P₁ →
      Reads (slab L D σ (2 * D * (a + j)) (2 * D)) P₁ P₂ → RestGood J Cs.length N j P₂ := by
    intro j hj P₁ P₂ hG hr
    refine ⟨validP_of_reads hG.1 hr, ?_⟩
    obtain ⟨Ds, hDs, hlen, hD⟩ := exists_layers_slab (L := L) σ (2 * D * (a + j)) (2 * D)
    rw [hDs] at hr
    have h1 := flatOff_of_reads hD hG.1 hG.2 hr
    rw [hlen] at h1
    refine h1.mono ((thick_thick_subset _ _ _).trans (thick_mono (subset_refl J) ?_))
    obtain ⟨i, hi⟩ : ∃ i, 2 * N - j = i + 1 := ⟨2 * N - j - 1, by omega⟩
    have hi' : 2 * N - (j + 1) = i := by omega
    rw [hi, hi']
    exact le_of_eq (by ring)
  -- the periods
  have hmain : ∀ P', RestGood J Cs.length N (2 * N) P' → K (w₀ ++ slab L D σ (2 * D * a) (2 * D * (2 * N))) P' ≤
      Real.exp ((1 - 1 / (1600 * Λ)) ^ N * (Λ * Z) + 1 / 20 * (1 - 1 / 40) ^ N * (nBlocks P' - 1)) := fun P' hG =>
    reads_windows_le hK hc hc1 hn hΛ hZ0 hidx (w := fun j => w₀ ++ slab L D σ (2 * D * a) (2 * D * j))
      (W := fun j => slab L D σ (2 * D * (a + j)) (2 * D))
      (fun j => by
        show w₀ ++ slab L D σ (2 * D * a) (2 * D * (j + 1)) =
          (w₀ ++ slab L D σ (2 * D * a) (2 * D * j)) ++ slab L D σ (2 * D * (a + j)) (2 * D)
        rw [show 2 * D * (j + 1) = 2 * D * j + 2 * D by ring, slab_append', List.append_assoc,
          show 2 * D * (a + j) = 2 * D * a + 2 * D * j by ring])
      (fun j => GridD.isWindow_of_gridD hL0 (GridDBrick.isGridDWindow_period hσ (a + j)))
      (Good := RestGood J Cs.length N) N (fun _ _ hG => hG.1) (hblocks 0) hstep hG
  -- the layers `Cs`
  have hv0 : (0 : ℝ) ≤ (1 - 1 / 40) ^ N := pow_nonneg (by norm_num) _
  refine (le_of_reads hK (by linarith only [hc]) hc1 hP
    (b := Real.exp ((1 - 1 / (1600 * Λ)) ^ N * (Λ * Z) + 1 / 20 * (1 - 1 / 40) ^ N * Z)) fun P' hr => ?_).trans
      (Real.exp_le_exp.2 ?_)
  · have hG : RestGood J Cs.length N (2 * N) P' := by
      refine ⟨validP_of_reads hP hr, ?_⟩
      have h1 := flatOff_of_reads hC hP hJ hr
      rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      exact h1
    refine (hmain P' hG).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left (hblocks _ P' hG) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hv0)
    linarith only [h1]
  · have h1 : 1 / (1600 * Λ) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hΛ]
    have h2 : (1 - 1 / 40 : ℝ) ^ N ≤ (1 - 1 / (1600 * Λ)) ^ N :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) _
    have h3 : restLoss D Λ N Cs.length * J.card = (1 + Λ) * (1 - 1 / (1600 * Λ)) ^ N * Z := by
      rw [hZ, restLoss]
      ring
    rw [h3]
    clear hmain hstep hblocks h3
    generalize (1 - 1 / (1600 * Λ)) ^ N = u at *
    generalize (1 - 1 / 40 : ℝ) ^ N = v at *
    have h4 := mul_le_mul_of_nonneg_right h2 hZ0
    have h5 := mul_nonneg hv0 hZ0
    linarith only [h4, h5]

/-- **The last phase.** The word is `w₀`, then `2 N` periods, then the layers `Cs`. -/
theorem rest_le {k t : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (ht : t ≤ k)
    {Y : Matrix (PReg (L ^ D) q t 0 × (Fin t → Reg (L ^ D) q)) (PReg (L ^ D) q t 0 × (Fin t → Reg (L ^ D) q)) ℂ}
    (hY : Y.PosSemidef) {Λ : ℝ} (hΛ1 : 1 ≤ Λ)
    (hΛ : (34 + 4 * (Real.log q / Real.log 2)) * (k * Real.log (2 * k)) ≤ Λ) (w₀ : List (Edge (L ^ D))) (N a : ℕ)
    {Cs : List (List (Edge (L ^ D)))} (hC : ∀ c ∈ Cs, IsLayer c) {P : List (Finset (Fin (L ^ D)))} (hP : ValidP P)
    {J : Finset (Fin (L ^ D))} (hJ : FlatOff P J) :
    procK t _ Y ((w₀ ++ slab L D σ (2 * D * a) (2 * D * (2 * N))) ++ Cs.flatten) P ≤
      hsN (haarCE t 0 _ Y) * Real.exp (restLoss D Λ N Cs.length * J.card) := by
  have hn : 1 ≤ L ^ D := Nat.succ_le_of_lt (pow_pos (by omega : 0 < L) D)
  have hidx := fun (l : List (Edge (L ^ D))) (P : List (Finset (Fin (L ^ D)))) (hP : ValidP P) =>
    procK_le_exp hq hk hn ht hY l hP
  rcases (hsN_nonneg (haarCE t 0 (Fin t → Reg (L ^ D) q) Y)).eq_or_lt with h0 | h0
  · have h := hidx ((w₀ ++ slab L D σ (2 * D * a) (2 * D * (2 * N))) ++ Cs.flatten) P hP
    rw [← h0, mul_zero] at h
    rw [← h0, zero_mul]
    exact h
  · have hf := mergeLoss_le hq
    have hidx' : ∀ (l : List (Edge (L ^ D))) (P : List (Finset (Fin (L ^ D)))), ValidP P →
        (hsN (haarCE t 0 (Fin t → Reg (L ^ D) q) Y))⁻¹ * procK t (Fin t → Reg (L ^ D) q) Y l P ≤
          Real.exp (Λ * (nBlocks P - 1)) := fun l P hP => by
      rw [inv_mul_le_iff₀ h0, mul_comm]
      refine (hidx l P hP).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h0.le)
      have h1 : (1 : ℝ) ≤ nBlocks P := by exact_mod_cast hP.one_le_nBlocks hn
      exact mul_le_mul_of_nonneg_right hΛ (sub_nonneg.2 h1)
    have h := rest_le_aux
      ((mergeRecursionBound (L ^ D) q t (Fin t → Reg (L ^ D) q) Y hq).const_mul (inv_nonneg.2 h0.le))
      (by linarith only [hf]) (by linarith only [mergeLoss_nonneg q]) hL hσ hΛ1 hidx' w₀ N a hC hP hJ
    rwa [inv_mul_le_iff₀ h0] at h

end StrongKDesign.GridK

end
