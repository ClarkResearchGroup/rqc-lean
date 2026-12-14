import Mathlib

/-!
# I.i.d. words over a finite alphabet

Finite-sum calculus for words `ω : Fin T → α` whose letters are i.i.d. with law `π : α → ℝ`
(`π ≥ 0`, `∑ π = 1`). Expectations are finite sums with product weights, as in `schedWeight`.

* `wordW π ω = ∏ t, π (ω t)`, `wordEx π T F = ∑ ω, wordW π ω * F ω`, `wordProb π T S` (indicator of a set).
* Generic sums over product weights: `sum_pi_prod_eq_one`, `sum_prod_comp_injective` (coordinates outside the
  image of an injective map sum out, dependent alphabets), `sum_prod_mul_comp_sumElim` (functions of disjoint
  coordinate sets are independent).
* Basics: `wordEx_const`, `wordEx_add`, `wordEx_sub`, `wordEx_const_mul`, `wordEx_sum`, `wordEx_mono`,
  `wordEx_nonneg`, `wordProb_nonneg`, `wordProb_le_one`, `wordProb_union_le`, `wordProb_biUnion_le`,
  `wordProb_compl`, `wordEx_comp_injective`, `wordEx_init` (a function of the first `T` letters of a word of
  length `T + m`), `wordEx_prod` (product functions).
* Markov property: `wordEx_succ` (first letter), `wordEx_append` (concatenation).
* Strong Markov property: `wordEx_mul_of_dep` (independence of a function of a coordinate set and a function of
  other coordinates) and `wordEx_stopping` (restart at a stopping index `τ`).
* First of two kinds: `wordProb_avoid`, `wordProb_avoid_union` (`(1 - a - b) ^ T`) and `wordProb_firstIn`
  (`a / (a + b) * (1 - (1 - a - b) ^ T)`).
* Interleaving: `ilv c γ` fills the class pattern `c : Fin L → ι` with the per-class words `γ i`;
  `sum_ilv`: drawing `c` i.i.d. with law `ρ` and each `γ i` i.i.d. with law `σ i` gives the i.i.d. word with
  the mixture law `ρ i * σ i x`. `ilv_fst` (the pattern of `ilv c γ` is `c`) and `ilvCount_lt_of_lt`,
  `ilvCount_lt_classCount`, `exists_ilv_eq` (the class-`i` letters of `ilv c γ`, in order, are
  `γ i 0, …, γ i (n_i - 1)` with `n_i = classCount c i`).
-/

open Finset

noncomputable section

namespace Rqc

/-! ## Sums over product weights -/

section Pi

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- Product weights with total mass one in each coordinate have total mass one. -/
theorem sum_pi_prod_eq_one [DecidableEq κ'] {β : κ' → Type*} [∀ p, Fintype (β p)] (w : ∀ p, β p → ℝ)
    (hw : ∀ p, ∑ x, w p x = 1) : ∑ γ : (∀ p, β p), ∏ p, w p (γ p) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [hw]

/-- **Marginal.** For an injective `e : κ → κ'`, the coordinates of `γ : ∀ p, β p` outside the image of `e`
sum out: a function of `γ ∘ e` has the same expectation under the product weights on `κ'` as under those on
`κ`. -/
theorem sum_prod_comp_injective [DecidableEq κ] [DecidableEq κ'] {β : κ' → Type*} [∀ p, Fintype (β p)]
    (w : ∀ p, β p → ℝ) (hw : ∀ p, ∑ x, w p x = 1) {e : κ → κ'} (he : Function.Injective e)
    (F : (∀ k, β (e k)) → ℝ) :
    ∑ γ : (∀ p, β p), (∏ p, w p (γ p)) * F (fun k => γ (e k)) =
      ∑ η : (∀ k, β (e k)), (∏ k, w (e k) (η k)) * F η := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : κ' → Prop, P = fun p => p ∈ Set.range e := ⟨_, rfl⟩
  have hmem : ∀ k, P (e k) := fun k => hP ▸ Set.mem_range_self k
  let E := Equiv.piEquivPiSubtypeProd P β
  have hE : ∀ (δ : ∀ q : Subtype P, β q) (δ' : ∀ q : {p // ¬ P p}, β q) (p : κ'),
      E.symm (δ, δ') p = if h : P p then δ ⟨p, h⟩ else δ' ⟨p, h⟩ := fun _ _ _ => rfl
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ δ δ', (∏ p, w p (E.symm (δ, δ') p)) * F (fun k => E.symm (δ, δ') (e k)) =
      ((∏ q : Subtype P, w q (δ q)) * F (fun k => δ ⟨e k, hmem k⟩)) *
        ∏ q : {p // ¬ P p}, w q (δ' q) := by
    intro δ δ'
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    have ha : ∀ q : Subtype P, w q (E.symm (δ, δ') q) = w q (δ q) := fun q => by
      rw [hE, dite_eq_left q.2]
    have hb : ∀ q : {p // ¬ P p}, w q (E.symm (δ, δ') q) = w q (δ' q) := fun q => by
      rw [hE, dite_eq_right q.2]
    have hc : (fun k => E.symm (δ, δ') (e k)) = fun k => δ ⟨e k, hmem k⟩ := by
      funext k
      rw [hE, dite_eq_left (hmem k)]
    simp only [ha, hb, hc]
    ring
  have h2 : ∀ δ, ∑ δ', (∏ p, w p (E.symm (δ, δ') p)) * F (fun k => E.symm (δ, δ') (e k)) =
      (∏ q : Subtype P, w q (δ q)) * F (fun k => δ ⟨e k, hmem k⟩) := by
    intro δ
    rw [Finset.sum_congr rfl fun δ' _ => h1 δ δ', ← Finset.mul_sum,
      sum_pi_prod_eq_one (fun q : {p // ¬ P p} => w q) (fun q => hw q), mul_one]
  rw [Finset.sum_congr rfl fun δ _ => h2 δ]
  let eI : κ ≃ Subtype P :=
    (Equiv.ofInjective e he).trans (Equiv.subtypeEquivRight fun p => by rw [hP])
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun q : Subtype P => β q.1) eI).symm _ _ fun δ => ?_
  refine congrArg₂ (· * ·) ?_ rfl
  exact (Fintype.prod_equiv eI (fun k => w (e k) (δ (eI k))) (fun q => w q (δ q)) fun _ => rfl).symm

/-- **Independence.** Functions of two disjoint sets of coordinates (the images of `e₁`, `e₂`) are
independent under i.i.d. product weights. -/
theorem sum_prod_mul_comp_sumElim {α κ₁ κ₂ : Type*} [Fintype α] [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁]
    [DecidableEq κ₂] [DecidableEq κ']
    (w : α → ℝ) (hw : ∑ x, w x = 1) {e₁ : κ₁ → κ'} {e₂ : κ₂ → κ'}
    (he : Function.Injective (Sum.elim e₁ e₂)) (H : (κ₁ → α) → ℝ) (G : (κ₂ → α) → ℝ) :
    ∑ ω : κ' → α, (∏ p, w (ω p)) * (H (fun k => ω (e₁ k)) * G (fun k => ω (e₂ k))) =
      (∑ η : κ₁ → α, (∏ k, w (η k)) * H η) * ∑ η : κ₂ → α, (∏ k, w (η k)) * G η := by
  have h := sum_prod_comp_injective (β := fun _ => α) (fun _ => w) (fun _ => hw) he
    (fun η => H (fun k => η (Sum.inl k)) * G (fun k => η (Sum.inr k)))
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [h, ← (Equiv.sumArrowEquivProdArrow κ₁ κ₂ α).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ => ?_
  have hs : (Equiv.sumArrowEquivProdArrow κ₁ κ₂ α).symm (η₁, η₂) = Sum.elim η₁ η₂ := rfl
  simp only [hs, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

end Pi

/-! ## Words -/

variable {α : Type*} [Fintype α]

/-- The weight `∏ t, π (ω t)` of a word under the i.i.d. law `π`. -/
def wordW (π : α → ℝ) {T : ℕ} (ω : Fin T → α) : ℝ := ∏ t, π (ω t)

/-- Expectation of `F` over i.i.d. words of length `T` with letter law `π`. -/
def wordEx (π : α → ℝ) (T : ℕ) (F : (Fin T → α) → ℝ) : ℝ := ∑ ω : Fin T → α, wordW π ω * F ω

/-- Probability of a set of words of length `T`. -/
def wordProb (π : α → ℝ) (T : ℕ) (S : Set (Fin T → α)) : ℝ := wordEx π T (S.indicator fun _ => 1)

variable {π : α → ℝ}

omit [Fintype α] in
theorem wordW_nonneg (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ} (ω : Fin T → α) : 0 ≤ wordW π ω :=
  prod_nonneg fun t _ => hπ0 (ω t)

theorem sum_wordW (hπ1 : ∑ x, π x = 1) (T : ℕ) : ∑ ω : Fin T → α, wordW π ω = 1 :=
  sum_pi_prod_eq_one (κ' := Fin T) (β := fun _ => α) (fun _ => π) (fun _ => hπ1)

theorem wordEx_const (hπ1 : ∑ x, π x = 1) (T : ℕ) (c : ℝ) : wordEx π T (fun _ => c) = c := by
  unfold wordEx
  rw [← sum_mul, sum_wordW hπ1, one_mul]

theorem wordEx_add (π : α → ℝ) (T : ℕ) (F G : (Fin T → α) → ℝ) :
    wordEx π T (fun ω => F ω + G ω) = wordEx π T F + wordEx π T G := by
  simp only [wordEx, mul_add, sum_add_distrib]

theorem wordEx_sub (π : α → ℝ) (T : ℕ) (F G : (Fin T → α) → ℝ) :
    wordEx π T (fun ω => F ω - G ω) = wordEx π T F - wordEx π T G := by
  simp only [wordEx, mul_sub, sum_sub_distrib]

theorem wordEx_const_mul (π : α → ℝ) (T : ℕ) (c : ℝ) (F : (Fin T → α) → ℝ) :
    wordEx π T (fun ω => c * F ω) = c * wordEx π T F := by
  unfold wordEx
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => by ring

theorem wordEx_sum {ι : Type*} (π : α → ℝ) (T : ℕ) (s : Finset ι) (F : ι → (Fin T → α) → ℝ) :
    wordEx π T (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, wordEx π T (F i) := by
  unfold wordEx
  simp_rw [mul_sum]
  exact sum_comm

theorem wordEx_mono (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ} {F G : (Fin T → α) → ℝ} (h : ∀ ω, F ω ≤ G ω) :
    wordEx π T F ≤ wordEx π T G :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (wordW_nonneg hπ0 ω)

theorem wordEx_nonneg (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ} {F : (Fin T → α) → ℝ} (h : ∀ ω, 0 ≤ F ω) :
    0 ≤ wordEx π T F :=
  sum_nonneg fun ω _ => mul_nonneg (wordW_nonneg hπ0 ω) (h ω)

theorem wordProb_nonneg (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ} (S : Set (Fin T → α)) : 0 ≤ wordProb π T S :=
  wordEx_nonneg hπ0 fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω

theorem wordProb_le_one (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) {T : ℕ} (S : Set (Fin T → α)) :
    wordProb π T S ≤ 1 := by
  calc wordProb π T S ≤ wordEx π T (fun _ => 1) :=
        wordEx_mono hπ0 fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω
    _ = 1 := wordEx_const hπ1 T 1

theorem wordProb_union_le (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ} (S S' : Set (Fin T → α)) :
    wordProb π T (S ∪ S') ≤ wordProb π T S + wordProb π T S' := by
  classical
  unfold wordProb
  rw [← wordEx_add]
  refine wordEx_mono hπ0 fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_union]
  split_ifs <;> first | (exfalso; tauto) | norm_num

theorem wordProb_biUnion_le (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ} {ι : Type*} (s : Finset ι)
    (S : ι → Set (Fin T → α)) :
    wordProb π T (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, wordProb π T (S i) := by
  classical
  unfold wordProb
  rw [← wordEx_sum]
  refine wordEx_mono hπ0 fun ω => ?_
  have hnn : ∀ i ∈ s, 0 ≤ (S i).indicator (fun _ => (1 : ℝ)) ω :=
    fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  by_cases h : ω ∈ ⋃ i ∈ s, S i
  · obtain ⟨i, hi, hω⟩ : ∃ i ∈ s, ω ∈ S i := by simpa using h
    rw [Set.indicator_of_mem h]
    calc (1 : ℝ) = (S i).indicator (fun _ => (1 : ℝ)) ω := (Set.indicator_of_mem hω (fun _ => (1 : ℝ))).symm
      _ ≤ _ := single_le_sum hnn hi
  · rw [Set.indicator_of_notMem h]
    exact sum_nonneg hnn

theorem wordProb_compl (hπ1 : ∑ x, π x = 1) {T : ℕ} (S : Set (Fin T → α)) :
    wordProb π T Sᶜ = 1 - wordProb π T S := by
  unfold wordProb
  rw [← wordEx_const hπ1 T 1, ← wordEx_sub, wordEx_const hπ1 T 1]
  congr 1
  funext ω
  by_cases h : ω ∈ S <;> simp [h]

/-- A function of the letters at the positions `e j` (with `e` injective). -/
theorem wordEx_comp_injective (hπ1 : ∑ x, π x = 1) {n N : ℕ} {e : Fin n → Fin N}
    (he : Function.Injective e) (F : (Fin n → α) → ℝ) :
    wordEx π N (fun ω => F (fun j => ω (e j))) = wordEx π n F :=
  sum_prod_comp_injective (β := fun _ => α) (fun _ => π) (fun _ => hπ1) he F

/-- The first `T` letters of a word of length `T + m`. -/
def wordInit {T m : ℕ} (ω : Fin (T + m) → α) : Fin T → α := fun t => ω (Fin.castAdd m t)

/-- A function of the first `T` letters of a word of length `T + m`. -/
theorem wordEx_init (hπ1 : ∑ x, π x = 1) (T m : ℕ) (F : (Fin T → α) → ℝ) :
    wordEx π (T + m) (fun ω => F (wordInit ω)) = wordEx π T F :=
  wordEx_comp_injective hπ1 (Fin.castAdd_injective T m) F

/-- Expectation of a product function. -/
theorem wordEx_prod (π : α → ℝ) (T : ℕ) (g : Fin T → α → ℝ) :
    wordEx π T (fun ω => ∏ t, g t (ω t)) = ∏ t, ∑ x, π x * g t x := by
  classical
  rw [Fintype.prod_sum]
  unfold wordEx wordW
  simp_rw [← Finset.prod_mul_distrib]

/-! ## Markov property -/

/-- Conditioning on the first letter. -/
theorem wordEx_succ (π : α → ℝ) (T : ℕ) (F : (Fin (T + 1) → α) → ℝ) :
    wordEx π (T + 1) F = ∑ x, π x * wordEx π T (fun ω => F (Fin.cons x ω)) := by
  unfold wordEx
  rw [← (Fin.consEquiv fun _ : Fin (T + 1) => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  have hc : (Fin.consEquiv fun _ : Fin (T + 1) => α) (x, ω) = Fin.cons x ω := rfl
  rw [hc]
  simp only [wordW, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- **Concatenation.** The first `T` and the last `T'` letters are independent i.i.d. words. -/
theorem wordEx_append (π : α → ℝ) (T T' : ℕ) (F : (Fin (T + T') → α) → ℝ) :
    wordEx π (T + T') F = wordEx π T (fun ω => wordEx π T' (fun ω' => F (Fin.append ω ω'))) := by
  unfold wordEx
  rw [← (Fin.appendEquiv (α := α) T T').sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ω' _ => ?_
  have hc : Fin.appendEquiv T T' (ω, ω') = Fin.append ω ω' := rfl
  rw [hc]
  simp only [wordW, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

/-! ## Strong Markov property -/

/-- **Independence of disjoint coordinates.** If `H` depends only on the letters at positions in `A` and the
injective `e` avoids `A`, then `H` and a function of the letters at positions `e j` are independent. -/
theorem wordEx_mul_of_dep (hπ1 : ∑ x, π x = 1) {N m : ℕ} (A : Set (Fin N)) (H : (Fin N → α) → ℝ)
    (hH : ∀ ω ω', (∀ i ∈ A, ω i = ω' i) → H ω = H ω') {e : Fin m → Fin N}
    (he : Function.Injective e) (heA : ∀ j, e j ∉ A) (G : (Fin m → α) → ℝ) :
    wordEx π N (fun ω => H ω * G (fun j => ω (e j))) = wordEx π N H * wordEx π m G := by
  classical
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hπ1
  let x₀ : α := Classical.arbitrary α
  let H' : (A → α) → ℝ := fun η => H (fun i => if h : i ∈ A then η ⟨i, h⟩ else x₀)
  have hHH : ∀ ω, H ω = H' (fun a => ω a.1) := fun ω => hH _ _ fun i hi => by simp [hi]
  have h1 : wordEx π N (fun ω => H ω * G (fun j => ω (e j))) =
      wordEx π N (fun ω => H' (fun a => ω a.1) * G (fun j => ω (e j))) := by
    congr 1
    funext ω
    rw [hHH ω]
  have h2 : wordEx π N H = wordEx π N (fun ω => H' (fun a => ω a.1)) := by
    congr 1
    funext ω
    exact hHH ω
  have hinj : Function.Injective (Sum.elim (Subtype.val : A → Fin N) e) :=
    Subtype.val_injective.sumElim he fun a j h => heA j (h ▸ a.2)
  rw [h1, h2]
  unfold wordEx wordW
  rw [sum_prod_mul_comp_sumElim π hπ1 hinj H' G,
    sum_prod_comp_injective (β := fun _ => α) (fun _ => π) (fun _ => hπ1) Subtype.val_injective H']

/-- Positions `k, k + 1, …, k + m - 1` of a word of length `T + m`, for `k ≤ T`. -/
def winIdx {T m : ℕ} (k : ℕ) (hk : k ≤ T) (j : Fin m) : Fin (T + m) := ⟨k + j, by omega⟩

theorem winIdx_injective {T m : ℕ} (k : ℕ) (hk : k ≤ T) : Function.Injective (winIdx (m := m) k hk) :=
  fun j j' h => Fin.ext (by simpa [winIdx] using h)

/-- The `m` letters of `ω` starting at position `k ≤ T`. -/
def wordWindow {T m : ℕ} (k : ℕ) (hk : k ≤ T) (ω : Fin (T + m) → α) : Fin m → α :=
  fun j => ω (winIdx k hk j)

/-- **Strong Markov property.** Let `τ` be a stopping index on words of length `T` (`τ ω ≤ T`, and whether
`τ ω = k` is decided by the first `k` letters) and let `F` depend only on the first `τ ω` letters. On words
of length `T + m`, `F` of the first `T` letters and `G` of the `m` letters after position `τ` are
independent, and the latter are an i.i.d. word of length `m`. -/
theorem wordEx_stopping (hπ1 : ∑ x, π x = 1) {T m : ℕ} (τ : (Fin T → α) → ℕ) (hτT : ∀ ω, τ ω ≤ T)
    (hτ : ∀ ω ω', (∀ t : Fin T, (t : ℕ) < τ ω → ω t = ω' t) → τ ω' = τ ω)
    (F : (Fin T → α) → ℝ) (hF : ∀ ω ω', (∀ t : Fin T, (t : ℕ) < τ ω → ω t = ω' t) → F ω' = F ω)
    (G : (Fin m → α) → ℝ) :
    wordEx π (T + m) (fun ω => F (wordInit ω) * G (wordWindow (τ (wordInit ω)) (hτT _) ω)) =
      wordEx π T F * wordEx π m G := by
  classical
  let H : Fin (T + 1) → (Fin (T + m) → α) → ℝ :=
    fun k ω => if τ (wordInit ω) = k then F (wordInit ω) else 0
  have hHsum : ∀ ω, ∑ k : Fin (T + 1), H k ω = F (wordInit ω) := by
    intro ω
    rw [Finset.sum_eq_single ⟨τ (wordInit ω), Nat.lt_succ_of_le (hτT _)⟩]
    · simp [H]
    · intro k _ hk
      have : τ (wordInit ω) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [H, this]
    · simp
  have hsplit : ∀ ω : Fin (T + m) → α,
      F (wordInit ω) * G (wordWindow (τ (wordInit ω)) (hτT _) ω) =
        ∑ k : Fin (T + 1), H k ω * G (wordWindow k (Nat.lt_succ_iff.mp k.2) ω) := by
    intro ω
    rw [Finset.sum_eq_single ⟨τ (wordInit ω), Nat.lt_succ_of_le (hτT _)⟩]
    · simp [H]
    · intro k _ hk
      have : τ (wordInit ω) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [H, this]
    · simp
  have hk : ∀ k : Fin (T + 1),
      wordEx π (T + m) (fun ω => H k ω * G (wordWindow k (Nat.lt_succ_iff.mp k.2) ω)) =
        wordEx π (T + m) (H k) * wordEx π m G := by
    intro k
    refine wordEx_mul_of_dep hπ1 {i | (i : ℕ) < k} (H k) ?_ (winIdx_injective _ _) ?_ G
    · intro ω ω' hω
      have hinit : ∀ t : Fin T, (t : ℕ) < k → wordInit ω t = wordInit ω' t := fun t ht => hω _ ht
      simp only [H]
      by_cases h : τ (wordInit ω) = k
      · have hag : ∀ t : Fin T, (t : ℕ) < τ (wordInit ω) → wordInit ω t = wordInit ω' t :=
          fun t ht => hinit t (lt_of_lt_of_eq ht h)
        have h' : τ (wordInit ω') = k := (hτ _ _ hag).trans h
        rw [ite_eq_left h, ite_eq_left h', hF _ _ hag]
      · have h' : τ (wordInit ω') ≠ k := fun h' =>
          h ((hτ _ _ fun t ht => (hinit t (lt_of_lt_of_eq ht h')).symm).trans h')
        rw [ite_eq_right h, ite_eq_right h']
    · intro j
      simp [winIdx]
  calc wordEx π (T + m) (fun ω => F (wordInit ω) * G (wordWindow (τ (wordInit ω)) (hτT _) ω))
      = wordEx π (T + m)
          (fun ω => ∑ k : Fin (T + 1), H k ω * G (wordWindow k (Nat.lt_succ_iff.mp k.2) ω)) := by
        congr 1
        funext ω
        exact hsplit ω
    _ = ∑ k : Fin (T + 1), wordEx π (T + m) (H k) * wordEx π m G := by
        rw [wordEx_sum]
        exact sum_congr rfl fun k _ => hk k
    _ = wordEx π (T + m) (fun ω => F (wordInit ω)) * wordEx π m G := by
        rw [← sum_mul, ← wordEx_sum]
        congr 2
        funext ω
        exact hHsum ω
    _ = wordEx π T F * wordEx π m G := by rw [wordEx_init hπ1]

/-! ## Which of two kinds of letter comes first -/

section FirstIn

variable [DecidableEq α]

/-- Probability that no letter of a word lies in `C`. -/
theorem wordProb_avoid (hπ1 : ∑ x, π x = 1) (C : Finset α) (T : ℕ) :
    wordProb π T {ω | ∀ t, ω t ∉ C} = (1 - ∑ x ∈ C, π x) ^ T := by
  have hind : ({ω | ∀ t, ω t ∉ C} : Set (Fin T → α)).indicator (fun _ => (1 : ℝ)) =
      fun ω => ∏ t, (if ω t ∈ C then (0 : ℝ) else 1) := by
    funext ω
    by_cases h : ∀ t, ω t ∉ C
    · rw [Set.indicator_of_mem (show ω ∈ {ω : Fin T → α | ∀ t, ω t ∉ C} from h)]
      simp [h]
    · simp only [not_forall, not_not] at h
      obtain ⟨t, ht⟩ := h
      rw [Set.indicator_apply, ite_eq_right (fun h' => h' t ht)]
      exact (Finset.prod_eq_zero (f := fun t => if ω t ∈ C then (0 : ℝ) else 1) (mem_univ t)
        (by simp [ht])).symm
  have hp := wordEx_prod π T (fun _ y => if y ∈ C then (0 : ℝ) else 1)
  rw [wordProb, hind, hp, Fin.prod_const]
  congr 1
  have : ∀ x, π x * (if x ∈ C then (0 : ℝ) else 1) = π x - (if x ∈ C then π x else 0) := by
    intro x
    split_ifs <;> ring
  rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, sum_ite_mem, univ_inter, hπ1]

/-- Probability that no letter lies in `A ∪ B`, for disjoint `A`, `B`. -/
theorem wordProb_avoid_union (hπ1 : ∑ x, π x = 1) {A B : Finset α} (hAB : Disjoint A B) (T : ℕ) :
    wordProb π T {ω | ∀ t, ω t ∉ A ∪ B} = (1 - ∑ x ∈ A, π x - ∑ x ∈ B, π x) ^ T := by
  rw [wordProb_avoid hπ1, sum_union hAB, sub_add_eq_sub_sub]

/-- Words with a letter in `A ∪ B` whose first such letter lies in `A`. -/
def firstIn (A B : Finset α) (T : ℕ) : Set (Fin T → α) :=
  {ω | ∃ t, ω t ∈ A ∧ ∀ s, s < t → ω s ∉ A ∪ B}

omit [Fintype α] in
theorem mem_firstIn_cons {A B : Finset α} {T : ℕ} (x : α) (ω : Fin T → α) :
    (Fin.cons x ω : Fin (T + 1) → α) ∈ firstIn A B (T + 1) ↔
      x ∈ A ∨ (x ∉ A ∧ x ∉ B ∧ ω ∈ firstIn A B T) := by
  simp only [firstIn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, hs⟩
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · right
      obtain rfl | ⟨t', rfl⟩ := Fin.eq_zero_or_eq_succ t
      · simp only [Fin.cons_zero] at ht
        exact absurd ht hx
      · have h0 := hs 0 (Fin.succ_pos t')
        simp only [Fin.cons_zero, mem_union, not_or] at h0
        refine ⟨hx, h0.2, t', by simpa using ht, fun s hs' => ?_⟩
        simpa using hs s.succ (Fin.succ_lt_succ_iff.mpr hs')
  · rintro (hx | ⟨hxA, hxB, t', ht, hs⟩)
    · exact ⟨0, by simpa using hx, fun s hs => absurd hs (by simp)⟩
    · refine ⟨t'.succ, by simpa using ht, fun s hs' => ?_⟩
      obtain rfl | ⟨s', rfl⟩ := Fin.eq_zero_or_eq_succ s
      · simp [hxA, hxB]
      · simpa using hs s' (Fin.succ_lt_succ_iff.mp hs')

omit [Fintype α] in
theorem indicator_firstIn_cons {A B : Finset α} {T : ℕ} (x : α) (ω : Fin T → α) :
    (firstIn A B (T + 1)).indicator (fun _ => (1 : ℝ)) (Fin.cons x ω) =
      if x ∈ A then 1 else if x ∈ B then 0 else (firstIn A B T).indicator (fun _ => (1 : ℝ)) ω := by
  by_cases hA : x ∈ A
  · rw [Set.indicator_of_mem ((mem_firstIn_cons x ω).2 (Or.inl hA)), ite_eq_left hA]
  · by_cases hB : x ∈ B
    · have hn : (Fin.cons x ω : Fin (T + 1) → α) ∉ firstIn A B (T + 1) := fun h => by
        rcases (mem_firstIn_cons x ω).1 h with h | ⟨_, h, _⟩
        · exact hA h
        · exact h hB
      rw [Set.indicator_of_notMem hn, ite_eq_right hA, ite_eq_left hB]
    · rw [ite_eq_right hA, ite_eq_right hB]
      by_cases h : ω ∈ firstIn A B T
      · rw [Set.indicator_of_mem h,
          Set.indicator_of_mem ((mem_firstIn_cons x ω).2 (Or.inr ⟨hA, hB, h⟩))]
      · have hn : (Fin.cons x ω : Fin (T + 1) → α) ∉ firstIn A B (T + 1) := fun h' => by
          rcases (mem_firstIn_cons x ω).1 h' with h' | ⟨_, _, h'⟩
          · exact hA h'
          · exact h h'
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hn]

/-- **First of two kinds.** For disjoint `A`, `B` with masses `a`, `b`, `a + b > 0`, the probability that a
word of length `T` has a letter in `A ∪ B` and the first such letter is in `A` is
`a / (a + b) * (1 - (1 - a - b) ^ T)`. -/
theorem wordProb_firstIn (hπ1 : ∑ x, π x = 1) {A B : Finset α} (hAB : Disjoint A B)
    (hab : 0 < ∑ x ∈ A, π x + ∑ x ∈ B, π x) (T : ℕ) :
    wordProb π T (firstIn A B T) = (∑ x ∈ A, π x) / (∑ x ∈ A, π x + ∑ x ∈ B, π x) *
      (1 - (1 - ∑ x ∈ A, π x - ∑ x ∈ B, π x) ^ T) := by
  set a := ∑ x ∈ A, π x with ha
  set b := ∑ x ∈ B, π x with hb
  induction T with
  | zero =>
    have h0 : (firstIn A B 0).indicator (fun _ => (1 : ℝ)) = fun _ => 0 := by
      funext ω
      exact Set.indicator_of_notMem (fun h => by obtain ⟨t, _⟩ := h; exact t.elim0) _
    rw [wordProb, h0, wordEx_const hπ1]
    simp
  | succ T ih =>
    set p := wordProb π T (firstIn A B T) with hp
    have hstep : ∀ x, wordEx π T (fun ω => (firstIn A B (T + 1)).indicator (fun _ => (1 : ℝ))
        (Fin.cons x ω)) = if x ∈ A then 1 else if x ∈ B then 0 else p := by
      intro x
      simp_rw [indicator_firstIn_cons]
      by_cases hA : x ∈ A
      · simp [hA, wordEx_const hπ1]
      · by_cases hB : x ∈ B
        · simp [hA, hB, wordEx_const hπ1]
        · simp [hA, hB, hp, wordProb]
    have hpt : ∀ x, π x * (if x ∈ A then 1 else if x ∈ B then 0 else p) =
        (if x ∈ A then π x else 0) +
          p * (π x - (if x ∈ A then π x else 0) - (if x ∈ B then π x else 0)) := by
      intro x
      by_cases hA : x ∈ A
      · have hB : x ∉ B := Finset.disjoint_left.mp hAB hA
        simp only [ite_eq_left hA, ite_eq_right hB]
        ring
      · by_cases hB : x ∈ B
        · simp only [ite_eq_right hA, ite_eq_left hB]
          ring
        · simp only [ite_eq_right hA, ite_eq_right hB]
          ring
    rw [wordProb, wordEx_succ, sum_congr rfl fun x _ => by rw [hstep x], sum_congr rfl fun x _ => hpt x,
      sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_ite_mem, sum_ite_mem, univ_inter,
      univ_inter, hπ1, ih, pow_succ]
    have hne : a + b ≠ 0 := hab.ne'
    field_simp
    ring

end FirstIn

/-! ## Interleaving per-class words -/

section Interleave

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]

/-- Number of positions `s < t` of class `i` in the pattern `c`. -/
def ilvCount {L : ℕ} (c : Fin L → ι) (i : ι) (t : Fin L) : ℕ := #{s : Fin L | s < t ∧ c s = i}

/-- Number of positions of class `i` in the pattern `c`. -/
def classCount {L : ℕ} (c : Fin L → ι) (i : ι) : ℕ := #{t : Fin L | c t = i}

omit [Fintype ι] in
theorem ilvCount_le {L : ℕ} (c : Fin L → ι) (i : ι) (t : Fin L) : ilvCount c i t ≤ t := by
  unfold ilvCount
  calc #{s : Fin L | s < t ∧ c s = i} ≤ #(Iio t) := card_le_card fun s hs => by
          simp only [mem_filter, mem_univ, true_and] at hs
          exact mem_Iio.mpr hs.1
    _ = t := Fin.card_Iio t

omit [Fintype ι] in
/-- Within one class the counter is strictly increasing. -/
theorem ilvCount_lt_of_lt {L : ℕ} (c : Fin L → ι) (i : ι) {t t' : Fin L} (h : t < t') (hc : c t = i) :
    ilvCount c i t < ilvCount c i t' := by
  unfold ilvCount
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t, by simp [h, hc], by simp⟩
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨hs.1.trans h, hs.2⟩

omit [Fintype ι] in
theorem ilvCount_lt_classCount {L : ℕ} (c : Fin L → ι) {i : ι} {t : Fin L} (hc : c t = i) :
    ilvCount c i t < classCount c i := by
  unfold ilvCount classCount
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t, by simp [hc], by simp⟩
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact hs.2

omit [Fintype ι] in
theorem eq_of_ilvCount_eq {L : ℕ} (c : Fin L → ι) {i : ι} {t t' : Fin L} (hc : c t = i) (hc' : c t' = i)
    (h : ilvCount c i t = ilvCount c i t') : t = t' := by
  rcases lt_trichotomy t t' with h3 | h3 | h3
  · exact absurd h (ilvCount_lt_of_lt c i h3 hc).ne
  · exact h3
  · exact absurd h (ilvCount_lt_of_lt c i h3 hc').ne'

omit [Fintype ι] in
/-- Every index below `classCount c i` is the counter of exactly one class-`i` position. -/
theorem exists_ilvCount_eq {L : ℕ} (c : Fin L → ι) (i : ι) {k : ℕ} (hk : k < classCount c i) :
    ∃ t, c t = i ∧ ilvCount c i t = k := by
  have h := Finset.surj_on_of_inj_on_of_card_le (s := univ.filter fun t => c t = i)
    (t := range (classCount c i)) (fun t _ => ilvCount c i t)
    (fun t ht => mem_range.mpr (ilvCount_lt_classCount c (by simpa using ht)))
    (fun t₁ t₂ h₁ h₂ h => eq_of_ilvCount_eq c (by simpa using h₁) (by simpa using h₂) h)
    (by simp [classCount]) k (mem_range.mpr hk)
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, by simpa using ht, rfl⟩

/-- The slot `⟨c t, k⟩` read at time `t`: class `c t`, `k` = number of earlier positions of the same class. -/
def ilvPos {L : ℕ} (c : Fin L → ι) (t : Fin L) : (_ : ι) × Fin L :=
  ⟨c t, ⟨ilvCount c (c t) t, lt_of_le_of_lt (ilvCount_le c (c t) t) t.2⟩⟩

omit [Fintype ι] in
theorem ilvPos_injective {L : ℕ} (c : Fin L → ι) : Function.Injective (ilvPos c) := by
  intro t t' h
  have h1 : c t = c t' := congrArg Sigma.fst h
  have h2 : ilvCount c (c t) t = ilvCount c (c t') t' :=
    congrArg (fun p : (_ : ι) × Fin L => (p.2 : ℕ)) h
  rw [← h1] at h2
  exact eq_of_ilvCount_eq c rfl h1.symm h2

/-- The interleaved word: its `t`-th letter is the next unused letter of the class-`c t` word. -/
def ilv {L : ℕ} (c : Fin L → ι) (γ : ∀ i, Fin L → β i) : Fin L → (Σ i, β i) :=
  fun t => ⟨c t, γ (c t) (ilvPos c t).2⟩

omit [Fintype ι] [∀ i, Fintype (β i)] in
/-- The class pattern of `ilv c γ` is `c`. -/
theorem ilv_fst {L : ℕ} (c : Fin L → ι) (γ : ∀ i, Fin L → β i) (t : Fin L) : (ilv c γ t).1 = c t := rfl

omit [Fintype ι] [∀ i, Fintype (β i)] in
theorem ilv_eq_of_class {L : ℕ} (c : Fin L → ι) (γ : ∀ i, Fin L → β i) {t : Fin L} {i : ι}
    (hc : c t = i) {k : Fin L} (hk : ilvCount c i t = k) : ilv c γ t = ⟨i, γ i k⟩ := by
  subst hc
  have : (ilvPos c t).2 = k := Fin.ext hk
  show (⟨c t, γ (c t) (ilvPos c t).2⟩ : Σ i, β i) = ⟨c t, γ (c t) k⟩
  rw [this]

omit [Fintype ι] [∀ i, Fintype (β i)] in
/-- **The class-`i` letters of `ilv c γ` are the prefix of `γ i` of length `classCount c i`, in order.** The
`k`-th of them (`k < classCount c i`) sits at the unique class-`i` position `t` with `k` earlier class-`i`
positions (`eq_of_ilvCount_eq`, `ilvCount_lt_of_lt`), and is `γ i k`. -/
theorem exists_ilv_eq {L : ℕ} (c : Fin L → ι) (γ : ∀ i, Fin L → β i) (i : ι) (k : Fin L)
    (hk : (k : ℕ) < classCount c i) : ∃ t, c t = i ∧ ilvCount c i t = k ∧ ilv c γ t = ⟨i, γ i k⟩ := by
  obtain ⟨t, hc, hk'⟩ := exists_ilvCount_eq c i hk
  exact ⟨t, hc, hk', ilv_eq_of_class c γ hc hk'⟩

/-- **Interleaving.** Draw the class pattern `c` i.i.d. with law `ρ` and, independently, each class word `γ i`
i.i.d. with law `σ i`. Then `ilv c γ` is the i.i.d. word with the mixture law `x ↦ ρ x.1 * σ x.1 x.2` (letters
of `γ i` beyond position `classCount c i` are unused and sum out). -/
theorem sum_ilv (ρ : ι → ℝ) (σ : ∀ i, β i → ℝ) (hσ1 : ∀ i, ∑ x, σ i x = 1) (L : ℕ)
    (F : (Fin L → Σ i, β i) → ℝ) :
    ∑ c : Fin L → ι, ∑ γ : (∀ i, Fin L → β i),
        (∏ t, ρ (c t)) * (∏ i, ∏ t, σ i (γ i t)) * F (ilv c γ) =
      wordEx (fun x : Σ i, β i => ρ x.1 * σ x.1 x.2) L F := by
  classical
  have hc : ∀ c : Fin L → ι, ∑ γ : (∀ i, Fin L → β i),
      (∏ t, ρ (c t)) * (∏ i, ∏ t, σ i (γ i t)) * F (ilv c γ) =
        (∏ t, ρ (c t)) * ∑ η : (∀ t, β (c t)), (∏ t, σ (c t) (η t)) * F (fun t => ⟨c t, η t⟩) := by
    intro c
    simp_rw [mul_assoc]
    rw [← mul_sum]
    congr 1
    calc ∑ γ : (∀ i, Fin L → β i), (∏ i, ∏ t, σ i (γ i t)) * F (ilv c γ)
        = ∑ γ' : (∀ p : (_ : ι) × Fin L, β p.1),
            (∏ i, ∏ t, σ i ((Equiv.piCurry fun (i : ι) (_ : Fin L) => β i) γ' i t)) *
              F (ilv c ((Equiv.piCurry fun (i : ι) (_ : Fin L) => β i) γ')) :=
          ((Equiv.piCurry fun (i : ι) (_ : Fin L) => β i).sum_comp _).symm
      _ = ∑ γ' : (∀ p : (_ : ι) × Fin L, β p.1),
            (∏ p, σ p.1 (γ' p)) * F (fun t => ⟨c t, γ' (ilvPos c t)⟩) :=
          sum_congr rfl fun γ' _ =>
            congrArg₂ (· * ·) (Fintype.prod_sigma (fun p : (_ : ι) × Fin L => σ p.1 (γ' p))).symm rfl
      _ = _ := sum_prod_comp_injective (β := fun p : (_ : ι) × Fin L => β p.1) (fun p => σ p.1)
            (fun p => hσ1 p.1) (ilvPos_injective c) (fun η => F (fun t => ⟨c t, η t⟩))
  let E : (Σ c : Fin L → ι, ∀ t, β (c t)) ≃ (Fin L → Σ i, β i) :=
    { toFun := fun p t => ⟨p.1 t, p.2 t⟩
      invFun := fun ω => ⟨fun t => (ω t).1, fun t => (ω t).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [sum_congr rfl fun c _ => hc c]
  unfold wordEx wordW
  rw [← E.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun η _ => ?_
  show _ = (∏ t, (ρ (c t) * σ (c t) (η t))) * F (fun t => ⟨c t, η t⟩)
  rw [prod_mul_distrib, mul_assoc]

end Interleave

end Rqc
