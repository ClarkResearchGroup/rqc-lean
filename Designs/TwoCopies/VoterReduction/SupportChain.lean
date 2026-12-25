import Designs.TwoCopies.VoterReduction.SupportChainDefs

/-!
# Lumping of the Pauli-string chain onto supports

Note: `Designs/TwoCopies/note/strong_additive.md` §3, first paragraph. Proof strategy: the circuit kernel `K_S` of a
schedule in which every site is touched has rows that do not depend on the nonzero Pauli labels of the target
string (a site-wise relabelling symmetry, proved by induction on the schedule), and its image under the support
map is the support chain (one-gate lumpability, `gateKernel_mul_suppMat`). Dividing by the fibre size
`(q² − 1)^{|T|}` gives the formula.

## Main results

* `supportLumping : SupportLumping`: `K_S(s, s') = k_S(supp s, supp s') / (q² − 1)^{|supp s'|}` when every site is
  touched.
* `tau_eq_tauSupp`: for `q ≥ 2` and every site touched, `tau S = tauSupp q S`.
* `gateKernel_mul_suppMat`, `circuitKernel_mul_suppMat`: `K_S P = P k_S` for the support indicator matrix `P`
  (`suppMat`), for every schedule.
* `circuitKernel_supp_inv`: for every site touched, `K_S(s, ·)` is constant on strings of equal support.
-/


noncomputable section
namespace StrongDesign

variable {n q : ℕ}

section Kernels
variable [NeZero q]

lemma circuitKernel_zero (S : Fin 0 → Edge n) : circuitKernel (q := q) S = 1 := by
  simp [circuitKernel]

lemma circuitKernel_succ {L : ℕ} (S : Fin (L + 1) → Edge n) :
    circuitKernel (q := q) S = circuitKernel (q := q) (S ∘ Fin.succ) * gateKernel (S 0) := by
  simp [circuitKernel, List.ofFn_succ, List.prod_append]

omit [NeZero q] in
lemma suppKernel_zero (S : Fin 0 → Edge n) : suppKernel q S = 1 := by
  simp [suppKernel]

omit [NeZero q] in
lemma suppKernel_succ {L : ℕ} (S : Fin (L + 1) → Edge n) :
    suppKernel q S = suppKernel q (S ∘ Fin.succ) * suppGate q (S 0) := by
  simp [suppKernel, List.ofFn_succ, List.prod_append]

lemma mem_supp {s : PString n q} {x : Fin n} : x ∈ supp s ↔ s x ≠ 0 := by simp [supp]

/-- Relabel the Pauli label at site `x` by the permutation `π`. -/
def sigmaEq (x : Fin n) (π : Equiv.Perm (Fin q × Fin q)) : Equiv.Perm (PString n q) where
  toFun s := Function.update s x (π (s x))
  invFun s := Function.update s x (π.symm (s x))
  left_inv s := by funext y; by_cases h : y = x <;> simp [h]
  right_inv s := by funext y; by_cases h : y = x <;> simp [h]

omit [NeZero q] in
lemma sigmaEq_apply (x : Fin n) (π : Equiv.Perm (Fin q × Fin q)) (s : PString n q) (y : Fin n) :
    sigmaEq x π s y = if y = x then π (s y) else s y := by
  by_cases h : y = x <;> simp [sigmaEq, h]

lemma perm_zero_iff {π : Equiv.Perm (Fin q × Fin q)} (hπ : π 0 = 0) {a : Fin q × Fin q} :
    π a = 0 ↔ a = 0 := by
  constructor
  · intro h; apply π.injective; rw [h, hπ]
  · intro h; rw [h, hπ]

lemma sigmaEq_zero_iff {x : Fin n} {π : Equiv.Perm (Fin q × Fin q)} (hπ : π 0 = 0) (s : PString n q)
    (k : Fin n) : sigmaEq x π s k = 0 ↔ s k = 0 := by
  rw [sigmaEq_apply]; split_ifs
  · exact perm_zero_iff hπ
  · exact Iff.rfl

omit [NeZero q] in
lemma sigmaEq_eq_iff {x : Fin n} {π : Equiv.Perm (Fin q × Fin q)} (a b : PString n q) (k : Fin n) :
    sigmaEq x π a k = sigmaEq x π b k ↔ a k = b k := by
  rw [sigmaEq_apply, sigmaEq_apply]; split_ifs
  · exact π.apply_eq_iff_eq
  · exact Iff.rfl

lemma sigmaEq_of_zero {x : Fin n} {π : Equiv.Perm (Fin q × Fin q)} (hπ : π 0 = 0) {s : PString n q}
    (h : s x = 0) : sigmaEq x π s = s := by
  funext y; rw [sigmaEq_apply]; split_ifs with hy
  · subst hy; rw [h, hπ]
  · rfl

lemma gateKernel_sigma (e : Edge n) (x : Fin n) {π : Equiv.Perm (Fin q × Fin q)} (hπ : π 0 = 0)
    (a b : PString n q) :
    gateKernel e (sigmaEq x π a) (sigmaEq x π b) = gateKernel e a b := by
  have h1 : sigmaEq x π b = sigmaEq x π a ↔ b = a := (sigmaEq x π).apply_eq_iff_eq
  simp only [gateKernel, sigmaEq_zero_iff hπ, sigmaEq_eq_iff, h1]

lemma gateKernel_sigma_col (e : Edge n) {x : Fin n} (hx : x = e.1.1 ∨ x = e.1.2)
    {π : Equiv.Perm (Fin q × Fin q)} (hπ : π 0 = 0) (m b : PString n q) :
    gateKernel e m (sigmaEq x π b) = gateKernel e m b := by
  have hoff : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → sigmaEq x π b k = b k := by
    intro k h1 h2
    rw [sigmaEq_apply, ite_eq_right]
    rintro rfl; rcases hx with h | h <;> contradiction
  unfold gateKernel
  by_cases hm : m e.1.1 = 0 ∧ m e.1.2 = 0
  · have hmx : m x = 0 := by rcases hx with h | h <;> rw [h] <;> simp [hm]
    simp only [hm, and_self, ite_true]
    have : sigmaEq x π b = m ↔ b = m := by
      constructor
      · intro h
        have hb : b x = 0 := by
          rw [← sigmaEq_zero_iff hπ b x, h, hmx]
        rw [← sigmaEq_of_zero hπ hb]; exact h
      · intro h
        have hb : b x = 0 := by rw [h, hmx]
        rw [sigmaEq_of_zero hπ hb]; exact h
    simp only [this]
  · simp only [hm, ite_false]
    have e1 : (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → sigmaEq x π b k = m k) ↔
        (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → b k = m k) := by
      constructor
      · intro h k h1 h2; rw [← hoff k h1 h2]; exact h k h1 h2
      · intro h k h1 h2; rw [hoff k h1 h2]; exact h k h1 h2
    simp only [e1, sigmaEq_zero_iff hπ]


/-- Sites touched by the schedule. -/
lemma circuitKernel_sigma_col : ∀ {L : ℕ} (S : Fin L → Edge n) {x : Fin n},
    (∃ i, (S i).1.1 = x ∨ (S i).1.2 = x) →
    ∀ {π : Equiv.Perm (Fin q × Fin q)}, π 0 = 0 → ∀ s s' : PString n q,
      circuitKernel S s (sigmaEq x π s') = circuitKernel S s s' := by
  intro L
  induction L with
  | zero => intro S x hx; obtain ⟨i, _⟩ := hx; exact i.elim0
  | succ L ih =>
    intro S x hx π hπ s s'
    rw [circuitKernel_succ, Matrix.mul_apply, Matrix.mul_apply]
    by_cases hx0 : x = (S 0).1.1 ∨ x = (S 0).1.2
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [gateKernel_sigma_col (S 0) hx0 hπ]
    · have hx' : ∃ i, ((S ∘ Fin.succ) i).1.1 = x ∨ ((S ∘ Fin.succ) i).1.2 = x := by
        obtain ⟨i, hi⟩ := hx
        induction i using Fin.cases with
        | zero => exact absurd (by tauto) hx0
        | succ k => exact ⟨k, hi⟩
      rw [← Equiv.sum_comp (sigmaEq x π)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [gateKernel_sigma _ _ hπ, ih _ hx' hπ]

lemma circuitKernel_supp_inv {L : ℕ} (S : Fin L → Edge n) (hS : ∀ x : Fin n, ∃ i, (S i).1.1 = x ∨ (S i).1.2 = x)
    (s : PString n q) : ∀ F : Finset (Fin n), ∀ s' s'' : PString n q, (∀ x ∉ F, s' x = s'' x) →
      (∀ x, s' x = 0 ↔ s'' x = 0) → circuitKernel S s s' = circuitKernel S s s'' := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro s' s'' h _
    have : s' = s'' := funext fun x => h x (by simp)
    rw [this]
  | insert a F ha ih =>
    intro s' s'' h h0
    have hπ : (Equiv.swap (s' a) (s'' a)) 0 = 0 := by
      by_cases hh : s' a = s'' a
      · rw [hh]; simp
      · have h1 : s' a ≠ 0 := fun h1 => hh (by rw [h1, eq_comm, ← h0]; exact h1)
        have h2 : s'' a ≠ 0 := fun h2 => h1 ((h0 a).2 h2)
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]
    have step := circuitKernel_sigma_col S (hS a) hπ s s'
    rw [← step]
    apply ih
    · intro x hx
      rw [sigmaEq_apply]
      by_cases hxa : x = a
      · subst hxa; simp
      · rw [ite_eq_right hxa]; exact h x (by simp [hxa, hx])
    · intro x
      rw [sigmaEq_zero_iff hπ]; exact h0 x


section Counting

lemma card_nonzero_label : ((Finset.univ.filter fun l : Fin q × Fin q => l ≠ 0).card : ℝ) = (q : ℝ) ^ 2 - 1 := by
  rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  have : 1 ≤ q * q := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne q))
  push_cast [Nat.cast_sub this]; ring

omit [NeZero q] in
lemma sum_pair (P Q : Fin q × Fin q → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ l1 : Fin q × Fin q, ∑ l2 : Fin q × Fin q, if P l1 ∧ Q l2 then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) * (Finset.univ.filter Q).card := by
  have : ∀ l1 l2, (if P l1 ∧ Q l2 then (1 : ℝ) else 0) = (if P l1 then 1 else 0) * (if Q l2 then 1 else 0) := by
    intro l1 l2; by_cases h1 : P l1 <;> by_cases h2 : Q l2 <;> simp [h1, h2]
  simp only [this]
  rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole]

lemma count_lemma (a b : Prop) [Decidable a] [Decidable b] :
    (∑ l1 : Fin q × Fin q, ∑ l2 : Fin q × Fin q,
      if (¬(l1 = 0 ∧ l2 = 0) ∧ ((l1 ≠ 0) ↔ a) ∧ ((l2 ≠ 0) ↔ b)) then (1 : ℝ) else 0) =
      if a then (if b then ((q : ℝ) ^ 2 - 1) ^ 2 else (q : ℝ) ^ 2 - 1)
      else (if b then (q : ℝ) ^ 2 - 1 else 0) := by
  have hc := card_nonzero_label (q := q)
  have h0 : ((Finset.univ.filter fun l : Fin q × Fin q => l = 0).card : ℝ) = 1 := by
    rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ _)]; simp
  by_cases ha : a <;> by_cases hb : b
  · simp only [ha, hb, ite_true]
    have := sum_pair (q := q) (fun l => l ≠ 0) (fun l => l ≠ 0)
    rw [hc] at this; rw [sq, ← this]
    refine Finset.sum_congr rfl fun l1 _ => Finset.sum_congr rfl fun l2 _ => ?_
    simp only [iff_true]
    by_cases h1 : l1 = 0 <;> by_cases h2 : l2 = 0 <;> simp [h1, h2]
  · simp only [ha, hb, ite_true, ite_false]
    have := sum_pair (q := q) (fun l => l ≠ 0) (fun l => l = 0)
    rw [hc, h0, mul_one] at this; rw [← this]
    refine Finset.sum_congr rfl fun l1 _ => Finset.sum_congr rfl fun l2 _ => ?_
    simp only [iff_true, iff_false]
    by_cases h1 : l1 = 0 <;> by_cases h2 : l2 = 0 <;> simp [h1, h2]
  · simp only [ha, hb, ite_true, ite_false]
    have := sum_pair (q := q) (fun l => l = 0) (fun l => l ≠ 0)
    rw [hc, h0, one_mul] at this; rw [← this]
    refine Finset.sum_congr rfl fun l1 _ => Finset.sum_congr rfl fun l2 _ => ?_
    simp only [iff_true, iff_false]
    by_cases h1 : l1 = 0 <;> by_cases h2 : l2 = 0 <;> simp [h1, h2]
  · simp only [ha, hb, ite_false]
    refine Finset.sum_eq_zero fun l1 _ => Finset.sum_eq_zero fun l2 _ => ?_
    simp only [iff_false]
    by_cases h1 : l1 = 0 <;> by_cases h2 : l2 = 0 <;> simp [h1, h2]


/-- The indicator matrix of the support map. -/
def suppMat (q n : ℕ) [NeZero q] : Matrix (PString n q) (Finset (Fin n)) ℝ :=
  fun s T => if supp s = T then 1 else 0

omit [NeZero q] in
lemma sum_agree {M : Type*} [AddCommMonoid M] (F : PString n q → M) (s : PString n q) {i j : Fin n}
    (hij : i ≠ j) :
    ∑ m : PString n q, (if ∀ k, k ≠ i → k ≠ j → m k = s k then F m else 0) =
      ∑ l1 : Fin q × Fin q, ∑ l2 : Fin q × Fin q,
        F (Function.update (Function.update s i l1) j l2) := by
  rw [← Finset.sum_filter, ← Fintype.sum_prod_type']
  have hleft : ∀ m : PString n q, (∀ k, k ≠ i → k ≠ j → m k = s k) →
      Function.update (Function.update s i (m i, m j).1) j (m i, m j).2 = m := by
    intro m hm
    funext y
    by_cases hyj : y = j
    · subst hyj; simp
    · by_cases hyi : y = i
      · subst hyi; simp [Function.update_of_ne hyj]
      · simp [Function.update_of_ne hyj, Function.update_of_ne hyi, hm y hyi hyj]
  refine Finset.sum_bij' (fun m _ => (m i, m j))
    (fun p _ => Function.update (Function.update s i p.1) j p.2) ?_ ?_ ?_ ?_ ?_
  · intro m _; exact Finset.mem_univ _
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hki hkj
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hleft m hm
  · intro p _
    refine Prod.ext ?_ ?_
    · simp [Function.update_of_ne hij]
    · simp
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    simp only [hleft m hm]

lemma supp_update2_eq_iff (s : PString n q) {i j : Fin n} (hij : i ≠ j) (l1 l2 : Fin q × Fin q)
    (T : Finset (Fin n)) :
    supp (Function.update (Function.update s i l1) j l2) = T ↔
      (∀ x, x ≠ i → x ≠ j → (s x ≠ 0 ↔ x ∈ T)) ∧ (l1 ≠ 0 ↔ i ∈ T) ∧ (l2 ≠ 0 ↔ j ∈ T) := by
  rw [Finset.ext_iff]
  simp only [mem_supp]
  constructor
  · intro h
    refine ⟨fun x hx1 hx2 => ?_, ?_, ?_⟩
    · have := h x; rwa [Function.update_of_ne hx2, Function.update_of_ne hx1] at this
    · have := h i; rwa [Function.update_of_ne hij, Function.update_self] at this
    · have := h j; rwa [Function.update_self] at this
  · rintro ⟨h1, h2, h3⟩ x
    by_cases hxj : x = j
    · subst hxj; simpa using h3
    · by_cases hxi : x = i
      · subst hxi; simpa [Function.update_of_ne hxj] using h2
      · rw [Function.update_of_ne hxj, Function.update_of_ne hxi]; exact h1 x hxi hxj

lemma eq_insert_insert_iff (R T : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    T = insert i (insert j R) ↔
      (∀ x, x ≠ i → x ≠ j → (x ∈ R ↔ x ∈ T)) ∧ i ∈ T ∧ j ∈ T := by
  rw [Finset.ext_iff]
  constructor
  · intro h
    refine ⟨fun x h1 h2 => ?_, ?_, ?_⟩
    · have := h x; simp [h1, h2] at this; tauto
    · simpa using h i
    · simpa using h j
  · rintro ⟨h1, h2, h3⟩ x
    by_cases hxi : x = i
    · subst hxi; simp [h2]
    · by_cases hxj : x = j
      · subst hxj; simp [h3]
      · have := h1 x hxi hxj; simp [hxi, hxj, this]

lemma eq_insert_erase_iff (R T : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    T = insert i (R.erase j) ↔
      (∀ x, x ≠ i → x ≠ j → (x ∈ R ↔ x ∈ T)) ∧ i ∈ T ∧ j ∉ T := by
  rw [Finset.ext_iff]
  constructor
  · intro h
    refine ⟨fun x h1 h2 => ?_, ?_, ?_⟩
    · have := h x; simp [h1, h2] at this; tauto
    · simpa using h i
    · simpa [Ne.symm hij] using h j
  · rintro ⟨h1, h2, h3⟩ x
    by_cases hxi : x = i
    · subst hxi; simp [h2]
    · by_cases hxj : x = j
      · subst hxj; simp [h3, Ne.symm hij]
      · have := h1 x hxi hxj; simp [hxi, hxj, this]

lemma eq_insert_erase_iff' (R T : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    T = insert j (R.erase i) ↔
      (∀ x, x ≠ i → x ≠ j → (x ∈ R ↔ x ∈ T)) ∧ j ∈ T ∧ i ∉ T := by
  rw [eq_insert_erase_iff R T hij.symm]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x a b => h1 x b a, h2, h3⟩

lemma gateKernel_mul_suppMat (hq : 2 ≤ q) (e : Edge n) :
    gateKernel (q := q) e * suppMat q n = suppMat q n * suppGate q e := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  have hij' : i ≠ j := hij
  ext s T
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [suppMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hs : s i = 0 ∧ s j = 0
  · have : ∀ m, gateKernel (q := q) ⟨(i, j), hij⟩ s m = if m = s then 1 else 0 := by
      intro m; simp [gateKernel, hs]
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [suppGate, mem_supp, hs, eq_comm]
  · have key : ∀ m : PString n q, gateKernel (q := q) ⟨(i, j), hij⟩ s m * (if supp m = T then 1 else 0) =
        if (∀ k, k ≠ i → k ≠ j → m k = s k) then
          (if ¬(m i = 0 ∧ m j = 0) ∧ supp m = T then 1 / ((q : ℝ) ^ 4 - 1) else 0) else 0 := by
      intro m
      by_cases h1 : ∀ k, k ≠ i → k ≠ j → m k = s k
      · by_cases h2 : m i = 0 ∧ m j = 0 <;> by_cases h3 : supp m = T <;> simp [gateKernel, hs, h2, h3]
      · simp [gateKernel, hs, h1]
    rw [Finset.sum_congr rfl (fun m _ => key m), sum_agree _ s hij']
    have step : ∀ l1 l2 : Fin q × Fin q,
        (if ¬((Function.update (Function.update s i l1) j l2) i = 0 ∧
              (Function.update (Function.update s i l1) j l2) j = 0) ∧
            supp (Function.update (Function.update s i l1) j l2) = T then 1 / ((q : ℝ) ^ 4 - 1) else 0) =
        1 / ((q : ℝ) ^ 4 - 1) *
          (if (∀ x, x ≠ i → x ≠ j → (x ∈ supp s ↔ x ∈ T)) then 1 else 0) *
          (if (¬(l1 = 0 ∧ l2 = 0) ∧ ((l1 ≠ 0) ↔ i ∈ T) ∧ ((l2 ≠ 0) ↔ j ∈ T)) then (1 : ℝ) else 0) := by
      intro l1 l2
      have e1 : (Function.update (Function.update s i l1) j l2) i = l1 := by
        simp [Function.update_of_ne hij']
      have e2 : (Function.update (Function.update s i l1) j l2) j = l2 := by simp
      rw [e1, e2]
      simp only [mem_supp]
      by_cases hA : ∀ x, x ≠ i → x ≠ j → (s x ≠ 0 ↔ x ∈ T)
      · have h' := supp_update2_eq_iff s hij' l1 l2 T
        by_cases hB : ¬(l1 = 0 ∧ l2 = 0) ∧ ((l1 ≠ 0) ↔ i ∈ T) ∧ ((l2 ≠ 0) ↔ j ∈ T)
        · rw [ite_eq_left ⟨hB.1, h'.2 ⟨hA, hB.2⟩⟩, ite_eq_left hA, ite_eq_left hB]; ring
        · rw [ite_eq_right, ite_eq_right hB]; · ring
          rintro ⟨h1, h2⟩
          exact hB ⟨h1, (h'.1 h2).2⟩
      · rw [ite_eq_right, ite_eq_right hA]; · ring
        rintro ⟨h1, h2⟩
        exact hA ((supp_update2_eq_iff s hij' l1 l2 T).1 h2).1
    simp only [step, ← Finset.mul_sum]
    rw [count_lemma]
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hu : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hv : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    have h4 : (q : ℝ) ^ 4 - 1 = ((q : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 + 1) := by ring
    have hA : coefA q = 1 / ((q : ℝ) ^ 4 - 1) * ((q : ℝ) ^ 2 - 1) ^ 2 := by
      unfold coefA; rw [h4]; field_simp
    have hB : coefB q = 1 / ((q : ℝ) ^ 4 - 1) * ((q : ℝ) ^ 2 - 1) := by
      unfold coefB; rw [h4]; field_simp
    unfold suppGate
    dsimp only
    rw [ite_eq_right (show ¬(i ∉ supp s ∧ j ∉ supp s) by simpa [mem_supp] using hs)]
    simp only [eq_insert_insert_iff _ _ hij', eq_insert_erase_iff _ _ hij', eq_insert_erase_iff' _ _ hij']
    by_cases hAT : ∀ x, x ≠ i → x ≠ j → (x ∈ supp s ↔ x ∈ T)
    · by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T <;> simp [hiT, hjT, hA, hB]
    · simp [hAT]


lemma circuitKernel_mul_suppMat (hq : 2 ≤ q) : ∀ {L : ℕ} (S : Fin L → Edge n),
    circuitKernel (q := q) S * suppMat q n = suppMat q n * suppKernel q S := by
  intro L
  induction L with
  | zero => intro S; rw [circuitKernel_zero, suppKernel_zero]; simp
  | succ L ih =>
    intro S
    rw [circuitKernel_succ, suppKernel_succ, Matrix.mul_assoc, gateKernel_mul_suppMat hq,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

lemma card_fiber (T : Finset (Fin n)) :
    ((Finset.univ.filter fun m : PString n q => supp m = T).card : ℝ) = ((q : ℝ) ^ 2 - 1) ^ T.card := by
  have h : (Finset.univ.filter fun m : PString n q => supp m = T) =
      Fintype.piFinset (fun x => if x ∈ T then (Finset.univ.filter fun l : Fin q × Fin q => l ≠ 0)
        else {0}) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    rw [Finset.ext_iff]
    simp only [mem_supp]
    constructor
    · intro h x
      by_cases hx : x ∈ T
      · simp [hx, (h x).2 hx]
      · simp [hx]; by_contra hne; exact hx ((h x).1 hne)
    · intro h x
      by_cases hx : x ∈ T
      · have := h x; simp [hx] at this; simp [hx, this]
      · have := h x; simp [hx] at this; simp [hx, this]
  rw [h, Fintype.card_piFinset, Nat.cast_prod]
  have : ∀ x : Fin n, (((if x ∈ T then (Finset.univ.filter fun l : Fin q × Fin q => l ≠ 0) else {0}).card : ℕ) : ℝ) =
      if x ∈ T then (q : ℝ) ^ 2 - 1 else 1 := by
    intro x; split_ifs
    · exact card_nonzero_label
    · simp
  simp only [this]
  rw [Finset.prod_ite]
  simp

theorem supportLumping : SupportLumping := by
  intro n q _ hq L S hS s s'
  have hlump := congrFun (congrFun (circuitKernel_mul_suppMat hq S) s) (supp s')
  rw [Matrix.mul_apply, Matrix.mul_apply] at hlump
  simp only [suppMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hlump
  have h2 : ∀ m : PString n q, (circuitKernel S s m * if supp m = supp s' then 1 else 0) =
      if supp m = supp s' then circuitKernel S s s' else 0 := by
    intro m
    by_cases hm : supp m = supp s'
    · rw [ite_eq_left hm, ite_eq_left hm, mul_one]
      refine circuitKernel_supp_inv S hS s Finset.univ m s' (fun x hx => absurd (Finset.mem_univ x) hx) ?_
      intro x
      have := Finset.ext_iff.1 hm x
      simp only [mem_supp] at this
      tauto
    · simp [hm]
  simp only [h2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_fiber] at hlump
  have hD : ((q : ℝ) ^ 2 - 1) ^ (supp s').card ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact pow_ne_zero _ (by nlinarith)
  rw [eq_div_iff hD, mul_comm]
  exact hlump


lemma sum_supp (G : Finset (Fin n) → ℝ) :
    ∑ s : PString n q, G (supp s) = ∑ T : Finset (Fin n), ((q : ℝ) ^ 2 - 1) ^ T.card * G T := by
  rw [← Finset.sum_fiberwise Finset.univ (fun s : PString n q => supp s) (fun s => G (supp s))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.1 hs).2] : ∀ s ∈ Finset.univ.filter
    (fun s : PString n q => supp s = T), G (supp s) = G T), Finset.sum_const, nsmul_eq_mul, card_fiber]

omit [NeZero q] in
lemma sq_sub_one_pos (hq : 2 ≤ q) : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

lemma supp_eq_empty_iff (s : PString n q) : supp s = ∅ ↔ s = 0 := by
  constructor
  · intro h; funext x
    have := Finset.ext_iff.1 h x
    simp only [mem_supp, Finset.notMem_empty, iff_false, not_not] at this
    exact this
  · intro h; subst h; ext x; simp [mem_supp]

lemma haarKernel_eq (hq : 2 ≤ q) (s s' : PString n q) (hs : s ≠ 0) :
    haarKernel s s' = pihat q n (supp s') / ((q : ℝ) ^ 2 - 1) ^ (supp s').card := by
  have hD : ((q : ℝ) ^ 2 - 1) ^ (supp s').card ≠ 0 := (pow_pos (sq_sub_one_pos hq) _).ne'
  unfold haarKernel pihat
  rw [ite_eq_right hs]
  by_cases h0 : s' = 0
  · have : supp s' = ∅ := (supp_eq_empty_iff s').2 h0
    rw [ite_eq_left h0, ite_eq_left this, zero_div]
  · have : supp s' ≠ ∅ := fun h => h0 ((supp_eq_empty_iff s').1 h)
    rw [ite_eq_right h0, ite_eq_right this]
    field_simp

lemma tv_eq (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (hS : EveryTouched S) (s : PString n q)
    (hs : s ≠ 0) :
    tv (circuitKernel (q := q) S s) (haarKernel s) = tv (suppKernel q S (supp s)) (pihat q n) := by
  unfold tv
  congr 1
  have hD : ∀ T : Finset (Fin n), 0 < ((q : ℝ) ^ 2 - 1) ^ T.card := fun T => pow_pos (sq_sub_one_pos hq) _
  have pt : ∀ s' : PString n q, |circuitKernel (q := q) S s s' - haarKernel s s'| =
      (fun T : Finset (Fin n) => |suppKernel q S (supp s) T - pihat q n T| / ((q : ℝ) ^ 2 - 1) ^ T.card)
        (supp s') := by
    intro s'
    simp only
    rw [supportLumping n q hq L S hS s s', haarKernel_eq hq s s' hs, ← sub_div, abs_div,
      abs_of_pos (hD _)]
  simp only [pt]
  rw [sum_supp (fun T => |suppKernel q S (supp s) T - pihat q n T| / ((q : ℝ) ^ 2 - 1) ^ T.card)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [mul_div_cancel₀ _ (hD T).ne']

theorem tau_eq_tauSupp (n q : ℕ) [NeZero q] (hq : 2 ≤ q) (L : ℕ) (S : Fin L → Edge n)
    (hS : EveryTouched S) : tau (q := q) S = tauSupp q S := by
  unfold tau tauSupp
  rw [← sSup_range, ← sSup_range]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨s, hs⟩, rfl⟩
    have hne : (supp s).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun h => hs ((supp_eq_empty_iff s).1 h)
    exact ⟨⟨supp s, hne⟩, (tv_eq hq S hS s hs).symm⟩
  · rintro ⟨⟨T, hT⟩, rfl⟩
    let lab : Fin q × Fin q := (⟨1, by omega⟩, 0)
    have hlab : lab ≠ 0 := by
      intro h
      have := congrArg (fun p : Fin q × Fin q => (p.1 : ℕ)) h
      simp [lab] at this
    let s : PString n q := fun y => if y ∈ T then lab else 0
    have hsupp : supp s = T := by
      ext y
      by_cases hy : y ∈ T <;> simp [mem_supp, s, hy, hlab]
    have hs : s ≠ 0 := by
      intro h
      obtain ⟨y, hy⟩ := hT
      have := congrFun h y
      simp [s, hy, hlab] at this
    refine ⟨⟨s, hs⟩, ?_⟩
    simp only
    rw [tv_eq hq S hS s hs, hsupp]

end Counting
end Kernels
end StrongDesign
