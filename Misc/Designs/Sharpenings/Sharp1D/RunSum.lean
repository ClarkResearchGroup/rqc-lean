import Mathlib

/-!
# Sums over sets of integers with one factor `η` per run

A run of a finite set `C` of integers is a maximal subset in which neighbouring elements are at most `G` apart.
`runSum b η G p S` is the sum over all `C ⊆ S` of `b` to the number of elements of `C` times `η` to the number of runs
of `C`, where a run that begins at distance at most `G` after the integer `p` is not counted.

## Main results

* `runSum_insert`: the recursion when an element below all others is added.
* **`coinAvg_runSum_dil_le`**: every element of `S` is removed with probability `1 − u` and replaced by its two
  neighbours with probability `u`, independently. This replaces `b` by `u (2 b + b ^ 2)` and `G` by `G + 2`.
* `chain_runSum_le`: if the elements of `Γ` follow each other at distance at most `G₀`, the factor `(1 + β) ^ |Γ|` is
  absorbed by the sum over subsets of `Γ`, for `β ≤ b / 2` and `G ≥ (2 / b + 1) G₀`.
* `runSum_le`: `runSum b η G p S ≤ (1 + 2 b η) ^ |S|` if `2 b G ≤ 1` and `S` begins after `p + G`.

All of them are inductions that peel off the smallest element of the set.
-/

open Finset

noncomputable section

namespace StrongKDesign.BrickWalls

/-! ## Independent coins -/

/-- The mean of `f` over the random subset of `S` that contains every element independently with probability `u`. -/
def coinAvg (u : ℝ) (S : Finset ℤ) (f : Finset ℤ → ℝ) : ℝ :=
  ∑ A ∈ S.powerset, u ^ #A * (1 - u) ^ (#S - #A) * f A

theorem coinAvg_empty (u : ℝ) (f : Finset ℤ → ℝ) : coinAvg u ∅ f = f ∅ := by simp [coinAvg]

/-- The coin of one element: it is left out with probability `1 − u`. -/
theorem coinAvg_insert (u : ℝ) {S : Finset ℤ} {c : ℤ} (hc : c ∉ S) (f : Finset ℤ → ℝ) :
    coinAvg u (insert c S) f = (1 - u) * coinAvg u S f + u * coinAvg u S fun A => f (insert c A) := by
  unfold coinAvg
  rw [sum_powerset_insert hc, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun A hA => ?_
  · have h := card_le_card (mem_powerset.1 hA)
    rw [card_insert_of_notMem hc, show #S + 1 - #A = #S - #A + 1 by omega, pow_succ]
    ring
  · rw [card_insert_of_notMem hc, card_insert_of_notMem fun h => hc (mem_powerset.1 hA h), Nat.add_sub_add_right,
      pow_succ]
    ring

theorem coinAvg_mono {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) {S : Finset ℤ} {f g : Finset ℤ → ℝ}
    (h : ∀ A ⊆ S, f A ≤ g A) : coinAvg u S f ≤ coinAvg u S g :=
  sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (h A (mem_powerset.1 hA))
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _))

theorem coinAvg_add_mul (u c : ℝ) (S : Finset ℤ) (f g : Finset ℤ → ℝ) :
    (coinAvg u S fun A => f A + c * g A) = coinAvg u S f + c * coinAvg u S g := by
  unfold coinAvg
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun A _ => by ring

/-- The mean of `z ^ |A|` is `((1 − u) + u z) ^ |S|`. -/
theorem coinAvg_pow (u z : ℝ) (S : Finset ℤ) : (coinAvg u S fun A => z ^ #A) = (1 - u + u * z) ^ #S := by
  rw [add_comm, ← sum_pow_mul_eq_add_pow]
  exact sum_congr rfl fun A _ => by rw [mul_pow]; ring

/-! ## The two neighbours of every element -/

/-- The set of all `c - 1` and `c + 1` with `c ∈ S`. -/
def dil (S : Finset ℤ) : Finset ℤ := S.image (· - 1) ∪ S.image (· + 1)

theorem mem_dil {S : Finset ℤ} {x : ℤ} : x ∈ dil S ↔ x + 1 ∈ S ∨ x - 1 ∈ S := by
  simp only [dil, mem_union, mem_image]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inl (by simpa using hc)
    · exact Or.inr (by simpa using hc)
  · rintro (h | h)
    · exact Or.inl ⟨_, h, by ring⟩
    · exact Or.inr ⟨_, h, by ring⟩

theorem dil_mono {S T : Finset ℤ} (h : S ⊆ T) : dil S ⊆ dil T := fun _ hx =>
  mem_dil.2 ((mem_dil.1 hx).imp (@h _) (@h _))

theorem card_dil_le (S : Finset ℤ) : #(dil S) ≤ 2 * #S := by
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := S) (f := (· - 1))
  have h2 := card_image_le (s := S) (f := (· + 1))
  omega

theorem dil_union (S T : Finset ℤ) : dil (S ∪ T) = dil S ∪ dil T := by
  ext x
  simp only [mem_dil, mem_union]
  tauto

theorem dil_insert (c : ℤ) (S : Finset ℤ) : dil (insert c S) = insert (c - 1) (insert (c + 1) (dil S)) := by
  ext x
  simp only [mem_dil, mem_insert, show x + 1 = c ↔ x = c - 1 by omega, show x - 1 = c ↔ x = c + 1 by omega]
  tauto

/-- `j` steps of `dil`. -/
theorem mem_iterate_dil {S : Finset ℤ} (j : ℕ) {x : ℤ} (hx : x ∈ dil^[j] S) : ∃ c ∈ S, c - j ≤ x ∧ x ≤ c + j := by
  induction j generalizing x with
  | zero => exact ⟨x, hx, by simp, by simp⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', mem_dil] at hx
    push_cast
    rcases hx with hx | hx <;> obtain ⟨c, hc, h1, h2⟩ := ih hx <;> exact ⟨c, hc, by omega, by omega⟩

/-- After `j` steps every element has at most `j + 1` descendants. -/
theorem card_iterate_dil_le (S : Finset ℤ) (j : ℕ) : #(dil^[j] S) ≤ (j + 1) * #S := by
  have h : dil^[j] S ⊆ S.biUnion fun c => (range (j + 1)).image fun i : ℕ => c - j + 2 * i := by
    induction j with
    | zero =>
      intro x hx
      exact mem_biUnion.2 ⟨x, hx, mem_image.2 ⟨0, by simp, by simp⟩⟩
    | succ j ih =>
      intro x hx
      rw [Function.iterate_succ_apply', mem_dil] at hx
      rcases hx with hx | hx <;> obtain ⟨c, hc, h⟩ := mem_biUnion.1 (ih hx) <;>
        obtain ⟨i, hi, h⟩ := mem_image.1 h <;> rw [mem_range] at hi <;>
        refine mem_biUnion.2 ⟨c, hc, mem_image.2 ?_⟩
      · exact ⟨i, mem_range.2 (by omega), by push_cast; omega⟩
      · exact ⟨i + 1, mem_range.2 (by omega), by push_cast; omega⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun c _ => card_image_le.trans (card_range _).le

/-! ## The sum over subsets with a factor for every run -/

/-- The elements of `C` that begin a run: the previous element, and `p`, are more than `G` below. -/
def runStarts (G : ℕ) (p : ℤ) (C : Finset ℤ) : Finset ℤ :=
  C.filter fun c => p + G < c ∧ ∀ d ∈ C, d < c → d + G < c

/-- The sum over `C ⊆ S` of `b ^ |C|` times `η` to the number of runs of `C` that do not continue at `p`. -/
def runSum (b η : ℝ) (G : ℕ) (p : ℤ) (S : Finset ℤ) : ℝ := ∑ C ∈ S.powerset, b ^ #C * η ^ #(runStarts G p C)

variable {b η : ℝ}

theorem runSum_empty (G : ℕ) (p : ℤ) : runSum b η G p ∅ = 1 := by simp [runSum, runStarts]

theorem runSum_nonneg (hb : 0 ≤ b) (hη : 0 ≤ η) (G : ℕ) (p : ℤ) (S : Finset ℤ) : 0 ≤ runSum b η G p S :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hb _) (pow_nonneg hη _)

theorem runSum_mono_set (hb : 0 ≤ b) (hη : 0 ≤ η) (G : ℕ) (p : ℤ) {S T : Finset ℤ} (h : S ⊆ T) :
    runSum b η G p S ≤ runSum b η G p T :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.2 h) fun _ _ _ => mul_nonneg (pow_nonneg hb _) (pow_nonneg hη _)

theorem runSum_mono_pos (hb : 0 ≤ b) (hη : 0 ≤ η) (hη1 : η ≤ 1) (G : ℕ) {p p' : ℤ} (h : p ≤ p') (S : Finset ℤ) :
    runSum b η G p S ≤ runSum b η G p' S := by
  refine sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη hη1 (card_le_card ?_))
    (pow_nonneg hb _)
  intro c hc
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hc
  exact mem_filter.2 ⟨h1, by omega, h3⟩

/-- The recursion when an element `m` below all others is added. -/
theorem runSum_insert (G : ℕ) {p m : ℤ} (hp : p ≤ m) {S : Finset ℤ} (hS : ∀ c ∈ S, m < c) :
    runSum b η G p (insert m S) = runSum b η G p S + b * (if p + G < m then η else 1) * runSum b η G m S := by
  have hm : m ∉ S := fun h => lt_irrefl _ (hS m h)
  unfold runSum
  rw [sum_powerset_insert hm, mul_sum]
  congr 1
  refine sum_congr rfl fun C hC => ?_
  have hC := mem_powerset.1 hC
  have hmC : m ∉ C := fun h => hm (hC h)
  have e : runStarts G p (insert m C) = if p + G < m then insert m (runStarts G m C) else runStarts G m C := by
    ext c
    have key : c ∈ runStarts G p (insert m C) ↔ (c = m ∧ p + G < m) ∨ c ∈ runStarts G m C := by
      simp only [runStarts, mem_filter, mem_insert, forall_eq_or_imp]
      constructor
      · rintro ⟨rfl | hc, h1, h2, h3⟩
        · exact Or.inl ⟨rfl, h1⟩
        · exact Or.inr ⟨hc, h2 (hS c (hC hc)), h3⟩
      · rintro (⟨rfl, h1⟩ | ⟨hc, h1, h2⟩)
        · exact ⟨Or.inl rfl, h1, fun h => absurd h (lt_irrefl _), fun d hd h => absurd h (hS d (hC hd)).not_gt⟩
        · exact ⟨Or.inr hc, by omega, fun _ => h1, h2⟩
    rw [key]
    split_ifs with h <;> simp [h]
  have hm' : m ∉ runStarts G m C := fun h => hmC (mem_filter.1 h).1
  rw [card_insert_of_notMem hmC, e]
  split_ifs with h
  · rw [card_insert_of_notMem hm', pow_succ, pow_succ]
    ring
  · rw [pow_succ]
    ring

/-! ## One layer -/

/-- One layer on `runSum`: every element is removed with probability `1 − u` and otherwise replaced by its two
neighbours. The weight `b` becomes `u (2 b + b ^ 2)`, and runs may have gaps that are longer by two. -/
theorem coinAvg_runSum_dil_le {u : ℝ} (hb : 0 ≤ b) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (G : ℕ)
    {S : Finset ℤ} (hS : ∀ c ∈ S, ∀ d ∈ S, c < d → c + 2 ≤ d) {p : ℤ} (hp : ∀ c ∈ S, p + 2 ≤ c) :
    (coinAvg u S fun A => runSum b η G (p + 1) (dil A)) ≤ runSum (u * (2 * b + b ^ 2)) η (G + 2) p S := by
  induction S using Finset.induction_on_min generalizing p with
  | empty => rw [coinAvg_empty, runSum_empty, show dil ∅ = ∅ from rfl, runSum_empty]
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h => lt_irrefl _ (hm m h)
    have hgap : ∀ c ∈ S, m + 2 ≤ c := fun c hc => hS m (mem_insert_self _ _) c (mem_insert_of_mem hc) (hm c hc)
    have hS' : ∀ c ∈ S, ∀ d ∈ S, c < d → c + 2 ≤ d := fun c hc d hd =>
      hS c (mem_insert_of_mem hc) d (mem_insert_of_mem hd)
    have hpm := hp m (mem_insert_self _ _)
    set h : ℝ := if p + ((G + 2 : ℕ) : ℤ) < m then η else 1 with hh
    have h0 : 0 ≤ h := by rw [hh]; split_ifs <;> linarith
    have point : ∀ A ⊆ S, runSum b η G (p + 1) (dil (insert m A)) ≤
        runSum b η G (p + 1) (dil A) + (2 * b + b ^ 2) * h * runSum b η G (m + 1) (dil A) := by
      intro A hA
      have hd : ∀ x ∈ dil A, m + 1 ≤ x := fun x hx => by
        rcases mem_dil.1 hx with h | h <;> have := hgap _ (hA h) <;> omega
      have hR := runSum_nonneg hb hη G (m + 1) (dil A)
      -- adding `m + 1`
      have step : ∀ p' ≤ m + 1, runSum b η G p' (insert (m + 1) (dil A)) ≤
          runSum b η G p' (dil A) + b * (if p' + G < m + 1 then η else 1) * runSum b η G (m + 1) (dil A) := by
        intro p' hp'
        by_cases hx : m + 1 ∈ dil A
        · rw [insert_eq_of_mem hx]
          have : 0 ≤ b * (if p' + G < m + 1 then η else 1) * runSum b η G (m + 1) (dil A) :=
            mul_nonneg (mul_nonneg hb (by split_ifs <;> linarith)) hR
          linarith
        · exact (runSum_insert G hp' fun x hx' => lt_of_le_of_ne (hd x hx') fun e => hx (e ▸ hx')).le
      have e1 : (if p + 1 + (G : ℤ) < m - 1 then η else 1) = h := by
        rw [hh]; exact if_congr (by push_cast; omega) rfl rfl
      have e2 : (if p + 1 + (G : ℤ) < m + 1 then η else 1) ≤ h := by
        rw [hh]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact hη1
        · push_cast at h2; omega
        · exact le_rfl
      have e3 : (if m - 1 + (G : ℤ) < m + 1 then η else 1) ≤ 1 := by split_ifs <;> linarith
      have s1 := step (p + 1) (by omega)
      have s2 := step (m - 1) (by omega)
      have s3 := runSum_mono_pos hb hη hη1 G (show m - 1 ≤ m + 1 by omega) (dil A)
      have s4 : runSum b η G (m - 1) (insert (m + 1) (dil A)) ≤ (1 + b) * runSum b η G (m + 1) (dil A) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 hb) hR
        linarith
      have s5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hb) hR
      have s6 := mul_le_mul_of_nonneg_left s4 (mul_nonneg hb h0)
      rw [dil_insert, runSum_insert G (by omega : p + 1 ≤ m - 1) (fun x hx => ?_), e1]
      · linarith
      · rcases mem_insert.1 hx with rfl | hx
        · omega
        · have := hd x hx; omega
    rw [coinAvg_insert u hmS, runSum_insert (G + 2) (by omega : p ≤ m) hm, ← hh]
    have h1 := mul_le_mul_of_nonneg_left (coinAvg_mono hu0 hu1 point) hu0
    rw [coinAvg_add_mul] at h1
    have h2 := ih hS' fun c hc => hp c (mem_insert_of_mem hc)
    have h3 := mul_le_mul_of_nonneg_left (ih hS' hgap)
      (mul_nonneg hu0 (mul_nonneg (by positivity : 0 ≤ 2 * b + b ^ 2) h0))
    linarith

/-! ## Runs of the set itself -/

/-- `Chain G q Γ`: the elements of `Γ` in increasing order, beginning after `q`, follow each other at distance at most
`G`. -/
inductive Chain (G : ℕ) : ℤ → Finset ℤ → Prop
  | nil (q : ℤ) : Chain G q ∅
  | cons {q m : ℤ} {Γ : Finset ℤ} (h₁ : q < m) (h₂ : m ≤ q + G) (h₃ : ∀ c ∈ Γ, m < c) (h : Chain G m Γ) :
      Chain G q (insert m Γ)

/-- Every finite set after `q` is a chain followed by a set that begins at distance more than `G`. -/
theorem exists_chain (G : ℕ) (S : Finset ℤ) : ∀ q, (∀ c ∈ S, q < c) →
    ∃ Γ S', S = Γ ∪ S' ∧ Chain G q Γ ∧ ∀ c ∈ insert q Γ, ∀ c' ∈ S', c + G < c' := by
  induction S using Finset.induction_on_min with
  | empty => exact fun q _ => ⟨∅, ∅, rfl, Chain.nil q, by simp⟩
  | insert m S hm ih =>
    intro q hq
    have hqm := hq m (mem_insert_self _ _)
    by_cases h : q + G < m
    · refine ⟨∅, insert m S, by simp, Chain.nil q, fun c hc c' hc' => ?_⟩
      obtain rfl : c = q := by simpa using hc
      rcases mem_insert.1 hc' with rfl | hc'
      · exact h
      · exact h.trans (hm c' hc')
    · obtain ⟨Γ, S', rfl, hΓ, hsep⟩ := ih m hm
      refine ⟨insert m Γ, S', (insert_union _ _ _).symm, Chain.cons hqm (not_lt.1 h)
        (fun c hc => hm c (mem_union_left _ hc)) hΓ, fun c hc c' hc' => ?_⟩
      rcases mem_insert.1 hc with rfl | hc
      · have := hsep m (mem_insert_self _ _) c' hc'
        omega
      · exact hsep c hc c' hc'

/-- **A chain absorbs the factor `(1 + β) ^ |Γ|`.** -/
theorem chain_runSum_le {β : ℝ} {G₀ G : ℕ} (hG₀ : 0 < G₀) (hb : 0 < b) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hβ : 0 ≤ β) (hβb : β ≤ b / 2) (hG : G₀ * (2 / b + 1) ≤ (G : ℝ)) {q : ℤ} {Γ S : Finset ℤ} (hΓ : Chain G₀ q Γ)
    (hS : ∀ c ∈ insert q Γ, ∀ c' ∈ S, c < c') {p₀ p : ℤ} (hp₀ : p₀ ≤ p) (hp : p ≤ q) :
    (1 - (q - p : ℤ) * (b / (2 * G₀))) * ((1 + β) ^ #Γ * runSum b η G p₀ S) ≤ runSum b η G p (Γ ∪ S) := by
  have hG₀' : (0 : ℝ) < G₀ := by exact_mod_cast hG₀
  have hc : 0 < b / (2 * G₀) := by positivity
  have hR := runSum_nonneg hb.le hη G p₀ S
  induction hΓ generalizing p with
  | nil q =>
    have h1 : (0 : ℝ) ≤ (q - p : ℤ) := by exact_mod_cast sub_nonneg.2 hp
    rw [card_empty, pow_zero, one_mul, empty_union]
    refine le_trans ?_ (runSum_mono_pos hb.le hη hη1 G hp₀ S)
    nlinarith only [mul_nonneg (mul_nonneg h1 hc.le) hR]
  | @cons q m Γ h₁ h₂ h₃ hΓ ih =>
    have hmS : ∀ c ∈ Γ ∪ S, m < c := fun c hc => by
      rcases mem_union.1 hc with hc | hc
      · exact h₃ c hc
      · exact hS m (by simp) c hc
    have hS' : ∀ c ∈ insert m Γ, ∀ c' ∈ S, c < c' := fun c hc => hS c (mem_insert_of_mem hc)
    set U := (1 + β) ^ #Γ * runSum b η G p₀ S with hU
    have hU0 : 0 ≤ U := mul_nonneg (pow_nonneg (by linarith) _) hR
    set g : ℝ := 1 - (q - p : ℤ) * (b / (2 * G₀)) with hg
    have hqp : (0 : ℝ) ≤ (q - p : ℤ) := by exact_mod_cast sub_nonneg.2 hp
    have hg1 : g ≤ 1 := by rw [hg]; linarith only [mul_nonneg hqp hc.le]
    have e : (1 + β) ^ #(insert m Γ) * runSum b η G p₀ S = (1 + β) * U := by
      rw [card_insert_of_notMem fun h => lt_irrefl _ (h₃ m h), pow_succ, hU]
      ring
    rw [e, insert_union]
    rcases le_or_gt g 0 with hg0 | hg0
    · exact (mul_nonpos_of_nonpos_of_nonneg hg0 (mul_nonneg (by linarith) hU0)).trans
        (runSum_nonneg hb.le hη G p _)
    have hmp : m ≤ p + G := by
      have h1 : ((q - p : ℤ) : ℝ) * b < 2 * G₀ := by
        have h2 : ((q - p : ℤ) : ℝ) * (b / (2 * G₀)) < 1 := by rw [hg] at hg0; linarith only [hg0]
        rwa [mul_div_assoc', div_lt_one (by positivity)] at h2
      have h3 : ((q - p : ℤ) : ℝ) < G₀ * (2 / b) := by
        rw [mul_div_assoc', lt_div_iff₀ hb]; linarith only [h1]
      have h4 : ((q - p : ℤ) : ℝ) + G₀ < G := by linarith only [h3, hG]
      have h5 : q - p + (G₀ : ℤ) < G := by exact_mod_cast h4
      omega
    rw [runSum_insert G (by omega) hmS, ite_eq_right (by omega), mul_one]
    have i1 := ih hS' hp₀ (by omega : p ≤ m)
    have i2 := ih hS' (by omega : p₀ ≤ m) le_rfl
    rw [sub_self, Int.cast_zero, zero_mul, sub_zero, one_mul] at i2
    have h6 : ((m - p : ℤ) : ℝ) * (b / (2 * G₀)) ≤ (q - p : ℤ) * (b / (2 * G₀)) + b / 2 := by
      have h7 : ((m - p : ℤ) : ℝ) ≤ (q - p : ℤ) + G₀ := by exact_mod_cast (by omega : m - p ≤ q - p + G₀)
      have h8 := mul_le_mul_of_nonneg_right h7 hc.le
      have h9 : (G₀ : ℝ) * (b / (2 * G₀)) = b / 2 := by field_simp
      linarith only [h8, h9]
    have h7 : g * (1 + β) ≤ 1 - (m - p : ℤ) * (b / (2 * G₀)) + b := by
      have h8 : g * β ≤ b / 2 := (mul_le_of_le_one_left hβ hg1).trans hβb
      linarith only [h6, h8, hg]
    have h8 := mul_le_mul_of_nonneg_right h7 hU0
    have h9 := mul_le_mul_of_nonneg_left i2 hb.le
    linarith only [i1, h8, h9]

/-! ## The value of the sum -/

/-- `runSum b η G p S ≤ (1 + 2 b η) ^ |S| (1 + 2 b N)`, where `N` is the number of elements of `S` up to `p + G`. -/
theorem runSum_le_aux (hb : 0 ≤ b) (hη : 0 ≤ η) {G : ℕ} (hG : 2 * b * G ≤ 1) (S : Finset ℤ) :
    ∀ p, (∀ c ∈ S, p < c) →
      runSum b η G p S ≤ (1 + 2 * b * η) ^ #S * (1 + 2 * b * #(S.filter (· ≤ p + G))) := by
  have hbη : 0 ≤ 2 * b * η := by positivity
  induction S using Finset.induction_on_min with
  | empty => exact fun p _ => by simp [runSum_empty]
  | insert m S hm ih =>
    intro p hp
    have hmS : m ∉ S := fun h => lt_irrefl _ (hm m h)
    have hpm := hp m (mem_insert_self _ _)
    have hA : 1 ≤ (1 + 2 * b * η) ^ #S := one_le_pow₀ (by linarith)
    set A := (1 + 2 * b * η) ^ #S
    have i1 := ih p fun c hc => hp c (mem_insert_of_mem hc)
    have i2 : runSum b η G m S ≤ A * 2 := by
      refine (ih m hm).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have hc : #(S.filter (· ≤ m + G)) ≤ G := by
        refine (card_le_card (t := Ioc m (m + G)) fun c hc => ?_).trans (by simp)
        obtain ⟨h1, h2⟩ := mem_filter.1 hc
        exact mem_Ioc.2 ⟨hm c h1, h2⟩
      have hc' : (#(S.filter (· ≤ m + G)) : ℝ) ≤ G := by exact_mod_cast hc
      have := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2 * b)
      linarith
    rw [runSum_insert G hpm.le hm, card_insert_of_notMem hmS, pow_succ]
    split_ifs with h
    · have e1 : S.filter (· ≤ p + G) = ∅ := filter_eq_empty_iff.2 fun c hc h' => by have := hm c hc; omega
      have e2 : (insert m S).filter (· ≤ p + G) = ∅ := filter_eq_empty_iff.2 fun c hc h' => by
        rcases mem_insert.1 hc with rfl | hc
        · omega
        · have := hm c hc; omega
      rw [e1, card_empty, Nat.cast_zero, mul_zero, add_zero, mul_one] at i1
      rw [e2, card_empty, Nat.cast_zero, mul_zero, add_zero, mul_one]
      have := mul_le_mul_of_nonneg_left i2 (mul_nonneg hb hη)
      linarith
    · rw [filter_insert, ite_eq_left (by omega), card_insert_of_notMem fun h => hmS (mem_filter.1 h).1, mul_one]
      have h1 := mul_le_mul_of_nonneg_left i2 hb
      push_cast
      have h2 : A * (1 + 2 * b * (#(S.filter (· ≤ p + G)) + 1)) ≤
          A * (1 + 2 * b * η) * (1 + 2 * b * (#(S.filter (· ≤ p + G)) + 1)) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) (by linarith)) (by positivity)
      linarith

/-- If `S` begins after `p + G` and `2 b G ≤ 1`, then `runSum b η G p S ≤ (1 + 2 b η) ^ |S|`. -/
theorem runSum_le (hb : 0 ≤ b) (hη : 0 ≤ η) {G : ℕ} (hG : 2 * b * G ≤ 1) {S : Finset ℤ} {p : ℤ}
    (hp : ∀ c ∈ S, p + G < c) : runSum b η G p S ≤ (1 + 2 * b * η) ^ #S := by
  have h := runSum_le_aux hb hη hG S p fun c hc => by have := hp c hc; omega
  rwa [filter_eq_empty_iff.2 fun c hc => (hp c hc).not_ge, card_empty, Nat.cast_zero, mul_zero, add_zero,
    mul_one] at h

end StrongKDesign.BrickWalls

end
