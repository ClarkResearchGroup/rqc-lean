import Designs.TwoCopies.VoterReduction.SupportChainDefs

/-!
# Graphical representation of the support chain and the biased voter model

Note `Designs/TwoCopies/note/strong_additive.md`, Section 3. Each gate `e = (i, j)` carries a mark `mk : Mark = Fin 3`
(`0` = "or" w.p. `a`, `1` = "keep i" w.p. `b`, `2` = "keep j" w.p. `b`). Under a mark the support chain and the voter
model are deterministic maps `gateS e mk`, `gateD e mk` of `Finset (Fin n)`; their compositions are `suppMap S m`
(reverse firing order) and `voterMap S m` (firing order) for a mark sequence `m : Fin L → Mark`.

## Main results

* `suppKernel_sum`, `voterKernel_sum`: `∑ T', k_S(T, T') φ T' = E_m φ(suppMap S m T)` and the same for the voter
  kernel, where `E_m` is the expectation `markEx q L` over i.i.d. marks.
* `duality` (note (3.1)): `suppMap S m T` meets `B` iff `T` meets `voterMap S m B`, for every mark sequence.
* `pihat_stationary`: `∑ T, pihat T k_S(T, T') = pihat T'`, and `sum_pihat`: `∑ T, pihat T = 1`.
-/

noncomputable section

open Finset

namespace StrongDesign

namespace Graphical

variable {n : ℕ}

/-! ## Marks and their weights -/

/-- Marks of a gate: `0` = or, `1` = keep the first site, `2` = keep the second site. -/
abbrev Mark := Fin 3

/-- Weight of a mark: `a, b, b`. -/
def wt (q : ℕ) : Mark → ℝ := ![coefA q, coefB q, coefB q]

theorem coefA_add_two_coefB (q : ℕ) : coefA q + coefB q + coefB q = 1 := by
  unfold coefA coefB
  have : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem coefP_eq (q : ℕ) : coefP q = coefA q + coefB q := by
  unfold coefP coefA coefB
  have : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem one_sub_coefP (q : ℕ) : 1 - coefP q = coefB q := by
  have h := coefA_add_two_coefB q
  rw [coefP_eq]
  linarith

theorem coefA_eq_mul (q : ℕ) : coefA q = ((q : ℝ) ^ 2 - 1) * coefB q := by
  unfold coefA coefB
  ring

theorem coefB_nonneg (q : ℕ) : 0 ≤ coefB q := by
  unfold coefB
  positivity

theorem coefA_nonneg {q : ℕ} (hq : 1 ≤ q) : 0 ≤ coefA q := by
  rw [coefA_eq_mul]
  have : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact mul_nonneg (by nlinarith) (coefB_nonneg q)

theorem wt_nonneg {q : ℕ} (hq : 1 ≤ q) (mk : Mark) : 0 ≤ wt q mk := by
  fin_cases mk
  · exact coefA_nonneg hq
  · exact coefB_nonneg q
  · exact coefB_nonneg q

theorem sum_wt (q : ℕ) : ∑ mk, wt q mk = 1 := by
  rw [Fin.sum_univ_three]
  simpa [wt] using coefA_add_two_coefB q

/-! ## Sets split along a gate -/

/-- `T` with the two sites of `e` removed. -/
def rest (e : Edge n) (T : Finset (Fin n)) : Finset (Fin n) := T.filter fun x => x ≠ e.1.1 ∧ x ≠ e.1.2

/-- The indicator of `setPair e u v T`. -/
def pairBit (e : Edge n) (u v : Bool) (T : Finset (Fin n)) (x : Fin n) : Bool :=
  if x = e.1.1 then u else if x = e.1.2 then v else decide (x ∈ T)

/-- `T` with the first site of `e` set to `u` and the second to `v`. -/
def setPair (e : Edge n) (u v : Bool) (T : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => pairBit e u v T x = true

theorem mem_setPair_fst (e : Edge n) (u v : Bool) (T : Finset (Fin n)) :
    e.1.1 ∈ setPair e u v T ↔ u = true := by
  simp [setPair, pairBit]

theorem mem_setPair_snd (e : Edge n) (u v : Bool) (T : Finset (Fin n)) :
    e.1.2 ∈ setPair e u v T ↔ v = true := by
  simp [setPair, pairBit, Ne.symm e.2]

theorem mem_setPair_of_ne (e : Edge n) (u v : Bool) (T : Finset (Fin n)) {x : Fin n} (h1 : x ≠ e.1.1)
    (h2 : x ≠ e.1.2) : x ∈ setPair e u v T ↔ x ∈ T := by
  simp [setPair, pairBit, h1, h2]

theorem ext_pair (e : Edge n) {T T' : Finset (Fin n)} :
    T = T' ↔ rest e T = rest e T' ∧ (e.1.1 ∈ T ↔ e.1.1 ∈ T') ∧ (e.1.2 ∈ T ↔ e.1.2 ∈ T') := by
  constructor
  · rintro rfl
    exact ⟨rfl, Iff.rfl, Iff.rfl⟩
  · rintro ⟨h, hi, hj⟩
    ext x
    by_cases h1 : x = e.1.1
    · subst h1; exact hi
    by_cases h2 : x = e.1.2
    · subst h2; exact hj
    have hx := congrArg (fun A => x ∈ A) h
    simpa [rest, h1, h2] using hx

theorem rest_setPair (e : Edge n) (u v : Bool) (T : Finset (Fin n)) : rest e (setPair e u v T) = rest e T := by
  ext x
  by_cases h1 : x = e.1.1
  · simp [rest, h1]
  by_cases h2 : x = e.1.2
  · simp [rest, h2]
  simp [rest, h1, h2, mem_setPair_of_ne e u v T h1 h2]

theorem setPair_eq_iff (e : Edge n) (u v : Bool) (T T' : Finset (Fin n)) :
    setPair e u v T = T' ↔ rest e T' = rest e T ∧ (e.1.1 ∈ T' ↔ u = true) ∧ (e.1.2 ∈ T' ↔ v = true) := by
  rw [ext_pair e, rest_setPair, mem_setPair_fst, mem_setPair_snd]
  constructor
  · rintro ⟨h, hi, hj⟩; exact ⟨h.symm, hi.symm, hj.symm⟩
  · rintro ⟨h, hi, hj⟩; exact ⟨h.symm, hi.symm, hj.symm⟩

theorem card_rest (e : Edge n) (T : Finset (Fin n)) :
    T.card = (rest e T).card + (if e.1.1 ∈ T then 1 else 0) + (if e.1.2 ∈ T then 1 else 0) := by
  have hr : rest e T = (T.erase e.1.1).erase e.1.2 := by
    ext x
    simp only [rest, mem_filter, mem_erase]
    tauto
  have hj : e.1.2 ∈ T.erase e.1.1 ↔ e.1.2 ∈ T := by simp [Ne.symm e.2]
  rw [hr]
  by_cases h1 : e.1.1 ∈ T <;> by_cases h2 : e.1.2 ∈ T
  · simp only [h1, h2, ↓reduceIte]
    have := card_erase_add_one (hj.2 h2)
    have := card_erase_add_one h1
    omega
  · simp only [h1, h2, ↓reduceIte]
    rw [erase_eq_of_notMem (fun h => h2 (hj.1 h))]
    have := card_erase_add_one h1
    omega
  · simp only [h1, h2, ↓reduceIte]
    rw [erase_eq_of_notMem h1]
    have := card_erase_add_one h2
    omega
  · simp only [h1, h2, ↓reduceIte]
    rw [erase_eq_of_notMem h1, erase_eq_of_notMem h2]
    rfl

theorem card_setPair (e : Edge n) (u v : Bool) (T : Finset (Fin n)) :
    (setPair e u v T).card = (rest e T).card + (if u = true then 1 else 0) + (if v = true then 1 else 0) := by
  rw [card_rest e (setPair e u v T), rest_setPair]
  simp only [mem_setPair_fst, mem_setPair_snd]

theorem insert_insert_eq (e : Edge n) (T : Finset (Fin n)) :
    insert e.1.1 (insert e.1.2 T) = setPair e true true T := by
  rw [eq_comm, setPair_eq_iff]
  refine ⟨?_, by simp, by simp⟩
  ext x; simp only [rest, mem_filter, mem_insert]; tauto

theorem insert_erase_eq₁ (e : Edge n) (T : Finset (Fin n)) :
    insert e.1.1 (T.erase e.1.2) = setPair e true false T := by
  rw [eq_comm, setPair_eq_iff]
  refine ⟨?_, by simp, by simp [Ne.symm e.2]⟩
  ext x; simp only [rest, mem_filter, mem_insert, mem_erase]; tauto

theorem insert_erase_eq₂ (e : Edge n) (T : Finset (Fin n)) :
    insert e.1.2 (T.erase e.1.1) = setPair e false true T := by
  rw [eq_comm, setPair_eq_iff]
  refine ⟨?_, by simp [e.2], by simp⟩
  ext x; simp only [rest, mem_filter, mem_insert, mem_erase]; tauto

theorem erase_erase_eq (e : Edge n) (T : Finset (Fin n)) :
    (T.erase e.1.1).erase e.1.2 = setPair e false false T := by
  rw [eq_comm, setPair_eq_iff]
  refine ⟨?_, by simp [e.2], by simp⟩
  ext x; simp only [rest, mem_filter, mem_erase]; tauto

/-! ## One gate under a mark -/

/-- The occupation of the two sites of `e` in `T`. -/
def bits (e : Edge n) (T : Finset (Fin n)) : Bool × Bool := (decide (e.1.1 ∈ T), decide (e.1.2 ∈ T))

/-- Support chain under a mark, `s = t_i ∨ t_j`: or ↦ `(s, s)`, keep i ↦ `(s, 0)`, keep j ↦ `(0, s)`. -/
def suppOut (mk : Mark) (t : Bool × Bool) : Bool × Bool :=
  ![((t.1 || t.2), (t.1 || t.2)), ((t.1 || t.2), false), (false, (t.1 || t.2))] mk

/-- Voter model under a mark: or ↦ both get `ζ_i ∨ ζ_j`, keep i ↦ both get `ζ_i`, keep j ↦ both get `ζ_j`. -/
def voterOut (mk : Mark) (t : Bool × Bool) : Bool × Bool :=
  ![((t.1 || t.2), (t.1 || t.2)), (t.1, t.1), (t.2, t.2)] mk

/-- One gate of the support chain under the mark `mk`. -/
def gateS (e : Edge n) (mk : Mark) (T : Finset (Fin n)) : Finset (Fin n) :=
  setPair e (suppOut mk (bits e T)).1 (suppOut mk (bits e T)).2 T

/-- One gate of the voter model under the mark `mk`. -/
def gateD (e : Edge n) (mk : Mark) (D : Finset (Fin n)) : Finset (Fin n) :=
  setPair e (voterOut mk (bits e D)).1 (voterOut mk (bits e D)).2 D

theorem suppGate_eq_sum (q : ℕ) (e : Edge n) (T T' : Finset (Fin n)) :
    suppGate q e T T' = ∑ mk, wt q mk * if gateS e mk T = T' then 1 else 0 := by
  have hs := coefA_add_two_coefB q
  rw [Fin.sum_univ_three]
  simp only [gateS, setPair_eq_iff, suppGate, insert_insert_eq, insert_erase_eq₁, insert_erase_eq₂,
    @eq_comm _ T' (setPair _ _ _ _), ext_pair e (T := T')]
  by_cases hR : rest e T' = rest e T
  · by_cases h1 : e.1.1 ∈ T <;> by_cases h2 : e.1.2 ∈ T <;> by_cases h3 : e.1.1 ∈ T' <;>
      by_cases h4 : e.1.2 ∈ T' <;> simp [hR, h1, h2, h3, h4, bits, suppOut, wt]
    all_goals linarith
  · simp [hR]

theorem voterGate_eq_sum (q : ℕ) (e : Edge n) (D D' : Finset (Fin n)) :
    voterGate q e D D' = ∑ mk, wt q mk * if gateD e mk D = D' then 1 else 0 := by
  have hs := coefA_add_two_coefB q
  have hp := coefP_eq q
  have hb := one_sub_coefP q
  rw [Fin.sum_univ_three]
  simp only [gateD, setPair_eq_iff, voterGate, insert_insert_eq, erase_erase_eq,
    @eq_comm _ D' (setPair _ _ _ _), ext_pair e (T := D')]
  by_cases hR : rest e D' = rest e D
  · by_cases h1 : e.1.1 ∈ D <;> by_cases h2 : e.1.2 ∈ D <;> by_cases h3 : e.1.1 ∈ D' <;>
      by_cases h4 : e.1.2 ∈ D' <;> simp [hR, h1, h2, h3, h4, bits, voterOut, wt]
    all_goals linarith
  · simp [hR]

/-! ## Mark sequences -/

/-- Weight of a mark sequence: `∏ k, wt (m k)`. -/
def wtSeq (q : ℕ) {L : ℕ} (m : Fin L → Mark) : ℝ := ∏ k, wt q (m k)

/-- Expectation over i.i.d. marks. -/
def markEx (q L : ℕ) (F : (Fin L → Mark) → ℝ) : ℝ := ∑ m, wtSeq q m * F m

theorem wtSeq_nonneg {q : ℕ} (hq : 1 ≤ q) {L : ℕ} (m : Fin L → Mark) : 0 ≤ wtSeq q m :=
  prod_nonneg fun k _ => wt_nonneg hq (m k)

theorem markEx_succ (q L : ℕ) (F : (Fin (L + 1) → Mark) → ℝ) :
    markEx q (L + 1) F = ∑ mk, wt q mk * markEx q L (fun m' => F (Fin.cons mk m')) := by
  unfold markEx wtSeq
  rw [← (Fin.consEquiv fun _ => Mark).sum_comp, Fintype.sum_prod_type]
  simp [Fin.prod_univ_succ, Finset.mul_sum, mul_assoc, Fin.consEquiv]

theorem markEx_sum_comm (q L : ℕ) (G : Mark → (Fin L → Mark) → ℝ) :
    markEx q L (fun m => ∑ mk, wt q mk * G mk m) = ∑ mk, wt q mk * markEx q L (G mk) := by
  unfold markEx
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mk _ => Finset.sum_congr rfl fun m _ => ?_
  ring

theorem markEx_one (q : ℕ) : ∀ L : ℕ, markEx q L (fun _ => 1) = 1
  | 0 => by simp [markEx, wtSeq]
  | L + 1 => by
    rw [markEx_succ]
    simp only [markEx_one q L, mul_one, sum_wt]

theorem markEx_mono {q : ℕ} (hq : 1 ≤ q) {L : ℕ} {F G : (Fin L → Mark) → ℝ} (h : ∀ m, F m ≤ G m) :
    markEx q L F ≤ markEx q L G :=
  sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m) (wtSeq_nonneg hq m)

theorem markEx_sub (q L : ℕ) (F G : (Fin L → Mark) → ℝ) :
    markEx q L (fun m => F m - G m) = markEx q L F - markEx q L G := by
  unfold markEx
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

theorem markEx_const_mul (q L : ℕ) (c : ℝ) (F : (Fin L → Mark) → ℝ) :
    markEx q L (fun m => c * F m) = c * markEx q L F := by
  unfold markEx
  rw [mul_sum]
  exact sum_congr rfl fun m _ => by ring

theorem markEx_const (q L : ℕ) (c : ℝ) : markEx q L (fun _ => c) = c := by
  have h := markEx_const_mul q L c (fun _ => 1)
  simp only [mul_one, markEx_one] at h
  exact h

/-! ## Compositions of gates -/

/-- The support chain under the marks `m`: `X_{e_1} ∘ ⋯ ∘ X_{e_L}` (the last gate is applied first). -/
def suppMap : {L : ℕ} → (Fin L → Edge n) → (Fin L → Mark) → Finset (Fin n) → Finset (Fin n)
  | 0, _, _, T => T
  | _ + 1, S, m, T => gateS (S 0) (m 0) (suppMap (fun k => S k.succ) (fun k => m k.succ) T)

/-- The voter model under the marks `m`: `D_{e_L} ∘ ⋯ ∘ D_{e_1}` (firing order). -/
def voterMap : {L : ℕ} → (Fin L → Edge n) → (Fin L → Mark) → Finset (Fin n) → Finset (Fin n)
  | 0, _, _, D => D
  | _ + 1, S, m, D => voterMap (fun k => S k.succ) (fun k => m k.succ) (gateD (S 0) (m 0) D)

theorem suppKernel_succ (q : ℕ) {L : ℕ} (S : Fin (L + 1) → Edge n) :
    suppKernel q S = suppKernel q (fun k => S k.succ) * suppGate q (S 0) := by
  simp [suppKernel, List.ofFn_succ, List.reverse_cons, List.prod_append]

theorem voterKernel_succ (q : ℕ) {L : ℕ} (S : Fin (L + 1) → Edge n) :
    voterKernel q S = voterGate q (S 0) * voterKernel q (fun k => S k.succ) := by
  simp [voterKernel, List.ofFn_succ]

theorem suppGate_sum (q : ℕ) (e : Edge n) (T : Finset (Fin n)) (φ : Finset (Fin n) → ℝ) :
    ∑ T', suppGate q e T T' * φ T' = ∑ mk, wt q mk * φ (gateS e mk T) := by
  simp_rw [suppGate_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mk _ => ?_
  simp only [mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem voterGate_sum (q : ℕ) (e : Edge n) (D : Finset (Fin n)) (φ : Finset (Fin n) → ℝ) :
    ∑ D', voterGate q e D D' * φ D' = ∑ mk, wt q mk * φ (gateD e mk D) := by
  simp_rw [voterGate_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mk _ => ?_
  simp only [mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- Graphical representation of the support chain. -/
theorem suppKernel_sum (q : ℕ) : ∀ {L : ℕ} (S : Fin L → Edge n) (T : Finset (Fin n)) (φ : Finset (Fin n) → ℝ),
    ∑ T', suppKernel q S T T' * φ T' = markEx q L (fun m => φ (suppMap S m T))
  | 0, S, T, φ => by simp [suppKernel, markEx, wtSeq, suppMap, Matrix.one_apply]
  | L + 1, S, T, φ => by
    rw [suppKernel_succ]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, suppGate_sum]
    rw [suppKernel_sum q (fun k => S k.succ) T (fun U => ∑ mk, wt q mk * φ (gateS (S 0) mk U)),
      markEx_sum_comm, markEx_succ]
    simp [suppMap]

/-- Graphical representation of the voter model. -/
theorem voterKernel_sum (q : ℕ) : ∀ {L : ℕ} (S : Fin L → Edge n) (D : Finset (Fin n)) (φ : Finset (Fin n) → ℝ),
    ∑ D', voterKernel q S D D' * φ D' = markEx q L (fun m => φ (voterMap S m D))
  | 0, S, D, φ => by simp [voterKernel, markEx, wtSeq, voterMap, Matrix.one_apply]
  | L + 1, S, D, φ => by
    rw [voterKernel_succ]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, voterKernel_sum q (fun k => S k.succ)]
    rw [voterGate_sum, markEx_succ]
    simp [voterMap]

theorem suppKernel_apply (q : ℕ) {L : ℕ} (S : Fin L → Edge n) (T T' : Finset (Fin n)) :
    suppKernel q S T T' = markEx q L (fun m => if suppMap S m T = T' then 1 else 0) := by
  have h := suppKernel_sum q S T (fun T'' => if T'' = T' then 1 else 0)
  simpa using h

theorem voterKernel_apply (q : ℕ) {L : ℕ} (S : Fin L → Edge n) (D D' : Finset (Fin n)) :
    voterKernel q S D D' = markEx q L (fun m => if voterMap S m D = D' then 1 else 0) := by
  have h := voterKernel_sum q S D (fun D'' => if D'' = D' then 1 else 0)
  simpa using h

/-! ## Duality -/

/-- `A` and `B` intersect. -/
def Meets (A B : Finset (Fin n)) : Prop := ∃ x, x ∈ A ∧ x ∈ B

theorem meets_comm (A B : Finset (Fin n)) : Meets A B ↔ Meets B A :=
  ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩

theorem meets_singleton (A : Finset (Fin n)) (y : Fin n) : Meets A {y} ↔ y ∈ A :=
  ⟨fun ⟨x, h1, h2⟩ => by rw [mem_singleton] at h2; exact h2 ▸ h1, fun h => ⟨y, h, mem_singleton_self y⟩⟩

theorem meets_setPair (e : Edge n) (u v : Bool) (T B : Finset (Fin n)) :
    Meets (setPair e u v T) B ↔ (∃ x, x ≠ e.1.1 ∧ x ≠ e.1.2 ∧ x ∈ T ∧ x ∈ B) ∨
      (u = true ∧ e.1.1 ∈ B) ∨ (v = true ∧ e.1.2 ∈ B) := by
  constructor
  · rintro ⟨x, hx, hB⟩
    by_cases h1 : x = e.1.1
    · subst h1; exact Or.inr (Or.inl ⟨(mem_setPair_fst e u v T).1 hx, hB⟩)
    by_cases h2 : x = e.1.2
    · subst h2; exact Or.inr (Or.inr ⟨(mem_setPair_snd e u v T).1 hx, hB⟩)
    exact Or.inl ⟨x, h1, h2, (mem_setPair_of_ne e u v T h1 h2).1 hx, hB⟩
  · rintro (⟨x, h1, h2, hT, hB⟩ | ⟨hu, hB⟩ | ⟨hv, hB⟩)
    · exact ⟨x, (mem_setPair_of_ne e u v T h1 h2).2 hT, hB⟩
    · exact ⟨_, (mem_setPair_fst e u v T).2 hu, hB⟩
    · exact ⟨_, (mem_setPair_snd e u v T).2 hv, hB⟩

theorem gate_duality (e : Edge n) (mk : Mark) (T B : Finset (Fin n)) :
    Meets (gateS e mk T) B ↔ Meets T (gateD e mk B) := by
  rw [gateS, gateD, meets_setPair, meets_comm T, meets_setPair]
  have hE : (∃ x, x ≠ e.1.1 ∧ x ≠ e.1.2 ∧ x ∈ T ∧ x ∈ B) ↔
      (∃ x, x ≠ e.1.1 ∧ x ≠ e.1.2 ∧ x ∈ B ∧ x ∈ T) := exists_congr fun x => by tauto
  rw [hE]
  apply or_congr Iff.rfl
  fin_cases mk <;> by_cases h1 : e.1.1 ∈ T <;> by_cases h2 : e.1.2 ∈ T <;> by_cases h3 : e.1.1 ∈ B <;>
    by_cases h4 : e.1.2 ∈ B <;> simp [suppOut, voterOut, bits, h1, h2, h3, h4]

/-- Duality (note (3.1)): `X_end(T)` meets `B` iff `T` meets `D_end(B)`, under the same marks. -/
theorem duality : ∀ {L : ℕ} (S : Fin L → Edge n) (m : Fin L → Mark) (T B : Finset (Fin n)),
    Meets (suppMap S m T) B ↔ Meets T (voterMap S m B)
  | 0, S, m, T, B => by simp [suppMap, voterMap]
  | L + 1, S, m, T, B => by
    simp only [suppMap, voterMap]
    rw [gate_duality, duality]

/-! ## Stationarity of `pihat` -/

/-- The unnormalized product weight `(q² − 1)^{|T|}`. -/
def rho (q : ℕ) (T : Finset (Fin n)) : ℝ := ((q : ℝ) ^ 2 - 1) ^ T.card

theorem suppGate_detailed (q : ℕ) (e : Edge n) (T T' : Finset (Fin n)) :
    rho q T * suppGate q e T T' = rho q T' * suppGate q e T' T := by
  have hA := coefA_eq_mul q
  rw [suppGate_eq_sum, suppGate_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [gateS, setPair_eq_iff, rho]
  rw [card_rest e T, card_rest e T']
  by_cases hR : rest e T' = rest e T
  · rw [hR]
    by_cases h1 : e.1.1 ∈ T <;> by_cases h2 : e.1.2 ∈ T <;> by_cases h3 : e.1.1 ∈ T' <;>
      by_cases h4 : e.1.2 ∈ T' <;> simp [h1, h2, h3, h4, bits, suppOut, wt, hA, pow_add] <;> ring
  · have hR' : rest e T ≠ rest e T' := Ne.symm hR
    simp [hR, hR']

theorem suppGate_row (q : ℕ) (e : Edge n) (T : Finset (Fin n)) : ∑ T', suppGate q e T T' = 1 := by
  have h := suppGate_sum q e T (fun _ => 1)
  simp only [mul_one, sum_wt] at h
  exact h

theorem rho_stationary (q : ℕ) (e : Edge n) (T' : Finset (Fin n)) :
    ∑ T, rho q T * suppGate q e T T' = rho q T' := by
  simp_rw [suppGate_detailed q e _ T']
  rw [← mul_sum, suppGate_row, mul_one]

theorem empty_stationary (q : ℕ) (e : Edge n) (T' : Finset (Fin n)) :
    ∑ T : Finset (Fin n), (if T = ∅ then 1 else 0) * suppGate q e T T' = if T' = ∅ then 1 else 0 := by
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  unfold suppGate
  simp

theorem pihat_eq (q : ℕ) (T : Finset (Fin n)) :
    pihat q n T = (rho q T - if T = ∅ then 1 else 0) / ((q : ℝ) ^ (2 * n) - 1) := by
  unfold pihat rho
  split_ifs with h
  · subst h; simp
  · simp

theorem pihat_stationary_gate (q : ℕ) (e : Edge n) (T' : Finset (Fin n)) :
    ∑ T, pihat q n T * suppGate q e T T' = pihat q n T' := by
  simp_rw [pihat_eq, div_mul_eq_mul_div, ← sum_div, sub_mul, sum_sub_distrib, rho_stationary, empty_stationary]

/-- `pihat` is stationary for the support chain. -/
theorem pihat_stationary (q : ℕ) : ∀ {L : ℕ} (S : Fin L → Edge n) (T' : Finset (Fin n)),
    ∑ T, pihat q n T * suppKernel q S T T' = pihat q n T'
  | 0, S, T' => by simp [suppKernel, Matrix.one_apply]
  | L + 1, S, T' => by
    rw [suppKernel_succ]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, pihat_stationary q (fun k => S k.succ)]
    exact pihat_stationary_gate q (S 0) T'

theorem sum_rho (q : ℕ) : ∑ T : Finset (Fin n), rho q T = ((q : ℝ) ^ 2) ^ n := by
  have h := Fin.sum_pow_mul_eq_add_pow (n := n) ((q : ℝ) ^ 2 - 1) 1
  simp only [one_pow, mul_one, sub_add_cancel] at h
  exact h

theorem sum_pihat {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : ∑ T : Finset (Fin n), pihat q n T = 1 := by
  simp_rw [pihat_eq, ← sum_div, sum_sub_distrib, sum_rho, sum_ite_eq', mem_univ, ite_true]
  have h : (1 : ℝ) < (q : ℝ) ^ (2 * n) := by
    have : (1 : ℝ) < q := by exact_mod_cast hq
    exact one_lt_pow₀ this (by omega)
  rw [← pow_mul, div_self (by linarith)]

theorem pihat_nonneg {q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (T : Finset (Fin n)) : 0 ≤ pihat q n T := by
  unfold pihat
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h : (1 : ℝ) < (q : ℝ) ^ (2 * n) := one_lt_pow₀ (by linarith) (by omega)
  split_ifs
  · exact le_rfl
  · exact div_nonneg (pow_nonneg (by nlinarith) _) (by linarith)

end Graphical

end StrongDesign
