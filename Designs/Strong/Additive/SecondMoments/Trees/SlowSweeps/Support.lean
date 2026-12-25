import Designs.TwoCopies.VoterReduction.VoterBounds

/-!
# The support process along a gate word, and activity counts at an edge

Used by `Recursion.lean`. A word is a list of gates in the order in which the support chain processes them
(head first). `tsEx q w φ T` is the expectation of `φ` of the final support, started at `T`. `tsPre q f v w T` is the
expected number of gates of `w` on the edge `f` just before which `v` is occupied, and `tsPost` the same just after.

## Main results

* `tsPost_le_add`: `Z_c ≤ p (Y_v + Y_c)` on the edge `{v, c}`, `p = q²/(q² + 1)`.
* `tsPre_le_post_prev`: if the gates at `v` occur in the cyclic order `f 0, …, f d`, then the occupation of `v` just
  before the gates on `f j` is bounded by its occupation just after the gates on `f (j − 1)`.
-/

open Finset

noncomputable section

namespace StrongDesign.TreeSlow

open StrongDesign StrongDesign.Graphical

variable {n q : ℕ}

/-- The unordered pair of sites of a gate. -/
abbrev es (e : Edge n) : Sym2 (Fin n) := s(e.1.1, e.1.2)

/-- Expectation of `φ(final support)` along the word `w` from `T`. -/
def tsEx (q : ℕ) : List (Edge n) → (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ
  | [], φ, T => φ T
  | e :: w, φ, T => ∑ mk, wt q mk * tsEx q w φ (gateS e mk T)

/-- Expected number of gates of `w` on the edge `f` just before which `v` is occupied. -/
def tsPre (q : ℕ) (f : Sym2 (Fin n)) (v : Fin n) : List (Edge n) → Finset (Fin n) → ℝ
  | [], _ => 0
  | e :: w, T => (if es e = f ∧ v ∈ T then 1 else 0) + ∑ mk, wt q mk * tsPre q f v w (gateS e mk T)

/-- Expected number of gates of `w` on the edge `f` just after which `v` is occupied. -/
def tsPost (q : ℕ) (f : Sym2 (Fin n)) (v : Fin n) : List (Edge n) → Finset (Fin n) → ℝ
  | [], _ => 0
  | e :: w, T => ∑ mk, wt q mk *
      ((if es e = f ∧ v ∈ gateS e mk T then 1 else 0) + tsPost q f v w (gateS e mk T))

/-! ## Averages over marks -/

theorem avg_mono (hq : 1 ≤ q) {a b : Mark → ℝ} (h : ∀ mk, a mk ≤ b mk) :
    ∑ mk, wt q mk * a mk ≤ ∑ mk, wt q mk * b mk :=
  sum_le_sum fun mk _ => mul_le_mul_of_nonneg_left (h mk) (wt_nonneg hq mk)

theorem avg_const (c : ℝ) : ∑ mk, wt q mk * c = c := by
  rw [← Finset.sum_mul, sum_wt, one_mul]

theorem avg_add (a b : Mark → ℝ) :
    ∑ mk, wt q mk * (a mk + b mk) = ∑ mk, wt q mk * a mk + ∑ mk, wt q mk * b mk := by
  simp only [mul_add, sum_add_distrib]

theorem avg_const_mul (c : ℝ) (a : Mark → ℝ) :
    ∑ mk, wt q mk * (c * a mk) = c * ∑ mk, wt q mk * a mk := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-! ## `tsEx` -/

theorem tsEx_mono (hq : 1 ≤ q) {φ ψ : Finset (Fin n) → ℝ} (h : ∀ T, φ T ≤ ψ T) :
    ∀ (w : List (Edge n)) (T : Finset (Fin n)), tsEx q w φ T ≤ tsEx q w ψ T
  | [], T => h T
  | _ :: w, _ => avg_mono hq fun _ => tsEx_mono hq h w _

theorem tsEx_const (c : ℝ) : ∀ (w : List (Edge n)) (T : Finset (Fin n)), tsEx q w (fun _ => c) T = c
  | [], _ => rfl
  | e :: w, T => by
    simp only [tsEx, tsEx_const c w]
    exact avg_const c

theorem tsEx_add (φ ψ : Finset (Fin n) → ℝ) : ∀ (w : List (Edge n)) (T : Finset (Fin n)),
    tsEx q w (fun U => φ U + ψ U) T = tsEx q w φ T + tsEx q w ψ T
  | [], _ => rfl
  | e :: w, T => by
    simp only [tsEx, tsEx_add φ ψ w, avg_add]

theorem tsEx_const_mul (c : ℝ) (φ : Finset (Fin n) → ℝ) : ∀ (w : List (Edge n)) (T : Finset (Fin n)),
    tsEx q w (fun U => c * φ U) T = c * tsEx q w φ T
  | [], _ => rfl
  | e :: w, T => by
    simp only [tsEx, tsEx_const_mul c φ w, avg_const_mul]

theorem tsEx_append (φ : Finset (Fin n) → ℝ) : ∀ (w₁ w₂ : List (Edge n)) (T : Finset (Fin n)),
    tsEx q (w₁ ++ w₂) φ T = tsEx q w₁ (tsEx q w₂ φ) T
  | [], _, _ => rfl
  | e :: w₁, w₂, T => by
    simp only [List.cons_append, tsEx, tsEx_append φ w₁ w₂]

/-! ## Counts -/

theorem tsPre_nonneg (hq : 1 ≤ q) (f : Sym2 (Fin n)) (v : Fin n) :
    ∀ (w : List (Edge n)) (T : Finset (Fin n)), 0 ≤ tsPre q f v w T
  | [], _ => le_rfl
  | e :: w, T => by
    refine add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun mk _ => ?_)
    exact mul_nonneg (wt_nonneg hq mk) (tsPre_nonneg hq f v w _)

theorem tsPost_nonneg (hq : 1 ≤ q) (f : Sym2 (Fin n)) (v : Fin n) :
    ∀ (w : List (Edge n)) (T : Finset (Fin n)), 0 ≤ tsPost q f v w T
  | [], _ => le_rfl
  | e :: w, T => by
    refine sum_nonneg fun mk _ => mul_nonneg (wt_nonneg hq mk) (add_nonneg (by split_ifs <;> norm_num) ?_)
    exact tsPost_nonneg hq f v w _

theorem tsPre_append (f : Sym2 (Fin n)) (v : Fin n) : ∀ (w₁ w₂ : List (Edge n)) (T : Finset (Fin n)),
    tsPre q f v (w₁ ++ w₂) T = tsPre q f v w₁ T + tsEx q w₁ (tsPre q f v w₂) T
  | [], _, _ => by simp [tsPre, tsEx]
  | e :: w₁, w₂, T => by
    simp only [List.cons_append, tsPre, tsEx, tsPre_append f v w₁ w₂, avg_add]
    ring

theorem tsPost_append (f : Sym2 (Fin n)) (v : Fin n) : ∀ (w₁ w₂ : List (Edge n)) (T : Finset (Fin n)),
    tsPost q f v (w₁ ++ w₂) T = tsPost q f v w₁ T + tsEx q w₁ (tsPost q f v w₂) T
  | [], _, _ => by simp [tsPost, tsEx]
  | e :: w₁, w₂, T => by
    simp only [List.cons_append, tsPost, tsEx, tsPost_append f v w₁ w₂, avg_add]
    ring

theorem tsPre_le_count (hq : 1 ≤ q) (f : Sym2 (Fin n)) (v : Fin n) :
    ∀ (w : List (Edge n)) (T : Finset (Fin n)), tsPre q f v w T ≤ (w.map es).count f
  | [], _ => by simp [tsPre]
  | e :: w, T => by
    have h := avg_mono hq fun mk => tsPre_le_count hq f v w (gateS e mk T)
    rw [avg_const] at h
    have h1 : (if es e = f ∧ v ∈ T then (1 : ℝ) else 0) ≤ if es e = f then 1 else 0 := by
      split_ifs <;> simp_all
    simp only [tsPre, List.map_cons, List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    linarith

theorem tsPost_le_count (hq : 1 ≤ q) (f : Sym2 (Fin n)) (v : Fin n) :
    ∀ (w : List (Edge n)) (T : Finset (Fin n)), tsPost q f v w T ≤ (w.map es).count f
  | [], _ => by simp [tsPost]
  | e :: w, T => by
    have h : ∀ mk, (if es e = f ∧ v ∈ gateS e mk T then (1 : ℝ) else 0) + tsPost q f v w (gateS e mk T) ≤
        (if es e = f then 1 else 0) + ((w.map es).count f : ℝ) := fun mk =>
      add_le_add (by split_ifs <;> simp_all) (tsPost_le_count hq f v w _)
    have h' := avg_mono hq h
    rw [avg_const] at h'
    simp only [tsPost, List.map_cons, List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    linarith

/-! ## One gate -/

theorem fst_mem_gateS (e : Edge n) (mk : Mark) (T : Finset (Fin n)) :
    e.1.1 ∈ gateS e mk T ↔ (e.1.1 ∈ T ∨ e.1.2 ∈ T) ∧ (mk = 0 ∨ mk = 1) := by
  rw [gateS, mem_setPair_fst]
  fin_cases mk <;> simp [suppOut, bits]

theorem snd_mem_gateS (e : Edge n) (mk : Mark) (T : Finset (Fin n)) :
    e.1.2 ∈ gateS e mk T ↔ (e.1.1 ∈ T ∨ e.1.2 ∈ T) ∧ (mk = 0 ∨ mk = 2) := by
  rw [gateS, mem_setPair_snd]
  fin_cases mk <;> simp [suppOut, bits]

theorem mem_gateS_of_notMem_es {e : Edge n} {x : Fin n} (hx : x ∉ es e) (mk : Mark) (T : Finset (Fin n)) :
    x ∈ gateS e mk T ↔ x ∈ T := by
  rw [Sym2.mem_iff, not_or] at hx
  exact mem_setPair_of_ne e _ _ T hx.1 hx.2

/-- Each site of the gate is occupied afterwards with probability `p` if the gate met the support. -/
theorem avg_mem_gateS {e : Edge n} {x : Fin n} (hx : x ∈ es e) (T : Finset (Fin n)) :
    ∑ mk, wt q mk * (if x ∈ gateS e mk T then (1 : ℝ) else 0) =
      coefP q * (if e.1.1 ∈ T ∨ e.1.2 ∈ T then 1 else 0) := by
  rw [Fin.sum_univ_three, coefP_eq]
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · simp only [fst_mem_gateS]
    by_cases h : e.1.1 ∈ T ∨ e.1.2 ∈ T <;> simp [h, wt, Fin.ext_iff]
  · simp only [snd_mem_gateS]
    by_cases h : e.1.1 ∈ T ∨ e.1.2 ∈ T <;> simp [h, wt, Fin.ext_iff]

theorem coefP_nonneg (q : ℕ) : 0 ≤ coefP q := by
  unfold coefP
  positivity

/-- On the edge `{v, c}`: `Z_c ≤ p (Y_v + Y_c)`. -/
theorem tsPost_le_add (hq : 1 ≤ q) {f : Sym2 (Fin n)} {v c : Fin n} (hf : f = s(v, c)) :
    ∀ (w : List (Edge n)) (T : Finset (Fin n)),
      tsPost q f c w T ≤ coefP q * (tsPre q f v w T + tsPre q f c w T)
  | [], _ => by simp [tsPost, tsPre]
  | e :: w, T => by
    have h := avg_mono hq fun mk => tsPost_le_add hq hf w (gateS e mk T)
    rw [avg_const_mul, avg_add] at h
    have h1 : ∑ mk, wt q mk * (if es e = f ∧ c ∈ gateS e mk T then (1 : ℝ) else 0) ≤
        coefP q * ((if es e = f ∧ v ∈ T then 1 else 0) + (if es e = f ∧ c ∈ T then 1 else 0)) := by
      by_cases he : es e = f
      · have hc : c ∈ es e := by rw [he, hf]; exact Sym2.mem_mk_right _ _
        simp only [he, true_and]
        rw [avg_mem_gateS hc]
        refine mul_le_mul_of_nonneg_left ?_ (coefP_nonneg q)
        have : (e.1.1 ∈ T ∨ e.1.2 ∈ T) → v ∈ T ∨ c ∈ T := by
          rcases Sym2.eq_iff.1 (he.trans hf) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> tauto
        by_cases h0 : e.1.1 ∈ T ∨ e.1.2 ∈ T
        · rcases this h0 with h2 | h2 <;> simp only [h0, h2, ↓reduceIte] <;> split_ifs <;> norm_num
        · simp only [h0, ↓reduceIte]
          positivity
      · simp [he]
    simp only [tsPost, tsPre, avg_add]
    linear_combination h + h1

/-- After the gate on `{v, c}` the two sites are occupied with the same probability. -/
theorem tsPost_swap {f : Sym2 (Fin n)} {v c : Fin n} (hf : f = s(v, c)) :
    ∀ (w : List (Edge n)) (T : Finset (Fin n)), tsPost q f v w T = tsPost q f c w T
  | [], _ => rfl
  | e :: w, T => by
    simp only [tsPost, tsPost_swap hf w, avg_add]
    congr 1
    by_cases he : es e = f
    · have hv : v ∈ es e := by rw [he, hf]; exact Sym2.mem_mk_left _ _
      have hc : c ∈ es e := by rw [he, hf]; exact Sym2.mem_mk_right _ _
      simp only [he, true_and]
      rw [avg_mem_gateS hv, avg_mem_gateS hc]
    · simp [he]

/-! ## The cyclic order at a vertex -/

/-- The list runs through `f` cyclically, starting at `f i`. -/
def Cyc {d : ℕ} (f : Fin (d + 1) → Sym2 (Fin n)) : Fin (d + 1) → List (Sym2 (Fin n)) → Prop
  | _, [] => True
  | i, a :: l => a = f i ∧ Cyc f (i + 1) l

open Classical in
/-- The edges of the gates of `w` at the vertex `v`. -/
noncomputable def atV (v : Fin n) (w : List (Edge n)) : List (Sym2 (Fin n)) :=
  (w.map es).filter fun z => v ∈ z

/-- The occupation of `v` just before the gates on `f j` is at most its occupation just after the gates on
`f (j − 1)`, plus the initial one. -/
theorem tsPre_le_post_prev (hq : 1 ≤ q) {d : ℕ} (hd : 1 ≤ d) {f : Fin (d + 1) → Sym2 (Fin n)}
    (hf : Function.Injective f) {v : Fin n} (hv : ∀ i, v ∈ f i) (j : Fin (d + 1)) :
    ∀ (w : List (Edge n)) (i : Fin (d + 1)), Cyc f i (atV v w) → ∀ T : Finset (Fin n),
      tsPre q (f j) v w T ≤ (if v ∈ T ∧ i = j then 1 else 0) + tsPost q (f (j - 1)) v w T
  | [], _, _, _ => by
    simp only [tsPre, tsPost, add_zero]
    split_ifs <;> norm_num
  | e :: w, i, hc, T => by
    by_cases hve : v ∈ es e
    · have : atV v (e :: w) = es e :: atV v w := by simp [atV, hve]
      rw [this] at hc
      obtain ⟨he, hc'⟩ := hc
      have h := avg_mono hq fun mk => tsPre_le_post_prev hq hd hf hv j w (i + 1) hc' (gateS e mk T)
      have hprev : j ≠ j - 1 := by
        intro h
        have h1 : (1 : Fin (d + 1)) = 0 := by
          have := sub_eq_self.1 h.symm
          exact this
        rw [Fin.one_eq_zero_iff] at h1
        omega
      have hL : (if es e = f j ∧ v ∈ T then (1 : ℝ) else 0) = if v ∈ T ∧ i = j then 1 else 0 := by
        rw [he]
        simp only [hf.eq_iff, and_comm]
      have hR : ∀ mk, (if i + 1 = j ∧ v ∈ gateS e mk T then (1 : ℝ) else 0) =
          if es e = f (j - 1) ∧ v ∈ gateS e mk T then 1 else 0 := by
        intro mk
        rw [he]
        simp only [hf.eq_iff, eq_sub_iff_add_eq]
      simp only [tsPre, tsPost]
      rw [hL]
      refine add_le_add le_rfl (h.trans (le_of_eq (sum_congr rfl fun mk _ => ?_)))
      rw [← hR mk]
      simp only [and_comm]
    · have : atV v (e :: w) = atV v w := by simp [atV, hve]
      rw [this] at hc
      have h := avg_mono hq fun mk => tsPre_le_post_prev hq hd hf hv j w i hc (gateS e mk T)
      have hne : ∀ k, es e ≠ f k := fun k h' => hve (h' ▸ hv k)
      simp only [mem_gateS_of_notMem_es hve] at h
      rw [avg_add, avg_const] at h
      simp only [tsPre, tsPost, hne, false_and, ↓reduceIte, zero_add]
      exact h

end StrongDesign.TreeSlow

end
