import Designs.TwoCopies.ConnectedBlocks.SetPartitions

/-!
# The cluster process (Step 5 of the sketch)

`D` is a list of directed gates `(u, v)`, "`u` copies `v`", in processing order. `Fval th D t` is
the expected final number of classes minus one when the process starts from `t`, with a merge of
probability `1 - th` and a move of probability `th` at each step.
-/

noncomputable section

namespace BlockEquilibration

variable {V : Type*} [DecidableEq V]

/-- Expected excess `F_D(t)`, with `θ = th`. -/
def Fval (th : ℝ) : List (V × V) → Setoid V → ℝ
  | [], t => (numClasses t : ℝ) - 1
  | e :: D, t => (1 - th) * Fval th D (t ⊔ pairS e.1 e.2) + th * Fval th D (moveS t e.1 e.2)

/-- `t ∨ D`: join `t` along all gates of `D`. -/
def joinAll : List (V × V) → Setoid V → Setoid V
  | [], t => t
  | e :: D, t => joinAll D (t ⊔ pairS e.1 e.2)

/-- `K` disjoint consecutive connected blocks, read from the front. -/
def HasWindowsRec : ℕ → List (V × V) → Prop
  | 0, _ => True
  | K + 1, D => ∃ pre W post, D = pre ++ W ++ post ∧ joinAll W ⊥ = ⊤ ∧ HasWindowsRec K post

omit [DecidableEq V] in
private theorem joinAll_sup_pairS (D : List (V × V)) (s : Setoid V) (a b : V) :
    joinAll D (s ⊔ pairS a b) = joinAll D s ⊔ pairS a b := by
  induction D generalizing s with
  | nil => rfl
  | cons e D ih => simp only [joinAll]; rw [sup_right_comm, ih]

omit [DecidableEq V] in
private theorem joinAll_mono (D : List (V × V)) {s t : Setoid V} (h : s ≤ t) :
    joinAll D s ≤ joinAll D t := by
  induction D generalizing s t with
  | nil => exact h
  | cons e D ih => exact ih (sup_le_sup_right h _)

/-- Inequality (F) of the sketch. -/
theorem Fval_core [Finite V] {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (D : List (V × V))
    (t : Setoid V) :
    Fval th D t ≤ th * ((numClasses t : ℝ) - 1) +
      (1 - th) * ((numClasses (joinAll D t) : ℝ) - 1) := by
  induction D generalizing t with
  | nil =>
    simp only [Fval, joinAll]
    linarith
  | cons e D ih =>
    obtain ⟨u, v⟩ := e
    simp only [Fval, joinAll]
    by_cases h : t u v
    · rw [sup_pairS_eq_self h, moveS_eq_self h]
      have := ih t
      linarith
    · have hP : (numClasses (t ⊔ pairS u v) : ℝ) = numClasses t - 1 := by
        have := numClasses_sup_pairS_of_not_rel h
        rw [← this]
        push_cast
        ring
      have hM : (numClasses (moveS t u v) : ℝ) ≤ numClasses t := by
        exact_mod_cast numClasses_moveS_le t u v
      obtain ⟨a, b, hab⟩ := exists_moveS_sup_pairS t u v
      have hJ : (numClasses (joinAll D (moveS t u v)) : ℝ) ≤
          numClasses (joinAll D (t ⊔ pairS u v)) + 1 := by
        have : numClasses (joinAll D (moveS t u v)) ≤
            numClasses (joinAll D (t ⊔ pairS u v)) + 1 := by
          rw [← hab, joinAll_sup_pairS]
          exact numClasses_le_sup_pairS_add_one _ a b
        exact_mod_cast this
      have h1' : 0 ≤ 1 - th := by linarith
      have i1 := ih (t ⊔ pairS u v)
      rw [hP] at i1
      have i2 := (ih (moveS t u v)).trans (add_le_add
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hM 1) h0)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hJ 1) h1'))
      have m1 := mul_le_mul_of_nonneg_left i1 h1'
      have m2 := mul_le_mul_of_nonneg_left i2 h0
      linarith

private theorem Fval_le_excess [Finite V] {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1)
    (D : List (V × V)) (t : Setoid V) : Fval th D t ≤ (numClasses t : ℝ) - 1 := by
  induction D generalizing t with
  | nil => exact le_rfl
  | cons e D ih =>
    have h1' : 0 ≤ 1 - th := by linarith
    have hS : (numClasses (t ⊔ pairS e.1 e.2) : ℝ) ≤ numClasses t := by
      exact_mod_cast numClasses_anti le_sup_left
    have hM : (numClasses (moveS t e.1 e.2) : ℝ) ≤ numClasses t := by
      exact_mod_cast numClasses_moveS_le t e.1 e.2
    have m1 := mul_le_mul_of_nonneg_left ((ih (t ⊔ pairS e.1 e.2)).trans
      (sub_le_sub_right hS 1)) h1'
    have m2 := mul_le_mul_of_nonneg_left ((ih (moveS t e.1 e.2)).trans
      (sub_le_sub_right hM 1)) h0
    simp only [Fval]
    linarith

private theorem Fval_of_joinAll_eq_top [Finite V] [Nonempty V] {th : ℝ} (h0 : 0 ≤ th)
    (h1 : th ≤ 1) {W : List (V × V)} {t : Setoid V} (hW : joinAll W t = ⊤) :
    Fval th W t ≤ th * ((numClasses t : ℝ) - 1) := by
  have := Fval_core h0 h1 W t
  rw [hW, numClasses_top] at this
  simpa using this

private theorem Fval_append_le {th c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) {B : List (V × V)}
    (hB : ∀ q, Fval th B q ≤ c * ((numClasses q : ℝ) - 1)) (A : List (V × V)) (t : Setoid V) :
    Fval th (A ++ B) t ≤ c * Fval th A t := by
  induction A generalizing t with
  | nil => exact hB t
  | cons e A ih =>
    have h1' : 0 ≤ 1 - th := by linarith
    have m1 := mul_le_mul_of_nonneg_left (ih (t ⊔ pairS e.1 e.2)) h1'
    have m2 := mul_le_mul_of_nonneg_left (ih (moveS t e.1 e.2)) h0
    simp only [List.cons_append, Fval]
    linarith

private theorem Fval_window_append [Finite V] [Nonempty V] {th c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1)
    (hc : 0 ≤ c) {W B : List (V × V)} (hW : joinAll W ⊥ = ⊤)
    (hB : ∀ q, Fval th B q ≤ c * ((numClasses q : ℝ) - 1)) (t : Setoid V) :
    Fval th (W ++ B) t ≤ c * th * ((numClasses t : ℝ) - 1) := by
  have hWt : joinAll W t = ⊤ := top_le_iff.mp (hW ▸ joinAll_mono W bot_le)
  have := mul_le_mul_of_nonneg_left (Fval_of_joinAll_eq_top h0 h1 hWt) hc
  have h2 := Fval_append_le h0 h1 hB W t
  linarith

private theorem Fval_le_of_windows [Finite V] [Nonempty V] {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1)
    {K : ℕ} {D : List (V × V)} (hD : HasWindowsRec K D) (t : Setoid V) :
    Fval th D t ≤ th ^ K * ((numClasses t : ℝ) - 1) := by
  induction K generalizing D t with
  | zero => simpa using Fval_le_excess h0 h1 D t
  | succ K ih =>
    obtain ⟨pre, W, post, rfl, hW, hpost⟩ := hD
    have hc : (0 : ℝ) ≤ th ^ K := pow_nonneg h0 K
    have hWp := Fval_window_append h0 h1 hc hW (ih hpost)
    rw [← pow_succ] at hWp
    rw [List.append_assoc]
    have h2 := Fval_append_le h0 h1 hWp pre t
    have h3 := mul_le_mul_of_nonneg_left (Fval_le_excess h0 h1 pre t)
      (pow_nonneg h0 (K + 1))
    linarith

private theorem moveS_bot {u v : V} : moveS (⊥ : Setoid V) u v = ⊥ ⊔ pairS u v := by
  refine Setoid.ext fun x y => ?_
  rw [sup_pairS_rel]
  change relabel u v x = relabel u v y ↔ x = y ∨ (x = u ∧ v = y) ∨ (x = v ∧ u = y)
  by_cases hx : x = u <;> by_cases hy : y = u <;>
    simp [relabel, hx, hy] <;> grind

/-- Proposition `prop:cluster`. -/
theorem Fval_bot_le [Fintype V] {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (hV : 2 ≤ Fintype.card V)
    {K : ℕ} (hK : 1 ≤ K) {D : List (V × V)} (hD : HasWindowsRec K D)
    (hne : ∀ e ∈ D, e.1 ≠ e.2) :
    Fval th D ⊥ ≤ ((Fintype.card V : ℝ) - 2) * th ^ K := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  obtain ⟨pre, W, post, rfl, hW, hpost⟩ := hD
  have hWne : W ≠ [] := by
    rintro rfl
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have h : (⊥ : Setoid V) a b := by
      have : (⊥ : Setoid V) = ⊤ := hW
      rw [this]
      trivial
    exact hab h
  have hc : (0 : ℝ) ≤ th ^ K := pow_nonneg h0 K
  have htail := Fval_le_of_windows (th := th) h0 h1 hpost
  have hgate : ∀ (u v : V), u ≠ v → ∀ D', Fval th D' (⊥ ⊔ pairS u v) ≤
      th ^ (K + 1) * ((numClasses (⊥ ⊔ pairS u v : Setoid V) : ℝ) - 1) →
      Fval th ((u, v) :: D') ⊥ ≤ ((Fintype.card V : ℝ) - 2) * th ^ (K + 1) := by
    intro u v huv D' hD'
    have hN : (numClasses (⊥ ⊔ pairS u v : Setoid V) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have := numClasses_sup_pairS_of_not_rel (s := (⊥ : Setoid V)) (u := u) (v := v) huv
      rw [numClasses_bot] at this
      rw [← this]
      push_cast
      ring
    rw [hN] at hD'
    simp only [Fval, moveS_bot]
    linarith
  cases pre with
  | nil =>
    obtain ⟨⟨u, v⟩, W', rfl⟩ := List.exists_cons_of_ne_nil hWne
    have huv : u ≠ v := hne (u, v) (by simp)
    refine hgate u v huv _ ?_
    have h2 : Fval th (W' ++ post) (⊥ ⊔ pairS u v) ≤
        th ^ K * Fval th W' (⊥ ⊔ pairS u v) := Fval_append_le h0 h1 htail W' _
    have h3 := mul_le_mul_of_nonneg_left
      (Fval_of_joinAll_eq_top (W := W') (t := ⊥ ⊔ pairS u v) h0 h1 hW) hc
    change Fval th (W' ++ post) _ ≤ _
    calc _ ≤ _ := h2.trans h3
      _ = _ := by ring
  | cons e pre' =>
    obtain ⟨u, v⟩ := e
    have huv : u ≠ v := hne (u, v) (by simp)
    refine hgate u v huv _ ?_
    have hWp := Fval_window_append h0 h1 hc hW htail
    rw [← pow_succ] at hWp
    have h2 := Fval_append_le h0 h1 hWp pre' (⊥ ⊔ pairS u v)
    have h3 := mul_le_mul_of_nonneg_left (Fval_le_excess h0 h1 pre' (⊥ ⊔ pairS u v))
      (pow_nonneg h0 (K + 1))
    change Fval th (pre' ++ W ++ post) _ ≤ _
    rw [List.append_assoc]
    exact h2.trans h3

end BlockEquilibration
