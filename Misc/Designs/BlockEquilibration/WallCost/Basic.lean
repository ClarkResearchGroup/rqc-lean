import Misc.Designs.BlockEquilibration.WallCostStatement

/-!
# Wall cost: basic facts

Facts about `epow`, `mstarFrom` and `mstar` used throughout `WallCost/`.

* `epow_top`, `epow_coe`, `epow_nonneg`, `epow_le_one`, `epow_add`, `epow_min`, `epow_anti`;
* `mstarFrom_nil`, `mstarFrom_cons_*`, `mstarFrom_of_not_live`;
* `mstarFrom_append_ge`, `mstarSuperadd` (Theorem 2(c)).
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## `epow` -/

@[simp] theorem epow_top (c : ℝ) : epow c ⊤ = 0 := rfl

@[simp] theorem epow_coe (c : ℝ) (k : ℕ) : epow c k = c ^ k := rfl

@[simp] theorem epow_zero (c : ℝ) : epow c 0 = 1 := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, epow_coe, pow_zero]

theorem epow_nonneg {c : ℝ} (hc : 0 ≤ c) (m : ℕ∞) : 0 ≤ epow c m := by
  cases m using ENat.recTopCoe with
  | top => simp
  | coe k => simpa using pow_nonneg hc k

theorem epow_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ∞) : epow c m ≤ 1 := by
  cases m using ENat.recTopCoe with
  | top => simp
  | coe k => simpa using pow_le_one₀ hc0 hc1

theorem epow_add (c : ℝ) (a b : ℕ∞) : epow c (a + b) = epow c a * epow c b := by
  cases a using ENat.recTopCoe with
  | top => simp
  | coe a =>
    cases b using ENat.recTopCoe with
    | top => simp
    | coe b => rw [← Nat.cast_add, epow_coe, epow_coe, epow_coe, pow_add]

/-- `c^m` is antitone in `m` for `0 ≤ c ≤ 1`. -/
theorem epow_anti {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {a b : ℕ∞} (h : a ≤ b) : epow c b ≤ epow c a := by
  cases b using ENat.recTopCoe with
  | top => simpa using epow_nonneg hc0 a
  | coe b =>
    cases a using ENat.recTopCoe with
    | top => simp at h
    | coe a =>
      simp only [epow_coe]
      exact pow_le_pow_of_le_one hc0 hc1 (by exact_mod_cast h)

theorem epow_min {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (a b : ℕ∞) :
    epow c (min a b) = max (epow c a) (epow c b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (epow_anti hc0 hc1 h)]
  · rw [min_eq_right h, max_eq_right (epow_anti hc0 hc1 h)]

theorem epow_one_add (c : ℝ) (a : ℕ∞) : epow c (1 + a) = c * epow c a := by
  rw [epow_add, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, epow_coe, pow_one]

theorem epow_mono_base {c c' : ℝ} (h0 : 0 ≤ c) (h : c ≤ c') (m : ℕ∞) : epow c m ≤ epow c' m := by
  cases m using ENat.recTopCoe with
  | top => simp
  | coe k => simpa using pow_le_pow_left₀ h0 h k

/-! ## `mstarFrom` -/

@[simp] theorem mstarFrom_nil (A : Finset (Fin n)) :
    mstarFrom [] A = if IsLive A then 0 else ⊤ := rfl

theorem mstarFrom_cons (e : Gate n) (W : List (Gate n)) (A : Finset (Fin n)) :
    mstarFrom (e :: W) A =
      if IsLive A then
        if IsCross A e then
          1 + min (mstarFrom W (A ∪ {e.fst, e.snd})) (mstarFrom W (A \ {e.fst, e.snd}))
        else mstarFrom W A
      else ⊤ := rfl

theorem mstarFrom_of_not_live {A : Finset (Fin n)} (h : ¬ IsLive A) (W : List (Gate n)) :
    mstarFrom W A = ⊤ := by
  cases W with
  | nil => simp [h]
  | cons e W => simp [mstarFrom_cons, h]

theorem mstarFrom_cons_cross {e : Gate n} {W : List (Gate n)} {A : Finset (Fin n)} (hA : IsLive A)
    (hc : IsCross A e) :
    mstarFrom (e :: W) A = 1 + min (mstarFrom W (A ∪ {e.fst, e.snd})) (mstarFrom W (A \ {e.fst, e.snd})) := by
  simp [mstarFrom_cons, hA, hc]

theorem mstarFrom_cons_not_cross {e : Gate n} {W : List (Gate n)} {A : Finset (Fin n)} (hA : IsLive A)
    (hc : ¬ IsCross A e) : mstarFrom (e :: W) A = mstarFrom W A := by
  simp [mstarFrom_cons, hA, hc]

/-- A non-crossing gate leaves `m*(·; A)` unchanged, whether or not `A` is live. -/
theorem mstarFrom_cons_of_not_cross {e : Gate n} {W : List (Gate n)} {A : Finset (Fin n)}
    (hc : ¬ IsCross A e) : mstarFrom (e :: W) A = mstarFrom W A := by
  by_cases hA : IsLive A
  · exact mstarFrom_cons_not_cross hA hc
  · rw [mstarFrom_of_not_live hA, mstarFrom_of_not_live hA]

theorem mstar_le (W : List (Gate n)) (A : Finset (Fin n)) : mstar W ≤ mstarFrom W A := iInf_le _ A

theorem le_mstar {W : List (Gate n)} {m : ℕ∞} (h : ∀ A, m ≤ mstarFrom W A) : m ≤ mstar W := le_iInf h

theorem exists_mstar_eq (W : List (Gate n)) : ∃ A, mstarFrom W A = mstar W := by
  obtain ⟨A, -, hA⟩ := Finset.exists_min_image univ (fun A => mstarFrom W A) ⟨∅, mem_univ _⟩
  exact ⟨A, le_antisymm (le_iInf fun B => hA B (mem_univ _)) (mstar_le W A)⟩

/-! ## Superadditivity (Theorem 2(c)) -/

/-- A persistent wall through `W₁ W₂` from `A` costs at least `m*(W₁; A) + m*(W₂)`. -/
theorem mstarFrom_append_ge (W₁ W₂ : List (Gate n)) (A : Finset (Fin n)) :
    mstarFrom W₁ A + mstar W₂ ≤ mstarFrom (W₁ ++ W₂) A := by
  induction W₁ generalizing A with
  | nil =>
    by_cases hA : IsLive A
    · simpa [hA] using mstar_le W₂ A
    · simp [mstarFrom_of_not_live hA]
  | cons e W ih =>
    by_cases hA : IsLive A
    · by_cases hc : IsCross A e
      · rw [List.cons_append, mstarFrom_cons_cross hA hc, mstarFrom_cons_cross hA hc, add_assoc]
        gcongr
        rw [min_add]
        exact min_le_min (ih _) (ih _)
      · rw [List.cons_append, mstarFrom_cons_not_cross hA hc, mstarFrom_cons_not_cross hA hc]
        exact ih A
    · simp [mstarFrom_of_not_live hA]

/-- **Theorem 2(c)**. -/
theorem mstarSuperadd : MstarSuperadd := by
  intro n S₁ S₂
  refine le_mstar fun A => le_trans ?_ (mstarFrom_append_ge S₁ S₂ A)
  gcongr
  exact mstar_le S₁ A

end BlockEquilibration
