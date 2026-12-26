import Misc.Designs.ExactTwoDesigns.Basics

/-!
# The two alternating words of a half twist are equal

`T 0, T 1, …` are elements of a monoid. For indices below `m` they satisfy the braid relations
`T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1)`, and `T i`, `T j` commute if `i + 2 ≤ j`.

* `braidAlt_eq_succ`: the product of `m + 1` alternating layers of bonds does not depend on whether it starts with the
  even or with the odd bonds.

The proof is by induction on `m`. Both words are equal to an alternating word of `m` layers in `T 1, …, T (m - 1)`,
followed by `T 0 * T 1 * ⋯ * T (m - 1)` (`braidAlt_prefix`).
-/

noncomputable section

namespace StrongKDesign

variable {M : Type*} [Monoid M]

/-! ## Products over an interval of indices -/

/-- The product `U a * U (a + 1) * ⋯ * U (a + k - 1)`. -/
def wordSeg (U : ℕ → M) (a : ℕ) : ℕ → M
  | 0 => 1
  | k + 1 => wordSeg U a k * U (a + k)

theorem wordSeg_zero (U : ℕ → M) (a : ℕ) : wordSeg U a 0 = 1 := rfl

theorem wordSeg_succ (U : ℕ → M) (a k : ℕ) : wordSeg U a (k + 1) = wordSeg U a k * U (a + k) := rfl

theorem wordSeg_one (U : ℕ → M) (a : ℕ) : wordSeg U a 1 = U a := one_mul (U a)

theorem wordSeg_add (U : ℕ → M) (a k l : ℕ) : wordSeg U a (k + l) = wordSeg U a k * wordSeg U (a + k) l := by
  induction l with
  | zero => exact (mul_one _).symm
  | succ l ih =>
    rw [show k + (l + 1) = (k + l) + 1 from rfl, wordSeg_succ, wordSeg_succ, ih, mul_assoc, add_assoc]

theorem wordSeg_congr {U V : ℕ → M} (a b k : ℕ) (h : ∀ i < k, U (a + i) = V (b + i)) :
    wordSeg U a k = wordSeg V b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wordSeg_succ, wordSeg_succ, ih fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)]

/-- If `D * U = V * D` factor by factor, the same holds for the products. -/
theorem wordSeg_semiconj {D : M} {U V : ℕ → M} (a b k : ℕ) (h : ∀ i < k, D * U (a + i) = V (b + i) * D) :
    D * wordSeg U a k = wordSeg V b k * D := by
  induction k with
  | zero => rw [wordSeg_zero, wordSeg_zero, mul_one, one_mul]
  | succ k ih =>
    calc D * wordSeg U a (k + 1) = D * wordSeg U a k * U (a + k) := (mul_assoc _ _ _).symm
      _ = wordSeg V b k * D * U (a + k) := by rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi)]
      _ = wordSeg V b k * (D * U (a + k)) := mul_assoc _ _ _
      _ = wordSeg V b k * (V (b + k) * D) := by rw [h k (Nat.lt_succ_self k)]
      _ = wordSeg V b (k + 1) * D := (mul_assoc _ _ _).symm

/-- An idempotent factor can be repeated on the left if it commutes with the factors before it. -/
theorem wordSeg_absorb {e : M} {U : ℕ → M} {i k : ℕ} (hi : i < k) (he : e * e = e) (hU : U i = e)
    (hc : ∀ j < i, e * U j = U j * e) : e * wordSeg U 0 k = wordSeg U 0 k := by
  obtain ⟨l, rfl⟩ : ∃ l, k = i + (1 + l) := ⟨k - (i + 1), by omega⟩
  have h1 : wordSeg U 0 (i + (1 + l)) = wordSeg U 0 i * (e * wordSeg U (i + 1) l) := by
    rw [wordSeg_add U 0 i (1 + l), zero_add, wordSeg_add U i 1 l, wordSeg_one, hU]
  have h2 : e * wordSeg U 0 i = wordSeg U 0 i * e :=
    wordSeg_semiconj 0 0 i fun j hj => by rw [zero_add]; exact hc j hj
  calc e * wordSeg U 0 (i + (1 + l)) = e * wordSeg U 0 i * (e * wordSeg U (i + 1) l) := by rw [h1, mul_assoc]
    _ = wordSeg U 0 i * (e * e * wordSeg U (i + 1) l) := by rw [h2]; simp only [mul_assoc]
    _ = wordSeg U 0 (i + (1 + l)) := by rw [he, h1]

/-! ## The factors of one parity -/

/-- `T i` if `i` has the parity of `r`, and `1` otherwise. -/
def parPart (T : ℕ → M) (r i : ℕ) : M := if i % 2 = r % 2 then T i else 1

theorem parPart_congr {T T' : ℕ → M} {r r' i j : ℕ} (hp : i % 2 = r % 2 ↔ j % 2 = r' % 2) (h : T i = T' j) :
    parPart T r i = parPart T' r' j := by
  by_cases h0 : i % 2 = r % 2
  · have e1 : parPart T r i = T i := if_pos h0
    have e2 : parPart T' r' j = T' j := if_pos (hp.1 h0)
    rw [e1, e2, h]
  · have e1 : parPart T r i = 1 := if_neg h0
    have e2 : parPart T' r' j = 1 := if_neg fun h1 => h0 (hp.2 h1)
    rw [e1, e2]

theorem mul_parPart {D : M} {T T' : ℕ → M} {r i j : ℕ} (hp : i % 2 = r % 2 ↔ j % 2 = r % 2)
    (h : i % 2 = r % 2 → D * T i = T' j * D) : D * parPart T r i = parPart T' r j * D := by
  by_cases h0 : i % 2 = r % 2
  · have e1 : parPart T r i = T i := if_pos h0
    have e2 : parPart T' r j = T' j := if_pos (hp.1 h0)
    rw [e1, e2]
    exact h h0
  · have e1 : parPart T r i = 1 := if_neg h0
    have e2 : parPart T' r j = 1 := if_neg fun h1 => h0 (hp.2 h1)
    rw [e1, e2, mul_one, one_mul]

theorem braidLayer_eq_wordSeg (T : ℕ → M) (m r : ℕ) : braidLayer T m r = wordSeg (parPart T r) 0 m := by
  induction m with
  | zero => simp [braidLayer, wordSeg]
  | succ m ih =>
    have h1 : braidLayer T (m + 1) r = braidLayer T m r * parPart T r m := by
      unfold braidLayer
      rw [List.range_succ, List.filter_append, List.map_append, List.prod_append]
      congr 1
      by_cases h : m % 2 = r % 2
      · simp [parPart, h]
      · simp [parPart, h]
    rw [h1, ih, wordSeg_succ, zero_add]

theorem braidLayer_congr (T : ℕ → M) (m : ℕ) {r r' : ℕ} (h : r % 2 = r' % 2) :
    braidLayer T m r = braidLayer T m r' := by
  unfold braidLayer
  rw [h]

theorem braidAlt_zero (T : ℕ → M) (m r : ℕ) : braidAlt T m r 0 = 1 := by simp [braidAlt]

theorem braidAlt_succ (T : ℕ → M) (m r k : ℕ) :
    braidAlt T m r (k + 1) = braidAlt T m r k * braidLayer T m (r + k) := by
  unfold braidAlt
  rw [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_singleton]

theorem braidAlt_one (T : ℕ → M) (m r : ℕ) : braidAlt T m r 1 = braidLayer T m r := by
  have h := braidAlt_succ T m r 0
  rw [braidAlt_zero, one_mul] at h
  exact h

theorem braidAlt_succ' (T : ℕ → M) (m r k : ℕ) :
    braidAlt T m r (k + 1) = braidLayer T m r * braidAlt T m (r + 1) k := by
  induction k with
  | zero => rw [braidAlt_zero, mul_one]; exact braidAlt_one T m r
  | succ k ih =>
    rw [braidAlt_succ T m r (k + 1), ih, braidAlt_succ T m (r + 1) k, mul_assoc,
      show r + (k + 1) = r + 1 + k by omega]

theorem braidAlt_congr (T : ℕ → M) (m k : ℕ) {r r' : ℕ} (h : r % 2 = r' % 2) :
    braidAlt T m r k = braidAlt T m r' k := by
  induction k with
  | zero => rw [braidAlt_zero, braidAlt_zero]
  | succ k ih =>
    rw [braidAlt_succ, braidAlt_succ, ih, braidLayer_congr T m (show (r + k) % 2 = (r' + k) % 2 by omega)]

/-! ## The word `T 0 * T 1 * ⋯` -/

section Relations

variable {m : ℕ} {T : ℕ → M}

theorem prefixWord_mul_aux (h1 : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (h2 : ∀ i j, i + 2 ≤ j → j < m → T i * T j = T j * T i) (j l : ℕ) (hl : j + 2 + l ≤ m) :
    wordSeg T 0 (j + 2 + l) * T j = T (j + 1) * wordSeg T 0 (j + 2 + l) := by
  induction l with
  | zero =>
    have hc : T (j + 1) * wordSeg T 0 j = wordSeg T 0 j * T (j + 1) :=
      wordSeg_semiconj 0 0 j fun i hi => by
        rw [zero_add]
        exact (h2 i (j + 1) (by omega) (by omega)).symm
    have hD : wordSeg T 0 (j + 2 + 0) = wordSeg T 0 j * T j * T (j + 1) := by
      have e1 : wordSeg T 0 (j + 1 + 1) = wordSeg T 0 (j + 1) * T (0 + (j + 1)) := rfl
      have e2 : wordSeg T 0 (j + 1) = wordSeg T 0 j * T (0 + j) := rfl
      rw [zero_add] at e1 e2
      rw [e2] at e1
      exact e1
    rw [hD]
    calc wordSeg T 0 j * T j * T (j + 1) * T j = wordSeg T 0 j * (T j * T (j + 1) * T j) := by simp only [mul_assoc]
      _ = wordSeg T 0 j * (T (j + 1) * T j * T (j + 1)) := by rw [h1 j (by omega)]
      _ = wordSeg T 0 j * T (j + 1) * (T j * T (j + 1)) := by simp only [mul_assoc]
      _ = T (j + 1) * wordSeg T 0 j * (T j * T (j + 1)) := by rw [hc]
      _ = T (j + 1) * (wordSeg T 0 j * T j * T (j + 1)) := by simp only [mul_assoc]
  | succ l ih =>
    have hD : wordSeg T 0 (j + 2 + (l + 1)) = wordSeg T 0 (j + 2 + l) * T (j + 2 + l) := by
      have e1 : wordSeg T 0 (j + 2 + l + 1) = wordSeg T 0 (j + 2 + l) * T (0 + (j + 2 + l)) := rfl
      rw [zero_add] at e1
      exact e1
    rw [hD]
    calc wordSeg T 0 (j + 2 + l) * T (j + 2 + l) * T j = wordSeg T 0 (j + 2 + l) * (T (j + 2 + l) * T j) :=
          mul_assoc _ _ _
      _ = wordSeg T 0 (j + 2 + l) * (T j * T (j + 2 + l)) := by rw [h2 j (j + 2 + l) (by omega) (by omega)]
      _ = wordSeg T 0 (j + 2 + l) * T j * T (j + 2 + l) := (mul_assoc _ _ _).symm
      _ = T (j + 1) * wordSeg T 0 (j + 2 + l) * T (j + 2 + l) := by rw [ih (by omega)]
      _ = T (j + 1) * (wordSeg T 0 (j + 2 + l) * T (j + 2 + l)) := mul_assoc _ _ _

/-- `T 0 * ⋯ * T (t - 1)` moves `T j` to `T (j + 1)`. -/
theorem prefixWord_mul (h1 : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (h2 : ∀ i j, i + 2 ≤ j → j < m → T i * T j = T j * T i) {j t : ℕ} (hj : j + 2 ≤ t) (ht : t ≤ m) :
    wordSeg T 0 t * T j = T (j + 1) * wordSeg T 0 t := by
  obtain ⟨l, rfl⟩ : ∃ l, t = j + 2 + l := ⟨t - (j + 2), by omega⟩
  exact prefixWord_mul_aux h1 h2 j l ht

theorem prefixWord_mul_layer (h1 : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (h2 : ∀ i j, i + 2 ≤ j → j < m → T i * T j = T j * T i) {t : ℕ} (ht : t + 1 ≤ m) (r : ℕ) :
    wordSeg T 0 (t + 1) * wordSeg (parPart T r) 0 t =
      wordSeg (parPart (fun i => T (i + 1)) r) 0 t * wordSeg T 0 (t + 1) := by
  refine wordSeg_semiconj 0 0 t fun i hi => ?_
  rw [zero_add]
  exact mul_parPart Iff.rfl fun _ => prefixWord_mul h1 h2 (by omega) ht

end Relations

/-! ## The induction -/

theorem braid_step {A G D₁ D₂ Lo Lo' τ Hi L : M} (f1 : D₁ * Lo = Lo' * D₁) (f2 : G * Lo' = L) (f3 : D₁ * τ = D₂)
    (f4 : D₂ * Hi = Hi * D₂) : A * (G * D₁) * (Lo * τ * Hi) = A * L * (Hi * D₂) :=
  calc A * (G * D₁) * (Lo * τ * Hi) = A * (G * (D₁ * Lo) * τ * Hi) := by simp only [mul_assoc]
    _ = A * (G * (Lo' * D₁) * τ * Hi) := by rw [f1]
    _ = A * (G * Lo') * (D₁ * τ * Hi) := by simp only [mul_assoc]
    _ = A * L * (Hi * D₂) := by rw [f2, f3, f4]

/-- The first `t + 1` layers, starting with the even bonds: `t` layers without the bond `0`, then the bonds above `t`
of the last layer, then `T 0 * ⋯ * T t`. -/
theorem braidAlt_prefix {N : ℕ} {T : ℕ → M}
    (h1 : ∀ i, i + 1 < N + 1 → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (h2 : ∀ i j, i + 2 ≤ j → j < N + 1 → T i * T j = T j * T i) (t : ℕ) : ∀ l : ℕ, t + l = N →
    braidAlt T (N + 1) 0 (t + 1) =
      braidAlt (fun i => T (i + 1)) N 1 t * (wordSeg (parPart T t) (t + 1) l * wordSeg T 0 (t + 1)) := by
  induction t with
  | zero =>
    intro l h
    rw [show l = N by omega]
    change braidAlt T (N + 1) 0 1 =
      braidAlt (fun i => T (i + 1)) N 1 0 * (wordSeg (parPart T 0) 1 N * wordSeg T 0 1)
    have h0 : parPart T 0 0 = T 0 := if_pos rfl
    have e1 : wordSeg (parPart T 0) 0 (N + 1) = T 0 * wordSeg (parPart T 0) 1 N := by
      rw [add_comm N 1, wordSeg_add (parPart T 0) 0 1 N, zero_add, wordSeg_one, h0]
    rw [braidAlt_one, braidAlt_zero, one_mul, braidLayer_eq_wordSeg, e1, wordSeg_one]
    refine wordSeg_semiconj 1 1 N fun i hi => mul_parPart Iff.rfl fun hp => ?_
    exact h2 0 (1 + i) (by omega) (by omega)
  | succ t ih =>
    intro l h
    have f0 := ih (l + 1) (by omega)
    -- the new layer, split at the bond `t + 1`
    have g1 : braidLayer T (N + 1) (0 + (t + 1)) =
        wordSeg (parPart T (t + 1)) 0 t * T (t + 1) * wordSeg (parPart T (t + 1)) (t + 1 + 1) l := by
      have p0 : parPart T (t + 1) t = 1 := if_neg (by omega)
      have p1 : parPart T (t + 1) (t + 1) = T (t + 1) := if_pos rfl
      have e1 : wordSeg (parPart T (t + 1)) 0 (t + 1) = wordSeg (parPart T (t + 1)) 0 t := by
        rw [wordSeg_succ, zero_add, p0, mul_one]
      have e2 : wordSeg (parPart T (t + 1)) 0 (t + 1 + 1) = wordSeg (parPart T (t + 1)) 0 t * T (t + 1) := by
        rw [wordSeg_succ, e1, zero_add, p1]
      rw [zero_add, braidLayer_eq_wordSeg, show N + 1 = t + 1 + 1 + l by omega,
        wordSeg_add (parPart T (t + 1)) 0 (t + 1 + 1) l, e2, zero_add]
    have f1 := prefixWord_mul_layer h1 h2 (show t + 1 ≤ N + 1 by omega) (t + 1)
    have f2 : wordSeg (parPart T t) (t + 1) (l + 1) * wordSeg (parPart (fun i => T (i + 1)) (t + 1)) 0 t =
        braidLayer (fun i => T (i + 1)) N (t + 1) := by
      have e1 : wordSeg (parPart T t) (t + 1) (l + 1) =
          wordSeg (parPart (fun i => T (i + 1)) (t + 1)) t (l + 1) :=
        wordSeg_congr _ _ _ fun i _ => parPart_congr (by omega) (congrArg T (by omega))
      have e2 : wordSeg (parPart T t) (t + 1) (l + 1) * wordSeg (parPart (fun i => T (i + 1)) (t + 1)) 0 t =
          wordSeg (parPart (fun i => T (i + 1)) (t + 1)) 0 t * wordSeg (parPart T t) (t + 1) (l + 1) := by
        refine wordSeg_semiconj 0 0 t fun i hi => ?_
        rw [zero_add]
        refine mul_parPart Iff.rfl fun hp => ?_
        change wordSeg (parPart T t) (t + 1) (l + 1) * T (i + 1) = T (i + 1) * wordSeg (parPart T t) (t + 1) (l + 1)
        refine Eq.symm (wordSeg_semiconj (t + 1) (t + 1) (l + 1) fun k hk => mul_parPart Iff.rfl fun hk' => ?_)
        exact h2 (i + 1) (t + 1 + k) (by omega) (by omega)
      rw [e2, e1, braidLayer_eq_wordSeg, show N = t + (l + 1) by omega,
        wordSeg_add (parPart (fun i => T (i + 1)) (t + 1)) 0 t (l + 1), zero_add]
    have f3 : wordSeg T 0 (t + 1) * T (t + 1) = wordSeg T 0 (t + 1 + 1) := by
      rw [wordSeg_succ T 0 (t + 1), zero_add]
    have f4 : wordSeg T 0 (t + 1 + 1) * wordSeg (parPart T (t + 1)) (t + 1 + 1) l =
        wordSeg (parPart T (t + 1)) (t + 1 + 1) l * wordSeg T 0 (t + 1 + 1) := by
      refine wordSeg_semiconj (t + 1 + 1) (t + 1 + 1) l fun k hk => mul_parPart Iff.rfl fun hk' => ?_
      refine Eq.symm (wordSeg_semiconj 0 0 (t + 1 + 1) fun i hi => ?_)
      rw [zero_add]
      exact (h2 i (t + 1 + 1 + k) (by omega) (by omega)).symm
    rw [braidAlt_succ T (N + 1) 0 (t + 1), f0, g1, braid_step f1 f2 f3 f4,
      braidAlt_succ (fun i => T (i + 1)) N 1 t, add_comm 1 t]

theorem braidAlt_zero_eq_one (m : ℕ) : ∀ T : ℕ → M,
    (∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1)) →
    (∀ i j, i + 2 ≤ j → j < m → T i * T j = T j * T i) → braidAlt T m 0 (m + 1) = braidAlt T m 1 (m + 1) := by
  induction m with
  | zero =>
    intro T _ _
    change braidAlt T 0 0 1 = braidAlt T 0 1 1
    rw [braidAlt_one, braidAlt_one, braidLayer_eq_wordSeg, braidLayer_eq_wordSeg, wordSeg_zero, wordSeg_zero]
  | succ N ih =>
    intro T h1 h2
    have hp := braidAlt_prefix h1 h2 N 0 (add_zero N)
    rw [wordSeg_zero, one_mul] at hp
    have hI := ih (fun i => T (i + 1)) (fun i hi => h1 (i + 1) (by omega))
      (fun i j hij hj => h2 (i + 1) (j + 1) (by omega) (by omega))
    have hL : braidAlt T (N + 1) 0 (N + 1 + 1) =
        braidAlt (fun i => T (i + 1)) N 1 (N + 1) * wordSeg T 0 (N + 1) := by
      have p0 : parPart T (N + 1) N = 1 := if_neg (by omega)
      have e1 : braidLayer T (N + 1) (0 + (N + 1)) = wordSeg (parPart T (N + 1)) 0 N := by
        rw [zero_add, braidLayer_eq_wordSeg, wordSeg_succ, zero_add, p0, mul_one]
      rw [braidAlt_succ T (N + 1) 0 (N + 1), hp, e1, mul_assoc,
        prefixWord_mul_layer h1 h2 (t := N) le_rfl (N + 1), ← mul_assoc,
        braidAlt_succ (fun i => T (i + 1)) N 1 N, add_comm 1 N, braidLayer_eq_wordSeg]
    have hR : braidAlt T (N + 1) 1 (N + 1 + 1) =
        braidAlt (fun i => T (i + 1)) N 0 (N + 1) * wordSeg T 0 (N + 1) := by
      have p0 : parPart T 1 0 = 1 := if_neg (by omega)
      have e1 : braidLayer T (N + 1) 1 = braidLayer (fun i => T (i + 1)) N 0 := by
        rw [braidLayer_eq_wordSeg, braidLayer_eq_wordSeg, add_comm N 1, wordSeg_add (parPart T 1) 0 1 N, wordSeg_one,
          p0, one_mul]
        exact wordSeg_congr _ _ _ fun i _ => parPart_congr (by omega) (congrArg T (by omega))
      have e2 : braidAlt T (N + 1) (1 + 1) (N + 1) = braidAlt T (N + 1) 0 (N + 1) :=
        braidAlt_congr T (N + 1) (N + 1) rfl
      have e3 : braidAlt (fun i => T (i + 1)) N 0 (N + 1) =
          braidLayer (fun i => T (i + 1)) N 0 * braidAlt (fun i => T (i + 1)) N 1 N :=
        braidAlt_succ' (fun i => T (i + 1)) N 0 N
      rw [braidAlt_succ' T (N + 1) 1 (N + 1), e2, hp, e1, e3, mul_assoc]
    rw [hL, hR, hI]

/-- **The two alternating words of a half twist are equal.** -/
theorem braidAlt_eq_succ (m : ℕ) (T : ℕ → M)
    (h1 : ∀ i, i + 1 < m → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (h2 : ∀ i j, i + 2 ≤ j → j < m → T i * T j = T j * T i) (r : ℕ) :
    braidAlt T m r (m + 1) = braidAlt T m (r + 1) (m + 1) := by
  have h := braidAlt_zero_eq_one m T h1 h2
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · have e1 : braidAlt T m r (m + 1) = braidAlt T m 0 (m + 1) := braidAlt_congr T m (m + 1) (by omega)
    have e2 : braidAlt T m (r + 1) (m + 1) = braidAlt T m 1 (m + 1) := braidAlt_congr T m (m + 1) (by omega)
    rw [e1, e2, h]
  · have e1 : braidAlt T m r (m + 1) = braidAlt T m 1 (m + 1) := braidAlt_congr T m (m + 1) (by omega)
    have e2 : braidAlt T m (r + 1) (m + 1) = braidAlt T m 0 (m + 1) := braidAlt_congr T m (m + 1) (by omega)
    rw [e1, e2, h]

end StrongKDesign
