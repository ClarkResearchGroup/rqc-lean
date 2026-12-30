import Misc.Designs.Sharpenings.MatchingStrongRelative.CopyStrings

/-!
# Traceless operators near the permutations of the copies

An operator in `nearPerm n q j J` is a sum of `π w_π` over the permutations `π` of the copies, where `w_π` has at most `J`
excited sites. For `J` much smaller than `n / log n` the summands are almost orthogonal, so that a traceless operator
behaves like one with the single background `π = 1` and strings that are excited in every copy.

## Main results

* `overlapBound n q L = (n + 1) ^ L q ^ (2 L) / q ^ n`.
* **`abs_hsRe_permOpι_le`**: the pairing of `π X` and `π' Y` for `π ≠ π'`.
* **`hsRe_matchMean_le_of_traceless`**: from bounds for the form of one layer on the strings that cover all copies, and for
  its norm on the orthogonal complement of `nearPerm n q j J`, to a bound on all traceless operators.

## Proof of the second result

Write `X = s + p` with `s = ∑_π π w_π` in `nearPerm n q j J` and `p` orthogonal to it, `r = j!`,
`y = r · overlapBound n q (2 J) ≤ 1/2` and `a² = ∑_π ‖w_π‖²`.

1. `a² (1 - y) ≤ ‖s‖²`, by the overlap bound and `(∑ ‖w_π‖)² ≤ r a²`.
2. Let `l_π` be the part of `w_π` with strings that do not cover all copies. `π l_π` is orthogonal to `X`
   (`trace_permOpι_mul_of_isTraceless`) and to `p`, hence to `s`. So `‖l_π‖² ≤ overlap · ‖l_π‖ ∑_τ ‖w_τ‖`.
3. The form of one layer on `s` is `∑_π ⟨w_π, M w_π⟩` plus overlaps of `π w_π` with `τ M w_τ`, where `M w_τ` has at most
   `2 J` excited sites. The square root of the form is a seminorm, so it is at most `b ‖w_π‖ + ‖l_π‖` on `w_π`.
4. Together the square root of the form on `s` is at most `(b + y + √y)(1 + y) ‖X‖`, and on `p` at most `√δ ‖X‖`.
-/

open Matrix

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment
open PermSpaces (layT matchMean)
open Rqc (hsRe)
open Rqc.Weingarten (IsTraceless permOpι)

variable {n q j : ℕ} [NeZero q]

/-- The bound on the overlap of two different permutations with at most `L` excited sites each. -/
def overlapBound (n q L : ℕ) : ℝ := ((n : ℝ) + 1) ^ L * (q : ℝ) ^ (2 * L) / (q : ℝ) ^ n

omit [NeZero q] in
theorem overlapBound_mono (hq : 1 ≤ q) {L L' : ℕ} (h : L ≤ L') : overlapBound n q L ≤ overlapBound n q L' := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : ((n : ℝ) + 1) ^ L ≤ ((n : ℝ) + 1) ^ L' := pow_le_pow_right₀ hn h
  have h2 : (q : ℝ) ^ (2 * L) ≤ (q : ℝ) ^ (2 * L') := pow_le_pow_right₀ hqr (Nat.mul_le_mul_left 2 h)
  unfold overlapBound
  exact div_le_div_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)

omit [NeZero q] in
theorem overlapBound_nonneg (n q L : ℕ) : 0 ≤ overlapBound n q L := by
  unfold overlapBound
  positivity

/-! ## Operators that are the identity on a set of sites -/

omit [NeZero q] in
theorem copyPauli_eq_prod (s : Fin j → PString n q) (I J : Fin j → Reg n q) :
    copyPauli s I J = ∏ p : Fin j × Fin n, Rqc.weyl q (s p.1 p.2) (I p.1 p.2) (J p.1 p.2) := by
  rw [Fintype.prod_prod_type]
  rfl

theorem one_le_of_neZero (q : ℕ) [NeZero q] : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)

theorem apply_eq_sum_coef (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (I J : Fin j → Reg n q) :
    X I J = ∑ s, coef X s * copyPauli s I J := by
  have h := congrArg (fun M : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ => M I J) (sum_coef_smul (one_le_of_neZero q) X)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  exact h.symm

/-- `X` is the identity at the sites of `C`, in every copy: its entries vanish unless the row and the column agree there,
and they do not change if the same amount is added to both. -/
def IdentityOn (C : Finset (Fin n)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : Prop :=
  (∀ I J, X I J ≠ 0 → ∀ c, ∀ x ∈ C, I c x = J c x) ∧
    ∀ v : Fin j → Reg n q, (∀ c, ∀ x, x ∉ C → v c x = 0) → ∀ I J, X (I + v) (J + v) = X I J

theorem identityOn_copyPauli {C : Finset (Fin n)} {s : Fin j → PString n q} (hs : ∀ c, ∀ x ∈ C, s c x = 0) :
    IdentityOn C (copyPauli s) := by
  constructor
  · intro I J h c x hx
    rw [copyPauli_eq_prod s I J] at h
    have h1 := Finset.prod_ne_zero_iff.1 h (c, x) (Finset.mem_univ _)
    have h2 : Rqc.weyl q (s c x) (I c x) (J c x) ≠ 0 := h1
    rw [hs c x hx, Rqc.weyl_zero, Matrix.one_apply] at h2
    by_contra h3
    exact h2 (ite_eq_right h3)
  · intro v hv I J
    rw [copyPauli_eq_prod s (I + v) (J + v), copyPauli_eq_prod s I J]
    refine Finset.prod_congr rfl fun p _ => ?_
    have e : ∀ K : Fin j → Reg n q, (K + v) p.1 p.2 = K p.1 p.2 + v p.1 p.2 := fun _ => rfl
    rw [e I, e J]
    by_cases hp : p.2 ∈ C
    · rw [hs p.1 p.2 hp, Rqc.weyl_zero, Matrix.one_apply, Matrix.one_apply]
      exact if_congr (add_left_inj _) rfl rfl
    · rw [hv p.1 p.2 hp, add_zero, add_zero]

/-- An operator whose strings have all excited sites in `A` is the identity outside of `A`. -/
theorem identityOn_of_coef {A : Finset (Fin n)} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : ∀ s, coef X s ≠ 0 → excited s ⊆ A) :
    IdentityOn Aᶜ X := by
  have h0 : ∀ s, coef X s ≠ 0 → IdentityOn Aᶜ (copyPauli s) := fun s hs =>
    identityOn_copyPauli fun c x hx => by
      by_contra h
      exact Finset.mem_compl.1 hx (hX s hs (mem_excited.2 ⟨c, h⟩))
  constructor
  · intro I J h c x hx
    rw [apply_eq_sum_coef X I J] at h
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (h0 s (left_ne_zero_of_mul hs)).1 I J (right_ne_zero_of_mul hs) c x hx
  · intro v hv I J
    rw [apply_eq_sum_coef X (I + v) (J + v), apply_eq_sum_coef X I J]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : coef X s = 0
    · rw [hs, zero_mul, zero_mul]
    · rw [(h0 s hs).2 v hv I J]

/-- The shift by `a` at the site `x` of the copy `c`. -/
def siteShift (c : Fin j) (x : Fin n) (a : Fin q) : Fin j → Reg n q := fun c' x' => if c' = c ∧ x' = x then a else 0

theorem siteShift_self (c : Fin j) (x : Fin n) (a : Fin q) : siteShift c x a c x = a := ite_eq_left ⟨rfl, rfl⟩

theorem siteShift_of_not {c c' : Fin j} {x x' : Fin n} (a : Fin q) (h : ¬ (c' = c ∧ x' = x)) :
    siteShift c x a c' x' = 0 := ite_eq_right h

theorem copyPauli_add_siteShift (s : Fin j → PString n q) (c : Fin j) (x : Fin n) (a : Fin q)
    (I J : Fin j → Reg n q) :
    copyPauli s (I + siteShift c x a) (J + siteShift c x a) =
      Rqc.weyl q (s c x) (I c x + a) (J c x + a) *
        ∏ p ∈ Finset.univ.erase ((c, x) : Fin j × Fin n), Rqc.weyl q (s p.1 p.2) (I p.1 p.2) (J p.1 p.2) := by
  have e : ∀ (K : Fin j → Reg n q) (p : Fin j × Fin n),
      (K + siteShift c x a) p.1 p.2 = K p.1 p.2 + siteShift c x a p.1 p.2 := fun _ _ => rfl
  have h1 : Rqc.weyl q (s c x) ((I + siteShift c x a) c x) ((J + siteShift c x a) c x) =
      Rqc.weyl q (s c x) (I c x + a) (J c x + a) := by
    show Rqc.weyl q (s c x) (I c x + siteShift c x a c x) (J c x + siteShift c x a c x) = _
    rw [siteShift_self]
  have h2 : ∏ p ∈ Finset.univ.erase ((c, x) : Fin j × Fin n),
      Rqc.weyl q (s p.1 p.2) ((I + siteShift c x a) p.1 p.2) ((J + siteShift c x a) p.1 p.2) =
      ∏ p ∈ Finset.univ.erase ((c, x) : Fin j × Fin n), Rqc.weyl q (s p.1 p.2) (I p.1 p.2) (J p.1 p.2) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have h : ¬ (p.1 = c ∧ p.2 = x) := fun h => Finset.ne_of_mem_erase hp (Prod.ext h.1 h.2)
    rw [e I p, e J p, siteShift_of_not a h, add_zero, add_zero]
  rw [copyPauli_eq_prod, ← h1, ← h2]
  exact (Finset.mul_prod_erase Finset.univ (fun p : Fin j × Fin n =>
    Rqc.weyl q (s p.1 p.2) ((I + siteShift c x a) p.1 p.2) ((J + siteShift c x a) p.1 p.2))
      (Finset.mem_univ (c, x))).symm

theorem sum_weyl_add_self {l : Fin q × Fin q} (hl : l ≠ 0) (y : Fin q) : ∑ a, Rqc.weyl q l (y + a) (y + a) = 0 := by
  have h1 := Equiv.sum_comp (Equiv.addLeft y) fun b => Rqc.weyl q l b b
  have h2 := Rqc.trace_weyl l
  rw [ite_eq_right hl] at h2
  exact h1.trans h2

/-- **The strings of an operator that is the identity on `C`** have no excited site in `C`. -/
theorem coef_eq_zero_of_identityOn {C : Finset (Fin n)} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : IdentityOn C X) {s : Fin j → PString n q}
    {c : Fin j} {x : Fin n} (hx : x ∈ C) (hs : s c x ≠ 0) : coef X s = 0 := by
  have hf : ∀ p : (Fin j → Reg n q) × (Fin j → Reg n q),
      ∑ a : Fin q, star (copyPauli s (p.1 + siteShift c x a) (p.2 + siteShift c x a)) *
        X (p.1 + siteShift c x a) (p.2 + siteShift c x a) = 0 := by
    intro p
    have e : ∀ a, X (p.1 + siteShift c x a) (p.2 + siteShift c x a) = X p.1 p.2 := fun a =>
      hX.2 _ (fun c' x' hx' => siteShift_of_not a fun h => hx' (by rw [h.2]; exact hx)) _ _
    by_cases h0 : X p.1 p.2 = 0
    · exact Finset.sum_eq_zero fun a _ => by rw [e a, h0, mul_zero]
    · have h1 : p.1 c x = p.2 c x := hX.1 _ _ h0 c x hx
      have h2 : ∀ a, star (copyPauli s (p.1 + siteShift c x a) (p.2 + siteShift c x a)) *
          X (p.1 + siteShift c x a) (p.2 + siteShift c x a) =
          star (Rqc.weyl q (s c x) (p.2 c x + a) (p.2 c x + a)) *
            (star (∏ r ∈ Finset.univ.erase ((c, x) : Fin j × Fin n),
              Rqc.weyl q (s r.1 r.2) (p.1 r.1 r.2) (p.2 r.1 r.2)) * X p.1 p.2) := fun a => by
        rw [e a, copyPauli_add_siteShift s c x a p.1 p.2, h1, star_mul', mul_assoc]
      rw [Finset.sum_congr rfl fun a _ => h2 a, ← Finset.sum_mul, ← star_sum, sum_weyl_add_self hs, star_zero,
        zero_mul]
  have h3 : ∀ a : Fin q, ((copyPauli s)ᴴ * X).trace = ∑ p : (Fin j → Reg n q) × (Fin j → Reg n q),
      star (copyPauli s (p.1 + siteShift c x a) (p.2 + siteShift c x a)) *
        X (p.1 + siteShift c x a) (p.2 + siteShift c x a) := fun a => by
    rw [Rqc.trace_conjTranspose_mul_eq_sum]
    exact (Equiv.sum_comp (Equiv.addRight ((siteShift c x a, siteShift c x a) :
      (Fin j → Reg n q) × (Fin j → Reg n q))) fun p => star (copyPauli s p.1 p.2) * X p.1 p.2).symm
  have h2 : (q : ℂ) * ((copyPauli s)ᴴ * X).trace = 0 := by
    calc (q : ℂ) * ((copyPauli s)ᴴ * X).trace = ∑ _a : Fin q, ((copyPauli s)ᴴ * X).trace := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ a : Fin q, ∑ p : (Fin j → Reg n q) × (Fin j → Reg n q),
            star (copyPauli s (p.1 + siteShift c x a) (p.2 + siteShift c x a)) *
              X (p.1 + siteShift c x a) (p.2 + siteShift c x a) := Finset.sum_congr rfl fun a _ => h3 a
      _ = ∑ p : (Fin j → Reg n q) × (Fin j → Reg n q), ∑ a : Fin q,
            star (copyPauli s (p.1 + siteShift c x a) (p.2 + siteShift c x a)) *
              X (p.1 + siteShift c x a) (p.2 + siteShift c x a) := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun p _ => hf p
  rw [coef, (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne q)), zero_div]

/-- An operator that is the identity outside of at most `J` sites is in `lowOps n q j J`. -/
theorem mem_lowOps_of_identityOn {C : Finset (Fin n)} {J : ℕ} (hC : (Cᶜ).card ≤ J)
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IdentityOn C X) :
    X ∈ lowOps n q j J := by
  refine mem_lowOps.2 fun s hs => ?_
  obtain ⟨x, hx, hxC⟩ : ∃ x ∈ excited s, x ∉ Cᶜ := by
    by_contra h
    have h1 : excited s ⊆ Cᶜ := fun x hx => by
      by_contra h2
      exact h ⟨x, hx, h2⟩
    exact absurd (Finset.card_le_card h1) (by omega)
  obtain ⟨c, hc⟩ := mem_excited.1 hx
  have hxC' : x ∈ C := by
    by_contra h
    exact hxC (Finset.mem_compl.2 h)
  exact coef_eq_zero_of_identityOn hX hxC' hc

/-! ## The overlap of two permutations -/

/-- The permutation `π` of the copies as a permutation of the indices. -/
def copyPerm (n q : ℕ) {j : ℕ} (π : Equiv.Perm (Fin j)) : (Fin j → Reg n q) ≃ (Fin j → Reg n q) where
  toFun I := I ∘ π
  invFun I := I ∘ π.symm
  left_inv I := funext fun c => congrArg I (π.apply_symm_apply c)
  right_inv I := funext fun c => congrArg I (π.symm_apply_apply c)

omit [NeZero q] in
theorem hsRe_permOpι_mul_self (π : Equiv.Perm (Fin j)) (X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsRe (permOpι (Reg n q) π * X) (permOpι (Reg n q) π * Y) = hsRe X Y := by
  refine congrArg Complex.re ?_
  rw [Rqc.trace_conjTranspose_mul_eq_sum, Rqc.trace_conjTranspose_mul_eq_sum]
  simp only [Rqc.Weingarten.permOpι_mul_apply]
  exact Equiv.sum_comp (Equiv.prodCongr (copyPerm n q π) (Equiv.refl (Fin j → Reg n q)))
    fun p => star (X p.1 p.2) * Y p.1 p.2

/-- The indices whose rows after `π` and `π'` agree at the sites of `C`. -/
def SameOn (C : Finset (Fin n)) (π π' : Equiv.Perm (Fin j)) (I : Fin j → Reg n q) : Prop :=
  ∀ c, ∀ x ∈ C, I (π c) x = I (π' c) x

open Classical in
/-- **The fraction of the indices that agree after two different permutations** is at most `q ^ (-|C|)`, for weights that
do not depend on the values at the sites of `C`. -/
theorem sum_sameOn_le (C : Finset (Fin n)) {π π' : Equiv.Perm (Fin j)} (h : π ≠ π') {G : (Fin j → Reg n q) → ℝ}
    (hG0 : ∀ I, 0 ≤ G I)
    (hG : ∀ v : Fin j → Reg n q, (∀ c, ∀ x, x ∉ C → v c x = 0) → ∀ I, G (I + v) = G I) :
    (q : ℝ) ^ C.card * ∑ I : Fin j → Reg n q, (if SameOn C π π' I then G I else 0) ≤ ∑ I, G I := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, π c ≠ π' c := by
    by_contra h1
    exact h (Equiv.ext fun c => by
      by_contra h2
      exact h1 ⟨c, h2⟩)
  -- shifts of the copy `π c₀` at the sites of `C`
  obtain ⟨V, hV⟩ : ∃ V : (↥C → Fin q) → Fin j → Reg n q, ∀ w c x,
      V w c x = if hx : c = π c₀ ∧ x ∈ C then w ⟨x, hx.2⟩ else 0 := ⟨_, fun _ _ _ => rfl⟩
  have hV0 : ∀ w c x, x ∉ C → V w c x = 0 := fun w c x hx => by
    rw [hV, dite_eq_right (fun h1 : c = π c₀ ∧ x ∈ C => hx h1.2)]
  have hV1 : ∀ w (x : ↥C), V w (π c₀) x = w x := fun w x =>
    (hV w (π c₀) x).trans (dite_eq_left (⟨rfl, x.2⟩ : π c₀ = π c₀ ∧ (x : Fin n) ∈ C))
  have hV2 : ∀ w x, V w (π' c₀) x = 0 := fun w x => by
    rw [hV, dite_eq_right (fun h1 : π' c₀ = π c₀ ∧ x ∈ C => hc₀ h1.1.symm)]
  have hcard : (Fintype.card (↥C → Fin q) : ℝ) = (q : ℝ) ^ C.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.cast_pow q C.card
  have hshift : ∀ w, ∑ I : Fin j → Reg n q, (if SameOn C π π' I then G I else 0) =
      ∑ I : Fin j → Reg n q, (if SameOn C π π' (I + V w) then G (I + V w) else 0) := fun w =>
    (Equiv.sum_comp (Equiv.addRight (V w)) fun I : Fin j → Reg n q => if SameOn C π π' I then G I else 0).symm
  have hterm : ∀ I : Fin j → Reg n q,
      ∑ w : ↥C → Fin q, (if SameOn C π π' (I + V w) then G (I + V w) else 0) ≤ G I := by
    intro I
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ↥C → Fin q, ∀ x : ↥C, w₀ x = I (π' c₀) x - I (π c₀) x := ⟨_, fun _ => rfl⟩
    have h1 : ∀ w : ↥C → Fin q, w ≠ w₀ → (if SameOn C π π' (I + V w) then G (I + V w) else 0) = 0 := by
      intro w hw
      refine ite_eq_right fun hc => hw (funext fun x => ?_)
      have h2 : I (π c₀) x + V w (π c₀) x = I (π' c₀) x + V w (π' c₀) x := hc c₀ x x.2
      rw [hV1, hV2, add_zero] at h2
      rw [hw₀, ← h2, add_sub_cancel_left]
    rw [Finset.sum_eq_single w₀ (fun w _ hw => h1 w hw) fun h2 => absurd (Finset.mem_univ w₀) h2, hG _ (hV0 w₀) I]
    split_ifs
    · exact le_rfl
    · exact hG0 I
  calc (q : ℝ) ^ C.card * ∑ I : Fin j → Reg n q, (if SameOn C π π' I then G I else 0)
      = ∑ _w : ↥C → Fin q, ∑ I : Fin j → Reg n q, (if SameOn C π π' I then G I else 0) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    _ = ∑ w : ↥C → Fin q, ∑ I : Fin j → Reg n q, (if SameOn C π π' (I + V w) then G (I + V w) else 0) :=
        Finset.sum_congr rfl fun w _ => hshift w
    _ = ∑ I : Fin j → Reg n q, ∑ w : ↥C → Fin q, (if SameOn C π π' (I + V w) then G (I + V w) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ I, G I := Finset.sum_le_sum fun I _ => hterm I

/-- The squared norm of a row. -/
def rowSq (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (I : Fin j → Reg n q) : ℝ := ∑ J, ‖X I J‖ ^ 2

omit [NeZero q] in
theorem rowSq_nonneg (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (I : Fin j → Reg n q) : 0 ≤ rowSq X I :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero q] in
theorem hsN_eq_sum_rowSq (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : hsN X = ∑ I, rowSq X I := by
  rw [hsN_eq_sum]
  exact Finset.sum_comm

theorem rowSq_add {C : Finset (Fin n)} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IdentityOn C X)
    {v : Fin j → Reg n q}
    (hv : ∀ c, ∀ x, x ∉ C → v c x = 0) (I : Fin j → Reg n q) : rowSq X (I + v) = rowSq X I :=
  (Equiv.sum_comp (Equiv.addRight v) fun J => ‖X (I + v) J‖ ^ 2).symm.trans
    (Finset.sum_congr rfl fun J _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hX.2 v hv I J))

open Classical in
/-- The part of the rows of `π X` that can overlap with `π' Y`. -/
theorem sum_masked_sq_le (C : Finset (Fin n)) {π π' : Equiv.Perm (Fin j)} (h : π ≠ π')
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IdentityOn C X)
    (ρ : Equiv.Perm (Fin j)) {a : (Fin j → Reg n q) × (Fin j → Reg n q) → ℝ}
    (ha : ∀ I J, a (I, J) = if SameOn C π π' I then ‖X (I ∘ ρ) J‖ else 0) :
    ∑ p, a p ^ 2 ≤ hsN X / (q : ℝ) ^ C.card := by
  have hq0 : (0 : ℝ) < (q : ℝ) ^ C.card := pow_pos (Nat.cast_pos.2 (one_le_of_neZero q)) _
  have h1 : ∀ I : Fin j → Reg n q, ∑ J, a (I, J) ^ 2 = if SameOn C π π' I then rowSq X (I ∘ ρ) else 0 := by
    intro I
    by_cases hI : SameOn C π π' I
    · rw [ite_eq_left hI]
      exact Finset.sum_congr rfl fun J _ => by rw [ha, ite_eq_left hI]
    · rw [ite_eq_right hI]
      exact Finset.sum_eq_zero fun J _ => by rw [ha, ite_eq_right hI, zero_pow two_ne_zero]
  rw [le_div_iff₀ hq0, mul_comm, Fintype.sum_prod_type, Finset.sum_congr rfl fun I _ => h1 I]
  refine (sum_sameOn_le C h (G := fun I => rowSq X (I ∘ ρ)) (fun I => rowSq_nonneg X _) fun v hv I => ?_).trans
    (le_of_eq ?_)
  · exact rowSq_add hX (v := v ∘ ρ) (fun c x hx => hv (ρ c) x hx) (I ∘ ρ)
  · rw [hsN_eq_sum_rowSq]
    exact Equiv.sum_comp (copyPerm n q ρ) (rowSq X)

/-- The pairing of two strings on different permutations: every site outside of the excited ones gives a factor of at
most `1/q`. Here `X` has excited sites in `A` only, and `Y` in `B` only. -/
theorem abs_hsRe_permOpι_le_of_subset (hq : 2 ≤ q) {π π' : Equiv.Perm (Fin j)} (h : π ≠ π') {A B : Finset (Fin n)}
    {X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : ∀ s, coef X s ≠ 0 → excited s ⊆ A)
    (hY : ∀ s, coef Y s ≠ 0 → excited s ⊆ B) :
    |hsRe (permOpι (Reg n q) π * X) (permOpι (Reg n q) π' * Y)| ≤
      (q : ℝ) ^ (A ∪ B).card / (q : ℝ) ^ n * (√(hsN X) * √(hsN Y)) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n), C = (A ∪ B)ᶜ := ⟨_, rfl⟩
  have hX' : IdentityOn C X := by
    rw [hC]
    exact identityOn_of_coef fun s hs => (hX s hs).trans Finset.subset_union_left
  have hY' : IdentityOn C Y := by
    rw [hC]
    exact identityOn_of_coef fun s hs => (hY s hs).trans Finset.subset_union_right
  obtain ⟨a, ha⟩ : ∃ a : (Fin j → Reg n q) × (Fin j → Reg n q) → ℝ,
      ∀ I J, a (I, J) = if SameOn C π π' I then ‖X (I ∘ π) J‖ else 0 :=
    ⟨fun p => if SameOn C π π' p.1 then ‖X (p.1 ∘ π) p.2‖ else 0, fun _ _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (Fin j → Reg n q) × (Fin j → Reg n q) → ℝ,
      ∀ I J, b (I, J) = if SameOn C π π' I then ‖Y (I ∘ π') J‖ else 0 :=
    ⟨fun p => if SameOn C π π' p.1 then ‖Y (p.1 ∘ π') p.2‖ else 0, fun _ _ => rfl⟩
  have h1 : |hsRe (permOpι (Reg n q) π * X) (permOpι (Reg n q) π' * Y)| ≤ ∑ p, a p * b p := by
    rw [Rqc.hsRe, Rqc.trace_conjTranspose_mul_eq_sum, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    obtain ⟨I, J⟩ := p
    show |(star ((permOpι (Reg n q) π * X) I J) * (permOpι (Reg n q) π' * Y) I J).re| ≤ a (I, J) * b (I, J)
    rw [Rqc.Weingarten.permOpι_mul_apply, Rqc.Weingarten.permOpι_mul_apply]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_star, ha, hb]
    by_cases h2 : SameOn C π π' I
    · exact le_of_eq (by rw [ite_eq_left h2, ite_eq_left h2])
    · rw [ite_eq_right h2, zero_mul]
      by_cases h3 : X (I ∘ π) J = 0
      · exact le_of_eq (by rw [h3, norm_zero, zero_mul])
      · by_cases h4 : Y (I ∘ π') J = 0
        · exact le_of_eq (by rw [h4, norm_zero, mul_zero])
        · exact (h2 fun c x hx => (hX'.1 _ _ h3 c x hx).trans (hY'.1 _ _ h4 c x hx).symm).elim
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have h3 := Real.sqrt_le_sqrt (sum_masked_sq_le C h hX' π ha)
  have h4 := Real.sqrt_le_sqrt (sum_masked_sq_le C h hY' π' hb)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hQ : (0 : ℝ) < (q : ℝ) ^ C.card := pow_pos hq0 _
  have hcard : (A ∪ B).card + C.card = n := by
    rw [hC]
    exact (Finset.card_add_card_compl (A ∪ B)).trans (Fintype.card_fin n)
  have hratio : (q : ℝ) ^ (A ∪ B).card / (q : ℝ) ^ n = 1 / (q : ℝ) ^ C.card := by
    have hn : (q : ℝ) ^ n = (q : ℝ) ^ (A ∪ B).card * (q : ℝ) ^ C.card := by rw [← pow_add, hcard]
    rw [div_eq_div_iff (pow_pos hq0 _).ne' hQ.ne', one_mul, hn]
  refine h1.trans (h2.trans ((mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)))
  rw [Real.sqrt_div (hsN_nonneg X), Real.sqrt_div (hsN_nonneg Y), div_mul_div_comm, Real.mul_self_sqrt hQ.le, hratio,
    div_mul_eq_mul_div, one_mul]

/-! ## Parts of an operator -/

open Classical in
/-- The part of `X` with the strings that satisfy `P`. -/
def strPart (P : (Fin j → PString n q) → Prop) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ := ∑ s, (if P s then coef X s else 0) • copyPauli s

omit [NeZero q] in
open Classical in
theorem coef_strPart (hq : 1 ≤ q) (P : (Fin j → PString n q) → Prop)
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (t : Fin j → PString n q) :
    coef (strPart P X) t = if P t then coef X t else 0 := by
  rw [strPart, coef_sum, Finset.sum_eq_single t]
  · rw [coef_smul, coef_copyPauli hq, ite_eq_left (rfl : t = t), mul_one]
  · intro s _ hs
    rw [coef_smul, coef_copyPauli hq, ite_eq_right hs, mul_zero]
  · exact fun h => absurd (Finset.mem_univ t) h

omit [NeZero q] in
theorem coef_strPart_of (hq : 1 ≤ q) {P : (Fin j → PString n q) → Prop}
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) {t : Fin j → PString n q} (h : P t) :
    coef (strPart P X) t = coef X t := by
  rw [coef_strPart hq, ite_eq_left h]

omit [NeZero q] in
theorem coef_strPart_of_not (hq : 1 ≤ q) {P : (Fin j → PString n q) → Prop}
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) {t : Fin j → PString n q}
    (h : ¬ P t) : coef (strPart P X) t = 0 := by
  rw [coef_strPart hq, ite_eq_right h]

omit [NeZero q] in
theorem hsN_strPart_le (hq : 1 ≤ q) (P : (Fin j → PString n q) → Prop)
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : hsN (strPart P X) ≤ hsN X := by
  rw [hsN_eq_sum_coef hq (strPart P X), hsN_eq_sum_coef hq X]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
  by_cases h : P s
  · rw [coef_strPart_of hq X h]
  · rw [coef_strPart_of_not hq X h, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

omit [NeZero q] in
theorem strPart_add_strPart_not (hq : 1 ≤ q) (P : (Fin j → PString n q) → Prop)
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    strPart P X + strPart (fun s => ¬ P s) X = X := by
  refine ext_coef hq fun s => ?_
  rw [coef_add]
  by_cases h : P s
  · rw [coef_strPart_of hq X h, coef_strPart_of_not hq X (P := fun s => ¬ P s) (t := s) (not_not.2 h), add_zero]
  · rw [coef_strPart_of_not hq X h, coef_strPart_of hq X (P := fun s => ¬ P s) (t := s) h, zero_add]

omit [NeZero q] in
/-- A part is orthogonal to the rest. -/
theorem hsRe_strPart_self (hq : 1 ≤ q) (P : (Fin j → PString n q) → Prop) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsRe (strPart P X) X = hsN (strPart P X) := by
  rw [hsRe_eq_sum_coef hq, hsN_eq_sum_coef hq]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : P s
  · rw [coef_strPart_of hq X h, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · rw [coef_strPart_of_not hq X h, star_zero, zero_mul, Complex.zero_re, norm_zero, zero_pow two_ne_zero]

theorem strPart_mem_lowOps (P : (Fin j → PString n q) → Prop) {J : ℕ}
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : X ∈ lowOps n q j J) :
    strPart P X ∈ lowOps n q j J := by
  refine mem_lowOps.2 fun s hs => ?_
  by_cases h : P s
  · rw [coef_strPart_of (one_le_of_neZero q) X h]
    exact mem_lowOps.1 hX s hs
  · exact coef_strPart_of_not (one_le_of_neZero q) X h

omit [NeZero q] in
theorem coef_zero (s : Fin j → PString n q) : coef (0 : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) s = 0 := by
  simp [coef]

/-- The part of `X` whose strings have the excited sites `A`. -/
def exPart (A : Finset (Fin n)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ := strPart (fun s => excited s = A) X

theorem sum_exPart (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : ∑ A, exPart A X = X := by
  have hq := one_le_of_neZero q
  refine ext_coef hq fun s => ?_
  rw [coef_sum, Finset.sum_eq_single (excited s)]
  · exact coef_strPart_of hq X (P := fun t => excited t = excited s) (t := s) rfl
  · intro A _ hA
    exact coef_strPart_of_not hq X (P := fun t => excited t = A) (t := s) (Ne.symm hA)
  · exact fun h => absurd (Finset.mem_univ _) h

theorem sum_hsN_exPart (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : ∑ A, hsN (exPart A X) = hsN X := by
  have hq := one_le_of_neZero q
  rw [Finset.sum_congr rfl fun A _ => hsN_eq_sum_coef hq (exPart A X), ← Finset.mul_sum, Finset.sum_comm,
    hsN_eq_sum_coef hq X]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (excited s)]
  · rw [exPart, coef_strPart_of hq X (P := fun t => excited t = excited s) (t := s) rfl]
  · intro A _ hA
    rw [exPart, coef_strPart_of_not hq X (P := fun t => excited t = A) (t := s) (Ne.symm hA), norm_zero, zero_pow two_ne_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem excited_eq_of_coef_exPart {A : Finset (Fin n)} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    {s : Fin j → PString n q}
    (h : coef (exPart A X) s ≠ 0) : excited s = A := by
  by_contra h1
  exact h (coef_strPart_of_not (one_le_of_neZero q) X (P := fun t => excited t = A) (t := s) h1)

theorem exPart_eq_zero {L : ℕ} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : X ∈ lowOps n q j L)
    {A : Finset (Fin n)} (hA : L < A.card) :
    exPart A X = 0 := by
  refine ext_coef (one_le_of_neZero q) fun s => ?_
  rw [coef_zero]
  by_contra h
  have h1 := excited_eq_of_coef_exPart h
  refine h ?_
  rw [exPart, coef_strPart_of (one_le_of_neZero q) X (P := fun t => excited t = A) (t := s) h1]
  exact mem_lowOps.1 hX s (by rw [h1]; exact hA)

theorem hsN_zero_eq {ι : Type*} [Fintype ι] : hsN (0 : Matrix ι ι ℂ) = 0 := by
  simp [hsN]

/-- The number of subsets with at most `m` elements. -/
theorem card_smallSubsets_le {β : Type*} [Fintype β] [DecidableEq β] (m : ℕ) :
    ((Finset.univ : Finset (Finset β)).filter fun s => s.card ≤ m).card ≤ (Fintype.card β + 1) ^ m := by
  induction m with
  | zero =>
    have h : ((Finset.univ : Finset (Finset β)).filter fun s => s.card ≤ 0) ⊆ {∅} := by
      intro s hs
      have hs' : s.card ≤ 0 := (Finset.mem_filter.1 hs).2
      exact Finset.mem_singleton.2 (Finset.card_eq_zero.1 (Nat.le_zero.1 hs'))
    calc ((Finset.univ : Finset (Finset β)).filter fun s => s.card ≤ 0).card
        ≤ ({∅} : Finset (Finset β)).card := Finset.card_le_card h
      _ = (Fintype.card β + 1) ^ 0 := by rw [Finset.card_singleton, pow_zero]
  | succ m ih =>
    have h : ((Finset.univ : Finset (Finset β)).filter fun s => s.card ≤ m + 1) ⊆
        (((Finset.univ : Finset (Finset β)).filter fun s => s.card ≤ m) ×ˢ (Finset.univ : Finset (Option β))).image
          fun p : Finset β × Option β => p.2.elim p.1 fun b => insert b p.1 := by
      intro s hs
      have hc : s.card ≤ m + 1 := (Finset.mem_filter.1 hs).2
      refine Finset.mem_image.2 ?_
      rcases s.eq_empty_or_nonempty with h0 | ⟨b, hb⟩
      · have h1 : s.card ≤ m := (Finset.card_eq_zero.2 h0).le.trans (Nat.zero_le m)
        exact ⟨(s, none), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, Finset.mem_univ _⟩, rfl⟩
      · have h1 : (s.erase b).card ≤ m := by
          rw [Finset.card_erase_of_mem hb]
          omega
        exact ⟨(s.erase b, some b), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_univ _⟩, Finset.insert_erase hb⟩
    calc ((Finset.univ : Finset (Finset β)).filter fun s => s.card ≤ m + 1).card
        ≤ _ := Finset.card_le_card h
      _ ≤ (((Finset.univ : Finset (Finset β)).filter fun s => s.card ≤ m) ×ˢ
            (Finset.univ : Finset (Option β))).card := Finset.card_image_le
      _ = ((Finset.univ : Finset (Finset β)).filter fun s => s.card ≤ m).card * (Fintype.card β + 1) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_option]
      _ ≤ (Fintype.card β + 1) ^ m * (Fintype.card β + 1) := Nat.mul_le_mul_right _ ih
      _ = (Fintype.card β + 1) ^ (m + 1) := (pow_succ _ _).symm

theorem sum_sqrt_exPart_le {L : ℕ} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : X ∈ lowOps n q j L) :
    ∑ A, √(hsN (exPart A X)) ≤ √(((n : ℝ) + 1) ^ L) * √(hsN X) := by
  have hN : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ L := by positivity
  rw [← Real.sqrt_mul hN]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ L), √(hsN (exPart A X)) =
      ∑ A, √(hsN (exPart A X)) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA => ?_
    have h2 : L < A.card := by
      by_contra h3
      exact hA (Finset.mem_filter.2 ⟨Finset.mem_univ A, not_lt.1 h3⟩)
    rw [exPart_eq_zero hX h2, hsN_zero_eq, Real.sqrt_zero]
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Finset (Fin n))).filter fun A => A.card ≤ L)
    (f := fun A => √(hsN (exPart A X)))
  have h3 : ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ L), √(hsN (exPart A X)) ^ 2 ≤
      hsN X := by
    rw [Finset.sum_congr rfl fun A _ => Real.sq_sqrt (hsN_nonneg (exPart A X)), ← sum_hsN_exPart X]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun A _ _ => hsN_nonneg _
  have h4 : (((Finset.univ : Finset (Finset (Fin n))).filter fun A => A.card ≤ L).card : ℝ) ≤ ((n : ℝ) + 1) ^ L := by
    have h5 := card_smallSubsets_le (β := Fin n) L
    rw [Fintype.card_fin] at h5
    exact_mod_cast h5
  rw [← h1]
  exact h2.trans (mul_le_mul h4 h3 (Finset.sum_nonneg fun A _ => sq_nonneg _) hN)

theorem hsRe_zero_left_eq {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℂ) : hsRe (0 : Matrix ι ι ℂ) Y = 0 := by
  simp [Rqc.hsRe]

theorem hsRe_zero_right_eq {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℂ) : hsRe Y (0 : Matrix ι ι ℂ) = 0 := by
  simp [Rqc.hsRe]

/-- **Different permutations are almost orthogonal.** Split `X` and `Y` by the set of excited sites; there are at most
`(n + 1) ^ L` sets of at most `L` sites. -/
theorem abs_hsRe_permOpι_le (hq : 2 ≤ q) {π π' : Equiv.Perm (Fin j)} (h : π ≠ π') {L : ℕ}
    {X Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : X ∈ lowOps n q j L) (hY : Y ∈ lowOps n q j L) :
    |hsRe (permOpι (Reg n q) π * X) (permOpι (Reg n q) π' * Y)| ≤ overlapBound n q L * (√(hsN X) * √(hsN Y)) := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hc : (0 : ℝ) ≤ (q : ℝ) ^ (2 * L) / (q : ℝ) ^ n := by positivity
  have hpair : ∀ A B : Finset (Fin n),
      |hsRe (permOpι (Reg n q) π * exPart A X) (permOpι (Reg n q) π' * exPart B Y)| ≤
        (q : ℝ) ^ (2 * L) / (q : ℝ) ^ n * (√(hsN (exPart A X)) * √(hsN (exPart B Y))) := by
    intro A B
    have hr : 0 ≤ √(hsN (exPart A X)) * √(hsN (exPart B Y)) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    by_cases hA : A.card ≤ L
    · by_cases hB : B.card ≤ L
      · refine (abs_hsRe_permOpι_le_of_subset hq h (A := A) (B := B)
          (fun s hs => (excited_eq_of_coef_exPart hs).subset)
          (fun s hs => (excited_eq_of_coef_exPart hs).subset)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ hr
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ hqr ((Finset.card_union_le A B).trans (by omega))
      · refine le_trans (le_of_eq ?_) (mul_nonneg hc hr)
        rw [exPart_eq_zero hY (not_le.1 hB), Matrix.mul_zero, hsRe_zero_right_eq, abs_zero]
    · refine le_trans (le_of_eq ?_) (mul_nonneg hc hr)
      rw [exPart_eq_zero hX (not_le.1 hA), Matrix.mul_zero, hsRe_zero_left_eq, abs_zero]
  have e1 : hsRe (permOpι (Reg n q) π * X) (permOpι (Reg n q) π' * Y) =
      ∑ A, ∑ B, hsRe (permOpι (Reg n q) π * exPart A X) (permOpι (Reg n q) π' * exPart B Y) := by
    have eX : permOpι (Reg n q) π * X = ∑ A, permOpι (Reg n q) π * exPart A X := by
      rw [← Matrix.mul_sum, sum_exPart]
    have eY : permOpι (Reg n q) π' * Y = ∑ B, permOpι (Reg n q) π' * exPart B Y := by
      rw [← Matrix.mul_sum, sum_exPart]
    rw [eX, eY, PermSpaces.hsRe_sum_left]
    exact Finset.sum_congr rfl fun A _ => PermSpaces.hsRe_sum_right _ _
  obtain ⟨N, hN⟩ : ∃ N, N = √(((n : ℝ) + 1) ^ L) := ⟨_, rfl⟩
  have hNN : N * N = ((n : ℝ) + 1) ^ L := by
    rw [hN]
    exact Real.mul_self_sqrt (by positivity)
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Real.sqrt_nonneg _
  have hXs := sum_sqrt_exPart_le hX
  have hYs := sum_sqrt_exPart_le hY
  rw [← hN] at hXs hYs
  calc |hsRe (permOpι (Reg n q) π * X) (permOpι (Reg n q) π' * Y)|
      ≤ ∑ A, ∑ B, |hsRe (permOpι (Reg n q) π * exPart A X) (permOpι (Reg n q) π' * exPart B Y)| := by
        rw [e1]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ A, ∑ B, (q : ℝ) ^ (2 * L) / (q : ℝ) ^ n * (√(hsN (exPart A X)) * √(hsN (exPart B Y))) :=
        Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => hpair A B
    _ = (q : ℝ) ^ (2 * L) / (q : ℝ) ^ n * ((∑ A, √(hsN (exPart A X))) * ∑ B, √(hsN (exPart B Y))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (q : ℝ) ^ (2 * L) / (q : ℝ) ^ n * ((N * √(hsN X)) * (N * √(hsN Y))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hXs hYs (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
          (mul_nonneg hN0 (Real.sqrt_nonneg _))) hc
    _ = overlapBound n q L * (√(hsN X) * √(hsN Y)) := by
        unfold overlapBound
        rw [← hNN]
        ring

/-! ## The form of one layer -/

omit [NeZero q] in
theorem hsRe_matchMean_le_hsN (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : hsRe X (matchMean q j n X) ≤ hsN X := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [hsRe_matchMean_self, inv_mul_le_iff₀ hf]
  refine (Finset.sum_le_sum fun σ _ => PermSpaces.hsN_layT_le σ X).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

omit [NeZero q] in
theorem hsN_matchMean_le_hsN (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : hsN (matchMean q j n X) ≤ hsN X := by
  have h := hsN_matchMean_le_of_form (S := (⊤ : Submodule ℂ (Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ))) (b := 1)
      (fun _ _ => Submodule.mem_top)
    (fun Y _ => by
      rw [one_mul]
      exact hsRe_matchMean_le_hsN Y) (X := X) Submodule.mem_top
  rwa [one_pow, one_mul] at h

omit [NeZero q] in
/-- The square root of the form is a seminorm. -/
theorem hsRe_matchMean_add_le {A B : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : hsRe A (matchMean q j n A) ≤ a ^ 2) (hB : hsRe B (matchMean q j n B) ≤ b ^ 2) :
    hsRe (A + B) (matchMean q j n (A + B)) ≤ (a + b) ^ 2 := by
  have h2 : hsRe A (matchMean q j n B) ≤ a * b := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg ha hb)).2
    calc hsRe A (matchMean q j n B) ^ 2 ≤ hsRe A (matchMean q j n A) * hsRe B (matchMean q j n B) :=
          sq_hsRe_matchMean_le A B
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hA hB (hsRe_matchMean_self_nonneg B) (sq_nonneg a)
      _ = (a * b) ^ 2 := by ring
  have h3 : hsRe B (matchMean q j n A) = hsRe A (matchMean q j n B) :=
    (hsRe_matchMean_symm B A).trans (Rqc.hsRe_symm _ _)
  have h4 : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
  rw [map_add, Rqc.hsRe_add_left, Rqc.hsRe_add_right, Rqc.hsRe_add_right, h3, h4]
  linarith only [h2, hA, hB]

/-- The orthogonal projection to a space of operators. -/
theorem exists_orthogonal_part {ι : Type*} [Fintype ι] (S : Submodule ℂ (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    ∃ s ∈ S, ∀ Z ∈ S, (Zᴴ * (X - s)).trace = 0 := by
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℂ (EuclideanSpace ℂ (ι × ι)), K = S.map (Rqc.vecE (ι := ι)).toLinearMap := ⟨_, rfl⟩
  have h1 : ∀ y ∈ K, ∃ s ∈ S, Rqc.vecE s = y := by
    rw [hK]
    exact fun y hy => Submodule.mem_map.1 hy
  have h2 : ∀ Z ∈ S, Rqc.vecE Z ∈ K := by
    rw [hK]
    exact fun Z hZ => Submodule.mem_map_of_mem hZ
  obtain ⟨s, hs, hs'⟩ := h1 _ (Submodule.starProjection_apply_mem K (Rqc.vecE X))
  refine ⟨s, hs, fun Z hZ => ?_⟩
  have h := (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal (K := K) (Rqc.vecE X))
    (Rqc.vecE Z) (h2 Z hZ)
  rw [← hs', ← map_sub Rqc.vecE X s] at h
  rw [← Rqc.inner_vecE]
  exact h

/-- A double sum is close to its diagonal part if the other terms are small. -/
theorem abs_sum_sum_sub_le {κ : Type*} [Fintype κ] {T : κ → κ → ℝ} {N : κ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hN : ∀ i, 0 ≤ N i) (h : ∀ i k, i ≠ k → |T i k| ≤ e * (N i * N k)) :
    |∑ i, ∑ k, T i k - ∑ i, T i i| ≤ e * (∑ i, N i) ^ 2 := by
  classical
  have h1 : ∑ i, ∑ k, T i k - ∑ i, T i i = ∑ i, ∑ k ∈ Finset.univ.erase i, T i k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∑ k ∈ Finset.univ.erase i, T i k + T i i = ∑ k, T i k :=
      Finset.sum_erase_add Finset.univ (T i) (Finset.mem_univ i)
    linarith only [h2]
  have h3 : e * (∑ i, N i) ^ 2 = ∑ i, ∑ k, e * (N i * N k) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [h1, h3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk => h i k (Finset.ne_of_mem_erase hk).symm).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ =>
    mul_nonneg he (mul_nonneg (hN i) (hN k))

/-- A traceless operator is orthogonal to the strings that do not cover all copies. -/
theorem trace_permOpι_mul_strPart {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X)
    (π : Equiv.Perm (Fin j)) (Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    ((permOpι (Reg n q) π * strPart (fun s => ¬ Covers s) Y)ᴴ * X).trace = 0 := by
  classical
  rw [strPart, Matrix.mul_sum, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]
  by_cases hs : Covers s
  · rw [ite_eq_right (not_not.2 hs), star_zero, zero_smul]
  · rw [trace_permOpι_mul_of_isTraceless hX hs π, smul_zero]

/-- **The form of one layer on `∑ π, π w_π`**, if this operator is orthogonal to the parts of `π w_π` with strings that do
not cover all copies. -/
theorem hsRe_matchMean_near_le (hq : 2 ≤ q) {J : ℕ} {b y : ℝ} (hb : 0 ≤ b)
    (hy : y = j.factorial * overlapBound n q (2 * J)) (hy1 : y ≤ 1 / 2)
    (hlow : ∀ Z ∈ lowOps n q j J, (∀ s, coef Z s ≠ 0 → Covers s) → hsRe Z (matchMean q j n Z) ≤ b ^ 2 * hsN Z)
    {w : Equiv.Perm (Fin j) → Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hw : ∀ π, w π ∈ lowOps n q j J)
    {S : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hS : S = ∑ π, permOpι (Reg n q) π * w π)
    (horth : ∀ π, hsRe (permOpι (Reg n q) π * strPart (fun s => ¬ Covers s) (w π)) S = 0) :
    hsRe S (matchMean q j n S) ≤ ((b + y + √y) * (1 + y)) ^ 2 * hsN S := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨o, ho⟩ : ∃ o, o = overlapBound n q (2 * J) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = j.factorial := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Equiv.Perm (Fin j) → ℝ, ∀ π, N π = √(hsN (w π)) := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ π, N π := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ π, hsN (w π) := ⟨_, rfl⟩
  rw [← ho, ← hr] at hy
  have ho0 : 0 ≤ o := by
    rw [ho]
    exact overlapBound_nonneg n q (2 * J)
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact Nat.cast_nonneg _
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact mul_nonneg hr0 ho0
  have hN0 : ∀ π, 0 ≤ N π := fun π => by
    rw [hN]
    exact Real.sqrt_nonneg _
  have hNsq : ∀ π, N π ^ 2 = hsN (w π) := fun π => by
    rw [hN]
    exact Real.sq_sqrt (hsN_nonneg _)
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact Finset.sum_nonneg fun π _ => hN0 π
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact Finset.sum_nonneg fun π _ => hsN_nonneg _
  have hWa : W ^ 2 ≤ r * a := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin j)))) (f := N)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← hr, ← hW,
      Finset.sum_congr rfl fun π _ => hNsq π, ← ha] at h1
    exact h1
  have hoW : o * W ^ 2 ≤ y * a := by
    have h1 := mul_le_mul_of_nonneg_left hWa ho0
    rw [hy]
    linarith only [h1]
  have hw2 : ∀ π, w π ∈ lowOps n q j (2 * J) := fun π => lowOps_mono (by omega) (hw π)
  have hJ2 : ∀ {Z : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ},
      Z ∈ lowOps n q j J → Z ∈ lowOps n q j (2 * J) := fun hZ => lowOps_mono (by omega) hZ
  have hS' : ∀ Z : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
      hsRe Z S = ∑ τ, hsRe Z (permOpι (Reg n q) τ * w τ) := fun Z => by
    rw [hS]
    exact PermSpaces.hsRe_sum_right _ _
  -- the norm of the operator
  have h1 : (1 - y) * a ≤ hsN S := by
    have e1 : hsN S = ∑ π, ∑ τ, hsRe (permOpι (Reg n q) π * w π) (permOpι (Reg n q) τ * w τ) := by
      have e2 : hsN S = hsRe S S := rfl
      have e3 : hsRe S S = ∑ π, hsRe (permOpι (Reg n q) π * w π) S := by
        exact (hS' S).trans (Finset.sum_congr rfl fun π _ => Rqc.hsRe_symm _ _)
      rw [e2, e3]
      exact Finset.sum_congr rfl fun π _ => hS' _
    have e2 := abs_sum_sum_sub_le (T := fun π τ => hsRe (permOpι (Reg n q) π * w π) (permOpι (Reg n q) τ * w τ))
      (N := N) ho0 hN0 fun π τ hne => by
        have h2 := abs_hsRe_permOpι_le hq hne (hw2 π) (hw2 τ)
        rw [← ho, ← hN, ← hN] at h2
        exact h2
    have e3 : ∑ π, hsRe (permOpι (Reg n q) π * w π) (permOpι (Reg n q) π * w π) = a := by
      rw [ha]
      exact Finset.sum_congr rfl fun π _ => hsRe_permOpι_mul_self π _ _
    rw [← e1, e3, ← hW] at e2
    linarith only [(abs_le.1 e2).1, hoW]
  -- the parts that do not cover all copies
  have h2 : ∀ π, √(hsN (strPart (fun s => ¬ Covers s) (w π))) ≤ o * W := by
    intro π
    obtain ⟨l, hl⟩ : ∃ l, l = strPart (fun s => ¬ Covers s) (w π) := ⟨_, rfl⟩
    have hl2 : l ∈ lowOps n q j (2 * J) := by
      rw [hl]
      exact hJ2 (strPart_mem_lowOps _ (hw π))
    have e1 := horth π
    rw [← hl, hS', ← Finset.sum_erase_add _ _ (Finset.mem_univ π), hsRe_permOpι_mul_self] at e1
    have e2 : hsRe l (w π) = hsN l := by
      rw [hl]
      exact hsRe_strPart_self hq1 _ _
    rw [e2] at e1
    rw [← hl]
    obtain ⟨t, ht⟩ : ∃ t, t = √(hsN l) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by
      rw [ht]
      exact Real.sqrt_nonneg _
    have ht2 : t ^ 2 = hsN l := by
      rw [ht]
      exact Real.sq_sqrt (hsN_nonneg l)
    have e3 : |∑ τ ∈ Finset.univ.erase π, hsRe (permOpι (Reg n q) π * l) (permOpι (Reg n q) τ * w τ)| ≤
        t * (o * W) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have e4 : ∀ τ ∈ Finset.univ.erase π,
          |hsRe (permOpι (Reg n q) π * l) (permOpι (Reg n q) τ * w τ)| ≤ t * o * N τ := by
        intro τ hτ
        have h3 := abs_hsRe_permOpι_le hq (Finset.ne_of_mem_erase hτ).symm hl2 (hw2 τ)
        rw [← ho, ← ht, ← hN] at h3
        linarith only [h3]
      refine (Finset.sum_le_sum e4).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun τ _ _ =>
        mul_nonneg (mul_nonneg ht0 ho0) (hN0 τ)).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, ← hW]
      ring
    have e5 : t * t ≤ t * (o * W) := by
      have h3 := (abs_le.1 e3).1
      rw [← ht2] at e1
      linarith only [h3, e1]
    rw [← ht]
    rcases ht0.eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg ho0 hW0
    · exact le_of_mul_le_mul_left e5 h0
  -- the form on every `w π`
  have h3 : ∀ π, hsRe (w π) (matchMean q j n (w π)) ≤ (b * N π + o * W) ^ 2 := by
    intro π
    have e1 := strPart_add_strPart_not hq1 Covers (w π)
    have e2 : hsRe (strPart Covers (w π)) (matchMean q j n (strPart Covers (w π))) ≤ (b * N π) ^ 2 := by
      refine (hlow _ (strPart_mem_lowOps _ (hw π)) fun s hs => ?_).trans ?_
      · by_contra h4
        exact hs (coef_strPart_of_not hq1 _ h4)
      · rw [mul_pow, hNsq]
        exact mul_le_mul_of_nonneg_left (hsN_strPart_le hq1 _ _) (sq_nonneg b)
    have e3 : hsRe (strPart (fun s => ¬ Covers s) (w π)) (matchMean q j n (strPart (fun s => ¬ Covers s) (w π))) ≤
        (o * W) ^ 2 := by
      refine (hsRe_matchMean_le_hsN _).trans ?_
      rw [← Real.sq_sqrt (hsN_nonneg (strPart (fun s => ¬ Covers s) (w π)))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h2 π) 2
    have e4 := hsRe_matchMean_add_le (mul_nonneg hb (hN0 π)) (mul_nonneg ho0 hW0) e2 e3
    rwa [e1] at e4
  -- the form of the operator
  have h4 : hsRe S (matchMean q j n S) ≤ ∑ π, (b * N π + o * W) ^ 2 + y * a := by
    have eM : matchMean q j n S = ∑ τ, permOpι (Reg n q) τ * matchMean q j n (w τ) := by
      rw [hS, map_sum]
      exact Finset.sum_congr rfl fun τ _ => matchMean_permOpι_mul τ (w τ)
    have e1 : hsRe S (matchMean q j n S) =
        ∑ π, ∑ τ, hsRe (permOpι (Reg n q) π * w π) (permOpι (Reg n q) τ * matchMean q j n (w τ)) := by
      have e3 : hsRe S (matchMean q j n S) = ∑ π, hsRe (permOpι (Reg n q) π * w π) (matchMean q j n S) := by
        exact (Rqc.hsRe_symm _ _).trans ((hS' _).trans (Finset.sum_congr rfl fun π _ => Rqc.hsRe_symm _ _))
      rw [e3, eM]
      exact Finset.sum_congr rfl fun π _ => PermSpaces.hsRe_sum_right _ _
    have e2 := abs_sum_sum_sub_le
      (T := fun π τ => hsRe (permOpι (Reg n q) π * w π) (permOpι (Reg n q) τ * matchMean q j n (w τ)))
      (N := N) ho0 hN0 fun π τ hne => by
        have h5 := abs_hsRe_permOpι_le hq hne (hw2 π) (matchMean_mem_lowOps (hw τ))
        have h6 : √(hsN (matchMean q j n (w τ))) ≤ N τ := by
          rw [hN]
          exact Real.sqrt_le_sqrt (hsN_matchMean_le_hsN _)
        rw [← ho, ← hN π] at h5
        exact h5.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (hN0 π)) ho0)
    have e3 : ∑ π, hsRe (permOpι (Reg n q) π * w π) (permOpι (Reg n q) π * matchMean q j n (w π)) ≤
        ∑ π, (b * N π + o * W) ^ 2 :=
      Finset.sum_le_sum fun π _ => by
        rw [hsRe_permOpι_mul_self]
        exact h3 π
    rw [← e1, ← hW] at e2
    linarith only [(abs_le.1 e2).2, hoW, e3]
  -- the sum of the squares
  have h5 : ∑ π, (b * N π + o * W) ^ 2 ≤ (b + y) ^ 2 * a := by
    have e1 : ∑ π, (b * N π + o * W) ^ 2 = b ^ 2 * a + 2 * b * (o * W ^ 2) + r * o * (o * W ^ 2) := by
      have e2 : ∀ π, (b * N π + o * W) ^ 2 = b ^ 2 * hsN (w π) + 2 * b * o * W * N π + (o * W) ^ 2 := fun π => by
        rw [← hNsq]
        ring
      rw [Finset.sum_congr rfl fun π _ => e2 π, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← ha, ← hW, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, ← hr]
      ring
    have e3 := mul_le_mul_of_nonneg_left hoW (mul_nonneg zero_le_two hb)
    have e4 := mul_le_mul_of_nonneg_left hoW hy0
    rw [e1, ← hy]
    linarith only [e3, e4]
  -- numbers
  obtain ⟨g, hg⟩ : ∃ g, g = √y := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Real.sqrt_nonneg _
  have hg2 : g ^ 2 = y := by
    rw [hg]
    exact Real.sq_sqrt hy0
  have h6 : (b + y) ^ 2 * a + y * a ≤ (b + y + g) ^ 2 * a := by
    have e1 : (b + y + g) ^ 2 * a = (b + y) ^ 2 * a + g ^ 2 * a + 2 * ((b + y) * g) * a := by ring
    have e2 : 0 ≤ 2 * ((b + y) * g) * a :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (add_nonneg hb hy0) hg0)) ha0
    rw [e1, hg2]
    linarith only [e2]
  have h7 : a ≤ (1 + y) ^ 2 * hsN S := by
    have e1 : (1 + y) ^ 2 * ((1 - y) * a) = a + y * (1 - y - y ^ 2) * a := by ring
    have e2 : 0 ≤ 1 - y - y ^ 2 := by nlinarith only [hy0, hy1]
    have e3 : 0 ≤ y * (1 - y - y ^ 2) * a := mul_nonneg (mul_nonneg hy0 e2) ha0
    have e4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 + y))
    rw [e1] at e4
    linarith only [e3, e4]
  rw [← hg]
  calc hsRe S (matchMean q j n S) ≤ (b + y + g) ^ 2 * a := by linarith only [h4, h5, h6]
    _ ≤ (b + y + g) ^ 2 * ((1 + y) ^ 2 * hsN S) := mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
    _ = ((b + y + g) * (1 + y)) ^ 2 * hsN S := by ring

/-- **All traceless operators.** -/
theorem hsRe_matchMean_le_of_traceless (hq : 2 ≤ q) {J : ℕ} {b δ y : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hy : y = j.factorial * overlapBound n q (2 * J)) (hy1 : y ≤ 1 / 2)
    (hlow : ∀ Z ∈ lowOps n q j J, (∀ s, coef Z s ≠ 0 → Covers s) → hsRe Z (matchMean q j n Z) ≤ b ^ 2 * hsN Z)
    (hhigh : ∀ Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, (∀ Z ∈ nearPerm n q j J, (Zᴴ * Y).trace = 0) →
      hsN (matchMean q j n Y) ≤ δ ^ 2 * hsN Y)
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    hsRe X (matchMean q j n X) ≤ ((b + y + √y) * (1 + y) + √δ) ^ 2 * hsN X := by
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact mul_nonneg (Nat.cast_nonneg _) (overlapBound_nonneg n q (2 * J))
  obtain ⟨S, hS, hSp⟩ := exists_orthogonal_part (nearPerm n q j J) X
  obtain ⟨p, hp⟩ : ∃ p, p = X - S := ⟨_, rfl⟩
  rw [← hp] at hSp
  have hXS : X = S + p := by
    rw [hp]
    abel
  obtain ⟨w, hw, hwS⟩ := mem_nearPerm.1 hS
  -- the two parts are orthogonal
  have hN : hsN X = hsN S + hsN p := by
    rw [hXS, hsN_add, hSp S hS, Complex.zero_re, mul_zero, add_zero]
  have horth : ∀ π, hsRe (permOpι (Reg n q) π * strPart (fun s => ¬ Covers s) (w π)) S = 0 := by
    intro π
    obtain ⟨l, hl⟩ : ∃ l, l = strPart (fun s => ¬ Covers s) (w π) := ⟨_, rfl⟩
    have h1 : ((permOpι (Reg n q) π * l)ᴴ * X).trace = 0 := by
      rw [hl]
      exact trace_permOpι_mul_strPart hX π (w π)
    have hl2 : l ∈ lowOps n q j J := by
      rw [hl]
      exact strPart_mem_lowOps _ (hw π)
    obtain ⟨v, hv⟩ : ∃ v : Equiv.Perm (Fin j) → Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
        ∀ τ, v τ = if τ = π then l else 0 := ⟨_, fun _ => rfl⟩
    have hv1 : v π = l := by rw [hv, ite_eq_left (rfl : π = π)]
    have hv0 : ∀ τ, τ ≠ π → v τ = 0 := fun τ h => by rw [hv, ite_eq_right h]
    have hmem : permOpι (Reg n q) π * l ∈ nearPerm n q j J := by
      refine mem_nearPerm.2 ⟨v, fun τ => ?_, ?_⟩
      · by_cases h3 : τ = π
        · rw [h3, hv1]
          exact hl2
        · rw [hv0 τ h3]
          exact Submodule.zero_mem _
      · rw [Finset.sum_eq_single π, hv1]
        · intro τ _ h3
          rw [hv0 τ h3, Matrix.mul_zero]
        · exact fun h3 => absurd (Finset.mem_univ π) h3
    have h2 := hSp _ hmem
    have h3 : S = X - p := by
      rw [hXS]
      abel
    rw [← hl]
    calc hsRe (permOpι (Reg n q) π * l) S = hsRe (permOpι (Reg n q) π * l) (X - p) := congrArg _ h3
      _ = ((permOpι (Reg n q) π * l)ᴴ * X).trace.re - ((permOpι (Reg n q) π * l)ᴴ * p).trace.re :=
          Rqc.hsRe_sub_right _ _ _
      _ = 0 := by rw [h1, h2, sub_self]
  have h1 := hsRe_matchMean_near_le hq hb hy hy1 hlow hw hwS.symm horth
  have hN0 := hsN_nonneg X
  obtain ⟨g, hg⟩ : ∃ g, g = (b + y + √y) * (1 + y) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact mul_nonneg (add_nonneg (add_nonneg hb hy0) (Real.sqrt_nonneg _)) (by linarith only [hy0])
  rw [← hg] at h1 ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = √(hsN X) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact Real.sqrt_nonneg _
  have ht2 : t ^ 2 = hsN X := by
    rw [ht]
    exact Real.sq_sqrt hN0
  have h2 : hsRe S (matchMean q j n S) ≤ (g * t) ^ 2 := by
    rw [mul_pow, ht2]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hN, hsN_nonneg p]) (sq_nonneg g))
  -- the part far from the permutations
  have h3 : hsRe p (matchMean q j n p) ≤ δ * hsN p := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hδ (hsN_nonneg p))).2
    calc hsRe p (matchMean q j n p) ^ 2 ≤ hsN p * hsN (matchMean q j n p) := Rqc.sq_hsRe_le_mul _ _
      _ ≤ hsN p * (δ ^ 2 * hsN p) := mul_le_mul_of_nonneg_left (hhigh p hSp) (hsN_nonneg p)
      _ = (δ * hsN p) ^ 2 := by ring
  have h4 : hsRe p (matchMean q j n p) ≤ (√δ * t) ^ 2 := by
    rw [mul_pow, ht2, Real.sq_sqrt hδ]
    exact h3.trans (mul_le_mul_of_nonneg_left (by linarith only [hN, hsN_nonneg S]) hδ)
  have h5 := hsRe_matchMean_add_le (mul_nonneg hg0 ht0) (mul_nonneg (Real.sqrt_nonneg δ) ht0) h2 h4
  rw [← hXS] at h5
  refine h5.trans (le_of_eq ?_)
  rw [← ht2]
  ring

end StrongKDesign.MatchingStrongRelative

end
