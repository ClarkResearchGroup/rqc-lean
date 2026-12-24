import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import PathGap.Qubit.Criterion
import PathGap.Qubit.OpSystem
import PathGap.Qubit.PairRelations
import RqcLean.Matrix.PauliLabelWitt

/-!
# Comparison of Haar and Clifford layers through commuting pairs of labels

Let `S` be a Pauli system on `n ≥ 2` sites whose Clifford layers satisfy the bound with the constant `c`. This file
proves the same bound for the Haar layers from the finite data of a `PairCertificate n α β r κ₇` with `α β = c ^ 2`, if
the pair defect `R = ∑ F P ∘ F Q`, over the ordered pairs of distinct commuting labels, is at least `r`. This is the
argument of Section 6.5 of Z. Dong and X. Fan, arXiv:2609.40164. The square root in the constant is removed by a
rescaling of one layer: the inequality used is `2 Re ⟨y₀, y₁⟩ ≤ α ‖y₀‖² + β ‖y₁‖²`.

The proof takes a vector `u` for which `R u` is the normalised projection of `y₀ + y₁` onto the vectors fixed by both
Clifford layers, and the map `T f = ∑ f(P, Q) F P (F Q u)`. Subtracting a multiple of `(T z₀, T z₁)`, with the vectors
`z₀`, `z₁` of the certificate, from `(y₀, y₁)` reduces the inequality to the Clifford bound and to the sign of the form
at `(T z₀, T z₁)`. This sign follows from the positivity of the invariant matrix `⟨F P (F Q u), F P' (F Q' u)⟩`.

## Main results

* `eq_of_rel_eq`, `eq_of_canonWord_eq`: an invariant function of two pairs depends only on the relation between them,
  and a function of one pair that is invariant under a completed layer depends only on the canonical word;
* `PairCertificate.b_form_nonneg`, `PairCertificate.sum_Y_nonpos`: the positivity on the algebra of the 17 relations,
  and the resulting inequality for the values of an invariant positive semidefinite matrix;
* `PauliSystem.pair_form`, **`PauliSystem.pair_comparison`**: the comparison for vectors of the two completed Haar
  layers in a subspace `W` that is invariant under all `C r` and `F p`;
* `PauliSystem.haarBound_of_pairDefect`: `HaarBound c` if the pair defect is at least `r` on the vectors of `cliffAll`
  that are orthogonal to `haarAll`;
* `PauliSystem.pairDefect_ge_of_H`, **`PauliSystem.haarBound_of_pairCertificate`**: with `d = 2 ^ n`, this holds for
  `r ≤ (d - 8) (d + 1) (d + 2) (d - 16) / 128`, which is `3366` for `n = 5` and `90090` for `n = 6`.
-/

open Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

variable {n : ℕ}

/-! ## Invariant functions of two pairs -/

/-- The transvection along `r` on both labels. -/
def transPair (r : PauliLabel n) (ω : LabelPair n) : LabelPair n := (transvection r ω.1, transvection r ω.2)

lemma transPair_transPair (r : PauliLabel n) (ω : LabelPair n) : transPair r (transPair r ω) = ω :=
  Prod.ext (transvection_transvection r _) (transvection_transvection r _)

lemma IsPair.map {g : Equiv.Perm (PauliLabel n)} (hg : g ∈ pathGroup n) {ω : LabelPair n} (h : IsPair ω) :
    IsPair (Prod.map g g ω) :=
  ⟨pathGroup_ne_zero hg h.1, pathGroup_ne_zero hg h.2.1, fun e => h.2.2.1 (g.injective e),
    (pathGroup_sympl hg _ _).trans h.2.2.2⟩

lemma IsPair.trans (hn : 2 ≤ n) (r : PauliLabel n) {ω : LabelPair n} (h : IsPair ω) : IsPair (transPair r ω) :=
  h.map (transvectionPerm_mem_pathGroup hn r)

lemma digit_step {a b a' b' : ℕ} (ha : a < 2) (ha' : a' < 2) (h : a + 2 * b = a' + 2 * b') :
    a = a' ∧ b = b' := by omega

lemma pairCode_digits (P Q R S : PauliLabel n) : pairCode P Q R S =
    (sympl P R).val + 2 * ((sympl P S).val + 2 * ((sympl Q R).val + 2 * ((sympl Q S).val
      + 2 * ((if P = R then 1 else 0) + 2 * ((if P = S then 1 else 0) + 2 * ((if P = R + S then 1 else 0)
      + 2 * ((if Q = R then 1 else 0) + 2 * ((if Q = S then 1 else 0) + 2 * ((if Q = R + S then 1 else 0)
      + 2 * ((if P + Q = R then 1 else 0) + 2 * ((if P + Q = S then 1 else 0)
      + 2 * (if P + Q = R + S then 1 else 0)))))))))))) := by
  have h : ∀ (c : Prop) [Decidable c] (m : ℕ), (if c then m else 0) = m * if c then 1 else 0 := by
    intro c _ m; split_ifs <;> simp
  rw [pairCode, h _ 16, h _ 32, h _ 64, h _ 128, h _ 256, h _ 512, h _ 1024, h _ 2048, h _ 4096]
  ring

private lemma ite_lt_two (c : Prop) [Decidable c] : (if c then 1 else 0) < 2 := by split_ifs <;> norm_num

private lemma iff_of_ite_eq {c d : Prop} [Decidable c] [Decidable d]
    (h : (if c then 1 else 0) = if d then 1 else 0) : c ↔ d := by
  by_cases hc : c <;> by_cases hd : d <;> simp_all

/-- Two pairs of pairs with the same code are related by an element of `pathGroup n`. -/
lemma exists_map_of_pairCode_eq (hn : 2 ≤ n) {P Q R S P' Q' R' S' : PauliLabel n} (h1 : IsPair (P, Q))
    (h2 : IsPair (R, S)) (h1' : IsPair (P', Q')) (h2' : IsPair (R', S'))
    (h : pairCode P Q R S = pairCode P' Q' R' S') : ∃ g ∈ pathGroup n, g P = P' ∧ g Q = Q' ∧ g R = R' ∧ g S = S' := by
  rw [pairCode_digits, pairCode_digits] at h
  obtain ⟨s1, h⟩ := digit_step (ZMod.val_lt _) (ZMod.val_lt _) h
  obtain ⟨s2, h⟩ := digit_step (ZMod.val_lt _) (ZMod.val_lt _) h
  obtain ⟨s3, h⟩ := digit_step (ZMod.val_lt _) (ZMod.val_lt _) h
  obtain ⟨s4, h⟩ := digit_step (ZMod.val_lt _) (ZMod.val_lt _) h
  obtain ⟨e1, h⟩ := digit_step (ite_lt_two _) (ite_lt_two _) h
  obtain ⟨e2, h⟩ := digit_step (ite_lt_two _) (ite_lt_two _) h
  obtain ⟨e3, h⟩ := digit_step (ite_lt_two _) (ite_lt_two _) h
  obtain ⟨e4, h⟩ := digit_step (ite_lt_two _) (ite_lt_two _) h
  obtain ⟨e5, h⟩ := digit_step (ite_lt_two _) (ite_lt_two _) h
  obtain ⟨e6, h⟩ := digit_step (ite_lt_two _) (ite_lt_two _) h
  obtain ⟨e7, h⟩ := digit_step (ite_lt_two _) (ite_lt_two _) h
  obtain ⟨e8, e9⟩ := digit_step (ite_lt_two _) (ite_lt_two _) h
  replace s1 := ZMod.val_injective 2 s1
  replace s2 := ZMod.val_injective 2 s2
  replace s3 := ZMod.val_injective 2 s3
  replace s4 := ZMod.val_injective 2 s4
  replace e1 := iff_of_ite_eq e1
  replace e2 := iff_of_ite_eq e2
  replace e3 := iff_of_ite_eq e3
  replace e4 := iff_of_ite_eq e4
  replace e5 := iff_of_ite_eq e5
  replace e6 := iff_of_ite_eq e6
  replace e7 := iff_of_ite_eq e7
  replace e8 := iff_of_ite_eq e8
  replace e9 := iff_of_ite_eq e9
  clear h
  obtain ⟨p1, p2, p3, p4⟩ := h1
  obtain ⟨r1, r2, r3, r4⟩ := h2
  obtain ⟨p1', p2', p3', p4'⟩ := h1'
  obtain ⟨r1', r2', r3', r4'⟩ := h2'
  dsimp only at p1 p2 p3 p4 r1 r2 r3 r4 p1' p2' p3' p4' r1' r2' r3' r4'
  obtain ⟨g, hg, hgx⟩ := exists_pathGroup_map_tuple hn (x := ![P, Q, R, S]) (y := ![P', Q', R', S'])
    (by
      intro c
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have k : ∀ a b c d : PauliLabel n, a + b + c + d = 0 ↔ a + b = c + d := fun a b c d => by
        rw [add_assoc, add_eq_zero_iff_eq]
      have k2 : ∀ a b : PauliLabel n, a + b = 0 ↔ a = b := add_eq_zero_iff_eq
      rw [k, k]
      rcases zmod_two_cases (c 0) with h0 | h0 <;> rcases zmod_two_cases (c 1) with h1 | h1 <;>
        rcases zmod_two_cases (c 2) with h2 | h2 <;> rcases zmod_two_cases (c 3) with h3 | h3 <;>
        simp only [h0, h1, h2, h3, zero_smul, one_smul, zero_add, add_zero, k2, eq_comm (a := (0 : PauliLabel n)), p1,
          p2, p3, r1, r2, r3, p1', p2', p3', r1', r2', r3', e1, e2, e3, e4, e5, e6, e7, e8, e9])
    (by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [s1, s2, s3, s4, p4, r4, p4', r4', sympl_comm Q P, sympl_comm S R, sympl_comm Q' P', sympl_comm S' R',
          sympl_comm R P, sympl_comm R Q, sympl_comm S P, sympl_comm S Q, sympl_comm R' P', sympl_comm R' Q',
          sympl_comm S' P', sympl_comm S' Q'])
  exact ⟨g, hg, hgx 0, hgx 1, hgx 2, hgx 3⟩

lemma relCode_choice (ω η : LabelPair n) : ∃ ω₁ η₁ : LabelPair n, (ω₁ = ω ∨ ω₁ = ω.swap) ∧
    (η₁ = η ∨ η₁ = η.swap) ∧ relCode ω η = pairCode ω₁.1 ω₁.2 η₁.1 η₁.2 := by
  unfold relCode
  rcases min_choice (min (pairCode ω.1 ω.2 η.1 η.2) (pairCode ω.2 ω.1 η.1 η.2))
    (min (pairCode ω.1 ω.2 η.2 η.1) (pairCode ω.2 ω.1 η.2 η.1)) with h | h <;> rw [h]
  · rcases min_choice (pairCode ω.1 ω.2 η.1 η.2) (pairCode ω.2 ω.1 η.1 η.2) with h | h <;> rw [h]
    · exact ⟨ω, η, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact ⟨ω.swap, η, Or.inr rfl, Or.inl rfl, rfl⟩
  · rcases min_choice (pairCode ω.1 ω.2 η.2 η.1) (pairCode ω.2 ω.1 η.2 η.1) with h | h <;> rw [h]
    · exact ⟨ω, η.swap, Or.inl rfl, Or.inr rfl, rfl⟩
    · exact ⟨ω.swap, η.swap, Or.inr rfl, Or.inr rfl, rfl⟩

/-- Invariance under transvections gives invariance under `pathGroup n`. -/
lemma eq_map_of_invariant {β : Type*} {f : LabelPair n → LabelPair n → β}
    (hinv : ∀ r, IsLocal r → ∀ ω η, IsPair ω → IsPair η → f (transPair r ω) (transPair r η) = f ω η)
    {g : Equiv.Perm (PauliLabel n)} (hg : g ∈ pathGroup n) :
    ∀ ω η, IsPair ω → IsPair η → f (Prod.map g g ω) (Prod.map g g η) = f ω η := by
  induction hg using Subgroup.closure_induction with
  | mem g h => obtain ⟨v, hv, rfl⟩ := h; exact hinv v hv
  | one => intro ω η _ _; rfl
  | mul g h _ hh ihg ihh =>
    intro ω η hω hη
    rw [← ihh ω η hω hη, ← ihg _ _ (hω.map hh) (hη.map hh)]
    rfl
  | inv g hg ih =>
    intro ω η hω hη
    rw [← ih _ _ (hω.map (inv_mem hg)) (hη.map (inv_mem hg))]
    simp [Prod.map]

/-- A function of two commuting pairs that is invariant under transvections and under the exchange of the two labels of
each pair depends only on the relation between the pairs. -/
theorem eq_of_rel_eq (hn : 2 ≤ n) {β : Type*} {f : LabelPair n → LabelPair n → β}
    (hsw₁ : ∀ ω η, IsPair ω → IsPair η → f ω.swap η = f ω η)
    (hsw₂ : ∀ ω η, IsPair ω → IsPair η → f ω η.swap = f ω η)
    (hinv : ∀ r, IsLocal r → ∀ ω η, IsPair ω → IsPair η → f (transPair r ω) (transPair r η) = f ω η)
    {ω η ω' η' : LabelPair n} (hω : IsPair ω) (hη : IsPair η) (hω' : IsPair ω') (hη' : IsPair η')
    (h : rel ω η = rel ω' η') : f ω η = f ω' η' := by
  have h := (relCode_eq_iff hω hη hω' hη').1 h
  obtain ⟨ω₁, η₁, a1, a2, a3⟩ := relCode_choice ω η
  obtain ⟨ω₂, η₂, b1, b2, b3⟩ := relCode_choice ω' η'
  have key : ∀ {ω η ω₁ η₁ : LabelPair n}, IsPair ω → IsPair η → (ω₁ = ω ∨ ω₁ = ω.swap) → (η₁ = η ∨ η₁ = η.swap) →
      IsPair ω₁ ∧ IsPair η₁ ∧ f ω₁ η₁ = f ω η := by
    rintro ω η ω₁ η₁ hω hη (rfl | rfl) (rfl | rfl)
    · exact ⟨hω, hη, rfl⟩
    · exact ⟨hω, hη.swap, hsw₂ _ _ hω hη⟩
    · exact ⟨hω.swap, hη, hsw₁ _ _ hω hη⟩
    · exact ⟨hω.swap, hη.swap, (hsw₁ _ _ hω hη.swap).trans (hsw₂ _ _ hω hη)⟩
  obtain ⟨i1, i2, i3⟩ := key hω hη a1 a2
  obtain ⟨j1, j2, j3⟩ := key hω' hη' b1 b2
  obtain ⟨g, hg, g1, g2, g3, g4⟩ := exists_map_of_pairCode_eq hn i1 i2 j1 j2 (by rw [← a3, ← b3, h])
  rw [← i3, ← j3, ← eq_map_of_invariant hinv hg ω₁ η₁ i1 i2]
  congr 1
  · exact Prod.ext g1 g2
  · exact Prod.ext g3 g4

/-- A function on commuting pairs that is invariant under transvections is constant. -/
theorem eq_of_invariant (hn : 2 ≤ n) {β : Type*} {f : LabelPair n → β}
    (hinv : ∀ r, IsLocal r → ∀ ω, IsPair ω → f (transPair r ω) = f ω) {ω ω' : LabelPair n} (hω : IsPair ω)
    (hω' : IsPair ω') : f ω = f ω' := by
  obtain ⟨g, hg, g1, g2⟩ := exists_pathGroup_map_pair hn hω.1 hω.2.1 hω.2.2.1 hω'.1 hω'.2.1 hω'.2.2.1
    (hω.2.2.2.trans hω'.2.2.2.symm)
  have h := eq_map_of_invariant (f := fun ω _ => f ω) (fun r hr ω _ hω _ => hinv r hr ω hω) hg ω ω hω hω
  rw [← h]
  exact congrArg f (Prod.ext g1 g2)

/-- The relation is invariant under transvections. -/
lemma rel_transPair (r : PauliLabel n) (ω η : LabelPair n) : rel (transPair r ω) (transPair r η) = rel ω η := by
  have hi : Function.Injective (transvection r) := (transvectionPerm r).injective
  simp only [rel, relCode, pairCode, transPair, sympl_transvection, ← transvection_add, hi.eq_iff]

lemma rel_swap_left (ω η : LabelPair n) : rel ω.swap η = rel ω η := by
  simp only [rel, relCode, Prod.fst_swap, Prod.snd_swap]
  rw [min_comm (pairCode ω.2 ω.1 η.1 η.2), min_comm (pairCode ω.2 ω.1 η.2 η.1)]

lemma rel_swap_right (ω η : LabelPair n) : rel ω η.swap = rel ω η := by
  simp only [rel, relCode, Prod.fst_swap, Prod.snd_swap]
  rw [min_comm (min (pairCode ω.1 ω.2 η.2 η.1) _)]

/-! ## Block words -/

private lemma foldl_digits_inj : ∀ (l l' : List ℕ), l.length = l'.length → (∀ d ∈ l, d < 10) → (∀ d ∈ l', d < 10) →
    ∀ a a', l.foldl (fun a d => 10 * a + d) a = l'.foldl (fun a d => 10 * a + d) a' → a = a' ∧ l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' hl _ _ a a' h
    obtain rfl := List.length_eq_zero_iff.1 hl.symm
    exact ⟨h, rfl⟩
  | cons d l ih =>
    rintro (_ | ⟨d', l'⟩) hl h1 h2 a a' h
    · simp at hl
    · have h3 := ih l' (by simpa using hl) (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) _ _ h
      have h4 := h1 d List.mem_cons_self
      have h5 := h2 d' List.mem_cons_self
      obtain ⟨h6, rfl⟩ := h3
      dsimp only at h6
      exact ⟨by omega, by rw [show d = d' by omega]⟩

lemma blockDigit_lt (ℓ b : ℕ) (ω : LabelPair n) : blockDigit ℓ b ω < 6 := by
  unfold blockDigit; split_ifs <;> norm_num

/-- Pairs with the same word code have the same digits on all blocks. -/
lemma blockDigit_eq_of_wordCode_eq {ℓ : ℕ} {ω η : LabelPair n} (h : wordCode ℓ ω = wordCode ℓ η) {b : ℕ}
    (hb : b < numBlocks n ℓ) : blockDigit ℓ b ω = blockDigit ℓ b η := by
  have hd : ∀ ω : LabelPair n, ∀ d ∈ blockWord ℓ ω, d < 10 := by
    intro ω d hd
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hd
    exact (blockDigit_lt ℓ b ω).trans (by norm_num)
  have h1 := (foldl_digits_inj _ _ (by simp [blockWord]) (hd ω) (hd η) 0 0 h).2
  exact List.map_inj_left.1 h1 b (List.mem_range.2 hb)

lemma blockIdx_lt (ℓ : ℕ) (k : Fin n) : blockIdx ℓ k < numBlocks n ℓ := by
  have := k.isLt
  unfold blockIdx numBlocks
  omega

/-- The sites of the block `b` of the completed layer `ℓ`. -/
def blockSites (n ℓ b : ℕ) : Set (Fin n) := (fun k : Fin n => blockIdx ℓ k) ⁻¹' {b}

private lemma mem_blockSites {ℓ b : ℕ} {k : Fin n} : k ∈ blockSites n ℓ b ↔ blockIdx ℓ k = b := Iff.rfl

private lemma restrictTo_eq_iff {ℓ b : ℕ} {p q : PauliLabel n} :
    restrictTo (blockSites n ℓ b) p = restrictTo (blockSites n ℓ b) q ↔
      ∀ k : Fin n, blockIdx ℓ k = b → p k = q k := by
  constructor
  · intro h k hk
    have h1 := congrFun h k
    rwa [restrictTo_of_mem _ (mem_blockSites.2 hk), restrictTo_of_mem _ (mem_blockSites.2 hk)] at h1
  · intro h
    funext k
    by_cases hk : k ∈ blockSites n ℓ b
    · rw [restrictTo_of_mem _ hk, restrictTo_of_mem _ hk, h k hk]
    · rw [restrictTo_of_notMem _ hk, restrictTo_of_notMem _ hk]

private lemma restrictTo_zero (A : Set (Fin n)) : restrictTo A (0 : PauliLabel n) = 0 := by
  funext k
  by_cases hk : k ∈ A
  · exact restrictTo_of_mem _ hk
  · exact restrictTo_of_notMem _ hk

/-- The digit in terms of the restrictions of the labels to the block. -/
private lemma blockDigit_eq (ℓ b : ℕ) (ω : LabelPair n) : blockDigit ℓ b ω =
    if restrictTo (blockSites n ℓ b) ω.1 = 0 then if restrictTo (blockSites n ℓ b) ω.2 = 0 then 0 else 1
    else if restrictTo (blockSites n ℓ b) ω.2 = 0 then 2
    else if restrictTo (blockSites n ℓ b) ω.1 = restrictTo (blockSites n ℓ b) ω.2 then 3
    else if sympl (restrictTo (blockSites n ℓ b) ω.1) (restrictTo (blockSites n ℓ b) ω.2) = 0 then 4 else 5 := by
  have h0 : ∀ p : PauliLabel n, restrictTo (blockSites n ℓ b) p = 0 ↔ ∀ k : Fin n, blockIdx ℓ k = b → p k = 0 := by
    intro p
    conv_lhs => rw [← restrictTo_zero (blockSites n ℓ b)]
    exact restrictTo_eq_iff
  have hs : sympl (restrictTo (blockSites n ℓ b) ω.1) (restrictTo (blockSites n ℓ b) ω.2)
      = ∑ k : Fin n, (if blockIdx ℓ k = b then (ω.1 k).1 * (ω.2 k).2 + (ω.1 k).2 * (ω.2 k).1 else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [restrictTo_of_mem _ (mem_blockSites.2 hk), restrictTo_of_mem _ (mem_blockSites.2 hk)]
    · rw [restrictTo_of_notMem _ (fun h => hk h), restrictTo_of_notMem _ (fun h => hk h)]
      simp
  simp only [blockDigit, h0, restrictTo_eq_iff, hs]

private lemma digit_facts {a b c d : PauliLabel n}
    (h : (if a = 0 then if b = 0 then 0 else 1 else if b = 0 then 2 else if a = b then 3
        else if sympl a b = 0 then 4 else 5)
      = if c = 0 then if d = 0 then 0 else 1 else if d = 0 then 2 else if c = d then 3
        else if sympl c d = 0 then 4 else 5) :
    (a = 0 ↔ c = 0) ∧ (b = 0 ↔ d = 0) ∧ (a = b ↔ c = d) ∧ sympl a b = sympl c d := by
  rcases eq_or_ne a 0 with rfl | h1 <;> rcases eq_or_ne b 0 with rfl | h2 <;> rcases eq_or_ne c 0 with rfl | h3 <;>
    rcases eq_or_ne d 0 with rfl | h4
  case inr.inr.inr.inr =>
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at h
    refine ⟨by simp [h1, h3], by simp [h2, h4], ?_⟩
    rcases eq_or_ne a b with rfl | h5 <;> rcases eq_or_ne c d with rfl | h6
    · simp
    · rw [ite_eq_left rfl, ite_eq_right h6] at h
      split_ifs at h <;> omega
    · rw [ite_eq_left rfl, ite_eq_right h5] at h
      split_ifs at h <;> omega
    · rw [ite_eq_right h5, ite_eq_right h6] at h
      refine ⟨by simp [h5, h6], ?_⟩
      rcases zmod_two_cases (sympl a b) with h7 | h7 <;> rcases zmod_two_cases (sympl c d) with h8 | h8 <;>
        simp [h7, h8] at h ⊢
  all_goals
    simp only [*, ite_true, ite_false] at h
    first
      | (exfalso; split_ifs at h <;> omega)
      | (exfalso; omega)
      | simp [*, eq_comm (a := (0 : PauliLabel n))]

/-- Pairs with the same digits on all blocks are related by transvections along labels supported on the blocks. -/
theorem exists_map_of_blockDigit_eq (hn : 2 ≤ n) {ℓ : ℕ} {ω η : LabelPair n}
    (h : ∀ b, blockDigit ℓ b ω = blockDigit ℓ b η) :
    ∃ g ∈ blockGroup (fun k : Fin n => blockIdx ℓ k), Prod.map g g ω = η := by
  have hd := fun b => digit_facts ((blockDigit_eq ℓ b ω).symm.trans ((h b).trans (blockDigit_eq ℓ b η)))
  obtain ⟨g, hg, hgx⟩ := exists_blockGroup_map_tuple hn (fun k : Fin n => blockIdx ℓ k)
    (x := ![ω.1, ω.2]) (y := ![η.1, η.2]) (fun b c => by
      obtain ⟨h1, h2, h3, -⟩ := hd b
      change _ ↔ _ at h1 h2 h3
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases zmod_two_cases (c 0) with h0 | h0 <;> rcases zmod_two_cases (c 1) with h1' | h1' <;>
        simp only [h0, h1', zero_smul, one_smul, zero_add, add_zero, add_eq_zero_iff_eq]
      · exact h2
      · exact h1
      · exact h3) (fun b i j => by
      obtain ⟨-, -, -, h4⟩ := hd b
      fin_cases i <;> fin_cases j
      · simp
      · exact h4
      · exact (sympl_comm _ _).trans (h4.trans (sympl_comm _ _))
      · simp)
  exact ⟨g, hg, Prod.ext (hgx 0) (hgx 1)⟩

/-- Invariance of a function on pairs under the transvections of the blocks of the completed layer `ℓ`. -/
def PairInvariant {β : Type*} (ℓ : ℕ) (χ : LabelPair n → β) : Prop :=
  ∀ r, OnBlock ℓ r → ∀ ω, IsPair ω → χ (transPair r ω) = χ ω

private lemma blockGroup_le_pathGroup (hn : 2 ≤ n) {κ : Type*} (β : Fin n → κ) : blockGroup β ≤ pathGroup n := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨v, -, rfl⟩
  exact transvectionPerm_mem_pathGroup hn v

private lemma PairInvariant.map (hn : 2 ≤ n) {β : Type*} {ℓ : ℕ} (hℓ : ℓ < 2) {χ : LabelPair n → β}
    (hχ : PairInvariant ℓ χ) {g : Equiv.Perm (PauliLabel n)}
    (hg : g ∈ blockGroup (fun k : Fin n => blockIdx ℓ k)) : ∀ ω, IsPair ω → χ (Prod.map g g ω) = χ ω := by
  have hle := blockGroup_le_pathGroup hn (fun k : Fin n => blockIdx ℓ k)
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨v, ⟨b, hv⟩, rfl⟩ := h
    refine hχ v ((onBlock_iff (by omega) hℓ).2 ⟨b, fun k hk => ?_⟩)
    by_contra hne
    exact hk (hv k hne)
  | one => intro ω _; rfl
  | mul g h _ hh ihg ihh =>
    intro ω hω
    rw [← ihh ω hω, ← ihg _ (hω.map (hle hh))]
    rfl
  | inv g hg ih =>
    intro ω hω
    rw [← ih _ (hω.map (inv_mem (hle hg)))]
    simp [Prod.map]

/-! ### Reversal -/

lemma sympl_revLabel (p q : PauliLabel n) : sympl (revLabel p) (revLabel q) = sympl p q :=
  Equiv.sum_comp Fin.revPerm fun k => (p k).1 * (q k).2 + (p k).2 * (q k).1

lemma revLabel_injective : Function.Injective (revLabel (n := n)) :=
  Function.LeftInverse.injective revLabel_revLabel

lemma revLabel_add (p q : PauliLabel n) : revLabel (p + q) = revLabel p + revLabel q := rfl

lemma revPair_revPair (ω : LabelPair n) : revPair (revPair ω) = ω :=
  Prod.ext (revLabel_revLabel _) (revLabel_revLabel _)

lemma IsPair.rev {ω : LabelPair n} (h : IsPair ω) : IsPair (revPair ω) :=
  ⟨fun e => h.1 (revLabel_injective e), fun e => h.2.1 (revLabel_injective e),
    fun e => h.2.2.1 (revLabel_injective e), (sympl_revLabel _ _).trans h.2.2.2⟩

lemma rel_revPair (ω η : LabelPair n) : rel (revPair ω) (revPair η) = rel ω η := by
  simp only [rel, relCode, pairCode, revPair, sympl_revLabel, ← revLabel_add, revLabel_injective.eq_iff]

lemma revPair_transPair (r : PauliLabel n) (ω : LabelPair n) :
    revPair (transPair r ω) = transPair (revLabel r) (revPair ω) := by
  simp only [transPair, revPair, transvection, sympl_revLabel]
  rfl

/-- For even `n` the reversal of the chain preserves both layers. -/
lemma onBlock_revLabel (hn : 2 ≤ n) (he : Even n) {ℓ : ℕ} (hℓ : ℓ < 2) {r : PauliLabel n} (h : OnBlock ℓ r) :
    OnBlock ℓ (revLabel r) := by
  obtain ⟨m, hm⟩ := he
  obtain ⟨b, hb⟩ := (onBlock_iff (by omega) hℓ).1 h
  refine (onBlock_iff (by omega) hℓ).2 ⟨m - 1 + ℓ - b, fun k hk => ?_⟩
  have h1 := hb k.rev hk
  have := k.isLt
  simp only [blockIdx, Fin.val_rev] at h1 ⊢
  omega

/-! ### Canonical words -/

/-- A function on pairs that is invariant under the transvections of the blocks, the exchange of the labels and, if
`flip = true`, the reversal of the chain, depends only on the canonical word. -/
theorem eq_of_canonWord_eq (hn : 2 ≤ n) {β : Type*} {flip : Bool} {ℓ : ℕ} (hℓ : ℓ < 2) {χ : LabelPair n → β}
    (hχ : PairInvariant ℓ χ) (hsw : ∀ ω, IsPair ω → χ ω.swap = χ ω)
    (hrev : flip = true → ∀ ω, IsPair ω → χ (revPair ω) = χ ω) {ω η : LabelPair n} (hω : IsPair ω) (hη : IsPair η)
    (h : canonWord flip ℓ ω = canonWord flip ℓ η) : χ ω = χ η := by
  have key : ∀ ω, IsPair ω → ∃ ω₁, IsPair ω₁ ∧ χ ω₁ = χ ω ∧ canonWord flip ℓ ω = wordCode ℓ ω₁ := by
    intro ω hω
    have h1 : ∃ ω₁, IsPair ω₁ ∧ χ ω₁ = χ ω ∧ min (wordCode ℓ ω) (wordCode ℓ ω.swap) = wordCode ℓ ω₁ := by
      rcases min_choice (wordCode ℓ ω) (wordCode ℓ ω.swap) with h | h <;> rw [h]
      · exact ⟨ω, hω, rfl, rfl⟩
      · exact ⟨_, hω.swap, hsw ω hω, rfl⟩
    cases flip with
    | false => simpa [canonWord] using h1
    | true =>
      have h2 : ∃ ω₁, IsPair ω₁ ∧ χ ω₁ = χ ω ∧
          min (wordCode ℓ (revPair ω)) (wordCode ℓ (revPair ω).swap) = wordCode ℓ ω₁ := by
        rcases min_choice (wordCode ℓ (revPair ω)) (wordCode ℓ (revPair ω).swap) with h | h <;> rw [h]
        · exact ⟨_, hω.rev, hrev rfl ω hω, rfl⟩
        · exact ⟨_, hω.rev.swap, (hsw _ hω.rev).trans (hrev rfl ω hω), rfl⟩
      simp only [canonWord, ite_true]
      rcases min_choice (min (wordCode ℓ ω) (wordCode ℓ ω.swap))
        (min (wordCode ℓ (revPair ω)) (wordCode ℓ (revPair ω).swap)) with h | h <;> rw [h]
      · exact h1
      · exact h2
  obtain ⟨ω₁, i1, i2, i3⟩ := key ω hω
  obtain ⟨η₁, j1, j2, j3⟩ := key η hη
  obtain ⟨g, hg, hgx⟩ := exists_map_of_blockDigit_eq hn (ℓ := ℓ) (ω := ω₁) (η := η₁) fun b => by
    by_cases hb : b < numBlocks n ℓ
    · exact blockDigit_eq_of_wordCode_eq (by rw [← i3, ← j3, h]) hb
    · have h0 : ∀ ω : LabelPair n, blockDigit ℓ b ω = 0 := fun ω => by
        have hb' : ∀ k : Fin n, blockIdx ℓ k ≠ b := fun k e => hb (e ▸ blockIdx_lt ℓ k)
        simp [blockDigit, hb']
      rw [h0, h0]
  rw [← i2, ← j2, ← hgx, hχ.map hn hℓ hg ω₁ i1]

private lemma blockDigit_transPair (hn : 1 ≤ n) {ℓ : ℕ} (hℓ : ℓ < 2) {r : PauliLabel n} (hr : OnBlock ℓ r) (b : ℕ)
    (ω : LabelPair n) : blockDigit ℓ b (transPair r ω) = blockDigit ℓ b ω := by
  obtain ⟨b₀, hb₀⟩ := (onBlock_iff hn hℓ).1 hr
  rw [blockDigit_eq, blockDigit_eq]
  by_cases hb : b = b₀
  · subst hb
    have h1 : ∀ p : PauliLabel n, restrictTo (blockSites n ℓ b) (transvection r p)
        = transvection r (restrictTo (blockSites n ℓ b) p) := by
      intro p
      have hs : sympl (restrictTo (blockSites n ℓ b) p) r = sympl p r := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ blockSites n ℓ b
        · rw [restrictTo_of_mem _ hk]
        · have : r k = 0 := by
            by_contra h; exact hk (hb₀ k h)
          simp [this]
      funext k
      by_cases hk : k ∈ blockSites n ℓ b
      · simp only [restrictTo_of_mem _ hk, transvection, Pi.add_apply, hs]
      · have : r k = 0 := by
          by_contra h; exact hk (hb₀ k h)
        simp [restrictTo_of_notMem _ hk, transvection, this]
    have hi : Function.Injective (transvection r) := (transvectionPerm r).injective
    have h0 : ∀ p, transvection r p = 0 ↔ p = 0 := fun p => by
      rw [← hi.eq_iff (a := p), transvection_zero]
    simp only [transPair, h1, h0, hi.eq_iff, sympl_transvection]
  · have h1 : ∀ p : PauliLabel n, restrictTo (blockSites n ℓ b) (transvection r p)
        = restrictTo (blockSites n ℓ b) p := by
      intro p
      refine restrictTo_eq_iff.2 fun k hk => ?_
      have : r k = 0 := by
        by_contra h; exact hb (hk.symm.trans (hb₀ k h))
      simp [transvection, this]
    simp only [transPair, h1]

/-- The canonical word is invariant under the transvections of the blocks. -/
lemma canonWord_transPair (hn : 2 ≤ n) {flip : Bool} (he : flip = true → Even n) {ℓ : ℕ} (hℓ : ℓ < 2)
    {r : PauliLabel n} (hr : OnBlock ℓ r) (ω : LabelPair n) :
    canonWord flip ℓ (transPair r ω) = canonWord flip ℓ ω := by
  have h1 : ∀ r, OnBlock ℓ r → ∀ ω : LabelPair n, wordCode ℓ (transPair r ω) = wordCode ℓ ω := fun r hr ω => by
    simp only [wordCode, blockWord, blockDigit_transPair (by omega) hℓ hr]
  have h2 : ∀ (r : PauliLabel n) (ω : LabelPair n), (transPair r ω).swap = transPair r ω.swap := fun _ _ => rfl
  cases flip with
  | false => simp only [canonWord, h2, h1 r hr, Bool.false_eq_true, ite_false]
  | true => simp only [canonWord, revPair_transPair, h2, h1 r hr, h1 _ (onBlock_revLabel hn (he rfl) hℓ hr)]

lemma canonWord_swap (flip : Bool) (ℓ : ℕ) (ω : LabelPair n) : canonWord flip ℓ ω.swap = canonWord flip ℓ ω := by
  have h : revPair ω.swap = (revPair ω).swap := rfl
  simp only [canonWord, h, Prod.swap_swap, min_comm (wordCode ℓ ω.swap), min_comm (wordCode ℓ (revPair ω).swap)]

lemma canonWord_revPair (ℓ : ℕ) (ω : LabelPair n) : canonWord true ℓ (revPair ω) = canonWord true ℓ ω := by
  simp only [canonWord, revPair_revPair, ite_true]
  exact min_comm _ _

/-! ## Sums over pairs -/

/-- A sum over a finite set of a function that depends only on `φ ω`. -/
lemma sum_comp_card {ι κ : Type*} [Fintype κ] [DecidableEq κ] (s : Finset ι) (φ : ι → κ) (F : κ → ℝ) :
    ∑ ω ∈ s, F (φ ω) = ∑ j, ((s.filter fun ω => φ ω = j).card : ℝ) * F j := by
  rw [← Finset.sum_fiberwise s φ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2], Finset.sum_const, nsmul_eq_mul]

/-- A sum over all pairs does not change under an involution of the pairs. -/
lemma sum_pairs_involution {β : Type*} [AddCommMonoid β] {σ : LabelPair n → LabelPair n} (h : ∀ ω, σ (σ ω) = ω)
    (hp : ∀ ω, IsPair ω → IsPair (σ ω)) (f : LabelPair n → β) : ∑ ω ∈ pairs n, f (σ ω) = ∑ ω ∈ pairs n, f ω :=
  Finset.sum_nbij' σ σ (fun ω hω => mem_pairs.2 (hp ω (mem_pairs.1 hω)))
    (fun ω hω => mem_pairs.2 (hp ω (mem_pairs.1 hω))) (fun ω _ => h ω) (fun ω _ => h ω) fun _ _ => rfl

lemma sum_pairs_transPair (hn : 2 ≤ n) {β : Type*} [AddCommMonoid β] (r : PauliLabel n) (f : LabelPair n → β) :
    ∑ ω ∈ pairs n, f (transPair r ω) = ∑ ω ∈ pairs n, f ω :=
  sum_pairs_involution (transPair_transPair r) (fun _ h => h.trans hn r) f

/-! ## Invariant positive semidefinite matrices -/

/-- A real matrix on the commuting pairs that is invariant under local transvections and under the exchange of the two
labels of each pair. -/
structure PairKernel (M : LabelPair n → LabelPair n → ℝ) : Prop where
  symm : ∀ ω η, IsPair ω → IsPair η → M ω η = M η ω
  swap : ∀ ω η, IsPair ω → IsPair η → M ω.swap η = M ω η
  trans : ∀ r, IsLocal r → ∀ ω η, IsPair ω → IsPair η → M (transPair r ω) (transPair r η) = M ω η

lemma PairKernel.eq_of_rel (hn : 2 ≤ n) {M : LabelPair n → LabelPair n → ℝ} (h : PairKernel M) {ω η ω' η' : LabelPair n}
    (hω : IsPair ω) (hη : IsPair η) (hω' : IsPair ω') (hη' : IsPair η') (hr : rel ω η = rel ω' η') :
    M ω η = M ω' η' :=
  eq_of_rel_eq hn h.swap (fun ω η hω hη => by rw [h.symm _ _ hω hη.swap, h.swap _ _ hη hω, h.symm _ _ hη hω]) h.trans
    hω hη hω' hη' hr

/-- The square root of an invariant positive semidefinite matrix is invariant. -/
lemma PairKernel.exists_sqrt (hn : 2 ≤ n) {M : LabelPair n → LabelPair n → ℝ} (h : PairKernel M)
    (hpos : ∀ f : LabelPair n → ℝ, 0 ≤ ∑ ω ∈ pairs n, ∑ η ∈ pairs n, f ω * f η * M ω η) :
    ∃ N : LabelPair n → LabelPair n → ℝ, PairKernel N ∧
      ∀ ω η, IsPair ω → IsPair η → M ω η = ∑ ζ ∈ pairs n, N ζ ω * N ζ η := by
  classical
  set A : Matrix (pairs n) (pairs n) ℝ := Matrix.of fun ω η => M ω η with hA
  have hAp : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun f => ?_
    · ext ω η
      simp only [Matrix.conjTranspose_apply, hA, Matrix.of_apply, star_trivial]
      exact h.symm _ _ (mem_pairs.1 η.2) (mem_pairs.1 ω.2)
    · have h1 := hpos fun ω => if hω : ω ∈ pairs n then f ⟨ω, hω⟩ else 0
      refine h1.trans_eq ?_
      rw [← Finset.sum_coe_sort (pairs n)]
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.sum_coe_sort (pairs n)]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp only [Finset.coe_mem, dite_true, hA, Matrix.of_apply]
      ring
  open scoped MatrixOrder in
  obtain ⟨B, hBp, hBB⟩ : ∃ B : Matrix (pairs n) (pairs n) ℝ, B.PosSemidef ∧ B * B = A ∧
      ∀ B' : Matrix (pairs n) (pairs n) ℝ, B'.PosSemidef → B' * B' = A → B' = B :=
    ⟨CFC.sqrt A, Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A), CFC.sqrt_mul_sqrt_self A hAp.nonneg,
      fun B' h1 h2 => (CFC.sqrt_unique h2 h1.nonneg).symm⟩
  obtain ⟨hBB, huniq⟩ := hBB
  have hBs : ∀ ω η, B ω η = B η ω := fun ω η => by
    simpa using (congrFun (congrFun hBp.1 η) ω)
  have hsum : ∀ ω η, A ω η = ∑ ζ, B ζ ω * B ζ η := fun ω η => by
    rw [← hBB, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun ζ _ => by rw [hBs ω ζ]
  refine ⟨fun ω η => if hω : ω ∈ pairs n ∧ η ∈ pairs n then B ⟨ω, hω.1⟩ ⟨η, hω.2⟩ else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro ω η hω hη
    simp only [mem_pairs, hω, hη, and_self, dite_true]
    exact hBs _ _
  · intro ω η hω hη
    simp only [mem_pairs, hω, hη, hω.swap, and_self, dite_true]
    set a : pairs n := ⟨ω, mem_pairs.2 hω⟩
    set a' : pairs n := ⟨ω.swap, mem_pairs.2 hω.swap⟩
    have h1 : ∑ ζ, (B ζ a' - B ζ a) ^ 2 = 0 := by
      have e : ∑ ζ, (B ζ a' - B ζ a) ^ 2 = A a' a' - 2 * A a' a + A a a := by
        simp only [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ζ _ => by ring
      rw [e]
      simp only [hA, Matrix.of_apply, a, a', h.swap _ _ hω hω, h.swap _ _ hω hω.swap, h.symm _ _ hω hω.swap]
      ring
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ζ _ => sq_nonneg (B ζ a' - B ζ a)).1 h1 ⟨η, mem_pairs.2 hη⟩
      (Finset.mem_univ _)
    rw [hBs a', hBs a]
    nlinarith only [h2]
  · intro r hr ω η hω hη
    have e1 := hω.trans hn r
    have e2 := hη.trans hn r
    simp only [mem_pairs, hω, hη, e1, e2, and_self, dite_true]
    let σ : Equiv.Perm (pairs n) :=
      { toFun := fun ω => ⟨transPair r ω, mem_pairs.2 ((mem_pairs.1 ω.2).trans hn r)⟩
        invFun := fun ω => ⟨transPair r ω, mem_pairs.2 ((mem_pairs.1 ω.2).trans hn r)⟩
        left_inv := fun ω => Subtype.ext (transPair_transPair r ω)
        right_inv := fun ω => Subtype.ext (transPair_transPair r ω) }
    have h3 := huniq (B.submatrix σ σ) (hBp.submatrix σ) (by
      rw [Matrix.submatrix_mul_equiv, hBB]
      ext ω η
      exact h.trans r hr _ _ (mem_pairs.1 ω.2) (mem_pairs.1 η.2))
    exact congrFun (congrFun h3 ⟨ω, mem_pairs.2 hω⟩) ⟨η, mem_pairs.2 hη⟩
  · intro ω η hω hη
    rw [← Finset.sum_coe_sort (pairs n)]
    refine (hsum ⟨ω, mem_pairs.2 hω⟩ ⟨η, mem_pairs.2 hη⟩).trans (Finset.sum_congr rfl fun ζ _ => ?_)
    simp only [Finset.coe_mem, mem_pairs.2 hω, mem_pairs.2 hη, and_self, dite_true]

namespace PairCertificate

variable {α β r κ₇ : ℝ} (cert : PairCertificate n α β r κ₇)

/-- A sum over the pairs `η` of a function of the relation between `base` and `η`. -/
lemma sum_rel_base (F : Fin 17 → ℝ) : ∑ η ∈ pairs n, F (rel cert.base η) = ∑ i, (cert.s i : ℝ) * F i := by
  rw [sum_comp_card (pairs n) (rel cert.base) F]
  exact Finset.sum_congr rfl fun i _ => by rw [cert.s_spec]

/-- The number of commuting pairs. -/
lemma sum_s : ∑ i, (cert.s i : ℝ) = (pairs n).card := by
  have h := cert.sum_rel_base fun _ => 1
  simpa using h.symm

/-- The sum over all pairs of pairs of an invariant matrix. -/
lemma sum_sum_kernel (hn : 2 ≤ n) {M : LabelPair n → LabelPair n → ℝ} (h : PairKernel M) (g : Fin 17 → ℝ) :
    ∑ ω ∈ pairs n, ∑ η ∈ pairs n, g (rel ω η) * M ω η
      = (∑ i, (cert.s i : ℝ)) * ∑ i, cert.s i * (g i * M cert.base (cert.rep i)) := by
  have h1 : ∀ ω ∈ pairs n, ∑ η ∈ pairs n, g (rel ω η) * M ω η
      = ∑ i, cert.s i * (g i * M cert.base (cert.rep i)) := by
    intro ω hω
    rw [← cert.sum_rel_base fun i => g i * M cert.base (cert.rep i)]
    refine eq_of_invariant hn (f := fun ω => ∑ η ∈ pairs n, g (rel ω η) * M ω η) (fun r hr ω hω => ?_) (mem_pairs.1 hω)
      cert.base_isPair |>.trans (Finset.sum_congr rfl fun η hη => ?_)
    · rw [← sum_pairs_transPair hn r]
      refine Finset.sum_congr rfl fun η hη => ?_
      rw [rel_transPair, h.trans r hr _ _ hω (mem_pairs.1 hη)]
    · rw [h.eq_of_rel hn cert.base_isPair (mem_pairs.1 hη) cert.base_isPair (cert.rep_isPair _) (cert.rel_rep _).symm]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, cert.sum_s]

/-- The matrix with the coefficients `b` is nonnegative against every invariant positive semidefinite matrix. -/
theorem b_form_nonneg (hn : 2 ≤ n) {M : LabelPair n → LabelPair n → ℝ} (h : PairKernel M)
    (hpos : ∀ f : LabelPair n → ℝ, 0 ≤ ∑ ω ∈ pairs n, ∑ η ∈ pairs n, f ω * f η * M ω η) :
    0 ≤ ∑ ω ∈ pairs n, ∑ η ∈ pairs n, cert.b (rel ω η) * M ω η := by
  obtain ⟨N, hN, hMN⟩ := h.exists_sqrt hn hpos
  set ν : Fin 17 → ℝ := fun i => N cert.base (cert.rep i) with hν
  have hNν : ∀ ω η, IsPair ω → IsPair η → N ω η = ν (rel ω η) := fun ω η hω hη =>
    hN.eq_of_rel hn hω hη cert.base_isPair (cert.rep_isPair _) (cert.rel_rep _).symm
  set k : LabelPair n → LabelPair n → ℝ := fun ζ η => ∑ ω ∈ pairs n, ν (rel ζ ω) * cert.b (rel ω η) with hk
  have e1 : ∑ ω ∈ pairs n, ∑ η ∈ pairs n, cert.b (rel ω η) * M ω η
      = ∑ ζ ∈ pairs n, ∑ η ∈ pairs n, ν (rel ζ η) * k ζ η := by
    have : ∀ ω ∈ pairs n, ∀ η ∈ pairs n, cert.b (rel ω η) * M ω η
        = ∑ ζ ∈ pairs n, ν (rel ζ η) * (ν (rel ζ ω) * cert.b (rel ω η)) := by
      intro ω hω η hη
      rw [hMN ω η (mem_pairs.1 hω) (mem_pairs.1 hη), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ζ hζ => ?_
      rw [hNν ζ ω (mem_pairs.1 hζ) (mem_pairs.1 hω), hNν ζ η (mem_pairs.1 hζ) (mem_pairs.1 hη)]
      ring
    rw [Finset.sum_congr rfl fun ω hω => Finset.sum_congr rfl (this ω hω)]
    simp only [hk, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun ω _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ζ _ => Finset.sum_comm
  have hkt : ∀ r, ∀ ζ η, k (transPair r ζ) (transPair r η) = k ζ η := by
    intro r ζ η
    simp only [hk]
    rw [← sum_pairs_transPair hn r]
    exact Finset.sum_congr rfl fun ω _ => by rw [rel_transPair, rel_transPair]
  have hkr : ∀ η ∈ pairs n, k cert.base η = k cert.base (cert.rep (rel cert.base η)) := by
    intro η hη
    refine eq_of_rel_eq hn (fun ω η _ _ => ?_) (fun ω η _ _ => ?_) (fun r _ ω η _ _ => hkt r ω η)
      cert.base_isPair (mem_pairs.1 hη) cert.base_isPair (cert.rep_isPair _) (cert.rel_rep _).symm
    · simp only [hk, rel_swap_left]
    · simp only [hk, rel_swap_right]
  have e2 : ∀ ζ ∈ pairs n, ∑ η ∈ pairs n, ν (rel ζ η) * k ζ η
      = ∑ i, ∑ j, ν i * ν j * (cert.s j * ∑ l, cert.b l * cert.p i j l) := by
    intro ζ hζ
    refine (eq_of_invariant hn (f := fun ζ => ∑ η ∈ pairs n, ν (rel ζ η) * k ζ η) (fun r _ ζ _ => ?_)
      (mem_pairs.1 hζ) cert.base_isPair).trans ?_
    · rw [← sum_pairs_transPair hn r]
      exact Finset.sum_congr rfl fun η _ => by rw [rel_transPair, hkt]
    · rw [Finset.sum_congr rfl fun η hη => by rw [hkr η hη],
        cert.sum_rel_base fun j => ν j * k cert.base (cert.rep j), Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e3 : k cert.base (cert.rep j) = ∑ i, ∑ l, (cert.p i j l : ℝ) * (ν i * cert.b l) := by
        simp only [hk]
        rw [sum_comp_card (pairs n) (fun ω => (rel cert.base ω, rel ω (cert.rep j))) fun x => ν x.1 * cert.b x.2,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [Prod.mk.injEq, cert.p_spec]
      rw [e3]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e1, Finset.sum_congr rfl e2]
  exact Finset.sum_nonneg fun _ _ => cert.pos ν

/-- The inequality `∑ i, Y i μ i ≤ 0` for the values `μ i` of an invariant positive semidefinite matrix with constant
row sums `1 / m` and trace at most `1 / r`, where `m` is the number of pairs. -/
theorem sum_Y_nonpos (hn : 2 ≤ n) {M : LabelPair n → LabelPair n → ℝ} (h : PairKernel M)
    (hpos : ∀ f : LabelPair n → ℝ, 0 ≤ ∑ ω ∈ pairs n, ∑ η ∈ pairs n, f ω * f η * (M ω η - ((pairs n).card : ℝ)⁻¹ ^ 2))
    (htr : (pairs n).card * M cert.base (cert.rep 16) ≤ r⁻¹) :
    ∑ i, cert.Y i * M cert.base (cert.rep i) ≤ 0 := by
  set m : ℝ := ((pairs n).card : ℝ) with hm
  have hr := cert.r_pos
  have hrm : r < m := by have := cert.r_lt; rwa [cert.sum_s] at this
  have hm0 : 0 < m := hr.trans hrm
  have hK : PairKernel fun ω η => M ω η - m⁻¹ ^ 2 :=
    ⟨fun ω η h1 h2 => by rw [h.symm ω η h1 h2], fun ω η h1 h2 => by rw [h.swap ω η h1 h2],
      fun r hr ω η h1 h2 => by rw [h.trans r hr ω η h1 h2]⟩
  have h1 := cert.b_form_nonneg hn hK hpos
  rw [cert.sum_sum_kernel hn hK, cert.sum_s] at h1
  have h2 := nonneg_of_mul_nonneg_right h1 hm0
  have h3 : ∑ i, (cert.s i : ℝ) * (cert.b i * (M cert.base (cert.rep i) - m⁻¹ ^ 2))
      = cert.τ * (-(m - r) * (∑ i, cert.Y i * M cert.base (cert.rep i) - cert.lam * m⁻¹ ^ 2)
        - r * cert.lam * (M cert.base (cert.rep 16) - m⁻¹ ^ 2)) := by
    have e : ∀ i, (cert.s i : ℝ) * (cert.b i * (M cert.base (cert.rep i) - m⁻¹ ^ 2))
        = cert.τ * (-(m - r) * (cert.Y i * M cert.base (cert.rep i) - cert.Y i * m⁻¹ ^ 2)
          - if i = 16 then r * cert.lam * (M cert.base (cert.rep i) - m⁻¹ ^ 2) else 0) := by
      intro i
      have := cert.b_eq i
      rw [cert.sum_s] at this
      rw [← mul_assoc, mul_comm (cert.s i : ℝ), this]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← cert.lam_eq]
    simp
  rw [h3] at h2
  have h4 := nonneg_of_mul_nonneg_right h2 cert.τ_pos
  have h5 : M cert.base (cert.rep 16) - m⁻¹ ^ 2 ≤ (m - r) * (r⁻¹ * m⁻¹ ^ 2) := by
    have : M cert.base (cert.rep 16) ≤ r⁻¹ * m⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hm0]; linarith
    refine (sub_le_sub_right this _).trans_eq ?_
    field_simp
  have h6 : 0 ≤ (m - r) * (-∑ i, cert.Y i * M cert.base (cert.rep i)) := by
    have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hr.le (neg_nonneg.2 cert.lam_nonpos))
    have h8 : r * -cert.lam * ((m - r) * (r⁻¹ * m⁻¹ ^ 2)) = -cert.lam * (m - r) * m⁻¹ ^ 2 := by
      field_simp
    rw [h8] at h7
    linarith
  have := nonneg_of_mul_nonneg_right h6 (sub_pos.2 hrm)
  linarith

end PairCertificate

/-! ## Functions of the classes -/

lemma sum_univ_eq_sum_pairs {β : Type*} [AddCommMonoid β] {f : LabelPair n → β} (h : ∀ ω, ¬IsPair ω → f ω = 0) :
    ∑ ω, f ω = ∑ ω ∈ pairs n, f ω :=
  (Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => h ω fun h' => hω (mem_pairs.2 h')).symm

/-- The function on pairs with the value `φ a` on the class `a`. -/
def LayerData.fn {flip : Bool} {ℓ : ℕ} (L : LayerData n flip ℓ) (φ : Fin L.K → ℝ) (ω : LabelPair n) : ℝ :=
  ∑ a, if canonWord flip ℓ ω = L.wd a then φ a else 0

namespace LayerData

variable {flip : Bool} {ℓ : ℕ} (L : LayerData n flip ℓ)

lemma fn_eq (φ : Fin L.K → ℝ) {ω : LabelPair n} {a : Fin L.K} (h : canonWord flip ℓ ω = L.wd a) :
    L.fn φ ω = φ a := by
  simp only [fn, h, L.wd_injective.eq_iff]
  simp

lemma fn_eq_zero (φ : Fin L.K → ℝ) {ω : LabelPair n} (h : ∀ a, canonWord flip ℓ ω ≠ L.wd a) : L.fn φ ω = 0 := by
  simp [fn, h]

lemma fn_congr (φ : Fin L.K → ℝ) {ω η : LabelPair n} (h : canonWord flip ℓ ω = canonWord flip ℓ η) :
    L.fn φ ω = L.fn φ η := by
  simp only [fn, h]

/-- An invariant function on pairs is a function of the classes. -/
lemma eq_fn (hn : 2 ≤ n) (hℓ : ℓ < 2) (hcov : ∀ ω : LabelPair n, IsPair ω → ∃ a, canonWord flip ℓ ω = L.wd a)
    {χ : LabelPair n → ℝ} (hχ : PairInvariant ℓ χ) (hsw : ∀ ω, IsPair ω → χ ω.swap = χ ω)
    (hrev : flip = true → ∀ ω, IsPair ω → χ (revPair ω) = χ ω) {ω : LabelPair n} (hω : IsPair ω) :
    χ ω = L.fn (fun a => χ (L.orep a)) ω := by
  obtain ⟨a, ha⟩ := hcov ω hω
  rw [L.fn_eq _ ha]
  exact eq_of_canonWord_eq hn hℓ hχ hsw hrev hω (L.orep_isPair a) (ha.trans (L.orep_wd a).symm)

/-- Where the function `x` does not vanish, one label of the pair lies on a block. -/
lemma onBlock_of_fn_ne_zero (hn : 2 ≤ n) (hflip : flip = true → Even n) (hℓ : ℓ < 2) {ω : LabelPair n} (hω : IsPair ω)
    (h : L.fn L.x ω ≠ 0) : OnBlock ℓ ω.1 ∨ OnBlock ℓ ω.2 := by
  obtain ⟨a, ha⟩ : ∃ a, canonWord flip ℓ ω = L.wd a := by
    by_contra h'
    push Not at h'
    exact h (L.fn_eq_zero _ h')
  rw [L.fn_eq _ ha] at h
  have hr : ∀ r, OnBlock ℓ r → ∀ p : PauliLabel n, OnBlock ℓ p → OnBlock ℓ (transvection r p) := by
    intro r hr p hp
    rcases zmod_two_cases (sympl p r) with h0 | h1
    · rwa [transvection, h0, zero_smul, add_zero]
    · obtain ⟨b, hb⟩ := (onBlock_iff (by omega) hℓ).1 hr
      obtain ⟨b', hb'⟩ := (onBlock_iff (by omega) hℓ).1 hp
      have hbb : b = b' := by
        by_contra hne
        have : sympl p r = 0 := sympl_eq_zero_of_disjoint fun k => by
          by_contra hk
          push Not at hk
          exact hne ((hb k hk.2).symm.trans (hb' k hk.1))
        rw [this] at h1
        exact absurd h1 (by decide)
      refine (onBlock_iff (by omega) hℓ).2 ⟨b, fun k hk => ?_⟩
      by_contra hne
      have e1 : p k = 0 := by by_contra h; exact hne ((hb' k h).trans hbb.symm)
      have e2 : r k = 0 := by by_contra h; exact hne (hb k h)
      exact hk (by simp [transvection, e1, e2])
  have hi : ∀ r, OnBlock ℓ r → ∀ p : PauliLabel n, OnBlock ℓ (transvection r p) ↔ OnBlock ℓ p := fun r h p =>
    ⟨fun h' => by simpa only [transvection_transvection] using hr r h _ h', hr r h p⟩
  have key := eq_of_canonWord_eq (flip := flip) hn hℓ (χ := fun ω : LabelPair n => OnBlock ℓ ω.1 ∨ OnBlock ℓ ω.2)
    (fun r h ω _ => propext (or_congr (hi r h _) (hi r h _))) (fun ω _ => propext or_comm)
    (fun hf ω _ => by
      have h1 : ∀ p : PauliLabel n, OnBlock ℓ (revLabel p) ↔ OnBlock ℓ p := fun p =>
        ⟨fun h => by simpa only [PathGap.Qubit.revLabel_revLabel] using onBlock_revLabel hn (hflip hf) hℓ h,
          onBlock_revLabel hn (hflip hf) hℓ⟩
      exact propext (or_congr (h1 _) (h1 _))) hω (L.orep_isPair a) (ha.trans (L.orep_wd a).symm)
  exact key.mpr (L.forb a h)

end LayerData

/-- The mean of a function over the exchange of the labels and, for `flip = true`, over the reversal of the chain. -/
lemma exists_symmetrized (hn : 2 ≤ n) {flip : Bool} (hflip : flip = true → Even n) {ℓ : ℕ} (hℓ : ℓ < 2)
    {ψ : LabelPair n → ℝ} (hψ : PairInvariant ℓ ψ) : ∃ χ : LabelPair n → ℝ, PairInvariant ℓ χ ∧
      (∀ ω, IsPair ω → χ ω.swap = χ ω) ∧ (flip = true → ∀ ω, IsPair ω → χ (revPair ω) = χ ω) ∧
      ∀ h : LabelPair n → ℝ, (∀ ω, h ω.swap = h ω) → (flip = true → ∀ ω, h (revPair ω) = h ω) →
        ∑ ω ∈ pairs n, h ω * χ ω = ∑ ω ∈ pairs n, h ω * ψ ω := by
  have mean : ∀ {σ : LabelPair n → LabelPair n}, (∀ ω, σ (σ ω) = ω) → (∀ ω, IsPair ω → IsPair (σ ω)) →
      ∀ (ψ h : LabelPair n → ℝ), (∀ ω, h (σ ω) = h ω) →
        ∑ ω ∈ pairs n, h ω * ((ψ ω + ψ (σ ω)) / 2) = ∑ ω ∈ pairs n, h ω * ψ ω := by
    intro σ h1 h2 ψ h h3
    have e := sum_pairs_involution h1 h2 fun ω => h ω * ψ ω
    simp only [h3] at e
    have : ∀ ω, h ω * ((ψ ω + ψ (σ ω)) / 2) = h ω * ψ ω / 2 + h ω * ψ (σ ω) / 2 := fun ω => by ring
    rw [Finset.sum_congr rfl fun ω _ => this ω, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, e]
    ring
  set χ : LabelPair n → ℝ := fun ω => (ψ ω + ψ ω.swap) / 2 with hχ
  have hχi : PairInvariant ℓ χ := fun r hr ω hω => by
    have h1 := hψ r hr ω.swap hω.swap
    have h2 : (transPair r ω).swap = transPair r ω.swap := rfl
    simp only [hχ, h2, h1, hψ r hr ω hω]
  have hχs : ∀ ω, χ ω.swap = χ ω := fun ω => by simp only [hχ, Prod.swap_swap]; ring
  have hsum := fun h h1 => mean (σ := Prod.swap) Prod.swap_swap (fun _ hω => hω.swap) ψ h h1
  cases flip with
  | false => exact ⟨χ, hχi, fun ω _ => hχs ω, by simp, fun h h1 _ => hsum h h1⟩
  | true =>
    refine ⟨fun ω => (χ ω + χ (revPair ω)) / 2, fun r hr ω hω => ?_, fun ω _ => ?_, fun _ ω _ => ?_,
      fun h h1 h2 => ?_⟩
    · simp only [revPair_transPair, hχi r hr ω hω, hχi _ (onBlock_revLabel hn (hflip rfl) hℓ hr) _ hω.rev]
    · have h2 : revPair ω.swap = (revPair ω).swap := rfl
      simp only [h2, hχs]
    · simp only [revPair_revPair]
      ring
    · rw [mean revPair_revPair (fun _ hω => hω.rev) χ h (h2 rfl)]
      exact hsum h h1

namespace LayerData

variable {flip : Bool} {ℓ : ℕ} (L : LayerData n flip ℓ)

lemma fn_swap (φ : Fin L.K → ℝ) (ω : LabelPair n) : L.fn φ ω.swap = L.fn φ ω := L.fn_congr φ (canonWord_swap _ _ _)

lemma fn_rev (φ : Fin L.K → ℝ) (h : flip = true) (ω : LabelPair n) : L.fn φ (revPair ω) = L.fn φ ω := by
  subst h; exact L.fn_congr φ (canonWord_revPair _ _)

lemma fn_transPair (hn : 2 ≤ n) (hflip : flip = true → Even n) (hℓ : ℓ < 2) (φ : Fin L.K → ℝ) {r : PauliLabel n}
    (hr : OnBlock ℓ r) (ω : LabelPair n) : L.fn φ (transPair r ω) = L.fn φ ω :=
  L.fn_congr φ (canonWord_transPair hn hflip hℓ hr ω)

/-- The equations between the tables of the two layers say that `g` is the average of `z'` over the layer `ℓ`. -/
lemma sum_fn_mul_eq (hn : 2 ≤ n) (hflip : flip = true → Even n) (hℓ : ℓ < 2) {ℓ' : ℕ} (L' : LayerData n flip ℓ')
    (hcov : ∀ ω : LabelPair n, IsPair ω → ∃ a, canonWord flip ℓ ω = L.wd a) {D : Fin L.K → Fin L'.K → ℝ}
    (hD : ∀ φ ψ, ∑ ω ∈ pairs n, L.fn φ ω * L'.fn ψ ω = ∑ a, ∑ b, D a b * (φ a * ψ b))
    (hsz : ∀ φ, ∑ ω ∈ pairs n, L.fn φ ω = ∑ a, L.size a * φ a) {g : Fin L.K → ℝ} {z' : Fin L'.K → ℝ}
    (h : ∀ a, g a * L.size a = ∑ b, D a b * z' b) {ψ : LabelPair n → ℝ} (hψ : PairInvariant ℓ ψ) :
    ∑ ω ∈ pairs n, L'.fn z' ω * ψ ω = ∑ ω ∈ pairs n, L.fn g ω * ψ ω := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_symmetrized hn hflip hℓ hψ
  rw [← h4 _ (L'.fn_swap z') (L'.fn_rev z'), ← h4 _ (L.fn_swap g) (L.fn_rev g)]
  have e : ∀ ω ∈ pairs n, χ ω = L.fn (fun a => χ (L.orep a)) ω := fun ω hω =>
    L.eq_fn hn hℓ hcov h1 h2 h3 (mem_pairs.1 hω)
  have e1 : ∑ ω ∈ pairs n, L'.fn z' ω * χ ω = ∑ ω ∈ pairs n, L.fn (fun a => χ (L.orep a)) ω * L'.fn z' ω :=
    Finset.sum_congr rfl fun ω hω => by rw [e ω hω, mul_comm]
  have e2 : ∑ ω ∈ pairs n, L.fn g ω * χ ω = ∑ ω ∈ pairs n, L.fn (fun a => χ (L.orep a) * g a) ω :=
    Finset.sum_congr rfl fun ω hω => by
      obtain ⟨a, ha⟩ := hcov ω (mem_pairs.1 hω)
      rw [e ω hω, L.fn_eq _ ha, L.fn_eq _ ha, L.fn_eq _ ha, mul_comm]
  rw [e1, e2, hD, hsz]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e3 : (L.size a : ℝ) * (χ (L.orep a) * g a) = χ (L.orep a) * (g a * L.size a) := by ring
  rw [e3, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The pairing of `x` and `z` through an invariant matrix, in terms of the coefficients of the relations. -/
lemma sum_x_z (hn : 2 ≤ n) (hflip : flip = true → Even n) (hℓ : ℓ < 2)
    (hcov : ∀ ω : LabelPair n, IsPair ω → ∃ a, canonWord flip ℓ ω = L.wd a)
    (hsz : ∀ φ, ∑ ω ∈ pairs n, L.fn φ ω = ∑ a, L.size a * φ a) (μ : Fin 17 → ℝ) :
    ∑ ω ∈ pairs n, ∑ η ∈ pairs n, L.fn L.x ω * L.fn L.z η * μ (rel ω η) = ∑ i, L.coef i * μ i := by
  set h : LabelPair n → ℝ := fun ω => ∑ η ∈ pairs n, L.fn L.z η * μ (rel ω η) with hh
  have h1 : PairInvariant ℓ h := fun r hr ω _ => by
    simp only [hh]
    rw [← sum_pairs_transPair hn r]
    exact Finset.sum_congr rfl fun η _ => by rw [rel_transPair, L.fn_transPair hn hflip hℓ _ hr]
  have h2 : ∀ ω, IsPair ω → h ω.swap = h ω := fun ω _ => by simp only [hh, rel_swap_left]
  have h3 : flip = true → ∀ ω, IsPair ω → h (revPair ω) = h ω := fun hf ω _ => by
    simp only [hh]
    rw [← sum_pairs_involution revPair_revPair fun _ hω => hω.rev]
    exact Finset.sum_congr rfl fun η _ => by rw [rel_revPair, L.fn_rev _ hf]
  have e1 : ∀ ω ∈ pairs n, ∑ η ∈ pairs n, L.fn L.x ω * L.fn L.z η * μ (rel ω η)
      = L.fn (fun a => L.x a * h (L.orep a)) ω := by
    intro ω hω
    obtain ⟨a, ha⟩ := hcov ω (mem_pairs.1 hω)
    rw [L.fn_eq _ ha]
    have := L.eq_fn hn hℓ hcov h1 h2 h3 (mem_pairs.1 hω)
    rw [L.fn_eq _ ha] at this
    rw [L.fn_eq (fun a => L.x a * h (L.orep a)) ha, ← this]
    simp only [hh, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_congr rfl e1, hsz]
  simp only [coef, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hx : L.x a = 0
  · simp [hx]
  have e2 : h (L.orep a) = ∑ i, ∑ b, (L.N a i b : ℝ) * (L.z b * μ i) := by
    have e3 : ∀ η, L.fn L.z η * μ (rel (L.orep a) η)
        = ∑ i, ∑ b, if rel (L.orep a) η = i ∧ canonWord flip ℓ η = L.wd b then L.z b * μ i else 0 := by
      intro η
      rw [Finset.sum_eq_single (rel (L.orep a) η)]
      · simp only [true_and, fn, Finset.sum_mul, ite_mul, zero_mul]
      · intro i _ hi
        exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => hi h.1.symm
      · simp
    simp only [hh, e3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, L.N_spec a hx]
  rw [e2]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

end LayerData

namespace PairCertificate

variable {α β r κ₇ : ℝ} (cert : PairCertificate n α β r κ₇)

lemma sum_fn_mul_fn (φ : Fin cert.L₀.K → ℝ) (ψ : Fin cert.L₁.K → ℝ) :
    ∑ ω ∈ pairs n, cert.L₀.fn φ ω * cert.L₁.fn ψ ω = ∑ a, ∑ b, (cert.C a b : ℝ) * (φ a * ψ b) := by
  simp only [LayerData.fn, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ite_zero_mul_ite_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cert.C_spec]

/-- Every pair belongs to a class of each layer. -/
lemma exists_class {ω : LabelPair n} (hω : IsPair ω) :
    (∃ a, canonWord cert.flip 0 ω = cert.L₀.wd a) ∧ ∃ b, canonWord cert.flip 1 ω = cert.L₁.wd b := by
  have h01 : ∀ {ℓ : ℕ} (L : LayerData n cert.flip ℓ) (ω : LabelPair n), 0 ≤ L.fn (fun _ => 1) ω ∧
      L.fn (fun _ => 1) ω ≤ 1 := by
    intro ℓ L ω
    by_cases h : ∃ a, canonWord cert.flip ℓ ω = L.wd a
    · obtain ⟨a, ha⟩ := h
      rw [L.fn_eq _ ha]; norm_num
    · push Not at h
      rw [L.fn_eq_zero _ h]; norm_num
  have h1 : ∑ ω ∈ pairs n, (1 - cert.L₀.fn (fun _ => 1) ω * cert.L₁.fn (fun _ => 1) ω) = 0 := by
    have h2 : ∑ a, ∑ b, (cert.C a b : ℝ) = ∑ i, (cert.s i : ℝ) := by exact_mod_cast cert.sum_C
    rw [Finset.sum_sub_distrib, cert.sum_fn_mul_fn]
    simp only [mul_one, h2, cert.sum_s, Finset.sum_const, nsmul_eq_mul, sub_self]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => by
    have h3 := h01 cert.L₀ ω
    have h4 := h01 cert.L₁ ω
    nlinarith only [h3.1, h3.2, h4.1, h4.2]).1 h1 ω (mem_pairs.2 hω)
  constructor
  · by_contra h
    push Not at h
    rw [cert.L₀.fn_eq_zero _ h] at h2
    norm_num at h2
  · by_contra h
    push Not at h
    rw [cert.L₁.fn_eq_zero _ h] at h2
    norm_num at h2

lemma sum_fn₀ (φ : Fin cert.L₀.K → ℝ) : ∑ ω ∈ pairs n, cert.L₀.fn φ ω = ∑ a, cert.L₀.size a * φ a := by
  have h : ∀ ω ∈ pairs n, cert.L₀.fn φ ω = cert.L₀.fn φ ω * cert.L₁.fn (fun _ => 1) ω := fun ω hω => by
    obtain ⟨b, hb⟩ := (cert.exists_class (mem_pairs.1 hω)).2
    rw [cert.L₁.fn_eq _ hb, mul_one]
  rw [Finset.sum_congr rfl h, cert.sum_fn_mul_fn]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cert.size₀, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma sum_fn₁ (φ : Fin cert.L₁.K → ℝ) : ∑ ω ∈ pairs n, cert.L₁.fn φ ω = ∑ a, cert.L₁.size a * φ a := by
  have h : ∀ ω ∈ pairs n, cert.L₁.fn φ ω = cert.L₀.fn (fun _ => 1) ω * cert.L₁.fn φ ω := fun ω hω => by
    obtain ⟨b, hb⟩ := (cert.exists_class (mem_pairs.1 hω)).1
    rw [cert.L₀.fn_eq _ hb, one_mul]
  rw [Finset.sum_congr rfl h, cert.sum_fn_mul_fn, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cert.size₁, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- `α z₀ - x₀` is the average of `z₁` over the completed layer `0`. -/
lemma sum_avg₀ (hn : 2 ≤ n) {ψ : LabelPair n → ℝ} (hψ : PairInvariant 0 ψ) :
    ∑ ω ∈ pairs n, cert.L₁.fn cert.L₁.z ω * ψ ω
      = ∑ ω ∈ pairs n, cert.L₀.fn (fun a => α * cert.L₀.z a - cert.L₀.x a) ω * ψ ω :=
  cert.L₀.sum_fn_mul_eq hn cert.even_of_flip (by norm_num) cert.L₁ (fun _ h => (cert.exists_class h).1)
    cert.sum_fn_mul_fn cert.sum_fn₀ cert.avg₀ hψ

/-- `β z₁ - x₁` is the average of `z₀` over the completed layer `1`. -/
lemma sum_avg₁ (hn : 2 ≤ n) {ψ : LabelPair n → ℝ} (hψ : PairInvariant 1 ψ) :
    ∑ ω ∈ pairs n, cert.L₀.fn cert.L₀.z ω * ψ ω
      = ∑ ω ∈ pairs n, cert.L₁.fn (fun a => β * cert.L₁.z a - cert.L₁.x a) ω * ψ ω :=
  cert.L₁.sum_fn_mul_eq hn cert.even_of_flip (by norm_num) cert.L₀ (fun _ h => (cert.exists_class h).2)
    (D := fun b a => cert.C a b) (fun φ ψ => by
      rw [Finset.sum_congr rfl fun ω _ => mul_comm _ _, cert.sum_fn_mul_fn, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring) cert.sum_fn₁ cert.avg₁ hψ

end PairCertificate

/-! ## The vectors of the pairs -/

private lemma low_bits {a b c d X m : ℕ} (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2)
    (h : a + 2 * (b + 2 * (c + 2 * (d + 2 * X))) = 16 * m) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ X = m := by omega

private lemma low_bits' {a b c d X m : ℕ} (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2)
    (h : a + 2 * (b + 2 * (c + 2 * (d + 2 * X))) = 16 * m + 8) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ X = m := by omega

private lemma bits_one {a b c d e f g h X : ℕ} (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2) (he : e < 2)
    (hf : f < 2) (hg : g < 2) (hh : h < 2)
    (H : a + 2 * (b + 2 * (c + 2 * (d + 2 * (e + 2 * (f + 2 * (g + 2 * (h + 2 * X))))))) = 1) :
    a = 1 ∧ e = 0 ∧ h = 0 := by omega

private lemma ite_eq_one {c : Prop} [Decidable c] (h : (if c then 1 else 0) = 1) : c := by
  by_contra hc; simp [hc] at h

private lemma ite_eq_zero' {c : Prop} [Decidable c] (h : (if c then 1 else 0) = 0) : ¬c := by
  intro hc; simp [hc] at h

/-- If the code of two pairs is a multiple of `16`, then all four labels commute. -/
private lemma sympl_eq_zero_of_pairCode {P Q R S : PauliLabel n} {m : ℕ} (h : pairCode P Q R S = 16 * m) :
    sympl P R = 0 ∧ sympl P S = 0 ∧ sympl Q R = 0 ∧ sympl Q S = 0 := by
  rw [pairCode_digits] at h
  obtain ⟨h1, h2, h3, h4, -⟩ := low_bits (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) h
  exact ⟨(ZMod.val_eq_zero _).1 h1, (ZMod.val_eq_zero _).1 h2, (ZMod.val_eq_zero _).1 h3, (ZMod.val_eq_zero _).1 h4⟩

private lemma pairCode_sixteen {P Q R S : PauliLabel n} (h : pairCode P Q R S = 16) :
    P = R ∧ Q ≠ S ∧ P + Q ≠ S := by
  rw [pairCode_digits] at h
  obtain ⟨-, -, -, -, h⟩ := low_bits (m := 1) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) h
  obtain ⟨h1, h2, h3⟩ := bits_one (ite_lt_two _) (ite_lt_two _) (ite_lt_two _) (ite_lt_two _) (ite_lt_two _)
    (ite_lt_two _) (ite_lt_two _) (ite_lt_two _) h
  exact ⟨ite_eq_one h1, ite_eq_zero' h2, ite_eq_zero' h3⟩

private lemma pairCode_twentyfour {P Q R S : PauliLabel n} (h : pairCode P Q R S = 24) : P = R ∧ sympl Q S = 1 := by
  rw [pairCode_digits] at h
  obtain ⟨-, -, -, h1, h⟩ := low_bits' (m := 1) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) h
  exact ⟨ite_eq_one (digit_step (b' := 0) (ite_lt_two _) one_lt_two h).1, ZMod.val_injective 2 h1⟩

/-- The code of `(P, Q)` and `(P, S)` for anticommuting `Q`, `S`. -/
private lemma pairCode_of_anticomm {P Q S : PauliLabel n} (h1 : IsPair (P, Q)) (h2 : IsPair (P, S))
    (h : sympl Q S = 1) : pairCode P Q P S = 24 := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  dsimp only at a1 a2 a3 a4 b1 b2 b3 b4
  have c1 : Q ≠ S := fun e => by rw [e, sympl_self] at h; exact absurd h (by decide)
  have c2 : Q ≠ P + S := fun e => by
    rw [e, sympl_add_left, sympl_self, b4] at h; exact absurd h (by decide)
  have c3 : P + Q ≠ S := fun e => by
    rw [← e, sympl_add_right, sympl_self, sympl_comm, a4] at h; exact absurd h (by decide)
  have e1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  have a4' : sympl Q P = 0 := by rw [sympl_comm]; exact a4
  simp [pairCode, h, a4', b4, b3, c1, c2, c3, a3.symm, a2, b2, e1]

/-- The relation of a pair to itself. -/
lemma rel_self {ω : LabelPair n} (h : IsPair ω) : rel ω ω = 16 := by
  obtain ⟨P, Q⟩ := ω
  obtain ⟨a1, a2, a3, a4⟩ := h
  dsimp only at a1 a2 a3 a4
  have a4' : sympl Q P = 0 := by rw [sympl_comm]; exact a4
  have c : relCode (P, Q) (P, Q) = 4256 := by
    simp [relCode, pairCode, a4, a4', a1, a2, a3, a3.symm, add_comm Q P]
  rw [rel, c]
  rfl

namespace PauliSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (S : PauliSystem n V)

/-- The vector `F P (F Q u)` for a commuting pair, and `0` for other pairs of labels. -/
def pairVec (u : V) (ω : LabelPair n) : V := if IsPair ω then S.F ω.1 (S.F ω.2 u) else 0

/-- The map `f ↦ ∑ ω, f ω • F P (F Q u)` on real functions of the commuting pairs `ω = (P, Q)`. -/
def pairT (u : V) (f : LabelPair n → ℝ) : V := ∑ ω, (f ω : ℂ) • S.pairVec u ω

lemma pairVec_of_isPair (u : V) {ω : LabelPair n} (h : IsPair ω) : S.pairVec u ω = S.F ω.1 (S.F ω.2 u) := by
  rw [pairVec, ite_eq_left h]

lemma pairVec_of_not (u : V) {ω : LabelPair n} (h : ¬IsPair ω) : S.pairVec u ω = 0 := by
  rw [pairVec, ite_eq_right h]

lemma pairDefect_apply (x : V) : S.pairDefect x = ∑ ω ∈ pairs n, S.pairVec x ω := by
  classical
  rw [← sum_univ_eq_sum_pairs fun ω h => S.pairVec_of_not x h, Fintype.sum_prod_type, pairDefect, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : IsPair (p, q)
  · rw [S.pairVec_of_isPair x h, ite_eq_left ⟨h.2.2.1, h.2.2.2⟩]
    rfl
  · rw [S.pairVec_of_not x h]
    split_ifs with h1
    · have h2 : p = 0 ∨ q = 0 := by
        by_contra h2
        push Not at h2
        exact h ⟨h2.1, h2.2, h1.1, h1.2⟩
      rcases h2 with rfl | rfl <;> simp [S.F_zero]
    · rfl

lemma pairVec_swap (u : V) (ω : LabelPair n) : S.pairVec u ω.swap = S.pairVec u ω := by
  by_cases h : IsPair ω
  · rw [S.pairVec_of_isPair u h, S.pairVec_of_isPair u h.swap]
    exact (S.comm _ _ h.2.2.2 u).symm
  · rw [S.pairVec_of_not u h, S.pairVec_of_not u fun h' => h (by simpa using h'.swap)]

lemma C_pairVec (hn : 2 ≤ n) (r : PauliLabel n) (u : V) (ω : LabelPair n) :
    S.C r (S.pairVec u ω) = S.pairVec (S.C r u) (transPair r ω) := by
  by_cases h : IsPair ω
  · rw [S.pairVec_of_isPair u h, S.pairVec_of_isPair _ (h.trans hn r), S.cov, S.cov]
    rfl
  · rw [S.pairVec_of_not u h, map_zero, S.pairVec_of_not]
    intro h'
    have := h'.trans hn r
    rw [transPair_transPair] at this
    exact h this

lemma inner_pairVec_self (x : V) (ω : LabelPair n) : inner ℂ x (S.pairVec x ω) = ((‖S.pairVec x ω‖ ^ 2 : ℝ) : ℂ) := by
  by_cases h : IsPair ω
  · have h1 : inner ℂ x (S.pairVec x ω) = inner ℂ (S.pairVec x ω) (S.pairVec x ω) := by
      rw [S.pairVec_of_isPair x h, S.F_symm, S.F_idem, S.F_symm, S.comm _ _ h.2.2.2, S.F_idem]
    rw [h1, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  · rw [S.pairVec_of_not x h]
    simp

lemma pairDefect_symm : S.pairDefect.IsSymmetric := by
  intro x y
  rw [S.pairDefect_apply, S.pairDefect_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have h := mem_pairs.1 hω
  rw [S.pairVec_of_isPair x h, S.pairVec_of_isPair y h, S.F_symm, S.F_symm, S.comm _ _ h.2.2.2]

lemma re_inner_pairDefect (x : V) : (inner ℂ x (S.pairDefect x)).re = ∑ ω ∈ pairs n, ‖S.pairVec x ω‖ ^ 2 := by
  rw [S.pairDefect_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [S.inner_pairVec_self, Complex.ofReal_re]

lemma pairDefect_mem {W : Submodule ℂ V} (hW : ∀ p, ∀ x ∈ W, S.F p x ∈ W) {x : V} (hx : x ∈ W) :
    S.pairDefect x ∈ W := by
  rw [S.pairDefect_apply]
  refine Submodule.sum_mem _ fun ω hω => ?_
  rw [S.pairVec_of_isPair x (mem_pairs.1 hω)]
  exact hW _ _ (hW _ _ hx)

lemma C_pairDefect (hn : 2 ≤ n) (r : PauliLabel n) (x : V) : S.C r (S.pairDefect x) = S.pairDefect (S.C r x) := by
  rw [S.pairDefect_apply, S.pairDefect_apply, map_sum, ← sum_pairs_transPair hn r (S.pairVec (S.C r x))]
  exact Finset.sum_congr rfl fun ω _ => S.C_pairVec hn r x ω

lemma pairDefect_mem_cliffAll (hn : 2 ≤ n) {x : V} (hx : x ∈ S.cliffAll) : S.pairDefect x ∈ S.cliffAll :=
  S.mem_cliffAll_iff.2 fun r hr => by rw [S.C_pairDefect hn, S.mem_cliffAll_iff.1 hx r hr]

lemma pairT_congr (u : V) {f g : LabelPair n → ℝ} (h : ∀ ω, IsPair ω → f ω = g ω) : S.pairT u f = S.pairT u g := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : IsPair ω
  · rw [h ω hω]
  · rw [S.pairVec_of_not u hω, smul_zero, smul_zero]

lemma pairT_one (u : V) : S.pairT u (fun _ => 1) = S.pairDefect u := by
  rw [S.pairDefect_apply, ← sum_univ_eq_sum_pairs fun ω h => S.pairVec_of_not u h]
  simp only [pairT, Complex.ofReal_one, one_smul]

lemma pairT_smul_sub (u : V) (a : ℝ) (f g : LabelPair n → ℝ) :
    S.pairT u (fun ω => a * f ω - g ω) = (a : ℂ) • S.pairT u f - S.pairT u g := by
  simp only [pairT, Complex.ofReal_sub, Complex.ofReal_mul, sub_smul, mul_smul, Finset.sum_sub_distrib,
    Finset.smul_sum]

/-- The real part of the Gram matrix of the vectors `F P (F Q u)`. -/
def pairGram (u : V) (ω η : LabelPair n) : ℝ := (inner ℂ (S.pairVec u ω) (S.pairVec u η)).re

lemma pairGram_kernel (hn : 2 ≤ n) {u : V} (hu : u ∈ S.cliffAll) : PairKernel (S.pairGram u) where
  symm ω η _ _ := re_inner_comm _ _
  swap ω η _ _ := by rw [pairGram, S.pairVec_swap, pairGram]
  trans r hr ω η _ _ := by
    have h := S.mem_cliffAll_iff.1 hu r hr
    have h1 : ∀ ω, S.pairVec u (transPair r ω) = S.C r (S.pairVec u ω) := fun ω => by rw [S.C_pairVec hn, h]
    rw [pairGram, h1, h1, S.inner_C, pairGram]

lemma re_inner_pairT (u : V) (f g : LabelPair n → ℝ) : (inner ℂ (S.pairT u f) (S.pairT u g)).re
    = ∑ ω ∈ pairs n, ∑ η ∈ pairs n, f ω * g η * S.pairGram u ω η := by
  have h : ∀ ω, (∑ η ∈ pairs n, f ω * g η * S.pairGram u ω η) = ∑ η, f ω * g η * S.pairGram u ω η := fun ω =>
    (sum_univ_eq_sum_pairs fun η hη => by rw [pairGram, S.pairVec_of_not u hη, inner_zero_right]; simp).symm
  simp only [h]
  rw [← sum_univ_eq_sum_pairs fun ω hω =>
    Finset.sum_eq_zero fun η _ => by rw [pairGram, S.pairVec_of_not u hω, inner_zero_left]; simp]
  rw [pairT, pairT, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    pairGram]

/-- `⟨y, T f⟩ = 0` if every pair with `f ω ≠ 0` contains a label whose rotations fix `y`. -/
lemma inner_pairT_eq_zero {A : Set (PauliLabel n)} {y : V} (hy : y ∈ S.haarFixOn A) (u : V) {f : LabelPair n → ℝ}
    (h : ∀ ω, IsPair ω → f ω ≠ 0 → ω.1 ∈ A ∨ ω.2 ∈ A) : inner ℂ y (S.pairT u f) = 0 := by
  rw [pairT, inner_sum]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [inner_smul_right]
  by_cases hω : IsPair ω
  · by_cases hf : f ω = 0
    · simp [hf]
    rw [S.pairVec_of_isPair u hω]
    rcases h ω hω hf with h1 | h1
    · rw [← S.F_symm, hy _ h1, inner_zero_left, mul_zero]
    · rw [S.comm _ _ hω.2.2.2, ← S.F_symm, hy _ h1, inner_zero_left, mul_zero]
  · rw [S.pairVec_of_not u hω, inner_zero_right, mul_zero]

/-- The Gram matrix is nonnegative at two pairs whose four labels commute. -/
lemma pairGram_nonneg_of_comm (u : V) {ω η : LabelPair n} (hω : IsPair ω) (hη : IsPair η)
    (h : sympl ω.1 η.1 = 0 ∧ sympl ω.1 η.2 = 0 ∧ sympl ω.2 η.1 = 0 ∧ sympl ω.2 η.2 = 0) : 0 ≤ S.pairGram u ω η := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : inner ℂ (S.pairVec u ω) (S.pairVec u η)
      = inner ℂ (S.F ω.1 (S.F ω.2 (S.F η.1 (S.F η.2 u)))) (S.F ω.1 (S.F ω.2 (S.F η.1 (S.F η.2 u)))) := by
    set x := S.F η.1 (S.F η.2 u) with hx
    have hx1 : S.F η.1 x = x := by rw [hx, S.F_idem]
    have hx2 : S.F η.2 x = x := by rw [hx, S.comm _ _ hη.2.2.2, S.F_idem]
    rw [S.pairVec_of_isPair u hω, S.pairVec_of_isPair u hη, ← hx]
    set w := S.F ω.1 (S.F ω.2 x) with hw
    have hw1 : S.F ω.1 w = w := by rw [hw, S.F_idem]
    have hw2 : S.F ω.2 w = w := by rw [hw, S.comm _ _ hω.2.2.2, S.F_idem]
    have hw3 : S.F η.1 w = w := by rw [hw, ← S.comm _ _ h1, ← S.comm _ _ h3, hx1]
    have hw4 : S.F η.2 w = w := by rw [hw, ← S.comm _ _ h2, ← S.comm _ _ h4, hx2]
    have a1 : inner ℂ (S.F ω.1 (S.F ω.2 u)) x = inner ℂ u w := by
      rw [S.F_symm, S.F_symm, ← S.comm _ _ hω.2.2.2]
    have a2 : inner ℂ w w = inner ℂ u w := by
      conv_lhs => rw [hw]
      rw [S.F_symm, S.F_symm, hw1, hw2, hx, S.F_symm, S.F_symm, hw3, hw4]
    rw [a1, a2]
  rw [pairGram, e]
  exact inner_self_nonneg (𝕜 := ℂ)

end PauliSystem

namespace PauliSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (S : PauliSystem n V)

/-- `P (T f) = T g` for the projection `P` onto the vectors fixed by the quarter rotations about the labels in `A`, if
`g` is invariant and has the same pairing as `f` with every invariant function on pairs. -/
lemma fixProj_pairT (hn : 2 ≤ n) (A : Set (PauliLabel n)) {u : V} (hu : u ∈ S.cliffFixOn A) {f g : LabelPair n → ℝ}
    (hg : ∀ r ∈ A, ∀ ω, IsPair ω → g (transPair r ω) = g ω)
    (hfg : ∀ ψ : LabelPair n → ℝ, (∀ r ∈ A, ∀ ω, IsPair ω → ψ (transPair r ω) = ψ ω) →
      ∑ ω ∈ pairs n, f ω * ψ ω = ∑ ω ∈ pairs n, g ω * ψ ω) :
    fixProj (S.cliffFixOn A) (S.pairT u f) = S.pairT u g := by
  have hiff : ∀ r (ω : LabelPair n), IsPair (transPair r ω) ↔ IsPair ω := fun r ω =>
    ⟨fun h => by simpa only [transPair_transPair] using h.trans hn r, fun h => h.trans hn r⟩
  have e : ∀ f : LabelPair n → ℝ, S.pairT u f = S.pairT u fun ω => if IsPair ω then f ω else 0 := fun f =>
    S.pairT_congr u fun ω h => by simp [h]
  rw [e f, e g]
  refine S.fixProj_sum_smul A (fun r => ⟨transPair r, transPair r, transPair_transPair r, transPair_transPair r⟩)
    (e := S.pairVec u) (fun r hr ω => ?_) (fun r hr ω => ?_) fun ψ hψ => ?_
  · rw [S.C_pairVec hn, hu r hr]
    rfl
  · simp only [Equiv.coe_fn_mk, hiff]
    split_ifs with h
    · exact hg r hr ω h
    · rfl
  · have h := hfg ψ fun r hr ω _ => hψ r hr ω
    rw [sum_univ_eq_sum_pairs fun ω h => by simp [h], sum_univ_eq_sum_pairs fun ω h => by simp [h]]
    refine Eq.trans (Finset.sum_congr rfl fun ω hω => ?_) (h.trans (Finset.sum_congr rfl fun ω hω => ?_)) <;>
      simp [mem_pairs.1 hω]

/-- The projection of `T f` onto `cliffAll` is the mean of `f` times `R u`, where `R` is the pair defect. -/
lemma fixProj_cliffAll_pairT (hn : 2 ≤ n) {u : V} (hu : u ∈ S.cliffAll) (f : LabelPair n → ℝ) :
    fixProj S.cliffAll (S.pairT u f) = (((∑ ω ∈ pairs n, f ω) / (pairs n).card : ℝ) : ℂ) • S.pairDefect u := by
  have hA : S.cliffAll = S.cliffFixOn {r | IsLocal r} := by
    ext x; exact S.mem_cliffAll_iff
  rw [hA] at hu ⊢
  rw [S.fixProj_pairT hn _ hu (g := fun _ => (∑ ω ∈ pairs n, f ω) / (pairs n).card) (fun _ _ _ _ => rfl) fun ψ hψ => ?_,
    ← S.pairT_one, pairT, pairT, Finset.smul_sum]
  · exact Finset.sum_congr rfl fun ω _ => by rw [Complex.ofReal_one, one_smul]
  · rcases (pairs n).eq_empty_or_nonempty with h | ⟨ω₀, h₀⟩
    · simp [h]
    have h1 : ∀ ω ∈ pairs n, ψ ω = ψ ω₀ := fun ω hω => eq_of_invariant hn hψ (mem_pairs.1 hω) (mem_pairs.1 h₀)
    have h2 : ((pairs n).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨ω₀, h₀⟩).ne'
    have h3 : ∀ g : LabelPair n → ℝ, ∑ ω ∈ pairs n, g ω * ψ ω = (∑ ω ∈ pairs n, g ω) * ψ ω₀ := fun g => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ω hω => by rw [h1 ω hω]
    rw [h3, h3, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ h2]

/-- The projection onto `cliffAll` maps a subspace that is invariant under the isometries `C r` to itself. -/
lemma fixProj_cliffAll_mem {W : Submodule ℂ V} (hW : ∀ r, ∀ x ∈ W, S.C r x ∈ W) {x : V} (hx : x ∈ W) :
    fixProj S.cliffAll x ∈ W := by
  have hiff : ∀ r x, S.C r x ∈ W ↔ x ∈ W := by
    intro r x
    refine ⟨fun h => ?_, hW r x⟩
    have hinj : Function.Injective (S.C r) := by
      intro a b hab
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), ← S.inner_C r, map_sub, hab, sub_self, inner_zero_left]
    have hmap : W.map (S.C r) = W := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (hW r)) ?_
      exact (Submodule.equivMapOfInjective (S.C r) hinj W).finrank_eq.symm
    rw [← hmap] at h
    obtain ⟨y, hy, hyx⟩ := h
    exact hinj hyx ▸ hy
  have h1 : ∀ y ∈ S.cliffAll, fixProj W y ∈ S.cliffAll := fun y hy => S.mem_cliffAll_iff.2 fun r hr => by
    rw [← fixProj_map_isometry (S.inner_C r) (hiff r), S.mem_cliffAll_iff.1 hy r hr]
  have h2 := fixProj_map_comm (fixProj_isSymmetricProjection W).isSymmetric h1 x
  rw [fixProj_eq_self_iff.2 hx] at h2
  exact fixProj_eq_self_iff.1 h2.symm

/-- A form of the Clifford bound for two vectors of the two layers whose sum is orthogonal to `cliffAll`. -/
lemma CliffordBound.form_le {S : PauliSystem n V} {c α β : ℝ} (hC : S.CliffordBound c) (hc : 0 ≤ c) (hα : 0 < α)
    (hαβ : α * β = c ^ 2) {w₀ w₁ : V} (h0 : w₀ ∈ S.cliffFix 0) (h1 : w₁ ∈ S.cliffFix 1)
    (h : fixProj S.cliffAll (w₀ + w₁) = 0) : 2 * (inner ℂ w₀ w₁).re ≤ α * ‖w₀‖ ^ 2 + β * ‖w₁‖ ^ 2 := by
  set p := fixProj S.cliffAll w₀ with hp
  have hpm : p ∈ S.cliffAll := fixProj_mem _ _
  have hp1 : fixProj S.cliffAll w₁ = -p := by
    rw [map_add] at h; exact (neg_eq_of_add_eq_zero_right h).symm
  have e1 : (inner ℂ p w₁).re = -‖p‖ ^ 2 := by
    rw [← inner_fixProj_right hpm, hp1, inner_neg_right, Complex.neg_re]
    exact congrArg Neg.neg (inner_self_eq_norm_sq (𝕜 := ℂ) p)
  have e2 := hC.inner_le (Submodule.sub_mem _ h0 (S.cliffAll_le_cliffFix (by norm_num) hpm)) h1
    (by rw [map_sub, ← hp, fixProj_eq_self_iff.2 hpm, sub_self])
  have e3 : ‖w₀ - p‖ ≤ ‖w₀‖ := symProj_norm_sub_le (fixProj_isSymmetricProjection _) w₀
  have e4 : (inner ℂ w₀ w₁).re ≤ c * ‖w₀‖ * ‖w₁‖ := by
    have : inner ℂ w₀ w₁ = inner ℂ (w₀ - p) w₁ + inner ℂ p w₁ := by rw [← inner_add_left, sub_add_cancel]
    rw [this, Complex.add_re, e1]
    have h5 := (Complex.re_le_norm _).trans e2
    have h6 : c * ‖w₀ - p‖ * ‖w₁‖ ≤ c * ‖w₀‖ * ‖w₁‖ := by gcongr
    nlinarith only [h5, h6, sq_nonneg ‖p‖]
  refine (mul_le_mul_of_nonneg_left e4 (by norm_num)).trans ?_
  refine le_of_mul_le_mul_left ?_ hα
  have : α * (α * ‖w₀‖ ^ 2 + β * ‖w₁‖ ^ 2) - α * (2 * (c * ‖w₀‖ * ‖w₁‖)) = (α * ‖w₀‖ - c * ‖w₁‖) ^ 2 := by
    linear_combination ‖w₁‖ ^ 2 * hαβ
  nlinarith only [this, sq_nonneg (α * ‖w₀‖ - c * ‖w₁‖)]

omit [FiniteDimensional ℂ V] in
/-- The inequalities for the relations 7, 8, 9 and 11. -/
lemma sum_y_le (hn : 2 ≤ n) {α β r κ₇ : ℝ} (cert : PairCertificate n α β r κ₇) {u : V} (hu : u ∈ S.cliffAll)
    (hT : κ₇ ≠ 0 → ∀ p q s, IndepCommuting p q s → S.F p (S.F q (S.F s u)) = 0) :
    ∑ i, cert.y i * S.pairGram u cert.base (cert.rep i) ≤ ∑ i, cert.Y i * S.pairGram u cert.base (cert.rep i) := by
  have hK := S.pairGram_kernel hn hu
  -- representatives with a given code
  have hrep : ∀ i, ∃ ω η : LabelPair n, IsPair ω ∧ IsPair η ∧ pairCode ω.1 ω.2 η.1 η.2 = codeOf i ∧
      S.pairGram u ω η = S.pairGram u cert.base (cert.rep i) := by
    intro i
    have h1 := codeOf_rel cert.base_isPair (cert.rep_isPair i)
    rw [cert.rel_rep] at h1
    obtain ⟨ω, η, h2, h3, h4⟩ := relCode_choice cert.base (cert.rep i)
    refine ⟨ω, η, ?_, ?_, h4.symm.trans h1.symm, ?_⟩
    · rcases h2 with rfl | rfl
      exacts [cert.base_isPair, cert.base_isPair.swap]
    · rcases h3 with rfl | rfl
      exacts [cert.rep_isPair i, (cert.rep_isPair i).swap]
    · rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> simp only [pairGram, S.pairVec_swap]
  have hcomm : ∀ i, ∀ m, codeOf i = 16 * m → 0 ≤ S.pairGram u cert.base (cert.rep i) := by
    intro i m hm
    obtain ⟨ω, η, h1, h2, h3, h4⟩ := hrep i
    rw [← h4]
    exact S.pairGram_nonneg_of_comm u h1 h2 (sympl_eq_zero_of_pairCode (h3.trans hm))
  have h9 := hcomm 9 4 rfl
  have h11 := hcomm 11 64 rfl
  have h7 : κ₇ * S.pairGram u cert.base (cert.rep 7) = 0 := by
    rcases eq_or_ne κ₇ 0 with h | h
    · exact mul_eq_zero_of_left h _
    obtain ⟨⟨P, Q⟩, ⟨R, T⟩, h1, h2, h3, h4⟩ := hrep 7
    have h5 := sympl_eq_zero_of_pairCode (m := 1) h3
    obtain ⟨h6, h7, h8⟩ := pairCode_sixteen h3
    dsimp only at h5 h6 h7 h8
    subst h6
    have h9 := hT h P Q T ⟨h1.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h7, h8, h1.2.2.2, h2.2.2.2, h5.2.2.2⟩
    rw [← h4, pairGram, S.pairVec_of_isPair u h1, S.pairVec_of_isPair u h2, S.F_symm, S.F_idem, S.F_symm,
      S.comm Q P h5.2.2.1, h9, inner_zero_right, Complex.zero_re, mul_zero]
  have h8 : S.pairGram u cert.base (cert.rep 16) / 8 ≤ S.pairGram u cert.base (cert.rep 8) := by
    obtain ⟨⟨P, Q⟩, ⟨R, T⟩, h1, h2, h3, h4⟩ := hrep 8
    obtain ⟨h5, h6⟩ := pairCode_twentyfour h3
    dsimp only at h5 h6
    subst h5
    have hPQ := h1.2.2.2
    have hPT := h2.2.2.2
    dsimp only at hPQ hPT
    have h7 : IsPair (P, Q + T) := by
      refine ⟨h1.1, fun h => ?_, fun h => ?_, ?_⟩
      · rw [add_eq_zero_iff_eq] at h
        rw [h, sympl_self] at h6; exact absurd h6 (by decide)
      · dsimp only at h
        rw [h, sympl_add_left, sympl_self, sympl_comm T Q, h6] at hPQ
        exact absurd hPQ (by decide)
      · dsimp only
        rw [sympl_add_right, hPQ, hPT, add_zero]
    have key : ∀ {Q' T' : PauliLabel n}, IsPair (P, Q') → IsPair (P, T') → sympl Q' T' = 1 →
        S.pairGram u (P, Q') (P, T') = S.pairGram u cert.base (cert.rep 8) := by
      intro Q' T' g1 g2 g3
      obtain ⟨g, hg, a1, a2, a3, a4⟩ := exists_map_of_pairCode_eq hn g1 g2 h1 h2
        ((pairCode_of_anticomm g1 g2 g3).trans h3.symm)
      rw [← h4, ← eq_map_of_invariant hK.trans hg _ _ g1 g2]
      congr 1
      · exact Prod.ext a1 a2
      · exact Prod.ext a3 a4
    have hself : ∀ {Q'}, IsPair (P, Q') → ‖S.F Q' (S.F P u)‖ ^ 2 = S.pairGram u cert.base (cert.rep 16) := by
      intro Q' g1
      rw [← hK.eq_of_rel hn g1 g1 cert.base_isPair (cert.rep_isPair 16) (by rw [rel_self g1, cert.rel_rep]), pairGram,
        S.pairVec_of_isPair u g1, S.comm _ _ g1.2.2.2]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    have hcross : ∀ {Q' T'}, IsPair (P, Q') → IsPair (P, T') → sympl Q' T' = 1 →
        (inner ℂ (S.F Q' (S.F P u)) (S.F T' (S.F P u))).re = S.pairGram u cert.base (cert.rep 8) := by
      intro Q' T' g1 g2 g3
      rw [← key g1 g2 g3, pairGram, S.pairVec_of_isPair u g1, S.pairVec_of_isPair u g2, S.comm _ _ g1.2.2.2,
        S.comm _ _ g2.2.2.2]
    have h10 := S.triangle Q T h6 (S.F P u)
    have hTQ : sympl T Q = 1 := by rw [sympl_comm, h6]
    have s1 : sympl Q (Q + T) = 1 := by rw [sympl_add_right, sympl_self, h6, zero_add]
    have s2 : sympl T (Q + T) = 1 := by rw [sympl_add_right, sympl_self, hTQ, add_zero]
    have s3 : sympl (Q + T) Q = 1 := by rw [sympl_comm, s1]
    have s4 : sympl (Q + T) T = 1 := by rw [sympl_comm, s2]
    have h11 : ∀ x : V, ‖x‖ ^ 2 = (inner ℂ x x).re := fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
    rw [h11] at h10
    simp only [inner_add_left, inner_add_right, Complex.add_re, symProj_re_inner (S.F_proj _), ← h11, hself h1,
      hself h2, hself h7, hcross h1 h2 h6, hcross h1 h7 s1, hcross h2 h1 hTQ, hcross h2 h7 s2, hcross h7 h1 s3,
      hcross h7 h2 s4] at h10
    linarith only [h10]
  have e : ∑ i, cert.Y i * S.pairGram u cert.base (cert.rep i) = ∑ i, cert.y i * S.pairGram u cert.base (cert.rep i)
      + cert.wt * (cert.c₈ * (S.pairGram u cert.base (cert.rep 8) - S.pairGram u cert.base (cert.rep 16) / 8)
        + cert.c₉ * S.pairGram u cert.base (cert.rep 9) + cert.c₁₁ * S.pairGram u cert.base (cert.rep 11)
        - κ₇ * S.pairGram u cert.base (cert.rep 7)) := by
    simp only [cert.Y_eq, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [e, h7]
  have := mul_nonneg cert.wt_nonneg (add_nonneg (add_nonneg (mul_nonneg cert.c₈_nonneg (sub_nonneg.2 h8))
    (mul_nonneg cert.c₉_nonneg h9)) (mul_nonneg cert.c₁₁_nonneg h11))
  linarith only [this]

end PauliSystem

/-! ## The comparison -/

/-- `|z| ≤ c ‖y₀‖ ‖y₁‖` for `z = ⟨y₀, y₁⟩` if the form with the constants `α`, `β`, `α β = c²`, is nonnegative on the
multiples of `y₀` and `y₁`. -/
lemma norm_inner_le_of_form {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {α β c : ℝ} (hc : 0 ≤ c)
    (hβ : 0 < β) (hαβ : α * β = c ^ 2) {y₀ y₁ : V}
    (h : ∀ a : ℂ, 2 * (inner ℂ y₀ (a • y₁)).re ≤ α * ‖y₀‖ ^ 2 + β * ‖a • y₁‖ ^ 2) :
    ‖inner ℂ y₀ y₁‖ ≤ c * ‖y₀‖ * ‖y₁‖ := by
  rcases eq_or_ne y₁ 0 with rfl | hy
  · simp
  have hY : 0 < β * ‖y₁‖ ^ 2 := mul_pos hβ (by have := norm_pos_iff.2 hy; positivity)
  set z := inner ℂ y₀ y₁ with hz
  have h1 := h (((β * ‖y₁‖ ^ 2)⁻¹ : ℝ) * (starRingEnd ℂ) z)
  have h2 : (inner ℂ y₀ ((((β * ‖y₁‖ ^ 2)⁻¹ : ℝ) * (starRingEnd ℂ) z) • y₁)).re = (β * ‖y₁‖ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
    rw [inner_smul_right, ← hz, mul_assoc, Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have h3 : ‖(((β * ‖y₁‖ ^ 2)⁻¹ : ℝ) * (starRingEnd ℂ) z) • y₁‖ ^ 2 = (β * ‖y₁‖ ^ 2)⁻¹ ^ 2 * ‖z‖ ^ 2 * ‖y₁‖ ^ 2 := by
    rw [norm_smul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hY).le]
    ring
  rw [h2, h3] at h1
  have h4 : ‖z‖ ^ 2 ≤ (c * ‖y₀‖ * ‖y₁‖) ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left h1 hY.le
    have h6 : β * ‖y₁‖ ^ 2 * (2 * ((β * ‖y₁‖ ^ 2)⁻¹ * ‖z‖ ^ 2)) = 2 * ‖z‖ ^ 2 := by field_simp
    have h7 : β * ‖y₁‖ ^ 2 * (α * ‖y₀‖ ^ 2 + β * ((β * ‖y₁‖ ^ 2)⁻¹ ^ 2 * ‖z‖ ^ 2 * ‖y₁‖ ^ 2))
        = α * β * ‖y₀‖ ^ 2 * ‖y₁‖ ^ 2 + ‖z‖ ^ 2 := by field_simp
    rw [h6, h7, hαβ] at h5
    nlinarith only [h5]
  exact le_of_sq_le_sq h4 (by positivity)

namespace PauliSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (S : PauliSystem n V)

variable {α β r κ₇ c : ℝ}

/-- The sign condition: the form is at most `0` at `(T z₀, T z₁)`, where `R u` is a unit vector. -/
lemma pairT_form_nonpos (hn : 2 ≤ n) (cert : PairCertificate n α β r κ₇) {u : V} (hu : u ∈ S.cliffAll)
    (hv : ‖S.pairDefect u‖ = 1) (hR : r * ‖u‖ ^ 2 ≤ (inner ℂ u (S.pairDefect u)).re)
    (hT : κ₇ ≠ 0 → ∀ p q s, IndepCommuting p q s → S.F p (S.F q (S.F s u)) = 0) :
    (inner ℂ (S.pairT u (cert.L₀.fn cert.L₀.x)) (S.pairT u (cert.L₀.fn cert.L₀.z))).re
      + (inner ℂ (S.pairT u (cert.L₁.fn cert.L₁.x)) (S.pairT u (cert.L₁.fn cert.L₁.z))).re ≤ 0 := by
  have hK := S.pairGram_kernel hn hu
  have hrel : ∀ f g : LabelPair n → ℝ, (inner ℂ (S.pairT u f) (S.pairT u g)).re
      = ∑ ω ∈ pairs n, ∑ η ∈ pairs n, f ω * g η * S.pairGram u cert.base (cert.rep (rel ω η)) := by
    intro f g
    rw [S.re_inner_pairT]
    refine Finset.sum_congr rfl fun ω hω => Finset.sum_congr rfl fun η hη => ?_
    rw [hK.eq_of_rel hn (mem_pairs.1 hω) (mem_pairs.1 hη) cert.base_isPair (cert.rep_isPair _) (cert.rel_rep _).symm]
  rw [hrel, hrel, cert.L₀.sum_x_z hn cert.even_of_flip (by norm_num) (fun _ h => (cert.exists_class h).1) cert.sum_fn₀
      fun i => S.pairGram u cert.base (cert.rep i),
    cert.L₁.sum_x_z hn cert.even_of_flip (by norm_num) (fun _ h => (cert.exists_class h).2) cert.sum_fn₁
      fun i => S.pairGram u cert.base (cert.rep i), ← Finset.sum_add_distrib]
  have h1 := S.sum_y_le hn cert hu hT
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (h1.trans (cert.sum_Y_nonpos hn hK ?_ ?_))
  · rw [cert.y_eq, add_mul]
  · intro f
    set m : ℝ := ((pairs n).card : ℝ)
    have e1 : ∑ ω ∈ pairs n, ∑ η ∈ pairs n, f ω * f η * (S.pairGram u ω η - m⁻¹ ^ 2)
        = ‖S.pairT u f‖ ^ 2 - ((∑ ω ∈ pairs n, f ω) / m) ^ 2 := by
      have e2 : ‖S.pairT u f‖ ^ 2 = (inner ℂ (S.pairT u f) (S.pairT u f)).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      rw [e2, S.re_inner_pairT, div_pow, sq (∑ ω ∈ pairs n, f ω), Finset.sum_mul_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [inv_pow]
      ring
    have e3 := norm_fixProj_le S.cliffAll (S.pairT u f)
    rw [S.fixProj_cliffAll_pairT hn hu, norm_smul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs] at e3
    rw [e1, sub_nonneg, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) e3 2
  · have e1 : (pairs n).card * S.pairGram u cert.base (cert.rep 16) = (inner ℂ u (S.pairDefect u)).re := by
      rw [S.re_inner_pairDefect, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun ω hω => ?_
      have h := mem_pairs.1 hω
      rw [← hK.eq_of_rel hn h h cert.base_isPair (cert.rep_isPair 16) (by rw [rel_self h, cert.rel_rep]), pairGram]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [e1]
    have e2 : (inner ℂ u (S.pairDefect u)).re ≤ ‖u‖ := by
      have := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u (S.pairDefect u))
      rwa [hv, mul_one] at this
    have e3 := cert.r_pos
    have e4 : r * ‖u‖ * ‖u‖ ≤ 1 * ‖u‖ := by nlinarith only [hR, e2]
    refine e2.trans ?_
    rcases (norm_nonneg u).eq_or_lt with h | h
    · rw [← h]; positivity
    · rw [← one_div, le_div_iff₀ e3, mul_comm]
      exact le_of_mul_le_mul_right e4 h

/-- **The comparison in the form without square roots.** Let `W` be a subspace that is invariant under the operators `C
r` and `F p`. If the pair defect is at least `r` on `W ⊓ cliffAll`, then the Clifford bound with the constant `√(α β)`
gives the inequality `2 Re ⟨y₀, y₁⟩ ≤ α ‖y₀‖² + β ‖y₁‖²` for vectors of the two completed Haar layers in `W`. -/
theorem pair_form (hn : 2 ≤ n) (cert : PairCertificate n α β r κ₇) (hα : 0 < α) (hc : 0 ≤ c)
    (hαβ : α * β = c ^ 2) {W : Submodule ℂ V} (hWC : ∀ r, ∀ x ∈ W, S.C r x ∈ W) (hWF : ∀ p, ∀ x ∈ W, S.F p x ∈ W)
    (hC : S.CliffordBound c)
    (hR : ∀ v ∈ W ⊓ S.cliffAll, r * ‖v‖ ^ 2 ≤ (inner ℂ v (S.pairDefect v)).re)
    (hT : κ₇ ≠ 0 → ∀ v ∈ W ⊓ S.cliffAll, ∀ p q s, IndepCommuting p q s → S.F p (S.F q (S.F s v)) = 0)
    {y₀ y₁ : V} (h0 : y₀ ∈ W) (h1 : y₁ ∈ W) (hy0 : y₀ ∈ S.haarFixOn {p | OnBlock 0 p})
    (hy1 : y₁ ∈ S.haarFixOn {p | OnBlock 1 p}) :
    2 * (inner ℂ y₀ y₁).re ≤ α * ‖y₀‖ ^ 2 + β * ‖y₁‖ ^ 2 := by
  have c0 := S.haarFixOn_le_cliffFixOn _ hy0
  have c1 := S.haarFixOn_le_cliffFixOn _ hy1
  rcases eq_or_ne (fixProj S.cliffAll (y₀ + y₁)) 0 with hs | hs
  · exact hC.form_le hc hα hαβ (S.cliffFixOn_onBlock_le 0 c0) (S.cliffFixOn_onBlock_le 1 c1) hs
  set s := fixProj S.cliffAll (y₀ + y₁) with hs'
  have hsW : s ∈ W ⊓ S.cliffAll := ⟨S.fixProj_cliffAll_mem hWC (W.add_mem h0 h1), fixProj_mem _ _⟩
  have hns : 0 < ‖s‖ := norm_pos_iff.2 hs
  obtain ⟨u, huW, huv⟩ := exists_mem_map_eq S.pairDefect_symm (K := W ⊓ S.cliffAll)
    (fun x hx => ⟨S.pairDefect_mem hWF hx.1, S.pairDefect_mem_cliffAll hn hx.2⟩)
    ((W ⊓ S.cliffAll).smul_mem ((‖s‖⁻¹ : ℝ) : ℂ) hsW) fun w hw hRw => by
      have h := hR w hw
      rw [hRw, inner_zero_right, Complex.zero_re] at h
      have h2 : ‖w‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h cert.r_pos) (sq_nonneg _)
      rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2), inner_zero_left]
  have hv1 : ‖S.pairDefect u‖ = 1 := by
    rw [huv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hns).le, inv_mul_cancel₀ hns.ne']
  have hform := S.pairT_form_nonpos hn cert huW.2 hv1 (hR u huW) fun h => hT h u huW
  have hu0 := S.cliffAll_le_cliffFixOn_onBlock hn (ℓ := 0) (by norm_num) huW.2
  have hu1 := S.cliffAll_le_cliffFixOn_onBlock hn (ℓ := 1) (by norm_num) huW.2
  set t₀ := S.pairT u (cert.L₀.fn cert.L₀.z) with ht₀
  set t₁ := S.pairT u (cert.L₁.fn cert.L₁.z) with ht₁
  set x₀ := S.pairT u (cert.L₀.fn cert.L₀.x) with hx₀
  set x₁ := S.pairT u (cert.L₁.fn cert.L₁.x) with hx₁
  have hfn : ∀ {ℓ : ℕ} (L : LayerData n cert.flip ℓ) (a : ℝ), S.pairT u (L.fn fun i => a * L.z i - L.x i)
      = (a : ℂ) • S.pairT u (L.fn L.z) - S.pairT u (L.fn L.x) := by
    intro ℓ L a
    rw [← S.pairT_smul_sub]
    congr 1
    funext ω
    simp only [LayerData.fn, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hP0 : fixProj (S.cliffFixOn {p | OnBlock 0 p}) t₁ = (α : ℂ) • t₀ - x₀ := by
    rw [ht₁, S.fixProj_pairT hn _ hu0 (g := cert.L₀.fn fun a => α * cert.L₀.z a - cert.L₀.x a)
      (fun r hr ω _ => cert.L₀.fn_transPair hn cert.even_of_flip (by norm_num) _ hr ω) fun ψ hψ => cert.sum_avg₀ hn hψ,
      hfn]
  have hP1 : fixProj (S.cliffFixOn {p | OnBlock 1 p}) t₀ = (β : ℂ) • t₁ - x₁ := by
    rw [ht₀, S.fixProj_pairT hn _ hu1 (g := cert.L₁.fn fun a => β * cert.L₁.z a - cert.L₁.x a)
      (fun r hr ω _ => cert.L₁.fn_transPair hn cert.even_of_flip (by norm_num) _ hr ω) fun ψ hψ => cert.sum_avg₁ hn hψ,
      hfn]
  have hPt : ∀ {ℓ : ℕ}, ℓ < 2 → u ∈ S.cliffFixOn {p | OnBlock ℓ p} → ∀ L : LayerData n cert.flip ℓ,
      S.pairT u (L.fn L.z) ∈ S.cliffFixOn {p | OnBlock ℓ p} := by
    intro ℓ hℓ hu L
    rw [← fixProj_eq_self_iff]
    exact S.fixProj_pairT hn _ hu (fun r hr ω _ => L.fn_transPair hn cert.even_of_flip hℓ _ hr ω) fun _ _ => rfl
  have ht0 : t₀ ∈ S.cliffFixOn {p | OnBlock 0 p} := hPt (by norm_num) hu0 cert.L₀
  have ht1 : t₁ ∈ S.cliffFixOn {p | OnBlock 1 p} := hPt (by norm_num) hu1 cert.L₁
  have hyx0 : inner ℂ y₀ x₀ = 0 := S.inner_pairT_eq_zero hy0 u fun ω h h' =>
    cert.L₀.onBlock_of_fn_ne_zero hn cert.even_of_flip (by norm_num) h h'
  have hyx1 : inner ℂ y₁ x₁ = 0 := S.inner_pairT_eq_zero hy1 u fun ω h h' =>
    cert.L₁.onBlock_of_fn_ne_zero hn cert.even_of_flip (by norm_num) h h'
  have hsq : ∀ x : V, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
  -- the products of the vectors
  have a1 : (inner ℂ y₀ t₁).re = α * (inner ℂ y₀ t₀).re := by
    rw [← inner_fixProj_right c0, hP0, inner_sub_right, hyx0, sub_zero, inner_smul_right, Complex.re_ofReal_mul]
  have a2 : (inner ℂ t₀ y₁).re = β * (inner ℂ y₁ t₁).re := by
    rw [re_inner_comm, ← inner_fixProj_right c1, hP1, inner_sub_right, hyx1, sub_zero, inner_smul_right,
      Complex.re_ofReal_mul]
  have a3 : (inner ℂ t₀ t₁).re = α * ‖t₀‖ ^ 2 - (inner ℂ x₀ t₀).re := by
    rw [← inner_fixProj_right ht0, hP0, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hsq,
      re_inner_comm t₀ x₀]
  have a4 : (inner ℂ t₀ t₁).re = β * ‖t₁‖ ^ 2 - (inner ℂ x₁ t₁).re := by
    rw [re_inner_comm, ← inner_fixProj_right ht1, hP1, inner_sub_right, inner_smul_right, Complex.sub_re,
      Complex.re_ofReal_mul, hsq, re_inner_comm t₁ x₁]
  -- the multiple of `(t₀, t₁)` that cancels the projection
  have hm : (0 : ℝ) < (pairs n).card := by
    have := cert.r_lt; rw [cert.sum_s] at this; exact cert.r_pos.trans this
  set σ : ℝ := ∑ a, cert.L₀.size a * cert.L₀.z a + ∑ b, cert.L₁.size b * cert.L₁.z b with hσ
  have hσ0 : σ ≠ 0 := cert.sum_z
  set k : ℝ := ‖s‖ * (pairs n).card / σ with hk
  have hz : fixProj S.cliffAll ((y₀ - (k : ℂ) • t₀) + (y₁ - (k : ℂ) • t₁)) = 0 := by
    have e1 : (y₀ - (k : ℂ) • t₀) + (y₁ - (k : ℂ) • t₁) = (y₀ + y₁) - (k : ℂ) • (t₀ + t₁) := by
      rw [smul_add]; abel
    rw [e1, map_sub, map_smul, ← hs', map_add, ht₀, ht₁, S.fixProj_cliffAll_pairT hn huW.2,
      S.fixProj_cliffAll_pairT hn huW.2,
      cert.sum_fn₀, cert.sum_fn₁, ← add_smul, ← Complex.ofReal_add, ← add_div, ← hσ, huv, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have e2 : k * (σ / (pairs n).card) * ‖s‖⁻¹ = 1 := by
      rw [hk]; field_simp
    rw [e2, Complex.ofReal_one, one_smul, sub_self]
  have hw := hC.form_le hc hα hαβ
    (S.cliffFixOn_onBlock_le 0 (Submodule.sub_mem _ c0 (Submodule.smul_mem _ (k : ℂ) ht0)))
    (S.cliffFixOn_onBlock_le 1 (Submodule.sub_mem _ c1 (Submodule.smul_mem _ (k : ℂ) ht1))) hz
  rw [norm_sub_real_smul_sq, norm_sub_real_smul_sq, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.sub_re, Complex.sub_re,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, a1, a2,
    re_inner_comm t₀ y₀, re_inner_comm t₁ y₁] at hw
  have hq : α * ‖t₀‖ ^ 2 + β * ‖t₁‖ ^ 2 - 2 * (inner ℂ t₀ t₁).re ≤ 0 := by linarith only [a3, a4, hform]
  have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hq
  linarith only [hw, this]

/-- **Comparison of Haar and Clifford layers through commuting pairs of labels.** Let `W` be a subspace that is
invariant under the operators `C r` and `F p`, and suppose that the pair defect is at least `r` on `W ⊓ cliffAll`. If
`κ₇ ≠ 0`, suppose also that the products of three independent commuting defects vanish there. Then the bound
`c = √(α β)` for the Clifford layers holds for the vectors of the two completed Haar layers in `W`. -/
theorem pair_comparison (hn : 2 ≤ n) (cert : PairCertificate n α β r κ₇) (hα : 0 < α) (hβ : 0 < β) (hc : 0 ≤ c)
    (hαβ : α * β = c ^ 2) {W : Submodule ℂ V} (hWC : ∀ r, ∀ x ∈ W, S.C r x ∈ W) (hWF : ∀ p, ∀ x ∈ W, S.F p x ∈ W)
    (hC : S.CliffordBound c)
    (hR : ∀ v ∈ W ⊓ S.cliffAll, r * ‖v‖ ^ 2 ≤ (inner ℂ v (S.pairDefect v)).re)
    (hT : κ₇ ≠ 0 → ∀ v ∈ W ⊓ S.cliffAll, ∀ p q s, IndepCommuting p q s → S.F p (S.F q (S.F s v)) = 0)
    {y₀ y₁ : V} (h0 : y₀ ∈ W) (h1 : y₁ ∈ W) (hy0 : y₀ ∈ S.haarFixOn {p | OnBlock 0 p})
    (hy1 : y₁ ∈ S.haarFixOn {p | OnBlock 1 p}) : ‖inner ℂ y₀ y₁‖ ≤ c * ‖y₀‖ * ‖y₁‖ :=
  norm_inner_le_of_form hc hβ hαβ fun a =>
    S.pair_form hn cert hα hc hαβ hWC hWF hC hR hT h0 (W.smul_mem a h1) hy0 (Submodule.smul_mem _ a hy1)

/-! ## The subspace orthogonal to the vectors of both Haar layers -/

/-- `HaarBound c` from a bound on the pair defect on the vectors of `cliffAll` that are orthogonal to `haarAll`. -/
theorem haarBound_of_pairDefect (hn : 2 ≤ n) (cert : PairCertificate n α β r 0) (hα : 0 < α) (hβ : 0 < β) (hc : 0 ≤ c)
    (hαβ : α * β = c ^ 2) (hC : S.CliffordBound c)
    (hR : ∀ v ∈ S.cliffAll, (∀ w ∈ S.haarAll, inner ℂ w v = 0) →
      r * ‖v‖ ^ 2 ≤ (inner ℂ v (S.pairDefect v)).re) : S.HaarBound c := by
  refine S.haarBound_of_inner_le hn hc fun y₀ hy0 y₁ hy1 g0 g1 => ?_
  have hF := fun p w (hw : w ∈ S.haarAll) => S.F_eq_zero_of_mem_haarAll hn hw p
  refine S.pair_comparison hn cert hα hβ hc hαβ (W := S.haarAllᗮ) (fun r x hx => ?_) (fun p x hx => ?_) hC
    (fun v hv => hR v hv.2 fun w hw => (Submodule.mem_orthogonal _ _).1 hv.1 w hw) (fun h => absurd rfl h) ?_ ?_ hy0 hy1
  · rw [Submodule.mem_orthogonal] at hx ⊢
    intro w hw
    rw [← S.C_of_F r w (hF r w hw), S.inner_C, hx w hw]
  · rw [Submodule.mem_orthogonal] at hx ⊢
    intro w hw
    rw [← S.F_symm, hF p w hw, inner_zero_left]
  · exact (Submodule.mem_orthogonal _ _).2 (fixProj_eq_zero_iff.1 g0)
  · exact (Submodule.mem_orthogonal _ _).2 (fixProj_eq_zero_iff.1 g1)

omit [FiniteDimensional ℂ V] in
/-- `‖H v‖²` as the sum over equal, anticommuting and commuting pairs of labels. -/
lemma norm_sq_H_split (v : V) : ‖S.H v‖ ^ 2 = ∑ p, ‖S.F p v‖ ^ 2
    + (∑ p, ∑ q, if sympl p q = 1 then (inner ℂ (S.F p v) (S.F q v)).re else 0) + (inner ℂ v (S.pairDefect v)).re := by
  classical
  have h1 : (inner ℂ v (S.pairDefect v)).re
      = ∑ p, ∑ q, if p ≠ q ∧ sympl p q = 0 then (inner ℂ (S.F p v) (S.F q v)).re else 0 := by
    rw [pairDefect, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rw [S.F_symm]; rfl
    · simp
  have h2 : ‖S.H v‖ ^ 2 = ∑ p, ∑ q, (inner ℂ (S.F p v) (S.F q v)).re := by
    have : ‖S.H v‖ ^ 2 = (inner ℂ (S.H v) (S.H v)).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [this, H_apply, sum_inner, Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [inner_sum, Complex.re_sum]
  have h3 : ∑ p, ‖S.F p v‖ ^ 2 = ∑ p, ∑ q, if p = q then (inner ℂ (S.F p v) (S.F q v)).re else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases eq_or_ne p q with rfl | h
  · simp [sympl_self]
  · rcases zmod_two_cases (sympl p q) with h4 | h4 <;> simp [h, h4]

/-- With `K = (d - 8) (d + 1) / 8`, `d = 2 ^ n`: `⟨v, H v⟩ ≥ K ‖v‖²` for `v ∈ cliffAll` orthogonal to `haarAll`. -/
lemma re_inner_H_ge (hn : 4 ≤ n) {v : V} (hv : v ∈ S.cliffAll) (hG : ∀ w ∈ S.haarAll, inner ℂ w v = 0) :
    ((2 : ℝ) ^ n - 8) * (2 ^ n + 1) / 8 * ‖v‖ ^ 2 ≤ (inner ℂ v (S.H v)).re := by
  set K : ℝ := ((2 : ℝ) ^ n - 8) * (2 ^ n + 1) / 8 with hK
  have hd : (16 : ℝ) ≤ 2 ^ n := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hK0 : 0 < K := by rw [hK]; nlinarith only [hd]
  obtain ⟨u, -, hu⟩ := S.exists_preimage hv hG
  have h1 := S.H_sq_ge (by omega) u
  rw [← hK, hu] at h1
  have h2 : 0 ≤ (inner ℂ ((K : ℂ) • u - v) (S.H ((K : ℂ) • u - v))).re := by
    rw [S.inner_H_self]; positivity
  have h3 : (inner ℂ ((K : ℂ) • u - v) (S.H ((K : ℂ) • u - v))).re
      = K ^ 2 * (inner ℂ u v).re - 2 * K * ‖v‖ ^ 2 + (inner ℂ v (S.H v)).re := by
    have e1 : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    have e2 : inner ℂ u (S.H v) = inner ℂ v v := by rw [← S.H_symm, hu]
    rw [map_sub, map_smul, hu, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, Complex.conj_ofReal, e2]
    simp only [Complex.sub_re, Complex.re_ofReal_mul, e1]
    ring
  have h4 := mul_le_mul_of_nonneg_left h1 hK0.le
  nlinarith only [h2, h3, h4]

/-- With `d = 2 ^ n`, the pair defect is at least `(d - 8) (d + 1) (d + 2) (d - 16) / 128` on the vectors of `cliffAll`
that are orthogonal to `haarAll`. The value is `3366` for `n = 5` and `90090` for `n = 6`. -/
theorem pairDefect_ge_of_H (hn : 4 ≤ n) {v : V} (hv : v ∈ S.cliffAll) (hG : ∀ w ∈ S.haarAll, inner ℂ w v = 0) :
    ((2 : ℝ) ^ n - 8) * (2 ^ n + 1) * (2 ^ n + 2) * (2 ^ n - 16) / 128 * ‖v‖ ^ 2
      ≤ (inner ℂ v (S.pairDefect v)).re := by
  have h1 := S.re_inner_H_ge hn hv hG
  have h2 := S.H_sq_ge (by omega) v
  have h3 := S.norm_sq_H_split v
  have h4 := anticomm_sum_le (n := n) (by omega) (f := fun p => S.F p v) (S.F_zero_apply v)
  rw [← S.H_apply, ← S.inner_H_self] at h4
  rw [← S.inner_H_self] at h3
  have hd : (16 : ℝ) ≤ 2 ^ n := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  set d : ℝ := 2 ^ n
  set h := (inner ℂ v (S.H v)).re
  have h5 : (d + 2) / (2 * (d + 1)) * ‖S.H v‖ ^ 2 - (d + 2) / 2 * h ≤ (inner ℂ v (S.pairDefect v)).re := by
    have e : (d + 2) / (2 * (d + 1)) = 1 - d / (2 * (d + 1)) := by field_simp; ring
    rw [e]
    linarith only [h3, h4]
  have h6 : (d + 2) / (2 * (d + 1)) * ((d - 8) * (d + 1) / 8 * h) ≤ (d + 2) / (2 * (d + 1)) * ‖S.H v‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h7 : (d + 2) / (2 * (d + 1)) * ((d - 8) * (d + 1) / 8 * h) - (d + 2) / 2 * h = (d + 2) * (d - 16) / 16 * h := by
    field_simp; ring
  have h8 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (d + 2) * (d - 16) / 16 by
    have := sub_nonneg.2 hd; positivity)
  have h9 : (d + 2) * (d - 16) / 16 * ((d - 8) * (d + 1) / 8 * ‖v‖ ^ 2)
      = (d - 8) * (d + 1) * (d + 2) * (d - 16) / 128 * ‖v‖ ^ 2 := by ring
  linarith only [h5, h6, h7, h8, h9]

/-- `HaarBound c` from a certificate with `r` at most `(d - 8) (d + 1) (d + 2) (d - 16) / 128`, `d = 2 ^ n`. -/
theorem haarBound_of_pairCertificate (hn : 4 ≤ n) (cert : PairCertificate n α β r 0)
    (hr : r ≤ ((2 : ℝ) ^ n - 8) * (2 ^ n + 1) * (2 ^ n + 2) * (2 ^ n - 16) / 128) (hα : 0 < α) (hβ : 0 < β) (hc : 0 ≤ c)
    (hαβ : α * β = c ^ 2) (hC : S.CliffordBound c) : S.HaarBound c :=
  S.haarBound_of_pairDefect (by omega) cert hα hβ hc hαβ hC fun _ hv hG =>
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans (S.pairDefect_ge_of_H hn hv hG)

end PauliSystem

end PathGap.Qubit

end
