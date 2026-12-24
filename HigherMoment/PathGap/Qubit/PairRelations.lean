import PathGap.Qubit.Defs

/-!
# Relations between commuting pairs of labels, and the data of the pair comparison

For short chains the comparison of Haar and Clifford layers uses the products `F p ∘ F q` over commuting pairs of labels
in place of the single defects `F p` (Section 6.5 of Z. Dong and X. Fan, arXiv:2609.40164). This file contains the
combinatorial definitions and the statement of the finite data.

## Main definitions

* `IsPair ω`, `pairs n`: the ordered pairs of distinct commuting nonzero labels;
* `relCode ω η`, `rel ω η : Fin 17`: the relation between two such pairs, which records the four symplectic products and
  the equalities between the labels `P, Q, P + Q` and `R, S, R + S`, up to the exchanges `P ↔ Q` and `R ↔ S`;
* `blockDigit`, `wordCode`, `canonWord`: the restrictions of a pair to the blocks of a completed layer, up to the action
  of the Clifford group of the block;
* `LayerData n flip ℓ`, `PairCertificate n α β r κ₇`: the finite data and the finite list of equations and inequalities
  from which the bound `√(α β)` for the Haar layers follows (`PathGap/Qubit/PairCompare.lean`).

## Main results

* `onBlock_iff`: a label lies on a block of the layer `ℓ` if and only if its support lies in one set `(k + ℓ) / 2 = b`;
* `relCode_mem`: the relation code of two pairs is one of 17 numbers, so `rel` is injective on codes (`relCode_eq_iff`).
-/

open Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

variable {n : ℕ}

/-! ## Ordered commuting pairs -/

/-- An ordered pair of labels. -/
abbrev LabelPair (n : ℕ) := PauliLabel n × PauliLabel n

/-- The two labels are nonzero, distinct and commute. -/
def IsPair (ω : LabelPair n) : Prop := ω.1 ≠ 0 ∧ ω.2 ≠ 0 ∧ ω.1 ≠ ω.2 ∧ sympl ω.1 ω.2 = 0

instance : DecidablePred (IsPair (n := n)) := fun ω =>
  inferInstanceAs (Decidable (ω.1 ≠ 0 ∧ ω.2 ≠ 0 ∧ ω.1 ≠ ω.2 ∧ sympl ω.1 ω.2 = 0))

/-- The ordered pairs of distinct commuting nonzero labels. -/
def pairs (n : ℕ) : Finset (LabelPair n) := Finset.univ.filter IsPair

@[simp] lemma mem_pairs {ω : LabelPair n} : ω ∈ pairs n ↔ IsPair ω := by simp [pairs]

lemma IsPair.swap {ω : LabelPair n} (h : IsPair ω) : IsPair ω.swap :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [← h.2.2.2, sympl_comm]; rfl⟩

/-- Three independent labels that commute with each other. -/
def IndepCommuting (p q s : PauliLabel n) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ s ≠ 0 ∧ p ≠ q ∧ p ≠ s ∧ q ≠ s ∧ p + q ≠ s ∧ sympl p q = 0 ∧ sympl p s = 0 ∧ sympl q s = 0

/-! ## The relation between two pairs -/

/-- The four symplectic products between `P, Q` and `R, S` with the weights `1, 2, 4, 8`, and the nine equalities
between `P, Q, P + Q` and `R, S, R + S` with the weights `16, 32, …, 4096`. -/
def pairCode (P Q R S : PauliLabel n) : ℕ :=
  (sympl P R).val + 2 * (sympl P S).val + 4 * (sympl Q R).val + 8 * (sympl Q S).val
    + (if P = R then 16 else 0) + (if P = S then 32 else 0) + (if P = R + S then 64 else 0)
    + (if Q = R then 128 else 0) + (if Q = S then 256 else 0) + (if Q = R + S then 512 else 0)
    + (if P + Q = R then 1024 else 0) + (if P + Q = S then 2048 else 0) + (if P + Q = R + S then 4096 else 0)

/-- The least of the four codes under the exchanges `P ↔ Q` and `R ↔ S`. -/
def relCode (ω η : LabelPair n) : ℕ :=
  min (min (pairCode ω.1 ω.2 η.1 η.2) (pairCode ω.2 ω.1 η.1 η.2))
    (min (pairCode ω.1 ω.2 η.2 η.1) (pairCode ω.2 ω.1 η.2 η.1))

/-- The codes that occur. The last one is the relation between a pair and itself. -/
def relCodes : List ℕ := [0, 1, 3, 5, 6, 7, 15, 16, 24, 64, 76, 1024, 1034, 1344, 4096, 4111, 4256]

/-- The position of a code in the list `relCodes` (and `16` for a number that is not in the list). -/
def codeIndex (c : ℕ) : Fin 17 :=
  if c = 0 then 0 else if c = 1 then 1 else if c = 3 then 2 else if c = 5 then 3 else if c = 6 then 4 else
  if c = 7 then 5 else if c = 15 then 6 else if c = 16 then 7 else if c = 24 then 8 else if c = 64 then 9 else
  if c = 76 then 10 else if c = 1024 then 11 else if c = 1034 then 12 else if c = 1344 then 13 else
  if c = 4096 then 14 else if c = 4111 then 15 else 16

/-- The relation between two pairs, as an index `0, …, 16`. -/
def rel (ω η : LabelPair n) : Fin 17 := codeIndex (relCode ω η)

/-- The code as a function of the products `a` and the equalities `e`. -/
private def bitCode (a : Fin 2 → Fin 2 → ZMod 2) (e : Fin 3 → Fin 3 → Bool) (i i' j j' : Fin 3) (k k' l l' : Fin 2) :
    ℕ :=
  (a k l).val + 2 * (a k l').val + 4 * (a k' l).val + 8 * (a k' l').val
    + (if e i j then 16 else 0) + (if e i j' then 32 else 0) + (if e i 2 then 64 else 0)
    + (if e i' j then 128 else 0) + (if e i' j' then 256 else 0) + (if e i' 2 then 512 else 0)
    + (if e 2 j then 1024 else 0) + (if e 2 j' then 2048 else 0) + (if e 2 2 then 4096 else 0)

private def minCode (a : Fin 2 → Fin 2 → ZMod 2) (e : Fin 3 → Fin 3 → Bool) : ℕ :=
  min (min (bitCode a e 0 1 0 1 0 1 0 1) (bitCode a e 1 0 0 1 1 0 0 1))
    (min (bitCode a e 0 1 1 0 0 1 1 0) (bitCode a e 1 0 1 0 1 0 1 0))

private def bitMat (a : Fin 2 → Fin 2 → ZMod 2) : Fin 3 → Fin 3 → ZMod 2 :=
  ![![a 0 0, a 0 1, a 0 0 + a 0 1], ![a 1 0, a 1 1, a 1 0 + a 1 1],
    ![a 0 0 + a 1 0, a 0 1 + a 1 1, a 0 0 + a 1 0 + (a 0 1 + a 1 1)]]

/-- The conditions on the products and equalities of two commuting pairs. -/
private def Admissible (a : Fin 2 → Fin 2 → ZMod 2) (e : Fin 3 → Fin 3 → Bool) : Prop :=
  (∀ i j, e i j = true → (∀ k, bitMat a i k = 0) ∧ (∀ k, bitMat a k j = 0) ∧ (∀ k, k ≠ j → e i k = false) ∧
    (∀ k, k ≠ i → e k j = false)) ∧
  ∀ i j i' j', e i j = true → e i' j' = true → i ≠ i' → e (-(i + i')) (-(j + j')) = true

private instance (a : Fin 2 → Fin 2 → ZMod 2) (e : Fin 3 → Fin 3 → Bool) : Decidable (Admissible a e) := by
  unfold Admissible; infer_instance

private lemma minCode_mem_aux : ∀ a₀ a₁ a₂ a₃ : ZMod 2, ∀ e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ : Bool,
    Admissible ![![a₀, a₁], ![a₂, a₃]] ![![e₀, e₁, e₂], ![e₃, e₄, e₅], ![e₆, e₇, e₈]] →
      minCode ![![a₀, a₁], ![a₂, a₃]] ![![e₀, e₁, e₂], ![e₃, e₄, e₅], ![e₆, e₇, e₈]] ∈ relCodes := by
  decide +kernel

private lemma minCode_mem {a : Fin 2 → Fin 2 → ZMod 2} {e : Fin 3 → Fin 3 → Bool} (h : Admissible a e) :
    minCode a e ∈ relCodes := by
  have ha : a = ![![a 0 0, a 0 1], ![a 1 0, a 1 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have he : e = ![![e 0 0, e 0 1, e 0 2], ![e 1 0, e 1 1, e 1 2], ![e 2 0, e 2 1, e 2 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [ha, he] at h ⊢
  exact minCode_mem_aux _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- The labels `P, Q, P + Q`. -/
def tri (ω : LabelPair n) : Fin 3 → PauliLabel n := ![ω.1, ω.2, ω.1 + ω.2]

private lemma relCode_eq_minCode (ω η : LabelPair n) :
    relCode ω η = minCode ![![sympl ω.1 η.1, sympl ω.1 η.2], ![sympl ω.2 η.1, sympl ω.2 η.2]]
      (fun i j => decide (tri ω i = tri η j)) := by
  simp only [minCode, bitCode, decide_eq_true_eq]
  simp only [relCode, pairCode, tri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, add_comm ω.2 ω.1, add_comm η.2 η.1]
  rfl

private lemma bitMat_eq (ω η : LabelPair n) (i j : Fin 3) :
    bitMat ![![sympl ω.1 η.1, sympl ω.1 η.2], ![sympl ω.2 η.1, sympl ω.2 η.2]] i j = sympl (tri ω i) (tri η j) := by
  fin_cases i <;> fin_cases j <;> simp [bitMat, tri, sympl_add_left, sympl_add_right]

lemma tri_sympl {ω : LabelPair n} (h : IsPair ω) (i j : Fin 3) : sympl (tri ω i) (tri ω j) = 0 := by
  have h1 := h.2.2.2
  have h2 : sympl ω.2 ω.1 = 0 := by rw [sympl_comm, h1]
  fin_cases i <;> fin_cases j <;> simp [tri, sympl_add_left, sympl_add_right, h1, h2]

lemma tri_injective {ω : LabelPair n} (h : IsPair ω) : Function.Injective (tri ω) := by
  obtain ⟨h1, h2, h3, -⟩ := h
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tri, h1, h2, h3, h3.symm]

lemma tri_add (ω : LabelPair n) {i j : Fin 3} (h : i ≠ j) : tri ω i + tri ω j = tri ω (-(i + j)) := by
  have e1 : ω.1 + (ω.1 + ω.2) = ω.2 := by rw [← add_assoc, add_self, zero_add]
  have e2 : ω.2 + (ω.1 + ω.2) = ω.1 := by rw [add_comm ω.1, ← add_assoc, add_self, zero_add]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | skip
  · rfl
  · exact e1
  · exact add_comm _ _
  · exact e2
  · exact (add_comm _ _).trans e1
  · exact (add_comm _ _).trans e2

private lemma admissible {ω η : LabelPair n} (hω : IsPair ω) (hη : IsPair η) :
    Admissible ![![sympl ω.1 η.1, sympl ω.1 η.2], ![sympl ω.2 η.1, sympl ω.2 η.2]]
      (fun i j => decide (tri ω i = tri η j)) := by
  refine ⟨fun i j h => ?_, fun i j i' j' h h' hi => ?_⟩
  · have h := of_decide_eq_true h
    refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [bitMat_eq, h, tri_sympl hη]
    · rw [bitMat_eq, ← h, tri_sympl hω]
    · exact decide_eq_false fun h' => hk (tri_injective hη (h'.symm.trans h))
    · exact decide_eq_false fun h' => hk (tri_injective hω (h'.trans h.symm))
  · have h := of_decide_eq_true h
    have h' := of_decide_eq_true h'
    have hj : j ≠ j' := fun hj => hi (tri_injective hω (by rw [h, h', hj]))
    exact decide_eq_true (by rw [← tri_add ω hi, ← tri_add η hj, h, h'])

/-- The relation code of two commuting pairs is in the list of 17 codes. -/
theorem relCode_mem {ω η : LabelPair n} (hω : IsPair ω) (hη : IsPair η) : relCode ω η ∈ relCodes := by
  rw [relCode_eq_minCode]
  exact minCode_mem (admissible hω hη)

/-- The code with a given index. -/
def codeOf : Fin 17 → ℕ := ![0, 1, 3, 5, 6, 7, 15, 16, 24, 64, 76, 1024, 1034, 1344, 4096, 4111, 4256]

lemma codeOf_codeIndex : ∀ c ∈ relCodes, codeOf (codeIndex c) = c := by decide

lemma codeOf_rel {ω η : LabelPair n} (hω : IsPair ω) (hη : IsPair η) : codeOf (rel ω η) = relCode ω η :=
  codeOf_codeIndex _ (relCode_mem hω hη)

/-- Two relations agree if and only if the codes agree. -/
theorem relCode_eq_iff {ω η ω' η' : LabelPair n} (hω : IsPair ω) (hη : IsPair η) (hω' : IsPair ω') (hη' : IsPair η') :
    rel ω η = rel ω' η' ↔ relCode ω η = relCode ω' η' :=
  ⟨fun h => by rw [← codeOf_rel hω hη, h, codeOf_rel hω' hη'], fun h => by rw [rel, h, rel]⟩

/-! ## Blocks and block words -/

/-- The number of the block of the site `k` in the completed layer `ℓ`: the blocks are `{0, 1}, {2, 3}, …` for `ℓ = 0`
and `{0}, {1, 2}, {3, 4}, …` for `ℓ = 1`. -/
def blockIdx (ℓ k : ℕ) : ℕ := (k + ℓ) / 2

/-- The number of blocks of the completed layer `ℓ`. -/
def numBlocks (n ℓ : ℕ) : ℕ := (n - 1 + ℓ) / 2 + 1

/-- A label lies on a block of the completed layer `ℓ` if and only if its support lies in one block. -/
theorem onBlock_iff (hn : 1 ≤ n) {ℓ : ℕ} (hℓ : ℓ < 2) {p : PauliLabel n} :
    OnBlock ℓ p ↔ ∃ b, ∀ k : Fin n, p k ≠ 0 → blockIdx ℓ k = b := by
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨k, -, h⟩)
    · refine ⟨blockIdx ℓ i, fun k hk => ?_⟩
      by_cases h1 : k = siteL i
      · subst h1; rfl
      by_cases h2 : k = siteR i
      · subst h2
        simp only [blockIdx, siteR]
        omega
      · exact absurd (h k h1 h2) hk
    · refine ⟨blockIdx ℓ k, fun j hj => ?_⟩
      by_contra hne
      exact hj (h j fun h => hne (by rw [h]))
  · rintro ⟨b, hb⟩
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, ∀ k : Fin n, p k ≠ 0 → blockIdx ℓ k = blockIdx ℓ k₀ := by
      by_cases hp : ∃ k, p k ≠ 0
      · obtain ⟨k, hk⟩ := hp
        exact ⟨k, fun j hj => by rw [hb j hj, hb k hk]⟩
      · exact ⟨⟨0, hn⟩, fun k hk => absurd ⟨k, hk⟩ hp⟩
    by_cases hid : IsIdle ℓ k₀
    · refine Or.inr ⟨k₀, hid, fun j hj => ?_⟩
      by_contra hne
      have h := hk₀ j hne
      have hj' : (j : ℕ) ≠ k₀ := fun h => hj (Fin.ext h)
      simp only [blockIdx] at h
      have := j.isLt
      have := k₀.isLt
      rcases lt_or_gt_of_ne hj' with hlt | hlt
      · refine (hid ⟨j, by omega⟩ (by simp only; omega)).2 (Fin.ext ?_)
        simp only [siteR]; omega
      · refine (hid ⟨k₀, by omega⟩ (by simp only; omega)).1 (Fin.ext ?_)
        simp only [siteL]
    · simp only [IsIdle, not_forall] at hid
      obtain ⟨i, hi, h⟩ := hid
      refine Or.inl ⟨i, hi, fun k h1 h2 => ?_⟩
      by_contra hne
      have h3 := hk₀ k hne
      have h1' : (k : ℕ) ≠ i := fun h => h1 (Fin.ext h)
      have h2' : (k : ℕ) ≠ i + 1 := fun h => h2 (Fin.ext h)
      have h4 : (k₀ : ℕ) = i ∨ (k₀ : ℕ) = i + 1 := by
        by_contra h5
        push Not at h5
        exact h ⟨fun e => h5.1 (by rw [e]; rfl), fun e => h5.2 (by rw [e]; rfl)⟩
      simp only [blockIdx] at h3
      omega

/-- The restriction of the pair to the block `b` of the layer `ℓ`, up to the Clifford group of the block: `0` if both
labels vanish there, `1` if only the first one does, `2` if only the second one does, `3` if they agree there, and
otherwise `4` or `5` if the restrictions commute or anticommute. -/
def blockDigit (ℓ b : ℕ) (ω : LabelPair n) : ℕ :=
  if ∀ k : Fin n, blockIdx ℓ k = b → ω.1 k = 0 then if ∀ k : Fin n, blockIdx ℓ k = b → ω.2 k = 0 then 0 else 1
  else if ∀ k : Fin n, blockIdx ℓ k = b → ω.2 k = 0 then 2
  else if ∀ k : Fin n, blockIdx ℓ k = b → ω.1 k = ω.2 k then 3
  else if ∑ k : Fin n, (if blockIdx ℓ k = b then (ω.1 k).1 * (ω.2 k).2 + (ω.1 k).2 * (ω.2 k).1 else 0) = 0 then 4
  else 5

/-- The digits of the blocks `0, 1, …` of the layer `ℓ`. -/
def blockWord (ℓ : ℕ) (ω : LabelPair n) : List ℕ := (List.range (numBlocks n ℓ)).map fun b => blockDigit ℓ b ω

/-- The decimal number with the digits `w`, the first digit being the leading one. -/
def digitsToNat (w : List ℕ) : ℕ := w.foldl (fun a d => 10 * a + d) 0

/-- The block word as a decimal number: the word `0, 4, 3` is the number `43`. -/
def wordCode (ℓ : ℕ) (ω : LabelPair n) : ℕ := digitsToNat (blockWord ℓ ω)

/-- The pair with both labels read from right to left. -/
def revPair (ω : LabelPair n) : LabelPair n := (revLabel ω.1, revLabel ω.2)

/-- The least word code under the exchange of the two labels and, for `flip = true`, the reversal of the chain. -/
def canonWord (flip : Bool) (ℓ : ℕ) (ω : LabelPair n) : ℕ :=
  if flip then min (min (wordCode ℓ ω) (wordCode ℓ ω.swap)) (min (wordCode ℓ (revPair ω)) (wordCode ℓ (revPair ω).swap))
  else min (wordCode ℓ ω) (wordCode ℓ ω.swap)

/-! ## The finite data -/

/-- Data on the classes of pairs with the same canonical word in the layer `ℓ`. The functions `z` and `x` on pairs
depend only on the class. All conditions other than the counts are equations between numbers in the tables. -/
structure LayerData (n : ℕ) (flip : Bool) (ℓ : ℕ) where
  /-- the number of classes -/
  K : ℕ
  /-- the canonical word of the class -/
  wd : Fin K → ℕ
  wd_injective : Function.Injective wd
  /-- the number of ordered pairs in the class -/
  size : Fin K → ℕ
  /-- a pair in the class -/
  orep : Fin K → LabelPair n
  orep_isPair : ∀ a, IsPair (orep a)
  orep_wd : ∀ a, canonWord flip ℓ (orep a) = wd a
  /-- the vector `z` of the comparison -/
  z : Fin K → ℝ
  /-- the image of `z` under the quadratic form -/
  x : Fin K → ℝ
  /-- `x` lives on the pairs in which one label is supported on one block. -/
  forb : ∀ a, x a ≠ 0 → OnBlock ℓ (orep a).1 ∨ OnBlock ℓ (orep a).2
  /-- `N a i b` is the number of pairs in the relation `i` to `orep a` and in the class `b`. -/
  N : Fin K → Fin 17 → Fin K → ℕ
  N_spec : ∀ a, x a ≠ 0 → ∀ i b,
    ((pairs n).filter fun η => rel (orep a) η = i ∧ canonWord flip ℓ η = wd b).card = N a i b

/-- The contribution of one layer to the coefficient of the relation `i`. -/
def LayerData.coef {flip : Bool} {ℓ : ℕ} (L : LayerData n flip ℓ) (i : Fin 17) : ℝ :=
  ∑ a, L.size a * L.x a * ∑ b, L.N a i b * L.z b

/-- The finite data for the comparison of the Haar and Clifford layers with the constant `√(α β)`, for a pair defect
that is at least `r`. All counts are over ordered pairs. If `κ₇ ≠ 0`, the products of three independent commuting
defects have to vanish. -/
structure PairCertificate (n : ℕ) (α β r κ₇ : ℝ) where
  /-- a fixed pair -/
  base : LabelPair n
  /-- a pair in the relation `i` to `base` -/
  rep : Fin 17 → LabelPair n
  base_isPair : IsPair base
  rep_isPair : ∀ i, IsPair (rep i)
  rel_rep : ∀ i, rel base (rep i) = i
  /-- the number of pairs in the relation `i` to `base` -/
  s : Fin 17 → ℕ
  s_spec : ∀ i, ((pairs n).filter fun η => rel base η = i).card = s i
  /-- the structure constants -/
  p : Fin 17 → Fin 17 → Fin 17 → ℕ
  p_spec : ∀ i k l, ((pairs n).filter fun ω => rel base ω = i ∧ rel ω (rep k) = l).card = p i k l
  /-- whether the words are taken up to reversal -/
  flip : Bool
  even_of_flip : flip = true → Even n
  L₀ : LayerData n flip 0
  L₁ : LayerData n flip 1
  /-- the number of pairs in the class `a` of the layer `0` and in the class `b` of the layer `1` -/
  C : Fin L₀.K → Fin L₁.K → ℕ
  C_spec : ∀ a b,
    ((pairs n).filter fun ω => canonWord flip 0 ω = L₀.wd a ∧ canonWord flip 1 ω = L₁.wd b).card = C a b
  /-- The classes in the tables are all classes. -/
  sum_C : ∑ a, ∑ b, C a b = ∑ i, s i
  size₀ : ∀ a, L₀.size a = ∑ b, C a b
  size₁ : ∀ b, L₁.size b = ∑ a, C a b
  avg₀ : ∀ a, (α * L₀.z a - L₀.x a) * L₀.size a = ∑ b, C a b * L₁.z b
  avg₁ : ∀ b, (β * L₁.z b - L₁.x b) * L₁.size b = ∑ a, C a b * L₀.z a
  sum_z : ∑ a, L₀.size a * L₀.z a + ∑ b, L₁.size b * L₁.z b ≠ 0
  /-- the coefficients of the quadratic form in the relations, before and after the corrections -/
  y : Fin 17 → ℝ
  y_eq : ∀ i, y i = L₀.coef i + L₁.coef i
  Y : Fin 17 → ℝ
  /-- the weights of the inequalities for the relations 8, 9, 11, and a common factor -/
  wt : ℝ
  c₈ : ℝ
  c₉ : ℝ
  c₁₁ : ℝ
  wt_nonneg : 0 ≤ wt
  c₈_nonneg : 0 ≤ c₈
  c₉_nonneg : 0 ≤ c₉
  c₁₁_nonneg : 0 ≤ c₁₁
  Y_eq : ∀ i, Y i = y i + wt * ((if i = 8 then c₈ else 0) - (if i = 16 then c₈ / 8 else 0) + (if i = 9 then c₉ else 0)
    + (if i = 11 then c₁₁ else 0) - (if i = 7 then κ₇ else 0))
  lam : ℝ
  lam_eq : lam = ∑ i, Y i
  lam_nonpos : lam ≤ 0
  r_pos : 0 < r
  r_lt : r < ∑ i, (s i : ℝ)
  /-- the coefficients of the matrix whose positivity is needed, up to a positive factor `τ` -/
  b : Fin 17 → ℝ
  τ : ℝ
  τ_pos : 0 < τ
  b_eq : ∀ i, b i * s i = τ * (-((∑ j, (s j : ℝ)) - r) * Y i - (if i = 16 then r * lam else 0))
  /-- The matrix is positive on the algebra of the relations. -/
  pos : ∀ ν : Fin 17 → ℝ, 0 ≤ ∑ i, ∑ k, ν i * ν k * (s k * ∑ l, b l * p i k l)

end PathGap.Qubit

end
