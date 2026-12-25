import PathGap.Qubit.FourSite.Compare

/-!
# Counts of pairs for the cuts of a short chain

The numbers of commuting pairs with given digits for two cuts, and the numbers of pairs with given digits for one cut and
a given relation to a fixed pair, are read off from the algorithm `PairCount.total` of `PathGap/Qubit/PairCounts.lean`,
which adds up the sites one after the other. From these numbers and tables of integers the file constructs the fields of
`CutData`.

## Main results

* `card_word_word`, `card_rel_word`: the counts as digits of the numbers `cntC` and `cntN`;
* `avg_of_counts`, `value_of_counts`, `sum_word_eq`: the averages, the value of the form and the sums in terms of the
  counts.

Used from `PairCounts.lean`: the algorithm (`total`, `card_state`, `card_pairs`, `digitAt`, `force`), the bits of the
relation (`relT`, `relOf_state`) and the table `pairTable` of the digits.
-/

open Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit.FourSite

open PairCount hiding res

variable {n : ℕ}

/-! ## The bits of the digits -/

/-- The restriction of a label to the block `b` of the cut at `c`. -/
def onC (c : ℕ) (b : Bool) (f : Loc) : Loc := fun i x =>
  bif side c i then (bif b then f i x else (false, false)) else (bif b then (false, false) else f i x)

lemma label_onC (c : ℕ) (b : Bool) (f : Loc) (η : Fin n → Site) :
    (onC c b f).label η = FourSite.res c b (f.label η) := by
  funext k
  change toZZ (onC c b f k (η k)) = if side c k = b then toZZ (f k (η k)) else 0
  unfold onC
  cases side c k <;> cases b <;> simp [toZZ, PairCount.toZ]

/-- The bits that determine the digit of the block `b`. -/
def blkC (c : ℕ) (b : Bool) : List Test :=
  [symT (onC c b fstL) (onC c b sndL), neT (onC c b fstL) zeroL, neT (onC c b sndL) zeroL,
    neT (onC c b fstL) (onC c b sndL)]

lemma digOf_eq_dig (c : ℕ) (b : Bool) (η : Fin n → Site) :
    digOf ((symT (onC c b fstL) (onC c b sndL)).val n 0 η) ((neT (onC c b fstL) zeroL).val n 0 η)
      ((neT (onC c b sndL) zeroL).val n 0 η) ((neT (onC c b fstL) (onC c b sndL)).val n 0 η) =
      dig c b (toPair η) := by
  have h := val_symT (onC c b fstL) (onC c b sndL) η
  simp only [val_neT]
  rw [label_onC, label_onC] at h ⊢
  rw [dig_def, label_zeroL]
  change _ = sympl (FourSite.res c b (toPair η).1) (FourSite.res c b (toPair η).2) at h
  change digOf _ (!decide (FourSite.res c b (toPair η).1 = 0)) (!decide (FourSite.res c b (toPair η).2 = 0))
    (!decide (FourSite.res c b (toPair η).1 = FourSite.res c b (toPair η).2)) = _
  simp only [← h, toZ_eq_zero]
  generalize (symT (onC c b fstL) (onC c b sndL)).val n 0 η = a
  by_cases h1 : FourSite.res c b (toPair η).1 = 0 <;> by_cases h2 : FourSite.res c b (toPair η).2 = 0 <;>
    by_cases h3 : FourSite.res c b (toPair η).1 = FourSite.res c b (toPair η).2 <;> cases a <;>
    simp [h1, h2, h3, digOf]

/-- The bits that determine the two digits. -/
def cutT (c : ℕ) : List Test := blkC c true ++ blkC c false

lemma length_cutT (c : ℕ) : (cutT c).length = 8 := rfl

lemma pairOf_cutT (c : ℕ) (η : Fin n → Site) : pairOf pairTable (state (cutT c) n 0 η) = word c (toPair η) := by
  rw [word, ← digOf_eq_dig, ← digOf_eq_dig]
  exact pairOf_enc _ _ _ _ _ _ _ _

/-! ## The digits of distinct commuting nonzero labels -/

/-- The condition on the two digits for a pair of distinct commuting nonzero labels. -/
def validW (w : ℕ) : Bool :=
  let r := fun d => Nat.ble 2 d
  let s := fun d => Nat.beq d 1 || Nat.ble 3 d
  let e := fun d => Nat.beq d 1 || Nat.beq d 2 || Nat.ble 4 d
  let a := fun d => Nat.beq d 5
  (r (w / 6) || r (w % 6)) && (s (w / 6) || s (w % 6)) && (e (w / 6) || e (w % 6)) && !(xor (a (w / 6)) (a (w % 6)))

lemma ne_iff_res (c : ℕ) (p q : PauliLabel n) :
    p ≠ q ↔ FourSite.res c true p ≠ FourSite.res c true q ∨ FourSite.res c false p ≠ FourSite.res c false q := by
  constructor
  · intro hpq
    by_contra hc
    push Not at hc
    refine hpq (funext fun k => ?_)
    cases hs : side c k with
    | true => rw [← res_of_eq hs p, ← res_of_eq hs q, hc.1]
    | false => rw [← res_of_eq hs p, ← res_of_eq hs q, hc.2]
  · rintro (h | h) rfl <;> exact h rfl

lemma sympl_eq_add_res (c : ℕ) (p q : PauliLabel n) : sympl p q =
    sympl (FourSite.res c true p) (FourSite.res c true q) + sympl (FourSite.res c false p) (FourSite.res c false q) := by
  unfold sympl
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hs : side c k with
  | true =>
    have h : side c k ≠ false := by rw [hs]; decide
    rw [res_of_eq hs, res_of_eq hs, res_of_ne h, res_of_ne h]
    simp
  | false =>
    have h : side c k ≠ true := by rw [hs]; decide
    rw [res_of_eq hs, res_of_eq hs, res_of_ne h, res_of_ne h]
    simp

lemma isPair_iff_word (c : ℕ) (ω : LabelPair n) : IsPair ω ↔ validW (word c ω) = true := by
  have h0 : ∀ b, FourSite.res c b (0 : PauliLabel n) = 0 := fun b => by
    funext k
    unfold FourSite.res
    split_ifs <;> rfl
  have hr : ∀ b, Nat.ble 2 (dig c b ω) = true ↔ FourSite.res c b ω.1 ≠ FourSite.res c b 0 := fun b => by
    rw [dig_def, h0]
    split_ifs <;> simp_all
  have hs : ∀ b, (Nat.beq (dig c b ω) 1 || Nat.ble 3 (dig c b ω)) = true ↔
      FourSite.res c b ω.2 ≠ FourSite.res c b 0 := by
    intro b
    rw [dig_def, h0]
    split_ifs <;> simp_all
  have he : ∀ b, (Nat.beq (dig c b ω) 1 || Nat.beq (dig c b ω) 2 || Nat.ble 4 (dig c b ω)) = true ↔
      FourSite.res c b ω.1 ≠ FourSite.res c b ω.2 := by
    intro b
    rw [dig_def]
    split_ifs with h1 h2 h2 h3 h4
    · simp [h1, h2]
    · simp [h1, Ne.symm h2]
    · simp [h1, h2]
    · simp [h3]
    · simp [h3]
    · simp [h3]
  have ha : ∀ b, PairCount.toZ (Nat.beq (dig c b ω) 5) = sympl (FourSite.res c b ω.1) (FourSite.res c b ω.2) := by
    intro b
    rw [dig_def]
    split_ifs with h1 h2 h2 h3 h4
    · simp [h1, PairCount.toZ]
    · simp [h1, PairCount.toZ]
    · simp [h2, PairCount.toZ]
    · simp [h3, PairCount.toZ]
    · simp [h4, PairCount.toZ]
    · rcases zmod_two_cases (sympl (FourSite.res c b ω.1) (FourSite.res c b ω.2)) with h5 | h5
      · exact absurd h5 h4
      · rw [h5]; rfl
  have w1 : word c ω / 6 = dig c true ω := by
    have := dig_lt c false ω
    unfold word; omega
  have w2 : word c ω % 6 = dig c false ω := by
    have := dig_lt c false ω
    unfold word; omega
  simp only [validW, w1, w2, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← toZ_eq_zero, toZ_xor, ha]
  simp only [Bool.or_eq_true] at hr hs he
  simp only [hr, hs, he]
  rw [IsPair, ne_iff_res c ω.1 0, ne_iff_res c ω.2 0, ne_iff_res c ω.1 ω.2, sympl_eq_add_res c, and_assoc, and_assoc]

/-! ## The counts -/

/-- The numbers of local values with given digits for two cuts, as the digits of one number. -/
def cntC (c₀ c₁ m : ℕ) : ℕ :=
  force pairTable fun pt => total (cutT c₀ ++ cutT c₁) m fun s =>
    25 * Nat.add (Nat.mul 36 (pairOf pt (Nat.land s 255))) (pairOf pt (Nat.shiftRight s 8))

/-- The numbers of local values with given digits and with a given relation to `o`, as the digits of one number. -/
def cntN (c m : ℕ) (o : ℕ × ℕ) : ℕ :=
  force relTable fun rt => force pairTable fun pt => total (relT (fixed o.1) (fixed o.2) fstL sndL ++ cutT c) m fun s =>
    25 * Nat.add (Nat.mul 17 (pairOf pt (Nat.shiftRight s 13))) (relOf rt (Nat.land s 8191))

theorem card_word_word {m : ℕ} (hm : 16 ^ (m + 1) < 2 ^ 25) (c₀ c₁ : ℕ) {a b : ℕ} (hb : b < 36)
    (hv : validW a = true ∨ validW b = true) :
    ((pairs (m + 1)).filter fun ω => word c₀ ω = a ∧ word c₁ ω = b).card = digitAt (cntC c₀ c₁ m) (36 * a + b) := by
  rw [cntC, force_eq]
  refine card_pairs hm _ _ (fun s => Nat.add (Nat.mul 36 (pairOf pairTable (Nat.land s 255)))
    (pairOf pairTable (Nat.shiftRight s 8))) _ fun η => ?_
  have h1 : Nat.land (state (cutT c₀ ++ cutT c₁) (m + 1) 0 η) 255 = state (cutT c₀) (m + 1) 0 η :=
    land_state' _ _ η (by rw [length_cutT]; norm_num)
  have h2 : Nat.shiftRight (state (cutT c₀ ++ cutT c₁) (m + 1) 0 η) 8 = state (cutT c₁) (m + 1) 0 η :=
    shiftRight_state' _ _ η (length_cutT _)
  simp only [Nat.add_eq, Nat.mul_eq, h1, h2, pairOf_cutT]
  have := word_lt c₁ (toPair η)
  constructor
  · rintro ⟨-, rfl, rfl⟩
    rfl
  · intro h
    have e0 : word c₀ (toPair η) = a := by omega
    have e1 : word c₁ (toPair η) = b := by omega
    refine ⟨?_, e0, e1⟩
    rcases hv with hv | hv
    · exact (isPair_iff_word c₀ _).2 (by rwa [e0])
    · exact (isPair_iff_word c₁ _).2 (by rwa [e1])

theorem card_rel_word {m : ℕ} (hm : 16 ^ (m + 1) < 2 ^ 25) (c : ℕ) (o : ℕ × ℕ) (i : Fin 17) {a : ℕ}
    (hv : validW a = true) :
    ((pairs (m + 1)).filter fun ω => rel (lab o) ω = i ∧ word c ω = a).card = digitAt (cntN c m o) (17 * a + i) := by
  rw [cntN, force_eq, force_eq]
  refine card_pairs hm _ _ (fun s => Nat.add (Nat.mul 17 (pairOf pairTable (Nat.shiftRight s 13)))
    (relOf relTable (Nat.land s 8191))) _ fun η => ?_
  have h1 : Nat.land (state (relT (fixed o.1) (fixed o.2) fstL sndL ++ cutT c) (m + 1) 0 η) 8191 =
      state (relT (fixed o.1) (fixed o.2) fstL sndL) (m + 1) 0 η :=
    land_state' _ _ η (by rw [length_relT]; norm_num)
  have h2 : Nat.shiftRight (state (relT (fixed o.1) (fixed o.2) fstL sndL ++ cutT c) (m + 1) 0 η) 13 =
      state (cutT c) (m + 1) 0 η := shiftRight_state' _ _ η (length_relT _ _ _ _)
  have r1 : relOf relTable (state (relT (fixed o.1) (fixed o.2) fstL sndL) (m + 1) 0 η) =
      rel (lab o) (toPair η) := relOf_state (fixed o.1) (fixed o.2) fstL sndL η
  simp only [Nat.add_eq, Nat.mul_eq, h1, h2, r1, pairOf_cutT, Fin.ext_iff]
  have := (rel (lab o) (toPair η)).isLt
  have := i.isLt
  constructor
  · rintro ⟨-, h3, h4⟩
    rw [h3, h4]
  · intro h
    have e0 : word c (toPair η) = a := by omega
    exact ⟨(isPair_iff_word c _).2 (by rwa [e0]), by omega, e0⟩

/-! ## Sums over pairs in terms of the counts -/

/-- `K a b` is the number of pairs with the digits `a` for the cut at `c` and `b` for the cut at `c'`, for all `a` that
occur. -/
def IsCount (n c c' : ℕ) (K : ℕ → ℕ → ℕ) : Prop := ∀ a < 36, ∀ b < 36, validW a = true →
  ((pairs n).filter fun ω => word c ω = a ∧ word c' ω = b).card = K a b

variable {c c' : ℕ} {K : ℕ → ℕ → ℕ}

lemma sum_words (n c c' : ℕ) (F : ℕ → ℕ → ℝ) : ∑ ω ∈ pairs n, F (word c ω) (word c' ω) =
    ∑ a : Fin 36, ∑ b : Fin 36, (((pairs n).filter fun ω => word c ω = a ∧ word c' ω = b).card : ℝ) * F a b := by
  rw [sum_comp_card (pairs n) (fun ω => ((⟨word c ω, word_lt c ω⟩ : Fin 36), (⟨word c' ω, word_lt c' ω⟩ : Fin 36)))
    fun x => F x.1 x.2, Fintype.sum_prod_type]
  simp only [Prod.mk.injEq, Fin.ext_iff]

lemma card_of_not_valid {a : ℕ} (h : validW a = false) (b : ℕ) :
    ((pairs n).filter fun ω => word c ω = a ∧ word c' ω = b).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ω hω ⟨rfl, -⟩
  rw [(isPair_iff_word c ω).1 (mem_pairs.1 hω)] at h
  exact absurd h (by decide)

/-- The sum of a function of the digits, from the numbers `sz a` of pairs with the digits `a`. -/
lemma sum_word_eq (hK : IsCount n c c' K) {sz : ℕ → ℕ}
    (hsz : ∀ a < 36, sz a = if validW a = true then ∑ b : Fin 36, K a b else 0) (F : ℕ → ℝ) :
    ∑ ω ∈ pairs n, F (word c ω) = ∑ a : Fin 36, (sz a : ℝ) * F a := by
  rw [sum_words n c c' fun a _ => F a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, hsz a a.isLt]
  congr 1
  split_ifs with hv
  · rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hK a a.isLt b b.isLt hv]
  · rw [Bool.not_eq_true] at hv
    simp [card_of_not_valid hv]

/-- An invariant function of pairs is a function of the digits. -/
lemma exists_eq_word (hn : 2 ≤ n) {ψ : LabelPair n → ℝ} (hψ : CutInvariant c ψ) :
    ∃ φ : ℕ → ℝ, ∀ ω, IsPair ω → ψ ω = φ (word c ω) := by
  classical
  refine ⟨fun a => if h : ∃ ω : LabelPair n, IsPair ω ∧ word c ω = a then ψ h.choose else 0, fun ω hω => ?_⟩
  have h : ∃ η : LabelPair n, IsPair η ∧ word c η = word c ω := ⟨ω, hω, rfl⟩
  dsimp only
  rw [dite_eq_left h]
  exact eq_of_word_eq hn hψ hω h.choose_spec.2.symm

/-- The equations between the tables say that `g` is the average of `z'` over the transvections of the cut at `c`. -/
theorem avg_of_counts (hn : 2 ≤ n) (hK : IsCount n c c' K) {g z' : ℕ → ℝ}
    (h : ∀ a < 36, validW a = true → g a * ∑ b : Fin 36, (K a b : ℝ) = ∑ b : Fin 36, (K a b : ℝ) * z' b)
    {ψ : LabelPair n → ℝ} (hψ : CutInvariant c ψ) :
    ∑ ω ∈ pairs n, z' (word c' ω) * ψ ω = ∑ ω ∈ pairs n, g (word c ω) * ψ ω := by
  obtain ⟨φ, hφ⟩ := exists_eq_word hn hψ
  have hφ' : ∀ f : LabelPair n → ℝ, ∑ ω ∈ pairs n, f ω * ψ ω = ∑ ω ∈ pairs n, f ω * φ (word c ω) := fun f =>
    Finset.sum_congr rfl fun ω hω => by rw [hφ ω (mem_pairs.1 hω)]
  rw [hφ', hφ', sum_words n c c' fun a b => z' b * φ a, sum_words n c c' fun a _ => g a * φ a]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hv : validW a = true
  · have e : ∀ F : ℕ → ℝ, ∑ b : Fin 36, (((pairs n).filter fun ω => word c ω = a ∧ word c' ω = b).card : ℝ) * F b =
        ∑ b : Fin 36, (K a b : ℝ) * F b := fun F =>
      Finset.sum_congr rfl fun b _ => by rw [hK a a.isLt b b.isLt hv]
    rw [e fun b => z' b * φ a, e fun _ => g a * φ a, ← Finset.sum_mul]
    have e1 : ∑ b : Fin 36, (K a b : ℝ) * (z' b * φ a) = (∑ b : Fin 36, (K a b : ℝ) * z' b) * φ a := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e1, ← h a a.isLt hv]
    ring
  · rw [Bool.not_eq_true] at hv
    simp [card_of_not_valid hv]

/-- The pairing of `x` and `z` through an invariant matrix. The number `W a i` is the sum of `z` over the pairs in the
relation `i` to `o a`, where `o a` or `(o a).swap` has the digits `a`. -/
theorem value_of_counts (hn : 2 ≤ n) (hK : IsCount n c c' K) {sz : ℕ → ℕ}
    (hsz : ∀ a < 36, sz a = if validW a = true then ∑ b : Fin 36, K a b else 0) {x z : ℕ → ℝ} {o : ℕ → LabelPair n}
    {W : ℕ → ℕ → ℝ} (ho : ∀ a < 36, x a ≠ 0 → IsPair (o a) ∧ (word c (o a) = a ∨ word c (o a).swap = a))
    (hW : ∀ a < 36, x a ≠ 0 → ∀ i : Fin 17, ∑ b : Fin 36,
      (((pairs n).filter fun η => rel (o a) η = i ∧ word c η = b).card : ℝ) * z b = W a i) (μ : Fin 17 → ℝ) :
    ∑ ω ∈ pairs n, ∑ η ∈ pairs n, x (word c ω) * z (word c η) * μ (rel ω η) =
      ∑ i : Fin 17, (∑ a : Fin 36, (sz a : ℝ) * x a * W a i) * μ i := by
  set h : LabelPair n → ℝ := fun ω => ∑ η ∈ pairs n, z (word c η) * μ (rel ω η) with hh
  clear_value h
  have h1 : CutInvariant c h := fun r hr ω _ => by
    simp only [hh]
    rw [← sum_pairs_transPair hn r]
    exact Finset.sum_congr rfl fun η _ => by rw [rel_transPair, word_transPair hr]
  have h2 : ∀ ω, h ω.swap = h ω := fun ω => by simp only [hh, rel_swap_left]
  have h3 : ∀ a < 36, x a ≠ 0 → h (o a) = ∑ i : Fin 17, W a i * μ i := by
    intro a ha hx
    simp only [hh]
    rw [sum_comp_card (pairs n) (fun η => (rel (o a) η, (⟨word c η, word_lt c η⟩ : Fin 36))) fun y => z y.2 * μ y.1,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hW a ha hx i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Prod.mk.injEq, Fin.ext_iff (b := b)]
    ring
  have e1 : ∀ ω ∈ pairs n, ∑ η ∈ pairs n, x (word c ω) * z (word c η) * μ (rel ω η) =
      x (word c ω) * ∑ i : Fin 17, W (word c ω) i * μ i := by
    intro ω hω
    have e2 : ∑ η ∈ pairs n, x (word c ω) * z (word c η) * μ (rel ω η) = x (word c ω) * h ω := by
      simp only [hh, Finset.mul_sum, mul_assoc]
    rw [e2]
    by_cases hx : x (word c ω) = 0
    · rw [hx, zero_mul, zero_mul]
    obtain ⟨hp, ho'⟩ := ho _ (word_lt c ω) hx
    rw [← h3 _ (word_lt c ω) hx]
    congr 1
    rcases ho' with ho' | ho'
    · exact eq_of_word_eq hn h1 (mem_pairs.1 hω) ho'.symm
    · exact (eq_of_word_eq hn h1 (η := (o (word c ω)).swap) (mem_pairs.1 hω) ho'.symm).trans (h2 _)
  rw [Finset.sum_congr rfl e1, sum_word_eq hK hsz fun a => x a * ∑ i : Fin 17, W a i * μ i]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

end PathGap.Qubit.FourSite

end
